import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s2753348 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16644595832) (lf 57349) (lf 57349)) (lf 26940786663461) (lf 1794243) (lf 2056419)) (node (lf 110512261177481) (lf 35737416605737) (lf 14698602707) (lf 3350935)) (node (lf 12147990677) (lf 33539064504349) (lf 12839352759550854397980) (lf 3342673)) (node (lf 14966546575) (lf 117111747322053) (lf 7047258185) (lf 14362632278))) (node (node (node (lf 1089541) (lf 125358553464916) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 1062963875027648652) (lf 16712130775)) (node (lf 11745239183) (lf 1466419) (lf 1098997070629994644) (lf 3277079)) (node (lf 1761431) (lf 139100905971885) (lf 14967070935) (lf 3309935)) (node (lf 10805813393) (lf 47834058006599) (lf 893035) (lf 117659019165736))) (node (node (node (lf 1543577607) (lf 136354475212896) (lf 1543577607) (lf 1543577607)) (lf 4094009357) (lf 13893165199) (lf 69826438225983)) (node (lf 7674638256168252850316) (lf 12685058213) (lf 119311441764553) (lf 3195179)) (node (lf 1270064574820999186) (lf 1144019871287689390) (lf 53332488618016) (lf 116557896908816)) (node (lf 1351717) (lf 57729259987013) (lf 139104127590605) (lf 12080472116))) (node (node (node (lf 40134925950981) (lf 17047715966) (lf 40134925950981) (lf 40134925950981)) (lf 4228243471) (lf 123709085556937) (lf 2072801)) (node (lf 46731190509587) (lf 2040001) (lf 6241869907) (lf 3227973)) (node (lf 33537319477269) (lf 1614019) (lf 9003056068993060733092) (lf 123155772080156)) (node (lf 6641602578041397330052) (lf 647245) (lf 1007715) (lf 139650862661696)))) (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (lf 468400752277372964) (lf 5436448837) (lf 1859763)) (node (lf 86321394720901) (lf 11215841098488869093392) (lf 51132995510293) (lf 3178765)) (node (lf 14295670933) (lf 33538661785629) (lf 53332690001999) (lf 3293533)) (node (lf 999903581619568790) (lf 117111478853765) (lf 7047028777) (lf 1925283))) (node (node (node (lf 2483200005) (lf 16913170516) (lf 2483200005) (lf 2483200005)) (lf 1532079) (lf 7449747535) (lf 8523833435)) (node (lf 13892706439) (lf 483379) (lf 51682885648454) (lf 3244315)) (node (lf 10134659209) (lf 9298023808194401632412) (lf 17114587351) (lf 3219847)) (node (lf 1843361) (lf 47833655336967) (lf 1941739) (lf 15771959336))) (node (node (node (lf 4764917767) (lf 15772450916) (lf 4764917767) (lf 4764917767)) (lf 12684992677) (lf 1712209) (lf 69826371108926)) (node (lf 1543675923) (lf 9002857884217955877012) (lf 15101272279) (lf 3326251)) (node (lf 12550643867) (lf 35738221944865) (lf 1876069) (lf 136349106503696)) (node (lf 55528894308389) (lf 468418346611163204) (lf 8523735119) (lf 139650057355316))) (node (node (lf 9740205152082650513412) (lf 11879702695) (lf 14027432081) (lf 2040001)) (node (lf 46732801187861) (lf 4094124083) (lf 4501428942933745877018) (lf 3211591)) (node (lf 51131384569869) (lf 1613893) (lf 7449944103) (lf 136349911810076)) (node (lf 1368103) (lf 745551) (lf 811059) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 125357748158536) (lf 1335429) (lf 1335429)) (lf 11879653543) (lf 5167947789) (lf 16712114405)) (node (lf 112710479093893) (lf 11879702673) (lf 414377900465750036) (lf 3244303)) (node (lf 117110136283269) (lf 106115557187741) (lf 69825364418639) (lf 3342687)) (node (lf 35736342732817) (lf 125907840311429) (lf 66527500509225) (lf 17046683683))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 1053944579064430754) (lf 7449862223) (lf 16980599003)) (node (lf 2951623176328392572936) (lf 12550824083) (lf 122610110881991) (lf 3244321)) (node (lf 1319061) (lf 4362592303) (lf 53332690051153) (lf 85771570872336)) (node (lf 15101075617) (lf 98530627489893313900199942) (lf 1941613) (lf 105565196386356))) (node (node (node (lf 11208351879) (lf 16643981419) (lf 11208351879) (lf 11208351879)) (lf 8707709976289488437388) (lf 53331750395921) (lf 2089213)) (node (lf 5570224147) (lf 4161159206) (lf 15101272277) (lf 3178813)) (node (lf 14698111123) (lf 35738289045536) (lf 486445941139456068) (lf 92369446043676)) (node (lf 88253503491431971867082756) (lf 128106595147973) (lf 1144045712696787118) (lf 116561118134336))) (node (node (lf 11342520455) (lf 12819226767) (lf 5839167571) (lf 3187075)) (node (lf 10182981059645083369476) (lf 4501284810151336230938) (lf 53332555817045) (lf 3195211)) (node (lf 103914654638235) (lf 55531042054213) (lf 6644359207) (lf 12080930868)) (node (lf 335911) (lf 12175328519692063703106) (lf 2056437) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 16913072200) (lf 1597575) (lf 1597575)) (lf 483373) (lf 15906513101) (lf 16980549813)) (node (lf 918828892453707908) (lf 12953460905) (lf 972894631594852500) (lf 3293461)) (node (lf 1252047976952643590) (lf 139101174472885) (lf 123710025162959) (lf 3309933)) (node (lf 1297071879269613584) (lf 8412634141899923931268) (lf 15638241449) (lf 11274838056))) (node (node (node (lf 13221666949) (lf 139652339056726) (lf 13221666949) (lf 13221666949)) (lf 7315267629) (lf 14966989007) (lf 2089087)) (node (lf 79724190736521) (lf 32988906012708) (lf 9076770979996205891734) (lf 3260709)) (node (lf 1777825) (lf 8523341871) (lf 53332622934096) (lf 105562780467216)) (node (lf 1351843) (lf 927851487757353094) (lf 15906676909) (lf 116560312827956))) (node (node (node (lf 7305658333200028598407) (lf 17046683755) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449485359) (lf 12396644407632502292496) (lf 2089185)) (node (lf 14161240211) (lf 1581237) (lf 16711885001) (lf 3326269)) (node (lf 33537319477275) (lf 565315) (lf 130307497435301) (lf 13087506460)) (node (lf 125905692598437) (lf 8560226109437932765320) (lf 1908945) (lf 12885778496))) (node (node (lf 11342520453) (lf 1450033) (lf 5839151123) (lf 3260675)) (node (lf 99516339626131) (lf 9224227824150620029082) (lf 53332555767837) (lf 3342667)) (node (lf 846764701413228692) (lf 55531042021381) (lf 57181181886502) (lf 1335363)) (node (lf 95668787273890) (lf 1925325) (lf 2056439) (lf 1925187))))) (node (node (node (node (node (lf 155653) (lf 2064451) (lf 155653) (lf 155653)) (lf 22542605918217) (lf 1925339) (lf 2056403)) (node (lf 13490266249) (lf 26941055115281) (lf 14430134419) (lf 3178761)) (node (lf 14295474325) (lf 35738221977645) (lf 1826911) (lf 3178845)) (node (lf 14966841499) (lf 125907840344261) (lf 7047258153) (lf 15033720928))) (node (node (node (lf 1409359877) (lf 14227955796) (lf 1409359877) (lf 1409359877)) (lf 1417379) (lf 1695823) (lf 17114783959)) (node (lf 13892722831) (lf 434227) (lf 1761367) (lf 3293463)) (node (lf 14429642887) (lf 139100905971869) (lf 17114587355) (lf 3342703)) (node (lf 12953329821) (lf 5302198343) (lf 909419) (lf 123156577386536))) (node (node (node (lf 2617319431) (lf 16913268832) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 16040845519) (lf 69827176546398)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 136903762043093) (lf 3244331)) (node (lf 1270064576834273307) (lf 1581121) (lf 1013431976446263456) (lf 117657408552976)) (node (lf 29140078370853) (lf 40136939708425) (lf 139104127590573) (lf 15772057652))) (node (node (lf 40134926016521) (lf 7449600047) (lf 14027432137) (lf 2072769)) (node (lf 46732801122323) (lf 2039977) (lf 8255152219) (lf 3260741)) (node (lf 51129505521685) (lf 1630403) (lf 9003074083391570215076) (lf 125354795368476)) (node (lf 8412490009117514285188) (lf 630851) (lf 1007699) (lf 13422362691)))) (node (node (node (node (lf 548883) (lf 116561655005256) (lf 548883) (lf 548883)) (lf 468396903785332744) (lf 6241787981) (lf 1728691)) (node (lf 95118293082253) (lf 11215908654132681342992) (lf 50583239802948) (lf 3244301)) (node (lf 99516339626117) (lf 11658630518499585720364) (lf 69825498701911) (lf 3342685)) (node (lf 999903581619536014) (lf 125907571875973) (lf 66527500738633) (lf 16644333688))) (node (node (node (lf 4630683653) (lf 139652204838996) (lf 4630683653) (lf 4630683653)) (lf 1925295) (lf 6375989319) (lf 8523833403)) (node (lf 13892968591) (lf 417811) (lf 51682885648406) (lf 3277083)) (node (lf 1237141) (lf 1564735) (lf 17114587343) (lf 3277179)) (node (lf 10805813393) (lf 4899528711) (lf 1958123) (lf 136350717116456))) (node (node (node (lf 4765048839) (lf 136354743648356) (lf 4765048839) (lf 4765048839)) (lf 11611185293) (lf 53331750412361) (lf 572024230268092478)) (node (lf 3422724115) (lf 4228276247) (lf 14564384969) (lf 3178801)) (node (lf 14698127515) (lf 292768064666468384) (lf 59930162520101) (lf 16912613392)) (node (lf 55528088969221) (lf 468414498119122952) (lf 8523735087) (lf 12885450816))) (node (node (lf 9731907719) (lf 12819243183) (lf 15101206729) (lf 1843393)) (node (lf 46732801122309) (lf 8254890043) (lf 14967070875) (lf 3293511)) (node (lf 2213753419977885646860) (lf 46734412161093) (lf 7047012391) (lf 16912711708)) (node (lf 3154452519) (lf 876623) (lf 679987) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 13422649416) (lf 1597573) (lf 1597573)) (lf 11879653541) (lf 7315628109) (lf 16712114389)) (node (lf 112711552966797) (lf 97318390276241) (lf 50583239688212) (lf 3178773)) (node (lf 1237015) (lf 103916399665309) (lf 12913288357932669026382) (lf 3342697)) (node (lf 53328528777233) (lf 125908377182341) (lf 13282196222757233557544) (lf 17046986878))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 1417261) (lf 6375989263) (lf 16980598971)) (node (lf 2951695233922430500872) (lf 1482805) (lf 9076798002144061571270) (lf 3178789)) (node (lf 1220745) (lf 8523358271) (lf 53332690051105) (lf 10939924496)) (node (lf 303139) (lf 118211393167559) (lf 1639370194860736556) (lf 12080144436))) (node (node (node (lf 13355835527) (lf 16644923512) (lf 13355835527) (lf 13355835527)) (lf 1433647) (lf 53331750363153) (lf 17114833121)) (node (lf 3025491222364862709779) (lf 4161159190) (lf 14564368585) (lf 3244349)) (node (lf 981886983818403986) (lf 35738154827808) (lf 486445941139456036) (lf 98966515908636)) (node (lf 88255274378863047984037892) (lf 110514274869385) (lf 1958121) (lf 117660629778496))) (node (node (lf 13490004103) (lf 16040583343) (lf 6107603027) (lf 3195139)) (node (lf 10537312403) (lf 12819341499) (lf 53332555816989) (lf 3244363)) (node (lf 103914386186381) (lf 46734143692805) (lf 7449665575) (lf 12885426211)) (node (lf 2751782919) (lf 1695949) (lf 2007267) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 139651399532616) (lf 1335443) (lf 1335443)) (lf 876589) (lf 14027432077) (lf 16443547861)) (node (lf 1216014783430647814) (lf 11879653521) (lf 1098997070630109332) (lf 3326229)) (node (lf 1237139) (lf 106115557073053) (lf 15101321431) (lf 3342701)) (node (lf 1297089471455658000) (lf 8412670170696942895236) (lf 128108474212521) (lf 13087604776))) (node (node (node (lf 13221798021) (lf 125359358771296) (lf 13221798021) (lf 13221798021)) (lf 4094009381) (lf 14027448463) (lf 69827243663455)) (node (lf 6493974569610265067656) (lf 32988906012692) (lf 9076798002144061472918) (lf 3309861)) (node (lf 1777801) (lf 11732696719620923932718) (lf 436900847076114464) (lf 9664225296)) (node (lf 1368227) (lf 963883583311200390) (lf 16980484301) (lf 117659824472116))) (node (node (node (lf 1122313) (lf 17047576702) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 14027448521) (lf 2089153)) (node (lf 7748434236364146507923) (lf 1482921) (lf 9150593986187843240136) (lf 3244351)) (node (lf 15944730714125) (lf 581699) (lf 9003074085041039229124) (lf 109961632350236)) (node (lf 125905424130181) (lf 8560262138234951729288) (lf 1908913) (lf 15772155968))) (node (node (lf 13490004101) (lf 35737416622121) (lf 14430150867) (lf 3293443)) (node (lf 117108525670547) (lf 1548349) (lf 53332555702301) (lf 3178833)) (node (lf 846764701413228684) (lf 97926090784102505085681668) (lf 60480119423014) (lf 1597603)) (node (lf 92370185240710) (lf 1695939) (lf 2023651) (lf 1597547))))) (node (node (node (node (node (lf 548869) (lf 2064579) (lf 548869) (lf 548869)) (lf 26940786663433) (lf 1053962173398220994) (lf 2056371)) (node (lf 9887797121270329483268) (lf 35737416605713) (lf 14698569875) (lf 3211529)) (node (lf 12147925125) (lf 35738221977629) (lf 53332690034775) (lf 3244381)) (node (lf 855771900466610318) (lf 112713432342661) (lf 8121032777) (lf 15302156388))) (node (node (node (lf 2483101701) (lf 15772319828) (lf 2483101701) (lf 2483101701)) (lf 1925293) (lf 5436465223) (lf 2039929)) (node (lf 113811198713999) (lf 3959857203) (lf 52232641470487) (lf 3326231)) (node (lf 14429642899) (lf 139100905906333) (lf 140202699579599) (lf 3252619)) (node (lf 1319057) (lf 43435608825863) (lf 876643) (lf 125355600674856))) (node (node (node (lf 4764803079) (lf 139653010145376) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 14966972559) (lf 69827176546366)) (node (lf 7674638256168252833928) (lf 12148056213) (lf 14564384981) (lf 3260715)) (node (lf 1270064576834265106) (lf 35738356260897) (lf 1859683) (lf 125353990062096)) (node (lf 55528357437477) (lf 44535120453641) (lf 130307497500845) (lf 136351522422836))) (node (node (lf 9740061023700435124228) (lf 7449468943) (lf 114912724066449) (lf 16980385985)) (node (lf 29139004465157) (lf 136352328220840) (lf 6376087635) (lf 3293509)) (node (lf 51131384602653) (lf 1728707) (lf 9003074085041038983332) (lf 10469859356)) (node (lf 8412526037914533249156) (lf 745549) (lf 1007667) (lf 13423370312)))) (node (node (node (node (lf 9518817198302440767492) (lf 117661166649416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372936) (lf 7315529805) (lf 9224480056518695862450)) (node (lf 112710479126669) (lf 97318524493969) (lf 50583239802900) (lf 3293453)) (node (lf 117108525670533) (lf 11658630518499585654812) (lf 69825498701903) (lf 3211615)) (node (lf 999903581216882830) (lf 125908377247941) (lf 66527500738601) (lf 2064419))) (node (node (node (lf 4630814725) (lf 123159664394326) (lf 4630814725) (lf 4630814725)) (lf 1532067) (lf 7449731143) (lf 13946306040904549089338)) (node (lf 927837190414786694) (lf 12550840499) (lf 47834259308566) (lf 3326235)) (node (lf 1237129) (lf 4362592315) (lf 9371954918371161194702) (lf 3309947)) (node (lf 12953329821) (lf 5839118407) (lf 1925347) (lf 16912810024))) (node (node (node (lf 10134560903) (lf 16913301604) (lf 10134560903) (lf 10134560903)) (lf 15906218149) (lf 53331750412305) (lf 9408965512754617893054)) (node (lf 1812127763) (lf 3422871575) (lf 16711885015) (lf 3211569)) (node (lf 120409073885339) (lf 35738289143856) (lf 55531981545509) (lf 139647641436176)) (node (lf 55528894341157) (lf 468418346611163144) (lf 69826438094895) (lf 13087801408))) (node (node (lf 92918464454791) (lf 12819226791) (lf 14027399313) (lf 1144052860462039232)) (node (lf 10182836931262867980292) (lf 4228341787) (lf 14698569883) (lf 3342663)) (node (lf 3394345040695296950284) (lf 55530505183301) (lf 7449894983) (lf 139648446742556)) (node (lf 3154452519) (lf 745539) (lf 67076786634802) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 15772221512) (lf 1204359) (lf 1204359)) (lf 8560081976655523119240) (lf 6241755149) (lf 16980549861)) (node (lf 774704907479523460) (lf 11879686313) (lf 117112149942421) (lf 3227925)) (node (lf 5838659603) (lf 139100906021045) (lf 12913288357382577635406) (lf 3178861)) (node (lf 53330676293661) (lf 8412670172896167502018) (lf 16712016101) (lf 98967321215016))) (node (node (node (lf 13221601413) (lf 136353804124246) (lf 13221601413) (lf 13221601413)) (lf 3288703013) (lf 7449731087) (lf 17114816699)) (node (lf 2951695242168969052172) (lf 29140480991253) (lf 8191327264458147414166) (lf 3195173)) (node (lf 14563844233) (lf 69823350956079) (lf 53332689952801) (lf 92368640737296)) (node (lf 319523) (lf 118210990497927) (lf 16980484325) (lf 13087703092))) (node (node (node (lf 13355901063) (lf 2064491) (lf 13355901063) (lf 13355901063)) (lf 3288719399) (lf 12396644407632502292552) (lf 17114833089)) (node (lf 10403094675) (lf 3355754518) (lf 16711885013) (lf 3277117)) (node (lf 1286173) (lf 1581233) (lf 468429893160960036) (lf 105563585773596)) (node (lf 88255274414894044026257412) (lf 8560262142083443769540) (lf 1958097) (lf 123158187999296))) (node (node (lf 9731907717) (lf 16040452239) (lf 5704933395) (lf 3227907)) (node (lf 12147925139) (lf 12685107355) (lf 51133398294557) (lf 3260747)) (node (lf 6936696433977169445004) (lf 55530236715013) (lf 60480119652422) (lf 12886237248)) (node (lf 385063) (lf 1679555) (lf 2007251) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 117661971955796) (lf 1597587) (lf 1597587)) (lf 876591) (lf 15906480325) (lf 16443547829)) (node (lf 9731956871) (lf 12953460881) (lf 9002984002601856041108) (lf 3211543)) (node (lf 14429642899) (lf 139101174472861) (lf 15101321423) (lf 3211631)) (node (lf 1297089473536073756) (lf 8412670172895966150788) (lf 15638012073) (lf 109962437656616))) (node (node (node (lf 7231862348606289805445) (lf 15033262176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 3020201997) (lf 14966972615) (lf 69827243663423)) (node (lf 7674566190327676371080) (lf 29140413874196) (lf 9076798001593970114710) (lf 3326245)) (node (lf 972865490509791368) (lf 17114325179) (lf 53332622934048) (lf 13087408144)) (node (lf 1466531) (lf 1646665) (lf 16980484269) (lf 123157382692916))) (node (node (node (lf 40134925950983) (lf 16913465464) (lf 40134925950983) (lf 40134925950983)) (lf 3154436111) (lf 123709085573265) (lf 17114603713)) (node (lf 1220629) (lf 2039989) (lf 1794139) (lf 3350935)) (node (lf 33537051025429) (lf 680003) (lf 9003074085041039229092) (lf 116558702215196)) (node (lf 125906229502117) (lf 8560262142083443769480) (lf 1712305) (lf 136352327729216))) (node (node (lf 11342585993) (lf 26941189333009) (lf 14698586323) (lf 3318163)) (node (lf 117110136283283) (lf 35738222026805) (lf 51132995575837) (lf 3211601)) (node (lf 846764701413179532) (lf 97926681079912863791333380) (lf 1908841) (lf 13423108168)) (node (lf 95668720124038) (lf 1794255) (lf 2023635) (lf 1925315))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 26940786647049) (lf 1679437) (lf 1859795)) (node (lf 9887797121271134789636) (lf 35737416572945) (lf 1744981) (lf 3326217)) (node (lf 14295408773) (lf 35738221912093) (lf 69825498701915) (lf 3277149)) (node (lf 999887088542466190) (lf 125908377215173) (lf 8121032745) (lf 1335403))) (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (lf 1433763) (lf 6376005711) (lf 2056315)) (node (lf 11745222791) (lf 3557187603) (lf 52232641372183) (lf 3162395)) (node (lf 14429642887) (lf 9298023808194401697964) (lf 14967038159) (lf 3187075)) (node (lf 1581217) (lf 5839069255) (lf 1007723) (lf 11275165736))) (node (node (node (lf 2617434119) (lf 15301697636) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 16040714383) (lf 69827176415294)) (node (lf 1204243) (lf 16443154581) (lf 123709622509769) (lf 3309867)) (node (lf 10537361555) (lf 35738356162593) (lf 827491) (lf 15771762704)) (node (lf 29139809902597) (lf 44535120437257) (lf 1957999) (lf 16912908340))) (node (node (lf 9740205138888510980100) (lf 4058562945784431820814) (lf 123709085556881) (lf 2040033)) (node (lf 46731190509573) (lf 4228358203) (lf 8255168603) (lf 3342661)) (node (lf 51131384569877) (lf 1859779) (lf 7449944135) (lf 15771861020)) (node (lf 8412526040113556504708) (lf 876621) (lf 811091) (lf 14227767363)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 468400752277356552) (lf 6241755205) (lf 16980582645)) (node (lf 95118293049477) (lf 11879702697) (lf 46734747664404) (lf 3211535)) (node (lf 117110136348821) (lf 11658617006051033448476) (lf 69825364451415) (lf 3318163)) (node (lf 1318945) (lf 117111747289221) (lf 57731139051561) (lf 2064547))) (node (node (node (lf 9463472261) (lf 125358687682646) (lf 9463472261) (lf 9463472261)) (lf 1925307) (lf 5302181903) (lf 17114833147)) (node (lf 26940249612297) (lf 12148170899) (lf 51682885550102) (lf 3178785)) (node (lf 1777815) (lf 69823350956091) (lf 1843297) (lf 3342715)) (node (lf 15100813469) (lf 5839052807) (lf 2056427) (lf 139649252048936))) (node (node (node (lf 13355786375) (lf 139653278580836) (lf 13355786375) (lf 13355786375)) (lf 12684992653) (lf 53331750395977) (lf 17114833145)) (node (lf 3422740499) (lf 4228177943) (lf 123709622493385) (lf 3244337)) (node (lf 12550627475) (lf 35738289143840) (lf 57731139018789) (lf 10940022812)) (node (lf 55528894275589) (lf 468418346611146760) (lf 13503584176538449985582) (lf 109964048269376))) (node (node (lf 110510650499207) (lf 16040452263) (lf 1728595) (lf 3162371)) (node (lf 10182981046450943836164) (lf 8254906427) (lf 1126021967331868826) (lf 3162443)) (node (lf 3394471143134332141580) (lf 42336097181701) (lf 7449894951) (lf 11275624488)) (node (lf 2751782919) (lf 876635) (lf 2023669) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 136352864600136) (lf 1335431) (lf 1335431)) (lf 385069) (lf 14027432133) (lf 16980549845)) (node (lf 918828891648401540) (lf 11879686289) (lf 1098997070630109380) (lf 3277077)) (node (lf 5838659591) (lf 139100906021021) (lf 123710025195735) (lf 3244397)) (node (lf 53330676293649) (lf 7822338331541218279556) (lf 15638241481) (lf 105564391079976))) (node (node (node (lf 11074183301) (lf 16913186902) (lf 11074183301) (lf 11074183301)) (lf 4094042157) (lf 14027448519) (lf 1139548161054703804)) (node (lf 2951695242168969035784) (lf 33538661720085) (lf 9076798002144061571222) (lf 3227941)) (node (lf 1777813) (lf 8523341883) (lf 53332555735073) (lf 98965710602256)) (node (lf 417827) (lf 118211393151111) (lf 15906676941) (lf 109963242962996))) (node (node (node (lf 13356032135) (lf 2064619) (lf 13356032135) (lf 13356032135)) (lf 4228259887) (lf 12396576851988690042896) (lf 2089209)) (node (lf 10403111059) (lf 4161060886) (lf 15101272265) (lf 3309885)) (node (lf 18143888236565) (lf 1597507) (lf 486445941139210276) (lf 10469531676)) (node (lf 95119098552453) (lf 7969930299079227113608) (lf 1941737) (lf 125357211287616))) (node (node (lf 110510650499205) (lf 8781505959783715618958) (lf 6107619411) (lf 3252619)) (node (lf 14295408787) (lf 12819325083) (lf 53332555767885) (lf 3293515)) (node (lf 720662262378037388) (lf 55531042086981) (lf 60480119652390) (lf 548899)) (node (lf 319495) (lf 1794253) (lf 2007219) (lf 876611)))) (node (node (node (node (lf 873787397950718084) (lf 123159530176596) (lf 873787397950718084) (lf 873787397950718084)) (lf 10994736881380318609442) (lf 13758931085) (lf 16443416757)) (node (lf 96216999387271) (lf 7084346957107568115856) (lf 1098995421161226388) (lf 3227927)) (node (lf 1237127) (lf 103915996946589) (lf 140202699612375) (lf 3285391)) (node (lf 1319069) (lf 1630279) (lf 1925227) (lf 116559507521576))) (node (node (node (lf 1105927) (lf 15772418144) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 16040714439) (lf 69827243532351)) (node (lf 7674638247921714299016) (lf 32988905898004) (lf 123709622509781) (lf 3162411)) (node (lf 1269787) (lf 17114325167) (lf 53332622835744) (lf 109960827043856)) (node (lf 1859747) (lf 44535120453701) (lf 15906480301) (lf 125356405981236))) (node (node (node (lf 22541129293829) (lf 139654620758136) (lf 22541129293829) (lf 22541129293829)) (lf 7449468967) (lf 14027448465) (lf 2072825)) (node (lf 29139004465171) (lf 1581225) (lf 6376104027) (lf 3178821)) (node (lf 51131384569883) (lf 811075) (lf 8707908163813707907236) (lf 117658213859356)) (node (lf 125906229436549) (lf 8560262142083443753096) (lf 1071986469257216176) (lf 16913006656))) (node (node (lf 13490069641) (lf 35737416622097) (lf 14295916691) (lf 3326211)) (node (lf 10537312389) (lf 35738222026781) (lf 12839366271999406604316) (lf 3293521)) (node (lf 12819062927) (lf 97926681115943859833552900) (lf 8121032805) (lf 14228414548)) (node (lf 1384489) (lf 1925327) (lf 2023603) (lf 16643981379))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12a2316c5a70c59 0x14242544863874e 0x11c42554865875a 0x21a62f1864690cf) (w 0xb52435c41f012d 0x12ba436c5790bd2 0x17cc2b2486f874e 0x7ac168455f8abe)) (q (w 0x1b0c0e9821f0672 0x19d433886770d66 0xb4a2b2c00d0cde 0x17ac25548718bca) (w 0x12842fa849890e7 0x1286301849a8933 0x123243ac2a305a5 0x188c25b487788e2))) (q (q (w 0x5d243dc12110f3 0x7a43ec14701f2 0x12ea43fc11b023e 0xecc25ac4b50bfa) (w 0xe2424e45fd8a32 0xb8c3cb41118222 0x16d43df48818fba 0xb643cb48838f8e)) (q (w 0x151c2ba488585b6 0x135426c880a910f 0x205c269882689b3 0x42424d44d989b2) (w 0x222e23884a89113 0x1bc2446c2e11101 0xb7c3d5488f8e52 0x1eaa440c881111a)))) (q (q (q (w 0x207a446c2db05ba 0x202a448c80f09a6 0x224644884d709a2 0x224e40784cb1059) (w 0x224c26484d71019 0x22561da80589127 0x156a44bc5e70aa9 0x134c3e848998b6a)) (q (w 0x166c2ad489b8f9e 0x227e28d84b6913b 0x228625485e30c85 0x1f52451c381092d) (w 0x1f12452c7cf09ae 0x229e446879505c6 0x188c29483b50975 0x222630f88888977))) (q (q (w 0x191a454c3b50969 0x15fc41d48ab8666 0x22be0cf8184915b 0x22c63a981090eb9) (w 0x1d42459c69d0231 0xb4245ac75505be 0x126212ec26104ba 0x67c0c348b78702)) (q (w 0x22ee15182bc9173 0x209a45ec5290969 0x1a8a45fc7c50212 0x185c413467d8cfa) (w 0xb7c3ca46a38c1e 0x1ee2460c8850f62 0x1bda461c6190c2e 0x87c1f886c70e1e))))) (q (q (q (q (w 0x10bc21a88a0918b 0x10d61da801e885f 0x1b2610f86810d91 0x1552450c47b0935) (w 0x14a443d48c78bd2 0x1e8416d87ba90f7 0x232e0cf813c9193 0x1ee234fc7250d3d)) (q (w 0x22c645881010206 0xf72466c6170935 0x1a92467c3db082e 0x200400f46a58d02) (w 0xd8c21a48018f16 0x2346238848e886b 0x4f2469c5171151 0x146c25a48d5835e))) (q (q (w 0x2366314864691af 0x123a46dc63109dd 0x1b1c10f48dd8bd6 0x10fe21f85d08d8f) (w 0x21fa46fc8690955 0x21fe09087810fda 0xa8c470c3050575 0x239615182ba91c7)) (q (w 0x1932473c07f0279 0xccc16848e98c06 0x23b6275852c91d7 0x23be0c58185087a) (w 0xf7a478c3870ac1 0x17ac15d48f388c6 0x23de28584a891eb 0x23e61f8888f0e39)))) (q (q (q (w 0x142c47585e51155 0x23f6182835291f7 0x19d247fc1970a7d 0x3436189018e4a) (w 0xc5419082309207 0x3448086f28643 0xb4105490187e2 0x241e15182b8920b)) (q (w 0x122a484c7250de5 0x11c447b490b86e2 0x243e0a584ee921b 0xb42488c5c10ab5) (w 0xc9411849138546 0xc960be8317862e 0x62c0c382f70681 0x19fe340867e922b))) (q (q (w 0x124a340c2af01b5 0x179c2a8491781ba 0xda42ad49198916 0x724104491b8916) (w 0x247e1998912923b 0x248627c80e90919 0x1552491c5e505a1 0x1f3a492c1c90b1e)) (q (w 0x8c2493c7d706e2 0xa8447546358c6a 0x24ae29084b69253 0x32496c4490a81) (w 0x123233ac6770cea 0xdc424946778bd6 0x19de33b82bc925f 0x1efa498c11305ad)))))) (q (q (q (q (q (w 0x177a499c7b706e2 0x240c10f492d925a 0x24d622985409207 0xb42361c6c3043d) (w 0x1bcc1f849378bd2 0xc7c18982308de7 0x24e632b885a863f 0x24ee32b865f10c1)) (q (w 0x5f249ec5b50ab9 0x170c2ae493f8112 0x250e2f286469283 0x324a2c4f70915) (w 0x1232337c6710cde 0x1f7a338c76b09f2 0x13e429e49478cd2 0x18d62d786349293))) (q (q (w 0x12b24a5c3690915 0x247c415494d88e2 0x25462f584ac929f 0x1a9a4a9c14702f1) (w 0x140c43c46a78e4e 0x23fe22988fe92ab 0x1eba4abc3930931 0x2f24acc7a10a16)) (q (w 0x197c414495b80ea 0x257e03e80c292bb 0xb524b0c14b02f1 0x3a415d49638226) (w 0x259e143835292cb 0x14541f8888f0e19 0x223e044895a8a2b 0x257a17ac2f5064d)))) (q (q (q (w 0x146c2a143278536 0x25a603d83de92bf 0x154a4b5c47b0939 0x192a4b6c2bd0bd2) (w 0x15d2325c5750bc2 0x30a4b7c4ad0bce 0x11ac1eb49718142 0x22c0be4973898e)) (q (w 0x25de1c6849692eb 0xc46188831b0461 0xc6e2e485cb1189 0xf7a4bcc5e70af1) (w 0x41c24d497b88d6 0x25fe4bc84ac92fb 0xf5a17cc14905f1 0xda42aa498186d2))) (q (q (w 0x26161d384ac9307 0xf3a4c3c1090939 0x11ec4c3498986d2 0x19fc006498b8c3e) (w 0x263628b84b48cff 0x15da4c7c063079d 0xcc0be49918a8e 0x26562a385789327)) (q (w 0xc424e4997874e 0xfc448486e09333 0xdc4426490986fa 0x92c0f1499b9032) (w 0xd4435499d8066 0x26760dc899c90d7 0x7e20fdc1bb03f5 0x16ac2e841f98376))))) (q (q (q (q (w 0xeee1b183ba8ba3 0xe521dcc3630771 0xd841ce439586c2 0xe5e1b08396873b) (w 0xe6a1ccc3610731 0x131c2fe439b86c2 0x7f60dd81fc8bfb 0x7820f1c1b903c5)) (q (w 0x6e40f241e18372 0x79e0dc81e683cb 0x262a21fc5ab087d 0x16842d9498b898a) (w 0xdfe1ac837e8b67 0xec21bec35906f9 0x6cc0e843b186b6 0x173e2d185ce83a3))) (q (q (w 0x74a1bdc35906f5 0x6cc0ea41d38366 0x12ee09384ba83ab 0x2502478c61b11e1) (w 0x6ac44749418c2a 0x261e30f8986911f 0x10ba4cbc581132d 0x168c18d442f8a22)) (q (w 0x6ce0d985648637 0x322b2c67b0019 0x19e400646738ce6 0x19e635f821e801b) (w 0x87a33dc6c1043d 0x1bbc1f8421f8d8a 0x1b0637883f08d7f 0xfc2362c6f507e1)))) (q (q (q (w 0x1be41f846ef8dee 0x1bc6395862c87e3 0x18b237ac72f0c59 0x1c9c33c462d8e5a) (w 0x1afe39386be8cf3 0x19ca35ac7290d69 0x1ca433d46738e52 0x1b0639486c08cf7)) (q (w 0x1ada34ac7250d29 0x1c9437046b78e4a 0x1ae638f86b88dc3 0x32371c71f0dc5) (w 0x1c7c10f400d8e3e 0x1b1638f86c4843f 0x1a62346c70f0d19 0x1c3c37246998e1e))) (q (q (w 0x1bae38786ea8dcb 0x1c2237bc70f0dfd 0x1c3c2b246f98e1e 0x1bbe38786ee8acb) (w 0x1ab235ec6dd0d79 0x1b7434346ad8dba 0x1a6e36e869a8d0f 0x7a36cc6dd0db1)) (q (w 0xfec00f46dd8ffa 0xd961b2801e87f7 0x7a1b0c361003d 0xd5c00f46ff8ff6) (w 0xd8e1b1801e86af 0x7a1b3c367003d 0x100400f43f587ea 0x1c263cd801e8803))))))) (q (q (q (q (q (q (w 0x7a387c7f5003d 0x1fa400f471f8fca 0x1c9e3e6801e8e4b 0x7a394c805003d) (w 0x1fb400f472b9012 0x1cbe3f8801e8e5b 0x7a3cdc7b5003d 0x1d6400f473d8e7a)) (q (w 0x7600e8404803f 0x10123acc77b0809 0x6420240138026 0x10163c487588033) (w 0x1bfa36ec7890db9 0x1de41ab46ff8f0e 0xd9e0df836686af 0x1c3a384c76f0e11))) (q (q (w 0x1df438f470f8f0a 0x1c963bf87248e3f 0x1ca2393c7750e4d 0x1e4c39547298f1e) (w 0x1cb63c0872c8e57 0x1e6a397c7830e5d 0x1ccc39e47598ee2 0x7e3a7801e8e67)) (q (w 0x25b239ec5e90579 0x231c15c477b8392 0x1daa3c0c1c90eff 0x16344084789860a) (w 0xa94481479b8b22 0xaec0e387b5854e 0xe1c1ef47cd857e 0x1fa623587e58b2e)))) (q (q (q (w 0x4c00c801d1001 0xe2c1ef47ed90a6 0x1c223f8c59708d6 0xf723fac0f7020e) (w 0x1eda3fdc46b0b3a 0xdc440d47fd874e 0x11fc1b04805909e 0x2062404c4991112)) (q (w 0x127a4b6c84d0b16 0x9c405d499f86d2 0x11cc48049a184d6 0x237415d490188ea) (w 0x7b40f989029347 0x236628388d8934b 0x2642066c0cd0281 0xab417c49a783e2))) (q (q (w 0x1484240890e85f3 0x49406d49a98c62 0x51c15789ab8906 0xaac16940f981f2) (w 0x26be278848a935b 0x13c44d8c5070a79 0x26d605180c09367 0x26de187821f0da9)) (q (w 0x15e24d8c4f31361 0x26ee2a389b983e2 0x26f630c810f0935 0x26fe29385210fd9) (w 0x4c00c801d0e4d 0x270e0f782d49383 0x271604480770189 0x1ca2454c1271151))))) (q (q (q (q (w 0x37424d49c7813a 0x272e01a83989393 0x5f424f89cd883e 0x126a4e7c61f021e) (w 0xaa42f649d18982 0x275629384b493a7 0x2002088c61f0221 0x19124ebc125024e)) (q (w 0x122a4ecc25704b2 0x19224edc35d06b2 0x16ca4eec25704b2 0x1c624efc6bf0e2a) (w 0x16844ef49e18dde 0x95449189d893bf 0x19e4365492384ae 0x2796015855693c7))) (q (q (w 0x1bee22b86bf0df5 0x16ca4f3c33705a1 0xaa44f349e98472 0x27ae2d2855293cf) (w 0x15e24f6c5e90af1 0x9544c849ef8092 0x151c2a949f184b2 0x124c1bb890093e7)) (q (w 0x15d24fac9db091a 0x27e621589f78862 0xdea4f7c04713dd 0x14a4430437b8812) (w 0x27f62a3855093f7 0x1bca4f2c1cb13c9 0x104c2ab49ff8896 0x198c3e54a01881e)))) (q (q (q (w 0x11ec4e84a039006 0x27a4364871a93a3 0x168c3214a058b42 0x18ac3234a078b4e) (w 0x2162505c32f1413 0x283642a87d90caa 0x283e32886630fc1 0x283c3ef865b10c1)) (q (w 0x28462098550941f 0x27ba509c61f1051 0xbec1a74a158a8e 0x28662148642942f) (w 0x27aa50dc50d0a7e 0xa410549eb8b42 0x7400c870e943b 0x10242454a1f8026))) (q (q (w 0x284e30c8a129443 0x12d2511c0dd02f1 0x1f6c4e04a258a06 0x102420689189383) (w 0x28961cf8a24944f 0x1542514c50d0c8d 0x19122d0c5a10b4a 0x741b14a2b8c56)) (q (w 0x9462de8250945b 0xa043634a2f8116 0xcd41a84a3184f6 0x4c00c872c9467) (w 0x150251ac833003a 0xcc41a84a37889e 0x28ee17f834e9473 0x231251ec46f0915)))))) (q (q (q (q (q (w 0x11cc2454a3f9416 0x290e37d853e9483 0x12d2522c6330c6d 0x1552523c9d7137e) (w 0x7c41054a498a8e 0x269c21685789497 0x29360f885470b06 0x126a527c2390aa5)) (q (w 0x4c1cc40fd81fa 0x143428386ee94a3 0x28e613d8a3894a7 0x295628685070de5) (w 0x14fa52bc5e511d5 0x11cc4d74a598896 0x296e15482d0935f 0x126a51bc4f7146d))) (q (q (w 0x2702261c47b0986 0x28b252ec5210a4e 0xf72516c3b3076a 0x82252fc06f08da) (w 0x1341eb4a6183e2 0x24c649884b494c7 0x302532c08d02f9 0x2ea533c2910142)) (q (w 0x182c1644a69813a 0xabc1644a6b933a 0xf24215853e94db 0xe8c4fb4a6f8896) (w 0x29c64ed87e693ef 0x852539c5290c99 0xe8c1e44a758382 0x27e64fc853e94ef)))) (q (q (q (w 0xa2253cc04b0761 0x7d416849e393c6 0x7dc16a4a7b8662 0x10a4212857494fb) (w 0x1c9a4fcc9f914ff 0x30c062809d0112 0x2a0e38e85ce9503 0xd6c1ac83c90fc5)) (q (w 0x30c01780c0950b 0x30c0178098950f 0x6544a440c18182 0x2a2e04c80c49513) (w 0x6240c382710159 0x2a3e22083ba951b 0xee2548c5030c8d 0x48444f4a93809e))) (q (q (w 0x16c42a8489f8992 0x2a5e0398364952b 0xdf254cc6630f2d 0x218a54dc66f0dbe) (w 0x11c4431497992f2 0x2a7e23d84b8953b 0x277a550c5b50c6d 0x11ec24b4aa3847e)) (q (w 0x2a9e1b88554954b 0x139626f84e50919 0xb52554c333100d 0x3541ab4aab83e2) (w 0x2abe32f8802955b 0x62a558c50b1511 0x41c5564ab384ea 0x131447b87ea955b))))) (q (q (q (q (w 0xd741ad8aad0936 0x2ad61a18a02955b 0x2ade08683890931 0x8d455cc21f0de1) (w 0xd4c1988333065a 0xc140ca834f0572 0xa8c1f687f70eee 0x1944554834e87db)) (q (w 0x1542554c63705f6 0x2aee1af83590afe 0x1fc255ec6611005 0x11ac2a147f180f6) (w 0x2240508324957f 0x1552192c7f90ef2 0x3c40b64ac18b1a 0xa1c3468699010a))) (q (q (w 0x143fb87771462 0x1e62002c3e30016 0x23da002c00505b6 0x201a042c35d06b6) (w 0x21640180850ca2 0x1b0a078c6511005 0x21d417e81190d3e 0x2c00487f70eee)) (q (w 0x1f9c23d8aac8013 0x122c002400b89f2 0x1ddc1ae89b70016 0x1fac09f83590fee) (w 0x248c00487b30c32 0x200c1a78351046e 0xd7417589d2800b 0xd3c002800b86be)))) (q (q (q (w 0x11ec262887a800b 0x5b60788806827f 0xa4405d4005800a 0x200c0be8325062e) (w 0xd5c07f808900ea 0x65c3ab873b028e 0x1fe43bc818f032a 0x14199816c864b)) (q (w 0x163e587ef064a 0xd740b6c2a30bd9 0x214002432586be 0x2382002cabd0fde) (w 0x1a3615183e381d2 0xd7c1ac81c91581 0x274e12681e08d33 0x29c63ab84f914e1))) (q (q (w 0x1272002cab50009 0x185c31b4aad870e 0xd7431385ec956b 0x8dc4db435f86be) (w 0xd441a789230016 0x2b0e182834e9583 0x3fc0be802f0279 0x2b16199834c805f)) (q (w 0x10f625b843d0971 0x276a563c1a511cd 0xccc1a74ac989f2 0x1b3636682889597) (w 0x12da566c28706a1 0x12d2567c4b300aa 0x23ea093c127076e 0x37415d43b783e2)))))))) (q (q (q (q (q (q (q (w 0x2ab630d8aac91f7 0x1304568c6171145 0x244db4ad388f6 0x248c005823709f2) (w 0x1ddc1a8834f13b6 0x126a004c3330fee 0x1eca005c6170206 0xccc1a783051112)) (q (w 0x1d5c3f384c508f6 0x1f9c23d84c50016 0x2a004c7eb0012 0x2a1256ac47b098a) (w 0x179426582d10ad2 0x3743238649027a 0x276c24785330a6e 0x1d5c0358ad50fce))) (q (q (w 0x63c0cb81950e76 0xd0c199866d0012 0x48c297835906ba 0x3c450188070fd6) (w 0x165578005010a 0x1600286610fdd 0xccc3fb87771581 0x15a606e88e28013)) (q (w 0x1cee230838307ad 0x1262002c0051005 0x36a542c109070e 0x47407a82af0906) (w 0x17f4469801881b7 0x234e23f849a855f 0x1674560c08307bd 0xed439d82ae95af)))) (q (q (q (w 0x4f2157c0730246 0x11fc556473b81ba 0x2b6e04183dc95b3 0x31256ec33305a5) (w 0x278a56fc469011a 0x23923bbc7f70eee 0x7042af47f781ba 0x2b860ca834e93c7)) (q (w 0x5e2571c0730279 0x2a12572c1ad0202 0x2143f74a8589a6 0x2aec3ff4085957a) (w 0x288a55dc5b1155e 0xfb43ab848f033e 0x141ac835d064a 0x18da1f6cabd0fde))) (q (q (w 0xa8c401861706be 0x288c1f687e69447 0x8d43bb43ed9576 0xae434c81970eef) (w 0xc5c129834f069a 0x259419287570c56 0x2af43f787f90ef2 0x201c19982a31006)) (q (w 0xbec55787ff01e2 0x23ec24d469987da 0x1f9c30b84c508f6 0x200c1f682fb0d32) (w 0x280c15180850fd6 0x26004880687db 0x4040bc818f0ca2 0x200c00281550646))))) (q (q (q (q (w 0x1fba34cc3ed0f66 0x228247dcabd1592 0x1f2a450c109098a 0x14191869915ca) (w 0x29c41f687b31006 0x1ecc30c88a10fce 0x2af43f787f307da 0xfb604287eb1006)) (q (w 0x1944501818f0011 0x1d5c06e832302f2 0x22843f388fb091e 0x141ac835d0566) (w 0xfb430a80850fd6 0x8043bb40059006 0x247c0cb834d04aa 0x280c15c8aa90666))) (q (q (w 0x201c31b862b05f6 0xa8c078832506be 0x2af43f780050f66 0x200c1f685b50c2a) (w 0x261c38aa4800b 0x12da042c4811255 0x181c2ad40f18902 0x15844e9855a864b)) (q (w 0x2b621afc5f50c0e 0x185444c43ed81ee 0x1d5e12f85ce8d33 0x15723bbc24b03c1) (w 0x1dc1eb47e78b72 0x4c00e872480ef 0xbe23f5c8250032 0x3fc39242f9867a)))) (q (q (q (w 0x32448147ef81e6 0xb4453d82d5065a 0x23ee1d6890c9133 0x24ae19b83391189) (w 0x1d5201dc03b03c1 0xc5c52249658646 0x3ac33f49d38462 0xbdc0a94a2381c6)) (q (w 0x29c61798230948b 0x223dac7b50575 0x47c46540098c36 0x29165228186954b) (w 0x158a554c48911c9 0x270c0e945c58b8a 0x1b0c2b286b7022e 0x139c37a4aaf8d8e))) (q (q (w 0xaec4338a231577 0x253423885710bda 0x2af41818ab8957b 0x11c42b885ed09ce) (w 0x12b255cc867129a 0x2af608b82d50096 0x237e199850b11bd 0x261a564c50b10cd)) (q (w 0x134c088498789aa 0x193428184aa95b3 0x2b9e2d8855295cb 0x12f2574c2fb0c6d) (w 0x14e2575c64d0c06 0x23e42e74aed877e 0xe7430a8aa091f3 0x121c0be8035083e)))))) (q (q (q (q (q (w 0x2bbe14689709543 0x20c09e4af180fa 0x2bd631485ec95e7 0x23da57bc40b0a01) (w 0x2be650d84250bc6 0x273257dc39f07b5 0x126c0be84990c36 0x1e444758772939b)) (q (w 0x6dc0da86510cc6 0x184c26141b58f1a 0x262608008836f 0x22821f6c4d307d9) (w 0x133c3f444c38c3e 0x1e362bf89948ee7 0x1fc23c8c57f1429 0x15fc4f947e989ae))) (q (q (w 0x3f630f80fc8fe3 0x2022157c4cb055d 0x160c4d348098212 0x26562c18a489143) (w 0x3f24d3c1a11501 0x102c51340fd88fe 0x2a062bf8744944f 0xfc257ec1c91175)) (q (w 0x240a57fc4f109ee 0x95c17380c913de 0xb5410482bd0572 0x6d40f882a31226) (w 0x82411b82b89207 0x240e0f882a31206 0xa8c48180230579 0x7c42c1820b000a)))) (q (q (q (w 0x22842d181c90a8e 0x2c060e782bc9207 0x265a54dc1b51535 0xba41684b0383e2) (w 0x24dc2bb42e985ce 0x15d2582c25904ae 0x2c262a38b07874e 0x12a41e4846f133d)) (q (w 0x287e4248a1e933f 0x1c36360870d0a25 0x12f2585c80710b2 0x54a586c6230902) (w 0x2c3e0c5818d033e 0x454588c2ab05a9 0x19bc34980ec9627 0x8d40ea4b15836a))) (q (q (w 0x2c660c98540962f 0x15542a8823f0b65 0x45c58a4b1b8bce 0x93c5384b1d822a) (w 0x22e40bb817904e2 0x11c08c424f8312 0x12d2138c2d305a2 0x1da026c04d009e)) (q (w 0x143c32140778712 0x21c432248b98c52 0x143c28888c490e3 0x162c1e44a71836a) (w 0x119c22e8012963f 0x17cc303849e88bb 0x14fc205853c88cf 0xc6e0da831a8be7))))) (q (q (q (q (w 0x26923e6c1b50f99 0x6d433749a5836a 0x360da800c8cdf 0x2402339c1b50ce5) (w 0x6d433f4901836a 0x19d60da86748cff 0x1b1a2b2c1b50ac9 0x6d436446c7836a)) (q (w 0x1b0e0da86c28d93 0x19ea33cc1b50cf1 0x6d410f467b836a 0x27d60da89f4843f) (w 0x231251fc1b5147d 0x6d451848c5836a 0x26de0da89b69463 0x2ae2502c1b51409))) (q (q (w 0x6d444c4ab9836a 0x24ae0da892a9133 0x288a3dac1b50f69 0x6d45574a23836a) (w 0x3cc07f8800836b 0x2c8608984aa955f 0x2bdc591c6c50e0d 0x23c62cb88f095ef)) (q (w 0x2312592c5650d8d 0xe62593c6fb050a 0x114c3a54b298b6a 0x111c05f4b2b9032) (w 0x2cb62de824b0bbe 0x93612682450bbd 0x1aea597c66f0d05 0x1922598c1d30aca)))) (q (q (q (w 0x643974b338a22 0x2cd641f801d0026 0x28c259bc67f07e1 0x2ce61a78353065a) (w 0x2cee22583a10791 0x2cf616a85e90aed 0x54a59fc1c90579 0x4f206cc0d909da)) (q (w 0x12d2026c123009a 0xa459844ed8772 0xae25a0c2b90576 0x132c4734b43839a) (w 0x2d160648b1491cf 0x2d1e28485050de5 0x12625a4c36b166d 0x2d2e1c4810709a6))) (q (q (w 0x249615e85e91249 0x8325a6c1f105a1 0xa8c5a64b4f83e2 0xe1c30d855a96a3) (w 0x215a5a9c5ad0b52 0x3dc36e4b558c2a 0x2d660f8891c96af 0x215a5adc59b16a5)) (q (w 0xec2ad4b5d956a 0x16a4112803b8aba 0x11e42f64b5f8b5a 0x2d8e08a84aa96c3) (w 0x5402a8053161d 0x2d9e330885696cb 0x62c0c681a102a5 0xe406a836296d3))))))) (q (q (q (q (q (q (w 0x3fc07983628073 0x215a06ac1ab027a 0x1f0a5b5c7670646 0xa6c3a34b6d85b6) (w 0xbec55a4b6f832e 0x2dce4a182d096e3 0x2d5a5bac1010ecd 0x18dc42b4b57820e)) (q (w 0x16bc5628b7785f6 0xd543ed82790b52 0x260c24f4b798bde 0x16bc17d8b5c9307) (w 0x139c3784b5d8b52 0x19d423c84ab0bda 0x151c3fc82d503ee 0x1bc62cf821f0d86))) (q (q (w 0x1bc408b82cf1131 0xaec19681cd039e 0x1fe42cf834d0572 0x1f6c1518a7b04f2) (w 0x16bc5bb86f186aa 0x2ddc15c4b7b8b52 0x2dec424855d0382 0x20cc16d87c30546)) (q (w 0x17bc5bc885b0c46 0x2dde2d685a90b5e 0xbec42b86150c6d 0x15725bcc5a90b5e) (w 0x16b42d4821316aa 0x16a42d786368427 0x277a5aac85705f6 0x29fc58f4b7b8ff2)))) (q (q (q (w 0x151c2bf8b7b0746 0x21ec42d43a38826 0x1f6c4fc83451452 0x11cc5bd434586aa) (w 0xd14330883e90f7 0xe8c40a84cb10f6 0x124c2f184730826 0x15542a882b7091e)) (q (w 0x215c18185470afe 0xd543ed8b5d104a 0xe7c18d8574868b 0x216c1ea81971366) (w 0xa6c32885dd0e8e 0x15fc1aa87db0ff2 0x20541bb83690a8e 0x198441f84cb06e2))) (q (q (w 0x17d41a28371102a 0x2d7442b882516aa 0xd543ed830305fa 0x216a1a2c2131092) (w 0x16ac2d7833314e6 0xd141a683a38656 0xd543ed8b7704f2 0xd5419987da868b)) (q (w 0x17760758b0087ab 0xa8c53d86c30cea 0x16bc5728791022a 0x1f6c3fc859f0b56) (w 0xd4243dc47106aa 0xd543ed827916de 0x2092514cb67107e 0xc0c17e8b5d10f6))))) (q (q (q (q (w 0xf5442d83550fb6 0x21244198a290656 0x1bc41a28b770426 0xd144198a2907aa) (w 0x84e5b682131092 0x1e341a2c4a705ad 0x1bc601481d087ab 0x21ee11d82430aa5)) (q (w 0xe8c199862310b5 0x21245a988148747 0x214a514c57f0b0a 0x1b22109c21305c6) (w 0x2bfc572c2fd0606 0x2d564348862963f 0xf725acc58316b1 0xb743e14b6d80fe))) (q (q (w 0x1ea413c884916b2 0x184416e8b5e96df 0x23aa308c21316de 0xf625afc1f113da) (w 0x2d9c41f4b6f80fe 0x1e3423c89a4907f 0x2d9e3fc859f11ee 0x27402c811311bd)) (q (w 0x172c36148df80de 0x31c4d286751322 0xe7c46f83af0dba 0x15540e281cb16ce) (w 0x2d4c1c488490a8e 0x89414f87f90b3e 0x161c2858a0b0456 0x184442982130f52)))) (q (q (q (w 0xda41aa87db107e 0x2a8419187c291bf 0x37457f81a11446 0x234424583af0ece) (w 0x11c448688fb1562 0x16bc1b488df104a 0xa7c33687f90b3e 0x18e4297822b044a)) (q (w 0x1f6c41f86110426 0x11b45b7466d86aa 0x84c1158225053e 0x19b6419866d06aa) (w 0x274434832b16d1 0xeec02a88f7002a 0x14b4285866d073e 0x100c1ff822f1066))) (q (q (w 0x18e41158225053e 0x20fc29783550426 0x14b62c38b5e80ab 0x1f6c30888530f52) (w 0x2db2336c3550426 0x19b41cf88df8996 0x89414f846d00aa 0x1561aa82130456)) (q (w 0xaac14fc6731165 0xb5c475805d00c2 0x128c0f88333169e 0x161c02a88150ff2) (w 0x184442982130f52 0x19b613c83550fb6 0x19b441983a716bd 0x214c2c38055102a)))))) (q (q (q (q (q (w 0x1ea41aa87db0c22 0xe9c4bc40558426 0xd5659780668427 0x18461d7811712fd) (w 0x216c336c65110ad 0x84a02ac0551167 0x6545ba48fb83e2 0x25fe07986dc92f3)) (q (w 0x1b0a02ac5db00a9 0x27b416849918d6e 0x44c39d49ed83e2 0x1cee2388867091a) (w 0x2dca550c1210969 0x2a4c09e4ab18a06 0xd145b94a938972 0xd160f8833316be))) (q (q (w 0x8ac0fc821100a9 0xccc324405580aa 0x7c448f893883f3 0xb8c16e87a90f86) (w 0xae2108c6690fb6 0x130c41246698392 0x218c2f38b069273 0x2d4e17d834c965f)) (q (w 0x190a5b3c371091d 0x29ca5b4c50d0b92 0x19e438a4a738c46 0x714140820e96db) (w 0x72c1bc855496df 0x7cc1d7878c96eb 0xf3c207854096ef 0x185c4e84b7b889e)))) (q (q (q (w 0x257e263895e93a3 0x16b42d486150ac5 0x2df617681428b5b 0x2dfe19a832f0d8d) (w 0xae23fdc0830ff5 0x114c3a34b81846a 0xd1442d4b838a7e 0xb643ed4b858f52)) (q (w 0x218a5c2c2db170a 0x17842bb4b8788ee 0x2e2e2b988f69713 0x247c19988690c92) (w 0x216c5c6c83f0a16 0x2c4a5c2cb850f86 0x198c42b4b8f83e2 0x2e145c9c7db1723))) (q (q (w 0x19d25c2c8570ca2 0xacc1724b95822e 0x2e6616f87da972f 0x15da5cdc1f70c21) (w 0x216a5cec25b04c6 0x16bc0f88b7314e6 0x2e1441983a30b56 0x29cc336834094e7)) (q (w 0x19b63ed822f0456 0x29ce48982010571 0x1a825cfc2a3069a 0xa4006c271001a) (w 0x244c15c80470192 0x1f0c15188e510ea 0x20cc1d187f905b6 0x40c5634ba1970a))))) (q (q (q (q (w 0x19b45d087a89747 0x2092336cb910fb6 0x2e9629e876709f2 0x2e925d3c1931291) (w 0x20fc084810112f2 0x8dc13d89b692f3 0x20fc2cf83511292 0x239c3a34ba58f52)) (q (w 0x2ea641f818f032e 0xba45d48ba51271 0x25e41d187a903e2 0x24fc36e49798f86) (w 0x2eae0f887a89753 0x83402e8061053d 0xba41558ba50692 0x1fe45d582d705a2))) (q (q (w 0x20cc1d187a90cda 0x25e440a8939170a 0x1f0c3368b851066 0xb6c5c288330242) (w 0xe8c5a849398f86 0x7241b8892492f3 0x20cc4bc87a8924b 0x25e63ed8939170a)) (q (w 0x7a40e0859d0429 0x1541d189131176 0x16ca5d2c0710fb6 0x11d42a886750e2e) (w 0x2c0424784f70bce 0x16b44248371125e 0xe5c15188bb0382 0x1b7401f8ba5102a)))) (q (q (q (w 0xfe406e80ff01e6 0xc0c5c288330ff2 0x2094182876710ae 0x16b63ed883f16ba) (w 0x232e26580831195 0x20fc0c781ab1705 0x2e9632889149707 0x1d1c04e80590962)) (q (w 0x1f6c41f822b032e 0x112c12a88c48963 0x14fc2f9835109e2 0x20fc3fc859f0a7a) (w 0x4f42588ba89757 0x65c4a9874700fa 0xe8c48981e91756 0x16b446588151706))) (q (q (w 0xc0c17d8b851066 0xc143b3885705fa 0x20fc3368b5d104a 0x19b64bc87db1272) (w 0x19b408983a310e9 0x2e1441987db1272 0x7245bc88488cdb 0x19b65c8866c8e8f)) (q (w 0x242c424c371112d 0x16bc30c8636912f 0x16be42b87c30b52 0xbec1a7819516d5) (w 0x20cc1d187c3107e 0x16be3ed85af170a 0x2b449cc0ff127d 0x25e61ff822b0dba))))))))) (q (q (q (q (q (q (q (q (w 0x2b324bfc0ff12fd 0x17ac4904b5d832e 0x2e5c2d74b6b87c6 0x2de616c85af8422) (w 0x5f24bcc1ad12f1 0x27404b84b5026e 0x51c4bc800f16ca 0x8bc11281890316)) (q (w 0x2e14419840307f2 0x16bc0d6866d0a06 0x25e61958b5087f3 0x25e41fc831d10ad) (w 0x16bc5bc87c30f52 0x22ec3a382ba87f3 0xa8c1fc876701d2 0xfe63d48b790f86))) (q (q (w 0x216c1cf8b5f0fb5 0x4f41e983b88b5f 0x17bc1ff804d093a 0x12d425b85af034e) (w 0x11ec26288790f52 0x20cc28183f9104a 0x61a1e9c66d170a 0x3dc5ab815300a6)) (q (w 0x16bc0d383d30206 0x11ec26284b510f2 0x8bc3d483f9104a 0x140c5c288330806) (w 0xf4e16d81538cda 0x15721fcc4cb15e5 0xadc2aa45af8c2a 0x1d1e485892f0bce)))) (q (q (q (w 0x2e9242dc2fb127d 0x8ac36e885b015a 0x215c336850307fe 0x16b40cf82fb12a6) (w 0x1f0c0a987db1742 0xdc40e946dd87a6 0x344071848f1176 0x1a7435982710006)) (q (w 0xd4412a867b0cf2 0x1b740388aa50962 0x7a40cf83f9102a 0x16b443a891310ae) (w 0xe8c151830305fa 0x167c1e987c31742 0x54c0ff8b851066 0x2dac3e144b18fb6))) (q (q (w 0x1f6c258876707a6 0xf4e0a982df107e 0xf4416d81e70429 0x12740418b5b0712) (w 0x8945ab83b903fa 0x11ec02a83ff0456 0xb7c1a041fd898a 0x21e42f781fd16ca)) (q (w 0x11ec26284b5096e 0x8ac0a983d3104a 0x2e144198403045e 0x20cc090866d0a06) (w 0x161c3d44153970a 0x7f6108885302a6 0x22ca112c5851029 0x7f416d87c3171a))))) (q (q (q (q (w 0x13e4496422b9066 0x1542d485ab032a 0x8be41f81530afa 0x25fc45d807114e9) (w 0x54c2be805501ba 0xf46075867480ab 0x244c0f480551195 0x8ac16d87c30746)) (q (w 0x8940fe822f0ece 0x156108885302a6 0x2e4a112c1c11175 0xb6c0fe405580aa) (w 0xcb41988ab88457 0xa8c43a8abd05aa 0x1fe42cf84ab0a16 0x20fc23880550226))) (q (q (w 0x8bc11587c2845f 0x20ca0fec1fd1732 0x15602a81fd0242 0x15f402a8a291049) (w 0x156108885302a6 0x54e1a9830716fd 0x219c25480491689 0x83a0fec00508e2)) (q (w 0xd32108c0230396 0x19fa115c35102c2 0x2a6c245422f822e 0xf4e1d784ac8747) (w 0xfc41be84df1481 0x1044a643ff8dce 0xebe0f983af041a 0x100e1bb8a110915)))) (q (q (q (w 0x13fa258c4e30bd9 0xeea2cfc6c50e0e 0xf640618441013a 0x16a61f484fe87b3) (w 0x14f421284f10de5 0x11c429f84a90be6 0x16b651385408b57 0x2cda336c3770915)) (q (w 0x7c44508b130b46 0x1d9e18c89648dbb 0x82a3d4c6510fc1 0x189c32147c38096) (w 0x198442247db8c6e 0x20562b785ec8ff3 0x1912412c4090a81 0x18b42f648338666))) (q (q (w 0x2d3c58b820a8c5b 0x159435d81f1107f 0xcee131833a90a7 0x215e01383c31535) (w 0x216e438857305ad 0x54e518815306a1 0x1b56186821f0da9 0x90c2d94879846e)) (q (w 0x73415f48b3857e 0x29b439348cb8606 0x4f40be8073133a 0x40430c8767005e) (w 0x1d543ef88a5035e 0x1ec4496c7d50f9e 0x44c27184f51156 0x24fe1b8854910ce)))))) (q (q (q (q (q (w 0x1b1c0e28a4f0411 0x178431582cf0672 0xfc421686431666 0x1408a85650cfe) (w 0xde423884a90092 0x25e60e2820892cb 0x24fc433840f12c9 0x24fe238848f091a)) (q (w 0x8240e2830f0699 0x17b416582a91462 0x159436b854703e2 0x44c002892d022a) (w 0x24b62a484a90092 0x1ef43e386530f91 0x138c27a892d12cb 0xdc41bc886708e2))) (q (q (w 0xfc408a867e925b 0x124246840f000a 0xeb4238848f06f2 0x24fc49684a910ce) (w 0x24b6238848d091e 0x1f1a49fc0730e51 0x25fe16c87bd0cc2 0xfbc36e492d925a)) (q (w 0x141bc892d07d6 0x124246848f081e 0xfae43384710952 0xfbe013802d1495) (w 0x103c00281151535 0x219c1f783a70092 0x8221f7c4710952 0x241454d492d83aa)))) (q (q (q (w 0x241642b83a703e2 0x28461b983a1166d 0x11c424683ef091d 0x45448243eb87d6) (w 0x71410543ef8092 0xce419b82cf0d8e 0x159457f842d1666 0x12a402481150cfe)) (q (w 0x1b0a514c86708e2 0xce419b82cf12f2 0x10b429f8b33015e 0x19fc33a8aff084a) (w 0x14514811506aa 0x219c23884a90092 0x1f7a4bcc37106f2 0x8042a947a98f52))) (q (q (w 0xaa417882d10bc2 0x80651883470692 0x1b1c1a682eb0bd9 0x7ac16782cd0a9a) (w 0x16cc100820d041e 0x16ac0cb835516de 0x1c6c35480cd0f52 0x45433f86750aca)) (q (w 0x12a4024840f000a 0x13e4278886708e2 0x3364bc837106f2 0x219448480031209) (w 0x103c00280cd153a 0x219c23884a90092 0xa0c10440cd89e2 0xce416786c3038a))))) (q (q (q (q (w 0x14fc5998199066e 0x2bfc3588425085a 0x1408a867f0cea 0x219c23884a90092) (w 0x1f22100c34309f2 0x80416c87c70caa 0xfba066c0cd06f2 0x219c06684a9000a)) (q (w 0x82a066c40f08e2 0xb340e089eb10ae 0xc8c15080cf0592 0x1d942f686190202) (w 0x169c2d287c110aa 0x1241f584f9019a 0x123424784a9081e 0x336002847110ce))) (q (q (w 0x39c27a84fd166d 0xb3633087d48403 0x1f7a1a4c0231439 0xa410742cd859a) (w 0xd1416643eb8046 0x13d632887f887df 0x17b227ec6591085 0x218232ac5a70b4a)) (q (w 0x1ea627a84fd89fa 0x195442bc3ad0401 0x58c238834b0596 0x25e602480c902ce) (w 0xfbe16c83ef0f51 0x16c1e188a50e75 0xf0e23884a90916 0x1b0a452c36b07e1)))) (q (q (q (w 0x1894172427d84fa 0xfc2514c3ef143b 0x1924323842d0c52 0x22ec0e489049483) (w 0x219c2548049022a 0x11c4246848f081e 0x2d32536c005149f 0x1ef253ac3370552)) (q (w 0x2a9651483ef0cca 0x22ce0e488b30ef5 0x83c55cc0b506a9 0x1411b82411667) (w 0x26c0e182b9169b 0x2d4419c83370d86 0xe9c1be83e10812 0x19d43488a230dce))) (q (q (w 0x195400280e301d6 0x6ca5abc4710546 0x29820d9c2a30386 0xae45adc30d046e) (w 0x19544818a750366 0x38c33a86d30546 0x1453680e901d6 0x219c23884a90092)) (q (w 0x29b65528a290686 0x1f1a0d9c1c90365 0x1621f7ca6d07de 0xd0c5ad4059813a) (w 0x29d40d982b91452 0x3a407586750da6 0x21541518115149e 0x12a40248a6d07de))))))) (q (q (q (q (q (q (w 0xfbe002847110ce 0x2a74212840908ad 0x1c0424585390326 0x2d1433f84f91292) (w 0x11c42548049000a 0x292a514c8670192 0x28a4525c0230052 0x191a514c3ef019a)) (q (w 0x822173c62b05ce 0xccc167830d046e 0x29d40d982b916a2 0x293c07586750da6) (w 0x28a449082a3022a 0x12a40248a07000a 0x6ce1f7886708e2 0x1afc37183a106f9))) (q (q (w 0x103c27f87030e0e 0x19c22a80b487df 0xa0c13e40b5841a 0x16d42cb855e84fb) (w 0x9541aa820a8507 0x1433a86c304fa 0x16a61f085a88da7 0x1154058c0b10515)) (q (w 0x1455c820c8517 0x1c1e10380b08dc7 0x28a610481eb0d85 0x1234247840f1535) (w 0x22660f88898949f 0xe8e1f085a90745 0xbae27182eb0de9 0x29b607581c71175)))) (q (q (q (w 0x11c457e83a7149d 0x28c45144a7594da 0xa8c15c830305fa 0x2296452848a9453) (w 0xe8e33f870b0745 0x1b8a05ac0870169 0x2d605a84150816 0x1a2c33f870104ba)) (q (w 0x1433986850cea 0x2a9404d80b4954b 0x1a44345867f0e02 0x7c433986850cea) (w 0x21c14540b5800a 0x105420580b08517 0x2c14103809b0516 0x1a2c33f8701016a))) (q (q (w 0x6740f886cf0d22 0x2d600286750d62 0x1c1a103c2610135 0x102420886e3160a) (w 0x67405a848b1536 0xa8c32a81c31132 0x81c0f886cf0d62 0x11c407483a316a2)) (q (w 0x2d600286750d22 0x98611b82e90da5 0x7c405a82090572 0x2d623882a30caa) (w 0x2c21d1c0051665 0x2d2058c3a3040a 0x29b453a83a71206 0x2d608b8115000a))))) (q (q (q (q (w 0x1f04345c2d90fb1 0x242c2d082008da7 0x6440b7470786e2 0xf94429814506aa) (w 0x11c44bc848b1536 0x45c08a86750d52 0x135c3fe4aa5800a 0xf0c39d82d90f7a)) (q (w 0x2a6c20486e3031e 0x8040f8805b0916 0x11c425488530136 0x45433a869103fa) (w 0x1cee0028867022e 0xb2c274815d0695 0x57644c81910bca 0x12a405a897f0785))) (q (q (w 0x22821a5c47110ce 0xf0e33f87230b9e 0x1ff616882ef0bd9 0x2a924bfc9f10785) (w 0x195436184110476 0xcc41968a9b0412 0x8ac24582cf0596 0x45433a847112f2)) (q (w 0x24b2115c005022e 0x104439d81f1042e 0x1aec54d83e107ce 0x45c00281150aca) (w 0x283442b421790ce 0x12a411582170916 0x1408a81fd08e2 0x214a10bc867022e)))) (q (q (q (w 0x454002828706aa 0x33454e8217022e 0x219c23884a9016a 0xbb40b7422b8366) (w 0x9f415482e905a2 0x214c0f88355015e 0x19d42448a9b0822 0x215c24540af800a)) (q (w 0x85c11586d3015e 0x45c08a8005153a 0x12a405a80cd03fa 0x5be0d9886708e2) (w 0x85e23883a10e0d 0x1b8c2f2815b09d1 0x1154131826505a2 0x7c433f87010786))) (q (q (w 0xd2c0c780051142 0x168c1aa81c502ba 0x22845a786dd0412 0x45c0fe821703e2) (w 0x3342448005022a 0x219c23884a9016a 0xeb40b783770366 0x283a0adc4710952)) (q (w 0x7f40ad848b12f2 0x12a40d980b5019a 0x56e002886708e2 0x6cc0b783ad12fd) (w 0x45408b84710952 0x292c0ad800510ce 0x219c25480b5019a 0x194442a40b588e2)))))) (q (q (q (q (q (w 0x45453a415b90b2 0x12a443380050092 0xd320aec48908e2 0x28a410682b7059e) (w 0x19d42d5819706aa 0x1406480eb0aca 0x219c23884a90092 0x5bc151865482df)) (q (w 0xd1c539416f88e2 0x28c42d582a505fa 0x32407585650cea 0x11c42548049000a) (w 0x2a74433816f02b6 0x56e238815d091e 0x28340b7c86515fd 0x5742478a2302b6))) (q (q (w 0x11c42548049000a 0xa0c3e7415b90ce 0x2a6c204853882bb 0x123424580c901d6) (w 0x12a4024800502b6 0x2d454e886708e2 0x19443e3415b8366 0x292c0fe42178f92)) (q (w 0x8ae06680b509f2 0x6540fe426582b6 0x11c4245853d0056 0x14ec0c983548597) (w 0x1454d840910a6 0xac02481fd15da 0x219c064848b0952 0x56c06680b508e2)))) (q (q (q (w 0x8ac0adc90304ca 0xb2c0d98a0e83fb 0x56c06681fd016a 0x3361d38818816b) (w 0x56e1b583a91421 0x1f0a0d9c5cf0af5 0x2ddc33a41fd808a 0x11c020820a8457)) (q (w 0xf220fec1fd095a 0x198c3ea4265874e 0xcc3bb42ed8cc2 0xd2e57482ba8067) (w 0xeb60e18309057d 0x1c0c25681150cdd 0xf0e20784ff07de 0x15ea1f7c11501a5))) (q (q (w 0xe9c1f881eb0862 0xfbc527867f036a 0x1954536830102be 0xa8c15d84e5157a) (w 0x11c4246848f081e 0x12b229dc8bb0386 0x19d41d385ab822a 0xf0c2848b471212)) (q (w 0x123c272840f0a76 0x2af432a8a6d091a 0x22621e1c4710546 0x159432a8a290386) (w 0x2af41e180e30cea 0x29b400284710546 0x15ec13185ce8a77 0xe9c383c1f116a2))))) (q (q (q (q (w 0x19541f483e507fe 0xffe39184710546 0x10c439dc1f10af5 0x1c4428987778856) (w 0xffe51183ff0f87 0x7c45a886410af5 0x6741ff8b5710a7 0x38c33786af01d2)) (q (w 0x288c3e143ff800a 0x2aac25388528f87 0xffc24584df0f86 0x29b405a83c30a76) (w 0x1423882a3157a 0x14ee2538aaa87ff 0x1c1a0aec15d0fad 0xffc284850b0a76))) (q (q (w 0x141e18a230e46 0x11c41518abd016a 0xe8c102828a8787 0x1a2422a8b4d010e) (w 0x26c002866f0d96 0x19cc34781c903d6 0x1abc0ce837106ee 0x2472145c0050cde)) (q (w 0xa2a130c1c904c2 0x19541b882610e02 0x2c2145c4710546 0x109c2198b4d010e) (w 0x67413081eb0516 0xa8c32a837106ee 0x288c07481c908e2 0x19bc36586af0d12)))) (q (q (q (w 0x13fa043c00501c6 0x122a058ca0109be 0x72423880b1010e 0x14511870b01d2) (w 0x2d1c57f866c810f 0x19d451480870a12 0xae40718a230aca 0x2af41e181c91176)) (q (w 0x11c41518a6d0caa 0xf2a043c0b5000a 0x1ef2058c3a900ba 0x1b9435d419d8cc2) (w 0x11c1e6883f06fa 0x10ac21384ad0082 0x11c25642618002 0x1aec1d4805d107e))) (q (q (w 0x413086ef1212 0xa2e300855a84c3 0x1ec2100c0e10401 0x194c41e43a38cca) (w 0xea63bb8b0b0e1a 0xea21e1c1151359 0x1ddc38643a9868a 0x82a1ffc005141a)) (q (w 0x2c4c33f802d004e 0xfc422ac1f10867 0x14238826109ff 0xea41ff868b0a22) (w 0x123c20784e5033a 0xea60028471091a 0x13fa1ffc65910c1 0x215413084fd0a22)))))))) (q (q (q (q (q (q (q (w 0x123c272840f0752 0xea60028471091a 0x7bc2568045107d 0x13fe35a8673022e) (w 0xd3a2e1c5c303c1 0x1ea232ac16702c6 0x154118466d868a 0xc5e02a83168463)) (q (w 0xc4218fc055063d 0x154190431180aa 0x4e02a80128643 0x7200cc0550031) (w 0x154528401d80aa 0x1abe02a8a2c8d13 0x274a157c055055d 0x15422e46cb80aa))) (q (q (w 0x15602a824e88bb 0x9f2127c66d141d 0x19d41aa820513ce 0x190439d4205800a) (w 0xb24150853b05a2 0x8240e0815d0632 0x1a2c1f8836b040a 0x143c06e866d0c32)) (q (w 0x10cc1b4824f0a22 0x184433786b3107e 0xac0f88b13000a 0x7fc05a80870752) (w 0x5741d187bc82bb 0x5760ff866d010e 0xd2458a86d30401 0x2c4c308815d0916)))) (q (q (q (w 0x19b4127851103e2 0x21c05a84710752 0x1ff20aec1ff000a 0x98c16842058552) (w 0x1cec2bc85cf0bd2 0x81c371424f83e2 0x93c25380af05ae 0xdac20883550326)) (q (w 0x142c28483f10812 0x2c5405a815d0a0a 0x13fc34784330e46 0x19bc359883f08e2) (w 0x21c0028b130c22 0x2be0ff802b03e2 0x81e2d189050e75 0x2c4c30880af07ce))) (q (q (w 0x3b2057c00503e2 0x7c4127cb130692 0x13dc50686bf0d26 0x11c4057848b09f2) (w 0x142c2848005010e 0x7fc05a815d0a0a 0x98422a8afe815f 0x123424784f7141a)) (q (w 0x140438471015e 0x574282850b0a12 0xfc2057c1ff016a 0x2c5433f8195104a) (w 0x2a6a13ec02b000a 0x150441f8409078e 0x13e40ca86b30916 0x141a48b150cde))))) (q (q (q (q (w 0x10cc10383f08543 0xa84246848f09ee 0x2bc0f88b130c22 0x11c40ae85090a0a) (w 0x7fc0028087016a 0x57616c87de815f 0x46c39442078f8e 0xebc35c8b168543)) (q (w 0x3b458a869703fa 0x7fc002808708e2 0x7fc04382068633 0x4c3ac4207815e) (w 0xc665c7831886ab 0x9f21d1c3310d8d 0x122c20480e104c2 0x65427c8541091a))) (q (q (w 0x2154002808708e2 0x19b405a85050a12 0x9f6057820703fe 0x1234245802b0631) (w 0x10ca18cc27d08e2 0x7c4127848f04c2 0xc6427b8aff0d36 0x19b4284850504fa)) (q (w 0x11c4057820710aa 0x7fc0028087016a 0x8ac00386dc810f 0x1e2848505168e) (w 0x7c4102833b07a9 0x1b6c23885471142 0x141bc8b8f0456 0x2d404384710916)))) (q (q (q (w 0xce453840af83fe 0x7f415482d7038a 0x19d408b8abd03de 0x2bc28785110de6) (w 0x122c1bc8377171e 0x7fc00280b508e2 0x2dd436e40af810e 0x151c5268b770806)) (q (w 0x137c043800508e2 0x2be0ff80b5015e 0x122c1bc8377000d 0x21c00280b508e2) (w 0xde4003420583fe 0x21c0ff8005016a 0x2792103c20509ee 0x123c003821113d2))) (q (q (w 0x13dc3778719040e 0x11c42848505040a 0x7fc0438005016a 0x2d600e8728800f) (w 0x2112102c00709f9 0x81400382078ca2 0x1c3308204800f 0x21a003c0af068a)) (q (w 0x1e00385a31142 0x1eb2043c2a31579 0x109c1e440af85be 0x21c51142058856) (w 0x1c16f87ae8423 0x16744bd422b8fc2 0x641aa424f8106 0x7643f34261803a)))))) (q (q (q (q (q (w 0xf94289427d8b32 0x74384431987c2 0xcfc118433b8026 0x2a4522818a86ab) (w 0x11c410843a9823e 0x21dc4ed87c70423 0xf5616d87ac875f 0x141428483af07e1)) (q (w 0xebe00389db07aa 0xf86236829b07b1 0x20643a585990106 0x15040c78197109a) (w 0xebc1bb840906d6 0xda400384a30f5a 0xebe50784710916 0x2d21eac00707a9))) (q (q (w 0x2bca05ac0130032 0x8d41a643e589ae 0x1b0a1f3c2b91682 0xf9c17e830303ea) (w 0x266c2a4857b059e 0x10c4256811307ca 0x1eb4238870d0856 0xc6433a8843000e)) (q (w 0xb5218cc7110546 0x6ca219c4a70ae2 0x6ce15183e7059e 0x115617e83030d8d) (w 0x266c2a48a7b0366 0x10cc256811307ca 0xc641f484e70bda 0x1dac3918565035e)))) (q (q (q (w 0x38c10880870546 0x1eb43e3884301d2 0x37400283af000e 0xf54246848b0056) (w 0x1fea0d9c471141e 0x16d42af431989ae 0xcb431643af8b32 0x32c1e184ad0866)) (q (w 0x32e00280ed163a 0x1ebc076c6510365 0x93a1eac2db000e 0x2bec256424f89ae) (w 0x32a1f4c113025e 0x1bbc1f886950422 0x14142848471168e 0x67c0d487608197))) (q (q (w 0x166c1f0874c8867 0x150440d81970106 0xddc204836b109e 0xda400284a30196) (w 0x1c3d7848b0056 0x1f24074876d033e 0x11c450783d5091a 0x6cc07687f901da)) (q (w 0x67c0d287308197 0x6ce0cf875081db 0xb6c1eac6510f59 0x139e10b83e1800e) (w 0x13f614782950461 0xfba27fc59d042a 0xb433a83c316fa 0xa8c10882bd091e))))) (q (q (q (q (w 0x14ee3568471010e 0x5e404581490461 0x1bca308c31702fa 0x142457f84f70a76) (w 0x137c27384f9000a 0x288c247462d8196 0x1c34289840f0e22 0x14ec382451389be)) (q (w 0x137c28985a90e16 0x14289c471010e 0x1a2e16f87d48cdb 0x1e8c151866d07c6) (w 0x139c06580070c5a 0x19b635981d28c5b 0x6c60d881af0ea9 0x2ca347c2df0f9d))) (q (q (w 0x17b234ac23d046a 0x144c06545718ae2 0x139c002862d0a5e 0x17b42a681d28c5b) (w 0x19fc33786f50d66 0xc040af830907de 0x22ec15d848f005a 0xa8c002862d01d2)) (q (w 0x1c23884e7010e 0x1f820afc0cb09be 0x139e3d783ef85be 0x1c316c2db0f5d) (w 0xb6c3e4469782be 0x2bfc5a3853b0d37 0x137c28484f909ee 0x201c00387af0196)))) (q (q (q (w 0xf8c1f7453b82be 0x1a5c3e482a30a26 0x57c3d788070a76 0xf6a065c0070196) (w 0xb2c246415f8b3a 0xbac2f642cb88e2 0x293c175c67f0a9a 0x22ec472848f005a)) (q (w 0x8440b743ef8546 0x219c08a83ef0a27 0x11c404384a9074e 0x14ee32887de87df) (w 0xaf415d8b0105d5 0x1c0422b42eb891e 0x288c2048425077e 0x14e424582cb032e))) (q (q (w 0x124002853d10ee 0xb2e43384710952 0x19443d682db0f8d 0x283c16583ef000e) (w 0xc5a1f7c0050196 0x234062817d051a 0xe741ec454d88ca 0x1521cec54d138a)) (q (w 0x1c46043d9828e 0x1a5e0a387588a9b 0xf861f783e112c9 0xaf4175802d149d) (w 0x2d0a356c48f091a 0xbf436346b98606 0x194442146d39682 0x1e5a36ec3ef0db7))))))) (q (q (q (q (q (q (w 0xe9c347465d8cba 0x44c32e84a907ca 0x37407481b110ce 0xf84065800708e2) (w 0xbac59841b18dba 0x1234247802d0476 0x219c08a88bb0576 0x11c40d882a3010e)) (q (w 0x141f080cb000e 0x66e059819a8363 0x33232ec6530f59 0x1974329811307ca) (w 0x12a421980dd000e 0x32c43386dd08e2 0x3361f783e101d2 0x2cc219dc0190675))) (q (q (w 0xaec175802d0606 0x123c15181151176 0x12a402480cd091a 0xf8400281b110ce) (w 0x336065800708e2 0x8aa0d8c4f90ed9 0x334316422b819a 0x5bc16542eb800e)) (q (w 0x1c3d783e5108a 0x12451180dd0226 0x67c40384710952 0x1db4065822b10ce) (w 0x33417587c901d2 0x5bc1d3881a82df 0x33406584710952 0xa8c08a86ac82df)))) (q (q (q (w 0x11c42548049100e 0x33417587c910ce 0x12a41d3816f0196 0x2b9a065c4710196) (w 0x18fc2b840cd8382 0x62a0b7c2d305aa 0x19fc452422b8656 0x46c1ec42018402)) (q (w 0x39c07082008597 0x11c442d84ac8403 0x2b8a175c0cb0666 0x8c1e543d989ae) (w 0x2d221f0c373091e 0x19843d643ef86e6 0x142c316c7a30ae3 0x2dca32ec0070196))) (q (q (w 0x12a419986490ae6 0x1974356c0cb08e2 0x8d41a946dd8a9a 0xb2e00d82ca8dc7) (w 0xf8424782011639 0xccc1e1847107de 0x80608b854d0196 0x100a36ec2db0db9)) (q (w 0x6a455f46f58a8e 0x129c10087b709ae 0x143c28882eb0f7a 0x1ecc35685030a16) (w 0x806065854d0dba 0x1040c884590799 0x51411e84ad02d6 0xa940e983ef02b6))))) (q (q (q (q (w 0xc141f182bf054e 0x142c100800708e2 0x1aac36086fd0912 0x103c1f886bd0d8a) (w 0xd6406585110a1e 0xd320a2c37106e6 0x232c5bf8a7113b2 0x1794152802d06fa)) (q (w 0x51418283e3057e 0x1b7c37784890402 0x143c288840f0d7e 0x103c2cf83590196) (w 0x32c288850f0a16 0x93c3e7414586b2 0x5ae20583c882b7 0x45433f83ef07e2))) (q (q (w 0x21c1d384ad07c2 0x143c100800508e2 0x5ba175c0cb0a22 0x66c1a8416f894e) (w 0x66e199892304ba 0xf861f383030da5 0x1a0c034819b0dea 0x159420584150d62)) (q (w 0x3ac2cf86750cde 0xf8c1998005091e 0x144428781450546 0xbac0b784ad022a) (w 0x1c06582a3010e 0x1a3a0a2c4710402 0x3a4219840b87ca 0x1166297841581ba)))) (q (q (q (w 0xaf4207802d166d 0x4540a28459091e 0xbac0b784ad0226 0x21c151850f0a22) (w 0x804065800508e2 0x1054247416f8a5e 0xce452042eb8a5e 0x8ec33f86750d86)) (q (w 0xaf420ac2e7005a 0xbac244840f1552 0x219c0898115153a 0xa8c0b7888b0d5a) (w 0x32c0028471010e 0x514345416f8402 0x5160b780cb0a16 0xaf415d840f0829))) (q (q (w 0xbae00282a3091e 0x90612082370165 0x66412086950571 0xce419b853f0d86) (w 0x2bfc5208425085e 0x222c00282a309ee 0x1a434582418d62 0x84433a866f0d06)) (q (w 0x2a7417580e901d6 0x222c3568867022a 0x21c003816f028a 0x804065800508e2) (w 0xccc0cd83e0828b 0x56a0b7c0050546 0x10240b7868b05be 0xfc403483770822)))))) (q (q (q (q (q (w 0x142c287851107de 0x122c1b480cb000e 0x1ac42b2821101d2 0x3ac33786830cea) (w 0x12340718005010e 0x56e1008471028a 0x374219840b0d15 0xfc42a38af482df)) (q (w 0x14e4212840906fa 0xe9c089816f0337 0x56c44586ad10ce 0x3a407582110dce) (w 0xa8c0a2848b091a 0x804065800508e2 0x1c220adc65d028b 0x51c26b83d9005e))) (q (q (w 0xc7412081790f46 0x19bc34187ad00d2 0x3ac10887510cea 0xbac3ce80dd01d2) (w 0x222c2388087153a 0x69c43381150226 0x140ad86ad0f2e 0x51400382010196)) (q (w 0x19940cd87a2805f 0x8441d386e70f5a 0xbc245848d01d6 0x56c44586ad0f2e) (w 0x11c41518007028a 0xbe10080cb000a 0x1c3d382db0f81 0x169c0b64007805e)))) (q (q (q (w 0xbc00385a508e2 0xbe207859e800f 0xbe2065c1d91281 0x24d20a2c2310c6a) (w 0x16642ae415b832e 0x9ac0c5416d8b6a 0x1e4038872882df 0x80612982308337)) (q (w 0x9063a9831d0f61 0xbae18f89750289 0xbe60ff8007114d 0xc762db83830abd) (w 0xa821ecc2a315b9 0xe2c2af42a1823e 0x15e21f0c59b03b6 0x218a021c3cb0086))) (q (q (w 0x2bfc245440b8a16 0xb8c003885c8823 0x10be0fb8b24882b 0x105422cc6611081) (w 0x194442f44a7800e 0x144633187dc89af 0x32a2a6c4f70635 0xb4247459f8c02)) (q (w 0x1aca2d2c2bd149e 0x74c27881430d4e 0x454069830305fa 0xaec15e848d0006) (w 0x11c449082a30b4a 0x1f447f874881a7 0xaf418181d28287 0xa3411846358576))))) (q (w 0x142c26b428d8526 0x197600384a7082a 0x247c48685730c91 0x135a332c65110be) (w 0x105417c86650666 0x129c00381ff1102 0x26440e942f98cba 0x82b)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,66527433515093),(4,125908511531209),(5,1139529467276443805),(6,25994340371182922812669956),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(23,262472305979671133940831764508),(25,98967322140813),(28,7342691439533838475398),(29,604186074354943536044875022504),(33,3837364160231941636103),(38,8191327264454791561351),(42,67101360454354063468970132),(44,7305658333200229924999),(59,65289853509024612403519621),(66,1108005919353659542),(67,47834259169287),(87,16913014824),(88,3837314620635906121735),(90,138553096519884),(96,515044718053547161499015979150),(101,9335097462319832473769),(102,1067443828376248418),(105,136129065422604384577782659207627224023046),(106,534850247008262334054359171206),(108,116010960257179),(109,118209647952019),(118,10804756496),(120,9076798003793396162710),(124,118209647976595),(126,118761551470739),(136,7969952822025367494789),(147,999917878962151559),(159,17114521813),(161,614069341656375695916921331777),(162,77075957791451526288654493),(169,1000293939048362536085582250013),(173,436899746289295377),(174,16912916544),(175,7969898772232433639560),(181,3837341644433029382212),(182,9335151505515360886948),(183,8191151602079091572878),(205,138549807693961),(206,139100301295668),(216,9371648620262064889941),(217,92369781587996),(218,144296340689158281091032394228289358675972),(219,136903627808916),(232,10773132750418941878276),(233,10773348923201055662084),(234,10773348927599370608644),(240,810742502202318980),(241,1026915284316102788),(242,1026919682362613892),(243,1026919682631049348),(252,69826371108929),(253,11275657350),(254,3837314625581896466439),(256,102266125434927),(258,468426593351049284),(259,139103254331488),(264,15089828512195668254741),(265,468426044132106278),(267,12080627764),(271,1806001728584532012),(274,11073396756),(277,999887088273965119),(279,15089828501747421822980),(280,102266259734690),(288,9334903780586948034588),(294,1071984268623061157),(295,123708548612265),(296,9334899274795613192332),(302,3355828239),(304,981897982156111924),(306,468422195371647044),(312,1252047979570151442),(318,1099004218327802025),(321,1139536613296603300),(325,9261364533069216522436),(326,837766848812695697),(335,3173137230899041058820),(336,16912670852),(343,1031448024156020871),(357,999887088743776403),(358,12885688384),(371,69825297096763),(372,4094124070),(373,631404130349078110930734317713),(374,16979329088),(378,9298023808193998979227),(380,1116985623300464725),(392,869298643609600157),(395,1139514621251829917),(396,123708548628649),(397,38387490355314592152240172),(398,1044961021390299300),(399,851279847053607069),(400,1139514621721690274),(402,9003074085041039106244),(403,936841641964216462),(413,981897982156013608),(418,572014333119701033),(420,468396903785209861),(421,76473782561670205083631636),(426,1148522920823586978),(427,80273342496835),(431,70126147096801536703266948),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(445,11953868506667541897220),(446,11953940561512800755716),(447,11953940565911115702276),(458,1026937276964864197),(459,954875284611965060),(460,1026932878649892996),(461,1026937276696404100),(462,1551059111195553038926503613100296593391296822814402814088),(465,14905446628856175214636),(468,67103426701361150826791047),(470,238715522013962260),(471,1139536612960837796),(472,12027664488512367419398),(475,572010484829003817),(476,113263121064070),(477,117661570228358),(481,5838979091),(488,119989023840511190087385094),(489,47834258915335),(490,17114136616),(492,69823350874134),(496,1062975419631083653),(497,382841706011574301),(498,8301940149613870891156),(499,16616688747296235092697038377055305734),(500,70125114011554672592740434),(501,468400752277233669),(502,125908377215123),(503,2150158272886700121074969509773318),(504,15053020595190753755202),(506,923326993851793540),(508,7933005268139679858836),(509,932334193106534532),(511,16913277054),(512,986377388634980484),(513,3837377684775725842509),(514,119860593524899),(517,572010484829143113),(520,1010191112170141293344006373442),(522,262473513614020486333089488900),(535,262463237744553761985037221892),(537,10805313564),(538,7933005284632488460420),(542,9076770979996205965462),(543,139654017376430),(554,14905446628856040955950),(556,139104864895072),(558,1013429776952729733),(563,124808865546388),(588,118761551593620),(592,1130537661385842836),(600,441403896880578610),(602,999917878962077846),(605,1148536666665328775),(609,14430150837),(619,139104864944248),(620,119305065365576),(626,52232909922324),(627,139646432968744),(630,67103352950438944727810182),(634,16979574880),(638,102266461036706),(639,60755385385630143480086664),(648,139104864895040),(649,2150175606465433851071745573167125),(650,311992929939422362203222278210),(662,572023677827686441),(669,17114333248),(678,2576140871672366123685496119312428),(687,1062977070777794724),(690,1823994134176776196),(692,81917978779677),(696,15100870696),(719,9335183032362221281449),(720,58830852235332),(722,16617074155171688346047988177509171206),(724,1567305453124837404),(725,47834259308563),(726,31435797989182994966487072),(727,9335115478367811158180),(729,200118431744044),(737,76473302878739515617616004),(738,73752924623204367514050724),(743,1648386740299874350),(744,139654017433774),(750,454910295165779973),(761,53332622811168),(766,1013428127551529110),(776,76470978287234057325674641),(790,11275075624),(794,722987208486467894123423760388),(805,4685968447862150316094),(810,418870503634346005),(820,454896551270432809),(822,14315123785353289572356),(823,1751936540138848260),(824,9297861628023502684180),(825,1769950938648330244),(826,1787965337157812228),(827,414377898519330836),(828,1751958533056086060),(829,1769972931565568044),(830,3318039),(831,1842008532686258180),(832,7748447747163028619411),(835,3350793),(836,8412697195593711812805),(838,46733606690845),(843,6641535016898080571444),(844,1139538264443338948),(845,139649319157812),(847,3252503),(849,139104663568468),(850,3350807),(855,65894390187793823386845316),(858,3219749),(859,3252517),(860,454899300049502253),(862,3350821),(863,14352044320389790793794),(864,14499618272979467206722),(865,1783483730447679532),(866,14794766178158820032578),(867,1819512527466643500),(868,1842030525603495980),(869,76473561164678446676459677),(870,14462468055461750177808),(873,4504894826443449099792238202545015585224409094),(874,32038895677780574146494492),(876,3350845),(877,17114595424),(880,3252549),(881,292766964148117536),(882,3318085),(885,3318087),(887,14942340130748496445506),(888,10773132750418941878293),(889,14610298737421724516418),(891,3318097),(892,3318109),(893,262470492148165809933201719312),(895,80273342496875),(900,756685010740740136),(903,1026900988382969956),(911,900800198816596040),(914,954843394345042004),(915,864771401797632064),(916,138548264091780),(917,1143994578694602878),(918,963850593599782998),(919,1008886589873487968),(921,657604719426961424),(925,60480119423017),(926,54429382639636),(931,257522056942888122233301475381),(939,1648386740299874343),(940,810728206269186100),(947,1139514621720789020),(953,1031448024021803144),(957,3984965149811403989012),(959,3837377668281373466660),(960,3837377668281373466665),(964,1134992872366907445),(966,66527232049190),(968,66527231664135),(973,1026930674324283433),(986,2150098844208105591415719610859524),(998,2150098844208105591415721020260358),(1005,76473561164686140237529182),(1010,8449581680390435315848),(1012,125909182521477),(1013,981901280825409620),(1014,1117012568181407864),(1015,954849442665644116),(1016,66527702065188),(1018,959359089606967336),(1019,9999712309),(1020,139654956302432),(1024,1116972980930379896),(1026,9371972920119111884869),(1028,7969952806079831261316),(1034,549500182937878567),(1049,69827176546369),(1060,3837377677628765970468),(1073,51682885648457),(1074,53332153090127),(1075,51682885672982),(1076,69825297276990),(1077,108313439240333),(1078,57179302576150),(1079,51682885574678),(1080,69826370846742),(1081,51682885394454),(1082,4161183766),(1084,32038895677780574347837468),(1085,468429893160902701),(1086,6936791011218812985484),(1087,10134519894),(1088,8053588008),(1089,130304208306228),(1090,12147228712),(1091,60480119676998),(1092,118761551708341),(1094,12147687464),(1095,936835043887792261),(1096,119303454752840),(1097,119303454769224),(1098,64987179143083960426365063),(1099,3837377681477190885412),(1101,977386677893398592),(1102,73753182891143743537709225),(1103,135255031472338),(1105,9002984002601856114889),(1108,999917878962102407),(1109,69827176415297),(1110,1026943868463816800),(1111,855770251199168654),(1112,81919253839900),(1113,110016086962603933848379412),(1114,85766202261532),(1115,972894631259349140),(1116,69826371084375),(1117,3557064724),(1118,1148536666665304214),(1119,1116974629257904180),(1120,4295393320),(1121,139104663273524),(1122,262470492037476332793191841836),(1123,468429891147554852),(1124,117653515960360),(1125,454899300049461268),(1126,1139529467276443796),(1127,8560262140434176327816),(1128,47834460618772),(1129,1098997070629601427),(1130,8302007697010540576904),(1131,1013428677844189334),(1132,69825498669118),(1133,1139532766213980314),(1134,46733808001044),(1135,8560257638483816398993),(1136,292763116192899092),(1137,35737684910100),(1138,4026966036),(1139,7933005263191206428817),(1140,9408947493956988068030),(1141,69823350849574),(1142,9371954918370892693659),(1143,628941247698974383220416757902),(1144,1031448573777617060),(1145,8560262140434176311432),(1146,45633759518740),(1147,572010484829143110),(1148,311994441502525245713119985710),(1149,468426044132106281),(1150,292763116058705949),(1151,436900845800923153),(1152,262468981064678267941168398340),(1153,6778429481),(1155,4026966052),(1157,454914145604223049),(1159,1126021967331868829),(1160,76473561146694288360972484),(1161,4161183782),(1162,76774980764684476340158606),(1163,81919790981188),(1164,3984965149814021595204),(1165,604186074354943536038968729682),(1167,69823350874150),(1168,436895898602479645),(1169,8523227183),(1170,3726625148993387438100),(1171,8412616123095850721344),(1172,98414814044198),(1173,314468809833471633322033012780),(1175,454914145604149268),(1176,8191327264457340993574),(1177,8412616116498780954676),(1178,436899746289025041),(1179,6644285478),(1180,846764701413154949),(1181,2039934),(1182,9335151507164830122148),(1183,1135017616814973060),(1185,69825297104947),(1186,436895898602676292),(1187,16913473600),(1188,436900846605959197),(1189,108308070047826),(1190,47834460635158),(1191,9371900798749305643046),(1192,47833453846550),(1193,846764701413179539),(1194,9408812373322977427551),(1195,1031443076219043973),(1196,9371909852130196578344),(1197,7674566190327676371077),(1198,16711843924),(1199,1013428127618637984),(1200,986391683225854100),(1201,10133848102),(1203,292766963879641105),(1204,8560262142083443753093),(1205,9002984003701568995476),(1206,1135032463845695593),(1207,495453139454443542),(1208,7674638264415596716168),(1209,8302003217603390636168),(1211,9003042551046480740557),(1214,1098997070630109317),(1216,7969930299079226622021),(1217,604179122219459154038571679780),(1218,47834259333142),(1219,1121513419298078901),(1220,887266306565939208),(1221,118211795779765),(1222,8302021240249378193558),(1223,3837283095438514528273),(1225,6936718953624775065733),(1226,55529900941348),(1227,55531176271910),(1228,73752444949314401467441285),(1229,1135032463845400645),(1230,125355601207437),(1231,4949435350481835827335046489514054),(1232,7047444454062500708488),(1233,382843355748802580),(1234,262463237744544753136515039236),(1235,515041091276020755919761637440),(1236,139102919516317),(1237,968371786755506323),(1239,53332421550148),(1240,572010485097168925),(1241,572010485097603104),(1242,7674777876553801015436),(1243,32038784983802034472189980),(1244,57181181886505),(1245,57181383213097),(1246,9335025395928627847325),(1247,1117015317564457080),(1248,981897982156210240),(1249,27490542338055),(1251,1134987380178149508),(1252,1098997070630109205),(1253,1026932878649893005),(1254,534854480019712092008292262036),(1255,564565040962561218607280554141),(1256,1139528917520556180),(1258,972895730905170070),(1259,1117010915222388856),(1260,69827176046639),(1262,69825296998447),(1263,4021795574921199894572),(1264,13466600604851732316226),(1265,1062977070777794597),(1269,58830852235300),(1270,57179302772777),(1271,57181181501447),(1273,59380608049188),(1274,262473817100029646078455365636),(1275,468428243692281929),(1276,468428243826499616),(1277,138553432137854),(1278,59380608049220),(1279,980480551227314684194674253890),(1281,548928),(1282,4021732513529488326700),(1283,8523702366),(1284,69825297104955),(1285,69825297129531),(1287,1032256),(1289,16443154516),(1290,57181382828039),(1291,103908211408928),(1292,572024229194244175),(1293,572024229395554336),(1294,105565197238393),(1295,1026940575633997924),(1296,414377900465856589),(1297,15089819494550180372486),(1298,972895727079120967),(1299,468429892288651341),(1301,69826370846779),(1303,76471494859125663271723153),(1304,14905446628855839596585),(1305,571992890025566240),(1306,981902380337037398),(1307,436895898267099168),(1308,35737282355232),(1309,292768064599228445),(1310,116004651442244),(1311,21103644601263457654040081686669410348),(1312,1010197459362776192571587182654),(1313,17614238570641620622633775926773809168),(1315,74961370777932934717407352),(1316,57181383196708),(1318,6778642473),(1321,122408425186410819356295234),(1322,119688342092277903713206338),(1323,69827243286566),(1324,436900846203641888),(1325,4161232934),(1326,1004420928095387712),(1327,8560262138234951311495),(1328,57177826205732),(1329,65289669010057028514799751),(1330,7564011834922329342097),(1331,936844940499099788),(1332,6493974569610130817159),(1333,604183655728356383366185123981),(1334,46732801286149),(1335,3837359659931050475552),(1336,2576128491667288936085707345477676),(1339,468418347013840964),(1340,12027664488512367419431),(1341,4362485807),(1342,3355623431),(1343,57181181976655),(1344,1026899887998705680),(1345,1765480330611507246),(1346,125908377215157),(1347,7674638256168252850309),(1348,436900846606229533),(1349,4219246330294658346999938901147780),(1350,67102983767830900373586054),(1351,117661100007558),(1352,122604070322238),(1353,4990007617582793573218541529907348),(1354,1067410293070250052),(1355,7785431311700773118084),(1356,139099495727144),(1357,247610980104290664207699984388),(1359,9076770979996407218326),(1360,122060287959238),(1361,4021795574921199894565),(1363,3837377684775725768740),(1365,3355779094),(1366,8449581680390569533588),(1367,1116979029250982008),(1368,122604069830694),(1369,8818543570815791923350),(1370,1139548160517644476),(1371,972894630990553221),(1373,1837537925454880826),(1376,8560262142083443753129),(1377,292768064196575261),(1378,69823350931504),(1379,972888030498160785),(1380,572010484829167638),(1381,69823350931488),(1382,292768063391268881),(1383,9076798002144061571207),(1384,9335025395928628043977),(1385,1139528917520589001),(1386,139102651064477),(1387,972891882211803305),(1388,959382182841196677),(1389,8560262142083443769513),(1390,69823350849558),(1391,7563957791726800871560),(1392,436884902144081949),(1394,15089914069593136472110),(1397,631423777755100336306609701014),(1399,7674633757517434462344),(1400,936844941103202449),(1403,2150165702038314504837535380291612),(1404,4685909891720273322016),(1406,55528894308372),(1407,123314344747336099095494722),(1408,454892702778163205),(1409,55531176271913),(1410,57177893363750),(1411,495453140192780361),(1412,495453140394106953),(1414,9408839397120100843670),(1415,67103426624814250410000526),(1416,2550317075),(1417,5838782483),(1418,19949194611137382822494212),(1420,436899746758762513),(1421,13429698115552707969092),(1423,17614238568164229386743457245607403566),(1424,83019436843090),(1425,12876304794493026664514),(1427,144294679032498808326202026140991415001134),(1428,9335119966572329345156),(1429,1135017066924613713),(1430,5132024096773881398442093855252616),(1431,495453139924344905),(1434,1008926177124515936),(1436,14905446628855973748768),(1437,3837359664329499680836),(1438,60480119160854),(1439,454892702778335252),(1440,2028404386586195586886435954900998),(1442,19949194611138482535448580),(1443,119687567288493311217205314),(1445,14295834757),(1447,57177826205704),(1448,4161183785),(1449,103908211408944),(1450,572008835561627710),(1452,55528894365737),(1454,436884902143926289),(1455,572014331978850345),(1456,549493036447842323),(1457,51682885648403),(1458,8191336262859966857351),(1459,454910297112125460),(1460,69827176439887),(1461,436895897461628957),(1462,1643872141999194156),(1464,1139548160517644349),(1465,69825297104934),(1469,3837359658831538552840),(1471,14905541226988472623148),(1472,270245118056210477),(1475,51683154124873),(1476,67627347935270),(1477,4685972947613017325607),(1482,14647106643978392584196),(1483,136352328122421),(1485,6980034567),(1486,57181181829167),(1487,292768064666509353),(1489,7969952817074612125841),(1491,436900846605934609)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753348,get4 s2753348 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753348 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1232253c6b50d09 0xe8a017c48f005e 0xbec0be43a3865a 0x199611d86d48cbb) (w 0x5ea345c31b0c95 0x47c393468f828e 0xb8c17c46958236 0x1aae0dc816c8d4f)) (q (w 0x263a1e9c11707a5 0xb743d846ad88a6 0xfbe1ac83ee8d6b 0x2bba36ac3ad0f99) (w 0x9240f046dd8102 0x1b9e1cf83ca8dbf 0x18542ad85c30ac1 0x1bd630a893c8b87))) (q (q (w 0x212a37ec0e911c9 0x6438f47018c2a 0x2342382c01d0026 0x1a383c8bb0a9e) (w 0x197c3ee870b8afe 0xe0c488470d8cc6 0x1f742c380068e23 0x1f6a391c6630cbe)) (q (w 0x1c23888f70ace 0x142c32f86630fba 0x16d430a8a0f05da 0x1dde331870d0fae) (w 0x8441d78aff1295 0xae447288650382 0x1f643e584710546 0x1e5c3bb82fb0fae)))) (q (q (q (w 0x1ec438682ed0e46 0x84639188850cc6 0x27ca386c29112e1 0xccc5a847238b06) (w 0x1ea60e489068eef 0x1572033c19700cd 0x18da01dc03b048a 0x180431b47c38c62)) (q (w 0xd0c32f82e48f97 0x197c3d547cd8422 0xcf619e83548fb7 0xd5641d89210ec5) (w 0x286a3f3c56508a9 0xa9446247fb8bca 0xe5e1cb85c28ffb 0xe0c232808d0841))) (q (q (w 0xdc2b045c18b82 0x158603d838b027a 0x1fba2e1c06b1001 0x147c58647ef8206) (w 0xc762cb831c904b 0x1aaa0b6c61502d9 0xd7448046ab837e 0x214e11c8a04907f)) (q (w 0x2a6a42bc0051629 0x161c5a7435986b2 0x21de0028b4490b7 0xea20a2c31f0289) (w 0x67c02a43a9802a 0x22160fa8b0480ab 0x28aa445c2971659 0xd6c5204899866e))))) (q (q (q (q (w 0xfa609683e89143 0x2c22355c6150d55 0xff41d448a58b02 0xb2e07982ca8753) (w 0x2282445c45f1115 0xb743e648a1940e 0x2aca480c2e3114f 0x1c1c3e2490584e6)) (q (w 0x1c1e48087cd05f2 0x7042da87cb02d9 0xa8c15d82bd05f6 0x1c1c480884b0c2a) (w 0x5b648087cd0f8a 0xa2e1b4828b0c6d 0x1eaa383c07307b9 0x84442f82db076e))) (q (q (w 0x240422c890102da 0x52c0c4416d8ca2 0x24260ca8aca8f9b 0x217a486c1cb1329) (w 0x210410887ab076e 0x4f2453c651114e 0x3a43db491180ea 0x5bc48a491d8eb6)) (q (w 0x229e33088a682df 0xd3a36ec46d0db9 0x2041ce492d832e 0x1d241cec46d0342) (w 0x121c5628279125a 0x217c19984a30f16 0x15f407487690ca2 0x229c10880dd05f2)))) (q (q (q (w 0x164a496c90102da 0x29ec22a892d0a92 0xf4c51185650e26 0xbe43ff81ff08e2) (w 0x3ac071881710a2 0x5b445382110546 0x24043e288411202 0x229c0ff888c85f3)) (q (w 0x4f217cc2f90b27 0x142c56481130286 0x84406e819f09ae 0xef426d8841114e) (w 0x1da424384a305f2 0x50e480816d01d2 0x24040a185930f89 0x1e6c3ce41438cc2))) (q (q (w 0x15f414588d082db 0x1e8a145c143000e 0x162c3d242f98b0e 0x1eba0b6c79b02da) (w 0x159c0fc45938b0e 0x11c42b3c50b11ee 0x50c1088713800e 0x223433082f8911b)) (q (w 0x50c00386510b26 0x22362bf884e8b27 0xe72453c57f0f7d 0x50a1ceca810536) (w 0x2cc1ce470b8e16 0xd6411a823d0812 0x122c04d82b900d2 0x1a4436984550d06)))))) (q (q (q (q (q (w 0x19d42b2866f15fe 0x37407180eb1446 0xa8c40880d314f6 0xd542c28865010e) (w 0x1c2c42387851076 0x15f423884870946 0x229c002859303fe 0x1a60a18211000e)) (q (w 0x26e47b856b123d 0x144a034c66100d1 0x2344245865110b2 0x1f9a059c00508e2) (w 0x29ec15c80e301d6 0xa8c45d808701a7 0x1944002847110b2 0x2cc1b483af0382))) (q (q (w 0x81c10880690b26 0x7041d740b3842e 0x123c17d8369057e 0x18542c984710516) (w 0x11c404d42078b6a 0x26e0a18211000e 0x21c0fa87e707cd 0x20f4199891f0546)) (q (w 0x81c07180eb0136 0x164c0ff8471000a 0x84405980690a92 0x1a42b387bc80d3) (w 0x84400384710166 0x164c16d86610286 0x26e2bf878480d3 0x2ce2bf85851021)))) (q (q (q (w 0x50e10c82fd1681 0x232c15f81cf0f69 0x3ec23f88cc840f 0x85e18287d68423) (w 0x1dea10cc27b1465 0x10e4061423d8b1a 0x8c2145c0a30316 0x23c100435584d6)) (q (w 0x5e40be84550292 0x436010810d0aca 0x1b1a100c455040d 0x13a2103c2ff060e) (w 0xe7628784770c52 0xebe18083090d8d 0x73c5808375118d 0x143e15282ba89d3))) (q (q (w 0xafa07dc0fb12a5 0x12ba289c3030dc6 0x12e08b82d50096 0x83a2b3c0610ce9) (w 0x741b0420f850e 0xe4c1c684050032 0x741b2849e871b 0x101400c80130d12)) (q (w 0xd6c1ae84a88b27 0x18c423e890e86b7 0x7240e181b486bb 0x1a0e23e838c836b) (w 0x6d600282a30369 0xe6401a80310179 0x19bc34980ee8d23 0xa415c40ef800a))))) (q (q (q (q (w 0x1b4e23c8b628d27 0x27fa371c1a10c21 0x1c2e2f9853f1362 0x7ae19c81eb1225) (w 0x150a3bdc4fb1189 0x11742c9895b088a 0x12641c780350726 0xd6268849b08fa)) (q (w 0x2f2222c8e3003d 0x189c1a5445d813a 0x1d821a5c6471286 0x37408188e5060a) (w 0x1ed608b89c28a87 0x1592432c47f093d 0x231e1d780df01ca 0x2ab2465c2e10fc1))) (q (q (w 0x16d41c38597064a 0x39458043258c2e 0x185c23e84969203 0x24b62f384a8921f) (w 0x260a2c4c58911f5 0x62a49ec46f0bce 0x284145818511da 0x23b626988888517)) (q (w 0x5da4a0c45b07b9 0x2b424a5c49f1396 0x10141b2495389a6 0x28c40fe856492b7) (w 0x17ac15282a70056 0x27ac3348781057e 0x21a20fec58d0392 0x84c4378863059e)))) (q (q (q (w 0x113c22583f08cd3 0x55c0b1839d0a72 0xa433f86750e16 0x1b4c00288e50572) (w 0xfaa0abc2a30096 0x23f21f5c0ef10f2 0x7f60ca830503fa 0x30611082910181)) (q (w 0x2d52385c4530e71 0x259628588798666 0x128c3d7895910f1 0x25d61038b3892e3) (w 0x113c4bcc4fb0a81 0x25d651c897492f7 0x1bbc0a9497f8dde 0x14fc57c81539362))) (q (q (w 0x83e031820e9307 0x2a5a4c7c32f1475 0x2d2c24d813d08fe 0x46c1b0499189a6) (w 0x134c4c88499023e 0xe7c03b49959696 0x2b1c0898695095e 0x1c1a03bc10908da)) (q (w 0x10344fe470789a6 0x2e7410349ad8812 0x1bec1438b5d06a6 0x15424e1c1950dde) (w 0x151c4e18409081a 0x2e2c16849c38b1a 0xccc43486491286 0x26524e5c50b138b))))))) (q (q (q (q (q (q (w 0x6543b189d38206 0x276e3c28617031e 0x12624f2c2910461 0x1ec24f3c1091136) (w 0x4423d4c7d70f52 0x44c34a84ab08de 0x1ce2088c89b158e 0x63c0c98449136a)) (q (w 0x9024dac53d0a72 0x1fc1eb42418ece 0x27a62378b208ecf 0x27ae1c384d3092d) (w 0x127a4f8c1f11679 0x19443d749f38212 0x280654c89cb13ff 0x2bdc502c6291155))) (q (q (w 0x283629e853f15f2 0x30a508cac50f5d 0x234035801908be 0x5f407d814b0e12) (w 0x286e08181791272 0x198c3eb8b031401 0x1e04072837a9453 0x243433f437b9166)) (q (w 0x20241b4803f0da6 0x2d2c1bd87b113ce 0x1a451487cf1136 0xfc4500858d0eea) (w 0x1bcc37086ef0e32 0x1f644d8853f15f2 0x283c28585f31406 0x1fc21bdc6630fae)))) (q (q (q (w 0x22cc18581c50486 0x1c641bd82e702ce 0x14fc57c86ef0dae 0x280c4d885f30a7a) (w 0x1634507850b0fb2 0x59e33187d71402 0xc2e3318b030fad 0x42418581110f9d)) (q (w 0x283c28580690f52 0x59c0c987391402 0x28644ef41118cc6 0x2cfc11e85e5081a) (w 0x1dc3d8423d8612 0xc2c3e7889b047a 0x5840ac8539073a 0x64c39c811102ca))) (q (q (w 0x142c501806902ce 0x198c3eb8a01141e 0x273c535817c80ef 0x6ac12087b10223) (w 0x114c1df87390f02 0x40c3eb8617077a 0x67c4c841598eaa 0x1dd430b81590f9e)) (q (w 0x2ad20acc7550206 0x1c9c30187070bae 0x226c5a582110016 0x56417d840b0f9e) (w 0x23dc255839f0226 0x112457c8af708ee 0x1a42f9853d0a7e 0x283c28587d91406))))) (q (q (q (q (w 0x1d543eb8a010b1a 0x273a0acc66300ee 0x267416489950c16 0x185c12087b102fa) (w 0x5863aa81030eea 0x1f3a0b3cb230a01 0x12ac089899110c6 0x63c0b081c9127a)) (q (w 0x1dc3aa810302b2 0x283c28587750c2e 0x198c3eb8a010b1a 0x126c4f4899080ef) (w 0x58c15f415989a6 0x1b4c117416182ca 0x21cc025422f86b6 0x1b4c1ad867f045e))) (q (q (w 0x8f657c853e845f 0x265a15fc50b141d 0x1c744e188a50eae 0x14f427985f30d82) (w 0x216400281950a7e 0x206c23788ec8617 0xc2c212844b0952 0x14fc00281fd0f92)) (q (w 0x282c4c141fd832a 0x6542f98a070617 0xd6c32881fc86b7 0x7f65008077000a) (w 0x1ac24f847f0e55 0x23404480c30d22 0x18441488a670142 0x1db43c9874d0206)))) (q (q (q (w 0x2c0c37d435b8c2e 0x59c29e8539032e 0x14500807700d2 0x117c2c9437b83fa) (w 0xe763a6835b08d2 0x14fc0c78197132a 0x1db408187930c2e 0x1d340d5835a8817)) (q (w 0x11243b683bd08a6 0xd4a206c4dd0816 0x1c1c14385d716e2 0x6ac1b286030e9a) (w 0x2d2c108800b031e 0x103440d84d302b2 0x1e4c081840b0892 0x137432886170eda))) (q (q (w 0x281423b84a9073e 0x7f4500807706f6 0xdee50388588423 0x1036209840f13f9) (w 0x84420689ad0a71 0x19441bd8a010b1a 0x52c4ca894a8423 0x102c0c783f708fa)) (q (w 0x40c3c986170a7e 0x6ac0ac440b8eda 0x112c226881b0e9a 0x1db43c981030816) (w 0x7f432889cb0c2e 0x25fa0acc0770422 0x21640ca800509f6 0x21640ca897e83fb)))))) (q (q (q (q (q (w 0x113c4e14211800a 0x21640fe85410422 0x1414284850b0ca2 0x2804002819502b2) (w 0x185c1ce41fd80ee 0x24d2108c76d0206 0x65c0318b7b02ce 0xd744ca881b0422)) (q (w 0x21643c9819f0206 0x185c03486510eda 0x14242858503000a 0x1dc0ac81fd0a0a) (w 0x3020acca010b1a 0x11e425640c18142 0x654285830a83fb 0x211c03b8a010617))) (q (q (w 0x564328884f0fe6 0x1dc0348a0c873b 0x213c28587f3108e 0x10360ac839d0ca2) (w 0x142c23fc3a7133d 0xe64432870e8957 0x223c061808d00d6 0x284148810314ce)) (q (w 0x164c22484aa8b27 0x276c3a288110c22 0x185c206818f032e 0x1944427878500ee) (w 0x5641ce87630206 0x1e6c4ed840c873b 0x56403b8a01073a 0xc1c1408352873b)))) (q (q (q (w 0x142c0ca85f2881b 0x5dc04483988957 0x287c23e814b093e 0x40c308859308be) (w 0x63c0cb89db0e8a 0x1d8c2f987850c2e 0x142c1ce84070956 0x56403b8651109e)) (q (w 0x19d434986d480ef 0x11c2f58479075e 0x84c431886f03da 0x2d2c1af849682b3) (w 0x1f3c44d83870b2e 0x185c03487b102b2 0x198c3ec8a0300ee 0x23ea0acca0f0a16))) (q (q (w 0x1f3c1ceca0f0a16 0x1bcc3778159150a 0x280c03b8a991362 0x142c11e86630fb2) (w 0x226c1924159941e 0x40c23b88630f9e 0x1a40ac875515ee 0x198c3ec8a0300ee)) (q (w 0x142c29f853d047a 0x40c24c4159941e 0x56415f85f28957 0x2a620acca990b0e) (w 0x26d44e0439d873a 0x254c0b082450496 0x181c3d881e10eaa 0x70401b81090206))))) (q (q (q (q (w 0xc942da890f0ab6 0x226c1c385970506 0x283c28586630f9e 0x56403b861700d2) (w 0x134c2554037873a 0x56640d876d070e 0xdc33185870f2d 0x15d40f685ce806f)) (q (w 0x218c1d382130bce 0x1bbc39089710616 0x13cc225865106f6 0x1401b853d0a7e) (w 0x21644bf416192f6 0x1424282865112b2 0xdc25181610a16 0x14f20b0c97b000a))) (q (q (w 0x206a0f6c50509e6 0x17cc18582458ca2 0x142c122430b9026 0x140b0879d0616) (w 0x165c1af4161806e 0xe1c5a589eb150a 0x1dc30b8161048b 0x112c5c38af682c3)) (q (w 0x17cc0b0800500d2 0xc2e29f853d06f6 0x1dc18589cb02b1 0xc2e01b865102c2) (w 0x2a1c061806b0e55 0x1d3437182910142 0x67c3c9844908a6 0x9962078264873b)))) (q (q (q (w 0xe74255c54102ce 0x21640cf81030596 0x1424282881b0eda 0x194418585030a16) (w 0x9140b0800500d2 0x2d520b0c0770c2e 0x286c17d8a11068e 0x1e7432882910f5e)) (q (w 0x28430b818f132a 0x1d443b781030dc6 0x5840cb8735032a 0x174337430b806e) (w 0x12a41e6802708f2 0x14041d08b3b0e06 0x1a429c826502ce 0xdc0b08005032a))) (q (q (w 0x996328837b0616 0xf2a1d0c8790ed9 0x127c1b480b10ace 0xe9c254846f08f2) (w 0x113c37983a10206 0x65430b82650896 0xc2c01b8161000a 0x2c65c3865106f6)) (q (w 0x2c4132c9cb1035 0x62058c651006e 0x1cc44a980731116 0x40c303836703c2) (w 0x243c2ad8109020e 0xfb42cb8283064a 0x16d4058838709a6 0x65c0ca80770c2e)))))))) (q (q (q (q (q (q (q (w 0x156a058c03702c2 0xda406184670bb2 0xa441e683c900b6 0x40c37183a70142) (w 0x5643b687930e9a 0x142c30b86510b6a 0x65c0ca818f00ee 0x5840588535006e)) (q (w 0x5862c882648163 0x58403b86170489 0x2c45008651006e 0x2c1c2d188f8806f) (w 0x218c0fa85e708ee 0xb7c01b40778426 0x5940b188e48163 0x13a20b1c53902c3))) (q (q (w 0xa2447e416581ca 0x1b3c10d821d0fb2 0x1b4c117867507e2 0x14fc229844b0be6) (w 0x14f427982a30096 0x59410b88e48097 0x1a6c025c04b01ca 0x114c3a681a506b6)) (q (w 0x1401b81ff077a 0x194429f84490162 0x1f240e7866e82cb 0x2c6c44485550e2a) (w 0x12a408b846f0bce 0xf741b4839f095e 0x134c041859d07be 0x194442781651036)))) (q (q (q (w 0xdc29f85f30892 0xd6a08bc6d3000a 0x6540cb840b0892 0xef4328818f0fc2) (w 0x18420b2c1170162 0x1db43a681030dba 0x1e4c40d8195032e 0x5940c78651141e)) (q (w 0x184208bc037022e 0x1d5439c810315e2 0x59c31488ab0eea 0x596002806901da) (w 0x81a0e7c1ff1181 0xd3c5b9864904be 0x12c37781cf0666 0x7fc22981651362))) (q (q (w 0x281c0588005006e 0x11242f9853d047a 0x278458d404b8a7e 0xda41cf84a908ee) (w 0x20c2ce83df07ba 0x272c3eb87cf1136 0x14fc2f984490096 0x1401b8069047a)) (q (w 0x12e08b8a070162 0x274a0e7c669022d 0x3dc4c842178c2e 0x2741c483610d2a) (w 0x1ce4236832707be 0x167410b87550326 0x1dd43e7889b0106 0x12c0c781cf1396))))) (q (q (q (q (w 0xdc30b8069022e 0x85c3aa404b8162 0xeba08bc7750f9e 0x55c072834b0672) (w 0x8bc3318a0f0f62 0x19441bd86ef07e2 0x17cc00285b505b6 0x14f4279853f0896)) (q (w 0x73e02580370c2e 0x86e18280e511c9 0xc9c57780a30ba1 0xa6c2ef81a500fa) (w 0xfc4117821b0e6e 0x16d416d865106f6 0x13cc0e780050b32 0x17cc224844b08a6))) (q (q (w 0x12c01b853f0a7a 0x22e4184892a839f 0x283c2e381570c92 0x1124227844b0bbe) (w 0x1ec414d81610a72 0xb6c05887d90e72 0x1401b85990b6a 0x73c0c981950096)) (q (w 0xdec0b2807682af 0x1401b80b10ca2 0x112c22485f302ae 0x1de29e853f08a6) (w 0x11fa0b2c669141d 0x1f43718aef0892 0x19443b6874d0206 0x65c33486ab0c2e)))) (q (q (q (w 0x55c025803702ca 0x2b0203bc077031e 0x198c3e7889b070e 0x166c1ef41578b32) (w 0x5961c384d30106 0x112403b806902ad 0x73e01b804b0a7e 0x73c10dc65104c9)) (q (w 0xdc29f844902ca 0x1ec20e7c0770096 0x55c058844902c6 0x12c01b806905b6) (w 0x58e0e7819500ee 0x594034821b02ad 0x73e29f8449006e 0x86e4e5865102b1))) (q (q (w 0x73c0c780b1022e 0x12e025807702c6 0xd3a03bc1151729 0x25ec18286ef0746) (w 0x58e2d188a4822f 0x265c360825f1505 0x1a6a0b1c163114a 0x2e0408b422f8ca2)) (q (w 0x45e15188fd060a 0x216428285090955 0xb2c1ce423d8a16 0x1db4081819f047a) (w 0xafc3288859022e 0x142c281800500d2 0x45e02585050a12 0xf341e4802706fd)))))) (q (q (q (q (q (w 0x91632887c8847b 0x142c01b8117045d 0x1b845a341178096 0x1dc0fe422f847a) (w 0xdd41b68b470cea 0x7f61d38b9b0792 0x3bc11ec4790b55 0x19ca132c3a71736)) (q (w 0x8f60328685047a 0x18d2144c2bf0095 0x9c1328065094e 0xe9c5cd83c9079a) (w 0x1960ca81970546 0xf241e680270479 0x9e00283a71736 0x65c3b6835d0421))) (q (q (w 0xef42818289032a 0x142c3288117031e 0x19414442118096 0x7fc03482110a92) (w 0x12c08b8535006e 0x142c01b86510d36 0x181c38840658096 0xcb411a86c8822f)) (q (w 0xd3c15c83f10662 0xa8c47e830509f6 0x19ec22886cc8423 0xcb411a823d964e) (w 0xd3c15c85410662 0xa8c47e83050422 0x85e0cf82168423 0x1db434d81950421)))) (q (q (q (w 0x1e4c16f87e1042e 0x7fc32888591036 0x14242858005006e 0x12e032804b0a0a) (w 0x62032c45112f1 0x118c3938211921e 0xfb41c3810708b6 0x1f5c3e7832502ae)) (q (w 0xdc03480b11136 0x2c602585850afe 0xc920abc9cb1119 0x56426983050fee) (w 0x55c0e7850b1036 0x55e02585850162 0x2c40ab89cb0f91 0xb6c01b41578ca2))) (q (q (w 0x15fc3eb415782ae 0xf740298a8e82b3 0x134c041846d064e 0x73e2be80b31502) (w 0x73c0ca85850435 0x12c0ab818f032e 0xde05884a3006e 0xeec00c811712a5)) (q (w 0x59448783db086e 0xe1c30b84d30106 0x2c62c287ce8097 0x1eda08bc5851035) (w 0xdc17641578b0a 0xbb41a284f482cb 0x198401b87a305f2 0x86e083835e839f))))) (q (q (q (q (w 0x2d5431d84a50bd9 0x2b0a132c547114a 0x85c09e8761031e 0x99440788910106) (w 0xf642a182a30226 0xdc3c180690666 0xa2616d87bc84cb 0x20ec01b84f504ca)) (q (w 0x1dc53e4265806e 0xcb41d186c30aca 0x59413281ce80ef 0x118c00942658cc2) (w 0x166c02542bf88b6 0xc2e01b84f485f3 0xb3e4b782cf0af5 0x32c2248327012d))) (q (q (w 0x180439783c90152 0x5f4203836f166a 0xb2c1ae8ab5021a 0x1d842198a710aca) (w 0xbec182830308aa 0x2e6c1e183e70286 0x7fc1518a7b0a86 0xe9c3c1883d0a92)) (q (w 0x2d5428185b50b32 0xbe440780370666 0x9940e780370946 0x19840b2830b000a) (w 0x1984025880e812f 0xa22025c57d0b0a 0x73c132804b012e 0xde33084a3006e)))) (q (q (q (w 0x3ba025c87b136d 0x156416440978192 0x3be32f85108197 0x43622981930a7d) (w 0x50e0ca81970e61 0x191a0b2c3330f5d 0x259a0e7c62b066e 0x11041dc4265832e)) (q (w 0x23d4246428980a6 0x118c2e8824c85f3 0x822126c22107e6 0x199c421430b804a) (w 0x126410d8496864b 0x21343b988188437 0x24b2193c8431052 0x27f21a5ca7f084e))) (q (q (w 0x1f4a1adc3710b02 0xd021aec7d1006e 0x6fc306427384e6 0x1a43dd435f837a) (w 0x1a4392436d8f72 0xecc259436f806e 0xdfe1b889fc86eb 0xdd21cecb890c89)) (q (w 0x74a1bac519098e 0x1a43f543a18612 0x641dc43af946a 0xa5c06243bb886e) (w 0x1fc3db43c388da 0xe3424b43df8e6e 0x189c54884b6871b 0x1bea205c5f90c06))))))) (q (q (q (q (q (q (w 0xdc40f427f84fe 0xdc1b6446780d2 0x8e4104436d8f76 0x1d6211cc1c50e46) (w 0x4400d82dd123e 0xb8c38481f1002e 0x1e4c00b80110036 0x4400d87270cae)) (q (w 0x5aa23cc78b002e 0xdbc3c7416b881e 0x11fe199887086df 0x44396887f1179) (w 0xdba24fc0170036 0x11e4008801b002e 0x129653f8a7686df 0x2b5430b89c90889))) (q (q (w 0x1c94262847b0f1e 0x5c00d80110e5a 0x5c00d80110e4e 0x129c2618770894f) (w 0x4400d872d0e4a 0x194c39544a7802e 0x146c25a839f0a5a 0x5c39384c90242)) (q (w 0x1caa255c0110036 0x6541a783330ca2 0x7c19484ab0f06 0x44393822d0446) (w 0x88e17d801b002e 0x1c2411183230f1d 0x6e40de82c905b6 0x1dc423c836f0e5a)))) (q (q (q (w 0x6f600d80170022 0x6242bc832b126d 0x1cb424f8529073e 0x36400b801b0022) (w 0x8b4311862f06be 0x4400d878f0e5a 0x28945b940d9802e 0x88e0f883330a5a)) (q (w 0x4c411180d90e55 0x1cb40f881370256 0x6c00b80110e4e 0x1dba06cc7710202) (w 0x1dc406c812b85b6 0x4ae2c3812a81b3 0x1dc409582c701b1 0x6f430c878e81b3))) (q (q (w 0x11e43b8836f01b2 0x147c292840481b3 0x4c61598a1c8257 0xa8c07180eb0019) (w 0xd04328878e837b 0x1df2111c227045a 0x6e42c2809b063a 0x228446c868a8137)) (q (w 0x1e4c3c1833314a6 0x1e1c3bc86510cc2 0x1e3c22a86c9080e 0x2394163c2fd0606) (w 0xa8c04d8a7b0f0e 0xb1e3c382c68653 0x74c0fb879105a9 0x1de436186b70cea))))) (q (q (q (q (w 0x7dc0de435f8f0e 0x1de4199891f093f 0x36425387270652 0x5c008847906de) (w 0x127c48944ab8036 0x8d41af832d093f 0x241c09881ff0ef2 0xca407180eb058e)) (q (w 0x1c9c04d82a314f6 0x11e41b780d9094e 0x12be00d80170022 0x166414d807d0429) (w 0x14a45878785015a 0xcb41af887f0d72 0x12ac39584af069a 0x38c07582c7120e))) (q (q (w 0x88c04d8a7b0652 0xfcc1fb813103fe 0x8b411381bb0372 0xa8c25387270e5a) (w 0x5c008847906de 0x2baa04dc0d90036 0x4c63118441088e 0x3c441284cb0771)) (q (w 0x4ac3118017080a 0xff40988b0e8377 0xccc395812b0376 0x5c008801b0656) (w 0x4c40c5412b845a 0x1de424f88e48263 0x26c43f812b094e 0x1c9c1b7872d01b2)))) (q (q (q (w 0x6ee00b80110036 0x9c2111c3f905c9 0x38c1e8422788ea 0x1d3c4d48404845b) (w 0x3640dd878f060a 0x1c9c1b7872d0136 0xb1e00b80110036 0x6f400189f50c69)) (q (w 0x2d4448981f704e2 0x1b0c35b84550cfa 0x1e1c364877915fe 0xa8c53d82c70846) (w 0xc0c3c786610f06 0x129c06c81bb05fa 0x4400d872706de 0x21fc09540d9802e))) (q (q (w 0xdbc396809b01b2 0x5c008801b0e4e 0x7dc1d5857a8023 0x6e23a848c802f) (w 0x198c008409b81c6 0x6e447840d98f1e 0x149c1c6412b837e 0x17845b441b98a42)) (q (w 0x15dc53c85748377 0x132409088d6837f 0xca629484bc858f 0xd941b1887f0979) (w 0x134424c435f8946 0xe3630f89f286df 0xea628e81a90751 0x2b3a1e8c519159d)))))) (q (q (q (q (q (w 0xe8c1a843f78a2e 0x1016083849c87f3 0xae415d80eb03a5 0x1172152c2fd054a) (w 0x160c4fc406f80de 0x212424544418a8e 0x127e28486ee88f3 0x13ba253c93b10bd)) (q (w 0x109c22b44ab82a2 0xb2a22bc5410a7a 0xbd40be42cb833e 0xdc43042f582ee) (w 0xe2420244af9072 0x1db40058860880b 0x40c1b744b3860a 0xa2c134805886df))) (q (q (w 0x1c02145c09d11de 0x294c36344e98c1e 0x65c1ef45018432 0x1abc1d980128a23) (w 0x147607f813c8a33 0x1496091811d0eb1 0x1f1a296c65f0f8d 0x181c48d454386da)) (q (w 0xf2a2acc4bd0bea 0xc406245678756 0xe561ca839b083e 0x9822bbc39f1261) (w 0xe7c412459388d2 0x229c00481568b57 0x18dc0ca8a168c1b 0x198431887530f7a)))) (q (q (q (w 0x229a307c61b15aa 0x132c25b852503b6 0xdf6372837c83b7 0x2a82308c52d0f89) (w 0x17345b6462f8a06 0x155411f89df0b66 0x27bc53e46538aa2 0x13e44d487528cd3)) (q (w 0x14b43e2836d0a82 0x14b445387c48d0b 0x1cdc0cb86848d17 0x118c22d846d04c2) (w 0x1ef433187b10892 0xdb430687b90cc2 0x12aa342c52d0f8a 0xd8419986490a06))) (q (q (w 0x20c56b8525112a 0x12042e387710996 0x1e541f082750c62 0xff42e8826f0b0e) (w 0x15f42da86850bbe 0x1a2c1b686510f92 0x198c3d8852d0f8a 0x44c26584b484df)) (q (w 0x1dc428c85c708fe 0x177c13782610886 0x1f242be85b50d0a 0x1f14345836d0ca2) (w 0x9be33187b10a5a 0xccc324850303b5 0x17ec30385870f2a 0x171c1378711063a))))) (q (q (q (q (w 0x19443e486850bbe 0x1a2c2da86150afa 0x1ec429687c506da 0x149c13041db8cc6) (w 0x161c3ca426f8a42 0xff60cb835087c3 0x6741fe83330489 0xf8414d87370887)) (q (w 0x198c3d881db04f2 0x1ec20edc52d0f8a 0xa6c14c87370886 0xe7c4dc429984f2) (w 0xdb426581db0972 0x1e54090852d0f8a 0xf8629687c506da 0x14b43e2800906d9))) (q (q (w 0x181c2a283e08013 0x185414c803b0bf6 0x1f2201dc5970b6a 0xa6632883510666) (w 0x237c2e089a90a31 0x65439b875308da 0x1f141b68771032e 0x19843de85970a5a)) (q (w 0x179c5108b2687c3 0x171c21f857504a6 0x18bc224839f0bbe 0x263c4a485410a1a) (w 0xef43e087b309f2 0x132c3e481db1366 0x110e29687c506da 0x10fc090819f1209)))) (q (q (q (w 0x14f422485030bbe 0x14b43e2836d0a82 0x118c1c18968887f 0x26a416585190eb2) (w 0x132c2cb87710a06 0x14b43e2836d076a 0x2c9c0dd8a7e8597 0xb2c505853f13ba)) (q (w 0x1f043d9843f09ee 0x1d4c3e489b3077a 0xa640ed86510886 0xec33087bd07c2) (w 0x16d42cb80090f72 0xf7422683de8077 0x14fc4ee8449164e 0xec3178a0b0be6))) (q (q (w 0xdb43e087b30996 0x1f244d98299077a 0x1ef41f085970ca2 0x1f1400487b90cc2) (w 0x198c3d840098a5a 0x2b1a004c0090077 0x1ec54b41bb8242 0x48413784b48533)) (q (w 0xe1404884208597 0x2c9c43d8352870b 0x1f242788a0b147e 0x140c294853d0a7e) (w 0x27e42bc825f151a 0x257c3de8197110e 0x76c1de87c10f66 0x1efc2a383b3073e))))))))) (q (q (q (q (q (q (q (q (w 0x1ee420387370012 0x49433187b115a6 0x16ec1c28759028e 0x1dc44d4851908c6) (w 0x14b43e2836d076a 0x1945294125833e 0x81c0c887c10f66 0x6740c987c1069e)) (q (w 0x236a032c5cb0c82 0x2b4c24b85190072 0x1dc43dc88c308f6 0x14b43e2836d076a) (w 0xb7c0f8879487bf 0x151c1cf81db0af2 0x1ec41f0c0090f7e 0x221c122875300ca))) (q (q (w 0xe7c00487bf03b6 0x13041ef89d080cb 0x6740c989490f72 0xf7e29687c506da) (w 0x2b4c3de8ba70f71 0x1941ef826f0a36 0x1f141b681250ea6 0x1e52032c7370a5a)) (q (w 0xe7c32887c916be 0x4961f087b103b6 0x2042ef80cd0429 0x7a4092859d0536) (w 0x76c44385790b8e 0x243df8547073e 0x290a032c06508da 0x312040c9b30882)))) (q (q (q (w 0x1afa066c18f0a22 0xcd42e686d111b2 0x49643d89b7061e 0x19413288df0e6d) (w 0x1e540ce836d08c6 0x492187c52d0f8a 0x176c0fc830f0a8e 0x101c3df87c10f66)) (q (w 0x240ed8a891416 0x6741b68ad30f72 0x332092c52d0f8a 0x1ecc39b8081011a) (w 0x12a040c4070f82 0x2041328b5d066a 0x2a243a981250a8e 0x1efc1de87c11416))) (q (q (w 0xdb456987b908c6 0x1e5400481db033a 0x12a040c52d0f8a 0x2d7419783350a8e) (w 0x1bc34b817a8097 0x12c39b808d0342 0x12e3a987c105f6 0x299c3ac83170d1d)) (q (w 0x1cdc04681a100de 0x1d4c1c2804b04ca 0x16ec23187bf0ee2 0x2600481db033a) (w 0x240ca898f02a5 0x1ecc3ca80810a1a 0x9140ce84070f82 0x12e58d848e8013))))) (q (q (q (q (w 0x242ce84cb15b5 0x14b43e2836d08c6 0x132c165400980ca 0x14b43e2806506da) (w 0x123a004c03b0012 0xee0ea83730052 0x1b22032c36b1289 0x198c31587b1066a)) (q (w 0xf2421686490c86 0x16cc286844b0e36 0x1edc3e087b313be 0x46455540818012) (w 0x19cc35d869d03a2 0xf2401480450aca 0x17ac23a8493079e 0x20420184f7144e))) (q (q (w 0x1ecc5538551047e 0x162c4d7836d0946 0x14b43e280090f6e 0x190c21683c88103) (w 0x202066c50d0896 0x243df89330a8e 0x1cdc035845c8103 0x277c4d8818f0326)) (q (w 0x27f42528555047e 0x101c20b841f0a8e 0x22c41b483990eb2 0x126c24b897d01ee) (w 0x1ee4461847b098a 0x1edc2c587b30102 0x1f141b687bf0012 0x496122819d0a5a)))) (q (q (q (w 0x246423c89af1545 0x14f42a08427089e 0x1434225853882a7 0x7560838998833b) (w 0x1edc004c0090f8d 0xda437384b883b7 0x11ec24d84990bde 0x131430681db0266)) (q (w 0x3dc0db413380b6 0x75425c804f0eb2 0x4cc3e286130c42 0x13e09084c508f6) (w 0x4ce30b89770249 0x131423d826f0f8e 0xb44029822a836f 0x41c07b85e90eb2))) (q (q (w 0x69c0f8813d0af2 0x7561cf87b11182 0x49413085b50c1d 0x3dc3ac81270266) (w 0xccc3e3849b020e 0x4fc3e4804f03aa 0x12dc2f784b50c1a 0x484262847b036e)) (q (w 0x49608188d4809f 0x26aa027c04f0c21 0x8ec2ab4133829e 0x125c01c84ee829f) (w 0x2dfc4ee83508073 0x75611b8350836f 0x2520fcc46908b9 0x2d7204ac86b06de)))))) (q (q (q (q (q (w 0xbdc1aa422b8666 0x30c0d58098846f 0xb8c3d64261817e 0xb2e212834a84df) (w 0x91e179824706a9 0x20da037c46500dd 0xd7a179c829000e 0x7742e2430f8a06)) (q (w 0x1a441a434b8c3a 0xdc448c4355904e 0x263c4bd88c486bf 0x16d42cb85ae86db) (w 0x4ce1588132870b 0x27aa158c1ab1271 0x133c45143df8c36 0xfde24083f687c3))) (q (q (w 0x4c2092c4d10249 0x161c39d41318a56 0x8e62c182388807 0x86a01acb4b0069) (w 0x87413f421b8c36 0x9fe21e8a92843b 0x2c9a088c10f0221 0x140de421d843a)) (q (w 0x10962c28818837b 0xf92216c57f1099 0x253406e81130352 0x93c1cf836911a2) (w 0x1c2c387ad0632 0x16143ad424f80d2 0x20642c887ac8633 0x1a4127842487cb)))) (q (q (q (w 0x92401e424f800e 0x92620b82f502fa 0x2b32037c08d00dd 0xdc3cf443f8322) (w 0x67c3e644418f5a 0x20da22ec5230887 0x20a45b28007096a 0x4f407f81030e52)) (q (w 0x1082231c189028e 0x9f42df85d50736 0x180c2fa86070c9a 0x4fc31184bd0996) (w 0x1414284816684fb 0x65c29f85410737 0x49426988431656 0x9f441b86a71052))) (q (q (w 0x1d2c11884070126 0x2d9405480a70032 0x200c42a800f013a 0x118c0aa818b0f1e) (w 0xb7c3ef84430292 0x7f429f427d8312 0x28c3a58b2b032e 0xe4c1c7884d0d12)) (q (w 0x200c04781d7007a 0x1f7c42a86a71052 0xbd20fec8191086 0x108605580b50122) (w 0x49426981fd0462 0x62c3c786a71052 0xb7c221814908c6 0x51c13e872905b6))))) (q (q (q (q (w 0x88417a41258312 0x2b414680c483fb 0x2d4048824903fa 0x1ca409288370262) (w 0x51c0c5878f04fa 0xb7c22181890292 0xa341ca409185b6 0xe3c1248391015a)) (q (w 0x75c01e800f07e6 0xd3a056c231011e 0x1d2c0cb81258cba 0x1f7c05680b50146) (w 0x7f63c78231011e 0x134c41b86a71051 0x132417942498446 0xccc0fe884309a2))) (q (q (w 0x110c0c5809110c2 0xb8c42e813d0292 0x66c16d82df0fbe 0x177a0fec189028e) (w 0x15f44b684fd0b72 0x2d4223843b03fa 0xb7c221818b015a 0x66c171885d05b6)) (q (w 0x5243c78231028e 0x10b412440ad8312 0x75c01e80ad0716 0x5243c78231011e) (w 0x217416d82df027a 0x6240a3819b05c6 0x2b41108420815b 0xb6c16f84430316)))) (q (q (q (w 0x20a41278836815b 0x4920fec4d10992 0x24c04888610666 0x8c422180a90032) (w 0x65c0a4878f014e 0xb8c42e81fd1086 0x66c16f87df027a 0x2b4394809d0e96)) (q (w 0x2460c58189028e 0x10b2049c42510b9 0x21743c784ff03b2 0x14411880910126) (w 0xb8c0568729014e 0x66c0a4818b0f1e 0x852048c189028e 0x1e3c2be84fd044a))) (q (q (w 0x24c09b84628127 0x110c02880dd0336 0x3fc39481490316 0x4043e38189028e) (w 0x9bc42e40518122 0x14b2028c1ff00a2 0x14bc192409185ba 0x29e03d851c8127)) (q (w 0x2b62c381f110d9 0x6ea092c2ef1575 0x21f44e3419b8996 0x46c34041bb8176) (w 0x2d43948149090a 0x284051809d0462 0x23404581010f1e 0x117c4b080b483b3))))))) (q (q (q (q (q (q (w 0x6ec04681d90186 0xd1441b41bb8202 0x1c3422f80b50a42 0x22bc02a833f10c2) (w 0x6943c78173011a 0x267c26d40558142 0x164037839f1032 0x27ec39480b5106e)) (q (w 0x2b140a3814b0a06 0x6140c584490872 0x268405e827904d2 0x28416180550176) (w 0x18943c782fb063e 0x404150813d0a5e 0xb0401e4055834a 0x69420b817d00aa))) (q (q (w 0x1be22f80b4807b 0x52c0ba8247115d 0x1e3c172803d00de 0x2ec1a187ad0c4a) (w 0x2d201ec1a5017a 0x117c234817b0296 0x4043e388e505f6 0xf40d280bd01ba)) (q (w 0x1e3c18f817c807b 0x5fc0c0805080df 0x69403782e502ee 0x1be1a186250142) (w 0x217205ec08b0785 0x2182049c093049e 0x24c421885d0e26 0x1c2c380ae82e7)))) (q (q (q (w 0x2be0b987df10ba 0x1ca20b9c1010ce1 0x1b4a0bbc10501ea 0x1adc27b866f168e) (w 0xb431a848d0d66 0x234415180870a9e 0xb6c3ef87c71176 0x200c42a80dd05be)) (q (w 0x1c049884308e2 0x16920bfc1ff10ba 0x22ec468854f0782 0x606151800708e2) (w 0x2d43a5808d05e9 0x1441a9852b032e 0xcac119823508ba 0x1f7c0ff83e703a6))) (q (q (w 0x1acc0cf87c70546 0x10b2028c8030cde 0xadc02841858a92 0x29ec22a40518f8e) (w 0x15940c28051120e 0x1b4c089818101d6 0x200c42a84a910ce 0x21c0bf80af000e)) (q (w 0x21741f1876b08e2 0xb7c3ef80931086 0x60616d87c70546 0x200c42a80d31175) (w 0xfa440c40d38546 0x122c032805106d2 0x19fc57f83f1091a 0x1c2be880310aa))))) (q (q (q (q (w 0xa8c1f1876b02fe 0x604284850501a6 0x1f7c16d87c7010e 0x210c42e80af05be) (w 0x2342028c4710126 0x2532057c0eb005a 0x1c08a8b130ad6 0x19fc2a7841082ff)) (q (w 0x34c057817f00a2 0x1f1c04381810a12 0x215416f82db0fbe 0x24c42184711006) (w 0x1eb2028c85d000e 0x1c02880878b0e 0x29ec03b405190ba 0x2d441d1894680ef))) (q (q (w 0x71c2b281c310aa 0xf4c55581151006 0x1eb402884710546 0xc0c1d140938f8e) (w 0x241c42a82e10fbe 0xaf440180eb0aca 0xf4c3d6805116a2 0x24c23887c70546)) (q (w 0x24e3d681f11626 0x24fa057c0dd02e5 0xb7402840d380f6 0x7fc13740938126) (w 0x2c62028c0510126 0xe6a049c74b1656 0x65c29f854116f6 0x200c42a874b1656)))) (q (q (q (w 0x1ca208ac3e51032 0x3f40b9c07500d6 0xffa07ec1a9027a 0x774164417f8666) (w 0x21740fe80fc8303 0x25207ec10905ba 0x5f4088860b0302 0x1dac1b789cd0062)) (q (w 0xa1c1a6843f05f6 0x4f40bf80fd0e96 0xb6c3d682d90fbe 0x21740fe861f0212) (w 0x216a018c1a905ba 0x3f60318095850e 0x20643d682d90fbe 0x44616d82dd10ba))) (q (q (w 0xa8408880350e95 0x6a430f81090062 0x6a43c789948063 0x210c30f81090062) (w 0xe4c581884c8063 0x206409088370542 0x11bc4c240358f5a 0x187c0848035093a)) (q (w 0x20640898121106e 0x187c469403585b6 0x137c0b481668223 0x150405b8b7b0856) (w 0xa1c132853f079a 0x5cc3a58b2b032e 0xd409e805b0222 0x121c40188551032)))))) (q (q (q (q (q (w 0xb643ef87ad0212 0xb7442e80870062 0x444069403585b6 0x2de01a8109027a) (w 0x12b41cf82bf07ad 0x2b6441b846f08fa 0x4b415081210712 0xd601a80b70226)) (q (w 0x14fc26f84fb093d 0x7b446240b78a82 0x2dc228844d01a7 0xbfc5ae89750662) (w 0x200c42a8353060e 0xa1c3b5818f0062 0x1f7c0cf82db0f5a 0xd40d2874b034e))) (q (q (w 0xd42618836806b 0x9ec22580d2806b 0x25ec1a882ff016e 0x654570840d12ea) (w 0x21c037803c81a7 0x184140885a807b 0x173c38e86730cf6 0xb3c1098b130862)) (q (w 0xcb41d381f11736 0x200c42a83330662 0x206441b87df010e 0x162037c85d0f5a) (w 0x1ca4130826d086e 0x51c11b8231016a 0x61c0c582f70296 0x234044808b03b2)))) (q (q (q (w 0x34c3a5876b007a 0x200c42a806f16ba 0x4ec09781090f1e 0x131441b87df0272) (w 0x134c40c803105b2 0x135442e82db0f5a 0x60c0bc4059806a 0x8c4295828a80df)) (q (w 0x51c0a480b50e52 0x15403788af09d6 0x234044808b03b2 0x34c3a5876b007a) (w 0x1e3c401885516ba 0x4ec097852f0212 0x20dc3ef80870272 0x206401882d9098a))) (q (q (w 0x217416d87ad09a6 0x1be02c803509aa 0x2312046c08d0079 0x103429e844b09e6) (w 0x2de0ca8975016e 0x2343a580630229 0x2d420380b70ed6 0xcb4430852b0a46)) (q (w 0x140c03783330662 0x4ec3ef87ad00b2 0x215416c82db025e 0xc408484871006) (w 0x134c40c84d510ba 0xc601a84c5106e 0x20da01ac0f902e5 0xc441480510242))))) (q (q (q (q (w 0x11cc23a83ee80b3 0x2d7a037c493091a 0x2de163808d873e 0xccc069c1f116e5) (w 0x26402a81ba8223 0x30c05d82210836 0x140c04e816f122a 0x5cc09188430222)) (q (w 0x3c40c80fd0e96 0x20dc16d87ad010e 0x54018882900a2 0x2dc43082d90fbe) (w 0x1f7c02888370f5a 0x218416d808705b2 0x34a00ac0311052 0xed425a80558a06))) (q (q (w 0x1f7c19980150996 0x14441b812305b2 0xb6c01888290f5a 0x23425a401590c2) (w 0x1640698503011b 0x21c02888370996 0xc441482db0f5a 0x23441b40998666)) (q (w 0xb6c04387ad00a2 0x1eb402a80311052 0x156430833305b6 0x143410c840d06d9) (w 0xf2046ca89032a 0x3e439481730112 0x23643a5808d0ed6 0x15426488430456)))) (q (q (q (w 0x14441b880310aa 0xb6c3d6801502ee 0x206419980311052 0x20dc09088610132) (w 0x574018882900a2 0x11bc4aa8a88802b 0x40409b80af0ed6 0xc44148051106e)) (q (w 0x82a02ac2d90fbe 0x38407383c7134a 0x11cc27289af0076 0x1b0c377835f0d6e) (w 0xbfc225827b10a6 0x28dc1a8840d12ea 0x13e40ca8ae10a82 0xee40188551512))) (q (q (w 0x22c0ec833d0315 0xb6c3c7803d0112 0x14441b89fb002a 0x5431c80311052) (w 0x1545ae874b007b 0xb643ef803b0ed6 0xb6c3d68087002a 0xd415980311052)) (q (w 0x2d743a5803b0ed6 0x20dc15982d90fbe 0xb6c04387ad00a2 0x20dc09080311052) (w 0xd6018882900a2 0xdac05a85ab0791 0x14441b8407089e 0x10ac21884028077)))))))) (q (q (q (q (q (q (w 0x1daa044c2db0f5a 0xb643ef8195007a 0x1eb402d80630e96 0x14441b812105b6) (w 0x57201ec0311052 0x9d40a2876b032a 0x180c303864d0696 0xf41e6839f097a)) (q (w 0x54311878f0a82 0x4840c582db010e 0xc44148051106e 0x23a2046c0350656) (w 0xee42ac84bd0ba6 0x234595809d0b6e 0x2d405783691336 0x137423984f1135e))) (q (q (w 0x62c01d80890a2a 0x215428181210262 0x20dc31186391006 0x21c00a83bd00a2) (w 0xcac018882905b6 0x283a01dc843006a 0x14f401e885b068e 0x2cac04e81770f5a)) (q (w 0xcac090818b077a 0x20dc31c89fb006a 0xb6c018882900a2 0xbac3b54089802a) (w 0x5dc044878f09f2 0xef4595809d0142 0xd419581210316 0x20dc00a863913f6)))) (q (q (q (w 0x226018882900a2 0x19341a582750289 0xe7c25e86030c0e 0xf3c1e683691336) (w 0x404221803d016a 0x14fc29c84f90ed6 0x484098818b0112 0x188c31c878f13f6)) (q (w 0x541de8051106e 0xc441482db010e 0x210c01d80350656 0x1d2c02d8094806b) (w 0x16402a88e7027a 0x206426582d90fbe 0x14441b8843006a 0xb6c01888290f5a))) (q (q (w 0x5600a8659002a 0x5401ac2dd10b9 0x1040708358802b 0x13944d7886d00be) (w 0x14540f8885b073e 0x25242818501096a 0xef42658451089a 0x24c2a082ff060e)) (q (w 0x1d2c27c828706a6 0x67c0d288430ed6 0x21542a481a90242 0x1eb402888371006) (w 0xc44148015031e 0xd416d87df010e 0xe7c0f8878c8077 0x24c28184cb096a))))) (q (q (q (q (w 0x6943b584f91292 0x14441b8121033e 0x20a400a87ad031e 0x213401a82db0062) (w 0x6a442140318076 0x540d380150062 0xc62bf89fc802b 0x124c5b38413107d)) (q (w 0x277c2a8403586e2 0x24ac35282708077 0x17ac239847507e2 0x1064a882d2807b) (w 0x35202ac29713c9 0x132c25a83b500fe 0x17e07f891080b3 0x65c29f845303b5))) (q (q (w 0x2262fb8636810f 0x23612a82590af5 0x19e2049c6630f8d 0x14b417240958662) (w 0x17ac11340998126 0x24e04987b0815f 0x2d606489ef07dd 0xb4c0fb82ab07dd)) (q (w 0x16142a280b505ae 0xda42cc86150ab6 0x123424587bf1106 0x1ee404c87c11216) (w 0x2d63e3852d0f8a 0xf2c2278023107d 0x55c3e240b78792 0x15cc05b40d38a5a)))) (q (q (q (w 0x11c1f7806f01a6 0x11d416882d30c8a 0x1f0405a85eb0bc6 0x243db819d0f72) (w 0x263de804f11b2 0x2600483330125 0x63431b81710315 0x21c428186270226)) (q (w 0x9cc13a86490c8a 0x1ec419986390b8e 0x117c2c940938452 0xba401e8814816b) (w 0x1b1c31588990552 0xa141a7850d14a6 0x1cdc0cb808707fa 0x24c2ef89a9016a))) (q (q (w 0x1ecc3e08253051e 0x1ec419984f70946 0x13e43a986150cc6 0x13c3dc87bd0f8e) (w 0x18da043c0990012 0x21c18b86cb0b3e 0x1f1c04c87710c2a 0x1ee400484f90ea6)) (q (w 0x1f1c04087bd009e 0x2602787bd0f72 0x21e3e385b50101 0x21c00485990101) (w 0x1ef404c87b90f8e 0x14b43e28543009e 0x1f1c33087c7048a 0x161c2bb8b5e8013)))))) (q (q (q (w 0x24aa027c33303e2 0x21a432183090852 0x178c239840911ca 0x14e407489210926) (w 0xb643e9408189f2 0x21e416875f1512 0x15d2049c2d90011 0x295c32240998856)) (q (w 0x6205ac33303e2 0xbc205bc3f707a2 0x34e31582a9066e 0x35609e807d05c9) (w 0x20a2070c14900a9 0x142073c83700a2 0x2214133405180d2 0xce412e85cb03ea))) (w 0x223 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,67),(3,66527433515093),(4,1474612),(5,1139529467276443805),(6,25994340371182922812669956),(8,1573027),(9,119860593524869),(10,2064565),(11,60480119447559),(12,119860593524871),(13,50583239294995),(14,119860593524883),(15,702641815212294172),(19,3837314624484532355088),(23,2150173129678587115110931150110740),(24,66527702065220),(25,98967322140813),(26,2211045120614873819911350741155844),(27,139102516093015),(28,340322912878047118435229522254512094617734),(29,2109620692289712716720283197128748),(30,2576128488947132086508292533665836),(32,47833453936662),(33,3837364160231941636103),(37,110016086962608883194429460),(38,8191327264454791561351),(39,67103352950395508716216361),(40,712789),(42,102266460979345),(44,67103315993876210384027793),(47,7969714102104635875461),(50,436895898602676297),(51,653661659850430338636724617220),(52,16979255381),(55,32039928803546089866297350),(59,2150150839503587105231471976267780),(64,314468810091798112895806906397),(66,1108005919353659542),(67,67707741920120082241601621),(68,1139548160517439667),(70,57179302666287),(72,2039860),(73,1581108),(74,14352044306644888666156),(75,3099179117818564100100),(76,495453140192845903),(77,50583239565331),(83,7969898751339095310469),(86,66525151436822),(87,1252047981113925694),(88,900825486711398464),(89,125357748330601),(90,69826370871337),(91,74357239914028594649202823),(94,7416370328338242347144),(96,7674764365205163180177),(101,604186376475573839181181763732),(102,38387896246746154290192452),(105,69823015378970),(106,614083548564168266533792022673),(108,163),(109,118209647952019),(112,797226205023789201),(115,16913187028),(118,10804756496),(119,16979525696),(120,9076798003793396162710),(124,118209647976595),(125,959370085461631123),(126,544975691448655889),(134,436900845800628241),(136,69825968095279),(139,1144024264971591785),(146,1837537925454880831),(147,999917878962151559),(149,125908377215139),(152,9408807865323961450646),(153,118210050556051),(159,17114521813),(161,702640713217089569),(167,3984965149812410785837),(169,2109620691987555080316468865810464),(172,1026926276277772352),(173,436899746289295377),(175,7969898772232433639560),(176,51130847731741),(177,311991418597666887982595514434),(178,1144006668691431464),(179,262471399174598936929398964252),(181,468425493705203782),(182,1026930677478531177),(185,138548264181897),(205,118210990080145),(206,572010485164662857),(216,9371648620262064889941),(217,92369781587996),(218,2150150837085292667578302660231172),(219,1000293939048493144323469443104),(220,73752924609699617221288146),(222,3173222820734786772998),(223,98531513050716736928202824),(231,8523595835),(232,10773132750418941878276),(233,10773348923201055662084),(234,292768064733552672),(240,810742502202318980),(241,1026915284316102788),(242,1026919682362613892),(243,1026919682631049348),(245,69822545518633),(252,7563885725885284810887),(253,11275657350),(256,8194355953691415560143200380420102),(258,468426593351049284),(259,14905446628856040898589),(263,3837251565841264443409),(264,76472528043445121845854343),(267,1139527817203302557),(268,571992889958408224),(269,70126147119328881762795688),(270,17614096561584327188257083269163991089),(271,1806001728584532012),(273,614083246664808810394586103956),(277,572010483352412177),(278,14647097636781151133702),(279,1182081069604079713180101155827970467391127618),(280,102266259734690),(284,55528357437478),(286,9683530055974472675523178019271357606829696057384),(288,1139514613868953628),(294,9371990937271434322085),(296,9334899274795613192332),(302,3355828239),(312,1252047979570151442),(319,609131789255712102804559675540),(321,1139536613296603300),(324,13423403151),(332,950370033166598281),(335,3173137230899041058820),(338,722987209224391705216009207848),(343,1031448024156020871),(344,103364630290565),(355,15101255878),(357,57180443779151),(358,12885688384),(371,69825297096763),(372,4094124070),(374,16979329088),(380,414377898989232148),(389,3837138962656239099909),(391,74356870735914802328141919),(392,869298643609600157),(395,1139514621251829917),(396,900805695502098460),(397,38387490355314592152240172),(398,125907840344228),(400,1139514621721690274),(402,16913473632),(403,9297771557680960929864),(404,9408947481311798935702),(413,981897982156013608),(420,468396903785209861),(426,1139547059529613432),(427,80273342496835),(429,59380406591561),(430,9335016377178527531072),(431,3984965149814021595209),(432,887298196832829572),(433,896305396087570564),(434,950348591616016516),(435,124804368744580),(442,9076811512392852299977),(445,17046528094),(446,14942313101453748117508),(447,486445941139349577),(450,1139536614974365860),(454,117112082825397),(459,42041541452770861791971978035911262340),(460,1026932878649892996),(462,572017632795410470),(464,722987208338893936035987955716),(465,1819512527936544812),(468,123708950937735),(470,238715522013962260),(471,9335034403677772824780),(472,12027664488512367419398),(475,572010484829003817),(477,981899631423717575),(490,17114136616),(492,69823350874134),(495,125908377288905),(496,9003024534998502449353),(497,382841706011574301),(501,1182081066944954317904660119170084953718407174),(502,125908377215123),(503,262470492295739760873408970758),(504,15053020595190753755202),(506,923326993851793540),(508,14905446628855168466976),(509,932334193106534532),(511,16913277054),(512,986377388634980484),(514,9002984002601856082053),(517,9261238420729274294334),(522,262473513614020486333089488900),(530,138551887863913),(534,138553766912105),(535,262463237744553761985037221892),(537,10805313564),(538,7933005284632488460420),(542,9076770979996205965462),(544,756671263690883112),(545,999919526551462038),(546,47153494017794983200202772),(554,14905446628856040955950),(555,101553347930352102320373776),(556,139104864895072),(563,1139533859148005463),(588,118761551593620),(592,1130537661385842836),(594,468428242618490948),(595,17046683768),(599,1144031967391498361),(600,441403896880578610),(601,628938829810491170219801157685),(602,999917878962077846),(605,1148536666665328775),(609,14430150837),(619,139104864944248),(620,119305065365576),(627,139646432968744),(628,139104663568484),(630,67103352950438944727810182),(634,16979574880),(647,32989308690452),(649,292763115857379348),(650,311992929939422362203222278210),(652,8043748802220925706402),(669,17114333248),(678,2576140871672366123685496119312428),(687,1062977070777794724),(688,4949482416688578074037550645952645),(690,1823994134176776196),(691,468414497984413703),(692,81917978779677),(696,15100870696),(708,51682885574697),(720,58830852235332),(724,1567305453124837404),(726,31435797989182994966487072),(729,200118431744044),(737,9150242665829321703544),(750,454910295165779973),(761,53332622811168),(766,1013428127551529110),(790,11275075624),(794,722987208486467894123423760388),(805,4685968447862150316094),(809,172881887584471195191372177407473497948218),(810,418870503634346005),(818,32038895677780574146437148),(820,57181181722631),(822,14315123785353289572356),(823,1751936540138848260),(825,1769950938648330244),(826,1787965337157812228),(827,414377898519330836),(828,1751958533056086060),(829,1769972931565568044),(830,3318039),(831,1842008532686258180),(833,1031441426817859781),(835,3350793),(838,46733606690845),(844,1139538264443338948),(847,3252503),(849,139104663568468),(850,3350807),(854,3837359656632179826705),(858,136902083084340),(859,3252517),(860,454899300049502253),(862,3350821),(863,14352044320389790793794),(865,1783483730447679532),(866,14794766178158820032578),(867,1819512527466643500),(868,1842030525603495980),(869,76473561164678446676459677),(873,6308945939),(876,3350845),(877,17114595424),(879,851279296895164548),(881,9334836216703174738065),(885,3318087),(887,14942340130748496445506),(888,10773132750418941878293),(890,1139538264443338916),(891,3318097),(892,3318109),(894,46733271146525),(895,80273342496875),(898,981897982156275784),(900,756685010740740136),(901,7084198295982559535168),(902,936844940499099784),(903,1026900988382969956),(911,900800198816596040),(914,954843394345042004),(915,864771401797632064),(916,138548264091780),(917,1143994578694602878),(918,963850593599782998),(919,1008886589873487968),(921,657604719426961424),(926,54429382639636),(931,257522056942888122233301475381),(947,7969930299079227113617),(955,69823350874153),(957,17614238568165740544017971682778382365),(959,3837377668281373466660),(964,1134992872366907445),(986,47832111587335),(993,1139544861982810300),(997,1139544861982875836),(998,8191340761509778399382),(1005,139099496185896),(1010,8449581680390435315848),(1011,2150098845719558045365482201071620),(1012,125909182521477),(1013,981901280825409620),(1014,1117012568181407864),(1015,86321663098964),(1018,959359089606967336),(1020,139654956302432),(1021,572010484292018208),(1022,2150158270771006118239079124811820),(1024,1116972980930379896),(1026,9371972920119111884869),(1028,7969952806079831261316),(1034,549500182937878567),(1049,69827176546369),(1055,32039670540121858879045636),(1067,1918587496001439842308),(1069,66523675041800),(1073,51682885648457),(1076,69825297276990),(1082,4161183766),(1083,1918587497101152796676),(1088,8053588008),(1090,6979723311),(1094,1144039658134380649),(1097,119303454769224),(1099,3837377681477190885412),(1100,8523726907),(1102,73753182891143743537709225),(1103,135255031472338),(1104,15053115172981817532478),(1108,999917878962102407),(1109,69827176415297),(1110,1026943868463816800),(1111,855770251199168654),(1114,85766202261532),(1115,972894631259349140),(1117,3557064724),(1119,1116974629257904180),(1120,4295393320),(1122,262470492037476332793191841836),(1123,262463237855265752723526688774),(1124,117653515960360),(1125,139654687866944),(1126,1139529467276443796),(1127,8560262140434176327816),(1132,69825498669118),(1134,46733808001044),(1136,292763116192899092),(1137,35737684910100),(1138,4026966036),(1141,69823350849574),(1145,8560262140434176311432),(1148,311994441502525245713119985710),(1151,436900845800923153),(1152,454892702778236933),(1153,6778429481),(1155,4026966052),(1156,572010483352567837),(1157,454914145604223049),(1159,1139531116745236676),(1161,4161183782),(1163,81919790981188),(1164,3984965149814021595204),(1166,7379508363184359145493),(1167,69823350874150),(1168,436895898602479645),(1169,8523227183),(1170,3726625148993387438100),(1171,8412616123095850721344),(1172,98414814044198),(1173,314468809833471633322033012780),(1175,454914145604149268),(1181,2039934),(1184,8560262141533687955592),(1185,69825297104947),(1188,436900846605959197),(1191,9371900798749305643046),(1193,1139527817807634633),(1195,1031443076219043973),(1197,65894242622850078675615876),(1198,16711843924),(1199,1013428127618637984),(1201,10133848102),(1202,572010484829069377),(1205,9002984003701568995476),(1209,8302003217603390636168),(1210,14905446628854698606621),(1213,436891499951816733),(1216,7969930299079226622021),(1219,1121513419298078901),(1220,887266306565939208),(1221,118211795779765),(1222,8302021240249378193558),(1225,6936718953624775065733),(1233,382843355748802580),(1235,515041091276020755919761637440),(1236,139102919516317),(1237,968371786755506323),(1239,53332421550148),(1240,572010485097168925),(1241,572010485097603104),(1244,57181181886505),(1245,57181383213097),(1246,9335025395928627847325),(1247,1117015317564457080),(1250,572010485298946113),(1252,1098997070630109205),(1253,69825498636353),(1254,534854480019712092008292262036),(1255,564565040962561218607280554141),(1256,1139528917520556180),(1258,972895730905170070),(1259,1117010915222388856),(1260,69827176046639),(1263,4021795574921199894572),(1265,1062977070777794597),(1270,57179302772777),(1271,57181181501447),(1272,60480119185430),(1275,468428243692281929),(1276,468428243826499616),(1279,139099496235048),(1284,69825297104955),(1285,69825297129531),(1287,1032256),(1289,16443154516),(1290,57181382828039),(1291,103908211408928),(1297,15089819494550180372486),(1299,468429892288651341),(1301,69826370846779),(1303,76471494859125663271723153),(1304,14905446628855839596585),(1307,436895898267099168),(1310,116004651442244),(1311,21103644601263457654040081686669410348),(1315,74961370777932934717407352),(1316,57181383196708),(1318,6778642473),(1321,122408425186410819356295234),(1322,119688342092277903713206338),(1324,436900846203641888),(1325,4161232934),(1326,1004420928095387712),(1327,8560262138234951311495),(1328,57177826205732),(1329,65289669010057028514799751),(1330,7564011834922329342097),(1332,6493974569610130817159),(1334,46732801286149),(1335,3837359659931050475552),(1339,468418347013840964),(1341,4362485807),(1346,125908377215157),(1348,436900846606229533),(1349,4219246330294658346999938901147780),(1350,67102983767830900373586054),(1354,1067410293070250052),(1356,139099495727144),(1359,9076770979996407218326),(1360,122060287959238),(1367,1116979029250982008),(1368,122604069830694),(1370,1139548160517644476),(1371,972894630990553221),(1378,69823350931504),(1379,972888030498160785),(1381,69823350931488),(1384,9335025395928628043977),(1385,1139528917520589001),(1386,139102651064477),(1390,69823350849558),(1391,7563957791726800871560),(1392,436884902144081949),(1394,15089914069593136472110),(1406,55528894308372),(1407,123314344747336099095494722),(1408,454892702778163205),(1416,2550317075),(1421,13429698115552707969092),(1423,17614238568164229386743457245607403566),(1428,9335119966572329345156),(1429,1135017066924613713),(1431,495453139924344905),(1434,1008926177124515936),(1443,119687567288493311217205314),(1445,14295834757),(1448,4161183785),(1449,103908211408944),(1450,572008835561627710),(1452,55528894365737),(1454,436884902143926289),(1455,572014331978850345),(1456,549493036447842323),(1461,436895897461628957),(1464,1139548160517644349),(1465,69825297104934),(1469,3837359658831538552840),(1471,14905541226988472623148),(1476,67627347935270),(1483,136352328122421),(1485,6980034567),(1487,292768064666509353),(1489,7969952817074612125841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753348 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x172c0fa892304cd 0x10ba08ac33904ba 0xa8c43a82d504b6 0x188c28f80f0825b) (w 0x4de1538b60825f 0x22da09cc36913c5 0x17cc0b34145899e 0x576233882c82af)) (q (w 0x1d7a0b4c5230f99 0xd920b7c75d00d2 0x5c609e805f00d6 0xaf40bbc0470379) (w 0xa8c19983d9123e 0xb4c0bb82d082ff 0x4844ea41778546 0x1e741b8879e8303))) (q (q (w 0x616009895a8307 0x32e30584950195 0x61e3e880690fa5 0x24aa0c2c0190309) (w 0xcb404a418d86d6 0x185c01c849a812b 0x132c0c040398c62 0x198c3d641818766)) (q (w 0xd4404682068377 0x1bbc28a864115c2 0xe1c10d408d92f6 0x23343d641d989a6) (w 0x76e3fa84c508f6 0x1e82087c10f0011 0x40400441ed80a2 0xcec28c89d48203)))) (q (q (q (w 0xcea0fac76f010a 0x1ff415d41fd8a4e 0xd3c1a982570a26 0x215401b8822840f) (w 0x42608480088427 0x2210dc2c90011 0x3d4004410b8216 0x416082800881eb)) (q (w 0x22110c2c50011 0x187c00442258c32 0x8a630e8008844f 0x22119c2db0011) (w 0xc4c0044237855a 0x91e18a8008848b 0x220eec1dd0011 0xacc0f041df83be))) (q (q (w 0x79615981e483c3 0x220f3c2b303cd 0xc8c00442498582 0x94e4c58008849f) (w 0x2212bc3210011 0x3e4004425b937a 0x976404800881f3 0x22130ca130011)) (q (w 0x2a140044265939e 0x36e06d800884cf 0x2472134c4c30011 0xacc111426d8566) (w 0x9be1c680088447 0x1b7a139c9870011 0xacc01942758566 0x5600a80088067))))) (q (q (q (q (w 0x352043c0870011 0xacc1cb40d58566 0x26065800884f7 0x2c02065c2b303b1) (w 0x86a0ecc37911ba 0x2a8211bc237048a 0x41c4ab42458a52 0xed45318a9e84fb)) (q (w 0x3dc06c83628517 0x3641fa428d9696 0x17bc1458b4b01ee 0x11841c0847b07c2) (w 0x620a2c145098e 0xed426385fd131a 0x2a7c09489728517 0x131c05b828d06c2))) (q (q (w 0x3dc5a5814508f6 0x48c145428d81b2 0xa342f7849706c2 0x131c5a580f701b2) (w 0xd82145c14508f6 0x12641c4828d81b2 0xa2c24d85ef016e 0x2de263814508f6)) (q (w 0x145c07880d709dd 0x17c41ba80b7003a 0x514145849b0bde 0xa7a05bc47b098e) (w 0x17ac23a82d50cd2 0x3c62c7889681af 0xe0c2db85970ab5 0x132c091813c828b)))) (q (q (q (w 0x3cc1fa407380e6 0xb843e9412381fe 0xa5e199839c8517 0x241c04ac0950cd9) (w 0x20d214fc0eb02ee 0x193c41c42a185c6 0x1e840f8891f106a 0x20d404888370542)) (q (w 0x244a145c8350516 0x46212fc25f04c6 0x23ac16b80490556 0x1a7c0f8858713da) (w 0x20da024c3330d86 0x134c3f242638ca2 0xa861f6812b0532 0x1dea065c5970195))) (q (q (w 0x10dc0c242a789e6 0x166c44e83db0832 0x181c26983870c36 0xfb4095829908fa) (w 0xf7c13380cb0542 0x4ae02884408197 0x1343358b970211 0x18940d4851b03b6)) (q (w 0x4ac3d0404d897e 0x11433f404d809a 0x76e12f8644830b 0x25aa0fec52103f9) (w 0x17bc02d83cb06d2 0x1eb2133c13d073e 0xa6609587a115aa 0xa8609582690f41)))))) (q (q (q (q (q (w 0x26c447087fb040d 0xa844e48305032a 0x185c23d87990f4e 0x4ac3d084c50f5a) (w 0xa643a8819512f6 0x27fc02687a30f3a 0x1363d68a990f5a 0x27440fe88a90fe9)) (q (w 0x1eb402684c115a2 0x1f6c09587a108f6 0x19843d1404d8f5a 0x7f617e850e8257) (w 0x592103c65f0f59 0x5dc15d42998c72 0x189c31b82fb049e 0x1d4414c86471286))) (q (q (w 0x1e7c02887ad1512 0x18542da812b009a 0x2a643d642998f5a 0x1eba14cc2990543) (w 0xa6614c82ad87aa 0x7d6265812103e9 0x2d4a159c235120d 0x18542da863704aa)) (q (w 0x19143d686271712 0x172c0dd8797066a 0x1d4415c824e857f 0x23141a68ae1046a) (w 0x178c31b806505f6 0x1e9c32285e50c4e 0x594026879f0f32 0xf22160c6391132)))) (q (q (q (w 0x6ca161c36b089e 0x1e643d3818f011a 0x65c1428350811b 0x7560ea834e8367) (w 0x9ac56f83bb0e19 0x1d4402d818b0682 0x75429a8195079a 0x231404681b30e6a)) (q (w 0x12f41cf82890586 0x140c3cc87a70242 0x16141de86390946 0x1434283804d0f3e) (w 0x180c2fc86410686 0x2054475408d8f56 0x1a7c04682a9015e 0x12f41cf82c314aa))) (q (q (w 0x180c31886330242 0x140c3cc87a70bf2 0x1e7c3d585850946 0x236320863b009a) (w 0x1d44127817705f1 0xbec1a78ae10a66 0xb04320808d0c6e 0x141c026879f0946)) (q (w 0xafc14c8a990a1a 0x185410387ab0b0a 0x2363d6812b0b6a 0x17e4300814503e9) (w 0x2343ce85b50c6e 0x6fa057c7ad0c2a 0x191433d85e10dd2 0x9545c4412b9456))))) (q (q (q (q (w 0xbec05741b393b2 0x6fe0b2834e815f 0x1cd43a8812100b1 0x6fc3b78197032a) (w 0x6ec3cb86610f46 0x18e414c8503015e 0xab43d6808d0f3a 0x166026879f03da)) (q (w 0x236489804710e9 0x1c22057c22d00dd 0x29c08080f900e6 0x6fe090819f0996) (w 0xc1c17f89230479 0x1e9c0b2890906a2 0x14344d886390f32 0x654026879f1292))) (q (q (w 0x245c10d41658a82 0x6ec5cb81be83eb 0x3ac0ec41bb840e 0xf3c022866e81d7) (w 0x74451382c30d66 0x6fe014847513be 0x67444b890b0486 0x155a0e8c9af1232)) (q (w 0x2bfc4ef86bd0de2 0x2a5431b41d989ee 0x53a11ec6270bc2 0x1c54025414f8486) (w 0x8f406686bf03b2 0x53c17d89af09ee 0x744249404b844a 0x1784066404b8096)))) (q (q (q (w 0x7462ab855513be 0x178c2f380cd0075 0x13dc0e882b7091e 0x26bc0a7804b0e8e) (w 0x13dc4ef837e8077 0x16cc11687168097 0x17841e48551074a 0x13dc02580cd0896)) (q (w 0x464069812c829f 0x19cc354869d0282 0xb0c1e78045045a 0x24640ce89df144e) (w 0x38c3bf81cd029e 0x1e643d380eb1346 0x1643d289af0946 0x242a069c04d0f3e))) (q (q (w 0x24640ce8493037e 0x8f40664141935e 0x8944d781410096 0x93c1bf8a49047e) (w 0x1e9c0b6803b01a6 0x1e940c181550f32 0x1343cf879d00b2 0x6ec1ea87af0f5a)) (q (w 0x12c10387aa8097 0x1642c087a48097 0x11cc4ef40cd8f3a 0x277a0a0c48f01a7) (w 0x34c24585ed09c6 0x34e11f8141056a 0x1e7c0f6804b0c59 0x3340a9404b809a))))))) (q (q (q (q (q (q (w 0x1e943cc879d0306 0x1343cf84f900b2 0x1660258751032a 0xef40ca84f902c9) (w 0x1e7c2b887a300b2 0x12c3a882a1009a 0x13616f804b855a 0x61202cc33903b5)) (q (w 0x8e1e783c90046 0x20e2066c1471355 0x20e20a0c82b00d2 0x145429e415384c6) (w 0x32c4074165946e 0x1c6038804a82db 0x57a0c1c2e30095 0x210a0afc36106c6))) (q (q (w 0xe428c418582ba 0xe61da847b15a6 0xd4c19782810d91 0x6ee10c8ae5069e) (w 0x7a04bc029012d 0xa920dfc72f032a 0x13dc57f88c50d7a 0xccc20541cd89e2)) (q (w 0x198c31b872b0e4e 0x1c3c30a85b50ca2 0x1c7c034872d124a 0x3cc09481350fde) (w 0x1ac0be80dd0202 0x1f4025807500fe 0x5dc046806e8253 0x38607080c4826b)))) (q (q (q (w 0x7920e8c09d0fdd 0x16f451787c30c2a 0x15405d809f0462 0x7e400c409f829a) (w 0x5ec158806b013e 0xd0c008817d0202 0x1c3c2ec827a813f 0x374236871f124a)) (q (w 0x1fbc02581030202 0x2ee07982b106ce 0x48c05d812901c1 0xd0c008817b013e) (w 0x166434c401182fa 0x20c265815e813f 0x12c0e4817e8177 0x4a61b182c681c3))) (q (q (w 0x1cba0a6c46d0ecd 0x1984393872b0456 0x1ccc02586630ca2 0xd8c1b084cb029a) (w 0xd601a835a829b 0x7a0afc6630e51 0x131456a896b0ad2 0x1c9c3948617051a)) (q (w 0x197c3f6417b82be 0xfec0bd872d006e 0x1ca406c83f50802 0x1cb401b880082f7) (w 0xa340bd825304e6 0x5ee06c83650e52 0x5ec1d780bb0299 0x3641fd83f50802))))) (q (q (q (q (w 0x167402540bb8e52 0x100405d8704829b 0x5f606c83fb07ea 0x162c025809f0e1d) (w 0x76614683670b22 0x7c07680110e65 0x57c3938b6b041e 0x12c0e082750066)) (q (w 0x27c30a85b50ac6 0x5ec392828d06ce 0xfec394817d03b2 0x384395401181b2) (w 0x1ca433186510e4e 0x1c3c0bd872500a2 0xccc0de401f8022 0x289c16183cf008a))) (q (q (w 0x8fc0a7819d01a6 0xdfc3bf89a30a96 0x1bfc01d89af00a2 0x7fc008870f06e2) (w 0x5ec3928357003e 0x46394817d03b2 0x7c00882df0e4d 0xd3c15b848e8023)) (q (w 0x1c641d185571636 0x28dc53786ef13be 0xa8c35c8371135e 0x188c0908328803f) (w 0xd941b180110e56 0x1004394817b075e 0x4606c83fb07ea 0x1ca400886610e5d)))) (q (q (q (w 0x7c415189628023 0xb8c266804b0972 0x1fb4310836506c6 0x10040bd83af0022) (w 0x3641fd83f50e52 0x84a019c0910023 0x18fc092403b80a2 0x34e2938126813f)) (q (w 0x101202fc1ab00bd 0x89c00440e189a6 0x4962c5835e8013 0x5c20a7c2590365) (w 0x71c0da41718356 0x6ce149804a82fb 0x12a0dac2950095 0x166402541bd83ae))) (q (q (w 0x75e14d804a838f 0x12a0edc28f0095 0x20c025407d80fa 0x1e603c804a8107) (w 0x12a036c06d0095 0x85402541e58466 0x7b60ff81fa8097 0x7820f1c1ff03c5)) (q (w 0x7fc5cb41e183fe 0x7ee2d0865283f3 0xfec2008129075d 0x1ca40bd80d907ea) (w 0x178403281fa8253 0x22ac4348a0b0c92 0x6fa032c33306e2 0x277c31b8a37049e)))))) (q (q (q (q (q (w 0xc3c2fc8a49047e 0xdfc2d88065040a 0x2cd4328872b135e 0x1c7c1b881d90252) (w 0xd5c04980bb0e4e 0x10041d78011044a 0x1ca406c83f507f6 0x20040bd87250e1e)) (q (w 0xaa402440338066 0x2214328872b11d6 0x1bfc0f882090502 0x1c9c2b181c100d2) (w 0x5ec39281c702be 0x156c2be85951002 0x8941b3828d0b6a 0x4601980110e52))) (q (q (w 0x1f5c3e780cb0fa1 0x196330815c8067 0x8c2034c2270435 0x74a05dc1b503b6) (w 0x19e408c86b30006 0x115417e83030cfa 0xb4c0fb82bb057a 0x4a615182d102ee)) (q (w 0x57609e81f90105 0x57e041814d07b9 0x7400c80130021 0x7601b880a8027) (w 0x233a0bdc02903a5 0x46c00841b5829a 0xa240c5411b823e 0x9340f0411f896a)))) (q (q (q (w 0xe0c2cb88f2837f 0x2cd428c894083b3 0x7e408241db8f06 0x2ac402741e1827a) (w 0x2fc12581e6809f 0x75c02980570096 0x3e007846d14be 0xa8c17088eb0fa9)) (q (w 0x14e0c181f10122 0x14e02986571089 0x14c42084a30309 0xb401588ba80a7) (w 0x28c41d18a5a8057 0x1b4534402d8502 0x22b42c2816c80af 0x10b4065842480db))) (q (q (w 0x114c4c4896a817f 0x1fa4157801082db 0x1c403c8010830b 0x1e6029882c80e3) (w 0xdc407584a50069 0x29ec01ac1290a8e 0x8a075c1770546 0x3aa011c0e30912)) (q (w 0x4a0f3c32b011a 0x8d414f41fb95be 0x1c48388e506a6 0x12240e9873c83ff) (w 0x73453789f906e6 0x75c03e81fa839b 0xcac09081690262 0x56c07681291656))))) (q (q (q (q (w 0x1b0c35b81cd0a82 0x29ec0ff830305fa 0x2064073876b003e 0x14151868d10aa) (w 0x7e32881e5000e 0x79c09881690025 0x75c03e812115be 0x39c003876b0e96)) (q (w 0x65c0c788551032 0x794328801f032a 0x7c3288424803f 0x4c627084b0803f) (w 0x59c19686550401 0x1ae409888c50dde 0x194441441318546 0x1b6c29d801f02d3))) (q (q (w 0x194400a401f8cb2 0x74e0518012839b 0x146200fc04d003d 0x9140ae812f0246) (w 0x36431284bb0242 0x1daa097c19f0996 0x4bc507868d0ca2 0x257a00fc01f0c72)) (q (w 0x7c0b4412f88d6 0x7c32880e6803f 0xda430481f4803f 0x5a6114855f0aba) (w 0x7e026801f03c9 0x68404581b30189 0x31602687d08117 0x4e615e81390925)))) (q (q (q (w 0x2c420d9c1ab14c9 0x86a0f3c85710ee 0x17b2085c10b1326 0x8320fac2ab08ea) (w 0x18e450741fb8616 0xaac06482d483ff 0x8260358010840f 0x7c106c34303f1)) (q (w 0x7e2107c1cd0c4a 0x8561a182138c4a 0xfe20ffc20f03fd 0x2dc4472420f805a) (w 0x126c24b80dd083a 0x4fc0ff42198c2e 0x8161028514827f 0x2b7a112c1070021))) (q (q (w 0x2b543b042278356 0x1db2119c3051086 0x90e3f0882b16d6 0x1caa0d8c1b11055) (w 0x2b9207fc0f301fe 0x2dfc1a78351029e 0x15bc0fa414f8a26 0x156c2a289f6848b)) (q (w 0x20142dd81c70c2a 0x108c537801306d2 0x137c43085151352 0x4fc42c84a30a82) (w 0x137400941c7946e 0x89c06181650146 0x1d3403e81ab03ae 0x1124229844b0a62)))))))) (q (q (q (q (q (q (q (w 0x4fc42c84a3038e 0x28c4d48012838f 0x6ac0eb82270186 0x114c3a6886100fa) (w 0x20ac0e3853f0892 0x53a051c005027e 0x28dc4d983f10046 0x914138414f8a82)) (q (w 0x24ac31582e91132 0x22ec472823b061a 0x1b5c0e3c0050546 0x1452a869f14a6) (w 0x53c25181550a1a 0x1452983f10046 0x15042868a371366 0x92e02687d8848b))) (q (q (w 0x9362d385a31066 0xccc09a4245848a 0x95628682538946 0x4ca12cc2450a62) (w 0x269c386823101e6 0x1ce403e81d70116 0x13406c815501da 0x114c22482590117)) (q (w 0x3b6051824d048a 0x4ce37781b7147d 0xae42f483ab0085 0xd4c5118489046a) (w 0x14f409983030a26 0x26cc29f844b07e2 0x19944724043946e 0x112404541b79176)))) (q (q (q (w 0x14fc22980430a7e 0x1409f80ed06f6 0x32431a40ed8146 0xc08c42458cea) (w 0x1acc3508031048a 0xbf433c821f0d86 0xd440ea834f1246 0x1141518add0666)) (q (w 0x103c0b58b7b0826 0x140aa84a302ce 0x59e283850d1046 0x5ae11381d30185) (w 0x11243a0807d03ae 0x26a40b3854102b6 0x59e062819f1052 0x744414870d0dc5))) (q (q (w 0x75c03e81ab0186 0x1124229874101b2 0x28c07681670a7e 0x3b60d0816a8147) (w 0xd441a7892308a9 0x294c02687cf0666 0x204c3f1854109ee 0x9c20b3c13f1036)) (q (w 0x295434f82a30666 0x206c40987e30946 0x75c076416b827e 0x114439f81a180fa) (w 0x112440c89a902d6 0x59e0b385310136 0x59c0b5c04d0f9d 0x874181835282cf))))) (q (q (q (q (w 0x282c29f85f30266 0x1f40eb82268267 0x108c22680130e7e 0x1343e789a90266) (w 0x1f8c0b3853f1032 0x4fc40d89b31026 0x90a051c0a31016 0x71a099c13f009a)) (q (w 0x1504011814f09f2 0x1a8437786d707e2 0x14283850d0d8a 0xe8417c414f946e) (w 0x22d4074892f0cee 0x14c4057800104aa 0x1bbc52a86bb029e 0x143451b80050946))) (q (q (w 0x93405181330a0e 0x22d2000c0a30266 0x41bd89490086 0x28c09f80050266) (w 0x10e18289088003 0x1f4409f882b0eba 0x60518001009a 0x24842f588e102d5)) (q (w 0x4405875b04da 0x117c00940018146 0x75c56f80ed0147 0x1f443080af9352) (w 0x4fc0c781970e9a 0x3aa0a7c13f09ce 0x2b7448f8333008e 0x14cc1bd80478546)))) (q (q (q (w 0x20ca075c13f0946 0x94a0b3c5a70b46 0x53c0b380eb033a 0x8ec18640eb8002) (w 0x1b6401188e51176 0xce412f86488047 0x6dc2448a76838f 0x73c0118aff038e)) (q (w 0x4fc29b853306f6 0x40a7800502aa 0x5c511402381d6 0x23c0de8250802f) (w 0x2ac00883170462 0xfc420380130152 0x5543ef81b7002e 0x51c02680d90176))) (q (q (w 0x110c0c4818b0292 0x190419c83370242 0x140c28381350656 0x674002818f0946) (w 0x1124229808a811f 0x92c0a7808f0a72 0x8e07580010046 0x2064045c07d015d)) (q (w 0x23e0c781970e7e 0x1a74249802b0ce5 0x14046827102ee 0x5aa054c09b0546) (w 0x8e0008023011e 0x65c3a0808b1051 0x8c00080c5031e 0x1d6c3b280468047)))))) (q (q (q (q (q (w 0x128c1a181950486 0x11e0118001027e 0x8c02381611169 0xc240c6408f8002) (w 0x1bf409a849308e6 0x1f640ce80e91242 0x2ae00287cf0eaa 0x2aa057c36b0079)) (q (w 0x11c099808f009a 0x312023c4a30046 0x8c023875d032a 0x4fc08b40018002) (w 0x1f2c37a40238002 0x2cc21286150b6a 0x23940e082fb0afa 0x8c199817702fe))) (q (q (w 0x405880010946 0x16144054023809a 0x2bfa000c0010046 0x8e28685330376) (w 0x82a023c3ef1479 0x12f2047c05d03e6 0x11e1cf83ab008e 0x2ae3b68b6b141d)) (q (w 0x2059c6630f9d 0xcdc5a840c5842a 0x7e2075c1eb036e 0x23c33f41338cc6) (w 0x13c44958aff0386 0x8b4358413589ee 0x29bc1e7819900ba 0x122435681350896)))) (q (q (q (w 0x29b407580e302ee 0x1f64331885481c7 0x31450780e301d7 0x55400080050946) (w 0x1bc0f782e8818b 0xfc209ac8e5036e 0x14e42838641002e 0x1ab4229836b033a)) (q (w 0x51c0b980ec802f 0x2e4076414b8296 0x284290831102ea 0x4840a588af0312) (w 0x110a05cc0d9053a 0x11a429c80130a06 0x48405c844908be 0x4cc3ef874b0346))) (q (q (w 0x3740bb832b002e 0x6742518625026a 0x3ac0aa8a0f03d6 0x400280c5042a) (w 0x2bf41be848e802f 0x2e7c0bb886908aa 0x7ac53683330046 0x128c40c80b309ee)) (q (w 0x4fc40d8813000a 0x2e7c04687e68047 0x206205cc1eb0666 0x204c05c87cf0cc6) (w 0x4fc40d80230136 0x400b800514da 0x1d943bb80e2802f 0x4fc25181b109f2))))) (q (q (q (q (w 0x8e00b8001000a 0x124a05cc1670171 0x3a41d68921015e 0x198c3aa40af833a) (w 0x26c05c80af0ed6 0x2ac05c80eb14da 0x4fc25180230136 0x5c0008a6d000a)) (q (w 0x206434680b28047 0x5e00b80230eb6 0x8e199850d0c91 0x1d2204dc2a314f5) (w 0x22e0c781970116 0x2144462831b0045 0xbf404d83030ffe 0x13dc32f808b1596))) (q (q (w 0x8e32f84d709e2 0x1d22044c6050111 0x26e22484530342 0x197c0118ad5104d) (w 0x13142b4849a8047 0x209c351876908f6 0x197c011876909f2 0x217a011c18310ba)) (q (w 0x29c00840ab8eee 0x83401140af80e6 0x2e63bb88608167 0x8c059865f0cae) (w 0x8c32f83248047 0x217401184590167 0x13ac3f640238166 0x2172059c43d096e)))) (q (q (q (w 0x38e01180c581de 0x38c17080ef0fbd 0x21400940238046 0x38e06c8230810b) (w 0x1462075c0d904ad 0x36436540ef81b2 0x4d606c86e28267 0x1520a5c0d9042d)) (q (w 0x3640b8405581b2 0x58606c825c829f 0x10d2091c0d90245 0x36401c416b81b2) (w 0x2ee06c80ba8073 0x16418483010829 0xa8c07486fd057a 0x37c072800c80b3))) (q (q (w 0x242442f400d8546 0x21743b483050ca2 0x198442e40d9818a 0x3640b8c84101cb) (w 0xc7403d81be81b3 0x53a03dc59703b2 0x15020a7c27f0906 0x8c04589a90136)) (q (w 0x217406c80c5102e 0x8e42080c5041a 0x2bf4523807b1095 0x29c06e80f302d6) (w 0x1f740d688810242 0x22e01184cb01b2 0x212c0e485830415 0x17dc30489bf028a))))))) (q (q (q (q (q (q (w 0x16c0a389ab151a 0x2b1c039813d1002 0x4840c080a70116 0x3643ee81f1035a) (w 0x196c01184cb1102 0x233c52340738fba 0x88c05380f302d6 0x132c06c819f0242)) (q (w 0x26e2da87c28117 0x132c22d83b302bd 0x212c274809a828b 0x534041808a8137) (w 0x8c03980ab0686 0x12ec55782228117 0x132c06c819f0242 0x22c01180730686))) (q (q (w 0xcac08f402381ca 0x15144dc40738a36 0xb8432f87de8117 0x366471876a8157) (w 0x2ac0c1865f0171 0x1282011c0230cae 0x142c2c440b98be2 0x20d44b2881681cb)) (q (w 0x51e42f80c50046 0x51c021814b0ed1 0x217c062885d06aa 0x3dc11240c58046) (w 0x1d603a85c2828f 0x21720a5c051104d 0x5c406281738ca2 0xae446382bc818b)))) (q (q (q (w 0x5d6065884c82e3 0x5fe06f807715c1 0x420abc1570a79 0x60c062403f807e) (w 0x31407288ca8307 0x3960c180230516 0x60c01183b70515 0x24ec06240e581ca)) (q (w 0x636298822e8317 0x58a072c0e50315 0x3120b1c5050a12 0x312072c0e50cae) (w 0x197c06240ab8156 0x1dac5d1874a8317 0xf6402182870226 0x2064430817516b2))) (q (q (w 0x13640c180ab0316 0x2ae062865701ca 0x39a072c1f1129d 0x2ac3e880e50c9e) (w 0x8c06282e10306 0x1e433380c48157 0xa2c02880230156 0xdc3af40238046)) (q (w 0x198441b40ab8ed6 0x218409f8836818b 0x8c00b882881cb 0x1f8409f87d2802f) (w 0x20b409f88448307 0x20c409f88588317 0x294c52c86ee832f 0x22ea0ccc97b1362))))) (q (q (q (q (w 0x6620d0c8e50476 0xacc5624199832a 0x5ec47241a38606 0x314416417b920e) (w 0x31409f87f8818b 0x4fc41741ad81ca 0xec41841bb909e 0x6f60ff81408077)) (q (w 0x4ac32485e10131 0x26619981671066 0x2032036c06d103d 0x2dc415401d803a) (w 0x4ae09f881b108a 0x206a04ec09d0021 0x1d7a0dfc80d027e 0x20aa0e1c76d027e))) (q (q (w 0x68c04c41c783fe 0x1400688e08393 0x36199808d0546 0x36606e810301b1) (w 0x74615c80970575 0x132c09081810109 0xd4c11a817a810b 0xfc435b8ae5120e)) (q (w 0x14d42278163168e 0x14241518a7b000a 0x151c09841638a0a 0xf240ad840f031a) (w 0x142848163004e 0xe9c1518a7b1736 0xb2c22788f88263 0x2cbc47f8477004e)))) (q (q (q (w 0x206453d813110c6 0x1442a84250fbe 0x8c01b82a3090e 0x64406a874a804f) (w 0xb4c1a78113012e 0xa8c15d87df0c4a 0xffa04bc023120e 0x9c03c8023006e)) (q (w 0x194441c4027809a 0x9e013815281ab 0x1b24369809f026d 0x21d4010832d00ee) (w 0x29ec00281130236 0x24040bf40218546 0x67c3b5878911c2 0x14312802102ba))) (q (q (w 0x8c15186b90a8e 0x196403c40218fbe 0x21840ba80d90042 0x9c269803b0fbe) (w 0x54c0268023006e 0x1e2407d8070804f 0x6a404b813d05f6 0x7dc089807909a2)) (q (w 0x2d5448980410a16 0x206406c8333074e 0xdc01384870fbe 0x572020c04d0046) (w 0x8408980790352 0x18943ef80d907b2 0xdc0ba803b09a6 0x9c020804d0046)))))) (q (q (q (q (q (w 0x2ec2eb804a8043 0x7042f68627156a 0x91445d81490a8e 0x324068817900e2) (w 0x4640cf80fb0006 0x2341ec82a3000a 0x9c48f81e90666 0x1adc01088370206)) (q (w 0xbf422a86c30cfa 0x23405581d105f6 0xccc00681a307b2 0x45441884870fa6) (w 0x8c01080270546 0x1444154021809a 0x9e0118021003e 0x61c01189cb00c9))) (q (q (w 0x134013802101ce 0x294c450864a804f 0x80427b8ae50636 0x4a405488e503fa) (w 0x207400288d902ee 0xa8c08a81a31062 0x9c41c8333011a 0x3140118021003e)) (q (w 0x15fc0944041804e 0x20c440e81150082 0x9c41c83330546 0x7e0118021003e) (w 0x7c073804d030d 0x28542b2401f8042 0x8d4363812d012a 0x2b8406f8353065a)))) (q (q (q (w 0x39456a81c3032a 0xa8c53d8859000a 0x12cc48388e50052 0x4fc23d84c50306) (w 0x86011801f0946 0x4840d48267113d 0x840c5812b058e 0x12cc47280dd090e)) (q (w 0x128c23d84c50306 0x86011801f027e 0x1f407b816d0e71 0x7c262805b00e2) (w 0x69438583c8804f 0x13144b5813d06d2 0x2ca431b40298242 0x49c00c82fb121e))) (q (q (w 0x374083814711ca 0x17e41cf82190052 0x11ec26284b7096a 0x661de81210c2e) (w 0x75c0d2841f00ad 0x126c39c8497028e 0x642818a5d021a 0x185c23d84c5004e)) (q (w 0x7c3ef8ad50eaa 0x297401c84b48033 0x48400c87cf12a6 0x1f7c00f847b098a) (w 0x1c42ff80cc8033 0x67c09e822304fe 0x131431280d90ed6 0x44c251800d08f6))))) (q (q (q (q (w 0x84011801f07b2 0xe640698210804f 0xef424d8107028e 0xa630b847b098a) (w 0x55c222800f0285 0x172431d80e1029a 0x17b401481c90eb6 0x1c412285490a8e)) (q (w 0x31c00180c901a2 0x1b0c33e86b704e2 0x2b5410c811508aa 0x102c17e80270c2e) (w 0x23446c811303a2 0xccc00681a307b2 0x11ec26284870546 0x8400c8167000a))) (q (q (w 0x2732001c01f0946 0x198406c876b035e 0x74417d8233016e 0xccc00683d9011a) (w 0x11ec26284870546 0xc166801f0946 0x7f42a640038042 0x5dc05481150392)) (q (w 0xef425180051052 0x23640d182a30002 0x3e011801f0666 0x6043f584070635) (w 0x1d740e889a905fa 0x2c7c4724019800a 0x172400c81770152 0xef400281150392)))) (q (q (q (w 0x3415181670002 0x2341ec81a30946 0x8c00f833311b2 0x6d2007c003001e) (w 0x88c00980ff076a 0x4840cf81811352 0x20ac072868d0386 0x4fc2518625001e)) (q (w 0x7c00080830996 0xb9a007c0230006 0x23940db88a90a06 0x88c00980dd0246) (w 0x18943aa819f1352 0xa8c08887d90996 0x4843ef813f0fc2 0x7c000800f0302))) (q (q (w 0x16200cc0230006 0x178c01e802b06ee 0x24840d0850d0926 0x64074808109f2) (w 0x1f843ec84a3000a 0x3c3e8801f027e 0x5aa007c0230006 0x88c053815f01e6)) (q (w 0x18943b581af08d6 0x210c00cc01f0046 0x207a010c01f0996 0x104c01840278cc2) (w 0x18a446283770922 0x17742b2847503ea 0x23940fe812908aa 0x17242b78021004e))))))))) (q (q (q (q (q (q (q (w 0xef4111809901ba 0x59c00180050c4a 0xa8c088891f0346 0xf640898333011a) (w 0x8c006800f0866 0xd2010c01f0946 0x128c414881902ee 0xba014c01f011a)) (q (w 0x7d431480a90b52 0x8042b286f908ea 0x5dc09485470bba 0x2340108029004e) (w 0xa8c199800d0222 0x59c0078003000a 0x3c166801f0946 0x128c0078023035a))) (q (q (w 0x2c3b14003803e 0x8c23d80bf0196 0x2b5440c400b803e 0x7c01180010632) (w 0x6040ec87ea8003 0x20a43ae88211352 0x59c094400d8996 0x20c005800d022a)) (q (w 0x15fc2c280010996 0x10c19982a30046 0x6001801f0946 0x10b400c811d0309) (w 0xc2c288931086 0x2e00f84a30046 0x1d840ec89a903b5 0x2c097857d115a)))) (q (q (q (w 0xc2c288930106 0x10cc00f84a30046 0x2064330880e8017 0xc2c2800b001b) (w 0x1bf4193400b8046 0xc1401185850afe 0x1a34036400f8106 0x3400786610046)) (q (w 0x8c00085850016 0x3a409c40018006 0x15f44d4875509f2 0x15fc01985b50546) (w 0x20c0ec80130b0a 0x2c40a281590996 0x1f7c176801f0046 0x70a000c0030002))) (q (q (w 0x128c07283e31352 0x4c1518023003e 0x20c41581d9028a 0x223408b80cb0996) (w 0x128c00180010306 0x134011801f027e 0xe01182130003 0x2132005c05d0acd)) (q (w 0x42006c0011206 0x1584454818902a2 0x4c2f785fb0a42 0x1ec2cb832b010a) (w 0x4fc000800d16a2 0x69c09084cb0046 0xa007c1810006 0x47a007c00f0cc6))))) (q (q (q (q (w 0x2d4430d832b0372 0x4840078001001a 0x198c23d8003034e 0x1cc5a8400d8006) (w 0x3c00080171086 0x198c00181a70242 0x210a006c003001a 0x1314264800f002e)) (q (w 0x161c001800d0cc6 0xfaa006c0230002 0x5f448388bb02e2 0x1ed428581cf0da6) (w 0x8c006803b000a 0x3e00081eb0546 0xd0c0078663106d 0x283a007c00d090e))) (q (q (w 0x3e001800f0686 0xc007866b00f1 0x1ddc0004003801a 0x3401181ff0282) (w 0x3c3318186801f 0xe001800d01ce 0x3624c86831199 0xa007c2a70a79)) (q (w 0x600080230b0e 0x7c4027400383ca 0x404840178666 0x7e00082688033) (w 0x1a7414081fb0ce5 0xaa406781190092 0x172c47582d70756 0x1405a81f116be)))) (q (q (q (w 0xec010c3330b22 0x121c00e809306ba 0x5401b81e50196 0xdc06a8001003e) (w 0x76000801f002a 0x8e000824f1569 0x4011824f0011 0x272c00c84d68013)) (q (w 0x241d440278516 0x233405c827d02c2 0x1e4268800d0932 0x260008109004e) (w 0x7400486b50fb9 0x40498015003e 0x96c30580688013 0x36000810f049e))) (q (q (w 0x408780b90045 0x9e2c38a60803b 0x20ac41180211015 0xae494821a8053) (w 0x5a017c0010029 0x17ec04240318996 0x1d32019c385063a 0x88401382870336)) (q (w 0x401880330382 0x67c07c80ae8063 0x409084cb0202 0xa60048028806b) (w 0xec408c86a50dd9 0x17242b682ab13de 0x845af88eb05ae 0x59c19981f1016a)))))) (q (q (q (q (q (w 0xee044821a8073 0x25d2020c101049e 0x1c32021c1950332 0x69409a81b30146) (w 0x126000824f0202 0x6c2025c5870071 0x400482290082 0x16d41148040809b)) (q (w 0x22c2b140418002 0x5944d78369077e 0x6545448541084e 0x8a402680410eda) (w 0x6fc2c888590b6a 0x1f0c02440418002 0x1594103801b0362 0x82c016805b00c2))) (q (q (w 0x7041248027011e 0x7c407e874d0082 0x216400485b50452 0x12c00081bf0b22) (w 0x6e00280310052 0x2cc25c80db02d5 0x17ec303838b13ae 0x132c1c2831d0506)) (q (w 0x8ac3a440298002 0xf743e180ee805b 0x8a403f846d03b2 0x42cb84cb0b6a) (w 0x217c0148249005a 0x93c01540298002 0xae00082290202 0xac016c0430ed1)))) (q (q (q (w 0xae40b81f110a2 0x117c0a7813b0185 0x4c14880a50bf2 0x6ac0d981330c6e) (w 0x16d411485490136 0x275c124822103ba 0x1d24002802b03be 0x442f833316ba)) (q (w 0x217c0148817005a 0x14017801b10a2 0x6e00081cd0006 0x8dc13c81c1004d) (w 0x2f43e180e301da 0x3ac2da82290202 0x69403f846d0e1a 0x101c54540298002))) (q (q (w 0x294c0ee81df04f2 0x6544ba816906a2 0xa40b7808709f2 0x1c3401785b501d6) (w 0xccc2cb807f08da 0x20e41158743034a 0x14bc001883103fe 0x1441a8009103a)) (q (w 0x2032014c0010036 0x7fc41c80290042 0x2400d88351062 0x4460401b8006) (w 0x404981828053 0x440a880da8057 0x7640098a5d1152 0x7040ef820b00b6))))) (q (q (q (q (w 0x161c0f881810066 0xbc00080930996 0x18c02487388023 0x7040f8820b00b6) (w 0x22408087c30436 0x8a427c82410eaa 0x1f3c00487d10b6a 0xea009c0010126)) (q (w 0x9042da802d8452 0x404987550202 0x1bc03081e68063 0x40f8808f0416) (w 0x243e880310382 0x4c04987d90f9e 0x18f416840318002 0x1ba019c5e51712))) (q (q (w 0x37408280f5007e 0x4016403b8002 0x2974203883e805b 0x26bc00580470692) (w 0x7d42bc84930916 0x157c2fd854506d2 0x243e882290aba 0x2e00081f10fb2)) (q (w 0x114c39c81a50181 0xfe00080930892 0x64c39c85d90181 0x24c01f8541031e) (w 0x13b201fc00102aa 0x106386806b0276 0x11242298739034a 0x409080930f9e)))) (q (q (q (w 0x1ce423480408087 0x10c2a0818f0326 0x24c3e7803f07e6 0x7b201fc0010242) (w 0x284386827700d6 0x171c224873900aa 0x14e4086832b031e 0xcc5b989490c86)) (q (w 0x42c8809303e2 0x104281803e8083 0xb407582470016 0x4842da81f10066) (w 0x1644009819d0076 0x24c3e887cf0fb2 0x14e2005c0010012 0xb5c0568641078a))) (q (q (w 0x19cc34e811913e2 0x82c0378061040e 0x6742c881f1011e 0x674018800b0382) (w 0x1f3c3ec85910026 0x4401780930fa2 0x14004802b0006 0x24c3e9400b8002)) (q (w 0x2e00d800b0002 0x6c00580930fb9 0x6f400a400b8002 0x242518003076e) (w 0x52a008c0010016 0x46008800b0012 0x2404980510fa1 0x64008800b0002))))))) (q (q (q (q (q (q (w 0x207c33080148017 0x2600080090016 0x412008c00101e9 0x412740138002) (w 0x6e00088be802b 0x3e2015c0011191 0x4130402d8002 0xce00082648063)) (q (w 0x40201dc00104dd 0x4049403f8002 0x10e00080688083 0x2102000c0010215) (w 0x642658661002e 0x2104010880e802f 0x6400b8661107a 0x2c0048051018a))) (q (q (w 0x1041668003005e 0x2c27a40098016 0x822004c009005e 0x2e01f813d00be) (w 0x209a00bc121005a 0x62c4204021838e 0x20d40ff8838808f 0x1362c680388097)) (q (w 0x7c00180091042 0x13c00f8826809f 0x20bc026802a809f 0xae02780090516) (w 0xac3e8801f0fa5 0x2400a80328057 0xb401f80ae8067 0xa01fc4cb0242)))) (q (q (q (w 0x161c00140398072 0x13dc2d640398072 0x784008809c809f 0x1fc0cd846d0186) (w 0x8ac13c8749034a 0x484265833306a2 0x1da202ac0031082 0x1540c78195007e)) (q (w 0x26a4024403f9082 0xbc01680750093 0x15e115874900ab 0x24640e2897b13bd) (w 0x143427c837101e2 0x15c3b484f90a7a 0x212c199800511b2 0x1da202bc0090006))) (q (q (w 0x1d2402b819500aa 0xa02ac0030456 0x2442580550b1e 0x2104015803f102e) (w 0x12401740398072 0x1ce4005803f8276 0xb43e789270d5a 0x16340cf8121006a)) (q (w 0x1f743ea87d70052 0x2e00480390056 0x4c249816b1301 0x66c03f80dd0022) (w 0x14e40c984490e72 0x4626584f90a7a 0x140c25a839f1375 0x4843eb84cb0022))))) (q (q (q (q (w 0x80c06b40118012 0x152c01e8a27079e 0x242c0ce823f0396 0x1f3c493812501e2) (w 0x13e4014858d0022 0x1f5c002800b0eaa 0xe43ee87d50fb2 0x20ba005c0090056)) (q (w 0x1f4c0018009009a 0x64020800b106a 0x460f882968017 0x142c25189c5030d) (w 0x16f40f140138016 0x2adc00e800d0053 0xc1c007400d8012 0x282456585cb0b92))) (q (q (w 0x65419985830022 0x2144269800d0ed2 0xa2006c0091096 0x182c01180430002) (w 0x2400a80330c06 0x182c0e080428003 0xda42d8803b0aa6 0x189c2f0823d0c6e)) (q (w 0x60cf8000801f 0x163c1998a17001d 0x43b488ab032a 0xc4285800d102e) (w 0xdc028801b1096 0xdc3ee80090016 0x2c0018005005e 0x128c00980e68003)))) (q (q (q (w 0x10400c800b0002 0x4029800a8003 0x70a000c02f0cc2 0x19440174005806a) (w 0x44ae80208017 0x400f84ae801b 0x2e0058001094e 0x19c107400d801a)) (q (w 0xec437686eb0d0e 0x26ec5268025008a 0x7c4013823910b6 0x400181bb032e) (w 0x1c002400f8012 0xc000884f0b1a 0x3a002c009001a 0x13c37b8457050e))) (q (q (w 0x1c27c819512ea 0xc00683bd0b1a 0x44278859000a 0x6ac00b40058012) (w 0x1ab401f874c801f 0x206c427858d100a 0x3400087e1000a 0x1d3400780090006)) (q (w 0x206c402858d0d5a 0x442787e1000a 0x3e001800d0012 0x2a240ca897b0409) (w 0x201c42c800f0386 0x1440289af1036 0x213c2c680070fc2 0x24001800d0002)))))) (q (q (w 0x1634003804b008e 0x2c006885f109e 0xe00480030002 0xc000866110c1) (w 0x40ff81728003 0x2080190016 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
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
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h51 h58 h59 h62 h64 h76 h79 h92 h110 h120 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753348 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4098,(R u1 Z3 1),(R u1 Z3 1)⟩,Z990,(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨Z186,Z1193,(R u121 Z2102 121),Z3328⟩,⟨(R u76 Z497 76),Z1506,(R Z2354 u62 62),Z3696⟩,⟨(R u79 Z765 79),Z1749,(R u51 Z2650 51),Z3998⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,(R u85 Z1060 85),(R Z1957 u110 110),(R u121 Z3028 121)⟩,⟨(R u79 Z334 79),Z1235,(R Z2169 u110 110),Z3427⟩,⟨(R u79 (R u76 Z545 76) 79),Z1544,(R u79 Z2421 79),Z3824⟩,⟨(R u79 Z805 79),Z1770,(R u37 (R u21 Z2710 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1084 21),(R u101 Z1997 101),Z3231⟩,⟨Z403,(R u92 Z1325 92),Z2251,Z3519⟩,⟨(R (R Z640 u5 5) u15 15),(R Z1601 u91 91),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3907⟩,⟨Z883,Z1821,Z2796,Z4044⟩⟩,⟨⟨⟨Z157,(R Z4167 u62 62),Z157,Z157⟩,(R u21 Z1143 21),Z2048,(R u128 (R u120 Z3304 120) 128)⟩,⟨Z466,(R u92 (R u76 Z1439 76) 92),(R u37 Z2281 37),Z3635⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),Z2591,Z3952⟩,⟨Z930,(R u37 Z1873 37),(R u57 Z2923 57),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨Z284,(R Z1205 u56 56),Z2135,Z3372⟩,⟨(R u76 Z501 76),Z1517,Z2387,Z3747⟩,⟨(R u79 Z773 79),Z1753,(R u51 Z2657 51),Z4008⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4122 u62 62),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1066 85),(R u37 Z1961 37),(R u57 Z3117 57)⟩,⟨(R u79 Z344 79),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3445⟩,⟨(R u76 Z593 76),Z1550,(R u79 Z2427 79),Z3868⟩,⟨(R u79 (R u76 Z810 76) 79),Z1774,(R u101 (R u85 Z2736 85) 101),Z4029⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4143,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1107 85),Z2011,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z408 1),Z1339,(R u76 Z2256 76),Z3525⟩,⟨(R u79 Z647 79),Z1620,Z2541,Z3915⟩,⟨Z898,(R (R Z1839 u44 44) u164 164),(R u51 Z2823 51),Z4049⟩⟩,⟨⟨(R Z165 u12 12),(R u85 Z1156 85),(R u120 Z2053 120),(R u128 (R u120 Z3308 120) 128)⟩,⟨Z478,(R u21 Z1452 21),(R Z2299 u173 173),Z3644⟩,⟨Z691,Z1712,(R u51 Z2601 51),Z3958⟩,⟨Z936,(R u37 Z1879 37),(R u57 Z2927 57),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4106,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 Z1020 92),(R u37 Z1912 37),(R u121 Z2974 121)⟩,⟨Z291,(R u120 Z1218 120),(R (R Z2142 u58 58) u170 170),Z3385⟩,⟨Z505,Z1529,Z2399,Z3757⟩,⟨Z791,Z1757,Z2667,Z4015⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u121 Z3137 121)⟩,⟨(R Z375 u136 136),(R u121 Z1280 121),Z2201,Z3471⟩,⟨(R u92 (R u76 Z603 76) 92),(R u27 Z1558 27),Z2437,Z3896⟩,⟨(R u76 Z822 76),Z1787,Z2753,Z4035⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1128,Z2026,(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u1 Z421 1),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u76 Z2262 76),Z3598⟩,⟨(R u79 Z657 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2562 u58 58) u178 178),Z3943⟩,⟨Z904,Z1847,(R Z2858 u115 115),Z4068⟩⟩,⟨⟨(R u76 Z175 76),(R u85 Z1169 85),(R u57 Z2067 57),Z3318⟩,⟨(R Z483 u12 12),(R Z1470 u157 157),Z2330,Z3663⟩,⟨Z700,Z1726,(R u51 Z2610 51),Z3984⟩,⟨(R u51 (R u27 Z945 27) 51),(R u37 (R Z1888 u5 5) 37),(R u121 Z2931 121),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4112 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1046 21),(R u101 Z1934 101),(R u121 Z2979 121)⟩,⟨(R Z298 u69 69),(R u120 Z1226 120),(R Z2165 u110 110),Z3418⟩,⟨(R (R Z534 u12 12) u15 15),Z1539,Z2413,Z3816⟩,⟨(R (R Z798 u12 12) u15 15),Z1761,(R u120 Z2686 120),Z4020⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4132,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1080 21),(R u101 Z1986 101),Z3211⟩,⟨Z380,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2220,Z3493⟩,⟨(R u92 (R u76 Z610 76) 92),(R u27 Z1571 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3903⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1814 u115 115),(R u120 Z2792 120),Z4039⟩⟩,⟨⟨⟨Z139,Z4160,Z139,Z139⟩,(R u21 Z1133 21),(R Z2035 u56 56),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R u65 Z450 65),(R u92 (R u76 Z1432 76) 92),(R u76 Z2269 76),Z3604⟩,⟨Z674,(R u37 (R u1 Z1666 1) 37),Z2586,Z3948⟩,⟨Z922,Z1867,(R u128 (R u120 Z2902 120) 128),Z4073⟩⟩,⟨⟨(R u76 Z181 76),Z1182,(R u57 Z2080 57),Z3323⟩,⟨Z491,Z1496,Z2342,Z3670⟩,⟨(R Z720 u110 110),Z1732,(R (R (R u51 Z2618 51) u59 59) u179 179),Z3991⟩,⟨(R (R Z984 u91 91) u115 115),(R u101 Z1892 101),(R u121 Z2935 121),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4099 u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,Z992,(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨(R u76 Z187 76),Z1194,(R u121 Z2106 121),Z3351⟩,⟨(R u76 Z498 76),Z1511,Z2382,Z3742⟩,⟨(R u79 Z766 79),Z1750,(R u51 Z2651 51),Z4000⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1061 85),Z1958,(R u121 Z3037 121)⟩,⟨(R u79 Z335 79),(R u57 (R u27 Z1239 27) 57),Z2170,Z3428⟩,⟨(R u76 Z547 76),Z1545,(R u79 Z2424 79),Z3825⟩,⟨(R u79 Z806 79),(R u51 Z1771 51),(R u37 (R u21 Z2716 21) 37),Z4025⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4139 u62 62),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R u101 Z1998 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u92 Z1327 92),Z2252,Z3521⟩,⟨(R (R Z642 u5 5) u15 15),Z1606,(R Z2483 u110 110),Z3908⟩,⟨Z894,Z1822,Z2797,Z4045⟩⟩,⟨⟨Z160,(R u21 Z1144 21),(R u120 Z2049 120),(R u128 (R u120 Z3305 120) 128)⟩,⟨Z469,(R u92 (R u76 Z1440 76) 92),(R u37 Z2284 37),Z3637⟩,⟨Z684,(R u101 (R u65 Z1698 65) 101),Z2592,Z3953⟩,⟨Z932,(R u37 Z1874 37),(R u57 Z2924 57),Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4103,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨Z287,(R Z1206 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3375⟩,⟨Z502,(R Z1522 u62 62),Z2388,Z3749⟩,⟨(R u79 Z775 79),Z1754,Z2661,Z4012⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4123,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1068 85),(R u37 Z1969 37),(R u57 Z3118 57)⟩,⟨(R u79 Z346 79),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3446⟩,⟨(R u92 (R u76 Z594 76) 92),Z1553,(R u79 Z2428 79),Z3870⟩,⟨(R u76 Z814 76),(R u51 Z1775 51),(R u101 (R u85 Z2742 85) 101),Z4031⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4145,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1108 85),Z2016,(R (R Z3237 u59 59) u191 191)⟩,⟨(R u1 Z414 1),(R u27 Z1353 27),(R u76 Z2258 76),Z3545⟩,⟨(R u79 Z648 79),(R (R Z1627 u28 28) u160 160),Z2548,(R Z3916 u62 62)⟩,⟨Z899,(R (R Z1842 u44 44) u164 164),(R u51 Z2824 51),Z4065⟩⟩,⟨⟨(R u76 Z172 76),(R u85 Z1157 85),(R u120 Z2054 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨Z479,(R u21 Z1456 21),(R u101 Z2317 101),Z3649⟩,⟨(R Z692 u142 142),Z1723,(R u51 Z2604 51),(R Z3959 u62 62)⟩,⟨(R u27 Z941 27),(R u37 Z1880 37),(R u57 Z2928 57),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4108,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 Z1026 92),(R u37 Z1913 37),(R u121 Z2975 121)⟩,⟨Z293,Z1220,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3412⟩,⟨Z512,Z1532,(R Z2406 u15 15),Z3800⟩,⟨Z792,Z1758,(R Z2673 u56 56),Z4016⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1076,(R u37 Z1973 37),(R u121 Z3138 121)⟩,⟨(R Z376 u136 136),Z1288,Z2217,Z3488⟩,⟨(R u92 (R u76 Z605 76) 92),(R u27 Z1560 27),Z2439,Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),Z1796,(R (R Z2777 u56 56) u62 62),Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1129,Z2029,(R u128 Z3293 128)⟩,⟨(R Z429 u137 137),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u76 Z2264 76),Z3601⟩,⟨(R Z669 u69 69),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3944⟩,⟨Z906,Z1848,(R u128 (R u120 Z2890 120) 128),Z4069⟩⟩,⟨⟨(R u76 Z176 76),(R u85 Z1170 85),(R u57 Z2070 57),Z3319⟩,⟨(R u76 Z486 76),(R u85 Z1475 85),Z2333,Z3665⟩,⟨Z705,Z1727,(R u51 Z2613 51),Z3987⟩,⟨(R u51 Z946 51),(R u101 Z1889 101),(R u121 Z2932 121),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4113,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1048 21),(R u101 Z1935 101),(R u121 Z2980 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u120 Z1227 120),(R Z2166 u110 110),Z3420⟩,⟨(R u79 (R u76 Z539 76) 79),Z1540,(R u79 Z2415 79),Z3817⟩,⟨(R (R Z799 u12 12) u15 15),Z1762,Z2689,Z4021⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4133,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1081 21),(R u101 Z1988 101),Z3225⟩,⟨Z400,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2221,Z3495⟩,⟨(R u92 (R u76 Z611 76) 92),(R Z1577 u15 15),(R (R Z2457 u44 44) u176 176),Z3904⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1817 u115 115),(R u120 Z2793 120),Z4040⟩⟩,⟨⟨⟨Z141,Z4161,Z141,Z141⟩,(R u21 Z1140 21),(R u120 Z2043 120),(R u128 (R u120 Z3299 120) 128)⟩,⟨Z455,(R u92 (R u76 Z1434 76) 92),Z2270,Z3609⟩,⟨Z676,(R u37 (R u1 Z1672 1) 37),Z2588,Z3949⟩,⟨Z925,Z1868,(R u128 (R u120 Z2903 120) 128),Z4074⟩⟩,⟨⟨(R u76 Z182 76),Z1187,(R u121 Z2093 121),Z3325⟩,⟨Z492,Z1500,Z2344,Z3689⟩,⟨(R Z721 u110 110),Z1734,(R (R (R u51 Z2619 51) u59 59) u179 179),Z3992⟩,⟨(R (R Z986 u91 91) u115 115),(R u101 Z1894 101),(R u121 Z2936 121),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,Z995,(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨(R Z270 u5 5),Z1196,(R u121 Z2109 121),Z3352⟩,⟨(R u76 Z499 76),Z1512,Z2383,Z3745⟩,⟨(R u79 Z771 79),Z1751,(R u51 Z2655 51),Z4002⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1064 85),(R u37 Z1959 37),Z3052⟩,⟨Z336,(R u57 Z1242 57),Z2183,Z3430⟩,⟨(R u79 Z551 79),Z1546,Z2425,Z3854⟩,⟨(R u79 (R u76 Z808 76) 79),Z1772,(R u37 (R u21 Z2719 21) 37),Z4026⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4140,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R u101 Z1999 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z405,(R u92 Z1328 92),(R u76 Z2253 76),Z3522⟩,⟨(R (R Z644 u5 5) u15 15),Z1609,Z2488,Z3910⟩,⟨Z896,Z1825,Z2798,Z4047⟩⟩,⟨⟨(R Z162 u12 12),(R u21 Z1145 21),Z2050,(R u128 Z3306 128)⟩,⟨Z476,(R u92 (R Z1442 u91 91) 92),(R u37 Z2287 37),Z3639⟩,⟨Z687,(R u101 (R u65 Z1703 65) 101),Z2593,Z3955⟩,⟨Z933,(R u37 Z1875 37),(R u57 Z2925 57),Z4080⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4104,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1908 37),(R u121 Z2945 121)⟩,⟨Z288,Z1214,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3378⟩,⟨Z503,(R Z1524 u62 62),Z2390,Z3752⟩,⟨(R u79 Z776 79),Z1755,Z2662,(R Z4013 u62 62)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4124,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1069 85),(R u37 Z1970 37),(R Z3129 u62 62)⟩,⟨(R Z349 u69 69),(R u121 Z1268 121),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3449⟩,⟨(R u92 (R u76 Z599 76) 92),(R u27 Z1554 27),Z2429,Z3871⟩,⟨(R u76 Z815 76),(R u51 Z1782 51),(R u101 (R u85 Z2745 85) 101),(R Z4032 u62 62)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4146 u62 62),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1109 85),Z2020,Z3263⟩,⟨(R u1 Z417 1),(R u27 Z1355 27),(R u76 Z2259 76),Z3546⟩,⟨Z654,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2551,Z3917⟩,⟨Z901,(R (R Z1843 u44 44) u164 164),Z2826,Z4066⟩⟩,⟨⟨Z173,(R u85 Z1166 85),(R u120 Z2056 120),(R u128 Z3313 128)⟩,⟨(R Z480 u12 12),(R u21 Z1461 21),(R u101 Z2320 101),Z3651⟩,⟨(R Z693 u142 142),Z1724,(R u51 Z2606 51),Z3960⟩,⟨(R u51 Z943 51),(R u37 Z1882 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4109,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1038,(R u37 Z1914 37),(R u121 Z2977 121)⟩,⟨(R Z294 u69 69),(R u120 Z1221 120),Z2152,Z3415⟩,⟨(R u27 Z528 27),Z1533,(R Z2408 u15 15),Z3810⟩,⟨Z793,Z1759,(R u120 Z2684 120),Z4017⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1077 21),(R u37 Z1974 37),(R u121 Z3144 121)⟩,⟨(R Z377 u136 136),Z1296,Z2218,Z3489⟩,⟨(R u76 Z606 76),Z1562,Z2444,Z3900⟩,⟨(R u21 (R u1 Z842 1) 21),Z1800,(R u120 Z2790 120),Z4037⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u62 62),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1130 21),(R Z2032 u56 56),(R u128 Z3294 128)⟩,⟨(R u65 Z437 65),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u76 Z2265 76),Z3602⟩,⟨Z671,(R u128 (R u92 Z1650 92) 128),(R (R Z2565 u58 58) u178 178),Z3946⟩,⟨Z908,Z1865,(R u128 (R u120 Z2893 120) 128),Z4070⟩⟩,⟨⟨(R u76 Z178 76),(R u85 Z1171 85),(R u57 Z2074 57),Z3321⟩,⟨(R u76 Z488 76),(R u85 Z1481 85),Z2336,Z3666⟩,⟨Z718,Z1728,(R (R (R u51 Z2615 51) u59 59) u179 179),Z3988⟩,⟨(R u51 (R u27 Z954 27) 51),(R u101 Z1890 101),(R u121 Z2933 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4114,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1052 21),(R u101 Z1937 101),(R u121 Z2981 121)⟩,⟨(R u79 Z331 79),(R u120 Z1228 120),Z2167,Z3424⟩,⟨(R u76 Z542 76),Z1542,(R u79 Z2417 79),Z3820⟩,⟨(R (R Z800 u12 12) u15 15),Z1763,(R u120 Z2692 120),Z4022⟩⟩,⟨⟨⟨Z87,Z4135,Z87,Z87⟩,(R u21 Z1082 21),(R u101 Z1995 101),Z3226⟩,⟨Z401,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2222,Z3496⟩,⟨(R u76 Z613 76),(R u79 Z1595 79),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3905⟩,⟨(R u85 (R u65 Z873 65) 85),Z1818,(R u120 Z2794 120),Z4041⟩⟩,⟨⟨⟨Z151,(R Z4165 u62 62),Z151,Z151⟩,(R u21 Z1141 21),Z2046,(R u128 Z3300 128)⟩,⟨Z459,(R u92 (R u76 Z1436 76) 92),Z2276,Z3613⟩,⟨Z677,(R u37 (R u1 Z1677 1) 37),Z2589,Z3950⟩,⟨Z927,Z1869,(R u128 (R u120 Z2905 120) 128),Z4076⟩⟩,⟨⟨(R u76 Z184 76),Z1188,(R u121 Z2096 121),Z3326⟩,⟨Z495,Z1501,Z2347,Z3690⟩,⟨(R Z723 u110 110),Z1735,Z2647,Z3994⟩,⟨(R (R Z988 u91 91) u115 115),(R u101 Z1895 101),(R u121 Z2937 121),Z4094⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1001,Z1905,(R u121 Z2942 121)⟩,⟨(R Z272 u5 5),Z1199,Z2117,Z3359⟩,⟨(R u76 Z500 76),Z1514,Z2385,Z3746⟩,⟨(R u79 Z772 79),Z1752,(R u51 Z2656 51),Z4007⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1065 85),(R u37 Z1960 37),Z3105⟩,⟨(R u79 Z343 79),(R u57 Z1245 57),Z2188,Z3441⟩,⟨(R u79 Z556 79),Z1548,(R u79 Z2426 79),Z3866⟩,⟨(R u79 (R u76 Z809 76) 79),(R u51 Z1773 51),(R u37 (R u21 Z2720 21) 37),Z4028⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4142,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R u101 Z2000 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z406,(R u92 Z1330 92),Z2254,Z3524⟩,⟨(R u79 Z645 79),Z1614,(R u57 (R u51 Z2490 51) 57),Z3913⟩,⟨Z897,Z1831,Z2806,(R Z4048 u62 62)⟩⟩,⟨⟨(R Z163 u12 12),(R Z1154 u151 151),Z2052,(R u128 (R u120 Z3307 120) 128)⟩,⟨Z477,(R u21 Z1449 21),(R u37 Z2290 37),Z3641⟩,⟨Z690,(R u101 (R u65 Z1704 65) 101),(R u51 Z2600 51),Z3956⟩,⟨Z934,(R u37 Z1876 37),(R u57 Z2926 57),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1910 37),(R u121 Z2973 121)⟩,⟨Z290,(R u120 Z1215 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3384⟩,⟨Z504,(R Z1525 u62 62),Z2394,Z3756⟩,⟨Z777,Z1756,Z2663,(R Z4014 u62 62)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4125,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1073 85),(R u37 Z1971 37),(R u121 Z3132 121)⟩,⟨Z370,(R u121 Z1271 121),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3469⟩,⟨(R u92 (R u76 Z601 76) 92),Z1557,Z2435,Z3872⟩,⟨(R u76 Z816 76),(R u51 Z1785 51),(R u101 (R u85 Z2746 85) 101),Z4033⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4147,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1110 85),Z2022,(R u128 Z3291 128)⟩,⟨(R u1 Z420 1),(R u27 Z1358 27),Z2260,Z3547⟩,⟨(R u79 Z656 79),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2557,Z3942⟩,⟨Z903,(R (R Z1844 u44 44) u164 164),(R Z2830 u56 56),Z4067⟩⟩,⟨⟨Z174,(R u85 Z1168 85),Z2064,Z3317⟩,⟨(R Z481 u12 12),(R u21 Z1462 21),(R Z2325 u110 110),Z3661⟩,⟨(R Z695 u142 142),Z1725,(R u51 Z2607 51),Z3982⟩,⟨(R u27 Z944 27),(R u37 Z1885 37),(R u121 Z2930 121),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1044 21),(R u101 Z1932 101),(R u121 Z2978 121)⟩,⟨(R Z296 u69 69),(R u120 Z1224 120),(R Z2164 u110 110),Z3417⟩,⟨(R u27 Z532 27),Z1536,Z2409,Z3813⟩,⟨Z797,Z1760,(R u120 Z2685 120),Z4019⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4131 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1078 21),(R u101 Z1985 101),(R Z3209 u110 110)⟩,⟨(R Z379 u136 136),Z1305,Z2219,Z3491⟩,⟨(R u92 (R u76 Z607 76) 92),(R u27 Z1566 27),Z2450,Z3901⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R u120 Z2791 120),Z4038⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4159 u62 62),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1131 21),(R Z2034 u56 56),(R u128 (R u120 Z3295 120) 128)⟩,⟨(R u65 Z443 65),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u76 Z2267 76),Z3603⟩,⟨Z672,Z1659,(R (R Z2567 u58 58) u178 178),Z3947⟩,⟨Z921,Z1866,(R u128 (R u120 Z2896 120) 128),Z4071⟩⟩,⟨⟨Z180,Z1180,(R u57 Z2076 57),Z3322⟩,⟨(R u76 Z489 76),(R u85 Z1487 85),Z2340,Z3668⟩,⟨(R Z719 u110 110),Z1729,(R (R (R u51 Z2616 51) u59 59) u179 179),Z3989⟩,⟨(R u51 (R u27 Z956 27) 51),(R u101 Z1891 101),(R u121 Z2934 121),Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4115,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1938 101),(R u121 Z2982 121)⟩,⟨Z332,Z1229,(R Z2168 u110 110),Z3425⟩,⟨(R u79 (R u76 Z543 76) 79),Z1543,Z2420,Z3823⟩,⟨(R u79 (R u76 Z804 76) 79),Z1765,Z2700,Z4023⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,(R u21 Z1083 21),(R u101 Z1996 101),Z3227⟩,⟨Z402,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2250,Z3517⟩,⟨Z618,(R u79 Z1599 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3906⟩,⟨(R u85 (R u65 Z875 65) 85),Z1819,(R u120 Z2795 120),Z4042⟩⟩,⟨⟨⟨Z153,Z4166,Z153,Z153⟩,(R u21 Z1142 21),(R u120 Z2047 120),(R u128 (R u120 Z3301 120) 128)⟩,⟨Z465,(R u92 (R u76 Z1437 76) 92),(R u37 Z2278 37),Z3632⟩,⟨Z681,(R u37 (R u1 Z1678 1) 37),Z2590,Z3951⟩,⟨Z929,Z1870,(R u120 Z2908 120),(R Z4077 u62 62)⟩⟩,⟨⟨(R u76 Z185 76),Z1190,(R u121 Z2100 121),Z3327⟩,⟨(R u76 Z496 76),Z1503,(R Z2353 u62 62),Z3694⟩,⟨(R u79 Z764 79),Z1737,(R u51 Z2649 51),Z3996⟩,⟨Z989,(R u101 Z1896 101),(R u121 Z2938 121),Z4097⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
