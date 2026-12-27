import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2695507 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457383) (lf 57349) (lf 57349)) (lf 15503532199) (lf 15503909063) (lf 139104127590573)) (node (lf 1207006484530044932) (lf 12819243183) (lf 53331750395921) (lf 16577781975)) (node (lf 1237015) (lf 1387141674136010772) (lf 104576584825608357357961242) (lf 3211529)) (node (lf 999903581619568790) (lf 12953559213) (lf 1153045214564942032) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3359091) (lf 10000375941) (lf 10000375941)) (lf 97318121824421) (lf 745549) (lf 13503521126143398363182)) (node (lf 13892706439) (lf 35737416605737) (lf 132505178579089) (lf 1711436586065690716)) (node (lf 14429642899) (lf 855785096216887446) (lf 12839492374438441861204) (lf 3408153)) (node (lf 15100813465) (lf 12953575599) (lf 1603336999258325028) (lf 3342663))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 1433773) (lf 15906513101) (lf 1657386792661942320)) (node (lf 5570224147) (lf 132503030849681) (lf 14698569875) (lf 1139548160517701820)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 139103053717709) (lf 3326247)) (node (lf 55528894308389) (lf 106115288670369) (lf 9076843046387410583718) (lf 3539285))) (node (node (node (lf 92918464454791) (lf 1884262) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 7449862223) (lf 1007667)) (node (lf 10268876947) (lf 3959857203) (lf 52232641372183) (lf 3162371)) (node (lf 14832328845) (lf 35738221977645) (lf 15101321423) (lf 3211569)) (node (lf 125905692565637) (lf 13758931077) (lf 62129722662989) (lf 3408225)))) (node (node (node (node (lf 1204359) (lf 3309933) (lf 1204359) (lf 1204359)) (lf 15503515783) (lf 1035945575865442438) (lf 1135039063399170220)) (node (lf 11610988677) (lf 16040452263) (lf 12396716465226540220432) (lf 1024123)) (node (lf 1252047976952643590) (lf 846777897163571364) (lf 14698569883) (lf 3211535)) (node (lf 1318945) (lf 139100905971885) (lf 1153045214564843680) (lf 3473729))) (node (node (node (lf 13221666949) (lf 3252619) (lf 13221666949) (lf 13221666949)) (lf 101716705222821) (lf 1794253) (lf 131407143362735)) (node (lf 44533509398537) (lf 62126769446957) (lf 132506252353681) (lf 14020088513050138345532)) (node (lf 14429642887) (lf 1107989974287171734) (lf 123709890978005) (lf 3522841)) (node (lf 10805780625) (lf 35738356260913) (lf 1062977070778040484) (lf 3260747))) (node (node (node (lf 13355901063) (lf 3506559) (lf 13355901063) (lf 13355901063)) (lf 1417261) (lf 13758931085) (lf 141303419363537)) (node (lf 14161191059) (lf 106114751766673) (lf 1531274456545771588) (lf 210014909087806)) (node (lf 828750302635278472) (lf 4228341787) (lf 1826911) (lf 3457321)) (node (lf 55528357404677) (lf 9445602264933595545776) (lf 15638257893) (lf 3473751))) (node (node (lf 11342520455) (lf 15906349229) (lf 14027448463) (lf 1666398938913718322)) (node (lf 117110136283283) (lf 12550840499) (lf 1540282755446259734) (lf 3252619)) (node (lf 990895282853200020) (lf 11658630518499585720364) (lf 1843297) (lf 3424565)) (node (lf 1026919682362613892) (lf 125907840311429) (lf 68726792429645) (lf 3514795)))) (node (node (node (node (lf 2483101701) (lf 3342703) (lf 2483101701) (lf 2483101701)) (lf 22542605918217) (lf 15638077577) (lf 62129856897103)) (node (lf 1216014781417381894) (lf 8781505959783715618958) (lf 132506252353743) (lf 1007675)) (node (lf 10268893319) (lf 846777897163456660) (lf 68725987057755) (lf 3522833)) (node (lf 53330676293649) (lf 1564735) (lf 194620404039779) (lf 3178821))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (lf 8560118009301034123428) (lf 5436448837) (lf 131407076245678)) (node (lf 97316511015053) (lf 62126769446929) (lf 5704933395) (lf 139105067180253)) (node (lf 18143619768329) (lf 12416622745) (lf 14832853205) (lf 3293467)) (node (lf 15100813457) (lf 1441187619047702560) (lf 1892455) (lf 3211601))) (node (node (node (lf 13745036271623) (lf 1245208) (lf 13745036271623) (lf 13745036271623)) (lf 4094009381) (lf 8707854109071898083468) (lf 9445818464107210014928)) (node (lf 1220629) (lf 132504104607913) (lf 12544200348022960848916) (lf 141304224686305)) (node (lf 1269907) (lf 16845889723) (lf 6510338135) (lf 3195179)) (node (lf 99517413531813) (lf 9445602263833815416992) (lf 15638257833) (lf 3391835))) (node (node (lf 10268778629) (lf 3288719399) (lf 16040845519) (lf 2023603)) (node (lf 99516071190661) (lf 12550824083) (lf 1108003719927611542) (lf 3326211)) (node (lf 10403111055) (lf 12953559227) (lf 1585320401457348688) (lf 3178813)) (node (lf 56628003282983) (lf 56630687948871) (lf 13429788191944442740780) (lf 3391845)))) (node (node (node (node (lf 9463472261) (lf 3457393) (lf 9463472261) (lf 9463472261)) (lf 1333091880732508196) (lf 127556637982856) (lf 62129856700463)) (node (lf 11745239183) (lf 62125695688745) (lf 16174948557) (lf 138555311210682)) (node (lf 118207768879239) (lf 16577454265) (lf 68725987057741) (lf 3277079)) (node (lf 1581217) (lf 12953575611) (lf 55531981545509) (lf 3342661))) (node (node (node (lf 2617434119) (lf 3473789) (lf 2617434119) (lf 2617434119)) (lf 8560118009301034107016) (lf 7315497029) (lf 62129722499121)) (node (lf 7674638256168252850312) (lf 97318524493969) (lf 14698586323) (lf 139104127525053)) (node (lf 1261021641035644936) (lf 106115288703145) (lf 15101305045) (lf 3309861)) (node (lf 1351717) (lf 141300197744825) (lf 1612345298024710182) (lf 3391829))) (node (node (node (lf 22541666230281) (lf 1736788) (lf 22541666230281) (lf 22541666230281)) (lf 90673421238059478307602444) (lf 7449747535) (lf 9445818464106941382832)) (node (lf 29138736029701) (lf 8855234388183685070992) (lf 117112082825364) (lf 141304157569248)) (node (lf 10805797013) (lf 1548349) (lf 123710025195735) (lf 3522861)) (node (lf 125906229469349) (lf 1459212463857246212) (lf 16175145129) (lf 3293533))) (node (node (lf 11342585993) (lf 7449468967) (lf 1712209) (lf 1859795)) (node (lf 14295408773) (lf 33538661720085) (lf 6376104027) (lf 3514795)) (node (lf 14966841499) (lf 16980091067) (lf 1585320401323032608) (lf 3244351)) (node (lf 1324114368627269638) (lf 1468229558850871302) (lf 139104396091597) (lf 3539301))))) (node (node (node (node (node (lf 155653) (lf 3506535) (lf 155653) (lf 155653)) (lf 127004935774343) (lf 14430036103) (lf 130307497500845)) (node (lf 9731940485) (lf 16040468655) (lf 62127843418129) (lf 2023655)) (node (lf 47830433718291) (lf 101716973740197) (lf 16846135515) (lf 3293449)) (node (lf 999903581619568782) (lf 139101174472877) (lf 1013431976714698912) (lf 3375425))) (node (node (node (lf 11074117765) (lf 3391859) (lf 11074117765) (lf 11074117765)) (lf 101716168335525) (lf 745551) (lf 132507192058063)) (node (lf 13892968591) (lf 26941055115281) (lf 16175079633) (lf 1711436586065690684)) (node (lf 1237127) (lf 1107989974287270054) (lf 12839492374438441861196) (lf 3424537)) (node (lf 12953329809) (lf 1564859) (lf 13134568224772871192612) (lf 3162443))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (lf 1532077) (lf 14027432077) (lf 1657386792527724592)) (node (lf 82814444134824463330082835) (lf 106114751766697) (lf 981902380739747986) (lf 1153060608667254972)) (node (lf 720660063086346376) (lf 4094124059) (lf 14832804045) (lf 3375401)) (node (lf 55528088969221) (lf 141300197695665) (lf 9076870068535266164902) (lf 3359063))) (node (node (node (lf 9731907719) (lf 1966192) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 14027448519) (lf 811091)) (node (lf 117108257235091) (lf 3557187603) (lf 1540282755446358086) (lf 3187075)) (node (lf 12684894357) (lf 68723839311925) (lf 14967070935) (lf 3227955)) (node (lf 125906229436549) (lf 15369674949) (lf 62129722662957) (lf 3440993)))) (node (node (node (node (lf 9798992004) (lf 3342701) (lf 9798992004) (lf 9798992004)) (lf 1035923583082487942) (lf 14027382981) (lf 1135037413527748780)) (node (lf 13758472325) (lf 12819226767) (lf 15101206735) (lf 8389615707)) (node (lf 10268893331) (lf 846777897163571348) (lf 9224371956933029675162) (lf 3326223)) (node (lf 35736342700049) (lf 16980091061) (lf 1153045214430625952) (lf 3506497))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (lf 101716168319113) (lf 1794255) (lf 131957436235982)) (node (lf 82208726765350394861289480) (lf 35737416572945) (lf 1728595) (lf 1711436585126035516)) (node (lf 1253401) (lf 1107989973884518550) (lf 139103322218715) (lf 3162395)) (node (lf 12953329817) (lf 35738356260897) (lf 1044961022799544484) (lf 3293515))) (node (node (node (lf 13356032135) (lf 3539327) (lf 13356032135) (lf 13356032135)) (lf 3288703013) (lf 15906611405) (lf 141303419363505)) (node (lf 14161207443) (lf 132504104607917) (lf 12544200348022960848916) (lf 210014908956734)) (node (lf 828750302635262088) (lf 12819341499) (lf 53332690034775) (lf 3506473)) (node (lf 55528894275589) (lf 9445602264933595545760) (lf 128108608659625) (lf 3490135))) (node (node (lf 92918464454789) (lf 15906218125) (lf 14966972615) (lf 2056439)) (node (lf 10268876933) (lf 12148170899) (lf 1108007568553951430) (lf 3260675)) (node (lf 990895282853200012) (lf 11658900736126696767532) (lf 53332690051153) (lf 3473717)) (node (lf 1026919682631049348) (lf 125908377182341) (lf 68726792429613) (lf 3539297)))) (node (node (node (node (lf 4630585349) (lf 3375473) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 127557309087940) (lf 62129856897071)) (node (lf 1216014783430647814) (lf 1450033) (lf 123709085573265) (lf 16980599003)) (node (lf 1253527) (lf 12416606375) (lf 68725718605909) (lf 3522835)) (node (lf 1297089473536073744) (lf 4362592315) (lf 15504023779) (lf 3227973))) (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 8560081976655523119240) (lf 6241787981) (lf 1974385)) (node (lf 6493974569610265067656) (lf 91882494582086001678942224) (lf 6107619411) (lf 141304224653533)) (node (lf 18143619751945) (lf 12953526441) (lf 16980353243) (lf 3277089)) (node (lf 15101075617) (lf 1441187619047604256) (lf 61029808365639) (lf 3293521))) (node (node (node (lf 22541666164743) (lf 1376296) (lf 22541666164743) (lf 22541666164743)) (lf 7315234853) (lf 1695823) (lf 9445818464107210014896)) (node (lf 29138736029715) (lf 132503030800529) (lf 1531274456545656852) (lf 141304224686273)) (node (lf 1532059) (lf 12550824091) (lf 6510338127) (lf 3244331)) (node (lf 95119098552453) (lf 1613893) (lf 16175145189) (lf 3178845))) (node (node (lf 11342520453) (lf 4228259887) (lf 14966972559) (lf 2056419)) (node (lf 117108257235077) (lf 1482805) (lf 1108007568553853078) (lf 3350935)) (node (lf 12819062935) (lf 139101174472891) (lf 1585320401457348640) (lf 3244349)) (node (lf 56627600613383) (lf 47834057990151) (lf 139104396091621) (lf 3424613)))) (node (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (lf 1333088032240467976) (lf 127557309087880) (lf 7449927759)) (node (lf 13892722831) (lf 35737416622097) (lf 14027432081) (lf 2072701)) (node (lf 14429659287) (lf 12416508055) (lf 68725718556749) (lf 3293463)) (node (lf 1843361) (lf 12953575611) (lf 59930162274341) (lf 3211591))) (node (node (node (lf 4764917767) (lf 3506557) (lf 4764917767) (lf 4764917767)) (lf 385069) (lf 7315628109) (lf 1657386792662171728)) (node (lf 7674638256168252833928) (lf 132503030849705) (lf 14295916691) (lf 1153060609606910172)) (node (lf 1261025489527685128) (lf 106115288703129) (lf 139103322218701) (lf 3211559)) (node (lf 29140078370853) (lf 106115557171377) (lf 1612349146650951718) (lf 3424597))) (node (node (node (lf 9739988966106397196292) (lf 1753174) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686309) (lf 6375989319) (lf 9445818463007429755056)) (node (lf 46730922074117) (lf 8855301943827497287824) (lf 990909030104334484) (lf 141304157569216)) (node (lf 10403094669) (lf 35738222026805) (lf 15101321435) (lf 3359023)) (node (lf 125905424130181) (lf 1459221259950268420) (lf 1080992019110461608) (lf 3342685))) (node (node (lf 11342651529) (lf 7449600047) (lf 62128917192783) (lf 1859763)) (node (lf 14295670933) (lf 1387141674136125476) (lf 6241869907) (lf 3547567)) (node (lf 14966513807) (lf 106115557138605) (lf 141302345490653) (lf 3277119)) (node (lf 11745435815) (lf 14430101703) (lf 139104396091565) (lf 3359079))))) (node (node (node (node (node (lf 141838207991812) (lf 3539303) (lf 141838207991812) (lf 141838207991812)) (lf 11745419399) (lf 15503777927) (lf 139104127393965)) (node (lf 11611021453) (lf 12819226791) (lf 62128917192721) (lf 2023639)) (node (lf 47830433718279) (lf 103916265447589) (lf 16846151899) (lf 3326217)) (node (lf 999903581619536014) (lf 16980123837) (lf 1153045214564941984) (lf 3408193))) (node (node (node (lf 13221601413) (lf 3424627) (lf 13221601413) (lf 13221601413)) (lf 97318121824393) (lf 181425459019852) (lf 132507192058031)) (node (lf 927837190414786694) (lf 62125695672361) (lf 15101206673) (lf 1711436586065559612)) (node (lf 14429642887) (lf 1107989974287270038) (lf 12839492372788973043788) (lf 3473689)) (node (lf 15100813457) (lf 1564847) (lf 1603340847750348836) (lf 3195211))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (lf 1532079) (lf 14832738501) (lf 141303419363565)) (node (lf 10134659219) (lf 97318390276241) (lf 1744981) (lf 7449862207)) (node (lf 828750302635278484) (lf 8254890043) (lf 16980353237) (lf 3408169)) (node (lf 29140078338053) (lf 141300197695649) (lf 9076870067985174806694) (lf 3408215))) (node (node (node (lf 92919001325703) (lf 2064508) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 14966989007) (lf 811059)) (node (lf 12147925139) (lf 1378133375302656018) (lf 1540282755446358038) (lf 3195139)) (node (lf 846764701211852940) (lf 68723839311917) (lf 14967038159) (lf 3375413)) (node (lf 810742502202318980) (lf 14295801989) (lf 68727060930637) (lf 3473761)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 1384489) (lf 13356277897) (lf 1957999)) (node (lf 13758734477) (lf 16040583343) (lf 16174948559) (lf 8389615675)) (node (lf 10268893331) (lf 828761849185206420) (lf 1810525) (lf 3440913)) (node (lf 53328528744465) (lf 16980091053) (lf 1859683) (lf 3522881))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 101716705222793) (lf 14631420108) (lf 131957436235950)) (node (lf 82209907429036952849072136) (lf 62126769446953) (lf 5839167571) (lf 141304224768237)) (node (lf 18143619768341) (lf 12953526453) (lf 15101305051) (lf 3195163)) (node (lf 15100813465) (lf 35738356162593) (lf 1062975421309026468) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094042157) (lf 14832738445) (lf 141303419347153)) (node (lf 14161240211) (lf 132503030833297) (lf 1531274456545771540) (lf 210014103650366)) (node (lf 155035032051730) (lf 16845873339) (lf 6510338139) (lf 3522857)) (node (lf 10773348923201055662084) (lf 9445602264933595480224) (lf 16175145191) (lf 3539287))) (node (node (lf 9731907717) (lf 8707709976289488437388) (lf 16040714439) (lf 2023651)) (node (lf 12147957909) (lf 1532083) (lf 999917328870719638) (lf 3293443)) (node (lf 990895282853150860) (lf 11658900734477227950124) (lf 53332690051105) (lf 3506485)) (node (lf 1368103) (lf 1026937276964839556) (lf 13429734148748914294828) (lf 3228003)))) (node (node (node (node (lf 4630683653) (lf 3408241) (lf 4630683653) (lf 4630683653)) (lf 26940786647049) (lf 114362498449544) (lf 7584211023)) (node (lf 9731956871) (lf 35737416622121) (lf 132505178595473) (lf 16980598971)) (node (lf 14429659287) (lf 12819308711) (lf 53332555767885) (lf 3211543)) (node (lf 1319065) (lf 4362592303) (lf 1876069) (lf 3260741))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 8560118005452542083208) (lf 7315529805) (lf 62129856946257)) (node (lf 7674566190327676371080) (lf 91882494649641645491191824) (lf 5839151123) (lf 141304224653501)) (node (lf 10330320810210796666888) (lf 12953526425) (lf 123709890928845) (lf 3195173)) (node (lf 123705863905425) (lf 1441187618913386528) (lf 1612349146651181126) (lf 3342673))) (node (node (node (lf 13745036271621) (lf 1474612) (lf 13745036271621) (lf 13745036271621)) (lf 4094009357) (lf 5436465223) (lf 8892402629997261095088)) (node (lf 46730922074131) (lf 132504104607889) (lf 120960574963908) (lf 141304224555201)) (node (lf 1794203) (lf 16845856923) (lf 6376087639) (lf 3309867)) (node (lf 125905692598437) (lf 55531042086981) (lf 132506789388457) (lf 3195229))) (node (node (lf 92919001391241) (lf 7449485359) (lf 16040714383) (lf 2056403)) (node (lf 117110136316053) (lf 33538661834789) (lf 9076798001593970114710) (lf 3416479)) (node (lf 12819062927) (lf 12685107381) (lf 12986944728738600452128) (lf 3277117)) (node (lf 1324083581899038726) (lf 56630687883271) (lf 132507057823949) (lf 3457381)))) (node (node (node (node (lf 11074084997) (lf 3506545) (lf 11074084997) (lf 11074084997)) (lf 1333091880732508168) (lf 127557309071496) (lf 7449927727)) (node (lf 113811198713999) (lf 62126769446959) (lf 132506252353741) (lf 68727732019293)) (node (lf 1237139) (lf 16577405079) (lf 105181121531399715726983244) (lf 3326231)) (node (lf 10805780625) (lf 12953575599) (lf 1603340847750594628) (lf 3227975))) (node (node (node (lf 4765048839) (lf 3539325) (lf 4765048839) (lf 4765048839)) (lf 483375) (lf 14027432133) (lf 1657386792662171696)) (node (lf 1204243) (lf 106114751783057) (lf 14698602707) (lf 1153060609606910140)) (node (lf 1261025489527668744) (lf 106115288604825) (lf 15101305037) (lf 3227943)) (node (lf 55528357437477) (lf 141300197728441) (lf 9076870068535266394310) (lf 3473749))) (node (node (node (lf 9740061023700435124228) (lf 1835104) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11879686285) (lf 7449731143) (lf 1007715)) (node (lf 46732801155093) (lf 8855301943827363070096) (lf 120960574849172) (lf 141304157438144)) (node (lf 14832328853) (lf 68723839311931) (lf 123710025162959) (lf 3522863)) (node (lf 99517413499013) (lf 14295867589) (lf 1941613) (lf 3318163))) (node (node (lf 1155085) (lf 91277957943850287122137102) (lf 53331750412305) (lf 1728691)) (node (lf 117110136283269) (lf 1387141674136125460) (lf 8255152219) (lf 3383707)) (node (lf 855771900466610318) (lf 12953559221) (lf 141302345490641) (lf 3309887)) (node (lf 96218610196615) (lf 15503843527) (lf 132507057627309) (lf 3408231))))) (node (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 15503581351) (lf 127008023109831) (lf 1080994217999302828)) (node (lf 13758505101) (lf 11745419407) (lf 12396644407632502292496) (lf 2056315)) (node (lf 1252013892092182534) (lf 101716973625493) (lf 14967070875) (lf 3178765)) (node (lf 999903581216882830) (lf 12685058221) (lf 9445746397716005126304) (lf 3440961))) (node (node (node (lf 11074183301) (lf 3506547) (lf 11074183301) (lf 11074183301)) (lf 128104984289447) (lf 1695949) (lf 132507191861423)) (node (lf 44532435656713) (lf 35737416605713) (lf 16174948497) (lf 14020088513050138345532)) (node (lf 1761431) (lf 1107986675349635222) (lf 12839492374438441812044) (lf 3490073)) (node (lf 15101075617) (lf 1581121) (lf 1062977070778040516) (lf 3244363))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (lf 12483674284) (lf 15906480325) (lf 132507192107217)) (node (lf 10403094675) (lf 132503030833321) (lf 51132995510293) (lf 210014909087838)) (node (lf 828746454143238280) (lf 4228341811) (lf 16980353229) (lf 3424553)) (node (lf 55528894341157) (lf 7121298999747529801888) (lf 132506789404901) (lf 3424599))) (node (node (lf 10268778631) (lf 12684992653) (lf 16040730831) (lf 679987)) (node (lf 14295408787) (lf 1482931) (lf 1540278906820018198) (lf 3227907)) (node (lf 990879889287708812) (lf 68723570810925) (lf 1008928926708973774) (lf 3391797)) (node (lf 1026915284316102788) (lf 15369543813) (lf 68727060930605) (lf 3490145)))) (node (node (node (node (lf 1409359877) (lf 3285391) (lf 1409359877) (lf 1409359877)) (lf 26940786663461) (lf 15637995657) (lf 7584211047)) (node (lf 918828891648401540) (lf 16040452239) (lf 14027448465) (lf 1007707)) (node (lf 118207768879251) (lf 846776247694688404) (lf 53332555817045) (lf 3490065)) (node (lf 53330676293657) (lf 9298023808194401697964) (lf 6913040483) (lf 3547567))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 6789194545579406164104) (lf 1679437) (lf 131957436039342)) (node (lf 82209907429036952849055752) (lf 62125695639569) (lf 6107603027) (lf 141304224768221)) (node (lf 13745439023113) (lf 12416622761) (lf 139103053766869) (lf 3244315)) (node (lf 12953329809) (lf 1441187619047702576) (lf 1062977070777794724) (lf 3178833))) (node (node (node (lf 1122313) (lf 1179664) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 15906480269) (lf 141303419347121)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 1531270608053633044) (lf 1720442135247568958)) (node (lf 155037179789339) (lf 12819325083) (lf 53332690001999) (lf 3162411)) (node (lf 10773348927599370608644) (lf 9445602264933327044768) (lf 132506789404841) (lf 3359067))) (node (node (lf 92919001325701) (lf 1433647) (lf 13893165199) (lf 2023635)) (node (lf 14295441557) (lf 1466515) (lf 1108007568553951382) (lf 3318163)) (node (lf 14966595735) (lf 106115557187765) (lf 53332555735073) (lf 3522869)) (node (lf 25841275035655) (lf 1630279) (lf 13429788193594314162220) (lf 3375461)))) (node (node (node (node (lf 4630814725) (lf 3441009) (lf 4630814725) (lf 4630814725)) (lf 10920688686960707141640) (lf 1044949476048404616) (lf 7584210991)) (node (lf 113809185431687) (lf 26941189333009) (lf 15101206733) (lf 16846119099)) (node (lf 10268893319) (lf 12819308695) (lf 68725987057749) (lf 3227927)) (node (lf 1319057) (lf 1432179870104240174) (lf 59930162520101) (lf 3293509))) (node (node (node (lf 1543626759) (lf 3441021) (lf 1543626759) (lf 1543626759)) (lf 8560118009301034123400) (lf 6241755205) (lf 62129856946225)) (node (lf 7674638256168252850316) (lf 106114751783081) (lf 14430150867) (lf 141304224522429)) (node (lf 1261025489527685140) (lf 12416524441) (lf 139103322218709) (lf 3227941)) (node (lf 123708011454617) (lf 106115691389105) (lf 1612349146651181094) (lf 3375445))) (node (node (node (lf 22541666164741) (lf 1572928) (lf 22541666164741) (lf 22541666164741)) (lf 7315365933) (lf 6376005711) (lf 9445818464107209818288)) (node (lf 46732801122323) (lf 8855301943827497320616) (lf 120960574963860) (lf 141303419248833)) (node (lf 12550627475) (lf 9224227824150620029082) (lf 6376054863) (lf 3326251)) (node (lf 99517145063557) (lf 55531042021381) (lf 15638241449) (lf 3277149))) (node (node (lf 10268844169) (lf 4228243495) (lf 8781650092566125265038) (lf 2056371)) (node (lf 12147925125) (lf 29140480991253) (lf 1794139) (lf 3449251)) (node (lf 14966546575) (lf 139100906021045) (lf 1585320401457250336) (lf 3211583)) (node (lf 1324114368224616454) (lf 1468220762757849094) (lf 132507057823917) (lf 3506533)))) (node (node (node (node (lf 13221568645) (lf 3539313) (lf 13221568645) (lf 13221568645)) (lf 1333091880732491784) (lf 647245) (lf 7449731119)) (node (lf 11745222791) (lf 62125695688721) (lf 123709085556881) (lf 68726792364093)) (node (lf 14429642899) (lf 16577454247) (lf 12839366271999406669900) (lf 3375385)) (node (lf 12953329817) (lf 1581247) (lf 1603340847750594596) (lf 3293511))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (lf 163831125229612) (lf 14832771277) (lf 13577312605488510795824)) (node (lf 1543675923) (lf 132504104607919) (lf 14430134419) (lf 1153060609606779068)) (node (lf 101715094446217) (lf 864792845361676440) (lf 16980386013) (lf 3309863)) (node (lf 29139809902597) (lf 141300197728433) (lf 9076870068535266394278) (lf 3490133))) (node (node (node (lf 84122371432583) (lf 1867876) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 5302181903) (lf 1007699)) (node (lf 46732801122309) (lf 1466419) (lf 1761367) (lf 141303352131776)) (node (lf 12684845197) (lf 68723570860085) (lf 15101321431) (lf 3178801)) (node (lf 125906229502117) (lf 15369609413) (lf 68727060930661) (lf 3375457))) (node (node (lf 1207006482650996740) (lf 11879702695) (lf 62128917192781) (lf 1126035161941164210)) (node (lf 7822230218758660702340) (lf 1387137825643986964) (lf 6376087635) (lf 3178761)) (node (lf 999887088542466190) (lf 139101174472885) (lf 141302345474257) (lf 3326271)) (node (lf 11342766215) (lf 13893165191) (lf 139104127590605) (lf 3424615))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219e1f8854f09c5 0xd64434c5450d81 0xc84338832890d7 0x1c8c41587e28643) (w 0x7741c383108653 0xb9c19241dd81ee 0x3dc0eb83108fc7 0x21be34486ca90db)) (q (w 0x592438c4ad09c9 0x1322439c26104c6 0x1b2a43ac6a10cbe 0x20d43f848778cbe) (w 0x13a243dc81510f3 0x21f638f86fd0f86 0x37417e487f8276 0xdf419d830a9103))) (q (q (w 0x221642087c29107 0x1f84443c8351065 0x222e2b986a11113 0x16fa446c5e90a32) (w 0x1b22447c6710cf6 0x221438f48918c1e 0x10b244ac4e51127 0x22662b088978ab6)) (q (w 0x135a44dc66709c9 0x227e35d889d8cea 0x20fa450c4ad0999 0x229641888a39082) (w 0x229e187822b0615 0x13b6276866f09e5 0x1362279c55d07f6 0x22ae07e88a987ca)))) (q (q (q (w 0x18ec35088871029 0x1b3e32e86ce915b 0x91a457c1a10291 0x5221d0c39b0742) (w 0x163c2da48b1833e 0x22d642087b69167 0x69c42b48b78f86 0x1b3c2da48b990ba)) (q (w 0x22ee41a87848d9f 0x1c2445ec82f0f49 0x60008093084a 0x24e42b833d10a5) (w 0x20fc19ec8410fbd 0x19a245fc5770e13 0x1b2a410c6fd1042 0x23063c186fd107e))) (q (q (w 0x1d42461c82b0ed1 0x206c3e448c5905e 0x20fc36348c79002 0x20d43dc48c98dfa) (w 0x169a466c7e11197 0xcf43e148cf8bae 0x1f9a468c4e3067b 0x22ec3b348d38fd2)) (q (w 0x235e342832491ab 0x214246cc40109e1 0x1a2436348db8126 0x237e41587ba91bb) (w 0x1efc37c876d05fd 0x238e32f86c691c3 0x1b22472c3dd09a9 0x12b426548e78d12))))) (q (q (q (q (w 0x23a63c283b48997 0x1e0a475c40309d9 0x20bc39648ed9082 0x1bf43c183b28e5b) (w 0x23c636488ef907e 0x5f238ac715020d 0x230c18048f3832a 0x19c418548c38f0e)) (q (w 0x23de161824691eb 0x5fa47cc3dd09b9 0x128c2c548fb832a 0x14342ee86c091fb) (w 0x240633086c691ff 0x1fec481c8411025 0x215407a8858920b 0x1bbe377871a920f))) (q (q (w 0x1eaa38dc8351029 0x8fc21287550fba 0x242e175830a9213 0x1d5a486c4030015) (w 0xc823abc23f0de6 0x24461cf890f83fe 0x1afa489c6650b41 0xfbc27149158716)) (q (w 0x246634a8246922f 0x246e37c87e70aed 0x1b3238bc8290e2d 0x151426b491d8c1e) (w 0x106421e841a923f 0x1c76379871c887b 0x1d9a490c25b048d 0x17e43614923906a)))) (q (q (q (w 0x1fa43b649258a8e 0x238426749278f7e 0x1fd440d87bc9253 0x24b62d084cf1257) (w 0x1372497c40309e1 0xbbc005493181ce 0x170e34185c29267 0xc8249ac38b0615)) (q (w 0xb9c49a493783f6 0x20fa49cc0fb126b 0x23bc36648ed91da 0x24f646a83b49277) (w 0x1a242ef860f1159 0x25063f487be927f 0x1b0a4a1c67d09e1 0x21043fd49458bba))) (q (q (w 0x252634786ca928f 0x252e337867d064d 0x133a4a6c6610d95 0x1d5411f494f8cce) (w 0x240e481883e8eab 0x254e36689518c82 0x8da4aac9030d91 0x24524abc5d10406)) (q (w 0x11b431849598a7e 0x1014499832692b7 0xbfa499c2010d06 0x20fc3b386cb0cc2) (w 0x1e0c3c286fd0dea 0x17ec163865a92bb 0x23be477889092bf 0x20da4b0c685064d)))))) (q (q (q (q (q (w 0x24f418049639056 0x23e24b2c1c1055a 0x1a2435249678a86 0x25ae45286a292d3) (w 0x25b6142827f078d 0xec44b7c8bb1065 0x25ce41a874492e3 0xab417d82190ece)) (q (w 0x3ac0a549758382 0x1d1c415878692ef 0x11ac283856692f3 0x16aa4bdc18502fa) (w 0x1544271497d87c6 0x260637e87c312ff 0x20324c1c66705f9 0x20363108425117a))) (q (q (w 0x20ac3e348bd872a 0x261e2718845130b 0x1d4c4c4c8290dcd 0x994304498b800a) (w 0x8e24c6c5a70b56 0x263e304825f04ca 0x205c3a3c82b0e8d 0x144c487a69323)) (q (w 0x22243524989884a 0x265641487a69327 0x1eda4cbc2e70619 0x14cc28549819302) (w 0x266e0aa850a9333 0x169a4ccc1551331 0xe34123499d8bfe 0x7042d0437986f2)))) (q (q (q (w 0x268638486ca933f 0x33a378c6f30de1 0x198c2ce46f385d6 0x1ee43f889a38992) (w 0x98412347f18dea 0x1f8c186830b0746 0xbb433f49a585ce 0x26a64698570934f)) (q (w 0x1f2a4d5c8851061 0x39448549ad8fd2 0x26be34386ca9217 0x91a4d8c1c10431) (w 0xeac43749b385da 0x20c442285730d4a 0x1f1c37e86f70fbe 0x1a2425684e30f86))) (q (q (w 0x1a2435046fd8a2e 0x26de33184ce936b 0x16924dcc1b905fd 0x22242bc49bb8382) (w 0x26f61cc83ca9113 0xec2468c8d10ae5 0x15ca4dfc2fd11aa 0x25bc35149939326)) (q (w 0x270e1b183b51383 0x1ca24e2c5e70d45 0xe041d047298df6 0x6644e3c3d1079e) (w 0x272e24285769393 0x13324e6c8df106d 0x20dc3df86a50cbe 0x1da43b686f70df2))))) (q (q (q (q (w 0x1ba437380048ed3 0x1bdc3dd84cc8dcf 0xbf441b86670dd3 0x133237bc7690d4a) (w 0x1ee23ddc4ad1302 0x199c26647bf92e6 0xa1413f83cc92e7 0x1964220860a939f)) (q (w 0x54c0c049d18ca6 0x275602c813a93a7 0x275e06e83630ded 0x1a82408c7571021) (w 0x26cc19249d98872 0xc224eec20713b7 0x1bec3a649df85ce 0x5aa4f0c21d0e9b))) (q (q (w 0x54c12349e382a6 0x1bee37d876e93cb 0x277a4c5c98b047d 0x1da417e49e783be) (w 0xd8c06e87698cc2 0x1d4c11f49d793ae 0x1a844e684cc8ea7 0x133432f86a093d3)) (q (w 0x27a24f5c7b71062 0x10924f6c6610cce 0xdbc12347a78f4e 0xe1c1ba824686df) (w 0x27c64b786aa93df 0x1f9440cc81b1031 0x27d62bc864313e7 0x1c824fbc04f0279)))) (q (q (q (w 0x26c24fcc767106a 0x21e43a249fb855a 0x27fe130830a93fb 0x9b2500c0dd05fd) (w 0x1e1c1d94a03810a 0x281e30085a8940b 0x133c504c8cb0e41 0x1b8c37080049417)) (q (w 0x1b8e0a881808dc3 0x1332506c39f078d 0x1c84507c6f50f72 0x1d2640d87489423) (w 0xfbc4bf4a138e4a 0x285e44984e6942b 0x1bf250cc4ad12fd 0x40427446fd8aa2))) (q (q (w 0x287637d8a009437 0x28262668a09026d 0x10b250fc777072d 0x20ac3914a2182aa) (w 0x4dc511c7870e47 0x289e1768356944b 0x85a468c55111a1 0x22ec3dc4a298372)) (q (w 0x18841c988109177 0x28ae36386cb04f6 0x28b609e89f905fd 0x15ca517c3df0b4d) (w 0x1e2c37c87e70aa2 0x36409e46f9876a 0x28c60a881688fcf 0x1a92519c085016d))))))) (q (q (q (q (q (q (w 0x20cc17e8a358cc2 0xec237ac6f50ece 0x20b439547678f0a 0x13a419e85768e57) (w 0x28e616680b6946f 0x33a51dc3eb09b9 0x28fe0738a3d82a2 0x1a9a520c4bb05de)) (q (w 0x21043a146a78d12 0x29160aa81689487 0x1a82523c0d10999 0x6540c24a498bbe) (w 0x188640886209497 0xd7c22c881184f6 0x1b1c43782570c6a 0x211435086a50ae2))) (q (q (w 0x210441588310fbe 0x1a2450c87c30f8e 0x12dc27747c78a2e 0xd541a9867e949b) (w 0xd562a887c686a7 0x1f1e2f383670d45 0x52a052c2870149 0xaac1da4a4f80f6)) (q (w 0xdbe1bd836e94a3 0xdc61b88381048d 0x1b1c529c9030c79 0x295e30b829914ab) (w 0x6140c0846f1441 0x157c2c14a599132 0x29761e984dc94b7 0x86252fc9cd0991)))) (q (q (q (w 0x28941da4a618e9a 0x2996332859e94c7 0x1dbc3f98a6785fe 0x20f441b878f1056) (w 0x199426382fe8edf 0x1fbc350859f0b4a 0x177c0e088310eca 0x25564aa863c94d3)) (q (w 0x139c535c6630b69 0x19dc12d830894db 0x2e2537c25f0d7a 0x183c3634a718132) (w 0x25464a886c694e7 0x1cea53ac82b1089 0x23160fc823f118a 0x1a8c4b1c9630fe5))) (q (q (w 0x48425f84f094ef 0x19743504a798d0a 0x1f0e52187c294f7 0x29f643888b70999) (w 0x1f2c2dd87e91005 0x16ec46384e68f97 0xba40f3830894ff 0x12c1934a818486)) (q (w 0x11b43174a838092 0x186c30e8908950b 0x2a262c985be950f 0x1ffc31e882b102d) (w 0x2a2e142820a902f 0x177c40bc8170b6d 0xc945418a8a951b 0x2a2e08d84f1064e))))) (q (q (q (q (w 0x2a362c7860f1519 0x16d2547c87b0c79 0xdc44de4a918c1e 0x26f616582bf048e) (w 0x183c31e4a93938e 0x183c3e584e2952b 0x2a5e32e85b48f97 0x14ee29d84970b15)) (q (w 0x17a426889cd0d51 0x20ac3f946a987aa 0x24ae495859c8fe7 0x20fa53aca750ffd) (w 0x1a244a8483f916a 0x200640d8800916b 0x16124a8c53d0b15 0x1fea54cc5590a5a))) (q (q (w 0x1c44bb47fb9486 0x2a6e2ef86a29487 0x183454ec3ef0b89 0x1fd640d87f4953f) (w 0x206e0a4801b0289 0xc8a550c1010649 0x14fc35f4aa3840e 0x2a9e1cc8246954b)) (q (w 0xc42554c15306ad 0x16f2555c01b003a 0x54c0b44aad8c1a 0x2ac62f986bc955f) (w 0xba4490c2811241 0x2ace1e8830b0622 0x1255ac67b0611 0x97c2d646f18de2)))) (q (q (q (w 0x2ae604c8184956f 0xc3255dc0950171 0xa241914abd83c6 0x1f8c1428326957f) (w 0x163c2db428585ce 0x2b0e3418aa29583 0x1ee2562c6830fc5 0xc323dcc63d0e36)) (q (w 0xe4419049ff93fe 0x1c6c31e4ac783da 0x1e3c3c6471b9066 0xc8414381848f1b) (w 0x9fc1904833874a 0x2b2e25480ba9593 0xb5a566c02302d9 0xa144d24acf84b6))) (q (q (w 0x2b4604d8476934b 0x2b4e25185cd0835 0x1ffa56aca750d99 0x14dc26b47ff9056) (w 0x28be2fa8a2e95af 0x2b661c18373048d 0x2ab636383ef1559 0xf3a56dc5930b79)) (q (w 0x29f2564c39d1592 0x25ac4374a7d895a 0x2b4e2028ad292d7 0xf6c21289950f25) (w 0x1aec33985ac932b 0xdfc55983ca95bb 0x2b7e48c86be9567 0x2b86011826303cd)))))) (q (q (q (q (q (w 0x220a052c0450149 0x48c488488381da 0x255e03489569223 0x27721c4c38914dd) (w 0x66c52c49dd8d06 0x1aa628d86a894b3 0x12376c6ed0009 0x1bac00246e58dca)) (q (w 0x30e38980c2800b 0x8fa375c74f047d 0x1d6412c423f8ea2 0x1c4e3ad827c84b3) (w 0xb9213ec75d04f9 0x1e8c21242e58ec6 0x1d463d284248e9f 0x10923acc7a90849))) (q (q (w 0x1eb4212475b8f56 0x1d763e78500884b 0x1642280c7d10a01 0x208c33445918fda) (w 0x1e8e41286688ec7 0x1c4a334c8270cd1 0x21043ae47139082 0x140641a85008ebb)) (q (w 0x1e8a3b1c8350ec5 0x1fa438747a39056 0x1c9e3f487268e1f 0x30a388c78f0e21) (w 0x1e3c12c40c38f1e 0x9f63c7827c84b3 0x1d3a375c82d0dd5 0x20bc39a474f905a)))) (q (q (q (w 0x1e3e41787d48e6b 0x8fa372c82f0dc9 0x20bc3a8423f905e 0x1cde41487368ea3) (w 0x1e4a39ec8290e79 0x20a43ce47939052 0xb9641482e48f3b 0x1e522c8c8290b21)) (q (w 0x203c0024795901e 0x1d664078758800b 0x1cc2381c7dd0e05 0x1f743cb47318fba) (w 0x1e7e3ee879e8f2f 0x1f623d2c7dd0f65 0x1f7437647a98fba 0x1d6e3ee875a8ddb))) (q (q (w 0x1c2a3bfc7810efd 0x1e043a0470b8f02 0x1c163c087048e83 0xc823c0c3331221) (w 0x1a1454547ab93ba 0x1ece0e08a668f5b 0xbea3e7c5dd0b59 0x2b4a3e8c1c11226)) (q (w 0xf9400547d580ce 0x14dc26b84dd0976 0xb8c170898a8fb3 0xc0417e81bf0fbb) (w 0x27fc00e81e68fd3 0x21e43e847ed861a 0x1bd43c247d19246 0x45c086800a901f))))) (q (q (q (q (w 0x1fcc53282fa821b 0x1a8c41e88370df6 0x1702411c1c10bbe 0x209e10088258d06) (w 0x20a630382690d7d 0x135c26e84470cea 0x7aa415c537113e 0x17444ab823504b6)) (q (w 0xf4c26c482d8406 0x20d60eb830c905f 0x190a414c8290d75 0x164242821f1322) (w 0x1fd42cf4841855e 0xbec32e889f8ed6 0x24462ef81c11046 0xf2c15e82c9154d))) (q (q (w 0xe741e7491387a2 0x2646286857292af 0x208e41186611221 0xba4488c0270611) (w 0xe2414082471502 0xa0655983d10796 0x70c4eec79107b1 0x11ec2cf859d0e9e)) (q (w 0x197434585170a32 0x206454d86ab0c86 0x1e143c48879110e 0x299615685df076a) (w 0xe54019858f1189 0xecc10c821f0b3e 0x20dc3c6874d0fe6 0x2b840b648c5907a)))) (q (q (q (w 0x1a2446286a094cf 0x221c53d859e918b 0x177c4624a6f90f2 0x29941ae8365055a) (w 0x12bc4c448c5831e 0x9ec3ab4a658962 0x206421283b30c7a 0x1f043de868b0f1a)) (q (w 0x178423f89f494f7 0x9dc1a089089503 0xed41d984af037a 0x1e1c266821f043a) (w 0x1c9439188cb0e92 0x181a257c13d0e42 0x14c5324a8b84ca 0x133453d8820954f))) (q (q (w 0x12bc02b805314ca 0x177c15689eb13da 0x232c4a782fc93d7 0x97c48c494f9246) (w 0x1bda4f6c6c30d7e 0x7cc4c546f78ed2 0xdfc140476983e2 0x9c13281e68503)) (q (w 0x1afc33b83090616 0xaf41234a7b8d86 0xe441e34ad38592 0x25262a6894895c7) (w 0x2b9623d847f0849 0x181c573c6770d81 0x2b840428087061e 0x178431d4ae982da)))))))) (q (q (q (q (q (q (q (w 0x2bb633a84f095d7 0x23fe2bc88ff0c85 0x15da577c2e91551 0xdb2578c6410d8a) (w 0x6f41b6c6eb0ee2 0xab41da4af38432 0xbac349835695eb 0x2c216824702a2)) (q (w 0x21404a809b0132 0x2ec05c8083010e 0x158c25e899895ef 0x126c21649998d26) (w 0x13c57b8af9891e 0x2bf6394881e95f7 0xbac25f811f019d 0x2a57fc0e502a2))) (q (q (w 0x2bdc0368b0180c6 0x2b4c4274af788f2 0x2bde57f8af69607 0x2bc2582c81f0c79) (w 0x1c62578c7eb103e 0xe4002c109000a 0x4ec10e80db01aa 0x1c663a68729027a)) (q (w 0x17c2583c32d078d 0x1092584c75b1012 0x15e42bb85150aa6 0x1c242b94b0b95ca) (w 0x143c2a68949161b 0x49c1cf8324961f 0x2c4634282e7065a 0x2c4e287854d0ae5)))) (q (q (q (w 0x251258ac1f90431 0x15e43218b178a1a 0x2c6e19689de9633 0x2c7635e844b0c0d) (w 0x232c45188770999 0x2c7e2b987e10fbe 0xc3a590cb1110b5 0x291a591c0d10372)) (q (w 0x2b3c4f6830f0a1a 0x2b3e2f1863c948f 0x15cc103850d15bd 0x2c1430786c510c2) (w 0x2c2c3ab82490bc6 0xed256fc7eb1626 0x2b7c3c6874d15e6 0xe54093832b03da))) (q (q (w 0x1a6c17983910726 0xb9c42d8685031e 0x291c0088aa695bf 0x7b413f8219043a) (w 0x49c0cb832b15ee 0xb9c3428633041a 0x1214427847f08f6 0x26444d786be948f)) (q (w 0x26c05b4991831e 0x1af42a3825f085a 0x26be04281970d7e 0x13d4448840110c1) (w 0x91c4d786750d0e 0x266452383a3074a 0x213c4c88549024e 0x234c58c8479090a))))) (q (q (q (q (w 0x228c46587471032 0x1e143c387890f16 0x1b7c56f83b30f06 0x215c0c786330ad2) (w 0x2a024c8c85b0d0a 0x2c8c10f49af8a2a 0x291e3a38723027a 0x2164590899110bd)) (q (w 0x2a0607d84d69323 0x2b7e25b8aa78a8a 0x1492579c25b03cd 0x213257bc74f0fa6) (w 0xffc20a484d832e 0x1116222842c960b 0x135a585c54111c9 0x158c2164b1981fa))) (q (q (w 0x2c962778b238aca 0x12dc5858685024e 0x264456f885a964f 0x2a462c78a909323) (w 0x2b7e1f7840110c2 0x2642594c59b0c85 0x1b405d49918716 0x18c55d4b2b8106)) (q (w 0x10b424780ba9577 0x2ba2596c08300da 0x2ba607b8b2d0a8e 0x2ce04a80850165) (w 0x2c1a597c32d0649 0x11fc2bc4b07873e 0x85610a813c9663 0x18c04a8af90171)))) (q (q (q (w 0x266457f8ae90016 0xa4c319820d0346 0x215c1bf82af109e 0x4944754ae9855a) (w 0x2644574885a95f3 0x2ba62ef859c9323 0x2a6a599c5170af1 0x1dc41b44b358d12)) (q (w 0xd143ab8ae486d3 0x1aac35085790d16 0x177c28b8a6e966f 0xd143a783689673) (w 0x1a8423d847f0d16 0x177c0de86430d56 0xda628b88871672 0x18f41d9827b166d))) (q (q (w 0x2ce42ef8369037a 0x2a021b4c517110e 0x4944974a81896e 0x2cde2b284ec925f) (w 0x215a59cc68d0d49 0x2a59dc2ad1642 0x26d259ecb2b1576 0x20bc2ce49b58bbe)) (q (w 0x2184005858f01d2 0x12dc45584010806 0x63c5888856905f 0x207c3c48368967f) (w 0x1c643a287490fd6 0x1bc402981ef043a 0x27ac0e1875701aa 0x2c8442b88c506ca)))))) (q (q (q (q (q (w 0x1974345834515ca 0x26bc17986ab0d42 0x216c59f89f508f6 0xeca1a2c8650bbe) (w 0x15cc58888570d8a 0x1e3440c88d30c7a 0xd1441e88391076 0x21942ef885b167e)) (q (w 0x47c092800a868b 0x218434084f1024b 0x2064417863d0c1e 0x26d441b88390fe6) (w 0xd1442c84b71156 0x219442f85df10b6 0x21621a2cb3b1322 0xda628685171502))) (q (q (w 0x264442d8865068a 0x9cc13a86c8868b 0x9cc13a86cc905f 0x3441968934918b) (w 0x26be173830e9323 0x27ae3a788070bdd 0x1bac3af4a81849e 0x1d3c3d742b5856a)) (q (w 0x1004275475f8912 0x93c2f74b118d02 0xf6437887989677 0xc2a5a0c015167f) (w 0x1d4a5a1c2e7065a 0x1fc2172c34705ca 0x2ce21a3c5e907aa 0xec2dc47f186ba)))) (q (q (q (w 0x9d41388ac0968b 0x15c06d813c84eb 0x2d2623085b4968f 0xe45a24b4b88b6) (w 0x2d3621883d8968b 0x16725a7c4351675 0xdfc4ef4b518b1e 0x1084244437f865a)) (q (w 0x10ec2d24b538846 0x35429245a5886e 0x1e9c3ac86e70fae 0x2d5e2fd83a096ab) (w 0x2a025acc6770d7d 0x1a443654a818876 0x10ec2ce4b5b8726 0x2d7e20085bc96bb))) (q (q (w 0x1b1a5b0c4b709b5 0x2d8e2a9857708b2 0x20825b2c3930761 0x2cba2cbc69d0b2e) (w 0x81c1954b2f85ce 0x35406084cc96cf 0x70c02b821e8183 0x2dae393813696d3)) (q (w 0x2db639287490439 0x284e09e8a13043d 0x26ba5b7c65d16c5 0xe443654a6794ce) (w 0x2dce093832a96e3 0x9dc3a987170211 0xe43c683b30fe2 0x4f405f874d043a))))) (q (q (q (q (w 0x1b2238bc7290276 0x125405b4b758d22 0x101c23b4b778136 0x159404d84950c46) (w 0x10c421a8874880f 0x1d6c40485ec90eb 0x2dee1b2898a96f3 0x196a5bec6951551)) (q (w 0x2d925abc3cd16ae 0xa843aa4b6586ba 0x81c2df4b7f852a 0x3ec5a14b818c4a) (w 0xe7c1e44b4386fa 0xda442d43c9865a 0x2e0e0cb8b3c86d3 0xb044f24b8595fe))) (q (q (w 0x65c59e8181059a 0x49c02c884f094e 0x221c42d871715fe 0xecc1c883650fc2) (w 0x2e1e3f5878d076a 0x2cf40c082cd13c9 0x2d944844b89832e 0x1fac3f0878d068e)) (q (w 0x237c3f989a29717 0x17a421886a1106e 0x21645c585790ebe 0x2d924d1c689149a) (w 0x268a3f8c7f112de 0x152415582950542 0x8725b2c54d0aa6 0xe540f783b312f2)))) (q (q (q (w 0x25a437383651212 0x12bc41e80d501b6 0x1e9c3af80590e32 0xe544d141ef8fe2) (w 0x1e141da83b306ca 0x21640f78481068e 0x218c5c38a4d0af2 0x2d942a685530a92)) (q (w 0x7be42d8685024e 0x21ba1a3c35912d1 0x3dc0b247198752 0x2d404a81770016) (w 0x129c0cb8b23010e 0x13c02c884f170e 0x228c38c871715fe 0x1f7c1ac8365110e))) (q (q (w 0x15cc4c987eb0fc2 0x216c1b4868903de 0x215c42f834510c6 0x1a1409284ee83df) (w 0x1c5e342892e86d3 0x136428383fb0889 0x3a40678a7909ae 0xda438b800b0242)) (q (w 0x33e25b88ab05ce 0x24221b4c8c10761 0xe8c123444596b6 0xb341608b890a0f) (w 0x129c38cc197167a 0x95400080808fe3 0xed405780ad072a 0x63c3870d0766))))))) (q (q (q (q (q (q (w 0x2d5418780391451 0x4ec09e8b4701a2 0x4040c7230e8e 0x1fc442780590556) (w 0x1d3c383838b15fe 0x1524173856b0a2a 0x2164093854d0aa6 0x1fc2000c865164e)) (q (w 0x213c3f8c12715fe 0x218c42d80591157 0x213c15580ac9183 0x30400280370fe2) (w 0x1c44465813b168e 0x15e43f587e10e52 0x22ac43140ad90b6 0x1c9c01b813a9157))) (q (q (w 0x87c12a874b0156 0xe4c1ca81b906da 0xecc1da830f0dce 0x1c3406880d501b6) (w 0xbcc52384af0f0e 0x2164173838b0556 0x4f2257c865164e 0x12bc3d3470d9446)) (q (w 0x230405688ab0902 0x153459388590002 0x218c42d85490aa6 0xa4c5c2400190ca) (w 0x12be48c86c0815b 0x2bec2fc88ab8582 0x26640cb82491646 0xe4c1ca836d0fe2)))) (q (q (q (w 0x2b41d983b50722 0x129c17987eb0f1a 0x21941c58059109e 0x164056884e9183) (w 0x17e416688aa815b 0x26640cb8b2315f6 0x16442783910fe2 0x2b449d48ab8716)) (q (w 0x129c460857708b2 0x14344558059109e 0xa8422240ad90ca 0x1e3445183b3052a) (w 0x1d7c2bb87eb0fbe 0x143c28a88ab015a 0x216443288630a1a 0x12056c059019e))) (q (q (w 0x1ca426681370962 0x15cc3f088cb0fd6 0x2466299842c9183 0x65c05d492f8a8e) (w 0x1fc24bcc84f0526 0xecc45585471646 0xe2c1878ae112f2 0x1fac3c688c101a2)) (q (w 0x213c25380ad0ae6 0x13c02b805300b2 0x218c00082e710ca 0xd1442b81ef041a) (w 0x217c42d80cf10b2 0x213c2538b84815b 0x85a3f8c2930556 0xcac1b681ed037a))))) (q (q (q (q (w 0xe441c983950202 0x1d341d983b50276 0x1b02455c78d0e52 0x193c25748c18d2a) (w 0x2e1416682c113da 0x15dc23c847d109e 0xe2c3f888ab0fd6 0x1a1443282f30a1a)) (q (w 0x1fc445544af85ce 0x12bc3f8c5730fd6 0x12be173868505e6 0xa843af88bf0889) (w 0x2aa222c2ab052a 0xed45aa8255006e 0x1e2409d813d168e 0x1d2c3a4870f0e4e))) (q (q (w 0x1d5c0f681bd042e 0xe441c983950656 0x1e1c1d98127084a 0x1fac2bb875f0102) (w 0x14541c584451156 0x1a1443282f30a1e 0x2b425787f105ce 0xb9c00080cf10b2)) (q (w 0x7bc42f82f30d0a 0x215c42d834510c6 0x49459184ec8003 0x16844fe821a806f) (w 0x2ae349842c8103 0x10c435089630b39 0x68c5ab40ad8bd2 0x33e36982d5094e)))) (q (q (q (w 0x2c42000cb210001 0x183436341ef896e 0x16f4144824684ab 0x17ec33986950b82) (w 0x106a222c6c30d7e 0x10b2257c5cd0802 0x2da387c48d0932 0x249421647f18106)) (q (w 0xb542538b3c9157 0x63442b884f15fe 0x218c0008189031e 0x25a2000c34510b6) (w 0x1a5435e434592e2 0x25c6586886e92c7 0xeca4bcc50d1229 0x1a244c9470d8e1a))) (q (q (w 0x27f64e083b09347 0x28a62a9854d0eb5 0x291e2a9854d0f4d 0x15ca53cc8cb099d) (w 0xafc1234afb8a2e 0xca42bb4b0d8596 0xfec2164b11827a 0x2cf616080b69643)) (q (w 0x15d25abc0e90015 0x27c41da457593e6 0x2d6e4b783b493e3 0x13ae1fd856509d5) (w 0x10f621e83ed0831 0x104a502c7231409 0x13625b2c41b003e 0x23342664b8581d2)))))) (q (q (q (q (q (w 0x24441854b878ae6 0x23be34488ee9223 0x18f2281c5030d31 0x20642cf8ac1041e) (w 0x15cc38486c69713 0x2e2e344860f0e13 0x2da5c6c08702d9 0x2a8a05bc2c10132)) (q (w 0x27bc1854aa3874a 0x119c3174b8f81f6 0x9d613a83b29723 0xfda5a5cb4b0aed) (w 0x1e5c40443f7807a 0x16d2404c5ed07b6 0x2d2c5c9c45908aa 0x2e5615383b49697))) (q (q (w 0x16225cbc3630d45 0x2e6e2b08b998916 0x2e7630786891159 0x2e7e307868914a9) (w 0x25562ef868912a9 0x2e8603880f10295 0x13725d1c6d10d75 0x17cc35d4ba58a6e)) (q (w 0x2ea642486cc974f 0x13425d5c8190c81 0x512268c7f71282 0x17d432d4bad8236) (w 0x1f7c44284e4975f 0x252c2784bb18ae6 0x19c00544f18236 0x19044f985789767)))) (q (q (q (w 0x2ede23c8416976b 0x2ee6370879107b5 0x1b02444c8890d55 0x97c3604bbb8c02) (w 0x185c3488908977b 0x138c36686cb08ba 0x16a25dfc8851146 0x21c25e0c5f703be)) (q (w 0x26b45d44bc3910a 0x2afe1468abe9753 0x195a5e2ca750b6d 0xc8232bc5dd08f2) (w 0x26842b94bc783da 0x2f2606e84cc9343 0x16d25e5c6150d8d 0x2f3627488c7918e))) (q (q (w 0x18ea574c58f15d1 0x183c53989039206 0x2f4625b84d4979f 0x29b25e9c3e309a9) (w 0x82a536c885128e 0x128c32d4bd584fe 0x24ae49584ce97af 0x2af24f3c38713cd)) (q (w 0x163c2cf4bd981ee 0x1626251858897b7 0x13fe27c84ff0999 0x208a5b5cb6b0ed9) (w 0xa426b4bdd86c6 0x1bc4bb4bdf89aa 0x2f860d6858492ef 0x16025f1c92705f9))))) (q (q (q (q (w 0xf9426e4be58946 0xff42de4be781f2 0x2fae051818497d3 0x160a5f6c4790b05) (w 0x50a5f7c55d0916 0xf8c26c4bf180e2 0x2fd613281e497e7 0x52a5fbc3850d85)) (q (w 0x1a0446c4bf98356 0x2fae2b08bea91b3 0xbf25fdc3830d79 0x29843fc4bfd8df6) (w 0x5b400c814294c3 0x1bec3fc401981d6 0x20843b282fc97ff 0x300e15583b29803))) (q (q (w 0x522602c6fb05fd 0xb4c1194c0780ce 0x167443d863a9813 0x21ee0cd85848b3b) (w 0x302e40189ad12fd 0x272a606c4b71615 0x3bc48f4c0f831a 0x123420e4c11896e)) (q (w 0x2be62af8af89827 0x161a60ac4970b05 0xf8c26e4c178946 0x135a60dc0f51833) (w 0x17cc4b14c1d8976 0x307e135860892c7 0x16aa610c4bb17e5 0x15842c14c238b26)))) (q (q (q (w 0x2f8e5f184ce984b 0x2712613c92305f9 0x66c2c149c586ca 0x9a43044c298a7a) (w 0x142e296850a9857 0x18fa616c2ad0c81 0x12fc46c4c2f9032 0x30c645f86cc91b3)) (q (w 0x1284619c0870175 0x196c2338652986b 0x2f461f18bd088cf 0x13ba61bc3910655) (w 0x2fd42d34c39897a 0x10725fac6790b56 0x38c6104c3b8946 0x30fe342832a987b))) (q (q (w 0xc9a620c53709a9 0x3d41864c438402 0x10402184f081eb 0x19ec1934c458d0a) (w 0x312603d8148988f 0xd5a625c26303c9 0xcbc185415782ae 0xcbc0ec8996989b)) (q (w 0x31461b183b0989f 0xc22629c06d0829 0x286262ac1d905d2 0xadc47b4c5787e2) (w 0x189415d865291ef 0xc8a329c6c306f2 0x13e42124c598d06 0x1a0c4d34c5b8876))))))))) (q (q (q (q (q (q (q (q (w 0x145c344888a934f 0x317e01581e498bb 0x16d42dc827903e9 0x318e2c9882698c3) (w 0x1c22568c48f15a1 0x2302632c5170d12 0x1bc2460c24706f2 0x10b2633c0d701be)) (q (w 0x31ae2458c69892e 0x8ba636c34b048d 0xbf2637c0270036 0x172c63147dd8fba) (w 0x31c622a83f898c7 0x1e8e3d188450d95 0x1c3602c82ab0e19 0x2e2544c2071511))) (q (q (w 0x1392639c4a9036a 0x6bc1e348e391c6 0x31de02c813c98eb 0xc3263ccc450291) (w 0x77c5034c7b8cfa 0x31fe25b8bf298fb 0x16da5afc59316bd 0x15245394ad595aa)) (q (w 0x1a242a88a729903 0x1a242a886c69907 0x321e28b88a0990b 0x23f2644c3e309b5) (w 0xd644a24c8b835a 0x113c1358606991b 0x324603d8140991f 0x11241f685f30d81)))) (q (q (q (w 0x1324286816d004a 0x2cc21f6c4c507a6 0x15442b84b318a2a 0x21a433a84da9927) (w 0x29760688a5c992b 0x162a15cc2b914e1 0x10cc2924c9788ca 0x115432f897e8a4b)) (q (w 0x1a0c5444c9996c6 0x10ec21986429513 0x32761768aa89937 0x238a64fc4790aed) (w 0x1bda54fc4e9153e 0x43c46c46f78a2e 0x17e424e865a821f 0x23661c28924893b))) (q (q (w 0x29ca650c333078d 0x113c60f4a7594ea 0x2d3e31c8b4e983f 0x2a8a46cc6d311b1) (w 0x1a142784aa38d06 0x20b6003882c89e3 0x1c32056c4330159 0x173c329470d8316)) (q (w 0xb6c12082dc8ca7 0xb76034882c85b7 0x10f2416c51b10e9 0x213a21ec4190052) (w 0x2a43ac85300f2 0xdfa651c85300d2 0x14542124ca583a2 0x163c4cf4ca78a1e))))) (q (q (q (q (w 0x3ec44e8914933f 0x323c0b64ca98a8a 0xbfa656c6c31957 0x14c10d4caf8396) (w 0x249c1804cb183e6 0x1a4c2998914924f 0x32ce252858a922b 0x2ffe17f8bff0b41)) (q (w 0x4dc65ac89310e1 0x1bb430b8754996f 0x198417182e10d8e 0x32e62f1859b05fe) (w 0x4f409d80bf1681 0x32f608184e49977 0x32fe03281ff0469 0x40c660c3f11311))) (q (q (w 0x2d5a661c87109c6 0x13225abc4d701fa 0x221c465851b13b2 0x1a9400a8b7a93b3) (w 0x221c46584cd0992 0x2dee64b8584802b 0x145c2b8833d10e1 0x325e29f86c0867b)) (q (w 0x33161cf83330641 0x331e13882790c81 0x1eca5e5c65f1795 0x93c5844cc990f2) (w 0x29ca127c63b0c82 0xb9c6264ccb917e 0x33361b286a4989b 0x31b25cac18b1729)))) (q (q (q (w 0x59c0b4828b04ce 0x2422133c18111f6 0x16842cf84390bc6 0x314e1f28c528517) (w 0x31b634785550d8d 0xfe2667c1a502fd 0x155c4844cd18f42 0x1e341d74cd38aaa)) (q (w 0xb844404cd5907a 0x127c249842c99af 0x336e33c84da99b3 0x33762bb84330ae5) (w 0x19603281ff046d 0x337e07080eb0015 0x1f5a670ccdd0849 0x33962928ce38eb2))) (q (q (w 0x24225afc5c916bd 0x16fa673c75f054e 0x33a62c982010b96 0x267c2cf84390bdd) (w 0x91a675c1c10b1e 0x19dc34a832703f6 0x17cc36f4ced8cd6 0x99412d865499df)) (q (w 0x163c3078ad499e3 0x1bfe37086fe95ab 0x1ce60e686ed0e71 0x33ce3a9873d03e9) (w 0x2c7a67ac5570d99 0x143c5c34b1f8aa2 0x15443664cf78a96 0x17e424c865099f3)))))) (q (q (q (q (q (w 0x33f633285b699f7 0x12fc342812109dd 0x34060e082fe99ff 0x8c611b801d0461) (w 0x5b2681c6770d75 0xa12682c26b04d2 0x1f4c28f4d078662 0x97c1e6451f8e9e)) (q (w 0x7842d74d0984d2 0x1c5637287149a17 0x2af24efc32f13bd 0x310a686c0f10662) (w 0x3cc26e4c438d06 0x19ec1ab4d0f87ca 0x1a0c6744d118ce6 0x34562e6888e9a27))) (q (q (w 0x345e3d3879d07f1 0x34660a480c50295 0x228c68dc6891121 0x347e2e985a69a3b) (w 0x2422690c7290271 0x26a440e4d238bce 0x19041f78bb6903b 0x2986530859e9353)) (q (w 0xc025dbc90105f9 0x872692c995002e 0x1bc46684d2780b2 0xcac1f78a1a99a3) (w 0x34a634185c51437 0x169a695c5df0c79 0x1d8a696c5a918be 0x3ac0a04d2f896a)))) (q (q (q (w 0x2eb619a8bac9a63 0x5a2699c101186d 0xd843ab417982f2 0x840b44d3586b6) (w 0x23541d74d3782d6 0xb8417187689a73 0x34f628b89d69a77 0x13269fc3651211)) (q (w 0x350603180950246 0xeca37fc6ff00b5 0x19c41844d43831e 0x351e3b482189a8b) (w 0x82a6a4c0d70e29 0x2422112c041044a 0x1fec5604d4b8c26 0xf5c66147fb9362))) (q (q (w 0x28726a7c4cf1a9b 0x15cc38487eb0cc2 0x354e2888a869aa3 0x1ffc5ed820f0b6d) (w 0x1fcc5c4420f90f2 0x20c441b8839128e 0xea44484b898b1e 0x204c4238a9b0c7a)) (q (w 0x1ff44a38801110e 0x3556344860f0bbe 0x29ca6abc0ef0289 0x35545484987930e) (w 0x35660e082fa9aab 0xeba6adc78d15e1 0x357e68d8d5d91da 0xbea6b0c1b90b59))))) (q (q (q (q (w 0x186c3634d6385c2 0x3641ec4d658aa6 0x35a637588069acf 0x35ae0de82a1043d) (w 0x12ec177811d147d 0x35b62ab8424947f 0x138a6b7c39316e9 0x125e5c4551796)) (q (w 0x1a045af4d718182 0x287e11f8a1e96bf 0x115e22b86150c81 0x2f426b9c4a50b05) (w 0x14445724d758a8a 0x1bc26bbc5730aee 0x1a8a6bcc103020a 0x24246bdc68d06be))) (q (q (w 0x35fe3448a729afb 0x31426c0cae50aed 0xccc1e74c51831e 0x1d643eb85229b07) (w 0x161a6c3c4371b0b 0xe4c3aa4d89894a 0xe7c6c14d8b872a 0x363625689d89b07)) (q (w 0x2fde36a853f17ed 0x16ea51dc0f91475 0x940b64d8f83da 0x29cc32e85b6804b) (w 0x1dc41b54d918c1e 0x1bc6984d938dd6 0x365623d8ca69a63 0x365e13b827b0b6d)))) (q (q (q (w 0x10526ccc47d1211 0x6ac6ab4d9b88f2 0x36761778a3c9aaf 0x4e2601c1911805) (w 0x8726cfc053020a 0x36861fc8035007a 0x139a6d1c6ed1b15 0x36966bc86f107ea)) (q (w 0x25626d3cd8b19e9 0x2d7426449598da2 0x13f44104b5d87aa 0x330c1f88b489b53) (w 0x138c22e88dc9693 0x2d243d34dab8aae 0x251c44284ad0dce 0x36b625284169693))) (q (q (w 0x148a6d7c7db0a45 0x108c1fc4db18846 0x35e43d087db0a46 0x10640278139020a) (w 0xa3c5424db387de 0x36de0d2858a9b6b 0x36e6212870500b9 0x299a6ddc5550849)) (q (w 0x1a8a533c38b0a7e 0x18942e14dbd8bd6 0x9c40fc4dbf840e 0x87a6e0c21b043e) (w 0x35e46534dc380b2 0x371e01e821a9b8b 0x372608281031771 0x372e36086870d8d))))))) (q (q (q (q (q (q (w 0x87a346c68d0d45 0x10dc5dc4dcd84a2 0x37460098bb89b9f 0x4e422d80131329) (w 0x54c0be445b89ce 0x21c427f845a9ba7 0x12b426684cf086e 0x13fe1c283cc88b7)) (q (w 0x37561b081c70601 0x10626ebc3ab1299 0x273c1954dd98b9a 0x1afc1e6866b13da) (w 0x8ec1b549cf8daa 0x1dfe3bf83969bb7 0x2b126dec3651b79 0x16cc4104ddd8662))) (q (q (w 0x108c27e8c6d07f2 0xcc449a43f99146 0xd7434644fd81da 0xfc40f889089bbf) (w 0x1c7400181069bc3 0x143c21b8ca7132a 0x3644563891c820f 0x378e10485c0958f)) (q (w 0x19ac3438b710649 0x379e1d083249bcb 0xc026f4c2970ea5 0x35226f5c1bb06c2) (w 0x1a3c2124d4981be 0x37b636686cb08ba 0x17ba5a7cb4f043d 0x7043d9830104ae)))) (q (q (q (w 0x273e5ac89ce9bdf 0x1325acc39f0795 0xd043654df1812a 0x11542bb4df38d22) (w 0x1f5c3ca83da9beb 0x5123cac4370a46 0xa643a947d7866a 0x10ec2f84df7854a)) (q (w 0x146c28987a69bf3 0xa8e1518de89bf7 0x351e1b0835b1a8d 0xa8c13886ff0435) (w 0x358a138c6e70ea6 0x107c6d842a386be 0x1da413882189ac7 0x13346e784ce84e3))) (q (q (w 0x322e29f8c8a9b63 0x86a6e3c0351b8d 0x371c27380390062 0x326e64d8d848073) (w 0x16b46e3c0231895 0x115c27c8c9a9b9f 0x326e17a882088af 0x169a6f4c2e104e1)) (q (w 0x171c2d34dfd8ce6 0x380630081e49bff 0x2c526ffc5931bfd 0x2fc38a4b1584a2) (w 0x381609183209c07 0x1b7a703c19b14cd 0x6644264e098bf6 0x360e1688d82909b))))) (q (q (q (q (w 0x30ea705c60d0cb1 0x16ba706c07b0bb2 0x383e2ea81d50bee 0xe84708c8f7078d) (w 0xf2c1cc88f69c27 0x23dc4ab439987a2 0xf461cc837315b2 0x1aaa4abc0830059)) (q (w 0xd427346ab86c6 0x385e33082fa9c2b 0x1d52611c5cb1845 0x1a9270cc35b06c2) (w 0xb7c3b14e179c2e 0x38762c785a09c37 0x1b0404280870c0d 0x14409d4e1f82da))) (q (q (w 0x243e08b890e9c43 0x388e15d82c7048d 0x5b40b4808513c9 0x7644ef4e2586f2) (w 0x23d40e88de69c4f 0xe942834e298622 0x38460a98e108a0f 0x4f42bb804f1b35)) (q (w 0x38ae44288669b37 0x277a716c15504cd 0x27c02649df83a2 0x341436041fd83fa) (w 0x138c01d8d489a0b 0x38c613086c29c5f 0x105a133c15104cd 0x1a2c2804e338882)))) (q (q (q (w 0x38de00b8db09c6b 0x1ce271cc29d075d 0x262239cc01706c2 0x184c320498987ae) (w 0x38f61738c429c77 0x2abe1bc8aaf048d 0x1744621867b104d 0x35e422a84249c7f)) (q (w 0x36c2bb8b1319ba 0x384a720c551025a 0xb0c0b48e1382a6 0x7fc7024e43878e) (w 0x391e28389369c8b 0x20d2085c10b04cd 0x175c2d7426785ce 0x392e30b86c89c93))) (q (q (w 0x24da726c38b1c4d 0x1ec4574e4f874a 0x232c2c78b5c915f 0x1a3c6c24b5d90f2) (w 0x33a2728c3f114e6 0x33a63418c63150a 0x362c3648637075d 0x1a241b186a30f8e)) (q (w 0x1b4424885869ca7 0x2a4e36b8a929cab 0x274e28389d3048d 0xeba708c3711c21) (w 0x185c31e4e57905e 0x141c1bc8d049cb3 0x19cc33d832b074a 0x12741418cfa9a0b)))))) (q (q (q (q (q (w 0xe8c4904cfb86f2 0x1964878cbf00ca 0x2ee2487cd97072d 0xbfc21b80170b32) (w 0x2c341e64599899e 0x271c15b83709243 0x47400543998732 0x141c3f14bb98246)) (q (w 0x27bc18881d111ea 0x32fe1338bb91066 0x215272dca850b7d 0x3442a4819b197e) (w 0x105a72ec55110ba 0x307c0164e5f87a6 0x398e4f986409cc3 0x5e265fc19b197d))) (q (q (w 0x5e614287e313de 0x23d44ff8e4713dd 0x156c216853d02f2 0x99c65f8bb90ac2) (w 0x520bcc2e70336 0x18743f080bf06ba 0x319457d8bb11326 0xfd428b8689095a)) (q (w 0x324442840158dfa 0x218400a8189031e 0x21741338bb91c7a 0x34449a886502f2) (w 0x41437640159cba 0x5600a8854850b 0x234c4388e4109c5 0x105265fc4ad135a)))) (q (q (q (w 0x3132720c49707c2 0x2154068885706fa 0x6546484015802a 0xe4c69f4c4d8226) (w 0x2c7c4c9888d072a 0x145c43083f119ee 0x38f42a886fd031e 0x5e41338bb910ba)) (q (w 0x21943448c4d10a2 0x12b4627893510be 0x27bc4ef4015802a 0x2ee419083a50a0e) (w 0x39407b800b03fe 0x21b45dc4015802a 0xb9c714417986fa 0x35140e883a084cf))) (q (q (w 0x2c0ff83270642 0x21b40bc826701ca 0x54173885706fa 0x21246c8401590aa) (w 0x5e63e489ad1002 0x99e4328e4d10bd 0x54436c32f10a9 0x24d631285be802b)) (q (w 0x305c34985611155 0x21941c589590da2 0xf546c248ab8336 0x277e2b08e5492b3) (w 0x213a58fcbdb10c1 0x2e44274c4d831a 0x2ce03080b2989f 0x91a54bc60f152d))))) (q (q (q (q (w 0x281c1234d3f8c02 0x9fc1c58c55156a 0xc4255ac2350472 0x207a62ac0ed13de) (w 0x76455a4e298f1a 0x38f64178e58956b 0x30a690cd210f99 0x92c31e4e47829e)) (q (w 0x395663585829c9b 0x28da059c2c50165 0x39762a7847b07e2 0x105c3a083ef18c1) (w 0x2d2c1e98479194e 0x20043ef84cf0aee 0x1f143e488851196 0x27ac6c58bbe8e83))) (q (q (w 0x24b449587b70392 0x330c3ad83d7099e 0x154428a874118ae 0x163c0c784ad19ee) (w 0x1d062f28d228393 0x3186296853d0859 0x3022455c53f1155 0x3026106884f10ea)) (q (w 0x20a2502ca050275 0x14fc43d4d23892e 0x29fe1fa8a7e90f7 0x26b440088490d9d) (w 0x155c30d84e30f92 0x6cc1cc46cf87e2 0x17d41ef85ae8733 0x133c17b85a09ccb)))) (q (q (q (w 0x399e46588790ec6 0xb8c2ab8da518b5 0x1edc0e5859710e2 0x133c496892b0f8a) (w 0x163c34484ad1cce 0x1cc651459781ba 0x36941f780bd0832 0x24ae428820d09ce)) (q (w 0x316e180859b172d 0x1f343e286fb110e 0x24ac6b64e6986c6 0xf4c1eb8e6910e2) (w 0x275c35485130b2e 0xd8c256885101ba 0x432495c689002a 0x3834457814b0052))) (q (q (w 0x39ae495807b0342 0x35e4736cd6d1985 0x1aa449685130396 0x22bc42880dd13ae) (w 0x399c3e287fd168a 0x1a2400a8363095a 0x39b2457c1010b1e 0x4146bc8e690a26)) (q (w 0x383442880dd13ae 0x22bc1e983d707aa 0x1a2400a84ad1cd6 0x3464014800a915f) (w 0x1ec0d08e0d0296 0x155c01a8d169a33 0x1f1409c887109ce 0x253a706c4ad0e42)))))))) (q (q (q (q (q (q (q (w 0x3834491888718b6 0x3744eb86a90a26 0x12b468c885118b7 0x8c268cc68906c6) (w 0x310c49982ed1c46 0x346408082011c7e 0xbcc457886105ba 0x1764457c85f002a)) (q (w 0x34661ca8e569887 0xc046ea81cb0fba 0x1e1442187c10df6 0x21444958c5a9c7f) (w 0x541b184ad066e 0x38fa495c5d90d12 0x104a62dc4cf129e 0x155c2718e3f87de))) (q (q (w 0xf5c7348d79084a 0x1aa42898c5b07a6 0x214406e89d7020a 0xd8c256892b066e) (w 0x5425185d90d12 0x522621c85f1886 0x6b44bb8e57821a 0x186431e4e6780f6)) (q (w 0x1f746bc829d084a 0x1bec40c81cb038e 0x41441e88390ede 0x219462186da8c33) (w 0xa7472c4c43874e 0x24241f984e29cb3 0xb8472c87dd19a6 0x165c70643f385fa)))) (q (q (q (w 0x12b434486a9129e 0x36946b645978a26 0x1aa62568e0d10e2 0x133c4968c9b0f6d) (w 0x155c1f88bcc9937 0x1aa644286a89adb 0x212c48486fb19ad 0x346c3678249053a)) (q (w 0x12b41c885071abe 0x275c289851b06c6 0x1f041718bfc8d9f 0x8e432785ae97fb) (w 0x175403981db07ce 0x38360c5884e8c9f 0x39ae14982d314c6 0x104c03489330811))) (q (q (w 0x158421683df1876 0x193c5dc85830ab6 0x275c286819b0946 0x1b6c2ea8e6710a2) (w 0x310c1d3801509be 0xf9c2d7464f90ca 0x2a499c5d703b6 0x8ac61d4e6d82a2)) (q (w 0x158421683df1cca 0x128c0cd85830ab6 0x14342eb83a70db6 0x193c19b885113ae) (w 0x8ae00a88651886 0x76c1f38e611265 0x1c9c4a0845a8c9f 0x310e3b2876d110a))))) (q (q (q (q (w 0x2e5a730c6791319 0xf4c2ee84cf139a 0x4e24e6c5ab0b52 0x5c008894f0e42) (w 0x394c2ab875a9cdf 0x228c3c2883d1afe 0x394e3b289230df6 0x1ff43738017129d)) (q (w 0x13842ab85b51bf6 0x39ce1ca8cf29ce3 0x6840ae81551ca9 0x8ac1d386dc9ceb) (w 0x25a44d588708457 0x1ba236ec5170aa2 0x25a401d88371a92 0x145c1b184ad0dfa))) (q (q (w 0x34f4374c3630dba 0x2a0e541800a9357 0x1c7c46588851a9d 0x724027813d0e42) (w 0x12b467b820d0a2a 0x3742a88cb7020a 0x2e1c0e4c18f002a 0x39de1b883c69a9f)) (q (w 0x5ce721817302d1 0x6dc4bbc9770219 0x215c0db8c4910ba 0x8ac106809310ba) (w 0x390e30a89088127 0x1fcc0dc85d1163d 0x7ec41b822f0462 0xd641df83710d46)))) (q (q (q (w 0x177c4f4850d02e6 0x1cc431864f10be 0x384c0b541739772 0xdc258fc2c3077e) (w 0x31be63783c703f6 0x31840c1846f0829 0x2c7c709857b0afe 0x8463782c3077e)) (q (w 0x2ee403981730052 0x214406e86d7073e 0x12b442b88b90d12 0xa6049822b002a) (w 0x24e28d85131211 0x8ac014833310ad 0x1584052402990ba 0xf1c0c0817d059e))) (q (q (w 0x331449b83711c22 0x215c19981b3073e 0x2194014885d0456 0x21bc1ac8ae28053) (w 0x212446d81738d4a 0x1f144d680dd110e 0x21c453e82d10312 0x1a242a886d91762)) (q (w 0x215c2b4820d095a 0x5408088650a2e 0x5ca1dfc0290456 0x1edc4a088a31076) (w 0x12b464880d1099a 0x154416881ab0d12 0x219428b85690db2 0xa410688db10a2)))))) (q (q (q (q (q (w 0x5ce1df822b10ae 0xe441ac81891941 0x21bc16886a515f6 0x15a436c86890aa2) (w 0x1f843db88a310ae 0x13344a0883b1196 0x12b4432851701ba 0xa4115801502e6)) (q (w 0x5ce6b485ec8053 0x1a24642863513d1 0x1f842b88517095a 0x13343db88cb1146) (w 0x8ae2a88517095a 0xefe0c684850af1 0x26b44008849158d 0x399c42e457b8f92))) (q (q (w 0x215c3748851066e 0x38322bfc01510ca 0x2ee465b8e6b0fe2 0x5ee2a4810102f6) (w 0xcac5eb85fd0a0d 0x209c6ec867b045a 0x21841f786830402 0x39a41eb8cc309c6)) (q (w 0x24ac0828c5b07a6 0x146c3448595115e 0x156c21685d90a26 0x305c2a4817b0ac2) (w 0x66c4eb850d0946 0x541b180dd095a 0x8a41108320845b 0x17d47078bd70a0e)))) (q (q (q (w 0x8b442f83df1cca 0x156c2b0842d02f6 0x66c2ec84a3182e 0xd8c06e89d70a1a) (w 0x71c1f9417b802a 0x1dbc73486fb1032 0x2a6c2cb883d1072 0x3741b184ad0bbe)) (q (w 0x275c289851b0d12 0x20c444386a88443 0xbf42ee82e3172e 0x88442f8c431266) (w 0xd8c0808bb9001a 0x144c28d868901ba 0x882114c01513ae 0x2a6c30c876f1cde))) (q (q (w 0x1a2406e83630bbe 0x8864eb85130a36 0xcaa116c66d1399 0x80467483f3874a) (w 0x7b453f86e68b2f 0x1b3c6b6832b1bf6 0x8b42cb88610c1e 0x39bc16f866505c6)) (q (w 0x310c18082fd0372 0x275c34480dd06c6 0x217c43184ad002a 0x27340ed800a8bdb) (w 0x164c2cb840505de 0x175c344868318c6 0x7b45e28a728c33 0x1994116832b1ce2))))) (q (q (q (q (w 0xc0417e81b905be 0x218430786cf1ca6 0x17b408181050c32 0x12b434480dd06c6) (w 0x544eb85130a36 0x88442f85d710c6 0x540bd88630452 0x15fc432802910ba)) (q (w 0x215c2bf8d3d10ae 0x27220bdc865002a 0x8861d3820d11b6 0x23342b8422985a2) (w 0x25dc624422d899a 0x83446d885d036e 0xcf22bfc851074e 0x6ac2428c910202))) (q (q (w 0x88406882cf109e 0x83446d85510456 0x218c2bf8851074e 0x5ec43280290452) (w 0x15c430686568443 0x1a242a88c850d42 0x232c3f089411076 0x37426687b71146)) (q (w 0x8a642e8517095a 0x219411481b31b05 0x8840bd802905a2 0xccc1cc4229802a) (w 0x2172014c17b0052 0x8a443180290456 0x219400a822101ba 0x5ee5e187b68053)))) (q (q (q (w 0x37425685511a9d 0x3302110c18f002a 0x19ec2e2422987ea 0x384032800a867b) (w 0x44c0ca8c911a62 0xe9c36f85d900cb 0x89c03243999cce 0x331449b8ad9078e)) (q (w 0x215c089819f073e 0x397a113c0290732 0x143429984c90e1e 0x36c400b84ce8733) (w 0x15fe49188cb05fe 0x1332113c22710a1 0x17b646584cf12b2 0x89a30cc3d51311))) (q (q (w 0x10b2113c851066e 0x18cc36f46579c5a 0x1d5c67b8d808d53 0x1b3e25683610756) (w 0x215c36a855110b9 0x1cb472386e48dd3 0x1bec657805d0e02 0x133c5f187c106b6)) (q (w 0xf541eb8db8915f 0x4dc09c818b115e 0x22be06e85ed0e42 0x19943308c9b18b5) (w 0x236e1718619119b 0x10943a985e11cb1 0x1bec65786f10dce 0x2f8c3e0836106b6))))))) (q (q (q (q (q (q (w 0x40c30cc619099e 0x236c2f688af102a 0xa434d820d095a 0x4e2457c01501ba) (w 0x41439087c51c2a 0x12b445785ed1257 0x89c37480dd0d36 0x155c3688863002a)) (q (w 0x2566014885d0aaa 0x1740e687350e01 0x4dc09c818b0022 0x133400187948e03) (w 0x1c84465857f099e 0xbf450083610e02 0x1c0606e8c43095a 0x2b445dc8a210301))) (q (q (w 0x18b41ef83e70722 0x218415c84171122 0xfbc4278c63094a 0x4e4273818b009e) (w 0x1ca444288a3026e 0x66c43187c10f6e 0x361c26647358bae 0x1cd4448c4cf0f2b)) (q (w 0x83425687010cc2 0x1ba42a480dd0d36 0x155c3688015044e 0x217c014885d0aaa) (w 0xb14501470192b2 0x129415c89d30c02 0x66c106884f10ea 0x25de02a8da28e6b)))) (q (q (q (w 0x62c158813d0766 0x1bec50081b90e6a 0x2f8c3e0835906c2 0x280239ac0dd099e) (w 0x1ce606e82fd0e72 0x1ce43b689410f29 0x15fc3c287210e6a 0x37434d820d095a)) (q (w 0x218c00a86e90a92 0x21742aa85570da2 0x4044ac885f0052 0x1cd611387010206) (w 0x22422cbc6830b2d 0x16d43fe87959196 0x19942cb88610c1e 0x404270873505be))) (q (q (w 0x37434d84ad0e02 0x1b444318015044e 0xa442e85550aae 0x24aa380c95910be) (w 0x155c2aa87010f2a 0xa406e869b095a 0x3712380c015044e 0x12b426784cd07ae)) (q (w 0x256614e86428e6b 0x369a380c5510e01 0x361c29186150f52 0xc042438b289313) (w 0x362c1d583ad0f4a 0x2624211868f0d96 0x21246ea84cf07aa 0x62c37d88cb1032))))) (q (q (q (q (w 0x1f343e287c9135a 0x12b44388a7d196e 0x5406e80290d36 0x17b440a8618875b) (w 0x35e46d745ed91b6 0x12b426784cd07ae 0xea4320461981ba 0x206417e8bcb19ea)) (q (w 0x1ef437d88851146 0x107c30c87c10f6e 0x40c08285ed0c2a 0xa434d80dd075a) (w 0x9f230cc4ad002a 0x362c22f81f7053a 0x37542718cc30eaa 0x1bb437d89850e76))) (q (q (w 0xf5c42588450dca 0x198417088cd0d8e 0x17b420f86150c32 0xa434d820d095a) (w 0x414081801501ba 0x362c3d141f7875a 0x1bb42668dd50b32 0x138a13ec4cf07ae)) (q (w 0x9f43b2888507f2 0x13341eb8d790f42 0x40c06e84ad099e 0x1b2a13ec68f020a) (w 0x228c6ea8caf1b46 0x9f43e087b70df6 0x1a3c082810301ba 0xfe60c5848684fb)))) (q (q (q (w 0xa7430b893b12a6 0x227a22fc7551b16 0x117c6ea81c70bc6 0xf5c6bc86ed0f6a) (w 0x9f433282e1119a 0x4140fb84230842 0x37425683ad0206 0xd845db41f7802a)) (q (w 0x10dc6c389890c2a 0x26b44658849099e 0x21c453e8c430f8a 0x364213ec0dd095a) (w 0x318c430891d1ce6 0x251c45184e307de 0xd841ad87b7110a 0x12b439c82fd099e))) (q (q (w 0x217c00a80dd041a 0x215c368886303ee 0x1c04014885d0daa 0xeb611381050206) (w 0x318c6c383f110c1 0x138c26784cd07de 0x1d943b688851282 0x108e42f80dd095a)) (q (w 0x29cc1f887951085 0x19842cb8861130e 0x40421183ad05be 0x37434d84ad04fa) (w 0x218c0fb885f002a 0x217436a88570da2 0x9f611387010052 0x29cc3068d1310c1)))))) (q (q (q (q (q (w 0x36b21d6c68f18da 0x62c42785d710ea 0x4141f78dd1027a 0x116c27183d30206) (w 0x1ca44658985099e 0xeb44258843108a 0x7dc42f827d0842 0x1b54368885710c6)) (q (w 0xa410684ad10ba 0x1c0400a822701ba 0x32bc6e2857284fb 0x1f0446586fb0fc2) (w 0x108e0c780dd0e6a 0x187c22dc29b1275 0xd6c0dc87551812 0x375417e8a011b16))) (q (q (w 0x366a22fc5d901ba 0x1c9c4698a1907de 0x117c3b2876d110a 0x17640e488610402) (w 0x13341e983d70dda 0x40c34d84ad099e 0xa465b8423020a 0x1c0413e80dd031e)) (q (w 0x28620e4c015044e 0x232c44287e11bea 0x32dc21181c90f6e 0x37413e818f0e02) (w 0xec20e4c015044e 0x1e3443c859f05ea 0x92442588430bde 0xcac1c88507129a)))) (q (q (q (w 0x88443086830402 0xf5c6bc85d91016 0xb7c33288cd07aa 0x32dc08081050392) (w 0xa434d84ad10c6 0x374380827d031e 0x1d520e4c015044e 0x1bb41ad859b12b2)) (q (w 0x32bc17e8a01099e 0x1bec46588191baa 0x15dc3f587e10fca 0x374256842308f6) (w 0x108e0828103031e 0x15a41d386a90391 0x18543a741c984fa 0xdac2cd87710c76))) (q (q (w 0xbf45008df304a2 0xe44650445f81ba 0x213c167845f129a 0x32dc0c4818d0ade) (w 0x232c40c8849099e 0x1f143e489ad0df6 0x21c428a850f0f9a 0x9f41c280dd14fa)) (q (w 0x12b400a8701044e 0x215c36988630d36 0x289a22fc0290392 0xb0c47b8e1119da) (w 0xe7c0cc83c7126e 0x117c08085998666 0xa40e48857070a 0x3740c78cb68393))))) (q (q (q (q (w 0x213c1678a0c88bf 0x26522cdc189031a 0x4d42bb801308f6 0x4d4199859a826b) (w 0x1ca446587df099e 0x143c3e687c5110a 0x29f443188710a2a 0x117c42b86d3070a)) (q (w 0x106a09ac4ad01ba 0x15dc02783ef08f2 0x22143f0813d1432 0x1f043db88cb0e52) (w 0x19ec0fd832a8b37 0x169c28388c10cda 0x13341e9850d1c1e 0x17542f9859b099e))) (q (q (w 0x245c20d45d5895a 0x15dc02784790bae 0x1ca444287e1027a 0x12b43e087b71196) (w 0x40c6e845ed81ba 0x175c2094619820a 0x138c2bb83ef08f2 0x1c7c39488850fd6)) (q (w 0x217c2568619027a 0x175436f46a987a6 0x15a406e83a7031e 0x175609a810110be) (w 0x175442b83850b31 0x9f40e481350202 0xa400a82270e02 0xa429f8be0826b)))) (q (q (q (w 0x21742a48851026a 0x89e1bc8cac8393 0x21720e4c5510391 0x2e6c44b427d8a76) (w 0x21440d0827d10f6 0x15ec431427d90ba 0x19416e85d910c2 0x384075810d0016)) (q (w 0x21c419b8195149e 0x21442ca801505e6 0x65462441c98392 0x219a16ec101066e) (w 0x329c1148611118e 0x166625685150a1e 0x72642882dd0391 0x217c19b85d700c9))) (q (q (w 0x115a032c8510392 0x41409b8a0915fa 0x213c457818b0562 0x305c2c38863094a) (w 0x12b42a485570aaa 0x19406e81350d36 0x66c014853f002a 0x33ec49241c990ba)) (q (w 0x305c2ad85d9085a 0xb760cd853f13be 0x72416e81f710c5 0x217403281350052) (w 0x11ec45f86c68393 0x108c33088db0c2a 0x32dc08284ad19ee 0x7de06e818f0aa2)))))))))) (q (q (q (q (w 0x19ec1768935048d 0xb7634185070656 0xb7428685fb0ca5 0x88426688610402) (w 0x7dc43185d90b36 0x12b42a88cb70202 0x37409a80290d36 0x1940e4818f002a)) (q (w 0xcac4998bb88393 0xde4335850703f6 0x1b0c68186bb071a 0x15842ad842d0bfe) (w 0x72442f813510f6 0x7de42e80290a7e 0x232c4a78e370601 0xed43c282219246))) (q (q (w 0x1756373872e8847 0x17fc1ef8dfd0d75 0x133c28a86a88ca7 0x37425685ed099a) (w 0x117e42f845f031e 0x117a2f6c50d170d 0x1940e481f70aa2 0xe1435f4015802a)) (q (w 0xf420e4c69300cb 0x5442b83330332 0x29e2014c029026a 0x4dc50487211b0e) (w 0x29b438f8136826b 0x1afa0fbc10507ea 0x1ff445943d186f2 0x18ec4f9857688bf)))) (q (w 0x1c064d684e28d53 0x26ea397c8e10999 0x143426386c30bba 0x1e566f9836a8e73) (w 0x2d743b1868f0451 0x12b44388bcd0f8a 0x7a18b1e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,8412530502476195242009),(2,387322213545590788),(10,92914571714625),(12,8117414157133347471493),(18,8117454704923626340485),(20,11342110805),(27,118211191816324),(28,103374078441400680801665031),(50,1153060609606779073),(64,30528992813375150933442568),(73,37782363340203724858834988),(82,113260906021007),(85,139105066926284),(86,4612235513113841639501),(89,779215655006249095),(91,8892267488468502978700),(96,12544200348019135275027),(97,130869245464505973024653331),(103,9335137996363531780241),(122,7859141737249454194841),(131,2028481148843450010019420191252486),(133,8191345248616261517459),(134,10268893316),(135,127008022667411),(146,14429642884),(154,20604981268843046361022295175438974996),(171,9224227824150620029075),(185,33853944789819433645621292),(188,1544796801508032550),(189,1535779155819012118),(228,1153060607593504961),(238,101167217877125),(247,127008492937429),(251,33249260460512247917215751),(254,7305698876042572267655),(263,8539926918379562255679575762018345),(266,84626615338611193600483348),(272,8458012418423302845925057982775302),(274,1035925232752582793),(275,633901773527669423097234325652),(276,31133160660864922755940356),(277,4612194978517433884692),(278,29319919527918515348176916),(280,8560118009301034123397),(287,216057927548972),(295,7464233777429770628539699872514124),(298,210022760923230),(300,130870204740245898366582796),(307,99517144727652),(312,49183525075845407673409557432591499268),(314,886461785994385625646570528800),(318,140754467684376),(320,633901773084789919550507647136),(322,14942254526617757040644),(325,7220817623877866079342033702862884),(337,1387177408666705956),(346,33852284393686771224117264),(348,7674633757517434462344),(365,1080969475564830864),(366,8892375605646690926742),(370,2324523968508660645906),(400,104465954029718),(404,2892057),(414,9076870067983295602854),(418,4612100385331395133472),(419,208919893876828),(425,1108009767241474203),(426,37782695435645196773670965),(436,4501428928088392564768),(438,4575067281746565644332),(439,106115557138606),(440,12953559214),(444,16980091054),(447,139101174407332),(452,9445872477612233072813),(460,6896645735747787262997151829631058),(464,12953575596),(470,115460865143153310900641879),(479,12987016787981905371153),(484,1153027620096876720),(488,1153060609606779054),(502,56497321889531513163214907316200185938),(505,1107983376613425302),(507,1468220762757849127),(508,831924723608170158330090889241),(515,1085494518219399313),(529,136127071479149137956886385403760730062854),(530,224306412503116),(542,8560316187477793742984),(546,5192923330552536312854939442921660),(555,111225750706035704868872240),(557,33248928320056223494045713),(559,1873557925038694470),(563,9445818463007429746864),(590,77380587593332632860598448),(599,1085494518219407496),(613,12544200349122673803284),(616,13171389646529085603860),(629,135254360342735),(630,122060220711062),(632,968382783885197465),(633,123709488226454),(638,16980025497),(639,9445872482560639369376),(640,126035018123768025208995866),(641,138555311235258),(643,1564844),(645,9224385468831423414426),(655,3542193746401240399948),(658,12839492372788973043793),(669,1153060607928934560),(698,13614134027244725207072),(701,12655295179367144808542),(703,8458012418423302814398211323740166),(708,1153054010859307168),(712,218259904036963),(715,8855477612800535502998),(716,67792919952361192511308194057151463428),(717,6916876108343367536414079737602068),(718,34156213174253781957345348),(722,1603336998922854436),(737,1071984270166769830),(746,155582103339012),(758,66796730625443661275725844),(780,30226355566146061338861577),(784,33854018585804027250196524),(807,76171182104294251924881541),(809,9445872504003733717197),(811,549711875963765027323337949332),(820,1927607717301207090),(838,1711436585125773371),(851,1711436585126035516),(852,34156213174251582665654304),(853,14020088505352482988085),(871,32154296145428759739743264644879573253961833365524),(878,4612122915425703395350),(880,213856219611140),(881,999903581619536019),(882,216055242866692),(883,218254266122244),(884,1157564198831185984),(885,213858904293420),(886,222652312633348),(887,3318039),(888,224851335888900),(889,7748447747163028619411),(890,15385147558008749203476),(891,4612122914324513988628),(892,29319845718413225780183072),(893,3547445),(894,4612122915425703477313),(895,885524789128048197636),(896,1932095923027591238),(897,3318025),(898,3350793),(900,4501501003276764282912),(901,3350799),(902,2398355975300804935697),(903,16175022289),(904,3547409),(905,124825649438156246720233486),(906,108099036648620036),(907,14430126215),(908,8892330557004556943505),(909,1715933587817988144),(910,3350807),(913,3449113),(915,3514649),(916,3547417),(917,3186971),(918,3219739),(919,27808430166953311500271636),(920,3318043),(922,6896269358449164832930028966830100),(923,3252517),(924,59155838735741774290433435736448770069),(926,3252519),(928,37783101318059662709833774),(931,3449129),(932,3481897),(934,3547433),(935,213861052039244),(936,216060075294796),(937,217707194990636),(938,222105241501740),(939,224854020571180),(940,220458121805900),(941,222657145061452),(942,124826092304153396034289690),(943,4132476041012858945552),(945,1878068121400131634),(947,1873533183275270176),(948,31131979875570177766735876),(951,14056905428455328612372),(959,1842007436194955310),(960,12953395335),(966,3547457),(967,3219805),(969,3252549),(970,115464074673949705756975148),(971,3318085),(974,3252551),(975,3318087),(976,18278974280324070277005075244021596164),(978,3318097),(979,217709342736460),(980,3318109),(981,1040435979876663446),(982,69521167673649961417113753),(985,107605761626495690282967060),(988,1535789602723168304),(989,3579082729299831734292),(991,2793769),(993,2810153),(995,14020088513050473570349),(997,34155954856778657585217574),(999,1031448572636463213),(1000,15385039458423552778281),(1002,1085494518890045575),(1003,869282699281612948),(1004,1139534415078260870),(1006,762589200042650530362150666244),(1009,1107989974287294614),(1011,10330415389651463372805),(1012,762589200042650530363560067078),(1014,68915560935102388437680265),(1016,7674638256168252850309),(1017,3449189),(1018,3481957),(1021,33249260523574189116170278),(1023,3449191),(1024,3481959),(1028,33853944789819434383802372),(1030,33854018585810625662386222),(1031,11843372695856515293204),(1032,33854018585804027585839148),(1035,34156213174254881468710950),(1036,3481969),(1037,828750302635278469),(1038,1661881595122647120),(1040,1860053722890649650),(1041,4612194980714644938793),(1042,1044962122311188646),(1043,1044962122311188649),(1044,77380587633869427754893516),(1045,77380587588826834210037908),(1046,14021056788617746849869),(1047,210014908588079),(1049,999900284091367574),(1050,6789217068525546537093),(1055,3137877),(1056,34156139337704901708029969),(1062,10805051408),(1075,12618036870511105556559),(1076,1139548160517644476),(1077,1139548160517644349),(1078,12416524340),(1079,210015110283326),(1080,1540282755446382614),(1081,779213455983067284),(1082,9194242064),(1083,210013029818430),(1084,3416421),(1086,1265563178176659478),(1087,28412966809682178847457288),(1088,11363577188362316300313),(1089,106115020243097),(1090,3383639),(1091,3416445),(1092,37782916796576829731733536),(1093,37783433354953239219109920),(1094,37783433323428041827393568),(1095,1071984270166614182),(1096,841836706956646873289265365012),(1097,2810137),(1098,1265563178176757782),(1100,15101321420),(1101,1540282755446104086),(1102,138003474981012),(1103,1391671665264181284),(1104,1531274456680013844),(1105,3383679),(1106,3137917),(1107,6936791021115222950025),(1108,117112082432133),(1109,1139543211976859772),(1110,37783433377478385121067088),(1112,869295893421146248),(1114,4612194985664729186352),(1115,2810197),(1116,10805313600),(1117,2793793),(1118,277332120254960645426268086335),(1120,1139540462862188716),(1121,1445688469291827220),(1122,210013029539887),(1124,227057339318366),(1125,3416405),(1127,1062975421309026473),(1128,3579082729299630407712),(1129,3514721),(1130,2629941),(1131,968378385838784662),(1132,139104395829441),(1133,16783329074123484081550304634537672710),(1134,210015110414430),(1135,3449173),(1137,14094852763866106617878),(1138,120960574963917),(1139,210015110414398),(1140,1873533183140954144),(1141,122060220317831),(1142,3137857),(1143,37783101291024319976439840),(1144,4501500985682430394400),(1145,855768601864618126),(1146,1112492474403037332),(1147,106115355779241),(1148,120960574922900),(1149,999883789940473998),(1150,1153054010859290784),(1151,61151627840759840220177419432091844640),(1152,210014103650355),(1153,1724940787072729168),(1154,3023207),(1155,84122639433780),(1156,3320765255823988736044),(1157,103366442524819),(1158,118210855846020),(1159,108210593448664832395436090),(1160,846777897163571333),(1161,9445602263833815285905),(1162,140754468692149),(1163,1540340480276619346),(1164,139103053660364),(1165,1932097572764778528),(1166,1720437186975481918),(1167,139102516822164),(1168,77380144655278989490208928),(1169,3416373),(1170,1153060609002676412),(1171,1535760461839237140),(1172,25692699239112873404039188),(1173,15348082927575582801927),(1174,30528992889958886600376340),(1175,16980353230),(1176,120960574849171),(1177,129757741392005),(1178,74357830281905344559308966),(1180,139102516609205),(1181,4058707070319363227680),(1182,1391648023012311072),(1183,4612194981816908349520),(1184,3514709),(1185,1108003719122149526),(1186,1153060607593250925),(1187,3383655),(1188,210013231210558),(1189,116010826121366),(1190,210013029646387),(1191,15384967400829514850324),(1192,1153045213625295008),(1193,4169459608299785142320),(1194,4612194985665198800944),(1195,7231862348606625349765),(1197,131407076188334),(1198,11843233067774922489876),(1199,77380587593332631719485609),(1200,968375086901149846),(1201,9445872508951535780027),(1202,279804976653788186213557207060),(1203,14295867540),(1204,208915598639164),(1205,4612235516961863745596),(1206,7121289990348647751840),(1207,3121473),(1208,4612122919274463871008),(1209,1531274456545517588),(1210,279804976653788186214161260582),(1211,160951247312184444520258150406),(1212,1153060609606459485),(1213,67707742001203571661652110),(1214,1044961022799683748),(1215,1540284404713799750),(1216,1535780805086429254),(1217,1387154318989631508),(1218,3449175),(1219,36876406926329292692013126),(1221,2140029502323630850052),(1222,76171182117838041390874820),(1223,623994324093810174514053849224),(1224,139101174407189),(1225,37783433305411993916112928),(1226,3689754181594427990020),(1227,101167217803412),(1228,16980336855),(1229,1126021967399051474),(1230,9335097462319832735940),(1231,13134545706772720951337),(1232,4501442454832206561312),(1233,4612122919274463854624),(1234,1107986675550830740),(1235,1126026915603955899),(1236,911193993843313759391144534064),(1237,4612122915425703436341),(1238,3514711),(1239,103366241058964),(1240,10920927384338698674214),(1241,12013912236),(1242,1711436585461653596),(1243,1531278304836354068),(1244,1387199398496583700),(1245,13134568224770857803817),(1246,9445818439364708278432),(1247,19647332235247982129446932),(1248,1445724208050831420),(1249,37783433354935644281241632),(1250,14020088513050473668653),(1251,1153027619828400288),(1252,140750441873584),(1253,12987016787982039646225),(1255,5192923324204900820964112870932630),(1256,633901471333153050184327233708),(1257,999894786331902102),(1258,10330361346455935041553),(1259,4612100396326712680473),(1260,15385147574503101579341),(1261,9076653869361047896214),(1262,1747442840008957956),(1264,1950085029682266120),(1265,990895284665188492),(1266,11678351515),(1267,125906430894253),(1268,37783433354950489835978772),(1269,37480832969667857997201452),(1270,9445872497403912134830),(1271,12685058222),(1272,37782916774043986845630496),(1274,34156139337732942207516704),(1275,1261083214357930004),(1276,2531609),(1277,89464680070542517336350758),(1278,37783433354935644885319712),(1279,828761849185280148),(1280,11363577184513824161817),(1281,8707709976289488437393),(1282,19647332181193240051105800),(1283,9335097462319832473764),(1284,27808430166941764950343700),(1285,1265558230038773780),(1287,1878051627853299732),(1288,1265562078530912276),(1289,14508622630536774728974344),(1290,1540340480477945938),(1291,1265559329550417942),(1292,1540284404713824326),(1293,846825343151766330858523050071),(1294,15975263202941212065817),(1295,288265014660677676),(1296,13826097307),(1297,2629913),(1298,1445673074249875476),(1300,222657614962764),(1301,945823066384058867567972327468),(1302,16020111946448387969286152),(1303,1085495068914893005),(1304,990895282853150867),(1305,7674638263316085088398),(1306,1711436584052031539),(1307,29319919505397767626555414),(1308,72845455256526777146785932),(1309,125908847075461),(1310,945853788350218387),(1311,1745043),(1312,14295416979),(1313,101165808427141),(1314,990912327162527892),(1315,217709812637772),(1316,14020088513050473963612),(1317,999903581149773966),(1318,1108007568553975958),(1320,11806208974137992675345),(1321,1724940787072729136),(1322,4501514521223411515440),(1323,4501514520122959978537),(1324,1013422079700615318),(1325,1013430876867526816),(1326,120960573808661),(1327,1715922041267961924),(1328,32644723813277031559643172),(1329,19647258394216945212899348),(1330,3136320334185749331972),(1331,76472970819332340091977876),(1332,1020100375804530819952653279273),(1333,1612349146651058246),(1334,15237506057473788264470),(1335,15385147566807594008612),(1336,7674638264415596716168),(1337,1720442135448969310),(1338,1616859344019447902),(1339,1607853794636169276),(1341,633901773084911518939671339176),(1342,3468402264857574031380),(1344,37480832969669508069965873),(1345,9076694401757962453124),(1346,131957435981998),(1347,4095641104608263618604),(1348,1071984270167023791),(1349,1080994217999302821),(1350,4612194981816907989030),(1351,1607847196761096240),(1352,1612350795918647366),(1353,1085491218207932576),(1354,1657386792527913008),(1355,1612356294147891270),(1356,1153045214363574432),(1357,14020088513050473963580),(1358,9076870067985174544455),(1359,7748727293939270622022410609287190),(1360,1107989974287269911),(1361,127005942497455),(1362,1153060609606820028),(1363,139102516822197),(1364,1126004373065261234),(1365,846777897163235461),(1366,945860547512266535685331861575),(1367,9335043388884110278804),(1368,9445872513900143747260),(1369,77380587377133459514589332),(1370,76473118411300978417803400),(1371,8449626707038779580580),(1372,8191210148874247389329),(1373,936845490254913671),(1374,8449437547608159715461),(1375,1108016912322150575),(1376,1612349146651205670),(1377,1040435979876712623),(1378,1040435979876737174),(1379,115465624470698664615796830),(1380,9445602261634188050582),(1381,72846082459336082153635976),(1382,8117414159882596286597),(1383,13577312605488040771629),(1385,106115355779217),(1386,4169428086951623770150),(1387,1139534415078768788),(1388,139101174472878),(1389,9076870068535266418886),(1390,77380587570812985120686244),(1391,1612406877454213221),(1392,125355601207437),(1394,1837530776884428881),(1395,1139540462862303411),(1396,13134644792563942072388),(1397,13577312605488041033805),(1398,1130538760830238870),(1399,1126004373065261237),(1400,130568157919433757775233056),(1401,1026918033095172228),(1402,11806425149670160670752),(1403,4575211414528975290444),(1404,15101255815),(1405,12987070831177568526368),(1406,3023129),(1407,14429888659),(1408,80274080735364),(1409,106115355779088),(1410,936862535100989575),(1411,869298094323663008),(1412,37480722248671019093557292),(1413,139102516822221),(1414,132504104681649),(1415,436899197338763296),(1416,29319919473846178935898120),(1417,1585320401255964704),(1418,6004321182253853368238137487466502),(1419,1153060605445120093),(1420,990909030104211589),(1421,106115490029732),(1422,633901773896658352168154661036),(1424,119861197504711),(1425,14967038156),(1426,1108003719927660694),(1427,16980304085),(1429,936845490254913669),(1430,8043699247229109936261),(1431,1107991623957389462),(1432,12987016787981436035104),(1433,12987070831176964505632),(1434,1711436585461653564),(1435,118211393142934),(1436,1711436584052031547),(1437,13429788193594314162225),(1438,72845455265533976401526924),(1439,3099395315889243996164),(1440,3099395315889445421062),(1441,14295769269),(1442,1612345298024325127),(1443,10330559509787811454981),(1444,562163585951735069095566423387526620299268),(1445,108211847827261846859669536),(1446,1459212464192790532),(1447,901309813685691789857815560200),(1448,1603340847884836932),(1449,1513271053555212304),(1450,2515249074903823188992562502352900),(1451,990909030104211590),(1452,1153027620096901280),(1453,1715907196182986784),(1455,130857387729111),(1456,990910129817288852),(1457,14094897806459651350560),(1458,127557309087877),(1459,9076838520244573429910),(1460,10920927381589449711621),(1461,1391629878721429524),(1462,1265537886321950728),(1463,14094897793815267631136),(1464,210019539697758),(1465,1108003718585270438),(1466,210014103388219),(1467,8892262985418631422092),(1468,33853944789827131569438764),(1469,1153045214430617760),(1470,1139515171947372722),(1471,1819489987478298665),(1472,9076883579334148505775),(1473,114361021644945),(1474,959382182505652371),(1475,29319919527918515347783700),(1476,115154353777909426801123369),(1477,37783101291041914310328352),(1478,8117490733720645304465),(1479,959367887847833774),(1480,131957436063918),(1481,1612345298024800335),(1482,11806208974138261053457),(1483,14020088513050138124341),(1484,1153045214564835488),(1485,140752589545632),(1486,4612194984565821636688),(1487,4612194984565821653040),(1488,828761847977156741),(1489,9335178533710866424028),(1490,1139534415078654100),(1491,9445872513900143747292),(1492,188573626908734),(1493,1914091971422060592),(1494,968380033495408788),(1495,77380144830940816776732848),(1496,29319919527919614859411478),(1497,84122438541444),(1498,34156213124709237045723168),(1500,1237124),(1501,9335178527112722612397),(1502,9335178522162772713645),(1503,8376914969170095947767647966838828),(1504,8892375604550803300525),(1507,104465953898535),(1508,12544200348022960726041),(1511,4501514520123564343376),(1512,125908847091925),(1513,125908847075538),(1514,1035925232349929606),(1516,1031425481885761669),(1517,1603340847884836900),(1518,4612194980714980483113),(1519,120960574963845),(1522,1153054010859307228),(1523,14765695109),(1524,9076870068535266394319),(1525,8301967182757513920662),(1526,1013431976714305617),(1527,1013430876867518624),(1528,720660063086346373),(1529,125908377288852),(1530,70126147096801536703266948),(1531,139104060448961),(1532,869295893421129864),(1533,9445872513899807908013),(1534,1535760461839106067),(1535,30528992813381748808515604),(1536,36875853429412795251048468),(1537,11806353092076256960529),(1538,1950087779065298964),(1539,828750302635278471),(1541,1616845598379098182),(1542,139102651064525),(1543,12987016787982039588881),(1544,139102651064473),(1545,1085495067438252168),(1546,1013431976714674336),(1547,9445818456959444811936),(1548,125908847075476),(1549,1031445275242569881),(1550,120960574455955),(1551,138554573168781),(1552,125908376780947),(1553,1040457421158686884),(1554,1013430876397756576),(1555,1878034033519509524),(1556,123709957996749),(1557,1135039063399170237),(1558,13577312605486631624745),(1559,15680241429891399680048),(1560,4058720597062372016160),(1561,7674768869354546274440),(1562,8892253978219376681096),(1563,1107983376009314367),(1564,1108007568822427798),(1565,1085495068646211720),(1566,125908376821907),(1567,968378385436033174),(1568,1139534415078768836),(1569,93393209305904744159690772),(1570,968375085223190663),(1571,1108010315252285590),(1572,828755250907390102),(1573,810740302977540228),(1574,79171347030041),(1575,7674638256168051474448),(1576,96718677692073663508422681),(1577,959381083127947397),(1578,828761848916770969),(1579,12618036870511105581135),(1580,1040435979876712614),(1582,4612172460519766794272),(1583,887308094182588581),(1584,15101305038),(1586,4612181467719021535264),(1587,1842018980395655174),(1588,123709689569486),(1589,15101280465),(1590,210014103625815),(1592,1468229559052197894),(1593,72846082459332233862955144),(1594,7121298999747529801873),(1595,10330361346455935025169),(1596,7932928701997742473351),(1597,950360688592978068),(1598,9335097462319832539309),(1599,125908511531156),(1600,1720497661390233703),(1601,14093875484396838723671),(1602,1720443784515035223),(1603,12544348973408069525524),(1604,1031445275242807444),(1605,1153060609002840217),(1606,1153060607592603709),(1607,131957302001805),(1609,1585320401323090000),(1610,76473265944737115373273236),(1611,1139548160517742780),(1612,945892588104166460805685567520),(1614,137451705696443),(1615,1585381974309847072),(1617,80273543823400),(1618,1139516820744937641),(1619,1837521980522930254),(1620,140754468642997),(1621,72544293960510362747142292),(1624,10920936384940078211079),(1625,1153045214430232721),(1626,1265563178176782358),(1627,28412966877236173258014740),(1628,520002634225213878103191411466286770733060),(1629,693271812246240726328182636550),(1630,12617996332616565071891),(1631,129660873245405478073344021),(1633,465523393665058907057361380230751223595012),(1634,106114214838422),(1635,1657386790648406055),(1636,126041880375618785197236244),(1637,36876406926330942429200416),(1638,14020088513049064382509),(1639,8302034716959037333646),(1640,3763487110841554223108),(1641,3505273228957730586668),(1642,1715907196317302832),(1643,11363577188362718978073),(1644,123709689569425),(1645,1022438075987951764),(1646,1585320401457225760),(1647,10268876934),(1648,123323420545420914286247968),(1649,191870819483724),(1650,37480131907821365780660300),(1651,2271852729299684337512623165022254),(1653,7383678546518012167724833513504809),(1655,9482765994899931922624),(1656,8892402627796626940069),(1657,2140029502325107515398),(1659,29319808824936074953621524),(1660,1720435537305329726),(1662,1612349146650796070),(1663,14899929235),(1664,11363649242107862130708),(1665,1153060608667254963),(1666,626472017192121411445562982548),(1667,1107985025880760470),(1668,9445800424966601416864),(1669,8707908163811694452869),(1670,1031423832416788613),(1671,120960574496901),(1672,1022421581635739802),(1674,1085498367583608998),(1675,3763541157889266212870),(1676,14094753691269427855407),(1677,1720443784716410942),(1678,1860055373164896318),(1679,1085497267938148548),(1680,1544748417559986184),(1681,633901773896658352168423358673),(1682,6247229773136280542346897200160788),(1683,10920688686960707051537),(1684,6937173413731375992848760355668055),(1685,13577366650333441073200),(1686,71335183677961894102401192),(1687,15385134050510213890067),(1689,1107983376008601623),(1690,1842007985816510510),(1691,990895282853200005),(1692,1391648023146627120),(1693,31131795439656287464644612),(1694,4612122914324849532953),(1695,1139541013222080686),(1696,108862792409223),(1697,11806353092076257017881),(1698,1112492474403037348),(1699,49183525093181706600914153766786318340),(1700,3136185196506557620230),(1701,279808000370424894123485380652),(1702,3813567642067318199992365231652444036218953734),(1704,2231305245182456455095984035463193),(1705,309518561313305554164793163820),(1706,4612194981816908169281),(1707,959372835851280534),(1708,11363649245956354228265),(1709,97020466425127798177136672),(1710,1724914395572043824),(1711,37783101291024319976538160),(1712,1062975421309026341),(1713,1567320846489067599),(1714,1720442134777831503),(1715,97926090784100854744162325),(1717,10920927390935567114248),(1718,4058747620859629395990),(1719,210014103412795),(1720,841827035181132523794230984708),(1721,1013431976714305681),(1722,139103590605013),(1723,123323420671532149682978848),(1724,1842020078028251140),(1725,1711436585125765173),(1726,7707625167041774001019491640000556),(1727,1720443784716410974),(1728,123323420617480157860151328),(1730,4575224926977527496780),(1732,9445746397716004733073),(1733,222105711403052),(1734,15385147574503235821645),(1735,1612380483202375750),(1736,14094924823110016024614),(1737,4575080794195117850668),(1738,15053052124237442752593),(1739,1612345298024652847),(1740,240187571441019947888413081617),(1742,115458788458643),(1743,10330568516986596392967),(1744,98538375230493961503506473),(1745,2398360480549229871108),(1746,1012738319093439253095324467204),(1748,15237452008780970213426),(1749,14094852772111974023247),(1750,8560302668982195986568),(1752,841829452995864751357164568580),(1753,25578865806535811389842816437918839366814194106372),(1754,131957435981967),(1755,1153045214430625937),(1757,1837520880608591948),(1758,14020088513049668362285),(1759,1085495069048881327),(1760,89471357796387604540751878),(1761,10920688686960572833809),(1763,98967322140813),(1764,30226355566146061338861572),(1765,115461750888668854173417566),(1766,10920747237604623458312),(1767,71335072983970160288530573),(1768,3689691126247949672454),(1769,855786744276238478),(1770,11363649248705133256724),(1771,14093735846417292222497),(1773,11658900736126696767535),(1774,1040435979675181206),(1775,1711436585125814331),(1776,2089311044680134223620899460161575),(1777,9076843046387410583687),(1778,14094442976987583791198),(1779,9076667380160198443158),(1780,402911437319930863709741623890105738510340),(1781,11363487112520941248532),(1782,15054263590886797008958),(1783,60487095108641117244522027164792856596),(1784,7305658333200229924999),(1785,210013029638203),(1786,12986944728737727963168),(1787,1783487578738401321),(1788,13429788191944442880044),(1789,1783494178157273166),(1791,1085497268072390852),(1792,76473302878739515617616004),(1793,108099036849946628),(1794,104465954029703),(1795,9335079445719279796372),(1796,9482765994899596116141),(1797,9445818460806795624559),(1798,79169199546393),(1803,114859316620739711664037924),(1804,1819489987679658030),(1805,1878099459092267090),(1806,1603338098971279396),(1807,5132068672287477190466749028532369),(1808,10330320810210796642311),(1809,132503634845865),(1810,9335043388883304874129),(1811,125906699329705),(1812,3023169),(1813,15237474528977861886031),(1815,6936816843473529828916664262123541),(1816,9445872506202152607909),(1817,8744801638765108428936),(1818,126035128804232467466305562),(1820,11806425149670295044143),(1821,13577312601638340788271),(1822,14094969864054763257903),(1823,127557309071431),(1824,1013422629388877957),(1825,34156249986663389503799340),(1826,104465954054279),(1828,1062975419295539364),(1829,1720442135448633391),(1830,13577312605488510509093),(1831,101166815191190),(1832,63473152097326167998838627066333200455),(1834,1013431976714780832),(1835,828750302635163780),(1837,609139043437913678974176051366),(1838,34155954870289456265691158),(1840,76171182117838040384241860),(1841,1589832798251384880),(1842,1085495068914720932),(1846,10402971780),(1849,19647369119723981820452870),(1850,1013431972352172181),(1851,7121298997547969659040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695507,get4 s2695507 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695507 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13943d1c101158d 0x1ed644289471146 0x19841718229130d 0x225e3e684e290f7) (w 0x15c2457c18d13a9 0x1f8410f87b30c72 0x232c3a686fb0fea 0x133409887c10f7a)) (q (w 0x22ce0e080dd1aa2 0xb2434a8b1d13d9 0x22fe1e68ad3057a 0x231e49188791bdd) (w 0xca4466c18d18ed 0x330a470c18d1396 0x2d1c28a8db1116e 0x3742568cf7170e))) (q (q (w 0x1a443bf8ae4916f 0x2474636857103e2 0x228c3f08d9114e6 0x13343db88cb128e) (w 0x1dfe3078551095a 0x24de16a84a71c15 0x21c24acc6651259 0xb846fb49899a42)) (q (w 0x1d3437d821f1402 0x27561ac8300939b 0x244c1e7837315a5 0x1eca4efc39f0346) (w 0x1f043de86fb0fea 0x21e42ee87b293e7 0x1f343e286c30df6 0x12b453e84e50a1a)))) (q (q (q (w 0x133c65c87b2941b 0x1bec46588791092 0x1f144d6805700a6 0x12b427289890f9a) (w 0x1b9c3b94a2781ba 0x95c17083d706d6 0xc0450084cf0f66 0x210c37d88cb10f2)) (q (w 0xdae0e080dd1096 0x4c43a68637043d 0x2e1c45987c113e6 0x4c60e080dd099a) (w 0x18ec3308a1d103d 0x1cd430a847b0d8e 0x289c0e080dd13e6 0x1cac0a747738aa2))) (q (q (w 0x30c3c882fd0686 0x133c6d883db05c6 0x1f1402b80531196 0x310c28a850f0f9a) (w 0x12b453e84e51312 0x3702061c0dd0aa2 0x1cf42b78661179e 0x1bec4e6813d1402)) (q (w 0x53e06e87290e9a 0xd643e686fb0601 0x1cae0e08a0d10e2 0x22ce1808c8d0f65) (w 0x2c4c029847b16a9 0x4ec5d885771662 0x1f3439480db095a 0x154443888850fbe))))) (q (q (q (q (w 0x293e31185c2943b 0xb7253ccaa9048d 0x11c44e94a7f840e 0x9840f24ac78c5e) (w 0x2b46311865884c3 0x1a54216870f161a 0x188c3284ae38d26 0x2a58ec42d0e1e)) (q (w 0x38421e8b1f880a 0x91a21ec13f01d6 0x2b8c5fd4b29813e 0x169c2d483df18be) (w 0x2b8e2e485930be6 0x169c01186b302d9 0xa3c4bd46b38b56 0x2a961c28aa4851f))) (q (q (w 0x2d625aac33510a1 0x206c0054b5d833e 0xc84192820905de 0xe7c0898bb78d06) (w 0x3ac3594bc390c2 0x6ac5e146b387ce 0x5025e1cb5510a2 0x38042d54bc580ce)) (q (w 0x78c2d54bcb8b4e 0x119c2164bcd87ce 0x169c3498b0d07be 0x17cc55889630ce6) (w 0xf9c0ed8c2288cf 0x2ac63f0857092c7 0x2f5e5aa8b5d10a1 0x25fc14982251351)))) (q (q (q (w 0xc842bd83c712da 0x183c2d88113073e 0x267c1e987b51026 0x214c2d885db10be) (w 0x1ed43f781ab0052 0x133a112c4ad10c6 0xfd46a484cd020e 0x15ec62b897f09ca)) (q (w 0x1ed43db88510226 0x21441128595095a 0x218c5aa86d510ba 0x228c6c841078da6) (w 0x13f442a4225928e 0x1ba442881070af7 0x2b22083cbc317ae 0x41a4b6c19f0226))) (q (q (w 0xa44294107870a 0x2b2634a8c9c9353 0xf325aac3b7161a 0x2d545e1c39f0332) (w 0x23845648b0297af 0x334444b4ac98aa2 0x1f6c02c8d63139a 0x40c6bc8b030dce)) (q (w 0x15245068153020a 0x125c1eb816b0b0e 0x181c26684cf089e 0x2fdc2ee8d0913e6) (w 0x12b4564885d0a7e 0x165443180dd0d36 0x2c5c3d946078382 0x248c4658879099a)))))) (q (q (q (q (q (w 0xedc1e086068fb7 0xf065eb81071786 0x2172141c2831511 0x27b4303cac90a7e) (w 0x172406e83b70506 0x225e72d85c0876f 0x6641e6839d062a 0x217c2e48593076e)) (q (w 0x1a0c5eb88630782 0x2d621dbc861020e 0x26a41db83c18332 0x27361968854876f) (w 0x122c21649ed876e 0x3440cc8ab2962f 0x4041cf8ac49567 0x29ec0c4850d1412))) (q (q (w 0xa0608384ad0502 0x31f41d081990795 0xa0614085c90b26 0xdfc0f383890791) (w 0x27b455982808713 0x8341db885510c2 0x32941d08c588503 0x214c19c82e70402)) (q (w 0x21841db88550502 0x345c4c04281870a 0x17746e586150e6a 0x143428a850f0ee6) (w 0x414081813106d6 0x37434d885f144e 0x81c53c4131895a 0x170219cc6830656)))) (q (q (q (w 0xc4c4478247051e 0x1ab419c828f85da 0xdae2c986831a5a 0x280427186611559) (w 0x1edc37d88851146 0x6e41e984cf0f82 0xdac3008a070b4e 0x17242c980c30202)) (q (w 0x1a0c26f81310b2a 0x3742568861041a 0x4c6374885d10aa 0x21c216848f1705) (w 0x5a40b6815502a2 0xf14196813086d7 0x1b4c43181070772 0xf1a098c2810daa))) (q (q (w 0x3740cc839f1592 0x1b4c431810710aa 0x2c1a1dbc6d510ba 0xf1642781a31606) (w 0xf1434a839b15dd 0xf264c883c591c2 0x218c3748131076e 0x41c36a885d0da6)) (q (w 0x4c64d483850502 0xf345aa8ac910c5 0xa0642a80dd073e 0x1a541d08b030799) (w 0x143436186bf0c02 0x262453e885f00b2 0x1dce42a80dd141a 0x2d544318607139d))))) (q (q (q (q (w 0x1dcc080839f079a 0x66406e828110ba 0xa0608388550782 0x1641f78dad109d) (w 0xf4c09c84e7009e 0x1f6c49687210f8a 0x176c42f858f0382 0x37410685b1095a)) (q (w 0x17fc58b44e790aa 0x14fc5fb81c90b0e 0x117a273c4e70393 0x72442f445f8fb6) (w 0x183c27384e108be 0xe7c1e68b5510c6 0xa042a4855110ba 0x37425681990782))) (q (q (w 0x119a0e4c10710aa 0x22e41e542818ba6 0x77c43183a1078a 0xdfc10683890502) (w 0xb9c48881071566 0x22e45ac4281865a 0x72419682810aa2 0x289c06141c99352)) (q (w 0xf5c37885988187 0x12b42c781c1125a 0x15fc3ff8cfc8503 0x1b1c0f68843108a) (w 0x19ac33b86870656 0x22dc2b7863a86ff 0x3741408721102a 0x1b1c0a7884a8713)))) (q (q (q (w 0x133c17a86610c32 0xe2446582210afe 0xa041bf86c10bba 0x30c08081050206) (w 0x1dfc1dc850d0a2a 0x218c30784ad076e 0x41c42a80dd0da6 0x72436a885d0dd2)) (q (w 0x26a2061c9a90262 0x1ba408380c30792 0x1b5442e86d310c6 0x30e1c281310392) (w 0xc02083c3a11241 0x1434508413193f2 0x7261fe8a4e829f 0x2b42110c3df1339))) (q (q (w 0x30c42b4281891a 0x10b41fe84448187 0x29821bfc6930d62 0x16f40f682930b1a) (w 0x188c0e483fd0502 0xdfc35f8533085a 0x2c72140c9250bba 0x249414086c30a66)) (q (w 0xa0642a81c10d06 0x91a1bfc5070671 0x2e0436183898bf6 0xede35f86730d2a) (w 0xa062e6828110bd 0x234c4bf8df50e69 0x1d943b688851282 0x70406e8301196e))))))) (q (q (q (q (q (q (w 0xee60c78551095a 0x36cc271854917c9 0xf5428683b910ba 0x133c26683d307ae) (w 0x1db444287271282 0x12b406e83010eca 0x30c2e685b10d36 0x44c53f43c18382)) (q (w 0x29c21e2c379071a 0xf1442843c98582 0xd642e688550782 0x24ea140c28110be) (w 0x2dfc6c587550c3e 0x1cd426783d70dda 0xd6c2cd81050206 0xee40c78cb706c2))) (q (q (w 0xf062a884ad01ba 0xc4c12386950671 0x44c28382dd040e 0x1b4442e83c110a2) (w 0x2eda189c0c310be 0xc4c08981950a0e 0x1b4442e83c110a2 0x10b2189c0c310be)) (q (w 0x5a40b68155011a 0x17b21e5c92f0673 0x974427816d0322 0x12343118655059a) (w 0x12b42fd81950796 0x3342222c0c30aa2 0x14344688bb10076 0x974427816d0322)))) (q (q (q (w 0x12343118655059a 0x35c0ca83cb08a6 0x16c4256844501be 0x17341e088510aa2) (w 0x170212ec5fb0186 0x4342028209188e 0x97421e80eb19be 0x214426286830626)) (q (w 0x217c368885d0782 0x2eca12ec0c30b9a 0x10f60a8831380e2 0xf14140825d10a9) (w 0x217c42e83c110a2 0x30c14086d110aa 0x188c5f4425d8b9a 0xf0664e82468503))) (q (q (w 0xf1606e818f170d 0xe44388e030999 0x1fdc3a688851282 0x15441e287f90fde) (w 0x202c6f74445895a 0xb8c37d87f51b4a 0x133439787c10f7a 0x163c49683d507ae)) (q (w 0x117e06e84ad0382 0x1454287822912fd 0x12b43f78445110a 0x1942222c0d701be) (w 0xe438a44678c4e 0xf5c17188850e92 0x24b460087650ed6 0x154425683010e56))))) (q (q (q (q (w 0x138606183b90382 0x1f7c3e488011695 0x1b9c5a48cc30f4e 0xf5c49644e7895a) (w 0x40c28a84e70386 0x32dc67b8b87020a 0x25320e1c58f095a 0x1f146a644e791da)) (q (w 0x24b467b81050a2a 0x63c65b83c50fb6 0x70406184ad01ba 0x27ac5ed457f8b1e) (w 0x1cbc3b5850f0fea 0xd6c13882e305fe 0x24b41ea83d706c2 0x2f6a138c58f0382))) (q (q (w 0x1cbc3fa850d128a 0x138418086610ed6 0x1ff45a2886704e2 0x1f6c39587450f8a) (w 0x163c0e0869b095a 0x13862a880c30afe 0x380c01d8c0b1689 0x58428388f28b33)) (q (w 0x1dc04d80b5010a 0x16645d88191109e 0x1b0c299870f085a 0x2f6c2ee8113032a) (w 0x138406f84450e72 0x1544492857f10a2 0x70431980c3095a 0x2dfc53044e18b1e)))) (q (q (q (w 0xd6c17186ed0ed2 0x1bec1808deb1402 0x1b0c2ee8bdb0ff2 0xf5c34d845f0a1a) (w 0x1f1401c858f125a 0x30c3ed87450382 0x322c428445f895a 0x2174319845f0aff)) (q (w 0x15fe06e857e88bf 0x117e270885d08be 0x1da43768b7f0ff5 0xd6c0828103150e) (w 0xee465b8cf706c2 0xf541eb8551031e 0x163c25681c1125a 0x133428789ea89c3))) (q (q (w 0x248c46588790f66 0x219c01d82710e8a 0x24b41ea869b12fe 0xd842c784ad0382) (w 0xb8c37042718186 0x200417f8807168a 0x1f143e486fb118e 0x176e2c781c10f9a)) (q (w 0x35ac1da819100b5 0x329c4f58a810e0a 0x30043978bdb0d1e 0xb8c3a487f50f0a) (w 0xc0438a876b1246 0x25fc43382710076 0xf541eb869b0bb6 0x163c25681c1125a)))))) (q (q (q (q (q (w 0x27aa02dc0c309c2 0x1ecc1ad8a871ada 0x1bec43c83011bd6 0x29f43e687c50a1e) (w 0x24b41ea805b10e2 0x704061869b095a 0x53202dc5510b1e 0x1ec41c982718e5a)) (q (w 0x122434785011292 0x21242b88b930ebe 0x26b40c888010fbe 0x2ec43e287c9110a) (w 0x16641ea84c710e2 0x37c06b8445133e 0x21742a8805b01ba 0x18cc06184ad0da2))) (q (q (w 0xf22244c58f0382 0x15c4427847900ee 0x22145d887df0322 0x267c0ca8871098e) (w 0x11142cc885106f2 0x154402d83b901be 0x70431980c3095a 0x2f1a02dc3590b1e)) (q (w 0x2cec12482190a0e 0x4046bc880b19d6 0x62460b43b98382 0xee443881370a92) (w 0xe9c34d812b067e 0xf541eb80c30c66 0x2f6c2c784ad125a 0x143413e88550382)))) (q (q (q (w 0x1fd43938941099a 0x1dac3b688850e92 0x70425683010eca 0x117c02d885d06b2) (w 0x217c12e88610912 0x16c42e857f10aa 0x217c42a848908be 0x196a02dc25d10c2)) (q (w 0x1c3c69685a904b6 0x1b0c35e85330ce6 0x16a212ec5d30be6 0x10b21dccd2d04b6) (w 0x151c299870f08ce 0xde46968673174e 0x174c2f9825d071a 0x14cc360425d80b6))) (q (q (w 0x141c1ab44458d26 0xb340b0867b048e 0x2e405a83b90582 0x2144427809b00ee) (w 0xf1421681890322 0x14343578547170e 0x1b4442e85d310aa 0xee62f984450e1e)) (q (w 0x133c30688c90f6d 0x169c2d483d319e2 0x1b0433986871a5a 0x17cc222870f0772) (w 0xcfc55043b98ba6 0xe9c095818f196e 0x19540aa870e88bf 0x9fc143828911e6))))) (q (q (q (q (w 0x2144089832b08cf 0x19b433d850708be 0xee41c683791a5a 0x15442e985f3095a) (w 0xee6368885d0186 0x2c18a80670099 0x11d42388151030a 0x514678887308da)) (q (w 0x34b42d486b30796 0x1c3c0ca81130ba6 0x195222fc5f3088a 0x91c313848984fe) (w 0x1386283832b1552 0x12c701817b0731 0x12b4105802f00ce 0x20fc1cc417b90a2))) (q (q (w 0xe66306895b0d9a 0x213c1f688bb1805 0x195467882cd0b5e 0x10f447d43ed8be6) (w 0xfb423a84710732 0x9040bd832b0722 0x1b042a3842d09c2 0x19b4339867b0b26)) (q (w 0x12b4222870f08be 0x3442a885d30be6 0x21440ca811301be 0x1b4442e83b901ba) (w 0x34120bdc0c310aa 0x34b4283866d08ce 0x5ec35b838d06f2 0x3744288113032a)))) (q (q (q (w 0x174c2f983b901a2 0x214c02d825d10aa 0x5ee1f7887e80b7 0x312a12ec5070309) (w 0x1fa21ccc16d0032 0x375c5c343b99bd6 0x13343db88a30aa2 0xcc37f43ed895a)) (q (w 0x6443a689fb043e 0x70427188d10f9a 0x139221ec2ad0aa2 0xf401d89b10f86) (w 0x1544156843d19a2 0xc041f6872e88bf 0x12b426687c10df6 0x119e24780b487db))) (q (q (w 0x18f2270c50716cd 0x1a1c52a4501902a 0x14ce36186bf0bba 0x6ec01d86fb0fd1) (w 0xfb43dd8a7d0f82 0x15fe2a884ad099a 0x11ec30a881d0c81 0x117e2a882ad08be)) (q (w 0x1b0c3ed85dd0a01 0x176e5478bda8b33 0x17b624585610b01 0xa3a303c5070f55) (w 0xa3e30385070cf6 0x31c0aa8b2d01fd 0x181412f826b02d6 0x185468b40c7832e)))))))) (q (q (q (q (q (q (q (w 0x20644bf80390c82 0x1d943b588850e92 0xab44b283010ade 0xe4c14546518382) (w 0x22145df87f518ae 0x21ec17f87650ed6 0x176c1eb81f10bc6 0x163c307892d0ff6)) (q (w 0x14542a882ad095a 0xa2e0e083ed0a1e 0x212c0f6874d13f5 0x196e33b8de5064e) (w 0x1abe02c818b1425 0xf5c5b487bf099d 0x232c49588da8d63 0x155c25684cd0e5e))) (q (q (w 0x21e42d246b78aaa 0x1adc22b8d85102a 0x30c34d85570aaa 0xbfc1718de88b4b) (w 0x1f2235bc7430eca 0x2b9427286151756 0x12b46338d49194e 0x1bfe287855101ba)) (q (w 0x1c163a287c50071 0x21143a689850071 0x185c72140399096 0x197401c86c70e2b) (w 0x1f442d0836106b6 0x143c37f870510f2 0xab425684c70a2a 0x1d5201cc5510382)))) (q (q (q (w 0x7c42f187a105c2 0x1fec2ed86ed1a92 0x117c21e860f07ea 0x37c25685510072) (w 0xab40e080dd01ae 0x10f634a8d3e8073 0x298c08281030845 0x141c1e04423895a)) (q (w 0x362a1e0c6c10c02 0x2d1c6d1445f8eb6 0x1ca43c682ad0766 0x4140298988898f) (w 0x37ac1ca87e88dff 0xfd43e5472b875e 0x362c5d4472d83e6 0x12b46a486ed09ca))) (q (q (w 0x154406e80d701be 0x212448082fa8e6b 0x6ec3e689ad0df6 0x12b46a4873509ca) (w 0x284a39cc55101ba 0x133c6d88619037e 0x40c1b084c70f82 0x1bfc65b84230a2a)) (q (w 0x1544256818f078a 0x37e461743c5855a 0x2e1c4038ae50fca 0x1bac3ab86cf19ee) (w 0x1a6c25683950756 0x30c1ad83610aa2 0x210c2b78a0e8c33 0x183c48e89531276))))) (q (q (q (q (w 0x329c5c346cf855a 0x18641d587570c2a 0x18663ab8d808757 0x154425683610755) (w 0xeae06183950726 0x30b431e84351611 0x386430b87348ee7 0xd8406b80df0dda)) (q (w 0x15dc6bc8d948e6b 0x234c09b8b470ae6 0x1dfe3c3878b0e46 0x329a3d0c0530275) (w 0x14346bc85330c2a 0x32dc2568b870d62 0x15443bf83b506b2 0x14ce06182ad031e))) (q (q (w 0xed43768dcd1b15 0x1d2c082812f0766 0x35406d8a1d0f16 0xab434d818f197e) (w 0x1b0a3ddc5510186 0x10f61bc86bf087a 0x1bec40c8deb0ee5 0x1dce15687c10f7a)) (q (w 0x1efe2ab85551122 0x281a1f9c20707e5 0x3862300c6011c62 0x14fc21e47c3853a) (w 0x1f2e3088d4a8f93 0x248c4a788671a49 0xed43c18785110a 0x11423edc4ad19ee)))) (q (q (q (w 0xf7c2a3849b010e 0xbe46a347ef8bfe 0xd6c38a85988fef 0x143c328835906c2) (w 0x7041f6850d0a2a 0x166606182ad095a 0x180421e828f09c1 0x2b1a147c6830b26)) (q (w 0x6e42de8a070c52 0x143449783ed07fa 0x137c0ca8113051e 0x30c1d385690dbe) (w 0x214434185c90b26 0x16c42cc885f078a 0xe9c2b486df10c6 0x315c12743c58186))) (q (q (w 0x1f6c44288190ade 0x145428787650ed6 0xe541d5857f0772 0x183c145872d0d9e) (w 0x12b42a883c510c2 0x30c43182ad0d36 0x5b40638c968517 0x181c32d838d010a)) (q (w 0x14fc2d28a270202 0x70406182ad098a 0x1abc42781a50d06 0x21741d38851067e) (w 0x214c15681c10516 0x30c42a805b10c6 0x39d4135816a818f 0x105404f857d13a6)))))) (q (q (q (q (q (w 0x101410483d3009a 0x27cc66f84cf00ce 0x6842ca85dd1956 0x2d416d43ab8226) (w 0x5ac136806702ee 0x10b41e5808d19be 0x6842be85610ab6 0x2d9c46042db8a7e)) (q (w 0x39521dcc6830a0e 0x19dc34983b905b6 0x640f483ab192e 0x6842ca885310aa) (w 0x368200cc53f0226 0x1cfc3c7879f1ac6 0x115c0fc84e30e76 0x2064382872f12ea))) (q (q (w 0x248c16f88850e92 0xee413787650ed6 0x1ad41c683790602 0x12b429f801906b2) (w 0x16c442e83a70d36 0x218c15681130382 0xa2c063812b04fa 0x16c42a88530186)) (q (w 0x2a2433b8abe8033 0x1a0c29f87c90d7e 0x5ac0a880fe818f 0x281c0f0826302da) (w 0x6e416f8a0081ff 0xf042d58a89157e 0x2ee43568c4307ce 0x3fc3038d2d0202)))) (q (q (q (w 0x214419f8683018e 0x17242c983a7098a 0x14fc1ac801910be 0x30c145885d0336) (w 0x31e02d885510a6 0x81c5c88c250c5d 0xb6e34185bd0b82 0x10142068cdf0285)) (q (w 0x4345e582db0757 0x31c095827d0d66 0x21741ac853f0336 0x16c42a88530516) (w 0x6442f85c90b26 0x3fe1c680fe818f 0x2ee4595828305ad 0x14fc25280ff0c0e))) (q (q (w 0x108c0c4818b109e 0xe9c2628851067e 0xa2c42e8863055a 0x16c42a88530186) (w 0x6442f85c90b26 0x1ad41cc40c7818e 0xeac66f85a70b56 0x164c08982db080a)) (q (w 0x3fe29f81a10b92 0xf9c0a180270b55 0x156c2c1428380e2 0x2f2c1ef840b085a) (w 0x44c16d83fd0506 0xa0e0d085c90b26 0x31c09580ff04f9 0x2154429828b10ba))))) (q (q (q (q (w 0x6600c885f00b6 0xc02063c4e7137d 0x40c3b286ed1c32 0x7c40f98a270f6a) (w 0xf5c156860f0ff6 0x704256858f125a 0xe9c428833f0b4a 0x215406182ad0382)) (q (w 0x3fe02d886310a6 0x2a446368d6f1bc1 0x4ac35b89471146 0x178c2f083d701fe) (w 0x1fec2ed892d03e6 0xab425681c10b1e 0x214c42a80c30516 0x218c00c88610c1e))) (q (q (w 0x12b43df40ff80b6 0x1dca095c0c30d36 0x228c2718c6d07e2 0x9f630787b7110a) (w 0x148c2f88a5318d9 0x362c37587a9100e 0x7c410e42db872a 0x1054403804f0dd6)) (q (w 0x138c31e83ef0be2 0x11e43a689851032 0x254c4258845108e 0xf4c21b82db123a) (w 0x4ac13e84cf099a 0x1a6c256836106b6 0xb6e30780c3055a 0x22144518e5109c5)))) (q (q (q (w 0x1e0c3b2872a8733 0x133c26684370732 0x12b4095872d04fa 0x183c06182ad0d36) (w 0x6443080ff05b6 0x218c42a88530516 0xc540a2401980b6 0x16f42388475030a)) (q (w 0xa3c49783fd0b82 0x17242c986830226 0x214406884df032a 0xe9c2b486df01ba) (w 0x214c00c803910be 0x30c42a805b10c6 0x1cb439a87388073 0x154401c88610c1e))) (q (q (w 0x16c4318853095a 0xe642a80190186 0x1d0c4428e2f10e1 0x44c0a1804f043e) (w 0x214406e80d1095a 0x44c32b40ff81ba 0x15242c184970916 0x6b406880ff0257)) (q (w 0x70407fc0dd10a2 0xa0c42f427d855a 0x16c431885304fa 0xe442e853f0186) (w 0x215400c80dd10a2 0x15245f68c2c84fb 0x1d0c3a68225103e 0xd841ad87f70ed2))))))) (q (q (q (q (q (q (w 0x2472141c60f055a 0x1cb43768d8b1aba 0x3fc0dd812b055a 0x6b413e88610506) (w 0x214401c885d0a7e 0x34406e80df01ae 0xab442a84ad0032 0x214c061805b10c6)) (q (w 0xe634183f28033 0x16e06685090985 0x228c491894d05f9 0x3361d787830f0a) (w 0xbb44d3805b06ad 0x35e1738d0c80b7 0x72206fc5d31cc9 0x1b4424e40ff8b9a))) (q (q (w 0x7263688c8a8257 0xa0213ec6831701 0x6cc54942818b9a 0xa2e06e8d488507) (w 0x3792147c0730c9d 0x65c1b542db8cee 0xdae01a8dd086af 0x42a059c1970165)) (q (w 0xde41e0410b81c2 0xeae1e98e3e8733 0xe221dcc1a11735 0xde435f86c30d2a) (w 0x123431386588713 0xf1611485b88783 0xcaa1e5ca15104d 0x621f6c66b0cee)))) (q (q (q (w 0x18ba1f9c0c3002a 0x7f420d85c308d2 0x80e2028203009a 0x1036387864d0889) (w 0xfbc09e889312fd 0x103420e8413009e 0xe242cd84cf07a6 0x143401c85cd0716)) (q (w 0x12b40e18b8710c2 0x63c2a883f305ce 0xeac46841c38186 0x12221d5c4ad0996) (w 0x141c12383ed0512 0x1b04339869518fa 0x111438783ab0a1a 0x174c2f983f30716))) (q (q (w 0x70c42f85d30b36 0x70e061818f0aa2 0x9fc1f68979170d 0x5440a98b83048e) (w 0x10b4247809b02fa 0x92448a81970fde 0xe441a0839506da 0xecc1da884f10be)) (q (w 0xab4470877f0a66 0x4040e188630dbe 0x1a6c428818f196e 0xfcc17983a7095a) (w 0x70e061885d0aa2 0x214a1d5c4fd07e5 0x30c1d581c3002a 0xfcc34d88aa8387))))) (q (q (q (q (w 0x8ec58a43ab8386 0x1e343a684c7076a 0x183c2ed440d855a 0x10341da85e304a2) (w 0x1036156878d098e 0x106e30a860f19a1 0xf546f68d8b159e 0x207c42584cf09c6)) (q (w 0x1cfc20687c10f9a 0x32dc0818d790dda 0x1bfc25682ad0d62 0x22645dc81868847) (w 0x214043815b0a0e 0x2c0318095016a 0x381c07284a501ee 0x108c0c4818b109e))) (q (q (w 0x16541d5886307e6 0x214406181c310a6 0x10343e084ce8847 0x1bb4212873f07aa) (w 0x1ac408181051af2 0x12b409a84ad055a 0x2d40ad8cce826b 0x2c5dc8063012a)) (q (w 0x381c07284a501ee 0x4d40c4818b109e 0x108c2a485570aaa 0xfcc061869b10a6) (w 0xeac43181c30ad2 0x30c00a859510a2 0x91c34a805a802b 0xe463e838b0a0e)))) (q (q (q (w 0x36c209ac2e70b26 0xed45a382570f72 0xab43c68729098e 0x4c509440d8c1e) (w 0x1f042678db1002e 0x4d2206c2ad081a 0x103443041358b92 0x32dc0808103026a)) (q (w 0x217c25684c509be 0x1bfc06183ab10c6 0x1a6c00a826710a6 0x274a211c85107e6) (w 0x160a22bc5071572 0x14fc25287ef1132 0x6240c5884f08d3 0x12b4081840c8913))) (q (q (w 0x117a0fbc60f03ee 0x18f41d9843504ae 0x1c9c40c878b185a 0x7dc09b8a630e4a) (w 0x15542ab82ad0c1e 0x4d45e68bb883ef 0x7dc43085930b92 0x99c42984890846)) (q (w 0x30c262869b09be 0xeac43181c307e6 0x13f400a885f10a2 0x202c2f7401587e6) (w 0x7de2028df08387 0xec2133c1bf05fd 0x62c50240c7818e 0x37cc1b643ab80b2)))))) (q (q (q (q (q (w 0x350c1d882950542 0x65c42743f3831e 0x1434394816d115e 0x10362728bb10f9a) (w 0x4143738d6b0ea5 0x217c570840d025e 0x1036429818f01a2 0x22bc2bb861b0ebd)) (q (w 0x145439487df1b96 0x1f34442850d0a1e 0x154425684e51762 0x87a211c0c3031e) (w 0x4bc08286ed16fe 0x137c09a88610846 0x1d2c06a80db098a 0x1e2c42483f30726))) (q (q (w 0x215434d8551197e 0x1eec43185f301ba 0x78c5dc80150186 0xfcc1c98395081a) (w 0x21241c589af0372 0x32fc42a878b0e96 0x214406d80dd01aa 0x5406884ad0d36)) (q (w 0x30e061855110a6 0x217406184fd0031 0x4d604d84668187 0x161a1f9c19b0b0d) (w 0x185c49d440d8926 0x540688e068847 0x161a22fc0190186 0x325a233c19b1132)))) (q (q (q (w 0x11a41f6808f0bfe 0xe2c5dc8507040a 0x54c00582470336 0x66c0b4816d02a2) (w 0x77c0f1838b0a7e 0x54068838b135e 0x5600c80c308be 0x66154829d0ead)) (q (w 0x170200ac0290029 0x122c6124029922e 0x19b433d83248187 0xcac1c886cc88bf) (w 0x17042e1867b0c1a 0x25fc27283ef0202 0x154434188851146 0x122633986be88d3))) (q (q (w 0x1af2245cd230839 0x13c20b86470c92 0x1fac3438729027a 0x127630685730e12) (w 0xe243228c9510b1 0x12761bc849d0a1a 0x1a0c1db89251231 0x131e1ee842c8987)) (q (w 0x16f424e8645088a 0x127642c83790502 0x40c02b8da31299 0x4f46cf82ff1bd6) (w 0x1ca437d8849026e 0xfbc4bf87cd135a 0x214c42f81c1093a 0xa041bc84c310aa))))) (q (q (q (q (w 0x63c341801504fa 0x17ec303449d8aa2 0x132e19f885910d2 0xfbc2658dbf06f1) (w 0x54272897f0202 0x81c61b44e18aa2 0x132c1ac83790762 0x1e3439481370202)) (q (w 0x19cc33d84e10f9a 0x1a0c1d38015093a 0x704602449d831e 0x33743af857689c3) (w 0x1c9c4698b63119a 0xbfc3b2876d1146 0x2154429885f0382 0x2ec408084ca89cf))) (q (q (w 0xedc140850d0ce6 0x5434185510986 0xec469981368987 0x19ec23487830e3e) (w 0xd641bc827d040e 0x1a0c0c783a70986 0x19cc1bc86c08987 0x170c2e086250c8a)) (q (w 0x3e40058209080a 0x1734341854501ce 0x173426188508997 0x197c25984e68987) (w 0x154426184e78cce 0x130e3198851031e 0x69409e8059109d 0x624180876d0e4e)))) (q (q (q (w 0x7041db88fd06b2 0x2154429885f0a6e 0x2144261885d10b2 0x130e00a85cd0d06) (w 0x216442884cb0939 0x542e686d110ba 0x63c2a884e70986 0x214426186d110ba)) (q (w 0x2d8c45e449d8c66 0x212c66e88770d8e 0x28b2261c65f0fd6 0x21e445944cb8382) (w 0x2162273c1c11246 0x225409b44fd802a 0x246a291c1010a13 0x25746a1453395ca))) (q (q (w 0x40c5b582fe8afb 0x2d8c515457f85c6 0x1fac6f582ff0cc2 0x1c7c39489231146) (w 0x15f22ccc1c10e42 0xd6c1b08b7f1b16 0x2dfc474459b8382 0x31c18083931246)) (q (w 0x367c02b86ed0b36 0x15fc2a88599027a 0x1bb22ccc18f0382 0x284c2cd805300ae) (w 0x15fc2cc82ad12ca 0x16662a8818f0382 0x362c70c893d1bd5 0x15fc2be86ed072a))))))))) (q (q (q (q (q (q (q (q (w 0x15c0298551031e 0x362c21187548afb 0x12d408185088847 0x108c1ad80cc8a13) (w 0x15f40dd86ed1b16 0x1424156805300ae 0x108a2bec18f0aa2 0x4da211c35b06c2)) (q (w 0x72c3ee459b90fa 0x138a2d2cdd50602 0x1e7c3ad8c7109f6 0x108e3e184228b73) (w 0x16e427d810509c9 0x248c66445b98eb6 0x17c66c583b08bdf 0x10943c285e10bdd))) (q (q (w 0x362c2aa85570766 0xab437686f10846 0x14c02b896506c2 0xab40e0857f1426) (w 0x14062f785008c03 0x214c2d8859910bd 0x181416b459990aa 0x12ec2288aa31706)) (q (w 0xf7458580870cfa 0xe9c0c485831132 0x213c30084a50a6e 0x21740e082ad0d5e) (w 0xcfc42c885f10c6 0x214c2cc83a7002a 0x7e224ec49d10aa 0x127442840338066)))) (q (q (q (w 0x37ac636861883f3 0x1ca449188a30fd6 0xe4c1ca87210e3e 0x15442be893b027a) (w 0x10b224ec2ad031e 0x1a544d3857d8972 0x2a242de824707fa 0x25f413282210d06)) (q (w 0x17242c983e30b4e 0x1664306849c8b33 0xf8c2d385f310c6 0x5442c85930b92) (w 0x2f2c0138ba4893b 0x164c2e483e312fa 0x124e24985828c03 0x216424e860110b9))) (q (q (w 0x215442981f9002a 0x398c2bb41f990a2 0x228c48082fe893b 0x18063f587df0df6) (w 0x186610484051a81 0x1643008937109d 0x189e0e08b110aee 0x2b64323c6250cb1)) (q (w 0xeda067c0cf05aa 0xc042b983590a1a 0x1c8439489230fd6 0x33c42746498d06) (w 0x189c23c8649119a 0x218c0e085510b9a 0xe7c16a84fe819f 0x33c0c4818d109e))))) (q (q (q (q (w 0x21544318ae310be 0x22fa067c85310a2 0x213c37d81a313aa 0x2c442bb80590fd6) (w 0x27da27fc85f0382 0x2643b680b90e4e 0xd6456c83bb0602 0x213c4ef81a3117e)) (q (w 0xe7c27f8479090a 0x154442f81c10c66 0x105c6da80b489ff 0x8c300857708f2) (w 0x2f2c30681b9003a 0x17241f1859912fa 0x16660d1859310aa 0x216427f88e1109e))) (q (q (w 0x21444298855002a 0x33e06786330aa2 0xf3427fc6951605 0xe7c2a283850d7e) (w 0x21640678189031a 0x26c2067c851002a 0x18dc30b873b0066 0x1804372874d0bde)) (q (w 0x14c02b87eb0fc2 0xce0e08b110aee 0x1f4442485e30f29 0x138c3e289ad0bde) (w 0x1e445728b4d0966 0x1b843788cd10ee2 0x5434d805300ae 0x17ba300c47b0a12)))) (q (q (q (w 0x4f450987210c72 0x217c0e080330c02 0x21642d885990a12 0x23844278855002a) (w 0x1b4c43188530dd2 0x21440fc8857019e 0x2c10481f68067 0x7de07c80e71772)) (q (w 0x213c70f84ff06ad 0x2c040fb4357870a 0x213c1ab80f901ce 0x5442c81f78a8a) (w 0x2f2c0138acc86af 0x15142e483e312fa 0x9c26e44ff8b26 0xe1427f8356804f))) (q (q (w 0x218c47080330312 0x216406786d30dd2 0x215c4298851002a 0x22642c2403383f2) (w 0x217436a88b90a76 0x177456e40cf90ae 0x217429b80ce86af 0xcc00a8859019f)) (q (w 0xafc1e6403383f2 0x1b020fcc3850712 0xafe30383790bf6 0x36da2cccc990aed) (w 0x66c6b94601894a 0xec43e183b28c4f 0x3e43ec46379b16 0x20c07c816c8c73)))))) (q (q (q (q (q (w 0x5c466c80b48c93 0x26c0c2417182aa 0x25f2327c5610c9b 0x15da328c5930b92) (w 0x108c2b98cdd0b72 0x218c4c288d308a6 0x17ec4228849085a 0x141c36580c70c0a)) (q (w 0xfb41c88857031e 0x1a1c10085b10202 0x228c54f46578d26 0x63c09b871f110a) (w 0x1afc2a8865710ae 0x80434184890d86 0x72c677885e8913 0x91c1378e190dda))) (q (q (w 0x1b0417f82fd1c12 0xcac1f682df05da 0x26e232bc8570d06 0x2341e5826d0cce) (w 0x11b4422842d130a 0x1a4c41385bf0d96 0x388c36086730d0e 0x1b7c2a885fb0b9e)) (q (w 0x195c1c885070746 0x1a0c0808103020a 0x130a1e5c4890402 0x139431984c38966) (w 0x195e42b86df0aa2 0x4dc38f8729110a 0x122442b818f0796 0xcc27e85b10a8a)))) (q (q (q (w 0x14bc2a0842c8797 0xcac1c880c689fb 0xbf416f86670a46 0x63c10086830aa2) (w 0xcc1e5835910ae 0x91c0cb82b88797 0xcac1768d0304d2 0xec40548391109e)) (q (w 0x11e42448359076a 0x15dc02781010a1a 0x63c09e81370ae6 0x804341855110ae) (w 0x173c26184688913 0x8042d886df0c66 0x215c0c7855110ae 0x1c9c46987850912))) (q (q (w 0x1d943b689230df6 0x215442e80330796 0x1a4c585842c8797 0x2c2c52c44898cea) (w 0xcac33d867d104e 0x1afc35d82690a0e 0x80434185ed0912 0x124405544c38a6e)) (q (w 0xb1c4af86bb0256 0x1a0c1db82dd04d2 0x5bc5f2412b8402 0x216429b812b11fa) (w 0x1cc245412b802a 0x2ee424483e512c6 0x4ac29b84c30bda 0x4ae2e8801510b2))))) (q (q (q (q (w 0x3e40058ca30405 0x30c2448c971956 0x14dc106819b1482 0x209c5ef8b1e82df) (w 0x80e33d867d05de 0x14dc101859702dd 0x12e41fe8c6882df 0x1cc5ef8419083a)) (q (w 0x14dc0b78bb907ca 0x5be368801510b2 0x2ee201cc03906f1 0x80c01c81230c72) (w 0x5442c816f0a6e 0xcc1e5812b0ba2 0x23dc2e882308257 0x33141918bb905da))) (q (q (w 0x8043418333073e 0xce019812b02df 0x286a095c2a91b15 0xe4430685c3111e) (w 0x11a432f88770d8e 0x228c44286830aa2 0x20c0cd81708407 0x8c670c85a482e3)) (q (w 0xb1e1d8812b0769 0x2e8a1dbc0130b41 0xf2e2fc8b0b0cea 0x18dc163823b1c31) (w 0xbf2234c6ed058f 0x19ec62c448b85c2 0xfbc30683910b8a 0x139427488e310ee)))) (q (q (q (w 0x130e34188851146 0x21dc3068a9d09c5 0xcc42845238d9a 0x14be0738a308067) (w 0xed22cbc0e70015 0x170e1b083010496 0x135a1e8c54507a1 0x173c1c4827d0cf2)) (q (w 0x954694427d8a8a 0x2dc433986770d0e 0x95634388851146 0x14dc60c80d11055) (w 0x23f22e2c03301a2 0x17162e285370336 0x336c2e884ab0051 0x1aec414844709b6))) (q (q (w 0x171442e40298a8a 0x17b610383888b8b 0x364099805308d1 0x171442c413381a6) (w 0x172c0144469802a 0x1a0c10082550406 0x89a014c8850aa2 0x21241d681970572)) (q (w 0x1d6c2dc8875135a 0xb1c427847908f6 0x15cc4e58cdd0aee 0xa40c787830fbe) (w 0x16c442b88630a8a 0x34413e820d0aa2 0x181a014c4690066 0x130c35f8101071a))))))) (q (q (q (q (q (q (w 0xf945dc422784aa 0xf4433a82db09b6 0x15444518227040e 0xa1409d42278a8a) (w 0x1e0c38f8133058e 0x63c11380d301b2 0x34442b886310a6 0x189468a8aa28267)) (q (w 0x4cc2a285ed0712 0x11a40198029067e 0x209a014c01510b2 0x1f6448f84050cf2) (w 0xa436f80d10ba2 0x48c4a541338066 0xcfc3ec8ad70412 0xa436f80d10266))) (q (q (w 0x4ce00a88590066 0xa409986d110b9 0xde432286c08267 0x19d433c89350b7e) (w 0x1a0c1008545123e 0x15a436f80d10b9e 0x350a113c01510b2 0x14c66842559b16)) (q (w 0x238c394845d0276 0x2214451865709d2 0x215c0c785510ad2 0x1f4c5a9852484fb) (w 0x15dc02986e10f5e 0x1f7c09d88af0ae6 0x5434d827d0e3e 0x15a436f86330aa2)))) (q (q (q (w 0x136a13ec857031e 0x19cc33a8281098e 0x17ec1c682bf088a 0x151434186070482) (w 0x16c4429827d0202 0x1b7c06980d901a2 0xcfc42c82270ad2 0x540148133044e)) (q (w 0x19d448f40298066 0x21641c285450d7e 0xa401980d1002a 0xf40e080808267) (w 0x322420d885f00a6 0x12ac33184db07a6 0x151427284e911c6 0x228c442801510b2))) (q (q (w 0x2bc38887ea807b 0x7dc4e582af090a 0x6640b6807d09fe 0xcc068812f025a) (w 0x217400a88590a8a 0x218c1c2816f10a6 0xaf404e829080fb 0x230421682070c52)) (q (w 0xe8427f8cab088a 0x6bc0b68087010a 0xf438f88af109e 0x15140b7885300fa) (w 0x1ba442e8863070a 0x4cc36a86d310b2 0x3640698029074e 0xa601980d1002a))))) (q (q (q (q (w 0x2152019c1050f41 0x12e44cd40298052 0x2dfa01ec5450d26 0x1f61da83b10726) (w 0x1554040c4b309c9 0x2be0148850813b 0x2d2097c1971c49 0x29741804133812a)) (q (w 0xe843d5416f8fa2 0x1a542fd810683ef 0x3562083c6bf0d86 0xb8c5a042279a72) (w 0x226c17e427d8602 0x1c8438f8923110a 0x6640834285826e 0x19f419141078a8a))) (q (q (w 0xe1408342918cde 0xae6333897e820f 0x26ea098c1310279 0x19d462042bf87a6) (w 0xeb602381848713 0x2eca14ac2950765 0x343c26b81430976 0x3bc2a28d0f021a)) (q (w 0xa561ca829487a3 0x25b2160c2c1048d 0x197c3da441b866a 0xffc20c444594e6) (w 0x356413e87d088d3 0x15c6bc427d8382 0x13fe02b87e6898f 0x149645188850b31)))) (q (q (q (w 0x138c272803b1a2d 0x16e607784dc8b33 0xf422e2c6790b59 0xcc44d243d1832a) (w 0x17b63078c6c8b97 0xf8c03d85d70839 0x36406986f08c53 0x41e36981068c6f)) (q (w 0x18e62eb83e3082d 0x2ad2322c2f517b5 0x228c22246578bae 0x1f9c0e583b6888b) (w 0x19662eb897c876f 0x19b422f82230655 0x14dc1e542238cf6 0x107402184128797))) (q (q (w 0x1ab6091832a8cb7 0x13a608283f509d1 0x29b225ac4b51979 0x370a358c10507ea) (w 0x2a2c18746b3855e 0x82435646b58d82 0x78c1f585ac8d5b 0x14c1fa887e8d6f)) (q (w 0xe4462c46cf820a 0x21a422386b48dc3 0x2a9c26e86750cfa 0x1ad62a280fb0716) (w 0x1332372c62315b5 0x37409b46e99306 0x12643188cf08dff 0x2e5a318c241084e)))))) (q (q (q (q (q (w 0x158424947118bba 0x1cae08d832a8927 0x31cc1a782cd048d 0xf24327809b02fe) (w 0x2aa21a7c1b50922 0x18fa248c66b0ce2 0x6946c4472d9c52 0x1cd6025832a8e5f)) (q (w 0xe0e2fd83830d85 0x1b54349852b00c9 0x14ae36a8aa480cb 0x216429b8b7b0911) (w 0x12260d986d50a56 0x3402295c87916a1 0x5442d4693913e 0x23a244c4890e73))) (q (q (w 0x860b581690042 0x10b4047c55d1731 0x19436a81b30a76 0x19ac57640658912) (w 0x4c26944898d76 0x1fac39480db027a 0x392229dc7e11196 0x3c09b455d87c6)) (q (w 0xd74669400f8276 0x1b7c36146bb86ca 0x210c10788448dab 0x163c6bf860f173e) (w 0xe7c46b420f8bbe 0x1a541b981568e77 0xdce288842482af 0x1334018801314c9)))) (q (q (q (w 0x1cfe09b813d09a6 0x1d5614d829d0ebd 0x37723afc47f15d5 0x241c18547718226) (w 0xeba3b9c2f306b2 0x62c528477f86c6 0x198438885ae8f2b 0xd8c18082fd0372)) (q (w 0x1e7e29e8c148e23 0x16d23d0c5dd1739 0x284a1fbc5b707ee 0xed23d4c18f055a) (w 0x31da3d5c2b10316 0xe7c19547af8316 0x115a3dac685024e 0xe436147b9824e))) (q (q (w 0x36c37640399a06 0xa2431747bb81aa 0x2ada3dfc5c10b7a 0x7420b47c384b6) (w 0x169c132844103ca 0x365c13a4265931a 0x18c09942758b1e 0x1a9c4b78af48f93)) (q (w 0x221c51a8d588fa3 0x64452847d39246 0x248c4438e168fb3 0x1f762c78b4a8fb7) (w 0x9a3fbc5190af1 0xaf41b840278056 0x158e2b18c389003 0x10b2405c9b31bcd))))) (q (q (q (q (w 0x2ffa413c5430a62 0x12ec5c248298b1e 0x42e0ca810a9057 0x20a241fc33518f1) (w 0x156461c48298382 0x21ce29884d68ab3 0x135a43bc5390b05 0xc0226bc4bb01d2)) (q (w 0x268a125c24d0496 0x3ac5f8424d8aa2 0x21f630a809290f7 0x1d44523868f14e5) (w 0xcaa3cdc79b0f3a 0x16d40f683ef1286 0x128405b45b58b6e 0x1a140938a4c9123))) (q (q (w 0x145c2568b86912b 0x227e1b883cc9137 0xfda455c2af1a4d 0x251c451879b8f36) (w 0xe0431289d0915f 0x6644de48b386e2 0x200448948b79392 0x12645d74801938e)) (q (w 0x22f623e85709177 0x13d245fc5f51bfd 0x60227ac1270d0a 0x1702463c1270332) (w 0x10042c985c90512 0xa26315862f0d02 0xf84045c08b08a1 0x17e02f81328c57)))) (q (q (q (w 0x13223dcc1970f71 0x18e2464c0db14ca 0x24c2468c06907fe 0x14ac40a48d787c6) (w 0x18ee482863a8a57 0x37cc4848365072d 0x1a2436588dd04f6 0x278a365c75b0efa)) (q (w 0x1df615e8ad306e2 0x18f246dc28d0c5d 0x1d6a295c60f0a56 0x1a942ab8d8b0876) (w 0x31b446e86c90d46 0x1d9437d88a3107a 0x154429246a38d12 0x23a624d87c88a4b))) (q (q (w 0x65c569839b1ba5 0xcac052817c91ef 0x114247dc2ed02a6 0x363c5b949019b9e) (w 0x13bc276867d07de 0x14e46594905824e 0x108429049138362 0x10146f145218a4e)) (q (w 0x236c2df45278d06 0x1a0c02d830b062a 0xc6c379491585ce 0xcaa379c2e70616) (w 0x1a0c1038a89051a 0x10b45178914922f 0x2094195846d0696 0x19d417385930d06)))))))) (q (q (q (q (q (q (w 0x32c06484bf0976 0xc5418549158982 0x10b218ac2e70696 0x16a422386090502) (w 0xddc182834b8b56 0x164c341805b158a 0x12fc25d86750486 0x16fa02dc4c10196)) (q (w 0x32402d8315122a 0x10b202dc5930d06 0x16fc2368a85145e 0x16c33f8697104a) (w 0x914341859305ce 0x2b14183834a8193 0xd4406486f3018a 0xd4c34a834d0d2e))) (q (q (w 0x1a0c121805b0cfe 0xc3a02dc2e70b26 0x77c2d4826901ca 0xb9c2c98207048e) (w 0x17dc46d40c980b6 0xc9c12383070b52 0xb9c06289170656 0x16fc412846d00b6)) (q (w 0x31634185930192 0x77c2d48269061d 0x2ae11080aa8487 0x215c42e86fd10b5) (w 0x102c2c0886510b2 0x10a42828b57131a 0x2ac36d86990a06 0xcb409080cb0cfe)))) (q (q (q (w 0x91c49a8abf122e 0xfbc23680c50486 0x16c06488250b7e 0xb9c2c986830012) (w 0x2c2c9852680b7 0x16e2c98bcd00b6 0x2ae0f183e90b59 0x333a02dc5c900b5)) (q (w 0x1b02062c1550ab6 0x1a0c35640c98a82 0xdbc0ef8b1a8197 0x3dc00541218742) (w 0x1ce442c424381ca 0x11242218900848b 0x1352134c44d089e 0x2a18ac4b90a62))) (q (q (w 0x1072071c0e301e6 0xbac005432d8932 0xd2e18881e30616 0xd362f985d30b51) (w 0x23721a8c8c909a5 0x133a13dc86f04f6 0x14d42164353924e 0x54c0c1436f8a52)) (q (w 0xfa63be80ba86ef 0x2d72205c55f1129 0x6943274429866a 0x1126093873a8887) (w 0x1caa0abc39b02ad 0x171c372439b8d0a 0x11b62e988ba889b 0x48224cc68516e5))))) (q (q (q (q (w 0x45c41f4121873a 0x13061cf88c6822f 0x1aba22bc19708ad 0xaac1d545038556) (w 0x1416069857e8757 0x33920fcc6d303f1 0x15841a745418866 0x9f6491827c869f)) (q (w 0x16d22bfc75519cd 0x6dc2c445818d0a 0xf7c45f41b78dae 0x16d60ca85828b13) (w 0xfce296855b07e5 0x13922dfc3651729 0x1c24422812d130a 0x171e2a8860f14e6))) (q (q (w 0x17f604685fd08a1 0x193e29f838b02d9 0x307233fc08711d1 0x12a459e469781ce) (w 0x18b6146862c8d33 0x76c1f58cdb0b55 0x16ae4ac892887d7 0x20d2356c53917cd)) (q (w 0x142a197c2e7065e 0x14a45e9450b82aa 0x1fac29245298972 0x1022357c71f0e52) (w 0xf8c13246e58b9a 0x169a379c5930ca2 0x301a395c3df1c66 0xb9c4b047398232)))) (q (q (q (w 0x4dc263813c8e77 0xd942f589f0898f 0x2b943fb47558542 0x35dc2a7854b084a) (w 0x9ac227860a8efb 0x182e2a8827a889f 0x228c6de8cd311b9 0xe541c9888713b2)) (q (w 0x34ac4aa88151026 0x1a323fbc4ad0d12 0x1a361ae839319aa 0x1eea412c74f13b9) (w 0x63c5994835820a 0x184c0f885b6907f 0x23ec10282468c27 0x22ee09185070656))) (q (q (w 0x1efe27183ef0f7d 0x2542160c2cd0581 0x744be48bf8336 0x36f2463c67917ea) (w 0x23261b282a116b6 0x149246dc8ed0529 0x23a63c1878b11a6 0x23f636b81a711f9)) (q (w 0x1a8248ac0851471 0x15c628c8571086a 0x2aea48bc6d31241 0x1bca48cc2d5094e) (w 0x12c20c46f38b92 0x246e307849c8097 0x2da462c8c50569 0x2640cb818302be)))))) (q (q (q (q (w 0x172e33785ca923f 0x2de2490c5311489 0x1b2423089091c96 0x65c33f446190de) (w 0x232c31a8ab0924b 0x18d628b84cd13d2 0x2b4c16483a106ed 0x24ae54b8a72924f)) (q (w 0x3d6173833101e9 0x24c62a88dab0b31 0x165a1bec37d10a9 0x3e4454493581f2) (w 0x24de344896a9153 0x22ca37bc0dd0ded 0x37453e48b38776 0x18865438620927b))) (q (q (w 0x142a44dc5511135 0x10e4404450b8ab6 0x1a7c15f84dc8873 0x2ecc0a142bf8a1a) (w 0x14d447c480990f6 0x23e61ff84128a6b 0xbbc08784bf0f59 0x1ce4624881b0016)) (q (w 0x11cc0be47398236 0xb8c69744738302 0x30ec3728e408f5b 0xf84213800700e2) (w 0x10401f832087c3 0x250e5a188548dcb 0x2a129c2530601 0x354a26bc4d7004e)))) (q (q (w 0x228c642494b8a32 0x1cb639683b4929b 0x1bec4c282b905f5 0xae6642884b108a) (w 0x1f24a8c35b19ad 0x270a03ec2951c32 0x37464349558d12 0x1e143308c2692b3)) (w 0xab457a895b9386 0x257e3308b9692bb 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8412530502476195242009),(2,387322213545590788),(7,1261025489527685125),(10,16979255381),(12,1842034374364053553),(16,66498447197157976790220944),(18,8117454704923626340485),(19,120960574595205),(20,9335092931777203462169),(25,10330568516987066195975),(27,118211191816324),(28,9445872506202891190422),(30,139103120875733),(37,1044942876897771655),(45,15504023733),(47,7674566194725924208775),(50,16980385985),(62,14906410399175761272864),(64,1540282755714834454),(69,8707854109071898083461),(71,1153045214095073440),(73,37782363340203724858834988),(78,188022595969046),(82,113260906021007),(85,8707894651364148945029),(86,4612235513113841639501),(87,1139537711398584407),(89,95119098388615),(91,8892267488468502978700),(96,12544200348019135275027),(97,123709823770784),(98,1013430322749120654),(99,28412155116929533650141204),(100,9335178530960543686844),(101,127006345150599),(102,28412155116929533650272276),(103,139102515888192),(107,125906229338245),(111,132506520756388),(113,117108257235078),(122,117110136406169),(127,132506654990502),(131,139104395894977),(133,122060555886739),(134,10268893316),(135,127008022667411),(139,968380033495408775),(144,125907034955957),(146,14429642884),(149,1819516376227242033),(151,1139531663681945745),(152,18135842811238431282331656),(153,7674566190327542120583),(154,932333093527847048),(167,1265632997030903828),(171,1139516821147631763),(183,8458527442285725207711897794977828),(184,8301732974134400450693),(185,33853944789819433645621292),(188,1544796801508032550),(189,60147527905544420282515464),(219,1085491220154163353),(225,15053101672080754704428),(228,139104395993241),(238,101167217877125),(247,127008492937429),(251,1040437629144105110),(252,9335137989766462029984),(254,7305698876042572267655),(257,15238055567002373464151),(263,4612194981816908365865),(266,84626615338611193600483348),(272,1139538264443338957),(273,1022421580360491158),(274,1860048775423967270),(275,250083535267882063511752671273),(276,31133160660864922755940356),(277,4612194978517433884692),(278,29319919527918515348176916),(280,1000348642757232654570198564870),(287,216057927548972),(289,12147925126),(290,16980295892),(293,1387137825576951828),(294,4612122918174616682528),(295,7464233777429770628539699872514124),(297,11363685274753373151252),(298,122113314134169621962784793),(300,130870204740245898366582796),(302,999893686014886030),(304,851279296895164548),(306,41875550220003123967781196619742249125),(307,11363433067675876753413),(308,8449626711986783191181),(312,216057927393298),(314,108210667235642776568061984),(317,210015110283311),(318,1032472521240347729596321701894),(320,1108018014988288207),(321,132506252222648),(322,232759023736076107084845989908),(324,1080995317578129614),(325,382835106928304134),(327,9298240002965606924421),(328,116011228922022),(330,1441187618040913952),(337,1387177408666705956),(346,33852284393686771224117264),(348,309518258860444672981253660708),(351,7221065226091597709596729085960233),(352,132503634845841),(355,14906410425564845744160),(365,1720513058714075230),(366,8892375605646690926742),(370,2324523968508660645906),(393,10268852361),(394,14698586308),(400,104465954029718),(404,2892057),(406,1085495067304034440),(407,99517144924293),(412,8117495237321145188500),(414,9076870067983295602854),(418,4612100385331395133472),(419,208919893876828),(421,8449455563656137965702),(422,1139543212245663908),(423,72846082598943822647009416),(424,841827035144207538489986850822),(425,25692699239116721896062996),(426,37782695435645196773670965),(427,77380587539282838315892845),(436,4501428928088392564768),(437,3689691127350883926025),(438,4575067281746565644332),(439,123709890928846),(440,12953559214),(441,15053106167432971141196),(443,999903583431557262),(444,16980091054),(446,12953559092),(447,9224412471734738190486),(449,9445872508950931841197),(452,1139548709535260868),(460,1139548160047939758),(461,968378385436033177),(464,12953575596),(469,2398355975300804952081),(470,8191250689517230932103),(475,881497936505247464562423439365),(476,140752589545625),(479,12987016787981905371153),(480,9445818460806728515759),(482,7261357683377394186456379252948996),(484,8892267488468502978696),(485,1139543211977121997),(488,16980287641),(496,8892344071105664983173),(500,66498594793621966526972040),(501,70126147137343278460076165),(502,138001461330070),(505,140752589643984),(507,108210888628097960200814670),(508,831924723608170158330090889241),(515,1085494518219399313),(517,15101255893),(518,77379554490089513927573649),(525,140750441799833),(529,122105677168612308198793248),(530,224306412503116),(532,140750441906329),(540,4132561619850535206916),(542,1153060608197492910),(545,1013423728363749521),(546,15237839329344845758551),(548,118210453504178),(550,9076883578784258318534),(551,138554371768461),(555,122057334636689),(557,33248928320056223494045713),(559,124807321944214),(560,63473172402020505893931246749171007532),(563,1153045214430625996),(564,1044948926157881479),(566,1153054011127603376),(569,932349587209011350),(580,77380587570808036982833302),(581,1387141674538803220),(584,135802438254779),(585,1013430876330262673),(588,118210252128422),(590,34156213124710336557350944),(599,1085494518219407496),(602,1540282755445891091),(608,122060220670106),(609,124830114099726113311481878),(611,123622995624112820179902484),(613,250079908047615781915729231880),(616,13171389646529085603860),(619,990909028157923462),(624,15975335260535250034708),(627,1032519373351505834276999733268),(628,12618036868861837647879),(629,135254360342735),(630,122060220711062),(632,968382783885197465),(633,123709488226454),(634,122060220809414),(638,139103053717710),(639,10330415394599735599109),(640,279807698323486957053413761044),(641,2398261396959851085841),(642,3209972179399069605907),(643,1564844),(644,3468379716618840866835),(645,137454054760658),(655,3542193746401240399948),(656,1567320846489067604),(657,7748727293939270622022410609287230),(658,15238595925285077114912),(659,127558852821127),(660,125909182669013),(661,4169450606049742061616),(663,990909028627644563),(665,129672347205793216497139744),(666,123709353992340),(669,13023815693936053395461),(672,4575211414528975315022),(684,1108009218089869462),(686,1062975420436390052),(689,135254628819094),(696,114860939934234693262360653),(698,13614134027244725207072),(701,16979796020),(702,117112150016204),(703,277325772619590373231521382449),(704,108206793811227406198693986),(708,132506655170765),(712,218259904036963),(715,117107988676740),(716,846781817947993538733074399308),(717,28412966809682178847457300),(718,34156213174253781957345348),(722,762601591975086493424551100422),(725,30528513261094473681895444),(730,1013431976714698905),(732,120960574849177),(735,11806479192864682352657),(737,96725429056282854917668884),(738,1062975420302393508),(739,2474733777227801225469692737691669),(741,950359037446373524),(746,155582103339012),(749,34156213174254881670037540),(758,1720437186975457367),(759,15385071001762416369684),(760,14906410399176231059488),(766,8892321549808993599661),(768,140752589652113),(771,127005942448278),(773,1720443783642538031),(777,13208377720165357707305),(780,15503335559),(784,277332119812184743360990658604),(787,123709958094993),(788,1031441426616230041),(789,1062970472298815621),(790,131957436235967),(792,8892375605099149762725),(794,2535603291982294453978966109339668),(795,1842001386330562566),(796,8449568166842102784136),(797,1616854396015837264),(802,107598382906348208862437427),(803,77380144830941916288123055),(804,8117526762517664243845),(806,8191286718314249896081),(807,9335065910729732423820),(808,127008962683044),(809,9445872504003733717197),(811,9335083926778918805640),(812,1031448573777354916),(813,127557309071495),(820,1927607717301207090),(831,112710680453255),(838,563009331411771440),(841,267425577478387965482737369108),(843,14765695123),(844,72846082454832482526281868),(849,93394131746692323263086636),(851,1711436585126035516),(852,34156213174251582665654304),(853,14020088505352482988085),(854,15101239429),(855,1265564827444174880),(856,15237506057473787895815),(857,10920981420936351916049),(858,1139542662422634677),(859,8707894651364685815941),(861,37782437136186119910039598),(869,115457027882603361803534397),(871,31133308234798268361678855),(874,76473413590753348012212412),(878,4612122915425703395350),(880,1040432680939077695),(881,999903581619536019),(882,104465953792135),(883,218254266122244),(884,102770058275970783923052564),(885,213858904293420),(886,222652312633348),(887,3318039),(888,224851335888900),(889,623994323872435739779399057576),(890,15385147558008749203476),(891,4612122914324513988633),(892,29319845718413225780183072),(893,3547445),(894,4612122915425703477313),(895,10330559516384881221654),(896,1932095923027591238),(897,3318025),(898,15348082927576656674823),(900,4501501003276764282912),(901,3350799),(902,2398355975300804935697),(903,16175022289),(904,7708078290577981584557795260669972),(905,124825649438156246720233486),(906,4169464109700120789036),(907,14430126215),(908,8892330557004556943505),(909,1715933587817988144),(910,3350807),(913,3449113),(915,3514649),(916,3547417),(917,8560320698774472671368),(918,279807698323392388059114111008),(919,1153045214564941969),(920,3318043),(922,9076694405056497369223),(923,3252517),(924,118209849327769),(925,968375087102476438),(926,3252519),(927,6896712539471997906047565113270292),(928,37783101318059662709833774),(931,3449129),(932,3481897),(934,3547433),(935,213861052039244),(936,216060075294796),(937,217707194990636),(938,37782658519626953905217568),(939,224854020571180),(940,220458121805900),(941,222657145061452),(942,124826092304153396034289690),(943,13577312605488041173069),(945,1878068121400131634),(947,1873533183275270176),(948,31131979875570177766735876),(951,14056905428455328612372),(952,127006345175193),(953,6789217068524472270909),(958,123323420671532149682921504),(959,11806479192865823432752),(960,12953395335),(966,3547457),(967,3219805),(969,3252549),(970,11806208974137992618001),(971,3318085),(973,63477898181175538368174589953589231692),(974,3252551),(975,123709957972128),(976,8744319703021068714064),(977,115465624470678322979520535),(978,3318097),(979,217709342736460),(980,279803767727882993844539785224),(981,11806425149670160539665),(982,15385134050510213914643),(983,10330469437794794242065),(985,107605761626495690282967060),(986,118210453455014),(988,122060220498065),(989,1824004580007124998),(991,56829486886848996955495912120118861906),(993,1031448572636569773),(995,14020088513050473570349),(996,936836693155217543),(997,34156250045217882449068076),(999,1031448572636463213),(1000,309519165960660268824102510624),(1001,126035128835757662777286697),(1002,1085494518890045575),(1003,869282699281612948),(1004,11806353092076122742801),(1005,15385147558008749203492),(1006,108211847827263496127111200),(1009,1107989974287294614),(1011,10330415389651463372805),(1012,762589200042650530363560067078),(1014,68915560935102388437680265),(1015,139103590523025),(1016,7674638256168252850309),(1017,3449189),(1018,3481957),(1019,309519166034487789611892875312),(1021,33249260523574189116170278),(1023,3449191),(1024,1153027619828269201),(1028,720660063086346386),(1029,9076667380159930007702),(1030,33854018585810625662386222),(1031,11843372695856515293204),(1032,33854018585804027585839148),(1035,34156213174254881468710950),(1036,3481969),(1037,828750302635278469),(1038,1661881595122647120),(1040,1860053722890649650),(1041,4612194980714644938793),(1042,3320792278522472734724),(1043,14832804046),(1044,31133566403653505653219348),(1045,117111143178387),(1046,14021056788617746849869),(1047,210014908588079),(1049,999900284091367574),(1050,14942254559603240132629),(1055,106390084249001693230407705),(1056,34156139337704901708029969),(1062,10805051408),(1075,12618036870511105556559),(1076,1139548160517644476),(1077,1139548160517644349),(1078,12416524340),(1079,210015110283326),(1080,1540282755446382614),(1081,120410819149972),(1082,9194242064),(1083,1013431976244936864),(1084,3416421),(1085,87971199107205),(1086,309519166071345247860969291820),(1087,28412966809682178847457288),(1088,11363577188362316300313),(1089,106115020243097),(1090,3383639),(1091,3416445),(1092,37782916796576829731733536),(1093,37783433354953239219109920),(1094,37783433323428041827393568),(1095,1071984270166614182),(1096,8892253977669620867212),(1097,2810137),(1098,14899929301),(1099,74357793388417197140197542),(1100,15101321420),(1101,4612122915425703165972),(1102,138003474981012),(1103,9445602264932790157472),(1104,1531274456680013844),(1105,3383679),(1106,3137917),(1107,6936791021115222950025),(1108,14295908485),(1109,10920981420936486133777),(1110,37783433377478385121067088),(1111,8376914974006278891119924023509068),(1112,869295893421146248),(1113,5192920853160968421677525697536185),(1114,4612194985664729186352),(1115,140753663172792),(1116,10805313600),(1117,74356538766593364990230663),(1118,12986944728738600443921),(1119,140752589553869),(1120,1139540462862188716),(1121,1445688469291827220),(1122,945820043405255887762495995920),(1123,574473397090852727759310225545),(1124,37783433323410446352719904),(1125,3416405),(1126,10330613552982870097937),(1127,1062975421309026473),(1128,8449568166842706763911),(1129,3514721),(1130,2629941),(1131,125908847075475),(1132,139104395829441),(1133,1724914394565255200),(1134,210015110414430),(1135,3449173),(1136,34155733495824480477544465),(1137,14094852763866106617878),(1138,120960574963917),(1139,210015110414398),(1140,1445708812538994720),(1141,122060220317831),(1142,3137857),(1143,37783101291024319976439840),(1144,4501500985682430394400),(1145,855768601864618126),(1146,1112492474403037332),(1147,869292044929081486),(1148,1044949476652384391),(1149,74356538820644806855934096),(1150,132506252443841),(1151,61151627840759840220177419432091844640),(1152,4787215711312213236697871265726632),(1153,1724940787072729168),(1154,108207937653510903763419239),(1155,84122639433780),(1156,3320765255823988736044),(1157,103366442524819),(1158,118210855846020),(1159,108210593448664832395436090),(1160,846777897163571333),(1161,140752589594769),(1162,8892267487368991350926),(1163,76473450290568017609179296),(1164,1085473623806976135),(1165,34155954870293304623628320),(1166,1720437186975481918),(1167,72845971923003323599675537),(1168,986405429000274068),(1169,3416373),(1170,13758505095),(1171,8191223660772641087630),(1172,25692699239112873404039188),(1173,14094924823110016024646),(1174,30528992889958886600376340),(1175,16980353230),(1176,7748727257364504737702727167656012),(1177,129757741392005),(1178,14295408774),(1179,563009333357953084),(1180,139102516609205),(1181,4058707070319363227680),(1182,28413151353713248545480726),(1183,4612194981816908349520),(1184,3514709),(1185,14295769140),(1186,1153060607593250925),(1187,3383655),(1188,210013231210558),(1189,37783027504065619404734508),(1190,1860055372963520599),(1191,15384967400829514850324),(1192,11363577191111498047513),(1193,4169459608299785142320),(1194,4612172442924828983328),(1195,7231862348606625349765),(1196,102763306790158905553362969),(1197,6510963000425403027725480324497428),(1198,2535581007548732775505221023694868),(1199,14020088505350670950451),(1203,14295867540),(1204,208915598639164),(1208,4612122919274463871008),(1209,1531274456545517588),(1211,160951247312184444520258150406),(1213,67707742001203571661652110),(1214,1044961022799683748),(1215,1540284404713799750),(1218,3449175),(1219,36876406926329292692013126),(1221,2140029502323630850052),(1222,76171182117838041390874820),(1223,623994324093810174514053849224),(1225,37783433305411993916112928),(1226,3689754181594427990020),(1227,101167217803412),(1228,16980336855),(1231,13134545706772720951337),(1232,4501442454832206561312),(1234,1107986675550830740),(1237,4612122915425703436341),(1238,3514711),(1239,103366241058964),(1240,10920927384338698674214),(1242,1711436585461653596),(1243,1531278304836354068),(1245,13134568224770857803817),(1247,19647332235247982129446932),(1248,1445724208050831420),(1249,37783433354935644281241632),(1250,14020088513050473668653),(1254,12953526324),(1257,999894786331902102),(1259,4612100396326712680473),(1261,9076653869361047896214),(1264,1950085029682266120),(1266,11678351515),(1267,125906430894253),(1268,37783433354950489835978772),(1271,12685058222),(1273,12581165902558564524052),(1274,34156139337732942207516704),(1278,37783433354935644885319712),(1279,828761849185280148),(1280,11363577184513824161817),(1281,8707709976289488437393),(1284,27808430166941764950343700),(1285,1265558230038773780),(1289,14508622630536774728974344),(1291,1265559329550417942),(1292,1540284404713824326),(1295,288265014660677676),(1296,13826097307),(1297,2629913),(1298,1445673074249875476),(1300,222657614962764),(1301,945823066384058867567972327468),(1305,7674638263316085088398),(1307,29319919505397767626555414),(1309,125908847075461),(1310,945853788350218387),(1311,1745043),(1313,101165808427141),(1315,217709812637772),(1316,14020088513050473963612),(1317,999903581149773966),(1323,4501514520122959978537),(1325,1013430876867526816),(1327,1715922041267961924),(1330,3136320334185749331972),(1331,76472970819332340091977876),(1332,1020100375804530819952653279273),(1333,1612349146651058246),(1335,15385147566807594008612),(1337,1720442135448969310),(1338,1616859344019447902),(1339,1607853794636169276),(1345,9076694401757962453124),(1347,4095641104608263618604),(1350,4612194981816907989030),(1352,1612350795918647366),(1354,1657386792527913008),(1356,1153045214363574432),(1357,14020088513050473963580),(1363,139102516822197),(1365,846777897163235461),(1367,9335043388884110278804),(1374,8449437547608159715461),(1376,1612349146651205670),(1377,1040435979876712623),(1378,1040435979876737174),(1381,72846082459336082153635976),(1385,106115355779217),(1386,4169428086951623770150),(1388,139101174472878),(1390,77380587570812985120686244),(1391,1612406877454213221),(1394,1837530776884428881),(1395,1139540462862303411),(1396,13134644792563942072388),(1400,130568157919433757775233056),(1401,1026918033095172228),(1402,11806425149670160670752),(1403,4575211414528975290444),(1404,15101255815),(1405,12987070831177568526368),(1406,3023129),(1407,14429888659),(1409,106115355779088),(1410,936862535100989575),(1411,869298094323663008),(1414,132504104681649),(1415,436899197338763296),(1416,29319919473846178935898120),(1417,1585320401255964704),(1420,990909030104211589),(1424,119861197504711),(1425,14967038156),(1426,1108003719927660694),(1427,16980304085),(1428,102266125279367),(1429,936845490254913669),(1430,8043699247229109936261),(1431,1107991623957389462),(1432,12987016787981436035104),(1434,1711436585461653564),(1435,118211393142934),(1436,1711436584052031547),(1439,3099395315889243996164),(1440,3099395315889445421062),(1443,10330559509787811454981),(1445,108211847827261846859669536),(1446,1459212464192790532),(1447,901309813685691789857815560200),(1453,1715907196182986784),(1455,130857387729111),(1456,990910129817288852),(1457,14094897806459651350560),(1458,127557309087877),(1460,10920927381589449711621),(1462,1265537886321950728),(1463,14094897793815267631136),(1466,210014103388219),(1467,8892262985418631422092),(1468,33853944789827131569438764),(1470,1139515171947372722),(1471,1819489987478298665),(1473,114361021644945),(1476,115154353777909426801123369),(1477,37783101291041914310328352),(1478,8117490733720645304465),(1479,959367887847833774),(1482,11806208974138261053457),(1485,140752589545632),(1487,4612194984565821653040),(1488,828761847977156741),(1494,968380033495408788),(1496,29319919527919614859411478),(1498,34156213124709237045723168),(1500,1237124),(1501,9335178527112722612397),(1502,9335178522162772713645),(1504,8892375604550803300525),(1506,6789122479188201341063),(1508,12544200348022960726041),(1510,1044961022799421573),(1511,4501514520123564343376),(1512,125908847091925),(1513,125908847075538),(1514,1035925232349929606),(1516,1031425481885761669),(1517,1603340847884836900),(1518,4612194980714980483113),(1523,14765695109),(1525,8301967182757513920662),(1527,1013430876867518624),(1529,125908377288852),(1530,70126147096801536703266948),(1532,869295893421129864),(1534,1535760461839106067),(1536,36875853429412795251048468),(1542,139102651064525),(1543,12987016787982039588881),(1544,139102651064473),(1545,1085495067438252168),(1548,125908847075476),(1549,1031445275242569881),(1551,138554573168781),(1552,125908376780947),(1556,123709957996749),(1557,1135039063399170237),(1558,13577312605486631624745),(1560,4058720597062372016160),(1561,7674768869354546274440),(1562,8892253978219376681096),(1566,125908376821907),(1567,968378385436033174),(1570,968375085223190663),(1574,79171347030041),(1575,7674638256168051474448),(1576,96718677692073663508422681),(1577,959381083127947397),(1578,828761848916770969),(1580,1040435979876712614),(1582,4612172460519766794272),(1584,15101305038),(1586,4612181467719021535264),(1588,123709689569486),(1589,15101280465),(1590,210014103625815),(1594,7121298999747529801873),(1597,950360688592978068),(1599,125908511531156),(1600,1720497661390233703),(1601,14093875484396838723671),(1602,1720443784515035223),(1603,12544348973408069525524),(1604,1031445275242807444),(1607,131957302001805),(1609,1585320401323090000),(1614,137451705696443),(1615,1585381974309847072),(1617,80273543823400),(1619,1837521980522930254),(1620,140754468642997),(1624,10920936384940078211079),(1626,1265563178176782358),(1627,28412966877236173258014740),(1629,693271812246240726328182636550),(1631,129660873245405478073344021),(1635,1657386790648406055),(1637,36876406926330942429200416),(1638,14020088513049064382509),(1641,3505273228957730586668),(1643,11363577188362718978073),(1644,123709689569425),(1645,1022438075987951764),(1646,1585320401457225760),(1647,10268876934),(1648,123323420545420914286247968),(1649,191870819483724),(1656,8892402627796626940069),(1657,2140029502325107515398),(1660,1720435537305329726),(1663,14899929235),(1664,11363649242107862130708),(1667,1107985025880760470),(1669,8707908163811694452869),(1672,1022421581635739802),(1675,3763541157889266212870),(1676,14094753691269427855407),(1677,1720443784716410942),(1678,1860055373164896318),(1679,1085497267938148548),(1685,13577366650333441073200),(1690,1842007985816510510),(1691,990895282853200005),(1693,31131795439656287464644612),(1694,4612122914324849532953),(1697,11806353092076257017881),(1698,1112492474403037348),(1706,4612194981816908169281),(1707,959372835851280534),(1708,11363649245956354228265),(1709,97020466425127798177136672),(1711,37783101291024319976538160),(1712,1062975421309026341),(1714,1720442134777831503),(1715,97926090784100854744162325),(1720,841827035181132523794230984708),(1722,139103590605013),(1724,1842020078028251140),(1725,1711436585125765173),(1726,7707625167041774001019491640000556),(1727,1720443784716410974),(1733,222105711403052),(1734,15385147574503235821645),(1737,4575080794195117850668),(1739,1612345298024652847),(1740,240187571441019947888413081617),(1742,115458788458643),(1743,10330568516986596392967),(1746,1012738319093439253095324467204),(1748,15237452008780970213426),(1749,14094852772111974023247),(1757,1837520880608591948),(1758,14020088513049668362285),(1763,98967322140813),(1764,30226355566146061338861572),(1765,115461750888668854173417566),(1770,11363649248705133256724),(1773,11658900736126696767535),(1775,1711436585125814331),(1776,2089311044680134223620899460161575),(1781,11363487112520941248532),(1785,210013029638203),(1787,1783487578738401321),(1789,1783494178157273166),(1794,104465954029703),(1798,79169199546393),(1805,1878099459092267090),(1806,1603338098971279396),(1808,10330320810210796642311),(1811,125906699329705),(1813,15237474528977861886031),(1818,126035128804232467466305562),(1820,11806425149670295044143),(1821,13577312601638340788271),(1822,14094969864054763257903),(1826,104465954054279),(1830,13577312605488510509093),(1831,101166815191190),(1834,1013431976714780832),(1835,828750302635163780),(1838,34155954870289456265691158),(1840,76171182117838040384241860),(1846,10402971780),(1849,19647369119723981820452870),(1851,7121298997547969659040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695507 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a4b0ca251a85 0xb1a4b1c6490a5e 0x34415f49659452 0x70443c8a6f0bde) (w 0x25ae52b8908857f 0x25b65f386970015 0x222e345854b1115 0x1d3412c8b6900fd)) (q (w 0x23240de883d0316 0x24243838365138a 0x1a3430a86170e9e 0x177c15686890fee) (w 0x5443285130a36 0x6f64af82fc80ff 0x5be0e0892302dd 0x5be0b7850d0fa5))) (q (q (w 0x6212cc39d1585 0x20f43be83b51af6 0x248c37d88d30f0a 0x1c1e1b1818f0eda) (w 0x21ba000c00110a9 0xe4c11347d3872e 0x3812113c2e106b6 0x18d44a647f7873e)) (q (w 0x12b44ac80dd0f6e 0x27a231ac6890aa2 0x230c3ca494d895a 0x23b443748c381ba) (w 0xec145495f98a2 0x5464388648517 0xbac074830e92df 0x2062a5808092eb)))) (q (q (q (w 0x1c524bcc7c71af9 0x45459b471586c2 0x21ce25c88729303 0x215202fc19d00bd) (w 0x9c63d40ed81da 0x2922013cb1901fa 0x67628d83d514be 0x10b24c1c9ef10a9)) (q (w 0xd6c4df49898a8e 0x26ec21886429323 0x233419483be9337 0x35fc4528b348653) (w 0x190c21987ca933b 0x14e434b47cb8c7a 0x20c423f88ae9347 0x183c2ef8a49115a))) (q (q (w 0x1e6a456c6890b1e 0x22b428c856b0c76 0x1a242c78d7f1aca 0x171c115463b8bbe) (w 0x8ae3448517095a 0x176a2e3c60f0c75 0xaa615485e3038e 0x342a31dc54517cd)) (q (w 0xb043f8479b84be 0x77c1bd8308915b 0x171c45289b486f7 0x229607789668b8f) (w 0x22be0d782d51865 0x2602488c91110a9 0x82419e498187f6 0x82634184050196))))) (q (q (q (q (w 0xcf62f18e4d0b3d 0x61207dc0fb10a9 0x21520acc18702b2 0x14444c9418785d6) (w 0x120444442eb8d16 0x1b4c1c145e38bd2 0xcee19d88548707 0x8ce1198307046d)) (q (w 0x21521c3c38710a9 0xc2442a41d183a2 0xc3618688548613 0x21520eec1dd10a9) (w 0xc2c42a45e98fc6 0xc3e18788548617 0x2152188c31110a9 0x39442a40f781ee))) (q (q (w 0x3a6074885481cb 0x2152078c0f110a9 0xc1c42a40fd81fa 0x75e0eb8854860f) (w 0x2152369c8a710a9 0xb9c42a43318662 0xc0e181885485cf 0x2152174c2e910a9)) (q (w 0x76442a437586ea 0x77e0ef885483b3 0xcfa0f1c1e310a9 0xbcc0f2433f85e6) (w 0x7a617981e883cb 0xe3a0f5c2f303d5 0xc1442a438f85e6 0xe2e1c58854860b)))) (q (q (q (w 0x21523f1caab10a9 0x269442a48a793fe 0x269e55e8854934b 0x21524d4caa710a9) (w 0x1fb442a49b395fe 0x26e659788548fdb 0x21524d7c9af10a9 0x2e3c42a49bd960e)) (q (w 0x27265d08854938f 0x21524e5cc1b10a9 0x2f6442a49cf93ce 0x27561798bf493a3) (w 0x21524cbc99710a9 0x351442a49d99952 0x277e683885493bb 0x215206bc0d710a9))) (q (q (w 0x220c42a49e3958a 0x242e48588549107 0x21524f3ce2710a9 0x315442a48f591ea) (w 0x24e649c885493d7 0x21524f6ca6710a9 0xbcc01449ef979a 0x195e32b88548053)) (q (w 0x215235bc6b710a9 0x1dc442a47738ee6 0x2be17980ae8ee3 0x99235ac6b510a9) (w 0xbcc130426585e6 0x20ae415885484c3 0x21524f8c2f31b8d 0x2ac42a41218242)))))) (q (q (q (q (q (w 0x9a617982688157 0x24024fbcbc110a9 0x90c42a490185e6 0xd2e1a588548487) (w 0x215202dc05b10a9 0x1cec42a464f8c9e 0x1bce17986f28e77 0x2152179c2f3118d)) (q (w 0x3d442a432f865e 0x172e2e5885481eb 0x2152463c97510a9 0x9c42a44d789ae) (w 0xdee1bd8854804f 0x2802119c23310a9 0x4c00884cf0cce 0x163c30783f690ab))) (q (q (w 0x27e671e897892eb 0x114604383df08a1 0x7dc1c087c3078d 0x6ec18043818b26) (w 0x27ee2a1842c8f87 0x99a4ffccdb0b59 0x1e344b2426781b2 0x18c629800a940b)) (q (w 0x203e4078af4940f 0x1eaa506c06d0169 0xd8c0c582b112b6 0x9fc14380b892b7) (w 0x162a507c9830362 0x23c6308a9918d2 0x136460f85c4811f 0x2c0f180fd005a)))) (q (q (q (w 0x121462744d99056 0x23dc42745c588f2 0x28460cc84850b8a 0x16b250ac5510449) (w 0x137433c80f304c2 0x221c0de426189aa 0x1ab400541bd9246 0x1b9c66e87a69437)) (q (w 0x2192096c0d9025a 0x19c41864a1d802a 0x248c46586e8944b 0xf7c2fa8d1e8dd3) (w 0x28b6070800a944f 0x28be2eb81d90b5d 0x28c62e9870f0839 0x2fca51ac6b90c11))) (q (q (w 0x9ac0164a3981de 0x292a016c1e10b5a 0xd8c6af83910226 0x215c156854510ca) (w 0x174c430885310c6 0x11ac0718c1908de 0x105420e85c907fe 0x30f4189862907c6)) (q (w 0x9ae19a8bf883c3 0x10541ff80e303c2 0x7861f18c3d0626 0x78c35b8a35061d) (w 0x2c60c802d03c2 0x19f421383ff01c6 0x10742e984150cf2 0x27ec1f18c3d0626))))) (q (q (q (q (w 0x2574432402d8972 0x16e2071c85310c6 0x1822016c3e3005a 0x233c0ea870f0882) (w 0x12e433c83e30cb2 0x1f6c3c241e1805a 0x9ac42b446f8fb2 0x18a6429846f04d7)) (q (w 0x9ae314836304d5 0x9ac0dc87a10b59 0x218c42786f310c2 0x219442e848f08c6) (w 0x259c286842d0e1e 0x19e41f180ef0b72 0xb463584790626 0x7860f08c3d0972))) (q (q (w 0x38ea135c4630859 0x110413545ad8532 0xf8c2eb88cf0832 0x30f418984b90cf2) (w 0x88413545b9805a 0x322135c6790832 0x10b427e844104c2 0x1b02314c4b90cea)) (q (w 0x15d4320426184c2 0x9822bac60f0aa2 0xcaa130c6750a8a 0x33e40f683910226) (w 0x19f4337860f142a 0xabc32188131146 0x21744318861109e 0x9842ee885b10a6)))) (q (q (q (w 0x174c2e48629091e 0x12dc1f181e104d6 0xb463584790626 0x7862dc8c3d0972) (w 0x220c42b81910ae9 0x217442d850d08f2 0x218c42782af10c2 0x118c20c85c910a6)) (q (w 0x10fc216848d091e 0x31ac2dc81e11396 0x12e425b8313005a 0xb661e83e30cfa) (w 0x28e20f0c48f1609 0xbcc5f9402d805a 0x9861f180730036 0x289c0348c130859))) (q (q (w 0x19e425c89d50016 0xf8c26a8a3b0d2e 0x1234468426b8ba6 0x12ec21689d50016) (w 0x23e2179c5d307c6 0x2fca21fc42d091a 0x14c421f82f30b2e 0xf8c2e9826b0a86)) (q (w 0xbcc1308a3085e7 0x174c1f1826b0a62 0x10fc4f7800a84c3 0x259c5f988730cf2) (w 0x98441585d301f6 0x58c644426187c6 0x10401f832a82c7 0x12439a426b882e))))))) (q (q (q (q (q (q (w 0x446bc404984d6 0x10b43f786da84d7 0x14a429c89130926 0x63c0c5885d109e) (w 0xb4428826110ae 0x19fc21642f38312 0x18f221fc06303c2 0x1acc15781b90f9e)) (q (w 0x1d3440c843f109e 0x183c539884b108e 0x175c344886110a6 0x135432d86790b92) (w 0x14e44d185490016 0x218c1f188770d5a 0x21742948c6b0312 0xe9c067886504c2))) (q (q (w 0x33e016885105e6 0x105221fc0e71841 0x2e0c493846b140e 0x15f2231c48f0136) (w 0x209c26a896d0cfe 0x6241f1843f08c6 0x33c0c6884f05e6 0x238a067c02d10a2)) (q (w 0x2a179c8851146 0x1b40318463947e 0x27540ae84d480c7 0xf8c232841102fe) (w 0x562232c0f901f6 0x2c420acc4770c5a 0x15242b0885d090a 0xf8c20985c902b2)))) (q (q (q (w 0xb4428826110c6 0xffc05080d1019e 0x119407380f90016 0x2c10680a1007e) (w 0x13c07380f91946 0x30c2073c063109e 0x18341c884850aa2 0x21dc23b818510ba)) (q (w 0x246c430415990c6 0x12141cf82090827 0x15242b0847110ba 0xfc65182af02b2) (w 0x2400380a107fe 0xabc209400990c6 0x1cc00e88530ca2 0x9844318485019e))) (q (q (w 0x158442e815988c6 0x562104c84f0a92 0x31fc42d884f0aa2 0x24104887710ba) (w 0x18c42780cf04c2 0x260738c7f10b6 0x13745f985451cc1 0x109c07380090822)) (q (w 0x3062004c26107c6 0x25f2073c009104e 0x9841f1822104ca 0x190c57e88cc82b3) (w 0x2e7a104c2af090a 0x82442e88770a92 0x24042ee85ff10ca 0x5642e4841110c2))))) (q (q (q (q (w 0x10c068885107c6 0x218c157800b00d2 0x3e46518063109e 0x984004882711ae) (w 0x10e01680e701f6 0xf8c02183150859 0x19e45e940438012 0x2600488270086)) (q (w 0x1a4020833f064d 0xd8c407403f807e 0x328c286854510ca 0x2fcc45484d501a2) (w 0x218c1f18679087e 0x10e42b80cf04c2 0x213c2ee8d6108dd 0x103c4298a070fa2))) (q (q (w 0x26341b184110bae 0x150c2a2885d10ca 0x218c1f1850d0a72 0x10c42b80cf04c2) (w 0x19f401f4043887e 0x10c26a896d0cde 0x1b4a01fc02d07c6 0x9841f18a2f1856)) (q (w 0x213c24285748087 0x214c4308a07055a 0x10c2e48411081e 0x19f433c885d131a) (w 0x259c28685390a8a 0x216c21f84dd17e6 0x215c01f80fb18fe 0x33c130886307c6)))) (q (q (q (w 0xfc0cc8008807f 0x216c07d8c7e8013 0xdbc1ff84d8807f 0x14a463584150a6e) (w 0x10e00483e304c2 0x9c337867d1505 0x10c415841517a6 0x241f1852918d6)) (q (w 0xf8c07d84dc804f 0x39e1ac86f880c7 0x143406782e70616 0x250c42b82ad00c6) (w 0x9c42e826110c6 0x263a013c03f01f6 0x175c51786570896 0xf8c031802710a6))) (q (q (w 0x2a013c00904c2 0x231c11980fd0096 0x1824615825f061e 0x11a4005404b8896) (w 0x13f418788c701fa 0x19ec02581598d72 0x175c0ec8a2f0cb2 0x12e004826107c6)) (q (w 0x56461580fb061d 0x112c004826107c6 0x77c2a2860882b3 0x566225826102b2) (w 0x88633d830312f9 0x8ce35e89cd0dbd 0x15e43ef88a31905 0x2174430850d08f2)))))) (q (q (q (q (q (w 0x118a12fc86510c6 0x97c20b882707fe 0xc1463f885b0466 0x19cc2c981e3060e) (w 0x8840ac85a70b5e 0x24067826107c6 0x2e2a0acc043004e 0x143442e82218aa2)) (q (w 0x2184067886510c6 0x31fc42d82610086 0x5642e48027060e 0x88443242338a8a) (w 0x218c42e88610a1a 0x143407389ae84bf 0x214c42b8863055a 0x12c11989cd10ba))) (q (q (w 0x98406780270086 0x2c0f0884e804f 0x34407e80e90652 0xf8c12f84fd004e) (w 0x214c2868009019e 0x21440ac85c90096 0x218c021885d005a 0x9e031803f04c2)) (q (w 0xfe432836301c5 0x215c0d980b51175 0x10242ee8047007e 0x240413485ff0c06) (w 0x286a01fc0d1084e 0x12ec01f857d07fe 0x3064337867d0cf2 0x102c01380cf17a6)))) (q (q (q (w 0x10742eb85c9082a 0x98442e852918d6 0x217429c83e30012 0x131c0198636807f) (w 0x216c1fd84188087 0x26342c988610442 0x24067886307c6 0x209c2868865007e)) (q (w 0x2252023c54304c2 0x2184110885b1646 0x218c2a180470b92 0x219401f80cf04c2) (w 0x21344b140478a1a 0x10c3be404b909e 0x1f3444287290fbe 0x322442984ab12fe))) (q (q (w 0x235c00580f907d6 0x263439583ef080a 0x33c1f185930b92 0x219413088630012) (w 0x11c5e8885b004e 0x18e0168851007e 0x38e02188931b49 0x1df42128e2b0fbd)) (q (w 0x3e464484ab01c6 0x219406785190a22 0x2f4442d826110c6 0x2184428803f008e) (w 0x9c016885300c6 0x16b44c540e3801a 0x206401982a306ce 0x1f9439486fb0fb6))))) (q (q (q (q (w 0x1df457287eb0fc2 0x1d2465840e78a0a 0x3a602186f10e4a 0x1acc1ac83630095) (w 0x1fac3f0874d0fb6 0x3407180e90efa 0x9844318853000e 0xfc282806310c2)) (q (w 0x216c432802d10a2 0x33c013804717a2 0x33c28882208097 0x2f4442d803f10ca) (w 0x21841308863008e 0x13fc07340e380c6 0x2c449340e78086 0x152446b8b8307d2))) (q (q (w 0x215c427884d08f2 0xd8c35985790ae6 0x1ca43ed87490fd6 0x33c07387210e4a) (w 0x2f4442d88650012 0xb4428803f008e 0x9844318853004e 0x2c6071806310c2)) (q (w 0xa8c1b382990ead 0x248c3a48301043e 0x1c8439280d900ae 0x39e28280430de2) (w 0x22144a38a6b09c5 0x3a62a7861107e2 0x39c3be84250fbe 0x146446b800b005e)))) (q (q (q (w 0x33c02580e30162 0x216c428803f10ca 0x9c016804717a2 0x2184130886310a6) (w 0xbe410a404b80c6 0x14642f286a713ea 0x532058cae5084a 0x1a9425a83430baa)) (q (w 0x1444345854b1c6a 0x10c07480b10966 0x1ca444388850066 0x6fc3f587e10fbe) (w 0x218c11088608163 0x177406889fe81c7 0x39e1708d7b05fa 0x16b4331856b09c9))) (q (q (w 0xd7c07340e98c26 0x206407180e90eae 0x248c4438885128e 0x35e4390871f0e4a) (w 0x6fc058877d0086 0x214c02581b90376 0x219401380cf07c6 0x214401f826110c6)) (q (w 0x216c0318861005a 0x2a025c04717a2 0x215c46b80f90f02 0x219449188870e22) (w 0x34402585d7004e 0x2c602383e319b6 0x4f409b826b0ef9 0x33c05887210fc2)))))))) (q (q (q (q (q (q (q (w 0x216c130886310ca 0xb4428803f17a2 0x6e432c8cdb01a2 0x2c602383e30096) (w 0x109c22084090c71 0x38e2eb8261131e 0x233c4998bb908bd 0xf8c1cf833301c6)) (q (w 0x18c0238bd10012 0x141c11140638096 0x157449981d51772 0x38e02583e3119e) (w 0x34446b828f0015 0x215c1b187070602 0x2144130886300c6 0x219401f8027005a))) (q (q (w 0x12c0238bd110b6 0x18e07185dd0162 0x1bb44fe812b1385 0xc0417d80d90cc2) (w 0x1e0442b83630e0e 0x38c2ee8063005e 0x1414025826110c6 0x2c40168851007e)) (q (w 0x11c5e8885b10ca 0x166a023c0cf004e 0x197c665404b81b2 0x15dc3ef888509ca) (w 0x12c1f7863908f2 0x218c01f8009019e 0x9c014886104c2 0x12e023802d10a2)))) (q (q (q (w 0x393c3c086df0879 0x15a4130804b0202 0x151446b800b007e 0x1afa025c00d008e) (w 0x25ec1f6857d02c6 0x7f404f83a507fe 0x98436f8653087a 0x151401f85690012)) (q (w 0xccc0ff85d7008e 0x18e2031c4df0202 0x1ca41f787eb193e 0x12c031800f0b36) (w 0x9c06c8009019e 0x2c01f802d10a2 0x34023854511ae 0x228c6f98d92801f))) (q (q (w 0x1ea438f8299054a 0x6fc09887e71426 0x33c007885300ae 0x218c01f80d90d36) (w 0x2144023802704c2 0x3e01f8551005a 0x11c0078d7510b5 0x12e6ba8046801f)) (q (w 0x238a031c545008d 0x221445185510c1e 0x22142a888e2813f 0x27c38f40b19146) (w 0x218c01f80cf026e 0x216c014886104c2 0x214402380270096 0x2bda071c101005a))))) (q (q (q (q (w 0x26b466e884918da 0xbcc2728bb10fbe 0x39e72e85510c1e 0x38c0688c890956) (w 0x33c262810100c6 0x984431803f0d36 0x11c013802910c2 0x12c42d802d10a2)) (q (w 0x90422b884e80c7 0x1b7c2a8843d181e 0x984431803f0ad2 0xb4428804b10b6) (w 0x11c2a287df00c6 0x2c04b8a1081c7 0x6bc27b842d0c92 0x213c23d85410fde))) (q (q (w 0x15442b98c0f0aee 0x38c2a288d7070a 0x2406784c50fbe 0x984431803f0d36) (w 0x216c0168851008e 0xe6204bc0630096 0x6640c2842d0146 0x1a1c1c885ff007a)) (q (w 0x183c5398cf91b96 0x218c2a283850aa2 0x2184130803f1146 0x214402380270052) (w 0x18c025885b005a 0x27c01f4063812e 0xa4430826110c6 0x25c025885b008e)))) (q (q (q (w 0x27e0168851004e 0xb1c63685330f15 0x1bb42a880a38c1e 0x27c08281031af2) (w 0x25c451806310ae 0x218c01f800f019e 0x216c014886104c2 0x214402380270096)) (q (w 0x28c42b4063805a 0x228c1308863019e 0x3c25a86ed0de2 0xa4430888509d2) (w 0x18c2a48047004e 0x214401f804b10b6 0x1a444874097805a 0x183c5398cf90cba))) (q (q (w 0x251c2a4886310b6 0x1de404b83a71146 0x221427484b50dce 0x2184130803f001e) (w 0x214402380270052 0x1524025885b005a 0x13dc216400f80c6 0x1a6c26287ef15ee)) (q (w 0xd5a04fc46b012f 0x28444f88a950dbe 0x26c05a82930202 0x25c0cb8b8301ce) (w 0x10c57284b311ae 0x11ec04f863910a6 0x15dc286884f08f2 0x204c2b98cdd181e)))))) (q (q (q (q (q (w 0x1524007871f0fbe 0x216c014886100c6 0x15a4023869b0096 0x33c0048027007e) (w 0xf8c262886310a2 0xbfa004c261005a 0x160a007c2111a76 0x77c1874027834a)) (q (w 0x1a8c41e87c68053 0xe2a016c6890df6 0x372c33083591102 0x3dc0b6403f8d8e) (w 0x288426040438106 0x1a14482404b8f3e 0x136050804c80c7 0x133421880db1329))) (q (q (w 0x10c439f40978992 0x2a41da409f89a6 0x158420640a3814e 0x4c2f08b3e819f) (w 0x2a42009c5a10b3e 0x46447540e394ea 0x3a6647816a81cf 0x1a542a2886902a6)) (q (w 0x13fc376807c81f3 0x242c488800a81fb 0x39141738e4f1306 0x3dc197411990da) (w 0x2a08cc1191772 0x186429806b00c2 0x4a410283a5187d 0x4ae4f3885280d7)))) (q (q (q (w 0x5662e684a719e1 0x58e432851710b1 0x65423980a511e5 0x36402b81308377) (w 0x1d3465880fc83ab 0xf6a0f0c78d0e52 0x14544948a871582 0xe4c15082130f2e)) (q (w 0x2c4c17180c10962 0x3f41d883b500fa 0x251c098805303aa 0x1e1446989410eca) (w 0x1db439381371246 0x207a03ec18f0602 0xab4616849d140a 0x7f648186c883ab))) (q (q (w 0x1052108c5531179 0x8e442942138e1e 0x111c2208414842b 0x7660ec88528447) (w 0xc2a088c1111789 0x272400542338676 0x67c11981870222 0x446076837d0676)) (q (w 0x2dd20c3c23510a5 0xa843ab42338682 0x34d41d883b50726 0x2547364235852a) (w 0x141a11cc1850302 0x97e17386e5114e 0x7451289df13d5 0xcc40c480f10282))))) (q (q (q (q (w 0x3674005401d8226 0x3b40a085cb04be 0x7408981890662 0x56c24f8132803b) (w 0x104221817d085a 0x19bc335850b063e 0x12943e440f1812a 0x1f8c0b8816484bf)) (q (w 0x10409941658106 0x21740c788508083 0x12943f84171803a 0x9fc5dc82658132) (w 0x20c3f680b484d3 0x336408c80f7134e 0xa44335850b1772 0xe9404c82690646))) (q (q (w 0x3dc0b2426985ce 0x5c413489831772 0x7442841658312 0x594134ce0d003b) (w 0x2264043813282cb 0x245428384570dca 0x2a099c4a9012a 0x141c4c181dd1216)) (q (w 0x994005426b874a 0x19bc1058bd51b3a 0x17a44f183210232 0x23d208cc24304d6) (w 0xc8437280f1141e 0x2bcc18440f18bd2 0x260c4e780b31466 0x336407883a50a0e)))) (q (q (q (w 0x4640038095018a 0xb9c0b8816504d2 0x12d437340b38312 0x1b54166826c818b) (w 0x21412f824281e3 0x740c5884f025e 0x4660c482410a7e 0x10b41f685ff0191)) (q (w 0x24845578beb040a 0x14fc1c5824501f6 0x97a064c5070246 0x213c04a817d02b6) (w 0x141c09180c913da 0x5a40118e6c8193 0xe2c121864f135e 0x1ac4e940238a7e))) (q (q (w 0x8c09180c90abe 0x21b40c4811905ce 0x8e00e818b0166 0x8e422b83870085) (w 0x10c020800a8193 0x226404380b71306 0xcac2218c610192 0x5aa020c4a905ce)) (q (w 0x24545bb817518c2 0x141c4c18085059a 0x91a064c4a9074a 0x24542488087016e) (w 0x8e404a80411132 0x12a4021800b1772 0x21c44c40418192 0x260c48f80990d32))))))) (q (q (q (q (q (q (w 0xddc45641198952 0x110c04d815b9772 0x12a429e8c611132 0x544072816882cb) (w 0x4640b2804102e3 0x5fa020c84f0192 0x102064c183062e 0x1060c4801d0316)) (q (w 0x2194430820f10bd 0x1b4005411990c6 0x5440b080b50f92 0x158404d80cf0192) (w 0x283400540b5894a 0x90c0b3815102ee 0x10b42c380870cfe 0x12941f980b518c2))) (q (q (w 0x2cc02086db0312 0x62c42783a70046 0x740c7885d003a 0x8e2ec8852803b) (w 0x2872020c2f102ad 0x68c48c40b38dfa 0x32608e8d9c816b 0x2872067c9591439)) (q (w 0x128445741579136 0x59629c862682c3 0x28720bac3551439 0x363450e417795f6) (w 0x8e60d788008307 0x1dca12fc6351439 0xd8c0de426586c6 0x9a62a88cbe837b)))) (q (q (q (w 0x222a135c3a311f5 0x1a2468c426d8a22 0xa3e0c7896084ff 0x266a148c3bd1165) (w 0x36c42a42958bc2 0x5be15f816e8543 0x214a151c2c310a5 0x74c42942a5858a)) (q (w 0x7460e8885283a7 0x214a157c2b710a5 0xb4442942b7859e 0xb0e2eb8852857f) (w 0x214a162c5cf10a5 0xccc42942cf8ba2 0xb4e169885285a3 0x214a15dc2bb10a5))) (q (q (w 0x1e4429407580ea 0x1ee03d885280f3 0x214a037c06f10a5 0x75c429406980d2) (w 0xbc619b885283af 0x214a179c86d10a5 0x80442941fb83f6 0x76e0ed88528403)) (q (w 0x214a039c07310a5 0x8bc42941ff83fe 0x8de11b8852845f 0x79a105c20d0415) (w 0x8340f241e7841a 0x7a610681e883cb 0xb5a16cc20d05b1 0x83419f42d7841a))))) (q (q (q (q (w 0xbe615f8236841b 0x39da17dc2010b81 0x1a0c17d43038742 0xc1e168832085f7) (w 0x7ec1b843158402 0xe7c19083c7062f 0xf3a18fc2d1024e 0x17c2191c2bf05a2)) (q (w 0x2b2a197c18b0b7e 0xcce04182d30362 0x8da17cc2d105f1 0x74c1d0433780f6) (w 0x74e168818718b2 0x16a41ef866d1649 0x16bc1f381250b5e 0xc400880048677))) (q (q (w 0xc0417e813d05c6 0xd641c580dd0dfe 0xcfe37d8729002a 0x133433386630d25) (w 0x24aa1a0c1c113e6 0x13c21a1c8491006 0x51c66f840303fe 0xd56178807b0236)) (q (w 0xc821abc0950415 0x2a1bbc1ff1772 0xc0a1ccce570dca 0x8bc05d81fb010a) (w 0x19ec291422f856e 0x40419083270722 0x221434182010986 0x45c51643039146)))) (q (q (q (w 0xcd40d58bad1036 0x177c0b741178236 0x5146228a2c82df 0xbfa0a2c11b0292) (w 0x2f9a0a4c0d305c6 0x18c40f243cf904e 0x91c17681d287b7 0x61c15182af03d6)) (q (w 0x74e1678201046e 0x7ae1ef85d30659 0x5440a98b290015 0xb2196c181030a) (w 0x7644cb43e38c1e 0x804162823683b3 0x34ac13c89b087d3 0xd7c24542798532))) (q (q (w 0xfb621d817287d7 0x30041718d3b0789 0x13342f585130d3a 0x251c3fa894117b6) (w 0xf5c3b2876b0eda 0x704496830107aa 0xf1650e84ad0b1e 0x4141fa8a171b3d)) (q (w 0x10161e7800a8807 0x29dc2f581c70b3d 0x13a20e3c3670bd6 0x7fc17c44098aa2) (w 0x91a206c0690046 0x6cc44f440f8546 0xd5e04c83568823 0xbcc0ff81290e75)))))) (q (q (q (q (q (w 0x6600c84248253 0x322209c4fb1b51 0x26c2164419897e 0xfac0b981bc883b) (w 0xbc45218e5682e7 0x255a03dc1ad00f6 0x1a7c3e5442787ce 0xb0c2d3443f8a26)) (q (w 0x111e15b8c748883 0x1e42238317046d 0xc2203cc2d1056e 0xa9405d431785d2) (w 0x2e32152c197010a 0xe1c01441a98352 0xd2e121834a8053 0x1b60f1806d084d))) (q (q (w 0xe621a5c37d0695 0xd7c59c43999036 0x112e31581e4884f 0x1cc16181db0429) (w 0x2ec13183a0842b 0x8be15b822f088e 0x65c61a841d0171 0x10b220ec2d304c7)) (q (w 0xb4c61a8263092a 0x11a61e985fc88cb 0x335a235c2b7063d 0x54c0dd446f9be6) (w 0xf1c33b8bbc8377 0x7de1cf81f70892 0x15940af88910859 0xe9404c87b902fa)))) (q (q (q (w 0x65c0938379071a 0x159412e415f9332 0x49c24a809b122a 0x8d4653425d832e) (w 0x337a1c6c5530ada 0x21c25081a900be 0x266412e815f085a 0x17e4cc825d1312)) (q (w 0x245c216815308e5 0x6641c2899911b2 0x11c617089908353 0x62245c6150d51) (w 0x1c54618893b08f6 0x2182246c471018e 0x19042ee860f0072 0x643c488190c86))) (q (q (w 0x12342a9856b12ca 0x143423886df024e 0x14542878569074e 0x122a01cc18f01ba) (w 0xb1c361875b0bba 0x15dc3f5878d067e 0x1fbc42f448b831e 0x1ee44918b231baa)) (q (w 0x213c16382490f0a 0x11ec242875b1212 0x259400c8d5a8927 0x1b7c249848b0aa6) (w 0x143401c8393072a 0x14542878569074e 0x214201cc18f01ba 0x218c01c849586aa))))) (q (q (q (q (w 0x127600b89948073 0x127e3c686fb0b85 0x213c03a899908c9 0x63c42881890322) (w 0xc046ea849c80eb 0x213a232c923129e 0xa4c131c87504c6 0x11943c283b5172a)) (q (w 0x143c65389091a6a 0x127638780dd0a2a 0x20144258b6f1695 0xa9416e44a18fd6) (w 0x11f41008875109e 0x1fac250857710c2 0x2a16ec5530046 0x1bbc08481ff017a))) (q (q (w 0x2b9c6c580310932 0xcfc24f813d0dfe 0x17e431582dd0e52 0x1c3c24e8453085a) (w 0xe4c1ca81271332 0x125406e84df0722 0xcfe01c850d00ea 0x242469a84650ecd)) (q (w 0x11c428a850f194e 0x11f43068c30893b 0xecc14982b30caa 0x10b416e85f90f1a) (w 0x18cc09389990e1e 0x154c229802300ea 0x31c1b0823f0ec2 0xcfc238849d0aa6)))) (q (q (q (w 0xe403a849501ba 0xa4c14d82628567 0x17e431542638e1e 0xf4c20b8b21121a) (w 0x42453280bd099e 0x4f402780310542 0x1e1c49188cb0e46 0x98c6a1828f0f0a)) (q (w 0x1d426f89990e1e 0x329c38e80dd0046 0x2f624a85150a1a 0x187c49d899904c5) (w 0xcfc15980bd0aa6 0x213a01cc03900ea 0x1d63878875083a 0x20641bc89450c7d))) (q (q (w 0x643c4826f0c2e 0x154c2b58965093a 0x143c286848d08e2 0x2c9c42c40bd8a2a) (w 0x2c8401b40398072 0x98e38b8462806f 0x216425b850d17ce 0xe4432828f8a2e)) (q (w 0xace28389da8073 0x219216ec5fd0895 0x3c219fc28f164e 0x3c61bc88c103d2) (w 0x122c1c983950925 0xe9c28686df091a 0x63c14788650ad2 0x216406e85150a1e))))))))) (q (q (q (q (q (q (q (q (w 0x7520f4c863067e 0xe9c36f80bd0d8a 0x15ac43185150ad2 0x216406e818f03d2) (w 0xe41478865067e 0x18ac05b80f0817b 0x101c21685f9010e 0x704281884f032e)) (q (w 0x266438783a70b2a 0x1624226842c816f 0x1a044cc80b710be 0x2de06e85690802) (w 0x24943158e6d02d5 0x65c21685f9010e 0x3662078c4a71332 0x89c1b08b11072a))) (q (q (w 0xaac46180590e1a 0x7560e080dd031e 0x216405e80b710c1 0xe41478865067e) (w 0x97407840b78a1a 0x75403e884f06b2 0x37a03ec0dd0382 0xfa0eac3df05ba)) (q (w 0x248c2378deb150e 0x8d43c187851146 0x7542168453194e 0x143403e885f0be6) (w 0x266438780dd031e 0x216405b850f0a2a 0xe41478865067e 0x244389403f817a)))) (q (q (q (w 0x24246c58053001e 0x4f43d78a8716fe 0x1c2c4a88deb09fe 0x1e1c65389230e46) (w 0x154c51487830f0a 0x63c01c803f071a 0x216406e85150a1e 0x2192007c0b7067e)) (q (w 0x214414788591822 0xc4c111403f801e 0x260436f8489085a 0x43c2008999022a) (w 0x21942b483a70a1a 0x21840078851051e 0x1c3c18984ae80fb 0x1f408789990123))) (q (q (w 0x3c428828f10ca 0x1064404407d90c2 0x21440688195022a 0x2b7c24440b7801e) (w 0x139c28087fd0bba 0x9040f28adc817b 0x217c21e83df0bfe 0x21ec216860f017a)) (q (w 0x65408a89810dbe 0x218c15680b71332 0xe42b483a70a1a 0x3c428828f10ca) (w 0x106400540bd80fa 0x201416f84e083d3 0xe440f685810736 0x9062c7893b0ff6))))) (q (q (q (q (w 0x329c6ea88d50469 0x1454287861b150e 0x42c073800a846b 0x89c11a82410a92) (w 0x17c42781910556 0x21ec2fc81d510be 0x4544c0870f085a 0x143405b8999032a)) (q (w 0x214414788650072 0x2f403e803f001e 0x20a433385aa801f 0x288c3ca40398382) (w 0x266472a403f8f5e 0x217402fc55f0336 0x296a03ec50d001e 0x14340cd80b78946))) (q (q (w 0x23a05ec00f10ba 0xe9c05e86db0336 0x3e03e800f10ba 0x12f42ac866b0a15) (w 0x6641d081f880fb 0x183c0fe40bd8706 0x42e1b387c281cf 0x179c3e3824b0e35)) (q (w 0xe84591832c83ab 0x2c0128b6083f3 0x303401b4025926a 0x26642978025000e) (w 0x215c1c2850d0332 0x1041234007801e 0x2b645dd40258132 0x19dc17681fb048e)))) (q (q (q (w 0xe7c09384490642 0x3c42b850d05a2 0x54c07486c0806f 0xa9401240418d2a) (w 0x21d415b8b830b8a 0x66423c8485109e 0x3a604281f8804b 0xc7c0208833081d)) (q (w 0xe142a48199024e 0x1e8c43041f985a2 0x251c45181d30dfe 0x1fac3ef804f0e52) (w 0x216406e85771622 0x8ba0fec2d110c6 0x12144278875035e 0xb4443181fd08f2))) (q (q (w 0x634235884e83fb 0x14340fc81fd0312 0x3c42b885d070a 0xde0038851006e) (w 0x2d1c1fb8995136d 0x204c39488cb128e 0x183c127881f102a 0x2d7c23a828883f3)) (q (w 0x137c2ca81f910c2 0x52400241f990c6 0x1d3437d86ff1962 0x25d41eb88050e52) (w 0xe60e080dd0072 0x2c1048b2d109d 0xdfc2ee86050786 0x19f436086bf0196)))))) (q (q (q (q (q (w 0x10040fb84f50cea 0x7e442f803910c2 0x49c260818502a2 0x1e740cc8999073e) (w 0x15ac2b68553148e 0x1a6c28684df0a92 0x214406e85150a1e 0xdc42b8859070a)) (q (w 0x3c42e800710c6 0x2c8c326842c8073 0x6bc4cc839f024e 0x238442787ef03ef) (w 0x2144431885901ba 0x5445c141f990ba 0x1040438b0302d6 0x213c0d7838503ee))) (q (q (w 0x7e40fb849b0083 0xdc01c88e1109e 0x3c42b850d10c6 0x1c42c885101ba) (w 0x215c28680bd10ba 0x66418f4007801e 0xe7c1d684f4806f 0x12dc5f381250016)) (q (w 0x215c28b88590332 0x2c8a01cc50d001e 0x216425b803911ca 0x217400388650a2e) (w 0x145c42c8a3f0a1a 0x1e42e800710ca 0x6cc2868bef0095 0x157c003800f10ae)))) (q (q (q (w 0x185c43e4007800e 0x5b41de83808073 0x202a00dc01b003e 0x2ec15e82c90786) (w 0x20c0d985870036 0x215c08b8006803f 0xabc1594007801e 0x1a1401b81270546)) (q (w 0x11fc484400f85a2 0x12e0ff8326806f 0x1d4a010c9e50041 0x84a041c35f06ce) (w 0x1cc1f2842b07f6 0x25942b94087879e 0x20ec23f878d11a6 0x177c3558889107a))) (q (q (w 0x24432885f06c6 0x218c0c78007164e 0x15ca05ec85d10ae 0x1fac1638b311452) (w 0x5ae39387290f16 0x17446587e1077d 0x1bbc08480030182 0x35c2001c0310e06)) (q (w 0x1e1449188cb0542 0x1bfc0188003058e 0x3740c7816b027a 0x14ec4658d708007) (w 0xc42c40318fc2 0x1c26f8863017a 0x2174428800f10ae 0x12dc04382628007))))) (q (q (q (q (w 0x28a42bf825480bb 0x15e458982110862 0x170c4a884d30ae6 0x248c465878b0fd6) (w 0x63c39087270e52 0x28a412a408781ba 0x1204054878d093e 0x3042b985790f82)) (q (w 0x14402a80050062 0x1d404386ff027a 0x63c00384df1332 0x34f443280dd0c66) (w 0xc42b805d10b2 0xe007885d10a2 0x3440f789671645 0x26d42e3876f10c2))) (q (q (w 0x217c2ef800709be 0x70459388650012 0xc42e800910be 0x25cc680400590c6) (w 0x1b9a007c9231196 0x154c523809f17fa 0x2cc42b9857900a6 0x1c843f08b47027a)) (q (w 0x102018c0dd0dd2 0x7dc2a3849b0fde 0x216406e8329109e 0x1442e8863000e) (w 0x106428800310ae 0x17642f85df0681 0x18bc3da8b5f0415 0xaf4176809b012a)))) (q (q (q (w 0xe7c1e68ad311ee 0xd6402e81af024e 0x10443286d90dee 0x216406e8329109e) (w 0x1442e8863000e 0x106428800310ae 0x2e4042828d05ad 0x123c23b8135030a)) (q (w 0x10b45918b210136 0x17741a0405d832e 0x151c3f786c310be 0x2144cc805c810b) (w 0x4f41ac8101009e 0x1b7c0b580310dfe 0x213c69e8865074e 0x21740c780dd0652))) (q (q (w 0x2164001800710c6 0x160208851000a 0x28fc38b84eb0809 0x6a2018c4b70d0a) (w 0x2de2020c39f024e 0x15e458984310aa6 0x1fac26986a115f6 0x1c8439488cb110e)) (q (w 0x2cac074405d8d12 0x129c16a81610176 0x4f4080884f009e 0x66406e86ff119a) (w 0x1c84007805c810b 0x3743198007010a 0x10e202ec6f706ce 0x134c350866704ce))))))) (q (q (q (q (q (q (w 0x248c4658887099a 0x9cc366408581ba 0x56410b860d056a 0x82c02781b903ca) (w 0x2640b080df03da 0x5f42a48b230f6a 0x210c1cf84c105de 0x1c42f80850e8a)) (q (w 0x2194344863310a2 0x66459580b50082 0xb545c1811f02a2 0x21642784a710ae) (w 0x7b402788c5042d 0x152459187b502c2 0x1d1442184c105de 0x54404281c1001e))) (q (q (w 0x213c25382d51706 0xd7c1b3805d031a 0x1c02088650dee 0x217400286330006) (w 0x2144018885901ba 0x24bc078404190ae 0x213c0af805d84ba 0x6e419d403f807e)) (q (w 0x133433384ab1402 0x37400389231196 0x233402e884e810b 0x219401f83590e42) (w 0x21201fc0dd1a7a 0x3c42f85d30be6 0x34f443280dd007e 0xc442c8041000e)))) (q (q (q (w 0xc42e8851000a 0x13cc03e842c8007 0x13cc2ac842c800b 0x16bc3cd8608801f) (w 0xf9c0ed82c3042a 0x1e7c2798a20807f 0x6cc2af84c1024e 0x17a020c8570006)) (q (w 0x23a02ec0030a7e 0x1eac42781b10db6 0x21941b186f50f0a 0xe9c003886300ba) (w 0x102c42c80dd0082 0x12020c8510006 0x157c614805d824e 0xe00180410946))) (q (q (w 0x1c41ed4041822a 0x17e2e981eb01be 0x1a0408a85630121 0x45c42b407d821e) (w 0x88c24440858006 0x24bc21680e1121a 0x26044cc814310f6 0xa043c195022a)) (q (w 0x4fc0f4408f86aa 0x644427406780ce 0x337c1b18925101e 0x21c0a1886501a2) (w 0x21ec39c842d00ce 0x1a140ca89810ac6 0xe9c36f808f0082 0xc42e8007010a))))) (q (q (q (q (w 0x13444cf404190c6 0x1c5c20a84ab07a6 0x3440708cdf121a 0x17c033885f0286) (w 0x2164387842d028a 0x2604018856310f6 0xc08d8007032a 0x2184020808f0d0a)) (q (w 0x157c3cf8004800f 0x1c002c1ad022a 0x1402040078006 0xc003807d0006) (w 0x228c64080628007 0x612002c60f128e 0x25aa003c31b06ae 0x1a242a885110a32))) (q (q (w 0x10ec21b859c8063 0xc1a020caf70a82 0x2b0408081ed073e 0x21144c287ff013a) (w 0xc42d860f0bda 0x19e50e804080c7 0x163c307800310b6 0x197c4d6886680fb)) (q (w 0x15441f880e30686 0x214031807c810b 0x216c432806510ba 0x914004885f0006) (w 0x364a031c00310ca 0x9f419e82e10c26 0x21e43b187ff1032 0x210c422884707ea)))) (q (q (q (w 0x1a3c27d85ed01c6 0x21403180670842 0x183c42f85510b1e 0x194430800910ba) (w 0x219450e80af048a 0x18e42b800310b6 0x21e43d683b70de1 0xfd42b78ae50e52)) (q (w 0x163c5e7884b1086 0x1a244308a7301c6 0xc42d85110aa2 0x303c43a40678bbe) (w 0xb4418181d30fbe 0x97c42c80090aa2 0x217c033800310b6 0x216c12f88590012))) (q (q (w 0x27e2033c8630006 0x1c9444388a31032 0x1f634487210e3e 0x251c35881f50b6d) (w 0x1e9c39e89791062 0x204c13b8d1c810f 0x8ec14f87cb102e 0x183c3448087047a)) (q (w 0x22a047c5130a36 0x845dc849707be 0xdc41e382a313a6 0x3004170890904de) (w 0x23c2ee869f0bce 0x12b406e86890a1a 0x213c2a482d10366 0x146c289839f00f2)))))) (q (q (q (q (q (w 0x216c34d804710b2 0x2422010c2c30006 0x20f437d83eb03aa 0x5c0e6408b92f2) (w 0x1bec46582ff099e 0xa7c3e5881f102a 0x1cdc045823d0476 0x24628d85130f4e)) (q (w 0x250426783d30881 0x177434f82fd0eda 0x84332858d0122 0x1a241cf8079109e) (w 0x12b406e82c30c1e 0x165434d804710b2 0x10fa010c00310b6 0x4f41808193053e))) (q (q (w 0x24244ca836b002e 0x1f1c1f584cf096a 0x1d943db8813130a 0x111442288310e3e) (w 0x1a240108d7f130e 0x1ccc25680dd10ba 0x146c28982d10eb2 0x165434d804710b2)) (q (w 0x8642b800310b6 0x228c1f583971a35 0x25e441e88310df6 0x1e63ac877b0d12) (w 0x91c5dc81531a6d 0xdc41e382a313a6 0x2ee2048c39f05a2 0x2441578833042a)))) (q (q (q (w 0x261a048c2d10a92 0x8404ac3f10aae 0x216c0238859095a 0x86344869b0006) (w 0x26621b84330b39 0x121c223839101cd 0xdc404782d1109e 0x1ec406e808b04de)) (q (w 0xc42d87510a3e 0x177c2c780990d12 0x155c071408b8c1e 0x1d8a047c68907e2) (w 0x267442188790c8a 0x22c2aa84fb0bda 0x217c2ef858f011e 0x215c001885b0042))) (q (q (w 0x386c3e240218d12 0x225c2cc839d1586 0xb4410086830122 0xb3c34487a70b22) (w 0x12b443085930b2a 0x216c34d804710b2 0xfbc17d408b8006 0x2374422898509c6)) (q (w 0x6cc04586150aae 0x164c42c84ad0a36 0x1434001885b008e 0x19c42e88630d36) (w 0x3162045c861059e 0x1cc65182ef073e 0x276168820103a6 0x19c01088610116))))) (q (q (q (q (w 0x2144431806310ae 0x2164004809c8117 0x84430808b0a26 0x18c42b885100ce) (w 0x1644f0402190c6 0x131c3e58193103e 0x8f411d829903e2 0x1ccc212807900fa)) (q (w 0x6fc35940678eb2 0x131c2678193132a 0x1db43a487271282 0x109425680dd0ed6) (w 0x1b9a03cc7590e66 0xbf418082e3037e 0x97c033869f00f2 0x1e9c25680dd0806))) (q (q (w 0x12b404a851b0a26 0x216c2ca804710b2 0x19e344869b0006 0x2642ed829912f1) (w 0x23c0e084f91712 0x217c08c85df0b1e 0x216c430860f00ce 0x1a24431869b0006)) (q (w 0xfac0858cd280cf 0x1a244bc883d0df6 0x2941fe841680f3 0x2242c3801f0036) (w 0x5540058c6b07ce 0x6144e9818102a2 0x172429386830366 0x279200dc39f0b26)))) (q (q (q (w 0xf1c1f38d370f36 0x225c00d831b1772 0x6cc2c985c906e2 0x300200dc39f0d06) (w 0x1e434f874105c2 0x218c2a4801b04de 0x216c25686890a1a 0x16440b1885d0006)) (q (w 0x216428d85130f4e 0x16542d8869b008e 0x42c13d80928037 0x26b437d884907d6) (w 0x16c400d85990f9a 0xc42d84ad01ba 0x11c42c85130a36 0x1a0c3df401b8d36))) (q (q (w 0x155c46e8845130a 0x12b400d84530c2a 0x11c2e4859310b2 0x218c34d800310b6) (w 0x1ddc2a487d28037 0x9e4427823f02ca 0x1d1440a88430d66 0xc442e81c102de)) (q (w 0x177c411835f06ce 0x140200fc00310b6 0x37401c80930532 0xd7c2ef801f10b2) (w 0x26ea00fc82306ce 0x21e42f78a691ace 0x1bac42188a30f22 0x18542ab8a5711ba)))))))) (q (q (q (q (q (q (w 0xd7c1b3801f083e 0x6c42f85df1046 0x18c344802100ce 0x216c431885110ae) (w 0x338c28e401b8006 0x8621d8098803f 0x287427c8551003d 0x14843c787b0803f)) (q (w 0x331c6a1818b090e 0x33cc1ca829d04ea 0x1ffc40c82e11582 0x211c1fa878d0ec6) (w 0x38c4258843108a 0x10434784fb0bda 0x841548a1d003e 0x1c0200fc60f0b1e))) (q (q (w 0x155c07183430cbe 0x4c10f403187e2 0x7cc3a688790f5a 0x17b43fd884b1086) (w 0x10415681c10d1e 0x217c2c78031003e 0x914430860f0012 0x216c4328a1d015e)) (q (w 0x21a00fc8510006 0x183c2c785ed0042 0x1a24001885b10c2 0x2cd441888a30bbe) (w 0x80c300885c8043 0x213c01082cf0402 0x1e3445187ab04fe 0x2f7459a883d1062)))) (q (q (q (w 0x1a6c286804710be 0x86001885b06c6 0x11940e287c51b49 0x641718d5f1b16) (w 0xf8c4a882fd0602 0x1d6c25680dd06c6 0x15242cc4041884a 0x6f442787c50e5e)) (q (w 0x216c25680dd12b6 0x216469e885d0006 0x23b43bf406390a2 0x3004170801908c2) (w 0x177c2f385911b16 0x37ec3ad804100c6 0x374256851b0a26 0x1a24286802110b2))) (q (q (w 0xd8c1d3869b0db6 0x7c428800310b6 0x3722010c8630036 0x21c44a78301002e) (w 0x217c023885901ba 0x211444389851536 0x155c01688dd1086 0x1a24010841f0c2a)) (q (w 0x6c00f869b06c6 0xc42d886310a2 0x102431b82fc8037 0x9dc22281790eca) (w 0x1984348839705a2 0x21742a88a73123a 0x216c432885700ca 0x72c180401f8006))))) (q (q (q (q (w 0x102425a86370dce 0x212c42286fb130a 0x251c6cb40218aa2 0x1a446ac83970eca) (w 0x29cc48e801f0cc2 0x19442e85510042 0xc42d886510ae 0x376c1cb401f8b1e)) (q (w 0x1544307891d0466 0x2143ac877b0eea 0x219442b806510ba 0x234c0128c92805b) (w 0x19442e802d1092 0x1fea012c86510ae 0x8cc1cb829904ee 0xb62a8860f123a))) (q (q (w 0x2f6c6498013169d 0x21e44698cb10292 0x210c424874d0df6 0x940e0802d1096) (w 0x10943bd8807003e 0x28743d387590e9e 0x2442f80850b1e 0x215c032885d048a)) (q (w 0x4e001885b10ca 0x7e23f881d0ebd 0x11e42978ad31705 0x324c1c2854501f2) (w 0x6240c688d3109e 0x1a3c2f687091092 0x21742a888630c1e 0x7c009800900ca)))) (q (q (q (w 0x21742a8800910be 0x6c428885700ca 0x2bc430860f048a 0x218c001885b10ca) (w 0x1ac431b89be8027 0x1eac47887830cc2 0x96307818b0562 0x154442e85370c4d)) (q (w 0x18dc118402d8a92 0x206424384e9198e 0x211c01086fb130a 0x247456a884b108a) (w 0x362c012884f005a 0x1d443ad84250f62 0x2442f82a90f4e 0xc42d860f048a))) (q (q (w 0x21dc01e8c6a8043 0x15242a8885d0336 0x254c0c783f8804b 0xd6c00c80250846) (w 0x1d6c01087b11b16 0xc430782a90ea2 0x216c122800910be 0x120c39640198006)) (q (w 0x9a010c18b0562 0x213c25280279132 0x217429b8021005b 0x10bc4288025003e) (w 0x86004885f0bc2 0x205c49d81c11ce5 0x163c0c582b10bb6 0xbc016860f0552)))))) (q (w 0x9400f885d12da 0x1784010835b0a8a 0x217c4288019085e 0x218430782450012) (w 0x66001885b015e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8412152194057900466201),(1,1761333),(2,15237978983265767137383),(3,569519520464859544133446017065),(4,1876181),(7,1108009217821343894),(9,1080947481774653493),(10,16979255381),(12,76470166409781044471930933),(13,131951596642357),(14,4362502177),(17,16175145000),(18,139102515880023),(19,1013430876397731985),(20,1031422182813761588),(25,10330568516987066195975),(27,279803768650400364607071174700),(28,37783101327068511701778476),(31,76171182104313495794262056),(33,8117414157132810461236),(35,16913309909),(36,74357498132406382861107335),(37,9076626844463137873960),(38,7637843850511506276487),(45,15504023604),(46,15101255884),(47,72846267165492339047571497),(48,80274080735272),(52,9195020328),(53,118209446797447),(54,1031405688260173876),(55,84121834528808),(57,9195003944),(58,132505781207056),(61,15100747816),(63,279804977686927469125027831833),(64,1540284404982276118),(65,1783494176009527342),(72,8449599683790606426152),(73,37782363340203724858834988),(74,4501514517373711433807),(75,6896266881058039668117837739311129),(78,1040456871200596008),(81,11806281034482084618249),(85,8707894651364148551732),(86,4612235513113841639501),(87,1139537709519003701),(88,1860047125753815062),(89,436896998315573313),(91,1085491220020125856),(97,123709823770784),(98,119998505593084558329298948),(99,28412155116929533650141204),(100,14094074003),(101,127006345150599),(102,28412155116929533650272276),(103,12544222867120810532889),(107,125904350126132),(111,132506520756388),(113,4501514517374651056198),(114,10000425012),(118,10268876852),(122,117108995465268),(123,10000310324),(125,14295408692),(126,6491064339237534456891779808641030),(127,132506654990502),(131,139104395894977),(133,11363757328498583478292),(134,10268893316),(136,12953264180),(144,125907034955828),(146,14429642884),(148,118206560108584),(149,125906698272808),(150,479133691420899604187727744184777600811014),(151,1139531663681945745),(152,18135842811238431282331656),(153,72846082495364879508185223),(164,1387137824704372755),(167,1265632997030903828),(171,436896998315261972),(173,596754201993243210984012783758),(177,138552692973661),(184,990895282853142580),(185,567642165837541605569224058171043128639508),(186,3763572688035064102965),(187,12986944728738264948768),(189,60147527905544420282515464),(193,1878068120661958733),(195,8560118003803140194344),(206,37783433377473435775156301),(219,1085491220154163353),(221,7010605012959437701264),(222,15385147566805177770004),(225,15053101672080754704428),(227,4612235513113841410093),(228,139104395993241),(232,95118829191208),(235,90718635196456),(236,1031425479670136872),(238,101166680678452),(239,125905692565556),(240,8782538393676266190182704407060498),(241,125905155432500),(243,1026915284114505769),(253,11745419304),(255,11208286248),(256,15503515688),(257,15238055567002373464151),(261,1035923583015108649),(262,864792843481686057),(263,4612194981816908365865),(272,37783101291041914176069664),(274,1860048775423967270),(276,31133160660864922755940356),(277,37783101291041913840508953),(278,29319919527918515348176916),(283,8560118009300832550952),(284,140750441873553),(289,10000318516),(290,16980295892),(294,4612122918174616682528),(297,11363685274753373151252),(300,1040437629144154287),(303,4169401057656674099225),(304,16175112405),(306,55617155432282650738958397),(308,15827743312241110491157),(309,9076725928603413561488),(310,4612172460519565484064),(312,216057927393298),(316,911213334036886345598858813481),(317,210015110283311),(318,1032472521240347729596321701894),(320,1108018014988288207),(321,132506252222648),(322,232759023736076107084845989908),(325,382845004546236437),(328,623994626140793147029368316089),(330,911231467481404650877782196265),(337,106114751766568),(338,936843839980765224),(340,34156213151735781605679149),(348,309518258860444672981253660708),(349,132503030849576),(351,132504104607784),(352,132503634845841),(354,132506789404712),(359,15638257704),(360,12953526312),(361,132503030603816),(364,8855234388183684874281),(365,1720513058714075230),(370,2324523968508660645906),(371,1466420),(372,12550823988),(373,4612122919274396745760),(376,12416393256),(377,12415565864),(380,8892375584755567099944),(385,15238051037559390920744),(386,103916265316404),(388,846777896962129972),(389,846777896961998900),(390,828760198978109492),(391,846774597487591476),(392,846777896022474804),(393,10268852361),(394,1040437629546577960),(395,846779546632224820),(400,104465954029718),(401,9445818439365110792232),(406,8191210147224979947652),(407,122113314260270412334309393),(408,12416393268),(409,8892344033167883149352),(411,8560118009300832690216),(412,8117495237321145188500),(413,8707908163812969824420),(418,4612100385331395133472),(419,208919893876828),(421,1031430429889052724),(422,1139543212245663908),(423,72846082598943822647009416),(424,841827035144207538489986850822),(425,25692699239116721896062996),(436,4501428928088392564768),(438,4575067281746565644332),(439,123709890928846),(440,12953559214),(441,15053106167432971141196),(442,12685107252),(443,855785093330927656),(445,8449478081654073696308),(446,12953559092),(451,12684992564),(452,1139548709535260868),(453,16980090932),(455,9298023808194401632309),(460,7010591498312264892562),(469,2398355975300804952081),(476,140752589545625),(480,9445818460806728515759),(482,255046176679849913798575333396),(484,8892267488468502978696),(485,1139543211977121997),(488,16980287641),(496,8892344071105664983173),(500,8892371076208808493096),(501,1387177408666705940),(502,33853944789828779494457388),(505,140752589643984),(516,12618036870511105089543),(518,132504104263720),(520,9445746381771072995502),(521,1860040528415645746),(525,140750441799833),(530,224306412503116),(531,1711436584052023349),(532,140750441906329),(545,1013423728363749521),(551,138554371768461),(552,8707894648065815584913),(555,122057334636689),(557,33248928320056223494045713),(559,124807321944214),(560,63473172402020505893931246749171007532),(561,14295285892),(563,1153045214430625996),(564,8892321549808993411141),(566,1153054011127603376),(569,932349587209011350),(584,135802438254779),(588,118210252128422),(592,1945611670383091744),(602,1540282755445891091),(611,123622995624112820179902484),(613,250079908047615781915729231880),(619,990909027083927604),(630,122060220711062),(641,2398261396959851085841),(642,3209972179399069605907),(643,1564844),(644,3468379716618840866835),(645,137454054760658),(658,15238595925285077114912),(661,4169450606049742061616),(666,123709353992340),(696,114860939934234693262360653),(701,16979796020),(702,117112150016204),(712,218259904036963),(722,762601591975086493424551100422),(726,13577312601638340780073),(730,1013431976714698905),(737,96725429056282854917668884),(741,950343644082241588),(753,309515538777373061912037949457),(756,1107989974287040564),(758,1720437186975457367),(771,127005942448278),(773,1720443783642538031),(780,15503335559),(784,277332119812184743360990658604),(795,1842001386330562566),(797,16980287621),(803,77380144830941916288123055),(804,8117526762517664243845),(820,1927607717301207090),(838,563009331411771440),(854,15101239429),(855,1265564827444174880),(858,1139542662422634548),(861,37782437136186119910039598),(869,115457027882603361803534397),(871,31133308234798268361678855),(874,76473413590753348012212412),(878,4612122915425703395350),(880,1040432680939077695),(881,999903581619536019),(882,104465953792135),(883,218254266122244),(886,222652312633348),(888,224851335888900),(890,15385147558008749203476),(891,4612122914324513988633),(893,3547445),(898,15348082927576656674823),(900,4501501003276764282912),(902,2398355975300804935697),(903,16175022289),(908,8892330557004556943505),(913,3449113),(915,3514649),(916,3547417),(920,3318043),(923,3252517),(928,37783101318059662709833774),(931,3449129),(934,3547433),(937,217707194990636),(938,37782658519626953905217568),(939,224854020571180),(940,220458121805900),(942,124826092304153396034289690),(945,1878068121400131634),(948,31131979875570177766735876),(952,127006344945716),(966,3547457),(969,3252549),(970,11806208974137992618001),(975,123709957972128),(978,3318097),(979,217709342736460),(981,11806425149670160539665),(983,10330469437794794242065),(985,107605761626495690282967060),(988,122060220498065),(989,1824004580007124998),(1000,309519165960660268824102510624),(1002,1085494518890045575),(1003,869282699281612948),(1006,108211847827263496127111200),(1012,762589200042650530363560067078),(1017,3449189),(1019,106115221471367),(1023,3449191),(1028,720660063086346386),(1030,33854018585810625662386222),(1032,33854018585804027585839148),(1036,3481969),(1040,1860053722890649650),(1041,4612194980714644938793),(1042,3320792278522472734724),(1043,14832804046),(1046,14021056788617746849869),(1047,210014908588079),(1050,14942254559603240132629),(1055,106390084249001693230407705),(1056,34156139337704901708029969),(1076,1139548160517644476),(1077,1139548160517644349),(1079,210015110283326),(1080,1540282755446382614),(1081,14698586260),(1082,9194242064),(1083,1013431976244936864),(1084,3416421),(1087,28412966809682178847457288),(1090,3383639),(1091,3416445),(1094,37783433323428041827393568),(1095,1071984270166614182),(1099,74357793388417197140197542),(1100,15101321420),(1102,138003474981012),(1104,1531274456680013844),(1105,3383679),(1106,14295867545),(1107,828760199582089268),(1109,10920981420936486133777),(1112,869295893421146248),(1114,4612194985664729186352),(1115,140753663172792),(1116,10805313600),(1119,140752589553869),(1124,37783433323410446352719904),(1125,3416405),(1126,10330613552982870097937),(1129,3514721),(1133,1724914394565255200),(1134,210015110414430),(1135,3449173),(1139,210015110414398),(1140,1445708812538994720),(1143,37783101291024319976439840),(1144,4501500985682430394400),(1146,1112492474402766900),(1147,869292044929081486),(1150,132506252443841),(1151,61151627840759840220177419432091844640),(1155,84122639433780),(1156,3320765255823988736044),(1158,118210855846020),(1160,846777896961876020),(1161,140752589594769),(1162,8892267487368991350926),(1167,72845971923003323599675537),(1168,986405429000274068),(1169,3416373),(1170,13758505095),(1176,7748727257364504737702727167656012),(1179,563009333357953084),(1180,139102516609076),(1181,4058707070319363227680),(1182,28413151353713248545480726),(1183,4612194981816908349520),(1184,3514709),(1185,14295769140),(1187,3383655),(1188,210013231210558),(1189,37783027504065619404734508),(1190,37783433354950489970221076),(1194,4612172442924828983328),(1199,37782510954681564624494617),(1204,208915598639164),(1207,1531277205459083284),(1208,4612122919274463871008),(1211,160951247312184444520258150406),(1217,12685000756),(1218,3449175),(1219,36876406926329292692013126),(1225,37783433305411993916112928),(1226,3689754181594427990020),(1230,4612194981816908365884),(1231,13134545706772720951337),(1232,4501442454832206561312),(1234,1107986673470439476),(1236,139102516822068),(1237,4612122915425703436341),(1241,14429610036),(1242,1711436585461653596),(1244,1107991623957135412),(1245,13134568224770857803817),(1246,869298093987987508),(1248,1445724208050831420),(1250,14020088513050473668653),(1251,959367887646474292),(1254,12953526324),(1255,125906430828596),(1256,1031425481684066356),(1257,999894786331902102),(1259,4612100396326712680473),(1260,140754468642868),(1262,1112492474402897972),(1268,37783433354950489835978772),(1271,1044961022799028276),(1275,8892375604550803234868),(1281,8707709976289488437393),(1284,27808430166941764950343700),(1285,1265558230038773780),(1289,14508622630536774728974344),(1292,1540284404713824326),(1294,8322211925),(1295,288265014660677676),(1299,132506520928461),(1301,945823066384058867567972327468),(1307,29319919505397767626555414),(1310,945853788350218387),(1311,1745043),(1316,14020088513050473963612),(1323,4501514520122959978537),(1347,4095641104608263618604),(1350,4612194981816907989030),(1354,1657386792527913008),(1376,1612349146651205670),(1396,13134644792563942072388),(1400,130568157919433757775233056),(1402,11806425149670160670752),(1403,4575211414528975290444),(1404,15101255815),(1405,12987070831177568526368),(1414,132504104681649),(1415,436899197338763296),(1416,29319919473846178935898120),(1424,119861197504711),(1429,936845490254913669),(1432,12987016787981436035104),(1440,3099395315889445421062),(1443,10330559509787811454981),(1446,1459212464192790532),(1453,1715907196182986784),(1457,14094897806459651350560),(1458,127557309087877),(1462,1265537886321950728),(1468,33853944789827131569438764),(1470,1139515171947372722),(1473,114361021644945),(1482,11806208974138261053457),(1485,140752589545632),(1496,29319919527919614859411478),(1498,34156213124709237045723168),(1500,1237124),(1508,12544200348022960726041),(1517,1603340847884836900),(1518,4612194980714980483113),(1574,79171347030041),(1582,4612172460519766794272),(1584,15101305038),(1586,4612181467719021535264),(1590,210014103625815),(1602,1720443784515035223),(1614,137451705696443),(1626,1265563178176782358),(1627,28412966877236173258014740),(1629,693271812246240726328182636550),(1638,14020088513049064382509),(1641,3505273228957730586668),(1646,1585320401457225760),(1647,10268876934),(1648,123323420545420914286247968),(1657,2140029502325107515398),(1663,14899929235),(1672,1022421581635739802),(1675,3763541157889266212870),(1677,1720443784716410942),(1690,1842007985816510510),(1691,990895282853200005),(1694,4612122914324849532953),(1697,11806353092076257017881),(1706,4612194981816908169281),(1707,959372835851280534),(1724,1842020078028251140),(1727,1720443784716410974),(1733,222105711403052),(1742,115458788458643),(1743,10330568516986596392967),(1749,14094852772111974023247),(1757,1837520880608591948),(1758,14020088513049668362285),(1775,1711436585125814331),(1776,2089311044680134223620899460161575),(1787,1783487578738401321),(1794,104465954029703),(1806,1603338098971279396),(1808,10330320810210796642311),(1820,11806425149670295044143),(1851,7121298997547969659040)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695507 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6200fc925004d 0x4c43188650036 0x33cc1ca8e388033 0xe24435402184fa) (w 0x15142ee83d30daa 0xd6417a8bdb1c3a 0x1d8c1fa82e10042 0x163c15480e31582)) (q (w 0x21e43ff800910be 0x212c42188450f1a 0x1a3c2aa84b30bda 0x4c1d380190842) (w 0x2bc12288610c1e 0x216c4318865143a 0x37445040138006 0x11c04e401990b2))) (q (q (w 0x217c41180218d36 0x20a013c69b008e 0x9e406c83d90f26 0x9c04e87b31376) (w 0x1d3437d87f31032 0x292441e88371072 0x1314023885f0bbe 0x9e344869b10a2)) (q (w 0x367c10b80570de1 0xb8c17a88970402 0x164413b88210d06 0x1094230826f105e) (w 0x109c35289090f4e 0x20ec2c985c91b56 0x1ca43a688851146 0x1f043db894110be)))) (q (q (q (w 0x27a426685df0bce 0x9c42c80dd095a 0x6c001885b10a2 0x2184009868910c6) (w 0x860108012804f 0x11c42f88631046 0x1b9a016c0130d36 0x37dc06c86630e0a)) (q (w 0xa543d9859f0292 0xb41af80210382 0x216c428804710be 0x221c430869b0006) (w 0x20dc3f9883d0df6 0x179435088391032 0x1a244318857004e 0x2532010c01b0026))) (q (q (w 0x1794010885901ba 0x2144001885b004e 0x4c34488630036 0x9c43bb402190ae) (w 0x21bc13d8349072e 0x2214451875d096a 0x12cc2aa86891062 0x287a013c00310b6)) (q (w 0x1554451886f04f6 0xbe5e48858805b 0x1a2442880270d49 0x217c0138a488063) (w 0x9e344869b008e 0x374266802d0f6d 0xd7c1b3802710b2 0x214401084b30062))))) (q (q (q (q (w 0x4c00d800310b6 0x5c412402190c6 0x24fc5748bdb015a 0x11c42f85df0b1e) (w 0x64344869b098a 0x237c3f98d7f0aae 0x216c41888371146 0xfc5dc40178006)) (q (w 0xf1c29e82a313a6 0x662a482d10122 0x131c10e80a70325 0x9dc39980190b5a) (w 0x10941c8826f105e 0x346c6bf87410eb2 0x221445188191b56 0x1edc3de87290e9a))) (q (q (w 0x133442e88b90f82 0x216406e825f095a 0x217c1ac85e5008e 0x26d421386a50d42) (w 0x1a2434d8851002e 0x6c009802110ae 0x66431800310b6 0x26d442f8047005d)) (q (w 0x17b442188cb110e 0x214401080190966 0x1a6c00d800310b6 0x217200cc8630026) (w 0xb3c10082031226 0x216c023885f17ba 0x5a010c69b0006 0x216401088610bda)))) (q (q (q (w 0x228c3d5884f13ae 0x1b6c41e88310f1a 0x641d3836312d2 0x216c00d80130d36) (w 0x4e43188510006 0x9aa00bc1991ced 0xb54586815308e6 0x2e0a00cc199073e)) (q (w 0x634710401b894e 0x9e16a83c68043 0x2c0fd807305f1 0x8c1cf8a3f002e) (w 0x4c20682d1057e 0xd1c1e3401790ae 0x33c4a0883b0332 0x5c42c8a1d0a2e))) (q (q (w 0xc42d82bf05a2 0x215c1cf801310a2 0x35e430d8424802f 0xbac114887f0572) (w 0x7040c68059111a 0x213a017c5510d12 0xb4484401b8036 0x1c7c357835f052e)) (q (w 0x63446681311426 0x1284365403180b2 0x1d0c3a688a3005a 0xbc1af87690436) (w 0x1414446803101b2 0x15440e0818d00b2 0xbe2c78689038e 0x213c25382d51705)))))) (q (q (q (q (q (w 0x41c51f8865005e 0x4c428826110be 0xc42d886110ae 0x15c4543402f802e) (w 0x159c3448c8509ee 0x54423981810a92 0x68c5958b831772 0xfac42784a705aa)) (q (w 0x1f8441d88cd0216 0x250439486fb1146 0x33c3e087b71196 0xbc42c80dd143a) (w 0xe7c0098861002e 0x216c428856910ae 0x1cc5dc40178006 0xafc168831507d2))) (q (q (w 0x209c69b402f873e 0x54c6888bb90502 0xa441e68b0d0032 0x1a0c2e6839f116e) (w 0x24c2018c2610332 0x199c44288a3005a 0x132c38f835f06ce 0x1640e088cd0262)) (q (w 0x1544344818d111a 0x189419c8246807b 0x54c22786550c46 0x24840b4816d0e1e) (w 0x96201fc2610b9a 0xdc43128207111e 0xd9c4084041877a 0x25c4384845306be)))) (q (q (q (w 0xfc2868827049a 0x18cc0c6803d01a2 0x217c01781990b62 0x1544018804104c2) (w 0x214405788650d12 0x5c2e6800310b6 0x28fc00d801310ae 0x1640bd403d8026)) (q (w 0x34442de8101031a 0x192c00c884f02a6 0x10401e82d5161a 0x1544341839f0062) (w 0x216c42880af0b9a 0x215c00b802f0006 0xb468b402f8026 0xd7c1b38455086a))) (q (q (w 0x8b44f487b70076 0x33c0ba893d0dee 0x21640b180dd095a 0x21943448551005e) (w 0x216c00b85b1015e 0xdba00bc8510006 0xb636b88fd1736 0x174c23683c10859)) (q (w 0x10441ac83c510be 0x1b5c001885b079a 0x4e40a78d36805f 0x16400c81011772) (w 0xeec42781530922 0xfcc01782d5161a 0x1b5c19184a30506 0x216425680dd073e))))) (q (q (q (q (w 0xc42d8013005a 0x191c208402d90a2 0x3fc630402f8dae 0x54c5dc831b1a6e) (w 0xbc58680190776 0x21842e686830506 0x217445c84a3005a 0x215c009839f002e)) (q (w 0x2c4305880c802f 0x6638f86af1146 0xfb2016c3a31939 0x6f43c585c30b4a) (w 0x1c8439389230dea 0xcca017c363027a 0xc608e8bb900c2 0x10ec13d81c102e5))) (q (q (w 0x6f4451810b0602 0x1c8438f89230dea 0x156c22b403b86c6 0x21940128244807b) (w 0x14342c1402590b6 0x66c43b885913ae 0x154442e84a30a92 0xc42d8013004a)) (q (w 0x178a012c01710a2 0x14431b84250a32 0x2bdc27b8074807f 0x15cc29280fd0146) (w 0x1e1409e857719ba 0x1db4491872711a6 0x4141ca85a50eca 0x217c50e8285018e)))) (q (q (q (w 0x1424009824504c2 0x21944288017031e 0x106012800310b6 0x187469a81c30b3d) (w 0x2bdc2098c6d05ea 0x21e445187eb0ae6 0x1204390871f0e52 0x2874588813d08fa)) (q (w 0x11e1b0818f0b1e 0x213c030c2d31705 0x18cc588804708f2 0x4c130885f004a) (w 0x91451f8041031e 0x216c43280af10c2 0x11e42880170006 0x13dc4a4897700e9))) (q (q (w 0x102466e857315ee 0x1abc44288a30fd6 0x63c50e871f0e52 0x362c30e845a80c7) (w 0x15437386ed0ea6 0x186253806080cb 0x4dc0828065109e 0x1424009804700c6)) (q (w 0xd6c1b08025031e 0x21841228a3f0082 0xc42d8865015e 0xb2023c851002e) (w 0x2e0c5dc82c105b6 0x212c25381970c92 0x70428181e1109e 0xd6451f8047041a))))))) (q (q (q (q (q (q (w 0x21842a283a70082 0x4c122826110be 0x214400b818f0a12 0xc42d8865015e) (w 0xf2c233402d804a 0xb442e84a30da2 0xc43282450a8a 0x36f4310402d8026)) (q (w 0x234c41e88dd0a4a 0x1d943b686fb1146 0xe541c9888d0b4a 0xbac319895f0d12) (w 0x940c78285020a 0x217c001885b06c6 0x5c69e885904c2 0x1060098851005a))) (q (q (w 0x1e144aa892304a5 0x1bb43a9832f054e 0x11e1b180550dce 0x128c03a82a50079) (w 0x924303403d909e 0x4cc373820b0ea6 0xf410680570642 0x13c023884f0792)) (q (w 0x14240808105005e 0x128c1d38633050a 0x66c001885b0026 0xe541c8804110ba) (w 0xd8c42880c70726 0xbe00b8025005a 0x213c43a80310079 0xf635684628063)))) (q (q (q (w 0x275c28684a30b05 0x66c099803d10b2 0x213c1d38031041a 0x2174009802f0316) (w 0xb400b88510082 0x1562fa8450808f 0x21841a984690c0d 0x15442f83c50382)) (q (w 0x275c28680471132 0x4cc01e8859095a 0x213c0cd84a306c6 0xc42d8031041a) (w 0xb4428802f0316 0xe9c009804110ba 0x42c3f44047802e 0x21c41ca87cd0df6))) (q (q (w 0xf41498859019a 0x40408e81231706 0xc401d8d9f008e 0x217425183630c66) (w 0xc42d80130082 0x62c427802d004a 0xb600b8851005e 0x1fac31b808119c1)) (q (w 0x1ca435783f5110a 0xbe09d887f0e3e 0x28dc3e6878d0145 0x105c25583ef09ca) (w 0x132018c04f09b6 0x21cc216403b87fe 0x2c5dc81ff0076 0xee51f83dd07ca))))) (q (q (q (q (w 0x12e4387803100e9 0xbc027803b09b6 0x15140c780d1004a 0x218401680dd10b2) (w 0x5c001885b015e 0xc6009802310a2 0xf61d88b951b15 0x2d3420982f71c39)) (q (w 0x234c2bb8573025a 0x1e143c588e910f2 0x163c06980dd0f06 0x3646bc8799020a) (w 0xf4149801a8083 0x4143768041076a 0x34c06c80250062 0x63c009826110be))) (q (q (w 0x216c0578861147e 0x37442c80170006 0x19200dc851005a 0x136c25c807500a2) (w 0xc62a2804f0076 0x350c097829b109d 0x1bb43a98d8b04de 0xbc08280410dce)) (q (w 0x6c1b0835b0062 0x34c06c80d1004a 0x63c009826110be 0xb406e88590a8a) (w 0xc42d80af10c2 0x267a00dc851002e 0x1fe42048cdd1682 0x7040f087cd0fd6)))) (q (q (q (w 0x6c0c780d301ba 0x217c01280af10c2 0xb406e885904c2 0x2144001885b0026) (w 0x1e0c197401b802e 0x80401082030dda 0x660c788610032 0xbc51b847d007d)) (q (w 0x36431980190452 0x22341b182eb01a6 0x63c001885b0d12 0x98442f8025002e) (w 0x214401680dd10b2 0x4c011801b10ca 0x1094474832e8033 0x640828d790dda))) (q (q (w 0x34c06c8061109e 0x63c344888d05d6 0x4c130885f004a 0x6c4328363147e) (w 0x2164001885b002e 0x66428802d01ba 0x242437686af0065 0xe4c00c88c91b16)) (q (w 0x257c175888d072a 0x6c43283630d12 0x3640128017031e 0x2164130885f01a6) (w 0x4c428802d01ba 0x21da00bc00310b6 0x128c29a819b1132 0x344009801710ba)))))) (q (q (q (q (q (w 0x214401680dd10b2 0x52c079810c8027 0x4a00bc19f1162 0xc432824507a2) (w 0x5e00b88588033 0x6e214841b06e1 0x1b74010cd5710b1 0x96009800310b6)) (q (w 0x92016c3350025 0x1b7400b8071021a 0xb4009800310b6 0x215a00bc8570032) (w 0x355c1224025805a 0xc080801310ca 0x8628b8020805b 0xbe00981011aad))) (q (q (w 0x21644b7828b1431 0x20dc44288df005e 0x1a2401086a51062 0x4c001885b005a) (w 0x9400b810110ae 0xb540dd8b0c802f 0xe7c0898321078e 0x1b6400d40218356)) (q (w 0x1a6c00988570ad2 0xcd401040198032 0x215c00b801906b2 0x3bc40440178026) (w 0x6540898859147e 0x644d58a1c8033 0x5c009800310b6 0x217403d8012802f)))) (q (q (q (w 0x2840bf401b802e 0xe62010ccdf02ba 0xcd43eb839f01c2 0x43401040258226) (w 0x125c44c402181d6 0xee463085850b16 0x6401280150db6 0x4c001885b035a)) (q (w 0x1b8a00ac01710ba 0x50c1d783130722 0x8441e81130f1a 0x3184155836312d2) (w 0x6dc2da88570a1a 0x21940d684a30036 0x4c00b885d0392 0x17c1e2885e8033))) (q (q (w 0x34466f87d510c2 0x216400d800310b6 0x1b5c42b8363114a 0x213c00c8899117e) (w 0x21740e488650946 0x6e0098015002e 0x19bc046826b071d 0x544064816702d2)) (q (w 0x1b5c00d81430626 0xf8429e88bf021a 0xc00c88990ac2 0x7240d684a3109e) (w 0x4c00a801710ba 0x318400f8cde8007 0x1294089834f0286 0x217400181b500ee))))) (q (q (q (q (w 0xe00a8013002e 0x261a009c5570e81 0x146c0498cd307e2 0x2a5200ac689095a) (w 0x20646bf85ed0026 0x4e41888391146 0x53200bc51906e5 0x12cc345875d096a)) (q (w 0x10b200cc8850a96 0x30c44e857d0a16 0x1b9a00dc5390a6a 0x66c00d401f8206) (w 0x49c3cf800e8037 0x3e342855f0336 0x86001838b10d1 0xe2c4d4867d061d))) (q (q (w 0x82012c00301f6 0x2762010c545113a 0x3ec010402d8006 0x10d45bc40218006) (w 0xc1c588fe805f 0x15e42a6802e8063 0xbe3508b630ae6 0x17cc1a686790675)) (q (w 0xf62fb8a028077 0xfe0018375062d 0x16cc1ca82e50cd1 0x319406a826906ca) (w 0x55c12680b312e2 0x12b40c786890aa2 0xc03640418006 0x136001837c808f)))) (q (q (q (w 0xc22027c003070d 0xc18640518006 0x17e00181dc80ab 0xc2a030c0030bd1) (w 0xc4e640638006 0x19e001830e80cb 0x3ea036c0030621 0xc17340718006)) (q (w 0x1d600182e880e7 0x77a03bc003039d 0xc0f140798006 0x1f6001830480f7) (w 0x260a040c003120d 0xc45340838006 0x21e00189b2810b 0xb92044c0031371))) (q (q (w 0xc1b6408b8006 0x23e00189bc811b 0x271a000c0030001 0xc48840918006) (w 0x27600189ce8133 0x277204fc00313a1 0xc06b40a18006 0x296001857a8147)) (q (w 0x27ba053c00311e9 0xc3b840a98006 0x2be00186b4815b 0x2692058c0030241) (w 0xc05540b38006 0x2d600189f68157 0x3d202dc00300b5 0xc2e540b98006)))))))) (q (q (q (q (q (q (q (w 0x2f600182428177 0x250a060c00309ad 0xc49c40c38006 0x33600180e4818f) (w 0xcc2067c00306f5 0xc07640d38006 0x36600180f681af 0x442021c0030085)) (q (w 0xc0eb40dd8006 0x38e001817081c3 0xbca00ec0030039 0xc0e840e58006) (w 0x3a6001812a81cf 0x4a2075c00303b1 0xc1a540ed8006 0xe001802881df))) (q (q (w 0x35c0868a3d0015 0x2d92014c6710cde 0x1e7c005852d1642 0x174c2518af9016e) (w 0x2de0cd80870abe 0x2a078c24510c9 0x1ca43d740f381c6 0x17b4367884b0f76)) (q (w 0x1a842f2874119a6 0x4c4e28d8b0126 0x62c47783950726 0x12b43448095055a) (w 0x334c24388b481eb 0xdda07bc6a10bca 0x27c04180bd074a 0x3a407280eb00e6)))) (q (q (q (w 0x3ae115885c81d3 0x216207cc1a5000d 0x2db43d740fb8012 0x174c01d405980b2) (w 0x1ac5be82468077 0x1ae03980870016 0x1ec283832500fa 0x1cc093803b00f2)) (q (w 0xee43188650d0a 0x17fc33c80ab1219 0x17427784ed19fe 0x1762af81270d0a) (w 0x234c018856b012d 0x197c2a988cb1032 0x1e143c4878b0d0e 0x350c478893b161e))) (q (q (w 0xab407d801d0b2a 0x3a402d88610c1e 0xc642e80a510a2 0x210406c8047109d) (w 0x92412b825100d6 0x1ae0748865011a 0x15ac01a899506a1 0x153410e8b471662)) (q (w 0x234c57884a10b76 0x89446587470e46 0x1e1c3c5878d128e 0x3a42ca87830f0a) (w 0x1ac42840358c1e 0xe541c8885d014a 0xec43280310726 0x7b401a8af506b2))))) (q (q (q (q (w 0x1cc01883910932 0x29442880fb003a 0x3a4156885d10ca 0x17401d805b10c2) (w 0x35c059403190ca 0x1a1405180d3021a 0x1ee403c803c806b 0x3a414982ab109e)) (q (w 0x20fc4168a868077 0x1e2c465888711a6 0xec1d988f10f0a 0x15241ac836506ba) (w 0x744d08b0f068a 0x145c01a88510d12 0x16c43080fb0062 0x65c003403b90ba))) (q (q (w 0xea442789930a92 0x3a4344801d0556 0xec1c883250932 0x49c342807310c6) (w 0x16c07d80310a2e 0x234c017403d90ba 0x1d0c3a588871146 0x1da017c6890e8a)) (q (w 0xbc10c821d0022 0x3a42ca87530e6e 0xd945ad8ccc8023 0x7b401e8011005f) (w 0xe441ca83930932 0x1cc42e85170076 0xc434480fb003a 0x16c07c401190c6)))) (q (q (q (w 0x2dc008403b81d2 0x153401b401190c6 0x31945da802f0aa6 0xbe344885d0a2e) (w 0x213c45580050e85 0x7b4017855f0076 0xe4c0938499064a 0x183c4778391072a)) (q (w 0xd44288011055a 0x7407480730d12 0x218401880fb0d0a 0x344001400580b6) (w 0x364033401180e6 0xd64031402f80f6 0x1442d403181a2 0x145c0188992800b))) (q (q (w 0x1a24039855102ae 0xa40594031943a 0x2140a085070dca 0x217408681a101ae) (w 0x28c00e80730062 0x1407d885101a6 0x217428b80408053 0x2874014805b10c2)) (q (w 0xcb201ac00501f6 0x226419640378336 0xc740548a27016a 0x174c0cd866d0632) (w 0x2e0c63080e28077 0xa4c155884f0886 0x124079403d8336 0x66c03983df0a7a)))))) (q (q (q (q (q (w 0x213c00880588093 0x12444c8007006e 0xcac0f6819b00b6 0x1e074803d00e6) (w 0x2e0a017c073005d 0x1c34066884f059a 0xe4428380110006 0x1a001c0e900e6)) (q (w 0x22640c24007805e 0x1f404180df050e 0x66c039832b000e 0x1e01d84a30ba6) (w 0xd642ee89c10f29 0x11c01785af109e 0x2ee403d83e701b2 0x174c2518003000e))) (q (q (w 0x289c44c400781d2 0x2745dc803708be 0x128c0038003013e 0xd4431868900e6) (w 0xa407d8005143a 0x287428b82208007 0x25400a80f6800f 0x362c3d2802901ea)) (q (w 0xe541c98013138a 0x183c344800711de 0x287425682ad003a 0x16c00280fb10c2) (w 0x215a001c0e90006 0x16001885101ba 0x1a14044809f0249 0x215c42d80b100ca)))) (q (q (q (w 0x215a003c00300e6 0x13401340038006 0xc40c4818d109e 0x1c002828310ba) (w 0x216400180650162 0x23dc16c40118012 0x1fdc0918205008a 0x3a402680ef078e)) (q (w 0x19403980cf0162 0x4443180eb034e 0x2442c84df01e2 0x1c02d8861000a) (w 0x2640f340038006 0x1e0708054800b 0xc03a8005007d 0x2c02f8506800b))) (q (q (w 0x1cc0938087064a 0x2607680e50d0a 0x2ec6ce8313028d 0x214408d80d301ae) (w 0x4400080088023 0x642d800310ba 0x2142004c25b03cd 0xcda008c865014a)) (q (w 0x2440fd82bb0046 0x1d8a009c2f100e6 0x1f8430e85eb0116 0x31744b88bb1017e) (w 0x145c0ab817718ca 0x163c0098859095a 0x217c42886890aa2 0x4e0018857003a))))) (q (q (q (q (w 0x434070806f030d 0x80434182c5064e 0xbc4039801310c2 0x4008886310a2) (w 0x7ec1d283208023 0x7fc702401381ca 0x394063401581ca 0x219400084df048a)) (q (w 0x8dc03480c0804f 0x39403980550046 0x93428682bb03f6 0x1c4048806306b2) (w 0x8e07280730002 0x1043ef830310c1 0x8c42c851715f6 0x218c42b818f01ca))) (q (q (w 0x42a88011004e 0x942fd81e68023 0x2194001863b0042 0x287442c801110c6) (w 0x143426e40218002 0x9940f3824d0056 0x7406980b9010a 0x4428808100e6)) (q (w 0x4442b8003098a 0x32ec2d140238042 0x1b9c27180570cc6 0x12d42bb84550372) (w 0x242403387530066 0x1ca443c898511a6 0x14441ac835d0d3e 0x212c42188451092)))) (q (q (q (w 0x1314437897106d2 0x63c4648551111a 0x643ef40258d12 0x1544543894b0ae6) (w 0x28dc006801e8033 0x117422c800b0066 0x218451580cb0d5e 0x23244468c850032)) (q (w 0x154442f8073031e 0x218200cc0030d12 0x1f74427800b0c32 0x1bb400b847d001a) (w 0xcc25a85730aee 0x1ca44c287ff11a6 0x6442588451092 0x1d4c3ab8731147e))) (q (q (w 0x941c883931b16 0x1c4039818f1192 0xc344855110be 0x3646d827a8017) (w 0x42a8818f0016 0x84008802310ae 0x50406483128017 0x34c0ca81130176)) (q (w 0x362a00bc85101ae 0x55c5d88971106a 0x63c25685170eaa 0x215c00b885f10b2) (w 0x42a880210016 0x12005c0030022 0x23c15f8b0d0596 0x218c032804d0332))))))) (q (q (q (q (q (w 0xc42f40058016 0x1b7c01688648017 0x287442c80050c66 0x1b8443040118002) (w 0x18c1ac899d126e 0x394048807103f6 0x154400585df00e6 0x6600880050002)) (q (w 0x242430a847b1169 0x223413688c90d1a 0x295c42b801d055a 0x154400c800b0bbe) (w 0x4434480050002 0x216400e8c5c8033 0x6400585df10ae 0x1400085510022))) (q (q (w 0x6631980ae8023 0x216200fc0c30021 0x8600f8001143a 0x3132011c0dd10a1) (w 0x216462e80650472 0x154436c800b0bbe 0x84011869b0c66 0x40028011003e)) (q (w 0x1c400d400190ba 0x216c0078000800b 0x160028000801f 0x1b403080e11771) (w 0x4600a80bd014e 0x20c00980071771 0x1cc00a8011017a 0x2ee402580bc800f)))) (q (q (q (w 0x13c02f80a100da 0x1cc003850701ce 0x194141400781ca 0x21bc6d58dba8023) (w 0x1bc444288a30306 0x35408287830f0a 0x1c341d583b301b6 0x287434484ad0556)) (q (w 0x2d1c01980c48027 0xd7439489850ea6 0x21bc1b4884b108a 0x3650e8689001a) (w 0x10c0718bb90e31 0x20c1d2891e802b 0x141c0ad84568037 0x54630809b122a))) (q (q (w 0x213c00685490036 0x215c0cd801d0026 0x3600084a30022 0x2d1a009ccb50275) (w 0x1eec37683d71416 0x5625681050206 0x4c65b80530f75 0x1c8401987ba8027)) (q (w 0x334c04981831412 0x362c00a80130aae 0x232425683950726 0x2c0078a1d0d12) (w 0x287434488c9001a 0x215c00e800510b2 0x400380170022 0x2e431800f0016))))) (q (q (q (w 0x27144da8ddf0071 0x1e14451888711ce 0x2c2ef86890f06 0x144004808e801b) (w 0xc03280730132 0x216400c88648013 0xc005800f143a 0x15541ea8de08023)) (q (w 0x83c6aa8a8d0a56 0x23240028859001e 0xab43468689003a 0x4400585df000e) (w 0xeca00bc00310be 0x2164008885f001a 0x1c156801d000a 0x1f42006c0030016))) (q (q (w 0x54009819d0d76 0x362c056885100fe 0x21840068391072a 0x1a2400e88c9002e) (w 0x217c00580110bbe 0x1442c84ad000e 0x22001c003001e 0xc42b88b9009a)) (w 0x8569000e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h44 h52 h58 h59 h63 h64 h78 h91 h100 h108 h122 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u79 := (R (R (R Z3978 u15 15) u60 60) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2695507 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3789,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z971 91),(R u100 Z1799 100),Z2797⟩,⟨(R (R Z272 u5 5) u14 14),(R u85 Z1157 85),Z2026,(R u121 Z3039 121)⟩,⟨Z512,(R (R Z1314 u28 28) u58 58),Z2299,Z3352⟩,⟨(R u79 Z773 79),(R u78 Z1540 78),(R Z2482 u108 108),Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3833,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1016,(R u37 Z1875 37),(R Z2829 u53 53)⟩,⟨(R u79 Z344 79),Z1193,Z2053,(R (R Z3179 u58 58) u64 64)⟩,⟨(R u91 Z554 91),(R u91 Z1388 91),(R Z2352 u14 14),Z3433⟩,⟨(R u79 Z810 79),(R u79 Z1587 79),(R (R Z2565 u52 52) u58 58),Z3651⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R (R Z2884 u52 52) u64 64)⟩,⟨(R u1 Z421 1),Z1218,(R u121 Z2109 121),(R Z3209 u122 122)⟩,⟨Z612,(R u21 Z1449 21),Z2372,Z3506⟩,⟨Z898,Z1649,Z2644,Z3715⟩⟩,⟨⟨⟨Z173,(R (R Z4151 u60 60) u124 124),Z173,Z173⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R u57 Z2925 57)⟩,⟨(R u78 Z486 78),(R u57 Z1242 57),Z2188,Z3317⟩,⟨(R u78 Z706 78),Z1511,(R u79 Z2417 79),Z3546⟩,⟨Z928,(R u100 Z1751 100),Z2765,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3816,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z982 91),(R Z1817 u97 97),(R Z2803 u117 117)⟩,⟨(R u78 Z290 78),(R u85 Z1168 85),(R Z2034 u36 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1336 u122 122),(R u101 Z2320 101),Z3384⟩,⟨Z777,Z1544,(R Z2486 u108 108),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3854,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1026,(R u101 Z1891 101),Z2851⟩,⟨Z372,Z1197,Z2057,(R Z3183 u58 58)⟩,⟨(R u91 Z558 91),(R u91 Z1392 91),Z2356,Z3439⟩,⟨(R u78 Z814 78),Z1608,(R Z2589 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3885,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1076,(R u101 Z1938 101),Z2893⟩,⟨(R u65 Z441 65),Z1222,(R (R Z2138 u44 44) u58 58),(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨(R Z616 u108 108),(R u21 Z1461 21),Z2382,Z3512⟩,⟨Z902,Z1654,(R u100 Z2676 100),Z3721⟩⟩,⟨⟨(R u100 Z177 100),(R u85 Z1111 85),(R u101 Z1988 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨Z495,(R u121 Z1268 121),(R (R Z2195 u44 44) u59 59),Z3322⟩,⟨(R u78 Z720 78),(R Z1521 u14 14),Z2435,Z3566⟩,⟨(R Z933 u81 81),Z1757,Z2770,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3825,(R u1 Z38 1),(R u1 Z38 1)⟩,Z992,(R u100 Z1863 100),Z2812⟩,⟨(R (R Z322 u5 5) u15 15),Z1180,Z2045,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u79 Z543 79),(R Z1340 u122 122),Z2332,Z3399⟩,⟨Z797,Z1553,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3632⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1037,(R u37 Z1906 37),(R (R Z2858 u117 117) u127 127)⟩,⟨Z382,Z1202,(R u57 Z2074 57),Z3192⟩,⟨Z570,(R u91 Z1423 91),(R u78 Z2362 78),Z3447⟩,⟨(R u78 Z818 78),(R (R Z1629 u28 28) u64 64),Z2594,Z3690⟩⟩,⟨⟨⟨Z146,(R (R Z3937 u60 60) u124 124),Z146,Z146⟩,(R u21 Z1081 21),Z1957,Z2906⟩,⟨Z459,Z1226,(R Z2142 u58 58),Z3304⟩,⟨(R u79 (R u78 Z645 78) 79),(R u85 Z1488 85),(R u63 Z2388 63),Z3519⟩,⟨Z920,Z1658,(R u100 Z2683 100),Z3735⟩⟩,⟨⟨(R u100 Z182 100),(R u21 Z1130 21),(R u101 Z1998 101),(R u121 Z2938 121)⟩,⟨Z499,(R u121 Z1280 121),(R Z2220 u108 108),Z3327⟩,⟨(R u79 Z761 79),(R u78 Z1529 78),(R (R Z2456 u44 44) u64 64),Z3598⟩,⟨Z943,Z1782,(R Z2778 u53 53),Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3829,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1011 u28 28) u52 52),(R (R u100 Z1868 100) u108 108),Z2816⟩,⟨(R u79 Z334 79),Z1189,(R u100 Z2049 100),(R (R Z3155 u117 117) u127 127)⟩,⟨Z547,(R u91 Z1374 91),Z2343,Z3427⟩,⟨(R u79 (R u78 Z806 78) 79),(R u91 Z1580 91),Z2551,Z3641⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3877,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1041,(R u37 Z1911 37),Z2875⟩,⟨Z404,Z1214,(R u121 Z2096 121),Z3204⟩,⟨(R (R Z589 u28 28) u44 44),Z1431,(R u78 Z2368 78),Z3495⟩,⟨Z883,Z1639,(R (R Z2618 u52 52) u59 59),Z3708⟩⟩,⟨⟨⟨Z158,(R (R Z4121 u60 60) u124 124),Z158,Z158⟩,Z1102,(R u37 Z1961 37),Z2910⟩,⟨Z473,Z1231,(R (R Z2167 u108 108) u122 122),(R (R Z3311 u124 124) u127 127)⟩,⟨(R u78 Z698 78),Z1500,Z2409,Z3534⟩,⟨Z924,(R (R Z1734 u33 33) u36 36),(R u100 Z2692 100),Z3747⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1142 21),Z2011,(R u121 Z2942 121)⟩,⟨(R u78 Z503 78),Z1305,(R u37 Z2278 37),Z3337⟩,⟨(R u79 Z766 79),(R u78 Z1536 78),(R (R Z2461 u44 44) u64 64),Z3609⟩,⟨(R (R Z962 u17 17) u27 27),(R (R Z1788 u33 33) u36 36),Z2793,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3791,(R u1 Z5 1),(R u1 Z5 1)⟩,Z972,(R u100 Z1800 100),Z2798⟩,⟨(R u78 Z284 78),(R u85 Z1159 85),Z2027,(R u121 (R u91 Z3040 91) 121)⟩,⟨Z516,Z1316,(R u101 Z2310 101),Z3357⟩,⟨(R u79 Z774 79),Z1541,(R Z2483 u108 108),Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3835,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1017,(R u37 Z1879 37),Z2838⟩,⟨(R u79 Z346 79),Z1194,(R u100 Z2054 100),(R (R Z3180 u58 58) u64 64)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u91 Z1389 91),(R Z2353 u14 14),Z3434⟩,⟨(R u79 Z811 79),(R u91 (R u79 Z1591 79) 91),(R Z2566 u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R (R Z2885 u52 52) u64 64)⟩,⟨Z429,Z1219,(R Z2112 u97 97),(R Z3210 u122 122)⟩,⟨(R Z613 u108 108),(R u21 Z1455 21),(R u78 Z2373 78),Z3508⟩,⟨Z899,Z1650,Z2645,Z3716⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4162 u60 60) u124 124),(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u101 Z1985 101),(R u57 Z2926 57)⟩,⟨Z489,(R u57 Z1245 57),(R (R Z2191 u44 44) u59 59),Z3318⟩,⟨(R u78 Z709 78),Z1513,(R u79 Z2421 79),Z3557⟩,⟨Z929,(R u100 Z1752 100),Z2766,Z3760⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3817,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z985 u81 81),(R u100 Z1845 100),(R Z2804 u117 117)⟩,⟨(R u78 Z291 78),(R u85 Z1169 85),(R u100 Z2042 100),(R u57 Z3111 57)⟩,⟨(R u79 Z539 79),(R Z1337 u122 122),Z2325,Z3390⟩,⟨Z794,(R u78 Z1545 78),(R Z2487 u108 108),Z3618⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1029,(R u101 Z1895 101),(R (R Z2853 u117 117) u127 127)⟩,⟨Z374,Z1199,Z2064,(R (R Z3184 u58 58) u64 64)⟩,⟨Z565,(R u91 Z1393 91),Z2358,Z3441⟩,⟨(R u78 Z815 78),Z1609,(R Z2591 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3886,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1077 21),(R u101 Z1939 101),Z2894⟩,⟨(R u65 Z447 65),Z1223,(R Z2139 u44 44),(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R Z617 u108 108),(R u85 Z1475 85),Z2383,Z3514⟩,⟨Z903,Z1655,Z2677,Z3722⟩⟩,⟨⟨Z179,(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2935 121)⟩,⟨(R u78 Z496 78),(R u121 Z1271 121),(R Z2217 u108 108),Z3323⟩,⟨(R u78 Z721 78),(R Z1524 u14 14),Z2437,Z3568⟩,⟨(R Z934 u81 81),Z1758,Z2771,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3826,(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,(R (R u100 Z1865 100) u108 108),Z2813⟩,⟨(R (R Z326 u5 5) u15 15),Z1182,Z2046,(R u121 Z3137 121)⟩,⟨(R u91 (R u79 Z544 79) 91),(R u91 Z1369 91),Z2335,Z3410⟩,⟨(R (R Z801 u14 14) u15 15),(R u63 Z1557 63),(R u121 Z2516 121),Z3635⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1038,(R u37 Z1907 37),Z2859⟩,⟨Z400,Z1205,(R u57 Z2076 57),Z3198⟩,⟨Z576,(R u91 Z1425 91),(R u78 Z2365 78),Z3472⟩,⟨(R u78 Z819 78),(R (R Z1631 u28 28) u64 64),Z2606,Z3694⟩⟩,⟨⟨⟨Z149,(R (R Z4031 u60 60) u124 124),Z149,Z149⟩,(R u21 Z1083 21),Z1958,Z2907⟩,⟨Z462,Z1227,(R (R Z2143 u44 44) u58 58),Z3305⟩,⟨(R u79 (R u78 Z647 78) 79),(R u85 Z1490 85),(R u63 Z2390 63),Z3521⟩,⟨Z921,Z1712,(R u100 Z2685 100),Z3742⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1131 21),(R u101 Z1999 101),(R u121 Z2939 121)⟩,⟨Z500,Z1288,(R Z2221 u108 108),Z3328⟩,⟨(R u79 Z762 79),Z1530,(R (R Z2458 u44 44) u64 64),Z3601⟩,⟨Z946,Z1783,Z2790,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1013 u28 28) u52 52),(R (R u100 Z1869 100) u108 108),(R u63 Z2823 63)⟩,⟨(R u79 Z335 79),Z1190,(R u100 Z2050 100),Z3158⟩,⟨(R u91 Z548 91),(R u91 Z1375 91),Z2346,Z3428⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1582 79),Z2560,Z3644⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3878,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1044 21),(R u37 Z1913 37),(R (R Z2880 u52 52) u64 64)⟩,⟨Z405,Z1215,(R u121 Z2100 121),(R Z3205 u122 122)⟩,⟨(R (R Z590 u28 28) u44 44),Z1432,Z2369,Z3500⟩,⟨Z894,Z1643,(R (R Z2619 u52 52) u59 59),Z3710⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4130 u60 60) u124 124),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1103 85),(R u37 Z1969 37),Z2911⟩,⟨Z474,Z1233,(R Z2168 u122 122),(R (R Z3312 u124 124) u127 127)⟩,⟨(R u78 Z702 78),Z1501,(R u79 Z2412 79),Z3536⟩,⟨Z925,(R (R Z1735 u33 33) u36 36),(R Z2695 u124 124),Z3749⟩⟩,⟨⟨(R u100 Z187 100),(R u21 Z1144 21),Z2019,(R u121 Z2943 121)⟩,⟨(R u78 Z504 78),(R (R Z1310 u28 28) u58 58),(R u37 Z2281 37),Z3339⟩,⟨(R u79 Z768 79),Z1537,Z2464,Z3610⟩,⟨(R u91 Z967 91),(R u100 Z1796 100),Z2794,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3792,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u91 Z979 91),(R u100 Z1801 100),Z2799⟩,⟨(R u78 Z287 78),(R u85 Z1166 85),Z2031,(R u121 (R u91 Z3041 91) 121)⟩,⟨Z521,Z1325,(R u101 Z2316 101),Z3359⟩,⟨(R u79 Z775 79),(R u78 Z1542 78),(R Z2484 u108 108),Z3615⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3837,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1021,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2839⟩,⟨(R Z349 u69 69),Z1195,(R u100 Z2055 100),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u79 Z556 79),(R u91 Z1390 91),(R Z2354 u14 14),Z3436⟩,⟨(R u79 Z812 79),(R u91 (R u79 Z1596 79) 91),(R (R Z2567 u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1066 85),(R u101 Z1936 101),Z2887⟩,⟨(R u65 Z434 65),Z1220,Z2117,(R u63 Z3231 63)⟩,⟨(R Z614 u108 108),(R u21 Z1456 21),(R u78 Z2374 78),Z3509⟩,⟨Z900,Z1651,Z2646,Z3718⟩⟩,⟨⟨⟨Z175,(R (R Z4165 u60 60) u124 124),Z175,Z175⟩,(R u85 Z1109 85),(R u101 Z1986 101),(R u57 Z2927 57)⟩,⟨(R u78 Z491 78),(R (R Z1256 u17 17) u27 27),(R (R Z2193 u44 44) u59 59),Z3319⟩,⟨(R u78 Z718 78),Z1515,(R u79 Z2426 79),Z3563⟩,⟨(R Z930 u81 81),(R u100 Z1753 100),Z2767,Z3761⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,Z989,(R u100 Z1848 100),Z2806⟩,⟨(R u78 Z293 78),(R u85 Z1170 85),(R u100 Z2043 100),(R u57 Z3112 57)⟩,⟨(R u91 Z541 91),(R Z1338 u122 122),Z2329,Z3394⟩,⟨Z795,(R u78 Z1546 78),Z2488,Z3619⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,Z1032,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z2854 u117 117) u127 127)⟩,⟨Z378,Z1200,(R u57 Z2067 57),Z3186⟩,⟨Z566,(R u91 Z1421 91),(R u78 Z2359 78),Z3443⟩,⟨(R u78 Z816 78),Z1614,(R Z2592 u122 122),Z3670⟩⟩,⟨⟨⟨Z139,Z3903,Z139,Z139⟩,(R u21 Z1078 21),(R u101 Z1940 101),Z2899⟩,⟨(R u65 Z450 65),Z1224,(R (R Z2140 u44 44) u58 58),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u85 Z1482 85),(R u63 Z2385 63),Z3515⟩,⟨(R Z906 u17 17),Z1656,(R u100 Z2679 100),Z3724⟩⟩,⟨⟨(R u100 Z180 100),Z1128,(R u101 Z1996 101),(R u121 Z2936 121)⟩,⟨(R u78 Z497 78),(R u121 (R u91 Z1274 91) 121),(R Z2218 u108 108),Z3325⟩,⟨(R u78 Z723 78),(R Z1525 u14 14),Z2439,Z3569⟩,⟨Z936,(R Z1763 u97 97),(R Z2776 u53 53),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3827,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1001,(R (R u100 Z1866 100) u108 108),(R u63 Z2814 63)⟩,⟨(R u79 Z331 79),Z1187,Z2047,(R u121 Z3138 121)⟩,⟨(R u79 Z545 79),(R u91 Z1372 91),Z2340,Z3424⟩,⟨(R u79 (R u78 Z804 78) 79),(R u63 Z1562 63),Z2541,Z3637⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1039,(R u37 Z1908 37),Z2862⟩,⟨Z401,Z1206,(R u57 Z2080 57),Z3199⟩,⟨(R Z587 u44 44),(R u91 Z1426 91),Z2366,Z3489⟩,⟨Z821,(R (R Z1632 u28 28) u64 64),(R (R Z2615 u52 52) u59 59),Z3696⟩⟩,⟨⟨⟨Z152,(R (R Z4047 u60 60) u124 124),Z152,Z152⟩,(R u21 Z1084 21),(R u37 Z1959 37),Z2908⟩,⟨Z463,Z1228,(R (R Z2164 u108 108) u122 122),Z3306⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1493 85),(R u63 Z2394 63),Z3524⟩,⟨Z922,Z1729,Z2686,Z3743⟩⟩,⟨⟨Z184,(R u21 Z1133 21),(R u101 Z2000 101),(R u121 Z2940 121)⟩,⟨Z501,Z1293,Z2222,Z3331⟩,⟨(R u79 Z764 79),(R u78 Z1532 78),(R Z2459 u64 64),Z3602⟩,⟨(R (R Z957 u17 17) u27 27),Z1785,Z2791,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3831,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R Z1014 u28 28) u52 52),(R (R u100 Z1870 100) u108 108),(R u63 Z2824 63)⟩,⟨Z336,Z1191,Z2051,Z3166⟩,⟨(R u91 (R u79 Z550 79) 91),(R u91 Z1377 91),Z2350,Z3430⟩,⟨(R u79 Z808 79),(R u91 Z1584 91),(R (R Z2562 u52 52) u58 58),Z3645⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3879,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1050 21),(R u101 Z1932 101),(R (R Z2881 u52 52) u64 64)⟩,⟨Z406,Z1216,(R u121 Z2102 121),(R Z3206 u122 122)⟩,⟨(R (R Z591 u28 28) u44 44),Z1437,(R u78 Z2370 78),Z3501⟩,⟨Z896,Z1645,Z2641,Z3712⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4138 u60 60) u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1105 85),(R u37 Z1970 37),(R u57 Z2923 57)⟩,⟨Z475,Z1234,(R (R Z2169 u108 108) u122 122),(R (R Z3313 u124 124) u127 127)⟩,⟨(R u78 Z704 78),Z1504,Z2413,Z3543⟩,⟨Z926,(R u100 Z1749 100),Z2753,Z3756⟩⟩,⟨⟨Z247,Z1154,Z2020,(R u121 Z2944 121)⟩,⟨Z505,(R (R Z1311 u28 28) u58 58),(R u37 Z2284 37),Z3341⟩,⟨(R u79 Z771 79),(R u78 Z1538 78),Z2469,Z3611⟩,⟨Z968,(R u100 Z1797 100),Z2795,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u91 Z980 91),Z1808,(R Z2802 u117 117)⟩,⟨(R u78 Z288 78),(R u85 Z1167 85),(R Z2033 u36 36),Z3105⟩,⟨(R (R Z533 u15 15) u27 27),Z1328,(R u101 Z2317 101),Z3372⟩,⟨(R u79 Z776 79),(R u78 Z1543 78),Z2485,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3840,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1022,(R u101 Z1889 101),Z2842⟩,⟨Z371,Z1196,(R u100 Z2056 100),(R Z3182 u64 64)⟩,⟨(R u91 (R u79 Z557 79) 91),(R u91 Z1391 91),(R Z2355 u14 14),Z3437⟩,⟨(R u79 Z813 79),Z1606,(R Z2588 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1937 101),Z2888⟩,⟨(R u65 Z437 65),Z1221,Z2135,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R Z615 u108 108),(R u21 Z1458 21),(R u78 Z2375 78),Z3510⟩,⟨Z901,Z1653,Z2674,Z3719⟩⟩,⟨⟨(R u100 Z176 100),(R u85 Z1110 85),(R u101 Z1987 101),(R u57 Z2928 57)⟩,⟨(R u78 Z492 78),(R u121 (R u91 Z1265 91) 121),(R (R Z2194 u44 44) u59 59),Z3321⟩,⟨(R u78 Z719 78),Z1518,(R Z2429 u127 127),Z3564⟩,⟨(R Z932 u81 81),(R u100 Z1754 100),Z2768,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3823,(R u1 Z37 1),(R u1 Z37 1)⟩,Z990,(R u100 Z1854 100),(R u63 Z2811 63)⟩,⟨(R Z296 u69 69),(R u85 Z1171 85),(R u100 Z2044 100),(R u63 (R u57 Z3117 57) 63)⟩,⟨Z542,(R Z1339 u122 122),Z2330,Z3397⟩,⟨Z796,Z1548,(R u57 Z2490 57),Z3620⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,Z1036,Z1905,(R (R Z2856 u117 117) u127 127)⟩,⟨Z379,Z1201,(R u57 Z2070 57),Z3187⟩,⟨Z567,(R u91 Z1422 91),Z2361,Z3445⟩,⟨(R u78 Z817 78),(R (R Z1628 u28 28) u64 64),(R Z2593 u122 122),Z3689⟩⟩,⟨⟨⟨Z141,(R (R Z3915 u60 60) u124 124),Z141,Z141⟩,(R u21 Z1080 21),(R u101 Z1941 101),Z2900⟩,⟨Z455,Z1225,(R (R Z2141 u44 44) u58 58),(R u63 (R Z3237 u59 59) 63)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1487 85),Z2387,Z3517⟩,⟨(R Z908 u17 17),Z1657,Z2680,Z3733⟩⟩,⟨⟨Z181,Z1129,(R u101 Z1997 101),(R u121 Z2937 121)⟩,⟨(R u78 Z498 78),(R u121 (R u91 Z1277 91) 121),(R Z2219 u108 108),Z3326⟩,⟨(R u79 Z757 79),Z1527,Z2450,Z3570⟩,⟨Z942,Z1765,(R Z2777 u53 53),Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3828,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1010 u28 28),(R u100 Z1867 100),(R u63 Z2815 63)⟩,⟨Z333,Z1188,(R u100 Z2048 100),(R u121 Z3150 121)⟩,⟨(R u91 Z546 91),(R u91 Z1373 91),Z2341,Z3425⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z1574 u15 15) u27 27),Z2548,Z3639⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3876,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1040,(R u37 Z1910 37),Z2863⟩,⟨Z403,Z1213,(R u121 Z2093 121),Z3200⟩,⟨(R (R Z588 u28 28) u44 44),(R u91 Z1428 91),Z2367,Z3491⟩,⟨Z822,Z1637,(R (R Z2616 u52 52) u59 59),Z3707⟩⟩,⟨⟨⟨Z155,(R (R Z4076 u60 60) u124 124),Z155,Z155⟩,(R u21 Z1085 21),(R u37 Z1960 37),Z2909⟩,⟨Z469,Z1230,(R (R Z2166 u108 108) u122 122),Z3310⟩,⟨(R u79 Z656 79),Z1496,(R u63 Z2399 63),Z3525⟩,⟨Z923,Z1732,(R u100 Z2689 100),Z3746⟩⟩,⟨⟨(R u100 Z185 100),(R u21 Z1140 21),Z2009,(R u121 Z2941 121)⟩,⟨(R u78 Z502 78),Z1296,Z2276,Z3333⟩,⟨(R u79 Z765 79),Z1533,(R (R Z2460 u44 44) u64 64),Z3608⟩,⟨(R (R Z960 u17 17) u27 27),(R (R Z1787 u33 33) u36 36),Z2792,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3832,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1015 u28 28) u52 52),(R u37 Z1873 37),(R u63 Z2826 63)⟩,⟨(R u79 Z343 79),Z1192,Z2052,Z3178⟩,⟨(R u79 Z551 79),(R u91 Z1385 91),(R Z2351 u14 14),Z3432⟩,⟨(R u79 Z809 79),(R u91 (R u79 Z1585 79) 91),(R (R Z2563 u52 52) u58 58),Z3649⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1933 101),(R Z2883 u64 64)⟩,⟨(R u1 Z408 1),Z1217,(R u121 Z2106 121),(R Z3207 u122 122)⟩,⟨Z605,(R Z1446 u124 124),(R u78 Z2371 78),Z3505⟩,⟨Z897,Z1647,Z2642,Z3713⟩⟩,⟨⟨⟨Z172,(R (R Z4145 u60 60) u124 124),Z172,Z172⟩,(R u85 Z1106 85),(R u37 Z1971 37),(R u57 Z2924 57)⟩,⟨Z479,Z1235,Z2170,(R (R Z3315 u124 124) u127 127)⟩,⟨(R u78 Z705 78),Z1507,(R u79 Z2415 79),Z3545⟩,⟨Z927,(R u100 Z1750 100),Z2764,Z3758⟩⟩,⟨⟨(R (R Z269 u5 5) u14 14),(R u85 Z1156 85),Z2025,(R (R u121 Z2945 121) u122 122)⟩,⟨Z509,(R (R Z1312 u28 28) u58 58),(R u37 Z2287 37),Z3351⟩,⟨(R u79 Z772 79),Z1539,Z2475,Z3612⟩,⟨(R u91 Z970 91),(R u100 Z1798 100),Z2796,Z3787⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
