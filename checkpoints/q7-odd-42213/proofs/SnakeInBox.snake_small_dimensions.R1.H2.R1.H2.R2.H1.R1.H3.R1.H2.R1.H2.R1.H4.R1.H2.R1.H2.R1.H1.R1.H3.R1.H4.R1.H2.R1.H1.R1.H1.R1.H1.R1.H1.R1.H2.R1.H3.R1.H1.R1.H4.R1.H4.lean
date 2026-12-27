import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2693848 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136353804124246) (lf 57349) (lf 57349)) (lf 8781505959783715618958) (lf 990910679573102740) (lf 3178789)) (node (lf 9961593105864873598982) (lf 4362575931) (lf 53332690001951) (lf 3277139)) (node (lf 18790662152) (lf 1613893) (lf 16712081637) (lf 3416479)) (node (lf 8412490009117514285188) (lf 15906611405) (lf 16712130791) (lf 13087604776))) (node (node (node (lf 1409359877) (lf 16107044971) (lf 1409359877) (lf 1409359877)) (lf 106114751766673) (lf 14564384981) (lf 3309867)) (node (lf 1204243) (lf 4362592315) (lf 122609976598687) (lf 3375457)) (node (lf 1279055281267048460) (lf 12027664488512300269574) (lf 1958123) (lf 13087408144)) (node (lf 1333091880732508196) (lf 16040714383) (lf 25502122044) (lf 125356405981236))) (node (node (lf 1543577607) (lf 1482805) (lf 14832853147) (lf 3506487)) (node (lf 434197) (lf 1441187619047702576) (lf 9445746397716005126304) (lf 3424615)) (node (lf 8191210140627843104910) (lf 1712325) (lf 7584211047) (lf 125354929586206)) (node (lf 1925307) (lf 132506252353741) (lf 141303889002688) (lf 14227767363))) (node (node (lf 1140924423) (lf 170428463464486) (lf 6241820749) (lf 3211591)) (node (lf 253975) (lf 141300197630113) (lf 1892455) (lf 3359091)) (node (lf 29140078370853) (lf 1053962173398220994) (lf 1657386792661942320) (lf 14362632278)) (node (lf 3288719399) (lf 14698602707) (lf 3211535) (lf 16643981379)))) (node (node (node (node (lf 1106053) (lf 15772418144) (lf 1106053) (lf 1106053)) (lf 62126769446959) (lf 1540282755446358038) (lf 3211559)) (node (lf 113810124972175) (lf 4362575925) (lf 6376087639) (lf 3490133)) (node (lf 6107160603) (lf 11953940561512599404548) (lf 16711983273) (lf 3539325)) (node (lf 2751782919) (lf 1695823) (lf 3080313) (lf 125355600674856))) (node (node (node (lf 4630683653) (lf 136355548954736) (lf 4630683653) (lf 4630683653)) (lf 132504104607889) (lf 16711885015) (lf 3211569)) (node (lf 5570224147) (lf 532543) (lf 1585320401457348688) (lf 3490145)) (node (lf 1302559) (lf 13893165191) (lf 7584194661) (lf 125353990062096)) (node (lf 11879653543) (lf 53331750412305) (lf 7449862207) (lf 131953475846196))) (node (node (lf 4764917767) (lf 1387141674136125460) (lf 1810525) (lf 3408193)) (node (lf 5704687637) (lf 106115691421873) (lf 106993846205060452603936802) (lf 3309933)) (node (lf 123708011454623) (lf 745549) (lf 7584210991) (lf 131951999451166)) (node (lf 3288702989) (lf 132506252353681) (lf 3227907) (lf 15033172035))) (node (node (lf 2751602697) (lf 1396149972701069334) (lf 123709890928845) (lf 3162443)) (node (lf 712727) (lf 9445602264933595480224) (lf 1612349146651181126) (lf 3252619)) (node (lf 55528894308389) (lf 7315529805) (lf 811091) (lf 15435874339)) (node (lf 4228243495) (lf 51132995510293) (lf 3408153) (lf 125358553464916)))) (node (node (node (node (lf 1204359) (lf 15301697636) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 135804653068439) (lf 3408169)) (node (lf 10035244958226898321416) (lf 532541) (lf 6375989279) (lf 3490135)) (node (lf 102265185853586) (lf 14295801989) (lf 1974441) (lf 3441023)) (node (lf 6912532487) (lf 6375989319) (lf 3080313) (lf 131952670539816))) (node (node (lf 10000343173) (lf 434227) (lf 16711950553) (lf 3424565)) (node (lf 14161191059) (lf 4228341791) (lf 193520556818512) (lf 3342691)) (node (lf 10551960982613777399830) (lf 127008023109831) (lf 7584194605) (lf 10940039198)) (node (lf 10994736881380318609442) (lf 12396644407632502292496) (lf 210014103650366) (lf 117660629778496))) (node (node (lf 11208302727) (lf 101716973625493) (lf 6241869909) (lf 3522881)) (node (lf 117110136283269) (lf 106115557171377) (lf 59930162274341) (lf 3309935)) (node (lf 319523) (lf 1679555) (lf 1080995317913796782) (lf 12080930868)) (node (lf 7315365933) (lf 5704933395) (lf 3350935) (lf 15435874371))) (node (node (lf 9731907717) (lf 136902151184553) (lf 121510666338508) (lf 3293515)) (node (lf 118208171532435) (lf 565315) (lf 9076870067985174806694) (lf 3449251)) (node (lf 88253503491431971867082756) (lf 5167947789) (lf 2056439) (lf 1925283)) (node (lf 7449600047) (lf 12544200348022960848916) (lf 3522841) (lf 131955623329876)))) (node (node (node (node (lf 1597587) (lf 15435915366) (lf 1597587) (lf 1597587)) (lf 91882494582086001678942224) (lf 9076770979996205891734) (lf 3522857)) (node (lf 114910844559503) (lf 106115557187765) (lf 123710025162959) (lf 3211615)) (node (lf 4093812749) (lf 8412670172895966150788) (lf 893035) (lf 86871082516496)) (node (lf 26940786663461) (lf 100949364644900102929432590) (lf 138004414546106) (lf 13087703092))) (node (node (lf 13221666949) (lf 417811) (lf 12765570287955625000986) (lf 3359031)) (node (lf 172051) (lf 106115691307167) (lf 141302345441441) (lf 3457381)) (node (lf 122606352326807) (lf 1630405) (lf 1080994218402152620) (lf 13087522846)) (node (lf 1925293) (lf 132506252353743) (lf 141303956119745) (lf 12885778496))) (node (node (lf 11208417415) (lf 846776247694688404) (lf 6510321749) (lf 3227973)) (node (lf 2080563219) (lf 141300197728417) (lf 13134568224772871192612) (lf 3441009)) (node (lf 1368227) (lf 1794255) (lf 62129856716849) (lf 1597603)) (node (lf 15906218149) (lf 102157552558725185994768402) (lf 3514795) (lf 1597547))) (node (node (lf 5167489029) (lf 4094124083) (lf 6510338139) (lf 3178833)) (node (lf 153933104447496) (lf 1614019) (lf 1974503) (lf 3187075)) (node (lf 125906229469349) (lf 14027432133) (lf 1859795) (lf 16644333688)) (node (lf 12819243183) (lf 990910679573217476) (lf 3490077) (lf 126458199326806))))) (node (node (node (node (node (lf 286725) (lf 125359358771296) (lf 286725) (lf 286725)) (lf 1450033) (lf 1761367) (lf 3227941)) (node (lf 87420906365063) (lf 4362575931) (lf 6510338127) (lf 3375445)) (node (lf 18790645768) (lf 55531042086981) (lf 1974501) (lf 3441021)) (node (lf 1368103) (lf 14832738445) (lf 16712130775) (lf 116559507521576))) (node (node (node (lf 2483101701) (lf 16108052592) (lf 2483101701) (lf 2483101701)) (lf 132504104607917) (lf 136903762043093) (lf 3326251)) (node (lf 1543675923) (lf 4362592315) (lf 1008928926708908190) (lf 3408225)) (node (lf 1279072875734843412) (lf 12027736546106338197510) (lf 1925347) (lf 116557896908816)) (node (lf 1333088032240467976) (lf 8781650092566125265038) (lf 208914457788476) (lf 126455917625396))) (node (node (lf 2617319431) (lf 33538661834789) (lf 16846151899) (lf 3522871)) (node (lf 696341) (lf 175926223028284) (lf 9445746397715736690848) (lf 3457383)) (node (lf 8191210140627843072142) (lf 1777873) (lf 62129856897103) (lf 126454441230366)) (node (lf 1053944579064430754) (lf 16175079633) (lf 3162371) (lf 14228676692))) (node (node (lf 2751537159) (lf 170428463464470) (lf 761941) (lf 3227975)) (node (lf 5838725143) (lf 7121298999747529801888) (lf 61029808365607) (lf 3391859)) (node (lf 24741763391493) (lf 1679437) (lf 1657386792527724592) (lf 15033720928)) (node (lf 4228259887) (lf 14430134419) (lf 3457297) (lf 16644595832)))) (node (node (node (node (lf 1204357) (lf 131956428636256) (lf 1204357) (lf 1204357)) (lf 35737416605737) (lf 1540278906820018198) (lf 3309863)) (node (lf 113810124955783) (lf 4362575925) (lf 6376087583) (lf 3359063)) (node (lf 10404369013426501148690) (lf 14295867589) (lf 1876137) (lf 3359103)) (node (lf 6912548903) (lf 5436465223) (lf 3080313) (lf 126455112319016))) (node (node (lf 4630814725) (lf 8855301943827497320616) (lf 15101272277) (lf 3326257)) (node (lf 10134659219) (lf 4362592303) (lf 1585320401457348688) (lf 3514795)) (node (lf 52231030431771) (lf 15503909063) (lf 62129722662989) (lf 15771762704)) (node (lf 11879653541) (lf 62128917192781) (lf 25636487262) (lf 136351522422836))) (node (node (lf 4765048839) (lf 1387137825643986964) (lf 53332555817045) (lf 3440961)) (node (lf 3556941829) (lf 141300197744829) (lf 8634112179769926238370) (lf 3342701)) (node (lf 123708011454609) (lf 745551) (lf 7449927759) (lf 136350046027806)) (node (lf 7315267629) (lf 1728595) (lf 3252619) (lf 15033983072))) (node (node (lf 9740061023700435124228) (lf 106115288703145) (lf 1008927827197329612) (lf 3195211)) (node (lf 5838659603) (lf 9445602264933327044768) (lf 1612349146651181094) (lf 3375481)) (node (lf 55528088969221) (lf 5436448781) (lf 811059) (lf 15436374118)) (node (lf 3154436111) (lf 1531274456545771588) (lf 3424537) (lf 126458065109076)))) (node (node (node (node (lf 1335431) (lf 15772450916) (lf 1335431) (lf 1335431)) (lf 62126769446953) (lf 9076798002144061571270) (lf 3424553)) (node (lf 10035389073414974177288) (lf 4094074925) (lf 105784551419033653416149022) (lf 3539287)) (node (lf 119859250946194) (lf 125908377247941) (lf 2039977) (lf 3473791)) (node (lf 88859811084653856798556166) (lf 7449731143) (lf 3080313) (lf 136350717116456))) (node (node (lf 11074084997) (lf 3959857203) (lf 1794139) (lf 3473717)) (node (lf 10403111059) (lf 516143) (lf 193520556802128) (lf 3375461)) (node (lf 10551960982613777367054) (lf 127008023044231) (lf 7315693645) (lf 92369580261406)) (node (lf 1433773) (lf 12396716465226540220432) (lf 210014103650366) (lf 123158187999296))) (node (node (lf 13355786375) (lf 846777897163571364) (lf 761947) (lf 3547567)) (node (lf 98966046916740) (lf 106115557171361) (lf 1603340847750594628) (lf 3342703)) (node (lf 417827) (lf 1794253) (lf 1974385) (lf 12886237248)) (node (lf 11879686309) (lf 6107619411) (lf 3416479) (lf 15436636262))) (node (node (lf 11342520453) (lf 136351858458792) (lf 123160135106764) (lf 3342667)) (node (lf 118208171532423) (lf 581699) (lf 16175128805) (lf 3473785)) (node (lf 88255274378863047984037892) (lf 7315628109) (lf 2023651) (lf 16107044899)) (node (lf 7449468943) (lf 1531274456545656852) (lf 3244315) (lf 136353669906516)))) (node (node (node (node (lf 873787397950718084) (lf 15772467302) (lf 873787397950718084) (lf 873787397950718084)) (lf 91882494649641645491191824) (lf 9076798002144061472918) (lf 3162411)) (node (lf 7674638247921714299016) (lf 106115557138605) (lf 123710025162911) (lf 3244383)) (node (lf 6241296397) (lf 1630279) (lf 909419) (lf 10939924496)) (node (lf 22542605918217) (lf 14966989007) (lf 7315628093) (lf 116560312827956))) (node (node (lf 13221798021) (lf 12550840499) (lf 14967087323) (lf 3408183)) (node (lf 3556941843) (lf 105015844126878) (lf 9445746397716005191888) (lf 3539301)) (node (lf 7010483411371519295630) (lf 1712327) (lf 1080994218401956012) (lf 116558836432926)) (node (lf 1532079) (lf 123709085573265) (lf 141303419248833) (lf 15772155968))) (node (node (lf 13355901063) (lf 846777897163456660) (lf 6510321741) (lf 3293509)) (node (lf 188435) (lf 106115288670369) (lf 1603340847750348836) (lf 3457393)) (node (lf 1466531) (lf 1925327) (lf 62129722499121) (lf 14227767331)) (node (lf 12684992653) (lf 14430150867) (lf 3547567) (lf 1925315))) (node (node (lf 94567664820356) (lf 12685107355) (lf 53332690034719) (lf 3211601)) (node (lf 153933104447496) (lf 1630403) (lf 2040039) (lf 3219847)) (node (lf 99517413499013) (lf 14832771277) (lf 1859763) (lf 98967321215016)) (node (lf 16040468655) (lf 990910679573217428) (lf 3522845) (lf 14362173526))))) (node (node (node (node (node (lf 286727) (lf 126458870415456) (lf 286727) (lf 286727)) (lf 35737416622121) (lf 52232641470535) (lf 3309861)) (node (lf 113809185431687) (lf 4094124085) (lf 53332689936415) (lf 3391829)) (node (lf 2080595987) (lf 55531042021381) (lf 16175112361) (lf 3473789)) (node (lf 3154452519) (lf 15906480269) (lf 16577781975) (lf 117659019165736))) (node (node (node (lf 4630585349) (lf 16643981419) (lf 4630585349) (lf 4630585349)) (lf 106114751733905) (lf 15101272279) (lf 3457327)) (node (lf 5570207763) (lf 4362592303) (lf 1843297) (lf 3440993)) (node (lf 1279072875734843404) (lf 14430101703) (lf 2056427) (lf 117657408552976)) (node (lf 1333091880732508168) (lf 1712209) (lf 208914457788476) (lf 12080472116))) (node (node (lf 4764803079) (lf 33538661720085) (lf 14967070875) (lf 3350935)) (node (lf 3556941829) (lf 175926223028272) (lf 9445746396616225063072) (lf 3506535)) (node (lf 106113677910161) (lf 14564335753) (lf 62129856897071) (lf 10604077086)) (node (lf 3288703013) (lf 15101206673) (lf 3187075) (lf 14362001475))) (node (node (lf 1140924421) (lf 170427658059798) (lf 761933) (lf 3293511)) (node (lf 188423) (lf 9445602264933595545776) (lf 56631493189671) (lf 3424627)) (node (lf 55528357437477) (lf 5436448837) (lf 17248952497) (lf 15301640227)) (node (lf 3288719375) (lf 1744981) (lf 3522833) (lf 117661971955796)))) (node (node (node (node (lf 1335429) (lf 136354475212896) (lf 1335429) (lf 1335429)) (lf 62125695672361) (lf 1540282755446259734) (lf 3326247)) (node (lf 927837190414786694) (lf 4362575917) (lf 6376054863) (lf 3424599)) (node (lf 102815008776339) (lf 13758931077) (lf 2040049) (lf 3383707)) (node (lf 56627600613383) (lf 6376005711) (lf 3080313) (lf 11275165736))) (node (node (lf 78582687194285503361908741) (lf 8855234388183685070992) (lf 136904298930389) (lf 3375413)) (node (lf 10403094675) (lf 4362592287) (lf 193520556818524) (lf 3539297)) (node (lf 52228882882575) (lf 14430036103) (lf 62129722662957) (lf 131951059927056)) (node (lf 368675) (lf 53331750395921) (lf 25636487230) (lf 13087801408))) (node (node (lf 9597689991) (lf 1387141674136010772) (lf 6510321755) (lf 3473729)) (node (lf 5704687637) (lf 106115691389105) (lf 1876069) (lf 3211631)) (node (lf 105563922088080) (lf 12175328519692063703106) (lf 7449927727) (lf 11274616867)) (node (lf 4094009381) (lf 5839167571) (lf 3293443) (lf 15301640259))) (node (node (lf 9731907719) (lf 136902151184565) (lf 123160135155924) (lf 3244363)) (node (lf 5838725143) (lf 9445602263833815416992) (lf 1612345298024710182) (lf 3408249)) (node (lf 55528894341157) (lf 6241755205) (lf 679987) (lf 876579)) (node (lf 7449468967) (lf 1531274456545771540) (lf 3473689) (lf 14227955796)))) (node (node (node (node (lf 1597575) (lf 131956697071716) (lf 1597575) (lf 1597575)) (lf 62125695639569) (lf 8191327264458147414166) (lf 3457321)) (node (lf 10035389090457605750796) (lf 499765) (lf 123710025195735) (lf 3391835)) (node (lf 4093861909) (lf 117111747289221) (lf 1117024664420122792) (lf 3506559)) (node (lf 783718705347707014) (lf 7449862223) (lf 17249018103) (lf 105565196386356))) (node (node (lf 13221601413) (lf 3557187603) (lf 6376104027) (lf 3506485)) (node (lf 7748434236364146507923) (lf 516127) (lf 141302345490653) (lf 3391845)) (node (lf 88521357615255) (lf 8486466157489704943750) (lf 7315693613) (lf 98966650126366)) (node (lf 1417379) (lf 15101206735) (lf 141303956250849) (lf 125357211287616))) (node (node (lf 10134610055) (lf 846777897163571348) (lf 53332555767885) (lf 3178821)) (node (lf 116558232961156) (lf 141300197728441) (lf 1603340847750594596) (lf 3375473)) (node (lf 811043) (lf 1925325) (lf 62129856946257) (lf 548899)) (node (lf 12684992677) (lf 5839151123) (lf 3449251) (lf 876611))) (node (node (lf 11342585993) (lf 136352328261800) (lf 1826911) (lf 3391821)) (node (lf 86871553228934) (lf 680003) (lf 16711999717) (lf 3506553)) (node (lf 88255274414894044026257412) (lf 7315496973) (lf 2023635) (lf 16107462768)) (node (lf 91277957943850287122137102) (lf 119311307530389) (lf 3293467) (lf 123159664394326)))) (node (node (node (node (lf 1089541) (lf 131956831289446) (lf 1089541) (lf 1089541)) (lf 106114751783057) (lf 9076798001593970114710) (lf 3195179)) (node (lf 7674638256168252850316) (lf 105565801365676) (lf 123710025097375) (lf 3293535)) (node (lf 6241624085) (lf 56630687948871) (lf 876643) (lf 92368640737296)) (node (lf 26940786663433) (lf 14966972615) (lf 25502253148) (lf 117659824472116))) (node (node (lf 7231862348606289805445) (lf 12148170899) (lf 14832853203) (lf 3424567)) (node (lf 5704425491) (lf 1581121) (lf 8302034753247350751392) (lf 3359079)) (node (lf 8191075032088930599054) (lf 1777863) (lf 1067481769849749676) (lf 117658348077086)) (node (lf 1925295) (lf 15101206733) (lf 141303889133792) (lf 131954281152576))) (node (node (lf 13356032135) (lf 4228276263) (lf 6510321741) (lf 3342661)) (node (lf 5838659603) (lf 141300197695665) (lf 15369543845) (lf 3482023)) (node (lf 1859747) (lf 1794243) (lf 1657386792662171728) (lf 14228414548)) (node (lf 15906349229) (lf 14698586323) (lf 3383707) (lf 16107044931))) (node (node (lf 112161729912964) (lf 12819325083) (lf 53332690001999) (lf 3244369)) (node (lf 18790662164) (lf 1728707) (lf 16711999657) (lf 3375485)) (node (lf 125906229502117) (lf 14832738501) (lf 1728691) (lf 105564391079976)) (node (lf 12819226767) (lf 972894631594852500) (lf 3490079) (lf 15772336214))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033262176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62125695688745) (lf 1540282755446358086) (lf 3326245)) (node (lf 96217938927759) (lf 499771) (lf 6510338079) (lf 3424597)) (node (lf 3959676955) (lf 11953868503918561476612) (lf 2040037) (lf 3506557)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 2039929) (lf 123156577386536))) (node (node (node (lf 2483200005) (lf 16644923512) (lf 2483200005) (lf 2483200005)) (lf 132504104607913) (lf 136904298930391) (lf 3178801)) (node (lf 3422740499) (lf 4362592287) (lf 53332690051153) (lf 3473761)) (node (lf 1279072875734794252) (lf 15503843527) (lf 1941613) (lf 123154966773776)) (node (lf 1333091880732491784) (lf 62128917192783) (lf 208914457788476) (lf 15772057652))) (node (node (lf 2617434119) (lf 1387141674136125476) (lf 9224371956933029675162) (lf 3375425)) (node (lf 5704425477) (lf 175926223011888) (lf 6913040483) (lf 3539303)) (node (lf 123705863954577) (lf 972891882010476680) (lf 7584211023) (lf 15771877406)) (node (lf 4094042157) (lf 16174948497) (lf 3195139) (lf 14362894422))) (node (node (lf 2751537157) (lf 170428463366166) (lf 123709890978005) (lf 3342663)) (node (lf 5838659591) (lf 9445602264933595545760) (lf 61029808136231) (lf 3539315)) (node (lf 29139809902597) (lf 6241787981) (lf 9445818464107209818288) (lf 15302156388)) (node (lf 7449485359) (lf 51132995625029) (lf 3375385) (lf 123159530176596)))) (node (node (node (node (lf 1597573) (lf 126459138850916) (lf 1597573) (lf 1597573)) (lf 35737416605713) (lf 12617996332616565440534) (lf 3375401)) (node (lf 1187857) (lf 4362575917) (lf 6376054815) (lf 3473751)) (node (lf 120407194820755) (lf 15369674949) (lf 16712081577) (lf 3408255)) (node (lf 6912598055) (lf 7449747535) (lf 3080313) (lf 15771959336))) (node (node (lf 9463472261) (lf 1466419) (lf 16711885013) (lf 3391797)) (node (lf 12013707411) (lf 516155) (lf 1585320401457348688) (lf 3309923)) (node (lf 10551816850382935736334) (lf 15503777927) (lf 7584194637) (lf 136349106503696)) (node (lf 385059) (lf 62128917192721) (lf 25636356158) (lf 116561118134336))) (node (node (lf 10134560903) (lf 99517816152213) (lf 6510321755) (lf 3506497)) (node (lf 117110136283283) (lf 141300197744825) (lf 55531981545509) (lf 3285391)) (node (lf 303139) (lf 1695949) (lf 110620845065368920025317422) (lf 11275624488)) (node (lf 7315234853) (lf 6107603027) (lf 3326211) (lf 15302418532))) (node (node (lf 11342520455) (lf 136901614280873) (lf 123160135155916) (lf 3260747)) (node (lf 5838659591) (lf 1597507) (lf 1612349146650951718) (lf 3424633)) (node (lf 55528894275589) (lf 7315497029) (lf 203416228479026) (lf 1335403)) (node (lf 4228243471) (lf 1531270608053633044) (lf 3490073) (lf 15772319828)))) (node (node (node (node (lf 1335443) (lf 136354743648356) (lf 1335443) (lf 1335443)) (lf 62126769446929) (lf 9076798002144061571222) (lf 3506473)) (node (lf 10035389090457605734408) (lf 499757) (lf 123710025195679) (lf 3440987)) (node (lf 6241624091) (lf 125908377182341) (lf 1925227) (lf 3539327)) (node (lf 1384489) (lf 7449731087) (lf 1153058410315055288) (lf 12080144436))) (node (node (lf 11074183301) (lf 483379) (lf 6376087635) (lf 3522869)) (node (lf 1220629) (lf 106115691405471) (lf 123710025212065) (lf 3424613)) (node (lf 88521357582479) (lf 14564253893) (lf 110016382146554406048989228) (lf 105563719991326)) (node (lf 1532077) (lf 14027448465) (lf 141303956250817) (lf 126456722931776))) (node (node (lf 11208351879) (lf 828761849185206420) (lf 6510321749) (lf 3195205)) (node (lf 1237015) (lf 141300197728433) (lf 1603336999258325028) (lf 3408241)) (node (lf 1351843) (lf 1695939) (lf 62129856946225) (lf 1335363)) (node (lf 11611185293) (lf 6107586579) (lf 3457285) (lf 1925187))) (node (node (lf 756683911430455428) (lf 4228358203) (lf 53332690034775) (lf 3359055)) (node (lf 1543675913) (lf 811075) (lf 1892581) (lf 3539321)) (node (lf 99517413531813) (lf 100344827939109294114897932) (lf 2023603) (lf 16643981347)) (node (lf 11879702695) (lf 121510330671253) (lf 3391773) (lf 125358687682646)))) (node (node (node (node (lf 872488965) (lf 136354877866086) (lf 872488965) (lf 872488965)) (lf 132504104607919) (lf 123709622509781) (lf 3244331)) (node (lf 7674638256168252850312) (lf 1564735) (lf 122610245099679) (lf 3318163)) (node (lf 6241624077) (lf 56630687883271) (lf 1941739) (lf 98965710602256)) (node (lf 26940786647049) (lf 16040845519) (lf 25502253116) (lf 123157382692916))) (node (node (lf 1105927) (lf 12550824083) (lf 16846135515) (lf 3473719)) (node (lf 172037) (lf 35738356260913) (lf 9445746397716005191840) (lf 3408231)) (node (lf 8191210140627843104918) (lf 1630345) (lf 1957999) (lf 123155906297886)) (node (lf 1532067) (lf 14027432081) (lf 141303889133760) (lf 136352327729216))) (node (node (lf 1122313) (lf 4228177943) (lf 794717) (lf 3162439)) (node (lf 2080563207) (lf 141300197695649) (lf 1062975421309026468) (lf 3539313)) (node (lf 1351717) (lf 1925339) (lf 1657386792662171696) (lf 14362001443)) (node (lf 15906218125) (lf 14295916691) (lf 3178761) (lf 16107724912))) (node (node (lf 1171471) (lf 1548349) (lf 6510338135) (lf 3342673)) (node (lf 153933104447496) (lf 1859779) (lf 1892521) (lf 3391869)) (node (lf 125906229436549) (lf 13758931085) (lf 1126035161941164210) (lf 11274838056)) (node (lf 16040583343) (lf 990909030104334484) (lf 3522847) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x101a415c2a70585 0x1a92416c31d08fa 0x16ba417c5eb0de2 0xf342044831856a) (w 0x20d638086b49067 0x32412448378dae 0x1c3434548398462 0x20f638686389077)) (q (w 0x121c418483f8bce 0x210e38086fe9083 0x211e2ce88458d46 0x14cc22d8849895a) (w 0x18c03380069097 0xacc0c28260909b 0x180430f81730362 0x170c2e485c50b96))) (q (q (w 0x3a407e484f800e 0x214e2a085ac90a3 0xd8403e80850135 0x21560568110810b) (w 0x215e204883b0bcd 0x21662ea87110b5d 0x125c1b0468d8d1a 0x15b4204485b893a)) (q (w 0x217e118826290bb 0x1c2a430c3cd07d9 0x219637e88638e1a 0x3b4247868d0811) (w 0x15d420d4867879a 0x12641928415882a 0x21a618883fc8837 0x210c36b486b81a2)))) (q (q (q (w 0x21be2ae859d10db 0x70a438c0c10491 0x13a215bc2b70572 0x1c042fb42b9898e) (w 0x1c2c38686ea8bef 0x163a43ac58d10e7 0x1a9443bc5d50dde 0x1d2c0a487be90f3)) (q (w 0x1c04324487b901a 0x21fe37d866a90fb 0x1c2c440c70d0d41 0x1774370856e9107) (w 0x177438585ae8dc3 0x1bc431848858c8e 0x221e41e862c8c63 0x1a8c444c7010d09))) (q (q (w 0x2206440868a9117 0x193c446c6ab0d51 0x224643e862e911f 0x1682449c32b0831) (w 0x8412548958e0e 0x22663788686912f 0x163a44dc30b07f1 0x1a1444ec5d30dda)) (q (w 0x70a44fc3cd07de 0x55c0bb81791026 0x228e19684149143 0x192a452c2a90b5d) (w 0x22a616288a790ee 0x1c2c2ee86470589 0x22b638686fc9157 0x18ba457c83d0c8d))))) (q (q (q (q (w 0x2276118824b113a 0x7ae0f781eb04c1 0xb120f7c30b0801 0x22ce45388b18552) (w 0x92a45ac63904c1 0x1c3436a48b78462 0x17e62ec85f89173 0xd34310869f0ce1)) (q (w 0x160c2cb48bb8362 0x33c11e8254917b 0xe5e1cb85aa917f 0x188e0d885d10c45) (w 0x230631787010dd9 0x12c2461c56b09ad 0x15042d848c588fe 0x23260e981c2918f))) (q (q (w 0x6a465c7010c5d 0x10623f1c7790fc6 0x150443748cd865a 0x1aac34448cf8a52) (w 0x234637886ee8d13 0x222437648d38c96 0x235e38686bc91ab 0x15b41f748d98d66)) (q (w 0x188631081b091b7 0x16b445cc8b90e15 0x22ae455885291bb 0x1ce639887390035) (w 0x924318c6310e05 0x30422f82950b42 0x1bc438148df8462 0x238e31885a091c3)))) (q (q (q (w 0x1924472c2a90585 0x8c4124862f0ba6 0x239e22f85a08c5f 0x1682474c5270b3d) (w 0x110c2cc48eb8892 0x9820ddc1bd0376 0x14a43f848ed8552 0x115c3d787e90b6e)) (q (w 0x1bfa477c5a10b3e 0x21fc366487d90fa 0x18f2366c54f069a 0x18f242cc26110b2) (w 0x172231ec7110de2 0x1c30f88f18dd2 0x184e378861291e7 0xd3400388f10cd9))) (q (q (w 0x174c37f85a091e3 0x23de42285a091eb 0x8c412348f98966 0x23f6374866c91f7) (w 0x98245ac5dd1169 0x8c413048ff8ad6 0x240e0b484d69203 0x173a482c8830b5d)) (q (w 0x8f405a45cf8ba2 0xfac2b484d28ba3 0x1ad62e986850d6a 0x12b2348c6ab0d21) (w 0x5a40d0490788fe 0x177435084ac9213 0xaa4480468b8d16 0x24362b483ee9217)))))) (q (q (q (q (q (w 0x12ca487c16909b5 0xb0a422c59d108a 0x12b2448c2491122 0x84c16248f791ee) (w 0x244e43e859e9223 0x245e1458915858e 0x12b248cc5310b3d 0x2476350891b88be)) (q (w 0x17c248fc8430bd1 0x248608185f18bb6 0x245e1098529122d 0x1c0a491c3af0961) (w 0x172400349259132 0xa542d049278b96 0x175434383ec9253 0x168412487030ada))) (q (q (w 0x15b41f645d591c6 0xaa448846878496 0x2446034810091c7 0x1752495c0d704cd) (w 0x1b4a496c0c90516 0xdbc2ce492f8c46 0x24ce14882c29263 0x190a30cc5db0c31)) (q (w 0x24de13089358bb6 0x6c22edc5db0c6d 0x30c08148f391e6 0x187e30f81b09273) (w 0x24ee2ce892507d9 0x70a336c66d0699 0x1b7436d493d8532 0x24fe06183ec8db7)))) (q (q (q (w 0x9524a0c8350c21 0x32412541d583aa 0x177438588a49287 0x251e1178258928b) (w 0x17262e585c91099 0x12b22e5c0e104cd 0x20fc080484d88b2 0x22242f4494984ce)) (q (w 0x17142e180069297 0x171622c83f28b87 0xfb24a6c2b50b95 0x30c07e494f88b2) (w 0x185636e861492a3 0x252c07e49538bda 0x23d4324495587da 0x4024acc8e512af))) (q (q (w 0x1bc42f5495b81ca 0x3f44aec64b0bd7 0x258605b80fc92bf 0x9924b1c2a704cd) (w 0xa8c49749658ada 0x16ac2d781f10a9e 0x5660ac8194925f 0x4020cac23104c9)) (q (w 0x11241fd496780be 0x15642584969816e 0x25964b2840a92d7 0x2576163895d0201) (w 0x17662ec86a9120d 0x1aa6148845f12b1 0x174e2e986ff0b39 0x117c2ce46ff8a52))))) (q (q (q (q (w 0x25b60628102920f 0x17762ee863904c9 0x12c231cc475082d 0x1e12440c40d1102) (w 0x2484356496f88fe 0x25c614889589243 0x219a4b9c70d0c1d 0xa5447b4867856a)) (q (w 0x14a42ce497588be 0x25e61ed841692ef 0x25ee29882930b3d 0x21fe1a6887f0d31) (w 0x157a49ec29b1279 0x99a4bec5ab1172 0x3f24bfc2c5115e 0x126c25e4981907e))) (q (q (w 0x261630c81a09307 0xff24afc95f058d 0x1c34359498787b6 0xa5423185d49313) (w 0x262e2b584d48bab 0x18dc35b898d8496 0x1c2438186530de2 0x218449285a08c6f)) (q (w 0x23742af498f88c6 0x102c2b484e891bb 0xb9c10e893c9323 0x118c430499385d6) (w 0x109c45e48618186 0x265605b80fa917b 0xfb24cbc5410b55 0x42445d499988c6)))) (q (q (q (w 0x2624385499b820e 0x262637887108e17 0x22f2216c42d0b2d 0x238435b499d8b72) (w 0x268624c8412933f 0x268e1f084950825 0x1af207dc5f101f5 0x13ac2cf88ad915a)) (q (w 0x195a4d2c4c70a52 0x60412946578df6 0x22ea4d3c1b70476 0x16824d4c54b0a9a) (w 0x15a427649ab88c6 0x157c37886d8935b 0x122445d46d98d82 0xda429882af0566))) (q (q (w 0x157c2d685ab071a 0x1bc436a87110ac2 0x13bc35e86c10e1a 0x13aa4d7c5410316) (w 0x269236cc5290db2 0x150436c49a58a82 0x123c41846d9898e 0x1bc438885b29363)) (q (w 0x20dc2af49b38d82 0x26de2a084e8936b 0x9a24dcc5410abd 0x13ac329856b0c86) (w 0x123c4d889b30e2e 0x1312134c2b501da 0x1bc435b4643877a 0x16944cf84d48d6f))))))) (q (q (q (q (q (q (w 0x208a4ddc53502ca 0x262436049bd8a1a 0x1e9c42d87349313 0x88c15b485b8f32) (w 0x1b0a4dfc2e705da 0x126c26146c38dba 0x26ee14b89ba9383 0x167a35ec9730d79)) (q (w 0x1b7435c49738a52 0xadc0fb82ea8d73 0xada0fbc29b127a 0x270e17382ed0442) (w 0xadc10e80870401 0x270c14d893d03ee 0x168447086ee83ef 0x26b420542018b12))) (q (q (w 0x238641d86ea8ddf 0x10224d6c4630401 0x16ba4e2c58911c2 0x107c4bc49c790ea) (w 0x162446a83ec92f3 0x1faa4e4c3cd11ab 0x1fe24e5c7f10a82 0x13aa4e6c7eb079a)) (q (w 0x7e446449cf8a82 0x1c04342899883f3 0x1a161e685890dda 0x158a464c8e10b11) (w 0x1672470c59d10da 0x15ec1294925924a 0x173e2e7800693a3 0x10524e9c18b103d)))) (q (q (q (w 0xa7c17349d5892a 0x150413449d784fe 0x2766041809e84d3 0x95a4edc4c709d5) (w 0x194c32841d583aa 0x277626384ec8ca3 0x95c1fe830f0301 0x263e061898e93bf)) (q (w 0x27860a482b705d5 0x278e008800901a9 0x17fa360c6f10d81 0xc6c1a345ff8ca6) (w 0xd3447e865893cb 0x14a429788fd8612 0xa6c11182ec93cf 0x166629285988537))) (q (q (w 0x154219ac2fb0669 0xbfc26545518a42 0xc6617c83188997 0x14ea20dc4250835) (w 0x147c29c453b8a3e 0x14f628f853c8a73 0x7e20c0c1570301 0x146429b41f982ae)) (q (w 0x64e0a881928a6f 0xc221ecc2f507b1 0xbcc190430985e2 0xc8e17983228643) (w 0xc1a0b8c14f02e1 0x146c2a7430785e2 0x132628e84c88a9f 0x5d20b9c14f02e5))))) (q (q (q (q (w 0x3342ea4175829e 0x269e0df89a68bab 0xe5a4e1c1451385 0x14644f34397891a) (w 0x26a628d89a893cf 0x2120fbc14503ed 0x53c4274085802a 0x17362e68006909f)) (q (w 0xb2003c5c7000d 0x186c0d8402d8bae 0x6c630e81b08b8f 0xd320fac62503e9) (w 0x19ac1a645d78cd2 0x1876337834c8c37 0xd32312c6710699 0x19d41bb434d8ce6))) (q (q (w 0xe6633b839886ef 0x10e21ecc68107b1 0x1a5c21c46698d2a 0x19ae35884c88873) (w 0x15ba264c6af0991 0x1b942b7466f8dc6 0x15be373856e8ce3 0xdda1ccc70d0731)) (q (w 0x1c0433443778e02 0x19be380866e8cd3 0xb22f1c6dd0bc5 0x1b740fa402d8dba) (w 0x19c6378867083eb 0x17f22f7c6ab0bdd 0x194c2fd45fd8d56 0x179632985e48bf7)))) (q (q (q (w 0x171a329c6f90cbd 0x1be42eb45c78df2 0x1e37d80068baf 0x186a0d8c6fb0361) (w 0x1ba4301461b8df6 0x196637486588c07 0x187232fc6e90cc5 0x1a7c2fa461d8d9e)) (q (w 0x196e34f865a8beb 0x1a72331c69f0cc9 0x1a7c2e646658d3e 0x189634f86248b9b) (w 0x1832303c6450c0d 0x1914315460d8c8a 0x19163ed801a8c57 0x6a1abc3570035))) (q (q (w 0xbe400d42fd85fa 0x19ce3ec801a85f3 0x6a177c2ef0035 0xbfc00d42fb85f6) (w 0xd461a8801a85ff 0x6a1aec35d0035 0x1f3c00d46758f02 0x1a063e1801a8cef)) (q (w 0x6a34ac7ad0035 0x1f1c00d46978fbe 0x1a7e3e9801a8d3b 0x6a355c7cb0035) (w 0x1c8400d46af8f32 0x6600c83608037 0xd82358c75906c1 0x541b0400f801e)))))) (q (q (q (q (q (w 0xd863b886b0802b 0x132a322c7710c89 0x1dbc33944cb82ba 0xbbe3ab82ee8ce7) (w 0x19aa17fc15d05fd 0x554264466b82aa 0x19d63a786748993 0x1a0233bc7670ced)) (q (w 0x1d4c34a46818eba 0x1a5e3ba86968d2b 0x1a7a34ec7610d39 0x1d8c355469f8ed6) (w 0x1abe3a886ae8d57 0x279a00dc71b0035 0x2404246b185e2 0x1b3e0b4898c810b))) (q (q (w 0xb1a36ec52709bd 0x230c12346e3914e 0x8cc47946e582d2 0x9341248167046a) (w 0x232c41a86e48467 0x5400c87e28dcb 0x91a373c827001e 0x1c0c2ed86b71316)) (q (w 0x5a4294859f0e12 0x1c5c49a82628dd3 0x25cc08b859c8de3 0x1c3c2ff88430262) (w 0x123c15a89b10e2e 0x230412441178a52 0xff237cc2310b16 0x234c16146fb8602)))) (q (q (q (w 0x1e8a380c2ad0b1a 0x1c02386c7a90a82 0x8bc131471b8522 0x1d6606b84188e43) (w 0x8ec3b8c03704a5 0x19541834781934e 0x192442189728f33 0x23c23d6c213058e)) (q (w 0xfca3e1c3d1079e 0x1f2e08187c79296 0x1f0a3e7c4590186 0x236c12447d380c6) (w 0x23ca3ecc8cb1112 0x238a3edc187031a 0x1f7e2c986f70ca2 0x1e0611d878104a9))) (q (q (w 0x229e110821d0385 0x13aa460c0db124d 0x230e26385410316 0x16ba469c32b09e1) (w 0xeac1a648db88f2 0x11e42d548e3874e 0x16b24c5c55911c6 0x2fc08145598ab2)) (q (w 0x269e0c589da931b 0x69223dc47b0959 0xb1a4f3c10104be 0x146c2af49e98426) (w 0x53c0d049eb8a32 0x3c405a49ed82a2 0x229c39749ef87c6 0x279a4f8c779104e))))) (q (q (q (q (w 0x1f4a4f3c6190be2 0x30c08183ed00ce 0x3844a847d388b2 0x5ac29588f092a3) (w 0x27ce07285ce91e3 0x40c08080c7017a 0x36c05e80fc93eb 0x19c03185ce93ef)) (q (w 0x27d64fb89f513f3 0x12c422a84830699 0x27d44fdc8e30966 0x236c44184ac93fb) (w 0xd324ffc44b08f2 0x158c2b0852b0a8e 0x27f447186a70db6 0x36c13146a793ea))) (q (q (w 0x61431185cf046e 0x6940b581650312 0x8e41314a01834e 0x27e45004a0381b6) (w 0x27ec30a89f99406 0x17b42f5883d0d4a 0x1a964ff86a70bce 0x164c353c6150de5)) (q (w 0x28063bb89ed0b27 0x112c502c4790959 0x112e225847a940f 0x36605e80d901f9) (w 0x98a23dc9050959 0x20f41f689058ada 0x3f42f485e71112 0x281c4fd4a0981c2)))) (q (q (q (w 0x113e2278a0493f7 0x74c0c04a0b91c6 0xdfe1bf807c83a7 0x3f2506c54113b5) (w 0x187a507c0db0172 0x13b22e4c9e70b92 0x11d42d74a118316 0x284e2c2832b0826)) (q (w 0xfea2e4c2af0b91 0x127c3734a1581a2 0x2e42e64a178942 0x26de26389b69433) (w 0x3c00a80190d29 0x28760c482649437 0x12ca4ecc06d13b1 0x16ba50fc4590756))) (q (q (w 0x37c08042b18562 0xf9c33740df80c6 0x146428d855c87cf 0x55426a87649443) (w 0x3944604a23829e 0xf6c21084169183 0x15641578622944b 0x38413145599316)) (q (w 0x289e07988a29317 0xfec18880cf0fc6 0x28a61ed842107f2 0x283c08080bf13e5) (w 0x11d451449f38206 0x200425984b10892 0x9840ce89f29453 0x24d42f88237055e)))))))) (q (q (q (q (q (q (q (w 0x156447187170c46 0x1d2a471c20d040e 0x238c2588a29090e 0x1f844128777089e) (w 0x28a629484d291c7 0x28ae17882f70f9a 0x174a516c4570965 0x1d94517c52908ae)) (q (w 0x146422b859c9463 0x27ee4fa89fa9467 0x241a51ac88d0be2 0x10841fd4a378a52) (w 0x1bb44218a369473 0x9dc2d64a378b22 0x11e451dc6250c42 0x156c2594a3d8402))) (q (q (w 0x117c51fc59d0ab7 0x1bb437a888d1086 0x3cc4664a418b22 0x290e2508414919b) (w 0x27b437588631479 0x223425686f70c32 0x168251ec5910dea 0x27ac51e4a45850e)) (q (w 0xeac1d386f30db6 0x223425985550a62 0x181251ec5910dea 0x19c03181750b9a) (w 0x283c0c281a1034a 0x28f42ce4a4793da 0x28f62c886ed1086 0x28f2524c5310b39)))) (q (q (q (w 0x18644218a49148e 0x290451b86f70be2 0x164437688351456 0x1f4a51ec45f0482) (w 0xe9c1d585f11132 0x28fc25987090e06 0x115c3f088250eee 0x1f4c51786a28fa7)) (q (w 0x1fca3e9ca3d102e 0x205c294884711c6 0x134a3e9ca3d0fa6 0x1f8c26380cf0df6) (w 0x21ac195832d103e 0x17c07c46fb87b6 0x1f4e22f87d2908f 0x1f84412877713f5))) (q (q (w 0x1c2438385f1111a 0x3cc3f148e392ee 0x21043a549fb81e2 0x207c2c2841913f6) (w 0x1b6c37d855f0a82 0x1c0c38288630d6e 0x108443589770dfa 0x200447187f307b6)) (q (w 0x1f4c51e88170a52 0x79c2d647d388be 0xbc41f548e383c6 0x14fc2b34a2f85ea) (w 0x28fe05b8102947b 0x18c08080470345 0x189a520c6190be2 0x136a523c21b0b8e))))) (q (q (q (q (w 0x175c33c4a4b8052 0x1f74527c3b3149b 0xcac2094a519042 0x173c32e4a538b0a) (w 0x29561788029060e 0x24d4080819d04c9 0x57c4a34a578be2 0x296628e84d4928f)) (q (w 0xd3252dc54f0b59 0x1464299821b0c56 0x120c2ce88e3038e 0x99a52ec20108f2) (w 0x19ba52fc1e303c2 0x1f5417b8a4704f2 0x238c0e382f50eaa 0x1f56421820114ba))) (q (q (w 0x167252ec1e304c1 0x1a43ea4a618a32 0x54c0a788ed0346 0x28bc1a689f502a2) (w 0x1bdc30c85f1126a 0x298437588631112 0x1bd444684b3071a 0x210c2ce853308f2)) (q (w 0x22ea531c5910dda 0x14fc2b387dd0ee6 0xafc14185c10b5a 0x71c4718203057a) (w 0x153c263866e8b83 0x1b4445d8a3b046e 0x53c0d146d18c4a 0xf643684a3b82a2)))) (q (q (q (w 0x251c33746d18c3a 0x1b4417a82f709ae 0x28c0728a3b14aa 0x1a40818101016e) (w 0x14cc53185c10faa 0x238c13f81c70a4e 0x129410084790b3a 0x1bdc30c85f10fa6)) (q (w 0x29843758863106a 0xe341d286ed1086 0x164437a888d0966 0x1b460e385a68b83) (w 0x1f5629983030d69 0x16724a3c2830b41 0x17042564a638a66 0x29962c886f5111a))) (q (q (w 0x276a533c04909d9 0x40a0f0c1e703c2 0x1bca534c067018e 0x163c26a8a6b8d72) (w 0xc0c3e14a6d898e 0xc0e51783ed07e6 0x1bda533c04714cd 0x163c0808a6f8be2)) (q (w 0x5ac01484d694e3 0x29d61b2830694e7 0x292a53bc4c709a5 0xd241d94a4b82d6) (w 0x97c0d14a798696 0x29f628d85aa94f7 0x4ca53fc2a30b5d 0x16420f2c1e303ca)))))) (q (q (q (q (q (w 0x131c5334a8194de 0x12c41c785aa9507 0x146452c4a858906 0x2a1e0e3859e94b3) (w 0xec17c4a898a6a 0x299622f8a649517 0xf6c07e80b71471 0x27ce03389f29473)) (q (w 0x256a546c0b704b1 0x28943f4495b80c6 0x2a4601381a2951f 0x19c40781030316) (w 0x36c54785cd0b0a 0x256c3e6876501ae 0x8e403385cc9527 0x18845498a570202))) (q (q (w 0x18643e687651022 0xb0a549c5f112b6 0x2a4c54ac2a10502 0x1bdc328820b040a) (w 0x2a41f64a938b22 0x5d452040a9817a 0x188430f85cd0c06 0x9840c58a5a9483)) (q (w 0x290436982a1046e 0x2a4c53489f713ea 0x12b42598475071a 0x24d42f88863111a) (w 0x164437b86eb0dea 0x204412082050416 0x173a520c7cd0eca 0x256c3e6876513e6)))) (q (q (q (w 0x16a413049f381b6 0xc8427684ef0ad6 0x2a3c2c2880f0316 0x256c06b89f30cce) (w 0x42a4f9c38d08ea 0x19f40928a790256 0x99c0e481c70be6 0x1a40ce8a47124e)) (q (w 0x40411b823900ce 0x12cc4f98a5f14ae 0x235c446895b095a 0x1bd449a85f10bf6) (w 0x20442c886f70dd6 0x49652087cd0eca 0x3c00c80150ced 0x1f4c22f81248257))) (q (q (w 0x14dc2ce412594ca 0x1b420e4c21b075a 0x238c0e485f38396 0x18a44fa86cb0966) (w 0x1d943e689f7000e 0x22342f88a6912b6 0x1bac37a884310c6 0x4942c886f70dda)) (q (w 0x1f4c532845f1482 0x5ac03381a6824b 0xf6c21088928393 0x29060cd82648da3) (w 0x2dc52bca8101f9 0x17b430a81a494b7 0x164435381a694cb 0x40c4a981a68d4f))))) (q (q (q (q (w 0x2a0623a89c694f3 0x1052545c1571515 0x2a4e06b8a8f88ea 0x1ad250dc7bb1435) (w 0xeca35ac36506d2 0x18c03489270cfa 0x30c1f6810307a2 0x12cc256838d0d6a)) (q (w 0x22244468a69145e 0x1bdc37686f50be2 0x28063e985911402 0x28be06b831b151d) (w 0x280622f81251401 0x16b2040c0810121 0x2460d081e903da 0x27b452282b30361))) (q (q (w 0xa5c53086f70c32 0x164437688430402 0xf6c2108a12951f 0x113c2eb87c10fa2) (w 0x2440cd89dd151e 0x80452282970362 0x19ec33c86530642 0x235c03180690766)) (q (w 0x18644f686eb10c6 0x2984256838d0dee 0x1bd444684b314c6 0x2462c886ed1086) (w 0x2020cdc1850361 0x178433d83b3030a 0x291410081190336 0x69c0d2804702ca)))) (q (q (q (w 0x17c404881010206 0x1bdc30c89ed0bca 0x298c53084ad071a 0x210c37a888d0966) (w 0x12b424385910dda 0x11e2c886f5111a 0x20628c851d09a5 0x11a048c0e104c9)) (q (w 0x11e22f81250fa6 0x4961fe837d08dd 0x163c0cdc6c30de5 0x11e50080468767) (w 0x16722f0c01905f5 0x27cc256465386d2 0xf9451c845f0966 0x235c37b85f1126a))) (q (q (w 0x164437a888d0dd6 0x189436485368cf3 0x167432981d113e7 0x281c22b84b30402) (w 0x7441b489f29403 0x12b4100859d08f2 0x1fa433c84490966 0x1f344088a851402)) (q (w 0x1bac43186ed1086 0x19e62c886f5111a 0x19b2500c6d30a9d 0x11c33c4a138cbe) (w 0x20bc08040478fa6 0x106423a80d7095a 0x19e61ed84210826 0x28e6102820b0c41))))))) (q (q (q (q (q (q (w 0x6400780150d39 0x283c4934a8f8ffa 0x298c33681c912b6 0x117c25684790b82) (w 0x1fec3e2875f150a 0x210c37b86190be2 0x223437588630dda 0x11c3fb85910dea)) (q (w 0x170632888b0808f 0x251e4a3887d1529 0xb2531c29111ed 0xdac0b580671496) (w 0x256c259892706ca 0x17c435b888d1406 0x1c0c3828707126a 0x22ec299859d0e12))) (q (q (w 0xb6102820b0c3e 0x27e4525c5330699 0x20f442186130b3a 0xb1432386490c96) (w 0xaa42418479005a 0x117c016ca63128e 0x205c3f088250eee 0x277a4a3c0470f7e)) (q (w 0x21ac11e80cf03aa 0x2a5e185834693bf 0xb0a54cc6510585 0x29fc45d4a9b910a) (w 0x2a761e783ea94ff 0x191a49cc5f11271 0x17ca54fc2c5128a 0x25040d14aa19086)))) (q (q (q (w 0x2506263818b09ae 0x14d415782b30c45 0x20f430a859d13f2 0x17a42f385ed1086) (w 0x1af635e81a293f3 0xd3418185331249 0x3dc51285cf0fe6 0x20943bb80d701b6)) (q (w 0x173c52549258fc2 0x17c44218a0f0b3a 0x2902525c6ad0d46 0x1adc26984db0ad6) (w 0x16743848703126a 0x12cc527836906ca 0x1ddc22f89251496 0x18c03387e1104a))) (q (q (w 0x267c269492580d2 0x131c520c3650b3a 0x12cc40f8a4f06d2 0x1ddc4928a4b0b0a) (w 0x18c03387e1104a 0x249640b845f00d2 0x40c4ad80bf1495 0x19e2525c6ad0be2)) (q (w 0x1fcc35b84210df6 0xd942ce87cf0e06 0x292c2598a4f06d2 0x1f844128777011e) (w 0x27d43f9467988be 0x35c2998a25069a 0x17c442181010b3a 0x20943bb86ad0d46))))) (q (q (q (q (w 0x31c3e546fb8fc2 0x289449387f3060a 0x1ddc06b80db01ca 0x8dc13147cb8fc2) (w 0x297c31082af0f9f 0x179c4fc883d1542 0x18943e581010bd2 0x20943bb866d069a)) (q (w 0x19e439747cb8fc2 0x1bec25987cb075a 0x14cc52043ad88be 0x5ac35e84ec8cf3) (w 0x36c07285cf0642 0x188235ec18b098e 0x2a8452f8267055e 0x17a42f389f9107a))) (q (q (w 0x189432f86bd0202 0x1af60c5866d069a 0x1af429986791089 0xeb42c2881f098e) (w 0x1f84412877708be 0x11e424184751002 0x11d42418479124a 0x1f4c0238801102e)) (q (w 0x269c1c984ec875b 0x172237dc18b098e 0xabc1598a47141e 0x218c2ce85af0a6a) (w 0x1a8c35085f11086 0x1ddc22f84ad0d5a 0xaf440b87e1104a 0x10841ed8a528b93)))) (q (q (q (w 0x172603485c88f97 0x14d415782b30c41 0x27dc2ce85af0b9a 0x1a842f8884310c6) (w 0x117c25686ad0d46 0x21163f088250eee 0x13b4492c6670641 0x17c446b89f50df6)) (q (w 0x62c26386ad0d42 0x251c1d685c893eb 0x10522e4c7d3008e 0x13b44a3c0d70636) (w 0x1a842f888d70202 0x20fc4a649f78d5a 0x27dc48d483f8202 0x1f2c40f84c70316))) (q (q (w 0x29a442249f78842 0x246c35685f112b6 0x20fe070883e908b 0x1ab44fa85f112b5) (w 0x211642287f293eb 0x205c2e4880113ee 0x246a4fbc3ad008e 0xc2c1fe80b71242)) (q (w 0x285c42283db0842 0x207c0c5883f0e96 0x27dc40b85c909f2 0x20043e98829075a) (w 0x18f44204047808e 0x115c01643ad929a 0x3645348926805b 0x244c16140d981be)))))) (q (q (q (q (q (w 0x120c23c862481bf 0x120c23c866c8b93 0x20fe22c847a8fa7 0xfea420c8b50c1d) (w 0x1d62422c3db0846 0x223c25647598636 0x19042f780f8916b 0x24864a981009227)) (q (w 0x30c5044953834a 0x264c0ff893c93ef 0x7de0a289c303ee 0x70e111821f0385) (w 0x7fe0ad815704a5 0x1fbc39d81f70e45 0x7dc394421f8eba 0xcb42f042239026))) (q (q (w 0x5434b45e1864a 0x98a391c8230032 0xbea394c647107a 0xf6c4354993819e) (w 0x111418585e093f3 0x2d41fe8a250832 0xf6c11e80cf01e2 0x191c4994a0993f2)) (q (w 0x292e35486949483 0x2894222835508dd 0x3c405a8a09108a 0x292c00b823d019e) (w 0xf6c46689f9094a 0x132a222c5830852 0x62c1d644cb8a46 0x292e39b87b71413)))) (q (q (q (w 0x27f2527c2a9153d 0x84c5274a9f911a 0x2a8e06783fc9543 0xfb22d3c27f0b4d) (w 0x952445c4ad1116 0x62c0d047718ee2 0x27ac3e886a4954b 0x184c36d88c313da)) (q (w 0x191c325864d11ae 0x1a9610982a9058a 0x2a9e40782a91155 0xcb419c8aa305f5) (w 0x1052554c9f907b6 0xa9c4bf492b9256 0xc341df8346854f 0x28243a4430d80e2))) (q (q (w 0x5c07a43bf903a 0x2894209805b1552 0x2a841df4a0987b6 0x111450484751496) (w 0x143427d84290b06 0x1dcc01687f0888b 0xb640a87dd1042 0x1fac525c18b0db1)) (q (w 0xb410986a51543 0x11c28684fb088a 0x13ec0168213154e 0xb602384450a1a) (w 0x230c352c8ad0b39 0x1ef43db852908ae 0x111401687b50f5e 0xb602384fb0a1a))))) (q (q (q (q (w 0x1662222c8cd0d2d 0x2aa41fc81bf087e 0x157a21fc3db0672 0x1b6c26a89db0332) (w 0x2a9e1f182fc915b 0x220e25688830b55 0x121c22b8aab8a82 0x2ab63f48741101e)) (q (w 0x110c49e87810b31 0x11120ddc5250376 0x65c3ba83bf13be 0x1c821dfc9f907b6) (w 0x6ec38b857f126a 0x1dac0708831056a 0x6ee23a84cb0e86 0x230c36187130b55))) (q (q (w 0xeb43a044458a82 0x11d40dd818b088a 0x6ee1ed81971412 0x2aa421f815b0afd) (w 0x117c35243ad87b6 0x19dc34f88c30a52 0x23341d6841901e2 0xf6c4fc83bf0376)) (q (w 0x13ec26585970b6e 0x6ee214858304da 0x19e435e806914a1 0x12b42598a070906) (w 0x2074263845713ea 0x1f7441087730fe2 0x17c454f43ad902a 0x167423c87090e0e)))) (q (q (q (w 0x1da422b85291092 0xefe3f587d11032 0x83421fc5590ab9 0x1f045508529040e) (w 0x27f22acc75b0fda 0x28c45038a2b1466 0x223436a87130ab2 0x1b0c2f888351086)) (q (w 0x1b1c35f86c511ae 0xefe1df85411186 0x15663638a350d89 0x18ec13f884311dd) (w 0x35c33b82650ee2 0x104c20a857d07c6 0xc6c4418475144e 0x156427584ef0ad6))) (q (q (w 0x2ab422b85410316 0x1d943e687e9101e 0x6ec1d683bf1022 0x9b42cb85b709f6) (w 0x10a42c1802d057a 0x84c525402d808e 0xeb628680468377 0x10fa1dfc0e10e79)) (q (w 0x81c10686d50e26 0x230c36c88d70d86 0x10fe294818b0a82 0x10fc3fc84fb008d) (w 0x1fec3fb83ad0ffe 0xb6016875f0f8a 0xc82023c0c31331 0x64413243ad8096))))))))) (q (q (q (q (q (q (q (q (w 0x187c2e688c1087f 0xe2c27445598c42 0x83c163438b871e 0x121624284b08d4b) (w 0x258a35ec1cf02e1 0x31c1f946c581c2 0x21e425646c7860a 0x11cc1a9846c8eb7)) (q (w 0x11ce44686f488db 0x1f23afc45f1091 0xbe04e809f005e 0x1274424c3b50985) (w 0x4f40fe808c91df 0x15044be41fd827e 0x45e076811692c7 0x44a46ec52911b9))) (q (q (w 0x9fc475497d84f6 0x1a8441d840891d7 0x117c3ad49f5895a 0x281e23a8a2693fb) (w 0x60243cc8791099 0xc2226ec03b09ba 0x602504c5c30caa 0x12a20eac25703aa)) (q (w 0x19d2518c58908e6 0x16aa519c0d1019e 0xe5c1cc4a358a8e 0xe662638a28872f) (w 0xfe245cc8b90ab9 0xc3c1fc4a2987b6 0x235c4c84a4b8856 0x52417649919076)))) (q (q (q (w 0x2a7e1d2856094a3 0x1352550c9890b59 0xf4c4fa4aa9898e 0xb1a4fac44d08ee) (w 0x21d42d645f38be6 0x12ec16f84bc955b 0xfb2557c499076a 0x102a558c435086e)) (q (w 0x2ad64648ab381d2 0x1baa55bca6b0b11 0x2aee2c68ab9907a 0x2afe1188abd84c6) (w 0xfea560c2310491 0x3f2561c3f90072 0x118c4ac47c78f8e 0x2a2a563c291158b))) (q (q (w 0x2b2612d8255047a 0x1a322e2c0c30b89 0x2132565c47f0552 0x30c4284acd88fe) (w 0x117c1004acf8be2 0x19444724ad184fe 0x134a569c58d0dee 0xbc456ac58b14d6)) (q (w 0x12f256bc52905ee 0x135a56cc499076a 0x23242054adb94d6 0x224e2c288929193) (w 0x2b7617b82f31421 0x1f7256fc30f07f9 0x14443bf4ad795ae 0x2b8e1488ad295c3))))) (q (q (q (q (w 0x2396328829111c9 0x1dc2572c4fb0fa1 0xeec2614ae784da 0x2bae2ed86ba95d3) (w 0x2bb620b839d0831 0x2bbe2c18423082d 0xff2578c2311315 0xfea579c3fb06fa)) (q (w 0x1ca41614125824a 0x2bd615a8af08e53 0x2b7257bc4690801 0x28ae3bf8a2b11b2) (w 0x16e209805b082d 0x14342898a2b0fb9 0xf6c211805a9457 0x17f43204af98b06))) (q (q (w 0x134c41b855c95f7 0x2400880d2906f 0x28ae2838a2a95fb 0x15fa57fc47f132d) (w 0x2bec1314b01845e 0x194449941318262 0x289a57dc58d0dee 0xad44e34b038936)) (q (w 0x2ab2583c475160b 0x2c2e15a8b098a82 0x2b72586c30f0801 0x1f443bf8add8766) (w 0x1f4456e8ae0961f 0x142c58747d189f2 0x77c29d4add89ee 0x2b861ef8ade83bf)))) (q (q (q (w 0x1f32587c49d0979 0x1f463e88add15ae 0x24621bcc3790989 0x77429d4ad7851e) (w 0x1f845158ae483bb 0x10a42cb47d18fa2 0x12042564a2b8b06 0x28a61878a288903)) (q (w 0x80256ec3e1082d 0xe942604ae5852a 0xd4c2514b1188ea 0x128e038834686a7) (w 0x2a9a589c85d04c9 0x161420a84170666 0x23261e688c8954f 0xc6601c83f70631))) (q (q (w 0x2c561b984350699 0x22ea368c5850da1 0x2b5258bc2af0566 0x115c4414b198a52) (w 0x2c7622b88f49637 0x5213ec27d0225 0x98a58fc3b5077a 0x20ec41e80e910ba)) (q (w 0x208c00787229643 0x239e14a88e68e47 0x15e444dc4691135 0x3bc50e81729647) (w 0x188430f85cd0c06 0x994025840a8c07 0x1bdc37589351076 0x1a845664a1d81de)))))) (q (q (q (q (q (w 0x2b3623f88331076 0x165a531c45f14c5 0x17bc0814b258862 0x2ca62868772964f) (w 0x27e2595c52909a9 0x30c52b49f98842 0x2cbe2c88776965b 0x2cc62c5819b09d5)) (q (w 0x29be2c68a6f0205 0x23b2599c0690205 0x23b60a981511576 0x54427585411651) (w 0x15f412b4b2982aa 0x163c55c8264966b 0x2ce60a98151166f 0x2b7a59dc0e90819))) (q (q (w 0x2ce259ec3db0842 0xf6259cc77701d2 0x26cc2754b3f8c3a 0x2d0631e85ac9367) (w 0x2ca25a1c475132d 0x14a426a86b311ae 0x141c3b487730eca 0x5540a784fb0a1a)) (q (w 0x5540a889ce9653 0x2d1623f85aa939f 0x23b659488ed0eed 0x288a597cb29165d) (w 0x1d94294858b14d6 0x1dcc27b8b290eee 0x2ca459c4a6b89f2 0x277e1ef89de9673)))) (q (q (q (w 0x162c37588d7139d 0x29ac3b48b290eee 0x2d1c2828772968f 0x18ac4e7821a8ee7) (w 0x1a41c983210cce 0x27b451d84eb09da 0x1bdc375861911ae 0x5540028151165e)) (q (w 0x23b459c81af035a 0x29ac3b487730e9a 0x186c1e78306835b 0xe4c19086610cae) (w 0x135c27584ed0a66 0x20d433788d71446 0x5442c586ed0dd6 0x53c002800302a6))) (q (q (w 0x2ce43b6875502aa 0x29ac3b481ad0eca 0x92a001cb290eee 0xc3c1ff40058182) (w 0xf0c21584c4829f 0x54e55d890082a3 0x265a0aac3c90985 0x177431641ad9312)) (q (w 0x86e17b84c8835f 0x77a17bc2f70cd5 0xdf418c41df870a 0xdf61ed8aee8633) (w 0x28a21c2c4251605 0x10ac59144c98842 0x195e2128ad88c57 0x277a335c5191629))))) (q (q (q (q (w 0x11843ea474d802e 0x1d962128aae8eab 0x88a33cc3670cf1 0xd9c35a42238ece) (w 0x1da623086528d6b 0x1d63c980750e5d 0x1be3c9806f0fc5 0x240a3b6c1691139)) (q (w 0x2fc50c4773898e 0x2adc3b947778006 0x163c3ec86ec8fab 0x28c53388f28fb3) (w 0x92c12381e304ee 0x176c48082650342 0x62c11889350c32 0x71c123489d8006))) (q (q (w 0x18642ed889d0342 0x68244ec18b0462 0x62c0f081f11082 0x28c2e641e1934e) (w 0x135c132802914ce 0x232c41a883d0496 0x1f4411886110c1e 0xc0c58169098e)) (q (w 0x176c44b889c9083 0x15ba44bc7d10462 0xdbc2e6830707a2 0x1aec26b84d5004a) (w 0x21040d18045112e 0x13b43e886210cb6 0x8c40f084c70316 0xc4d3851b02d2)))) (q (q (q (w 0xf5e1eb856e8cb7 0x196418387c30add 0x2276001836f0cda 0x15bc2e183cf0f31) (w 0x13541b7889d07ae 0x1f4444b86bb09ae 0x1144d3851b0df6 0x131c0c584ed0346)) (q (w 0xbdc37043d78006 0x63403181a285ef 0x225e0018a088adf 0x227641e883b1625) (w 0x23b61ea80dd0815 0x23ce1258aeb09ad 0x240e13b827904c1 0x78c47fc8ff09d5))) (q (q (w 0x3a407f41e783ce 0x4ae409812a9313 0x273e1e1842b0975 0x40c08080a314a9) (w 0x37420449df8006 0x162423984b293db 0x264e068899288e7 0x264c1ff833707f5)) (q (w 0xd3422883ea866f 0x264e00185cf112e 0x3ae075823904c9 0x2224230893107d5) (w 0x7140ba4a099086 0x162c44e86ea9433 0x123c5824a2381d2 0x3c00c801a9453))))))) (q (q (q (q (q (q (w 0x1b3a51dc72b002a 0x1bdc37685db106a 0xa3c2d04a558b1e 0x13c029841494d7) (w 0x126c0788aa680a7 0x22ea557c0170016 0x135c26a836f0a5a 0xcac4d14ab78006)) (q (w 0x3b41334ad98b0a 0xc442514aeb856a 0x2bbe24485aa8947 0xc8a581c48f0b55) (w 0x112446a4b158cce 0x123445d48d5897a 0x24ba591c0030912 0xc4cd492f8006))) (q (q (w 0x26be00189ae9337 0x8ca4d4c0031351 0xc3ed42338006 0x23c600188f08fb7) (w 0x1a2e1c0030b85 0xc3e140078006 0x173e00185ce8f87 0x1732493c003124d)) (q (w 0xc31045cd8006 0x188e00186228c43 0x171a30fc0030c3d 0xc0d845c78006) (w 0xc0e00183028363 0x22ea53fc00314fd 0xc51c48bb8006 0x291e0018a469473)))) (q (q (q (w 0x230206cc00301b1 0xc2ac48c18006 0x2c5e0018b168ab3 0x2072001c0030c05) (w 0x16ba301c5470a96 0x64a594c2ad090e 0x1882597c5cd0c16 0x2a6438b4b398b9a)) (q (w 0x2ca61568b291533 0x1ae03585c30bbd 0x5ce0b985cd0c09 0x6400780150d55) (w 0x173c1a645df9012 0xb1c1508a38968f 0x15ac2754b498586 0x24d45a5c8d704ca))) (q (q (w 0x2d3e37b86eb169b 0x92a0cdc19b134d 0x9c0b94b5182d2 0x15720b9c2470492) (w 0x151c2d58b53871a 0x1bcc36d86eb10c6 0x11f423b866c96ab 0x2d6642189aa96af)) (q (w 0xd1a5adc8af1055 0x2d7618884010062 0x177a1ffc0d107fd 0x3a41314b5f805a) (w 0x1a1a5b1c23116c3 0x1bdc37685db1112 0x1cac11488228d0f 0x2d9e540841696cb))))) (q (q (q (q (w 0x29d40f685c70ca9 0x158c2af802507d2 0x24240d386cf09b6 0x176c41a85d30db6) (w 0x1bdc37686f30c32 0x1ba42c88293050a 0x4ac41181690a52 0xd543c784f709f2)) (q (w 0x209c28b835f06b6 0xfa627d820309fe 0x1b3e129822f16c1 0x57c095856b1655) (w 0x3a436784f704c6 0x20d437b89350ffa 0xd7c41385890dda 0xb34210835506b6))) (q (q (w 0x208c1f487a7053e 0x29d627d82c909f2 0x15f41fe81ab09b9 0x13760dc825b04aa) (w 0xa7c0c18abb04c1 0x1ff455d86ce9657 0x2cac27846cf8666 0x15dc117824f0d9e)) (q (w 0x93e14f85230a42 0x6e40d584f70301 0x2cae0748a568d9f 0x209c12786cf04a5) (w 0x33c068864509f6 0xb341648a7509ba 0x2ad2127c3e90f4e 0xc6c19987fd079a)))) (q (q (q (w 0x57c12943338fde 0x163c37b86190342 0x13c40c181a90f1e 0x148c29082030666) (w 0x1912199c7a7104e 0x1dc412a857f0162 0x1a12367c5230a4a 0xcf42784685816e)) (q (w 0x2ad62128a8e94eb 0xb2416683330d9d 0x93c1f487a709f6 0x19b432f83228667) (w 0x95434287fc8d9f 0xb2416683330b0a 0xfa43d384fb104e 0x29d2127c24f0fde))) (q (q (w 0x1bdc49a82610306 0xa7c29185210b1e 0x13ec413822f0aee 0x35c5b34333849e) (w 0x163c37b893504c6 0x8bc2bb8333053e 0x13ec413824f0afa 0x1ff40748abc8667)) (q (w 0x209c127822f0666 0x1bda127c29f09f6 0x1dc2199c58b130a 0x62c48043e98aee) (w 0x172e0c585ca8d0b 0x6942a0806916c9 0xa7c101818b155a 0x206c2c786f70c32)))))) (q (q (q (q (q (w 0x218c4294985849e 0x89c4c2878e957b 0x1bac43188531046 0x93c40d829f0b12) (w 0x2d862a088dc930b 0x93c40d829f0406 0x2b9c0c0825296cb 0x984342822f0f4e)) (q (w 0x62c0d2860f107a 0x133414f878f0372 0x26a2573c78f00d2 0x16b42d78b678916) (w 0x89c5738a3a96d3 0x80c5b288230452 0xd541ad835f059a 0x2614413824f1036))) (q (q (w 0x2d045b1424f8592 0xb3628388128593 0x93e4c28827049e 0x24924c2c2b510a5) (w 0x13ac27685cf0a86 0x18c1f7856907a2 0x1bb444487d7113e 0x13b62c586eb11ae)) (q (w 0x2dc066825b0f4d 0x1e3c18787ef09da 0x209a066c3011046 0x137c06684ed8a0e) (w 0x6840d2815f0046 0x3363c785230a3e 0x1bda44fca4d0761 0x33207dc58b01f6)))) (q (q (q (w 0x204c28182030316 0x33616e82d70f1e 0x1854379859109d9 0x1d1a066c813019a) (w 0x9fc24382e7028a 0x115c2a082010b56 0x1fbc2c486eb10c6 0x23ac17344ed904e)) (q (w 0x158458885aa91d7 0x218c36d88eb0a82 0x1bb437586f31086 0x13b4404814b0b1e) (w 0xa447e44ed904e 0xf344e48aef07d6 0x2ad42a087d70a2e 0xe3426184c10892))) (q (q (w 0x16ac29783a508ea 0xd542a089b90ac2 0x1bb4444835f06b6 0x1bcc36d86eb10c6) (w 0x209c3f788230b1e 0x13bc03183208053 0x22ec32f8187034a 0x9dc1d384790fa6)) (q (w 0x15842d5852f0a62 0x214c4dc8201168a 0x23ae3eb85170a82 0x1b6c01485df08ae) (w 0x1bcc30c88d710c6 0xb6c2c786f70dd6 0xd5410187ef09da 0x8b4127835f06b6))))) (q (q (q (q (w 0x140c41181bd0372 0x209c066878f1026 0xb6e18784de8053 0x23aa276c5230a3e) (w 0x1b6c2d58561094e 0x1bcc30c88d710c6 0x23ae2a086f70dd6 0x11d41d2842b0985)) (q (w 0x218c36d85ab0ac2 0x52c2c586eb0de6 0x162a492c8271046 0x150449285df11d6) (w 0xd5410188270052 0x6e4116835f06b6 0x204c2818823037a 0x22ea014c0cd0f1e))) (q (q (w 0x141c01440cd8a62 0x62c51140299026 0x24960c581a491d7 0x1a439582290a29) (w 0xa4266878f09c2 0x164c49245158b0e 0x14563c782030a2a 0x7840e882850c41)) (q (w 0x235c12384d51082 0x184430788cb106a 0x62c11881690342 0x145c101826d0f4e) (w 0x7863c78029098e 0x91c15781d10cb5 0x20f446582310d0a 0x20d426a860f11ae)))) (q (q (q (w 0x164e26381690c22 0x5a455280290f1e 0x21063c780290406 0x27262db86d91045) (w 0x62c4e488bd16bd 0xd6c1af8a8f099a 0x21043d349c986aa 0xa43c782031392)) (q (w 0x78628a882703c2 0x227413385a913b5 0x694307883d11ae 0x28ec0c580e900d2) (w 0x62c36c88230452 0xd7c1ad83550406 0xa60f080290f1e 0x7863f7842b1011))) (q (q (w 0x68228ac5a904cd 0x21060b4818b0b26 0x14a44e4c50b1025 0x162c37986db1372) (w 0x89c4118513104e 0x1312014c2030052 0x13ec40d4a4d8296 0x130a573c029154b)) (q (w 0x98c0a485a9153e 0x26c42b684750e8e 0x218c36d8ab3081a 0x1bac37989351076) (w 0x2a7e074858d0dee 0x782588c0e91139 0x3a420688c908fe 0x15c0a4814283c3)))))))) (q (q (q (q (q (q (q (w 0x5643a3847500b2 0x60c0d4894d113a 0x2326074824f037a 0x1e3c5a0c0690349) (w 0x25f451d82e704d6 0xd6c1aa80110106 0xda45a3497d86be 0x157c2b0806300ce)) (q (w 0x8a43c78823034a 0x1e9c4be808d044a 0x99c13285a90462 0xd6c0de820301d6) (w 0x186449a87d70a2e 0x163c37986db0dee 0x12340748ae7104e 0x93c24787470912))) (q (q (w 0x1fbc061830292fb 0x19c27b842b0256 0x145c1af835b06aa 0x28ee37688891036) (w 0x15dc12c82d104ad 0x2ec157800285a3 0x8c45b1816902c2 0x2dc01382d10f4e)) (q (w 0x28ec0d3898902be 0x13040c481850892 0x80c11280990f1e 0x17c449a87d70a2e) (w 0xa42c786f70c32 0x1d1c0a48ae7104e 0x23400881128007 0x4fc0a1897d0006)))) (q (q (q (w 0x123424787470292 0xd7c0e081bd08ea 0x1fba046c24f06b6 0x1bac41d88330856) (w 0x3a457388270b1e 0x50405981128133 0x123423a81c10006 0x123c3a38149011a)) (q (w 0xe127835f0132 0x23627f84f90459 0x19aa168c1bd0372 0x8c51d855f0b9e) (w 0x6940d085a900c6 0x1e3c41180eb04ce 0xb4411282290006 0x23242788099091a))) (q (q (w 0x1f5c291820301d2 0x1bdc30c89350dd6 0x206c2c786f30db6 0x2b9c41385210052) (w 0xd541ad835f156a 0x288c01687a68007 0x50c09584751212 0x1a4395814509ee)) (q (w 0x1d1c0d2805900ae 0x6a44a6878f02b2 0xd540de82030306 0x206c127835f06b6) (w 0x26657388270052 0x28d40e485cf1629 0x1e3c411812b07aa 0x13dc44e89c50096))))) (q (q (q (q (w 0x11fc0f084ff09f2 0x13c42c287fd01d2 0x80c00185df0132 0x186449a87d70a46) (w 0x1bac431883b0dee 0x1484014881b0b1e 0xd6c1af8ae7104e 0x1672001c33d06aa)) (q (w 0x2a7c41141598892 0xc6c19584f90ffa 0x206c57388270406 0x25320d4c0030052) (w 0x126c27887470306 0x78629185210b0a 0x28d40ac88f1156d 0xabc2b483d307aa))) (q (q (w 0x2c84204804b030a 0x1ff40748a9f1446 0x130c262847503c2 0x208c095814b078a) (w 0x13e427b808d0f1e 0x6f40dc820309fe 0x145c1af835b06aa 0x20d437b89350fae)) (q (w 0x218c41d86ed1086 0xa440d858f0dd6 0xc0d48ae7104e 0x14842c288d28007) (w 0x236014881b0a46 0x4ac33081c9000d 0x13fc27b83230f1e 0x16ac1ea804b0726)))) (q (q (q (w 0x11fc4e2840d113a 0x26404687fd01d2 0x20ec43180030bbe 0x1bdc37589350c32) (w 0x206c3eb82030b1e 0xd7c57388270052 0x206a001c35506b6 0x266014808d89fe)) (q (w 0x145c2288457113d 0x210c2ce81a98fae 0x157c2b186b5071e 0xd541af812b0a52) (w 0x1bb437986db06b6 0x4ec3a341c98b22 0x60c02c80570122 0x1914089832f09e2))) (q (q (w 0x2bc0e487ef01a2 0x96c1298577045e 0x14840af81690f4e 0x1bdc49a85230382) (w 0xd541af812b0b22 0x15dc278405786b6 0x19140c0832f04a6 0x14840dc80cf01a2)) (q (w 0x15dc53a40598a46 0x148402c825509ba 0x1db202cc4f70a46 0x1643d380918182) (w 0xd7c27b812b0f1e 0x1fba02cc35b06aa 0xccc0c180590392 0xb5c10184f700ae)))))) (q (q (q (q (q (w 0x206c41182e105ba 0x2b9c413824f0052 0x6e4116808f0f1e 0x2640018565037a) (w 0xa6294855e8007 0x22ca02bc27f1355 0xbea02cc7bb0406 0x293a01cc039015a)) (q (w 0x2b2c206409988fe 0xe345a341c988fe 0x896459882683c3 0x3a4116c9051565) (w 0x1bac41d86f7126a 0x1660018058849f 0x1352168c02702e1 0x22ea170c1cd03a2))) (q (q (w 0x115c496433383e2 0xc842e7866686ab 0xc7c07786ee86b7 0x8ac2a989bc81df) (w 0x144c00181bd0372 0xc02c88268007 0x1662bb82528007 0x1b4a0dccabb04cd)) (q (w 0x151445d422b8c46 0x1306074895e86bf 0x5a455488d90cb5 0x14a43748293050a) (w 0x217437885b089bb 0x11fc07482a91596 0x196e06088908c8b 0x92413180a302e5)))) (q (q (q (w 0x25cc0c882310d0a 0x24d4145890b15ae 0x1c3c42187170bb6 0x21620b9c2a910a6) (w 0x2b2c0e4885d09ce 0x3a4154864508fe 0x206c1098b608393 0x6643c746458552)) (q (w 0x1b0455484eb0a26 0x258c3878711106a 0x26f42948541132e 0x1ff20ccc4c708fe) (w 0x13ec40d81991456 0x235c35b88ac8333 0x131c37e87030e0a 0x144c3c789070d6b))) (q (q (w 0x16dc41185410a52 0x66627d81991036 0x66440485b91649 0x9fc52887468b6f) (w 0x1b4e00189a504d2 0x62c374c5130f1d 0x66440489bd0da6 0x16542c1881b0ffa)) (q (w 0x1e9a0ccc5b70b02 0x1d6413245818baa 0xb322cac18b09de 0x9dc45d41998332) (w 0x157c15f88528b6f 0x210c36a871312e6 0x14a435f88d70d86 0x22d416342bf8a82))))) (q (q (q (q (w 0x14b429588ba8da7 0x1eec32289bc8ddf 0x204c27d86e90332 0x217437841998a0e) (w 0x3a4452868d0c8b 0x13743c746e98552 0x66413687a704e2 0x214a378c9bd154a)) (q (w 0x1bc416647138c7a 0x206c0b987a68de3 0x6643eb84fd04de 0x66637887bb137a) (w 0x1bc43dd81bb1379 0x13ec40d81990f1e 0x10543fe4199859a 0x12c406b847508fe))) (q (q (w 0x1e3c39580690202 0x144419d8343078e 0x147c2908567074a 0x1bd42f8888d0006) (w 0x209c40485890dee 0x159c1e188230332 0x208c001851f0a42 0xcee23f8b3a859b)) (q (w 0x1bb427ec84311cd 0x1af426945218b12 0x2b4441346bd89ae 0x152c2d546f18332) (w 0x31418347598906 0x25b23b6c9430496 0x1db411a892700ce 0x176c2f887d70cb2)))) (q (q (q (w 0x66441385890dee 0x1134256423582d2 0x8d43e9866d0edb 0x1f54536856f0a66) (w 0x18643eb851702d2 0x1d6437a888d0dee 0x209c2c486eb10c6 0x11fc47542358332)) (q (w 0x206c11a87a7005a 0x144427c88130f1e 0xb342dd88090a06 0x208c0cc88270f76) (w 0x15345448b38846b 0xaa455688a91406 0x210c49a87d70a2e 0x1bdc3288a950dda))) (q (q (w 0xb360cc88270b1a 0x69a2b7c4511539 0x692105c1650416 0x145c2e687db1472) (w 0x2a0c0518a730fae 0x131c08081030416 0x19c03182cc8417 0x206c3c78a950416)) (q (w 0x1bdc30c85f10ca2 0x1bac46b86ed106a 0x82e0cc88270b16 0x5ae0b5830509ad) (w 0x140c27c820b1025 0x82e11a88230a22 0x8d62c889390ded 0x260a166c0c90fb1))))))) (q (q (q (q (q (q (w 0x66411247d9884a 0x896105878f0426 0x7340d380690351 0x1f5c28b84511176) (w 0x11842db41a986ce 0x155c2ce859f08a2 0x145c4e385ab0a8e 0x7360cc88270fae)) (q (w 0x16de0cc89ad104d 0x22ec411c0c31561 0x1f5c28b82771067 0x2176230859c90b3) (w 0x21642db48918a5e 0x10e408a83ec90b3 0x166c13b88bb079e 0x1f5c28b85310b6e))) (q (q (w 0x151c2a489c711a2 0x218c37688890b56 0x66441385910dd6 0x9dc0d441158416) (w 0x82c2ce859f0ac6 0x6a429781148353 0x271c2d585490a8e 0x1bac43188430c32)) (q (w 0x1bdc37686f30db6 0x82c0cc88270b22 0x166c5228832822b 0x158429885490b6e) (w 0x210c3eb85170ac6 0x1bb444486f30db6 0x664413820b0b22 0x1a41d841a9822a)))) (q (q (q (w 0x1f5c28b8832913f 0x2ab42db82770566 0x1bb444485310aaa 0x664413820b0b22) (w 0x20ce231859c8b6f 0x1bb442181a90b6e 0x4540cc88270b22 0xe342a385608353)) (q (w 0x16dc44881a88b6f 0x1bcc36d8843022a 0x66441385910dda 0x13dc40941158416) (w 0x22ea0d4c20b0a52 0x1f5c28b88ad88a6 0x158c13b8367052e 0x151c0d4859d0b3e))) (q (q (w 0x265c2d5881b0a92 0x1bac4318843138e 0x164437686f30db6 0x22ce1058199104e) (w 0x15040d4c1a91035 0x3040ba48b58416 0x227c08181a7004e 0x19ac30d86070cf6)) (q (w 0x5d63eb8517086a 0x188c33f889f13cd 0x57c27646078a2e 0x9dc30381e90342) (w 0x2ab42b081750402 0x14c42978813116a 0x1bdc30c85f10a52 0x45445985b70fde))))) (q (q (q (q (w 0x1e3c2c886f30db6 0x4561058199104e 0xd9c14382971175 0x157c2b184350a92) (w 0x16dc08a859d0b3e 0x210c3eb85171166 0x164437686f30db6 0x4561058199104e)) (q (w 0x23541f580bd112d 0x10942b4818d0892 0x13a427783c50fb2 0x13dc3fe87471036) (w 0x216424683910922 0x155c2978813155a 0x52c46b87d70a52 0x73423a82150e56))) (q (q (w 0x22243dd820d040e 0x1bb442186eb10c6 0x82c0cc88270b22 0x210c2f88a691066) (w 0x209c2c886f70dda 0x2c5a0bac8090332 0x1f5c28b8201086a 0x16ac556852f041a)) (q (w 0x1bac43181150aae 0x209c105878f0b22 0x19c2e641cd8332 0x256c3bb8a0f0206) (w 0x145c0e682770c42 0x83410385f10fae 0x1bdc08a8557155a 0x209c3c7820b0b22)))) (q (q (q (w 0x67451f41cd8332 0xf6c20f84ef15be 0xe4427b87fd1036 0x204c2d581cd091a) (w 0x235c2f885290aae 0x164437b86eb10c6 0x82c0cc88271012 0x89408a81750fde)) (q (w 0x114c2ce41cd8f1e 0x209c2c886ed1086 0x119431244ed8332 0x271c13b862109da) (w 0x83410387d70a2e 0x210c2cf859d16aa 0x66441385910dda 0x22ea103c78f0416))) (q (q (w 0xf1425e44ed850e 0x56410384750856 0x52c0ba87ef039a 0x1eec08a82150e56) (w 0x16443768843044a 0x664413820b0f1e 0x62449341159012 0xabc2d641598c3e)) (q (w 0x218c4cb81a882eb 0x209c10585910dd6 0x2c5c55641a98332 0x14c43eb8517116a) (w 0x120c23c820b0a5e 0x241c0cc88270352 0x4542c886ed1086 0x167208ac199104e)))))) (q (q (q (q (w 0x39c2e741a9886a 0x62c13341cd81ba 0x8960e388ba840f 0x45410589970119) (w 0x209c2c686eb10c6 0x2c0413146078332 0x14941ed897901ae 0x228426f45258a46)) (q (w 0x218c4cb467b9026 0x1cae2c886eb0cff 0x1bda3c7c27f1231 0x98a409c591159e) (w 0x10c4b248339182 0x19ea42cc0e9008a 0x6a454e85290602 0x147c0e081bd086a))) (q (q (w 0x82c30381150a46 0x8dc0d886088a3f 0x98c2a4804b0326 0x93c4298aad04ce) (w 0x65c28b82a915ae 0x664413820b022a 0x1bb442186f7126a 0xb8a291c6eb10c6)) (q (w 0x145c14f8b170f1e 0x182610580030fae 0x99c2a4804b0325 0x18241278853155a) (w 0x1f5c28b834d0c1a 0x209c1058115032e 0x210c37b89350332 0x123437588630dda)))) (q (q (w 0x1c82304c6070912 0x18361718255053e 0x209c2c880e90a45 0x14bc2cf45238332) (w 0x524306860904fe 0x181c001848f0e8e 0x210c37b89350416 0x3a408a826b0dda)) (w 0x1eec07480fd016e 0x17c440487a70a46 0x209c3fe85910dee 0x5238332)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1925297),(2,169328347856932),(3,1769950938648330244),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,657604719426961424),(20,1657386792662114352),(22,1026920227353051177),(23,62871669684270893737582734),(28,7342691439533838475398),(35,22817710162),(41,999917878961578119),(43,25502916693),(44,1112492474403037348),(45,9076798002144061571207),(53,19948751844240868136501252),(55,9150242661430939549736),(58,1116968032187777040),(64,195720251220036),(66,4746623651983288989274405549965447),(70,15771967590),(72,66527231909929),(76,53332152950832),(84,1531274456545288211),(102,2292182188181057955849465059819566),(108,14647975849154721423391),(111,59377990484028),(117,170430141087763),(119,13209409044479287279623),(125,66521930039304),(138,1925288),(139,62129185677343),(146,8265123248502197600404),(149,1026940575633997924),(152,3468267136524163956758),(167,1031445275242807444),(168,9445818456959310536864),(169,66524614664230),(170,77380144799411771630944401),(172,2150098843603384418182525842767876),(181,13134536697925339521029),(184,10773132750418941878276),(185,508963387171414069),(186,25636487227),(192,1026915284316102788),(201,10847144907794660253702),(202,170427859386390),(204,2040043),(205,1697917539571245097),(212,208914457813083),(214,197369921331294),(215,169877902245910),(216,1769972931565568044),(220,66524614541334),(221,508963389520224297),(225,8892384591956164354210),(228,56631359103041),(230,1842020080779714564),(233,1026918033095172228),(234,68915560935102388437680260),(238,131957301805245),(239,16108069005),(240,2150170653798360943369593620054020),(242,10551960975468025602070),(243,13209264929288661360678),(245,170427658133519),(247,990910679573176468),(250,128452426897000134244352014),(251,633896029395834130855070261393),(252,1053947328648847525),(254,549707643026093256057979797638),(255,103366442524835),(256,8120926268),(259,1396172513494769686),(261,1925232),(269,222108194734179),(271,633889380303826250389373829136),(273,633894216007104708911106392080),(274,2150158270771006118243477641109550),(277,1652879341253935148),(278,12618969110135272095766),(281,51177427936563469212387987541813526534),(282,8120868872),(295,207263780880446),(308,508963388580479007),(318,119859586490514),(333,77380144655275690485457056),(339,292760366608539670),(344,210013029621791),(347,8633945526239057166495),(348,1612349146651205702),(351,1616854395546017857),(356,60478978506805),(358,544982288719904821),(360,10773132750418941878293),(365,1062975421309165732),(368,1603336999258267693),(375,80273342496835),(379,15238848129613861371954),(380,887298196832829572),(381,896305396087570564),(382,950348591616016516),(383,124804368744580),(385,6896281739058667973788143892611076),(387,1459212463857246212),(388,1459221259950268420),(390,972890232742617221),(396,125359158239381),(400,1468220762757849094),(401,1468229558850871302),(409,2251609936497372893390938420232236),(410,1035945575865442438),(411,66498779337645340180627590),(413,188022998622278),(422,15053020595190753755202),(424,923326993851793540),(425,1008928925903593630),(426,53332018733109),(427,932334193106534532),(429,25994783133581884581265412),(430,986377388634980484),(431,18777597050402363529304283675741339692),(432,119860593524899),(443,126034501605920164077404172),(444,77379554481080115515662496),(446,1121518367436087446),(447,108313439215748),(450,123709487833223),(453,1612345298024800335),(459,1022653928924204386568060395590),(460,1603343596663906372),(470,1468220762757849127),(473,2941049),(479,117658348077079),(491,7261835529744121292993717613133828),(492,14757800630218742456338),(499,15385025961370243866674),(500,1112492474403037317),(511,8117526774614708363397),(522,999917878962077846),(525,123709488226454),(534,9445854497301537136824),(540,15495688410864638640154),(543,1396172512689307655),(546,508963389520461865),(549,1585320401255964703),(551,23623114843),(566,15034196180),(569,66526963794000),(573,53332622934078),(576,1585320401323089951),(578,1585320400517718047),(593,7969952820925654245509),(608,391848905736060948),(612,125908847091925),(613,15436906723),(622,508963389520125993),(630,262470492037476332793393168428),(638,27985190965),(650,1396176913755848726),(655,14021056849097328910421),(656,8120967221),(657,129206978347060),(658,767597181965825216751569903678),(667,13429734148748914294828),(668,131957302001836),(669,131957301805228),(670,130307430383788),(679,13503521126143398363182),(680,131957436235950),(684,51509735027119074660946957828498800644),(685,12987016794579311231025),(695,186923084324932),(704,15772057685),(713,1337625720956297257),(714,59489240967483906585988842918154485801),(716,16846110906),(723,208919893737564),(731,1657386791655301168),(736,29058670640),(737,1751936540138848260),(738,186923486978116),(739,1751958533056086060),(740,14942340134597927993410),(741,1396172513494769695),(742,1823994134176776196),(743,1842008532686258180),(744,7748447747163028619411),(745,27985281116),(746,696373),(747,14352044320389790793794),(748,235851754471511),(749,3547445),(750,227052506890262),(751,1008926177124515936),(752,70730204196258027511496836),(753,3481873),(754,3547409),(757,3449113),(759,3514649),(760,3547417),(761,14020966698481915232301),(762,3318043),(763,3416349),(764,3514653),(765,3547421),(766,3514655),(767,3547423),(769,131956831281231),(771,1925214),(777,3449129),(778,3481897),(780,3547433),(781,14499618272979467206722),(782,14794766178158820032578),(783,1783483730447679532),(784,1819512527466643500),(785,1842030525603495980),(786,14942340130748496445506),(789,124809670992077),(791,35738154868756),(792,3121461),(795,14056905428455328612372),(796,9076770979996205498463),(798,3137847),(801,9445746396616225038496),(802,14131746243216962732054),(808,3547457),(809,208913383956557),(811,1013430876867518624),(812,3252549),(813,292768064666509362),(815,3252551),(817,3318087),(818,3318111),(820,15385007946422381330458),(821,15053034108739421585474),(822,14610298737421724516418),(823,229254751731762),(824,231453774987314),(825,80273342496875),(826,756685010740740136),(827,1026900988382969956),(828,55531914534989),(831,227056735281246),(832,954843394345042004),(834,1396172513494868009),(835,13909259409475521249300),(836,3514709),(837,188572754493532),(838,23019110462),(840,3514711),(842,864771401797632064),(843,1080944183911415920),(846,963850593599782998),(847,1035908187637710950),(850,1441187618913361937),(851,544961945942654984),(852,794689),(853,1008886589873487968),(855,810728206269186100),(856,4169455102501000355844),(858,115154353777909426801123369),(859,3449189),(860,3481957),(862,881501563282706316697627066372),(864,3449191),(865,3481959),(866,170428664692767),(867,1531279404817883141),(870,2271904730338006202848682145497134),(871,262474119257666047147430658054),(872,127008023158934),(873,3579091739246523285552),(876,508963389520085030),(877,3481969),(878,1031448572636463213),(880,227055728476210),(881,66524816048176),(882,15385039458423552778281),(883,1117012568181407864),(884,6308945985),(887,2292182188181463838263381710028846),(888,15772131425),(892,66524480446484),(893,1612345298226110505),(895,229255758520412),(896,66524816048159),(901,3137893),(902,1080990366486618164),(905,170981642264638),(909,8120705055),(913,1080983771162443888),(916,292768064666484758),(917,66528037625950),(924,711649014467035166),(934,7969952807730374049939),(938,229254953082957),(940,210013633912911),(941,66526963810396),(943,7248552030),(946,8302025743298712838329),(948,208912914194509),(950,193520556818523),(952,846777897163571333),(953,13134545706772720951337),(955,222655533981702),(960,8412562077158187901096),(972,1747442840008957956),(982,508962287592636457),(993,262468981064678267941168398340),(995,414377899525849108),(997,127008492937429),(999,170428463538198),(1000,67),(1001,14610298741271156064322),(1002,4464575992129231691817),(1004,8302025743298779676831),(1005,2150190453584585897409895756611588),(1007,66528037314601),(1009,1116972980930379896),(1033,8120885333),(1041,186923352809557),(1045,175926223011871),(1046,12618036870511105556559),(1047,2892057),(1048,25636356127),(1049,14648110946697913712644),(1050,3416421),(1051,34156213174253781957345348),(1052,169330495422517),(1053,3383639),(1054,3383607),(1055,53332622876734),(1056,463926290513526825),(1057,3416445),(1058,1121517267924459668),(1059,153940821983252),(1060,9445746397715736682656),(1061,55531847532621),(1062,193520556818517),(1063,421967749281312230811522458248172875595780),(1064,18791194644),(1065,210014305050686),(1066,102265185853589),(1067,1265563178176757782),(1068,1540401502701559815),(1069,8302039248048467902494),(1070,208914457731149),(1071,170428463489046),(1072,22817726549),(1073,3383679),(1074,3137917),(1075,5839167519),(1076,972894631594459269),(1077,972894631594729605),(1078,3121521),(1079,508967238280904784),(1080,169328817643570),(1081,3137913),(1082,3137657),(1083,3448953),(1084,66526963810389),(1085,9150310206077084893214),(1086,3121473),(1087,12950091770787864870978),(1088,3579091736498750930966),(1089,60479649857628),(1090,21542715454),(1091,2548021),(1092,3416405),(1093,3579091739247865643028),(1094,3514721),(1095,2892097),(1096,208914793275469),(1097,1040450275608510614),(1098,28723347516),(1099,30225949706249592599789572),(1100,3449173),(1101,1013428677710069965),(1102,1860038328989302806),(1105,999917878961684615),(1106,25636356161),(1107,8633945523490613641361),(1108,66524816064560),(1109,508963387104280624),(1110,262471398731841043765072871468),(1111,2629943),(1112,21475369008),(1115,169328347742228),(1116,1724940787072729168),(1117,262470492037476332793191841836),(1118,1153058408905760952),(1119,959370087072440467),(1120,218257487486980),(1121,1612350795918647337),(1122,193520556761168),(1123,1720437186975481918),(1125,3416373),(1126,9076770979996205572231),(1127,508963389520445520),(1128,3449209),(1131,3383655),(1133,210013231210558),(1134,508967237810896944),(1135,794677),(1136,508966137695436848),(1137,25635987503),(1138,3547201),(1139,25502162997),(1140,25503309884),(1142,188022327394323),(1143,9445746394416597434527),(1145,30528992813381748808515604),(1146,27985150012),(1147,53332622934076),(1148,53332488618044),(1149,169328817643556),(1150,262473514794756239832709087236),(1151,13209264933140576059430),(1152,170428463489062),(1153,170428396429350),(1155,25502253153),(1158,1531278304836354068),(1159,13134568224770857803817),(1160,153934379532305),(1161,170975534678024),(1162,59377990467632),(1163,508962287592579113),(1165,23623114846),(1166,27649646686),(1167,3121433),(1168,19931512840),(1169,1585329197751713809),(1170,1333122117772058632),(1171,1787965337157812228),(1172,25502122037),(1173,93699942347398218380722214),(1175,945820043848148902110520942636),(1176,208913383923781),(1177,21475369022),(1178,3547447),(1179,238048428572710),(1181,486439342995816468),(1182,8633945525140149616802),(1183,186923151433810),(1184,3800484180132679155720),(1185,1387155418031472676),(1186,27716730945),(1187,999917878961037335),(1188,34087410778120),(1189,2793753),(1190,20804059167),(1191,1531277205324840980),(1192,18791178271),(1193,216195324652470280),(1194,414377900465373204),(1195,21542699068),(1196,6174548028),(1197,18790817799),(1198,292766964349321224),(1199,292766964349321236),(1200,18791702550),(1203,18791604246),(1204,972894631594008597),(1205,12987016795678822875185),(1207,963862685744357416),(1208,753729),(1209,208914793406524),(1210,6510329909),(1211,208914793406556),(1212,9076811516241478590614),(1213,208914793013293),(1215,292768063861080086),(1216,20871036948),(1218,210014305050655),(1219,972895731307806868),(1221,170428463464479),(1222,18790547461),(1223,5839167548),(1224,15237506057473788264470),(1225,462801633311871895403208335077465005277188),(1226,153941627289608),(1227,210014305050718),(1228,186922681647124),(1229,262466865186185465618499887131),(1230,1121520016703365304),(1231,3121509),(1232,74357239914028594649227462),(1233,9076811514592278274246),(1234,508963389520183334),(1235,1612349146651205673),(1236,33551491928950896100589612),(1238,8120868924),(1239,279806489213136860639417204777),(1240,25636298783),(1241,4058747620860099018790),(1242,1607847196761096240),(1243,1612350795918647366),(1244,1657386792527913008),(1245,454917444608565289),(1247,5192893616363044919269152202686623),(1248,77379554463065167451390111),(1249,633896029395852146902847185041),(1250,544987237797478422),(1251,8120942654),(1252,15771967588),(1253,1080990368634101844),(1254,1035945576267300947),(1255,9445818456959444811989),(1256,1022420481855627428),(1257,1117019159478476839),(1258,8302021240249378193558),(1259,9445602261633180622909),(1260,7674638256169192398983),(1261,1612349146651205670),(1262,1612345298226036774),(1263,10330555025432120459270),(1264,5192876282482411811793592086970527),(1265,14228299911),(1266,972891881875767367),(1268,1441214007528095785),(1269,202317723689008),(1270,1540282755446358035),(1271,7932901679850289528979),(1272,9150454357554480742416),(1273,2271899778577775274351287710793772),(1274,53332421566486),(1275,50583239639071),(1276,118211795656837),(1277,9150553421901131186296),(1278,8120967262),(1279,53332421550142),(1280,15053047628335000698926),(1281,20804255763),(1282,193520556802139),(1283,972895727683428447),(1284,229253879316557),(1285,123323420617485105863729218),(1286,1612350795918647334),(1288,1612345298024710185),(1289,12064648055249806393410),(1290,8117540287063797440645),(1291,9150589481488032718968),(1292,10773348927599706152964),(1293,981897982156210240),(1294,1697904893777821703),(1295,1585329197751640141),(1296,202317723689040),(1298,1108007568553975958),(1299,999917878961758343),(1300,8120885279),(1301,140754200223928),(1302,193520556744784),(1303,972895723387936791),(1304,544988887534764112),(1305,7859128219301800099880),(1306,210014304976975),(1307,66528037609569),(1310,9445818463005818880111),(1312,27649384510),(1313,7969961827575153287318),(1314,25502122043),(1315,277330607695589446404865884176),(1316,208914793332781),(1317,1031448024491663570),(1318,77379554481080115716956305),(1319,6308765744),(1321,1040453574210543826),(1322,4464598510126361813012),(1323,8120352788),(1324,195720251220004),(1325,10000211990),(1326,1396143375564267558),(1327,170427591024662),(1328,25502244956),(1329,6510329921),(1330,1265537886321950728),(1331,1612345298024325127),(1332,153937332477957),(1333,208913383825453),(1334,544994935452770340),(1335,8120336392),(1336,8120352776),(1339,1603340847884836932),(1340,216195324518236168),(1341,10920756240954983374856),(1342,25636462686),(1343,63472786966907651102848931733105393708),(1344,14966267966),(1346,210030344020047),(1347,208914457436205),(1348,208913987674157),(1349,108312969494662),(1350,846776247694688277),(1351,981902380337037398),(1352,10920657160112907026437),(1353,972895730300346391),(1354,21475369019),(1355,7969952820926124441736),(1356,210560839303228),(1357,51681409089596),(1360,24092983358),(1361,7969952822025031950483),(1363,69823657410009289765077124),(1364,1603340847884836900),(1365,508963389252026460),(1366,8121073726),(1367,8523409190731656716435),(1368,1531276106215890964),(1369,188022327492678),(1372,3088695),(1374,227056735281214),(1375,66524614664214),(1376,169328817643540),(1377,990910679573217413),(1378,5704785980),(1379,696385),(1380,7268863942938726662278),(1382,53332153114646),(1384,12684566625),(1385,8120705084),(1386,544994935318528068),(1387,208914793111597),(1388,1040455223679320279),(1389,1697912591433105444),(1390,9076798003793396162710),(1391,1031443076219551892),(1392,1031443076219043987),(1393,991297),(1394,8120926261),(1396,77379554490087314904318097),(1397,170430141087775),(1398,9076770979996205965462),(1399,210014103625815),(1400,170428463489055),(1401,972894631594926228),(1402,20804182047),(1403,8302007727800557535380),(1404,1121518367436087431),(1405,8120705086),(1406,12080816263),(1407,1720437186975506519),(1409,210014103592991),(1410,8120942623),(1411,14966267935),(1412,66528037625918),(1413,66528037625887),(1414,1031445275444158612),(1415,68010194893607205894095007),(1416,227055460081702),(1417,12618969113984703447062),(1419,32039854985043497655459884),(1420,544997684097597508),(1421,60479649857621),(1422,229254684647484),(1423,1053966022494265479),(1424,227055460081726),(1425,262472003526792244406432153644),(1427,28789866504),(1428,53330676514847),(1429,8120885268),(1430,8120868886),(1431,252559716987521837668862312452),(1432,544996034964373542),(1433,153934379515921),(1434,950360688592978068),(1435,66523809234966),(1436,262463237744553761983627837444),(1438,125908511531156),(1439,2150158273189152981948456065581074),(1440,1333091880732508177),(1441,210021687107687),(1442,210014103674967),(1443,262470492037476332790507159556),(1444,14906410421716555104297),(1445,15238406781248626540566),(1446,15976740414958627766294),(1447,1697917539570728982),(1448,11363649242107862130708),(1449,13577312605488510918735),(1450,207265526022223),(1451,119687567288493311217205314),(1452,27985092668),(1453,170978420686879),(1454,8117540287063663362181),(1456,508963389520199728),(1457,170430141284405),(1459,274853822066433181593125617695),(1460,945817322658087977592191025183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693848,get4 s2693848 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693848 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14bc2ce83670ab9 0x1bcc36d86ed1086 0x18244bd8b168c13 0x145c24684890b52) (w 0x210c10586070fae 0x1bdc49a8b630dda 0x209c3fe85910a46 0x224430d45238332)) (q (w 0x4a42a384930d32 0xb8c14f82bb0b5a 0x7040de851f00ae 0x181c00187d70a2e) (w 0x15e08a826b0416 0x214c29285851035 0x155c42e88ba837b 0x145c28f88a90412))) (q (q (w 0x6644138ad70fae 0x14943f741c18416 0x151c40d85850382 0x2a5415485ad10a6) (w 0x706105860708ea 0x15c0a489510e8d 0x25cc4e440579012 0x1d1c0a482e304fe)) (q (w 0x82c001829f056a 0x45413586ed1086 0x1eec02b87ef037a 0x222442188630382) (w 0x1bac32889350be2 0x11d42c586f70dda 0x664413820b0c0e 0x15e29184031012)))) (q (q (q (w 0x6f62d089690491 0x6f20e0c0570b01 0x107c1ed8231052a 0x176c42181c10fde) (w 0x209c2c586f70dda 0x1e9c29188090332 0x1bc4172405780ae 0xa7c15487bb04d6)) (q (w 0x12942de81150006 0xe10585530332 0x45400188530119 0x15c2c886eb10c6) (w 0xe0cc88270416 0x23615582a30c41 0x664413852100ad 0x8ca001c0030f4e))) (q (q (w 0x159a02bc24d02c2 0x282c25841158792 0x3be0c880ee8333 0x6f60f481f109d5) (w 0xd1a0e0c2a9157d 0xc7c205420b874a 0x16aa119c1cd0b9e 0x123420382498726)) (q (w 0x9261c882488577 0x69a28bc5350b3d 0x18c07f451f80d2 0x102c02581a28a47) (w 0x225a292c0e700c6 0xaa42d6458185e2 0x68c50c81a48c0f 0x18360128896834b))))) (q (q (q (q (w 0x93233dc4e704cd 0xa3c28b46f18b36 0x1c861de87228a2f 0x69a3a3c0211521) (w 0x213a3c7c021004e 0x1e9e0b4823102c2 0x1b823ddc2770b5d 0x62c17b421b8436)) (q (w 0x62c27742f784ca 0x86e2a0821a8faf 0x2123f7c18b0645 0xc15b40858006) (w 0x1ff6001893c856f 0x7e2404c003137d 0xc4e141f98006 0x209e00189e09037))) (q (q (w 0x229a007c003001d 0xc00a484f8006 0x660018018802b 0x70a0fbc00303ed) (w 0xc2f041c38006 0xe0018b1e8bc3 0x1b8242ec2370dc1 0x80c171489184ba)) (q (w 0x227e00786ae912f 0x3c00c80150d3d 0x5560a581549143 0x227e00c8015113d) (w 0x19d2453c6db0abd 0x95a459c00f0032 0x135a45ac15b02ae 0x14a426d48c9898e)))) (q (q (q (w 0x2356030810091a7 0x82a46cc36d07dd 0x40c258820b80be 0x22ce00a88b28963) (w 0x157a475c5490b59 0xa7c44b48f18a92 0x1a4438a8996912f 0x21b643689728d23)) (q (w 0x241623180c31275 0x2142484c0e91599 0xf3406189991296 0x246624e86e69217) (w 0x1bf2496c0c312a9 0x238c4784939957a 0x24f60e2855e91e3 0x11f41d3831d1101))) (q (q (w 0x15140c784ea9103 0x33629780cc8a8b 0xb124a5c5351645 0x118c49642098412) (w 0x221c5b14951879a 0xd3241cc2a91072 0x223c1634963839a 0x2a844ed488f8966)) (q (w 0x118422888ba92cb 0xfbe26783ee88c3 0x265a267c3af0965 0xf04262470b8e16) (w 0x25b61e6895492d3 0xc7e18f831d168d 0x27a4bdc1911671 0x15dc05a497d8112)))))) (q (q (q (q (q (w 0x260e46b83d6816b 0x92c479862d060a 0x8c40b484c70b26 0x59e0b387a68497) (w 0x1aec35986191305 0x8c4263816909aa 0x260e53280fe8f4f 0x1cca4c4c149097d)) (q (w 0x1c5c4cb49998292 0x24b606b892c9357 0x2aa24dec2a91535 0x150445349b5936a) (w 0x26fe0318100914f 0x91a1afc54306bd 0xd41bf416182c2 0x91e2128ad8806b))) (q (q (w 0x183217ac2f50f85 0xbc447e437f85e6 0x183617986ce8a87 0x1bba066c5190199) (w 0xbcc18f46cf8a32 0xc7e28d835e85e7 0xf5a0f3c18f03cd 0x29f4497435f82d2)) (q (w 0x1bbe17a899287af 0x2d621bfc04506fd 0x15ac49b47c3852a 0x150446389b30e2e) (w 0x235c30a835e918f 0x24be46b87d691fb 0x183248cc4971231 0x17742f349378312)))) (q (q (q (w 0x18f631e82669327 0x20ec2f588590201 0x2166323864b107a 0x16024d9c3b5161d) (w 0x6439c49c386ca 0x27861c9860c9393 0xf5406e885701f9 0xeee1dd84bc90af)) (q (w 0x10024f3c82f01f9 0x176437a4037806e 0xe4c19945d98b1a 0x127404481428667) (w 0x283e224875a9417 0x188250cc2110119 0xb1a511c281051a 0x10e250cc2c31432))) (q (q (w 0x2cba21cc48907a6 0x227420482b307aa 0x3a43e8883b1642 0x28ee025840c9473) (w 0xbe251fc42b1619 0xc4c1b080150032 0x17943564317862e 0x39c4df4a51812e)) (q (w 0x227451d8a38937f 0x102251cc83b01d2 0x29962448a3b87a6 0x24024f6c3d513d9) (w 0x86a480c2b3030a 0x188c5004a738b9a 0x2d44065835e9403 0x18fc46586150d86))))) (q (q (q (q (w 0x62c59b40cb8c76 0x11d42554a758462 0x2a465a7858e9507 0x18642ed874716a1) (w 0x5a43d38aa90d76 0x3e235dc18b0462 0x2dc59547a780d2 0x2a7e0608ac0953b)) (q (w 0x12ea552c0b710a1 0x2ac0694ab5876a 0x10ac1de84ba956f 0x2af61b082fc9577) (w 0x2afe1dc849d0985 0x3f2565c1ed1175 0x288c5a44acd817e 0x117622e84b2959f))) (q (q (w 0x2b3c15282050589 0x1a3432285ae959f 0xba076c2b501da 0x13c2017c09d03b6) (w 0x7fc3a846458aea 0x2b5e0c58a908d1b 0x2b5a076c48f01d9 0x7c0904ad78a82)) (q (w 0x17ec2f880bf0206 0x4861d5845c803f 0x263222ec0670399 0x7c42a745fb80ce) (w 0x124306454f8b56 0x137a024c4070812 0xa9410444078af2 0x4843128a191446)))) (q (q (q (w 0xa961db897c8413 0xede2b4840509d1 0x1f5a4bec9990ef9 0x1ddc51143b38766) (w 0x266623a867e931b 0x286643188910b59 0x235c4c8825f09dd 0x2b9e2d4840c95b3)) (q (w 0x1bac127883b1322 0x147a4c8c0e90b22 0xe7c0a0451f842a 0x60c14f84f10742) (w 0x8ec13282630226 0x15dc117857b047a 0x15ee0748a708743 0x147628e851b1661))) (q (q (w 0x3f2538c8750b55 0x11fc4ba4b018192 0x5660c2815892eb 0x2c3624b84670979) (w 0x25921ddc49d0775 0x70a4b2c2b3031e 0xa6c40488270532 0x2cc13d81108387)) (q (w 0xf140a64135826a 0x20260df81108537 0x1c94413c06914dd 0x5c4044b0f8f0a) (w 0x2c3e0618b0e9013 0x2ad258ac3250825 0x20d453b4ab58932 0x12642128b14963f))))))) (q (q (q (q (q (q (w 0x109424c8848962b 0x1c8c27c88a09093 0x104c2bc84f09143 0xad40dc4b218b0a) (w 0x2ba624c8ae88373 0x104c592c49b01e9 0x2cae21285851126 0x16c2592cb250831)) (q (w 0xfca597c4830a8e 0x31c0818b31804a 0x1a8c44486ad0be2 0x2a7e14a8a9e8d47) (w 0x17ac5018acd0b9d 0x2cde323864b107a 0x3f408180410605 0x52c04f4b3b8d8e))) (q (q (w 0x5861498160813f 0xfb4020802505e9 0x10607e810307e6 0x22a42c68ab914bd) (w 0x8dc0218b389153 0x98c1338acd0202 0x24d450185f11152 0x238a021c58d0dee)) (q (w 0x15f4209487590ea 0xbf420948a98aee 0x1c0c2cf4a5f85f6 0x11d42d5487790ee) (w 0x2ce632f861e9573 0x59455481cb0341 0x1bb441a86f70c32 0x114053835a82cb)))) (q (q (q (w 0x6f4492826704c2 0x186449a818b03ce 0x29e29f8aac808b 0x152c0f3c87f0925) (w 0x21fe1e883ec86b7 0x190a318c63111cd 0x218c4c2464388d2 0x2d1e2c487e291cf)) (q (w 0x1dbc3ab8a130641 0x13ac1d684e89427 0x210c22f85a2875b 0x343f185910dda) (w 0x2d262948013002e 0x1d445a4827f04b1 0x2d2605b815702b6 0x1d840e68b571389))) (q (q (w 0xc1c210865d0cb2 0x116c18085690802 0x174c26d84d50892 0x34340876f0eae) (w 0x73641a8013002e 0x1bb40e6824510ed 0x2d2406480c50b22 0x5c00687e30a52)) (q (w 0x16720e6c0b70026 0x20b4119834d089a 0x210c41d814f0796 0x1bb437583630702) (w 0x137c2c685270a76 0x13dc18787610d3e 0x31405d8681167a 0x3400b81b50192))))) (q (q (q (q (w 0x1d5c0ae81570026 0x137a119c0b70ede 0x9fc0ae830f11d2 0x9160ab815b04b2) (w 0x210c1228b1d0eb9 0x96413f85910dda 0x7343b382330ea2 0x55c0ad8553016e)) (q (w 0x4c00b800d0fc6 0xc0436e859c839b 0x5740ab845707e6 0x137c29389068467) (w 0x210c1198681061e 0x55c2c486ed1112 0x5c00687e302ba 0x1bb20e6c1cd0026))) (q (q (w 0x1d9a119c5910ba6 0x343f18a37039a 0x169a0e6c013002e 0x55c0ad825308be) (w 0x1136289874e848b 0x84c04c44db805a 0x14ee0e4869e8133 0x5c28385290ced)) (q (w 0x169e0e68013001a 0x18ca2e9c21314f1 0x1966118862d11fa 0x2142002c2310009) (w 0x95c12280b7123e 0x55c0ad826d09b6 0x1aec27d876a848b 0x4c00680170cea)))) (q (q (q (w 0x19dc12286af0a26 0x3400b85070b4e 0x1132122c1cd0026 0x73428386770f5a) (w 0x4c00682450d2a 0x91434a8291002e 0x736009800d002e 0x1abc27d84dd0d3d)) (q (w 0x4c006867504da 0x19d2122c513002e 0x1a7c29485130d76 0x4c006801709f6) (w 0x9fc0c589a4889b 0x1a7c226875104a6 0x144c33a824509f6 0x4c006815b002e))) (q (q (w 0x3400b867702ae 0x5244e042458026 0x9162838244889b 0x1a3226dc37b097d) (w 0x6fe0df81b5053a 0x6fc13781bb0ce9 0x91434a84fb0d3e 0x904009800d002e)) (q (w 0x1504436855e8377 0x1d5c0b9426f8a52 0x91434a84fb0d3e 0x1abc009800d002e) (w 0x4c00680170376 0x5cc283876682e7 0x5cc10087e282e7 0x4c3ae846304fe)))))) (q (q (q (q (q (w 0x1d9a0ddc00d002e 0x119c25f42458992 0x25cc2248244853b 0x1bb4421827f0402) (w 0x5cc3f181bb0b16 0x6ee0098017001a 0x55c4b982db0ecd 0x9fc2cf852702ba)) (q (w 0x1f8c2c486ed1086 0x5c009800d02e6 0x56c552825882bb 0x162c37b85f102ae) (w 0x1f8c409868102ba 0x4c00b800d02e6 0x1a7c2a083b282bb 0x126c20a831b0656))) (q (q (w 0x35c0708731084a 0x1f8c0e6876314ae 0x4c00b800d02e6 0x55c0ad8a8c839b) (w 0x9ac0e6867482af 0x1a740dd815703fe 0x4c00b800d02ba 0x6ee1958b2a82af)) (q (w 0x132433b852910ed 0x5c00681730fc6 0x11244ac41cd8026 0x1a5414881cd03ff) (w 0x4c0ae869d02ae 0x1d720aec00d002e 0x1a54148815d135a 0x340b987e302ae)))) (q (q (q (w 0xb1a0abc013002e 0xad44c5415d842e 0x11a42338360839b 0x1bdc2ed8a9e848b) (w 0x55c35782db8b16 0x5c00681730fc6 0x109c20941578026 0x13c434f41738b06)) (q (w 0x99c29f85410306 0xbfc20e80d70b5a 0x13c60ab82fd05f6 0x169e118828b0e51) (w 0x11d4346c42914bd 0x55c1098a4f0dbb 0x144c33a47318b06 0x1d5e5a387318e62))) (q (q (w 0x126c2d8896b0bbd 0xe4419045b188ea 0x1614429869e8ec7 0x38439c85b1083a) (w 0xb14108804301ae 0x1bd43288863111a 0xaa43ab86f70dd6 0xbec1ae82ef0ce6)) (q (w 0x55c17e835106ae 0xfaa108c7310fc6 0x198c1b783ad0ad2 0x15840e58621162e) (w 0x150415982af0aba 0xeac061804087d7 0x100c177867307d6 0x1bb444486f70be2))))) (q (q (q (q (w 0x1bcc36d86eb11ae 0x120c23c869f0b22 0x1f8c2c284210d02 0x72c45d40418b06) (w 0x129c22a855d0ac2 0x120c21086810082 0xabc177867308f2 0x1bcc36d85410566)) (q (w 0x1f8c2c2869f0b22 0x31c2e640418b06 0x10942ef40bd817a 0xd441ae83570082) (w 0xe44367404182ae 0xe9433b855d136e 0xbe417783470a16 0x259c2a0815705f6))) (q (q (w 0x19d42f888d70db6 0x2b5c37b86eb0de6 0xbec20a80d70b22 0xbda1f5c47502ae) (w 0x142c1d686750ad6 0x4ac31086230cc6 0x235c2ce89770a62 0x1bb437589351086)) (q (w 0x10dc21a858b0dee 0x105406b83eb0696 0xbec33984750082 0xd441ae83570806) (w 0x1f8c15982af02ae 0x161434f85410b06 0x161433f869e8083 0x1f8c2c886eb0082)))) (q (q (q (w 0x108c1fe40418b06 0x13fc048867485ef 0x13ec27b86770fc6 0xd2e27f86748123) (w 0x2443578403005a 0x6ec2ef409189ee 0xd741ab82fd0122 0x2672048c15706a2)) (q (w 0x218c55c43eb84da 0x164421286eb0826 0xbf417d83eb0fc6 0xd741ab82111436) (w 0x1504020815706a2 0x2c5a22ac0910d3e 0x10d41b984830396 0x133c491855d0ac2))) (q (q (w 0x1bd4379888d0db6 0x10d61d785410b22 0x6c21a8a2b0dcd 0x9ac15a873903ee) (w 0x84450d82ef0ce6 0x11542ef80910d3e 0x55c1ae835106ae 0x286c1368a2a886b)) (q (w 0xd741a883570422 0x266420e455d82ae 0x2b5c2c880d70dd6 0xbf417d855d0fc6) (w 0x10d433a81570082 0x16f221ac0910d3e 0x10d422a85530b0e 0x6ac28387808abb)))))))) (q (q (q (q (q (q (q (w 0x104c20c813905c6 0x94c214829904da 0x1b9c13685990532 0xbec17f857f0aba) (w 0xa7c1088a1b05fa 0xd741a883570082 0x4e615a873902ae 0x1b0428985950ce9)) (q (w 0x265c38b8711126a 0xbf417d841308ea 0x1a7c2a0804102ae 0x4e411784290122) (w 0x11542a984350b7a 0x84637f86ec8273 0x1a0214cc65f0759 0x1bdc2f884211602))) (q (q (w 0x35c09c86af0b16 0x297c17e82fb083a 0x1bac4cc81570082 0xbfe048869f0b16) (w 0x218c0488b430d3d 0xbfc37380410d1a 0x55c1a8835d06ae 0xbfc28986e6886b)) (q (w 0x55c1a8835d06ae 0x157649a89aa88ab 0x59c21189430d01 0x35c07280db0832) (w 0x8c4177867304ca 0x1a3423a855c8b2b 0x115433a818b0b2a 0xbec15784350c5a)))) (q (q (q (w 0x24434f804105fa 0xbfc37381390d5e 0x55c1a8835d06ae 0x24641f86808083) (w 0xbec0b984271649 0x4e62c1815705fa 0x142434f82070ce9 0x117c4bb812b09ea)) (q (w 0x1c5c38789351086 0xbec20c80d70b5e 0x177c2c1804105fa 0xd741a883570272) (w 0x108c048412b82ae 0x4e42ef80410256 0x55c1ae835106ae 0x2460ab85830dba))) (q (q (w 0x13c2095c41f07f1 0x1a7c2c286f7126a 0x1624375886310a6 0x2443f189c708ea) (w 0xf1400d40418082 0x4e612080d28123 0x117c28586ff0ced 0x10ac2c485df0dda)) (q (w 0x144c3f1890b0d02 0xd441ab8041151e 0xff20b9c15706ba 0x242c3408173153a) (w 0xbf417c85130fc6 0xd5c1ae8041151e 0xd1a0b9c15706a2 0x29bc02f80690122))))) (q (q (q (q (w 0xd741fe80b708de 0xbf41a882fb05f2 0x24640986810cea 0xd441ae842b08dd) (w 0x1a040b9809102ae 0xd5c0208a8f1026 0x2460ab835d06a2 0x81e1d3847712c5)) (q (w 0x11cc256812114ae 0x53c2ef80b70bf6 0x17c444680911496 0xbbc33986f70dea) (w 0x1a040b9867505fa 0xd740208a8f1026 0x162c0ab835106ae 0x2444bb86768123))) (q (q (w 0x2462c586ed1086 0x235c46184fb0d3d 0x5cc33a89770dfa 0x24437385070cee) (w 0x55c1a8835706ba 0x5ce21783f88123 0x11240b984630d01 0x2440ab82f905fa)) (q (w 0x117c21585de82e7 0x1f8c409868107f2 0xbe4048844902e6 0xd740208a8f05fa) (w 0x1060ab835106ae 0xa1c14b88f11175 0x2464b9846508a6 0x16a0b9c49900b5)))) (q (q (q (w 0xa5c2cf42fd892a 0xd4631180cd05ff 0xd762dd83c91499 0x14a42ce8b550121) (w 0x1bac43186ed1086 0x27a2048c6f30db6 0xf2614885a310fa 0x65221ac921034d)) (q (w 0xec01b41958316 0xee24f8adc806f 0x3f217bc3db05ed 0x115619684b11526) (w 0xcc62c283311341 0x12c61ed846707f5 0x23ca278c4c715b5 0x11a44b444f5898e))) (q (q (w 0x7440e586e28b2b 0x38e07189108b33 0x5622d8c3df1545 0x58405d80c5050a) (w 0x176c13288b711f6 0x183205dc231126a 0x188c33540c58722 0x39c46a821882b3)) (q (w 0x18840d885cd0c52 0x58616382c303c6 0x13d201ac1d70069 0x125456e41d782d2) (w 0xf7c06783fa89eb 0x2b42b884468c1b 0xf6c25884f5092a 0x18c1b885808963)))))) (q (q (q (q (q (w 0x40c09383f30152 0x17e434480fd0bf6 0x196a054c0c30bde 0xdc614882a90462) (w 0x2b0c55b84b101a5 0xf84233841f07f6 0x115c3b484728963 0x196e2e486208c53)) (q (w 0x23da335c5070f41 0xc94007468d88fe 0xdec44f45e18bc2 0x2bda36ec43b0736) (w 0x275c5b043138626 0x24e42cf426f84de 0xbb4175827f053e 0x9be294826f0406))) (q (q (w 0x25da175caa1134d 0x265a398c83110ca 0x187a3abc65f0fa6 0x157458942998532) (w 0x297a2aec18b0d22 0x1a4655380f301e2 0x23fa31cc3cb0c71 0x227a360c9350d82)) (q (w 0x24521e0c3b90782 0xf023b3c2130522 0xf0625f84c5092a 0x1e8c4cb85c10e2d) (w 0x16822e0c77b0426 0x16dc29781e708a6 0x193442186db0abe 0x1e5c14888b10c92)))) (q (q (q (w 0x1c3420184a50f4a 0x17043bd82130aa6 0x16dc15688aa8b6f 0x16de3bd87a30426) (w 0x24d42e585130ef5 0xad43d188530e2e 0x262439a45c189f6 0x25dc2e0876f8892)) (q (w 0x14a422286b508ea 0x1c3433584270b72 0x17063bd87a30aa6 0x9c42e0850d0f51) (w 0x1dbc4bb45c1933a 0x10c435a8475091e 0x16e43d08529088a 0x1e7428687a90e1a))) (q (q (w 0x141c3bd87a30b82 0x38c39a448f8a26 0x38e0a581490e3e 0x209a272c4e51431) (w 0x17060a5871f0186 0x1dec3d180691249 0xebc257476f8406 0x1eb6222877a895f)) (q (w 0x1c3428986b50ef5 0x1ea429484fb0f46 0x1bf2413c5070f42 0x264a416c709169a) (w 0x15b44ad80e50312 0x21f610a8b40907f 0x1c42455c4fb0f45 0x1b062d687170d82))))) (q (q (q (q (w 0x120c06688270b39 0xacc157879708f2 0x19aa413c7a90d82 0x1ea40c58827088a) (w 0x1eac28687ab08be 0x19ac286870c8cd7 0x1eac45587ab09c2 0x218c3ab83ac8cd7)) (q (w 0x144c3d5475791ae 0x123a335c66b0ef6 0x1eac335879f09f6 0x105c221857e891f) (w 0x11ca057c0ab015e 0x1e7a221c449074a 0x91c44f457f88e6 0x11fc5184827876a))) (q (q (w 0x227c1da88d58f3e 0x1e741bd8449074a 0x2352474c6dd0f96 0x1f2c3ce88e908ce) (w 0x235636e8449074a 0xcac21e83430825 0x209c23585850dba 0x23543cd88130f3a)) (q (w 0xad4556434386f6 0x13a41bf8a6e887b 0x16744bb852f063e 0xfb41f9856907a2) (w 0x1e6c0618a451492 0xed444f843308ce 0x210c46b84430f3e 0x162437686eb1112)))) (q (q (q (w 0xdec22487970f52 0x15fa18fc3430f46 0x11241d2831f0786 0x1e542248970863f) (w 0x104a18fc31f091e 0xd0e2c1842307b6 0x10fa1bfc4c71631 0x128444f443f94ce)) (q (w 0x3c43574443893e 0x15fe27b870c88d7 0x8740a28087005d 0x1b760708b2c805f) (w 0x15a4209831b09d1 0x121c58244138796 0xd4e1a78352904f 0x11aa46ac8d71421))) (q (q (w 0x16ba474c415144e 0x76c03e454f8a9e 0x130c18f84be80fb 0x10dc0528b3e83b7) (w 0x8a42dd8114886f 0x110c0698af2822b 0x1eac4e382b50e6a 0x106420a858308ea)) (q (w 0x108419680090022 0x172c3bd40d387b6 0x1bdc3868511126a 0x1e8c15a858b155a) (w 0x1cd42c185850f56 0x1732221c0d301e6 0xa3c0f28621159a 0xb0c1628a951406))))))) (q (q (q (q (q (q (w 0x191c2f389350bfe 0x1e5445289450e2e 0x1e5c15a89c7091e 0x1cd406b803f0f4a) (w 0x16c23a80d301e6 0x34e1ed84210886 0xae20f2cb1f0dad 0x1e8c38687a1057e)) (q (w 0x123c3ca84fb0a0e 0xd0c18d87a90b0e 0x1eb43d042b98a1a 0x1ea445585070a26) (w 0xae615c84750a1a 0x2be41be80ab05f5 0x283c3d542fb8686 0x227a1a1c4750572))) (q (q (w 0x1e7c24c844388d2 0x11aa1a1c43b0686 0x4344f7446b81e6 0xf6c1a183fa821b) (w 0x105c22080b48687 0x1cd4474846b0bc2 0x34c18886af104e 0xae43d583db0ea2)) (q (w 0xf6c1fd879f0686 0x99c11b8aca816b 0x11e458b8aad04c6 0x2d41fe40d3895a) (w 0x2cf43d040b587b6 0x27042dd87a912ee 0x162437688430292 0x16b21a1c2b90f56)))) (q (q (q (w 0x14cc4d488bb037a 0x1e5c59e87a1098e 0x1bac43188d70f4a 0x6f615c87ab0b12) (w 0x1c7c2b382270edd 0x14fc38681150b76 0x1cd40de848b0b56 0x1e542ce85270686)) (q (w 0xa5c30c884310c6 0x1bb43758291050e 0x1eac2c482010dee 0xcc43d183890572) (w 0xc7c233889f07b6 0xf6c1fd80b50892 0x217205ac3db15e6 0x15044d48537098e))) (q (q (w 0x161455683d90f46 0x187458b86c901b6 0x11e42e480d3082e 0x167425681d108ea) (w 0xf9420187a50f2e 0x210c37b893507b6 0x1bd444686eb0dda 0x80415c87ab0b12)) (q (w 0x6f615c87ab08be 0x6f2113c47513f9 0x2234542879f06c6 0x162437586f510c6) (w 0x226c15c87ab0f3e 0x16ec2ca431f87b6 0xae452b87aa8687 0x2d418f80d7016e))))) (q (q (q (q (w 0x11ae3a885e0863f 0x120c2ce83690379 0x210c22484ad08e6 0x2dc52b80d70dda) (w 0x164437a888d016a 0x111a0dec2b90f56 0x6f401cc3f90072 0x105420b857108d6)) (q (w 0x35c18f83db0ea2 0xae43d580b714ae 0x1eac11380b515fa 0x126444f41bd8572) (w 0x35c20d446b892a 0xae444f87ab14b6 0xc7c0de879f016a 0x2d60de879f0962))) (q (q (w 0xb120dec0910b15 0xaa40218ad3038e 0xae62c886f70ca2 0x29ba162c4210169) (w 0xbec422431f816e 0xbee1ed84231586 0x157a221c4670885 0x8aa0f2c54103ca)) (q (w 0x16bc2a787bb03e2 0xc1a115c48915de 0x21cc5a24307804a 0x140c3ba44b18b1a) (w 0x10434b454f82ae 0x55e0ab87748acf 0x1e6c3d588130f39 0xf3c22886688b2b)))) (q (q (q (w 0x119c23488b288a3 0x1abe0a58ae88d2f 0x1b262fd89bf124d 0xa3c16081cb0b3d) (w 0x16bc0f885aa8e3f 0x119c23486e68ea3 0xa444ab82c08edf 0x8fc08642c18552)) (q (w 0x8fe0a38a0a821b 0x226a3bac4691575 0x109455a47ad8856 0xbf61f082fc90bb) (w 0x28021f0c5850d21 0x8c41af46918a36 0x70e2dd81c286bf 0x1a921acc3590741))) (q (q (w 0xee41d143a1851e 0x1a9600785668773 0x58c0d081cb150d 0x1bb442186f70c32) (w 0xd461a8834c82c7 0x2aaa439c4570401 0xd04262489b88fe 0x29740d0489f87f2)) (q (w 0x15541c786909157 0x16ac25489a903e2 0xa5443841f1938e 0x9e413b82628aab) (w 0x9401088f290e3 0x164c47d81a30cb2 0x5a426382310316 0xaa454c86068043)))))) (q (q (q (q (q (w 0x2acc06284088cb3 0x31c07f40c581d2 0x136c4e048e980ce 0xe342d544db8936) (w 0x125c14e48f1871e 0x23ee10b88b0853b 0x1b02059c0b30281 0x23f60c581418a82)) (q (w 0x18fc03386c306bd 0x5a42c982650346 0x8dc052866e86bf 0x1af430085c70b86) (w 0x232453b8027039e 0x292a013c835098e 0x1572052c3dd08ce 0x2720e7c0e908fe))) (q (q (w 0x2d5c0cc409d8706 0xe0e49385cf0333 0x1744087c10f0249 0x36c52b412587be) (w 0x194456785cd0eee 0x164437b85f10bf6 0x86459782088abb 0x1ddc3138a6f00ca)) (q (w 0x21d451185c70b9a 0x218c44688b111b6 0xa3407280db0ca2 0x1bdc37586f50502) (w 0xaa42c88ad30572 0x1f4415c80e50aba 0xa362638ad48413 0xae607e845d0205)))) (q (q (q (w 0x14d44d4810908a1 0x16742d582b106c6 0x76c224847508d6 0x2d43cd85c10782) (w 0x1bb4421848f0f2e 0x1cd42dd86eb10c6 0x13e43d18425089a 0x16ec28883c30ef6)) (q (w 0x26a44cd8438816b 0x16ac3a889bb0a66 0x216c52283890b3a 0xd0c224844308ea) (w 0x38c215815103b6 0x16ec05a879d0b2a 0x1dec2c387970f4a 0x1e8c263848f0a22))) (q (q (w 0x1bdc2f888d109f2 0x1bac43186ed1086 0x14d4170859e816b 0x1db2071c843106a) (w 0x76e23f86f5111a 0x1e62158c47f0ea1 0x1e940de42e18bae 0x14a43b343c18f2e)) (q (w 0x1e541e0848e8873 0x8442c743c18872 0x110e23f86e88423 0xa0e14182370e51) (w 0x8b2228c0e910b1 0x1002116c83d1076 0x11941a64315862a 0xb0c4ac8451166e))))) (q (q (q (q (w 0x1ba424684890522 0x1e5c3d280e90552 0x11462c3848f0f2a 0x1e5422885b70f39) (w 0x14343d48587091e 0xb0623182c088a3 0x114222ec0bd0c41 0x19aa228c4fb0a26)) (q (w 0x1146228879f0b0e 0x11ae156848708f5 0x123e148845f111d 0x5422aec5990b3d) (w 0xfe20a8c5bb0292 0x24cc3ca45958796 0x170604887a08b6f 0x1eaa06cc0d90cd9))) (q (q (w 0x12c638684510962 0xbca2dbc2bd0b6d 0x12a2179c40d159a 0x2762254c45b0ca6) (w 0x1e821e3c229078e 0x34a05ac0b50a06 0x11e43cb866d1182 0x11443d587a50eb6)) (q (w 0x11e43cb89f30d8e 0x115c3d2875b0906 0x34e22887ab0f36 0x210c22886290f55) (w 0x222437b893501a6 0x16740e886f5111a 0x163437688430b42 0x1e6c22b84510f56)))) (q (q (q (w 0x196a069c79f0aa6 0x14c42d582b30c12 0x2ab40ba84570b3a 0x1e6c3cb87a50afe) (w 0x1bb442183c10f42 0x1ea42c886eb10c6 0x1eac3bd879f01a6 0xac35340d388a2)) (q (w 0x62c0b245d1804a 0x2312329cb170d9a 0x1e941e08653071e 0x16bc5a282b10f2e) (w 0x11fc25486eb10c6 0x1bb442182c50f3a 0x1eac2c686f5111a 0x13cc3d1438f88a2))) (q (q (w 0x163437588630eb2 0x173a1e0c4510f56 0xd340c580ef02c6 0x1ea41e08b170d9a) (w 0x2d1415888d70f2e 0x12a42d7883b13da 0x2234376884308fe 0x76c1c787a10dea)) (q (w 0xb143ce86eb10c6 0x1e9422887ab0b1a 0x13dc25840ef8ef6 0xe3c3d080ef0aa6) (w 0x1634162879d03b6 0x1e7c22887ab0ef6 0x3be28880d381a6 0x1e7c07784ff0961))))))))) (q (q (q (q (q (q (q (q (w 0x3be06982c50f3a 0x58e22888790f55 0x1e5c3d28629162d 0x1bb4421859d03a2) (w 0x1eac43984570b1a 0x58c241847908a2 0x25dc2bf87a082c7 0x14443d4438f8aa6)) (q (w 0x1bb45568843071e 0x1e6c22b858d02c6 0x11443d580d301de 0xaa42db40d38f3e) (w 0x1e542c686f70ca2 0x1632077c4510f56 0x1eac06980ef016a 0x145458840b588a2))) (q (q (w 0x3a437b89350dd6 0x162c27b85c081df 0x2d43d487970f4a 0xbfa0b1c4510f56) (w 0xb143ce8b230a62 0x18243cb87a50f36 0x210c55682b3055e 0x1bac43185ab0dda)) (q (w 0x2d438687a90b16 0x295a162c4510f56 0x97c0c88621017a 0x9245aa84ef0a62) (w 0xb14409882303ce 0x222446b88630b56 0x1bac15782b50566 0x162c55686090dda)))) (q (q (q (w 0x1e940b187a30e1a 0x1ea406984a50f2e 0x2d622887ab016a 0x22aa069c3610bc1) (w 0x58e0c289350c32 0x27da162c7fd0169 0xdb449842ff88c6 0xaa40c586c0871f)) (q (w 0x11460778a908783 0x5cc00a44b18b1e 0xde41fc417385fa 0x2cf401642fd88d2) (w 0x23ac4f943798806 0x16bc2d683951176 0xc56234831489e7 0x14563068ac30d29))) (q (q (w 0x12623f82bb0091 0xb9c3c081f900b1 0x1ffa0fcc59705da 0x10c4214880b1212) (w 0x141c016879085cf 0x15fe48482ed8a26 0x144c2dc850703f1 0x7e6136857f1016)) (q (w 0xfac3ff80e912d9 0x226459d88148aff 0x1c0c283838d0be2 0x168447c88f70e12) (w 0x30c231857f1016 0x2d417381f904fe 0x100c17641f99042 0xbb6273833a85cf))))) (q (q (q (q (w 0x220c350883b1622 0x1ffc23f845f1236 0xe3627d881d05ce 0x1d2402f891315d5) (w 0x130c1ce88ef068e 0x119c05b80030e46 0x227c0ea85670632 0x3a40c5886b05fa)) (q (w 0x1e443a685750aee 0x16e421685070ffe 0xe3440583eb0a26 0x1fc421784fb103a) (w 0x2d4136850d03f2 0x18ec465855483f3 0x8c417ec18b04ca 0x13ec40e431981d2))) (q (q (w 0x144c3c881f90632 0x119c12587f08633 0x141c40a85130f22 0x26a43ed89da8497) (w 0x48c08381050212 0x235c35c85f902d6 0x26ec31686330c6a 0x1d243f88295000a)) (q (w 0x1c8c1b184db08d2 0x1f7441084c70496 0x20540b488490862 0x16e428987910a0e) (w 0x1c82002c4490182 0x212425f84c5092a 0x1ffc27d881d000a 0x7e42dc84310632)))) (q (q (q (w 0x4160348a46800b 0x7e400286311015 0xd7a002c1f9153e 0x143400241078316) (w 0x24044818104800b 0x840d185190396 0x1aec42085930196 0x860c5823102d2)) (q (w 0x1a12082c6370b39 0x12aa065c2310196 0x221c57a41098906 0x2552091c2310aaa) (w 0x17543f241f98ada 0x1c242ed8ac08497 0xd7e23f847a8633 0x21ac2f7899503a9))) (q (q (w 0x1a42e587f10c82 0x15d42bb82b510ce 0x165c3a4872d103a 0x5240a5850709f6) (w 0xe3440585b90862 0x1407485130f22 0x202a002c26d0a1a 0x143ff83eb05ce)) (q (w 0x8c408340058a1a 0x13ec010881c820f 0x144c3c88507102a 0xaf42868005016a) (w 0x22dc07b81a2800b 0x24d430c85db02ce 0x1bdc15780db01ca 0x62c2c7815314ea)))))) (q (q (q (q (q (w 0x63c47181f48043 0x54e15981eb0a9a 0x103205dc1690175 0x204c3f841678492) (w 0x7ae212842b0ffe 0x7d600282db1051 0x217c13281e912f5 0x11a40f741e98462)) (q (w 0x2acc01989e483df 0x1bac13f883b04b2 0x11241da858d0402 0xf2c1ee84010e46) (w 0x21ac18883150afa 0xce40987f101a2 0x15ac2b48a1d0189 0x14cc46484d70456))) (q (q (w 0x218c12c859d02be 0xa5c41a88431076 0x80437686eb04fe 0x205439183890b1a) (w 0x112423384690602 0x8f430685b115c2 0x1fc40198567019e 0x7d405a88211026)) (q (w 0x2d9a019c0051052 0x218c2d685af148a 0x1bb437582b51086 0x162c3a485350a66) (w 0x106c40e80f1051a 0xc0440a87230662 0x2b843d6844908ce 0x1f74067860d0b62)))) (q (q (q (w 0xad417f40c587c6 0xbfe06287f105cf 0x188c36386cb0a6d 0xe3c2b681530ab2) (w 0x210c43183f307da 0x74414389351112 0x1bdc37686eb0de6 0x118c2c68233135a)) (q (w 0x1d24557881d0186 0x28406287f105fe 0x1562062c7dd1042 0xf440dd881d02a6) (w 0x218c1f6856d0796 0x74414389351112 0x1bdc37686eb0de6 0x20842c68233135a))) (q (q (w 0x30c2b3801d0fba 0x159c4fc87f108c6 0x2d401987ff018a 0xce002882903ea) (w 0x1bb40c7818b004d 0x2054180858b0372 0x208405b8b3d130e 0x9e40e80e10fba)) (q (w 0x14cc33c807906ed 0x26a42e68465071e 0x142c40a80e30c42 0x138c11b87910916) (w 0x172c41885ad031e 0x218c4a68a0304c6 0x1bb437589351086 0x3843ee88210dee))))) (q (q (q (q (w 0x1e640e858b056a 0x16140b940c5807e 0x1fc41ed80c50f5a 0x54e1c2874905ce) (w 0x13c40a830f068d 0xa7c58b81430a66 0x14fc14b85ad15de 0x11241d182010b3a)) (q (w 0xca44d9849d0116 0x208439180030712 0x1d2440987f10fba 0x218c376884301da) (w 0xfea0ddc58d0dd6 0x1eb40dd846712c2 0x17c440987f101d2 0x12f2173c58d0dee))) (q (q (w 0xc0dd847508d2 0xb9c1e583dd0812 0x1fc42c686eb1076 0x54c3ff80e91026) (w 0xce00288290066 0x1d241ed80ed0ffd 0x6440dc41538292 0x12dc3e5881d004e)) (q (w 0x1ffc07080b707f6 0x18407d402781da 0x12dc3e5807880c3 0x3b43ff806107f6) (w 0x5243a480e102a6 0x312030c14b0e5a 0x33c2b381730b0a 0x3b43ff802700c2)))) (q (q (q (w 0x2d40a9886b0f5a 0x1fc2013c1490e92 0x1d240708027165a 0x20a40fa80330292) (w 0x1441481eb000a 0x223423f891a804f 0x20a43ff858d0dea 0xce013880b000a)) (q (w 0x159c030c227144d 0x49203cc0b513f2 0x202c03c80cf01e2 0x6ac1714079816a) (w 0x55c12d8177056e 0x3ee13f89ac818b 0x12aa062c7f1018a 0xc0c1d4894f0c72))) (q (q (w 0x3940358889111a 0x1bb437a80d701b6 0xfa42c78a5714de 0x2dc22c80d5003a) (w 0xe2c54181fc824b 0x49459d80ad0712 0x1ac40a881d011e 0x15a4012850b1126)) (q (w 0x171406d80e50796 0x235c07e8103129e 0x1bb437585f11112 0x2dc3ee88210dee) (w 0x1e44062845913c6 0x1fc440580b501f6 0x7d4013803300f2 0x3f406b80051052))))))) (q (q (q (q (q (q (w 0x17c43c880c5016e 0x163437a888d0dee 0x7d405a803300f2 0x1ae0028829004e) (w 0x17ec25983d11385 0x30c4a785c512b6 0x222437b85f108b2 0x163437a888d0dda)) (q (w 0x1ac062c02d099a 0xcc20180790fe2 0x1441481f5016a 0x1e42035c0271016) (w 0x20a4035826b018a 0x202c0fa80b5000a 0x3160198403004e 0xcb4537820b08e5))) (q (q (w 0x2dc06784490ace 0x27e41bc830f0992 0x1e4401680c50fe2 0x2d4201806b04d6) (w 0x9c405803303ea 0x782035c0051052 0x39403283cf06ca 0x171442684b301b6)) (q (w 0x223407e8103129e 0x1bb437a85f11112 0x1164061858d0dee 0x51439680790fe2) (w 0x7d43ee882100d6 0x20a4013880b0066 0x3940f0406b800a 0xf441e7802506ca)))) (q (q (q (w 0x213407e84b30206 0x1164061894f0b8a 0x1bb444486f70be2 0x962c686f5111a) (w 0x208403584210fe2 0x202c00288290fba 0x1d22019c033004e 0x9c4058033104e)) (q (w 0xd1a013c0051052 0xfb2019c05d00a2 0x12641d1405188c2 0xa5443b405d864a) (w 0x1e658787e480d7 0x316261843b0989 0x1d8207dc0c90d0d 0x7ba092c75d1026))) (q (q (w 0x38c45d41538856 0x167425481f082ef 0x76c4218863111a 0xa1c37686eb0dea) (w 0x117c1008589052e 0x6ee01883568357 0x29b4464836f060d 0x7864318b4483b7)) (q (w 0x10320f5c5d50f5d 0x1b5c01441ef8d16 0xb601680b48053 0x24ea0f8c45f0791) (w 0x33c12c41fd879a 0x11dc51d420b847a 0xf6c21183f8844f 0x210c32785f285cf))))) (q (q (q (q (w 0xbfe14785e90bde 0x25da141c2a10505 0xad423d4303933e 0x22240234307890e) (w 0xdbe07483be862b 0x2cd21bbc00f1579 0xde650a80d1006e 0x1ec21c6c2910ef9)) (q (w 0x5435243a98522 0xa4406f43bf8032 0xdde00a83768793 0x2252066c5470199) (w 0x10a43c240a98152 0x111c05682f887d3 0xefa206c3f91586 0x279c516442d877a))) (q (q (w 0x2ccc41784ce88e7 0xa5418c859e88ef 0xaa42d343198182 0x12de43289728957) (w 0x25cc40744db932e 0x1d0424d87f689c7 0x198c0e2808c8a6f 0xeb44298aa90abe)) (q (w 0xe2c43186b70db6 0x21bc37e87030e0a 0x150415f84c712ee 0x3c420b41c58a52) (w 0x14a43da42bf87c6 0xad438943e38632 0x90c1f3455995ea 0xf9e2978b168487)))) (q (q (q (w 0x18ba1f1c3e30f79 0x3cc34a45758516 0xeac3ab457f81e2 0x14a44bb886f0dfa) (w 0x226a1d5c4c70a82 0x23ec3c8458588ae 0x164e1e283c30e3a 0x22ca2cbc5831345)) (q (w 0x9b405a45a7892a 0x16de14389a884db 0x22ca2e0c8df0169 0x25f414e8343157e) (w 0xfe21a1c2bd0e66 0x26da18bc697062e 0xc6c3c487c30d7e 0xfac2cb8507016a))) (q (q (w 0x1e4421884fb0f16 0xc5438745978a1a 0x1e2c09f829f10a6 0xf34286879109f6) (w 0x1e0c1e6892d0f06 0x22cc22085970f0a 0x12fc261844906f6 0x16e40a4843111de)) (q (w 0x141c3c443158f06 0x112442189770883 0xef44cb84c50e1e 0xc5423a84971166) (w 0x14343c884fb0f16 0x16e40a4843111de 0xa7432188b2862b 0x52421888ef062a)))))) (q (q (q (q (q (w 0x45c3c443158b72 0x1ccc28687910a0e 0xf6c58a43bd862a 0xef43c244318b06) (w 0x29dc47386b2877b 0x15643c544978a52 0x1ccc286879109f6 0xef41f580b5062a)) (q (w 0x10bc2c28782862b 0x1e1c27d878b07d2 0xef62868791062a 0x1e343bf83ab0881) (w 0x120c22b84fb0f16 0x1e2c2a0888308fe 0x115c286879109f6 0x17021d5c3150f0e))) (q (q (w 0x1ccc078804113f2 0xdf42c183db00b6 0x220c23a896f090e 0x1e2c2a0878708be) (w 0xef41d5878309f6 0x16e2868791062a 0x2d218ac47f1105 0x64422e43ab8ee2)) (q (w 0x3b41a143bd831e 0x1e1440987830856 0xd0e02d87930b76 0x10be02d8b2d0f25) (w 0x1e0c15a8a810ee9 0x16c3c980e1085e 0xf0c212844d0e66 0x273a220c3430b76)))) (q (q (q (w 0x1e0c34b84410b4e 0x113439980e1085e 0xd0c2dd83c3084a 0x17fc03f812e8883) (w 0x14d437b805d1336 0x162c29f854d0a66 0x1e243c58aad0466 0x10bc3c185030f96)) (q (w 0x1ccc15a878d0efe 0x16c3c983c3089a 0x217422484990712 0x16ec220841b01ae) (w 0x1e1203fc343084a 0x1dfc012412f9026 0x1e4c03f87870f1a 0x1eec45d434380b6))) (q (q (w 0x1e144b782b10952 0x1bac431878d0efe 0x8040e886f5111a 0x163437688430b3a) (w 0x16ba217c05b0f26 0x16dc1d64441962e 0x11d43e5878b098e 0x27cc30d86610882)) (q (w 0x7442a9878d0efe 0xd0e1a187830806 0xd0c29985030f11 0x1bac43188d7085e) (w 0x1fc3c3859d0402 0x1e4c2c686ed1086 0x2234502434380b6 0x163403f87870dea))))) (q (q (q (q (w 0x422217c05b0f26 0x1e1c217834311e2 0x2234375886300fe 0x16c3c9858d0dea) (w 0x1fe03f878708be 0x9cc05b84551465 0x1e2440d830f167a 0x8044bb871d04fe)) (q (w 0x12942de874f099e 0x1bb442186f70be2 0x1ccc2c686f5111a 0x1e4c03f8791104e) (w 0x2782084c45f00b6 0x265c25482270096 0x3a4588833b168a 0x1e443c6878512de))) (q (q (w 0x20ec376884300fe 0x1bd444686eb10c6 0x89e02d87930b1a 0x42611384210211) (w 0x1e22113c96f1235 0x1e443c6877f037a 0x106a139c05b0f26 0x2cf418b85b1156e)) (q (w 0x19d413980a5061e 0x4243c3842b00fe 0xb6c05a427387b6 0x16c3c9827313f2) (w 0x2bc44438a9e84e7 0x1e4c584878a862f 0x2a5a1a1c79100b6 0x1b4400188b3009e)))) (q (q (q (w 0xad41a182470662 0x1fc1c2832d0e66 0xf6c08487870856 0x1ae294806a8007) (w 0x2a42001c00304e5 0x265c4c883b709ca 0x218c46b80e90a82 0x123415983508213)) (q (w 0x16ac55681750c12 0x218c376884315de 0x93a139c58d0dd6 0x182c331832315ce) (w 0x15242a380ef0326 0x20ec074810904e6 0x93a0c9c58d0dd6 0x40258a390b52))) (q (q (w 0x424139819301de 0xc3c2858d0dd6 0x16c3c9878d0efe 0x250a001c07f0f22) (w 0x176c2b5856907de 0x32437688890dee 0x14b449e84d48097 0x2362ae808c8327)) (q (w 0xc8e29484f70f11 0xd0e37588630c0d 0xd463be838d1589 0x8021f7c58d0f25) (w 0x15d43be442f871a 0xf6c57980b700b6 0xd543c144558846 0xd5602d877d08aa)))))))) (q (q (q (q (q (q (w 0x27e446685b10ce9 0x1e0a22ac3db0616 0x160c22a845d86a2 0x20aa22ac05b016a) (w 0x16bc38b8651071a 0x1df439982ad090e 0xfa422a44e580b6 0xd56201835509ca)) (q (w 0x89e327888d044d 0x22ec356847d1235 0x2a944fa85f105fe 0xb1c0f180e90542) (w 0xe3422f82270586 0x16c3be878d0efe 0x7243c542278f0a 0x27b417941c989f6))) (q (q (w 0x1ab435085f11076 0x3a44fa878d1236 0x1e1427d878b06c6 0xd42150c35512de) (w 0xab444242c780b6 0x22cc24f87331056 0x1df41be8aed08ea 0xbce1ed858300b6)) (q (w 0x3cc51984ab0169 0xbcc06b8b290e66 0x1e0c02d838d0efa 0x89a179c2a1058e) (w 0x117c09384b306d6 0x17dc02d80b7071a 0x21442f886ad0bd2 0xbca093c0b70f0a)))) (q (q (q (w 0x49e093840307d2 0xec45985e11485 0xd94239403b8e9e 0x1ccc01d80d70f8e) (w 0x16c3be80c308d6 0xa8421484570b06 0x115c235877c844f 0x18f430342f380b6)) (q (w 0xa3c31189a9031e 0x298c2418959069a 0x35c14182a913fe 0x1e2c3c6877f0076) (w 0x160c02d877d09f6 0x1cca01dc42908ae 0x1e0c113803b05e6 0x14343c8403b8542))) (q (q (w 0x112459e8789038a 0x1e34201803b108a 0x16c3be84fb0f16 0x8f405a403b824e) (w 0x1ab42ad85a2824f 0x3f42f485f11086 0x238c2b041c592be 0x62c25842278a92)) (q (w 0xa3e1488a1a847b 0x2d20bdc17b0169 0x95c05a425384a6 0x95612a80b484af) (w 0x2d212cc2590169 0x33c05a425b84b6 0x34606880b4819f 0x2d2128c2510169))))) (q (q (q (q (w 0x8ec05a426b84d6 0x5e60bc80b48477 0x2d20bec17d0169 0x274405a417f82fe) (w 0xbce3c080b48543 0x2d217fc74d0169 0x7dc05a421f843e 0x88e11180b483ef)) (q (w 0x2d21a8cac90169 0xcdc05a435593f2 0xd961ff80b4866f 0x2d202cc0590169) (w 0xd6405a436b916a 0x70e0e180b486b3 0x2d21bec241156d 0xfac05a43e98c1a))) (q (q (w 0x7560ea80b487d7 0x2d21ffc5b10169 0x90457e4455917e 0x115e59a80b48483) (w 0x2d2235c5150169 0xde405a420b8416 0x20041b78a56816b 0x1fcc27d87ea86f3)) (q (w 0xde6061837888e7 0xde223ec0e50a45 0xde63f281490b0e 0xeb626385410759) (w 0x137a258cb2d0fc9 0x149c18081790542 0x16741f9827f0fee 0x1fec23189ad0122)))) (q (q (q (w 0x1bb442188890f8a 0xe540f342a18b1a 0x14562d685af09cb 0x70c06182a10ffd) (w 0x92c13584b106de 0x92e3f283790ec2 0x362150c4630fc9 0x1bdc2f887c50ff6)) (q (w 0x16b41ca824b0f0a 0x1bac43185af0916 0x24a1b7c7e50b1a 0x9840968095033a) (w 0x28241ba856d04c6 0x179449a836f0ed2 0x16bc12587850dee 0x16b429f81150e4a))) (q (q (w 0x149c3ff86eb10c6 0x1bb442182a10b3a 0x20ca049c7e50b1a 0xfcc2b6869b018e) (w 0xd241c78a090926 0x11a04ac8431112 0x25428a80c7879e 0x1f143fd84a50126)) (q (w 0xa8444486f7126a 0x16b42d783950dda 0x1f942c686eb10c6 0xba411480788127) (w 0x1ffc2dd8093053e 0x168413f824b06f2 0x163437688430542 0x19c0158a7a80f3)))))) (q (q (q (q (q (w 0xf442e6809391d2 0x30c02383f308fa 0x1bdc30c85f10f8a 0x188412587851112) (w 0x16740e887fb055e 0x1bb442182a10b42 0x25615987e50b1a 0x1f143fd80c709e5)) (q (w 0x29ca063c86303a2 0x151c3c780a305ea 0x2ac42e886b08147 0x240c0c480a307e6) (w 0x151c063887104f2 0x2542d685af0aae 0x167403c89770a5e 0x1f143fd82a10b42))) (q (q (w 0x222437b8619126a 0x1bac43186ed1086 0x92c3c287e50b1a 0x25655881e680f3) (w 0x892051c5070fed 0x157c0d4827711c6 0x1bb4421887716aa 0x16ac55686f30db6)) (q (w 0x162c30486eb10c6 0x5400789c8818f 0x1b425187e2825b 0x8964f48792833b) (w 0x962114c3b50859 0x92e2d2815f04fe 0xf41fe81df080d 0xffc3f1817f01a2)))) (q (q (q (w 0xbe01782c4807b 0x129421d835308dd 0x77c5798a1683bf 0x77e40083db0842) (w 0x20a4257867f0d41 0x1cbc3688503103e 0x1bc0ce804f005a 0xd543f1832d068e)) (q (w 0x10841bd88df019e 0xfdc22484751002 0x179c41e85ca84f3 0x13c36880f9103e) (w 0x3843bc835700de 0x244c57a40f980be 0x17c01880f9019e 0xe6c1a382b501c2))) (q (q (w 0x285c37385e10e96 0x1de405b83f704f2 0x3e621d88010842 0x16ec35741df83be) (w 0xa8605c885684f3 0x31a1a4c3db0f59 0x154c1df43538a52 0x12ac3db436f9142)) (q (w 0x91c24a89cf0b76 0xdd4035881c86eb 0x268c56e833701ae 0x203c1ed842502e6) (w 0x1dac17d881f0992 0x1b3a035c247092a 0x16bc47584d30922 0x218c131856b046e))))) (q (q (q (q (w 0x1bb43758935106a 0x203c40e858b0dee 0x4e41794337856a 0x16ec42a813504ea) (w 0xf0c28889cf097a 0x1d0c20a80d7066e 0x10340568385065a 0xfe41fd84470602)) (q (w 0x207c03585711586 0x91c24a876b05f6 0x13241ed84250866 0xad4053406b8fa2) (w 0xe1402a874300ba 0xfec05580a78d3e 0xcc4192881f16ba 0x1094218841b076a))) (q (q (w 0x1ac1b7413587b6 0x1ae1ed87ad026a 0x4d64bc8ac306f9 0x105400b80390031) (w 0x2b0c1be81390836 0xd241ed84250ae2 0xf6c21281350073 0x11aa09ac38508ea)) (q (w 0x14340a887e315c6 0xd541f481518ace 0xf6c2128385026a 0x1ce438d846a826b) (w 0xd412942f387d2 0x9d42b2809b00fa 0x15dc20a851100aa 0x10940b9832d00a6)))) (q (w 0x1f8a01ac5bb0786 0x16ec0a6803505e6 0xf0c28689cf097a 0xd5409a84750692) (w 0x10941f483db07f2 0xfb 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,117110941745192),(2,16711688304),(3,1769950938648330244),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,657604719426961424),(15,238048294158341),(16,4464589504027491213353),(18,544993835538358338),(19,16107708528),(20,1873559574775898160),(22,1026874047126208553),(23,515044718680813022298518986804),(25,972891881876021383),(26,23478135670101836673309677295885881811296922402868),(27,990910679572848773),(28,5010312312223141540234054945783861),(29,1121514515990323240),(30,41210936214679096307078877791250219060),(32,80273342496881),(33,36573917050359472655269910),(34,589428544549207645122482387220103726178308),(35,22817710162),(36,7748727251622107094533238587801676),(37,1697912591500353589),(40,56494339966751504211282830064504635412),(41,999917878961578119),(43,6247244621162532862840330308976646),(44,1112492474402897972),(45,136902151045160),(46,8781663607213365256334),(48,7969961801182646050913),(53,1013430876867567718),(55,9150242661430939549736),(58,1116968032187777040),(60,8301998720050741059670),(62,596755109130442398852530823220),(63,132504104534056),(64,195720251220036),(66,539804728798110070748749037703),(70,122115527851567399295246396),(72,1697919189040013378),(73,89470841211007741983006725),(74,462801633230767016998571444031535125348372),(76,508960090045816873),(78,66800826302577616448790670),(79,68009752068149049088393352),(81,136903559774294),(82,125909182669013),(83,38219868953354241644795490371002900582),(84,450410545976672297),(87,609134811717862121814629720211),(89,67102393472023290514137230),(90,8117540287062052216884),(93,130870131137927084392128534),(94,1824004582758588422),(98,9445746396066469249184),(99,4464621033075992510530),(101,463926291117547561),(102,34156250072239479542202414),(103,117107988783156),(104,117107988668468),(105,981902930092851399),(108,5679337159514763458467752835358751),(111,59377990484028),(113,229254953189421),(117,170430141087763),(118,712735),(119,207265391632422),(124,614085665254412361148377342038),(125,1697907642758242340),(130,3984951634064719511572),(131,463926290513469462),(132,1860053174141640791),(134,968376734893375635),(135,554662427453368371873836073107),(138,8892402629996791210129),(139,62129185677343),(144,193521630584909),(145,434207),(146,117661972586617),(147,12013690932),(149,8302025743299115630788),(150,981897982155931678),(151,963862687354888232),(152,3468267136524163956758),(154,68010194889106351824478303),(156,81923415244853),(160,62129319690278),(167,1031445275242807444),(168,37389000046418042312440263297748467764),(169,123709353992340),(170,77380144799411771631214737),(171,1966243),(172,2211045118801780238390740591689772),(174,1441214007528095761),(176,29233155003409967067571156671931067075947470667780),(177,1950086129596571684),(178,13909308957866978517030),(179,14094852755069543768086),(181,13134536697925339521029),(184,10773132750418941878276),(185,74357239914028594649202823),(186,25636487227),(187,69288159465800236891168511194678378542),(188,125905424130100),(189,95118829854772),(190,125905692565556),(191,125905155432500),(192,1026915284316102788),(201,111234309995293603084910637),(202,1396172512890789910),(204,8276203673190637121831117018202178),(205,1697917539571245097),(206,5030572436185560181224341767266424),(210,732948758531360015135107252228),(212,208914457813083),(213,544988887534723138),(214,197369921331294),(215,169877902245910),(216,1769972931565568044),(220,66523003871254),(221,7637681711578803675270),(222,544997684433166402),(223,105565465632820),(224,66524815990806),(225,596755108134178579246958764084),(226,34155733486830477711163412),(228,9187235206776907898920),(230,20804157471),(231,508963389251969065),(233,1026918033095172228),(234,68915560921586090655121460),(235,31133566403653505653219348),(237,881511235427155532821632942089),(238,131957301805245),(239,74961629059376506982899798),(240,227056533905495),(242,4169450606049742061616),(243,2150173131189928875084353894891550),(244,51509735027119074660960467526392889348),(245,116561117970485),(247,3579091739247999762454),(248,508966138030858281),(250,131954348261429),(251,77378373727300121617637428),(252,414377898384998420),(254,486439343130058772),(255,14831591484),(256,8120926268),(259,18777495616069006601509136089575776260),(260,66527567814721),(261,959370085729984564),(264,66528037609564),(269,124836496353389807105884210),(271,633889380303826197060912398352),(273,633894216007104696812518670352),(274,96723215910901609593839676),(275,1720577375378997295),(276,131956496613585),(277,7748157799204035792583537354842156),(278,1860034479557951510),(281,8121057372),(282,8120868872),(285,12550823988),(286,544992185599467542),(287,8301967182756440096913),(288,10000326709),(289,1032471614878064949296198230053),(290,1013431426489106595),(291,127008694296791),(292,25636233287),(293,114854520570872136850636837),(295,207263780880446),(296,101715899752500),(297,846777896962129972),(298,846777896961998900),(299,828760198978109492),(300,846774597487591476),(301,846777896022474804),(308,508963388580479007),(309,106115288604724),(310,136902151184436),(311,77378373727299019018657893),(313,4464621033075858137154),(316,72846082639510307979403409),(318,119859586490514),(321,4362559510),(326,544994935452770372),(327,981897982156210237),(332,59485184138905808780496886024922054700),(333,1013424828009685150),(334,77379554476576516424859807),(336,6308945939),(338,7637744768021773295752),(339,292760366608539670),(344,210013231177775),(347,869299742987010207),(348,15090697708023262289940),(349,1720563079983022159),(351,9076798002144061153427),(352,5704785968),(354,869298643609600052),(355,136900472643624),(356,60478978506805),(358,544982288719904821),(360,10773132750418941878293),(365,991285),(368,262470492258846274375257702404),(371,1121517267924459716),(373,495452590638088233),(374,12618072902607330533415),(375,80273342496835),(378,32039670540121858879045636),(379,1121514519011033236),(380,887298196832829572),(381,9187478468785342161058),(382,463899902033076246),(383,7969952807729501462580),(385,196270409687132),(387,6510313503),(388,1459221259950268420),(390,972890232742617221),(393,8449622214436684669076),(394,60479649841239),(395,4161183775),(396,884789),(399,10000211976),(400,1468220762757849094),(401,1040423880483512360),(408,8523409190731657134287),(409,2251609936497299083896645445173292),(410,1035945575865442438),(413,188022998622278),(417,25300942913),(420,123709488275661),(421,1040411787265081384),(422,15053020595190753755202),(424,7268863942936511954996),(425,4464621033075858251842),(426,118211795263540),(427,932334193106534532),(428,6288118967999384559053204967817238),(429,18445188631978360631351094354817597470),(430,8892344074404938391697),(431,53332488675390),(432,119860593524899),(434,8117526774614707970100),(437,101166009712692),(439,119860593524838),(440,532533),(443,981900731069595794),(446,83023128199221),(447,544997684231839812),(449,58488323989294119036227468410065305604),(450,123709487833223),(453,1612345298024800335),(454,105564391055400),(455,25501999173),(459,1022653928924204386568060395590),(460,1603343596663906372),(464,175926222888977),(468,117660629778493),(469,846777896961876020),(470,108210888641608759284252750),(473,544996034964144169),(475,13208364209366274596947),(476,72846562295392469364818062),(477,68010194893606652984156305),(478,262474421304599456974683562005),(479,131956026753228),(480,60480052273193),(483,8892199926227688104071),(484,7248289854),(491,115456548303288441397321772),(492,14757800630218742456338),(496,69823657410009289765150852),(497,1080989267779911733),(499,279807396018195551250484289580),(500,990910679572701236),(501,1121520016703365172),(503,206724830396456),(511,972894630654926900),(521,886439425257565840973453123667),(522,999917878962077846),(525,123709488226454),(535,864783495552794664),(536,1121520016703529167),(538,216195324518252552),(539,2150170652589545835751205056823317),(540,62129185497129),(542,8121073695),(543,13209264929291949719559),(544,945818230016643570405973966892),(545,6510272577),(546,508963389520461865),(549,1585320401255964703),(550,77379554463065167451660447),(551,23623114843),(552,13909390023762601361430),(554,959370087072161844),(555,950360687451996212),(558,116561118822440),(560,262471398990104467996261335084),(566,15034196180),(569,116556286443604),(571,4169401060402500108305),(573,53332622934078),(574,153934379515911),(576,1585320401323089951),(578,1585320400517718047),(583,53331683188784),(587,508963389520248863),(596,1711561378957606989),(603,210564060848188),(608,391848905736060948),(612,125908847091925),(613,15436906723),(615,1585329197751697425),(621,508963389520461884),(622,508963389520125993),(625,14020561449285464145980),(626,2251609938311388875172779078991902),(630,262470492037476332793393168428),(632,1697913691146059812),(633,63472847843850045757980224514203009068),(634,9076811514592278274198),(638,27985190965),(650,7748142940900807074601850343243806),(651,208913987805229),(654,66527634972710),(655,1333127614860394513),(656,8120967221),(658,103374078441400680801665031),(667,8412728730129971986462),(668,131957302001836),(669,69518621680665625080029249),(670,130307430383788),(673,32040223973969267557703684),(674,1612350795918622767),(679,1876131),(680,131957436235950),(682,20669964338),(684,62129319616543),(691,131951194325124),(695,186923084324932),(701,8120885256),(703,7932964730244871258176),(704,3689691126247949647876),(713,11806929632000511320104),(714,990910679573102675),(716,66527768879149),(737,1751936540138848260),(738,186923486978116),(739,1751958533056086060),(740,14942340134597927993410),(741,1396172513494769695),(742,1823994134176776196),(745,4169256917176542199816),(746,696373),(747,14352044320389790793794),(748,66526963794007),(749,3547445),(750,227052506890262),(751,1008926177124515936),(752,981902929958592674),(753,3481873),(754,3547409),(757,3449113),(759,3514649),(760,3547417),(762,3318043),(765,18790817797),(766,3514655),(769,131956831281231),(771,25636487233),(772,207265526038605),(777,3449129),(778,3481897),(780,3547433),(781,14499618272979467206722),(782,14794766178158820032578),(783,1783483730447679532),(784,1819512527466643500),(785,1842030525603495980),(786,14942340130748496445506),(789,124809670992077),(801,9445746394417000456352),(802,8781690634858644684966),(808,3547457),(811,1013430876867518624),(812,7382507580),(815,3252551),(817,3318087),(818,3318111),(820,15385007946422381330458),(822,14610298737421724516418),(823,229254751731762),(824,231453774987314),(825,80273342496875),(826,756685010740740136),(827,1026900988382969956),(828,55531914534989),(829,11437481281888174194710),(831,227056735281246),(832,954843394345042004),(836,3514709),(838,53332488675388),(840,33854018585804027250196524),(842,864771401797632064),(843,8302030245798761267240),(846,963850593599782998),(847,1035908187637710950),(849,194069977014277),(852,794689),(853,1008886589873487968),(858,115154353777909426801123369),(859,3449189),(862,881501563282706316697627066372),(864,60480052248614),(865,3481959),(866,170428664692767),(867,1531279404817883141),(868,14647975850254233051154),(870,2271904730338006202848682145497134),(873,3579091739246523285552),(876,508963389520085030),(877,3481969),(878,8120868895),(880,227055728476210),(881,66524816048176),(882,15385039458423552778281),(884,6308945985),(887,56494340003890612084253989675800248324),(888,11363685292895314935828),(892,66524480446484),(893,1612345298226110505),(895,229255758520412),(896,66524816048159),(901,196270409703518),(911,1711543784623816749),(917,66528037625950),(920,508962289539055647),(931,1333088032240345093),(938,229254953082957),(941,66526963810396),(943,7248552030),(945,1468225711097044998),(946,8302025743298712838329),(951,9150598491986426708088),(953,13134545706772720951337),(979,1261030437128667153),(982,123709354033357),(997,127008492937429),(999,170428463538198),(1000,67),(1001,14610298741271156064322),(1002,4464575992129231691817),(1003,1612349146650951721),(1004,8302025743298779676831),(1007,66528037314601),(1009,1116972980930379896),(1015,12027628455864977121286),(1028,10940039323),(1033,8120885333),(1043,8120967199),(1045,175926223011871),(1046,1715931938080210966),(1048,25636356127),(1050,3416421),(1051,34156213174253781957345348),(1052,391859901187981365),(1053,3383639),(1054,3383607),(1055,5570371591),(1057,3416445),(1058,1121517267924459668),(1059,153940821983252),(1060,1153045214095073440),(1061,55531847532621),(1063,869296994543485073),(1064,18791194644),(1065,210014305050686),(1070,1153045214430683343),(1072,22817726549),(1073,3383679),(1076,972894631594459269),(1078,202867479453756),(1083,8121057340),(1085,9150310206077084893214),(1086,1333127614860410897),(1087,1531274456545263635),(1088,4169428084752130891798),(1089,60479649857628),(1092,3416405),(1093,3579091739247865643028),(1094,3514721),(1096,1860040527677218855),(1098,28723347516),(1099,7121289990347640266801),(1100,3449173),(1102,1860038328989302806),(1105,999917878961684615),(1106,25636356161),(1107,1914091971288031280),(1108,999917878962077875),(1110,262471398731841043765072871468),(1111,2629943),(1112,21475369008),(1113,981897982156013608),(1116,1724940787072729168),(1117,262470492037476332793191841836),(1118,1153058408905760952),(1120,218257487486980),(1121,1612350795918647337),(1123,508963389050437670),(1124,1603338098971279396),(1125,3416373),(1127,508963389520445520),(1128,3449209),(1129,1603343596529418276),(1130,1860043277530087465),(1131,3383655),(1132,12544204851622588293140),(1133,210013231210558),(1134,508967237810896944),(1135,794677),(1136,508966137695436848),(1137,25635987503),(1138,3547201),(1140,1261054627659563013),(1142,188022327394323),(1143,9445746394416597434527),(1144,25636249679),(1145,30528992813381748808515604),(1146,27985150012),(1147,53332622934076),(1149,175929444278289),(1150,62129319690281),(1151,13209264933140576059430),(1154,7248453714),(1157,712789),(1158,1531278304836354068),(1159,13134568224770857803817),(1163,508962287592579113),(1164,9150598493085333971064),(1165,23623114846),(1166,27649646686),(1171,1787965337157812228),(1172,25502122037),(1173,93699942347398218380722214),(1175,1860047126156329001),(1178,3547447),(1179,262474119257666047147430453287),(1183,186923151433810),(1184,3800484180132679155720),(1187,999917878961037335),(1188,34087410778120),(1189,2211045120615242795326873933398062),(1190,20804059167),(1192,5839167510),(1193,216195324652470280),(1196,6174548028),(1198,292766964349321224),(1199,292766964349321236),(1202,60480052568111),(1208,753729),(1209,208914793406524),(1210,6510272565),(1211,208914793406556),(1212,9076811516241478590614),(1214,8301791526421677801502),(1215,292768063861080086),(1216,20871036948),(1217,1771072099553036632072),(1218,210014305050655),(1221,170428463464479),(1222,32038969482772916761436166),(1223,5839167548),(1225,154484739457046),(1227,210014305050718),(1229,262466865186185465618499887131),(1234,508963389520183334),(1235,1612349146651205673),(1236,33551491928950896100589612),(1238,8120868924),(1239,279806489213136860639417204777),(1240,25636298783),(1242,34156213174254881670037540),(1243,1612350795918647366),(1244,1657386792527913008),(1246,6308765756),(1247,153937466695687),(1251,8120942654),(1253,1080990368634101844),(1254,1035945576267300947),(1255,9445818456959444811989),(1257,1117019159478476839),(1258,8302021240249378193558),(1261,1612349146651205670),(1262,1612345298226036774),(1263,10330555025432120459270),(1268,1441214007528095785),(1269,202317723689008),(1271,7932901679850289528979),(1272,9150454357554480742416),(1273,2271899778577775274351287710793772),(1274,53332421566486),(1277,9150553421901131186296),(1278,8120967262),(1279,53332421550142),(1281,20804255763),(1283,972895727683428447),(1284,229253879316557),(1286,1612350795918647334),(1288,1612345298024710185),(1289,49267047950581860596768774),(1291,9150589481488032718968),(1295,1585329197751640141),(1296,202317723689040),(1298,1108007568553975958),(1299,999917878961758343),(1300,8120885279),(1303,972895723387936791),(1306,210014304976975),(1310,9445818463005818880111),(1311,1031448024491663508),(1312,27649384510),(1314,25502122043),(1316,208914793332781),(1317,1031448024491663570),(1320,13023761630398553096200),(1321,1040453574210543826),(1322,4464598510126361813012),(1323,8120352788),(1324,195720251220004),(1328,25502244956),(1330,188022595969046),(1332,153937332477957),(1333,208913383825453),(1334,544994935452770340),(1335,8120336392),(1336,8121073758),(1339,1603340847884836932),(1342,25636462686),(1343,63472786966907651102848931733105393708),(1346,210030344020047),(1348,208913987674157),(1349,108312969494662),(1354,21475369019),(1356,210560839303228),(1357,51681409089596),(1362,18791702615),(1364,1603340847884836900),(1366,8121073726),(1368,1531276106215890964),(1376,169328817643540),(1377,990910679573217413),(1379,696385),(1384,12684566625),(1387,544997684231348246),(1388,15237506057473788264511),(1390,9076798003793396162710),(1391,1031443076219551892),(1393,991297),(1394,8120926261),(1398,9076770979996205965462),(1399,210014103625815),(1401,972894631594926228),(1405,8120705086),(1407,1720437186975506519),(1409,210014103592991),(1410,8120942623),(1411,14966267935),(1412,66528037625918),(1413,66528037625887),(1414,68010158000121807321170079),(1418,1108009217821393103),(1419,32039854985043497655459884),(1421,60479649857621),(1424,71939609662750368669941926),(1425,262472003526792244406432153644),(1427,28789866504),(1431,1720437186572705854),(1432,12544200348018799616005),(1433,153934379515921),(1436,1472735356159115308),(1438,125908511531156),(1441,210021687107687),(1442,210014103674967),(1443,1693489809132142724),(1445,15238406781248626540566),(1449,13577312605488510918735),(1452,27985092668),(1453,170978420686879),(1460,945817322658087977592191025183)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693848 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c41484970e95 0x235c33083ac8137 0x146429586eb0c36 0x1d02179c28d0b16) (w 0xcde013837f1616 0x20542a083430b15 0x2bec3de43758f6a 0x124424582b505e6)) (q (w 0x1d242a0834285e7 0xdd42c582f30e6e 0x26c3e88403066e 0xc0403e815705f6) (w 0x13241ed842507f2 0x1f609a847500d6 0xe44bc80ab01e9 0x11d409a807d0482))) (q (q (w 0x13d4069841880fb 0x109458a817301ea 0xd8424a84468137 0x3d417c841b1012) (w 0x52069c09b0ae2 0xcb4212841b13aa 0x16ec01a814c826b 0xd241e189cf097a)) (q (w 0x10941ed83f91586 0x12ec14d84be806b 0x1c2c46941738b7e 0x94c0af872b102e) (w 0x12ec25e82df0537 0x9ec0b980270682 0xa6a088c3010222 0x534013876505b2)))) (q (q (q (w 0x15440d981fb010a 0x8a442e865700ba 0xd40888447077e 0x4d4208804f00aa) (w 0xfe409c830101a6 0x15c42bb85831586 0x13241ed84250136 0x1f41a4806b09c2)) (q (w 0x125401c8adc806b 0xfa4055841b0032 0xe61a484250022 0xe14212835502a1) (w 0x2b0c09c406b87b6 0x109401c803500d6 0xf6c21283fb07b6 0x146449a81e8806b))) (q (q (w 0x162c14682850dee 0x23cc0b6816f0df2 0xe60608231098e 0x1f4401c81230e81) (w 0xe4091874a8073 0x16cc0f9899a8073 0x14cc21b81310266 0x1362035c2b50a6a)) (q (w 0x1f642188350496 0x2da2035c06b0cdd 0x1c5c4c0806b046e 0x100c32089350bfa) (w 0x209420d80d70712 0x14cc29a82b5098e 0x22ec245866880d7 0x15b411b818f1336))))) (q (q (q (q (w 0x14cc0358263129a 0x1f441f2807d0a6a 0xc0401c88a90712 0x12641ed80d707fa) (w 0x109422480a10bc2 0x2cf440b84c7104a 0x3c43a582b50156 0x119c00c84310836)) (q (w 0x1ae00b803508d2 0x18ec2e585110f25 0x3c43a582b500d6 0x119c00c84310836) (w 0x2502035c03508d2 0x6e43a0871900d2 0x130c169820b02be 0xc2dd82790316))) (q (q (w 0xe428882ff04ea 0x35c07883fd0602 0x10c41da849907b6 0x2cf403584250142) (w 0x119c00c841b0156 0x162a01cc03508d2 0xc04105815f09e2 0xb4c28881d480d7)) (q (w 0x1edc03ec5bb0986 0x28f2042c27f12b2 0x6040e98aad03b2 0x25c43db85bb04d6) (w 0xc5c04283510416 0xe440f8743056a 0x10c4008800b0892 0x3c44548331076a)))) (q (q (q (w 0x178424c83fd167a 0x106c0558425002e 0xd423484670032 0x84440e403987b6) (w 0xf8a042c81f101e 0x1ac37f81c103ea 0x1bb442185a104fe 0x261440a406b8b16)) (q (w 0x1bac431806b0e82 0xc0c1cc406b8b16 0x21403588171052 0x2cf41fe83010072) (w 0xcc406b80ab01e2 0x109400c84310836 0x11a4233844907b6 0x64c59c4039806a))) (q (q (w 0x1adc36d83ad02ea 0x1c0c38288d710c6 0x131c4bb89650dfa 0x67403b406b8a82) (w 0xd1c28580530062 0x1ac40b830f15be 0xf6c20188251052 0x14c0dd406b8712)) (q (w 0xc3c56f809b868e 0xfdc04d40ab87b6 0x34e21e87408137 0x14a4013c0270f79) (w 0x34c2c5828d0686 0xc040ab80ab00d6 0x14fc04283db07fa 0x159c1c2805500ba)))))) (q (q (q (q (q (w 0x2ac04d83fd0622 0x10c420d84990662 0x55c1df82290bc2 0x119c22483db084a) (w 0x17601c803508d2 0x26c1fe8311014d 0xe401a881f0ed6 0x106c02e850d0786)) (q (w 0x109419284990662 0x66c399406b87b6 0x21655682b50b16 0x34a053c2b505d5) (w 0x1f413a4085810a 0x1d2c053879280fb 0x14342888085102e 0x216035805d0a06))) (q (q (w 0x41c1b5807d04b1 0x2a2c33a82f90cee 0xd1c288831107ee 0x9e43a9407d8786) (w 0x343a780770782 0x21a41ab40a7884a 0x26e19283db0136 0x143403e8511014d)) (q (w 0x15dc192841b01ae 0xe1404d806b162a 0xe41e18499010a 0x140c21283db006a) (w 0x23942bf406b80ba 0x23bc2c585bb0dee 0x26c09b800d0ef2 0x14fc1dc805501ea)))) (q (q (q (w 0xf0c01c803500d6 0x109424c841b0a1a 0x4b201cc05d064a 0x16ec226818b129a) (w 0x24d442185a1051e 0x1a5c2c586f70dda 0xe43b7836f0a22 0x11a402e83c30a1a)) (q (w 0x109401a844908ce 0x13a42b4893e806b 0x1bb4375888911ae 0x113201cc5410b12) (w 0x15621283c30b76 0x1e0a02ec45306b5 0x62c228406b8a22 0x163427c80e90fd6))) (q (q (w 0x2443f4407d8fca 0x1fac3f687c109ee 0x1f942c686eb0212 0x1fc403e806a810b) (w 0x15ac508406b810a 0x24d446b826100fb 0x24aa042c6f70dd6 0x21204dc31b09ce)) (q (w 0x12dc42940858316 0x2ae1548140814f 0x26ba069c1490385 0x200440f872f042a) (w 0x237c40640f1904a 0xf7c1ee837681eb 0x40607481008213 0x1d2a088c0e90479))))) (q (q (q (q (w 0x218c2d5412381da 0x40c27e85e8825b 0x2572098c0c100be 0x1bc105827f01d2) (w 0x1d40398179042e 0x17c28188290f26 0x25c08d84ce80e7 0x178c4468b3300eb)) (q (w 0x192c326864f0bd6 0x133a08dc3af0426 0xebc08e811914a2 0x47c2f180968233) (w 0x46408184770bda 0x84c1d7811b02ba 0x46e09083828233 0x2fc30b80e7111a))) (q (q (w 0x57c2e981a7086a 0x84c41287e10416 0x46a073c0a10f7e 0x17ac44685fb137e) (w 0x9fc4f4864b0c9e 0x1b43f180a101ce 0x1cc08c872f00e2 0x17c41287e10f7e)) (q (w 0x1ce09885031052 0xbc10e80870139 0x1492017c145058a 0xbc105815f107e) (w 0xd1422484810e96 0xf7c1ff8077029e 0x4c4187854f0016 0x20ec01f819700e6)))) (q (q (q (w 0x26fc2f686150bce 0xebc10a80748017 0x2c2b380710e5e 0xfc4df85ed0bc6) (w 0x20943f081210706 0x2dc281882900be 0x402005c0bf0172 0x17c00586ad0be2)) (q (w 0x8dc10686228017 0x9944a9834d03c6 0x3a40c588811292 0x1d627b881e805f) (w 0x1f8407489f5005e 0x4842f3883d104a 0x2c08185f10d5a 0x2e281882900be))) (q (q (w 0x1cc005850b0005 0xc3c46f83fe8017 0xbe00588010842 0xbc2b381df00a5) (w 0x2cf426484210062 0x2e281800b1002 0xbe074818b1305 0xba029c8a70c99)) (q (w 0x1b440f872f042a 0xc4037856709ee 0x140c02f8829016e 0x2c40680351002) (w 0x1b5c14a88f4805f 0x149c0ee89b904b2 0x2bbc1f3403189be 0x218c524859d10a6))))))) (q (q (q (q (q (q (w 0x147c308860f1086 0x1cbc10a803102be 0x207c3c9819d0a82 0xe2427b850b067e) (w 0xefc224857d0af2 0xbc1898a3f15be 0x20943f08829061e 0x140c05282290856)) (q (w 0x2c40680351002 0x17c5938894805f 0xa541fc84490182 0xc3c01783ff07be) (w 0x2e005880d0856 0xe0a017c1cf00e9 0x21442fd81210172 0x20a2018c5e70d42))) (q (q (w 0x142c3c98503005e 0xad424388c680df 0x207c3a5818b00e7 0x1bc40084f701e6) (w 0x142c3c985031052 0xd54067856680ef 0x2002043c503167a 0x20a403b8087005e)) (q (w 0xbe28587930a06 0x108404381df1145 0xbc03788010992 0x1dbc194803c805f) (w 0x140c0528229068e 0xf6215800b061e 0x1f8425e814b01e1 0x992037c0350856)))) (q (q (q (w 0x1a3c49a86c300fa 0x1de23a840f0d26 0xf452583cb00de 0x3a418d881f0316) (w 0x8a4400834709ee 0x203421580a5006a 0xc3c2858793005e 0x1f600585031052)) (q (w 0x3a40c582a912fd 0x142c40f87930426 0x20a401a880109ee 0x27603e87bf0a06) (w 0x184c27b89d30341 0x1e4c10989e90c96 0x9540af817904fe 0x20a42be83f508ae))) (q (q (w 0x28603e87bf0a06 0x714369852f040d 0x117c14881f1091e 0x1f840af85d300ce) (w 0x1efc109880d104a 0x177401840b99052 0x94c11780e90316 0x203441287e10172)) (q (w 0x4840cc40319052 0x17ac44686c90572 0x257c325864f01ba 0x84c018827f13d2) (w 0x13dc285881f0f26 0x140c41488250fc2 0x1324400807d0f7e 0xfc05b809d101a))))) (q (q (q (q (w 0xd940a780cf0fc6 0x9fc26040b9861e 0x28605080b8817f 0x1e4c10980bf0061) (w 0x13dc285803f103e 0x100405a87e3016e 0x132440080a107fe 0x140c414809d061e)) (q (w 0x1efa018c07d0f7e 0x140c414807d0132 0x1d2a01fc09d101a 0x105451380d7054e) (w 0x13dc40f80f90316 0x2cf42108087065a 0x2034109803f1002 0x1efc2818829013a))) (q (q (w 0x1e4a018c03100fa 0x2bfa018c0310a16 0x73c414403f90c6 0x1e4c01e880d0a06) (w 0x1f627b881f0a16 0x62c51380730e95 0x2004210808703be 0x1e4c27b881f00fa)) (q (w 0x20a401e880d0a16 0x62c03b403d8a06 0x9d440f806f01d2 0xf2c285831b0f26) (w 0x8a4525834709ee 0xbc406842b014a 0xc401e84c91002 0x2c2818829061e)))) (q (q (q (w 0xd3c1208334805f 0xaf42ac887a8063 0x14c112403d903e 0xf43df82890426) (w 0x12f401b84df0a4e 0x424194839d0ace 0x28fc2bc83df0062 0xd401788291496)) (q (w 0x1e4c27b881f068e 0x294114842b0a16 0xc3c0058503101a 0x6340c380568063) (w 0x1afc38484ef0bb6 0xa542a088f50b42 0x1e4c01884490182 0x13dc285831b103e))) (q (q (w 0x10ac0528229068e 0x140c414830f101a 0xbc00588250fc2 0x2c46f802e8017) (w 0xc623f81aa8017 0xaa4303867b049d 0x218c37b893501d2 0x16640ac40378dd6)) (q (w 0x1e3414882010b3e 0x163437688430efe 0x163201ec2a30556 0x210c0464037806e) (w 0x1bdc32882c30dda 0x28a43c240538b1a 0xc2174057806a 0x1ccc0a383bb0892)))))) (q (q (q (q (q (w 0xf41eb405780ae 0x23ec57d83a1006e 0x19441c480030efa 0x162c37588630dee) (w 0x15c38e80350f0a 0x11942298624806f 0x1dfc3c6820100a6 0x15e1c685a0807b)) (q (w 0x2a540b0810b003d 0x17d410786510be2 0x163402986e30dee 0x2c340a3871d0542) (w 0x154c3bf878d0866 0x1e141c687010e66 0x7e001877d006a 0x20ec43185950575))) (q (q (w 0x14c37584530c4a 0xd8c185858d0402 0x1dfc3c6801f1166 0x1e141c680370d2e) (w 0xf0c001877d006a 0x7c246803c803f 0xd43c2838d0efa 0x265c3c5401f8006)) (q (w 0x21dc25d832308ea 0x218c34b85870b7e 0x1e442c5838d0dd6 0x164c0018037003e) (w 0x1bdc32880030efa 0x3a4204401f8b16 0xf636683d3006f 0x82200fc42b003d)))) (q (q (q (w 0x1df400f87870f1a 0x25643be40038006 0x1d3c17d838d0892 0x7e001879300b6) (w 0xab42d7838d1531 0x7c23a849b0e66 0xec3c3805b0efa 0x1df200fc0030f26)) (q (w 0x1e2c2a0805b0cb2 0xee001879309f6 0xc3c985b5139d 0x1df401d879103fe) (w 0xe34001879300b6 0xee001879300b6 0x1df400f81c90f09 0x1e1c001879300b6))) (q (q (w 0x1ba43be403b8076 0x1e4c01d847500b6 0xe00f87850006 0x1e0c4cb8b590e1d) (w 0xfba00fc38d0006 0x1c44468801f00b6 0x14043c9401f932e 0x7c3c888d10b1a)) (q (w 0x1e3423080568077 0xc3c182bd0efe 0x14c2318a6a80a7 0xc3c182a30556) (w 0x1c442d785ab0a96 0x1e4201dc03b0e06 0xec3be801f00fe 0x1e0c1c689ac803f))))) (q (q (q (q (w 0x13dc3c5403b8006 0x1bc407d401f803e 0x14e37b85db0192 0x1e0a037c3910925) (w 0xfb2039c00308c6 0x13bc2748569077a 0x8a421984930722 0x100c3bf897d0fb2)) (q (w 0x1bac46b86ed1112 0x154c00187830b16 0x1e1c3c681b10d32 0xd3203bc2a90e66) (w 0x172403b848b0922 0x9dc15986210c46 0x1e342a0860910a6 0x74437588630efe))) (q (q (w 0x1bb4421859d0b42 0x1fc1c640778b16 0x1cc2d080770f22 0x162c3768843003e) (w 0x117200fc4f70f16 0x1e4c039c05b0006 0x1e0c097801f803e 0xe344c740778006)) (q (w 0x1e1403b879300b6 0x7e0018783003e 0x1de00184a508da 0x1f62a08b430825) (w 0x15e387884300ad 0x1e0c40982c70f25 0x10bc3c9408d8006 0x7c224850d00fe)))) (q (q (q (w 0xe4558806e8133 0x188433282b50186 0x29c413b88890566 0x80455686ed0a62) (w 0x11243c6858d0466 0x15040018783003e 0x23427b878b0f22 0x15c303400380ee)) (q (w 0xc3c9805b0efa 0x112404c87910a82 0xe27b878b003e 0xea00fc59b07e5) (w 0xe6039879300fe 0x1e4201dc2911359 0x1cc3c98039037a 0x1e343bf80030f12))) (q (q (w 0xe64a384ee8007 0xe5a02bc1ad136d 0x218c478854b091a 0x36c07285c280b7) (w 0x1ce45c85ac80df 0x9a203bc18512fd 0xa03fc7410316 0x117c183408d8a12)) (q (w 0x144400140998e96 0x128424f85de813b 0x181c1ca86908143 0x13ec3fc40a58b5e) (w 0x14cc1c7828c816b 0xd411a8680816f 0x75c07b89408173 0xb40b48231020e)))))))) (q (q (q (q (q (q (q (w 0x8dc21f40bf8cee 0xd340228a130c46 0x59437d89dd02d6 0x140c33b8755098e) (w 0x222441a88d70ade 0x1bdc37686eb126a 0xc0417786730b1e 0x159c27c869f0316)) (q (w 0xd434082f90806 0x3762868778808b 0xbe40018567008a 0xd741cf8244808b) (w 0x39e2dd811502aa 0x6c0738275037d 0x1bdc05d857b00d2 0x10ac33b853d0b16))) (q (q (w 0x161c092854f0616 0xc17786730ace 0x1a7407482f9036a 0x6e17c856701ba) (w 0x11405dc5110acd 0x159c288801a808b 0x144c001401b808a 0x3763b9802c808b)) (q (w 0xa073c4f90acd 0x20d406e80bb8176 0x39c34f85890dda 0x19dc00d86ab0602) (w 0x3c6287856681bb 0xc0407880bf0005 0x13ec34f801b0d56 0x2fe17c80dd0ef2)))) (q (q (q (w 0x15a402482bb0455 0x243c26b81d10a66 0x20d40b487d50dca 0x1bac431883b0dda) (w 0x2b4412c40498b1e 0x1bdc2f88049154a 0x10400287e30b1e 0x56c54583010ce6)) (q (w 0x6c355867705f2 0x113c53f4049817e 0x78c299847f150a 0x1b8c43b82c30396) (w 0xa443288863111a 0x163437b86eb0dea 0x2fc33b82ef0ce6 0x1243a9801b0d56))) (q (q (w 0x13ec29d40dd85f2 0x1243a980dd0ef2 0x2fc00d86ab05f2 0x153c17c401b8176) (w 0xf0c114401b8036 0x28624d80a08093 0x190a05fc145078d 0x15344b240dd8856)) (q (w 0x2be05880ae81e3 0xb82058c51913e5 0x152406640f385e2 0x16e18e805a819b) (w 0xa07cc50f0005 0x142c00140fb8a0a 0x41e27f80028203 0xa084c2710005))))) (q (q (q (q (w 0x65c0c0400384d6 0x46653e84408217 0x159a08dc51909e5 0x17643f1411d8a06) (w 0x2ea092c6ab08be 0x1aac092811d005a 0x49628685668177 0x4be46586ed168e)) (q (w 0x1f8c2c7805314d9 0x9341458695000a 0x3240208169025e 0xbbc01087e2825f) (w 0x4bc33b85010ce6 0x14c2c840218ace 0x1f8c064816914aa 0x86010869f09f6))) (q (q (w 0x86010811d0ced 0xb3207dc56701f6 0x32402984d1003e 0x21da00fc6ed1112) (w 0x135426982330486 0x1bb40258835003e 0x7e07d86770b1a 0x1f8c2b3802101f1)) (q (w 0x4e417b4021803e 0x12e01086810036 0x14e02585210fc5 0x100414a844911e9) (w 0x1bb420f801b0272 0x1a0402986ab0b1e 0x8602587e30042 0x1f8a020c0410009)))) (q (q (q (w 0x1004224804115ca 0x802025c01b0272 0x14343f140538516 0x4e4200844900a6) (w 0x12c34a801b0ace 0x25d434e404b8856 0x12e02586ab0042 0xa2c01088390d39)) (q (w 0x10434a804b0d02 0x12c00f86808043 0x7c01087e2803f 0x8609287e2803f) (w 0x131c46a40418172 0x140c2c686770dd6 0xd1c34f831b013a 0x159c27c83c3084a))) (q (q (w 0x10402f80210036 0x8dc0f680a48037 0x2ea020c26304ce 0x8400d801f0b0e) (w 0x1a7440980208037 0x3cc35e404b8036 0xb440118a6e80a7 0x277a011c021003e)) (q (w 0x401188c903b6 0x175c302865500a6 0x7c33982ef0c4a 0x20d437b85f10096) (w 0x210c05b84c701c6 0xd2c34f805b0dda 0x6c34e858f0dd6 0x122401b40018042)))))) (q (q (q (q (q (w 0x20ec000801f87a6 0x6c34e858f0dd6 0xe4c01e40018042 0xac45a2833b0952) (w 0x145c020402388fe 0x1a7a01bc2a90c0e 0x6c34e811101ce 0x140c33b80010042)) (q (w 0x21fc2e640018ace 0x89c45d401b817a 0x8622d8483094e 0xf63f2849b0e75) (w 0xb92020c3db0255 0x86a025c2e30972 0x11942ce4053846e 0x296283880280bf))) (q (q (w 0x1b8205bc0e50ec5 0x1f646b886300fa 0x24d44218863006d 0xde37b86ed0dd6) (w 0x119422985351351 0x102c1c884088173 0xaac2a685ac8177 0x2ae0c580aa817b)) (q (w 0x1bdc49a818b11fd 0xe1a073c6eb11ae 0x26c073407b80f6 0x1bdc49a82b5010a) (w 0x5400780008137 0xa7424e800f8032 0x12fc2338048802b 0x3a00cc42b0986)))) (q (q (q (w 0x212406284c50702 0xe9c24240c5884a 0x3ce40987f481cf 0x287c073844b01b1) (w 0x3dc30081a481b3 0x1d0a037c74700de 0x7442ce40e781c2 0x4c00040f78402)) (q (w 0x181a006c017001a 0x132c05740138a36 0x2bb4264830b001e 0x2114561837d0272) (w 0x13ec1ed82e70846 0xd43f9400f8b06 0x118c3f3401788c6 0x1ca07dc45f015f))) (q (q (w 0x112400740738a82 0x17c444680d8823b 0x3ea06cc7170e2a 0x13743f440fb823a) (w 0x3ec22f880c823b 0x49624888ba81f7 0x3ea095c4630fe5 0x118c39d4017802e)) (q (w 0x16e408488bc825f 0x3c23187ae8213 0x15643f841318892 0x4be097846308e6) (w 0x16e421384bf0292 0x3ec00b8449001e 0x4cc24d812e8267 0x3ec00b8449001e))))) (q (q (q (q (w 0x143400b83710262 0x151414c400f802e 0xd42ea87f2802f 0x3415b40f581ea) (w 0x4be006884e81f7 0xbea098c00d07c1 0x340fb4133801a 0x3600680d2826b)) (q (w 0x220a069c1690209 0x1f437e410588ea 0x201405284c712ee 0x160c27d823111be) (w 0xd40f540a58852 0x3d41b880a50212 0xdc401340a5801e 0x35c51240a5814a))) (q (q (w 0x20f433f819508ea 0x4de07283208213 0x2014084862d0aa9 0x8c42c184fb006a) (w 0x203c29480d28213 0x13ec3f580c90a0e 0x1754283811c81a7 0x237c013810901a6)) (q (w 0x3e05280f5001e 0x32e40e80cb1029 0x13ec0558917101d 0x13ec28382a90196) (w 0x143400780f5014a 0x2c095400f81ea 0xdb41b38836814b 0xc7424680568197)))) (q (q (q (w 0x205c294831880af 0x29641480a501a7 0xb22065c3730195 0x12345918b170a92) (w 0x34a07ac293050a 0x28d408c41098016 0x1c1c2d0829301ea 0xfb4341868910c6)) (q (w 0x4243f980c9079a 0x3c40088250fc2 0x20a207ac829014a 0x7f2005c00b01a6) (w 0x14bc00587f30192 0x294007880101ea 0x20ec00f400b9052 0x24a400788010dfa))) (q (q (w 0x274005c00b014a 0x3a4118881f05fa 0x2c27c800f1002 0xc9c4d7881e8017) (w 0x7e41287e10636 0x214a052c88d099d 0x3262a0886315b2 0x28a069c0450015)) (q (w 0x13ec00787f909ba 0x141c271400f8016 0x13ec56085db0e12 0x6ba051c0c1052a) (w 0x8c40c58ac101d2 0x9c14a80c10146 0x9c00580d3001e 0x143d8400f86e2))))))) (q (q (q (q (q (q (w 0x2c286800e8147 0x784176889c8017 0x16aa007c47f1076 0x201a060c5470906) (w 0x1fc2069c51b168a 0x37400a40f5806a 0x8ca00ac42b0032 0x16bc46d80cd0042)) (q (w 0x1b6c37588630b5a 0x295a00cc58d0de6 0x52400a40219182 0x2e16d800a819b) (w 0x3763d780550e75 0x4261c7853314ed 0x28d208cc0790f61 0x179404b411d891a))) (q (q (w 0x1f442a08272812f 0x1f4400780228257 0x218c41d86ed1086 0x163437a888d0dd6) (w 0x3d43ff400f81d2 0x3d65ad86c48047 0x3ac47680bb0fdd 0x1f4432f892707aa)) (q (w 0xda405840bb81d2 0x3ae28180268163 0x3dc5228b170235 0x117c227859d14c2) (w 0x1f442668a850242 0x1bac43186ed1086 0x3ac2c786f5111a 0x2c2c01a88048237)))) (q (q (q (w 0x108450389968273 0x2c402873f010e 0x218c08d8139006a 0x21e075858f0dd6) (w 0x6c41328661026d 0x13ac29882490ad6 0xabc15980c709de 0x1fe40c58b090a82)) (q (w 0x1bdc49a87d10ff6 0x163c375886311ae 0x2b8c27b80eb010e 0x34c00740878202) (w 0x16343758863094a 0x3bc2548936801f 0x78419d847f01a6 0x20ec3768843094a))) (q (q (w 0x1bd444686eb10c6 0x46e297805e81a7 0x46c33683b11441 0x18c03380bb0cfa) (w 0x1f44069857b00d2 0x1bb442186f7126a 0x299408886f30db6 0x20ec075811d01d2)) (q (w 0x4042c686eb10c6 0x2c017808715c6 0x20f45a5402f8a0e 0x12cc23c80b0810f) (w 0x218c4468a85095a 0x8cc37586f503a2 0x154c266858d0402 0x92058c7d108be))))) (q (q (q (q (w 0x117c052402594c2 0x16f42c6821f0dea 0x2c00187f1094a 0x641ec805281a7) (w 0x187458b8a03155a 0x1d6c29784790b92 0x30422f823301ee 0x1fb4266806b0806)) (q (w 0x1bb442186f7126a 0x1fc42c886eb10c6 0x663e880b1005e 0x210c3e8845f0049) (w 0x64012c58d0dda 0x6428188288033 0x2c6485880080a7 0x30607e81f91325))) (q (q (w 0x1fcc24380d91061 0x150a06cc825005e 0x2cbc2e28a690242 0x218c44485eb111a) (w 0x191c324864b0c9e 0x84c15488b113fe 0x105c19e841c81d7 0x62c06080d7020a)) (q (w 0x15f427b881f0a82 0x3f601787f30aee 0x484190892f0d41 0x230400387d30cc2) (w 0x30424180db01ca 0x207c2a0818b1106 0x1164412801d09ee 0x207a003c02f0fe6)))) (q (q (q (w 0x4fc14f84f711fa 0x151c41f82f48183 0x2c6c44583630d46 0x209423a8a171236) (w 0x2b406040db88b2 0x1c12c89fb01aa 0x116406c874b01fa 0x100c01787f30186)) (q (w 0x43400040078016 0xba40a1812f0106 0x5fc12880fb13f6 0x4d40a2800702fa) (w 0x3643a584770e5e 0xbc3f980c308b2 0x9fc05440078016 0x12942de80db000e))) (q (q (w 0x116406c874b0aa6 0x209406180eb0f7e 0x1f44266802f0fe6 0x2c400c80530202) (w 0x141c00c802f0fe6 0x1b40388000800f 0x14e15f80008033 0x94a038c00b02f5)) (q (w 0x2c12b40a98016 0x2c6005826c815b 0x96a060c00b04b1 0x2c06740d58016) (w 0x34600580d0819f 0x5c206cc00b024d 0x2c11d40db8016 0xb6005802c81d7)))))) (q (q (q (q (q (w 0xeaa07ec00b0445 0x2c1aa41058016 0x1660058058821b 0xd62090c00b0349) (w 0x2c1f541278016 0x4de0058454825f 0x3209ac00b0269 0x2c001400d8016)) (q (w 0x2e005806e8007 0x32037cb070135 0x57c060400d8162 0x30646c83ec8137) (w 0x15b411b800b00a1 0x2012028c26104ce 0x22bc2e5413989ee 0x1fca09fc2a91056))) (q (q (w 0x2f40284141958e 0x186449a851b0316 0x1bb4421871f1112 0x22941ca86f70ca2) (w 0x2ab42c686eb10c6 0x146c28a40518552 0x28bc04240bd955a 0x62c43185af04ce)) (q (w 0x21637586f7126a 0xbc2818ac70fe1 0x20320a2c503004e 0x1f7c0a241478a0e) (w 0x15a406081e6829b 0xecc2758ab10722 0x2c46b85410cfe 0x2e0c58ad7129a)))) (q (q (q (w 0x186437688890272 0x163437586f7126a 0x1f9c40384030202 0x13343e88145005e) (w 0x3060038147000e 0xbc06080f30fcd 0x23440640f3800e 0x2182046c00701e6)) (q (w 0x62c2a080870d06 0x203427d880501e7 0x1fd4074808d1026 0x1c01787e70182) (w 0x534080408d828a 0x62c15a86c08183 0x30416084728273 0x40401782130156))) (q (q (w 0x23a437740c1828a 0x6242b682391412 0x206407381b904c6 0x2c1458484910fd6) (w 0xbc2668129056a 0x1bdc2f889350fa2 0x5142c786ed1112 0x251c04340e78202)) (q (w 0xf40c587d7084a 0x235c20187eb1396 0x51e01c8086807b 0x5360c5851d0015) (w 0x2ab44e385470129 0xfcc0498580812b 0x46c23e809510fe 0x53440c80c308c6))))) (q (q (q (q (w 0x1f4401784cd007a 0x24d42018553000e 0x222437b86190be2 0x1bac07386ed1086) (w 0x51404681010b1e 0x62450486ee800f 0x280c24888e90ada 0x2c14070898b129a)) (q (w 0x1a01ec889056a 0x4bc3f9400789ee 0x4bc40f40938f5e 0x2dc27740958f6e) (w 0x150446b867f010e 0x27ec19c8414816f 0x4840af801d09be 0x39e2b984cd0346))) (q (q (w 0xc242e683d107e1 0x14a0a6c06300ce 0x53409080e7003a 0x180405b860f0d06) (w 0x149c297865d0cce 0x167431186210b8e 0x100c3e884cd1492 0x62c36082b3055e)) (q (w 0xe1424d8425104a 0x4e43a584630186 0x24c0a281010a82 0xbc04680c1000e) (w 0x20b446b8038803b 0x109424d801d0dfa 0x150409c818b0e96 0x4040468007028a)))) (q (q (q (w 0x13dc04a401d8a0e 0x1c060808d003a 0x7646b8146800f 0xe6003802f00d5) (w 0xbc08c87df0201 0x23401c8813028a 0x141c3f94039800e 0x2d4400402f805e)) (q (w 0x200407480f280a7 0x40401c802f00ea 0x1e2838145000e 0xbe043860f10f9) (w 0x40a01cc87d0e5d 0x189c4c6821900ca 0x187c2e380e51182 0x4c0e382810086))) (q (q (w 0x218c45882c311c6 0x1bdc37586510be2 0xb404e40138552 0x10e00386a90f7a) (w 0x10c4068ae30f65 0x33c06880008087 0x1aa4571880c80cb 0x1ee404887b480eb)) (q (w 0x1d43df858b000e 0x27ba021c0430fa2 0x1d606c80cf021e 0x189431080f10e85) (w 0xa5c14385330f96 0x1d1423a84790906 0x1d6c10082330e82 0x1f44003845f104e))))))))) (q (q (q (q (q (q (q (w 0x1d603a8000810f 0xf6c086842100c2 0x2740694061810e 0x1860218061104e) (w 0x244043c09d1015 0x200c2c688070f92 0xb4030c00700c2 0x1f2c402408d800e)) (q (w 0xad441885cb08ea 0x218c37b89350fce 0x2bca05ac58b0dd6 0x1c9c0508069063e) (w 0x10841ed80bf144e 0x1084048880b00ea 0xf6c40387c9021a 0x1cfc00388030b16))) (q (q (w 0x23402187e7016a 0x96012806180c2 0x15ac376875502ed 0x122c248898b046e) (w 0x218c2d681ed1062 0x24d44a682b50dd6 0x187a03ac58d0dee 0xf3c05e82b30042)) (q (w 0x11c52282970d8e 0x1d5406189ad08c6 0x222440387c91006 0x1bac43186ed1086) (w 0x18401286dd0b1a 0x58c3104021800e 0x962b685cd09a2 0x186182890d02d5)))) (q (q (q (w 0x1f14048809d0ffd 0x16343fa802d0ff6 0x8600380210fee 0x1c1a046c09d1051) (w 0x4d44bb872f014a 0x154c2de809908be 0xc4068817011a 0x84406802d000e)) (q (w 0x1d7a010c0070086 0x11401040438a52 0x1c016c02d011b 0x26f4299805c8133) (w 0x37c4ac813f0d82 0x1760c582a90522 0x201440387c91006 0x2643d9802109f6))) (q (q (w 0x840028007011a 0x112409980ae8143 0x14a423a86b512ee 0x200c4028541088a) (w 0x8427d80a10132 0x1fd2010c007011a 0x860038021005a 0xd7c14b854b162d)) (q (w 0x212c22f868d062a 0x3a43e8847f13ea 0x1c22187b50f72 0x110c010402d8f6e) (w 0x2344fe87be811b 0xb204cc02108fe 0x264010808d09f6 0x9dc14b8332805b))))) (q (q (q (q (w 0x212c23d888303de 0x11fc22f89f511ee 0x3a40078825102e 0x1401080070fa2) (w 0x1ee4048400f805a 0x1f340188816805b 0x8423f8043000e 0xfc48e4031801e)) (q (w 0x1c27d847f101e 0x84018847f0086 0x19ec01b400f801e 0x3a41548607045a) (w 0x218c37b89351006 0x3c3d9858d0dd6 0x2032018c0070042 0x3c40580310a1a))) (q (q (w 0xfe232894a8063 0x2ea021c00f010d 0x13e4405408780ce 0x3c0108111100a) (w 0x14007880d0086 0x1f240de40318062 0x3c4018031100e 0x10144484043800e)) (q (w 0x32409689db10a6 0x150426388d710c6 0x10c40684fb100a 0x8400780311006) (w 0x114c276408d800e 0x25dc4b981930196 0x23437e86b30daa 0x15c40387c901e2)))) (q (q (q (w 0x20142a084c70042 0x200c021880d09f6 0x3e0038031001e 0x3a010c50d102d) (w 0x1440094031806a 0xc43f4858d0f9a 0x272009c0070fee 0x1ed402a874100de)) (q (w 0x163440a84250026 0x4e003800f0fee 0x205400984f9101d 0x1c40a8021000e) (w 0x861e580468027 0x1fa407680cd0e81 0x1ed42dd80131026 0x1c40a800f15c6))) (q (q (w 0x99c41e8a408087 0x13ec40780f90316 0x205c00380e90552 0x1c40a80130086) (w 0x4c00287b48027 0x160038043102e 0x1faa009c1091175 0xad404e84f9010a)) (q (w 0x3c212803501ba 0x10f428d80748087 0x3dc01240518fa2 0x184119887f07e6) (w 0x118c0238a4508fa 0x222437b85f10186 0x2743768843106a 0x963e8858b0086)))))) (q (q (q (q (q (w 0x943dc80550e89 0x2b8c007804300a2 0x1a42012c0050b16 0x15ac11b80e30026) (w 0x146c248848b03da 0x10f4582894d039a 0x20d437b89350fa2 0x142c586ed1086)) (q (w 0x19441d482c28027 0x1ec4154858b0dee 0x4c39e4043804a 0x10c03c85bb019a) (w 0x9a009c025001e 0x3c00980230076 0x41408580a88027 0x3c01a81408047))) (q (q (w 0x52c0628114804b 0x269c3d3853f0e5e 0x18fc32086c30bde 0x16ec06183c30b96) (w 0x1d2c07080350fe6 0x13e404a403b80aa 0x1d2c15a809d0076 0x3c01287bf00aa)) (q (w 0x14d40f68124804b 0x196454d846508a6 0xa444ac80df01ea 0x94002403b8506) (w 0xea012c50d0026 0x139201dc2b501c2 0x196454d846508a6 0x129414882a912b2)))) (q (q (q (w 0x10e3f08825001e 0x1439e803b0145 0x4c40087fb0f8a 0x129402e4047804a) (w 0x343d84051801e 0x1402380f900a2 0x200402987fb0f8a 0x36012800f0026)) (q (w 0x20843ee803b0009 0x4c414812f0f7a 0x1d2400687ff001e 0x180c0f34025801a) (w 0x196454d846508a6 0x3c25282a912b2 0x1ef441087dd0522 0x13ec3ff800f025e))) (q (q (w 0x9409480131052 0x139c127400d801a 0xd0c15480ef006e 0x3407480050b1a) (w 0x22ec58b87ce8027 0x1407680f10e8a 0x42402d80e3001a 0x20d437b8935098e)) (q (w 0x29943e886ed1086 0x142c686eb1076 0x2c0c3a24025801a 0xfc54d40378a36) (w 0xa44141895901be 0xaa43f08825001a 0x16ec066403f800a 0x146299805e808f))))) (q (q (q (q (w 0x944d884f90e85 0x162c375886301d2 0x11c3dc4025801a 0x19b4246816680ab) (w 0x18c03380bb00aa 0x3a4532857b00a2 0x210c37b8935001e 0x1bac431883b0dda)) (q (w 0x1f4400680050b16 0x204c009806b004a 0x9604e800d0806 0x14601281230019) (w 0xaa401f820500ed 0x3401280e9013a 0x1efc0238050807f 0xfe0078025007e))) (q (q (w 0x3a401f89510fe5 0x962868025001a 0x9c01280131051 0x2e432c4013804a) (w 0xa4414180df12b2 0x4c27d881d0fba 0x340748025000a 0x1601280270552)) (q (w 0x36003880f0156 0x10a009c4390009 0x205c41287d10076 0x114012cae3000e) (w 0x9c009800c804f 0x36a009c02509f6 0x12012c5c70c02 0x1ee41a94027941a)))) (q (q (q (w 0x1c00285410f6a 0x6c59880fe8077 0x118c061819104be 0x198c01887e9016e) (w 0x5d415985310c42 0x17c45848811018e 0x218c37688890dee 0x142a0858b0dd6)) (q (w 0x1f200dc0070fa2 0x57c025805904ba 0x26e4554827f0406 0x14a42638973004e) (w 0x1b6c01d80030036 0x1bcc41a884311ae 0xa7c2c586ed0dd6 0x14009800f1612))) (q (q (w 0x41c407401b8fa2 0x6e003801b004f 0x6c01dc1bd0009 0xc04020403f8fa2) (w 0x3c01f80810fda 0x20d429482330892 0x1400d858b0dda 0x14294823308c6)) (q (w 0x107c00e401b8036 0x2c0c584750fd2 0x1bac25285410cfe 0x222437b8619126a) (w 0x2044002858f0dda 0x294a005c007001e 0x1fa401e85370042 0x17c449a8425006a))))))) (q (q (q (q (q (q (w 0x163c37688890dee 0x2c407800f1022 0x2e00d87d1000e 0x163c3e880130059) (w 0x1f44048401b800a 0x7600580050b1e 0xe943a281490fb1 0x7428d8a21087a)) (q (w 0x2c4bb84490036 0x1bb437988430db6 0x2e002800f0b1e 0x1ed200dc4630125) (w 0x760038817025e 0x8600980450f7d 0x5e0c98175002d 0x6e00780310035))) (q (q (w 0x1adc36d838b002d 0x1c0c38288d710c6 0x6c4bb88cf0dfa 0x131c2a0812f104a) (w 0x140078013003a 0x5c0838094802f 0x3c009800b0042 0x11945a98b16802f)) (q (w 0x235c4bb8a890daa 0x230c35a86d90352 0x150447e818b088a 0x1efc27d80950037) (w 0x7429487d10f72 0x6a010c005001e 0xe200dc0050a52 0x2c842388183061a)))) (q (q (q (w 0x14fc24d81310fb2 0x1cc42d5874b10f6 0xcac01a8425094a 0x1c2430c82470092) (w 0x744bb86fd10c6 0xd1a016c005001e 0x35c1f88301108e 0x11d452984150796)) (q (w 0x17c444c80c3005a 0x118c4bb87090e06 0x91c19580930092 0x2540028425006a) (w 0x8409788250036 0x5c00787d1003a 0x6f2005c0130016 0x2c3fb87fb0f8a))) (q (q (w 0x112009c007000a 0x4c40080530036 0x2c3e287f70ff6 0xac012400b800e) (w 0x204409580268027 0x5e003800b000a 0x16b40018149112d 0x146c3dc803713d6)) (q (w 0x2440058005001e 0x1bac37988630db6 0x14a443b858b04fe 0x1f445718005002e) (w 0x15ec043866c802f 0x299407781890236 0x2044074811d04e6 0x210c37b89350fa2))))) (q (q (q (q (w 0x1bac431883b0dda 0x2c00280170b1e 0x67c2bd401d800e 0x1f4401d8a5913d6) (w 0x1bcc36d86ed106a 0x5c002858f003a 0x45c00240178016 0x13ec006401d8016)) (q (w 0x1140038017102e 0x360038017102e 0x1429482a90791 0x4c4da400d801a) (w 0x4e002854103ca 0x1c3c33c88ad0dfd 0xb8c14f885300e6 0xa5c43d80130406))) (q (q (w 0x129413f801d050e 0xc41287d1001e 0x2c02b85290f7e 0x1440b80f1098e) (w 0xe0038017001a 0x97446b83b70ce1 0x136c4d286fd0e06 0x131c0018973014e)) (q (w 0x205c00580050a82 0x207a001c007002e 0xe00b8003020e 0x1fcc009c3cd1209) (w 0xe02280028043 0xf14041806d013d 0x2240598018804b 0x24641df82a5047e)))) (q (q (q (w 0x2c34012806502a6 0x5c0028553078a 0x25a00cc00f0856 0x158c47086df023e) (w 0x14fc0144027800a 0x22c22483a30dfe 0xc2c48c83bf097a 0x1400b88170aa6)) (q (w 0x1c007842b161a 0x6dc29c807a8053 0x50c0898919096a 0xd1c026804f0276) (w 0x10ac2a98b0d0052 0x1cbc10a800f002a 0x240088005002e 0x9c4364009800e))) (q (q (w 0x9e00285290ac6 0x147a004c32f0011 0x24d430c81270136 0x7c22489770e12) (w 0x54c48c83bf097a 0xe94586800900ca 0x1cbc0348215004e 0xb3c16e82d50032)) (q (w 0x142a9842b002a 0x743a5800b01d2 0x1c00b8817001e 0x4dc03880008057) (w 0x19416580fb01aa 0x1cbc000c0250032 0x5c0028203042a 0x1eb200cc00f002a)))))) (q (q (q (q (w 0x4f448c862b0c8a 0x2374026804f0a7e 0xa414f83470066 0x44197800904fa) (w 0x2c340028017102e 0x26003800f0856 0x49c28f815f0159 0x25dc38489350c32)) (q (w 0xefc25e801f0892 0x2403281531232 0x1a401383a5161a 0x3a400285530e5e) (w 0x205c00e874b0016 0x1c007842b002e 0x3c00080148013 0xb5c07580228003))) (q (q (w 0x23c000822113e2 0x5401580190012 0x129400e887b0e96 0x209400d881f0f7e) (w 0x1f4440b800f0006 0x60038017001a 0x1440b85290041 0x1c00b800b0002)) (q (w 0x1ee400d87b68003 0xc00687d10f6a 0x26003800109f6 0x2c002807f101d) (w 0x6c3a1400d800e 0x334006801d0e8a 0x16e427d80030fa2 0x4600780010012)))) (q (q (w 0x15040c5802f01f9 0x3a4002880f001a 0x1cea003c0070016 0x44005801d0026) (w 0x3c2dc80070a52 0x427d80090162 0x2412006c0050006 0x52413787eb139a)) (q (w 0x100c0038529001a 0x13ec00280030016 0x400485b90162 0x11001e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h62 h63 h64 h100 h116 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2693848 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4130,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1180,(R Z2169 u122 122),Z3488⟩,⟨(R Z326 u5 5),(R u14 Z1503 14),Z2389,Z3703⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1712,(R u116 Z2684 116),Z3875⟩,⟨Z932,(R u101 Z1939 101),(R u121 Z3027 121),Z4021⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4154,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1222,(R u100 Z2251 100),Z3524⟩,⟨Z406,(R u27 Z1554 27),Z2426,Z3758⟩,⟨(R (R u14 Z692 14) u16 16),(R Z1787 u36 36),(R u101 (R u85 Z2742 85) 101),Z3905⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z2000 101),(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),Z4042⟩⟩,⟨⟨(R u1 Z90 1),Z1288,(R u101 Z2311 101),Z3578⟩,⟨(R u14 (R u12 Z471 12) 14),(R (R Z1628 u28 28) u64 64),Z2485,Z3787⟩,⟨Z774,(R u116 (R u100 Z1856 100) 116),(R u63 Z2811 63),Z3973⟩,⟨(R u85 Z1073 85),Z2051,(R (R Z3313 u126 126) u127 127),Z4081⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u62 Z2346 62),Z3644⟩,⟨(R u27 (R u12 Z518 12) 27),Z1652,Z2594,Z3833⟩,⟨Z894,(R u101 (R Z1904 u69 69) 101),(R (R Z2884 u52 52) u64 64),Z3998⟩,⟨(R u21 Z1130 21),(R u121 Z2102 121),Z3384,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4136,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1191,(R (R Z2193 u44 44) u59 59),Z3500⟩,⟨Z335,(R u14 Z1512 14),(R u63 Z2394 63),Z3713⟩,⟨(R u14 Z622 14),(R Z1735 u36 36),(R u116 Z2688 116),Z3879⟩,⟨(R u27 Z944 27),Z1958,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4026⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4162,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1228,(R u100 Z2257 100),Z3546⟩,⟨(R u1 Z421 1),(R u63 (R u27 Z1560 27) 63),(R (R Z2456 u44 44) u64 64),Z3762⟩,⟨Z724,(R u100 Z1798 100),(R u62 Z2764 62),Z3910⟩,⟨(R u116 Z1022 116),Z2020,(R u63 Z3231 63),Z4046⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1311 u28 28) u58 58),Z2329,Z3615⟩,⟨(R u12 Z475 12),Z1634,Z2511,Z3816⟩,⟨Z813,(R u37 Z1875 37),(R u63 Z2815 63),Z3977⟩,⟨(R u21 Z1079 21),Z2057,Z3321,Z4085⟩⟩,⟨⟨(R u12 Z158 12),(R (R u27 Z1367 27) u59 59),Z2366,Z3661⟩,⟨(R u27 (R u12 Z522 12) 27),Z1656,(R (R Z2615 u52 52) u59 59),Z3854⟩,⟨Z898,(R u37 Z1908 37),(R u57 Z2926 57),Z4003⟩,⟨(R u21 Z1140 21),Z2135,Z3433,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4142,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,Z2215,Z3509⟩,⟨(R Z374 u16 16),(R u62 (R u14 Z1516 14) 62),(R u63 Z2402 63),Z3722⟩,⟨(R (R Z665 u69 69) u78 78),(R u100 Z1753 100),(R u116 (R u100 Z2692 100) 116),Z3883⟩,⟨(R u27 Z956 27),(R u37 Z1969 37),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64),Z4030⟩⟩,⟨⟨(R u65 Z63 65),(R u57 (R u27 Z1239 27) 57),(R u100 Z2266 100),Z3566⟩,⟨(R u65 Z441 65),(R u63 Z1569 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3774⟩,⟨(R Z747 u16 16),Z1808,(R u62 Z2768 62),Z3962⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2033 u36 36),(R (R u63 (R Z3236 u59 59) 63) u64 64),Z4069⟩⟩,⟨⟨(R u65 Z117 65),Z1328,(R u62 Z2335 62),Z3619⟩,⟨Z505,Z1643,Z2560,Z3824⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),(R Z2854 u127 127),Z3984⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),Z3328,Z4089⟩⟩,⟨⟨(R u100 Z180 100),Z1438,(R (R Z2380 u78 78) u126 126),Z3668⟩,⟨Z551,(R u37 (R u1 Z1666 1) 37),Z2646,Z3861⟩,⟨Z904,(R u37 Z1912 37),(R u121 Z2935 121),Z4008⟩,⟨(R u21 Z1144 21),(R Z2142 u58 58),Z3439,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4148,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1205,Z2220,Z3515⟩,⟨Z389,Z1527,Z2413,Z3752⟩,⟨(R u14 Z688 14),Z1763,(R u37 (R u21 Z2710 21) 37),Z3897⟩,⟨Z990,Z1983,(R (R Z3155 u126 126) u127 127),Z4037⟩⟩,⟨⟨(R u65 Z70 65),(R u57 (R u27 Z1251 27) 57),(R Z2299 u61 61),Z3572⟩,⟨(R u14 (R u12 Z460 12) 14),Z1587,Z2480,Z3780⟩,⟨Z757,(R u116 (R u100 Z1847 100) 116),(R Z2801 u126 126),Z3968⟩,⟨(R u85 Z1064 85),Z2045,Z3309,Z4073⟩⟩,⟨⟨(R u65 Z128 65),(R Z1339 u122 122),(R u14 Z2342 14),Z3635⟩,⟨(R u12 Z513 12),Z1648,(R Z2566 u58 58),Z3828⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2869,Z3992⟩,⟨(R u85 Z1109 85),Z2086,Z3337,Z4093⟩⟩,⟨⟨(R u14 Z265 14),(R u21 Z1452 21),(R u63 Z2385 63),Z3689⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),(R u101 (R u65 Z1692 65) 101),(R u116 (R u100 Z2679 100) 116),Z3866⟩,⟨Z924,(R u101 Z1932 101),(R u121 Z2942 121),Z4012⟩,⟨(R u85 Z1157 85),(R Z2164 u122 122),Z3456,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4133,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1182,Z2170,Z3491⟩,⟨Z331,(R u62 Z1504 62),(R u63 Z2390 63),Z3707⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1729,(R u116 (R u100 Z2685 100) 116),Z3876⟩,⟨Z936,(R u101 Z1940 101),(R u121 Z3028 121),Z4023⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4155,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1223,Z2252,Z3525⟩,⟨(R u1 Z408 1),(R u63 Z1557 63),(R Z2432 u127 127),Z3759⟩,⟨(R (R u14 Z694 14) u16 16),(R Z1788 u36 36),(R u101 (R u85 Z2745 85) 101),Z3907⟩,⟨(R (R Z1013 u28 28) u52 52),Z2009,(R (R u62 (R Z3182 u61 61) 62) u64 64),Z4043⟩⟩,⟨⟨(R u1 Z91 1),Z1293,(R u101 Z2316 101),Z3579⟩,⟨(R u14 (R u12 Z472 12) 14),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2486,Z3789⟩,⟨Z775,(R u116 (R u100 Z1861 100) 116),Z2812,Z3974⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u100 Z2054 100),Z3317,Z4082⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u62 (R u14 Z2348 14) 62),Z3645⟩,⟨(R u12 Z519 12),Z1653,Z2607,Z3835⟩,⟨Z895,Z1905,(R (R Z2885 u52 52) u64 64),Z4000⟩,⟨(R u21 Z1131 21),(R u121 Z2106 121),Z3395,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4137,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1193,(R (R Z2194 u44 44) u59 59),Z3505⟩,⟨Z344,(R u62 Z1513 62),(R u63 Z2398 63),Z3716⟩,⟨(R Z644 u5 5),(R u100 Z1749 100),(R u116 (R u100 Z2689 100) 116),Z3880⟩,⟨(R u27 Z945 27),(R u37 Z1959 37),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z4027⟩⟩,⟨⟨(R u1 Z45 1),Z1230,(R u100 Z2260 100),Z3551⟩,⟨(R u65 Z434 65),(R u63 Z1562 63),(R (R Z2457 u16 16) u44 44),Z3763⟩,⟨Z740,(R u100 Z1799 100),Z2765,Z3913⟩,⟨(R u116 Z1028 116),Z2025,(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),Z4047⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1312 u28 28) u58 58),Z2330,Z3616⟩,⟨(R u14 Z476 14),Z1636,Z2537,Z3817⟩,⟨Z823,(R u37 Z1879 37),(R u63 Z2823 63),Z3978⟩,⟨(R u21 Z1080 21),Z2064,Z3322,Z4086⟩⟩,⟨⟨(R Z164 u36 36),Z1431,(R Z2376 u126 126),Z3663⟩,⟨(R u27 Z528 27),Z1657,(R (R Z2616 u52 52) u59 59),Z3858⟩,⟨Z899,(R u37 Z1909 37),(R u57 Z2927 57),Z4004⟩,⟨(R u21 Z1141 21),(R (R Z2138 u44 44) u58 58),Z3434,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4143,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1200,Z2217,Z3510⟩,⟨(R Z375 u16 16),(R u62 Z1518 62),Z2404,Z3724⟩,⟨(R (R Z669 u69 69) u78 78),Z1755,(R u116 (R u100 Z2693 100) 116),Z3884⟩,⟨Z959,(R u37 Z1970 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z4031⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1242 57),Z2276,Z3568⟩,⟨(R u65 Z443 65),(R u63 (R u27 Z1571 27) 63),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3775⟩,⟨(R Z749 u16 16),Z1811,(R u62 Z2770 62),Z3963⟩,⟨(R u85 Z1060 85),(R Z2034 u36 36),(R u63 (R (R Z3237 u59 59) u61 61) 63),Z4070⟩⟩,⟨⟨(R u65 Z118 65),(R Z1336 u122 122),(R u62 (R u14 Z2339 14) 62),Z3620⟩,⟨(R (R Z506 u76 76) u78 78),Z1644,(R (R Z2562 u52 52) u58 58),Z3825⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z2859,Z3988⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),Z3331,Z4090⟩⟩,⟨⟨(R u100 Z183 100),(R (R Z1444 u76 76) u91 91),(R (R Z2381 u78 78) u126 126),Z3670⟩,⟨Z556,(R u37 (R u1 Z1672 1) 37),(R u116 Z2674 116),Z3862⟩,⟨Z906,(R u37 Z1913 37),(R u121 Z2936 121),Z4009⟩,⟨(R u21 Z1145 21),(R (R Z2143 u44 44) u58 58),Z3445,Z4121⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4149,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1206,Z2221,Z3517⟩,⟨Z402,Z1537,Z2415,Z3753⟩,⟨(R u14 Z689 14),Z1765,(R u37 (R u21 Z2716 21) 37),Z3899⟩,⟨Z992,(R u101 Z1986 101),(R u62 Z3178 62),Z4039⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1268 121),(R u101 Z2304 101),Z3574⟩,⟨(R u12 Z462 12),(R (R Z1605 u91 91) u127 127),Z2482,Z3783⟩,⟨Z771,(R u116 (R u100 Z1850 100) 116),(R Z2803 u126 126),Z3970⟩,⟨(R u85 Z1066 85),Z2046,Z3310,Z4074⟩⟩,⟨⟨(R u65 Z129 65),(R Z1340 u122 122),(R u62 Z2343 62),Z3639⟩,⟨(R u27 (R u12 Z515 12) 27),Z1649,(R (R Z2567 u52 52) u58 58),Z3829⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1896 101),Z2875,Z3995⟩,⟨(R u85 Z1110 85),(R u121 Z2093 121),Z3339,Z4094⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R u85 Z1481 85),Z2386,Z3690⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R u101 (R u65 Z1698 65) 101),(R u116 (R u100 Z2681 100) 116),Z3868⟩,⟨Z926,(R u101 Z1933 101),(R u121 Z2943 121),Z4017⟩,⟨(R u85 Z1159 85),(R Z2166 u122 122),Z3458,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4134,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1187,Z2181,Z3495⟩,⟨Z333,(R u62 Z1507 62),Z2391,Z3708⟩,⟨(R u14 Z619 14),Z1732,(R u116 Z2686 116),Z3877⟩,⟨(R u27 Z941 27),(R u101 Z1941 101),(R u121 Z3039 121),Z4024⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4156,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1225,(R u100 Z2254 100),Z3540⟩,⟨(R u1 Z415 1),(R u27 Z1558 27),Z2435,Z3760⟩,⟨(R (R u14 Z695 14) u16 16),(R u100 Z1796 100),(R u101 (R u85 Z2746 85) 101),Z3908⟩,⟨(R (R Z1014 u28 28) u52 52),Z2011,(R u62 (R (R Z3183 u58 58) u61 61) 62),Z4044⟩⟩,⟨⟨(R u1 Z92 1),Z1305,(R u101 Z2317 101),Z3613⟩,⟨(R u12 Z473 12),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2487,Z3791⟩,⟨Z811,(R u100 Z1862 100),Z2813,Z3975⟩,⟨(R u21 Z1077 21),(R u100 Z2055 100),Z3318,Z4083⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R u27 Z1365 27) u28 28) u59 59),(R u62 (R u14 Z2349 14) 62),Z3649⟩,⟨(R u27 (R u12 Z520 12) 27),Z1654,Z2610,Z3837⟩,⟨Z896,(R u37 Z1906 37),(R u116 Z2903 116),Z4001⟩,⟨(R u21 Z1132 21),Z2117,Z3399,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4138,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1195,(R (R Z2195 u44 44) u59 59),Z3506⟩,⟨(R Z349 u69 69),(R u14 Z1514 14),(R u63 Z2399 63),Z3719⟩,⟨Z656,(R u100 Z1751 100),(R u116 (R u100 Z2690 100) 116),Z3881⟩,⟨Z946,(R u37 Z1960 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4028⟩⟩,⟨⟨Z61,Z1231,Z2261,Z3563⟩,⟨(R u65 Z437 65),(R u63 Z1563 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3764⟩,⟨Z742,(R u100 Z1800 100),Z2766,Z3914⟩,⟨(R u21 Z1045 21),Z2026,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4066⟩⟩,⟨⟨(R u65 Z115 65),(R (R Z1314 u28 28) u58 58),(R u62 Z2332 62),Z3617⟩,⟨(R u14 Z478 14),Z1637,Z2541,Z3820⟩,⟨(R (R Z824 u76 76) u78 78),(R u37 (R Z1888 u5 5) 37),(R u63 Z2824 63),Z3981⟩,⟨(R u21 Z1081 21),(R u57 Z2067 57),Z3325,Z4087⟩⟩,⟨⟨(R u100 Z174 100),Z1433,(R (R Z2378 u78 78) u126 126),Z3665⟩,⟨(R u27 Z531 27),Z1658,(R (R Z2618 u52 52) u59 59),Z3859⟩,⟨Z901,(R u37 Z1910 37),(R u57 Z2928 57),Z4005⟩,⟨(R u21 Z1142 21),(R (R Z2140 u44 44) u58 58),Z3436,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4144,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1201,Z2218,Z3512⟩,⟨(R Z377 u16 16),(R u62 (R u14 Z1519 14) 62),Z2409,Z3735⟩,⟨(R u14 Z677 14),Z1756,(R u116 Z2695 116),Z3885⟩,⟨(R Z983 u91 91),(R u37 Z1972 37),(R u116 Z3083 116),Z4035⟩⟩,⟨⟨(R u65 Z68 65),(R u57 Z1245 57),(R u37 Z2278 37),Z3569⟩,⟨Z455,(R u63 (R u27 Z1572 27) 63),Z2464,Z3776⟩,⟨Z751,Z1817,(R u62 Z2771 62),Z3964⟩,⟨(R u85 Z1061 85),(R u100 Z2042 100),Z3307,Z4071⟩⟩,⟨⟨(R u65 Z125 65),(R Z1337 u122 122),Z2340,Z3632⟩,⟨(R (R Z507 u76 76) u78 78),Z1645,(R (R Z2563 u52 52) u58 58),Z3826⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),Z2862,Z3989⟩,⟨(R u85 Z1107 85),(R u57 Z2080 57),Z3333,Z4091⟩⟩,⟨⟨(R u100 Z186 100),(R (R Z1445 u76 76) u91 91),Z2382,Z3672⟩,⟨(R (R Z559 u76 76) u91 91),(R u37 (R u1 Z1677 1) 37),(R u116 Z2675 116),Z3863⟩,⟨Z908,(R u37 Z1915 37),(R u121 Z2937 121),Z4010⟩,⟨Z1154,Z2147,Z3447,Z4124⟩⟩⟩,⟨⟨⟨⟨Z35,Z4150,Z35,Z35⟩,Z1216,Z2222,Z3519⟩,⟨Z403,(R (R Z1550 u78 78) u126 126),Z2417,Z3755⟩,⟨(R u14 Z690 14),Z1782,(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨Z995,(R u101 Z1995 101),(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z4040⟩⟩,⟨⟨Z87,(R u121 Z1271 121),(R u101 Z2307 101),Z3575⟩,⟨(R u12 Z463 12),Z1606,Z2483,Z3784⟩,⟨Z772,(R u116 (R u100 Z1852 100) 116),(R Z2804 u126 126),Z3971⟩,⟨(R u85 Z1068 85),(R u100 Z2048 100),(R (R Z3311 u126 126) u127 127),Z4075⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1352 27),(R u14 Z2344 14),Z3641⟩,⟨(R u12 Z516 12),Z1650,(R u116 Z2583 116),Z3830⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1898 101),(R (R Z2880 u52 52) u64 64),Z3996⟩,⟨(R u85 Z1111 85),(R u121 Z2096 121),Z3341,Z4095⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1487 85),Z2387,Z3691⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R u101 (R u65 Z1703 65) 101),(R u116 Z2682 116),Z3873⟩,⟨Z927,(R u101 Z1936 101),(R u121 Z2944 121),Z4019⟩,⟨(R u85 Z1169 85),(R Z2167 u122 122),Z3465,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4135,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1189,(R (R Z2191 u44 44) u59 59),Z3496⟩,⟨Z334,(R u62 (R u14 Z1510 14) 62),(R u63 Z2392 63),Z3710⟩,⟨(R u14 Z621 14),(R Z1734 u36 36),(R u116 (R u100 Z2687 100) 116),Z3878⟩,⟨Z943,Z1957,Z3052,Z4025⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4157,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1226,Z2255,Z3545⟩,⟨(R u1 Z420 1),(R u27 Z1559 27),Z2437,Z3761⟩,⟨(R (R u14 Z697 14) u16 16),(R u100 Z1797 100),Z2753,Z3909⟩,⟨(R (R Z1015 u28 28) u52 52),Z2019,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4045⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1310 u28 28) u58 58),Z2325,Z3614⟩,⟨(R u12 Z474 12),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u57 Z2490 57),Z3792⟩,⟨Z812,(R u100 Z1866 100),(R u63 Z2814 63),Z3976⟩,⟨(R u21 Z1078 21),(R u100 Z2056 100),Z3319,Z4084⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2356,Z3651⟩,⟨(R u12 Z521 12),Z1655,Z2613,Z3841⟩,⟨Z897,(R u37 Z1907 37),Z2909,Z4002⟩,⟨(R u21 Z1133 21),Z2122,Z3432,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4141,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1196,(R Z2196 u59 59),Z3508⟩,⟨Z353,(R u62 Z1515 62),(R u63 Z2401 63),Z3721⟩,⟨Z657,(R u100 Z1752 100),(R u116 Z2691 116),Z3882⟩,⟨(R u27 Z954 27),(R u37 Z1961 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z4029⟩⟩,⟨⟨(R u65 Z62 65),Z1235,(R u100 Z2263 100),Z3564⟩,⟨(R u65 Z440 65),(R u63 (R u27 Z1566 27) 63),(R (R Z2459 u16 16) u64 64),Z3773⟩,⟨(R Z745 u16 16),(R u100 Z1801 100),(R u62 Z2767 62),Z3915⟩,⟨(R u21 Z1049 21),Z2031,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z4068⟩⟩,⟨⟨(R u65 Z116 65),Z1322,(R u14 Z2333 14),Z3618⟩,⟨Z495,Z1639,Z2551,Z3823⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2829,Z3982⟩,⟨(R u21 Z1083 21),(R u57 Z2070 57),Z3327,Z4088⟩⟩,⟨⟨(R u100 Z177 100),Z1435,(R (R Z2379 u78 78) u126 126),Z3666⟩,⟨(R u27 Z532 27),Z1659,(R (R Z2619 u52 52) u59 59),Z3860⟩,⟨Z903,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4007⟩,⟨(R u21 Z1143 21),(R (R Z2141 u44 44) u58 58),Z3437,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4145,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1202,Z2219,Z3514⟩,⟨(R Z379 u16 16),(R u62 (R u14 Z1520 14) 62),Z2412,Z3737⟩,⟨(R u14 Z681 14),Z1758,Z2700,Z3886⟩,⟨Z989,(R u37 Z1974 37),(R Z3101 u122 122),Z4036⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1248 27) 57),(R u37 Z2287 37),Z3570⟩,⟨Z459,Z1582,Z2465,Z3778⟩,⟨Z755,(R u100 Z1846 100),Z2776,Z3966⟩,⟨(R u85 Z1062 85),(R u100 Z2044 100),Z3308,Z4072⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u122 122),(R u62 Z2341 62),Z3633⟩,⟨Z512,Z1647,(R (R Z2565 u52 52) u58 58),Z3827⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2863,Z3991⟩,⟨(R u85 Z1108 85),(R u57 Z2083 57),Z3334,Z4092⟩⟩,⟨⟨(R Z188 u76 76),(R u21 Z1449 21),Z2383,Z3680⟩,⟨(R u12 Z567 12),(R u37 (R u1 Z1678 1) 37),(R u116 (R u100 Z2676 100) 116),Z3864⟩,⟨Z920,Z1931,(R u121 Z2938 121),Z4011⟩,⟨(R u85 Z1156 85),Z2161,Z3452,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4151,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1217,Z2250,Z3521⟩,⟨Z404,Z1553,Z2421,Z3756⟩,⟨(R u14 Z691 14),Z1785,(R u101 (R u85 Z2736 85) 101),Z3901⟩,⟨Z1001,(R u101 Z1998 101),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),Z4041⟩⟩,⟨⟨Z88,(R u121 Z1280 121),(R u101 Z2310 101),Z3577⟩,⟨(R u14 (R u12 Z470 12) 14),Z1608,Z2484,Z3786⟩,⟨Z773,(R u116 (R u100 Z1854 100) 116),Z2806,Z3972⟩,⟨(R u85 Z1069 85),(R u100 Z2050 100),(R (R Z3312 u126 126) u127 127),Z4076⟩⟩,⟨⟨Z141,(R u27 Z1358 27),(R u62 (R u14 Z2345 14) 62),Z3642⟩,⟨(R u12 Z517 12),Z1651,(R Z2592 u122 122),Z3832⟩,⟨Z883,(R u101 Z1901 101),(R (R Z2881 u52 52) u64 64),Z3997⟩,⟨(R u85 Z1112 85),(R u121 Z2100 121),Z3351,Z4096⟩⟩,⟨⟨Z300,Z1500,(R u63 Z2388 63),Z3696⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u101 (R u65 Z1704 65) 101),(R u116 (R u100 Z2683 100) 116),Z3874⟩,⟨Z929,(R u101 Z1938 101),(R (R u121 Z2945 121) u122 122),Z4020⟩,⟨(R u85 Z1170 85),(R Z2168 u122 122),Z3467,Z4129⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
