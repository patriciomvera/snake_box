import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2751072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1925315) (lf 57349) (lf 57349)) (lf 10847144904496058220550) (lf 123709085556937) (lf 141303956185273)) (node (lf 40133852274697) (lf 3557187603) (lf 136904298930329) (lf 3260715)) (node (lf 46730922074117) (lf 42336097181701) (lf 140202699612375) (lf 109960827043856)) (node (lf 119309428007049) (lf 1794255) (lf 1925227) (lf 12214255651))) (node (node (node (lf 1089541) (lf 14227955796) (lf 1089541) (lf 1089541)) (lf 2751766537) (lf 6107619411) (lf 140754603065566)) (node (lf 92919001391241) (lf 30239992635415) (lf 53332555817045) (lf 3260741)) (node (lf 99516339658901) (lf 56630151028807) (lf 141302345474257) (lf 13087473688)) (node (lf 1286173) (lf 14832738501) (lf 131957302050988) (lf 1925283))) (node (node (node (lf 11074183301) (lf 136354475212896) (lf 11074183301) (lf 11074183301)) (lf 1342130966965354530) (lf 1761367) (lf 3227907)) (node (lf 113809185431687) (lf 136901614280873) (lf 105180088500219139439820828) (lf 3260753)) (node (lf 30238650343447) (lf 7896134315035445444742) (lf 1892455) (lf 100066027552796)) (node (lf 123156108083344) (lf 4058707078566841466894) (lf 8855513644349823500462) (lf 131952670539816))) (node (node (lf 11208351879) (lf 15906218149) (lf 136903762043093) (lf 3277079)) (node (lf 3422740499) (lf 483383) (lf 69825498701903) (lf 3244399)) (node (lf 118209782161559) (lf 128107668971721) (lf 1071984270166769830) (lf 12214255646)) (node (lf 3557072901) (lf 53331750395977) (lf 1153054011597586640) (lf 109963377180726)))) (node (node (node (node (lf 286727) (lf 116561655005256) (lf 286727) (lf 286727)) (lf 100616656707719) (lf 123709085556881) (lf 1007675)) (node (lf 79791760605864921497911300) (lf 92484965266054652776169490) (lf 9150593986187843240088) (lf 3211569)) (node (lf 46732801187861) (lf 5704884293) (lf 1144036915530088654) (lf 126453501706256)) (node (lf 7969822186296669536392) (lf 1053962173398220994) (lf 1007723) (lf 13422362659))) (node (node (node (lf 2483134469) (lf 139652204838996) (lf 2483134469) (lf 2483134469)) (lf 101716168335497) (lf 51132995624981) (lf 17114710238)) (node (lf 7379454313395251101828) (lf 101167352037526) (lf 51133398294557) (lf 3211591)) (node (lf 117110136316053) (lf 56630687948871) (lf 9445746397716005126304) (lf 123155503644696)) (node (lf 8117414157133615939732) (lf 15906480269) (lf 62129856897103) (lf 17046683683))) (node (node (node (lf 1105927) (lf 131956831289446) (lf 1105927) (lf 1105927)) (lf 1925293) (lf 47834259308566) (lf 3318163)) (node (lf 360297316978098184) (lf 1116994424628740264) (lf 123709890928845) (lf 3277139)) (node (lf 47832447000599) (lf 44535120453701) (lf 60480052543526) (lf 117658213859356)) (node (lf 417827) (lf 14966972615) (lf 7584211053) (lf 13087703092))) (node (node (lf 13356032135) (lf 16040452239) (lf 123709622509721) (lf 3178789)) (node (lf 84672462880915) (lf 1040439) (lf 52232909938719) (lf 3252619)) (node (lf 963853893275631750) (lf 8560262138234951729288) (lf 132506789404841) (lf 14362001438)) (node (lf 99517145063557) (lf 53331750395921) (lf 811091) (lf 126456051843126)))) (node (node (node (node (lf 1335429) (lf 13422649416) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 132505178546321) (lf 8188166236)) (node (lf 110511187370119) (lf 3557179412) (lf 8255152219) (lf 3227955)) (node (lf 83418980840616371454885892) (lf 112713432342661) (lf 6510329948) (lf 139647641436176)) (node (lf 50029859676187) (lf 7315529805) (lf 925805) (lf 14362001443))) (node (node (node (lf 2508919334607006007301) (lf 15772336214) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128105521160329) (lf 46734747664404) (lf 141303956250849)) (node (lf 112709673787525) (lf 12282282134) (lf 53332555767837) (lf 3162443)) (node (lf 6641530511650192507012) (lf 12027736550504854511622) (lf 7315677253) (lf 131951596797976)) (node (lf 6375596055) (lf 6376005711) (lf 13503584177088541573198) (lf 13087604776))) (node (node (node (lf 2617434119) (lf 16108052592) (lf 2617434119) (lf 2617434119)) (lf 1925307) (lf 122609976533143) (lf 3227913)) (node (lf 936836693155233932) (lf 483379) (lf 1008927827197264028) (lf 3293533)) (node (lf 47832447049751) (lf 40136872591368) (lf 131407277777095) (lf 15771861020)) (node (lf 1351717) (lf 14966972559) (lf 132507192074449) (lf 123157382692916))) (node (node (lf 22541666164743) (lf 925741) (lf 123709622493385) (lf 3211559)) (node (lf 46730922074131) (lf 8523309087) (lf 105784551419033653416149022) (lf 85771570872336)) (node (lf 1677901844) (lf 876623) (lf 136905372803273) (lf 1925150)) (node (lf 810740302977712260) (lf 62128917192721) (lf 2040021) (lf 136351656640566)))) (node (node (node (node (lf 1597575) (lf 139651399532616) (lf 1597575) (lf 1597575)) (lf 1384489) (lf 8855446076609906966672) (lf 2089087)) (node (lf 110510650499205) (lf 103916265447589) (lf 14967087323) (lf 3277119)) (node (lf 99516339626131) (lf 954873085387358340) (lf 141302345490649) (lf 10939990040)) (node (lf 120409073885339) (lf 3984911095072614285324) (lf 7584194605) (lf 15435874339))) (node (node (node (lf 13221568645) (lf 126458870415456) (lf 13221568645) (lf 13221568645)) (lf 8560118005452542083208) (lf 119311307415701) (lf 141303889133792)) (node (lf 112711552966797) (lf 101717107875993) (lf 6241820749) (lf 3293515)) (node (lf 17044108140563) (lf 118210990497927) (lf 7248560196) (lf 10469269532)) (node (lf 123705863938193) (lf 7449731143) (lf 140203907735759) (lf 123156577386536))) (node (node (node (lf 10134560903) (lf 17047576702) (lf 10134560903) (lf 10134560903)) (lf 892973) (lf 118761685827734) (lf 3277077)) (node (lf 1543675923) (lf 103916399665309) (lf 53332690034719) (lf 3318163)) (node (lf 100615582834835) (lf 128106595147973) (lf 130857454854342) (lf 286750)) (node (lf 3557105701) (lf 62127843434569) (lf 1153054011731837160) (lf 131953475846196))) (node (node (lf 22541666164741) (lf 925713) (lf 119311307448473) (lf 3326247)) (node (lf 15944596496389) (lf 1630403) (lf 140202833862875) (lf 92368640737296)) (node (lf 84122774184073) (lf 1679555) (lf 1117024664621465800) (lf 11274616867)) (node (lf 56628540153895) (lf 132505178595529) (lf 2039929) (lf 14362894422))))) (node (node (node (node (node (lf 155653) (lf 16107724912) (lf 155653) (lf 155653)) (lf 10847144912192639614982) (lf 132505178579145) (lf 1153058409375531192)) (node (lf 40134926016521) (lf 3959873587) (lf 136903761928345) (lf 3309867)) (node (lf 46732801155093) (lf 5704851525) (lf 140202699579599) (lf 116557896908816)) (node (lf 6789122479188201341064) (lf 1925327) (lf 893035) (lf 12215148598))) (node (node (node (lf 1409359877) (lf 15772319828) (lf 1409359877) (lf 1409359877)) (lf 22542538801160) (lf 5839151123) (lf 17181958382)) (node (lf 110511187435657) (lf 3691307031) (lf 6510321755) (lf 3293509)) (node (lf 117108525703317) (lf 56630687899719) (lf 9445746397716005191888) (lf 109961363914776)) (node (lf 15944663597068) (lf 15906480325) (lf 130307833036972) (lf 16107044899))) (node (node (node (lf 13221666949) (lf 139653010145376) (lf 13221666949) (lf 13221666949)) (lf 1433773) (lf 52232641372183) (lf 3252619)) (node (lf 113261375774854) (lf 136901614280857) (lf 123709890978005) (lf 3293521)) (node (lf 47830836387863) (lf 8486430125394151096454) (lf 61029808365639) (lf 13087506460)) (node (lf 1335331) (lf 14027448519) (lf 9372026984762365821102) (lf 136350717116456))) (node (node (lf 13355835527) (lf 15906218125) (lf 119311441764505) (lf 3293463)) (node (lf 5570224147) (lf 483359) (lf 53332689936415) (lf 3285391)) (node (lf 118209782145171) (lf 8560262142083443769540) (lf 130857387475110) (lf 1597470)) (node (lf 88253503491431971867082756) (lf 62127843418185) (lf 1007715) (lf 116560447045686)))) (node (node (node (node (lf 1161947396767268868) (lf 117661166649416) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 127005875314855) (lf 132505178579089) (lf 8523833435)) (node (lf 84122371432583) (lf 1482805) (lf 9150562459341049888920) (lf 3244337)) (node (lf 46732801122309) (lf 5704818693) (lf 1843297) (lf 15771762704)) (node (lf 7969822190145161576584) (lf 1679437) (lf 1941739) (lf 13423108168))) (node (node (node (lf 2483200005) (lf 123159664394326) (lf 2483200005) (lf 2483200005)) (lf 128104447402121) (lf 51132995510293) (lf 141304358969585)) (node (lf 15944059559941) (lf 12349530278) (lf 6241869853) (lf 3227975)) (node (lf 99516339626117) (lf 56630687883271) (lf 9445746397715736690848) (lf 126454038577176)) (node (lf 8117414155484147122316) (lf 8707854109071898083468) (lf 69826572574799) (lf 17046986878))) (node (node (node (lf 1543577607) (lf 136354877866086) (lf 1543577607) (lf 1543577607)) (lf 1532079) (lf 51682885550102) (lf 3326211)) (node (lf 720655664502898824) (lf 1116994424628740248) (lf 123709890928797) (lf 3342675)) (node (lf 47830836371475) (lf 40136939708425) (lf 495452590436827174) (lf 123155772080156)) (node (lf 811043) (lf 16040714439) (lf 7584194641) (lf 109963242962996))) (node (node (lf 1122313) (lf 368681) (lf 136903762043081) (lf 3227941)) (node (lf 1220629) (lf 1040415) (lf 69825364418639) (lf 3187075)) (node (lf 963870385950048390) (lf 8560262142083443769480) (lf 136904835915977) (lf 15033171998)) (node (lf 6641602578041397330052) (lf 62128917192777) (lf 811059) (lf 12214689846)))) (node (node (node (node (lf 1597573) (lf 15772221512) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 132506252353681) (lf 999532)) (node (lf 110512261111943) (lf 29140413874196) (lf 6376087635) (lf 3277107)) (node (lf 86321931657363) (lf 117111478853765) (lf 53332622934096) (lf 85772107743256)) (node (lf 10404224882845128286226) (lf 6241755205) (lf 7584194637) (lf 14362632278))) (node (node (node (lf 9463472261) (lf 131955757547606) (lf 9463472261) (lf 9463472261)) (lf 828755251310133384) (lf 50583239688212) (lf 141304291852528)) (node (lf 95118293082253) (lf 101717107974313) (lf 6510321741) (lf 3195211)) (node (lf 7822230220957885309074) (lf 118211393167559) (lf 7315677221) (lf 136349643374616)) (node (lf 423355409148067854) (lf 7449747535) (lf 13503584176538450182222) (lf 109962437656616))) (node (node (node (lf 4764917767) (lf 16643981419) (lf 4764917767) (lf 4764917767)) (lf 1053944579064430754) (lf 122060287959238) (lf 3293455)) (node (lf 936836693155233928) (lf 1007675) (lf 1826911) (lf 3342685)) (node (lf 47832446984199) (lf 43985364631560) (lf 131407277777063) (lf 131951865233436)) (node (lf 29140078370853) (lf 16040714383) (lf 141303419363537) (lf 126455917625396))) (node (node (lf 40133852209159) (lf 7583670289) (lf 136904298930389) (lf 3227943)) (node (lf 29139004465171) (lf 8523276319) (lf 105785658228184424664121374) (lf 9663922192)) (node (lf 13745371906056) (lf 876635) (lf 136905372803241) (lf 16107044894)) (node (lf 810742502000967812) (lf 101553901283135817486237712) (lf 2039989) (lf 139650191573046)))) (node (node (node (node (lf 1335443) (lf 117661971955796) (lf 1335443) (lf 1335443)) (lf 2751782949) (lf 5839167571) (lf 8523735135)) (node (lf 92919001325701) (lf 846777897163456660) (lf 14967070875) (lf 3350935)) (node (lf 117108525670547) (lf 954875284410613892) (lf 141302345490641) (lf 92369177608216)) (node (lf 102265051635858) (lf 14027432133) (lf 893005) (lf 15436374118))) (node (node (node (lf 10000375941) (lf 15033262176) (lf 10000375941) (lf 10000375941)) (lf 1044936279962468488) (lf 14564368533) (lf 3162371)) (node (lf 918828892453707908) (lf 136901614297257) (lf 51132995575837) (lf 3342667)) (node (lf 30238247673875) (lf 127007083520135) (lf 7248560164) (lf 10940022812)) (node (lf 123705863905425) (lf 5302181903) (lf 140203907735727) (lf 126455112319016))) (node (node (node (lf 11208302727) (lf 136355548954736) (lf 11208302727) (lf 11208302727)) (lf 7315234853) (lf 122060220711062) (lf 3326229)) (node (lf 1812111379) (lf 103915996946589) (lf 53332690001999) (lf 3342687)) (node (lf 118207768879251) (lf 128107132035271) (lf 130857454854310) (lf 1335326)) (node (lf 2751766533) (lf 44535523123217) (lf 1085498367919587536) (lf 136351522422836))) (node (node (lf 40133852209157) (lf 1369155862324903952) (lf 136903762026649) (lf 3162411)) (node (lf 29139004497941) (lf 1613893) (lf 123710025162959) (lf 98965710602256)) (node (lf 101715631349911) (lf 1794253) (lf 1117024664621465768) (lf 11275624488)) (node (lf 56627600613383) (lf 114912858284177) (lf 17249018073) (lf 15033983072))))) (node (node (node (node (node (lf 286725) (lf 16644595832) (lf 286725) (lf 286725)) (lf 100617059377319) (lf 114912724066449) (lf 1040507)) (node (lf 40134926082057) (lf 3691405331) (lf 9150593986187843240136) (lf 3326251)) (node (lf 29139004465157) (lf 46734143692805) (lf 1008928926708973774) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 1794243) (lf 909419) (lf 1597475))) (node (node (node (lf 2483101701) (lf 131955623329876) (lf 2483101701) (lf 2483101701)) (lf 101716168335525) (lf 12470404365078758055954) (lf 17181958366)) (node (lf 110512261177481) (lf 30239925518358) (lf 53332555816989) (lf 3342661)) (node (lf 99516071190661) (lf 47833655336967) (lf 8302034753247350751392) (lf 116558433779736)) (node (lf 121506840682645) (lf 13758931085) (lf 1957999) (lf 16107462768))) (node (node (node (lf 13221798021) (lf 15435915366) (lf 13221798021) (lf 13221798021)) (lf 1417379) (lf 51682885648454) (lf 3260675)) (node (lf 1187857) (lf 136901614182553) (lf 123709890977949) (lf 3342673)) (node (lf 30238247673863) (lf 8486466157489704943750) (lf 56631493189671) (lf 109961632350236)) (node (lf 303139) (lf 14966989007) (lf 9372022478413690945710) (lf 139649252048936))) (node (node (lf 11208417415) (lf 11745419407) (lf 123709622509769) (lf 3326231)) (node (lf 10134659219) (lf 1040443) (lf 69825498701855) (lf 3309935)) (node (lf 118209782145159) (lf 7969930299079227113608) (lf 136905372803303) (lf 13422362654)) (node (lf 99517413531813) (lf 44535388905489) (lf 1007699) (lf 117659958689846)))) (node (node (node (node (lf 1106053) (lf 123158724870216) (lf 1106053) (lf 1106053)) (lf 127004935774343) (lf 132506252353737) (lf 8523833403)) (node (lf 92918464454791) (lf 29140480991253) (lf 1794139) (lf 3326257)) (node (lf 83417800140907063963435012) (lf 11953868503918762827780) (lf 53332690051153) (lf 131951059927056)) (node (lf 7969822190145161560200) (lf 5436448837) (lf 1958123) (lf 14227767331))) (node (node (node (lf 4630683653) (lf 126458199326806) (lf 4630683653) (lf 4630683653)) (lf 101716168319113) (lf 50583239802948) (lf 141304358969569)) (node (lf 42333143965709) (lf 12349530262) (lf 53332555767885) (lf 3293511)) (node (lf 117108525670533) (lf 12027664488512367419398) (lf 9445746396616225063072) (lf 10201423896)) (node (lf 8117414157133615890572) (lf 1695823) (lf 69826438291535) (lf 98967321215016))) (node (node (node (lf 2617319431) (lf 139653412798566) (lf 2617319431) (lf 2617319431)) (lf 1925295) (lf 122610110881943) (lf 3350935)) (node (lf 7674566190327676371080) (lf 1116994424494424216) (lf 123709890863261) (lf 3178845)) (node (lf 47832446984211) (lf 44535120437257) (lf 56631426072614) (lf 126454307012636)) (node (lf 1351843) (lf 13893165199) (lf 62129789829200) (lf 116560312827956))) (node (node (lf 13745036271623) (lf 7583670313) (lf 119311441666201) (lf 3309861)) (node (lf 15944596496403) (lf 3959873567) (lf 52232641437727) (lf 3219847)) (node (lf 1253401) (lf 8560262142083443753096) (lf 136904835915945) (lf 15435874334)) (node (lf 810742502202319010) (lf 53331750363153) (lf 679987) (lf 15772074038)))) (node (node (node (node (lf 1204359) (lf 131954818023496) (lf 1204359) (lf 1204359)) (lf 8486285992611741450374) (lf 8855446076609906966728) (lf 999516)) (node (lf 84122371432581) (lf 29140413874196) (lf 8255168603) (lf 3309875)) (node (lf 99516071190675) (lf 117111747289221) (lf 6510329936) (lf 10200793112)) (node (lf 102814874558611) (lf 7315497029) (lf 7584194605) (lf 15033172003))) (node (node (node (lf 10000343173) (lf 136353804124246) (lf 10000343173) (lf 10000343173)) (lf 1044936279962468516) (lf 14832836821) (lf 141304291852512)) (node (lf 112710479126669) (lf 101717107974297) (lf 53332555702301) (lf 3244363)) (node (lf 7822230220957885309060) (lf 127007486189767) (lf 6644342821) (lf 139648178307096)) (node (lf 88521223381137) (lf 5436465167) (lf 140203907735783) (lf 116559507521576))) (node (node (node (lf 4765048839) (lf 16644923512) (lf 4765048839) (lf 4765048839)) (lf 1417261) (lf 999917878962077846) (lf 3178773)) (node (lf 936836693155217544) (lf 12685107355) (lf 53332690034775) (lf 3162463)) (node (lf 84022336846697872777953286) (lf 43985364615176) (lf 128108608413863) (lf 136349911810076)) (node (lf 3020234789) (lf 1712209) (lf 141303419347177) (lf 12080472116))) (node (node (lf 40134925950983) (lf 335889) (lf 123709622493337) (lf 3260711)) (node (lf 46731190509587) (lf 1432213954629124126) (lf 105785658223678075989245982) (lf 9663963152)) (node (lf 1677901832) (lf 1486246157188972620) (lf 132506789159081) (lf 16643981342)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 1745077) (lf 13423370312)))) (node (node (node (node (lf 1597587) (lf 123159530176596) (lf 1597587) (lf 1597587)) (lf 22542605918217) (lf 6107603027) (lf 69827176546398)) (node (lf 110511187370117) (lf 1499191) (lf 122060556427418) (lf 3178821)) (node (lf 117110136283283) (lf 1630279) (lf 123710025113761) (lf 98966247473176)) (node (lf 119859250954395) (lf 14832771277) (lf 892973) (lf 1925155))) (node (node (node (lf 11074117765) (lf 15772418144) (lf 11074117765) (lf 11074117765)) (lf 1044936279962452104) (lf 14832804037) (lf 3187075)) (node (lf 43432789811215) (lf 136901614297241) (lf 6241820701) (lf 3178833)) (node (lf 47830433718291) (lf 127008023109831) (lf 6577225764) (lf 92369446043676)) (node (lf 88521156264080) (lf 7449862223) (lf 140203773452495) (lf 11275165736))) (node (node (node (lf 13355786375) (lf 139654083887216) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 123709622509781) (lf 3211543)) (node (lf 3422724115) (lf 103916332548268) (lf 69825498701911) (lf 3162479)) (node (lf 100615582834823) (lf 119310502125705) (lf 1071984270166769830) (lf 11274616862)) (node (lf 29140078338053) (lf 62128917192783) (lf 1153054011731837136) (lf 139650057355316))) (node (node (lf 40134925950981) (lf 3691421747) (lf 136904298930377) (lf 3195179)) (node (lf 46731190542357) (lf 46734412161093) (lf 140202833862871) (lf 100065222246416)) (node (lf 101715094462601) (lf 1925325) (lf 1117020816129196200) (lf 12080021539)) (node (lf 56628540137479) (lf 132506252353743) (lf 17249018041) (lf 15436636262))))) (node (node (node (node (node (lf 155655) (lf 17047249022) (lf 155655) (lf 155655)) (lf 127005338443943) (lf 132506252353741) (lf 1007707)) (node (lf 79791760533807327459983364) (lf 3959840787) (lf 8265118743802991411352) (lf 3178801)) (node (lf 46731190509573) (lf 4899512325) (lf 1144037465621479630) (lf 123154966773776)) (node (lf 7969822190145161576596) (lf 1925339) (lf 876643) (lf 1597603))) (node (node (node (lf 4630585349) (lf 136353669906516) (lf 4630585349) (lf 4630585349)) (lf 92919941079177) (lf 1744981) (lf 140754603065566)) (node (lf 110512261243017) (lf 101717107859607) (lf 6241869909) (lf 3162439)) (node (lf 117108257235077) (lf 56629748359175) (lf 9445746397716005191840) (lf 117657945423896)) (node (lf 8117288054694580748428) (lf 14832738445) (lf 69826572574823) (lf 16644333688))) (node (node (node (lf 7231862348606289805445) (lf 15772467302) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532077) (lf 51682885648406) (lf 3293443)) (node (lf 5435957257) (lf 833265998702641304) (lf 121510733455517) (lf 3162451)) (node (lf 47830433718279) (lf 1646665) (lf 60480052543558) (lf 116558702215196)) (node (lf 319523) (lf 16040730831) (lf 1974385) (lf 100067638165556))) (node (node (lf 13355901063) (lf 16040452263) (lf 136904298930391) (lf 3277083)) (node (lf 10403111059) (lf 450591) (lf 69825364451415) (lf 3342703)) (node (lf 819738705199775878) (lf 8560226109437932765320) (lf 132506789404873) (lf 14227767326)) (node (lf 95119098552453) (lf 62128917192781) (lf 1007667) (lf 123157516910646)))) (node (node (node (node (lf 1204357) (lf 126457259802696) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 123709085524113) (lf 8255283293)) (node (lf 92919001325703) (lf 3557179428) (lf 6376104027) (lf 3162419)) (node (lf 83418980732527781374738436) (lf 117111747322053) (lf 53332622934096) (lf 136349106503696)) (node (lf 32437673631771) (lf 6241787981) (lf 1941613) (lf 14228414548))) (node (node (node (lf 4630814725) (lf 14362173526) (lf 4630814725) (lf 4630814725)) (lf 128105521160357) (lf 50583239802900) (lf 141304358904033)) (node (lf 86321394720901) (lf 101167352037526) (lf 6510321749) (lf 3342663)) (node (lf 117110136283269) (lf 12027736546106405347334) (lf 843875) (lf 15771828248)) (node (lf 2080595991) (lf 5436465223) (lf 13503521126143666995278) (lf 100066832859176))) (node (node (node (lf 4764803079) (lf 16107044971) (lf 4764803079) (lf 4764803079)) (lf 1532067) (lf 119311441649815) (lf 3178761)) (node (lf 936828446616682632) (lf 1531963) (lf 121510330736797) (lf 3244381)) (node (lf 47830836371463) (lf 43985364631620) (lf 60480052314150) (lf 10469859356)) (node (lf 1368227) (lf 16040845519) (lf 141303419363565) (lf 117659824472116))) (node (node (lf 40133315338247) (lf 368657) (lf 136903762043033) (lf 3326245)) (node (lf 29138736029715) (lf 8523309111) (lf 69825364418591) (lf 83572547584016)) (node (lf 13745439023113) (lf 745551) (lf 128108608430249) (lf 876574)) (node (lf 774711505958748292) (lf 62127843385361) (lf 67076786634802) (lf 131953610063926)))) (node (node (node (node (lf 1335431) (lf 136352864600136) (lf 1335431) (lf 1335431)) (lf 8486322024707295297670) (lf 8265082710607389065360) (lf 884828)) (node (lf 92918464454789) (lf 3557064724) (lf 4501428942933745877018) (lf 3326259)) (node (lf 117108257235091) (lf 918844288368394372) (lf 6510313552) (lf 10200834072)) (node (lf 120407060603027) (lf 7315628109) (lf 7584194637) (lf 15033720928))) (node (node (node (lf 11074084997) (lf 139652339056726) (lf 11074084997) (lf 11074084997)) (lf 1044928033423917192) (lf 14564368581) (lf 141304291786976)) (node (lf 112710479093893) (lf 136901614297269) (lf 6510321693) (lf 3260747)) (node (lf 1237015) (lf 127008023060679) (lf 7315431461) (lf 10469228572)) (node (lf 123705863938201) (lf 6375989319) (lf 132507192058063) (lf 117659019165736))) (node (node (node (lf 9597689991) (lf 17046683755) (lf 9597689991) (lf 9597689991)) (lf 368677) (lf 122060287959190) (lf 3227925)) (node (lf 1204243) (lf 12617998490) (lf 69825498701915) (lf 3211615)) (node (lf 84023517546408279781031942) (lf 114912455614661) (lf 131407143297191) (lf 139648446742556)) (node (lf 29139809902597) (lf 53331750412361) (lf 9445818464107210014928) (lf 15772057652))) (node (node (lf 40133315338245) (lf 925737) (lf 136903762026697) (lf 3309863)) (node (lf 46732801122323) (lf 1614019) (lf 123710025195735) (lf 10939924496)) (node (lf 1677885448) (lf 1695949) (lf 136904835670185) (lf 17046683678)) (node (lf 30239321546759) (lf 123709085573321) (lf 16644735156) (lf 14228676692)))) (node (node (node (node (lf 873787397950718084) (lf 126458065109076) (lf 873787397950718084) (lf 873787397950718084)) (lf 2751782921) (lf 5704933395) (lf 141304358887647)) (node (lf 110512261111941) (lf 3691405351) (lf 1810525) (lf 3195205)) (node (lf 86321931657349) (lf 47834058006599) (lf 141302345490593) (lf 100065759117336)) (node (lf 119859250946194) (lf 15906513101) (lf 132507057627309) (lf 1335403))) (node (node (node (lf 13221601413) (lf 131956428636256) (lf 13221601413) (lf 13221601413)) (lf 876603) (lf 990910679573102740) (lf 3195139)) (node (lf 1216014781417381894) (lf 101716973658265) (lf 6241755165) (lf 3211601)) (node (lf 17044108140551) (lf 127008023044231) (lf 7248314404) (lf 98966515908636)) (node (lf 123156108116112) (lf 7449731087) (lf 140203773452463) (lf 15771959336))) (node (node (node (lf 10134610055) (lf 139654620758136) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 119311441764553) (lf 3227927)) (node (lf 5570207763) (lf 103916332482716) (lf 53332690001951) (lf 3211631)) (node (lf 118207768879239) (lf 114912455598217) (lf 127558852591782) (lf 12080021534)) (node (lf 3557138469) (lf 53331750412305) (lf 1153054011731804368) (lf 13087719478))) (node (node (lf 22541666230281) (lf 3959857203) (lf 123709622395033) (lf 3244331)) (node (lf 29138736029701) (lf 5167980613) (lf 140202833862863) (lf 13087408144)) (node (lf 101715631349909) (lf 1695939) (lf 1117024664621220008) (lf 12080930868)) (node (lf 10846928731713944436742) (lf 123709085573265) (lf 16711884985) (lf 1597547))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x5c2430c3230889 0x7a414d48638206 0x106c22348658256 0x18442f2842c90cf) (w 0x1644181853e90d3 0x21b62b7836690d7 0x112a437c5f50635 0x40c148487189be)) (q (w 0x114a43ac27d10e7 0x17ac15248778a06 0x12cc28848798a9a 0x19fe33f824090f7) (w 0x21f600586410c86 0x67a43fc14902e1 0x22060d381ad05aa 0x111a441c08102e9))) (q (q (w 0x106c21748858bda 0x22263028614910f 0x222e20d81510891 0x223627d833308a9) (w 0x21c2447c0fb0521 0x1b8c33a48918286 0x224e29785468ceb 0x1f6c3e584770f99)) (q (w 0x11ec2418808912b 0x205c23c8826912f 0x11dc3924897912e 0x225e44b87330e46) (w 0x226624184811019 0x2264420847f102d 0x1c8c23e87289133 0x1f3244dc8990e66)))) (q (q (q (w 0x1aca44ec7cb08f2 0x11d43dc489f8dda 0xb0c3e148a18f6a 0x11e440e48a3857e) (w 0x11d440448a5901a 0x188a452c8a508fe 0x15dc30148a78b6a 0x1dd43b2875d1153)) (q (w 0x22b6105855e9157 0xcdc22c48af866e 0x22ce2f2861c9163 0x11fc42148b5888a) (w 0xb143ed48b79032 0x1152451c8a30f5a 0xb0445448b98672 0x22e627e88b89177))) (q (q (w 0x180a32ec65d02a9 0x4a43a348bd8ae2 0x120c3ed48bf8e7e 0xc3c21f48c18f96) (w 0x2316206852c9187 0x198a463c27d0525 0x1b6435c46498c92 0x198e12083750d06)) (q (w 0x23262c685bb04a5 0x1f2a465c209055d 0x22d2466c8170be6 0x7a1ddc3bb077e) (w 0x193434243bf8672 0xce422c46858482 0x233e2f5853c916b 0x1f3232fc6e90cbd))))) (q (q (q (q (w 0x22fe45f81210246 0x23463d682b90f8d 0x234415f82b50f5d 0xda41cd836a91a3) (w 0x1996326866491a7 0x20163d38805003d 0x235615c82c50fe1 0x235e23684831069)) (q (w 0x235c40b846f1015 0x133c08d843e91b3 0x82c2b048db861e 0xefe17c83be91bb) (w 0x8e246fc1b70ed5 0x10c2470c1cd039e 0x17b421848e38836 0x1a0e341824091cb))) (q (q (w 0x15bc473c20d0475 0x17161e585c491d3 0xe22475c20b055d 0x14b41e484990742) (w 0x65c24e48ed8a56 0x57c0ad801e832f 0x1d6c3b1801e91df 0x1da40af815b0ec7)) (q (w 0x73c157878291e3 0x5740ac801e91e7 0x202a47ac8070fe6 0xa5a47bc33d066a) (w 0x164430b48f983b2 0x23f625b861491f7 0x61247fc4cf1185 0x18ac41b49018146)))) (q (q (q (w 0x9f414749039066 0x240a483c1d9120b 0x185430b86050b22 0x242613a86f29207) (w 0x242e39a862b0e61 0xade38e82b70e3d 0xadc15e82c30f8d 0x1c9415e87e2856f)) (q (w 0x47c089801e921b 0x24461738714921f 0x632489c1d9051d 0x9d43814915823e) (w 0x24661738766922f 0xa4248dc219058d 0x1374288491d8bda 0x24861758714923f))) (q (q (w 0x1bba491c1510e29 0x1ba432040838106 0x24961ba800b0d6a 0x242a493c5e30a75) (w 0x185430b86050b22 0x24a626e84449217 0x30a495c4e50e29 0x76429e492d84ca)) (q (w 0x192e326864a925f 0xd3a326c5e90a71 0x12bc48549318606 0x24ce2f887251217) (w 0x137449ac41b0889 0x24e60ec886a926f 0x10ba49dc6050c21 0x145249ec4b10212)))))) (q (q (q (q (q (w 0x12bc444493f87d6 0x17c439287351283 0x251626985109287 0x1c942ab84af0c42) (w 0x24ce4a189330be2 0x134c4a1c4af0a21 0x25261818432928f 0x20ca4a5c5910fdd)) (q (w 0x9f4148494d8b22 0x25461f58516929f 0x23e24a9c14310c5 0x17c440d49558206) (w 0x256613e82a492af 0x188a4adc5f10ecd 0x1664309495d8aae 0x25860a1817492bf))) (q (q (w 0x184a4b1c08506a5 0x20942ec89658b1e 0xba43f1496784ee 0x259c3da820b12d3) (w 0x259e30285570aaa 0x259a4b5c13702e9 0x25742f888290be2 0x16442ec87d892cf)) (q (w 0xc0c216496d8b1e 0x18144b6861092df 0x25c607e873e92db 0x15542f9896d0fb9) (w 0x145a4b6c4af0aae 0x12bc30a497387aa 0x190c320800a92eb 0x250443a87f28c83)))) (q (q (q (w 0x1f12321c20b12da 0x40c4ae864311f2 0x259a4b6c9671266 0x25b64b6860512ea) (w 0x17642ef839f0b45 0x25de0428176873f 0x25e628884e50ebd 0x2144bdc30306a1)) (q (w 0x190c18e85f30f5a 0x25b4499895d12ce 0xcdc49b87ce8c87 0x17e42f988cd0fba) (w 0x164440a48cd863a 0x25fe03f817492fb 0x259c4b686431199 0x2141a8464392ba))) (q (q (w 0x259e18187ca919b 0x5c24b6c6850dcd 0xc0c3f04981826e 0x26161ca86109307) (w 0x94a4c3c2e90f8d 0x179c1484989840e 0x263630a81031317 0x2634499498f895e)) (q (w 0x17943084991895e 0x178c29c4993885e 0x1ad635a8374932b 0x265e16d82d904a5) (w 0x10b44ccc5e50c29 0x26764a887d89337 0x1f2c3ee899f8c56 0x12bc4c889410be6))))) (q (q (q (q (w 0x115a4c8c3370c86 0x40c14949a1826e 0x26960a088629347 0x33a4b8c10312e1) (w 0x2bc0d649a78186 0x21404086f89353 0x18f431d800a9357 0x18f604282228c77)) (q (w 0x14424d6c10302ed 0x52422449af8962 0x26ce09b844a9363 0x1d7a4dac8910ebd) (w 0x263c4da49b789be 0x1f3a4dcc5f3063a 0x17cc25789b9131a 0x26ee0a281749373))) (q (q (w 0x26464c889b91265 0x5c24dcc2eb0ed1 0x24a43bb49bd81d6 0x5240a08768937f) (w 0x270e0a187609383 0x18742d782e512d9 0x271603d817692db 0x1d824e3c1d90445)) (q (w 0x17b415249c985d6 0x1ed24e5c1490892 0x273e10589cd84ee 0xc740fa89cb0fc6) (w 0xab24e8c9331322 0x3fc0bb49d38bfa 0x112c09b89d293ab 0x2094315882909ba)))) (q (q (q (w 0xc744e587e313a2 0x2644321893303ea 0x275e04289c693a3 0x17cc3e6893303ea) (w 0x274440d83371012 0xba441449339322 0x14524edc62b13b3 0x277e31489dd89a6)) (q (w 0x20941f582e91052 0x1ed410587e313b6 0x206c19b88091266 0x26442ab864313a2) (w 0x2cc06846438be2 0x26462f386149267 0x24dc3f149d18522 0x25406649db85d2))) (q (q (w 0x278617487ee819b 0x1f924edc31d13b5 0x1dda4edc9db05d2 0x27963f989e385ce) (w 0xa424f3c41b1279 0x5444df49e98212 0x26fe20d831d0892 0x26fc41b82f30ed1)) (q (w 0x27662f889d8937f 0x25bc40c49bf937e 0x185425785e50c0a 0xcdc4ec89eb895e) (w 0x139428849bf937e 0x1d844f6c4af13b3 0x17c44df87e30fe6 0x137c22b8836937f))))))) (q (q (q (q (q (q (w 0x1ddc2fd851109a6 0x27be2f88829095e 0x4dc0b08871106d 0x27be18e877713de) (w 0x2764257844b1035 0x139418e813702c2 0x27c64f785f113a6 0x1da24f9c5910c21)) (q (w 0x1da24fac161126e 0x250c26984dd08ae 0x27bc4f8876713ea 0xc742f885fb137e) (w 0x139422549bf8c86 0x27c60a8877693df 0xc7420d84df0889 0x1b5a4fac4af1206))) (q (q (w 0x13d444fc375113e 0x33605780cc93ef 0xb72481c4af1205 0x24e43ae49f985aa) (w 0x6324fdc0d30142 0x120c16289fd814e 0x1cdc48781a893ff 0xe2431484990936)) (q (w 0x99416e80d3080a 0x73c121824b049a 0xaf410941a98146 0x120c0e789ff031a) (w 0x243c075842e921f 0xbe419a80a30352 0xa2c321855700d2 0x4dc22441a9895e)))) (q (q (q (w 0x106c49e81a8921f 0x6d449e87368353 0x6a620d86430352 0x279e0da89e70e6d) (w 0xf341e189fb0ec9 0x6a41a089e70ee6 0x27d4481806905f2 0x6a632189bf0c56)) (q (w 0x12bc28b83f10de5 0x279e13c86fc9207 0x27d40d489030ee5 0x256c0d4c9bf0c56) (w 0x27d62f284449207 0x2092481c2e71205 0x240c2f887e3139e 0x6a60d489bf0c56))) (q (q (w 0x277a481c16108ad 0x18ac412880907d6 0x277e4a28628939f 0xcdc2f889cf095e) (w 0x6a62ab89bf0352 0x12bc2f9899f0f95 0x1f742578978933f 0x1f324cfc99f0be6)) (q (w 0x17cc4cf89bf8be2 0x24d24cfc1a9066e 0x17c43e6831d136e 0x6a60d4899f0f9e) (w 0x21ae46c886b1065 0x27920d4c5f30351 0xd041e4862113b6 0x17c4301846f0906))))) (q (q (q (q (w 0xbe40e78213058a 0x190c2ab855500d2 0x7643db499f8352 0x17e449b87cf10d6) (w 0x1f12435c46f063a 0x1f7440c885d1272 0x1d9a435c48310d6 0x20a4156813713de)) (q (w 0x18842ef886b1036 0x120c1a083c90786 0x17c430185f308de 0xbe418e820b057a) (w 0x190c2ab855500d2 0x17c44b446438352 0x24de13b882490d7 0x17c43da85f1073e))) (q (q (w 0x90c12682071282 0x155c0d48643133e 0x9dc42e49398aaa 0x24e43e2839f139f) (w 0x90c12682070c46 0x15540d48643133e 0x241c3e241a98aae 0xb143ee87f3040f)) (q (w 0x180c1cfc5f3057a 0x190e31188430902 0x188249cc41b1361 0x21d4414499f89fa) (w 0x17cc3ee49db8be2 0x1fcc4fdc9db13df 0x6a4321895d0e6a 0xa5a500c5550aae)))) (q (q (q (w 0x25544144a038206 0x17cc3ee85f1140b 0x1cd4500820b0f8a 0x155c2aa864312ba) (w 0x9dc3e245578352 0x210c318864390ba 0x20a24aec5570352 0x276c3f94a018be2)) (q (w 0x11224aec95d0416 0x23bc41b89db8836 0x6340c3809b026e 0x3ac0848757036e) (w 0x82c3f9827d0522 0x17f441482770f8a 0x257439a84810be2 0x217417c831d039e))) (q (q (w 0x155c0d488430c62 0x257617d843e91df 0x20fa477c8ef13dd 0x6a431589ef84ee) (w 0x281e2ab88ef0c5a 0x2072504c1430ed5 0xb9c3b54a0b8be2 0x82c507c7e7141b)) (q (w 0x23bc3168a070f72 0x18522abc1a90aae 0x17ac29d48ef897a 0x12f44434a078526) (w 0x5a2509c1091423 0x112a50ac01b002e 0x17a42a34a1789de 0x1d0250dc4491433)))))) (q (q (q (q (q (w 0x3f45084a1d81fa 0x28862d3861c943f 0x198a511c4bd085d 0x15ea0c7c18f0322) (w 0x11941b28369081a 0x3c00681688323 0x289e2df8252944b 0x114a514c4fb08a5)) (q (w 0x58c22c4a2b89ee 0x28be0b18804945b 0x154e2ee85530bc1 0x28c6042807f0e01) (w 0x1f32519c1430ecd 0x152251ac5f110ce 0x1bb434f4a378a5e 0x1814477469f8d7e))) (q (q (w 0x19c03482ae9473 0x28f62d686629477 0x62a51fc5e90a99 0x5841564a4180b6) (w 0x29162d38a369487 0x2142523c5e30a8d 0x10c2524c8130ae2 0x292e1a3841b12ce)) (q (w 0x23ca526c3fd0a55 0x131429348f382c2 0x15c44124a4f89ee 0x27448a4a519012) (w 0x29562c8861294a7 0x295e2d2831d0ac5 0x14fa52cc5a50c41 0x15541574a5b8b22)))) (q (q (q (w 0xaba2aac16108b2 0xd40c34a5d826e 0x127c21f4a5f8316 0x18c42b2860294c3) (w 0x299609b82ac94c7 0xaaa533c31d0abd 0x28fc2244a69841e 0x29b6191844a94d7)) (q (w 0x207a537c45d08ad 0x1122538c8250b4e 0x1742af4a738646 0x29de277886694eb) (w 0xaba325c64b0015 0x5443b94a798422 0x16d410a4a7b8fde 0x29f631182ab0b76))) (q (q (w 0x188a53fc4bd0c2d 0x99c1554a818b4a 0x2a1627e84569507 0x1c32543c5a50c51) (w 0x352544c27704ea 0x14bc2a64a8b8826 0xdaa547c323151b 0x23ca548c40d0ace)) (q (w 0x42451148f3853a 0x22f623e88bc9527 0x7ba54ac33b1521 0x24b20f7c03d04be) (w 0x7340f7406180c2 0xd1617c834483df 0xd0a2e0c58d0b81 0xbe41a0434385f2))))) (q (q (q (q (w 0xc6e17b831a8683 0xc5a437c2f710dd 0xbdc18c431785ee 0x2236232888c8633) (w 0x85a109c1cf0425 0x73c10a4217839e 0x170e2c685c2842b 0x168a2d0c58b0b41)) (q (w 0x7340f545a38b16 0x7c60e681f083d7 0x7b20f9c1cd03e5 0x16342e241ed839a) (w 0x22f631888bc8b8b 0x80a0ffc1c703fd 0x71c1004203838e 0xa260e482888403))) (q (q (w 0x16c20f1c1c503c5 0x16142d945b18b0a 0x16be2c285ae8b67 0x23a245cc4651171) (w 0x1eac47a48e98126 0x3360da80cc91eb 0x23b2496c46b1169 0x13ac1dd48ed85ee)) (q (w 0x2a5e25b85108777 0x28d251ec5851479 0x191c0054a358be6 0x18fe31f800a8c8f) (w 0x902005c6450015 0x19f412046458cf6 0x90634082408cf7 0xa2233ec6910511)))) (q (q (q (w 0x1a5414446818d26 0x1a3e34782888d23 0xdd2144c6970511 0x1acc1ba46938d62) (w 0x1a5e35b83748d2b 0xdd2358c6b906e9 0x1b2421243758d76 0x1ade36584248d67)) (q (w 0x1a9a212c6c70849 0x1bac36a46a78dd6 0x1aee37586dc8d73 0x1a3a322c6eb0c89) (w 0x1bac349468f8dd6 0x109637584248d27 0x19ea31fc6ed0c7d 0x1bb434a467b8dda))) (q (q (w 0x194637486508d2b 0x19aa32bc6e90cad 0x1ba4339466b8dd2 0x1aae37486aa8ce7) (w 0x1a8233ec6e90cf9 0x1b8c36046a18dc6 0x2e371800a8d83 0x1a5a120c6e30481)) (q (w 0x1b6432946978dc6 0x1a8e36c86a28ca7 0x1b0a356c6d90d59 0x1b6436846c38db2) (w 0x191e36c86468d8f 0x19ba358c6d90d61 0x1a6c33c466f8d36 0x196e34d865a8cf3)))))))) (q (q (q (q (q (q (q (w 0xa22346c69b0d19 0x200400f42898d36 0xdfe1bf801e8d37 0x7a17bc2f7003d) (w 0x1ffc00f46c98f0a 0xbe617c801e8d97 0x7a1bcc379003d 0x1ec400f4385870a)) (q (w 0x1b563fa801e8da3 0x7a36cc7f7003d 0x200c00f46dd900e 0x1ba63fc801e8dc7) (w 0x7a375c7df003d 0x1c8400f46ed8ffa 0x1e163fd801e8e43 0x7a3d8c7c9003d))) (q (q (w 0x1d0c00f46ff8dfe 0x7600e8388803f 0xe223a1c7870711 0x641c440138026) (w 0xe263d087428033 0x1b2234dc7a10d35 0x1e7c36546c98386 0x1b463bd86d08d97)) (q (w 0x1b6236ac78b0da9 0x1eac36e46d98f1e 0x1b8e3d286e28dbb 0x1baa374c7930dd1) (w 0x1e6c37646eb8f06 0x1c8638c87208ddb 0x1ec23a1c7970f09 0x1bdc37f47858efe)))) (q (q (q (w 0x7e39d801e8def 0xa3a37fc1d9140d 0x1e860ec8787919e 0x1ec6140827f10f9) (w 0x1f2614b829103ae 0x4c00c801d1009 0x56417b47df90aa 0x56440247f582ba)) (q (w 0x13fc00c47f782ba 0x15d41b547f989f2 0xe5433147fb881a 0x14ec29e858304b2) (w 0x1f2c19187d28ffb 0x108c19286408fff 0xe62400c4470896 0x12fc17f80ad07ca))) (q (q (w 0x13a435840ad8b36 0x169c3e9439989da 0xc0c40c48038fb2 0xbac17387f2900f) (w 0x1fd417c836890ab 0x148a503c15902ba 0x1f8254cc4ff07fa 0x8ea54dc76505ce)) (q (w 0x1b4254ec20b0ad2 0x1e1254fc15d02b2 0x156a550c15d02b2 0x2a962da8aa38416) (w 0x2a9e52a85e71225 0x6b2554c69d0619 0x1842555c29b03de 0x2492556c53b0bc6))))) (q (q (q (q (w 0x2542557c41f083a 0xf9c28b4ab1895e 0x2ad647282909567 0x35255bc1fb10f9) (w 0x4ec3204ab980d6 0xf741f383749577 0x2afe0fc8a36957b 0x1882560c4d90a21)) (q (w 0x1982561c5a509a6 0x10c2562c1570016 0x12842164ac781d6 0x128426b85109593) (w 0x2b362508ac09597 0x2b3e078813902e1 0x17ba568c5010fbd 0xb9c3ba4ad38a62))) (q (q (w 0x2b5e272877495ab 0x1962559c4ad1565 0xe9405d4ad98016 0x14bc0fc854c95b7) (w 0x2b7e199887695bb 0x151a570c0ed0c8d 0xd52571c52f0b4e 0x1b72572c0850606)) (q (w 0x2b9e42c80130032 0x2ba6057809901a9 0x2bae038813f02e9 0x2bb60e281cb0a75) (w 0x2aea577c3bd0b99 0x2140ba4abb828a 0x1d1419b874c95e3 0x2bd60b286dc95e7)))) (q (q (q (w 0x145a57bc5910a71 0x16243094af9895e 0x181452a4afb8b06 0xe9401f831695fb) (w 0x2bfe2c48610874b 0x222430a860713ed 0x2c0e30486149603 0x88a517c165145d)) (q (w 0x2c16038817500a2 0xfcc583c6930d79 0x2c2e19b84529613 0xb4186864b0d49) (w 0x2c3e22f8456961b 0xa92588c5b50c41 0x5da589c175043e 0x161c29d4b15805a))) (q (q (w 0xb4433e867e962f 0x1a3634683748cfb 0x17ba57fc58315fd 0x7141114b198a5e) (w 0x167430b4b1b838e 0x166c1848868963b 0xec457f8b00963f 0x2c0456686629603)) (q (w 0x2c0c28b83b115fe 0x16d42b385da9603 0xcb42d8854b0f32 0x1e2435e86a70d76) (w 0x2c6c2c7808507e6 0x72c3d487a315da 0x2c7458081c70012 0x2c7c28b83b107aa)))))) (q (q (q (q (q (w 0x2654308454b84ea 0x1852353c59b071a 0x2bfc33186bd8c0e 0x2c0c28b86a70762) (w 0xc3434f83f29603 0x72c58d853d010a 0x2c745808005038a 0x1a7e28b86a70762)) (q (w 0x1a7a56ccad90221 0x9dc444854b04ea 0x14c2a6454b8a22 0x1e408081768d3f) (w 0x2c6e297853a9603 0x10bc2198309155d 0x2c8e1de85469643 0x1e458a4b25876e))) (q (q (w 0x1a7e028869e962b 0x177a345c6410d15 0x14bc29c4b278b6a 0xe4c1cb853e9653) (w 0x2cb617286629657 0x2cbe2c485850c39 0x14e2598c42b1619 0x2cc429e4b33872e)) (q (w 0x5c42f58285010a 0x2cac5828b1302ea 0x2cae20885da9627 0x159c598c3370ab1) (w 0x14bc34f4b358b6a 0x1904171867e966f 0x167429f4b3995d6 0x14541d9861c9677)))) (q (q (q (w 0x160c58b4b3d89c2 0x2cfe2ce8612962f 0x8fc2c3868f0bdd 0x51432a84250d26) (w 0x5dc06c8ad90222 0x51611081db02ea 0x2cf40a28b171659 0x128c25984af0516)) (q (w 0x5163028b3f096e 0x17ba347c5f50f19 0x184a5a0c60f0a66 0xfcc28a4b43932a) (w 0xb445a044f589ea 0x13d41b886451686 0x1a3c25184b3061a 0x208227ac6b9095e))) (q (q (w 0xd4c1eb86930bea 0x109435086c109ea 0x195432c813f00a6 0x5dc06c811115b2) (w 0x8840ed827502ea 0x128c259828b04ae 0x12bc25b868f028a 0x51606c8ad88223)) (q (w 0xbda212cb391589 0x17d43b344f5808a 0x1a3c21281390cb3 0x10965828b17095e) (w 0x19ec32482e302ad 0x14bc10186710cee 0x1e458a82230a7a 0x1a3c2128b170006))))) (q (q (q (q (w 0x1962212cb05095e 0xed40d94659895e 0xb8c33184e30a2a 0x1e456c80db0cb2) (w 0xa2c212817502e2 0x12dc34784a30966 0xed65828b17095e 0x2c5c32382e10d05)) (q (w 0x88a212c13b04d6 0x2c4c21280790546 0x1a3c1358b05076a 0x9dc2a58111095e) (w 0xed61f683548223 0x10962ce8927167d 0x88a2a5c0711375 0x38c21746598056))) (q (q (w 0x16d431c46a181e2 0x22c235cc6250c52 0x16d42b046c188be 0x13d60e684f48ac3) (w 0x21a2582c1d10a7d 0x16ba589c38d0722 0x14dc30b4b398dc2 0x160c2c38538968b)) (q (w 0x2d260a082a4968f 0xbe25a5c5b90c41 0x163c2f04b4d803a 0x2d462da855a969f) (w 0x9ac3414b538ace 0x4c00c86e896ab 0xbd25abc831003a 0x2b5c2884b598d32)))) (q (q (q (w 0x2d6e2da855895af 0x11625aeca2f08ad 0x2d8619c8b5f82ca 0x1f7c201830f06c9) (w 0x114c22c850100b2 0x10b25b1c33915be 0xc1c1a84b65883a 0x2da6297853c96cf)) (q (w 0x14425b5c45f1615 0x2c043204b6d8762 0x13d2575caeb159e 0x135c3584b6f8032) (w 0x10745644b7189c2 0x216400e8ae69593 0x2dce1e5862895cf 0x21621f4c3e90a2d))) (q (q (w 0x116a5bac58d0c42 0x2de609b8b77863a 0x2d325bdc33f08b1 0x1b8a5a6c3330672) (w 0x2df6428801d0032 0x14e25bfcabd0a2d 0x47417c4b81871a 0x1014188836c823b)) (q (w 0x2e1630386109707 0x2e1e469831b06d1 0x157c2ac82670425 0x26604c8b828427) (w 0x2e0e1b5803906c5 0x11525c4c31b06c5 0x18725c5c33902ca 0x16e42ef4b8d8c0a))))))) (q (q (q (q (q (q (w 0x1a36346827a971f 0x14521dac0810769 0x2e461eb834f076e 0x14e25c9c3211645) (w 0x2e5e17f8b958b36 0x2e4a5ccc3a3062d 0x2c9428a4b9b8a5e 0x2e7602a832c964b)) (q (w 0xa925b6cb6d0a2d 0x191c55d8b9f83fa 0x151a5d0c6830cfe 0x2c945d1c3b3075e) (w 0x2e9636f85b0964b 0x3425d3c2050555 0x176a5d4c0d30066 0x14525d5c5690b6a))) (q (q (w 0x14042294bad89c6 0x2ec612d81e2975f 0x2ece2da85670ab1 0x10ca552c5691549) (w 0x15225dac30b0202 0x18542f186290b4a 0x15642ab855a976f 0xf2c1a14bb98c32)) (q (w 0x11441a04bbb8aa2 0x67a5dec0670792 0x19840aa419f81ce 0xfb428a4bbf8016) (w 0x34c01980ba9783 0xfdc295403381a2 0x2f0e2d38b8c8177 0x2f161e8805f0185)))) (q (q (q (w 0x6325e3c3c90689 0x266a5e4c09d024a 0x16445a14bcb8606 0x29d602d8a74979b) (w 0x2f3e157805b0311 0x47c5e8c0950319 0x2f560b0845897a7 0x14425ebc62b0c05)) (q (w 0xfc428b4bd989be 0x2f761e4834297b7 0x151a5efc45908ae 0x219a5f0c5a90642) (w 0x1640c64be382a2 0xf541b34be5830e 0x7d451f886097cf 0xc8c53681370552))) (q (q (w 0x15640d4855a97d3 0x2fb626f851497d7 0x2fbe312844d0559 0x192a5f8c5f10f69) (w 0xdd4400813d028e 0xeec1e04bf38d6a 0xf062978af68777 0x2fd60f1866b0d69)) (q (w 0x17825fbc3030a79 0x13542884bf9881a 0x165c30b4bfb8946 0x10342954bfd8966) (w 0x123c249842e97ff 0x300630285ee8927 0x23ea48ac09b1229 0x3ec0b84c03895e))))) (q (q (q (q (w 0x301e26e89ae980b 0x302620684650a45 0x302e0968313087d 0x2202606c4130a51) (w 0x1ac1a84c0f816e 0x304e27f86269823 0x29c0c44c158b72 0x2e265c18b88982f)) (q (w 0x116260cc3ff0a55 0x21fa60dc4570792 0x2840c14c1d8206 0x308619e8876983f) (w 0x308e19b856b11a5 0x115a612c5a50a8d 0x8da613c45300ce 0x11ac22c4c2980d6))) (q (q (w 0x3ac1484c2b80ca 0x30be27e8522985b 0xdaa618c4f90939 0x30ac2af4c33814e) (w 0x30ae2b583370426 0x35261ac121030d 0x15f261bc40b016a 0xd0c2294c398432)) (q (w 0x30f6257842c9877 0x8e261fc40d06d9 0x2440c54c418416 0x2f3e0ae8bce8123) (w 0x2c42563cac7030d 0x127c2884c438c5e 0x311e053836c988b 0x141a624c05d17a9)))) (q (q (q (w 0x11b44584c4b86f6 0x313e053818a989b 0x7aa628c4691509 0x1b0c33b41eb84be) (w 0xff45c74c5387ea 0x7436c4b8f8c5e 0x315641180190026 0x315e08a81250db1)) (q (w 0x3166089811f0db1 0xa9417080d910f9 0xf2c02e834490fb 0xdd262dc36306da) (w 0x198a62ec397091e 0x7fc2a642ef85de 0x318615d88a898bf 0x318e07b810b0c95))) (q (q (w 0x1c82632c4af1335 0x1cbc0098019003a 0xfdc200801898cf 0x21440098b7c98d3) (w 0x10401a823296fb 0x1ec63d8829098d7 0x111a47ec60511f9 0x31be20d8c6d8286)) (q (w 0x60c0c380a30909 0xa040178bbe98e3 0x10ac148829704fa 0x25c0f38236977f) (w 0x584234845498e7 0xa3c12d861698eb 0x90c12582dc98ef 0xa9402a844898f3)))))) (q (q (q (q (q (w 0x7241474c7b82a6 0x29ca3bec77d038a 0x82c1554c7d8836 0x3206042896098ff) (w 0x72c0e383230a99 0x321620d868e9907 0x7240e586050bde 0x321c5ea8790990f)) (q (w 0x72c0e3854d063a 0x15546428790990f 0x7242f78c870f32 0x155615a86050396) (w 0xc0c3c8846d0f11 0x14f42fa878d0836 0x7140e485550bde 0x18f22aac6050396))) (q (q (w 0x64231ec1c5038e 0xc743ca806b05f6 0x1e642a681110446 0x1e8c2ba85670ef2) (w 0x14f418185910f12 0x17bc20d879115da 0x72c0e281c9038e 0x5944654c858c0a)) (q (w 0x1c5c642868e990f 0x4422aac5f30aaa 0x18bc3ca84890882 0x169418e83650bba) (w 0x163c2a4854d05f6 0x104457687990a7a 0x1ac3d186f50ace 0x5b4111827704ea)))) (q (q (q (w 0x109c0e581c5038e 0x16c435d864e990b 0x153413a83b9010e 0x159c3cc82230a92) (w 0x2400281c70b8e 0x161a381cb038a 0x321400282770f45 0x17cc34785550f52)) (q (w 0x1e8c2c88aec800b 0x1600287790aea 0x1e240e581c517ed 0xaba002c68f000a) (w 0x1b22004c20902ba 0x2eda043c15d02b2 0x1ea425e886709a6 0x8144cb8a770e72))) (q (q (w 0xa6c62082390f32 0x4940f4809b0f1a 0x21c3c887590bea 0x70c0e3813702c2) (w 0xab415980050f3a 0xacc15640878566 0x21c38b89810aab 0x3f434746bb81d6)) (q (w 0x70c4cb873902e2 0x1c5c3ac81430f3a 0x39c0b4468f810e 0x29de15582d70412) (w 0xa6c0f282ad04a6 0xacc3ce81c30d1e 0x2e9c04384410d76 0xacc5d3468f8566))))) (q (q (q (q (w 0x5c407e8738976f 0x7a43c6829b132e 0x4dc0b186c90bea 0x21c38b879d0386) (w 0x1e445db82b3190e 0xacc15686bb0d1e 0x18a42698446810f 0x1a3e59587888387)) (q (w 0x10442ed858f1635 0x9d42d287a30dea 0x7140e3854904ee 0x6ec06946bb8396) (w 0xad415646c98826 0x320c2d2868e8e73 0x1a3e0e581c70a92 0x18bc1ea8bed0f29))) (q (q (w 0x1e642da85d90bb6 0x1e8c37a87a90d1e 0x163c13b827505d6 0x5843ac87910a76) (w 0x140e581c50e72 0x111a347c0870ef2 0xbec29e479d9166 0x106c3c6847106da)) (q (w 0x17823c6c1cb038a 0x176c2da88b38c6a 0x88c03f86f50822 0x9dc3d181c5038e) (w 0x18f43c486bb0f32 0x21c3bc868f0e2e 0x3002595c5f3000a 0x16d43d48b2b0f1a)))) (q (q (q (w 0x1e8c3cc84110bb6 0x72c0e482770d76 0x18f43c4806b000a 0x1a3c38b807f0dea) (w 0x1de40e281c70446 0x163c57641c9810e 0x11941b641c98392 0x14f43ca82fb081e)) (q (w 0x1bd40e487910222 0x1c5c31e807f0f12 0x71c111806b0d1e 0x1de400281cb038a) (w 0x1fc0bb4005810e 0x7161738758810f 0xd3a0e3c3d50a29 0x1a5c35941c9872a))) (q (q (w 0x181426e8a208397 0x181426e861c8c7b 0x1a5e25788868d1f 0x1600281c50f01) (w 0xd020e2c3ed0a2d 0x60a359c55b0796 0x1df235dc15d011e 0x16942e64005800a)) (q (w 0x1c5e0f3823c8deb 0x2ee23acc31d121d 0x120430147798b6a 0x1e0623f88c48efb) (w 0x12123c4c47f13f9 0x12160c38183014e 0x6123c6c0eb12b9 0xf142964791814e))))))))) (q (q (q (q (q (q (q (q (w 0x1de62b287788f2b 0x22c23ccc4fd0a4d 0xae415747a382b6 0x104c29547a98416) (w 0xe9421f48c58376 0x2ba2487c1ad074b 0x315a4aec1b9081e 0x11b43d149fd8252)) (q (w 0x2a663178a988f47 0x3172574c46b1845 0xae435d4aed8b06 0x2c7e25c8b1e8d77) (w 0x2d8a595c01517bd 0x95c2124b6388be 0x4cc0078134884b 0x4d61c78b128267))) (q (q (w 0x231a353c38f0d4d 0x12b41ba4b1383b2 0x14bc4974bb78942 0x1407c8ae0925f) (w 0x2dbe00e8b6e95c3 0x20e51880830e45 0x16c22dec5bd1825 0x1b842c2867f0b2a)) (q (w 0x7841494a31800a 0x304e20d896e9803 0x1122606c62f1819 0xc8c611c423027a) (w 0x14a4206848a9883 0x1a2c13d4c578a4e 0xc8c2a3468b800a 0x5240b94c5d8a5e)))) (q (q (q (w 0x103423885229907 0x321e02681fe990b 0x5dc0ba80d91619 0x4f42234c89800a) (w 0x23c10482389917 0x57c0ad86dc991b 0x4f41948924991f 0x24960028867088a)) (q (w 0x1b5e34a86d709e5 0x164c29c4c9190ae 0x472649c5e905fe 0xa14152411d825e) (w 0x26142164285829a 0x195408649858972 0x121264ac0050c76 0xec41a94485857e))) (q (q (w 0x2f4264bc31f126a 0x4540c34c99824a 0x137c41b4c9b82b6 0x13743bb4c9d89ca) (w 0x295264ecc9d0ed2 0x16345134927924e 0xfb440a4a278ac6 0x1e542934c9f87e2)) (q (w 0x328627e845a8f2b 0x328e20384cd0a51 0x329602c805d08a9 0x28aa653c4fb08ad) (w 0x13a42234ca9866e 0x1abc1974cab8286 0x13c080864b195b 0x14567817502e2))))) (q (q (q (q (w 0x32be0a1841b1362 0x32c6292849f085d 0x1427384eb0cc5 0x32d613f88729967) (w 0x63a4b6c00512d9 0x1451e418f800a 0x1f2600287c8947b 0x1ff255bc005156d)) (q (w 0x1431d47fd800a 0x2e002800a8c77 0x2aba31fc0050c7d 0x143254aaf800a) (w 0x190600286408c97 0x1a0a323c0050c8d 0x143424683800a 0x19fe002867e8d0b))) (q (q (w 0x19ea322c0050c89 0x14120467b800a 0x200600288008483 0x2b12590c0051641) (w 0x145964ac5800a 0x198e0028662965b 0x2d5233ec0050cf9 0x145754b55800a)) (q (w 0x2b660028ad895d7 0x2c320a2c0050289 0x1455d4b0d800a 0x2e860028ba09577) (w 0x21f25f9c00517e5 0x14177487d800a 0x2efe0028bbe85df 0x318a3d8c0050f61)))) (q (q (q (w 0xf5c3314005800a 0x1ccc231883498c7 0x118423d8726996f 0x28437e4cb7996e) (w 0x206c23787249973 0x44c08f88049977 0x191c33b8200997b 0x330624c8506997f)) (q (w 0x191c3414cc38792 0x191c33b81fe998b 0x198a663c0d90d3e 0x332e5848cc984de) (w 0x32ea666c14f088d 0x8ca65dc5f9196e 0x18ec3274ccf8142 0x2840c54cd18112))) (q (q (w 0x19cc0ff4cd3836a 0x643a14cd58cfe 0x335e41e801d0026 0x2d5266cc64b06e9) (w 0x58c22b4cdb85c2 0x181c2cd866299bb 0x337e30a86170c12 0x40c670c0fb0e8d)) (q (w 0x26260e7898899c7 0x32960af8ca50309 0x1b3634986cd0981 0x16ac30e83b10b99) (w 0x13ac18f844499cb 0x197631f865c99cf 0xbd2674c14302e1 0x9043208699027e)))))) (q (q (q (q (q (w 0x77c14742f58cfe 0x83419f855e8d33 0x33ae2368900841b 0x1ad2676c0d91929) (w 0x2742677c4db09aa 0x33ce25e8cf18212 0x10fa67ac2fd19b1 0x33de189812708f2)) (q (w 0xc4c21f803506c9 0x33ee0fa856299f3 0xcba67ec1f50ab5 0x1d4267fc6b50d56) (w 0x340607581211422 0x632681c161055d 0x1a6a682c18b01ca 0x198a683c15902ba))) (q (q (w 0xc745f345998b32 0x3426093818c97cf 0x32b2685c1f50555 0xc744d94cad8c96) (w 0x17b44d84d0d8562 0x272c3f64d0f854a 0x15640fa820b063a 0x163459888310ab6)) (q (w 0x344631488589397 0x2902689c14d088d 0x45c0c44a4180ca 0xbac3b84d1582b6) (w 0x34662fa88229a2f 0x5840c54d1b8836 0x347e26f87709a3b 0x61408f811305f1)))) (q (q (q (w 0x25843b84d21836a 0x349626585289a47 0xd02551c58d1545 0x1dc2693c46708fa) (w 0x34ae3f68d2985ce 0x34b62c684fd0c51 0x34b4697cd1710b1 0x141628286289a63)) (q (w 0x78a699c2b30555 0x16344cf4d358056 0x9fc1408ab6933f 0x34e66138c3a9a6f) (w 0xac269dc303125d 0x54c5354d3d826e 0x17d43eb4a6b8656 0x78c335867e9a7f))) (q (q (w 0x181c25386109a83 0x35162c686229a87 0x1b9a49ac3231269 0x1a41a14d478d0a) (w 0x352e4c082ac9a93 0x21426a6c1031569 0x162c2c685d904ee 0x2c6a6a7c2bb0f7e)) (q (w 0x184a6a8c59103b2 0x21d43974d538c0a 0x208c55387bf058a 0x1fb42f985f10fae) (w 0x16342ec88511a9e 0xc0c47147ed8b16 0x20c46aac1031a9f 0x11f4233872f1026))))) (q (q (q (q (w 0x180c601883d0902 0x17c441185f30fae 0x162c2c685d910a2 0x164458d47ed8fda) (w 0x356626e893e9aaf 0x12bc31588fb10a1 0x34bc2f888230fda 0x18b457e88589ab7)) (q (w 0x356c41e863110a2 0x191c33b47ed8fda 0x24bc3df4d5b98be 0x214452485730606) (w 0x10b2524c8470fda 0xc0c29c4d5d8836 0x15dc40985f11046 0x16442b688470a5e))) (q (q (w 0x1efc3f6857310a2 0x358627287709abf 0x15942f98a490fad 0x1fb442885f11046) (w 0x1fb413b8d5e8fdb 0x292617d8a608fdb 0x20c2530c3030861 0x2044cf83530646)) (q (w 0xe0c1be870b082e 0x2e821bec81307aa 0x1154418441781de 0x145409b84d309ba) (w 0x1efc385807f02ea 0x15d41ad83610822 0x16342ee83d50bb2 0x2aec33f435b8b16)))) (q (q (q (w 0x11562578bca86c3 0x17ba4cfc4dd17d1 0x3bc140817301c6 0x38e1aa83070c82) (w 0x14e235bc64b0d6d 0xa3a6afc53d1762 0x16b430e4d6384fe 0x359e2c686289acb)) (q (w 0x18d46b4c51509a6 0x51601681449ad7 0x134c3448bc104f5 0x337c2518d670d2a) (w 0x14bc2128b97164a 0x1dc266fc5810432 0x160469482f505c6 0x5d40bb80d90c32))) (q (q (w 0x1efc042826b13aa 0x346266fc72f19be 0x16344ef87d7095e 0x1fb4285863519be) (w 0x15a45518d2a93bf 0x9ac13f82f49547 0x271c0ec82a3051e 0x5d406c858113aa)) (q (w 0x44217ac08502ee 0xbd44e3c7d71a46 0x211c55187bf010a 0x142c31a861913be) (w 0xbd639787ed10a2 0x2040ba8b3701c5 0x19fc33d868904f6 0x1674297858105ca))))))) (q (q (q (q (q (q (w 0x2ad2071c6050c26 0x191a4efc1030606 0xc0c68c4aa3966e 0x10946624cdf86aa) (w 0xc842ce8bf49a33 0x129c1a785390a7a 0x17d441183031336 0x8642c08cdf00f6)) (q (w 0x2fd63eb852f172e 0x2d9266fc66d03c5 0x348e1818b65894e 0xc8c21084e70889) (w 0x20f43178d2e9a53 0x1c2a6b6c8511acf 0x2b126b7c41304ea 0x191c5aa4d718502))) (q (q (w 0x35d63568b549ae7 0x35b2583cb0707e9 0x35ac41e42f585ea 0x15d42ed83d5081a) (w 0x204c3f6858b0b1a 0x263c644892e9ad7 0x271e4e38175166e 0x35b630384a30c29)) (q (w 0x2c944e3807f1612 0x16046b4852f0d4e 0xf5468f8514938f 0x159c59a85db1062) (w 0x142c31a89c7108e 0x204c3f6858b0b1a 0x18d64288d6b0f7e 0x271e09e80f102e5)))) (q (q (q (w 0x347e0ed830b0a79 0x7ee0fd832b1519 0x214417a86351acd 0xd6c42c42f58e5e) (w 0x204c206883d1ad2 0x162c2c685dd07aa 0x16346b785dc86b7 0xedc35a46358b16)) (q (w 0x145c28a84a30966 0xb43208635107a 0x5d40bb805301b2 0xd6c4b1808506aa) (w 0x16342ee83d50b02 0x38c5fa435b8b16 0xf54209837d10b2 0x15a442385751026))) (q (q (w 0x17642ee835b0f7e 0xdf6428858b0b1a 0x12bc41180e31a7d 0x14542698b750a2e) (w 0x204c423837d107a 0xd6c3df85750ad2 0xbd42ec85dd07aa 0x1cbc428858b0b1a)) (q (w 0xd541c9851681c7 0x18fc34442f587c2 0xd6e13d807b00e6 0x19021bec40f0a49) (w 0x18420fbc67f03ee 0x188a2ecc607091e 0x128c55e46358c72 0x192a5bac5110a2a))))) (q (q (q (q (w 0x184a5fac13d028e 0x9dc3df4d3f8c12 0x14dc1474d6781c6 0x108c01186409ad3) (w 0x112c2238171009e 0x258417181430cfe 0x9c439785810ee2 0x34c441e4d6b81c6)) (q (w 0x272a698cd6b1062 0xc0c57b49cb8ade 0x24fc4094d6b8a5e 0x34c43978d671396) (w 0x9642e6472f81c6 0x33540ff8679157a 0x18342a4854700aa 0x28842d385e30c16))) (q (q (w 0x8642c0872f108e 0x38c698829d1ace 0x182c31a88588c17 0x34c428585c70b1a) (w 0x182e69580e30fda 0x32cc1c783970b99 0x160430d82e504e2 0x145a2c0c60b01c6)) (q (w 0x134687460d895a 0x19c231ac149009e 0x1604444472f8cf6 0x182c269858d1a22) (w 0x16442e645819062 0x216469685809397 0x8022c0c83d1a2e 0x3584305472f8e5e)))) (q (q (q (w 0x18e43104d318b02 0x171c2c68d3110b2 0x1604285860b09a6 0x1a0a071c7ed01c6) (w 0x106c4c2458185ca 0x4a468088228c17 0x167433147ed81c6 0x1d446798822930b)) (q (w 0x34060718113022e 0x1a6a698c039087d 0x297c0c38a411a02 0x154a34dc0e30552) (w 0x2144385862f0826 0x16c10a827704ea 0x16e3df858b049a 0x35142c685190c51))) (q (q (w 0x16c157455390b2 0x70a02dc0e30312 0x16c09b8d1b0b1a 0x16e07187ed056a) (w 0x204a0e1c1b705bd 0x29c0fa8847151e 0x38c0c482af11d6 0x6340e1829a85bf)) (q (w 0xb7c683809b03d2 0x94412482b500b6 0x154c69587ed01c6 0x16e68b8859107a) (w 0x70e41e8d170aa5 0x1c2c31784130bb9 0x163413b827510a2 0x2ea438542df8b16)))))) (q (q (q (q (q (w 0x1a6c13c8d07178a 0x18bc28f851b10a2 0x1efc15c8d450c52 0x38c126858d05be) (w 0x216441e8d2b0fae 0x16e0e1805b1a2e 0x20c20e1c4691205 0x345c42c805b1a5a)) (q (w 0x484242405b907a 0x19fc32b810e849b 0xe0c2c6850485bf 0x142c6978441070e) (w 0x12cc1f4438380b6 0xfa60a98640870f 0x1ce22a9c1fd14d5 0xe0c41880e302c2))) (q (q (w 0x1a6e15c82ac8b17 0x243a3ebc1270311 0x118c38581b519d6 0x1d4441182750246) (w 0x144454b84af093e 0x94412487bf05ba 0xe0c41880e302c2 0x58434d858b00b6)) (q (w 0x34ac1c1883101c6 0x9261ef866281c7 0x16343b884e51a21 0x16e07184d300b6) (w 0x38e4f485ed1279 0x1902128c46d0f21 0x51c0b943838216 0x14c676458b80e2)))) (q (q (q (w 0x106c43384450b1b 0x1d460a587148e17 0x11223b8c3b70891 0x1efe5fa864b0656) (w 0x1fb61848b330859 0x162411f86810bdd 0x86c1de8a36847f 0x129c29e86b5124a)) (q (w 0x106c3418b030856 0x1904323852f04d6 0x2c11f80f10202 0x14bc07881010836) (w 0x106c29781fb0fda 0x17ba340c28b0437 0x1a0c304881385a2 0x3c4080841b0c8e))) (q (q (w 0x24941948b229047 0x20f61dc8b8c9063 0x190411f88310d69 0x17ba418c41b0016) (w 0x2c6c3fe860f050e 0x219c2248221076e 0x129c418813d138e 0x10bc1c9852f03f6)) (q (w 0x1db420d84310616 0x1222418cce90516 0x12261b48367081a 0x182430985311025) (w 0x112409e86470d06 0x8842448b17063a 0x159c0bb806b00e2 0x5b422084270bf2))))) (q (q (q (q (w 0x106c218830b05f6 0x20c413b877304d6 0x33a43b2448999d2 0x106c21883031027) (w 0x12bc21744898912 0x211e674875c9063 0x1a0634084898912 0x8fa428c4a706e9)) (q (w 0x1c40ba48598b0e 0x184a4e3c147124b 0x88c2f185338a66 0x19c442c82031046) (w 0x5bc0a3863f0016 0x9ac07881010836 0x19fc2538b029047 0x129c35e4a418d6a))) (q (q (w 0xedc4928cac94d7 0x106c41188670892 0x2c8e07881010516 0xc7c32586c507e9) (w 0xc0c09a88cd064a 0x3c40808b2315ca 0x1dca362c2750b8e 0x2cce6378b2384ee)) (q (w 0x2904492c9250c81 0xedc13b826b109e 0x106c58f88230892 0x1b1459980f10202) (w 0x1a0614584890d02 0x14441d784a10d69 0x106c28a844510f6 0x208e09a85168d8b)))) (q (q (q (w 0x1b1426d8cef176e 0x2fd4320800b10b2 0x32b2362c41b028e 0x5d426d8071010a) (w 0x106c36288670892 0x40414586810436 0x1d7210dc48901e2 0x32ac3ae46818286)) (q (w 0x1a04224832906ea 0x106c29787bf0fda 0x348c19746c58f7a 0x1a02520c6af06ea) (w 0xbac3ae4b338436 0x2902637c7c5178b 0x25843ae4a418c96 0x2c7c520804f1a03))) (q (q (w 0x2ccc4338449076e 0x3c4080841b0d8a 0x86e10d84890f7a 0x2afc142858519b1) (w 0x2c5c34a448983f2 0xcbc14286a9043a 0xc2c31a8489195a 0x320c24983930606)) (q (w 0x26c41db842f0862 0x8760a488670836 0x28c433f81d51635 0x190417082e90b0a) (w 0x29020fdc1fb157e 0x2b941818135168e 0x3c408083b7195a 0x40407881fb0a96)))))))) (q (q (q (q (q (q (q (w 0x106c4d883b7043a 0x18520fdc14910ce 0x124e247821d892a 0x14bc3df87ed06ea) (w 0x219c20d89b1076e 0x21fc07881010292 0x152e10d81fb0f7a 0x25bc2478b1f06e9)) (q (w 0x26c41db864b195a 0x4040a488670836 0x7ec3de887f01e2 0x1d72362c54b0436) (w 0x152c3628325195e 0x26c443383b703f6 0x7ee20d821b0292 0x88a10dc2d10d21))) (q (q (w 0x15411142d18406 0x1b161728b548a97 0x2d523f6c5cd109d 0xe3428b4a3185c6) (w 0x40c3af4a41885a 0x2cbc1dc866295cb 0x33a43af4b33971a 0x1d7a641c1fb11f2)) (q (w 0x25843af4caf8286 0x181430583749a0f 0x1d7a688c4e709d6 0x345e641810303f6) (w 0x258403886471461 0x40c3ea8d1701e2 0x1c65808c8303f6 0x320e5db83af0a29)))) (q (q (q (w 0x160268bc1df052d 0x2fd40b84d1b8c8e 0x1eb408188469a57 0xcba0fdc1fb00e2) (w 0x3842f7852f1aea 0xb9417482eb0cba 0x12441b7844500a6 0xc2c43381fb0836)) (q (w 0x2cfc59944918606 0xe4c22282e50c0a 0x2cce20d842f0862 0x2cca58ccb19065d) (w 0x106c218842f0922 0xdd43a8864a8923 0x2ecc398475180a6 0x10c4181872304ee))) (q (q (w 0x1d44194872b0836 0xe4c43381fb0e6a 0x129c1858445063a 0x106c21784310922) (w 0x159c20683628ea3 0x30d615a8c349667 0x10341b185670ed9 0x34b63b28a7b08fe)) (q (w 0x1f62697c56706c5 0x1f4c5998d4584ee 0x1d7a6b0c31d0652 0x35841ba864b0296) (w 0x2d526b0c96708fe 0x192c07085ef0c12 0x14bc19483750d62 0x6dc61a4d6780a6))))) (q (q (q (q (w 0x2134599885c986b 0xc0c17d88b7100e 0x2ccc0db874c9adf 0x1f826bac47f0f02) (w 0x18bc6ba47398e72 0x1fbc61a87529aeb 0x35bc39c847f1aea 0x4dc20d8d6704ee)) (q (w 0xc741c982fb093e 0x34b239cc3030616 0xebc1dc83291396 0x2f8c0a6864b06ea) (w 0xe4c17d8739053a 0x106c2228053063a 0x3584181830b10ce 0x1114029839305f6))) (q (q (w 0x129c18588670836 0x272c5d9883e8e73 0x33fc41c83af0772 0x1ce440688431ace) (w 0x124425387511422 0x14c18e842f0726 0xc0c1858867088a 0x32b2248c41b0862)) (q (w 0x384005823f0912 0xdc41b985870bde 0xc2c18184910b12 0x14c21784310726) (w 0x8fe433841b088a 0x33621b9c2b5055d 0x8fa244c305063e 0x8fe20d842f095e)))) (q (q (q (w 0x3362108c2110abd 0x124608384a90976 0x552254c0230cb1 0x3645aa864905d6) (w 0xb94174865980a6 0x111411f81fb165e 0x1c7a39cc8670836 0x7d41b947518562)) (q (w 0xc7c5838354986b 0x18bc3c087e11a5b 0x1f9c3a087ef036e 0x129c61a87eb0fe6) (w 0x9dc0fa87510972 0x8c015822304ea 0x4dc215849f0e16 0x1d4620d844510ce))) (q (q (w 0x191c00588591461 0x1d440838c358cba 0x106c222805301b2 0x161c2f7475190ce) (w 0x1e043b24d618b12 0x359e0db8a7b0c5e 0x20fc40685670ac1 0x35846968d671072)) (q (w 0x1ddc39b84b9094e 0x7d415081f90e2a 0xac111827504ee 0x10ac24f870b0046) (w 0x106c222831d10ce 0xa863a88be3053a 0xa82696c1bb0de5 0x8fc0fd8739097a)))))) (q (q (q (q (q (w 0x35d633882d09adf 0xebc6bbc3b90b99 0x35be1458d6e9af3 0x191c14588590d89) (w 0xba422280530016 0x35bc216802d01b2 0xa2c11f88670836 0x35be0e9829690b3)) (q (w 0x35ca6bdc02f052d 0x346a6b9c10b01ee 0x346e2188d6f1af6 0x1d7a32cc2e50cb1) (w 0x8fc3ea865917c6 0x106c222885903f6 0x35bc33f465990ce 0x1114029864105e2))) (q (q (w 0x14c32e88670836 0x2166433841b088a 0x75c42c82810521 0xa0468d4859965e) (w 0x14c59788590526 0x216620d8867088a 0x197459782f11ae5 0x2164029810b01ee)) (q (w 0xba4433841b088a 0x1ac2178c1fb0cb2 0x179c30e821b0772 0x2cbc641421b965e) (w 0x14c42c80050a22 0xba4433841b088a 0xbc617881fb0e72 0x1e0232cc8f9047d)))) (q (q (q (w 0x129c35a4739836e 0x9fc5aa48598972 0x346e171867e9907 0x320c1474d7395f6) (w 0x197457d8d7303a6 0x14c08586470c82 0x111432c81fb01b2 0x314a641c8670836)) (q (w 0xb4413a8277071e 0x1c2c011802b06aa 0x10b43a887d50922 0x106c18f83230606) (w 0x35ce3208d1a98a7 0x111402980d91869 0x240261ac8670836 0x1f2c37d847f0376))) (q (q (w 0x9d43a887d10e3a 0x314c61a802d085a 0x4dc07582f103f6 0x1114029865901b2) (w 0x196664188670836 0xc8c1ba86790405 0x75c4634203863e 0x358466d47518216)) (q (w 0xe5430b4c3584fa 0x191c20d8c34872b 0x314e0a9814d0ea2 0xc0c4b78b470921) (w 0x32b42d88abe8923 0x17ba641c64b0dce 0xa0c29a8d7b85a6 0x106c18f84909afb))))) (q (q (q (q (w 0x19fc6be8b1a8923 0x2afc13685850b92 0x9b63208cad1906 0x9b41b8864719b5) (w 0x314c11f870b0922 0x54c20d844505e2 0x7ec32c8867029a 0x9b45a38cda84db)) (q (w 0x219c0a681530c8e 0xa843af426d8cb2 0x10b4083815103f6 0x314c11f826d005a) (w 0x106c32c82f110ce 0x1632136c4af047f 0x219c2168445005a 0x9b428842a18836))) (q (q (w 0xc94244423f847e 0x11fc5ff426d85fa 0xdc6027854a85e3 0xdd4002814f0892) (w 0x124620d84ed09d2 0x1124028804b0445 0xf40f5437186e2 0x152e0e782aa83d7)) (q (w 0x2bb42c6c2810c95 0x10c437f82930616 0x112232cc1d9085e 0xa041db84ed0cba) (w 0x10c414986590616 0x331232cc1d90836 0x53422446ff84fe 0x2ffe6b787c88e17)))) (q (q (q (w 0x124442c865d0ee1 0x42c20d83710c82 0x11223b8c4b901ee 0x19841db84ed02aa) (w 0x106c002800b06ea 0x2d62005c0f70216 0x167437f4b598482 0x14bc58d85ef0dff)) (q (w 0xdbc24a8449195a 0x1dc4005865d12de 0x196408580f70922 0x76458f8b1706e2) (w 0x124611f81fb0836 0x253c07b86471869 0x1d4420d827d18f6 0x315c39844918922))) (q (q (w 0x19d416846598e52 0x1d460ae87428ceb 0x1bba3b8c4ef0ebd 0x16c1294c3584ea) (w 0x23b602d88ec84a7 0x4a4cbc05b132d 0x16c00c401380b6 0x7602d801c8033)) (q (w 0x2d323fcc05b0ff1 0x16c6344b4d80b6 0x2dbe02d8b6e98a7 0x35ea02dc05b1311) (w 0x5643a849898506 0x315e06c865c8ea3 0x1e12634c13714e5 0x1ac45aa4c838026))))))) (q (q (q (q (q (q (w 0xb9c1db86d699b7 0xa8c2244d6f8892 0x18245ac4d7b876e 0x24ec1448ad29afb) (w 0x35fe1db86628513 0x16741b88ced0892 0x185430b86090a6e 0x1c4248823f14d6)) (q (w 0x10b41858b1f0432 0x14bc1684d818836 0x4011802b1a3e 0xa1c3414d1f821a) (w 0x14ec307859d0bde 0x183c5694d838a5e 0x12bc6c0869695a7 0x43432286549b0b))) (q (q (w 0x36066c088869b0f 0x265c6c4ca830c51 0x1d2c15a81210536 0x1e5c3e888430fce) (w 0x34fc66d4d8b8e52 0x112467f8d830a6e 0x123c35886d70296 0x178c3094d8d800e)) (q (w 0x18bc32c4d8f8a76 0x17ba32cc7350e62 0x363c0ea85351afa 0x13b422480e115a6) (w 0x8fc20d8d8d076e 0x36046c28219163e 0x34fc5aa4d7d8606 0x1ac432083710a6e)))) (q (q (q (w 0x34fc5ac4d8d8d6a 0x19741b8826b0a6e 0x36341db84ed0892 0x1c420d830b1afa) (w 0x8fc6c0848f163e 0x1ac4518465d8432 0x35f624783b71463 0x1b5a6c8cb411685)) (q (w 0x36422483b71afa 0x19cc68f4d7d891e 0x19d43304d1f8cae 0xdc464a81550046) (w 0x2d0c33e8b408cc3 0x1124449866103aa 0x21641db83bd09da 0x19742188d7d1a3e))) (q (q (w 0x2c7c03884910836 0x86411f8d811b0a 0x1ac46c18cfe8cbb 0x2b4c3094661800e) (w 0x1814330844901c2 0x19d60ea85808cc3 0x1ac420d83030cc2 0x8fc2478b1f09d6)) (q (w 0x16742c046618432 0x123c27586b10a7e 0x13ac35886610cea 0x19746c0848f163e) (w 0x184a330c219047e 0x19041b886758a6e 0x198468f84310616 0x197427586050d6a))))) (q (q (q (q (w 0x8fc20d8d81091e 0x86458f80710922 0x16741b88cc48cbb 0x185c07a81070a6e) (w 0x12f45818a11085a 0x197657d841b0cba 0xbbc33182ed0dad 0xbb40ea8b3a85db)) (q (w 0x7e41db8cff0606 0x1c0a682850892 0x12bc32e8b1f0836 0xbbe10c823f091e) (w 0x2c7c10c82ed047d 0x262466242ed8cba 0x2ab4330c5310b3a 0x3d40838b4506e2))) (q (q (w 0x106c217842d1b02 0xdc43304aad8cba 0xedc6c646618a6e 0x262466281530892) (w 0x19846c781d50a6a 0x197458f841b0616 0xbbc10c823f091e 0x35ec1764661955a)) (q (w 0x12441b88c950952 0x8fc24784af00e2 0x10c417784bd0432 0x167432e841b0cc2) (w 0xa0c6c342ed955a 0x1674176802b1682 0x12f410c849100e2 0x19842188aad05de)))) (q (q (q (w 0x19845a1865d0836 0x11fc0db8cb08507 0x204441d874f081a 0xc0c21584af097a) (w 0x9dc5a38aff109e 0x1c420d82830e5a 0x1c610c823f09a6 0x8fe009801d0dd5)) (q (w 0xa0e20083f715cd 0x4c00e80190dd9 0x1c40fd871a85db 0xedc1de889283f7) (w 0x106c21683090dae 0x3d4195864085df 0x10bc35a8449020e 0x158207ac41b163e))) (q (q (w 0x9f463d44918ad2 0x1b5c1d88aee8953 0xd3a32ec5910bb2 0x12330c3b70762) (w 0x15d461f4aad8952 0x1d640c44ad3814e 0x1d6623f80a70ff6 0x2bbe00e80191905)) (q (w 0x1b4259dc04b06a5 0x1c7a5a2c013003a 0x32563e38b478206 0x29de1568a7704a5) (w 0x2ab2572cae50e29 0x2c743414aad8836 0xe343588cb19606 0x106c21684d509b6)))))) (q (q (q (q (q (w 0x1a7c62f4d1f8a2e 0x35f605780469af7 0x11226c0c0710eb9 0xa3a6c1c64b009e) (w 0xacc0fd4d858bce 0x360c4b04d87856a 0x360e20d80f10286 0xdd46c182e70e3d)) (q (w 0x26c438a4d8d8dae 0xedc2768d938ec2 0x347c216802d1b1a 0x363610e88870836) (w 0x23ec4c187590fdd 0x3ac03887af0fce 0x365620d842d110e 0x32c26cbc2e70dad))) (q (q (w 0x3640a98d998c8e 0x10b401683b70892 0x365a6cdc8870836 0x36546cd8d9794d6) (w 0x10b26cacd8d1a3e 0x36566ca841b0612 0x365c03884ed0eb9 0x1c46c688d1057e)) (q (w 0xc246ca828b1a3e 0x35a26c6c41b085a 0x365630b86150bce 0x106c6c6842d0f8e) (w 0x35a66b486169b37 0x367620d842d04fa 0x365c6cfc4ed0ebd 0x363468f8d9b1b3a)))) (q (q (q (w 0x363620d842d072a 0x18923c8c47f0f21 0x23ec3988d978c5e 0xdd26cdc7290e6a) (w 0x1db26d0c6d71b06 0x112409b88eb05de 0x347c6d083b709da 0x221c20d842d005a)) (q (w 0x366c1ca8d8d1b0e 0x10b468f84d303f6 0xe6465842ef8836 0xab2658c0710eba) (w 0x35c0f4838502ba 0xcac07a86411b16 0x100c1fc883919ae 0x29c2ba8367153a))) (q (q (w 0xa743cb880d107e 0x361c145842d05f6 0xc7420d896f02da 0x1d4c07a88489b37) (w 0x1d641b481b70ade 0xbec23f80a70f12 0x205207ac41b085a 0x1ad46cd80f51b2e)) (q (w 0x134c18e83b70886 0x32c4216802d1a3e 0x23ec20d896f05de 0x363444380eb1b0e) (w 0x203c3ac884881eb 0xdcc0fa8a8d1072 0x3d4224813711d6 0x25bc1778cb11a3e))))) (q (q (q (q (w 0x36346c388fb0836 0x217207ac88701d6 0x3d442188190eb2 0x347c20d896f11f6) (w 0x36346c3888701d6 0x10b41ca82ef1962 0x1f4207ac21d0836 0x35a210ec7290206)) (q (w 0xbbe30a871d0bce 0xbbc6d084ed15c9 0x10b40168d1f0612 0x32c620d80f5110e) (w 0x221c65884e915c9 0x361430a4cb181ea 0x368e6ca87ac9b37 0x1d646d2c8fb0fb1))) (q (q (w 0x365420d87d112ce 0x3d46588da30572 0x106c44380eb085a 0x3d66c68d1f00e2) (w 0x1d6623f80a70ff5 0x2b4a3fdc3250891 0x40c3ec4ad388fe 0x42438e4cb18e62)) (q (w 0x1cda68fc9710e26 0x6d43794d8d91be 0x2840c64da38e6e 0x106c4b3842c9b4f) (w 0x36ae25780f49b53 0x1b5c1db841b1b25 0x364e07a84b9091e 0x123c67481011b41)))) (q (q (q (w 0x368638f84ed01ea 0x2b3c08086350c95 0x18d60a8887f02ea 0x3d425c82e71b41) (w 0x1b5a43fcdab1b26 0x36ac07a848f0972 0x121624287b89b27 0x60c0358c970ec9)) (q (w 0x12146c082bf0f12 0x17e422084270242 0x276c09b8d8d00e2 0x1ac64b4485876e) (w 0x364c2428736992f 0x3d425e887f1b56 0x364e17387e6890b 0x2c126d0c4851b56))) (q (q (w 0x289a582c29b1296 0x2c1416c82db00b6 0x1e243f087830692 0x16e18e81b70242) (w 0x1fbc02d85b31395 0x29cc3f48c430fd2 0x1f8420d81370892 0x1c43d781210f12)) (q (w 0x18bc294405b836e 0x9e41aa87ef07aa 0x1ac05086fd1306 0x1e243f0805b0306) (w 0x23443a08121036e 0x1b9417380710f5e 0x13b425e84b90732 0x12146d084d3093e)))))))))) (q (q (q (q (w 0x360a02dc0f510fe 0xdd416ccce90202 0x12e43b584ed05b7 0x36ac39480f5091e) (w 0x7a43a882ac890b 0x16cc25e8d8a8b67 0x1c43dc848502da 0xa746d580f509a6)) (q (w 0x61a242c05b1b0e 0x16ce23f8bc9153e 0x265c6b5820f0f75 0xaac31787c11556) (w 0x6dc2d987b30c4a 0x1dec0fd873d0242 0x1db2107cd8700e2 0xabc47581f50a9e))) (q (q (w 0xedc1de89db026e 0x3d425c848f0dae 0x3d424f84bd041e 0x29da2d9cd8709a6) (w 0x1d4614d81e51b12 0x1d463a88ba7132d 0x21fe0e78a15055d 0x5a44edc2090555)) (q (w 0x33a43908209055e 0x1d4407581190256 0x3d424f84bd041e 0x12142d9887f09a6) (w 0x110402d8d871b56 0x1d4416d87128ea3 0x36ac24785b309da 0x16c24284bd0972)))) (q (q (w 0xc8c37642db81ea 0x11244cb88650daa 0x4dc0ac82050416 0x1b8a2d9c5550556) (w 0x29cc2c8879b154a 0xdcc18181371686 0x6c00881cf0daa 0x6dc3c486bb0b66)) (w 0x16ce6c3841b0242 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1842018980395655174),(4,828762948092764295),(5,144295509982560145972425375716587975385094),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(25,62871669666249897889898638),(45,42372834212364437902041028409510502452),(48,13825794191),(56,66526292647977),(65,900803498021822473),(67,22541666254865),(72,65289410679057909309161607),(76,8560262140434175893637),(86,42336096854033),(93,77379554490087314904653984),(102,7674552683927042113669),(113,53332018634781),(122,38085627907360450193055829),(136,815204864639705113),(142,7859209291242790887558),(153,954862087519273109),(154,5704917069),(162,25389988096791959916683270),(199,32039412254160934836346907),(200,5030607102133695898672348007825544),(203,999920078253432979),(207,119859250946199),(212,1121523314164293729),(225,1013431976378949785),(226,53332488560657),(227,14026547294),(228,490936345016475718),(229,262470492332660276116754890770),(241,10773132750418941878276),(245,98967322140813),(246,98967590600869),(247,11275640973),(248,98967322140804),(249,98967590576260),(251,262460819782225059435908317188),(253,756688308402839637),(255,1324087979945549830),(256,1324114368224616454),(257,2150158273491089243907087965413382),(259,1144006672785006645),(262,1044962121572753543),(263,347125403299978364434558645986450651914268),(264,1044962120432017543),(265,8560329690579020873862),(266,1035923583082487942),(267,1035927981531652230),(269,2576098779594782961546606078746642),(270,8264952076524132671509),(287,8043708269823003770934),(288,220459195383852),(292,262472608100405039658971791377),(294,41210611658986026595257867047414210710),(296,64987179156600257604927636),(297,102266259734690),(310,262470492369558262365773406226),(321,9371959419221405409406),(322,47832447107091),(324,67959357452608665669411709156267032594),(336,232760535889618931535023636501),(347,1121498015665127448),(360,88859811120683203371794438),(364,1842020082054848537),(365,42372813858154311971818548518110011444),(367,2150143409444724832829186278309892),(374,1035947774888738918),(375,810731501984981016),(376,77380144799411770624311449),(378,53331481927688),(379,887298196832829572),(380,896305396087570564),(395,112163609419908),(396,116561655931012),(397,116561924366468),(416,963883583378350214),(417,1035941177416278150),(418,1035945575865442438),(429,277320633319626784776481013769),(432,32038674289822393876799492),(440,391858250309730311),(441,824258248752439446),(442,1837526928123871308),(444,923326993851793540),(446,68010268698602296885641361),(447,932334193106534532),(449,14647097629632178044934),(450,986377388634980484),(451,6510190609),(452,119860593524899),(458,6174646341),(460,14942340133497879494687),(463,1144051206966157438),(466,8117540287063126081677),(474,436889300592959505),(477,38387453479846891496267846),(479,7933005284632488460420),(480,7584145476),(500,14647106637931078631428),(523,17614360175956980680732999140562345988),(530,45),(554,6510256201),(578,42373686073567791272198834194064515124),(580,17614096576441723279870478517683765254),(584,9408924972108949561510),(585,778331),(596,391858251249393671),(634,108312969494662),(642,9408911457463119298766),(665,8188092453),(677,12349530275),(681,56630687752199),(682,100617462030486),(683,1121523314164293758),(688,9408924972660920205478),(704,222109872504876),(709,391835709247488007),(710,1842001388075270148),(716,34156176271752386627338298),(720,16108069036),(721,15906472108),(727,1648379043718676558),(728,1648386740367253582),(729,42373706360945779582147626937296281685),(734,1153061707843379407),(736,1080995317645164718),(737,1144046262788145326),(738,1144045712428294318),(748,7248535643),(773,67076048461901),(774,53332018856013),(794,15089828512194929877017),(797,213856219611140),(798,572019281996030039),(799,216055242866692),(800,218254266122244),(801,139654084231294),(802,213862125617196),(803,222652312633348),(804,3318039),(805,224851335888900),(806,7248437316),(808,3252489),(809,3318031),(811,3252501),(812,2765598695638565657214180729754052746445324312),(813,3350805),(814,38085332759455820797280286),(815,3252503),(816,52232104517700),(817,3911115110478942519340),(818,3350807),(821,3252517),(823,3350821),(825,3252519),(826,8187846693),(828,3350823),(829,216061148872748),(830,3910952966597028184082),(831,217710416314412),(832,756652568838610967),(833,222108462825516),(834,224857241894956),(837,33851546442841985105575940),(838,277330608654910225073582702608),(839,69826371133527),(840,14905230450026009223186),(841,1751958535203831884),(842,1769972933713313868),(843,53332153114644),(844,3557179437),(845,100616656593046),(847,56631425687559),(848,414377896640176147),(849,3318085),(851,663629),(853,3252551),(854,3318087),(856,1824016129241759820),(857,70126220897290830721892486),(858,1783483732595425356),(859,27204004159657834113449988),(860,1148554259925303518),(861,6752269527285920596103),(862,753755),(864,1040449725718405270),(865,3318097),(866,222109872504873),(867,3318109),(868,8892344037566533714056),(869,80273342496875),(870,262472305979671137239970709532),(872,756685010740740136),(874,900800198816596040),(875,311992929976338370547801489438),(876,954843394345042004),(878,1143994578694602878),(881,1080944183911415920),(884,963850593599782998),(885,819735405523927094),(886,1035908187637710950),(890,131399223705680),(891,657604719426961424),(895,32947139532961090440839172),(901,391858252256043027),(907,8560118007651766435973),(912,684627416702812184),(919,32040297616811680206217222),(924,77380144799410671112659097),(929,1008886589873487968),(940,8892344063958369771673),(945,80273342496798),(952,810717758291107892),(956,140204444623079),(958,9445854489604955504793),(960,77380144799410671112683673),(962,810728206269186100),(963,4563836964),(964,68009493773195773224362132),(966,990910679572062229),(968,68009493705636830541693076),(970,9445746396616225054880),(972,77380661308244735987212448),(974,572017632124526614),(976,4563836969),(977,1040449724912705683),(980,1040432130579177622),(984,3910948458597273616388),(991,123616465476733266517180420),(996,3910948458598683017222),(1003,65289853400911829846261893),(1007,1117012568181407864),(1014,1080924390957080656),(1018,7268841412844082880644),(1019,9150409303414520447096),(1020,1148541615004549255),(1021,391858252457099271),(1022,441402246740525092),(1023,8486403092793753395252),(1024,14647138180724011745284),(1025,8855473082259450224692),(1026,1116972980930379896),(1027,1144024264971296837),(1033,900767759061950484),(1041,53332488659021),(1048,53332018872340),(1054,69825297244231),(1059,756652568838610964),(1064,15053020596840490975308),(1066,17047142431),(1068,1783483732796809294),(1072,463922444504809545),(1073,46732801155094),(1074,6936804533563372576901),(1075,51682885672982),(1076,59379802611780),(1077,136901412511828),(1078,69823140833611887920095368),(1079,112163407962244),(1080,436896997308620822),(1081,46732801359897),(1082,46732935602201),(1083,1148536666665377990),(1084,463909248217432086),(1085,6510329933),(1086,262459912903392906076456271876),(1088,66498963579883003948712076),(1089,40133852315665),(1090,51682885394454),(1091,50583374045204),(1092,1040476),(1093,391859901523484703),(1094,1013428127551529110),(1095,29140413816857),(1096,436896997308620825),(1097,7382818886),(1098,8006697641899207491636),(1099,977347095474798616),(1100,977365239832772680),(1101,977347096280104984),(1102,8006697660041149349940),(1103,1580821749363753036),(1104,8006643616846426308648),(1105,833250051756556328),(1106,977365238222061640),(1107,140754603090151),(1108,9445854480807251869865),(1109,77379222277504416673497118),(1110,1044962120432017577),(1111,8560329699926144901289),(1112,1040450275608436886),(1113,76775940216086780670902480),(1114,972895730502123655),(1115,9371923354684687646792),(1116,9408852905719019782279),(1117,9445854480807251845289),(1118,1121528813467541688),(1119,689132662241525788),(1120,8006697660043565269044),(1121,8117540287063462060180),(1122,77380144799411771630887057),(1123,30240126828564),(1124,9408924976506190790818),(1125,828762948092739719),(1126,328801260268757017),(1127,4563820580),(1128,833250047327371304),(1129,8560262140434176327816),(1130,833258850064728118),(1131,977391630326628438),(1132,977365239832690760),(1133,7969952819276588228755),(1134,8781695141206178586793),(1135,725165861937872926),(1136,1044936279962443912),(1137,47834460618772),(1138,46733808001044),(1139,8560329682881566802055),(1140,1040442027190591623),(1141,1040432681274646678),(1142,77379554463061318557016224),(1143,8187977757),(1144,689133764974657566),(1145,968375087236669593),(1146,9371635123209427206198),(1147,1040445326731427912),(1148,3557105684),(1149,925788),(1150,8523620381),(1151,7969952819276588228756),(1152,65289410570967669760229521),(1153,999917878961954969),(1154,3691421732),(1155,3691421737),(1156,9664012318),(1157,9482747933763318751256),(1158,9187433413538822406168),(1159,544758907139040309621623595156),(1160,10200997912),(1161,3557179433),(1162,65288783422205409042309253),(1163,116557896908841),(1164,14227767351),(1165,833265998702510121),(1166,5570469908),(1167,69825498677335),(1168,10201587736),(1169,684594975807307799),(1170,14646899455855478063108),(1171,7584186404),(1172,572010484829143110),(1173,684616968859017240),(1174,1121514518205350023),(1175,56629412667433),(1176,46734613487686),(1177,7674624745370176069774),(1178,463922444504834121),(1179,131955623100457),(1180,391859901523484697),(1181,8523710556),(1182,436895898602479645),(1183,62128917299273),(1184,8523620437),(1185,6510329941),(1186,14966071388),(1187,14966071381),(1188,50583239729172),(1189,131953610039350),(1190,131955757523030),(1191,3691421716),(1192,62128917282889),(1193,391859900382437401),(1194,46732801286169),(1195,136903559659604),(1196,30240126844950),(1197,16710795294),(1198,1013420427614232709),(1199,8188207149),(1200,47830836387848),(1201,360328107062009881),(1202,1941626),(1203,900818887225417780),(1204,116560447397972),(1205,10133643272),(1206,314473646348532946167048814636),(1207,50583239802953),(1208,810733700538114069),(1209,14026547292),(1210,8188076117),(1211,40134926082068),(1212,810717758425366580),(1213,46734143701000),(1214,131954817998920),(1215,22541666271249),(1216,10133643284),(1217,900819986737045558),(1218,4021867639112441888826),(1219,100067638763572),(1220,53881573171255),(1221,8254824468),(1222,50583239565337),(1223,53332018634777),(1224,753715),(1225,59379802611732),(1226,8255275076),(1227,851279847053607069),(1228,753747),(1229,6174711876),(1230,8855247856646000025652),(1231,55617339782617703767531593),(1232,122060287959063),(1233,382835108740366361),(1234,382836208453279769),(1235,62871743462225144571822214),(1236,66497856775238581375606917),(1237,756683907134595081),(1238,46732801155080),(1239,53332622876701),(1240,391858252256043033),(1241,83019436843078),(1242,6641264763532747374617),(1243,810701265616691252),(1244,14362337366),(1245,30238247550983),(1246,9999425558),(1247,136901277941812),(1248,117651435364375),(1249,819702964561322007),(1250,40133852299269),(1251,47831507476487),(1252,12214853686),(1253,7584202832),(1254,116559507759188),(1255,139654083887145),(1256,6174449684),(1257,141303955775638),(1258,29138735923205),(1259,328791912607957017),(1260,69825498677279),(1261,101167352062087),(1262,14966071376),(1263,46734143561753),(1264,131953610186864),(1265,17046683703),(1266,17047142526),(1267,100065222729782),(1268,46732801359901),(1269,139651399295061),(1270,69825498619935),(1271,131956428505129),(1272,1143983580423577623),(1273,8188207196),(1274,67626274054214),(1275,311992929939422362203222278174),(1276,103915929829531),(1277,1144051203005931545),(1278,815235655193903188),(1279,9187383865151929393300),(1280,139654687866964),(1281,46732801245209),(1282,9371900821838244421657),(1283,4706053878899433496267874852995204),(1284,1008859098927800343),(1285,136904230830164),(1286,15033172023),(1287,15033876576),(1288,47834460299284),(1289,47834460495901),(1290,117658684162199),(1291,572004986129735702),(1292,60480052420678),(1293,495452589698629654),(1294,6715317451105014849557),(1295,47834460299289),(1296,572024230469492830),(1297,46734747344916),(1298,117657945956485),(1300,1013428677844263110),(1301,1013430327178879174),(1302,972895730301067411),(1303,9150553435095270719608),(1304,3911115110478942380063),(1305,954810955395702807),(1306,1121447990100656150),(1307,7382818854),(1308,8523522077),(1309,109413756493959),(1310,38387490413869084560539692),(1311,56630419439654),(1312,436899747094741069),(1313,118209849516185),(1314,69826572509222),(1315,67627347927110),(1316,972894627433259077),(1317,6641219726437163368468),(1318,77380144799411771631329440),(1319,77379554476576516559077533),(1320,9187528003976283455560),(1321,65289410679057909577621637),(1322,999537),(1323,127004733988935),(1324,140754602934383),(1325,7583858724),(1326,101167352037399),(1327,7969822190145161576581),(1328,46734747705364),(1329,9187564043226247266488),(1330,12349530135),(1331,127558852329543),(1332,127005942538415),(1333,745557),(1334,463922444504735766),(1335,1013431976379195542),(1336,8855473099851636269140),(1337,463918595878494230),(1338,127558852092039),(1340,1040432681274491015),(1341,1080963973643952151),(1342,633902378027274539834268729478),(1343,7248453661),(1344,17181958255),(1345,131403989049519),(1346,1148541614534877334),(1347,17114579055),(1348,16107307049),(1349,8892344041414824394888),(1350,6912786470),(1351,56630687899686),(1352,72846304040972138493558920),(1353,46734747541533),(1354,72846304040972138493051015),(1355,6510329885),(1356,9408924968811891458255),(1357,13423263816),(1358,8892371076209278525576),(1359,6752265019837868179496),(1360,6752319063033396625460),(1361,1824014475477532676),(1362,1148550411634270377),(1363,7583735849),(1364,14315051745353585434628),(1366,15089828512194930057237),(1367,32039670540121858879045636),(1368,62128917225545),(1369,62128917225549),(1370,46733808017428),(1371,262474420308376188456381071364),(1372,936836693155217417),(1373,1787959290313760772),(1374,15053052129185513554001),(1375,60480052191273),(1376,53332488708127),(1377,140754602025055),(1378,25993897505195122300600324),(1379,534845713462633788497579360324),(1380,53332421550148),(1381,69825498669141),(1382,53332421550111),(1383,46731324760083),(1384,77078171589914098054824056),(1385,8892344063958235553945),(1386,16643981367),(1387,1116962534630105180),(1388,25389360799403214108672004),(1389,887303695062114436),(1390,56629546901545),(1391,1148536666665377993),(1392,1823973793681547270),(1393,69826572509254),(1394,810731501514899477),(1395,1144034165945630846),(1396,9187518998432538239112),(1397,1787975784061984793),(1398,1837528577726980174),(1399,981897982156111924),(1400,40134926082070),(1401,7932996253789706584092),(1402,76774722469722402436710526),(1403,7584104516),(1404,6510256208),(1405,107),(1406,1040497),(1407,876636),(1408,46731995848709),(1409,753723),(1411,277330608876325199904686833680),(1412,277330608654923736974124187664),(1413,1040453574210543817),(1414,25390246441303524251942918),(1415,999917329072070806),(1416,1153061708514517214),(1417,30240126869524),(1418,37935902826501),(1419,876580),(1420,807173780877183533870542635014),(1421,7248601124),(1422,753709),(1423,696397),(1424,32039928803546086309412868),(1425,16106463262),(1426,56631426293839),(1427,9445881516150992199888),(1428,7248601156),(1429,8486475169636828758163),(1430,4685950425765985746988),(1431,8523702366),(1432,1071984270166909129),(1433,72846304040972138493558980),(1434,1148550411634532553),(1435,6912401415),(1436,1783487032539791438),(1437,360328107061862407),(1438,69827176439887),(1439,999469),(1440,490943492177412133),(1441,884804),(1442,8043708269822064246824),(1443,6715299436706505596949),(1444,247725469846462489),(1445,1153061708514443471),(1446,65894390187793823386845316),(1447,1153054011328954477),(1448,1148550411701772454),(1449,1148550411634417830),(1450,222108462825513),(1451,981902380337037398),(1452,4649056920024769724446),(1453,1148550411701772486),(1454,74961592143371465166717048),(1455,972895730301067399),(1456,972895730502393991),(1457,631424382328659081766752018552),(1458,6107603012),(1459,40136872099845),(1460,6912770084),(1461,1040453574143418569),(1462,6510313551),(1463,981897982156251301),(1464,14942434715138039472204),(1465,140202632405191),(1466,1837530777488466014),(1467,122060220317767),(1468,122060219670551),(1469,1040450275608019079),(1470,1080983771162443888),(1471,15053052129185513570394),(1472,59380205232205),(1473,8560262142083443769477),(1474,7248511067),(1475,70125667485961969869062276),(1476,70125667485965818562945222),(1477,8191327264457543311495),(1478,8523726942),(1479,1148550411701723343),(1480,53331616145476),(1481,463924644064911433),(1482,6577299524),(1483,6577299529),(1484,130305551278212),(1485,56631224819785),(1486,12027664488512367419431),(1487,463901001544548359),(1488,2150190451166623604739441242030084),(1489,56631426162767),(1490,1765480330678886478),(1492,936836693155233925),(1493,9408924974859943542953),(1494,53331683303455),(1495,1148538315999994054),(1496,10773389459995748507652),(1497,1148550411634417862),(1498,50583239335941),(1499,15053020599040051159118),(1500,1148554810150944999),(1501,1076488417469587590),(1502,122608969900183),(1503,230282539526636931447653588998),(1504,53332622778385),(1505,69826572509278),(1506,11275329576),(1507,1035950524204638342),(1508,65289410679069454651039877),(1509,6174711881),(1510,925764),(1511,7969822202789545279623),(1512,65288783381669163501232261),(1513,65288783381671362860032133),(1514,972895730301067417),(1515,9408961006405808750776),(1516,53332488675359),(1517,62128917282833),(1518,1035950523265114246),(1519,8486475169636828758150),(1520,508963389319012425),(1521,423386199433338911),(1522,7969822190145161560199),(1523,8560194581487600410695),(1524,6789226034488081571913),(1525,1121527164670107745),(1526,53332153073695),(1527,9445881502955711430839),(1528,136900472635432),(1529,2150168177918503742550628840448004),(1530,1842020078028251140),(1531,53881774612516),(1532,9445818463007429894345),(1533,6510305367),(1534,7584096333),(1535,477410700311035910),(1536,29140413743109),(1537,7584096341),(1538,29139004497942),(1539,572010484829167645),(1540,77380144799411771899830473),(1541,8117540287063193264261),(1542,77077913344508114605703313),(1543,544759511306622050728527675525),(1544,75321446023236),(1545,50583374045257),(1546,1153061708514468047),(1547,65289410679062857111486612),(1548,77379554490087314904318097),(1549,118761685901462),(1550,391859900516835353),(1551,55616823422429918951276689),(1552,1148544913069760719),(1553,47833453633555),(1554,131398552535110),(1555,122060287959175),(1556,1044928033423917065),(1557,9187518998432269648040),(1558,9999654962),(1559,77380661308244735987212496),(1560,1148541614803345562),(1561,70125667467947571359850649),(1562,83572547723288),(1563,8892253969423082332296),(1564,1117020816129196073),(1565,69521425955105635424600198),(1566,53332018872388),(1567,72846340934460285912645768),(1568,463918595274121235),(1569,1148550411634614494),(1570,14831853662),(1571,70125667467947571225632921),(1572,7969961814377993674887),(1573,1144037465621381325),(1574,1040449724912705686),(1575,65289410679062857581273238),(1576,1148541614467260566),(1577,1013429776953188487),(1578,981901280825409620),(1579,16321605477540953281576964),(1580,7822126636516986896468),(1581,591805464962424588981524570308),(1582,60480052453449),(1583,88859848212345678522023942),(1584,9445854480807251861673),(1585,262472608100405039659978539052),(1586,6510256196),(1587,981897982155882520),(1588,680100174420918345),(1589,828755251310010501),(1590,423386199231815705),(1591,17047027752),(1592,41210611658986026705897795244264685713),(1593,8560068465856640852101),(1594,8302034750497363517593),(1595,50581092057133),(1596,12685050031),(1597,391858251249369095),(1598,463918596079820822),(1599,127005942538409),(1600,391853302507364377),(1601,65894058146388948185825332),(1602,77380144799411771899814089),(1603,1324087979945549833),(1604,25390246441303524520296454),(1605,423386199231766547),(1606,70124486763719268796407943),(1607,9371914347487110922366),(1608,628911624662493794067850821662),(1609,62127977635913),(1610,6715425574331791884309),(1611,617040983410466889),(1612,65288783476248604302254213),(1613,65289927187903518518485139),(1614,139652338819167),(1615,1080973868241920017),(1616,1148541614467629206),(1617,77380144799411770892746909),(1618,67103352950413652806238343),(1619,1013428677844263062),(1620,8523409192380991725769),(1621,409875400349704217),(1622,30830486416546749686530052),(1623,810695765172363287),(1624,8855247886883912065045),(1625,38387305910397901178617900),(1626,46733204037657),(1627,977398225181523992),(1628,6715376035289136283664),(1629,1121515609998917656),(1630,9150292209824074612856),(1631,3763315956463528099844),(1632,1144037465621504206),(1633,1144037465621504199),(1634,3910970976595276251140),(1635,255045268767797420431746703364),(1636,3911115110478942519313),(1637,277330608654923736974124187706),(1638,423386199231815687),(1639,6789163018732612821137),(1640,21762140573662811898560516),(1641,65288783422203759506407569),(1642,32038674285318795256193030),(1643,1008926177124515936),(1644,32039854985043494433767428),(1645,3911115110478942519337),(1646,999917878961954963),(1647,14905203422929881440260),(1648,7822122094977765023765),(1649,954848886466486293),(1650,572024230469533775),(1651,572004986935435337),(1652,47830836387860),(1653,64987179116064012466552977),(1654,15717068780757343856017412),(1655,14610298741271156154444),(1656,50583239565341),(1657,5704687645),(1658,2150158272886700121074966288449540),(1659,990909029500002437),(1660,66498890031625530464845957),(1661,130857387474983),(1662,130857454854183),(1663,262474119257666047147497807878),(1664,756652568838610952),(1665,968375087236694169),(1666,7969822190145161552008),(1667,810695765172363272),(1668,65289853400915678338285701),(1669,12349530151),(1670,896316942301511767),(1671,3210048751038498021398),(1672,15053115179580162498645),(1673,423386199232012307),(1674,65289927318509556509859976),(1675,3557138452),(1676,477413447546486788),(1677,217710416199711),(1678,65289927187904618030112904),(1679,810733705034899477),(1680,4381493223491685054086858595696774),(1681,6107603017),(1682,77379554490085665703985309),(1683,9187491977934352736390),(1684,572013783632502857),(1685,1842020078028226564),(1686,1013398437112299536),(1687,72846304000435343800713412),(1688,8117540287059636330629),(1689,100617462030502),(1690,10773132750418941878293),(1691,262474420123940274566078980100),(1692,8486502191785355886792),(1693,463917495762722857),(1694,12282282007),(1695,884795),(1696,32038674276311596001435652),(1697,7248502869),(1698,131953475354665),(1699,201767497711660),(1700,1035941177416278183),(1701,101167350882324),(1702,46733808017433),(1703,47834460659732),(1704,62129319616553),(1705,1040492),(1706,391859901724794905),(1707,7584145444),(1708,572019281593294921),(1709,255045269358156281734655688708),(1710,50583374045252),(1711,10773339929196745785348),(1712,7181320242),(1713,3959857188),(1714,572024229798330447),(1715,347125403259319453925218518854174607917079),(1716,50582165823538),(1717,62129319878729),(1718,794715),(1719,20937491106743614927114551351960854550),(1720,212942009211234776664934236164),(1721,3910907919053667483652),(1722,118478493701241618152095750),(1723,508966136890122311),(1724,62129655373895),(1725,88859848212345678522023959),(1726,59243416400319521383055493),(1727,32040039506527430614925356),(1728,756671263690891294),(1730,8254824484),(1731,6826119565518266097749),(1734,725163659088871452),(1735,884772),(1736,418879849886007333),(1737,123157516910623),(1738,6174580789),(1739,140203907621086),(1740,477432139244158980),(1741,6174449700),(1742,414379000178597941),(1743,810700165568127028),(1745,725163654659670032),(1746,131953475682356),(1747,65288783422205408773832849),(1748,7379508328000121380916)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751072,get4 s2751072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d343a8ca87146d 0x21fe15581f50416 0xdce00f820906e5 0x83c16d85b310fd) (w 0x3d424f84d3097a 0x16e242805b1b0e 0x83e053847f0311 0x12e41ba86350dad)) (q (w 0xedc07a848f095e 0x106c6b742db9272 0x3d425c84af091e 0x60c64b86d6890b) (w 0x18d6242813702a2 0x1d7a43fc2e70ebd 0x16c2428a2782a2 0x29de4db87d0890b))) (q (q (w 0x5d24dbc05b136d 0xb6436b4aab80da 0xb6607a848f06ea 0x12e44db871d1b3e) (w 0x2a72582c05b01ea 0xd3c1aa87ff00d6 0x1f64317852907aa 0xae43c487cb179a)) (q (w 0x1e243e583030f5a 0x1eb415c849f09a6 0x1cfc58281b700e2 0x1f4424287c7097a) (w 0x26de02d80f5136e 0x47c55088cb0f09 0x26dc465c2b90226 0x3d425e873f160a)))) (q (q (q (w 0x12143e380710f5a 0x33a436b405b80b6 0x121625c84af091e 0x12144dbc4ed0ed5) (w 0x16c1458729043a 0x253a582c0f5095e 0x1d0a556c375155a 0x20fa5d3c113023e)) (q (w 0x29c54e8c97979a 0xc94195880d1072 0x10ac002814f0892 0x12bc3dc82b90836) (w 0x179c33a4d6f80e2 0x10c433ac291052e 0x2ab43f38d6f1b07 0x123c20d86d706ea))) (q (q (w 0x3d42578b050972 0x3d425789b700b6 0x2c161458ae4936f 0xa5c13f82570cc5) (w 0x10c26b7c10913d2 0x13cc1c986db000a 0x3532279c48f0dae 0x1b6e08186758cea)) (q (w 0x12126c4c05b0e2a 0x13b402d80f50206 0xb8c66486ee890b 0x10ac5e646ef8372) (w 0x367e2f38a549b17 0x19646c58da18522 0x110421384b90dde 0x123c24f84d30bf2))))) (q (q (q (q (w 0x1c4c276850b01ea 0x16c4db8d89090a 0x36242768d6e890b 0x3d424784850976) (w 0xb8c664448580b6 0x1bc427684bb8972 0x123c0db81bb1b1a 0x19843f046598a16)) (q (w 0x360c075842b0f22 0x1b5c1db8449026e 0x1964285848f0836 0x1c43d789b7090a) (w 0x1bbe02d80f50972 0xfdc0738c310039 0x15bc1b5816b11a6 0x1fa4053847f0f22))) (q (q (w 0xc74192832b0fc2 0x2c024814f0892 0x5b420d844101d6 0x106c25c86ef1b06) (w 0x121432c848f093e 0x1ebc07a805b136e 0x13c279416b80e2 0x13ce3308355069e)) (q (w 0x10ac3c886610ec9 0x151c3b646ef81d6 0x1bbc14885eb11d6 0x112409b875d0572) (w 0x106c36b83b7077a 0x1964285848f00e2 0x12e40b589b7090a 0xdf2377c05b01ea)))) (q (q (q (w 0x53c3fd4c3188fe 0xa44182858c8ff7 0x106c3fd800b0862 0x1eca005c4ed06ea) (w 0x20522c6c6f91862 0x1e243808c0d179a 0x163415c80eb0856 0x13b425d84b90016)) (q (w 0x134c24f848f02da 0x106c3778d8300e2 0x16c4db84850cb2 0x3d425e816b01ea) (w 0x123c2768aac82d7 0x359c3a244bb8972 0x12146c68d810f22 0x4dc07586610cba))) (q (q (w 0xedc224894f177e 0x12e416d84bb0dae 0x142c07a848f093e 0xa7420d84a9136e) (w 0x3d425e805b02d6 0x5ae276877680b7 0x317a242cc7f0fe5 0x2134191858d8a5e)) (q (w 0x1e2440c87fb090a 0x19cc39a81b70242 0x5ac648885905b2 0x123c20d87dd1b0e) (w 0x210c25c80710f8a 0x3d425e8757095e 0x62a0b5c05b0fe6 0x206448a80a711ea)))))) (q (q (q (q (q (w 0xd1c40342d9916e 0x196636d816a890b 0x11241a9804b177d 0x1b5c1db83b10cc2) (w 0x6dc15c82d90016 0x1fcc0b586590e6a 0x1c43e2848f0836 0x1d5c25788430972)) (q (w 0x2e02d80f5097a 0x4843c486351031 0x1c43e2848f057e 0xb6c39a81b70972) (w 0x210c25e87570016 0x5ae02d80f5095e 0x13cc09b87911031 0xec4075842b0892))) (q (q (w 0x12ec36b894f076e 0x1cd40db816b0fba 0x210c3ab800b05b6 0x106c25784bd0972) (w 0x1c43e280f5091e 0x2436e400b80b6 0x121440c820f022a 0x23d4421841b0862)) (q (w 0x1fcc03887c50572 0x3d6005894280b7 0x219a0b5c14910cd 0x163216dc16b1246) (w 0xf2c31044858ce2 0x13ce2d288928977 0x1ca231aca1d0e3d 0x270c38f46599412)))) (q (q (q (w 0x4dc15688670cbb 0x219a377c00b10ce 0x181c24b46598cb2 0x219c6c3865c916f) (w 0x1974657871c8cbb 0xb6c00586ef10ce 0x41c6cc465d8016 0xa8420d842f01b2)) (q (w 0x1114029816d085e 0x1f9a083c8670836 0x93446f8be30aaa 0x110421387b90e96) (w 0x15a4593424d8bf2 0xc8c1aa87e907aa 0xa86317820f0fc2 0x23ac3a283230e99))) (q (q (w 0xfbc65c45b38b66 0xd540db87ef0306 0x16cc3f087410542 0xab43d742a1841e) (w 0x33b401182a107df 0x14c0b680eb0856 0x4dc03888d1097a 0x83c2d989828543)) (q (w 0x1d022d9c07107de 0x48408a812506e6 0xa8421883ef0b66 0x4dc038841b11a2) (w 0x15a45ad42a1897a 0x29ec3b283230eda 0x296c09b820f063a 0x5b42158ced0056))))) (q (q (q (q (w 0x1d921b9c4bd00a6 0x83c1b984310912 0x12e402981370836 0x5340a8829d094e) (w 0x48439b43738542 0xa840a88d8106e6 0xafc3ae4373897a 0x934150815106e6)) (q (w 0x106c222813700e2 0x93608384bd10ce 0x232c10788eb0ffd 0x289c3d688d10f8e) (w 0x12f412687d10e7e 0x219c09b8445020e 0x3d432e80710836 0x2c32c41078016))) (q (q (w 0x106c6c1424d81ea 0x4dc34d87e68543 0xa3c5df8d9086e7 0x54613e81511b3a) (w 0x1c43dc841b06e6 0x106c222805302da 0x41c126800b10ce 0xbbc216424d81ea)) (q (w 0x22b2177c28b0836 0xca4391872b0ade 0x19041778859063e 0xa8438f80d90216) (w 0x14c18e81fb0db6 0x2c433841b088a 0x7ee00582db020e 0x9b416dc8590859)))) (q (q (q (w 0x346a136c41b063e 0x11fc48042ef84de 0x1cf43d986f9036e 0x6dc0dd86f086e7) (w 0x1c0415c8c1e87df 0xdcc1f787910fc2 0x4dc0b68c5705de 0x1904136815101d6)) (q (w 0x29ac15080f70216 0x5b4038841b1526 0x645a2415180a6 0x8fe00c823e84db) (w 0x7ec43381510889 0x2c20d8107049a 0x7ee2588756820f 0x1cd443381430eed))) (q (q (w 0x1fca126c1070016 0xc8c42688eb13e2 0x4dc10784451032 0x106c4a188671086) (w 0x1f1412682bf0016 0xa860758071020e 0x41c00589f110cd 0xdce09b886685df)) (q (w 0x83c09282a100b5 0x1f1415f83731032 0xbbc4a1884300e2 0x2184083800b049a) (w 0x1fcc1b988eb109a 0x2c20d82bf05de 0x93403881070f8a 0x3d40a8884280b7))))))) (q (q (q (q (q (q (w 0x16c3ee8867088a 0x106c0058107049a 0x16e5fa8d108017 0x33d207ac20504a5) (w 0xba40054107860a 0x2c0388bc482a3 0xa861858d2a849b 0xbbe07881010c95)) (q (w 0xa8600582a11a21 0x3c42158b030511 0x181420d8d110542 0x37434842898016) (w 0x2c0c49d85310bde 0xa8635886050856 0x14f429c802b1761 0x1db2182c72b0a5e))) (q (q (w 0xbbc195837398fe 0x112468882890862 0x2c27787610836 0x93438a87611b0e) (w 0x10c2144c00b09de 0x344402d82ef0616 0x1c7c0a3800b0836 0x19bc18243ef8512)) (q (w 0x1c420d8d110542 0x181430584eb09ce 0x40402d42a18016 0x4dc475800b0542) (w 0x9341f78d870512 0x1cac59b858c8543 0xc14185805a860b 0xa842188d110cf2)))) (q (q (q (w 0x110c00580710836 0x361c144813711d6 0x16e0a8824d07de 0x1814144c42b0c29) (w 0x1c06e8b188543 0xac5b4832e860b 0x5b4182810d0002 0x29cc1b98760860b)) (q (w 0x181415f8449060a 0x139c27586950d52 0x4086430589de 0x12f418280d902aa) (w 0x93420d82a1085a 0x196c302860b09de 0x16c0b68d110cca 0x1e243b242a18016))) (q (q (w 0xafc181876b060b 0xa842188a111b1a 0x2c27784dd0836 0xd42126c05b049a) (w 0xa8619284490096 0x3ac0908a110e6d 0x16c00584ef049a 0x185202dc00b05d2)) (q (w 0x18140aa865f10b2 0x106c222805305d6 0x2fd20aac00b10ce 0x55425383750202) (w 0x36421686050c16 0x2c433841b0862 0x2c20d8ce702ab 0x552126c05b0606))))) (q (q (q (q (w 0x106c2228b8d0772 0xdce02d81558016 0x150c2f780e10435 0xa2444384a719fe) (w 0x18145c6860b0772 0x219c20d844500a6 0x9341b980e18016 0x2a02dc15100b6)) (q (w 0x55410dc05b0ee2 0x936175875e82ab 0x16c4b3834701c1 0x1d7a070c21b02aa) (w 0x16c070815585e6 0x14688405b8016 0x16c20d82a10862 0x2b9421840e18016))) (q (q (w 0x13bc02d828b0836 0xae4182421b8016 0x10c407581091b1a 0x13bc26e805b0836) (w 0x60a070c00b01c2 0xa2607581091b1a 0x13bc26e80e10ed5 0x96c14740e18016)) (q (w 0x18144af85808543 0x1d84070821a860b 0x14a2070c00b09de 0x3843ae421b87fa) (w 0x1c600584ef00e2 0x184c070c537052d 0x16c1f7c42b06e7 0x1854038800b0c0a)))) (q (q (q (w 0x2162038c00b0c0a 0x10b407b810b0c82 0x18141f744898862 0x14c5c683b90912) (w 0x219c444841b088a 0x2e038805b0016 0x2a02dc38f069d 0x1d7a005cafb02a2)) (q (w 0x1e9a038c7750be6 0x157a0a8c77f0be6 0x1cca1c7c56d0d66 0x1c21f7c75501fa) (w 0xb5a244c00b09de 0x794402825301ce 0x8244cb829b10ca 0x14c62aa82ab040a))) (q (q (w 0x22a22a1c00b0be6 0x18b4312455588fa 0x182e00587db0b67 0x19660db8481030d) (w 0x23ac32dca730fa5 0x197632c871d0286 0x5442a1860b0fb9 0x1d44425465f8016)) (q (w 0x199615581f50416 0x217a348c1f5151d 0x19962f9800b0cca 0x1992359c4df0ee9) (w 0x182c53b46ef89a6 0x134c24486ef0fba 0x182e17587748913 0xbac03846ef8016)))))) (q (q (q (q (q (w 0x15b445640718016 0x1dc64a187d08ea3 0x1e26200831106c9 0xd1453988171136) (w 0x26c155820b1096 0x110409b87f702ba 0x25bc40b47918a16 0x1f7c3c8820f10cb)) (q (w 0x13fc27c80fd097a 0x17cc42f875507de 0x1994075800b0836 0x1d544d78840841f) (w 0x2c2a1820f0be6 0x1d4432d420f81d6 0x1f6c20d8137177a 0x106c32e87cb0016))) (q (q (w 0x1f2c00587db01d6 0x197c31685550ebe 0x1f7400587db01d6 0x1224038820f0ee2) (w 0x36922a1c00b02a2 0x120425e86030ae6 0x347c39f87db0c5a 0x83c3ee85430ee2)) (q (w 0x2c0a8848900e2 0x546257891e80e3 0x2012107c4ef0ee9 0x14c408c812b13b6) (w 0x2a1a244c00b0f4e 0x28443aa453189a6 0x17cc03884890016 0x150e31685548913)))) (q (q (q (w 0x313a32ec4890499 0x137c4a1465f8906 0x1f2c2a187d10ccb 0x19743ee875f1496) (w 0x2c24487db00e2 0xaec15987da80e3 0x212a038c00b00e2 0xbcc3ba448994e6)) (q (w 0x1374433465d8fe2 0x1e4626287de8ea3 0x219e1ff84090fbd 0x2652443cc7d1095) (w 0x232e2c88a550606 0x13fc27c84cd0fbd 0x24060058ad491bf 0x1fc2491c0eb19d1))) (q (q (w 0x2c480c0711202 0x12bc5ec8774935f 0x276e0058841136f 0x216a4f8c3ef1445) (w 0x104c2964a0991f6 0x28762d38a469423 0x15cc513c6310c05 0x26564ca89f2948f)) (q (w 0x292e09089970535 0xdb2535c64119dd 0x2e1c1bb83c30636 0x26be2f989ae94ef) (w 0x25ba10bc21718d5 0x3f44714aad895e 0x2c66179877291c7 0x16625a2cbd90e29))))) (q (q (q (q (w 0x2ca43e945998b2e 0x5543ee4bb192ce 0x15b4301862d02ab 0x291c3ec85911762) (w 0x2c3ed87d10902 0x2efe2578c129763 0x1c43e3871d1762 0x196a5d8c9af0f96)) (q (w 0x5543e34c1f8ada 0x313e2ce8cb29863 0x30c232dc65b0f95 0x34a618c9af00e2) (w 0x16442e683d500c2 0x9e439f86fb0372 0x8ec4d787d111c6 0x2ee42de87d90b4a))) (q (q (w 0x307c63e87d30ef2 0x1c43e38bb10292 0x18b420d87cb12ce 0x26bc3ed87d11862) (w 0x133400e4c578016 0x134c0b54c6b898a 0xf543c28c6b0a52 0x1bec2e681b9012e)) (q (w 0x1f1c47182790e7e 0x1f6c3e8862d00e2 0x16942c8800b135e 0x2ee453a85bd0fb2) (w 0x18b462b865b0ef2 0x2ec40a48c1f1862 0x1f2c4b380710f8e 0x1f4420d800b0fb6)))) (q (q (q (w 0x1f2c20d8aad135e 0x150c0aa416b935e 0xd14034823a82ab 0xbec1b683690786) (w 0x15dc20d8441085a 0x17322dec00b0fb6 0x10b417d836d07aa 0x16442de8beb0b4a)) (q (w 0x18ac3ec84af0836 0x1f6c2bb86030fba 0x5543e881510016 0x2c3ed88c1014e) (w 0xd1c4d780710f8e 0x5543ed415182d6 0x26bc3e3816b0016 0x30f43e8415580e2))) (q (q (w 0x5ae4d7841b02aa 0x1efc3e987791b49 0x4040b5830906ea 0x144441884db01e2) (w 0x2c3ed841b17f6 0x1f443a887dd095e 0x54438e814902aa 0x5464d780710f8e)) (q (w 0x24020aacad50fe1 0x54600581510582 0x1f720b5c0270861 0x21fc3e345bd849a) (w 0x544038c0710cb7 0x1d462408a4682a3 0x1dca460c1430ee9 0x13343c848e38286)))))))) (q (q (q (q (q (q (q (w 0x13e427f87de8f23 0x26be24188a89203 0x5d45d8c0810df5 0xa3429e4c1f8372) (w 0x14bc618c5ef0862 0x30f618181510836 0x18bc62bc60b10bd 0xdcc55a4c918016)) (q (w 0xb9c3f843738206 0x62c3fb81549973 0x226405381b7122a 0x1cca664c8170a16) (w 0x295466485e710e6 0x54454987551196 0x2c42d800b0836 0x185c215829090e7))) (q (q (w 0x9f42c88bcd1993 0x2c0a888d519cf 0x262e4c5861291ab 0x1ccc676c1510206) (w 0x21cc2c8800b11aa 0x23560058c9110b6 0x2174648c2eb0ee5 0x2b1a67fca5519eb)) (q (w 0x245416c88f50606 0x2a4c3ab81b719ce 0x120467f860510ba 0xb6628581510836) (w 0x544070c0e11569 0x32c442e86050c26 0x544318862d0516 0x33fe6bc8d7a958f)))) (q (q (q (w 0x29543028ced0e69 0x18b416c8ac70b22 0x21d43f742d98c62 0x1fca688c731158f) (w 0xb146888afd19ce 0x18b40a882d90576 0xf0c1a242d98c62 0x2352688c36906da)) (q (w 0x6dc3ab42d985b2 0x2356075810913fe 0x74417d8c8d1a21 0x14bc0538b1b0a72) (w 0x34ae20d8c68991b 0x1dd2115c22b055d 0xe3a6b3c10319d2 0xbac3b2438f8416))) (q (q (w 0x12bc6b48c649adf 0xb644ed4d6984fa 0x3606175876a93b7 0x22243bb4d839086) (w 0x18ac6c184af17b2 0x31fc64688389b0f 0x232c406889b0aee 0x5b4162800b0882)) (q (w 0x1dca646c83f0b22 0x36262578bd911f6 0x20fa646cd87191a 0x32346c487e719ce) (w 0x5444ed82d91b0e 0x17bc299828e991b 0x1f9c421827d0c0a 0x164467645338836))))) (q (q (q (q (w 0x276c6c1862b107e 0x323416c872905b2 0x33b647d873085b3 0x242e0a8898f1215) (w 0xb626c3cd690e3d 0xb664ed8c8d1216 0x24c2485ca3b05f1 0x112a498c3eb0646)) (q (w 0x15324edc4df063a 0x36261a88c8d809a 0x11126c5c41b0ff5 0x362c325837509da) (w 0xc8c20d84b9094e 0xd926c5c10b01ee 0x129c3314d91879a 0x14d42184d998972))) (q (q (w 0x367630785388a6b 0x2c20d8a9d0911 0x26c15c8873026e 0xd12244c00b0fee) (w 0x2a742ba8759171e 0x1104244881710e6 0xae4377885f1082 0x1ccc3fb809b02ba)) (q (w 0x2c399869b0016 0x2c4db800b02aa 0x12260a8800b1ace 0x1d4234dc4070a59) (w 0x277c6b746ef858a 0x35323a8c1511242 0x15543a88735100e 0x1bbc16c81510576)))) (q (q (q (w 0xba44e447518912 0x1d4454ec9e510e7 0x14bc6ce8c3c8ea3 0x1c8c39583031826) (w 0xb6415d85550ef2 0x204a61ec4890dde 0x544081881393be 0x36ae16c82bb0aaa)) (q (w 0x1c7a6d6cce90ec1 0x1bbc61e8daf9222 0x12223a8c7510912 0x40c6d64c3d9b56) (w 0x54461e8dab983a 0x1c8a3a8c751187b 0x1bb26d6c7311196 0x4dc0ac809b18fa))) (q (q (w 0x25ba6d8c187031a 0x1d346c5c41b1b16 0x142c6d881b71b1a 0x36c60a8810901d6) (w 0x6dc48a81590da9 0x2f3c6d887450cb2 0x36b424086030ada 0xaec2aa80eb0212)) (q (w 0x2f3e16c848902a2 0x36b60ac815d0da9 0x24546d6822b0315 0x353c5498745036e) (w 0x155420d84810c06 0x2984391422b8576 0x155420d8bcf0456 0xb6424481510576)))))) (q (q (q (q (q (w 0x4dc32c422b8ea2 0x3ac424875318fa 0x20525e7c8cb0212 0xb145e787e119ce) (w 0xb9c4554bcf82a2 0x15b45e78d4f0fc2 0xb1424085550c06 0x122416c82190016)) (q (w 0x54467387309157 0x1d4411588ab0e3e 0xe3c53a823a8457 0x1d462b682bb0416) (w 0x1fbc455c2e70ee5 0x270e0a489c2979f 0x20e2115cc3d0455 0x36746184c3d98ca))) (q (q (w 0x1d4461e8c130a5e 0x106c22083470606 0x1d92618c48902a2 0x2d1261ec4af17b2) (w 0x226c2578c3d135e 0x15cc301800b1862 0x2d1616c84890576 0x10c2556caad1071)) (q (w 0xc0c20d876b1b16 0x24d426f87729863 0x2ab40a88c311262 0x30f440649318836) (w 0x122422087511262 0x199438a4931968a 0xd1c45489af1136 0xaec16c800b1262)))) (q (q (q (w 0x1daa454c22b0912 0x24d6081893199d2 0x22a40a88aad931e 0x304414448a98456) (w 0xc8c17381370862 0x20e4162830318fa 0x106c394880d0fce 0x35a43f0428982a2)) (q (w 0x5441448b4588aa 0xb144d742898912 0x26bc6c38728935f 0x122416c8289135f) (w 0x232c41f428982a2 0x54440685330ef2 0xa244d78151168a 0xa260a8848905b2))) (q (q (w 0xb664c788750fcd 0x22a411581510512 0xa263bc87f28457 0xd7411d44898fd2) (w 0x33621aec20b115a 0x3312299c32b0652 0x19c410041fd83fa 0xd042b148a9854a)) (q (w 0x2d161708682935f 0x27a2618c025052d 0x120429549e984fa 0x35a60848756987b) (w 0x1f443ec88bd0f95 0x362e032855e9b0f 0x1e2e3c580a711c1 0x7400980190da9))))) (q (q (q (q (w 0x6660cc849c91c3 0xa4a6cec109052d 0xb9451e42938502 0x222c3b54dad8c3a) (w 0xc8c445875c9b63 0xf7c28a4db38f76 0x215417487609b6b 0x36e642a87609b6f)) (q (w 0x14b26ddc27f0cc5 0x1cda6dec481036e 0x16a43314dbf9116 0x74e0e9828e9b83) (w 0x2b6a4d4c11f1351 0x48c62c4adb807e 0x32a62328ca898b3 0x240a6e1c50108b5))) (q (q (w 0xacc4754dc588c6 0x34562318d149b8f 0x32aa32fc2c50cbd 0x15bc1ae4cab8842) (w 0x16662c1859886bb 0x80a6e0c5851b81 0x2cbc4b64203864a 0x3726241860292db)) (q (w 0x8aa6e5c72d0455 0xaec38f4dcd90ae 0xb143be4dcf858a 0x163c62d85d68efb) (w 0x4a2ebcb1b05f6 0x2ea6e8c40107ee 0x2540c240bb89fe 0x375608487409ba7)))) (q (q (q (w 0x375e3a281090f95 0x13e43fc801d1905 0x24a26ecc4ff1907 0x2d443d5492994ce) (w 0x34f40b84a67839e 0x376e2f886d896a3 0x5c26eeca0110bd 0x7843d84ddf827a)) (q (w 0x111a6f0cd17052e 0x17c44124de3828e 0x379e020843e9bcb 0x22b20ebc1d705a1) (w 0xb462b6838f00ce 0x15721c7c5f10fc5 0x179430e85a51a1a 0x233a456c4dd1252))) (q (q (w 0x233e0f08c01060e 0x20042108c930d69 0xe6c18b4929888e 0x3436013853c9927) (w 0x1c8a6f4c27f0521 0x1e726f5c731127e 0xdb252bc44b14ae 0x46c3c24ded881e)) (q (w 0x37c608d88049bdf 0x54c15280550895 0x37d617d87a09be7 0x1e7440083b91671) (w 0x1cc0ba43b98896 0x2ce631f8d748f3b 0x1e726bac38d06a1 0x9c468d479d828e))))))) (q (q (q (q (q (q (w 0x37e60cb801c9bef 0x111a6fdc1690561 0x37fe2738dfd8842 0x380631d8655021d) (w 0x53e320814f1001 0x1be2689c4231a25 0x381613b8e0384f2 0x23ae15c815911d5)) (q (w 0x381e08b81270e85 0x38261cd83c70031 0xa5a484c2eb1211 0x2c323c6c7a10f1a) (w 0xa92586c2970502 0x2c6a0fcc27d03f2 0x20440b4e0b83a2 0x10841ba4e0d8e1e))) (q (q (w 0x384607d81769c1f 0x205a709c4f91621 0x3ec4a74e159902 0x386604089609c2f) (w 0x386e3b18ce90e41 0x286a619c56f1865 0x4c270ec14914b2 0x134c2254e1f81ca)) (q (w 0x14aa70ec1491c3a 0xdc43234e2189fe 0x9fc140802d16aa 0x244c3d082970bda) (w 0x145a58bc1d9162e 0x2c9225ac3e1096a 0xc3c66b4e238a5e 0x389e4b087729c4b)))) (q (q (q (w 0x3802714cbd90eb9 0x9c45a24d139a26 0x20040a5814e9c57 0x244c58687a08297) (w 0x1e45fa414f83b2 0x2c3603c89d49003 0x38b62d483291125 0x176a597cb2f10ad)) (q (w 0x16bc30e4e2f8b4a 0x38c6091843e8b5f 0x129626a84a50a21 0x3802467c105119d) (w 0x1fd40c44e338056 0xc7c4944e35887e 0x73c66786f69253 0x6c0088017039a))) (q (q (w 0x305e23c8c16999f 0x21121f4c14d07d1 0x1fb271bc58518ba 0x2e922c1c5830b0a) (w 0x1fb671b8c5d0d2a 0x1c2a5d2c2e10cf5 0xc8c2a98e010846 0x38761918e1c8e17)) (q (w 0x38de07f80ef0c95 0x343271cc6ad0ced 0x14fa686c9d503c2 0x2d4229fc025004e) (w 0x30c40bb4b5181f6 0x38ee19188cc9863 0xd8a718c4791c61 0x29b271ec36d00ba))))) (q (q (q (q (w 0xfa45cf4e3f89a6 0xb845a2867f0c8e 0x377e0778dde9c83 0x2d9a50aca150561) (w 0xcac2254b6780f6 0x108c6454e43828e 0xc8c6208d5a9917 0xdf60dc837c9ab7)) (q (w 0x39160a3832b1435 0x391e50d82a30a9d 0x19dc31f8ae11389 0xb9c3b64e498ce2) (w 0xd02726c7e91c97 0x393e2ac855b00d2 0x191a494c9290895 0x34ca4e2cae1138a))) (q (q (w 0x3647004d338416 0x320664087749ca3 0xc2729c2e90f5d 0xc1c08280ab00ee) (w 0x584626403183c2 0x13f42328452989b 0x14a60dc85289cab 0x395e19b856f0abd)) (q (w 0x160e42783eb0b05 0x189272cc46f08b1 0x35241544e5b89fa 0x397e04e87d69cbb) (w 0x161e2c385850a8d 0x114a730c4fd0b65 0x5846284e6388ba 0x3996175876e98a3)))) (q (q (q (w 0x1194733c33308a5 0x39ae09b81729cd3 0x1562736c91d085d 0x138c2894e6f8ad6) (w 0x21642558e009ce3 0xac2739c6410d6a 0x17a42224e7582c2 0x206a73bcba30762)) (q (w 0x2cac40f82af0d22 0x1b6440488eb02b2 0xaec04d80a7011e 0x2cae2b98bd691d7) (w 0x206a5ebc4b711f5 0x2f5c40e8e61151e 0x31643a38809103e 0x62415781f50412))) (q (q (w 0xaec595882511d6 0x9e43814e798f52 0x1d9a669c2b919a6 0x1d9a73dc3eb17da) (w 0x39ec40e4e7d89be 0x5b465d84811cff 0x6340db8e7e9d03 0x5840ae881b18b2)) (q (w 0xae474088eb19a6 0x2fa45618a1a91d7 0x1ed43a8881f0646 0x206c404862d04ee) (w 0x24360b6829d121a 0x16dc2278a3b0681 0x334e2ad855f055e 0x3fc0fb8abb0549)))))) (q (q (q (q (q (w 0xd0a0fbc27d01de 0x42455a4e7f984e 0x3a0e04089ac9d03 0xd4a742c4130379) (w 0x35c25bcc17516f2 0xa44025807b04fa 0xac26b8c17102ee 0xc0c5944e8780d2)) (q (w 0x39a627d8e689d13 0xbb417b8b4d1665 0x6400e801316fa 0x42458942ed88ca) (w 0x1b443758785003e 0x3062589c15b02be 0x59c4584c1989f6 0x3a3600681669d17))) (q (q (w 0x18941e385d30829 0x58c17b44158c52 0x8c0b84e8f82ca 0x2c0c33f4e9182ea) (w 0x2c8274acb1d1d27 0x2ed40b881770096 0x1bec05187ca9d2f 0x3a6e25183749d33)) (q (w 0x10bc0258027155d 0x3a760b881770866 0x5d4026804f0a99 0x58c0744e9f966e) (w 0x3a8e17c84529d43 0x1b62752c2eb0ec5 0x3aa62578ea78bea 0x22ce2b48bab1165)))) (q (q (q (w 0x1ed25d5c2eb0ecd 0x1de4412827718fe 0x1d9c17582bd1052 0x39640d482ae9d57) (w 0x3abe2408a629d5b 0x2074438c32310e1 0x5b42fc8481112e 0x58440d8767026e)) (q (w 0x245a758ceab103e 0x24540c687b5012a 0x1d1c62c81590db2 0x245615e8eb102ba) (w 0x18ac3018be914a1 0x207426f82eb1052 0x1d1c7588915036e 0x171c755881f057a))) (q (q (w 0x24563b381611036 0x29f248bc4df152d 0x18ac0ae878f1656 0x245c40e4a7d857a) (w 0x58440d8a7d0902 0x20a248ac9150ece 0x24563b3891505d6 0xab253ecbab1051)) (q (w 0x245648a8c59857a 0x180a758c2bd1485 0x1d1a759c2bd13a6 0x15dc40488eb17ae) (w 0x23ae48a88251d66 0xbac41485431cf1 0x23ae15e88eb103a 0x39e630486070b31))))) (q (q (q (q (w 0x245441288eb1399 0x39ec65d48eb8ece 0x17e444b8915104a 0x23ac240881d02da) (w 0x23ae299844a912f 0x208421185110966 0x111c5fd84df0042 0x3aac40f813709be)) (q (w 0x1b643b381611036 0x273644b815902ba 0x9dc41485430f69 0x24344144cbb85d6) (w 0x273440e8cbb05d6 0x225c09b81610ece 0x225e15e8915104a 0xc8c50d8ac30895))) (q (q (w 0x225c3928a330c5a 0x188c2da8936921b 0x207c3a887b50c5a 0x24362208347121a) (w 0xaec5958e7b1049 0xd1c243881d0f6a 0x1d9a243c8970882 0x121c48ac08512c2)) (q (w 0x121e44b8725121a 0x243644b89150e49 0xc8c3b38143142d 0x121c41488970e4a) (w 0x27362208750890f 0x1ed44e68487103d 0x291a243c347121a 0x73c2af490d88ce)))) (q (q (q (w 0x2bba4e6c793066e 0xe2250bc5030a02 0x15c46e44ac3898a 0x372613b87a49977) (w 0x1b4273dc62b1975 0x244c3684eab84ee 0x5c008801b1656 0x3ad6173875a9d67)) (q (w 0x1dec667c279199d 0x9f475987a504ee 0x17cc3c288f30dd6 0x5c008801b08de) (w 0x3ace173876291e7 0x23cc15e8eb78dd6 0x23ce00b80110036 0x6c4798ea50f55))) (q (q (w 0x152a479c0170022 0x4400d86eb057a 0x152e3d582e9002e 0x1b4275ccb9310c1) (w 0x1e3c181822b0f42 0x1e7c73d85f10daa 0x6c00880170f0a 0x5c48387849d77)) (q (w 0x1b44375801b0022 0x152c75d82c5057a 0x5c2f988f30f26 0x152e3d3801b0022) (w 0x3702479c7191b92 0xb146674ebb8c0e 0x152c3d288f30ef6 0x1b422a5c7a70e32))))))))) (q (q (q (q (q (q (q (q (w 0x3ad437548f39b92 0x2b0a6e4ce75199f 0x17d43bf4ac3899a 0x3ad6175875a9ceb) (w 0x5c00d86290db9 0x123c2224ebd8022 0xe4c02d4ebf8842 0x3b06212866280b7)) (q (w 0xf2475e4ec38f3e 0x3ad43cd81cf0ac6 0x5c3cd81cf135e 0x37260e78dc8935f) (w 0x6c00b8011135e 0x13c644f84f0935f 0x3b0a44fc3eb1395 0x164452a8d3f0c0e))) (q (q (w 0x1e944e583e307b2 0x1eaa761c5a50b6a 0x26bc7618ec59d6a 0x5c008801b0daa) (w 0x15bc47949af8f36 0x4400d88f38ace 0x311c3bd4ec3802e 0x173417d827707aa)) (q (w 0x313a623c5911686 0x2e341728613072e 0x1b8c53386051112 0x2c36c8479188e) (w 0x4400d8ec3139a 0x26bc3cd879f002e 0x446e486e8988f 0x311a627c0170036)))) (q (q (q (w 0x127c30b4c478b4a 0x23cc2ad4dc9887e 0x73c3cd89af188e 0x1e6e00b80110036) (w 0x29543bd85750dc5 0xa4414b85e703b2 0x6c07581290f0a 0x39d2479c0170022)) (q (w 0x1b8c2ba86d103b2 0xbec2978a550a7a 0x6c30a849f087e 0x26be23c80170022) (w 0x16445e68a490c2d 0x1dec2ba87a51493 0x179c2fa87851226 0x1b6423c88f3135e))) (q (q (w 0x4400d879b0016 0x244c3c248f3802e 0x1b4430a85e70bea 0x344421f80a7093e) (w 0x1e6c2a084790882 0x26be008801b002e 0x244c3bd80a7046d 0x7340e785f50f0a)) (q (w 0x311e00b80110036 0x1dec37582b90f15 0x4400d81d904fa 0x311c73a878b802e) (w 0x14bc4d782fb0a7a 0x26be47983470f36 0x26be4d7800b0f1d 0x1e14148878b052d))))) (q (q (q (q (w 0x26bc075800b13fa 0x5c008801b11e6 0x8dc3bd478b868e 0xf541a9806b043e) (w 0x1b8c0e781cd0bb6 0x1694191858f0b22 0x6c00b8c5d151e 0xfa46bd41cd8022)) (q (w 0x198c35a867703aa 0x29cc22283bd0d62 0x14ec18385e50c0e 0x73459486131a7e) (w 0x1e7c2978c5d172e 0x16043f641cd8646 0x184c75f859d0d62 0x2e5c2a0879f0c2a))) (q (q (w 0x7561918e770a5e 0x150430286070fd9 0x2e5c1918e7703aa 0x34fc34141d58a5e) (w 0x3cc29b81df0c8e 0xd3c013870b120a 0x1342fa87851bc2 0x15e42e381d506a6)) (q (w 0xc8c0e685410bf2 0x2a3c005879f0db2 0x1c643cd878b0daa 0x152c00b80110036) (w 0x1124211863e843f 0x87c6438cc70ce2 0x1342fa87851bc2 0x7541a9834f004e)))) (q (q (q (w 0x15f42bc82190b8e 0x1b640e6852f151e 0x1e2c36a83230016 0x5c008801b0f3e) (w 0x1c643cd85410bf2 0x2f7422c41cd8a96 0x75623181611b8a 0x87e17d85371b91)) (q (w 0xfa65d18321069d 0x6c00b8011199d 0x140428183888a97 0x1c640e68c4e8af3) (w 0x61c12882c8839b 0xe0e07b838284a3 0x398a385c41f085d 0xd0c22d47198686))) (q (q (w 0x1e6e4cc842e8f17 0x134c2d2861b1d79 0x186e49f83eb1396 0x21a2479c10312ed) (w 0x151a17ec2fd0b2e 0xc324d7c549173a 0x12bc25986850d4a 0x9c401686171a7e)) (q (w 0x164430d879f1686 0x1e7e2518b848d4b 0x5c00d80111d55 0x4ec15886ea93fb) (w 0x12c29f827919a2 0x73c0b88177026e 0x443528591039a 0x86430d80170036)))))) (q (q (q (q (q (w 0x132c21f413b93fa 0x186e27e8a6e8a7f 0x1a961c084f70e31 0x1c66402800b1d4d) (w 0x27f625e89991445 0x9e413b802719a1 0x2b3c0b88177027e 0x185c181842b0eb6)) (q (w 0x1baa511c5911686 0x1d6c17381711a7a 0x17d4511878e8eb7 0x37ec2a54a23839a) (w 0x7340b6801b039e 0x378a2a5c0170882 0x1304323842109ce 0x3fc08180fb01de))) (q (q (w 0x130c1c446c78d8e 0x6c3ad4b858992 0x1d6e0e780170022 0x1e143c781cd0206) (w 0x5c00d80111446 0x1494207890e973b 0x3ec39d84cb0372 0x9e43ad86f701d6)) (q (w 0x4ec3cb845d09fa 0x93c12282dd039a 0x1e142a586e9173a 0x6c00880171446) (w 0x119c229413b9d8a 0x34cc6b586ec848b 0x1e143658e2b0dd6 0x191c04286d10206)))) (q (q (q (w 0x3c4080817500e6 0x1b54650813702e2 0x3a8c23487211caa 0xbe427e8e630db2) (w 0x24fc36a424f8276 0x116c22c84d308be 0x1b622a5c13b05f2 0x116c2a584d31286)) (q (w 0xdfc1278cd705f2 0x152e09d838506f2 0x1184390898f0db1 0x2b345bf473b88de) (w 0x1d8c3adc2e30d0a 0x335c3658ea904e2 0x93c1c2837906fe 0x243e2fa86d90276))) (q (q (w 0x127c511c9bd087d 0x1b6409d82f70a22 0x4dc0b08721131e 0xbe4229845909a6) (w 0xde41bf824f19ae 0x243c3c2813b070a 0x152c226862496ff 0x335c5bf873b0c72)) (q (w 0xe141bc837f049e 0x243c3c285c70276 0xba436e424f9d6e 0xbf625c82fc8a97) (w 0x93c39dcea50db9 0x11a42728cd6849f 0xe1422d8ea311e2 0x11041bc837f05f2))))) (q (q (q (q (w 0x3c4080864691e3 0x156413385c2921f 0x13f412242678abe 0x3a7c09e8cd0848b) (w 0x170e297817702e2 0x9cc5bfc4db0cc5 0x2f6c1c385150946 0x128c5bf427387e2)) (q (w 0xfc628b85150966 0x322466880ef0b85 0x14bc5948e9f1a1a 0xf541f3886d0dda) (w 0x1bdc05282f905ee 0x2d5c2c88d3f04e6 0xe1447086cb049e 0x1b4409d837906fe))) (q (q (w 0x10941f8427384ee 0x164469f86cb04e6 0xde41bf824f16ae 0x3612139c13b070a) (w 0x21b64af85c383be 0x11e466b82730e41 0xdfc1c288e108e2 0x9ce213813b06f2)) (q (w 0x10fc470c0eb1b41 0x9ce09d82f704e6 0x9cc5bfc49f11f5 0x2d5c365822a84e7) (w 0xe1412786d9173b 0x1b4409d837f06f2 0x1b62139c27304ee 0x311e4028bdd8016)))) (q (q (q (w 0x93c5ab85f30e31 0x4ec1c2837906fe 0x2e72139c2730f0a 0xe141bc837f049e) (w 0x1c666ed8eab0276 0x132c00f80fb13a1 0x383c2544b9d893e 0x173410083e307b2)) (q (w 0x158c2bf85a50432 0x1b2c2e386ed0abe 0x17d43c2834705f2 0x9cc00586d90b22) (w 0x93c5ab8719100a 0x4ec1c2837906fe 0x2d9c5d044a983ea 0x19cc25483231882))) (q (q (w 0x9f4152867f0d0a 0x1c8443686cb0292 0x17d43c285911a7e 0x2d5c139800b0db2) (w 0xe141bc837f049e 0x12a638c88050276 0x356c6e085d91c85 0x31742978b6705fe)) (q (w 0x34fc1918d511652 0x82c2bf4ba18b22 0x184a2b1c5630ab2 0xf8c1ec86630c0e) (w 0x1bb42b185a50b9a 0x34fc25486eb1742 0x17d43c2859110da 0xbe436585c70e42))))))) (q (q (q (q (q (q (w 0x2d5c00586d9068e 0xe141bc837f049e 0x9cc38c88050276 0x12a624f861487c7) (w 0xfc229fc4750a7d 0x335c1f5853b03be 0x178c365843f08ea 0x1e1452a860f0c12)) (q (w 0xf8c47d849f0bea 0x2014139800b0db2 0xdfc1278b570e32 0x4ec17b838506f2) (w 0x179c2fa8785185a 0x201400586d914aa 0xde41278b570e32 0x9ce09d838506fe))) (q (q (w 0x309a004c2b90011 0x13dc61343e389f6 0x158e2f2844887e3 0x5160ba814502ed) (w 0x25ba2bfc5990c25 0x1ba2307c6110bca 0x1ba208ac115024a 0x2f2a5d0c15902ba)) (q (w 0x22c3744c2d897a 0x3bc31f4c4f812a 0x88412b8d40990f 0x14bc00182d30ffa) (w 0x3742f78d61092a 0x14bc0ba817101de 0x2df400987188007 0x13e42008c53003a)))) (q (q (q (w 0x18b429387950a5a 0xcd45c440dd88fa 0x264414a42d38ad6 0x12564c88912852b) (w 0x1c6603d80731ab5 0x145a046c08d11cd 0x239e1f087fd8966 0x366a5becbd90eed)) (q (w 0x1146f34c53893e 0x328648287f29913 0x231a667c4db0895 0x314c6444d3381f6) (w 0x11d46a0c1d11a7b 0x15641e784529ab7 0x1cc0288174879f 0x2bd60b18af49ac3))) (q (q (w 0x4a6bdcd8b0425 0x34f26c2c4cf098e 0x7c43ee81d1089e 0x113e22087c50222) (w 0x114c64484d31889 0x34f65788818988b 0x7c42278c4508be 0x4dc3e284410222)) (q (w 0x17d46cd87dc889f 0x323c6448c45893e 0x744227873508c6 0x362e19e8a28889f) (w 0x322426484c30025 0x376e2fa81f09b93 0x210c22e8d8b1b92 0x2a9c42e444f889e))))) (q (q (q (q (w 0xf2c2be82610bb6 0x39a43ee81ed0786 0x372427d85f508a6 0x1f142fc845d1bb6) (w 0x314c3ee43c3889e 0x44439a444f83a2 0x117c69e87348afb 0x17d42278c8908c6)) (q (w 0x7c2227c7c5026e 0x210c2278c8f0afa 0x7c63e284410786 0x22c41e1cb691099) (w 0x15f66ed8828889f 0x322422c8cc308ad 0x2a5c3ab4c5388c6 0x330e269849b0356))) (q (q (w 0x141c1e883c5019d 0x134c5e087111986 0xf340614cc38a16 0xf541f68711019e) (w 0x330c22d831d12c6 0x350422f8819086a 0x90c12e8c530e6a 0x1042fa87dd03da)) (q (w 0x142c2be800d006e 0x37740f881ef0f8a 0x329c6e441ed9052 0x7b44218ddb08ba) (w 0x7b64148ddd03e2 0xac20f8c4f708ad 0xd0c65083cd8416 0x10d419f83c2886b)))) (q (q (q (w 0x1f741e48b6f061e 0x7442fa845908ae 0x113a21ac1f105f6 0x115a227c2fb03a2) (w 0xc5c1bb837b0a0e 0x10d60228435089e 0x113e0d58d330ead 0x3a3c3f981d1033e)) (q (w 0x11464787350f56 0x126c61386dc833f 0x97c0cf844f01ce 0x1f740f9824704ba) (w 0x1cd40e885f5087a 0x1eac74787f3191e 0x27920cfc435008a 0x1b7221ac7ab1d1e))) (q (q (w 0x358419f8cbf01ae 0x5045a4845b1d22 0x14bc42687770a0e 0x8640e8853d0bd6) (w 0x113e39a804505f6 0x113c3f983cd0785 0xc5c1bb837b086a 0x118c22f845d1032)) (q (w 0x11417d81d1033e 0x34cc1e687f2833f 0x46c3ee87350eae 0xcfc36e811d022e) (w 0x1140e887ab08b2 0x7441e1819f0872 0x47641481ed05f6 0x323c39a89bd033d)))))) (q (q (q (q (q (w 0x20a4022811d026e 0x3ac14b411d83da 0xf362fa87dc833f 0x67e41481d1033e) (w 0x7440cf8c45087d 0x1a6a08ec829023a 0x19e457644358992 0xd2c28b851518be)) (q (w 0x145221ccb25069a 0x153435a834909b2 0x3645628cc70c82 0xc1c21c817702ea) (w 0x2c6c5928e9f05fe 0x215c42683c30a5e 0xd244ee8b788873 0x22cc42e43498696))) (q (q (w 0x17e41a983d507d6 0xa5c3ee434b9086 0x10e409b816f1b8e 0x7442208219053a) (w 0x118c39a845f1032 0x47422e884303da 0x1bfc147416f9052 0x5c42fa87dd01de)) (q (w 0x163c1a5807302de 0x86414e843910ae 0xd2418381d10882 0x117c40c845d1086) (w 0x7b408e84630e6a 0x371a0b7c8291bba 0x14f21a4c1e915ea 0xa3c2f5853b02de)))) (q (q (q (w 0xa7421c83490fba 0x1cd410c844103a2 0x210c22f881908c6 0x20a40f6811d08ba) (w 0x1cc4dd411d93ca 0x366c576861282df 0x3fc22487bf076e 0x179c2f68281110a)) (q (w 0x1f720f6c28f052e 0x17d40e88349920a 0x327428a434b9052 0x51c555827a8873) (w 0x1a0c33d86470d12 0x9fc14b80ff089f 0x74442b83cd0502 0xa1c31d457d906e))) (q (q (w 0x2c54186869d0c8a 0x47441b837110ae 0x5d2143c5ed03a2 0x21433e813d827a) (w 0x14f41a58857050e 0x47441b8b170bd6 0x16742cd857d03a2 0x184c08e88290b22)) (q (w 0xa3c1e642878bce 0x20a40e882870697 0x14441d883f2850f 0xca422243cd8a2e) (w 0x12ac34186630732 0x18544268259072e 0x179c2f68c7f0c26 0x1ddc171834b10ae))))) (q (q (q (q (w 0x1cd40e887f30572 0x47441b8829050e 0x28c06a434b93c6 0x7bc13a87110376) (w 0xfce32187c5081a 0x145c26d83911611 0x9d43038617152e 0xfcc42184b70c2a)) (q (w 0x171c3e28857068e 0xec433143f38c86 0x12d42528a971606 0x1112252c4b70a2e) (w 0xe441fa83af0762 0xd4c0f78ab8896b 0x12d45cb8663063e 0x178c3038b550d86))) (q (q (w 0x18544cc8b030c2e 0x9d4388826b10ae 0x97c56d41ef8f8a 0x17d41a48202896b) (w 0x354035822306a2 0x12ac21f82fb096a 0x104c0f7849f097e 0x129442184750376)) (q (w 0x9d41358711033e 0x190c2e383f31032 0x215c0d0834b0f8a 0x20dc143873503a2) (w 0x14420cfc829023a 0xdc6ed41ef993a 0x9d43e240378142 0x241415587f28407)))) (q (q (q (w 0x10e21a4c5f50fba 0xfce421834b87da 0x80c11682270691 0xde0e880370e22) (w 0x6143ee890511e9 0x210c23a81b70bea 0x3282101c1230696 0x6ac0738c170572)) (q (w 0x1f740f9825d04be 0x6ae09181d10bea 0x127c26581ef1085 0x80c40c81ab03df) (w 0x1ea20d5c03703a2 0xf0c17387f311ea 0x89e65087dc8407 0x38c417d82030eed))) (q (q (w 0x1aec15f82268407 0x48c23a81b7031a 0x7bc101881907e6 0xdc0e881ab0dba) (w 0x9bc16f82968357 0x1f74147827f0502 0x215c0d5802103d2 0x474143873503a2)) (q (w 0x6ae0cf87571052 0x380464e8ccd16b1 0x9fc1408297167e 0xa3c48285e70bda) (w 0x7a43ee8d5b1086 0x20dc0e888570042 0xa1c39a8829023a 0xae40c141ef833e)))))))) (q (q (q (q (q (q (q (w 0x7bc4f187f311ea 0x48c0d58711036a 0x1cd40cf8757006e 0xb220d5c829050e) (w 0x61421f87f50bea 0x1eac23a84cb031a 0xad44f241ef8246 0x278c47a41eb83d6)) (q (w 0x80c0f581828407 0xa6416e41eb8246 0x69c0d682d504ba 0x48c101818303d6) (w 0x7ac24f8b7c83d7 0x7ae41b81ef1086 0x6d40f7c2750e21 0x9742fa82dc8407))) (q (q (w 0x127c0d381ad05aa 0x89e01e877717b2 0x210c23a84cb1911 0x1f1410181eb044e) (w 0x1d5c09180370356 0xa1c39a85f9033e 0x3774414811d106e 0x69c4fc81ac806f)) (q (w 0xff43188522823b 0x69e19b8b32833f 0x2c9a0d5c1230a7d 0x1af435a41eb8c5e) (w 0x145c25783e107ae 0x208a101caeb095e 0x56c22c4227895e 0x97605286fa845b)))) (q (q (q (w 0x97e5a683330025 0x99c1bb83c705a5 0xe7457742879cde 0x2bba14cc499078a) (w 0x303a169c40907fe 0x228a16ac37b099a 0x1f74316860304ee 0xb7624085f915fa)) (q (w 0x1d7c16fc2e7056d 0xb743ec8eaf0693 0x47c0c242dd82da 0x9a613480c28697) (w 0x5b431683490c05 0xf4413443498902 0x231404a86c90bbe 0x3413a86fb0826))) (q (q (w 0x18c42fc88a30902 0x228c15b8abf1006 0xb743e985f902da 0x35121e1c3490fba) (w 0xf1624086030c62 0x1eb404d8e0b0471 0x164451b81f5078a 0x180c31887d91006)) (q (w 0x12041a487dd0786 0x1bea16ec2dd0fa6 0xf0e0dd834984f2 0x304c5dd84530f9d) (w 0x12042f887cd0c42 0x18c43e582dd001a 0xfce44487dc878b 0x1f3421ccc130f9d))))) (q (q (q (q (w 0x1f741e285f109fa 0x127c5bf87d9049a 0x2dfc3ec43c58f96 0xf1616e83c50ae2) (w 0x12d60db8a7f0e7d 0x149c39f860114a5 0x2f0c4f984d3097a 0x12d406e87dd0c0a)) (q (w 0x1f643e987cd0b22 0x12042b8856b19ee 0x320a29ec3c505ba 0x18b4293879505aa) (w 0x6dc08f8afd0fba 0x14fe1e2800f0902 0x12f42bec60513e5 0x14fc39f85f10f9a))) (q (q (w 0x149c27e84388c03 0x12f430087dd0c5a 0x1cfc2f887cd096a 0x1f2c1e284810a7e) (w 0x188221cc5910a7a 0x304a25ac5230ba2 0x1cfc2f887cd097a 0x2bbc3e784071b7a)) (q (w 0x2a6425a84f909fa 0x1f64318824d0fba 0xf1429e87cb0872 0x316216ec48105ba) (w 0x2b741e2c7c71542 0x15942b887d30ffe 0x10e637787ad05ba 0x14b40dd82750df5)))) (q (q (q (w 0x120437784070f5a 0x9e43ec44b58c5a 0x12d63ee84b50a7b 0xb4e0dd82d30a59) (w 0x1f542f881510f99 0xb4c25a86fa82a3 0xb4e3ee862d0902 0x36a221cc4391b49)) (q (w 0x164430744b58ae2 0x10e621c87ce8a7f 0x10e43018be3056d 0x1f3c316848102da) (w 0xb4c24f84c90f9a 0x13f427f875f15de 0xba426987dd09f2 0xb4e0dd8a10856f))) (q (q (w 0xade16e82b70789 0xadc24083c30a4d 0x14f437d43c58fb2 0x1f2c29f87cc8873) (w 0xf0c61e8439081e 0xadc3ec83c5093e 0x2a8458943c38be2 0x12f425a87cf03e2)) (q (w 0x1cfc57785f10f9a 0x148c0cf81b7080e 0x1bbc15b82dd0a4e 0xf1624086030786) (w 0x309c21cc15b0f09 0xadc16e848108ae 0x1f3c60989be856f 0x361c1e2849f056e)))))) (q (q (q (q (q (w 0xb7c1e185c70a16 0x10e215bc16d0ebe 0xbac3ee42dd82be 0x1d7c15b862d05bf) (w 0xfec6c880cc856f 0x101c57740cd813a 0x58c3c243c387fa 0x21468343c582ca)) (q (w 0xd421fdc2b70e3a 0x163c4344439864e 0xcfc5af44b58bc2 0x106c68f842e8a7b) (w 0x17322e8c7cf0f9a 0x15ac301460187d6 0x33dc16e460f88fa 0x19e650b84568c87))) (q (q (w 0x116a33ece7f175d 0xf4c134469b92d6 0x1ec039864084d3 0x1f3c00587cc8d3b) (w 0xc5a35dc46908ea 0xd7e21f839b06be 0x114a35ec49f12e5 0x11b448146c988c6)) (q (w 0x1ea617387c68dff 0x1e6a401c9510fa1 0x181425448239a3e 0x221631287dc90d3) (w 0x1f44290829910d2 0x103c1a442998d7a 0x1af62f887da8a43 0x1c72451cd3f1b81)))) (q (q (q (w 0x3ac09388b382e2 0x26ee18b843e92e7 0xf5431485a51395 0xb9c48187c6937f) (w 0x2c3e784fd08ca 0xfce25e83f30ebe 0x144444484d31109 0x17e41f987d10c72)) (q (w 0x68425e88230b8e 0x13f435d890287e7 0x1f740d088230cb6 0x2c3e784bd1112) (w 0x12f41f987cb1006 0x208e34f8b9e87e7 0xda2442ca171621 0xddc62549cb89ea))) (q (q (w 0x284605b83aa93f3 0x148a55cc1f51519 0x13c19843c38786 0x143a55fc34f06aa) (w 0x2c4e2708adb87ae 0x2c5629582990a4d 0x20402481450769 0x18c02f845a962f)) (q (w 0x2c9e0b182ae80bf 0x2c3c074849b04bd 0xc3c3bf8643045a 0x22d2116c45f087e) (w 0x2d844c3464388be 0x288a45ac7cb08be 0x285c18783650532 0x16461388b50fba))))) (q (q (q (q (w 0xce438e8643026e 0x116214cc7cb08be 0x117c19c829902be 0x5e469842998f96) (w 0x34c2321c46305ba 0x58432d48b5824e 0x9343ee8a85130f 0x7143e54b4988c6)) (q (w 0x25404e849f0df6 0x115a16ec2dd0c86 0xb74231849f128a 0x1e1408b822d0c87) (w 0x8b63e58299013a 0xbec22c831d06a1 0x1e1408b8643087e 0x190e116806b08c6))) (q (q (w 0x118c4a2c05d08b1 0xfb44ee8456969b 0x2d3432180950df6 0x1f42116c463045a) (w 0x8b611686439692 0x8b611682dd0c85 0xa6216ec4d90cc5 0x49c08b824f127e)) (q (w 0x115c2698a850fa2 0x2c6a321c98708c6 0x190c2c88b29043e 0x35b434a464388c6) (w 0x1f542d886df13bb 0x224c321838b164a 0x1f4430c86790a5e 0x118c22c831d150a)))) (q (q (q (w 0x2a5c39f4643930e 0x1f2c5e086fb1a42 0x190c3e98337067e 0x1f4422c822d0efe) (w 0x118c22b84d3150a 0x37ba116c5bd130e 0x13245774643825a 0x127407383848cf3)) (q (w 0x29ba5a4c25f0626 0x4fc3af4b4d826e 0x10fc1878b4896df 0x2c3c14c84530c86) (w 0x2df63bf834708be 0x10fa5bfc6f50c51 0xa6422f830f0c86 0x12dc39f42998f96))) (q (q (w 0x1f4450b849f0532 0x2e7e12687dd09fa 0x3b025ddc9851651 0x128c171851507ae) (w 0xe2c3af84d30faa 0x1f7450b84fd0fa2 0xf0a5cfcb9f049a 0x9343ee845d0c5e)) (q (w 0x33a1e1cb9f093e 0x196a02ec05d00c6 0x174031c45b02ca 0x8b438e83b50df6) (w 0x1ae41a1405d973e 0xddc12687dd08b6 0x127c5cf85f116fa 0x18a25f1c37b0786))))))) (q (q (w 0x2d4607c0cf04d2 0x220c0ba86fb00d6 0x9343ee8be3026e 0x1c7424f8b9f0532) (w 0x2ec45bc4be3845a 0xa645f183d50816 0x127c5cf822d0e3a 0x173431c8a589763)) (q (w 0x188252cc3d50812 0x1f4431c83eb0dea 0x6e429246f58fb2 0x296437a845d17c7) (w 0x1f642c882790df6 0x9343ee82991762 0x296624f8b9f0be2 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,31133345105788758139256851),(2,1842018980395655174),(4,100616656593031),(5,8120885333),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(24,328791911802478597),(25,62871669666249897889898638),(27,139649050722388),(45,51132458672198),(46,292678230466581750254693155646511317024820),(47,122060220260487),(48,13825794191),(49,8191322751510657425460),(56,810740847498403892),(65,900803498021822473),(67,22541666254865),(70,8560329682881566875783),(72,65289410679057909309161607),(76,8560262140434175893637),(86,42336096854033),(93,77380661308242536359862432),(102,534852666298923245296348700805),(110,77078208559968937636864160),(112,59929088401428),(113,53332018634781),(122,6863013048721104756898),(131,262470492295739760873408970758),(136,815204864639705113),(138,7896021699202881994838),(142,66497561681378247422673036),(153,954862087519273109),(154,5704917069),(157,1335409),(158,47830433685512),(162,25389988096791960050794502),(165,14647138180724011819012),(167,3099395317540860534790),(168,1121495274603864116),(170,16644489336),(181,382851049645481989),(183,40135865606151),(199,32039412254160934836346907),(200,5030607102133695898672348007825544),(203,999920078253432979),(204,999920078253678749),(207,75264524615086170844102863),(211,72846304040972139433107652),(212,1121523314164293729),(213,1013427027301343385),(225,1013431976378949785),(226,53332488560657),(227,14026547294),(228,490936345016475718),(229,262470492332660276116754890770),(230,1335320),(233,29140413947945),(234,69521167687169556727668870),(235,727939572700690847966047551493),(241,10773132750418941878276),(245,9408924972660920426704),(246,3800421121491223126038),(247,139647641436201),(248,1013430327178879126),(249,98967590576260),(251,8052379073469495423900540716916757),(252,463901001746030614),(253,9371648620262064889941),(254,262474420308425729701549588484),(255,1324087979945549830),(256,1324114368224616454),(257,32040113270984076035350553),(259,1144006672785006645),(262,1044962121572753543),(263,1116962534630088791),(264,1044962120432017543),(265,8560329690579020873862),(266,1035923583082487942),(267,569508035374375761479805747333),(269,77380144799411771899764896),(270,8264952076524132671509),(271,972894627433062437),(275,6510256205),(277,92915846799445),(278,968391029953863732),(287,981897982156128310),(288,220459195383852),(290,1148554809278390470),(292,262472608100405039658971791377),(294,12080635956),(295,968354193227153521),(296,41210449402181752951404323532023447700),(297,102266259734690),(302,7416401858482093326352),(303,8043748802220925706402),(307,9372026980913873797318),(308,16040190086),(310,981897982156013608),(313,80273342496881),(321,9371959419221405409406),(322,47832447107091),(323,5152348606011197913637728711942342),(324,9187564043223360847926),(329,29139474219027),(330,50581091942420),(332,544758604907607919564218236980),(336,59926940893229),(347,1121520014354227252),(360,75264155630653003640676503),(361,77380144799410672119259281),(362,68009641239055373968752773),(364,1008906377793806361),(365,14610298734673213898820),(366,262472608284858969597185196063),(367,139650056749087),(374,4564081967666118052877509807964262),(375,1842018978516606982),(376,77380144799411770624311449),(378,53331481927688),(379,887298196832829572),(380,896305396087570564),(382,62128111853641),(386,222109872562282),(395,112163609419908),(396,116561655931012),(397,116561924366468),(416,963883583378350214),(417,1035941177416278150),(418,1035945575865442438),(420,98965711102004),(421,65287897924442826694787205),(429,277320633319626784776481013769),(430,8523373153686220365993),(431,66498890031626076663390340),(432,32038674289822393876799492),(440,391858250309730311),(441,67075913981977),(442,1837526928123871308),(444,923326993851793540),(446,68010268698602296885616785),(447,932334193106534532),(449,1787975784867209222),(450,986377388634980484),(451,6510190609),(452,119860593524899),(455,136901412159542),(458,6174646341),(460,14942340133497879494687),(463,1144051206966157438),(466,8117540287063126081677),(474,436889300592959505),(476,314470623664994976676645617668),(477,38387453479846891496267846),(479,7933005284632488460420),(480,7584145476),(481,596755109056655422559772975156),(482,7932924209393097015348),(486,101553901355201108105560080),(487,8560329700476840435910),(497,1013428677844263047),(500,463924642991120452),(503,9150287705672744869909),(504,1013430327178879111),(505,6641372864218462060573),(509,75263934116539602005557289),(522,9408848405968220422344),(523,17614360175956980680732999140562345988),(530,45),(538,77380144799408472895103136),(540,463910898357043207),(551,2271892345193592185211481130942468),(554,6510256201),(578,14462711263036438806534),(579,9187433412439512350793),(580,9187564016281567674422),(584,9408924972108949561510),(585,778331),(586,6174449705),(594,3911146640623934996509),(596,1810554),(602,77380144830929264119029828),(605,1153061707239252167),(632,262472306053458114634320543774),(633,16039862342),(634,108312969494662),(642,9408911457463119298766),(656,8301976196004417773620),(660,77379554490089513994657937),(664,17113669727),(665,262474421489161483201370275844),(666,445903097857089556),(670,1040450275608289415),(671,62128581681225),(673,9408960997607635091625),(677,1143994578694602807),(681,56630687752199),(682,9445854485755054194857),(683,1121523314164293758),(688,9408924972660920205478),(689,67625804152854),(700,1148540514956050595),(702,8523751516),(703,549501282986606650),(704,222109872504876),(705,131948576776265),(707,7181492294),(709,391835709247488007),(710,10847149424589366689798),(716,508966687317016634),(720,16108069036),(721,15906472108),(727,110621398517234025747955790),(728,1648386740367253582),(729,140204444491998),(734,17047126068),(736,1080995317645164718),(737,8254824493),(738,1144045712428294318),(744,64685353579603618731622452),(747,348489191426502552932316040992790936068132),(748,7248535643),(768,508967238280945737),(773,16644038776),(774,53332018856013),(775,9445854489055199830200),(781,1148541614467752086),(794,6715317487940734992405),(797,213856219611140),(798,572019281996030039),(799,216055242866692),(800,218254266122244),(801,7859123709654858776628),(802,213862125617196),(803,222652312633348),(804,3318039),(805,224851335888900),(806,7248437316),(808,3252489),(809,3318031),(811,3252501),(812,75263934134592488791523476),(813,12215287860),(814,136351656697976),(815,9187383865151929393302),(816,52232104517700),(817,3911115110478942519340),(818,53332153114655),(821,3252517),(823,3350821),(825,3252519),(826,46732801155092),(828,68010231796105301280063540),(829,216061148872748),(830,631418941461512557183219908808),(831,217710416314412),(832,756652568838610967),(833,222108462825516),(834,224857241894956),(837,33851546442841985105575940),(838,277330608654910225073582702608),(839,69826371133527),(840,91816133845065),(841,1751958535203831884),(842,1769972933713313868),(843,53332153114644),(844,3557179437),(845,999917328063995912),(846,1787969185918369801),(847,56631425687559),(848,414377896640176147),(849,3318085),(850,69521536649080877033783430),(851,663629),(853,3252551),(854,3318087),(856,1824016129241759820),(857,1116958684795887703),(858,1783483732595425356),(859,27204004159657834113449988),(860,1148554259925303518),(861,8302012213254752772148),(862,117110068936756),(864,1040449725718405270),(865,3318097),(866,222109872504873),(867,8214690355266556165292223898001429),(868,999917329072046233),(869,80273342496875),(870,262472305979671137239970709532),(872,756685010740740136),(874,900800198816596040),(875,311992929976338370547801489438),(876,954843394345042004),(877,5704687641),(878,1143994578694602878),(881,1080944183911415920),(884,963850593599782998),(885,819735405523927094),(886,1035908187637710950),(887,1121528813467279513),(890,5172628539734475824843751976149044),(891,657604719426961424),(895,999917328266616985),(901,50583239294995),(907,8560118007651766435973),(908,255045269985431156331758428169),(912,684627416702812184),(919,32040297616811680206217222),(924,77380144799410671112659097),(925,139647775719556),(929,1008886589873487968),(936,9187518997882446733481),(940,8892344063958369771673),(941,34156065550756647704821791),(945,80273342496798),(952,1008905278886420532),(956,140204444623079),(958,9445854489604955381913),(960,77380144799410671112683673),(962,810728206269186100),(963,4563836964),(964,68010047270111171421732997),(965,69521425950597087591841926),(966,8117540287053260202020),(968,9150598491985956544632),(970,9445746396616225054880),(972,77380661308244735987212448),(973,6174711828),(974,47833654960135),(975,7248552027),(976,4563836969),(977,1040449724912705683),(980,100067638149151),(984,3910948458597273616388),(991,123616465476733266517180420),(996,3910948458598683017222),(1003,65289853400911829846261893),(1007,1117012568181407864),(1014,4665266203583507497197743888760905),(1018,7268841412844082880644),(1019,9150409303414520447096),(1020,1148541615004549255),(1021,391858252457172999),(1022,6510215245),(1023,8486403092793753395252),(1024,15089828488003660734473),(1025,8264952055083387396148),(1026,1116972980930379896),(1027,1144024264971296837),(1033,7379089489384203034644),(1041,463924641380319239),(1048,53332018872340),(1054,69825297244231),(1059,756652568838610964),(1064,15053020596840490975308),(1066,17047142431),(1068,1783483732796809294),(1072,463922444504809545),(1073,46732801155094),(1074,9150485846462284079186),(1075,9150598490336890331256),(1076,1810559),(1077,136901412511828),(1078,7583735853),(1079,112163407962244),(1080,3800466176181677580310),(1081,1491071),(1082,46732935602201),(1083,1148536666665377990),(1084,463909248217432086),(1085,6510329933),(1086,262459912903392906076456271876),(1087,12080046132),(1088,66498963579883003948712076),(1089,40133852315665),(1090,633902378027486226611357253684),(1091,74961886858860704970645526),(1092,1040476),(1093,391859901523484703),(1094,1013428127551529110),(1095,29140413816857),(1096,436896997308620825),(1097,7382818886),(1098,8006697641899207491636),(1099,1121512867729973332),(1100,977365239832772680),(1101,977347096280104984),(1102,8006697660041149349940),(1103,62129789739081),(1104,8006643616846426308648),(1105,34156250067743028351172652),(1106,977365238222061640),(1107,140754603090151),(1108,118478493705750165850341382),(1109,16107044919),(1110,70126220757660545743331415),(1111,8560329699926144901289),(1112,1040450275608436886),(1113,810731499300241428),(1114,8117540287059971874949),(1115,423388948615282714),(1116,9408852905719019782279),(1117,9445854480807251845289),(1118,1121528813467541688),(1119,689132662241525788),(1120,1116958684124225559),(1121,8117540287063462060180),(1122,77380144799411771630887057),(1123,30240126828564),(1124,9408924976506190790818),(1125,7583998025),(1126,328801260268757017),(1127,40135731421189),(1128,833250047327371304),(1129,8560262140434176327816),(1130,42208039743296160667176812781859414037),(1131,977391630326628438),(1132,977365239832690760),(1133,7969952819276588228755),(1134,8781695141206178586793),(1135,77078171598925696362324088),(1136,10000146485),(1137,1080925489058750487),(1138,46733808001044),(1139,6510190665),(1140,1040442027190591623),(1141,2150190462048247420007041680424964),(1142,77379554463061318557016224),(1143,8187977757),(1144,4503227295194704603312754841870431),(1145,382846104058011673),(1146,9371635123209427206198),(1147,1040445326731427912),(1148,3557105684),(1149,925788),(1150,8523620381),(1151,7969952819276588228756),(1152,9408956494009484279928),(1153,999917878961954969),(1154,3691421732),(1155,3691421737),(1156,9664716841),(1157,7342632904284024488068),(1158,9187564039927041032361),(1159,1824004580007124998),(1160,10200997912),(1161,3557179433),(1162,7821811346604818767897),(1163,53332152672285),(1164,14227767351),(1165,833265998702510121),(1166,5570469908),(1167,69825498677335),(1168,10201587736),(1169,81919454994457),(1170,14646899455855478063108),(1171,7584186404),(1172,34156065537243099238154244),(1173,684616968859017240),(1174,1121514518205350023),(1175,56629412667433),(1176,1008859098927800340),(1177,7674624745370176069774),(1178,8264573738420567187481),(1179,131955623100457),(1180,391859901523484697),(1181,8523710556),(1182,436895898602479645),(1183,62128917299273),(1184,8523620437),(1185,6510329941),(1186,972895727079465095),(1187,14966071381),(1188,50583239729172),(1189,131953610039350),(1190,131955757523030),(1191,3691421716),(1192,62128917282889),(1193,391859900382437401),(1194,46732801286169),(1195,136903559659604),(1196,30240126844950),(1197,16710795294),(1198,1013420427614232709),(1199,8188207149),(1200,47830836387848),(1201,360328107062009881),(1202,1941626),(1203,900818887225417780),(1204,116560447397972),(1205,10133643272),(1206,38387896282777701094899756),(1207,50583239802953),(1208,810733700538114069),(1209,7859123705255737851926),(1210,8188076117),(1211,40134926082068),(1212,810717758425366580),(1213,46734143701000),(1214,131954817998920),(1215,22541666271249),(1216,10133643284),(1217,900819986737045558),(1218,4021867639112441888826),(1219,968372886200049716),(1220,53881573171255),(1221,7248191508),(1222,50583239565337),(1223,53332018634777),(1224,753715),(1225,59379802611732),(1226,62129655480388),(1227,851279847053607069),(1228,753747),(1229,6174711876),(1230,8855247856646000025652),(1231,55617339782617703767531593),(1232,122060287959063),(1233,382835108740366361),(1234,382836208453279769),(1235,62871743462225144571822214),(1236,66497856775238581711151237),(1237,756683907134595081),(1238,46732801155080),(1239,98531513046213137300832328),(1240,391858252256043033),(1241,83019436843078),(1242,6641264763532747374617),(1243,1116958684795822165),(1244,14362337366),(1245,66498890031623331374071940),(1246,9999425558),(1247,140202632421489),(1248,117651435364375),(1249,100061396803607),(1250,14942191478422131326982),(1251,47831507476487),(1252,12214853686),(1253,574469467639158558605595181190),(1254,1044962120633180246),(1255,139654083887145),(1256,6174449684),(1257,141303955775638),(1258,29138735923205),(1259,328791912607957017),(1260,69825498677279),(1261,896269657999400982),(1262,1769972934183075916),(1263,46734143561753),(1264,131953610186864),(1265,17046683703),(1266,17047142526),(1267,100065222729782),(1268,46732935602205),(1269,139651399295061),(1270,69825498619935),(1271,131956428505129),(1272,74959156884871125974794269),(1273,8188207196),(1274,67626274054214),(1275,311992929939422362203222278174),(1276,139653010940109),(1277,1144051203005931545),(1278,5704491028),(1279,9187383865151929393300),(1280,139654687866964),(1281,46732801245209),(1282,9371900821838244421657),(1283,4706053878899433496267874852995204),(1284,136355548954716),(1285,136904230830164),(1286,15033172023),(1287,15033876576),(1288,71334740861516989099909253),(1289,47834460495901),(1290,963870936712634520),(1291,9408843898519966613556),(1292,60480052420678),(1293,495452589698629654),(1294,572024780225306694),(1295,47834460299289),(1296,572024230469492830),(1297,8117540287062856638486),(1298,117657945956485),(1299,9187564043776003080376),(1300,1013428677844263110),(1301,1013430327178879174),(1302,972895730301067411),(1303,9150553435095270719608),(1304,3911115110478942380063),(1305,954810955395702807),(1306,1121447990100656150),(1307,7382818854),(1308,8523522077),(1309,109413756493959),(1310,38387490413869084560539692),(1311,56630419439654),(1312,436899747094741069),(1313,118209849516185),(1314,69826572509222),(1315,9187564039927108141225),(1316,118761551200369),(1317,55617266207344130883035289),(1318,77380144799411771631329440),(1319,77379554476576516559077533),(1320,9187528003976283455560),(1321,65289410679057909577621637),(1322,999537),(1323,8523143429417253658646),(1324,532378599756583801684675502132),(1325,7583858724),(1326,101167352037399),(1327,7969822190145161576581),(1328,46734747705364),(1329,9187564043226247266488),(1330,12349530135),(1331,1085495069048594558),(1332,127005942538415),(1333,262472608284899501991146864644),(1334,463922444504735766),(1335,1013431976379195542),(1336,8855473099851636269140),(1337,463918595878494230),(1338,127558852092039),(1339,70125667485965268605272196),(1340,1040432681274491015),(1341,1080963973643952151),(1342,17047388244),(1343,7248453661),(1344,17181958255),(1345,131403989049519),(1346,1148541614534877334),(1347,17114579055),(1348,16107307049),(1349,8892344041414824394888),(1350,6912786470),(1351,56630687899686),(1352,72846304040972138493558920),(1353,46734747541533),(1354,72846304040972138493051015),(1355,6510329885),(1356,9408924968811891458255),(1357,13423263816),(1358,2080950),(1359,6752265019837868179496),(1360,6752319063033396625460),(1361,1824014475477532676),(1362,1148550411634270377),(1363,7583735849),(1364,14315051745353585434628),(1365,13745371881479),(1366,1008854150991487001),(1367,32039670540121858879045636),(1368,62128917225545),(1369,62128917225549),(1370,46733808017428),(1371,262474420308376188456381071364),(1372,11208024134),(1373,1787959290313760772),(1374,15053052129185513554001),(1375,98531217821736868141146180),(1376,53332488708127),(1377,1013431426018992285),(1378,25993897505195122300600324),(1379,8855256872091122049049),(1380,53332421550148),(1381,69825498669141),(1382,53332421550111),(1383,46731324760083),(1384,77078171589914098054824056),(1385,8892344063958235553945),(1386,16643981367),(1387,1116962534630105180),(1388,25389360799403214108672004),(1389,436900847076106313),(1390,56629546901545),(1391,1148536666665377993),(1392,1823973793681547270),(1393,69826572509254),(1394,810731501514899477),(1395,1144034165945630846),(1396,9187518998432538239112),(1397,1787975784061984793),(1398,1837528577726980174),(1399,981897982156111924),(1400,40134926082070),(1401,7932996253789706584092),(1402,9371914363979785339006),(1403,7584104516),(1404,6510256208),(1405,107),(1406,1040497),(1407,876636),(1408,46731995848709),(1409,753723),(1410,684593876161511445),(1411,277330608876325199904686833680),(1412,277330608654923736974124187664),(1413,1040453574210543817),(1414,29139809804293),(1415,999917329072070806),(1416,1153061708514517214),(1417,572010485164662857),(1418,77379554490087313092378676),(1419,334273130157560124725434458129),(1420,131949919076407),(1421,7248601124),(1422,753709),(1423,696397),(1424,32039928803546086309412868),(1425,16106463262),(1426,56631426293839),(1427,968375087236694163),(1428,7248601156),(1429,9408961006404734746793),(1430,4685950425765985746988),(1431,17046528094),(1432,1071984270166909129),(1433,72846304040972138493558980),(1434,1148550411634532553),(1435,6912401415),(1436,252556090025577527100190015492),(1437,360328107061862407),(1438,69827176439887),(1439,999469),(1440,490943492177412133),(1441,884804),(1442,222108462800940),(1443,6715299436706505596949),(1444,302207299956922929646459507027691699363974),(1445,1153061708514443471),(1446,1013431976379195415),(1447,1153054011328954477),(1448,824249994830913561),(1449,1148550411634417830),(1450,222108462825513),(1451,981902380337037398),(1452,4649056920024769724446),(1453,1148550411701772486),(1454,74961592143371465166717048),(1455,972895730301067399),(1456,972895730502393991),(1457,631424382328659081766752018552),(1458,6107603012),(1459,40136872239109),(1460,6912770084),(1461,1040453574143418569),(1462,6510313551),(1463,810676521906921479),(1464,14942434715138039472204),(1465,140202632405191),(1466,1837530777488466014),(1467,122060220317767),(1468,8191322686632289837064),(1469,1040450275608019079),(1470,549711876295846975588556578868),(1471,1148539958354346064),(1472,59380205232205),(1473,8560262142083443769477),(1474,1013431426489106595),(1475,70125667485961969869062276),(1476,70125667485965818562945222),(1477,8191327264457543311495),(1478,8523726942),(1479,1148550411701723343),(1480,53331616145476),(1481,463924644064911433),(1482,6577299524),(1483,6577299529),(1484,130305551278212),(1485,56631224819785),(1486,557139818688925406588511363097),(1487,8228216247904413392948),(1488,7896030706402270937174),(1489,56631426162767),(1490,216061148848172),(1491,8264848494286016135264),(1492,936836693155233925),(1493,14228119636),(1494,53331683303455),(1495,1148538315999994054),(1497,1148550411634417862),(1498,50583239335941),(1499,15053020599040051159118),(1500,1148554810150944999),(1501,32040334654433709815005242),(1502,122608969900183),(1503,53332153114697),(1504,53332622778385),(1505,69826572509278),(1506,11275329576),(1507,1035950524204638342),(1508,65289410679069454651039877),(1509,6174711881),(1510,925764),(1511,16107618416),(1512,65288783381669163501232261),(1513,65288783381671362860032133),(1514,972895730301067417),(1515,7584096285),(1516,53332488675359),(1517,62128917282833),(1518,7822077086474584399959),(1519,8486475169636828758150),(1520,508963389319012425),(1521,68010268698602297355378833),(1522,7969822190145161560199),(1523,8560194581487600410695),(1524,6789226034488081571913),(1525,1121527164670107745),(1526,53332153073695),(1527,9445881502955711430839),(1528,136900472635432),(1529,2150168177918503742550628840448004),(1530,1842020078028251140),(1531,53881774612516),(1532,9445818463007429894345),(1533,6510305367),(1534,7584096333),(1535,477410700311035910),(1536,29140413743109),(1537,7584096341),(1538,29139004497942),(1539,572010484829167645),(1540,77380144799411771899830473),(1541,8117540287063193264261),(1542,77077913344508114605703313),(1543,77077212291629783410868358),(1544,75321446023236),(1545,50583374045257),(1546,1153061708514468047),(1547,64382716314351885230456980),(1548,77379554463065167384281233),(1549,118761685901462),(1550,391859900516835353),(1551,557127425280862479029104746518),(1552,1148544913069760719),(1553,47833453633555),(1554,131398552535110),(1555,122060287959175),(1556,1044928033423917065),(1557,9187518998432269648040),(1558,5704851485),(1559,77380661308244735987212496),(1560,29138736021509),(1561,69823436013043914066174105),(1562,83572547723288),(1563,8892253969423082332296),(1564,1117020816129196073),(1565,69521425955105635424600198),(1566,77380439947316950446899353),(1567,72846340934460285912645768),(1568,463918595274121235),(1569,1148550411634614494),(1571,9150539903954282643543),(1572,7969961814377993674887),(1574,1040449724912951449),(1575,7895895594564756512854),(1576,1148541614467506329),(1578,981901280825409620),(1579,17047683192),(1580,136901479833750),(1581,591805464962424588981524570308),(1582,60480052453449),(1583,88859848212345678522023942),(1584,9445854480807251861673),(1585,262472608100405039659978539052),(1586,6510256196),(1587,981897982155882520),(1588,680100174420918345),(1589,1013431426018943123),(1590,423386199231815705),(1591,17047027752),(1592,41210611658986026705897795244264685713),(1593,8560068465856640852101),(1594,8302034750497363517593),(1595,50581092057133),(1596,12685050031),(1597,391858251249369095),(1598,463918596079820822),(1599,127005942538409),(1600,9150125540348877152281),(1602,77380144799411771899814089),(1603,14499379546461262888964),(1605,51682885181459),(1606,463924642386616327),(1607,9371914347487110922366),(1608,16107167856),(1609,114912388489348),(1610,6715425574331791884309),(1611,131956428505156),(1612,65288783476248604302254213),(1613,65289927187903518518485139),(1615,1080973868241920017),(1617,77380144799411770892746909),(1618,67103352950413652806238343),(1620,1040455223679312073),(1621,50033617788953),(1622,30830486416546749686530052),(1623,810695765172363287),(1624,8855247886883912065045),(1625,38387305910397901178617900),(1626,46733204037657),(1627,977398225181523992),(1628,136351656640543),(1629,9445854494551147217049),(1630,9150292209824074612856),(1631,3763315956463528099844),(1632,1144037465621504206),(1634,3910970976595276251140),(1636,486435493631139890),(1637,277330608654923736974124187706),(1639,436896997912920086),(1640,21762140573662811898560516),(1641,596757225156464094129975386278),(1642,32038674285318795256193030),(1643,1008926177124515936),(1644,32039854985043494433767428),(1645,3911115110478942519337),(1646,999917878961954963),(1647,14905203422929881440260),(1648,7822122094977765023765),(1649,954848886466486293),(1650,572024230469533775),(1651,62128111673397),(1652,47830836387860),(1653,64987179116064012466552977),(1654,131951596634136),(1655,14610298741271156154444),(1656,50583239565341),(1657,5704687645),(1658,17047617648),(1659,990909029500002437),(1660,66498890031625530464845957),(1661,130857387474983),(1662,130857454854183),(1663,5963308230567267200852988780675095),(1664,756652568838610952),(1665,968375087236694169),(1666,7969822190145161552008),(1667,810695765172363272),(1668,65289853400915678338285701),(1669,12349530151),(1670,53879626735621),(1671,3210048751038498021398),(1672,574473699433001609407595872390),(1673,1906761929699564155888179903250436),(1674,7933059319581075726472),(1675,3557138452),(1676,477413447546486788),(1677,217710416199711),(1678,65289927187904618030112904),(1681,6107603017),(1682,77379554490085665703985309),(1683,9187491977934352736390),(1684,572013783632502857),(1685,680100174420942921),(1686,1013398437112299536),(1687,72846304000435343800713412),(1690,10773132750418941878293),(1691,262474420123940274566078980100),(1692,8486502191785355886792),(1693,463917495762722857),(1695,884795),(1697,7248502869),(1698,131953475354665),(1699,201767497711660),(1700,1035941177416278183),(1701,101167350882324),(1702,46733808017433),(1703,47834460659732),(1704,62129319616553),(1705,1040492),(1706,391859901724794905),(1707,7584145444),(1708,572019281593294921),(1710,50583374045252),(1711,10773339929196745785348),(1712,40134791864327),(1713,3959857188),(1714,572024229798330447),(1715,9150125540349682556953),(1716,9371648620261259255829),(1717,62129319878729),(1718,794715),(1719,13422813256),(1720,3173168772589912530964),(1721,3910907919053667483652),(1722,364833905914200072),(1723,508966136890122311),(1724,62129655373895),(1725,8560329690579020873879),(1726,59243416400319521383055493),(1727,32040039506527430614925356),(1728,15033426016),(1729,17047486560),(1730,995412629462950021),(1732,3800470672084522532871),(1733,1040455223477985487),(1734,725163659088871452),(1735,884772),(1737,123157516910623),(1738,6174580789),(1739,140203907621086),(1740,3911128625126249545772),(1742,46732801245213),(1743,925747),(1744,7583735828),(1745,725163654659670032),(1747,65288783422205408773832849),(1748,7379508328000121380916),(1749,819702966641926169),(1750,38387896242240906133602348),(1751,12215058456),(1752,8264573738420567326775),(1753,69519433125709845679759400),(1754,53332622827537),(1755,17047142527),(1756,17047142454),(1757,32039854985043496782946348),(1758,77380439947315850935247001),(1759,5755776010898903588892),(1761,1148538315932745878),(1762,999917329071923353),(1764,8302007727800624390277),(1765,761191905748492312),(1766,1144007222541082709),(1767,1121498023382663192),(1768,1013429776953188485),(1769,65287897906426778783719557),(1770,6715317451105015078933),(1771,7379508363184359145493),(1772,9408852910117267865652),(1775,47832312782867),(1776,58277673205766),(1778,136905304703060),(1780,3959857172),(1781,8855337958875452915736),(1782,70125999545369695016329352),(1784,74961259836229473207877752),(1785,423386197420032007),(1786,13220880425),(1787,217710886469663),(1788,8191345273908451582099),(1790,51683154124822),(1791,69825095983126),(1792,25388475337673277540712452),(1793,92368641335336),(1794,11275468913),(1795,8265100695865148883040),(1796,1076480171736342663),(1798,9150485859658302169097),(1800,29139004497928),(1801,9445881516150925041883),(1802,74960780054216279444414489),(1803,30240126771225),(1804,391853301836226577),(1805,5608467797629437927444),(1806,77380660758732454326886425),(1807,6641530511650326749316),(1808,77380661308242536427020448),(1809,6913007695),(1810,67707889638215354966122592),(1811,1080925489058750472),(1812,756658069886918696),(1813,222108932980791),(1814,62129319895119),(1815,1085497268139327599),(1817,25388807397082652290990086),(1818,36558151411977649341178535052953321604),(1819,1842001386330562566),(1820,2679079),(1821,3800421132488487018521),(1822,8560262142083443753095),(1823,1004359347591520278),(1824,262474421378336889275574009860),(1825,463922444504342535),(1826,495452589698260999),(1827,495452589698629687),(1828,10883907782206029971462),(1829,15435874359),(1830,15436529766),(1831,8781695141207252517064),(1832,25388475337674377253666820),(1833,100066833457192),(1834,1148541614467653830),(1835,1040449724912836774),(1836,1121514518004048022),(1837,140754602959063),(1838,69520835587228885111464086),(1839,65289853477490066143232133),(1840,140204444491991),(1841,1013431976379195590),(1842,1040491),(1843,999917878962151625),(1844,123709488226505),(1845,83014805782536),(1846,50583239565332),(1847,1121527164602753222),(1848,436899746759172127),(1849,2150165698411241641351949769031684),(1851,463918595811434566),(1852,67627549302862),(1853,9408961006403728113817),(1854,954816453692547156),(1856,46733808017437),(1857,382846104057880593),(1858,8892344068353933148312),(1859,109413689114759),(1860,59380540809289),(1861,571993588077110152264798060678),(1862,819738705199775877),(1863,7932987261437885997188),(1864,1677901829),(1865,217710416592940),(1866,26575978588),(1867,3911124121526621904916),(1868,6641516992599805034512),(1869,15053020599040051101772),(1870,32039928803546090067664916),(1871,56631425703943),(1872,968374535534575763),(1873,67103352950414751847989380),(1874,80273342496895),(1876,6678378953904592003165),(1878,616563962963130836376729337953),(1879,9187564043226247004313),(1880,136903627563161),(1881,80273342496823),(1882,1335423),(1884,3800470679781909323849),(1885,37178638417266694068584492),(1888,477431043759636538)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbec21f89731c3d 0x4dc3ec85911686 0x1f4422e8a850786 0x9343ee873f096e) (w 0x2ec624f837b045a 0x1bd63ec85910de9 0x514035805f019d 0x2d437a840b00ba)) (q (w 0x11743e88b170df6 0xa6452c8049184e 0x1f742138bb10342 0x127c5cf85f1049a) (w 0x3b0202ec22d0e3a 0x14bc3af8b2505c6 0x12cc3ea833f0fa6 0x17e5cf80630946))) (q (q (w 0x18a41348415019d 0x2b6406b8785015e 0x5d437d806b00e6 0x4dc0b888831d22) (w 0x18e38e87cb0342 0x1ea415682250561 0x35c3c280af008e 0x1eb4035807315b2)) (q (w 0x220c57881750df6 0x1f2c0d0842702e2 0x2e7c116871d16fa 0xf5c5d64145893e) (w 0x4fc32086b5044b 0x1f2c3ea81450272 0x2e7c116871d16fa 0xc745b3875f093e)))) (q (q (q (w 0x10ec21b806308b6 0x17412687dd084e 0x8b438e8b7d0f96 0x128c259849f173e) (w 0x303a031c7d100be 0x1bec18e834f07aa 0xc5c01f83b50072 0x18c21f845305f6)) (q (w 0x9343ee805f0c86 0x2df43e587d100ba 0x127c5cf822d0e3a 0xfe46486288073) (w 0x18bc61388850d49 0x1f7401c845d0786 0x2e7c5be805d049a 0x307c2924039893e))) (q (q (w 0x26fc3e5845d169a 0x127c5be822d0e3a 0x1f745cf80390fb2 0x17c401c86f5049a) (w 0x2df43e5824d0fba 0x1f4201cc49f173e 0x17e01c873f096e 0xd3c5a185cb0fb1)) (q (w 0x10fc31282fb0c5e 0x1274073878512e6 0x2a1409b8c27093e 0x17c731831d08ba) (w 0x18e12687dd173e 0x12ac076869d0d69 0xeb40b88175097e 0x1743ea806315de))))) (q (q (q (q (w 0x8b438e80390e7e 0x9343ee8a85026e 0x288a01cc05f08ba 0x127c01c87cb1692) (w 0x8b438e805d0efe 0x4dc5cf8c271cc6 0x117412687dd150a 0x2a1c449403980be)) (q (w 0x1f4c12687dd00bb 0x130c33c405f96d6 0x5165b7864080c7 0xa661898e8f0d81) (w 0x6dc007811f05a9 0x14bc74f8cc485ab 0x16443268a60867f 0x3fc64343c38606))) (q (q (w 0x1e8c19b89ca882b 0xebc73b45cb88da 0x5740ac86d88c87 0x3fc01288c68c9b) (w 0x15043f6467993aa 0xc5405883aa8d4b 0x4e409f8d728163 0x1e8e0ba826b0deb)) (q (w 0x1ea609c813f0c81 0x8423f6c2e30c89 0x9cc37142118676 0x221609d87a48dc7) (w 0x29e2463c2eb0f89 0x4ac37148c982ba 0x284c41949738232 0x1f6a4dfc8250ea6)))) (q (q (q (w 0x146431146bb8d76 0x2c3e745198c52 0x22da4e5c7cd0fb6 0xdfa45bc41d094e) (w 0x9b24eac117024e 0x397a511c4c30992 0x100c1b64a5988f2 0xe443314a79861e)) (q (w 0x2c5e58e8b030c2e 0x2d261978e390401 0x19025a6caf70fb1 0x2b7c5614b6f938e) (w 0x103427e84650a46 0x4ee09d87a50c5e 0x14a23d2c5b11125 0x6e460645298826))) (q (q (w 0x318a5bec4fd1587 0x21ec28885150946 0x1d9c2fa875e973f 0x80610082a49763) (w 0x18ec487841f14c1 0x1cc03d86690cda 0x7fe0ff854e981f 0x3c432087d51d29)) (q (w 0x3094314454f8202 0xd3a622c5e3184b 0x161435883b3060e 0x24ec1c881c89897) (w 0x2cec32041c980b6 0x108c3318c4b0766 0x2e3422584450842 0x2cee341867f1966)))))) (q (q (q (q (q (w 0x2e82533ca671109 0x6d44d44ba182c2 0x312e0b08e589353 0x1aea0d3c465034d) (w 0xcf41e746bb856e 0x2d2602a8b48879f 0x333a176c38905d9 0x3bc1494c53863e)) (q (w 0x23c626988f08527 0x1c62128c46d04a1 0x2bfc74a4719810a 0x1e8e04287a298c7) (w 0xdaa58bcaff162d 0x7aa641c0a708fe 0x170431441eb881a 0x321e3178e128b83))) (q (q (w 0x2412644c0130dc5 0x1baa64ecd5304b6 0x1832650c2f917aa 0x167c1d5460d87c2) (w 0x95c29d40b98172 0x329e12585c08b3f 0x1e2e00a81630f15 0x330e0ad815f0e85)) (q (w 0x20f2663c4fd184d 0xec45c6483d876e 0x1a7421c43b38766 0x107c1f486b5155e) (w 0x40c5304439883a 0x333e0dd8da6999b 0xd2a68fc3a701a9 0xe845c4434b813a)))) (q (q (q (w 0x23b461f4d2186c6 0x34ce2658c0a9a63 0x334a38bc09f0e2d 0x84a1aec20b06ba) (w 0x159c1a24d3d8682 0x356e2ba823c9a83 0x10bc20e841f020d 0x11b40484d878866)) (q (w 0x56c542409182be 0x12e45834d9188d2 0x17a44b74d9b894e 0x1ad26d2cb970972) (w 0x1f540a28bb109b2 0x21417a85170762 0x116c18e88cd005a 0x2c3c3e5897701b2))) (q (q (w 0x4dc01c851109a6 0x106c52041458f9a 0x144217ac7cd0f9e 0x1f544e3864119de) (w 0x10bc08080f105ea 0xbd63e787cd0836 0x20060b8880102ed 0x13541ba8abd0ff9)) (q (w 0x1e923fecb7509b6 0x1f4c18e8a419a8e 0x134c1d88b6b08a6 0x145c58e8b030a22) (w 0x1f5401c824d08be 0x3a625bac7cb0f9a 0x1f2c05387ad04ea 0x98c1d485a29763))))) (q (q (q (q (w 0x1c7419189b484c7 0x1a746ba83528753 0x16c436f86e10d2a 0x10d46ec8b148dc3) (w 0x16942ee49b58c5e 0x17a430985470b1e 0x18bc19188610bca 0x2c5445387d2962b)) (q (w 0x1f3c28e84d30c5e 0x1eb228ec7d109fa 0xc3c5698b1584ea 0x2c28e87cd0f96) (w 0x13e427f87cf15de 0x1bec15b87db09fa 0x185a28ec7d10376 0x3212569c6151cf2))) (q (q (w 0x1a4c5544c858c5e 0x13f42328b0a8d27 0x109c25782f49553 0x2bae5758d1a85eb) (w 0x1b8a6a3cd790889 0x62c5298d0500ce 0x225417a87d09aeb 0x17e43e5846b08fa)) (q (w 0x12bc01c87cc85eb 0x370668387ce9b4f 0x2a126e3c96b08b1 0x93422e87dd12d6) (w 0x2a160428dc112d7 0x1a9e17f86a706a9 0x88a6e0ccaf0895 0x1f4267dc1db19f6)))) (q (q (q (w 0x1f546e08cef150a 0x233417f85f91396 0x308c5b38b6f0882 0x3766332875e96df) (w 0x1eb218ac315087d 0x1f340388ddb84ee 0xfec3d640718be2 0x131400c43fb82a2)) (q (w 0x316c2e883450742 0x148c310849f1a42 0x17442698a348ba3 0x1de45c7875f0286) (w 0x1c7417a840d0882 0x54435e86310f5a 0x1c43ec8571056e 0x16f41fd87cb0bf2))) (q (q (w 0x1f3c73085bc80e3 0x138c331407180e2 0x1c46d387d082a3 0x18ac4bc87dc856f) (w 0xadc03887d10c06 0x25443ec85730576 0x21fc3e380710fa2 0x8f217ac7cb056e)) (q (w 0x27c2bb8369008a 0x8ec38b80f487f7 0x1bec04c8a17194e 0x1f7459587d917b6) (w 0x22bc1fd8333049a 0x1f443bf8577013e 0x21fc3e382bb00e2 0x274a04cc2f5056e))))))) (q (q (q (q (q (q (w 0x31845b0878502c6 0x26604c887f0f8e 0x1de43158b4b1a71 0x2ac43ec824d0fba) (w 0x2643e585f10f9a 0x1f3204cc0710fa2 0x1c43e885f11286 0x26604c80f589a6)) (q (w 0xc7419b8add0fa5 0x115c0b087c708a6 0xbd607a80990f5a 0x4040788ab71519) (w 0x4dc13587d502e2 0x171c5ba8b0308ae 0xd1c07a87ad056e 0x1f4417a871d0132))) (q (q (w 0xcdc3e9831d00e2 0x114c04c87ad1a8a 0x80c3af42f581ea 0xfee35e87cd0407) (w 0x1c744c380f508ad 0x1eb417a87cb07f6 0x1c43e887d50132 0x12cc35840998bf2)) (q (w 0x1f4207ace2b12a2 0x1f3c17ac0711bb2 0x2662f887cd0132 0x36a21fdc4af1ab9) (w 0x1f3403887d1095e 0x26423787cf08f6 0x18863a887c68ba3 0x3d235ecc2315b1)))) (q (q (q (w 0x1f540a48c5317f6 0x376a07ac0710fa2 0x1de43ec80f50c42 0x3d63e7871d0f96) (w 0x18860388d590fa1 0x15945f585a50d1d 0x3d43ee86210fb2 0x1c43e887cb0f9e)) (q (w 0x16f43bc899c81eb 0x1f443e580f5056e 0xadc4a840f580e2 0x1452310c0710fa2) (w 0x174407a471787ae 0x1f1e1eb851681eb 0x14bc71d8b671abd 0x1354210844490ff))) (q (q (w 0xdd4337887e915f 0x14bc3ea87c7172a 0x21fe03887d1115e 0x5d24bcc4db0a21) (w 0x2fd462089878d3a 0x25e44cec3750d6a 0x22bc43f82ff060e 0x21fe03887d10faa)) (q (w 0x2672457c79d0c95 0x21fc25187d50966 0x21fe5b380710fa2 0x1ffc43f84db0e2d) (w 0x1c43e885d10e3a 0x3d607a87d30f96 0x1eb225ac5730969 0x2be41ea84b50406))))) (q (q (q (q (w 0x1f343ec89670c56 0x1f3c23082b70c42 0x1f5412687dd01ea 0x1f442e8871d0132) (w 0x2252038c7cb00e2 0x1f3c2fc834705ea 0x1c604c807108d6 0x31d204cc2591aa5)) (q (w 0x2c1a07ac33d09f6 0x13c2b142038766 0x346c2278a550c82 0x5d412a82190faa) (w 0xade3e78e9105c6 0x1d7a036c06d0c81 0x1c7409b8163056e 0x31fc10c829d11a2))) (q (q (w 0xade10582b101ae 0x8da108c56f0421 0x8443c281e7013e 0x79e2b7820b056e) (w 0x114418e844b0f9d 0x4dc31488dd09a6 0x16f4105856f0562 0x234472b8a248423)) (q (w 0xac410c829d18fe 0x16d410842b78416 0x97411b42118b7a 0x82c15b81f304f2) (w 0x8443ec81e70ade 0x307c01c880283cf 0x2b8406587cd0e7e 0x8dc341803d121e)))) (q (q (q (w 0x94c16787d504e2 0x343bf85bf04d2 0x5d4039806b02e2 0x18a45de88dc807b) (w 0x4dc44186fb007a 0x1c7410585bd0562 0x31fc10c829d11a2 0xd2201ec1e70f96)) (q (w 0xf6105803d18e6 0x86446886f50e39 0x8413887d5053a 0x7ce3af87d918fe) (w 0x84601c861b1005 0x1fb433481e314b5 0x346a12ec2710faa 0x1cfc15bc0ed0d3a))) (q (q (w 0x97417d8047015e 0x5c40ba80eb04e2 0x8bc11881f30ebe 0x9e437d8021007a) (w 0x1c740f387cb0fb2 0xa7463f821911a2 0x17a46af403d8faa 0x5dc530807b181e)) (q (w 0x7cc080825c83e7 0xf1410887cd12ce 0x79c3e585bd007a 0x31fc468871d0fb2) (w 0x2a943af8219053a 0x1ac683403d8b7a 0xd344b086d68423 0x1ae45bf850b07b2)))))) (q (q (q (q (q (w 0xc1c49484d30bb2 0x18643ea8b97169a 0x1f642c880710e3a 0x8bc2f18a54845f) (w 0xf43e782b1026e 0x79c3e587d90416 0x31fc14e821911a2 0xf62de8aa50b7a)) (q (w 0x129409e8ad912ed 0xc9467d8a850fa2 0x2145b7826b063a 0x16d400589cb0faa) (w 0x1c43ed82770fb2 0x3a4456c413d8f9e 0x4f45d987ca83cf 0x9dc3ec85bd0e3a))) (q (q (w 0x34fa117c03d0f5a 0x2d5420885db0b1e 0x1f5432382750df6 0x4f43e585670b6a) (w 0x1eb413b87d90b7a 0x342c111413d807a 0x271c09e807903b6 0xb34117831d1846)) (q (w 0x1c43e787ad0e3a 0x2fb43e8413d807a 0x18a20edc3d5081a 0x2bbc08b80e90936) (w 0xc4c1878aa10f0a 0xcd419d81db06da 0x11e45d8875f1766 0x16d44e583470ace)))) (q (q (q (w 0x1eb42de82770fb2 0x4f401e80710f9e 0x26d428e862683b7 0x88e3e886bb0c5e) (w 0x21ec25183d719b5 0x137c5ec8bed05c6 0x76c3e5875f045f 0x4f411187cf0faa)) (q (w 0x272c13b87d90b6a 0x16f4038803d0f5a 0x1f440a28af0827b 0x1c74042842712d6) (w 0x2cd43e54145845a 0x1eb413b87d9028a 0x1f6401e8dda828b 0x76c2da862883b7))) (q (q (w 0x13f43b841db8b7a 0x1f340ed822389a6 0x4f401e85bd028a 0x89c0a88942807b) (w 0x310a09ecacd05c6 0x365c16f414589fa 0xc7427985de82a3 0x54427e82de83b7)) (q (w 0x12bc58e813c82a3 0x1f44118c7d5027b 0x4fc177415182a2 0x1ad434e817702ea) (w 0x198a12ecacf06ea 0x272a167c2e3163a 0x546213807102a2 0xfcc39f895d0691))))) (q (q (q (q (w 0x1e1403887db0fb2 0x1f442328cdd1716 0x5444e582230462 0x153a17ac071084e) (w 0xd4a192c7d510b2 0x1ea419283d90642 0x5dc0ba8101027e 0x16a419081fe867b)) (q (w 0x2164192842e8643 0x191c33b8321155e 0xcf403d80730d3a 0x70c38e8277159e) (w 0x1f4417a87cb05fa 0xa743ea82230462 0x1f6421389cb0fa6 0x1c6038803d02a2))) (q (q (w 0x2b34306822504b9 0x1c603882de82a3 0x1d7a111c11f1ba5 0xf5c352407180e2) (w 0x8b425184b30f9e 0x24fc5ec8bed0f9a 0x1f3411687cf09be 0xbec1718bba8463)) (q (w 0x128c32188bf087e 0x2fb454b887b093e 0x1f3c26f87d517b2 0x8c444e87cd045a) (w 0xf43e9871d0ebe 0x79a118c24d00e2 0x33a41958c8b152e 0x79e44884df0286)))) (q (q (q (w 0xf7426c83e70cc5 0x2dd42888517163a 0xb8c0f387cf0072 0x79e3e987cd0faa) (w 0x12dc12ecb170a2d 0xf40f3875e85bf 0x79e3e8823100e2 0x144401c83a90f9d)) (q (w 0x1d7c26c82ce85eb 0xe428b83e107ae 0x79c17a87d50f9e 0x1f343e8823102da) (w 0xea401e87d300e2 0x1f44118816d03ce 0x31720f3c03d0fa6 0x1f7401c87cf150e))) (q (q (w 0x1c43e684d3049a 0x1f3a118c03d0fa6 0xbd618e87ff1cc6 0x1b9c2978b930f49) (w 0x2c0c58e87d50d0a 0x27cc5cb8eba85fb 0x2c0c17e852f1126 0xbd411887d3163a)) (q (w 0x9340f384d3068e 0x8c601e80710f9a 0x9343ee84d300b9 0x22ca02ec03d0fa6) (w 0x10fc1b280eb014e 0x2bdc29087ad05f6 0x32143ec852f04ee 0x18bc3ec42f588e2)))))))) (q (q (q (q (q (q (q (w 0x185c17ec6251cf2 0x110c17a849f0c2a 0xc741db8e630f9e 0x1f4c11887cb00ba) (w 0x1f740f384d3007a 0x17603887cd049a 0x18c5c785751629 0x18bc4628c850df6)) (q (w 0x1e12118c7cb0f9a 0x234460b81170012 0x33dc55082770f5a 0x1f2c03887cd053a) (w 0xeb456942f58fb2 0x1f6417a849f00c6 0x18e03887cd03ce 0x1174229831d00bd))) (q (q (w 0x2fc06d81b280bf 0x220c039869d075a 0x194c02f87cb0686 0xb8c58e8c630d06) (w 0x4dc3af817102ea 0x117427e8cc708a6 0xf43ea80390c36 0x9343ee80710f9a)) (q (w 0xe638e805d03ce 0xf43e98caf14d9 0x11c4108836480bf 0x17c3e58dc1063a) (w 0x1c7401c805d0f9e 0x2fe03887cd03ce 0x321424f82fd0c29 0x36e2978b4d1652)))) (q (q (q (w 0x2fc20685210fb1 0x370419480db05f6 0x1c43e6805f0f96 0x1740f3824d0fba) (w 0x1f4c01c87cf0e3a 0x3a44299405f807a 0x32ac1c5844b017f 0x13fc3af8aef0286)) (q (w 0x1f3c645805f09f2 0x1f4c3ea871d0072 0x79c12687dd007a 0x2ec41b2403980ba) (w 0x1ffc191830f0802 0x11d401e87d3063a 0xe411687cf03ce 0x26d202fc0710f9a))) (q (q (w 0x36e23a850b0a3a 0x36c3ec85911145 0x224c2f28421167e 0x2bbc1c5805f088a) (w 0xf43e984f909fe 0x79c02e824d0fba 0x1f3401c822d0f9e 0x17a4612405f80e2)) (q (w 0x18c06dc32310c2 0x1f3c02e824d0fba 0x8b401e87d300be 0x18e03887cd0072) (w 0x17c03180db0461 0x9343ee803d0fa6 0x1f3c0f3847500ba 0x1c43e68039045a))))) (q (q (q (q (w 0x143c1c886108073 0x322c05f403d8966 0x17626f88910286 0x196a02fc1430895) (w 0x13f46cb40398072 0x1c62658be280c7 0x97a06dcaaf0861 0x13fc52641b38712)) (q (w 0x84627f821a83cf 0x86e27c84ff16ad 0x3544116c5f30071 0x300c40d4231906a) (w 0x1edc2a185f11056 0x8c641a88370462 0x20ac126c4af0c2d 0x15ac40d86030c5a))) (q (q (w 0x1644118882d0be2 0xb1446b8835106e 0x62118c2e9106a 0x2bc217ac3f107c6) (w 0xb434942fd8292 0xc9605780ce8643 0xda2195c50315a1 0x2dec37142998532)) (q (w 0xd2650e8a20867b 0x2dea1c8c4c90629 0x140431243a982be 0x12bc5da8b20878b) (w 0x4b408d86e287c7 0x14040cb83be87e7 0x17946ca842c832f 0xa92208c4af12ea)))) (q (q (q (w 0x115a0fec27d03fa 0x1324461442f8a02 0x326c04886e28887 0x2db474b44a59792) (w 0x223c25b8990896b 0x13c02e8cac89e7 0x224428a887b075e 0x3a440ba84df17f6)) (q (w 0xdd46778db48a3b 0xcdc2bd836c8a43 0x13241c88cf9006a 0x150e18984650802) (w 0x153e0b281630dc5 0x16f62b383371705 0x16fe01c897119c1 0x1746392800b0e4d))) (q (q (w 0x27461f8d410f11 0xc441bb800d08fe 0x176600588288623 0x2c3c94611906e) (w 0x2c3a346218f1e 0x2c62a46538e92 0xbe41b1465b96ae 0x1aee0b281631d1e)) (q (w 0x58c51681f104bd 0x13dc60446d788ca 0x1c762b389cc8df7 0x207a221c4710885) (w 0xa5a39fc82d0016 0x1d1a3afcd5304b6 0x20723b8c4af096e 0x16fc14b477f8016)))))) (q (q (q (q (q (w 0x263c38f45bf8516 0x1e2644b87248f0b 0x20923d6c9b9106d 0x11623e5c731131e) (w 0x40c04347cd854e 0xf2e1e58d268f9f 0x1f4610582bb0555 0xe3a3e9c4871011)) (q (w 0x3bc45747d5895e 0x1f5447d47d981fe 0x1f563e887ef0fce 0x1f8c3edc22b0fc9) (w 0x1ffe5b883048fbb 0x1f5423984670fb9 0x1fca239c7d10fd6 0x15b4301862d15fa))) (q (q (w 0x293c204823e8fbb 0x1f940dc8d8b0a5a 0x33cc115849f0e82 0x1f8c13c86fd131a) (w 0x373c3f585f10bfa 0x1f543ee82c10072 0x8fe3e887ef08e6 0x1eba160c4090a59)) (q (w 0x11ce3f7823f04ee 0x353c3d945fd9d62 0x2bf43e2862d0c1e 0xaf411f85fd0f6e) (w 0x380a2fec27708e6 0x19640c68a9f012a 0x3ac084873d036e 0x9dc38d82bd0bfa)))) (q (q (q (w 0x11cc2f88789047e 0x9dc38d4109845a 0x8fc08484810bfb 0x1f460818da08213) (w 0x42411f827717e2 0x1e843e04109845a 0x1f5601c88150606 0xaf4307862d19e9)) (q (w 0x183c65882968c1f 0x1f5401c882503b2 0x1e32307c7c1104a 0x214713478d83b2) (w 0x1e3424f84948fab 0x17cc2f8860e8fbb 0x426239823f0212 0x5b4307c5f10f95))) (q (q (w 0x4242f98039107e 0x19942f888969007 0x20fc40187310ee6 0x2002401c4730212) (w 0x128c1eb83750fb2 0x1f66288851510f6 0x61a19ec54f0679 0x1c343a9887f836a)) (q (w 0xa5413a8cf301d6 0x1f2c257846f02c2 0x1f040ec85f1104a 0xe441f88031066) (w 0x8fc23981090be6 0xaf43e58038852b 0x20fc2f982950be2 0x1ff214ac10908e6))))) (q (q (q (q (w 0x9dc14a44738c96 0x11ac19b82869007 0x23cc3a242878ad6 0x180c30f8286911f) (w 0x11ac19b8beb08a6 0x2ac440c42878ad6 0x4460888038912b 0x2f940ac809504e5)) (q (w 0x1ed244ec187031a 0x200c2c885f1049a 0x249a126c295047e 0x9dc3dc48038b22) (w 0x934084823f052a 0x8fe18187a08213 0x93608487791b05 0xa5669383fd0bbd))) (q (q (w 0x223e477888f0e25 0x5a23e9c7d31035 0x3c7578a6308ce 0xa52451c109001a) (w 0x289214ac6310796 0x4a1e5c8a3057a 0x30d2457ca4f1946 0x22bc0dc808302ea)) (q (w 0x119c2af83cf177a 0x159431881370796 0x228c15382bd0212 0x11f42de81688107) (w 0x340078169881a 0x133426280128797 0x4241e58082915f 0x149a041c8a3057a)))) (q (q (q (w 0x148a254c1bd0952 0x12a420988b390d2 0x1814233855f177a 0x12a608485650c62) (w 0x17c4254888f0fa5 0x5a42f980390c0a 0x228c15e82a70106 0x20e006800f0212)) (q (w 0x34c20b4c1d91b39 0xff445744a9881a 0x5a461e85270e82 0x5f40bd84a9177a) (w 0x84c14a86031236 0x20c3f185f30072 0x4242b286310be2 0x1ed2041c219001a))) (q (q (w 0xaf415d871b10c6 0x17cc01c81370be2 0x35543db488f8106 0x1d443e9871b0f66) (w 0x3abc53188bd08ce 0x17c42f98039111e 0x59a3a8c1090106 0x20c3a887af0dde)) (q (w 0x20e006800f0212 0x1d4604182890211 0x82c53188bd19a5 0x15943bc87c50576) (w 0x1d440418109111f 0x206447987349147 0x23cc1e58818917f 0x1de441482bd0e6a))))))) (q (q (q (q (q (q (w 0xf2e2f980390be2 0xf2c75788bd117d 0xe445187791052 0x17c404187510be6) (w 0x254c3bb40838212 0x2bd447a88370e6a 0x20c2f887791052 0xf2e08485f30072)) (q (w 0x12223a8c8bf0f89 0xf2e08485410796 0x5c214ac0670529 0x4dc38f85f3192a) (w 0x30f2244c5f10fc6 0x56c69e8bbd07fa 0x35ec03382f90952 0x1204757817d02f6))) (q (q (w 0x15943c184890dde 0x93404181090c62 0xd044b28bf882f7 0x5f630280670c62) (w 0x1b6439088f30da9 0x5f40b183370da2 0x157c2ad80670b6e 0xe41e580830be2)) (q (w 0xaf408485650be6 0x1d92041c2a70576 0x22f4175875d13ae 0xb442af81f51242) (w 0x298c45e829508ce 0x17cc01c80831d5e 0x4242b283cb02f6 0x5ee1568083849a)))) (q (q (q (w 0x5f601c810314f9 0x5f414b81d91789 0x4243bc85f10072 0x5f4502888e82fb) (w 0x17cc01c85f10ef2 0x5ec15d8109049a 0xa5c1758ae482fb 0x1e240ec87790e6a)) (q (w 0x20c62c817d0e36 0x4242f980390be2 0xa22041c17b0576 0x20c0bdc1091392) (w 0x5f62f982c68107 0x5ec15d835d0c05 0x206a126c1090aca 0x263c144c8290d1e))) (q (q (w 0xa9e3478726852b 0x17cc01c82950e6a 0x20c5f585a50ef2 0xa5608485650be2) (w 0xa5444b848313d5 0x20c3bc817b0c06 0xa562f881090aca 0x263c39a82bd054d)) (q (w 0xe414a8289057a 0x1de42f8817b0be6 0x15940418beb0b4a 0x22243a842898212) (w 0x275c4044295895e 0x7d414a87890f6a 0x180c235846f19a6 0x5ec2f980390106))))) (q (q (q (q (w 0x1de42f8824d0aca 0x1f32153c2890212 0x6a60bd80830352 0x157c19b829514f9) (w 0xa9c15e85ff0352 0x9340bd85f30072 0x159404187790be2 0x2ce20d4c2890212)) (q (w 0xc7c59d424d9ac2 0x584756428992da 0xa560bd82bd0106 0xa9e25789d90ed1) (w 0x1c52163c2950106 0x17cc01c82eb131e 0x256a163c2c70106 0xb1e16382d185d6))) (q (q (w 0x5ec4c785f1090d 0x1e22163c083058e 0x5ec16385f112ea 0xbac3b280830c0a) (w 0x271c22742c7845a 0xd7607f80ef0c8e 0x5dc0b8804b1bc1 0x2cfc172858106ba)) (q (w 0x181440d87891042 0x17c44a0878886bb 0xd721e5c17b0106 0x1c7435d435d931e) (w 0xd7422088b10b7a 0x2fac01c85d30796 0xb1c2f985f10bf6 0x5ec04185650b8e)))) (q (q (q (w 0x2802163c1090352 0xe4041835d931e 0x6a431582c70be6 0x19943bb43cb8212) (w 0xa5444b8487906e 0x5ec1e587350be2 0x6a431582c70106 0x373441b40838212)) (q (w 0xe410380828213 0x20a084c1090be6 0x40c1e1417b920e 0x3414020824e8353) (w 0x6ec667808d047a 0x119c2b682c50142 0x81e43a8734811b 0x1c4444a8843011a))) (q (q (w 0x1f14041810904f2 0x201c632408d82f6 0x210c3778206849f 0x1f14046885d049e) (w 0x236116808302f6 0x5ee2f9898f0071 0x23a414385cb1ab5 0x5ec39a82c5014e)) (q (w 0x424046856b084e 0xa0c619820682f7 0xe40bd88431952 0xcdc23580830be6) (w 0xa746158109011a 0x2804084808d0106 0x42626a8dfc811b 0xc520bdc5911329)))))) (q (q (q (q (q (w 0x5d2103c0131b0a 0x5241528cbf009a 0x86407f80ef04fa 0x5240b880830a82) (w 0xa0e116824f8106 0xa1e3bc884f0455 0x379214ac9110105 0x198a143c2870ef2)) (q (w 0x9c430b8b030b2e 0x1574704836a858f 0xac323431586d2 0xa4434c8b4502a6) (w 0x9f41528285051e 0x20c2f8891882a7 0xf0e58c885c850b 0x20ac41d822b0509))) (q (q (w 0x1226444808c8797 0x20c316877d1221 0xba4046455d8ada 0xf2c041855d0acb) (w 0x8c444f880a8797 0x222404687791066 0x15b45f585a50bf2 0xa1a118c4af0106)) (q (w 0x180c28586371806 0xa1411882c50ada 0x1a3c04642878796 0x169411882870ef2) (w 0xf2c142856d17d6 0x12bc57f822a8463 0x2362143c3cb050a 0x17e4143855d88aa)))) (q (q (q (w 0xa5411883cb050a 0xa1e25782848463 0x23214ac2e90105 0x1ca414ac2951cc2) (w 0x33b2143c231050e 0xa1c24482870ef2 0xf2e0078e8c850f 0x26c11c81d1051d)) (q (w 0x115c2ab815b0dc6 0x1de45dc861f08a6 0x180c041827d011a 0x15b4106846f058a) (w 0x17cc01c828705d2 0x115a106c2310106 0x57c371423182b6 0x12262b28082850f))) (q (q (w 0x1de41738b230eb9 0x83610684890106 0xe2143c28708ad 0x8c414345578bea) (w 0xa1e25787668463 0x15963d983030f69 0x2e0a202c40506d9 0x29d41b4456d9ba2)) (q (w 0x19418a433b8676 0x64644431580b2 0x133463584c50b6f 0x16de00e85b68b7b) (w 0x16da160c1b90581 0x6e41608a4f1832 0x207460e882a8b97 0x17fe4c7881a8bf7))))) (q (q (q (q (w 0x17ec116820d049e 0x93e116820d0106 0x15ac73785d31711 0x3418d833a8d77) (w 0x180c35d84188677 0xf1c2af8229014a 0xcec1098e6f1712 0x15ac041829d0be2)) (q (w 0x3c745824e878f 0xa7410983c7170e 0xcec106816d0106 0x2072109c56b0be2) (w 0x24da19dc82b1272 0x93c24487b50ef2 0xcdc19d83c7931e 0x20c106822d063a))) (q (q (w 0x20aa109c5f10426 0x187c046433b8bfe 0x8a4301841985d2 0x395c19b845315d2) (w 0x20c2f88beb049e 0x2ba2127c2130ad6 0x1012244ce570452 0x9e441f4405814a)) (q (w 0x20c174808d0ef2 0x17ec18784050e0e 0x93c109856b045a 0x114a046c083041a) (w 0x122459886030832 0x15ac041808d066e 0x17c42fd408d8426 0x834041829d1856)))) (q (q (q (w 0x30ac1e3808d045a 0x8b4041829d0be2 0x1d9a046c20d011a 0x83404182e7183a) (w 0x21d440d4213845a 0x20c1168213049f 0x99a109c5f1041a 0xf3c1228229121a)) (q (w 0x17c45c38c2b0abe 0x84c19b8ca90ada 0x2342b58083053a 0x84e20085b6811b) (w 0x91604189070459 0x112422383b71691 0x8340a483470a82 0xa0c3da42678106))) (q (q (w 0x99e12282668507 0x11dc23e833b0419 0xf1e116808d08d6 0xf1c0a482670549) (w 0x834041822d04fa 0xf1c20d828284cf 0x11dc106824504ce 0x263c106408d811a)) (q (w 0x2072122c285045a 0x83404185f110ea 0x9161228295045a 0x20c133c2e70ed1) (w 0x10544544245848a 0x9f40ba817100e6 0x9142a082fd0292 0xa0e1168083041a))))))))) (q (q (q (q (q (q (q (q (w 0x8b42f88c1d1011 0x914046820d0106 0x13e42db40838506 0x23616085270f2a) (w 0x19fa106c2a10c25 0x9f40e9894f03ee 0x3984115880a83a7 0x7de2f888091022)) (q (w 0x372a115c24f0e4d 0x17c4730822b183a 0x18b42f980390efa 0x16f2115c5f11232) (w 0x11f431680dd0176 0x1f8c3f587da8177 0x155473082bb0456 0x37631685f103ee))) (q (q (w 0x8ae22984bb1a71 0x93e233824589fa 0x37606e857703ed 0x20a20fbcbc31031) (w 0x16442f88617097a 0x2092141c0dd15fa 0xa0c42e85f11472 0x2f0c3ab428381ba)) (q (w 0x20c14187530e9a 0x207a141c4d301ba 0x37467a42858be2 0xa86175876c852b) (w 0xa5426980831442 0x15466a42fd8c0a 0x20a43e88038878f 0xa5417e85f10be6)))) (q (q (q (w 0x7dc40742fd81ba 0x7de26980dd0106 0xf3e0538d751905 0xf3c3958bc30e69) (w 0x373c2aa851b0a3e 0x7dc2bb847d05fa 0xa0c26980dd0106 0x33245a141f7852a)) (q (w 0xa4446a87348507 0x339c50042fd90ea 0x9f417e43cf85d2 0xf3c11642fd81ba) (w 0x7de06e829503ee 0x171412185a317f1 0xa562068b890bbe 0x36dc3f982fd1051))) (q (q (w 0x22ec01c80dd18c2 0x17c40fb863108fa 0xbf66b7881883ef 0xbf20fbc0dd03ee) (w 0x10475143cf81ba 0x27fc2bb8091047a 0x10616280a71a0a 0x22ca048c6ef1921)) (q (w 0x2443988631081a 0xf3c23e81f715fa 0x101625e88fa8123 0x1bbc42e81b70eae) (w 0x344220cc5f11052 0x20c0048a070086 0xe2004c0a70aee 0x27fc07585f3129e))))) (q (q (q (q (w 0x10400487f30832 0x1cd420c89ff0cbe 0x7dc06e81cd0122 0x27ec004c3cf08fa) (w 0x367c141404181ba 0x24641480438b22 0x291c2f8803910ba 0x1043f982bb0be6)) (q (w 0x1061e7847d01ba 0x37652281f50469 0x24020860506e5 0x74406e41f7845a) (w 0x25a206ec5771aae 0x37211ac47d18c2 0x209417487e30576 0x7dc40f82350c62))) (q (q (w 0x10602083cf0106 0x10206ec9e70fdd 0x77c58d40418be2 0xb8432241f78b2a) (w 0xa0e0418db2846b 0xa0c3d78d2b18b1 0x1122141c0830f76 0x1eec191841b0d02)) (q (w 0xb021b9c71b0106 0xc4c68842c1899a 0x106627c8624879f 0x1ad223bc2fb0781) (w 0x41463d86410b36 0x185c2f2860701e6 0x122613e8615129e 0x122430a83af13e9)))) (q (q (q (w 0x2c2403686b48977 0x5445668acf09c6 0x89c748894315f2 0x23fa036c14102ea) (w 0x9a406541418246 0x322c0a1851c8197 0x117c605854e84d3 0x3fc0b9451b961e)) (q (w 0x13fc511451d80f6 0x149a28fc52b0a5a 0xff4511826d09f2 0x1ed22aac4350a3e) (w 0x32a42b6456b8016 0x17a429a89a28adb 0x160229ac1030bd6 0x124c58b45958132))) (q (q (w 0x17ee13887c08b8b 0x1f0a134c4df04d1 0x15ae23e84710ad6 0xd641ab8e2f1125) (w 0x159c0f54357863a 0xd662f887c283d7 0x1eda2ffc2e70eb9 0x40c730861f908e)) (q (w 0x17c42f987b50072 0x13ec0cf45f38e36 0x197e2dd8622833f 0x31922ffc5ff0f5d) (w 0xb9c3d746818aca 0x48609080388d77 0x19f61c085010cf9 0x1d4668b8dbb0521)))))) (q (q (q (q (q (w 0x2f323bcc4a30a21 0x49c1c8477d85f6 0xc40a547cd88ea 0xab40bf84430f66) (w 0x1f3454f85f50072 0x13f43db826f1a36 0xb4c29186f909a6 0x101c3de84750a3e)) (q (w 0x18bc39e82e70f5e 0xc63da82eb0f8a 0x18bc29184fd0c3d 0x5fc742855482ff) (w 0x5b45e287c50c5e 0xb4e39e80fb1446 0x184a28fc0fb1a2d 0xe22e1c2590b86))) (q (q (w 0xb0c01c41e583ca 0x4a609480388587 0x4c214dc29b0071 0x21bc01c41318516) (w 0x4ae09580388beb 0xe208cc1190071 0x4bc01c4125824a 0x17de14585f6825f)) (q (w 0xe215fc2bf0071 0xacc01c41e983d2 0xad615a80388567 0xb2a166c28b0599) (w 0xa2c16442cb8516 0x187e4cb80388593 0xe23e8c28b18f1 0xa2c09947db9932)))) (q (q (q (w 0x876145821c8267 0xe2423c28b1961 0xa2c6eb486f9496 0x22567548038911f) (w 0x94244fc28b1c3d 0xa2c08e42518516 0xa2e4b98038823b 0xe2252c4a50071)) (q (w 0x23946004039822a 0x17b44d141158616 0x228e01380250862 0x22a64138083103d) (w 0x35f208ac10b0229 0x12dc24448b1823e 0x136c25d850e8913 0x12dc30a85890912))) (q (q (w 0x12ee5e687308913 0x1cc41a380410bf9 0x3ec2ab45898e66 0x22ce13b87c28bfb) (w 0x22ee42d84711491 0x22ea45fc2790e1d 0xfdc10948bb8be2 0x1edc4a987b48427)) (q (w 0x254c41248c38eba 0x230c13b88330ee6 0x10411685b309fa 0x1062c488bb068e) (w 0x5ea2c4ce030f81 0x350c6cc86630612 0x22cc42d417b8b22 0x25dc40b43098082))))) (q (q (q (q (w 0x302c7338d848b67 0x16422c48b388be 0x37c2461c33906ca 0x131456148d59816) (w 0x117c56f48d789f2 0x229e31788a691b3 0x38ba46ec4fd1909 0x1f743ae861d0aea)) (q (w 0x134c6a982eb0b1e 0x46c1bc48e58c0a 0x90c4d348e99816 0x33e4515821291df) (w 0x23943b948f588ca 0x134c232876d1786 0x2ae415848e585d6 0xcdc20088e5109a))) (q (q (w 0x58c36b84fd063a 0x6c2ab8cdd145a 0x23bc2d046d788ca 0x6f401a803b0162) (w 0x146c37f85250dc6 0x11945b084fd11ba 0x110c20086d71cd2 0xeac2c7898a8163)) (q (w 0x155c07586dd0076 0x1754319451b861e 0x23941b683ab0a46 0x155c2f880350076) (w 0x110c058851b061e 0x11945b086d70802 0x110c058851b1d4a 0x11945b086d70802)))) (q (q (q (w 0x2ccc67c833c8163 0x100436b8465066e 0x6f2058c0b1061e 0x149a28dc525019e) (w 0x103c65381bd0c66 0x92c061851b081a 0x127401a803b0336 0xc4c009843f09ee)) (q (w 0x2d842f88d3319ee 0x2c436b8e6908ca 0x7346508720806b 0x237417586dc8337) (w 0x2d8401a87630dc6 0x16da01ac6d708ca 0x32a40dec2ed0b8e 0x39a405880350a82))) (q (q (w 0x2374174884c806b 0x2c601a8ca90fd2 0x185c0f083930619 0x1a8c2c8828f179a) (w 0x16444368d3f0d06 0x155c13e80b11092 0x1fa44228427068e 0x1fa2058c0351952)) (q (w 0x3ac4a742ed85d2 0x1fa42218557061b 0x2c40de451b806a 0x6f628d80b19cd2) (w 0x3941b280590dc5 0x69c360833711ea 0x10041878443037a 0x85a058c4650162))))))) (q (q (q (q (q (q (w 0xeac2d082430596 0x1b8c67b803b0a86 0x2c42a0803501ca 0x230c2ab85f10886) (w 0x69e2328401061e 0x6f61a4894f0fe5 0xc740de89e110b9 0x186c537845909a6)) (q (w 0x155c0588035034e 0x69e232844301d6 0xbe20dec94f1b71 0x5b467b8117039a) (w 0x155c01a81bc842f 0x110c0d388dd01d6 0x7c40d98458834f 0x119473482f502ce))) (q (q (w 0x720b3c1a7006a 0x1194072888d03e2 0x6420b3c167034e 0x11643ac85f102f2) (w 0xbd410b86e305ee 0x33dc0d3854108ca 0x2c40b681cd022e 0x13dc00e40b182ce)) (q (w 0x23742a541679bf2 0x39a40b380350dd6 0x10fc18981a705ea 0x59c37184650162) (w 0xbd4734843f0626 0x59e23281a70162 0xbdc00f8e170399 0x10fc18980350dd6)))) (q (q (q (w 0x69c05882f50aae 0x127201ac16708ca 0x7427b845701ce 0x11940d38e69006a) (w 0x7412f8a28806b 0x132426184650036 0x222457340b1806a 0x2e1400982f91caa)) (q (w 0x13240588e690032 0xd601a849f0986 0xdf2058c2590b3d 0x6ec3ed4167893e) (w 0x64615a8a4282f3 0x20ca0d3c6530ea9 0x2cf433141b384ee 0x7c62788dac837b))) (q (q (w 0x85e66782790e09 0x20cc0938d6b1035 0x20b40b680090dde 0xb1441982170106) (w 0x206a121c4810dde 0x1d2411685f102d2 0x1edc240818d036e 0x241c3f242f58486)) (q (w 0xbd415e82c30693 0xe217ac2430f6e 0x1edc17a80eb11f2 0x1c1201cc00d0486) (w 0x1edc0078c4f04ea 0x316201cc0390136 0x1edc48387e51742 0x3ac4c540398072))))) (q (q (q (q (w 0x12042c882170487 0xe43778833058a 0xe641a822d106a 0x20ac2f882a71035) (w 0x20d210bc8350072 0x255c41a42a7845a 0xbd402182a685eb 0x20cc2ae8b2a854f)) (q (w 0x85c41b82f5054e 0x20d416280391056 0x12bc24a822c842f 0x20ac41a85f11036) (w 0xe610b87b70072 0x39ec40d8d3b1015 0x20c41682bd0be2 0xd2441a82170f6e))) (q (q (w 0x20dc3db82771066 0x63210bc2171372 0xffc06942a78242 0xd260ec8d6285eb) (w 0x1f121d5caaf1999 0xe7426844019112 0x270c4e087e4893b 0x19e0338e8689a3)) (q (w 0x38da278c6b31069 0x17228dc801138e 0x2864222405d9956 0x150e26d85a90652) (w 0x11ce7218e9108e5 0xa60d18029052d 0x68e7228e4903fd 0x184c2f28c6d0eb9)))) (q (q (q (w 0xb8c3ae41ff84b2 0x27140ff86830a97 0x7fe64587bd0f3a 0x2f605e83db0191) (w 0x1dc18083e506a9 0x12ac24b40c98f66 0x198c0c784210c0e 0x1dc05580bd0192)) (q (w 0x9bc171867f0296 0x15540dd875d0df2 0x22845e287c50c5e 0x7fc38d8a970f72) (w 0x1cf43d984270f7a 0x186c0b086ba80ef 0x2ae3ae82eb0f8a 0xd441a780810405))) (q (q (w 0x5c4075843f05f6 0x28ac3e2831d0392 0x142c3de848d190e 0xd43d980ab0e36) (w 0x11746c58a230b8e 0x1f147478e52817b 0x3ac317843f0722 0x11743bd81710a46)) (q (w 0xe42064c407026e 0x58c368817101d6 0x1d7417987af0a7a 0x9b406484fd0f8a) (w 0x11746c58a23017a 0x2f609b80ab0e36 0xe44097812d05a5 0x1ebc0b281630da2)))))) (q (q (q (q (q (w 0x1f143ae826d05e6 0x1c6c22e84fd09f6 0x17f438d412f8156 0x220c37c418f8156) (w 0xff40c7873d00e2 0xd43d9813702e2 0x63e22e80ab0e36 0x63c51180c904d9)) (q (w 0x326055871b025e 0xe04097c4f71a71 0xd422e80bd0192 0x2f430d88c6817b) (w 0x260430d40bd8eba 0x3ac3ae82eb0f8a 0x10fa055c0ab0e36 0x288c05580c98efa))) (q (q (w 0x63e05e87c108ba 0xb1a0ffc477087d 0x80e3de86150c0e 0x2f43e081ff093e) (w 0x63c6c587bb075a 0x1d72055c0ab08ba 0x2ac3db80bd9246 0x22c06080d2831f)) (q (w 0x63c38d89d50376 0xbd2060c3ff0ef6 0x2a7c2ff40d38376 0x6741238032831f) (w 0x63c1c0837701d2 0x34c045809506fe 0x6ec06083ff0ef6 0x127c31484008067)))) (q (q (q (w 0xcc1e883d30a4a 0x31ba019c1bb07fe 0xcc038c07109fe 0xffc038403387fe) (w 0x80c58e844e80e3 0x17ea045cb030f7a 0x12fc3e286631532 0x22c17582e3093e)) (q (w 0x33a465580f901da 0x1c439e83ad0f7a 0x2ac3db80330e36 0x18bc60a40338eba) (w 0x12fc2558b2c80e3 0x9bc03887c51112 0xeb43de82790f82 0x22e01986f90e7a))) (q (q (w 0x2f143e28a990b11 0xce019808b0996 0x155c07585c30f61 0xbec013806f087e) (w 0x1eec191834f06a6 0x104c13686f9190e 0x288c3de83d5080e 0x1edc5e287c50066)) (q (w 0x386437c406f8156 0x1d740db81b90e36 0x1bc29184d300ee 0x288c05587b70f66) (w 0x1f1431785550066 0x48c018406f978a 0x110c075817f0e36 0x321427c875d04da))))) (q (q (q (q (w 0x2f143e2806f081a 0xc60198a23084e 0x1be0758da10251 0x22e3e08a230192) (w 0x22c38d80bd0191 0xc43e080331446 0x2582018c0ab0f6e 0x9c43ae8ce9056e)) (q (w 0x11c43d987bd0f82 0x1edc01884750e36 0x31040d140338156 0x16d43dd83231c8e) (w 0x1f1431786270b4a 0xcc03b84d3178a 0x1ecc23a871b0e7a 0x2ac3db803108e2))) (q (q (w 0x6e461b826c8067 0x340403589ab11ae 0x11d438d8c6f00e2 0x1edc01884710f66) (w 0xa22019c0330156 0x78c40140778c0a 0x191c33580ef0117 0x1cc13886830cfe)) (q (w 0x25840a182e31d22 0x1c6c3de875d19d2 0x2ac3db87b308ea 0xc423880330f82) (w 0xce027864a8063 0x198c1ef83dd04f5 0xb8c055c7ed0d0e 0x2fb42e1887b0ef2)))) (q (q (q (w 0x1ee43de875d09be 0x9ea05ec5570062 0x16442cd85130492 0x1ebc3438dc509a6) (w 0x1edc3de82e70fda 0xc43dc84b7017a 0x13cc38d84b718ee 0x181c3ae80310f72)) (q (w 0x185c58186150bce 0x30601887b9096e 0x23fc3d98425173d 0x134c281850104da) (w 0xb8c17387af1206 0x1ef423181230eba 0x2f43db80310f72 0x9ec55d888281a7))) (q (q (w 0x8945ac85910cf2 0x2e7c309861515da 0x1914343867f0d0a 0x3bc19f87ba8253) (w 0x179c14886b901fe 0x1ef45cf84d30252 0x1ee42e187c50bf2 0x3a4406b833e8253)) (q (w 0x309c3dd81370da2 0x1ef45b588b3161e 0x2f605e87b708be 0x2af466583df04f5) (w 0x134c3bc851510f6 0x4a434387b3017a 0x170c2a586450d0a 0x30439e80d30e36)))))))) (q (q (q (q (q (q (w 0xc43dc87bd0f8a 0x96417281bc817b 0x222430984b30946 0x135c3bc40c18c0a) (w 0x1ee43de80c081a7 0xd642ab80bd0062 0x2c14187c28063 0x1ecc1b980310f6a)) (q (w 0x35e1388662817b 0x27da094c467025d 0xe04094412f859e 0x138c16741298106) (w 0xe0c6c3417f89b2 0x10cc1c68e9c831f 0x14441d885c48347 0x5842ff41bd8a2e))) (q (q (w 0x1b446c88c6e83ff 0x6dc23681ff0696 0x57c45c8c6e83ff 0x4f43ae41ff83fe) (w 0x1ed40ff87b90f7a 0x16c44d741ff8062 0x1a5435486df0407 0x145c09a83df159a)) (q (w 0x1f1459a87bb0a5e 0xc43da87bd05d6 0x91e2e383470882 0x4d45d18acd1611) (w 0xc43da87bd0a2e 0x1f12141c7bb0a5e 0x91c1758283166a 0x91e3ae85c7068e)))) (q (q (q (w 0x2cd4141838702fd 0x171c1a384af1286 0xc43da82eb0f8a 0x21da141c75d0f7a) (w 0x131413682b784be 0x13f43178523099a 0x1ee4232840d18de 0xc22141c77b0506)) (q (w 0x15ec2fc80bb034a 0x131412f8b0b1a42 0x7fc018877b099a 0x69627e84650506) (w 0x1f040d2837d1c09 0x69627e84650506 0x1f040d2840f1c09 0x300c3dc41a58506))) (q (q (w 0x1f0401887b5034a 0x2f320d2cc6f0506 0x7fe0d280310aca 0x1a02141c66115b5) (w 0xb1e01887b5034a 0xb4e0188b1f0f69 0xbce080890f19bd 0x7ce5b48b3703e6)) (q (w 0x10c40b980250871 0x10e433582da85eb 0x7cc17a810103c6 0x14bc1f482d30f7a) (w 0x1ed45b4825b0f66 0xc40d285651652 0x45421c843083e7 0x1ed43de81f30206))))) (q (q (q (q (w 0xb4c01885650f66 0x26620f9c1a50a5e 0x2d0421642db8852 0x2ad414682db85b6) (w 0xa340c885fe851b 0x2ca45b481f30e36 0x69401885650f6a 0x94198897a83e7)) (q (w 0x19bc3548d5f0002 0x2fdc20e83750d2a 0xebc4bd42f58bd2 0x23440c6430186aa) (w 0x6dc2348121054a 0x18ec38d804b009a 0x940f18669181e 0x96c17a830100d6))) (q (q (w 0x17a420f8bf70a72 0x11043da87bd0bda 0x1ee401885650f66 0x6940f982d3058e) (w 0x14c441810c83c7 0x195c3558331000e 0xcc2086c8591b36 0x31c4bd810d0002)) (q (w 0x1aac35f8abf07ea 0x4365b288590d2a 0xa9641e81450f89 0xecc37c8b7d0f89) (w 0x434152834f07b6 0x78c530842d093e 0x11040d087b50f7a 0x1f0401885650f66)))) (q (q (q (w 0xb4c16387b903fe 0x4360d281f30f76 0x1ed45a1828d0f0d 0x4340d280310aca) (w 0x15c45c78294821b 0x148a0d2c0830c62 0xdec262829509f2 0x69413641e3881a)) (q (w 0x17cc28441a58062 0xddc26687390a46 0x10342b881e3034a 0x1f0c31880830ad6) (w 0x1edc01887b50016 0x2f43e141a5821a 0x1edc01887b50016 0x10c11640bd821a))) (q (q (w 0xc43da800b0f86 0x6943e0810d0f6e 0x12bc71440bd817a 0x4343db80bd0f72) (w 0x8b205ec0310f6a 0x1ed400587c319e6 0x43605e873d0062 0x1edc5e28e5b0f89)) (q (w 0x12f44cd41a5821a 0xf5c56482de83c7 0x12c43d985650a2e 0x2f439e80310f6a) (w 0x43412387b683e7 0x1cf401887b50962 0x4363dc81f3017a 0x28e43e241a5834a)))))) (q (q (q (q (q (w 0x1cf401887b50c5e 0x43608681a5017a 0x12f408688fb0f81 0x2f439e80310f6a) (w 0x8045d286708063 0x2f613e800701b2 0x3904151842314e5 0x6961728cb2821b)) (q (w 0xecc2d684eb0775 0x7fe59f858083e7 0xb72100c46506f9 0xca123cb9f044a) (w 0xce1aa834f0046 0x1f8a136c4af1325 0x263c414428d895e 0x1f8c00587e4852b))) (q (q (w 0x34c35885948547 0x8f401842a5870e 0xb1e13b885a847b 0x209a169ce7d1039) (w 0x23c01842dd8f12 0x245538030811f 0xb7e48386ea8013 0xc2184c4b70c2d)) (q (w 0xb841b042398472 0xc740fa8d0e8663 0xd2e0a485590ab6 0x1a121aac1d91b1d) (w 0x1ec21acc2e504d6 0x5dc0b8804b0a3e 0x3f44fe436181f6 0xdce0158e5081fb)))) (q (q (q (w 0x19321c0c4711a65 0x57400f87f50356 0x311c5d0438382b2 0x2c381439182b2) (w 0xe0a1ddc7050e1e 0x16da1c1cba10016 0x1d6a1e8c5010a06 0x5f445e43d384e2)) (q (w 0x2bc436a417d8f4e 0x17d21edc1490062 0xc4310830f120e 0x5f437483db05ee) (w 0xbdc37186e907b6 0x1cea0bec16d053a 0x20f444943db89fa 0xbac17281f1147a))) (q (q (w 0x302431786dd0c0a 0x14e412d8b6507b6 0x142c17d86cb16d2 0xc6c1d0838b0a5e) (w 0x1c7401a86d90dda 0x7c617b84410dc6 0xbda1edc62f185d 0xf6c1f2c6dd1d6a)) (q (w 0xc6422e83170992 0x7c637181f11926 0xb9459d832300ed 0x9cc3028b3f034a) (w 0xc3c36a838b0d96 0x285203bc1f10dd2 0xbdc0e6816d039e 0x387437641a583e2))))) (q (q (q (w 0x694375817d0922 0xddc1a081cf039a 0x7c4374830f0daa 0xbdc03b87ab0c5e) (w 0x13e41c440778dc6 0x1b8c21e8c851532 0xf94238807705ee 0x178203bc077062e)) (q (w 0xc6c20685710746 0x2c3d386310632 0x7c437480770db2 0x44203bc2f70dc6) (w 0xbcc1f1417d925e 0x96c2978b251d3e 0x40c2578432834b 0x2da4594817d034a))) (q (q (w 0x1b8c38e81cd0dda 0xc6417b82fb0d96 0x69636c80770e86 0x1dc3a182fb07f5) (w 0xd420d2c1a50db2 0xc7446680311852 0x73c27a82fb0abe 0x1e8408841f185ee)) (q (w 0x1b540f885690062 0x1d0c17d86e30e3a 0x1a220f8c2f700ee 0xed4179c27b13ba) (w 0x1b2c13986d507d2 0x166c5b4825b0a5e 0xbec03b87431652 0x3178dda))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,31133345105788758139256851),(2,1842018980395655174),(4,9187491920750754308120),(5,8120885333),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(20,238706724914233349),(24,1376296),(25,15089796980401340850194),(26,123709488275657),(27,139649050722388),(28,117658012811350),(30,67076719624269),(31,9408924967160341954722),(32,631424684523265526672542302328),(33,7583998005),(45,51132458672198),(46,32040334685963855008620569),(47,423386198426509337),(48,13825794191),(49,140203907621079),(51,13356163207),(54,33853834095849140107075609),(55,117108257235057),(56,140203907621071),(59,1013418227852689540),(65,2040039),(67,22541666254865),(69,10773407474394526449668),(70,5192928280498714375092290679185553),(71,84121834545192),(72,1144030862041292853),(76,1040429),(85,2150175605558518084886296915148831),(86,42336096854033),(88,802861),(92,72845898136035275568423069),(93,77078208559968936361459869),(94,262474117966281354402810994707),(95,2150190460839210870385625769623570),(96,8523694177),(100,990910679572709489),(101,8818264322897534320774),(102,534852666298923245296348700805),(105,8523620443),(107,4169441591702118301754),(109,262468980880201815603684622340),(110,131953610326070),(112,59929088401428),(113,53332018634781),(122,8523409190181364228249),(126,5704491033),(131,262470492295739760873408970758),(132,53332421566486),(134,2150190459931999902253454249484292),(136,436896446344929305),(138,5704687621),(140,86321663205428),(142,66497266479428222669914165),(144,86321931657268),(146,84122639835188),(148,1121520016971981000),(149,86321663090740),(151,311992929939431371602037162060),(152,5756068780064155664437),(153,954848893111279669),(154,5704917069),(157,9408852905719019888797),(158,58280626528287),(160,7969952819276588228761),(162,1148550411634614487),(165,14647138180724011819012),(167,3099395317540860534790),(168,3911146639524423262233),(169,477429392948502566),(170,16644489336),(179,68010268680579649086038109),(180,46732801286173),(181,382851049645481989),(183,40135865606151),(188,68010047175509187411091508),(189,4169441588953339084844),(190,3800466175631586304025),(191,3911146645023256838175),(199,982956431121395484359771201542),(200,118209782161460),(203,5172559208745083154613084496306308),(204,999920078253678749),(205,65289927016740892275294232),(207,75264524615085071064031439),(209,32039928803547739469324308),(210,954871432696873092),(211,1117010369560412188),(212,508953492036427801),(213,1013427027301343385),(217,131955757334569),(222,794716),(225,1013431976378949785),(226,53332488560657),(227,14026547294),(228,69824156344390),(229,262470492332660276116754890770),(230,1335320),(233,3910970982644939300889),(234,69521167687169556727668870),(235,727939572700690847966047551493),(237,9445818460806795812967),(241,5704810525),(242,95119098552372),(243,77380661380305078804144288),(244,92919806599220),(245,1148550411634614473),(246,3800421121491223126038),(247,139647641436201),(248,69822734757509098136846361),(249,572013783364001862),(251,62129319616557),(252,463901001746030614),(253,9371648620262064889941),(254,2150190451166623618250239922814980),(255,222109872636010),(256,68010268698601747129802897),(257,7424169089927421295561901603405896),(259,65894427121817113412665477),(262,67073766473773),(263,1116962534630088791),(264,77380661380305079072579744),(265,1080987620258488521),(266,1035923583082487942),(267,963854440950579253),(269,9408852910117939150934),(270,8264825944947502260245),(271,972894627433062437),(273,65287897924442826694860933),(274,53331616145439),(275,6510256205),(277,77380661330763833635692744),(278,2039860),(279,3911146640623934971935),(280,8855437073259546484868),(282,213862125592620),(284,8560118003803140194344),(286,1044936279626678312),(287,46734143561769),(288,220459195383852),(289,10000105525),(290,77380661330765482903134408),(291,32040113230451680529973279),(292,262472608100405039658971791377),(294,16949137695868661122944788887098163204),(295,77380661416336625206223048),(296,5030569956677744749795134334468149),(297,102266259734690),(302,53332488699982),(303,8043748802220925706402),(305,1941645),(307,14362001463),(308,3911146640623867781145),(310,59380138156052),(313,80273342496881),(321,436899746692014148),(322,136904633532500),(323,116554742865950),(324,172883715394664809134848451647233558265900),(325,1080950232232017972),(326,954863183070994486),(329,29139474259987),(330,9371900821841197309977),(332,38552297649236088443385209427043041416),(333,846777896022474804),(336,15436079206),(337,963886880704634934),(338,572015433302523921),(339,65288783381671362859958324),(345,101717107875892),(346,101717107744820),(347,631415314462674765064131125410),(351,101716168220724),(352,9445746394416463192209),(353,136901614051380),(355,136355548954665),(356,1116994424628641845),(357,1116994424628510773),(358,1116994423688986677),(359,3911124124275401392159),(360,16711147604),(361,1008922871139590228),(362,1013422626637553797),(364,1008906377793806361),(365,4021773051423759835157),(366,954863734370238488),(367,6715272442052010745897),(374,126456052047974),(375,1842018978516606982),(376,77380144799411770624311449),(377,277330608913164642105516425232),(378,144296672975921866994661319590047241371688),(379,887298196832829572),(380,896305396087570564),(382,17047289928),(384,382849403935293448),(386,222109872562282),(388,7248551965),(390,9999671349),(392,72846082630497610763542661),(394,574474001738252496559116836999),(395,569512871630930422175629639705),(400,262470492258846274375459053589),(402,7674552679528794226821),(405,9408956492909435781240),(408,3910957465796864040964),(413,8265105231896140750873),(414,72544072545535533589348484),(415,32040334510299826618515460),(417,1035941177416278150),(418,1035945575865442438),(420,3959857193),(421,8781695141198728454169),(426,7248191529),(427,8892393603554338185319),(428,224858651574313),(429,277320633319626784776481013769),(430,9372067455027410018329),(431,66498890031626076663390340),(432,477410699505770500),(440,391858250309730311),(441,25388807397082652425232390),(442,1837526928123871308),(444,923326993851793540),(446,68010268698602296885616785),(447,932334193106534532),(448,1013427027636887685),(449,557128332012102706636218376220),(450,986377388634980484),(451,6510190609),(455,136901412159542),(456,74961223059837116264530052),(458,6174646341),(460,14942340133497879494687),(463,1144051206966157438),(466,8117540287063126081677),(468,1040450275608043655),(469,2150145891370613295961525780004868),(473,8523489359),(476,314470623664994976676645617668),(477,1117010369560313872),(479,7933005284632488460420),(480,7584145476),(481,139654083772471),(482,140754602909911),(483,32039153918684608040599591),(485,100065759912069),(486,101553901355201108105560080),(487,4706088545755149238312969694134405),(488,1148549861341847756),(489,4169441595551348596767),(493,77077913344507014826090704),(500,463924642991120452),(503,9150287705672744869909),(504,1013430327178879111),(505,1080981019094589574),(514,7583997981),(520,6510256181),(522,1769943792292634630),(523,17614360175956980680732999140562345988),(524,140754602959067),(535,1148538315999994006),(538,77380144799408472895103136),(545,1013427027905683604),(551,2271892345193592185211481130942468),(554,6510256201),(569,2292174759634386205337514317889554),(578,14462711263036438806534),(579,1144031961552789589),(580,436896996302168093),(585,778331),(586,6174449705),(590,1008927827197304988),(594,594276508784246998313030852660),(596,5192893615759762727192692924874888),(602,3911146643373519216660),(605,131951596437528),(616,117659958190103),(632,1117010363385913439),(633,53329870954521),(634,108312969494662),(642,9408911457463119298766),(652,140203706294489),(653,1842020079907446809),(654,328791911534084101),(656,1010278759624158794880123502609),(660,77380144799411771899355281),(664,17113669727),(665,262474421489161483201370275844),(666,54431530262553),(670,1040450275608289415),(671,62128581681225),(673,508963389251969103),(679,1080982120351064196),(681,56630687752199),(683,1744948),(688,9408924972660920205478),(689,67625804152854),(694,574474001996506921287833665669),(700,1148540514956050595),(702,8523751516),(703,549501282986606650),(704,222109872504876),(705,131948576776265),(707,7181492294),(709,391835709247488007),(710,10847149424589366689798),(716,508966687317016634),(721,15906472108),(727,110621398517234025747955790),(728,1648386740367253582),(729,9150485846458861035540),(731,131956026753228),(734,1080987620459790493),(735,954848886466576409),(736,9408920467961177292974),(737,434221),(741,633897843965317322347839201425),(744,963886878691368984),(747,348489191426502552932316040992790936068132),(748,1144030862041358423),(763,16644735029),(768,508967238280945737),(773,16644038776),(774,53332018831433),(775,9187559496188326322229),(776,1144031967324389497),(781,1148541614467752086),(783,851275997957562420),(794,6715317487940734992405),(798,572019281996030039),(799,216055242866692),(800,218254266122244),(801,56630687965263),(802,213862125617196),(803,222652312633348),(804,3318039),(805,224851335888900),(806,7822243730107432730708),(808,3252489),(809,963886878959804444),(812,75263934134592488791523476),(813,8043744303019680432249),(814,136351656697976),(815,140754603090095),(817,3911115110478942519340),(818,53332153114655),(821,3252517),(825,3252519),(826,46732801155092),(828,30240126738437),(829,216061148872748),(830,9408875425917187055816),(831,217710416314412),(833,222108462825516),(834,224857241894956),(837,33851546442841985105575940),(838,277330608654910225073582702608),(839,69826371133527),(840,91816133845065),(841,262470492258846274375459053572),(842,1769972933713313868),(843,53332153114644),(844,3557179437),(845,999917328063995912),(846,1787969185918369801),(847,56631425687559),(848,414377896640176147),(850,311994743623299689876092977225),(851,5167980552),(853,3252551),(854,3318087),(856,1824016129241759820),(858,1783483732595425356),(859,27204004159657834113449988),(860,1148554259925303518),(862,1764777630602415701523805136535556),(864,1040449725718405270),(865,3318097),(866,222109872504873),(867,8214690355266556165292223898001429),(868,999917329072046233),(869,80273342496875),(870,262472305979671137239970709532),(874,900800198816596040),(876,954843394345042004),(877,5704687641),(878,1143994578694602878),(880,20937612838342762561661906167821180946),(881,131951194325124),(884,963850593599782998),(885,819735405523927094),(886,1035908187637710950),(890,3910907919054137384964),(891,657604719426961424),(893,77380144799410672321093833),(895,999917328266616985),(901,50583239294995),(907,53332622827593),(908,31133455808768451700531209),(910,1085494517279514710),(912,684627416702812184),(919,32040297616811680206217222),(924,77380144799410671112659097),(925,139647775719556),(927,1035945576267456614),(929,1008886589873487968),(936,3911115110478942478356),(943,69822545502228),(945,80273342496798),(952,116558702321757),(956,6510329947),(959,1008922872884494423),(960,77380144799410671112683673),(962,6715299443305655746613),(964,1121512867729408024),(965,69521425950597087592112275),(966,990910679571931177),(968,9150598491985956544632),(970,9445746396616225054880),(972,77380661308244735987212448),(973,6174711828),(974,47833654960135),(975,7248552027),(976,4563836969),(977,3911038528941291937796),(978,13503584177088004472902),(980,1787946096174227460),(982,17047404630),(984,3910948458597273616388),(991,123616465476733266517180420),(995,53332488609865),(996,3910948458598683017222),(997,8855392002071988019253),(998,1013427027905290373),(999,382835108136296465),(1000,12685008949),(1001,9187442435589269807188),(1002,8854941606372505362457),(1003,65289853400911829846261893),(1004,262472608248006012196809416729),(1006,118761550422057),(1007,1117012568181407864),(1014,213862125502495),(1018,7268841412844082880644),(1019,9150409303414520447096),(1020,1148541615004549255),(1021,391858252457172999),(1022,1837530777488466007),(1023,4685981959760745586764),(1025,925732),(1026,1116972980930379896),(1027,1144024264971296837),(1033,7379089489384203034644),(1041,463924641380319239),(1048,53332018872340),(1054,8523472967),(1059,8855121764102300934165),(1064,15053020596840490975308),(1066,17047142431),(1072,463922444504809545),(1073,46732801155094),(1074,9150485846462284079186),(1075,9150598490336890331256),(1076,1810559),(1077,136901412511828),(1078,7583735853),(1079,55617007907890002828402740),(1080,3800466176181677580310),(1081,1491071),(1082,46732935602201),(1083,1148536666665377990),(1084,463909248217432086),(1085,6510329933),(1086,262459912903392906076456271876),(1087,65288783368158364753363089),(1088,66498963579883003948712076),(1089,40133852315665),(1090,1966243),(1091,74961886858860704970645526),(1092,1040476),(1093,391859901523484703),(1095,7379400237759766896661),(1096,436896997308620825),(1097,7382818886),(1098,5387052824447534473268),(1099,1121512867729973332),(1100,977365239832772680),(1101,977347096280104984),(1102,534845714311215542739106144369),(1103,5756068781163868618805),(1105,3136185197056112009221),(1106,977365238222061640),(1107,140203907670241),(1108,116556286443604),(1109,16107044919),(1110,70126220757660545743331415),(1111,1013431426018943109),(1112,59243416400322270162124933),(1114,8117540287059971874949),(1115,51683154108442),(1117,8855450582408221589624),(1118,1121528813467541688),(1119,136349106503793),(1120,1116958684124225559),(1122,77380144799411771630887057),(1124,1040432681274515591),(1125,7583998025),(1127,40135731421189),(1129,8560262140434176327816),(1130,5030582340612753309935096401281144),(1131,9408924968811823866001),(1132,1148536116775346377),(1133,7969952819276588228755),(1135,77078171598925696362324088),(1136,10000146485),(1137,1080925489058750487),(1139,6510190665),(1140,4462664967283202742408972254486662),(1141,2150190462048247420007041680424964),(1142,77379554463061318557016224),(1144,532363184033769196465056374879),(1145,382846104058011673),(1147,1040445326731427912),(1148,3557105684),(1149,925788),(1150,8523620381),(1151,7969952819276588228756),(1152,9408956494009484279928),(1153,999917878961954969),(1154,3691421732),(1155,3691421737),(1156,9664716841),(1157,7342632904284024488068),(1159,1824004580007124998),(1160,10200997912),(1161,3557179433),(1162,7821811346604818767897),(1163,53332152672285),(1164,14227767351),(1166,5570469908),(1167,69825498677335),(1168,10201587736),(1170,14646899455855478063108),(1173,684616968859017240),(1174,1121514518205350023),(1175,56629412667433),(1176,1008859098927800340),(1177,7674624745370176069774),(1178,8264573738420567187481),(1179,131955623100457),(1181,8523710556),(1182,436895898602479645),(1183,62128917299273),(1184,8523620437),(1185,6510329941),(1186,972895727079465095),(1187,14966071381),(1188,50583239729172),(1189,131953610039350),(1190,131955757523030),(1191,3691421716),(1192,62128917282889),(1194,46732801286169),(1195,136903559659604),(1196,30240126844950),(1198,1013420427614232709),(1199,8188207149),(1200,47830836387848),(1201,360328107062009881),(1207,50583239802953),(1210,8188076117),(1211,40134926082068),(1214,131954817998920),(1215,22541666271249),(1217,900819986737045558),(1218,4021867639112441888826),(1219,1787969185918402578),(1220,53881573171255),(1221,7248191508),(1222,50583239565337),(1223,53332018634777),(1228,753747),(1229,6174711876),(1231,55617339782617703767531593),(1232,122060287959063),(1234,382836208453279769),(1236,8117414155484079988869),(1238,46732801155080),(1240,391858252256043033),(1241,83019436843078),(1243,1116958684795822165),(1244,14362337366),(1245,66498890031623331374071940),(1246,9999425558),(1247,8855401042259544506421),(1251,47831507476487),(1252,12214853686),(1255,139654083887145),(1256,6174449684),(1259,328791912607957017),(1260,69825498677279),(1261,896269657999400982),(1263,46734143561753),(1264,131953610186864),(1265,17046683703),(1266,17047142526),(1268,46732935602205),(1270,69825498619935),(1271,131956428505129),(1272,74959156884871125974794269),(1275,311992929939422362203222278174),(1276,139653010940109),(1278,5704491028),(1280,139654687866964),(1281,46732801245209),(1282,9371900821838244421657),(1283,4706053878899433496267874852995204),(1284,136355548954716),(1285,136904230830164),(1286,15033172023),(1287,15033876576),(1288,71334740861516989099909253),(1289,47834460495901),(1293,495452589698629654),(1295,47834460299289),(1299,9187564043776003080376),(1303,9150553435095270719608),(1304,3911115110478942380063),(1305,954810955395702807),(1307,7382818854),(1308,8523522077),(1309,109413756493959),(1310,38387490413869084560539692),(1311,56630419439654),(1312,311994743734038696165166759980),(1313,118209849516185),(1314,69826572509222),(1316,118761551200369),(1320,9187528003976283455560),(1321,65289410679057909577621637),(1322,999537),(1323,8523143429417253658646),(1324,7859218300090709098629),(1326,101167352037399),(1327,7969822190145161576581),(1328,46734747705364),(1330,12349530135),(1331,127558852305022),(1332,127005942538415),(1333,262472608284899501991146864644),(1334,463922444504735766),(1336,8855473099851636269140),(1337,463918595878494230),(1339,70125667485965268605272196),(1340,72846340893926240267346056),(1341,1080963973643952151),(1342,17047388244),(1343,7248453661),(1344,17181958255),(1345,131403989049519),(1348,16107307049),(1349,8892344041414824394888),(1350,6912786470),(1351,56630687899686),(1352,72846304040972138493558920),(1353,46734747541533),(1354,72846304040972138493051015),(1355,6510329885),(1356,9408924968811891458255),(1357,13423263816),(1358,2080950),(1361,1824014475477532676),(1364,1148544913673740489),(1365,13745371881479),(1366,1008854150991487001),(1369,62128917225549),(1371,262474420308376188456381071364),(1373,1787959290313760772),(1375,98531217821736868141146180),(1376,53332488708127),(1377,77077913344508114605678737),(1378,25993897505195122300600324),(1379,8855256872091122049049),(1381,69825498669141),(1382,53332421550111),(1383,46731324760083),(1386,16643981367),(1387,1116962534630105180),(1388,25389360799403214108672004),(1391,1148536666665377993),(1393,69826572509254),(1397,3911092573786758963225),(1400,40134926082070),(1401,7932996253789706584092),(1402,9371914363979785339006),(1403,7584104516),(1404,6510256208),(1405,107),(1406,1040497),(1407,876636),(1408,46731995848709),(1409,753723),(1410,684593876161511445),(1413,1040453574210543817),(1414,29139809804293),(1415,999917329072070806),(1416,1153061708514517214),(1417,572010485164662857),(1421,7248601124),(1422,753709),(1423,696397),(1426,56631426293839),(1427,968375087236694163),(1428,7248601156),(1430,4685950425765985746988),(1431,17046528094),(1434,1148550411634532553),(1435,6912401415),(1438,69827176439887),(1439,999469),(1440,490943492177412133),(1441,884804),(1442,222108462800940),(1443,6715299436706505596949),(1445,1153061708514443471),(1447,1153054011328954477),(1448,824249994830913561),(1449,1148550411634417830),(1450,222108462825513),(1452,4649056920024769724446),(1453,1148550411701772486),(1454,74961592143371465166717048),(1455,972895730301067399),(1456,972895730502393991),(1457,631424382328659081766752018552),(1459,40136872239109),(1460,6912770084),(1461,1040453574143418569),(1464,14942434715138039472204),(1465,140202632405191),(1467,122060220317767),(1468,8191322686632289837064),(1472,59380205232205),(1475,70125667485961969869062276),(1477,8191327264457543311495),(1478,8523726942),(1479,1148550411701723343),(1480,53331616145476),(1481,463924644064911433),(1483,6577299529),(1484,130305551278212),(1485,56631224819785),(1486,557139818688925406588511363097),(1487,3911146644472225808428),(1488,824242854582845526),(1491,8264848494286016135264),(1492,936836693155233925),(1493,14228119636),(1494,53331683303455),(1495,1148538315999994054),(1498,50583239335941),(1499,15053020599040051159118),(1503,53332153114697),(1504,53332622778385),(1505,69826572509278),(1507,1035950524204638342),(1509,6174711881),(1510,925764),(1511,16107618416),(1512,65288783381669163501232261),(1513,65288783381671362860032133),(1514,972895730301067417),(1515,7584096285),(1516,53332488675359),(1518,7822077086474584399959),(1519,8486475169636828758150),(1520,508963389319012425),(1522,7969822190145161560199),(1523,8560194581487600410695),(1524,6789226034488081571913),(1526,53332153073695),(1527,9445881502955711430839),(1529,2150168177918503742550628840448004),(1530,1842020078028251140),(1533,6510305367),(1534,7584096333),(1535,477410700311035910),(1537,7584096341),(1538,29139004497942),(1539,572010484829167645),(1540,77380144799411771899830473),(1541,8117540287063193264261),(1542,77077913344508114605703313),(1544,75321446023236),(1545,50583374045257),(1549,118761685901462),(1552,1148544913069760719),(1555,122060287959175),(1558,5704851485),(1560,29138736021509),(1563,8892253969423082332296),(1564,1117020816129196073),(1565,69521425955105635424600198),(1567,72846340934460285912645768),(1568,463918595274121235),(1569,1148550411634614494),(1570,1148539959025393734),(1572,7969961814377993674887),(1573,1121514518004293785),(1574,1040449724912951449),(1576,1148541614467506329),(1577,436896997912944662),(1579,17047683192),(1581,591805464962424588981524570308),(1582,60480052453449),(1583,88859848212345678522023942),(1585,3244124),(1586,6510256196),(1587,981897982155882520),(1588,680100174420918345),(1592,41210611658986026705897795244264685713),(1595,50581092057133),(1597,391858251249369095),(1598,463918596079820822),(1600,9150125540348877152281),(1602,77077913344508114606137545),(1603,1148550411634614491),(1605,51682885181459),(1606,463924642386616327),(1607,9371914347487110922366),(1608,16107167856),(1609,114912388489348),(1611,131956428505156),(1614,69822679785517),(1615,1080973868241920017),(1616,534855082711522775972787028022),(1618,67103352950413652806238343),(1621,50033617788953),(1625,38387305910397901178617900),(1626,46733204037657),(1627,977398225181523992),(1628,136351656640543),(1629,9445854494551147217049),(1630,9150292209824074612856),(1631,3763315956463528099844),(1632,1144037465621504206),(1633,8265109703064537825376),(1634,3910970976595276251140),(1635,1148541614534877319),(1637,277330608654923736974124187706),(1638,382851053202612249),(1640,21762140573662811898560516),(1642,32038674285318795256193030),(1643,1008926177124515936),(1644,32039854985043494433767428),(1646,999917878961954963),(1649,954848886466486293),(1650,572024230469533775),(1652,47830836387860),(1653,64987179116064012466552977),(1656,50583239565341),(1657,5704687645),(1658,17047617648),(1659,990909029500002437),(1662,130857454854183),(1663,5963308230567267200852988780675095),(1665,968375087236694169),(1666,7969822190145161552008),(1668,65289853400915678338285701),(1669,12349530151),(1670,53879626735621),(1672,574473699433001609407595872390),(1673,1906761929699564155888179903250436),(1674,7933059319581075726472),(1675,3557138452),(1676,477413447546486788),(1677,217710416199711),(1678,65289927187904618030112904),(1679,8154397742012795330696),(1680,70125851971423153459634374),(1681,6107603017),(1682,77379554490085665703985309),(1684,572013783632502857),(1685,680100174420942921),(1686,1013398437112299536),(1687,72846304000435343800713412),(1690,10773132750418941878293),(1691,262474420123940274566078980100),(1693,463917495762722857),(1695,884795),(1697,7248502869),(1699,4169450601101000327247),(1700,1035941177416278183),(1701,101167350882324),(1702,46733808017433),(1703,47834460659732),(1705,1040492),(1707,7584145444),(1708,572019281593294921),(1711,10773339929196745785348),(1713,3959857188),(1714,572024229798330447),(1715,9150125540349682556953),(1716,9371648620261259255829),(1717,62129319878729),(1718,794715),(1719,13422813256),(1720,3173168772589912530964),(1721,3910907919053667483652),(1723,508966136890122311),(1724,62129655373895),(1727,32040039506527430614925356),(1728,15033426016),(1729,17047486560),(1730,995412629462950021),(1731,32039928803546089866297350),(1732,3800470672084522532871),(1733,1040455223477985487),(1734,725163659088871452),(1736,1148541614467260563),(1737,123157516910623),(1739,140203907621086),(1740,3911128625126249545772),(1744,7583735828),(1745,725163654659670032),(1746,5704884297),(1749,819702966641926169),(1750,38387896242240906133602348),(1751,12215058456),(1752,8264573738420567326775),(1755,17047142527),(1758,77380439947315850935247001),(1759,5755776010898903588892),(1761,1148538315932745878),(1762,999917329071923353),(1763,972895730299772936),(1764,8302007727800624390277),(1770,6715317451105015078933),(1775,47832312782867),(1776,58277673205766),(1780,3959857172),(1781,8855337958875452915736),(1782,70125999545369695016329352),(1785,423386197420032007),(1786,13220880425),(1787,217710886469663),(1791,69825095983126),(1792,25388475337673277540712452),(1795,8265100695865148883040),(1798,9150485859658302169097),(1800,29139004497928),(1802,74960780054216279444414489),(1803,30240126771225),(1805,5608467797629437927444),(1808,77380661308242536427020448),(1809,6913007695),(1810,67707889638215354966122592),(1814,62129319895119),(1817,25388807397082652290990086),(1818,36558151411977649341178535052953321604),(1819,1842001386330562566),(1821,3800421132488487018521),(1822,8560262142083443753095),(1823,1004359347591520278),(1824,262474421378336889275574009860),(1825,463922444504342535),(1829,15435874359),(1830,15436529766),(1831,8781695141207252517064),(1834,1148541614467653830),(1837,140754602959063),(1838,69520835587228885111464086),(1840,140204444491991),(1841,1013431976379195590),(1842,1040491),(1844,123709488226505),(1845,83014805782536),(1846,50583239565332),(1848,436899746759172127),(1849,2150165698411241641351949769031684),(1853,9408961006403728113817),(1856,46733808017437),(1857,382846104057880593),(1860,59380540809289),(1863,7932987261437885997188),(1864,1677901829),(1865,217710416592940),(1869,15053020599040051101772),(1871,56631425703943),(1872,968374535534575763),(1874,80273342496895),(1881,80273342496823),(1884,3800470679781909323849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c3d5857908a5 0x117c59282f3054a 0x163c2cd8317061e 0x2da40be8b2904b6) (w 0x1b8c0f886ed0a5e 0xbdc17d86cb04e6 0x69437480770e86 0xbda0bec2f7039a)) (q (w 0x34c59641f1839a 0x155a069c605167a 0x6960d282fb0f42 0x137c6558e9117e5) (w 0xac43c1425b8286 0xa960e781370292 0x1b5429783e90d49 0x8dc2b485750dda))) (q (q (w 0xa94084817500d6 0x2d0c12c859b01a6 0xbec36582730dc6 0x7c417b81cf09ea) (w 0xc40be80770e86 0x15d40184077834a 0x5f64d2876281a7 0x84a0d2c71d1109)) (q (w 0x13f410d41cf881a 0x84e316841883e3 0x88a10dc2b51191 0x18bc1084223836a) (w 0x81e09682068423 0x22c2152c5031615 0x11b42524095812a 0xbde04186b885e7)))) (q (q (q (w 0xa2046c1b90119 0x104c2ef4029820a 0x1062fc8040820b 0x228a0f9c32903e5) (w 0x14bc74f43178202 0xb1616280308633 0x15cc018431b8c06 0x7960f280308683)) (q (w 0xc21abc5770061 0x15bc01843898ad2 0xaee15d8030876b 0xc2050c0a10061) (w 0x29c01840a5814a 0x26e04d8030814f 0xc204bc0970061 0x7a401840938126))) (q (q (w 0xae615c803083d3 0xc2159c2b30061 0x82c0184205840a 0x27e04f80308417) (w 0xc2114c2290061 0xafc01842098412 0x8ce1198030857f 0xc211dc23b0061)) (q (w 0x86410a4031846e 0x2a610c80a8842b 0xb2211bc2190599 0x161437042198432) (w 0xb362518ac08593 0x73e23281cf06c5 0x1b8c75280630db9 0xf96105855e87c7))))) (q (q (q (q (w 0xfd623680a706d1 0x1c821fdc2f91b8d 0x1b8c06983f50d36 0x134c03b82f90daa) (w 0x1ac22f86d91286 0x145c1ea836706c6 0xdfc1c281cf19ae 0x1b5437180d306f2)) (q (w 0xfea1b3c07705f2 0x1b6422f836900d6 0xfd43908367095e 0x1b5406981cf19ae) (w 0xde417c86e300ee 0xaba0e7c37f070a 0x34c1b443678412 0x5b40e64379814e))) (q (q (w 0x11b44a3845287eb 0xfee17c800b0dd2 0x11e42ab87dd06f1 0x1dc37183fb0db2) (w 0x169428243fb85f2 0xe140ea86e918ba 0xfec36a854106fe 0x1904749437f8e86)) (q (w 0x77c1b980d9096e 0x366482894f03c2 0x118c331821f07d1 0x17bc4c486e90c0e) (w 0x14bc5cb86cb14e6 0xff625b8e00870b 0xe1206fc0df1332 0x3ac0ef86cb01b2)))) (q (q (q (w 0x253c48281e101be 0x109c297827d1046 0xdfc37580d982da 0x155c3a183fb0daa) (w 0x37c5ad86ec81bf 0x1ba21bfc2f90dc6 0x1694347861d11e2 0xe1630282f90ab2)) (q (w 0xae44cf81d50dd1 0x37c36e80d90dd6 0x3661a3850b0dda 0xe241bf83850db9) (w 0x36628586e301b2 0x328206fc47906f1 0x2b413d43799d66 0x19140a586870732))) (q (q (w 0xb8c2e186830cfe 0x233c1bc86e90ec6 0x6ac00f82730d96 0x1b5406c874308ea) (w 0xfd403b82f901be 0x118c3ee40d98dc6 0xde606c86e901bf 0xb41b883fd0e85)) (q (w 0xa5c2f6828108ea 0x244c3ee87a1092a 0x364213816d03b2 0x1d8a016c55706f2) (w 0x66a06cc6dd13b2 0x5b4234876305ce 0xde60168bdd0dd2 0x1d0c22a83fb0da9)))))) (q (q (q (q (q (w 0x73401686d906f2 0x2c374402d82da 0xd042408a2686f3 0x18ac06c437f858a) (w 0x12bc16283410c06 0xdfc3a185f10db2 0x366371802d100a 0x36424184550da9)) (q (w 0xdfc3a185f10db2 0x36601688050dc6 0x1d0c36a8bbf0db1 0x1204241847b0dd2) (w 0xe16016880508de 0x201415e82df0585 0x1b721fac0d9005a 0x1b64257862b1112))) (q (q (w 0x180c31887430be2 0x2014371838507ea 0x8b440243f5805a 0x1d0a1fec02d07f7) (w 0x12bc09b80eb0cb2 0x304c63e801f0862 0x1b6418181690836 0x1bb416f82bd0be2)) (q (w 0xff42b886d50106 0x201437183f501b2 0x241c65042df805a 0xe141fe82df042e) (w 0x5b401681cd01b2 0xb44aa8720805b 0x299c17c855881b3 0x73636e86e30b6a)))) (q (q (q (w 0x85e50185371a99 0x73c09d8d530db9 0x9b418187430daa 0x85c6798539003e) (w 0xb439081030a6a 0x14468c40d981b2 0x3bc0ec89d71ac6 0x1b2c4bb8af100a3)) (q (w 0x4ee0168721161a 0x1b5410bc45f0fb9 0x4ee06c86d90276 0x73637183890399) (w 0x97407784b319b1 0xc645928d0d1bc2 0x35b40e686ed0a5e 0x1c84365813b0182))) (q (q (w 0x18bc122413b805a 0x1b8c39d845d006a 0x36436c813b0e86 0x1f7475281cc848b) (w 0x4ec3a1845d048a 0x274206cc0d90db2 0x7c21f80fb093e 0xb439080770262)) (q (w 0x3ac67487628263 0x1dc09884cb087e 0x364374802d0e42 0x1ba40168e1a8263) (w 0x2e5c5f9413b81b2 0x111c02f85e9063e 0x220c37b852909a6 0x1b8c36581431956))))) (q (q (q (q (w 0x364374802d0e42 0x3fc23886d50ec6 0x1c8409d80fb003e 0x7fa00fc131005a) (w 0x354c1cb81318d8e 0x18bc36e86051112 0x1b8c365813b003e 0x1ba401687210a16)) (q (w 0xb43908b9d01b2 0x9a4112825a803f 0x53c2f683708277 0xd245aa414f851e) (w 0x1f24077864703ff 0x1482122c9c7161a 0x1a24631827b0966 0x3bc20a86410c96))) (q (q (w 0x96e6b68de101fe 0x96c18c81cd0dd9 0x1b2c06085c3048a 0x1c8400f874304e6) (w 0x7e06c86e9005a 0x1c8400f817d0db1 0x353c36a417d805a 0x5f437582bb117a)) (q (w 0x40c371898f0e86 0x364374801f0db2 0xde20bec02d0e42 0x73600f86d901b2) (w 0x103423e8c5b0209 0x21c3a186f70c62 0x23cc36a8571131e 0x734402808302fa)))) (q (q (q (w 0x36400f86d90206 0xb439080770dc6 0x97203bc3fb003f 0x21e28b83b10926) (w 0x36636c801f0aad 0x4163cf893b13ed 0x5f618c864118c5 0x69437684b501e2)) (q (w 0x2f2c5da86d5039e 0x225422086cb0222 0xf8c3a180d9003e 0x1da0d2c02d0e42) (w 0x7360d286e90016 0x1efc37340d981b2 0xc8c35287a50842 0x6e4545426d9882))) (q (q (w 0x26c59381a484e7 0xae411d41a58572 0xbe615c8d0285bf 0xd2607d8c3106c1) (w 0xd86487870b0c8d 0x62465e833917a9 0xae4053846d02c2 0x3423c83ce86f3)) (q (w 0x29c069836a870b 0x67e233819e879f 0xe665ac83990d05 0x15e06a805701a1) (w 0x5244d8854512b1 0x57406c43f58bd2 0x29ca1fdcd050316 0x295a1fec323147e))))))) (q (q (q (q (q (q (w 0x75a200c20b14ba 0x19cc0a5800100fa 0x1f608980d88003 0x319a0ebc11b01b1) (w 0x30a20cc4c30992 0x306c72e424b8496 0x2840c5441d88b2 0x61c624807c884b)) (q (w 0x297c03ec1610316 0x2d840eb843e8853 0x14c0b941d788be 0x39421f4053809e) (w 0x27c66b87430932 0xda420183f90126 0x361460540e586c6 0x2ebc263819682e7))) (q (q (w 0x3a20cbc8d902e6 0x140417b4195832a 0x21e43f343f98cfa 0x240c18e81371072) (w 0x140c43b8c1b1842 0xfe60fa83f919ae 0x140c216c5b90c51 0x1f741c444319056)) (q (w 0x19f42da85570ab6 0x20ac1fc843119ae 0x155a1fcc81d0e52 0x82c17c44318fba) (w 0x16d41c485da8873 0x352417c8d92887b 0x324c22c8431087a 0x81c21f8cc31732)))) (q (q (q (w 0xfe41bb837b099e 0x1ca4415876b0246 0x24b45d34377903a 0x34fc0bd437b8312) (w 0x58420e417b8b22 0x1076315831a87f3 0x242a037c06f1491 0x2840df443182b2)) (q (w 0x1f5a23bc189030e 0x45c485448d8136 0x58422c848d08ee 0x107223bc7970572) (w 0x3ac52444918682 0xcdc14c4493929e 0x38940724299876a 0x23645d7845908a6))) (q (q (w 0x381c0c440e581a6 0xfea24bca070412 0xf246a444999a12 0x20c48182f91896) (w 0x4940f4829a8793 0x16602c8944824b 0xab20d2c20b0349 0x1a44157416382c6)) (q (w 0x26c3a18159094b 0x20c41c82c5011e 0x6240758a608963 0x20e463e841b026e) (w 0x282c25882c50106 0x17c46d8881c8963 0x203419184b10fce 0x20e2258c0831072))))) (q (q (q (q (w 0x207440680831a56 0x222a263c4b108f6 0x20c41c880d0646 0x11ee258847b103a) (w 0x1f9a258c3c1107d 0xb143b5847b055a 0x39ec258447b898e 0xbec3b582eb1086)) (q (w 0x20e4220800d1a22 0xd5c05382c50106 0x8ea258c47b0906 0x2e1c53b834500d2) (w 0xd5c05382c50106 0x11ec25885f10906 0x39ec6c140698882 0x11ee0348277107e))) (q (q (w 0xaf416189070fcd 0x2072161c06908f6 0xb0c40685f11a76 0x8b4041883900d2) (w 0xb0e622861480d3 0x11ee11d8385092d 0x210424bc5570efd 0xe2411d44b180d2)) (q (w 0xedc22344c78416 0x38fc31443b78892 0x13ee15c82ac89ef 0x13ea282c20b055d) (w 0xff441c4509826e 0x13da1fec1f50416 0x13de1918a1b0b4a 0x14142b0809b0861)))) (q (q (q (w 0x13dc41c8389098e 0x210c3cb850907fa 0x11ea1fec2b91b02 0x229405380d3098e) (w 0x2c40e83fd101a 0x1a442084410f2e 0xa7c08643fd8572 0xff61fe8a0e853f)) (q (w 0x10c653981b110c1 0xa04183859d1989 0xd5445283711ac6 0x1f740ec89130f42) (w 0x11ee1fe881d1076 0xff423d85ed1225 0x125c03488410016 0x1cba1fec0691082))) (q (q (w 0x9dc0a9886d021a 0xbc4528c7b0962 0x325c03785e70bca 0x207441d8a551006) (w 0x20fc2c88d3f0016 0x1a6034884107fa 0xedc41c820b14b9 0x179430386631c5a)) (q (w 0x184c43682b90726 0x12c413b8bcd0c2e 0x20fc2c88d3f1076 0x1a603487e707fa) (w 0x1e00380ef0f61 0x28f44498d7f1719 0x16740ef853a821b 0x5841a18dc2876f)))))) (q (q (q (q (q (w 0x32a1fec5010dfe 0x30ea065c00d012e 0x9b223dc4fd198e 0x2e5c5b383530c86) (w 0x125e29783230e32 0x7400c801301b1 0x4400b801e8027 0x13e400940198036)) (q (w 0x23c04d801e803b 0x12c62c18810811f 0xacc1048165055d 0xabe2fc863882cb) (w 0x1d9427bc4af07a5 0x144e15c8a428a13 0x91a28fc0691055 0x148e2e1852185c6))) (q (q (w 0x14d63b3852991ce 0x35a29cc4d30455 0x239c11282e309b2 0x152e3b38545927e) (w 0xce07b842b0065 0x6f22aacb250cc5 0x4040be4559895e 0x2e6c331455d81e2)) (q (w 0x239c6b682e1173e 0x24643f1455f8b86 0x6f22b4c5130acb 0x388c34a41bd8ee2) (w 0x170c6b6827b0d12 0x14bc05882468ad7 0x239c410876705c6 0x15be2ac8809103e)))) (q (q (q (w 0x7f22b9c3d71ce1 0x170c1708b451546 0x3a241f4898483fb 0xc0c58f8d230a5e) (w 0x20ec3b583e985c6 0x15bc41c881d101a 0x15d615c8d1c8adf 0x15de27e81c30e81)) (q (w 0x15d42bcc0430fdd 0x11a46798577036e 0x7f22bacd91011e 0x15d4725894f01ee) (w 0x10c4194575822a 0x2c57d85750aef 0x277c25d45758ade 0x20522bac5750606))) (q (q (w 0xf8a2bac5750086 0x6dc652818d0136 0x63615f84690242 0x1bd22bdc2e70e6d) (w 0x5dc0b8827100f6 0x1bd44c3867e8b13 0x21241f487728b2b 0x1bca1f4cafb1196)) (q (w 0x4fc487459f8372 0x2b3c34e817702ea 0x2a6a2d0cd1b0d06 0xcfa2d4c80b0322) (w 0xb8c5678b430616 0x20443b2897d04e2 0x15d42d48723102a 0xfa61f4880f0016))))) (q (q (q (q (w 0x15d627e81c30ac9 0x170c07780ff0b29 0x1d9c2cac58905c6 0x209441085a99012) (w 0x15922bac5750e4a 0x15bc1f485750322 0x19ac69a88028b5b 0x1d9c13885891a36)) (q (w 0x20242d687251042 0x15bc1f48575104a 0x184c5f085988aeb 0xb8c2f285e90842) (w 0x207c40d87670862 0xfa42ba8809104a 0x15d6266801287d3 0x16262b7806307d1))) (q (q (w 0xab22d6c00b04cd 0x365c0f882d50706 0x171632980190572 0xa8c2e289df0e4d) (w 0x16244058cf30b5a 0x16b62b7800b07d2 0x1d022d0c2e30b41 0x5c1f145c593fa)) (q (w 0x21ba1f1c01b0022 0x2da432981d10cbe 0x18bc15f8303185a 0xeea2eac00b0f26) (w 0x7c42d082c104de 0x20bc31785f90c4a 0x3f432987690016 0x122c00585d50e4e)))) (q (q (q (w 0x162439f880b0baa 0x15bc2fc800b0b5a 0x13b4352456f87d2 0x14bc5f48b9709d2) (w 0x1f8c3b382b90c32 0x13a648c881b0b8e 0x32ac50d84ed0591 0x3104191814300be)) (q (w 0x206c27487250ece 0x15bc404881f0b12 0xfa61f485c70c32 0x13a628984110fcd) (w 0x13a42b7c4111419 0x16261ee8bac89d3 0x345c09f83171989 0x32d44318acf02ee))) (q (q (w 0x13dc39888470b43 0x17563d4867e8b5b 0x176e394821d0ce9 0x1682274c4e90ab2) (w 0x16b438a45df8206 0x31442bc45ad8e5a 0x97c1fe87408af3 0x6dc19c83331d02)) (q (w 0x14ac1e782fb0742 0x34c3178c3f1812 0x13f400c8579081a 0x212200cc0a708ca) (w 0x3dc08581fd0086 0x42e00c8afb129e 0x18bc29582e71b19 0x644f4810b081a)))))))) (q (q (q (q (q (q (q (w 0x13a423284fd0a16 0x10c398401987d2 0x386070898a8217 0x1c4a199c6db0215) (w 0x39a4679819b115e 0x119438f8b8b19ba 0x13f43178c090db6 0x253c1738b048743)) (q (w 0x13a400c83330742 0x4fc044401987d2 0x5dc14b8171004a 0x3bc07f833e8667) (w 0xb8c68d86510666 0x1d9c1d0c2790667 0x1c9441083470b86 0xfa440f88250ad2))) (q (q (w 0x9c420b43fd8032 0x19e413e894f05c2 0x2d6401287a8882f 0x37a414b81710cfe) (w 0x2aac320402582ee 0x13a668d83330dea 0x358c5a083190d6d 0x2d6413f8d3f1606)) (q (w 0x9407780ff09d2 0x110430c85c31ada 0x3bc0fe40259042 0x7f613e86790522) (w 0xd1c2b48725004a 0x207c1f4881d1042 0x18c1fe40198032 0x13dc3b440198032)))) (q (q (q (w 0x20cc0058025905e 0x15a6005882b07fb 0x20aa101c6e70405 0x176a2bcc00b0ab2) (w 0x642bc45db8a3e 0x17be0db86528af3 0x29c15c8a5307f5 0x1c9c2ef87688be7)) (q (w 0x11fc0db85f28bbf 0x17ee00585768beb 0xf3c2548cf30bdd 0x34c206847f014e) (w 0xfa42fd862f0bbe 0x642bc800b105e 0x15e632682ac8953 0x1de417186430cc5))) (q (q (w 0xb4c5f6887b0b86 0x177e40e88210ece 0x207a2f7c59b0c2d 0x642efc81b0bbe) (w 0xec06a45fb8952 0x103c0dd889d07f6 0x29c23f82790e06 0x168a01dc2b907d2)) (q (w 0x178411e82610746 0x1034069862f187e 0x11fc15c803b104a 0x12a42b283e9014e) (w 0x3bc274403b8bf6 0x50c67485c31d22 0x206c41083470ece 0xec39283e9103e))))) (q (q (q (q (w 0x9ea00cc0190952 0xcb462f403b8d0e 0x23ea130c52f0632 0xafc52187e7051a) (w 0xdd433b8cfe84f7 0x10ac325864702e2 0x2bdc47d8d430616 0x164458f852f0632)) (q (w 0x1ca43b58acf15f6 0x9ee00c827b0ab2 0x9ee13d85591071 0xec409a84d9025d) (w 0x12bc28b85110ee6 0x2c57d8619107e 0x8f40f481cc825f 0x4d615f815f02b6))) (q (q (w 0x4d40c480eb0f35 0x57e053846d057e 0xec40d1c55d0345 0x1c7c185c5171286) (w 0x2bec3f3828d02be 0xcb61598a4282bf 0x5fc1d881a30e29 0x12bc11385170a22)) (q (w 0xbbc428817c82ff 0xc6458f8d4b0202 0xbbe1598d4a8347 0x5f4336842b1abd) (w 0xbbc08083fb921e 0x1dac567852f0632 0x57c196817f0e52 0x641f4812f01a6)))) (q (q (q (w 0x1db2097c27b15f6 0x2bec0978839027a 0x4bc6018a0c825f 0x2c9456682ce827b) (w 0x2bfc424852f0ee6 0x115a0afcb1f095e 0x4d6053846d026a 0x318c34286ab0405)) (q (w 0xec409a872b0a5e 0x144428b8b1d09a6 0x2c0c57f800b068e 0x57c0698619095e) (w 0x3c40be876c826b 0x4d41738bb5096a 0x4f450684af15fe 0x4be097801907d2))) (q (q (w 0x4bc00580251055 0xbec5f38a40804b 0x31945818517163a 0x29c2978b25095e) (w 0x20ac417882d0c32 0x4bc012883301a6 0xc2a012c3e90016 0x20ac0128727095e)) (q (w 0x2c097882d105e 0x240c53f8740804b 0x4be27e8d91031a 0x7d4546831d1ca9) (w 0x1c7c39582b30556 0x4be2328591025e 0xbcc17382791a59 0x4bc48885c7057e)))))) (q (q (q (q (q (w 0x4d627e8902825f 0x64012812f07d1 0x4f631a85c4825f 0xa6c3148a830c3d) (w 0x59c30b415f8516 0x4f44a580dd02cf 0x163206ec16d0b8e 0x18fc0d186711af2)) (q (w 0x1cdc2c88319159e 0x840f4815f0e9a 0x5941598cdd039e 0xd1c57d80fd01ba) (w 0x171c23283e309fa 0x1bcc2c8816681bb 0xb9c23284fd04f2 0x37407e82e70e6e))) (q (q (w 0x6401283e9025e 0x1fbc09a873081bb 0x22aa097c46500c6 0x4be1f4812f00c6) (w 0x33740e781e902bd 0x1d4c5e781650566 0xf8c27e834701fa 0xadc009413588ca)) (q (w 0x11941f184cd098a 0x4f627e862f1812 0x37409780630269 0x376012801907d2) (w 0x4be2fc8a7f034d 0x4ba09ac1b7054d 0x29c15f81350b22 0x76c1b5415f88fe)))) (q (q (q (w 0x20cc069840d0c5e 0x2c23f80a702be 0x59e13382a282bf 0x3c4080852f07f5) (w 0x2c0b382ef0632 0x374416815f0e4e 0x641f4800b004a 0x4400b81cc804b)) (q (w 0x266441840dd8036 0x942b240f1895e 0xbc59286928203 0x2bdc25184b31636) (w 0xd1c47d85910a5e 0x207c412882107d2 0x22a0afc025103a 0x59466e80d90042))) (q (q (w 0xb9c3f687e30cd2 0x13f423282710ece 0x641f4882502be 0x972045c0251042) (w 0x35b405886630966 0x1d9c171852f164a 0x2074012881f1042 0xc74161417d804a)) (q (w 0x10341ed849f1a42 0x34c0be84fd08ca 0x9440f83e90116 0x29c15f81348117) (w 0xc645413588fe 0x33a47488ad90846 0x1d9c001c3190286 0x57c09a87251c5a))))) (q (q (q (q (w 0x206c00c83e90342 0x9440f88250116 0x181c25f8692826b 0x295430b802f1c5a) (w 0x14bc4108af71006 0x7a42bc402f8b22 0xbc3a3415f857e 0xfa41a38825026a)) (q (w 0x94045881b103e 0x4040af823c805f 0x9400c80a7057e 0xbe1f4802f01a6) (w 0xc74883290d79 0xc640d087670286 0x2c468d40039036 0x3b407c86410ece))) (q (q (w 0xbbc18c80030e8e 0xbc39285650a5e 0x94410881f0116 0x2c41540038032) (w 0x96052823c8033 0x1d9c169887b00b9 0x1e3a017c81d1042 0x13dc3b0405d81ba)) (q (w 0x22e3f587ef0fce 0x22a06ec4f70e29 0x147c39440ed8ade 0x10e406e873081f3) (w 0x1ca206ec00315f6 0xc10580dd05f2 0x33343b240dd81da 0x2bec27b8ac5083e)))) (q (q (q (w 0x12c18b829d0882 0x406081817702e2 0x18341818b910755 0xc5c0258101102a) (w 0x40c57d817702e2 0x4d6021883e8203 0x37607680dd0202 0x15a2076c00b07f9)) (q (w 0xb6c5a140dd81ba 0xc0c4a789050203 0x20543f7827d02bf 0x70c085417d8086) (w 0x5f44ef810b89fa 0x17540b8417f81ba 0x5fc08a8d170eca 0x2bec0858103196a))) (q (q (w 0x2c2bb80dd02fa 0xa9446985b681bb 0xed4053846d175e 0x16b4394410b866e) (w 0x21d404541158216 0xcdc1da83e5022a 0x176a045c00301ba 0xb7a045c08b01da)) (q (w 0x3b610583b5014e 0xc06e8aa90aed 0x266a045c08b0016 0x3763f38983051a) (w 0x104440683030201 0x40613e8905129e 0x37408ac20b0ab5 0x22c1c485b50202))))))) (q (q (q (q (q (q (w 0x1e143f340dd8006 0x22c59a80dc8203 0xae415540dd8006 0x82c5a9417d8416) (w 0x37420885da82ff 0x636203801281bb 0x68e1c485b50229 0x514005815f1015)) (q (w 0x68c3f281eb04fa 0x22c06e81450016 0x11543f0408b8006 0x3f43a940dd8fce) (w 0x57e10582aa81fb 0xf740bd41cd8566 0x1f9c14682710a2e 0xc0e68afb0fde))) (q (q (w 0x2cd406e417b8116 0x5ec2da8389022a 0x25f408240dd8006 0xb9c4a1822707ba) (w 0x2bfc2208af912a2 0xa0c17a4105895e 0x20546d2896f0606 0x12bc57f8441020a)) (q (w 0x1cc40368772820b 0x2bfc082810b1806 0x12bc04580030a82 0x1b606e8a0d01ba) (w 0x2b342718ccb0a2d 0x2c7c22a87651286 0x2bfc2e384af1606 0xc0368b35095e)))) (q (q (q (w 0x20ca036c0dd141a 0x134c17b40dd8016 0x6400184af0a22 0x252c5a1401980da) (w 0x2aa40e6898300db 0x41600180190116 0xa7454d88cb1155 0x6400181051552)) (q (w 0x5ee0e68002820b 0x2c08281670116 0x6600c8003114e 0x202419b83b507c9) (w 0x208400187670a8a 0x1952045c019104a 0x416015810f046a 0x207441288210a95))) (q (q (w 0x94381410f8032 0xed408582cb04f2 0x24140e8810f1012 0xc2fc808b0fc6) (w 0x9600c8825103a 0x1a14045c5911a7d 0x412085c7fd0b86 0x43e0ef8105817a)) (q (w 0x2084012810b1035 0x68c00c8825103a 0x9600c85650006 0x28404a83830305) (w 0x262c38181d101d6 0x164413c880305f6 0x68415c805d179a 0x1fec6b94095836e))))) (q (q (q (q (w 0x69c07988cf0ece 0x295404a898b0bca 0x314440d859110da 0x20842fc80ed1012) (w 0xc00c8825004a 0x208455485a8812b 0x1c940018825004a 0xa3a012c019012a)) (q (w 0xc422481d10bda 0x1ac66883b5009e 0x258474880ef1012 0x20840a18ce90b2a) (w 0x82c412876704f2 0x1c94012881b0006 0x642b28019012a 0xb9c08a87e2804b))) (q (q (w 0x943b383890b6a 0x15940bd80190006 0x89451840198032 0x256566860d004b) (w 0x27ba076c4f7102a 0x1c2a0b3c0190ab2 0x9dc00c40f781ee 0x13f40e187ee82f7)) (q (w 0x7344d081f8839b 0x1cc20e6c4fd08d2 0x7340e7c8470cea 0x59e0b3801902f6) (w 0x59c00c82771091 0x59c00581b282cf 0x18244ba41678032 0x6462680ec8367)))) (q (q (q (w 0x5ec41f884f02ce 0x5ec5e7817b0ee6 0x190468b8d1a839b 0x5dc09c813f00f2) (w 0x7340e7407982e2 0x2f4c37e413982f6 0x1d4a0e6c2190e82 0x10bc00982d519e6)) (q (w 0x11a411880f502c2 0x4e40bd8bcf09fa 0x3d60bd81cf02ce 0x3d406ec17b01b9) (w 0x4e6220811081eb 0x1fbc08881910e61 0x5ec41f844101ea 0x3d60bd88ab0032))) (q (q (w 0x2a220b3cb010f45 0x2e2c66e86e312ba 0x1dcc0b3881508ca 0x314439884fd109e) (w 0x64628873101fa 0x5ec5e7817b01ea 0x239c12340dd81ba 0x6406e893681eb)) (q (w 0x108c01e853281bb 0x111c22580210bca 0x208409b864d0212 0x1d603a8106807b) (w 0x3f63948aeb0ed5 0x11545aa86c30799 0x2bec2578b03163e 0x10ac14b410784ea)))))) (q (q (q (q (q (w 0x3f60c880fc8213 0x6406e85c7020d 0x125408487a0820f 0x20ec07e410983b2) (w 0x20ac00c810904d6 0x41c507800b020e 0x41e262857481fb 0xd1c7448c39169d)) (q (w 0x3f403180dc8213 0x4262fc810882cf 0xbc40518d1f03e1 0x6ec084880b0f02) (w 0xeec209862f0016 0x37400c82750bf2 0x42607e81670e7e 0x4243938aeb0ed1))) (q (q (w 0x59c005882f04d6 0x1ac18041098032 0x9cc58f83030cc6 0x98c0978d431a7e) (w 0x7ac2ee880b0b1e 0x9ac31781090b6a 0xeec209800b105e 0x6413a85f902ce)) (q (w 0x64207ec0dd01fa 0x207407e88210a6a 0x2022084c0fd0fc6 0x3f43f181090dfe) (w 0x1bd44928d1a8213 0x352c0778767025f 0x17e458682370b86 0x3f439280191042)))) (q (q (q (w 0x3f43f187250272 0x3f440e81090032 0xb3471186628213 0x9ac17180fd1042) (w 0x3bc09741398032 0x21ec09c4167961a 0x207408484d30ece 0x2462084c0fd103e)) (q (w 0xb840e9413981fa 0x42609c810882f7 0xf20e7c0fd0bbe 0x207415a82ad05a6) (w 0xf40178724807b 0x1f8c40d881f039e 0x3f448c80fd0212 0x1c9201ec2f7005f))) (q (q (w 0x53a084c1110322 0x2cd4404414f83b2 0x1d9c17185c301ea 0x207406e802f1042) (w 0x8bc0a741cf81fa 0x134c410876710f6 0x73c40d80fd0032 0x73e07e803d103a)) (q (w 0x6407e81091035 0x26a41c88c708213 0x187c1248703036a 0xad410d812114d2) (w 0x17e4171813b0e4a 0x424220882100ba 0x9ac3b380fd103a 0x145443d849f0946))))) (q (q (q (q (w 0xf426981cf0a22 0xbc40e8019037a 0x3d2017c0fd0fc6 0xba01ec2e304d6) (w 0x374031802f8272 0x127c4cc843081eb 0x6ec4628c0d114a 0x374017862f0a16)) (q (w 0x3f400c82750e06 0x258411081ec8213 0x18415441218286 0xb041c180d10302) (w 0x68416a80b5186e 0xa2068c1bb0826 0x53c536814b035e 0x170c68d80d10e8e))) (q (q (w 0x9d4381882100ba 0x196c1c581210e4a 0x42426984ff09f2 0xbc31781210e4a) (w 0x3f440d801901ba 0x3f440f80f50ece 0x3746cb802e8053 0x19340308ba880bb)) (q (w 0xad40dd82ad0556 0x322c05f805e80c3 0x18439281431956 0xe2c20382750e06) (w 0x13e440d87670cb6 0x17426984ff09fa 0x208406e881f0052 0xa600c802f01fa)))) (q (q (q (w 0x53c2ce80011a35 0x4c40d838b06aa 0x2c4426984ff09fa 0x150400c862f1042) (w 0x1f8c0148767190e 0x607e80dd005e 0x3740178c430051 0x4ba02ec0fd0fc6)) (q (w 0x1c940a18c8b1d22 0x9ac13a870300c2 0x13f4009881b080e 0x402e84d309fe) (w 0x1f8c0148c870ece 0xbc07e882101ba 0x912000c1390032 0x14e449f40198b86))) (q (q (w 0x1f9c3f0800108c6 0x1dca014c2af0fde 0x189426982e7127e 0xa41578a9b141a) (w 0xbe03787ee8053 0x6740df824b019d 0xce422880e904a2 0x12740238365077e)) (q (w 0x3ac0e8843f074e 0x29c2fc894f120a 0x118c0a0830f0aae 0xf142db802f0c4a) (w 0x118c01488d90c72 0xa644280010bf2 0x1d82017c08106b5 0x134c31240478b2a))))))))) (q (q (q (q (q (q (q (q (w 0x2f3c02ec2af127e 0x35a02fca0f1536 0xf74251806185c6 0x134c28a85110e2a) (w 0xe2c398872d0c4a 0x35a040c3c50b6e 0x162405fc2e3059a 0xe2c3f78afb0ec2)) (q (w 0x446c83c50b6e 0x37620b8e4a81a3 0x1dca040c0810e51 0x2bec06882e701ba) (w 0x17e431c8081141e 0x17c2ab800111b2 0xfe2014c0010052 0x1c5202fc4630572))) (q (q (w 0x1cc439180818a8a 0xa457d80011b8a 0x344858b5e81a3 0x75423182b9002a) (w 0x37ac00ac8850002 0x1ca401480d109a6 0x1ec200ac029002a 0x5c40bb813f00f6)) (q (w 0x18e431240d19a2e 0x2fc3b240dd8bf2 0x145443d893f07ba 0x15ac2ab40bf89a6) (w 0x145464f80bf1092 0x406e84d310f6 0x16542ab40e995f6 0x5457d80010ed6)))) (q (q (q (w 0x56074880d107e 0x296422c8d15077d 0x117c15c8161014e 0x127c60581d681d3) (w 0x1ca454b85110e26 0xccc57940f588be 0x31c27984590e6e 0x345c0b88177026e)) (q (w 0x127c21f80eb11d2 0xd1c57d85150a22 0x3d4187845f16c2 0x374269888501d2) (w 0xf142ab85b7061e 0x5446c85f90c72 0xe82063c0010052 0x20fc41c876b04e2))) (q (q (w 0x134c07480f5018e 0x155c2db830f01ba 0xd1c46c8639078a 0x22140148afb002a) (w 0x1d8200ac0010bf2 0x239c290866305c2 0xa62e18d6d1536 0x1b246138343075a)) (q (w 0x21a063c00108c6 0xba043ca97096e 0x2e445bc8027000e 0x157c3b6400787ae) (w 0xa454d82250ec2 0x116a013ca0f15f6 0x2032cd4900ca 0x9e01380dd8aae))))) (q (q (q (q (w 0x6c008801701b1 0x45b98e628023 0x54000845d08f6 0x1f9c2798740802f) (w 0x401a80148037 0x3d617b8017802e 0x7d431485510061 0x10fc17d806d12b2)) (q (w 0x49c6e485b70986 0x3644118808f0f9a 0x5c22e8d8b1cc6 0x407a861b026e) (w 0x1c7c57d804680db 0x5c5b587ef0fc2 0x1cc2023c06d0002 0x407a845d0926))) (q (q (w 0x324a07ec06d008e 0x132c21f85250796 0x3d422e861b16d6 0x1b603680170002) (w 0x1b42cf82790ee5 0xb9c4a780eb0e6e 0x11c07a80fd1c2e 0x1cc457d8080808f)) (q (w 0x1a741a8406d8e52 0x3f62ca876a8103 0x12ec17d8243087d 0x439884190b22) (w 0x4860968a488213 0x4843a2412d8e6e 0x18a2090c12d0b2a 0x1c3405781b90196)))) (q (q (q (w 0x48440a87531106 0x2bec1058b6b16a2 0x186c2a78109026e 0x371407a845d1b16) (w 0x155c0008017008e 0x236c12f40178002 0x117c0b98197077e 0x1d02023c01111b2)) (q (w 0x311472640cb8af6 0x283c06584b70c2a 0x32e229831d008e 0x9e000802708be) (w 0x1d8200dc01b0e3d 0x3d657d87e10a52 0x115c09b8cfd12b1 0x1a084c00108c6))) (q (q (w 0x1c543b280290b86 0x3d457d810905ce 0x5c1c485b50b8e 0x9c507800116d6) (w 0x21c082894e804f 0x2aec4ac4105920a 0x401385568213 0x239c2908714804f)) (q (w 0x27dc5e0856a8243 0x110429080070eda 0x170c00b85c70c32 0x371409088e71ada) (w 0x1e2e18afb0002 0xb8c29783870aa9 0x203c3b287230666 0x2bec2e18d6d000e)))))) (q (q (q (q (q (w 0x1e01380011b8a 0x3bc37a802f02e9 0xbe06885c301fe 0x1c406876b0e52) (w 0x46e280170b8e 0x1c4a003c02715f6 0x127c25b843f137a 0xf540008dc50a2e)) (q (w 0x1ca41a4874a81a3 0xc4c04f836d01a2 0x337409b801f008e 0x117c5878c2708a6) (w 0x371400b800701a6 0x68c0138afb0002 0x42ab8027002e 0x514317822a800f))) (q (q (w 0x1c00fc45d006a 0x1c8a003c001002e 0xbdc063401780da 0x241c38f402795f6) (w 0x142013c007004e 0x1c5788977161a 0x1f82036cafb00a3 0x1c036881102f6)) (q (w 0x2dac0654027804e 0x9e000802708be 0x1b657d803d0e29 0x37140038afb00a2) (w 0x59a028c001004e 0x1d9403cc07904d6 0x371457d80510e46 0x85c0038001004e)))) (q (q (q (w 0x1e8a013c001000e 0x20ec3b58051961a 0x1f9c6e28729018f 0x40138007141a) (w 0x34610b880c8197 0x1c00080270196 0x92013c0010aae 0x11743ee4025859a)) (q (w 0x155c0038001004e 0x49c01640078002 0x283c38b8028804f 0x13f42698afb068e) (w 0x2c9c19e4029800e 0xae40b0820b091a 0x400b801508c6 0xa41a3800709fa))) (q (q (w 0x148c05f8772802f 0x140c28080130716 0xb60038afb068e 0xb43b58595107d) (w 0x2bec00384fd002e 0x1de41eb868c802f 0x4c1c585c30a2a 0x171c57d85030a02)) (q (w 0x1c2698bc1002e 0x118c1bb8476805b 0x421384410e52 0x1dac017800709fa) (w 0xd1c00384fd005a 0x5c2e3802915f6 0x7fa00bc0010aae 0x4c1c58afb0d62))))) (q (q (q (q (w 0x14541eb85030a02 0x134c00b85110946 0xa60008557000e 0x5c00080df0aad) (w 0x1c27e80290e52 0x13f40148017018e 0x2aa00bc0dd000e 0xa616682e30b86)) (q (w 0xe2c269851515f6 0x1c28185010026 0x3a42498760805b 0x1d9438a877308be) (w 0x4400b8001005a 0x34c0538a78805b 0x402f8a9a8157 0xe8c21e405f802e))) (q (q (w 0x133c091843f0736 0x118c28185010026 0x17c0be8a9a817f 0x4c23180ab002e) (w 0x400385030a02 0xac411482ac80bf 0x114402382e70036 0xc3c2018a7906c6)) (q (w 0x1c5439180d308be 0x13f4000802d00be 0x1c28185010026 0x37c000401b802e) (w 0x17e19b8d2e805b 0x400b82170e45 0x42ab801b005a 0x134c01485148037)))) (q (q (q (w 0x140c28080130716 0x5c40880070eca 0xb610585608053 0x1b041b680d30029) (w 0x5c40bb813700d6 0x127c1ea843f01d6 0x6c26985110a2a 0x4c187845f09fa)) (q (w 0x400385030a02 0xd7c474889e818f 0xd8c18a809f073a 0x117c19b86c106d2) (w 0xa2065c011061e 0x204403c4029818e 0x85c00d80170eca 0x42ab80010052))) (q (q (w 0x3a424987e68037 0x400b880d08be 0x6c00384fd107e 0xed406540298022) (w 0x14040098029002a 0x5c00d880d0a06 0x56000800709fa 0x11c0358e110e95)) (q (w 0x34c072872914f2 0x6c406845f0156 0x140400984fd002e 0x5400080070a06) (w 0x400b80d0802b 0x5400384fd0036 0x20a2003c0010aae 0x1ffa00ac4e509ee))))))) (q (q (q (q (q (q (w 0x543bb87671566 0x160c67a8007127e 0x38c3ab4015800e 0x7ec41440179052) (w 0x44c08f86dc8037 0x18041cb87fe8053 0x32e48e893c818f 0x202440a88110a11)) (q (w 0xd3406d4015802a 0x1dda068c51507ae 0x215c3a840db82a2 0x2edc01980dd800e) (w 0x1c42b8517095a 0x1ddc28b848f09c6 0xae442a40df800e 0x12401480e58306))) (q (q (w 0x215c26c86b5031e 0x3540578c8f0eee 0x143438880a1036a 0x37c1ea83ed07ae) (w 0x392014c60d000e 0x1ddc00380dd01d6 0x6d406a80af191e 0xf5c25087110142)) (q (w 0x145428883d507da 0x20a439a860d0052 0xcc3a84029800e 0x145c3068acb06ea) (w 0x2be732803389c2 0x35615c81610305 0x1bca06ecda30ec2 0x3ac17480dd0142)))) (q (q (q (w 0xfb427281a11292 0xa449580af0a1a 0x1360268350815f 0x17ac2d783271b11) (w 0x10ac12b828f0bce 0x14445968d17000a 0xf5c35886e506ea 0x163068acb0a2a)) (q (w 0x1c05780dd965e 0x2eac01480150b8e 0x215c06d40298052 0x13946b840af800e) (w 0x34206dc1030882 0x2bc068c0db165e 0x18340bb807b00e6 0x29f2057c0070206))) (q (q (w 0xa405780db800e 0x2be00382fc8053 0x1c00b40298052 0x3ac05080d4802f) (w 0x1d0438986f11b46 0x139417480e31292 0x37e47e873681ab 0xcc1f6850d01a9)) (q (w 0x37457d8029002e 0x542e38007002e 0x1f1c6c340158052 0x183406888570036) (w 0x338c0bb807b00e6 0x36c0148007002a 0x1d1444780ca802b 0x5601480151012))))) (q (q (q (q (w 0x2bec00380ed0eed 0x34ec4264017802a 0x250400b40299032 0x2bec04a8776802f) (w 0x2724019c015000e 0x13841ac8bb680f7 0xd641ba4095800a 0xd4a065c4d707c2)) (q (w 0x25203ac34f00ea 0x2ddc03a409595f6 0x58426984d70196 0x25407b8b13000a) (w 0x5c2e38afb002a 0x1c52002c07b0066 0xcc00282eb11e6 0x1cda002c0af002a))) (q (q (w 0x1c4f1401785d6 0x1600282e90067 0x1d615d82b90e65 0x3406183250381) (w 0x75451d8b5e80f7 0x1ccc17387f100ea 0x2562208827196e 0x2be39980bf05ed)) (q (w 0x25417383790fe1 0x142c3998775015e 0xac204ac8270eaa 0x25c067807b04ca) (w 0x2dc44081c10816 0x71c05c407b801e 0x82406c819504a6 0x10dc03d82b1040a)))) (q (q (q (w 0x134c0b6850b0876 0x113428185010656 0x894331407b8022 0x1f7c0cc803f04aa) (w 0xfe00888531422 0x28bc03b80650561 0x173c2e9878b007e 0xb8c31286290b72)) (q (w 0x1ec3ba8817086e 0x12dc3aa809502aa 0x12cc25184af104e 0x19c5ef403f893e) (w 0x140c1038a2f08b2 0x10b410340658cfa 0xfc33e806516ba 0x217c413875502aa))) (q (q (w 0x1f7a01fc4af096e 0x2b7c0cb88d511fe 0x196008845f16c6 0xe2417381150fe1) (w 0x19401f87750b6a 0x12bc413849f10be 0xfe30584b70eaa 0x214c171858901ad)) (q (w 0x1fc2033c77510b6 0x23fc51780eb129e 0x11c0cb87df08b2 0x117c175885f15be) (w 0x117c60587750022 0x128c01f8066808f 0x138c030403f8966 0x208425184b3127e)))))) (q (q (q (q (q (w 0x20944048767095e 0x18601f85f1095e 0x153c228809f11a5 0x11ac1ab82bb055a) (w 0x8142e0406787a2 0x355c04f81d10472 0x19c1568adf0a9e 0x20c17387e30576)) (q (w 0x20a42358357104a 0x17c425788a905d6 0xa1a030c061007e 0xaec30140778be2) (w 0x18403b407b8fc6 0x2fbc3014061807e 0x1de31583410576 0x1dc04ac9190519))) (q (q (w 0x18425785f11052 0x12bc01f82d1007e 0x1dd44298024807f 0x209c3aa8047102e) (w 0x20240128766808f 0x12cc02385f11042 0x127c01f84af096e 0xac42dd8214804b)) (q (w 0x37d41b1862308a2 0x189428080130806 0x1f2c3158adf16c2 0xd1c041827714a2) (w 0x5b417387e308d6 0x17c425782eb1052 0x11c01285f10ece 0xfc25784b70966)))) (q (q (q (w 0xb7404a4025893e 0x12cc02380250be2 0xfc24f84af096e 0xfe0da8cea804b) (w 0x58423782bd0851 0x18c437d8128808f 0x32445e182a080c3 0x3984414407789a6)) (q (w 0x2562f8881d1756 0x25204bc62d0f31 0x87447c40af804a 0x11ac4ef880c816f) (w 0x26943f382bb0c06 0x3604421862b0ed6 0x1ca441f80b70682 0x2de01280af0086))) (q (q (w 0x11c0da82750e0d 0xdea05cc76b1b26 0xb1423783c9014e 0xba442140bf82c2) (w 0x11bc1a0841d0197 0x2e409a80bf0fce 0x2de0578025016e 0x242438887cf0e69)) (q (w 0x4c20382c107b6 0x127c0cf863100c2 0x102400940b988ce 0xdf438640bf87fe) (w 0x212469d8275102a 0x119c041807704ee 0x1dc73089ce80ef 0x2dc057849f0172))))) (q (q (q (q (w 0x6dc023887280ef 0x279423380968173 0x1dc0db80470172 0x2a72023c0b7093e) (w 0x4c15d840707b6 0x67c31880610c06 0x3242030c4670682 0x217203bc0610086)) (q (w 0x18403b8e610086 0x127c05780b7008e 0x18625e874a808f 0x12f43ab84bd002d) (w 0x9404a80611cc2 0x11e3058017808e 0x2a643178b1108f5 0xfcc524885a80c3))) (q (q (w 0x217c27e8cc7003e 0x2104413845d008e 0x1c3a00fc017004a 0x4f456188171d06) (w 0x205a03bc4fd0e66 0x22fa04ac7330352 0x1dc42d80950402 0x7c023885f09fa)) (q (w 0x5c0128841093e 0x13f4175885e803f 0x9d438740778eea 0x217c0e1865c812b) (w 0x11a403b85270c5e 0x94420801f036e 0x1f204bc017093e 0x210203ec16d00ea)))) (q (q (q (w 0x2be00b802500ee 0x8c465e821917a1 0x149443383f10386 0x25c04a8469036e) (w 0x5c420801f015e 0x1f204ac49f004a 0x5b403a816114be 0x6dc3ba80951972)) (q (w 0x5c420801f08d2 0x12f4413401f804a 0x1d54012884108ba 0x217a03ec017003e) (w 0x209c01a804700c2 0x1dc3aa807d097a 0x5c0128841003e 0x368442d4061893e))) (q (q (w 0x1d5439980fb00c2 0x1092030c017003e 0x321c33e40778376 0x2a6420684070026) (w 0x37140aa407d87b6 0x217c27e84bd104e 0x7c3aa8061008e 0x5e01280171082)) (q (w 0x180a00fc4af1049 0x4a012c46b06ae 0x19446c8197099e 0x23ea023c01108be) (w 0x19642d8061802e 0x12c32486a102ad 0x40c0bb8863060a 0x5c56b404b93b2)))))))) (q (q (q (q (q (q (w 0x25e00b89d0812b 0xb3435a81b1130d 0x2be28888e70ae6 0x25c07780b78eea) (w 0x205c4208853002e 0x29e419540b98e66 0x5dc09b806b161e 0x117c305885f02e2)) (q (w 0x39b441340cf81f6 0x34c07d8017019e 0x11c04a885e819f 0x209a04ac0cf0eaa) (w 0x2e404a80cf931e 0x256420873300ca 0x13cc3aa40b9858e 0x315a068c8410e66))) (q (q (w 0x1ccc2d98047808e 0x25606880b9012a 0x214c00b80b7102d 0x34404a80ef008e) (w 0x33c05c88410e66 0x94a023c8410e66 0x4430f40958022 0x2e60088a06816f)) (q (w 0x38d2067c0110fe9 0x4474740d18022 0x36e00883be81ab 0x30fa008c0110531) (w 0x36404f823d09ea 0x3ec04b40dd81a6 0x252204bc7550e66 0x263441340e58206)))) (q (q (q (w 0x3b600b888881d3 0x132c03e888910bd 0x3a4023801708ba 0x1ccc00b809700ca) (w 0x19619b856c808f 0x145a03ec117011d 0x141204bc3eb002e 0x144c3f840e98572)) (q (w 0x1252023c04715aa 0x44c0474121802e 0x11a093c18b030e 0x263440e40478242) (w 0x118404b87ca8243 0xf4c3b24129808e 0x202440a8811002e 0x4a6094804708c2))) (q (q (w 0x4a4096c1210e51 0x11c2338461002e 0x4be2f880468253 0x25e02380970c1d) (w 0x5c2f8898d1011 0x25e04b80470e46 0x1d9a072c0e51051 0x39607282eb0086)) (q (w 0x5c072857d0e69 0x263441240e5825e 0x5c07281358e62 0x8744a440e5825e) (w 0x4bc0728e61103a 0x39604b8047002e 0x4e640c857d1029 0x4ee27e862d0455))))) (q (q (q (q (w 0x5c072880d0272 0x25c09480470106 0x3962648012812f 0x2092094c8970fc5) (w 0x4e62f8895108aa 0x4e441f853f1415 0x217209cc047002e 0x4ec47d813d9112)) (q (w 0x11bc04180170272 0x205204bc097008e 0x25e00b809711f6 0x4e617482950e69) (w 0x17c409c80431039 0x12c3f14139808e 0xaec38f87f30fce 0x2bec2f88637004a))) (q (q (w 0x11c04b84410272 0x2946f6404b802e 0xd1c00440a585f6 0x22244c688288273) (w 0x5c02580350272 0x2092025c097008e 0x1cc414e812f158e 0x18dc012412f8096)) (q (w 0x12c09787ef0576 0x4d2097c047012e 0x5c025812f006a 0x183c41f404b812e) (w 0x11c0258e6100c2 0x12c07689ce8097 0x17c413b87ca80c3 0x9dc730883e81db)))) (q (q (q (w 0x11c025806101da 0x18dc004813c8097 0xb14012816d068e 0x18603386fe804b) (w 0x9403088fb179d 0x5c04b804b092a 0x4043f14025808e 0x1864c788088097)) (q (w 0x119c31882e900f5 0x10ca033c341103a 0x22244148103100e 0x222439a407b8be2) (w 0x5c023807b012f 0x3b64c7881e80f7 0x2ba080c98f1231 0x2bec3b389d101de))) (q (q (w 0x11c2f88061131e 0x20c1274061802e 0x1842f8812d0c56 0x11c012807b002e) (w 0x1c945e5872280c3 0x11c00b80610be2 0x17c44c78a7c80c3 0x2634033882880f7)) (q (w 0x210a033c07b0be2 0x4b601a80af9112 0x1ec09688891409 0x94030801700ce) (w 0x19e00b8097008e 0x40402584950575 0x180c2f880170a16 0x19c23585710c56)))))) (q (q (q (q (w 0x12e023802500c2 0x48203dc62b1cb5 0x1ec2f880170096 0x12e023802500ce) (w 0xb9c38f849500e9 0x18ac301804b0e2a 0x1842b8846b00ce 0x12e0128047002e)) (q (w 0x18617589410ecd 0x1c440b082bd10fd 0x7143f980eb1ad2 0x20a43bb82e713a2) (w 0x11bc2f888891032 0xf2417487e680cf 0x19c237837f1086 0x2224014882880cf))) (q (q (w 0xa604180670be2 0xa4033c4950921 0x184414402988de 0x1844a089e280c3) (w 0x251c37f40618be2 0x18409488890fe6 0x2ba014c0290be2 0x19c24a802906fe)) (q (w 0x11c012804b08de 0xca45714017802e 0x40c68b8580804b 0x21c43ba40298d62) (w 0xdd471b8170808f 0x2304025c79d18a6 0x5c41a88530946 0x205c47d885b17fa)))) (q (q (q (w 0x2d0a030c73310b6 0x112a033c5910642 0x164403383dd1aee 0x2fec1a3885302e2) (w 0x216c00b8835131e 0x1ccc25984f11182 0x185c0308017106a 0x11a030c85b0b22)) (q (w 0x5c27840479182 0x3bc3208df680cf 0x1dd40b8879d01fe 0x1ccc42d883510a6) (w 0x20d44608817002e 0x22ea03ac0170e66 0x210442d807511c2 0x33a441a406180c2))) (q (q (w 0x359c4134075802e 0x1ccc00b883500c2 0x20d4023884a80c3 0x1ccc4208017102e) (w 0x1444259804a808f 0x20d442987f10292 0x1ccc00b8779102e 0x82c4ed85608097)) (w 0x137c175804b10be 0x11c1c487750286 0x210400b8061106a 0x478e66)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17114497145),(1,1148544363044741160),(2,64987585124560023428177973),(3,17114521721),(4,9187491920750754308120),(5,8120885333),(8,571993588077164205907767263272),(9,14631420108),(10,64987585124560023427915816),(11,14429388853),(12,477429392814186521),(13,9371900838335818244189),(14,1148541615004565708),(15,1080980466318450781),(18,572019281995948111),(19,959350843269857414),(20,314468809833503159619607240729),(22,77077913376038258323415080),(23,33853833987745155857506329),(24,1044926384022028328),(25,118205956694071),(26,123709488275657),(27,139649050722388),(28,117658012811350),(29,1747458231024025616),(30,477434891714502687),(31,64987179102553213584441489),(32,77078208559968936361394324),(33,7583998005),(35,74961665858255527122214952),(38,328801260268740615),(40,3911038535539032842265),(41,39034340671495),(43,936836693155217543),(44,118761685328007),(45,51132458672198),(46,77077876446460835040862281),(47,72846304000439192561197252),(48,1117024659184746549),(49,140203907621079),(50,70126220946839223790018693),(51,1116958684795887669),(52,123155570753623),(54,684600474573545496),(55,118761551241329),(56,140203907621071),(58,9150125521654360776724),(59,68010047175509187746734120),(60,477410700311126041),(62,7859002108066067292200),(64,14647043595785652609042),(65,2040039),(67,794653),(69,925755),(70,633902377990565719615758114961),(71,689131016530862120),(72,1144030862041292853),(73,110510113611816),(74,12483674284),(76,1040429),(77,84121834528808),(79,110510113595432),(80,84122371432488),(82,70125999545369691593154600),(83,110511187370024),(84,7379346223155702169641),(85,72845750584600684364242984),(86,42336096854033),(88,802861),(91,103915527053364),(92,574469467639090998014450401412),(93,77078208559968936361459869),(94,262474117966281354402810994707),(95,123709689569425),(96,8523694177),(99,314470926191651834207855681609),(100,990910679572709489),(101,139653009899575),(102,534852666298923245296348700805),(103,887309742174822532),(104,4462664967282427898088134754238596),(105,132506789158952),(106,968382234062151812),(107,4169441591702118301754),(108,9798992004),(109,968384434159108228),(110,596755108982805379924951613480),(111,85770430586910),(112,5704687636),(113,53332018634781),(114,1013431426824708302),(116,1040432129505411112),(118,8486457093108999299097),(120,6510256148),(122,900819987542229045),(123,50583239565331),(124,123159664394264),(126,67704015340014234100998169),(130,2150187987074641708900748265586712),(131,123709890871453),(132,14646962521644497838084),(133,508965038519410741),(134,38387305946428347465023532),(135,17614339957920259071857309643702468629),(136,436896446344929305),(138,1071984270166646824),(140,86321663205428),(142,66497266479428222669914165),(144,8265096160925614252057),(146,6936804518167793008680),(147,534845713462651804549718122536),(149,86321663090740),(152,21103969149529490965797280687971311637),(153,954848893111279669),(165,14647138180724011819012),(167,3210111812980435230761),(169,477429392948502566),(170,16644489336),(175,127005942538280),(177,118209849516179),(178,968374534258720808),(180,46732801286173),(181,382851049645481989),(183,40135865606151),(185,7969952819826344042629),(188,68010047175509187411091508),(189,477411800628142105),(190,127005875183656),(191,9408924972109151002664),(198,1085491219885859022),(200,118209782161460),(205,65289927016740892275294232),(209,1148550411634270248),(210,69823399006939383589814312),(211,1117010369560412188),(212,508953492036427801),(213,1013427027301343385),(217,6510256187),(228,69824156344390),(229,262470492332660276116754890770),(230,337596000833251883407731029616001449951248),(241,5704810525),(242,95118829191208),(243,77380661380305078804144288),(244,90718635196456),(245,1148550411634614473),(247,139647641436201),(248,1148541615004549206),(249,69825901289551),(251,62129319616557),(254,477438189041524761),(258,100617059360808),(260,100616522227752),(261,127005875298344),(262,67073766473773),(263,1116962534630088791),(264,9408924968811891384480),(265,140204444491995),(268,1116994424627699753),(271,972894627433062437),(273,7969700589106730508421),(278,2039860),(279,3911146640623934971935),(281,828753601908244520),(284,8560118003803140194344),(285,1044936279760896040),(286,1044936279626678312),(287,46734143561769),(288,220459195383852),(289,10000105525),(292,262472608100405039658971791377),(294,16949137695868661122944788887098163204),(301,2271892348216976685938925897981958),(302,53332488699982),(304,6612793470666557408186180873551897),(307,14362001463),(308,3911146640623867781145),(310,2555860939761960338467015052435460),(313,8892344039765556953224),(322,136904633532500),(324,172883715394664809134848451647233558265900),(329,29139474259987),(333,846777896022474804),(335,262474421378417956817645920260),(336,15436079206),(337,963886880704634934),(345,101717106917416),(346,101717107744820),(348,101717107744808),(349,136901614297128),(354,136901614051368),(355,136355548954665),(356,2555860942179922658159066190389266),(357,1116994424628510773),(358,6510305311),(361,1008922871139590228),(362,1013422626637553797),(364,1008906377793806361),(374,126456052047974),(376,77380144799411770624311449),(379,140203236524254),(382,17047289928),(386,222109872562282),(388,7248551965),(390,9999671349),(392,72846082630497610763542661),(396,6912417799),(397,9445854489604351270952),(400,262470492258846274375459053589),(408,3910957465796864040964),(413,8265105231896140750873),(415,32040334510299826618515460),(416,136905372803112),(418,1035945575865442438),(420,58277673279513),(421,8781695141198728454169),(426,7248191529),(427,136904835670056),(430,9372067455027410018329),(432,14942277077601376845828),(435,828762946817548328),(440,391858250309730311),(441,25388807397082652425232390),(442,1837526928123871308),(447,1121528813467148328),(448,1013427027636887685),(450,574473699359210129510244614277),(452,132506789404712),(455,136901412159542),(458,6174646341),(460,311992929939408845905439670316),(463,1144051206966157438),(466,8117540287063126081677),(468,1040450275608043655),(473,8523489359),(474,128108608430120),(475,6577102893),(476,314470623664994976676645617668),(477,1117010369560313872),(480,7584145476),(481,139654083772471),(483,32039153918684608040599591),(487,72845750562080487002808360),(498,1044962120432017448),(503,9150287705672744869909),(506,3800475183379724541977),(512,69822255308792517060386856),(514,7583997981),(520,6510256181),(522,1769943792292634630),(523,4169441598847400189977),(538,77380144799408472895103136),(540,1040449723704746024),(545,1013427027905683604),(551,2271892345193592185211481130942468),(554,6510256201),(569,2292174759634386205337514317889554),(578,14462711263036438806534),(579,1144031961552789589),(580,436896996302168093),(585,972894625084137525),(586,6174449705),(587,38085295852451925217165337),(588,65289853400928323191906440),(594,6789226060327208804425),(600,131954817982561),(605,131951596437528),(611,8892371076209278255144),(616,117659958190103),(637,100615582826536),(649,118209782161448),(652,140203706294489),(653,1842020079907446809),(654,328791911534084101),(655,123159664861280),(660,477434891714600991),(664,17113669727),(665,262474421489161483201370275844),(670,1040450275608289415),(673,508963389251969103),(681,56630687752199),(683,1744948),(689,67625804152854),(690,14228570196),(701,10469433372),(702,8523751516),(703,549501282986606650),(704,222109872504876),(707,7181492294),(708,62128917176351),(709,391835709247488007),(714,4169441582354591375385),(716,508966687317016634),(720,3911092578733890150420),(728,1648386740367253582),(734,1080987620459790493),(735,954848886466576409),(737,434221),(741,633897843965317322347839201425),(744,963886878691368984),(747,348489191426502552932316040992790936068132),(748,1144030862041358423),(759,753741),(761,65289410674554309950251048),(762,8301940157310250983464),(763,16644735029),(773,16644038776),(776,1144031967324389497),(798,572019281996030039),(800,218254266122244),(801,56630687965263),(806,7822243730107432730708),(817,3911115110478942519340),(818,53332153114655),(828,30240126738437),(829,216061148872748),(831,217710416314412),(833,222108462825516),(834,224857241894956),(837,33851546442841985105575940),(839,69826371133527),(841,262470492258846274375459053572),(843,53332153114644),(844,3557179437),(846,1787969185918369801),(847,56631425687559),(850,311994743623299689876092977225),(851,5167980552),(854,3318087),(856,1824016129241759820),(864,1040449725718405270),(866,222109872504873),(867,8214690355266556165292223898001429),(870,262472305979671137239970709532),(919,32040297616811680206217222),(924,77380144799410671112659097),(927,1035945576267456614),(936,3911115110478942478356),(943,69822545502228),(952,116558702321757),(956,6510329947),(964,1121512867729408024),(966,990910679571931177),(968,9150598491985956544632),(970,9445746396616225054880),(974,47833654960135),(975,7248552027),(976,4563836969),(977,3911038528941291937796),(982,17047404630),(984,3910948458597273616388),(991,123616465476733266517180420),(998,1013427027905290373),(1000,12685008949),(1001,9187442435589269807188),(1002,8854941606372505362457),(1004,262472608248006012196809416729),(1006,118761550422057),(1007,1117012568181407864),(1014,213862125502495),(1019,9150409303414520447096),(1020,1148541615004549255),(1022,1837530777488466007),(1023,4685981959760745586764),(1033,7379089489384203034644),(1041,463924641380319239),(1054,8523472967),(1072,463922444504809545),(1074,9150485846462284079186),(1076,1810559),(1077,136901412511828),(1081,1491071),(1082,46732935602201),(1085,6510329933),(1086,262459912903392906076456271876),(1089,40133852315665),(1091,74961886858860704970645526),(1092,1040476),(1095,7379400237759766896661),(1096,436896997308620825),(1100,977365239832772680),(1101,977347096280104984),(1107,140203907670241),(1109,16107044919),(1110,70126220757660545743331415),(1114,8117540287059971874949),(1115,51683154108442),(1118,1121528813467541688),(1119,136349106503793),(1122,77380144799411771630887057),(1125,7583998025),(1127,40135731421189),(1131,9408924968811823866001),(1135,77078171598925696362324088),(1136,10000146485),(1137,1080925489058750487),(1139,6510190665),(1141,2150190462048247420007041680424964),(1142,77379554463061318557016224),(1145,382846104058011673),(1147,1040445326731427912),(1148,3557105684),(1149,925788),(1152,9408956494009484279928),(1153,999917878961954969),(1154,3691421732),(1156,9664716841),(1160,10200997912),(1161,3557179433),(1162,7821811346604818767897),(1163,53332152672285),(1164,14227767351),(1167,69825498677335),(1168,10201587736),(1175,56629412667433),(1176,1008859098927800340),(1177,7674624745370176069774),(1178,8264573738420567187481),(1181,8523710556),(1183,62128917299273),(1184,8523620437),(1185,6510329941),(1190,131955757523030),(1191,3691421716),(1192,62128917282889),(1194,46732801286169),(1195,136903559659604),(1199,8188207149),(1200,47830836387848),(1201,360328107062009881),(1211,40134926082068),(1215,22541666271249),(1221,7248191508),(1222,50583239565337),(1223,53332018634777),(1231,55617339782617703767531593),(1238,46732801155080),(1240,391858252256043033),(1241,83019436843078),(1243,1116958684795822165),(1244,14362337366),(1245,66498890031623331374071940),(1247,8855401042259544506421),(1251,47831507476487),(1252,12214853686),(1256,6174449684),(1259,328791912607957017),(1263,46734143561753),(1264,131953610186864),(1265,17046683703),(1266,17047142526),(1268,46732935602205),(1270,69825498619935),(1271,131956428505129),(1272,74959156884871125974794269),(1276,139653010940109),(1280,139654687866964),(1284,136355548954716),(1285,136904230830164),(1287,15033876576),(1289,47834460495901),(1293,495452589698629654),(1295,47834460299289),(1303,9150553435095270719608),(1305,954810955395702807),(1307,7382818854),(1308,8523522077),(1314,69826572509222),(1316,118761551200369),(1320,9187528003976283455560),(1322,999537),(1330,12349530135),(1333,262472608284899501991146864644),(1334,463922444504735766),(1336,8855473099851636269140),(1337,463918595878494230),(1341,1080963973643952151),(1342,17047388244),(1344,17181958255),(1348,16107307049),(1351,56630687899686),(1352,72846304040972138493558920),(1353,46734747541533),(1354,72846304040972138493051015),(1355,6510329885),(1356,9408924968811891458255),(1357,13423263816),(1366,1008854150991487001),(1371,262474420308376188456381071364),(1375,98531217821736868141146180),(1383,46731324760083),(1393,69826572509254),(1397,3911092573786758963225),(1402,9371914363979785339006),(1405,107),(1406,1040497),(1408,46731995848709),(1409,753723),(1414,29139809804293),(1421,7248601124),(1423,696397),(1426,56631426293839),(1430,4685950425765985746988),(1435,6912401415),(1439,999469),(1440,490943492177412133),(1441,884804),(1442,222108462800940),(1443,6715299436706505596949),(1445,1153061708514443471),(1452,4649056920024769724446),(1456,972895730502393991),(1464,14942434715138039472204),(1472,59380205232205),(1479,1148550411701723343),(1481,463924644064911433),(1483,6577299529),(1488,824242854582845526),(1493,14228119636),(1504,53332622778385),(1507,1035950524204638342),(1510,925764),(1511,16107618416),(1515,7584096285),(1516,53332488675359),(1519,8486475169636828758150),(1522,7969822190145161560199),(1526,53332153073695),(1530,1842020078028251140),(1533,6510305367),(1534,7584096333),(1535,477410700311035910),(1537,7584096341),(1538,29139004497942),(1539,572010484829167645),(1544,75321446023236),(1549,118761685901462),(1563,8892253969423082332296),(1567,72846340934460285912645768),(1568,463918595274121235),(1574,1040449724912951449),(1579,17047683192),(1582,60480052453449),(1588,680100174420918345),(1595,50581092057133),(1598,463918596079820822),(1600,9150125540348877152281),(1602,77077913344508114606137545),(1603,1148550411634614491),(1606,463924642386616327),(1608,16107167856),(1609,114912388489348),(1614,69822679785517),(1621,50033617788953),(1625,38387305910397901178617900),(1629,9445854494551147217049),(1630,9150292209824074612856),(1631,3763315956463528099844),(1632,1144037465621504206),(1637,277330608654923736974124187706),(1642,32038674285318795256193030),(1650,572024230469533775),(1652,47830836387860),(1656,50583239565341),(1657,5704687645),(1658,17047617648),(1659,990909029500002437),(1669,12349530151),(1673,1906761929699564155888179903250436),(1675,3557138452),(1677,217710416199711),(1681,6107603017),(1682,77379554490085665703985309),(1684,572013783632502857),(1691,262474420123940274566078980100),(1695,884795),(1699,4169450601101000327247),(1705,1040492),(1708,572019281593294921),(1713,3959857188),(1714,572024229798330447),(1717,62129319878729),(1718,794715),(1719,13422813256),(1720,3173168772589912530964),(1728,15033426016),(1729,17047486560),(1739,140203907621086),(1740,3911128625126249545772),(1744,7583735828),(1745,725163654659670032),(1749,819702966641926169),(1750,38387896242240906133602348),(1751,12215058456),(1755,17047142527),(1758,77380439947315850935247001),(1759,5755776010898903588892),(1762,999917329071923353),(1770,6715317451105015078933),(1775,47832312782867),(1776,58277673205766),(1780,3959857172),(1785,423386197420032007),(1791,69825095983126),(1792,25388475337673277540712452),(1798,9150485859658302169097),(1802,74960780054216279444414489),(1808,77380661308242536427020448),(1817,25388807397082652290990086),(1819,1842001386330562566),(1821,3800421132488487018521),(1822,8560262142083443753095),(1824,262474421378336889275574009860),(1825,463922444504342535),(1829,15435874359),(1830,15436529766),(1831,8781695141207252517064),(1845,83014805782536),(1846,50583239565332),(1849,2150165698411241641351949769031684),(1869,15053020599040051101772),(1872,968374535534575763),(1884,3800470679781909323849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c40b8c811069 0x1dd2023c0470e66 0x1d43ba404b845e 0x1ccc3aa80fb00eb) (w 0x14ac692848a80f7 0x20d44b08774812f 0x25a057c733002e 0x1ec0dc8c371202)) (q (w 0x104c305885f0c5e 0x11c057806b1c1a 0x11e0308733002e 0x25e00b820f1069) (w 0x26b40b8816b17e9 0x12e41ba841b0206 0x132c64240af931a 0x19c6cb88408203))) (q (q (w 0x184269809710be 0x1d603a8732812f 0xb4425887b0a65 0x112c3bc8853063a) (w 0x315c07780ff01a6 0x1840238075012e 0x1dd417387f10286 0xb600b88350e66)) (q (w 0xdd428a83af1121 0xb428884b30a36 0x20d442987790eea 0xb63998097002e) (w 0x210422189010201 0x40c4138c57005a 0x11c03d807501d6 0x1002016c73300c2)))) (q (q (q (w 0x45c01340478572 0x20d448b8774804f 0x2f0440b4061802e 0x5c41a877509be) (w 0x2844d9818280eb 0x137c03a870f036a 0xae442587750646 0x5c41a881702fa)) (q (w 0x1843aa812302aa 0x205c429804b005a 0x209a025c017106a 0x20d40258061936e) (w 0xd9c013404b802e 0x1d540da88be80eb 0x11e415c84990612 0xb40aa8591014e))) (q (q (w 0x216c13b804b10b6 0x1ec4a1882680f7 0x1d40c4406780ce 0x34c1c287f700eb) (w 0x5c053817d0572 0x12c23c806702aa 0xb423c87dd005a 0x5c41a80610096)) (q (w 0x12640dd88be8097 0x11d442d82b900c3 0x21040aa802d104e 0x56415640678096) (w 0xae4033807b811e 0x23a033c02d02aa 0x49c24c808f82b2 0xd9c65e4097836e))))) (q (q (q (q (w 0x13ec01641178306 0x232c033412982aa 0x182033c85b102e 0x29c42d82b908fe) (w 0x554025884100ce 0x10144134061805a 0x19c2fa875500c2 0x554025884110b6)) (q (w 0xae403a4061805a 0x12c420815508ea 0x24043124067805a 0x1f34175885f0c5e) (w 0x1dd403080670fee 0xb4025884102aa 0xb40aa82b900f6 0x1d540db811680cf))) (q (q (w 0xae402588411426 0x19c413802d02aa 0x221a08bc017106a 0x55408b813702fa) (w 0x205c0338827005a 0xae403d8017106a 0xd12033c02d02aa 0x28e4105885f00e2)) (q (w 0xc4c02288270472 0x1d5409487f702ba 0x34c2fa8c3f079e 0x19c23f840d014e) (w 0x5c0aa82b900c2 0x1160258841005a 0x15c0614061858e 0x4743e880b31266)))) (q (q (q (w 0x9d40224067835a 0x1ee5098826808b 0x11d421a89011189 0x1c3c03d81bb0c5e) (w 0x21040168835008a 0x18462b87550096 0x15c65e407b802e 0x235c3ef80b500ce)) (q (w 0x844022870f0826 0x1ec62b802d036e 0xb6025884100c2 0x18bc26689011695) (w 0x1ec016879118ae 0xb6025884100c2 0x6dc39c88df05e1 0x12e4718c04808b))) (q (q (w 0xc6a02bc5f10059 0x26fa030c48306ae 0xb400b8bd70be2 0x17c43b888fa80f7) (w 0x1ee03d8753005a 0x1ec3a58cf31415 0xe4393407b805a 0x2ce0418e4c8073)) (q (w 0x30e00b84d11809 0x5c2f881a91035 0x45e00b880b005a 0x1f4a08ec0830509) (w 0xb400b8a130be2 0x12c4194117822e 0x12e0618117002e 0x30e1738a130ecd)))))) (q (q (q (q (q (w 0x17c40618d6b0fc5 0x12c01c802d0166 0x1262059ca9b002e 0x1e22050c1bb0142) (w 0xe401685f11426 0x12e02580b3002e 0x12c2f88cf31049 0x27a4414404b805a)) (q (w 0x28e43f140b385d2 0x4cc02080b30fe6 0xb402b800902da 0x2f3c025834700f6) (w 0x207c51c884c8167 0x2b8c6f483c68187 0x29c441081f7146e 0x30c04880fb1472))) (q (q (w 0xa741a380830012 0xaec301862d0be2 0x246016847d06ae 0x2444128a3910b9) (w 0xaec2f886030c5a 0x12c23e83570166 0x9dc025c07b005a 0x17c40b488248123)) (q (w 0x12e016804b0122 0x20c3a683231b7d 0x4cc02040918e8e 0x18b4048874500c2) (w 0x1d1a020c2e90eae 0x1dc37840618352 0x120463e813704f2 0x20c3a680610e26)))) (q (q (q (w 0xa2030c2bb0e8e 0x263401284b9094e 0x180c31680090eae 0x1843a2847d06ae) (w 0x1d1c02087410576 0x1d3400b874900ae 0x1ec3a7802d0106 0x1d4c13b804b0ea6)) (q (w 0x24c06c40098096 0xb941e34025813e 0xa60fb8ae3148a 0x20e2020c7d30fc5) (w 0x28cc0b8404b81da 0xcea030c057131e 0x263c02b801705a6 0x1ff45fa847280ef))) (q (q (w 0x18407780ff00ee 0xcec041804b1042 0xb44c78057002e 0x18449a881c80c3) (w 0x18602b80170676 0x15c01687890ac9 0x5c07c8c0300ef 0x2f643b9406180c2)) (q (w 0x20fc00b8833003e 0x10200fc06100ae 0x15c01680171232 0xba401440418086) (w 0xa64108083103e 0x18b430182bb0ac9 0xd5c23e80291052 0x15c01680410086))))) (q (q (q (q (w 0x20c1504029803e 0x9dc0144041805a 0x2fc71085bc8053 0x3242021c1b9011a) (w 0x277c40a40618052 0x1ee0148057104a 0x180c15d8a7b02e1 0x40c03d847d06ae)) (q (w 0x5c4198057104a 0xa4030885d0c5a 0x40c47c801f005a 0x1ee0148057104a) (w 0x2360418c7d1091 0x23440a85f313c1 0x1cc41628127026e 0x2ec63e8814811b))) (q (q (w 0x49c09b808d10ba 0x12040418849058a 0x2a22046c731036e 0x217431682130086) (w 0x1cc4240808d00c2 0xa4419882500f6 0x5c0048057003e 0x255c0164009805a)) (q (w 0xa64ef801f802e 0x22f415d88750fc9 0x2419d80291016 0x7c2138017005a) (w 0x7e00f810311f2 0xb41c780571231 0x3fc07788ea8053 0x14440b884b30087)))) (q (q (q (w 0x1d9c16981430ef2 0x20843e9847d103a 0xaec30185f1103e 0x7c04180170052) (w 0xa601680090682 0xa2030c01f1b56 0x204a03dc01f155a 0xa4081807b117a)) (q (w 0x18400482bb003e 0xb644354029805a 0xb400480290c62 0x18c431582d91402) (w 0x186004802d0052 0x12e04185f10095 0x12cc3bc804302e1 0x208453284dd123e))) (q (q (w 0x7c15d898f00ae 0xa431880610096 0x2ba021c02d0012 0x207409084a703e6) (w 0x12c021883b0be2 0x2401680290c62 0xd744214043803e 0xa431580430c62)) (q (w 0x2eaa014c02d0012 0x13ac6b2404380ae 0x274425380ae8097 0x1814020804b0206) (w 0xbac3b7801f0086 0xa402b89148083 0x10e01488f3003e 0x144425985331121))))))) (q (q (q (q (q (q (w 0x2c343b382d31bbe 0x142c02b882117f6 0x7c016811d0052 0x1c0c0dc88ec8097) (w 0x1ac03f8c3f06d6 0x7643b385bf12c2 0x2074315847d081a 0x15c4148a511012)) (q (w 0x7c00485c70096 0x10c020802d0052 0x1e8200fc02912aa 0x7c03b40298bae) (w 0x135426d86a48083 0x12e22a80408087 0x12c07c837f1221 0x5c00f802d0012))) (q (q (w 0x1c7c15d84a480af 0x1cac63e813700ae 0xe4020808306fe 0x5c00f804b01f2) (w 0x632025c009005a 0x12043188dbd0f2a 0x1204318852709f2 0x6dc0f38107036e)) (q (w 0x10411f804a80af 0x18620880408097 0x1de00b801f01f2 0x1dc45e82bb1b5d) (w 0xb4004804b0e46 0x5c014407b803e 0xb400485710106 0x226c318840d03b2)))) (q (q (q (w 0x1c8c03d806101f2 0x5c00f80830e56 0xa601680090096 0x1ce2030c04b05f9) (w 0xba4679874110d2 0x18465d82bd0082 0xa400480770c62 0xe7c65d407b805a)) (q (w 0x2403b863100c2 0x18603d802d0052 0x15e240863100ad 0xdfc025888f11f1) (w 0x1dc03080570082 0x12e01680090052 0x23e203dca930af5 0x32ec15e807b1baa))) (q (q (w 0xdfc03080570096 0x106c01480770c62 0xe4004802d0082 0xd12004c017003e) (w 0x42200bc3631c7a 0x215c0b7867f0e5e 0x241412b82e905c2 0xba439a401f8cf2)) (q (w 0xf0a00fc01f0053 0x32c1a384b1082e 0x187200fc029003e 0x2afa014c5ab09c2) (w 0x1ffc27086ad0726 0x25446ac893f060a 0xd1c2588c9107d6 0x215c2ca8776805b))))) (q (q (q (q (w 0x24fa016c02d10ba 0x1dcc2d38951018e 0xe61a384b105d6 0x170c2ca808b16b1) (w 0xb4258803910ba 0x7e6c1801f068e 0x7c016c9210e69 0x240028828803f)) (q (w 0x9dc060885c8073 0x27bc00f83470962 0x16543b4401f803e 0x241a384b1000e) (w 0xd1c258801f0216 0x170c3ce825a8083 0x7c0038833109e 0x29aa025c0410012))) (q (q (w 0x239c4e387d901de 0x1044198b0d12ee 0x7c003804b0962 0x3f2020c009068e) (w 0x106020883f1076 0x24394805d0e61 0x35c200fc01f0082 0x172c379404181f6)) (q (w 0x165402087370996 0x17e4319827908ba 0x2bf441b40418012 0x232c41440418082) (w 0x2bec00f804115fa 0x151c1e385488083 0x15e10282aa8097 0x24003882f0b29)))) (q (q (q (w 0x10400480070ed2 0xc7c1ec83528083 0x17600586a70d9a 0x130402e869d0d9d) (w 0x295417f86170c0e 0x240058bcd0b22 0x368407d80ef15f6 0x106020801f0a16)) (q (w 0x24020800719e9 0x213c017877280bb 0x17441987d50082 0x1d7c33140418082) (w 0xc8c0f98d290392 0x1c016405d9bd2 0x104030c727005b 0x2bf439840778012))) (q (q (w 0xf6406b407b8082 0x169428c407f8b9a 0xbfc69f860700fe 0x12ec2c88a551492) (w 0x1ec39a8da101d6 0x7c03b800b0e4a 0x10439687310012 0x210c0028836803f)) (q (w 0x10600480011052 0x1de3f280070fe5 0x1ee42680071059 0x393a03fc20b1159) (w 0x2c341264083971e 0x76414989d7010a 0x22e28e83b8810b 0x302046c1cb1681)))))) (q (q (q (q (q (w 0xf541a7409195f6 0x2be0488d808127 0xa04158869d1cd5 0x2ce3af82910cfe) (w 0xc7459f80810cfd 0x3bc21f82fb07ca 0x82c17280b301d6 0x18143b6845d0712)) (q (w 0x1d9c444849f05d6 0x2064ef82eb15f6 0x1a746f0805306a1 0xa5c33f82810a6e) (w 0x1814309875f0522 0xbac040876880a7 0x206057801f10e6 0x20457d817b1391))) (q (q (w 0x2cc14e80848167 0x13bc04540818102 0x1a3c41d40858286 0x3043b5408b8b0a) (w 0x2162e3808515f6 0x14c36385c30b01 0x22241cb8afb05ca 0x21428586050c26)) (q (w 0x1dda040c01f0102 0x210a042c769000e 0xba059c82b000e 0xba05dc5c7105e) (w 0x21405d800710ae 0x21205dc0090b8e 0x2bec02880090102 0x146040801f0176)))) (q (q (q (w 0xd2a040c0810eed 0x4543b040bb8b6a 0xe2404085b50176 0x206028801f0eda) (w 0x1cc2e180ef0d15 0x2584674851d1106 0x7c2e380810286 0x2bec00c407380a2)) (q (w 0x232028c05100e6 0x358c69f8b030946 0xb9419f407384fe 0x14e6f480528103) (w 0x14c07780ff0101 0x23622e83a480a7 0x14457d85c300a5 0x20bc003885680a7))) (q (q (w 0x2ec01780848177 0x2400f85c700a6 0xc8c2c3805c805f 0x96412b8b1a80a7) (w 0x161c07f8c410102 0x125a029c0530646 0x17602985c7129e 0x286c2108b930591)) (q (w 0x5241fa89b114da 0xb22040cc410646 0x29cc50d8421077a 0x2fe620832314da) (w 0x2fc0a384150909 0x171c029805d0102 0x14400f802f0646 0x275a029c977005f))))) (q (q (q (q (w 0x9ac07780ff156e 0x21202ecafb05ca 0x17405d80ff0f46 0xbc02880530012) (w 0x34a428d837480a7 0x258c3218e3b071a 0x9b202ec3230b0e 0xe3402e897701fe)) (q (w 0xc8c71d89630c86 0x171c028802f00a6 0x24030802f803e 0x1814659828880a3) (w 0x176017892080a7 0x68c38f802f1221 0x7c395805d0e6a 0xb4004405d805e))) (q (q (w 0x3ae4739402d8e4e 0x77402d85e30bca 0x24140a68c77041a 0xc8c13e8553129e) (w 0xac14f887c80b7 0x9f42a9894f120a 0x7246948b2c8103 0xd3a05fc32303e6)) (q (w 0x30e1f084b3072a 0x2cdc1478e330521 0x218453685ed0846 0xc8c04380c30086) (w 0x144004800b017e 0x171c017872d00ba 0x2a0462e40c3803e 0x1cd406187290c5e)))) (q (q (q (w 0xbc396801f017e 0x83202ec05d00a2 0xc8c13e805b0ac6 0x1762e1805c80b7) (w 0x2224172839700a5 0x1b402e40539aa6 0x229c394406d805e 0xbc395801f00da)) (q (w 0x14e04c805280db 0x7c2e3806d0e6a 0x7e028802f0e5a 0x2a3c48983071a6d) (w 0x14400f826b125e 0x7e017872d00ba 0xbe2c98b810b99 0x2172028c2e70109))) (q (q (w 0x2bd202ec833000e 0x1b0422f8011013e 0x14bc59282608023 0x210c01a882880db) (w 0x206204cc0071032 0x1d2204fc80b000e 0x5d2061c757000e 0x8f403586790662)) (q (w 0x241416581d104ae 0x31e00485f9053a 0x32e00480910109 0x4600380111051) (w 0x262c6b685890641 0x20cc5fe85911686 0x32c008883702fe 0xed44c780c700ee)))))))) (q (q (q (q (q (q (q (w 0x7c03d80bb013e 0x20a2008c0910012 0x42c22740c78002 0x253c33c82e101de) (w 0x1dca065c5c315f6 0x1d8408580d782fe 0x32c3b2876d0eee 0x2440088afb04d2)) (q (w 0x2c940394011803e 0x2c0c07784b30a5e 0x19c403640739bd2 0x1cc341867b0d5a) (w 0x263c57d85c303fa 0x302036c011003e 0x3a6a039c50b0116 0x190c28a40918966))) (q (q (w 0x32340ba40c189b6 0x38dc3df8bf50bd2 0x12cc25180910a66 0x2bec06080ef01fe) (w 0x7f45ac8de91606 0x1cc57d85c304d2 0x4600f801100da 0x4a036c0350ecd)) (q (w 0x32e00b84f9061e 0x112c2b184ed0afd 0x1fb43278089009e 0x50c65580230b86) (w 0x2bec4b082e319d2 0x51c197402384f2 0x139c2108dff088a 0x132c064404f86de)))) (q (q (q (w 0x31c47084710e6e 0x8c3b280090016 0x22407d8da08113 0x8e0118afd0ed6) (w 0xe5c3028afb0261 0x1302044c8891aa6 0x1a1435786d3009e 0x2c0448de91a2e)) (q (w 0x22246a9839715f6 0x13e57d83490012 0x2bec17185c3089d 0x1dda064c0ef01fe) (w 0x35e3b0876d01ae 0x392c3bb88a70ee5 0x3b6064876501ae 0x253c67480d70ec9))) (q (q (w 0x5fc50740d781da 0x20e44068843107e 0x44011804f01ae 0x390c3d8404f803e) (w 0xa5c0f0866309ce 0x7cc57d8de91a2e 0x2244448d53072e 0x40454c801c8113)) (q (w 0x110c23884cb0eee 0x1d9400ec7730e6e 0x31c07580fb0192 0xc206bc0090016) (w 0x34c01280d90412 0x1cdc1c087730236 0xd243b2801d0ec2 0x253c674829703a2))))) (q (q (q (q (w 0x2bec00580c701ae 0x3243b540d78012 0x8c027808901ae 0x35c498801f0022) (w 0x7c011804f0112 0x1b43b440238022 0x7c027c2eb0eca 0x2d0a044c1030046)) (q (w 0x7c417d8c85129a 0x20dc2388443087e 0x30c04c80c70996 0x2400f8089013e) (w 0x40c07580230022 0x3604059408981f6 0x8c00880090112 0x13e070804e8113))) (q (q (w 0x13a04cc4c301c9 0x3604044801f0046 0x2e3c04c404f8022 0x1c1204cc0d3190a) (w 0x164413c8b43014a 0x2961da8471006a 0x68c00b830f03e1 0x34c2068b8f0132)) (q (w 0x12a00bc471006a 0x29441940c98bd6 0x244a78077002e 0x322052c035106e) (w 0xb8c4c582910b92 0x20cc052807b1a2e 0x1da44a78077002e 0x2405d8035106e)))) (q (q (q (w 0x20a42d08776802f 0x27c05980170002 0x8c044804f0176 0x46004801f0022) (w 0x7c6b780351371 0x444aa8baa802f 0x1f7200bc0af002e 0x162c5ff402388e2)) (q (w 0x22636386c4809f 0x22243098397009e 0x2c410850b0c0a 0x13a011c0230012) (w 0x222052c0231022 0x18144448613072e 0x204428580a50113 0x7c00880170046))) (q (q (w 0x13e045804e8047 0x22c02780730111 0x5e00880170046 0x358c0bd85c316b1) (w 0x8e00480bb03b2 0x8c00480bb00f1 0x53a00bc0170022 0x8e1aa8495072e)) (q (w 0x64008404f8016 0xb4008cafb002e 0x2dc40c988b6802f 0x165c34185990cce) (w 0x24ec01480f70482 0x181425781b3193a 0x36200cc0110e5a 0x9461f8a950626)))))) (q (q (q (q (q (w 0x2482012c47101a6 0x5fc39140298022 0x412016c011003e 0x9f4008872d0d32) (w 0x1ca401680738e3e 0x1cd4000842703d6 0x1c8c00485410052 0x32a016c01f0022)) (q (w 0xa439a8099171e 0x1ca42e8840d08e2 0x34c00b84410012 0x44016801f0e46) (w 0xb8c2598cca8053 0x2f645f680c1059a 0x1cb400f871500f3 0xb439580290b8e))) (q (q (w 0x2922014c0170022 0x1cc4016c5910486 0x11042e884710052 0x5c008801f0e46) (w 0x22600887290012 0xbdc19084d31a8d 0x185c5e685e50966 0x1fc39a8da10c26)) (q (w 0x1c8c1da850b0e5a 0x16443cf8427003e 0x4400b80290e62 0x4421380730112) (w 0x2d1a039c5410112 0x301c4f6801900fe 0x439287350d2e 0x7c39183b500e6)))) (q (q (q (w 0x22400880290e62 0x143a00cc009002e 0x12cc1f3802f0a62 0x14ec3cf81e10d26) (w 0x7c29785910782 0x18f439a80110e5a 0x1cac00580890a86 0x1cc400480170032)) (q (w 0x13a008c0110052 0x240088017003e 0x23dc1fb836a8023 0x660d187ac802f) (w 0x464380ab0025 0x643f282e9106e 0xd1c053847f002e 0x20b41c480110012))) (q (q (w 0x20cc00c882c802f 0x7e2da80828033 0x643f282e9106e 0x20cc00b882d0712) (w 0x36da00bc0110a3e 0x240088439000e 0x2400389e48033 0x4421c80190053)) (q (w 0xa8403d4017802e 0xd3a00bc0170012 0xb200cc83d0766 0x20dc000801108ea) (w 0x4428f800915fa 0x10e4008402f802e 0x5e57e8016809f 0x2403d804f0051))))) (q (q (q (q (w 0x3a200bc02f002e 0x3c4e48011019e 0x11d40538025187e 0x42007c3890022) (w 0x14c3f0402582fa 0x1a457d800f004a 0x3e64880170022 0x3a4326809b098d)) (q (w 0x3c41282a30572 0x5c008800b0882 0x3e57e82e90012 0xa601288a70fe5) (w 0x44014817d0fdd 0x4c64389e28053 0x29c54880ab066a 0x4400580c708ea))) (q (q (w 0x7c3bb40138012 0x11041c482e70026 0x44034800f0052 0x22ac0144013802e) (w 0x44034800f0026 0x31c23a802d002e 0x1a4004800b001e 0x62a007c011002e)) (q (w 0x4e008818700fa 0xdac03887f90689 0x103406980ab0132 0x212200fc0a708ea) (w 0xbac426801f04f2 0xae405087090eda 0x3c034873f08ea 0x4400480170882)))) (q (q (q (w 0x2643fc8bc68053 0x2ac1b582ed109a 0x1cfc23a840d01a6 0x1a42208009001e) (w 0xbe00880a7002e 0x1fa401784931091 0x1a439f84750052 0x2400b84410022)) (q (w 0xe640a54029801e 0x13e46780ad005f 0x346c02780970e99 0x1db417582e30b86) (w 0x1fa415c80a10e12 0x1a439f8475108a 0xa440784410022 0x13e004800f002e))) (q (q (w 0x2f465f80550099 0x54c34c81e1043e 0x9f41868905129e 0x2114014880f009e) (w 0x44034873f08ea 0x2400b8441001e 0x5840d28188801f 0xea401389c90572)) (q (w 0x5e00889b908c6 0x2400b802500ed 0x150407a800e802f 0x1fb401d4025804a) (w 0x35b42e182490053 0x137c5f682e310f6 0x3c57d802d0ec2 0x9423c80170a82))))))) (q (q (q (q (q (q (w 0x82c11d40178022 0x4405380170572 0x253a00bc025076a 0x5b44828489021e) (w 0x9657d800f0022 0x14400b84270a82 0xa4201dc009002e 0x440b6828f06e6)) (q (w 0xec1748016809b 0x5b46f98d12802f 0xa44147802b0022 0xdc11e403b84fa) (w 0x240008610806f 0x24019801705d2 0x25043f1403385d2 0x5c0198011008e))) (q (q (w 0x11e2a0800f09ba 0x3c00084871051 0x13e00480170a82 0x11e02789b9008e) (w 0x5462689c900ed 0x5c01980470882 0x440048541001e 0x1ac404885ee802b)) (q (w 0x2d1426d84d50d0a 0x9f434c803b05c2 0x109c00bcafb0912 0x5b402d80808067) (w 0x3c17387650022 0xee133803315f6 0x4423c806f0039 0x3cc12b8e40803b)))) (q (q (q (w 0x241457d802b003a 0x9f4186894f05ce 0xcc28f8427004a 0xc200ec0110076) (w 0xac069887d03ea 0x253c482805d03a2 0x20bc0538479005a 0x9f434c852f1046)) (q (w 0x7403d80110076 0x4a00ec009002a 0x4e0088499011e 0x74410f8c110465) (w 0x96148828f01d6 0x3c40785290ed9 0x10a015c015108a 0xc8c536856314aa))) (q (q (w 0x13413f8cd48063 0x2a3c5cb80310d3e 0x198a018c52f076e 0xb8c43d87790182) (w 0xedc018876509be 0x2bec04384270a5e 0x14b2018c01d0056 0x6dc26582fb0126)) (q (w 0xce00884750356 0x1d8468d82e3005d 0x18bc0198741119e 0x31a2017c7f30fde) (w 0xae401282a90bda 0x2a3c5cb81f5005e 0x11d429783b700de 0x9657d83230022))))) (q (q (q (q (w 0x188c2d2852f0095 0x9bc40a802f8c5e 0x1c043b282e304f2 0x1f8440c82b90142) (w 0x4423a8afb004a 0x4401580310a3e 0x1e43b04025803a 0x11e401687eb068e)) (q (w 0x2f1c1b540318022 0x147c04c840d0ff2 0x1fbc06980ab0062 0x543f487f3005a) (w 0x940538479003a 0x3ac06840318022 0x127c2598cf70ea2 0xce008847904ba))) (q (q (w 0xf741ef80291b45 0x2bec01984db0a2a 0x29c0438bfb0b86 0x4415c84790026) (w 0x34c00f80368027 0x7e15c80a7084e 0x16c41948d0b0a99 0x14bc02586850dce)) (q (w 0x1dcc38682e304de 0x7457d801f005a 0x11e415c80a1001e 0x5401280130a3e) (w 0x1d200fc0110062 0x29c23c83850172 0x14a43b440258572 0x2400f809f105e)))) (q (q (q (w 0x9bc017805c8053 0x1c143b482e304f2 0xa441584750142 0x1f9415c882f106e) (w 0x7c03d8011003a 0x172014c009002a 0x11e401280d3005a 0x1f9400480150052)) (q (w 0x76008801d003e 0x7e00e89c905d2 0x4415c899f1add 0x1bcc13780be804b) (w 0x284175876f0eca 0x147c00882b908ea 0x7c00e802b004a 0x32cc6d640258022))) (q (q (w 0x9bc172859b0956 0x1bcc3028d531112 0x284175876f0e6e 0x4c007851f0bea) (w 0xae400e802508f2 0x72007c011003e 0x1762007c00f1372 0x2400a800f0006)) (q (w 0x240058baa8027 0x1eb2009c013001e 0x54009800f0006 0x14403b40038012) (w 0x1104009c873001f 0x144c0048003002b 0x1162001c0030022 0x44c08f801d81b6)))))) (q (q (q (q (q (w 0xc57d8bfe803f 0x5600a8008804b 0x126c67b8ea101b5 0xa66e285071982) (w 0x240038b61004e 0x440b08c1b08b2 0x9607580248057 0x1c4fc8cc11376)) (q (w 0x2f7c024800d0012 0x446e281611836 0x88c484402d8056 0x37a017c0030022) (w 0x33044dd802f05d6 0xb429e802713f2 0x371400480070056 0x5400881611836))) (q (q (w 0xb648480028057 0xbac3b380e31b45 0x2740c2802d018a 0x141c24d8ea10336) (w 0x1c0b689031836 0x2414e801102c2 0xb600a802b16c2 0x1cda00fc01f0021)) (q (w 0x7c175876701c6 0x540088161005a 0x145d5401f8056 0x24015801f000b) (w 0xf404f401f9b02 0xc22c8c1b0052 0x21457d801102c2 0x2400388430882)))) (q (q (q (w 0xe401f81ee8053 0x440b080030052 0xa600480071086 0x446e284d3152d) (w 0xae00480071086 0xac414801b19e1 0x210c22080290186 0xe2014c009000e)) (q (w 0x48c089811f003a 0x1c421801102c2 0x2ffa00ec0290012 0x4400180270092) (w 0x39b2013c0eb15f6 0x7401388290036 0x1c421802901d6 0x5600a801f0012))) (q (q (w 0x118c23680050081 0x2400a84410022 0x11041758040800b 0x4400a846308da) (w 0x732002c0050ed6 0x17e400882e904ea 0x36400780090006 0x8640c38be502b6)) (q (w 0x2422080030bf2 0x140db81a108d2 0x19c054400f8022 0x306c04688b51926) (w 0xd426581ab00b2 0x6dc23481850006 0x17e42fb40158022 0x440b080150012))))) (q (q (q (q (w 0x92007c005001e 0x44c08f80d90092 0xa007c011001e 0x127c3c6401584ea) (w 0x1cdc67988890ece 0x44002846905d6 0x20a200dc003001e 0x1c0018cf30fba)) (q (w 0x11a400484410186 0x3c002801b0022 0x5c0288008800b 0xa003c42705d2) (w 0x143f284270046 0xc1c1b88e00801f 0x1e8414b85ed0502 0x440b681d91226))) (q (q (w 0x8bc3b040178006 0x2bec00387e5001e 0x142003c003000a 0x1f74001400f85d2) (w 0x1428f801b88ea 0x1f72003c0070022 0xba4151401d88ea 0x2400380010c22)) (q (w 0xf44054007800a 0x7e002882f0006 0x2e8418980cd02e5 0x48c23c80a3030a) (w 0x7c3b44025836a 0x4400a8705004a 0x1e0028749000e 0x440d8941106d)))) (q (q (q (w 0x147c0028009000e 0x4400d8011000a 0x44dc8610800f 0x1e0028009000e) (w 0x144dc401b810e 0x7c40dd8434803f 0x7c41b862f118a 0x147c23a80150e0a)) (q (w 0x1441980110036 0x5413b8002802b 0x54679881a802b 0x8a003c005000e) (w 0x1c0058003002e 0x1428f80870012 0xc008801d0022 0xc0008a7c8007))) (q (q (w 0xe00480070016 0xc11640058aae 0x26001829a800f 0x442008c003016d) (w 0xc08c40158006 0x6e00182b4802f 0x5e200ec0030255 0xc0f4401f8006)) (q (w 0x9600181908047 0x792013c0030565 0xc09240298006 0xe00181648057) (w 0x362016c62f0089 0x31c413401d803a 0xc60598840805f 0xce41a8001106d))))))))) (q (q (q (q (q (w 0xd639480690061 0xde39980010e69 0x106c0b689f1034d 0x145d54039906a) (w 0x5e00b801c8077 0x159c03280d508b1 0x1194206833700be 0xba401289c8803b)) (q (w 0x2ba01ec9211372 0x58c06e403f80da 0xc01380af08ca 0x6433140418ec2) (w 0x2cfc3b283031a46 0xec1728b1f0c0a 0x2bec17580410033 0x129c1b0404185d2))) (q (q (w 0x1db458f8319021a 0xb945808683003a 0x2bec057803f0ec2 0x10400c8605167e) (w 0xba457d803d05d6 0xea00ccc911372 0x1c30580190016 0x33946cc87668033)) (q (w 0x257c17585910afa 0x2bec00c800505ca 0x1400040198c0a 0x4e0098154803b) (w 0xee0058005005d 0x4e0aa80190026 0x18400280250065 0x64009803b0032)))) (q (q (q (w 0xf601380568077 0x640138af50559 0x1904058867e807f 0x2b3c171803f0042) (w 0x2c41b8319010a 0xbc00088570a5e 0x64009803b000a 0xee01287328043)) (q (w 0xab201fc0210026 0x1060138023145e 0x2600b80110011 0x243aa84bd1411) (w 0xcc01380030082 0x84002802f007a 0xc200bc0190026 0xbc1f7806301e2))) (q (q (w 0x104004803f02da 0x1401980270006 0x84009885f007a 0xab2001c019002e) (w 0xfe01380178fee 0x217c6cb83111201 0x9e442d40418032 0x226400f80410776)) (q (w 0x11041a38bd9006a 0x443aa84bd0eea 0x1ccc013803f0056 0x140178003007a) (w 0x219400c80130042 0xac0088755097a 0xf40138733007e 0x1401780030836))))) (q (q (q (q (w 0x7e00c80130042 0xaaa015c0270559 0xd600980270412 0x39c01482d70129) (w 0xac01a80d90012 0x4c013803d0022 0xa650f87548023 0x14017801f0022)) (q (w 0x4600c80030042 0x3401180090051 0xbc001801f0022 0x9c010803d000a) (w 0x1fca001c0190026 0x744264009801e 0xc013815f0032 0x57c425400d8026))) (q (q (w 0xc0098027001a 0x1c0174003800e 0xc2006c019000a 0x3e0018019002a) (w 0x64006800b0011 0xcc012801910be 0x1400c885f0016 0x9ac5754009801a)) (q (w 0x3400188570eee 0x1400480370032 0x40aa40098032 0x216c13b80028017) (w 0x5600280010023 0x4c41a800f0075 0x3e00280090002 0x3c3ba86650019)))) (q (q (q (w 0x1400480011082 0x3c0318008801f 0x2a00ec009002a 0x50c4bf400b800a) (w 0x1ac139401f8006 0x365c4808175016a 0x1dd40a1801f0776 0x401687330066)) (q (w 0xeea00fc019000a 0x7431788c504ea 0x14001800f0012 0x240418880168043) (w 0x205c005801b0042 0x24000801d001e 0xe4006400b800a 0x226c0054021800a))) (q (q (w 0x7c28580210e66 0x40078817003a 0x2400a80050012 0x240416a80168017) (w 0x18bc000801b0c4a 0x38543994015800a 0x41a38775002a 0x6400180050066)) (q (w 0x400780130022 0x14005801d0012 0x40f181a68003 0x340058303003a) (w 0x7000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h30 h32 h33 h44 h50 h52 h58 h59 h62 h64 h79 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u126 := (R u62 Z3158 62)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u31 := (R (R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u24 := (R (R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64) u160 160)
  have u23 := (R u31 (R u24 (R u21 Z1131 21) 24) 31)
  have u88 := (R u24 Z1182 24)
  have u95 := (R u31 Z1553 31)
  have good : Claims4 f s2751072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4094,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z959 u23 23),Z2048,Z3096⟩,⟨Z159,(R u57 Z1245 57),Z2268,Z3522⟩,⟨Z474,Z1725,Z2420,Z3906⟩,⟨Z611,(R u101 Z1895 101),Z2700,Z3985⟩⟩,⟨⟨⟨Z35,Z4118,Z35,Z35⟩,(R u24 Z1001 24),(R u57 Z2076 57),(R (R Z3258 u123 123) u125 125)⟩,⟨Z184,Z1355,Z2330,Z3637⟩,⟨Z497,Z1771,Z2475,Z3927⟩,⟨Z671,(R u101 Z1936 101),(R (R Z2801 u114 114) u126 126),Z4008⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4138,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u21 (R Z1059 u5 5) 21) u23 23),Z2170,Z3321⟩,⟨Z333,Z1435,Z2351,Z3692⟩,⟨Z518,Z1813,Z2594,Z3945⟩,⟨(R (R Z828 u79 79) u96 96),(R Z1983 u167 167),Z2855,Z4030⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1109 85),Z2252,Z3427⟩,⟨(R u1 Z420 1),(R u32 (R u31 Z1554 31) 32),Z2390,Z3821⟩,⟨Z548,Z1861,(R Z2645 u123 123),(R Z3965 u79 79)⟩,⟨(R u50 Z903 50),Z2022,(R Z2911 u88 88),Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4103,(R u1 Z10 1),(R u1 Z10 1)⟩,Z970,Z2052,(R u62 (R u57 Z3112 57) 62)⟩,⟨Z164,Z1256,Z2272,Z3546⟩,⟨Z478,(R u50 Z1729 50),(R Z2434 u79 79),Z3911⟩,⟨Z615,(R u101 (R Z1904 u69 69) 101),(R u37 (R u21 Z2720 21) 37),Z3993⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4123,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1023,Z2124,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z190,(R (R Z1388 u89 89) u95 95),Z2336,Z3644⟩,⟨Z501,Z1782,Z2485,Z3931⟩,⟨Z720,(R u101 Z1941 101),Z2812,Z4015⟩⟩,⟨⟨⟨Z88,Z4150,Z88,Z88⟩,(R u85 Z1064 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326⟩,⟨(R (R Z375 u16 16) u136 136),(R Z1442 u96 96),Z2366,Z3703⟩,⟨Z522,Z1819,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3951⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1995 101),(R u24 Z2863 24),Z4037⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1171 85),Z2256,Z3488⟩,⟨(R (R Z455 u89 89) u105 105),(R u32 (R u31 Z1560 31) 32),Z2395,Z3854⟩,⟨(R Z560 u79 79),Z1868,Z2680,(R Z3971 u79 79)⟩,⟨Z923,Z2026,(R u57 Z2926 57),Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4108,(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,Z2056,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z176,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),Z3557⟩,⟨Z484,Z1751,(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3917⟩,⟨Z622,(R u37 Z1908 37),(R u62 (R u50 Z2764 50) 62),Z3997⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4128,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1035,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3307⟩,⟨Z286,(R (R (R Z1393 u89 89) u95 95) u123 123),Z2342,Z3661⟩,⟨Z506,(R Z1791 u33 33),(R u50 Z2547 50),Z3936⟩,⟨(R u31 Z743 31),(R u37 Z1960 37),(R Z2830 u23 23),Z4021⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4155,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1073 85),Z2214,Z3353⟩,⟨(R Z403 u88 88),(R u31 (R u21 Z1458 21) 31),(R Z2379 u126 126),Z3747⟩,⟨Z531,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2626,Z3956⟩,⟨Z883,(R u101 Z1999 101),Z2891,Z4041⟩⟩,⟨⟨Z149,(R u32 (R u24 Z1197 24) 32),Z2260,Z3500⟩,⟨Z463,(R u31 Z1569 31),Z2404,Z3896⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u37 Z1880 37),Z2690,(R Z3976 u79 79)⟩,⟨(R Z933 u114 114),Z2031,(R u122 (R u121 Z2975 121) 122),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4113,(R u65 Z27 65),(R u65 Z27 65)⟩,Z989,Z2061,Z3211⟩,⟨Z180,Z1325,(R u101 Z2304 101),Z3610⟩,⟨Z491,(R Z1762 u114 114),Z2467,Z3921⟩,⟨Z654,(R Z1931 u166 166),(R u62 Z2768 62),Z4003⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4134,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1039,Z2158,(R (R Z3316 u96 96) u126 126)⟩,⟨Z293,Z1428,(R u62 Z2346 62),Z3668⟩,⟨Z513,Z1800,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3941⟩,⟨Z818,(R u37 Z1970 37),Z2840,Z4025⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4161,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u24 (R u21 Z1080 21) 24),(R (R Z2220 u105 105) u123 123),Z3417⟩,⟨(R u1 Z408 1),Z1532,Z2386,Z3756⟩,⟨Z541,Z1847,(R (R Z2641 u113 113) u123 123),(R Z3961 u79 79)⟩,⟨(R u50 Z898 50),Z2017,(R Z2907 u88 88),Z4046⟩⟩,⟨⟨Z155,(R u32 (R u24 Z1202 24) 32),Z2264,Z3506⟩,⟨Z470,(R u101 (R u65 Z1698 65) 101),Z2411,Z3900⟩,⟨Z593,(R u101 Z1890 101),(R Z2694 u114 114),Z3981⟩,⟨Z945,Z2043,Z3052,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z962 u23 23),Z2049,(R Z3103 u123 123)⟩,⟨Z160,(R u57 Z1248 57),Z2269,Z3524⟩,⟨Z475,(R u50 Z1726 50),Z2425,Z3907⟩,⟨Z612,(R u101 Z1896 101),(R u37 (R u21 Z2710 21) 37),Z3986⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4119,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u57 Z2080 57),(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z185,(R u31 Z1358 31),(R u62 Z2332 62),Z3639⟩,⟨Z498,Z1773,Z2482,Z3928⟩,⟨(R (R (R Z692 u16 16) u30 30) u142 142),(R u101 Z1937 101),(R (R Z2804 u114 114) u126 126),Z4009⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4140,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1060 85),Z2188,Z3322⟩,⟨(R (R Z352 u69 69) u79 79),Z1436,Z2356,Z3694⟩,⟨Z519,Z1814,Z2606,Z3948⟩,⟨Z830,(R u101 Z1985 101),Z2856,Z4031⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1112 85),Z2253,Z3428⟩,⟨(R u1 Z421 1),(R u32 (R u31 Z1556 31) 32),Z2391,Z3823⟩,⟨Z554,Z1865,(R (R Z2646 u113 113) u123 123),(R Z3968 u79 79)⟩,⟨Z904,Z2023,(R u57 Z2923 57),Z4054⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4104,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z971,Z2053,(R u57 Z3117 57)⟩,⟨Z172,Z1288,Z2273,Z3547⟩,⟨Z479,(R u50 Z1732 50),Z2435,Z3913⟩,⟨Z616,Z1905,(R u101 (R u85 Z2736 85) 101),Z3994⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4124,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1025,Z2135,Z3295⟩,⟨Z258,(R (R (R Z1389 u89 89) u95 95) u123 123),(R u62 Z2339 62),Z3645⟩,⟨Z502,Z1785,Z2486,Z3933⟩,⟨Z722,Z1957,Z2814,Z4016⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4151,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1066 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z400 u88 88),(R Z1443 u96 96),Z2368,Z3706⟩,⟨Z525,Z1822,(R (R Z2617 u52 52) u179 179),Z3952⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1996 101),(R u24 Z2875 24),Z4038⟩⟩,⟨⟨Z141,(R u32 (R u24 Z1193 24) 32),Z2257,Z3491⟩,⟨Z459,(R u32 (R u31 Z1563 31) 32),Z2399,Z3866⟩,⟨(R Z564 u79 79),Z1869,Z2681,(R Z3972 u79 79)⟩,⟨Z930,Z2028,(R u57 Z2927 57),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4109,(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,Z2057,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z177,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3559⟩,⟨Z486,Z1753,(R (R (R Z2459 u16 16) u64 64) u176 176),Z3918⟩,⟨(R Z639 u5 5),(R u37 Z1910 37),(R u50 Z2765 50),Z3998⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4129,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1036 u88 88),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R Z3312 u96 96) u126 126)⟩,⟨Z287,Z1422,(R u62 Z2343 62),Z3663⟩,⟨Z508,Z1796,(R u50 Z2548 50),Z3937⟩,⟨(R (R Z746 u16 16) u143 143),(R u37 Z1961 37),(R Z2832 u23 23),Z4022⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4156,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 (R Z1075 u69 69) 85),(R (R Z2217 u105 105) u123 123),Z3388⟩,⟨(R Z404 u88 88),(R u31 (R u21 Z1462 21) 31),Z2382,Z3749⟩,⟨Z532,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2627,Z3957⟩,⟨Z894,(R u101 Z2000 101),Z2893,Z4043⟩⟩,⟨⟨Z150,(R u24 Z1198 24),Z2261,Z3501⟩,⟨Z465,(R u31 Z1572 31),Z2406,(R Z3897 u79 79)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1885 37),Z2691,(R Z3977 u79 79)⟩,⟨(R Z934 u114 114),Z2034,(R u122 (R u121 Z2976 121) 122),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4114,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u24 Z990 24),(R u57 Z2067 57),(R u31 Z3231 31)⟩,⟨Z181,(R Z1335 u89 89),(R u101 Z2317 101),Z3613⟩,⟨Z492,(R Z1763 u114 114),Z2469,Z3922⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1932 101),(R u62 (R u50 Z2770 50) 62),Z4004⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4135,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1040 u88 88),(R u122 Z2159 122),Z3317⟩,⟨(R Z298 u69 69),Z1429,Z2347,Z3670⟩,⟨Z515,Z1801,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3942⟩,⟨Z821,(R u37 Z1971 37),Z2841,Z4027⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4162,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1083 21),(R (R Z2222 u105 105) u123 123),Z3420⟩,⟨(R u1 Z411 1),Z1543,Z2387,Z3757⟩,⟨Z542,Z1850,(R (R Z2642 u113 113) u123 123),(R Z3962 u79 79)⟩,⟨(R u50 Z899 50),Z2018,(R Z2908 u88 88),Z4047⟩⟩,⟨⟨Z156,(R u24 (R Z1205 u23 23) 24),Z2265,Z3517⟩,⟨Z471,Z1712,Z2413,Z3901⟩,⟨Z597,(R u101 Z1891 101),(R Z2695 u114 114),Z3982⟩,⟨Z946,Z2044,(R u122 Z3090 122),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4098,(R u1 Z6 1),(R u1 Z6 1)⟩,Z967,Z2050,(R u62 (R u57 Z3106 57) 62)⟩,⟨Z161,(R u57 Z1251 57),Z2270,Z3525⟩,⟨Z476,Z1727,(R Z2430 u79 79),Z3908⟩,⟨Z613,(R u101 Z1898 101),(R u37 (R u21 Z2716 21) 37),Z3990⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4120,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1017,(R Z2086 u33 33),(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z186,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2333,Z3641⟩,⟨Z499,Z1774,Z2483,Z3929⟩,⟨Z710,(R u101 Z1938 101),Z2806,Z4010⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4148,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1061 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z353,Z1440,Z2359,Z3696⟩,⟨Z520,Z1817,Z2610,Z3949⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1986 101),Z2858,Z4033⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1167 85),Z2254,Z3430⟩,⟨(R u65 Z434 65),(R u32 (R u31 Z1557 31) 32),Z2392,Z3824⟩,⟨Z558,Z1866,Z2678,(R Z3969 u79 79)⟩,⟨Z920,Z2024,(R u57 Z2924 57),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4105,(R u65 Z19 65),(R u65 Z19 65)⟩,Z972,Z2054,(R u57 Z3118 57)⟩,⟨Z173,Z1296,Z2276,Z3551⟩,⟨Z480,(R Z1734 u33 33),Z2437,Z3914⟩,⟨Z617,(R u37 Z1906 37),(R u101 (R u85 Z2742 85) 101),Z3995⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4126,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1029,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3296⟩,⟨Z262,(R (R (R Z1390 u89 89) u95 95) u123 123),Z2340,Z3649⟩,⟨Z503,(R Z1787 u33 33),Z2487,Z3934⟩,⟨Z723,Z1958,Z2823,Z4017⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4153,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1068 85),Z2203,Z3328⟩,⟨Z401,(R Z1446 u96 96),Z2370,Z3742⟩,⟨Z528,Z1831,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3954⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1997 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4039⟩⟩,⟨⟨Z146,(R u24 Z1195 24),Z2258,Z3495⟩,⟨Z460,(R u31 Z1565 31),Z2400,Z3868⟩,⟨Z565,Z1870,Z2682,(R Z3974 u79 79)⟩,⟨(R Z931 u114 114),Z2029,(R u57 Z2928 57),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4110,(R u65 Z25 65),(R u65 Z25 65)⟩,Z985,Z2058,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z178,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2290 37),Z3560⟩,⟨Z488,Z1756,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),(R Z3919 u79 79)⟩,⟨Z650,(R u37 Z1911 37),(R u50 Z2766 50),Z3999⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4130,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1037 u88 88),(R u122 Z2155 122),(R (R Z3313 u96 96) u126 126)⟩,⟨Z288,Z1423,Z2344,Z3665⟩,⟨Z511,Z1797,(R u50 Z2551 50),Z3939⟩,⟨Z814,(R u37 Z1962 37),Z2837,Z4023⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4157,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1076,(R Z2218 u105 105),Z3412⟩,⟨(R Z405 u88 88),(R u85 Z1481 85),Z2383,Z3750⟩,⟨Z533,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2630,Z3958⟩,⟨(R u50 Z896 50),Z2011,Z2896,Z4044⟩⟩,⟨⟨Z151,(R u32 (R u24 Z1199 24) 32),Z2262,Z3503⟩,⟨Z466,(R u31 (R Z1579 u23 23) 31),Z2408,Z3898⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2692,(R Z3978 u79 79)⟩,⟨Z936,Z2035,(R u122 (R u121 Z2982 121) 122),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4115,(R u65 Z32 65),(R u65 Z32 65)⟩,Z992,(R u57 Z2070 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z182,Z1341,(R (R Z2325 u105 105) u125 125),Z3632⟩,⟨Z495,Z1765,Z2470,Z3923⟩,⟨(R (R Z668 u69 69) u79 79),(R u101 Z1933 101),(R u62 (R u50 Z2771 50) 62),Z4006⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4136,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1041 u88 88),(R u122 Z2160 122),Z3318⟩,⟨Z309,Z1430,(R u62 Z2348 62),Z3689⟩,⟨Z516,Z1808,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3943⟩,⟨(R (R Z824 u79 79) u96 96),(R u37 Z1972 37),Z2849,Z4028⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4164,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),Z2250,Z3424⟩,⟨(R u1 Z414 1),(R (R Z1548 u96 96) u126 126),Z2388,Z3818⟩,⟨Z546,Z1853,(R Z2643 u113 113),(R Z3963 u79 79)⟩,⟨Z900,Z2019,(R Z2909 u88 88),Z4049⟩⟩,⟨⟨Z157,(R u57 Z1239 57),Z2266,Z3519⟩,⟨Z472,Z1723,Z2414,Z3902⟩,⟨Z599,(R u101 Z1892 101),(R Z2697 u114 114),Z3983⟩,⟨Z956,Z2045,(R u122 Z3091 122),Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4102,(R u1 Z9 1),(R u1 Z9 1)⟩,Z969,Z2051,(R u62 (R u57 Z3111 57) 62)⟩,⟨Z163,(R u57 Z1254 57),Z2271,Z3545⟩,⟨Z477,(R u50 Z1728 50),(R Z2432 u79 79),Z3909⟩,⟨Z614,(R u101 Z1901 101),(R u37 (R u21 Z2719 21) 37),Z3992⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4121,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1018,Z2117,(R (R Z3261 u95 95) u125 125)⟩,⟨Z187,Z1375,(R u62 Z2335 62),Z3642⟩,⟨Z500,Z1775,Z2484,Z3930⟩,⟨Z719,(R u101 Z1940 101),Z2811,Z4012⟩⟩,⟨⟨⟨Z87,Z4149,Z87,Z87⟩,(R u85 Z1062 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u24 Z372 24),(R Z1441 u96 96),Z2362,Z3697⟩,⟨Z521,Z1818,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3950⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1987 101),Z2859,Z4034⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1168 85),Z2255,Z3446⟩,⟨(R u65 Z443 65),(R u32 (R u31 Z1559 31) 32),Z2394,Z3825⟩,⟨(R Z559 u79 79),Z1867,Z2679,(R Z3970 u79 79)⟩,⟨Z921,Z2025,(R u57 Z2925 57),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4107,(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,Z2055,(R u62 Z3166 62)⟩,⟨Z175,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u37 Z2278 37),Z3553⟩,⟨Z481,Z1749,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3915⟩,⟨Z621,(R u37 Z1907 37),Z2753,Z3996⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4127,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1030,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3298⟩,⟨Z284,(R (R Z1391 u89 89) u123 123),(R u62 Z2341 62),Z3651⟩,⟨Z505,(R Z1788 u33 33),(R u57 (R u50 Z2490 50) 57),Z3935⟩,⟨(R u31 Z736 31),(R u37 Z1959 37),(R Z2829 u23 23),Z4018⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4154,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1069 85),Z2205,Z3351⟩,⟨(R Z402 u88 88),Z1447,Z2373,Z3745⟩,⟨Z530,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3955⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1998 101),Z2887,Z4040⟩⟩,⟨⟨Z148,(R u32 (R u24 Z1196 24) 32),Z2259,Z3496⟩,⟨Z462,(R u31 Z1566 31),Z2401,Z3895⟩,⟨Z567,(R u37 Z1879 37),Z2683,(R Z3975 u79 79)⟩,⟨(R Z932 u114 114),Z2030,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4111,(R u65 Z26 65),(R u65 Z26 65)⟩,Z988,Z2059,(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190)⟩,⟨Z179,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3561⟩,⟨Z489,(R Z1761 u114 114),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3920⟩,⟨Z651,(R u37 Z1913 37),(R u62 Z2767 62),Z4000⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4132,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1038 u88 88),(R u122 Z2157 122),(R (R Z3314 u96 96) u126 126)⟩,⟨Z291,Z1424,(R u62 Z2345 62),Z3666⟩,⟨Z512,Z1799,(R u50 Z2560 50),(R Z3940 u79 79)⟩,⟨Z816,(R u37 Z1969 37),Z2838,Z4024⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4160,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u24 (R u21 Z1077 21) 24),(R (R Z2219 u105 105) u123 123),Z3415⟩,⟨Z406,(R (R (R Z1496 u89 89) u95 95) u125 125),Z2385,Z3752⟩,⟨Z538,Z1845,Z2639,Z3960⟩,⟨Z897,Z2016,Z2906,Z4045⟩⟩,⟨⟨Z154,(R u32 (R u24 Z1200 24) 32),Z2263,Z3505⟩,⟨Z469,(R u101 (R u65 Z1692 65) 101),Z2409,Z3899⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u101 Z1889 101),Z2693,(R Z3980 u79 79)⟩,⟨Z944,Z2042,(R (R u122 (R Z2998 u114 114) 122) u126 126),Z4082⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4117,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u24 Z995 24),(R u57 Z2074 57),Z3245⟩,⟨Z183,(R u31 Z1352 31),Z2329,Z3633⟩,⟨Z496,Z1770,Z2471,Z3924⟩,⟨(R (R Z670 u69 69) u79 79),(R u101 Z1934 101),Z2795,Z4007⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4137,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1057 21),(R Z2165 u105 105),Z3319⟩,⟨(R (R Z323 u5 5) u23 23),Z1434,(R u62 Z2349 62),Z3690⟩,⟨Z517,Z1811,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3944⟩,⟨(R (R Z827 u79 79) u96 96),(R u37 Z1974 37),Z2850,Z4029⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4166,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),Z2251,Z3425⟩,⟨(R u1 Z415 1),(R (R Z1550 u96 96) u126 126),Z2389,Z3820⟩,⟨Z547,Z1857,(R (R Z2644 u113 113) u123 123),(R Z3964 u79 79)⟩,⟨(R u50 Z901 50),Z2020,(R Z2910 u88 88),Z4052⟩⟩,⟨⟨Z158,(R u57 Z1242 57),Z2267,Z3521⟩,⟨Z473,(R u50 Z1724 50),Z2416,Z3905⟩,⟨Z603,(R u101 Z1894 101),(R Z2699 u114 114),Z3984⟩,⟨(R Z957 u23 23),Z2046,(R u122 Z3094 122),Z4093⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
