import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (lf 1433773) (lf 6241787981) (lf 8389501029)) (node (node (lf 113809185431687) (lf 117658348077086) (lf 113809185431687) (lf 113809185431687)) (lf 12282405043) (lf 14295916691) (lf 16712130775)) (node (node (lf 14429708439) (lf 13087719478) (lf 14429708439) (lf 14429708439)) (lf 12685107357) (lf 105181121517887267174711324) (lf 17249050849)) (node (node (lf 1351843) (lf 138553766936676) (lf 1351843) (lf 1351843)) (lf 117111747322053) (lf 140752589668572) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3416479) (lf 4764803079) (lf 4764803079)) (lf 4094009357) (lf 1695823) (lf 7449927759)) (node (node (lf 936828446616682632) (lf 1597603) (lf 936828446616682632) (lf 936828446616682632)) (lf 134702859460757) (lf 1098999269653364932) (lf 2056315)) (node (node (lf 1269787) (lf 14362894422) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 139103053652125) (lf 3547567)) (node (lf 1026919682631049378) (lf 98531217785703672605851654) (lf 130307766132901) (lf 3293515))) (node (node (node (lf 40134925950983) (lf 117657408552976) (lf 40134925950983) (lf 40134925950983)) (lf 4228243495) (lf 14966972559) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 16643981347) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1107989974220161190) (lf 999917328870719638) (lf 1711436586065559612)) (node (node (lf 85837127537679366701088780) (lf 123158724870216) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 12819292335) (lf 12913148743045081579550) (lf 3408159)) (node (lf 127005875364007) (lf 44535120453701) (lf 128108608413863) (lf 3211615))) (node (node (node (lf 15944059559941) (lf 117658213859356) (lf 15944059559941) (lf 15944059559941)) (lf 3288719401) (lf 114912724066449) (lf 1859795)) (node (node (lf 14295474325) (lf 136350717116456) (lf 14295474325) (lf 14295474325)) (lf 16845873339) (lf 9224371956933029675162) (lf 16577716415)) (node (node (lf 122606218043535) (lf 125358687682646) (lf 122606218043535) (lf 122606218043535)) (lf 680003) (lf 8265145767599913156766) (lf 3244331)) (node (lf 97318121824421) (lf 1044945627757707400) (lf 136904835670185) (lf 3539301)))) (node (node (node (node (lf 1597575) (lf 3252619) (lf 1597575) (lf 1597575)) (lf 1433763) (lf 100344827939109294114897932) (lf 8389500973)) (node (node (lf 113810124955783) (lf 10604077086) (lf 113810124955783) (lf 113810124955783)) (lf 12282388627) (lf 8043744303020015894674) (lf 2023607)) (node (node (lf 118209782145171) (lf 123157516910646) (lf 118209782145171) (lf 118209782145171)) (lf 139100906021021) (lf 139103053766869) (lf 3195139)) (node (node (lf 1351717) (lf 138553901154406) (lf 1351717) (lf 1351717)) (lf 954875284611965122) (lf 6913040483) (lf 3211591))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (lf 11879686285) (lf 6375989319) (lf 16040911023)) (node (node (lf 1204243) (lf 14228414548) (lf 1204243) (lf 1204243)) (lf 1098981675319574676) (lf 9003002017000365523092) (lf 16980599003)) (node (node (lf 87421711769747) (lf 15302418532) (lf 87421711769747) (lf 87421711769747)) (lf 12819325111) (lf 9298167940976811278492) (lf 3326223)) (node (lf 56628540153895) (lf 113812943986823) (lf 8707908163813707907236) (lf 3391829))) (node (node (node (lf 9740061023700435124228) (lf 136349106503696) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 91277957943850287122137102) (lf 6510223439) (lf 2023669)) (node (node (lf 29139004465157) (lf 98967321215016) (lf 29139004465157) (lf 29139004465157)) (lf 9076653868811560468630) (lf 9076798001593970114710) (lf 9445872513900345131196)) (node (node (lf 121506572230797) (lf 15772221512) (lf 121506572230797) (lf 121506572230797)) (lf 17248542909) (lf 123710025162959) (lf 3326241)) (node (lf 8486322024707362447522) (lf 1477220814650114056) (lf 9076843046387410583718) (lf 3440993))) (node (node (node (lf 95118293082253) (lf 15771861020) (lf 95118293082253) (lf 95118293082253)) (lf 11879702697) (lf 941365585509941392) (lf 16980582645)) (node (node (lf 1237015) (lf 13087703092) (lf 1237015) (lf 1237015)) (lf 16845856923) (lf 68725718605909) (lf 1153058960070918334)) (node (node (lf 999903581552459918) (lf 136353804124246) (lf 999903581552459918) (lf 999903581552459918)) (lf 1728707) (lf 53332555735073) (lf 3473717)) (node (lf 128104447402121) (lf 1695949) (lf 1117020816129196200) (lf 3457383)))) (node (node (node (node (lf 1409359877) (lf 3449251) (lf 1409359877) (lf 1409359877)) (lf 1925307) (lf 14027432077) (lf 139104127590605)) (node (node (lf 927837191354318991) (lf 11274616867) (lf 927837191354318991) (lf 927837191354318991)) (lf 4094074917) (lf 12544200348022960848916) (lf 2039929)) (node (node (lf 7896026205551422750854) (lf 15772074038) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 12684992669) (lf 139103322218709) (lf 3293443)) (node (node (lf 88253503491431971867082756) (lf 16913358972) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1630279) (lf 1876069) (lf 3424585))) (node (node (node (lf 11208351879) (lf 10939924496) (lf 11208351879) (lf 11208351879)) (lf 15906218149) (lf 14027448519) (lf 202317522370640)) (node (node (lf 10134659219) (lf 15033720928) (lf 10134659219) (lf 10134659219)) (lf 1499191) (lf 52232641372183) (lf 16846119099)) (node (node (lf 120407194820755) (lf 1597547) (lf 120407194820755) (lf 120407194820755)) (lf 12819292319) (lf 53332690034775) (lf 3178773)) (node (lf 88859811084653856798556166) (lf 127008023109831) (lf 1892455) (lf 3539285))) (node (node (node (lf 13490004103) (lf 10940022812) (lf 13490004103) (lf 13490004103)) (lf 12819226791) (lf 6510223433) (lf 2007219)) (node (node (lf 10182836931262867980292) (lf 109962437656616) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8120606761) (lf 104576584825608357357961242) (lf 9445872510601273245884)) (node (node (lf 990878240020267148) (lf 123159530176596) (lf 990878240020267148) (lf 990878240020267148)) (lf 140750240579760) (lf 123710025097375) (lf 3227943)) (node (lf 26940786663461) (lf 128107132035271) (lf 128108608659657) (lf 3539297))) (node (node (node (lf 112161729937549) (lf 10940039198) (lf 112161729937549) (lf 112161729937549)) (lf 97318390276241) (lf 1728595) (lf 16980549861)) (node (node (lf 47832447049751) (lf 123157382692916) (lf 47832447049751) (lf 47832447049751)) (lf 68723570860085) (lf 68725987057749) (lf 17249050873)) (node (node (lf 53328528793617) (lf 15033262176) (lf 53328528793617) (lf 53328528793617)) (lf 55530505183301) (lf 12986944728738600452128) (lf 3424567)) (node (lf 128104984289417) (lf 1695939) (lf 909419) (lf 3211631)))) (node (node (node (node (lf 4630814725) (lf 3187075) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 15906611405) (lf 1135037413930598572)) (node (node (lf 82209907429036952849055752) (lf 12214255651) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11363464594523139899412) (lf 1531274456545656852) (lf 140754200477940)) (node (node (lf 1228948) (lf 13423370312) (lf 1228948) (lf 1228948)) (lf 139100905971885) (lf 139103322218653) (lf 3416479)) (node (lf 125906229469349) (lf 47833655336967) (lf 1603336999258325028) (lf 3162443))) (node (node (node (lf 13356032135) (lf 9664225296) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 14966972615) (lf 202317387923504)) (node (node (lf 10403111059) (lf 15436374118) (lf 10403111059) (lf 10403111059)) (lf 100617327796375) (lf 1540282755446259734) (lf 68727731888189)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 1564831) (lf 53332689936415) (lf 3326231)) (node (lf 127005338443943) (lf 8486430125394151096454) (lf 1612349146650951718) (lf 3473751))) (node (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 16040583343) (lf 123709085573321) (lf 2023603)) (node (node (lf 99516339626131) (lf 125355600674856) (lf 99516339626131) (lf 99516339626131)) (lf 8254890043) (lf 14832853147) (lf 17249001695)) (node (node (lf 1302559) (lf 15772319828) (lf 1302559) (lf 1302559)) (lf 17181409456) (lf 14967038159) (lf 3457321)) (node (lf 3288670245) (lf 128107132035209) (lf 128108608430249) (lf 3391845))) (node (node (node (lf 43432789811215) (lf 10603749406) (lf 43432789811215) (lf 43432789811215)) (lf 1466419) (lf 6107619411) (lf 16443547829)) (node (node (lf 12282159251) (lf 15772057652) (lf 12282159251) (lf 12282159251)) (lf 68723570810909) (lf 68725718556749) (lf 2105593)) (node (node (lf 303139) (lf 126459138850916) (lf 303139) (lf 303139)) (lf 55531042086981) (lf 141302345490653) (lf 3326265)) (node (lf 1044931881915941000) (lf 1925339) (lf 1958123) (lf 3408241))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3359091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1417379) (lf 7315529805) (lf 7315693645)) (node (node (lf 96217938927759) (lf 123155906297886) (lf 96217938927759) (lf 96217938927759)) (lf 12550840499) (lf 14698602707) (lf 16712130743)) (node (node (lf 12282159239) (lf 109963377180726) (lf 12282159239) (lf 12282159239)) (lf 16980091067) (lf 123709890978005) (lf 17249018081)) (node (node (lf 1368227) (lf 15435915366) (lf 1368227) (lf 1368227)) (lf 125907840344261) (lf 140752589668560) (lf 3547567))) (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 7315365933) (lf 5436465223) (lf 7449927727)) (node (node (lf 936845489248256140) (lf 13422362659) (lf 936845489248256140) (lf 936845489248256140)) (lf 134702322458773) (lf 990909030104334484) (lf 8389615707)) (node (node (lf 17044376608787) (lf 15033172035) (lf 17044376608787) (lf 17044376608787)) (lf 34638307647519) (lf 9298167940976811344076) (lf 3383707)) (node (lf 1368103) (lf 98531217821735768159698950) (lf 128108474179749) (lf 3342667))) (node (node (node (lf 40133315338245) (lf 123154966773776) (lf 40133315338245) (lf 40133315338245)) (lf 3154436111) (lf 16040714383) (lf 811059)) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (lf 1107989974220161174) (lf 1108007568553951382) (lf 14020088513050138345532)) (node (node (lf 85837127663781805736280084) (lf 125357748158536) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 12819292319) (lf 123710025195735) (lf 3440927)) (node (lf 127005338427527) (lf 40136939708425) (lf 9076870068535266394310) (lf 3318163))) (node (node (node (lf 24740957921293) (lf 123155772080156) (lf 24740957921293) (lf 24740957921293)) (lf 3288719377) (lf 123709085556881) (lf 1859763)) (node (node (lf 14295670933) (lf 138549740404776) (lf 14295670933) (lf 14295670933)) (lf 12819325083) (lf 1810525) (lf 16040845503)) (node (node (lf 855771350710796430) (lf 126458199326806) (lf 855771350710796430) (lf 855771350710796430)) (lf 811075) (lf 1843297) (lf 3309867)) (node (lf 92919941079177) (lf 1044949476249747592) (lf 1117020816129425608) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3375481) (lf 1335443) (lf 1335443)) (lf 1532079) (lf 14027432133) (lf 68726792429645)) (node (node (lf 113811198828687) (lf 15771877406) (lf 113811198828687) (lf 113811198828687)) (lf 12550824083) (lf 1744981) (lf 16577781975)) (node (node (lf 100615985488007) (lf 125356540198966) (lf 100615985488007) (lf 100615985488007)) (lf 12685058221) (lf 121510733455517) (lf 3227907)) (node (node (lf 55528894308389) (lf 16643981419) (lf 55528894308389) (lf 55528894308389)) (lf 1026932878649893058) (lf 106993846205060452603936802) (lf 3227975))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (lf 15906250925) (lf 7449731143) (lf 16040714415)) (node (node (lf 1543675923) (lf 14362001443) (lf 1543675923) (lf 1543675923)) (lf 1098977826827436180) (lf 1098999269653250196) (lf 16980598971)) (node (node (lf 102815008792731) (lf 15435874371) (lf 102815008792731) (lf 102815008792731)) (lf 12819325087) (lf 9298154428528259072156) (lf 3522833)) (node (lf 56628540203047) (lf 127008023060679) (lf 9003056068993060733092) (lf 3424597))) (node (node (node (lf 9731907719) (lf 138548129792016) (lf 9731907719) (lf 9731907719)) (lf 11879702695) (lf 53331750395977) (lf 2056437)) (node (node (lf 46731190509573) (lf 100066832859176) (lf 46731190509573) (lf 46731190509573)) (lf 3691421737) (lf 1794139) (lf 9445872513900345000124)) (node (node (lf 121506572181645) (lf 136352864600136) (lf 121506572181645) (lf 121506572181645)) (lf 17248542897) (lf 15101321431) (lf 3227941)) (node (lf 8486285992611741450374) (lf 1477224663142154248) (lf 9076870068535266164902) (lf 3473761))) (node (node (node (lf 112710479126669) (lf 136349911810076) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 1008921229322190992) (lf 16712114405)) (node (node (lf 47832446984211) (lf 109963242962996) (lf 47832446984211) (lf 47832446984211)) (lf 9224227824150620029082) (lf 51133398294557) (lf 1153058959534047422)) (node (node (lf 999903581552427150) (lf 138552827412566) (lf 999903581552427150) (lf 999903581552427150)) (lf 1859779) (lf 1585320401457348688) (lf 3506485)) (node (lf 97318121808009) (lf 1679555) (lf 1117020815994978472) (lf 3506535)))) (node (node (node (node (lf 4630585349) (lf 3473785) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 14832738501) (lf 139104127590573)) (node (node (lf 927837191354310790) (lf 11275624488) (lf 927837191354310790) (lf 927837191354310790)) (lf 4094074901) (lf 1531274456545771540) (lf 3080313)) (node (node (lf 10134659209) (lf 136351656640566) (lf 10134659209) (lf 10134659209)) (lf 16980091053) (lf 123709890928797) (lf 3326211)) (node (node (lf 88255274414894044026257412) (lf 138555109113976) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 47834058006599) (lf 59930162274341) (lf 3457353))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 12684992653) (lf 14966989007) (lf 202317522370608)) (node (node (lf 10403094675) (lf 15301640227) (lf 10403094675) (lf 10403094675)) (lf 3691307031) (lf 1540282755446358086) (lf 2072701)) (node (node (lf 120409073901723) (lf 1925315) (lf 120409073901723) (lf 120409073901723)) (lf 1564855) (lf 53332690034719) (lf 3227925)) (node (lf 88859811120685952352403462) (lf 118211393151111) (lf 1612349146651181126) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 92369446043676) (lf 110512261111943) (lf 110512261111943)) (lf 11745419407) (lf 53331750363153) (lf 2056439)) (node (node (lf 10537312403) (lf 116559507521576) (lf 10537312403) (lf 10537312403)) (lf 171531867439144) (lf 14967087323) (lf 17249034479)) (node (node (lf 990895282651873428) (lf 125358553464916) (lf 990895282651873428) (lf 990895282651873428)) (lf 17181425852) (lf 15101321375) (lf 3326247)) (node (lf 2751782949) (lf 114912455614601) (lf 128108608659625) (lf 3228003))) (node (node (node (lf 112161730035853) (lf 92369580261406) (lf 112161730035853) (lf 112161730035853)) (lf 11879686289) (lf 5839167571) (lf 16980549845)) (node (node (lf 47832446984199) (lf 125356405981236) (lf 47832446984199) (lf 47832446984199)) (lf 68723570860061) (lf 53332555767837) (lf 17249050849)) (node (node (lf 53328528777233) (lf 15772418144) (lf 53328528777233) (lf 53328528777233)) (lf 55531042054213) (lf 1585320401457250336) (lf 3473719)) (node (lf 792726454291169416) (lf 1794255) (lf 876643) (lf 3285391)))) (node (node (node (node (lf 78582687194285503361908741) (lf 3219847) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 7315267629) (lf 14832738445) (lf 1067481769849749676)) (node (node (lf 114908697059465) (lf 12215148598) (lf 114908697059465) (lf 114908697059465)) (lf 103915996995749) (lf 117112149942421) (lf 136905708437736)) (node (node (lf 10067542152) (lf 14227767363) (lf 10067542152) (lf 10067542152)) (lf 139100905971869) (lf 139103053717709) (lf 3449251)) (node (lf 125906229502117) (lf 56629748359175) (lf 1603340847750348836) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 13087408144) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288719399) (lf 16040714439) (lf 1007715)) (node (node (lf 12013723795) (lf 1925155) (lf 12013723795) (lf 12013723795)) (lf 105015642742935) (lf 12617996332616565440534) (lf 68726792364093)) (node (node (lf 1286173) (lf 16913031292) (lf 1286173) (lf 1286173)) (lf 12819325111) (lf 52232909938719) (lf 3391773)) (node (lf 100616656707719) (lf 8486466154191170060422) (lf 128108608643239) (lf 3490135))) (node (node (node (lf 13490266249) (lf 13087506460) (lf 13490266249) (lf 13490266249)) (lf 16040452239) (lf 114912858284177) (lf 2056419)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 12819341499) (lf 14967070875) (lf 17248936159)) (node (node (lf 86441664234464075638292494) (lf 136353669906516) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1597507) (lf 122609976598687) (lf 3522857)) (node (lf 26940786647049) (lf 1044949476249747652) (lf 136904835899593) (lf 3424613))) (node (node (node (lf 9961593105864873598982) (lf 13087522846) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 3691421747) (lf 5839151123) (lf 16443416757)) (node (node (lf 14429642899) (lf 136351522422836) (lf 14429642899) (lf 14429642899)) (lf 68723570745373) (lf 51132995575837) (lf 2105569)) (node (node (lf 319523) (lf 15301697636) (lf 319523) (lf 319523)) (lf 55531042021381) (lf 141302345474257) (lf 3178813)) (node (lf 385069) (lf 1053962173398220994) (lf 1925347) (lf 3441009))))) (node (node (node (node (node (lf 1204359) (lf 3391859) (lf 1204359) (lf 1204359)) (lf 1532077) (lf 6241755205) (lf 7315693613)) (node (node (lf 113810124972175) (lf 125354929586206) (lf 113810124972175) (lf 113810124972175)) (lf 12148170899) (lf 14430134419) (lf 2023655)) (node (node (lf 14429642887) (lf 116560447045686) (lf 14429642887) (lf 14429642887)) (lf 103916399665309) (lf 139103322218715) (lf 3162371)) (node (node (lf 1466531) (lf 15772467302) (lf 1466531) (lf 1466531)) (lf 125908377215173) (lf 140752589652176) (lf 3178821))) (node (node (node (lf 4764917767) (lf 3473789) (lf 4764917767) (lf 4764917767)) (lf 11879686309) (lf 6376005711) (lf 13503516619794991923246)) (node (node (lf 936845489248256136) (lf 13423108168) (lf 936845489248256136) (lf 936845489248256136)) (lf 846776247694688404) (lf 1098999269653364884) (lf 8389615675)) (node (node (lf 32437673631771) (lf 15033983072) (lf 32437673631771) (lf 32437673631771)) (lf 1432179320012849182) (lf 8265136760400524181660) (lf 3211529)) (node (lf 25841275035655) (lf 118211393167559) (lf 9003074085041039229124) (lf 3457357))) (node (node (node (lf 40134925950981) (lf 125353990062096) (lf 40134925950981) (lf 40134925950981)) (lf 7449468967) (lf 1712209) (lf 679987)) (node (node (lf 46731190509587) (lf 16912449571) (lf 46731190509587) (lf 46731190509587)) (lf 1107986125593821334) (lf 1108003719927611542) (lf 1711436585126035516)) (node (node (lf 85837127663781805736230924) (lf 126457259802696) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819226783) (lf 15101321435) (lf 3473695)) (node (lf 127005875298439) (lf 1477224663142154308) (lf 9076870068535266394278) (lf 3375457))) (node (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (lf 3288702993) (lf 123709085524113) (lf 1728691)) (node (node (lf 117110136348821) (lf 100067638165556) (lf 117110136348821) (lf 117110136348821)) (lf 16845889723) (lf 53332555817045) (lf 1153058960071049438)) (node (node (lf 999886538786652302) (lf 14362173526) (lf 999886538786652302) (lf 999886538786652302)) (lf 1614019) (lf 53332690051105) (lf 3440943)) (node (lf 97318121824393) (lf 1044949476249731208) (lf 1117020816129425576) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3408249) (lf 1597587) (lf 1597587)) (lf 1925295) (lf 14832771277) (lf 68726792429613)) (node (node (lf 927828394321764486) (lf 136350046027806) (lf 927828394321764486) (lf 927828394321764486)) (lf 1482805) (lf 51132995510293) (lf 16577781943)) (node (node (lf 118209782210711) (lf 126456051843126) (lf 118209782210711) (lf 118209782210711)) (lf 12685058205) (lf 139103053766813) (lf 3252619)) (node (node (lf 55528894341157) (lf 16644923512) (lf 55528894341157) (lf 55528894341157)) (lf 1026937276696404162) (lf 15504023779) (lf 3375433))) (node (node (node (lf 13355786375) (lf 85771570872336) (lf 13355786375) (lf 13355786375)) (lf 12684992677) (lf 7449862223) (lf 1076488969238724782)) (node (node (lf 3422724115) (lf 14362632278) (lf 3422724115) (lf 3422724115)) (lf 9002857884217955877012) (lf 1761367) (lf 2056411)) (node (node (lf 120407194837147) (lf 15436636262) (lf 120407194837147) (lf 120407194837147)) (lf 1564859) (lf 9298167940976408625308) (lf 3473683)) (node (lf 56628540137479) (lf 118210990497927) (lf 9003074083391570215076) (lf 3473749))) (node (node (node (lf 110510650499207) (lf 86871887822876) (lf 110510650499207) (lf 110510650499207)) (lf 12819243183) (lf 5436448841) (lf 2007267)) (node (node (lf 46732801187861) (lf 11274838056) (lf 46732801187861) (lf 46732801187861)) (lf 8120623157) (lf 6376104027) (lf 9445872513899808129212)) (node (node (lf 121508719730837) (lf 138551887888456) (lf 121508719730837) (lf 121508719730837)) (lf 17248526513) (lf 123710025162911) (lf 3326245)) (node (lf 8486322024707295297670) (lf 1477224663142137864) (lf 9076870067985174806694) (lf 3490145))) (node (node (node (lf 112711552868493) (lf 138548935098396) (lf 112711552868493) (lf 112711552868493)) (lf 11879702673) (lf 1008921229322158224) (lf 16712114389)) (node (node (lf 30238650327047) (lf 116560312827956) (lf 30238650327047) (lf 30238650327047)) (lf 1548349) (lf 68725718605853) (lf 1153056760510791870)) (node (node (lf 18144022470673) (lf 125359358771296) (lf 18144022470673) (lf 18144022470673)) (lf 1613893) (lf 12986944728738600452128) (lf 3522869)) (node (lf 128104984289445) (lf 1794253) (lf 1925227) (lf 3539303)))) (node (node (node (node (lf 2483200005) (lf 3506553) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 15906480325) (lf 130307497500845)) (node (node (lf 26940249612297) (lf 12080021539) (lf 26940249612297) (lf 26940249612297)) (lf 3557072917) (lf 1531270608053633044) (lf 1153058410315284712)) (node (node (lf 10067542152) (lf 138550679928886) (lf 10067542152) (lf 10067542152)) (lf 16980091037) (lf 139103322218701) (lf 3350935)) (node (lf 99517413531813) (lf 56630151028807) (lf 1603340847750594628) (lf 3490121))) (node (node (node (lf 11208417415) (lf 98965710602256) (lf 11208417415) (lf 11208417415)) (lf 15906349229) (lf 16040730831) (lf 1657385143260282928)) (node (node (lf 12013707411) (lf 15302156388) (lf 12013707411) (lf 12013707411)) (lf 11437260579116744491030) (lf 1540282755446358038) (lf 68727732019293)) (node (node (lf 981886983952629915) (lf 16643981379) (lf 981886983952629915) (lf 981886983952629915)) (lf 12819226783) (lf 53332690001999) (lf 3326229)) (node (lf 100617059377319) (lf 127008023044231) (lf 1612349146651181094) (lf 3408215))) (node (node (node (lf 11342585993) (lf 98966515908636) (lf 11342585993) (lf 11342585993)) (lf 16040452263) (lf 5436416017) (lf 2023651)) (node (node (lf 12147925139) (lf 117659019165736) (lf 12147925139) (lf 12147925139)) (lf 1531963) (lf 14832853203) (lf 17249034463)) (node (node (lf 990895282651873420) (lf 126458065109076) (lf 990895282651873420) (lf 990895282651873420)) (lf 140750240579760) (lf 14967070935) (lf 3408169)) (node (lf 22542605918217) (lf 128106595147913) (lf 136904835915977) (lf 3309923))) (node (node (node (lf 17043571204103) (lf 98966650126366) (lf 17043571204103) (lf 17043571204103)) (lf 11879653521) (lf 6107603027) (lf 16980549813)) (node (node (lf 10256632915856606773254) (lf 126455917625396) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 33538661785629) (lf 68725987057741) (lf 2105597)) (node (node (lf 1297054836638056464) (lf 136354475212896) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 46734143692805) (lf 1585320401323032608) (lf 3506487)) (node (lf 1044928033423917192) (lf 1925327) (lf 1007723) (lf 3309935)))) (node (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (lf 4094009381) (lf 15906480269) (lf 1135037413930401964)) (node (node (lf 114910844559497) (lf 1597475) (lf 114910844559497) (lf 114910844559497)) (lf 103915996995733) (lf 121510330671253) (lf 140754200477928)) (node (node (lf 1228936) (lf 14228676692) (lf 1228936) (lf 1228936)) (lf 139100905906333) (lf 121510330736797) (lf 3482023)) (node (lf 810742502202319010) (lf 56630687948871) (lf 125909316706469) (lf 3244363))) (node (node (node (lf 1122313) (lf 109960827043856) (lf 1122313) (lf 1122313)) (lf 4228259887) (lf 13893165199) (lf 1007699)) (node (node (lf 14161207443) (lf 1335403) (lf 14161207443) (lf 14161207443)) (lf 135801968320663) (lf 122609976533143) (lf 1711436586065690716)) (node (node (lf 33537319477275) (lf 116561655005256) (lf 33537319477275) (lf 33537319477275)) (lf 12819325087) (lf 52232641437727) (lf 3440925)) (node (lf 127005875314855) (lf 8486466157489704943750) (lf 131407277777095) (lf 3440987))) (node (node (node (lf 900812294115631238) (lf 109961632350236) (lf 900812294115631238) (lf 900812294115631238)) (lf 8781505959783715618958) (lf 123709085573265) (lf 2056403)) (node (node (lf 117110136283283) (lf 11275165736) (lf 117110136283283) (lf 117110136283283)) (lf 12685107379) (lf 14698569883) (lf 17248936127)) (node (node (lf 86441664369572614550798358) (lf 138552693194836) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 565315) (lf 14967038111) (lf 3162411)) (node (lf 3288670217) (lf 936859236700815496) (lf 136904835899561) (lf 3457381))) (node (node (node (lf 87420906365063) (lf 109961766567966) (lf 87420906365063) (lf 87420906365063)) (lf 3557187603) (lf 14430150867) (lf 2040055)) (node (node (lf 10671546503) (lf 138550545711156) (lf 10671546503) (lf 10671546503)) (lf 11658617006051033448476) (lf 68725718556701) (lf 141304224751841)) (node (node (lf 417827) (lf 15772450916) (lf 417827) (lf 417827)) (lf 97926681079912863791333380) (lf 1153045214564942032) (lf 3326269)) (node (lf 483375) (lf 1679437) (lf 2056427) (lf 3457393))))) (node (node (node (node (node (lf 1335431) (lf 3424627) (lf 1335431) (lf 1335431)) (lf 1925293) (lf 7315497029) (lf 8389501005)) (node (node (lf 96217938911367) (lf 126454441230366) (lf 96217938911367) (lf 96217938911367)) (lf 12550856883) (lf 14698569875) (lf 2023639)) (node (node (lf 14429905047) (lf 117659958689846) (lf 14429905047) (lf 14429905047)) (lf 139100906021045) (lf 123709890977949) (lf 3187075)) (node (node (lf 1859747) (lf 136354877866086) (lf 1859747) (lf 1859747)) (lf 125908377247941) (lf 1859683) (lf 3227973))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 7449747535) (lf 16040911055)) (node (node (lf 936845489248239752) (lf 14227767331) (lf 936845489248239752) (lf 936845489248239752)) (lf 1098981675319574692) (lf 1098995421161226388) (lf 2072827)) (node (node (lf 50029859676187) (lf 15301640259) (lf 50029859676187) (lf 50029859676187)) (lf 1432179319744348190) (lf 9298167940976811344028) (lf 3326221)) (node (lf 56628003282983) (lf 127007486189767) (lf 9003074085041039229092) (lf 3375445))) (node (node (node (lf 40134926016521) (lf 15771762704) (lf 40134926016521) (lf 40134926016521)) (lf 7449600047) (lf 53331750412361) (lf 1666398938913718322)) (node (node (lf 46732801122323) (lf 16912769148) (lf 46732801122323) (lf 46732801122323)) (lf 1107989974220062870) (lf 1108007568553853078) (lf 9445872513900345131228)) (node (node (lf 103914386186389) (lf 13422649416) (lf 103914386186389) (lf 103914386186389)) (lf 12819341489) (lf 123710025195679) (lf 3522847)) (node (lf 6715398561535624495238) (lf 12101424440460528091144) (lf 8781695141208057757862) (lf 3408225))) (node (node (node (lf 9887797121270329483268) (lf 126454307012636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 3288670225) (lf 1008921229322191048) (lf 9224480056518695862450)) (node (node (lf 954862087519248530) (lf 12080144436) (lf 954862087519248530) (lf 954862087519248530)) (lf 12550824091) (lf 68725987057755) (lf 1153058960071049406)) (node (node (lf 999903581552459926) (lf 15772336214) (lf 999903581552459926) (lf 999903581552459926)) (lf 1630403) (lf 53332689952801) (lf 3424565)) (node (lf 128104984289447) (lf 12175328519692063703106) (lf 1049465172316979368) (lf 3424615)))) (node (node (node (node (lf 106663500726406) (lf 3424633) (lf 106663500726406) (lf 106663500726406)) (lf 1532067) (lf 15906513101) (lf 110016824868412175078228012)) (node (node (lf 927837190414786694) (lf 138549069316126) (lf 927837190414786694) (lf 927837190414786694)) (lf 29140480991253) (lf 1531274456545771588) (lf 16577650871)) (node (node (lf 118209782145159) (lf 12214689846) (lf 118209782145159) (lf 118209782145159)) (lf 16980091061) (lf 123709890928845) (lf 3260675)) (node (node (lf 55528894275589) (lf 16912449643) (lf 55528894275589) (lf 55528894275589)) (lf 1026937276964839618) (lf 8634112179769926238370) (lf 3408201))) (node (node (node (lf 10134610055) (lf 86871082516496) (lf 10134610055) (lf 10134610055)) (lf 11611185293) (lf 6375989263) (lf 7315529777)) (node (node (lf 82814444134824463330082835) (lf 15033172003) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1098981675319459988) (lf 52232641470535) (lf 2056379)) (node (node (lf 102815008776339) (lf 1925187) (lf 102815008776339) (lf 102815008776339)) (lf 12819292335) (lf 1826911) (lf 3522835)) (node (lf 88858040197222780681601030) (lf 127007083520135) (lf 9003074085041038983332) (lf 3490133))) (node (node (node (lf 11342520455) (lf 10469269532) (lf 11342520455) (lf 11342520455)) (lf 16040468655) (lf 6510223437) (lf 2007251)) (node (node (lf 46732801122309) (lf 13087604776) (lf 46732801122309) (lf 46732801122309)) (lf 8120623145) (lf 8255168603) (lf 9335178535360133824700)) (node (node (lf 846763051944411276) (lf 117661971955796) (lf 846763051944411276) (lf 846763051944411276)) (lf 12752224432) (lf 15101321423) (lf 3211559)) (node (lf 1384489) (lf 110514274869385) (lf 136904835916005) (lf 3514795))) (node (node (node (lf 94568470151309) (lf 10603487262) (lf 94568470151309) (lf 94568470151309)) (lf 11879686313) (lf 1008921229187940496) (lf 16712114357)) (node (node (lf 47830836371463) (lf 117659824472116) (lf 47830836371463) (lf 47830836371463)) (lf 33539064504349) (lf 53332555767885) (lf 1126035162746568894)) (node (node (lf 53328528793629) (lf 126458870415456) (lf 53328528793629) (lf 53328528793629)) (lf 46734412161093) (lf 1585320401457348640) (lf 3408183)) (node (lf 128104447385737) (lf 1925325) (lf 893035) (lf 3309933)))) (node (node (node (node (lf 4630683653) (lf 3539321) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 13758931085) (lf 139104127393965)) (node (node (lf 82209907429028706310520840) (lf 12080930868) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 33538661720085) (lf 12544200348022960848916) (lf 1153058410315284712)) (node (node (lf 10067542152) (lf 13422362691) (lf 10067542152) (lf 10067542152)) (lf 103915996946589) (lf 123709890863261) (lf 3391749)) (node (lf 125905692598437) (lf 56630687899719) (lf 1603340847750594596) (lf 3539273))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (lf 15906218125) (lf 14027448463) (lf 202317522141232)) (node (node (lf 14161191059) (lf 15435874339) (lf 14161191059) (lf 14161191059)) (lf 105015642841255) (lf 1540278906820018198) (lf 68727732019261)) (node (node (lf 981886983818403986) (lf 16644595832) (lf 981886983818403986) (lf 981886983818403986)) (lf 1564847) (lf 53332690001951) (lf 3211543)) (node (lf 96218610196615) (lf 7896134315035445444742) (lf 1612345298024710182) (lf 3424599))) (node (node (node (lf 13490069641) (lf 100066027552796) (lf 13490069641) (lf 13490069641)) (lf 12819226767) (lf 6510223377) (lf 2023635)) (node (node (lf 14295408787) (lf 123156577386536) (lf 14295408787) (lf 14295408787)) (lf 4094124083) (lf 16846135515) (lf 17249001711)) (node (node (lf 990895282651824268) (lf 14227955796) (lf 990895282651824268) (lf 990895282651824268)) (lf 17181425840) (lf 14967070879) (lf 3424553)) (node (lf 26940786663433) (lf 128107132035269) (lf 136904835915945) (lf 3375461))) (node (node (node (lf 25840603766799) (lf 100066161770526) (lf 25840603766799) (lf 25840603766799)) (lf 797232803100295312) (lf 5704933395) (lf 16443547861)) (node (node (lf 10671546515) (lf 12080472116) (lf 10671546515) (lf 10671546515)) (lf 68723570810925) (lf 68725987057693) (lf 17249018081)) (node (node (lf 1335331) (lf 138553498501216) (lf 1335331) (lf 1335331)) (lf 55530236715013) (lf 123710025212113) (lf 3522871)) (node (lf 1044931881915957384) (lf 1794243) (lf 1941739) (lf 3375473)))) (node (node (node (node (lf 2617319431) (lf 3391869) (lf 2617319431) (lf 2617319431)) (lf 7315234853) (lf 8707854109071898083468) (lf 1957999)) (node (node (lf 792713258540826760) (lf 1335363) (lf 792713258540826760) (lf 792713258540826760)) (lf 103915996881045) (lf 134705007206549) (lf 140754200461544)) (node (node (lf 1212552) (lf 14362001475) (lf 1212552) (lf 1212552)) (lf 9298010295745849426076) (lf 139103053717661) (lf 3514795)) (node (lf 1026915284316102818) (lf 56630687883271) (lf 130307766132933) (lf 3260747))) (node (node (node (lf 40133315338247) (lf 116557896908816) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 16040845519) (lf 1007667)) (node (node (lf 14161240211) (lf 1925283) (lf 14161240211) (lf 14161240211)) (lf 855784546461073558) (lf 1108007568553951430) (lf 1711436586065690684)) (node (node (lf 33537319477269) (lf 117661166649416) (lf 33537319477269) (lf 33537319477269)) (lf 105015642808479) (lf 12913153249393756454942) (lf 3522845)) (node (lf 127004935774343) (lf 1646665) (lf 131407277777063) (lf 3277149))) (node (node (node (lf 1155085) (lf 116558702215196) (lf 1155085) (lf 1155085)) (lf 1450033) (lf 123709085556937) (lf 2056371)) (node (node (lf 12147990677) (lf 15771959336) (lf 12147990677) (lf 12147990677)) (lf 12685107355) (lf 16846119067) (lf 17248805055)) (node (node (lf 86441664369572614550765582) (lf 123159664394326) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 581699) (lf 14966972575) (lf 3195179)) (node (lf 10920688686960707141640) (lf 8560226109437932765320) (lf 128108474212521) (lf 3506533))) (node (node (node (lf 96216999387271) (lf 116558836432926) (lf 96216999387271) (lf 96216999387271)) (lf 3691405331) (lf 14698586323) (lf 16712130791)) (node (node (lf 12282224791) (lf 12214362166) (lf 12282224791) (lf 12282224791)) (lf 12685107381) (lf 68725718491165) (lf 17249050873)) (node (node (lf 811043) (lf 136354743648356) (lf 811043) (lf 811043)) (lf 97926681115943859833552900) (lf 123709958095056) (lf 3277119)) (node (lf 10994736881380318609442) (lf 5436448837) (lf 1941613) (lf 3482023))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12ca4cac3970965 0x3a4cbc39d0a6a 0x196416349998096 0x194415742bf857e) (w 0xa0416142a5854a 0x266e23984b4858f 0x2676116822f029d 0x267e35e863d091d)) (q (w 0x1c6c38e88230f5a 0xdcc2cd87db0fba 0xcdc109471d8c02 0x17641ef49a1865a) (w 0x2696028800e9347 0x1f624d3c6fb0b09 0x105c03849a99042 0x1b4432586cc882f))) (q (q (w 0x1b4618682a88d9b 0x26ae3438559097d 0x1e344d6c82b0f65 0x26c6410881e935f) (w 0x19342d749b38f8e 0x7941a745a98b52 0x26d612d808e8b5f 0x26de32b865d0dc9)) (q (w 0xfea4dcc6450969 0x128a4ddc54f0a8a 0x1292251c4ab0c9e 0x12ae33986c70cba) (w 0x26f633986a70d8d 0x130a4dfc4730925 0x270e08089c18d0e 0x3a4e2c0d5001d)))) (q (q (q (w 0x12da4e3c0f701fa 0x131a4e4c47301e2 0xe94260c4c10cae 0x192415449cb8a92) (w 0x273e4d887f8939b 0x4da4e8c6310d7a 0x264a4e9c289050e 0x84a4eac66f0cea)) (q (w 0x16ca195c32b066a 0x208439d43358b12 0x1b2a4ebc7c70e77 0x12924ecc6a70dea) (w 0x20ac3d349db81c6 0x192434e49dd8f66 0x206c3cd469f8d3e 0x278619c816293bf))) (q (q (w 0x278e187867513b1 0x12524f2c82b0f89 0x11cc25989e793ba 0x1c8c401864693d3) (w 0x200e37d85808e47 0x23b423e855d1381 0x264a4f5c8ef10ea 0x1ee24f6c6f90dea)) (q (w 0xafa4f7c7e90ffe 0x178434f49f18686 0x27d6489890313e7 0xb0a4fbc6410b31) (w 0x1ea24fcc6890686 0x27f63e389fb9042 0x1246239856d0922 0x1eca4ffc5df0b49))))) (q (q (q (q (w 0x280625989e593ca 0x15c43e6c7cf0f99 0x28161d584c49407 0x1eaa503c6690d31) (w 0xe0425047ab9022 0x282e35386c89413 0x13024edc67b13b5 0x1cdc07a4a0d875a)) (q (w 0x2154071885e8e6f 0x28461378212941f 0x284e45489591341 0x232250ac3810945) (w 0x23aa50bc8d301c6 0x1fda50cc93d01c6 0x23f250dc7e31056 0x15c250ec66f0cd2))) (q (q (w 0x38c4824a1f8a5e 0x38c4ad4a2191ca 0x38c08d4a2391f6 0x19a4339895a944b) (w 0x23bc50288f4944f 0x1d8c3e187a09453 0x1a62515c1ff07ce 0x19a447d4a2d8d02)) (q (w 0x1a0c34c4a2f8cea 0x252c33788ea9463 0x28d614282a89467 0x1a6a51bc0dd001d) (w 0xeb40074a398bc2 0x28f60ca82a49477 0xd5a51fc63f0531 0x11f42524a418672)))) (q (q (q (w 0x291634482c29487 0xcc4523c1bb057d 0x292e06981149493 0xd42526c33902d5) (w 0xc3c0ca8a4f9342 0x294e14482c294a3 0x1b2a52ac33306a5 0x84a18dc31b0cea)) (q (w 0x15744e14a578d56 0x37c07088ec9387 0xa041544a0f941e 0xf8420583e294b3) (w 0x1ce638a873894b7 0x3a52ec2250425 0x1eb252fc8c3126e 0x298e3ee8a618ffe))) (q (q (w 0xafa532c9fd0ae9 0xcec1094a67836a 0xa6432284968677 0x29ae532849894d3) (w 0x28ea536c7cf0f5d 0x60c0fa4a3b86ce 0x17fc3664a6f8302 0x29ce408880e94e3)) (q (w 0x1f8a53ac9fb1019 0x29e63eb8a779056 0x29ee32b86650589 0x7fa53ec6890589) (w 0x19f434c47638ec6 0x2a0628b89ba94ff 0xc6a541c5530b05 0x964316431b8a32)))))) (q (q (q (q (q (w 0x26ec35686e50dd2 0x2a1622c845f07f6 0x2932543ca750d25 0x3ec0074a4d8aa6) (w 0x37c08f4a89820a 0x21c443d800e9517 0x40408280fb10f7 0x24844e38880951b)) (q (w 0x512546ca8d115a 0x271c43f4a8f89ee 0xb12548c91d1152 0x61444d8a938d1e) (w 0x41c44d4a958306 0x3e40074a979512 0xc541ac4a998206 0x2a7640888229537))) (q (q (w 0x285254fc4d70ccd 0x2944204a158a3a 0x2a8e01e811e9543 0x472552c1730ae1) (w 0x19b434d4aa780ae 0x944125834e9553 0x2ab6061811a9557 0x105430e4aaf81d2)) (q (w 0x2ace1c285aa9563 0x1eda55ac36d0789 0x20443c84ab79022 0xf2c55cc7c90f23) (w 0x1b9255ec5731577 0x20443b84abf8d4e 0x2b06404870a8ee3 0x1872561c0030ec2)))) (q (q (q (w 0x2b162d285ab0462 0x1874115823103f1 0xc1c18c8212958f 0xc560879c860f) (w 0x197c3774ac187ce 0x1c6440f86c09593 0x2b364d986c09597 0x20243ce4acf8aea)) (q (w 0x2b4e31d859695a3 0x1e3a56ac2810555 0xf1456bc7a91042 0x2b6e30885a495b3) (w 0x84a56ec2ed0551 0x1662184c309063a 0x1c54389431d8316 0x16ac1158ab08e27))) (q (q (w 0x1c560cc85a703f2 0x1f6424786410b29 0x199a558c7190f52 0x1f3c3dd4adf850e) (w 0x28d2571c77515c3 0xa1c1094a3581b2 0x2b9e354866695cb 0x2ba627980cd0925)) (q (w 0xd4a575c9b30ae9 0x28042b74aed8652 0x2bbe4fe856e9403 0x12ca578c6011215) (w 0x11442ba4af388e6 0x2bde566856e95eb 0x1e5257cc6af0425 0xc4419547958f9e))))) (q (q (q (q (w 0x15ca57dc35906ae 0xdcc2474afd88ae 0x2c06337869695ff 0x1264581c7ab1045) (w 0x16ac2ff836d0d7a 0x18f42494b058b4e 0x208c3d78b078d82 0x1d9c3b5871b0e3e)) (q (w 0x1c3438580028e37 0x1d9e33585a48e1b 0x250a584c12b02cd 0xdcc4794b0b8c02) (w 0xdcc4814b0d91d6 0xa041534b0f9216 0x2c4e22988349623 0x1dda3adc7210eb5))) (q (q (w 0xa1400747778e42 0x2c5e0dc8212962b 0xf2a58cc60111e5 0x1c843b64b1b88a2) (w 0x1db613a80a68e43 0x2c761bd83751285 0x7fa58fc275069d 0x66c5884ac39586)) (q (w 0x2c8e22883c49643 0x124a3b0c76103fd 0x2c9e35e8b259606 0x124c594c63d0d79) (w 0x1652595c7a7103a 0x1e741f34b2d8c76 0x2cc617f8212965f 0xc1618b83050425)))) (q (q (q (w 0x123c18bc63d0d81 0x1c6638c87a9103e 0x1f2c599c7ff0ff9 0x2cde2ba8639166b) (w 0x1e3a59cc3730789 0x8b41544b3b9352 0x2cfe3ff8792967b 0x20f25a0cad70929)) (q (w 0xa5a1c45108ae 0x59a382c7070e0a 0x62c4c047078252 0xd3a5a2c66b143a) (w 0x2d2612f8b4785da 0x1b9a5a5c4f30add 0x17f457c4b4d8666 0x1ab42ab86ee95f3))) (q (q (w 0x2d4635386e6969f 0x209a5a9c4f310ad 0xd0c377471f8e3e 0x2d5e094815296ab) (w 0x2d6625c89e50ae5 0x2d6e24082890ccd 0x119a5aec33d0ddd 0x2d7e04f80a500d6)) (q (w 0x2d863e787df0b35 0x119a5b1c0e90229 0x2d96052809f0822 0x2ba25b3c51f0949) (w 0x2da623984f314ca 0x1a762e0867f0d39 0x1b125b5c0c30231 0x30c2494b6d8c02))))))) (q (q (q (q (q (q (w 0x2dc638d829896df 0x2dce17c816f15ed 0x130a5bac6010d79 0xb9c3334b7788fa) (w 0xbdc35f42e785d2 0x27942b542e98c12 0x2dee01e811496f3 0x15041f389df0f81)) (q (w 0x277e3578b5c8a83 0x47a5aec253011d 0x2b8c25b4b7d80b6 0x19bc34d4ae3856a) (w 0x2e064138b7496ff 0x1a72598c30b1661 0x10542d3469d8df2 0x2c0c2474b838b56))) (q (q (w 0x129a5c2c3730d8a 0x20ac3eb4b8788fa 0x26fc58186c09713 0x2e2e17c80cd09fa) (w 0x67a5c6c2530125 0x74c2db4b8f844a 0x2e4632085b283a7 0x9b45984b93896e)) (q (w 0x26fa5cac35706a6 0x16841534b9789fa 0x1a6432986590d92 0x26822d0c66f0d3e) (w 0xc3c36483530c26 0x9cc4d04b998d4e 0x16b25cdc35306b2 0x66c11582a70cc6)))) (q (q (q (w 0x2e761a983591342 0x1b2432f8225054d 0x11541e54b9f8456 0x2e8e04180a49743) (w 0x28aa5d2c4fd0925 0xf825d3c125024e 0x19b434c4ba98bca 0x17225d6c7031757)) (q (w 0x2ebe33f85cf0b1a 0x84a5d8c06902ad 0x89c13b4bb38c52 0x2ede56b83cc976b) (w 0x1f6a5dcc7031459 0x166c35f8bbb953a 0x2ee65dc88ee977b 0x2efe2418543097d))) (q (q (w 0x27de1b989f70929 0x2f061ac82250549 0x124a5e1c48114bd 0x2cc25e2c99b13ba) (w 0x84a5e3c30f1322 0x1ba25e4c3010622 0x154c3744bcb8a5e 0x2f3e1b685ac979b)) (q (w 0x12da592cb250d81 0xa9a5e8c5b913de 0x2f4e1028283033e 0x1f925eac64b0dcd) (w 0xe41624bd79042 0x6241524bd9806e 0x2f76295857c97b7 0x129a5efcb3b0791))))) (q (q (q (q (w 0x230c51b83851786 0x19042db4a378cf2 0x2f862ea869a9787 0x18cc3fdc8110ff5) (w 0x9440e54be38fce 0x199453d82c317cb 0x2f8e5f185b497cf 0x2f925f4c02b0239)) (q (w 0x131416282c317b2 0x2fa40e54be5820e 0x2fae16282c304a2 0xe5c4df89dd096d) (w 0x28fc3614bed88e6 0xad432284ba947f 0xad25f7c7730f72 0x1fac2db4bf18c7e))) (q (q (w 0x1eee3dd86430f9e 0x29a25f9c7030d3d 0x29a606682f909fa 0xd5c1ac832f1791) (w 0x12dc3dd8ae297eb 0x2b8e22f85848f77 0x49c2684bf78a2a 0x2fee58186c297f3)) (q (w 0x20443ed4bfd892e 0x3006531859497ff 0x2fb2601c7ff0fd1 0x2f5c3d44c0589fa) (w 0x11cc586849497af 0x41c54a4c07877e 0x72a5f2cbe5152b 0xb0c0c1824b0206)))) (q (q (q (w 0x5340734c098582 0x161408e811f0162 0x2452605c46500ae 0x30363348a1d0596) (w 0x303e48582cb11e5 0x9dc608c24f0dcd 0xd5c1a982271816 0x19bc336864b039e)) (q (w 0x12d2609c7030d32 0x5743a188110f6e 0x11cc3118621174e 0x1dc5d347b781e2) (w 0x57c0ae839d182b 0x20443ff874317de 0x1edc2da87e70fd2 0x145c078885502da))) (q (q (w 0x152c4dd88ef07fa 0x160c2c288350a5e 0x2684542821504e6 0x225447388f710ea) (w 0xb2c44b88e911f2 0xce42c483210352 0xbe40668a3e97df 0x145c411876910ae)) (q (w 0x26ec27188110ffe 0x160c2c287db0fba 0x24440c58a850b2e 0x2fbc3edc8e51202) (w 0x303460785890c02 0x1c0c34c866f0cd6 0x1d403b8ac2947f 0x5740af81250246)))))) (q (q (q (q (q (w 0xccc51f407582da 0xccc6064a3f9826 0x1b0a5f7c7030d32 0x1ffc40e877317e2) (w 0x16d43f187e91056 0x16240b687b701e2 0x21d23dbc1a90c02 0x23bc1fe87b70672)) (q (w 0x14bc2a589bb09c6 0x8542c1858510aa 0x20d44d08a851792 0x23e444a88e711ee) (w 0x1f6c165889711d2 0xcdc60785890c02 0xbb46058bef0666 0x19b43358a3f06b2))) (q (q (w 0xc8438186990cde 0xccc48247b79826 0x304c3db88ed0596 0x19ac336866f0bce) (w 0x73c5f9867d0d32 0x180435f47b78e06 0xb2c199890c8fb7 0x19f434c866f11ea)) (q (w 0x277424747e38e06 0x2432415c99b0fd3 0x19bc60488f50596 0xd5c33e86990ca2) (w 0x1edc38181cf0fc6 0x187c1c885cc8f6f 0x77c31a83c70346 0x16123f1c04708aa)))) (q (q (q (w 0x2a042c24a3f888a 0x187c3724a818b06 0x118c31a89bb17df 0x1f8c41b8a81088a) (w 0x1eb43b48a6910ae 0x1ffc3aa878f0ff2 0x166c3ec87dd1042 0x24044888b0f15e2)) (q (w 0xb2c0c589051206 0x26bc25a47d9981e 0x1f8e23980f1079a 0x152c2a988ef10ea) (w 0x20d42c080470a5e 0x123a540c463081a 0x23bc3ff84730f5a 0x16f431a84bf0ffa))) (q (q (w 0x160437284e30c3e 0x12d427187e897e3 0x21d423980f10b0a 0x26ec2a988ef1502) (w 0x23a45f8852f0a96 0x20aa3f4c8e511f2 0x21d4477847301e2 0x14bc2718a830a96)) (q (w 0x1fa422285830b0a 0x23945198b0d0c02 0x303460787d911da 0x1a7c2ea85cf0d22) (w 0x19b4327864d0c96 0x19fc38186990cde 0x1b9c2df82c08fb3 0x18045de47e98666))))) (q (q (q (q (w 0x2d843d7482b86e6 0x1eb43b48a689503 0x13142e082c49507 0x1fa43ec4b61820e) (w 0x1a7c34c864b0ca2 0x1f723ecc67f0e06 0x138c2514bbd8ffe 0x304e335869a97e3)) (q (w 0x266260bc67f0b9e 0x306608e811901aa 0xd5a3dbc7d90f6d 0x2cc419587d98496) (w 0x9cc1954c1b8616 0x97260ec35306b2 0x306c195826d0106 0x306e60e830b1662))) (q (q (w 0x2684598827306b1 0xd6260fcb95066e 0x1dac14c4c218456 0x1ebc18e87cf0c86) (w 0x3343ff848f0fba 0x62c1b98a8309fa 0x1dae54e880e8c87 0x12da3e7c6930d82)) (q (w 0x26b44054a9d9786 0xe5c34984b91847 0x1a4c61184b4984b 0xbaa614c473184f) (w 0xccc1604c2b8256 0x2f640074c2d8d12 0x131e26184c7016e 0x72c00481031831)))) (q (q (q (w 0x29d42494c2f84ee 0x30c62398a758d26 0x248442d84fd14be 0x2714083893b123a) (w 0x30bc34681c5058e 0x30c06f80d501c6 0xa0458882a9044a 0x13f46184c2f839e)) (q (w 0x30d601a8be89867 0xd4c3808c2f038e 0x2aae0e78aab069e 0x2444617c689058d) (w 0x92c598898d059e 0xd5a61bc6fb06ae 0x30e6598824b0df6 0x30dc01a89c51266))) (q (q (w 0x204c3494c379556 0x17e43734c3b8ffe 0xd5c1258b3115f2 0x46418582bd0df6) (w 0xaf44888c38857b 0x263461c42bd859e 0xaf65558c37057a 0x94415d8035038d)) (q (w 0x1c0461989149557 0x30e64068692986f 0x2aac1288be9038d 0xaf615e8333039e) (w 0x16643d9cb890f65 0x16241cb8373096e 0x263416789109713 0xc6e380831a987b)))))))) (q (q (q (q (q (q (q (w 0x21aa52ec24d14b9 0x30fe06180df174a 0xaba620c02d0b91 0x310e1858359044a) (w 0xaa4157828314b9 0x30dc42b42af86b2 0x245261bc0c301be 0x20543494c45861e)) (q (w 0x308e6118692988f 0x30b2624c0e3094d 0x11740504c4b8502 0xfec039802f04ee) (w 0x9341158113138a 0xd4c15785150a0a 0xc6c36586c906b2 0x268218dc701061e))) (q (q (w 0x19641538359044a 0x313e18589a0989b 0x313c1548c371899 0x14bc3754c378cb2) (w 0xd5c598824f1852 0x241c61b86fb06a6 0x194c48080e9152e 0xc6c60c8276986f)) (q (w 0x9345cf821305ca 0xc6e187835306b2 0x264a626c901122a 0x313416789370636) (w 0xc6e3db8c3d039e 0x1c0448a82cf1325 0x18e218dc7b70636 0xaa24e7c6bd139e)))) (q (q (q (w 0x2a2c0148c4d962a 0x2e8a627c30d01be 0x67c1554ba3869a 0x196c3734b15962a) (w 0xe3a628c6850b9a 0x2ba5d4cba914b6 0x1c2c001827f0246 0x14f41f3879d1012)) (q (w 0x125c1bd837900ea 0x1ffc3d687450e5a 0x18d429587fd0996 0x160c2c0844508be) (w 0xc84239861f0dc6 0x18d62f28ba884ff 0x1cb63268663054d 0x9fc31a86850b99))) (q (q (w 0x261c34285c884ff 0x1d164a585eb17da 0xe0c1eb89bb0b05 0x16b432a8a8487af) (w 0x196c3754a8587ba 0xe0c1eb89bb0b4e 0x10644d34a85950a 0x3144542861d08be)) (q (w 0xa7c4d08357049e 0x2a1633c830b1662 0x66c115872d0b4d 0xd645ce89a107ae) (w 0xf5e33c8a8506a6 0x3142542c36d0799 0xc2c59889a10c52 0x894396827e9753))))) (q (q (q (q (w 0xd4c1ac89a1042a 0x180460f88491752 0x262c35981cf0c6a 0x13f406188c1126a) (w 0x2234544896910d6 0x7401a8037138e 0xa345118937138a 0x47c08e80e901c6)) (q (w 0xf3213fc97f1516 0x31463c7863588aa 0x1ea44248821008e 0x252c4df8373183e) (w 0x13f4061897f04fe 0x24dc544896910d6 0x47c08e828d1446 0xf5a13fc9131516))) (q (q (w 0x271401b80350d66 0xf5e08f8937023a 0x1b8c1c4840b0b05 0x2ea42e68353173a) (w 0x2fb44c3858d0d0a 0x9fc33c83d71296 0x13f401a803712d2 0x38c51189c51512)) (q (w 0x47c074886b0186 0x24dc146811d1516 0xf5e5c782a484ff 0x9fa371c0470c69) (w 0x9fe3db86fb187a 0x2e3e32686630555 0xd5a5cec68b0b99 0x26843768c53849e)))) (q (q (q (w 0x312262ac6870a96 0xd5a62bc67b08fa 0x192c62cc9a11822 0x67c14282ab0c92) (w 0x73c1858b31001e 0x316e0148113126e 0x316c1ebc3d706b1 0x161262dc113039e)) (q (w 0x1c4c0014c5d881e 0x5140318ba68e27 0x2fe2031c16d0286 0x20243ce83e70d46) (w 0x18c06580030e16 0x1ee425d839d073e 0x20443ff873d0f7a 0xff40ef87570eb2))) (q (q (w 0x261c29789bb0352 0x262c32986850dd6 0x13f44608935126e 0x6a44c3470b88e6) (w 0x16943aa85d103be 0x161440f84191042 0x26ec22f83830d82 0x1b9c37686a10cb6)) (q (w 0x93c27e89370e16 0x256c4d0823906ae 0x24dc02b8a371092 0x172385c679007a) (w 0xaac0c4870b183e 0x22344b480a9050a 0x2cc44e38a89001e 0x3134621886b05da)))))) (q (q (q (q (q (w 0xa462d8679189e 0x30f40e780e90226 0x1edc48989370df6 0x3c45f6470b84fe) (w 0x2ea44b489870eab 0x1d5e1858b3118aa 0x1d123acc54b0981 0x1cb43ac896901e2)) (q (w 0xd4c1ac89a1044a 0x73c526888d0eae 0x1d164a5886b09fa 0x1dc5d382fb00c5) (w 0x1d0c0af815d00f2 0x16b239ec16d0e7a 0x9dc0cd87578456 0x2ea41a98359049a))) (q (q (w 0xdb41cb89870b1a 0x20843c783cd0796 0x1d644b489bf0f52 0x252c3a2867908aa) (w 0x13f4015802d004e 0x2714424886b134a 0x30c06f80d51446 0x73c38581191832)) (q (w 0x24dc37d8c3d051a 0x9fc01e87b71226 0x1e4c530848e84ff 0x2a5c61989068e17) (w 0x47c42b80c31442 0x2404146811d1516 0x1e4e3b586928e8b 0x215c27e8af10d8a)))) (q (q (q (w 0xf5e1eb82ed061a 0x12643d4882118a1 0x13f44818b0f106e 0x35442b89a51332) (w 0x24041eb80c301be 0xa458a43d7807a 0x288433d81191886 0xa340e783d7120a)) (q (w 0x1bb21ebc7451202 0x3a461b8c290a5e 0x24141c28c488f3b 0x1741ab824f0f3a) (w 0x241c05e8c1f1342 0x313454b800f1662 0x73c08c8c430052 0xf5c33c87451202))) (q (q (w 0x1d64618890687af 0x44c42b84fd005a 0x30c06f8a21138a 0x2404146874507ae) (w 0x1bec13f82cf07af 0x245213fc7b7187a 0x19d44ea8745859e 0xb0213fc27f0636)) (q (w 0x30b218dc32f0fb2 0x312a3acc11d0056 0xaf613f87b7057a 0x192418d8b3114a9) (w 0x1e7613f8281057a 0x1ea632586491699 0xaf413f879d0bf2 0xac162427f8df6))))) (q (q (q (q (w 0x71416242bd823a 0x207e3378a308f3b 0x1bec4ccc33306ad 0x26324d2c27f04be) (w 0x26824ddc9a114fe 0x1eea4e2c66f131a 0x27144dd49c7872e 0x97c1ac830b06ae)) (q (w 0xe5c2dc49bb84fe 0x26ee37d89ba938b 0x1bec1ac83d71889 0x1a441678c3d04be) (w 0x9fe13f89a51376 0xb021ebc3410675 0x94416249a584aa 0x16d24ddc281058e))) (q (q (w 0x30ec3fe4a378b12 0x293659e82aa8ffb 0x27023fdc7fb101d 0x145430d480f8a96) (w 0x1b2436585a10462 0x1a6432c82a70ca6 0x2d041e445a18cde 0x2a261768bda94c3)) (q (w 0x5aa54bc61f0ddd 0xcfe19f82bf04a6 0xb1a58ac24b057d 0x16242db4b3d87ae) (w 0x2cf25d4c3971683 0xccc6174b3d8d12 0x2fe657c86e697b7 0xaac2538385033d)))) (q (q (q (w 0x30be3818a309833 0x1f9a61bc0350581 0xac454a47e79022 0x60c0c28c2c9877) (w 0x31163818a7e9887 0xb3c4618c4b8cde 0x9fe13f8c431136 0x2be2621c5110949)) (q (w 0x2f2c3768c4d849e 0x313e0748c290a5e 0xafc143824b0425 0xd5c1138c4f0586) (w 0xb4413f88f90666 0x14bc2c04c4f8df6 0x35c015800e98a3 0x2a6408c811d057e))) (q (q (w 0x313c47688e90666 0x313e34482d104fe 0x315618983030425 0xa24262802d001d) (w 0x28a62dc68f0cca 0x16c4514805d08c6 0x23e410981cb0466 0x3c05b832f0056)) (q (w 0xd1c01583fb171a 0x15342a185490652 0x316c26382c3058a 0x1a3c0838119023a) (w 0x23a40e78c4f11de 0x295413f82d111f2 0x3345d2405d8df6 0x804105831e898f))))))) (q (q (q (q (q (q (w 0x31541278b508417 0x28a632f86e68a9b 0xd5c52ac31b049e 0x24dc54c4c4f8666) (w 0x2ed41ab493780ba 0x2a661998c4f06a6 0x2c561978b1506ad 0x2ed61138287063d)) (q (w 0x2ed25e2c4731789 0xd5c1618bc918aa 0x263458a833306a6 0x1bec49b805d04fe) (w 0x11c5d0405d8d12 0x1ebc38f86c4926f 0x1d1e3c187468e3f 0x1743db825f1331))) (q (q (w 0x266607f81188f5f 0x17602e87030f5d 0x1ebe47d82cf11c9 0xb445d0c2cb1225) (w 0xd623d7c7af176b 0x2682605c7031816 0x123a627c8f90626 0x2c3427e86011502)) (q (w 0xc443358855181e 0x23f433e89a10d32 0x122c2398c0b189e 0xd641ab81d911f2) (w 0x99c41a870304be 0x9fc02e87af0f6e 0x313e3368a7e9503 0x1ebc3818a8111da)))) (q (q (q (w 0x1b92540c27f00ba 0x179c2a584bf0b7a 0x19b413388351816 0x1a04325864f0cd6) (w 0x1a7c54088ef1772 0x73c3db825f0e06 0x2a0613f805d0f5e 0x190c42b83111341)) (q (w 0x1ebc606866b181e 0x190e17682cb1222 0x29fa5dcc4e318a1 0x11cc60589030c86) (w 0x97c1ac83570916 0x1edc13388370e06 0xb2c02e827f0f5e 0x313c48246439502))) (q (q (w 0x9fc3d787030c86 0x190e54082cb00ba 0x2684541831110ad 0x2c3c2cd87dd0ffe) (w 0x303c57889051816 0x28b4606866b0cda 0x99c41b8643120e 0x764381835706b2)) (q (w 0xb2c3db891104be 0x9fc02e87af1502 0xb2c616889a80bb 0x1740c28183112e) (w 0x2b443c3405d84fe 0xdf61be827f87ce 0x27e2321c6010c0e 0x1ba23dbc28101fe))))) (q (q (q (q (w 0x1f7657c8213067a 0xabc32f85f70d91 0xabe18783530552 0x1bae37586530dd9) (w 0x1bb65cf8a570d95 0x2a064a683731301 0x2a0e14082850221 0x1ba2568c22f033d)) (q (w 0x302e3258649066e 0x2e324dac4431369 0xc45ae4b8d8062 0x2aae0c18aaa98a3) (w 0x722568c18115a1 0xd9c1de41c98306 0x18b62fc862c877b 0x163a1dcc3670771))) (q (q (w 0xd9c1db458f86d6 0x12261b48488876f 0xe221c7c365071d 0xd941c5438986ca) (w 0xe361b2838c8717 0x7320e3c183038d 0x60c0e541cd8306 0xeee1b383ba8397)) (q (w 0x187230dc5f70c35 0x17dc30c461d8bee 0x67e0c0819e8c33 0x6820cec1810339) (w 0x19bc58841a18302 0x317e34182c698b7 0x2b525a2c6691689 0x1a0c5804ad58cde)))) (q (q (q (w 0x29760c08a5c9603 0x183a630c0df0da1 0x19644e6460f8bde 0x6be0bd81ae939b) (w 0x6c20d9c17b0365 0xd741bf41b182f6 0xe8e1af83a286ff 0x6421d0c35f0741)) (q (w 0x17c4312419182f2 0x162e2f9858a8c4b 0x29220c9c1790325 0x19dc559410b8216) (w 0x2ace33f8be09493 0x2e7a5f0c67b1891 0x17dc56343198632 0x2e7e1078bd2958f))) (q (q (w 0x2f9a5e9c6fb183d 0x13dc5b94be78cae 0x2d863458b6096e7 0x1fa22a6c34d0a99) (w 0x17bc32147e98d12 0x29460c08a508c87 0x2e6238ac66f0e29 0xac45f24b998ce2)) (q (w 0x1c46388800297cb 0xa384c7090005 0x1c5c00d40038e1e 0x2be39780ae8037) (w 0x7fa387c75d03fd 0x1d9412441ff8ebe 0x1c5e3cc83e68493 0xf9a397c79b07cd)))))) (q (q (q (q (q (w 0x1e841f3475d8f3e 0xf9e3d183e68ebf 0x1342204c7a50811 0x1f4c2c544d18f7a) (w 0x162e3ea858a8ecb 0x191a3ccc8050c8d 0x208400d4647900e 0x1e6641087988037)) (q (w 0x191a204c7ff0811 0x1e0c39f46479022 0x1cae3c1872a8e7f 0x1c3a057c783015d) (w 0x206438b470f9032 0x1c2640d87088e2f 0x1cba0ffc81b03fd 0x2024399472f9036))) (q (q (w 0x1d2e404874a8e67 0x1e1a3a8c8090ea1 0x20243c547839012 0x1d9640487648f0f) (w 0x1d72001c7f30005 0x1f0c388475d8fe6 0x1d7e3e1875e8e23 0x1d32394c7810e51)) (q (w 0x1e043a9474d8f02 0x1cd63c087348ea7 0x1c9a3bec7810ef9 0x1e043a447278f02) (w 0x1de63c087788e93 0x3a3c0c933001d 0xda400743f187e2 0xd961b2800e86d3)))) (q (q (q (w 0x3a3c5c89d001d 0xd6c007479b9262 0xd9e1b3800e86b7 0x3a1b5c36b001d) (w 0xfdc00743eb87d6 0x1e7e467800e87ef 0x3a3d0c929001d 0x247400747a39232)) (q (w 0x1ef649d800e8f4b 0x3a3e1c921001d 0x24b400747d39202 0x1fce492800e8fab) (w 0x3a3ffc8e9001d 0x216c00748059076 0x3600683fa801f 0xfea403c8a107f5))) (q (q (w 0x22fc40340098012 0x1e0645f878087f7 0x1e2a2c7c1870b1d 0x22f43cd478b82ee) (w 0xd6e44f835a8f37 0x162a1b5c18706d5 0x5fc3b2458b82fe 0x1e7e449879e8ecb)) (q (w 0x1e8a3d0c8b50f41 0x22a43d247a3914a 0x1ef646387bc8f4b 0x1f4a3e1c8ad0f85) (w 0x22e43ea47d39136 0x1fce45887f28fab 0x20123ffc8970ffd 0x214400748059062))))) (q (q (q (q (w 0xc6633a8318801f 0x190a2a6c3470a99 0x177438a464386ba 0x201e37a8b988e2b) (w 0x16b2404c68f17c9 0x166a408c6c50bfe 0x29340cf48198316 0x297a410c2ab1037)) (q (w 0x20c64c68009001a 0x20ee08180f906c9 0x216e08180f914bd 0x22760de868d0b91) (w 0x22862a2854f0011 0x22fe30d82350d95 0x129425184150cba 0x12ae28884ab0ce6))) (q (q (w 0xaaa467c2250341 0x2912474c199050a 0x35c3cf490187ae 0x23ac1cb88f49233) (w 0x11ec1cc870c923b 0xda2490c4b50972 0x1b1a492ca7b0376 0x128420a88bf917e)) (q (w 0x57460a815e9253 0x1e7a03cc15f00f2 0x1ffa496c10301f2 0x18e2498c10301f2) (w 0x11543fdc6930ff6 0x24ee1138c4c9267 0x2ef42cb4b998dd6 0x153419b835697cb)))) (q (q (q (w 0x9cc19d454d98aa 0xcee1ac835304da 0x3056136832f06ad 0x84a2a6c54d06a5) (w 0xc641268b9f973e 0x55a60fc35906a6 0x1af2624c2a515a2 0x26a44d885970c76)) (q (w 0x11dc23a8ac0989b 0x318e22883cc9583 0xa94632c1890b31 0x126424780c30c82) (w 0x31a6118861a98cf 0x31ae4fd89a918cd 0x1b2c153841918d1 0x31b632986590d92))) (q (q (w 0x295a637c52f0991 0x295e36686cb0456 0x1ba2638c6811755 0x19d460f4c738d4e) (w 0x8c40cf4c1f861e 0x1b34365865f054e 0x9cc136821298eb 0x112422783e684e7)) (q (w 0x31e632e84c498ef 0x30aa63dc1a9146d 0x14bc3724c7d8506 0x9cc4244c7f8c3e) (w 0x183a640c8c3131a 0x1252307c75f0fde 0x139424747ef8186 0x320e3438c7289cb))))))))) (q (q (q (q (q (q (q (q (w 0x7f619281fd064d 0xc96199833910ed 0x5aa193c5551061 0xce46414c8580fa) (w 0x16da643c6f50aba 0x3942524c898352 0x1b2a645c6750a3e 0xe944d54c8d8832)) (q (w 0x10642848830991f 0x32463538a0b0d96 0x31ca504c51b1411 0x17fc3184c938dea) (w 0x325e2278574992b 0x32662f785f10c61 0x5e40bf85971165 0x327621686309937))) (q (q (w 0x24e464fc6010b29 0x32861ae8363124e 0x17bc2fa86bf131d 0x1c3c3bd82fc9947) (w 0xccc1a742d985b2 0x18042788c4c8e1f 0x329619986ee8ef7 0x1b1435e85f505b1)) (q (w 0x329e2fa86bc85b3 0x32a617986a50d81 0x123a655c6870ddd 0x282a656c36106ba) (w 0xeac25f4caf8dea 0x17bc6534cb18d16 0x32ce10c86c4994f 0x32d630583791561)))) (q (q (q (w 0x16da65bcb2d0d79 0x8ec51b4cb9804a 0x2ef44094cbb847e 0x32fe21685b2997b) (w 0x3306187830d10d9 0x330e33a830f14b1 0x223a65cc0231971 0x16242ca4cc58aba)) (q (w 0x33264f1898e998f 0x223a665c3ab0b85 0x157443b4ccd8686 0x183410c86be999f) (w 0x2cb659686be99a3 0x3342669c4470795 0x1e82306c60d15a6 0x32ca668c00d0012))) (q (q (w 0x1a3c1634cb38436 0x335e3ca881499ab 0x2f1e18788c7178d 0x336623e80e50951) (w 0x14a266dc18106c9 0x204a66ec4a70826 0x341b34cdf9806 0xffc201899e99c3)) (q (w 0x3400487c28807 0x2ae41e64ce392ce 0x293460c4ab98ae6 0x306633d828501ba) (w 0x1a3c1d6810f0989 0x2aee55d857499cb 0x12fa183c307173d 0x10ac2db4b9f936e))))) (q (q (q (q (w 0x339e0d4858918f6 0xe2a658c47d1961 0x33a625284a70826 0x12142644ceb81ba) (w 0x139623a84e499db 0x21e2677c55d10f9 0x180431c4cf18aba 0x33d621d86ee99e7)) (q (w 0x2cc267bc43108cd 0x307460d8b9504b2 0x30762fe86e49837 0x33e60c28181054d) (w 0xaaa60ec5f91839 0x18a43754cfb8cbe 0x33f61858b311342 0x24523c4c7890745))) (q (q (w 0xbb438c4cff89e2 0x18045584d0198d6 0x3940074d0389e2 0x341e18682a49a0b) (w 0x256443f8c1b107d 0x306c4224d099152 0xeb46704d0b92fa 0x3741b34ce1874a)) (q (w 0x18e459a85709a1b 0x296c1c783e09a1f 0x341606e8d049a23 0xd9c0c28ae707f5) (w 0x9540e34ae786d6 0x1262689c5c90b86 0x17ec2c74d1593fa 0x345e1c783da8b1f)))) (q (q (q (w 0x129a68cc6d50ccd 0xbb436240dd81ba 0x15bc4fe84929a37 0x347e12c862c9a3b) (w 0x18ca641cc83157e 0x2ccc2cb8a3703a2 0x3486242836883a3 0x32fa691c4f10e39)) (q (w 0x182c2ca4cbf872a 0x32b448d4d2586e2 0x109c21185b29a4f 0xd741e28916884f) (w 0x6d41604d2986be 0x34b62aa84be9a57 0x1a4a3e7c63d0f9d 0x34c63e48d2f94e6))) (q (q (w 0x1a742e24d338ade 0x34de33e8d358b86 0x34e62de843b0771 0x15aa69dc0b90271) (w 0xfb42934d3d88a2 0x14dc43945278a5a 0x34fe07182a88a5b 0xafa6a0c30f0551)) (q (w 0xaa26a1c1a301d2 0x11642c14d4581be 0x1e7a6a4c5511a8f 0x23a6a5c0f701fa) (w 0x35360b3816504ae 0x117c00685478a8e 0xfcc2a34d4f88b2 0x15fc37e852a8a8f)))))) (q (q (q (q (q (w 0x154600685511a92 0x15441f485531a99 0x2cc0698d4f0a8e 0x14402b879f1232) (w 0x237c6a58119023a 0x19f45ea86988a8f 0xd5c1138277049e 0x1b9a2a8c70306a6)) (q (w 0xb842a7867d0c5a 0x237c2a8826d04e6 0x17541ab83531126 0x39a170c7030d3e) (w 0x534058820b0a22 0xf6413b811f023a 0xb842c1858108ca 0xd4c34f8357044e))) (q (q (w 0x281a0a6c28d0e06 0x19bc53f42e18dfa 0x536381814d1192 0x104c2a8c6f70b09) (w 0x24a2bfc3dd071e 0x281e2208257005e 0x8a420d814b00e5 0x281c0a5c0a1014a)) (q (w 0x160c2c2811f023a 0x1e7a114c46500ae 0x12742bf4a078162 0x474503803707ba) (w 0x19b4253457f823e 0xe740d58a2a940f 0x12ec15a86a30d4a 0x1cf455b87710c8e)))) (q (q (q (w 0xff428b8853019a 0x26842a78215001a 0x19bc47188c904f6 0x233444888df0cd2) (w 0x1624190889311ba 0x11cc26984e30a5e 0x24b41448bea8c8f 0x191a3b8c8930d06)) (q (w 0x2eac46a88d301e2 0x232c33e854b0d32 0x15fc028879f0ee2 0x236c43985830b0a) (w 0x1a7c2ed88d90baa 0x15fe38182291066 0x1b94450854b0221 0x19f419986990c96))) (q (q (w 0x47c08e80b10e06 0x116422f83d90c5a 0x1a7c2ea88df0afe 0x151c0a683370e06) (w 0x272c00680e6829b 0x30c446a81070232 0x141442988d3019a 0x1b3427185190a22)) (q (w 0x315410983590456 0xb34465832f0652 0x224c46f8c1f1192 0xf665fb814d11c2) (w 0x3542a3c0510f3d 0x9da2bfc119023a 0xc3c1ac824d0632 0x17444968bea84ef))))) (q (q (q (q (w 0x194c32d865f0b4e 0xd6430982250d92 0xcbc1948c550426 0x9dc46482cd1196) (w 0x1c041ec82290ce2 0x534470889311be 0x47406985468453 0x232a1ecc92d0232)) (q (w 0x23522a3c2cd0666 0x214c3cf81051866 0x30c50b80df01aa 0x2f02323c8c90afe) (w 0x1dc637d89a10616 0x238c2a388c90c8e 0x238444988df0452 0x19d41574229829a))) (q (q (w 0x30a22a3c701055f 0x2cc412786eb0a5e 0x234c37d835306ae 0xb3446a88c91832) (w 0x1e7c46580bd01f6 0x47c0748051125a 0x238444988df0232 0x2cc205ec229029a)) (q (w 0x1bac1a98357049e 0x23545e2852f0df6 0x214c3cf84fd020a 0x15fc06f80d501d2) (w 0x224c46f88c9142e 0x2f605e80c30452 0x224c46f892d1201 0x82c113821305ba)))) (q (q (q (w 0x224c46f835306ae 0x232c37d83d90d66 0x238405e828d059a 0x2d4205ec229029a) (w 0x232416688cb0d12 0xd5c62a830f049e 0x2f4471870106a6 0x238444988df0452)) (q (w 0x11045ae40bd829a 0xcc40b182bf02ce 0x14402b879f0166 0x8a607f8119023a) (w 0xb344648d4b0afd 0x238405e82291196 0xac3cf40bd829a 0x8a634182e0829b))) (q (q (w 0xf6619986890a99 0x474262802d1231 0x1a3c083847d0232 0x237c38083d88883) (w 0x11740a5454d9126 0x9dc004804b0102 0xc3c06a83530f3e 0x1c0444988df0a8e)) (q (w 0x31120a5c5150a0a 0xb3447082778cd2 0x1534465814b1192 0xd6412686ec8297) (w 0x232433a830f06a6 0x52c13b88e1059a 0x1534465889311be 0x167c45f414b8e02))))))) (q (q (q (q (q (q (w 0x15fe346879c8a9b 0x17fc30085ad11b1 0x266c5dc86c28b3f 0x16542cd863b0522) (w 0x29b44d68bbd104e 0x11cc24a87a70f5a 0x19045fe464786e6 0x18f4361479d8c76)) (q (w 0x2ef45368825092e 0x1e744e5c5950fbe 0x1e7a5aec2f909fa 0x232432388d5020a) (w 0x30c05880e90cde 0x19fc08f811d0d32 0x18042f585e70e06 0x234446c814b11c6))) (q (q (w 0x29b424b4bb9817a 0x1b0c2ca863d0fbe 0x1a4c4704bc18f3a 0x26a440686fb0d3e) (w 0x2f561b98601165a 0x13f415280df10a5 0x62414886bd1192 0xbb42ca859b0c76)) (q (w 0x2ff6083811897d7 0x2fac60cc9a91871 0x2384697882317aa 0x23441b98bb917e6) (w 0x238c46c8601017a 0x19fc2f34bb98296 0x23843818bf31756 0x285c49688cb059a)))) (q (q (q (w 0x2ee4469811f023a 0x31144704bb9817a 0x285c49688cb059a 0x234c33b811f023a) (w 0x2f563358c44942f 0x27ec5cb810511a9 0x2a2c40688530f3e 0x238c16688c90d26)) (q (w 0x47405880c30296 0x34be49688ca97d7 0xd4a5f5c11d17d6 0x33f637d877119fa) (w 0x2f544708beb023d 0x232a50bcbb9142e 0x23225dcc8e1059a 0xb41dc4beb859a))) (q (q (w 0xdc07d879e9a93 0x193c34084bf0986 0xa240a64d4d945a 0x41c16182bf029b) (w 0x2fae5f588ca9a9f 0x31026a8c5ff0b51 0x2cc45f54c418056 0xd5c1ac8333066e)) (q (w 0x2b0a5f5c89311be 0x182406280cb0732 0x30cc27e8ca90796 0x8e442984551266) (w 0x2f4c598830d1066 0x2374466889111be 0x1e5440689b11126 0x2f22561c693102a))))) (q (q (q (q (w 0x232c429868914aa 0x2b0c46482cd098e 0x11cc44988df068e 0x27ec37d8beb04be) (w 0x16a252ac693101a 0x8941158455150a 0xd4c5cd89a11066 0x1a4c40a879514aa)) (q (w 0x237c5f988e117d6 0x238c50b803d1126 0x2f446886fb0296 0xdb433c859e950b) (w 0x24cc16683cd1192 0x1e54465822508aa 0x205419989a11066 0x1a4c1a98b9b0b1a))) (q (q (w 0x2fac52a85e904be 0x1bec44988df0d22 0x2a145ea88e111a2 0xf40a588e3017a) (w 0x24cc419459f942e 0x97c52a86011736 0xf444988df17d6 0x1bec0a588e3142e)) (q (w 0x167c46c80bd11a2 0xa544d4859a94ab 0x3c41e686470f1e 0xce4419887308aa) (w 0x224c46f83531736 0x2a1630083730df6 0x2f2432380cd10a5 0x1b9c439862901e2)))) (q (q (q (w 0x1bec44988df179a 0x3c406686469587 0xce45e4887310a6 0x232c5428ac3066e) (w 0x237c2f386010fd2 0x236437d88d11126 0x192c328866f1192 0x23845f98c450cfa)) (q (w 0x238c05e859f14aa 0x167e50b803d0296 0x11a42188435173d 0x23842068beb013a) (w 0x152c6a685830b02 0x1bec2cf88d50d0e 0xee204eca17017a 0x44c21888c919fa))) (q (q (w 0x12fc2c182cd0052 0x1a1c2a588cb101e 0x224c46f844108fa 0x2744698a17017a) (w 0x8942d641138df6 0x23642c689a10c96 0x180446d86eb0dca 0xdb41cb861f0bfe)) (q (w 0xf341e586370c72 0x224c46f8583088a 0x1732220c25f0df6 0x236448c858d0056) (w 0x187c30084a311b6 0x18e41b68391072e 0x15dc1e683cb0c6e 0x1e7a2cfc03d088a)))))) (q (q (q (q (q (w 0x269c28788a1001a 0x11042a2854f0b3e 0x110612f803d11be 0x23241e4836d17c1) (w 0x232c46d82cd072e 0x110432b86890d0a 0x205440987951666 0x2fac08988d50d26)) (q (w 0xf405e88d10df6 0x238c04e88d3142e 0xa6205ec8e10296 0x313a089c1890e42) (w 0x234c05e814b8e06 0x1be453f409d813a 0x110616688e1017b 0x167e48c892d0eb1))) (q (q (w 0xac323c333057d 0x1104465892d023a 0x167c5dc44419232 0x110622086510cda) (w 0x23842cfc66d0179 0x4641668d2e8eb3 0x46a220c7590882 0x12d23acc2c50056)) (q (w 0x279425a480f8c7a 0x1bfc34c48db8ade 0x285e69885729233 0x34ca52ac1070985) (w 0x14dc6134a8589ee 0x2e7e22988d09587 0x4725dcc63d15ed 0x2f4e34781071a9e)))) (q (q (q (w 0x23525f5c4f11a65 0x1bd41ec452d8a5a 0x33f644988df07b3 0x285a697c6f516a1) (w 0x53408e4d4d88a2 0x21cc07f89f913e2 0x33f44718beb0a6e 0x27446b8bd311aa)) (q (w 0x58a0a6c44111a6 0x21cc41981cb0106 0xb0c0b781730d1a 0x34c05980b510a6) (w 0x46415f802b0f3e 0x235c0a6892d023a 0x9540e540b5813a 0xb0c16087e90206))) (q (q (w 0x1ea432586510d3e 0x53634180bd0df2 0x238248cc6691231 0x2d619980b5029a) (w 0x24b60838a7b0989 0x214c300871f15d1 0x93c1768bc909e2 0x1b9c1a988e311b2)) (q (w 0x2464325866b06ae 0x19f405e86f90672 0x2f4e239889311be 0x2fae36082930925) (w 0x235c1668bd311c1 0x235422088d3013a 0x2f25e9c0b51196 0x1dec46c4cfd8cd2))))) (q (q (q (q (w 0x124c14a80bd0cd6 0x27ec67e88e309e2 0x3c429b84b50f6a 0x23542398bd310e6) (w 0x1104469809d11ae 0x2d446582cd11c2 0x10ec2de862c97a7 0x192c25f8c0b0dca)) (q (w 0x115c31c4c0b8c9e 0xd64419825f1a9f 0x354e44988df1736 0x31661888c591791) (w 0x354c40084571405 0x20cc3008c0b0a5e 0x5c446f88931736 0x21cc62c8b9b1066))) (q (q (w 0x192c44988df1386 0x246447184f10c9e 0x19ac46c869f11a6 0x19a400c6810d32) (w 0x115c2278c770e4e 0x49c605852f0ae2 0x2a3c0a1818f031a 0x1c8439f87cd0532)) (q (w 0x18043628829104e 0x9ec46e88cd02de 0x19ac46c84f10d02 0x19e17c88d3019a) (w 0x214c03389c310e5 0x1a7c34c864f1002 0x19e340891911c6 0x304a093c05106d1)))) (q (q (q (w 0x1be403347278bb6 0x232c16688e117a6 0x27446b8441016a 0x267433c819e80cf) (w 0x1e7c14280b918c2 0xc3408c8029054a 0x232405ac0df1516 0x10e41dc444180ce)) (q (w 0x121426288018986 0x352c08c48d98d02 0x280e07e811c933b 0xe542d94bd38096) (w 0x3543cf4c0b8c42 0x15d24cecbd3133a 0x2d2a59ac637166a 0x26744194d4b9a62))) (q (q (w 0x26760b7817310e6 0x266a6a9c1050239 0x21cc46a8d558a6e 0x3a407b80fb1aaf) (w 0x3f40828d569ab3 0x2e7c4194d5781d2 0x355c08e804b00a2 0x2e7e06a81189067)) (q (w 0x35643cf4d578f3e 0x34c42ba88331aae 0x1104429899d09e6 0x235c03388c911a6) (w 0x3ec2964441813a 0x202c349452d81ee 0x110661184409067 0x13046abc02d0239)))))))) (q (q (q (q (q (q (q (w 0x356e33780bc9ab3 0x19c464844111c2 0x38c32c8d408883 0x19c46484410cf6) (w 0xe2c028811e9a83 0x357e69885749abb 0x2aa44708d6188a2 0x35741c285a311a2)) (q (w 0x138c28d8853133a 0x2f844ed8c8b19b6 0xaa41528665050a 0x19ec071809d11ae) (w 0x350403388c90882 0x234603388c9061e 0x1e7a2d1c5a3033d 0x322e08c811f0052))) (q (q (w 0x67a6a0c0e30902 0xaac52686670b3a 0x464014811e9abb 0x35741428c8a9ac7) (w 0x14a426b867b01c6 0x234405a8be10826 0x11046a089db013a 0x236a645c0671192)) (q (w 0x235457bcaf70c7a 0xa43cf80fb0a5a 0x46408f899d01d2 0x138c17680b510a6) (w 0x195c32c89db0552 0x38c04e88d71916 0x19c46484410cf6 0x16ca033c8d111c6)))) (q (q (q (w 0x2d61cb899518fe 0xf7a296c1010231 0x2bac36248d1888a 0x276e4da86ee933b) (w 0x2bae0b984570ae9 0x15aa50dca1b0b71 0x197c4ed4c7f9a62 0x322e29b8c7e93b7)) (q (w 0xd3a6a0c67b0551 0x2f0c4ca4d5d8622 0x359633f86969787 0x2dea6b3c33906a5) (w 0xa542cc4b7b8186 0x35a64fd89a9092a 0x1d9e2e7858d0ecd 0x131212cc2591349))) (q (q (w 0x30dc62f49a588fa 0x18b261bc2810d06 0xe5c25c4d6b887e 0x18a45148c2c9adb) (w 0xd40e54a298382 0xc5428f89d89adf 0x35ce12f86329ae3 0x19fc2e7858d1a69)) (q (w 0x19fc2e786969a6b 0x35de11583509aeb 0x2f226bcc589193d 0xce41a986eb049e) (w 0x19f46394d7b95f6 0x168e52685a29afb 0x238a6bfc273069d 0x1be43744d8193c6))))) (q (q (q (q (w 0x36160c48c4c9b07 0x2e4a6c3c3850941 0x12525c9c9ad14ee 0xdcc24c4d899802) (w 0x36362c485969b17 0x29726c7cc191941 0x36461ac835305c6 0x32b26c9c7030b01)) (q (w 0xa1466d4d9589e2 0x2c8a66dc2a50552 0x36526cbc35d06be 0x13f46564d998f5a) (w 0x366e0b88afc995b 0x367629b816f11b5 0xe9c2e14d9f81e2 0xa921d3c6850c4e))) (q (q (w 0x11f44e14da18332 0x332e3458cca9b47 0x160a66bccd70791 0x341ad4da58a96) (w 0x36a633c88e89b4f 0xc726d5c68b0989 0x6726d6c36306ba 0x3a408c42318462)) (q (w 0xf226d8c4b71b5f 0x16c08d4db39546 0x36de2798d269b6b 0x3222502c68b1409) (w 0x1b2a644c36306be 0x36e637a8671062a 0x129a6c8cd910549 0x2d044954dbb870a)))) (q (q (q (w 0x19cc28f86ce9683 0x1a9c18986c89b7b 0x310a309c6130ce2 0x17544954c438ce6) (w 0x130c21c84c49b7f 0xd841af84b69b83 0x371634084c29b87 0x1bfc6e3c6691459)) (q (w 0x372e02a81149b93 0x129a6bec6f11af9 0x12926e6c4a50826 0x1be434a4cdd99ba) (w 0x373e3358ca08d2b 0x16ca6e8c66f0551 0x143c2514dd38c3e 0x328453c8c889bab))) (q (q (w 0x1a845f74dd7919a 0xd7c53b87230b66 0x130a2d9c36306c2 0x375a5f7c4bf006e) (w 0x8140cf4dd78bc2 0xece1d984c09bb3 0x130421984830011 0x1a041f18a5b098a)) (q (w 0x13121f1c02b006a 0x2cec6504ddb806a 0x37761ae835f078a 0x4722d0c30f0b41) (w 0x347c3744ddf809e 0x378e33e8de18dca 0x280a6ebc5db1bad 0x13c0fb4a0380a2)))))) (q (q (q (q (q (w 0x36ee33b8dba9bcb 0x11f46f3c6731411 0x19cc0708b669bd3 0x37ae028811c96cf) (w 0x19a6f6c0e10235 0x13c08a4def9bbe 0x37ce07182ae9be3 0xf826fac4450ad5)) (q (w 0x1c042c04df7875e 0x37ee62e86cc9bf3 0x3a40828dc3123d 0x37f61868da09b87) (w 0x38c6ffc3850945 0xa1424280c09c03 0x369a701c0fb01aa 0xeca6d3c92f0012))) (q (q (w 0x370c55643b3820a 0x202c4fd89ad092a 0x2ab61ae8361101a 0x36ea702c2370c39) (w 0x16c4664e078902 0x23fc07182cf023e 0x14455686929c13 0x382448d80d506b6)) (q (w 0xb3c5be8440955b 0x11065568e0911fe 0xd741af8cd70d25 0x47c66bc03d155b) (w 0x472704c441122e 0x370c1e48e0b807a 0x3544d68b3f06b6 0x246c24a87a70f5a)))) (q (q (q (w 0x245c70480c301c6 0xd741b0835f0882 0x150c2a48da68883 0x35c63398d709b87) (w 0x382621984350dd5 0x23fa706c6fb0b05 0x110622088e7059a 0x103c250865d0d8d)) (q (w 0x2fca707c6730816 0x17404e8e118bc2 0x385638185829c27 0x1a7c5de85dd1941) (w 0x125c02e809d0f5a 0x2761ae8361019a 0x247c25989dd1959 0x274473866f145a))) (q (q (w 0x15e448d893910b2 0x138c28785150a2e 0x3854297836106be 0x3224495409d8aa2) (w 0x110404e8934892f 0x110434c8934813b 0x370c579891e8aa3 0x26b41af85b30a5e)) (q (w 0x16ce02e88cc8af3 0x9ec2bc892b0bae 0x19bc33688e71236 0x110449a88ff0aa2) (w 0x110449a867d013a 0x27622089350d3e 0x1f5c62286691b9d 0x2762208935013a))))) (q (q (q (q (w 0x18722a8c66f0d31 0x1c0c04e4579846a 0x2fba04ec441126a 0x35c1ad4cad8906) (w 0x36fe6eb8dbe9b87 0x1a642eb864b1bc5 0x24d42a283f30d3e 0x1c0c02e88cd0882)) (q (w 0x1b926e7c441126a 0x1c0c34c8dd78c96 0x373c6d38433086a 0x373e04e8441126a) (w 0x385e3f587951a51 0x110449a867d1b9d 0xb842ee8ddc9b9f 0x110449a867d0d3e))) (q (q (w 0x373c22f8917088a 0xb846504ddd813a 0x3224495867f0ece 0x1e3c3c689a914ee) (w 0x37744668047078e 0x24d447f835d06be 0x103c20584450882 0x118c41c845f122e)) (q (w 0x24d4381809d1b9e 0x365c491409d8882 0x23326e7cb3f013a 0x245c2f085d5092e) (w 0x125e47f8c031b9e 0x239c34c830f18d9 0x36fc3f289a91b5a 0x233449589271912)))) (q (q (q (w 0x23fc2f085d50bb6 0x179c33f86989b7f 0x32226e7c1cf1b7e 0x373c2e7892b1c2e) (w 0x36fc48b845111fe 0x2d247fc09d1246 0x26a453b8ca10d4e 0x34a43c7878d0cfa)) (q (w 0x17744958a2d123e 0x114447f88cd0bae 0x125c3dc8dbf122e 0x274491836306c2) (w 0x125c34f48ff8d3e 0x248c33489391b32 0x23fc336891b013a 0x26bc694409d8df2))) (q (q (w 0xd8448b8451132a 0x23fe2428a04892f 0x1a0468983e30b91 0x4621f1c5d50756) (w 0x10cc1ee49af81be 0x322608284c100a2 0x15ba694c04f06b5 0x38c08f4d998a6e)) (q (w 0x373e543848e9b7f 0x373a6eec0df02a5 0x36dc48d4e1789e2 0x27422089349b6f) (w 0x11060718a42813b 0x386604e81070239 0xa242428a051011 0x386402d805106b6))))))) (q (q (q (q (q (q (w 0x130a70dc09d020e 0x5bc6784e1d8906 0x146c4918939150a 0x128442c852f0a1e) (w 0x19dc25380e10986 0x274083868f08fa 0x387e33085a499e3 0xafc144802b06b5)) (q (w 0x3862710c09d0586 0x24d470d891719ae 0x335e04e868f1826 0x19842d582310b49) (w 0x1edc43c42318c9e 0x14a270cc09d0a6e 0x330c25185a50832 0x2f84071866108fe))) (q (q (w 0x36dc33c828118c2 0x216425987b513f6 0xa0433c8c611c32 0x247c04e836106be) (w 0x4726dbc92319ae 0xc9434480ff1c42 0x274158853710f2 0xd6a710ccd7123e)) (q (w 0x38960148e2381f2 0x27a40618119023e 0xd7c710809d06ba 0x27a666b891f1246) (w 0x2332710ce250139 0x35c6948e2585a2 0x36dc4738e210232 0xd6a6dbc9e91236)))) (q (q (q (w 0x47406b8e218206 0x27a448d8db7023e 0x308c25b49e9813a 0xd7c713c0e91b6f) (w 0x335c48f811d06c2 0x34a669485b299af 0x30c24a891b01ae 0xd8440689fb0232)) (q (w 0x1a4c66b89e906ba 0x38a407c8d289c53 0x27a64f4809d19ae 0x37aa66bc0d71c0d) (w 0x1a0c6094d298206 0x27a604e89e9126a 0x125a3acc1030eb1 0x21e462289230a6e))) (q (q (w 0x247c3ac8be701fe 0x227c503866508fa 0x125e495809d0d06 0x27408186830579) (w 0x29dc0e98298857b 0xf1c3cb878d0e42 0xf4025883908aa 0xd8c1ae835f023a)) (q (w 0xbe404e8103122e 0xaf413c86f11272 0x3841ad88e710b2 0x125c06180d701c6) (w 0x233404e86830d32 0x311449141d39256 0x1eb459f8d97057b 0x125e5b58494878f))))) (q (q (q (q (w 0xf1e1ae8361078e 0x1ed44fd8d950579 0x24e41e380e9096e 0x1a641b0835f0de2) (w 0xaf648b809d0d06 0x130c21c8d570771 0xf1e04e8107098a 0x2f6416186df0981)) (q (w 0x41c1e38be70cca 0x74c48d82bd123e 0x177460b86990bb6 0x27444f86830cd6) (w 0x1fbc08d41d393d2 0x2ab4406803d13f6 0x1d661ae83610d26 0x130c26984391b4d))) (q (q (w 0x11f467884a1098a 0x1e5e04e81070d1e 0x24d43cb87591235 0x1d6604e810703a6) (w 0x68c08d83d51259 0x29dc24a85b70186 0x1a4c406880b13f6 0xd8c1ae836106be)) (q (w 0x24ac04e81070d1e 0x33941ad47978ba2 0x1e5c48d847d19ae 0x27a404e8759122e) (w 0x2f9a3acc1d3126a 0x38c5f0811b00a2 0x27444f82d111ce 0x27466b8e21119a)))) (q (q (q (w 0x24d44f485d10bbe 0x30c6d7479783a6 0x26b424a84b70fdf 0x1a4c406880b13f6) (w 0xd841af87971236 0x24d43ac891f06ba 0x382c556479783a6 0x24d43cb8839922e)) (q (w 0x1d6448f8e2703a6 0x74c49a836106be 0x41c6db891e8eb3 0x2741b0835f01d2) (w 0x4740f48e248f2f 0x19e44738797058a 0x24d43ac86490ca2 0x74e4f4809d03a6))) (q (q (w 0x36523acc1a30b6d 0x246449c8ca114c6 0x246a4f4c09d0d06 0x74c4f4c9e90b3e) (w 0x68c0de8b4094c7 0x21e46d689f1119a 0x386429b80e911ce 0x26b453b84b3096e)) (q (w 0x1a4c406880b1352 0xd841af8a63126a 0x23360e98927013a 0x272147c28f0f31) (w 0x298e466891f17fa 0x13145318d571b85 0x274083868f08fa 0x191a531c8cd123e)))))) (q (q (q (q (q (w 0x2a1c24b4b41837a 0x41c1ae8361092f 0x2162672c91b013a 0x24e42ff86cf0612) (w 0x36542ca84e309e6 0x227c4fd89a91a4e 0x246c1b1835d125e 0x216666f86928613)) (q (w 0x233448f8a6319c9 0x131401c835a99bf 0xafc16186650512 0x339604e81070d1e) (w 0x175451c8d290395 0x33c6347869b04a2 0x16c3e38df507c9 0xee40e589fb0bc2))) (q (q (w 0x2f6434e8d9509e2 0x131449c852f0872 0x1a3c32786690986 0x94404e82b7020e) (w 0x247c66f893519ca 0x23641ad4d27919a 0x27408381bd0376 0x365c184878e9b2b)) (q (w 0x36542f38b610cba 0x349c34d8cf1122e 0x27434782b704a2 0x337c49a891b19ca) (w 0x233448f81d3124e 0x130c36f8698856f 0xadc1628a7b0ca2 0x274083868f19ca)))) (q (q (q (w 0x233448f8cdf126a 0xc2602d811c856f 0x1a6215bca63056d 0x30bc49148cd8e06) (w 0x1252493c09d056e 0x298e5b5835d06c2 0x29b453181031c45 0x248c1148ca10fbe)) (q (w 0x246c0e9809d056e 0x16ca0e9c9270cda 0xade15b892300b6 0x74c49a87970239) (w 0xadc55689168b67 0x74c49a85b3007a 0x144433984a083a7 0x144437989bc856f))) (q (q (w 0x38c33d82aa8b67 0xac016892c8f2f 0x24b608e89278d1e 0x20e60e983851071) (w 0x24d2531c6770179 0x373241cca631072 0xe2c1ad8dc30902 0x16dc49585d5038a)) (q (w 0x2741b1835f0346 0x12ca495c66d03a6 0x298e1b0835f0a6e 0x298c36f84c3123d) (w 0x31141a1892310f2 0x29dc4958a7b057e 0x2eac65087d7135a 0x24d4341866d1552))))) (q (q (w 0x20e4359809d1b1e 0x21e60b78a849073 0x282a495c68f16ed 0x31541098a639aee) (w 0xb0c15f828704aa 0x1a241998d2f0dea 0x19cc04e892f113e 0x246241cc8391272)) (w 0x9398d06 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372529668),(4,1053962173398220935),(6,1053962173398220947),(7,85771705958428),(13,126033025614159698469126149),(46,1843241),(49,25942836127355921462632720756362311845709443399697),(51,1376296),(58,3189150858733221330172583010611119795462086660),(60,26125523834744210752942738446213621525698821931025),(78,1491011),(87,130869245464505973024653331),(90,59489890029360301237832979887883436105),(94,2040052),(110,9002970490152766840979),(133,100616656642183),(137,15975623494759893843988),(147,950370033166598281),(165,16711950549),(166,136901949841576),(200,10773132750418941878276),(201,10773348927599370608644),(206,98967590600869),(207,125355869667493),(208,125356406571173),(215,10846928735012546469894),(216,10847144907794660253702),(217,10847144912193109417990),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981531652230),(232,8620910554218544978298013603348521),(233,1605699),(254,174826577117214),(255,14499618255385133416482),(261,1135011022027219100),(276,139104932864183),(280,8560320690527531335848),(292,126941269622481847775969294),(300,1108016912255041711),(313,1053944579265675409),(315,16980582625),(319,11990861078954968186946),(327,126035018141776923609833493),(338,103366241058964),(343,1153060604975792276),(347,1139534415078768836),(350,9187577536973437050947),(351,104465886920854),(355,1107989974220185750),(364,7707625167041847670885702888079388),(368,139104933036257),(371,9076897086833086128283),(372,1711436586065240109),(386,8633927506343123763357),(387,5132053815193616860833425233608866),(388,13490266262),(395,1711436584052219964),(396,1153060604975915181),(397,1153056756819443887),(398,13134536697924198768681),(402,12818235422),(403,9150589481488167305336),(405,1053947327709200543),(410,1612349146651205702),(413,9445786911418470383761),(415,999899734335545494),(429,9798991939),(434,108312768168070),(435,109412279795846),(436,116009349562502),(437,15234908294),(446,2150183033198643116711202311913476),(447,11953940565911115702276),(452,116561924391109),(453,125358017413317),(454,125358554284229),(455,125358554316997),(464,12027736546106405347334),(465,12027736550504854511622),(467,1044962122311262409),(473,122060220784775),(475,963883583378350214),(476,1035941177416278150),(477,1035945575462789254),(478,1035945575865442438),(483,9076834030390989094979),(491,1053947328447479970),(492,139103925887138),(497,616564870247980526487073112232),(499,15053020595190753755202),(501,112710814679174),(504,113810326306950),(507,120407396073606),(509,119860593524899),(513,114860497212360430753292365),(516,128452353245149422426816524),(523,108313439240333),(531,1612345298024800335),(544,1098999269787607221),(580,981902380739747986),(584,1967626492090101650069814245589012),(587,675606470263980100),(593,120960574849172),(597,9445872501804441968788),(608,122060220711062),(611,12544348966810663952413),(616,126941712488478997090025498),(626,1531277205727518788),(659,1135030266232471708),(662,14429708436),(672,262472003637517751443241058334),(675,1139534412930891924),(678,5192923331761572835453108523466949),(680,140754200477877),(700,138554371571901),(703,1040432131183132807),(709,1819510331262394434),(711,15436906723),(719,2040021),(720,9445872513349918138549),(721,604185166369090540742127165588),(724,1062977070777794724),(727,855787294636171401),(729,139104060448981),(774,114861087508175734845055012),(775,2515288693821595319438654726225964),(777,140754468774061),(780,138554371768492),(781,130307430383788),(782,138554371571884),(786,1648378493358686254),(790,131407076245678),(794,1477220814515478536),(801,37782953658532082641051652),(803,12282282134),(842,136905708437736),(846,136904701436071),(847,17181909224),(870,1153060608667254972),(872,1098977826827378836),(881,1477220814515675153),(885,140753462083774),(886,42540427918932501254666283220869693602),(898,14351864145614343290884),(899,8191210140077953040531),(900,14499438098204019703812),(901,1481734860644696132),(902,14647012050793696116740),(903,12617965744),(904,14942159955973048942596),(905,15089733908562725355524),(906,623997044066210344282984095880),(907,14352044320389790793794),(908,15385147558010427047996),(909,11400650838089163833364),(910,4612140932572992053284),(911,1535796199658586172),(912,3547445),(913,1860053722890649650),(915,136905708314825),(916,3350799),(917,3547409),(918,124807187701924),(919,14499618272979467206722),(921,3252501),(922,3350805),(923,14462490564662384541702),(924,3350807),(925,3416349),(926,314292731255246468189317730161955249549109068986220561),(927,3547421),(930,1135007169977983017),(931,3547423),(932,3350817),(933,3252517),(934,3350821),(936,3252519),(937,3350823),(938,255043456596755788029891960852),(939,73752924623199418436657316),(940,1612380482732572742),(941,3547433),(942,14794766178158820032578),(943,14942340130748496445506),(944,14610298719827390726178),(945,14905446625006743552034),(946,1787985133870800962),(947,1121526065091354820),(949,3121529),(950,936841640957542536),(952,8634089641427737002132),(955,3547447),(956,3350841),(957,15385147562959034818596),(958,3350845),(960,15771779206),(961,3252549),(963,3252551),(964,14462706768234515324934),(965,9798991907),(968,3449161),(969,3121273),(970,3514697),(971,117110136520868),(972,1878068121400131634),(973,9798991979),(974,309517654471344368206515503124),(975,92368775725096),(976,125354124558436),(977,109960961769544),(978,116558031536212),(980,140753931976887),(981,3449173),(983,136351657132073),(985,2924887),(987,12282405023),(989,255041945254946268964603609110),(990,138548264091772),(993,117657543163990),(998,3514721),(999,563016480049487932),(1001,100065357119542),(1002,126453636186214),(1004,140750240473255),(1005,1711436586065633340),(1006,633899657686097121724998107295),(1009,1906761930002718150681697443897352),(1011,3449191),(1012,9445858993754741334194),(1015,188437),(1017,123155101302880),(1021,66527701893168),(1022,3022969),(1023,98965845491764),(1024,609136020496080754009288392838),(1025,15101313244),(1026,80274013601808),(1027,1139539363954598050),(1028,8486470663287281696936),(1031,1540298698834763798),(1032,7707919833346148010728638538022972),(1036,13134568224770857803817),(1037,73752887527039391577186452),(1039,140754199961781),(1040,9003038028203050729620),(1045,37783433323421443348201508),(1048,1117012568181407864),(1049,3375225),(1052,14295416899),(1053,108314177585303),(1068,2941049),(1069,136351724003448),(1084,4612231007314922168349),(1085,86871217586206),(1102,8560329705973257527465),(1104,1053966022829768839),(1119,77380587633871626778149068),(1126,136905708437729),(1127,125356406612133),(1128,8560194582591139020881),(1132,75264118741668453634171014),(1133,29319919527919614859411478),(1140,9003042531802073956499),(1151,1040449724912681107),(1152,8633900483095957880982),(1164,16980582646),(1166,8486403092793753395252),(1168,8052963392049551181626759792738308),(1170,7785350250756844994706),(1171,118209782030471),(1172,5192923331761572835450359744471250),(1173,999917329071923350),(1174,118209782136967),(1176,100617394774068),(1177,544994933439070225),(1179,1477220814649892881),(1180,16980582583),(1181,1130534910794539170),(1226,12618036868861838114889),(1227,12618036870511105556559),(1228,12282224788),(1229,1540282755446382614),(1230,37782916796576829731733536),(1231,114860497212369227316109380),(1232,128655679652002),(1233,69823140833611887920095368),(1234,1108003720128938134),(1235,15101296848),(1236,3416421),(1237,118211594543302),(1238,3383639),(1239,12147990678),(1240,3416445),(1241,3121505),(1242,131401304367238),(1243,140753462083795),(1244,1540282755446104086),(1245,1107986125795221654),(1246,1153060608667254997),(1247,1531274456680013844),(1248,122060220809366),(1249,14430126239),(1250,13208364209365737611302),(1251,255041945254959779763485720598),(1252,12617964806318856790047),(1253,2535568626033937366618517881192468),(1254,135802303979668),(1255,4612235516961729675312),(1256,4612235518062315143248),(1257,981885336094474395),(1258,134702322122872),(1259,2892061),(1260,139104597278908),(1261,74357129116450766441275526),(1262,2810197),(1263,1108016365116547231),(1264,87421510402190),(1265,16980345013),(1266,2892119),(1267,1544781406935744532),(1268,136904499273795),(1269,6641503453764181721118),(1270,17247993976),(1271,2941271),(1272,100616455315606),(1273,140754200109225),(1274,9445552713788258058294),(1275,107606942186582415551791124),(1276,100617260621974),(1277,3416405),(1278,2892117),(1279,73753182891143743537709225),(1280,29319919527919614859722784),(1281,13490184327),(1282,1040449725517078678),(1283,1121513419298078868),(1284,9335151496718194417865),(1285,1153060609204256956),(1286,999917328266346631),(1287,81919253839900),(1288,8633913993345218453666),(1289,116561051746388),(1290,959379434061930644),(1291,544988887534665760),(1292,900801844728102964),(1293,1661888742552027174),(1294,136905640345652),(1295,12987512183940916576288),(1296,819737051435286580),(1297,1116974629257904180),(1298,117110136291464),(1299,139104663568468),(1300,9445840978253968761007),(1301,2150158270771006118241827568320546),(1302,140754200461527),(1303,139104663568436),(1304,140754200461495),(1305,1103491867922202676),(1306,1098981675319402643),(1307,1612349146651205670),(1308,1121531563521679529),(1309,968384434159239314),(1310,846776247359185044),(1311,140752589652049),(1312,17181311135),(1313,1098999269787607188),(1314,104465887019158),(1315,855784545856962695),(1316,8560320698775009566884),(1317,86321730314376),(1318,1098977826827509908),(1319,9445786911418000703650),(1320,77380587561779394633867429),(1321,1107989974219931795),(1322,1108007568553951415),(1323,5192923329947815094563755007525026),(1324,1098981675453816980),(1325,1044947826982305928),(1326,1053947328648847525),(1327,136349240836216),(1328,25692699261640218597556232),(1329,9445872510598185975981),(1330,1535780805421957152),(1331,855784546259771542),(1332,841892318614237775160523653149),(1333,29319845709414273399390228),(1334,3514709),(1335,127554691555464),(1336,1153060607593250925),(1337,3449209),(1338,544986138151632916),(1339,3383655),(1340,2941285),(1341,116010759012502),(1342,100617260679318),(1343,17181909236),(1344,9298185943824139460677),(1345,7896021713497137275014),(1346,4612231007314922176541),(1347,2793593),(1348,99515734925349),(1349,12147990664),(1350,10134143006),(1351,703187724824897537175839735820),(1352,116558366670878),(1353,968374537145335958),(1354,118209782243382),(1355,1126035161672564847),(1356,1153056756819361936),(1357,140754468339869),(1358,108211478892374323542409238),(1359,74357940935342691024781490),(1360,64685205987628932890542096),(1361,1212425),(1362,106389051217826614903808017),(1363,13490110609),(1365,105014636109975),(1367,9126993941),(1368,15385071001765033975876),(1369,136905574113481),(1370,1477288985042165830),(1371,3449175),(1372,29319919473868721810046984),(1373,29319845686892427106058248),(1374,29319919473868721944264712),(1375,1153060609338491102),(1376,2150145892881844370974053398265860),(1377,4464548962835825418262),(1378,623995532908949338447685451972),(1379,9298226493818341236872),(1380,1108016365116571827),(1381,1878069772278267964),(1382,1589839396126556220),(1383,37783433305410893599178784),(1384,125355601207437),(1385,1603349094557589540),(1386,1121496924677243028),(1387,2793801),(1388,1535771458297970756),(1389,76473561146694288360972484),(1390,1098977826827305021),(1391,75566940623001156505264311),(1392,3514711),(1393,1153045214430601417),(1394,8633900483645847994530),(1395,5132058769975424581210929393451142),(1396,12544222866021097578525),(1397,1585320401322614801),(1398,140750106353847),(1399,1535780805556273184),(1400,1026920778988101686),(1401,1540282755446382662),(1402,1585320401322975264),(1403,309514329740872988338164072470),(1404,138000387637410),(1405,9445786904819991306397),(1406,1585320401456857105),(1407,12544240884268099321929),(1408,1153058409375260853),(1409,3121493),(1410,40546159957512829663711936759556907028),(1411,114860497212360430753120276),(1412,8191210155471250104470),(1413,1026930674592751688),(1414,8412616116498780954676),(1415,8412616117598292582454),(1416,1098981675453816996),(1417,6641476438213530296372),(1418,140749770711190),(1419,70730683680981960566825122),(1420,1026919679476473908),(1421,1477234008990990344),(1422,1026930671908069381),(1423,104466222489745),(1424,9003042535651304448173),(1425,1477234008990990404),(1426,37783433282889047305846804),(1427,37783433354950489835978772),(1428,1711436585126035539),(1429,15200680126069894455316),(1430,114861087508179586625601596),(1431,14610298737421724516418),(1432,1053946228801650850),(1433,3481969),(1434,4058720595962860273696),(1435,3984933619668022067232),(1436,12101519022650443767878),(1437,2924873),(1438,8633900484745225322646),(1439,3481929),(1440,127005875314838),(1441,109960827248721),(1442,1121531005711491109),(1443,12752126013),(1444,12751183921),(1445,12986944728738130296861),(1446,1153058960071049399),(1447,1108016364915245215),(1448,1153060609338491070),(1449,6715317457704702353462),(1450,9224480053219892322463),(1451,8117414156583860076691),(1452,29319919505397767626555414),(1453,75566940623001156706558099),(1454,309517654545099809957106393108),(1455,554659404659050865896937603208),(1456,8597223188074167984306),(1457,9933226007),(1458,67707446857794294348103816),(1459,139102516822173),(1460,29319661241973535297241117),(1461,1228821),(1462,1711436584656273468),(1463,1531305793096949842),(1464,309512818251412942844479176724),(1465,37783433305411991298629661),(1466,1711436586065633372),(1467,1108007568553975958),(1468,1544788004811014224),(1469,10066501641),(1470,13490266260),(1471,136905708339381),(1472,1927609368179417180),(1473,9003056068993060806820),(1474,309517654545131344502293340220),(1475,1098996520874180756),(1476,255046176679849925894545375254),(1477,4612235505416387600413),(1478,113260906135695),(1479,124806717800596),(1480,1612349146651058246),(1481,15237506057473788264470),(1482,9445786912517847793809),(1483,12544348967910376710164),(1484,77380513720764852942020770),(1485,1153050160085090449),(1486,8781690634858913120422),(1487,12147933331),(1488,1116992771199508521),(1489,77681158607051135160295560),(1490,12544348966810663755796),(1491,17613853160286055090968586459025743899),(1492,13208332683068834390054),(1493,140754200477909),(1494,136905708282069),(1495,1121523316177813670),(1496,8117414164280441471121),(1497,8818597636552047034530),(1498,136351656091689),(1499,1535771458297954312),(1500,37782510954696409440813088),(1501,3121509),(1502,3481957),(1503,1108009218089869510),(1504,7707625167042179892444456842395668),(1505,886468435086361993005006110758),(1506,3468402264857574031380),(1507,103915996954748),(1508,1053946228331790493),(1509,1153058960070656095),(1510,9445859000901164318879),(1511,9003074083391569952837),(1512,33249260460539738727956502),(1513,10671497351),(1514,16711983329),(1515,2941269),(1516,1107994922022486151),(1517,12282405014),(1518,5192920848324896149781944565596316),(1519,1607825203843858440),(1520,117112082825397),(1521,4058770141607283261478),(1522,1914089222039158820),(1523,69521019978091384634785926),(1524,11208409223),(1525,940937193163791760568351342645),(1526,31133234447846165530722324),(1527,1108007568553951367),(1528,117111142907997),(1529,16712007905),(1530,9445786908669221552285),(1531,1153060607928934601),(1532,77380329325381708877758626),(1533,12581242475300793319484),(1534,14429905044),(1535,3449189),(1536,1535786853340037188),(1537,3481959),(1538,309516142871316460353938964500),(1539,841868142126996347231526092820),(1540,74357424264358147099336872),(1541,1612345298024783945),(1542,1121531009604485161),(1543,1026920782679015465),(1544,9445859000898815402159),(1545,136905708339429),(1546,140749770711185),(1547,16711999717),(1548,2924665),(1549,9445786907568770375825),(1550,140753999061214),(1551,77380587561805233492656290),(1552,140753394696365),(1553,2809977),(1554,4464575988282216226838),(1555,544987237797478422),(1556,544987237797502998),(1557,75564874335441879278280861),(1558,12282380454),(1560,544986138285875220),(1561,4612231001816760033300),(1562,1368199),(1563,1121500773102297223),(1564,3407993),(1565,14429905059),(1566,136355213918249),(1567,841874186793267153695102640210),(1568,9076843046387410083975),(1569,1139534415078768788),(1570,16712106209),(1571,3506297),(1572,68916889132202542184505492),(1573,16711950517),(1574,15385147566807594008612),(1575,17181909205),(1576,113260906021007),(1577,140753528930479),(1578,1139539361270186146),(1579,118211795779765),(1580,77380476935387285835497629),(1581,1121499673590669476),(1582,1153051811836035277),(1583,1121500773102297238),(1584,134152566751389),(1585,1477234008990973960),(1586,1603372183831986244),(1587,881516073602648977986883854404),(1588,130307430383781),(1589,126037453485803870320500804),(1590,77380587620360827895775413),(1591,9076766473646993752159),(1592,140754200223957),(1593,1153060609338359998),(1594,633901773675243375687850434728),(1595,15053020599039849799746),(1596,1130538760830238870),(1597,13208364209366676987945),(1598,75564874335441879479607453),(1599,544988887534764112),(1600,1116994974048518160),(1601,77380587615849531284578510),(1602,8191210140077483237511),(1603,16980304031),(1604,7933032307332180639879),(1605,4464548965584940433439),(1606,77380587633871627382005948),(1607,118211594543305),(1608,633901773822889382024482095224),(1609,139104731513022),(1610,202326045212752),(1611,1585320401323008032),(1612,24696938576),(1613,195728371449891),(1614,1657384042876239951),(1615,1603350193599430724),(1616,195729983045699),(1617,208924121587772),(1618,1126035162746568887),(1619,208915598762076),(1620,1711436584052023325),(1621,1126030763626258622),(1622,1108007568822427783),(1623,139104597409980),(1624,1040453574143418569),(1625,1711436584051941421),(1626,15385147562958699274317),(1627,114861087508179586625798212),(1628,1612345298024325127),(1629,1612345298225864751),(1630,3088741),(1631,13208332681420103868489),(1632,103915996545052),(1633,139100503318676),(1634,1135029716073283614),(1635,1603340847884836932),(1636,120958426775659),(1637,8781695141208057897161),(1638,1135012121739755550),(1639,1004420926617862174),(1640,8634103167071704154212),(1641,12101501004952929615880),(1642,968378385771700374),(1643,125908377215123),(1644,73752592532275842887622813),(1645,9002898420463094104198),(1646,623995532539951397781544075412),(1648,70730204196258027646017698),(1649,981902380337037398),(1651,13208332683068297371689),(1652,9003038045797384519828),(1653,73752887671172173986701459),(1654,9076798001593164415123),(1655,1004420927825969182),(1657,1657393389127729200),(1658,9224480044422792798398),(1659,1008921229187940551),(1660,134153036538019),(1661,1130537659036631188),(1662,2072825),(1663,9297978721614351212598),(1664,126037194979185259254030404),(1665,15385147562959034818628),(1666,959366236432547868),(1667,99516809453716),(1668,9445687828371732676624),(1669,77379664985874482403770384),(1670,7859209291242790887558),(1671,32644576221334235246886944),(1672,8560316187477995470984),(1673,609136625549358428175966994566),(1674,1589821251701473300),(1675,70126110207823587592184006),(1676,77682560807326758433603762),(1677,1711471770639106140),(1678,29319919527918515347783700),(1679,131407076245695),(1680,118211661283462),(1681,4612140935321771122724),(1682,13134644785966536564809),(1684,13490380935),(1685,9076653868811560542377),(1686,1108005919286509766),(1687,139104731644094),(1688,2891897),(1689,544988887534764064),(1690,136905171460325),(1691,1121527164670107874),(1692,1076488417469587590),(1693,981886983952621719),(1694,1585320401457348681),(1695,1098995419684708530),(1696,959370086871089300),(1697,104465885880343),(1698,1098981675319574685),(1699,1153045214564835529),(1700,1035941177416278153),(1701,4464548966684317450269),(1702,544988887534608416),(1703,1657384043010195473),(1704,1044961020786016365),(1705,14429520007),(1706,12618009843415648559126),(1707,13355892871),(1708,122060220317831),(1709,2039989),(1710,104465417216157),(1711,544988887400448032),(1712,544988887400390688),(1713,1212551),(1714,1153058410180968679),(1715,17181409439),(1716,126034243378527479022518325),(1717,131407076384942),(1718,12618036868861838041110),(1719,1035923583082487959),(1720,16980287645),(1721,202322018680940),(1722,1153058410180960485),(1724,1603350193733673028),(1725,9445786930108758745245),(1726,139104932839614),(1727,8633932013791847137425),(1728,990891435099127848),(1729,1126036812550881470),(1730,15385327720139007500380),(1731,9003042553245503996105),(1732,32644723813297375276466196),(1733,12544240884268099248148),(1734,1603340847884836900),(1736,9445786911418336108692),(1737,136904298971356),(1740,12986944727638752886815),(1741,1585320401456848913),(1742,29319845718422569682706454),(1743,29319845718422571293335581),(1744,1031427680908943508),(1745,14430150815),(1746,140752589611216),(1748,1031423831812767891),(1749,1040449725517054102),(1751,1212439),(1752,1540312442260308038),(1753,1477262046537498692),(1754,110512261218452),(1756,1139548160047939741),(1757,1031441426750709908),(1758,9335178530960543547549),(1759,14295670920),(1760,1108003719927685270),(1762,1121518367436062870),(1763,140754468937943),(1764,16980582615),(1765,92918800089233),(1766,1098995421161300116),(1767,544986138151632964),(1768,1121499673456427156),(1769,1612420065151172678),(1770,1013427027905642644),(1771,1153056760980685022),(1772,125356876300453),(1773,9076766473646993891463),(1774,990895284262510746),(1775,11342626951),(1776,9445859000901500125390),(1777,9445859002550767567054),(1778,1044931881915957383),(1779,1139527817807634633),(1780,1139528917520589001),(1781,13490110599),(1782,117108525678728),(1783,10067435560),(1784,92918800089223),(1785,1153060607123431586),(1787,8560329692229227577479),(1788,139103322226908),(1789,9445872500154838917308),(1790,1031423831812841620),(1791,1031445275242733716),(1792,1031445275242733749),(1793,118209647952019),(1794,138554371571853),(1796,140751515803838),(1797,1228809),(1798,15101313232),(1799,9445872497405590118605),(1800,136904298799273),(1801,16711950537),(1802,136904298971344),(1803,4612231007314318606404),(1805,14430052419),(1806,1108007568822427798),(1807,9003074085041039106244)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27444f883b1071 0x19ac15e483983a6 0x20e448d81d3071a 0x29ec5f48be6857b) (w 0x305c60985dd078e 0xaf448f8107071a 0x1a0c41c81d3113e 0xf1e70d82bd813a)) (q (w 0x12cc29786f70af9 0x104c20587d7135a 0xd841af838f1942 0x8a4393883903a6) (w 0x247c15e809d0d06 0x27a44914229878e 0x1a0c39342298452 0x8a604e82bd0452))) (q (q (w 0x74c04e889f1075 0xaf633c82aa83a7 0x74c24b43c78502 0x20e448d835d06c2) (w 0xaaa0e9c229126a 0x8a633c819901aa 0x2d5224bc54b0dc9 0x343d2457d8d12)) (q (w 0x31f241cc9590012 0x3543d2483b867a 0x130c1da8d209237 0x1e9248fc68b0982) (w 0xa0c153492381a6 0x9a450849e98332 0x127624e838e9423 0x13cc574816f15dd)))) (q (q (q (w 0x2aa634285c294f7 0x2ea41cb81d50791 0x2ab63468ade83ab 0x165256fc58d1139) (w 0x1c4a577c6011832 0x4da5aac0c7019e 0x117c0044be785c6 0xb6c1094be988b2)) (q (w 0xbc07f808c85b7 0x34b2046cc51057e 0x45a617c6870906 0x2f9c0b24c5181fa) (w 0x114c0b8857297cf 0x2b7e2e98ade98fb 0x328612d84430c59 0x2f2462c865f0635))) (q (q (w 0x1a2419986fb06a6 0x13c474878a99bf 0x2e262398b8891d3 0xe5c5d489ef0971) (w 0x175c45188b719cb 0x1e2a678c17b0bc2 0x2aea690c10301f2 0xcbc6954d2788a2)) (q (w 0x5ec1cb85b69a5b 0x18042cb4d7782fe 0x207e37c881e9b1f 0x20226cac1070989) (w 0x180464d4b6196c2 0x2f844534d979166 0x5e42cc836d06e6 0xdcc2cc4da782fe))))) (q (q (q (q (w 0x30a26d6c17f02f2 0x1bec1a94db78a6e 0x21bc4558db7115e 0x207c46087b7020e) (w 0x207e5ed80e90666 0x26ea6e1c0d50f15 0x309a4ddc6891a42 0xb02613c6ef0a5e)) (q (w 0x70634681c1065e 0x229a6fac53710dd 0x2cc452c867b103e 0x5dc5ed81031b86) (w 0x168240fc9bb1176 0xaaa2d0c8bb0dfa 0xb3c44849bb8cca 0x386640f88991c0f))) (q (q (w 0x1b222d0c5a11182 0x27a470dc5150c36 0x9a450886ed05ca 0xc3c1ac83530632) (w 0x19d445d81770b42 0xc8415a42e58e02 0x2ea43f68d7d0eee 0x175c67888b70a5e)) (q (w 0x5f40bd867d0d2e 0x229c01e8a248b43 0x1fac3ca8b390796 0x2ea41cb845101d2) (w 0x228c45988b70b42 0x5ec2f085dd0bae 0x28b445582e5115e 0x1a7c33a881f1132)))) (q (q (q (w 0xd4c18c832a8b43 0xc3c45d817706b2 0x201c12783068ddb 0xc64353867d0dce) (w 0x22ec0bb832106a2 0xc1e2d0830f0cea 0x19d42ed8c6d0d31 0x229c33f8baa8b43)) (q (w 0x228c6bb899b116e 0x1dd46018ae10b42 0x14dc18382b50ee6 0xc3c376886f01e2) (w 0x207c44c817d02f6 0xb9634f82e5115e 0xb9445586751459 0x184c5088a4e85cb))) (q (q (w 0x282c2ff8c9b13d2 0xc3c349880d1352 0xb9446082cf1122 0x207c44c88bb02ee) (w 0x28b2172c6f50cea 0x10541c443078cde 0x1bbc32e84c88b43 0x177438e88b28ddb)) (q (w 0x1a5a3b9c4f102f2 0x1a7a3bac67d0dee 0x19f45bf47ed8df2 0x293e27889be944b) (w 0xed4570c0fb0f15 0x35f66e1811899e3 0x38861b98d011871 0x33c61da8cf11af9)))))) (q (q (q (q (q (w 0x230440f82cf1131 0x13c469e4d7d9ab6 0xb9446288a71c47 0x22ca712c8150f9a) (w 0x369c26985291bfa 0x19ec07184411b9a 0x2244172852f1c4a 0x158c40689a91afa)) (q (w 0x369e3458cf1097e 0x22ba712c54b097d 0x33c43458e251b4e 0x33c66ad88c10d26) (w 0x2b826d3cdc311d1 0x33c44518a05020a 0x296c21f800895c3 0x370c08280510982))) (q (q (w 0x172412a8b310552 0x1a2c45d81770b86 0x120c33086650c9e 0x381a678c3ab15c2) (w 0x207c44c8cf10bb2 0x2242678cd5b1182 0x30c1558d7d0332 0x1a4c40689fb174a)) (q (w 0x213c27e8e211166 0x23146ad88c118c2 0x229c67888a305ca 0x193c332847108fa) (w 0x32f464d4ae195c2 0x33c60718b7c997b 0x37c4538b97109d 0xb9446280c301c6)))) (q (q (q (w 0x23a420a8ac69afb 0x174c0cc85a70b56 0x224417286790b1a 0x230440f8899059e) (w 0x26a46be8d971ab6 0x2314349880d13f6 0x230457088ab05ca 0x32f434948e99ab6)) (q (w 0xb9446288b30c02 0x27a2563cd5b1182 0x7e2570c67905fe 0x28440cc85df00b6) (w 0x32f645d817715c2 0x14bc22884f70ad5 0xe4471286ef115e 0x1f346bb85b71156))) (q (q (w 0x5ec405881514ee 0x22dc17288c502fe 0x1994427869311d2 0xaac18686590cbe) (w 0x6dc12a8dc31b42 0x356c46081990cf2 0x369a6beccbd1146 0x35f26d3c679009e)) (q (w 0x6646d381f304a2 0x22ec0bb8ae11422 0x14bc1e0856a9afb 0x132424c85b7115e) (w 0x27ec53b87cd1c4a 0x203440588151156 0x213c3498c3309fa 0x37c32c8665114e))))) (q (q (q (q (w 0xd401c80c301c6 0x2cc40e68da1054e 0x5ec6d381f31afa 0x66433c881f02fe) (w 0x22ec0bb8ae11422 0x356c46082e5118a 0x32f445188e9116e 0x2b1c6ad88c11c32)) (q (w 0x171421d83b685cb 0x23a60818df0903f 0x23a416282890f15 0xeec690868d037a) (w 0xeee47483bf095a 0x18c242cc8591aed 0x17746cb4ac78c3e 0x227640f889c997b))) (q (q (w 0x1e2a34ac67d0d29 0x291415f82890376 0x22646908d7d8666 0x369e16882cd1122) (w 0x167c46082e5112a 0x1c744514dc3914e 0x2f546cb4df19166 0xb2c4484e079352)) (q (w 0x35dc45b85d71c33 0xb9444a8e070fca 0x178470c4d778fda 0x1fb46bb88a31c0f) (w 0x22526bbc2e5112a 0x3862703c2e51c0e 0x22bc70388a30ee6 0xb9444a87ed1aee)))) (q (q (q (w 0xb3446047739b86 0x1dce17288950ee6 0x21ba6bbc66b0179 0x35f407480ff1b6e) (w 0x131c4278cdf115e 0x22ec0bb8c3913f6 0xb444488dc308e6 0x1dcc44c82e5112a)) (q (w 0x33427e8b7090df 0x22540bc817d05f2 0x5f45b84d7d85ca 0x2dc6172889502f2) (w 0x4643b98d211131 0x2dc66e18b710186 0x2dc42788cdf115d 0x1dcc44c88bb02ee))) (q (q (w 0x2dc66e18d7d109e 0x1c8c5f987d71979 0x5f427886b9115e 0x17846f84cbd82fe) (w 0x32f43f681790bba 0x23046e1847316e2 0x31641a94b7190de 0x22ec0bb86a10666)) (q (w 0x20743d38bea997b 0x5fc0be8cbd0e46 0x35f442782e5112a 0x1a0c23984f10df2) (w 0x21bc46087731132 0x17445747739b86 0x1dce5b888910ee6 0x5dc54d8aed1421))))))) (q (q (q (q (q (q (w 0x30646d6486f9176 0x124c066884e95db 0xb9444a84e30a32 0x1b2c58a8c548a33) (w 0x22ec0bb88b30ce2 0x3a444c86a1118a 0x326c1768a7096e3 0x203439089a90532)) (q (w 0x2dc42c88693102e 0x5f42c0852f1336 0x3341668773118a 0x1c04172889502f2) (w 0x5fc0be8723135a 0x1dcc46284730a32 0x29c618a83528a33 0x224444c831510dd))) (q (q (w 0xb9444a82d1059a 0x107411b861a90df 0x213c380886e846f 0x14663b988c50a32) (w 0xeec45b8adf1165 0x266a1ddc85915da 0x45407480ff1bea 0xeee1dd88a300b6)) (q (w 0x22541dd82cd1131 0xeee45788c105ca 0x22541dd82d11121 0x325a1ddc8c105ca) (w 0x26b41dd486f89de 0x22421ddc8c10a32 0x226408182d11bbe 0xeec06982cd0f16)))) (q (q (q (w 0x14644578ae9109e 0x2304172889508e6 0x230454388c11066 0x1dcc49c88c48777) (w 0x177470c45198776 0x22be1dd82e5112a 0x3343658315109d 0x29b457f849509c6)) (q (w 0x22546d683730fbe 0x22bc459493985ca 0xeec35386691272 0x22be3b988c508e6) (w 0xeec4578e071145 0x146444c83bb0d3e 0x1dcc46283bb0dfe 0x146637f869e8777))) (q (q (w 0x313a457c65d0951 0x23141dd88a70dfe 0x10cc2c249398ee6 0x2dc61438c2a95db) (w 0x2449285090941 0xf9421883bd0206 0xe1466b85df07c2 0x16c442c88a300b6)) (q (w 0x19cc25688bb02ee 0x1dcc46283bb114e 0xb3444c82d11122 0xb9444a89391182) (w 0x335c1d7878a924b 0x37941438a108f17 0x10ec3c583b717b2 0x16340de85d30b8a))))) (q (q (q (q (w 0x22ec0bb868d15be 0x177c70f8a088f17 0x21641c386111146 0x12b43c588b7124a) (w 0x23141dd88a70ce6 0x226416888910ee6 0x225449c88c1059a 0xccc697478b85ca)) (q (w 0x16d430f88598d12 0x31520bdc17f02f6 0x1bd41998caf1452 0x22dc34688bb02ee) (w 0x29dc64d85ff02f6 0x1a4c406880b1352 0xb3444c86730f16 0xeec45382e5112a))) (q (q (w 0x24e44608773118a 0x19a46cb88c482f7 0x5fe3b48bbd0cd6 0x5fc0bd8a2d1155) (w 0x7c41ac417f8df2 0xa64061811f18b2 0x192c45d817702fa 0x228c1b98a69109e)) (q (w 0x1f7c53688b30bc2 0x1be4516866b1b2e 0x2464462817902fe 0x22540bd88ab0d02) (w 0x5e62cf88a705ca 0xd641a9832d1421 0x22ec0bb817905da 0xb2c44c41778df2)))) (q (q (q (w 0x19440bb889116c2 0x5ec4558a2d0c9e 0x1fb437c82e5112a 0x5e607d88fe82ef) (w 0x29120bdc5151bf5 0x1994083817d8666 0xeee2978d4c82ff 0x22540bb8da71181)) (q (w 0xd8c2c5417785ca 0x162e1b1876485cb 0x127220ec41d1c09 0x19b4521449d8826) (w 0x1da623e8dc48ecb 0x246a309c6f50c25 0x19ec220477381c6 0x1e2e33d8cd88883))) (q (q (w 0x383a427c6771b0d 0x19f46c14891881a 0x22661868ddc912b 0x33aa451c67913d1) (w 0x13e465a48a78cf6 0x22ce00288d89157 0x31b245bc6f514a1 0x19cc64848bb8c92)) (q (w 0x183e2f7860e9183 0x342a462c6871905 0x19d463a48d9916a 0x246e3468a2891ff) (w 0x11b210bc2170c19 0x172a236c46f07d2 0x8a2237c5c70caa 0x12044534229850a)))))) (q (q (q (q (q (w 0x172e1a0891a8b8f 0x2122201c4f90805 0xc72306c8e100b2 0xa3c24a431d8b12) (w 0x192c32480b4851f 0x55a05ac7e50f6a 0x2edc2474237846e 0x246e2398373114f)) (q (w 0x1a5a492c6f3157d 0x2f5c5d449398d06 0x2ef40ea859893d3 0x1e9c3d68a77167e) (w 0x7562c4847315fe 0x1e5a504c4150d99 0x195c32c8be10b46 0x2672514c0e30d32))) (q (q (w 0xda2521c4510c02 0x6043328821009e 0x29a64be8cd094a3 0x223a53ac64114e9) (w 0x2d8647e89150f6e 0x14fa5dbc00501cd 0x12da29fc72f0f82 0x180c2ca47c1872e)) (q (w 0x12925ebc64106e2 0x1cc40684beb9a1a 0x2e7a382c1770e0a 0x206c3cb473181f6) (w 0x357a40dc0e30cf6 0x2e7e27b845302e6 0xfdc1b285290951 0x19ec5288c1987d6)))) (q (q (q (w 0x11ba528c18101c6 0x1b4c333446f8c52 0x5cc42446d38dae 0x20b427b884a8daf) (w 0x316631486ee989f 0x1fca636c1b703e5 0x2b4c3ed4c7581f2 0x2b4e4d489b10c02)) (q (w 0xe2a641c2290b8d 0x19946e684a716fa 0x38c33d8da10552 0x7be0f7811e9923) (w 0x37945284c9781c6 0x664186830f03ee 0x326e0f5811e94a3 0x7dc528805b0b8d))) (q (q (w 0x171e0718c9b0332 0x325c2e381e3023d 0x84a2e3cc9101c6 0xfe40278a1118da) (w 0x19941428cdd1832 0xc342e382ab030a 0x3244185830f05fe 0x21322e3c0e30cf6)) (q (w 0x20b2528c82f02e6 0x20b6528816f02e2 0x1a142e685f91765 0x24006880494a3) (w 0x2bb42c04bb3908e 0x15ac4f2899a95db 0x3cc38249e589e2 0x91431b4c1981d6))))) (q (q (q (q (w 0xce45e642458476 0x32460de8c2c979b 0x18c431b821b0c1d 0x95c11982da8437) (w 0x59c0b2815102a6 0xa401684c085b7 0x1a2c1d58bbe8c1f 0x1d60bb8074992f)) (q (w 0x1cf25d3c177174d 0x5dc031473d82ee 0xe0bb800280c7 0x2b02384c1770e11) (w 0x5dc3894ac182ee 0x1c360bb870c8e27 0x1d8a388c1770e21 0x5dc03c476382ee))) (q (q (w 0x1d860bb876080f3 0x24820ffc17703fd 0x5dc16c492182ee 0x28ae0bb8a2a85b3) (w 0x25e20bbc17716a9 0x297a5aac5d70bba 0x1d743df4cb581a6 0x1efe33e86968ebb)) (q (w 0x6be3b08751035d 0x297a3a8c4510c6d 0x243f94cbd9bbe 0xf9a668c973001a) (w 0xe4c1e24cd98e26 0x2f241ac4ceb888e 0x3486228837c9a17 0x2c5a209c4131411)))) (q (q (q (w 0x2f7c2ca4a098306 0x2fc26e8136962f 0x4143078116817f 0x195c08382c2822f) (w 0x41c49544dd8cca 0x1cde38487369257 0x1a2c0df83b50b91 0x1c16055870497bf)) (q (w 0x35f629a8531165d 0xafc48081b515c9 0x360e1b78cd895cb 0x2e5c24780cb018a) (w 0x361e1cc839308e6 0x15426cbc18b1a45 0x25ca6d3c67f0696 0x252446f8d9700ba))) (q (q (w 0x17542eb899112b2 0x1a7c48c866d14d2 0x369c47c8699182e 0xfe41fa83ef0cfe) (w 0xb344884da78696 0x370e16888de9b5b 0x1fbe61887ef1851 0x36b26e2c52f1a79)) (q (w 0x369c4c68ddd8666 0x336c3328be09bcb 0x19ec0718d630552 0x171401c85c29be3) (w 0x37c26fac5fb0bf2 0x37c66f288f9068e 0x17e40e28bd90b99 0xdc08e4dfb8bf6)))))))) (q (q (q (q (q (q (q (w 0x381e61e88de9c0b 0x30cc4c84e0f83ce 0x30c06f867510d2 0x259c24481150cce) (w 0x17341da802d006e 0x146fa8dfb1c1e 0x17ec1fc85f90bfa 0x37d64ac88f9131a)) (q (w 0x1e544b98a3f0789 0x388440a84e309e2 0xdcc33a89910d26 0xfbc1fc867914d2) (w 0x28fe1c8894907ea 0xac451f85d91c0d 0x2dc3c04dfb931a 0x17ec2fe82a90cce))) (q (q (w 0x17340f381c6816f 0x17ec10685f91bf6 0x2a2c4344dfb8562 0xa944b380c31866) (w 0x28fc0f081e51996 0x37ec2e285c3038e 0xd2c2fd820d0bf2 0x26446f88959068e)) (q (w 0xac46f288f90cea 0x21a20e3cda7131a 0x2da0f0cc3301be 0xd1c6f88df5038e) (w 0x2de6d38de511f2 0x2de05b83331221 0x71e59787870741 0x26440f0c0c303c1)))) (q (q (q (w 0x1a2c36482a912ce 0x17dc2fe80b70c92 0x369c4c683470696 0x37c44ac8de511f2) (w 0x17340df8e06816f 0xe862fd85f9076a 0xe844b380f11851 0x307419c852f1116)) (q (w 0x37c44ac8da7131a 0x379447c82811222 0x1e0405b86590696 0x379447c80b7050a) (w 0x17f433a86c8816f 0x7844ac43a18bee 0xce42b041e181c6 0x28fe1fc83f5183a))) (q (q (w 0xa9408f81eb033d 0xe844c8820703c2 0x1e0260ec3470696 0x358c08c82a90176) (w 0x264460e867903c2 0x30761a3834b0742 0x474493804f1c0d 0x338c3988781020a)) (q (w 0xfbc6ad898d183a 0x23e2493c3f907ea 0x47a60ec9271bba 0x237a665c11d0162) (w 0x37760f88da78596 0x25240aa84e317d9 0x81c13a85e100e2 0x2dc4c2834707de))))) (q (q (q (q (w 0x2eac4ac80e71b4e 0x41409c89670cfa 0x3a4061878101fa 0x377408e811f1996) (w 0x249c47c83f90422 0xd2c60e898d0d3e 0x3e4081878082ab 0xac0f881ca840f)) (q (w 0x1944103811d058a 0x55448886830d32 0x83460e898d0d3e 0x272a05bc0b70696) (w 0x55617c84fd0c02 0x357a493c2cd1319 0x3344434817309e6 0x25641fc83ef07ea))) (q (q (w 0x307608287809397 0x1c9a6d3cccb023a 0x81c52247278d02 0x30f416888f90502) (w 0x237c05b86f9131a 0x1b9c3448c3c9bbb 0x33526f2c5f90bfa 0x2dc6f24df1820e)) (q (w 0x28aa6f2cddd11be 0x176c34f4df58c12 0x383e33e86e69bf7 0x17e42fe8ddd1bca) (w 0x1be47074ddd816e 0x23461c888d09bcb 0x383e1608d6f0585 0x36b270cc107057d)))) (q (q (q (w 0x37944c68d2f0d12 0x387e2fe85f9016e 0x18043fdc4570ff5 0x34bc37d899119a2) (w 0xb3448886890dce 0xfd413a8bb304be 0x26346ee83ef07f2 0x17f42fc80b71bca)) (q (w 0x1bec3fd8cd09c4f 0xfd413a8bb304be 0x37944c683ef07f2 0x18042fe85f9016e) (w 0x115c4e547fb9bba 0xfd41f78cd10b8e 0x326c3cb49cb87f2 0x3c4614895901c6))) (q (q (w 0x24444e585531116 0x1a242978c6112ce 0x1bac32486590d0e 0x9d45d987fb0dce) (w 0x37741f783f907ea 0x17e405b8de5131a 0x1fee71388f90bfa 0x26445e386f50741)) (q (w 0x23e43fd83a1841a 0x38c1c447fb9c4e 0xaac2d385ad0bbe 0x17ec2fb83ef0332) (w 0x272e16688f88713 0x196434489110712 0x26344be86e70c92 0xe262fe85f91bca)))))) (q (q (q (q (q (w 0x13c44ac85c71395 0x1a4c40a87cd0ad6 0xfe41f783f519a2 0x4dc6a289ca9937) (w 0x59c0b5808f000a 0xfe41fa8211041a 0x3dc07e8780811f 0x222c3248659011e)) (q (w 0x326c29785370dde 0x17f42fc8de5131a 0xe2437d8cd108ae 0xfbc1fc83f51766) (w 0x252402d8da6811f 0x157444581711a9a 0x17f434386ef0a5e 0x16bc6f6420d8bf2))) (q (q (w 0x27c416189d312b2 0x15ac07f89e109e2 0x1f34377852f0ac2 0x244440a8689011a) (w 0x8344b3808f0d26 0x17f42fc8de5131a 0xe2437d8cd108ae 0xfbc1fc83f51766)) (q (w 0x377413a8389069a 0x23e2046c7fb016e 0x2344c883a11c3e 0x23e1cb83c4811b) (w 0x1b1a05bc0c3023d 0x8362fb85fd0cd2 0x2a8a108c6851a5d 0xb444c643898186)))) (q (q (q (w 0x1e041038a528b5f 0x17de07584b4840f 0x4623fdc0d50f01 0x17403349cb81ee) (w 0x294e06b811893a7 0x2a8e07d80d70235 0x206a5d9c0b306cd 0xdc1de481b8502)) (q (w 0x87411185969937 0x377608081148447 0x17e42fe8687092d 0x8361068990892f) (w 0x2f0a18ec3730639 0x3cc54e4bc3872e 0x13c41064a9d873e 0x1d2c3b0420d89c6))) (q (q (w 0xc1c47c4e1f8322 0x38a608084c09c4f 0x38ae3248659054d 0x2f0a6edc0391bb5) (w 0xee25e1c9ad14ee 0x188c5154e2d8072 0x38c66be856a9c5f 0x1f1a719c05b07c1)) (q (w 0x2ef42ca4e359a06 0x1e040258da69c6f 0xc344344da78e62 0x29dc5ff81d09c73) (w 0x162440e8823104a 0xdcc71a856a83a3 0x162423980b49c6b 0x38ec24b89669c77))))) (q (q (q (q (w 0x18041b985951352 0xb2c7134e3b8b12 0x28fe1998a3f1222 0x17e42fe8de50df2) (w 0x175c4e988df0cfe 0x19a453f4e278fda 0x25641068e3494ff 0x19f46f18bab0a5e)) (q (w 0x25f471383f50bfa 0x17844a484510bba 0x83653f89910fda 0x25624c8ccfd1321) (w 0x19f405e8bab1c76 0x17744be8e27130a 0x25cc3f685e11292 0x3792106c991041a))) (q (q (w 0x17e42fe867d147e 0x1be410689d311be 0x261659d83c4841b 0x38429449918b2a) (w 0x29fe0708118947f 0x2cee35e8b0315fd 0xee2713c04b0239 0x62c6c740338066)) (q (w 0x1a245a64d8f8b12 0x38825a6c5f90bfa 0x133435e4e3b89e2 0xbc435f44cd8d46) (w 0x1bec5a64e3d8d4a 0x6c40ff874e969b 0x7fe19883568363 0x17e42fe86891949)))) (q (q (q (w 0x8340f0898c8bf3 0x47402787fa83c3 0x1cc460e474f8232 0x1b842c047fb8e9e) (w 0xa74244852b0cce 0x17f406a80e30542 0xa762fd83f907de 0x13f44d38445114d)) (q (w 0x2564295837308e6 0x8a44a48c8312fa 0x44401e89d316fa 0xa746b18119023e) (w 0xd5c1ac830d10d2 0x2d3437d86b31482 0x2341fc83ef0742 0x249a14ec4ad12e6))) (q (q (w 0x2d3448883ef841a 0xa764b9829d11f2 0xa744b386fb092d 0x18ec2da429d92e6) (w 0x30a406f8dae892f 0x16be10685ae8bf7 0x16bc46f810b040d 0xccc2b087b711f2)) (q (w 0xfe41fa86890bf2 0xfd614e84ad0ac6 0x54a1fcc0570149 0xfd461e45af89c6) (w 0x14d432145fd841a 0x12d425b86a31b0e 0x3a436086c510d2 0xd3c08c82ed061a))))))) (q (q (q (q (q (q (w 0x23449785ed0672 0x25642788473091e 0xa741d085630b8e 0x222c0788db68bdb) (w 0x30c424780170bda 0x171c4ac847309e2 0x26c44d685fd11be 0x1a4c406880b13f6)) (q (w 0x158c47c83a103c2 0x2444106898d053a 0x3cc38641e187ea 0x17b60d68a9c8743) (w 0x90612082470b69 0xfd448882cd03c1 0xd3a0f0c20d131a 0xa7404681731c72))) (q (q (w 0x211a046c29d15fa 0x20543e6808d1b4e 0x236106898d0d26 0x259c6f8820d1c0d) (w 0x2344b3424783c2 0x83461e833303c2 0x7844b387fb11be 0x2346e188f8811b)) (q (w 0xb0a14ec20d131a 0x6ec10343f58666 0x36b4199868f057e 0x23447c81e112ce) (w 0x81e14e820d131a 0x259c10381071b59 0x263404688f903c2 0x6240f9408d841a)))) (q (q (q (w 0x8341998c3c840f 0x8363a7824711be 0x17e2123c37318d5 0xfbc47c429d8a5e) (w 0x23614e808c87df 0x2442106c20d07dd 0x1e02046c20d011a 0x259c046810501f6)) (q (w 0x33c386408d83c2 0x10b4212863683c3 0xa760128704841b 0x18e21f7c0f30e25) (w 0x215a201c4030c0e 0x68c2e445f997b6 0x1b8656386ee8bfb 0x245210cc2190c71))) (q (q (w 0x32cc16c470593c6 0x25da16cc63904c2 0xc34624474f93c6 0x1fee431878181be) (w 0x211e1ba839319b1 0x21a6187870106b1 0x21a444786fb1481 0x1e044f1886c9117)) (q (w 0x1c141408c6091bf 0x1a9c6dc45f98bf2 0x2446479885511f3 0x13f43a7492791fa) (w 0x138c3c08863125f 0x24ba4a4c5911862 0x19e4630886309c6 0x25244b68c310502))))) (q (q (q (q (w 0x29c2497c8f11212 0x21543d786f50666 0x252627988df11fa 0x24bc34884e309e2) (w 0x30c42c8805d059e 0x354081800e92b3 0xa0452c85f918c2 0x330446f87050cf2)) (q (w 0x24bc27984f109c6 0x84a2fcc05d059e 0xb14194832f0306 0x249a382c08d0586) (w 0x138c27884f30bf2 0x256402e82cf125e 0x13ec66c45f99862 0x1c8a27dc0cb09d6))) (q (q (w 0x2962493c5f50be6 0x21b448a87810cf2 0xdbc1f3492f9982 0x1c0467c82ae92b3) (w 0x330c18786751212 0x259e03e803a855f 0x2d2c065816f0e6d 0x23f24b9c0ab03a6)) (q (w 0x1d7c172492f925e 0x215a172c393072e 0x13a4597497d862a 0x337c432498d89f2) (w 0x234485896d116a 0x24245ed88f094e3 0x30a407482d100ba 0x25664ac848e953b)))) (q (q (q (w 0x23c2563c6a31b0d 0xb3c54e474f8e9e 0x2bf666488f6953b 0xb3c49789e31221) (w 0x2a7427184f109e6 0x244616885f90186 0x123c25980170539 0x203440589fb135a)) (q (w 0x74c23986931852 0x12cc0128972853b 0x202c40a89ad0f9a 0xa7423986931852) (w 0x17e448882cf053b 0x2522488ca9d05a2 0x1a4414e892f89c6 0x17e44888591153a))) (q (q (w 0xa72488c2cf05a2 0x17e4167891109e2 0x211a14eca9d05a2 0x1bba2fcc36f0732) (w 0x5da423c16b0886 0x17e41f384b701de 0x3be063847306de 0x31dc1f384070c71)) (q (w 0x1a241998c929223 0x25ce32f83f49293 0x2a76344833318e5 0x2d2e0c281830581) (w 0x21b4199868919be 0x2d36046891512ee 0x35ca4b9c9730ddd 0x25f465783550bfe)))))) (q (q (q (q (q (w 0x324c37586890c3e 0x12da4bec6f5064a 0xccc3744c1d81d6 0xa5c3624c3d8d12) (w 0x32960208b1a98d7 0x33061cc80410791 0x25f2664c1a90b71 0x1a4c33888131666)) (q (w 0x14dc279892f16c2 0xb4414e852f0d22 0x25f608187f2925f 0xb44271892f0e9d) (w 0x1ef2497cc3100ba 0x60459e80f90206 0x19e414083c7149a 0x23447e8981122a))) (q (q (w 0x2a7654e88e4878f 0x14bc1e386f5055e 0x31427d42af8186 0x23944cc8874878f) (w 0x242466188f089f7 0xabc14e499992ee 0x324a157c92f05a2 0x239443a86890686)) (q (w 0xd4a497c5370a5e 0x24bc192830f0dea 0x1bd454e492f8a6e 0x14dc4978b60953b) (w 0xabe168829d055e 0xd4a497c31510a9 0x2682661c08d0ee2 0x23410949a1811a)))) (q (q (q (w 0xcae046832a8427 0x2bea45bc08d116d 0x23438a4afb811a 0xc1604683048e2b) (w 0x2cc2562c08d1589 0x2345e44b31811a 0x201e04688069793 0x29725fac08d17e9)) (q (w 0x2341eb4a5d811a 0x31560468c5487af 0x2cf23eec08d0fb9 0x2345ca4b3d811a) (w 0x24060468900972b 0xcea60fc08d183d 0x2345cd433b811a 0x295e0468a569737))) (q (q (w 0x22139c08d04e5 0x2340064009811a 0x228604688a0801b 0x306a3b8c08d0ee1) (w 0x2341ec4c1b811a 0x33860468ce087b3 0x36426bfc08d1afd 0x2346bd4d91811a)) (q (w 0x337e0468cde9af7 0x28421f1c08d07c5 0x2345f44a11811a 0xb6e04682da97d3) (w 0x2822685c08d1a15 0x2345724a09811a 0x2b9616782ae811b 0x18926d3c1cf0d66))))) (q (q (q (q (w 0x329c4c74dad847e 0x1b1409f82d8994f 0xb441ff84070aea 0x1f3440689b1091a) (w 0x1a4c4098b33102a 0x88403d80969b6f 0x1ee17e81fb1966 0x6ca04bc21f0325)) (q (w 0x25c13381df048a 0x15d40ba807b0d8a 0x1c8c1e083c30d4a 0x2ac06280ad096e) (w 0x14dc16884730e26 0x26b440b872b0eb6 0x2ccc40a87cd1016 0x1ca400b837d1026))) (q (q (w 0x1d243be87530e9a 0x36dc6be858b07ce 0x1a4c40689b1194e 0x369c24682cf055e) (w 0x74c14e85350a62 0xe646d8407b839e 0x329c6db837d00f6 0x203440589b1135a)) (q (w 0x5c16782af0d26 0x369c0e98473091a 0xa7429885350186 0x385c572407b839e) (w 0x1ee0e7847300f6 0x1c1404bc0f912f9 0xa0433c868d149a 0x24244b688f112de)))) (q (q (q (w 0x98431c419380ba 0x64a0d9c6310c4a 0x1ee03d80c305a2 0x330c1ab824f1661) (w 0x2b720c9c6eb0df6 0x25ec36182790cf2 0x17bc2fa88f7124e 0x7ee40689b11016)) (q (w 0x329203dc2cf00f5 0xf9c1be8713072e 0x15d409f86c4843f 0x31410f83ff080e) (w 0xa74298853503a6 0x385c00b84f1039e 0x1e5440689b108e6 0x4fe34988150f9a))) (q (q (w 0x1cd43e080ab01a1 0x5c0e983e706fa 0xffc20382d8843f 0x26b4599813f043e) (w 0x202c40981fb1362 0x13c470b8693101a 0xb4423982cf055e 0x14c429a807b0186)) (q (w 0x2f6a03dc1cf053a 0xb3c4788909012e 0x1ee03d82d100ba 0x383a04bcca102d5) (w 0xa0434483330636 0x64e3b88192827f 0x13c461841fb8df6 0x30cc6308862843f))))))))) (q (q (q (q (q (q (q (q (w 0x23c448486790502 0x1ec10f82d112da 0x35ea03dc1cf13a6 0xb3c03d421f8df6) (w 0x318203dc1cf15ca 0xa9427d42218cf2 0x12dc01081df0312 0x28ac0d282611b5e)) (q (w 0x30c0e982ed05f6 0x30b43e941a58eb6 0x32a40d28b6c83bf 0x14d42988d7d0e1a) (w 0x26b440b81d30a6e 0x1a4c40689b11016 0x313454486c4834b 0x1744788601055f))) (q (q (w 0xb440d282d99362 0x31406181cf053a 0x11cc03d88ab0196 0xbf20d2c693101a) (w 0x1c8c3528b6d0446 0x2b425b81c70b12 0x1df406880010156 0x26a44d889ad0e66)) (q (w 0x20344058d7d07ce 0x1a4c1bd837306f2 0x11cc29a85311c2e 0x73c14e81d305a2) (w 0xb62000c1a500f6 0x203400080c305a2 0x6618807b0d26 0x13f44e987fb11e1)))) (q (q (q (w 0x164400084e309e2 0x603d81cf05a2 0x2ae29b87b71111 0x243c05589d312e1) (w 0xa74168800111ee 0x18042cd4001839e 0x616780008157 0x2a7418786f51175)) (q (w 0x14dc1928b611926 0xb4461880c31332 0x16440e7829d0a5e 0x2b602e800100f6) (w 0x307a068c0c31861 0xb3c05641a599f2 0x2d8446f8a9c815b 0x138c297853709e6))) (q (q (w 0xb6654e88fc8447 0x88c27189d30e9d 0x1ec2c88001015a 0xb3c0e7829d05a2) (w 0x1ee00687bc8003 0x1dec362821d0321 0x2f1a056c9b10c02 0x2ba0c8c35304d2)) (q (w 0x26c415741238246 0x88e0008066843b 0x46407b80fd0f79 0x1d2c056888f053b) (w 0x123c1bd83791afa 0x30c349880d13f6 0x414681d308e6 0x7ec46b42af9862))))) (q (q (q (q (w 0x87440642fd9126 0x64210ec6010d26 0x25dc44583390df6 0x34417e821d111e) (w 0x3462978001055e 0x18043bd8c6b0159 0xb3448a40ad9362 0x16c08a80ff0323)) (q (w 0x2b447e888f129a 0xdec1bc8d7d0e96 0x20344fd8aff091e 0x423982230d26) (w 0x30c406180d103a6 0x3346bd8852815b 0x21cc46b88c90df6 0x27ec57f42af9126))) (q (q (w 0x14fc2128c9c8783 0x25321e1c601099a 0x123c1bc83c316fa 0x27ec4d88b3315fe) (w 0x1a4c0e9880d1026 0x14bc0008473055e 0x30c406180ad01a2 0x10a421283c4815b)) (q (w 0xabe061821c81a3 0x25dc37d88c70325 0x26820c9c0c3055e 0xd5c1ac82af8616) (w 0x2cc44d083528787 0xf0e1e1826904de 0x30ca0c9c1931861 0xc444d043ff819a)))) (q (q (q (w 0x1f02246c35706b2 0xa5c58644fb93ba 0x26c46268ab10d8a 0x2df43008693101a) (w 0x162e61885910186 0xc7a394c2cd1699 0xd5c1a986af04de 0x2d341998c3d0276)) (q (w 0x25dc37d82cd122a 0x64c111858b11fa 0x2b605685370a5e 0xd746af886f1a41) (w 0x64e34988150f9a 0x9bc5088af916e1 0x162e19c870f04d2 0x8e435284071be9))) (q (q (w 0xbb45e486c10d8a 0x3400487fe8e1f 0xd6413789a08e67 0xfc1e5473586a6) (w 0x1d240bb85f902ea 0x74c201891106fa 0x5de06380cd002e 0x6140c082bd1169)) (q (w 0x3dc07e87a0857b 0x17fc3704403910a 0x16b41a486590cbe 0x19e46d08b8f0556) (w 0x4641e184030332 0xdb400b81930ace 0x204c4fd8b33091e 0x14d42988693101a)))))) (q (q (q (q (q (w 0xaf429784730a6e 0xdb440844038186 0x2a1c406848f1362 0x36845c782ed0d26) (w 0x25b44bb81990cf2 0xaf40fd84730806 0x309a0fdc52f0186 0x3a407e8659136a)) (q (w 0x4ac0b3816905d6 0x9d41378a1115f2 0x100e19c834f04d2 0x358c370c0f70ffd) (w 0x1d2e06188750232 0xd3c436825f02ed 0x27ec23983390806 0x20543ca880d1362))) (q (q (w 0x33434988131666 0xd3c16683248e9b 0x1d34447817704be 0x2ccc40a87951362) (w 0x123c00b81931026 0x11cc349880d13f6 0x1d2413181748e9b 0x1a9420383e71456)) (q (w 0x5dc36086c51966 0x20543ca89b103a6 0x5c0c988131666 0x1a4c40689fb091e) (w 0x2320bac0cd08e6 0xb3419c891501fe 0x5d4447886d0622 0x1d26066874d05da)))) (q (q (q (w 0x5dc0ba83391691 0x2c00387bd10f6 0x64c2b3874b0e92 0x1e54599848f002e) (w 0x205440989fb1362 0x14d42988693101a 0x7ec29784730a6e 0x83200bc0ad0446)) (q (w 0x21d429f8a4104be 0x5d647886fb03a6 0x27243878d8710a9 0x30f447281750a7a) (w 0x1b041b786a1099e 0x26c438c89ad1666 0x202c40982ed13f6 0x1a4c39a88eb101a))) (q (q (w 0x225c47886fb16fa 0x5d60e9852f11fa 0x1bec441840310c5 0x10a46d841778e6a) (w 0x1b1426784070a7e 0x26c44d6848f0d82 0x1a4c406880b13f6 0x14bc0bb82ed03a6)) (q (w 0x87c436417788e6 0x14bc0bb8977111e 0x64e14986c482ef 0x26b424780ef0c86) (w 0x203440589fb1362 0x14f406784730d26 0x74c0bb87290a76 0x7ec00b8175019a))))) (q (q (q (q (w 0x3be11180c3015a 0x60c61682cd0fa5 0x5de0058185000e 0x7ec00b817501de) (w 0x5e0618223015a 0x614003818303bd 0x5c61840ad8016 0x133c65f853e802f)) (q (w 0x276c0b540ef8c76 0x3fc1a189f91b96 0xd3a0bac68911d2 0x7ee19581df9422) (w 0x2192106c0650811 0x284210fc8851af6 0xa9415488b70506 0x100e33a830f19f2))) (q (q (w 0x290439a83031421 0x102637a889710ea 0x133e4d08a1106ad 0x1bd439a83130606) (w 0x14fc0bb88968a7f 0xc3c67c87348e1f 0x14fa394c6f50cea 0x2b429f4749912e)) (q (w 0x88c394870e8e97 0xc546b34017802e 0x2c003800f10f6 0x386a387c6f50a7e) (w 0x284452b8ae10d56 0xc3c43482690632 0xca450846ab8cea 0x5aa194c35906a6)))) (q (q (q (w 0x22607e808917ce 0x1ea3a6c0551079 0xe6425b407b8012 0x6140c082aa8ea7) (w 0x1dc62c485988eb7 0x1df6342834518b1 0x1d4a3fdc61f0dd5 0x37c14e475381e6)) (q (w 0x138c4f1888f10da 0x5c27984f10a6e 0x204637d83c2853b 0x226418686fb1b21) (w 0x21441e1486f81be 0x358c3f948738df6 0x218c06f88990172 0x138c43180df0232))) (q (q (w 0x222c27e874e9117 0x1d3e14e801709c6 0x442980df05f9 0x21ba17ec4fd0a5e) (w 0x21cc00b874f09c6 0xa7400b84fd05fa 0x46c0429d8e9e 0x204217ec01709c6)) (q (w 0xbf4439c9e3118e 0x5c271874f053a 0xf5c1828a3c853b 0xc4426742fd8682) (w 0x1bec1a0c7350602 0x225c00088c9099f 0x13c447884fd10aa 0x23f23a7c29d002e))))))) (q (q (q (q (q (q (w 0x4464874f0e92 0x40c523429d853a 0x222e63a81188e9f 0x222c44cc0d30fe5) (w 0xb3448483330e9e 0x218c00088d7053a 0x222e00b84f109fa 0x448a870f1195)) (q (w 0x238c0ba888e916f 0x237e05683d882eb 0x222c45b417582ea 0x5c29b84f3059a) (w 0x42c3de48b7853a 0x34c46f88e3111e 0x1c3c436417582ea 0x445b817510a6))) (q (q (w 0x14dc00b84f3059a 0x5d614e852f1116 0x235c4bb88b10a7d 0x5d6000888b02ea) (w 0xccc3448b4b099d 0x232c2678856853b 0x337c429488b9136 0x14fc48a48539126)) (q (w 0x138c40148b79136 0x5d4297801711d3 0x27340ca8704802f 0x4ac0ef4175854a) (w 0x244656c849483bf 0x1b92493c26f1ab9 0x10fc2b0497b8876 0x2324becc7316a2)))) (q (q (q (w 0xf64471408d87ae 0x232465c8931196 0x24544368333124e 0x30a4074853f015a) (w 0x13cc00088cb015a 0x23f2493c7ef09e2 0x1c3c43689af059a 0x13c461480e901e2)) (q (w 0x249c11187ef09e6 0x24007470f802e 0x3a46144927801a 0x21cc27e88509333) (w 0x21be271886f1022 0x25dc27e85fb10c5 0x1fbc27189e310de 0x17ee00b870f0446))) (q (q (w 0x1b042598ac711d5 0x30c4d889ad16fa 0x30c4543880d1016 0x13f40e984730d26) (w 0x23f442a873505da 0x23c43a484cf0df6 0x5c11185fb112e 0x29f444d42238e1e)) (q (w 0x20122fdc1850306 0x13c02a88450452 0x13c09487fe8e93 0xb6e44b811505b6) (w 0x462091c27d0245 0xd4213ec8631132 0xffc4bb86f50626 0x2343a7826f04fa))))) (q (q (q (q (w 0x446b88b10666 0xb34484427d9332 0x1c3c00b827d07ff 0xa7442e427d8446) (w 0x219c45c8cde853b 0x263457f8a7115be 0xe5c1c983990e1a 0x1fbe0e984730722)) (q (w 0xa743f78c230965 0x11cc445885316fa 0x30c38780170002 0x88c06680cf018e) (w 0x2a1c11182cd04fa 0x222c46f8b4c853b 0x4066829d059a 0xa7613e82230e1e))) (q (q (w 0x1bec199826f06ad 0x26642fd808d0e1f 0x44458853011b 0xa7413e80171866) (w 0x22da14ec223059a 0xb3400088cb011a 0x9f41118017053a 0x1df432d8a50802f)) (q (w 0x18da046c2131412 0x4ac0fd42238c46 0x9bc13ec15303f7 0x9d4038429d869e) (w 0x9f40a7834f0836 0x1aaa038c1fb0656 0x2cc0b341fb8e02 0xf1c389895884fb)))) (q (q (q (w 0x177c50881f8878f 0x314220dc19915c2 0x3141e345fb809e 0x9bc19543c78196) (w 0x7ea355c35306b2 0x7ca0fdc67519f2 0x360a0dbc1b7009e 0x174c0fa47ef86ea)) (q (w 0x2f240ef4845837e 0x33c386898c83bf 0x214e24a848f018e 0xf12437c4450ae5) (w 0x16d44c144018802 0x17cc2f881a3037a 0x13c4408897090e7 0x17d445e85ef0d7a))) (q (q (w 0x138c5b784029117 0x26c44458afd131e 0x11cc349880d13f6 0x5c47b800111ba) (w 0x29dc4398c2c8807 0x9ec487800111ba 0x17cc2fa879904f2 0x100c349880d1016)) (q (w 0x2f22000c01708e6 0x5e1948bf504d2 0x131c27e82f917f5 0x225c56a88c28807) (w 0x27bc5d445f58302 0x207c2e447998f82 0x1dd2439c5d7103f 0x16623bac5dd0cd6)))))) (q (q (q (q (q (w 0x2cf2445c9811502 0x19bc368489990b6 0x216c38246d18502 0x2bfc5818b74916f) (w 0x235e0b7888c9197 0x46246ec703002d 0x216c5ed49599262 0x26366968b309307)) (q (w 0x260c341866f0552 0x5a4ccc0c30502 0x26644ac49af8df2 0x256600080c30bea) (w 0x1e8a4ccc52f152d 0x1ef451c84fd17da 0x216a4edc00f0faa 0xa040ba49dd8002))) (q (q (w 0x38ac0ca83d682eb 0x297c0dd82c5057e 0xc344ee817501b2 0x36614080011186) (w 0x36606c80df0da1 0x34aa0bac0011305 0x37445268b3107ae 0x1b4633786830502)) (q (w 0x276a4c1c2811319 0x40c48c8b7f0bae 0x19bc34186d10162 0x1a62058c0e902ea) (w 0x2c45a58cf90692 0x2c60ba866f0d06 0x260c382819518b5 0x1a0c05882c50306)))) (q (q (q (w 0x256414080d902ea 0x1dd451c8b0c8163 0x3664fd88f1092a 0x2c320bacca102d1) (w 0x23c424a86f713e6 0x2f143da84f113f6 0x287433584731336 0x23cc4f48c068da3)) (q (w 0x18ec2c38b048e0b 0x3643da49838b6e 0x11cc5f687c109e6 0x263644b89ae81b3) (w 0x291429780e90da1 0xccc3258651112a 0x3646a187048da3 0x17742f088f511d6))) (q (q (w 0x1be436889390bae 0x1a0c4c688550666 0x44ac80b111f6 0x3662eb8d648163) (w 0x1b4607b80fd14bd 0x1c61868a3d00e1 0x1c1622e84631061 0x20ee1098af91075)) (q (w 0x44acc8c31021 0x26be0788d54931b 0xd3c13782691075 0x1ed24edc30d0672) (w 0xa944cd81890ef6 0x276c44680df0a6e 0x25d446180e9061a 0x2dac5e249e98002))))) (q (q (q (q (w 0x3c44fcc53713df 0x13c44f489db111a 0x230c489898d12ea 0x2bca4edc0010162) (w 0x1b4408e40ef81de 0x159c48d803d13d3 0x1f1c4cd8af50002 0x252c1b98d010f6a)) (q (w 0x2876000897509fa 0x208c3d58c3f023d 0x18041a782ed0d8a 0x5cc424860d04ea) (w 0xce443584fd039e 0x2940418b308c1b 0x115c4248275069e 0x2cda51ec8c3088a))) (q (q (w 0x16c51e899d1692 0x11cc50e860d0c02 0x44ba886b09fa 0x35465e460d8672) (w 0x430680e90232 0x18346cf888c8c1b 0x21ac27e898d12ea 0x4489847313b6)) (q (w 0x31b452f460d8162 0x263608a80d5053e 0x276e57f845114c9 0x263406a804f14bd) (w 0x155c418498d8232 0x11cc27d8afe943b 0x1ca6394899289f7 0xf1a306c0010c1a)))) (q (q (q (w 0x37c6fe4a3d8ea6 0x2cc4368898c948f 0x36744468339069e 0x25d42788a4710d6) (w 0x2b84508847312b2 0x4306897f1186 0x3a41148cbc92b3 0x4306897f12b2)) (q (w 0x183400087288c1b 0x17641d78d108c1b 0x256607587ee8e53 0x341a4c6c0f70fa5) (w 0x18ec71b4a4781be 0x180457f88cb0f5a 0x1832532c4fd1197 0x2bc465b4a719896))) (q (q (w 0x29b45de88270b22 0x24242788aff0f5a 0x11cc48a8903161e 0x29f653885910162) (w 0x2a262eb86291a6d 0x29dc39189c901dd 0xe5c2ca87d7135a 0x13e4544896f0b12)) (q (w 0xdcc2398601170a 0x1624544896e81df 0x198c14187230426 0x20ac17682a904f2) (w 0x84a415c66f0eb6 0xaa4331828301de 0x20ac31f86b9061a 0x11cc38e80ab0fae)))))))) (q (q (q (q (q (q (w 0xdcc33780df0eb6 0x14dc43e40ab9a46 0x2a244cd83051076 0xdec4a285871832) (w 0x2ffc2478d8d0b2e 0x2dd459388230f56 0x1ed4278813b08e6 0x17ec43e40ef8ef6)) (q (w 0x266c14285370f46 0xdec1768c190552 0x2094249848f0d8a 0x165c3ef8bbd14da) (w 0x1dec3da80ef0c76 0x2ac4a084f11616 0x1d6c5238189032a 0x274239813b01be))) (q (q (w 0x1644306866f0162 0x218a055ca7d14e2 0x232a077c37314ca 0x1ae61b984f108e6) (w 0x3ba38ec5d71449 0x7e2077c4730d72 0x274411384570e9a 0x34dc544861f0426)) (q (w 0x1c8c2c489450bae 0x1d3617686c5103a 0x265c1f385ed0e25 0x1c7638e89449057) (w 0x1d34351882b9056 0x123c06580c506f2 0x26b453b87ab174a 0xa0c362881d1046)))) (q (q (q (w 0x2e3c15582ed04f2 0x13cc239875b054a 0x1d362c8866f1616 0x1c41dc6f90785) (w 0x1c72465c0d50f46 0x2dd44118bff1b1a 0xde4415471d89e6 0x2e9424780cb018a)) (q (w 0x1a8c2cb87df14da 0x1ed43f2871d0c76 0x232c3a681890ef6 0x21744a084f31616) (w 0x27423980ab01de 0x29c42c8860d0162 0x13c3de40ab94fa 0x1f0400a8c1881df))) (q (q (w 0x26a44d684950b32 0xf143c7878d13f6 0x562398589072e 0xa945c78a890609) (w 0x84c1418d448b33 0xe444c24305860a 0x6e42c3846f1116 0x6240ca83051512)) (q (w 0x544c485d70b32 0x27409d80df08a2 0x2a044a688c70cde 0x223a09dc9770b22) (w 0x5bc37c884b1836 0x21b427989db02e6 0x231c4a689770276 0x11cc5388a7d0156))))) (q (q (q (q (w 0x1872055c60d0162 0x1d6c41d413b882a 0xc16306866f01be 0x16ac2d382350275) (w 0x17743378da1171e 0xe5c4c1413b8332 0x21140fa890d0346 0x1f4c3d3804f14ee)) (q (w 0x13f409d80c3174a 0x215c2ee81990452 0x19bc23989031216 0x166633788cc846b) (w 0x27ec4d68a3d1749 0x1f1c3e285310a6a 0x13f423985751402 0x221437c88d88e3b))) (q (q (w 0xf1a3a6c17302de 0x26c45d286c10d46 0x1f1c1c9839913f6 0x11443a685750e3a) (w 0x219427e859912da 0x4ec17686591286 0x19bc23982a50556 0x1f1c3a68af48277)) (q (w 0x25b427e8ba513f6 0xf1e239894310ca 0x312c1e385dd1449 0x8d404e813b0186) (w 0x2c430680ab060a 0xe5c5aa8a248277 0x25b43a684510e3a 0x6644a188651896)))) (q (q (q (w 0x27418282350276 0x4ee055860d0162 0x17745bf86550e29 0x4ec4c0822901de) (w 0x35f2055c60d0156 0xe3c1f2413b8e1a 0x8d668883e90862 0x8d4182ce050779)) (q (w 0x195433f87151a22 0x2ac2f08a3900b6 0x183433784ad0916 0x22fc62e86c68157) (w 0xf142988958846b 0xe5c4ca89970f82 0x2aa1c7c4730ea6 0x2642055c60d19fa))) (q (q (w 0x16842d343c78c02 0x6b43dd45998b56 0x6ac2da439f873e 0x181c6fa45a18c46) (w 0x2c5c1c48d888b57 0x11cc47a891d0b12 0xe2658688f311d6 0xe24306c5d717e5)) (q (w 0x447d88f10c02 0x11441c7438991e6 0x447d85d711ea 0x34dc30f87508cab) (w 0x7e412f824b039a 0x2ea447a471583ea 0x7d438a81a3037e 0x154589891a8e2b)))))) (q (q (q (q (q (w 0x62438a471d807a 0x29dc00088fb1a46 0x1eb459f86551666 0x11cc57f87a7135a) (w 0x1c74058809d11ca 0x327a32ac0ab09e2 0x1eb45de86550b0e 0x11cc1c484f115fe)) (q (w 0x2ac58688f311d6 0x7d446781f68713 0x141c28b800c8cab 0x2ac1c488fc8e2b) (w 0x19ac2ee86948713 0x2ac47d83890d2b 0x300424743898002 0xef401c86548e3b))) (q (q (w 0xdb41f283e10862 0x12b447a85890e3a 0x447d85e108e6 0x18ec5c0474d91e6) (w 0x1d4e247871d14da 0x6243bd475b8c02 0x1a7431881f50ff2 0xdb41f283e1088a)) (q (w 0x1d3469b861f0eb6 0x13c423988f30c02 0x19ac00088fb0bc2 0x23c433e8a390c9a) (w 0x447d805b1c22 0xe261c480ab11fa 0x21d434ec3391129 0x23ec13b83888e9b)))) (q (q (q (w 0x3623ddc0010156 0x13cc1e046ff8dfe 0x114459c80150f1e 0x1bc406c88f5123a) (w 0x27423988eb161a 0xe2433480b111ca 0x1eec478800111f6 0x146200ac0ab11e6)) (q (w 0x447d80150bc2 0x146200ac0ab0712 0x447d80150bba 0x1ffa00ac0ab0712) (w 0xde43a9409d9996 0x18ac37740ab8c16 0x15142a788308163 0xf062af8a1c8713))) (q (q (w 0x166228cc4d30a49 0xdcc38e45998e5a 0x14bc29b874c8c17 0x1d4e1d480088e9b) (w 0x1eee28285150e65 0x2e243da89fb051d 0x16241b984730f82 0x358c07c87a0851f)) (q (w 0x3542415c0c30232 0x3284564483b86da 0x5ac65086ee908b 0x2116422816a9117) (w 0x2632447c1bd10e5 0x17844a248cb81fa 0x1e3c59c48cd8bae 0x236663b8e30919f))))) (q (q (q (q (w 0x24424accbd906cd 0x11cc1b98451072e 0x73612581cc9223 0x1eb44d68b3f071d) (w 0x1bec4ba424b8f4e 0x18da1c7c6f90002 0x18046c4498384be 0x26362ee8c12930b)) (q (w 0x21aa4edc3730eb5 0x230c17682f90b16 0x1b44446458b9326 0x422889e50a6e) (w 0x187c4e84a1d81d2 0x17644d18aa9088a 0x161c2c48391130e 0x20744d68723096e))) (q (q (w 0x165a4d1c60116ea 0x64c4118bff052a 0x1b120c9c60109e2 0x2ef441385970522) (w 0x64c24987ad14da 0x1d6c1b689a30c76 0x9ec27884730c02 0x64e000894b002a)) (q (w 0x132c1ef843d1061 0xdb41be85df00d6 0x294247897f014e 0x21244fd819304ea) (w 0x113c22487b5019e 0x2f144358171088a 0x367c46d89e51336 0x16c368888d0a6e)))) (q (q (q (w 0x24d42398a1d1296 0x2774489899309e2 0x400a838f01d2 0xccc3a78a5e852b) (w 0xdf634483f50512 0x229a1fac001052a 0x11cc22885f91c16 0xd92265c001126a)) (q (w 0x17fc0fa85a90062 0x177c14c86c50312 0x21ac13481de914f 0x229c17682f9069e) (w 0x16c0c9897f03bf 0x2cc05784cb1296 0x5ac0b384b70242 0x14c439089ad104e))) (q (q (w 0x1ec43d38a6d0a5e 0x4640618493178a 0x446184730672 0x2be00a827b09e2) (w 0x244c05789f91119 0xe3c4c984f107ea 0xf9a0c9c001052a 0x1a8c30389970ef2)) (q (w 0x1b04362898705a6 0xac44f8858b037a 0x209c3d389ad126a 0x464061849314da) (w 0x11cc4c984f1039e 0x5a7 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,1805979735667294212),(4,119860593524871),(6,119860593524883),(7,85771705958428),(10,761166616981053492),(11,1153022121263513757),(13,126033025614159698469126149),(25,1035941177416278159),(46,1843241),(49,3166850113202627131669033295454382120826470417),(51,1376296),(56,6678482552090996744340),(58,389300641935207681905832873525591345864708),(60,3189150858733424164177580376726053472253952017),(61,1135026966690889852),(68,67103426701360601070977159),(70,571995400838582716211607650463),(71,12101528030949210136644),(75,8818579617206003556502),(78,98965174403124),(85,4612140932572992127053),(86,1335350),(87,337588191152256458878726924584331629748246),(88,9224480044422792724655),(90,1030043492977260245744460906569),(91,1114133),(94,2040052),(95,116010960257179),(104,1477232909882040388),(108,1153058410180960425),(110,9002970490152766840979),(119,1135000024628928636),(133,100616656642183),(137,15975623494759893843988),(139,122060220301447),(145,1072080858955935917306779172883),(147,950370033166598281),(157,2150175607069896720337864199553028),(159,1153047960726446248),(165,16711950549),(166,136901949841576),(170,309515538814235019913793347604),(186,8818579617206003556506),(187,10939736117),(188,127008023060627),(189,1153060607928934588),(190,12282380438),(191,14430134455),(200,1135007169977983029),(201,636377351669667410113074995222),(206,98967590600869),(207,125355869667493),(208,125356406571173),(210,77380587606841230236229800),(215,262460819745340580137078677510),(216,262474118076930293647676858374),(217,111234678907652679683129385),(219,792729753027379335),(224,127005875388591),(227,2150187984958800258232302042628102),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981732978822),(232,14056914439506230026281),(233,67),(234,255046176864326375480163336233),(239,10491692507101125693095531777881178898364702432913441161141706372235542548),(240,119989023840511190087385094),(247,128104447385748),(253,1139534413400809641),(254,174826577117214),(255,140749770719391),(259,792726454290939941),(261,1135011022027219100),(262,1052281677784264068520481103889),(264,139104194715838),(265,102266259734690),(267,14021128846212858257453),(268,1657384041869451309),(269,7464233776522707283905759834374210),(270,6678387956155306254428),(271,77379665170522063165964316),(272,125906229543069),(273,1657381293090275375),(276,125906229469331),(280,8560320690527531335848),(282,77380587633871626778190044),(283,8744783632612264747156),(288,1612345298024652847),(290,202315508604967),(291,126037453485803870320500809),(292,126941269622481847775969294),(293,56660493510794993913620024518945292343),(300,1108016912255041711),(313,102266460979345),(315,16980582625),(318,8191210140077483270291),(319,11990861078954968186946),(327,302088503152122026567689216022),(330,636377351669667434853361705045),(334,544751048198735984964343668884),(338,103366241058964),(343,105016045510818),(347,1139534415078768836),(350,99516742271076),(351,104465886920854),(355,1107989974220185750),(361,2810231485532362611302495533622988048119275573),(364,999898081644691508),(365,4503239680035853999751134572609588),(368,139104933036257),(370,2150183035919168982243682177048642),(371,9076897086833086128283),(372,1711436586065240109),(382,57732960210173972947640468),(386,1035945575865442440),(387,140754200223925),(388,13490266262),(395,1711436584052219964),(396,1153060604975915181),(397,1153056756819443887),(398,107598198429891477224464425),(402,12818235422),(403,9150589481488167305336),(404,1153024870982164642),(405,105014904504479),(410,1612349146651205702),(413,1153024870982107281),(415,999899734335545494),(416,140748831080605),(429,9798991939),(434,108312768168070),(435,109412279795846),(436,116009349562502),(437,15234908294),(446,1116993324244451448),(447,11953940565911115702276),(452,1117016417612955768),(453,125358017413317),(454,125358554284229),(455,141293687332949),(463,31133049957874784706674695),(464,119989097627488584571437060),(465,12027736550504854511622),(467,1044962122311262409),(473,122060220784775),(475,963883583378350214),(476,1035941177416278150),(477,1004369243867258912),(478,1035945575865442438),(480,1117015316825890936),(481,140749636444322),(483,37782658546656799885934660),(491,105015642783906),(492,16980041890),(497,75264155684704446714396840),(499,15053020595190753755202),(501,112710814679174),(503,123615875086332472095555588),(504,113810326306950),(507,120407396073606),(508,936859235224002702),(509,119860593524899),(511,1008906380210077749),(512,12101482989454908506180),(513,37783433354946641343717405),(516,1139509673113059358),(521,1153060606586691772),(523,108313439240333),(525,8449514108801221148808),(526,16913375373),(531,1612345298024800335),(544,120960709206197),(566,123159329702032),(567,1044962120431952038),(580,981902380739747986),(582,140749300842653),(584,1967626492090101650069814245589012),(587,1612356293946564646),(590,125359158239381),(593,120960574849172),(597,9445872501804441968788),(608,122060220711062),(611,12544348966810663952413),(614,1711436585126060123),(615,123706400850077),(616,126941712488478997090025498),(622,118211661512887),(626,1531277205727518788),(637,31133566511758590756855830),(652,8265145769249046364316),(659,1135030266232471708),(662,14429708436),(671,16979927202),(672,262472003637517751443241058334),(675,1139534412930891924),(678,5192923331761572835453108523466949),(680,140754200477877),(700,138554371571901),(702,1126030763625996447),(703,1040432131183132807),(711,15436906723),(716,604184865318366881486663491748),(719,2040021),(720,1612345298024587311),(721,604185166369090540742127165588),(724,1062977070777794724),(725,309517956961044677848063229998),(727,846763051944411229),(729,139104060448981),(739,123159597981865),(741,140752992002223),(758,13209409044479287418887),(762,824248351939559476),(763,12617996332616565317651),(764,2150158273491421285300415744196626),(765,92919404068999),(766,9076843046387410583591),(773,32644723813301223768604745),(774,136904701649065),(775,122060220211335),(777,16980418733),(780,138554371768492),(781,130307430383788),(782,138554371571884),(786,1648378493358686254),(790,131407076245678),(794,1477220814515478536),(801,37782953658532082641051652),(803,12282282134),(810,8560316169883661680776),(842,16711983273),(846,137455665397919),(847,17181909224),(853,1153024870042583199),(860,4612140935321905438793),(870,1153060608667254972),(872,136350113390712),(873,9482725463602595774642),(875,9150233644883486449693),(880,810735354235633716),(881,1477220814515675153),(885,140753462083774),(886,74357719556396108056346774),(895,1139547611298848937),(898,9150598490336890331256),(899,8191210140077953040531),(900,1769950938648330244),(901,1481734860644696132),(902,1787965337157812228),(903,123707340464297),(904,1823994134176776196),(905,1842008532686258180),(906,1013431426018943123),(907,14352044320389790793794),(908,15385147558010427047996),(909,11400650838089163833364),(910,32644723813301223768604740),(911,1535796199658586172),(912,3547445),(913,1860053722890649650),(915,136904567349449),(916,69823878752916079658467463),(917,3547409),(918,124807187701924),(919,14499618272979467206722),(920,14429888659),(921,981897982156111924),(922,140750106206370),(923,19949268407121976427069444),(924,3350807),(925,3416349),(926,38365811920806453636391324482660539411576364630033),(927,3547421),(930,1135007169977983017),(931,3547423),(932,815244450481340432),(933,16979927094),(934,75567051015164296392532020),(935,104465886945415),(936,1657385142522028080),(937,981896882443313287),(938,255043456596755788029891960852),(939,73752924623199418436657316),(940,1612380482732572742),(941,4612140932572992127044),(942,12876304794493026664514),(943,14942340130748496445506),(944,1783483730447679532),(945,1819512527466643500),(946,1121517267924459668),(947,1121526065091354820),(948,1121518367436087446),(949,3121529),(950,936841640957542536),(952,1603338098971279396),(953,99515802632276),(954,136904567431337),(955,3547447),(957,15385147562959034818596),(958,1126026915335233695),(960,1026941673467609245),(961,3252549),(963,3252551),(964,14462706768234515324934),(965,8117535783463230546077),(968,3449161),(969,3121273),(970,3514697),(971,117110136520868),(972,31133566489237843035340822),(973,9798991979),(974,309517654471344368206515503124),(975,92368775725096),(976,125354124558436),(977,109960961769544),(978,116558031536212),(980,140753931976887),(981,3449173),(983,136351657132073),(985,2924887),(987,12282405023),(989,9335065932723052249140),(990,138548264091772),(991,140754200461544),(992,12618036865013211799574),(993,117657543163990),(998,3514721),(999,563016480049487932),(1001,100065357119542),(1002,126453636186214),(1004,140750240473255),(1005,1711436586065633340),(1006,77380329253315318612508831),(1009,1906761930002718150681697443897352),(1011,3449191),(1012,9445858993754741334194),(1014,2040040),(1015,2150158272886700121074969509773318),(1017,123155101302880),(1021,140752388079727),(1022,3022969),(1023,98965845491764),(1024,609136020496080754009288392838),(1025,15101313244),(1026,80274013601808),(1027,139103590326434),(1028,8486470663287281696936),(1031,1540298698834763798),(1032,123707206213794),(1036,13134568224770857803817),(1037,1026937825311236264),(1039,609136625549358436973267959942),(1040,9003038028203050729620),(1045,125356607307797),(1046,711654512695975969),(1048,1117012568181407864),(1049,3375225),(1052,981901280825409620),(1053,1044961018638082117),(1058,74357424408477183532851350),(1059,75566940523911518000242838),(1063,1031445275242807497),(1065,56494725384528362084999568864028565510),(1068,16980492471),(1069,136351724003448),(1076,139103321890992),(1079,1585381974309847072),(1081,5050929127632399317604550258770054),(1084,4612231007314922168349),(1085,86871217586206),(1093,75566940559948561356415126),(1095,5050929127632399317604551198318726),(1096,1153060607123661005),(1098,137455665397950),(1100,9150409318809092767864),(1102,40878466961410820634091620507504132230),(1104,123710025072775),(1105,1031427681311695017),(1109,1878069770868924493),(1111,9261364524271848161428),(1113,9187514494832574906515),(1115,9150693046685531471992),(1117,9445872512250003554485),(1119,77380587633871626778149068),(1120,77380587624847383616520312),(1122,9445872502903752286414),(1125,100066229674038),(1126,1121524411662123080),(1127,15348145979623324852294),(1128,8560194581487600410695),(1131,9150296695278269636637),(1132,67798660490775583349792275337153445954),(1133,29319919527919614859411478),(1134,9187491959240171733149),(1135,16980041782),(1140,15101313117),(1148,139103590645917),(1151,77380587534779238151790760),(1152,824256599887724694),(1160,31133566534276588893708308),(1164,16980582646),(1165,30528771538038851413549064),(1166,8486403092793753395252),(1167,1040453574143000726),(1168,983027757818548728225922727940),(1169,954849442665644116),(1170,1139545961628704990),(1171,981897982155915292),(1172,5192923331761572835450359744471250),(1173,122060220833975),(1174,118209782136967),(1175,1139514621653581852),(1176,100617394774068),(1177,544994933439070225),(1179,1477220814649892881),(1180,1153058410180968631),(1181,1130534910794539170),(1188,16980361399),(1196,9076694401208206770322),(1203,59847953106111429574983815),(1209,9076870063034956439702),(1213,9445859000900963131591),(1214,633901773749012336486412435614),(1217,202322018680912),(1218,37782658546659549268967444),(1222,136905708314793),(1224,32644723813294625893433412),(1226,12618036868861838114889),(1228,1126035159524434015),(1229,1540282755446382614),(1230,37782916796576829731733536),(1231,114860497212369227316109380),(1232,12819202210),(1234,1108003720128938134),(1235,15101296848),(1236,3416421),(1237,118211594543302),(1238,3383639),(1239,12618009843415648755743),(1240,3416445),(1241,3121505),(1242,131401304367238),(1243,140753462083795),(1244,1540282755446104086),(1245,1098994319703179412),(1246,1153060608667254997),(1247,1531274456680013844),(1248,122060220809366),(1249,14430126239),(1250,13208364209365737611302),(1251,255041945254959779763485720598),(1252,12617964806318856790047),(1253,10671521939),(1254,135802303979668),(1255,4612235516961729675312),(1256,4612235518062315143248),(1257,1843368),(1258,134702322122872),(1259,2892061),(1260,139104597278908),(1261,4612140932572992127049),(1263,1108016365116547231),(1264,87421510402190),(1265,16980345013),(1266,37782510954693660796125206),(1267,1544781406935744532),(1268,136350113267832),(1269,6641503453764181721118),(1270,17247993976),(1271,5534446611061212356630),(1272,100616455315606),(1273,140754200109225),(1274,9445552713788258058294),(1275,107606942186582415551791124),(1277,3416405),(1278,2892117),(1279,73753182891143743537709225),(1280,29319919527919614859722784),(1281,13490184327),(1282,1040449725517078678),(1283,1121513419298078868),(1284,1040433780048076967),(1285,1153060609204256956),(1286,999917328266346631),(1287,81919253839900),(1288,102266461036706),(1289,116561051746388),(1290,959379434061930644),(1291,544988887534665760),(1292,900801844728102964),(1293,1661888742552027174),(1294,74958972295820554690797641),(1295,12987512183940916576288),(1296,819737051435286580),(1297,1116974629257904180),(1298,16712007861),(1299,139104663568468),(1300,77380440032891391016607912),(1301,262470492037476332793191841836),(1302,140754200461527),(1303,139104663568436),(1304,140754200461495),(1305,1103491867922202676),(1306,1098981675319402643),(1307,1612349146651205670),(1309,968384434159239314),(1311,76170591772482038597779605),(1312,17181311135),(1313,37782658542159797328248864),(1314,104465887019158),(1315,12148048029),(1316,8560320698775009566884),(1317,86321730314376),(1318,1098977826827509908),(1319,12544348973408069525524),(1320,69823804902881143901438114),(1321,14295416979),(1322,1108007568553951415),(1323,633901773675207329297907171490),(1324,1098981675453816980),(1325,1044947826982305928),(1326,105015844151461),(1327,136349240836216),(1328,25692699261640218597556232),(1329,9445872510598185975981),(1331,855784546259771542),(1332,1026940575633997924),(1333,29319845709414273399390228),(1334,3514709),(1335,127554691555464),(1337,3449209),(1338,544989986912116756),(1339,3383655),(1340,2941285),(1341,29319919496391666742583325),(1343,14295474326),(1344,9298185943824139460677),(1345,7896021713497137275014),(1346,4612231007314922176541),(1347,2793593),(1348,1121523315976298665),(1349,12147990664),(1350,10134143006),(1351,703187724824897537175839735820),(1352,116558366670878),(1353,968374537145335958),(1354,118209782243382),(1356,1153056756819361936),(1357,140754468339869),(1359,74357940935342691024781490),(1360,64685205987628932890542096),(1361,118211795378312),(1362,106389051217826614903808017),(1363,13490110609),(1364,1071984270166999238),(1365,105014636109975),(1366,75566866777478066511241399),(1367,9126993941),(1369,136905574113481),(1370,1477288985042165830),(1371,3449175),(1372,29319919473868721810046984),(1373,29319845686892427106058248),(1374,29319919473868721944264712),(1375,1153060609338491102),(1376,262468981064678267941168398340),(1377,4464548962835825418262),(1378,76171329691790631067287748),(1381,1878069772278267964),(1382,1589839396126556220),(1383,37783433305410893599178784),(1384,125355601207437),(1385,1878069770868719652),(1386,1121496924677243028),(1387,2793801),(1388,1535771458297970756),(1389,76473561146694288360972484),(1391,1040457421293019305),(1392,125906632220841),(1393,1153045214430601417),(1395,5132058769975424581210929393451142),(1396,12544222866021097578525),(1397,1585320401322614801),(1398,140752589652175),(1399,563016480653590596),(1400,1026920778988101686),(1401,1540282755446382662),(1402,1585320401322975264),(1403,309514329740872988338164072470),(1404,138000387637410),(1405,1153018272503029917),(1406,120954601431092),(1407,12544240884268099321929),(1408,1153058409375260853),(1411,114860497212360430753120276),(1412,8191210155471250104470),(1413,1026930674592751688),(1414,8412616116498780954676),(1415,8412616117598292582454),(1416,1098981675453816996),(1418,140749770711190),(1419,32644723813290777401393160),(1420,1026919679476473908),(1421,1477234008990990344),(1422,1026930671908069381),(1423,104466222489745),(1424,9003042535651304448173),(1425,1477234008990990404),(1426,37783433282889047305846804),(1427,37783433354950489835978772),(1428,1711436585126035539),(1429,15200680126069894455316),(1430,114861087508179586625601596),(1431,14610298737421724516418),(1432,103915996954786),(1433,3481969),(1434,4058720595962860273696),(1435,3984933619668022067232),(1436,12101519022650443767878),(1437,309521886043794948981476966473),(1439,3481929),(1440,127005875314838),(1441,109960827248721),(1442,1121531005711491109),(1443,12752126013),(1447,1108016364915245215),(1448,1153060609338491070),(1449,6715317457704702353462),(1450,1121524411662123108),(1451,8117414156583860076691),(1452,29319919505397767626555414),(1453,75566940623001156706558099),(1454,309517654545099809957106393108),(1455,554659404659050865896937603208),(1457,9933226007),(1458,67707446857794294348103816),(1459,139102516822173),(1460,29319661241973535297241117),(1461,1228821),(1463,1531305793096949842),(1465,37783433305411991298629661),(1466,1711436586065633372),(1467,1108007568553975958),(1468,1544788004811014224),(1469,10066501641),(1470,13490266260),(1473,9003056068993060806820),(1475,1098996520874180756),(1477,4612235505416387600413),(1478,113260906135695),(1479,124806717800596),(1480,1612349146651058246),(1481,15237506057473788264470),(1482,1153025970359517329),(1483,12544348967910376710164),(1484,77380513720764852942020770),(1485,140750106149009),(1486,8781690634858913120422),(1487,4612231007313512865809),(1488,1116992771199508521),(1489,77681158607051135160295560),(1490,12544348966810663755796),(1491,2150128559605231334346751075393563),(1492,13208332683068834390054),(1493,140754200477909),(1494,136905708282069),(1495,1121523316177813670),(1496,8117414164280441471121),(1497,896305396691673222),(1498,136351656091689),(1499,954862087519248519),(1500,37782510954696409440813088),(1501,3121509),(1502,3481957),(1503,1108009218089869510),(1504,7707625167042179892444456842395668),(1505,15237474527328594370598),(1506,3468402264857574031380),(1508,103915527094429),(1509,1153058960070656095),(1510,1153058960070942879),(1511,9003074083391569952837),(1512,33249260460539738727956502),(1513,10671497351),(1514,16711983329),(1515,1603336998251765833),(1517,12282405014),(1518,5192920848324896149781944565596316),(1519,8560329705974398263431),(1520,117112082825397),(1521,4058770141607283261478),(1522,1914089222039158820),(1524,1013429776953188487),(1525,604181237950603219490953248902),(1526,31133234447846165530722324),(1527,1108007568553951367),(1528,117111142907997),(1529,16712007905),(1530,1153022121733275805),(1531,1153060607928934601),(1532,77380329325381708877758626),(1534,14429905044),(1535,3449189),(1537,3481959),(1538,309516142871316460353938964500),(1540,74357424264358147099336872),(1541,1612345298024783945),(1542,1121531009604485161),(1543,1026920782679015465),(1544,9445859000898815402159),(1546,140749770711185),(1547,16711999717),(1549,1153021021282099345),(1550,12617964804669589348371),(1551,9445872501801488810146),(1552,140753394696365),(1554,4464575988282216226838),(1555,619044377362102366685046128662),(1557,75564874335441879278280861),(1558,12282380454),(1559,14698602694),(1562,1368199),(1563,1121500773102297223),(1564,3407993),(1565,14429905059),(1566,140754267390135),(1567,841874186793267153695102640210),(1568,9076843046387410083975),(1569,1139534415078768788),(1570,16712106209),(1571,3506297),(1572,68916889132202542184505492),(1573,16711950517),(1574,15385147566807594008612),(1575,9297861653862831333392),(1576,87421107634311),(1577,140753528930479),(1578,139100905914530),(1579,118211795779765),(1583,1121500773102297238),(1584,134152566751389),(1585,1477234008990973960),(1586,1603372183831986244),(1587,881516073602648977986883854404),(1588,130307430383781),(1591,9076766473646993752159),(1592,140754200223957),(1593,1153060609338359998),(1594,1008906931979468896),(1596,1130538760830238870),(1597,13208364209366676987945),(1598,12986944728737324982289),(1599,544988887534764112),(1600,1116994974048518160),(1601,959376683940782227),(1602,8191210140077483237511),(1603,16980304031),(1604,7933032307332180639879),(1605,4464548965584940433439),(1606,77380587633871627382005948),(1607,118211594543305),(1608,127005875388585),(1609,139104731513022),(1610,202326045212752),(1611,1040455223679312073),(1612,24696938576),(1613,1035945575865442455),(1616,16040902799),(1617,208924121587772),(1620,1711436584052023325),(1621,1126030763626258622),(1622,1108007568822427783),(1623,139104597409980),(1624,1040453574143418569),(1625,1711436584051941421),(1626,1116979029250982008),(1627,114861087508179586625798212),(1628,1612345298024325127),(1629,1612345298225864751),(1632,12101455965657785245703),(1633,9445746379021689831572),(1634,1135029716073283614),(1635,1603340847884836932),(1636,13208364209364596613161),(1637,1204360),(1638,1135012121739755550),(1639,1004420926617862174),(1640,1008926177124515936),(1641,12101501004952929615880),(1642,968378385771700374),(1643,125908377215123),(1644,262470492037476332790507159556),(1645,9002898420463094104198),(1646,623995532539951397781544075412),(1647,123707340374173),(1648,8043748802220925706402),(1649,981902380337037398),(1650,31133566520765789206003734),(1651,13208332683068297371689),(1652,9003038045797384519828),(1653,12101501009351378804804),(1654,9076798001593164415123),(1655,1004420927825969182),(1656,117111478722729),(1657,1657393389127729200),(1658,9224480044422792798398),(1659,1008921229187940551),(1660,134153036538019),(1661,1130537659036631188),(1662,2072825),(1663,9297978721614351212598),(1665,15385147562959034818628),(1666,959366236432547868),(1668,9445687828371732676624),(1669,1153018273308360861),(1670,7859209291242790887558),(1671,32644576221334235246886944),(1672,8560316187477995470984),(1673,609136625549358428175966994566),(1674,1589821251701473300),(1675,70126110207823587592184006),(1676,77682560807326758433603762),(1677,1711471770639106140),(1678,29319919527918515347783700),(1679,131407076245695),(1681,4612140935321771122724),(1682,13134644785966536564809),(1683,3579082721602243395592),(1684,13490380935),(1686,1107986125593895081),(1687,139104731644094),(1688,2891897),(1689,544988887534764064),(1690,136905171460325),(1691,1121527164670107874),(1692,1076488417469587590),(1693,981886983952621719),(1694,1585320401457348681),(1695,1098995419684708530),(1696,959370086871089300),(1697,104465885880343),(1699,1153045214564835529),(1700,1035941177416278153),(1701,4464548966684317450269),(1702,544988887534608416),(1703,1657384043010195473),(1705,14429520007),(1707,13355892871),(1708,122060220317831),(1709,2039989),(1711,544988887400448032),(1712,544988887400390688),(1713,1212551),(1716,126034243378527479022518325),(1717,131407076384942),(1718,12618036868861838041110),(1719,1035923583082487959),(1720,16980287645),(1721,202322018680940),(1722,1153058410180960485),(1723,2040037),(1724,1603350193733673028),(1726,119687567288493311217205314),(1727,855787295776981137),(1730,15385327720139007500380),(1732,32644723813297375276466196),(1733,12544240884268099248148),(1734,1603340847884836900),(1735,13134644787066249322537),(1737,136904298971356),(1738,1108003719927611575),(1739,37782658542155949037494313),(1740,12986944727638752886815),(1741,1585320401456848913),(1742,29319845718422569682706454),(1743,29319845718422571293335581),(1744,1031427680908943508),(1745,14430150815),(1746,140752589611216),(1748,1031423831812767891),(1749,1040449725517054102),(1750,1648378493358686257),(1753,1477262046537498692),(1754,110512261218452),(1757,1031441426750709908),(1758,9335178530960543547549),(1759,14295670920),(1760,1108003719927685270),(1762,1585389670891225161),(1763,140754468937943),(1764,16980582615),(1766,1098995421161300116),(1767,544986138151632964),(1768,1121499673456427156),(1769,1612420065151172678),(1770,1013427027905642644),(1771,1153056760980685022),(1772,125356876300453),(1773,1108003719927357575),(1774,118208171507848),(1775,11342626951),(1776,9445859000901500125390),(1777,9445859002550767567054),(1778,137455665529022),(1779,1139527817807634633),(1780,1139528917520589001),(1781,13490110599),(1782,117108525678728),(1783,10067435560),(1785,1153060607123431586),(1787,8560329692229227577479),(1788,139103322226908),(1789,140754200338633),(1791,1031445275242733716),(1792,1031445275242733749),(1793,118209647952019),(1796,140751515803838),(1798,15101313232),(1801,16711950537),(1802,136904298971344),(1804,118210252169382),(1806,1108007568822427798),(1807,262460819671553603842240454660),(1808,54708505568571483967103049),(1809,12987070831177568526409),(1810,1108009217821393094),(1811,10067517575),(1812,122060220711071),(1813,135802303979684),(1814,1035941177416278183),(1815,2251609940426824538008949281472556),(1817,1044945627757707433),(1818,309515538777382077359308013641),(1821,54708505568571484302647369),(1822,1711436585125765173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c401e87ef0791 0x15ac08e85350a62 0xfd6000893508a2 0x1a8c386871311b1) (w 0x1d6c0558b7506f6 0x77a055c4f108e6 0x230c0b581670166 0xe0c46841df8186)) (q (w 0x14bc1e084b30ad6 0x2ac4bf85df03be 0x3cc1fa894b00b6 0xb4c489827b01d6) (w 0x26b459f87c7104e 0x1eb44fd8a6d0e42 0x30c24987b10f4e 0x24d423983390232))) (q (q (w 0xa540c9899309e2 0x2ae0008015071e 0x2234078837d1225 0xa5400081930156) (w 0x11445bc89948157 0x1fbc56c88528327 0x11cc29a85310962 0x2ae37c80aa83bf)) (q (w 0xa3c27d86b50b29 0x1ed44d4858906e6 0x2c22147c4730f82 0x5c4354295867a) (w 0x32442a7862c867b 0x2be41438c3d0dce 0x1a24199870f063e 0xa3400b83290416)))) (q (q (q (w 0x5d21c7c8c306fb 0x1f7437582df0d0a 0xce42a9826f1422 0x1ba20bac7351482) (w 0xd1e137834715f2 0xf402a86351091 0xc8415a81a303e6 0x1a142fc834706ae)) (q (w 0x2f144c3852f0a76 0x3c44e48bed0246 0xa640c48175111a 0x1ddc39089ad167e) (w 0x13f43d887a70f5a 0x82c17680cd098e 0x9ec267873510d6 0xa34239838f1226))) (q (q (w 0x2ac4c988c3126a 0xb4a091c001002a 0x29ec19e42d381fe 0x11cc169888d0a6e) (w 0x27f42b542d39186 0x3cc0ef833d8926 0x46405780c301d6 0x449a801508e6)) (q (w 0x2be50e845109e2 0x223429b80f113c9 0x11441698913015e 0x2ac4c9812312ea) (w 0x442057c001002a 0x1cd41058bb702ea 0x2df41c78ccb099e 0x12b424589750612))))) (q (q (q (q (w 0x252c02d88c3051a 0x115c0b98b688247 0x9d4180884910d6 0x230c52086ab1422) (w 0x2f2412b835682eb 0x212439a8275014a 0x2794435844508ae 0x223429b80f11b3e)) (q (w 0x13c4169891302ea 0x2bc4a5805b0246 0x230c055801508e6 0x20c2057c0011326) (w 0x1a0c44741238a8a 0x1774335893882eb 0xb4e2eb869e83bf 0xe3e07c81030f45))) (q (q (w 0x26120f4c1e90589 0xb164668b5506e6 0xfd66c48b7b162d 0x6f40ba8c410ca9) (w 0x175c06c864d0d06 0x19ac34b417583be 0x1e7438e44cb8bba 0xdcc30080cd09fa)) (q (w 0xca44a2886705da 0x25bc45c89f311ba 0x47432881e88653 0x7a63418bf30d32) (w 0x218a2c5c28f01d2 0x5522fcc8b1002e 0x162c2fc8155819a 0x7a22c5c58906e6)))) (q (q (q (w 0xe3e4f98941071e 0xefc2c581750651 0xa3423984ad071e 0x13f43ce82c48653) (w 0x133c1768867019a 0x22e45f986010e6a 0x1cd2162c47312de 0x3345ae438f9792)) (q (w 0x2a24300838f10c6 0x19341b9860d1162 0xb161b982c501b2 0xb1616288cd0d3d) (w 0x474061803d14c1 0xdcc1fa458b8232 0xe5c14780e90c02 0xa3e162858908e6))) (q (q (w 0x26b429780e91335 0x30c3eb8d930232 0x1c746c4859509c6 0x133a1fac58908e6) (w 0x358c42e87a30016 0x28aa2fcc0c3019a 0xa642d0853d031a 0x3c43908a77178a)) (q (w 0x1ec43d386a30d4a 0x131c27e840310fa 0x192c42e82ed179a 0x19f462284cf0e6a) (w 0xde413d858908e6 0x17e42c88b0b07ea 0x5405780ab13e6 0x27cc4fa8941114a)))))) (q (q (q (q (q (w 0x419482c5051e 0x74c05780ab002a 0xb1627889da851f 0x1c7a194c473051e) (w 0x13c457483f585f2 0x17e41a0885c8bf3 0x11cc4f988a51616 0x6d46b545f98b22)) (q (w 0x192c6168c3d0f52 0x35ac44a460d8ca2 0x9bc13489a11bca 0xa3c19485f88d57) (w 0xa3e05780ab002a 0x2192194c67f10e5 0x1ed44fd84c7002e 0x22144bc8537132a))) (q (q (w 0x27cc0ff894302ea 0xa3423984ad03be 0x17e64f9894283ff 0x21945aa80e91809) (w 0x20ac46e8bf303d2 0x77c4b688b50bf2 0x1ad65f9896c83d3 0x17e4387c5dd0d3d)) (q (w 0x13f43aa88848bf3 0x192c4328bcd019a 0x22d433e8c45099e 0x17745aa890b12da) (w 0x19ac3df41e983d2 0x542fc81e90d6a 0x7a614780af0156 0x9bc1348af90d55)))) (q (q (q (w 0xa34256817503fe 0x14dc263821e83ff 0x11cc0c9824b0a5e 0x87e22888b509e2) (w 0x221459989831481 0x21945748d9f0f5a 0x34dc544861f071e 0x2d544bc86970c9a)) (q (w 0x19f40ff890b043e 0x5423988b508a2 0xa3c1df84f103a6 0x1c3c05580af03d2) (w 0x2ac2fc80af0156 0x2d20f4c28f015e 0x175c4c485891ad2 0x2fcc62289811502))) (q (q (w 0x27cc4a684730eea 0x21b40668910816b 0x12b40ba8989002e 0x27cc4a688c7051a) (w 0x12420ffc0b512ee 0xd1c425852f02e6 0xa640c481f904ea 0x13cc06688c705da)) (q (w 0x175c32a81b90e6a 0x24446318989007a 0x7fc48a827b08a2 0x19f4146859106e6) (w 0x1c8406689f3129a 0x2ba43d68b3f0f62 0x25dc463834110da 0x132c4c08473016a))))) (q (q (q (q (w 0x2ac00a81e90cfa 0x1acc4f640ab815e 0x2d600080ab015f 0x20c20f4cb330c71) (w 0x14fa0ffc5050a2a 0x11141e2421f9186 0xa3e1db85cc8497 0xd1e4ba8bf71295)) (q (w 0x2aa1c7c2ed02ad 0x2522055c001043e 0x27cc4a2421f8a5e 0x17e61268a568923) (w 0x268235ac67f1231 0x1c4e374870f8c26 0x31ca38ec0471635 0x1c7e35386e7087e))) (q (q (w 0x1fba30dcc210c35 0x8ac4d0435d86ba 0xc5454d8a0b06a6 0x1d5612a862c8457) (w 0x84a3adc22d0339 0x134c4184775810e 0x315450589d90832 0x31cc108871f0c52)) (q (w 0x19c446186131342 0x1de646f89128c27 0x405588e10596 0x71452f479d99fa) (w 0x1e7460f88fa8f7f 0x33f400088c30156 0x1a14309479d8b22 0x44c3879d12fe)))) (q (q (q (w 0x5cc68e461399fa 0x44f686128f3b 0x11242b546138d66 0x1fbe16880668fbb) (w 0x20ae5378a1103ed 0x29ba425c6290421 0x21ce452885380b6 0x223e02d8a091055)) (q (w 0x33f430980011315 0x229e38783528c27 0x262c05582cb11c1 0x2366127862c91a3) (w 0x1a241a8871f1a5e 0x16c446889130666 0x23ec40381a491a3 0x262c05588d1145e))) (q (q (w 0x27b467e86131186 0x2c520d2c0010d66 0xf64489461381fe 0x262c05588e10596) (w 0x69418788fb1186 0x19403141a599fa 0x40d24065828a 0x6961ec87ae828b)) (q (w 0x315418989a11095 0x3400487a287b3 0x16660cc85989097 0x1ca2468c38315b5) (w 0x18b45a8405380a6 0x184429086c68e53 0x24e6498811c9223 0x1ca24a2c40f117d))))))) (q (q (q (q (q (q (w 0x251436347298e3e 0x26063108e2e928b 0xd0c07f80970af9 0x48e0918580812f) (w 0x260e0a980fd1969 0x22c043825b051d 0x96e0708922810f 0x232a147c68105c1)) (q (w 0x19ac6ba42e181fe 0x248e37d8bcc9197 0x2b02488c6711221 0x19b4514498586c2) (w 0x1cde0e98736932f 0x223a46fc2b111bd 0x19ec5f5488f8bb2 0x71e1af81c69347))) (q (q (w 0xb924eec6fb1985 0x1404442e586c6 0x8ae37a822a8113 0xe7a1b1c5ef0b55) (w 0x19e42cc439f81e6 0x16ae2f889808b33 0x1e2043c253010d 0x153434f407982da)) (q (w 0x1b1c32b84a1082a 0x19a45d586530a22 0xc3c0fd454d8dfa 0x7561b981d483f7) (w 0x222172c5f305c9 0x1bd41e1408987e6 0x12561b984948bdf 0x33622f8c4310b85)))) (q (q (q (w 0x8d2226c44d008a 0x1b222f9c6a90a0a 0x197c164461b8c36 0x11341e446fd8ca6) (w 0x3234505444d878a 0x27961a2816a9303 0x59a099c13305d5 0x12741ee412d825a)) (q (w 0x2bb4091449d823e 0x27d62a78d468247 0x252c1a3812303fe 0x2c2091c9750de6) (w 0x2262058c55f068a 0x7fe4618281149a 0x16342e786271a6d 0x1bce0d489c6868f))) (q (q (w 0x23aa44cc0cd10ad 0x24da4e3c85d019a 0xebc1b34937967e 0x1b8607e86e0875f) (w 0x27624fcc3330e3d 0x19cc4ec49fd87b2 0x216042816a9417 0x145628285151071)) (q (w 0x28762c685d11491 0x17e61a985f906b1 0x28a6284851b1061 0x19743548de71061) (w 0x6f4346889c945f 0x11e45eb8b2e913b 0x2d5a490c4b51242 0x91412440db81b6))))) (q (q (q (q (w 0x2400683649473 0x12ca51ec38707f6 0xdfa1afc35f06c2 0xfb42b043618f0a) (w 0x11e425a456187d2 0x17de23d85f694af 0x282530c0d70fe5 0x1fc04f4a6580fa)) (q (w 0x29be34489f880ff 0x22fa4cbc9970d3d 0xccc2b0897d0a12 0x1a9c33986891292) (w 0x23044fc87ae917f 0x230c146868507b2 0x142423f84a09293 0xccc6a1497d8ce6))) (q (q (w 0x29c60ca82a693f3 0x199a53dc8c31be5 0x6140c383fb08fe 0x2a26165806694fb) (w 0xa9432f8c690d91 0x2a5e0d48ba88d93 0x2a6e284851b19a1 0xfec0068369056d)) (q (w 0x37e42a288a1147a 0x22862d986110a22 0xfec00483650941 0x17cc32e80d71122) (w 0x19cc11a84ab0b0a 0x12c03f42358a22 0x1444576407f87ee 0x269c45089448957)))) (q (q (q (w 0x17ce35385110ce6 0x8d62888aed0469 0xda254ec27506ad 0x184c62a4ab187f6) (w 0xc3c3d78897117e 0x1a4425687ef00ce 0x19cc353861a9583 0x282e5608a0b0a36)) (q (w 0x692497c30f125d 0x1a44167830f015a 0x35cc1aa41a580ce 0x2b44534ac18c3e) (w 0x282c0d28067059e 0x229e67c8896834b 0x19cc07186c91a7d 0x69637a81a48d93))) (q (q (w 0x19745b34a0b8ac6 0x147c07082371b7a 0x1d742804237862a 0x8de11b88648a03) (w 0xfbe1af85f707dd 0x17de310839d0669 0xf723aec47b096d 0x940e347538ea6)) (q (w 0x128a012c4b3096a 0x16dc0d941c781c2 0x1c2431c87f103ae 0xf140228041080e) (w 0x190423d84af1636 0x9d40f941b38a6a 0x229422b805b100a 0x2c00381810306)))))) (q (q (q (q (q (w 0xb8408e41d78a7e 0x240c0b7805b10ee 0xe4c4904ac790ae 0x2b262e384089243) (w 0x177c1f24ad98ac6 0x2bf256dc38500b6 0xe4c2b5850109c6 0x12e42288bd708f2)) (q (w 0x5bc0788237096a 0x35340e981450d66 0x26b440689a9059a 0x1a4c40a87cd1016) (w 0x1d2c50582cd15b2 0xfcc5af42379416 0x1ffc09c802f0a03 0x4541a780b905c6))) (q (q (w 0x147c0a9805504ea 0x24bc6d08855106a 0x5640b78171141e 0x5141df84090ac6) (w 0x282c2b182cd0b8e 0x147e3a58a0a8813 0x8de11b8d4d0812 0x282a204c5c711d5)) (q (w 0x1f342b9823703ae 0x21d20ebc693102a 0x283c3ff816f01fa 0x2df408e8ccb01c6) (w 0x158c166840900b6 0x1d2e452853e8813 0x34a4007816f10f5 0x332c07082e1158e)))) (q (q (q (w 0x1d2c02d8b7d023a 0x51411b81d70812 0x3ac1d041d79416 0xf14009837e846f) (w 0x1e0c6be42e18796 0x8dc3ae437f85c2 0xddc1b88d7d0e1a 0x26b41cb85ed078a)) (q (w 0x20543ca880b14ee 0x1c2423d8c1c8743 0xf2c00980490e4a 0x74c1cb85ed078a) (w 0x158c1668ac88093 0x147c0eb85371416 0x102633088d083af 0xf8228fc5df1491))) (q (q (w 0x16c66b8385075e 0x379a1d7ca1d0302 0x10c41de80090812 0x16c56d897d07c2) (w 0x6921dec3850ce6 0x12ac4504409846a 0x69438081a50812 0x8d63808234834b)) (q (w 0x75c458853f0349 0x69425585f2834b 0x248425c41a58dea 0xac434f87ae83af) (w 0x184c394440980ce 0x244c3448333117e 0x12b405784090d3e 0x8d611a85e7034a))))) (q (q (q (q (w 0x265c11a81a514f5 0x146c47f4235846a 0x8d2204c30f0d92 0x23ea11ac1a5015e) (w 0x238411a84091292 0x6940574409834a 0x283c08f40af8812 0x8d435a80ae8813)) (q (w 0x184021801a815f 0x6e0c783770192 0x2812030c3731a05 0x41c5ed40c9820e) (w 0x8d62288c98831f 0x5f42f6c6510179 0x184e71682be8be7 0x1e6a35ac47d097d))) (q (q (w 0xafc26e82891bb6 0x41c347833302fa 0x5aa364c965121e 0x193c25f470d887a) (w 0x1d2e29c85708e4b 0x12ca118c2310941 0x109621384250c82 0x30aa3aec6010c65)) (q (w 0x1f62450c6530cb2 0x14146fc425184a2 0x1f665f783b88a0b 0x22fe0c281870ccd) (w 0x23ba2a1c5430a09 0x289a468c8ed028a 0x1e9247fc969028a 0x22a2490c1a5028a)))) (q (q (q (w 0x25964568949828a 0x351a4bec373198d 0x1a3c6ca4a0b8a92 0x338c0a28838943b) (w 0x12fc33085cc9073 0x1a1c4924a498d16 0x15262a48583086a 0x249621880090771)) (q (w 0x29ee4e982090a7d 0x226c44b82cd1185 0x371c46f817b18aa 0x14fa0bdc1fb0e02) (w 0x150c53d817b07f6 0x1924392417b93a6 0x1c042a4817a8a87 0x152613481f282f7))) (q (q (w 0x283a329c65318f1 0x1c9647b88ef002a 0x11cc4be87b31329 0x20d402b88ea8f67) (w 0x20bc07b880494f7 0x3dc3d1482f80ae 0x4646b1882f10fa 0x143c250482f823e)) (q (w 0x4240604ac7947a 0x3a564c4850512 0x13c427b87a50f16 0x514482478b89c6) (w 0x19443f44ad9920e 0x1a0c37c86990c96 0xb743f44add8fda 0xd4c113821315f2)))))))) (q (q (q (q (q (q (q (w 0xb7619985cb06ae 0x1b042e5c6a306c5 0x172a572c4f71952 0x286c3a845cb8d4a) (w 0x379421f87549437 0x5f415f865f112a 0x9440e54afd8666 0x33944a986f903be)) (q (w 0x40c0748add12aa 0x41c4a785370346 0x9462f980ff10fe 0x27cc3d482590395) (w 0x2b7434186f9017a 0x24f42f982b90206 0x79c604425184a2 0x25443818bf306ae))) (q (q (w 0x1a0c15d82b904a2 0x30b2128c5f315ba 0x9ca15cca310ca2 0x94415c42bb850e) (w 0x2f241a942518df2 0x175c58081748573 0x17ce6928a2a82eb 0x7d45088ae10bc5)) (q (w 0x155439947a983e6 0x6944684a318ab2 0xa3c4b248d191de 0x60c5ce428f8a9a) (w 0x2a543e9454d830e 0x19f4378872892cb 0xe5c2288b588de3 0xca42eb8852952b)))) (q (q (q (w 0x214e0c38183000e 0x2c0e23e8673117d 0x18c41e2883b1169 0x20ee0c0845100c2) (w 0x10021c5ca3d0715 0x18bc1704401880a 0x1a9c581462f8c02 0x160420683fa9607)) (q (w 0x1ab453e4b058b06 0x16b451e838714fb 0x138c3624b098bfe 0x6143cb4b138946) (w 0x164c5894b158302 0x1a1c581459386da 0x120e24183fa9607 0x1a1c21e84430dd9))) (q (q (w 0x31c0f046ed82d6 0x156e2ad86ec83c3 0x190423a82411455 0x1e82120c8bd113e) (w 0x35dc46146ed86e6 0x2c5e1668a5e9627 0x21ca59ec2f9001d 0x22d2439c3bf0bc2)) (q (w 0x19f437c891b0996 0x22c401e84f108a2 0x83c0c18bf31056 0x21cc3d18145118e) (w 0x22c2415c00b000e 0x14bc22284510b06 0x18041b987b31322 0x177405a87a10b12))))) (q (q (q (q (w 0x21cc3d183971056 0x231c45e80070016 0x12fa415ca89028a 0x1f1c1c8856b0a5e) (w 0xdcc03084511322 0x193c3d085890c02 0x13c437c8a2d0996 0x1e8c3408919118e)) (q (w 0x246e005800710e6 0xf402a86351009 0x26124c8c0070016 0x18d427c8043007e) (w 0x30c40284950932 0x26440f9811f04ea 0x25f43ef879514da 0x132c3d0860106e6))) (q (q (w 0x1e8c48d88b10e06 0x22f40c1818110e6 0x1f0c3408919118e 0x2a24003800b1056) (w 0x10e2cf87a4807f 0x2c5c003800b007e 0x2afa01fc0070016 0x10c41dc482b8dea)) (q (w 0xfec26b86e49237 0x11641fd49918c5a 0x16042c185030a1e 0x2b8e2878ae29693) (w 0x2d242a7854507f6 0xfc05643fb8df6 0x150c630852a807f 0x1604206891b185e)))) (q (q (q (w 0x1c37d854b0b06 0x2d260c281810f2e 0x124c5a5c2ed0f9d 0x30c4fd88a7169b) (w 0x22d415e880d0cf2 0x22c42788e3b0d26 0x1e5c45483bf1692 0x231c0c28181112e)) (q (w 0x2d263e78492857b 0xaac45380c31699 0x2d3644b8181030a 0x1e8427882a10439) (w 0x22a4003800b0cf2 0xa860c281810f2e 0x3b417d82410569 0x19143e78ca9035a))) (q (q (w 0xdec249800f130a 0xa9463380c301be 0x1e8443d88ab0542 0x2d3432786791386) (w 0x27ec4d489b114ee 0x205c406880b0eee 0x1f4c45e84f10d26 0x43e188c71876)) (q (w 0xfc44b87971152 0x1c00581850302 0x906206899081db 0x152c2c18a0b0b02) (w 0x229407688b10df6 0x16c41048687057a 0x1e5c45480010f86 0x6140c0803f112e)))))) (q (q (q (q (q (w 0x229a076c0070016 0xa8644b830f0cea 0xa840768d5b1185 0x15aa01fc03f112e) (w 0x21ec2c48539084e 0x193c33c89c30f42 0x27ec53b87cd169a 0x1a4c406880b102a)) (q (w 0x22a427880010f86 0x225c1508797118e 0x2c01f8181030a 0xce443840ed800e) (w 0xdee29785391926 0x3b605682cd01d9 0x19bc213c2cb0ffd 0x230c43980bd0f3e))) (q (q (w 0x2c45280ad01da 0x14e42b540ed800e 0x29043e6887b1157 0x286c664825f0fd6) (w 0x111c003800b0c42 0x6a4076803f072a 0x2eac45484f1015a 0xc723f5c6f90cfa)) (q (w 0x231a18ecce714f2 0x28b445687eb028a 0xfc18e88b50cd6 0x2eac45480ad01da) (w 0x302a18ec6f90cfa 0xdcc1e2878d14ee 0x224c26587a10b12 0x1be45d588a9063a)))) (q (q (q (w 0x111c003800b0cfa 0x2c5c01f80ed072a 0xc7605680070016 0x16c415e80011159) (w 0xaf43f588c2857b 0x22a415088c701da 0x60418e88970f2e 0x544564395830a)) (q (w 0x225c45e86f9060e 0x1fac15e8a5e8fd7 0x1e5c45483951126 0x2c18e88970542) (w 0x3b40c08007030a 0x152c3d988ac81db 0x22a46f186010a5e 0x2f54325866d0f42))) (q (q (w 0x16c4003800b188a 0xa3c463803f0842 0xa3e07688b10e06 0xa3c452887313a5) (w 0x160a147c0ed1162 0x1a1c2a585810482 0xfec45480010f86 0x16c410488a50df6)) (q (w 0x3b4458803f0842 0x1c005828f14be 0x152c6178b048483 0xc7616687fe857b) (w 0x22b400087a50f2e 0x61405686fb057a 0x297c07688b10302 0xefc1dc800b051e))))) (q (q (q (q (w 0x1c01f84210482 0x1bec6d2403f8b62 0x61c0c08b8281db 0x7a2120c5a70c3a) (w 0x120c57341e98c02 0x1c00585cd0762 0x16b2147c1870306 0x2bc4a442bd992a)) (q (w 0xe5601f87d4815f 0x1c5d78347076d 0x2c1ca83478306 0xec625683bf000e) (w 0x61c0c082030481 0x1bfc1a380ae8483 0x24840a28a271186 0x2be25680070016))) (q (q (w 0x6143cb8a890ffd 0xfee00580070302 0x22a4241c4f11c69 0xd1c42987a107f6) (w 0x12b422880070016 0xfc45c80af118e 0xc721a3c3bf015a 0xfee003800b0f02)) (q (w 0x1e941fd85c70639 0xfee003800b0002 0xfec37fc2210639 0x15ac27184f710a2) (w 0x297c34988150f9a 0x22e405788c7068e 0x1c0c2800b007e 0x2b422883bf0ac6)))) (q (q (q (w 0x138c220831c868f 0x1a4c40a87cd0ad6 0x1f0c3d280ad08a2 0xfee003800b068e) (w 0x18441c88ab50b59 0x231c47c88508f67 0x1fae27184f109e6 0x1a4c40a87cd0ad6)) (q (w 0xc72429c45107f6 0x214418a89d90cea 0x203403084f3118e 0x20543e6856b09c6) (w 0x2c42987a10d26 0xfec22880ad000e 0xfee2e78394863b 0x120a429c31d1625))) (q (q (w 0x34542b5448388a2 0x231c241804290e7 0x1a0442987a11232 0xd1c3e1831d1186) (w 0x2dd218ec0070016 0x1bbc39786a109ea 0x189419c86850fe2 0x14dc1d088711172)) (q (w 0x14bc05688bd113e 0x187c40689b1099a 0x18c411f831d085a 0x11444098b330c72) (w 0x315c44b43478c02 0xdb41b88a2b1c7a 0x1a1c25f8391078a 0x8fc1a387c308fa))))))) (q (q (q (q (q (q (w 0x18e43188217085a 0x26c43ca8b33099a 0x203440a88131352 0x18042cf8a5f0d26) (w 0x227c003800b0f42 0xc742978451117a 0x34141564347918e 0x13d45158e3d112e)) (q (w 0x1afc35e82ed09ee 0x227c0c08007030a 0xe4425f42ad917a 0x17fc2d6836d078a) (w 0x19dc29781870302 0x1c00587c308fa 0x1afc10c82ac86e3 0x1a8418e845106e2))) (q (q (w 0x2c3e1847d117e 0x1e541a38677000e 0x1a4c4098b33102a 0x28f415e4219918e) (w 0x61c0c08421085a 0x368c43842ad8cee 0x2ccc15682190a66 0x22fc35686931026)) (q (w 0x2c3e1868708fa 0xc741a38677000e 0x8fc318421988a2 0x2ccc10c83710c72) (w 0x1a4c40a88130f2a 0x1f0c343831d08a2 0x1dac1a380070016 0x2c6bb8a5f0d26)))) (q (q (q (w 0xeda10cc347000e 0x14bc1df80070e1a 0xab629b8871095a 0x189c2ff8a3d0b59) (w 0x2c2431842bd8c62 0x5ac2e684430c3e 0x61c0c18181055a 0x21c433b852f08a2)) (q (w 0xfb453e42ad8a6e 0x187c15e437187e6 0xaf633b81870302 0x10423d81b30275) (w 0xe441e584b7008a 0x3a41b882bd0b9a 0x22e42e9879f055a 0x60c003800b007e))) (q (q (w 0x114445e889f030e 0xce41a386770482 0x26b418e853710e2 0x20543ca880b14ee) (w 0x86434988131666 0x10434283948083 0x230a020c0070016 0x1c005804107f6)) (q (w 0x1061a386770482 0x4ee003800b0729 0x21c446183390de1 0x22b429b81a5015e) (w 0xefc02082091606 0x7cc4494041863a 0xf3412f803d03b6 0x18043c787f90c72))))) (q (q (q (q (w 0x60c0c080611a46 0x104454837308a2 0x2bc67e88c6815f 0x2be003800b0f42) (w 0x11dc5eb801119b1 0x22f444f8aff1b16 0x20344fd84e51352 0x2ce4010831d01a2)) (q (w 0x1a4c40a8795079a 0x1e841b980af14be 0x10445480070016 0xfc1d141b388a2) (w 0x6cc2778b2f0f0e 0x2ce406883cd0042 0x20544fd879509ca 0x297c0008693101a))) (q (q (w 0x2c3d08373015e 0x114445e889f000e 0x2be02088a9063a 0x6ce2e687b3051d) (w 0x2bc02087eb1151 0x60c0c081b283b7 0x187c1ca8671030e 0x1644228889f0436)) (q (w 0x1c00587c3015e 0xfc3c44183918e 0x8423b80110e12 0xdbc1e2848f0932) (w 0x76c000889f0306 0x1e5440689fb08a2 0x1a4c4098b33102a 0x21c2008c0411152)))) (q (q (q (w 0x42010c533190e 0x1f0c463802106f6 0x2c02088a90002 0xe52008c31d000e) (w 0x43e180110d16 0x10445480070016 0x5bc37f88508023 0x357c00381850016)) (q (w 0xdbc303899e8307 0x22f444f85408367 0x27ec4d881b30002 0x1322104c693101a) (w 0x1bbc69c8219951a 0x16b4120c64b0c9e 0x20ec1b685ff0672 0x10b421480d10c62))) (q (q (w 0x11441df81870302 0x1f0c057831d0a5e 0x20543ca880d0002 0x22a434988131666) (w 0x1c0058a5f0082 0x9042d440d190e2 0x17fc1b683390b5a 0x34410484cd09ca)) (q (w 0x44343818310e2 0x1f0c40689fb1362 0x2c52f80010d26 0xefc0c38181000e) (w 0xc7429780ad08a2 0x76c05780411152 0x297a008c0af1aee 0x1c00583b10002)))))) (q (q (q (q (q (w 0x34605780411152 0x22f444f84cd0a81 0x16b4327821883b7 0x1a1c0c181db0bfe) (w 0x14bc0c3818109e2 0x26c406887c3015e 0xf341b7836d101a 0x1e541e584290722)) (q (w 0x1044548693102a 0x2c52f8011015a 0x2b618e8451000e 0x86c30f854d0729) (w 0x10a405688c70042 0xf341e5836f0722 0x205440987951666 0x114444f8a5f0d26))) (q (q (w 0x164402088a9063a 0x3443e18011015e 0x2bc6bb80070016 0x862ea87ec8023) (w 0x1ffa020c03f1172 0xb3c4b240ad8fde 0x1e5c45480010f86 0x223c3cf87ef112e)) (q (w 0x2c101803f1172 0x83c0c08007030a 0x2294003800b14be 0x18ec5f240af8022) (w 0x60e14682a081a3 0x444528041015d 0x4402e88b08023 0x2fcc2eb88b88083)))) (q (q (q (w 0x22c40208893007e 0x144c25140418022 0xa345438b4c815f 0x22a427e804114be) (w 0x231c0058007001e 0xeac71241858306 0x2bfa0c3c64f0c92 0x22e40c387a30f9e)) (q (w 0x1b1441187ab007e 0x61433c87a10c02 0x4445888a909fa 0x297c0c188c7001e) (w 0xbb4003800b0082 0x2c543d24185962a 0x2c0208a5f0002 0x1bb43d141db800e))) (q (q (w 0x61c33c84fd0932 0x22e445388a90186 0x27ec01f8b15054a 0x22c40c08693101a) (w 0x231c007828d0022 0x76c3e181850306 0x1c005804114be 0x440c08a468023)) (q (w 0x440bb87fe8023 0x1c005804114be 0x10741c786be8017 0x157426440118bfe) (w 0x5de27486c08083 0x12fc1ee852f10dd 0x61630386bc8307 0xd620c3c4f90365))))) (q (q (q (q (w 0x12820d9c35314ba 0x36543e941db8cf6 0x1a1c1b48367059a 0x1e2c3de42038016) (w 0x82622885ef0ad6 0x1a1c1b483670989 0x14bc104420f8016 0xfc41f5854b19a2)) (q (w 0x82600583f706ca 0x2a2c0c1816f001d 0x1e7c104884b00b6 0x83c08387d3059e) (w 0xd9c1b282030ffe 0x157443d868706d2 0xfdc1f8854b19a2 0x60e698800b07d6))) (q (q (w 0x2a244f984830f45 0x1ffc3d081070fa6 0x1ef43d2866b098a 0x33f46388a2d060e) (w 0x33440c188310df2 0xda41b3852f0a96 0x2c1f583f707e2 0xda41b384bf0d0e)) (q (w 0x31c20c1c6870016 0x96c49342038df2 0x197c16142098946 0x83e33e8333187a) (w 0xd5c10cc93b06a5 0x2dac24a421b8dd6 0x1f7c16e8a6d0222 0x2c0e788190bce)))) (q (q (q (w 0x192c4918bf317aa 0xdcc1df867d188a 0x176c3358ac48483 0x2c9c06887ac851f) (w 0x99c31c40d18926 0x47c02b880508ae 0x1dec3fc80d10186 0x13c43d086010316)) (q (w 0x20e423987bd051e 0x338c1b2836b0f4a 0xfc402e8cd10306 0x167c00583f707d6) (w 0x3441688a5e81a3 0xfac1f883f71096 0x19dc25040d18016 0x139c29a8a2a851f))) (q (q (w 0x357c2b9823f09ea 0x16aa156c6310c72 0x18c40c686a309fe 0x363471e87db0d8a) (w 0x204c4d489b11666 0xaf617c8601101a 0x1a4a161c6fb0c19 0x11142ec87d5057a)) (q (w 0x71c1ee83e1001e 0x19cc52f87bd00b6 0xa3c3d084a10cda 0xda41b3836506b6) (w 0xfac1f883f71096 0xa3e068879f0016 0xfdc425849f16f9 0x1e7c00583eb07e2))))))))) (q (q (q (q (q (q (q (q (w 0x11aa15ec28f01a2 0xc761ed83e100b2 0x178452f8921147d 0x338c1b38365063a) (w 0xfc41fb884b0306 0x3443cf800b07d6 0xccc3fd431d851e 0x1f4c4128b330c62)) (q (w 0x297c30082cd0d8a 0x15ec2ef85e10f42 0xf741f084450aee 0x1ef400782f900b6) (w 0x129c18e82b70a26 0x212c1b4836706ca 0xa3c27180d10f3e 0xfdc1f583f1057a))) (q (q (w 0xce458f428f8016 0x60c0008ce2856f 0x2c1f583f107ee 0x38ca147c28f0f4a) (w 0x1e7c14788310bc2 0x212c1b3836501a2 0x2c1f583f107ee 0x13dc68284a881a3)) (q (w 0x1e92147c67b09c6 0xaf63cd801517c2 0xc761b4836517c1 0x43d280d10ffe) (w 0xfac1f8818319c6 0x20c21a3c00b07ee 0xfc41fb8347017a 0x1e921a3c00b07d6)))) (q (q (q (w 0x19bc33d8a5f0002 0xfc40c18ce3068e 0x1ffc00583f707d6 0xa3415e40d181a2) (w 0x60c671836506d2 0x2c1fb83eb07e2 0xc76005831c857b 0x64c29b87b710f5)) (q (w 0x338c068847309e2 0xfdc1f583f10306 0x311466843478016 0x1e943ea834706e3) (w 0x60c18e88390f7a 0x2c1f883eb07ee 0x1d9c53443478cde 0x67a1bdc5ff0c02))) (q (q (w 0x187c56a8a4d1a6a 0x114459389d10186 0xe3e140866f09e2 0xdec1c78c4b19a1) (w 0xa0433386a1068e 0xda41b2836b0d06 0x1e9423982bd0cde 0x20e43de80d119c6)) (q (w 0xfac1fb8183063a 0x249a1a3c00b07e2 0xe3e27184fd0f02 0x173c3d084731676) (w 0xd9c1b5867f1a26 0x1ef41bd82bd068e 0xc743d283651072 0xfac1f8818319c6))))) (q (q (q (q (w 0xe56068800b07ee 0x1f7c536838f091d 0xdcc1ca863b0b2a 0xdec68985cf0f42) (w 0xd9c1b2836b0cfe 0x3446718473057a 0xfdc0c188390f7a 0x1e9400583f107d6)) (q (w 0xdc21c7c347063a 0x20e43de866f09e2 0xfac0c1831d0f4a 0xe5600583f707e2) (w 0x3ac1ae870b0899 0x1baa075c47301e6 0x2f44190861f0df2 0x14d429880eb0de6))) (q (q (w 0xd6c3cd81930a5e 0x1f4c1cb81a908e6 0x1f5415e879f068e 0x338c18e87a5071e) (w 0xfc41f580d10306 0xdc41ca800b07ee 0xfdc1f583f10cde 0xc7621382bd8016)) (q (w 0x47407381f115f5 0x1e7c05a869f0232 0x1e6c078887b063a 0x60c671848b057a) (w 0xfdc1f583f101d2 0x55400741f18016 0x1e8446e83730b12 0x1ffc3cd80b503be)))) (q (q (q (w 0x338c0a287bd057a 0xfdc1f583f10306 0x16b20efc0d10016 0x274a0cec19d0c3a) (w 0x33440f887d303be 0x2c1fb83eb07e2 0xd0c37e857c83bf 0x8043e9862d0396)) (q (w 0x17743cf819d01d6 0x1e6c1b5866b158a 0x3a415e836506b6 0x14d429783970b62) (w 0x64c29b887b0a62 0x3440a287bd09e2 0xfc40c18ce308e6 0x77c00583f707d6))) (q (q (w 0xdcc2c483c681d7 0x77c22880eb0f42 0x5143de80d1072e 0xfac1f8818319c6) (w 0x233a075c00b07ee 0x2cb20efc45100c2 0x26c424a859b052e 0x7c61b989fb1352)) (q (w 0x1f7c5b58a6d0929 0x290214bc3731032 0x187c43d863304be 0x175c3e985c301e2) (w 0xa5c3cf80b502ea 0x1e6c1b581f10ff2 0xaf43ff83bf06ce 0x19fc07480d108e6)))))) (q (q (q (q (q (w 0x1ef407587d506f6 0xfac0c18ce3028a 0x2c1fb836507e2 0x19ac2e78ac4852f) (w 0x3ac3ea829714d2 0x338c0a2836506d6 0xfdc1f583f10306 0x8943ab40eb8016)) (q (w 0x2c37c8d0a844b 0x131c49382250402 0x6743e087b513f6 0x2b142e785dd0faa) (w 0x11cc1b2836b0cd6 0x1ef406882bd0ffe 0xfc40c18ce3028a 0x3ac00583f707d6))) (q (q (w 0x33443818240833b 0x6743d086011b2e 0x338c23981450f7a 0xfdc1f583f10306) (w 0x34415e87ff0016 0x12d41908bca844b 0x68c325827b056a 0x5d419480d90fa6)) (q (w 0x19fc112879f016a 0x1dbc3da87c10faa 0x6743d0860103e2 0x51423987bd01d6) (w 0x60c671879b06d6 0x2c1fb83eb07e2 0xaf43ff80d1077e 0x6f42f540438086)))) (q (q (q (w 0x82206cc5cd0b86 0x1ffa075c4e309da 0x12845f08513167a 0x1144298856a82eb) (w 0x19dc0ba8cd1033b 0x3ac5ba86c114d2 0x1e941b483650d46 0x1f3440689b10002)) (q (w 0x24843de8693102a 0xfac1f8818319c6 0x10c52f800b07ee 0x66c05640eb81a2) (w 0xd8c35782390426 0x1a1413c82d70cce 0xb943ea87230ba6 0x1e0c1708397095e))) (q (q (w 0x35f433b8ac50b5a 0x29a42ff86070a6a 0x2dd436086bd0ad6 0xd941ad879b06d6) (w 0x202c00087a506d2 0x1f343ca880d1362 0x24843de8693102a 0xfac1f8818319c6)) (q (w 0x10c52f800b07ee 0x2b6068845101d6 0x12e41bb82370fa5 0x15941c98ceb01b2) (w 0xab43b08a2b0faa 0x38f430f823f0b56 0x1e8430086310c72 0x96c25486490cee))))) (q (q (q (q (w 0x13dc3ff892705d2 0x2b427184f5051e 0xd6c3cd836b08a2 0xefc1b4836706ca) (w 0x20344d880010f4a 0x1f343ca880b135a 0x1a4c4098b33102a 0x60c67189210f7a)) (q (w 0x2c1fb83eb07e2 0x3ac068804314be 0x3c17c87da815b 0x128c33b80e10f42) (w 0x1a4c40689b10942 0x2f843ff89210f7a 0x297c00087a506d2 0xfc40c18ce30086))) (q (q (w 0x2c1b283f707d6 0x144c59e86c081d7 0x2f843ff80eb09c6 0xda41b280ad19a2) (w 0x20344d880010f4a 0x338c49087bd0d26 0xfdc1f583f10306 0x2b60218a5f0016)) (q (w 0xa643f780c303dd 0x19dc56285ad0312 0x1b142ff860114d2 0xd941b5800f05f2) (w 0x205c39080010f4a 0x1ef4349880d1362 0xfc40c18ce31242 0x297c00583f707d6)))) (q (q (q (w 0x3ae056863f0086 0xe5c3f785d30fa9 0x19dc562878305c2 0x18043038a691afa) (w 0xd6c3cd836b0d8a 0x26c400087a506ca 0x11442b58795101a 0x1ef434988150f9a)) (q (w 0x338c0218a5f1242 0xfdc1f583f10306 0xd3a0bac0d10016 0x18e412f81ef8672) (w 0x21ec0ba82ed0d6e 0x1f34228856b0a6e 0x1a4c4098b33102a 0x24843de80ad01a2))) (q (q (w 0x60c671804314be 0x2c1fb83eb07e2 0x2b40578cd0815b 0x1e941b280eb04b6) (w 0x338c0218a5f0002 0xfdc1f583f10306 0x2f843ff40ad8016 0x1e941b48365015a)) (q (w 0x338c0218a5f0002 0xfdc1f583f10306 0x1e945f880ad8016 0x338c0218a5f0002) (w 0xfdc1f583f10306 0x11a2057c00b06ca 0x33444d386fb153a 0x1fbc3e984f70666))))))) (q (q (q (q (q (q (w 0x2bc07082cd001e 0x2b427181db0ffe 0x24843de80010f4a 0x3441df804314be) (w 0xfac1b4818319c6 0x2c1fb836507e2 0x2b631e84b6801f 0x11cc2478ad7011d)) (q (w 0x3ae23083de815f 0x5d631e863b0c15 0xa045ed80351859 0x7c60ba86bc8307) (w 0x1f0a104c0d50f85 0x3502112c0f90206 0x13f4710424181c6 0x9e602787c284b7))) (q (q (w 0x9262da87e70491 0x117c5f4800d0085 0x160457685850a8a 0x13453240438dee) (w 0x18fc3228b24809b 0x15d2147c71b0532 0x27a14bc44b09ea 0x2f22156c0a7086e)) (q (w 0x14dc54a42bd84da 0x14d42238b5885af 0xba631f87da85cb 0x37218ec47d140d) (w 0x1ac409940dd8cf6 0x4e626c81388267 0x1b1206ec48101b9 0xa62194c2fb0c12)))) (q (q (q (w 0x2ef4390882505d2 0xba63008d8d0fc2 0x15e21a1c50b0949 0x3ec2624347861e) (w 0xfa41f9852886b7 0x10cc206873286d7 0xe1c6ea437189a6 0x118c22e873286ef)) (q (w 0xe3e2a188ee86f7 0x23b21cac37b0b09 0xe8647b8bab002a 0x1fa402387e311c9) (w 0x23ac2f38b0d088a 0x1614476864b0ca2 0x35dc5d680bd0086 0x19f437b83a11192))) (q (q (w 0x1bdc5f98395106a 0xbb45cd439591de 0x5d453688270d86 0x1804239889715fe) (w 0x17400a88c88743 0x23bc1ca850f11da 0x152c2a788750e66 0x14bc47b85530a8a)) (q (w 0x11a21d1cd93072b 0x225421a8d1f0baa 0x19f4622864b0dca 0xe542c1840d0d3e) (w 0x16f41c743b18746 0x31146f186e50742 0x23b46bb88f30cfa 0xdec26b845d0d3e))))) (q (q (q (q (w 0x160c1d8846511d6 0x23f41ca83a309c6 0x1ffa0a5c14b04ee 0x52a13bc10501f6) (w 0x2df4475414b8e06 0xe5667e88fc871f 0x1ffa1d0c70f0e3d 0x23b2084c10f0212)) (q (w 0x52c47884830b3e 0x19f437c84cb11e6 0x2fbc69c43a3872a 0x192c32785430dca) (w 0x544778a2d0d3e 0xe8c29783bf11ee 0x167c476867d0df2 0x14bc24143a391f6))) (q (q (w 0x19b437288f311da 0xe5433e864b0cd6 0x5d40ec89ce8763 0x180422884f11a46) (w 0x1be41d880bc878f 0x35f21d8c14b11e2 0x64c1b78375046e 0x247423980af17a2)) (q (w 0x28b447a88ef0352 0xf1c479866b1aea 0x239c5d588ed09e2 0x114446483bf11ee) (w 0x16fc6b743cd872a 0x197c34b8c2d04b2 0x19f461e820f0c96 0x314c31643df8df2)))) (q (q (q (w 0x225c34b82dd087e 0xfb619986f90cfa 0x19b447983c711d9 0x23941ef83ed0cd6) (w 0x1be41d8861f079a 0x52c47883950cfa 0x52e47d83a31192 0x215427884730f39)) (q (w 0x34406b80d311da 0x46453d80510186 0x21d2068c8eb023a 0xe8e507816f0dc2) (w 0xec627884731a39 0x9cc0368a7b014d 0x20d4373832d1342 0x1d7422284570c3e))) (q (q (w 0x2ccc6c681d90c72 0x225c411882517fe 0x1b646486010c96 0x16ac37382151341) (w 0x23641a843c78c3e 0x7643bd43cd8dce 0x31ec0d487e517c6 0xf1c1e6833311ca)) (q (w 0x1b1435186a505da 0x28c41fe806d16ea 0x323c47a8de30b12 0x180446485d509e2) (w 0x1a7c476864b0c9e 0x80c51688f313e6 0x19f444b88e70e4e 0x23ac70988f10df2)))))) (q (q (q (q (q (w 0x2e6c41a406d872a 0x236c42a81710622 0x21d447280f11b3e 0x225c19c89a10666) (w 0x74468d83cc878f 0x1b9c374861f087e 0x11cc00a88c9078e 0x23cc476860109e2)) (q (w 0x192c335866d0e9a 0xe5437c867d11ee 0x384c47880bd11ea 0x52c03688ef11d6) (w 0x175434f406d91f6 0x52c475806d03a3 0x15aa036c8fb0df2 0x5bc42a414b959a))) (q (q (w 0x2fd415e833a878f 0x19dc5638732857b 0xed413b84c48677 0x27021e6c68b0ffe) (w 0x32b41dc43df9462 0x294c3ff43ed985e 0x13041e9891a87ef 0x14a21e9c005123e)) (q (w 0x1b840b281310252 0xdc404d804b0ffe 0x9dc1e943fb881a 0x21d40368c8b11de) (w 0x225c02583fb0ffe 0x23c41b884e3088a 0xfee0bd88d087a7 0xdc421882770981)))) (q (q (q (w 0x26c08e441d91a2 0x21d441a810102ca 0x11146af816f02e6 0x1364468837109c6) (w 0x1034399850d10aa 0x26e20e87bb11e2 0x1cca20ec68f14a9 0x5aa213c459192e)) (q (w 0x10fe43a83390dc2 0x10dc22c88f11916 0x103427184450e66 0x110e1b88cb111de) (w 0xe8c3188dbb1631 0xce437781670c3e 0x21d44098b330d0a 0x23c46af8c8b0d26))) (q (q (w 0x11fc28184d709b2 0x122c65888ef0886 0x23f41b884e3088a 0x135425f44438136) (w 0x1a2c21383ab0a46 0x110c476800111de 0x109e04d840d06e2 0x23bc34582771c39)) (q (w 0x1ccc28188ed0002 0x17ca221c40d06e2 0x1a8c352826304ca 0x18045ba86390c76) (w 0x2ccc40689b11352 0x174c55442659026 0x239c13288f30b1a 0x10d4210844511ee))))) (q (q (q (q (w 0x1a4c22e88350862 0x23f4271844313a6 0x99621388eb0136 0x5260a486e102c9) (w 0x277c0a48273013d 0x225c64588750d0a 0x10d447884e3088a 0xdac23683d3086e)) (q (w 0x1034213826508ce 0x1ad20a4c09b06e2 0x148c0a488ef0d16 0x9942338cf707e6) (w 0x109c04d840d06e2 0x135413b83de8293 0x596206889719c2 0x103422c8c2f0e65))) (q (q (w 0x116c399426582ca 0x357c0b88835185e 0x40443a826511e2 0x138c22281650982) (w 0x45a0b2c40d06e2 0x141c617891b176e 0x5240b283710a06 0x9964db89aa822f)) (q (w 0x45c3998925086a 0x59420683710af6 0x11f44d541178292 0x119c67b83f30a46) (w 0x26c0b2840d022e 0x322c21b843e822f 0x144c28588f10e66 0x10341b884e3088a)))) (q (q (q (w 0x45c477800111da 0x21d426b809682cb 0x138c2b18c8b0a52 0x140c704873287a7) (w 0xccc1e988f10af6 0x26c2068371088a 0x23bc00088ed0292 0x1cd21e9c165022e)) (q (w 0x3c446487c11696 0xce41e58875008e 0x382441a88eb123a 0x140c399837b08b2) (w 0x138c22288970af6 0x23bc00088ed081a 0x1e5440589ad022e 0x26c47e8693102a))) (q (q (w 0x59a0a4c14911ea 0x136443a83390dc2 0x52447885291916 0x11140b283d311ca) (w 0x23bc206837109c6 0x99204dc09b022e 0x24e208bc4350862 0x26c036414980ae)) (q (w 0x5965438b488137 0x1312132c4571549 0x1a1c1d043718d0e 0xe86080811c86f7) (w 0xf4e37a86870e25 0x352a213c6630181 0x110e42a843f82de 0x1acc1ca83fb11f5)))))))) (q (q (q (q (q (w 0xdee37a837a87f7 0x37a4488844311d9 0xf4c43a852f1462 0x225c37a86a7190e) (w 0x23ec1fd88f111a2 0xf72221c6b3072a 0x49c08e446180a2 0x23ec4688485112e)) (q (w 0x234413b86b3072a 0x123e359839511f6 0x23442478c8f0e65 0x1256359839511f6) (w 0xe5447d8c2f11a1 0x28c46f0449f8d66 0x234424f83ab0d0e 0x23ec24a86a907e6))) (q (q (w 0x15ba24ac6b3072a 0x138c29083c7878e 0x14bc18986170d9a 0x2d4446288751342) (w 0xcd430f8687190e 0x202c40a8a770f9a 0xe441d588f50d26 0xfa422188f3112e)) (q (w 0x23ec1fd88f111a2 0x231219ac6b3072a 0xe5447d88d10a5e 0x16c2f2449f8d66) (w 0x1b3420783db07ba 0x215449785210826 0xcd41f4849f087e 0x12546f488ed0886)))) (q (q (q (w 0x23ec1fd88f111a2 0x21d21edc6b3072a 0x23ec46883db190e 0x28121edc6b3072a) (w 0x234424783db0202 0x110e359839511f6 0x185c4d08ac11a5d 0x215429086cd0bfe)) (q (w 0x110c43a843f07b2 0xf6c34584bf0a5e 0x225c34988131666 0x23446f488ed091e) (w 0xe5447d83fb11e2 0x1bd424a83350d66 0xe5606b87fe866b 0x2df2039c23300e5))) (q (q (w 0x174c5ef43db941e 0x14fc47e43fb8b1a 0x225c349880d00c2 0xfec479806d11d6) (w 0x18647b801511de 0x47408f82770e49 0xebc475443f809e 0x5447e8b9f11da)) (q (w 0xfec41a88ef11a2 0x23dc0fb865504ea 0x10fc61a804f00da 0x23445cf88fc87f7) (w 0x1423e83cc8887 0x20341038c4c800b 0x1a4c30084f704ea 0x234422188fd106a))))) (q (q (q (q (w 0x23ac03088ed000a 0xfec2e985d911e6 0x10fc61a804f00da 0x1b434885e2800b) (w 0x1d3c4724061877e 0x65c22880491342 0x9d40fb81f300c2 0x73c44b8443106a)) (q (w 0x26b421f8c35009e 0x20543ca880b14ee 0x23bc00288f50d26 0x366443a400580da) (w 0x2df408e86e10746 0x20543e6800511d6 0x5447e84f70d26 0x13c47b88ef11a2))) (q (q (w 0x1602002c06d087e 0x23ca030c5830136 0x18f423887db0676 0x202c4d889ad096a) (w 0x15142a78693101a 0x1cd417680610a5e 0x23b408e80e90df6 0x1400a88fd11e2)) (q (w 0x23dc6a988ef11a2 0x16027806d112e 0xb6204dc3b51b55 0x136c67042078a5e) (w 0x9dc1ad8b770182 0x19242518381112e 0xcee23e84a50ca2 0x11f41d6810506e1)))) (q (q (q (w 0x1bec030435b91d6 0x23221b8c54b00c3 0x14741e343a38f5e 0x1f344e083df0a5e) (w 0x138c23e8693102a 0x12b413b89ea878f 0xf1e13b83c70916 0xd6c3ff80d70676)) (q (w 0xdb455c433b91d6 0x5c41e386490942 0x20d4262852f08a6 0x11f4025802d0c1e) (w 0x2af219dc33b007a 0x131426183910a5e 0xcee19d83f686b7 0x27ac19d837111e1))) (q (w 0xe2a19dc48b095a 0xc746e684d3079e 0xb43ff80d70eca 0x1a043b484c51b82) (w 0x11f419d88fb0cda 0xc7613b811d04ee 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,1805979735667294212),(2,98967389003828),(4,119860593524871),(5,163),(6,119860593524883),(7,1196166),(8,940910600928272299739285790842),(10,761166616981053492),(11,1153022121263513757),(13,126034243265919892595023877),(16,16711999689),(18,56826647007791321735487001621160362056),(25,1035941177416278159),(31,1335399),(32,9076766473646993825942),(33,136904298954953),(36,59489890207579233004888689874076762128),(38,7674750845609181282439),(41,8523422699330576130183),(46,1843241),(48,123709957767220),(49,3166850113202627131669033295454382120826470417),(50,3166850113202627106908418604445470220431294481),(51,1376296),(54,12080578612),(56,6678482552090996744340),(57,112162870886541),(58,389300641935207681905832873525591345864708),(60,389300641935232441916208542080267184160785),(61,1135026966690889852),(63,66195182666033898108100748),(66,8191286718314182787217),(67,609136323133382041685091147919),(68,999912927401312391),(70,571995400838582716211607650463),(71,12101528030949210136644),(75,1126026365579485343),(77,1040449725516660871),(78,98965174403124),(85,1116985623434682453),(86,1540298698364862486),(87,31133234447846166000902212),(88,1126035160665809055),(90,1157518020081016917),(91,1114133),(94,2040052),(95,116010960257179),(100,1040449725517078711),(104,445703753473095366831864610868),(108,5030646720144552362011631673721015),(109,8117526762517597233299),(110,117111143178387),(117,70125261608051102956265608),(118,15101255888),(119,1135000024628928636),(132,968374537279430708),(133,100616656642183),(137,15975623494759893843988),(139,1153043564827648207),(145,1139547053220429896),(147,950370033166598281),(150,8191340761509711290518),(153,8080529691580627828895),(156,995397782834733202),(157,1884323),(159,1153047960726446248),(162,16979255381),(164,905324142496194612),(165,37783433305411993916276796),(166,136901949841576),(170,37782658546659548329320477),(178,4612231004565539356692),(186,4538385486423817625673),(187,14020088513048997437500),(188,127008023060627),(189,16980386007),(190,12282380438),(191,14430134455),(193,12282404999),(194,1711436586065559629),(195,14021056788617746817097),(199,14429905077),(200,1135007169977983029),(201,31133418946815949248544841),(206,12986944727639021772873),(207,125355869667493),(208,125356406571173),(210,139102516093015),(215,262460819745340580137078677510),(216,262474118076930293647676858374),(217,140750106345637),(219,792729753027379335),(224,127005875388591),(227,120960574849181),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981732978822),(232,140754200355017),(233,67),(234,31133566511758590756855849),(235,59157582658987022389330030969271533572),(237,990909030104334517),(239,4612140935321771122758),(240,14647097636781151133702),(244,1914098567887847472),(247,12617908383),(248,114852565035852490252918857),(253,139103321890985),(254,174826577117214),(255,9150684039486477860984),(257,16711868629),(259,810716109023395892),(260,963869836059918422),(261,1135011022027219100),(262,1052281677784264068520481103889),(263,1153058408704172182),(264,139104194715838),(265,102266259734690),(267,14021128846212858257453),(268,9445863500650152075426),(269,1153059508215857314),(270,6678387956155306254428),(271,16980041823),(272,125906229543069),(273,1657381293090275375),(274,117660026331222),(276,125906229469331),(277,139104596803741),(280,604184865318402917431044898984),(282,202317320953929),(283,14647106643980540108804),(288,117110606307506),(290,202315508604967),(291,126037453485803870320500809),(292,272377942098479825194458595342),(293,1477295581642145860),(296,136903426236500),(300,1108016912255041711),(301,54708505568571483497242653),(306,12986944728738600034321),(313,102266460979345),(315,118209580818484),(316,963863238788849750),(318,8191210140077483270291),(319,11990861078954968186946),(327,37782326446705681499455508),(330,999901932285042838),(331,12987070831176427577376),(334,544751048198735984964343668884),(336,16979877940),(338,103366241058964),(342,932341889620869256),(343,105016045510818),(347,103365435711633),(348,1153025969889755293),(349,824257149979082897),(350,1153022120793710737),(351,104465886920854),(353,1103508367643959465),(354,4612140935321771196489),(355,1107989974220185750),(361,140754200354985),(363,31133418915280302805082134),(364,999898081644691508),(365,4503239680035853999751134572609588),(366,1153049613215129762),(368,812186592452325406393152118854),(370,29319661214948090383171606),(371,9076897086833086128283),(372,37782732347132897147518996),(382,57732960210173972947640468),(386,1035945575865442440),(387,140754200223925),(388,13490266262),(395,1711436584052219964),(396,1153060604975915181),(397,1153056756819443887),(398,118211795648564),(402,12818235422),(403,9150589481488167305336),(404,1711436584051908637),(405,105014904504479),(410,139101711269940),(414,29319919527918515348176916),(415,999899734335545494),(416,140748831080605),(417,9002997513400737833108),(419,130305819648181),(429,4990005140189343627692524196593672),(430,262470492295739760873408970758),(431,188022797295683),(432,14315123807345938309124),(433,37782953658532082238308398),(434,108312768168070),(435,109412279795846),(436,116009349562502),(437,1135030266232430748),(440,123709488005172),(443,1031448024021835924),(445,1139536614236217506),(446,77380550627759949610238005),(447,3657466508899914249398273591088798048700645442),(452,1117016417612955768),(454,125358554284229),(455,810740851591938100),(458,959365686676734004),(463,3800421137435886804999),(464,14429708424),(465,1116992775226982452),(467,1044962122311262409),(471,8560329707623531749545),(472,37782510954693660795731988),(473,122060220784775),(475,963883583378350214),(476,1035941177416278150),(477,1004369243867258912),(478,626467786062473783474191409321),(480,1117015316825890936),(481,140749636444322),(489,9335178527112857051298),(491,105015642783906),(492,139103724609698),(493,905316439471587356),(497,75264155684704446714396840),(499,15053020595190753755202),(501,112710814679174),(502,74357424408493128867758280),(503,123625283051928447866822660),(504,113810326306950),(506,12581242467603137863709),(508,936859235224002702),(511,1008906380210077749),(512,1477231810236194886),(513,37783433354946641343717405),(516,74772428259356),(521,1153060606586691772),(523,108313439240333),(525,8449514108801221148808),(526,122060220809399),(530,108211478892374324280942662),(531,8375767650058347118739),(544,120960709206197),(550,446468079496825419239521376290528559251462),(560,936859236700815495),(566,123159329702032),(567,1044962120431952038),(577,4612140935322375200841),(580,981902380739747986),(582,140749300842653),(584,9445854488501685108808),(587,1612356293946564646),(590,8412710707491904209032),(593,120960574849172),(597,1153060607929000143),(608,122060220711062),(611,12544348966810663952413),(613,1153058410315161769),(615,123706400850077),(616,126941712488478997090025498),(622,118211661512887),(637,31133566511758590756855830),(640,554663333667964613441755398280),(642,139103322226907),(650,9335065932723455115348),(652,8265145769249046364316),(655,8449626716386238996644),(659,1135030266232471708),(662,14429708436),(671,16979927202),(673,134705074331846),(675,1139534412930891924),(676,788222854663798920),(680,140754200477877),(685,968387732090118294),(688,1008928926440464542),(702,1126030763625996447),(703,1040432131183132807),(709,5534406073166068236356),(711,15436906723),(713,940898810617582739228304310309),(716,70126147101307335890870441),(719,2040021),(720,1612345298024587311),(721,604185166369090540742127165588),(725,33551491928950896100589612),(727,846763051944411229),(729,139104060448981),(739,123159597981865),(741,4612240021110173220910),(758,2039987),(760,74357719601440902302277839),(762,824248351939559476),(763,1612345298226176079),(764,9445872510600199241890),(765,92919404068999),(766,9076843046387410583591),(775,122060220211335),(777,69520835587228885514117270),(780,138554371768492),(781,77380587633871626778017980),(782,138554371571884),(790,131407076245678),(791,6653432572926158456982218486628401),(794,1477220814515478536),(801,37782953658532082641051652),(803,12282282134),(809,138003139313814),(842,16711983273),(846,137455665397919),(847,17181909224),(853,9224493559617707909282),(858,1108007568553976006),(860,4612140935321905438793),(868,7181353014),(870,1153060608667254972),(872,136350113390712),(873,9482725463602595774642),(875,9150233644883486449693),(880,98966718046260),(881,1477220814515675153),(885,140753462083774),(894,1130507972356915350),(898,9150598490336890331256),(899,8191210140077953040531),(902,8191286723264065560726),(903,139103590408354),(904,1823994134176776196),(906,1013431426018943123),(907,14352044320389790793794),(908,15385147558010427047996),(910,12101501001654193168401),(911,1153060609338237118),(912,3547445),(916,9445872511700381974702),(917,3547409),(918,124807187701924),(920,14429888659),(921,981897982156111924),(922,140750106206370),(923,1992383480595044417540),(924,3350807),(925,3416349),(926,38365811920806453636391324482660539411576364630033),(927,3547421),(930,1135007169977983017),(931,3547423),(932,815244450481340432),(933,106389051208812818512216095),(936,1657385142522028080),(937,65894131933376791251583111),(938,131407076245671),(940,1612380482732572742),(941,103915929796773),(943,14942340130748496445506),(945,1819512527466643500),(950,936841640957542536),(952,1603338098971279396),(953,99515802632276),(954,6862963503626974257287),(955,3547447),(956,139104864895030),(958,1126026915335233695),(960,1026941673467609245),(961,3252549),(968,3449161),(969,3121273),(970,3514697),(971,117110136520868),(972,31133566489237843035340822),(980,5030607094576655003351121006968968),(981,3449173),(983,136351657132073),(987,12282405023),(990,138548264091772),(991,9150625492690382504056),(992,12618036865013211799574),(998,3514721),(999,563016480049487932),(1001,100065357119542),(1004,609136020754357694537387278535),(1005,1711436586065633340),(1006,1585320401457348687),(1011,3449191),(1015,11275280437),(1017,123155101302880),(1022,3022969),(1023,98965845491764),(1024,609136020496080754009288392838),(1025,15101313244),(1027,139103590326434),(1028,8486470663287281696936),(1031,1540298698834763798),(1032,123707206213794),(1037,1026937825311236264),(1039,609136625549358436973267959942),(1040,9003038028203050729620),(1045,139104731644126),(1046,711654512695975969),(1047,81368692539408),(1048,1117012568181407864),(1049,3375225),(1052,9335034403677772824780),(1058,74357424408477183532851350),(1059,75566940523911518000242838),(1061,981897982156275784),(1063,1031445275242807497),(1068,16980492471),(1069,136351724003448),(1076,139103321890992),(1081,29319919527918515213860884),(1084,4612231007314922168349),(1093,75566940559948561356415126),(1096,1153060607123661005),(1098,137455665397950),(1100,6715317451105015078933),(1102,574474002033391393988452622470),(1104,9113547359708362563741),(1105,1031427681311695017),(1109,12986944727638283509791),(1111,9261364524271848161428),(1113,9187514494832574906515),(1115,9150693046685531471992),(1117,9445872512250003554485),(1120,77380587624847383616520312),(1122,9445872502903752286414),(1125,140754200355045),(1126,1121524411662123080),(1128,1139528365549494324),(1131,9150296695278269636637),(1133,29319919527919614859411478),(1135,2072759),(1140,15101313117),(1151,1139547061610004600),(1152,824256599887724694),(1164,16980582646),(1166,8486403092793753395252),(1167,1040453574143000726),(1169,137455464095903),(1172,5192923331761572835450359744471250),(1173,122060220833975),(1174,118209782136967),(1176,100617394774068),(1177,544994933439070225),(1179,1914069978504830993),(1186,77380587633871626778149073),(1196,9076694401208206770322),(1203,59847953106111429574983815),(1209,9076870063034956439702),(1213,9445859000900963131591),(1214,13134568225872584286281),(1216,9445872513900344877244),(1217,614084757342319351332116553848),(1222,136905708314793),(1226,12618036868861838114889),(1227,1153058408100176040),(1228,1126035159524434015),(1229,1540282755446382614),(1230,37782916796576829731733536),(1232,12819202210),(1233,66498779337645340180627590),(1234,1108003720128938134),(1236,3416421),(1237,118211594543302),(1238,3383639),(1239,12618009843415648755743),(1240,3416445),(1241,3121505),(1242,131401304367238),(1243,140753462083795),(1244,1540282755446104086),(1245,1098994319703179412),(1246,1153060608667254997),(1247,1531274456680013844),(1248,122060220809366),(1249,14430126239),(1250,13208364209365737611302),(1251,7379508363184359145493),(1252,12617964806318856790047),(1253,10671521939),(1254,135802303979668),(1257,1843368),(1258,134702322122872),(1259,2892061),(1260,139104597278908),(1261,4612140932572992127049),(1262,1013413282399404180),(1264,87421510402190),(1265,16980345013),(1266,999895335215218830),(1267,1544781406935744532),(1268,136350113267832),(1270,17247993976),(1271,5534446611061212356630),(1272,100616455315606),(1273,140754200109225),(1274,140752589545673),(1275,107606942186582415551791124),(1276,12281241623),(1277,3416405),(1278,1139544861647274146),(1279,73753182891143743537709225),(1280,29319919527919614859722784),(1281,13490184327),(1284,1040433780048076967),(1286,999917328266346631),(1287,81919253839900),(1288,102266461036706),(1289,116561051746388),(1290,959379434061930644),(1291,544988887534665760),(1292,900801844728102964),(1294,118211594469559),(1295,12987512183940916576288),(1296,819737051435286580),(1297,1116974629257904180),(1298,16712007861),(1299,139104663568468),(1300,9335169515514951745656),(1301,262470492037476332793191841836),(1302,140754200461527),(1303,76473819473160116897390712),(1305,1103491867922202676),(1306,1098981675319402643),(1307,1612349146651205670),(1308,1039980858233767995073710383118),(1309,968384434159239314),(1310,1031444175731146949),(1312,17181311135),(1313,37782658542159797328248864),(1314,104465887019158),(1316,8781690632659889864870),(1317,86321730314376),(1319,12544348973408069525524),(1320,69823804902881143901438114),(1321,14295416979),(1323,1540282755714834454),(1324,1098981675453816980),(1325,1044947826982305928),(1326,105015844151461),(1327,136349240836216),(1328,1008923424519667808),(1329,9445872510598185975981),(1331,855784546259771542),(1333,29319845709414273399390228),(1334,3514709),(1335,140754468593847),(1336,9002857884217955950761),(1337,3449209),(1338,544989986912116756),(1339,3383655),(1341,810723254305456144),(1343,14295474326),(1344,9298185943824139460677),(1345,7896021713497137275014),(1346,4612231007314922176541),(1348,11274739765),(1349,12147990664),(1351,703187724824897537175839735820),(1352,116558366670878),(1353,968374537145335958),(1354,31133418946813199529541654),(1355,108202661339699891323461673),(1356,1153056756819361936),(1357,9335061429123894853728),(1359,74357940935342691024781490),(1360,64685205987628932890542096),(1361,118211795378312),(1363,13490110609),(1364,1071984270166999238),(1365,105014636109975),(1366,75566866777478066511241399),(1367,9126993941),(1368,8043730788922128744582),(1369,136905574113481),(1371,3449175),(1373,29319845686892427106058248),(1375,1153060609338491102),(1377,4464548962835825418262),(1378,76171329691790631067287748),(1380,968374535534575763),(1381,1878069772278267964),(1383,37783433305410893599178784),(1384,125355601207437),(1385,1878069770868719652),(1388,1139528367697477686),(1389,1031441426616492201),(1390,16711999671),(1391,1040457421293019305),(1392,125906632220841),(1393,1153045213960839369),(1394,7707625167344263710334683779022877),(1396,12544222866021097578525),(1397,1585320401322614801),(1398,140752589652175),(1399,563016480653590596),(1400,1026920778988101686),(1401,1540282755446382662),(1402,1585320401322975264),(1403,309514329740872988338164072470),(1404,138000387637410),(1405,1153018272503029917),(1406,136904634196118),(1408,1153058409375260853),(1411,114860497212360430753120276),(1413,1026930674592751688),(1415,8412616117598292582454),(1416,1098981675453816996),(1418,14295670947),(1421,1477234008990990344),(1422,1026930671908069381),(1424,9003042535651304448173),(1425,1477234008990990404),(1427,37783433354950489835978772),(1428,1711436585126035539),(1429,15200680126069894455316),(1430,114861087508179586625601596),(1431,14610298737421724516418),(1432,103915996954786),(1433,3481969),(1434,4058720595962860273696),(1435,3984933619668022067232),(1439,3481929),(1440,127005875314838),(1441,109960827248721),(1442,1121531005711491109),(1443,12752126013),(1447,1108016364915245215),(1449,6715317457704702353462),(1452,29319919505397767626555414),(1453,75566940623001156706558099),(1455,554659404659050865896937603208),(1457,9933226007),(1458,67707446857794294348103816),(1463,1531305793096949842),(1465,37783433305411991298629661),(1466,1711436586065633372),(1470,13490266260),(1475,1098996520874180756),(1477,4612235505416387600413),(1478,113260906135695),(1479,124806717800596),(1480,1612349146651058246),(1481,15237506057473788264470),(1482,1153025970359517329),(1483,12544348967910376710164),(1484,77380513720764852942020770),(1485,140750106149009),(1487,4612231007313512865809),(1488,1116992771199508521),(1489,77681158607051135160295560),(1490,12544348966810663755796),(1491,2150128559605231334346751075393563),(1492,13208332683068834390054),(1493,140754200477909),(1496,8117414164280441471121),(1497,896305396691673222),(1498,136351656091689),(1499,954862087519248519),(1500,37782510954696409440813088),(1501,3121509),(1502,3481957),(1503,1108009218089869510),(1504,7707625167042179892444456842395668),(1505,15237474527328594370598),(1506,3468402264857574031380),(1508,103915527094429),(1511,9003074083391569952837),(1513,10671497351),(1514,16711983329),(1517,12282405014),(1518,5192920848324896149781944565596316),(1519,8560329705974398263431),(1520,117112082825397),(1524,1013429776953188487),(1526,31133234447846165530722324),(1529,16712007905),(1531,1153060607928934601),(1532,77380329325381708877758626),(1534,14429905044),(1537,3481959),(1542,1121531009604485161),(1543,1026920782679015465),(1544,9445859000898815402159),(1546,140749770711185),(1547,16711999717),(1549,1153021021282099345),(1554,4464575988282216226838),(1555,619044377362102366685046128662),(1558,12282380454),(1559,14698602694),(1562,1368199),(1563,1121500773102297223),(1564,3407993),(1565,14429905059),(1566,140754267390135),(1567,841874186793267153695102640210),(1569,1139534415078768788),(1570,16712106209),(1571,3506297),(1572,68916889132202542184505492),(1574,15385147566807594008612),(1575,9297861653862831333392),(1576,87421107634311),(1577,140753528930479),(1578,139100905914530),(1579,118211795779765),(1583,1121500773102297238),(1586,1603372183831986244),(1591,9076766473646993752159),(1594,1008906931979468896),(1598,12986944728737324982289),(1599,544988887534764112),(1600,1116994974048518160),(1601,959376683940782227),(1602,8191210140077483237511),(1603,16980304031),(1604,7933032307332180639879),(1607,118211594543305),(1609,139104731513022),(1611,1040455223679312073),(1613,1035945575865442455),(1616,16040902799),(1617,208924121587772),(1620,1711436584052023325),(1621,1126030763626258622),(1622,1108007568822427783),(1623,139104597409980),(1625,1711436584051941421),(1626,1116979029250982008),(1627,114861087508179586625798212),(1628,1612345298024325127),(1629,1612345298225864751),(1632,12101455965657785245703),(1634,1135029716073283614),(1635,1603340847884836932),(1637,1204360),(1638,1135012121739755550),(1639,1004420926617862174),(1640,1008926177124515936),(1641,12101501004952929615880),(1642,968378385771700374),(1643,125908377215123),(1644,262470492037476332790507159556),(1645,9002898420463094104198),(1646,623995532539951397781544075412),(1647,123707340374173),(1648,8043748802220925706402),(1649,981902380337037398),(1652,9003038045797384519828),(1654,9076798001593164415123),(1655,1004420927825969182),(1656,117111478722729),(1657,1657393389127729200),(1658,9224480044422792798398),(1661,1130537659036631188),(1662,2072825),(1663,9297978721614351212598),(1668,9445687828371732676624),(1670,7859209291242790887558),(1671,32644576221334235246886944),(1672,8560316187477995470984),(1673,609136625549358428175966994566),(1675,70126110207823587592184006),(1676,77682560807326758433603762),(1678,29319919527918515347783700),(1681,4612140935321771122724),(1683,3579082721602243395592),(1684,13490380935),(1686,1107986125593895081),(1688,2891897),(1689,544988887534764064),(1692,1076488417469587590),(1693,981886983952621719),(1694,1585320401457348681),(1700,1035941177416278153),(1701,4464548966684317450269),(1702,544988887534608416),(1703,1657384043010195473),(1705,14429520007),(1707,13355892871),(1708,122060220317831),(1711,544988887400448032),(1712,544988887400390688),(1713,1212551),(1718,12618036868861838041110),(1720,16980287645),(1723,2040037),(1724,1603350193733673028),(1727,855787295776981137),(1730,15385327720139007500380),(1733,12544240884268099248148),(1734,1603340847884836900),(1735,13134644787066249322537),(1737,136904298971356),(1741,1585320401456848913),(1742,29319845718422569682706454),(1743,29319845718422571293335581),(1744,1031427680908943508),(1745,14430150815),(1748,1031423831812767891),(1750,1648378493358686257),(1753,1477262046537498692),(1754,110512261218452),(1757,1031441426750709908),(1759,14295670920),(1760,1108003719927685270),(1762,1585389670891225161),(1764,16980582615),(1766,1098995421161300116),(1767,544986138151632964),(1768,1121499673456427156),(1769,1612420065151172678),(1771,1153056760980685022),(1772,125356876300453),(1774,118208171507848),(1775,11342626951),(1776,9445859000901500125390),(1780,1139528917520589001),(1781,13490110599),(1782,117108525678728),(1783,10067435560),(1787,8560329692229227577479),(1789,140754200338633),(1791,1031445275242733716),(1792,1031445275242733749),(1793,118209647952019),(1796,140751515803838),(1798,15101313232),(1802,136904298971344),(1804,118210252169382),(1806,1108007568822427798),(1807,262460819671553603842240454660),(1808,54708505568571483967103049),(1809,12987070831177568526409),(1811,10067517575),(1812,122060220711071),(1813,135802303979684),(1822,1711436585125765173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2570404 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x138219dc50f0e65 0x1c341dc438b9766 0x27c4198810b037a 0xf1e3568de08217) (w 0x1b4a19dc5030675 0x26c459640bb8176 0x37c42e43cd9352 0x2e40a843df91d6)) (q (w 0x1bbc32f82c087ef 0x108c21243fb8d12 0x13141ea8d488847 0x11ec22643d59b82) (w 0x16342f5442588f2 0xedc21c8cf4887f 0x121e2438a9e8887 0x2c82247c51b0d9d))) (q (q (w 0x125633c83d71662 0x169224fc1030afd 0xdc32344af947a 0x447744cd838a) (w 0x12ba26ac8ed11f6 0x5144b444af8cee 0x35c1f844d792b6 0x7a60f4881287e3)) (q (w 0x136e4798aef11f9 0x1bba270c00b1341 0x1396350863b1ba6 0x13a6281850f1061) (w 0x23fa276c12b02d1 0x1bd453744ef8cd2 0x13fe288851489f3 0x892289c5111535)))) (q (q (q (w 0x15142824225820e 0x14561978a668a0b 0xeba291c30b14e1 0x1be410743af8bbe) (w 0x45e2ac8116841f 0x1252247c673091d 0x380440d4495865e 0x1536081892c8a83)) (q (w 0xef20ffc67903fd 0xe4c17243af875e 0x8c633b823085cb 0x19206cc68d01b1) (w 0xd7c0eb406582da 0x5a616f816883af 0x163456f84cd1139 0xda450e87d286bf))) (q (q (w 0x118c42543bd86ce 0x6944aa445d88ba 0x10140c24463828a 0x101602b8dbe830b) (w 0x115c0b88537142d 0x9b6136834e8aef 0x15e647181a511a5 0x34e2096c5570259)) (q (w 0x1ab4372869f07a2 0x45c03d8bbf195a 0x19f42c08583081a 0x1f0203dc54b0dee) (w 0x162a1e8c47313ce 0x25344b5839708e6 0x257433585e11502 0x15ee2eb89890cda))))) (q (q (q (q (w 0x19242bd83d50239 0x36ca2bdc5d70c9e 0x1f0406187b9167e 0x25ac1cb847307a2) (w 0x26242bd80e900f6 0x17842eb894d1502 0x2fcc336895d0cd6 0x1f642a1407b91c6)) (q (w 0x1ee03d8c4487a3 0xb7418d81cb1859 0x17403d431b8206 0x12f421c8c9a80f7) (w 0x160c2c2811d093a 0x7446fd846500ae 0x27ec4d489f683a3 0x11fc281884e88cb))) (q (q (w 0x110e2218a508af7 0x14bc29b8ccd0dd1 0x165600089928b17 0xa240be459b80f6) (w 0x344a2dec0f90b53 0x2a2447e45cf876e 0x3ae1c180ea8bab 0x165434889d50179)) (q (w 0xc6c5ed43838baa 0x17563418b010502 0x2d1414c858b1371 0xc6c39089ad0d2e) (w 0x5f43d887a701d2 0x21b41438ae9019a 0x305415e827315f2 0xd4c17682271532)))) (q (q (q (w 0x231c2ea88fd06ae 0x238c2cd897708e6 0x245419985950d06 0xa662ca86f90706) (w 0x21b454084f3015d 0x231c33e83410996 0x2d44f9894d08a2 0x25dc14c8595131e)) (q (w 0xb4c4c443838b36 0xa644c780b50706 0x3bc08f40b58b2a 0x2d44ae8c830533) (w 0xe0e05a895d19e2 0x238c3de80f90e89 0x162e6b183830232 0x162c4c989ed132d))) (q (q (w 0xe0e1c180b512ba 0x162e08280fb0f79 0x4642c5838312d5 0x3544ac438381c6) (w 0x192c67d45958502 0x175632789ba8b37 0x2d44b587310531 0xd7214cc38312ba)) (q (w 0x47223ac47508ee 0xa6406a858b01de 0xe0c4ae80b512d6 0x126423a849281df) (w 0x11d60828dea8533 0x24522c5c2811525 0x257405a896b031e 0xb3c471418f8706)))))) (q (q (q (q (q (w 0xc1a077c0ef031e 0x25ac077899313da 0x3be1c1895d016a 0xd5c54c82bb0635) (w 0x132c465869715fa 0x1be419986890cd6 0xd5c0f3831a831f 0x1be419986890d2e)) (q (w 0x298a0f3c17d185a 0x38408f42bb8626 0xe0e0b78d5e8637 0x1b142e585390fb9) (w 0x20544d887cd0d82 0x5c42ba4539901a 0x266431b45d788ae 0x2ccc40a87cd0ad6))) (q (q (w 0x11d404e45ef9026 0x136a2f9c8eb14f6 0x71c6ff864106da 0x139c42a8a0f004a) (w 0x23f447b84e309ee 0x11444758449089e 0x18f43518024838f 0x113c22481c70d7a)) (q (w 0x23f447b863908a2 0x26b440689b10002 0x71e4098b331016 0x1b2030c06111e1) (w 0xe4406c406d8d22 0x36341e5858711ea 0x187c0ec81dd0b2e 0x1e5459986310c72)))) (q (q (q (w 0x203440a88131352 0x164447584510d26 0x73c4e988f10f5e 0x366300806d11f6) (w 0x1ebc13381491069 0x2720a4c06d01b2 0x5246a78a7b1a52 0x1ebc34988131666)) (q (w 0x23ec0e789d311e2 0x3641df860100da 0x36646f88fc813b 0x27603687af013a) (w 0x52631181a70b69 0xf420d3c39319a5 0x2eec4be41d98c9e 0xe442a141dd83e2))) (q (q (w 0x7c624181df0a5e 0x1ffa1e8c63d1595 0x24c45a044db838a 0x164404e88c88b23) (w 0x84c57c8aac813b 0x169420c8ac48b6b 0x135433b83850462 0x174403688fb11a2)) (q (w 0x274479858d0b22 0x11429d87368b4b 0xf2422684b70966 0xdb40548cc1084a) (w 0xfa42108ac50ffe 0x17141c881c5076e 0x1a3447388f71552 0x135433b858d1192))))) (q (q (q (q (w 0x202c4d685910562 0x234434988150f2a 0x1b447d88ef11d6 0x170421c83fa808b) (w 0x169404e88f3008a 0x11426683b6808b 0x16a43ff40458b4a 0x1142e681c51262)) (q (w 0x274479858d0d1a 0x1ccc30a84ae808b 0x16fc3ff8b5b0d5a 0x19dc2c6868d038a) (w 0x225c2da86470c4e 0x23cc26a86770b1a 0x1b40228629013a 0x136c16440459262))) (q (q (w 0x24c402286650902 0x11603684d50d1a 0x5f4323828909b5 0x11619980450212) (w 0x1ce4011847b01e9 0x159c1f38bc3132a 0x16e2011c9ad0896 0x102204ec23b047e)) (q (w 0x15bc0b8816f14f6 0xe546da40f58a6e 0x21544988a7e8213 0x23f427884f711da) (w 0x1b447d84ad11a2 0x8ee52587fe838b 0x15ac228800101e9 0x14dc03688fb038a)))) (q (q (q (w 0x3d603688fb1a62 0x81c19a8c7d11d5 0x175a103c2b111fa 0x20543e6820709e2) (w 0x23bc18e88ed0d26 0x81e03688fb01ea 0xb2619984dd0839 0xede07a88ef0a5e)) (q (w 0x81c2b584510be5 0x23bc18e88ed09e2 0x23ea07ac3b701ea 0x362103c06d0d26) (w 0x81c40a87cd01ea 0x23b427882d881b3 0x23ba07ac2b1063a 0xeec07a41c5838a))) (q (q (w 0x2bd403688fb038a 0x72a07ac8150f9a 0xcfc26480310216 0x5ac34784dd057e) (w 0x42e022810d0662 0x1f3406c88751b8a 0x8a086c3bf102a 0x2654612842308f2)) (q (w 0xac447388f70ad6 0x202c53b89ad01b2 0x11447a88150f9a 0x23ec08688ef01ea) (w 0x6141bf402380da 0xf1434484e516ea 0x23f4011852f0ace 0x23bc4688001123a))))))) (q (q (q (q (q (q (w 0xcc447388f7021a 0x20344d880d910ea 0x20543ca880b14ee 0x23d403688fb077e) (w 0x12e2011c0f5008a 0x26b448e8bc313f2 0x11447a83bf1016 0x8e07a80230aca)) (q (w 0x8c477855d0215 0x8e1df80d910ea 0x14bc2ae80d111dd 0x23f40be865f012e) (w 0x11401188eb066a 0x81c06c887501fe 0x89c3168bf88047 0xd4c1ab854f0416))) (q (q (w 0xccc37d8cdf00c2 0x237c02288970d12 0x2a62011c02311e2 0x1b41d14045857a) (w 0x5c42f940d18046 0x1b441988fa81b3 0x1b463f88fa81eb 0x42e47884490a6a)) (q (w 0x1e5408a803d034d 0x1a4c25c881501d2 0x283c5be88eb0726 0x34408584f109ee) (w 0x23ec25688d111fa 0x26b4478853500da 0x1f6c17040f581ea 0x23448e410b815a)))) (q (q (q (w 0xc04074810b0722 0xa7416d82ed0622 0x26b43ca88750672 0x205429785371362) (w 0x11446a6880d1016 0x225c1ed88eb0d26 0x283c42a84e301a2 0x1c5c3c284f109ee)) (q (w 0x139c47b88e709ea 0x12b446888fd11e2 0x23607a806d11f6 0x1ffc0cb828b1411) (w 0x169c2e185c90da6 0x19dc2c680050682 0x443ed88f30ba6 0x225c25a863d08e2))) (q (q (w 0x215447684e301a2 0x26c427884f7141e 0x202c4d68685101a 0x23f4478808d0aca) (w 0x1b447d84ad11a2 0x6e421384428217 0xc0436a84810252 0xb6c3ff83111792)) (q (w 0x141a08339053a 0x23b427180d1112e 0x13c427b8a0f10aa 0x12b446888fd11e2) (w 0x3a4342806d11f6 0x8c47280f110ea 0x71c6d68630821b 0xe5c086810b0d76))))) (q (q (q (q (w 0x13c44768391123a 0x139c27a875f0fea 0x15a447b80f511ce 0x1a4c4098b33077e) (w 0x23ec25688d111fa 0x23c4046856500da 0xf2c00983ee8217 0x1e5408584b9078a)) (q (w 0x1a4c4058815135a 0x13d41f3802311ca 0x12b446888fd09ce 0x239c47b806d11f6) (w 0x2342b4856501ea 0xe3c068408d91e2 0x23c427884f7141e 0x23ec25688d111fa))) (q (q (w 0x452046c08d00da 0x12c41e5803d072a 0x23ac22884d50ad6 0x1f343ca806d095a) (w 0x30c4df410b81d2 0x436084811511da 0x23c4074810b00b6 0x20540688005011a)) (q (w 0x432085c80d13f6 0x34402d8005011a 0x1c1c3ff410d8dc2 0x140b988550dc2) (w 0xce42978d5f01a2 0x1f342b5853710ea 0x11440468693102a 0x616478806d11f6)))) (q (q (q (w 0x17bc122823d0569 0x1b1431f86a10b96 0x23d417686850d82 0x61441a8049056e) (w 0x15ac29b88750672 0x29dc3ca87cd1666 0x42c3bb89b1135a 0x203440588151026)) (q (w 0x239c2288693102e 0x234447e802311ca 0x23c403688fb095a 0x3440e7808d01ea) (w 0x1ffc13e8114811b 0x332c08840f58dc2 0x203408489fb021a 0x23ac02d869309aa))) (q (q (w 0x8c2568005011a 0x8e068806d11f6 0x8c47780d911e1 0x11c45b78db4811b) (w 0x23443a89c30202 0x20544fd87cd0ade 0x13c41df80d1101a 0x23b4478833511fa)) (q (w 0x1a4c01188ef063a 0x23f2046c06d11f6 0x34444b853f1c46 0x1f3404688eb11da) (w 0xc744788693102a 0x1b447d802311de 0x23bc13b8308811b 0x23aa06cc0d10046)))))) (q (q (q (q (q (w 0x23f427880d91ac2 0x34447888970a7e 0x8c477831d11da 0x156a084c06d11f6) (w 0x8ea085c1010672 0x21d40b7885504ee 0x23bc47881090216 0x43606880050046)) (q (w 0x8e419b8b470a71 0x215413a8b5f0126 0x21d42eb816f106a 0x20543e6856511ce) (w 0x23ec478808d0d26 0x23f400280d900da 0x225c06881090a7e 0xce407a4093821a))) (q (q (w 0x14046852f0126 0xe44676409381a2 0xf41e582770ffe 0x36447580050126) (w 0x34434988150f2a 0x8c477852f0d0e 0x4242b3806d11f6 0xe52011c8f1011a)) (q (w 0x1601189d3000a 0xcec2c2840b0945 0x1ccc00088ed000a 0xdc42a2854f11de) (w 0x1b447d86fb00c2 0xf1a002c0230ac6 0x10f4019402387e6 0x1865d18b308067)))) (q (q (q (w 0x1b66bf82830265 0x104423384330111 0x1f402580a5013e 0x14144fa88388113) (w 0x1414671408d97ee 0x16cc2c28aed081e 0x151440140938a22 0x366598800481a3)) (q (w 0x1207acae10009 0x26b40eb4109861e 0x13cc4ae410d9352 0x6162ac83268267) (w 0x26a0d3c0d7001d 0xa043cb409b820a 0x3c431e8d9c838b 0x14dc48284f716e6))) (q (q (w 0x71e43f825110be 0xbe4574863d159d 0x13c42ba87c713f6 0x536199814c83af) (w 0x2572103c0f7001d 0x124a105c96b016a 0x19341f1422789e2 0xeac230800e8477)) (q (w 0x155470e423d82f2 0x11d400742778d0e 0x3a145c73104fb 0x17ec103429d9ac6) (w 0x336c5c342b78232 0x3ec6da42bd8cf6 0x9dc66e42d981aa 0xc0602d841a85b7))))) (q (q (q (q (w 0xa240bc84851011 0x41c23a8309001e 0xe401583dc8613 0xc7607c800e861f) (w 0xc9e0158029057d 0xcd64b1800112a9 0x72a19dc2f902c9 0x13dc42f417982f2)) (q (w 0x5e41de433f89e2 0xdc6000895082f3 0xdfe6ce816f1771 0xb4a1c7c46312c5) (w 0x11c425f42d38df2 0x2aca1cac3910a5e 0x84481423b8476 0x2d423984f113b6))) (q (q (w 0x8660b890b028a 0xb4c01089d31211 0xe8e16989d28043 0x120c0ef83950589) (w 0x77c6e4891483bf 0x8ec48183a31212 0xb4c33f8021120e 0x2412010cc171216)) (q (w 0x21da010c0210b3e 0x8ee29785370d3a 0x354112857f001d 0x2b7401042c58502) (w 0xaee19982ba8043 0xc72022c6f90089 0xe8e08c83959ac6 0xede0a28a4f0169)))) (q (q (q (w 0x32da1ddc53114ad 0xf1630089a91362 0x4363fc810d0fed 0x4621e3c9b30d89) (w 0x1a8c0a543c9840e 0x5d4201414b89ce 0x120bac60109fa 0x41400743db9512)) (q (w 0x1a6433783da87c7 0xb4c010867f0df2 0xb4e2a880048043 0x121edc3e3123d) (w 0x3ec48f42bd857a 0x69c08c43db87b6 0x37c398829c87cf 0x80e101895c87df))) (q (q (w 0xabe5cd82af1729 0x2b4a1a1c47f0685 0x26c430083cd0b26 0x100e6e88004879b) (w 0xda21e4cbd30791 0x24007440997d2 0x145c38a85070823 0x3600684108837)) (q (w 0x2f7c0fa858718c9 0x156455f4411837e 0x24558441d8c4e 0x1434290800c8013) (w 0x142428d800c8847 0x109e22f800c884b 0xd8221cc6f90e69 0x151400643618e2e)))))))) (q (q (q (q (q (q (q (w 0x10c4fa841a887b 0x25ec0ec441b8dee 0x152c0ecc64b0a86 0xfa421a8bdc8887) (w 0x112e0118de10dca 0x1cec2fb85a100c5 0x1d439e87410fce 0x1db2031c0f10b12)) (q (w 0x18c41e805508ba 0xc844d082150466 0x14bc2a2843906ae 0x21f4221893f0896) (w 0x271c4818379163a 0x55417c86ab1246 0x19bc1618a3309fa 0x2464622807b0c96))) (q (q (w 0x251c48b80210d22 0x133c42e88cd0b12 0x1bdc5d5893d0016 0x17842ee89430cfa) (w 0x19ac2f3406397e6 0x1d6010869f0d32 0x1ee0a28b970169 0x1292119c6870045)) (q (w 0x1aa428486730716 0xc3618680048587 0x8433e85450045 0x19f438180748047) (w 0x180430382e08717 0x1be410c8a408873 0xc2c15342198672 0x265c002444d8336)))) (q (q (q (w 0x26ac21d8abe88bb 0x15aa21dc6870ab2 0x211a22fc4490a6a 0x157c04244618abe) (w 0x91612281b0810b 0x22ba157c2af0009 0xe9464444638c96 0x11ee000857888cf)) (q (w 0x12118c3850461 0x37c00240e581ca 0x120e62f800481bf 0xfb61f9855507d9) (w 0x1a6a142c2850009 0x195c25185d50b46 0x12c633684a50cca 0x694266c8a90a7d))) (q (q (w 0x435982cf08f6 0x13562e9859888f7 0x45e07686fb022d 0x136e3d88829160d) (w 0x120cac1950009 0xaac00242a7854e 0xb1e16380048557 0x12154c2a90009)) (q (w 0xc2c00242ff85fe 0x38e07180048617 0x39a152c2a50009 0x35400240e7851a) (w 0x1416337800481ab 0x12283c6750009 0x19e400245098cf6 0xa8e15180048a1b))))) (q (q (q (q (w 0xc7a140c2810009 0xa6c002431f851a 0xa0e14180048537 0x120ccc1990009) (w 0xa340d0419b8336 0xa7e14f80048343 0x12288ca8b0009 0x201c00245179622)) (q (w 0x14e65ed80048a43 0x122a1c28d181d 0x2f8400245458f6e 0x156e62b80048aa3) (w 0x1218cc3190009 0x2e540024565987e 0x15e639680048ad3 0x122bfcb8f0009))) (q (q (w 0x2a0c00245879176 0x164e6d480048b23 0x122ccc8210009 0x296400245a399aa) (w 0x16ce4f180048b4b 0x122dacd090009 0x30dc00245b99836 0x175662480048b83)) (q (w 0x122eece010009 0x336c00245e19b42 0x17ee70180048be7 0x12183c3070009) (w 0x1e5c00246098ee6 0x110622080048c17 0x12306c8a30009 0x268c00242298452)))) (q (q (q (w 0x171e2e380048c2f 0x12312c7310009 0x343400246339c42 0x191651280048c7f) (w 0x1232ac28d176d 0x21a400246679c56 0x19b64ee80048cd3 0x12337c7810009)) (q (w 0x4fc002421d843a 0x8861108004827f 0x1233ac8110009 0x7ec00243c38786) (w 0x151e2a3800483f7 0x1217ec2fd0009 0x273400246798e92 0x1c603880048cf7))) (q (q (w 0x1233fca350009 0xa344e341ff83fe 0x90612080048d1b 0x12291c5230009) (w 0x1ea400245418a82 0x1a6658a80048d2f 0x120edc1db0009 0xa343ad4347868e)) (q (w 0x37606e80048d37 0x120c1c1830009 0x10140024495892a 0x162e2c58004880b) (w 0x12077c0ef0009 0x1654002459b8b36 0x96e12d80048b2b 0x120e2c1c50009)))))) (q (q (q (q (q (w 0xa2c00242c5858a 0x82610480048517 0x12036c06d0009 0xb64002406180c2) (w 0xc06180800485b3 0x12123c2470009 0x113400243ef87de 0x8c61468230889b)) (q (w 0x12146c4b10009 0x844aa400589aa 0x19546b144b192b6 0x274c16681fa89ab) (w 0x19d20fdc8df15b2 0xcea32ac9d3115a 0x1bec1be433b89fa 0x274c0fd88ad0caa))) (q (q (w 0x241c166867483f7 0x7ee45689d303f6 0x5921bec4e106a5 0x1474006465589fa) (w 0x1164213450b8a16 0xa942718d84884f 0xbb456944598baa 0x3a22cc60108b2)) (q (w 0xb1c16080b9006a 0x2c34482fd0502 0x25a45648a5e8a3b 0xb0401a80150a3a) (w 0x1a2417e8281058e 0x4d201ac98b0016 0x325c11942c189b2 0x8ce2a58583084e)))) (q (q (q (w 0xa6c25484190b59 0x25fa163c3870cca 0x1b3217ec0df08b2 0x230c4c989ed07b2) (w 0x99c6878601070f 0x157471444d982e2 0x136429783da8a3b 0xeac461851d111a)) (q (w 0x292455586ee89b3 0x13041d386270bb2 0x1a2c25f86610cba 0x2eec5e043a78756) (w 0x11f4647451d998e 0x198434d85ac8bab 0x6470f46278942 0x26c462683c51952))) (q (q (w 0x51405a40198c02 0x192432c82aa816b 0xcf406183a28557 0x2d4278847308a2) (w 0x230c66f43a38a6e 0x274a1e2c3a312ea 0x26544c382dd06be 0x26b446184ad077e)) (q (w 0x11cc26386fb0f4e 0xf1443583a312ea 0x86c61e42dd816a 0x1bec16e852f0666) (w 0xb761d189751186 0xb74140885b02f9 0x13f4337886a85bb 0x11cc05589db09c6))))) (q (q (q (q (w 0x2ae4bf898b016a 0x230c66f817510d5 0x11cc16e897f0156 0x244c1d18975016a) (w 0x16a452f40ab8002 0x32d408a42dd820e 0xb762a682dc86bf 0x25a215dc6f50575)) (q (w 0x2ae055891305ba 0xfa41f9852b15d9 0x3b4206880285bb 0x40469d40ed8a96) (w 0x14e21d1c2e70992 0x9e408f4225844a 0x241a114c0e30452 0x8a446a8225059e))) (q (q (w 0x8a633b80bd12d2 0x21821e2c0e31ac5 0x18c267837302aa 0x844b18589115a) (w 0x253c4e98cfd12d6 0x1c0c33e82d31756 0x25a46bb896912c2 0x13c430081dc82ab)) (q (w 0x1be44b441dd929e 0x2eac0ee893e85a7 0x26344b082d313e6 0x5544af802112c6) (w 0x24644b541dd92d2 0x75a0eec96903ba 0x19f40ee42d382e6 0x141405e41dd92d2)))) (q (q (q (w 0x7745448969098f 0x133c0a68906899f 0x1120eec96903ba 0xb3c46a40458d06) (w 0x13841528195099f 0xb340ee452b83ba 0x38a295c52b0b53 0x196629581dd059a)) (q (w 0x357c22284571541 0x9bc13c81f30062 0x5bc26781dd032a 0x82406a886109e6) (w 0x7ec4af85a901be 0x13842958659129e 0x82619c888103ba 0x82413cc2cd01b1))) (q (q (w 0x8260ee88ad066e 0x9e60ee88ad04f1 0x18344b081e90d25 0x257c42084570b52) (w 0x1bec12f82751422 0x82413c8353069e 0x774456853f12d6 0x874061816483d3)) (q (w 0xc0419f894f12c2 0x774456830d0b8e 0x774166895f05da 0x59433c80b684f3) (w 0xcfc4a78b9f04b6 0x16a418685c710c2 0xbb44af8279127e 0x9a41ab834f0df6))))))) (q (q (q (q (q (q (w 0x14fc4b581dd03d2 0x7742678209115a 0x82614282a883d3 0x36ea13cc1e9120d) (w 0xfc408f44cf81c2 0x335c09383dd0752 0x24521d4c00b070a 0xc12295c85705f2)) (q (w 0xf941ee85d10752 0x2c093847d070a 0x5f45da430599ae 0x14a620685288753) (w 0xea42d4c85b1769 0x199411885db11c2 0x11fc18284090a52 0x1872118c00b19ae))) (q (q (w 0x147c4ff8197081e 0xc1433083850cee 0x49c18d8230832f 0x65e0cb8cd70016) (w 0x65a111c2610445 0x10c400441978fde 0x177c4ff83e1081e 0x11fc33083850cee)) (q (w 0xc1466b800b024e 0x103c313848e824f 0x197433b8009084a 0x195c415423188fe) (w 0x123e4f68abe8753 0x8c421a84330751 0x335c1828385032e 0x1acc2474127824e)))) (q (q (q (w 0x8c61108528832f 0x6941184197832e 0x10d421981970452 0x49c2ee840d0012) (w 0x11fc23e83050812 0x335c00586570cca 0x65e1768cae824f 0x15ec2878be90ea5)) (q (w 0x3c028884f070a 0x37da114c12719ae 0x134c29442318ba2 0x119c26083dd084a) (w 0xc160288105075a 0xea601b8aa708d5 0x2b6c1f0836b081a 0x1fbc1d7c5df075e))) (q (q (w 0x8a418280510aa2 0x133c4278cd7001e 0xeba204c385024e 0x3c114830500a2) (w 0x49c267884f19ae 0x10c41d443af870a 0x103466b800f0452 0x2a9a1d4c127109e)) (q (w 0x2384206846b0b52 0x15f44f281c88863 0x88c0cb806488cf 0x1f2c2ff873f1666) (w 0x14dc2b88d0f0fa2 0x65e0b982671316 0x223436884670075 0x10dc42486a7032e))))) (q (q (q (q (w 0x116c219836b086a 0x21ac47084310842 0xf842ed8975130e 0x15440e984450752) (w 0x8c42718dbb0186 0xc1420481dd00a2 0x19dc66b800f0452 0xe1409384cf109e)) (q (w 0x1f1c5754197875e 0x23843238bb48447 0xf7418785db006e 0x10241d7819707ca) (w 0x154466b800f00a2 0x22093c127070a 0x3832004c48108fe 0x2e4425941978712))) (q (q (w 0x18841ce89ad14ee 0x275c0a142298a6a 0x7860f082988463 0x7ea182c1890ee1) (w 0x232187c48b028a 0x694049408d8e02 0x48a046c701011a 0x5ec04684ef188a)) (q (w 0x552046c3bf0ac6 0x25a2049c145061e 0x12aa091c94b1ada 0x311426b41458e02) (w 0x556166817b09de 0x13bc2fc4145828a 0xb340bd800b0e02 0x5140bd809309fe)))) (q (q (q (w 0x310c06b807e861f 0x1cc006800904e6 0x5542c2889108d2 0xc3c181831518aa) (w 0x2c0bd809309fe 0x1ce0468701028a 0xd4c18c80e31425 0x24c15086690a8e)) (q (w 0x1cc084870102f6 0x1fe21a85f080e7 0x462046c6110019 0x28344a540939522) (w 0x14dc19e4145820a 0xb820aac47309e2 0x1a8c0bb42e18f06 0xc0e67f890482ef))) (q (q (w 0x4ce19f813310d9 0x2412187ce3d0ec5 0x4483431996a6 0xfcc292436b920a) (w 0x894483438587d2 0xb042fd422583d2 0x17cc1b2830d05fe 0x156c22085090d32)) (q (w 0xf14160c0e30a5a 0x6b466c4365844a 0xc1e37c8306835b 0x24220fcc1f900cd) (w 0x1894007439d859e 0xebe18682a48753 0xf8628381090551 0x32ba1d4c3a90449)))))) (q (q (q (q (q (w 0xf9608485b30832 0xfce20a840f07b9 0x25b21f2c50707c9 0x10fc528425b84b6) (w 0xc2c17f80d908de 0x105616780668813 0x25d408a8419809e 0x143412d80ee8863)) (q (w 0x10544ba425b8a0e 0xa9c0f68410886f 0x28444b6828306e6 0x106412d8437000a) (w 0xd3c349880d1352 0x218c4ba8941000e 0x168c484843101be 0x4144a8830708ea))) (q (q (w 0x102402785488823 0x104406c829f0386 0xc1c00383b50862 0x4142d1890908ea) (w 0x32a41948762876b 0x32c06289b10e22 0x13f43498655101a 0x36407788630472)) (q (w 0x74c1768109061a 0x13ac2d540c592e2 0x91c31b86050c06 0x25b422a893310c6) (w 0xb5407a884301be 0x13c5088275022a 0x204c59982cf00ce 0xd3c12f8693101a)))) (q (q (q (w 0x24241da896f018a 0x7400381d30b46 0x25d423a8941020a 0x1cd2062c951060e) (w 0xdcc18240cb8696 0x3d4141896d054e 0xe436f84c881eb 0x148c33386970cca)) (q (w 0x26a407a8213032a 0xd64349825b101a 0x45406f88630196 0x25040828007009e) (w 0x16c4183897508ea 0x3d61838975082a 0x91e18382cf12e9 0x6fc00380cb03e5))) (q (q (w 0x6242328c388197 0x25b406180cb054f 0x19c0278005022a 0x41407a896f048e) (w 0x25d423a8941018a 0x19a002c951060e 0x1194167896d0332 0x62420c81150186)) (q (w 0x32c0db84148197 0x141268693101a 0x11d44a080c5020a 0x164a8830712ea) (w 0x218c153825b0a2d 0x25b408a80c301be 0x24242c584950056 0x25040828007000a))))) (q (q (q (q (w 0x2544183897508ea 0x8941b283a9018a 0x1418589a0800b 0x1c1b28225018a) (w 0x152c30740058752 0xea40828005023a 0x12146374005844a 0x3c2b5839101f6)) (q (w 0x1f343ca84511636 0x32e06f83ae818b 0xc0c34380c5188d 0xf435989030582) (w 0x41c19985a2818b 0x242a062c0c501eb 0x31ba123c9030c66 0x8842b5867b0cca))) (q (q (w 0x205442b87cd01be 0x8862298693173e 0x8845cf830d10ad 0xc0c4828837048e) (w 0xac016858b1206 0x31408283c50096 0x18943e9402b8d66 0xcbc0bc402d80a2)) (q (w 0x30ec083858b0b46 0x10540158051005a 0x3442015c005044a 0x38c2ca82c50bca) (w 0x41c2d1811b092a 0x8943488c3b0d1e 0x13042978d4a805b 0x35451083bd075a)))) (q (q (q (w 0xef2025c89b0236 0x5bc02580fb020a 0x144444d885710ee 0x89401682cf0742) (w 0xb60158067000a 0x388c1ef816f19dd 0x24f2025c52f0ade 0x34c42b5804b08a2)) (q (w 0x38c19f802d044a 0x12e297800501be 0x31606a80f50fa5 0x11c440689fb044d) (w 0x1a3c2ca84c90d26 0x1e08280070186 0x10b40fe82611471 0x1dfc3b1816f085e))) (q (q (w 0xc3888d5f0ad6 0xa641ba8477088e 0x27ec59984990926 0xbcc406881314e6) (w 0x215c349816505f6 0x8940e9801d000e 0x38c19f80c30d92 0x1c481800501be)) (q (w 0x146988225018a 0xd2c0b54003859e 0x16d4003c07d0112 0x11446af816f10fe) (w 0x2e7c41f893d0ac6 0x182450780df067e 0x182408280e3127a 0x14112804b0006))))))))) (q (q (q (q (q (q (q (q (w 0xac08f802d00ce 0x7616788568007 0xae07183c50579 0x8ac28c83d30c35) (w 0x1bd42d986a707ca 0x141c08482a10056 0x158c112800301de 0x2c29f4003800a)) (q (w 0x45405c83e2805b 0x7ac14186af05d6 0x6544d0834f1422 0x2c06f830d0196) (w 0x2e607d83e28097 0x1324314862b0771 0x34ca062c6870dde 0x596297855d105a))) (q (q (w 0x137c09a810b0019 0x186420f8165018a 0xbfc06c834900de 0x158c236800b0616) (w 0xa2c00785fb090a 0x5964d0834e818b 0x314152819503d6 0x1540078593071a)) (q (w 0x149c05c8115009e 0xb4077804b067e 0x171c145800b0786 0x4146ef402d8ac6) (w 0xb406a804b801e 0x2e616c800e805b 0x14001802d0449 0x24f4279885c8007)))) (q (q (q (w 0x316027800e805b 0x2972003c0070b71 0x5e61ac83530506 0x7ae23a862514bd) (w 0x13120fec0d50411 0x414461894b1476 0x41452f420994be 0x7ac4a5422181f6)) (q (w 0x8ae14182ea83d7 0x13042428d5906cd 0xc1c46182211382 0x30d4013825c848f) (w 0x9361a686db023a 0x314c3738d570ca5 0x1a1c11083eb049a 0x230c18589a101b2))) (q (q (w 0x4d42fd8307030a 0x155417f830d0aba 0x91e0018225048e 0x5cc44680071091) (w 0x29ac003c52f02de 0x30c461856310e6 0x1592126c0df10d6 0x96e4fd89b11652)) (q (w 0x158c71180070ae9 0x1e43584511186 0x138c27885b301dd 0x6141ed88c484c3) (w 0x27b42d983e5070a 0xac18388c301de 0x2f3c126428b87de 0x66c30a82a50af2))))) (q (q (q (q (w 0xefc22881df12fe 0x297c110802b12b6 0x13644bf429983fa 0x115c01d80670392) (w 0x21240488523089a 0x2a9c51d83f30cca 0xa644a5820900a2 0x20c201dc559030a)) (q (w 0x297c1d981450532 0x157401d409183fa 0x88452f82770122 0x230c07a86870402) (w 0xa2c1f786b30a4e 0xc1c015895b04c2 0x1411285630006 0x7aa01dc24703fa))) (q (q (w 0x24611283070006 0x93437185e100cd 0xd6a07ac451077e 0x46c154803d0cca) (w 0xdb420f85ff04b6 0x2124236806f01ea 0x1f1c3e487911c4e 0x11440ef800712fe)) (q (w 0x1a1c0828091077e 0x158c14586b30a4e 0x22340b781850076 0x9841f7886b0aba) (w 0x14123802b12b6 0xfac0018225060e 0xc18388c3030a 0xee12381fd044a)))) (q (q (q (w 0x46c3e389fb0ac9 0x183c2388a3b000e 0x297c4e084c1028a 0xfbc46181fd0076) (w 0x9842b1828b0442 0x14123802b12b6 0xee1128003060e 0x17ec1528dd90269)) (q (w 0x8241d680b901aa 0x13144bf81f11296 0xec327850d1386 0xfbc343822104ee) (w 0xc1c015895b0516 0x142b18003048e 0x30c0ff4003844a 0x14dc6cf8d1d1226))) (q (q (w 0x160b7800308e6 0x113c41383290b55 0x29dc35186a5092e 0x2cac593833d14da) (w 0x297a015c473076e 0x5044a5805f009a 0x18e4222856708a2 0x32041158121025e)) (q (w 0x1a84176834f04be 0xce42398b270d8a 0x1ec439f8537111a 0x29b441387ad1666) (w 0x27ec3e38aeb1092 0x321201dc003076e 0x3640fe8a5f0da2 0xd8c4bf82390a1a)))))) (q (q (q (q (q (w 0x2bac424803b0c02 0x29b43e388271952 0x24d446183b713f6 0xce429a85310a5e) (w 0xee0018537111a 0x19fc06f8d6314bd 0x70c2e6404d8a1a 0x187c4c386850b1a)) (q (w 0x349c59a8391072e 0x11c43584f702e6 0x1be22b804d04ce 0x19c0cc8269036d) (w 0x14340fe8a5f00de 0x67c152406f8006 0x1ae44ad8a230b8e 0x158c001806f12fe))) (q (q (w 0x230c4d0826d1092 0x288c27b825a80df 0x67c06582a510d6 0x73c13386390ff2) (w 0x2464bf860108ae 0x19c2e3801512b5 0x158c001898b0122 0x3f42b281148123)) (q (w 0x143e3888d13f6 0x11cc028886b15d6 0x256c52f804d04c2 0x244286812703fa) (w 0x9b4424806f1296 0x230c10980031342 0x367c628888c80df 0x1694489804d10d6)))) (q (q (q (w 0x14340fe8a5f0006 0xcf401d886a809b 0x11cc27880c301be 0x16ec0e440918006) (w 0x259c36c80eb05ce 0xbac0b588310912 0x21403e83910506 0x84c57c80fd00da)) (q (w 0xabc136888d15e6 0x26840c180050076 0x1e9c22b89ad1092 0x37c2b2809110d6) (w 0xc04256804d0186 0x256c23984f11186 0x297c0288003024e 0x2232002c50d03fa))) (q (q (w 0x115c6cf8c8103de 0x145c43580911226 0x8140cd80cb054a 0x256c2788473000a) (w 0x16001850d024e 0x872026c9cb0539 0x44a889530266 0x3a43208ac280db)) (q (w 0x1c408c859710fe 0x13c440684591352 0x60410e86930c02 0x254a038c0030312) (w 0x1c41b840858002 0x60433680850006 0xf840778241054a 0x1b400182a90a1a))))) (q (q (q (q (w 0xa940c0866d0006 0x14341f080ef0482 0x3a46ce40718552 0x11cc6cf89130a72) (w 0x266a042c0b509e2 0xd407482fd0f6a 0xd600180b50a72 0x21240ca827502c9)) (q (w 0x236c3da817105fa 0xd448980f1135e 0x14dc27884730312 0xaa4286808510d6) (w 0x25d4026888d016a 0xc15281810cda 0xbc1fc40358806 0x4644a584450b22))) (q (q (w 0x21246408e230ad6 0x236c4d681710f8a 0x223407889af0a6e 0x25d4026891309e2) (w 0x19b425681b30df2 0x11cc05a82a50302 0xd414082830006 0x22342788d9e806b)) (q (w 0x2d44ba891310d6 0x30441a8408588e6 0xa9205cc9a10426 0x1f1c2b740cb82f2) (w 0x14dc0b784f7189a 0x25fc30089750006 0x53c09c866e81d7 0x62456880eb10d6)))) (q (q (q (w 0x171c026888d054a 0x1340cd806e809b 0x25d44ad80cb13da 0x19b414182850bda) (w 0x13601a82a50302 0x134201824112b5 0xb3c4824035806a 0x1c4142829c809b)) (q (w 0x175c41b4035806a 0x21fa037c90910ee 0x52038c9510a6e 0x19d2065c0011316) (w 0x212075c9d30016 0x10ac50040f58002 0x2cdc59a8acf0b96 0x115c0b986eb0a5e))) (q (q (w 0x2904424825f049e 0x21ac042833f0b72 0x268411c800112ea 0xbb40e9800b01b2) (w 0x11cc245830b061a 0xc263810901de 0x22a2042c0eb006a 0x3c457b41058d32)) (q (w 0x1c443f833f0237 0xbb40018951120a 0x4be08480ef061a 0x13dc62785771099) (w 0xd5a09ac39d1a66 0x214082830b1342 0x13dc08d4139806a 0x244c435888d105a))))))) (q (q (q (q (q (q (w 0x3bc18682ed12ea 0x210a08dc0030212 0x20b4441886302da 0x117409a811a8283) (w 0xc340018141025e 0x19c075810901de 0x14bc17f8a1104e6 0x36409c824f0dd6)) (q (w 0xc2c04281051342 0x117c572411b806a 0x74097c4f70d8a 0x203440a89b10f9a) (w 0x74c1ce81358d26 0x3bc18682ed0006 0x36411c80eb0212 0x2b920a0c035020a))) (q (q (w 0x252c59a871d0856 0x1b14300897f024e 0x1f1c3e489b10f22 0x13dc22b817304ca) (w 0x5044ba886b1092 0xc3417681d308ba 0x8e4075810901de 0x2844139806704be)) (q (w 0x93c375852f05fe 0x4144d080d90272 0x24c01a830b010a 0x216042811b02b2) (w 0x1052049c1271281 0x1be44ba89090b8e 0x25d41b880eb010a 0x3ac00186f90237)))) (q (q (q (w 0x6dc0884139810a 0x46403681990b26 0xc3400184ad0b8e 0xd34075810901de) (w 0xd4042800b01b2 0x19c0e9813480db 0x3bc18682ed00da 0x8e400181390212)) (q (w 0x1b601a800b01b2 0x14dc07884f706fd 0x1b4446891310d6 0xc3417680030df2) (w 0xd4042810901de 0xa3419f406d8272 0xadc036413589c6 0x2b3c2e5899c8273))) (q (q (w 0x5cc46d853508ae 0x74c07483c91092 0x21ac06c81190472 0xbb423980011186) (w 0x3bc19f800300da 0x50601a830d0212 0x20544d887cd025d 0x1344ad414f901a)) (q (w 0x50609c80670282 0x36411c814f0d25 0x3bc0a08699029f 0xc01a82ed0212) (w 0x16742cc416583a6 0xc340b2801c82db 0x7601a813900ce 0x15442bf866302d9))))) (q (q (q (q (w 0x50428481390cc2 0x5ac05f8d1882cb 0x2fe342808702c6 0x2cfc4d887cb025d) (w 0x261c1cb8b1b0f1e 0x1b4408a803d017e 0x12b40e981271296 0x67c43582390a12)) (q (w 0x261a05fc2ed0536 0x22454b85eb0b9e 0x2bac424882f080a 0x20744138a770f9a) (w 0x12b44bf86010d8a 0x244c033815905da 0x166c058886b09ee 0x4e40b280bf0556))) (q (q (w 0x3bc042834d0692 0xc3418582ff0212 0x50434c80d90006 0x1b401a80eb003a) (w 0x169c3be85e88163 0x49c16383470782 0x2fc2cd860b0162 0xc2c186800302ca)) (q (w 0xd2408480ef05fe 0x1a6406c85090272 0x21401a806d0282 0x7604286f9003a) (w 0x7408d86f90109 0x79a00ec00301d6 0x254400089750a0a 0x7414080031162)))) (q (q (q (w 0x192428288b680db 0xa0401a830b0b32 0x7fc00e4085803a 0x120c2e0831c8163) (w 0x17d41eb80850162 0x21600e80350616 0x34b428a868310b5 0xd42fa80d9010a)) (q (w 0x217a042c01d0502 0xbb40e98105029e 0xc3408480ef0006 0x1b40428001006a) (w 0x964613406d8006 0x1a8429c868901d2 0x26c414087cf0d82 0x2cba058c693101a))) (q (q (w 0x8a4228839705c2 0x1504433885d15a6 0x138c27b84f509ce 0x26c43ca8ca30162) (w 0x1a4c406880b102a 0x122c18682ed03a6 0x7140c4830b07ae 0x171c08480ef0006)) (q (w 0x1b434c80d90382 0x2c600e8281006a 0x740c18c750a71 0x14dc25c40b18162) (w 0x14e42a280e9111a 0x2fe140800303ce 0x3ae27b813510d5 0x3a40d1879912fd)))))) (q (q (q (q (q (w 0x18f429c8c2d03fe 0x46e00e82810006 0x1b0440e89ad017d 0x142434c82ed0236) (w 0x171c05880eb003a 0xc3408480ef00da 0x2fe0018397006a 0x1a641eb83950905)) (q (w 0x7401a830b00da 0x252c093859881d7 0xa0403685c70a12 0x46e07580b1003a) (w 0x70407580bf130d 0xd4036869901b2 0x46c058801d0502 0x1b605880eb12ea))) (q (q (w 0x70437d83c3027d 0x214000810501b2 0xd400e828100da 0xf0c4e9401d8006) (w 0x1b601f80358df6 0x3d4026c04d1445 0x2160ac80e301be 0xabc4bf80610009)) (q (w 0x115c01588490c02 0x2440d4803b088a 0x25d44358913067e 0xc0e9800101ea) (w 0xfc07180df0186 0x60c263805100da 0x13400e80d5001e 0x3c0c184c701c6)))) (q (q (q (w 0x161a002c01d01aa 0xe1428c8de10a42 0x1bd42d986a707ca 0x37c00280ef0212) (w 0x1b401f85b101c6 0x32a002c067003a 0xae0028003098e 0x60c00c85a11209)) (q (w 0x202c4d88a770652 0x131c5118693101a 0x254c09980ef0b12 0x283c4a88957099a) (w 0x73c180800f0056 0x35407180df000a 0x16036803f003a 0x17fc657860101dd))) (q (q (w 0x62414f82a30b2e 0x19c0d1804f0d2e 0x26a453b8a971752 0x1624349880d1016) (w 0x288c001803f0b62 0x60c48280051432 0x6600e80e30c12 0x254c01f852101dd)) (q (w 0xb5a015c01d01c6 0x389c43f80e902de 0xac5cf883f17a6 0x25443048a0f0032) (w 0x288c071800300da 0x6600e80051432 0x11c29081331a4d 0x20fc03385e702e6))))) (q (q (q (q (w 0x1be432282af0786 0x254450c83970032 0x38c06f8003141e 0x1b401f85b1003a) (w 0x15a441b4019800a 0x19c192871d0b82 0x8d45978015046e 0x2ccc298836f06ea)) (q (w 0x2fb40aa8229167e 0x1e9c3d68193015e 0x11cc1db833f08a2 0x210a015c397016a) (w 0xabc03387ad126e 0x25c4431801500f6 0x30c0e983970056 0x6401f80e301be))) (q (q (w 0x354007806d0006 0x88c41e4015803a 0xb45d282af13f6 0x30c00a83df1282) (w 0xfc00e80e301be 0x1400c8473016a 0x5637c806d0006 0x1400180011295)) (q (w 0x297a015c0150032 0x2fb40748001000e 0xedc19f89fb0f8e 0x35407180df0186) (w 0x1400c80b5003a 0x1601580150006 0x54002800112e9 0x16001806d0032)))) (q (q (q (w 0x14a00ac04f00cd 0x1b4400340198602 0x60c48989af111a 0x26b427e80d514be) (w 0x1ec4fd87c70f4e 0x21ac05a80c31296 0xc00e80df0002 0xae140849e800f)) (q (w 0x32c00389d312e9 0x274a003c0030002 0x1342016c0030196 0x943518177027a) (w 0x209c22784490762 0x1eac048803b135a 0x25d41db87a714da 0x262c23980c3005a))) (q (q (w 0x2d406f886b09fa 0xc00e8001000a 0x1822003c007077e 0x38c4aa81050032) (w 0x274c00cc005003a 0x21fc0428066804b 0xac0018a030032 0x182400280e312aa)) (q (w 0x1c012801d000e 0x20fc5e980708033 0x11445cf81330ad6 0x1a4c40a87cd12a2) (w 0x286423d80ef006a 0x41450780df0032 0xac48280030962 0x1c304800512aa)))))))) (q (q (q (q (q (q (w 0xe263801d01c6 0x1a84297869d110d 0x11443608e2302aa 0x1f1c27e82f90042) (w 0x2e94536882713f6 0x1600180cd08e6 0x25bc5ea817512f1 0x11cc0108003000a)) (q (w 0x1e544890c800b 0x219c1a08003008a 0x8409d86f9000a 0x12440a68006800b) (w 0x1be40108003000a 0x14ac0328856800b 0x138c41b88771132 0x10c0e889230836))) (q (q (w 0x242448785f70292 0x1f5c165873f14ee 0x74c2c48d8f0fc2 0x19f437c86b30006) (w 0x1d40a68543000a 0x192c33e800300ce 0x1e37c80bd0cd6 0x1c03189f31281)) (q (w 0xfd424940078df2 0xd04346885d1616 0x8409d84cb13e6 0x6633e86f90006) (w 0x62c481818f1285 0x217417c828f1512 0x8409d80030d1a 0x2a24481401d80ce)))) (q (q (q (w 0x8409d801d008a 0x1c27880190006 0x2a24001401d88e6 0x1b145dd8d8e804b) (w 0x13c40128af11216 0xc149800300ce 0x53437c8dfb000a 0x1c2788019003a)) (q (w 0x363c2a1402b88e6 0xac24987ad177a 0x19c00e8dfb029a 0xc00384f10032) (w 0x1e00286f908e6 0x21dc19282190dd5 0x8d459782370476 0x1eb40748b3315fa))) (q (q (w 0x4ec0e9849317da 0x14bc37c84730042 0x6629a85310a6e 0x7637c821b1129) (w 0xc941cf888906b9 0x31c00e83210672 0x14d41b783750032 0x2bc29785370a62)) (q (w 0x8409d84510326 0x1c00284730006 0x14bc00e401989e2 0x2e943d389ad132a) (w 0x11cc010813b019a 0xae0018007000a 0x4ec265834110c9 0xb633e86f90042))))) (q (q (q (q (w 0x2f5470a8b0f0495 0x221201ac3bf1212 0xacc19c84cb1752 0xd4078802b1512) (w 0x2cfc4ca852f041e 0x1eb407489ad14ee 0x13f45d28bed0f4e 0x1be42398003019a)) (q (w 0x1c00283970cfa 0x754033402b8032 0xd642688850682 0x3c427d802d1511) (w 0x8409d8003006a 0xd0454440358df2 0xd201dc00310c6 0xec5ea8d9309c6))) (q (q (w 0x8409d801d0672 0xdcc6bc401d8df2 0xc1658067005a 0x14bc4ca87b51352) (w 0x1400c802b003a 0x1aaa002c00708e6 0x4ec622838b0c96 0x5c022401d8042)) (q (w 0x8409d890910c6 0xccc42b40178df2 0x5c00e848d06ae 0xefc00c802b000a) (w 0x8409d86f9000e 0x11d4665800e800b 0x3ec1ea8cca800f 0xc26a800e802f)))) (q (q (q (w 0x2f432780170916 0x77434086f90d3e 0x660108691000a 0x641a0827d00e9) (w 0x2f434f864f002e 0x1a04010813b0df2 0x16348800503ba 0x4041d088b30189)) (q (w 0x53460640198042 0xae00280bd00ce 0x1a7c00b804b00e9 0x1a0405e864f0df2) (w 0x1a4400280b503ba 0x27cc01540058042 0x80a002c6f9000a 0x82a00bc0051b92))) (q (q (w 0x1b1a00bc0170b3e 0x33f400b402b9252 0x241434a8024802f 0x6b2012c00504a2) (w 0x12ec5d485f708f2 0x1d0c00d8ab70fce 0x15441f80790e82 0x8541fe80a91996)) (q (w 0x3429780f1001e 0x112c43f83211426 0xd5c42f84d505ba 0xd04011864b1482) (w 0x254433e80bd003a 0x1acc010813b03a6 0x27cc49e839712ae 0x241400b82cb00ce)))))) (q (q (q (q (w 0x944a9800304a2 0x7600286910962 0x290c13a8173107d 0x217c0e382f91482) (w 0x4ec00e83410266 0x27cc49e86b30042 0x241400b82cb00ce 0x944a9800304a2)) (q (w 0xf1c2b8401d800a 0x217c29782f902de 0x4ec1a081d90266 0x28b434086b30042) (w 0x740ee801910fe 0x19c4f9893d08a2 0x241400b86010596 0x944a9800304a2))) (q (q (w 0x254200bc0050d22 0x1a0451680170886 0x844f9801d03ba 0x94448282cb00ce) (w 0x1be434880050006 0x5e081800e800b 0x6617c84f70d89 0xef2002c59f0009)) (q (w 0x2a8c6a987d31876 0x860fa8066803b 0x8e5518d53001d 0x96002869312e9) (w 0x11f46f482c319c1 0x28bc365402d875a 0x1a9c4c040359452 0x241c0d28ad88077)))) (q (w 0x15542ac800c807f 0x1a1c08080408087 0x116342841c8083 0xe9a023c68707d9) (w 0x2e2c05a404b8ab2 0x13e35383d2809b 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,52),(2,249),(3,14430052488),(4,117112150016204),(5,163),(6,14631420108),(7,1196166),(8,940910600928272299739285790842),(10,9195020328),(11,12282159250),(12,14020088505352818434077),(13,126034243265919892595023877),(14,118211795288118),(16,1044926384022028328),(17,14430150792),(18,25234767968),(21,633901773896676366566597238994),(22,76472749413385053704609954),(25,126457260597391),(26,5192923331157109817544558197047416),(29,1153060609204003004),(31,1139528365683712054),(32,118211594469535),(33,14967038156),(34,1153060608331669711),(35,126458535796936),(36,59489890207579233004888689874076762128),(37,127008023109833),(38,549486988999696413),(39,1139536614706045090),(46,1843241),(51,1376296),(55,106393737087174392517722166),(57,16980385847),(60,389300641935232441916208542080267184160785),(63,9076843046387410673871),(67,609136323133382041685091147919),(68,67707225388769673665978503),(70,1139541013222342862),(71,12101528030949210136644),(73,1031447474265129032),(75,1126026365579485343),(77,127008023134343),(78,1612345296145489967),(85,9150125539249365631007),(86,1540298698364862486),(90,8322211925),(91,1114133),(92,77380476935361996866814114),(93,77682486997832464585646227),(100,1040449725517078711),(104,15101296859),(109,8117526762517597233299),(110,117111142899764),(113,14295408692),(114,117108525670452),(115,954848892909928501),(118,15101255885),(119,16912449588),(133,14430101663),(134,913631789253496119636640579588),(137,15975623494759893843988),(139,15101255887),(145,846825948168123464490605592598),(147,15369674953),(150,986392782670373014),(151,7708187196957802591970401326579741),(162,9150584977883774517320),(165,4612122919274396909628),(180,8191210156572640796814),(186,37782658488111104241606685),(187,1711436583985127484),(189,16980386007),(190,12282380438),(191,14430134455),(194,1117015317564457080),(195,14021056788617746817097),(200,1135007169977983029),(201,31133418946815949248544841),(203,1117016416606322808),(206,12986944727639021772873),(208,125355869642805),(210,139102516093015),(211,14295408774),(215,262460819745340580137078677510),(216,262474118076930293647676858374),(229,1035923583082487942),(230,1035927981732978822),(233,67),(235,37782510914157413711216669),(237,990909030104334388),(240,65969835572562788519445135619644628998),(244,14362001463),(252,1044931881580167208),(253,1013427578130604118),(259,10671546502),(262,1052281677784264068520481103889),(264,139104194715838),(265,102266259734690),(267,14021128846212858257453),(271,16980041823),(272,136353871487096),(275,12544348973407935283220),(276,1860043277463117903),(280,106691098052134158999961620),(281,140752589611209),(286,1040449725382860996),(290,7464189208262703357088674898829318),(292,272377942098479825194458595342),(306,12986944728738600034321),(316,14362787926),(319,11990861078954968186946),(322,12013690932),(327,37782326446705681499455508),(330,999901932285042838),(331,12987070831176427577376),(342,932341889620869256),(348,1153025969889755293),(349,139104596975789),(351,104465886920854),(356,14899929271),(361,37782510914157413711192081),(363,31133418915280302805082134),(365,5111771402567171170161966808481940),(370,3579060206902842753046),(372,37782732347132897147518996),(385,9298113876332685008950),(388,14430052535),(391,1000370404307623117354906796076),(395,1711436584052219964),(396,7822239228153448603702),(397,14295474312),(399,9298010295745312423989),(402,12818235422),(403,104465886683271),(405,105014904504479),(410,1035945576267456614),(413,4612231000715100921876),(414,29319919527918515348176916),(417,1098998719897116820),(431,9150292208173934755960),(432,2150183033198864486649485104529412),(433,37782953658532082238308398),(436,116009349562502),(437,963886880704634934),(443,1031448024021835924),(445,1139536614236217506),(446,17181409452),(449,4464548965584470269981),(451,9150648037080355012728),(452,1117016417612955768),(455,1139537163924217958),(464,14429708424),(465,4990076945549982334363380362035355),(476,1035941177416278150),(477,1540284404982276118),(486,15385543905566645854268),(488,1878069770264928316),(491,105015642783906),(492,139103724609698),(493,127008492937378),(498,16980222004),(499,14295416966),(504,959380530956247174),(507,8117274540596761092236),(509,1071978769857044646),(511,1008906380210077749),(512,1477231810236194886),(521,1153060606586691772),(523,108313439240333),(529,139103053660317),(530,139103053717710),(531,123709689569481),(540,812186593374775202268605653062),(541,1153060607257886927),(542,123710025089228),(559,1585320401323089999),(560,9224480036175314411670),(561,1130524467044843668),(579,74357940935342691024519315),(582,140749300842653),(590,8412710707491904209032),(593,120960574849172),(599,71335183677961896652873934),(619,1139547059529613432),(621,15938549880221713530900),(622,118211661512887),(624,1564844),(626,108207937653497155371720774),(628,9150598491986426708088),(630,8191210155471250104462),(636,16980238519),(640,554663333667964613441755398280),(644,16443416628),(645,121510330744989),(649,1139532216055480416),(654,2535568626638510956890274725855252),(660,9298167940976811319452),(661,9297978754047796494389),(662,14429708436),(678,14429905031),(688,1008928926440464542),(711,15436906723),(725,33551491928950896100589612),(727,846763051944411229),(734,1499283),(746,118211795869897),(759,933482356561556463124147208240),(766,9076843046387410583591),(777,69520835587228885514117270),(779,66498779337645338905329716),(781,77380587633871626778017980),(790,131407076245678),(791,6653432572926158456982218486628401),(794,1477220814515478536),(799,7859209280796557885492),(801,37782953658532082641051652),(803,12282282134),(858,1108007568553976006),(868,7181353014),(872,136350113390712),(875,9150233644883486449693),(885,140753462083774),(894,1130507972356915350),(898,9150598490336890331256),(903,139103590408354),(908,15385147558010427047996),(911,1153060609338237118),(916,9445872511700381974702),(917,3547409),(927,3547421),(931,3547423),(933,106389051208812818512216095),(936,1657385142522028080),(938,131407076245671),(940,1612380482732572742),(943,14942340130748496445506),(954,6862963503626974257287),(955,3547447),(956,139104864895030),(958,1126026915335233695),(961,3252549),(968,3449161),(969,3121273),(970,3514697),(991,9150625492690382504056),(992,12618036865013211799574),(998,3514721),(999,563016480049487932),(1005,1711436586065633340),(1017,123155101302880),(1022,3022969),(1024,609136020496080754009288392838),(1025,15101313244),(1031,1540298698834763798),(1039,609136625549358436973267959942),(1046,711654512695975969),(1048,1117012568181407864),(1058,74357424408477183532851350),(1068,16980492471),(1069,136351724003448),(1084,4612231007314922168349),(1093,75566940559948561356415126),(1100,6715317451105015078933),(1104,9113547359708362563741),(1109,12986944727638283509791),(1120,77380587624847383616520312),(1122,9445872502903752286414),(1131,9150296695278269636637),(1133,29319919527919614859411478),(1135,2072759),(1140,15101313117),(1152,824256599887724694),(1169,137455464095903),(1173,122060220833975),(1177,544994933439070225),(1186,77380587633871626778149073),(1209,9076870063034956439702),(1217,614084757342319351332116553848),(1226,12618036868861838114889),(1229,1540282755446382614),(1234,1108003720128938134),(1236,3416421),(1238,3383639),(1239,12618009843415648755743),(1240,3416445),(1242,131401304367238),(1243,140753462083795),(1244,1540282755446104086),(1246,1153060608667254997),(1247,1531274456680013844),(1248,122060220809366),(1250,13208364209365737611302),(1252,12617964806318856790047),(1260,139104597278908),(1264,87421510402190),(1268,136350113267832),(1270,17247993976),(1271,5534446611061212356630),(1277,3416405),(1278,1139544861647274146),(1281,13490184327),(1290,959379434061930644),(1295,12987512183940916576288),(1299,139104663568468),(1300,9335169515514951745656),(1301,262470492037476332793191841836),(1307,1612349146651205670),(1309,968384434159239314),(1312,17181311135),(1314,104465887019158),(1321,14295416979),(1325,1044947826982305928),(1327,136349240836216),(1328,1008923424519667808),(1333,29319845709414273399390228),(1334,3514709),(1338,544989986912116756),(1339,3383655),(1343,14295474326),(1346,4612231007314922176541),(1351,703187724824897537175839735820),(1354,31133418946813199529541654),(1361,118211795378312),(1363,13490110609),(1364,1071984270166999238),(1367,9126993941),(1373,29319845686892427106058248),(1375,1153060609338491102),(1383,37783433305410893599178784),(1393,1153045213960839369),(1396,12544222866021097578525),(1397,1585320401322614801),(1398,140752589652175),(1400,1026920778988101686),(1403,309514329740872988338164072470),(1404,138000387637410),(1405,1153018272503029917),(1415,8412616117598292582454),(1425,1477234008990990404),(1431,14610298737421724516418),(1433,3481969),(1434,4058720595962860273696),(1439,3481929),(1441,109960827248721),(1447,1108016364915245215),(1452,29319919505397767626555414),(1457,9933226007),(1458,67707446857794294348103816),(1466,1711436586065633372),(1478,113260906135695),(1481,15237506057473788264470),(1484,77380513720764852942020770),(1487,4612231007313512865809),(1488,1116992771199508521),(1491,2150128559605231334346751075393563),(1496,8117414164280441471121),(1498,136351656091689),(1506,3468402264857574031380),(1508,103915527094429),(1526,31133234447846165530722324),(1534,14429905044),(1537,3481959),(1554,4464575988282216226838),(1558,12282380454),(1559,14698602694),(1562,1368199),(1574,15385147566807594008612),(1578,139100905914530),(1598,12986944728737324982289),(1603,16980304031),(1609,139104731513022),(1616,16040902799),(1620,1711436584052023325),(1621,1126030763626258622),(1625,1711436584051941421),(1626,1116979029250982008),(1628,1612345298024325127),(1629,1612345298225864751),(1634,1135029716073283614),(1637,1204360),(1639,1004420926617862174),(1640,1008926177124515936),(1646,623995532539951397781544075412),(1652,9003038045797384519828),(1655,1004420927825969182),(1657,1657393389127729200),(1675,70126110207823587592184006),(1681,4612140935321771122724),(1688,2891897),(1693,981886983952621719),(1694,1585320401457348681),(1705,14429520007),(1711,544988887400448032),(1720,16980287645),(1733,12544240884268099248148),(1741,1585320401456848913),(1745,14430150815),(1760,1108003719927685270),(1766,1098995421161300116),(1767,544986138151632964),(1771,1153056760980685022),(1774,118208171507848),(1780,1139528917520589001),(1782,117108525678728),(1783,10067435560),(1796,140751515803838),(1804,118210252169382),(1809,12987070831177568526409),(1822,1711436585125765173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2570404 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x207a029c00b07b5 0x19cc01540618d0a 0x18e303862e8057 0x19a008c6b30021) (w 0x9c4033406584de 0x1c6134806680db 0x19a03ac27500cd 0x177c033407b8ba6)) (q (w 0x2462ec8066810b 0x19a054c26b00cd 0x7b403340af83ca 0x15602a80668163) (w 0x19a02cc05900cd 0x6d4033405b80b6 0x2fe0dc8066817b 0x19a062c1bf00cd))) (q (q (w 0x78c03340c7837a 0x3560dd80668197 0x19a06cc1f300cd 0x73c0e5406783ee) (w 0x3ae0e785e481bf 0x7e207ac1ab0491 0x31c15f41058342 0x46e33b85ac8213)) (q (w 0x196c32e80330745 0x222c0b581670c96 0x404343855d025a 0x4ce224874a825b) (w 0x28a09ac0c71859 0xa013c0a7004e 0xc9c00740a3859a 0x40e0818dee814f)))) (q (q (q (w 0x5c08e4139801e 0x3e452940179996 0x4ee053801681f3 0x3a09ec0f90271) (w 0x4fe5fe854d01a6 0xafa0a0c0151aa5 0x184a06ac0d5021e 0x1a3c23e89a51b82)) (q (w 0x5266178cd0821f 0x334206ec0dd0fe5 0x14240728a150686 0x53607e820681cb) (w 0x322087c107021d 0x298408f40c982fe 0x16c16689090206 0x53e001800512ea))) (q (q (w 0xf720aac8011349 0x37a41c081db0a52 0x175423e8c2f19a2 0xeac2c7848682b3) (w 0x49c289828519ba 0xeb430b8a3b0c7e 0x1a1c458850902b2 0x5220acc5d508fa)) (q (w 0x5262ea8381079e 0x3741d680291349 0x37634381590292 0x6820a4c05b0239) (w 0x31c033802100ca 0x11f40aa41598122 0x7e40e6802082ab 0xafc05e821282c7))))) (q (q (q (q (w 0x2f648083d7050e 0x4a40958775001d 0x3a0b2c16702d6 0x3a40a440f981f2) (w 0x2714049896c82db 0x25d40008951146e 0xb444ba4093800a 0x3a0bcc003000a)) (q (w 0x4d609a81030512 0x25d20bfc0a31211 0x12d20c0c0050146 0x4d20c1c4b70852) (w 0x25d40c0890905a2 0x30920c7c003000a 0x920cac3fb0a5e 0x65430f8b931016))) (q (q (w 0x53c0748941072e 0x63c4b783330c8e 0x25d4000895102f2 0x100435e4025800a) (w 0x940bf41958c0e 0x960d1800512ea 0x2504000814f12a1 0x53e0bc800512ea)) (q (w 0x2424344833312e5 0x1f0429780e90302 0x16dc30f8641132a 0x202c4d68a770126) (w 0x144ba80250d26 0x63c4b7814f072e 0x352049c95f004b 0xc4c1ac40d58666)))) (q (q (q (w 0x155404689bc829f 0x2361bd804f084a 0x1a9c27c84250055 0x375a0bcc08d08fa) (w 0x194109417f8c92 0x1bac1aa86af0c52 0x152c02941818dd2 0x45c023800c831f)) (q (w 0x140c213404781da 0x10f2076c5830b02 0x3b657180ed0a9e 0x27a08bc015001d) (w 0x19c11782ad171a 0x1b602a806d03f2 0x3204fc4471155 0x9c052806b0102))) (q (q (w 0x1ae07e89b4804f 0xc54040c06506f9 0x215a052c6f5091a 0x21dc22883190706) (w 0x95470c40fd9212 0x13e442c83330c5a 0x321c05280fd0333 0x16f400740fd8016)) (q (w 0x3f448a819b81aa 0x25340cc890281fb 0x3f600182cd01fa 0x222c019865d0081) (w 0x29d414986c08067 0xf2c00f85b70c76 0x14cc59781e10736 0x11447118187013e)))))) (q (q (q (q (q (w 0x26c44fd890909e2 0x1e544058a77101a 0x7e34988150f9a 0x7a04fc0cd0675) (w 0x1b2400181d30336 0x66c43b401f895a 0x102096c325025a 0x35426e810b0772)) (q (w 0xc940968857109a 0x3560cd89028083 0x35400f819b1219 0x28c001809f0082) (w 0x241200fc04701fa 0x187c65540418336 0x194038875115f2 0x102051c34f04be))) (q (q (w 0x7e001801f059a 0xdaa020c5bd0271 0x402080d583d2 0xb34482401f803e) (w 0x7c085c04101fb 0x1c427082b8803f 0x4b637d848d00ca 0x89a00fc01f0005)) (q (w 0x13c44fd89b1062e 0x61e07d800e8273 0x86010803902c5 0x2432003c05b000d) (w 0x1c00f4039859a 0xd3a00fc00101aa 0x10400f40d580ea 0x58e00081fa803f)))) (q (q (q (w 0x16603a805903f1 0x7e020801f01f9 0x3f61ab80710571 0x3200fc01f0005) (w 0x16c617804b14b6 0x373a048c3ab0122 0x242458783030f9e 0x5bc53541998d66)) (q (w 0x226442b831910ee 0x245422880a5190e 0x66e0058903161e 0x187c12f816f1669) (w 0xd4442b831910ee 0x321c38783d90422 0x66c22886f5014a 0x7c0058903122a))) (q (q (w 0xccc0638e18814b 0x29600f80a5018f 0x29448488df12ed 0x6641488d22814b) (w 0x28a0ccc9031216 0x2c36d86dd0ffa 0x28c040848c8147 0x7c00586291792)) (q (w 0x1bbc25e811c8103 0xd3c03280af15f2 0x1b4698806e8147 0x1ec27884e10672) (w 0x2f24051406d803e 0x1a142e285c3017e 0x163403d806d0102 0x240c04f88570332))))) (q (q (q (q (w 0x31c052801f0016 0x31c484406d803e 0x1492036c01f00da 0x27f401d85550846) (w 0x2c1ec8671009e 0x1b201dc6f5008a 0x11600f8091059a 0x5c419e8aaf11b5)) (q (w 0x1b629b847308ae 0x11400f813506d5 0x1bc00081e880df 0x63c0b14001808a) (w 0x42c001801f0002 0x11629b8d9a8003 0x248c5208b990301 0x1bec34285530672))) (q (q (w 0x332c073811e80df 0x600080028103 0xd1404180a904b9 0x345a041c629017e) (w 0x3ac1f483a5086a 0x2c02788c5157e 0x33ba027c6f50d0e 0x27e2978cc51c46)) (q (w 0x37a000c2d10001 0x400140a384a6 0x5ac34380328003 0xc405140338202) (w 0x3fc0b580970dfa 0x25e19989148063 0x37a4021802d097d 0xb6005847d0d0e)))) (q (q (q (w 0x16c2628aa31475 0xee2021c47d020e 0x1a1c00086b50282 0x3ec08b811e8147) (w 0x1a1c0a084c307e2 0x4051800b08fa 0xbc0148b648147 0x14c00380a28053)) (q (w 0xaa003c00305a2 0x1a9c28d86f5011a 0x3a029c00b08fa 0x29602a80a39546) (w 0x3400080530321 0x2a600385590aaa 0x400586f502f1 0x41c084810e815f))) (q (q (w 0xac40578097018f 0x2a61df80010152 0x15642aa83e50019 0x2a605480ef000e) (w 0x215c057c18714fd 0x152c484852f150a 0x7206fc001000e 0x37c0b8883700aa)) (q (w 0x44848ccf0282 0x7605480070a96 0x72052c0a51059 0xccc063401d859a) (w 0x7600e83bf0002 0x142423e80e31b99 0x15642aa800d0153 0xb4400e8001000e))))))) (q (q (q (q (q (q (w 0x155400680010152 0x8a00ec0070ab2 0x14c4a6802380b6 0x15642aa800d0002) (w 0x2a12029c01d000e 0x504057885d0a5e 0x31e00e8001000e 0x504063805b0145)) (q (w 0x14e16880530002 0xb440a080af0149 0x1c2ae800100a6 0x155400680010152) (w 0xffa029c0070ab2 0x744a086870086 0x14c003854b0002 0x372021c2d10016))) (q (q (w 0x14c4a0804301ca 0x1c2a58559003a 0x26c00740078002 0x1b9a00ec47d01ae) (w 0x291415f865f0eaa 0x14e12181b08087 0x69a039c0730ef1 0x11f4252809b8282)) (q (w 0xd4a051c95b144e 0x1a9c03280b9065a 0xc544f68687091a 0x13cc435800b1326) (w 0x264c4ba84e30146 0x2be2a68bb48153 0x11f425280d7001e 0x264c271895b144e)))) (q (q (q (w 0x21ac09f8bb48173 0x2a405c897509e6 0x46407d81168153 0x3845da80b9823e) (w 0x21ac278895b027e 0x2a64ba80a909ee 0x21ac65a82211bdd 0x2e404d895b09fa)) (q (w 0x174054817b1326 0x84a04dc0050152 0x2c19540a98016 0x31e0058afa8173) (w 0x2f2206ec00b15f1 0x2c62a40df8016 0x396005836881c7 0x1c3a073c00b07b1))) (q (q (w 0x2c4fe40eb8016 0x3ee005848c81df 0xdea085c00b07e1 0x2c0b2410f8016) (w 0x4b6005812c82c7 0x3f2046c00b0119 0x2c05e40fd8016 0x2e005806e817b)) (q (w 0x1094085810f19d1 0x28c513847d0282 0x1c41ab406f92b6 0x1a1c075803b0e52) (w 0x1bc24586b313da 0x1384032814e8077 0x5bc2b6852f1926 0x27b43438c87111a))))) (q (q (q (q (w 0x25fc6c589fb0f8e 0x26c03780cd0076 0x25d44a5845110d6 0x10ec212403b8d66) (w 0x1a9c23e808d0056 0x256c16580aa80df 0x27b4643888d00de 0xee4a586b30076)) (q (w 0x47429680d7022d 0x8840aa406f8202 0x7416d408d8d0e 0x19dc046801d8442) (w 0x8844e040a388fa 0x209c3e685710a5e 0x28c4bf86010032 0x11f40a0806f014a))) (q (q (w 0x252c228886b0136 0x4da037c9751326 0x16fc05982df169e 0xce40198167069e) (w 0x3774080852f0d0e 0x223471181f901b2 0x1f1c0c4805500ea 0x4e4147884902de)) (q (w 0x256c06682d303ae 0x252c228809b00de 0xec4c9886b05f2 0x2bc046403392ea) (w 0x7623e8677003a 0x2ed43e38a1f1255 0x25fc0c58601189a 0x368c446816f003a)))) (q (q (q (w 0x264c228886b0136 0xb2200ec94b12ea 0x5bc3e38bb5013e 0x256c06681d70272) (w 0x264c17c8033003a 0x21ac4a584510076 0x884553401d92ea 0x522019c4571092)) (q (w 0xccc021403b8442 0x72021c687020e 0xb44ad403b8076 0x15640218bb4805b) (w 0x122c35989ed009e 0xb600e803b005a 0x8f4207840d070d 0x39c61788310826))) (q (q (w 0xb41d589ed0096 0x2702016c01d0d66 0x514110800f090a 0x44c010403b877e) (w 0x6142b88a5b0fa2 0x244c13d803b0a5e 0x16c04d8041010a 0x8fc5d340218066)) (q (w 0x50c67986310266 0xde439f8b330f9a 0x6344148825104e 0x180417480190a3a) (w 0x256c066802112fe 0xe84446816f0046 0x262c04d805b0066 0x864c382f9126a)))))) (q (q (q (q (q (w 0x21ac01083091769 0x2440648bb48043 0x7401689930042 0x63c023401d92ea) (w 0x1bec1194021803a 0xd4a00ec01d0042 0x1c403280df0172 0x34c08b4021818e)) (q (w 0x884011c11d0232 0x4fc5d0402d803a 0xd3a00ec01d005a 0xb60a3816300ca) (w 0x21a00ec0050039 0x38c1a940338cc6 0x1bd4520833900e2 0x85409282448077))) (q (q (w 0xc84270815d056a 0x28a448989b90e3e 0x1ddc3a389ad1666 0x1f2c07781350d0a) (w 0x261c1cc87d10f8a 0x14dc16b8b590ae6 0x1bd401d886b111a 0x289c26b898b1ae2)) (q (w 0x744b480b51326 0x2302021c94b08a2 0x261c37a84f901ce 0x10c5da821f152a) (w 0x744b4899309ae 0xec44640439296 0x235c43540478a6e 0x10c025cd710076)))) (q (q (q (w 0xb2c00e899309ae 0xf72021c9930ef2 0xae01589450936 0x186c704833701c5) (w 0xac514851b093a 0x332c08f8a5f006e 0x25a405a8a27023a 0x264c35384d7024e)) (q (w 0x10c015c05b13da 0x3e2027c2cb003a 0x264c26b801700a2 0x10c0278913003a) (w 0x1940b4831e8087 0x290401083531942 0x2baa010c3390dd6 0x1f442481730462))) (q (q (w 0x30c06b8121001e 0x1b4408a816702d6 0x452027c86b09ee 0x14bc02780e10da2) (w 0x744b48537111a 0x188c097886a809f 0x26c45c987cb0252 0x1e3c3c68b3f02ce)) (q (w 0xf408b83cb01ee 0x25a41cb8451126a 0x13c037c94b003a 0x14dc446852f130e) (w 0x21a027c01d12d2 0x1f6342877d0cb6 0x13dc0b986a1159d 0x4a44da886b0dde))))) (q (q (q (q (w 0x3dc424816702d6 0x23608b801500aa 0x13c048c68513d2 0xce4297894b08a2) (w 0x744b48537111a 0x1bc05b404f8086 0x252c4b4898717da 0x2444ad84f1003a)) (q (w 0xce4297894b08a2 0x744b48537111a 0x9fa027c043009e 0x18e431b84390c42) (w 0x1bbc315802880df 0xa632b848101ca 0x19dc27287db12fd 0x118c01484a90c92))) (q (q (w 0x2421980268053 0x2623f848101ca 0x12a433b85e30209 0xc4401485610012) (w 0x261c1cb834f01be 0x1b444a5801d12d2 0x1382004c0e1022a 0x241a480279762)) (q (w 0x97c04a80fb1092 0x13dc43580e100de 0xdb401e84e309ea 0x1f1404783cb0ad6) (w 0x26c459f8c031666 0x48c3da87b9135a 0x24d44c38a95072e 0x11442b1814b1316)))) (q (q (q (w 0x122c00e89691296 0x26b440786c08013 0x34f43e387c51362 0x278401980c08053) (w 0x120406d812901be 0x743688115022e 0x3a019c0e10d0a 0x172455480c50176)) (q (w 0x25fc33b807b0b1a 0x12d431e84710fb6 0x2d644d889ad0722 0x31f40b887c70f8a) (w 0x682047c68508a2 0x2fc06c806700f6 0x1d406a80df0622 0x212404780fc80cf))) (q (q (w 0x21ac070811500ce 0x744b4802909ee 0x1a404788488123 0x37c032815701f6) (w 0x454048833709c2 0x13dc43580e109c6 0x223400e89690052 0x18406585a6811f)) (q (w 0x25fc33b807b0b1a 0x12d431e87db0022 0x1f1c3e289b1135a 0x5402a884918fa) (w 0x384019888d011e 0xa427184f710d6 0x744b4894b0012 0x256c27880288013)))))))) (q (q (q (q (q (q (q (w 0x10c4a5804f0012 0x2122004c01d12d2 0x99402f84450142 0x1cfc3e68a8f0ae2) (w 0x5bc00c8829104e 0x444435802f09ee 0x47466580c301c2 0x180429b811f002e)) (q (w 0x49c4f4897f111a 0x25fa008c01d12d2 0x21243008059010a 0x6244138aeb0032) (w 0x4e41478a6d0f8e 0x25a423980cd15d2 0x444ad84f1003a 0xb40b3401580b6))) (q (q (w 0x14bc368805b022a 0x2400a886b0672 0x117c32140158086 0x1c643e281770d8a) (w 0x33c3da89ad1362 0x545e2899b002f 0x13c400e8969077e 0x2402d801112b6)) (q (w 0x5c5e240158086 0x14dc2788913135e 0x10400bc01d12d2 0x444ad8015111a) (w 0x10c00483bf00b6 0x54418884168013 0x4a424080db0952 0x244c2de813a802b)))) (q (q (q (w 0x2419c82cb005b 0x13c418d895a805f 0x14dc01484f710d6 0x744b4894b111a) (w 0x16f419980a68053 0xbc01482cb1226 0x2ed2014c0090086 0x27a4028800f0b7a)) (q (w 0x256c4f78968805f 0x256c278801710b6 0x25a429b83bf0022 0xfda008c88d003a) (w 0x2640708a7f00be 0x13dc395895b10d6 0x2bdc3e884e309e2 0x5c422b85371b36))) (q (q (w 0x144424800f04ce 0x2234008803d00ae 0x744b48029005e 0x2f2004c0090086) (w 0x223407889130576 0x264c51380e90076 0x45c08a4011816a 0x740088968802f)) (q (w 0x1b5c55d40298012 0x13dc4f4803d00aa 0x261c1cb845110d6 0xbe00e89691296) (w 0xba021c1171bd9 0xf443e3402f8046 0x13e228856b0326 0x4a406086510029))))) (q (q (q (q (w 0x45408b80550902 0x13dc4ad886b01c2 0x472028c4e309e2 0x24074852f011a) (w 0xa4342833908a2 0x4c40b340579296 0x256c257800f0aae 0x2cbc2e481e1018a)) (q (w 0xe441c9858d00f6 0x181c23084b312fe 0x1a8431e85ff0c02 0x26c44d686c10d8a) (w 0x15ac3e387c513f6 0xbc34280570296 0x262c49a84510672 0x3a401480511296))) (q (q (w 0x744b4800901e6 0x5f42978844801f 0x744b4804f0d12 0xcc4084898700a2) (w 0x24074800f1226 0x10a007c0291296 0x13c27b886b0b7a 0x261a017c01d12d2)) (q (w 0x256c4a5802f026a 0x14dc07889130156 0x252c014800f111a 0x24074801d12d2) (w 0x26165800902da 0x244c2de83330275 0x1402004c009001f 0xb8c0548d3b04ae)))) (q (q (q (w 0x1d406a8069022a 0x14c0af402980aa 0x1d1c38f8321056a 0x261c3e886850eee) (w 0x2d6454a85710732 0x440258047111a 0x13e4489898b0076 0x252c5da84511326)) (q (w 0x2d451389d909c6 0x21ac17a82ef12d2 0x13e4489827b1ae2 0x2417689ed1182) (w 0x464c9801d09ae 0xbb4271898300a1 0xbe00482f910d6 0xa54377806b09d9))) (q (q (w 0x261c28580328087 0x25a44cd812312b6 0x3a40114033803a 0x34f43e289ad0066) (w 0xbc021852f0abe 0x374054812b1142 0xd3c06a807100ca 0x21ac4a582ed0672)) (q (w 0x8e004801105f2 0x28ac3a3807702b5 0x5c402282e50fa2 0x55c09080291092) (w 0x13d44ad80e102a6 0x24d427184f109ce 0x14dc2b1894b1316 0x17f415a4029911a)))))) (q (q (q (q (q (w 0xbe191807b0b1a 0x1af45ba836312fe 0x18f41c883930d0a 0xeec25a84b9130e) (w 0x1ddc4d889ad0246 0x34f43e887c70f8a 0x244c13d80f10052 0xbc44a582ed126a)) (q (w 0x4417c886b05ee 0x8c44685370012 0x2a52014c01d12d2 0x261c42480e902e2) (w 0x4d408b80d506be 0xa42de83330206 0xbb4011888d0a6e 0x4417c886b1296))) (q (q (w 0xb2c00e89690012 0x22840214011801e 0xbe406e80a910d6 0x264c03a807100ca) (w 0xce4176803b069e 0x14dc44682cb0047 0x24297801d12d2 0x3fc3df82be8053)) (q (w 0xa448985bd0062 0x14dc44683390046 0x2400e89690a5e 0x4402d89e88047) (w 0xa619c802d0596 0xd427c8bb50055 0x2d426b8a270dea 0x4400482ed1326)))) (q (q (q (w 0x2f12015c01d12d2 0x223401180f10526 0x13c400e89690052 0x4402d831b12b6) (w 0xac00482f910d6 0x35403688488047 0x13c401189130666 0xbb402d831b12b6)) (q (w 0x223400e89690022 0xac17c886b0052 0x2600782cb0012 0xf9a007c1a7023d) (w 0x8e36880119bde 0x69c08b8c3501b1 0x16ac07a402981ae 0x1dc1318685130e))) (q (q (w 0x18ec30383630dca 0x32a436086c50d42 0x1e4431a402b926a 0xf41b6802b1046) (w 0x8b4014811f094e 0x138410a806506b2 0x26dc0bf88490642 0x13a421a87051c12)) (q (w 0x200c2c184e30a06 0x2234297853b0a7a 0x252c00e86fb12d2 0x1cc4c982f90046) (w 0xb6489800912ea 0x198408d80b1095d 0x1382018c6770942 0xd5c1ac8029045a))))) (q (q (q (q (w 0x1fe400d810c8053 0xc44bf86010c72 0x2124251802904be 0xe24382840b081e) (w 0x16040688aed088a 0x744b4898b0b0a 0x244ba80731326 0x1b04351802a8037)) (q (w 0x1e4303820c8057 0xac41488250e8e 0x19401484a706da 0x212419084e1042a) (w 0x1c1470489b702fe 0x153c0cb8445086a 0x140c274850f0842 0x1bec016801b09c6))) (q (q (w 0xbe44c589351296 0x3c44ba80731326 0x244c0048023111a 0x3b200dc01d12d2) (w 0x25d400d80238df6 0x154c010401b8012 0xba005c6fb0016 0xe444c383630d0a)) (q (w 0x1b144e48bed0306 0x29b43bb89ad104e 0x25fc35186a50f4e 0x5d402689bf09b6) (w 0x11cc17c827b126a 0x244c07884fd019a 0x20200ec01d12d2 0x223400e894b00b6)))) (q (q (q (w 0x21ac00d895b0016 0x244ba80731326 0x1040048975025a 0x14004897500ba) (w 0x261c78988800b 0xc3a005c4e70339 0x1e0c65d8063042e 0x2cbc3af806f06c2)) (q (w 0x6ba009c3cb0026 0x1c483401b8092 0x8601f8914803b 0x14000813d04f1) (w 0x2015c005000e 0x20da016c005027a 0xa412f80751266 0x240c349880d079a))) (q (q (w 0x1bec57880230a56 0xb4010890b025a 0x1400081a5095a 0x14166802b004a) (w 0x31401b85c88053 0x160a016c1a70d0a 0x34342854f00fe 0x45c24084a50a06)) (q (w 0x1bec0168377023e 0xac01286770022 0x4014858d00f6 0x4f401c400d800a) (w 0xac256800d066a 0xb34002400d800a 0x4ac2d785ee804b 0x2a406e868510ee))))))) (q (q (q (q (q (w 0x1c40328b43026a 0xc941a780d504be 0x352014c5b1001a 0x34f441b84e3004e) (w 0x14dc09a890318fa 0xa43e685b1001a 0x940708693102a 0x4d442b4027800a)) (q (w 0x58400a80168053 0x22c03e864d0a16 0x1a1407080870106 0x1c405f833704ba) (w 0x15403340158c52 0x21dc29b8c7d106e 0x1a4c40a87cd002a 0x12b409a83371206))) (q (q (w 0x37c00285b1001a 0x45200ac025004e 0x21dc04481a7029a 0x20dc0b7805500ea) (w 0x240c2288b9f1abe 0x3427b80050ac6 0x5401481350b62 0x1e4c00c4015804a)) (q (w 0x56418d885715e2 0x9400a812700b6 0x3600285b1001a 0x69400681351229) (w 0x72006c025000a 0x14012800d026a 0x3e501800e801b 0x600680010009)))) (q (q (q (w 0x2742db8cb90035 0x32cc31d80ad012a 0xa5c0ca8e3d0c72 0x4c1e5840709ea) (w 0x2c22882291646 0x24341cb890f03a6 0x20344d889a90002 0x1e544058a77135a)) (q (w 0x204c59988150f9a 0x1f3a005c0050d26 0x30943e0852f11d2 0x4b4008852b01d2) (w 0x202c4d6800b0126 0x448689030d26 0x140d280250916 0x187c3ac83fa8017))) (q (q (w 0x1f045c9852f0c82 0x29dc4d68397184a 0x3600286931016 0x2d8a005c13d0015) (w 0x16f400681a7022e 0x844a68103012e 0x94000800b0012 0x21e2004c005034a)) (q (w 0x8c00280930a6e 0xc6c09e887710ae 0x94004805b001e 0x2409e80208013) (w 0x241a004c025000a 0x7c0048025027a 0x1400380050002 0x1800505a2))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h44 h52 h56 h58 h59 h63 h64 h66 h76 h80 h92 h96 h108 h120 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1060 85),(R u37 Z1907 37),(R u56 Z2764 56)⟩,⟨⟨Z333,Z3971,Z333,Z333⟩,(R u121 Z1265 121),(R u121 Z2100 121),(R u121 Z3028 121)⟩,⟨⟨(R u76 Z545 76),Z4052,(R u76 Z545 76),(R u76 Z545 76)⟩,(R u96 Z1529 96),Z2354,(R u96 Z3306 96)⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4146,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1749,(R (R Z2484 u80 80) u108 108),Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3875,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1084 21),Z1958,(R u56 Z2812 56)⟩,⟨⟨(R Z401 u80 80),Z3992,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1333,(R Z2164 u108 108),Z3105⟩,⟨⟨Z618,Z4084,Z618,Z618⟩,Z1553,Z2375,Z3339⟩,⟨(R Z934 u66 66),Z1788,Z2580,Z3668⟩⟩,⟨⟨⟨Z151,Z3908,Z151,Z151⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u57 Z2926 57)⟩,⟨⟨Z455,Z4011,Z455,Z455⟩,(R Z1389 u92 92),(R Z2218 u108 108),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z693,Z4105,Z693,Z693⟩,(R u127 Z1597 127),(R Z2408 u63 63),Z3462⟩,⟨Z980,Z1819,Z2630,Z3752⟩⟩,⟨⟨⟨Z258,Z3951,Z258,Z258⟩,(R u56 Z1189 56),Z2050,(R u121 Z2942 121)⟩,⟨⟨(R u76 Z498 76),Z4031,(R u76 Z498 76),(R u76 Z498 76)⟩,(R u85 Z1482 85),Z2325,(R u127 Z3256 127)⟩,⟨⟨Z768,Z4125,Z768,Z768⟩,(R u37 (R u1 Z1677 1) 37),Z2430,Z3521⟩,⟨Z1016,(R Z1868 u108 108),Z2693,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3854,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1065 85),Z1931,(R u56 Z2768 56)⟩,⟨⟨Z344,Z3975,Z344,Z344⟩,(R u121 Z1277 121),Z2112,(R u127 (R u121 Z3038 121) 127)⟩,⟨⟨Z554,Z4056,Z554,Z554⟩,Z1536,Z2361,Z3319⟩,⟨⟨Z883,Z4152,Z883,Z883⟩,(R Z1760 u66 66),(R u57 Z2490 57),Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1105 85),(R u37 Z1969 37),(R u127 Z2850 127)⟩,⟨⟨Z406,Z3996,Z406,Z406⟩,(R Z1337 u92 92),Z2168,(R u121 Z3137 121)⟩,⟨⟨Z645,Z4088,Z645,Z645⟩,(R u96 Z1580 96),Z2379,Z3390⟩,⟨Z945,Z1798,Z2590,Z3708⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3915,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1154,(R u56 Z2019 56),(R u121 Z2930 121)⟩,⟨⟨Z476,Z4017,Z476,Z476⟩,Z1393,Z2222,Z3206⟩,⟨⟨Z706,Z4109,Z706,Z706⟩,(R u96 Z1636 96),Z2413,Z3475⟩,⟨Z984,(R (R Z1842 u44 44) u52 52),Z2644,Z3760⟩⟩,⟨⟨⟨Z287,Z3956,Z287,Z287⟩,(R u96 Z1213 96),(R Z2060 u120 120),(R u121 Z2973 121)⟩,⟨⟨Z512,Z4037,Z512,Z512⟩,(R u85 Z1493 85),Z2335,(R u127 Z3260 127)⟩,⟨⟨(R Z774 u80 80),Z4130,(R Z774 u80 80),(R Z774 u80 80)⟩,(R u101 (R u65 Z1703 65) 101),Z2450,Z3568⟩,⟨Z1025,(R u101 Z1889 101),(R Z2698 u120 120),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3861,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1073 85),(R u101 Z1935 101),Z2796⟩,⟨⟨(R Z350 u69 69),Z3981,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u28 Z1299 28),(R Z2139 u44 44),Z3052⟩,⟨⟨Z564,Z4060,Z564,Z564⟩,(R u96 Z1540 96),Z2367,Z3325⟩,⟨⟨Z904,Z4159,Z904,Z904⟩,Z1765,Z2541,Z3654⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3899,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1109 85),(R u101 Z1985 101),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4000,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1341,Z2188,(R u121 Z3150 121)⟩,⟨⟨Z657,Z4093,Z657,Z657⟩,(R u96 Z1585 96),Z2383,Z3412⟩,⟨Z959,Z1808,Z2594,Z3715⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3942,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1166 85),(R u56 Z2028 56),(R u121 Z2934 121)⟩,⟨⟨(R Z480 u12 12),Z4022,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u28 Z1409 28),Z2299,Z3210⟩,⟨⟨(R Z719 u80 80),Z4115,(R Z719 u80 80),(R Z719 u80 80)⟩,(R u96 (R Z1654 u92 92) 96),Z2417,Z3501⟩,⟨Z990,Z1850,Z2676,Z3764⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3962,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1220,Z2064,(R u121 Z2977 121)⟩,⟨⟨Z531,Z4041,Z531,Z531⟩,Z1507,Z2341,(R u127 Z3291 127)⟩,⟨⟨Z786,Z4135,Z786,Z786⟩,Z1724,(R Z2459 u64 64),Z3575⟩,⟨Z1034,(R u101 Z1894 101),(R u37 (R u21 Z2716 21) 37),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3866,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z1939 101),(R Z2801 u120 120)⟩,⟨⟨Z379,Z3985,Z379,Z379⟩,(R Z1313 u58 58),(R (R Z2143 u44 44) u58 58),(R (R Z3101 u92 92) u108 108)⟩,⟨⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z4080,(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108)⟩,Z1544,Z2371,Z3331⟩,⟨Z924,Z1774,(R (R Z2565 u52 52) u58 58),Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3904,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,(R u101 Z1995 101),(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z443 65),Z4004,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1381,(R (R Z2195 u44 44) u59 59),Z3168⟩,⟨⟨(R Z670 u69 69),Z4099,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u127 (R u96 Z1589 96) 127),Z2391,Z3430⟩,⟨Z969,Z1814,(R (R Z2619 u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨Z186,Z3947,Z186,Z186⟩,(R u85 Z1170 85),Z2042,(R u121 Z2938 121)⟩,⟨⟨Z491,Z4026,Z491,Z491⟩,(R u21 Z1456 21),(R u101 Z2311 101),(R u127 Z3243 127)⟩,⟨⟨Z724,Z4119,Z724,Z724⟩,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u127 Z2425 127),Z3512⟩,⟨(R u28 Z1000 28),Z1863,Z2683,Z3776⟩⟩,⟨⟨⟨Z309,Z3967,Z309,Z309⟩,Z1235,(R u57 Z2076 57),(R u121 Z2981 121)⟩,⟨⟨(R u76 Z541 76),Z4045,(R u76 Z541 76),(R u76 Z541 76)⟩,Z1519,Z2346,(R u127 (R u96 Z3297 96) 127)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4141,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1729,Z2464,Z3587⟩,⟨(R Z1041 u92 92),(R u101 Z1901 101),(R u101 (R u85 Z2742 85) 101),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3833,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1061 85),(R u37 Z1908 37),(R u56 Z2765 56)⟩,⟨⟨Z334,Z3972,Z334,Z334⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R u121 Z3029 121)⟩,⟨⟨(R u76 Z546 76),Z4053,(R u76 Z546 76),(R u76 Z546 76)⟩,(R u96 Z1530 96),Z2356,(R u96 Z3309 96)⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4148,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,Z1750,(R (R Z2486 u80 80) u108 108),Z3620⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u56 Z2813 56)⟩,⟨⟨(R Z403 u80 80),Z3993,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1334,(R Z2165 u108 108),(R u57 Z3111 57)⟩,⟨⟨Z619,Z4085,Z619,Z619⟩,Z1570,Z2376,Z3341⟩,⟨Z936,Z1791,Z2583,Z3670⟩⟩,⟨⟨⟨Z154,Z3909,Z154,Z154⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u57 Z2927 57)⟩,⟨⟨Z459,Z4012,Z459,Z459⟩,(R Z1390 u92 92),(R Z2219 u108 108),(R Z3183 u58 58)⟩,⟨⟨Z694,Z4106,Z694,Z694⟩,(R u127 Z1598 127),Z2409,Z3463⟩,⟨Z981,Z1822,Z2641,Z3756⟩⟩,⟨⟨⟨Z261,Z3952,Z261,Z261⟩,(R u56 Z1192 56),Z2052,(R u121 Z2943 121)⟩,⟨⟨(R u76 Z501 76),Z4032,(R u76 Z501 76),(R u76 Z501 76)⟩,(R u85 Z1487 85),Z2329,(R u127 Z3257 127)⟩,⟨⟨(R Z771 u80 80),Z4126,(R Z771 u80 80),(R Z771 u80 80)⟩,(R u37 (R u1 Z1678 1) 37),Z2435,Z3524⟩,⟨Z1018,(R Z1869 u108 108),(R Z2694 u120 120),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3858,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1066 85),(R u101 Z1932 101),Z2770⟩,⟨⟨Z346,Z3976,Z346,Z346⟩,(R u121 Z1280 121),Z2117,(R u121 Z3039 121)⟩,⟨⟨Z555,Z4057,Z555,Z555⟩,(R u96 Z1537 96),Z2362,Z3321⟩,⟨⟨Z898,Z4156,Z898,Z898⟩,(R Z1761 u66 66),Z2511,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1106 85),(R u37 Z1970 37),(R u127 Z2852 127)⟩,⟨⟨(R u1 Z408 1),Z3997,(R u1 Z408 1),(R u1 Z408 1)⟩,(R Z1338 u92 92),(R Z2169 u108 108),(R u121 Z3138 121)⟩,⟨⟨Z647,Z4089,Z647,Z647⟩,(R u96 Z1582 96),Z2380,Z3399⟩,⟨Z954,Z1799,Z2591,Z3710⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3916,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1156 85),Z2022,(R u121 Z2931 121)⟩,⟨⟨Z477,Z4018,Z477,Z477⟩,(R u28 Z1396 28),Z2276,Z3207⟩,⟨⟨Z715,Z4111,Z715,Z715⟩,(R u96 Z1641 96),(R u127 Z2414 127),Z3491⟩,⟨Z985,(R (R Z1843 u44 44) u52 52),Z2645,Z3761⟩⟩,⟨⟨⟨Z288,Z3958,Z288,Z288⟩,Z1214,(R Z2061 u120 120),(R u121 Z2974 121)⟩,⟨⟨Z528,Z4038,Z528,Z528⟩,Z1496,Z2336,(R u127 Z3261 127)⟩,⟨⟨(R Z775 u80 80),Z4131,(R Z775 u80 80),(R Z775 u80 80)⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2456 u44 44) u64 64),Z3569⟩,⟨Z1027,(R u101 Z1890 101),(R Z2699 u120 120),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3862,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1936 101),Z2797⟩,⟨⟨(R Z352 u69 69),Z3982,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u28 Z1300 28),(R (R Z2140 u44 44) u58 58),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u76 Z593 76),Z4062,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u96 Z1541 96),Z2368,Z3327⟩,⟨⟨Z908,Z4165,Z908,Z908⟩,Z1770,Z2560,Z3656⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1110 85),(R u101 Z1986 101),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4001,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u28 Z1349 28),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨⟨Z660,Z4094,Z660,Z660⟩,(R u127 (R u96 Z1586 96) 127),Z2386,Z3415⟩,⟨Z962,Z1809,(R (R Z2615 u52 52) u59 59),Z3716⟩⟩,⟨⟨⟨Z177,Z3943,Z177,Z177⟩,(R u85 Z1167 85),Z2029,(R u121 Z2935 121)⟩,⟨⟨(R u76 Z486 76),Z4023,(R u76 Z486 76),(R u76 Z486 76)⟩,(R (R u28 (R Z1419 u12 12) 28) u32 32),(R u101 Z2304 101),(R u127 Z3239 127)⟩,⟨⟨(R Z720 u80 80),Z4116,(R Z720 u80 80),(R Z720 u80 80)⟩,(R u96 (R (R Z1655 u80 80) u92 92) 96),(R u127 Z2418 127),Z3506⟩,⟨(R u28 Z991 28),Z1851,Z2677,Z3769⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3963,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u96 Z1222 96),(R u57 Z2067 57),(R u121 Z2978 121)⟩,⟨⟨Z532,Z4042,Z532,Z532⟩,Z1510,Z2342,(R u127 Z3293 127)⟩,⟨⟨Z792,Z4136,Z792,Z792⟩,Z1726,(R (R Z2460 u44 44) u64 64),Z3577⟩,⟨(R Z1036 u92 92),(R u101 Z1895 101),(R u37 (R u21 Z2719 21) 37),Z3823⟩⟩⟩,⟨⟨⟨⟨Z61,Z3868,Z61,Z61⟩,(R u21 Z1080 21),(R u101 Z1940 101),(R Z2802 u120 120)⟩,⟨⟨Z386,Z3986,Z386,Z386⟩,Z1319,Z2152,(R (R Z3102 u92 92) u108 108)⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z4081,(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,Z1545,Z2372,Z3333⟩,⟨Z927,Z1775,(R (R Z2567 u52 52) u58 58),Z3663⟩⟩,⟨⟨⟨Z139,Z3905,Z139,Z139⟩,(R u21 Z1130 21),(R u101 Z1996 101),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z446 65),Z4006,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1384,(R Z2196 u59 59),Z3178⟩,⟨⟨Z671,Z4100,Z671,Z671⟩,(R u127 Z1592 127),Z2395,Z3452⟩,⟨Z970,Z1815,Z2624,Z3722⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3948,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u85 Z1171 85),Z2044,(R u121 Z2939 121)⟩,⟨⟨Z492,Z4027,Z492,Z492⟩,(R u85 Z1475 85),(R u101 Z2317 101),(R u127 Z3245 127)⟩,⟨⟨Z746,Z4121,Z746,Z746⟩,Z1659,Z2426,Z3515⟩,⟨Z1001,(R Z1865 u108 108),Z2687,Z3778⟩⟩,⟨⟨⟨(R Z326 u5 5),Z3968,(R Z326 u5 5),(R Z326 u5 5)⟩,(R u57 Z1239 57),(R u57 Z2080 57),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z542 76),Z4047,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1520,Z2347,(R u127 (R u96 Z3300 96) 127)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4142,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1732,Z2475,Z3598⟩,⟨(R u21 Z1044 21),(R u101 (R Z1904 u69 69) 101),(R u101 (R u85 Z2745 85) 101),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1062 85),(R u37 Z1910 37),(R u56 Z2766 56)⟩,⟨⟨Z335,Z3973,Z335,Z335⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R u127 (R u121 Z3036 121) 127)⟩,⟨⟨(R u76 Z547 76),Z4054,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1532,Z2358,Z3317⟩,⟨⟨(R u85 (R u65 Z873 65) 85),Z4149,(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,Z1752,(R (R Z2487 u80 80) u108 108),Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3877,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1103 85),(R u37 Z1960 37),(R Z2832 u63 63)⟩,⟨⟨(R Z404 u80 80),Z3994,(R Z404 u80 80),(R Z404 u80 80)⟩,(R Z1335 u92 92),(R Z2166 u108 108),(R u57 Z3112 57)⟩,⟨⟨Z621,Z4086,Z621,Z621⟩,(R (R Z1576 u32 32) u63 63),Z2377,Z3352⟩,⟨Z942,Z1796,Z2588,Z3675⟩⟩,⟨⟨⟨Z157,Z3910,Z157,Z157⟩,(R u21 Z1142 21),Z2011,(R u57 Z2928 57)⟩,⟨⟨Z466,Z4013,Z466,Z466⟩,(R Z1391 u92 92),(R Z2220 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z697,Z4107,Z697,Z697⟩,(R u127 Z1599 127),(R u127 Z2411 127),Z3464⟩,⟨Z982,(R (R Z1839 u44 44) u52 52),Z2642,Z3758⟩⟩,⟨⟨⟨Z262,Z3953,Z262,Z262⟩,(R u56 Z1198 56),Z2055,(R u121 Z2944 121)⟩,⟨⟨Z504,Z4034,Z504,Z504⟩,(R u85 Z1488 85),Z2330,(R u127 Z3258 127)⟩,⟨⟨(R Z772 u80 80),Z4127,(R Z772 u80 80),(R Z772 u80 80)⟩,(R u101 (R u65 Z1692 65) 101),Z2439,Z3539⟩,⟨Z1021,(R Z1870 u108 108),(R Z2695 u120 120),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3859,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1068 85),(R u101 Z1933 101),Z2771⟩,⟨⟨(R Z348 u69 69),Z3978,(R Z348 u69 69),(R Z348 u69 69)⟩,Z1288,Z2135,(R u121 Z3040 121)⟩,⟨⟨Z557,Z4058,Z557,Z557⟩,(R u96 Z1538 96),Z2365,Z3322⟩,⟨⟨Z901,Z4157,Z901,Z901⟩,(R Z1762 u66 66),(R u121 Z2516 121),Z3652⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3896,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1107 85),(R u37 Z1972 37),(R Z2855 u120 120)⟩,⟨⟨(R u1 Z414 1),Z3998,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1339,Z2170,(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z648,Z4090,Z648,Z648⟩,(R u127 (R u96 Z1583 96) 127),Z2381,Z3407⟩,⟨Z956,Z1800,Z2592,Z3712⟩⟩,⟨⟨⟨Z174,Z3940,Z174,Z174⟩,(R u85 Z1157 85),(R u56 Z2023 56),(R u121 Z2932 121)⟩,⟨⟨Z478,Z4020,Z478,Z478⟩,(R u28 Z1398 28),(R u37 Z2278 37),Z3208⟩,⟨⟨Z716,Z4112,Z716,Z716⟩,(R u96 Z1647 96),Z2415,Z3496⟩,⟨Z988,(R (R Z1844 u44 44) u52 52),Z2646,Z3762⟩⟩,⟨⟨⟨Z289,Z3959,Z289,Z289⟩,(R u96 Z1216 96),(R Z2062 u120 120),(R u121 Z2975 121)⟩,⟨⟨Z529,Z4039,Z529,Z529⟩,Z1500,Z2339,(R u127 Z3262 127)⟩,⟨⟨Z779,Z4133,Z779,Z779⟩,Z1712,(R Z2457 u44 44),Z3570⟩,⟨Z1028,(R u101 Z1891 101),Z2700,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3863,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u101 Z1937 101),Z2798⟩,⟨⟨Z370,Z3983,Z370,Z370⟩,(R u28 Z1302 28),(R (R Z2141 u44 44) u58 58),(R Z3099 u108 108)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4063,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,(R u96 Z1542 96),Z2369,Z3328⟩,⟨Z920,Z1771,(R (R Z2562 u52 52) u58 58),Z3658⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3901,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨(R u65 Z440 65),Z4002,(R u65 Z440 65),(R u65 Z440 65)⟩,(R Z1367 u59 59),(R (R Z2193 u44 44) u59 59),Z3166⟩,⟨⟨(R Z668 u69 69),Z4097,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u96 Z1587 96),Z2387,Z3420⟩,⟨Z967,Z1811,(R (R Z2616 u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3944,(R u76 Z184 76),(R u76 Z184 76)⟩,(R u85 Z1168 85),(R u56 Z2030 56),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z488 76),Z4024,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1447,(R u101 Z2307 101),(R u127 Z3240 127)⟩,⟨⟨(R Z721 u80 80),Z4117,(R Z721 u80 80),(R Z721 u80 80)⟩,(R u96 (R Z1656 u80 80) 96),(R u127 Z2420 127),Z3509⟩,⟨Z992,Z1854,Z2681,Z3773⟩⟩,⟨⟨⟨Z305,Z3964,Z305,Z305⟩,(R u96 Z1225 96),(R u57 Z2070 57),(R u121 Z2979 121)⟩,⟨⟨(R Z533 u12 12),Z4043,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1517,Z2343,(R u127 (R u96 Z3294 96) 127)⟩,⟨⟨(R (R Z798 u12 12) u32 32),Z4138,(R (R Z798 u12 12) u32 32),(R (R Z798 u12 12) u32 32)⟩,Z1727,(R (R Z2461 u44 44) u64 64),Z3578⟩,⟨(R Z1039 u92 92),(R u101 Z1896 101),(R u37 (R u21 Z2720 21) 37),Z3824⟩⟩⟩,⟨⟨⟨⟨Z88,Z3873,Z88,Z88⟩,(R u21 Z1081 21),(R u101 Z1941 101),(R Z2803 u120 120)⟩,⟨⟨Z398,Z3990,Z398,Z398⟩,Z1320,Z2161,(R (R Z3103 u92 92) u108 108)⟩,⟨⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),Z4082,(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108)⟩,Z1546,Z2373,Z3335⟩,⟨(R Z930 u66 66),Z1782,Z2577,Z3665⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,(R u21 Z1131 21),(R u101 Z1997 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z447 65),Z4007,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1387,Z2214,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z674,Z4103,Z674,Z674⟩,(R u127 Z1595 127),Z2400,Z3454⟩,⟨Z971,Z1817,Z2626,Z3737⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3949,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1180,Z2046,(R u121 Z2940 121)⟩,⟨⟨Z495,Z4028,Z495,Z495⟩,(R u85 Z1478 85),(R u101 Z2320 101),(R u127 Z3246 127)⟩,⟨⟨Z747,Z4122,Z747,Z747⟩,(R u37 (R u1 Z1666 1) 37),(R u127 Z2427 127),Z3517⟩,⟨(R u28 Z1006 28),(R Z1866 u108 108),Z2688,Z3780⟩⟩,⟨⟨⟨Z331,Z3969,Z331,Z331⟩,(R u57 Z1245 57),(R u121 Z2093 121),(R u127 (R u121 Z3026 121) 127)⟩,⟨⟨(R u76 Z543 76),Z4048,(R u76 Z543 76),(R u76 Z543 76)⟩,(R Z1521 u32 32),Z2348,Z3302⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4143,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1735,(R Z2482 u108 108),Z3604⟩,⟨(R u21 Z1050 21),Z1905,(R u101 (R u85 Z2746 85) 101),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1064 85),(R u37 Z1911 37),(R u56 Z2767 56)⟩,⟨⟨Z343,Z3974,Z343,Z343⟩,(R u121 Z1274 121),(R u121 Z2109 121),(R u127 (R u121 Z3037 121) 127)⟩,⟨⟨(R u76 Z548 76),Z4055,(R u76 Z548 76),(R u76 Z548 76)⟩,Z1533,Z2359,Z3318⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4151,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,Z1755,Z2488,Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1104 85),(R u37 Z1961 37),(R u127 Z2849 127)⟩,⟨⟨(R Z405 u80 80),Z3995,(R Z405 u80 80),(R Z405 u80 80)⟩,(R Z1336 u92 92),(R Z2167 u108 108),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z622,Z4087,Z622,Z622⟩,(R (R Z1578 u32 32) u63 63),Z2378,Z3380⟩,⟨Z943,Z1797,Z2589,Z3707⟩⟩,⟨⟨⟨Z160,Z3913,Z160,Z160⟩,(R u21 Z1144 21),Z2016,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z469,Z4014,Z469,Z469⟩,(R Z1392 u92 92),(R Z2221 u108 108),Z3205⟩,⟨⟨Z703,Z4108,Z703,Z703⟩,(R u96 Z1634 96),Z2412,Z3467⟩,⟨Z983,(R Z1841 u52 52),Z2643,Z3759⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3954,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u56 Z1201 56),(R Z2058 u120 120),(R u121 Z2945 121)⟩,⟨⟨(R Z510 u66 66),Z4036,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u85 Z1490 85),Z2332,(R u127 Z3259 127)⟩,⟨⟨(R Z773 u80 80),Z4128,(R Z773 u80 80),(R Z773 u80 80)⟩,(R u101 (R u65 Z1698 65) 101),Z2444,Z3566⟩,⟨Z1022,(R u37 (R Z1888 u5 5) 37),(R Z2696 u120 120),Z3787⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3860,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,(R u85 Z1069 85),(R u101 Z1934 101),Z2778⟩,⟨⟨(R Z349 u69 69),Z3979,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1296,(R (R Z2138 u44 44) u58 58),(R u121 Z3041 121)⟩,⟨⟨Z558,Z4059,Z558,Z558⟩,(R u96 Z1539 96),Z2366,Z3323⟩,⟨⟨Z903,Z4158,Z903,Z903⟩,(R Z1763 u66 66),Z2537,Z3653⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3897,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1108 85),(R u37 Z1973 37),(R u56 Z2875 56)⟩,⟨⟨Z429,Z3999,Z429,Z429⟩,(R Z1340 u92 92),Z2181,(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨Z656,Z4092,Z656,Z656⟩,(R u96 Z1584 96),Z2382,Z3410⟩,⟨Z957,Z1801,Z2593,Z3713⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3941,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1159 85),(R u56 Z2025 56),(R u121 Z2933 121)⟩,⟨⟨Z479,Z4021,Z479,Z479⟩,(R u28 Z1403 28),(R u37 Z2290 37),Z3209⟩,⟨⟨(R Z718 u80 80),Z4114,(R Z718 u80 80),(R Z718 u80 80)⟩,(R u96 (R (R Z1653 u80 80) u92 92) 96),(R u127 Z2416 127),Z3500⟩,⟨Z989,Z1848,Z2675,Z3763⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3961,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,(R u96 Z1219 96),(R Z2063 u120 120),(R u121 Z2976 121)⟩,⟨⟨Z530,Z4040,Z530,Z530⟩,Z1506,Z2340,(R u127 Z3263 127)⟩,⟨⟨Z781,Z4134,Z781,Z781⟩,Z1723,(R (R Z2458 u44 44) u64 64),Z3574⟩,⟨Z1031,(R u101 Z1892 101),(R u37 (R u21 Z2710 21) 37),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3864,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u101 Z1938 101),Z2799⟩,⟨⟨Z376,Z3984,Z376,Z376⟩,Z1305,(R Z2142 u58 58),(R Z3100 u92 92)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4079,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1543,Z2370,Z3330⟩,⟨Z922,Z1773,(R (R Z2563 u52 52) u58 58),Z3660⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3902,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1112 85),(R u101 Z1988 101),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R u65 Z441 65),Z4003,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1378,(R (R Z2194 u44 44) u59 59),Z3167⟩,⟨⟨(R Z669 u69 69),Z4098,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u127 (R u96 Z1588 96) 127),Z2389,Z3424⟩,⟨Z968,Z1813,(R (R Z2618 u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3945,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u85 Z1169 85),(R u56 Z2031 56),(R u121 Z2937 121)⟩,⟨⟨(R u76 Z489 76),Z4025,(R u76 Z489 76),(R u76 Z489 76)⟩,(R u21 Z1452 21),(R u101 Z2310 101),(R u127 Z3242 127)⟩,⟨⟨(R Z723 u80 80),Z4118,(R Z723 u80 80),(R Z723 u80 80)⟩,(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u127 Z2424 127),Z3510⟩,⟨Z995,Z1856,Z2682,Z3775⟩⟩,⟨⟨⟨Z308,Z3965,Z308,Z308⟩,(R Z1231 u120 120),(R u57 Z2074 57),(R u121 Z2980 121)⟩,⟨⟨(R u76 Z539 76),Z4044,(R u76 Z539 76),(R u76 Z539 76)⟩,Z1518,Z2345,(R u127 Z3296 127)⟩,⟨⟨Z830,Z4139,Z830,Z830⟩,Z1728,Z2463,Z3579⟩,⟨(R Z1040 u92 92),(R u101 Z1898 101),(R u101 (R u85 Z2736 85) 101),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3874,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1083 21),Z1957,Z2806⟩,⟨⟨(R Z400 u80 80),Z3991,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1331,Z2162,(R (R Z3104 u92 92) u108 108)⟩,⟨⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z4083,(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108)⟩,Z1551,Z2374,Z3337⟩,⟨(R Z932 u66 66),Z1785,Z2579,Z3666⟩⟩,⟨⟨⟨Z148,Z3907,Z148,Z148⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z450 65),Z4008,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1388 u92 92),(R Z2217 u108 108),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z683,Z4104,Z683,Z683⟩,Z1596,(R Z2406 u63 63),Z3458⟩,⟨Z972,Z1818,Z2627,Z3746⟩⟩,⟨⟨⟨Z247,Z3950,Z247,Z247⟩,Z1182,Z2048,(R u121 Z2941 121)⟩,⟨⟨(R u76 Z497 76),Z4029,(R u76 Z497 76),(R u76 Z497 76)⟩,(R u85 Z1481 85),(R u101 Z2322 101),(R u127 Z3247 127)⟩,⟨⟨Z749,Z4124,Z749,Z749⟩,(R u37 (R u1 Z1672 1) 37),(R u127 Z2428 127),Z3519⟩,⟨(R Z1012 u52 52),Z1867,Z2689,Z3782⟩⟩,⟨⟨⟨Z332,Z3970,Z332,Z332⟩,(R u57 Z1251 57),(R u121 Z2096 121),(R u121 Z3027 121)⟩,⟨⟨(R u76 Z544 76),Z4051,(R u76 Z544 76),(R u76 Z544 76)⟩,(R u96 Z1527 96),Z2349,(R u96 Z3303 96)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4145,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1737,(R (R Z2483 u80 80) u108 108),Z3610⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1906 37),Z2753,Z3830⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
