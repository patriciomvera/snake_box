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
private def s2570404 : Store4 := (node (node (node (node (node (lf 155655) (lf 1499191) (lf 139103053652125) (lf 3162411)) (node (lf 46731190509587) (lf 12819292319) (lf 1612345298024710182) (lf 3506535)) (node (lf 319523) (lf 12175328519692063703106) (lf 1007667) (lf 123155906297886)) (node (lf 7315234853) (lf 119861130461395) (lf 14020088513050138345532) (lf 116561655005256))) (node (node (lf 1122313) (lf 171531867439144) (lf 123710025195735) (lf 3350935)) (node (lf 47832446984199) (lf 1613893) (lf 136904835915977) (lf 3506553)) (node (lf 1368103) (lf 14832738501) (lf 2056371) (lf 1925155)) (node (lf 7449468967) (lf 52232641372183) (lf 1153056760510791870) (lf 138552693194836))) (node (node (lf 1207006484530167821) (lf 68723570745373) (lf 53332690051105) (lf 3375445)) (node (lf 50029859676187) (lf 1630279) (lf 1941739) (lf 100065222246416)) (node (lf 126456052433063) (lf 16040845519) (lf 16712130791) (lf 100067638165556)) (node (lf 3288702993) (lf 6376104027) (lf 3252619) (lf 15772450916))) (node (node (lf 113261375897743) (lf 139100905906333) (lf 106993846205060452603936802) (lf 3473761)) (node (lf 1302559) (lf 44535120453701) (lf 1135037413930401964) (lf 117658213859356)) (node (lf 1044928033423917192) (lf 123709085556881) (lf 140754200461544) (lf 123157516910646)) (node (lf 1482805) (lf 68725718556701) (lf 3227925) (lf 1482805)))) (node (node (node (lf 1351817) (lf 100617327796375) (lf 9298167940976811278492) (lf 3326251)) (node (lf 1286293) (lf 17248542897) (lf 131407277777063) (lf 3441009)) (node (lf 55528894308389) (lf 1794255) (lf 1666398938913718322) (lf 15771877406)) (node (lf 12685025453) (lf 12544200348022960848916) (lf 9445872513900345000124) (lf 126457259802696))) (node (node (lf 1187977) (lf 16845873339) (lf 15101321431) (lf 3227975)) (node (lf 14429905047) (lf 55531042086981) (lf 136904835899561) (lf 3375485)) (node (lf 56628540203047) (lf 8707854109071898083468) (lf 9224480056518695862450) (lf 100066832859176)) (node (lf 11879702671) (lf 1540282755446259734) (lf 2105597) (lf 14362173526))) (node (node (lf 95118293082253) (lf 16980091067) (lf 12986944728738600452128) (lf 3490133)) (node (lf 119859250954395) (lf 56629748359175) (lf 1941613) (lf 117657408552976)) (node (lf 3288670245) (lf 53331750412361) (lf 2023639) (lf 117659824472116)) (node (lf 11879686313) (lf 14832853147) (lf 3449251) (lf 15772467302))) (node (node (lf 82209907429036952849055752) (lf 12819325111) (lf 1603340847750594596) (lf 3228003)) (node (lf 87421577519247) (lf 1477220814650114056) (lf 13503516619794991923246) (lf 10469859356)) (node (lf 10994736881380318609442) (lf 1008921229322190992) (lf 2072827) (lf 15772074038)) (node (lf 3557072917) (lf 139103053766869) (lf 3440925) (lf 3557072917)))) (node (node (node (lf 1351829) (lf 1107989974220161190) (lf 53332690034775) (lf 3506485)) (node (lf 1745045) (lf 17181425852) (lf 9076870068535266394278) (lf 3359091)) (node (lf 11611218085) (lf 1679437) (lf 2007251) (lf 12080021539)) (node (lf 12684992653) (lf 1531274456545656852) (lf 17248936159) (lf 138551887888456))) (node (node (lf 13490266249) (lf 9224227824150620029082) (lf 14967070935) (lf 3424585)) (node (lf 10067542152) (lf 13758963909) (lf 1049465172316979368) (lf 3473789)) (node (lf 88859811120685952352403462) (lf 7449731143) (lf 16712114357) (lf 117659019165736)) (node (lf 16040452263) (lf 122609976533143) (lf 141304224751841) (lf 125359358771296))) (node (node (lf 17043571204103) (lf 12685058221) (lf 141302345490653) (lf 3424599)) (node (lf 85837127663781805736280084) (lf 98531217785703672605851654) (lf 8389500973) (lf 86871887822876)) (node (lf 128104447402149) (lf 53331750363153) (lf 16577650871) (lf 12080472116)) (node (lf 797232803100295312) (lf 68725718605909) (lf 3383707) (lf 16644923512))) (node (node (lf 792713258540826760) (lf 12819292319) (lf 9003074085041039229092) (lf 3424613)) (node (lf 999903581552459918) (lf 128106595147913) (lf 1076488969238724782) (lf 10603487262)) (node (lf 1532079) (lf 5839167571) (lf 2056379) (lf 14227767363)) (node (lf 103915996995733) (lf 139103322218709) (lf 3522847) (lf 103915996995733)))) (node (node (node (lf 2617319431) (lf 3691421737) (lf 53332689936415) (lf 3522871)) (node (lf 14295670933) (lf 565315) (lf 9076870067985174806694) (lf 3408249)) (node (lf 15369314469) (lf 7315496973) (lf 2023635) (lf 14362001443)) (node (lf 3288719399) (lf 1098995421161226388) (lf 1153058960071049438) (lf 126458065109076))) (node (node (lf 13490266249) (lf 68723570860061) (lf 14967038111) (lf 3195211)) (node (lf 1212552) (lf 125908377247941) (lf 893035) (lf 85771570872336)) (node (lf 127005875364007) (lf 14027448463) (lf 16443547861) (lf 11275165736)) (node (lf 8781505959783715618958) (lf 1108007568553951382) (lf 3162371) (lf 136354475212896))) (node (node (lf 96217938927759) (lf 16980091053) (lf 140752589668560) (lf 3318163)) (node (lf 990878240020267148) (lf 117661570236615) (lf 139104127590573) (lf 100066027552796)) (node (lf 97318121808009) (lf 114912858284177) (lf 1153058410315284712) (lf 12214362166)) (node (lf 3959873587) (lf 53332555702301) (lf 3326223) (lf 3959873587))) (node (node (lf 1543675923) (lf 1564831) (lf 9003074085041038983332) (lf 3359079)) (node (lf 53328528793617) (lf 8560226109437932765320) (lf 202317522141232) (lf 10603749406)) (node (lf 1417261) (lf 5839151123) (lf 68727731888189) (lf 15435874371)) (node (lf 1098981675319574692) (lf 139103322218653) (lf 3227943) (lf 1098981675319574692))))) (node (node (node (node (lf 1161964990027153414) (lf 3691307031) (lf 9298167940976811344076) (lf 3195179)) (node (lf 46732801122323) (lf 12819226783) (lf 1612349146650951718) (lf 3309935)) (node (lf 417827) (lf 1695949) (lf 811091) (lf 125354929586206)) (node (lf 4094009357) (lf 1744981) (lf 1711436585126035516) (lf 117661166649416))) (node (node (lf 40134925950983) (lf 8254890043) (lf 15101321435) (lf 3547567)) (node (lf 10256632915856606773254) (lf 46734412161093) (lf 136904835915945) (lf 3539321)) (node (lf 25841275035655) (lf 15906480325) (lf 1859795) (lf 16643981347)) (node (lf 7449468943) (lf 1540282755446358086) (lf 1126035162746568894) (lf 123159664394326))) (node (node (lf 10537279629) (lf 11658617006051033448476) (lf 1585320401457348688) (lf 3391829)) (node (lf 102815008792731) (lf 47834058006599) (lf 1958123) (lf 9664225296)) (node (lf 1384489) (lf 14966972559) (lf 16712130775) (lf 12080144436)) (node (lf 3288670225) (lf 14967087323) (lf 3326211) (lf 136354743648356))) (node (node (lf 1187857) (lf 9298010295745849426076) (lf 15504023779) (lf 3490145)) (node (lf 86441664234464075638292494) (lf 40136939708425) (lf 1957999) (lf 123155772080156)) (node (lf 1044931881915957384) (lf 123709085524113) (lf 2056315) (lf 125356540198966)) (node (lf 29140480991253) (lf 123709890978005) (lf 3326229) (lf 29140480991253)))) (node (node (node (lf 1613961) (lf 105015642742935) (lf 9298154428528259072156) (lf 3391797)) (node (lf 12147990677) (lf 17248526513) (lf 128108608413863) (lf 3457393)) (node (lf 55528894341157) (lf 1925327) (lf 2023669) (lf 136350046027806)) (node (lf 15906250925) (lf 1531274456545771540) (lf 9445872513899808129212) (lf 13422649416))) (node (node (lf 13490069641) (lf 12819325083) (lf 15101321423) (lf 3342663)) (node (lf 118209782210711) (lf 11953940561512800755778) (lf 128108474212521) (lf 3391869)) (node (lf 56628540137479) (lf 1695823) (lf 16980582645) (lf 11274838056)) (node (lf 16040468655) (lf 12617996332616565440534) (lf 17249018081) (lf 15772336214))) (node (node (lf 112710479126669) (lf 103916399665309) (lf 1585320401457250336) (lf 3539285)) (node (lf 119859250970779) (lf 56630687948871) (lf 8389501029) (lf 15771762704)) (node (lf 3288670217) (lf 6510223439) (lf 2023607) (lf 123157382692916)) (node (lf 97318390276241) (lf 9224371956933029675162) (lf 3482023) (lf 136354877866086))) (node (node (lf 97316511015053) (lf 12819325087) (lf 1603336999258325028) (lf 3342691)) (node (lf 855771350710796430) (lf 1477224663142154248) (lf 16040911055) (lf 15771861020)) (node (lf 1433773) (lf 1008921229322158224) (lf 16980599003) (lf 136351656640566)) (node (lf 33538661720085) (lf 121510733455517) (lf 3522845) (lf 33538661720085)))) (node (node (node (lf 1613973) (lf 1107989974220161174) (lf 53332690034719) (lf 3522869)) (node (lf 14295670933) (lf 140750240579760) (lf 8781695141208057757862) (lf 3391859)) (node (lf 125905692598437) (lf 5436448837) (lf 2007219) (lf 12214255651)) (node (lf 15906349229) (lf 1098999269653364932) (lf 17248936127) (lf 117661971955796))) (node (node (lf 11342585993) (lf 1548349) (lf 14967070879) (lf 3457353)) (node (lf 1228948) (lf 125908377215173) (lf 1117020816129196200) (lf 3506557)) (node (lf 100617059377319) (lf 14027448519) (lf 16980549861) (lf 123156577386536)) (node (lf 12819226767) (lf 135804116066455) (lf 17249050873) (lf 126458870415456))) (node (node (lf 25840603766799) (lf 12685058205) (lf 141302345474257) (lf 3473751)) (node (lf 85837127663781805736230924) (lf 118211393167559) (lf 68726792429645) (lf 10469269532)) (node (lf 97318121824393) (lf 5436416017) (lf 2039929) (lf 15772057652)) (node (lf 1466419) (lf 68725987057749) (lf 3211529) (lf 16912449643))) (node (node (lf 936828446616682632) (lf 1564855) (lf 8707908163813707907236) (lf 3457381)) (node (lf 999903581552427150) (lf 128107132035209) (lf 202317522370640) (lf 92369580261406)) (node (lf 1925295) (lf 6107603027) (lf 16846119099) (lf 14362001475)) (node (lf 134702859460773) (lf 123709890928797) (lf 3326241) (lf 134702859460773)))) (node (node (node (lf 4764803079) (lf 8120623157) (lf 52232909938719) (lf 3326265)) (node (lf 1237015) (lf 581699) (lf 136904835916005) (lf 3424633)) (node (lf 15369347237) (lf 14027432133) (lf 2023603) (lf 15033172003)) (node (lf 4228259887) (lf 9003002017000365523092) (lf 1153058960071049406) (lf 14227955796))) (node (node (lf 24740957921293) (lf 33538661785629) (lf 14966972575) (lf 3244363)) (node (lf 1269787) (lf 14295867589) (lf 909419) (lf 9663963152)) (node (lf 100067236446375) (lf 14966972615) (lf 16443547829) (lf 15771959336)) (node (lf 1450033) (lf 1108003719927611542) (lf 3187075) (lf 138553498501216))) (node (node (lf 113811198828687) (lf 16980091037) (lf 140752589652176) (lf 3375457)) (node (lf 990895282651873428) (lf 126457663258823) (lf 130307497500845) (lf 10469531676)) (node (lf 128104984289445) (lf 123709085573265) (lf 140754200477940) (lf 109963377180726)) (node (lf 12282405043) (lf 68725987057693) (lf 3522833) (lf 12282405043))) (node (node (lf 3422724115) (lf 12819325111) (lf 1892455) (lf 3408231)) (node (lf 53328528777233) (lf 1044945627757707400) (lf 202317387923504) (lf 109961766567966)) (node (lf 4094042157) (lf 14430150867) (lf 1711436586065690716) (lf 1925187)) (node (lf 1098981675319574676) (lf 139103053717709) (lf 3326247) (lf 1098981675319574676))))) (node (node (node (node (lf 1155209) (lf 11437260579116744491030) (lf 8265136760400524181660) (lf 3244331)) (node (lf 46732801187861) (lf 12819341489) (lf 13208364209366475784230) (lf 3342703)) (node (lf 811043) (lf 1794253) (lf 811059) (lf 126454441230366)) (node (lf 7315365933) (lf 51132995510293) (lf 9445872513900345131228) (lf 123158724870216))) (node (node (lf 40134926016521) (lf 12685107379) (lf 123710025195679) (lf 3178821)) (node (lf 12282224791) (lf 55530505183301) (lf 128108608430249) (lf 3187075)) (node (lf 56628003282983) (lf 15906611405) (lf 1859763) (lf 16912449571)) (node (lf 11879702695) (lf 1540282755446358038) (lf 17249050873) (lf 125358687682646))) (node (node (lf 11611021453) (lf 12685107381) (lf 12986944728738600452128) (lf 3424597)) (node (lf 120407194837147) (lf 56630687899719) (lf 1925347) (lf 109960827043856)) (node (lf 26940786663461) (lf 16040714383) (lf 16712130743) (lf 109963242962996)) (node (lf 11879702697) (lf 14832853203) (lf 3350935) (lf 138553766936676))) (node (node (lf 82209907429028706310520840) (lf 1564735) (lf 1876069) (lf 3514795)) (node (lf 86441664369572614550798358) (lf 1477224663142154308) (lf 7449927759) (lf 125354795368476)) (node (lf 1044931881915941000) (lf 1008921229322191048) (lf 8389615707) (lf 126456051843126)) (node (lf 4094074917) (lf 139103322218715) (lf 3211543) (lf 4094074917)))) (node (node (node (lf 1220749) (lf 135801968320663) (lf 9298167940976408625308) (lf 3424565)) (node (lf 14295474325) (lf 12752224432) (lf 131407143297191) (lf 3482023)) (node (lf 10773348927599370608674) (lf 1925339) (lf 2056437) (lf 138549069316126)) (node (lf 11611185293) (lf 1531270608053633044) (lf 9335178535360133824700) (lf 15772221512))) (node (node (lf 1384585) (lf 12550824091) (lf 123710025097375) (lf 3375433)) (node (lf 117659959279767) (lf 11953940565911115702338) (lf 136904835670185) (lf 3416479)) (node (lf 88858040197222780681601030) (lf 5436465223) (lf 16712114405) (lf 109962437656616)) (node (lf 12819226791) (lf 122609976631447) (lf 2105593) (lf 136353804124246))) (node (node (lf 112711552868493) (lf 139100906021045) (lf 1585320401323032608) (lf 3359063)) (node (lf 33537319477269) (lf 56630151012359) (lf 7315693645) (lf 136349106503696)) (node (lf 10920688686960707141640) (lf 6510223437) (lf 16577781975) (lf 125356405981236)) (node (lf 11879686289) (lf 1810525) (lf 3514795) (lf 138553901154406))) (node (node (lf 114908697059465) (lf 1564859) (lf 1603340847750348836) (lf 3375461)) (node (lf 999886538786652302) (lf 1477224663142137864) (lf 16040911023) (lf 136349911810076)) (node (lf 1532077) (lf 1008921229187940496) (lf 16980598971) (lf 138550679928886)) (node (lf 11363464594523139899412) (lf 139103053766813) (lf 3408159) (lf 11363464594523139899412)))) (node (node (node (lf 1613989) (lf 1107986125593821334) (lf 53332690001999) (lf 3473719)) (node (lf 12147990677) (lf 17181425840) (lf 9076843046387410583718) (lf 3252619)) (node (lf 12148088997) (lf 6241755205) (lf 2056439) (lf 13422362659)) (node (lf 15906218125) (lf 990909030104334484) (lf 17248805055) (lf 123159530176596))) (node (node (lf 13490069641) (lf 33539064504349) (lf 14967038159) (lf 3490121)) (node (lf 10067542152) (lf 14295834821) (lf 1117020815994978472) (lf 3539325)) (node (lf 127005338443943) (lf 14966989007) (lf 16980549845) (lf 125355600674856)) (node (lf 16040583343) (lf 1108007568553951430) (lf 17249050849) (lf 15033262176))) (node (node (lf 43432789811215) (lf 16980091061) (lf 1153045214564942032) (lf 3490135)) (node (lf 121508719730837) (lf 127007486189767) (lf 68726792429613) (lf 92369446043676)) (node (lf 128104984289447) (lf 6510223377) (lf 3080313) (lf 136351522422836)) (node (lf 3691421747) (lf 53332555767837) (lf 3244301) (lf 16913358972))) (node (node (lf 936845489248256136) (lf 12819226783) (lf 9003056068993060733092) (lf 3506533)) (node (lf 18144022470673) (lf 1044949476249747652) (lf 202317522370608) (lf 98966650126366)) (node (lf 1925307) (lf 5704933395) (lf 2072701) (lf 15033172035)) (node (lf 134702859460757) (lf 139103322218701) (lf 3326245) (lf 134702859460757)))) (node (node (node (lf 4764917767) (lf 8120623145) (lf 52232641437727) (lf 3178813)) (node (lf 47832446984211) (lf 680003) (lf 128108608659657) (lf 3449251)) (node (lf 15369412773) (lf 14832771277) (lf 2056419) (lf 15301640227)) (node (lf 7449485359) (lf 1098999269653250196) (lf 1153058960070918334) (lf 15772319828))) (node (node (lf 42333143965709) (lf 68723570810925) (lf 8265145767599913156766) (lf 3293515)) (node (lf 17044376608787) (lf 15369609413) (lf 876643) (lf 92368640737296)) (node (lf 126455515512999) (lf 16040714439) (lf 16443416757) (lf 136350717116456)) (node (lf 3288719401) (lf 1108007568553853078) (lf 3195139) (lf 126459138850916))) (node (node (lf 113260302041231) (lf 103915996946589) (lf 1859683) (lf 3408225)) (node (lf 990895282651873420) (lf 126458200178887) (lf 139104127393965) (lf 109961632350236)) (node (lf 128104984289417) (lf 123709085556937) (lf 136905708437736) (lf 116560447045686)) (node (lf 12550840499) (lf 68725718556749) (lf 3522835) (lf 12550840499))) (node (node (lf 82814444134824463330082835) (lf 12819325087) (lf 1612349146651181126) (lf 3424615)) (node (lf 1297054836638056464) (lf 1044949476249747592) (lf 1007715) (lf 116558836432926)) (node (lf 7315267629) (lf 14698586323) (lf 1711436586065690684) (lf 16643981379)) (node (lf 1098977826827436180) (lf 121510330736797) (lf 3408169) (lf 1098977826827436180))))) (node (node (node (node (lf 1220745) (lf 105015642841255) (lf 9298167940976811344028) (lf 3309867)) (node (lf 1243022086335799314) (lf 17248542909) (lf 131407277777095) (lf 3408241)) (node (lf 1351717) (lf 1925325) (lf 679987) (lf 10604077086)) (node (lf 11879686309) (lf 1531274456545771588) (lf 9445872513900345131196) (lf 125357748158536))) (node (node (lf 1188972292932182022) (lf 12685107355) (lf 123710025162959) (lf 3227973)) (node (lf 14429708439) (lf 55531042054213) (lf 136904835899593) (lf 3219847)) (node (lf 56628540153895) (lf 15906480269) (lf 1728691) (lf 98967321215016)) (node (lf 12819243183) (lf 1540278906820018198) (lf 17249050849) (lf 126458199326806))) (node (node (lf 13758505101) (lf 12685107357) (lf 1585320401457348640) (lf 3473749)) (node (lf 120409073885339) (lf 47833655336967) (lf 2056427) (lf 116557896908816)) (node (lf 22542605918217) (lf 1712209) (lf 2023655) (lf 116560312827956)) (node (lf 11879702673) (lf 16846135515) (lf 3416479) (lf 15435915366))) (node (node (lf 82209907429036952849072136) (lf 34638307647519) (lf 1603340847750594628) (lf 3539297)) (node (lf 86441664369572614550765582) (lf 12101424440460528091144) (lf 7449927727) (lf 126454307012636)) (node (lf 385069) (lf 941365585509941392) (lf 8389615675) (lf 12214689846)) (node (lf 4094074901) (lf 123709890977949) (lf 3391773) (lf 4094074901)))) (node (node (node (lf 1351821) (lf 855784546461073558) (lf 1826911) (lf 3473717)) (node (lf 1482901) (lf 140750240579760) (lf 9076870068535266394310) (lf 3506545)) (node (lf 99517413531813) (lf 128657491869900) (lf 2007267) (lf 11274616867)) (node (lf 15906218149) (lf 12544200348022960848916) (lf 9445872510601273245884) (lf 136352864600136))) (node (node (lf 1646729) (lf 16845856923) (lf 15101321375) (lf 3408201)) (node (lf 10134659209) (lf 117111747322053) (lf 1117020816129425576) (lf 3441021)) (node (lf 88859811084653856798556166) (lf 6375989319) (lf 16712114389) (lf 116559507521576)) (node (lf 11745419407) (lf 118211661586583) (lf 2105569) (lf 138552827412566))) (node (node (lf 13758603405) (lf 139100906021021) (lf 123710025212113) (lf 3408215)) (node (lf 33537050976269) (lf 56630687883271) (lf 8389501005) (lf 138548129792016)) (node (lf 97318121824421) (lf 6510223433) (lf 16577781943) (lf 126455917625396)) (node (lf 11879653521) (lf 68725987057755) (lf 3547567) (lf 16643981419))) (node (node (lf 114910844559497) (lf 12819292335) (lf 9003074085041039229124) (lf 3391845)) (node (lf 999903581552459926) (lf 128107132035271) (lf 16040714415) (lf 138548935098396)) (node (lf 1925293) (lf 1728595) (lf 2056411) (lf 13422362691)) (node (lf 103915996995749) (lf 123709890928845) (lf 3440927) (lf 103915996995749)))) (node (node (node (lf 882795696851353736) (lf 1107989974220062870) (lf 53332690001951) (lf 3506487)) (node (lf 117110136348821) (lf 17181409456) (lf 9076870068535266164902) (lf 3375481)) (node (lf 125906229469349) (lf 7315497029) (lf 2023651) (lf 14227767331)) (node (lf 1433647) (lf 1098999269653364884) (lf 16577716415) (lf 125358553464916))) (node (node (lf 110512261177481) (lf 68723570860085) (lf 122609976598687) (lf 3162443)) (node (lf 1228936) (lf 15369576645) (lf 1925227) (lf 3383707)) (node (lf 127005875314855) (lf 16040730831) (lf 16980549813) (lf 126455112319016)) (node (lf 16040452239) (lf 999917328870719638) (lf 17249018081) (lf 15772418144))) (node (node (lf 9961593105864873598982) (lf 12684992669) (lf 140752589668572) (lf 3211615)) (node (lf 846763051944411276) (lf 127008023060679) (lf 139104127590605) (lf 98966515908636)) (node (lf 128104447402121) (lf 123709085573321) (lf 1153058410315284712) (lf 138550545711156)) (node (lf 3557187603) (lf 68725987057741) (lf 3326221) (lf 138555109113976))) (node (node (lf 936845489248239752) (lf 1564847) (lf 9003074083391570215076) (lf 3539301)) (node (lf 53328528793629) (lf 936859236700815496) (lf 1657385143260282928) (lf 100066161770526)) (node (lf 128655344124076) (lf 6107619411) (lf 68727732019293) (lf 15301640259)) (node (lf 846776247694688404) (lf 123709890863261) (lf 3211559) (lf 846776247694688404)))) (node (node (node (lf 4765048839) (lf 8120606761) (lf 12913153249393756454942) (lf 3326269)) (node (lf 47832447049751) (lf 811075) (lf 128108608659625) (lf 3473785)) (node (lf 1026919682631073957) (lf 15906513101) (lf 2056403) (lf 15435874339)) (node (lf 3154436111) (lf 1761367) (lf 1153058959534047422) (lf 136353669906516))) (node (node (lf 1207006484530069517) (lf 68723570810909) (lf 1843297) (lf 3342667)) (node (lf 32437673631771) (lf 15369674949) (lf 1007723) (lf 98965710602256)) (node (lf 126456052383911) (lf 13893165199) (lf 2040055) (lf 138549740404776)) (node (lf 3288719377) (lf 9076798001593970114710) (lf 3227907) (lf 15301697636))) (node (node (lf 113261375783055) (lf 139100905971885) (lf 6913040483) (lf 3440993)) (node (lf 990895282651824268) (lf 1646665) (lf 1067481769849749676) (lf 116558702215196)) (node (lf 792726454291169416) (lf 114912724066449) (lf 140754200477928) (lf 117659958689846)) (node (lf 12550856883) (lf 51132995575837) (lf 3178773) (lf 12550856883))) (node (node (lf 1220629) (lf 12819292335) (lf 1612349146651181094) (lf 3457383)) (node (lf 303139) (lf 1044949476249731208) (lf 1007699) (lf 117658348077086)) (node (lf 4094009381) (lf 14698602707) (lf 1711436586065559612) (lf 16912449603)) (node (lf 1098981675319459988) (lf 139103053717661) (lf 3522857) (lf 1098981675319459988))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe8a3ecc2c50745 0x85a3edc2cb082a 0x7fa107c20f0a36 0x84a0fbc1f70a26) (w 0x4540fb421783b6 0xdc41d247dd812a 0x15ec27f83868fbf 0x172c35786470fc3)) (q (w 0x11b433886730b92 0x5da2e5c4cb054e 0xbe23f1c26d04ee 0x16bc22d47e5894a) (w 0x1fa6356866e8fcf 0x162e2c7850d0b15 0xed22c7c25303f5 0x19323f5c549086a))) (q (q (w 0x1fbe31687ed8d6e 0x19743f8c6ad0d55 0xf5c223857b0fe7 0x143c23c47f589a6) (w 0x54c146447388e6 0x1fde0db805e88f3 0x1fe628c851f0b31 0xc3a3fdc5070749)) (q (w 0xe523fec42b0846 0xe5a1cac39d0a22 0xe7629a85850a3e 0x1ffe29a85690b09) (w 0xee2400c3710715 0x201605388038a92 0x201e1b8809f074d 0xede1db85190779)))) (q (q (q (w 0x2641dec2b50731 0x20263f886868133 0x322405c4f30af6 0x14dc3eb480d83be) (w 0x9d40bb480f8a62 0x117c23e426b84d6 0x179e35685e684eb 0x20462b485a90b11)) (q (w 0x204e32686b70c81 0x15862b0850b0abd 0x2042075c27901d5 0x196a40ac2550a6e) (w 0x204c1c648178d6e 0x206e1b883a31033 0x17462e886910a11 0x200a348c5af08ad))) (q (q (w 0x1bd43a3837b0872 0x9e42ce481d8e92 0x16b42d487d6903f 0x19fc34686529043) (w 0x2096140820e9047 0x1d6c413c4ad0ac1 0x20ae39488298ed6 0x20b62a582810425)) (q (w 0x1974417c6ad0c85 0xdc422283891063 0x205e40b864c8713 0x1124331c6650cc5) (w 0x20d616b83ba9067 0x191241bc52b0ab5 0xabc1c946458d3a 0x20e62b48586855f))))) (q (q (q (q (w 0x28a41dc6b70d51 0x24c36f40a38bca 0x7240bb45e58dae 0x14c42958756907b) (w 0x21062078448907f 0x210e3a080930eb9 0x211629585350f3d 0xc0430386590c79)) (q (w 0x150c2ad460782d2 0x21262a2855a908f 0x212e3c785310e89 0x7b2426c4ad0ab9) (w 0x9e414a484f8a02 0x5a42e2860890a3 0x214e2a582128c13 0x95408787e3051d))) (q (q (w 0x215e139829090ab 0x201242cc56d02ed 0x2343a348058872 0x7ea2f2c5e50116) (w 0xc6c17e485b83b6 0x61c0bb485d85f6 0x182e356860a90bf 0x191a430c5110b11)) (q (w 0x1132431c6730d1a 0x9ec0bb48659062 0x7b4283838e84f7 0x21a6432839090cf) (w 0x162a435c6650c91 0x1a7434d486d8992 0x21c6417869890df 0x19b4439c6b70cf1)))) (q (q (q (w 0x1464293821490eb 0x21e629f855a90ef 0x116243dc3f70ff9 0x6d4278487d885e) (w 0x1ff42b785990b3a 0x21fe1ab835d061e 0x2e2440c8710aa9 0xf6c06948838116)) (q (w 0x221e12d8296910b 0x2e2444c69d0d5d 0xd405b488b8042 0x6b40d2828c911b) (w 0x224604480b8911f 0x18c2449c2b308e9 0xbac32f86318d3a 0x15a42cc48958896))) (q (q (w 0x181434a85be912f 0x63c27048998006 0x59244dc46f08ea 0x2276270818b031e) (w 0x936126825f02ed 0x113444fc7f30afd 0x228e15f889a9143 0x7f2452c6950c75)) (q (w 0x1ab431748a783b6 0x22ae17288a98c86 0x5da456c23303f5 0x11aa127c24f04c2) (w 0x17142e142618212 0xe1c28184668b87 0x17162e386430cde 0x1952457c1df0a51)))))) (q (q (q (q (q (w 0x5da30bc6170cca 0x2141c548b183be 0x1fcc22648b387aa 0x22de1348290916b) (w 0x1d8a45cc831088d 0xdc41d148bb8996 0x22fe1a7844c917b 0x5da460c89f088d)) (q (w 0x199431a48c38ae2 0xa5412b826a8c6b 0xd5422548c5852e 0x23261538386918f) (w 0x1aba465c5310ab1 0x13fc1c548cd8c8a 0x173435786490afe 0x172630686110b92))) (q (q (w 0x16fe2e085bf0005 0x1e1a2e0c52d08dd 0xa9c3a6460d8996 0xa9c3ad48cf8e8a) (w 0x22c410948d18ec6 0x76c0fc48d38272 0x235e1a886be91ab 0x18622ffc5cf0bfd)) (q (w 0x4d40bb46198b9e 0x236e265874c91b3 0x184a46ec34f05d5 0x73c03b45cf8b9e) (w 0x237e0e7828c8c27 0xb9244cc89902d1 0x18140b448e1869e 0x238e466838a8c0b)))) (q (q (q (w 0xc02472c4fd08cd 0x9140bb463b8c76 0x974125817691cf 0x23a627f857e8497) (w 0x171c32186ab070e 0x1aae346868a8b8f 0x113427d88eb8cc2 0x23be15382e491db)) (q (w 0x15bc21980c50795 0x23c63f4862e8797 0x18ca479c01103f5 0x22a41c646338d1a) (w 0x23de02180de91eb 0x16e62dd85b90005 0x14b441f81090f89 0x23e6119828c8b77))) (q (q (w 0xf5422348fb8376 0x23fe139859a91fb 0x168a461c4c71185 0x8c2480c56f0866) (w 0x15a42cd490383be 0x241e1ea86d8920b 0x1aca484c2bf08e9 0xa042d145cd8b9a)) (q (w 0xea440b844a9217 0x243e13e85a2921b 0x1c403a804b06c9 0x199433a846c8097) (w 0x244e01480729223 0xdc41ea88651165 0x122c2a0855e90cb 0x245603f80b28abf))))) (q (q (q (q (w 0xe2a48bc4cb0b05 0x17240f6491980fe 0x247600280de9237 0x247e11f80f71181) (w 0xee2490c4cb0af5 0x8b4294492386f6 0x205c221422d845e 0x249601080b0845f)) (q (w 0x243a493c0431225 0x6bc02f490f8ae2 0x24a601c80b880bf 0x185e1028617074d) (w 0x239a495c6b31241 0x16b42af48e784a2 0x160c46683868abf 0xdec1cc492d854e))) (q (q (w 0x24c635b866c925f 0x11f20d7c1af00c1 0x239a499c3a70a06 0x24d614a8291038e) (w 0x1f8a49bc3e11001 0x24e61488297039a 0x161c290818703f1 0x16c078493b8316)) (q (w 0x24f61f0838a80b7 0x24fe05f80c10c0d 0x16dc4a0c52f0ab5 0x251627681769287) (w 0x6ac4a3c18903a1 0xbb24a4c2950522 0x16dc423494b9152 0x253e4448670929b)))) (q (q (q (w 0x23524a6c94d0e91 0xed2479c1db11e6 0x7da4a8c37f0842 0x16724a9c297030e) (w 0x25562a882730852 0x255e3ef88130715 0x256612a87d511cd 0x256e123825702ed)) (q (w 0x16724aec40f0b39 0x20ec33c495f885e 0x238e471857e9077 0x120e2418823074d) (w 0x19ea4b0c50d0b35 0x41c0fb49638d5a 0x1156205845492cb 0x12024b3c8f105d1))) (q (q (w 0x118c24849698a06 0x25b6250855c92d7 0x13d4344c69d0d11 0x6b409e496f8cfa) (w 0x149c43b89718426 0x25d611f81ec92e7 0x8524b7c96f08fd 0xe9a4b8c0a912e2)) (q (w 0xdc416288011026 0x213e427858092ef 0x23c05c800903f9 0x81428383aa92f3) (w 0x8121d5c6150ca6 0x1a04240497b8a02 0x195632a85050cca 0x219a4bec5b70ac1))))))) (q (q (q (q (q (q (w 0x219e042823f07c2 0xa5414b826f12b5 0xe9c32a861692ff 0x195646685808c2f) (w 0x1a743384981871e 0x261643184669307 0x25da4c3c68d0cfd 0x258c321498987c2)) (q (w 0xdc4467838c8c87 0x69409e496385be 0xec416e498b8422 0x102c18182b105ee) (w 0x2dc05c83c301aa 0xd8c01a845908b6 0x263e0178890931b 0x14ac41f82190ed9))) (q (q (w 0x1d8c10c874c9323 0x26560d5859a9327 0xa440c4898d03a2 0x14ac2868143052a) (w 0x265e2db855b0a5e 0x17bc34e86510749 0x139c272893f01ca 0x24fa328c09f06e2)) (q (w 0x39c07282cb00a6 0x1a7434685ef0756 0x194423f867d0cfe 0xfdc04f86d701ea) (w 0x10a43fe87490622 0x116422d86bf081e 0x1f8c43f8179039a 0x1c443a187510dea)))) (q (q (q (w 0x99409382190ea6 0x213a1d5c27908be 0x183c36c823f010a 0x1a7434683f70d5e) (w 0x19c433987fd079a 0x21fc234845908b6 0x19c63a087690212 0x264c22f84cb0756)) (q (w 0x156c298852d1322 0x14c44c43ab8b6e 0x39c05f80bd00a2 0xeaa028c0f501ca) (w 0x26421d5c99704e6 0x213e2db855b04e6 0x1aa430a897b0b01 0x19e433f86b70d1a))) (q (q (w 0x3d4328809f08fe 0x185609384cb08be 0xc4430a82790de9 0x10a43fe83cd0e92) (w 0x116422d86d7081e 0x1f8c43f895b02f2 0x1c443a187510d7e 0x132c33882190ea6)) (q (w 0x9cc13b899308be 0xa5c119898d109e 0x14bc296852b0756 0x9942db855b0a62) (w 0x9cc3ae43ab932e 0x265c1d587470432 0x14b429785310962 0x50c4be853f0ab6))))) (q (q (q (q (w 0x132c2be43ab8b6e 0x86413987648c2b 0x14fc2ad85310e9e 0x204c1c346518b6e) (w 0x1d9233cc7df0ce3 0x14c44c5874f0432 0xa5429f855b0a26 0xeac2db81430ca2)) (q (w 0x138c16084988757 0x53427b82e70242 0x116a328c02506a6 0x166233fc45910f6) (w 0x13dc3fe86b789c6 0x1b0433f834706c2 0x183c43386d90ca2 0x17f431786870c8e))) (q (q (w 0x19bc33986ad0d1a 0x1da446888bb08da 0x864084875d0eb6 0x1fbc1d245fd9326) (w 0x19461b8809f05da 0x10a421787490dea 0x1afc22b8025081e 0xe1a337c361063a)) (q (w 0x1d2434683710c8e 0x121c27b83b50d16 0x115c2cc83cd09c6 0xe941e6867089ef) (w 0x1bd41b8809f08b6 0x1ff421787490cde 0x1d4c27b840f0852 0x27c33c44f78e82)))) (q (q (q (w 0x10a437a874906e2 0x116c20783cd10fa 0x132c27b834708b2 0x1d1c3a0884b119e) (w 0x154c4c889930bfa 0x14342b084a10936 0x14c429785110a1e 0x13de2a085b70ab6)) (q (w 0x9cc2cd84890421 0x19be48886488bfb 0x19c6323860f10cd 0x2a41dd848b0429) (w 0x144c2fe84f68cf3 0x16dc2b0855b0a1a 0x1a3433944f78a82 0x2dc00380b28cff))) (q (q (w 0x21ee296855c909f 0xeaa43ec5410936 0x69414a43ab89ee 0x239c0e6829689ef) (w 0x21fe49a82770fc6 0x7b2488c18b052d 0x98433285050c22 0x1a341c386730c92)) (q (w 0xa9c33883e1010a 0x222434d45058212 0x19962aa857f0c23 0x1a5a444c969074d) (w 0x15541d489358fda 0x24d41d24969858a 0x265e1b8897b8aaa 0x8424ccc0c30461)))))) (q (q (q (q (q (w 0x7da4cdc54b04e6 0x25524cec0070012 0x21c41c549558b5e 0x267e1b888718aaa) (w 0x267a4d0c08f03f5 0x23cc09d49a387c2 0x85a447c143111e 0x16bc14a48f38a96)) (q (w 0x15524d2c8e7034a 0x166a4d3c68d0d3e 0x69447388c30986 0x94410685af052a) (w 0x2c1cc420d8166 0x26924d5c5271353 0x83610e820d0ed2 0x23c10687d11349))) (q (q (w 0x82c09d420d911e 0x1a642aa488f835a 0x50c0d6813a934b 0x1932106c20d04e6) (w 0xa9c1d3846b1262 0x1da2326c45f058a 0x26b63e88931843a 0x1bb242fc1a710bd)) (q (w 0x26be03f808b127a 0x94414b818703fd 0x7fc0ee885e9363 0x1db20ffc29703f6) (w 0x24d42aa49b384aa 0x26d60498398926b 0x13ea4dbc1db1335 0x220a404c57b1012)))) (q (q (q (w 0x25e2441c253133a 0xa8417649ab9356 0x26ee1a982ec9373 0x7f24dec08f0171) (w 0xa524dfc50f0a4a 0x1f8c2d089c18356 0x26d24e1c5490852 0x270a4e2c53d06f6)) (q (w 0x3224e1c8e704a2 0x115c078859f078e 0xa540d581a9085e 0x94c4e180ad04d6) (w 0x270e4738251048a 0x271e3f189950529 0x116a4e1c9c31339 0x11dc2708325063e))) (q (q (w 0x14ec004800b137e 0x170e2e180029393 0x344069803b127d 0x26c44e4403b81ea) (w 0x16bc4d689c29363 0x25da4e1c9bd0756 0x90401d49c9813e 0x39402a8053127e)) (q (w 0x3d42f485ef01ce 0x17a604780b280ab 0x18442aa45ef9386 0x1b641f088bb0b06) (w 0x18464ce823304a6 0x1d74421853d1355 0x18464de81e10c22 0x14ec4de85751361))))) (q (q (q (q (w 0x842308c08f0c22 0x26da421c26f09ee 0x8362f783ab041a 0x142c42188e710ad) (w 0x26ae2f781db041a 0x26c6286850b11fd 0x8342f789ab0986 0x14c4424420d8b5e)) (q (w 0x26ae13982948bdf 0x26de10681bb0b5e 0x270e3f188790fa1 0x270c29887d10fc5) (w 0x6ec14b8251052a 0x26ca4e1c5af041a 0x6ec2d782970c22 0x270c2a9821d135a))) (q (q (w 0x9ea106c20d136e 0x4740fe461184fe 0x138c2cd49b38a76 0x270e0d88210936f) (w 0x76c10b81ad0429 0x273622f847e9397 0x1a6a345c9a70d15 0x10a440146898d12)) (q (w 0x23d647a82e88d37 0x168a4b2c23312c9 0x69410749a789c6 0x274622f8480939f) (w 0x6bc48949d3858a 0x16743fe842b008e 0x23ca023c54b0422 0x230c2cd48f384e6)))) (q (q (q (w 0x27562db88489227 0x21e233ec69d0cf9 0x6ac461469d8b6e 0x103c4ae85a113af) (w 0x5da4aec09b132e 0x84c10781df034a 0x9cc14a818912ba 0x16bc10f820d0ea6)) (q (w 0x2766207845692bb 0x7441cc85271085 0x24405c80290016 0x1d1c13982950312) (w 0x8340a1895d0b5e 0x5da4aec54b043e 0x11a4edc2590492 0x1ff40c481d106c2))) (q (q (w 0x257c2ce8843052a 0x143428585af04e6 0x1d4c0a1895d0a26 0x213a4aec20d043e) (w 0x25743a489dd8152 0x16bc42b820d043e 0x2576042893c90af 0x277e0b5817104c5)) (q (w 0x27864ed81ab1209 0x6ac4f1c5210b35 0x9cc14a89e59086 0x16741b087fc93cf) (w 0x230c0e881df008e 0xa540c489e702ee 0x1f440a182730522 0x11e2d78857014a)))))))) (q (q (q (q (q (q (q (w 0x279c14889470529 0x273c14a47fd84e6 0x77c131494784de 0xdc44ab49cf8312) (w 0x256c4ed89ce92af 0x9cc14882950426 0x215c10687d1128e 0x11e2a585af008e)) (q (w 0x173632485cd0b05 0x26aa2f8c6230be1 0x192602383ab0376 0x192242bc0a50165) (w 0x1d02023c0470b6e 0x1daa324c755043a 0x273e10f89ab8432 0x6cc4ed46498c92))) (q (q (w 0xd41b1898d00ea 0x158414b82950942 0x9643f1498d8b6e 0x19bc1c349e78ea6) (w 0x264c46783e10996 0x156c12b852d0dae 0x279c3ab853f0fc6 0x1d4c1c18371131a)) (q (w 0x6ec14b82950292 0xeac0e186bf0b6e 0x19be10680470c92 0x1d1c4f3c52f10f1) (w 0x11c32485b70cde 0x121c2cc466f841a 0x26342588429076a 0x14b429781c30d7e)))) (q (q (q (w 0x25342a1850d0a22 0x16dc2b0866f0e92 0x50c3a983ab0376 0x19be10680470c92) (w 0x141436c82570fc5 0x19244c8852d1326 0x141611982190ed2 0x21e24a6c3cd13b1)) (q (w 0xdc44c6875b0a0a 0xa5c14a87690706 0x70c36085b70376 0x11c10686490756) (w 0x1d72282c66f0432 0x19242db850513ce 0x19bc10c8047041a 0x19c412b86d88a0b))) (q (q (w 0x11b4339868d0fc6 0x22ec3ae898d11a2 0x2644296852f1326 0x1b04282875f108e) (w 0x16dc14a82970386 0xeac3b481bb0292 0x11c324866f0432 0x22943134047841a)) (q (w 0x133c106c2ab0602 0x29441643ab8996 0x9f42ce450583b6 0x161a337c8c302ee) (w 0x7ec0ff85210982 0x16820ffc2550522 0x1f122cfc59f0a2a 0x16722d0c791054e))))) (q (q (q (q (w 0x19c6286850b04ee 0x13c2339c3450fed 0x130426f44f18986 0x138626084e089bf) (w 0x16ea346c545042d 0x14c445345bb8a56 0x22962a288ca8fef 0x4b22c7c08b0b1d)) (q (w 0x404098412d8202 0x4be080812e8263 0xaaa156c2990559 0xa6c16842ab8532) (w 0x13a625d84e885a3 0x432230c4bd08c1 0x14e4449410d81fe 0x229e29c89089127))) (q (q (w 0x26d2465c54112d9 0x97c49d49098a7a 0x234e2a788d29277 0x21fa44ec4c11139) (w 0x14644b9487f8b5e 0x228e29c88a292db 0x19e248fc3db123d 0xa2c4f046798a9a)) (q (w 0x17f62a585fc92e7 0xa1d5c4b90755 0x177403e40038b7a 0x16f6300816880fb) (w 0xc020b4c60302d1 0x18e418045dd8c6e 0x180e31e83008c03 0x1182180c63f0601)))) (q (q (q (w 0x19ac23046378cd2 0x1ab4349850888c3 0x17ae31185ea8a13 0x1f22edc6230bb5) (w 0x1a942de407d8c46 0x177635285dc8b7b 0x5a2001c6a70005 0x1a9c30041698d4e)) (q (w 0x178634a85e08c03 0x189a2fcc6950bf1 0x1a5431446238d2a 0x18a634a86368c4f) (w 0x1762301c6590c05 0x18842fa45d98c42 0x17ee31085fa8beb 0x187a2f1c6210bc5))) (q (q (w 0x18842eb461f8c42 0x17ce31085f28baf 0x118230dc6210c35 0x4143144461820a) (w 0x18a629b893a8c43 0x25ca31bc8d3041d 0xa641d54639850a 0x18f62a889708757)) (q (w 0xc3a31fc4c908ed 0xadc17f46598fa2 0x4dc2a784948cd3 0x137c0c985888cd7) (w 0xe54191851f0d27 0xfc41ce8535072e 0x1a563088852873b 0x1a963a282c50e9d)))))) (q (q (q (q (q (w 0xea41bc82c70b7d 0x4540fe46a7874a 0x1a4c2c246ad83b6 0x234e1c983230d27) (w 0x1a262aa868909f5 0x6244eb493b86a6 0xa524b9c59f12e3 0x18e64ed863904ee)) (q (w 0xa440e381cd04f5 0x9bc14a427b852e 0xa841cd498d838e 0x18e631c8290936b) (w 0x5dc0ee801103f1 0xa5c1488629034e 0x3c06f41a783fe 0x13f42bd400f83ee))) (q (q (w 0x275e3f487f108d2 0x11aa4ecc34f05d9 0x1fc28181f7020e 0x137a4f0c391070e) (w 0x1fa44f049e9831e 0xc944f449e1905e 0x146c2c3858903f2 0x62c42c49e98a2a)) (q (w 0x250242cc58b0b12 0x15a42ce49eb8a86 0x95429b81a693db 0x7340e38176834f) (w 0xd2c1a6830093df 0x27ce09389cc93e3 0x16624fac1dd1331 0xe324fbc4e3081e)))) (q (q (q (w 0x15244f649f980fe 0x9cc13c86f693f7 0x27fe218865893fb 0x16a421c827913f5) (w 0x280e09384809403 0x1faa502c3250b11 0xfa432c4a0785a6 0x15a441c8589064a)) (q (w 0xabe1fd82ae9413 0x282e021802b00ed 0x13ca506c5a913d9 0x1c72507c4b90976) (w 0x284607f810508d2 0x1dfc509c4cb08cd 0x285614c829f0eee 0x88c2de861d0485))) (q (q (w 0x16f6139828c8447 0x187626583d313ad 0x88a50bc2730b45 0x88e2c1857b097e) (w 0x15fa50cc4bf0af5 0x168a11cc2390ace 0x14f404c4a1b8a92 0xa7414c83868133)) (q (w 0x287e2d48838943b 0x28862a682d70769 0x160a50cc4b91431 0xaa42e2417b82f6) (w 0x95442d4a2389a6 0x10e43864a258a6e 0x28a622f8466944f 0x123a515c8150fa5))))) (q (q (q (q (w 0xa043864a2d85ae 0x15f6472857c945f 0x5ea472c34905d5 0x154410b417b82fa) (w 0x28c631a86a082fb 0x168a519c9870d3d 0xdcc1c34a358a3a 0x94c04b885a946f)) (q (w 0x1fe41da40978a7a 0x28861bd8a209473 0x1bea51dc4390df9 0x10e437c4a3d8872) (w 0x2ae055882c947f 0x168a520c4cb09f5 0xccc1b24a43867a 0x130c2638598948b))) (q (q (w 0x292629081fc948f 0x239c3f184ed0b3d 0xf4c3b64a4b84a2 0x278411985c6949b) (w 0xf4c26585c493c3 0x13ec47584488b8b 0x123c0d8813a949f 0x2c17a413b892a)) (q (w 0x8cc2c142fd85fa 0x294e1d7896c94a3 0x225c52ac1b509e1 0xd7c17b49fb93f6) (w 0x13d2015c02b0562 0x1aac23489cd028a 0x295e1e985ca828b 0xa9615284d308cd)))) (q (q (q (w 0x1dba269ca1d0ee1 0x296614d829905ca 0xed252dc1330421 0x138c23f4a5d8862) (w 0x15fc2b184fd0b46 0x1a6434b87f110e6 0x13fc3324a5f8aaa 0x21be43785548ccb)) (q (w 0x298e2238a618cbe 0x14fc247855f0921 0x299e19e82da94cb 0xec416c4a69890e) (w 0xd3c2214a6b8676 0x1034182840694db 0x48404d820e880f 0x29be1ab8458881b))) (q (q (w 0x14fc40f442d885a 0xc3c2128457078e 0x10b416e82f706ba 0x4c2db85610942) (w 0x1cec053802f0172 0x25842ad4425909e 0x6240e881ab0a7e 0x10b62db8291052a)) (q (w 0x10ac29f84f10b35 0x10b40e389ef0452 0x128414a82910e76 0xc3a216c5b70ac2) (w 0x2e406a89df07ca 0xd5c1ae82f303a2 0x10b422c845706c6 0xa442b082950312))))))) (q (q (q (q (q (q (w 0x3560f0873b0b6e 0x21e2216c5b1106d 0x35606a87270a62 0x3522d8c0350171) (w 0x16ac22d40d58b6e 0xec419d82dc903f 0x2e405b801305ee 0x25862978398906f)) (q (w 0x128422c802f106d 0x2b2538c5b70ac2 0x156c28685990852 0x2dc2db853f04e6) (w 0x29c41ab82f309e2 0x9dc2db85610942 0x1ca206ac42501aa 0x26f2179c21b04e6))) (q (q (w 0x29c63938425805e 0x16bc3f1825112a5 0x1cf41798a7092a7 0x14dc0ff42f381aa) (w 0xbc05c41ff8b6a 0x123424482fa94e7 0x2bc2cd898b0026 0x1cec34a854b1336)) (q (w 0x6240bb8229044a 0x1cec148829513be 0x1ca42d7898f0aea 0x1cf453881e10436) (w 0x8a653982f301aa 0x86c394854b1209 0x276c12a81ab0e4e 0x1cfc2da8291052a)))) (q (q (q (w 0x1cf439d82f30452 0x29442740d581aa 0xbce2a2842c8453 0x18e6139854b0c71) (w 0x29c605480910165 0x29d639d85b50c71 0x1a7253bc08f03fd 0x86c39e8a798a56)) (q (w 0x29d43948a770e4e 0x132c23b873494eb 0x25342c04a778992 0x11b427e81e50fbe) (w 0x1fb433f86b308ce 0xe34320864710d6 0x26024a6c2a706e2 0x16024c0c4fd0a06))) (q (q (w 0x21ac358838f09fe 0x29ee23386750cfe 0x29f611f83e11302 0x14c439380890daa) (w 0x150405c855b00fe 0x132c25a84b10b6e 0x1cd41538a750e7e 0xe3a53fc0d50e5a)) (q (w 0x119c27f867510d6 0x1cf2540c9810b02 0x1a642d785610aaa 0xa9c265857d0fd2) (w 0x7dc04586d48afb 0x7942bd872707c2 0x119c23684fd020e 0x2a40594a838466))))) (q (q (q (q (w 0x2a1e3f489a4950b 0x21bc357857d1506 0xa9c53f897d0e7a 0x1cd426580d50e5a) (w 0x2e22beca750e7e 0x29fe397886f8122 0x14b434e457d8afa 0x86c04787269507)) (q (w 0x1cc44d186d49513 0x2a2439480a90112 0x1fc53a873f016e 0x254c52582909513) (w 0x2a2405c4a4b8b5e 0x15f453f8a830e7a 0x29fe10d87268afb 0xc74199802906cd))) (q (q (w 0x150c22b83b508b2 0x1ca2544c8470a22 0x9cc13b88e714fe 0x29fe39d8295052e) (w 0x134404082c71131 0x268c1f0823905d6 0x65c36a83531276 0x21fc47382530d7a)) (q (w 0x1ce4395870f0e76 0x1a8431a86990fe2 0x27944ad487f8aaa 0x257439486d50a96) (w 0xa1443f87270436 0x29fc0dd83710e76 0x155434c882f0b5e 0xd4c4dc847290ff)))) (q (q (q (w 0x1f8c35e81870316 0x18d443f82911272 0x1cf453f85550d42 0x15f4010873b12fa) (w 0x1cb42d78a750e7e 0x14ec53b489981aa 0x86c17687270542 0x1ca40c383531276)) (q (w 0x9cc3f186bd0c6a 0xa4449c84630d42 0x21fc25981bb0aaa 0x16bc39d855314fe) (w 0x2264541873d0e5a 0x8453a873f01aa 0x24ec35e48998afa 0x6ec43f84cb1272))) (q (q (w 0x15f4010873b14fe 0x1cb42d78a750e7e 0x21fe44c873501aa 0x18bc0f487e908d9) (w 0xd4c04f82ed129a 0x24e413c86bd0de6 0xa9c2d7873b0522 0x21436a493b8996)) (q (w 0x13b404f895b129a 0x1cec4af859b0de6 0x2144a649b98b5e 0x256c37986d5013e) (w 0x24ec4dc827704f2 0x12c426585fd0e52 0x1cd42d7872d0e76 0x143428985310e4e)))))) (q (q (q (q (q (w 0x1cf44be869d0a7e 0x1cfc06a889910fe 0x21fe2be802114ea 0xd9c19983371471) (w 0x1cf418e8a7f00de 0x10a4544845908ae 0x16bc43f87310a92 0xb6a037c57d01aa)) (q (w 0x2bc19987271496 0x1a6c1da84590436 0xdec2a484290e52 0x15f406a873b14e2) (w 0x21fe2d7806f0e5e 0x1f8c286818708ed 0x167c2cc873508c6 0x138c26484cb0e6e))) (q (q (w 0x13e427d82a1058a 0x11641a382ed05d6 0x61e0dd85af0e76 0xa8444cc0910729) (w 0x841a3844f05da 0x1f9c1f7830e85db 0x61c211842b05da 0x24220c3c0210e76)) (q (w 0xb1439382e90542 0x151c39487370436 0x1aac0c385190a96 0x1554350869f0c6a) (w 0x16bc53f887f0e62 0x15f401080d50e5a 0x29d439f806f0e5e 0x16dc4f340d58e7a)))) (q (q (q (w 0x1bc39780d5030f 0x3562d6887880df 0x83a176c2c51129 0x14bc06a444f84e6) (w 0x1cd23f3c73d0afb 0x14d429c873f0fea 0xdbc1bb83990c76 0x1a9c1d282c309fe)) (q (w 0x111432d87ed0752 0x105c1a880f9079a 0x1bcc39686bd072a 0x1cc401780290016) (w 0x86c3948a71014a 0x1ccc39c872b0e1e 0x2cc04d80b900de 0xe92353c7e70122))) (q (q (w 0x205c1d247e789fe 0xd4448647f5888e 0x24ee2d9855a90ff 0xee24a6ca610895) (w 0xf6c53149b98152 0x28e61a8872c93cb 0x18e2525c3d314c5 0x298e39d86398b52)) (q (w 0x2532538c5a91209 0x8a4379494d869e 0x298c39f8a4b082e 0x1bc39989dd0e62) (w 0x2e2525c6a70e5e 0x29d60448a638052 0x3dc07c86d50d7a 0x292c42780a50de6))))) (q (q (q (q (w 0x4f2525c06f0e66 0x158410885fd0362 0x16b44d8850d0a26 0x24ea53bc54501aa) (w 0x29dc39e493b8a56 0x245a525c2731496 0x21dc1dd4a7f8fe2 0x17344594a898152)) (q (w 0x256c1e986d50996 0x1cfc39a81ab0466 0x14b414a859b0522 0x16b413c893b0a1a) (w 0xdc439d853f01aa 0x15fc0f3838a9517 0x86c545873c951b 0x1a9c397806f0e66))) (q (q (w 0x2a2e52587290e62 0x1cd2547c52b01a9 0x7a406a852d0c3a 0x2a3c39f83d30716) (w 0x105c1d2864f105e 0xdc454586f3013e 0x1cbc03787330e62 0x1ca410d873d0d4e)) (q (w 0x121c2784a8b9496 0xed43388599067a 0x13ea338c5110a1a 0x1af40dd8a9186aa) (w 0x2a4e39d8939052e 0x271e12b89c712b5 0x2a4c34783551065 0x1af42658671081e)))) (q (q (q (w 0x1af407c873b1272 0x201437989c71272 0xf4c288850d0e76 0x1584397893b0e7e) (w 0x150c2ad852d0e6a 0x27c42eb803e8d1f 0x103c2248355069a 0x34408580c10ce2)) (q (w 0x17ac33181ed110a 0x160c35a86b30b9e 0x1ce439580f70996 0x1cd41e9854303aa) (w 0x8fc39780850a5a 0xfc40286f2807f 0x156c288868f0daa 0x150c49d873f0ac2))) (q (q (w 0x306253887a807f 0x1cf454585ad007d 0x1a9c52587290436 0x1c9a01fc06f0e66) (w 0xb6a2ebc03f1106 0x298a338c3b90676 0x23ac226468f811e 0x298447e46a789f2)) (q (w 0x3ec34786bc8de7 0x220e20b87de9067 0x10940148a390d79 0x2984226808f0172) (w 0x175c36a883307aa 0x1ccc01f87270e5e 0x1a5c2aa45d780de 0x1cbe29880d48d7b))))))))) (q (q (q (q (q (q (q (q (w 0xfc39385d70e7a 0x20ce530844c8baf 0x544844885869e 0x27c60fd81f70a4e) (w 0x14f451cc52712f1 0x242400580b89497 0x175c525c0931496 0x1fd201fc03f0e4e)) (q (w 0x11f2460c8c109fe 0x2a2e16287d913ee 0xaaa549c32709c1 0x160a155c5b90c4a) (w 0x19cc2d148b5916a 0x3ec1aa844c952b 0x2a665308442952f 0x2a6254ac5211529))) (q (q (w 0x95c1464a9b882e 0x2a7e2a08558953b 0x11aa492c07f1249 0x20bc3f4838d03d2) (w 0x126c23185c09543 0x6d60da89c28b83 0xea24e1c34109e1 0x278c4cd4aa3858a)) (q (w 0x20424f1c13909da 0x13d21ffc25b07fe 0x126c2ac4aa58376 0x62c1474aa78a82) (w 0x2aae22f8a129553 0xa442cf81ab12b5 0xa32556c8c504f2 0x205439f4aaf93de)))) (q (q (q (w 0x2ace2d6859c9563 0x24ce3f688731265 0x26ca55ac9850719 0xa9c1c84095812a) (w 0x2ae622f8468956f 0xa5c148822b10bd 0x2aee2db845690bf 0xe5e1c98013072d)) (q (w 0xb6a55ec02d1121 0x287255fc4ad0946 0x540fb4ac187a6 0xa6414d88e09587) (w 0x2b163238ac091c3 0x231a50ec3e11439 0x3dc3fa4ac781f2 0x2b2e04f8ac9882e))) (q (q (w 0x151c27582d5091d 0x2b3608b81f685ab 0x28b2567c37b1009 0x28c41744a2d8a9a) (w 0x2b460a784909463 0x982569c42908b1 0x1dba56ac29f0532 0x26c0594ad791c2)) (q (w 0xba256dc3a715b3 0xe405a4add9116 0x2b861ea84d295bf 0x280a41ac54d1069) (w 0x7da501c29f0536 0xacc1cc485f90be 0x2b964e8877895c7 0x14cc2b482590b0d))))) (q (q (q (q (w 0x12843bc44d989b2 0x1ddc2538ad695cf 0x191c319867f15aa 0x2b5e14c829d070e) (w 0x2ba61dc833b0775 0x2bae2d9852b108d 0x2e2576c0330161 0x16b42ab4aef805a)) (q (w 0x2bc62968a148aaf 0x280a579c0890165 0x21d63958a1510ea 0x174423e85630d6d) (w 0xa7c14e829b10e6 0x21d625688748d6f 0x1ddc47088f104c1 0xa64251849b0e56))) (q (q (w 0x23c450a4261853e 0x23c614c829b05ca 0x2bd62cc8a550b39 0x129c43a4af78a7e) (w 0x2be6159846e90eb 0xaba571c53915c5 0x2d2157c37b0a6a 0x147c4304afb811a)) (q (w 0x2bf61a3844290c3 0x2b3257fc5b508ad 0x1dec1874acd84a6 0x6560ca84e09603) (w 0x87405c80390e55 0x175a581c7590126 0x2c0c3ac821d1252 0x28c42aa45d7811e)))) (q (q (q (w 0x84518c2990536 0x175c3b780b91607 0x2c1601080b68baf 0x2c022ebc08f0bad) (w 0xffa210c421084e 0xcdc2cf43ff8a6a 0x86c3ac4427866a 0xbda2ebc5d70e86)) (q (w 0x12b44be4b07805e 0x2c2e023806f1613 0x2852586c5b708b1 0x191c2b0867f0952) (w 0x2141c7804700de 0x2872037c299053a 0x211c3b983a31026 0x1b6c03787430a62))) (q (q (w 0xfdc22887710efe 0xa6c1e683ef07ea 0x207c586840f053a 0x1146501877880df) (w 0x1be2eb806f0ef9 0x207e2eb855b0ef9 0x103c21088bd0ee5 0x10863f6829b0d6e)) (q (w 0x128c35bc0470e55 0x1dc40ea84210ef2 0x207c298852f0e86 0x1bc2eb877d0eb2) (w 0x15842eb877d0a7e 0x2bc2037c5d70efa 0x1bc336869d0a56 0x156a037c5d70efa)))))) (q (q (q (q (q (w 0x64c27044218a62 0x1df42db806e8327 0x21d4573406f8bae 0x128c2868af689c3) (w 0x108c18485610ab6 0x11c39585d70efa 0x207e2eb877d0b6e 0x16dc2ad850d0b31)) (q (w 0x207c5808335066e 0x207e03785d70efa 0x1a06340863514b1 0x175c3be853f103d) (w 0x10b425488f0903f 0x175c3be853f0ac2 0x207c1ae876f068e 0x10b450a487580de))) (q (q (w 0x280c3bc85410b82 0x18bc31687e910e6 0x21d4395802505ce 0x1df43ac82990536) (w 0xc7c18d83470bae 0xd84361835d0ede 0x1df42db806f103e 0x23843ba406f8bae)) (q (w 0x1caa173c63300de 0x1dbc25684a108a2 0xb9e3ac898705ce 0x1d0c2ad825513d1) (w 0x138433d87e915aa 0x1cac3bc87771406 0x1d6425684a1094e 0x12c42a0855a885b)))) (q (q (q (w 0x280a228c143085a 0x114424d87790d02 0x10b43b7834f0eb2 0x2a2a228c06f0eea) (w 0x1fa44398a150ad2 0x2964317862d0a7e 0x12a43bc88470ee6 0xd3c228872b0946)) (q (w 0xb9c329842d0ede 0x1bc3ba829f053a 0xb9c2b0442d8ac2 0x1dd4295877f158a) (w 0x10b4297877100de 0x1fbc52c406f8b5a 0xa743b7834f0fb2 0xb5c2a1813a85cf))) (q (q (w 0x22c059442d8942 0x126e04980b888a3 0x36a270c881070d 0xf4c27045c18116) (w 0x1b0e57087708d03 0x1be03785d70ef9 0x175e03780a9016d 0x2a43acc02f016d)) (q (w 0x3dc51f47ef80de 0xfec3ba877f13ca 0xe4c36d840f07de 0x14e41cc808d0772) (w 0x1bc054855106f6 0x1a6c28f8954903f 0x149400484748d37 0x21d603782130a26))))) (q (q (q (q (w 0x1fbc3b78b030bad 0x1bc2a8887b0efa 0x105c28286f88baf 0xc9420447ef80de) (w 0xdf4512839508de 0x163c48480930a46 0x20bc361853b03b6 0x1fbc36d83a30c9e)) (q (w 0xa6c0ed853b0b1e 0x175c3b9806f053a 0x21d405b46c38eea 0x1fb41d3809b10eb) (w 0x22cc320854b04e6 0x1dcc037829d0536 0x29443a48bd8bae 0x105c37c89fd0a96))) (q (q (w 0x175c3b9806f0402 0x1dfc12d891c90eb 0x2e41c38ac1079a 0x22f436d881b00fe) (w 0x20bc36187430532 0xa6c43a83a30c9e 0xa742eb87730eea 0x21d610f872a9037)) (q (w 0x21bc3618743005a 0xe9a361c81b0ee2 0x22f604d881b926a 0x1dcc05b829d0536) (w 0xb435b45d78bae 0x21ea2ebc5d70d86 0x1bc2eb877d0a8a 0x1dd420b82e68baf)))) (q (q (q (w 0x25b405286f90d3a 0x1bc4b0837b0ee6 0x1dd2173c0910ef2 0x18cc47086c38d3a) (w 0x24541c648f18c8e 0xa6414e88f1123b 0x20bc56086c291e3 0x23c404d83a70c9e)) (q (w 0xa7414d85a50efe 0x1dbc03785450ab6 0x2a433883ba8d87 0x1dcc054896d00de) (w 0x129c17387710d86 0x151429684a910fa 0x2d2173c5d700de 0x1a64010882f13f2))) (q (q (w 0xa6414e85551462 0xf0c19d8b008ce3 0x207c1c983bb0772 0x1bc054855106f6) (w 0xe4c33887708727 0x1bc05482e70efa 0x2d41788a888727 0xe34240807f0242)) (q (w 0x1a6434b882f10e6 0xa6414e829b0aaa 0x1bc0548551053e 0xe62338c49d0ef2) (w 0x1dc41bd86c38122 0x175c1c9876f0ce2 0x29ca1c9c2e70efa 0x1fc56c46718122))))))) (q (q (q (q (q (q (w 0x1fb41c683a70ef3 0x155434c8697105e 0xa7414d86710ee2 0x1df41c987730532) (w 0x2c14518481f85ce 0xb9c3be881f0ede 0xa6c1c98773117a 0xe4e173877d053a)) (q (w 0x26c054881b0ee5 0x206e037829d0536 0x85405b815710e9 0x144c29d87431036) (w 0xb9c3be83930a16 0x2b02173c5d700de 0x24ec3bf8a1510c6 0x1dc21c9c06f0a8a))) (q (q (w 0xe4e17383930afa 0x1cac090813715c9 0x1d0c37c8ad5104a 0xe9c3f784170136) (w 0x1fa43f688730746 0x1df42aa86990d2e 0x1bc14e829b0726 0x14221c9c2e70eee)) (q (w 0x2a1403741e383c6 0x175e04883930ee6 0x247237cc137089d 0x2a414c829d1102) (w 0x1b6a3f7c77100de 0x1dfc264858d049e 0x2b0423383cd07aa 0x1dec41787e909a6)))) (q (q (q (w 0x93e3b8829f0532 0x1fba269ca330aa9 0x16361c987730bae 0x2b5c04483d50db5) (w 0x2afc178872b016a 0xeec19d848b05b6 0x149c3a1855d0772 0x83c109868d0a26)) (q (w 0x1a3603780a90aa2 0x6b4250884d0279 0x12c2395c5510aba 0x2da130c76f04c2) (w 0x1574395826102ae 0x1a3403780a90aa2 0x1dcc173858d0efa 0x2bf417f42618726))) (q (q (w 0x20bc25680390cba 0x2b041e982db027a 0x1dfc207833b0abe 0x144429583b90776) (w 0x6b403780a90aa2 0x1dcc2c6877d0d1a 0x23c3fb47ef8726 0x18ba0a8c06f02a2)) (q (w 0x19e428f88e1049e 0x1dbc3a181510962 0x1fbc2ae872b04c2 0x1bc2a88207035a) (w 0x16343be87710d1a 0xe4c3b982e70eee 0xee42ca855a82a3 0x54410a88770a26))))) (q (q (q (q (w 0x2a42a887710d1a 0x1dcc2c6877d00de 0xe405b41518726 0x5462eb8150840f) (w 0x1bc0a889d50ee9 0x84174876e849f 0xa6414d80b9131e 0x2141f0838e84c3)) (q (w 0x9821c7c299053a 0x21ac1c786db0112 0x1dfc50a86750c6a 0x1bc0a8877505e6) (w 0x1dc4298874305ce 0x1ada127c24f0a5e 0x5460a887750072 0x93c3be881b016d))) (q (q (w 0x544518876e84c3 0x93c3be82610042 0xfc42d387fe82a3 0x24c29e81fc849f) (w 0x2c00980b884c3 0xbce2a8892285cf 0x24ea1c7caa91071 0xb9c0a843938a8a)) (q (w 0xb9e214859882a3 0x5822aec54b1215 0x27d2018c4a50062 0x7740fc427d84fa) (w 0x71441e41f9822e 0x16562a782108b1b 0xf5445980f71171 0x175e2a3848e8b4f)))) (q (q (q (w 0x274c162814705d1 0xba62a788ae828f 0x119a346c4630cd5 0x171a35bc4cb150e) (w 0x29402e46db87a6 0x57a395c05f041e 0x2972003c011000e 0x112a3b8c54906fe)) (q (w 0x11da3b9c35101f2 0xaf615e84db89b6 0x13c2346c49f0d19 0x210a0dbc1b7068a) (w 0xa444ad89c70a42 0x1dd62a582730b5e 0x1932020c3190081 0x208c1d4431986e2))) (q (q (w 0x26ca326c2c513a6 0x1dfe0ed8777811e 0x12023f7c26f14b5 0x1fde0828101058a) (w 0x17ba40dc4cb08d1 0x19e431e45ef8b5a 0x1c742658a108c7b 0x3fc153846a8cf3)) (q (w 0x105c4cb481f820a 0x1c6c2d782909047 0x2a437887191046 0x9cc2f787230a0a) (w 0x1c5a41ec8f30136 0x193438a8099132e 0x84409c871f0202 0x1c643bf871d04de)))))) (q (q (q (q (q (w 0x1c8c4e5809b0152 0x1c6a04cc1db0bde 0x103c20b859f0b5e 0x76c13781b50132) (w 0x29437880a90e32 0x25ea04cc54b1396 0xdbc431c5a3081e 0x6d413780990a3e)) (q (w 0x2a438c809b03b6 0x17bc391854b1396 0x17be09c896a8133 0x153c09c826f0421) (w 0x22be20b86f090eb 0x216c29e883d0e2d 0x264390808f11ce 0x20f609e82108133))) (q (q (w 0x161a42dc21d0e1d 0x211a45cc3f509be 0x147c1df48bd8a62 0x172c38e48e18b46) (w 0x23c61e980ff0952 0x242e29f85ab0ab1 0x2bba48ec5ad0ac1 0x1c4c42d8923811e)) (q (w 0x26639787230132 0x7e2397c3d314d9 0x1b4a42dc53b048a 0x1fc04681ed047e) (w 0x26438880ff0206 0x124419e82d892ab 0x25b601680b092d7 0x1aec07c841710fd)))) (q (q (q (w 0x26c05289270de2 0xb6419f833312da 0x1aee16f839f0582 0x1c8a43fc4d30fed) (w 0x12a433c497b8afa 0x19ae4b5866a9397 0x155a4eac49f0cf1 0x4440b245578a7e)) (q (w 0x4cc2c68177005a 0x1c84429820f03be 0x46433c49e584e6 0x5a4fac02d02ca) (w 0xafc08c84731526 0xb44fa81c90cf2 0x1c4410f870f12aa 0x1c8c3f485750132))) (q (q (w 0x182e30587170afa 0x21fc38a84ab0cf1 0x87c38789d50e3e 0x1c8c3f480990e22) (w 0x182e30587170afa 0x26924aac31f05fd 0x182e38b897b0c16 0x172e38e85cb0e29)) (q (w 0x25ee3f48a830cf1 0x128c4eac2190e1d 0x25ec33d87f70e3e 0x1fde48e80990e22) (w 0x1c544bdc4ad13a9 0x264388891d0fee 0x2644bd87108fef 0x1c5447889d492f7))))) (q (q (q (q (w 0x24743fb871b12f6 0x1fde30580990e22 0x1c443fb821b0e45 0x14b406a47f78132) (w 0x27d60ef821091e3 0x26c05288230de1 0x2c40ab89e48de3 0xe2c03f86f1041e)) (q (w 0x1b4c3ba871b07a6 0x9cc4d2882f12ba 0x1c3c30583710e42 0x1c4c04c8711043e) (w 0xf8448d46f18fee 0x3fc081823f010a 0x246a4d2c0990e22 0x26438880ff0206))) (q (q (w 0x279603f8aee9237 0x1c6a48dc60b1236 0x1c8448d83d30eea 0x269436987f70e26) (w 0x19b44e5491b8c16 0x15e438d85d112fa 0x15e6082810307a6 0x3fc25484ad0b95)) (q (w 0xdc448d8579123a 0x15e637887230c16 0x158c13989c70521 0x190454645cb8e42) (w 0x40c2e585d10d52 0x1b4c04c8711020a 0xdc41e985ad134a 0x1c8c3fb87130a8a)))) (q (q (q (w 0x1c6a2e5c60b0de2 0x15e438785cb008e 0x172e45b858c8af3 0x207a305c721110e) (w 0x21436946f1950e 0x1c441e683f90716 0x251c4ed43f98132 0x1c8438e85330b12)) (q (w 0x26c38985630e4a 0x2844119886c8fef 0x1a642e787e903da 0x1fdc23285550d46) (w 0x40c22b840f0fbe 0x21410d85790e4a 0x16d404c871101fe 0x41408185d10fda))) (q (q (w 0x15e4392837107f2 0x1fde12d829087f3 0x1c3c389825b0c15 0x264388821f0436) (w 0x1c941fc86d30b6a 0x1a3438e43f98af2 0x21fc37886bb0e3e 0x29445787de8c17)) (q (w 0x1c5401c80b10136 0x86c389460b8c16 0x1c8c04c87110c16 0x87c387460b8e36) (w 0x264388860b0d77 0x22cc36987ed0e46 0x1c4439183f90e36 0x1b4c04483710132)))))))) (q (q (q (q (q (q (q (w 0xdc41fc871b1166 0x1af439180990e22 0xfe639188810e46 0xfe42bc83930e49) (w 0x1c4425489d48727 0x1b4a305c3f90132 0xf34042858904b6 0x19d443588c9071a)) (q (w 0x264388881f054e 0x1624305871c8b13 0xdc41fc85690a56 0x1c522c4c5790e4a) (w 0x15841fc858912f6 0x16cc1c9871307f2 0xe4e2bc872507f2 0x279a1fcc5b30ac1))) (q (q (w 0x1c941c987170b66 0xcd422d45898af2 0x182e2d487248b67 0x26622f7c54f0bdd) (w 0xccc16e46f183be 0x12ac38dc2fb05fe 0x21fc38a80390566 0xe4c38b839f08f6)) (q (w 0x1624391821f0e1e 0x224a40fc0990e22 0xb6424f84630232 0x4dc24f8491067a) (w 0x21b62a7868d08c6 0xe7c436881f0e3d 0x87c38783930e2e 0x1624391821b0e26)))) (q (q (q (w 0x29c240fc0990e22 0x138c436c54b04e6 0x406082810108fe 0x9cc50f89e313b5) (w 0x1c7c2a787210b52 0x21cc50884c90202 0x155434c86970fd2 0x86c3898535103e)) (q (w 0xe4c38b80990e22 0x162439185790e4a 0x14ac33c8724820b 0xe4e307867f0a5a) (w 0xe4c08288470e31 0x57414b43938b5a 0x7b403f80b9138e 0x1b4c28687210206))) (q (q (w 0x12b438a82a710ce 0x19e433a886b0e3a 0xe4c2d688470a5a 0x150c49d872501fe) (w 0x26438881050e32 0x16320aec57d0e2e 0x8cc14b829104da 0x5762d6872102ba)) (q (w 0x1c3c31e82190e25 0x211c288851302ba 0x26438881050e32 0x57a0aec91d0b5a) (w 0x16342c3818f005a 0x148428989db02ee 0x83c10a826f04d2 0x1c3c38981370152))))) (q (q (q (q (w 0x1c44390821f0436 0x15340ae87230132 0x4020c7c1050e32 0x1c8c10d871309a6) (w 0x1c7c04c871102ba 0x172a080c725031e 0x1c844a3897f12b6 0x1b4c03f8974831f)) (q (w 0x1c4c054818f0166 0x173c10f821b0e1e 0x3fc08185550d46 0x26438881050e32) (w 0x3fe0ae87230202 0x2a4080c27310a5 0x269430541038a4e 0x22404886d30e2e))) (q (q (w 0x1c64054802d016a 0x1c4207fc0ff020a 0x3fc38980990436 0x1c8c35d815d0e46) (w 0x26604c871102ba 0x118207fc29f0c41 0xc9c0ca4105853e 0x63e2d484d882bb)) (q (w 0x17020cac53f1565 0x14ec0fc426f84a6 0xa7e1ee8a2283f3 0x27a2193c5a910a9) (w 0x14d450443938a16 0x134e2a489fa88c3 0xdaa26cc54f13c5 0x125a1b5c36d0606)))) (q (q (q (w 0x13621b6c4930a2e 0xdc366427f84fe 0x78c1c644938e7a 0x14342858a8a83c7) (w 0xe1a24bc67b0c9e 0xdc415384d99296 0xaae04c82aa8af3 0x274a2c4c5450ab1)) (q (w 0x51c23545c18c86 0x191c43986330cfe 0x117c1b888c90c82 0x11ae191858a828f) (w 0x172e1a784cb1169 0xe8c172836f1369 0x1a8431a86970fda 0x183e3e0830e8c17))) (q (q (w 0x1c32310c50310e1 0x18f63ab876d0a0a 0x107e3008657083d 0x119a300c2c5074d) (w 0x177c04344cd899a 0x2bba2dcc0990b72 0x3ec41945df8126 0x5a321c3db06a2)) (q (w 0x13b42d1415d82ba 0x5660ac80b88caf 0x151c24c84c31289 0x1e344f786c48cf3) (w 0xc3a35dc34f06aa 0x16cc22b46d38d96 0x110c40b87de8b67 0x2842dc470f87a6)))))) (q (q (q (q (q (w 0x68427c4711813a 0x9e44af41998332 0x1c4e09b899a8343 0x254202dc28300b5) (w 0x14238ac54d05ae 0x26449f40518132 0x15604c80548e2f 0xa01dc0990075)) (q (w 0x2642e140038132 0x16fe04c85be8b87 0x1812304c0990c11 0x2640b446058132) (w 0x88e04c822282d3 0x1ef204cc0990c0d 0x1562303c4a30952 0x17e409647198a7e))) (q (q (w 0xd3c27c412d8c0a 0x18163db830e8bf3 0x11aa38ec5c30601 0x259c23343218642) (w 0x1464054821288d7 0x2a417945198a4e 0x27bc022807085e7 0xc051471f8052)) (q (w 0x16e603c85b88147 0x1c8620a84110c75 0x83c34a81331161 0x1c9630885a28e47) (w 0x205e1878549148d 0x20440fc2a30e39 0xb0c1b88937070e 0xad444c4855858e)))) (q (q (q (w 0x21c60848a5690cf 0x21fe2a082890841 0x1cec43880470f6d 0x128c3ea879d0f1a) (w 0x24ec297860f0942 0x1d4c2ad887d0ac2 0xc2c183854110fe 0x1da2438c289061a)) (q (w 0x224e09b887f8436 0x265a457c21f0e75 0x2be23bcc99f0ef2 0x13142608539093a) (w 0x22de2078a6c9163 0x21c43e8827310fd 0x130c0ad8ad090e3 0x14f44f8415b898a))) (q (q (w 0x24de4d6873a9237 0x24fe4d1808b0dd5 0x189e31d862705a1 0x26f249fc07f127d) (w 0x252e1428945933a 0x2682438c8710ea6 0x161a4afc50b0a36 0x259e26084c70a6e)) (q (w 0x24fe049893f0f39 0xc2c52382790879 0x86439d4975861a 0xf842658a7a92f7) (w 0x14ac2c349a1847e 0xa9c22f89a10faa 0x209c254878d0c1e 0xc341858307098e))))) (q (q (q (q (w 0x86c3e849a58982 0x5843ce89a5136b 0x2e403f80110122 0xa2455e802d0dd6) (w 0x1d4c0b98141050a 0x1f2413987691296 0x9cc3b4897b10e2 0x20ca144c94b0ea6)) (q (w 0x181437580fb07aa 0x1e7418683070616 0x3062a180c090e3 0x1d4c29d811d11a9) (w 0x16b43e889ad043e 0x252e3e0873b0516 0x131c2cd854b1359 0x252c39d82890986))) (q (q (w 0x1346268809892f7 0x166a253c4a70ac1 0x252c4bd89a58a7e 0x252e14484c3098e) (w 0x24c24bdc5ad1349 0x1cec2cd89318a96 0x130c144897b0fa2 0x76c41e49a5898e)) (q (w 0x2ae40848753135a 0x5cc2aa86990fd2 0x16a43ea84cb08f6 0x25ec3e889a51262) (w 0x252c26384c30512 0x2a410749318e76 0x29c42a5887e9297 0x130c144897b0fa2)))) (q (q (q (w 0xd5434449a5898e 0x1f5430284cb0d13 0x152c2cd8a710b5e 0x1b4c0dd821b0ed2) (w 0xc1c186830b039e 0xa244bd87d11262 0x18124dec4c70986 0x1b4c0dd85af0d12)) (q (w 0xc1c186830b039e 0x130c144897b0fa2 0x1a2649884cb098e 0x18142ef835510e1) (w 0x21c6186830b060e 0x1e74049815904c1 0x10bc384809f132e 0x163c3d5876910e2))) (q (q (w 0x146c2a4854b081e 0x1a242cd859f0a16 0xc3418581cf0da6 0x25ec3e88931060e) (w 0x1d4c26384c30512 0x16a44b34159937a 0x1a260b987d512b2 0x5664de875302b2)) (q (w 0x45c0fe801308ed 0x1d4a438c4c50982 0x1da443889598436 0x166c285851b0a96) (w 0x130c4bd87d10f82 0x177c4ac4871898e 0x198c22183d30f3a 0xc2c30285550d42))))))) (q (q (q (q (q (q (w 0x25624b3c30d060e 0x259c20785a312be 0x131c261897b0fa2 0x21c42d7860506aa) (w 0xc1c186830b0da6 0x12ac01c866892b3 0x1c2407c894d0f1a 0x15242d1840f0872)) (q (w 0x2bea334c4c3098e 0x84c406879d08f2 0x29407583d3104a 0x168c207843d0886) (w 0x1a842a5872b0cc6 0x19a44ac85550ed2 0x130c4bd87d10f82 0x16bc3028355098e))) (q (q (w 0xc3418586d310e2 0xa2c2d78369060e 0xc1c18581cf10e2 0x3ae0ac82891262) (w 0x1f5434489a50ea5 0xb92075c0eb02b3 0x151c2cd4479858a 0x74625281d08c0b)) (q (w 0x56a334c1750d75 0x1304239846f0a16 0x1fc05c415b898a 0x56c150838d0d77) (w 0x1f24458879d0072 0x14ac2c2472b81d6 0x25ea406c4c1098e 0x21c626384c30512)))) (q (q (q (w 0x131c2aa897b0fa1 0x1f42498c2890986 0x142c23849598aaa 0x1eac1b8879c92bf) (w 0x130c51688b10e56 0x20bc07587c9098a 0x257a395c9310d32 0xb041b6848f029e)) (q (w 0x1cac3c6835305ca 0x1304261815b0542 0x18d407587c9098a 0x73c36989310d42) (w 0x53e183830d0616 0x5620adc54714e1 0x1e341a984fb0996 0x1aac0dd81cf0da6))) (q (q (w 0x53c30789310d3e 0x53e1858307061a 0xe40b080111251 0x29943e8814f1126) (w 0x130c26280eb0f92 0x56603f888a829f 0x29943e8814f115d 0x3ac3e484c50986)) (q (w 0xea420785a2829f 0x1cae10f87d086db 0x1cec26184c712f6 0x224e04480b09117) (w 0xe92445c2891115 0x56c3ea48b1813a 0x1e341a984fb0996 0x6ec0e786d3094a))))) (q (q (q (q (w 0x183c498869f0d56 0xc340a7888b093e 0x3ac3e4830b060e 0x12d20a7c4c30512) (w 0x165409b88710eee 0xa240a7875303b6 0x7421a9c0eb0f92 0x5cc0b783530b62)) (q (w 0x1d4c07587c9011e 0xb041b641d1829e 0x2a43d581d1091e 0x131c2a782170136) (w 0x1f2414484c50986 0x24c434b87ed01d6 0x10f20e8c14f0ea6 0x151c2cd85a30b5e))) (q (q (w 0xc2c26184c701c2 0x11c01f4217861a 0xdb6053884e86a7 0xc2c1b6842505b1) (w 0x16c40a787528b63 0x1f2414482168b63 0x85e2d8870901d6 0xa2c535840b08ad)) (q (w 0x2514427825504a6 0x85c16b830d060e 0x53c3a980eb0f92 0x14ec08e84768b63) (w 0xb9415082a70f82 0xe0c2d887b70cd2 0x1d4c16084c50982 0x24c43508635029e)))) (q (q (q (w 0x1f2410b82d70f1a 0xa2c302411d81d6 0x4743ce808f1236 0x130c263814f0ea6) (w 0x47607587c90512 0x1cec0e888711359 0x151c24c848f02aa 0x131426180eb0f92)) (q (w 0x21dc1dc40eb823a 0x53e05280b6823b 0x11a20e8c3cd070d 0xb9a0bfc17f030a) (w 0x85e26184c70a92 0x37606e800d01b5 0x10f2144c80d0fa9 0xc3418580a50152))) (q (q (w 0xb3c050888885cf 0xf341e982888b63 0x181645e87528513 0x1a12307c0a7076d) (w 0x139c04c46098c12 0x1a162e2865c8cd3 0x1baa369c67f08cd 0x260c0a2477784a6)) (q (w 0x1aa435786b110e6 0x1a14221414588be 0xdc424b4685854e 0x85c3d5480d88be) (w 0xa9c23387e9101a 0x1812406c45f0996 0x9cc4ba87690432 0x131c4bd85ad0c0b)))))) (q (q (q (w 0xd4c39d85410986 0x21e2438c91d0946 0xa2434248778a56 0x2bdc4a0840f0f3a) (w 0x21c418584c70a7e 0x1e341a784a90f82 0x21dc3ea891d095a 0x21de54787d48513)) (q (w 0x3544a0880d0f39 0x1f0443887c90a7e 0x2474256878d0952 0xa2643b82890f6e) (w 0x131c29f860512f5 0xa241a9873b0986 0x42440d42898b5a 0x152c47f460588be))) (q (q (w 0x28da406c4c3098e 0x203240dc2a707a2 0xa9c35b48718b5e 0x16a440646b788be) (w 0x4bc0b485f6901b 0x5a61388294825f 0x130c263854b142d 0xa2449f87d084e3)) (q (w 0x21de00583948bef 0x102c294859708ad 0x24c0fa81f10702 0x13141868307098e) (w 0x3e3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,216058464190470),(3,96768366002325),(7,990895284262510740),(21,112713432350865),(24,1040442026183934116),(29,3166850113202627131669033295454382120826470417),(31,1376296),(32,1207024626472026125),(35,1843241),(37,554659404659050865896937603208),(40,47522051017481406482645614444041912337),(42,38365811920806453636391324482660539411576364630033),(45,999912928475078810),(47,113260906021007),(55,1491011),(62,130869245464505973024653331),(74,125906229543069),(75,117110270763165),(76,262470492037476332793191841836),(81,2435213428603756888070),(85,118209782366367),(96,136904567349449),(106,2040052),(110,120958896808090),(117,1925297),(127,218259904036963),(128,12282380438),(129,14430134455),(130,224307217989731),(134,1315106070263595045),(142,9076798001592157913238),(150,262460819745340580137078677510),(151,262474118076930293647676858374),(152,10847144912193109417990),(157,74357498236005667501949096),(162,14056914439506230026281),(163,255046176864326375480163336233),(167,12282224776),(168,67),(172,172041),(173,139104194715838),(174,9298226474024447410312),(180,140749770719391),(189,1711436584051941421),(190,968378385771700374),(191,1603336999258267693),(195,16711950549),(199,16980418733),(201,138554371571901),(202,137455665397950),(204,202315508604967),(208,1153058960070942879),(211,140754468815029),(215,113260906135695),(218,1108016912255041711),(219,16040902799),(232,1531345375045763140),(241,8458606640825314068308624958464037),(248,42540407614237256591417467722473373845),(251,103366241058964),(252,1031427681311695017),(255,139103321890964),(259,13490266262),(262,262473514794756239832910438466),(263,104465886920854),(267,140753260781783),(273,940872212773663045762414903324),(276,1499295),(278,9076897086833086128283),(279,1544788004811014224),(284,1711436584052023325),(293,1053946228801650845),(294,1139539361270243502),(295,139104060448981),(304,117110136520868),(309,128655679651999),(311,120958427046042),(312,15772401847),(314,1612349146651205702),(317,1153050160085262481),(318,9224218816401206665373),(319,140752992002223),(324,2040043),(335,1878069770868924493),(338,13134644785966536564809),(341,30225949719762043970666502),(342,1459221260487196741),(343,1139528917520589001),(350,9003042556543501705380),(360,12027736546106405347334),(362,1044962122311262409),(371,1058469072701153431),(372,75566866777478066511241399),(374,255044968012293734397047472136),(377,122060220833975),(382,127557309112518),(384,15053020595190753755202),(396,31133566489239492302766102),(400,1153060606586691772),(403,9335106443127452672165),(425,1843368),(437,123159329702032),(438,1761439),(452,1967626492090101650069814245589012),(455,9445872510598185975981),(457,9445872512250003554485),(458,120960574849172),(459,134155184283858),(462,9445872501804441968788),(469,4612176960270029619269),(475,122060220711062),(478,1098995421161267348),(485,990912328638914717),(508,16980582632),(511,16980287645),(515,1135030266232471708),(518,104465885880343),(527,262472306053458110236139733022),(528,140754200477877),(530,1646773),(531,140751515803838),(534,75264155684704446714396840),(551,12282282134),(552,12147990678),(554,5192920848324896149781944565596316),(560,77380587624847383616520312),(565,32644723813290777401393160),(569,1062977070777794724),(572,12101528030949210136644),(577,33249260460539738727956502),(585,9150490359409638965264),(587,1030043492977260245744460906569),(589,14295670920),(595,140754200338633),(614,1603336999258398788),(616,2535571103424878000936832075251758),(617,9445872502903752286414),(620,27808430166968156451012616),(621,73752924623204367514050724),(623,130307430383788),(624,544986138151632964),(628,1648378493358686254),(632,131407076245678),(635,140750240473255),(642,12282405023),(644,1878068121400131634),(652,118211661512887),(683,16712106216),(686,1126030763625996447),(687,136904701436071),(688,17181909224),(700,30528771538038851413549064),(702,2040021),(708,1153058410180968631),(709,1153060608667254972),(710,128655344148649),(711,134152566751389),(714,1040435979809603750),(719,140753462083774),(720,9298185943824139460677),(723,29319919496391666742583325),(728,108211478892374322535776263),(729,140752589652175),(732,2435204420304990543878),(733,1121531005711491109),(734,12617965744),(735,218257487446022),(736,12581143384562709635110),(737,224854557212678),(738,15385147562959034818628),(739,15385147558010427047996),(740,11400650838089163833364),(741,37782658542159797328248864),(742,1535796199658586172),(743,3547445),(744,1860053722890649650),(747,1071984270166999238),(748,3350799),(749,3547409),(750,14352044320389790793794),(751,14295670953),(752,3252501),(753,3350805),(754,81919253839900),(755,3416349),(756,1482902),(757,3547421),(759,8781695141208258961583),(760,3547423),(761,3350817),(762,3350821),(763,1058445428234625111),(764,1657385142522028080),(765,3350823),(766,9445858993754741334194),(767,3547433),(768,12618036865013211799574),(769,14942340130748496445506),(770,13134644787066249322537),(771,1121524411662123108),(772,1652879341253935148),(773,62644818754065449564296782821318008902),(774,1026930674592751688),(775,122060220711071),(776,128655679742124),(777,936841640957542536),(778,1711436586065633340),(779,255041945254946268964603609110),(780,3547447),(781,3350841),(782,15385147562959034818596),(783,3350845),(784,544989986912116756),(785,3252549),(787,2150187984958800258232302042628102),(788,1153060604975915181),(792,3449161),(793,3481929),(794,3514697),(795,8634116662475879710870),(796,16980459703),(797,14610298737421724516418),(798,1134975279442591774),(799,9003042556542897651821),(801,4612231007313512865809),(802,3449173),(804,136351657132073),(806,31133566520765789206003734),(808,1906761930002718150681697443897352),(810,12581242475300793319484),(811,9224480049371601682607),(812,1117012568181407864),(817,3514721),(818,563016480049487932),(820,2251609940426824538008949281472556),(821,4990047236500344315685012268982438),(823,77380329307384902554321055),(824,1745097),(825,16040198287),(828,8523413684433733386406),(830,3449191),(831,3481957),(832,4612231007314318606404),(834,309515538777382077359308013641),(836,15772065916),(837,3022969),(838,1040457421293019305),(839,1482897),(840,15101313244),(841,77380587633871626778149068),(842,1053942930065424534),(845,123709488029846),(846,16712106209),(850,8486403092793753395252),(851,4058720595962860273696),(853,3481969),(854,1098978926540431508),(859,4612231010613927256137),(861,1114133),(862,3375225),(865,134154714497220),(873,1914089222039158852),(877,15385147560759206117436),(888,75564874335441879613825181),(889,4464548966684317450269),(892,127005875314838),(903,37782510954693660796125206),(904,26296571794562482897608725),(905,127005875388585),(906,1040455223679312073),(907,2150128559605231334346751075393563),(908,140754200461544),(909,8560325195776761823368),(910,32039854985043497655091206),(911,1053944578997100686),(912,119687567288493311217205314),(913,8633932011042128601238),(914,75566940595983957592826028),(917,136355212861481),(919,12987070831177568526409),(940,1646742),(952,14698602694),(953,12986944728737324982289),(954,128657961443485),(955,129205301321756),(956,544987238133063765),(959,15369429173),(1004,12618036868861838114889),(1005,12618036870511105556559),(1006,103366241099933),(1007,1540282755446382614),(1008,114860497212369227316109380),(1009,15705039020),(1010,69823140833611887920095368),(1011,1540298698834763798),(1012,3416421),(1013,118211594543302),(1014,3383639),(1015,1107986125593895081),(1016,3416445),(1017,3121505),(1018,29319919527919614859411478),(1019,140754468454557),(1020,140753462083795),(1021,1540282755446104086),(1022,1153056756819361936),(1023,1153060608667254997),(1024,1531274456680013844),(1025,122060220809366),(1026,14430126239),(1027,12617964806318856790047),(1028,4612235516961729675312),(1029,4612235518062315143248),(1030,16980467895),(1031,134702322122872),(1032,139104597278908),(1033,2810197),(1034,16980345013),(1035,9445732884717764198604),(1036,1544781406935744532),(1037,12544348975607361216585),(1038,6641503453764181721118),(1039,2150158272886700121074969509773318),(1040,17247993976),(1041,4464548962836026744854),(1042,100616455315606),(1043,140754200109225),(1044,9445552713788258058294),(1045,9445552686847001804840),(1046,100617260621974),(1047,3416405),(1048,2892117),(1049,544988887400448032),(1050,1040449725517078678),(1051,1035950523802001544),(1052,1153060609204256956),(1053,3121511),(1054,74357424264358147099312296),(1055,136905640345652),(1056,12987512183940916576288),(1057,1153056756819443887),(1058,139104663568468),(1059,140754200461527),(1060,140754200461495),(1061,1103491867922202676),(1062,1121531563521679529),(1063,150),(1064,17181311135),(1065,104465887019158),(1066,462804790350073675779050220645598882185245),(1067,12282224788),(1068,633901773675270397285614624942),(1069,125906632220841),(1070,1044947826982305928),(1071,9445786911418336108692),(1072,1153060607593439420),(1073,619044377362102366685046128662),(1074,29319661241973535297241117),(1075,14765695177),(1076,29319845709414273399390228),(1077,3514709),(1078,16980492471),(1079,1745032),(1080,15772426423),(1081,3383655),(1082,127005875388591),(1083,120960574455945),(1085,136905708339429),(1086,16711999717),(1087,129204831068213),(1088,2793593),(1089,12618009843415648559126),(1090,544988887400390688),(1091,140754468339869),(1094,13490110609),(1095,105014636109975),(1096,1286280),(1097,10537320584),(1098,29319919473868721944264712),(1099,1153060609338491102),(1100,14765695172),(1101,623995532908949338447685451972),(1102,9298226493818341236872),(1103,1589839396126556220),(1104,37783433305410893599178784),(1105,76170960756909156876329164),(1106,1153058409375260853),(1107,1044961022799683748),(1108,2793801),(1109,1535771458297970756),(1110,1098977826827305021),(1111,129203891544117),(1112,12617996332616565317651),(1113,12544222866021097578525),(1114,37782916796576829731733536),(1115,1585389670891225161),(1116,5192923331761572794916313897599148),(1117,1026920778988101686),(1118,140754200223925),(1119,1585320401322975264),(1120,309514329740872988338164072470),(1121,16845750444),(1122,1153050159279759517),(1123,1585320401456857105),(1124,12544240884268099321929),(1125,136905574113481),(1126,3121493),(1127,8412616116498780954676),(1128,8412616117598292582454),(1129,5192923331761572835450359744471250),(1130,1098981675453816996),(1131,6641476438213530296372),(1132,8634116660276118233255),(1133,1026919679476473908),(1134,1477234008990990344),(1135,104466222489745),(1136,74357719556396108056346774),(1137,37783433282889047305846804),(1138,12101501004952929615880),(1139,128655545508014),(1140,1711436584052219964),(1141,3023201),(1142,3984933619668022067232),(1143,12101519022650443767878),(1144,2040037),(1145,12282405014),(1146,25692699261640218597556232),(1147,990895282651824273),(1148,12752126013),(1149,12751183921),(1150,12986944728738130296861),(1152,1108016364915245215),(1153,9224227824150620070042),(1154,1153060609338491070),(1155,6715317457704702353462),(1156,117112082825397),(1157,136905574121697),(1158,29319919505397767626555414),(1159,1108016365116547231),(1160,140753394696365),(1161,9445840982102259384492),(1162,1228821),(1163,1711436584656273468),(1164,1531305793096949842),(1166,2040040),(1167,37783433305411991298629661),(1168,1711436586065633372),(1169,1482921),(1170,10066501641),(1171,114359746568334),(1172,13490266260),(1173,1927609368179417180),(1174,309517654545131344502293340220),(1175,1098996520874180756),(1177,15237506057473788264470),(1178,2809977),(1179,136355213918376),(1180,140753193369745),(1181,16980582646),(1182,12544348966810663755796),(1184,140754200477909),(1185,136905708282069),(1187,140749770711190),(1188,1153052908998426768),(1189,118210252169382),(1190,544988887534608416),(1191,3121509),(1192,1108009218089869510),(1193,1053966020682096788),(1194,8744801638765309755528),(1195,3468402264857574031380),(1196,25234964715),(1197,128655545450653),(1198,12544348966810663952413),(1200,1121513419298078868),(1201,841868142126996347231526092820),(1202,99515734925349),(1204,4464575988282216226838),(1205,609136625549358436973268230310),(1206,11342626964),(1207,4058770141607283261478),(1208,138004749852849),(1209,9445863491304303337649),(1211,31133234447846165530722324),(1212,16376045746),(1213,137455665529022),(1214,16712007905),(1215,1153050159749660829),(1216,309517654471344368206515503124),(1217,3449189),(1218,1535786853340037188),(1219,3481959),(1220,309516142871316460353938964500),(1221,74357424264358147099336872),(1222,140749770711185),(1223,1646749),(1224,1121531009604485161),(1225,1026920782679015465),(1226,9445859000898815402159),(1227,544987237797502998),(1228,75564874335441879278280861),(1229,12282380454),(1230,12617949321),(1231,544986138285875220),(1232,309515538814235019913793347604),(1233,4612231001816760033300),(1235,1126035161672564847),(1236,1098995421160833161),(1237,1116992771199508521),(1238,136355213918249),(1239,841874186793267153695102640210),(1240,140753931976887),(1241,125906229543060),(1242,136355212877877),(1243,1153058960070656111),(1244,1108007568553951415),(1245,1477220814515478536),(1247,124806717800596),(1248,140753528930479),(1249,131407076384942),(1250,118211795779765),(1252,255043456596755788029891960852),(1254,1612349146651205670),(1255,136351656091689),(1256,1612345298226036774),(1257,13208332683068834390054),(1259,15385147566807594008612),(1260,1477234008990973960),(1261,139103925936302),(1262,1761463),(1263,1135011022027219100),(1264,126037194979185259254030404),(1266,1384469),(1269,140754200223957),(1270,1153060609338359998),(1271,128655344148625),(1273,13208364209366676987945),(1274,1107989974488637606),(1275,1153058960070008927),(1278,12818235422),(1279,9150589481488167305336),(1280,16980304031),(1282,77380587633871627382005948),(1283,118211594543305),(1285,936859235224101009),(1286,139104731513022),(1287,24696938576),(1289,1603350193599430724),(1292,208915598762076),(1293,1126030763626258622),(1295,139104597409980),(1296,1040453574143418569),(1298,139100503318676),(1299,1135029716073283614),(1300,1603340847884836932),(1301,120958426775659),(1303,1135012121739755550),(1306,1108016365452378302),(1308,16376291509),(1309,1004420928631373854),(1310,1004420927825969182),(1312,1657393389127729200),(1313,9224480044422792798398),(1314,1008921229187940551),(1316,1130537659036631188),(1317,1745077),(1318,9297978721614351212598),(1319,32644576221334235246886944),(1320,1711471770639106140),(1321,8486470663838111293608),(1322,131407076245695),(1323,4612140935321771122724),(1327,4990022465304342295838578149130278),(1328,2891897),(1329,1212561),(1330,1121527164670107874),(1331,131407076196551),(1332,131407277523143),(1333,122608969900183),(1334,1585320401457348681),(1335,1153045214564835529),(1336,139104731644094),(1338,1286289),(1339,136901949841576),(1340,16980582625),(1342,309517654545099809957106393108),(1343,1878069770868981820),(1344,7707625167042179892444456842395668),(1345,16711983329),(1346,14429905044),(1351,2072825),(1352,1657384043010195473),(1354,9076797987847993950351),(1355,1585320401322614801),(1356,544988887534764112),(1357,4464548965584940433439),(1358,104465417216157),(1359,1153058410180968679),(1360,126034243378527479022518325),(1361,12618036868861838041110),(1362,202322018680940),(1363,1153058410180960485),(1365,1603350193733673028),(1366,1153050162366767261),(1367,1053946779027325073),(1368,990891435099127848),(1370,32644723813297375276466196),(1371,12544240884268099248148),(1372,1603340847884836900),(1373,136904298971356),(1374,1384605),(1377,108314513285268),(1379,1585320401456848913),(1380,29319845718422569682706454),(1381,29319845718422571293335581),(1382,1031423831812841620),(1383,14430150815),(1385,140752589611216),(1388,1212439),(1389,1540312442260308038),(1390,1477262046537498692),(1391,110512261218452),(1393,1031441426750709908),(1396,1108003719927685270),(1397,16980582615),(1398,92918800089233),(1399,1384596),(1401,1286294),(1402,9445859000901500125390),(1403,9445859002550767567054),(1407,139103322226908),(1410,1228809),(1411,114362699792580),(1412,136904298799273),(1413,16711950537),(1414,136904298971344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7c40fac0ad0165 0x214414a829704a6 0x1a2443885af0aea 0x7c61cf87b701d6) (w 0x1da41c0c2891369 0x1edc0f8875310e2 0x1eac2d7821683e3 0x2b620f8c7b703e2)) (q (w 0x1caa10bc9970116 0xb444945298512 0xa3413185290e76 0x10f417385050ea6) (w 0x5bc1388273101a 0x3ac186830b02ea 0x5be0f8839f087e 0xeaa173c289135a))) (q (q (w 0xe9c2b28855082a 0x15fc2c186eb074a 0x2cc11982530136 0x1dec25b8279051a) (w 0xf4c1b8838701d6 0x7c434485df0f3a 0x1c2404f8822896f 0x1cec2ef879d096e)) (q (w 0x20bc3f887ed05ce 0x17dc2aa86990d2e 0x1f440f887530d12 0xb9e0b787690512) (w 0x16c225bc0a10b7d 0x86c17345298256 0xa243e8816f0ed2 0x2d604880b482df)))) (q (q (q (w 0x3ac07d87770519 0xb9e0f888c703e2 0x198c173868f0d95 0xa243e885550d42) (w 0x1f0416089d085cf 0xb9a2cbc4ab0776 0x1cec14489ad04e6 0x22bc3a942e79246)) (q (w 0x16c614487d105ce 0x17de0e982730425 0x1f041ea8ab70f19 0x11dc375879d0b2e) (w 0x4c044809102ca 0x4dc28987c9005a 0x83c10985190242 0x7c407584c50982))) (q (q (w 0x1a5c4398699105e 0x41c4b682730aa2 0x1a8c2e7891503da 0x1eac43f85510bee) (w 0x1f44173875302de 0x2562260c5b10512 0x21fa260c4c10512 0x5bc3d584c10152)) (q (w 0xa243e882e70ea6 0x8cc07585bc8983 0xb9c3a9887f0982 0x286a173c2890fa2) (w 0x5bc3d584c3098e 0x9c2260c2e7081e 0xe043a94271881e 0x9c613882e68703))))) (q (q (q (q (w 0x1da21c0c5e90701 0x24da138c38104e2 0x1eac13882890152 0x32c06e438182de) (w 0x103c40b828702ea 0x130418683070616 0x5bc3d58271014e 0x1d436544c385ce)) (q (w 0x3dc419834706aa 0xe0401684c30dd6 0x3ac1c183d30806 0x1f540b98061087e) (w 0xc2c20788170b52 0xb9c384830d060e 0x1eac13880a703e2 0x3ae14487d102de))) (q (q (w 0x141ca80d70811 0x1e74048886f0016 0x130414385a901d6 0x9c405380cb102e) (w 0x5bc3d582e7081e 0xc34185830702ea 0x16e2075c1f1087e 0x2842e1416f803a)) (q (w 0xc0440d82d082e7 0x12520bac5c30c56 0x5ec11141f18242 0x3a111c4fb037a) (w 0x20543dd427184ba 0x22c129800e850f 0x1c72168c6e30513 0x16d414b42e78586)))) (q (q (q (w 0x2054377430784aa 0xcc4279430b8512 0xf84143430d865a 0x267c1e682890dc6) (w 0x9cc3fb432d8e96 0x1d5c36b86490b52 0xf4c198c3d50616 0x11c1968553079a)) (q (w 0x1844109432d933e 0x12f42e8438181d6 0x7fc3b044c1897e 0x5d408241ff944a) (w 0x3dc05141058b86 0x28e03c815111fa 0x130e1ee83d10c75 0x1d8c3d887750dc9))) (q (q (w 0x23cc3a544c581d6 0x26c10f80470ec2 0x159442a44c7932e 0xa1e143874a8b2f) (w 0x1d42263c21d098d 0x5bc1d145b19456 0x15544cb86970fda 0x28a0b7c15106e2)) (q (w 0x1fb433183a3003a 0x15544cb86970d42 0xcb410e816f06e2 0xcc200ec4c7043e) (w 0xb1c17340a3879a 0xd142d1416f8546 0x9cc50642e781e6 0x9cc4f6432d8a96)))))) (q (q (q (q (q (w 0x1dd437743318a96 0x131e075876d0f76 0x16722dcc09d074d 0x23722f4c54b04e6) (w 0x154c05140238046 0x87c1e68287043e 0x26ca051c99f008e 0x1d5c3e2876d03b6)) (q (w 0xcc619887408bef 0x103c2fb85a903fe 0x215c37a41ff80fe 0x28943a545f78e82) (w 0x72315c7bb0ec2 0x28e051821f03fe 0x1bd42a582811419 0x7fe20b840f0e82))) (q (q (w 0x27f412a85a90521 0xcc20ffc41703fe 0x7fc31e43318b52 0x87c00e80a3082e) (w 0x7fe12d86d68147 0x1a2607589530521 0x5da365c0eb0fc5 0x3ac135417781d6)) (q (w 0xc9e075832684d7 0x18da375c0eb1145 0x3ac462463781d6 0x92e075824a8e13) (w 0x239a395c0eb1135 0x3ac4ad473b81d6 0x1da6075897e8ea7 0x276a308c0eb0c21)))) (q (q (q (w 0x3ac126477781d6 0x19be075866e849b 0xc3a34ac0eb0d29 0x3ac0d3430f81d6) (w 0x9ee075827a834f 0x21623bdc0eb1271 0x3ac4f7478d81d6 0x1eae07589528f3b)) (q (w 0x2aba31cc0eb0c71 0x3ac42f47b781d6 0x1f260758aac8f83 0x16323bac0eb0ee9) (w 0x3ac392458d81d6 0x1c7e075871e8e4b 0x1c8a3e8c0eb11b1 0x87405140eb81d6))) (q (q (w 0x17423eac5750e47 0x28643e941d983b2 0x160c06682228fc7 0x87c1898317089a) (w 0x198c34c87f1070a 0x155434f86ab0d42 0x60c02b80648fef 0x15e121816702f6)) (q (w 0x4c2032c1810219 0x1940e1814d0332 0x113407e80570b06 0x174417082e30ace) (w 0x1e4040807b074e 0x105c10f83710b86 0x1fb435185db0bfe 0x1aac35086630d2e))))) (q (q (q (q (w 0x17d42ec820d0d3e 0xc042f9861f0bf6 0x1f8c3fb872101fe 0x28c2aa86990fe2) (w 0x10443ea8385043a 0x15e0a8801d082a 0x83402b82c715b5 0x1fc43f687e30fee)) (q (w 0x28c2aa86990d2e 0x5441b88385043a 0x104420a807f0faa 0x1a043914057803a) (w 0x1d2a02bc37100ae 0x1963b087b10efe 0x1cec0fb40ff808e 0x15c10f80fe821b))) (q (q (w 0xa540d5873a80af 0x3fe2cf85af0d12 0x16040e9853b1159 0x12fc3a884c10f7e) (w 0x1a643f886970972 0x59e2b381d88263 0x8a02bc21d00ad 0xc0410685c3058a)) (q (w 0x113406685828047 0x2040118313062e 0x74208841502a2 0x1fc41b8868107a6) (w 0x1a8433186350d32 0x1e404340238aaa 0xc0410685e30c02 0xc5c11140cd82a2)))) (q (q (q (w 0x1aac01180cd0626 0x1a7c09887f10fda 0x1a042aa86990d2e 0xdc410e80a307a6) (w 0x105402b807f043e 0x192011c01d0822 0x8c10f8047043a 0x15e0db80f28047)) (q (w 0x19613988431079 0x3fa051c1db0a96 0x267a066c5af0f56 0x163c37140ff87a6) (w 0x1d8429d81db1346 0x3fc10f87b10e96 0x8740a183530046 0x7dc2fb40238e46))) (q (q (w 0xe9c00d814d020e 0x26409181bd15b2 0x1fc0a882330482 0x16fc11c89170bfe) (w 0x105c20a84110e42 0x1a5c3f686a302a2 0x6e2aa86990fe2 0x3fe4eb89650b05)) (q (w 0x1fc4023874b0996 0x7410f801b0247 0x8c14f808100fe 0x6e2aa869906e2) (w 0x159c48b817f0485 0xe9c313845f0ba2 0x21c000807900f6 0x1fc43f685e10c3e))))))) (q (q (q (q (q (q (w 0x1a5c39083010fd2 0x155415382a90d32 0xdc420a84110d02 0x8c00e8151043e) (w 0x87c09140018036 0x155434c800100fe 0x1d2a000c99f0046 0xf4c1f0835305a2)) (q (w 0x50c10f8001079a 0x105c28287068003 0x6c1a987b48037 0x87c00087510ece) (w 0x1c92000c143003a 0x974125801b836a 0x22c0fe81f70a1a 0x1d84371854b03b6))) (q (q (w 0x132c23640798e96 0x610e800080f7 0xcc412a85a90725 0x105c4fe863d141a) (w 0x87c4cf807f0c56 0x8c232801d081e 0x8e10e80470002 0xf5431e830b0661)) (q (w 0x2061e6840f082e 0x2041e68353050d 0x7410f80010046 0x432000c21d0286) (w 0x2f403e401d822a 0x2063f880fe8047 0x1cca043c001007d 0x20434c40bd819a)))) (q (q (q (w 0x2322040c4cb0aaa 0x94436540cd905e 0xa4207fc295052e 0x72439d810d8d96) (w 0x268a07fc0ff038a 0x95c3654123810a 0x1802098c295052e 0x230c378414d9026)) (q (w 0x16f40e281c90b1a 0x724365417b84f2 0x1b920bfc291052e 0x19cc4314181957a) (w 0x3c4118809b0a36 0x163446180c301de 0xa340e281cf0392 0x2794043418384f2))) (q (q (w 0x7660f38582837b 0x3ca0dec1bd133d 0xa044168aed152a 0xa32106c54b014a) (w 0x8c613582238b1a 0x90638187c90dc9 0x7ec19381dd0b19 0x77629b825503ee)) (q (w 0x7ee365858d0529 0x16a40bf82590492 0x16a412a817e8487 0x216c2b688b88493) (w 0x714314858d0f1a 0x97629b8255060e 0xa5c14882690b19 0x5e0218016853f))))) (q (q (q (q (w 0x6a168c2c7074d 0x195a00dc5690a96 0xb42170c5470506 0x94c3ee42d18142) (w 0x440a873f0dde 0x6f41ea83d3079a 0x6e00d824c85c7 0x60a126c5af01fd)) (q (w 0x60e399870104a6 0x9bc12985af0f81 0xf341b881830116 0x93437141838002) (w 0x103c00081830daa 0x25b20c1c2e3037a 0xdc449a83a70136 0xcbc04780011562))) (q (q (w 0x60c1f083df083e 0xb8c0de83c1079a 0x22c0fa418380de 0x9be070839f0dc6) (w 0xf3413783e1050d 0x60e0c182e3037a 0x436a808b0179 0x6f412683e1081e)) (q (w 0x2ac205ec18305c6 0x9340de83cd0002 0x6a05ec183017a 0x1eec29b88d504be) (w 0x1ccc08a807907c2 0xb8c0de840f0002 0x6e05e81db0402 0x92c35b81390e6d)))) (q (q (q (w 0x84404a8735001e 0x109439682710c22 0x76c00086d50116 0xf341f0824d0a96) (w 0x3e00d80bd037a 0x9340008aff0e7d 0xf34207801b001e 0x95c0fd400f837a)) (q (w 0x16bc00dc17f048e 0x1b5c000872700f3 0x6f41e9874b07c2 0x90c3ab4095801e) (w 0x3c0008727012a 0x1b8c55e8732801f 0x6f41e983e10002 0x1db41218728812b))) (q (q (w 0x83438640bd8002 0x2f208ac6390e7e 0x3e007821b012a 0x1bba05ec0890229) (w 0x3c05e86d50486 0x105c0de83d50002 0x1eea007c40f012a 0x25400787330486)) (q (w 0x1e436c400f8002 0x1dd436a40958e52 0x456121876c817b 0x103c0de83cd0d21) (w 0x30c111400f801e 0x6f6455838c8307 0x16620fdc1c91539 0xd0421e420d867a)))))) (q (q (q (q (q (w 0x3aa111c9ed120a 0x18e439f40eb8c22 0x7ec075424b8e52 0x90c3b686ef04e6) (w 0x412589970136 0x7ee3bc83d307aa 0x1bbc228821b0ead 0xf4c4cb809b0486)) (q (w 0x7ec043877907aa 0x26c4cb41fb801e 0xf8410b86e284bf 0xf3440a824d0f76) (w 0x3c0fd80870ef2 0xe8c2cb8744842f 0x1fc43f689290afe 0x220434c869700fe))) (q (q (w 0x5441b88555133e 0x1b5c0bf823307c2 0x90c03c85af0eae 0x3c04382170e96) (w 0x75c011408783f6 0x75e57986e28047 0x1eec2d48259051d 0x3ac0e481d70246)) (q (w 0x97c000873304e6 0x48c10d87608247 0x48e04381fb001e 0x1b9a0ebc0790db9) (w 0x2324262868d0eea 0xb0c16385bf0986 0x5441b882c1058a 0x85c49a83a2842f)))) (q (q (q (w 0x25405e892903ae 0x7ec007800106e2 0x21c042808300fe 0x2204043821b0246) (w 0x25431c84c683af 0x404281d70436 0x75e091808703f6 0x16bc13981c90529)) (q (w 0x3ae12f80eb03f7 0x268c0008095017a 0x86c0eb8123001e 0x3ac08a4095810e) (w 0x25410d80010496 0x3e0918087001e 0x1f44170851d0cf1 0x4dc2ca408782ee))) (q (q (w 0x36c0618230812b 0x97205ec28d0392 0x72413540eb8b6a 0x60a08ac291052e) (w 0x16fc26141238ea6 0x60e1c683870106 0x48409b847f0f8d 0x1ed20ebc4bd0976)) (q (w 0x12e42bd83d3049a 0x24640ee4217897e 0x85c2d887d3079a 0x155434c882f0fe2) (w 0x1d44000873906e2 0x75c4cd41dd801e 0x1d9c000873910e6 0x12fc28481d303aa))))) (q (q (q (q (w 0x155434c8697097a 0x6007837103ba 0xa7c3b481c50ea5 0xf8411f8654801f) (w 0x25ac24a41d392ba 0x14b448541d78946 0x57423941dd8952 0x85e47584f882bb)) (q (w 0x8c646488cd1241 0x3a125c0f70e15 0x4cc00e425d8b6e 0x16b4007401d9336) (w 0x9be20789a684bf 0x7604781db0039 0xe340ee884d119d 0x3c2138c82f0e96))) (q (q (w 0x209c4674287836e 0x20bc3a5838d0b56 0x1f7c4ab864f07a6 0xb8e41f852d06e2) (w 0xc1e3a685c112c5 0x18041ea82710c9d 0xb8a138c37112ee 0x654429840f0136)) (q (w 0xb8e139850d0a26 0x1d14138840d060d 0x128c25484ad0e9e 0x9cc2d682e30b12) (w 0x1d542a2825f0dae 0x7600089e5003a 0x9f212fc4a3153d 0x220a138c1771186)))) (q (q (q (w 0x714138427d813e 0x94c13c828d0392 0x41c30e864e84e3 0x22c20b81f70fbe) (w 0x26c12982710e16 0x255a171c0010f72 0x1c2c04f8417122a 0x1ee41e982e304e2)) (q (w 0x400e876b049a 0x3ec34786cc84e3 0x278432e88bf0002 0x1ee41f0878f054e) (w 0x26bc05c42e38002 0x8cc2c186af0c8a 0x124c0e784cb051a 0xf840a180fb0d9a))) (q (q (w 0x1cea183c2790dda 0x73c146807500b2 0x1661a383550d9a 0x16445a88fb11d9) (w 0xb8c18384cb0072 0x1ee437683e106e2 0x1c2a171c2790002 0x9343dc82e31596)) (q (w 0xdc413886ed07c2 0x9c600e80010ed6 0x2322171c4330cb1 0x1f5a0a6c371029a) (w 0x413882498492 0x6c40d5815e84e3 0xc1e14185a3005a 0x1c3a185c08b1599)))))))) (q (q (q (q (q (q (q (w 0xc1c207802d00b2 0x146c29082770f72 0xa3439d808f1366 0x1bb4564870b04f2) (w 0x9343dc83d30616 0x216c2c6811706e2 0x16600082710f86 0x16404d808f12d9)) (q (w 0x164000824880b3 0x45e04e881e80b3 0x8c432384fd0da5 0x2992118c4cb1192) (w 0x8c2124c4a309da 0x8c615383d306e2 0x1802138c5ad01fd 0x20bc3f6838d0e22))) (q (q (w 0xb14172862f0c5a 0x9c402c430786e2 0x9c60d2814080b3 0x18041728411022d) (w 0xb4416287d90fb6 0x4ac30b411786e2 0x65c0bb412b859e 0x139c094847e85a3)) (q (w 0xc2e26784d08253 0x117c23581591569 0x1d141b8874f0d4a 0x25f20acc8cf0e9a) (w 0x132c0ac83138946 0x1d3400087550e96 0x1d3c1a7811682b3 0xc5e00087550946)))) (q (q (q (w 0x50453284e30bf1 0x5840b281bb034a 0xcc46b8578834b 0x41c0d243278042) (w 0x1aac000875514ae 0x1fb43238633062e 0x1d041b888c90c82 0xf4c193801d00de)) (q (w 0x117450941a580b2 0x2324323867f034a 0x1d141b8815907a6 0x56602c88cf0e9a) (w 0x696287850b03ad 0x56602c81590ead 0xc5e29684a90aad 0x402c875502b2))) (q (q (w 0xc9e4c2838682b3 0x117c19382a10e35 0x12b41b8839f0e9e 0xcbe3a680010eaa) (w 0xc9c43584fd1255 0x1872198c4cb070e 0x13cc0b08687020e 0xbfc17d83470abe)) (q (w 0x299427183310542 0xdc43a684cb065e 0x43aa84ad07a6 0x14fc426850f0a5a) (w 0x1d5401c8b090e96 0x56402c87570002 0xbee13c819482b3 0x29e40ac42ff8dea))))) (q (q (q (q (w 0xcbe00080590eaa 0xc1c31783d50199 0x1d3c352834f11de 0x1d1446785a504be) (w 0x743a0806f06e2 0x43aa81590a56 0x1643a6832f0e96 0x7425683f8803b)) (q (w 0x1640ac80010eaa 0x7425483f8803b 0x1640ac80010eaa 0x16627785a2803b) (w 0x1012037c43b05c5 0xa9c19340cd8786 0x103c20b82fe82b3 0xf941fa830e85c7))) (q (q (w 0x193c41781e285ff 0xa9c1b886010632 0x20c08241e388be 0xe34233830d058e) (w 0x19144c186ab074e 0x1aa435786b10fda 0xf74153861503c6 0x4161b884cb125a)) (q (w 0xe9c18682c702e9 0x1fb443586870c02 0x20c33686750fd2 0x41427e8ab508ce) (w 0xdc4153892d07ba 0x2140c041058996 0x3cc0db85a282eb 0x46415b84728303)))) (q (q (q (w 0x4dc0eb43078956 0x128c256878883af 0xc6631788ee861b 0xa9c1a782c50379) (w 0x18cc08b41bd86e2 0x45e32086470fda 0x16b400085af0f71 0xe160dd84f8865f)) (q (w 0x2ad21c6c33f05ed 0x12a443d43938996 0x1e3c0e78a0a8783 0x3e41a3834f0d9a) (w 0x2b243fa870f0dda 0xdc4052870b082e 0xcc21efc09b07a6 0x5ec37643e5854e))) (q (q (w 0x5ee3eb8233047e 0xf7e00083df0fad 0xfd60e7849f02c9 0x41436687cb0f86) (w 0x8fc07d801112ee 0x1bb405c808510ca 0x741a78abd005a 0x26c1e980010efa)) (q (w 0xd1c271880a820b 0x1f2c25287e50bae 0xe9c22e845f0582 0x248435487ed0ba2) (w 0x7a423443f98996 0xf4c0ec86af1306 0x7942c141d98996 0x21ac33f86b308d2)))))) (q (q (q (q (q (w 0x13f40ec838b0c8e 0x132c19882a107f2 0x740ea83d306e2 0x22720ecc0010f1e) (w 0x12ac18382b712aa 0x26c3eb81d90f86 0x414000878f0072 0xcbc1ef876b0fae)) (q (w 0xb405b432f8002 0x2c1426c432f865e 0x1df41b8834f02de 0x132418343318002) (w 0x71409143078b06 0x8cc11f828d0dda 0xe40ec87c3060e 0x2ec03e83310f1e))) (q (q (w 0x1fb435980ef074e 0x1904435840f0822 0x1fc1c589570c96 0x41b882790166) (w 0x1f600e81d507a6 0x133c3ed861b0601 0x160c3e582210aca 0x20940bd81370afe)) (q (w 0x19043f6877d0402 0x1fc1c5886b0d66 0x1f5c1e981430166 0x8bc3ec412386e2) (w 0x22ac0c1417b869e 0x105420883a1103e 0x16b4197418386e2 0x5342bb846683b3)))) (q (q (q (w 0x1fa422f82a703c6 0x78e1b886010c9e 0x13c2110c00f0dd9 0x17a42cd87130856) (w 0x7ec13188c303be 0xa7c4ef854b04e6 0xa1a0fdc1e1001e 0x19bc2cf82270a8e)) (q (w 0x9e421781c90b1a 0x1672117c17f10a2 0xa160e482851186 0x8401989bb0d99) (w 0x994102812102be 0x151c0b78285052a 0x255c3e5840f0836 0x27c40389770046))) (q (q (w 0x7b4083822f0e16 0x18642e787ed0c66 0xf8432586410c8e 0x277c119808512ba) (w 0x75403c817f0dda 0x7841b881fb0ed6 0x740ec87d70efa 0x29409140238002)) (q (w 0x105c2d382208247 0x48e1b881230e16 0x8861c588310885 0x1fc04e80a10306) (w 0x741b880b300fa 0xd3c1e980010efa 0x27c387407d820a 0x1dac03e870b082e))))) (q (q (q (q (w 0x8c3dc834f0246 0x400e81d90fae 0x277c11780ac8047 0x81c0fd807902fe) (w 0x1e3c0f0839f0f72 0xd5407d886480fb 0x73c12386cd0dda 0x41642881150b1a)) (q (w 0x1d43a981b30529 0xd54366817f039e 0x2b2c38786ed068e 0x4143858417013e) (w 0x1f41e981230ed6 0xdc4011878f0072 0x43eb81d9003a 0x1d62a281d68047))) (q (q (w 0x1f6254852d0b11 0x852082c4a30ac1 0xa9c1c9411582ae 0x11aa091c30d0c0e) (w 0x1d20abcab5124a 0x156203ac25f0a1e 0xc9a0c1c4a90a5a 0x132c04283e11302)) (q (w 0x1e243738233054e 0x1ecc413825d053e 0x2dc289811483af 0x4562a2897d0ab6) (w 0x1b8a103c1e30136 0x2144d04215801e 0xa9c1038215045f 0x103c2f4420788be)))) (q (q (q (w 0x1b7403f83e112ae 0x26c0168abd0172 0x156c3c2850d022a 0x75a10ac545104e) (w 0x85416f820700ea 0x48a0ebc371073e 0x1b9c04283e11302 0x132c0bf80790466)) (q (w 0x48e1b887b312fa 0x29f2103c75302fd 0x132c10386e3010a 0x143c15383130492) (w 0x48e153812304be 0x48e091830d0ac1 0x2dc03f802111e9 0xa9c0ab42158166))) (q (q (w 0xb140f1809b0996 0x55e091845f06e2 0x1fb4207809b0fbd 0x1fc3368abb0166) (w 0xc9c55a8467079a 0x2620f1c45f06e2 0x7b4094841d0216 0x27c2e7887312ae)) (q (w 0x192c32085650ace 0x25741f081d30df6 0x143436e82330342 0x14fc34e807902fe) (w 0xaa40ea845f06e2 0x2794232860d03c6 0x7401181d9104e 0x55c41388290f0a))))))) (q (q (q (q (q (q (w 0x7400081d70246 0x48e0a8802303b2 0x48c0abc3d307c9 0x8fc2e641d786e2) (w 0xa1e1e988b303c7 0x1834143801b0db9 0xa1e2328371104e 0x17a44d881331385)) (q (w 0xa7e289850d1336 0x1b2c4bd89c30329 0xa1a183c1c9038a 0x76400e812303ae) (w 0x3c37241238046 0x1f64327882f12ba 0x1d438187bd082e 0x1f441381690f0e))) (q (q (w 0x1e1a0b4c371073e 0x26c4c441d7904e 0x25f408a86e50c0e 0x1ec40eb817504ba) (w 0x25f43d8411580fa 0x976254856082eb 0x272438141d783ae 0x1b940d0808507c2)) (q (w 0x14fc34e80790a1a 0x12a430387630f62 0x14b438c4115822a 0x740eb811502ea) (w 0x456091802303b2 0x7240e288c3060d 0x5a61cf807502d2 0x103c20b895d0481)))) (q (q (q (w 0xf4c1b8817b022e 0xe144284117869e 0x2b2c32387030d56 0x138c10386e51166) (w 0x15642878a650492 0x1d8c08b86070f7a 0xdc41a7853f02d2 0xb7c1e98151003a)) (q (w 0x76401181150246 0x75c01181d904ba 0x456091802303b2 0x1f3422f8aa1092d) (w 0x1a743e285a10946 0x1e441b881dd12fa 0x2140de4117904e 0x1d43e6800f0dde))) (q (q (w 0x1eec4138791073e 0x3ec1c44075822e 0x73c14286cf081e 0x8cc0f6810702ca) (w 0x4d40bf83d5010a 0x84251825f034a 0xd3c0de89d90f9a 0xa9c03a876d03aa)) (q (w 0x209c3c8853f073e 0x18cc32585cf010a 0x6c37788b30c8e 0x1f141b881170f76) (w 0x7408a853f0306 0x1c72011c02303b2 0x208203ac2cf0596 0x45600080230aea))))) (q (q (q (q (w 0xb9208bc6ab09f5 0x90c0114123868e 0x5a6207832c8047 0x1b2a0bac8270f11) (w 0x6962ce818f831e 0x27b20dec02511b9 0x75e2b4859b0682 0x207a0ecc91109bd)) (q (w 0x62c36541dd8532 0x96c44388390522 0x81e0d884f08317 0x864120c6390ed5) (w 0x2a3c00080230e7a 0x9240d387548493 0x224a0d3ca8f0002 0x20840d34249805e))) (q (q (w 0x110a0d3c5750002 0x87c01f425d8696 0xa16276815a84bf 0x1f3a143c4ed0921) (w 0x69e54781a70002 0x13c2167c18f0521 0x2944a341ab8356 0x34c01e803a8627)) (q (w 0x34e31c8648807b 0x1ddc12c86cb0509 0x5dc3e88286850b 0x13c448242878a8e) (w 0x135c2008584864f 0xc9e0eb8326865f 0x19a2198c4ed0bdd 0x15c2ae438589ca)))) (q (q (q (w 0x23da02bc281014a 0x10ec02d42818112 0x6862d781a080b7 0xaaa197c533065d) (w 0x154408e42998532 0x5be14d816e823b 0xc2a0c5c5a90315 0xa6c03a42ab8972)) (q (w 0x286050812a80eb 0x51a095c4bb0709 0x7642c34147854e 0xc2e502883883b3) (w 0x3ba1c2c60909d1 0x4c17b40c5818a 0x10ac53740138172 0x10ec14180588713))) (q (q (w 0xa0e04286d880b3 0xe4e36e80850e89 0x165429281df050d 0x112a143c1370c22) (w 0x9cc0eb4217842e 0xfe6142881087bf 0xafc45380110729 0x106e29a8810881b)) (q (w 0x196220ec13902ed 0x19aa20fc3e907f6 0x229a228c1370a9e 0xe8a233c4630232) (w 0x10f214dc29b053a 0xe9214ec303060a 0xde4458430586ee 0xe8e308863686ef)))))) (q (q (q (q (q (w 0x1a4a1efc54b07bd 0x9cc14e822307d2 0x15a429a854b065a 0xa7610c803e8447) (w 0xc3a21ec12713a5 0x135c1f88aff0846 0x2441ce424f849e 0xfc61f885b2873b)) (q (w 0x192411183130eed 0x154c1cf803f04aa 0x14d42b481d88447 0x88e111841b07f6) (w 0x34a0ffc25503fd 0x34e01f855304aa 0xc4e2718aa50525 0x16a411180d3059d))) (q (q (w 0xa6c1bb817281a7 0xd341ec844282e7 0x139416582748447 0xb2e184804a8537) (w 0x12da167c0911251 0xab4172409d813a 0xc1bc85b8855b 0x14a417580270ba6)) (q (w 0x34a001c151058a 0xfc41274027873a 0x34c2da80d3004e 0x34e1be83ca804f) (w 0x240a013c243004d 0x179405c424f84d2 0xb9615385c484d3 0x23ca1a6c0a91069)))) (q (q (q (w 0x1be412f439d8152 0x97c479875084bf 0xd3c507425f8152 0x40428980d48797) (w 0x1d9c3d480a907b3 0xfc412f87ce87e3 0x97e3b387a90f8e 0x83a1f8c02f0169)) (q (w 0x9cc53883df040e 0xdec1da441b8b52 0x11b6289810088d7 0x154423d80a90835) (w 0x2a434d441b8ece 0x121441d87e288f7 0x1e6c160812107a6 0x12ec17983b7023a))) (q (q (w 0x4763e980a9097a 0x1d4448f8af30dd1 0x10e4383827302fa 0x2a425f811d081e) (w 0x106c23d87b50fa6 0x4763d4876704be 0x8ba12fc5110769 0x1064224441b854e)) (q (w 0x121626584f488f7 0x124e28a851b1331 0x162a24ac1ad09ed 0x69c3a4449784b2) (w 0x108c2f444b78e8e 0x12f61538a288973 0x1076231841d0931 0x15341da85230931))))) (q (q (q (q (w 0x130619982da897f 0x97a261c24306a5 0xfac069425f8a16 0x1afc01a874481a7) (w 0xbc01486c4898b 0x149c1da44c78172 0x69c3ae44d18a36 0x144c2fe44d98ebe)) (q (w 0x15142d6855b0a1a 0x8942fe44df923a 0xa440c481771186 0x896139827f052a) (w 0x15fc13fc5650555 0x9fa11cc3db0472 0xd04103427f8ace 0x83c290819512f6))) (q (q (w 0x4f2277c2730202 0x1e5c2d6807d092a 0x26c26f87990c9a 0x2a43c984170242) (w 0x1f61ec80a50dfa 0x209c4d881b50279 0x137c2a285ad01aa 0x1f43c083d90412)) (q (w 0xa540aa898a80fb 0x1f43ca85b712fa 0x137c2a2820b0412 0x144c4cd407d87b2) (w 0x77c3ce420b9092 0x16b403e820a87b3 0x24cc4fb83a880fb 0xa9404c420b8fda)))) (q (q (q (w 0x10d4218830e854b 0x1d2401384b6892b 0xb141a7890c804f 0xcfc1a288e0896f) (w 0x16fa1a2c0f30a92 0x10dc1a244f58106 0x10de1198664868b 0x110a27bc6650715)) (q (w 0x16bc56945058832 0x45e26581168a13 0x14561a783d30d09 0x14a615184cf0fc1) (w 0x14ae2d18a69077d 0x15ea29dc4a11239 0x10e41df45578c7e 0xf461e8857e8abf))) (q (q (w 0x14a22b6c4cf0af5 0x16b44f543dd87ba 0x17a429082128a53 0xa422bbc53f04e6) (w 0x167c14a857992e2 0x16262d7829e8b0f 0xc622c7c27911bd 0x12d2172c34f05ca)) (q (w 0xc6624c848f026e 0x11e22cac4ff074d 0x165e1b883871152 0x56627f84fd02b1) (w 0xd7418745a58af6 0x115c2d9845b0846 0x141c47145b18b56 0x141e2e481ed0a02))))))))) (q (q (q (q (q (q (q (q (w 0x16d603b833900e1 0x12da0e3c1c70ea5 0xd2448645b9882e 0x140430a45c1882a) (w 0x17261bd89608b8b 0xe061c081df02ed 0xff61fe83eb061d 0x7b22e6c01115dd)) (q (w 0x19fc2e786b10b8a 0x17162658ab90cee 0x64a2e8c2b50d85 0xc24204419384aa) (w 0xb4c18745d38606 0xcd418e830e8bb3 0xd6c18745e18786 0x97c3a4436186c2))) (q (q (w 0x17be1b0845a8bc7 0x1d444a0801d0e8d 0x9432887408beb 0x12c446783470bfa) (w 0x1d1c28685130e8a 0x250c06a85b108b6 0x16ac2fa872711e2 0x25f42f786bf0a7e)) (q (w 0x166a2f7c7490b56 0x8cc3bd45f59292 0x56443586b30b02 0x160626583711192) (w 0x1d1c023801d0e4d 0xc3c3a485ef07de 0x108c214842b0dea 0x17be2078751085e)))) (q (q (q (w 0x12841b345f79576 0x16640ca833714aa 0x158429f869d0a1a 0x17dc2f78459063a) (w 0x160424385e28bf7 0x14fc34e8af70b32 0x15843a388f10e9a 0x1d141b083c706b6)) (q (w 0xf3422c85fb06c6 0x29e43ab85ef0bee 0x249a0c3c5b7030e 0xe360178359071a) (w 0x1d5a243c9290e89 0x63c0eb4581951e 0x14542be87468bc7 0x60c3a681870e96))) (q (q (w 0x17be2c0853f0b5a 0x143412f8a690b31 0x743a488470ac2 0x17bc20782df0ea2) (w 0x15f43a3853f0b5a 0x103c28a45ef8eaa 0x14bc2cc874d0e8e 0x160429f850d0a5a)) (q (w 0x5640a488088bef 0x132c1a783d314ae 0x16b42fb80d48bf7 0x1c822fbc1870e96) (w 0x120c0bd82a3013a 0x49c35283710b2e 0x2a9c423874f0e92 0xf4c2fd874d0a5a))))) (q (q (q (q (w 0x1d443a189410e8e 0x16041a7872705be 0x6d4244813c8907 0x143429085591336) (w 0x6d62d6853f0bd2 0x8941a089c109e1 0x9cc2d6853f0ab2 0x1d342fd87468bfb)) (q (w 0x6d42fe852d0a5e 0x17dc27184830e82 0x1d2c2c0853f0b5a 0x1d542f78727030e) (w 0x6d60488746830f 0x1e7402684c500ed 0x1afc2cd826d0d96 0x12141a3835509c6))) (q (q (w 0x1aac55c814909f6 0x143435786b11306 0x1b2a026c7270996 0x138c095859b02f2) (w 0x166c0d5828e8907 0x25bc0a4861c8357 0x1d044f981270cf6 0x8cc24181ab04e6)) (q (w 0x24842c185650ace 0x117c24a8311009a 0xf4c503874f15ee 0x144426587270942) (w 0x209c2b087470a1a 0x30429488470e9a 0x1d2c2d6853f0e86 0x1362c087451616)))) (q (q (q (w 0x3e412b877b0d7d 0x27c56587f50dae 0x1b2c13986f50e82 0x29440d540c184f2) (w 0x16742718341028a 0x7439380c10b36 0x1d1c26583d306e2 0x14b429782e30e9a)) (q (w 0x16b429f87510a1a 0x1d2c06a874f0b02 0x1343a487451616 0x158200ec755030e) (w 0x1d1400e804d8942 0x763aa85ad030e 0x15fa060c89f0885 0x1d4c0cb858304fe))) (q (q (w 0x109c22c41278466 0x61e07b86d6828b 0x6ae3b481c704f5 0x1dc20e3c4951005) (w 0x183c37a427b85b6 0x298c35f42e381f2 0x2241a3883301f2 0xd1c41980f70dae)) (q (w 0x1bd4261874b079a 0x178419983b7014e 0x1b405b4311804e 0x1bd435f80a701da) (w 0xd1c41980f701f6 0xf2401385e1079a 0xc7418783ed0dae 0x1b618882ff0e96)))))) (q (q (q (q (q (w 0xc3a076c5511371 0xef217fc3570e2a 0x9e42d1850d0a3e 0x2a6c37a808d0a8e) (w 0xcdc1ab874b0812 0xc741e68347061e 0x1784510874900da 0x13cc57188da8623)) (q (w 0x9e42d184e3036a 0x1bd434f86ab0a8e 0xf1c3a58a9b0aaa 0x1d24188837d07c6) (w 0xf341a383831442 0xc4603687570bc2 0xb5c20183c50769 0x43a4854d05fe))) (q (q (w 0xc742f083110e8e 0x17341fa42ff80da 0x23bc3a683530052 0xb042aa86a10c6a) (w 0x43a4854d076a 0xd9c1f183c50e8e 0xc742f08347061e 0xa92188c2ff0e8a)) (q (w 0x15942b381bf0382 0x132c49084fb09fa 0x1aac34c87f10fd2 0x127c2eb41bf8d3e) (w 0x1d0c0df874d08c6 0xcdc19583470ea2 0x15541ad86bf0666 0x1d5c1e6831106a6)))) (q (q (q (w 0x70617f874500da 0x243c021879d00e1 0xd1c54d86f50a8e 0xce419b874b079a) (w 0xd942e9836b0052 0x178418e82ff0382 0x153423542a580da 0xc2420182a50e92)) (q (w 0x17840e08365148a 0x70617f806d063a 0xc741b4803510dd 0xecc57a42a58612) (w 0xa944c7840685ff 0xa96036831d0bb2 0x71c152845305fd 0xccc2ec83c7078a))) (q (q (w 0x71e0e0831d0bc2 0xc741ab8771061d 0xd6418742a5838e 0x20cc07c86bf0ee2) (w 0x29c37a82a50e96 0xf341a381c7076e 0x1dc20e3c31d0bc2 0xa960e081c70982)) (q (w 0xcdc17fc7f90fd5 0x114c152830f0982 0x7040e3831d0bc2 0x100c1bd87ea854b) (w 0xa941b28a450612 0x71e03681c7063a 0x30c3db898f06d5 0x1bd4093827901e2))))) (q (q (q (q (w 0xc3c54d832b0672 0x1d0c1f983eb0e96 0xc742f083cd068e 0x71c3a480010e8e) (w 0x1d5c2aa86990fe2 0xf1c02b412780da 0x10fc54d84090dea 0x109c1874057879a)) (q (w 0x15c3a5845307c6 0xc742f0834704e6 0x43a381c100da 0x15e09381c70e92) (w 0x1c9c300843702fd 0xbac37a8025013e 0x1afc3a286a504f2 0xc3c1b08357084e))) (q (q (w 0xf341a3845307c6 0x1d240008747063a 0x18d434b87ed038e 0x1b43ab85550d42) (w 0xe62152c1c10e9e 0x6d42d182b50a16 0x1bd413c80f1036e 0xf1c1e483c506ca)) (q (w 0x1d2c20485d31536 0x49c02b8741054a 0xc742f083cd068e 0x1d2400087470382) (w 0xbfa02bc06d038e 0x72036c3370666 0x220427b405780ae 0x6d62a485e2824f)))) (q (q (q (w 0x6920e0c0a7016d 0x1bca0d2c5a90a92 0xa9636b81c781ee 0x6d215ac4c30e95) (w 0xa943a341b58b52 0x103c24a82af065e 0x15a450081a50dea 0x130c3a580270b52)) (q (w 0xa962ba85810eaa 0x8262938209077d 0xa04150882f03a1 0x1b5c0ff838d0d32) (w 0xac07b830f0aaa 0xb8c35f80a70dea 0xdbc3ac83af075a 0x9c1bd874706fe))) (q (q (w 0xae2ba85810eaa 0xebc41983470025 0xf54017802b016e 0xdec3a3898f0dae) (w 0x15d42c08755004e 0x281c187402b856a 0x16043aa80270056 0x1dc401341d18aea)) (q (w 0xa062ba85810eaa 0xb5c2a4849515e9 0x15ac18480270502 0x15d42c0875503a2) (w 0x10040c3844683a3 0x96426e858b079a 0x134c37a86cb081e 0x138c2a48a01120a))))))) (q (q (q (q (q (q (w 0x1a84439866304ea 0xb5c3a785550d2e 0xc0c152874d0582 0x1d54261874b004e) (w 0x134a0c3c5750b02 0x1d540138275881e 0x12ba140c5750b02 0xc7c17a82f70072)) (q (w 0x7fc20083210b16 0xc0c14081c70dae 0xabc3a382a5030e 0x130c3a5802703a2) (w 0x7fe2ba85810eaa 0x9c0ff8a010de9 0x7fe2ba85810eaa 0xac0ff80a71069))) (q (q (w 0x15d42c08755004e 0x1b2c1898a708503 0x10042c584c909ba 0x1bd40e382850dae) (w 0x15341da840f0502 0x155434f86ab03fe 0x9c15787470056 0x16043aa84c30e96)) (q (w 0x16a40e881870aea 0x61e2f289288057 0x15e22c805708ad 0x21da0e3c0911351) (w 0x16bc02b41d18122 0x1c9a0ffc42900af 0x2c2e482818c92 0x2be05480af005a)))) (q (q (q (w 0x2252152c02f0e89 0xeec1dc82c1081e 0x1afc285835101f2 0xdec1528029038e) (w 0x7fc3a542a58042 0xe0c1cf881d054a 0xc3a057c86f015e 0x15bc57a42a587de)) (q (w 0xa961f182a4855f 0x152c2d185210421 0xeec17882da8423 0xcec52142b595d2) (w 0x43a442f185b2 0x1eb217ac7470eaa 0x1a7a17fc79f034e 0x137424b4117822e))) (q (q (w 0xc4e06180f08623 0x119a195c5a907bd 0x5b438f432f893e 0xcce2b784b882db) (w 0x1b21a0c5ad0aed 0x153c20e406d886a 0xd6e16185c086b3 0xf218cc54f0631)) (q (w 0x6a4030403d81ea 0x3c2039c07700e6 0x31c12740f5844e 0x27d2063c5730ea6) (w 0x118c22841a98c22 0x127415b8474849f 0xc5618a856c86cb 0x3121b4c0350935))))) (q (q (q (q (w 0xbbc53440c58866 0x25442b785990ac2 0x116418e806d061e 0x10a42d5853f08ae) (w 0xdc440c860085df 0xb141b8821486ff 0x12b42d087910f5e 0x1f3429787a10a5a)) (q (w 0xad405b42158946 0x128c288850b042a 0x194c3198adc842b 0xdc41bf860100fe) (w 0x26c17787af058a 0x1e442d087cd042a 0x1e8429684ad0946 0x85639f897d0a5e))) (q (q (w 0x1a7215ac2db04bd 0x8940324215842a 0x856023821480cb 0xd8c01a883708b1) (w 0x28bc2ce4035809a 0x1f5a026c40f082e 0xd8e10a82ef8002 0x1d5a09dc2d90275)) (q (w 0x203c06a437f853a 0xdfe1bf82ef0aa6 0x151445281db00c9 0x7b402687fa871b) (w 0x173c3f685590b76 0x192c320809b00ca 0x77c45980850202 0x6ac3ce88c30dde)))) (q (q (q (w 0x8cc0c487fd131a 0xe343ab82950522 0x1cfc1b187bb06e2 0x1db413982ef0a8a) (w 0x13617785ad06fe 0x1bbc2d083d50b2d 0xd3c29f801b0306 0x1f4c08a88270f22)) (q (w 0xd8c3dd804d05de 0xd8c08287cc86c7 0xbbc02687d3022a 0x14f451c81c6809b) (w 0x71e2868a48822b 0xe2c1b9837503b9 0xe743b642ef8722 0x292c3d0804d0f5e))) (q (q (w 0xd8c10e873e86c7 0x208445e43639246 0x1343d783630fae 0x1921b1ca4b0f42) (w 0x156414a87fd07b2 0x9cc2a5852d0306 0x55403243758b5a 0x9cc2a58559052a)) (q (w 0xe3a032c99b0b5a 0x23405c415584b2 0xe3607b883286ff 0x160c13f841904b9) (w 0x1a843f886630afe 0x3e4226425d8d32 0x9bc27c438f86aa 0x1aac35086630886)))))) (q (q (q (q (q (w 0x263c36b426f8d3e 0xeb63a280f7073b 0x17921d7c98f0e89 0x198c221860b07b6) (w 0xb143a3834f0d42 0x15c3a543b38aaa 0x762a9801c80af 0x11743a782c10631)) (q (w 0x52c2348ab905d6 0x13cc27d84e30292 0x1a7c3f486350d56 0xd3c2aa86990d42) (w 0x1d2c32484650e8a 0x743aa814306a6 0xf6c1ce414b8996 0x52c265814913ae))) (q (q (w 0xd4c3a585550d32 0x5260a1801d0eaa 0x52454884c510dd 0x1d1c2aa869f0d56) (w 0x1d540a183530e96 0x52c16f84cb003a 0x3b416b8a528293 0x110c226840f05c6)) (q (w 0x2a444686bf06aa 0xe0c1e982f514c2 0x1d2c324814b0292 0x743aa814306a6) (w 0x52e31c87568293 0x52600e86490292 0x496273812508fd 0xe52171c2c311c9)))) (q (q (q (w 0x253c25e42bb8576 0xb0c44a43198b4a 0x444018439d8692 0x4dc0e4815e8063) (w 0x168a1dcc111005a 0x5dc33c84ed14d6 0x254290852503be 0x4dc2a783b90c22)) (q (w 0xc414340958df2 0xc609b8095094a 0x1c9a04ac4ed0371 0xcca143c0310292) (w 0x136c18743b98b5e 0xba21ddc539057e 0x1caa174c1771186 0xacc44c846f064a))) (q (q (w 0x1d5401382f50a72 0x1d34231849d003a 0xc0c37542b3850e 0xbd423185d705b2) (w 0xef600e8755004e 0xef4245833b0421 0xb6415982870e9a 0x46c1dd42118566)) (q (w 0xcee2b788c305b3 0xdbc431809b0201 0xb641ac82e903be 0x4e419d85390e92) (w 0xbd42a782110932 0x1d34231801d0eaa 0xf0c1cd42d9850e 0xcec2d182d906fa))))) (q (q (q (q (w 0xbd429c8091057e 0x84424c8139003a 0xa1c3a684630a9e 0x3dc49386d685b3) (w 0x1d2c3b9894d0d7e 0xcd41a1842b0dea 0x743aa840f0876 0x46c1e68556866b)) (q (w 0x147c2b188c30736 0x14e415f83350b46 0x1a8433186990fe2 0x24400e87550aaa) (w 0x84424c813905b2 0x118c01387570a9e 0x1d5415982f50e8a 0x4e6143874d003a))) (q (q (w 0x14e423783250819 0x12244cd4211857e 0x149c1be830f0422 0xa1c3a682f508c6) (w 0xe6409c84eb003a 0xbd429c8091057e 0x4e600e82870e9a 0x8461df848d0b45)) (q (w 0x46c10882bd0929 0x113c1d185210a26 0x118c2a781010a32 0xc439381490e9a) (w 0xc613981390152 0x3e407b84c504d1 0x11b208dc417088e 0x1d144b483b30136)))) (q (q (q (w 0xf341e9874710ce 0x9c3ab80310e9e 0x4e600e8755073e 0x110c1a780010235) (w 0x105c00e87550272 0x46e00e875514c2 0x3b209cc3d3071d 0x52613980ed8a32)) (q (w 0x84608d8749081e 0x3dc36b834f075d 0x1d1c1e984470886 0x84408d8749015e) (w 0x742aa87548237 0x198c08d814a8423 0x1bd208dc2110d42 0x244a08dc11b0452))) (q (q (w 0x10ac4ef818909e2 0x1dd402b8291052a 0xc42a582730b5e 0xc608d874b0c72) (w 0x1e408dc1ab0ff9 0x74140414b8b5e 0xb1427441898062 0x180c3118683055a)) (q (w 0x6ae20a84110e42 0x1d1c00e80010ea9 0x7435e87548423 0x7454c875484d3) (w 0xa063a5834b082a 0x18d4058802105c5 0x15541d486a10136 0x179449487450586)))))))) (q (q (q (q (q (q (w 0x62414083d307b6 0x1d541cf80270eae 0x1fb43a58415003a 0x1854156426984d2) (w 0x21c35242818b2a 0x91c04d82810582 0x2f44b6823304ae 0x1fb431a86f504f2)) (q (w 0x1a8420784170fe2 0xd3c4a686990d2e 0x6240c387450aaa 0xf6c2f286d7079a) (w 0xf5c2ee862507a6 0x1d2c1e787510e86 0x1d541cf80270eae 0x170a043c269003a))) (q (q (w 0xf3c1eb8301058e 0xddc3a882690e86 0x1d5c2aa86970fda 0x743aa839f004e) (w 0x21c22080310e82 0x5cc1d440bd8e96 0x155434b87ed017a 0xf5c18080310e82)) (q (w 0xe7c0138757079e 0x1d0c3a8801d0eaa 0x1d2c043844104d2 0x17942438188810f) (w 0x1d5c3a583d307b6 0x743aa839f004e 0x8405a4087810e 0xbd422183a105d6)))) (q (q (q (w 0x741cf8745069e 0x2d604d86630c6a 0x2c43a3807f1001 0x26c05a803907e2) (w 0x1a840c480870e96 0x84205ac699105e 0x6aa05ec189059e 0x11e42ca84e7062a)) (q (w 0xcbc3a786a51266 0x1d0c3a881bf0e9a 0x2d416f818904d2 0x1a643f8800105ea) (w 0x110c31a86970fda 0x1d5c2aa86a10cc6 0xd3c043839f004e 0x5ce3a5801d0eaa))) (q (q (w 0x9bc0cc819b0409 0x160c280856304fe 0x1d3c11985470afe 0x5cc35f80030b1e) (w 0x110c20b86f504f2 0x21cc31a86630d56 0x2d430c87f10fda 0x1a6434b86a10d3e)) (q (w 0x1d0c1a785550d46 0x9c3ab80310e82 0x1d2c00e8755073e 0x6240a1808704d2) (w 0xc05e87448007 0x9e1d6874a8007 0x29c1b7891915bd 0x111c01386f5100a))))) (q (q (q (q (w 0x1a64350882f0cc6 0x1d5c1e982df0312 0x2bc3a3874b0056 0x1d542aa80030e92) (w 0x1cbc3ab402b803a 0x1d143a381890486 0x155435086630056 0xc3a480af0e96)) (q (w 0x1d12015c01d0eaa 0x1d5c1e9898f110a 0x1d1c0c4874b0486 0x1d540018749015e) (w 0x1da018c6d7003a 0x73c006c0b9001a 0xd3c1aa86bf098a 0x20cc0c4874b068e))) (q (q (w 0x1d1c3a5803107aa 0x1d540018749015e 0x70437a4031803a 0x62416f8039004e) (w 0x9e01880030e92 0x21e05382790689 0x1b5c0e780430b69 0x1bd41c780f70d7e)) (q (w 0x1a843318441010e 0x1d2c01580310aaa 0x743aa80030e92 0x23e412e40b58312) (w 0x12c030819704ee 0x3dc35f86d7039e 0x11043a186f5071e 0xac2aa86a10cc6)))) (q (q (q (w 0x9c00e87550e96 0x62401882430eae 0x163c35f4027816a 0x49c36b823301f6) (w 0x29c058807f0112 0x1d1c00e8755004e 0x11040018749015e 0x90c3ab802b0e96)) (q (w 0x62401681890062 0x116c18d83948007 0x43a38091054a 0x108c2158749061e) (w 0x1d542d7805703fe 0xe001843f003a 0xb6a00ec309055d 0x30c3db4027867e))) (q (q (w 0x1cec001402b81ae 0x12e12a80028063 0x151c02bc56f0b39 0x2d61ea87a0815f) (w 0x1e740e6826b0625 0x6140678040817b 0x33e21a89fe8083 0x98206bc3ef0575)) (q (w 0x13fc564417383b6 0x1d741ed891f013e 0x1bf403e86df082e 0x22cc27f88a0830b) (w 0x113432e882f047e 0x9cc53b418787a6 0x1ebc02687a08313 0x6ae218801c8337)))))) (q (q (q (q (q (w 0x5020dfc3d30715 0x143c2164141835a 0x14f4561892e835b 0x1e9c000879883ff) (w 0x91e11f81268423 0xa03ac37900e9 0xf6c36f4097812e 0x43ca425587a6)) (q (w 0x2be21180ae84af 0xed2082c5ad0209 0x976160840f06de 0x1d6a0d6c1ad1195) (w 0xdc41e983e50a76 0x21f43b181a7009a 0x9a41a9876084d3 0x4141a94269820a))) (q (q (w 0xb9412e815684df 0x2bac3b641578a2a 0x1d6c137876102ae 0x1504134875f035a) (w 0x6b643e8763020a 0x6b60d6857d0eb9 0x103c20b82fb0ded 0x6b626f81ac84bb)) (q (w 0x46a0aac27302a9 0x1044182411b8b5a 0x9be3f9858284d3 0x3061e785650181) (w 0x132c1f0815903a5 0x14c414e800282b3 0x6b42a085ad0ab6 0x10840014105820a)))) (q (q (q (w 0x74e0ff8002835b 0xc3a0ffc5290f41 0xc3a140c35d06ae 0x225a143c3f707ce) (w 0xc3a152c4eb086a 0xc3a156c3ed0802 0x5fa157c3e907f6 0xe24143417f8b5a)) (q (w 0xad2143c5ab0b62 0x836286825f041a 0xcdc22a425f8852 0x7457a85990606) (w 0xa6c094803a8567 0x1542f6867d0bce 0xee04f845f00a2 0x1b1401983610c25))) (q (q (w 0x1b2c0bc81910076 0x108c0bf829504ca 0x97c3c182b3081e 0xe4c3ad82a90df6) (w 0x8bc11f83070342 0x14c42c4884b07c2 0x24ec34e82150a1a 0x1e2c3b781050aa6)) (q (w 0x1e436e830d08be 0x14fc2d589410f02 0x25f425684a90f0e 0xdc41e983868077) (w 0x156c29684b080a3 0x7202ac1050ac2 0x94c001401d8a92 0x14fc2db805482ff))))) (q (q (q (q (w 0x16b42bc88508323 0xcf444b421584f2 0x94e2a484350fd6 0xace1a584150885) (w 0x4ba15ac43b05cd 0x22c00141998332 0x9ee184827a8117 0x1b206bc09101ad)) (q (w 0xa036c5090b5e 0x7f4001410f821e 0x916122800283fb 0xa128c2510005) (w 0x7dc00140938126 0x23e047800283ef 0xa15dc5310005 0x14f400142bd8a6e))) (q (q (w 0x76e0ed8002859f 0xa131c1e104c5 0x78408f41ef83de 0x7ce0f98002823f) (w 0xa16cc1e11325 0x242400142e3933a 0xb9e4e2800285cb 0xa17ac9790005)) (q (w 0x26fc00143059366 0x5f60be8002861b 0xa18dc8150005 0x1094001432f8f56) (w 0xcee45e8002866b 0xa130c2610005 0x177c00141f983f2 0xcfe3bf8002867b)))) (w 0xa144c2890005 0x28c00140818102 0x147 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8120885333),(1,1474612),(3,96768366002325),(6,114361021636744),(7,140749770662045),(9,114362699792520),(11,7231862353554629075080),(13,17181253789),(14,1153047963344003287),(17,92915846799445),(19,126457260597391),(21,57430913123625262937940108),(24,12685000756),(26,1153058408905646225),(29,136904298537032),(30,386578382959305066761281567924922548912145),(31,1376296),(32,1207024627612819469),(35,1843241),(37,16980090932),(38,138546787311701),(40,12544348973408069525572),(42,1153058410314924200),(43,1153056759437025470),(44,1126035160665809055),(45,113811198828698),(47,113260906021007),(50,136905573720242),(54,15101255887),(55,1117015316825890936),(57,7674773363057562321032),(58,32040334654438658087157831),(60,15100879005),(61,1603350193599184932),(62,136903426236500),(64,5460799262298680819764),(67,14430101663),(69,10537312308),(71,1220660),(73,14295408692),(74,8523251542751781896334),(75,117110270566452),(76,262470492037476332793191841836),(78,1787976885251530775),(80,3800421137435886804999),(81,1153047960726339636),(85,118209782366367),(87,1153048513301143742),(90,9298113844446847803421),(94,8191151593282797183118),(96,4612122919274396909628),(98,986392782670373014),(99,986391135013683357),(102,8265145769249046364316),(103,1117015317564457080),(105,120410818732189),(106,2040052),(107,15101239501),(110,120958896808090),(117,139103321890985),(118,122060220645559),(122,8191210156572640796814),(127,17181352105),(128,12282380438),(129,14430134455),(130,2040039),(134,17181409452),(135,95119098552372),(138,14295670921),(139,1697925785774063664),(141,1121531559427768477),(142,7181353014),(143,1026915284316102709),(145,1477295581642145860),(146,1612345298024521769),(147,4612231004565539356692),(148,1612345298024587311),(149,33551491928950896100589612),(150,262460819745340580137078677510),(151,262474118076930293647676858374),(152,17181311133),(156,12987070831176964104209),(157,4990047236500344315688311944822952),(160,126456656478375),(162,1153045214564835518),(163,31133566511758590756855849),(164,14899929271),(165,135255031210141),(166,31133566511758590756855830),(167,12282224776),(168,67),(170,1153060609203822765),(171,74356870569256874620395593),(172,37782658488111104241606685),(173,139104194715838),(174,76170886956403917052870792),(179,15237573608719084118071),(180,16980041823),(182,11611021454),(183,262470492369558262365773406226),(185,117110270763172),(186,9445854488501685108808),(187,12483674284),(189,31133418946815949248544841),(190,968378385771446324),(191,12684861492),(192,75566940559948561356415126),(193,1153058410315161769),(194,5050844925644248758731558154305589),(195,37782510914157413711216669),(196,16711606440),(197,16980541597),(199,16980418751),(200,136904298791080),(201,130305819648181),(202,137455665397950),(204,7464189208262703357088674898829318),(205,138552828133500),(208,137455464095903),(210,1139548160047956183),(211,16979255381),(212,1107988324952670374),(213,1153056759973896407),(214,140754200477748),(215,113260906135695),(218,139103590605007),(219,16040902799),(222,12101501001654193168401),(223,12544348973407935283220),(224,14429708424),(227,138000857333908),(232,14765695113),(233,968391030490693684),(235,1153060609338237118),(236,77380587633871626778017980),(237,12282388532),(238,262470492295739760873408970758),(241,12581242467603137863709),(247,103915862663220),(248,9076843046387410583591),(249,134702859329588),(250,117659959279764),(251,103365100077108),(252,1031427681311596596),(253,9445867996552728223797),(254,1098976176620339252),(255,1135044009724444756),(259,131407076245671),(260,74357129229051205103542439),(261,1022615852926659422327654629398),(262,77380329356928899723485384),(263,104465886920854),(264,1035945576267456614),(266,138005421351071),(267,4058720597062371901472),(272,29319919527918515348176916),(273,1585320401457225757),(274,140753126613175),(276,1499295),(278,9076897086833086128283),(279,37782658546659548329320477),(280,4612140935321905438793),(284,7707625167344263710334683779022877),(288,139104864895030),(289,2072745),(290,12685107252),(291,37783396389400897940332564),(292,13490167958),(293,9150296695278269636637),(294,15100977321),(295,70126220964852521781092521),(296,12684992564),(297,1153060607257886927),(298,954848891298914397),(299,1008922872884494423),(302,75567051024171495647273014),(303,77380329356928899924811976),(304,117109935079476),(305,9298010295745312423989),(308,1540284404982276118),(309,12819202207),(311,1589839395187032124),(312,126456052457639),(314,9445872502903282450527),(317,126458535796936),(318,12618009843415648755743),(319,4612240021110173220910),(320,123709689569481),(321,6715317451105015078933),(322,16980435133),(323,136904298799261),(324,14765236276),(332,3689691127900639739910),(333,1612345298226176079),(334,11274739765),(335,1153056210217787561),(338,9445872511700449288399),(341,37782953658532082238308398),(342,139103053660317),(343,139103053717710),(345,1585320401323089999),(346,9224480036175314411670),(349,16712114228),(350,16980549684),(357,554663333667964613441755398280),(359,16443416628),(360,12483657775),(362,1044962122311262409),(364,1026920777309921321),(368,1126026915335233695),(369,12617588788),(370,117112082825268),(371,118211795779636),(372,73752998410183410258919596),(374,255044968012293734397047472136),(375,841831266642862133021270769670),(376,9224480040024276525246),(377,122060220833975),(378,16376021044),(381,137455665397919),(382,127557309112518),(383,1139547059529613432),(384,15053020595190753755202),(386,125906027970612),(387,1126036811476770985),(389,9445872513900344877244),(390,124805576818740),(391,14631420108),(392,1153060607593390253),(393,8191210155471250104462),(394,1711436586065436741),(395,16711983273),(396,37782916823603376103792713),(397,16980344884),(400,1153060606586691772),(403,9445872511700381974702),(405,16980238519),(406,16980361399),(407,123707877130292),(408,1044962122512392367),(409,140752589643959),(410,1646644),(413,140754200223796),(414,14295572532),(415,15369429044),(416,136904097325206),(422,1040449725517078711),(425,1843368),(429,3579060206902842753046),(433,16912916604),(434,9003051565393433403556),(436,117111478722705),(437,123159329702032),(438,1761439),(442,16711983287),(447,14295474312),(448,1107986125325435030),(450,33551602663459632861003820),(454,4464548965584470269981),(455,1585320401322631185),(457,7379508363184359145493),(459,134155184283858),(462,29319919505397218072068104),(469,4612176960270029619269),(475,122060220711062),(476,15101288631),(480,136905708314793),(485,202317320953929),(488,14020088513048997437500),(494,14021056788617746817097),(498,4612140932572992127049),(508,139104597369052),(510,121510330744989),(511,16980287645),(515,1135030266232471708),(525,37782658546659548664864797),(527,9335169515514951745656),(542,108202661339699891323461673),(551,12282282134),(560,77380587624847383616520312),(569,1062977070777794724),(573,106389051208812818512216095),(585,9113547359708362563741),(595,140754200338633),(603,31133418946813199529541654),(607,8781690632659889864870),(609,2072801),(611,9932701712),(614,1603336999258398788),(616,122060220711091),(617,9445872502903752286414),(620,1139528367697477686),(624,544986138151632964),(631,136904634196118),(632,131407076245678),(634,14647097636781151133702),(642,12986944727638283509791),(643,37782326446705681499455508),(644,15101255888),(650,4612140935322375200841),(652,118211661512887),(661,5071211537840366328392321687077014),(686,1126030763625996447),(687,9076766473646993825942),(702,2040021),(707,140754334499006),(709,1153060608667254972),(710,12483698857),(715,31133234447846166000902212),(719,140753462083774),(723,29319919496391666742583325),(728,136904298954953),(729,140752589652175),(730,932341889620869256),(732,31133418915280302805082134),(734,12617965744),(735,218257487446022),(738,37782732347132897147518996),(739,15385147558010427047996),(741,37782658542159797328248864),(743,3547445),(744,134154714497225),(749,3547409),(756,140754267390135),(757,3547421),(760,3547423),(761,3350817),(762,9445859000898815328400),(764,1657385142522028080),(770,13134644787066249322537),(774,1026930674592751688),(776,12819292332),(780,3547447),(782,15385147562959034818596),(784,544989986912116756),(792,3449161),(793,3481929),(794,3514697),(796,2072759),(797,14610298737421724516418),(801,4612231007313512865809),(802,3449173),(812,1117012568181407864),(817,3514721),(818,563016480049487932),(824,1745097),(825,16040198287),(828,8523413684433733386406),(831,3481957),(837,3022969),(839,1482897),(840,15101313244),(842,100617260728470),(846,16712106209),(851,4058720595962860273696),(853,3481969),(854,1098978926540431508),(861,1114133),(869,1564844),(877,15385147560759206117436),(900,140749300818077),(906,1040455223679312073),(907,2150128559605231334346751075393563),(909,8560325195776761823368),(919,12987070831177568526409),(937,12685000861),(952,14698602694),(953,12986944728737324982289),(954,15100993693),(955,16980091054),(974,12483698833),(1004,12618036868861838114889),(1007,1540282755446382614),(1011,1540298698834763798),(1012,3416421),(1014,3383639),(1015,1107986125593895081),(1016,3416445),(1018,29319919527919614859411478),(1021,1540282755446104086),(1023,1153060608667254997),(1032,139104597278908),(1040,17247993976),(1042,100616455315606),(1043,140754200109225),(1045,9445552686847001804840),(1047,3416405),(1056,12987512183940916576288),(1058,139104663568468),(1059,140754200461527),(1060,140754200461495),(1063,150),(1064,17181311135),(1065,104465887019158),(1070,1044947826982305928),(1072,1153060607593439420),(1076,29319845709414273399390228),(1077,3514709),(1078,16980492471),(1079,1745032),(1081,3383655),(1082,127005875388591),(1094,13490110609),(1095,105014636109975),(1096,1286280),(1097,10537320584),(1099,1153060609338491102),(1104,37783433305410893599178784),(1113,12544222866021097578525),(1114,37782916796576829731733536),(1115,1585389670891225161),(1117,1026920778988101686),(1120,309514329740872988338164072470),(1121,16845750444),(1128,8412616117598292582454),(1129,5192923331761572835450359744471250),(1140,1711436584052219964),(1144,2040037),(1152,1108016364915245215),(1154,1153060609338491070),(1155,6715317457704702353462),(1158,29319919505397767626555414),(1167,37783433305411991298629661),(1168,1711436586065633372),(1169,1482921),(1175,1098996520874180756),(1181,16980582646),(1182,12544348966810663755796),(1184,140754200477909),(1189,118210252169382),(1190,544988887534608416),(1191,3121509),(1195,3468402264857574031380),(1198,12544348966810663952413),(1209,9445863491304303337649),(1211,31133234447846165530722324),(1217,3449189),(1219,3481959),(1223,1646749),(1224,1121531009604485161),(1226,9445859000898815402159),(1229,12282380454),(1237,1116992771199508521),(1243,1153058960070656111),(1254,1612349146651205670),(1255,136351656091689),(1257,13208332683068834390054),(1259,15385147566807594008612),(1262,1761463),(1266,1384469),(1278,12818235422),(1280,16980304031),(1283,118211594543305),(1286,139104731513022),(1293,1126030763626258622),(1295,139104597409980),(1299,1135029716073283614),(1300,1603340847884836932),(1306,1108016365452378302),(1309,1004420928631373854),(1310,1004420927825969182),(1312,1657393389127729200),(1318,9297978721614351212598),(1319,32644576221334235246886944),(1323,4612140935321771122724),(1327,4990022465304342295838578149130278),(1328,2891897),(1329,1212561),(1331,131407076196551),(1332,131407277523143),(1334,1585320401457348681),(1338,1286289),(1343,1878069770868981820),(1344,7707625167042179892444456842395668),(1345,16711983329),(1346,14429905044),(1351,2072825),(1355,1585320401322614801),(1361,12618036868861838041110),(1365,1603350193733673028),(1371,12544240884268099248148),(1373,136904298971356),(1379,1585320401456848913),(1380,29319845718422569682706454),(1383,14430150815),(1397,16980582615),(1402,9445859000901500125390),(1411,114362699792580),(1414,136904298971344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570404 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa126c24d0005 0x3ac00140ff81fe 0x7860f0839281d7 0xa0c9c1930005) (w 0x248c001434386d2 0xd5e1b18002868b 0xa0e3c1c70005 0x45400143598d5a)) (q (w 0x5ce0b98002822b 0x3aa001c68f0005 0xd92075c3530436 0x3ac26c435d88c6) (w 0x9341a940eb8c72 0x91e1f0824686c3 0x3ac1b085af03f5 0x86c12640eb86a6))) (q (q (w 0x3ae1a980eb0ebe 0x10ac13985af0289 0xccc06b830e828b 0x1e8c07585af028a) (w 0x2124082829e81af 0x35c3d681890b6e 0x176c03340d78f46 0xa0438a801c80cf)) (q (w 0x11da00ec42908b2 0x149c0f7839b064a 0xb5c58341458572 0x2084142858a83f7) (w 0x223c2d1424d8fae 0xb5427584a5097e 0xed4291851f076e 0x2a0214fc2d70a9a)))) (q (q (q (w 0x13215cca29129e 0x146c0fe404d834e 0x1f3c01141fd8a16 0x3042ea80408047) (w 0x5bc52780690b7e 0x6f407c81c3058e 0x298c05c86cd0042 0x20bc318808300a2)) (q (w 0x197c03f833f0bb6 0x110c11086670cba 0xdc428a834f0f86 0x1341e9877d0f9e) (w 0x8e20b80230e7a 0x10601187750f71 0x1f2c112824f06a5 0x1fb41cf82df0fb2))) (q (q (w 0xdc44ae85af0c82 0x10437680230f72 0x161c2f44041809a 0x16bc020840f04e6) (w 0x10619f80230f72 0xf341f082890dd9 0x1f0c026837107ca 0x1dd40ac86ec80a3)) (q (w 0xdc402087c300a2 0x1dac01187b9009a 0x16a40aa40238002 0x1dac4ee87ac8083) (w 0x102c2d940238046 0x1a42028c3030612 0x1a62148509063a 0x8b41df80a70195))))) (q (q (q (q (w 0xf4c07587a28183 0x117c20d41558706 0xa9c11786e082df 0x1e9c22f803b00f2) (w 0xd4c54787af020a 0x14fc0d689410f26 0x23c43d687a50b6e 0x132c18c40798f5a)) (q (w 0x1eb20d6c79307a6 0x6b43c141bd8b5a 0x1e940de88271282 0x1e8c08287a70782) (w 0x1eba03cc7ad00f2 0x1e63d680791276 0x213a0d6c0fb030d 0x14fc03c40ad815a))) (q (q (w 0xaec06a40798f5a 0x6f603c829d0f5a 0x1e40de81890ebd 0x151408d40798f5a) (w 0x6f610e87308237 0x1e436581f7021e 0x70e10d8078821f 0x70c047410f821e)) (q (w 0x86c018410f821e 0x1e413b810f044b 0x8961128078821f 0x7e43d281170aa9) (w 0x1e8c36483550386 0x16bc0dd81cf0b1a 0x43c1128291051a 0x45e03c82430f5e)))) (q (q (q (w 0x9543c989e5024d 0x1e8c0e1817f067a 0xa5414685af0466 0x1ebc03c8117038a) (w 0x1e40de810f0486 0x71c0fe85f4821f 0xcfc087875e822f 0x1b6411f876c824f)) (q (w 0x70e28b8a34837b 0xbba00fc01f0259 0x2a8c3d6412d89ea 0x135c18741f98f1e) (w 0xf4c20b8220844b 0x15941e8422186e2 0x8be526875c845b 0x2d612a80b50ddd))) (q (q (w 0x1d7a121c9070eb9 0x1012127c75d0002 0x1b8213bc3030612 0x5541ed8793012e) (w 0x18e43d7808f0102 0x1e4087875f01ae 0xcea040c1270f4a 0x59401f40978b5a)) (q (w 0x49e04780b881af 0x1ee4542821d0ec1 0x49c016803f012e 0x16720b2c081011e) (w 0x7f421485af065e 0x59405c8009038e 0x7da0b2c081011e 0x152402b41f782fe)))))) (q (q (q (q (q (w 0xc6c1928a1e80af 0xc7c17b42898096 0xaf414442ef8646 0xc0e10e803e8513) (w 0x1b62045c08b03ed 0xa404586c10c86 0x5f2045c75b0012 0x22c0bec0a904e6)) (q (w 0x5940408303005e 0x87436c408b824e 0x24e04981d283ef 0x62c06681a503b1) (w 0x16a418d85690512 0xd5c15e804b0126 0x59421f80810116 0x150c1e0408b868a))) (q (q (w 0x134453385a28127 0x152419a83050a42 0xcd43c740cd811e 0xa84173879f054e) (w 0x160c35789831556 0x8cc06687c30996 0x1f2c365804b06ae 0x1bb41ed809704a2)) (q (w 0x12c1ab809702fe 0xa2c2c881b8819b 0x4fc0e3805d0bea 0xc401680090052) (w 0x2e404782510d96 0x33421c8435011e 0xca202ec17d0a92 0xd441b588b50992)))) (q (q (q (w 0x1436684070f1e 0xa408a802f0016 0xf6c119843f024e 0x3dc067804b06ae) (w 0x5fc37684390e16 0x148417a4005812e 0x13b400285a30a1a 0x1b2c018854900ba)) (q (w 0x22c040816504a2 0x2e17180b8800b 0xa3a002c005011e 0x1763658177132a) (w 0x1b02040c21d0eb9 0x22e3b086f7071e 0x25e3ca84170df9 0xa52004c0090171))) (q (q (w 0x33600582510d96 0xf6c2c182b30471 0x7bc0f982f4822b 0x3342c6879d022e) (w 0x2c12282510d96 0x1d8419e8302819b 0xd8406685ad0f72 0x7d208bc7b904ae)) (q (w 0x22d2093c005073e 0x10541aa88a104fe 0xc36680fb0fea 0x2cc0cb81510136) (w 0xdc400086ed0062 0xd5c12a80050466 0xe005817f0096 0x1a843f886630229))))) (q (q (q (q (w 0x2043cf40b38d32 0xe1a2803f0006 0xc40cb80b30aa9 0x8cc02583570103) (w 0x7dc0a880050016 0x2c1a2803f02fe 0xb9400a830c8167 0xbd200ac0030a46)) (q (w 0x1f2a09fc2cf03de 0xd0c21e84b50276 0x198c54b86cd098e 0x160c35486b310e6) (w 0x8cc1cf87c30996 0x1bb41ed876b007e 0x4fc0fe81c700b2 0x12c1ab8345002a))) (q (q (w 0xc018800502fe 0x166093800b0166 0x1bc23882e10965 0x16433881450326) (w 0x5409f81c704c2 0xc01882cf068a 0x16b4059800b024e 0x16b40664003819a)) (q (w 0xd840018117002b 0xaec0324003800a 0x143ca80010f72 0x1c2a02cc00303b6) (w 0x2c404d80a51592 0x1bb4002800306e2 0x1e3c017800b02fe 0x543e587c3028e)))) (q (q (q (w 0xd5c02c8255000a 0xc443a817f0096 0xfc00181db0016 0x1e7a00ac003067e) (w 0x142c1ac406580fa 0xc403280150fde 0x5600181db0016 0x8cc0a880810dbd)) (q (w 0x5fc0258357000a 0x16400a80010016 0x240b94005800a 0x28a002c003000a) (w 0xc443a85af01fe 0xc00281db0016 0xbec3824003811e 0x1cbc1108563081e))) (q (q (w 0x8fc082834f0afe 0x1acc417865d07c2 0x2141b8893d10d6 0x5643de40058006) (w 0xc00287b31506 0x1d92002c371020a 0xc08d8009853a 0x16b400286e70036)) (q (w 0x6240044005820a 0x414001800502ea 0xf436c40058b5a 0x1b0437b8283037a) (w 0xd40d08287079a 0x1d9c14d81250b62 0x8642f588730ec2 0x117c30286770cda))))))) (q (q (q (q (q (q (w 0x16b42ba800302a2 0x62416c80050a7e 0x14fc001803f00aa 0x16b406a852d0a1a) (w 0xec41387848013 0xe2a004c5ad0012 0x78436e860d03c6 0xc0c188270036)) (q (w 0x1e1a005c53f0b5a 0xa74084875b06ea 0x78436e823f0a0e 0x1d6a00ac03f0006) (w 0xc00a811b053a 0xdc400483d30016 0xc614e8002802b 0x1d8c2c1894f0c09))) (q (q (w 0xfc1e980311176 0x1400181e70006 0x540c485ad094e 0xdc400483d30016) (w 0x19fc30282d8806b 0x62401a838b0c8e 0x2c01f8015094e 0xdc4001800907a6)) (q (w 0x167a004c0050b5a 0x97437b89fd042a 0x13bc1e5863b013a 0x25dc323809b0d56) (w 0xdc408281510716 0x104420b840f0b5a 0x161c0ca4015882a 0x1c1c0ee40358b5a)))) (q (q (q (w 0x99413c89fd0142 0xa8c00a8083006a 0x103c20b8411082a 0xc1a7817b0b2e) (w 0xf4c004800506e2 0x1f642078034802b 0x21449e86410fda 0xc004800506e2)) (q (w 0x60c00d86e4807b 0x48a025c53f0b5a 0x1d845418b0d11a2 0x274c381405985be) (w 0xa7410182790306 0xd0402c809f007a 0x21cc31987d9081e 0x1904323809b0fda))) (q (q (w 0x2141f0893d12ee 0x14fc2d683710006 0x540048005058a 0x6c0a3803e807b) (w 0xa7202cc6d10e06 0x16404f814d0096 0xa7202cc5ad0006 0x19600186e30036)) (q (w 0x2a0c55d83cd00b1 0x16b401a827900ca 0x12c1538aaa806b 0x1fa40018219007e) (w 0xd420787d90c9e 0xdc40028015007a 0x143418340058012 0xd6082869d0322))))) (q (q (q (q (w 0x1d84371800f0235 0x9cc36c400f8b5a 0x3c01a8131052a 0xb7c00a803d000a) (w 0x209a002c5ad0012 0x247c51e40098b5a 0x83427f86dd081e 0x16b406a800b0036)) (q (w 0xec004878507a6 0x150c0828003053a 0x262a9800500f2 0x42411f80850b89) (w 0x20ac36c84a70ec6 0x213c05487650eb6 0x1e42d680090006 0x260828553000a))) (q (q (w 0x2400d898f00a9 0x1403c85430b5a 0x12c02a40098aa6 0x1e42a181570b5a) (w 0x2416f8553000a 0x1c0c049829c8017 0xd3c0c380f70dee 0x2a4053854302ae)) (q (w 0x1e40058009109e 0x2e0018553000a 0x5b403b833900c1 0x3e014816b039a) (w 0x1ecc371816f0f61 0xc02a825f0036 0x2416f8543020a 0x2c2d688470a5a)))) (q (q (q (w 0x162a9800500f2 0x35401f81891321 0x5040034009800a 0xc1c01682950172) (w 0x16b428689dd00aa 0x13403c854301aa 0x160828553000a 0x16b400288270011)) (q (w 0x1457581fe800b 0x1c2be819a800f 0x264698584800f 0xc2003ca8f000d) (w 0x1403e875d062e 0xd442880ac8017 0xfc413839f0f2a 0xc03e875d0432))) (q (q (w 0x3ec3634015800a 0x8fc42885cb039e 0x6c05a86df030a 0x209c3c08575002a) (w 0x1d740038219007e 0x2c3cb800300fa 0x9bc2244015800a 0x1b7c207823f01ee)) (q (w 0x41400d820d016a 0x1bf442385430aea 0xd3c00a807906da 0x86401f88270f02) (w 0x1f43ae80070996 0x154c00587970006 0x97c3ca4007800a 0x1e42a18847000e)))))) (q (q (q (q (q (w 0xfc0828827002a 0xc03e875d0432 0x162d68553000a 0x1e11f83db0b05) (w 0xfa002c57d0009 0x15a4185400b82c2 0x1524053855e802b 0xa628d82088037)) (q (w 0xa92018c5490355 0x10d414f40358a8e 0xf62b481a48077 0xe72025c4bb0709) (w 0x1b2c02b4055882a 0x2629a800880af 0xfa02cc1c9007d 0x44401f40618396))) (q (q (w 0x1be0e2803e80cb 0xfa03bc1cf007d 0x12ac01f4079893e 0x206252803e80fb) (w 0xfa047c153007d 0xdc01f40338066 0xe601c803e806f 0xfa016c02d007d)) (q (w 0x4d401f40938266 0x28609b803e813b 0xfa051c113007d 0x57c01f40b38232) (w 0xfe0b1803e819b 0x47a06ac1430279 0x50c25740fb8286 0x147c01380c081ff)))) (q (q (q (w 0x3cc077850d0a3a 0x152421c80c50302 0xd2c23d40c1814e 0x2cc15b815c818b) (w 0x446050899a820b 0x21ba089c21b0005 0x1940664117805a 0x46e01680b88233)) (q (w 0x48429089b71399 0x9cc2a5844f0202 0x40e081834c823f 0x24ba091c03910dd) (w 0xe405b4125857e 0x35c138800a824f 0x83c04981768017 0x24e34a861103be))) (q (q (w 0x462007c045001d 0x149c1748059005a 0x44405085130a4a 0x124404082f0808b) (w 0x13b429085250cf2 0x444050816b02e2 0x1161398547008a 0x11a2088c54b0351)) (q (w 0x33208cc4d50216 0x96414b4133820e 0x10c411287fe826b 0x4de0da803d055e) (w 0xc60188069061d 0x13b409dc05902ed 0x16742cf82930ae2 0x15c13c800e827b))))) (q (q (q (q (w 0x1a41878367015e 0x15e214806d0a12 0xc3a018c06d0061 0x1a6034806d04f6) (w 0x1c2036c09b0415 0xfc0c685b5035e 0x186019806101ae 0x2ac2ae8a690051)) (q (w 0x1412014c439104a 0xb3423e40718692 0x2be02c810c8157 0x4362d4813104b6) (w 0xd3c121838d0db1 0x252a09fc7610dee 0x21b413984f10362 0x43409f81418656))) (q (q (w 0x103c295413f9402 0x1c3400786cf0ee6 0x16429080d70052 0xb4049885300ca) (w 0x1db413980a90a32 0x198c2a4813f0f76 0x1d6a014c5550d42 0x86c01487910282)) (q (w 0x147c00d40298006 0x15fa013c181004e 0x120427e862103ce 0x4b416482eb0032) (w 0xf7403884130c76 0x1d841e9834f0e5e 0x21cc34c87f1105e 0x1a8433186350d2e)))) (q (q (q (w 0xb444940198aaa 0x4e435c40658152 0x21412340718dc6 0x24c0078070825b) (w 0x38400c80a900ca 0x474001812d02a2 0x15543508663073e 0x30403286f68033)) (q (w 0xb6c00d407193fa 0x1b643688519010e 0x1b7200dc9fd00e2 0x1b9a038c75b00ca) (w 0x1c400c876500ca 0x44c001812d0036 0x297a00cc0690052 0x2d4090823f116e))) (q (q (w 0x1944a587a10dbe 0x15243ae813f04e6 0x155435086630f2a 0x138c50d401b8f32) (w 0x16403785f91186 0x6a014c28d0376 0xc00c87810436 0x3dc226401980d2)) (q (w 0x1bfc44886e107aa 0x1a84331802d029e 0x43c1834f0aaa 0x43c127401b8032) (w 0x43d1801b00cb 0x3dc36f401b8032 0x1bf404b8891129a 0x1d72038c795029e)))))))) (q (q (q (q (q (q (q (w 0x8403880878436 0xb143ca834f05d6 0x1e4c2aa86a10c6a 0x6400d87810f32) (w 0xe04461806c8037 0x9cc14a805900de 0xb142d780870a96 0x43c080eb0002)) (q (w 0x8442aa869701d6 0x6600180190036 0x41200dc0a50491 0xaa4266402180fa) (w 0x1fc447481be80db 0xfa038c3d3105e 0xc9c2cd806f0362 0xfe2d48569031e))) (q (q (w 0x111c2d48a0704e9 0x22cc07b876d06de 0x1d8412186f7025a 0x198c34c882f0db2) (w 0x7042aa821b0d42 0x19400c898f0072 0xc407540658002 0x19603285af0002)) (q (w 0xb4204bc0010f45 0x48400f80a30222 0x132423f847d08e6 0xdcc18a857b0256) (w 0x8f415084ff0a06 0x1c41c881bf046e 0x1fc441783d30402 0x155434b88730d32)))) (q (q (q (w 0xa6427280aa803f 0x15fc26783ab09fa 0xf4c36d822d0b06 0x1dc14640a38fe2) (w 0x2d64ee80648157 0x66c082807f003d 0x1942a58039007e 0x1e9c3d4809702a2)) (q (w 0x6403e80b50002 0x13fc0f5838a803f 0x2484265861d0b06 0x1fc4417800102aa) (w 0xfc31c819a807f 0x155434c801f0f4a 0x2d404b80650002 0xfe15b871a803f))) (q (q (w 0x7c032c00101d5 0xdc06b401f816a 0x7c001403780ee 0xfa03fc087003f) (w 0xfe03e803913ba 0x224203fc01900fe 0x1b1a04bc0190072 0x22342078a3b158e)) (q (w 0x1d205ac0a901da 0x88c1d483a504d2 0xcb408f840f0136 0x132c00340758b52) (w 0x2d43c980750f42 0x1fc43f688730cc6 0x155434c86970d42 0x25c36f82730f36))))) (q (q (q (q (w 0x1e6400c821b0eba 0x7c3ca807f0f2e 0x4c02882dc80eb 0x52c2d780390062) (w 0x4e1dc82810a96 0x1d4261821b0eba 0x660018019003e 0x1dc401d885d061d)) (q (w 0x7e16b80810072 0x2344117866509c1 0x21a2018c5750ec2 0x1b6412186f701ee) (w 0xd3c0868a010506 0x1463ad88d10eda 0x138c0dd80f70d4d 0xa3c36c82430dee))) (q (q (w 0x28040c7828502b6 0x1441a785a9021a 0x14600c875b0eda 0x1d613980a11295) (w 0x1eea028c01900a2 0x14602887610c72 0x1d8c01881e514ad 0x1a2c01440318eb6)) (q (w 0x4c2014c5910b26 0x13b43a98029015e 0xec405b40298032 0x16404788c30b46) (w 0x2984045407f851a 0xf4c365827900c2 0x1fa030c01900f2 0x1244247809d0ea6)))) (q (q (q (w 0x1e403080290a8e 0x4b436c803108c6 0x1d402880190eb6 0x1d43b040298032) (w 0x1012014c0190052 0xfe400a8431055a 0xd41428533007a 0x86c01440158b52)) (q (w 0x93a014c019003e 0xc60148019008a 0xa40188001021d 0x16bc00f80568003) (w 0xc00c800100ca 0x2844a580448003 0x64043802984e6 0x105c56340018002))) (q (q (w 0x21444b9813c8033 0x151c21782790342 0x400140318b5e 0xb4c19b82fc8003) (w 0xf4269889701fe 0x28f201ac5a90a92 0xf62078a270e5e 0x15a000c21f0001)) (q (w 0xa028c5af003a 0x152401340018002 0x2013c0a701e6 0x492000c21f022e) (w 0x400140578a72 0x1484103859a8003 0x1962030c853041e 0x67c0974065818e)))))) (q (q (q (q (q (w 0x21141bd839680eb 0x9b4148407f8f3e 0x4c42b4805900ba 0x1f5c12d88210a92) (w 0xf3403f83d50dda 0x273a02ec7d70f72 0x17602e807f93ba 0x277404689cf0235)) (q (w 0xf6c37683d30f3e 0x1bb202ec7b900ba 0x45c3cf83e10112 0x17426187d70236) (w 0x176002805d008e 0x1e7a010c0390041 0x1bc14a4087822e 0x15240c78015064e))) (q (q (w 0x21c1c185751042 0x1b2c02c8134802b 0x3dc222840f141a 0x20842a48a010e16) (w 0x1f0c55b882f0cba 0x1740438085002a 0x1ee43c7834f0dda 0x94c15740158aea)) (q (w 0x15a41bd81370012 0x1e7c10c80228013 0x2084500870b0012 0x263c78575002a) (w 0x32200ac02d016d 0xa3424482271202 0x152413c802701de 0x35c06680a7081e)))) (q (q (q (w 0xcc03b870b0e5e 0x1b3407b865d020e 0x6b40c380710a0e 0x17408b879f010a) (w 0x1bb411f878f069e 0x9e3dc80090fae 0xbca02bc09100ad 0x275c4e7865d1082)) (q (w 0x15c3e181090996 0x174567870b01ee 0x1ee43eb834f0dda 0xf40a440578f1e) (w 0x1c407b865d139e 0x15c3cf8085030e 0x243eb823f004e 0x1ee4376878f069e))) (q (q (w 0x21141bd85d08013 0x1dc00640278f3e 0xe41a383550d9a 0x281c12c8860801b) (w 0x283457a86cb04ee 0x4ca01ec5690a92 0x24140f6806f0362 0x162c36582330eee)) (q (w 0xbbc17b831d0622 0x152401c83b10562 0x2140ea8127019e 0x15e33385cf004e) (w 0x1524054827300c1 0x1dac02b844880c3 0xf4207843500c2 0xe0c0068821003e))))) (q (q (q (q (w 0x70438580f7004e 0x1ee4376805d0072 0x273a013c5750012 0x208401a843500c2) (w 0x9e00480270aea 0x7ec18f831d0499 0xa143b886590642 0x9c16b88210076)) (q (w 0x2a013c0090aea 0xfc03e80390166 0x3140ce87168017 0x198c0688a4109e6) (w 0x1acc15485eb0d56 0xae408586b50d62 0x1f0c26585c5000e 0x48c3cf80850016))) (q (q (w 0x340e0870b01ee 0x1df43e7805d0072 0x1bb403f87cb047e 0x7c08189ce8017) (w 0x2401387d70016 0x14403440098f72 0x16bc00e400b8012 0xa42004c0090016)) (q (w 0x1bc02c875304d6 0xb4448400b8e12 0x27744d540098012 0x253c03d40098012) (w 0x260028008801b 0xa4200ec7530519 0x214413c806f0eee 0x2fc0cc401f8b52)))) (q (q (q (w 0x1b2c072820502f2 0x1dac3fd81d704ca 0x17c43f686ab083e 0xfe401485470c32) (w 0xb1c333865b0cc2 0x16e4486844b0f96 0x7c376870b082e 0xbfc3e783ff0b52)) (q (w 0x1eb402687d7108a 0x9e3c7834f0012 0x16a4195828508c1 0x273c0b484b70f96) (w 0x1eb43eb82ff004e 0x1c2a013c78f0012 0x1bb2014c417003e 0xd61ff801f0496))) (q (q (w 0x243eb82ff004e 0x9e3eb82410432 0x243eb867105fd 0x3d41314027804e) (w 0x2c14881b700b2 0x2e13c859f10a2 0xee037809d0129 0x30c01d813b0039)) (q (w 0x1aea00ec27901d2 0x1eb43e58977005a 0x1e7c1e980090f1e 0x6b403b86cc8077) (w 0x22400886ed01ae 0xec03c802d0172 0xd3c3cf82310f86 0x45c00487ad0f1e))))))) (q (q (q (q (q (q (w 0x1f9c2bf4011804e 0x197432d87f10fda 0x16c32c403b94da 0x37406c8753009e) (w 0xb4058403d803a 0xf604680d3007a 0x132c01b807d0f85 0x1acc54b80070d9a)) (q (w 0x141c435865d020e 0xdc404288b300e2 0x1e7c1e980090f5a 0x262003c03910de) (w 0x59c094806d0232 0x123a01bc87308be 0x3f403186730386 0xbe40788347116a))) (q (q (w 0x2042a3801d0be6 0xa8415487cb0602 0xe9c1c382c1006e 0x1abc3f686451306) (w 0x1f0c26585830d52 0x105412480890042 0x1f3c3be840f0822 0x3841e987ad06e2)) (q (w 0x15d400d876b04f2 0x21bc3cf80070dda 0x2401380110072 0x160c15983aa800f) (w 0x1fc42e3865b045a 0x1f7c00dc64f0fda 0x243d682df000e 0xe4437879f07a6)))) (q (q (q (w 0x9f2003c0270022 0x1eb41e9876b0036 0x29fc327401b8012 0x11401f87df0f86) (w 0x1c38584170036 0xe4437879f07a6 0x243d6801105be 0x21bc3cf4007804e)) (q (w 0x864114876a8023 0xdfc3cf401d800e 0xec1ed86ed07a6 0x1eb43c7870b082e) (w 0xf4c3cf81d10012 0x1c2c20b803b079a 0x1eb4013878f003a 0xd7406a401d8012))) (q (q (w 0x83c10981970a26 0x152c05281150f86 0x197435981070212 0x21ac28389cf04f2) (w 0xf6c4598085105e 0x441b8877d0dda 0x28a008c0090f5a 0x2944494021930e)) (q (w 0xbc00882190ed6 0x7a430e80208023 0x255c32786530106 0x243d687cb0fbe) (w 0xd7c032402187a6 0xb54198807302ee 0x3201bc463093a 0x42400b85830542))))) (q (q (q (q (w 0xdc3e180fb0996 0x224021800f0042 0x230437680f90d9a 0xdc41e9801b0b4e) (w 0x105c16f886f0f3e 0xbc38580090f5a 0x1c013801d0022 0x1dac0208092800f)) (q (w 0x26c00f870b013e 0x3602687d7108a 0x213a007c09b0029 0xb2a003c0070136) (w 0x8ac0bb80cb0366 0xcc03b80ab0092 0x81403a80e68023 0x18642f881d704ca))) (q (q (w 0xb1c3e586670a8e 0x1c2c48684b70892 0x7c00680350052 0x1f5c195876b0f9e) (w 0xf343c789cf069e 0x1eb402688451022 0xffc376823b046a 0x1184195876b03aa)) (q (w 0xbfc00382331042 0x372006c7d70012 0x8fc3768233079a 0x19cc1894015800e) (w 0xff401e40178b46 0x1f7c0fc879f0f96 0x1fb400780090f5a 0x103c21d8a6d0cb6)))) (q (q (q (w 0x30c2498015002e 0x1bc02c88c302ee 0x8cc13c828d0156 0x3411f86ed0f1e) (w 0x14c071400f800e 0xd6c33380990be2 0x4436680f90032 0x23406d80df0176)) (q (w 0xf4c1e783d70f3e 0x1e3c3e7877d079a 0x463858417087e 0x1e423181f10409) (w 0x248415587c304ce 0xb0416185470af6 0xe941d487cb09fe 0x1fc43f681f904d2))) (q (q (w 0x199c32e865b0c32 0x75404f801114da 0x1e3c119877d0ed6 0x8fc376823d046e) (w 0x1c2c20b8007001a 0x4600487ad001e 0x1b3404d80f9096d 0xb405588930f96)) (q (w 0x105c0088273008a 0x1e3c119800f0e16 0x1c006823f0dda 0xaa007c0090f5a) (w 0xa3405e806b0112 0x864007401184f2 0x17c29082b4802b 0x294107810101e6)))))) (q (q (q (w 0x4400a876b0a96 0x103c20b870b04f2 0x1bb411980090f5a 0x46003800d047e) (w 0x199c02581a300cd 0x6402a82ed042e 0x94114870b01f2 0x5e3c7834f0f5a)) (q (w 0x6ec00b8a750d99 0x4400a876b0b7a 0x8dc1198009001e 0x3411f86ed047a) (w 0xbfc338800d800e 0x1bb2007c0090fae 0x1c007823f131e 0x10bc0054007801a))) (q (q (w 0x2b4005c5af0062 0x1c3dc84c30012 0x8c005870a801b 0x3410080070f72) (w 0x1eb404381a70f1e 0x114009400b8012 0x2c00680070f72 0x11c004811705fe)) (w 0x400280070f72 0x6 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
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
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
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
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1341,Z2375,Z3517⟩,⟨Z466,(R u127 Z1598 127),(R (R Z2618 u52 52) u59 59),Z3791⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R Z1888 u5 5) 37),(R u57 Z2925 57),Z3972⟩,⟨(R u21 Z1083 21),(R (R Z2112 u73 73) u97 97),(R Z3183 u58 58),Z4103⟩⟩,⟨⟨Z141,(R (R u28 (R Z1419 u12 12) 28) u32 32),Z2409,Z3613⟩,⟨Z532,Z1712,Z2681,Z3863⟩,⟨Z936,(R u101 Z1936 101),(R u121 Z2941 121),Z4006⟩,⟨(R u21 Z1142 21),Z2188,(R u127 Z3262 127),Z4122⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1520,Z2439,Z3707⟩,⟨Z622,Z1765,(R u101 (R u85 Z2736 85) 101),Z3902⟩,⟨(R (R Z988 u67 67) u81 81),(R u101 Z1998 101),(R u121 Z3027 121),Z4034⟩,⟨(R u56 Z1198 56),(R u37 Z2278 37),Z3322,Z4143⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z1546,Z2511,Z3761⟩,⟨Z724,Z1819,(R Z2803 u120 120),Z3951⟩,⟨(R Z1039 u92 92),Z2052,(R (R Z3104 u92 92) u108 108),Z4056⟩,⟨Z1288,Z2348,Z3415,Z1288⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z1381,Z2379,Z3525⟩,⟨(R u76 (R u66 Z496 66) 76),(R u96 Z1641 96),Z2627,Z3828⟩,⟨Z898,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3976⟩,⟨(R u85 Z1104 85),(R Z2139 u44 44),Z3207,Z4107⟩⟩,⟨⟨(R u76 (R u66 Z178 66) 76),(R u85 Z1482 85),(R u127 Z2414 127),Z3645⟩,⟨(R u76 Z548 76),Z1729,Z2688,Z3873⟩,⟨Z954,Z1957,(R u121 Z2945 121),Z4018⟩,⟨(R u85 Z1158 85),(R (R Z2195 u44 44) u59 59),(R u127 (R u96 Z3294 96) 127),Z4127⟩⟩,⟨⟨Z287,(R u96 Z1530 96),(R Z2459 u64 64),Z3713⟩,⟨(R (R Z669 u69 69) u73 73),Z1775,Z2753,Z3908⟩,⟨(R u28 Z1000 28),Z2016,(R u127 (R u121 Z3037 121) 127),Z4040⟩,⟨(R u96 Z1219 96),(R u101 Z2311 101),Z3333,Z4149⟩⟩,⟨⟨Z379,(R u96 Z1580 96),(R (R Z2563 u52 52) u58 58),Z3769⟩,⟨Z761,(R (R Z1842 u44 44) u52 52),(R Z2832 u63 63),Z3955⟩,⟨(R u21 (R Z1059 u5 5) 21),(R Z2061 u120 120),(R u127 (R u121 Z3132 121) 127),Z4060⟩,⟨(R u28 Z1302 28),Z2361,Z3454,(R u28 Z1302 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z69 65) 66),(R Z1389 u92 92),Z2383,Z3569⟩,⟨(R u76 (R u66 Z500 66) 76),(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2642,Z3833⟩,⟨(R u66 Z921 66),Z1905,(R u121 Z2933 121),Z3983⟩,⟨(R u85 Z1110 85),(R (R Z2143 u44 44) u58 58),(R u127 Z3245 127),Z4112⟩⟩,⟨⟨(R u66 Z183 66),Z1496,(R u127 Z2420 127),Z3654⟩,⟨(R (R (R u76 Z612 76) u80 80) u92 92),(R u66 Z1751 66),(R Z2696 u120 120),Z3877⟩,⟨Z962,(R u37 Z1970 37),(R u121 Z2976 121),Z4024⟩,⟨(R u85 Z1168 85),Z2214,Z3302,Z4133⟩⟩,⟨⟨Z305,(R u96 Z1537 96),Z2464,Z3719⟩,⟨Z694,Z1788,(R u56 Z2768 56),Z3940⟩,⟨Z1019,Z2029,(R u121 Z3041 121),Z4044⟩,⟨(R Z1231 u120 120),Z2335,Z3341,Z4157⟩⟩,⟨⟨(R Z400 u80 80),(R u96 Z1585 96),Z2589,Z3778⟩,⟨(R Z774 u80 80),Z1854,(R Z2855 u120 120),Z3961⟩,⟨(R u85 Z1066 85),(R u57 Z2067 57),(R u127 (R u121 Z3144 121) 127),Z4081⟩,⟨Z1320,Z2367,Z3467,Z1320⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u28 Z1396 28),Z2391,Z3579⟩,⟨(R u66 Z505 66),(R u37 (R u1 Z1666 1) 37),Z2646,Z3859⟩,⟨(R u66 Z925 66),(R u37 Z1915 37),(R u121 Z2937 121),Z3997⟩,⟨(R u21 Z1130 21),(R Z2167 u108 108),(R u127 Z3258 127),Z4117⟩⟩,⟨⟨(R u76 Z187 76),Z1510,(R u127 Z2427 127),Z3663⟩,⟨(R (R (R (R u76 Z617 76) u80 80) u92 92) u108 108),Z1755,(R u37 (R u21 Z2710 21) 37),Z3896⟩,⟨Z980,(R u101 Z1988 101),(R u121 Z2980 121),Z4028⟩,⟨Z1180,(R Z2219 u108 108),Z3317,Z4138⟩⟩,⟨⟨Z334,(R u96 Z1541 96),(R (R Z2486 u80 80) u108 108),Z3756⟩,⟨(R Z719 u80 80),(R (R Z1813 u67 67) u97 97),Z2797,Z3945⟩,⟨Z1027,Z2044,(R Z3100 u92 92),Z4051⟩,⟨(R u57 Z1248 57),Z2344,Z3390,(R u57 Z1248 57)⟩⟩,⟨⟨(R u1 Z408 1),(R u127 (R u96 Z1589 96) 127),Z2593,Z3784⟩,⟨Z786,Z1867,(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3967⟩,⟨Z1076,(R u57 Z2080 57),Z3168,Z4089⟩,⟨(R Z1336 u92 92),Z2371,Z3501,(R Z1336 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u28 Z1349 28),Z2376,Z3519⟩,⟨Z469,(R u127 Z1599 127),(R (R Z2619 u52 52) u59 59),Z3824⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1889 101),(R u57 Z2926 57),Z3973⟩,⟨(R u21 Z1084 21),Z2117,(R (R Z3184 u58 58) u64 64),Z4104⟩⟩,⟨⟨Z151,(R u21 Z1456 21),(R u127 Z2411 127),Z3620⟩,⟨(R Z533 u12 12),Z1723,Z2682,Z3864⟩,⟨Z942,(R u101 Z1937 101),(R u121 Z2942 121),Z4011⟩,⟨(R u21 Z1145 21),(R (R Z2191 u44 44) u59 59),(R u127 Z3263 127),Z4124⟩⟩,⟨⟨(R u66 Z284 66),(R Z1521 u32 32),(R (R Z2456 u44 44) u64 64),Z3708⟩,⟨Z647,Z1770,(R u101 (R u85 Z2742 85) 101),Z3904⟩,⟨Z989,(R u101 Z1999 101),(R u121 Z3028 121),Z4036⟩,⟨(R u56 Z1201 56),(R u101 Z2304 101),Z3327,Z4145⟩⟩,⟨⟨Z353,Z1551,(R u121 Z2516 121),Z3762⟩,⟨Z746,Z1822,Z2806,Z3952⟩,⟨(R Z1040 u92 92),Z2055,Z3105,Z4057⟩,⟨Z1296,Z2356,Z3420,Z1296⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z1384,Z2380,Z3564⟩,⟨(R u76 Z497 76),(R u96 Z1647 96),Z2630,Z3829⟩,⟨Z901,(R u101 Z1896 101),(R u121 Z2930 121),Z3978⟩,⟨(R u85 Z1106 85),(R (R Z2140 u44 44) u58 58),Z3208,Z4108⟩⟩,⟨⟨(R u66 Z180 66),(R u85 Z1487 85),(R u127 Z2416 127),Z3651⟩,⟨Z557,(R Z1735 u2 2),Z2689,Z3874⟩,⟨Z956,Z1958,(R u121 Z2973 121),Z4020⟩,⟨(R u85 Z1159 85),(R Z2196 u59 59),(R u127 Z3296 127),Z4128⟩⟩,⟨⟨Z288,Z1532,(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨(R (R Z670 u69 69) u73 73),Z1782,(R u56 Z2764 56),Z3913⟩,⟨(R u28 Z1006 28),(R u56 Z2019 56),(R u127 (R u121 Z3038 121) 127),Z4041⟩,⟨Z1220,Z2325,Z3335,Z4151⟩⟩,⟨⟨Z382,(R u96 Z1582 96),(R (R Z2565 u52 52) u58 58),Z3774⟩,⟨(R Z771 u80 80),(R (R Z1843 u44 44) u52 52),(R u127 Z2849 127),Z3956⟩,⟨(R u85 Z1060 85),(R Z2062 u120 120),(R u121 Z3137 121),Z4062⟩,⟨Z1305,Z2362,Z3458,Z1305⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z70 65) 66),(R Z1390 u92 92),Z2386,Z3570⟩,⟨(R u76 Z501 76),(R u96 (R Z1656 u80 80) 96),Z2643,Z3835⟩,⟨Z922,(R u37 Z1906 37),(R u121 Z2934 121),Z3985⟩,⟨(R u85 Z1111 85),(R Z2164 u108 108),(R u127 Z3246 127),Z4114⟩⟩,⟨⟨(R u76 Z184 76),Z1500,(R u127 Z2424 127),Z3656⟩,⟨(R (R (R (R u76 Z614 76) u80 80) u92 92) u108 108),Z1752,(R Z2698 u120 120),Z3878⟩,⟨Z967,(R u101 Z1985 101),(R u121 Z2977 121),Z4025⟩,⟨(R u85 Z1169 85),Z2216,(R u96 Z3303 96),Z4134⟩⟩,⟨⟨Z308,(R u96 Z1538 96),Z2475,Z3721⟩,⟨Z697,Z1796,Z2770,Z3941⟩,⟨Z1021,(R u56 Z2030 56),Z3052,Z4045⟩,⟨Z1235,Z2341,Z3352,Z4158⟩⟩,⟨⟨(R Z401 u80 80),(R u127 (R u96 Z1586 96) 127),Z2590,Z3780⟩,⟨(R Z775 u80 80),Z1863,(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3963⟩,⟨(R u85 Z1068 85),(R u57 Z2070 57),(R u121 Z3150 121),Z4083⟩,⟨Z1332,Z2368,Z3475,Z1332⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u28 Z1398 28),Z2395,Z3587⟩,⟨Z512,(R u37 (R u1 Z1672 1) 37),Z2675,Z3860⟩,⟨(R u66 Z928 66),(R u101 Z1932 101),(R u121 Z2938 121),Z3999⟩,⟨(R u21 Z1131 21),Z2168,(R u127 Z3259 127),Z4118⟩⟩,⟨⟨Z261,Z1517,(R u127 Z2428 127),Z3665⟩,⟨Z618,(R u66 Z1756 66),(R u37 (R u21 Z2716 21) 37),Z3898⟩,⟨(R (R Z983 u67 67) u81 81),(R u101 Z1995 101),(R u121 Z2981 121),Z4029⟩,⟨Z1182,(R Z2220 u108 108),Z3318,Z4139⟩⟩,⟨⟨Z346,(R u96 Z1542 96),(R (R Z2487 u80 80) u108 108),Z3758⟩,⟨(R Z720 u80 80),(R (R Z1814 u67 67) u97 97),Z2798,Z3947⟩,⟨Z1028,Z2046,(R (R Z3101 u92 92) u108 108),Z4053⟩,⟨(R u121 Z1265 121),Z2345,Z3399,(R u121 Z1265 121)⟩⟩,⟨⟨(R u1 Z414 1),(R u127 Z1592 127),Z2594,Z3786⟩,⟨Z792,(R Z1868 u108 108),(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3969⟩,⟨(R u21 Z1078 21),(R u121 Z2093 121),(R (R Z3179 u58 58) u64 64),Z4092⟩,⟨(R Z1337 u92 92),Z2372,Z3506,(R Z1337 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z1367 u59 59),Z2377,Z3521⟩,⟨Z478,(R u96 Z1634 96),(R Z2620 u59 59),Z3825⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1891 101),(R u57 Z2927 57),Z3974⟩,⟨(R u21 Z1085 21),Z2135,Z3205,Z4105⟩⟩,⟨⟨Z160,(R u85 Z1478 85),Z2412,Z3632⟩,⟨(R u76 Z544 76),Z1724,Z2683,Z3866⟩,⟨Z943,(R u101 Z1939 101),(R u121 Z2943 121),Z4013⟩,⟨(R u85 Z1156 85),(R (R Z2193 u44 44) u59 59),(R u127 Z3291 127),Z4125⟩⟩,⟨⟨(R u66 Z285 66),(R u96 Z1527 96),(R Z2457 u44 44),Z3710⟩,⟨Z648,Z1773,(R u101 (R u85 Z2745 85) 101),Z3906⟩,⟨Z990,(R u101 Z2000 101),(R u121 Z3029 121),Z4038⟩,⟨(R u96 Z1213 96),(R u101 Z2307 101),Z3328,Z4146⟩⟩,⟨⟨Z376,Z1553,Z2541,Z3763⟩,⟨Z747,(R (R Z1839 u44 44) u52 52),(R u56 Z2812 56),Z3953⟩,⟨(R Z1041 u92 92),(R Z2058 u120 120),(R u57 Z3111 57),Z4058⟩,⟨(R u28 Z1299 28),Z2358,Z3424,(R u28 Z1299 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z1387,Z2381,Z3566⟩,⟨(R u76 Z498 76),(R u96 (R (R Z1653 u80 80) u92 92) 96),Z2639,Z3830⟩,⟨(R Z908 u2 2),(R u101 Z1901 101),(R u121 Z2931 121),Z3979⟩,⟨(R u85 Z1108 85),(R (R Z2141 u44 44) u58 58),Z3209,Z4109⟩⟩,⟨⟨(R u76 (R u66 Z181 66) 76),(R u85 Z1490 85),Z2417,Z3652⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1737 u2 2),Z2693,Z3875⟩,⟨Z957,(R u37 Z1959 37),(R u121 Z2974 121),Z4022⟩,⟨(R u85 Z1166 85),Z2209,(R u127 (R u96 Z3297 96) 127),Z4130⟩⟩,⟨⟨Z289,Z1533,(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨Z683,Z1784,(R u56 Z2765 56),Z3915⟩,⟨(R Z1012 u52 52),(R u56 Z2025 56),(R u121 Z3039 121),Z4042⟩,⟨(R u96 Z1222 96),Z2329,Z3337,Z4152⟩⟩,⟨⟨Z386,(R u127 (R u96 Z1583 96) 127),(R (R Z2567 u52 52) u58 58),Z3775⟩,⟨(R Z772 u80 80),(R (R Z1844 u44 44) u52 52),(R u127 Z2850 127),Z3958⟩,⟨(R u85 Z1062 85),(R Z2063 u120 120),(R u121 Z3138 121),Z4063⟩,⟨(R Z1313 u58 58),Z2365,Z3462,(R Z1313 u58 58)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z71 65) 66),(R Z1391 u92 92),Z2387,Z3577⟩,⟨(R u66 Z502 66),(R u96 (R (R Z1657 u80 80) u92 92) 96),Z2644,Z3854⟩,⟨(R u66 Z923 66),(R u37 Z1910 37),(R u121 Z2935 121),Z3993⟩,⟨(R u85 Z1112 85),(R Z2165 u108 108),(R u127 Z3247 127),Z4115⟩⟩,⟨⟨(R u76 Z185 76),Z1506,(R u127 Z2425 127),Z3658⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u66 Z1753 66),(R Z2699 u120 120),Z3879⟩,⟨Z969,(R u101 Z1986 101),(R u121 Z2978 121),Z4026⟩,⟨(R u85 Z1170 85),(R Z2217 u108 108),(R u96 Z3306 96),Z4135⟩⟩,⟨⟨Z309,(R u96 Z1539 96),(R Z2482 u108 108),Z3722⟩,⟨Z716,Z1797,Z2771,Z3943⟩,⟨Z1022,(R u56 Z2031 56),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4047⟩,⟨(R u57 Z1239 57),Z2342,Z3375,Z4159⟩⟩,⟨⟨(R Z404 u80 80),(R u96 Z1587 96),Z2591,Z3782⟩,⟨Z779,(R Z1865 u108 108),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3964⟩,⟨(R u85 Z1073 85),(R u57 Z2074 57),Z3158,Z4085⟩,⟨Z1333,Z2369,Z3496,Z1333⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u28 Z1403 28),Z2400,Z3598⟩,⟨Z528,(R u37 (R u1 Z1677 1) 37),Z2676,Z3861⟩,⟨(R u66 Z929 66),(R u101 Z1933 101),(R u121 Z2939 121),Z4001⟩,⟨(R u21 Z1133 21),(R Z2169 u108 108),(R u127 Z3260 127),Z4119⟩⟩,⟨⟨Z262,Z1518,Z2430,Z3668⟩,⟨Z619,(R u66 Z1757 66),(R u37 (R u21 Z2719 21) 37),Z3900⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z1996 101),(R u121 Z2982 121),Z4031⟩,⟨(R u56 Z1189 56),(R Z2221 u108 108),Z3319,Z4141⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z1543,Z2488,Z3759⟩,⟨(R Z721 u80 80),(R (R Z1817 u67 67) u97 97),Z2799,Z3949⟩,⟨Z1034,Z2048,(R (R Z3102 u92 92) u108 108),Z4054⟩,⟨(R u121 Z1268 121),Z2346,Z3410,(R u121 Z1268 121)⟩⟩,⟨⟨Z429,(R u127 Z1595 127),(R (R Z2615 u52 52) u59 59),Z3787⟩,⟨(R (R Z798 u12 12) u32 32),(R Z1869 u108 108),(R u57 Z2923 57),Z3970⟩,⟨(R u21 Z1080 21),(R u121 Z2096 121),(R (R Z3180 u58 58) u64 64),Z4097⟩,⟨(R Z1338 u92 92),Z2373,Z3509,(R Z1338 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z1378,Z2378,Z3524⟩,⟨(R (R Z480 u2 2) u12 12),(R u96 Z1636 96),Z2626,Z3827⟩,⟨Z883,(R u101 Z1892 101),(R u57 Z2928 57),Z3975⟩,⟨(R u85 Z1103 85),(R (R Z2138 u44 44) u58 58),Z3206,Z4106⟩⟩,⟨⟨(R (R Z162 u2 2) u12 12),(R u85 Z1481 85),Z2413,Z3635⟩,⟨(R u76 Z545 76),Z1726,Z2687,Z3868⟩,⟨Z945,(R u101 Z1941 101),(R u121 Z2944 121),Z4017⟩,⟨(R u85 Z1157 85),(R (R Z2194 u44 44) u59 59),(R u127 Z3293 127),Z4126⟩⟩,⟨⟨(R u66 Z286 66),(R u96 Z1529 96),(R (R Z2458 u44 44) u64 64),Z3712⟩,⟨Z654,Z1774,(R u101 (R u85 Z2746 85) 101),Z3907⟩,⟨Z992,Z2011,(R u127 (R u121 Z3036 121) 127),Z4039⟩,⟨(R u96 Z1216 96),(R u101 Z2310 101),Z3331,Z4148⟩⟩,⟨⟨Z378,Z1570,(R (R Z2562 u52 52) u58 58),Z3764⟩,⟨Z749,(R Z1841 u52 52),(R u56 Z2813 56),Z3954⟩,⟨(R u21 Z1044 21),(R Z2060 u120 120),(R u57 Z3112 57),Z4059⟩,⟨(R u28 Z1300 28),Z2359,Z3452,(R u28 Z1300 28)⟩⟩⟩,⟨⟨⟨(R u66 (R u65 Z67 65) 66),(R Z1388 u92 92),Z2382,Z3568⟩,⟨(R u76 (R u66 Z499 66) 76),(R u96 (R Z1654 u92 92) 96),Z2641,Z3831⟩,⟨Z920,(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u121 Z2932 121),Z3981⟩,⟨(R u85 Z1109 85),(R Z2142 u58 58),Z3210,Z4111⟩⟩,⟨⟨(R u76 (R u66 Z182 66) 76),(R u85 Z1493 85),(R u127 Z2418 127),Z3653⟩,⟨(R u76 Z593 76),Z1749,(R Z2695 u120 120),Z3876⟩,⟨Z959,(R u37 Z1969 37),(R u121 Z2975 121),Z4023⟩,⟨(R u85 Z1167 85),Z2211,(R u127 (R u96 Z3300 96) 127),Z4131⟩⟩,⟨⟨(R u66 Z291 66),Z1536,Z2463,Z3718⟩,⟨Z688,Z1785,(R u56 Z2767 56),Z3916⟩,⟨Z1016,(R u56 Z2028 56),(R u121 Z3040 121),Z4043⟩,⟨(R u96 Z1225 96),Z2332,Z3339,Z4156⟩⟩,⟨⟨Z398,(R u96 Z1584 96),Z2588,Z3776⟩,⟨(R Z773 u80 80),Z1850,(R u127 Z2852 127),Z3959⟩,⟨(R u85 Z1064 85),Z2064,(R u127 (R u121 Z3143 121) 127),Z4079⟩,⟨Z1319,Z2366,Z3463,Z1319⟩⟩⟩,⟨⟨⟨(R u66 Z87 66),(R Z1392 u92 92),Z2389,Z3578⟩,⟨Z504,(R u96 (R (R Z1658 u80 80) u92 92) 96),Z2645,Z3858⟩,⟨Z924,(R u37 Z1911 37),(R u121 Z2936 121),Z3995⟩,⟨Z1129,(R Z2166 u108 108),(R u127 Z3256 127),Z4116⟩⟩,⟨⟨Z186,Z1507,Z2426,Z3661⟩,⟨(R (R (R (R u76 Z616 76) u80 80) u92 92) u108 108),(R u66 Z1754 66),Z2700,Z3881⟩,⟨Z971,(R u101 Z1987 101),(R u121 Z2979 121),Z4027⟩,⟨(R u85 Z1171 85),(R Z2218 u108 108),(R u96 Z3309 96),Z4136⟩⟩,⟨⟨(R Z326 u5 5),(R u96 Z1540 96),(R (R Z2484 u80 80) u108 108),Z3752⟩,⟨(R Z718 u80 80),Z1799,Z2796,Z3944⟩,⟨Z1025,Z2042,(R Z3099 u108 108),Z4048⟩,⟨(R u57 Z1245 57),Z2343,Z3380,Z4165⟩⟩,⟨⟨(R Z405 u80 80),(R u127 (R u96 Z1588 96) 127),Z2592,Z3783⟩,⟨Z781,(R Z1866 u108 108),(R u56 (R Z2882 u52 52) 56),Z3965⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2076 57),Z3166,Z4087⟩,⟨(R Z1335 u92 92),Z2370,Z3500,(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u28 Z1409 28),(R Z2406 u63 63),Z3604⟩,⟨Z531,(R u37 (R u1 Z1678 1) 37),Z2677,Z3862⟩,⟨(R Z931 u81 81),(R u101 Z1934 101),(R u121 Z2940 121),Z4003⟩,⟨(R u21 Z1141 21),Z2170,(R u127 Z3261 127),Z4121⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1519,Z2435,Z3670⟩,⟨Z621,(R u66 Z1758 66),(R u37 (R u21 Z2720 21) 37),Z3901⟩,⟨(R (R Z986 u67 67) u81 81),(R u101 Z1997 101),(R u127 (R u121 Z3026 121) 127),Z4032⟩,⟨(R u56 Z1192 56),Z2222,Z3321,Z4142⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z1544,(R u57 Z2490 57),Z3760⟩,⟨(R Z723 u80 80),Z1818,(R Z2802 u120 120),Z3950⟩,⟨(R Z1036 u92 92),Z2050,(R (R Z3103 u92 92) u108 108),Z4055⟩,⟨(R u121 Z1274 121),Z2347,Z3412,(R u121 Z1274 121)⟩⟩,⟨⟨Z459,(R u127 Z1597 127),(R (R Z2616 u52 52) u59 59),Z3789⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1870 u108 108),(R u57 Z2924 57),Z3971⟩,⟨(R u21 Z1081 21),(R u121 Z2102 121),(R (R Z3181 u58 58) u64 64),Z4099⟩,⟨(R Z1340 u92 92),Z2374,Z3515,(R Z1340 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
