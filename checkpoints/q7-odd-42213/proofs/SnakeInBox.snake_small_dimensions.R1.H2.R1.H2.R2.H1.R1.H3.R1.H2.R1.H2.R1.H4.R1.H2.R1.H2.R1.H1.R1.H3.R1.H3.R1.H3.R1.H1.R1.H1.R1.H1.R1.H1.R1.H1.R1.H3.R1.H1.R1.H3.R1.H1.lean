import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2722851 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 123157516910646) (lf 141838207991812) (lf 141838207991812)) (lf 15369412773) (lf 14027432077) (lf 1974385)) (node (lf 113811198713999) (lf 16040468655) (lf 1531270608053633044) (lf 17249018081)) (node (lf 7822230220957683957892) (lf 105015642841239) (lf 14832853149) (lf 3522871)) (node (lf 51129505521685) (lf 106115557105825) (lf 1892455) (lf 3506545))) (node (node (node (lf 11074117765) (lf 125358553464916) (lf 11074117765) (lf 11074117765)) (lf 127005875364007) (lf 14027448519) (lf 2023651)) (node (lf 82814444134824463330082835) (lf 16174686383) (lf 1540278906820018198) (lf 3293443)) (node (lf 5838659591) (lf 16845889723) (lf 6510338127) (lf 3162443)) (node (lf 6375612439) (lf 55531042021381) (lf 9076870068535266164902) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 126459138850916) (lf 11208302727) (lf 11208302727)) (lf 163831125229612) (lf 6510223437) (lf 2039929)) (node (lf 46732801122323) (lf 3557187603) (lf 136904298930391) (lf 3408153)) (node (lf 10330320810210796666888) (lf 106115557138605) (lf 1585320401323032608) (lf 3195229)) (node (lf 6510092321) (lf 12027736550504854511622) (lf 136905372803303) (lf 116558433779736))) (node (node (lf 84122371432581) (lf 11611185293) (lf 5839167571) (lf 2056379)) (node (lf 99516339626131) (lf 1387141674136010772) (lf 14698569883) (lf 3162411)) (node (lf 972865490711134356) (lf 4228341815) (lf 15436906723) (lf 3359079)) (node (lf 123705863905425) (lf 1477237857751433224) (lf 16175177933) (lf 131951865233436)))) (node (node (node (node (lf 9798992004) (lf 136351656640566) (lf 9798992004) (lf 9798992004)) (lf 1026919682631049348) (lf 15906611405) (lf 13577312604388730732592)) (node (lf 114909770817677) (lf 12819226767) (lf 121510599237781) (lf 17248821441)) (node (lf 30238247673875) (lf 1107989974220161174) (lf 15101305037) (lf 3408193)) (node (lf 85837127663781805736230924) (lf 1153027620231151792) (lf 13208364209916567371814) (lf 3375481))) (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (lf 15637733541) (lf 14966972615) (lf 2056403)) (node (lf 14161191059) (lf 12953460909) (lf 135804653084887) (lf 3449251)) (node (lf 118207768879251) (lf 35738222026805) (lf 123710025162959) (lf 3293515)) (node (lf 10551960982613844508686) (lf 125907840311429) (lf 66527500755045) (lf 105562780467216))) (node (node (node (lf 13356032135) (lf 131956831289446) (lf 13356032135) (lf 13356032135)) (lf 12483674284) (lf 6510223377) (lf 25233924200)) (node (lf 29138736029701) (lf 12550840499) (lf 123709622493337) (lf 3522841)) (node (lf 1261025489527668744) (lf 12953559197) (lf 123709890961569) (lf 3375457)) (node (lf 35736342732817) (lf 127008023044231) (lf 16175145189) (lf 126454038577176))) (node (node (lf 684626317392527492) (lf 15906218125) (lf 5839151123) (lf 16846266589)) (node (lf 99516339658901) (lf 103366241173668) (lf 53332555816989) (lf 3309867)) (node (lf 1946378259) (lf 105565935583406) (lf 13134550210374361710628) (lf 3539303)) (node (lf 1008894837687255184) (lf 1794255) (lf 1080994217999302828) (lf 105565196386356)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (lf 1324087980348203014) (lf 5436465223) (lf 9445818464107209818288)) (node (lf 7674638247921714299016) (lf 1450033) (lf 990910679573217428) (lf 141303419248833)) (node (lf 5838675991) (lf 4228358203) (lf 14832803997) (lf 3547567)) (node (lf 6936696433977169445004) (lf 1153027620096835744) (lf 128108608643271) (lf 3473785))) (node (node (node (lf 2617319431) (lf 131955757547606) (lf 2617319431) (lf 2617319431)) (lf 96768164659336) (lf 14966972559) (lf 1728691)) (node (lf 12013756563) (lf 132504104607917) (lf 8191327264458147414166) (lf 3178761)) (node (lf 118209782145171) (lf 35738221912093) (lf 53332690051153) (lf 3391829)) (node (lf 2214830097) (lf 1630279) (lf 8121032807) (lf 126453501706256))) (node (node (node (lf 1677795335) (lf 1966192) (lf 1677795335) (lf 1677795335)) (lf 7315267629) (lf 123709085573265) (lf 1153058410315186392)) (node (lf 46731190509573) (lf 12550824083) (lf 1008925627905638552) (lf 3490079)) (node (lf 119307817394327) (lf 12684992669) (lf 8302034753247350751392) (lf 3490145)) (node (lf 53330676293649) (lf 4765294601) (lf 1941613) (lf 98966515908636))) (node (node (lf 95118293082253) (lf 4228259887) (lf 14698602707) (lf 17248788669)) (node (lf 117110136316053) (lf 103366241058964) (lf 53332555702301) (lf 3375413)) (node (lf 120407060603027) (lf 1441187619047702576) (lf 130307766132901) (lf 3211631)) (node (lf 55528894341157) (lf 6241787981) (lf 1648379043718479918) (lf 125356405981236)))) (node (node (node (node (lf 9463472261) (lf 136352327729216) (lf 9463472261) (lf 9463472261)) (lf 15503581351) (lf 6375989319) (lf 811059)) (node (lf 1204243) (lf 62126769446929) (lf 1761367) (lf 3195139)) (node (lf 3691175955) (lf 12685107379) (lf 53332690034775) (lf 3408201)) (node (lf 8117414155484147122316) (lf 6778691653) (lf 9076870068535266394310) (lf 3219847))) (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 127555161342088) (lf 6510223439) (lf 16712130743)) (node (lf 29138736029715) (lf 8855301943827497320592) (lf 9076798001593970114710) (lf 3358995)) (node (lf 963870385950048390) (lf 12953559227) (lf 12986944728738600452128) (lf 3408215)) (node (lf 4362346521) (lf 5839052807) (lf 8121098345) (lf 85772107743256))) (node (node (lf 9739988966106397196292) (lf 11879686309) (lf 1080987069898670284) (lf 140754200363224)) (node (lf 83418980840616371454885892) (lf 33538661720085) (lf 6376087635) (lf 3211559)) (node (lf 119307280490633) (lf 4362592315) (lf 9445746396616225063072) (lf 3391845)) (node (lf 106113677893777) (lf 1477224662940811272) (lf 1639370194458083372) (lf 117658213859356))) (node (node (lf 1171471) (lf 7449468967) (lf 51132995625029) (lf 140754267373756)) (node (lf 117110136283269) (lf 1396149973036711958) (lf 123709890978005) (lf 3359031)) (node (lf 119859250954395) (lf 106115691421857) (lf 1062977070778040484) (lf 3342703)) (node (lf 12148121765) (lf 7315628109) (lf 132507191861423) (lf 1474612))))) (node (node (node (node (node (lf 1106053) (lf 125356540198966) (lf 1106053) (lf 1106053)) (lf 15369281669) (lf 14832738501) (lf 62129856946257)) (node (lf 95667176464518) (lf 12819226791) (lf 1531274456545656852) (lf 17249018049)) (node (lf 7822230220957885309060) (lf 105015642742935) (lf 123709890928845) (lf 3277117)) (node (lf 51131384569877) (lf 141300197728417) (lf 57731273252903) (lf 3539313))) (node (node (node (lf 13221601413) (lf 126458065109076) (lf 13221601413) (lf 13221601413)) (lf 127005875298439) (lf 14966989007) (lf 2023635)) (node (lf 10134659219) (lf 106114751783057) (lf 1540282755446259734) (lf 3326211)) (node (lf 5838921751) (lf 12550824091) (lf 6376087639) (lf 3195211)) (node (lf 6375858209) (lf 11953940565911115702276) (lf 9076870067985174806694) (lf 85771570872336))) (node (node (node (lf 13355786375) (lf 131956697071716) (lf 13355786375) (lf 13355786375)) (lf 1433773) (lf 7583965261) (lf 25233924200)) (node (lf 15944596496389) (lf 3959873587) (lf 123709622509721) (lf 3424537)) (node (lf 1261025489527685140) (lf 106115557138589) (lf 123710025212065) (lf 3244381)) (node (lf 18143888220177) (lf 127008023109831) (lf 16175145191) (lf 117657945423896))) (node (node (lf 9731907717) (lf 15906218149) (lf 6107603027) (lf 16846119099)) (node (lf 117108525670547) (lf 103915996995749) (lf 9224371956933029675162) (lf 3195179)) (node (lf 972861642219094152) (lf 4228309039) (lf 1876069) (lf 3408231)) (node (lf 123708011454617) (lf 181425459019852) (lf 16175177901) (lf 136349911810076)))) (node (node (node (node (lf 1089541) (lf 1490998) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 14832738445) (lf 9445818464107210014928)) (node (lf 97317584773257) (lf 16040583343) (lf 119311307415701) (lf 141303956250849)) (node (lf 47830433718291) (lf 1107986125593821334) (lf 15101304989) (lf 3440961)) (node (lf 88521223397525) (lf 1153027620231151776) (lf 13208337187768711561254) (lf 3408249))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 15637733513) (lf 16040714439) (lf 2056371)) (node (lf 10403111059) (lf 11879686289) (lf 119311441649815) (lf 3482023)) (node (lf 100615582834823) (lf 35738222026781) (lf 123160269373646) (lf 3342667)) (node (lf 10551960982613844475918) (lf 125908377182341) (lf 7047274597) (lf 116557896908816))) (node (node (node (lf 7305658333200028598407) (lf 136354877866086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 7583965201) (lf 25233924200)) (node (lf 46730922074117) (lf 12148170899) (lf 136903762026649) (lf 3293467)) (node (lf 88520954929301) (lf 103915996946589) (lf 123709890896033) (lf 3408225)) (node (lf 53330676293661) (lf 117661570228358) (lf 16712016101) (lf 131951596797976))) (node (node (lf 24740957921293) (lf 8707709976289488437388) (lf 14430150867) (lf 16846266557)) (node (lf 117108525703317) (lf 103366241173652) (lf 51133398294557) (lf 3326251)) (node (lf 3959660571) (lf 105015844192430) (lf 13134568226422339960868) (lf 3178861)) (node (lf 1008911880453062808) (lf 14631420108) (lf 1957999) (lf 116560312827956)))) (node (node (node (node (lf 2483200005) (lf 125357211287616) (lf 2483200005) (lf 2483200005)) (lf 1324114368627269638) (lf 6376005711) (lf 9445818464106941382832)) (node (lf 7674638256168252850316) (lf 35737416622097) (lf 972894631594852500) (lf 1157561459784024256)) (node (lf 30238247673863) (lf 4094124083) (lf 14832738461) (lf 3293509)) (node (lf 8117288054694580748428) (lf 1613893) (lf 128108608413863) (lf 3506553))) (node (node (node (lf 4764803079) (lf 136353804124246) (lf 4764803079) (lf 4764803079)) (lf 127555161342116) (lf 16040714383) (lf 1126035161941164210)) (node (lf 7748434236364146507923) (lf 12953460881) (lf 9076798002144061571222) (lf 3211529)) (node (lf 118209782145159) (lf 11658630518499585654812) (lf 53332690051105) (lf 3473749)) (node (lf 4362346525) (lf 5839118407) (lf 66528037642341) (lf 131951059927056))) (node (node (node (lf 1140924421) (lf 2031736) (lf 1140924421) (lf 1140924421)) (lf 4094009381) (lf 132506252353741) (lf 140754200477928)) (node (lf 46732801187861) (lf 837769598330101906) (lf 1117012018962530456) (lf 3522847)) (node (lf 119307280507017) (lf 7084401006900703232156) (lf 9445746397716005191840) (lf 3514795)) (node (lf 88521223381137) (lf 5436399625) (lf 62129722662989) (lf 100066027552796))) (node (node (lf 112710479126669) (lf 3288719375) (lf 14430134419) (lf 15906611389)) (node (lf 99516339626117) (lf 1499191) (lf 51132995575837) (lf 3391797)) (node (lf 120409073868947) (lf 1441187619047702560) (lf 128108474179749) (lf 3244399)) (node (lf 55528894275589) (lf 7315529805) (lf 1648378493358686254) (lf 126455917625396)))) (node (node (node (node (lf 10000343173) (lf 1572928) (lf 10000343173) (lf 10000343173)) (lf 12282290311) (lf 7449862223) (lf 679987)) (node (lf 1543675923) (lf 11216124826914795126800) (lf 52232641372183) (lf 3227907)) (node (lf 5838659603) (lf 12685107355) (lf 6510338139) (lf 3424585)) (node (lf 8117414157133615890572) (lf 5704818693) (lf 9076870068535266394278) (lf 3277179))) (node (node (node (lf 4764917767) (lf 131956428636256) (lf 4764917767) (lf 4764917767)) (lf 127555161325704) (lf 7583965263) (lf 16577781975)) (node (lf 46730922074131) (lf 1466419) (lf 123709622509781) (lf 3178773)) (node (lf 1253401) (lf 103916399665309) (lf 1585320401457348640) (lf 3473751)) (node (lf 6509830169) (lf 6912794631) (lf 132506789404901) (lf 98966247473176))) (node (node (lf 84122371432583) (lf 12685025453) (lf 1008921229322190992) (lf 2056315)) (node (lf 86321931657363) (lf 1387141674136125476) (lf 14967087323) (lf 3227943)) (node (lf 119307817394313) (lf 35738356211759) (lf 1859683) (lf 3457381)) (node (lf 123705863938193) (lf 12101532530699875680264) (lf 16175177957) (lf 123155772080156))) (node (node (lf 3154255887) (lf 7449600047) (lf 51132995510293) (lf 137454792966332)) (node (lf 6641530511650192507012) (lf 1396146124410372118) (lf 15101305051) (lf 3408183)) (node (lf 119859250946194) (lf 106115691323553) (lf 1044961022799544484) (lf 3441009)) (node (lf 11611185285) (lf 14027432133) (lf 131407143362735) (lf 105565330604086))))) (node (node (node (node (node (lf 1204357) (lf 126456051843126) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 15906480325) (lf 13577312605488510992464)) (node (lf 82209907429036952849055752) (lf 11745419407) (lf 117112149942421) (lf 17248952545)) (node (lf 1237015) (lf 855784546461073558) (lf 15101305045) (lf 3350935)) (node (lf 51131384569869) (lf 141300197630113) (lf 61029808136231) (lf 3391859))) (node (node (node (lf 11074183301) (lf 131955623329876) (lf 11074183301) (lf 11074183301)) (lf 1035927981531652230) (lf 16040730831) (lf 2023603)) (node (lf 10403094675) (lf 132504104607919) (lf 119311441748119) (lf 3350935)) (node (lf 47832446984199) (lf 9224227824150620029082) (lf 6376054863) (lf 3244363)) (node (lf 10551816850932691550222) (lf 125908377247941) (lf 1908841) (lf 98965710602256))) (node (node (node (lf 11208417415) (lf 136354743648356) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 62128917192781) (lf 25233924200)) (node (lf 29139004497941) (lf 3691405331) (lf 136903762043033) (lf 3473689)) (node (lf 1261021641035644936) (lf 12953559221) (lf 123710025179297) (lf 3277149)) (node (lf 35736342732825) (lf 118211393151111) (lf 16712016103) (lf 123155503644696))) (node (node (lf 10268778629) (lf 12684992653) (lf 5704933395) (lf 17249034477)) (node (lf 117110136283283) (lf 99517816152213) (lf 1810525) (lf 3244331)) (node (lf 972865490711134344) (lf 106115691405495) (lf 13134568226422340206660) (lf 3457383)) (node (lf 123708011454609) (lf 1695949) (lf 15906676941) (lf 1277980)))) (node (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (lf 56628540203047) (lf 15906480269) (lf 9445818464107210014896)) (node (lf 6493974569610265067656) (lf 16040452239) (lf 121510330671253) (lf 141303956250817)) (node (lf 1677910023) (lf 1107989974220062870) (lf 14832804045) (lf 3506497)) (node (lf 103914654638235) (lf 9445602264933595480224) (lf 13208364209916567142438) (lf 3424633))) (node (node (node (lf 1006706695) (lf 125358687682646) (lf 1006706695) (lf 1006706695)) (lf 15637815461) (lf 13893165199) (lf 1859795)) (node (lf 12013723795) (lf 16174686381) (lf 135804250415255) (lf 3547567)) (node (lf 118207768879239) (lf 35738221977645) (lf 122610177982670) (lf 3359055)) (node (lf 1318945) (lf 116561924366468) (lf 66528037642343) (lf 117657408552976))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 62128917192721) (lf 136905775456473)) (node (lf 46732801155093) (lf 12550856883) (lf 136904298930329) (lf 3391773)) (node (lf 84122774184073) (lf 12685058221) (lf 141302345441441) (lf 3440993)) (node (lf 53328528744465) (lf 126457663250566) (lf 16712081641) (lf 136349643374616))) (node (node (lf 42333143965709) (lf 1433647) (lf 14698586323) (lf 17248919773)) (node (lf 99516071190661) (lf 99517749035156) (lf 53332555767885) (lf 3211569)) (node (lf 6107144219) (lf 1581121) (lf 125909316706469) (lf 3309933)) (node (lf 1008911880453062800) (lf 1679437) (lf 62129856897103) (lf 117659824472116)))) (node (node (node (node (lf 4630683653) (lf 126456722931776) (lf 4630683653) (lf 4630683653)) (lf 12282355879) (lf 7449747535) (lf 9445818463007429755056)) (node (lf 7674638256168252850312) (lf 62126769446959) (lf 990909030104334484) (lf 3162371)) (node (lf 47830433718279) (lf 4094124059) (lf 8265136760400524181660) (lf 3227975)) (node (lf 8117414157133615939732) (lf 5704884293) (lf 127008828350631) (lf 3539321))) (node (node (node (lf 2617368583) (lf 1753174) (lf 2617368583) (lf 2617368583)) (lf 1044931881714614408) (lf 8781650092566125265038) (lf 16712130791)) (node (lf 1220629) (lf 16174817457) (lf 9076770979996205891734) (lf 3293455)) (node (lf 819738705199775878) (lf 11658617006051033448476) (lf 53332689952801) (lf 3490133)) (node (lf 6509830173) (lf 6912860231) (lf 7584161893) (lf 136349106503696))) (node (node (lf 1677795333) (lf 7315234853) (lf 123709085556881) (lf 140754200477912)) (node (lf 46732801122309) (lf 1482805) (lf 1794139) (lf 3178789)) (node (lf 88520954912905) (lf 1564735) (lf 9445746397716005126304) (lf 3539297)) (node (lf 106113677893785) (lf 5436383241) (lf 62129722662957) (lf 105563585773596))) (node (node (lf 918828891648401540) (lf 7449485359) (lf 14698569875) (lf 140754267504860)) (node (lf 117108525670533) (lf 34638307581975) (lf 12839366271999406604316) (lf 3506485)) (node (lf 102265051635858) (lf 1441187619047604256) (lf 130307497435301) (lf 3285391)) (node (lf 1315079681447600132) (lf 6241755205) (lf 132507192058063) (lf 131953475846196)))) (node (node (node (node (lf 11074084997) (lf 117661971955796) (lf 11074084997) (lf 11074084997)) (lf 15503646887) (lf 7449731087) (lf 1666398938913718322)) (node (lf 1812111379) (lf 12953460911) (lf 1540282755446358086) (lf 3252619)) (node (lf 47832446984211) (lf 16845873339) (lf 53332690001999) (lf 3457353)) (node (lf 2214780943) (lf 6778560517) (lf 8781695141208057757862) (lf 3416479))) (node (node (node (lf 4765048839) (lf 136354475212896) (lf 4765048839) (lf 4765048839)) (lf 385069) (lf 5436465169) (lf 16577781943)) (node (lf 29139004465171) (lf 3691421747) (lf 136903762043093) (lf 3277077)) (node (lf 13745439023113) (lf 12685107381) (lf 12986944728738600452128) (lf 3490135)) (node (lf 4362346513) (lf 56630687948871) (lf 136904835916005) (lf 100065759117336))) (node (node (lf 9731907719) (lf 15906250925) (lf 1080978823360118928) (lf 207815952777274)) (node (lf 99516071190675) (lf 1387141674136125460) (lf 16846135515) (lf 3309863)) (node (lf 720660063086346376) (lf 4362592311) (lf 6913040483) (lf 3506533)) (node (lf 123708011454621) (lf 1477237857080344584) (lf 132507057823949) (lf 125354795368476))) (node (node (lf 9961593105863934074886) (lf 11879702695) (lf 1531274456545771588) (lf 140753327849660)) (node (lf 7822122132367603810436) (lf 1396149973036613654) (lf 14832853205) (lf 3473719)) (node (lf 1286173) (lf 141300197744817) (lf 1062975421309026468) (lf 3457393)) (node (lf 15369347237) (lf 14832771277) (lf 131957436039342) (lf 116560447045686))))) (node (node (node (node (node (lf 1204359) (lf 131953610063926) (lf 1204359) (lf 1204359)) (lf 125906229436549) (lf 13758931085) (lf 13577312605488242360368)) (node (lf 97316510998665) (lf 16040452263) (lf 121510599237829) (lf 17248952513)) (node (lf 1677910035) (lf 1107989974220161190) (lf 123709890928797) (lf 3375425)) (node (lf 85837127663781805736280084) (lf 869299194305052832) (lf 13208364209916567371846) (lf 3252619))) (node (node (node (lf 13221666949) (lf 136353669906516) (lf 13221666949) (lf 13221666949)) (lf 11208532105) (lf 14027448463) (lf 2056419)) (node (lf 12013707411) (lf 132503030849681) (lf 122610110881991) (lf 3416479)) (node (lf 100615582834835) (lf 1548349) (lf 123710025195735) (lf 3260747)) (node (lf 10551960982613844508694) (lf 117111747289221) (lf 62129454243941) (lf 100065222246416))) (node (node (node (lf 13355901063) (lf 1867876) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 7584096337) (lf 3080313)) (node (lf 46731190542357) (lf 12282405043) (lf 136904298930389) (lf 3490073)) (node (lf 1261025489527685128) (lf 12953559213) (lf 141302345490593) (lf 3318163)) (node (lf 53328528777241) (lf 127007486173319) (lf 136905372803301) (lf 125354526933016))) (node (node (lf 10268844169) (lf 15906349229) (lf 6107619411) (lf 17249034429)) (node (lf 86321931657349) (lf 103915996881045) (lf 53332555817045) (lf 3260715)) (node (lf 972865490711117960) (lf 106115691372719) (lf 13134568226422340206628) (lf 3506535)) (node (lf 864779649611399312) (lf 1794253) (lf 15906676909) (lf 100067638165556)))) (node (node (node (node (lf 2483101701) (lf 117660629778496) (lf 2483101701) (lf 2483101701)) (lf 56628540137479) (lf 1695823) (lf 8892402629997261095088)) (node (lf 7674566190327676371080) (lf 8781505959783715618958) (lf 990910679573217476) (lf 141303956119745)) (node (lf 3691192343) (lf 9076653868811560468630) (lf 121510330736797) (lf 3522881)) (node (lf 103914654638229) (lf 1153027620231053472) (lf 13208364209366475784230) (lf 3449251))) (node (node (node (lf 1543577607) (lf 126458199326806) (lf 1543577607) (lf 1543577607)) (lf 15637717129) (lf 16040845519) (lf 1859763)) (node (lf 14161207443) (lf 106114751766673) (lf 9076798002144061571270) (lf 3383707)) (node (lf 118209782161559) (lf 35738221977629) (lf 1843297) (lf 3375445)) (node (lf 2214830105) (lf 125358017388676) (lf 7584161895) (lf 123154966773776))) (node (node (node (lf 1140924423) (lf 136355548954736) (lf 1140924423) (lf 1140924423)) (lf 4094042157) (lf 132506252353743) (lf 141303956185305)) (node (lf 29139004465157) (lf 12282388627) (lf 1117015867454570708) (lf 3359007)) (node (lf 88520954929289) (lf 12685058205) (lf 9445746397716005191888) (lf 3473761)) (node (lf 53330676293657) (lf 5436399685) (lf 1117024664621465828) (lf 1245208))) (node (node (lf 86321394720901) (lf 3288719399) (lf 14295916691) (lf 17248919741)) (node (lf 117108257235077) (lf 846776247694688404) (lf 53332555767837) (lf 3326257)) (node (lf 10404369013426366930962) (lf 11806208975238779502624) (lf 130307766132933) (lf 3342701)) (node (lf 1351717) (lf 5436448837) (lf 62129856897071) (lf 123157382692916)))) (node (node (node (node (lf 4630814725) (lf 131954281152576) (lf 4630814725) (lf 4630814725)) (lf 11745419399) (lf 5436465167) (lf 811091)) (node (lf 7674638256168252833928) (lf 62126769446957) (lf 990910679573102740) (lf 3187075)) (node (lf 47832447000599) (lf 12819341499) (lf 1826911) (lf 3375433)) (node (lf 8117414157133615939724) (lf 6778626117) (lf 131407143297191) (lf 3187075))) (node (node (node (lf 4764852231) (lf 125359358771296) (lf 4764852231) (lf 4764852231)) (lf 127554490237064) (lf 1712209) (lf 16712130775)) (node (lf 15944596496403) (lf 16174686353) (lf 9076798002144061472918) (lf 3457297)) (node (lf 963853893275631750) (lf 106115557187765) (lf 1585320401457348688) (lf 3359063)) (node (lf 2214797329) (lf 6912925767) (lf 8121032805) (lf 1179664))) (node (node (lf 1677860873) (lf 7315365933) (lf 132506252353681) (lf 136905708339416)) (node (lf 83417800140907063963435012) (lf 29140480991253) (lf 6376104027) (lf 3309861)) (node (lf 119307817394325) (lf 35738356244535) (lf 9445746397715736690848) (lf 3375461)) (node (lf 123705863938201) (lf 1477237857751449668) (lf 1639371844329504812) (lf 116558702215196))) (node (node (lf 918828892453707908) (lf 4228243495) (lf 1744981) (lf 140754267504828)) (node (lf 117110136348821) (lf 1396149973036711974) (lf 12839352759550854397980) (lf 3522869)) (node (lf 119857237680274) (lf 1441187618913386528) (lf 1062977070778040516) (lf 3309935)) (node (lf 1315106069726666756) (lf 7315497029) (lf 132507192058031) (lf 136351522422836)))) (node (node (node (node (lf 13221568645) (lf 123159530176596) (lf 13221568645) (lf 13221568645)) (lf 15503515783) (lf 100949364644900102929432590) (lf 2056439)) (node (lf 1812127763) (lf 11879702673) (lf 1540282755446358038) (lf 3260675)) (node (lf 3691175943) (lf 12819325083) (lf 6510338135) (lf 3490121)) (node (lf 4228128791) (lf 55531042086981) (lf 9076843046387410583718) (lf 3383707))) (node (node (node (lf 10134560903) (lf 1835104) (lf 10134560903) (lf 10134560903)) (lf 483373) (lf 62128917192783) (lf 16577650871)) (node (lf 46731190509587) (lf 3959857203) (lf 119311441764505) (lf 3375385)) (node (lf 18143619751945) (lf 12685107357) (lf 1585320401457250336) (lf 3539287)) (node (lf 6509830161) (lf 56630687883271) (lf 15638257893) (lf 105563317338136))) (node (node (lf 10268778631) (lf 12684992677) (lf 1728595) (lf 2056411)) (node (lf 117108257235091) (lf 1387137825643986964) (lf 14832853147) (lf 3326247)) (node (lf 7969714099905612644488) (lf 4362592303) (lf 15504023779) (lf 3539301)) (node (lf 106113677861009) (lf 1477237857751449608) (lf 132507057823917) (lf 126454307012636))) (node (node (lf 96216999387271) (lf 12819243183) (lf 1531274456545771540) (lf 17249018097)) (node (lf 7822230220957885309074) (lf 11437260579116744491030) (lf 121510733455517) (lf 3506487)) (node (lf 33537319477269) (lf 141300197744801) (lf 1062977070777794724) (lf 3482023)) (node (lf 12148056197) (lf 15906513101) (lf 131407076245678) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x6cc42ac35d06e5 0x21661db849c90af 0x216e1de851d0939 0xc1618286250619) (w 0xc36361878f0e99 0xbc242ec2c70611 0x127a42fc0f303fe 0x1e743ac486188c2)) (q (w 0x1abc39b84a290c7 0x219e0a388658d7e 0x128a434c40700e9 0x33416e486b8a3e) (w 0x1e7c39b486d857a 0x21c63cf86f890df 0xaf40a182f90d7e 0x7da43ac0cd10e7))) (q (q (w 0x1a5434b88778daa 0x18bc2cd48798002 0x45c0a1487b8c4a 0x176c01383ae90fb) (w 0x197c33a848f0922 0x2940ba487f88da 0xc6c0bd418b8316 0x1afa0c9c1930336)) (q (w 0x220e24f888190de 0x22442c61b093d 0x1244013888781c6 0x18a42484889891e) (w 0xaf417c488b8cea 0x22447c123111b 0x224e06e889181da 0x225623081230941)))) (q (q (q (w 0x12c62588623096d 0x186c19780c505b9 0x21ae088886a896f 0x225e3fa85db0fe1) (w 0x161a44cc61f0ce9 0x1e74366489b8aba 0x227607884908d9b 0x227e39b879f0e5d)) (q (w 0x206a450c79d0e11 0x1e7c3a448a38d06 0x1a9c3a5853c914b 0x22a64518852914f) (w 0x22ae3b2877f0e75 0x1cc2456c6170ad1 0x22c63a588af8f3a 0x1aa6354878d0c8d))) (q (q (w 0x229439b48b38e9a 0x1a9c3a58540914b 0x1d4c3a848b58e62 0x228645086f28ea3) (w 0x1d2a453c8a70e61 0x1e2c32348b78f3a 0x22ee39888b98d4e 0x1c2a45ec4610902)) (q (w 0x22fe1ba86a98d52 0x922460c8710e0d 0x189417548c383f2 0x231e1548248918b) (w 0xaf416f88b90de5 0x232615a83909173 0xb7a465c40d0cf5 0x174433d48cd857a))))) (q (q (q (q (w 0x18dc41a48cf89ca 0x234e31c865691a3 0x19da46ac5db0cf9 0x3c441448d78c56) (w 0x1d1c39448d98ff2 0x236e12083e30dd2 0xc2a46ec6370ca9 0x18e432a48df8436)) (q (w 0x238e16582ea91c3 0x39400448e581ca 0x23a615a838891cf 0x1baa475c3450cf1) (w 0x1e2a375c2410d4a 0x1242476c6f30f3a 0x86c18248ef88d6 0x23ce167830891e3))) (q (q (w 0x19e247ac6190ad1 0x198412448f7869e 0x23ee288849091f3 0x23f627f850f07d5) (w 0x92247fc2c705d5 0x1e74379490184b2 0x24162f0867c9207 0x1dfc39949078a26)) (q (w 0x15a424089098eb6 0x87431e85a09217 0x243e1a782ea921b 0x120a488c2150609) (w 0x1d4c39a4913916a 0x24562a386788e6b 0x1e3248bc5d10cf9 0x246e38589198f1e)))) (q (q (q (w 0x247e1ba891d8c8a 0x1d82490c8af0f15 0x18c418547618f3e 0x197c27149238c46) (w 0x249e284854e924b 0x1202494c5db0c19 0x1ba4120492b8c36 0x24b610f82388dd3)) (q (w 0x17fa497c50b11ed 0x5c427149318856 0x2484321493388ea 0xbe435386fa926b) (w 0x24de46682bd0de6 0x243a49cc63f0615 0x49c004490f858e 0x202c49ec12b1277))) (q (q (w 0x7541a48390927f 0x250e46083729283 0x1be635786f905f5 0x239a444c8fd1111) (w 0x39c0b348e781f2 0x198e331863291fb 0x22224a2c61b05b9 0x222602483cb08d6)) (q (w 0x1d3438dc78f0e35 0x252629f83df128f 0x1b944a5c7870d35 0xd34124494d8002) (w 0x18c43388494929f 0x253a4a8c2ed05e2 0x252c392494f867a 0xbb24a5c3e30002)))))) (q (q (q (q (q (w 0xaf416d49539186 0x255e16382ec92ab 0x18ca4acc5e50af1 0xbaa4adc2d10cc2) (w 0x186417b495d864e 0x258615e82f692bf 0x258e19f83510491 0x1592351c6a50d45)) (q (w 0x1d6423e86a58c2e 0x1cf23acc6a70e62 0x259e37f89658ea6 0x24471c0e111c5) (w 0xb34124496990be 0x25b6079890e92d7 0x11fa4b7c65f0c65 0x194a4b8c4ef01a6))) (q (q (w 0x25d62c989738c6a 0x204a45bc8b70de5 0x22c429d49778732 0x22de45b82dc92f3) (w 0xdca4bdc4610939 0x25f616e88a19142 0x128a4bfc4470a81 0x259c17d498192ce)) (q (w 0x45c15e84a31307 0x1c7e3a9871e930b 0x14fa364c6ad0d91 0xe6423e444d889a) (w 0x262606387d0930f 0x1a6e34e869b0001 0x1a76141827d0711 0x262e16f861b08fd)))) (q (q (q (w 0x198a4c6c4370c25 0xe643f8498f88e2 0x264e1cc88029323 0x2656110896b0611) (w 0xba24cbc0b50905 0x1ab43804999858e 0x266e16580088e03 0x15024cec2190491)) (q (w 0x334466499f8376 0x1ab635686f69343 0x150237bc94d0481 0xe4c2bd494d928e) (w 0x111c1eb49a383de 0x1b963728240934b 0xf8a4d3c21d1015 0xcdc12447258e4a))) (q (q (w 0xd2c19d82489353 0xbac0ff899a8677 0xc744a9434b85e2 0x1dfc3be49538c56) (w 0xf5a4cdc74f0efb 0x16d44a3c541128e 0xf5a4d5c4470732 0x21424d6c3990b6a)) (q (w 0x211c4d589af8cfe 0xec432988a3039e 0x26ce1a587f89363 0x50a4dac0b5019a) (w 0x202c4b189b5021e 0x1b143f2821d0432 0x111c4d6871d0d56 0x228c0e780490762))))) (q (q (q (q (w 0x13bc4ba8847135e 0x1aae2c986351362 0x24124847312b5 0x244a4adc20303fa) (w 0x6643f289b189de 0x9c01186330646 0x9241f583ad08e2 0x179c2f28393136a)) (q (w 0x15ec337866d0cca 0x111c10c895b0af2 0x18d445189af039e 0xf0c2ca85930092) (w 0x244a2cac4770d56 0x1e743604665888e 0x16544b9466d8de6 0x218c38c45958b26))) (q (q (w 0x1cc449582de8d57 0xbaa353c6a70de6 0x97c17546f3804a 0x256e06682de8e63) (w 0x194a4dac67f0ca5 0x199c31949b78d06 0x1c763bf871c9373 0x3344c449bb8d8a)) (q (w 0xb4e05882d29313 0x66a2cac5950f9d 0x179c2bc49bd80de 0x73c0e387d4937f) (w 0x270e45786c09383 0x1a5634b86950001 0x128234bc4ef08fd 0x118408b887d1102)))) (q (q (q (w 0x271e277853a938b 0x11fa4c1c9830941 0x43c17d49c99386 0x1abc39b84a09397) (w 0x269a4e6c47f0e5e 0x3340e789a7938a 0x1e3c36149cf8762 0x50c4e8c70b0d87)) (q (w 0x20d24eac37513a7 0xd7417e49cf939e 0x25a61a7896893af 0x273c3fc80490fca) (w 0x273e3e785951146 0xec44e780c7134d 0x20d43e788a3039e 0x13bc3e945958b2a))) (q (q (w 0x18d42ca8652934f 0x99c1a945958b26 0x276602a8148939f 0x1abe357873710d5) (w 0x20a24edc2bd05f5 0x13f41f545958b2a 0x124c248840313bb 0x277628689dc93bf)) (q (w 0x28c0048027091e 0x12f423584b313be 0x277e02486350786 0x73c22388b70a7d) (w 0x1f94062832f057a 0x20d41e184bd1112 0x222610583b1130a 0x277c45bc51f1069))))))) (q (q (q (q (q (q (w 0x165440588890a2e 0x25d445187f9135e 0xd2a444c21d0f9e 0x239c1a5c219129e) (w 0x16562ca88890092 0x51a444c3ab0af5 0x195a4bac37713a2 0x147c29f4985897a)) (q (w 0x128c452853e93a3 0x27864dd814693bf 0x125a4f1c2bb0611 0x2d424a49e58756) (w 0x11bc167863293cf 0x27ae265865693d3 0x23404a807308b1 0x224c1a549ed83a6))) (q (q (w 0xd2e3fc85950092 0x195a4f7c44713bd 0x164c31a89f1898a 0x18404749f38b2a) (w 0x27de082815c93eb 0x25824fcc67f0c25 0x1cf444a49fb86ba 0xec44fd86ff0ea6)) (q (w 0x27ac41488351016 0x16542c986350416 0x194c451821d0696 0xd2e2c9863513e6) (w 0xb6a2c9c1ad02cd 0x11ac25945959142 0x2286026815c8e7b 0xbfe17f89670941)))) (q (q (q (w 0x164a4f9c1c10a75 0xd044d4459380ca 0x27f626686569353 0x124a4ffc9d306ed) (w 0x1e7c3ab4a0188d6 0x28161e184d09407 0x281e25086170b0d 0x2372504c0a301f9)) (q (w 0x96417448dd8982 0x282e12e86770c56 0x5b60b5816d11b5 0x1952506c9c30281) (w 0x9141b44a0f898e 0x157c2cf4a118486 0x4da509c6350b7a 0x120250ac0050006))) (q (q (w 0x28360d780c7141a 0x12ba46ec68f11b9 0x1bcc4cc4a178a52 0x11cc25a46f3858e) (w 0x2250cc63f0262 0x151425a4a1b8262 0x27240a04a1d8972 0x287e4bb84809393)) (q (w 0xf7c4ddc9bb0281 0x11c024830a9443 0x289621585fc9447 0x166a513c6170b15) (w 0x1e3c3bd4a298abe 0x28ae02081648f1f 0x273623083b71399 0x1592516c7530eb9))))) (q (q (q (q (w 0x174433b4a2f9212 0x1d963bf87649463 0x28ce22785290aad 0xc2a51ac3b10b45) (w 0x1dfc3ad4a37820a 0x59400d81608eb7 0x28ee07482f09473 0xe3a51ec0470b45)) (q (w 0x18ac1754a3f84fa 0x139405a86791483 0x922521c47d0902 0xe441b283670562) (w 0x21bc3c44a458716 0x292632184a3148f 0x291c24f4a4b876e 0x922526c4610c86))) (q (q (w 0x15242594a4f86ca 0x6c00e82f094a3 0x190c490847e94a7 0x29562ed86769243) (w 0x12842b48a030e6d 0x1cde2ae83b70732 0x167a480c27f1201 0xb244804a038086)) (q (w 0x295e1c882eb05e2 0x124a52cca470c85 0x7c2bd4a5b81e2 0x297e1b5838694bb) (w 0xf82530c62f05d1 0x112c1f04a638726 0x299e31782ec94cb 0x1562534c46b14b5)))) (q (q (q (w 0x1a8c0004a6b87fe 0x624035816c8d47 0x12c2035c1b1030e 0x18ec2cf416d8a4e) (w 0x26a20c3c55f0b76 0x88c18541b1854a 0xe3c1b389a894db 0xc5c1b449a98722)) (q (w 0x29c610382ec94df 0xc2a539c287060d 0x29d6163885d0506 0x92253bc44f0c25) (w 0x29e630f866114ea 0x217253dc55d0b11 0x29d45374a7d8c7a 0x1cc41764a6f90ba))) (q (q (w 0x1e363c7878c8e63 0x4e23c7c78b0c85 0x1c3a53fc0050006 0xd54183470f8e22) (w 0x2a0e13e83049503 0x2a161db855d0b15 0x29be1638a6f05d5 0x15a2543c0a90c65)) (q (w 0x50430b86c7145a 0x3f2516c1af141a 0xc1a544c0070006 0x14142484a8b808a) (w 0xd1c19c8248951b 0x2a462af8598951f 0x2a0e1b38a83071d 0x19d2369c7110da5)))))) (q (q (q (q (q (w 0x6c452247118ade 0x189c2be41b19352 0xd1452b838a8afb 0x295e09188049353) (w 0x2172434c02310d1 0xc8c1694a938c72 0xc8e31c865285a7 0x29a24c2c6371309)) (q (w 0x16ac5424a69897e 0x275e09189d6950b 0x2652505c34d1415 0x31c51649958c7a) (w 0x1a863508000945b 0x234cc6990001 0x1ae405040018d3e 0x1a7e37082408143))) (q (q (w 0x90235cc6e30481 0x1c841f142418dce 0x1b8e39183e28dc3 0xf8a373c72707c5) (w 0x1cac1f147218e52 0x107e396841e87c7 0x197230ec7850c39 0x1e7c367465d8f36)) (q (w 0x2863cf80a08d9f 0x187220fc79f083d 0x1dfc35b461d8f3a 0x1b1e3a986c68d6f) (w 0x1a7a368c7530da1 0x1e5c370469f8f2e 0x1c8e3cc87408dc3 0x1ae234cc7990d31)))) (q (q (q (w 0x1e6437146b98f32 0x1b6e3c386da8dc7 0x238ac7870e29 0x1dd412040018eea) (w 0x1b9e3ba86e68483 0x1b2a35ac7470d69 0x1d1c38946cb8e8e 0x1a863a386a08e27)) (q (w 0x1b7a390c7470e41 0x1c1437746df8e0a 0x1c164ca83048ddf 0x292a393c3e710fd) (w 0x16ac39b47298b62 0x1cb630c82de8e57 0x1bda39bc91d06ed 0xbe23a0c2c1057e))) (q (q (w 0x167a3a3c35d0246 0x1dd610e87538c7a 0xd4a3bfc70105f1 0x19d430a8661055a) (w 0x1e162e485db0cfa 0x1e1e2f482670cf1 0x125c3cbc4050c52 0x1e66282888b0922)) (q (w 0xb7215cc27f0571 0xaf43cdc64511da 0x1e7e16582ec8f3b 0x246c1b9487f8402) (w 0x265619787369237 0x1a6a48dc91b0c89 0x127c25184690772 0x2a561cc88469497))))) (q (q (q (q (w 0x1d1a54bc35d1015 0x1fd44038a99857a 0x2a7614c891e9537 0xbb248ec91d10ad) (w 0x2a861638a9f83fe 0x2a8e42385b310a1 0x200a552c5b7108d 0x16dc4104aa78b6e)) (q (w 0x16a42d988489553 0x2aae10d80088b67 0x1e1c33a4aad9246 0x2abe227854e8f0f) (w 0x2ac624784050f0d 0x282559c5b70fe1 0x1822050c2c102d2 0x16e422586430f1a))) (q (q (w 0xa8c1578a4e82d3 0xe3a3c6c3910716 0x2a3c1518a4f86ce 0xe4c24a478d8f1a) (w 0x2ade0e7897e956b 0x23255cc1050969 0xba255dc27f0512 0x118c4a54abd804a)) (q (w 0x31c2414abf88ca 0x2b0e22383e09583 0x5244e1c9c30905 0x25364a683e0958b) (w 0x185c17881ef0ad1 0x2b1e241847d016a 0x2b1a564c2630bd1 0x2b22563c8af10c6)))) (q (q (q (w 0x19dc33c82e90812 0x12e2204c61f0c4a 0x24ac16e4ac98a2e 0x23e2495c903115e) (w 0x97633e867904ba 0x23e631b84bd0ca9 0xabe15782a30491 0xf8a565c1090d35)) (q (w 0x1812566c43f088a 0x146c29d4acf8ba6 0x1c843b685d895a3 0xb1616282f895a7) (w 0x139c23e4ad58212 0x2b462738ad095af 0x2b6605d81070285 0x11fc56dc61b05f1))) (q (q (w 0x1b0435f88af10e2 0x19e256ec10f0286 0x9043814adf8cc2 0x1af219ac3350e07) (w 0xa41d740018002 0x2b8607c84908d7b 0x1502571c0b70d41 0x44c5654ae5888a)) (q (w 0x2b9e08782f89597 0x1242574c17b032d 0xd541c64aeb816a 0x101c01183ae95db) (w 0x4cc50d4aef892a 0x1b843b585d695e3 0x1dae143894e8dc3 0x2bce138826f05f9)))))))) (q (q (q (q (q (q (q (w 0x162a000c00101b1 0x9bc53d40d98076 0x1d6c3c84a7b84ea 0x1574324856715eb) (w 0x106420d858695ef 0x2bee1a288fe95f3 0x1e5206cc03901b1 0x19240a38afd8d92)) (q (w 0x2c062ae856495ff 0x15aa581c3451331 0x13da582c3f507f2 0x1a6c3a280bb016e) (w 0x19e2583c7250dce 0xd14584c2ef0c56 0x206c34388509617 0x9c413981aa961b))) (q (q (w 0x2c3e1fc856484e7 0x13da588cafd0c95 0x157406c47438e86 0x2c5623584949627) (w 0x2258bc5d10ce9 0x11241f04b198052 0x2c76110830e9637 0x217258fc6c70285)) (q (w 0x1c7c3c9485d8c7e 0x2c8e02484b89643 0x1d62592c1ef0ad5 0xdd21f9c3ef07e6) (w 0x178c1354b2786be 0x8842cd4b2980e2 0x2bc42594b2b8bee 0x1c2c1b94b2d8c7e)))) (q (q (q (w 0x198433d4b2f8d86 0x1b1438e83e09663 0x2cd61ce83dc9667 0xeba59bc3550711) (w 0x2ce624884930806 0x19da59dc00501ca 0x104c29d4b3d8cc2 0x2d062fb85a0967f)) (q (w 0x9244a785e30ced 0x2d161c983dc9687 0x12023b4c7010ed1 0x118c56b4b47915e) (w 0x11ac25e849095af 0x2ae61d88ab89693 0x9225a5c0c715b9 0x2d2a5a6c2b1054a))) (q (q (w 0x7641c84b4b89de 0x4141d884b8969f 0x524186853e96a3 0x12e4316859e96a7) (w 0x2d5e1a182f096ab 0x2d66383887105f1 0x19ea55ecabd05d5 0x11cc0044b5b84c6)) (q (w 0x3dc19d82ea96bb 0x2d8621285fc96bf 0x14fa58dc0571635 0x2d8e21c83d70832) (w 0x1502149c293164d 0x29ec1ba4b279166 0x43c1ae82f896cb 0x2da620283ae96cf))))) (q (q (q (q (w 0x14fa1ecc3b107b1 0x93414d4b6b95f2 0x2cfe59f854096db 0x2dbe1ad820d05ed) (w 0x1a84565820f05f5 0x161a5b8c6e90dca 0x2dae5b584150822 0x2dce02e80630011)) (q (w 0xbb25bac7710be1 0x148429f4b7783de 0x2dee10a830696f3 0x190a0fac25503e9) (w 0x14ec5bec74d1232 0x18dc262865496ff 0x2e0e3a887929703 0x7345c2c4490a7d))) (q (q (w 0x25400c8076970f 0x4141824b898126 0x2e3607482ea9717 0x24825c7c6810ca9) (w 0x150c48a4b9188c2 0x2e4e3428674922b 0x16c43214b958bb6 0x133431c8b8e972f)) (q (w 0x2e6e28284969733 0x293a5cec5db0ce9 0x291419c8a8f169a 0x2e7e2b78786948b) (w 0x582536c63d14d9 0x218c3c74ba1825e 0x2e961cc83dc9747 0x12d429480430799)))) (q (q (q (w 0x1045014ba78966 0x1d24437849e9407 0xc2c02081629753 0x2ea65d4853a9757) (w 0x14fa5d6c3b313bd 0x16e43214baf96fa 0x29163438a449763 0x2ebe2dc8447175d)) (q (w 0x21825d9c6830ca9 0x248c25a4bb590de 0xedc4ef4bb7825e 0x2eee223851f1773) (w 0x12cc5dec4290799 0x18dc23984b5177f 0x17b41da85869783 0x181c4cd85409787))) (q (q (w 0x2f1e0918860978b 0x59a5e4cb7d0a81 0x19ea5e5c161007e 0x2df429b4bcd8bce) (w 0x289e513885896fb 0x2f3e2ef82050af1 0x12041f080b51141 0x18d42e086529143)) (q (w 0x16641a5859a97a3 0x27460e089d08697 0x15e25e9c7890c85 0x171c3294bd58abe) (w 0x29ce1458a7297af 0x2d225ecc46b0969 0x2a4a5edc8f90ce2 0x2f7616386391516)))))) (q (q (q (q (q (w 0x7a25efc67f17ad 0x10dc30841e98122 0x2b061cc8ac097c3 0x18225f1c3b70945) (w 0x157c1a54be5888e 0x1b821a5c6350b7a 0x4543514be784aa 0x22ac2c34be98216)) (q (w 0x22645ef4beb8946 0x22ac2c54bed8bb6 0x2fc61c9848e97df 0x29925f9c3991215) (w 0x1d845034bf580ae 0x2ed435f4a0790de 0x2fde282867c976b 0x1e32517ca2f0901))) (q (q (w 0xe64241478d83ca 0x2eb628e8bac97f3 0x12825fdc4671751 0x291c3234bfd822e) (w 0x300645d847c97ff 0x18ca601c8710f11 0xaf416e4c058abe 0x2c7e58f86f4980f)) (q (w 0x302624780270921 0x23f24e1c9c30285 0x13045c74c0b80ca 0x303e3648142981b) (w 0xbc417582cb1631 0x304e06281429823 0x125260ac1cf0285 0xd741ba4c179822)))) (q (q (q (w 0x31c27784829833 0x307634188ea9837 0x2ea2226c1bf0899 0x2ea6091851f036a) (w 0x227260fc7890c8d 0x115c2aa489d8992 0x2ffc2504c218d0a 0x308e10082f097ff)) (q (w 0x15a2612c0d305b9 0x191a57ac64915ea 0x11244a64c278f26 0x30ae31d84b49853) (w 0x19e2616c3490cf9 0x2c843254c2f8692 0x30ce2ba84949863 0xbc261aca5917f9))) (q (q (w 0x144433d4c37868a 0x1dfe3bf873e9873 0x1d7a61dc4510aad 0x22040a1475f8d5a) (w 0x10a425a488190d6 0x12f42594c3d8966 0x22c460d4c3f8c6e 0x12d4214852a9163)) (q (w 0xaf45734c418966 0x311631a86509887 0x124a623c4c71519 0x59a624c4910806) (w 0x2d641b94c4b803e 0x1334347865896b3 0x18d42e08650989b 0x31462de8c44989f))))) (q (q (q (q (w 0x12ca629c503092d 0x12c262ac4af008e 0x7041ba4c57878a 0x12f462a4c5986ba) (w 0x1bfa62dc63708d6 0x2d9c1ae81a70da2 0x176c2bc4c5d821e 0x318602284b498bf)) (q (w 0x2e6c311856f0ca1 0x17841d74c639116 0x15c0a34c658bb6 0x31a602f823898cf) (w 0x23ea635c67105d5 0x11ac25f8c6d81d6 0x31c6314867898df 0x137e27084df0921))) (q (q (w 0x138633c831b02e9 0x315630f862918a9 0x19f2639c18d0cf1 0x78c2a94a6b94d6) (w 0x1b1c6134c758d12 0xdca63bc147184f 0x185263cc35d0372 0x1c043a34c7b856a)) (q (w 0x43c6074c7d8f2a 0xe3a607c6490f2a 0xdda63fc2330506 0x176c59e46a98d52) (w 0x32060968c56967b 0x157c2bd4c838a52 0x24962938924990b 0xe42643c68911d5)))) (q (q (q (w 0x18a433a4c898566 0xfec1ff848f1917 0x323e2e28656991b 0xbc2648c5cd0cb1) (w 0x25641d6866f004e 0x8044c2857b0af2 0x325626886589927 0x26d264bc34f11a9)) (q (w 0x10943064c998b9a 0x192a64ec6151937 0x15fa64fc9190b4a 0x17e43064ca183de) (w 0x32960e583729947 0x12ba653c51f0a75 0x24d423e4ca9879a 0x3c425f88ee9957))) (q (q (w 0x32b62db864291df 0xc2a657c4710965 0x87411b4cb1859e 0x2eae0958baa9967) (w 0xc3a65ac0b502b9 0x82c2c54cb78c7e 0x32ee26586549973 0x2c5e2b284e5162d)) (q (w 0x123a65ec2d70c39 0x8741854cbf8a0a 0x330e07882ec9983 0x331600f802702c5) (w 0x18fc0208043176d 0x33261f3852a998f 0x1cf2665c63913d5 0xaec16e473d8c7e))))))) (q (q (q (q (q (q (w 0x333e272867a999b 0x334610080dd05d9 0xbea669c20112ad 0xf245ae4cd5910a) (w 0x2d7631d84b10966 0xba266bc2810bf9 0x231a66cc2010592 0xa8430648c7853a)) (q (w 0x336e33e89630bee 0x337610c82a10471 0x2ffa66fc63d060d 0x6d44bc4bff88c2) (w 0xf8a4bcc4ef12e2 0x1942670c3f909ae 0xd3c3ea4ce3898e 0x162c13c821099cb))) (q (q (w 0x157c3ba4ce78b0e 0x2f0e2d78bc299d3 0x2cc612489631661 0x33ae06080d50d45) (w 0x249627d84711249 0x33b62d885b91091 0x21c408b888505f1 0x6bc6094cef90de)) (q (w 0x8400c823099e3 0x9400d82308033 0x1d063a082dc99e7 0x33d622481bf0a7d) (w 0x1282674c5bf19d1 0x1c0443782fb007a 0x33de09287950f12 0x33e637f896510c1)))) (q (q (q (w 0x187267dc88f0246 0x2c440a14cfd88be 0x1cae230872a99ff 0xedc54288ab0945) (w 0x340e0768a709a03 0x50a543c321150d 0x132c52d4b2f965e 0x2a7e07c8a9e9a0b)) (q (w 0x15a246fc13311bd 0x3b45504d078732 0x191c57e81489a13 0x7fc00d82369a17) (w 0x343e61381429a1b 0xdca688c04d0475 0x8845144d138366 0x345666381649453))) (q (q (w 0x23ba68bc6811701 0x18c41764d198a0a 0x34762f486769a37 0xa0443d4d1f8a12) (w 0x348e20283ac9a43 0x330e4f586251985 0x2d02692c4490a81 0xcdc66c4b418432)) (q (w 0x166c21583ca866f 0x34a602f815c9a4f 0x349c3ba4d2b8256 0x34be26386589a5b) (w 0xc1a653c1bb194d 0x9a42f44d31859a 0x133c0b04d33881a 0x2b962768ae49a6b))))) (q (q (q (q (w 0x125269bc4d111a5 0x77c1c74d398c52 0x34f621185589a77 0x13da69fc1e318ea) (w 0x18f45144d4187e2 0x350e03281669453 0x183430a84250bfd 0x351601483ac8bff)) (q (w 0x351e2f084530c29 0x155a535c50914d5 0x2a326a4c1e108ae 0x241a6a5c46b0976) (w 0xdfc18249078692 0x11ac61f4d4d82ca 0x241e3438906987f 0x32326a7c5a91625))) (q (q (w 0x19fc5f64c8d87fa 0x237e31f88de97db 0x2d0266ec5c319b9 0x13f43934b418b86) (w 0x28605e80a08e4f 0x2eda57bc5a915ed 0x1c5e04bb78c7e 0xa4e0de82929783)) (q (w 0x1e3263fc29d18fd 0x6e462e478d8d12 0x324e2e58c9298bb 0x40a66dc5c319b5) (w 0x168207fc0ff000a 0x3342081c59d0c42 0x11bc59d459d8596 0xfce1f883f28b43)))) (q (q (q (w 0xf8a59dc1f91605 0x2b8a668c4e709da 0x142c64b4ae38186 0xd3c52088f6992f) (w 0x120247bc51101ee 0x34cc0cd4cbd997a 0xb7a6a8c67d1a67 0x140bd4d5383e6)) (q (w 0x15843194d558332 0x3566202867c9aaf 0x3356438886f19a9 0x15e46adc4031a89) (w 0x35762ed8bed0aee 0xedc234810b0941 0x35862e683229abf 0x1d7e16f875f0ad1))) (q (q (w 0x50a269c4d30aa5 0x45c4e64bb5976a 0x9c44af85889ac7 0x15cc1d7495f84ea) (w 0xedc2c34d658052 0x117c55a4d678aba 0x21bc24e83d71ad3 0x35ae3c9871f0f12)) (q (w 0x19f26b6c1170289 0x8da6b7c5e3069a 0x226b8c05f0436 0x35d60968d738252) (w 0x35de3248c0305f1 0xc0804d79821e 0xedc2504d7b800e 0x35fe2e985649afb)))))) (q (q (q (q (q (w 0x17ca6c0c617072e 0x1aec06b4d8384f2 0x41468040d78d2a 0x3c40ff8c368d77) (w 0x111c22487b2986f 0xb2c63480089b0b 0x361e14e80f105d6 0xbac16582170011)) (q (w 0xe743514d8981e2 0x11a46c083e30ad2 0x127c5d6861708ce 0x20cc09184470056) (w 0x213c00488451012 0x21bc3a5886316fe 0x2eb645b853b0e92 0xe1c09c828b1479))) (q (q (w 0x101433d4a3d82ba 0x139424a8d8b875e 0x173c51e81ad175a 0x36246c385a5045e) (w 0x132c25f8c37053a 0x18ac31288ff1846 0xbac16586310c5e 0x3c41a282f103de)) (q (w 0x7e417582c90492 0x28f6078834505e2 0x22dc5bf4bad8d0e 0x14e445284a296ff) (w 0x1ed42248123076e 0x2dfc40488331096 0x22dc2d288eb09ca 0x77c0ad823919ba)))) (q (q (q (w 0x2eb4464869d035a 0x7e451e82b50492 0x23fc178862b0592 0x12fc078834505d6) (w 0xc12452c83f0996 0x18c459c4a3d82a2 0xd140788c2305d6 0x1e8a452c8a5186e)) (q (w 0x154a5bfc1b5037e 0x9e43034bad9a7a 0x12ec65f4c3784de 0x181c1288ad29a7b) (w 0x21fc2d04ad38c0a 0x124258487f81ca 0x175446d4d87808a 0xfde2b4856707ee))) (q (q (w 0x36260888523093d 0x363627288bb08fd 0x363e22a845107d5 0x4446c8c1b9028d) (w 0x14fc1f8853a9b27 0x17142e588409b2b 0x366650882089b2f 0x226cdc67f1ac1)) (q (w 0x84a6cec0db01ce 0x1d126cfc6a10dba 0x368e6a08da18dce 0x8426d2c4db0a55) (w 0x26c06c86a10dba 0x26c04e81a69b4f 0x36a643d830a813b 0x157c10e85bf0b35))))) (q (q (q (q (w 0x36b610a82489b57 0x187c31586610616 0x840bd81989b5f 0x183a0bdc005004a) (w 0x1ac20ccc26304b2 0xc8c4054db18d2a 0x1b9436d82109b67 0x36de22386069b6b)) (q (w 0x5926dcc5cb11a5 0x24f40048dbb80be 0x15745f94dbd9816 0x36fe31a884c97e7) (w 0x11cc31f81310965 0x35662018d589b83 0x19dc33e865f0a29 0x8e400e82329b87))) (q (q (w 0x371e31586749b8b 0x3346e4c0c50fad 0x78c26185589b97 0x9a4133819a9b9b) (w 0x373e4ce810284d3 0x21e239ec12f0e79 0x374616d82dd0026 0x374e0dc81111769)) (q (w 0x375610f83c90b3d 0x26c06b4dd78c76 0x147428c87249bb3 0xbe446088569bb7) (w 0xcbc6124ddd86ba 0x37861ca894a9bbf 0xeb400f802702cd 0x330631e8cc09bc7)))) (q (q (q (w 0x379615e811705f1 0x1e2c35688af1315 0x18f46d5498b8f2a 0x37a602183ca9bcf) (w 0x19143ca8701111d 0x37b6097830a9bd7 0x59a6bbc2bd1aed 0x33fa6f7c1650146)) (q (w 0x1b1c6784df1816a 0x3143cd4df38dea 0x37de07781669beb 0x15626fcc3b707ad) (w 0x3141704dfb83ca 0x37fe01383ac9bfb 0x380617d861b17f9 0x28aa701c12b0795))) (q (q (w 0x37c0b14a2b808a 0x4bc0b24e058252 0x3826209894a9c0f 0x35c27584f30e49) (w 0x2b6c5fe40d78d36 0x21bc3ca8701022e 0x11ac69e4e0b8f12 0x14142358c089a7b)) (q (w 0x383e49184b29c1b 0x1d1a708c2c7060d 0x95c2b34e138576 0x4bc1824e1584a6) (w 0x374e0668dd29c2f 0x3866194832d0dd5 0x386e1aa8105061d 0xdd2513c3b7144d))))))))) (q (q (q (q (q (q (q (q (w 0x18941744e1d839e 0x2e2e1aa8b8a9c3f 0x289a630c04918c1 0xf32513c86f0ec2) (w 0x7bc16d40498092 0x388e2f788da9c43 0x3792712c4c511a5 0x18dc4f849439286)) (q (w 0x5ee0bd820893e3 0x1b72713c1ef0465 0x38ae6738e298d42 0xeba716c0cd1255) (w 0xf5a717c631153e 0x582718c5650d56 0x174c46d4e3381d6 0x16c0b245d58baa))) (q (q (w 0x38de1cc84809c6b 0xb7271cc0b916e1 0xaec7104e3b864e 0x15a40fa85649c43) (w 0x3341cc892a83eb 0x126c08b8ce69c7b 0x150224dc55d1a9e 0x2c3e2208397161e)) (q (w 0xf2a71fc3971c61 0xa5c1b84e41808e 0x181c12886049c87 0x391e1c988bc9c8b) (w 0x1502724c3f90c09 0xc47004e4b89da 0x1a8a700c1170066 0x4440a14e4d807a)))) (q (q (q (w 0x394635c86d89c9f 0xf5a729c35506e5 0x84a72ac4130832 0x142c6164e519ca2) (w 0x31f43244e578d12 0x22143a34c7d857a 0x21bc72cc51f0246 0x1e543c487011cb7)) (q (w 0x9dc13d85889cbb 0x398607781629cbf 0x18225a2c04d1689 0x7547194e6384ae) (w 0x39961cc8ac69c67 0x25c2456c3991159 0x1a6a733cddf0c36 0xec6ec4e6981aa))) (q (q (w 0x6e40888cfe9bb3 0x1a8c1df84a09cd7 0x1a144974e6d97d2 0x1b9c3a284f4925f) (w 0x1044273872489eb 0x14fc24e8d950a76 0xfcc5e446e788c2 0x1d161a28ce487e7)) (q (w 0x2bec581802501f9 0x33fc5f48cd099cb 0x118423f85330a3a 0x39be324878b115e) (w 0x134a738c1111499 0x134e0ee86890a16 0x20fc4288685192d 0x39ce3f28c97908e))))) (q (q (q (q (w 0x39d63ee84d3106d 0x39de25083d10289 0x39bc29980110291 0x120423f87950d92) (w 0x19243c588af08c2 0x118473b84809cdf 0xc2c31e884c9cef 0xcce38183329cf3)) (q (w 0x252a381c0e9121d 0xe4273dc39b0766 0x202a73ec3450d12 0x167a73fc7e50e06) (w 0xd9c1244e818446 0x3a161848e8386ca 0x19f458485d11649 0x13ac279894a9613))) (q (q (w 0x1a145844b2581a2 0x1f944288c97069e 0x39fc3e74b09907e 0x3a1e2fb85a2992f) (w 0x1fea744c1b5138d 0x1f72745c7d30692 0x1b92746c8370a16 0x3762747c35906be)) (q (w 0x21bc23e849d002a 0x29343c58789115e 0x202a6ecc4610c86 0x3a22748c7f915f6) (w 0x376432187930ea2 0xe541dc8e7a9bb3 0x12840908cea9cf7 0x11841ca8e7b07c6)))) (q (q (q (w 0x39ee29285230182 0x3a2634286871021 0x20fa749c1210941 0x3a4a74ac81b0d12) (w 0x189c2bb4e938772 0x2fe05f8b249d2f 0xb12592c5bb0aed 0x78c4d442c5823a)) (q (w 0x3a543e7883f1036 0x60c0c083729353 0x26a64d487f88303 0x6c2592c55f1649) (w 0xd6c37441b18d22 0x1e2c45789869d33 0x2e4274dc4610c92 0xaf467b4e9d816a))) (q (q (w 0x227e44f8d7c99ef 0x17240fe85df0af1 0x1fbc26989888bbf 0x134c3f24e9f88ee) (w 0x134e3e78477018e 0x39d274fc0cd1d3d 0x31c74f83451846 0x248423b80b50f9e)) (q (w 0x190423084990a3e 0x231a73ace9b0a2e 0x25041c58195063e 0x34c3f283490a16) (w 0x3a5409d80b51352 0x347a4d4c83f03c6 0x231c12e83370cc2 0x39f4464829d1416)))))) (q (q (q (q (q (w 0xd944634d1f868a 0x293a73ec3910716 0x39f419c8a8f118e 0x147c4d48920949f) (w 0x248640d84611cea 0x128206cc0d919cd 0x51c73ac6a30066 0x11840e780bb17d2)) (q (w 0x44473a8d929d37 0x128273ac4610176 0x48c4eb82c51c9a 0x148c162c3e306ba) (w 0x16fc6424e4d8a4a 0xca419686e8990b 0x1f1406687ee9d3f 0x3a8e136894e9d43))) (q (q (w 0x3a962e485db0afd 0x3932753c3b90941 0x1e543c4870110de 0x248423089930c92) (w 0xe862b1839f0742 0x32aa726c55d0ad1 0x24721d0c4610742 0x384c1764cab864e)) (q (w 0x1e5438088470402 0x22bc23f80b50c92 0xe8440586490f16 0x11f21d0c92108c2) (w 0x11846698935152a 0x1eea1d0c3a11d3a 0x1eee4c487b901a6 0x1fc63f880cd0f8d)))) (q (q (q (w 0x19ec03880730bd1 0x49475349218336 0x11fc73d847c926b 0x1e2c3c488af10de) (w 0x2a743d14e138c92 0x39ee0d681d703c2 0x11841d08e130ff1 0x51c7008b068743)) (q (w 0x32c74d4e138196 0x30d62308c349d37 0x321274ec1af19fd 0x2d47354c858402) (w 0x2ffe0828bfe9d4f 0x14cc2768e131cdd 0x30d420c811709ae 0x21bc3ca86c90e02))) (q (q (w 0x1202709c6490f12 0x135c16280bf0736 0xb162798461126a 0x39d249ace9b1cdd) (w 0x135c1f18e6b0196 0x4ac4784e758742 0xa84156824891e3 0x3aa608b8e769d37)) (q (w 0x236a755c11119e1 0xafc1268ead86be 0x377c17087371236 0x34c32187950d5a) (w 0x3a72757c1b3065e 0x8044cc4e9d8222 0x3ace674884c9d63 0x46c2508d7d0762))))) (q (q (q (q (w 0x3a4c1cd8a950d36 0x28c6724eb588c2 0x321c68f8daf03ba 0x2cec45b883f1d2a) (w 0x139423b87f91d22 0x39f275bc80b1036 0x3aee0ee8eb98692 0x3a5475d8e9d0fc9)) (q (w 0x3adc0668e6f107e 0x202c1d084991036 0x24d46684e6f8f9e 0x21bc3ca86c90a3a) (w 0x120249ac6490f12 0x149405a84f507ea 0x135c230817d121e 0x3a8c7584eb78742))) (q (q (w 0x126c2c688470422 0x330434c884d0db2 0x41408a810b0022 0x33fc0a484190836) (w 0x31c0e28e750902 0xb1c75b87e509e6 0x1e54364880b08c2 0x1d84437878b115e)) (q (w 0x39bc49a86490f12 0x39aa20dc3a10f9e 0x39bc20d87f9019a 0x78c527441b8f9e) (w 0x206c28f883f1d2a 0x3a4c05f449b9016 0x3ad424040bf88c2 0x202c230878b115e)))) (q (q (q (w 0x149439280bf0c86 0x106c73f84f309ae 0x3aba05fca590742 0x1f9429284f389e6) (w 0x147c41f84d703ae 0x106c24d80bf0ff2 0xa441b749358742 0xb6474781bd0462)) (q (w 0x2c140f8805903de 0x1a6c34a88470d62 0x2134060821d19d2 0x35f4749848107c2) (w 0x135c27a83f107ea 0x1e54387851f0276 0x1c7c3c58863115e 0x24fc032800b0f26))) (q (q (w 0x41425083b11016 0x1fe4324878910de 0xe8420d849b017e 0x1fe426b84f308c2) (w 0xe8420d849b017e 0xfc41fa88a086df 0x11841b784f309ea 0x1e2c457851f09ae)) (q (w 0x1fe432487930e3e 0xe8420d849b017e 0x248205fc525126a 0xbac178862b0402) (w 0xb0c19a436f869e 0xa5c579874718f2 0x2c24269881b0c12 0x13d43fc83f907e2))))))) (q (q (q (q (q (q (w 0x2d423d80c7019a 0x218c437877d1d52 0x1c3c38086c9115e 0x1e543c587890f22) (w 0x45c41f84190c92 0x12643e78e13186a 0x135c27285170c82 0xb1220cc0bf0742)) (q (w 0x1e2438088af10de 0x149432487950f16 0x78c0eb881b0fca 0x20fc20c80bf0742) (w 0x103403a441b8a3e 0x7e449789210cf6 0x308c0cd82f10c56 0xd3c074885f171a))) (q (q (w 0x206c74a8d1e8937 0xb143f244d3907e 0xe84272883f0936 0x1e2c45787950e02) (w 0x134c324878910de 0x2fc28f841b0832 0x38ec1c542c58a4a 0xd5440d8e951352)) (q (w 0x1ab415e888f0e8e 0x1fe432487950e02 0x106428f841b058a 0x37645c840bf817e) (w 0xe8667a87a4858b 0x35434d81c10dcd 0x118424e803b0136 0x1fbc66988368077)))) (q (q (q (w 0x106e05f8a4c8833 0x106a269c1051499 0x3cc00444f38246 0x1272358c7b901c2) (w 0x228632186e7948e 0x24be19681f105b5 0x330249ac03f0461 0xd6c4b04a47859e)) (q (w 0x1f3a52cc5f31b06 0xb12582c0bf1ce2 0xb163fc8c9709de 0xb12584c4ef0fc9) (w 0x2fc41f841b0246 0x1b9a162cb050276 0x21444268bb1076e 0x6c616381b11982))) (q (q (w 0x4140d881231015 0x1fe416281e3149a 0x206c58280bf08c2 0x7544bc87e48363) (w 0x592162c81b08c2 0x36c004805f099e 0x2e4427787e501ce 0x4141628d35016a)) (q (w 0x2fc0d8883f149a 0x11dc24c8641160a 0x39f45418a8e858b 0x94c1cc88788837) (w 0x233416e8481002e 0x1e543c586ad115e 0xaf43248cf7023a 0x3a544d4841b1016))))) (q (q (q (q (w 0x14bc0f18a4d020a 0x206c58281b1058a 0x2a520d8c0bf08c2 0xb161d883b71d66) (w 0x228220dc2c71981 0x134c20d884d076e 0x2fc23084f31016 0xd6c14a88be899f)) (q (w 0x1b9e523800889a7 0x5741db8065109a 0xec41f81d71a56 0x34c3f284f31016) (w 0x29340828b05016a 0x21bc24e87930ea2 0x133c3fc86490f12 0xee05f84610362))) (q (q (w 0x6c6660862f0ee9 0x157c46681ef0af5 0x2a54426880b0b7e 0x12041c983b7058a) (w 0x22bc437849d0076 0x1e543c587890d5a 0x2fc26787f90c92 0x9dc109403b88c2)) (q (w 0x1d431588ca817f 0x66c175836f03f2 0x337a1b7c85f05e2 0x1a2468f44cf843a) (w 0xd1452088ea89e7 0x21e6026823090bf 0x15aa450c6891d75 0x17c11848cb8ba2)))) (q (q (q (w 0x26a64638979842e 0x8c411c85c90411 0xe6e1cd8de09483 0x293605d80cb0d45) (w 0x36aa20cc4191001 0x2c1631e8ce9144a 0x1efa0d8c5c30361 0xb5406687bb1142)) (q (w 0x17242ed8e969143 0x1b6c3924b91973a 0x325e1f883d6986b 0x22ae6be88ab1509) (w 0x347e2e28d270b3d 0x1f32693ca250b35 0x167a695c7e3018e 0x13340b04d359446))) (q (q (w 0x266c3034d8383ae 0x1f9406387ce8c0f 0xbcc537893f1337 0x18e44ab81ff016a) (w 0x1f6c06387c49b57 0x18cc05780089bb3 0x36ac4294de18ac2 0xdb405a803b121e)) (q (w 0x3a145374dab8ff2 0x3ae2398c2c70e62 0x206a709c1dd0d1e 0x2d416382eb068a) (w 0x13d26d5cdab0ff2 0x7e41744e3b87ea 0x39c601d88529cdf 0x9fc49ac935026d)))))) (q (q (q (q (q (w 0xb1c19d8215060e 0x1a042684e758c72 0x3841738e749cfb 0x156c54a890a9ceb) (w 0x2fcc42685c50b3e 0x4dc10d8a23108e 0x39d44cc8eb103de 0x18e416384610932)) (q (w 0x2aac185490b81c2 0x243c07080f31216 0x18e41638dab0e06 0x28141e5490b9ce2) (w 0x243e32b81030d02 0x85410e89531bc1 0x28165f9884c92a7 0x243c6d94aab908e))) (q (q (w 0x253c5398aab0b8a 0xbcc230849908ee 0x7bc16382eb19a6 0x18e44ab81ff127a) (w 0xbac669863912a6 0x243e4ab81ff058e 0x211c11c85c51409 0x86c01f83171202)) (q (w 0xbac0f7890f17ba 0xb1c2308cd312ae 0x4dc0518890921f 0x39c46d5890f0146) (w 0x4ac07e48918932 0x22444a9c0a30006 0x39c46d58477121e 0x253c17548919216)))) (q (q (q (w 0x18e453a894e9217 0x9245438008921f 0x266475881f90ac2 0x86c485890f0de6) (w 0x106c5498a750616 0xb1c73886391122 0x22466f482388de7 0x28942158249055a)) (q (w 0x171443d87750516 0xc2c166862f060a 0x1bcc3fc42ad8c72 0x243e2e289728de7) (w 0x1ed24b9c1fd137d 0x17dc2cd4a0580ae 0x2aae0e88d24950f 0x15625f7cbef17f9))) (q (q (w 0x1842692c68508ae 0x19cc1508dab8bf2 0x111c45a4de1929e 0x17c00448b5930e) (w 0x118444f89869ceb 0x1b1c4b28e76913f 0x3a4e37d86ff115e 0x3a5e2ed85c90af1)) (q (w 0x92251dc34f1475 0x26fc1244ea38bce 0x3aa60f184f2937f 0x26fa757c3e70a59) (w 0x9f44a78cd914c2 0xe1a4dfc2370476 0x1a2c32c4cd983b2 0xb245c6468b8b9a))))) (q (q (q (q (w 0xbc275ac33b0492 0x2e3a19dc0e90676 0x72c45a4b8f899a 0x1f7c40a88b589de) (w 0x22d44034eb79092 0x3ae63e988010ff6 0x1464301844117cd 0x359c1eb85690aca)) (q (w 0x1c743ad897b10b6 0x1cbc399886f0ec2 0x15741db8b09130e 0x2f9e23083991d6e) (w 0x17342e28ebd907e 0x2e3c17883451476 0x347a75fc2ed0c4a 0x3af410c823700be))) (q (q (w 0x18945c78ebf136a 0x299c176894f068a 0x3af651d849905e2 0xf9c1ff852d0a9d) (w 0x3afe3c3867507ca 0x359c2b2860307ad 0x214454a855d076e 0x1d8438e875b1b7e)) (q (w 0x139423f872f0e66 0x1a2c5c7861f1d7e 0x118424c8681099a 0xb2446383909d83) (w 0x2ecc34182e902ae 0x3adc41c4ec3868a 0xf5c30188509d6f 0x15741db8d670aca)))) (q (q (q (w 0x1d8438e875b1d6e 0xe64240872f0e66 0x22397c0b508c2 0x195c0ac8237043e) (w 0x3264761872f0b8a 0x1cbe07680dd1476 0x253c5f38e9b12f1 0x20fc0048345067a)) (q (w 0x3b0439786351c3e 0x3af405a80dd01da 0x1c3c3c1472f9476 0x1cbe397884697cf) (w 0xedc2b486ab1359 0xa0463446ab8aba 0x864317859b1a3e 0x2e361a78eb5171a))) (q (q (w 0x171432986831d72 0x201c22386ab100a 0x118424c89931002 0x35a355cc99171e) (w 0xf744c38e55001a 0x21bc38f873512f6 0x47409287570eba 0xedc5f9872b0ad2)) (q (w 0x35e1cc84610aba 0x4760f7813b109a 0x1aaa092c4ef1751 0x1cbc0f781f9023a) (w 0x2e3208ec6f31ce2 0x20fa355c5c503f2 0x22d43f2497b971e 0x25ec4c3c8a9135e)))))))) (q (q (q (q (q (q (q (w 0x1714329803b08c2 0x1cbc08e84990d56 0x369c542411d9ce2 0x15a406887570ec2) (w 0x1f4c2ae8bf30e56 0x1aae1cc8461100a 0x1bcc35580d71b7d 0x39c431a81ef0276)) (q (w 0x23144a7826d069e 0x35e738872f023a 0x17143298987107d 0xec2308bf3109a) (w 0x49441c411d9d82 0x11845f988050fbe 0x3a4760811d0c6a 0x1cbc0f780d7016a))) (q (q (w 0x35e42386f31ce2 0xbc4533866f0af1 0x49610089be823b 0x494355c0651ce9) (w 0x172c4bdc59d0e5f 0x196206bce7101ae 0x21324c3c5cd0cfe 0x2e3634089bf921e)) (q (w 0xbb25d4c0d70f9d 0x159405a85d11b8e 0x139445788630902 0x1cac44f873903de) (w 0xedc5d4811717fa 0x11843408b8d0aba 0x323a5c6c3991ce2 0x334441d4ba98c6a)))) (q (q (q (w 0x359c52684150c06 0x1d94240856507ae 0x83c45788630e3a 0x227c45587390e76) (w 0xedc3e7811717fa 0x261c5d4884d0aba 0xe644058b8d09a2 0x1bcc230849908ee)) (q (w 0x105642380d71ce2 0x15ec2bc80271a45 0x188431282ed0de7 0x195c73e8652913f) (w 0x10542e58201113e 0x35c738849908ee 0xbc416488c281af 0x38040a3441585d6))) (q (q (w 0x10fc1de89de9157 0x2f9c1ba48c38a3a 0x35e06b87f8971b 0x1fa258bcb1708f9) (w 0x367a3e8c7d10692 0xa541ba4be7986e 0x348e0188d9e991f 0xeb2599cb33028d)) (q (w 0x133432a4eb58406 0x3ade6b086391076 0x201c345c4cd0d15 0x37862278de09d73) (w 0x172c100889f0ca5 0x3b0615a884e9d7b 0x16762ce85c90e5d 0x3a5a397ca7f1989))))) (q (q (q (q (w 0x29843794ec38abe 0x15c5064c239846 0x9244ce8a86941b 0xfaa762c6270cc2) (w 0x32f2763c4fb0a12 0x35f43958739115e 0x1cae2ae839908c2 0x187424082d70ad1)) (q (w 0x224230ec8af10c6 0xb3443d842b1d36 0x224610e8cc10362 0x40a65ec1b90285) (w 0x8741564ec98bd6 0x360c5e5893a9d97 0x1f7426681d71816 0xb5405a80d30fe2))) (q (q (w 0x24ee44282dc8fe3 0x39da6c1c6d703ed 0x1bd443786c70e6a 0x3b364368e778de2) (w 0x157c767c21d1a3d 0x5c4954ed18c72 0x33408b8ecc9257 0x3b4e310857a9d9b)) (q (w 0x224f9c51f13e5 0x9f41124ed59446 0x147c1ae8cfa9daf 0x3b662e5865699f7) (w 0xdf6463837d1a61 0x37a2698c69b1d1d 0x11244534edb889e 0x77c3f187b512e2)))) (q (q (q (w 0x1562453c1ad03aa 0x18e47674edd88a6 0x3b7e2e583229d9f 0x259e44a89670e8d) (w 0x21d60dc835d10e9 0x172c3294ee1822e 0x3b9636d8dda9dc7 0x384e4878e130fbd)) (q (w 0x347a773cdc50411 0x172c32c4d1f8c6a 0xc9c59b8de49dd3 0x33408b8ecd1d26) (w 0x3a4e10786f6966f 0x1d1a764c3b11d91 0x33e6091851f19f2 0xb7416f832d03ed))) (q (q (w 0x3bae3be860883ef 0x3bb6155829f0491 0x33423bfc77f10c1 0xd5c74c486199d6) (w 0x259e1db89669d33 0x3bbe5ca86271d2d 0xd24778c29d04b9 0x3a6c6514ef39282)) (q (w 0x327277ac33f12c6 0x176c77a8b3d1d36 0x114c1f54c9d8b92 0x1e1432f844f1deb) (w 0x94c1994ef7972a 0x178c74183889df3 0x1a0441f4efb856a 0x3bfe28f8efd9ce2)))))) (q (q (q (q (q (w 0xecc457886108f9 0x277c3a582c50772 0x3bfc23081c113a2 0x3bf445189af088e) (w 0x2d1a430ce7101ae 0x27444ef874b058a 0x3bfc43084610382 0x228c4d7880b088e)) (q (w 0x2742162ce711dfa 0x216443788618e92 0x414765884d168f 0x26bc4058447058a) (w 0x39c423084991146 0x228a162ceff1dfa 0x35c16282bd19f2 0x822162cefd1ce2))) (q (q (w 0x32cc11c82ab142a 0x200475c87bc8557 0x366c75b87ca9d73 0x20145cc88389d6f) (w 0x110e22184f49733 0x1f2227ac90f1731 0x38ea27ac4f5121e 0x22bc0a18481038a)) (q (w 0x273439f87390d92 0x210a4e6c4611afa 0x3ae25cccd9b1dbe 0x218c58b4e3b9d6e) (w 0x1cac39c865b115e 0x15741cc84611afa 0x187432d8b168e57 0x369a30ec8af10c6)))) (q (q (q (w 0x1d8c542889b0bde 0xe642ae872b0c3a 0x17be06a83b708c2 0x196e76f87f1106d) (w 0x38ec27a85ef1016 0x26b4301889a8fe3 0x28bc30e87190ec6 0x211a301c3990aba)) (q (w 0x180c517c80b1dbe 0x13d41db8e3b0fe2 0x1b7406c47f188c2 0x42c08a86a10ec6) (w 0x157439581f30c3a 0x3342308bf30732 0x14944e6410b876e 0x26fc06681110a46))) (q (q (w 0x35c73882c50fe2 0x148e0888cbc822b 0x35c3f881151ba5 0x216208ac2c51ce2) (w 0x157430e87390a3e 0x2d1a3f8c4610732 0x1fc45cc84470a3e 0x1fc640589bf08c2)) (q (w 0x273626888e11015 0x39c406b87f10229 0x2e3c3e74115858a 0x2c5e6df87f1907e) (w 0x142c5a3c0d30fc9 0xedc4238ebf0c06 0x214430f86590b96 0x1f3c3f8868b099a))))) (q (q (q (q (w 0x13362308499107e 0x259e15e8967162d 0x2c5e280851307d5 0x259a5cccb9d193a) (w 0x45415e8e7119f2 0x35c08a8ee101ae 0x20042e58c4c822b 0x196c4b3c8030ff6)) (q (w 0x2e3c41b45ef8bde 0x18e44b3465b9dc6 0x11842f786030cb6 0x17be27a83b71c76) (w 0x3b7c45086030f8d 0xedc2f787bd0f8a 0x13d62308e3b09ea 0x18722f7c4d111c1))) (q (q (w 0x3b92301c55d0732 0xf5c42c80d90882 0x180c38c87390ec6 0x11842ae872b0732) (w 0x211c1db82c501ae 0x243c6d985cb109a 0x13d606b82c509ea 0x111c3db81bf0a71)) (q (w 0x3bcc42882b309ca 0x25c43f28b991282 0x1ce443788af0e92 0x187c40d88b7112a) (w 0x180e23084991dc6 0x180c42381230e55 0x13d406b82c5076e 0x1ec422688488c07)))) (q (q (q (w 0x1f7c4a082b3056a 0x21bc457874912e2 0x295c28f849f0e72 0x35c2308603102a) (w 0x13d417982c5121e 0x1984463444d8f9e 0x1134266884c89eb 0x113616280d7121e)) (q (w 0x8dc1c585cb143d 0x82c026832703de 0xbec0a2886d1342 0x1c0436486ad115e) (w 0x6b439f873906aa 0x11845da849f0efe 0x133608b82bd019a 0xedc6b185331389))) (q (q (w 0x11dc4e680cd099a 0x180e297813b0932 0x201424c88b70999 0x14bc2f7890f0c06) (w 0x133623b84990276 0x139459b83271de1 0x3341628d631d9a 0x2134226881b01ae)) (q (w 0x2002301c2c5121e 0xe6450645ef8bde 0x1e346cb87b10222 0x20544028e130646) (w 0x4ec2f7890f08c2 0x28ba2f7c4770932 0x180c26685ef0216 0x42e06b82c5089a))))))) (q (q (q (q (q (q (w 0x3baa162c27f04b9 0x28c185444d8ba2 0x17be35682e0899b 0x180e08585a50ca5) (w 0x180a30ec65f0cf1 0x16ac6df46039146 0x214232dc6030216 0x36fc4238d5d0b5e)) (q (w 0x188408585a508ee 0x1f8a085c65b0c06 0x180e45381d509de 0x8e232dc10b1ce1) (w 0x16d4427472b843a 0x42c4294739908a 0x1dfe6ac83ac8ec7 0x22423d8c8bb12e1))) (q (q (w 0x20de10e8239029e 0x8e2436c2cd19bd 0x3741754895918e 0x231c4ce82329143) (w 0x157c19b820112e6 0x80c3bf8576914f 0x1dfe2af8e970bb6 0x214445dc5a5154a)) (q (w 0x109422d496788ee 0x18340f181df07fa 0x176c46a83910c2a 0x33b43e48841056a) (w 0x16e42db85a512ce 0x1f1c63483ca87fb 0x18346e785db0842 0xad454785f70c26)))) (q (q (q (w 0x116e19c8347133a 0xff4426849910a2 0x196c2d285b90b6e 0x22dc5e343fd8ec6) (w 0x267444a49678932 0xff42dc8b0c92e3 0x1aa1fec65b0ec6 0x180a035c18900da)) (q (w 0x11840f1883d0a3e 0xe442d78ec080db 0x1f341fe806d1ce2 0x167442741898216) (w 0x35c2d585af108a 0x1f341fe81890fee 0xa2c49440d78216 0x16bc1c78845109e))) (q (q (w 0x39c446385a50b56 0xd1454787f700da 0x1f341fe80d70672 0xea036c8a90216) (w 0x1b61fe806d0b62 0x167a06bc2811451 0x17a433d41899a4e 0x180e59d8e8287fb)) (q (w 0x2bb232dcef10719 0x17bc3ca4929835a 0x271633682e09343 0x24440828e7705c1) (w 0x16b442049cd9d06 0x17dc54748419086 0xad43bfc77f0c1a 0x2acc3fa87f3112e))))) (q (q (q (q (w 0x176c3bf48438b4a 0xad440188050eff 0x201659e8b4c9007 0x213244bc2011845) (w 0x2c342d888511176 0x11dc3b1803b0b72 0x200e40188069177 0x200c4e682151c4d)) (q (w 0xce454788c71d9a 0x33445d8327068e 0x16c42d2806d1086 0xec2dc8b0d0b6e) (w 0x211a036c4770ec6 0x16940368345112e 0x11dc3b1803b0b6e 0xc6418b8cde80db))) (q (q (w 0x336c3c243199d36 0x80c1d683fb0806 0x176c2af8e970aee 0x16c440b8813102a) (w 0x11dc2d285b90b6e 0x42c03688190076 0x20642db803a8ec7 0x20523c2c10b00da)) (q (w 0x8042bc855f0b62 0x16943c288130bb6 0x42c03688190076 0x17ec2cd47638ec6) (w 0x19841f58249133a 0x30023c2c61f0cbe 0x16e440b480389ca 0x206401d8763102b)))) (q (q (q (w 0x2c323b1c10b00da 0xec40a87630c02 0x1b6085806d1032 0x922085c5f507d5) (w 0x2cac33e87638bc6 0x210e33c86270cc2 0x182a45dc63d1b51 0x7143ed460b8bf2)) (q (w 0x197c280867a939b 0x17441d88e308a03 0x2cac1244a0d886e 0x148a50fc6270cc2) (w 0x16ec5ea4a2f8d92 0x2ace3508e9e94af 0x19d2576c6611d45 0x236a289c5e50a26))) (q (q (w 0xffc3c34b37857e 0x19e4576867c967b 0xc5c1a94aed92c6 0x2cf659e8674971f) (w 0x3a7a5ccc2bd1bbd 0x142c5764bb5852a 0x2f562f68e22978f 0x167a4dec0e71379)) (q (w 0xb1c54f43c7878e 0x300631b8c0c97e7 0x340a39ec4bf0e79 0x12ec7064c0d858e) (w 0x31362da8d809847 0x3812634c6851a8d 0x18f45954c9d897e 0x32f62338d889657)))))) (q (q (q (q (q (w 0x383a5aac63b16a9 0x75c24d4cf98c7e 0x340e3438efa8937 0x357243ac10f10e9) (w 0x16fc45345c78b8e 0x257e106895e914f 0xdba693c0c51d39 0x170c448436f869e)) (q (w 0x351e3428de09123 0x238a3c2c6270f09 0xc5b448e3869e 0x18c424a8575182e) (w 0x1444175862b0cf6 0x305e1a780f705e2 0x19642b78c09075d 0x131c311848f080a))) (q (q (w 0x283c30f85050cea 0x16ac6b34a0f8d02 0x126e285849a9abb 0x171e5ef86210b8d) (w 0x36ca5efc2630ced 0x4526b1c5cd0cfe 0x3b843fc4d678b4a 0x19843b14d8180da)) (q (w 0x258c3b1c6790cfa 0x365e1008e969b13 0x36a60368d6711a5 0x13443408d671b65) (w 0x126423b880b1b52 0x36066c0813b00da 0x1b442885b50229 0x3b2c0958ed09b53)))) (q (q (q (w 0x1f3c08a85af109a 0x12644058851108e 0x358e0368d631b52 0x19fc4df85ab0229) (w 0x1fc24dfc06d1b52 0x21442d78dbf19f6 0x4543fc88470b8e 0x36046b1806d08ee)) (q (w 0x56473e4115937e 0x3af444f811d0cae 0x211a08ec1250402 0x359c08a811d137e) (w 0x45624c847700da 0x47632f84fb1d7d 0x49630f862b061d 0x390208ac11510a5))) (q (q (w 0x33a444881598856 0x1da42c547f19bce 0x26fe0e281428ed3 0x1ee237cc6f90d7d) (w 0x260a67dc1cb039e 0x2fbe08b8bef0c32 0x21c443786c31155 0x313a6b1c7070e16)) (q (w 0xa543754c4f8cfe 0x253c20a4d67852e 0x176c401867a9b03 0x1ec623087b09007) (w 0xa2c1d88bff0e09 0x18f41108a290b3e 0x2ffe2af803b0b4a 0x36a608a8aa50075))))) (q (q (q (q (w 0x36ce42385a91099 0x200c3d889630fc9 0x18f45958a1f107e 0x15dc1c9897308c2) (w 0xec2d285db0abe 0x259c40547b1822a 0x454323878910de 0x1fe43d8883f12cf)) (q (w 0x142c66d47b19b52 0xeb250fc6850bb6 0x1a1450f8ef70a12 0x295c2bb82030f62) (w 0xec2d284770abe 0x176c08a806d06da 0x16c442643ad9b52 0xeb408a803b0f63))) (q (q (w 0xbcc684893e875b 0x336e72e8646943f 0x9c07e80a314e9 0x3ac4669834f129e) (w 0x22f44b38dd89a13 0x18846848803069e 0x3a941c9859d08ee 0x4541008e970c4e)) (q (w 0x200e6d483ad08c2 0x22f64a78adf0491 0x33746e78edb0c25 0x259e12382a10bee) (w 0x36346b78adf917a 0x1a142d284610932 0x45401d83ad1006 0x3604121896699bb)))) (q (q (q (w 0x12646d98cdd016a 0xeb408a803b0b4a 0xfaa4b3c8030d0a 0x14243138a551a8e) (w 0x8047778e9709f6 0xeb4401868512ce 0x16ce2d98840875b 0x2c12401c6270cf1)) (q (w 0x2ffc58248418516 0xec2d2855f12e6 0x33b46d483ad022a 0x259e08a83ad0076) (w 0x37425ffc5b9100d 0x1e5211fc23f0652 0x2a6a517c647145e 0x191c3ca8701075a))) (q (q (w 0x16e408a806d12ce 0x32124b3c1150076 0x36a44b381151c8e 0x45401d8ced19bb) (w 0x39644034d09875a 0x21bc3ca87011076 0x1b432385b90f12 0x342405a8cd3075a)) (q (w 0x36a44b381150076 0x1f2c0638e7280db 0x36a44b3852f0ac6 0x1b466e85b9075a) (w 0x16944bd81150076 0x259c6d481150076 0x4541d6803b19da 0x148c088888280db)))))))))) (q (q (q (q (q (q (w 0xeb658f82de822b 0x338a432c8650285 0x181c29f48838d02 0x38c23788fa8c0f) (w 0xc36186814292cf 0x25ee28f81110a7e 0x30b235ac6b50db9 0x17dc30946dd8a22)) (q (w 0x30b60128496963f 0x33761c682a304b9 0x278a588cb110291 0xaec18749e386aa) (w 0x2a3c16e8e830442 0x342631e8327068e 0xdd26a3c685107d 0x66a5dac373176a))) (q (q (w 0x18226c6c06f01ea 0x393a12ac255049a 0xb141c84da9835a 0x171469b42c58716) (w 0x34de0368499104e 0x329a6e7c5c50645 0x4440a186c90eaa 0x374627285111382)) (q (w 0x171476780470ee9 0x371413182089ba7 0x111c4bd4dd98466 0x1b1c3868e1d102e) (w 0x376414881bb0286 0x157c33d830706aa 0x4146e986270c5e 0x12642e28d9b1d96)))) (q (q (q (w 0x3744429821d0c7a 0x186c08a497b9a6e 0x335c11a4d9b85ba 0x378613f82489ba3) (w 0x96c3178cdf062e 0x171476582331ba6 0x147c6cd4e05843a 0xb840f78e051032)) (q (w 0x25ee24c897b064e 0x373c6cdc5231031 0x50c0e788a89c1b 0x366c24c8ecb020a) (w 0x25ec37a86c71c1a 0x30e41488dd892f7 0xcbc38687db06ea 0x38140a18b2f0d8e))) (q (q (w 0x285450881b90412 0x18bc2af830706aa 0xab46e981050c4e 0x25ec41e88110b8a) (w 0x87431e84991a6e 0x373a156c80b0ff2 0x18f4696497b8d02 0x25ec4294b2f843a)) (q (w 0x18d42e288829a5b 0xab469688090ffa 0x1a0c6e742ad80da 0x19dc13182329a5b) (w 0xc14315837b1d06 0x34de527821d1982 0x366e15a8d030c29 0x243a696cd2d10a5))))) (q (q (q (q (w 0x34b44048e058d06 0x386c1b942ad855a 0xcbc66681c5137e 0x157c1018888999b) (w 0x141428587d69a5b 0x7bc2158dd09c1b 0x18bc43d82df0eea 0x2cba6e8c21d0576)) (q (w 0x18f43178dd11406 0x21064208de69ba3 0x56667481591bcd 0x362415b8457163d) (w 0x28bc40d4e0f8d0a 0xcc43744a2f855a 0xe7447a4e138656 0x1c920f9c1f31aa6))) (q (q (w 0x127c5258467189a 0x31361fd83ae91eb 0x293a6a9c3271b15 0x3a526c5c6891b52) (w 0x7bc16f8885116e 0x134527837d0462 0x12640a18145035a 0x1e5435686c906da)) (q (w 0x444321878910de 0x2eba6d4c21d0c7a 0x1fbc28f87f50376 0x1b242e18d8b1b52) (w 0x362e2d286430f2a 0x50c0828d091a6d 0x191c3ca86c90d5a 0x512684ca4f035a)))) (q (q (q (w 0x1ab40268dd1146e 0xdf43ca82390d92 0x18f468486470d0e 0x362c24c87f9043a) (w 0x1f3c40582ad145e 0x28be15f82dc855b 0x380412983111ca1 0xbec6b68c0704ee)) (q (w 0x1b24356886f1bca 0x191c3ca87890e02 0x1fe408b82bd1172 0xdda51bc2ad0b02) (w 0x342619682e1049a 0x148c35f88711531 0x214a156c81b055a 0x1fe451b82ad1c0a))) (q (q (w 0x28de3808a98855b 0x1f3a54cce4915a5 0x363c22e42ad855a 0x168a569c3fb0842) (w 0x2b4c4ce83eb084a 0x35442aa835107f6 0x189c314865f092a 0x15546a88b3d067e)) (q (w 0x10ac1f54ad38a0a 0x26741d2859f0b36 0x18a4330865f092a 0x34de2df855f0c3e) (w 0x23ec24b87971115 0xf9475747978a22 0x10a42d14d6d8f0e 0x189c32f852d085e)))))) (q (q (q (w 0xcfc4ce8d6d0c3e 0xcfe2a28d5106a2 0x30ca6a8c5051a6d 0x280c1f5823508da) (w 0x2c14597842b0502 0x157c31e8ce91bce 0x76c6104c338b7e 0x35b61d283ea9843)) (q (w 0xf726c5c1cf1235 0xebc69c4d699ad2 0x36a60ee82c49b1f 0x9a44348e8319b9) (w 0xf726e8c3490336 0x374469c4e1b87de 0x1a240ee8e570cf2 0x36a26e8c5110692))) (w 0x1e626d4c3490d12 0x313c34084c718a2 0xc4f898e 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,25389360799403214108672004),(12,96768164470917),(29,66527433515093),(36,126457663250599),(53,5760432131980570209328891848458257),(54,712789),(78,10551960982613844467731),(80,15237379929192538488851),(95,1324114369768120326),(107,8560329707621518287023),(108,886453928013460644046087569431),(127,954862087519273109),(129,1071984270166769830),(133,1085498917339742412),(138,3468379744109315956756),(142,77380107919436072563179734),(146,1130507972356915350),(172,1040457422366761111),(180,544997684566949905),(182,8302021240249378193558),(189,4624934149143260406518432002252957),(192,11806335077677747380245),(195,8892371100950437871782),(196,74357793388417197140197542),(197,102265387180181),(201,66498963579883003948712076),(204,8892402627796626940069),(216,1085494517078352022),(244,4543774787472993510439074770550920),(249,107605761608481291773313029),(250,881501563393400308432514744324),(251,762659319474267695125717221380),(287,762601289743627086167898472454),(288,220455974060076),(298,13577312602188096577573),(302,1153042463503818926),(308,8744747577974843482260),(313,10551960975468025610262),(329,175926222905361),(341,315820422585928466824234555460107956789384),(342,1040430480170344468),(343,106115355779217),(348,8855301951524280041616),(354,1153042463839453344),(361,100067639189659),(383,215426352397781691466688806934),(386,104465886920854),(390,1589788262325731348),(396,8892371078958057660582),(401,140754200363191),(409,2361457992901016780828),(410,2250764014361342476316),(411,125907034923189),(413,815247201072816281),(415,348489025252715721174438305650103039533204),(421,1121527164602982497),(439,8855428046815147303060),(446,9482734445510197125286),(461,3320796782121629925382),(464,12987318554995798556724),(470,16020111946448387969302548),(483,74357498236005668105797767),(492,1477290084553752584),(497,224306412503116),(505,8458064417648051617995524340817952),(507,59152937982236026147248892085931458596),(510,75566719190011379015188652),(516,9445845486803948634293),(522,103366241140884),(524,8264807932748754239540),(525,127005875413142),(527,124825649582289029129879566),(545,34155696597859675224522780),(550,15680799877894192627760),(557,5192893615759984079109979466661912),(589,123707206115481),(600,999917878962077846),(603,11363568183911840456729),(614,9076622340864584360083),(615,127006345191602),(617,4464621008333423632416),(623,986407079945396372),(624,9445858986602882359442),(633,123708011618464),(634,16845906097),(640,129757070459037),(649,1153058958929928349),(657,1261055728781828116),(702,1130533264211607716),(713,972861642084753441),(714,19647332235247982129479712),(718,132506520559769),(720,1026939476591943827),(729,1080990369707925609),(739,136905372770516),(746,34156176249234388490338350),(751,132506520928429),(759,1950091627557322772),(767,77380144848956866029813934),(769,106115691372725),(771,279807698175895012607363776544),(773,77380144848956864553672879),(782,140752254099644),(813,9445723863772936241312),(814,219910580682810),(817,9076816018191502762162),(818,34155733486841473364394004),(822,2531609),(837,136905372737689),(842,213856219611140),(843,12544222866021097381908),(844,216055242866692),(845,218254266122244),(846,1153027620096827559),(847,213858904293420),(848,222652312633348),(849,224851335888900),(850,13134568226422340083780),(851,15384967400829044949012),(852,544971293066657824),(853,10268852361),(854,3547445),(855,1860039978257006617),(856,6678405983748827086872),(858,2416911),(859,3481873),(860,216057927548972),(861,5571380636553549897766),(862,125358017388709),(865,3449113),(867,3514649),(868,3547417),(869,3318043),(870,3416349),(871,3383583),(872,3514655),(873,3547423),(877,3252519),(878,1153051261274693789),(879,3350823),(880,4132561614353581309996),(881,216060075294796),(882,217707194990636),(883,1040432129303953540),(884,222105241501740),(885,224854020571180),(887,3350833),(889,8560320698774942154901),(891,2140029502323630850052),(892,1265541735216627734),(896,3547447),(897,100617461932185),(898,1040435979809554582),(903,3547457),(904,9445858993754607419589),(905,3318085),(906,3252551),(909,3449161),(910,3481929),(911,3514697),(912,222657145061452),(913,3219805),(914,217709342736460),(915,1153054010456604885),(916,544992186069606422),(917,1044962119425327240),(918,1387163114612752404),(919,7969957318476893986949),(920,1107986125795016852),(922,3514709),(923,4464580475937112850464),(924,1117024664285020265),(926,999917329071923353),(928,762589200042650530362150666244),(929,14610240190626971353116),(930,103915996053532),(931,1396163717603188786),(936,3514721),(937,8560329705973257527462),(940,126034501659974905484714052),(941,3481957),(943,257522057164172478927826354196),(944,3383655),(945,1153054010523484334),(946,3481959),(948,11474343244840013709350),(949,131404324577447),(954,1044962122311188663),(958,3481969),(959,633898146455076189779592224944),(962,1130531065322635436),(963,9445858997602831007948),(966,123708011634833),(967,27918278760),(971,77380107919431124357718164),(972,77380107919436072361828500),(973,4464580473187864035348),(974,4464580473187998277652),(975,99516809379987),(984,15436030057),(989,810733705034899477),(1000,851279289914916892),(1016,1085494519158980791),(1025,140752723869884),(1026,9445818459156521648305),(1034,1080969471806218304),(1051,596757225156450573984707387545),(1056,1080990919531421879),(1057,633899657944396606092508364983),(1066,1441187618913443872),(1067,1441187618913443869),(1068,1540287703718486098),(1069,12618036870511105556559),(1070,968378385771700374),(1071,1153042463839395988),(1072,1855536378629718081),(1073,3416421),(1074,28412966809682178847457300),(1075,28412966809682178847457288),(1076,108313439240333),(1077,1540284404713701401),(1078,1040435980078080166),(1079,3383639),(1080,3383607),(1081,18740379584583234373206036),(1082,382841706145816601),(1083,1747451633954234372),(1084,96768164659209),(1085,1071984270166614182),(1086,10330568524683647590420),(1087,118761551470739),(1088,29319661174393150728486932),(1089,1121531562716569813),(1090,1540282755446104086),(1091,959353042293014660),(1092,8560320698775009263749),(1093,9445795936212126179476),(1094,1396149973036736534),(1095,1396163717401862197),(1096,1085494518152093846),(1097,99516071190662),(1098,1044941228905644168),(1099,1044961021859954869),(1100,140754066178268),(1101,13208364209916567396422),(1102,8302025742199402438809),(1103,9113736533434378395812),(1104,846776247694598291),(1105,17249017920),(1106,1008923427472842905),(1107,127008962519221),(1108,17247961152),(1109,6937351691901245574968838457573383),(1110,13134550210373489418276),(1111,3416405),(1112,13023838211936606199833),(1113,2891897),(1114,34155881083312062117453853),(1115,14362091615),(1116,544965795038658580),(1117,8781695141205171814550),(1118,1153042463034032300),(1119,544971293200875552),(1120,2629943),(1121,34155954870289456265691158),(1122,135802303979668),(1123,12953534641),(1124,1153054008711544992),(1125,13135149190774270754852),(1126,1387138925356941332),(1127,137451570831453),(1128,16712130646),(1129,136904768684215),(1130,1153054011127726268),(1131,140753327587507),(1132,84122639433780),(1133,3320765255823988736044),(1134,136904298913985),(1135,118209782366343),(1136,140754200232119),(1137,12147990675),(1138,117110606307475),(1139,117110136283270),(1140,1153054008711561404),(1141,1153058958325850293),(1142,3088693),(1143,990910129817165977),(1144,104465886814343),(1145,1107989974219931795),(1146,7221384604042746940835614936973316),(1147,140751784026269),(1148,140754200223957),(1149,972894631594533012),(1150,7969714102104837128325),(1151,103366375415956),(1152,105015844151461),(1153,3416373),(1154,1153054010523623612),(1155,132504910045341),(1156,2924885),(1157,99517749117076),(1158,1071984270166769847),(1159,17181909223),(1160,104465886994582),(1161,29319845709414273399390228),(1162,1126023616867565729),(1163,140752253845613),(1164,3449209),(1165,4464580475937247166496),(1166,4464580475937112907805),(1167,4464580475937247068192),(1168,5071196681048663720709760975274129),(1169,116010759012502),(1170,123709756727450),(1171,9445746397715736690893),(1172,9445602263833277620257),(1173,126033652911562739270451205),(1174,1044962118955237511),(1175,11363649248705133297709),(1176,131407076188334),(1177,9224371956933029240979),(1178,64684025350984314907713682),(1179,2287643992258964013076),(1180,968374537145335958),(1181,846844077627690166491336065044),(1182,100615582834820),(1183,84122774044726),(1184,1153027619291373721),(1185,215421214167891416914290016281),(1186,1387154318989631508),(1187,31435650392705809076748320),(1188,31435650401713008331194376),(1189,3320765255821304053764),(1190,31435650392705808942235656),(1191,12685058222),(1192,9482585828371627016340),(1193,7822243731756700311687),(1194,1387141674270367780),(1195,100617461989524),(1196,1044961022799618212),(1197,11363577184513824161817),(1198,99517748903997),(1199,108210298305266000844955695),(1200,1396149973036736550),(1201,12685000861),(1202,3514711),(1203,118761551274131),(1204,12147990662),(1205,100617327853740),(1206,100617461932165),(1207,1108009767845642418),(1208,8560329687830510272648),(1209,127558718603437),(1210,19647258394216945212899336),(1211,1026926273861558336),(1212,792729752691744903),(1213,136904701649079),(1214,19647332235247982129446932),(1215,1585329197751697440),(1216,1400671166997774358),(1217,26297162157928486757777430),(1218,136904768676053),(1219,16712081624),(1220,810733700538114069),(1221,13909259409475521249300),(1222,9445818464106941120593),(1223,9076816018191838306482),(1224,1026919676791791668),(1225,1026920776303419446),(1226,36573843258872980180303901),(1227,1531305793096949828),(1228,103366375415972),(1229,85772108210197),(1230,127006076666023),(1231,1585320401323032601),(1232,1697890048424574996),(1233,1044961022798503973),(1234,12101573076292473503812),(1235,6715317457704702353462),(1236,7121280978200852373639),(1237,34155881083315910609518624),(1238,12101573074642400837702),(1239,17249017968),(1240,29319587432472643843104788),(1241,103364026220596),(1242,136905708413160),(1243,136905708339393),(1244,9482734463653951021234),(1245,12138101729434332725256),(1246,66497856775238581711151237),(1247,10330469431197724491796),(1248,864776896871931929),(1249,27808430103891370167156756),(1250,1265544484197007380),(1251,12986944728738130296861),(1252,227806659927586938473215590408),(1253,1396146124410372121),(1254,8264843959344669401113),(1255,8744621485983115149468),(1256,1585320400987488321),(1257,1445673074249875476),(1258,19647332181193240051105812),(1259,1396163717603188774),(1260,1261025489527668741),(1261,1396146124611698710),(1262,14832804046),(1263,29319919505397767626555414),(1264,1481701871268839432),(1265,1107986123713929267),(1266,8449599696438547349637),(1267,990909030104334357),(1268,9224480046622218576019),(1269,1121531562716471449),(1270,4868332964280174423327107244474504),(1271,34155733495849772264980502),(1272,136904768675993),(1273,1585320401323089985),(1274,62870046267194771252543621),(1275,720660062952030231),(1276,9187564047075007660208),(1277,1396151622304178214),(1278,1121531562716569753),(1279,19647258394216945212899348),(1280,972895731307806868),(1281,9076843046387410083975),(1282,1116971880478351369),(1283,124825649627337670324174870),(1284,7822122132367738052740),(1285,140749636509869),(1286,71636566447463096424087620),(1287,16711950549),(1288,12886466733),(1289,1121523316177813670),(1290,117657945956485),(1291,74357239914028594649227462),(1292,972895730301067411),(1293,968374535333134468),(1294,74357239909522245437104278),(1295,100617461899415),(1296,257515709270439689015296950280),(1297,1107994922022486151),(1298,131957435981998),(1299,15237479035876493942822),(1300,8781695141208258961583),(1301,972869339471618183),(1302,2109620688359891957056469400207368),(1303,1387141674538803220),(1304,140754267111533),(1305,77380144799408473029337248),(1306,9076870067985174544455),(1307,1950106471769759797),(1308,972865490711134341),(1309,99516809453721),(1310,8006742712535601127577),(1311,9445602264932722991264),(1312,72844422252376046773010564),(1313,102768140246985460593344580),(1314,132504104657056),(1315,127005875159187),(1316,4464580491881843572758),(1317,14648255077280829849604),(1318,1842018978516606982),(1319,140750441865376),(1320,609134509597110200597730304150),(1321,103366240837765),(1322,1153058959735431356),(1323,1085497268072390820),(1324,906265804603555089398026919989),(1325,7969952822025031950489),(1326,8560320698771720708229),(1327,58337607609947170532606112),(1328,124807187701924),(1329,1477288986652835848),(1330,12101573076290526912520),(1331,124806717800596),(1332,968391031027835033),(1333,9445746394416463446176),(1334,1040432131183132807),(1335,9076662876011016405140),(1336,1031423832416747653),(1337,1108016912255041711),(1338,1107986125795221654),(1339,77380144857964064949264560),(1340,1130504123932049558),(1341,13208337187768912715823),(1342,1040435979809628310),(1343,117659959222405),(1344,1107986125593821247),(1345,9445602261084432236694),(1346,1612345298226176038),(1347,74357830281905344559308966),(1348,954848893111279751),(1349,9076653868811560345735),(1350,1013428677710069908),(1351,12953559214),(1352,9076870068535266418886),(1353,1121500773102297238),(1354,15301517381),(1355,12214345791),(1356,7464206541841990624535445634678862),(1357,93700606277043237369339969),(1358,36574175475913290428973073),(1359,117110136520837),(1360,100617461858437),(1361,131956697145449),(1362,15301812329),(1363,1026920778719633462),(1364,1026937271394050132),(1365,1585320401322909713),(1366,950360136756641924),(1367,77380144799411771899838671),(1368,5192915901098764279178310517956818),(1369,19647295310230786880356356),(1370,990909030103941189),(1371,12987016787981905698841),(1372,9076770979996204851223),(1373,7047444454062500708488),(1374,103366241173637),(1375,3136320334185749331972),(1376,12544240884268098887705),(1377,12101573076292473487368),(1378,27808430103891370167140360),(1379,1032498818955718821412696924228),(1380,9076766473646993752159),(1381,1787959290313760772),(1382,1837530776884428881),(1383,111225344864159682825683021),(1384,1585320401255964704),(1385,348490022356261674841211890294836232954004),(1386,1396149973036507155),(1387,1531277205727518788),(1388,1261054627055607827),(1389,1396161518378606614),(1390,27808430076882417256439828),(1391,5192893615759984128664420453097644),(1392,8117540287063797440645),(1393,1823973793681547270),(1394,12987016787981436035104),(1395,1396149973036711961),(1396,544759510679549847462585974924),(1397,990910679573217301),(1398,1153047413453602973),(1399,8412706206641659478157),(1400,118209782145156),(1401,1396146124343336982),(1402,4464580495730872451108),(1403,544994935452770340),(1404,13208337187768711766095),(1405,106115154485396),(1406,3088665),(1407,4464580457792821968904),(1408,13134568226422474448964),(1409,106115154485412),(1410,1080990919531356334),(1411,230284051016056423103342886916),(1412,85768417288277),(1413,9445723863772332064916),(1414,17247895616),(1415,881519697280694527872081698848),(1416,4464580457792821952520),(1417,13208337187768912502791),(1418,990910129817288852),(1419,14832746653),(1420,108312969494662),(1421,12101532540045589946385),(1422,74357461157846294518423702),(1423,77380144830941916288123055),(1424,3088713),(1425,74357129229057801099329671),(1426,1085497268072390852),(1427,544988887400448032),(1428,72844717400281775747604625),(1429,8892375605650314944687),(1430,8191327264458147291268),(1431,8560329705974331269254),(1432,1062970470016843933),(1433,31435023095294520595759112),(1434,12101532542244747280389),(1435,27203708975707367282163756),(1436,8412688192243149996164),(1437,106115154485421),(1438,9445858997602831007953),(1439,1585320401323024416),(1440,1108018014988058799),(1441,9445858998149767930030),(1442,1477288988867625030),(1443,85767611654165),(1444,1121517267924459668),(1445,29319587351400703724855321),(1446,132504104681649),(1447,9445602263833278390417),(1448,9076798001593969074199),(1449,29319919473846178935898120),(1450,70126220933327874010955926),(1451,869294244891959444),(1452,19647332235249081641074710),(1453,1126020865739563173),(1454,8523395679932774531204),(1455,959366238379032733),(1456,131957436063918),(1457,106397573658627413702639648),(1458,7261894951168312449307894763348000),(1459,1396151622304153625),(1460,130307430326404),(1461,886471457437845056170932953120),(1462,11216124826914795069456),(1463,11437445232199360462895),(1464,51509674068472335329081600336944316420),(1465,9799082121),(1466,1765472634030112814),(1467,99517748903973),(1468,1585320400517718048),(1469,1107989974220161199),(1470,4464580493531580956752),(1471,85771571437601),(1472,140754200223897),(1473,3088737),(1474,1585320401456857105),(1475,1585320401456799761),(1476,515044718053547161499015979150),(1477,100616454529047),(1478,1661864000788758560),(1479,7084410015749225414812),(1480,1153054011127726276),(1481,1126032413833306332),(1482,1126032413363544284),(1483,25233924199),(1484,11363577191111229612061),(1485,1013428677709955220),(1486,1153058959735431388),(1487,633900866833345251671912579269),(1488,7969961814378463568020),(1489,23958855784),(1490,12101532542245754421256),(1491,609136020865042665328319053961),(1492,16711999704),(1493,74356907723996135383269511),(1494,9445746396616225054880),(1495,544997683829129248),(1496,25233924209),(1497,136905708208321),(1498,122113314206227216940310560),(1499,7969961822626344386713),(1500,31133418946813199999303702),(1501,4169428084752130506774),(1502,126458804101254),(1503,609136020532996765652402487430),(1504,9187514495383337353363),(1505,1612350795918622799),(1506,279807698175895011507852148768),(1507,1153047413789147293),(1508,4464580493531446640672),(1509,972865490711117959),(1510,1126025815689494701),(1511,8892375604550803300525),(1512,140754200436967),(1513,27649843304),(1514,34156250045217882449068076),(1515,1153058410315260133),(1516,9076770979996407218326),(1517,1121514519010975892),(1518,1121500773102297223),(1519,1153058956178202789),(1520,9445818464107209556049),(1521,1540287703718486038),(1522,13577312604388730871856),(1523,7464206540028528018035522840608772),(1524,1842020078028251140),(1525,272378244514564324466885181462),(1526,136905372770524),(1527,257522661221316976361771155481),(1528,990910679573217349),(1529,117110270763141),(1530,12101573076290526978065),(1531,1153051262080164028),(1532,1531279404817883156),(1533,29319919527921814218211350),(1534,12617964804669589348377),(1535,1080963974248079414),(1536,16711950551),(1537,3088695),(1538,9224480049372071608498),(1539,1387141674270367764),(1540,990910679573217413),(1541,972865490979594373),(1542,1031424932129742981),(1543,4464580470437675474964),(1544,887312492832915590),(1545,10330415389651731947542),(1546,10330613566177009647636),(1547,14295670941),(1548,1441187618577842208),(1549,12544222866020157857817),(1550,1126036810805813429),(1551,3375225),(1552,8892344075504718160017),(1553,123709488275589),(1554,11363577188362316300317),(1555,2302073),(1556,31435650392699209456427016),(1557,8523368657784919343254),(1558,8117540287062857785477),(1559,1153058958325850269),(1560,22079807592),(1561,326710455309279714537919215163412529332372),(1562,162184005533772),(1563,13577312602188096593959),(1564,1126029663510429853),(1565,77379554490087314904318097),(1566,9076770979996205965462),(1567,1121518367436087446),(1568,74357203029548196576247958),(1569,1396149973036736537),(1570,1153058409375654104),(1571,1121520016569286804),(1572,972894631594926228),(1573,7969880736940317376645),(1574,125358352932996),(1575,1121523315909501076),(1577,8302007727800557535380),(1578,1130525566757953671),(1579,8191327264457945694343),(1580,1441205211435032624),(1581,1121518367436087431),(1582,3468280650073100206105),(1583,1085495068914892964),(1584,9076770979996205637767),(1585,5192913421893696946588765216465044),(1586,132507057561732),(1587,1261025489527685137),(1588,1085495068646285488),(1589,1157546612417249428),(1590,972894631594533017),(1591,118211795460249),(1592,140752254034108),(1593,9445858986603217920155),(1594,8302034753247350628505),(1595,544953148775776264),(1596,1441187618913443865),(1597,9445818463007429755073),(1598,4464580488032076357685),(1599,9445777906967457857696),(1600,8191327264457945718919),(1601,8302007728900203028615),(1602,127008962543797),(1603,1126023616666280117),(1604,1153027620096704657),(1605,140753327849683),(1606,1153040266158547149),(1607,11806425149670294937632),(1608,140754200436952),(1609,9482747976103174529205),(1610,77380439978843247753199768),(1611,12101532537847171039300),(1612,16712122609),(1613,77380144848956864620781744),(1614,968391028141875336),(1615,28254740601),(1616,1062977070777794597),(1617,77380144848956864486310063),(1618,11806353092076257116189),(1619,1585320401323089945),(1620,609136020754362200886062203014),(1621,6973414252596089511965),(1622,25233924197),(1623,9076798003793396162710),(1624,1107986124788383891),(1625,1044962119425228936),(1626,720660063086247957),(1627,7932955736241568268438),(1628,13208620915095327490118),(1629,1153058410315030681),(1630,188022595969049),(1631,1013428677710069956),(1632,127005875388566),(1633,9187523500931043066009),(1634,972885831676248197),(1635,7969961814377993674887),(1636,123160269275341),(1637,1121523864859762841),(1638,435612610616322763330503279049835930656788),(1639,137454792704093),(1640,1837521980522930254),(1641,125906363785364),(1642,15237433991081509568534),(1643,131957436039345),(1644,7121298999746992775313),(1645,544988887064780855),(1646,77379369892027893688828049),(1647,1040435979809603750),(1648,1837528577726980174),(1649,9445854497302006997205),(1650,64080189707046046227693714),(1651,886453928013460644046087569414),(1652,127008962560183),(1653,1842018980395655174),(1654,131956831363177),(1655,15237433991081979469849),(1656,1261037034668236822),(1657,96768164536453),(1658,193520556818449),(1659,13909236889828251312135),(1660,8191327264456335212694),(1661,702645111263600673),(1662,1878117051278311474),(1663,4464580457792821968916),(1664,3800484194429417340950),(1665,1085497815277732023),(1666,9187437930889862357145),(1667,13134550210374361849892),(1668,96725429056282854917668884),(1669,544953148775759880),(1670,1044934630493560965),(1671,544953148775776276),(1672,127555161325577),(1673,1441187619047702557),(1674,65289927183388373549236359),(1675,136904298913945),(1676,1013428127954018457),(1677,116010624778388),(1678,77380476908362390543237292),(1679,9187519004480455884934),(1680,8560329680133324923046),(1681,3763342978061292347396),(1682,8892344074404938121361),(1683,4464580488031270838297),(1684,720660063086346375),(1685,9150287705672744869909),(1686,1044962122512638085),(1687,1153058409375604949),(1688,2398360480549229871108),(1689,594282856124500891624589729940),(1690,609136625549358419929361334407),(1691,75868618608025309768155284),(1692,1130524467044843668),(1693,9445602264932789985425),(1694,123709488275652),(1695,77379554481080115649847449),(1696,12839352759550854438940),(1697,972865490711117957),(1698,116561924366501),(1699,17248952416),(1700,77380144799411771630887057),(1701,123709488275604),(1702,636366469308212113727013699720),(1703,13208413748962577801223),(1704,75868618608028058547224724),(1705,9224398978529316864061),(1706,544759510679549845812714504325),(1707,9224480048822248685746),(1708,140751247286460),(1709,121510263562405),(1710,1612349146651205719),(1711,1540287703248216083),(1712,140754200436919),(1713,97019507005258390101475335),(1714,128106796458149),(1715,1842034374364053553),(1716,812155164550267830263729405960),(1717,7647013178574725916299935062032454),(1718,1031444175731146949),(1719,1153054010523426989),(1720,1044935729871003783),(1721,968358042658717828),(1722,118207768879236),(1723,4464580474287509905430),(1724,4464580474287509880857),(1725,954862087519248519),(1726,1540287703248683030),(1727,107598567378292548068548676),(1728,12148129940),(1729,1819509227992162308),(1730,131951059804241),(1731,999917878961823879),(1732,1153054010523369629),(1733,36573843402994766265679897),(1734,66498779238544706290983045),(1735,75868507887024621969637508),(1736,1261043631469543432),(1737,1261055728781828104),(1738,1585320401457225760),(1739,132506520928437),(1740,8412580093755452072068),(1741,77380144830929270897868983),(1742,86321931657350),(1743,3763342978061292322820),(1744,191870819483724),(1745,28110846098320300186370076),(1746,123160269398222),(1747,59485062437019033853993898491190091780),(1748,123709823656093),(1749,77380144848943670346776751),(1750,102266863714471),(1751,138000991617174),(1752,145686498689028),(1753,126459139006569),(1754,2140065532221906542598),(1755,13577312605488242499632),(1756,136904567357623),(1757,972865490711134343),(1758,7969817686545802666130),(1759,16712130662),(1760,999917878961954963),(1761,77379960327461936544841884),(1762,127555161342085),(1763,140753327849651),(1764,7822122094977765023765),(1765,954848886466486293),(1766,77379554481079565961142425),(1767,140754200354999),(1768,8301994206005082431636),(1769,9187519004480456024215),(1770,9076843046387410722951),(1771,1044962122311327879),(1772,8744801651408284024998),(1773,1783478785128718412),(1774,2398346975799809384470),(1775,11363577191111095369757),(1776,105015844151468),(1777,7969948315126936633497),(1778,11437373172956055117849),(1779,130857387729079),(1780,117661570228361),(1781,4464580488031875031093),(1782,9076766458802244731033),(1783,972865490711109768),(1784,5497674726697110544406),(1785,1391641423861981206),(1786,36573843236354982177644569),(1787,7969952794534355206277),(1788,12101532543345400348740),(1789,77379554481080115716956305),(1790,11363464594522200317977),(1791,116561924366485),(1792,103374594950219900188172295),(1793,7896134314484615553175),(1794,16711999681),(1795,7969961814378463568008),(1796,28715308994614063085436932),(1797,13909236883231651323929),(1798,123709889871900),(1799,72846340961486832753942673),(1800,1107989974220185766),(1801,1819489987679600669),(1802,13134550210374361653293),(1803,968378385771577497),(1804,1842007985816510510),(1805,12101532531250101272584),(1806,11806353092076257017881),(1807,135802303979684),(1808,1387207102594252853),(1810,1121523864993980569),(1812,162179173105668),(1813,7261360160768925103067105236926468),(1814,15384967400829514850329),(1815,8412674680344354005173),(1817,7969952812676565639318),(1818,7969714099905612619911),(1819,1531279404348096532),(1820,421967249968925371922678417641454482661380),(1822,15385039467769401614361),(1823,32644834507279763107323974),(1825,11806425149670295044141),(1826,13577312605488242360365),(1829,12986944723789992796192),(1830,13134550211474074664996),(1832,3763397025106856566790),(1833,1441256888481579040),(1834,1477237858758156356),(1835,129757473153181),(1837,15238406774100727439415),(1839,13208337187768711503919),(1840,7969952790685863182469),(1841,111225344837124888237309997),(1842,126037453485805520191979605),(1843,102770058298488782395449373),(1844,14647097629632178044934),(1845,4464580488032076111892),(1846,1012738319093439253095324467204),(1847,103366241173677),(1850,84122438541444),(1852,824256599484973158),(1853,4563940823760152959125989561450524),(1855,99516070412316),(1856,74357498236005667501957255),(1857,106115691372716),(1858,9076667379610442629270),(1859,74357830277398994273820838),(1860,141303418191936),(1861,851280389426561052),(1862,1026942217787015196),(1863,217707664891948),(1864,106112804634676),(1865,255033179546521786635035754500),(1866,17247764544),(1868,1819489987813892140),(1869,16174760113),(1871,1819489987679658030),(1872,8264952076524132671509),(1875,5497674726700801859609),(1876,123708011618457),(1877,1261055727976554521),(1878,27203708975713965157335084),(1880,125906699346101),(1881,125907370434662),(1882,1031440876592210085),(1885,1153045212618481821),(1886,1153058409174171829),(1889,132506655170724),(1890,9261373543017250349228),(1891,15101305038),(1892,1044962118283944007),(1893,1121523315171057814),(1897,1112516666678870180),(1898,9076694401208206639236),(1899,1035927981732978822),(1900,136905708314840),(1902,77380144799410672119685280),(1903,140754200338615),(1905,140754200477925),(1907,70126110063690805182513317),(1908,140754200338648),(1910,12483698833),(1911,1085493419378966692),(1913,1153042463839199385),(1914,1085491219885859022),(1916,2361457992901016723484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722851,get4 s2722851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18f424c833f15a5 0x16fc19fc7970a22 0x2b4e0ed87b68f2f 0x30cc33a47978f2e) (w 0x157c4b98d510a26 0xcfa619c21d0a22 0x15c3cb8c3315a6 0x1e5436481470932)) (q (w 0xcfe41f88531762 0x363449080731b1d 0x3a3a039c5110336 0xc9c354891b052e) (w 0x38820edc1db00e6 0x9b418782351d3e 0x21040ac842b19ae 0x16fc6748de7160a))) (q (q (w 0x1a8434d821d03b6 0x13402b80510f6e 0x1e5436486ad028e 0x12644298bb10b72) (w 0x1f9419f86930c7a 0x32406280b50372 0x246a0acc2ad0172 0x202a0edc1b906aa)) (q (w 0x202a0acc81b02b2 0xcfe3f2883f1ba2 0xcfc428811102b1 0x56615680c5016a) (w 0x367c67b83b91ad1 0x2e406480b5027e 0x45c17d87930e3e 0x1c046f2835b057a)))) (q (q (q (w 0x1446cf413f8f2a 0xbec1ad813f028e 0x1e5438086c91bca 0x214c40d8bb10b72) (w 0xaf408b80b90192 0x3143f285810a22 0x36a441f413f855a 0x2a6a19fc7e50a22)) (q (w 0x205c32387950e02 0xbcc19f813f109e 0x20a415680c502b2 0x170c707413f80da) (w 0x206a0acc0570f6e 0x5643ca86c91b26 0x214c3238da90a22 0x31409f87e50a22))) (q (q (w 0x1b4414883f055a 0xcc2088b06827f 0x329c0a3853f1b2a 0x4440dd886b197a) (w 0x32419fc499116e 0x1e54364813f055a 0x1e4c3a8878910de 0x1d4419f413f8c8e)) (q (w 0x4fe09f8852867f 0x3b2c10e8ce90555 0x13402b87b70b8a 0x1d541d886c9028e) (w 0x126445b853f13be 0x27e2155c1bb0222 0x17046c482a70bee 0x11244d788510f6e))))) (q (q (q (q (w 0x20fc1558437088e 0x144405a813f189e 0xaae15680c50fca 0xcfe3638965067d) (w 0x1d1c1dcc8a3121d 0x202c15e833f0dfe 0x313c064883f0556 0x20a415680b5027e)) (q (w 0x2e0c55b413f80da 0x4fc3fc42ab9762 0x1a6c0908a4a827f 0xcfe00982da855b) (w 0x236a09fc13f0f9d 0xd5473d441189e2 0x4ac02f88f102ca 0x1f8c3f085b90b83))) (q (q (w 0x24fc66047978012 0x1e5435682dd0576 0x25f2490c2f30c8e 0xaec1aa8165035a) (w 0x24660830500be 0x1324197821d127a 0x1e5c05a80df01de 0x3ac07780df0992)) (q (w 0x1f6c19789208f2f 0x3bc0758797107a 0x36f23cbc13f016a 0x8c0c9483d83ae) (w 0x11bc41e87e48327 0x20f628284c90922 0x16940d9891b10a5 0x337c5d58355165e)))) (q (q (q (w 0xcbc31e8499043a 0x1244318862d107a 0x291a41ec5050992 0xb344e74921824e) (w 0x49418786790cea 0x4fc41e883e824b 0x2a3c16247978f2e 0xb7241ec6891506)) (q (w 0xaec31588411aa6 0x248c1858305197e 0x1324282863d043a 0x1e5435680ef016a) (w 0x78c41e49cf8c8e 0x24f428289cf1032 0x20f609f879701de 0x273e264863d1755))) (q (q (w 0x18c44e78cc50011 0x13245cd8a8d08de 0x145c63a881a939f 0x24f40f18c4a93f3) (w 0x21bc3c486471032 0x273c08289f9093e 0x20f45468b9b08be 0x1e5c09f85050992)) (q (w 0x20f607780088f2f 0x1e5c41f49cf81be 0x284415c47978ff2 0x202c1978c068573) (w 0x191c3ca86ad0fca 0x2a5c447880a948f 0x3ac5238852911f 0x1c044474a47816a)))))) (q (q (q (q (q (w 0x39d2447c6470f2a 0x2e6c0b1846f198a 0x13243cb8a47151a 0x1fc0464a47827e) (w 0x2a6e34482c49507 0x36ec569c1e31035 0x37c52384c90012 0x582582c13f01de)) (q (w 0x291c5828ad30992 0x214a523c7f9027e 0x206a3cbc797111e 0x221416e83271536) (w 0x1e543c486ad10de 0x52c4fc88530c8e 0x4142648505016a 0x1e243238852911f))) (q (q (w 0x117c4fc849f10de 0x14143cb888f151a 0x291c082813f0992 0x3bd23cbc83f0ff2) (w 0x14142ac8bad0e4e 0x20da447c6850992 0x87444788430632 0x18f434285050b86)) (q (w 0x1e5c09f84990633 0x202c51b8ad2906f 0x223c32388370f2a 0x1e5e429813f0f2e) (w 0x20fa41bce830e09 0x32fa3cbc7f90f2e 0x64c49e4843875e 0x259c24b816109be)))) (q (q (q (w 0x2ea20c9c0eb032a 0x20a409f87970996 0xa0c54744df80da 0x123a3cbc38f0722) (w 0x12da4fcc4fd08da 0x3aac08a86c11206 0x19b46034115818a 0x160c324466d8286)) (q (w 0x21bc66a878b0946 0x14e22c1c6f11206 0x28de272867317c2 0x1afc481886f1275) (w 0x44406281430d82 0x183464f874c9277 0x19cc1f585f9146e 0x2251bc4fd0a1a))) (q (q (w 0x124424b846f0e5e 0x2d40f78979146e 0x48c2c182dd05b6 0x126445b82f3057a) (w 0x18c41834583864e 0x8c458c84930c46 0x2444093814f0296 0x293c741821511e2)) (q (w 0x24ec3e785831016 0xd1c54787e5036a 0x126445b83270692 0x2dd42c4414f856a) (w 0x5ac30b8db50d72 0x128c24f803700f6 0xde0da81ab034e 0x414185820b144d))))) (q (q (q (q (w 0x1b4c4378761006e 0x112429c87550e92 0x187c31583eb081e 0x92c27284fd0a1a) (w 0x340c741867d0cee 0x77c3db8deb1016 0x1f3c47483550722 0x22dc30081b51a4e)) (q (w 0xde2d882b50932 0x6ec67f80b511f5 0x19e43e786290222 0xdc3f285111de6) (w 0x2baa03dc14f0b62 0x221424f82dd08be 0x1ee03d884c829f 0x267430685db1bb1))) (q (q (w 0x42c4c6416b8b86 0x139427e850d0a72 0x160e0918a48834f 0x293c10a8e831479) (w 0xd1c54785831016 0x1f942d883b7006e 0xad424c88b71282 0x48c4c08746806f)) (q (w 0x187c7434583857a 0x23ac6b78803117a 0x33bc5e94803868a 0x229447487cf06aa) (w 0x217a47dc3450b62 0x1d240a181a7016a 0x1f3c1aa8cef0d7e 0x229415a85c311d2)))) (q (q (q (w 0x23ec42683450a5e 0x1f940da852f0246 0x396a0d3c7f911ee 0x9141b548fb90e2) (w 0x132c5d9493b8486 0x26062f283ea92f3 0xc1c184820b0d75 0x26363138a548d77)) (q (w 0xcbc06289c50291 0x289e2888c2e938b 0x176c5f684870aed 0x261e2658986946f) (w 0x35b24f0c9e107bd 0x28f65ce8b910cbe 0x260c17d86170ed1 0x260e02b87b68ed3))) (q (q (w 0x1da65f7861b0ed1 0xa2420683ff03d1 0x9242f4822f0712 0x198473782e9118e) (w 0x307433e82c50c56 0x7a61a284090ca6 0xbac121862b1a39 0x195428684891b02)) (q (w 0xd1447b840903d2 0x78c44741e9914a 0x291e314848e881b 0x36aa524c42f0c21) (w 0x2b4e19c8a8f169a 0x1d8a575c1ad1be1 0x24a467f4763951e 0x1e5438081171bca))))))) (q (q (q (q (q (q (w 0x277451e49298c92 0x3a6c6518248960b 0x176c313866112e6 0x328c5474b198b92) (w 0xc9c6fa4b2f856a 0x2e4651386790fca 0xfaa0e1c1c318cd 0x1c9c4458bab8bc2)) (q (w 0x1e2c552864897a7 0x14b4229854e97c3 0x1414264872707d6 0x364a5f6c4990f9e) (w 0xedc4264bef80ae 0x364c3f284a302b2 0x145c693811102b3 0x1e2443787950d92))) (q (q (w 0x2fbc3db4c1d8c92 0x138c18d83531842 0x2e4c33c85e3183a 0x206c282865f08da) (w 0x19243ca86c90ff2 0x17ac6ae884c86a7 0x2fbe63486110b86 0x114c5c986611d36)) (q (w 0x1d841a983eb0bc2 0x211c55286490f12 0x2f4a1a9cbed0a0a 0x2f4e28284c901e2) (w 0x18642ae8d9f05f5 0x380424a83930aca 0x51c05a80c3016e 0x1b24380811719fe)))) (q (q (q (w 0x21bc3c588630f2a 0x52260ec6490f12 0x125405a82e710f2 0x202c5f98215075e) (w 0x2e4c33c85d1183a 0x14141f3865f08da 0x23dc3f282a104da 0x2a9432487950d92)) (q (w 0x114c5f74879908e 0x1d8443c83eb0bc2 0x1f3c0e286490f12 0x206c55287e517a6) (w 0x22f415088f7108e 0x1dca43cc5051ade 0x339c13c85f10db6 0x15741db8d5d150a))) (q (q (w 0x4844058319109a 0x21bc3b0814f0246 0x19243ca87890d5a 0x2a943fc8517065e) (w 0x153c3f288471036 0x1264264888f03ae 0x113c20785050c02 0xc661db8e0a829f)) (q (w 0x145c088811502b1 0x15c61087b6822b 0x1b246938d930fca 0x21bc08a86490f2a) (w 0x19243ca87890d92 0x141440d8aa50ff2 0x2e6a08ac14f0f9e 0x132444e80f11c5e))))) (q (q (q (q (w 0x1364525414f8a0a 0x1dcc3718be91cda 0xe5c2f887710ef2 0x15946af889b073a) (w 0x1e24431886f0ec2 0x15741db86490f16 0x170c42387cf109a 0x184430985d10b4a)) (q (w 0x22f413682a10bf2 0x35bc227840f0c02 0xf942828115029e 0x14146048842822b) (w 0x56658c8a3c829f 0xfaa26cc1170ed1 0x78c2ac811d191a 0x2a0a08ec5050992))) (q (q (w 0x34fa2fcc00900b6 0x119c4a547698992 0x210e6be8d5f1786 0xd243cd80c50fc9) (w 0x2bac42f48f7864e 0x1f92541c7f909e6 0x2bae4058ebb1d56 0x3942048a8b0011)) (q (w 0x180c59d8bf314f2 0x3a441a288eb058e 0xba253cc7f91016 0xd1447582010c56) (w 0x3140ee87e49517 0x3ea494c9290cb6 0x1da408e4b198146 0x17a45fb411d8a0a)))) (q (q (q (w 0x1e1c31583451cde 0x132c4704bd38a0a 0x2fce265865897df 0x32fa60ec629029d) (w 0x323460e4c218c52 0x219259ec505167a 0x187c4414c33876e 0x14146318c469107)) (q (w 0x1c444fc4c47898e 0x15bc61047118cbe 0x30862828bf70cf2 0x35b44c08c8b197d) (w 0x308444149818a0a 0x220e26385050cf2 0x30863a3861b1af9 0x35bc45e4c4b8246))) (q (q (w 0x314615b8238989f 0x3b1c1f5865f1725 0xad46348615089e 0x2912631c5db0b92) (w 0x22dc0d34c6783be 0x13c42a041a78932 0x92264fc4411917 0x30c58342a7854e)) (q (w 0x21f60e3887c8187 0x1f923a2c7450fa1 0xa8c69d47d1836a 0x2dfc74587b91d06) (w 0xd1c1a481b50376 0x291c33c4ca3951e 0x30e43148aee948f 0x3ac0ea8d330336)))))) (q (q (q (q (q (w 0x3a62577c3490a22 0x329e1bb8373052e 0xab2645c4451915 0x13da156ca4b0236) (w 0xef444d44f79b42 0x27dc24f4a4b8bda 0x185c06c84a293ef 0x14ea65fc859076e)) (q (w 0x1d8a66bc51909d2 0x10dc27286130bee 0x33de343853f0a76 0xde343803700f5) (w 0x213203dc687034d 0x6d467b4037806e 0xde01b85c30fca 0x1a1c15a894100f6))) (q (q (w 0x192c3c98751034f 0x34ee5d788509a3b 0x3474577caef0fa2 0x14ec2748acc9a3b) (w 0x33c0f94d3f8a7e 0xad44a0803683e7 0x192c3c987510d0e 0x1f9c63383a0806f)) (q (w 0x192c3c98751006e 0xde68e852f114a 0xe441c78289151d 0xacc03381df012a) (w 0xe861b68ca28513 0x6b41d08c8916fd 0xde01b8aee8743 0x1e2401b88fb1035)))) (q (q (q (w 0xdc40d4aef8c96 0x7cc156872498cf 0x1e543568cd7108e 0x1e24437878b10c6) (w 0x1d4429f84391b2a 0x3502644c64b0f26 0x32fc23386d90e46 0x1c8e3b0886f10b2)) (q (w 0x2134395c5c30e55 0xadc0338c890e46 0x1e24036880b0f6e 0x14fc224853b15de) (w 0x322632587930ea2 0x3222651ccbf1099 0x328a644cc670382 0x1c9450f86db0836))) (q (q (w 0x1fe2651c80b0ff2 0x10e465184e91cfe 0x7044e889f31b2a 0x1d844378c671912) (w 0x192c3c987510f12 0xd6c64749d195de 0x27ce3908ca71c26 0x3ac0e9846713ed)) (q (w 0x34ea4fbc7e109ee 0x24f40b14aef93a2 0xaf419f88f498cf 0x1e5435681230f3a) (w 0x1e24437878b10c6 0x2c47a433f8c96 0x1fec0ae8105127a 0xc9c3a283b3067e))))) (q (q (q (q (w 0x3ac03980671ad6 0x1f543d484470a22 0x6d40df8813102e 0x21bc3c588630382) (w 0x274401b864b0f12 0x34ea01bcaef035a 0x1ce47d881b034e 0x1e2219fc68718f5)) (q (w 0x192c3c9875100e6 0x206a3a2c1b500e7 0x1e4c3a881c1034e 0x3bca0d3c0730c96) (w 0x1f8440b8b0d0a22 0x111c54c85368f53 0x1b7c3bc85f30f52 0x119c1db83b30426))) (q (q (w 0x128c17c803d04ee 0x48c66a849f110a 0x69c2b1886f0382 0x1c043c4874500e6) (w 0x1df43c987510f2a 0xf601b864b0f22 0xdcc170827116d9 0x1ce1978995019e)) (q (w 0x33e3f387f10fe5 0x206c06780730559 0x1c9436f86ef197e 0x1124274833f07c6) (w 0x14ec6ca84370872 0x1ab438784990a7e 0x1e243b0886f0f2a 0x172432587930ea2)))) (q (q (q (w 0x1ce300859d0bb6 0x1ca067c6870741 0x1ce01e8037036a 0x1ce03981b51a75) (w 0x69e40588911099 0x69a156c2910e6d 0x13dc233849f020a 0x14ec6ca84390e46)) (q (w 0x21bc03684990a7e 0x192c3c987510f12 0xad44a080ce834f 0x69c40d80cf8d0e) (w 0x69c0e0803d00e6 0x27da0d3c073007a 0x10e422487b300ce 0x14fc29d8d95175e))) (q (q (w 0x69c03987a88743 0x17ce759880a88cf 0x4e610f80ab0271 0x35ac1d883b70be5) (w 0x14dc27287e501d6 0x1cc01b8467088e 0x192c3c98751007a 0x1cc0d383a10382)) (q (w 0x1d443c4886f00da 0x204a01bc64b0f26 0x9e45ba403d914a 0x1ce6ae8a850dc6) (w 0xda0d3ce13194d 0x111c42840378a3e 0x119e64589f28743 0x1a8a377c1171825)))))))) (q (q (q (q (q (q (q (w 0x128a391c0c90172 0x327c6ed853f07a6 0xf4e00680b70d36 0x1f3a3a2ccd708cd) (w 0xef46d147a9806e 0x21bc6938cbd10d6 0x14ec6ca86490f12 0x19243c987510a7e)) (q (w 0x21343fc87a900da 0x201bc037027e 0x3401983d308d2 0x51c0a1849f0946) (w 0xda1e9c111077b 0x21bc1e940378a3e 0x1a1c47443d38f12 0x2c0a234c3450c06))) (q (q (w 0x1b241e9449f8402 0xdc03682d50f2a 0x1ea432587930ea2 0xde3d481bb0a3e) (w 0x22cc67b43d38b62 0x126415a88b7109a 0xf4c42880370b4a 0x1ea640d80370b72)) (q (w 0x1ece01b8bff19b6 0x1ea401b8cdb154d 0x144469b8c388fcf 0x2d4193832f0fca) (w 0x1ab415e88b905b6 0x157c4b986470f2a 0x7bc40580370b4a 0x1f9c2ed884d14ae)))) (q (q (q (w 0x1ecc3fc83d30f52 0xf601e87c68f53 0x365c3df834514c1 0x16dc01e859d0402) (w 0x1ec40d403d8a5e 0x336c3d4880b05aa 0x1ef42ce8aa680f7 0x1ee3d4803700f6)) (q (w 0x21bc36487510779 0x191c60f87950f26 0xb54036851f0222 0x205a03dc7a900f6) (w 0xef667685b9114e 0xdc3d4c5b910a1 0xf4c426407b80f6 0x1ece552803687a7))) (q (q (w 0xad4343845b0721 0x5fc61c87d488b7 0x1e5435682db064e 0x1e1415e86471172) (w 0x7bc1d2845b0fd2 0x157c52b89730aee 0x12643d985630bb6 0x1ec01e81ad0b4a)) (q (w 0x1fea0bfc3d3006e 0xf409f817f019e 0x6ec1e9807b006e 0xf603d81c100f6) (w 0x2a8a067c5b70fb9 0x1f820bfc037007a 0x4e411c445b8b72 0x1d403382b302ba))))) (q (q (q (q (w 0x66c0ca8c390bca 0x144407583491a6e 0x25cc40a81b508b6 0xef42af8d2d027e) (w 0x169424c83d302fe 0xf403d81ad006e 0x2c7a01bc07b0382 0x333201ecc4f0542)) (q (w 0xcbc4d04075818a 0x1f3c3fc80c50c8e 0xf4c3f887b280f7 0x148a09cc0370932) (w 0xd94436417f816a 0x21044784195912a 0xf2c023841b027e 0x1ecc6f38ce90856))) (q (q (w 0x126401b813907a6 0x4e60d6891a806f 0xdc40cf81a30e51 0x23643e7437186ee) (w 0xf4e01b883e877b 0x188c547837916f5 0x4545f647298c62 0x103401b8e890f0b)) (q (w 0x4723d9c3d30f9e 0x1ecc24c881b0d12 0x24a208ec7cf07a6 0xaf46f2835511ee) (w 0x19243ca87010a0a 0x1b2415a8aeb0f67 0x2a0a3dfc6490f2a 0x1efc3eec505022e)))) (q (q (q (w 0x11a440547e19b66 0x1efc3f087e78ff2 0x3a241e9811d1b66 0x2e423dfc81b006e) (w 0x1a2428287b309ea 0x1a2457544f5857a 0x13d432187950d92 0x1ece34487dc89eb)) (q (w 0x1ecc344850514f1 0x16cc08e83d309ea 0x31467f44f58f7e 0x13d627a881a8f67) (w 0x344a3dfcadb1af9 0x2d140b147dd865e 0xedc3df8b9b020a 0xd74264806d077a))) (q (q (w 0x1e2443787950e02 0x31f432587930e3e 0x1e123dfc3d309ea 0x45443c47858d0a) (w 0x1efc3e747e18d0a 0x13d41b687848f7f 0x117c604478587a6 0xc14082893f0942)) (q (w 0x202c1db8a850416 0x223f4c4c90a0a 0x17040eb89671816 0x170626487dd0fca) (w 0x227450f86230e61 0x1fc628287f9077a 0x1d842e083550fd1 0x1e543c4870f10de)))))) (q (q (q (q (q (w 0x211c40587f10c8a 0xf4c27a806d10a2 0x36cc3e787850f7e 0x4543f083528f0b) (w 0x13d41e9868506da 0xc6618c864a822b 0x69a1a9c0551669 0x1efe0e289bf15c6)) (q (w 0x1fa61db8d5f1c55 0x12523f9c35d09e9 0x9041c9865d19fa 0x17540f882d71602) (w 0x32f41ac80b507ee 0x292c2ae88631cd6 0x397c282886f0f16 0x192c3c487610aba))) (q (q (w 0x13d408a85b307a6 0x7c608a88510f0a 0xd6405a8b7707ed 0x292c1638e6b197a) (w 0x7c4428880b0ff2 0x1d844378e5f0fe6 0x1e2c431855d0f12 0x1e1408a85b30c96)) (q (w 0xb641fb41f189ea 0xdd448d8a7b0652 0x1c3c0dc8e6b197a 0x21bc3c588630f2a) (w 0x1e243b08a4b0aba 0x4542d988510c96 0x9060f884f50f0a 0x246c1938ea711fd)))) (q (q (q (w 0x1fe460b87e5038a 0x7c412083191016 0x4542d984f50f0a 0x5645ca4115908e) (w 0x351c41f81f18a0a 0x31fc2ba86748483 0x2a3c32f871113f2 0x1da463a8a9b0a5a)) (q (w 0x206c3e784c903c6 0x126474a883f0a0a 0xc661ae82d7806e 0x59c0b280ef127d) (w 0xfde264806703c2 0xc9c3f281d70325 0xa640de8371132a 0x202c26483f70f6e))) (q (q (w 0x90418c87cf10a2 0x19143ca870f006e 0xf4c282811505ae 0x37ac2e0880a8327) (w 0xf4c0c987cf10a2 0xb5c32287950e1e 0x33b401b81150482 0x64e08a80370482)) (q (w 0x1d8450382f50b19 0xb5e34281f08483 0x305c193891d0fb5 0x3c417888110832) (w 0x1f143f78201114a 0x4542d881930ac6 0x3aa440b42f5806e 0x80468d43198fea))))) (q (q (q (q (w 0x13241de87f9151a 0x45417a819300da 0xbd63448a8a8327 0x2c120c9c1930f9d) (w 0x1bbc3f243719936 0x23dc32d81ad03ba 0xaf46f283551036 0x19243ca86c90e02)) (q (w 0xfdc575881a87ef 0xf4c28280371d2a 0xfde32487950d92 0x206c28282f50ff1) (w 0x4540c983f707a6 0x4541e982d719da 0x106630b87e887ef 0x308211fc2bf047d))) (q (q (w 0x106227ac86f022e 0x364c6be805100aa 0x1b2438084f50222 0x1e243b0886f0f2a) (w 0x33b40c983f70c96 0x213408a83d305ae 0x64e45587be822b 0xde01b84df0229)) (q (w 0x1d1c48e82bb12b9 0xfde32287950e02 0x18a42f48d590929 0x2c2c643867d04c6) (w 0x10662828689068a 0x13d657189d90d41 0x2252296c247189d 0x1f84401844f1bd2)))) (q (q (q (w 0x26742e18499007a 0xdc6b781150a5a 0xf61e986850a0a 0x10640d681111be1) (w 0xdc1e9881b09e6 0x2b7a08ec03d023a 0x1a142828d6f0b86 0x1f941fb880a8833)) (q (w 0x1f3c078849b0fe2 0xdc16a83d300da 0xc9c09c43f7823a 0xf601e88508273) (w 0x45c3f281c50325 0x134c3df80008a5b 0x6e4700805515aa 0x45c6c9852306ba))) (q (q (w 0xdc16a806d007a 0x1e5436487010e1e 0x474325878910de 0x18f4708400187ee) (w 0xcf44ce880b007b 0x76e19381db069a 0x40ed88ff1015 0xfdc08e8037022a)) (q (w 0xf610e803c8003 0x1e54364817f0001 0x608e83f70c96 0x45424c8419006d) (w 0x60008aa307a6 0x47633d857505dd 0x117419c806712e1 0x5fe2ac8a9b191a))))))) (q (q (q (q (q (q (w 0x246b6821f078d 0x2e6c311846f08da 0x16fc696855f151a 0x8d20edc4c901e2) (w 0x924501887b0502 0xbd440d4281933a 0x41e980370a0a 0x1b24437852c85eb)) (q (w 0x1e543c4870f0e02 0xd3c3e788511762 0xf1e4a7880b04da 0xb2c16482810011) (w 0xf1c08e42818c4a 0x76c2828cd31a6e 0xa041e982d705ea 0x25cc01b8201190a))) (q (q (w 0x42af85bf1a5a 0x18f4319411d822a 0xa042bc866b078e 0x157c2df89730402) (w 0xb5403683bc8503 0x2ec457e89be878f 0xf1c08b88510fca 0xa04758880b016a)) (q (w 0xb5c08e80f7090a 0x76c2df8c851a5a 0x45400083d3006e 0x72c2ca400185ea) (w 0x19c42484037865e 0x195c08ac623118a 0x27ca08ec0f10996 0x312435e41db8e1a)))) (q (q (q (w 0xbac3188a5b0503 0xbd607884cb05e2 0x248a1e3c0490609 0x242458043d3894a) (w 0x2e9a1fbc39917f2 0x17d4548441988e6 0x121622f84b888df 0x50a252c94508fd)) (q (w 0x32434d44d3819a 0xe241928b4c8a47 0xcbc4d086488a5b 0x12ac51183ca8b2b) (w 0x166c2cf830b0bea 0x17561418a3e8b83 0x2ac18d818d02e9 0x1e1a32dc679031b))) (q (q (w 0xf3232ec65f07ce 0x6340ba84b1000e 0x2c020bac6790636 0x31cc492418d9746) (w 0x1af627d865f0aa6 0x32ba377c06d1069 0xfa40ba863b0cb6 0x249427d85530cbe)) (q (w 0x5d603688350d7a 0x196e4068001101d 0x62a35ec5b90f65 0x11b454684e30636) (w 0x19e441484fb0cbe 0x5d427d85530cbe 0x51c5a883de82eb 0x1e543c986c90e3e))))) (q (q (q (q (w 0x16e45ce88248317 0x2e54416431b9552 0x138e2dc85b71062 0x1c4640d88551015) (w 0x922270c65f09c1 0x19e23c2ce83163a 0x12e41e68785068e 0x1c05581730162)) (q (w 0x13ec1f481dd09c2 0x11c432f863f124a 0x19f23c3c6890a4e 0x1e143dfc5e3068e) (w 0x5cc05884b9079a 0x117427080070156 0x11c431f83e707d2 0x13ec2aa89250f1a))) (q (q (w 0x197c61786890a4e 0x2c63c384fb0d12 0x5ce3f5806d0fd9 0x8e411885710411) (w 0x138e2718b1089c3 0x1b0471e85cb1059 0x19e440e83270292 0x20cc50786390ca6)) (q (w 0x1f0c062805709c6 0x23ac3f687d90f5a 0x1a2432f80b109f6 0x138e0f181e5035a) (w 0x1f5a2b8c0570f55 0xc6c0b987c11a4e 0x20a20b9c06d0002 0x5cc18dc853141e)))) (q (q (q (w 0x13ec47584e300da 0x78c344865f0162 0x5ce3448a4e8163 0x2c63448ebb0162) (w 0x283c271c00110a5 0x1e1e46383888f0b 0x11a459d84091d09 0x339405182c7068a)) (q (w 0x1e163c288288fc3 0x12ec61180fb1519 0x372458847ef88d6 0x26023f8c1ad03ba) (w 0x12ec6118b2d0a52 0x1fd641987f388d6 0x2a3c48881050d79 0x6b475d87d906f2))) (q (q (w 0x1a240f88831149e 0x1e1a0f8c49f0fda 0x19e42f386611d06 0x1fcc3e181f117ee) (w 0x1e1405886890fea 0x20d20f8ca0f0a0a 0x35645e946bd8f0a 0x11a6344834508d2)) (q (w 0x14a41bc8d5907d5 0xb3c0988dc10612 0x11a475d8a4f0fde 0x1af431f84bb1a7a) (w 0x7c6058868903e2 0x293c2b88aa90fe1 0x209c3f5878d0d12 0x16e458844699802)))))) (q (q (q (q (q (w 0x11a463188250ae2 0x209c52781ad0f1a 0x1f5c3f580c51802 0x3a12234c6891d76) (w 0xb1c59d8ce50262 0x18fc75d84690ae3 0x1e140f8881d0f82 0x18fc2b841f18d12)) (q (w 0x2cc1b2817888d3 0xb3c23981310612 0x16cc58841798c7e 0x98c688457190a6) (w 0x179c68185cf0ae2 0x14a425985490cfa 0x300431f8a1d0092 0x3aec4c48a4f035a))) (q (q (w 0x1342b845b38d12 0x179c68185cf0476 0x18a4556867703f6 0xc2c1bc837b0b66) (w 0x18fc66083091d0a 0x262452781ad1802 0x2c43448ebb02f2 0xde44888a8e8ae3)) (q (w 0x245452886788b67 0x15c431586310b66 0x15c63448a4f0c7e 0xc0616683010f0d) (w 0xc961c48325118d 0x12bc31985910ac1 0x164422f89c88b23 0x98c1198231009a)))) (q (q (q (w 0x3a0c1bd83030bce 0x19e42728549064a 0x6b431f8677122a 0x2c475d8177149e) (w 0xc063448301020a 0x240fd801904d5 0xe6453240198cd2 0x192442287b5109e)) (q (w 0x1b14363871d0f26 0x169402683258282 0x179c1318dd90462 0xc0c00c867d0ec6) (w 0x231c1c483671d06 0x1e3460083010cc2 0x3aec4c48a4f035a 0x5e409981050d12))) (q (q (w 0x15c405886891d76 0xc06215828e8033 0x152425783eb085a 0xfaa1bdc5090a86) (w 0x12bc2a7842107fe 0x15c3cd87a48b23 0x17941928669940a 0x164429483eb0bc2)) (q (w 0x16466008dc50b4a 0x6b42c8806909c1 0x22270c37b1312 0x8e22c8c5a51b8a) (w 0xc9235ecdc500d2 0x2c02192cb4119d2 0x2841cd47858732 0x1ac1dd84eb08f2))))) (q (q (q (q (w 0x112c532840f1442 0x17242f2884f07d6 0xc944258785108a 0x190c3fb87e30f6a) (w 0x218c38e87930d7a 0x1afc36286c70d9a 0x164433481410d82 0x371c2e884e10956)) (q (w 0x85418382bb06f6 0xe04547872904da 0x64193834706f2 0x5e42b881050266) (w 0x6b423480ff1312 0x1a2475d8a4f0f1a 0x18fc0f884770162 0x15c58840199802))) (q (q (w 0x10ac308406b8b72 0x6600c87ce8143 0x174438c88630f09 0x15c1cc867d14ca) (w 0x20c4416882f0a92 0x3b7c70288e10b4a 0x293c31c86531ac2 0x1b43c687ad0d12)) (q (w 0x340c03588308163 0x20cc52781ad0f86 0x1f0c063806a81ff 0x2c42035c06d1066) (w 0x1ac4188d9b0b4a 0x15c07f867d0a96 0x1e343d68a4f035a 0x1a2475d87d9018e)))) (q (q (q (w 0x1b43e180b11066 0x1f82035c01903e2 0x8ca058cafb093e 0xb840f787b30b4a) (w 0x3fe0a186c11206 0xc1c10482cf1269 0x3fc41986391dbe 0x16cc10a8105142a)) (q (w 0xd1c1bc8381151e 0x2c43f6806b064e 0x293c3ec81ad018e 0x1a2400c87c31d76) (w 0x660f8806d08ee 0x19f424085d10d49 0x5ca035c8af10c6 0x168a00cc01903c6))) (q (q (w 0x2c631d84af0c5a 0x12ba07fcc0312c1 0x5ce2bd8ed30c5a 0x30ea0bcc42107d5) (w 0x33cc03b41f18a52 0xa243cb8abb08aa 0x25040b38347151e 0xacc0338391071e)) (q (w 0xfaa144c1e30d12 0x35ec0a683cd02da 0x130c2068a4102d6 0x1754123824309e6) (w 0xa741c7828b1282 0xfaa0a6c1e30d12 0x53422e8dcd09f6 0x53634484c30512))))))))) (q (q (q (q (q (q (q (q (w 0xf6a0b5c79d10a5 0x1ff44c9816d9862 0x26440b643259012 0xc940b587f70fd6) (w 0x189c2cd85a50b7e 0xc9c2ea84f30032 0xa741c7828b0722 0x19d421b81e30d12)) (q (w 0x226425a8ba70762 0x4a46f78473009a 0x373464683ff0202 0x2e0405a814d0a12) (w 0xa744a084c309e6 0x35ca080c1e30d12 0x130c08081611796 0x33cc6a1410183c6))) (q (q (w 0x1a2414e85d50202 0x5d2080c4c303c6 0x2a3c535414d8a4e 0xfac0f186890986) (w 0x130c344814d0202 0x16940b98aa28203 0x201c518816882d7 0x4140b58d770f4e)) (q (w 0x5ae42983550962 0x1fdc18c81690f49 0x2e0400c836d02d6 0x14146f1828909e6) (w 0xe44148838b175a 0x19dc2e88a3307ca 0x14a40f185570842 0xc8434484c30202)))) (q (q (q (w 0xe2c6a18025118e 0x4b454780090722 0x155c21084b10252 0x40429481e30d12) (w 0x175411841698986 0x1946a18025053a 0x4b4094800902d2 0x14a42ab84210962)) (q (w 0x1a2426181e30202 0x4d600181348203 0x50a0b4c5af1bf1 0x13620b5c147001a) (w 0x3b120b6c20f077e 0x4455f41738b86 0x524241847f005e 0xcc2c541758286))) (q (q (w 0xa266a781470062 0x22fc3238c0315e5 0xb0c01886f68633 0xbe417e816b028e) (w 0x1c0456a86c90632 0x12ba018c6470f2a 0x1ff217ec6250c62 0x203a192c7ff00da)) (q (w 0x17621bdc65b0076 0x2b3a1c5c6eb0ede 0xa2c45d438f888a 0xefe12182210e0a) (w 0x4da1e6c3b713dd 0x173446943db8146 0x11562e28cb2888b 0x3643b3871f06a5))))) (q (q (q (q (w 0xedc2d5855d17d2 0x19400444698dbe 0x248410e82371ae2 0x21bc25b8d7c88f3) (w 0x26fc36086bf1206 0x440f449f818a 0x180c42e44b780da 0x13ae1a2841489c3)) (q (w 0xad446383370b9d 0x1fb22a5c231046e 0x1d2443784a318d6 0x373c27288b70a76) (w 0x125405681050762 0x14215834b075e 0x28c02383cb07ca 0x325a1a5c1c1015e))) (q (q (w 0x70448d455787ea 0x1cf45de84b48ae3 0x12fc235863f025e 0x16ce62483ae8b23) (w 0x2eca2eac0c11cd1 0x68c5e445d98c6e 0x148429b41a38a6e 0x19a65c68db68c07)) (q (w 0x1a9617c88c11c39 0x13e629384f90aa5 0x1592366c43b157d 0x185c27286f7922e) (w 0x38dc19384830e53 0x18dc26084ae8ecf 0x2ec06586a08edf 0x32e25e84928177)))) (q (q (q (w 0x123a3c3c6831dc5 0x1d84421478d8a0e 0x115c6fd47a590de 0x4ac00444578d22) (w 0xa2405c86988f4f 0x19243ca86c90aba 0x157472f8b648fc3 0x31246b284928fd7)) (q (w 0x131c62387988fdf 0x10145cf86508f33 0x125c44586230c52 0x174c71f44058922) (w 0x218c456847c8fe3 0x2a943c787f3915e 0x58a3c7ca95108e 0x23442628657045e))) (q (q (w 0x33e448e880a8feb 0x5840b18547044e 0x1e3c277883f0986 0x35d43fa8853154a) (w 0x206c193806d106a 0x7bc1a787e5068a 0xf322a3c20103fe 0x58c082878f916e)) (q (w 0x2ea411781cb109a 0x26bc265811d107e 0x20d40008853141e 0x19c42a3882911de) (w 0xd3c3f283451036 0x14341d78d04823b 0x47465d84050c46 0x261c10081ff05ea)))))) (q (q (q (q (q (w 0x16cc682411d8996 0x236408e42f58996 0x1fa208ec7f91052 0x1d8438f8bfd06a6) (w 0x15743ab875d10de 0x11a46704405876e 0x128442c885b156e 0x1c74437874f17fa)) (q (w 0x111c1c981690e2e 0x283c338883f092e 0xedc20285671146 0x117c23582eb106a) (w 0x188c32a855d0c62 0x21fc004802b1672 0x211c2d285cd10a2 0x1962202cba9109a))) (q (q (w 0x4562028657022a 0x16942d389af0cb1 0x1d12202cba9109a 0x1b1c364870d0eaa) (w 0x71441f88c3137e 0x45c45189af141e 0x117e31c88d11016 0x4240d3c4f5034d)) (q (w 0x1b243b087eb182a 0x7143aa87490e1e 0x1afc02a87a488d3 0xedc08b887d13c2) (w 0x14fc28b8c5b106a 0xac2ae84691916 0x20d2234c447038a 0x237c08284978f1e)))) (q (q (q (w 0x20fc234880b0616 0x21444518a0f038a 0x117c32b85cd0452 0x10162028ba9109a) (w 0x195432c85cd0811 0xb943f28009080a 0x2d407b80e505ce 0x211c0ff81ef022a)) (q (w 0x193c0f441158402 0x2faa0f4c4c70b9a 0x2202172c5eb116e 0xedc263883f0376) (w 0x12f441a87cf022e 0x1a341728612880b 0x10dc22388510b9a 0x2252172c835076e))) (q (q (w 0x13426c820b03d2 0x20d41db88470b56 0x2d42758247097a 0xf7c357871683d3) (w 0x13ac14e82e503d2 0x131c41f87f91036 0xedc42385ab0aba 0x2d425e8835022e)) (q (w 0x14643b0807283d3 0x111c21c84410d7e 0x16ac4f0814710ce 0x173462842e5876e) (w 0x15743f887a488bf 0x11a608b83b70b56 0xf5c55b839709ed 0x1c1c38b874908ce))))) (q (q (q (q (w 0xf34461851908d2 0x1edc22f8851088e 0xb94026800d00ae 0x73c26c816d0416) (w 0x1f3c08b840503d2 0x211c2d584c7107e 0x20a425e8835076e 0x84435a807c82db)) (q (w 0x38a203ec05100ae 0x5041a98211013a 0x1f4364871d006a 0x9e436981ab083a) (w 0x2fac39f873b06aa 0x44443586bb1a02 0x18e416388b70376 0x16ac1db816d1016))) (q (q (w 0x211c3fc87cf0aba 0x12f441a84c7107e 0x2d448540359052 0x1b24081814114e6) (w 0x33d44ef87550762 0x1f60dd82c70892 0x40c01f834b0011 0x9247768a730472)) (q (w 0x3b2c2e284c7107e 0x206c10e82c7097a 0x202c3fc803d1d06 0x117c1d0853e813b) (w 0x24364805d0eaa 0x105405a80e50282 0x1edc04e8247062e 0x8742e2883500fa)))) (q (q (q (w 0x1fe401e8ecb020a 0x202c0dd84bd116e 0x181a01ec4c7107e 0x16d422389df1d92) (w 0x1edc14882b710a2 0xf402680570472 0x87408288b70376 0x131c41f880b1d96)) (q (w 0xf62e284bd106a 0x50c33d844d0d89 0x19844e080b50912 0x16d42238d81067a) (w 0xacc42882c916be 0x117c1488eed053e 0x45c263883f0472 0x2ad203ec4bd106a))) (q (q (w 0x26bc2da8b330ce2 0x26ba04ec11710a6 0x20fc429809d088e 0x27641a8853121e) (w 0x2720b6c05d1259 0x1f468f804d0c5a 0x360414f821902da 0x131c100884705ce)) (q (w 0x17143e78115097a 0x1f204ec7b710a6 0x2394004805d043e 0x211c0ff87b7013a) (w 0x17143e781150402 0x348420a407d90a6 0x25d4451409d85d6 0x1d540428541030a))))))) (q (q (q (q (q (q (w 0x1f9436286c90d6e 0x27405a80f70282 0x21648785c50522 0x14744518467135d) (w 0x1c343aa8b870a32 0x5043f286c70d92 0x15c08b80b501ee 0x280c0428238813b)) (q (w 0x1054004862f0432 0x2162e288e505d6 0x22a44ba8299135d 0x15c04e8085064e) (w 0x45c0dd807d0892 0x21346df890f007a 0x12f441f8835006a 0x7e44238115098e))) (q (q (w 0x1fe4414820103fe 0xd6429811d0f9e 0x17fa01ec3c308dd 0x1f6121825904c6) (w 0x1f92042c1c51389 0x30b204ec0850a22 0x109c04641158052 0x42c306408d812e)) (q (w 0x476131825900fa 0xf320b6c5dd0aed 0x31bc41a88b70246 0x2a5c15e80370fca) (w 0x132c5d4884d1016 0xde4c388510382 0x616082812f092d 0x58c18280ef1b31)))) (q (q (q (w 0x332c2e58229030a 0x7044c38851006e 0x213416a81ef06da 0x283c41f84cb1752) (w 0x6140778592806f 0x332c1148d4d127e 0x2ea442682f317de 0x6b424b41858996)) (q (w 0x7a63f7816708d6 0x90c122825f14bd 0x7a4077814b0412 0x2ea442685cb045a) (w 0x7a608281850996 0xacc3db81bf1775 0x414428883f0472 0x37bc0d68bba848f))) (q (q (w 0x29fc12380450012 0x7a44f5898511a2 0x132c5d4884d020a 0x11641f8851030a) (w 0x7a642988a917e5 0x97c1b588a90711 0x8b41048243048a 0x58c07781e90b96)) (q (w 0x132c16a8185008a 0xdc40d8a0f107e 0x2fca022c85110a6 0x206c02285cd0d1a) (w 0x2ee201bc853006e 0x22dc0df84490246 0x26143db880b11a2 0x8bc0338ccb13d6))))) (q (q (q (q (w 0x132c5d4884d006e 0xde4298a0f107e 0x19343f780b50759 0x45c15e862303de) (w 0x11646886391016 0x23e441a81170759 0x6163e782bd03de 0x7a628e843913bd)) (q (w 0x83c116c6f9028d 0x9d42c7420f80a2 0x1bf435286170eca 0x8345b7835b05fe) (w 0x94065420d822e 0x2aca065c46b0052 0xeb410680b90192 0x45c15e83b7041e))) (q (q (w 0x4fc5dd884c848b 0x1f3c0dc82d50222 0x91e340883f135e 0x1c6c0a18ab907ad) (w 0x14fc3aa874d0d92 0x2d2405a85af088e 0x12f4235848f0726 0x10bc12185fc84bf)) (q (w 0xf2450981030412 0x145c12f884d0b8a 0x259c0048c5b18c2 0x234425e846b0196) (w 0x26bc41f8247106a 0x144416a86810cfe 0x20fa065c7cf0372 0x17344288a0f1776)))) (q (q (q (w 0x338c122883e848f 0x250c19386790c3e 0x91c191880b152e 0x20d4088813f109a) (w 0x7bc0dc80cb11f2 0x32e28887cf05aa 0x197c1318ee302f5 0xd2436e861f0cc2)) (q (w 0x32c40d88a9144e 0xdc16a88530a22 0x196402286548197 0x11626387cf0d1e) (w 0x1a0438488e10e21 0x206c19782e11206 0x7bc41f84c7008a 0x1163e781af018a))) (q (q (w 0x21420bdc1af0e21 0x12f428b84451a7e 0x15441a8c3f0d46 0x3aac0828107021a) (w 0x1c240bd8cf1010a 0x1bd448186c70ea2 0x7bc1b6832f05c2 0x30ca042c1af018a)) (q (w 0x20d445b884d0222 0x31445188f91b9e 0x6120bdc085035e 0x3140bd880b1146) (w 0x1f3c0228085035e 0xd401b80cb0fca 0x3a1201ac82910a6 0x43c6f9403792d6)))))) (q (q (q (q (q (w 0xc2a022c0c5119a 0x13f4315811d0452 0x340c3b186770a1a 0xc9c1c48e8306ce) (w 0x157c6eb4085856a 0x22065c5a50f62 0x32da065c0cb0406 0x27a410e82490642)) (q (w 0x18ec0988b2b059e 0x5ee10087f8823b 0x202a0c2c6470069 0x2d40f788b911be) (w 0xaec01280090ff2 0x7bc05a87f905be 0x206c0fe8e84848b 0x28c07187e5065e))) (q (q (w 0xb7c17082bb048a 0x1e5440586ad0c7e 0x8043fc81851172 0x2d401a81ef1052) (w 0x91425f8a8c848b 0x61a123c82908d6 0x1ec43d4871b07b2 0x89c2a0894d0e9a)) (q (w 0x58c3db8449009a 0xe4c0b081ad03be 0xa46ba849109ca 0x89e23584bf0926) (w 0x146c1ba895f11b5 0x1f941ae832b0662 0x202c388884d0f62 0x1edc39e8b5d03a6)))) (q (q (q (w 0x104c22484410a2e 0x1d843a885410a76 0x1e243c9870f0e02 0x57c0d681850f2a) (w 0xa46ba849109ca 0x206c23584bf0926 0xd44148245044e 0x30a20afc247107e)) (q (w 0x19c0b087b7035a 0x35d424884e50726 0x11ac25f84930052 0x91c41f8829048a) (w 0x35b20afc15f009a 0x2d7425a84db0852 0x57c3d8863b044f 0x124c24880291aea))) (q (q (w 0x20a42358035097e 0x11ac113415f848a 0xf46b642278c76 0x89c056863309ba) (w 0x1ec43d480cb0c76 0x2b62b6802908d6 0x80434d80b90ff1 0x144220851b0e4a)) (q (w 0x51c0b585410a76 0x1e543c986c90ea2 0x2b4272818519fe 0x41401a84910fde) (w 0x91423584930376 0x89e0af87cf1052 0x141c3f2804502f5 0x2f22123c49103de))))) (q (q (q (q (w 0x6ec27282270872 0x2bc44058247107e 0xd424887ef015a 0x91423584930052) (w 0x89e0af87cf1052 0x12c421582b70c1d 0x25fc21b851710a2 0x1f940e385410a76)) (q (w 0x139427e85111ada 0x91e1c98b1b0f6e 0x97e215842f0961 0x1e4c38f8751048d) (w 0x15d40af87cf030a 0x89c01a87ef015a 0x91423584930922 0x2a3441f40ad9052))) (q (q (w 0x914414846b015a 0x135404c894a815b 0x14402a84390882 0xf741eb83eb0012) (w 0x12e41d883c30792 0x89e01483930c76 0x1ab410089550ff1 0x202c0c283270f2a)) (q (w 0x12e430f863f0cf6 0xe4c0f783dd0762 0x11ac05684870aea 0xc0425c42479052) (w 0x187c6b68081053e 0xd5410585011662 0x223417d87e51872 0x255409e80c5064e)))) (q (q (q (w 0x20623582bd1172 0x9b410884d51869 0x10ac498858d07d6 0x214415b860f0bd6) (w 0x10dc21c84470882 0x18fc25c83b107ae 0x20442683931016 0x1e2438086ad0ec2)) (q (w 0x7f43fc86490f2a 0x7bc12380510402 0x2c6c3db84870aea 0x20fc1d282270726) (w 0x57c3e780ad0976 0x20601a882908d6 0xd243fc8dfd0fc9 0x1fe209ec327068a))) (q (q (w 0x18cc15d82e305b6 0xa4421b86150cce 0x73c39b8d3b0a7e 0x7bc193813d1036) (w 0x183c0cc82a6827b 0x10bc21181bb1a76 0x19ec330865f1ada 0x1e4c3568751027a)) (q (w 0x1f3c23581850f2a 0x12ec41f803502be 0x20a424385750ada 0x20405684a90a2e) (w 0x57c3e78b1b0f6e 0x20a41c984bb107e 0xb444c74081815a 0x61c2cc899d0216)))))))) (q (q (q (q (q (w 0x18ac059410b8c76 0xf0c1f5893302e2 0x3143f2810b094e 0x1fe408e880b119a) (w 0x1ea4065820103fa 0x1ab438f80810f62 0x121c0c287950f26 0x11ac0f7856d074a)) (q (w 0xd40af87cf048a 0x1f92040c829015a 0x22e41f580c509fe 0x42c3fc880b0786) (w 0x98c2ee8201023a 0x1ea4065855f164a 0x51a059c1ef0f62 0x148a065c0510072))) (q (q (w 0x32c67388cd0172 0x17c43bc87730dbe 0xec42c5858704f2 0x14ec28b8af90972) (w 0x1ab43b087510376 0x1e543c487930d92 0x7bc10087f90c92 0x213430084e508d6)) (q (w 0x15dc59286210ab6 0x91458a80b30bb6 0x2b425d883f0102 0x20a401a815f0f9e) (w 0x1e4c3a8899e8167 0x2cc4288bb1088e 0x9140408b1509ca 0x20fc01a815f0f9e)))) (q (q (q (w 0x20641480ad0976 0x20fc0af81bb0f9d 0x2ce41480ad0976 0x1d442e4897f10a1) (w 0x12ec41f81850f26 0x15cc58a84e5015a 0x2cc12288290102 0xe345f28b0c8103)) (q (w 0x95c12782b303b2 0xd741938b711036 0x25541aa831106c6 0x2bc44058c43057a) (w 0x1c04356877d0f6e 0x1f9402b80550172 0x2bfc67f87950f22 0x80c3fc86490f66))) (q (q (w 0x7bc2d881bb0402 0x20fc01a815f0f9e 0x41441480ad0976 0x1e240c240b38102) (w 0xaf410582fb10e2 0x16fc2f987f90b3e 0x12ac25681050402 0x21342af80ad0102)) (q (w 0xf0c50b40818166 0x157457a40ad8c76 0x2ca085c84d0167 0xa02059c84d1b66) (w 0xa342fe411d88d6 0x167c15985c30122 0x2134105881b0b46 0x156c2ae89cb16ce))))) (q (q (q (w 0x15c2b487b70c32 0x2bfc3808863009a 0x19240dd87950f16 0x2bc425684ab1016) (w 0x22048c393020a 0x9dc1e48d9f0132 0x2b9c25c816b0196 0x14ac0dd810f1396)) (q (w 0x1574426863b107e 0x1b2443185690c32 0x19243ca878b0e02 0xa41c9846b03de) (w 0xf2437340cb8f9e 0x42c29584b9027b 0x244065880b0c7e 0xf941f3840707f6))) (q (q (w 0x1f3c55283af107e 0x7bc08e84bf0976 0xa41c9884708d6 0x114660880a8123) (w 0x29c3fc87cf0fca 0x2447380df01c6 0x7bc31d84b50792 0x244245802908d6)) (w 0xe4c42381ef0166 0x32e41480350102 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14295179351),(12,15101075639),(24,299601136839274751560570314774),(26,11073945684),(27,9076667379610174193814),(29,66527433515093),(30,74357830281905344760963279),(34,247727118979670041),(36,126457663250599),(53,8458398696520717204492963826663444),(54,712789),(57,886398921851765678675059130444),(58,53175367506875337320618076055888175129),(61,6641512480203614748701),(62,9445818460808271995045),(64,125908511137876),(66,5192905997879795849677899214012477),(70,7637744768020833730696),(72,68916704777360591664873593),(78,66801010139446777424846856),(80,77380144848943670346965168),(86,8523409190731657134287),(88,71939609662750368669941926),(89,8486529161148666249252),(93,1824004580007124998),(95,1324114369768120326),(97,230284051016056425302634700806),(101,968382232854184020),(103,1026906485068472348),(107,8560329707621518287023),(108,886453928013460644046087569431),(127,1697891148070559782),(128,123709488111769),(129,1071984270166769830),(138,990910679572848773),(146,42540285882631458979341945817414205590),(154,819738705199775877),(156,6973594405929650495550),(158,8523364145387386617988),(159,127005673848919),(166,1153045214363582679),(167,8412728726289265606860),(172,9445863501752281301205),(180,12101573075742046683204),(181,1261025489527685125),(182,8892375604550803497156),(185,1130538762575339692),(186,6896712539471997906047565113270292),(188,119860794851527),(189,15369281588),(191,23386702602538692891132044878259891965522645090457),(192,11806335077677747380245),(196,74357793388417197140197542),(197,62644859323837023775130256414750220296),(198,4464598511778985189444),(201,31243166039176475030250282190918651588369883275286),(202,8560329687830308896904),(209,106389936706580898820784191),(211,435607954930726939330844252388614507479046),(216,1085494517078352022),(225,1261023840260243473),(237,8681151112015502413105515372740637),(244,3579060206902641426454),(248,77379554463065167384281233),(249,107605761608481291773386757),(250,881501563393400308432514744324),(251,762659319474267695125717221380),(262,2089328375840462830992616904319001),(263,31131869222122384531832839),(278,16624574865262901811396616),(287,93090977751907603291717638),(288,1022571721747150195295640870967),(298,13577312602188096577573),(302,1153042463503818926),(303,1076479072627450006),(308,8744747577974843482260),(313,10551960975468025610262),(324,59488632185676933159020274686785429511),(329,175926222905361),(341,4464621025928092852249),(342,6530692394827060314144),(343,106115355779217),(348,1080969476504428688),(354,1153042463839453344),(361,100067639189659),(363,132506520920277),(378,616563056195096241600810090628),(382,999917878962077875),(386,104465886920854),(390,1589788262325731348),(396,36572404399325531397685270),(397,15100477524),(401,140754200363191),(402,117661972742198),(409,2361457992901016780828),(410,2250764014361342476316),(411,125907034923189),(413,815247201072816281),(415,1085497268139327681),(439,8855428046815147303060),(440,633898146602654645968963248304),(445,963875881494577216),(446,9482734445510197125286),(453,4021840609816753848364),(455,111225344864159682825822285),(461,3320796782121629925382),(476,16711999552),(478,81919253839896),(479,1044962119425319062),(483,8486430124843791212694),(486,34155954870293305093259286),(489,977399330800853158),(493,963853893275656326),(497,224306412503116),(505,8458064417648051617995524340817952),(507,32644834516288612434878484),(510,75566719190011379015188652),(516,9445845486803948634293),(518,1085491219550183577),(520,240188478467435059386320781341),(522,103366241140884),(524,609136020865042665324292497545),(525,127005875413142),(527,124825649582289029129879566),(545,34155696597859675224522780),(554,1121523313090527368),(555,8892344074404938391697),(557,1080949680596918300),(563,58492522465413235592690020433908727837),(572,1044962119425228953),(578,9076798001593164415059),(589,123707206115481),(591,31133049881308641494245398),(594,102770058275970783923052564),(600,999917878962077846),(603,123153423269975),(614,9076622340864584360083),(615,127006345191602),(617,10330559516384881221654),(620,31435871731111196889497625),(623,127005673390167),(624,968380035039142038),(625,16644743255),(633,123708011618464),(635,3431499767861163425820),(636,77379554476576516559511712),(640,129757070459037),(649,1153058958929928349),(662,633900866870040557794079686810),(677,74961887187675160251760776),(683,1477237858623922246),(696,4464580493529634553916),(702,1130533264211607716),(705,3468379737512246435893),(712,8486470664936548933766),(714,36573843258872979374972948),(718,132506520559769),(720,1026939476591943827),(736,4990069519723467428926896219766950),(739,136905372770516),(746,1787975784867209222),(748,136903694934209),(751,132506520928429),(759,1950091627557322772),(764,435807790236709231395010084996),(769,1585320401323032655),(773,77380144848956864553672879),(782,140752254099644),(813,963875881494413376),(814,1153053461304803547),(817,9076816018191502762162),(818,34155733486841473364394004),(820,279807698175894996663237214240),(822,18135916674775919785852948),(837,136905372737689),(842,213856219611140),(843,12544222866021097381908),(844,216055242866692),(845,218254266122244),(846,1153027620096827559),(847,213858904293420),(848,222652312633348),(849,224851335888900),(851,15384967400829044949012),(852,544971293066657824),(853,10268852361),(854,3547445),(855,1860039978257006617),(856,6678405983748827086872),(860,216057927548972),(862,8560081975005315989638),(865,3449113),(867,3514649),(868,3547417),(869,3318043),(870,34155290724449109202223108),(871,3383583),(872,3514655),(873,3547423),(877,3252519),(878,1153051261274693789),(879,3350823),(880,4132561614353581309996),(881,216060075294796),(882,217707194990636),(884,222105241501740),(885,224854020571180),(887,1753173),(889,8560320698774942154901),(891,881490687341060218338889449540),(892,1265541735216627734),(896,3547447),(897,100617461932185),(898,1040435979809554582),(903,3547457),(905,3318085),(906,3252551),(909,3449161),(910,3481929),(911,3514697),(912,222657145061452),(913,1842001386330562566),(914,217709342736460),(915,1153054010456604885),(916,881490686160090293602974588996),(917,1085494516071661704),(918,1387163114612752404),(919,7969957318476893986949),(920,1107986125795016852),(922,3514709),(923,4464580475937112850464),(924,1117024664285020265),(926,999917329071923353),(928,762589200042650530362150666244),(929,14610240190626971353116),(931,1396163717603188786),(936,3514721),(937,8560329705973257527462),(940,126034501659974905484714052),(941,3481957),(943,257522057164172478927826354196),(944,3383655),(945,1153054010523525294),(946,3481959),(947,7221379695501798562526047802728468),(948,77379554481078466382405785),(949,131404324577447),(951,9187491980683735875782),(954,1044962122311188663),(958,3481969),(959,633898146455076189779592224944),(962,13134568226422474448981),(963,136905708314817),(966,8302007727800893079709),(971,1153027619291455648),(972,9445854494003002253460),(973,4464580473187864035348),(974,4464580473187998277652),(975,99516809379987),(979,824242854582960260),(980,16107118697),(984,15436030057),(985,36573843204818238504640534),(989,810733705034899477),(991,1153054010523525293),(1000,10469777441),(1006,1441187619047645213),(1008,534983366206955724253327144731448289959940),(1011,132504103600180),(1013,886461786031288140784654999584),(1017,126034354072506568653963300),(1026,9445818459156521648305),(1051,1040437629076996246),(1054,959350843269857414),(1067,1441187618913443869),(1071,1153042463839395988),(1072,1855536378629718081),(1073,3416421),(1074,28412966809682178847457300),(1076,108313439240333),(1079,3383639),(1080,3383607),(1081,18740379584583234373206036),(1082,382841706145816601),(1083,1747451633954234372),(1085,1071984270166614182),(1086,84628386433217747979804692),(1089,9445854487955688300732),(1091,959353042293014660),(1092,8560320698775009263749),(1093,9445795936212126179476),(1094,1396149973036736534),(1095,1085491219549913241),(1097,99516071190662),(1099,1044961021859954869),(1100,140754066178268),(1101,13208364209916567396422),(1102,8302025742199402438809),(1103,9113736533434378395812),(1104,846776247694598291),(1105,17249017920),(1106,1008923427472842905),(1108,17247961152),(1111,3416405),(1112,13023838211936606199833),(1114,34155881083312062117453853),(1115,14362091615),(1116,544965795038658580),(1117,8781695141205171814550),(1118,1153042463034032300),(1119,544971293200875552),(1123,12953534641),(1124,1153054008711544992),(1125,13135149190774270754852),(1126,1387138925356941332),(1127,137451570831453),(1128,16712130646),(1129,136904768684215),(1130,1153054011127726268),(1131,140753327587507),(1132,84122639433780),(1133,3320765255823988736044),(1134,136904298913985),(1135,118209782366343),(1137,12147990675),(1139,117110136283270),(1140,1153054008711561404),(1141,1153058958325850293),(1142,3088693),(1143,990910129817165977),(1145,1107989974219931795),(1148,140754200223957),(1149,1860039978256965687),(1150,7969714102104837128325),(1151,103366375415956),(1152,105015844151461),(1153,3416373),(1154,1153054010523623612),(1155,132504910045341),(1156,2924885),(1158,1071984270166769847),(1159,17181909223),(1160,104465886994582),(1161,29319845709414273399390228),(1164,3449209),(1165,4464580475937247166496),(1166,4464580475937112907805),(1167,4464580475937247068192),(1168,127005875183763),(1170,123709756727450),(1171,9445746397715736690893),(1173,126033652911562739270451205),(1175,11363649248705133297709),(1179,2287643992258964013076),(1180,968374537145335958),(1181,12819284141),(1182,100615582834820),(1184,1153027619291373721),(1185,215421214167891416914290016281),(1187,31435650392705809076748320),(1188,31435650401713008331194376),(1190,31435650392705808942235656),(1191,12685058222),(1192,9482585828371627016340),(1193,7822243731756700311687),(1194,1387141674270367780),(1195,100617461989524),(1196,1044961022799618212),(1197,11363577184513824161817),(1199,108210298305266000844955695),(1200,1396149973036736550),(1201,12685000861),(1202,3514711),(1203,118761551274131),(1204,12147990662),(1206,100617461932165),(1207,1108009767845642418),(1209,127558718603437),(1210,19647258394216945212899336),(1211,1026926273861558336),(1212,1121531561441239193),(1213,136904701649079),(1214,19647332235247982129446932),(1215,1585329197751697440),(1216,77379702077551803578884302),(1217,9663881225),(1218,136904768676053),(1219,136905372639385),(1221,13909259409475521249300),(1222,1153054011127783612),(1223,9076816018191838306482),(1227,1531305793096949828),(1228,103366375415972),(1229,85772108210197),(1230,127006076666023),(1233,1044961022798503973),(1234,12101573076292473503812),(1235,6715317457704702353462),(1236,7121280978200852373639),(1237,34155881083315910609518624),(1238,12101573074642400837702),(1239,17249017968),(1240,29319587432472643843104788),(1241,103364026220596),(1242,136905708413160),(1243,136905708339393),(1244,9482734463653951021234),(1245,12138101729434332725256),(1246,66497856775238581711151237),(1247,10330469431197724491796),(1248,864776896871931929),(1249,27808430103891370167156756),(1251,12986944728738130296861),(1253,1396146124410372121),(1254,8264843959344669401113),(1255,117108257235078),(1257,1445673074249875476),(1258,19647332181193240051105812),(1259,1396163717603188774),(1261,1396146124611698710),(1262,14832804046),(1263,29319919505397767626555414),(1264,31435023104301719850500104),(1265,1107986123713929267),(1266,8449599696438547349637),(1267,990909030104334357),(1269,1121531562716471449),(1270,4868332964280174423327107244474504),(1272,136904768675993),(1273,6490650874821122007319212233850909),(1274,62870046267194771252543621),(1276,120411020501188),(1277,1396151622304178214),(1278,1121531562716569753),(1279,19647258394216945212899348),(1280,972895731307806868),(1281,9076843046387410083975),(1282,1116971880478351369),(1283,124825649627337670324174870),(1284,7822122132367738052740),(1285,140749636509869),(1286,71636566447463096424087620),(1287,16711950549),(1288,12886466733),(1290,117657945956485),(1292,972895730301067411),(1293,968374535333134468),(1296,257515709270439689015296950280),(1297,1107994922022486151),(1298,131957435981998),(1299,1153058957856088221),(1300,8781695141208258961583),(1301,972869339471618183),(1302,2109620688359891957056469400207368),(1303,1387141674538803220),(1305,77380144799408473029337248),(1306,9076870067985174544455),(1307,75264524646615216929054933),(1308,972865490711134341),(1309,99516809453721),(1310,9445818459158333792462),(1312,72844422252376046773010564),(1313,102768140246985460593344580),(1314,132504104657056),(1315,9445723876418863530172),(1316,77380144848951916751347888),(1318,1842018978516606982),(1319,140750441865376),(1321,103366240837765),(1322,1153058959735431356),(1324,906265804603555089398026919989),(1326,8560320698771720708229),(1328,124807187701924),(1329,1477288986652835848),(1331,124806717800596),(1332,968391031027835033),(1333,9445746394416463446176),(1334,1040432131183132807),(1335,9076662876011016405140),(1336,1031423832416747653),(1337,1108016912255041711),(1338,1107986125795221654),(1339,77380144857964064949264560),(1342,1040435979809628310),(1344,1107986125593821247),(1347,74357830281905344559308966),(1348,954848893111279751),(1349,1153047413453758645),(1350,1013428677710069908),(1351,12953559214),(1353,1121500773102297238),(1354,15301517381),(1355,12214345791),(1357,1013430875390967968),(1358,36574175475913290428973073),(1359,117110136520837),(1360,100617461858437),(1361,131956697145449),(1362,15301812329),(1364,1026937271394050132),(1365,1585320401322909713),(1367,77380144799411771899838671),(1368,5192915901098764279178310517956818),(1371,12987016787981905698841),(1373,7047444454062500708488),(1374,103366241173637),(1375,3136320334185749331972),(1376,12544240884268098887705),(1377,12101573076292473487368),(1378,27808430103891370167140360),(1379,1032498818955718821412696924228),(1380,9076766473646993752159),(1381,1787959290313760772),(1382,1837530776884428881),(1384,1585320401255964704),(1385,77380144848943670346916029),(1387,1531277205727518788),(1388,1261054627055607827),(1390,27808430076882417256439828),(1392,8117540287063797440645),(1394,12987016787981436035104),(1396,544759510679549847462585974924),(1398,1153047413453602973),(1400,118209782145156),(1403,544994935452770340),(1405,106115154485396),(1407,4464580457792821968904),(1409,106115154485412),(1411,230284051016056423103342886916),(1412,85768417288277),(1414,17247895616),(1415,881519697280694527872081698848),(1416,4464580457792821952520),(1417,13208337187768912502791),(1418,990910129817288852),(1419,14832746653),(1420,6641530511650326749316),(1421,12101532540045589946385),(1424,3088713),(1425,74357129229057801099329671),(1426,1085497268072390852),(1427,544988887400448032),(1428,72844717400281775747604625),(1429,8892375605650314944687),(1431,77380144848956864486449341),(1432,1062970470016843933),(1435,27203708975707367282163756),(1436,8412688192243149996164),(1438,77380107919436072361828561),(1439,1585320401323024416),(1441,9445858998149767930030),(1443,85767611654165),(1444,1121517267924459668),(1445,29319587351400703724855321),(1446,132504104681649),(1447,9445602263833278390417),(1448,9076798001593969074199),(1449,29319919473846178935898120),(1450,70126220933327874010955926),(1451,869294244891959444),(1452,19647332235249081641074710),(1453,1126020865739563173),(1456,131957436063918),(1457,106397573658627413702639648),(1459,1396151622304153625),(1460,130307430326404),(1461,886471457437845056170932953120),(1463,11437445232199360462895),(1465,9799082121),(1468,1585320400517718048),(1470,4464580493531580956752),(1471,85771571437601),(1472,140754200223897),(1473,3088737),(1474,1585320401456857105),(1475,1585320401456799761),(1476,515044718053547161499015979150),(1477,100616454529047),(1479,7084410015749225414812),(1481,1126032413833306332),(1482,1126032413363544284),(1483,25233924199),(1484,11363577191111229612061),(1485,1013428677709955220),(1486,1153058959735431388),(1488,7969961814378463568020),(1490,12101532542245754421256),(1492,16711999704),(1493,132507057733838),(1494,9445746396616225054880),(1495,544997683829129248),(1496,25233924209),(1497,136905708208321),(1498,122113314206227216940310560),(1499,7969961822626344386713),(1501,4169428084752130506774),(1503,609136020532996765652402487430),(1504,9187514495383337353363),(1505,1612350795918622799),(1506,279807698175895011507852148768),(1507,1153047413789147293),(1508,4464580493531446640672),(1509,972865490711117959),(1510,1126025815689494701),(1511,8892375604550803300525),(1512,140754200436967),(1514,34156250045217882449068076),(1515,1153058410315260133),(1516,9076770979996407218326),(1517,1121514519010975892),(1518,1121500773102297223),(1519,1153058956178202789),(1520,27919155321),(1521,1540287703718486038),(1523,7464206540028528018035522840608772),(1527,1153058408100192409),(1528,990910679573217349),(1530,12101573076290526978065),(1531,1153051262080164028),(1532,1531279404817883156),(1533,29319919527921814218211350),(1536,16711950551),(1538,9224480049372071608498),(1539,1387141674270367764),(1540,990910679573217413),(1541,972865490979594373),(1542,1031424932129742981),(1543,4464580470437675474964),(1544,887312492832915590),(1546,10330613566177009647636),(1547,14295670941),(1548,1441187618577842208),(1549,12544222866020157857817),(1550,9261292469426790768844),(1553,123709488275589),(1554,11363577188362316300317),(1555,2302073),(1557,8523368657784919343254),(1559,1153058958325850269),(1563,13577312602188096593959),(1566,9076770979996205965462),(1567,1121518367436087446),(1568,74357203029548196576247958),(1569,1396149973036736537),(1570,1153058409375654104),(1573,12618969118932505993271),(1574,125358352932996),(1577,8302007727800557535380),(1578,1130525566757953671),(1579,8191327264457945694343),(1580,1441205211435032624),(1581,1121518367436087431),(1582,3468280650073100206105),(1583,1085495068914892964),(1584,9076770979996205637767),(1586,132507057561732),(1587,7969817682696907849860),(1588,1085495068646285488),(1590,972894631594533017),(1591,118211795460249),(1592,140752254034108),(1595,544953148775776264),(1596,1441187618913443865),(1600,8191327264457945718919),(1601,8302007728900203028615),(1606,1153040266158547149),(1608,140754200436952),(1609,9482747976103174529205),(1610,77380439978843247753199768),(1612,16712122609),(1614,968391028141875336),(1616,1062977070777794597),(1618,11806353092076257116189),(1620,609136020754362200886062203014),(1621,6973414252596089511965),(1622,25233924197),(1623,9076798003793396162710),(1624,1107986124788383891),(1626,720660063086247957),(1627,7932955736241568268438),(1628,13208620915095327490118),(1630,188022595969049),(1632,127005875388566),(1633,9187523500931043066009),(1634,972885831676248197),(1635,7969961814377993674887),(1636,123160269275341),(1637,1121523864859762841),(1639,137454792704093),(1640,1837521980522930254),(1641,125906363785364),(1644,7121298999746992775313),(1646,77379369892027893688828049),(1647,1040435979809603750),(1648,1837528577726980174),(1649,9445854497302006997205),(1651,886453928013460644046087569414),(1652,127008962560183),(1653,1842018980395655174),(1654,131956831363177),(1655,15237433991081979469849),(1656,1261037034668236822),(1658,193520556818449),(1661,702645111263600673),(1663,4464580457792821968916),(1667,13134550210374361849892),(1668,96725429056282854917668884),(1669,544953148775759880),(1670,1044934630493560965),(1671,544953148775776276),(1674,65289927183388373549236359),(1675,136904298913945),(1676,1013428127954018457),(1677,116010624778388),(1681,3763342978061292347396),(1682,8892344074404938121361),(1684,720660063086346375),(1685,9150287705672744869909),(1686,1044962122512638085),(1687,1153058409375604949),(1688,2398360480549229871108),(1689,594282856124500891624589729940),(1690,609136625549358419929361334407),(1692,1130524467044843668),(1693,1080930437532729376),(1694,123709488275652),(1695,123323420617480157859676189),(1698,116561924366501),(1699,17248952416),(1700,77380144799411771630887057),(1701,123709488275604),(1706,544759510679549845812714504325),(1707,9224480048822248685746),(1708,140751247286460),(1709,121510263562405),(1711,1540287703248216083),(1713,97019507005258390101475335),(1715,1842034374364053553),(1718,1031444175731146949),(1722,118207768879236),(1723,4464580474287509905430),(1724,4464580474287509880857),(1726,1540287703248683030),(1727,107598567378292548068548676),(1728,12148129940),(1729,1819509227992162308),(1730,131951059804241),(1731,999917878961823879),(1733,36573843402994766265679897),(1736,1261043631469543432),(1742,86321931657350),(1743,3763342978061292322820),(1746,123160269398222),(1747,59485062437019033853993898491190091780),(1748,123709823656093),(1750,102266863714471),(1751,138000991617174),(1752,145686498689028),(1753,126459139006569),(1755,13577312605488242499632),(1756,136904567357623),(1757,972865490711134343),(1760,999917878961954963),(1761,77379960327461936544841884),(1762,127555161342085),(1765,954848886466486293),(1769,9187519004480456024215),(1770,9076843046387410722951),(1771,1044962122311327879),(1774,2398346975799809384470),(1775,11363577191111095369757),(1776,105015844151468),(1779,130857387729079),(1780,117661570228361),(1782,9076766458802244731033),(1783,972865490711109768),(1784,5497674726697110544406),(1787,7969952794534355206277),(1791,116561924366485),(1793,7896134314484615553175),(1794,16711999681),(1795,7969961814378463568008),(1796,28715308994614063085436932),(1798,123709889871900),(1802,13134550210374361653293),(1803,968378385771577497),(1804,1842007985816510510),(1805,12101532531250101272584),(1806,11806353092076257017881),(1807,135802303979684),(1810,1121523864993980569),(1814,15384967400829514850329),(1817,7969952812676565639318),(1818,7969714099905612619911),(1819,1531279404348096532),(1820,421967249968925371922678417641454482661380),(1825,11806425149670295044141),(1826,13577312605488242360365),(1829,12986944723789992796192),(1830,13134550211474074664996),(1832,3763397025106856566790),(1833,1441256888481579040),(1834,1477237858758156356),(1835,129757473153181),(1840,7969952790685863182469),(1841,111225344837124888237309997),(1842,126037453485805520191979605),(1843,102770058298488782395449373),(1847,103366241173677),(1850,84122438541444),(1852,824256599484973158),(1856,74357498236005667501957255),(1857,106115691372716),(1858,9076667379610442629270),(1862,1026942217787015196),(1863,217707664891948),(1865,255033179546521786635035754500),(1868,1819489987813892140),(1869,16174760113),(1871,1819489987679658030),(1872,8264952076524132671509),(1876,123708011618457),(1878,27203708975713965157335084),(1880,125906699346101),(1882,1031440876592210085),(1886,1153058409174171829),(1889,132506655170724),(1891,15101305038),(1893,1121523315171057814),(1898,9076694401208206639236),(1899,1035927981732978822),(1900,136905708314840),(1902,77380144799410672119685280),(1905,140754200477925),(1907,70126110063690805182513317),(1908,140754200338648),(1911,1085493419378966692),(1916,2361457992901016723484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d7a059c0b3108d 0x272c10985a90aba 0x92c37288710db6 0x8241b083630de2) (w 0xb5449b88cd057a 0x37c4048410b83de 0x3dc3f281af154a 0x24015810b0ff2)) (q (w 0x35d4051880b0f9e 0x2d4065810515e2 0x20a41c980290122 0xa60408847006a) (w 0x111c3f281b51791 0x123c41f84e50a22 0x246428846b1a7a 0x2322065c5031db9))) (q (q (w 0x202c46687f905ce 0x1a1c05a81ef149e 0xef460787e68217 0x2bc4042411d816a) (w 0xb84466880b0c7e 0x1a1c08581ad023a 0x1ab401280b503de 0x20455286490f2a)) (q (w 0x315a042c829006a 0x33fc28b8009020a 0x1fe41de853b0b42 0x21440d85950396) (w 0xfac32487930ea2 0x1394288850d0fca 0x123c41f80b5004a 0x7bc69e89f90926)))) (q (q (q (w 0xa4552809108d6 0x21641480350102 0x1252048c13d0361 0x1d405a87e50a22) (w 0x1c3c36486ad05be 0x42e40d864b0f2a 0x2469d83c91591 0x17ec1f540918122)) (q (w 0x143c27f85a30492 0x1f9431782cd162a 0x1fe47418cf119be 0x2bc40ff802503f6) (w 0x12fc3e781050956 0x24208ec21d0c7e 0x20dc16781fb0376 0x1f3c235811d1982))) (q (q (w 0x18fc25d883f097e 0x339c1e78bc88123 0x1f8458a86d909ca 0xb1c3fc82df016a) (w 0xe7417986ad0576 0x1d843ca86c90512 0x4762ae86490f12 0x1db428b8baf0bad)) (q (w 0x2641d886a10972 0x82c004824b0b16 0x47418588df1d0a 0x1e54364846b0512) (w 0x18fc32487890ec2 0xe741cb8af70aba 0x2a9442381ef0376 0xb3448882488133))))) (q (q (q (q (w 0x2640fd8e851d06 0xf4465c40998c7e 0x6ec08e8aff060e 0x41457881fb1d06) (w 0x2134059855d0132 0x12fc3e781ef0122 0x1e5436484bb107e 0x211c32487890ec2)) (q (w 0x3382048c63f154a 0x2f2429f8ce70dbe 0x2665b583d507a2 0x1c941e7851b0a7d) (w 0x26c6d3869b0b16 0xe7404c8b1115fe 0x2bdc5b58289072e 0x2134059855d0fd6))) (q (q (w 0x1d843ca86c90e1e 0x19243c987510f12 0x125204cc1cf108e 0x41420d87f9013a) (w 0x73c5888aff016a 0x1d0a04dc83f1036 0x1ec08582c10d36 0x11ac082841b0ff2)) (q (w 0xbcc04c821d0c7e 0x1441ce839703de 0xf5429f8bc909ae 0x12fc3e7881b039e) (w 0x211c32487930ea2 0x2040148091154a 0x21425d883f006a 0x279c687407b9052)))) (q (q (q (w 0xf545e484e500f6 0x7bc17980990136 0x20fc048881b039e 0x21425f87cf0976) (w 0xd40408029154a 0x106a03dc82908d6 0x15a204dc1ff15e2 0x1fe4085861900f6)) (q (w 0x206c04c821d0136 0x7bc179863f0122 0x20fc25f87cf08d6 0x19243c588630976) (w 0xa45528847010a 0x1ee41480350102 0x2a5c30c8e150061 0x202c5b3810f18f2))) (q (q (w 0x95c12886a88123 0x1f3c0e780908133 0x1c3c25d883f097e 0x1e2c43187950e02) (w 0x2a9442380850c92 0x1ec41480350102 0x1440898afe8123 0x2f242728b148137)) (q (w 0x1e2c431856907aa 0xd8435c409d8c92 0xbec13b80bf0db2 0x2d404e86190aba) (w 0x1e543808cff15fe 0x2a94087809b0c92 0x12ec41f81ef108e 0x12fc3e7807b1016)))))) (q (q (q (q (q (w 0x2044148029010a 0x43c40540b3806a 0x21425f87cf00f6 0x2d404e40bf9052) (w 0xbe467f8aff0c32 0x1f3c0f780b3017e 0x1c0425d883f097e 0x211c04286490f2a)) (q (w 0xd40408029154a 0x2ce03d880b1052 0x1fe43f2834319b1 0xd546cf80b9016e) (w 0x157415982f905f6 0x15c04e87b70c32 0x5ac67f8aff016a 0x19243ca86c90e02))) (q (q (w 0x2cc11e810f0136 0x20fc25f87cf03de 0x2a9442380850976 0x20a401a80810052) (w 0x24440d807b1016 0x20fc25f87cf0376 0xa641480850976 0x1ee05180ab0321)) (q (w 0x20d2040c61916cd 0x20a401480858002 0xfbc1d14029806a 0xc9c30b86f6806b) (w 0x22bc4318e2d0902 0x3b0c75a8b248123 0x27621d84428137 0x1f92055c527195d)))) (q (q (q (w 0x582059c32f18da 0x29c00440b78996 0x172430a40a7804a 0xe9462940bf8bba) (w 0x4762628ba88217 0x12ac1df8a251175 0x3ee00180fa827b 0x32420afcb191671)) (q (w 0x2a3c40241718d1a 0x18ec01e4185854a 0x61e1868540807b 0x66602a80510d35) (w 0x120a0d8c1cb1791 0x1620fdc0b5072a 0x111c0d842119b62 0x61634381848363))) (q (q (w 0xf2109c3e51991 0xd742b8403d8b76 0xf8401983c0844f 0x99403b423d87ae) (w 0x157c2df8dd6848b 0x9461e48c2a848f 0x18fc16781310615 0x996343876284af)) (q (w 0x22140c213075d 0xa3662d8c3f0146 0x3ea152c6910195 0x93c1ba40fb800e) (w 0xb061d58b14854f 0x236a018c24f0061 0xa345a442e3882e 0xb9623584bd1812))))) (q (q (q (q (w 0x2de2173cb5107b9 0xa2c2fe42ff8872 0x157c2df89728603 0x6c01f8008861b) (w 0x96c6f043438146 0x34344ab434b862e 0xd4e0ff821d0b8a 0xd9e3e180c50fb1)) (q (w 0x185c06c438d8fda 0x1d8443784a3093a 0x41c0868d3081b3 0x41c086869a872f) (w 0xe8623a8662873b 0x884514828b061d 0xc5c47f43a38c7a 0xe940578a7c874b))) (q (q (w 0x28c53e40a98152 0x18cc18e832111fe 0xb1c2af863d0152 0x15e413389988153) (w 0x157c1108249040a 0xb1c26640af8152 0xbba110c63d015e 0x816102857904ce)) (q (w 0x8841028a730491 0x18f405480af0b36 0x29c2054c2c70abe 0x34d2057c2070de6) (w 0xb1c2af863d0446 0x157c05780a90012 0x5b41f540af858e 0xc84319846d1ada)))) (q (q (q (w 0x165c1e58047061e 0x2cac5e78249058e 0x17d431e80af0abe 0x816444800882db) (w 0x8120b6c16d19d1 0x88c102c009040e 0x2bc054855f0b36 0xe8c51242218c7a)) (q (w 0x8141118753008e 0x2bc05482c70abe 0x2be110816d0442 0x5b62af80a90409) (w 0x88631e83c91d01 0xfac238866b0c65 0x15e437983a905de 0x18f400482070af6))) (q (q (w 0x8840b680a9058e 0x2bc67483c30abe 0x2be238896e8153 0x1f0a0b6c13314d9) (w 0x2a2103c7c100da 0x6f43d740a98b7e 0x99e6b685768447 0xc3e413806d1065)) (q (w 0x7c2190c2cd1201 0x356c76141f183ca 0x38da1d1c5db164a 0x1b5c34a80bb08ca) (w 0x2ee02880550daa 0x2e021d2c55b1469 0x74c4de43a98d06 0xefe1a08e6e875b))))))) (q (q (q (q (q (q (w 0x1e321e0c6811105 0x1a043cc43cf898e 0xf562858da887a3 0x5ca1ecc5b71749) (w 0x4ac68a41738c3e 0xfee3438ad287cf 0x26a17ac0f105e9 0xecc0f4409b8bb6)) (q (w 0xece1cc87f283d3 0xc62202c687165d 0x18f42e0431986b6 0x83e089820e880f) (w 0x242144c5a90511 0x72c2334091819a 0x105e74184ce8827 0x1f7a20dc44f0869))) (q (q (w 0xad4551441d8b62 0x10ee3468652886b 0x1b441044438b9a 0x2932226c82d088b) (w 0x117e0a481470226 0x3052233c4411c95 0x1540288acb160e 0x73c39283e308be)) (q (w 0x203a22fc4ed09ce 0xbe2234c80d00da 0x2952188c3130622 0xc4e34385db0afa) (w 0x208a237c68517ed 0x181223ac06d0002 0x14a42a8438b8716 0x3154654449788a2)))) (q (q (q (w 0x1276314861f07ca 0x18bc16685df0491 0xcfc34383708943 0xad46d985a50bb6) (w 0x9ec2c6437199da 0xd41ee44a784ee 0x26ec5fa403587be 0x12b615e897c8953)) (q (w 0x80419b88c70465 0x13360e387b28403 0xe6a203c21d080d 0x120c23f846308ca) (w 0x13561638938899f 0x6520c6c5a90319 0x6fc2a04195843a 0x2e5c357878889bb))) (q (q (w 0x386c1ef44eb876e 0x1dc43b986e30332 0x45c6b144f58be2 0x10e41da894689ff) (w 0x143e0888bba8a07 0x15405d861703e9 0x293205dc1491c6e 0x6640a48147021a)) (q (w 0xbfc56c83e30e4a 0x2e120a3cad108ce 0x9d42c641d183a2 0x1d8425388bf04de) (w 0x128a0fac64b0f12 0x6ec0a344a38222 0x129e1ad869e828f 0x121222fcb6308bd))))) (q (q (q (q (w 0x22bc4d68e370762 0x12163c9871f0f16 0x89205dc1c50175 0x114c05f45238082) (w 0x15c0db8afe817f 0xd740de8a9c836f 0x151e16588a08a57 0x2aec04a840100ed)) (q (w 0x19da03bc2430546 0xd8471c409587f6 0xfee1a287f88547 0x2e5207fc0ff0c91) (w 0x10061f584fb0cbe 0x176c2e480bf080a 0x2072202c339169a 0xb541c680d3111e))) (q (q (w 0x16dc41645518fb2 0x1e2c32484050acf 0xd242a88c071206 0x101600c87ff064e) (w 0x1fe22a8cd39144d 0xcdc3fc44f389e6 0x101620283fa866f 0x15a62af85bb179d)) (q (w 0x249a27cc4bb09f1 0x4222456d8d0a 0x15c60e786a8888b 0x222bec3631a45) (w 0x11ac5468c2301be 0x94609682508b0f 0x23222c5c06d1049 0x3d44434345868a)))) (q (q (q (w 0x89614182248b1b 0x23442c7c06d1051 0x42c545939932 0x77428385528b2b) (w 0xc4413b8ef88a0f 0x3a4a2cbc2fb05f2 0xaf444682fb04ee 0x16562ca884e84ef)) (q (w 0x441f781131c11 0x15040a4846508c6 0x1a5c60d89c70286 0x1b240e384ef018e) (w 0x1d443c588af0f2a 0x28021f7c6470f26 0x294c3fc44659822 0x168e2c788348b3f))) (q (q (w 0x1f5a2d9c3931941 0xc122e0c7d900da 0x208a2ebc041007e 0x1fe22eec82f00da) (w 0x8c6aa45f39686 0x198432f85db16d2 0x11d441745fd8aa2 0x1116222882c88eb)) (q (w 0xc340b983a31739 0x2cac250840682e7 0xfaa203c55f0b7a 0x374c76543a18742) (w 0x36e4674813d0943 0x4f62de855f043a 0x20aa203c4071b71 0x101c09e45ff827e)))))) (q (q (q (q (q (w 0x12ac250413d9016 0xc1c182862f0eea 0x1714469821d0c6a 0x3a841cc89c2880f) (w 0x139474687c5103e 0x181e4e98e1c8943 0x20a408280cd1036 0x6440d684a10f9e)) (q (w 0x1454010802502fa 0xc7c2f4867b08aa 0xae41b48a1100c6 0x1fe4148837d0696) (w 0x1dbc57883531b8a 0x87431a8e25097a 0xf941aa832311a6 0x189c180842f07d2))) (q (q (w 0x18bc66081050c5a 0x101c1458a250eea 0x19a2012c5c5027a 0x20c43e181cf0b6a) (w 0x17fc09f882d101e 0x122412c83fc80c7 0x13440318d8105d2 0xdf41a586810522)) (q (w 0x18bc0128635043a 0xf9451287750c4e 0xd542f5828b0602 0x4f419188d3080e) (w 0xdfc04940258b8a 0x1052031ca1104c2 0x18c1248209062e 0xfc03480090146)))) (q (q (q (w 0x946e282330472 0x10cc5b08323043a 0x1dd43178cc10602 0x4f4203828b144a) (w 0x844fa40258b8a 0x65411c80090572 0x24840a881530256 0x18bc660802508f2)) (q (w 0x28945b084330eea 0x234c10e828b0602 0xae2012c4070b8a 0x65411c8021011e) (w 0x24840a881531daa 0x181a010c21d08f2 0x4fc0e087c3071a 0x101c1aa897b0bfe))) (q (q (w 0x4fc407408f8522 0x22c043807b011e 0x28c47f820908aa 0x285409b82b91422) (w 0x1714191837d020a 0x101c1a58635043a 0xf2c210842d0042 0x234c20380470956)) (q (w 0x2e2203dc6350b8a 0x238c0f5408791c6 0x105c10480870a9a 0x8cc35e800900c6) (w 0x18d4010807b1b8a 0xf942038323043a 0x12ac1e5842d0842 0x21ec02385c511a6))))) (q (q (q (q (w 0x874012890d1176 0x8640585c5027a 0x2b1436084e500d5 0x14445a440258292) (w 0x1ae5e8802080c7 0x1ee2fa83c30205 0x86010867f00d5 0x3112035ca030011)) (q (w 0x171437784c10d02 0x1c6c3a8845e810f 0x1e0c3bd87810d92 0x21d440d408b839e) (w 0x4743e780211c0a 0x22c302408f8dde 0x111c1cc85b51226 0x1d440a3408b839e))) (q (q (w 0x47608e86ee8127 0x2d404588cf1225 0x18bc08182eb0bd6 0xf244238a950c4e) (w 0xd3c123821f1bae 0x1bbc428844712d2 0x842e2808f0ff2 0x21c41f83b9039e)) (q (w 0x26ba045c11d0f9e 0x18d4329808b0c02 0x324c329408b8b8a 0x1bbc2de855f0c6a) (w 0x26ba047c08f0ff2 0x1d2c2e2865312fe 0x23c4238ac1115e 0x22c3f281c709de)))) (q (q (q (w 0x21c41f811d0f9e 0x39417740878c6a 0x122c5d4408b8596 0x25d2047c0871052) (w 0x47614882b71306 0x8cc026820b0459 0xb5409f41378476 0x1ae00f806a827b)) (q (w 0x8dc11d825b1339 0xbc416482cb00d6 0x4f43fc8a6705da 0x18d42e289eb0052) (w 0x2d2441a80871052 0x1ae0438829011e 0x23e10c829d0465 0x20a403584871751))) (q (q (w 0x12f4247406b810e 0x3dc5ab413f88d6 0x12f45d440f78ff2 0x26fa0a8c0871052) (w 0x3a6c09b4153822e 0x8ca09bc2bb0592 0x394004811d043e 0xba41768a9f064e)) (q (w 0x13a4209411d826e 0x1b243868755156e 0x1f9405a81530d8e 0x4744288c1712a2) (w 0x73c09e81e90ff2 0x243c327802900d6 0x1f3c08b84c7107e 0x21c4148ba90996)))))))) (q (q (q (q (q (q (q (w 0x22a40108151106a 0x2182010c90f0c82 0x3992035c44711f6 0x1409a40878b6a) (w 0x141459e8558800b 0x4d623287f8823b 0x13da09bc2eb0ff1 0x26c20a8c53f09ae)) (q (w 0x45468d41538396 0x364208acae101f2 0x305c3fc4191821e 0x14642748bfa832b) (w 0x1afc0c0814283d7 0x9bc728421f8e0e 0x91e1948e50845b 0x51637f86c70289))) (q (q (w 0x156212cc32912f9 0x9b40c4425b9d8e 0x9862c0820b1ca2 0x23a145c2d10741) (w 0x90c10c829d1dce 0xb46072879e811f 0x123a175c357094d 0x13f432e43019ada)) (q (w 0xc7e22484dc862f 0x22321a9c3b5083d 0x1fe21bec1a30342 0x3340ba437f957a) (w 0x1b641db80d882eb 0xe36229856c81b3 0x1fe2074c0e90ff1 0xb2c3fc43a19526)))) (q (q (q (w 0x342459b82dc8597 0xee61b9837704e2 0xff601d80011051 0x3422203c6870f7d) (w 0x1fe2209c1c5018a 0xba43fc41f983f2 0xbb617687f885d3 0x1fe21a0c3410ff1)) (q (w 0xbbc3fc40f181e2 0xbc617887f885df 0x1fe2079c0f30ff1 0x3743fc40e181c2) (w 0x39607287f881bb 0x1fe2076c0ed0ff1 0x7fc3fc40f981f2 0xb1e16387f883ff))) (q (q (w 0x1fe2164c2c90ff1 0xb54104433d867a 0xd3e1a787f88413 0x1fe21a6c34d0ff1) (w 0x25b43fc44159332 0x107e4ab87f8882f 0x1fe2169c2d505a5 0x290c3fc442d94d2)) (q (w 0x115650587f88867 0x1fe222fc94f0ff1 0x29843fc446594ea 0x121e53387f888f3) (w 0x1fe2245caa10ff1 0x2b1c3fc44098812 0x129e57d87f88943 0x1fe2255cb030ff1))))) (q (q (q (q (w 0x1dac3fc44dd8b42 0x14665ee87f88a2b 0x1fe22a6c8eb0ff1 0x34643fc456d913a) (w 0x16f644987f88b43 0x1fe22e2ccd30ff1 0x330c3fc45ff91de 0x181e45287f88c0b)) (q (w 0x1fe2319ce1f0ff1 0x1c0c3fc4635981a 0x193e39887f88c9b 0x1fe232ec2d50f75) (w 0xb5452046638d62 0x1a5675887f88ccf 0x1fe224dc49b0ff1 0x217c3fc436f86de))) (q (q (w 0xcee19d87f88d2f 0x1fe234fc89f0ff1 0x3af43fc46a59476 0x16762ce87f88d5f) (w 0x1fe2358c8970ff1 0x2a2c3fc46b591c6 0x49616a81248d6f 0x2e3a35dc8bd0ff1)) (q (w 0xefc3fc46bd85aa 0x137e16a84de877f 0x1fe22a5c54b0ff1 0xb5458c44e189c2) (w 0xbd617a87f88d8b 0x1fe20afc2d502bd 0x8143fc46d594de 0x1b6647387f8840b)))) (q (q (q (w 0x1fe207dc2d501f5 0x13543fc40a98152 0x80610087f889ab 0x1fe236dcd1b0ff1) (w 0xd143fc46df9d52 0x22e04587f8868b 0x1fe22a3c5470ff1 0x21c3fc45698ad2)) (q (w 0x45608a87f8810f 0x1fe2047c2d5011d 0x43c68742d185a2 0x208a16ac8330ffe) (w 0x3092371c8270042 0x31c16a46e7857a 0x1c846c142d5835e 0x120c00b8399072a))) (q (q (w 0x1b9c129847f08c6 0x103c27980d31316 0x13942858ec70b82 0x1e2c45787950d5a) (w 0x6440e83250c8e 0x1a241fd82c484a7 0x1bde1298a9a8deb 0xc9c1a486e70b81)) (q (w 0x1ab412986f50dee 0xc9440e86470f2a 0xb542e042538032 0x94c0f181dd040e) (w 0x94e40e86410032 0x1e2c06a892b05c1 0x70a16ac7950d5a 0x1eb43ec810f184e)))))) (q (q (q (q (q (w 0x643ff81e503ba 0x70c20283908387 0x70e41882b50d22 0xb86418840d04a5) (w 0x70e17081c30f85 0x2b020a2c14505f5 0x174427287851212 0x20b2170c6770cf2)) (q (w 0xfaa202c8d10f0e 0x1a463448a6b175a 0xc02318c631026d 0x2792180c4bb08d6) (w 0x5cc41246f581de 0x208c3718aa90b72 0x1b8c40e83fd0d12 0xff61fd813682e7))) (q (q (w 0x100c3158dff05dd 0x1a1c46a8a550626 0x319469e440387f6 0x35b2237c46f1846) (w 0x12ec69e8c3d0156 0x189417646f788d6 0x240c45784a48dfb 0x2fe15a80be894b)) (q (w 0x2212dca3304b5 0xcbc5ac470381b6 0xbac43b4711857a 0x1c5e3ad8e4c85d7) (w 0x9e613c827b01fd 0x1ffa13dc4e90821 0xfaa208c111021e 0x176c19f446d88da)))) (q (q (q (w 0x19c4305845e867f 0x50c10586f889d3 0x1be601986a28c17 0x2c6a398c1051bb9) (w 0xe723a1c64b1642 0x48c38841f383e6 0xca4517471186ba 0xa9e153891a8e8b)) (q (w 0x12bc2a7849d02f1 0x4c425c41798c52 0x223224ec63f08e6 0x24a01cc9610072) (w 0x12be3ca87930d92 0xbba3a9c5d5099d 0x111c04e4757932e 0x39540e88058813b))) (q (q (w 0x175434c87250d66 0x13b41eb80330182 0xce2238ad71586 0x199202cc0b51225) (w 0x2ea0e8c4ef0396 0x142448240bb818e 0x192447688cc8bab 0x6bc38085968ccb)) (q (w 0x1994607879b0f2a 0x1ace15e810f0c92 0x94e23b806d04a5 0x19b23afc93b0711) (w 0xbcc20881ad064e 0x82c14e828e8ec7 0x1afc1aa887105f6 0x1984124814310e6))))) (q (q (q (q (w 0x179e5fb86790bce 0x10c421784110ec6 0x6b415e82f30a52 0x1dae3448505175a) (w 0x141415e86890bcd 0x2a3c305828e8bcf 0x10442f383790702 0xa3e0d682bd05e6)) (q (w 0x308c2f3c6c50961 0x109c2128421051e 0x7743b4876b0a9e 0x2d43448505175a) (w 0x11ac3b18678851f 0x2d4147814f0c52 0x1a242828bad07ca 0x10960d6866c851f))) (q (q (w 0x3141b380010fc5 0xc9c507842506cf 0x18a423586790822 0x2eb40ee828f0922) (w 0x1a24282876905e6 0xd9c6878852851f 0x1da40d681dd0822 0xbcc26386890a0a)) (q (w 0x1aca212c28f0976 0xdb400081c30b72 0x131c429828f0976 0x2f8c4194427851e) (w 0x182c67686488c17 0x1bfc43889650f12 0x33744268355111a 0x10bc21485990822)))) (q (q (q (w 0x15542ed856f0a2e 0x21a40118451075e 0x9a430f86270336 0x154436e8a270692) (w 0x109421380b506ce 0xbcc14784bb098e 0x1a24282876907ca 0x124421085e684d3)) (q (w 0x11ac25d85070a9e 0x43e185291846 0x1da41348a0f0f9a 0x168a134c6890a0a) (w 0xd9e134828f8202 0x1ee432e87670dcd 0xd9c3e743e58732 0x1b4600883486cf))) (q (q (w 0x9a61348828884b 0xcfa213c853084a 0x17d453b433f889e 0x16946d98aa3086a) (w 0x10bc19f8850885f 0x109c34485a50b72 0xdb413480cd0d66 0x31a2134c42706ce)) (q (w 0x2ba19fcaa3086a 0x116a057c92505a6 0x256472b81ef008a 0x18ec05783eb0bca) (w 0xbcc5518ced0abe 0x992022c5a504d2 0x31a41f584fb011e 0x26c13485a5056a))))))) (q (q (q (q (q (q (w 0x1142d282b518d2 0x23c2008db2811f 0x9a402282b518d2 0x2fc04d40458b4a) (w 0x1a243e487c70f96 0x16dc2d88101008a 0x94c0b940458b72 0x20c2022c5b1008a)) (q (w 0x23e000844505ae 0x5344c0833f07d5 0x16e4022808f0976 0x169413486890b6e) (w 0x23e46e8853008b 0x11342da84251049 0x23c0228739141e 0x1014263858e8137))) (q (q (w 0x158c04786891dd2 0x13240bf40af8136 0x212c09e830d03c6 0x3b1c42788330b5e) (w 0x1a2404d80af061e 0x11404785a504d2 0xc3c7638a3c8137 0xb5c2e340af8d12)) (q (w 0x283c2c940af815e 0x4f20b9c09b017f 0x16ac393884b0992 0xc3c419884507d6) (w 0x1a2415a8c6902e6 0x23c04d80af0b4a 0x214a022c269008a 0x149c1f5408f817e)))) (q (q (q (w 0x372c32e87c08137 0x19f41938c07015f 0x1a2428485e1120e 0x11432487950d5a) (w 0xdb435940bf811e 0x23c0b9c045019a 0x1f1c61783e482ff 0xfac27d865f173a)) (q (w 0x1ab4134868902fe 0x1e2c43188af0f2a 0x20a404780450c92 0xfaa05fc28f017e) (w 0x1a2425d84f9054a 0x1844143866682ff 0x31345b4824900d2 0xce41a4838101f6))) (q (q (w 0x2a340a6898108ae 0x11ac25d846f02fe 0x10340e18d3d1846 0x2fc2828001080e) (w 0x9a43448601011e 0x3564193879c811f 0x2a340a680b507d6 0x1a2469e846b0976)) (q (w 0x441a804504d2 0x214a05fca0f10a6 0x2374429417f941e 0xd2437387b88387) (w 0x2d471b4287864e 0x159430b81dd1a66 0x17943e3839907ca 0x1a24284867d0ba2))))) (q (q (q (q (w 0x1e2c43188af011e 0x1e5435687c1050e 0xa9602280bf0c92 0xa941f584fb0c39) (w 0x9a434487c1050e 0x2fc32487950d5a 0x20a40e18173008a 0x2fc41486ef017e)) (q (w 0x3b1c0f18a9a808b 0x11205fc269008a 0x37c2fc4173851e 0x91423682af151a) (w 0x156437a8c8d08ba 0x2a3c0b984c9023a 0x3b1c05f83390692 0x9a4047804503c6))) (q (q (w 0x2fe36f80458d12 0x18ac1fd802905d1 0x1a2402285050a9a 0x2b40bc41739052) (w 0x5e6314861f0a52 0xe6408787390951 0x213c3da8a051a56 0x303a0e1c8450f9a)) (q (w 0x70c55187cf1336 0x7740f283eb0bca 0x2fc0b98691035a 0x1141fd86890cfa) (w 0x153433e81791756 0x53402288dd07f6 0x150c27941798d12 0xff2122c179008a)))) (q (q (q (w 0xfdc3e442698596 0x184c2d28add0f8e 0x174447482b506aa 0x97c30f8a550cee) (w 0x9a405a80a30966 0x1141fd8473015a 0x6b422784e502e6 0x142412283eb1466)) (q (w 0x1a2405f814d02f2 0xf1417e8136815b 0xfec05680fd0012 0x142c0b98477008a) (w 0x5e4284824507d6 0x2b605f8689029a 0x152a12fc1ff05e1 0x23a40ff859f044a))) (q (q (w 0xc00284b10786 0xbcc12283eb015a 0x11446e80bf07f6 0x5e42848689029a) (w 0x28841d882fc800b 0x1ac40bd85a505d2 0x34ac0e1810f0896 0x1f3442787b5140a)) (q (w 0x6dc3d140ad88ee 0x31e60780c7021e 0x6de2d286b1085d 0x2b40db80c70f9d) (w 0x14a40f884f3035a 0x142c284800507d6 0xfec344814d02f2 0x5cc02288dd08ee)))))) (q (q (q (q (q (w 0x10f455f4005817e 0x38dc027805307e2 0x1cd41ec83d70906 0xe642b5875d0e3e) (w 0x13e60787a10f8e 0x211408783991459 0x13c3e687e3140a 0x8e425c85a50762)) (q (w 0x3f40f7869d0146 0xba446386bb00d2 0x19842e883bf06fe 0x2a2430f86290c56) (w 0x153433e86b7016a 0x7942a485450d2e 0x1a2427981ad03ba 0x11446e847707f6))) (q (q (w 0x1600280bf02e6 0x94c18786890d5d 0x140b98477008a 0x1eb402b8a2c809f) (w 0x13cc17481e503de 0xe642d582e10c56 0x10442e0804f089a 0xc3c010882f07aa)) (q (w 0x1b4002820704a6 0xfec05f817308ee 0x161798689008a 0x26ca022ca0f0b45) (w 0xcac728404f8b7a 0x312c4eb83190662 0xac091891d0366 0x1ca4219404f809e)))) (q (q (q (w 0x218c45783990942 0x14c027881c80a7 0x1e2c3c4870110de 0x126c32485c10f2a) (w 0x113418782070b6e 0x13e002804508d2 0x15b43e180010f99 0x13c28286790c52)) (q (w 0x138c41a404f808a 0x1592034c04500a7 0x142c33e85d10102 0x20741cc80bb0b82) (w 0x22bc3ca86c90e02 0x16dc324878b10c6 0xc3c2c7800508d2 0x1140278069089a))) (q (q (w 0x1a0402985a2808b 0x1b418d4045808a 0x1f8c50785c0809f 0x1a6507881880a7) (w 0x21bc625817f0dc5 0xc9c42b870710e2 0x20641a806d008a 0x20422285b71955)) (q (w 0x40294081808a 0x196c03440538b82 0x1b40298081101a 0x14022834f106a) (w 0x14e0bf85a2808b 0x367a034c8cb0cf5 0x1d1c41a40818072 0x19241bd87950e02))))) (q (q (q (q (w 0xaf402984450b6e 0x3072022c005008a 0x141452386791ab2 0x16ac38b873280a7) (w 0x81a051cbf90732 0x177a056c4990002 0x16ac3c240bb8abe 0xf5c00686f8817f)) (q (w 0x267410040c787c2 0x1f5207ec5bf066e 0x269c3fe41738dce 0x5660ac8b9c82f3) (w 0x5fe28c83db0741 0x14140ac80450ffd 0xfec17841598d0a 0x70e0ff80ed036f))) (q (q (w 0x240eec0dd04d1 0x36ea0e1c1c303cb 0x4b441f81e30986 0xbb20e1c8350386) (w 0xd120f8c0dd0596 0x111c58642018d0e 0xdac03f8076840f 0x16e0ef800300b6)) (q (w 0x190c2d286b11545 0x36142a0874d1232 0x33b407e8aa280ef 0x361403b83411792) (w 0x11241d987aa80ef 0x16dc6568bc90f16 0x14bc303859d108e 0x7bc10081df035a)))) (q (q (q (w 0x18a432f8c4080ff 0x15340ab814b0c3e 0xb242f940fd8d2e 0x8c417482830c56) (w 0xe2407e84e500fe 0x20d41fd86870402 0x1fe15a81c30a5e 0x1fc032805f03c9)) (q (w 0x3f6074836e80ff 0x97c004812d1a51 0x20a20a5c1dd07f6 0x139407e81579612) (w 0x55a07ec52f0c0e 0x3f40ea852f0c0e 0x14bc303807681fb 0x3f40d681df00ef))) (q (q (w 0x3a45bf807683cb 0x81c3e8854080ef 0x2a8c32187930ea2 0xe1c1c8805b066e) (w 0xfec1b680770566 0x774076800901d2 0x3b4004812d09c2 0x3f40ee81e50296)) (q (w 0x16e0e1883500fe 0x131403bc6371db1 0x16c1d4885280ff 0x77c71a405b906a) (w 0x52e076825e81fb 0x58c02186310969 0x18ac09b4043825a 0x16c0368028826f))))))))) (q (q (q (q (q (q (q (q (w 0x7400441c385e2 0x70a0eecbcb02ce 0x16c03688d907f6 0x840948bc080b7) (w 0xea441a41c3898a 0x2ac433a41e580da 0x81e39783ae8403 0x19cc2f482a90ebd)) (q (w 0x2a3c10489a8844b 0x89433b83470672 0x81c24980ef139e 0x261c77482010a1a) (w 0x2fbc26583a900b6 0x25e4311861f0d06 0x2142077c1e51052 0x36945d78e83080e))) (q (q (w 0x318461e8517060a 0x202c41f863f0e7a 0x78c09680ef10a6 0x240968165035a) (w 0x3bc42941e5993a 0x19d41c1867a8403 0x15bc2ba8236840f 0x31546c3820716d2)) (q (w 0x81e247812d02ca 0x1e4c3a88cf50f6d 0x9441b885170c8a 0x81c100812d01fa) (w 0x5940f1883e844b 0xd5407f4245825a 0x1a1c04a86730a5a 0x19145c1853c812b)))) (q (q (q (w 0x12c10580951b0a 0x108c1b8861f0c4a 0x369461e83c50862 0x78c0d680fd04a2) (w 0x91428b805b02ca 0x38cc26d817709ca 0x9141128c9d025a 0x81a025c1e50402)) (q (w 0x12e0258c8113ba 0x1d0204ac2b104d5 0x1ab41b9841304e2 0x1aa43ca802f0e1e) (w 0xcbc3238d0b1a1e 0x6e43e2402f818a 0x27343e240fd8382 0x6cc2e0417799f6))) (q (q (w 0x80626484c303cb 0x6f400480610f45 0x2f2c0b381270366 0x792030c1ad02c2) (w 0x16f44a98a2b09aa 0x6b4100806101e2 0x70411140618c9a 0x24076848a83cb)) (q (w 0x572095c12b024e 0x7943ed80e900ce 0x18409581b30382 0xb1c46f4061835a) (w 0x1840dc87ce8257 0x7960fc841480c3 0x1752100c0010b45 0x419242078d0a))))) (q (q (q (q (w 0x2b345bc42238ffe 0x7041968e1911b6 0x16e42578642844b 0x1252122c7fd1012) (w 0x303a129c0b513ba 0xe64048425f8376 0x9a631b8c988123 0x161a143c3511651)) (q (w 0x6e460c428f8992 0xabe33984e8854b 0xb82144c55d0511 0x1c57442b18b56) (w 0x22fc0188372800f 0xb4e0bd857a8063 0x66216bc2b50471 0x55411d42e1820e))) (q (q (w 0xb4e2e482d282ab 0xadc10e85c30469 0xbf612b800885e7 0x19417e401d803a) (w 0xc3631f8dec85fb 0x342c3ca800f0bdd 0x3141978647005e 0x183a0e2c1c5005f)) (q (w 0x9fc18243198b92 0x32c4004427f842a 0x8ae032805f0456 0xb8a04dc5290135) (w 0x2b444ea853f04e6 0x10fc75642738356 0x1afc367853f04e6 0x50c364875515a2)))) (q (q (q (w 0x3d424a42738376 0x1c12171c46b074e 0x1dd474183cb008e 0x157c2df8578808f) (w 0x37bc3d381648637 0x4f400085dc864b 0xf9c38143378932 0x4bc0ea8ba11472)) (q (w 0xcfe02f804a8673 0x4ce10d81330609 0x11ac5ec8c3d078d 0xcb472143418c7e) (w 0xd460338164868b 0xa321b3c35d0959 0x172c4c2428d81ea 0xd06097834086d7))) (q (q (w 0x2f621b7c0651cc1 0x16fc6964371977e 0xc663804a86f7 0x11ac19f404b88d6) (w 0xb3474d40038006 0x10b219fc30d0472 0x5ec17643838756 0xc966fb8324870f)) (q (w 0x18121c8c4290091 0x11ac1b843a182f6 0xe9e10e82fc86e3 0xe1e26e82cb070d) (w 0x8da1d0c5cb0741 0x8e21d4c23b1dae 0xc86182830b0642 0x5600b80151199)))))) (q (q (q (q (q (w 0x19411781f10011 0xc8411b401780be 0xc1c1a58232845f 0x28621080a08643) (w 0x1f21d5ca490971 0x16446e1407d8452 0x102c185821b043a 0x101c2f1809511ae)) (q (w 0x18fc15a83891d06 0xad44a04095825e 0x9240fc823a8453 0x1d7a020c2170082) (w 0x2a9407f4347868e 0x8cc03282088767 0xece1d9820b0472 0xe2419384a517c1))) (q (q (w 0x13bc3bf83b306aa 0x8a43f28477168e 0xd1c02d880b0b86 0x55459c43b3856a) (w 0x11ac25f80650f2e 0x20a4761823b0466 0x5562e182b50052 0xecc395805f074d)) (q (w 0x37020aac2b502aa 0xbf40048a190722 0x56e02f806502b6 0x2a3c01b807d0129) (w 0x18fc0978229042a 0x3a0c1bc8bde806f 0xc2c70b82310c56 0x4bc31f815b006e)))) (q (q (q (w 0xc4a01bc2b5148a 0x120c19388470726 0x1e2c45784a517f2 0x1ec4332864903de) (w 0x1f9402d8b4709de 0x4144ed407d8452 0x8c4004820b06de 0x280204ac4bf193a)) (q (w 0x1edc06f844914c6 0x13403280670012 0x1e4c380871f012a 0xc3d886490f2a) (w 0x1f40148829097e 0xad40aa80371016 0x16ec3bf403780b6 0x14442fe407d830a))) (q (q (w 0x1f9451383490dba 0xeaa04ac0b5018a 0x86454340a18142 0x31a46a241558b86) (w 0x189c74d857718be 0x176c46a8b9d063a 0x14a455741858b92 0x1834506861285fb)) (q (w 0x55415081030ab6 0x40e2e182190bee 0x320405882850105 0xf0c20d84c31a92) (w 0x643fe40838a52 0x317a058c80d000a 0x5ec1578285931a 0x5ec2bf43138b92))))) (q (q (q (q (w 0x104119431d8b92 0x13e406583ea8083 0x246a065c4bb1466 0x59216ec2dd13c6) (w 0xb3c355422b8456 0x201c12287bc8723 0x8c2122c6411002 0x2ed202ec21b00ba)) (q (w 0x155a1d5c3970d42 0xd340f243b38762 0x7de30c81f683cb 0xca1a6cd6707c5) (w 0x11ec063403388f6 0x3c56140c78182 0x4641dfc6a30736 0x1e7445c8597023e))) (q (q (w 0xbfc2778cd1018e 0x1c0415e8bc915a2 0x1e4c3a8871f0f2a 0xf8a1e1c4470c92) (w 0x13b40638e450bda 0xd840d1827709ce 0x1d4438f8701033e 0x111c3c8877d0f26)) (q (w 0x1ab460380c105aa 0xd4a0d1c6490f2a 0x14dc66882d58bda 0xe40ce81a119d6) (w 0x1e2460381a3111a 0x1d443ca86ad0e02 0x68e22386490f26 0xcca1a9c24f1cc5)))) (q (q (q (w 0x3342199c36106c6 0x1a9a1b0c4e7077e 0x33441cd8361018e 0x46429b84e705aa) (w 0x223401c819d0342 0x6d40d183530666 0x1c043c4878b0786 0x1e4c3a8871f0f2a)) (q (w 0x111c32487910efa 0x1e54380837c833b 0x2f2432487930ea2 0x118c04e83e08343) (w 0x22e42418481001e 0x1e5435680d5002a 0x1e4c38f878b115e 0x43c018409d8c92))) (q (q (w 0x10e4301403186ba 0xc60dc80308347 0xcce3ca82d58e1e 0x6121b0c6171785) (w 0x149427a43639d8e 0x128c65e8a0703ea 0xedc2d881110372 0x21bc6af87930e3e)) (q (w 0x19920facb970f12 0x54561800f001a 0x3e0ea88fc801b 0xdda00ac43f16f1) (w 0xd7c1ac8225069a 0x2b9400a8721176a 0x1d4456887950e1e 0xe6e0e0837d8f26))))))) (q (q (q (q (q (q (w 0xab21dfc0310f95 0x35fa156c1ad064e 0x18bc3ab43c7873e 0xf2e2bf85790726) (w 0x8c21eac2a10475 0x3362181c3030696 0xa8c12f43d98566 0x190c3ca87011af2)) (q (w 0xffc22c42a3857a 0x1c404b808d04d6 0xe4127824687b7 0xd7462c826f06e6) (w 0x8ba123c9fb0382 0x88410e812f074e 0x2f9a127c5bf0abe 0x1e54356800d088e))) (q (q (w 0x1e443be87930e3e 0x67c1e143e18c8e 0x1c0415e82fb01fe 0xf820cfc6470f2a) (w 0xb2417442fb8232 0xf96193822687c3 0xe921f8c3330c8d 0xe3c2ab8b0f0bd6)) (q (w 0x31dc05c857c871f 0x310c08789cb02d6 0x1c0415e81bb04be 0x5ae32387950d92) (w 0x1ab416f85b30905 0x97e3c588af0f2a 0x1bca16fcbd50715 0xb244c7438b88f2)))) (q (q (q (w 0x119c17f87208593 0xd6437483a595a2 0x19c4021813487ef 0x10e25f85ff01e2) (w 0xe7425c83b30e49 0x12fc1a04135820a 0x1a8474f87408683 0x342c086810700aa)) (q (w 0x1ab43878d0919fe 0x2ed2086c64b0f2a 0xeaa1cec2971d1e 0x1c3c6848cff020e) (w 0xeae32587950d5a 0x8c21d9c24d1d31 0x38c58a42098412 0xf244d280090726))) (q (q (w 0x11ac57884b90762 0x25fc00a813481c7 0x1d440a88bc8826b 0xb020a8c64b0f26) (w 0x20f40b342c181ea 0x6b45bf8067193a 0x23cc00443fd897e 0xefc40b43ff95e2)) (q (w 0xcbc63787da877f 0x7040da87d48803 0x206c1be8828836b 0x3a0a1bec64b10a2) (w 0x121470b8847179a 0x334425c80c70092 0x202c17f863f025e 0x1c7c23883e91052))))) (q (q (q (q (w 0x1d44223854109ca 0x145c1a4865f0f26 0xdf44288643175e 0x20a40ce884c8093) (w 0xdf41b6804910a2 0x1aac5ad82308093 0x87441b82570552 0xd241e1880b025e)) (q (w 0xfa4414865f162e 0x27c0b742a986da 0x1e603c81ab0352 0x1241be82a910a1) (w 0x20a473387e48093 0x22bc3ca86ad1036 0x55c5e4409f8f16 0x1240b7c851088e))) (q (q (w 0xf4c25c40498f9e 0x6a631f83c50436 0x1aac1ef83b10939 0x6a46ce41ab809a) (w 0x4bc0d5833902ba 0x206c0ce81d51016 0x111c414884d0736 0x190c3c9871f0a2e)) (q (w 0x93c40541a9975e 0xe6c11e83c3152a 0x13b438f87250e2a 0x2ebc5e4879309ae) (w 0x160422384990c86 0x103c0d488290c76 0xfac0b788510f9e 0x51c41440498092)))) (q (q (q (w 0x1e4c3a887950d92 0x12602481a98c96 0x8f6428815712fd 0x86c33d862b0619) (w 0x5744238d9d0bca 0x18fc09781ab090a 0x31c0ea83491016 0xe6c668881b0786)) (q (w 0x111c2a084e505fe 0x145c32187930e3e 0x1f3c5d786431706 0x6a442880491052) (w 0x7bc396404982de 0x3674426805d0b12 0x35d4405815d0e56 0x19c0e983ad01fe))) (q (q (w 0x1edc148827504de 0xc9c1af8293123e 0x1ab438783b91d3e 0x190c3c487610f2a) (w 0x2c34114416f8e42 0x31c0b782299036 0x13942768cd10e3e 0x18043218bc90f26)) (q (w 0xcfc12b86aa8527 0xa4a154c5c3043a 0xa4e5e484d70a42 0x1d4c0158d9d02b9) (w 0x35d419cc51b0e4a 0x74c15b809700de 0x10e429887b700ce 0x22bc14984370892)))))) (q (q (q (q (q (w 0x1e4c3a884670f16 0x32d40b742938c86 0x8a6300822882df 0x25c0378d7502de) (w 0x1edc03381d3056e 0x112421c84e509ce 0xa4c29f853b086e 0x190c3c9875108ce)) (q (w 0x1be02488290f9e 0x1ba04bc12f02b9 0x1a1c01b406f8352 0x1f3c321809f006f) (w 0x12603780490a5e 0x1d440ab8b3f099d 0x1e2c3c98051115e 0x1246e5864b1622))) (q (q (w 0xce2024c82900de 0x4bc0d5809703f6 0x22bc28b81a11016 0x190c3c9871f0f16) (w 0x1e4c3a881a30f9e 0x14d429981ad0c86 0x98c280800680df 0x3a0c1b2805d00e2)) (q (w 0x1e1a483d90566 0x67c0ce82fb1aed 0x367401580071016 0xf646ba835502ba) (w 0x6fc3db8067075a 0xd242728851035a 0x21442238b7d1036 0x1f3c03781c10452)))) (q (q (q (w 0x20a402481bb0092 0x1be10a8a8e800f 0x1e02480070fa1 0x1f3c552863b049d) (w 0x12600387b11016 0x176c4b981551661 0x25e31d855f0746 0x12602484af0c8d)) (q (w 0x1ec43d480971549 0x1ea204bc0070b4a 0x14bc04f87cf006e 0x27e04b8647000e) (w 0x34c24189a31199 0x2a8c22d855f09de 0x1e5435685a519da 0x576323878b115e))) (q (q (w 0x13bc06985db04bd 0x34e2d28db3083a 0x7bc76183ef019d 0x574069809f12b6) (w 0x191c3ca86ad012e 0x20a40038049057a 0xae45088208800f 0x39c6ce81330436)) (q (w 0x1aac115816303a6 0x1fc0e1812f1c4a 0x18fc42987cf098a 0x25e15f82588093) (w 0x14845a982e104e5 0x139c14a834d0dca 0x27e0e7844709da 0x1c2c38686c30125))))) (q (q (q (q (w 0xdd41a2809e8127 0x34241fb409f8126 0xd7c0e780cd0126 0x1b243aa86c11206) (w 0x27a067c1cf09a6 0x27e06681cf012e 0xb346d640d390a2 0xe5c18483050496)) (q (w 0xffc00580cf020a 0x12406983550266 0x2e405836d0c7e 0x27e005835d013d) (w 0x2f541da889b05bd 0xa543908329109a 0xdd41a28bb506e6 0x1d3c38787610efa))) (q (q (w 0x33e01087550e92 0x2dbc04b822512f9 0x21c438d884d018e 0x2ed466887070e16) (w 0x70406783a5002a 0xaf422384ed09ce 0xca063c35d0042 0x1c34457871b0ea2)) (q (w 0xce06a87090e16 0x1b2c4f686d300f1 0x103c29080670eaa 0xd343da82250dd2) (w 0x14bc1488299052a 0x1e619681c102fa 0xe9400a877714b1 0x1c345ea88710ea2)))) (q (q (q (w 0x1e462c86690e0e 0xaf404b897d065a 0xca403c40158382 0x54019837506e6) (w 0x1f3427684e70382 0xd7404f800b018e 0x1a6a005c8510016 0x9a442940158232)) (q (w 0x18ac33d400b8016 0x18dc2d289b48067 0x21442d7884c80f3 0x2c42980790042) (w 0x14bc109400b9052 0x1e41b583ae80f3 0x11ac1728c09027e 0x1394429800b097a))) (q (q (w 0x1e62ed83188017 0x55a04bc3590699 0x3ec1b8409f8016 0x1fc14040c78d8a) (w 0x12f45a48c09018e 0x27c23582e5027e 0x2c42980210c6e 0x1c92005c52f09ca)) (q (w 0x5241eb8199076a 0x27e360871915b2 0x2c063cc01107d 0x1a140c780ca8017) (w 0x8d2067cd4b08de 0x2406b820314ba 0x16fc2af82210312 0x26a069c21d0c7e)))))))) (q (q (q (q (q (q (w 0x26e12d855308a6 0xfaa073ca110d79 0x1a141c6814d05fa 0x4ce0f0835081f7) (w 0x502005c00b10a5 0x4fe360871905ce 0x2dcc0cb80a50335 0x3a0c0fe83db00e2)) (q (w 0x1c60ec82b307b2 0x6b40ec89830049 0x55c1a482c5152a 0x172c41480cd108e) (w 0x206c47c86530b4a 0x2c454863709ca 0x95a012c83f0f9e 0x214a052c0d3043a))) (q (q (w 0x644044025804a 0x14a418040d3800a 0x34c40c41418a4e 0x9460080250016) (w 0x34e2608076804b 0x214c077800b1035 0x1bc1c4400b804a 0x1b240d34025860a)) (q (w 0x1be08981090e1e 0x12ec282814101f5 0x42615b81e681f7 0xa3a06fc0df0d55) (w 0x44e261846b04a2 0xf240b180a70461 0x1642053c6ab0572 0x80c2bd404b8096)))) (q (q (q (w 0x3704004862d198a 0x18fc2948c81187a 0x20a0a0c4c3025e 0x36c35540838bea) (w 0x3a06dc16502c2 0x36c0948d750d56 0x5608f8014801f 0x27a08fc4c31905)) (q (w 0x1d2c1e385390a36 0xe6439988af0eb6 0x1f44560855d088e 0x20fc42888290fca) (w 0x16943e7884d108e 0x843418ee30ca6 0x12f405784c10c6e 0xacc5a7409f9036))) (q (q (w 0x1c7458d80af8f6e 0x211c54a8bf90e66 0x3341a485af1dc6 0x20fc45188511052) (w 0x27c3e7884d1036 0x130425e86370042 0x3540608210813f 0x244c4a682990776)) (q (w 0xe642238bc51356 0x11fc1b081748183 0x1b244578761072a 0x1d543a587491226) (w 0x2adc06681cf088e 0x213441f88511052 0x84005809f0f9e 0x27e42984c1097a))))) (q (q (q (q (w 0x35604f85d910a5 0x2692094c0211099 0x30f41d889dd17e2 0x1d34082871b17b2) (w 0x11ac223897f030e 0x1de03b885282bb 0xa3407a8281091d 0x16bc0ae40f58a22)) (q (w 0x270407a806282bb 0x11ac297863702ba 0x214c00580771052 0x20a403187e480ef) (w 0x4a403b80b5018a 0x18e06a8853013e 0x2a5440d81cf1225 0x111c03180cd1db2))) (q (q (w 0x214c04f80d50c6e 0x1942031c8510016 0x18c3e740778b96 0xd9a031c853018e) (w 0xaf43988163016a 0x1f940e186ab1016 0x3bc40d80b318da 0x214c03184c508d6)) (q (w 0x39c2f48032813f 0x288c4ee8a110426 0x164439e8bd9187a 0x11ac636812f0682) (w 0x1f940e5809e8067 0x11ac2628c6d1036 0xcc429806301de 0x1314077807f0042)))) (q (q (q (w 0xce429863700c6 0x27e5a381530fc9 0x1c0402489fb1015 0x3044d587550b0a) (w 0xe6404f81c10a82 0x213440d88471052 0x4ec010800b088e 0x195c2d280ef00fe)) (q (w 0x214c31b8063098a 0x345c41f803310a2 0x30f2005c06310a6 0x2a019c009025a) (w 0x8ea005c85304d2 0x11a024c2330a46 0x6242cd82430bf6 0x157c2df863d043a))) (q (q (w 0xa741c0825c808f 0x11040394063870a 0x7ac39d89df0eca 0x20cc30581e9076e) (w 0xc2c1c8822e80e7 0x27e31e85c3043a 0x2142060c505061d 0x843e7884d0a1e)) (q (w 0x214c0058835107e 0x4441e640d5835a 0x20d40d6871081eb 0x214c077881b0016) (w 0x4434c80d8825b 0x1d243a6871b02d2 0x14fc4a4811b0242 0x4b445b83cd0023)))))) (q (q (q (q (q (w 0x21441db84470b5e 0x20fc3f281ad109a 0x35441a88530042 0x22dc07a40d58016) (w 0x213442881c701b3 0x20d401087e50f9e 0x3d641f88530016 0x46e07787111035)) (q (w 0xc9402688b71291 0x16bc265811b1016 0x21442d183b7088e 0x214c01087e5109a) (w 0x206c0e5800b106a 0x20fc42987e501de 0x20d206ac0d501ea 0x3bc3e740f58016))) (q (q (w 0x3bc406411b9036 0x283c05840ef8f82 0x4b600288168243 0x13e06a804f01e9) (w 0x144416281ad01b1 0x20fc08d88a30692 0x13c40d8129106a 0x2eea06ac00b10a6)) (q (w 0x207c07781110376 0x1b401080d50bba 0x21440058853106a 0x2bb414f823481ab) (w 0x7045dd40d98b96 0x3f407580b681df 0xedc00840b7835a 0x147c05b84470b5e)))) (q (q (q (w 0x4a4077810500d6 0x20fc429804f106a 0x168a008c0d50016 0x4642880110016) (w 0x14e029818f0239 0x11742ba8b7301b1 0x2eb42ac8513079e 0x85c30f86231132)) (q (w 0xf045e38077031e 0x259c340850b00a6 0x13c1e8858d098e 0x2c2d1801110a6) (w 0x203426881708023 0x1341058144809f 0x8ec11982bd022e 0xad4014880b012a))) (q (q (w 0x214c07a80110b9a 0x173433f83231036 0x214c008813b009e 0x1b442981210016) (w 0x4a4429404f81ea 0x73c45b886480a7 0x14c1db800b107e 0x1ae02780f5022e)) (q (w 0x1de5ce862718bd 0x16ac49782410de1 0x250c74c8077108e 0x1a843bc8e9f0be2) (w 0x83410781e90e46 0x20fc3f281cf0a22 0x442e686010052 0x127c1db82bd10a6))))) (q (q (q (q (w 0x32402780f5022e 0x20a4029806b0172 0x141444c40539016 0x127c706406b99c6) (w 0x176c03585dd030a 0x1734010800b008a 0x45c02788530022 0x34ba022c05301ea)) (q (w 0x1ff442980110b9a 0x17341918053008a 0x3d2022c8530022 0x4433f804500da) (w 0x28dc32c404590a6 0x46a027cbd70c42 0x202a029c853008a 0xedc3e78ccb0b06))) (q (q (w 0x214c00885cd0252 0x11441a8053116e 0x1f3a029c8290016 0x11441f80110d16) (w 0x20d4036805310a6 0x1ea40b5400b8016 0x463e7883f0016 0x1e4c38f800d0545)) (q (w 0x191c3ca86ad0b62 0x257c6db40458016 0x1d843ca870104f2 0x191c3c8877d0f12) (w 0x112029c00b0b62 0x1e54356895504aa 0x16c432387910efa 0x11602984470016)))) (q (q (q (w 0x14c02283530545 0x1ab44288447001a 0x16c43c9871f0f2a 0x2c32387910efa) (w 0x363e78011107e 0x62a008c0a5008d 0x33c2022cb870a2e 0x146c0a8872503e6)) (q (w 0xbfc5d7897f071e 0x20d400384770376 0x87431e8447027a 0x218c3ca86ad0d92) (w 0x1e4c3a8871f0f16 0x2c32587910efa 0x202c4268011108e 0x2c3d48851001a))) (q (q (w 0xfac20781508023 0xb8c4238317071e 0x1c23b80e30582 0x18f4223813d106a) (w 0x1c7c3c58863043a 0x1e443be87930ea2 0x1f9427287a90c96 0x21440058baf0a2e)) (q (w 0x206c0e782ab00ea 0x1b2435680110d26 0x18f410e87950e1e 0x2144426880b0c96) (w 0x2c00686410f52 0x23 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14295179351),(1,7969961830873352577159),(2,15101075511),(3,968390476238168117),(5,983093),(6,1080987066072227893),(7,7969961819876021739673),(8,72543814002825997324820505),(10,218256749289476),(11,128103373414452),(12,15101075639),(14,7932924201697455186054),(16,2040039),(18,9445602264933259935894),(20,1351764),(23,4464404828952696430617),(24,1441218405574565913),(25,609131789255712106652380577924),(26,812186592599971418775486529540),(27,72846045741506462680555617),(28,1396149973036736519),(29,66527433515093),(30,1085494519158989007),(32,8560127016499953066036),(33,9482734457606838100020),(34,4204169628373769251953239676973047516047220744),(36,8560325178182897877156),(37,69521204589672050898428057),(39,9445854494553227960533),(44,45036065863373136742350880),(45,12953264180),(46,824255499839086727),(48,100609676443681),(49,120959232516257),(52,881488873952330796395127144484),(54,712789),(55,8782563152477125707280296140021783),(56,4868345349122356941023004551520401),(57,337595667268624684395834697746857750405142),(60,1085498367449628848),(61,8892375605649576943782),(62,9445818460258449391809),(63,136904567349401),(64,6287799535640411633590659214098436),(65,77380144826435018595885209),(66,14363041913),(67,126037453179559095659307060),(69,959370085729984564),(70,7637744768020833730696),(71,1085491218206875701),(72,1032519372133498307857541931033),(73,176478126514201),(74,77380144745352622244044821),(75,34155475169369098644086833),(76,544995482657988640),(77,77380144799410672119767200),(78,299615645498771743339813502981),(79,1085494516071473302),(80,42540285934638239735802494555430191254),(81,3800484193329771479060),(83,21925100590073666118780609747225255866041929711760),(84,127008962437172),(85,9076811514592278274198),(86,83571004596248),(87,1153027620096679952),(88,123709285892160),(89,65289853518005414453026869),(93,132506655170733),(95,1603340847884836949),(96,1117016417478819960),(97,230284051016056425302634700806),(99,16711868512),(101,9445818456958974992544),(103,1085491219684565149),(105,136904567431383),(107,8560329707621518287023),(109,972865490979594390),(110,84122639949876),(111,117108257235081),(112,86321663205428),(114,117107988783156),(115,864796144500441141),(116,86321931657268),(118,84122639835188),(120,117108257234996),(121,86321663090740),(123,959372834509135924),(124,117107988668468),(125,1085493419378925781),(126,123155503390753),(127,4464580474287509905446),(128,123709488111769),(129,633899657944392071698770075716),(132,8892195431974043877528),(133,8449622214436684669076),(134,299612923976687452537537896468),(137,1040455223410860185),(138,990910679572586548),(141,16710631448),(143,1013428127551135879),(146,42540285882631458979341938120161673269),(149,118209782014004),(150,1080987613143760951),(153,1013428673683046545),(154,263427634613183796928518483137244362881979622178873348),(155,138001326964788),(156,6973594405929650495550),(159,566270736820539299066153445265794117304328),(160,70126147159862378658979993),(163,1585421006972559385),(165,103364361756724),(166,1153045214363582679),(167,8412728726289265606860),(168,2454429082889574019384793358401564),(169,29319587432472646057697300),(170,1108018014988288175),(171,116558702321757),(172,8892344071106202091606),(173,8486470648442398122121),(175,4624924244112600370573806167687221),(181,36573843425530356118757401),(182,1040449723704950919),(185,762629098394902743692352086069),(187,1008892088639037473),(188,7822239228153448603702),(189,15369281588),(191,75263528333258758529654836),(192,11806335077677747380245),(194,9445818459158669394132),(195,29319845686869884097708052),(196,74357793388417197140197542),(197,62644859323837023775130256414750220296),(198,544994935452770372),(200,1261043633482833928),(201,31243166039176475030250282190918651588369883275286),(202,14295474228),(204,218254735982601),(216,36574175475930884628553757),(218,105563586043937),(219,106113879146548),(225,136903627317395),(226,544971292596740121),(232,34155733455306929922613268),(237,8681151112015502413105515372740637),(238,7969736621752241520786),(242,12282339380),(245,3579078225696647258134),(248,90170222338100),(250,4464616525626664820761),(251,762659319474420824110318911492),(252,11611185204),(255,11074052148),(256,14362288215),(258,70126147164364874680680500),(259,132506252320956),(263,3800277004653611393031),(265,15034212557),(271,1020090702294815356998461366294),(272,8560329705974398378119),(273,117659958976566),(275,4464580493529634537527),(278,3763397026756124008454),(279,9076843019995104592008),(286,12987588808360795578400),(287,93090977751907603291717638),(290,72543814273085959123705910),(291,96725503009916526566760501),(295,9076838541687533265049),(296,8523368657784918974599),(297,959382183176863765),(299,118209782268051),(304,4990067043843388858078925917839366),(306,132505916678318),(307,71335183677961896652873934),(315,6287802010311564384735479185162244),(317,29319882571365127322697757),(319,100617193644182),(322,9445818460808205009060),(323,8892123372181184028817),(324,886449697400281292996817920007),(325,9076816011044274528403),(338,1441187618577842201),(339,96718530149646271223537696),(340,1085494518219202713),(341,4464621025928092852249),(342,6973666485515062149185),(343,72846340916441489759248436),(344,633900864914280313079223001113),(352,8449599695888791609477),(354,1153042463839453344),(355,12282388532),(356,9076816018191838306356),(357,12013690932),(360,117108995416116),(361,1085493419445878836),(362,1950125163467431961),(363,1085495066498482312),(366,419268753519518949203853868964687586263060),(372,103366039732276),(373,30225543850852327656562692),(374,97867541938228),(375,846774597487591476),(376,103365100077108),(377,8892371075658247446664),(378,75264044945690457300566068),(382,77380144799410672119767247),(383,193520556695584),(385,7047507517102942773384),(386,104465886920854),(390,968374537145335961),(392,1396149423549374486),(393,77380144817425619848126516),(397,129757876101284),(398,1085497267937902644),(399,193520556802065),(400,74357498046830842310082724),(409,1697923584334684185),(410,2250764014361342476316),(411,684613670659612725),(413,783716505653289012),(414,12685107252),(416,8486470664937018941593),(417,10134659209),(418,11806425149670294986797),(419,1153027619694182573),(421,12819341489),(422,34155475169369098644045873),(423,12684861492),(433,9445818459158669328590),(437,136904567349461),(439,972894627769270405),(445,127008962683013),(447,103366039478324),(449,8449577176787116400692),(451,972894627433701428),(453,70126147101300737210228788),(455,275402814836147663111431975637805144387789321331646496),(459,2398360480549699772420),(462,1000375247205154260076479258656),(464,1121522215592075316),(465,1085494519159038164),(467,8523364136589280223366),(468,8560325178182092259462),(469,20106865606043240387854823475768246276),(473,14905261980171404451877),(478,81919253839896),(479,96722920871100414021206071),(483,107598567378292548068614221),(485,6896603643066257636832965005320244),(490,1085495065290506376),(496,103366643712052),(497,224306412503116),(498,6973414252598237077559),(499,7969961814378463568007),(503,4464548961734501834777),(504,66524816007193),(505,8458064417648051617995524340817952),(509,12953559092),(510,64987621819907381912150049),(512,554662125221656728397125492789),(513,8892362084403857621044),(515,132505916678317),(516,9445845486803948634164),(523,100615851122740),(524,609136020865042665324292497545),(527,100616321007668),(530,16711950421),(541,1121531563320606913),(545,136905708413121),(554,140749368041524),(559,12685000756),(562,1107986125392363572),(564,117661972824128),(567,1085491219684565180),(570,126458199482470),(572,124807187562548),(579,124805576818740),(587,68010194893611054184792209),(592,1032498816114906718314271637556),(595,106115154214964),(597,106115154346036),(603,123153423269975),(614,36573843402988166981034006),(620,31435871731111196889497625),(623,127000036171829),(625,16644743255),(629,544992186270933017),(635,3431499767861163425820),(639,11843201538727830822919),(641,31435871776159289401966624),(650,131404324462644),(652,1121500773101920308),(661,4464621029774571528209),(675,103364361871412),(678,1153058958325850164),(691,1026938370905677910),(692,1085494519158644788),(696,4464548950739721256985),(709,131955623329879),(712,8486470664936548933766),(714,136355548889175),(720,1013428127953788980),(721,1753300),(734,84122639843380),(738,125906363514932),(739,136905372770516),(747,104465886683271),(767,990910129816936500),(770,9187523500929902125108),(793,135802303840308),(794,1031424930250530868),(807,1107986123714625588),(817,5608481308422950846488),(842,125906699345972),(843,1153042463839125556),(845,218254266122244),(847,9113736533434378256436),(848,222652312633348),(850,90170490822708),(853,10268852361),(854,3547445),(858,10537295924),(860,216057927548972),(867,3514649),(868,3547417),(870,34155290724449109202223108),(872,3514655),(874,9076662876008936013876),(876,117107988676660),(877,116009483796532),(880,4132561614353581309996),(882,217707194990636),(884,222105241501740),(885,224854020571180),(887,1753173),(891,9076829532289255514262),(894,135800693096500),(896,3547447),(903,3547457),(905,3318085),(911,3514697),(917,1085494516071661704),(923,4464580475937112850464),(926,999917329071923353),(929,4464580493529835577361),(930,1387144423317872660),(936,3514721),(940,126034501659974905484714052),(944,3383655),(958,3481969),(984,15436030057),(1006,1441187619047645213),(1013,886461786031288140784654999584),(1067,1441187618913443869),(1073,3416421),(1079,3383639),(1080,3383607),(1086,84628386433217747979804692),(1093,9445795936212126179476),(1094,1396149973036736534),(1105,17249017920),(1111,3416405),(1112,13023838211936606199833),(1114,34155881083312062117453853),(1119,544971293200875552),(1128,16712130646),(1134,136904298913985),(1148,140754200223957),(1165,4464580475937247166496),(1166,4464580475937112907805),(1182,100615582834820),(1194,1387141674270367780),(1201,12685000861),(1209,127558718603437),(1211,1026926273861558336),(1215,1585329197751697440),(1229,85772108210197),(1237,34155881083315910609518624),(1239,17249017968),(1243,136905708339393),(1244,9482734463653951021234),(1247,10330469431197724491796),(1248,864776896871931929),(1255,117108257235078),(1262,14832804046),(1264,31435023104301719850500104),(1269,1121531562716471449),(1272,136904768675993),(1273,6490650874821122007319212233850909),(1277,1396151622304178214),(1278,1121531562716569753),(1279,19647258394216945212899348),(1280,972895731307806868),(1284,7822122132367738052740),(1287,16711950549),(1293,968374535333134468),(1297,1107994922022486151),(1305,77380144799408473029337248),(1308,972865490711134341),(1314,132504104657056),(1318,1842018978516606982),(1344,1107986125593821247),(1354,15301517381),(1355,12214345791),(1361,131956697145449),(1362,15301812329),(1365,1585320401322909713),(1371,12987016787981905698841),(1375,3136320334185749331972),(1384,1585320401255964704),(1400,118209782145156),(1403,544994935452770340),(1414,17247895616),(1415,881519697280694527872081698848),(1416,4464580457792821952520),(1417,13208337187768912502791),(1418,990910129817288852),(1425,74357129229057801099329671),(1427,544988887400448032),(1432,1062970470016843933),(1445,29319587351400703724855321),(1450,70126220933327874010955926),(1459,1396151622304153625),(1460,130307430326404),(1461,886471457437845056170932953120),(1463,11437445232199360462895),(1465,9799082121),(1472,140754200223897),(1477,100616454529047),(1481,1126032413833306332),(1483,25233924199),(1484,11363577191111229612061),(1485,1013428677709955220),(1495,544997683829129248),(1496,25233924209),(1497,136905708208321),(1499,7969961822626344386713),(1505,1612350795918622799),(1508,4464580493531446640672),(1516,9076770979996407218326),(1517,1121514519010975892),(1530,12101573076290526978065),(1538,9224480049372071608498),(1539,1387141674270367764),(1540,990910679573217413),(1541,972865490979594373),(1543,4464580470437675474964),(1546,10330613566177009647636),(1553,123709488275589),(1563,13577312602188096593959),(1566,9076770979996205965462),(1574,125358352932996),(1580,1441205211435032624),(1582,3468280650073100206105),(1583,1085495068914892964),(1587,7969817682696907849860),(1588,1085495068646285488),(1591,118211795460249),(1592,140752254034108),(1595,544953148775776264),(1596,1441187618913443865),(1610,77380439978843247753199768),(1612,16712122609),(1618,11806353092076257116189),(1621,6973414252596089511965),(1627,7932955736241568268438),(1639,137454792704093),(1647,1040435979809603750),(1652,127008962560183),(1654,131956831363177),(1655,15237433991081979469849),(1663,4464580457792821968916),(1667,13134550210374361849892),(1668,96725429056282854917668884),(1671,544953148775776276),(1682,8892344074404938121361),(1694,123709488275652),(1695,123323420617480157859676189),(1699,17248952416),(1701,123709488275604),(1707,9224480048822248685746),(1718,1031444175731146949),(1722,118207768879236),(1726,1540287703248683030),(1733,36573843402994766265679897),(1746,123160269398222),(1751,138000991617174),(1753,126459139006569),(1770,9076843046387410722951),(1775,11363577191111095369757),(1779,130857387729079),(1780,117661570228361),(1793,7896134314484615553175),(1795,7969961814378463568008),(1819,1531279404348096532),(1830,13134550211474074664996),(1833,1441256888481579040),(1850,84122438541444),(1852,824256599484973158),(1857,106115691372716),(1858,9076667379610442629270),(1869,16174760113),(1871,1819489987679658030),(1889,132506655170724),(1891,15101305038),(1905,140754200477925),(1911,1085493419378966692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11e1dd805107bd 0x15428b84d70269 0x13340a48baf12fe 0x11ac42880c5038e) (w 0x14e31f800b000e 0x2fd442380710f6d 0x5441fc83f5031a 0x14440dd82ff12fe)) (q (w 0x11dc02987e50692 0x1c7c3ca86c9000e 0x16c45cb87930ea2 0x14e42884470016) (w 0x14c035c2011069 0xe7430440538016 0x2e41fc86a10d36 0x15417f83ab02a2))) (q (q (w 0x11ac31f818b08ee 0x1d443ca870f000e 0x111c3c8877d0f26 0x73c5d785170556) (w 0x2c035800b10a2 0x14c40d81cf005e 0x21444058447008e 0x16c45cb87930e3e)) (q (w 0x20fc005800d0022 0x6440d400d8f9e 0x3346a588288023 0x44405402f816a) (w 0x14402a8c0f0756 0x1e5436485b90292 0x20d4017800b1762 0x1400c880a8023)))) (q (q (q (w 0x140dc881a800b 0x802006c00d0022 0x2c00680118932 0x660e2800a801b) (w 0x191c3ca870f077d 0x1f3c0068850808f 0x308c57886f6801b 0x112402240538c7e)) (q (w 0x7340a44045839a 0x5ac41f406b80ae 0x1c41a40718016 0x202a03ac00b107e) (w 0xc440d407180e2 0x1de387800b011e 0x1e5400680711016 0x5b2038c00b0c96))) (q (q (w 0x8cc00e82210c5e 0x8742e182b505ae 0x57c0738124803b 0x33c23785051846) (w 0x12ec006868500a6 0x134179405388d6 0x23e03581490f6e 0xebc1d8821316a9)) (q (w 0x13400f83dd15e2 0xe4c3a187b705e6 0x3b0c0e7808f04a6 0x1ec41f80291036) (w 0x1e54364801d08d6 0x2c32587930e3e 0x20d423b821d0b86 0x211a00fc84d00ea))))) (q (q (q (q (w 0x3b1c0c288290122 0x7403d868500a6 0x170c31e821d106a 0x34038801f109a) (w 0x76005864b0f16 0x2e4c30a86611d35 0x308c07d8b69189a 0x20d43428d3d0a0a)) (q (w 0xe8c0c2401f8b4a 0xa476140538d0a 0x1c41f4071954a 0x2c03884770b46) (w 0x7c0298aa480e3 0x74005884d00e2 0x760058337001a 0x1e4c3a880570089))) (q (q (w 0x1162e48284803f 0xfaa038ce830049 0x143427e80890142 0xde42f1840704d6) (w 0x18fc0128071148a 0x1edc082810f1016 0x6ec014806b0286 0x20fc23b846b012a)) (q (w 0x2c3415a800500ea 0x34300881b106a 0x745cb87950d92 0xa2401a40258016) (w 0x1c4c35081990776 0x1b242d886e90dca 0x1c7c3c487610f2a 0x162201acb970f26)))) (q (q (q (w 0x9bc13a86d703ee 0x41c3f588bf0d42 0x14402a810d072e 0x1ab438781431622) (w 0x1e5436487890ec2 0x6e400585b1172e 0x1440dc8d0880a3 0x2e5c3ca86ad0e1e)) (q (w 0x1460058025003a 0x25542b883b31b15 0x73c10786a11d3e 0xaf403b8b6f107e) (w 0x1e5435687010b62 0xd202ac00b172e 0x15c46c5827106b2 0x1ae0e7800b0b62))) (q (q (w 0x393442385db1661 0x2c5415b82870726 0xa400f85110f6e 0x16c431f846b0fca) (w 0x2c5cb878b10c6 0xd4136883500e3 0x2d4035832905b2 0x14bc03a81cf019a)) (q (w 0x32405c80551016 0x32da01ac00b0032 0x85428882c115e2 0x20d403887e5108e) (w 0x93416d8af70576 0x264153857106aa 0x73c03a8035065a 0x1ab438785b10a5e)))))) (q (q (q (q (q (w 0x2d400c8b970f2a 0x2e402a880b019a 0x20d200cc00b0192 0x14400c883f005e) (w 0x6600e800d004a 0x2c25b80010161 0xbe275800a804b 0x2c2d8803b0049)) (q (w 0x2c300802f03ea 0x1f3c00e800d0032 0x99c27e8264801b 0xf42af85db02aa) (w 0x1a1c03e863b0b86 0x4c41678e848033 0x20407f401d8c7e 0x2c32587950e02))) (q (q (w 0x16002883e804b 0x33c065810918d1 0x1694551814f0d0a 0x1440d402f88d6) (w 0xbf410383ea806b 0x1a140a6850b12c6 0x2a8c154856680a3 0x36cc02ac00d0016)) (q (w 0x380c04f406b8016 0x33a4127842b1062 0x1c6006863d1bce 0x50434280fb06c5) (w 0x1c423a88391092 0x1694006800b00d6 0x2a035c00b0b72 0x42c1454071954a)))) (q (q (q (w 0x92412889cf0012 0x130c1bd80bb08d6 0x18ec2af8155007a 0x14e428800d00a6) (w 0xc9c20083a30cf5 0x7bc356866112aa 0x3b0c3ca82491022 0x5542ed801912e6)) (q (w 0x14c41d88010c8e 0x2c2af88350c76 0x1c403585a5001a 0x6600585b9109a) (w 0x1562035c1130019 0x114c1038c69055a 0x53404183eb1d8e 0x170c26180191a8e))) (q (q (w 0x1fea038c00b001a 0xc9c0b940778202 0xfac081820700a2 0x4040a6881312ee) (w 0x1e54356806b0162 0x1a1404180770c8a 0x2c154863b0986 0x14600c8071001a)) (q (w 0x1ae1f383a71c0d 0x213441a805110a1 0x302c49e4051907e 0xc12038c00d01b6) (w 0x4cc1868bb7014e 0x130c10e812f04ae 0x78c0354077801a 0x1ae00684c300ee))))) (q (q (q (q (w 0x30dc1f686cd1c6d 0x2ac01283eb016a 0x41408c849702c2 0x27ec01c888d0f6e) (w 0x75c2858a970a56 0x20a45cc809d0fca 0x3431d84c30226 0x22bc3ca86ad0e02)) (q (w 0x19143c8877d0f16 0x1804426806b1016 0x6442380350016 0x9641f883500a2) (w 0x9441a80531099 0x3e007800c80a3 0x22341308119047d 0x2a5c4fd83450072))) (q (q (w 0x1804035880b0c76 0x1c3c38086ad006a 0x16fc2af86430f2a 0x2c0288835109a) (w 0x20fc01285630032 0x96000800a8033 0x8da01cc4df0031 0x27c01481270d56)) (q (w 0x1462e1800d043a 0x10ac6f480d70471 0x8746f38ce90312 0x14e2af85bf0c7a) (w 0x340b080df02c9 0x126401c847480d7 0x1cda01cc00b0032 0x13dc19787dd012e)))) (q (q (q (w 0x14fc2a0851b071e 0x18f442381c105fe 0x1444288447043a 0x218c3ca870f08ee) (w 0x1e4c3a8871f0f16 0x2c32587910efa 0x14a02ac80b00aa 0x202c028863d049e)) (q (w 0x160401c8055001a 0x146005800108ee 0x1c3c38082470071 0x1442c086470f2a) (w 0x8c04640518016 0x35d403381df0566 0x277418f8c3d0f6e 0x273c500849109ca))) (q (q (w 0x12fc23580030c76 0x34028881b106a 0xe432387930ea2 0x3a011c00b0b02) (w 0x340ea8835097e 0x2c0008022801f 0xe400385a30047 0x8e00580230b02)) (q (w 0x962d180251069 0x9dc1758b130d41 0xddc1ab824d0dd2 0x1f940e58ca5017a) (w 0x1e243b0870f18de 0x1c0442682bd16de 0x2cc4aa8c070026 0x11ac00684bf1036))))))) (q (q (q (q (q (q (w 0x8c32287950d5a 0x4e00580251016 0x2d40098d4b107d 0x12fc40d80b3180e) (w 0x1ab4405846b001a 0x2c01286450f2a 0x4c00380248027 0x351c04d40398016)) (q (w 0x1b9405a874480a3 0xd1404e801502c2 0x1c3c1ae82f9020a 0x1c0400c82bd16de) (w 0x142c0eb805110a2 0x4c4148b990fca 0x19143ca86ad1036 0x20fc00684c31016))) (q (q (w 0x2c01284990072 0x562d880188027 0x2c01187b10025 0x111c01b88508027) (w 0x11ac24884e5164e 0xc4e7800b0a5e 0xff40068025097e 0x1c25f8003001e)) (q (w 0x3400980250932 0x4c1b680350016 0xa7c2b9805c8007 0x3ac1b483af03da) (w 0x8bc1668213091e 0x86c5118da518ce 0x2f641b78c3d02b6 0x1ac2c883410e7a)))) (q (q (q (w 0x14bc00384bf08d6 0x4bc31f800b0046 0x3e012800d0006 0x18fc01184190d55) (w 0x940068003025e 0x6b405a82dc8027 0x4bc31f8e0702c6 0x2c012800d0006)) (q (w 0x130c0eb80708033 0x94006800f107e 0x12fc00c40378006 0xb3c6ef86ab1052) (w 0x1ab4001800d0576 0x2c01286450f2a 0x130c0994019865e 0x32940e4883f0f6e))) (q (q (w 0x6418483551236 0x1c3c01b87e5065e 0x2c40d86450f2a 0x34001812f0c7e) (w 0x3c00a4019804a 0x6401284990016 0x1e0258006801f 0x340f180131c0d)) (q (w 0x4e0078003004a 0x340098007107d 0xc00580250046 0x12fc03a4003801e) (w 0x3424c80030986 0x1bf40194003804a 0x12fc078817b070e 0x2774001838308d6))))) (q (q (q (q (w 0x1e04280030bfe 0x1c42980030741 0x92400182c8800f 0xf40aa82d31ada) (w 0xc31d855f0ad2 0x3600387ce8017 0x3e09586d90b89 0x3012009c48d05dd)) (q (w 0x56165808b0cd6 0x4e00180130cf5 0x206c41f87b1044d 0x18bc009832707f6) (w 0x2c62f831d0c4e 0x5ec07d85db0b92 0xc00a400b8006 0x4c6ea82048027))) (q (q (w 0x33b431d855f0636 0xc235817b0b4a 0x4c199864a8027 0x8c200ac00d0016) (w 0x2dcc28b81051646 0x245d78cff0566 0x2d407c81c70f6e 0x18cc17887e5003e)) (q (w 0xd41fd808b032a 0x192c00a881b10a2 0x340bd800b0026 0x3a005c00308d6) (w 0x214005880b0006 0x246c5c58cfe8017 0x26fc0c08ab6801f 0x21c436387510e0e)))) (q (q (q (w 0x43c1ae8b670dfe 0x2e00588528027 0x5ec777401586d6 0x13c40ed40198006) (w 0x45c43e81870d8e 0x13411b401f839e 0x8e26c89e10416 0x962e5867f009d)) (q (w 0x5fc22f82830641 0x18e416386950b8a 0xce00185cb02f6 0x71c2d784470045) (w 0x172c0ca87e510a2 0xedc012811702f6 0xcc40540238006 0x20d400680070046))) (q (q (w 0x283c41f800b002a 0x2c010884d0016 0xfec31989b6800f 0xc07b400b8006) (w 0x303c05a81b6801b 0xb4200ac003035e 0xd2c2eb40238006 0x9610d8233046e)) (q (w 0xce0018ccf0795 0x1f04331843702a5 0x2428a80dd00f2 0x9c15080410466) (w 0xe4c22f833d016a 0x317c18e8479090e 0x17240bd80070bb6 0x1941d440278006)))))) (q (q (q (q (q (w 0xf8412440378012 0x8dc22a821708be 0xe6001805f0476 0x52c11b821908bd) (w 0xe4004803700ca 0x6c201cc00303e2 0x1c42887e502ae 0x1a9401c85a510a6)) (q (w 0xdb4013869302f6 0x9e3e780030a5e 0xc40d805b0f9d 0x117a013c0270073) (w 0xdc23c805f07aa 0x7c42e48ec318be 0xca01ec00302f6 0x176c62f834f0c4e))) (q (q (w 0xce00185c902f6 0x202a025c0071051 0x100a027c02707e2 0xc003805182f6) (w 0x1f92029c007101a 0x1e2c45783ef0066 0x13c01380530c8e 0xcc02887fa8067)) (q (w 0xce001804f000e 0x2d408781bb1a1d 0x5ec40d83fb05e2 0x13e02780270006) (w 0xcc013813b0489 0x9e003804f0a5e 0x214a019c38b05e1 0x1c2e34027804e)))) (q (q (q (w 0x18dc64a404f804e 0x3b8a028c43b0d1a 0x1b441a8637135e 0x9c0278007104a) (w 0xc0038032809f 0xe4c27780588067 0x15e42bf87b9090e 0x111c019866f069e)) (q (w 0x5ec2e5807f1dc6 0xc03688350c6e 0x14e013804b009e 0xc0bd85cb0065) (w 0x9f419d81b48067 0xdc02f823b046e 0x840bd85cb03e2 0x14c1b68003004e))) (q (q (w 0xde297805301fa 0xc35280e903b9 0x9c01b811a80a7 0xc1a78032806f) (w 0x9b40374055804e 0x8f422f81870eaa 0x55c4cd87e5088e 0xc0e7813b0c02)) (q (w 0x9c019804b00aa 0x12e0038037009e 0x15fc4bf83931161 0x19bc3e9817900ab) (w 0xdc0e7804f069e 0x194c019804b0ffa 0x172c003817b0d3e 0x2a025c003004e))))) (q (q (q (q (w 0x2034001817b0b96 0xc1a74059800e 0x13bc337805480bb 0x2c02e89c10faa) (w 0x1a7c771803300b2 0xc00385cb02f6 0xdc013804f0096 0x3b1c22783128017)) (q (w 0xf43e286850032 0xba2013c0030016 0xc17640378006 0x12e00182ee807b) (w 0x392027c00305e1 0xc07640558006 0x19600180f880b3 0xcf2035c003058d))) (q (q (w 0xc1fd406f8006 0x1d6001841680e3 0x117a03bc003083d 0xc23240798006) (w 0x1f6001840880f7 0x129a03fc0030941 0xc25540818006 0x22600183348107)) (q (w 0xdfa045c0030a31 0xc2a6408d8006 0x2460018604811f 0x18d204ac0030c65) (w 0xc32740978006 0x26e00186968133 0x1a9204ec0030d3d 0xc35a409f8006)))) (q (q (q (w 0x29600183bc8143 0xbd2053c0030329 0xc36a40ab8006 0x2a600180a88163) (w 0x1682059c0030db5 0xc07040b78006 0x21e00180868173 0x3a205dc0030b79)) (q (w 0xc07840bd8006 0x3260018114818b 0xaba066c00301e5 0xc37e40cf8006) (w 0x35e001817a81ab 0x151a02dc00300b5 0xc09b40d98006 0x37600181fe81b7))) (q (q (w 0x7e2030c00300c1 0xc0f840df8006 0x5e001801681c3 0x1712071c0030d29) (w 0xc0a540e58006 0x3a600181e481cf 0x4aa020c0030081 0xc02140eb8006)) (q (w 0x9e01388508007 0x1c2e5809d13f9 0x2c41f404381ae 0x3b1c22780ce81db) (w 0x35c3428019008a 0x11607680198b92 0x11a066c0cd0011 0x9c1b680450276)))))))) (q (q (q (q (q (q (q (w 0x9c069884e804f 0x3b4096804501da 0x1c2c54027808a 0x9e02280271062) (w 0x2c4008019100d 0x14ac3db4019804e 0x20d426180390266 0x32ac07340278f9e)) (q (w 0x27c3f280271aea 0xe441a80d70032 0x191c3ca82d50f9e 0x2c41f80190b72) (w 0x1b4429800b006a 0x1f3a00cc0071052 0x2e005883f0086 0x1a3c3878c791035))) (q (q (w 0x35f41938ee30e7e 0x45c2308033013a 0x34c41a8829109a 0x842e5800b01da) (w 0x2e00380d70032 0x661ae81b306e9 0x92005c00b1015 0x20943e080bb0b92)) (q (w 0x39407180d7000e 0x17243e540258016 0x20d431f830d0642 0x1e410a802500da) (w 0x2c07180d700d6 0x9e10a8320804b 0x172462f80790c42 0x35c0358007104a)))) (q (q (q (w 0x1e2019c00b01c6 0xd62e48027804e 0x38c06b806b109e 0x394c18440398016) (w 0x343c3ca81050e1e 0x38c193806b0c8e 0x2c03080e5016a 0x11610a80788087)) (q (w 0x10c01c85cb004d 0x38c06b806b0c7e 0xcc37780250016 0x25c0708008804b) (w 0x205a013c00b01ae 0x35c0358071006a 0xd6012800b01c6 0xd431f8083101d))) (q (q (w 0x9406b800b00da 0x6c18140258066 0x85403d830715e2 0x38c06b806b00f2) (w 0x6e005863f01ca 0x1ec18383430605 0x38c06b806b042a 0x8c2019c00b01ca)) (q (w 0x9c49e805f04fe 0x2c10a80d7012e 0x9c00787c0804f 0xcc31c88270b5a) (w 0x38c1938079042a 0x18401280e5016a 0x1c00580a91046 0x3c00d86ee801f))))) (q (q (q (q (w 0x1c0418468801f 0x6c00780d70016 0x1540328008800f 0x19406e803c8017) (w 0x15409880b0801f 0x1ac075800f0012 0x1394034401b8c7e 0x27c03f80db03de)) (q (w 0x9643180bd00ba 0x22013c4ed07e5 0x3a1450480a100ea 0x3ac04080e9011a) (w 0x1c402d806b0c7e 0x37400e80088067 0x7604180eb01be 0x1d6201ac0b90199))) (q (q (w 0x286a01cc39f0ba6 0xd403b809901ba 0x2a01ac63701d6 0xda01ec30b0436) (w 0xac4051862b03de 0x188c06e80aa8087 0x11e00389eb0122 0x202202ac0ad0f99)) (q (w 0x22c005405f8446 0x1ac01e809880cb 0x2dc0178138807b 0x56423780cb0976) (w 0xbe003836d0d0a 0x130c05081d700a5 0xfac08f800880a7 0x53410380e701b2)))) (q (q (q (w 0x3492034c4c30d0a 0x6f451987a31d8e 0xc9c42b891b035a 0x1e54387868500d2) (w 0x14e02984c30c8a 0x1a60b28a391ce9 0x95c6d7821d1aad 0x23400484730262)) (q (w 0x1ac31f80eb01d2 0xa443954075800e 0x18463b88bf009a 0xc1c1aa830b020a) (w 0x136035863d043a 0x2e6c44580c916d1 0x31426486850182 0x60c240407b800e))) (q (q (w 0x1c423407f88fa 0x2aac17f827a8103 0x1fac35c86ed0536 0x1c3c3b0875118b2) (w 0x1e243c9832b0662 0x1f94322891d0f2a 0x22e0e0880b0b52 0x22c1ae802f107d)) (q (w 0x29c429880b10a2 0x147c039402f8102 0x29c41f81c10fc6 0x165402f807b0246) (w 0xbc24c80550002 0x135c4f940018102 0x2ebc5878bc31792 0x1c3c2ae883f088e)))))) (q (q (q (q (q (w 0x1d843c588630f2a 0x19143c987510f12 0xbe40580810b4e 0xbc41a80a51a95) (w 0x29c23b87e50366 0x600084e310a6 0x2b443708a950319 0x7040138b6b054e)) (q (w 0x15744288053107e 0x1c3c3c585a30f9e 0x1d443c487610f2a 0x2042d486450f26) (w 0x4414880b06ba 0xa4400c4027800e 0x940f787e50476 0x19c2e78a951a0e))) (q (q (w 0x9c300852b0f6e 0x1e5438787cf0aba 0x202c322878b10c6 0x160404085a91052) (w 0x2afa000c0070002 0x3441dd874b0072 0x7444d585030a82 0xe642d384ef116a)) (q (w 0x44294027888e 0x1c3c018880a8003 0x2042d486450f2a 0xb452640018002) (w 0x64460a81a507c6 0x1b44290851b078e 0x1bfc62e88630d8e 0xb0c18883150df6)))) (q (q (q (w 0x222016c35d021e 0xa940168295052e 0x24c1ae8b4b18f2 0x4429402d839e) (w 0xbe00d88348003 0x168c03a80450619 0x4403587cf005e 0xdb400d8084805f)) (q (w 0x854540401b8002 0x1d4193807906e6 0x1c3c31f806100d6 0x191c01d8795106a) (w 0x160400d88291b66 0x642980070002 0x13c41f8aa507c9 0x20a401480a5016e))) (q (q (w 0x1c3e7880b106a 0xbdc015822c8037 0x1fc06c861b0012 0x6415383270656) (w 0x661ae81b310ae 0x215c00c832701cd 0x1c0445780250fca 0x190c3ca878b0e1e)) (q (w 0x400d8aa5152a 0x1c3e7880b108e 0x214c008880b07e2 0x45c677821e8023) (w 0x1b2443781928033 0x1d543a4870f0e02 0x13fc061401b822e 0x27cc19889ff004b))))) (q (q (q (q (w 0x34fc21f86eb069a 0xd6c1ab801b0a7e 0x73c08b81eb0032 0x9400f401989e2) (w 0x64298851d13e6 0x73c08b81eb09e2 0x2d4193804e8033 0x2bc467f891b01ba)) (q (w 0x7e0828061106a 0xa405a83270095 0x7c01d8cff1236 0xd5408280611546) (w 0x87473c804d19be 0x4017884d00d6 0x6003801106da 0xdc004803f0605))) (q (q (w 0x214a004c06b0046 0x11c2d140018002 0x1f3c00085cd13e2 0x1f9401380c68023) (w 0x6b405e80a5003f 0x84426806902c6 0x5c0e184c5108e 0x1c00087cf13e2)) (q (w 0x20a402e801e8047 0x39c0b381ad0006 0x5c0118d7500b2 0x23444f88b81098a) (w 0x4010884d106a 0x1c42887cf108e 0x2ac3388c088007 0x2cc06a804f0caa)))) (q (q (q (w 0x20a401480a50996 0x1b400387cf0002 0x102001c0110006 0x2c03c806f0542) (w 0x173464c80d5012a 0x6400d8ab68023 0x2f6c03c883504da 0x29c0bb87e5009e)) (q (w 0x5e507883f0276 0x20fc05380130fc9 0xc4058001141e 0x45c00c81868027) (w 0xaec4dc80368033 0x2344009846b11f2 0x5c05a8019106a 0x5dc0088851088e))) (q (q (w 0x283c053883f0fca 0x4ec00080210ac2 0xa4003880b0006 0xb442840119052) (w 0x211c2ae85ab1932 0xc010880b109a 0x400886ef0c6e 0x31c3774003800e)) (q (w 0xe00180110002 0x3c03b800900c9 0x1ac4148029007a 0x2600080030c72) (w 0xc31c8c9910a1 0xd4377400f8002 0x211c00780270fca 0x1840008021109a))))))) (q (q (q (q (w 0xe00380090006 0x20fc00484250001 0x2a9400a40018006 0x20a4014800d0fca) (w 0x206c02d87cf1016 0x51c00388530002 0x1e543c986c90ea2 0x206c02d87cf0c8e)) (q (w 0x206c00288530002 0xa404140038002 0x1600180011036 0x16dc01d801d1069) (w 0x440d884710a6 0xe00380050006 0x2a002c0011035 0x3540248233042e))) (q (q (w 0x842e68443056a 0x23a004c0050006 0xdc5d984890c56 0x228c038807d009e) (w 0x20a400280030002 0xa400480070052 0x1401480831052 0xc2e680508013)) (q (w 0x4fa005c00500b6 0x17a402b88630426 0x2d41a387b7017e 0x31c403181d90ba2) (w 0x16ac162867d0136 0x1c431b88a3152a 0x2c37780050376 0x211c010884d08ee)))) (q (q (q (w 0xc000811b0012 0x2ba006c007107e 0x1394043871917ea 0x2a542d5811b001a) (w 0x214403880011146 0x213400484770016 0x1442380030042 0x55c021400b800e)) (q (w 0x46c02d87e51336 0x8442688470002 0x1c400484770006 0x2a003c007000a) (w 0x228c37780070066 0x441f800908ee 0x22000c0050006 0x1400088dd0dde))) (w 0x6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h63 h64 h79 h92 h100 h122 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u84 := (R (R (R Z4033 u20 20) u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have good : Claims4 f s2722851 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4056,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u84 Z924 84),(R u101 Z1935 101),Z2859⟩,⟨Z336,(R u85 Z1159 85),(R (R Z2141 u44 44) u58 58),(R u126 Z3302 126)⟩,⟨Z510,Z1379,(R u126 Z2365 126),Z3579⟩,⟨Z684,Z1646,Z2594,Z3831⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4116,(R u65 Z67 65),(R u65 Z67 65)⟩,Z980,(R u101 Z1985 101),(R u121 Z2936 121)⟩,⟨Z429,(R u84 Z1215 84),(R (R Z2194 u44 44) u59 59),Z3325⟩,⟨(R u15 Z530 15),(R u85 Z1488 85),(R u15 Z2391 15),Z3661⟩,⟨(R u15 Z731 15),Z1732,Z2645,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4141,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u36 Z2022 36),Z3052⟩,⟨Z469,(R u57 Z1245 57),Z2255,Z3433⟩,⟨(R Z587 u44 44),Z1537,(R (R Z2461 u44 44) u64 64),Z3743⟩,⟨(R u15 Z787 15),(R Z1791 u33 33),Z2678,Z3929⟩⟩,⟨⟨Z178,(R u85 Z1108 85),(R u57 Z2067 57),(R u126 (R u121 Z3138 121) 126)⟩,⟨Z491,(R (R Z1314 u28 28) u58 58),(R u101 Z2320 101),Z3517⟩,⟨(R Z614 u92 92),(R u15 Z1565 15),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3784⟩,⟨Z821,(R (R u36 Z1844 36) u44 44),(R u126 Z2793 126),Z3957⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4062,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R Z934 u81 81),(R u101 Z1939 101),(R Z2885 u64 64)⟩,⟨Z394,(R u85 Z1169 85),Z2156,(R u126 Z3306 126)⟩,⟨Z515,(R Z1390 u92 92),(R u126 Z2369 126),Z3615⟩,⟨Z697,(R Z1654 u92 92),(R Z2616 u59 59),Z3858⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4123 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z1019 84),(R u101 Z1995 101),(R u121 Z2940 121)⟩,⟨(R u65 Z441 65),(R u84 Z1219 84),Z2202,Z3333⟩,⟨Z542,Z1501,Z2413,Z3668⟩,⟨(R u15 Z748 15),Z1757,Z2649,Z3903⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4150,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u36 Z2029 36),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z473,(R u121 Z1268 121),Z2262,Z3439⟩,⟨(R (R Z591 u28 28) u44 44),(R u126 Z1542 126),Z2474,Z3758⟩,⟨Z791,Z1811,(R u84 Z2686 84),Z3933⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1112 85),(R u57 Z2080 57),(R u126 Z3192 126)⟩,⟨Z497,(R (R Z1336 u92 92) u122 122),Z2333,Z3524⟩,⟨(R u15 Z619 15),(R (R Z1603 u79 79) u127 127),(R Z2565 u58 58),Z3792⟩,⟨(R Z825 u79 79),(R u101 Z1895 101),(R Z2802 u117 117),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4070,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z957 u17 17) u20 20),(R u37 Z1959 37),Z2909⟩,⟨Z402,Z1182,(R Z2166 u122 122),Z3310⟩,⟨(R u15 Z519 15),(R u21 Z1449 21),(R u126 Z2374 126),Z3620⟩,⟨Z718,(R Z1658 u92 92),Z2623,Z3862⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4129,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1999 101),(R u121 Z2944 121)⟩,⟨(R u65 Z449 65),Z1223,Z2218,Z3351⟩,⟨Z554,Z1514,Z2437,Z3708⟩,⟨(R u15 Z779 15),Z1765,(R u36 Z2655 36),Z3911⟩⟩,⟨⟨⟨(R u36 Z150 36),(R (R Z4164 u63 63) u127 127),(R u36 Z150 36),(R u36 Z150 36)⟩,(R u21 Z1080 21),Z2046,(R Z3099 u122 122)⟩,⟨Z477,(R u121 Z1280 121),(R Z2271 u100 100),Z3465⟩,⟨Z598,(R u126 Z1546 126),Z2483,Z3762⟩,⟨Z797,(R u36 Z1822 36),Z2753,Z3944⟩⟩,⟨⟨Z287,(R u21 Z1131 21),(R u121 Z2102 121),(R u126 Z3200 126)⟩,⟨Z501,(R (R Z1340 u92 92) u122 122),Z2344,Z3563⟩,⟨Z651,(R (R Z1628 u28 28) u64 64),Z2580,Z3820⟩,⟨Z901,(R u37 Z1907 37),(R (R Z2830 u53 53) u63 63),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4076,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z969 84),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨Z406,Z1202,Z2170,Z3319⟩,⟨(R u15 Z524 15),(R u85 Z1478 85),Z2383,Z3653⟩,⟨Z722,(R u36 Z1726 36),Z2641,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4134,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R u84 Z1040 84) u92 92),(R u36 Z2016 36),(R u121 Z3029 121)⟩,⟨Z462,Z1232,Z2222,Z3401⟩,⟨(R Z564 u79 79),(R u126 Z1530 126),(R Z2457 u44 44),Z3718⟩,⟨(R u15 Z783 15),(R u36 Z1774 36),(R u36 Z2664 36),Z3918⟩⟩,⟨⟨(R Z162 u20 20),(R u85 Z1103 85),(R Z2058 u100 100),(R (R Z3104 u92 92) u122 122)⟩,⟨Z484,Z1305,(R u37 Z2287 37),Z3500⟩,⟨Z606,(R u15 Z1556 15),Z2487,Z3776⟩,⟨Z817,(R (R u36 Z1840 36) u44 44),(R (R Z2778 u53 53) u62 62),Z3951⟩⟩,⟨⟨Z300,(R u21 Z1142 21),Z2122,(R u126 (R Z3207 u122 122) 126)⟩,⟨Z505,(R (R Z1364 u28 28) u59 59),Z2356,Z3572⟩,⟨(R (R Z668 u69 69) u79 79),Z1635,(R Z2589 u122 122),Z3825⟩,⟨(R u84 Z920 84),(R u37 Z1913 37),Z2842,(R (R Z4049 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4057,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u84 Z925 84),(R u101 Z1936 101),Z2862⟩,⟨(R (R Z347 u69 69) u79 79),(R u85 Z1166 85),(R (R Z2143 u44 44) u58 58),(R u126 Z3303 126)⟩,⟨Z511,Z1384,Z2366,Z3602⟩,⟨Z690,Z1648,Z2604,Z3832⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4117,(R u65 Z68 65),(R u65 Z68 65)⟩,Z982,(R u101 Z1986 101),(R u121 Z2937 121)⟩,⟨(R u65 Z434 65),Z1216,(R (R Z2195 u44 44) u59 59),Z3327⟩,⟨(R u15 Z531 15),(R u85 Z1490 85),(R u15 Z2395 15),Z3663⟩,⟨(R u15 Z734 15),(R Z1737 u33 33),Z2646,Z3896⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4144,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1060 85),(R u36 Z2023 36),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z470,(R u57 Z1248 57),Z2256,Z3434⟩,⟨(R (R Z588 u28 28) u44 44),Z1538,Z2465,Z3745⟩,⟨Z788,Z1808,(R u84 Z2680 84),Z3930⟩⟩,⟨⟨(R u84 Z179 84),(R u85 Z1109 85),(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨Z492,Z1319,Z2325,Z3519⟩,⟨(R Z615 u92 92),(R u15 Z1570 15),Z2541,Z3786⟩,⟨Z822,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u126 Z2794 126),Z3958⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4064 u63 63) u127 127),Z35,Z35⟩,Z936,(R u101 Z1940 101),Z2906⟩,⟨Z396,(R u85 Z1170 85),Z2158,Z3307⟩,⟨Z516,(R Z1391 u92 92),(R u126 Z2371 126),Z3616⟩,⟨Z698,(R Z1655 u92 92),(R Z2618 u59 59),Z3859⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,(R u84 Z1025 84),(R u101 Z1996 101),(R u121 Z2941 121)⟩,⟨(R u65 Z443 65),(R u84 Z1220 84),Z2205,Z3335⟩,⟨Z546,Z1503,(R (R Z2432 u79 79) u127 127),Z3670⟩,⟨(R u15 Z749 15),Z1758,(R u36 Z2650 36),Z3907⟩⟩,⟨⟨⟨Z139,Z4151,Z139,Z139⟩,Z1076,(R u36 Z2030 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨Z474,(R u121 Z1271 121),Z2265,Z3447⟩,⟨Z592,Z1543,Z2476,Z3759⟩,⟨Z793,(R (R Z1813 u97 97) u100 100),(R u84 Z2688 84),Z3936⟩⟩,⟨⟨Z261,Z1128,(R u121 Z2093 121),(R u126 Z3193 126)⟩,⟨Z498,(R (R Z1337 u92 92) u122 122),Z2336,Z3525⟩,⟨(R u15 Z621 15),(R (R Z1605 u79 79) u127 127),(R Z2567 u58 58),Z3810⟩,⟨(R Z826 u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2806,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4071,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z959 u17 17) u20 20),(R u37 Z1960 37),Z2910⟩,⟨Z403,Z1190,(R Z2167 u122 122),(R Z3315 u127 127)⟩,⟨Z520,(R u21 Z1452 21),(R u126 Z2375 126),Z3639⟩,⟨Z719,Z1712,Z2630,Z3863⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4130,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R u84 Z1037 84) u92 92),(R u101 Z2000 101),(R (R u121 Z2945 121) u122 122)⟩,⟨Z455,(R u84 Z1225 84),Z2219,Z3352⟩,⟨Z558,(R Z1524 u62 62),Z2439,Z3712⟩,⟨(R u15 Z780 15),(R u36 Z1770 36),Z2658,Z3914⟩⟩,⟨⟨⟨(R u36 Z154 36),(R (R Z4166 u63 63) u127 127),(R u36 Z154 36),(R u36 Z154 36)⟩,(R u21 Z1081 21),Z2051,(R (R Z3100 u92 92) u122 122)⟩,⟨Z478,(R Z1282 u81 81),(R Z2273 u100 100),Z3467⟩,⟨Z600,Z1547,Z2484,Z3763⟩,⟨Z814,(R u36 Z1825 36),Z2765,Z3945⟩⟩,⟨⟨Z288,(R u21 Z1132 21),(R u121 Z2106 121),(R u126 Z3204 126)⟩,⟨Z502,Z1341,Z2347,Z3564⟩,⟨Z663,(R (R Z1629 u28 28) u64 64),Z2583,Z3821⟩,⟨Z903,(R u37 Z1908 37),(R (R Z2832 u53 53) u63 63),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z4078 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z970 84),(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨(R u1 Z408 1),(R Z1205 u20 20),Z2188,Z3321⟩,⟨(R u15 Z525 15),(R u85 Z1481 85),(R u15 Z2386 15),Z3654⟩,⟨Z723,(R u36 Z1727 36),Z2642,Z3870⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4137,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R u84 Z1041 84) u92 92),(R u36 Z2017 36),(R u121 Z3039 121)⟩,⟨Z463,Z1235,Z2250,Z3412⟩,⟨Z565,Z1532,(R (R Z2458 u44 44) u64 64),Z3721⟩,⟨(R u15 Z784 15),(R u36 Z1775 36),Z2674,Z3923⟩⟩,⟨⟨Z172,(R u85 Z1104 85),(R Z2059 u100 100),Z3105⟩,⟨Z486,(R (R Z1310 u28 28) u58 58),(R u101 Z2304 101),Z3501⟩,⟨Z609,Z1558,Z2488,Z3780⟩,⟨Z818,(R u36 Z1841 36),(R u126 Z2790 126),Z3952⟩⟩,⟨⟨(R u15 Z308 15),(R u21 Z1144 21),Z2135,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z506,(R (R Z1365 u28 28) u59 59),(R u126 Z2358 126),Z3574⟩,⟨(R (R Z670 u69 69) u79 79),Z1640,(R Z2591 u122 122),Z3828⟩,⟨(R u84 Z921 84),(R u101 Z1932 101),Z2851,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4058,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,(R u101 Z1937 101),(R Z2880 u64 64)⟩,⟨Z379,(R u85 Z1167 85),Z2152,(R u126 Z3304 126)⟩,⟨Z512,(R Z1388 u92 92),(R u126 Z2367 126),Z3613⟩,⟨Z691,Z1652,Z2613,Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4120,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z988 u81 81),(R u101 Z1987 101),(R u121 Z2938 121)⟩,⟨(R u65 Z437 65),Z1217,Z2200,Z3328⟩,⟨Z532,Z1496,(R u15 Z2400 15),Z3665⟩,⟨(R u15 Z745 15),Z1755,Z2647,Z3901⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4145,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),Z2025,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z471,(R u57 Z1251 57),Z2259,Z3436⟩,⟨(R (R Z589 u28 28) u44 44),(R u126 Z1539 126),Z2468,Z3746⟩,⟨Z789,Z1809,(R u84 Z2682 84),Z3931⟩⟩,⟨⟨(R u84 Z181 84),(R u85 Z1110 85),(R u57 Z2074 57),(R u126 Z3186 126)⟩,⟨Z495,Z1322,Z2329,Z3521⟩,⟨(R Z616 u92 92),Z1580,(R Z2562 u58 58),Z3789⟩,⟨Z823,(R u101 Z1889 101),(R u126 Z2796 126),(R (R Z3960 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4068,(R u1 Z37 1),(R u1 Z37 1)⟩,Z954,(R u101 Z1941 101),Z2907⟩,⟨Z400,(R u85 Z1171 85),Z2161,Z3308⟩,⟨(R u15 Z517 15),(R Z1392 u92 92),(R u126 Z2372 126),Z3618⟩,⟨Z700,Z1656,(R Z2619 u59 59),Z3860⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4125,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z1028 84),(R u101 Z1997 101),(R u121 Z2942 121)⟩,⟨(R u65 Z446 65),(R u84 Z1221 84),Z2206,Z3339⟩,⟨Z547,Z1511,(R (R Z2434 u79 79) u127 127),Z3680⟩,⟨Z777,(R (R Z1760 u97 97) u100 100),Z2652,Z3908⟩⟩,⟨⟨⟨Z141,(R (R Z4153 u63 63) u127 127),Z141,Z141⟩,(R u21 Z1077 21),Z2031,Z3086⟩,⟨Z475,(R u121 Z1274 121),Z2268,Z3452⟩,⟨Z593,(R u126 Z1544 126),Z2480,Z3760⟩,⟨Z795,(R (R Z1814 u97 97) u100 100),(R u84 Z2691 84),Z3937⟩⟩,⟨⟨Z262,Z1129,(R u121 Z2096 121),(R u126 Z3198 126)⟩,⟨Z499,(R (R Z1338 u92 92) u122 122),Z2340,Z3546⟩,⟨(R u15 Z622 15),Z1606,Z2577,Z3816⟩,⟨(R Z827 u79 79),Z1905,Z2812,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4072,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z967 84),(R u37 Z1961 37),Z2911⟩,⟨Z404,Z1191,(R Z2168 u122 122),Z3317⟩,⟨Z521,(R u21 Z1455 21),Z2377,Z3645⟩,⟨Z720,(R u36 Z1723 36),Z2636,Z3864⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4132 u63 63) u127 127),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u84 Z1038 84),Z2009,(R u121 Z3027 121)⟩,⟨Z459,(R u84 Z1226 84),Z2220,Z3388⟩,⟨(R Z559 u79 79),(R Z1525 u62 62),Z2444,Z3713⟩,⟨(R u15 Z781 15),(R u36 Z1771 36),(R u36 Z2659 36),Z3915⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1083 21),Z2052,(R (R Z3101 u92 92) u122 122)⟩,⟨Z479,Z1288,Z2276,Z3488⟩,⟨Z602,Z1553,Z2485,Z3764⟩,⟨Z815,(R u36 Z1831 36),Z2766,Z3946⟩⟩,⟨⟨(R Z296 u69 69),(R u21 Z1133 21),(R u121 Z2109 121),(R u126 (R Z3205 u122 122) 126)⟩,⟨Z503,Z1358,(R Z2353 u62 62),Z3569⟩,⟨(R (R Z665 u69 69) u79 79),(R (R Z1631 u28 28) u64 64),Z2586,Z3823⟩,⟨(R (R Z904 u17 17) u20 20),(R u37 Z1910 37),Z2838,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z971 84),(R u37 Z1974 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨(R u1 Z411 1),(R u84 Z1213 84),(R (R Z2191 u44 44) u59 59),Z3322⟩,⟨Z528,(R u85 Z1482 85),Z2387,Z3656⟩,⟨(R u15 Z729 15),(R u36 Z1728 36),Z2643,Z3875⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1044 21),(R u36 Z2018 36),(R u121 Z3040 121)⟩,⟨Z465,(R u57 Z1239 57),Z2252,Z3417⟩,⟨Z567,(R u126 Z1533 126),(R Z2459 u64 64),Z3722⟩,⟨(R u15 Z785 15),Z1782,Z2675,Z3924⟩⟩,⟨⟨(R u84 Z173 84),(R u85 Z1106 85),(R Z2060 u100 100),(R (R (R Z3129 u53 53) u62 62) u63 63)⟩,⟨Z488,(R (R Z1311 u28 28) u58 58),(R u101 Z2310 101),Z3505⟩,⟨(R Z612 u92 92),(R u15 Z1559 15),(R u57 Z2490 57),Z3782⟩,⟨Z819,(R (R u36 Z1842 36) u44 44),Z2791,Z3953⟩⟩,⟨⟨(R Z323 u5 5),(R u85 Z1156 85),(R (R Z2138 u44 44) u58 58),(R u126 (R Z3210 u122 122) 126)⟩,⟨Z507,(R (R Z1366 u28 28) u59 59),(R u126 Z2361 126),Z3577⟩,⟨Z671,Z1641,(R Z2592 u122 122),Z3829⟩,⟨(R u84 Z922 84),(R u101 Z1933 101),(R (R Z2856 u117 117) u127 127),Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4061,(R u65 Z25 65),(R u65 Z25 65)⟩,Z929,(R u101 Z1938 101),(R Z2884 u64 64)⟩,⟨Z391,(R u85 Z1168 85),Z2154,(R u126 Z3305 126)⟩,⟨(R u15 Z513 15),(R Z1389 u92 92),Z2368,Z3614⟩,⟨Z694,(R Z1653 u92 92),(R Z2615 u59 59),Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4121,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z1018 84),(R u101 Z1988 101),(R u121 Z2939 121)⟩,⟨(R u65 Z440 65),Z1218,Z2201,Z3331⟩,⟨Z541,Z1500,Z2409,Z3666⟩,⟨(R u15 Z747 15),Z1756,Z2648,Z3902⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4147 u63 63) u127 127),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),(R u36 Z2028 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨Z472,(R u121 Z1265 121),Z2261,Z3437⟩,⟨(R (R Z590 u28 28) u44 44),(R u126 Z1541 126),Z2471,Z3756⟩,⟨Z790,Z1810,Z2684,Z3932⟩⟩,⟨⟨(R u84 Z184 84),(R u85 Z1111 85),(R u57 Z2076 57),(R u126 Z3188 126)⟩,⟨Z496,Z1331,Z2330,Z3522⟩,⟨(R Z617 u92 92),Z1584,(R Z2563 u58 58),Z3791⟩,⟨(R Z824 u79 79),(R u101 Z1891 101),(R u126 Z2797 126),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4069,(R u1 Z38 1),(R u1 Z38 1)⟩,Z956,Z1958,Z2908⟩,⟨Z401,Z1180,(R Z2164 u122 122),Z3309⟩,⟨(R u15 Z518 15),Z1393,Z2373,Z3619⟩,⟨Z709,(R Z1657 u92 92),(R Z2620 u59 59),Z3861⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4126,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z1031 84),(R u101 Z1998 101),(R u121 Z2943 121)⟩,⟨(R u65 Z447 65),Z1222,Z2217,Z3341⟩,⟨Z548,Z1512,Z2435,Z3707⟩,⟨(R u15 Z778 15),(R (R Z1761 u97 97) u100 100),(R u36 Z2653 36),Z3909⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4162,(R u36 Z148 36),(R u36 Z148 36)⟩,(R u21 Z1078 21),Z2045,Z3095⟩,⟨Z476,(R u121 Z1277 121),(R Z2270 u100 100),Z3460⟩,⟨Z596,(R u126 Z1545 126),Z2482,Z3761⟩,⟨Z796,(R u36 Z1819 36),(R Z2694 u100 100),(R (R Z3939 u63 63) u127 127)⟩⟩,⟨⟨Z284,(R u21 Z1130 21),(R u121 Z2100 121),(R u126 Z3199 126)⟩,⟨Z500,(R Z1339 u122 122),Z2342,Z3551⟩,⟨(R Z643 u5 5),(R Z1627 u28 28),Z2579,Z3817⟩,⟨Z883,(R u37 Z1906 37),Z2813,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4075,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z968 84),(R u37 Z1962 37),(R u57 Z2926 57)⟩,⟨Z405,Z1197,(R Z2169 u122 122),Z3318⟩,⟨Z522,(R u85 Z1475 85),Z2382,Z3652⟩,⟨Z721,(R u36 Z1724 36),Z2639,Z3866⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4133,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R u84 Z1039 84) u92 92),Z2011,(R u121 Z3028 121)⟩,⟨Z460,(R u84 Z1227 84),Z2221,Z3395⟩,⟨(R Z560 u79 79),Z1527,(R (R Z2456 u44 44) u64 64),Z3716⟩,⟨(R u15 Z782 15),(R u36 Z1773 36),(R u36 Z2661 36),(R (R Z3917 u63 63) u127 127)⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1085 21),Z2057,(R (R Z3102 u92 92) u122 122)⟩,⟨Z480,Z1296,(R u37 Z2278 37),Z3495⟩,⟨Z604,Z1554,Z2486,Z3775⟩,⟨Z816,(R (R u36 Z1839 36) u44 44),(R (R Z2777 u53 53) u62 62),Z3950⟩⟩,⟨⟨(R Z298 u69 69),(R u21 Z1140 21),Z2117,(R u126 (R Z3206 u122 122) 126)⟩,⟨Z504,(R (R Z1363 u28 28) u59 59),(R Z2354 u62 62),Z3570⟩,⟨(R (R Z666 u69 69) u79 79),(R (R Z1632 u28 28) u64 64),(R Z2588 u122 122),Z3824⟩,⟨(R (R Z906 u17 17) u20 20),(R u37 Z1911 37),Z2839,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z972 84),Z1983,(R u121 Z2935 121)⟩,⟨(R u1 Z417 1),(R u84 Z1214 84),(R (R Z2193 u44 44) u59 59),Z3323⟩,⟨(R u15 Z529 15),(R u85 Z1487 85),(R u15 Z2389 15),Z3658⟩,⟨(R u15 Z730 15),Z1729,Z2644,Z3881⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4140 u63 63) u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1046 21),Z2019,(R u121 Z3041 121)⟩,⟨Z466,(R u57 Z1242 57),Z2253,Z3432⟩,⟨Z576,(R u126 Z1536 126),(R (R Z2460 u44 44) u64 64),Z3724⟩,⟨(R u15 Z786 15),Z1785,(R u84 Z2677 84),Z3925⟩⟩,⟨⟨(R u84 Z175 84),(R u85 Z1107 85),Z2064,(R u126 (R u121 Z3137 121) 126)⟩,⟨Z489,(R (R Z1312 u28 28) u58 58),(R u101 Z2311 101),Z3506⟩,⟨Z613,(R u15 Z1561 15),(R u121 Z2516 121),Z3783⟩,⟨Z820,(R (R u36 Z1843 36) u44 44),Z2792,Z3954⟩⟩,⟨⟨Z332,(R u85 Z1157 85),(R (R Z2140 u44 44) u58 58),(R u126 Z3301 126)⟩,⟨Z508,(R Z1367 u59 59),Z2362,Z3578⟩,⟨Z683,Z1642,(R Z2593 u122 122),Z3830⟩,⟨(R u84 Z923 84),(R u101 Z1934 101),(R (R Z2858 u117 117) u127 127),Z4055⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
