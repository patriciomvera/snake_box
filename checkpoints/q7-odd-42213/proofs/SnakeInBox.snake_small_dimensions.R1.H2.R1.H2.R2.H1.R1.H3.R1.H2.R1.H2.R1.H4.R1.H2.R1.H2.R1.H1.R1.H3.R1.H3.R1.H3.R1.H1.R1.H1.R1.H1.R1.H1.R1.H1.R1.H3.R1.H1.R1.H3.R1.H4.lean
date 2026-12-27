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
private def s2720204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14362214486) (lf 57349) (lf 57349)) (lf 127005875314855) (lf 7583965261) (lf 3309863)) (node (lf 95117487743109) (lf 16040452263) (lf 51133398294557) (lf 3309923)) (node (lf 1237015) (lf 35738222026781) (lf 9076870068535266164902) (lf 126454038577176)) (node (lf 6375858209) (lf 56630687883271) (lf 2023607) (lf 12080119860))) (node (node (node (lf 2483134469) (lf 15436021862) (lf 2483134469) (lf 2483134469)) (lf 1044931881915957412) (lf 14698602707) (lf 3522871)) (node (lf 1543675923) (lf 3691405331) (lf 6510338135) (lf 3408241)) (node (lf 47832446984199) (lf 4362592315) (lf 1925227) (lf 125354795368476)) (node (lf 6509830161) (lf 647245) (lf 1827007) (lf 12214599734))) (node (node (lf 1543577607) (lf 1053944579064430754) (lf 1761367) (lf 3342663)) (node (lf 46731190509587) (lf 99517749035156) (lf 8634112179769926238370) (lf 3187075)) (node (lf 88520954929301) (lf 1441187618913386528) (lf 15906480301) (lf 14227767331)) (node (lf 417827) (lf 7315529805) (lf 3547567) (lf 917568))) (node (node (lf 7305658333200028598407) (lf 8707709976289488437388) (lf 14564376788) (lf 3490135)) (node (lf 117108257235091) (lf 1107989974220062870) (lf 1044961022799544484) (lf 126453501706256)) (node (lf 51131384569883) (lf 55531042086981) (lf 13577312605488510795824) (lf 1335416)) (node (lf 125905424130181) (lf 7449731143) (lf 3490073) (lf 1597552)))) (node (node (node (node (lf 1335429) (lf 876640) (lf 1335429) (lf 1335429)) (lf 127005875298439) (lf 7583965201) (lf 3244331)) (node (lf 1171471) (lf 8781505959783715618958) (lf 51132995575837) (lf 3457383)) (node (lf 1677910023) (lf 33538661785629) (lf 66527500755045) (lf 10201530392)) (node (lf 10551960966120767406094) (lf 127007486173319) (lf 25233924200) (lf 117659824472116))) (node (node (node (lf 9463472261) (lf 1925240) (lf 9463472261) (lf 9463472261)) (lf 1044931881915941000) (lf 1744981) (lf 3326269)) (node (lf 10134659219) (lf 12550856883) (lf 14967070935) (lf 3506545)) (node (lf 118207768879239) (lf 4228341815) (lf 1007723) (lf 10469965852)) (node (lf 35736342732817) (lf 1679555) (lf 3187075) (lf 15772074038))) (node (node (lf 2617368583) (lf 7315267629) (lf 1540282755446259734) (lf 3490121)) (node (lf 46731190542357) (lf 1396149973036711974) (lf 55531981545509) (lf 3383707)) (node (lf 7969714099905612644488) (lf 680003) (lf 62129856897071) (lf 786467)) (node (lf 1466531) (lf 14027432133) (lf 3326217) (lf 14362001475))) (node (node (lf 1677795333) (lf 3288719375) (lf 6376104027) (lf 3244381)) (node (lf 86321931657349) (lf 4094124083) (lf 61029808136231) (lf 85772107743256)) (node (lf 88521223397517) (lf 125907840311429) (lf 811059) (lf 1376323)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 3391773) (lf 14227865684)))) (node (node (node (node (lf 1597575) (lf 126459138850916) (lf 1597575) (lf 1597575)) (lf 8486322024707295297670) (lf 5839167571) (lf 3391797)) (node (lf 1187857) (lf 62126769446929) (lf 14832853149) (lf 3260781)) (node (lf 47830433718279) (lf 12685107381) (lf 8121032807) (lf 98966515908636)) (node (lf 1318945) (lf 5436399685) (lf 25233924200) (lf 12080472116))) (node (node (lf 11074117765) (lf 1417379) (lf 1531270608053633044) (lf 3440961)) (node (lf 14161207443) (lf 33538661720085) (lf 1585320401457348688) (lf 3252619)) (node (lf 819738705199775878) (lf 105015844192430) (lf 1941613) (lf 12080930868)) (node (lf 53330676293649) (lf 1794255) (lf 3260675) (lf 1597504))) (node (node (lf 10134560903) (lf 11879686309) (lf 122609976533143) (lf 3244363)) (node (lf 29139004465157) (lf 11437260579116744491030) (lf 13134550210374361710628) (lf 11275468816)) (node (lf 972865490711117960) (lf 1728707) (lf 16040911023) (lf 15435874339)) (node (lf 55528894275589) (lf 13758931085) (lf 3358995) (lf 15302418532))) (node (node (lf 92918464454791) (lf 4228243471) (lf 6376087635) (lf 3318163)) (node (lf 117108257235077) (lf 12819341499) (lf 13208364209916567142438) (lf 98966247473176)) (node (lf 8117414157133615939724) (lf 1630279) (lf 2023635) (lf 1376352)) (node (lf 56628003266567) (lf 13893165199) (lf 3178789) (lf 15772319828)))) (node (node (node (node (lf 1089541) (lf 15301804132) (lf 1089541) (lf 1089541)) (lf 128104447402121) (lf 5839151123) (lf 3408183)) (node (lf 7674638256168252850316) (lf 3691421747) (lf 1826911) (lf 3244399)) (node (lf 47832446984211) (lf 12685058205) (lf 8121098345) (lf 13087506460)) (node (lf 2214797329) (lf 1477237857751449668) (lf 1810621) (lf 12214337590))) (node (node (lf 13221798021) (lf 1532079) (lf 990910679573217428) (lf 3547567)) (node (lf 1220629) (lf 1387141674136010772) (lf 1859683) (lf 3449251)) (node (lf 1261025489527685140) (lf 1441187619047702576) (lf 13429720636300764741676) (lf 1335360)) (node (lf 10805772432) (lf 1053962173398220994) (lf 3416479) (lf 15301640256))) (node (node (lf 13355835527) (lf 11611185293) (lf 9076770979996205891734) (lf 3359055)) (node (lf 83417800140907063963435012) (lf 855784546461073558) (lf 130307766132901) (lf 13087408144)) (node (lf 120409073885339) (lf 6778626117) (lf 62129856946225) (lf 1925283)) (node (lf 95119098552453) (lf 6376005711) (lf 3375385) (lf 1925187))) (node (node (lf 92919001325701) (lf 11879702671) (lf 999920078253867162) (lf 3473761)) (node (lf 117110136348821) (lf 12550824091) (lf 131407143526599) (lf 116558433779736)) (node (lf 4228128795) (lf 6912925767) (lf 1728691) (lf 1925288)) (node (lf 100617059377319) (lf 6510223439) (lf 3326245) (lf 125358687682646))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 14362280022) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 127004935774343) (lf 62128917192781) (lf 3326247)) (node (lf 95118293082253) (lf 12819226767) (lf 53332555767885) (lf 3391845)) (node (lf 1677910035) (lf 35738221977645) (lf 9076870067985174806694) (lf 10201423896)) (node (lf 6375563287) (lf 98531217821735768159698950) (lf 16577781975) (lf 12080144436))) (node (node (node (lf 2483200005) (lf 917611) (lf 2483200005) (lf 2483200005)) (lf 8560081976655523119240) (lf 14430134419) (lf 3359035)) (node (lf 1812111379) (lf 12282405043) (lf 6510338127) (lf 3441009)) (node (lf 100615582834835) (lf 35738356211759) (lf 893035) (lf 126454307012636)) (node (lf 6510092321) (lf 745551) (lf 16040845503) (lf 125356540198966))) (node (node (lf 2617319431) (lf 1417261) (lf 1540282755446358086) (lf 3408201)) (node (lf 46732801122323) (lf 846776247694688404) (lf 1876069) (lf 3219847)) (node (lf 119307280507029) (lf 1597507) (lf 1067481769849749676) (lf 14228414548)) (node (lf 811043) (lf 6241755205) (lf 3383707) (lf 983104))) (node (node (lf 1122313) (lf 1433647) (lf 14564376728) (lf 3539287)) (node (lf 99516339626131) (lf 9076653868811560468630) (lf 1062975421309026468) (lf 15771762704)) (node (lf 51129505521685) (lf 55531042021381) (lf 13577312605488242360368) (lf 12080971828)) (node (lf 125906229502117) (lf 7449862223) (lf 3522841) (lf 983107)))) (node (node (node (node (lf 1597573) (lf 1925216) (lf 1597573) (lf 1597573)) (lf 6715398561535624495238) (lf 62128917192721) (lf 3260715)) (node (lf 9961593105863934074886) (lf 1450033) (lf 12839366271999406604316) (lf 3539303)) (node (lf 3691192343) (lf 11658630518499585654812) (lf 7047274597) (lf 10469269532)) (node (lf 10551960982613844508694) (lf 127008023044231) (lf 25233924200) (lf 12080382004))) (node (node (node (lf 10000343173) (lf 983152) (lf 10000343173) (lf 10000343173)) (lf 483373) (lf 51132995510293) (lf 3350935)) (node (lf 10403094675) (lf 12282388627) (lf 14967038159) (lf 3539313)) (node (lf 118209782161559) (lf 4228309039) (lf 1941739) (lf 1376291)) (node (lf 53330676293661) (lf 1794253) (lf 3195139) (lf 12214730806))) (node (node (lf 2617434119) (lf 4094009381) (lf 122610110881991) (lf 3539273)) (node (lf 29138736029701) (lf 1396149973036711958) (lf 59930162274341) (lf 83572547584016)) (node (lf 972865490711134356) (lf 811075) (lf 13503521126143666798638) (lf 1335392)) (node (lf 1859747) (lf 14027432077) (lf 3211535) (lf 14362894422))) (node (node (lf 1677860873) (lf 7449485359) (lf 6241869907) (lf 3277149)) (node (lf 99516339658901) (lf 4094124059) (lf 13208364209916567371846) (lf 10200834072)) (node (lf 103914654638235) (lf 125908377182341) (lf 679987) (lf 1597608)) (node (lf 8412526040113556504708) (lf 14027448463) (lf 3359007) (lf 125358553464916)))) (node (node (node (node (lf 1335443) (lf 15301697636) (lf 1335443) (lf 1335443)) (lf 97318121824421) (lf 6107603027) (lf 3506485)) (node (lf 6493974569610265067656) (lf 97318524493969) (lf 14832804045) (lf 3309933)) (node (lf 47832447000599) (lf 12685107357) (lf 66528037642341) (lf 100066027552796)) (node (lf 2214830105) (lf 4765294601) (lf 8255135803) (lf 15772057652))) (node (node (lf 13221601413) (lf 1532077) (lf 1531274456545656852) (lf 3473729)) (node (lf 12013756563) (lf 1387141674136125476) (lf 1585320401457348640) (lf 3375481)) (node (lf 963853893275631750) (lf 35738356260913) (lf 62129722662989) (lf 12214255651)) (node (lf 88521223381137) (lf 1925327) (lf 3293443) (lf 14227767360))) (node (node (lf 11208302727) (lf 12685025453) (lf 9076798002144061571270) (lf 3260747)) (node (lf 46731190509573) (lf 105015642841239) (lf 13134568226422339960868) (lf 98965710602256)) (node (lf 3959660571) (lf 1859779) (lf 131407143362735) (lf 15436374118)) (node (lf 10773132750418740527108) (lf 15906480269) (lf 3178773) (lf 15435874371))) (node (node (lf 92919001325703) (lf 7449600047) (lf 14832853147) (lf 3375457)) (node (lf 117110136316053) (lf 12685107379) (lf 131407277777095) (lf 100065759117336)) (node (lf 8117414155484147122316) (lf 5839118407) (lf 2023603) (lf 15302197348)) (node (lf 56628540137479) (lf 14966972559) (lf 3195173) (lf 14227996756)))) (node (node (node (node (lf 1409359877) (lf 15435915366) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 14430150867) (lf 3424567)) (node (lf 7674638256168252850312) (lf 3959857203) (lf 53332690034775) (lf 3285391)) (node (lf 3691175943) (lf 12684992669) (lf 128108608659625) (lf 116558702215196)) (node (lf 4362346521) (lf 1477237857080344584) (lf 15839494332) (lf 13087719478))) (node (node (lf 7231862348606289805445) (lf 1925295) (lf 972894631594852500) (lf 3211591)) (node (lf 15944596496403) (lf 103915996881045) (lf 6913040483) (lf 3473785)) (node (lf 1261021641035644936) (lf 1441187619047702560) (lf 15906676941) (lf 1597475)) (node (lf 1335331) (lf 1679437) (lf 3449251) (lf 15435874368))) (node (node (lf 11208417415) (lf 15906218149) (lf 9076798002144061472918) (lf 3391829)) (node (lf 83418980840616371454885892) (lf 1107989974220161190) (lf 130307497435301) (lf 116557896908816)) (node (lf 102265051635858) (lf 6778691653) (lf 62129722499121) (lf 917539)) (node (lf 125905692598437) (lf 7449747535) (lf 3408153) (lf 1597547))) (node (node (lf 92919001391241) (lf 16040468655) (lf 1810525) (lf 3490145)) (node (lf 117110136283269) (lf 855787295844221082) (lf 9076870068535266394310) (lf 117657945423896)) (node (lf 2214780943) (lf 5839052807) (lf 135255098540210) (lf 1376368)) (node (lf 96218610196615) (lf 7583965263) (lf 3162407) (lf 126458199326806))))) (node (node (node (node (node (lf 1106053) (lf 15301640288) (lf 1106053) (lf 1106053)) (lf 100617059360903) (lf 7584096337) (lf 3162411)) (node (lf 112710479126669) (lf 16040583343) (lf 53332555767837) (lf 3457381)) (node (lf 30238247673875) (lf 35738221977629) (lf 1908841) (lf 15771828248)) (node (lf 6375858199) (lf 127008023109831) (lf 16577781943) (lf 13087703092))) (node (node (node (lf 4630683653) (lf 1925232) (lf 4630683653) (lf 4630683653)) (lf 1044928033423917192) (lf 14698569875) (lf 3277117)) (node (lf 1812127763) (lf 12550840499) (lf 6376087639) (lf 3457393)) (node (lf 118207768879251) (lf 4362592311) (lf 909419) (lf 15771861020)) (node (lf 35736342732825) (lf 12175328519692063703106) (lf 135255903944894) (lf 126456051843126))) (node (node (lf 4764803079) (lf 3288703013) (lf 1540282755446358038) (lf 3424585)) (node (lf 15944596496389) (lf 103366241058964) (lf 59930162520133) (lf 3309947)) (node (lf 119307817394313) (lf 565315) (lf 1957999) (lf 14362001443)) (node (lf 1351843) (lf 7315497029) (lf 3178761) (lf 14227767363))) (node (node (lf 1140924423) (lf 3288719399) (lf 14564360344) (lf 3178845)) (node (lf 117108525670547) (lf 1531963) (lf 1062977070777794724) (lf 9664593936)) (node (lf 51131384569877) (lf 125908377247941) (lf 13577312604388730732592) (lf 12215189558)) (node (lf 125905692565637) (lf 100949364644900102929432590) (lf 3293467) (lf 1597560)))) (node (node (node (node (lf 1204359) (lf 917600) (lf 1204359) (lf 1204359)) (lf 8486322024707362447522) (lf 14027440332) (lf 3309867)) (node (lf 96216999387271) (lf 62126769446959) (lf 12839352759550854397980) (lf 3178861)) (node (lf 5838675991) (lf 11658617006051033448476) (lf 66528037642343) (lf 10940022812)) (node (lf 10551960982613844508686) (lf 963883583311200390) (lf 3080313) (lf 125356405981236))) (node (node (lf 11074084997) (lf 10994736881380318609442) (lf 1531274456545771588) (lf 3375425)) (node (lf 14161191059) (lf 6863008549520194945170) (lf 122610177982670) (lf 3359091)) (node (lf 118209782145171) (lf 12819325111) (lf 1958123) (lf 1376419)) (node (lf 35736342700049) (lf 1925325) (lf 3227907) (lf 12214796342))) (node (node (lf 4764917767) (lf 7315234853) (lf 122610110881943) (lf 3162443)) (node (lf 46730922074117) (lf 1396146124410372118) (lf 13134568226422340206660) (lf 9663963152)) (node (lf 972861642219094152) (lf 1614019) (lf 13503516619794991923246) (lf 15301640227)) (node (lf 1351717) (lf 14832738501) (lf 3293455) (lf 786499))) (node (node (lf 9739988966106397196292) (lf 4228243495) (lf 8255152219) (lf 3293533)) (node (lf 117108525703317) (lf 8254890043) (lf 13208364209916567371814) (lf 10939990040)) (node (lf 6936696433977169445004) (lf 954875284410613892) (lf 1666398938913718322) (lf 14228455508)) (node (lf 1368103) (lf 14966972615) (lf 3490079) (lf 126458065109076)))) (node (node (node (node (lf 1597587) (lf 15772450916) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 5704933395) (lf 3522869)) (node (lf 7674566190327676371080) (lf 97318390276241) (lf 14832803997) (lf 3342701)) (node (lf 3691175955) (lf 103915996946589) (lf 7584161893) (lf 10469507100)) (node (lf 4362346525) (lf 5436399625) (lf 1702428286225432634) (lf 12080513076))) (node (node (lf 11074183301) (lf 1925293) (lf 117112149942421) (lf 3506497)) (node (lf 14161240211) (lf 1387141674136125460) (lf 1585320401457250336) (lf 3408249)) (node (lf 963870385950048390) (lf 35738356260897) (lf 62129722662957) (lf 12215148598)) (node (lf 10805805208) (lf 1794243) (lf 3326211) (lf 14362001472))) (node (node (lf 13355786375) (lf 15906250925) (lf 8191327264458147414166) (lf 3293515)) (node (lf 46732801187861) (lf 100617327796375) (lf 130307497681093) (lf 100065222246416)) (node (lf 10404369013426366930962) (lf 1613893) (lf 16040714415) (lf 1925155)) (node (lf 10773348923200854310916) (lf 1695823) (lf 3277077) (lf 15436636262))) (node (node (lf 84122371432581) (lf 11879702695) (lf 14967070931) (lf 3408225)) (node (lf 99516339626117) (lf 12685107355) (lf 131407277777063) (lf 10201071640)) (node (lf 8117414157133615890572) (lf 6912860231) (lf 1859795) (lf 15436415078)) (node (lf 10846928735012479320070) (lf 16040714383) (lf 3227941) (lf 14228062292)))) (node (node (node (node (lf 2483101701) (lf 15772467302) (lf 2483101701) (lf 2483101701)) (lf 128104447385737) (lf 14698586323) (lf 3473719)) (node (lf 7674638256168252833928) (lf 3557187603) (lf 6510338139) (lf 3309935)) (node (lf 5838659591) (lf 1564735) (lf 15638249700) (lf 117658213859356)) (node (lf 6509830169) (lf 1477237857751449608) (lf 1958111) (lf 116560447045686))) (node (node (lf 1105927) (lf 1532067) (lf 990909030104334484) (lf 3227975)) (node (lf 29138736029715) (lf 103366241173668) (lf 106993846205060452603936802) (lf 3506553)) (node (lf 1261025489527685128) (lf 11806208975238779502624) (lf 15906676909) (lf 1335363)) (node (lf 303139) (lf 5436448837) (lf 3482023) (lf 876608))) (node (node (lf 13355901063) (lf 15906349229) (lf 9076798001593970114710) (lf 3359063)) (node (lf 86321931657363) (lf 1107989974220161174) (lf 1062977070778040516) (lf 117657408552976)) (node (lf 119859250946194) (lf 5704818693) (lf 13577312605488510992464) (lf 1335408)) (node (lf 99517145063557) (lf 5436465167) (lf 3424537) (lf 1925315))) (node (node (lf 684626317392527492) (lf 12819226791) (lf 53332555817045) (lf 3514795)) (node (lf 6641530511650192507012) (lf 1548349) (lf 9076870068535266394278) (lf 10201333784)) (node (lf 4228128791) (lf 6912794631) (lf 2023655) (lf 1376376)) (node (lf 127005338443943) (lf 62128917192783) (lf 3211559) (lf 14362173526))))) (node (node (node (node (node (lf 1204357) (lf 15435874400) (lf 1204357) (lf 1204357)) (lf 127005875364007) (lf 6510223377) (lf 3195179)) (node (lf 918828891648401540) (lf 16040452239) (lf 53332555702301) (lf 3359079)) (node (lf 47830433718291) (lf 35738221912093) (lf 62129454243941) (lf 10201464856)) (node (lf 10551816850932691550222) (lf 118211393151111) (lf 16577650871) (lf 116560312827956))) (node (node (node (lf 4630814725) (lf 983147) (lf 4630814725) (lf 4630814725)) (lf 1044931881915957384) (lf 8043744303020015894674) (lf 3309885)) (node (lf 82814444134824463330082835) (lf 12148170899) (lf 6376054863) (lf 3482023)) (node (lf 100615582834823) (lf 4362592303) (lf 876643) (lf 10469900316)) (node (lf 53328528777241) (lf 1695949) (lf 3162371) (lf 12214689846))) (node (node (lf 1543626759) (lf 4094042157) (lf 1540278906820018198) (lf 3457353)) (node (lf 29139004497941) (lf 1499191) (lf 59930162520101) (lf 3416479)) (node (lf 720660063086346376) (lf 581699) (lf 62129856897103) (lf 14362632278)) (node (lf 1368227) (lf 7315628109) (lf 3211529) (lf 14228676692))) (node (node (lf 1677795335) (lf 4228259887) (lf 1794139) (lf 3195229)) (node (lf 117110136283283) (lf 4228358203) (lf 1892455) (lf 9664659472)) (node (lf 85835946946058649289785356) (lf 117111747289221) (lf 811091) (lf 1376320)) (node (lf 125906229436549) (lf 14027448519) (lf 3326235) (lf 117661971955796)))) (node (node (node (node (lf 1335431) (lf 983136) (lf 1335431) (lf 1335431)) (lf 8486285992611741450374) (lf 1728595) (lf 3326251)) (node (lf 113261375774854) (lf 62126769446957) (lf 14832853205) (lf 3244397)) (node (lf 30238247673863) (lf 103916399665309) (lf 7584161895) (lf 11275567132)) (node (lf 10551960982613844475918) (lf 1035941177349128326) (lf 25233924200) (lf 126455917625396))) (node (node (lf 13221568645) (lf 1433773) (lf 1531274456545771540) (lf 3408193)) (node (lf 10403111059) (lf 1482805) (lf 53332690051105) (lf 3391859)) (node (lf 118209782145159) (lf 12819292335) (lf 1925347) (lf 12080021539)) (node (lf 53330676293657) (lf 1695939) (lf 3252619) (lf 548928))) (node (node (lf 4765048839) (lf 7315365933) (lf 118211661586583) (lf 3195211)) (node (lf 46732801155093) (lf 1396149973036613654) (lf 13134568226422340206628) (lf 10939924496)) (node (lf 972865490711134344) (lf 1630403) (lf 16040911055) (lf 15302156388)) (node (lf 55528894341157) (lf 15906480325) (lf 3326223) (lf 1597536))) (node (node (lf 84122371432583) (lf 7449468967) (lf 6241869851) (lf 3342685)) (node (lf 99516071190661) (lf 94905178124558541550665754) (lf 13208337187768711561254) (lf 11275534360)) (node (lf 8117288054694580748428) (lf 1026932878448541828) (lf 2023651) (lf 14362673238)) (node (lf 56628540203047) (lf 16040714439) (lf 3522847) (lf 14227955796)))) (node (node (node (node (lf 873787397950718084) (lf 15301738596) (lf 873787397950718084) (lf 873787397950718084)) (lf 128104984289447) (lf 6107619411) (lf 3359031)) (node (lf 7674638247921714299016) (lf 1466419) (lf 14832738461) (lf 3211631)) (node (lf 5838659603) (lf 12685058221) (lf 8121032805) (lf 10469531676)) (node (lf 6509830173) (lf 7047012361) (lf 1941693) (lf 12080578612))) (node (node (lf 13221666949) (lf 1433763) (lf 990910679573217476) (lf 3522881)) (node (lf 7748434236364146507923) (lf 1387137825643986964) (lf 1585320401323032608) (lf 3424633)) (node (lf 1253401) (lf 35738221944865) (lf 13429734148749316948012) (lf 524323)) (node (lf 10805805200) (lf 1925339) (lf 3350935) (lf 786496))) (node (node (lf 11208351879) (lf 12684992677) (lf 9076798002144061571222) (lf 3342667)) (node (lf 46732801122309) (lf 105015642742935) (lf 130307766132933) (lf 9664200720)) (node (lf 120407060603027) (lf 5704884293) (lf 1076488969238724782) (lf 1335403)) (node (lf 99517413531813) (lf 5436465223) (lf 3326229) (lf 876611))) (node (node (lf 92918464454789) (lf 12819243183) (lf 14698569883) (lf 3440993)) (node (lf 117108525670533) (lf 12819325083) (lf 128108608413863) (lf 13087473688)) (node (lf 2214813719) (lf 5302181895) (lf 1859763) (lf 1376363)) (node (lf 10847144907794593103878) (lf 1712209) (lf 3309861) (lf 14362083414)))) (node (node (node (node (lf 4630585349) (lf 15435956326) (lf 4630585349) (lf 4630585349)) (lf 792726454291169416) (lf 14295916691) (lf 3506487)) (node (lf 1204243) (lf 3959873587) (lf 53332690001999) (lf 3342703)) (node (lf 5838921751) (lf 35738356244535) (lf 15638233256) (lf 10469769244)) (node (lf 4362346513) (lf 1477237857751433224) (lf 1958079) (lf 117659958689846))) (node (node (lf 1006706695) (lf 1925307) (lf 990910679573102740) (lf 3293511)) (node (lf 46730922074131) (lf 103366241173652) (lf 15504023779) (lf 3539321)) (node (lf 1261025489527668744) (lf 1441187619047604256) (lf 130307497500845) (lf 1597603)) (node (lf 319523) (lf 6241787981) (lf 3514795) (lf 1925184))) (node (node (lf 13356032135) (lf 15906218125) (lf 119311441764505) (lf 3473751)) (node (lf 99516071190675) (lf 1107986125593821334) (lf 1062977070778040484) (lf 9664462864)) (node (lf 1286173) (lf 6778560517) (lf 13577312605488510992432) (lf 983075)) (node (lf 125906229469349) (lf 6375989319) (lf 3473689) (lf 917571))) (node (node (lf 86321394720901) (lf 11745419407) (lf 53332555816989) (lf 3539297)) (node (lf 7822122132367603810436) (lf 35738222026805) (lf 9076843046387410583718) (lf 125354526933016)) (node (lf 6375612439) (lf 56630687948871) (lf 2023639) (lf 100067638165556)) (node (lf 100616656707719) (lf 6510223437) (lf 3227943) (lf 15772336214))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xcea2cac5290b29 0x110a416c195064a 0x1254394482f86f2 0x20c617e83050b36) (w 0xb6616c857305c1 0xb862ee86b90ced 0xb12419c2a305b9 0x111241ac0f503ba)) (q (w 0x1b1c34148378822 0x112241dc6a11073 0x20f62ec85c30cba 0x2106250883f827a) (w 0xad2421c4a10891 0x211e14c8845819e 0x21262bf84ab08a5 0x185a425c6c90cb9))) (q (q (w 0x213e2ec884d8d92 0x214614c81390596 0x214e2b9857709f9 0x150a42ac1130271) (w 0xf3c16181df03ae 0x57242bc579086a 0x5be0b7817505ea 0xbd6222884b0bb1)) (q (w 0xb2a42cc56b0889 0x217608f885b8532 0x116a42fc57f08ad 0xad222ac4550ae2) (w 0x116e2b58305018e 0x13aa421c10d1085 0x1b1c2f448618976 0x170c356856c8bd3)))) (q (q (q (w 0x218e363862e8d5b 0x1a42432c6c30c9d 0x1b2433946918d36 0x21a6286856290cf) (w 0x16fe2df867b0969 0x197e34486a70cbd 0x196a435c56709a1 0x21be33a886d8d8e)) (q (w 0x16ee2dd86b70b19 0x219c32e48718cee 0x16e433a84b690e7 0x19f433d48758cb6) (w 0x184243bc6350cf7 0x1ad42c6486390c6 0x10c432d88798b72 0x2054120487b8822))) (q (q (w 0x21f60e281d703be 0xcfc2ddc5bb0c61 0x2206284880490ff 0x1c6a441c84d0c59) (w 0x1842442c71101e6 0x221e15b887990f2 0xa6415b48898532 0x11ec298859a9117)) (q (w 0x1e5407987f2911b 0x18343388654911f 0xb7a448c22d074a 0xa9c15f489383fe) (w 0xb1244bc0e7112b 0xc7416e489983ae 0x8b42db860e9137 0x184436386b48c1f))))) (q (q (q (q (w 0x227e20d8438913b 0xb62450c58105b9 0xaac16e48a383fe 0x229e2b484d0914b) (w 0x221407580ed0f0d 0x22a624a8438910b 0x902455c2a3057d 0x1b1c308425184a2)) (q (w 0x1d843f28016915b 0x22be33e86128fcb 0x22c610085850a01 0x3e4459c319057d) (w 0x22de1968240916b 0x10f245cc8750865 0x89245dc2c30af2 0x1ada45ec1c5038e))) (q (q (w 0x230631888bf8d72 0x231619f88c38b16 0x1a1a463c86d0d69 0x15e416f46878d92) (w 0x160416f48c98ae2 0x23362b584309197 0x1aea306c60d0459 0x16f6352858b0b7a)) (q (w 0x55e212815708f1 0xb7a212c8c70b11 0x72439a88cf8b0e 0xa8c45948d1838e) (w 0x234e19283389167 0x1a5a46ac56b0569 0x1912432c3a510ca 0x235e33b86458d72)))) (q (q (q (w 0x186a46cc4b5073a 0x1ac42d6461b8d72 0x2376001860911b7 0x237e18883170481) (w 0xe9400188db0ca1 0x12d4433861691b7 0x68c19284a105a2 0x185e15182c085a3)) (q (w 0x137a433c2fd0679 0xbf415f48e18a76 0x239614c82c891c7 0x239e189831b0481) (w 0x16d213fc27f011d 0x159c26645b58b6e 0x16e432d8683085a 0x1a0e154857a8b6f))) (q (q (w 0x19f433048e98842 0x2252475c61f0cc3 0x38c459489581c6 0x23be154824091db) (w 0x10ba478c0f51165 0xada479c48501aa 0x101425a48f5839a 0x23e643b833a91ef)) (q (w 0x12ca47dc35b0f71 0x218c19d48fd90de 0x12da47fc2b510c7 0x23ac1664901880a) (w 0x2106086884091d7 0x178a324c67d0c91 0x40409e45e38b82 0x241620584b49207)))))) (q (q (q (q (q (w 0xa483c35b0859 0x15ea2d6c5af0b5a 0xd6c3c645af8842 0x242e08081389213) (w 0x10ca486c35b0f45 0xa8c15e490f8172 0x18862e086209223 0x222a489c1fd0481)) (q (w 0x170430a4915819e 0x185646e822c8b83 0xe6246ec8d7096d 0x18241164917880a) (w 0x246618e85a48c13 0x902328c6510749 0x1a9248dc315061e 0x247633c86a58d4e))) (q (q (w 0xe6248fc4b70aca 0x1454490c4b711ae 0xe62491c40506b6 0xcc2492c35b0a2a) (w 0x101445c49278466 0x24ae41c86429253 0x184432d88cd056d 0x19241cc45b98b72)) (q (w 0x196e12b82be8c23 0x191a496c0cf056d 0x2cc15646478d4e 0x24be24287108167) (w 0x5d2498c08f012d 0x18c419f493380fe 0x4fc17084b6926b 0x24e629e84de926f)))) (q (q (q (w 0x24ee0d781a70e29 0x10b249ec86d0bb5 0x169c001493f8906 0x2e415f45a78b52) (w 0x2506058857a8b53 0x111a4a1c4850965 0x70449648eb91d6 0x42c1664945837a)) (q (w 0x21060ce8840928f 0x18c42eec6b90bb9 0x252e19f89498272 0x1c4a4a6c325059d) (w 0x1a409f494f890a 0x170c32e884292a3 0x197614c82cc8b87 0x254e223856b0599))) (q (q (w 0x4fa4aac36b09c1 0xd3c1c649578196 0x2660418098871b 0xad24acc4a10969) (w 0x22be09c85e1115e 0x256e22488730969 0x1dba4aec29705b9 0xaac2bd495f9086)) (q (w 0x2142064961883e 0x258e0d980930136 0x256a43bc877096d 0x12143874965880a) (w 0x25a6080814692cf 0x26c04983cb0819 0x25b619288e492d7 0x1044242887511e5))))) (q (q (q (q (w 0x25c6031839c92df 0x115a431c8630565 0xcb42d249738836 0x25d60e382390416) (w 0xcf24bbc101088d 0x68c25949798522 0x25f64a4834092f7 0x13aa4bfc41b0875)) (q (w 0x260e22389818ace 0x261600380050265 0x11624c3c5510481 0x26262c3812d0846) (w 0x262e1ad886b0861 0xb7a4c6c12d0fc9 0x13ba4c7c05d00be 0x12fc27e49918ace))) (q (q (w 0x1a8e35c86a29327 0x3bc0a8802d0581 0x1a2635386888d73 0x140a468c12b11a1) (w 0x265e2a2899586e2 0x1a124ccc10105bd 0xac0a546858d4e 0x3ac16246a7829e)) (q (w 0x26764c884469337 0x11244cfc84b0d65 0x268e1bc89a18b12 0x10442c4899f0889) (w 0xac01682c4934b 0x1624463842e934f 0xb5c02d820a918f 0x9dc12849a984fa)))) (q (q (q (w 0x26ae02a84fe84a3 0x10ea4d6c99f0b11 0x56c23c49af81e6 0x26c62bb82bc82b7) (w 0xb024d9c409073d 0x106c4d749b58aee 0x16d62da8002935f 0x22da4dbc20905bd)) (q (w 0x79c16048b7865e 0x26ee14082da9373 0xa8c419827d05bd 0x26fe25d84ec937b) (w 0xb024e0c5851065 0x1a8c35b465b8cb6 0x1ade35a85888d47 0x16924e1c31d05b1))) (q (q (w 0x18da4e2c31d0a8a 0x22dc41946378c72 0x272625d84ee938f 0x16044e349cb86f2) (w 0x234616388d0938f 0x9fa2f7c6390bdd 0x71c4d4405780ae 0x8360e3820c84ff)) (q (w 0x155a156c1c90559 0xd3c1c745578a5a 0x13061a984c0871f 0xdb2213c351084d) (w 0xd341b7436d869a 0x82e0e3820a86df 0x83a108c1c70421 0x14ac2a1420f838e))))))) (q (q (q (q (q (q (w 0x7a60e281e88a87 0x2ca0f5c1c503d5 0x117c4d740b385f2 0x9460e2825085f3) (w 0x14da29cc5230a71 0x6fc0fa45378a46 0x7de0df81f683eb 0x74a1c1c3470705)) (q (w 0x14942a541d3837a 0x1536292854c8a97 0x75225ec5270979 0x142c4e541d5837a) (w 0x26a608f894c8c73 0xa42bc52b10ad 0x16ac00145b38b66 0xe2d880028b57))) (q (q (w 0x8b2053c5d1014d 0x181c11645b18c0a 0x8b6305822c8ba3 0xe92177c62305dd) (w 0x193c1d246058c9a 0x182e32983a48c0f 0xe92311c6550749 0x19641f243a58cae)) (q (w 0x12f634084bc87cb 0x16522b6c6af0ad9 0x1b242f545958d8a 0x29e36480a68bd7) (w 0xf92177c6c905dd 0x1b1c2b643e58d92 0x178633e85e08adb 0x17ea2f6c67d0bd9)))) (q (q (q (w 0x1b042d845fb8d82 0x181636086048b63 0x199a2f9c6c30be5 0x1b0c2d5464d8d86) (w 0x174636185d08b57 0x17d2303c6c30c0d 0x1ac42ff45f58d62 0x18f6358863c8bff)) (q (w 0x8b2001c69b0005 0x1a6c305422d8d36 0x173633885cc8c17 0x18fa2f2c6710bc9) (w 0x19c4336463f8ce2 0x16ce33885b28c9f 0x173a311c6710c45 0x18ac2fc45cf8c56))) (q (q (w 0x179e31585e68bf3 0x1722301c62b0c05 0x18ac2eb45c98c56 0x18a631586288baf) (w 0x5a315c7dd002d 0xd4400b43af875e 0xd361a6801686a3 0x5a329c73b002d)) (q (w 0xd0c00b46558fb6 0xd3e1a780168687 0x5a1a9c353002d 0xed400b43a98752) (w 0x195e3b58016876b 0x5a32cc7d1002d 0x1ec400b46678f8e 0x19c63f080168cdb))))) (q (q (q (q (w 0x5a33ec7cb002d 0x1f5400b46818f36 0x1abe37b80168d37 0x5a358c7cf002d) (w 0x1b6400b46c18f0a 0x5e38c80168d87 0xee200ac0150771 0x2c1dc46c58e7e)) (q (w 0x4600883b88017 0x18aa1dcc7590d89 0x72c260462b8eb2 0x2ce0e480b28983) (w 0x1952329c1bb0ca5 0x1cf41a146558eae 0xd4e0e583528687 0x195a25ec1c30979))) (q (q (w 0x1d3c32c46578e5a 0x199e3a186668cb3 0x19c2336c7390cd9 0x1d1c33e46718eba) (w 0x1a0639a86808cfb 0x1aba34dc7530d35 0x1d2c35846af8dda 0x1b0639886c08d63)) (q (w 0x5a361c6cf0d85 0x14444d140178e1a 0xb4608f82d08d8b 0x1b1e09381230cd9) (w 0x1852364c8c30681 0x1f9230ac29d0536 0x20a40058011002a 0x49c09187e48d9f)))) (q (q (q (w 0xc9408f82ca8db3 0x1c662c284fe8def 0x227415a473b8402 0x228239fc2990b16) (w 0x230419d476b916e 0x1e6e18286c88f0b 0x22423c2c7850b15 0x13442918249078a)) (q (w 0xdec2d647b1899e 0x1f1e22284490832 0x1f2e25384a50c45 0x1eac3e7c2990ded) (w 0xa4446247d18f2a 0x1f6e461882c8fab 0xa8c3eec1dd0581 0x1e8c28987aa8fc3))) (q (q (w 0x1fac28987f29183 0x23240ff83509347 0x272e28b878c935f 0x273609381230d81) (w 0x10242c486a30ac9 0xc1441646a38a32 0x27462988830939f 0x24024e9c3550879)) (q (w 0xa0c04949d5835e 0xd415e49d784ee 0x105420988da93b3 0x276e202839e91b7) (w 0x32409f893d0865 0x23741cf493d890a 0xb140e684d091bb 0x10cc21680b90ace)))))) (q (q (q (q (q (w 0x277e436883913bb 0xad24f0c49908b9 0x278e456886d119a 0xe924f2c1050b59) (w 0x15724f3c3fd0806 0x22342b249e98a66 0x1274259488d896e 0x148c292855e93d7)) (q (w 0x1214064842e93db 0x188c349853893df 0x27ce15082ca93e3 0x11f421649f5820a) (w 0x27ae23e89ea93ef 0x27e605f81030271 0xb2a4fdc4a90d9d 0x213421789fd8ad6))) (q (q (w 0x4e42ed85d910da 0x8b431249ff8216 0xc2ea4a01861a 0x125407c84388007) (w 0x280e05d85b28bab 0x2c00880150cd9 0x166c23d842e940b 0x282620184b6940f)) (q (w 0x1572505c1090279 0x1d32506c5230a4a 0x283e0de81c3099e 0xb2a4f2c10f13c9) (w 0x17bc0c54a118216 0x28562bf85a49427 0x4fa4c6c12f1319 0x1a3429b4a178172)))) (q (q (q (w 0x9241e086058c0a 0x148c30243c18a46 0x286629384ce8c0b 0x71c296828111bd) (w 0x99c13282ce9437 0xe00180da943b 0x1aea06dc04d09dd 0x12ec2c784cf0d0a)) (q (w 0xf7c1f184ea8d0b 0x36e02580da943f 0x4f4510c5e30d7d 0x12ec2664a238b1e) (w 0xf0c1e384d2944b 0x2fc05d848c944f 0x194430585ad0cd6 0x99c134818e9453))) (q (q (w 0x28ae1e384cc84d3 0x10f2516ca210b21 0x148c50c4a2f8836 0x28c601c834c9433) (w 0x1962519c407073d 0x28d600580150022 0x28de20d80f90879 0x1152518c1c51461)) (q (w 0x1efc5024a398202 0x148c29384cc940b 0x163c34486ba9477 0x169416b845c8d13) (w 0x169413f845c947b 0x2c008867c947f 0xe7a520c7ff002a 0x117246bc4b511ae))))) (q (q (q (q (w 0x285c5174a438836 0x235c33f83550bc6 0x18c419d48d7896a 0x12443674a178bba) (w 0x191c1cf4a45892e 0xd7c1cd4a478bbe 0x292e14f82ca9493 0x10e421d83cd06dd)) (q (w 0x1172526c00701ce 0x1740984a4f8846 0x18843454a5188a6 0x213e42782ce8d17) (w 0x27fa4fbc41313ed 0x71415e49ff8192 0x12144ff4a538392 0x29561b8845c93ff))) (q (q (w 0xb8425a4a578202 0x21341654a59827e 0xa941614a5b8c5a 0x24d62ee893494bb) (w 0x10ba260c52f0981 0xafa437c4b310de 0x294442f49d993b2 0x297e211835094a3)) (q (w 0x1692530c6410705 0x1ac5194a638662 0xe641ef84b49467 0x19c09e4a6587f2) (w 0x21c643884b694cf 0x42c534c3250595 0x29b61e7836e94d7 0x88a50fca1f0969)))) (q (q (q (w 0x7bc1644a6f80c6 0x7cc1664a718646 0x18242d989e514e7 0xf5c2754a758c1a) (w 0x287e50f83db87b6 0x12d253bc3710731 0x7e416d4a798946 0x29f6254845294f7)) (q (w 0x253253fc24d03a5 0x22fc2c4494d8216 0xfbc1c74a818cee 0xfb4228838c9507) (w 0x2bc0ae445180ba 0x2a1e0588426950b 0x12d2544c67b0d79 0x40416c4a8b880e))) (q (q (w 0x2a3e07582be951b 0x1622463c411118d 0x16144db4a918a22 0x2a4e095814a936f) (w 0xe6a54ac8390d6d 0x14c4d54a9786b6 0x19cc42584449357 0x12d254dc4b31533)) (q (w 0x14642c44a9d9502 0x14642028a9c953f 0x2a864258836953b 0x2a8e09588c908b1) (w 0x256a552c40b0ac9 0x2a9e20284a106f2 0x195a554c3ed071d 0xdd42754aab80ea)))))))) (q (q (q (q (q (q (q (w 0x2a044a14aad8a8e 0x2a0654084b69287 0x2abe0a5805102a1 0x20ba558c53d0b35) (w 0x259c25b49919322 0x2ace28c877a92cf 0x195a4b7c1ab12dd 0x256255ac0dd01d2)) (q (w 0x1d40a349598346 0xa144dd4ab781d2 0x26ee20d8458850b 0x2ae607d80e70cad) (w 0x157a55dc3790891 0x197c2774abd8516 0x2afe03589b28cbf 0x260e42586871305))) (q (q (w 0x26ea550caa10bb1 0xd6c2194ac1825e 0x2b1620b8a9a9587 0x11c62348471085d) (w 0x2b1e0df81c10591 0x1632564c113088d 0x2134359499f933e 0xb2c566c58d1597)) (q (w 0x12fc2bd4acf8532 0x2b4e14c82b495a3 0x2b5621b80370871 0x4e249ec1a71279) (w 0xa9c5184ad78bc6 0x4e256cc2c5057e 0x6bc09c4adb818e 0x2b7e56c843c95bb)))) (q (q (q (w 0x2412570c325067d 0x146448b49058342 0x1af43248345068e 0xc945674ae38b1a) (w 0x267e4cf844695cb 0xad2573c1df0589 0x1af42c64ae981aa 0x2bb62c1845895d7)) (q (w 0x166a4d6c9ad1591 0x2bc62988aef892a 0x29aa579c5f503a9 0xa642c686bf0c42) (w 0x115c1f6845895eb 0x2be614c8a1095ef 0x10ea57dc07b028d 0x21221e6c439079a))) (q (q (w 0x296c19d443b870a 0x114c02e84569093 0x2bf61e7854294b7 0x2bfe19281a3067d) (w 0xc940c585ed0c3d 0x1382580c10b14d6 0x16c22c4b0386da 0x133441d855c960b)) (q (w 0x2c1e035813c9077 0x1172584c3050569 0x3b44544b0b870e 0x1f7a586c41b08be) (w 0x17845754b0f95c6 0xcea588c13d15d7 0xb02589c3250336 0x188437b4b1583be))))) (q (q (q (q (w 0x2b5a58bc58d0d7e 0x2b5e2c786bf0216 0x138258cc5bb0681 0x10242b14b1b897e) (w 0x108452d4b1d8522 0x2c860d5833a963f 0x10b2591c4a10965 0x4045344425884a)) (q (w 0x3cc22f889e94d3 0x1f3458787e2913f 0x2c962108456961f 0x892593c2ab05bd) (w 0x14c42b24b298402 0xc7419c4b2b8b36 0x2cbe2c382e2965b 0xb02598c20105bd))) (q (q (w 0x1545514b3381e6 0x25ca029c58700a6 0xa5c15a49738b0e 0x2cd623d859a9547) (w 0x2cde0ef80df0581 0x14da344c68909dd 0x77c30b4b39849a 0x2cf642c82cc9677)) (q (w 0x115422b838b14bd 0x3a43334a5f8b06 0xa9415e4b3f81ba 0x161416d4b4183be) (w 0x267e208899e9687 0x1214479819711f9 0x2d162be84fa91fb 0x2d1e1e384690749)))) (q (q (q (w 0x1402341c5850d05 0xe40f445018afa 0x7a626f84dd04ae 0x7d25a4c3190e29) (w 0x2d2e27584ef04de 0x2ab25a6c4bf0e75 0x239c2cd4aad8a1e 0x30c06b85b4969f)) (q (w 0x144428c881e96a3 0x44c42c82ca96a7 0x2b6a5aac84b109a 0xa410f4adb8326) (w 0x185415a40298062 0x15fc2108a7c8063 0x101c0d084b48c2b 0x14fe29f84e294fb))) (q (q (w 0x155a5a6c51b1699 0x20da5abc28707ea 0x217408f861f0cc2 0x128454e875a8cc3) (w 0x1cac59d874c96b3 0x28b409c4b5b8a12 0x2d7e07789b896bb 0x250250bca170271)) (q (w 0xde427749418982 0x1f725b0c1c3037e 0x4bc44947dd81f6 0x85445b82da9127) (w 0x1d540dd82c10cb6 0x13425b1c5810546 0x70c0de8b6586b6 0x7fc4cc8b5c8387)))))) (q (q (q (q (q (w 0x3cc07386eb0ca6 0x1d7c2c08b630172 0x6ac15187dd0a0a 0x1cdc15188b50e16) (w 0xc64242870a916b 0x26660ef82bd13aa 0x19ec4cc81c30e99 0x164435a86bd1072)) (q (w 0x1d6c39b85050546 0x70e3af88b50e82 0x194c0ff812705bd 0x16045b180df01de) (w 0x1cac0e186eb0546 0x3bc3f041c38e92 0x49c0918652916b 0x20e42988a0e9333))) (q (q (w 0x162423d86b50b36 0x77c3a68509118e 0x7fc03982250576 0x37c07787410ca6) (w 0x70c3af80b901e6 0x16143a885870e8a 0x1acc3438b608577 0x1d445ad85870e8a)) (q (w 0x16243af82bb0b0a 0x1d443af82bb16b6 0x22d44cc42bb8b0a 0x185c0eb89c69333) (w 0x2d864cc87550376 0x2d8406f80ef0ca5 0xaec4cc82df03fe 0x13042bd42bb8546)))) (q (q (q (w 0xaf25b0c1df1333 0x4fa5b1c2a305e2 0x18c5b3c58d1442 0x94c39b8229034a) (w 0x2d845b18241057a 0x6ec05680e30e16 0xaec37581c30eaa 0x80441989bd0172)) (q (w 0x2d863af82a305be 0x2d8c120825313b1 0x194c0ee802b0452 0x26f441981ff16c2) (w 0xa8c3aa81bb05be 0xac1124b618386 0x75c45b4b6383ba 0x2d8c3298051044a))) (q (q (w 0x70c3aa81bb05ae 0x2bac09c4b638152 0x1c2c39b81a516d3 0xb6c02d865301ea) (w 0x2d8408080a916c6 0xaec375875f0546 0x4ca5b0c5810172 0xb6c02d82011282)) (q (w 0x18dc19d831d1142 0xa8c17e858d0d7e 0x66c2208b611676 0xaec375875f0b02) (w 0x4ce5b082a3057e 0x9dc32981dd0441 0x7e44de82db025a 0xa8c2c388930386))))) (q (q (q (q (w 0x4b43f086528387 0x161c4498b6105be 0x32438549418546 0x1d04162891b16ba) (w 0x194c0cd87dd03ba 0x1d540dd8101025a 0x161c44982bb0dd6 0x1d445ad81c30546)) (q (w 0x4cc3a289410402 0x1f8215dcb610ebe 0x196c120475196c2 0x194c21180b705ee) (w 0x70c15d88330ea2 0x4cc3a285871126 0x2d8415187550376 0x65419d40b78e6e))) (q (q (w 0x70e10389928267 0x53a05bc0b70e55 0x54329405380a6 0x1d7a15dc00b0022) (w 0xc9456342f78b1a 0x1d4617e859a8ca7 0x1594364847b0a62 0xa4420581b1096e)) (q (w 0x15ec27c845c9283 0x1afc310865289f3 0x1ccc39b875f0b1a 0xf3c1b640b7816e) (w 0x264e20384b68ca7 0x2b1e27e83ef0719 0x2d6e0938073028d 0x2d32591c19d1645)))) (q (q (q (w 0x21e44a24b6186e2 0x150a5b5c75f16c7 0x52a5b6c3d304be 0x120c5044b6f88c2) (w 0x6f40e088869413 0x2e4443c0b70e5e 0x1ade45686b696e3 0x1d7c3a481a316b1)) (q (w 0x2dce1df848c96b3 0x70a5accb590e6d 0x144c50741c38b0a 0x1d5415d474d8e9a) (w 0x4ac16687328577 0x1d140e081bf0202 0x2a7c3af475596b2 0x25c61b88970941f))) (q (q (w 0x1d5235bc6b7056d 0xe41b64755959a 0x12545b187408073 0x2d8e05b872f0ebe) (w 0x1ada443c8870ebd 0x1d7c0de81c101aa 0x1d7a35bc0b70e5e 0x18c1cf47558eaa)) (q (w 0x1d7c28c875a96eb 0x135c26d822896ef 0xe7c3a6828b00c6 0x6bc1aa8531111a) (w 0x125439b8a2f15de 0x19ec32486b51072 0xbf435d86a50d7a 0x25143a080b90566))))))) (q (q (q (q (q (q (w 0x31c3858b590e8a 0xbdc35f85c1056e 0x6f40e0875f0e56 0x1d6c20280b70e5e) (w 0x2bea17bcb770e92 0x1cac4a086cd0366 0x1a9415b80b90e6e 0x1aec38585c10cf6)) (q (w 0x283c35b86bf0d7a 0x6f40e0875b0a32 0x1d5405b872f0ebe 0x117c3a087490dd6) (w 0x2d643a282f70dd6 0x2dc5b5872e837b 0x1c2c5b184388383 0xbde44380b9018e))) (q (q (w 0x1ade03c8b710299 0x1d7c0dd812b135e 0x2d643a28423037a 0x1b340e086ea8d9b) (w 0x2d643a2841b0e82 0x1b340de82f68d9b 0x7043a080b70e5e 0x7fc35b83a88383)) (q (w 0x228416c82bb0556 0x217c2d084a90956 0x1b340e086eb0256 0x1d7c5ac87450376) (w 0x2b344b641bb837a 0x2dc39781bf0e6e 0x2de3af81bb0e66 0x1caa0ddc4991539)))) (q (q (q (w 0xd2c25e40b7816e 0x6fe28489c8837b 0x224a0e0c5871581 0x148c5a342bb8b0e) (w 0xd2e284868485ef 0x27c21e0c55b0781 0x66c58044bd8a46 0x1ade2c38a3c8d0b)) (q (w 0x13e2366c57f147d 0xa9c59b44f98b06 0x1c2e20f8a4c8dd7 0x1cae23e84830749) (w 0x1cbe05b80c51405 0xada399cb6d02e9 0x212c59e473783a2 0x2d443954741909a))) (q (q (w 0x1d1605b89070862 0xde420c8107088d 0x1d3655081388e93 0x1d5617382e90591) (w 0x12ec275c37909d5 0xe6420789d28eb7 0x1924359884b0886 0x205451a475f8d7a)) (q (w 0x224e2c0857a910f 0x251609588d10ed5 0x272603981ff0449 0x42c2c78acb0595) (w 0x27c61bc844693a7 0xd64501c5330999 0x108422e4a0f8ace 0x9bc2a64a358afe))))) (q (q (q (q (w 0x169c2e980d8947b 0x145c40b45d3816e 0x101c3724a3f8a32 0x21cc2244a4d880a) (w 0x2a8609186b090e7 0x15f4281852d130d 0x134459c84cc930f 0x9bc2b14ac18ace)) (q (w 0x92425e4acd84ca 0x224225ec55d0ac6 0x134426783c50a6a 0x129422244cf816e) (w 0x184435e4afb821a 0x2112308c58d0a2e 0x66c09e48458536 0x12ca59bc10d1603))) (q (q (w 0x1ad259cc4b5077e 0x2dc3d84b3d8b6e 0x169e05b85a68f63 0x236a2d5c0b70b55) (w 0x2dc2da48db816e 0x16b605b85ac8b6b 0x18322d9c0b70b65 0x2dc307460d816e)) (q (w 0x182605b86088c1f 0x17422d8c0b70b61 0x2dc11645d1816e 0x1f1e05b87c6845b) (w 0x2802448c0b71121 0x2dc5144a01816e 0xe05b80029453 0x29d24f2c0b713c9)))) (q (q (q (w 0x2dc0184a75816e 0x2de05b8b508063 0x2d1e384845f1005 0x2d4606e80e90fc9) (w 0x2d662d9860103ed 0x2dcc5b1c60b0cd5 0x62c023818c96d7 0x2db62d9860c808f)) (q (w 0x2dc62d9860103e9 0x12fc100851b09f9 0x2de603d821e96ef 0x11e25bdc1ed043d) (w 0x169c2e240ab8156 0x2dfe202856296fb 0x5400580110d61 0x16d41d24b819016))) (q (q (w 0xfe41b983989707 0x2e1e2028a80970b 0x108c2c3812d08ad 0x89c01682209713) (w 0x97c12e8174805b 0x244e0e389129717 0x13924b9c12b12e5 0x4343a641e583ca)) (q (w 0x2e361c584fe8e9b 0x2e3e24f849b0ca1 0xb643b581f911dd 0x2e4645b85a491df) (w 0xc9416588831059 0x2ba61828ae89107 0x2cc25c9c3571705 0x44c1654b318b0a)))))) (q (q (q (q (q (w 0xe426f4b958532 0x14bc29583ad09ba 0x2dde2c28b768073 0x162c35f862110b9) (w 0x2e5e272881490bb 0x2e6627e805f09f5 0xafc2bd80ad0c55 0x1c125cdc52f13b2)) (q (w 0x47c4d24b9d81d6 0x2e8609582de973f 0x2e8e0a780a902a1 0x2e9609181270c55) (w 0x1ea25d3c0cf0275 0x12b42d24ba985b6 0x2eae1bc8398895b 0x14bc20d85870af5))) (q (q (w 0x2bbc3924bad8546 0xb342b58ac8975f 0x2ece10984de9763 0x22963158ba51149) (w 0x2a025dac1190889 0x103c2bd4bb788f6 0xd6c5cb4bb98a5e 0x1efa5cbc52b06aa)) (q (w 0x21fc4144bbb8346 0x20a25dec7bf0516 0xc745de4bbf8b22 0x2f064628828977b) (w 0x14b42be8bbd0b49 0x137a5dec80b1776 0x8fc11d881510fa 0x21fa43ec52f0a56)))) (q (q (q (w 0x2e743924bc38346 0x44c4fe8ac8973b 0x1acc42586bf0c42 0x2f162be85a493fb) (w 0x209440581a31539 0x2ef424c87bf1052 0x202c1928bc2977b 0x202a5e1c7bf0516)) (q (w 0x2f263828bc7835e 0x281a5e5c10116b9 0x2e407987f10822 0x281e17e852b057e) (w 0x1c1408985a90271 0x1efc17e8335140e 0x2f3619287a88b53 0x2f225e7c7bf0b02))) (q (q (w 0x2f3c19f8339140e 0x1afc31b85730516 0x15fc3ff86b510da 0x2eba5e4c7bf0b1a) (w 0x2ebe29582fd060a 0x1afc31087cf0f7d 0x1ffc3d48bc90f26 0x2f262c6857f0b02)) (q (w 0xacc14b82991751 0xce418e84df039a 0x1efc145852f0a56 0x2ea45d780389753) (w 0x1afc2e086371792 0x2d9201cc7bf0b1a 0x12ec35a8839039a 0x1fc45de881d102a))))) (q (q (q (q (w 0x1fc25d4c7bf175e 0x2e5e3df8baf172e 0x13445e7c2b10865 0x166c23d8ba9172e) (w 0x1ad441c886d0a56 0x205425d85090b1a 0x1fc417e8bbd103a 0x287a5cbc7bf175e)) (q (w 0x2ef440e87bf0346 0x15240f889be9753 0x148444888db0c0a 0x202a0f8c4130fb2) (w 0x10cc1e381f11752 0x133415881d10862 0x1ad441c886d09a2 0x1af433d86b30d0e))) (q (q (w 0x207425d85090b1a 0x1fc417f8303177a 0x2e5a0f8c7bf175e 0x68c40540398072) (w 0xa2c01c8341172f 0x1efc2c686bf0c6e 0x2ea618e84ac8073 0x12b25e8c1dd0c55)) (q (w 0x2f241db83b30a5a 0x18dc3df828b165a 0x207428485890d7e 0x4044f844ad977a) (w 0x207415182df1772 0x21fa596c7ff177a 0x281c2d48705178e 0x21b435f85e30516)))) (q (q (q (w 0x21f428485890d6a 0x16a63df8bbd103a 0x1ea42d482970ded 0x1efc3ff84ad165a) (w 0x212c35f86211792 0x21f428485890d66 0x2ef440e80390f26 0xaec5e88224895b)) (q (w 0xa8c16f812d0546 0x1e4c5e48bc30f52 0x1c122d4c4ad0072 0xb7c080812b1602) (w 0x6b43714a078546 0x3ac315870500e2 0x1ec3824b2d81c6 0x1c940d481a50dc6))) (q (q (w 0xbf44d382c5165a 0x1ea4192833910fe 0x16a4031821b140e 0x1afc31b85e3095a) (w 0x1e4c43e85090b12 0x1efc1458bc90072 0xe64148bbd103a 0x6a617f83030c1d)) (q (w 0x86e18e810105c5 0x2672256c3791321 0x1de22d4c3810242 0x6bc19f40398072) (w 0x26460d58b9c90fb 0x2f024cec0dd0c55 0xe428287bf0516 0x19dc45f8bbe934f))))))))) (q (q (q (q (q (q (q (q (w 0x12642828405096a 0x209429685810b4a 0xe45dd89a7063a 0x2eec4d387bf179a) (w 0x17d62fa86088073 0x2a3201cc0391015 0x17c0e049a7863a 0x2c12106c20f041a)) (q (w 0x2ebc364420f80be 0xb543ee81a30f26 0xe3c4c484590c56 0x8ec106820f0422) (w 0xe43df828b0766 0x15fc5de881d0a22 0x1ea2106c80b0836 0xcfc192857b0546))) (q (q (w 0x1afc5d786370f26 0x1c140d785910d92 0x106c405820d08be 0x1efc145852f0afe) (w 0x8365de881d0a22 0x83e42586870959 0x83a256c2171765 0x7b42c486b30942)) (q (w 0x2ef440e85110072 0x14bc29584ac841f 0x83c40544ad8072 0x1de2106c20d0ffe) (w 0x183c34f420f895a 0x281e02f838e895b 0x2052546c1cd0565 0x22420f8c20f03e2)))) (q (q (q (w 0x6bc0364b058a92 0x2c641cf85c70362 0x10540f883ff0b56 0x13443a281d111b6) (w 0x1f64290835b06fa 0x12ec10687f10516 0x192435a883910da 0x6fc4df83e10d7a)) (q (w 0x14242c486b30d0e 0x83c40a87bf1016 0xe40f68bbd103a 0x2cb65cb87be83e3) (w 0xb1405c8b351585 0x21b410687f10a56 0x205428485890d6a 0x1e4c5de881d041e))) (q (q (w 0xe601c821303e2 0xe417e8b2d1631 0x20a43bc87bf0516 0x7c60d789908073) (w 0x217a106c0f3057d 0x16cc300420f8b42 0x13aa40ecb4b0427 0xe624c8c82f0ace)) (q (w 0xe3a495c4cd1256 0xd6c2184b9d80b2 0x27925dcc0cf1767 0x2f453a4bbb80d2) (w 0x2ef6082813894eb 0x29fe2688a7f0999 0x2f06067835b13c5 0xffc1ac8a2b096d))))) (q (q (q (q (w 0x2f0e0d787be86b3 0x2f1e08381110b69 0x15725e4c28f0671 0x21ea5e6c5630492) (w 0x6bc47b4bd186aa 0x164435e867b0f7e 0x1c14414880b104a 0x20a428c882491ef)) (q (w 0x157247bc8f717a7 0xaec5cd4bd5878e 0x1c925cdc5870546 0x15ec18c840f13de) (w 0x1de429782a31736 0x12843ff85870e0a 0x120c25b49ef91ee 0xbfc14688909737))) (q (q (w 0xcfc2518bd78606 0x1694238831d0676 0x1ffc3c98587019e 0x148429684a113de) (w 0x18dc47b84990fb2 0x282435a886d0d7e 0x164435e867b035e 0x27be41288290e0a)) (q (w 0x2fc06680450b59 0x44c42a8ac9027a 0x1f642908411171e 0x298a5ecc70511ee) (w 0x8fc11d852d0afe 0x2f643ff88f70932 0x6bc50489ef0f52 0x1acc42586bf0bc6)))) (q (q (q (w 0x1c142c886bd0cf6 0x138a4f7c829104a 0x1efa531c52f0a56 0x2ec24f7c80b13de) (w 0x2ec608980450086 0x2f6640584a111ed 0x166c5edc47b13a9 0x14ac192833b05fa)) (q (w 0x1efc3828bc3104a 0x1ffc5d68bdd8f52 0x19ec35f863717b2 0x1fc441485910d7a) (w 0x1ffa5d6c80b13de 0xcea5ecc8f70942 0x12642968baf1232 0x18dc2c387bf11ee))) (q (q (w 0x2f0c41485910d7e 0x1e4c5ec8bdd0e0a 0x19ec4f787f1175a 0x164435f86bd0c6e) (w 0x20a428c88291016 0x13c2da4705904a 0x17462e885fc91ef 0x87a4f7c3bf0ac9)) (q (w 0xf7c1cc4a8d951a 0x2f0e1aa8bad87b2 0x1b8a2e8c5d103ed 0x2dba5ecc4b5080e) (w 0x1fc0b74bdd81d6 0xecc2968ba897bf 0xede2208581076e 0x107c39289430fe1)))))) (q (q (q (q (q (w 0x2e942bd89af11da 0x20a42978759116a 0x1c1440584a10b02 0x1efc40581a30546) (w 0x27ac3f8441f8ef2 0xa345d782ff1122 0xcec59c83fd048e 0x20940d1895910fe)) (q (w 0xedc25087d90a42 0x1af433d86bf0c6e 0x202c20f87930b22 0x1bda1dbc7bf1052) (w 0x107e250811f10b2 0x1acc310852f9096 0x250e2c887598d7e 0x1ea4414880b0f7e))) (q (q (w 0x9cc2b143b7876e 0x12d41fe872a935f 0x202c3ec85210966 0x16a60f985a8974b) (w 0x2ea6136827309d9 0xc745cbcb970f09 0x1c1409588291066 0x2f861db87ff0b0e)) (q (w 0x1e40a381911539 0x7fc15a862b0172 0xb7416c82970556 0x164435f85c10ef2) (w 0x161c382812b1016 0x2f843c983b70ffe 0x1efc412831d1052 0x2f8e5cb882897c3)))) (q (q (q (w 0x2e5a5f0c7bf17c2 0x2f843d48829064a 0xbc1b64b978f7e 0x1c9424287f097c3) (w 0x3cc07581f10966 0x27720f8c80b0e0a 0xbe43f8835b166a 0x1c1429583ad06de)) (q (w 0x77440a83b70ffe 0x19ec0f88ae7058a 0x1ad435e886d1072 0x1e4c3bc8b9705fa) (w 0xa5c47a41f1977e 0xe40ff82bb043e 0x14da01cc70500e6 0xfe43478609159a))) (q (q (w 0x105446d84cd0b5a 0x1cdc21884830ace 0x298c40a835b1586 0xa644728889039a) (w 0xdb401c87a9064a 0x3a406e862b007a 0x1f6429083ad0172 0xc0c1db87ff0e0a)) (q (w 0x1884182872505fe 0x20e443686bf0b82 0x164435d86a50d6a 0x20a44058baf0fe2) (w 0x7fc452436f8f7e 0x1ada295c70505b2 0x2cc416f838f0b42 0x14b431584230556))))) (q (q (q (q (w 0xece2c3852b0766 0x2dc0c88ba51049 0xecc01e8b5b0072 0x2f621d9c7050fb2) (w 0x202c38281910366 0xecc03c81468a57 0x22421d9c52b0e0a 0xcfc23e83f904ca)) (q (w 0x148425984b51672 0x2394596880b0fb2 0xdbc1d987a9064a 0xbfc18183b70ffe) (w 0x188431b83050e4a 0x1af433d86bf0b82 0x2e5c5d787f10b22 0x1de43df882903e2))) (q (q (w 0x4ac57287a886df 0x1efc0f8836f0202 0xedc3ff87051052 0xdbe127856483e3) (w 0x21aa1d9c35b13bd 0x3a44ce452186b6 0x15ac479452b8e0a 0x14b450a453795d2)) (q (w 0x7c424c83b70ffe 0x14b445983308a5b 0x1c1411f823b01d6 0x2e401c852a8c57) (w 0x101c23d84b68073 0x21c37181750362 0x8d40a3807900f6 0x8d64058705075a)))) (q (q (q (w 0xc7419f82911049 0x6440d986e30a5a 0x2d6c45243ad8e0a 0x1e417e8be3063a) (w 0xe41d68147046a 0xedc3ff87050b0e 0x1afc2e086370ef2 0x20a42c886bd0cf6)) (q (w 0x8ec198852c8073 0x1e4c01c8235847e 0x209201cc7bf0c56 0x1af433d84b7080a) (w 0x12143df81ab177e 0xe640580390e4a 0x1fc420d845f10bd 0xedc3ff87050072))) (q (q (w 0x8d201cc1f10932 0x1ffc38280390256 0x35c2d64039876e 0x8d6250844483e3) (w 0x158a01ccbd30071 0x2d7211dc3e307b2 0x1ab211fc19b021a 0x19ac24543ad88da)) (q (w 0x11f432843b78c16 0x110c59c84b307ae 0x26921ecc411096a 0x1574411446d821a) (w 0x14b62ca86ac8a57 0x165622383930275 0x10c2305c01f027d 0x4342cac4110b2a))))))) (q (q (q (q (q (q (w 0x1ad443686bf0bc6 0x18ae2c786b31096 0x1cac21683bd1501 0x4f402285b5074a) (w 0x1d9c3b881af0936 0x1afc2f187770ed2 0x2fc06686b510da 0x104422383df0c56)) (q (w 0x1acc425810d106e 0x79c32b43bd8b1e 0xc2c11686248c57 0xc0c0e782b8845b) (w 0x232c0e389c68617 0x22ca312c0390546 0xdcc5c1468f81d6 0x14e42ae46e386ba))) (q (q (w 0xbb617686ac8e0b 0x232a356c20909fd 0xf842ae47258546 0x14f4271477987ae) (w 0xde431181bc8f27 0x188c29641bd86e6 0xb8a296c373037a 0xf1c29c47a98b02)) (q (w 0xc8419386088f7f 0x5f40bb82ee8fb3 0x14b417682b485df 0x10440de86e3053a) (w 0x120c39580b70862 0x6f61b9841108fa 0x14b61ab837b0dc5 0xe94223811d016d)))) (q (q (q (w 0x30c20883570a5a 0x1592371c4a7094a 0xf1c4f743c5878a 0x1fc611d8469076e) (w 0xf164f383c50749 0xb6a3ffc11d088d 0x1ac2405c1c9038e 0xdec3ff4815824e)) (q (w 0x46608c89f28fff 0x20960b281630675 0x239a120c0390481 0xe448d48298072) (w 0x94601c825090d7 0x237a452c039116d 0xe44e348b38072 0x1dae01c876a916f))) (q (q (w 0x42005c0390015 0xe400a40118072 0x237e01c8b4e802b 0x2e42473c0391289) (w 0xe448948f58072 0xe601c88ee9227 0x15742b2826b0a99 0xbb614f82ec91df)) (q (w 0x36248dc1231029 0xe942eb89f10142 0x1b0206cc025161e 0xc8c30645d78016) (w 0x267614288f4928b 0x166c1e98b8b0a85 0x2dd40a349c782ea 0x271e18c89c693bb))))) (q (q (q (q (w 0x25da1dec3bd0ddd 0x442eb497786e2 0x71416045d7802a 0x12843db49df8392) (w 0x27ce06d8b4a93df 0x111a531c07f0075 0x4f4572c5b5008a 0x10440d780bf178e)) (q (w 0x4345728b36965b 0x111a572c411017e 0x47c4d4811911ee 0x129c25283a5064a) (w 0x2c6e28d8b1a91ef 0x2d2e17f83030c19 0x2d3e37e80cf0f15 0x3642238b610f1d))) (q (q (w 0x1ffc2d680c10142 0x1e3401284110ca2 0x1ffe1bd844681b3 0x23da5b0c31915cd) (w 0x1afc35986211096 0x27bc208890d0b1e 0x130c1b08363161e 0x2e4625d84d09717)) (q (w 0x10962088b8b0849 0x2b9c4da859709c5 0x2e43b8880503be 0x21b4217842d06aa) (w 0x1284212858f0d6a 0x16044ce44258822 0x196c4ef899d9166 0x231c05c8b8b857e)))) (q (q (q (w 0x109621282a30932 0x166c04180850a85 0x1b8c3bf4b9782ea 0x10b4359884b161e) (w 0x163c35a886d085e 0x23da5d2c411084a 0x1afc3108b0f06ae 0x10b401286b31096)) (q (w 0x163c35a886d085e 0x27be5d2841113de 0x231a090c1210ffd 0xd5c06c47ff969e) (w 0x129c25289090986 0x1ffc09b8b0f0ec6 0x231c21289ef0942 0x21b421686b31096))) (q (q (w 0x36620885890d6a 0x1acc4258b0f0dc5 0x21b421680d90b12 0x10442c488c70d6a) (w 0x10960668b2c81b3 0xb6a252c2a31715 0x150c45283a903fe 0x166c52981d703be)) (q (w 0xc6447688f11222 0x26b2371c5810546 0x2ec42da47ff8822 0x215409e89f9019a) (w 0x3342ca48ed823e 0x464167804f0b5a 0x21b442588ed0302 0x1ad435986210bc6)))))) (q (q (q (q (q (w 0x47c3ff858f0d7e 0x64e0c98b5c8b2b 0x9ac274869f0a99 0x15743f889a915ca) (w 0xf1c3ff87b7101a 0x1afc2f18621077e 0x1aec35286b31096 0x1ad44368431019a)) (q (w 0xedc1e184110b1e 0x1bf406c8469094e 0x165437e47ff8942 0x1ffc2448651074a) (w 0x36423484a70f42 0x271a2cacb0f0942 0x1f5440647ff96c2 0x6cc19288ed8dbe))) (q (q (w 0x3ac3ff81910f6e 0x1e843b8847b0e3e 0x34c296843091e3 0x212c47b8119088e) (w 0x1ad4359862110da 0x1edc192858f0d7e 0x1e8408f88f10912 0x128406c84690822)) (q (w 0x2c6a296c595161e 0x2e411f459583be 0x1bf43db84a511e3 0x23de250852d0932) (w 0x75c0ee891b116d 0xc5c4ce491b8e96 0x1d2c47b891b1222 0xa8c25084990ee2)))) (q (q (q (w 0x229453d452d8a5a 0x22ac18a886b11ef 0x22944358898933b 0x7fc4654899865e) (w 0x14b4250878a9353 0x26b619088908a5b 0x1ac2451c1271145 0xeda4e3c0dd01d2)) (q (w 0x10c41e18469094e 0x163c35a886d0822 0x43456d49ef8f9a 0x1afc2f189ef14f7) (w 0x128437e8b4f0b1e 0x27be29682af01b2 0x1b7c40682910fe1 0x1a9438f87b70366))) (q (q (w 0x2c3c25085890d76 0x5d24f7c0d913de 0x1b7c47a80830636 0x1fc42ae82910a8a) (w 0x10c405c89ef101a 0x1ad435d886d0d4a 0x1d2c23d84110b12 0xf0c1df83c70b02)) (q (w 0x11a424c84a7076e 0x1c7c3db80d9161e 0x22423f8c4a10f42 0xa6c12289ef864e) (w 0x2ba415c86c90f0a 0x3542c486bf0b82 0x12243db8195060a 0x36423484a70fe2))))) (q (q (q (q (w 0x3662508b0f0a5a 0x188414c86f70f6d 0x128406c858f0d7e 0x4340c940d98a5a) (w 0x129e5a687ba8327 0x2e5a296c1df1221 0x1fc618c82c503be 0x21e2cd83d3010d)) (q (w 0x25ea1e9c46d0de9 0x11b62c486bd0cf6 0x1b8c3744ae587a6 0x182c2184b2d8de6) (w 0x10962088425178e 0xef61de8b2d0de1 0x109425a83d70e55 0x110c1a383bd035e))) (q (q (w 0x178c436884b0cf6 0x1afc35a86b30d7a 0x12141e98589134a 0x3642088ae508f6) (w 0xf4e06c83d2877b 0x1cac05b839110f5 0x110c58784b507ae 0xd6c0de43918822)) (q (w 0x11b40d18390884b 0x110c02686bd0cf6 0x10442c886b31096 0x3641de83d3134a) (w 0x2dba1c8c0d9173e 0x2e433d84b30322 0x10a42c488c70d7a 0x229401c43bd8882)))) (q (q (q (w 0x269408083bc8073 0x12d420586d6877b 0x87a1e9c1910366 0x7fc2cd825b04aa) (w 0x51c07480dd0cda 0x3740a5460b8636 0x1e4039866d08c2 0xe43e083d30c16)) (q (w 0x269435e81010cf6 0x1ce422084290b12 0x12143b387990e2a 0xe445cf83bd08f6) (w 0x10943a243bd81b2 0x6f620881bd06e6 0x1d94387868f0ec5 0x12d420586d487a7))) (q (q (w 0x2f740c881b30f56 0x1b4a212c4410dc6 0x1e32305c1b314fa 0xf642d6853d06c6) (w 0x10c40d181170b36 0xc6c3058b6f0172 0x10943bf87310072 0x40458784410852)) (q (w 0xf662088443009a 0x22dc18b81d71221 0xf6438987110e1a 0x5a1e9c10107a6) (w 0xf6600580150022 0x1ad4436811f07a5 0x1acc42586bd0cf6 0x121423d89a50b12)))))))) (q (q (q (q (q (q (q (w 0x3641c883bd08da 0x1ad443681bc8723 0x269402686bf0b82 0x1624359884b0886) (w 0xef423683910822 0x20120decb0f01b2 0x1bf21c8c78b1676 0x232c39a43bd821a)) (q (w 0x26921e9c1c9038e 0xef60de80d9077a 0x1ba407180f50d5d 0x11b615189a8884b) (w 0x22dc48d83170579 0x1e82305c74b0546 0x2694080860b023e 0x196c45b46e38ee2))) (q (q (w 0x1b8c1de47358546 0x2052371c0d9037a 0x182c45a82c10152 0x1e2a305c2a31236) (w 0x2012371c1bd0dc6 0xde41ad8807169a 0x6440d988ec902b 0x2dbc38f85ad0fb2)) (q (w 0x2e405080d501ae 0x90c3e684410852 0x1e84080874b0072 0x205421840a18ee2) (w 0x21b43b887a10142 0x110c02683710d6a 0x10442c786b31096 0xef406c87b7134a)))) (q (q (q (w 0xaca026c1bd0dc6 0x2c72050c303039e 0x47c02641bd8a8a 0x2cc2026c0d9134a) (w 0xc8c47240d98556 0x2cc20e7c54d147a 0xa3443f43bd8546 0x9b40fb46e38646)) (q (w 0x1fc40eb8086902b 0x21e41a82c502ea 0x134a3f8c2011685 0x22cc488487b8a62) (w 0x23b61ae8b92918f 0x16d248dc60303ed 0xe6a05fc0bf019a 0x212c1bd84470082))) (q (q (w 0x269635e86490d66 0x1d4a1c8c3910f41 0x194251ec1c91662 0x92c0ea4a7d8bfe) (w 0x2cb61df839895cb 0x7b410084ed1035 0x13325b0c5270a4a 0x206c5a6881306b6)) (q (w 0x149c292852309d6 0x204a5b7c04d0eee 0x13ac40d835b0b2a 0x1343bb85270a4a) (w 0x2e458a44eb86aa 0x13ac51d84311026 0x149c294856d052e 0x1ddc35a886d1072))))) (q (q (q (q (w 0x162435986870822 0x232a275c04d0f22 0x212c41c8b6f12ee 0xa643d38b61052e) (w 0x104429486b50ada 0x1acc34384eb0a4e 0x13602687770b12 0x13fa109c01f0425)) (q (w 0x32438444eb958e 0x16044ce45278e52 0x263c27f45298546 0x25de48e85628adb) (w 0x16ca45ac8b50db1 0x10144ac499d8222 0x21ac0eb82bc958f 0x7fc16d832f114a))) (q (q (w 0x14a407180f50fca 0x1342c087610546 0x22d602688b48a53 0x22d432dc65b0071) (w 0x22d602687610546 0x37c36c89a90fc9 0xa8c02688b501de 0x129423a8a86916b)) (q (w 0x110421484c10af6 0x11d659d85810546 0x8045a1832f1165 0x1343b082a308ea) (w 0x1343b082a30cb6 0x261407f44759156 0x3fe22084290152 0xaf402687611165)))) (q (q (q (w 0x3fc01c89bd03ae 0x160429488b508ea 0x3fe151804d0ec2 0x1e5a23ac1d71149) (w 0x24e207fc04d01fe 0x1ac37344a583b6 0x196e0d889928a53 0x21d232fc65f1591)) (q (w 0x203a43ac907080a 0x6cc04348b5809a 0x552043c31901d6 0x1c2458989f505d6) (w 0x20ac20586e7010e 0x25641ee872b0bce 0x19cc394818f0316 0x11f431b86210bde))) (q (q (w 0x198c425847b090a 0x12840d188371536 0x104408f8325116a 0x1f0c02687ad161e) (w 0x266a043c0ff009a 0x24e412040ff8632 0x9d44598b411362 0xb122f3c2250452)) (q (w 0x21d241bc0eb10d6 0x1aaa43ac4850356 0xa3c2b246ab8c6e 0x77c45e85e6930b) (w 0x137c01b86528bcf 0x75c120465389c2 0x22f615f82c5054a 0x15262a481ef09d9)))))) (q (q (q (q (q (w 0x264e34080e30e25 0x12f24cdc6ab067d 0x1343cb49a98a8a 0x2b345ac4087810e) (w 0xa4449a813c950f 0xa3419f493580d6 0x2c560218b589537 0x24d2523ca470279)) (q (w 0x66c09c4935835a 0x1742a7838c9683 0x2dbe01389e296c3 0x2cc416c859f10a5) (w 0x12844bd48538402 0x263e4c7834e92f7 0x198213ac2750421 0x2cc62508661864a))) (q (q (w 0x10c2594c51b1651 0x2bcc3ec44c98992 0x2e2e2d687d895e7 0x2e0e1c0837f1705) (w 0x1d125c9c1f316d9 0x19145c2892506f6 0x256433a867710da 0x10443e1882b080a)) (q (w 0x1341ad87e3010e 0x2d844294745916a 0x208428d8b77169a 0x2564339884b105e) (w 0x1f0c41584050942 0x1342088441101e 0x1f0c598880e90a7 0x1d1440c88530f5a)))) (q (q (q (w 0xcfa043c04d010e 0x1eb23a2c1b10522 0xc0c0ea48539662 0x90245ac2b5056e) (w 0x171a598c2950526 0xa3c1a045f38be6 0x2a961488aa496c3 0xae24a2c31f1289)) (q (w 0x92c1164b85803a 0x2e7e33989588497 0x2d025d2c401076d 0x247425a4b41821a) (w 0x2a416f491d8aba 0x23b61a288ec975f 0xae25dfc28105b1 0xff45144bd38b82))) (q (q (w 0x2f76242872897b3 0x20aa58dc1cd1635 0x2f9640c8be38a2a 0xafa5f3c55109f9) (w 0x19d42584be981be 0x2454572884697d7 0x2fb65e986be95cb 0x204640b850d1021)) (q (w 0x15f4120891317cd 0x2f9e28c87c09227 0x1c7a5f7c7c3009a 0x178c5a04bf1834a) (w 0x2fd614d889097e7 0x2d2a5fbc29915d1 0x2d542ec4bf9851a 0x70e2a881c297f7))))) (q (q (q (q (w 0x1b3c154815905f5 0x14f429d8241114a 0x1d840e188290b36 0x2c162a38b0497fb) (w 0x109a499c0e91265 0x1a0c17d80b508ee 0x3b459f40b58552 0x11de2548a34884f)) (q (w 0x25ca3eec2a30fb9 0xa8c5af497388be 0x283e28a8a0e946b 0x2bea46dc34911b5) (w 0x2c3c2e94afb882e 0x23d62c088f48ba7 0x2e0a45eca531179 0x14945824b3f868e))) (q (q (w 0x64e0638192960b 0x133a1a2c3450789 0xc6444a43c59432 0x2b7c0028a6c899f) (w 0x166c2bc843d09b6 0x3e41628495057e 0x142c3ad48958632 0xd164f683448eb7)) (q (w 0x209c3be8be3010d 0x2ddc2a78bfc93db 0x1ca423d850f1042 0x206441588fd10de) (w 0x68c33087ad13da 0x1e5c208880f0942 0x2fbc3be80870a0a 0x17401c4411904e)))) (q (q (q (w 0x2d34252854f071a 0x93c2af466196ee 0x179c4708be090df 0x179e25f81df0b2a) (w 0x4e2277c68b09dd 0x12b42a6468b834a 0x244c1888a5c895b 0x77c25f89390ca6)) (q (w 0x145428788191042 0x20ac3be80870a0a 0x10443b088270852 0x20642f388208823) (w 0x179e28285150a1e 0x224a47ec28b16f5 0x32438749ed85a6 0x6ac0d786e88193))) (q (q (w 0x197c2b488ea9433 0x114447a465f8226 0x81c2a882e30a06 0x160425f80b50482) (w 0x21dc3a240b5914a 0x29760d888778816 0x1b9a064c0c90ddd 0xa343074adf94ba)) (q (w 0x22cc45e4b5f851e 0x214c15480b4917b 0x35439489130626 0x104421484410f2e) (w 0x12944078bef0ec2 0x20642878821097e 0x21c282882b0a2a 0x20ac2f388270efa))))))) (q (q (q (q (q (q (w 0x209c3be80870852 0x21c559804c810f 0x15bc2bb82dc816b 0x104644088068627) (w 0x16322b7c5110f1d 0x145c40845e78eb2 0x15dc15489128eb3 0x204610088a51686)) (q (w 0x132429c299162d 0x2042440c087147e 0x14144cf8101147a 0x2d341b884e7009a) (w 0x13428284bf094a 0x2d4c05a8881010e 0x1eaa4cfc087009a 0x14643ca4a3d8a32))) (q (q (w 0x16345f986be962f 0x1afc31087d096f7 0x2fbc4cf87d18b1a 0x21c0268519010e) (w 0x21c5e88594933f 0x2d4c05a8881133e 0x1eaa5c1c087009a 0x1afc310880d083e)) (q (w 0x163428c86b31096 0x2e0c05c8b3b17de 0x267c05a8087009a 0x43417a40879102) (w 0x20f409c40b59682 0xae40e8803085eb 0x25dc25a430b8616 0xb861708138883f)))) (q (q (q (w 0x2da241eca2d027d 0xc744ae4881821a 0xcec5fc833e92bb 0x14ec1b284e292ef) (w 0x28b604387f4933f 0x884016825b03d5 0x19fc563882a805b 0x6bc08681390bc6)) (q (w 0x124c36741eb8f86 0x9dc1204b83891e 0x7ae0f5880e97a3 0x1254247849307b1) (w 0x1a2c10d833a87b3 0x11ec591421b834a 0xc14551821a97c3 0x2a8e5bd81ea8437))) (q (q (w 0x2a8c3db819d1101 0xd3c39d41eb83d6 0x2d2c185473b86a6 0xc2e19a830a9103) (w 0xcd409c81071339 0x18324cec2b50e6e 0x229a551c301060e 0x229e0e8873706be)) (q (w 0x1f1c20b8a0f0ca1 0x7c2684b7b888a 0xbf419b8b2a89a3 0x1af433d8ac69657) (w 0x1c1c37e858d158f 0x7ac38481eb0dea 0x2f8e07286c083d7 0xc0c15c82450681))))) (q (q (q (q (w 0x2fbe5ea84bc848b 0xee400880150699 0x1e125f9c36b06ca 0xd242214bf9835e) (w 0xdec41f4349868e 0x2c1a1bdc11100ce 0x12545cb41ad835a 0x15744148af0907f)) (q (w 0x80428185450aa2 0x4f41b883950ee2 0x178c42586a5088e 0x1acc35d840f0aea) (w 0x2a7c28c88a90d7e 0x1c7c407874b08c6 0x2e422085850336 0x1edc3d081eb018e))) (q (q (w 0x2d62223c80d021a 0x4845ca82cd0646 0x1acc20786211096 0x1edc54f88a90d7e) (w 0x110438f880f08c6 0x32c06380b909ce 0xa6408981eb017a 0x1f443e04121961e)) (q (w 0x111c16381211056 0x52090c0870fd2 0xa64535444782ae 0x1a5c17b88ee8fa3) (w 0x103c4d285ab0b6a 0x127c21f843906aa 0x10144ea8a9d08c6 0x1af433d84410a32)))) (q (q (q (w 0x1c5449d86bb0d4a 0x2f406580b909ce 0x1ca42c687270e2e 0x1af433d8be1018e) (w 0x10fe06387290b1a 0x1acc425810d0469 0x118c454840f0b1a 0x48421f80b90882)) (q (w 0x2a644ac423583d6 0x1f0c202810d0942 0x22a420782351056 0x10fc05c844108c6) (w 0x2f6211ac1eb0242 0x4f425a8b39008a 0x12844218afb1646 0x212c33d810d033a))) (q (q (w 0x1afc35986bd0bc6 0x1fbc3fa87f30b1a 0x32c04382350f8a 0x2752090c12103d6) (w 0x1e5a0f5ca9f1512 0x1e2c250819d153a 0x1f1a090c1210f2a 0xaca11ac5ad023a)) (q (w 0x10645da443f8046 0x19ec4ac86f48d2f 0x1bf4202858d0d7a 0x48438381210e12) (w 0x1c5e24388908243 0x1b7a06cc12301b1 0x6440d9831d0faa 0x182477cb5b1146)))))) (q (q (q (q (q (w 0x1861c4850307ea 0xe2607080f10d61 0x1a0400b830515a5 0x26963f2858d113a) (w 0x116a454c40f1151 0x29ec05a85db115a 0x2e445440b5818e 0x15c42bc82da9153)) (q (w 0x268608f89a08ae3 0x1a12297c84d0a5d 0x249a051c2a10146 0x159c2774927845e) (w 0x197c2b588eb059a 0x32c5d885b289df 0xc8c18f860d017a 0x2e540508b5d027a))) (q (q (w 0x178c31082990226 0x1acc42586bf0b82 0xa7c5b6465f8b1e 0x13be08984ee91d7) (w 0x260a544c0a901f9 0x2fec5a049838a8a 0x143c3ba4a99864a 0x15ac4f84af18ef6)) (q (w 0x229a583c11f0dee 0x65c3744b418196 0x12da5adc4b31646 0x2ed61ff8b97890e) (w 0x1e025ecca9d0ef5 0x294c3984b499692 0x2fee2508a9c97c3 0x19ec20281970969)))) (q (q (q (w 0x2bba5fec58d0d7a 0xa3c4a247338e66 0x1dea5ffc3410676 0x100c5cb4bfb97f6) (w 0x1d9c0d18bfa972f 0x2bee57d8b6a97f7 0x45e3e381170469 0x1cca11acb630919)) (q (w 0xdfc4304733892a 0x6cc39947c78a8e 0x25a42224b6381da 0x159c4f9844892d3) (w 0x12ca600c82f06f2 0x279a601c49b08fe 0x301625a84b308fe 0x1942603c0d1114d))) (q (q (w 0x2dca08bcc07022e 0x300420b85fd0c9a 0x1936343884b105e 0x1d743ca888f1179) (w 0x2a7429787c0911f 0x2a6a45ec5910d66 0x2a6e5ff8aa30646 0x300c08b4b738c46)) (q (w 0x6cc20b8968822f 0x2c3c393823501da 0xcbc5a149699046 0x1e5444782a303f2) (w 0x1afc2e08087022e 0x1acc42586b51072 0x2a744118b0f1672 0x1af433d84b507f2))))) (q (q (q (q (w 0x17fc600881f0b22 0x1ec4b48c030ca2 0x205c41187ab0dca 0x21c54e83f9080e) (w 0x1a1c4258b0f17f6 0x12cc25a8b390d66 0x22f42c886bd0cf6 0xa6421f8b7a822f)) (q (w 0x1afc2e0811f0e7e 0x1acc42586b51072 0x645bd443f8b22 0x1e640a381010d8e) (w 0xbf45a48373087e 0x3b441f807b0ebe 0x1c5436b8405092a 0x6843de87b90f82))) (q (q (w 0x2c3c5fd81a3032e 0x1acc42586b51072 0x45e08b81910b22 0x1cfa21fc37316f5) (w 0x2fbc25846c781a2 0x1a7c2a687c1080a 0xde41b981f70c06 0xb2c027826d082e)) (q (w 0x1d0422288590892 0x212c58781a3023e 0x188435988bd0986 0x1a9435e867b0d7e) (w 0x7de08b85910d76 0x207c25f851b0cc1 0x208c1d286031802 0xfe423f87ab0eba)))) (q (q (q (w 0x12d42598b39153a 0x1a1c4258b0f0882 0x164435e867b0d66 0x7dc08b8bfb032e) (w 0x1b9403d89688c07 0x2ce454e83f9080e 0x1e62330c4b50966 0x1d7c1b88379094e)) (q (w 0x12c423d871501da 0x180c08b87c1080a 0x164435e867b03ee 0x180c33081a317f6) (w 0x1acc4258bfb010e 0x45e2c886bd0cf6 0x7140e38b790d85 0x7de0098009001e))) (q (q (w 0x14aa253ca9d0f81 0x2ffa295c5230a4a 0x128408b46039546 0x15541438962822f) (w 0xdac0f08a628cc3 0x188c5a58bfe8e83 0x20fe5cb8b728ebf 0x1b1a447c3050f09)) (q (w 0xf5c4488b3f0612 0xca4381870108fe 0x2d6c34b84b50656 0x128442e89a114f6) (w 0x212c35f85e3161e 0x163c35e867b0d66 0xabc0908b9702be 0x163c3e086bd0cf6)))))))))) (q (q (q (q (w 0x105c11a4309822e 0x12cc59c844507ae 0x128408f89a1096a 0x19ec359884b161e) (w 0xc243de858f0d7a 0xf1c11a4309810e 0x67437a46c78aba 0xc2608b8309117b)) (q (w 0x2e3c25a83950891 0x6c05d85ad176a 0xc250869692d3 0x6c5d887bd12d2) (w 0x2c3c0438139027a 0x212c33d819d0226 0x1acc35e86210bc6 0xc2437a85910d7e))) (q (q (w 0x12da184c943022e 0x1a9435e867b0d8e 0x2a7438346978d76 0x250e08b86f48d8f) (w 0x22ca363c1170d8d 0x1604151831711ee 0x68c25086c691ef 0x2a743ca46c79286)) (q (w 0x212c0c98afa9287 0x19320c9c58f0d66 0x21c425882f08b6 0x1acc35f85c10612) (w 0x1af433d84b3096a 0x116e36384a70b22 0x1144b484190005 0x4e422284490036)))) (q (q (w 0x19360868349027a 0x212c35e867b0f22 0x164435f85e30d66 0x116e363845b010e) (w 0x13464ab81d109a1 0x21c40f83fd0325 0x2ce4359884b0692 0x1af433d84b3096a)) (w 0x1e3c40d86c70b22 0x128408b812108b6 0x22f 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,207993875794555023565875363844),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(20,792726454290980997),(22,71637415128336662732808358),(24,51177427936563469212387987540404125700),(28,824253301151514774),(35,10551960982613844508679),(38,66527433515093),(41,65289927183388373549236359),(43,13825794191),(48,609136323133350497794323972231),(67,712789),(76,62870636653085369849487502),(80,11363649248705133297709),(81,3468280650071422443539),(83,124824616366432827151122451),(85,8191345281055679750291),(89,100067639189659),(90,3468379734762661847065),(91,15089819494550180372486),(95,15089819494548301324294),(100,756690509506453525),(108,1040432130579177619),(109,13208337187768711176199),(127,99516809453721),(139,64381941267338275018432544),(140,1396163717401862163),(144,127005673848919),(153,1441187619047702557),(171,999920078253432979),(173,67103500542408130997485714),(183,66498963579883003948712076),(212,15089914069593136472110),(214,1261043631469543441),(221,1004369244941197344),(222,13577880060690558361617),(223,13208413748962578186278),(224,7969961830873688367239),(225,1044962122512392367),(231,906265804603555089398026919989),(233,1315079681447600132),(234,1315106069726666756),(242,8707908163811694452869),(244,71335183677961894706446504),(245,4464621025928092852249),(248,119989023840511190087385094),(250,1324087980348203014),(251,792726454089752592),(261,819750800968704134),(262,959370086871089305),(263,972895731106439318),(264,1035927981531652230),(265,10883889788148015767558),(269,435612610616322763330503279049835930656788),(278,32038895677780574146494492),(282,262471399174598936929398964252),(285,13577312602189103489072),(287,4464580488032076111892),(288,102266259734690),(290,96725429056282854917668884),(293,32038895677780574146437148),(296,105015844151461),(308,10551960975468025610262),(314,1035927981732978822),(319,105014636109975),(322,1108016912255041711),(342,837769598330101906),(349,968374537145360519),(360,29319661219447290957545510),(364,104465886920854),(368,1589788262325731348),(374,15237452002731642806327),(375,124826092151012864009969687),(378,28412966809682178847457300),(379,15053034108739421585474),(380,968391031027835033),(388,7858857968136295735351),(389,419245490366227134823566972021528940675078),(393,124807321936022),(417,80273342496835),(418,8276134276314787336632057165553712),(420,188022797295683),(421,544994935452770340),(422,887298196832829572),(423,896305396087570564),(424,950348591616016516),(425,124804368744580),(428,881519697280694527872081698848),(438,116561924366468),(439,111225344837124888237309997),(445,423386195876323335),(449,12027736550504854511622),(452,959350843269759072),(454,117661570228358),(455,126457663250566),(456,6235666084640703561780),(466,15053020595190753755202),(468,923326993851793540),(470,15237452008780970213426),(471,932334193106534532),(473,126037453485805520191979605),(474,986377388634980484),(475,262472305979671133941301526556),(476,119860593524899),(478,1040432131384615062),(480,4021795576570601553969),(482,484580867950477526198262923972349360717860),(486,972894631594926228),(489,10939973686),(492,121510330744860),(493,13208337187768711651407),(498,124825649582289029129879566),(520,1035953266741813344),(527,279807698175895012607363776544),(530,6678405983748827086872),(531,707149264137011284),(541,1040450275608510671),(543,484618917284410936155224662266431657918468),(547,8191345273908451582099),(552,14966907031),(554,999917878962077846),(566,824258248953741447),(568,1531276106215890964),(570,7047480494406002581666),(571,120410953269398),(594,1044961022799356073),(595,544988887534534688),(598,33551602663459632861003820),(606,61146779990769587196180854342714753090),(608,15436906723),(612,102762421355449467036540948),(615,12147990675),(616,7221231096757792477544315527307269),(629,74357498236005668575559814),(631,31435871731111196889497625),(636,72241841117653475872096406),(640,1071984270166769830),(656,13134550210373489418276),(659,702645112807268373),(660,79172890468361),(661,202317321011280),(662,1031427681043259561),(663,1860039978256965687),(667,102770058298488782395449373),(668,1639370194458083372),(671,8449626711987856973988),(673,130307430383788),(676,108203030288100962167349295),(677,1648379043718479918),(678,1648378493358686254),(683,131407076245678),(694,609136625549358419929361334407),(695,1035926878462746676),(696,116011228913830),(714,1040457421158785193),(723,1751936540138848260),(724,108211478896886720403791879),(725,1769950938648330244),(726,1787965337157812228),(727,1108009767845683378),(728,1751958533056086060),(729,1823994134176776196),(730,1842008532686258180),(731,126034501659974905484714052),(732,15384967400829044949012),(733,2629753),(734,24764162152),(735,1932097572764778528),(736,3547445),(737,1860039978257006617),(740,3350793),(742,3318031),(743,3350799),(744,32040297616812779986280454),(745,15717068780756244143063044),(746,972894631594729629),(747,981897982156111924),(750,3449113),(752,3514649),(753,3547417),(754,3318043),(755,544988887064780855),(756,3416349),(757,3383583),(758,3514655),(759,3547423),(761,2400521),(762,1319612968828518444),(764,3350821),(765,3186983),(767,3252519),(769,8194885795656482901271741005561885),(770,33853944744784538091667500),(771,14499618272979467206722),(772,1783483730447679532),(773,824258248953765984),(774,1819512527466643500),(775,1842030525603495980),(776,544991085618315332),(778,120411020517574),(779,100617461989524),(781,3449143),(784,3547447),(785,14942340130748496445506),(786,100617462055062),(788,3350845),(789,8449424029661579591814),(795,3547457),(796,1612345298226176038),(798,3252551),(799,3318087),(802,3449161),(803,3481929),(804,3514697),(806,479174402800838323340713809739231042732057),(807,3318109),(808,14610298737421724516418),(809,8560320698774942154901),(810,80273342496875),(811,92368775725188),(812,1026900988382969956),(813,1585320401322909713),(814,1396146124611698710),(815,164714279970299055415870495946698402299929),(816,72239811764104295672324232),(819,954843394345042004),(822,80273342496832),(824,80273342496880),(829,3514721),(830,963850593599782998),(832,819735405523927094),(833,1040455772830916791),(834,3468280650073100206105),(835,3383655),(836,4464580496830384095270),(837,10330469431197724491796),(839,100617461932185),(840,3285357),(843,34437892471454972816149681049486068524834498019356),(845,1035908187637710950),(849,544997684566949905),(850,3481969),(851,972865490711134341),(853,3023169),(854,74357498236005667501957255),(855,684627416702812184),(856,80273342496864),(859,71939277589828544830562471),(860,7969808689242353901701),(864,810728206269186100),(865,657604719426961424),(866,544992186069606422),(867,7858857968136295735320),(868,4464580475937112850464),(870,71939277589828544830439591),(871,119860593524856),(876,824242854582845560),(881,4464621008333423632416),(885,1031423831812808851),(891,1396163717603188786),(898,7464827988648627629091547519746092),(901,1026939476591943827),(907,17614238568165740544017971682778382365),(908,8560329705973257527462),(914,100617462005910),(917,123314344747336099095494722),(919,14942159953224739758086),(921,8412674667697017168020),(922,824258248483979412),(923,11363649242107861958661),(925,574474000446768720772995268740),(927,4464580473187998277652),(928,567040919528305288336269967493),(930,11806425167262682431505),(932,1540287703248216083),(934,3468379745756368805908),(936,15839494205),(938,1396149423549374502),(940,126459139006569),(941,1612349146651205719),(943,3568273057008844520987282489614878585668354080),(949,824256599887724694),(956,13577312604388730724423),(962,4464580475937247166496),(969,1031448572636536996),(973,36573843258872980180303901),(980,855784546461073558),(984,484579372508127609298420768501293839138852),(991,1639370194458222636),(995,108203030288100962368938063),(997,14942340133497879494722),(999,1396163717603188789),(1000,1396151622304178201),(1002,36574175475913290428973073),(1004,1783483730917580844),(1005,4464580475937112907805),(1006,959367338091946117),(1008,824258248953725061),(1010,80273342496888),(1016,1040435979809603753),(1023,8117382636884228022420),(1029,135252682399907),(1032,8560329682332012585122),(1034,1324114369768120326),(1038,59485062437019034444379789088444694532),(1042,11806335077677747380245),(1044,103915527094429),(1046,1441187618913443869),(1047,1540287703718486098),(1048,8707822535486598520885),(1049,1107989974220185750),(1050,846776247090651269),(1051,6678505071188846551193),(1052,3416421),(1053,279807698323500494243930701892),(1054,4464580457792821952520),(1055,3925366735148544090211014647609288722236047389),(1056,436896997308571656),(1057,1540284404713701401),(1058,11363577188362718978073),(1059,11363577188362450542617),(1060,19647332235249081641074710),(1061,3383639),(1062,3383607),(1063,1265545583842869270),(1064,18740379584583234373206036),(1065,544983388030165045),(1066,10330568524683647590420),(1067,71636714075510014758789289),(1068,1540282755446104086),(1069,1396149973036736534),(1070,4464580488031875031093),(1071,999917878962176150),(1072,13208364209916567396422),(1073,19647332235247982129479712),(1074,13540387581146570522690),(1075,11806767423241975103520),(1076,111225640025578959729721392),(1077,851279847053607069),(1078,3416405),(1079,111225344864159680141066285),(1080,544988887400448032),(1081,1589822351347335190),(1082,34155881083312062117453853),(1083,34155733486830477845463057),(1084,2531449),(1085,13135149190774270754852),(1086,11806353092076257017881),(1087,544971293200875552),(1088,67132261031769992436841700808414363654),(1089,2398346975799809384470),(1090,689132662241525788),(1091,1026940575633997924),(1092,544965795038658580),(1093,1387138925356941332),(1094,7464798300755154578202039956144160),(1095,36573843258877928318173213),(1096,262470492037476332793191841836),(1097,124258908299442),(1098,14295670941),(1099,117110606307475),(1100,57732960210173972947640468),(1101,1107986125593690175),(1102,3088693),(1103,990910129817165977),(1104,104465887019158),(1105,855784545856987271),(1106,105015642783906),(1107,107605761608481291773313029),(1108,972894628037156885),(1109,103366375415956),(1110,3416373),(1111,18135842874288826065534996),(1112,8781695141206178586793),(1113,103915996954786),(1114,762659319474267695125717221380),(1115,824258249155166358),(1116,29319845709414273399390228),(1117,66498779274588898083504276),(1118,83569393795105),(1119,3449209),(1120,1026920778719633462),(1121,21542936680),(1122,4464580475937247068192),(1123,824258249289400482),(1124,116010759012502),(1125,100617260679318),(1126,1531270607113969684),(1127,968374537145335958),(1128,118209782243481),(1129,1441187618913443888),(1130,1387154318989631508),(1131,36558131129543863999969552929543888904),(1132,31435650401713008331194376),(1133,32039670540121858879045636),(1134,31435650392705808942235656),(1135,1062970470016762013),(1136,1044961022799618212),(1137,99517748903997),(1138,1396149973036736550),(1139,968374537145385113),(1140,9076816018191838306487),(1141,2150098842696874529921138170052612),(1142,32039855016569794759639046),(1143,249114775712255073763575380126905678954561),(1144,5497674726700801859609),(1145,12544222866021097578525),(1146,1071978769387192482),(1147,851280947035054242),(1148,1589806406750928928),(1149,125350030385216),(1150,761198506106298407),(1151,19647332235247982129446932),(1152,1585329197751697440),(1153,1261090910939324424),(1154,1585329197751713809),(1155,1531279404817883218),(1156,1026919676791791668),(1157,1261090910939324436),(1158,1026920776303419446),(1159,1531305793096949828),(1160,103366375415972),(1161,70126220951326327857029282),(1162,11363577185613537116185),(1163,12101573076292473503812),(1164,135255903944767),(1165,1842028325774876678),(1166,279807698323500492044639010848),(1167,279807093712985204193264795680),(1168,31435650392705809076748320),(1169,34155881083315910609518624),(1170,12101573074642400837702),(1171,12819284141),(1172,34155733486841473364394004),(1173,32644834507279763107266628),(1174,11363577184513824161817),(1175,6641530481409864146996),(1176,515045322516465967765447049350),(1177,66497856775238581711151237),(1178,4169256928720676110353),(1179,29319845686869884097691656),(1180,1044961022799356068),(1181,85768416796697),(1182,3579051193653321211912),(1183,12544222866021097775172),(1184,911230258850786999469848666129),(1185,6641372855422973018144),(1186,14905446628856175190060),(1187,1396146124410372121),(1188,1445673074249875476),(1189,19647332181193240051105812),(1190,1396151622304055321),(1191,6715317457704702353462),(1192,1261025489527668741),(1193,103374594950228148538884118),(1194,8560320698775009263749),(1195,10330415389651463372805),(1196,1585320400987488321),(1197,29319919505397767626555414),(1198,1107986123713929267),(1199,12618536809103077457945),(1200,1108009767442768019),(1201,62266173671216612128178312),(1202,34155733495849772264980502),(1203,106391670934711007672139808),(1205,7600851279873414643848),(1206,1396151622304178214),(1207,29319661241973536102719517),(1208,1477290088379252816),(1209,999917329071923353),(1210,74357719556380712880103558),(1211,1000352269977598010409617891360),(1212,96718234826099057001496593),(1213,1585320401323089985),(1214,19647258394216945212899348),(1215,972895731307806868),(1216,13208364209916567248966),(1217,124830408887308687388491798),(1218,111225344855152482161532973),(1219,69823804902881143901438114),(1220,972895730301067411),(1221,107606942200102011332231188),(1222,968374535333118072),(1223,74356280534697629862477956),(1224,108211478923908868997890135),(1225,55012803184930330922893340),(1226,9076870067985174544455),(1227,9076838540034976899143),(1228,1108011967472877746),(1229,1661864000788758560),(1230,4516320177103526373611510708114009638599598100),(1231,1031448573777649828),(1233,1026937271394050132),(1234,450657327793896215046481420308),(1235,100616454529047),(1236,61149335581807287542366553345771536450),(1237,9076843046387410083975),(1238,2150158270771006118245676999884844),(1239,111225344837124888371527727),(1240,124807187701924),(1241,12101573076290526912520),(1242,124806717800596),(1243,1040432131183132807),(1244,1031423832416747653),(1245,9076770979996407218326),(1246,1107986125795221654),(1247,13208364209916567396390),(1248,1040435979809628310),(1249,100616455241791),(1250,135254829293631),(1251,707149264137011296),(1252,8560113501852780404871),(1253,1026919679208005684),(1254,6752319063033396625460),(1255,1441187618577883165),(1256,7858853467283299737653),(1257,4464580474287509880857),(1258,12987016787981905698841),(1259,7047444454062500708488),(1260,103366241173637),(1261,12101573076292473487368),(1262,812137028449373353370882539588),(1263,12148039828),(1264,9076766473646993752159),(1265,15384967400829514850324),(1266,14647012062339038109700),(1267,123314603042287727034376258),(1268,111225344864159682825683021),(1269,1585320401255964704),(1270,1017928977325940887),(1271,2150158270771006118245676999983148),(1272,1540287703248683030),(1273,886453928013460644046087569431),(1274,1396149973036507155),(1275,1531277205727518788),(1276,1261054627055607827),(1277,1004420928229703800),(1278,13909236883231651323929),(1279,29319587351400703724855321),(1280,32038784983802034472189980),(1281,107598567378292548068548676),(1282,119860593524800),(1283,126457663250599),(1284,12987016787981436035104),(1285,1261025489527570439),(1286,1657386792460812368),(1287,1603343596529541197),(1288,1396149973036711961),(1289,15975303740284452683798),(1290,130856783634622),(1291,19647332235236435579551764),(1292,702645111263600673),(1293,131404324577447),(1294,1396146124343336982),(1295,886471457437845056170932953120),(1296,3088665),(1297,4464580457792821968904),(1298,13134568226422474448964),(1299,13134550210374026240036),(1300,17614157431096058850378155918396276740),(1301,107598235323386772811522116),(1302,14228062295),(1303,990910129817288852),(1304,108312969494662),(1305,12101532540045589946385),(1306,1031424932129742981),(1307,8117535783463230546077),(1308,999917878962077719),(1309,1603340298196131908),(1310,100063679160374),(1311,15301812329),(1312,981902380337037398),(1313,9076798001594171441302),(1314,121509860581496),(1315,31435023095294520595759112),(1316,12101532542244747280389),(1317,1396149973305188374),(1318,9664471121),(1319,9076798001593164415123),(1320,609133602681357536392912240786),(1321,12617949347),(1322,9076798001593969721415),(1323,9076798001593969074199),(1324,29319919473846178935898120),(1325,9076798002144061571207),(1326,4169401060404111065105),(1327,69823657410009289765077124),(1328,15053002578593220976646),(1330,106397573658627413702639648),(1331,1261025489527685127),(1332,1396198901975277618),(1333,1396151622304153625),(1334,130307430326404),(1335,8560081976655523119113),(1336,11437445232199360462895),(1337,11437445226701466550279),(1338,28317776302989068642130713966038496449290116964356),(1339,1477290086164463684),(1340,1585320400517718048),(1342,10884056434532395089986),(1343,881501563393400308432514744324),(1344,4464580493531446640672),(1345,131407076188294),(1346,119859250946199),(1347,61146779975913701523868611845883478020),(1348,6641530511650326749316),(1349,1585320401456857105),(1350,762624263171604462244337197106),(1351,846776247694631065),(1352,25233924199),(1353,7969961814378463568020),(1354,23958855784),(1355,12101532542245754421256),(1356,3468379734762796032020),(1357,1000352269977598010409147957277),(1358,544997683829129248),(1359,25233924209),(1360,6752197464742805143648),(1361,14905446628856040898589),(1362,111225344855152483302383633),(1363,4169428084752130506774),(1364,126458804101254),(1365,6198795139783477764230),(1366,1612350795918622799),(1367,972865490711117959),(1368,125908846870701),(1369,11275280489),(1370,756691059329900678),(1371,5903665252851260727429),(1372,959366237707739270),(1373,1540287703718486038),(1374,13577600837514064396392),(1375,12101573076290526978065),(1376,901327947130241644526205239364),(1377,1531279404817883156),(1378,29319919527921814218211350),(1379,1697919188435918913),(1380,12617964804669589348377),(1381,3088695),(1382,13577312602188096593959),(1383,544969643463712790),(1384,1108012517295800498),(1385,1387141674270367764),(1386,990910679573217413),(1387,4464580470437675474964),(1388,887312492832915590),(1389,1261037034668236822),(1390,10330613566177009647636),(1391,43525757233664430963171390),(1392,1441187618577842208),(1393,66528037576771),(1394,762659319474357768217977626628),(1395,1031427680908943508),(1396,11363577191111095369757),(1397,2302073),(1398,8523368657784919343254),(1399,129756667805853),(1400,15436415081),(1401,32040223861371028388487172),(1402,544971292731154457),(1403,9076770979996205965462),(1404,1396149973036736537),(1406,130307430326444),(1407,1441205211435032624),(1408,1261043631469543432),(1409,70126147164364328817426564),(1410,279808000370424893023302664236),(1411,12618969118932505993271),(1412,11363487112521276694548),(1413,74357129229057803783684231),(1414,118211795460249),(1415,67),(1416,544953148775776264),(1417,1441187618913443865),(1418,30830043577577798159638532),(1419,98964167532596),(1420,544971293066657824),(1421,1040457421158686757),(1422,13577312605488242237457),(1423,9076798003793396162695),(1424,11806353092076257116189),(1425,1585320401323089945),(1426,9076798003793396162710),(1427,1107986124788383891),(1428,8523427186985137373320),(1429,911190364003551265934797152289),(1430,12101532537847171039300),(1431,7932955736241568268438),(1432,837766848812695697),(1433,959366238378950809),(1434,15839232093),(1435,1261055728781828104),(1436,1585320401457225760),(1437,1031424932129874068),(1438,113945243463828613737652292),(1440,107605761608481291773353989),(1441,1040435979809603750),(1442,1071984270166999238),(1443,977398225181523992),(1444,103908144218140),(1445,14905446628856040955950),(1446,1040457421293019305),(1447,810731502253547541),(1448,707149264137011320),(1449,15436030057),(1450,15237433991081979469849),(1451,16040902799),(1452,30830043577577798159613956),(1454,4464580457792821968916),(1455,15089945617330784911409),(1456,11806425149670160703520),(1457,8412674667696815808657),(1458,13134550210374361849892),(1459,544953148775759880),(1460,544953148775776276),(1461,2150165702038314504837535380291612),(1462,262463237744553761983627837444),(1463,126033652911562739270451205),(1464,19949268479188366558019588),(1465,435580207154399965940830382033066233430045),(1466,1477256001304002628),(1467,1071983720276615337),(1470,1193490186344906756),(1471,13577312605488242499632),(1472,119860593524832),(1473,121510330744952),(1474,11363464594521126412293),(1475,4464621029776719314976),(1476,999917878961954963),(1477,262463238002884740209226858500),(1478,74357498236005668642668679),(1479,119687567288493311217205314),(1480,13134550211474074664996),(1481,17614360195764928077432756408097587204),(1482,11437373172956055117849),(1483,12987016787980898795549),(1484,9076870068535266394247),(1485,12986944723789992796192),(1486,126457663250575),(1487,1855536378629718081),(1488,9076766458802244731033),(1489,972865490711109768),(1490,2292174757518618429041630098505756),(1491,10330559516384411435016),(1492,13208337187768711503919),(1493,12101532543345400348740),(1494,1477237858758156356),(1495,9076622340864584360083),(1496,103374594950219900188172295),(1497,1531279404348096532),(1498,1585320400316006429),(1499,8154005873315648503840),(1500,12544240880419607060505),(1501,14647012062339038109705),(1502,10330424396850718212115),(1503,1076464776828543126),(1504,15385039467769401614361),(1505,1477288986652958799),(1506,130857387671742),(1507,15089828501747556081668),(1508,11806425149670295044141),(1509,5571461702991948750868),(1510,13577312605488242360365),(1511,102762089250996398223433765),(1512,860289795288826018),(1513,1950091627557322772),(1514,111225344864159682288812109),(1515,18777495598732707710884520403325591601),(1516,756671264362053664),(1517,12987503185538090278937),(1518,702627519077785685),(1519,544759509646401568347849367685),(1520,12617801780),(1521,64381941429492603098791988),(1522,15301804137),(1523,8121032768),(1524,846776247694598291),(1525,1873550777609060432),(1526,1697890048424574996),(1528,702614322790277145),(1529,1031444175731146949),(1530,2150158270771006118239079124811820),(1531,11363577191111229612061),(1532,36573843402994766265679897),(1533,92367097700439),(1534,544997683829129245),(1535,1000352269977598010409483690016),(1536,886468442133063273955830980662),(1538,8276094662233603991441753449431069),(1539,107605761608481291773386757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720204,get4 s2720204 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720204 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x64e359884b0c99 0x13340e683551175 0x12ec2cd85310696 0x2fe418e880a8697) (w 0x116e2c082fd11ee 0x2e40eb890b0ed5 0x116c455891114a6 0x1e9c0c9445b8546)) (q (w 0x21c15786bf0bc6 0x164435e867b022e 0x64e25086c70612 0x164435f85e308b5) (w 0x45c0c986c7094e 0x1b1c0ce84a117f6 0x45a0c9cbe7022f 0x179c0c9430996a6))) (q (q (w 0x45a0c9c117147a 0x215c2bd445b947e 0x15f44898311054a 0x86e063821a8bcf) (w 0x17c42d387d70b61 0xa6c14e811103aa 0x4e412282b904ce 0x31c58c833b056a)) (q (w 0x17042f18637060a 0x4fa326c58d0d7e 0xc14063864d170a 0x163435f85c10bc6) (w 0x48445288a28c9b 0xe3402e83bd001e 0x2d3425f83ef094a 0x64c184845b16ee)))) (q (q (q (w 0x11045fd81170a0a 0x1b120c9c771022f 0xd0419c817d0302 0xe3608b87b68613) (w 0x4ca1dec0c716b9 0x18845834133860a 0x1624359884b0d7e 0x40424c86c488b7)) (q (w 0x1b162c082d90b4a 0x20a42cd82550059 0xcbc099871f092a 0x7b4362831d114a) (w 0x14743ad86390a8a 0x1e2c402874b0326 0x1e84305838d022e 0x1acc31b868708b6))) (q (q (w 0x104437e85890d7e 0xb60c9838d022e 0x223a208c0fb0d5d 0x1a4524445b834a) (w 0x2f406585b28c17 0xcd405082b5128a 0x18e62d4865f0532 0x26fc430838116e1)) (q (w 0x1344065830a8cbf 0xa7405e899c8617 0x1344185865e89a3 0x21841c081f50c02) (w 0xc2e25d8ba9137e 0x300420b8a0f14f9 0x15142d28499105e 0x18e43d085810616))))) (q (q (q (q (w 0x20e435f85c10bc6 0x20243e6884b0d6a 0x164435986870f8e 0x1cbc301430b863a) (w 0xd2a20bc1a50d16 0xd2e24a831901f2 0x134608985a9082d 0x258416d81ff0d61)) (q (w 0x1e842c082a30fba 0x1e2c1a5871f09a2 0x18dc18e8ba90616 0x1ad441c86bf0bc6) (w 0x164435986871096 0x45c40487cd0976 0x1e2c1a5871e8617 0x18dc2a48b9509a2))) (q (q (w 0x20e435f85e30c42 0x1acc343884b0d6a 0x20243e684bb0b22 0x1d2440e434b822e) (w 0x1acc343884b06f2 0x2d043e684bb0b22 0x1ad441c86bf0b82 0x10c59b44d18b22)) (q (w 0x178c2688381037e 0x164435986870d7e 0x6fe08b880d0696 0xa8c47b88f1057d) (w 0xd2c3d081bf0f16 0x45c3a5880d0616 0xb43ac81930982 0xb608b8805071a)))) (q (q (q (w 0x16920dfc1a50c99 0x300424c81851306 0xc2414787d90bfe 0x1a1c42586bf0c6e) (w 0xc741bc858b0d66 0x159420087ca8613 0x2bbc2ff85311802 0xc0c5a5871f0fb2)) (q (w 0xc2417e8333060a 0xc943d08581064e 0x1acc343884b161e 0x20242c586bb0d4a) (w 0x1d043584309822e 0x1b7c03d81470246 0xc2e1c48191033e 0x6cc0a389331541))) (q (q (w 0x1f5417e86df00f6 0x1c7c24a830b0f0a 0x18dc45183890266 0x2bba185c58b0d7e) (w 0x14f4099871f0636 0x21743d0830b114a 0x1d2c37e880d0612 0x162c35f8637022e)) (q (w 0x2d4c0c9802d071a 0xbf43ed871e8613 0xb143db8391112a 0x1bf43c581df01e6) (w 0xb428883090986 0x14b2184c1170326 0x22a44f8430b91ee 0x1acc425810d047e)))))) (q (q (q (q (q (w 0x4dc22084630b22 0xe3426181bf0e3e 0x175438f41bf822e 0x2b240f7840f082e) (w 0x1f3408985a909de 0x178c31b81171012 0x1acc343884b0d7e 0x110423183790b22)) (q (w 0x203418587a1026e 0x6fc3c5838d0e96 0xb41848511022e 0x45c403402d8326) (w 0xc143ed402d805a 0x6fe08b878b071a 0x1ac414b80791519 0x1e6c4518b430516))) (q (q (w 0x3640998195063a 0xc140df87a10402 0x170431b8193071a 0xb4090858b0d7e) (w 0xe320dfc1170f16 0x162c35f86210f9e 0x1b7a0f7c1170f16 0x2bbc5b185310d46)) (q (w 0xc2621f8448847f 0xce41a0817d0302 0x20243e6823f05fa 0x5ba11fc117100a) (w 0x28c40d9843d083a 0xa4410f80290dbe 0x6403c823f0516 0x36440688ef0d62)))) (q (q (q (w 0x3b40f787a10402 0xe340df871f092a 0x20e435f86370326 0x162c359884b0d6a) (w 0xa60168121022e 0x1bdc3ed829711c5 0x3cc2c586bf0c42 0x1b8c5d88416837f)) (q (w 0x694089880d027a 0x20243e681bf0dfa 0x178c3108637071a 0x162c359884b0d7e) (w 0x2d0a0dfc1170052 0xa8c47b82bd08ea 0xb40df87a10402 0xa40c981170e96))) (q (q (w 0x6fc44a871e837f 0x201428b81170052 0x25442d94029822e 0x165c0f441bf8e5e) (w 0x1f3c40887a083d3 0x1e2c2c686bf0c42 0x146c25281170e96 0x7be0168029097e)) (q (w 0x77c2ca85e709bd 0x146c252838d03de 0x12fc08b874b0326 0x1df4014c02d0052) (w 0x45e1f78556805b 0x14aa0c9c5191045 0x20220f7c823080a 0x1a944118a0d080a))))) (q (q (q (q (w 0x209c0c9858f0d76 0x8fe50382d88327 0x28ea185c0fb1371 0x61409c434b86b6) (w 0xe3c22e43898302 0xe460678138871b 0x10761828bed0b1d 0x13f427d805f0415)) (q (w 0x82e355856080bf 0x1ed221fca951449 0xe72231c7b30052 0x178c324813d14ae) (w 0x24a23ac6bf0d7a 0x72c2bd44d1811e 0x21c3c445498392 0xa43b645618f0e))) (q (q (w 0x1ac36d4595810e 0xa404386668b53 0x2400787470bab 0xd6c51245e78026) (w 0x18e6043876e8c03 0x1db2326c8d10e8d 0x2b2c47246398c72 0x1a8e00281308cbf)) (q (w 0x2d12355c50f1755 0xd32362c54f070a 0x4e2363c12f025a 0x13ba37bc13d0036) (w 0x1eda1c0c1f30702 0x15e41e644a7894e 0x16345658a1c89df 0x10c5b6474190fe)))) (q (q (q (w 0xb3c37b813d053e 0x27d42f187410596 0x1d1e2c686bf0c42 0x1d262b9857908a5) (w 0x1d663cf80870f39 0x118c3adc04d0f69 0x183c34a85388f8f 0x1f3e20189e88f97)) (q (w 0x25923ebc1d9043d 0x1e439d47dd86f2 0x36410082251392 0x21c01487e881b3) (w 0x71c0e584fe9037 0x12ac25485d6903b 0x1e24014856090af 0xa2c14881f68ac3))) (q (q (w 0x24009865683ef 0x106c2a4485d801e 0x71403d82248a93 0x1a9458e86c3038e) (w 0x2400985190d76 0x4c0048657001e 0x15143ae8a9f001e 0x175433e858309fa)) (q (w 0x3c00481cb038e 0xc94340488f8026 0xa2c537872c9147 0x7142028b7f073a) (w 0x1a9435e8649038e 0x223c3a948a98d76 0x71c00784ea911f 0x223c33641c78396))))))) (q (q (q (q (q (q (w 0x223e009800f0012 0x1e1245dc3c31659 0x2a7433848e38346 0x24009874b0346) (w 0x239c19848ef801e 0x8dc0e482310b4a 0x23bc24c8583047a 0x243a9866d0bce)) (q (w 0x1d3a118c013001e 0x7dc39643318a36 0x1aec352874b16fe 0x24336875d153e) (w 0x3c2a285050026 0x2cca0fbc88f0462 0x1752118c1c50392 0x1d8400780090026))) (q (q (w 0x25cc55484588bcf 0x117c20d85870256 0xf6c1ba83988e9f 0x15262bf854887b7) (w 0x1a0458689cf002d 0x4c00486670e9e 0x162c35f8637001e 0x19f40fb84e70a22)) (q (w 0x3c00480130cda 0x1d4c11887308ea7 0x3c00480130cce 0x1d4e4ef87308463) (w 0x4c33687db0d01 0x2f8417e800f0012 0x3c39880eb002e 0x7dc28880090026)))) (q (q (q (w 0x234437687610ea6 0x242f3867d0dda 0x138a3a9c00f0026 0x1d14338488f8a76) (w 0x6cc31b86c3064a 0x1a042c689a50d7e 0x1d2c009800f0012 0x1d1404286c291a3)) (q (w 0x1d2c0ae832502e2 0x1c3424b875d11a2 0x8f439f82fd060a 0x162c35f86370756) (w 0x3c00486810a22 0x7cc4b6423d8026 0x1d5c39e8b4b0b66 0x1ec04284d091a3))) (q (q (w 0xa2c14886c30366 0x1c3442e83a7046e 0x1afc2e0829915d2 0x19b40fb85110b16) (w 0x1d4c32686810462 0x2437687610bce 0x1d744698013001e 0x30c06b88d10c6e)) (q (w 0x188414c8a71047a 0x1444118858b0d7e 0x179c3a9864d0d02 0x19b4376876103ee) (w 0x8f600780090026 0x13462bf83f50b49 0x3c1dc838f08ed 0xcec0d1874a8773))))) (q (q (q (q (w 0x1934340866d064a 0x3c00486ed0bce 0x16ee3b085bb0026 0xee20f8c0c303e1) (w 0x139c1928acf0202 0x7dc3a9864d0d02 0x19b42f3867d047a 0x1bb400780090026)) (q (w 0xffc448423d8ec2 0x1cac0d189eb096e 0xf543ab860f0e7a 0x188433d8a71047a) (w 0x1d2c2c686bf0d7a 0xa642dd82ff0606 0x8c43a9864d0d02 0x19b43b081f70bce))) (q (q (w 0x1bb400780090026 0x8c624c845283ef 0x2a0211ec5490ccd 0xe3a0c0c4b10302) (w 0x17543f243b987ce 0x72c0e288e087cf 0x179e08587468b77 0x138a326c99b16fd)) (q (w 0x72e0e581c50a62 0x15142ea8a150cf9 0x3c00980090fca 0x26b2361c31d0932) (w 0xcc2376c7570e7a 0xf7c2ab88a9124a 0x16943a186ed07aa 0x126411b857f0a92)))) (q (q (q (w 0x19240d78a9d08d2 0xa3c396831d0d7a 0x15741e38b7f051a 0x14642c886bb0d4a) (w 0x19f40fb81eb080a 0x3c00980090baa 0x7dc0d78a9d0d86 0x3c00980090fca)) (q (w 0x4e45dd813e846f 0xb0c48880b91326 0x19445a58aa30e62 0x3c00481c90c46) (w 0x7dc3ab873d038a 0x24943a141c985fa 0xd540e585490cb2 0xf8c1ef8bad0aba))) (q (q (w 0x101400780090026 0x724241823c8397 0xa342ea867d0396 0x178c32486a510fa) (w 0x1af435d84690c6e 0x164454e81eb0d7e 0x2400985190f0a 0x1d840fb81af001e)) (q (w 0xe62007c739046e 0xf2404e41c991da 0x1d2a0e5c36d07a2 0x68c5c0400f801e) (w 0x3c1d483af076a 0x2a742328230846f 0xd441a781370d9e 0x2e04214857f046e)))))) (q (q (q (q (q (w 0x3c1da83a9075e 0x1a0452588908463 0x4ac50489eb0946 0x1174310867b0202) (w 0x2a7c24c86bf0d7a 0xd0c32a87e5153a 0x15fc0078351069e 0x8f411886ae847b)) (q (w 0x8dc19f828d051e 0xed41d483af1702 0x4044f04231801e 0x28bc05c8b5d153a) (w 0x3c1a8834f069a 0x15fc11b8bdb047b 0x2e042c886bd0cf6 0x3c1da83a9075e))) (q (q (w 0x5c18286c08663 0x1b3a00bcb0d05f2 0x199c00b86af0662 0x8dc19d834d0462) (w 0x3c1da83a9075e 0x5c28c86ce802f 0x3c1da83a9075e 0x22fc2c687e4802f)) (q (w 0x117200bc0170c62 0xd441a782318376 0x4ac1184331801e 0x8c60078351069e) (w 0x7ac28c847b0479 0xd0e1928016847b 0x1a042a4c2a31125 0x3c1a883530686)))) (q (q (q (w 0x2e0411b823c8687 0x15fc1da83a9075e 0x221a11ec7e5001e 0x24b432b869b1636) (w 0x2d74456850d0a26 0x199c1c880cf0bb6 0xd4c2bd8297047a 0x15fc11b8351069a)) (q (w 0x3c1da83a9075e 0x8f63f283430d82 0x8f21a1c0cf16b9 0x8dc198423d8202) (w 0xed41d483af1702 0x1b3c2bf800f047a 0x3c1da83a9075e 0x1f9411888a2847b))) (q (q (w 0xebc5c0857f046e 0x5c00783b50752 0x5c11e86ae802f 0xb2c03388ea802f) (w 0x186c09e86f713ea 0xa3c2f342318bba 0xebc00b8a04846f 0x8f600783b50752)) (q (w 0x140c27d82010a3d 0x8f41f38a408663 0x3c1da83af0752 0xd4e0ff821e86a3) (w 0xacc15a80d703a9 0x19f20eac2ff0536 0x11b2159c0df01de 0x49c33e43a9824e))))) (q (q (q (q (w 0x1e433e43b58246 0x35446643e780e6 0x11b643688ad15d2 0xa28fc0bd0b55) (w 0x4665878119172a 0x21b441c85210859 0x4140df86028a43 0x2741f58092837f)) (q (w 0x127c1fc895a87d7 0x179e0338a0a8bab 0x180e033804b0279 0x92612782491631) (w 0x93e033810f1445 0x1c6230dc31d10b5 0x2bc0b64655897e 0x11cc0ae46598152))) (q (q (w 0x1a061fd8ba488e7 0x164234dc0bd0b65 0xa1c04745138a26 0x4a409286c08d87) (w 0x2d543398b228ddb 0x1ce65ac87548e1b 0x6662048199148d 0x1cf63cb84410ac1)) (q (w 0x21c23a1c38b0381 0xb8425b474b88f6 0x1d4e42b885e85c3 0x185630a8b1f071d) (w 0x16b21fac3f50d85 0x11d4361c06900ce 0x106c22f84528eaf 0x1d860d18a8088a7)))) (q (q (q (w 0x1e0242bc1ab1501 0xec4206485d8346 0x2df403648878756 0x215e20288569147) (w 0x117206dc0db14e5 0x228216ac57905aa 0x219c446459f8b3e 0x24fa433c40b0522)) (q (w 0xc94471435786ae 0x23460d786c89153 0xe641cf80450705 0x239e2b0879691a7) (w 0xb7a475c38b15d9 0x23be2c382ab025a 0x65c54084050f29 0x1c4456a878b08f6))) (q (q (w 0x1bb422f841b161a 0x2212478c797162e 0x12643c5842917fa 0x23c420d845f10be) (w 0x23c420d8753079a 0x1d4e3cb879508be 0xcfa42fc0f717c5 0xdac5174885848e)) (q (w 0x23de123874691e3 0x2c5c5fc88c310fa 0x1bc40d787910f06 0xf74448490b8ea6) (w 0x6bc4a1879687bb 0x1d4c37884990f16 0x20fc11a49138f02 0x157445283e30efe)))))))) (q (q (q (q (q (q (q (w 0xbf42cd85310a82 0x1e443c1831d17f2 0x18dc1dd847b0e62 0x1a9435e867b0d7e) (w 0x11a420285910d76 0xe2249fc797153a 0x2fe425184691452 0x1574298859b05fa)) (q (w 0x19c49f85a50a8a 0x101454e847500d2 0x106c21487910f06 0x244c3c0847b0afe) (w 0x1afc2f187950776 0x1bc42c886bb0d4a 0x6bc3cb8b170ea6 0x1e043a986f10f16))) (q (q (w 0x1dfc192890a927f 0x29e2485c101025e 0x242c3c0494387f2 0xa0c047490b8f2e) (w 0x151401985a5012e 0x217c11e8697145e 0xec40af87910f06 0x55c214888708ce)) (q (w 0x2cc40318a9d0946 0x11d403586d30ec6 0x1e5454f878b080a 0x66c3988797162e) (w 0x1d4c378857f0f02 0x11ec489847902b2 0x5a404d41578836 0x242c22e8059012e)))) (q (q (q (w 0x1b4c3b18b3102ae 0x101423a806300d6 0x221c0ac819b0f16 0x2c5c2bf841b08f2) (w 0x1e543a986f1153e 0x11ec48987970f02 0x242c58541578e62 0x5a6489857f0836)) (q (w 0x4c42d284b913d9 0x1a5c11a854506b2 0x27c11e88f10f1a 0x1e0c0808b5d0006) (w 0x20e40af84290f22 0xf5435e867b0d6a 0x19c0348a9d08d2 0x1e5454f840508ea))) (q (q (w 0x1e040d78b170836 0x1e2c0b4885f0afe 0x1e5c49f81570bae 0x1d4c378847b1226) (w 0xa0e45d823482d3 0x5a422e869786e2 0x1e2c0d78a9d08d2 0x106c21487910f06)) (q (w 0x19240af8b170afe 0x1d4c3788a9f0d7a 0x244c3cb87810f2a 0x24fc0ab85d707aa) (w 0x1d5c0818b5c82af 0x19c03486511452 0x2a74251859108ea 0x11fc2438795080a))))) (q (q (q (q (w 0x106c3c887830f16 0x244c3cb8b170afe 0x1bc40ab8711034a 0x23ca0abc7810ea6) (w 0x19fc2e080d511aa 0x2c720b4c67510da 0x78c30b45d78a2a 0x1292312c62501be)) (q (w 0xdb2252c4bf0a36 0x147a1e8c03307a2 0x48c333451f8196 0x94c5e84667824e) (w 0x74444475785e2 0x27ca42fc9570196 0x212c22484430ace 0x4245c544498d0e))) (q (q (w 0x4242d648878206 0xc842d848d58206 0xbc445548f3864e 0xbc405889c085e3) (w 0x12fc2c2857b015a 0x97448840ad8546 0x81c12081e309be 0x2c60568013097e)) (q (w 0x161405882a3175d 0x137c12e82c285e3 0xa14120425d83c6 0x2c427e82f104ba) (w 0x12fc2c28013015a 0x194c4dc40138546 0x3c3ae40ad83ce 0x78c329825c801f)))) (q (q (q (w 0x15b2058c2a3097e 0xa8c25f85850412 0xa1439d8656850b 0xa8c25f80ad0026) (w 0x25541a640ad801e 0xd44338428589c2 0xa1614281e705e3 0x78c12e843509c1)) (q (w 0x17417188a50af6 0x12fc14282090e32 0x2b40e380130546 0x4c14240ad8b0a) (w 0x1ab20e3c00f097e 0xb0a12ec5850716 0xd3401b8a310622 0xdc31584e0806f))) (q (q (w 0x207410380b10482 0xa8c2c284ff169a 0x2b412e81c70026 0x16bc0054037897e) (w 0xd3c0f384e106d2 0x97400982a30b0a 0x2b401b8385097e 0x7142dd8b028027)) (q (w 0x9740e380130012 0x1dea004c4bf015a 0x223a009c0090a36 0xde0f3800b06d2) (w 0x16bc01b88ef0479 0x13dc15184bf0b0a 0x4c1c2838b0012 0x2428d876c8027)))))) (q (q (q (q (q (w 0x2c6026876e815b 0x1414058851b0ef9 0x2b400980090a36 0x2428d802c8027) (w 0x2428d876f0026 0x2b620d857a805b 0x12fc2c28013005a 0x161405640138546)) (q (w 0x166a016c2a3097e 0xa43b740ad8926 0x1df401680090a36 0x14fa016c0090a36) (w 0x49c4db40b183c6 0x7161518a3505e2 0x38e07180f505e1 0x231a07ac6250389))) (q (q (w 0x22cc15e41c5840e 0xdc0e285030aa6 0x16bc09782f103ce 0x3c15184bf0b0a) (w 0x21c37d41c58026 0x71431c41c78df2 0x71601680090a36 0x146c0e2812d0c71)) (q (w 0x3d40e2c02d0012 0x18e4211857a81eb 0xa8c004851b005a 0x1e4a103c585097e) (w 0x168c171423d83c6 0xdc17882090a06 0x71431c85af0956 0x2428d8013005a)))) (q (q (q (w 0x81c2c284bf0546 0x81c2328454840f 0xb40e280f50c72 0x26004851b0026) (w 0x1372009c19f0dbd 0x2acc3be402d97e6 0x1e5c026878881eb 0x21c40141c58f0e)) (q (w 0x2cf42c842078fea 0xaa4128420986b6 0xb8e073841084a3 0x1884022804312a5) (w 0xd36359884b0d7e 0xb3c37b804f0231 0x188408989fd10aa 0xb3208cc6bf0bc6))) (q (q (w 0x13c21a7c2cb102a 0x12e44ca41f583ea 0xed609583b486a3 0x24ca171c0f305c5) (w 0xfcc26844118366 0x10d628b8a9687e7 0x14a268c5230f95 0xdcc2ea4053824e)) (q (w 0x13761ad852086e7 0x2daa27bc9df0e69 0xc8c3a043bf877e 0x14fe250870c8a43) (w 0x662198c5850661 0xd24184419980d6 0xd260d5883e8613 0x27404a8279011d))))) (q (q (q (q (w 0x9e600788a4812b 0x1faa2a9c00b05e1 0x16be3fc856d810e 0x4fc09e810f017d) (w 0xffe1ff8b9a8b77 0x19c4f28a2915b9 0x19441d285bb00d2 0x1756241847d035e)) (q (w 0x19c2da80bf1779 0xe322ddc5bb00d2 0xe362c3800d025a 0x18963d980870f69) (w 0xb9e17482e70595 0x18ae04380290fd9 0x2bba338c4d10ab9 0x9cc27846ad9052))) (q (q (w 0xa64534427384da 0x1c6614c88fe8e1b 0x1cd643688391315 0x17d21dec1a70779) (w 0x1d322fac8b50606 0x1041a6473b819e 0x1d065c78c04869b 0xcec17382471401)) (q (w 0x148435f86370c42 0xc940d1858d10fe 0x104c20a88ec8e9b 0x233a3aec433085e) (w 0x125451b47938546 0x10fe284843e8f97 0x10cc5d983c711b5 0x2fc530481586b6)))) (q (q (q (w 0x102c0d084b6903b 0x2a442e186b28817 0x4c22e1c6f106f2 0x21cc4bd4131800e) (w 0xdd449048558942 0x434553487387f2 0x22ae0958560911f 0x36628d81db01b1)) (q (w 0x168e19885a308b9 0x76436088e70716 0x22d639880d90b0a 0x248a463c5850b45) (w 0x67c3c5859b08f6 0xa5412982550da6 0xe2c3608079043e 0x1d4c3c388c706e2))) (q (q (w 0x3643c687810f2a 0x232c2bb82ab116a 0xe410082d91192 0x1e363cb85610e62) (w 0xe2c36080770fad 0xa4436988e7118e 0x1afc31b833f0516 0x23243988039153e)) (q (w 0xb6418e82ab0aee 0x1e34378819b0f2a 0x80446587970f02 0xe63988039094a) (w 0x95403e802f03c9 0x3641108b29052a 0x146c02e881103b6 0x6b203ec201169a))))))) (q (q (q (q (q (q (w 0x1e5406cca9f1442 0x7963cb81ad8f02 0x1dc37881ad0da5 0xe4080879700f2) (w 0x79445586f0835b 0x80410f82950da6 0x7963cb80390202 0x1bc43c0819b1445)) (q (w 0x79403181ad139a 0xe403e89cb0202 0x5a03ec7970e62 0x1e0447388ef025e) (w 0x80403e81d90f2a 0x11442d240178072 0xaa412089870aa2 0x5c45287f10aee))) (q (q (w 0xe410085850e62 0xe63418240802f 0x1f624c81a30969 0x2fa00bc0170ec5) (w 0x1b0c09f813d0212 0x6b64fc83a50ca2 0x151447a831b1561 0xe644928909097a)) (q (w 0x1a9432487830e62 0x1e54202807d0d76 0x1af433d856f0f16 0x1e5c00b878f1522) (w 0x97c0d9817083cb 0x219c0ae859b0da6 0x23d418e832d0636 0x5c2b787310b4a)))) (q (q (q (w 0x101425b847b0f2e 0x108c2cf878b0f2a 0xdc423b845d0af2 0x1aec352858703ca) (w 0x250c1ff89eb0256 0x101425b847b00fa 0x68c35e867b0f2a 0x2a4435f86370f16)) (q (w 0x5c2b781c50f1e 0x12dc49787970852 0x1e543c581a3080a 0x1e3c54886bd0cf6) (w 0x6b203ec797002e 0x6b64f583ff1286 0x1f4378819b0f16 0x1afc35e85e30cf6))) (q (q (w 0x1e3c3c187911522 0x2a2a03ec797002e 0x1d4c2b041c58362 0x1f437887970f0e) (w 0x8860f5879483cb 0x7943cb878902ae 0x170c03e87870f16 0x1e5c3c581e5026e)) (q (w 0x13c200bc0170f1e 0x21fc03ec26504d6 0x1644359868704e6 0x5e00b878083cb) (w 0x2a720d6c19d0359 0x1e5c3c5879510ba 0x1bc4110878a84bf 0x1cf43c481570f2e))))) (q (q (q (q (w 0x1c120abc7810f0e 0x8ec1f1835b051e 0x240420285d5175a 0xffc34a8795162e) (w 0x192433d86a50b76 0x1afc35e86bb0bc6 0x1e040d781570b1a 0x1e2c3bf87830f22)) (q (w 0x5c3cb86f104be 0x1f544e28b1c82af 0x172411d83448443 0x258c1ae806d0516) (w 0xe1c02c8399073a 0xf4202813706e2 0x276c00d843080b3 0x45439588ed0b6a))) (q (q (w 0x1b0401e84a30e9a 0x1e0c3c8840f0846 0x192435a886d04be 0x5c3bf858d0d7a) (w 0x1e1c3c5847d0f2e 0x55c39e87890ea6 0x1d3408d88ec8477 0xe64360809f0946)) (q (w 0x8ec22e837100b2 0x12642bf87910dda 0x1af4324871104be 0x1dfc2c686bb0d4a) (w 0x10143cb8b17002e 0x1e1c3c5847d0f2a 0x1ec39e87890ea6 0x1660ab87630da6)))) (q (q (q (w 0xa4c4eb86610b49 0x164208807f1052 0x11ec11086d300f6 0x1cc458b84051502) (w 0x97c24c857f0ec6 0x55c2c686bb0d4a 0x1c443c0873d0f12 0x1663ca87970f16)) (q (w 0x1b4c110c3250e89 0x18dc3ca80590366 0x5c3bf858d0d7e 0x1e2c388878102ae) (w 0x2c5c3cb40178f2e 0x5c2428795170e 0x55c3a987870f16 0x5e3cb873d0f12))) (q (q (w 0x5e00b885d0f15 0x1f5202cc371149d 0xd3a0abc325033e 0xfc45ce423b8542) (w 0x9ce1538be884bf 0x163a150c32914e9 0x145c3fc43458cbe 0xfc61c58986870f)) (q (w 0x211a208c0290ad9 0x23e44ea44a590f2 0x1fc04b44f1835e 0x15b625589fa8ac3) (w 0x15be1cc89970ac5 0xbc22cfc32b1629 0x4a447545c391d6 0x197e04387f28bab)))))) (q (q (q (q (q (w 0xbc2330c0871001 0x842341c0f701ca 0xbdc21f421184fa 0x197e014865e8d2b) (w 0xb2c173826d0495 0x9b45c9424b859a 0x1b0614c885b059a 0x1b4e2bf84a91649)) (q (w 0x25fa376c65f1055 0x4b417846f195b2 0x21c38d4705825e 0x21c3f647118e3a) (w 0x23414447318ff6 0x18ac3fd408d840a 0xa2640d87f6840b 0x1fe2315c4850fcd))) (q (q (w 0x82c1a044118822 0x1cf617f88448417 0xe23a6c3e90819 0xda400547538386) (w 0xda64a4887c8017 0xafa1e5c3cb0e99 0x1c142e1476390d6 0x1dfe26e8bea8b87)) (q (w 0x32605c87630191 0x6b20b6c47302d9 0x39c16144738cf6 0xabc0904763854e) (w 0x10142978b9e8243 0xece28a83b28f03 0x105400d80451145 0x21d449188dd1172)))) (q (q (q (w 0x1a8e00386a28f07 0x1e1e52f812905e1 0x297a378c6f1002d 0x2bda3c3c787024a) (w 0xafc00b47898202 0x1e2e24b816e857f 0x8d23c6c35b0ed9 0x1c723c7c4b508d2)) (q (w 0x442a94791892a 0x42c5804015802a 0x1e5644a80168aa7 0x1e5e24d847f1589) (w 0x19323ebc2650ba1 0x52137c26504de 0x1742248c491092e 0xbfc47f449785fe))) (q (q (w 0x123c24980148ba3 0x204658781ac8fe3 0x216a1f2c37507c9 0x26ba40dc18102fe) (w 0x276400b4845943a 0x195e2118656908f 0x15a42b384c91259 0x1ad443686bf0b82)) (q (w 0x279453344c9819e 0x2d7242ec0c51452 0x217642e883d1776 0x2c8419f807d1545) (w 0x24c02a83b880fb 0x26612f80830132 0x10a435e86490505 0x11a45ec486782be))))) (q (q (q (q (w 0x1ddc3b4894310ce 0x164435e867b035e 0x21e63be83710ece 0x91419383210c1d) (w 0x170431b845b018e 0x29fa22dc5910d7e 0x1dcc25c83550c16 0x2ae40048549145e)) (q (w 0x21743b2845b002e 0x250c1d286510bf2 0x106c43c870f08fe 0x178c0d787770ed2) (w 0x19ec35a88390d7e 0x19241b888bb08f6 0x1df43b385910d7a 0x6b43b6445b8716))) (q (q (w 0x178c3bb876908b6 0x164435e867b0d7e 0x1acc425895f0efa 0x116e1b8877d0b22) (w 0x116c2a4c1eb0ef5 0x152222dc7670efa 0x1db40d7894310ce 0x178c35e867b035a)) (q (w 0xdc43b487770d7e 0x1dea2a4c7670b22 0xc843648891051e 0x2ed4311807d1546) (w 0x18dc24e85490e1e 0x1dd40f286870d7e 0x19ec0d7894308b6 0x164435983710d7a)))) (q (q (q (w 0x1f63b487770ece 0x1f43b381af17b1 0x11261bc844880fb 0x2aaa07cc0f9002d) (w 0x52c0a88aaf024a 0x15260d1876688b7 0x1852075c0eb002d 0x5a305c3b10952)) (q (w 0x2fd415a42a7854e 0xcec1a08267048a 0x217601487ee8c2b 0x219e0d280c70489) (w 0x5a18ac315002d 0xabc15641d783ae 0xaf615e8016855b 0x5a160c2c1002d))) (q (q (w 0x3cc00b48339066 0xb0e161801681e7 0x5a162c2c5002d 0xabc07e4835906a) (w 0x37e06f801681fb 0x5a073c0e7002d 0x3ec00b40ef81de 0x7760ee801681f7)) (q (w 0x5a151c2a3002d 0xc3c00b42a5854a 0xc461888016861f 0x5a0efc1df002d) (w 0x79c00b41e383c6 0xc6618c801683cf 0x5a18bc317002d 0x21ac00b48799222))))))))) (q (q (q (q (q (q (q (q (w 0x185e30b801690d7 0x5a059c2af0165 0x22cc00b42f985f2 0x228e45b8016912b) (w 0x5a455c9bd002d 0x26c400b46b98d72 0x22d64da80169167 0x5a3f0c7e1002d)) (q (w 0x286c00b470b8e16 0x233e5738016916f 0x5a473cb3b002d 0x1bac00b489f913e) (w 0x23e654780168dd7 0x5a484ca35002d 0x1c9400b468f8d1e 0x242e1578b4e8e4b))) (q (q (w 0x5a212c425002d 0x1ffc00b452d8a5a 0x226644c80168fff 0x5a41bc837002d) (w 0x133c00b40ff81fe 0x8361068016899f 0x2a220f4c2af03d1 0xea400b42af855e)) (q (w 0x225e44b80168753 0x5a27bc4f7002d 0x2c400b4285850a 0xde01b80168163) (w 0x5a171c2e3002d 0xc2c00b40e381c6 0x8f611e80168617 0x5a004c009002d)))) (q (q (q (w 0x1f2c00b47938f26 0xace15980168f97 0x5a3b1c763002d 0x9cc00b40c98192) (w 0x5e1d9801684e7 0xd8e1b188cd0e6d 0x74218856b1259 0x2dbc15c401f803e)) (q (w 0x1afc2e086b501ae 0x15d436685008767 0x12ac362854f1162 0x151447a4501870a) (w 0x1cde2bc82be8d9b 0xb0a458c2a50af5 0x290a187c2a5061e 0x1d443c248cd8afe))) (q (q (w 0x16a62d48b108ea3 0xb02488cbe70f85 0x5b40ba49138ae6 0x5dc0bc82ca82db) (w 0xa64182884882ef 0x1e46182879082f3 0x12da19ec3250679 0x103404a48498346)) (q (w 0x1fc0b783b10756 0x6cc003800501d2 0x5be18c88f8800f 0x21fa47cc8cf0edd) (w 0xa5c19282c911fa 0x14b403982bd0f3e 0x163435f862103be 0x1c740ca82b31006))))) (q (q (q (q (w 0xbf43b788f901d6 0x51c075871c91f3 0x200a47ec191032a 0xf9c47e88f91632) (w 0xa8c45049218dd6 0x1e1418e83250f3e 0x248414582290a0a 0x77c47c880311fa)) (q (w 0x4d247ec6eb07ce 0xce209ac2b30c2e 0xa2c28283251186 0x49c10f82250f3e) (w 0xf9c47e813500b6 0x23e440181df0dd6 0x2ee209ac7b50ede 0x11fc38b42b391b6))) (q (q (w 0x1a1c4c0844287cf 0x127c2a3837f1096 0x59c01082b886ff 0x2282010c5e9115a) (w 0x1142da4167852e 0x1dcc25c83588887 0x1c1416988f11126 0x169418e87470eca)) (q (w 0x15942ae828f0a8a 0xd545d68235078e 0x4045ae80b9087a 0x20e4324867b0d4a) (w 0x1af435d846908ba 0x7ac03e84990d6a 0x6bc54e8405153e 0x15fc3b3877b1566)))) (q (q (q (w 0x106c21487690eee 0x1bbc24a815f0ee2 0x127e2ca876f161a 0x2e45148bc30879) (w 0x40403480670d16 0x178c32488cd08ea 0x11ec243847f0932 0x2a7403e86bf0d7a)) (q (w 0x2acc2028a9f03d6 0x1da43bb857f0ef6 0x69c2ca876f0836 0x1d9c3b8849f0e1e) (w 0x2dcc4b98764834f 0x2a742518499093a 0x18dc33d8bb50ef6 0x1ddc2c886bf0d7a))) (q (q (w 0x1bbc2ca876f0ed2 0x1c3c3b881ab034e 0x1df45598767093e 0xc9408f8178834f) (w 0x1dec2a48a9c82f3 0xe540f2449f8efa 0x127e24f87708a93 0x566210815908f1)) (q (w 0x14c42cd81e91129 0x101435d86a50aba 0x15443bd80f5153e 0x1df425f872d0a8a) (w 0x14f40f4859a8b2b 0x9f402f82410012 0x12643968975178a 0x12fc27e8b99093e)))))) (q (q (q (q (q (w 0x157202fc5830b2a 0x17c3b841e987f6 0x90417284d080bf 0x10341dd83c90162) (w 0x14e2058c4c30e5a 0x16c4207868d06ae 0x78c12082e51162 0x21b4261877709c6)) (q (w 0xa3c14685310d6a 0x1dc4202855d16fe 0x1aec35287670a8a 0x1dec0d3876d0b22) (w 0x160c3be85050aa2 0x78e02f872d097e 0x78c1aa8b750395 0xa2c20286bd0c92))) (q (q (w 0x2c74368877116fe 0x1aec352877b0ece 0x69c02f85050b22 0x2720e5c5450efa) (w 0x79c03a84e307a2 0x2c4298828b0396 0x15745bf828f051a 0x2c743688771080a)) (q (w 0x1aec35287670a8a 0x153c3bd81a70b22 0x1df402f85050aa2 0x3245e54075897e) (w 0x11940d784550e92 0x69c3b6872d0dde 0x2c63b8877d0ece 0x1d40c881b312cd)))) (q (q (q (w 0x1b443b884050162 0x15142798551163a 0x19ec3bd849f0932 0x164435d86a50d7a) (w 0x69c3b6805f0a0a 0xd2203ac7670efa 0x1dc438789eb0946 0x1da43bb81910366)) (q (w 0xb12058c1a70eda 0x1c3c2cd80eb09b2 0x12dc3c2848505fa 0x164435e867b0ece) (w 0x69c3b6877d0a0a 0xc7402f877b080a 0x1d9c24c8bc50346 0x140a064c771093e))) (q (q (w 0x119403e845504fe 0x69c3778771178a 0x160c25f849f0932 0x32402f85050efa) (w 0x55c3bd407580ea 0x116a064c7670efa 0x72e396878701d2 0x1b8c2ae83e30ebd)) (q (w 0x166c59583570a62 0xe2c17e845d081e 0x50c55a84710e7e 0x12643b487770172) (w 0x1ad443686370b06 0x2fdc38786bb0d4a 0x1db42c886bf0b82 0x50e202877d034e))))) (q (q (q (q (w 0x1be0378129028d 0x78e55b865708b9 0x78a0f3c32510b5 0x1bc386814712e2) (w 0x126405881cb0286 0x192431086370b06 0x2fdc38786bd0cf6 0x1db42c886bf0b82)) (q (w 0x1dec202877d034e 0x1f451c8adc8163 0x2c43778465019e 0x1d406486d10ee2) (w 0x1afc2f1849f0932 0x1db402f85050b22 0x1d943b3877d034e 0xffc5eb833e80eb))) (q (q (w 0x127425181a311c6 0x1af433d86bf0c6e 0x1da43bb807d8b22 0x1df424f81a70eda) (w 0x1dc400487670ef6 0x1d2409584648163 0x13cc27a82db05b2 0x69c058831d178a)) (q (w 0x14142c1849f0932 0x1e1202fc07500be 0xc641624075910a 0x19ec20288488163) (w 0x1df43bd8a9f0d7a 0x13a40e440c98ece 0xb2c16481150236 0xc3434782e90eca)))) (q (q (q (w 0xc7419d807500fa 0x15140d685a50dde 0x1cac25e870f0c52 0x11f42578483090a) (w 0x192433d86a50192 0x1aec31b86210bc6 0x101454f86bf0d7a 0x1ddc3bd8af10efa)) (q (w 0x127c24c84c30ed2 0x1d9c2bf805f0eea 0x127c25181a70eda 0x17e0d386390ee2) (w 0x117203ec03d0eb9 0x3262c38423025a 0x50e472804b10b5 0x1afc35e85e308e5))) (q (q (w 0x11ec55987608393 0x1dec202805f0ece 0x1d7202fc77d0ee2 0x243c16141cb83e2) (w 0x9f605c82c283c7 0x174a13fc4050d01 0xe640228023082a 0x2b0c48384dd13aa)) (q (w 0x1dc423d840513b6 0x57c3b683190b36 0x1dcc28a81a70f1a 0x1b2165c86d00be) (w 0x19442e38bad038a 0x71606181f10b56 0xf8453283370ac5 0xe64436881513c6))))))) (q (q (q (q (q (q (w 0x712172c515080a 0x14544fb82e5019e 0xe64022853310da 0xd8a172c515080a) (w 0x276c17282e981ae 0x1ddc29882cb0ee2 0x1afc2e0878d0ed2 0x19ec32486b510da)) (q (w 0x164435d86a50d7a 0x1dcc28a81a70eda 0x712165c76700be 0x276c2418399008a) (w 0x1dc40e2c40513ee 0x19243b487770992 0x8243b386bd0cf6 0x13342b38bb30046))) (q (q (w 0x1e3416584d310da 0x1db42c886b51072 0x17c3b98515034e 0x7345d980b90162) (w 0xb2c26684d30ace 0x164435a886d1072 0x14540d3878d0eda 0x1dec3be805f0ee6)) (q (w 0x21b45e784dc8047 0x16ec1ff83a480bf 0xb2e1c184348163 0x18ec53f8001003a) (w 0x104c1d286070bf2 0x10d2000c56716ca 0x24a219bc39f07ae 0x215a1a4c4850356)))) (q (q (q (w 0x69c3b68357890a 0x1dec3be80230e1e 0x8e3b3877101ea 0x3d62c7889d1115) (w 0xaca0d3cabb1005 0x74402f8a3b1456 0x20e4436835b0992 0xd2c409405f8d6a)) (q (w 0xd8e0ee82c48697 0x2f0448a83db00bd 0x19242e086b506b6 0x1afc31080db0d7a) (w 0x1acc34382990976 0x10c027843480bf 0x36e0ca8178809f 0xa8c2c0889905b5))) (q (q (w 0xe0e473802282f3 0x8a0edc1db0045 0xbf445943c98a5a 0x806100802287af) (w 0x110a1edc50b0c01 0x10d61cf83990036 0x1c42221c44f0f51 0x43c2d3444f8632)) (q (w 0x10c1a7410f820a 0x17ec087865d174e 0x1e72021cae50be2 0x2f743fa410f929e) (w 0x178c2e08042869f 0xa642c686bf0c42 0x1ee03d80228087 0x116e36d80870db9))))) (q (q (q (q (w 0x8a238c5311239 0x8a401141dd83ba 0xd8e1b180228453 0x8a24fc1d70045) (w 0x80c011407380e6 0x77e0ef80228407 0x15dc15f44af900a 0x37c15382c0899b)) (q (w 0x13ce07587fe89b3 0x13d61ad84071171 0x14b609281290fc9 0xbea29cc0eb00dd) (w 0x2a0c2d242fb854a 0x87e10f80228b2b 0x12da0fec1fd0045 0x3bc1b145b1832e))) (q (q (w 0x15439b845886c7 0x15fc2ddc129029a 0x20e443d45d39006 0x1dfc33a847b0b36) (w 0x20ac5f28405096a 0xb140e6881906b6 0x12640d18023119e 0x20e45c845e98f86)) (q (w 0xe2c49288210c86 0x15e41ad845d06e2 0xafc40c8be5039a 0x20ac09488cf058a) (w 0x17a441584050046 0x174c22f880f0fea 0x8a2e9c8030afe 0x123c0084225844a)))) (q (q (q (w 0xa2440740118926 0x219c1338030891f 0x10431b85c10676 0x2d9c5b48b190d7e) (w 0x99e06383050b1a 0x17a628785191041 0x202c16d81f910d5 0x19640b645fb8546)) (q (w 0x5b611983150106 0x90435780af05f5 0x17ec0fc816d106a 0x109444c81791066) (w 0xd4a057c6e90b02 0xb6c452829503ae 0x8c05781ff00e2 0xa8c0ca819f0d96))) (q (q (w 0x2be0fb85810322 0x75c41b81950e3d 0x3bc3f0416d845e 0x5b4451812305e2) (w 0x2bc1d481a303ee 0x48c06f84f6815f 0x66c057802281bf 0x68c0cd86fc815f)) (q (w 0x28645f886fc82db 0x4e0d1801282f3 0x67e15182bb0045 0x8a0ebc7e10045) (w 0x69438441f783fe 0x127c43c41ff8e52 0x1eaa17dc8950577 0x1eb43d08315953a)))))) (q (q (q (q (q (w 0x15142de855e86a7 0x23041a984990b4a 0xccc19a85310a76 0x1eb418e857f0f56) (w 0x22442a2886e866b 0x12cc24c849d0b4a 0xff4201867b0d4a 0x164454086bd0d76)) (q (w 0x11ec3d38b0f0afe 0x1d621a9ca3d0f56 0xd4c1d4c79f0052 0xbf42cd87ad0f42) (w 0x12a4255801486a7 0x157c2a285a5084b 0xcd42c886bb0d4a 0xccc51e83a90afe))) (q (q (w 0x14c418e83250f56 0x22444f38a78866b 0x157e0d183030352 0xc9c199833506a5) (w 0xc743d081a30642 0x19dc25a4335864a 0x183c44889e70946 0x164436488bf051e)) (q (w 0xc9c587848308fa 0xcd451e87a70642 0x1e840d187ab0f3a 0x27ac4484335864a) (w 0xff420183210cf6 0x164454087850d7a 0xd4e147828d0346 0x14640e4c1c90b11)))) (q (q (q (w 0x178c3d388108807 0x162435e867b0d7e 0x16f63ce87ad0a32 0x8c36a81b309e5) (w 0x1e642cd8531154a 0x22040ea44f38632 0x188c44885f9016e 0xe6402287790e56)) (q (w 0x9ac23e848313b6 0x10142b2828f0aba 0x22442fc81d484d7 0x17e623e84830e56) (w 0x8a2fdc3ab0f15 0x20541ed42238446 0x31c1ec843c8c03 0x67456b43d98172))) (q (q (w 0x1e1415884308c1f 0x1a4c4a284d31582 0xffc53286230c0a 0x1af433d86491072) (w 0xd6c35a886d13ee 0x1afc2e082990142 0x21c42e40a18b22 0xb562b982d48c53)) (q (w 0xe322b9c57f0c15 0x3c3c3438d8846 0x12b629284ac8c17 0x822292c19b15c1) (w 0x3c14242098a2e 0xd1e1a3881c850b 0x13aa010c0d10041 0x8ac0ea40d18afa))))) (q (q (q (q (w 0x8ae136826e83ab 0x2052136c517066d 0x6bc1b4426f8a46 0x7e066801e866f) (w 0xa8c16383d30ed5 0xa5614a8022819b 0x8a0ecc1d90045 0xa4c01143698a36)) (q (w 0x85e10b80228527 0x8a03cc0790045 0x1c4011407780ee 0x86610c802280e3) (w 0x8a0fcc1f90045 0x78401141fb83f6 0x87610e802283c3 0x8a10ac2150045))) (q (q (w 0x23dc19d4023844e 0x73413e422790fe 0xf4e08186c284fb 0x1c6c21381f71195) (w 0xadc15c8297060a 0xb62213c0b9039a 0x7415b44eb8402 0xbc209dc0cb0276)) (q (w 0x2e8228bc07911de 0x1dc04e451b8b0e 0x2f4a291c081052a 0x99c5b386bf003a) (w 0x99e06383050b1a 0xb6231cc1f705e1 0xbc213bc1f904ee 0x1e40398219164e)))) (q (q (q (w 0x12d413483dc8433 0x9a60c789eb1296 0x12d413483fd13dd 0x19fc4f585d90bd6) (w 0x9a60ce81390bc6 0x106c1b380f70879 0xe9e1d38a450fea 0x7a2024c0490115)) (q (w 0xda426f41e98a8e 0x49c17843dd897e 0xbc221ecba3029e 0x1be221ec43d00e6) (w 0xa439846438052 0xbc232bc4410242 0x2a4c353805301ba 0x19660ec821e80a7))) (q (q (w 0x4be0fb812f05b1 0x106c4dd8af7047d 0xc0c5e4423f8b0e 0x1a0629d88de8cbb) (w 0xada0b9c82902e5 0x1b7a14ec0bd053a 0xade3db81b302ae 0x8fa346c3250e31)) (q (w 0x7844aa423f8256 0x1c7a0f0c369097e 0xdac17c468f9612 0x2e44e3868e85f3) (w 0x1a4e0ef82c08d1f 0x26ea1f6c3ed140d 0x145a02ac05100aa 0xa9c34946a78402)))))))) (q (q (q (q (q (q (w 0x9d411246938e16 0x94401142758452 0x902128c2d905be 0x229415482d903f2) (w 0x110424746af8ed6 0x9c012888a8da3 0x87426c82f0804b 0x892013c07300f2)) (q (w 0x9f45b2421d84a2 0x49423b427d9766 0xe3e2b9838f08ca 0x1bd40ce80cf15ad) (w 0x73410f44778f66 0x12a41c7815a8dd7 0x2e220adc3b10842 0x145c178898907da))) (q (q (w 0x5160398079028a 0xe3e1b182730cd9 0x3f615580fd09dd 0xa2c04d83cb0125) (w 0xf2e2a28b5710d2 0x2a74311818512ed 0x68c4a183ff13d6 0x166c414871487db)) (q (w 0x1e12210c47b090a 0x166c17e82b512ba 0x1afc2e0887108f6 0x293400984ef8b12) (w 0x108c25586b68a2f 0xbc402b8b5704be 0x7dc14a85230136 0xfdc0d184ee8137)))) (q (q (q (w 0x145c14a821f0136 0x3c357857f16a6 0x126448c89768137 0x27ac4a18a9d0c46) (w 0xf2c12fc1a307fe 0x1a944a086d500f6 0x1af435d86370cf6 0x1eac2c884050d7e)) (q (w 0x2d4c3d087990f3a 0x11721e5c1930afe 0x103c14a87150132 0x10bc36b81970932) (w 0x10142058a810962 0x26c3d987c10842 0x3c357822f0afe 0x1af433d86b510da))) (q (q (w 0x1c7a04ccb530b12 0xc743cd812f138e 0x1b7c00987d50522 0xa5c44d81328027) (w 0x7dc4e3868f0e3e 0x20340098295043e 0x18dc2e080990f6e 0x76c05c85890d7e)) (q (w 0x1abc10c81470a7a 0x2d4c00783cb0256 0x1c4a04cc51d0afe 0x1e643d5810f10ae) (w 0x22ac44a409b8f42 0x3fc04d812b0792 0x3c28e809903be 0x1a2204cc57f16a6))))) (q (q (q (q (w 0x16840f6845d06e2 0x15d425c83130a36 0x43e095857f0aee 0x4be29e81db09bd) (w 0x13be15584231125 0x148e039807905e1 0x19b612a825b0451 0x148c0a380b90a2e)) (q (w 0x4ac357857f09de 0x180228bcb53001e 0xdf417b81d1016e 0x24142058b9114ca) (w 0x23ec49283db0342 0x1ecc3e087b90dae 0x1abc0978a4d0a2e 0x20e4436800f0256))) (q (q (w 0x1af433d86490d6a 0x24a0e8cb530b12 0x8c12c83eb00ae 0x24e03d82950452) (w 0x4c1ad840913b9 0x1edc40688050dbe 0x1af432481d10fd2 0x24c0978b530b12)) (q (w 0x4e007812b0d5e 0x1b540dec1bd04bd 0x18dc33d86a50366 0x1afc35e86bb0136) (w 0x1eac3d285910796 0x2d4c3d087990f3a 0x7460c9857f161e 0x2d4c08780990025)))) (q (q (q (w 0x4e0e88193161e 0x234c26284cb0f61 0x158c25e83270642 0x15144bb863b0aba) (w 0x128c12f86230c0e 0x19ec35284690906 0x2a7431b88390c92 0x1ad435e86bb1502)) (q (w 0x164420281a30d7e 0x201c3dd881f0fda 0x15fc5878b530026 0x2cd2009c4410326) (w 0x29340db88710636 0x25a04cc53d0322 0x12ac1f982d50772 0x56c18e800b1142))) (q (q (w 0xbf42cc82f10f0a 0x6cc10f826103ee 0x8cc5a98099052a 0x76c29e81450322) (w 0xf44007812b0d5e 0x1f042108b868017 0x2d4c005800f0f66 0x1abc29e8191045e)) (q (w 0x270a005c00f0256 0x1b7c13087d5042e 0x11b438f81b30636 0x2c3f487b7101a) (w 0x13bc271835507a2 0x1abc28e853d03b6 0x43c0c8800f0256 0x2e5a985890d6a)))))) (q (q (q (q (q (w 0x56e12881d90c71 0xa542cd8a4d0e95 0x13bc0ad822904a6 0x3c357866d0afe) (w 0x56e5a9810f0256 0x2c6403282b104dd 0x8a436f828b1366 0x2ab438f81cd0366)) (q (w 0xf6c174846d1722 0x2034402835b0976 0x4bc0ad87e90f6e 0x20e434386490016) (w 0x1acc35e85c110da 0x43c2c486bf0d6a 0x3c09586af16a6 0x1b82005c1450322))) (q (q (w 0x121439181b3037a 0x2a0431b867b0d4a 0x101435f86bd0d76 0x1eec40f87ed0b22) (w 0x4c0c8800b100e 0x2d4c2bf819303a2 0x8640a7400b961e 0x91457981328027)) (q (w 0x14dc3f7810f8346 0x2e40748711083a 0x148c17881510032 0x130c00981270246) (w 0x1afc2e086370a3a 0x2d4c2c886b510da 0x256431587108027 0x148c52680dd1502)))) (q (q (q (w 0x1abc0a7814b0126 0x164435e867b001e 0xa2c3cd40938346 0xd407482290e22) (w 0x48c29182f102a2 0x4c0d18093024e 0x59a009c58116a6 0x1c440998b09063a)) (q (w 0x2640a681b30172 0xa2400786af0432 0x200201ac58108c2 0x116c526894112b2) (w 0x1fcc55387e68127 0x48e0d987110a6e 0x18dc01a81010126 0x1ad443686bf0b82))) (q (q (w 0x1aec35286bd0cf6 0x64414487c70b22 0x118400982050a3a 0xd61448b530f8e) (w 0x26403d82950451 0xf4300409383b6 0x3743f3867d114e 0x6dc295895901d2)) (q (w 0x109a04cc0b9149a 0x6cc11487110a6e 0x11840a68099052a 0x20e443686bf0b82) (w 0x1a9435e867b0d6a 0xa243e385910d76 0x200418e87448133 0x2934155895905ba))))) (q (q (q (w 0x26403d852308b6 0x24c2d784bb143e 0x18dc2c0800f0d5e 0x19ec35986870d7e) (w 0xa243e385910d7a 0x6f43f340938322 0x293429589591002 0x19ec35f863708b6)) (q (w 0x164435d86a50d7a 0x2c3c04981010246 0x21b435f85c10b02 0xa243e385910d6a) (w 0xea400980350322 0xa243e3820508c2 0x1e8a005cb530016 0x13cc0ef847b002e))) (w 0x26c352831901fe 0x1e9454886b50d76 0x2d4c3d0879d0f56 0x27))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2182519099985780750199647407412955086118950255236661919796),(1,207993875794555023565875363844),(3,8117274541696071303301),(4,127008962437172),(5,8486457121148156428341),(7,163),(8,121510330744967),(9,69521056867067683337060404),(10,14631420108),(15,102770058244427991996243973),(16,126032730542822310992363525),(17,127555161342088),(18,1387146622072692741),(19,128103373414452),(20,14295179351),(22,71335183677961896652873934),(24,51177427936563469212387987540404125700),(27,8449626719135353315380),(28,69823804956922690296709282),(33,2454424132036148072999772351569924),(35,10551960982613844508679),(36,9961593105865477586959),(38,66527433515093),(39,12101609103439419465735),(41,65289927183388373817696406),(42,9076770979996406718599),(43,13825794191),(44,9076798001589943164999),(47,933438225492970897111949680665),(48,609136323133350497794323972231),(55,7932820611758059298951),(56,9731907719),(57,10268778631),(58,96718530149646271223537696),(59,9731907717),(60,10268778629),(61,10268844169),(62,102763675765575525170003988),(67,712789),(70,71938096854073946101915783),(74,62871743399174749788635270),(77,7822239228155059306550),(80,1349347548625863845336665160035125497078128672),(81,3468280650071422443539),(83,124824616366432827151122451),(85,8191345281055679750291),(86,129756667945148),(87,100609676443681),(88,479164097754709434170648748361524084736025),(89,100067571884085),(90,3468379734762661847065),(91,15089819494550180372486),(95,15089819494548301324294),(100,999917328065290387),(102,100616857894964),(104,8560329705974331129990),(108,4464621008331410161681),(109,391848905400557597),(111,100615582801972),(113,86321663098932),(115,117107988783156),(117,86321931657268),(119,84122639835188),(121,117108257234996),(122,4464580470439084851220),(124,117108525670452),(125,117107988668468),(126,4381527898809696953380541612195893),(127,90170490822708),(135,435612607086821987808009876173335455498244),(139,131407076188334),(140,933433086857085603257308643353),(144,127003794268213),(151,127558718603437),(152,819738705199677573),(153,1441187619047645213),(154,1031441972680376372),(157,93097618525725993520513029),(161,1396149973036736519),(162,8486470648442398122121),(171,4464621029774571528209),(172,8191345281056015605917),(180,13023838211936069525533),(182,10201079841),(183,97867072217140),(185,66497340275411717165580428),(187,1396146124410331163),(188,85772108046369),(192,106389936706580898820784191),(201,107),(204,4169432572404678443025),(207,118209782014004),(211,12618536782715201241110),(212,15089914069593136472110),(214,106395802780203537243062297),(221,1004369244941197344),(223,29233155004771096109321829946189740869758008614918),(224,7969961830873688367239),(225,1044962122512392367),(226,17678402926233532644006181446561602997205967660800647039721476),(227,117661972496408),(228,36573917221513852225077273),(229,8052958443916356020440079561826310),(231,906265804603555089398026919989),(233,1315079681447600132),(234,93098061459272189174308917),(235,100615247142964),(236,11611185285),(237,15369347237),(238,11074052148),(239,15369281588),(240,127008962683013),(241,841856052795360005665344487476),(242,36573843430019113010192416),(243,1396151622304178198),(244,13577312604388730921039),(245,4464621025928092852249),(247,202317321011297),(248,14647097636781151133702),(250,7261830580099695241453638686982150),(251,12282290311),(252,12282355879),(253,11745419399),(254,15503581351),(255,702645112807104545),(256,15503646887),(257,15503515783),(258,126458199482470),(259,14363033720),(260,544994935318478933),(261,279807698323392388059114111008),(262,959370086669557812),(263,972895731106439318),(264,1035932929870848134),(265,10883889788148015767558),(266,15637733541),(269,53175367506875337320618076055888175129),(270,9076843019995104592008),(271,96768164659336),(272,11806425167262682374161),(273,1044931881714614408),(274,127554490237064),(275,53171574265421914771153822686472511510),(276,127555161325704),(277,34155991763765506909462560),(278,32038895677780574146494492),(280,69952773377026010453851045877095014422),(282,262471399174598936929398964252),(283,20106865610995303219308230485129560089),(285,93702598165046502294183942),(286,1031448572636536884),(287,69521204589672050697101465),(288,102266259734690),(290,96725429056282854917668884),(292,544995482657988640),(293,6287809439765410196378455652925462),(295,4464580470437675474951),(302,8560329705974398378119),(303,3925366757249636857630997297449370161517174837),(307,299613528476544795043363528729),(308,10323037385190202501307625255460892047198172397588),(309,275400256717373273896381020997327339772128688840646709),(310,99136381775375726948155400),(313,103364361871412),(314,8560325178182092259462),(315,100617193644182),(316,12819292332),(318,59157542297213253719817075383983554612),(319,34156065532741149415456796),(321,54500498020119176883578443709530259484),(322,70126147164364874680680500),(324,14362288224),(329,11879702673),(330,11879686289),(334,1387137824704372755),(336,28317776302989068743542761984296848569026373394436),(337,12282388532),(338,12550823988),(339,12013690932),(342,837769598262722613),(343,5756068781163868618805),(345,56494340006366492162824743079242678276),(347,398664148633561006952046919735),(349,103366375350324),(350,103366039732276),(351,103366039601204),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(357,54504960192324662075706155036718465030),(360,29319661219447290957545510),(362,8191322751510859112615),(364,104465886920854),(368,29319845686869884097708052),(369,959348643239198744),(370,20942667486113754746586112486086255622767871789880041745227780),(371,1396149423549374486),(372,12545173134338767101957),(374,15237452002731642806327),(375,124826092151012864009969687),(376,9798992004),(378,28412966809682178847457300),(379,15053034108739421585474),(380,8449577176787116400692),(381,824254400931577908),(388,7221384604042931439805398318759940),(389,1031441424602669108),(391,842263300809064500),(392,12685107252),(393,124807321936022),(394,6715159831717811240992),(395,12684992564),(396,12684861492),(408,8781690635959162945719),(410,7822239208911726452799),(411,29318849481633906582274068),(414,11806208974138932330528),(417,36573843348944971653914646),(418,4464580474287509905446),(419,252565763055637102942576877574),(420,34155733455306929922613268),(421,1603406818850963541),(422,1697904891965546503),(423,954848890963370077),(424,9076870067981147463751),(425,164715443085367617088072209713866545266737),(427,36574175475930884158791709),(428,881519697280694527872081698848),(433,103364361756724),(436,15638257893),(438,116561924366468),(439,111225344837124888237309997),(441,436896997912608790),(445,423386195876323335),(447,124825760307802113252712527),(448,3837386685925652897799),(449,125906363514932),(451,1026938370905677910),(452,1261060126694121492),(454,8486502191234995904659),(455,846760851578290228),(456,10330559516384881221654),(466,15053020595190753755202),(467,7933023275939307389012),(468,117659958976566),(470,15237452008780970213426),(471,932334193106534532),(473,1697903792789823493),(474,824242854582845526),(475,262472305979671133941301526556),(478,36573843402988166981034006),(479,262471399174598938578800623644),(480,4021795576570601553969),(482,484580867950477526198262923972349360717860),(484,125906699345972),(486,972894631594926228),(489,1787965337627713545),(491,124805576106036),(492,64383048454839240499601429),(493,1603340847884836949),(494,129757876101284),(498,124825649622829122424791054),(499,2150175606465101724096830399414301),(501,7637744768020833730696),(502,479170744198964121722191487766314818641943),(504,571996610391591629346705784967),(506,16040190086),(511,1585320400853245984),(513,36574175484938083413540889),(517,1585329197751697425),(520,125358687854692),(523,3568500366793346693032449944603238202729480198),(527,279807698175895012607363776544),(528,71333043553837244421414976),(530,14967038156),(538,1012734087889932557149410598930),(541,1040450275608510671),(542,7969817686545534173316),(543,544994935452770372),(545,64987548226606215304986790),(547,8191345273908451582099),(548,124832438029156795909070902),(551,963886881173831708),(552,14966907031),(553,9076798001594171441305),(554,999917878962077846),(561,117655865032768),(568,586817734834426487486341054496),(569,129667624807785148856156185),(570,62644859323837023775130256414750220296),(571,524932520302727085995434893365),(583,1753184),(584,14832746653),(587,2150187977402386592745276683116550),(591,11611185204),(594,4464494904795078238233),(595,66526762237984),(598,4095636594410358423596),(599,90716420964404),(608,15436906723),(612,13909299949570896601113),(614,124807187431476),(615,10537295924),(616,4021840609816753848364),(620,90170222338100),(622,15385052987366524493860),(629,127006345191574),(631,124259243843731),(632,34155733486830477845692441),(634,30528956027997583424258065),(635,100615381483572),(636,72241841117653475872096406),(640,1044962121573064887),(649,206716307120229),(653,968374537145335961),(655,14499438108649850052614),(656,4464404830053214715926),(657,10268852361),(658,1441187618577842201),(659,702645112807268373),(660,79172890468361),(662,968358042658701432),(663,1860039978256965687),(667,102770058298488782395449373),(668,64985666469539169065558068),(671,3579082729298288107545),(673,130307430383788),(676,299612925378766113375397347337),(677,1648379043718479918),(678,1648378493358686254),(681,1261043633482833928),(683,131407076245678),(687,3925084980185476497829640486519349896972509230),(688,62870636581019528467644549),(694,122609976574072),(695,500950147445493358875770884430019321954352),(696,116011228913830),(697,126458535805143),(714,9076834034238541512838),(719,252559717614778690169397649412),(721,40878446671573576783647447302364651670),(723,1751936540138848260),(724,64078381646850311158177814),(725,1769950938648330244),(726,1787965337157812228),(728,1585320401323032605),(729,1823994134176776196),(730,1842008532686258180),(731,126034501659974905484714052),(732,15384967400829044949012),(733,609131789255612997773428842548),(734,7822239204513948287001),(735,1932097572764778528),(736,3547445),(737,69823436044574058253271172),(740,3350793),(742,3318031),(743,3350799),(744,19647332230744382502076436),(745,56825158892181096273461300),(746,8523368657784918974599),(747,13577312605488040910865),(750,3449113),(752,3514649),(753,3547417),(754,3318043),(755,153933775577095),(756,15435964521),(757,3383583),(758,3514655),(759,3547423),(761,2400521),(762,419245490345942248130726443783865516589060),(764,3434459056914608013030551566887000691502858284),(765,7563885732482891530380),(767,3252519),(769,1261029338288168967),(770,33853944744784538091667500),(772,1783483730447679532),(773,8523395679932774555780),(774,1819512527466643500),(775,4464580493528963162132),(776,544991085618315332),(778,3568538477255042852988783921808678113652244500),(779,100616321007668),(781,1396220891536728086),(784,3547447),(785,14942340130748496445506),(786,14363033664),(788,8121049175),(795,3547457),(796,100616522317956),(798,3252551),(799,3318087),(801,684613669652955160),(802,3449161),(803,3481929),(804,3514697),(806,279807698175894996663237214240),(807,3318109),(808,14610298737421724516418),(809,8560320698774942154901),(810,8560329707622524969126),(811,684613670659612725),(812,792728653314195589),(813,1585320401322909713),(814,11806425149670294986797),(815,8121090135),(816,14362214485),(819,7822243730107432730708),(824,61146779990769587196135816146075369516),(829,3514721),(832,8449599690388616265885),(833,117108525670534),(834,3468280650073100206105),(835,3383655),(837,10330469431197724491796),(838,2398346975800010735636),(839,762617311110127778000227704882),(840,3285357),(841,972894627433701428),(842,8275522730912955120269691816804418),(843,54502384289167401302780821472820084764),(845,122406174444903459155132420),(849,100065759912069),(850,3481969),(851,8523364136589280223366),(853,12101573075742046683204),(854,1062966621726064797),(855,100616857993366),(856,80273342496864),(860,7969795168547397214260),(864,421967749342159459622661977496996930535428),(865,1787965337627672585),(866,1044962122311327951),(867,7932987261437885997188),(868,4464580475937112850464),(870,999899734134243439),(871,119860593524856),(872,786519),(873,120411020517526),(876,824242854582845560),(881,4464621008333423632416),(885,96768164429861),(886,917591),(888,65289927318511755197464628),(891,1261025489527685125),(898,118209782145156),(914,100616455241780),(917,123314344747336099095494722),(919,14942159953224739758086),(921,8412674667697017168020),(922,15385052987366054330388),(924,51509653805871586026788609554301108228),(925,3468379745757778149401),(926,11363577191111498047513),(927,4464580473187998277652),(928,555406626740450912682315862942615488167965),(929,8523368657785120546951),(934,16040730828),(935,8486470664936548933766),(936,71334740469648287389433888),(937,574474002144125907123796541602),(938,1396149423549374502),(939,105016045478050),(941,963836847690784832),(943,3568273057008844520987282489614878585668354080),(945,959370085729984564),(949,824256599887724694),(956,13577312604388730724423),(960,508960090045816887),(961,84566139616379047476568660838226878578345867871453200),(962,4464580475937247166496),(964,9076770979996205965335),(967,479135186863249520483660576843055971434524),(968,66801047699485813583093813),(969,968374536339898420),(970,14295474228),(971,3579078225696647258134),(973,36573843258872980180303901),(980,855784546461073558),(991,1639370194458222636),(995,117655865196608),(997,968391031027638324),(999,111225344864159682825822285),(1000,1396151622304178201),(1003,32040297616814429253722118),(1004,1783483730917580844),(1005,4464580475937112907805),(1006,34155954870293305093259286),(1010,80273342496888),(1016,14832804046),(1032,12987768894067814604825),(1037,479169082663947104936486371586224104579105),(1042,11806335077677747380245),(1044,103915527094429),(1046,1441187618913443869),(1047,1540287703718486098),(1048,8707822535486598520885),(1052,3416421),(1053,279807698323500494243930701892),(1054,4464580457792821952520),(1055,3925366735148544090211014647609288722236047389),(1056,436896997308571656),(1057,1540284404713701401),(1058,7464694291124163338986240199745558),(1059,103366039478324),(1061,3383639),(1062,3383607),(1063,1265545583842869270),(1064,18740379584583234373206036),(1065,544983388030165045),(1066,3579082729298825060374),(1068,1540282755446104086),(1069,1396149973036736534),(1071,84629271732816998652125189),(1072,13208364209916567396422),(1073,19647332235247982129479712),(1074,13540387581146570522690),(1078,3416405),(1081,31435871776159289401966624),(1082,34155881083312062117453853),(1083,34155733486830477845463057),(1084,103366375276596),(1086,11806353092076257017881),(1089,2398346975799809384470),(1091,262463238002884740209696759812),(1092,544965795038658580),(1094,7464798300755154578202039956144160),(1095,4169428084752130506777),(1096,262470492037476332793191841836),(1097,124258908299442),(1098,103915527094324),(1099,117110606028852),(1103,990910129816936500),(1104,104465887019158),(1106,105015642783906),(1108,4464580493529634537527),(1109,1107986125392363572),(1110,3416373),(1111,18135842874288826065534996),(1112,1108009767241474100),(1113,124807187562548),(1114,124805576818740),(1115,131404324462644),(1116,29319845709414273399390228),(1117,1477237858623922246),(1118,83569393795105),(1122,4464580475937247068192),(1123,4685801187413691855380198744055958),(1124,116010759012502),(1125,100617260679318),(1126,999917329072046230),(1128,36573843402994766131363865),(1129,812187197062890234389511913540),(1130,1787965337627713540),(1131,36558131129543863999969552929543888904),(1132,31435650401713008331194376),(1133,32039670540121858879045636),(1134,31435650392705808942235656),(1136,1044961022799618212),(1140,9076816018191838306487),(1141,8523368657784918950023),(1142,32039855016569794759639046),(1143,118209782268051),(1144,8449599695888791535749),(1145,1751958533525987372),(1146,1071978769387192482),(1149,125350030385216),(1151,19647332235247982129446932),(1152,1585329197751697440),(1153,1261090910939324424),(1155,1531279404817883218),(1156,1031424930250530868),(1157,684599925623136277),(1158,1026920776303419446),(1160,860224),(1161,135800693096500),(1163,12101573076292473503812),(1165,1842028325774876678),(1167,279807093712985204193264795680),(1169,34155881083315910609518624),(1170,12101573074642400837702),(1171,12819284141),(1173,32644834507279763107266628),(1176,515045322516465967765447049350),(1178,4169256928720676110353),(1179,29319845686869884097691656),(1180,1044961022799356068),(1181,85768416796697),(1182,3579051193653321211912),(1184,911230258850786999469848666129),(1185,193520556695584),(1186,14905446628856175190060),(1187,1396146124410372121),(1189,19647332181193240051105812),(1190,1396151622304055321),(1196,1585320400987488321),(1197,29319919505397767626555414),(1200,1108009767442768019),(1201,62266173671216612128178312),(1205,7600851279873414643848),(1206,1396151622304178214),(1207,29319661241973536102719517),(1209,999917329071923353),(1211,1000352269977598010409617891360),(1212,96718234826099057001496593),(1214,19647258394216945212899348),(1216,13208364209916567248966),(1218,111225344855152482161532973),(1219,69823804902881143901438114),(1222,968374535333118072),(1223,74356280534697629862477956),(1224,108211478923908868997890135),(1228,1108011967472877746),(1231,1031448573777649828),(1233,1026937271394050132),(1235,100616454529047),(1236,61149335581807287542366553345771536450),(1237,9076843046387410083975),(1238,2150158270771006118245676999884844),(1250,135254829293631),(1256,7858853467283299737653),(1257,4464580474287509880857),(1258,12987016787981905698841),(1261,12101573076292473487368),(1266,14647012062339038109700),(1269,1585320401255964704),(1274,1396149973036507155),(1275,1531277205727518788),(1276,1261054627055607827),(1279,29319587351400703724855321),(1280,32038784983802034472189980),(1281,107598567378292548068548676),(1283,126457663250599),(1284,12987016787981436035104),(1287,1603343596529541197),(1288,1396149973036711961),(1289,15975303740284452683798),(1290,130856783634622),(1291,19647332235236435579551764),(1299,13134550210374026240036),(1300,17614157431096058850378155918396276740),(1302,14228062295),(1303,990910129817288852),(1305,12101532540045589946385),(1310,100063679160374),(1311,15301812329),(1314,121509860581496),(1315,31435023095294520595759112),(1320,609133602681357536392912240786),(1322,9076798001593969721415),(1324,29319919473846178935898120),(1325,9076798002144061571207),(1326,4169401060404111065105),(1327,69823657410009289765077124),(1330,106397573658627413702639648),(1333,1396151622304153625),(1334,130307430326404),(1336,11437445232199360462895),(1338,28317776302989068642130713966038496449290116964356),(1339,1477290086164463684),(1340,1585320400517718048),(1343,881501563393400308432514744324),(1344,4464580493531446640672),(1346,119859250946199),(1347,61146779975913701523868611845883478020),(1352,25233924199),(1356,3468379734762796032020),(1357,1000352269977598010409147957277),(1358,544997683829129248),(1359,25233924209),(1362,111225344855152483302383633),(1363,4169428084752130506774),(1366,1612350795918622799),(1368,125908846870701),(1374,13577600837514064396392),(1375,12101573076290526978065),(1377,1531279404817883156),(1379,1697919188435918913),(1380,12617964804669589348377),(1382,13577312602188096593959),(1383,544969643463712790),(1384,1108012517295800498),(1385,1387141674270367764),(1386,990910679573217413),(1389,1261037034668236822),(1390,10330613566177009647636),(1391,43525757233664430963171390),(1393,66528037576771),(1396,11363577191111095369757),(1397,2302073),(1399,129756667805853),(1402,544971292731154457),(1403,9076770979996205965462),(1404,1396149973036736537),(1406,130307430326444),(1407,1441205211435032624),(1410,279808000370424893023302664236),(1414,118211795460249),(1415,67),(1416,544953148775776264),(1417,1441187618913443865),(1420,544971293066657824),(1422,13577312605488242237457),(1423,9076798003793396162695),(1424,11806353092076257116189),(1426,9076798003793396162710),(1431,7932955736241568268438),(1436,1585320401457225760),(1441,1040435979809603750),(1443,977398225181523992),(1444,103908144218140),(1445,14905446628856040955950),(1448,707149264137011320),(1449,15436030057),(1451,16040902799),(1452,30830043577577798159613956),(1454,4464580457792821968916),(1455,15089945617330784911409),(1456,11806425149670160703520),(1458,13134550210374361849892),(1459,544953148775759880),(1460,544953148775776276),(1465,435580207154399965940830382033066233430045),(1471,13577312605488242499632),(1473,121510330744952),(1478,74357498236005668642668679),(1483,12987016787980898795549),(1484,9076870068535266394247),(1494,1477237858758156356),(1497,1531279404348096532),(1498,1585320400316006429),(1499,8154005873315648503840),(1503,1076464776828543126),(1506,130857387671742),(1507,15089828501747556081668),(1510,13577312605488242360365),(1514,111225344864159682288812109),(1519,544759509646401568347849367685),(1522,15301804137),(1529,1031444175731146949),(1531,11363577191111229612061),(1532,36573843402994766265679897),(1535,1000352269977598010409483690016),(1539,107605761608481291773386757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720204 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac45582fb0199 0x1ae421e40178afe 0x3bc31c40358546 0x24e06f84f70e4a) (w 0x50417881dd0581 0x37c01a8093024e 0x4c151801708c2 0x1bca005c00f0016)) (q (w 0x4e3d087ab0b7a 0x5e2ba820f0625 0x221c01ac5b312ed 0x250c4f589a88127) (w 0x1c1c20283ff04be 0x18dc0d18b0f0722 0x1af433d86bf0bc6 0x2662c886bb0d4a))) (q (q (w 0x11ec38d80b917bd 0x16a40f5826716ba 0x2643e286f90fe6 0x6b438040cd8346) (w 0x33206fc7d30fda 0x6741a140cd96a6 0x276a074c7b30dea 0x1c041ad83db05ca)) (q (w 0x178c58783910e0e 0x192435a88390d7e 0x1aec35286bd0cf6 0x8d2091cb530b22) (w 0x12ec4a1849d06b2 0x1fcc54e81eb04ce 0x48c3e286f90fda 0x1ad435e88390cf6)))) (q (q (q (w 0x3a42c881a3019a 0x2d72066c01916a6 0x1edc37e890b02da 0x1c1409680cd0fd2) (w 0x15cc2c08b530202 0xfb438340cd88ca 0x2c3c04c8811024f 0x19ec35f85e30c6e)) (q (w 0x4b626185910d7a 0x11520a0c3711175 0x250c24c849d0d2e 0x1fcc1338a9d13aa) (w 0x19ec32487c50df2 0x52e0d185910d7a 0x1bfc09382e90245 0x21b435f85c10c6e))) (q (q (w 0x164435e867b0d6a 0x204458781a316a6 0x1afc2f1814b025a 0x2d4c2c886bd0cf6) (w 0x4b60d686f4824f 0x178c09387af0f66 0x164435e867b0d7e 0x7c049412796a6)) (q (w 0x2d7441e82450212 0x242c0b6814b93f2 0x1fa43db880d0dfa 0x170443681270f9a) (w 0x1afc35a86370bc6 0x11945a980cd0b22 0x242c0a540cd8b02 0x1fa43db880d0dfa))))) (q (q (q (q (w 0x160423281270f9a 0x1afc2e085e30c6e 0x2d4c2c886b510da 0x2d4c0918098824f) (w 0xbdc4c287d88133 0x1b0c2d985b512ee 0x10144a18067017a 0x2c445ae8a9d13aa)) (q (w 0x2643e286f90fe6 0x19ec35f863701d2 0x164435d86a50d7a 0x242c5ae409996a6) (w 0x6404c87e90dfa 0x64409381010e0a 0x16045a98193019a 0x1f9a04cc00b0026))) (q (q (w 0x197a066c7c9035a 0x1ff406640e9911e 0x100c3f340e981d2 0xa0a091c8010f92) (w 0x275413383790936 0x197c587837f153a 0x19243598123010e 0x6bc2c886bd0cf6)) (q (w 0x1f1c0e3820503de 0x1aec35280990512 0x2660058b530b22 0xbc2091c3170575) (w 0x7dc42382bf0152 0x9e416d81f9112a 0x26415181230d5e 0x3c00580130b02)))) (q (q (q (w 0x2663ad87b28017 0xe92054cb5f0749 0x22a44f589430352 0x188414c8b0f14e2) (w 0x1af433d83ff0d7e 0xfb40f341278b1e 0x18dc5878127103e 0x1af433d86bf0c42)) (q (w 0x1aec35281ef0b1e 0x712093cb530b1e 0x68c093414b8856 0x8d427488ba824f) (w 0x6a417b849d0aba 0x250c54e8a81060a 0x2c3c4b681a31152 0x1a9435e867b0c92))) (q (q (w 0x188414c8a710d76 0x546202858f0d7e 0x7bc09387ed0fe6 0x2d4c2c786bb0d4a) (w 0x30c2158434824f 0x23b400e89da82b7 0x46c08a81678b6a 0x56c39f88890496)) (q (w 0x27ac4a184850e56 0x188414c8b0f1502 0x1af433d86490d7e 0xe920dbc4050b1e) (w 0x120c0ad8bcd0a8e 0xca40c086c108fa 0x19243108b0f02fa 0x1aec35286bd0cf6)))))) (q (q (q (q (q (w 0x2b4c06183b3080a 0x5f62c786bf0b82 0x1cac0c0c54707c9 0x5ec0bf80b70962) (w 0x2b4c0be885b0286 0x170431086b3161e 0x163c35e867b0d7e 0x91c1b740b7880a)) (q (w 0xca4195822c82fb 0x11f40b3872a837b 0x59c0ad85b882cf 0x11f40c0872b11da) (w 0x5ec0bf81150962 0x5f40de885b0286 0x2c3c0db8197016e 0x1afc31086b30d6a))) (q (q (w 0x1a9435e867b0c92 0x1f04202858f0d76 0x7bc09387b30f76 0x2c2c786bb0d4a) (w 0x188440d40b796a6 0x163c35e867b0d7e 0x9fc1cf41279502 0x10cc218801d0826)) (q (w 0x2c3c06b80251112 0x1ad443686bf0b82 0x56e2c786bd0c92 0x9b42c983c1073d) (w 0xbbc19c83db06b6 0x25dc5a5806d03aa 0x16cc2e285f10c12 0x197408a85a70b5a)))) (q (q (q (w 0xc940ab81f310b6 0x18dc3598b0f12da 0x1af432486b51072 0x2ba40ad862114e2) (w 0xa642c786bf0b82 0x1fa440387b7101a 0x2d4c09b80b71012 0x77c28e41678016)) (q (w 0x10b2011c21f0046 0x15ac18688ed090a 0xb3c1648755022a 0xf4039802303da) (w 0xd8c139862705e2 0x1d414582fd0c46 0xc941ff89eb1286 0x2c3c0d18aff1152))) (q (q (w 0x21b435f86210c6e 0x7bc35e867b0d6a 0x2d4c2c886bb0d4a 0x22442438a0082f7) (w 0x1ec01181ed0eaa 0xa3414884690db6 0x2a7425b828b051e 0x68c57f88a91286)) (q (w 0x1afc3108637161e 0x1a940f786bd0cf6 0x10145a985910d76 0x2c0b3817b0fe6) (w 0x77c1ed87b882f7 0x1c542cd80ff0a62 0x5fe23d84851692 0x2d2438a8539071d))))) (q (q (q (q (w 0x102c0c881970dae 0x20e4202817f1502 0x162435e867b0d6a 0x2645a987c10f76) (w 0x59c5a9817b0f66 0x9f425782bc82f7 0xb2414b85690ad6 0xbf4145802303da)) (q (w 0x188431b8785067e 0x1ad441c886d0d7e 0x1ac2011cb530b12 0xc64267806f06c6) (w 0x6440ca871f01d6 0xc9436887f70046 0x20340ab86df00f6 0x5ec3f487b716a6))) (q (q (w 0xd2011c00b02ce 0x17d2037cb0f13ea 0x129439e805f02b6 0x1bf44858ae914e2) (w 0x1fa440387b7101a 0x18842e080b71012 0x2d4c2c782990d7e 0x29da02fc0230016)) (q (w 0x40408a845511da 0x28043aa82e703e6 0x22a44a180df051e 0x178c310863715fe) (w 0x126437186490d7e 0x12dc2428a9d08d2 0x164435e867b080a 0x1a940f7805f08ca)))) (q (q (q (w 0x2c01185910d76 0x3a43fd405f96a6 0x1afc2f1805f0df6 0x8c2c886bd0cf6) (w 0x8c0b68b53009a 0x17c0d6870680bf 0x19ec35f85e3161e 0x1aec35281ef0d7a)) (q (w 0x17e5a980230b22 0x2c3c192810b044d 0x1a940f781af016f 0x164435f86370d76) (w 0xc9411b40df96a6 0x3a60d78b0f15fe 0x134444883df10c1 0x15142ae8bcd078e))) (q (q (w 0xc7418f83230b4a 0x59e2348499161e 0x17c37c80e90fe5 0x1aec31b86a503de) (w 0x2c5a985910d7e 0x72437a405f8046 0x2d4c02f87bd0f66 0x2da02fc023161e)) (q (w 0x18dc3db86fd1012 0x5b45a985890d7e 0x2c011805f0f6e 0x8e06686fa8017) (w 0x17e0d780af0de5 0x12c2066c46b0759 0x66c05b40e9824e 0x49e35f8637016f))))))) (q (q (q (q (q (q (w 0x28520bdc1ef0359 0x6c07a417f8a8a 0x6e01289db003a 0x2f32012c4850b61) (w 0xff453c40f58a8a 0x157c0548340837b 0x188c4bb83270642 0x1afc31b8a09037a)) (q (w 0x1af433d89eb161e 0x71e3e886fc838b 0x1cfc18f828f14e9 0xa643108bf911a2) (w 0x178c0d7885f0dc6 0x726286858b0d7e 0x1ff40e8c1a30389 0x2004026858d03ab))) (q (q (w 0x2c6419a835283cf 0x2252107cb0f0f0a 0x1c1416d884703f2 0xa8c091876b04f2) (w 0x2dc37e42178afe 0x1c1a113c8090433 0xd84501422d816e 0xd542bb81e2846f)) (q (w 0x78e29884e509be 0x87a125c12505e1 0x183a128c2d70eae 0x1afc31089d30542) (w 0x822129c2990b12 0xba44ed82e504d6 0x21b4324867b0d4a 0x1ad435e86bb0b82)))) (q (q (q (w 0x1e8c4868a9f0d7e 0x1e9c3cc87ab0f42 0x7140db4209961e 0x163435a88390696) (w 0x20e41a581d0838b 0x29a12cc58d0d6a 0x16ac0618415022a 0x684022806d0b8e)) (q (w 0x101430889db02ee 0x96447d87b902b6 0x18843598299038a 0xd2c35e86490d7e) (w 0x1162c686b51072 0x1f0440b81a30141 0x1ad441c834b008a 0x2b0c3dc40458b1a))) (q (q (w 0x28606a8537090a 0x2b3403683fb0595 0x169c5ac86410b8a 0x13c42d81150b6a) (w 0xba44b6832502ae 0x1edc402880d009f 0x21b40508044814f 0x163435f85c10d6a)) (q (w 0x29c2828369008b 0xda4282844109ce 0x21b435f85c10c42 0x1a9435e86490d6a) (w 0xda4104858d0d76 0x2a7a050cb0f0a0a 0x1e643d587a103a2 0x7bc0e840a78f4e))))) (q (q (q (q (w 0x30e2c686bb0d4a 0x13f427f838b07e9 0x1ec4b1405780ae 0x65c0d087150dae) (w 0x1a940f780c3036e 0x10820adc58d0d76 0x151429884fd03fa 0x10145bf80e90aca)) (q (w 0x15c0ad828b0186 0x1a9435e867b0afa 0x12fc362858d0d76 0x2c00780a1014e) (w 0x50c03a849681d3 0xc9457f88a904ca 0x188431b896d0346 0x1f040adc58d0d7e))) (q (q (w 0x1aec35281ef09ce 0x74437a41778b1a 0x1a940f7817701d2 0x2c053858d0d76) (w 0x50c123849681d3 0xc9457f82650676 0x1f040bbc96d0346 0x188431b85191046)) (q (w 0x139c074858d0d7e 0x112074c00b014e 0x29c58780e9147e 0xe2c3478146808b) (w 0x1b7c27f810100f6 0xc940ab81ed10b6 0x1704310829912da 0x12fc4068519056e)))) (q (q (q (w 0x1edc5fb871f0afa 0x13c40240e98b82 0x1bf4406851901d2 0x192435280450f6e) (w 0x1aec31085c110da 0x163435f86b50d7a 0x2c27380a1014e 0x4ea022c441161e)) (q (w 0x17042f182990216 0x49a027c58d0d7e 0x163435a88390696 0x13c02184c3147e) (w 0x1eda050c00b09ce 0x130c51f80a108ee 0x4dc009804f0086 0x2c3c00584e7008a))) (q (q (w 0x163404381d48087 0x10c24780430cc2 0x1f0428c8098808b 0x10e0218045009f) (w 0x80409586a70439 0x1161b484bf04ba 0x2a7c04cc1d10e0d 0x64c2be80450e0e)) (q (w 0xa2c37584d28143 0x250c1ff88c50c0a 0x205c1ad81a313ee 0x148c18e824303a2) (w 0x4ac47782d90d5e 0x20e44368b0f0326 0x164435e867b0d6a 0x28fc2c88099147e)))))) (q (q (q (q (q (w 0x2c100800f0142 0x1c36f40998326 0x249424882f10812 0x20341b883850716) (w 0x1c7c2d1820111de 0xc7431b86490266 0x201435f86bd0a46 0x232447782d90aee)) (q (w 0x4ac28d8045153e 0x15f404c86fd101a 0x144a04cc00b0402 0xdc449286490d7a) (w 0x23242bb87b9118e 0x4ac28d804505b2 0x1f043db86f5080a 0x10c100857d0132))) (q (q (w 0x15e422140998016 0x12fc09782790072 0x8041b486550386 0x29e005800f0143) (w 0x30e0538a3f0185 0xffc1ad8a650565 0x7c02080c3102e 0x64c0d7883d16ba)) (q (w 0x21b435f85c1019e 0x1af433d86490d6a 0x7e0538a3f0b22 0xedc33486c304d9) (w 0x10cc20a84130916 0x13241ad8bb3046e 0x2c3c00f880d100a 0x21b441c86490436)))) (q (q (q (w 0x1af431b85e30b82 0x28fc2c886bf0d6a 0x2c100857d014e 0x1eda00fc0cf0326) (w 0x7c3d787c10806 0x7e02181930132 0x3444d5805d0439 0x15f425f83690caa)) (q (w 0x1340f3405d8402 0x13c247805d147e 0x7e0058043003e 0x2c3c00d8405150d) (w 0x1af432486bf0b82 0x10e2c686bb0d4a 0x1c1a026c17f0ab9 0xfc4178404f8a32))) (q (q (w 0x1334152849f042a 0x5bc26780ff06c6 0x26c04cc31901d6 0x3c10b8a3d0016) (w 0x165c16240a7803e 0x77c26f80c38ca6 0x15445cc40d1897e 0x127c178824101d3)) (q (w 0x3fc1b184cd054a 0xc64075816f099e 0x29c04d813b8afa 0x2c0078217147a) (w 0x85c009409b803e 0x4e00f800f0136 0x1c8204dc36901a1 0x29e51f881706ae))))) (q (q (q (q (w 0x14c44c383110b35 0xd6c49284d306e2 0x11ec23e848504fe 0x127c10a84dd001e) (w 0xd2c3248b0f039a 0x26405386b51072 0x28fc2c486bd001e 0x346005801f0136)) (q (w 0xa2c202835b0add 0x22541b14157843e 0x55c10181fd05e2 0x19242be80d109b2) (w 0x162435d86a50d7a 0x2640538027147e 0x2c00f809b001e 0x10b4532800081a3))) (q (q (w 0xd6c24281ab176a 0xd6c00041578e4e 0x83c03a889105da 0x1b8c19289eb037a) (w 0x34425c82370346 0x110427380a702ae 0x1afc31b86b3161e 0x1af433d864910da)) (q (w 0x162435a88390696 0x4c163809b147e 0x3c005801f0132 0x1c54202802481a3) (w 0x1af433d80d10f82 0x26404d8a3f0b12 0x96007800b003e 0x156c2d983771249)))) (q (q (q (w 0x12041a08bff16e6 0x3040b28163144e 0x1cd426e84d301a6 0x20e435f8637161e) (w 0x162435e86490d6a 0x58c5d940d186b6 0x18dc5878b730002 0x1ad441c886d0d7e)) (q (w 0xd6c2c486bd0c92 0x1b20b1c4890902 0x14d42eb81d30be6 0x24943bc837707c2) (w 0xd6c13683fb003a 0x241c507800082cb 0xd6c068816502c6 0x1edc40688050e3e))) (q (q (w 0x3c04c802501a3 0x4dc587844109ce 0x1a9435e864910da 0x1ad441c834b0d76) (w 0x4c04d8a3f0b12 0xbc2012c00b003e 0x80c45b836304e6 0x83a04cc4fb09fe)) (q (w 0x2d940d181cd07ae 0x24941b880990972 0x1af4324857d080a 0x162435a88390696) (w 0x29c0ab800b003e 0x21b4587844109ce 0xd2c35e867b0c92 0x28fc2c486b51072)))))))) (q (q (q (q (q (q (q (w 0x7c09d82c70136 0x204cc00f0016 0x241c2588a0f175a 0x23ec38a8405090a) (w 0x139c04c87c10f72 0x19244368b0f0882 0x20e41a586bd0cf6 0x26c51f85890d6a)) (q (w 0x3c005801f0276 0xd2c012813b01a2 0x21b441c86490d4a 0x162435a86bd0d76) (w 0x3c09b809b147e 0x110400f800b09ce 0x1bfa012c013161e 0x1afc2f18b0f035a))) (q (q (w 0x20e41a586bd0cf6 0x153204cc5890d6a 0x15743bc828d10ca 0x120c2cd85310aca) (w 0x59400040a788f6 0x7ac48384dd141e 0x61ad883910da 0x405382fd1151)) (q (w 0x10141ad892513ee 0x192435a886d161e 0x162435d86a50d7a 0xd2c068c44109ce) (w 0x2642c486b51072 0x2c209dc50506d2 0xd6c0d789f714ca 0x26409d80b18e0e)))) (q (q (q (w 0x21b435f85e3161e 0xd2c35e867b0c92 0x14142c486b51072 0x5ec37a413b86d2) (w 0x1afc2f18b0f0276 0x1aec35286bd0cf6 0x1eda09dc5050b12 0x18dc09d81578432)) (q (w 0x1ad441c834b0d7e 0x4ee1b485050b12 0x12a458f81311649 0x1b14470801506da) (w 0x15f425f81df09c2 0xd2c06880b08263 0x20e4324867b0132 0x1ad435e85e310da))) (q (q (w 0x28fc587858d0d7e 0x2643de812c8133 0x19ec35f85e3161e 0x26651f85890d7a) (w 0x20e404c834b02ad 0x162435f86b50c6e 0x4ec1638131147e 0x7c009802508ca)) (q (w 0x49c2c640138016 0x121422780a6804b 0x1f24000892508fa 0x146420287b50ffa) (w 0x4d401140019002 0x21c3fe80010ff2 0x178c324867b0d4a 0x1afc35a86bd0d76))))) (q (q (q (q (w 0x7c00584e70b1a 0x2dc3d040018026 0x4c000848e803f 0x1e7428c815a8003) (w 0x2c273800f0142 0x1ecc3f987e90fde 0x258c38d40138002 0xe2c0998295011e)) (q (w 0xc7419786db070a 0x1abc2918941118e 0x23bc2bb857905b2 0x1fa4007851b0256) (w 0x19ec35f86370fe6 0x164435d86a50d7a 0x2c10080011346 0xd642a283508047))) (q (q (w 0xa7204cc7cf1176 0xe742ae86c30996 0x2eb41ef83e30cd2 0x11a404c8235091a) (w 0x6bc0f5821b153a 0x15f410080230df2 0x1fac3e287ef0016 0x1afc2e085e30c6e)) (q (w 0x19ec32486b51072 0x164435d86a50d7a 0x1fa43f984051346 0x56c3ce40238002) (w 0x1fbc00584e70046 0x1ecc00989a30fd2 0x2b1c3f940138002 0x1ecc3f487e70b1a)))) (q (q (q (w 0x4e00080130047 0x1bdc58880bd0b3d 0x183c57c810b128e 0x178c3108299033a) (w 0x85a053c58d0d7e 0x34600980b1801e 0x80c04c8b730469 0x11a4139836305e2)) (q (w 0x2a7425b894305fa 0x146420281a31152 0x1ad441c86bf0c6e 0x1a9435e867b0c92) (w 0x26c3f58a9f0d76 0x4c3e287ef0afa 0x1fcc068879d0016 0x4e00087e90002))) (q (q (w 0x3443ce87ef0049 0x1ecc00080130df2 0x401140138002 0x2efc47a40018026) (w 0xb52009c22f065e 0xb644508a15022e 0x1b342ae40138026 0x19c2011c5310a7a)) (q (w 0x15c4b14025960a 0x26e0b68a9c80af 0x27ac1ff89430c45 0x45e190860d01a3) (w 0x3cc2cc85bb0de1 0x92a096c45f113e 0x11ec22b8a5b15aa 0x101454e8a810932)))))) (q (q (q (q (q (w 0x1eac3d087990346 0x1652098c45f0836 0x106c2bf845314b6 0xbf4056413b88be) (w 0x10dc05c83cf15a6 0x186a056c493079a 0x109422b813b0202 0x117c20d857f015a)) (q (w 0x1704098812d0002 0x15fc2c886bf0c42 0xd2098cb530002 0x28545b4831d017a) (w 0x157446685450202 0x18dc45d83c706e2 0x1a9435e86490d7e 0x11d403480670d76))) (q (q (w 0x16342bf80010836 0x92434887be8277 0x2ab40f4866b0976 0x11a409d8235091a) (w 0x6bc1338a9d0932 0x1e64379840503d6 0x1eac3d081930f4a 0x2d4c58780010852)) (q (w 0x1aec35286b30d0e 0x544383413b8b1a 0x18dc0a8c15b016e 0x4214858d0d7e) (w 0x1aec3528b5303de 0x1afc31081c70b1a 0x3d42d241578b1a 0x211418e825301eb)))) (q (q (q (w 0x1afc310810b15f2 0x15fc2c686bb0d4a 0x6c37a87bb0f7a 0x17045a986bd0c92) (w 0x1f04202858d0d7e 0x4c409d81570f6e 0x22f4253415b961e 0x1edc0ad849902c7)) (q (w 0x4ee098813b02ae 0x1694514854517a9 0x1264234831d0712 0x11740a0865082af) (w 0x23320a0c10111aa 0x1354142822300b6 0x135c26d809f06e2 0x28bc00188bb15fa))) (q (q (w 0x4e405c88251452 0x151450a89270282 0xa2c2cd85310aba 0x55c5fc887d05fa) (w 0x64c58784291286 0x178c31b846908f6 0x1af433d86490d7e 0x19c03186bb0d4a)) (q (w 0x2a7424c847500d2 0x2a7c2bf80010836 0x1e843d584050f32 0x1bcc02f81eb00b7) (w 0x4c43d587a10f32 0x1d5202fc13b16a6 0x8d450088bb09d2 0x14c40f4855d107e))))) (q (q (q (q (w 0xcfc17e828d0b36 0x11a40b3878500ea 0x10a454e8a8108f6 0x1afc31086370002) (w 0x19ec32486b30d0e 0x164435d86a50d7a 0x1c040b6809f880a 0x8ea0adc57f0e0e)) (q (w 0x18242d985ff13ca 0x16942a28bcd128a 0x59618e831f0646 0x16cc14687390c19) (w 0x27d45fc887d00ea 0x11d4033806902ca 0x106c2bf8405013e 0x1afc31086370002))) (q (q (w 0x6bc2c886bb0d4a 0xe5448188cc813f 0x37c0ad416786e2 0x7bc02f813b161e) (w 0x4c42c886bb0d4a 0x1afc31b822716a6 0x17c5a981310b22 0x27d45da800281bf)) (q (w 0x250c09c81571452 0x240423484050216 0x11d4033806902b7 0x15fc2148a9d0932) (w 0x4ec0008b0f0836 0x1f0420287bd00be 0x1afc2f186210f6e 0x1aec35286bd0cf6)))) (q (q (q (w 0x4c406f86f50b22 0x1edc37a819d16a6 0xbc202fc13101be 0x1eaa038c07100ee) (w 0x295445d40df845a 0x57c07b82350e0a 0x4c60c9841b0852 0x1ba45cb83050c29)) (q (w 0x2c3c0c980b90262 0x1a5209dc9730e0e 0x23c403686ff0b92 0xdf422e87050032) (w 0xd544ed839906e2 0x2c3c20d813b145e 0x192435f85c10c6e 0x11a42c886bd0cf6))) (q (q (w 0x1014540847b153a 0x15fc0de89730e0e 0x25cc38389410e02 0x19ec35d86a50002) (w 0x3c10b85910d7a 0x44b9816d16a6 0x4ee22f823e80db 0x17a04dc09b0e0d)) (q (w 0x76c4cf406d80da 0x263c10e85770a3a 0x70402a81f70d5e 0x117c095800d000a) (w 0x3c2bf80010e9e 0x1264212809b001b 0x1092036c05f00da 0x360008973001a))))))) (q (q (q (q (q (q (w 0x17c006806d0df9 0x25dc34d813880db 0x19c03481570282 0x2404202846908ea) (w 0x106c2bf8ae3153a 0x1afc2f186370002 0x6f435d86a50c92 0x164435e867b035e)) (q (w 0x14c455e856082df 0x117435680710e0a 0x15fc1f785550192 0x5ee2a2800f0836) (w 0x1c4042827b012d 0x5ec1c680150aae 0x64c0b7408596ae 0x2d4c0078217012f))) (q (q (w 0x5fe478870482f7 0xdc421f845d102e 0x4c41e188bb078e 0x12d45408469046a) (w 0x19240c9841b0852 0x1f7c2c886bd0cf6 0x2d2c01841978e4e 0x42408180690b66)) (q (w 0x18dc1228b5d16ce 0xc62c886bf0b82 0x1a642fe854b03e9 0xe6c03386c30a3e) (w 0x2e405e8a2f06aa 0x65c0b381e50062 0x178c2bf80011286 0x192435986870d7e)))) (q (q (q (w 0x99c2c886bd0cf6 0xb1c0c987df035e 0x207c1338727092a 0x410b817b0fbe) (w 0x2d4c02f8193001e 0x3320bdc06d035e 0x3362bd84bb052e 0xc20cbc1af0375)) (q (w 0x1afc2f1813f0a92 0x33440b40318b22 0xc41ec8bf30982 0x207c1fc8267077e) (w 0x10a410b81970fbe 0x3c000841b0afe 0x12a425586b30326 0x19ec24c84b50966))) (q (q (w 0x6bc5a985910d7a 0x336036805f02f6 0x2d74049c1030125 0x1afc2e08637048a) (w 0x3d43ec41038b22 0x1b0c2d98977063a 0x19c0348103017a 0x420d857f08ea)) (q (w 0x1aec35286bf0c6e 0x2142d240f58b22 0x19444bb8467063a 0xe6c03386c30b66) (w 0x2f40658a2f06aa 0x59c01886df0172 0xfdc204840107f6 0x178c31b857f01ea))))) (q (q (q (q (w 0x1a9435e86490d7e 0x20345a985910d76 0x85c133871f092a 0x64c40387cd001e) (w 0x17c006816d0002 0x40a018c0cd00da 0x2d7409f810900d2 0x40e2c886bf0bc6)) (q (w 0x1674149808d05e1 0x130435686df09de 0x2fcc1e78367157e 0x1c7c08183d906aa) (w 0x106c10b85a104ce 0x19240c9800f0002 0x20343e685910d7a 0x5b425484ab084a))) (q (q (w 0x3403680cd0062 0x1ee2006cb5300be 0xdc421f845d02fe 0x28a41e188bb078e) (w 0x6f40a081390172 0x11ec3d781930836 0x25cc37a87c11202 0x11d4234806700d2)) (q (w 0x106c2bf84a71202 0x178c3db87c1080a 0x1af433d86490d7e 0x25cc37a87bb0b1e) (w 0x1edc0ce8b530002 0x402f89730dea 0x6442534031801a 0x117c0958055029e)))) (q (q (q (w 0x15fc00086f50e9e 0x1540ce84a680ab 0x343db80310932 0x75c382400d80be) (w 0x15600780128063 0x182c21d87f115a9 0x1bd202fc41b08be 0x1bf438186f302a2)) (q (w 0x1afc31b80010852 0x5bc3cc406d8b22 0x23658784e7014e 0x2343e081510f55) (w 0x7bc35f86370852 0x17c2c886bb0d4a 0x17c0368001001a 0x7a046c00d0002))) (q (q (w 0x2343db801f9012 0x164435f863700da 0x1b6000800d00be 0x27d41a281430085) (w 0x10e2c886bf0c42 0xb600a853b0059 0x1fc456880b308f2 0x12fc362808d897e)) (q (w 0x1b42828a3f0167 0x4006841b0afe 0xd540728a2e80db 0xdc41c5891705e2) (w 0x33620d870508ba 0x11a4072c0990469 0x68c0de8a9d1502 0x804214857f02be)))))) (q (q (q (q (q (w 0x20e42028b0f0326 0x28437f86490d6a 0x1aec35286bd0cf6 0x25cc00687070b22) (w 0x426007800100da 0x1ea41c582ab05e1 0x8042bf870508ba 0x6d41fa896a8287)) (q (w 0x2f140a1800500ee 0x2c84364831d0516 0x4240bc86e9060a 0x1c1c20d89410d96) (w 0x1af433d86bf0c6e 0x342c886bb0d4a 0x1b44b986f50dfa 0x196438240778002))) (q (q (w 0x1174365829500e2 0xe144a088f50192 0x19ec35280770a9e 0x1bd42c886bd0d76) (w 0x106c2bf86fd0e0e 0x1b44b9800d0402 0x52038c00f0002 0x29b42a08a2f0156)) (q (w 0x2fe417882fd0b36 0x117418e88a50716 0x106c2bf87050286 0x43f8800d0142) (w 0xa544984077801e 0x5ac2cd8afd045e 0x25c0384095812a 0x6f423f8140812f)))) (q (q (q (w 0x301c055c90115b6 0x15fc06687151276 0x3263d781930836 0x6740de80e51201) (w 0x28bc1b3801508ce 0x10a42bf815f01ee 0x2aa066c7af0fe2 0x6406687151276)) (q (w 0x25c3d787b90192 0x64c100841b0afe 0x1afc2e085e300e2 0x19ec32486b51072) (w 0x164435d86a50d7a 0x1fc4006806d0142 0x111a00cc00f0002 0xe2c35682f10a82))) (q (q (w 0x50c22e832f114a 0x1fc420d857f0e0a 0x1b0c1cd4097801e 0xfec20081670ca2) (w 0x5b408180f5017a 0xd541b3801508ce 0x1c7c04b80f7145e 0x643e687b70436)) (q (w 0x34100857f0fe2 0x178c31b80710326 0x1af432486bf0b82 0x403689730b22) (w 0x1b9404a84788033 0xbc5198015081a 0x28bc1aa83670066 0x1fc4393800501ee))))) (q (q (q (q (w 0x1f0410d80770142 0x106c2bf8019101a 0x178c31b800d0402 0x1af432486bf0b82) (w 0x403680710b22 0x18c10f4019801e 0x6bc43e813d0516 0x19ec3c78a808067)) (q (w 0x1f0203bc5910d7a 0x2b6c1ac8077080a 0x10a401987b9033a 0x1afc2f186370002) (w 0x1af433d86b51072 0x12540b940338b22 0x1b7c38f80b900fe 0x36410d816d0206))) (q (q (w 0x764019880d0f6e 0x12e40808705150a 0xc74196832f114a 0x140c22e8369161e) (w 0x153c1c28501178a 0x170400c83b107aa 0x164435f86370bc6 0x80420d857f00e2)) (q (w 0x64c0008973001a 0x13e200cc00f00da 0x97427e82f10556 0x28fc0f084bf0e0a) (w 0x1b410080190a0a 0x4006841b0afe 0x1a7c025891a8033 0x12b42a682e70eaa)))) (q (q (q (w 0xa342cd85310aba 0x2bfc4a182fd02fa 0x101437a816d1152 0x1afc31086370dfa) (w 0x1aec35286bd0cf6 0x5b45db8707153e 0x1bf438384050dea 0x34273805f0de6)) (q (w 0x27c02d40338002 0x2c3c00c89d503de 0x1aec35286bd0cf6 0xcc09b816d0b22) (w 0x7e31b801e8097 0xcc2c886bf0096 0x4dc00f81ef01be 0x1aec35286bf0c6e))) (q (q (w 0x56a00fc0330b22 0x1bdc09e8a9d00ce 0x4214810b033a 0x19ec35f85e30c42) (w 0x164435d86a50d7a 0x1e643e087bd0f6e 0x2c3c00c857f003e 0x6fc20b401f8066)) (q (w 0xbc407d80308067 0x8040cf88ef0f26 0xbc41018b8c8063 0x78425f8ad1054e) (w 0xc400f8505147e 0x106c2bf800d0032 0x54445e40198002 0x1c1c0278637153a))))))))) (q (q (q (q (q (q (q (w 0x1c0c379858d0d7e 0x4214845f0dfa 0xc5200fc0190932 0x12643d087990346) (w 0x28fc2c540318032 0x22b421b86b506ca 0xc400080ad0926 0x12a400a80010836)) (q (w 0x7e00f80190956 0x12643d0819d0629 0x2444053404b8032 0x342738af50f6e) (w 0x7e00f804b161e 0x12e09584eb0275 0x13e37e809b0de9 0x2cbc2bb859d0661))) (q (q (w 0x16e2d0844b089a 0x1a0c38280fd165d 0x16c21c8ad50e86 0x12c00682010142) (w 0x420d84930b42 0x6425584a9002a 0x2fcc517400d801e 0x36006801e8097)) (q (w 0x28bc51f83cf0ea1 0x2bac09c80b90096 0x54249810b064a 0x400c84ab0952) (w 0x58c3db401f82da 0x227c018804f003e 0x12a400a84990926 0x3400080190956)))) (q (q (q (w 0x552006c00d0162 0x2240c7818d014a 0x7e09581468033 0x15b2018c12b0e11) (w 0x8042cd80130a82 0x4e00786af05b2 0x3740ae83ab0819 0x5d40b8809d07d6)) (q (w 0x1b9c0d9808300f6 0x12e119828b0522 0x101433a86a11119 0x276c1728564809f) (w 0xba432286a50cf6 0x21b431886330c6a 0x13c19f835b115a 0x2ac4384804b1032))) (q (q (w 0x101401886af0636 0xc7400781a3161e 0xc4357831b0026 0xa6c2e84031801e) (w 0x29641e982688097 0xa3405486090946 0x6bc202848308fa 0x5c100856e809f)) (q (w 0x18cc41086450d4a 0x193443e8b050c62 0x2ac440c835b009e 0x11ec35782430636) (w 0x10142c3848308fa 0x1f8c06781af0096 0xa3c0274017801e 0x119400b8101066e))))) (q (q (q (q (w 0x12c09b84290fc6 0x11ca00bc0cf035e 0x16e31886350bba 0x16c19f865d009d) (w 0x1abc18d8012809f 0x91408b4013801e 0xc9c0d780cf00b6 0x178c33f85db115a)) (q (w 0x17e0d78391161e 0xc7402f81010025 0x20ac23d8031002e 0x6bc025804e802f) (w 0x5c3d64031819e 0x209c01840178326 0x13e00b8325161e 0x21b4322867b0295))) (q (q (w 0x35c31786310c6a 0x258c2f7801880bf 0x128c03d867f0bca 0x1b9c2af860d07aa) (w 0xa2c148828d0152 0xc0c0d1882702be 0x6f434e81ce8033 0x2c14426867b01a2)) (q (w 0x2bfc326862d0c6a 0x12c47f83030032 0x12e0d188270532 0xcfc19d82ff0031) (w 0x68c025805f0033 0x1c24413848308fa 0xc940278b0f002e 0x91200bc82b002e)))) (q (q (q (w 0x16b2027c6370b82 0x934105405f822a 0x153445685f9051e 0x6a434e862f10c6) (w 0x11f439586230ebe 0x62036c2990906 0x1f8c25a867f0c6e 0x66251882b080a)) (q (w 0x1b400c80310e11 0x1f8c413848308fa 0x20ac20285150a1e 0x1143844019802e) (w 0x209c00c80310f5a 0x20ac2f485830fc6 0x5200cc01717ca 0x70c340824111d2))) (q (q (w 0x12fc362812f0b06 0xc9400c4031801e 0x141423d80310f5a 0x20ac00b85e917ca) (w 0x1b140ac80148033 0x4bc34082410ada 0x25aa036c00f097e 0xa1c373870900f6)) (q (w 0x6c40d7838504f6 0x6427f84fd0322 0x160c036826303fa 0x11ec5f285e9097e) (w 0x5e41580170a0a 0x235a00cc84f15b9 0x1b63738529080e 0xc9c47981a916c1)))))) (q (q (q (q (q (w 0x6f433f863712ee 0x1234332866f0c9e 0x1f8c413815f046a 0x2c34384882b035e) (w 0xd2038c0170fea 0x214442680bd0c5a 0xc9408582991422 0x42c523806700d2)) (q (w 0x1c2441587e3104e 0x2cc2f44035961a 0xb1c01a850517ca 0x15b42bf882b0836) (w 0x23c436388cc806b 0x22ec0988371145e 0x3c1d0857f08f6 0xcec01188308107))) (q (q (w 0x192c32486370d52 0x15b441587e30106 0x1692011c00f0776 0xdc42a288cd05a6) (w 0x12ec495883b1126 0x15fc20d88190982 0x1aa402640959042 0x20c0118649063a)) (q (w 0x15b41e3882b0fc6 0x19ec04c40238776 0x18d441c86450d4a 0x13631786310c66) (w 0x12b432486a90f9d 0x18fc17f828d11a6 0x25dc19d833f0cba 0x6e2041c3a1080a)))) (q (q (q (w 0x954002808f0ac2 0x28bc3998543005e 0x154407b88290d5a 0x28540a1854f0e9a) (w 0x8040268083063a 0x8c40c809509ce 0x106c413847b0882 0xd43d6856d0afe)) (q (w 0x1c41dd83c3078e 0x1c240d7882b080a 0x3c00b87f5161a 0x2f9401885e8800b) (w 0xd43d680050a0a 0x11ec03883bb0786 0x10145868709035e 0x1641580170fea))) (q (q (w 0x2c3438487d10f59 0x20c42a086ae8047 0x4a017c00f0676 0xe9c382802f063a) (w 0x1fd45868709035e 0xc61f48084805f 0x6342e6828d0115 0xc744bb833f008e)) (q (w 0x15b400a80310b4a 0x15fc4138023005e 0x19fc2f786210c6e 0x101425a86790d4a) (w 0x6bc03680911056 0x8e3fa8b0d0e12 0x20c414684ad08e1 0xcec19f865d05fe))))) (q (q (q (q (w 0xbe25a867f0c6e 0xaac281844b0b85 0x1c142ce8b2f0aee 0xc6100857f0286) (w 0x15b400a854f1789 0xc943d68031074e 0x8c273802f063a 0x2c3438481af0836)) (q (w 0x5641587f5080a 0x17a425f86c50059 0x11bc00a850517ca 0x141d1846708d2) (w 0x20ac00b87f508f6 0x4cc4438138800b 0x1a431b85e3009e 0x126425a8a590cfe))) (q (q (w 0x31c0d587e3104e 0x31c182868c802b 0x184c0c285be802f 0xc1447f82b5115e) (w 0x86a011c0c70356 0xb631b85e30b82 0x25f4469835f11a9 0x250c32880a90c7a)) (q (w 0x804016864b0cfe 0xa6c44984c109ce 0x209c40c8023052e 0x31c20283050fc6) (w 0x5e0d580170f5a 0x18dc2e0810f0571 0x12d452c867f00d2 0x8e06381ab060a)))) (q (q (q (w 0x25f4016c3210151 0x84317402f942e 0x61446a81831642 0x8c2518651005e) (w 0x1f8c41380170986 0x31c20281ab060a 0x106c3948441168e 0xab200bc82b0afe)) (q (w 0x16842bd82f30276 0x17541e784c10b36 0x2bdc17886cf17e6 0x14b407086d308ae) (w 0x10dc21c8ad50afe 0x5422b40218836 0x10e40108709055e 0x15fc202801715aa))) (q (q (w 0x1fd4415841b0e52 0x1b143a9808c802f 0x20ac202841b002a 0x4bc00784bf0b06) (w 0x2d1c2f48be5097e 0x20ac28287290882 0x3842ea82f08047 0x101400a402f8836)) (q (w 0xbc38482af14be 0x8c56a84390bd2 0x1fd420d80171056 0x1ca4242848708fe) (w 0x16007800508f6 0x203a00ac12b00a5 0x23c41784005800a 0x143e140178d06))))))) (q (q (q (q (q (q (w 0x1b0c4f2813c800b 0xbe1b888cc8047 0xc61ae80691279 0x4fc02080690125) (w 0x178c0d782e1009e 0x10144ea867f0c6e 0x1f8c40787c31056 0x2d8201ac005104e)) (q (w 0x25dc19387d91696 0x2f42f385b30b5a 0x178c0d780350196 0x20ac4ea867f0c6e) (w 0x209c3f1880f0f86 0x90201ac709000a 0x3c44a4041801e 0x13600783ae808f))) (q (q (w 0xe2027c00f130d 0x3c3564039801e 0x1b6007825080a7 0x1fd2007c00f0d5d) (w 0x11045a384b702d2 0x1c601a8137000a 0x20e20283050356 0x843f887891105)) (q (w 0xc1401a87f50836 0x12da042c2990afe 0x14042808d82d2 0x20c20283050356) (w 0x42042c82b101e 0x106c3a7802115ee 0xd4095857f0fea 0x1164503851a8023)))) (q (q (q (w 0x138c207857715ee 0x21b429e81db085e 0xd541ad86751032 0x4406a88b9096e) (w 0x2143d6812b001e 0x10140d58035000a 0x20ac40780830afe 0x1fc2008c7c30e52)) (q (w 0x1fd420d80210876 0x1c40468021806a 0x1ca418281ab000a 0x203c41584050f86) (w 0x1f45a840118022 0xe72038c8270172 0x51c031852300b2 0x141ea84ab00e2))) (q (q (w 0x117c3fa857f0022 0x191433a886d006a 0x128c0c040598cee 0x21b44b180710112) (w 0x1433a867300b2 0x20ac202850f0022 0x51c22f87f5101e 0x12a02cc03500f6)) (q (w 0x72c0f883a10746 0x29c40f982ff0c12 0xc944b6865d0676 0x143c41387e30532) (w 0x21b433f86210c6e 0x10140d184b70cea 0xdd44c0404b9056 0x2e4038842f0a8e))))) (q (q (q (q (w 0x12ac52240718a1e 0x162009c0550026 0xd400881b3052a 0x21dc18e801280ab) (w 0x203c4158011000a 0x15437380350256 0x12c3d6812b001e 0x1422f84b70fea)) (q (w 0x10144108011006a 0x1f0c40781a31056 0xd458687f4801f 0x1c40a640138022) (w 0x544368687028a 0x1eb433a86730256 0x3c009804b096e 0x4401a80050346))) (q (q (w 0x1f0c41584051042 0x46c02f400f901e 0x12fc1b484fe8027 0x68c45c835b1032) (w 0x2e45a8838b0406 0x203c41584050b06 0x2b7a00ac45f0fea 0x1400880350366)) (q (w 0xc9427587ac8097 0x12e007804b063a 0x12fc1b486c500ad 0xac426e40558b06) (w 0x15440c8be51586 0x297419d828b0dce 0x7c3d6832515fe 0x19d4436867f0c6e)))) (q (q (q (w 0x1fd400a81a3096e 0xd4008800f08be 0x20ac20287c30096 0x1eb200ac005101e) (w 0x1ec35386e70442 0x19fc31b801500e6 0x3c00281a3096e 0x20ac3e18035080a)) (q (w 0x103c4754015901e 0x7e05c8b51085e 0x1cc3538aff0f59 0x18dc436801f029a) (w 0x1425b867f0cea 0x68c0078011006a 0x86010800e8097 0x1ec0d9801f0291))) (q (q (w 0xa4433a86e710da 0x68c010804b096e 0x4401a8005002a 0x1f0c4158405001e) (w 0x17ec206400f901e 0x2bfc145809d07d6 0x1b9c31b81b300fe 0xc9425b8a5d0cfe)) (q (w 0x148c3d68b510346 0x49409581290a5a 0x20ac20287c3001e 0x203c0088035000a) (w 0x1340948af6800b 0x460d7888e801f 0x22a00ac451009d 0x11bc0c4818b04e2)))))) (q (q (q (q (q (w 0xdcc42a8b39046a 0x172c25088270fc6 0x1ac28f85ef0ce6 0x1cec17a86631096) (w 0x2d4421884106f6 0x20841bc810d0942 0x6bc00288030fc6 0x48438487c3101e)) (q (w 0x51a00fc0051006 0x1745f240218db2 0x25e201ac82b0bd2 0xe2025cb1d138a) (w 0x87c2bb86d903b2 0x154416d82d90ae2 0x107c410828b0402 0x16042d285451322))) (q (q (w 0x1a1c42584a1080a 0x12c373807b0ce6 0x18dc33c86a5006a 0x20ac20289590cfe) (w 0xc1406d87ad0b02 0x1f0c00288030356 0xdac28e4039803e 0x87c114803b0402)) (q (w 0x1ec07881d90102 0x474109403b852a 0x1aac22488d90832 0x1f8c1bc882f034e) (w 0x212c20288030942 0x1845c1859a809b 0xaac12d82570fca 0x1b64465821f0aee)))) (q (q (q (w 0xe413c82950076 0xc1402586e700f6 0x18dc4b787f50b02 0x80433c86a50cfe) (w 0x191401a804d1042 0x10144ac86730cee 0x7c06d87ad0356 0x20ac00288030f86)) (q (w 0x1514145841e8073 0x148c0ec8503043e 0xaac36c8451009e 0xb6c16c85770552) (w 0x208410085810942 0x191400f8035009a 0x10144ac86730cee 0x36c3d681ab1056))) (q (q (w 0xe400288030f86 0x1eb201cc0390b42 0x200c3e1803b8f02 0x2a9202ac82b000a) (w 0x20ac3e1804b13a2 0x82025c005040e 0x860d9807b000e 0x8bc11c85770029)) (q (w 0x168402982db05b2 0x1b9c552804b0a62 0x13441082010042 0x19e431b86450d4a) (w 0x256433f86730cee 0x81c24a80ed0346 0xe439488030f86 0x1604163882b080a))))) (q (q (q (w 0x1402a801f006a 0x16b43a04005901e 0x2e5c0888107178e 0x7e1498222802b) (w 0xe72010c1a3154d 0x118a01ac37d00ce 0x2a74127849902ca 0x1a94310840515c6)) (q (w 0x34102857d0d76 0x170435e86490036 0x14640218a9f0d7e 0x6bc2314039800a) (w 0x3421483a90072 0x10d43204039800a 0x2f403b83c311a6 0x7ac10d8103037a))) (q (q (w 0x81410087b5035e 0x2b8c214800d0052 0x17042f18637080a 0x1af433d86490d7e) (w 0x1a940f780390b02 0x428c8a9f0d76 0x1a400a4039800a 0x146406383bd027e)) (w 0x19ec35f85e315c6 0x560028a9f0d7a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1736825),(1,207993875794555023565875363844),(2,983093),(3,8117274541696071303301),(4,127008962437172),(5,15436775545),(6,1761401),(7,609131789255712106652380577924),(8,4169428084752130777113),(9,1787965339640979460),(10,279806488991775922406771892249),(11,69219120708720980864942214),(12,240180014953576495066407682068),(13,6653392957636123169234918427762693),(15,8560077471406493933704),(16,4169428084752130777110),(17,983009018435182895615164170244),(18,4103490941441536203236351717131761816099471404),(19,128103373414452),(20,14295179351),(22,2292174755704676234238833057062961),(23,999917329071652935),(24,436895895045480453),(25,3568500366793346693032449944603239852265381894),(26,12101532543344930136071),(27,8449626719135353315380),(28,508962839495876633),(29,6715155336914478489665),(32,12483674284),(34,9076838541687533265049),(35,12685000756),(36,9961593105865477586959),(39,8523413684433733386406),(45,11843287130214052151321),(46,127008962691255),(54,7047507517102942773384),(55,3568541200677377203171278776652185339894480900),(57,10268778631),(58,96718530149646271223537696),(59,164714279970289150989378415585932096045084),(60,10268778629),(61,10268844169),(67,712789),(76,275402814836147663111431975637805144387789321331646496),(81,3468280650071422443539),(87,100609676443681),(91,11806461201007503663129),(95,15089819494548301324294),(97,71637415132865553543495732),(113,86321663098932),(115,117107988783156),(116,9076843046387410395271),(117,86321931657268),(119,84122639835188),(121,117108257234996),(124,117108525670452),(125,117107988668468),(127,90170490822708),(129,20106865611006788051501567307937947668),(140,933433086857085603257308643353),(145,12282339380),(147,13909390025410392547353),(150,1108003720128569396),(153,1441187619047645213),(154,1031441972680376372),(171,2256042979501163968109195317294330186144473611246034272260),(187,792375320804832673815572439093),(201,107),(204,4169432572404678443025),(207,118209782014004),(222,1585329197751590944),(228,164715443085365141207034318186192096895001),(238,11074052148),(239,15369281588),(240,127008962683013),(241,6896593738637736247949122121408564),(247,202317321011297),(251,12282290311),(252,12282355879),(253,11745419399),(255,702645112807104545),(256,15503646887),(258,126458199482470),(259,14363033720),(262,959370086669557812),(264,1035932929870848134),(271,96768164659336),(274,127554490237064),(276,127555161325704),(277,34155991763765506909462560),(280,69952773377026010453851045877095014422),(282,262471399174598936929398964252),(283,107598567378292548068614221),(286,1031448572636536884),(314,8560325178182092259462),(315,100617193644182),(316,12819292332),(324,14362288224),(337,12282388532),(338,12550823988),(339,12013690932),(350,103366039732276),(352,97867541938228),(353,846774597487591476),(354,103365100077108),(360,29319661219447290957545510),(368,29319845686869884097708052),(369,959348643239198744),(371,1396149423549374486),(376,9798992004),(380,8449577176787116400692),(388,7221384604042931439805398318759940),(389,1031441424602669108),(391,842263300809064500),(395,12684992564),(396,12684861492),(414,11806208974138932330528),(419,252565763055637102942576877574),(420,34155733455306929922613268),(422,1697904891965546503),(423,954848890963370077),(428,881519697280694527872081698848),(436,15638257893),(441,436896997912608790),(447,124825760307802113252712527),(448,3837386685925652897799),(449,125906363514932),(451,1026938370905677910),(466,15053020595190753755202),(468,117659958976566),(474,824242854582845526),(482,484580867950477526198262923972349360717860),(484,125906699345972),(494,129757876101284),(499,2150175606465101724096830399414301),(520,125358687854692),(530,14967038156),(541,1040450275608510671),(561,117655865032768),(591,11611185204),(608,15436906723),(615,10537295924),(620,90170222338100),(622,15385052987366524493860),(632,34155733486830477845692441),(634,30528956027997583424258065),(656,4464404830053214715926),(658,1441187618577842201),(659,702645112807268373),(663,1860039978256965687),(671,3579082729298288107545),(681,1261043633482833928),(729,1823994134176776196),(731,126034501659974905484714052),(736,3547445),(743,3350799),(745,56825158892181096273461300),(750,3449113),(752,3514649),(753,3547417),(756,15435964521),(757,3383583),(758,3514655),(759,3547423),(769,1261029338288168967),(772,1783483730447679532),(779,100616321007668),(784,3547447),(786,14363033664),(788,8121049175),(795,3547457),(801,684613669652955160),(802,3449161),(803,3481929),(804,3514697),(811,684613670659612725),(813,1585320401322909713),(819,7822243730107432730708),(829,3514721),(834,3468280650073100206105),(835,3383655),(837,10330469431197724491796),(841,972894627433701428),(849,100065759912069),(850,3481969),(868,4464580475937112850464),(872,786519),(886,917591),(891,1261025489527685125),(917,123314344747336099095494722),(919,14942159953224739758086),(945,959370085729984564),(961,84566139616379047476568660838226878578345867871453200),(962,4464580475937247166496),(968,66801047699485813583093813),(970,14295474228),(971,3579078225696647258134),(973,36573843258872980180303901),(997,968391031027638324),(1003,32040297616814429253722118),(1005,4464580475937112907805),(1006,34155954870293305093259286),(1010,80273342496888),(1016,14832804046),(1042,11806335077677747380245),(1046,1441187618913443869),(1052,3416421),(1059,103366039478324),(1061,3383639),(1062,3383607),(1065,544983388030165045),(1068,1540282755446104086),(1078,3416405),(1081,31435871776159289401966624),(1082,34155881083312062117453853),(1084,103366375276596),(1086,11806353092076257017881),(1094,7464798300755154578202039956144160),(1099,117110606028852),(1103,990910129816936500),(1108,4464580493529634537527),(1109,1107986125392363572),(1112,1108009767241474100),(1113,124807187562548),(1114,124805576818740),(1116,29319845709414273399390228),(1117,1477237858623922246),(1125,100617260679318),(1133,32039670540121858879045636),(1134,31435650392705808942235656),(1143,118209782268051),(1152,1585329197751697440),(1156,1031424930250530868),(1161,135800693096500),(1167,279807093712985204193264795680),(1169,34155881083315910609518624),(1178,4169256928720676110353),(1179,29319845686869884097691656),(1180,1044961022799356068),(1184,911230258850786999469848666129),(1185,193520556695584),(1189,19647332181193240051105812),(1190,1396151622304055321),(1196,1585320400987488321),(1197,29319919505397767626555414),(1200,1108009767442768019),(1211,1000352269977598010409617891360),(1222,968374535333118072),(1228,1108011967472877746),(1235,100616454529047),(1238,2150158270771006118245676999884844),(1258,12987016787981905698841),(1261,12101573076292473487368),(1279,29319587351400703724855321),(1280,32038784983802034472189980),(1284,12987016787981436035104),(1289,15975303740284452683798),(1300,17614157431096058850378155918396276740),(1302,14228062295),(1311,15301812329),(1315,31435023095294520595759112),(1320,609133602681357536392912240786),(1333,1396151622304153625),(1334,130307430326404),(1336,11437445232199360462895),(1343,881501563393400308432514744324),(1344,4464580493531446640672),(1352,25233924199),(1356,3468379734762796032020),(1357,1000352269977598010409147957277),(1358,544997683829129248),(1359,25233924209),(1366,1612350795918622799),(1368,125908846870701),(1380,12617964804669589348377),(1382,13577312602188096593959),(1383,544969643463712790),(1384,1108012517295800498),(1390,10330613566177009647636),(1393,66528037576771),(1399,129756667805853),(1406,130307430326444),(1407,1441205211435032624),(1415,67),(1417,1441187618913443865),(1424,11806353092076257116189),(1441,1040435979809603750),(1443,977398225181523992),(1452,30830043577577798159613956),(1454,4464580457792821968916),(1465,435580207154399965940830382033066233430045),(1473,121510330744952),(1483,12987016787980898795549),(1522,15301804137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720204 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x3401c86571001 0xccc4464039800a 0x1ed40e4806f05fa 0x18dc006879f0036) (w 0x1a9435f85c10c42 0x101401a8ae30d76 0x1af433d85110c92 0x1da021c0051522)) (q (w 0xde41bf80151176 0x2b8c32486b30a22 0x1af433d8901080a 0x25da00ac0051522) (w 0x32c05e85b302ae 0x16043da8103037a 0x2a7448080150086 0x18dc00680010852))) (q (q (w 0x7bc33d86bf0bc6 0xd457186bb0d4a 0x2a4435e8649080a 0x67400280390a22) (w 0x540148800802b 0x56002800d0002 0xe6002800d0511 0x190c37d4015802a)) (q (w 0x40068429002a 0x7e416d4015800a 0x12e00688008087 0x1fea026c00d0df5) (w 0x343cf4053801a 0x15e00687fc80ab 0x1fda02cc00d0f69 0x343fc405f801a)))) (q (q (q (w 0x1ae31487fc80c3 0x12037c00d0e39 0xa40024071947e 0x4cc01686c880ef) (w 0x127404c8235060a 0x68c4a184b5096e 0x8042c28061161e 0x18dc214804b080a)) (q (w 0x192435a88390d7e 0x1aec35286bd0cf6 0x15403880050b22 0x172016c193000a) (w 0x1402a8585008a 0xa401c802d002a 0x214c002402d800a 0x5dc01c4045805a))) (q (q (w 0x163435f86370c42 0xb4273804500ae 0xa40028059000a 0xb60028001000a) (w 0x15941998013159d 0x12c29884050036 0xbfc3c886090b36 0x17043fe8b0f05fa)) (q (w 0x1aec35286bd0c92 0x1afc310829914e2 0x22a400285110b16 0x1401680530a22) (w 0xc0c454401380ee 0x1dc02985110026 0x1ed43fb8005005a 0x1c1da401380ee))))) (q (q (q (q (w 0x3b424a81b3028e 0x11a44a189ac800f 0x2a74540828f051a 0xc143cd8b21172e) (w 0x1ec003871d0356 0x12c20289410dba 0x4c3cf87fd161e 0x19ec35f8637002a)) (q (w 0x162c35d86a50d7a 0x1401680530a22 0x1dc3fb80770f6a 0x34002802d0016) (w 0x244c0074005800a 0x117c07981df0d26 0x1fc400282f90836 0x2bba003c005113e))) (q (q (w 0x4d2005c0050632 0x3e00280070052 0x7b41b8804f1041 0x1284168895b0fba) (w 0xa5c0d58405023e 0x3fc3948317054a 0x1eb4407800503be 0xb0416288b51056)) (q (w 0x1407981df0c2e 0x1c00787c31006 0x1c014804c800f 0x141538ad0801f) (w 0x5602b80b68027 0xe0c18580e705e1 0x6e00282a3033e 0xa44008127153d)))) (q (q (q (w 0x1ac007842908c6 0x269c5ae402d801a 0x7e428880398f0a 0xbf402380b9015e) (w 0xf241c1820508c6 0x3401683a90012 0x3e0028429001e 0xb600780070e11)) (q (w 0x291c3738063003d 0x104085819903f6 0x5c558835509ae 0x3e43e5830f0016) (w 0x1d8c00d87ad092a 0x275200bc00503be 0x19ec316868b104a 0x29ac30f884d0bc2))) (q (q (w 0xa5c00fc10b064a 0x77c00d87ad0586 0x10142f480170e52 0x143e181af1056) (w 0x177c3528024808b 0xa3c146848708fe 0x252c170868b053e 0x6bc0858325003e)) (q (w 0x11405c8025880a 0x2c3c26180170e52 0x1f0c0d7801b0f5a 0x20ac2f48821080a) (w 0x28a200bc00f005a 0x1a1c3228aad006a 0x18b4318848708fe 0x20b42788569018a)))))) (q (q (q (q (q (w 0x1014192801f004a 0x5c17e83190e52 0x2c3c26188210bd2 0x20ac00d87ad104e) (w 0x1400787c3005a 0x10407487e4802f 0x78445889390026 0x15fc00b84bf06d2)) (q (w 0x140ef841b001e 0x20aa009c00f101e 0x2401d40118022 0x1c2441580111042) (w 0x1f0c0098803000e 0x3c4078005001e 0x1409a86fa800f 0x4608f8020801f))) (q (q (w 0x163435f86370029 0x66c19281188027 0x9d200bc58d0852 0x1c2200dc2f100f2) (w 0x11c0f140218002 0x89414581fb123e 0x136400d80730452 0x12dc33a886d03be)) (q (w 0x22d401b401b800a 0x169407784ab0952 0x87c0fd821105e2 0x15742b285450516) (w 0x142bf81df09b2 0x12ac2548036804b 0x13b417885a50972 0x7b40fd82810422)))) (q (q (q (w 0x77c1458559043e 0x9419e80050afe 0x18dc26c82fd008e 0x1a9433986870cfe) (w 0x1eb441084b70cf2 0x12140d5801b004e 0x1fd40ef80ff0e52 0x92016c005000e)) (q (w 0x8f427180410a62 0xa9405c843306aa 0xb415e88b3058a 0x21b42f4801b004e) (w 0x12dc33c86a50cea 0x3fc39484850356 0x101400387f503be 0x30c1ee401b800a))) (q (q (w 0x20ac00d84bf06d2 0x3c0ef80070002 0x6e0038021000a 0x1f0c012c0070001) (w 0x1c516401b8036 0x20aa00dc0250036 0x173c3954027804a 0x19fc0c381bd0092)) (q (w 0x642ec85e30bd6 0xc9408581af0272 0x15e41538a508033 0x109400c80b90586) (w 0x119423d859b0a76 0xc940858935026e 0x2c3c02d8aff051a 0x1eb42bf87c3104e))))) (q (q (q (q (w 0x21c401801b004e 0x1401280070fea 0x27541188676805b 0xa3450082eb005a) (w 0xc945898aff051e 0x1fd4587810b00b6 0x9c3d68827000e 0x6c3e181af03be)) (q (w 0x14012831902be 0x16cc31b8a9a805b 0x275403381050cfe 0x1214018893705c2) (w 0x6bc01687290a4e 0x6c09b8b0f0f86 0x1eb441380070fea 0x6e0138025080a))) (q (q (w 0xc62016c05b1625 0x1415e4031800a 0xde00282c0806b 0xb1201dc0050585) (w 0x1407c4041800a 0x12600280e6808b 0xa8a026c00501f5 0x1443c404f800a)) (q (w 0x11e002804680a7 0x280202cc0051155 0x14001405d800a 0x18600288468007) (w 0x2422031c005113d 0x14267406b800a 0x1de002879480e3 0x225a03cc0050419)))) (q (q (q (w 0x1453f407b800a 0x1fe00282e280fb 0x1f2a004c0050011 0x140754081800a) (w 0x21600280e28107 0x772044c00503bd 0x142e9408b800a 0x23e00280ae811b)) (q (w 0x1362048c005093d 0x141e44093800a 0x25e0028382812b 0x67a04cc0050245) (w 0x14096409b800a 0x27600087f4800b 0x200a02fc05f101d 0x6c02f409f8002))) (q (q (w 0x6e003809d010e 0xbc2050c6d100bd 0x6c044806b0126 0x2634015806c8127) (w 0x11c0fc805905b6 0x254044804f004a 0x9600d8587012e 0x199c0398277043d)) (q (w 0x224003806b0126 0x1be2015c01b03f2 0x1fd4286802b0072 0x25417e804703f2) (w 0x23c01380970172 0x1c00d80090fda 0x1e140fc89a68057 0x1fec286804716ba))))))) (q (q (q (q (q (q (w 0x1c0438207001e 0x2e404a82fd0012 0x6c0478027012e 0x1892004c02b004a) (w 0x1e0128009000e 0xbc2004c001040d 0xda007c049009a 0x1f200dc04d0116)) (q (w 0x16dc2d984c70bee 0x304032883909ba 0x13d446e867501a6 0x6ac24284070cb6) (w 0x22c020402586b6 0x1ec03f802785e2 0x9e04280268057 0xe61b085330b6d))) (q (q (w 0x1eb2020c0290f85 0x104440c40498752 0x8044cc404d800e 0x184178842311de) (w 0x1c02785870136 0x2064006804c80b3 0x12c415404d800e 0x11a45b9404b8dda)) (q (w 0x2a741ac8aad1502 0x12ec58780a1080a 0x20e435f863700ae 0x19ec35986870d6a) (w 0x134283858b0d7a 0x1dc037819500aa 0x1c242bf800480c3 0x282002c0611006)))) (q (q (q (w 0x110402480050022 0x4002c04b000a 0x1c404680268023 0xe446d40278062) (w 0x12dc069837d0cea 0x21d41a4892310e6 0x10141ad8507090a 0x9e04180268097)) (q (w 0x1ca40ca804b00bd 0x209c026882b004e 0x27401080870022 0x5402a4005800a) (w 0x1afc31b80010052 0x1402685090b16 0xe64351802e8023 0x12d41aa8a6d0932))) (q (q (w 0x191c33d80810016 0x7c30e861f0e52 0x10143d6813714d6 0x56003882b035e) (w 0x20ac02f82970a0e 0x139c260841b0af6 0x200c2bf8005009a 0x2fa00fc0070022)) (q (w 0x2b740c383a5007e 0x128c24e82370aa6 0x1a1441c85e10bda 0xb9c17586190c3e) (w 0x86192810b053e 0x84146828f00b9 0xc944ff8b130a4a 0x142c25d81af00b6))))) (q (q (q (q (w 0x7c04e882b00be 0x209c002804d161e 0x209200fc0110f5a 0x14fc2978a990c5a) (w 0xa010c3250942 0x2a642ec80a30dee 0x44c25080210a5e 0x142c1c0880f035e)) (q (w 0x443d6801f010e 0xe0268b0f000a 0x10a002c96105e1 0x462c0804f065e) (w 0x14a002c5810009 0x14413c809100da 0x140fb82df05b6 0x162c0804f0036))) (q (q (w 0x4404f804700b1 0x139c2608003000a 0x1404e8087000e 0x1c27384c10006) (w 0xb2401e87d68007 0xc0403c802b052e 0x1f6c57f807505fa 0x188431b81ab064a)) (q (w 0xe1c050858b0d7e 0x15c3cf807700de 0x400686fb0006 0x460008029000e) (w 0x4e006879f0026 0x4400980170001 0x204c0198816802f 0x2b241cb839300fa)))) (q (q (q (w 0x17dc16685690ad6 0x2ec1a6872f16b2 0x1a2c09e85210dee 0xc0898017034a) (w 0x178c3108637161e 0x212c35a88390d7e 0x44009858d0d66 0x460068049000e)) (q (w 0x2d1c031843b1705 0x4e38488030836 0x1e0a00bc0270e11 0x1ca41a781ab004a) (w 0x4c3fa835b002e 0x20ac40c8b0f080a 0x44001882117ca 0x52009c05f000e))) (q (q (w 0x2bf4048803b052e 0x4c040800b0062 0x200c5f2805f008a 0x19d2005c0070022) (w 0x562418a090072 0x6f42518a130cfd 0x11f45148018802f 0x6bc0858325002e)) (q (w 0x248c1a388b88033 0x17417580170032 0x91c0348067051a 0x16c0cc8a4710fa) (w 0xd6c0858325005a 0x2f940d78015080a 0x1eb440c8827161e 0x1fd40af882b0026)))))) (q (q (q (q (w 0x1c00180110016 0x58400b400b80be 0x178c011401587ce 0xb8433f80c50176) (w 0xa3430480151202 0x20b429283070602 0x56192810b080a 0x180c11580bb16b1)) (q (w 0x17744a6868b0dee 0x543168631109a 0x209c587805f0216 0x1ca441580030f5a) (w 0x2f9409b800b03fe 0x2e00380110026 0x276c566801d0789 0x54c1af82d10ace))) (q (q (w 0x62c1848859088a 0x20e442586450d4a 0x19cc33b86790bde 0xdcc3cb867f0cea) (w 0x47c19284a112b2 0x209c3d681ab080a 0x1dc3948819161e 0x44415800b17ca)) (q (w 0x2c2208009000e 0x2004c011101e 0x1600384c1000a 0xdc0368051001d) (w 0x413c8091006a 0x1410088cb1686 0x9e2002c009009e 0x20841008b430132)))) (q (q (w 0xc004804f000a 0xc02087b48007 0x1f0a002c00d013a 0x1f0a002c0050006) (w 0x1400184290002 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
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
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h100 h122 h126 h127 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u127 (R u126 (R u121 Z3132 121) 126) 127)
  have u63 := (R u127 Z3211 127)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4129 u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,Z971,(R u36 Z2023 36),Z3505⟩,⟨Z285,(R u85 Z1168 85),Z2336,Z3773⟩,⟨Z512,Z1503,Z2645,Z3933⟩,⟨(R u15 Z734 15),Z1785,(R u127 (R u121 Z3038 121) 127),(R Z4035 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4151 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1037 u92 92),(R u121 Z2102 121),Z3579⟩,⟨(R u1 Z408 1),(R u57 Z1251 57),(R u15 Z2389 15),Z3827⟩,⟨Z532,(R u15 Z1556 15),Z2700,Z3953⟩,⟨(R u15 Z786 15),(R u37 Z1873 37),(R u128 (R u127 Z3247 127) 128),(R Z4056 u112 112)⟩⟩,⟨⟨(R u1 Z90 1),(R u85 (R Z1075 u69 69) 85),Z2170,Z3651⟩,⟨Z466,(R (R Z1338 u92 92) u122 122),Z2537,Z3866⟩,⟨Z592,(R (R Z1632 u28 28) u64 64),(R u126 Z2799 126),Z3995⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1908 37),Z3339,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨Z139,Z1128,(R (R (R Z2270 u100 100) u112 112) u124 124),Z3722⟩,⟨Z489,(R Z1392 u92 92),(R Z2591 u122 122),Z3911⟩,⟨Z681,Z1729,(R Z2883 u64 64),(R Z4012 u124 124)⟩,⟨Z925,(R u37 Z1970 37),Z3437,(R Z4096 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4135 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,Z982,(R u36 Z2030 36),Z3521⟩,⟨Z300,Z1180,Z2347,Z3789⟩,⟨(R u15 Z517 15),Z1517,Z2649,(R Z3937 u124 124)⟩,⟨(R u15 Z746 15),Z1810,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4040⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4157 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1041 u92 92),Z2117,Z3604⟩,⟨(R u65 Z434 65),(R u121 Z1274 121),(R u127 Z2420 127),Z3831⟩,⟨Z547,(R u15 Z1565 15),(R u37 (R u21 Z2720 21) 37),(R Z3958 u124 124)⟩,⟨Z791,(R u101 Z1890 101),Z3318,Z4060⟩⟩,⟨⟨(R u1 Z100 1),(R u21 Z1080 21),(R (R Z2195 u44 44) u59 59),Z3658⟩,⟨Z472,(R (R Z1363 u28 28) u59 59),Z2551,Z3881⟩,⟨Z613,(R u37 (R u1 Z1677 1) 37),Z2813,(R Z3999 u112 112)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1932 101),Z3359,Z4083⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1132 21),(R u37 Z2278 37),Z3745⟩,⟨Z496,(R u21 Z1452 21),Z2613,Z3918⟩,⟨Z699,Z1757,(R u57 Z2927 57),(R Z4020 u20 20)⟩,⟨Z930,(R u101 Z1987 101),Z3452,(R Z4115 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4141,(R u65 Z27 65),(R u65 Z27 65)⟩,Z988,(R u57 Z2067 57),Z3564⟩,⟨Z353,Z1202,(R u126 Z2365 126),Z3814⟩,⟨Z521,(R u126 Z1533 126),(R u36 Z2655 36),Z3944⟩,⟨Z777,(R u36 Z1819 36),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4044⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1061 85),(R (R Z2141 u44 44) u58 58),Z3616⟩,⟨(R u65 Z447 65),Z1305,(R (R Z2456 u44 44) u64 64),Z3854⟩,⟨(R Z559 u79 79),(R (R Z1600 u79 79) u96 96),Z2753,Z3984⟩,⟨Z797,(R u101 Z1895 101),Z3323,(R Z4066 u96 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1103 85),Z2214,Z3665⟩,⟨Z476,(R Z1367 u59 59),(R Z2565 u58 58),(R Z3900 u20 20)⟩,⟨(R Z617 u92 92),(R u101 (R u65 Z1703 65) 101),(R u127 Z2850 127),Z4003⟩,⟨Z903,(R u101 Z1938 101),Z3401,Z4088⟩⟩,⟨⟨Z173,(R u21 Z1143 21),(R u37 Z2287 37),Z3756⟩,⟨Z500,(R u85 Z1475 85),(R Z2619 u59 59),Z3923⟩,⟨Z721,Z1765,(R u121 Z2937 121),(R (R Z4025 u20 20) u112 112)⟩,⟨Z955,(R u101 Z1997 101),Z3488,Z4119⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4145 u124 124),Z35,Z35⟩,Z1025,(R u57 Z2080 57),Z3574⟩,⟨Z403,(R u57 Z1239 57),Z2382,Z3821⟩,⟨Z528,(R u126 Z1545 126),(R u36 Z2664 36),Z3948⟩,⟨(R u15 Z782 15),(R (R u36 Z1839 36) u44 44),(R u128 (R u126 Z3200 126) 128),(R Z4050 u96 96)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1066 85),(R Z2166 u122 122),Z3620⟩,⟨Z459,(R (R Z1314 u28 28) u58 58),Z2488,Z3861⟩,⟨(R (R Z588 u28 28) u44 44),(R (R Z1628 u28 28) u64 64),(R Z2778 u62 62),(R Z3988 u96 96)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R u101 (R Z1904 u69 69) 101),Z3331,(R Z4071 u96 96)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1108 85),Z2220,Z3680⟩,⟨Z480,(R Z1388 u92 92),Z2580,Z3905⟩,⟨Z654,(R u36 Z1724 36),Z2863,Z4008⟩,⟨Z921,(R u37 Z1960 37),Z3432,Z4092⟩⟩,⟨⟨Z181,(R u85 Z1158 85),(R Z2325 u125 125),Z3761⟩,⟨Z504,(R u85 Z1490 85),Z2632,Z3929⟩,⟨(R u15 Z727 15),(R u36 Z1773 36),(R u121 Z2944 121),(R Z4029 u20 20)⟩,⟨Z967,(R u36 Z2016 36),Z3496,Z4125⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4130 u124 124),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z972,Z2025,Z3506⟩,⟨Z287,(R u85 Z1169 85),Z2340,Z3776⟩,⟨(R u15 Z513 15),Z1511,Z2646,Z3934⟩,⟨(R u15 Z737 15),Z1791,(R u121 Z3039 121),Z4036⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4154 u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1038,(R u121 Z2106 121),Z3589⟩,⟨(R u1 Z411 1),(R u121 Z1265 121),(R u15 Z2391 15),Z3828⟩,⟨Z541,Z1558,(R u37 (R u21 Z2710 21) 37),Z3954⟩,⟨(R u15 Z787 15),(R u37 Z1879 37),(R u127 Z3257 127),Z4057⟩⟩,⟨⟨(R u1 Z91 1),Z1076,(R (R Z2191 u44 44) u59 59),Z3653⟩,⟨Z469,(R Z1339 u122 122),Z2541,Z3868⟩,⟨Z595,Z1659,(R Z2802 u120 120),Z3996⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1910 37),Z3341,(R (R Z4076 u96 96) u124 124)⟩⟩,⟨⟨Z141,Z1129,(R (R (R Z2274 u100 100) u112 112) u124 124),Z3724⟩,⟨Z491,Z1393,(R Z2592 u122 122),Z3913⟩,⟨Z684,Z1732,(R Z2884 u64 64),(R Z4017 u20 20)⟩,⟨Z927,(R u37 Z1972 37),Z3439,(R Z4097 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4136 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,Z983,Z2031,Z3522⟩,⟨(R Z323 u5 5),Z1182,(R Z2353 u62 62),Z3792⟩,⟨(R u15 Z518 15),(R Z1524 u62 62),(R u36 Z2650 36),Z3941⟩,⟨(R u15 Z747 15),Z1811,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),(R Z4041 u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4162 u120 120) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1046 21),Z2135,Z3613⟩,⟨(R u65 Z437 65),(R u121 Z1277 121),(R u127 Z2425 127),Z3832⟩,⟨Z548,(R u15 Z1570 15),(R u101 (R u85 Z2736 85) 101),(R Z3981 u20 20)⟩,⟨Z793,(R u101 Z1891 101),Z3319,(R Z4061 u120 120)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1081 21),Z2201,Z3660⟩,⟨Z473,(R (R Z1364 u28 28) u59 59),Z2560,Z3895⟩,⟨(R Z614 u92 92),(R u37 (R u1 Z1678 1) 37),(R Z2830 u63 63),(R Z4000 u112 112)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1935 101),Z3384,Z4084⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1133 21),(R u37 Z2281 37),Z3746⟩,⟨Z497,(R u21 Z1455 21),(R Z2615 u59 59),Z3920⟩,⟨Z700,Z1758,(R u57 Z2928 57),(R Z4021 u20 20)⟩,⟨Z934,(R u101 Z1988 101),Z3460,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1016,(R u57 Z2070 57),Z3569⟩,⟨Z400,Z1214,(R u126 Z2372 126),Z3816⟩,⟨Z522,(R u126 Z1536 126),Z2658,Z3945⟩,⟨(R u15 Z778 15),(R u36 Z1822 36),(R u57 Z3124 57),Z4045⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1062 85),(R (R Z2143 u44 44) u58 58),Z3617⟩,⟨(R u65 Z449 65),(R (R Z1310 u28 28) u58 58),(R (R Z2458 u44 44) u64 64),Z3858⟩,⟨(R Z560 u79 79),Z1608,Z2765,Z3985⟩,⟨Z814,(R u101 Z1896 101),Z3325,(R Z4068 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1104 85),Z2217,Z3666⟩,⟨Z477,Z1379,(R Z2567 u58 58),Z3901⟩,⟨(R u15 Z621 15),(R u101 (R u65 Z1704 65) 101),Z2851,Z4004⟩,⟨(R Z904 u20 20),(R u101 Z1941 101),Z3412,Z4089⟩⟩,⟨⟨Z175,(R u21 Z1144 21),(R u101 Z2311 101),Z3758⟩,⟨Z501,(R u85 Z1478 85),Z2626,Z3924⟩,⟨Z722,(R u36 Z1770 36),(R u121 Z2938 121),(R Z4026 u20 20)⟩,⟨Z956,(R u101 Z1999 101),Z3489,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4148,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1027,(R u121 Z2093 121),Z3575⟩,⟨Z404,(R u57 Z1242 57),Z2383,Z3823⟩,⟨(R u15 Z529 15),(R u126 Z1546 126),Z2677,Z3950⟩,⟨(R u15 Z783 15),(R (R u36 Z1842 36) u44 44),(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4052⟩⟩,⟨⟨Z87,(R u85 Z1068 85),(R Z2167 u122 122),Z3644⟩,⟨Z460,Z1331,(R u57 Z2490 57),Z3862⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1629 u28 28) u64 64),(R u126 Z2796 126),Z3990⟩,⟨Z830,Z1905,Z3333,(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1109 85),Z2221,Z3708⟩,⟨Z484,(R Z1389 u92 92),Z2586,Z3907⟩,⟨(R (R Z665 u69 69) u79 79),(R u36 Z1726 36),Z2875,(R Z4009 u120 120)⟩,⟨Z922,(R u37 Z1961 37),Z3433,Z4093⟩⟩,⟨⟨Z184,(R u85 Z1159 85),Z2329,Z3762⟩,⟨Z505,(R Z1496 u125 125),Z2641,Z3930⟩,⟨(R u15 Z729 15),(R u36 Z1774 36),(R (R (R u121 Z2945 121) u122 122) u125 125),(R (R Z4030 u20 20) u120 120)⟩,⟨Z968,(R u36 Z2017 36),Z3498,Z4126⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4133 u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,Z979,(R u36 Z2028 36),Z3517⟩,⟨Z288,(R u85 Z1170 85),Z2342,Z3780⟩,⟨Z515,Z1512,Z2647,Z3935⟩,⟨(R u15 Z743 15),Z1808,(R u121 Z3040 121),Z4037⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4155 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1039 u92 92),(R u121 Z2109 121),Z3602⟩,⟨(R u1 Z417 1),(R u121 Z1268 121),(R u15 Z2395 15),Z3829⟩,⟨Z542,(R u15 Z1559 15),(R u37 (R u21 Z2716 21) 37),Z3956⟩,⟨Z789,(R u37 (R Z1888 u5 5) 37),(R u127 (R Z3263 u125 125) 127),Z4058⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1077 21),(R (R Z2193 u44 44) u59 59),Z3654⟩,⟨Z470,(R (R Z1340 u92 92) u122 122),Z2547,Z3871⟩,⟨Z609,(R u37 (R u1 Z1666 1) 37),Z2806,Z3997⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1911 37),Z3351,Z4081⟩⟩,⟨⟨(R u36 Z148 36),(R u21 Z1130 21),(R (R (R Z2275 u100 100) u112 112) u124 124),Z3742⟩,⟨Z492,Z1447,(R Z2593 u122 122),(R Z3914 u120 120)⟩,⟨Z690,Z1755,(R Z2885 u64 64),(R Z4018 u20 20)⟩,⟨Z928,Z1983,Z3447,(R Z4098 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4137 u112 112) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z984,(R (R (R Z2058 u100 100) u112 112) u120 120),Z3524⟩,⟨Z332,Z1191,(R Z2354 u62 62),Z3810⟩,⟨(R u15 Z519 15),(R Z1525 u62 62),Z2652,Z3942⟩,⟨(R u15 Z748 15),(R Z1813 u100 100),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4042⟩⟩,⟨⟨(R u65 Z64 65),(R u21 (R Z1059 u5 5) 21),(R (R Z2138 u44 44) u58 58),Z3614⟩,⟨(R u65 Z441 65),Z1282,(R (R Z2430 u79 79) u112 112),Z3833⟩,⟨Z554,(R u127 Z1592 127),(R u101 (R u85 Z2742 85) 101),(R Z3982 u20 20)⟩,⟨Z794,(R u101 Z1892 101),Z3321,(R Z4062 u124 124)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1083 21),Z2203,Z3661⟩,⟨Z474,(R (R Z1365 u28 28) u59 59),(R Z2562 u58 58),Z3898⟩,⟨(R Z615 u92 92),(R u101 (R u65 Z1692 65) 101),(R Z2832 u63 63),Z4001⟩,⟨Z883,(R u101 Z1936 101),Z3388,(R Z4085 u112 112)⟩⟩,⟨⟨(R Z162 u20 20),(R u21 Z1140 21),(R u37 Z2284 37),Z3747⟩,⟨Z498,(R u21 Z1456 21),(R Z2616 u59 59),Z3921⟩,⟨Z718,(R Z1760 u100 100),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4023 u20 20)⟩,⟨Z936,(R u101 Z1995 101),Z3465,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4143,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u57 Z2074 57),Z3570⟩,⟨Z401,Z1220,(R u126 Z2374 126),Z3817⟩,⟨(R u15 Z524 15),Z1543,(R u36 Z2659 36),(R Z3946 u96 96)⟩,⟨(R u15 Z780 15),(R u36 Z1825 36),(R (R Z3129 u62 62) u63 63),(R Z4046 u120 120)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1064 85),Z2152,Z3618⟩,⟨(R u65 Z450 65),(R (R Z1311 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3859⟩,⟨(R Z564 u79 79),Z1609,Z2766,Z3986⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u101 Z1898 101),Z3327,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1106 85),Z2218,Z3668⟩,⟨Z478,Z1381,Z2573,Z3902⟩,⟨(R Z643 u5 5),Z1712,(R u127 Z2852 127),Z4006⟩,⟨(R Z906 u20 20),Z1958,Z3417,Z4090⟩⟩,⟨⟨Z178,(R u85 Z1156 85),(R u101 Z2313 101),Z3759⟩,⟨Z502,(R u85 Z1481 85),Z2627,(R Z3925 u96 96)⟩,⟨Z723,(R u36 Z1771 36),(R u121 Z2942 121),(R Z4027 u20 20)⟩,⟨(R Z957 u20 20),(R u101 Z2000 101),Z3491,(R Z4121 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4149,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1031,(R u121 Z2096 121),Z3577⟩,⟨Z405,(R u57 Z1245 57),(R u15 Z2386 15),Z3824⟩,⟨(R u15 Z530 15),Z1553,(R (R (R Z2694 u100 100) u120 120) u124 124),Z3951⟩,⟨(R u15 Z784 15),(R (R u36 Z1843 36) u44 44),(R u128 (R u127 Z3245 127) 128),Z4054⟩⟩,⟨⟨Z88,(R u85 Z1069 85),(R Z2168 u122 122),Z3645⟩,⟨Z462,(R (R Z1336 u92 92) u122 122),Z2511,Z3863⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1630 u64 64),(R u126 Z2797 126),Z3991⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1906 37),Z3335,(R Z4073 u96 96)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1111 85),Z2222,Z3716⟩,⟨Z486,(R Z1390 u92 92),(R Z2588 u122 122),Z3908⟩,⟨(R (R Z670 u69 69) u79 79),(R u36 Z1727 36),(R Z2880 u64 64),(R Z4010 u120 120)⟩,⟨Z923,(R u37 Z1962 37),Z3434,Z4094⟩⟩,⟨⟨(R Z189 u100 100),(R u85 Z1166 85),Z2330,Z3763⟩,⟨Z506,Z1500,Z2642,(R Z3931 u112 112)⟩,⟨(R u15 Z730 15),(R u36 Z1775 36),(R u127 (R u121 Z3036 121) 127),(R (R Z4031 u20 20) u124 124)⟩,⟨Z969,Z2019,Z3500,Z4127⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4134 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,Z980,(R u36 Z2029 36),Z3519⟩,⟨(R Z296 u69 69),(R u85 Z1171 85),Z2344,Z3784⟩,⟨Z516,Z1514,Z2648,(R Z3936 u120 120)⟩,⟨(R u15 Z745 15),Z1809,(R u121 Z3041 121),Z4039⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4156 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1040 u92 92),Z2112,Z3603⟩,⟨Z429,(R u121 Z1271 121),(R u15 Z2400 15),Z3830⟩,⟨Z546,(R u15 Z1561 15),(R u37 (R u21 Z2719 21) 37),(R Z3957 u120 120)⟩,⟨Z790,(R u101 Z1889 101),Z3317,Z4059⟩⟩,⟨⟨(R u1 Z99 1),(R u21 Z1078 21),(R (R Z2194 u44 44) u59 59),Z3656⟩,⟨Z471,Z1341,Z2548,Z3875⟩,⟨(R Z612 u92 92),(R u37 (R u1 Z1672 1) 37),Z2812,Z3998⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1913 37),Z3352,Z4082⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1131 21),Z2276,Z3743⟩,⟨Z495,(R u21 Z1449 21),Z2594,(R Z3915 u124 124)⟩,⟨Z692,Z1756,(R u57 Z2926 57),(R (R Z4019 u20 20) u96 96)⟩,⟨Z929,(R u101 Z1985 101),Z3449,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4138 u112 112) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,Z985,Z2064,Z3525⟩,⟨(R (R Z352 u69 69) u79 79),Z1197,(R u126 Z2361 126),Z3813⟩,⟨Z520,Z1532,(R u36 Z2653 36),(R Z3943 u20 20)⟩,⟨(R u15 Z749 15),(R Z1814 u100 100),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4043⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1060 85),(R (R Z2140 u44 44) u58 58),Z3615⟩,⟨(R u65 Z443 65),Z1288,Z2439,Z3835⟩,⟨Z558,(R u127 Z1597 127),(R u101 (R u85 Z2745 85) 101),Z3983⟩,⟨Z796,(R u101 Z1894 101),Z3322,(R Z4065 u96 96)⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1085 21),Z2211,Z3663⟩,⟨Z475,(R (R Z1366 u28 28) u59 59),(R Z2563 u58 58),Z3899⟩,⟨(R Z616 u92 92),(R u101 (R u65 Z1698 65) 101),(R u127 Z2849 127),Z4002⟩,⟨Z901,(R u101 Z1937 101),Z3390,(R Z4086 u112 112)⟩⟩,⟨⟨Z172,(R u21 Z1142 21),(R u37 Z2285 37),Z3749⟩,⟨Z499,Z1470,(R Z2618 u59 59),(R Z3922 u20 20)⟩,⟨Z719,(R Z1761 u100 100),(R u121 Z2936 121),(R Z4024 u20 20)⟩,⟨Z954,(R u101 Z1996 101),Z3467,Z4118⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4144 u120 120),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,(R u57 Z2076 57),Z3572⟩,⟨Z402,Z1235,(R u126 Z2375 126),Z3820⟩,⟨(R u15 Z525 15),(R u126 Z1544 126),(R u36 Z2661 36),Z3947⟩,⟨(R u15 Z781 15),(R u36 Z1828 36),(R u128 (R u126 Z3199 126) 128),(R Z4047 u124 124)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1065 85),(R Z2164 u122 122),Z3619⟩,⟨Z455,(R (R Z1312 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3860⟩,⟨Z565,Z1620,(R Z2777 u62 62),(R Z3987 u96 96)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u101 Z1901 101),Z3328,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1107 85),Z2219,Z3670⟩,⟨Z479,Z1384,Z2579,(R Z3903 u96 96)⟩,⟨Z651,(R u36 Z1723 36),(R Z2855 u120 120),Z4007⟩,⟨Z920,(R u37 Z1959 37),Z3420,Z4091⟩⟩,⟨⟨Z179,(R u85 Z1157 85),(R u101 Z2320 101),Z3760⟩,⟨Z503,(R u85 Z1487 85),Z2630,Z3927⟩,⟨(R u15 Z725 15),(R u36 Z1772 36),(R u121 Z2943 121),(R Z4028 u20 20)⟩,⟨(R Z959 u20 20),Z2011,Z3495,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4150 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1036 u92 92),(R u121 Z2100 121),Z3578⟩,⟨Z406,(R u57 Z1248 57),Z2387,Z3825⟩,⟨(R u15 Z531 15),Z1554,(R (R (R Z2699 u100 100) u120 120) u124 124),(R Z3952 u112 112)⟩,⟨(R u15 Z785 15),(R (R u36 Z1844 36) u44 44),(R u128 (R u127 Z3246 127) 128),Z4055⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1073 85),(R Z2169 u122 122),Z3649⟩,⟨Z463,(R (R Z1337 u92 92) u122 122),(R u121 Z2516 121),Z3864⟩,⟨(R (R Z591 u28 28) u44 44),(R (R Z1631 u28 28) u64 64),Z2798,Z3992⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1907 37),Z3337,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1112 85),Z2253,Z3721⟩,⟨Z488,(R Z1391 u92 92),(R Z2589 u122 122),(R Z3909 u112 112)⟩,⟨Z671,(R u36 Z1728 36),(R Z2881 u64 64),(R Z4011 u124 124)⟩,⟨Z924,(R u37 Z1969 37),Z3436,(R Z4095 u120 120)⟩⟩,⟨⟨Z284,(R u85 Z1167 85),Z2333,Z3764⟩,⟨Z507,Z1501,Z2644,Z3932⟩,⟨(R u15 Z731 15),Z1782,(R u127 (R u121 Z3037 121) 127),Z4034⟩,⟨Z970,(R u36 Z2022 36),Z3501,Z4128⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
