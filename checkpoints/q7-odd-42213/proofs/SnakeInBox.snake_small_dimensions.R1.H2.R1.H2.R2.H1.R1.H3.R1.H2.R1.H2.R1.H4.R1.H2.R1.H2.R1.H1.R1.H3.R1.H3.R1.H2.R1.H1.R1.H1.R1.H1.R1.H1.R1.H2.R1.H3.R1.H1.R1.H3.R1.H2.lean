import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2341952 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 5704933395) (lf 3416479) (lf 141838207991812)) (node (lf 1761431) (lf 12839492372788973043788) (lf 3424615) (lf 1761431)) (node (lf 11611185293) (lf 1908841) (lf 11611185293) (lf 11611185293)) (node (lf 175925887369248) (lf 2105577) (lf 175925887369248) (lf 175925887369248))) (node (node (lf 1543577607) (lf 121510330785989) (lf 3162411) (lf 1543577607)) (node (lf 12684845197) (lf 69825498701915) (lf 3441021) (lf 12684845197)) (node (lf 401425) (lf 16980484269) (lf 401425) (lf 401425)) (node (lf 181425459019852) (lf 1144052860663316666) (lf 181425459019852) (lf 181425459019852))) (node (node (lf 9731956871) (lf 122610110881991) (lf 3547567) (lf 9731956871)) (node (lf 1318945) (lf 17114587355) (lf 1835104) (lf 1318945)) (node (lf 1564839) (lf 140203773452463) (lf 1564839) (lf 1564839)) (node (lf 15906480269) (lf 1720444884832075838) (lf 15906480269) (lf 15906480269))) (node (node (lf 1220629) (lf 16846135515) (lf 3539285) (lf 1220629)) (node (lf 6912532487) (lf 9445746396616225063072) (lf 139654083887216) (lf 6912532487)) (node (lf 16980091067) (lf 8892402629997261095088) (lf 16980091067) (lf 16980091067)) (node (lf 1712209) (lf 17249067249) (lf 1712209) (lf 1712209)))) (node (node (node (lf 9798992004) (lf 14698586323) (lf 3383707) (lf 9798992004)) (node (lf 2214780937) (lf 14832853205) (lf 3375473) (lf 2214780937)) (node (lf 4228259887) (lf 16175145191) (lf 4228259887) (lf 4228259887)) (node (lf 13758931077) (lf 2056315) (lf 13758931077) (lf 13758931077))) (node (node (lf 13355835527) (lf 990910679573217428) (lf 3375413) (lf 13355835527)) (node (lf 990879889287708812) (lf 69825364451415) (lf 3383707) (lf 990879889287708812)) (node (lf 131953275027628) (lf 1957999) (lf 131953275027628) (lf 131953275027628)) (node (lf 14631420108) (lf 1711436586065559612) (lf 14631420108) (lf 14631420108))) (node (node (lf 44533509398537) (lf 999917878962176150) (lf 3162443) (lf 44533509398537)) (node (lf 1319057) (lf 17114587343) (lf 2080894) (lf 1319057)) (node (lf 12819341499) (lf 1144045712428351662) (lf 12819341499) (lf 12819341499)) (node (lf 6375989319) (lf 141304358985951) (lf 6375989319) (lf 6375989319))) (node (node (lf 5704425477) (lf 14698569883) (lf 3490135) (lf 5704425477)) (node (lf 1333091880531165192) (lf 129757943185572) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 8523341883) (lf 1007699) (lf 8523341883) (lf 8523341883)) (node (lf 12396716465226540220432) (lf 17249050849) (lf 12396716465226540220432) (lf 12396716465226540220432)))) (node (node (node (lf 9463472261) (lf 14698569875) (lf 3473689) (lf 9463472261)) (node (lf 153933775552520) (lf 15101305037) (lf 3506545) (lf 153933775552520)) (node (lf 16040452239) (lf 68727060930605) (lf 16040452239) (lf 16040452239)) (node (lf 56630687948871) (lf 8523833435) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 73735) (lf 1761367) (lf 3506485) (lf 73735)) (node (lf 990895282853150860) (lf 15101321435) (lf 3539327) (lf 990895282853150860)) (node (lf 1532083) (lf 69826572574767) (lf 1532083) (lf 1532083)) (node (lf 7315497029) (lf 141304224653533) (lf 7315497029) (lf 7315497029))) (node (node (lf 7674638256168252850316) (lf 123709622509781) (lf 3342667) (lf 7674638256168252850316)) (node (lf 1351717) (lf 1585320401457348640) (lf 139652204838996) (lf 1351717)) (node (lf 16845856923) (lf 13577312605488510795824) (lf 16845856923) (lf 16845856923)) (node (lf 16040730831) (lf 1153061709118554334) (lf 16040730831) (lf 16040730831))) (node (node (lf 1237015) (lf 53332555817045) (lf 3375457) (lf 1237015)) (node (lf 163831125229612) (lf 13208364209916567142438) (lf 163831125229612) (lf 163831125229612)) (node (lf 17114325179) (lf 679987) (lf 17114325179) (lf 17114325179)) (node (lf 123709085556881) (lf 3187075) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 13221601413) (lf 1531274456545771540) (lf 3408169) (lf 13221601413)) (node (lf 14698111123) (lf 16980353237) (lf 3187075) (lf 14698111123)) (node (lf 7583703087) (lf 16175177933) (lf 7583703087) (lf 7583703087)) (node (lf 127007486173319) (lf 16980598971) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 9731940485) (lf 1540278906820018198) (lf 3408193) (lf 9731940485)) (node (lf 999903581619568790) (lf 15101321423) (lf 131951059927056) (lf 999903581619568790)) (node (lf 169328817618964) (lf 132507192058063) (lf 169328817618964) (lf 169328817618964)) (node (lf 14832738501) (lf 1139548160517701820) (lf 14832738501) (lf 14832738501))) (node (node (lf 10134659219) (lf 123159866687700) (lf 3391829) (lf 10134659219)) (node (lf 11611185285) (lf 123709890961569) (lf 138553498501216) (lf 11611185285)) (node (lf 8389107771) (lf 132507192107185) (lf 8389107771) (lf 8389107771)) (node (lf 13893165199) (lf 1148555359906676926) (lf 13893165199) (lf 13893165199))) (node (node (lf 14429642899) (lf 68725987057749) (lf 3514795) (lf 14429642899)) (node (lf 1417261) (lf 1071984270166999238) (lf 1417261) (lf 1417261)) (node (lf 17114325167) (lf 1859795) (lf 17114325167) (lf 17114325167)) (node (lf 1008921229322190992) (lf 3252619) (lf 1008921229322190992) (lf 1008921229322190992))))) (node (node (node (node (lf 1106053) (lf 6107619411) (lf 3449251) (lf 1106053)) (node (lf 14429642887) (lf 139103322218715) (lf 3178861) (lf 14429642887)) (node (lf 15906218149) (lf 7584161895) (lf 15906218149) (lf 15906218149)) (node (lf 1613893) (lf 2105561) (lf 1613893) (lf 1613893))) (node (node (lf 4764803079) (lf 121510599237829) (lf 3244331) (lf 4764803079)) (node (lf 14832328845) (lf 53332690001999) (lf 3506557) (lf 14832328845)) (node (lf 925745) (lf 15906480301) (lf 925745) (lf 925745)) (node (lf 1695949) (lf 2072701) (lf 1695949) (lf 1695949))) (node (node (lf 11745239183) (lf 122609976631495) (lf 3178821) (lf 11745239183)) (node (lf 270353) (lf 140202699579599) (lf 1884262) (lf 270353)) (node (lf 1564823) (lf 140203773255855) (lf 1564823) (lf 1564823)) (node (lf 8707854109071898083468) (lf 1720444884831944766) (lf 8707854109071898083468) (lf 8707854109071898083468))) (node (node (lf 172051) (lf 14967070931) (lf 3359063) (lf 172051)) (node (lf 15503581351) (lf 1892579) (lf 139654889193596) (lf 15503581351)) (node (lf 16980091053) (lf 9445818464106941382832) (lf 16980091053) (lf 16980091053)) (node (lf 62128917192783) (lf 17249067233) (lf 62128917192783) (lf 62128917192783)))) (node (node (node (lf 1089541) (lf 14295916691) (lf 3375385) (lf 1089541)) (node (lf 2214764553) (lf 16980353243) (lf 3408241) (lf 2214764553)) (node (lf 7449600047) (lf 1974505) (lf 7449600047) (lf 7449600047)) (node (lf 14295801989) (lf 8523849851) (lf 14295801989) (lf 14295801989))) (node (node (lf 13355901063) (lf 972894631594852500) (lf 3391797) (lf 13355901063)) (node (lf 990895282853200020) (lf 69825364418639) (lf 3408255) (lf 990895282853200020)) (node (lf 1466419) (lf 69826572574823) (lf 1466419) (lf 1466419)) (node (lf 1679437) (lf 1711436585126035516) (lf 1679437) (lf 1679437))) (node (node (lf 6493974569610265067656) (lf 972895731106496662) (lf 3244363) (lf 6493974569610265067656)) (node (lf 1843361) (lf 9371954918371161194702) (lf 117661971955796) (lf 1843361)) (node (lf 12685107355) (lf 1974385) (lf 12685107355) (lf 12685107355)) (node (lf 100949364644900102929432590) (lf 141304358887647) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 696341) (lf 16846119067) (lf 3539287) (lf 696341)) (node (lf 1333122667527847944) (lf 127558517031076) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 8523341871) (lf 1007667) (lf 8523341871) (lf 8523341871)) (node (lf 123709085573265) (lf 17248952545) (lf 123709085573265) (lf 123709085573265)))) (node (node (node (lf 11074084997) (lf 981902380739747986) (lf 3490073) (lf 11074084997)) (node (lf 153933775536136) (lf 16980386013) (lf 3539313) (lf 153933775536136)) (node (lf 1450033) (lf 1639371844329504812) (lf 1450033) (lf 1450033)) (node (lf 56630687883271) (lf 8523833403) (lf 56630687883271) (lf 56630687883271))) (node (node (lf 73733) (lf 52232641372183) (lf 3522869) (lf 73733)) (node (lf 14966595727) (lf 140202833862871) (lf 1179664) (lf 14966595727)) (node (lf 1466515) (lf 69826438291535) (lf 1466515) (lf 1466515)) (node (lf 7315628109) (lf 1153060609606910172) (lf 7315628109) (lf 7315628109))) (node (node (lf 7674638256168252850312) (lf 14564384981) (lf 3359055) (lf 7674638256168252850312)) (node (lf 368677) (lf 1585320401457250336) (lf 123159664394326) (lf 368677)) (node (lf 9224227824150620029082) (lf 13577312605488242360368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14027448463) (lf 1153061709118554302) (lf 14027448463) (lf 14027448463))) (node (node (lf 5838659603) (lf 68725987057755) (lf 3408225) (lf 5838659603)) (node (lf 1433773) (lf 128108608413863) (lf 1433773) (lf 1433773)) (node (lf 1564847) (lf 2056419) (lf 1564847) (lf 1564847)) (node (lf 132505178579089) (lf 3195139) (lf 132505178579089) (lf 132505178579089)))) (node (node (node (lf 11074183301) (lf 1531270608053633044) (lf 3424553) (lf 11074183301)) (node (lf 12550627475) (lf 16980353229) (lf 3375485) (lf 12550627475)) (node (lf 401453) (lf 16175177901) (lf 401453) (lf 401453)) (node (lf 127008023044231) (lf 17114816731) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 11611021453) (lf 1540282755446259734) (lf 3440961) (lf 11611021453)) (node (lf 999903581619568782) (lf 17114603743) (lf 139647641436176) (lf 999903581619568782)) (node (lf 169328146415636) (lf 132507192058031) (lf 169328146415636) (lf 169328146415636)) (node (lf 15906480325) (lf 1153060608667254972) (lf 15906480325) (lf 15906480325))) (node (node (lf 10403094675) (lf 6376104027) (lf 3424597) (lf 10403094675)) (node (lf 11544076420) (lf 8302034753247350751392) (lf 139653010145376) (lf 11544076420)) (node (lf 499757) (lf 141303419347121) (lf 499757) (lf 499757)) (node (lf 16040845519) (lf 17249067261) (lf 16040845519) (lf 16040845519))) (node (node (lf 14429642899) (lf 68725987057741) (lf 3539297) (lf 14429642899)) (node (lf 3288703013) (lf 1071984270166999206) (lf 3288703013) (lf 3288703013)) (node (lf 175926021685296) (lf 1859763) (lf 175926021685296) (lf 175926021685296)) (node (lf 1728595) (lf 3293443) (lf 1728595) (lf 1728595))))) (node (node (node (node (lf 1204357) (lf 5839151123) (lf 3514795) (lf 1204357)) (node (lf 2214780949) (lf 15101305051) (lf 3342701) (lf 2214780949)) (node (lf 15906349229) (lf 16175145191) (lf 15906349229) (lf 15906349229)) (node (lf 178125984538628) (lf 1908953) (lf 178125984538628) (lf 178125984538628))) (node (node (lf 11208302727) (lf 119311307415701) (lf 3309867) (lf 11208302727)) (node (lf 12684894357) (lf 69825498701911) (lf 3539325) (lf 12684894357)) (node (lf 7583703057) (lf 139104127393965) (lf 7583703057) (lf 7583703057)) (node (lf 1794253) (lf 1711436586065690716) (lf 1794253) (lf 1794253))) (node (node (lf 13892722831) (lf 118211661586583) (lf 3293509) (lf 13892722831)) (node (lf 794657) (lf 14967038159) (lf 1966192) (lf 794657)) (node (lf 1368215) (lf 1080995317645164718) (lf 1368215) (lf 1368215)) (node (lf 1695823) (lf 1720444884026638398) (lf 1695823) (lf 1695823))) (node (node (lf 5704425491) (lf 16846151899) (lf 3408215) (lf 5704425491)) (node (lf 15503515783) (lf 15906709701) (lf 15503515783) (lf 15503515783)) (node (lf 138551150198956) (lf 9445818463007429755056) (lf 138551150198956) (lf 138551150198956)) (node (lf 62128917192781) (lf 141304358904033) (lf 62128917192781) (lf 62128917192781)))) (node (node (node (lf 4630585349) (lf 14698602707) (lf 3408153) (lf 4630585349)) (node (lf 153933775552532) (lf 139103322218709) (lf 3457393) (lf 153933775552532)) (node (lf 16040452263) (lf 1941613) (lf 16040452263) (lf 16040452263)) (node (lf 116561924366468) (lf 8389615707) (lf 116561924366468) (lf 116561924366468))) (node (node (lf 13356032135) (lf 990909030104334484) (lf 3424565) (lf 13356032135)) (node (lf 990895282853200012) (lf 123710025195735) (lf 3441023) (lf 990895282853200012)) (node (lf 483379) (lf 62129856897103) (lf 483379) (lf 483379)) (node (lf 6241787981) (lf 141304224768237) (lf 6241787981) (lf 6241787981))) (node (node (lf 7674566190327676371080) (lf 999917878962077846) (lf 3260747) (lf 7674566190327676371080)) (node (lf 15100813457) (lf 1843297) (lf 123159530176596) (lf 15100813457)) (node (lf 16845873339) (lf 62129856946257) (lf 16845873339) (lf 16845873339)) (node (lf 14027448519) (lf 140204578824415) (lf 14027448519) (lf 14027448519))) (node (node (lf 14295408787) (lf 9224371956933029675162) (lf 3277149) (lf 14295408787)) (node (lf 1333122667527831560) (lf 13208364209916567371846) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1432213954964701230) (lf 811091) (lf 1432213954964701230) (lf 1432213954964701230)) (node (lf 132505178595473) (lf 1157564759124345056) (lf 132505178595473) (lf 132505178595473)))) (node (node (node (lf 13221568645) (lf 1744981) (lf 3522841) (lf 13221568645)) (node (lf 1532059) (lf 139103053717709) (lf 3252619) (lf 1532059)) (node (lf 401455) (lf 1639378441399271468) (lf 401455) (lf 401455)) (node (lf 1468229558850871302) (lf 17114833147) (lf 1468229558850871302) (lf 1468229558850871302))) (node (node (lf 139273) (lf 1540282755446358086) (lf 3211583) (lf 139273)) (node (lf 855771900466610318) (lf 15101321431) (lf 117657408552976) (lf 855771900466610318)) (node (lf 4093943829) (lf 69826438291503) (lf 4093943829) (lf 4093943829)) (node (lf 14027432133) (lf 1153060609606910140) (lf 14027432133) (lf 14027432133))) (node (node (lf 7674638256168252833928) (lf 15101272279) (lf 3178833) (lf 7674638256168252833928)) (node (lf 303109) (lf 1585320401323032608) (lf 138552827412566) (lf 303109)) (node (lf 1548349) (lf 13577312604388730732592) (lf 1548349) (lf 1548349)) (node (lf 14966972615) (lf 1153061709118423230) (lf 14966972615) (lf 14966972615))) (node (node (lf 5838659591) (lf 68725718605909) (lf 3473761) (lf 5838659591)) (node (lf 1532077) (lf 127008828350631) (lf 1532077) (lf 1532077)) (node (lf 17114325167) (lf 2056403) (lf 17114325167) (lf 17114325167)) (node (lf 132506252353681) (lf 3219847) (lf 132506252353681) (lf 132506252353681)))) (node (node (node (lf 13221666949) (lf 1531274456545656852) (lf 3457321) (lf 13221666949)) (node (lf 10805797013) (lf 1826911) (lf 3391869) (lf 10805797013)) (node (lf 3288702993) (lf 139104396091597) (lf 3288702993) (lf 3288702993)) (node (lf 117661570228358) (lf 17114816699) (lf 117661570228358) (lf 117661570228358))) (node (node (lf 13758505101) (lf 122610110882003) (lf 3506497) (lf 13758505101)) (node (lf 999903581619536014) (lf 140202699612375) (lf 1736788) (lf 999903581619536014)) (node (lf 169328817504276) (lf 140203907735759) (lf 169328817504276) (lf 169328817504276)) (node (lf 13758931085) (lf 2089087) (lf 13758931085) (lf 13758931085))) (node (node (lf 14161240211) (lf 6376087635) (lf 3473749) (lf 14161240211)) (node (lf 1368103) (lf 9445746397716005191840) (lf 131956831289446) (lf 1368103)) (node (lf 1024061) (lf 9445818464107210014928) (lf 1024061) (lf 1024061)) (node (lf 14966972559) (lf 141304359002353) (lf 14966972559) (lf 14966972559))) (node (node (lf 1237127) (lf 68725718556749) (lf 3359079) (lf 1237127)) (node (lf 11879686309) (lf 1044962122311188646) (lf 11879686309) (lf 11879686309)) (node (lf 175926021685280) (lf 1728691) (lf 175926021685280) (lf 175926021685280)) (node (lf 5839167571) (lf 3326211) (lf 5839167571) (lf 5839167571))))) (node (node (node (node (lf 1204359) (lf 14430150867) (lf 3547567) (lf 1204359)) (node (lf 1543675913) (lf 139103053766869) (lf 3285391) (lf 1543675913)) (node (lf 1433647) (lf 1908967) (lf 1433647) (lf 1433647)) (node (lf 14295867589) (lf 17181769944) (lf 14295867589) (lf 14295867589))) (node (node (lf 13355786375) (lf 990910679573217476) (lf 3326251) (lf 13355786375)) (node (lf 846764701211852940) (lf 69825498701903) (lf 3359103) (lf 846764701211852940)) (node (lf 132503030849681) (lf 1135039063399170220) (lf 132503030849681) (lf 132503030849681)) (node (lf 1794255) (lf 1711436586065690684) (lf 1794255) (lf 1794255))) (node (node (lf 13892968591) (lf 999917878962176198) (lf 3227975) (lf 13892968591)) (node (lf 6509830161) (lf 17114587351) (lf 2064508) (lf 6509830161)) (node (lf 104465551376534) (lf 1144046262788145326) (lf 104465551376534) (lf 104465551376534)) (node (lf 5436465223) (lf 141304358985967) (lf 5436465223) (lf 5436465223))) (node (node (lf 172037) (lf 14967070875) (lf 3424599) (lf 172037)) (node (lf 3288637449) (lf 129757943185604) (lf 3288637449) (lf 3288637449)) (node (lf 1564735) (lf 1007715) (lf 1564735) (lf 1564735)) (node (lf 62128917192721) (lf 17249050865) (lf 62128917192721) (lf 62128917192721)))) (node (node (node (lf 4630814725) (lf 14430134419) (lf 3424537) (lf 4630814725)) (node (lf 153933104447496) (lf 15101305045) (lf 3482023) (lf 153933104447496)) (node (lf 16040583343) (lf 68727060930637) (lf 16040583343) (lf 16040583343)) (node (lf 1630279) (lf 8389615675) (lf 1630279) (lf 1630279))) (node (node (lf 1122313) (lf 990910679573102740) (lf 3473717) (lf 1122313)) (node (lf 990895282450497676) (lf 140202833862875) (lf 3506559) (lf 990895282450497676)) (node (lf 417811) (lf 69826572574799) (lf 417811) (lf 417811)) (node (lf 6241755205) (lf 141304224768221) (lf 6241755205) (lf 6241755205))) (node (node (lf 7674638247921714299016) (lf 999917328870719638) (lf 3293515) (lf 7674638247921714299016)) (node (lf 15100813457) (lf 53332690051153) (lf 131955623329876) (lf 15100813457)) (node (lf 12550824091) (lf 13577312605488510992432) (lf 12550824091) (lf 12550824091)) (node (lf 14966989007) (lf 140204578824383) (lf 14966989007) (lf 14966989007))) (node (node (lf 14295408773) (lf 1810525) (lf 3318163) (lf 14295408773)) (node (lf 385069) (lf 13208364209916567371814) (lf 385069) (lf 385069)) (node (lf 1564859) (lf 811059) (lf 1564859) (lf 1564859)) (node (lf 132506252353741) (lf 3162371) (lf 132506252353741) (lf 132506252353741)))) (node (node (node (lf 11074117765) (lf 1531274456545771588) (lf 3375401) (lf 11074117765)) (node (lf 1794203) (lf 14832804045) (lf 3449251) (lf 1794203)) (node (lf 3288719377) (lf 16980517101) (lf 3288719377) (lf 3288719377)) (node (lf 127008023109831) (lf 16980599003) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 9195012228) (lf 1540282755446358038) (lf 3375425) (lf 9195012228)) (node (lf 999887088542466190) (lf 140202833862863) (lf 123154966773776) (lf 999887088542466190)) (node (lf 169328817618980) (lf 140203907735783) (lf 169328817618980) (lf 169328817618980)) (node (lf 15906513101) (lf 1153060609606779068) (lf 15906513101) (lf 15906513101))) (node (node (lf 5570224147) (lf 15101272277) (lf 3375445) (lf 5570224147)) (node (lf 3020201989) (lf 123710025212121) (lf 139652339056726) (lf 3020201989)) (node (lf 499771) (lf 141303419363565) (lf 499771) (lf 499771)) (node (lf 16040714439) (lf 1153061708313116862) (lf 16040714439) (lf 16040714439))) (node (node (lf 1237139) (lf 53332555767885) (lf 3490145) (lf 1237139)) (node (lf 12483674284) (lf 131407143297191) (lf 12483674284) (lf 12483674284)) (node (lf 2089151) (lf 2056371) (lf 2089151) (lf 2089151)) (node (lf 1080987069898670284) (lf 3227907) (lf 1080987069898670284) (lf 1080987069898670284)))) (node (node (node (lf 13221798021) (lf 119311307530437) (lf 3522857) (lf 13221798021)) (node (lf 14832378011) (lf 53332690034775) (lf 3416479) (lf 14832378011)) (node (lf 7583703085) (lf 16980484301) (lf 7583703085) (lf 7583703085)) (node (lf 126457663250566) (lf 16846119099) (lf 126457663250566) (lf 126457663250566))) (node (node (lf 1171471) (lf 119311441748167) (lf 3522881) (lf 1171471)) (node (lf 999903581216882830) (lf 14967070935) (lf 1753174) (lf 999903581216882830)) (node (lf 1466535) (lf 140203773452495) (lf 1466535) (lf 1466535)) (node (lf 15906611405) (lf 1720444884832075870) (lf 15906611405) (lf 15906611405))) (node (node (lf 7748434236364146507923) (lf 14832853203) (lf 3490133) (lf 7748434236364146507923)) (node (lf 6912598055) (lf 9445746397716005126304) (lf 138554572243056) (lf 6912598055)) (node (lf 8389107757) (lf 9445818464107210014896) (lf 8389107757) (lf 8389107757)) (node (lf 16040714383) (lf 141304359002337) (lf 16040714383) (lf 16040714383))) (node (node (lf 14429642887) (lf 12839492374438441861196) (lf 3408231) (lf 14429642887)) (node (lf 12684992677) (lf 1071984270166769830) (lf 12684992677) (lf 12684992677)) (node (lf 175926021586976) (lf 137454121795762) (lf 175926021586976) (lf 175926021586976)) (node (lf 6107603027) (lf 3350935) (lf 6107603027) (lf 6107603027))))))
set_option maxRecDepth 65536 in
private def p2341952 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13960c882a30469 0x8da273c38b0785 0xda41e144e983fa 0x13b6035813889d7) (w 0x1272277c4a908c5 0x13ce23984f1893e 0x13d601880330001 0xf0227bc37b05f5)) (q (w 0xdd41e844f98656 0xe5c18b83b289f7 0x13fe277840a89fb 0xdd41144501846e) (w 0xe541d945038766 0x141e25484a68a0b 0x115a284c3db0a09 0x10e2285c4630952))) (q (q (w 0xe541db450d893e 0x144625484708a1f 0xf6c1c34513894e 0x145e24b842c8a2b) (w 0x11cc28cc49f08b1 0x144628884628a37 0x10f428ec47908ed 0x1486286842a8a3f)) (q (w 0x922291c49708b5 0xda41df4525856a 0x14a61ca83b48a4f 0x1222295c4a9086d) (w 0xc5c1dd452d8952 0x14c623882d28a5f 0x684212846f089d 0xffc213453381e2)))) (q (q (q (w 0xa64114442781e2 0xa2414b81a88a6b 0x14e624f842a8a6f 0x14ee22f84790861) (w 0x3da29ec21b0276 0x14ac253417182e2 0x14fe29081808a57 0x11f22a0c47908bd)) (q (w 0xc5c1ae447d8952 0x151614581a88a87 0x3c22a3c3710435 0x14b42534425884a) (w 0x84404c826c8a5b 0x15260cb84be8133 0x12822a5c18b0011 0x6dc17345178a2e))) (q (q (w 0x15360fb81b7836a 0x6a42a7c187044d 0x12722a9c3af0aa3 0x127c20c450d8a1a) (w 0x125c21d44198856 0x99c165441b8836 0x99e05e80b503aa 0xebe1bf83af0451)) (q (w 0x222aac39f06fd 0x92400e805980b2 0x98413282270452 0x125c2334557840e) (w 0x156611a84ad08cf 0xf5a2adc0c90179 0xe541e8455d8282 0x158624a83f68abf))))) (q (q (q (q (w 0xc9a2b1c0010846 0x159617382eb0206 0x68400085610895 0x159e18683a68ac3) (w 0x15922b4c4f30751 0x1dc004456b8316 0x15be15282348adb 0x9b22b8c30d05cd)) (q (w 0xa2c1364573812e 0xc7c174426d812e 0x15de01e804c8aeb 0x5860b0816301ed) (w 0x70a2a2c29b0a89 0x3dc0048325003a 0x25c04a805b0352 0x15140b080b1015a))) (q (q (w 0x241cb8098815b 0x2b401e80390352 0xff204cc0c90a8a 0x4c41bf40ad87fe) (w 0xff623c8468864b 0xffe1f884430309 0xbaa221c1a10892 0x15e609b846981a2)) (q (w 0xe1a2bdc39706fd 0x60c175457d84b2 0x160618f81a88aff 0xb522c1c38b0751) (w 0x9042ae44f389e6 0x147c0be4241870e 0x15a4168458585a2 0x161e12983868ad3)))) (q (q (q (w 0x9040ce81d50ab9 0x15c41d34241805a 0x157621c8401093a 0x90617982f70481) (w 0xe9a1cec39d01ed 0x16260c085718a1a 0xd34169458b82ba 0x127423b83bf074e)) (q (w 0x10242008405094e 0xe2c21b8439087a 0x11de0918180869b 0xa94062815d069a) (w 0x44c1868588869b 0x734262836306ba 0x5740ce82f705e6 0xe2c1a680c5005a))) (q (q (w 0x10521a6c4c9097e 0x161c25e4415880e 0xd3612082f3069a 0xe9410e85230941) (w 0xba4175830d0306 0xea41b48218874b 0x100c20284a108be 0xe92202c42d0862)) (q (w 0x4e409e836b01a2 0xe9613c815d080a 0xdc4201845b0431 0x10141d481390942) (w 0xbd417983a488b7 0x15ba1a6c34d00d6 0xe960fe82190a16 0x116409d83710431)))))) (q (q (q (q (q (w 0x57422d445f8856 0x148e135805e8a17 0x15522c4c0950171 0x163e0d4858d841a) (w 0x3f42c8c01f01b5 0x142a2c9c2e905ce 0x120c189450b80d6 0xfc60d0844907e2)) (q (w 0x10ca20fc407083d 0x158c0784595880e 0x117e035845e8ac7 0x117c10e80d10afd) (w 0x4e222fc06b08b2 0x1ac202c36b080a 0x9e4285c50b02ba 0x165e22581a08aff))) (q (q (w 0x127410b83690751 0x123210bc40108b2 0x11d623a848d891e 0x16661ed83e109bd) (w 0x166427183e709c1 0xe6c160857289c3 0x10ac24f840c89c7 0xeec07f80da8ae7)) (q (w 0xb9c00f818d0372 0x4fc1bf4599842a 0xc7c0d483970b37 0xbcc1c3823f0b32) (w 0x4ea11fc19705ea 0x166621584590a8e 0xd425980c900a9 0x1664200840d0126)))) (q (q (q (w 0xdc0c181b500d6 0x3f408080d905ce 0xbcc01680e301ee 0x6a406880c505ea) (w 0xdfc1cb8399032e 0xb9a06cc13f05ea 0x3641078009003e 0x36617a82f3005a)) (q (w 0x10fc1aa84070925 0xdfc1068580880f 0xbd409f80d9075a 0x4ea06cc23f032e) (w 0x15d40d4423f80d6 0x16660f384b28b03 0x16022cec20d0b01 0xc841744581872e))) (q (q (w 0x4fc2c0837e8b3f 0x16740cb82f505e6 0x16060cb82f505e6 0x16022cec36b0785) (w 0x3662bf84c701b2 0x104420ec48f0839 0x13d404980e90823 0x68422583f907ee)) (q (w 0x41ff83ee891f 0xc4019807307df 0x24c046821b07ff 0x1ac0fe840b08ae) (w 0x8ea22bc277018a 0x15fc263458180e2 0x78404c84b48b43 0xb4416a8035053a))))) (q (q (q (q (w 0x100420684730126 0xb4071854908be 0x1ac06282f505e6 0x1324035818f074a) (w 0x78c0e5409987b6 0x5b40d0810b0546 0x99c21a844b007e 0xfdc06483f507f2)) (q (w 0x59c27a84bb07e6 0x1c4039803502ae 0x234049818102fe 0xb340c7840d0872) (w 0x123a01fc123018a 0x8fc09782350546 0x116410d818308d2 0x118c01f84010856))) (q (q (w 0x48c22b840908a6 0xbd417980dd09c2 0x9c413b83db0746 0x1ac06281fd0132) (w 0x102422b403f831e 0x7f401f856f08c6 0x6a201fc099031e 0x125c2074099812e)) (q (w 0x2340b6c43b0217 0x168401f84be8397 0xe541e9403f81b2 0x36401f857c847f) (w 0xfe17982cd042a 0x6740e683630989 0xbdc179802d0462 0x7542ad84b281b3)))) (q (q (q (w 0x79c0ce836383b2 0x5040a2847105a6 0x15cc09d43a5805a 0x13d403380d50126) (w 0x108c1fc83f70002 0x3dc07c80c501e2 0xdfc0b4816b0732 0xdc410284eb00ea)) (q (w 0x129c11a823b03f6 0xa941d2840908c6 0x4fc11882f5031e 0x8fc06c84c9018a) (w 0x36617b80e30282 0x150c09480fd0b3d 0xb4118819d039a 0xbdc17980e305ea))) (q (q (w 0x94c25f40d981b2 0xfc06c84bd074b 0x12f206cc2f3070e 0x81c124403f807e) (w 0xfce0a284bf07a7 0xe9614e82a5074a 0xb4c0b381e706c5 0xd8e21b847102fe)) (q (w 0xeba1fac38301b1 0x7ec05e80bf013a 0xd8c20484630ade 0x7540ec818f0246) (w 0x1314118819d018a 0xdfc1cb8552813b 0xfcc25f81d50486 0xf9c17a802d013a))))))) (q (q (q (q (q (q (w 0x51406c803f074a 0x13241fa813f0282 0xbaa04ec0d907b6 0x5b404840d98316) (w 0x3a620d80e88487 0x6721b1c0670125 0xdac1d443a5805a 0x1004215849d0272)) (q (w 0x8ec28882d2875f 0xfd60c5822e87e7 0x153a1fbc09d098d 0x155c0d4856904de) (w 0x9241bf829d0712 0x94c1038145027e 0xfc17a802d032e 0xfe61fb815d018a))) (q (q (w 0x7541e482650595 0x2402d80be8597 0x16e0168229003a 0x24c0c080e70279) (w 0x100c2068439085a 0xea424e84a10802 0x39e0ae80c504de 0x504073805b044d)) (q (w 0xe241ba8383028a 0xe940ec82cd0596 0x16e01f83f707f2 0x9bc116818b0ad9) (w 0x39e1c483a906ea 0x13c1b882390969 0xbac0688017026e 0x8b413782d50092)))) (q (q (q (w 0x44c03b80090316 0x10b40488181005e 0x118c206843908e6 0x128420484010806) (w 0x1c4073849b093a 0xdd40ae80c5031e 0x2fc04f80bc8093 0x1241c181410452)) (q (w 0x7640e6805b00c2 0xb341ba82cb074a 0xfc17a82f3005a 0xf62024c3f907ee) (w 0x16e16683ed0282 0x27e200842b0af1 0xc341d3836b0af1 0x126c0c0811306c2))) (q (q (w 0x39e0ae8429086e 0x48405e80c90975 0xb2e0be818102ce 0x1c4165809f0871) (w 0x159c1b4836b0472 0x10e424f849d05ce 0x44004409f82ba 0x32403b805100a6)) (q (w 0x48425d81130596 0x57426b809f0302 0x31407384a908c6 0x4e4030822c8023) (w 0xb441b881fb04de 0x127c23982a50ade 0x12942208433093a 0xd8418683a70a92))))) (q (q (q (q (w 0x118c0ae81810226 0xe2c06280e70952 0xb3404e83ed0022 0x7540e681d9032e) (w 0xbcc17a82f7007e 0x15741fb818f005a 0x63c1f680110716 0xbdc17a82f3005a)) (q (w 0x7340ea809d059a 0xfdc0ae819703b2 0xf84024805a8023 0x75404e82f70022) (w 0x82c099837e8023 0x44024854b00b7 0x4601f82f5005a 0x274008834d098d))) (q (q (w 0xfe2c3819c8023 0xb400883f90339 0xb610585348023 0x1260a8814f06fd) (w 0x276188815f074d 0x60204fc14b02c9 0x14b41a740e78242 0x9042644113877e)) (q (w 0xf8c00884c08297 0x6020a5c14b0992 0xf8c260414f8396 0x57e103822a82a3) (w 0x5bc03b809b017d 0x5961b682ec8137 0xbf20e5c32b077d 0x12ca0fdc30705c6)))) (q (q (q (w 0xaec1ea4241806a 0xbce0eb83468597 0xbd619983350a65 0xbb217bc2e305f5) (w 0xa4c1db42ed86ce 0x54e04a8152866b 0xed2128c25107a5 0x9c17e434d862e)) (q (w 0x2b60568000804f 0x5c21b0c0430179 0x14ac1e2417182ea 0xdb6195834e82eb) (w 0x48609181210971 0x4a21d2c441087d 0x125c24043c981fa 0xfde17182f887a7))) (q (q (w 0x21fcc2e50765 0x1084078400187f6 0xfee22481a081e3 0x682200c44d0341) (w 0x11440d04403889e 0x102623c84128343 0xfea078c49901e1 0x125422343fb8932)) (q (w 0x10062438400881f 0x2209c46f0889 0x11bc201400188de 0x4bc09685628807) (w 0x106e09e813901aa 0x1582210c3af0871 0x4e20ffc20103fe 0x108e29c85190a8e)))))) (q (q (q (q (q (w 0x158a202c40508b5 0xf5206fc0df01c2 0x7940d040e1872a 0xdd4125442b83c6) (w 0xafc106826c885b 0xb1c070426d872e 0x10ce0df83b6858f 0x11521c7c38f0751)) (q (w 0x3820f4c1e907f6 0x5641c740e182ee 0xcc034809282b3 0x5a41c983c280d3) (w 0xfee18683b2871f 0x86221ac01f0011 0x3b202bc06500ae 0x51a032c0930822))) (q (q (w 0xe4c1e044118102 0x1140f680508727 0x45408d8424887f 0xcec07182fa8883) (w 0xe3e1c78532888b 0xefa0bac17502fd 0xe402844478652 0x7b4064804c8073)) (q (w 0xe2c2b4404d808a 0x112e2b8817c8893 0xa8615382a10805 0x113610382530451) (w 0x14a2227c51f05a1 0x9e4168445187b6 0xb4428d821888a7 0xd16087834488ab)))) (q (q (q (w 0xe82219c43308a1 0x83c004426184c2 0xb4428983be88af 0x116e1c583be88b3) (w 0xc7618e82950a09 0x146093804300a1 0xbea093c2bd048d 0x117e1de82f90296)) (q (w 0x67a231c15d074d 0xa34117446983ae 0x96012802688df 0x9e1a9847505a9) (w 0xbea23cc4f30755 0xba2240c2f90022 0xb8c173448785c6 0x3940fd448f860e))) (q (q (w 0xc1c1718480892b 0x126614683ba892f 0x96e12d825d0431 0x8a212ec2e306fd) (w 0xf5a24ec227003a 0x2f215bc33d056e 0x40c06d41d383a6 0xcf416483d6893f)) (q (w 0x9240ea824a867b 0x128612982488497 0x149219ac3e90669 0xb0c25044a784aa) (w 0x12d61f183868953 0xe1a25dc309070d 0xac12444d7860e 0x81c12984e1848e))))) (q (q (q (q (w 0x9541f5838689e7 0x141606582dc89eb 0x140c23782e5070d 0xf441a283d488df) (w 0x140e1ba84e087a3 0x8a2288c2bb05bd 0x32c16d420b8416 0x83427045138522)) (q (w 0x147e09183528a37 0x149610682bf0491 0xb9a294c20d0491 0x89a296c2eb093e) (w 0x40406d4543851a 0x15260ae817c8a8f 0x934124819b08ad 0xe1e12b838688af))) (q (q (w 0x153e17380ff0b21 0x14bc1d9837305d2 0x85a297c3e7062e 0x52407b421784f2) (w 0x4161db83b3020a 0xbda093c20d024d 0x149c11b414981c6 0xd601a809285ef)) (q (w 0x149e1c582a5077d 0xeda19bc33708bd 0x123a2a9c1550532 0x73c17045578446) (w 0xa060d68280839f 0xcda0a9c13102a5 0xa6c1d942e18612 0xcde00f818c8613)))) (q (q (q (w 0xeec17482e70536 0x128214dc34d06e6 0x81c254434d840e 0xf6c1ca84328943) (w 0x12a6185852e8867 0xa6a297c53b0279 0xcda14dc3e7062e 0xcde17481b98372)) (q (w 0x13fe04684ff09d1 0x131229dc3c706fd 0x73c16e41e783ce 0x156e1ed855e839f) (w 0xa460f7829105bd 0x15761c882a9077d 0x14ca05bc0cd016d 0x13b22b1c2a90556))) (q (q (w 0x7ac0d444ed825a 0xf7c070456783e2 0x8b61bc822c87bf 0xcbe197833309b9) (w 0xa06140840108d9 0x14ca290c521026d 0x115208ec1e9023a 0xbba2b6c29f04e2)) (q (w 0x103c0ca436f86de 0xe2c27c41958b2e 0x15c620a808e881f 0x15e60a3818f0b01) (w 0xb9a00ec01d0319 0x6722c0c2e90b22 0x3140bf459184aa 0x4d609a81808b2f)))))))) (q (q (q (q (q (q (q (w 0x72a227c44f0301 0x14ac0bd45598ab2 0xccc1df440f881e 0x3c424142a7854e) (w 0xe4e0b4839281e3 0x120e03980750159 0xb4a2d1c02b0339 0x3142a445a58856)) (q (w 0x1004236827e8a93 0x942200c1af04ff 0x5a421242518102 0x1bc1fa446d82d6) (w 0xbc606e82f087eb 0x72c177c36705dd 0x9bc16a43678656 0xf7e15d83de85ab))) (q (q (w 0x120c05681930471 0x72400684428b4f 0x13a412d8239011e 0x7f410c821b035e) (w 0xd040bc823e8393 0xf7e1ef84c884b7 0x4f22d4c0e505f9 0xb4a2d5c0d302b6)) (q (w 0xa4c26045ad838e 0x86c0d783ee8b5f 0x5c2a343ef8432 0x151e18282e6802f) (w 0xd522d8c32101b5 0xb8c2a343558246 0xeae0ae83aa8a8f 0x1092011c0230471)))) (q (q (q (w 0x3da11cc15702b6 0x2c4055803b012a 0x5bc07b403b82c2 0x3c1f740ab82e6) (w 0xb2e1bb82ca82df 0x16ce10d816f0275 0x220b7c16f0279 0x9fa2dac07700fa)) (q (w 0x9fe0c881cb0722 0xe46055858901ed 0x143a1a9c47506a5 0xcec17d447587b6) (w 0xbb619582ec8677 0x11aa287c3a50925 0x6441f945718ae2 0xf622c4c2a303c6))) (q (q (w 0x6342b243438686 0xa4e149850487b3 0x13bc20485410391 0x2320e4c4290862) (w 0x72409c45b78ae6 0x3c607883128393 0x51a0f7c1ef0319 0xaec282431382e6)) (q (w 0x64c0c885608b73 0x14e428c85b28327 0x1194011808e8ac3 0x862011c075081a) (w 0x11b2047c21b0802 0xcec07b44018002 0x2ac0a3837b0262 0x14640b784228677))))) (q (q (q (q (w 0x60421c816f8a72 0x111e22384808b67 0x85611882150af9 0x8522b8c57109d1) (w 0x4441334215859a 0xb9c2d882ea8223 0x11f4283836684cf 0x3dc08882fc86cf)) (q (w 0x446098813f09ee 0x12b42b083d306dd 0x51c1df80dd0956 0x4f21b7c3770712) (w 0xa2c1db43778ae6 0xf4e2ce813a8517 0x11520a9c15301ed 0xd922b0c06b018a))) (q (q (w 0xcdc24740fd81fa 0x85219bc30b05c6 0x12a42d7830b07ce 0x160407e82e8842b) (w 0xefc0b482f481fb 0xc2c14d42f58786 0x15ce2d5841a8537 0xfba243c305090d)) (q (w 0x12ac20a851900d2 0xe24223457d8962 0xe24089444786e6 0xcac1dd83b7061a) (w 0x2ac1bd81108227 0x71408385328223 0xe6419081a901ee 0x55c1db83bb072e)))) (q (q (q (w 0x1cc2d9815502b6 0xc7c0a781fd00ea 0xe541db83b302aa 0x158413782770992) (w 0x41e0fe80c50ada 0x41c14e80e10991 0x1302083c4c50246 0x41e10a810707be)) (q (w 0x53c03a80730b65 0x2ac0a9414f83fa 0x13220a9c3b90642 0xc22083c10707b6) (w 0xb240d441c5863e 0x1ac08343098582 0x111c17a84dc820f 0x5540ad83b70712))) (q (q (w 0xe3c2d6856e85eb 0x45408d846508e6 0x15f417a814f02de 0x158413b826f0ada) (w 0x13fc039807503fa 0x11b217ac2a5018a 0xefc1e1832f0806 0xe24062857d088e)) (q (w 0x53c0aa815b076e 0x9dc03a80730246 0x13fc17a856d04de 0xa940fe80c50ac2) (w 0x55408984c285eb 0x53c1378301060e 0x7f4062856105ea 0x44e2628123054a)))))) (q (q (q (q (q (w 0x48c0bf80690801 0x15c2034c415074a 0x72217ac0750062 0x106a0e4c12f00e6) (w 0x8c0bd85ab02d6 0x118428c83a50b2a 0x9042b84023811e 0xb7c05e81eb00e2)) (q (w 0x3dc05582b9008e 0xe6418f83210352 0x32c19a83bb072e 0x11e26081550b5e) (w 0x9fc13382e30985 0xfbc0c181af0016 0x10c42a082190436 0x5ec11a816b0ae6))) (q (q (w 0x5bc21c84650956 0x2e09183a303fa 0xcac1a7836f07f5 0x13a4261816700e2) (w 0x122c180830702f6 0x5bc005843908ca 0xbd402385af0392 0x130a005c12303fa)) (q (w 0x734195830105f2 0x6a41a8835503a2 0x784186831f091a 0xeec22e8373072e) (w 0x23c065833505be 0x13041d181550b5e 0xaac15480230246 0x1314091800b053a)))) (q (q (q (w 0x41c08983a303fa 0x652005c06b042a 0x3540f180650606 0xfbc2b782d307fe) (w 0x1184235847b0436 0x9dc039815b00d2 0xbd42b684ff029e 0xa940fe80c50ac2)) (q (w 0x109c2d240238246 0x130401184c4808f 0x41c005806b07d2 0xc4048400b842a) (w 0xedc12d81608047 0x23e071831280d3 0x8e2083c18d04cd 0xd040a441138232))) (q (q (w 0x1741348212829f 0x14e42ce813880bb 0x5ec21b84390a0e 0x54e0b0815282df) (w 0xe420cac1d70b45 0xf4a0d7c0ab06c2 0x10dc21c85070a72 0xb240bc83428393)) (q (w 0xc1c19f845e82f3 0x32c16f41e185c6 0x7ae0f582de842b 0x13e2133c33102e9) (w 0xf9c25d426985de 0x47c08c842684ff 0xb8c2a784868553 0x51c0b383c485bf))))) (q (q (q (q (w 0xbf417f837b0652 0x15bc11b818f00e2 0xbbe15284ef0a0e 0xbd625e83870981) (w 0x165a180c5010119 0x16dc09d41c98392 0x16aa09dc12f00e6 0x5ac23682390a7e)) (q (w 0x31409d81c90002 0x4ee0198031054a 0x72623682670849 0x81610280730601) (w 0x11b40e4815702dd 0xcc09d80d30002 0xa9410281230062 0x56c0e4413b818a))) (q (q (w 0xe1a0b7c11302ae 0xfa417a41c987d2 0x157402342678982 0x14e4283847b0b56) (w 0x5ac206840b082a 0x4ec0ba809302d2 0x155c12c4047854a 0x4ee13f83170952)) (q (w 0x11e09180c5008d 0x4f418480d10ae9 0x60421c853901c2 0x13241ca83db0aa6) (w 0x131409184bd008e 0x31424b83290276 0xb8c0058231059a 0xe1c19b4047860e)))) (q (q (q (w 0xf9c18b84a90276 0x11c13340e1860e 0xb4a023c3070016 0x1b4016413b86a6) (w 0x36400d822e805b 0x44c0bf40d98316 0x2f2089c46d02fa 0x11b205ec2b9008a)) (q (w 0x13dc2bc411f823e 0xefc0b3832905fe 0xa94177836909d6 0x602117c50709de) (w 0x8e208fc17d023e 0x3be089811f01de 0x3ec0c041138002 0x1a207dc15b027a))) (q (q (w 0x61c0d440698532 0x22c0188112823f 0x44a045c06300ce 0x18c0338075010a) (w 0x8e03a80228227 0x99a09ac13501d9 0x54a133c00b060e 0x8bc22380e30532)) (q (w 0x54e1528507060e 0x314048808b0989 0x22e0a9840b086e 0xdf408883850a69) (w 0x32401d80f3011e 0x9bc0f381130972 0x1c404282d105a6 0x54c21b84710116))))))) (q (q (q (q (q (q (w 0xb341de80610462 0x3841338047054a 0x2c25e403b8462 0xa2c0d4403b8076) (w 0x5f40b48440808f 0xe5403440718302 0xe9420f813480d3 0x22e01d84c8810b)) (q (w 0x23e19f82c90ab5 0x1a604583db00d1 0x23c0b08433008d 0x13441ed839504b6) (w 0xee01d800b00d2 0x4f2023c203046d 0x89a034c0ed0832 0xb7a045c2870412))) (q (q (w 0xdc42b7408f860a 0x3861bb80928123 0x47a088c22305cd 0x123c19c822309fa) (w 0x44e13f8317092e 0x11ba09ac3750a85 0x22a0a9c257051a 0x4d2045c39707f2)) (q (w 0xa3424c83b705ca 0xdd40e281a8826b 0x130a0bec11f0a86 0x5fa0f3c4c50606) (w 0x4f208ac16b022a 0xcc241417f80c2 0x8be01983628407 0x2b2118c32b0ab9)))) (q (q (q (w 0x138a056c06700c6 0x1f40a342378412 0xce41fb425b81ca 0x44e1f3811284cf) (w 0x74e15c81d305b5 0x1412145c50f06a1 0x4042c042838506 0x7340d4410185d2)) (q (w 0xa0e1568282839b 0x8da149c2b50525 0x1ec00442378512 0x340ff407b8106) (w 0x24c10e82190042 0x4640f4400d811a 0xfac26b4021822e 0x109c24283148107))) (q (q (w 0x46618382ea822f 0x39a0f4c123081d 0xc2c29641ff8186 0x87618b84868433) (w 0x1920f8c1f10a25 0xbca032c0c50246 0xc1c0fd82fb096a 0x5f405281ce8513)) (q (w 0x72409a808b02a6 0x22e146825707d2 0x29609280c30301 0x6ba01ac0c30069) (w 0xf6c2c341258102 0xbe40868346826b 0x94c115410d85fa 0x5f61f185b882a7))))) (q (q (q (q (w 0x39a0e4c50d08ed 0x65c13340c7818e 0xc2c18c82e681cf 0x7c00d8152839f) (w 0xa5c1134153840e 0x91a146c11f0457 0x932164c2f903b6 0x2c2168c1d703b6)) (q (w 0x14a204fc0a9013e 0xb8c08c40a9855a 0xab615f811e8233 0xd3a16fc2a50891) (w 0x142172c4770a1e 0x17402442eb83e6 0xab616282ac85df 0x49e093851b033d))) (q (q (w 0x39a0cfc4e50a65 0x32409240e7860a 0x13cc02c834c824b 0xbd61cd83d080b3) (w 0xf408f83190385 0xbfe1ee831c8387 0xf54082810f0abd 0x3240254105872a)) (q (w 0x127402c844c8097 0x632180c20704a6 0x100a184c019037a 0xea4155846d0366) (w 0x157422d83c1074e 0x10a42ca8507094a 0xbc420841b38716 0x924126837d031e)))) (q (q (q (w 0x8442aa418f8102 0x52408781468423 0x66c2d4410f81c6 0x836106857a8293) (w 0x2da121c24308ed 0xd1a04bc0970562 0xb2a05bc3a1034e 0xf3c0a342cb82ee)) (q (w 0x125400442f186fe 0x84c16582f08627 0x95c1f1830708be 0xac0cd80e505c6) (w 0x123a165c0090626 0x47c18ac119093e 0x66c1658259063b 0x14f2165c0090626))) (q (q (w 0xc4e25e81fd00d6 0x132c26a857f09a5 0xba409580d10626 0x117c25a83db0a76) (w 0x84c17184d7060e 0x6a418a81bb0306 0x66e004819b0596 0x123a115c37d0455)) (q (w 0x8ac0a381710646 0x6a4072819b023e 0x66e004802b0596 0x6f60e081bd091d) (w 0xc5c2a381b90439 0x706297821a8373 0x94204ac0950175 0x33405e40bb856a)))))) (q (q (q (q (q (w 0x8761828266817b 0x6ba128c1970591 0xb8c14441af8192 0x6b60d6828084cf) (w 0x2c2010c0210239 0x2c600b809f01fe 0x47614282b10429 0x5f6147825702f9)) (q (w 0x13d2036c06d0415 0x6fc247420b8616 0x8560ce810c837f 0xf52140c30306d9) (w 0x24a144c39b0582 0xc92101c08d0406 0xbd2164c0f7073a 0xe6c1ea42f5834e))) (q (q (w 0x72e17681ca860b 0x2d2176c3590b25 0xdc03e80b903ba 0x10fc02980390146) (w 0xc9a01bc1ed008a 0xb8c08c82e9030e 0x12a201cc0db060e 0x7c0f740458372)) (q (w 0x28e145818080a7 0x16542338091026d 0x24629384b1095a 0x112058c0c90161) (w 0x55c27641138226 0x45411c807082af 0x87c291805a80e3 0x1dc0c681a9044a)))) (q (q (q (w 0xd9400f8435036a 0x1204176833905d2 0x6a203bc30705c6 0x163412c41158422) (w 0x454004818b0352 0x1dc18d831901ee 0x120419c8445059a 0x2ba03bc30705c6)) (q (w 0x112c186808f0202 0x47c12e838904d6 0x59c1128223043e 0x1254015814704b2) (w 0xb3403b80e50292 0xb8c240815d0672 0xae1c180c5060e 0x82428385270995))) (q (q (w 0xe7c231837f0936 0x6a407b838b0b1a 0x73c186831b0992 0xb84194802b091e) (w 0xb8c2408339088a 0x12a015c57f060e 0x6d40fc80250052 0xba41b28101086a)) (q (w 0x3dc0fd831b05ce 0xac0998131027e 0xce422282cd0706 0xc1c171848105da) (w 0x71c1f84025898e 0x13c428e83a705a6 0x12ac257827304f6 0x149c152809105be))))) (q (q (q (q (w 0x9941d040298716 0x83c12e82490057 0x52403d84350266 0x3142648029097e) (w 0x34400f80f501f2 0xd5c17382e90b02 0x131c0ae802509ae 0x1204194834b05c2)) (q (w 0x12f2012c30705c6 0x62c0df40298316 0xc1c17180d90ad6 0x15fc01284bd0097) (w 0x23e2bf84bc80ef 0x2424a82370335 0xf1c03b808f00b6 0x78418382e30902))) (q (q (w 0xb3401284d707da 0x16c025800880ef 0x1dc263408f85c6 0xe6c0f0831c80ef) (w 0x3cc171805b016e 0xc12057c03901ea 0x4060bb82c10706 0x12540cc82f30596)) (q (w 0xe407980af0012 0xb8c24082cd04b2 0xe603b8025060e 0x93a057c3270b01) (w 0xd1c17883cd0022 0x43c1bf83d90346 0x1ec0048133041e 0x120401c82530292)))) (q (q (q (w 0x1dc012830705c6 0xe61c183d48023 0xb241ce8171047a 0x43e18382e3029e) (w 0x45626f857f099d 0x15fc2c5838b09a1 0x45409184c7018a 0x9403b8253021e)) (q (w 0x6242478323061a 0xdac29041158022 0x131c0ae858b0302 0x3441868123018a) (w 0x440c4848f0232 0x48407480c6836b 0x137c25c815d0482 0x37408c80d1036a))) (q (q (w 0x68c0ce82fd0312 0x9417183070006 0xe2063c011022a 0x31c02a804f0166) (w 0x38c1ce81710792 0x4540ce82fd021a 0x123c08c83230026 0x68c0de81890a9a)) (q (w 0x94166830705c6 0xe6008800300ee 0x77c0d48101068d 0x15618382e30902) (w 0x13a03bc1d103ed 0xb8c240807700aa 0xa2027c2cd060e 0xe42b284c70afe))))))))) (q (q (q (q (q (q (q (w 0x44012830705c6 0x960a782c88023 0x28c0aa82d5076d 0xa61a884910a3a) (w 0x166401480c10721 0xf24014c04f0246 0xc3419080170026 0x1204194848f0232)) (q (w 0xb8c1838011020e 0xc3409480288073 0x5400c82e90b3e 0xdd41078039086a) (w 0x76c12781070706 0x38c0a281a305a2 0x120419482fd021a 0xc1c17181490022))) (q (q (w 0xc7c13681a8802b 0x65c17980f30b02 0xc1c1718481002a 0x3fc22840158022) (w 0x1454087859f0642 0xc1c17184bf002a 0xb4200ac0110076 0x542624019828a)) (q (w 0x16c06c8008802b 0x3cc2c083ad0762 0x5241038251068e 0xb8c18382530b0e) (w 0xe601d84be8053 0x4d4014404f8022 0xb8c2408015009e 0x440898011060e)))) (q (q (q (w 0x4cc107825c8023 0xc1c1718149086a 0x68c0018214802b 0x4642b2810301b6) (w 0xa618382e3091e 0xe9a027c2550981 0x5741c5813d0a2e 0x12f4264805580d6)) (q (w 0x40c06d8153098e 0x123c186811901a2 0xfa412a828280b7 0x123c18f81a90982) (w 0x9140a34077832e 0xb240b8814b06fa 0x1dc02d83bd029e 0x464081830705c6))) (q (q (w 0x514126405b891e 0xbf408784d70796 0x1de171830705f2 0x1dc086804f0031) (w 0x40c02d82fd05f2 0xc1c171848f0232 0x83405483ec8033 0x1de0c481a880b7)) (q (w 0x3d41d083e90981 0x83c0dd837f0b02 0x47c03b8009031a 0x52426b813f00b6) (w 0x117c17d80810032 0xb8c18382f9032e 0xf1c179405b809e 0x160400a80f3085a))))) (q (q (q (q (w 0x135c18382e305d2 0x6ec29281a880ef 0x16c02782d100ee 0x6600880190102) (w 0x23c1bf805d017d 0x4fc0a081db03be 0x99c1a380b7092a 0x13e07980f505e6)) (q (w 0xc1c17183e9015e 0xec1f6405b89ae 0x6ec02d405d89a6 0x16c027858080b7) (w 0x135c171805d07d2 0xdac231404f860e 0x128c1748139061a 0x11842a080d10b2a))) (q (q (w 0x1ac0fe821b0382 0x544027405b82ba 0x6540fd404f89ae 0xa2027c04f028a) (w 0x12c0d28213004a 0x1418382e30aca 0x464247810301b6 0xec1f484d2804b)) (q (w 0x84c00283d88077 0x3d41d0837f011e 0x6740d181a7015e 0xbe422f80e5027e) (w 0xec012804f05f6 0x9618382e309ae 0x3d410983a10b35 0x69c0c680af000a)))) (q (q (q (w 0x95c2c880290346 0xc1c17d80e505f2 0x3d41d0403b85c6 0x69c10f80af04ba) (w 0xb8c01f80290346 0xfb409f8259060e 0x39417c80250076 0xee171830705f6)) (q (w 0x97201fc1d70b21 0x1405b8213027e 0x69c05783d901ea 0xbf408680e30346) (w 0x12e12b830705c6 0x3cc2c081bb015d 0xb8c014804b05e6 0x6ec014404b860e))) (q (q (w 0xbcc0798581015e 0xdfa014c30705c6 0x16c05b84cd043e 0x1594057818301ea) (w 0x434071813f0346 0xec025802905fa 0x131c012830705c6 0xf640d2819a8053)) (q (w 0x78401f80070006 0x95c18382e308be 0x1e15783048007 0xb9c0c1805b0979) (w 0x95c1ea839d0646 0x1c0d482bb07c6 0xf8c00182fd0282 0xa40f0814f0982)))))) (q (q (q (q (q (w 0x64012830705c6 0x6425f8011098e 0x112001c0190072 0xc5c13f84a90222) (w 0x7e2003c30705c6 0xba407e83390162 0x66171859306be 0x124072805f0011)) (q (w 0x111407b833b0262 0xc6c1c18018804b 0x87c0c585b5004a 0xb8c0c382250446) (w 0x6612b8307000e 0x32404f804d0a6d 0x12941d281ff096e 0x5c00d801308c6))) (q (q (w 0x46410c830d0636 0x5741c58019091e 0xb8c170825709b6 0x1332009c007098e) (w 0x87200cc4db00aa 0xa1404a81a903b2 0x27a012c2d905ae 0x2ac01280298196)) (q (w 0x5c00d80f70032 0x73c186831b01a2 0xb8424781190432 0x131c1718307088a) (w 0x3f200bc013000e 0xa200cc2e900a6 0xc6400e8309000e 0xc1c1f580190636)))) (q (q (q (w 0x97c12e401b85c6 0x5340534025873e 0xb640128213064a 0x4c400282ef0036) (w 0xc6407b801d031a 0xfac18480190636 0xb8c183844504aa 0x1600980170982)) (q (w 0x5403d802b08ad 0xc6c17382e9003e 0xb8c170830701ea 0xc64098858e8027) (w 0x39c009858101ee 0x1c1718307088a 0x98c0d74013800a 0xbba00ac39f064a))) (q (q (w 0x26c05f800901b2 0x540d481d503b2 0x5141d281ff096e 0xbec17c825b094a) (w 0xc641ab813108c6 0x160407b80ab061a 0x560ae82e3088a 0xca411481b302fd)) (q (w 0x6640d482fb0412 0x1b400480e5092a 0x7c02d84cd030e 0xb9c174818301a2) (w 0x135c00a80f90636 0x136c00984d30716 0x131c0ae82e305c2 0x140418307000e))))) (q (q (q (q (w 0x4ac110837e802b 0x34402d8137099a 0x98417382e90306 0x12942ca80f50636) (w 0x57426d826f0b06 0x32401b4017898e 0xd6c09880250352 0x160407b80ab0632)) (q (w 0xe940ff84b7002e 0x541378583094a 0x136c0ae801309a6 0x131c00284d70106) (w 0xc1708445000e 0xe008830705c6 0x1132002c2a101dd 0x14ac27340078532))) (q (q (w 0xa7c02340118a92 0x81c12982268027 0x5e1ed8104802b 0x6614382950351) (w 0x1b200dc38b0b15 0xabc17a401d851e 0xa5c00a401f8006 0xa61568300804b)) (q (w 0x57a015c36908b1 0x4240cf40378316 0x15240c08371025a 0x10f409c80fb04e6) (w 0x102429c83af09de 0x3140ae840d0816 0xee03780588073 0x103401c827b075d)))) (q (q (q (w 0x7941878478807f 0x69c15e8126808b 0x31401c8092808f 0xe3413985688073) (w 0x12e1f0833c8093 0x2f405c81f10131 0x13e0bb8288809b 0x11da029c3a50009)) (q (w 0x9ec02240558842 0x1660658290808b 0x582005c00b098d 0xecc1da854502f2) (w 0x141c17b405b872a 0x8c056405d89de 0x59411a40238406 0xcb40c884ef08fa))) (q (q (w 0xcac02e405f8546 0xf9415b405d854a 0x6cc252809c80db 0x7aa03bc38b0b2a) (w 0x403840838572 0x141c134408f845e 0x922049c32b08fa 0x954159814309f6)) (q (w 0xb441a2409587c6 0xc12a80950286 0x19c01980e0812b 0x26e14c84a88133) (w 0x104c13b81850a79 0x1c409780570402 0x3840188099011e 0x23429c84390a82))))))) (q (q (q (q (q (q (w 0x31409e84310812 0x4ec02984928063 0xc2029c1230a3e 0x5d4236816f01a6) (w 0x14c0f182cf0806 0x48c181827704e2 0xc6035832b018a 0x32015c02b08a9)) (q (w 0x10e421d85190216 0x7940f1802b000a 0xafc0d44005804e 0xb0c0d4400d858a) (w 0xf8c00f4027857a 0xae0668082803f 0xfa029c4530015 0x9e41d5403f82ba))) (q (q (w 0x1c614681a880af 0x81c00180470942 0x81c16180708107 0x57c03c854a80e3) (w 0x11c03884e10076 0xee04182070006 0x3600681870049 0x22012c41701d5)) (q (w 0x1e003802d00de 0x9618183670049 0x1a2016c32b00ed 0x37a023c03301aa) (w 0x10dc28380930726 0xc0c091846d02f6 0x22404740698656 0x1074204843901da)))) (q (q (q (w 0x16ac21784310a72 0x11c000806901a6 0x682023c1230606 0x11a412340698552) (w 0xf541eb83750a06 0x1b414481a880df 0x4740d4406d87ca 0x1de0d880f080e3)) (q (w 0x1da02cc05900d9 0x9e402b821702b2 0x16202bc15d09e2 0x6a202cc3e502ee) (w 0x2d416280a105d6 0x58c0b98043024a 0x9b4064808102c2 0xe540e280268087))) (q (q (w 0x110a013c01707b6 0x14e4211813d001e 0x560148014801f 0x5425e402984de) (w 0x130a00ac26f04f2 0xa425e406d8006 0x131c01384c88053 0xa4262803104de)) (q (w 0x12a2013c06d002a 0x5401384c704de 0xfa414940158982 0x5b40ff402784aa) (w 0xd241ae4029806a 0x7cc01e831900a2 0xe040db40318192 0x2a41268379039a))))) (q (q (q (q (w 0xb6c16e8081094e 0x9bc06582b504aa 0x642a84015802a 0x66103824b0a4a) (w 0x1201ac15b022d 0x1603580c50246 0x94c25e84c30656 0x1304262800303ce)) (q (w 0xf600a84c904aa 0xb1c02d832102e1 0x12f42d0805187b6 0x142c26c405b84a6) (w 0xf402d84cd00a2 0xf600a825304aa 0xf4003807f0031 0x1c00284bc800f))) (q (q (w 0x131426180150656 0x1322002c00303ce 0x160a002c00500a2 0x1324062815d0392) (w 0x1ea003c4c7098a 0x57402a8061006e 0x131c2628083018a 0x142c25e4007800e)) (q (w 0x5400284c7000e 0x2ec2604005807a 0x1401384c0800f 0x59c15a818e8033) (w 0x5741d7840f08fe 0x1ac0918019098e 0x13241958007097a 0x5426084c3098a)))) (q (q (q (w 0xc0f38005007a 0x6601e803b000f 0x131c00c850b0999 0x1c002801500a2) (w 0xf8c04a806e800b 0x1c00280030566 0x341a64005807a 0x10c25940078102)) (q (w 0x131c14d81550052 0x1c25e857f00d6 0x1c10584c0800f 0xaac2ac4005800a) (w 0x11942d340078322 0x103c236800f01ae 0x4e409e8069025e 0x1ac0ae802d02ae))) (q (q (w 0x360d0840303fa 0x14c2007c03f0119 0x60200ac05f03c6 0x3140074019880e) (w 0x9e15d8058801f 0x11cc084811b00ad 0x9e40298585089e 0x262016c00b02ba)) (q (w 0x174205403781aa 0x354032403b811a 0x11c0b780010066 0xc0c01d820500ea) (w 0x158c0e54033854a 0xc44187847d0a0e 0x48c23b858b086e 0x7a40b581690716)))))) (q (q (q (q (q (w 0x11dc01a82808077 0x12240f2816b02d2 0x17409d8175086e 0x314091832b054a) (w 0x13bc00940358606 0x113c00c8437035a 0x55414e830d08ee 0x132423a80170a12)) (q (w 0x162401a81230016 0x1b41818299018a 0x10ac25882308027 0xcc04380ad010a) (w 0x314195813b00ea 0x5e0918303054a 0x554186832905c9 0x11d42848177047e))) (q (q (w 0x5c09184c907b6 0xa6403683030026 0x131c0628005097e 0x12fc00584bd0982) (w 0x131a009c4c5000a 0x2c25e80130116 0x12fa009c005097e 0x42c0114005800a)) (q (w 0x11400bc43b0342 0xa8c0ae80c508ee 0x12400b4019853e 0x31423b8015008a) (w 0x79c036801902ba 0x130400280130006 0x8ac0a34015898a 0x940d4811f01ba)))) (q (q (q (w 0xd9a00bc29d0562 0x18c119831101be 0x6c1218037086e 0x30c05280290076) (w 0x5a409184b30482 0x15da00cc15d03d2 0x5c2b381a9005e 0x74c020804d012e)) (q (w 0x64065828f00fa 0x48c0ae81e902ce 0x5c0be84c8802f 0x1403683f50012) (w 0x95c00e828f0026 0x131400181e7002a 0x9d413e800c8013 0x7f41c580070a16))) (q (q (w 0x2400284c3097a 0x1442003c0030026 0xf8c00f80cf0ace 0x9bc01484c90966) (w 0x1c25e850b00d6 0x4c00a815d0012 0x8b40e74007898a 0x5dc02581a9023e)) (q (w 0x82004c3e1009e 0xe942578181054e 0xfcc11d846b07fa 0x3c03380630326) (w 0xb7c13d80490716 0xa94008816902ba 0x3e04d8006801b 0x68406983330121))))) (q (q (q (w 0x120c00084250326 0x1d40b5816904f6 0xb7c024803700e6 0x131c0ae800d0022) (w 0xd2c00782a5018a 0x6002806d000e 0xc2c26083eb070d 0x12f40038001001b)) (q (w 0xd2c062802d0003 0x3e00282a5000e 0x7d4185803100e1 0x130425983eb0056) (w 0x3c1de80070006 0x574202826f0052 0x14000800b00d6 0xe0f981c28003))) (q (q (w 0x22000c0010991 0x5dc025853700c2 0x902004c0070002 0x14dc00480390006) (w 0x6a40d582ff098e 0x140bb804f0096 0x1c00083e100da 0x340034003897a)) (w 0x1302001c4bd0006 0x2c2bf8007004e 0x8003000a 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2341952 : (runProg 5 (evenMask 217) (s2341952,get4 s2341952 0) p2341952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h78 h79 h91 h92 h100 h114 h122 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u124 := (R (R (R Z4111 u36 36) u60 60) u100 100)
  have u90 := (R u124 (R u92 (R u91 Z1424 91) 92) 124)
  have u96 := (R u124 (R u92 (R u91 Z1427 91) 92) 124)
  have u84 := (R u124 (R u92 (R u91 Z1429 91) 92) 124)
  have u76 := (R u124 (R u92 (R u91 Z1430 91) 92) 124)
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u12 := (R (R (R Z3928 u36 36) u76 76) u100 100)
  have u20 := (R (R (R Z4022 u36 36) u84 84) u100 100)
  have u26 := (R (R (R Z4038 u36 36) u90 90) u100 100)
  have u32 := (R (R (R Z4067 u36 36) u96 96) u100 100)
  have good : Claims4 f s2341952 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u57 Z2074 57),Z3331,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z2354 u14 14),Z3787,(R u91 (R u79 Z557 79) 91)⟩,⟨(R u85 Z1108 85),Z2647,(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),(R u124 (R u92 Z3096 92) 124),(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩⟩,⟨⟨(R u1 Z90 1),Z2148,Z3517,(R u1 Z90 1)⟩,⟨(R u78 Z705 78),Z2385,Z3876,(R u78 Z705 78)⟩,⟨(R u32 (R u20 Z1199 20) 32),(R u114 Z2797 114),(R u32 (R u20 Z1199 20) 32),(R u32 (R u20 Z1199 20) 32)⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z3155 u117 117),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53)⟩⟩,⟨⟨(R u79 Z331 79),Z2201,Z3620,(R u79 Z331 79)⟩,⟨Z777,(R u79 Z2424 79),(R (R Z4105 u36 36) u100 100),Z777⟩,⟨(R u92 (R u91 Z1372 91) 92),Z2850,(R u92 (R u91 Z1372 91) 92),(R u92 (R u91 Z1372 91) 92)⟩,⟨(R u101 Z1941 101),(R (R Z3233 u59 59) u64 64),(R u101 Z1941 101),(R u101 Z1941 101)⟩⟩,⟨⟨Z459,(R u101 Z2310 101),Z3715,Z459⟩,⟨(R u20 Z946 20),Z2487,Z4164,(R u20 Z946 20)⟩,⟨(R u78 Z1536 78),Z2908,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2011,(R u124 Z3295 124),Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u121 Z2096 121),Z3341,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R u12 Z570 12),(R u78 Z2362 78),Z3826,(R u12 Z570 12)⟩,⟨(R u21 Z1131 21),(R u124 Z2678 124),(R u21 Z1131 21),(R u21 Z1131 21)⟩,⟨(R u114 Z1757 114),Z3105,(R u114 Z1757 114),(R u114 Z1757 114)⟩⟩,⟨⟨(R u65 Z127 65),(R Z2166 u122 122),Z3563,(R u65 Z127 65)⟩,⟨(R u78 Z719 78),Z2394,Z3881,(R u78 Z719 78)⟩,⟨(R (R Z1230 u84 84) u96 96),Z2806,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R Z3181 u58 58) u64 64),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117)⟩⟩,⟨⟨Z372,(R Z2219 u123 123),Z3661,Z372⟩,⟨(R u79 (R u78 Z805 78) 79),(R u79 Z2428 79),(R (R Z4113 u36 36) u100 100),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1475 85),(R Z2858 u117 117),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z1969 37),Z3240,(R u37 Z1969 37),(R u37 Z1969 37)⟩⟩,⟨⟨(R u12 Z474 12),(R u101 Z2320 101),Z3722,(R u12 Z474 12)⟩,⟨(R (R u20 Z1010 20) u28 28),(R (R u114 Z2589 114) u122 122),(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨(R u32 Z1557 32),(R u57 Z2924 57),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2034 u36 36),(R u124 Z3302 124),(R Z2034 u36 36),(R Z2034 u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u121 Z2109 121),Z3436,(R u65 Z62 65)⟩,⟨(R (R (R u12 Z590 12) u28 28) u44 44),(R u78 Z2370 78),Z3831,(R (R (R u12 Z590 12) u28 28) u44 44)⟩,⟨(R u85 Z1171 85),Z2768,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1782,(R u57 Z3117 57),Z1782,Z1782⟩⟩,⟨⟨(R u20 (R u12 Z149 12) 20),Z2170,Z3569,(R u20 (R u12 Z149 12) 20)⟩,⟨(R u78 Z723 78),(R u79 Z2412 79),Z3886,(R u78 Z723 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2815,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u37 Z1911 37),Z3198,(R u37 Z1911 37),(R u37 Z1911 37)⟩⟩,⟨⟨Z403,Z2250,Z3670,Z403⟩,⟨Z883,(R (R Z2458 u44 44) u64 64),Z4123,Z883⟩,⟨(R u85 Z1493 85),(R Z2883 u64 64),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z1987 101),(R Z3258 u123 123),(R u101 Z1987 101),(R u101 Z1987 101)⟩⟩,⟨⟨Z512,Z2330,Z3758,Z512⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2619 u59 59),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u91 Z1592 91),(R u57 Z2928 57),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2052,Z3318,Z2052,Z2052⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z2140 u44 44) u58 58),Z3509,(R u65 Z68 65)⟩,⟨(R u78 Z651 78),(R u78 Z2374 78),Z3866,(R u78 Z651 78)⟩,⟨(R u32 Z1191 32),(R u114 Z2791 114),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1810,(R u121 Z3138 121),Z1810,Z1810⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z2194 u44 44) u59 59),Z3615,(R u78 Z284 78)⟩,⟨(R u79 Z773 79),(R u79 Z2417 79),Z3914,(R u79 Z773 79)⟩,⟨(R (R (R u26 Z1311 26) u28 28) u58 58),Z2838,(R (R (R u26 Z1311 26) u28 28) u58 58),(R (R (R u26 Z1311 26) u28 28) u58 58)⟩,⟨(R u101 Z1936 101),(R Z3209 u122 122),(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z2271 u76 76) u100 100),Z3708,(R u65 Z434 65)⟩,⟨(R u114 Z928 114),Z2474,Z4139,(R u114 Z928 114)⟩,⟨(R u32 Z1504 32),Z2889,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u101 Z1997 101),(R Z3263 u123 123),(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R u79 Z551 79),Z2341,Z3763,(R u79 Z551 79)⟩,⟨Z1076,(R Z2641 u123 123),Z1076,Z1076⟩,⟨(R u79 Z1599 79),(R u121 Z2942 121),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨(R Z2059 u100 100),Z3322,(R Z2059 u100 100),(R Z2059 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u57 Z2076 57),Z3333,(R u65 Z19 65)⟩,⟨(R u91 Z558 91),Z2358,Z3810,(R u91 Z558 91)⟩,⟨(R u85 Z1109 85),(R u20 Z2654 20),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1712,(R u124 (R u92 Z3097 92) 124),Z1712,Z1712⟩⟩,⟨⟨(R u1 Z92 1),Z2154,Z3521,(R u1 Z92 1)⟩,⟨(R u78 Z706 78),Z2387,Z3878,(R u78 Z706 78)⟩,⟨(R u32 (R u20 Z1200 20) 32),(R u114 Z2798 114),(R u32 (R u20 Z1200 20) 32),(R u32 (R u20 Z1200 20) 32)⟩,⟨(R u101 Z1889 101),Z3158,(R u101 Z1889 101),(R u101 Z1889 101)⟩⟩,⟨⟨(R u79 Z334 79),Z2207,Z3632,(R u79 Z334 79)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2425,(R (R Z4107 u36 36) u100 100),(R u32 (R u12 Z794 12) 32)⟩,⟨(R u92 (R u91 Z1373 91) 92),Z2852,(R u92 (R u91 Z1373 91) 92),(R u92 (R u91 Z1373 91) 92)⟩,⟨Z1957,(R (R Z3234 u59 59) u64 64),Z1957,Z1957⟩⟩,⟨⟨(R u26 (R u12 Z462 12) 26),(R u101 Z2313 101),Z3716,(R u26 (R u12 Z462 12) 26)⟩,⟨(R u91 Z980 91),(R u121 (R u114 Z2516 114) 121),Z4167,(R u91 Z980 91)⟩,⟨(R u78 Z1546 78),Z2910,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2019,(R u124 Z3296 124),Z2019,Z2019⟩⟩⟩,⟨⟨⟨Z35,(R u121 Z2100 121),Z3432,Z35⟩,⟨(R u12 Z576 12),(R u78 Z2365 78),Z3827,(R u12 Z576 12)⟩,⟨(R u21 Z1144 21),(R u124 (R u114 Z2684 114) 124),(R u21 Z1144 21),(R u21 Z1144 21)⟩,⟨(R u114 Z1758 114),(R u57 Z3106 57),(R u114 Z1758 114),(R u114 Z1758 114)⟩⟩,⟨⟨(R u65 Z129 65),(R Z2167 u122 122),Z3564,(R u65 Z129 65)⟩,⟨(R u78 Z720 78),Z2399,Z3882,(R u78 Z720 78)⟩,⟨Z1235,Z2811,Z1235,Z1235⟩,⟨Z1905,(R (R Z3184 u58 58) u64 64),Z1905,Z1905⟩⟩,⟨⟨Z400,(R Z2220 u123 123),Z3665,Z400⟩,⟨(R u79 (R u78 Z807 78) 79),Z2429,Z4114,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1481 85),Z2859,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z1983,Z3245,Z1983,Z1983⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),(R u101 Z2322 101),Z3724,(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R u20 Z1014 20) u28 28),(R (R u114 Z2591 114) u122 122),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨(R u32 Z1562 32),(R u57 Z2925 57),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2046,(R u124 Z3307 124),Z2046,Z2046⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z2112 u97 97),Z3437,(R u65 Z64 65)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u78 Z2371 78),Z3832,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨Z1182,(R (R Z2776 u50 50) u53 53),Z1182,Z1182⟩,⟨Z1785,(R u57 Z3118 57),Z1785,Z1785⟩⟩,⟨⟨(R u20 (R u12 Z155 12) 20),Z2188,Z3570,(R u20 (R u12 Z155 12) 20)⟩,⟨(R u79 Z759 79),Z2414,(R (R Z3906 u36 36) u100 100),(R u79 Z759 79)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2823,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u37 Z1913 37),(R Z3205 u122 122),(R u37 Z1913 37),(R u37 Z1913 37)⟩⟩,⟨⟨Z404,(R u124 Z2252 124),Z3680,Z404⟩,⟨(R u26 (R u20 Z894 20) 26),(R (R Z2460 u44 44) u64 64),Z4124,(R u26 (R u20 Z894 20) 26)⟩,⟨Z1496,(R Z2884 u64 64),Z1496,Z1496⟩,⟨(R u101 Z1988 101),(R Z3259 u123 123),(R u101 Z1988 101),(R u101 Z1988 101)⟩⟩,⟨⟨(R u12 Z516 12),Z2332,Z3759,(R u12 Z516 12)⟩,⟨(R u85 Z1060 85),Z2630,(R u85 Z1060 85),(R u85 Z1060 85)⟩,⟨(R u91 (R u79 Z1596 79) 91),(R u121 Z2939 121),(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2053,Z3319,Z2053,Z2053⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z2141 u44 44) u58 58),Z3510,(R u65 Z69 65)⟩,⟨(R u79 Z656 79),(R u78 Z2375 78),Z3873,(R u79 Z656 79)⟩,⟨(R u32 (R u20 Z1193 20) 32),(R u114 Z2792 114),(R u32 (R u20 Z1193 20) 32),(R u32 (R u20 Z1193 20) 32)⟩,⟨Z1811,(R u121 Z3143 121),Z1811,Z1811⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z2195 u44 44) u59 59),Z3616,(R u78 Z287 78)⟩,⟨(R u79 Z774 79),(R u79 Z2418 79),Z3917,(R u79 Z774 79)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2839,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u101 Z1937 101),(R Z3210 u122 122),(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩,⟨⟨(R u65 Z437 65),(R u37 Z2278 37),Z3710,(R u65 Z437 65)⟩,⟨(R (R (R Z930 u81 81) u84 84) u90 90),Z2483,Z4140,(R (R (R Z930 u81 81) u84 84) u90 90)⟩,⟨(R u32 (R u26 Z1511 26) 32),Z2900,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨(R u101 Z1998 101),(R u124 Z3291 124),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R u91 Z554 91),Z2343,Z3764,(R u91 Z554 91)⟩,⟨(R u21 Z1077 21),(R Z2642 u123 123),(R u21 Z1077 21),(R u21 Z1077 21)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u121 Z2943 121),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨Z2064,Z3325,Z2064,Z2064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2080 57),Z3337,(R u65 Z21 65)⟩,⟨(R u12 Z566 12),(R u78 Z2359 78),Z3817,(R u12 Z566 12)⟩,⟨(R u85 Z1111 85),(R u114 Z2674 114),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u50 50),(R u124 (R u92 Z3098 92) 124),(R (R (R Z1735 u33 33) u36 36) u50 50),(R (R (R Z1735 u33 33) u36 36) u50 50)⟩⟩,⟨⟨(R u65 Z117 65),Z2158,Z3524,(R u65 Z117 65)⟩,⟨(R u78 Z709 78),Z2388,Z3879,(R u78 Z709 78)⟩,⟨(R u32 Z1202 32),Z2799,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u101 Z1891 101),(R (R Z3179 u58 58) u64 64),(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u79 Z335 79),Z2211,Z3639,(R u79 Z335 79)⟩,⟨(R u32 (R u12 Z796 12) 32),(R u79 Z2426 79),(R (R Z4110 u36 36) u100 100),(R u32 (R u12 Z796 12) 32)⟩,⟨(R u92 (R u91 Z1375 91) 92),(R Z2855 u117 117),(R u92 (R u91 Z1375 91) 92),(R u92 (R u91 Z1375 91) 92)⟩,⟨Z1958,(R (R Z3236 u59 59) u64 64),Z1958,Z1958⟩⟩,⟨⟨(R u12 Z463 12),(R u101 Z2316 101),Z3718,(R u12 Z463 12)⟩,⟨(R u91 Z982 91),(R u114 Z2579 114),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R Z1548 u90 90) u96 96),Z2911,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2025,Z3298,Z2025,Z2025⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z2102 121),Z3433,(R u1 Z39 1)⟩,⟨(R (R (R u12 Z588 12) u28 28) u44 44),Z2367,Z3829,(R (R (R u12 Z588 12) u28 28) u44 44)⟩,⟨(R u85 Z1168 85),Z2753,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨(R (R Z1760 u97 97) u100 100),(R u57 Z3111 57),(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩⟩,⟨⟨(R u65 Z130 65),(R Z2168 u122 122),Z3566,(R u65 Z130 65)⟩,⟨(R u78 Z721 78),Z2409,Z3883,(R u78 Z721 78)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2812,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u37 Z1907 37),Z3186,(R u37 Z1907 37),(R u37 Z1907 37)⟩⟩,⟨⟨Z401,(R Z2221 u123 123),Z3666,Z401⟩,⟨(R u79 Z812 79),Z2435,Z4115,(R u79 Z812 79)⟩,⟨(R u85 Z1482 85),Z2862,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z1985 101),Z3251,(R u101 Z1985 101),(R u101 Z1985 101)⟩⟩,⟨⟨(R u78 Z492 78),Z2325,Z3746,(R u78 Z492 78)⟩,⟨(R (R u20 Z1015 20) u28 28),(R Z2615 u59 59),(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R (R Z1579 u15 15) u27 27),(R u57 Z2926 57),(R (R Z1579 u15 15) u27 27),(R (R Z1579 u15 15) u27 27)⟩,⟨Z2047,(R Z3314 u96 96),Z2047,Z2047⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2117,Z3439,(R u65 Z65 65)⟩,⟨(R u79 (R u78 Z647 78) 79),Z2372,Z3854,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u32 (R u20 Z1187 20) 32),(R (R Z2778 u50 50) u53 53),(R u32 (R u20 Z1187 20) 32),(R u32 (R u20 Z1187 20) 32)⟩,⟨(R (R Z1788 u33 33) u36 36),(R u121 Z3132 121),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩⟩,⟨⟨(R u20 (R u12 Z158 12) 20),(R (R Z2191 u44 44) u59 59),Z3608,(R u20 (R u12 Z158 12) 20)⟩,⟨(R u79 Z771 79),(R u79 Z2415 79),Z3908,(R u79 Z771 79)⟩,⟨(R u26 Z1305 26),Z2824,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u101 Z1932 101),(R Z3206 u122 122),(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z405,(R u124 Z2255 124),Z3689,Z405⟩,⟨(R u26 (R u20 Z897 20) 26),(R (R Z2461 u44 44) u64 64),Z4131,(R u26 (R u20 Z897 20) 26)⟩,⟨Z1500,(R Z2885 u64 64),Z1500,Z1500⟩,⟨(R u101 Z1995 101),(R Z3260 u123 123),(R u101 Z1995 101),(R u101 Z1995 101)⟩⟩,⟨⟨(R u12 Z521 12),Z2335,Z3761,(R u12 Z521 12)⟩,⟨(R u85 Z1062 85),Z2636,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R u91 Z1597 91),(R u121 Z2940 121),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2057,Z3320,Z2057,Z2057⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2143 u44 44) u58 58),Z3512,(R u65 Z70 65)⟩,⟨(R u78 Z698 78),Z2382,Z3874,(R u78 Z698 78)⟩,⟨(R u32 Z1196 32),Z2793,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R (R Z1813 u97 97) u100 100),(R u121 Z3144 121),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩⟩,⟨⟨(R u78 Z288 78),Z2197,Z3618,(R u78 Z288 78)⟩,⟨(R u79 Z775 79),Z2420,(R (R Z4103 u36 36) u100 100),(R u79 Z775 79)⟩,⟨(R (R (R u26 Z1314 26) u28 28) u58 58),Z2840,(R (R (R u26 Z1314 26) u28 28) u58 58),(R (R (R u26 Z1314 26) u28 28) u58 58)⟩,⟨(R u101 Z1938 101),Z3211,(R u101 Z1938 101),(R u101 Z1938 101)⟩⟩,⟨⟨(R u65 Z450 65),(R u37 Z2287 37),Z3712,(R u65 Z450 65)⟩,⟨Z936,Z2484,Z4150,Z936⟩,⟨(R u32 (R u26 Z1513 26) 32),Z2906,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨(R u101 Z1999 101),Z3292,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),Z2346,Z3784,(R u91 (R u79 Z555 79) 91)⟩,⟨(R u85 Z1103 85),(R Z2644 u123 123),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),(R u121 Z2944 121),(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R u57 Z2067 57),Z3327,(R u57 Z2067 57),(R u57 Z2067 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2093 121),Z3339,(R u65 Z25 65)⟩,⟨(R u12 Z567 12),Z2361,Z3823,(R u12 Z567 12)⟩,⟨Z1129,(R u124 (R u114 Z2675 114) 124),Z1129,Z1129⟩,⟨(R u114 Z1755 114),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u114 Z1755 114),(R u114 Z1755 114)⟩⟩,⟨⟨(R u65 Z118 65),(R Z2164 u122 122),Z3525,(R u65 Z118 65)⟩,⟨(R u78 Z718 78),Z2390,Z3880,(R u78 Z718 78)⟩,⟨Z1218,(R Z2803 u117 117),Z1218,Z1218⟩,⟨(R u101 Z1895 101),(R (R Z3180 u58 58) u64 64),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u79 Z346 79),(R Z2217 u123 123),Z3645,(R u79 Z346 79)⟩,⟨(R u32 Z797 32),(R u79 Z2427 79),(R (R Z4112 u36 36) u100 100),(R u32 Z797 32)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z2856 u117 117),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u37 Z1959 37),Z3239,(R u37 Z1959 37),(R u37 Z1959 37)⟩⟩,⟨⟨(R u26 (R u12 Z473 12) 26),(R u101 Z2317 101),Z3719,(R u26 (R u12 Z473 12) 26)⟩,⟨(R u20 Z1001 20),(R (R u114 Z2588 114) u122 122),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1553,(R u57 Z2923 57),Z1553,Z1553⟩,⟨Z2031,(R u124 Z3301 124),Z2031,Z2031⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u121 Z2106 121),Z3434,(R u1 Z45 1)⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),(R u78 Z2368 78),Z3830,(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨(R u85 Z1170 85),Z2767,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1765,(R u57 Z3112 57),Z1765,Z1765⟩⟩,⟨⟨Z141,(R Z2169 u122 122),Z3568,Z141⟩,⟨(R u78 Z722 78),Z2411,Z3885,(R u78 Z722 78)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2814,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u37 Z1910 37),Z3187,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z402,(R Z2222 u123 123),Z3668,Z402⟩,⟨(R u78 Z818 78),Z2437,Z4120,(R u78 Z818 78)⟩,⟨(R u85 Z1490 85),(R Z2881 u64 64),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u101 Z1986 101),Z3252,(R u101 Z1986 101),(R u101 Z1986 101)⟩⟩,⟨⟨(R u78 Z503 78),Z2329,Z3756,(R u78 Z503 78)⟩,⟨(R u21 Z1044 21),(R Z2616 u59 59),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u91 (R u79 Z1591 79) 91),(R u57 Z2927 57),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2051,Z3317,Z2051,Z2051⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z2138 u44 44) u58 58),Z3508,(R u65 Z67 65)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z2373 78),Z3861,(R u79 (R u78 Z648 78) 79)⟩,⟨(R u32 Z1190 32),(R u114 Z2790 114),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z1808,(R u121 Z3137 121),Z1808,Z1808⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z2193 u44 44) u59 59),Z3614,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u79 Z772 79),Z2416,Z3909,(R u79 Z772 79)⟩,⟨(R (R (R u26 Z1310 26) u28 28) u58 58),Z2837,(R (R (R u26 Z1310 26) u28 28) u58 58),(R (R (R u26 Z1310 26) u28 28) u58 58)⟩,⟨(R u101 Z1934 101),(R Z3207 u122 122),(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩,⟨⟨(R u1 Z421 1),(R u124 Z2261 124),Z3707,(R u1 Z421 1)⟩,⟨(R u26 Z900 26),Z2462,Z4132,(R u26 Z900 26)⟩,⟨(R u32 (R u26 Z1501 26) 32),Z2887,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨(R u101 Z1996 101),(R Z3262 u123 123),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),Z2340,Z3762,(R u91 (R u79 Z550 79) 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2639,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R u121 Z2941 121),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨(R Z2058 u100 100),Z3321,(R Z2058 u100 100),(R Z2058 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z2145,Z3515,(R u65 Z71 65)⟩,⟨(R u78 Z701 78),Z2383,Z3875,(R u78 Z701 78)⟩,⟨(R u32 Z1197 32),(R u114 Z2796 114),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R (R Z1814 u97 97) u100 100),(R u121 Z3150 121),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩⟩,⟨⟨Z300,Z2198,Z3619,Z300⟩,⟨(R u79 Z776 79),(R u79 Z2421 79),(R (R Z4104 u36 36) u100 100),(R u79 Z776 79)⟩,⟨(R u92 (R u91 Z1369 91) 92),Z2849,(R u92 (R u91 Z1369 91) 92),(R u92 (R u91 Z1369 91) 92)⟩,⟨(R u101 Z1939 101),(R (R Z3232 u59 59) u64 64),(R u101 Z1939 101),(R u101 Z1939 101)⟩⟩,⟨⟨Z455,(R u101 Z2307 101),Z3713,Z455⟩,⟨(R u20 Z943 20),Z2485,Z4163,(R u20 Z943 20)⟩,⟨(R u26 Z1518 26),Z2907,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u101 Z2000 101),Z3293,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R u79 Z556 79),(R Z2353 u14 14),Z3786,(R u79 Z556 79)⟩,⟨(R u85 Z1107 85),(R Z2645 u123 123),(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u57 Z2070 57),Z3328,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2341952 ok2341952)
