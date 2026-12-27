import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s2596745 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359067) (lf 57349) (lf 57349)) (lf 12148121765) (lf 1679437) (lf 16980484269)) (node (node (lf 110512261111943) (lf 3441023) (lf 110512261111943) (lf 110512261111943)) (lf 3288719399) (lf 5704933395) (lf 16712130775)) (node (node (lf 86321931657363) (lf 136353669906516) (lf 86321931657363) (lf 86321931657363)) (lf 170427658059798) (lf 51133398294557) (lf 141304358887647)) (node (lf 102814874558611) (lf 117111747322053) (lf 53332555735073) (lf 3457321))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (lf 127005338427527) (lf 14832738445) (lf 140203773255855)) (node (node (lf 112710479093893) (lf 1245208) (lf 112710479093893) (lf 112710479093893)) (lf 12819226767) (lf 1531274456545771540) (lf 1153058410180968632)) (node (node (lf 6641530511650192507012) (lf 139654620758136) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8254906427) (lf 139103322218715) (lf 3187075)) (node (lf 86322065875085) (lf 56629748359175) (lf 1859683) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (lf 101716168319113) (lf 14027448463) (lf 811091)) (node (node (lf 1204243) (lf 126454307012636) (lf 1204243) (lf 1204243)) (lf 434227) (lf 1540282755446358086) (lf 2072701)) (node (lf 5838659591) (lf 68723570745373) (lf 8265136760400524181660) (lf 3326217)) (node (lf 4228079639) (lf 127008023044231) (lf 61029808136231) (lf 3227973))) (node (node (node (lf 40133315338245) (lf 3506553) (lf 40133315338245) (lf 40133315338245)) (lf 7315267629) (lf 53331750363153) (lf 1859795)) (node (node (lf 29139004465171) (lf 1736788) (lf 29139004465171) (lf 29139004465171)) (lf 101716973740197) (lf 8255152219) (lf 9445872513900345131196)) (node (lf 101715631349911) (lf 1564735) (lf 6376087639) (lf 3522845)) (node (lf 53328528744465) (lf 110514274869385) (lf 15638257865) (lf 3260747)))) (node (node (node (node (lf 1204357) (lf 3277149) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 6241755205) (lf 1957999)) (node (node (lf 92919001325701) (lf 83572547584016) (lf 92919001325701) (lf 92919001325701)) (lf 3154436111) (lf 14430150867) (lf 2039929)) (node (node (lf 117108525670547) (lf 126458199326806) (lf 117108525670547) (lf 117108525670547)) (lf 136901614280873) (lf 53332555767837) (lf 9445881521099733975230)) (node (lf 119859250946194) (lf 117111478853765) (lf 12986944728738600452128) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3424615) (lf 13221601413) (lf 13221601413)) (lf 26940786663461) (lf 5436465223) (lf 7449976913)) (node (node (lf 113811198713999) (lf 123155503644696) (lf 113811198713999) (lf 113811198713999)) (lf 26941189333009) (lf 121510330785941) (lf 8389615675)) (node (lf 47830433718291) (lf 12685107355) (lf 139103053766813) (lf 3260675)) (node (lf 121506572181645) (lf 12027664488512367419398) (lf 15906709669) (lf 3424567))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (lf 8560118005452542083208) (lf 16040845519) (lf 2023669)) (node (node (lf 82814444134824463330082835) (lf 1376296) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 417811) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (lf 117657878806662) (lf 103916399665309) (lf 9298167940976408625308) (lf 3391763)) (node (lf 6375858191) (lf 1646665) (lf 1612349146650951718) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 3277179) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 114912858284177) (lf 16980582645)) (node (node (lf 29139004497941) (lf 2031736) (lf 29139004497941) (lf 29139004497941)) (lf 101716973625493) (lf 14832853203) (lf 9445872510601273245884)) (node (lf 101715094446217) (lf 516143) (lf 8523604055) (lf 3227941)) (node (lf 123705863905425) (lf 936859236700815496) (lf 128108608430249) (lf 3375445)))) (node (node (node (node (lf 1409359877) (lf 3408225) (lf 1409359877) (lf 1409359877)) (lf 6912548903) (lf 14027432133) (lf 8523735119)) (node (node (lf 110511187435657) (lf 117657408552976) (lf 110511187435657) (lf 110511187435657)) (lf 91277957943850287122137102) (lf 14430134419) (lf 3080313)) (node (node (lf 117108525703317) (lf 126458870415456) (lf 117108525703317) (lf 117108525703317)) (lf 136351858458792) (lf 68725718556749) (lf 141304359002361)) (node (lf 51131384569883) (lf 13758931077) (lf 141302345474209) (lf 3326251))) (node (node (node (lf 7231862348606289805445) (lf 3178861) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1333091880732508196) (lf 7449731143) (lf 202317522370640)) (node (node (lf 82209907429036952849072136) (lf 139648178307096) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288703017) (lf 990909030104334484) (lf 13946306041455445753914)) (node (lf 1677910023) (lf 9224227824150620029082) (lf 139103322218701) (lf 3416479)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 1099008067021586596) (lf 3391803))) (node (node (node (lf 13356032135) (lf 3391859) (lf 13356032135) (lf 13356032135)) (lf 163831125229612) (lf 5436465225) (lf 2007219)) (node (node (lf 10403111059) (lf 136350717116456) (lf 10403111059) (lf 10403111059)) (lf 102266662445202) (lf 1108007568553951430) (lf 1711436585126035516)) (node (lf 18143619768329) (lf 139100905971885) (lf 6510338139) (lf 3227925)) (node (lf 2214830097) (lf 44535120437257) (lf 131407143297191) (lf 3408201))) (node (node (node (lf 79790579942186610048679940) (lf 3391869) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906250925) (lf 123709085556881) (lf 2072821)) (node (node (lf 46732801155093) (lf 117661166649416) (lf 46732801155093) (lf 46732801155093)) (lf 9002857885867424759956) (lf 14698569883) (lf 1720444884832075870)) (node (lf 828746454143238280) (lf 12819316910) (lf 123710025162959) (lf 3162407)) (node (lf 29139809902597) (lf 1044949476249731208) (lf 136904835670185) (lf 3490133)))) (node (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (lf 10847144907794660253702) (lf 14832738501) (lf 13503584176538181550126)) (node (node (lf 9887797121270329483268) (lf 138548129792016) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040468655) (lf 51132995625029) (lf 9445854497302812360888)) (node (node (lf 99516339626117) (lf 136354877866086) (lf 99516339626117) (lf 99516339626117)) (lf 4094124083) (lf 105180088500219139439820828) (lf 141304291885280)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 1153045214564941984) (lf 3375413))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (lf 1333091880732491784) (lf 100949364644900102929432590) (lf 202317387923504)) (node (node (lf 7674638247921714299016) (lf 109961632350236) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 1098999269653250196) (lf 17114816731)) (node (lf 5838659603) (lf 68723570860061) (lf 121510330736797) (lf 3547567)) (node (lf 2214780943) (lf 127007083520135) (lf 1099008067021340836) (lf 3326269))) (node (node (node (lf 22541666164743) (lf 3408249) (lf 22541666164743) (lf 22541666164743)) (lf 12483674284) (lf 5436448841) (lf 2023603)) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (lf 1387137825643986964) (lf 1108007568553853078) (lf 141304224653501)) (node (lf 1261025489527685128) (lf 1135011022429913260) (lf 69825498701903) (lf 3424537)) (node (lf 6509830161) (lf 1477224663142154248) (lf 9076843046387410583718) (lf 3539273))) (node (node (node (lf 92918464454791) (lf 3539325) (lf 92918464454791) (lf 92918464454791)) (lf 12684992653) (lf 1008921229322190992) (lf 2007221)) (node (node (lf 46732801122309) (lf 139651399532616) (lf 46732801122309) (lf 46732801122309)) (lf 3422871575) (lf 53332555817045) (lf 14093884496544365527102)) (node (lf 1946378259) (lf 46734412161093) (lf 140202699579599) (lf 3326247)) (node (lf 11611218085) (lf 1695949) (lf 8389500973) (lf 3424599))))) (node (node (node (node (node (lf 155653) (lf 3391835) (lf 155653) (lf 155653)) (lf 11611185285) (lf 5436448837) (lf 15906480301)) (node (node (lf 84122371432581) (lf 3473791) (lf 84122371432581) (lf 84122371432581)) (lf 4228259887) (lf 6107619411) (lf 17114783975)) (node (node (lf 99516071190675) (lf 138552693194836) (lf 99516071190675) (lf 99516071190675)) (lf 170428463366166) (lf 68725718605853) (lf 141304358887615)) (node (lf 120407060603027) (lf 13758963909) (lf 1585320401457348688) (lf 3506473))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (lf 95668787273862) (lf 15906480269) (lf 139654017630414)) (node (node (lf 918828892453707908) (lf 109961363914776) (lf 918828892453707908) (lf 918828892453707908)) (lf 16040583343) (lf 1531270608053633044) (lf 2056315)) (node (node (lf 1237015) (lf 139654889193596) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 123709890977949) (lf 3195139)) (node (lf 103914654638229) (lf 56630687948871) (lf 23757373539) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (lf 128105521225897) (lf 14966972615) (lf 811059)) (node (node (lf 1543675923) (lf 136349911810076) (lf 1543675923) (lf 1543675923)) (lf 3959857203) (lf 1540282755446358038) (lf 68727732019293)) (node (lf 118207768879251) (lf 11658617006051033448476) (lf 9298167940976811344028) (lf 3326221)) (node (lf 6375858203) (lf 963883583378350214) (lf 1612349146651181126) (lf 3260741))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 22541666164741) (lf 22541666164741)) (lf 4094009381) (lf 5436416017) (lf 1859763)) (node (node (lf 46731190509587) (lf 1753174) (lf 46731190509587) (lf 46731190509587)) (lf 101716973740181) (lf 6376087635) (lf 9445872513900345000124)) (node (lf 101715094462601) (lf 516155) (lf 8523604059) (lf 3490079)) (node (lf 88521223381137) (lf 128107132035271) (lf 15638257833) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3342685) (lf 1204359) (lf 1204359)) (lf 3154452519) (lf 7315497029) (lf 8523735143)) (node (node (lf 110511187370117) (lf 85771570872336) (lf 110511187370117) (lf 110511187370117)) (lf 7449468967) (lf 14698586323) (lf 3080313)) (node (node (lf 117110136283283) (lf 136353804124246) (lf 117110136283283) (lf 117110136283283)) (lf 136901614280857) (lf 68725987057741) (lf 9445881521099197104318)) (node (lf 1286173) (lf 13490495621) (lf 1585320401457250336) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3457383) (lf 11074183301) (lf 11074183301)) (lf 22542605918217) (lf 6376005711) (lf 7449976881)) (node (node (lf 113261375774854) (lf 126454038577176) (lf 113261375774854) (lf 113261375774854)) (lf 3288719401) (lf 117112149942421) (lf 8523833435)) (node (lf 1677910023) (lf 12819325107) (lf 123709890928845) (lf 3293443)) (node (lf 121508719730829) (lf 12027736546106405347334) (lf 15637979301) (lf 3473719))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (lf 8560118009301034123400) (lf 16040714383) (lf 2056437)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 122609976631495) (lf 1711436586065690684)) (node (lf 1253401) (lf 139100906021045) (lf 1826911) (lf 3490067)) (node (lf 10551960982613844508694) (lf 44535120453701) (lf 131407277777095) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 3309947) (lf 40133852274697) (lf 40133852274697)) (lf 11879686309) (lf 123709085573265) (lf 2040053)) (node (node (lf 46731190542357) (lf 2064508) (lf 46731190542357) (lf 46731190542357)) (lf 103915996881045) (lf 16846135515) (lf 2089087)) (node (lf 6789122479188201341064) (lf 8523341871) (lf 8523604047) (lf 3260709)) (node (lf 88521156264080) (lf 8560226109437932765320) (lf 16712016073) (lf 3391829)))) (node (node (node (node (lf 2483101701) (lf 3440993) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 14832771277) (lf 8523735087)) (node (node (lf 110512261177481) (lf 123154966773776) (lf 110512261177481) (lf 110512261177481)) (lf 11879702695) (lf 14698569875) (lf 3080313)) (node (node (lf 99516071190661) (lf 136354475212896) (lf 99516071190661) (lf 99516071190661)) (lf 136351858360472) (lf 51132995575837) (lf 141304359002337)) (node (lf 51129505521685) (lf 14295801989) (lf 141302345375905) (lf 3440943))) (node (node (node (lf 1105927) (lf 3309933) (lf 1105927) (lf 1105927)) (lf 10920688686960707141640) (lf 5302181903) (lf 202317522370608)) (node (node (lf 114910844690577) (lf 92369446043676) (lf 114910844690577) (lf 114910844690577)) (lf 3288670225) (lf 1098999269653364884) (lf 17114833147)) (node (lf 47830433718279) (lf 1548349) (lf 123709890863261) (lf 3449251)) (node (lf 8117414157133615939724) (lf 113812943986823) (lf 1062977070576468132) (lf 3178813))) (node (node (node (lf 7305658333200028598407) (lf 3506547) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1433773) (lf 6510223439) (lf 2056439)) (node (node (lf 12013723795) (lf 138549740404776) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 999917328870719638) (lf 141304224768237)) (node (lf 18143619751945) (lf 139100905971869) (lf 53332690001999) (lf 3277077)) (node (lf 6509830173) (lf 1477224663142154308) (lf 9076870068535266394310) (lf 3424585))) (node (node (node (lf 79791760533807327459983364) (lf 3416479) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12684992677) (lf 123709085524113) (lf 16980549845)) (node (node (lf 29139004465157) (lf 123158724870216) (lf 29139004465157) (lf 29139004465157)) (lf 9002839869819446395028) (lf 16846119067) (lf 1720444884832075838)) (node (lf 828750302635278472) (lf 17047216314) (lf 140202833862871) (lf 3211559)) (node (lf 29140078338053) (lf 647245) (lf 1117020816129196200) (lf 3539285)))) (node (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (lf 96218610196615) (lf 15906480325) (lf 140203773452495)) (node (node (lf 86321394720901) (lf 139647641436176) (lf 86321394720901) (lf 86321394720901)) (lf 12819226791) (lf 51132995624981) (lf 1153058410315284664)) (node (node (lf 117108525670533) (lf 138553901154406) (lf 117108525670533) (lf 117108525670533)) (lf 8254890043) (lf 105181121531399715726917660) (lf 141304291852512)) (node (lf 85837127663781805736230924) (lf 56630151028807) (lf 9445746397716005126304) (lf 3391797))) (node (node (node (lf 2617434119) (lf 3285391) (lf 2617434119) (lf 2617434119)) (lf 101716168335525) (lf 14027448519) (lf 1007715)) (node (node (lf 7674638256168252850316) (lf 116558702215196) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318457409704) (lf 1761367) (lf 17114816699)) (node (lf 188423) (lf 33538661785629) (lf 139103053717661) (lf 3383707)) (node (lf 4228128791) (lf 127008023109831) (lf 1892455) (lf 3350935))) (node (node (node (lf 40133852209159) (lf 3424633) (lf 40133852209159) (lf 40133852209159)) (lf 1417261) (lf 6510223437) (lf 2056419)) (node (node (lf 15944596496403) (lf 123157382692916) (lf 15944596496403) (lf 15944596496403)) (lf 11363464594523139899412) (lf 9076798001593970114710) (lf 141304224522429)) (node (lf 1261025489527668744) (lf 1135011022429913244) (lf 6510338127) (lf 3473689)) (node (lf 18143888220177) (lf 1477224663142137864) (lf 9076870068535266164902) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 3359103) (lf 110510650499207) (lf 110510650499207)) (lf 15906349229) (lf 1728595) (lf 16443416757)) (node (node (lf 83417800140907063963435012) (lf 117661971955796) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 4228177943) (lf 68725987057755) (lf 141304358985967)) (node (lf 3959660571) (lf 46734143692805) (lf 1843297) (lf 3375401)) (node (lf 99517145063557) (lf 1794253) (lf 7315497005) (lf 3473751))))) (node (node (node (node (node (lf 141838207991812) (lf 3178845) (lf 141838207991812) (lf 141838207991812)) (lf 12148056197) (lf 6241787981) (lf 139104127393965)) (node (node (lf 92918464454789) (lf 3506559) (lf 92918464454789) (lf 92918464454789)) (lf 7449485359) (lf 5839151123) (lf 17114783959)) (node (node (lf 117108257235091) (lf 139652204838996) (lf 117108257235091) (lf 117108257235091)) (lf 1396149972701069334) (lf 53332555767885) (lf 9445881521099734106334)) (node (lf 120409073885339) (lf 112713432342661) (lf 12986944728738600452128) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3359079) (lf 10000375941) (lf 10000375941)) (lf 126455515504774) (lf 8707854109071898083468) (lf 131407076245678)) (node (node (lf 5301739535) (lf 116558433779736) (lf 5301739535) (lf 5301739535)) (lf 16040452239) (lf 1531274456545656852) (lf 8523849851)) (node (lf 1677910035) (lf 12819341499) (lf 139103053766869) (lf 3227907)) (node (lf 121506840682645) (lf 56630151012359) (lf 1892579) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (lf 6789194545579406164104) (lf 16040714439) (lf 679987)) (node (node (lf 3422724115) (lf 138548935098396) (lf 3422724115) (lf 3422724115)) (lf 3557187603) (lf 1540278906820018198) (lf 68727731888189)) (node (lf 118207768879239) (lf 11658900734477227950124) (lf 9298167940976811278492) (lf 3522833)) (node (lf 4228046863) (lf 1035941177416278150) (lf 1612349146651181094) (lf 3293509))) (node (node (node (lf 40133852209157) (lf 3187075) (lf 40133852209157) (lf 40133852209157)) (lf 3020201997) (lf 6510223377) (lf 1728691)) (node (node (lf 46732801122323) (lf 1835104) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447589) (lf 104576584825608357357961242) (lf 9445872513899808129212)) (node (lf 88520954912905) (lf 8523341883) (lf 69825364418639) (lf 3178789)) (node (lf 123705863938201) (lf 114912455614601) (lf 136904835915977) (lf 3342667)))) (node (node (node (node (lf 9798992004) (lf 3318163) (lf 9798992004) (lf 9798992004)) (lf 56628003282983) (lf 5167947789) (lf 7449927759)) (node (node (lf 110512261111941) (lf 1179664) (lf 110512261111941) (lf 110512261111941)) (lf 4228243471) (lf 14295916691) (lf 3080313)) (node (node (lf 86321931657349) (lf 138552827412566) (lf 86321931657349) (lf 86321931657349)) (lf 136901614182553) (lf 53332555702301) (lf 9445881518900173848766)) (node (lf 18143888236565) (lf 14295867589) (lf 1585320401323032608) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3506535) (lf 13221666949) (lf 13221666949)) (lf 26940786663433) (lf 7449747535) (lf 7449747505)) (node (node (lf 26940249612297) (lf 136349643374616) (lf 26940249612297) (lf 26940249612297)) (lf 3288719377) (lf 121510330671253) (lf 8523833403)) (node (lf 204823) (lf 12819325083) (lf 139103322218709) (lf 3326211)) (node (lf 6936696433977169445004) (lf 12027736550504854511622) (lf 15906414757) (lf 3506487))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (lf 8560118009301034107016) (lf 1712209) (lf 2007267)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 12148170899) (lf 118211661586583) (lf 1711436586065559612)) (node (lf 18143619768341) (lf 139100906021021) (lf 53332690034775) (lf 3522835)) (node (lf 1318945) (lf 40136939708425) (lf 128108608413863) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 3342715) (lf 40134926016521) (lf 40134926016521)) (lf 12685025453) (lf 123709085556937) (lf 16712114389)) (node (node (lf 29138736029701) (lf 2080894) (lf 29138736029701) (lf 29138736029701)) (lf 6936804533563976614036) (lf 14832853147) (lf 69827243532351)) (node (lf 720660063086346376) (lf 1040447) (lf 123710025195735) (lf 3309861)) (node (lf 1351717) (lf 1044945627757707400) (lf 16712016041) (lf 3424597)))) (node (node (node (node (lf 4630585349) (lf 3473761) (lf 4630585349) (lf 4630585349)) (lf 6912598055) (lf 15906513101) (lf 69826438291535)) (node (node (lf 110512261243017) (lf 126453501706256) (lf 110512261243017) (lf 110512261243017)) (lf 12819243183) (lf 981902380739747986) (lf 3080313)) (node (node (lf 117108257235077) (lf 138553498501216) (lf 117108257235077) (lf 117108257235077)) (lf 1531963) (lf 68725718556701) (lf 141304358969569)) (node (lf 51131384602653) (lf 954875284611965060) (lf 1153045214564942032) (lf 3457327))) (node (node (node (lf 1543577607) (lf 3342701) (lf 1543577607) (lf 1543577607)) (lf 1333088032240467976) (lf 7449862223) (lf 1657385143260282928)) (node (node (lf 6493974569610265067656) (lf 98966515908636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11215841098488869093392) (lf 1098995421161226388) (lf 16980599003)) (node (lf 5838675991) (lf 33539064504349) (lf 139103322218653) (lf 3482023)) (node (lf 8117414157133615890572) (lf 127008023060679) (lf 1099005867595432100) (lf 3244349))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (lf 1532077) (lf 5436465169) (lf 2023651)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 1387141674136125476) (lf 1108007568553951382) (lf 141304224768221)) (node (lf 1261025489527685140) (lf 139100905906333) (lf 69825498701911) (lf 3375385)) (node (lf 2214797329) (lf 12101424440460528091144) (lf 9076870068535266394278) (lf 3457353))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611185293) (lf 1008921229322191048) (lf 16980549813)) (node (node (lf 46731190509573) (lf 126457259802696) (lf 46731190509573) (lf 46731190509573)) (lf 9002857884217955877012) (lf 9224371956933029675162) (lf 1720444884831944766)) (node (lf 828750302635262088) (lf 17047216302) (lf 140202833862863) (lf 3227943)) (node (lf 1315075283132653572) (lf 745551) (lf 1941613) (lf 3359063)))) (node (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 13758931085) (lf 140203773452463)) (node (node (lf 95118293082253) (lf 85772107743256) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 51132995510293) (lf 1121531563521933496)) (node (node (lf 117110136348821) (lf 139653412798566) (lf 117110136348821) (lf 117110136348821)) (lf 4228341811) (lf 105181121517887267174711324) (lf 141304157634784)) (node (lf 88521223397525) (lf 56630687899719) (lf 1153045214564843680) (lf 3424565))) (node (node (node (lf 4764917767) (lf 3309935) (lf 4764917767) (lf 4764917767)) (lf 101716705222823) (lf 14966989007) (lf 1007699)) (node (node (lf 7674638256168252850312) (lf 117658213859356) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318457409680) (lf 47834326425623) (lf 16846119099)) (node (lf 5838659591) (lf 68723570810925) (lf 139103053652125) (lf 3178761)) (node (lf 6375612439) (lf 118211393151111) (lf 61029808365639) (lf 3547567))) (node (node (node (lf 40134925950983) (lf 3449251) (lf 40134925950983) (lf 40134925950983)) (lf 3288703013) (lf 53331750395921) (lf 2056403)) (node (node (lf 29138736029715) (lf 138550545711156) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 1794139) (lf 139104127525053)) (node (lf 88520954929301) (lf 1135011022429847708) (lf 8523620447) (lf 3490073)) (node (lf 53328528777241) (lf 114912455614661) (lf 9076870067985174806694) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 3383707) (lf 92919001325703) (lf 92919001325703)) (lf 15906218125) (lf 5839167571) (lf 17114800375)) (node (node (lf 83418980732527781374738436) (lf 123159530176596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 170428463464486) (lf 53332555816989) (lf 141304358985951)) (node (lf 6107144219) (lf 1459208065542299652) (lf 53332690051105) (lf 3408169)) (node (lf 12148088997) (lf 1794255) (lf 1639378441399271468) (lf 3490135))))) (node (node (node (node (node (lf 1106053) (lf 3244381) (lf 1106053) (lf 1106053)) (lf 810742502202318980) (lf 7315529805) (lf 138554371571884)) (node (node (lf 110510650499205) (lf 3539327) (lf 110510650499205) (lf 110510650499205)) (lf 4228243495) (lf 6107586579) (lf 16577781975)) (node (node (lf 99516339626131) (lf 123159664394326) (lf 99516339626131) (lf 99516339626131)) (lf 101716973658265) (lf 68725987057749) (lf 9445881521099734106302)) (node (lf 102265051635858) (lf 14295834821) (lf 1585320401457348640) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3408231) (lf 11074117765) (lf 11074117765)) (lf 1384489) (lf 1695823) (lf 139654017433774)) (node (node (lf 113809185431687) (lf 117657945423896) (lf 113809185431687) (lf 113809185431687)) (lf 1450033) (lf 121510330785989) (lf 8389615707)) (node (lf 1677910035) (lf 12685107379) (lf 121510733455517) (lf 3252619)) (node (lf 121508719763613) (lf 56630687883271) (lf 15906709701) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (lf 8560081976655523119240) (lf 13893165199) (lf 1666398938913718322)) (node (node (lf 5570207763) (lf 139648446742556) (lf 5570207763) (lf 5570207763)) (lf 483379) (lf 1540282755446259734) (lf 68726792364093)) (node (lf 83573018345606) (lf 11658900734477227884572) (lf 9298154428528259072156) (lf 3358995)) (node (lf 6375858199) (lf 1035945575865442438) (lf 1612345298024710182) (lf 3342661))) (node (node (node (lf 40134925950981) (lf 3219847) (lf 40134925950981) (lf 40134925950981)) (lf 7315234853) (lf 123709085573321) (lf 9224480056518695862450)) (node (node (lf 15944596496389) (lf 1884262) (lf 15944596496389) (lf 15944596496389)) (lf 103916265447573) (lf 14967087323) (lf 9335178535360133824700)) (node (lf 101715631349909) (lf 8523341883) (lf 6376054863) (lf 3195173)) (node (lf 123705863938193) (lf 1044949476249747652) (lf 136904835915945) (lf 3359055)))) (node (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (lf 2751782919) (lf 7315628109) (lf 7449927727)) (node (node (lf 92919001391241) (lf 109960827043856) (lf 92919001391241) (lf 92919001391241)) (lf 7449600047) (lf 14698602707) (lf 3080313)) (node (node (lf 99516339658901) (lf 139652339056726) (lf 99516339658901) (lf 99516339658901)) (lf 101716906541208) (lf 68725987057693) (lf 9408965512754617893054)) (node (lf 51129237069845) (lf 117111747289221) (lf 141302345474257) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3539303) (lf 13221798021) (lf 13221798021)) (lf 26940786647049) (lf 6375989319) (lf 7315529777)) (node (node (lf 82209907429036952849072140) (lf 138548666662936) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 26941055115281) (lf 1098999269653364932) (lf 8255135803)) (node (lf 5838675991) (lf 12550824091) (lf 123709890928797) (lf 3350935)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 1099008067021586628) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3359091) (lf 13355901063) (lf 13355901063)) (lf 385069) (lf 53331750412361) (lf 2007251)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (lf 12550824083) (lf 122609976533143) (lf 14020088513050138345532)) (node (lf 13745439023113) (lf 103915996946589) (lf 69825498701915) (lf 3178773)) (node (lf 2214830105) (lf 44535120453641) (lf 127008828350631) (lf 3375433))) (node (node (node (lf 40134926082057) (lf 3375485) (lf 40134926082057) (lf 40134926082057)) (lf 11879686285) (lf 114912724066449) (lf 16712114357)) (node (node (lf 46730922074117) (lf 116561655005256) (lf 46730922074117) (lf 46730922074117)) (lf 9002857885867424759972) (lf 16846151899) (lf 69826438225983)) (node (lf 828750302635278484) (lf 8523341871) (lf 140202833862875) (lf 3326245)) (node (lf 29140078370853) (lf 1044949476249747592) (lf 15638012073) (lf 3473749)))) (node (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (lf 6912532487) (lf 14027432077) (lf 69826438291503)) (node (node (lf 7379454317793297612932) (lf 136349106503696) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702671) (lf 1744981) (lf 1153058410315284712)) (node (node (lf 117110136316053) (lf 139653010145376) (lf 117110136316053) (lf 117110136316053)) (lf 4228358203) (lf 68725718491165) (lf 141304224751841)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 1013431976714698912) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (lf 1333091880732508168) (lf 7449731087) (lf 202317522141232)) (node (node (lf 7674566190327676371080) (lf 1277980) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 97318524493969) (lf 9003002017000365523092) (lf 16980598971)) (node (lf 188435) (lf 68723570860085) (lf 139103053717709) (lf 3514795)) (node (lf 4228128795) (lf 118210990497927) (lf 1099008066618687652) (lf 3277117))) (node (node (node (lf 13745036271623) (lf 3375481) (lf 13745036271623) (lf 13745036271623)) (lf 1532079) (lf 53331750395977) (lf 2023635)) (node (node (lf 14161240211) (lf 1474612) (lf 14161240211) (lf 14161240211)) (lf 1387141674136125460) (lf 1108003719927611542) (lf 141304224653533)) (node (lf 1261021641035644936) (lf 851282596235411612) (lf 6510338135) (lf 3408153)) (node (lf 6509830169) (lf 1477220814650114056) (lf 8781695141208057757862) (lf 3490121))) (node (node (node (lf 84122371432583) (lf 3506557) (lf 84122371432583) (lf 84122371432583)) (lf 15906218149) (lf 941365585509941392) (lf 2007253)) (node (node (lf 46732801187861) (lf 138551887888456) (lf 46732801187861) (lf 46732801187861)) (lf 9002857885867424645268) (lf 1810525) (lf 1720444884026638398)) (node (lf 1269787) (lf 1613893) (lf 140202699612375) (lf 3309863)) (node (lf 1315079681447600132) (lf 181425459019852) (lf 8389501005) (lf 3408215)))) (node (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (lf 127004935774343) (lf 15906611405) (lf 131407143362735)) (node (node (lf 112710479126669) (lf 98966247473176) (lf 112710479126669) (lf 112710479126669)) (lf 16040452263) (lf 1531274456545771588) (lf 1153058410315186360)) (node (node (lf 117110136283269) (lf 138555109113976) (lf 117110136283269) (lf 117110136283269)) (lf 4228341787) (lf 123709890978005) (lf 3162371)) (node (lf 103914654638235) (lf 47833655336967) (lf 1153045214430625952) (lf 3473717))) (node (node (node (lf 4765048839) (lf 3342703) (lf 4765048839) (lf 4765048839)) (lf 101716168335497) (lf 16040730831) (lf 1007667)) (node (node (lf 7674638256168252833928) (lf 123155772080156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 52232641372183) (lf 1144052860663316666)) (node (lf 712727) (lf 68723570810909) (lf 9298167940976811344076) (lf 3211529)) (node (lf 6375858209) (lf 127007486173319) (lf 56631493189671) (lf 3178821))) (node (node (node (lf 22541129293829) (lf 3473785) (lf 22541129293829) (lf 22541129293829)) (lf 4094042157) (lf 6510223433) (lf 2056371)) (node (node (lf 46730922074131) (lf 1638472) (lf 46730922074131) (lf 46730922074131)) (lf 103916265447603) (lf 6376104027) (lf 9445872513900345131228)) (node (lf 101715094462613) (lf 1135011022027194524) (lf 69825364451415) (lf 3522841)) (node (lf 53328528777233) (lf 128106595147973) (lf 16712016103) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 3408255) (lf 110511187370119) (lf 110511187370119)) (lf 1433647) (lf 6107603027) (lf 16712130791)) (node (node (lf 83418980840616371454885892) (lf 126458065109076) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 170428463464470) (lf 68725718605909) (lf 141304358953199)) (node (lf 6107127827) (lf 1459212463857246212) (lf 53332689952801) (lf 3424553)) (node (lf 11342749829) (lf 14631420108) (lf 16980484301) (lf 3539287))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1302492c39d0981 0x32493c3a30aa6 0x204a494c0770106 0x161c3acc75910ba) (w 0x3c428381551257 0xbb432882f6925b 0xbde08c81fb05db 0xdb4497c6a50de9)) (q (w 0x24ce23e84c29263 0x24d613982750359 0x24de364863d093d 0x3249cc63d0de9) (w 0x1b9249dc07f0116 0x131a372c6e90c96 0x3c416b46e98aae 0x134249fc2c1127b))) (q (q (w 0x1fd24a0c6850af2 0x25163e7894390fa 0x190c1804947898e 0x21f43d249498b8e) (w 0xbfc4a6c7551297 0x25461608155129f 0x1574498495381e2 0x255e439887092ab)) (q (w 0x256e36489599022 0x257602c80630009 0x16ce2d9864d0b71 0x9441b5820b05f9) (w 0x1c9c3b2878b03ea 0x1438f87250e42 0x257e09a81548b73 0xbd24b0c60b0de5)))) (q (q (q (w 0x258e33284ab03fa 0xffc05180a70171 0x195c32e870492cb 0x674066818692cf) (w 0x6d41948188833b 0x250c3aa4969835e 0x1bd431f82fe92d7 0x1cdc44087ad12db)) (q (w 0x25be3fc87fd0e66 0x324b8c6450985 0x12cc01689738212 0x193c2584975895e) (w 0x197425944b18972 0x25de33986df0973 0x4fc4bcc2c105fd 0x25f635986de92f7))) (q (q (w 0x11f4250497f8ce6 0x260e34284d49303 0x21bc4c2c87d10f5 0x1a942b486cd0dea) (w 0x15a44b784c2930f 0x13624c4c47d027e 0xebc269c4d30cae 0xe2425a44d98ae2)) (q (w 0x3a416b498b823e 0x1ba609786e8931b 0x23a44c7c30d1191 0x19a4388897c9323) (w 0x264e184869c92fb 0x23ac4cac71711c9 0x266632986de932f 0x215a4cdc3071191))))) (q (q (q (q (w 0x2676347887b10fa 0x1fa24cfc1170965 0x23aa4d0c7f510fa 0x269647689a38e22) (w 0x1a7e35086490d3d 0x203a350c6b30dc5 0x26a643d89a790fa 0x213c32349ab8b16)) (q (w 0x19b434b484f8e76 0x26be42e879c935b 0x23a2029c3b700a5 0x21243fd49b1934a) (w 0x17c434f49b39056 0x26de43987ea936b 0x17b447449b99022 0x17bc46f49bb9192))) (q (q (w 0x17bc2d749bd9192 0x269e4d387f4937f 0xed42ec49c18982 0x271640c88169387) (w 0x1e6c16c49c78b12 0xed426b49c98e62 0x27364c888a09397 0x1fb24e7c6690d35)) (q (w 0x18f437849d190ba 0x20424eac4c113a7 0x266c45049d790e6 0x276e1c084ae93b3) (w 0x267a4eec6b30dc1 0xedc269499f8cf6 0x1c4c35049df8ae6 0xa3414482fc93c3)))) (q (q (q (w 0xa361c084b08513 0x1b9a4f1c2c105b1 0x21024f2c4f70bea 0x19a446e49e790fa) (w 0x19cc48049e98cde 0x266c46b49eb8cd2 0x1a3c39b886093db 0x203c2c54817902e)) (q (w 0x1e3c40687e293df 0x1a6a4f8c25107ee 0xb3417849f38d02 0x27de085800c93eb) (w 0x10ce219843713a9 0x3221bc5f10d39 0x1cbc3c849d5876e 0x193c26b479184a2))) (q (q (w 0x1e6c439885893f3 0x278c4fec68f13f7 0x280624484b293ff 0x280e1a986750dc5) (w 0x281629d86730965 0x149c503c53907fd 0xfb420883ee9413 0x2836439879a9417)) (q (w 0x1e82507c64f0dc5 0x284e3f88a119032 0x163250ac4a305b2 0x4242584a179372) (w 0x128a50cc3810a72 0x285c2524a1b9272 0x287e40c87f0943b 0x288633e87110d31)))))) (q (q (q (q (q (w 0x2392511c3090d31 0x217442d4a2583ca 0x28a64db8858944f 0x1bd2515c87d1049) (w 0x1ad427a4a2d8d56 0x28c632284a2945f 0x1a6a3c7c78f04a1 0x279c43d4a338cfa)) (q (w 0x28d637b89e78c6e 0xffa51bc5351405 0x13d251cc4e70832 0x1a2a0c1c4930306) (w 0x24e42614a3b9452 0x5140a1800c947b 0x26be4d78874947f 0x143c19f86cd05ae))) (q (q (w 0x28244ba4a4181d2 0x291642e88749487 0xffa4fbc11f13ed 0x8417a4a47871a) (w 0x14dc209835d07e2 0xffc00683810962 0x2926332848b091a 0xffc16684eb0ccd)) (q (w 0x12cc1c48381001a 0x29264fb8a49096a 0x14e41c0811b0961 0x122c24683ff001a) (w 0x14e41464a4b9486 0x293e24583ff149b 0xe041f884130961 0x122c24683ff1276)))) (q (q (q (w 0x294e1c384b494a3 0x4140064a5194a2 0x29465288a55822a 0x12d252bc09102d9) (w 0x13ac2a24a598726 0x12d42598a43071e 0x12d451c84b2871f 0x1bf435f4a3994aa)) (q (w 0x135252dc25709de 0x16ba52ec4891472 0x29862088a5f882a 0x12240af838f147d) (w 0xb4436a8666871f 0x29740af81430966 0x19ac34e4a638912 0x434080800c94cb))) (q (q (w 0x1e6c439877c94cf 0x29ae086817494d3 0x2942536c41b0c0d 0x29462e680510762) (w 0x199a537c3870b69 0x47452746bd8d7a 0x94c12b8a491486 0x19b434e83090446)) (q (w 0x293e32282d69493 0x290a538c0cb0019 0x29ce02883c30912 0x220453ac85d0ff1) (w 0x1f4a53cc4c114ef 0x29f64098a7b90ba 0x2a062c58a7f87b2 0x1ea2541c6b30e09))))) (q (q (q (q (w 0xbf43d4c88110ba 0x4fc1804a858dea 0x1cec43d8954950f 0x2a2642a872490f7) (w 0x88a545c0050f16 0x1efc1bf4a8d844e 0x2a3e1fb87db0e42 0x16bc2da82770c0d)) (q (w 0x2a4e1a882589523 0x1dfe422885d0efd 0x1f7a549c34b1525 0x2a261fb80051512) (w 0x160a54ac01d0469 0x21c4366495b92b6 0x25643664a978e62 0x1e941804a998b1a))) (q (q (w 0xe4c5484a9b8e76 0x2a7e16082d4953b 0x1302550c8550fbd 0x17d42d74aa38aaa) (w 0x1fac43987d0954b 0x2aa613885b0954f 0x16ba555c55d0b15 0x17fc2d84aad8bfe)) (q (w 0xb3c35b8666955f 0x2ace16082fc9563 0xd361a6835504b1 0x1cb21aac29d0155) (w 0x9c4536472d8e5e 0x7f42d8824d0b6a 0x1ae4333472f8612 0x181c12a871905a2)))) (q (q (q (w 0x2a4424783950012 0x1a7255ac72f07fe 0x2ad420d85b50476 0x21ec4374ab58af6) (w 0x88a55bc5f50d92 0x27142c14ab980a2 0x25542ae8abb910a 0x2af640c87fc92ab)) (q (w 0x1efc1be4abf8f5a 0xfdc3ed8ac18e42 0x3408389f49587 0x1b22562c2f713eb) (w 0x19042514ac78d4a 0x2b2e35a86669593 0x1424566c0f70941 0xb041b682fc959f))) (q (q (w 0x2a9655286c895a3 0x2a12569c3770b69 0x2a16352855d06da 0xb5c2c689d70f35) (w 0x2b560f682d893af 0x1a5a4acc9590b19 0x2b662e68ad78cfe 0x1a5a4e0c9c10b0d)) (q (w 0x173433f8adb8cd6 0x1ccc43a86c895bb 0x163256fc4a10fda 0x269c2c34ae188be) (w 0x88a571c1d70dd2 0x96211ec293047a 0x1fd43744ae58d76 0x1bc1ec87cf0e76))))))) (q (q (q (q (q (q (w 0xc02573c39708be 0x2bae2638ae9957e 0x1f5a576c1350582 0xf643c18aef9032) (w 0x235a578c45f046e 0x1ce43af4af395da 0x2a1257ac15b0ebf 0x11942c54a858582)) (q (w 0x22d607588b495ef 0x21d2511c66f1445 0x1b2425289d193a2 0x16c42da85f506ee) (w 0x1b3431e84a095f3 0x1cdc43a87f115f7 0x1e763ce87a10e66 0x2bf639387250009))) (q (q (w 0x128257cc66b15f1 0x21d432287330fda 0x1fb63ce86cd05ae 0xf5243ac66b0b5d) (w 0x2a8a57fc4a5154e 0x2c0623e84a11342 0x1282542c2091509 0x1fac581c2d90c8a)) (q (w 0x24ac0ad4b058f36 0x2c1e0f0858c9257 0x1b32584c55d0b0d 0x1a40ac4b0b8666) (w 0x2c3e0918302961b 0x81a35ec48f0d79 0x48c0aa4b11805e 0x2c5620586c89627)))) (q (q (q (w 0x1eba3c2c7390f09 0x29f41ea4b178e72 0xb340064b198b1a 0xbde17882f71637) (w 0xf6258ec21d04b1 0x2c860378b1f88be 0x21d2591c0f113c5 0x2c9628386a5156e)) (q (w 0x141c46c845f12a9 0x1ce639c87a291b3 0x12940f687f31646 0x1a9446c80f115f2) (w 0x1e8e59283770a0e 0x94246cc45f15fd 0x17343d149559516 0x1e8e45083b50b9e))) (q (q (w 0x2a2e17882051635 0x106c1ca4af985da 0x16c42da80231637 0x2c9633781fd0e5e) (w 0x199c35f82570445 0xe5424882cd07f6 0x21d42d8802f001a 0x2ada593c66b00a2)) (q (w 0x2c9a55bc6a50a0e 0x1e8c55b85b103fa 0x173c2e6867f0dd6 0x19ac36083b5092e) (w 0x2ade53e858c8f47 0x1bc22f81e11631 0x2e446f88c9111a 0x1aec12c829d0526))))) (q (q (q (q (w 0x104420e8667164e 0xe5404b8491059a 0xbc0fe8201001a 0xe5c43a85b106ee) (w 0x2c1a58cc66b00a2 0x2e446f888d08be 0x108c20a829d0526 0x2c1e35d860704b2)) (q (w 0x2c1c47c8b2111a9 0x21c439887d11022 0xb3433386a30d92 0x81400680970922) (w 0x1b0402883970402 0x181a04bc5f50cd6 0x16d420d822304a6 0x14458c8b25012e))) (q (q (w 0x2c1204bc66b0d82 0xddc39885b503da 0x3c458f88d90fa2 0x2356283806f11ae) (w 0x18fc46cc79d05ad 0x232446a88de960b 0x15455a48d58cd6 0x16c42da837715fe)) (q (w 0x2ad63358497072e 0x124435d82cf0ccd 0x7fc0fc800d04b2 0x15ec38c845f156a) (w 0x3c446f866b00a2 0x235446b85070d82 0x25c46a821d072e 0x173433f83970f46)))) (q (q (q (w 0xed424b88a10b9e 0x25e56e85070776 0x9423d1c45f07a5 0x190c17e478b8f16) (w 0x128431e86c891ab 0x2bfe3ef83f6956b 0x2c1e1a7834904b1 0x22da17bc30905ee)) (q (w 0x18f43664b19960e 0x1fac438849f164f 0x21244234b298e62 0xf4a595c815108f) (w 0x269456d4a7d94fa 0x1d5a596c5cd0cfe 0x2b62597c79b10e6 0x1e1411a4ad98cd2))) (q (q (w 0x23240378b1f0fb2 0x28c416c47d991be 0x2cc6398879b0fd6 0xed40f6823b0fb1) (w 0x2cce45083970412 0x2ccc334867f0d39 0x9cc1784b338b9a 0x2cde07882d8966b)) (q (w 0x2ce6096836d12a5 0x162c59dc54b09a9 0x152c50d4b3d8cca 0x117c56983d49437) (w 0x21243ea4ad391be 0x2b4c5a0c75b167f 0x2ce446b4ad382b6 0x22d607888b49687)))))) (q (q (q (q (q (w 0x1a7206ac0d505a1 0x2d1633f85cd0cd2 0x2ce25a1c1d71685 0xc245a14b4783ae) (w 0x228404b8b2d168a 0x2d1604d81b49687 0x3640918b3d05e9 0x75c3348ad302b2)) (q (w 0x16e259ec39706a6 0xbf4093813106ca 0x3c416081f102ae 0x8dc1588b3d11ae) (w 0x1e94409875b0f06 0x1cec39987350e6e 0x1f3c3e987d50fae 0x23243ec806f163e))) (q (q (w 0x2b4a39ac45f072e 0x22dc03781dd01d6 0x82433487351192 0x75c2c54735872e) (w 0x173433f873495a7 0x25c59683b50b9e 0x1cd65a18b331142 0x1632555c1d71555)) (q (w 0x16c2599c15b0eb2 0xddc2514b3d8c02 0x4b41814b438b6a 0xed439a88de9693) (w 0x2d2e0ee88b68e6b 0x5625a6c63f0de9 0x1d5a5a7c303129a 0x1c7c0024b51936e)))) (q (q (q (w 0xc2456247218e42 0x2c9624b8b24958b 0x75c46e8b391659 0x17341da85cf164a) (w 0x2c961b68b4891bb 0x2c7c3e7873b0f4a 0xe5c46e88d300de 0xed447b8b2d0412)) (q (w 0x25e45080970e6a 0x1cd639887eb0941 0x1e623f5c5090941 0x21243c048dd9286) (w 0x1c7a596c75b0f03 0x131238fc0051582 0x11f409a895f12d6 0x2ce628485869583))) (q (q (w 0xb045a9cae90989 0x155c5714b55826a 0x12845a8815495c7 0x141c1cb8ae296af) (w 0x4b41804b5991c6 0x2d7639d87a516b7 0x19ac2e6867f1325 0x25c5ac88ea96bf)) (q (w 0xbdc1114b599142 0x2d86098815885ef 0x36407582f7116d 0x1fd439d87e90942) (w 0x1441cb8135098a 0x232217bc66f08fa 0x54c10e862d046e 0x2c042c382f70b06))))) (q (q (q (q (w 0x1fd439d880f0ef6 0xc0431f86f115e6 0x1cdc3d68209026a 0x1ccc44085550ffa) (w 0xe5c23e8aa30ff2 0x25740eb815885ef 0x2b1439388c90e4a 0x22dc1fb83530fbe)) (q (w 0xbdc284850509f2 0x18fc16486f10c22 0x82457981350602 0x1554450866900a2) (w 0x22043fa873b0eaa 0x1cdc3d687f90e66 0x269423e8aa30ffa 0x2d6404b88e30d82))) (q (q (w 0x1acc3834097872e 0x1c9623e8aa285ef 0x2d6433480970d2d 0xb6204bc5cd0cfe) (w 0xb041804727965e 0x1cde04b88e08e67 0x1fe606c84f70965 0x19a42e785cd14dd)) (q (w 0x162c5ae880e92bb 0x235c46f82c108be 0x2a8e2ae82091696 0x14ec4ba848911c5) (w 0x8ec4ae80511546 0x19a42e6867f0d3a 0xe5c34e830f15e6 0x19a42e682090cfe)))) (q (q (q (w 0x269445087370aba 0x29224aecad90d82 0x1734028867f0762 0x14941ff49758b9e) (w 0x122425a84b30832 0x237a524c6690786 0x29241dd88e315ce 0x257402889f712ea)) (q (w 0x2322524c8a10e6e 0x19a44ae8a491326 0x324aec5cd0cfe 0x19141804993840a) (w 0x13dc5714a49898a 0xe5c32e88e30966 0xe4c2da4aa39142 0x123456cc00d158b))) (q (q (w 0xb7c1728aa30cce 0x19bc2e785cd0cfe 0x2b6216fc05113ee 0x27dc1798aa3859a) (w 0xdb44c34ad98cde 0x2b8e32284c4930f 0x29263d287f51491 0x2b643ecc1ed0fb1)) (q (w 0x1734104839705be 0x25d45af88a10b9e 0x290c1ae42df80a2 0x14416f83bb0912) (w 0x95c129866f12ba 0x2b66166814685bf 0x2a8a573c66f15f1 0x1f6417a4aa385c2)))))))) (q (q (q (q (q (q (q (w 0x8241cb8ae71546 0x19bc45085cf0b9a 0x25d416f8b5f13ee 0x1445af822300a2) (w 0x1cc443886c885bf 0x25c16f88e08fb3 0xb7e076815a812f 0x2cea4baca43116d)) (q (w 0x292c1e14a438246 0x1b32525c66d00a2 0x21c4551c2d70c7e 0x29ca398c7310f36) (w 0x1e6e3368a4b076a 0x21c63ae8a1105ad 0x3b402d850b1511 0x28460aa81590b1a))) (q (q (w 0xf540a98ad50b61 0x2a9436483770bea 0x237c22f8a110afa 0x203c437879b0762) (w 0x22dc3aa87990f9e 0x154c5248a410e76 0x4d42a6863d090a 0x8241cb8b5515da)) (q (w 0x19b445085cf0b9a 0x257447582c10e6e 0x143c19f89d687ab 0x25d422f8b4b01d2) (w 0xeec24488df0f36 0x23ac1ea88e3076a 0x19b44ae88a100a2 0x162a1eac2c10e6e)))) (q (q (q (w 0x155439bc4c7134e 0x1e6e5a081588e77 0x12ba4aec3930961 0xf5446b4975870e) (w 0x2bd440d4097812e 0x21dc3d08aa287ab 0x284618588d693af 0x25c2e6867f0d3a)) (q (w 0x27c23a49e993d2 0x29260f180b5017a 0x2c7a525c45f0e6d 0x238c46f8725128a) (w 0x2692539c8e1134a 0x1f5442487fb0e4a 0x20c05b47d587a6 0x2b5624a8666954b))) (q (q (w 0x16ba573c66d0d39 0x17fc5578aed9622 0x81c1ca85b495e7 0x1ad433382d10012) (w 0xffa57acaf307fe 0x2bcc57a8af9891e 0x2bd643e877a95e7 0x298c57947a58f4a)) (q (w 0xc34111825304ae 0x19fc1dd869d0d2e 0x25c2e785cd00a2 0x81a531c9e905a6) (w 0xddc05c85b5004e 0x15403687d5111a 0x89c1698a7311c2 0x1cea05cc8df11c6))))) (q (q (q (q (w 0x12ca39dc1cd027e 0x28c24687d58a76 0x2ec0b480831252 0xfe41cb873b017a) (w 0x2bc20b4c4470876 0x5a4446806d0566 0x237c22f80b915ce 0x10ec1cb820911c6)) (q (w 0xa4c12983c3088e 0x2e602882270446 0x23840b4c36d1311 0x2e605c8696888f) (w 0x964197818115a9 0x191c35186e70c02 0x1f7c42a881f0b46 0xd3453381b107ee))) (q (q (w 0x13dc27c8505039a 0x2b3c2c1858b116e 0x20643f4880f10a6 0x1c943fa87fd10fa) (w 0x87422f82c108fa 0x232446f88e10aaa 0x2e44c88ae711c6 0xe5c33f86890b76)) (q (w 0x27a404b85cf0b9a 0x298c1e1842707fa 0x269434b40b980a2 0x2e62e6867f0172) (w 0x1ff440c87ad150d 0x238c47082c10e4a 0xed434b8a51134a 0xe5c33f82090172)))) (q (q (q (w 0x2e64f480970b9a 0x6062bd86eb0e31 0x2b3a0d8c13f16a5 0x1c9623e8509142e) (w 0x1a5c05c81811349 0x2e633585cd0cfe 0x60619f80f711b1 0x297239dc48909a9)) (q (w 0x2a1405c47df8776 0x17e419e86ca91b3 0x236646c88ec9313 0x275a4f4c9a70b05) (w 0x2a923f8c7f11032 0xca41ac4a178136 0x297604a817494a3 0xcfc45b4a63861a))) (q (q (w 0xc1455f84c494e7 0x155c09f8aea950b 0xe5c10488e30582 0x28e41c7870e957f) (w 0xc34111829b0fbe 0x19fc3368ae70912 0x15ec2e885cd00a2 0xeec04b80b90d82)) (q (w 0x2841ac81ac871f 0x88c0c488b704a6 0x5840a18a3f0302 0x13541ff830d02be) (w 0x197435c86bb0d3a 0xb4c360870f0c96 0xc3453243598582 0x141c1ac829b0446)))))) (q (q (q (q (q (w 0x1b4524888c86b3 0x2c7c45b829d00aa 0x264415f81810446 0x1a74333830d047a) (w 0x204c42e87d30cd6 0x132c46f845f0b06 0x141c1ac854b0dfa 0xed41dd838f11c2)) (q (w 0x19fc34488d9157e 0x173c2e68051072e 0x2e404b857b0ba2 0xc2c337869c8173) (w 0x173433f88d7047b 0xbca04bc0b9012e 0x9541af40b9840a 0x25c56d429d86b6))) (q (q (w 0x12c204bc67f0b9a 0x1dfc11b435986ee 0xd7e24484b486b7 0x23b41c7c71511c9) (w 0x602265c09715ba 0x14543f641818a2a 0x274436645cd867e 0xdb409f8a848b9f)) (q (w 0x1dfe03782368dfb 0x131a3e9c5eb0d3d 0x170a3efc39d0ad2 0x28e626288d98c82) (w 0x1b8432f826b05dd 0x173c250426b84e2 0x1b8630586f08b9f 0x27c251fc5150941)))) (q (q (q (w 0x1bc255fc17b02fa 0x217444049e793ce 0x2b76336869a95ab 0x19fc2ef85a50bb1) (w 0x2bc630e825895d7 0x1342580caa707b5 0x15b42684b118ae2 0x2bd43fa4b3b891e)) (q (w 0x24cc4d084a08feb 0x1bc034888e95eb 0x2d0640c882c911f 0x13125aac5df0d31) (w 0x1f5a5acc5c91366 0x19fc5aa47d79682 0x151e2a385949683 0x27c25aac4450c4d))) (q (q (w 0x171a5aec6150c2e 0x179434e4b5f8c82 0x211642e884496c7 0xd941b5855f13e1) (w 0x1bc421584070bf2 0x220431b86330de6 0x20a443e885d1082 0x1a9410885c9104a)) (q (w 0x1140b948258c16 0x26044d084c496cb 0x24c24c0c47d073a 0x18fc18249a18ad2) (w 0x212444087ab0df2 0x1be6414882b10ba 0x190c40c882d0b8d 0x18ec2e147fd8ffa))))) (q (q (q (q (w 0x13143fe8a8496cf 0x190c3d783048ffb 0x1be444385c50f7a 0xdb409f85691342) (w 0x1be656a8828860b 0x20aa3d7c6a513cd 0x148c2cc482b9092 0x22c53549e78ada)) (q (w 0x2a162d584b494d7 0x5ba56ac3970bb9 0x12c25b4c173003e 0x177c5324b6b89ee) (w 0x43c1764b6d8cfe 0x8241cb85d896df 0x2916522885a96e3 0x13125b9c68b0d9a))) (q (q (w 0x250c42b4b5f96be 0x2dde34584c716eb 0x2dd42614b79873a 0x2df623e8b7b8d16) (w 0x24ca5bfc37707d1 0x26744974b8194ee 0x1a2c51484a09707 0x2e162fa85b69453)) (q (w 0x2e1e14d804d0445 0x26825c4c60b11fd 0x2e0609f85691702 0x28fa5c5c0470bb1) (w 0x2dd43454b8d9476 0x2e4608b84b4971f 0xbba5c9c5dd0be5 0x17625cac64d0cc6)))) (q (q (q (w 0xddc1ed4b978d06 0x2e6e23183da9733 0x2e76326866305e5 0x2e7e33d84891721) (w 0x134a396c72d0009 0x1b41ed4ba18ae6 0x2e96159889a9747 0xc1205cc6790171)) (q (w 0x95c1ae43058c16 0x2ea642b868a974f 0xbca5d5c3b907dd 0x211442d4b35966a) (w 0x1a2c42dc637108b 0x2ebe2b98982975b 0x52600480070291 0x22225d8c60b0c65))) (q (q (w 0xe745ac4bb38566 0x21744144b598c16 0x217629684b29053 0x2bd25dac0f7147d) (w 0xacc4464af588fa 0x2ee635286f2976f 0x1a8c17f83610e11 0x2a843e04bbb8c7e)) (q (w 0x17dc5614aa187ee 0x1c2c329870c977b 0x12602483548e17 0x3521aac6811359) (w 0x19c455740d5865e 0x1c3633b8a6e865f 0x285a537c6711679 0x19dc5624a1783c6))))))) (q (q (q (q (q (q (w 0x2b1633f8b62955f 0x1f7a59ec67b1721 0xd4413547df825e 0xd4607b85cc84d7) (w 0x2a72219c5650865 0x19bc39745cd8cee 0x1cae39580048e5f 0x12391c7230009)) (q (w 0x1d1c06440058e52 0x1d1e3a480c88e53 0x3223a4c74b0191 0x1e1c12840c98e9a) (w 0x1d363c482508e97 0xa42128c78d04a1 0x1e4c14847878f2a 0xc8e3d883228523))) (q (q (w 0xfda3c4c7db07ed 0x1f841fb478d8fba 0x1e563f183f68f27 0x10e21fbc7e507ed) (w 0x200427244398fce 0x139640184e48f63 0x168a3edc81f0b45 0x20842d147dd9046)) (q (w 0x168e40e85a28fc3 0x191a3f1c8510c8d 0x21a4358464790a6 0x1f9e43686b08fcb) (w 0x1ca2358c86b0d61 0x21f421c472990fa 0x1ec643e87b08873 0xc8a3a3c8730e8d)))) (q (q (q (w 0x21cc272432390e6 0x1f8e43987e289cb 0x1d723c3c8490f0d 0x20643b1475d9032) (w 0x1d2640c87488ec7 0x1d123b0c7bd0ec1 0x1ef406447458f7a 0x1dc643287708193)) (q (w 0x1e223a5c8650e95 0x21942d1478990ca 0x1d9e43387668b47 0x1d32391c8670e45) (w 0x219c3c6474d90ce 0x1d4642a87508f1b 0x1dd23b4c8550ed1 0x21543e0477590aa))) (q (q (w 0x1f0642a87ca8f7b 0x1daa3e5c8550fb5 0x20ec3e1476b9076 0x1641d80048f87) (w 0x1e4a128c83b04a1 0x20343e247939076 0x1cae406872a8f8b 0x1dba3cac80d0f29)) (q (w 0x1eec3bc476f8f76 0x1d063dd87408ef3 0x1d0a3dcc7bb0f71 0x19d413547438f76) (w 0x1eee327896284d7 0x2592397c5ed0e5d 0x1fc45da47db800e 0x25523f8c0f70a2a))))) (q (q (q (q (w 0x7c4400c2c50586 0xbfa401c2dd05ae 0x2066443880d962e 0x4fc160836d1342) (w 0x15bc2ba83fe903b 0x208613d86e2903f 0xbc2411c36d12f5 0x197c35d8b3506ba)) (q (w 0x1a344fd82d69077 0xa8c1b848498582 0x21463598a830e12 0x1214429c39f15f9) (w 0x1e5242ac4c3098e 0x20ea432c5670ac2 0x1234006483b8c96 0x2116422863890cf))) (q (q (w 0x12da434c4630d16 0xa8405a486b86ee 0x11fc54442a1852a 0x117c1ed486d8902) (w 0x21f65a884a490e7 0xb5a4b1cab707b5 0x259650689b71462 0x25523f6cb050fd9)) (q (w 0x1c22518c20d0426 0x49c57e4a9d8d66 0x28b62a78a2c956f 0x2c16229845b07ed) (w 0x56a59ac65d09ad 0x279431c4b9181ce 0x15442c349e58b1a 0x1c125e0c4fd177f)))) (q (q (q (w 0x25b25e1c6090a96 0x21325e2c36d025a 0x20f430c484d8ebe 0x1e5441985fc978f) (w 0x2f2616482fe9067 0x1e0442f4bcb824e 0x161a34ac695179b 0x2f4627c8bcf8a9e)) (q (w 0x2efa5e9c6851539 0x4940aa4bd589f2 0x15dc1ff4bd781be 0x2f6e32282fe97b3) (w 0x1d544db894b0942 0x2f7609681550eae 0x2f3a3a9c0050ea5 0x8442e34bcf89fa))) (q (q (w 0xdb42ae86f697bf 0x2f8e1d983e897c3 0x14ec5f2c11d0965 0x107c3714be78cea) (w 0x2fae1d7894097d3 0x1caa4edc53713b5 0x213431a4bed81b6 0x2fbe31f82fc909b)) (q (w 0x2fa5f8c20f0601 0x26c04383ff08d2 0x2fd622d858c97e7 0x2d821b3c3670de9) (w 0x4c455b4b6180b2 0x2fde0378158956f 0x6ca5fcc12d05fd 0x26144b641b38312)))))) (q (q (q (q (q (w 0x2fee40d880f162e 0xd0a5fec5070b19 0xc6c5ffc74b0f66 0x1b32600c6d10d92) (w 0xce619c8c038d52 0x262a602c6850e1d 0xa14379498b8cf6 0xa045f78c078506)) (q (w 0xd9417e4bef8506 0x1a1c1da84d09813 0x30261638c089817 0xc0a606c29f1525) (w 0xbf2607c2830502 0x97c3684c118506 0x3fe3a980fe9827 0x56a3a9c03d0b8d))) (q (q (w 0x1d4a60ac06301de 0x1d7c43147538076 0x30663488159182f 0xbd260dc36105f9) (w 0x147260ec6751526 0x2bf440480df01b6 0x1b8a60fcaff0f26 0x1a4a610c2f50cbe)) (q (w 0x19d46104c23982e 0x30961da85d29843 0x1b7a613c489096d 0x1bc1ec4c298bea) (w 0x19ec2448be49857 0x30b622783d897cb 0x8d2017c02f0019 0x9846094c2f8032)))) (q (q (q (w 0x30c638e87089827 0x8e2619c22b0601 0x218261ac15b165a 0x47425b4c3795de) (w 0x152c2694c398912 0x1bca61dc123072e 0x10642a24c3d8d5a 0x20ac42f4c3f896a)) (q (w 0x1a9c3664c418d22 0x29fe53f858c9887 0x1bd2622c3bb0bb9 0x84411a4c47930a) (w 0x312e2448c0a9893 0x171a626c6090de1 0x25345924827904e 0x51a627c12d02b2))) (q (q (w 0x2bf2628c4d1009e 0x314e5b08bd7182a 0x1e5262acb17105d 0x277262bc5590a9e) (w 0x2cb40ac4c598e22 0xbca62dc237165b 0xe5c26d4c5d8cbe 0x1d642c54c5f8246)) (q (w 0xffa631c15b18c3 0x2c142c64c65875e 0x209e108882698cf 0x262a634cb2b0b11) (w 0xe141f8498b8912 0xed42694c6b88de 0x31be23483ee98db 0x17642e9829f0445))))) (q (q (q (q (w 0x31ae0438c6a98e3 0x31ce1f78a0b08f1 0x31d6639843d07dd 0x31de1f7802307cd) (w 0x1b4263cc10b0969 0x26e42504c7b8666 0xa8c3124c7d8b0e 0x2f4e5e98a8318ff)) (q (w 0x134a5f4cbe918b1 0x11bc1f44b0f961e 0x1afa043c087070a 0x12440064c5989d6) (w 0x161c4d486f09903 0x320e35286f09353 0x189a642c09f0369 0x10bc2c54c87887e))) (q (q (w 0x28fa644c44f07a6 0xe5c2684c8b81d6 0x323e01f83a8991b 0x2adc648c2170601) (w 0x324e3c7878b0e56 0x325621684290b85 0x161a64bc39707a5 0x156c2c54c99902e)) (q (w 0x32762bb84d09937 0x175264fc63d16e5 0x19f437585d30996 0x328622283c48997) (w 0x147c1ff45cb8b96 0x12bc652c52b1947 0x32a622f8582994f 0x150e2a483fb0a85)))) (q (q (q (w 0x16722a4c9c510c1 0x1c5c4e74cab88ce 0xdcc12b8374939f 0xdd638a8a3286e7) (w 0x9421081a90145 0x9605b80bd04de 0x28a20d4c66d0969 0x44c0ba426f88fa)) (q (w 0x152c26044218116 0x32b629684b09467 0xdd25c5c0451715 0x19dc25a4caf8cd6) (w 0x161c4d384c29963 0x1a2c2a4858a9967 0x20c0ba4cb588be 0x32e62328638996f))) (q (q (w 0x3204cc7430131 0x17ac532474380fe 0x135422183c49977 0x1a0424884d7197b) (w 0x18341cd85c2997f 0x330e30586f69983 0x331631b8b2b0b19 0x5d2663c8171671)) (q (w 0x1b42664c16f0086 0x19542da495992b2 0x19fc34c4ccb8c92 0x333e2d684b6999b) (w 0xbc432f86650dce 0x174c04b85d499a3 0x434041816a812f 0x177c2d2887499a7))))))))) (q (q (q (q (q (q (q (q (w 0xddc66bc5f519ab 0x336e24484d699b3 0x25a66ec3870961 0x337e33f85df0b4a) (w 0x338609481330e59 0x18441cc84330871 0x170a219c9851286 0x1da457f4ce39366)) (q (w 0x339e4d985c699cb 0x12ba674c377095d 0x19f454e4ceb8912 0x33be0358b9a99db) (w 0x28e64a18a2b1471 0x1b92678c7cf07b1 0x29dc3704cf38a5a 0x2d6623e8b5894ef))) (q (q (w 0x153467ac4831965 0x26743794cf789f6 0x138c2504cf98d4a 0x4d426244e389be) (w 0x127a5c7cb8f19f7 0x252c42b4cfd9476 0x340617f8cff8d1e 0x19ac681c5a50ccd)) (q (w 0x341e16082d69a0b 0x3426257802d0965 0x21f40aa4d0b8cda 0x34363af815490fb) (w 0xbb417882cd005d 0x344607481549a1f 0x1292689c5ed0491 0x1a5a68ac0eb0a12)))) (q (q (q (w 0x34663348d178bd6 0xb5a68dc60919bd 0x76457b4a139426 0x347633b84b295ef) (w 0x12c268fc6710dc5 0x174a690c11b0712 0x348e341861b0762 0x349618381fd05d9)) (q (w 0x165a693c0a112d1 0xf5a694c57108ce 0xe2c1f44c37986e 0x34b634384d69a57) (w 0x272a697c277040d 0xed41f649cb8d0e 0x19cc29d86e69a63 0x34d63b481f49a67))) (q (q (w 0x1ffa69bc6b3146d 0xe1c2d9480d901a 0x34ee339885c9a73 0x10da69ec5ff0dcd) (w 0x1d8c0e5430d861a 0x1d8e235859c8397 0x135a69fc5ed0d3d 0x13526a0c4d50886)) (q (w 0x26e468a4d438d02 0x351e1608bf89a8b 0x33b26a4cb1712f5 0x179456b4ced8e22) (w 0x2176334885c9a97 0x353625984190969 0x250261fcc3f0965 0x18242e14d4f8776))))) (q (q (q (q (w 0x354e16087e29aa3 0x2b5a323cabd0c8d 0x177c34b4d558bbe 0x35661b68d469aaf) (w 0x14ac2584d5b962e 0x357e33e86969abb 0x13c26a4d618e2a 0xef42694d6389a2)) (q (w 0x1a042448d62877b 0x88422486269acb 0x2be26b3c5d90ba6 0x282c26b84d3087a) (w 0x114026868107de 0x2e846b384d295f3 0x1a041e085d9009a 0x19fc3358d569acf))) (q (q (w 0x35ae30182069ad3 0x33ea6b6cc8707dd 0xbca4a2c3d7128a 0x152c2ca4d6f83fa) (w 0x169c34b4d71889a 0x25dc6568d738cae 0x31fc384485d90ba 0x35d633e8c7f8e0a)) (q (w 0x276a529c67714a5 0x35de24489db8ce6 0x21ee347887b10ad 0x1f526bcc63f1a01) (w 0x12243eac6730222 0x35f619f82d69af7 0xfb2507c65d141d 0x87c5cb4d7f8772)))) (q (q (q (w 0x358a5cbc3b90b4a 0x25ea6c0c6530cba 0xb046be4d8399fe 0x36161b68b829afb) (w 0x33e26c3c46d0b2d 0x362e1b68d898c16 0x34326c6c11719b9 0x34363488863025a)) (q (w 0xef26c7c48d0965 0x9f430343bd828a 0x364e2468a529b23 0x28ba6cac5a50b69) (w 0x30dc3454a2f8ada 0x365e0968154986f 0x36662b786b909e9 0x366e21e843f0e15))) (q (q (w 0x34aa6cec38707cd 0x197436f4d2b8116 0x19cc2088415095e 0x368604583e89b3f) (w 0x181a568c21115a1 0x240a34da384f6 0x369e2478d629b4b 0x34126d4c1e908ed)) (q (w 0x179c34e4d058cfe 0xd4635283509b57 0x2be65758af918e1 0x2be24e5c4911395) (w 0x2be62f283b50d02 0x26ac37b4dad8b4a 0x19b40888a009b5f 0x2d465a881569b63)))))) (q (q (q (q (q (w 0x294a6d9c2c11319 0x10f41f44db58912 0x36de0a284d300fe 0x13426dcc5570b0d) (w 0x45c5004dbb878a 0x36fe1c38cea9b7b 0x16ba6e0c48f09a9 0x193c33085b51a5e)) (q (w 0x4160828d929a5f 0x12ba6e1c07f02e5 0x25fa6e2c52d0ce6 0xbca6e3c52d0e26) (w 0x1b926e4c1170cf6 0x40c1794dcb864a 0x81a6e6c67903fa 0x4d44e6427584ea))) (q (q (w 0x37464b883009b9f 0x134c26a83c11901 0x27c0d74c818d0e 0xb2c1774dd38a66) (w 0x1a0c2e94dd583fa 0x103c26f83f69baf 0xd941b589f09bb3 0x22dc50188d69bb7)) (q (w 0x22da6eec0eb01e2 0x10241e94ddf86a6 0x37862fb84590d92 0x378e07280f90e59) (w 0x28ba6f2c5071651 0xffa517c521091e 0x37a62338de788da 0x4d46f5c97105fd)))) (q (q (q (w 0x9626f6c9431296 0x1b8c36f827b064a 0x37c60e78d109bdf 0x36fa400c80105ad) (w 0x123c64e4dbf8cee 0x7642c54c9d8d0a 0x4bc5bd4df388c2 0x2fc40fa4b7b88fa)) (q (w 0x1e2c39587690282 0x99c3684df58f1e 0xa9422586249bef 0xcf46fb82d49bf3) (w 0x13126fbc957141a 0x2c5c4a18301007e 0x37ee0a0886310ae 0x24ca6fec4290755))) (q (q (w 0x25ec09f87ad157a 0x308e61181549bff 0x16ca53fc45f14fd 0x155c5be4e0186ee) (w 0x1a3c60b815a9c07 0x381e2a584c29c0b 0x552704c1e90179 0x274c2614e0b83ae)) (q (w 0x19d42968dbc93a7 0x383e33282f29c1b 0x3092574cae90985 0xc2c4f94c258b4a) (w 0x1ea43794e118cde 0x19f438a86989c27 0x2b9c32c8dc89c2b 0x1a942aa86f09c2f))))) (q (q (q (q (w 0x386e2838ca89c33 0x175470ec4450785 0xe1c33b84b69c3f 0x388e0eb8db89c43) (w 0x389610f83b90bb1 0x3742713c41507e1 0x14145fa4e29826a 0x1bf61ce86fc9c57)) (q (w 0x167a716c09502d9 0x101428e4e2f887a 0x38ce2f68a649c63 0x2aca4e5c1431395) (w 0x2a6c3cc4cff99fe 0x108e2118d909c6b 0x350a500c66d1401 0x19ec6de4d438912))) (q (q (w 0x30e633d8c389b23 0x25d204bc67f012d 0x104c6cf4dbd8cee 0x374e0f38dd29b3f) (w 0x37326eac6791ba9 0xc2c70b4dcd860e 0x20ee359883a9c2f 0x2fa265fc00b197d)) (q (w 0x1a145e94be98d66 0x10ce2b2843297a7 0x176a618c6831861 0x37322ebc5d70caa) (w 0x1c445f445db859a 0x10ce228843297d3 0x373627c850507ed 0x333a5f6c0e717d9)))) (q (q (q (w 0x1b8c3728c210cba 0x333e08e83530a76 0x38de07c80f50685 0x38e610980590469) (w 0x22da71dc7131505 0x14a45014e3d8a6a 0x250c6e84e3f8d6a 0x25ac67d4e419296)) (q (w 0x167a721c39d02ae 0x4a42624e4588e6 0x24ca723c39d090a 0x26024b5c15512d6) (w 0x274451f4981826a 0x274631f86450d9a 0x392618b831905f9 0xa0c46ac8d50b89))) (q (q (w 0xe742e14e4b850a 0xf4c23d886a9c9b 0x2bbc42b89430982 0x4d40ab486b90c2) (w 0x39463208a289c9f 0x1632094c1290985 0x34022a4c68b0a92 0xe742624d01825a)) (q (w 0x1a1424784da9ca7 0xfdc27f849e9cab 0xc0272bc72d0e3e 0x396e09c8e598592) (w 0x26dc2888b15093d 0xa2c30c4b1592ae 0x1c843a780fa9cbb 0x398612e81f69cbf))))))) (q (q (q (q (q (q (w 0x5ba65bc113196d 0xc2731c1430206 0x18742eb44238846 0x1bfc37d86669ccb) (w 0x15a41b68a3c8dff 0x7644454e67827e 0x2bc42ee4e6983a6 0x38bc2cc4af18d06)) (q (w 0x39ae3888a829c5f 0x141c2c189a71265 0x1a142b984da934f 0xa0414586369cdb) (w 0x18dc13088329cdf 0x26ac3704e718c62 0x13402884d29357 0x10c02384d29ce7))) (q (q (w 0x1a1c1da8b3a9ceb 0x1aac2af86f09cef 0x4bc2b489d29cf3 0x4bc2b084c29cf7) (w 0x39fe6bc86f29cfb 0x27c2740c7cd0755 0x24f2741c55f0aca 0x11ac1ff493d8586)) (q (w 0x180436f4e8588e2 0x193433084b69d0f 0x162c20285869d13 0x3a3622789f09d17) (w 0x1dde39587770431 0x38c4747c7931011 0x30962f08c249c63 0x25d2748c3a10b8d)))) (q (q (q (w 0x378c1fb4e938cae 0x1cf6390873c9d2b 0x3a5e0fa872b0ed9 0x18da74cc67d1cd5) (w 0x13e463e4e9b88be 0x19fc48e4c7d8a9a 0x4d44b54e9d8cfa 0x113c1cc83d29d3f)) (q (w 0xc0432185c49d43 0x218c42b8b171456 0x3a9634882111d47 0x25ea753c1d31931) (w 0x384c5594ea986c2 0x85430b836b1c27 0x198c3288b849d57 0x3c407488ba8ca3))) (q (q (w 0x51473a816c970b 0x39cc73a80529d5b 0x201428c4053828a 0xf142694eaf8f12) (w 0x6474b4eb19902 0x18c2759c2d505ae 0x261430886f10856 0x3ad642f884710ae)) (q (w 0xe741cf8de30fb9 0x94c12b83569d6f 0x87c1e085d89d73 0x30c72f4ebb8d0e) (w 0x154c2a68afe9d7b 0x145407b8aa29d7f 0x2a22551c957141a 0x4542584ec186f2))))) (q (q (q (q (w 0x82456a4ec38712 0xb0409a82fe95ab 0x1ce44db8b029d8b 0x278a581c86310b2) (w 0x305c7274ec781b2 0x1f2c57f4c178d1a 0x2df609f8b7c9d93 0x8da765c13f0ff9)) (q (w 0x5d25e6c691179a 0x2aca766c1730196 0x7642a44ecf8422 0x2eb63058bac9da3) (w 0x25825a4c2111691 0x77c2a44ed38d4a 0x3b5e10882369dab 0x55a34ac6950471))) (q (q (w 0x1d7c0ab4ed981e2 0x3b763408cba9db7 0x1a046b284891b75 0x3b862fc89f09dbf) (w 0x2492771c6431c99 0xe741e94ee59366 0x3ba634187069dcf 0x215c4a189851ccd)) (q (w 0x4d47204eeb8d1e 0x3bbe09a84c69ddb 0x2c92700c1ed1c01 0x1bc5cc4ef18412) (w 0x3a063968e809de7 0x33ea77ac12d02ad 0x16c277bc3010c8a 0x4e42614aed95da)))) (q (q (q (w 0x2d960268b649df3 0x33601680cd0019 0x299e0f18a6702d9 0xbf277dc42b1511) (w 0x215c58b8985169a 0x6f41814b4d90c6 0x4d45ed8cfa9dfb 0x215c4a18863162e)) (q (w 0x19cc2448d089dff 0x2441f74f018a5a 0x3c166b18dba9e07 0x2d7a39ec73d00e5) (w 0xaea5afc3a70282 0x1da43c54f07844e 0x1a9c27f86c89e13 0x192432c82ee9e17))) (q (q (w 0x3c3e03782389e1b 0x27c2788c791107d 0x1a943654f138c1e 0x3c5e11485c49e2b) (w 0x2d66108813516b1 0x26ae2ae81d71355 0x1d5278cc5550b05 0x25c440c4f1b9472)) (q (w 0x29e653c86e09033 0x220432088291c99 0xe7430586e114f2 0x2dae1bb8b6a9e3b) (w 0x128278fc7a91da5 0x3746494f2188f6 0x3c8e55b878a9927 0xb52777c5551ddd)))))) (q (q (q (q (q (w 0x1bc1d44f258586 0x314e6298afe9e4f 0xf6a794c6110c6d 0x11cc2cb4f2b80de) (w 0x3cbe14382369e5b 0x1e2c798c20f15f9 0x30963438c249e67 0x3cd635384df0d91)) (q (w 0x161c2c584fb1609 0x1aa419b86ca9e6f 0x3cee309878a9e73 0x1b8279ec25f13e1) (w 0x182c73d4f3f8d4a 0x18dc13086309cf7 0x3d0e20786309e83 0x3bda7a2c5050b19))) (q (q (w 0x3bde09a8039006e 0x18c27a3c74d0ee5 0x255c2fb86c9080a 0x3d2642f884710b2) (w 0x17227a3cf470431 0x11f458a4f4b8c16 0x3d3e343873a9e9b 0x1712543c211150d)) (q (w 0x182c3708f518c76 0x3d5614786369ea7 0x3902701c13f1c05 0x34d43c54f57827e) (w 0x3d6610b8b5e9a6b 0x3d6e143828f0b89 0x3a9a7aec11502e1 0x9a431c4ea78a12)))) (q (q (q (w 0x3d8633885b09ebf 0x2bf27b1c1f513fd 0xfc11b4f6581f2 0x3da61d580391ecf) (w 0x213a7b5c7131539 0x10c46414f6d89c2 0x1e4c404851a9edf 0xfd61fa851a8f27)) (q (w 0x3d9a6fecdfd0981 0x338439684c500b2 0x3dc63538b729ecf 0x3dce291853307fd) (w 0x55a7bac0690471 0xfc11a4f7780b2 0x4cc02c84c51ef3 0x3df635186f09ef7))) (q (q (w 0x10bc03780631585 0x102409784c502ae 0x11f425084a309c6 0x21644db88630ebe) (w 0x2dec34888571286 0x3e0629a88ea9eff 0x3d9c3968e611ef5 0xd4c4f04f678ede)) (q (w 0x239447588ed0cf2 0x1ac44274f83916e 0x3e0c28883f68d63 0x137c2ab856909ee) (w 0x2dec262842f01d6 0x3bc06f812f1ece 0x1e1442b89431efe 0x11f4169869110c6))))) (q (q (q (q (w 0x3dec7308f689f0b 0x1edc390876b074e 0x1dae7b387cd0f66 0x84476b8e610469) (w 0x3dee3958e810eda 0x239445b8f811f05 0xd0c12f86389f03 0x3e0458a86d10d52)) (q (w 0xde4201840b0ed6 0x217c423895707ee 0x218c3c28f67098a 0x21644db849f05a6) (w 0x1a4442b89431cfa 0x3e142ab856908fa 0x3dfc06f80ef01d6 0x250c09784c5085e))) (q (q (w 0x2dec23e869110ae 0x8d473082368687 0xaac6098c008ed7 0xf3438f4b7b8c72) (w 0xf345614c13802a 0x13140ab842f002a 0x128c204893309c6 0x4bc7b3c47d0942)) (q (w 0x21644db88630ebe 0x3dfe34888571286 0x1eda1a1c3431191 0xfda128c34704a2) (w 0x157c2b286a51e9a 0xd0c07888d68f6f 0x1c4c69b43439efe 0x22a4458889d115e)))) (q (q (q (w 0xb1c3c74d37913e 0xfdc09c872c9e9b 0x84454a871e9eff 0x2a2254acc13073a) (w 0x18c2609c37b0732 0x27c27c0c2b10bfa 0x213a7c2c3a3041a 0x144c5444f878636)) (q (w 0x18da7c4c0f50a02 0x30ba7c0c4311f02 0x6411c4c2f8022 0x10c43184f8b8022) (w 0xde41fb4f8d8852 0xaa6154878a9f1f 0x278a1b3c6ad06cd 0x2bc39e4f9183e2))) (q (q (w 0xb040f785b8815f 0x1ab418b86f48b73 0x8dc14586348deb 0xe641be46358556) (w 0x201440487890f86 0x3b223e1c4090a36 0x168a404c399073a 0xdf456187bf0746)) (q (w 0x1f0c362884f1012 0x1e543584f938812 0x1e2a358c3991012 0x2bfa7cac2b10556) (w 0xaa27cbc51109fe 0x38f447242a9855e 0x38f619b8f24855f 0x8da1fac3f307e9)))))))) (q (q (q (q (q (q (q (w 0x1f847b64f25815e 0x128425184091826 0x3db61ce847d0582 0x2acc7ccc22b07b5) (w 0x128c204871e9f37 0xc6c3f34f9d8942 0x3e47c84f9f89c2 0x10141908f9a9f23)) (q (w 0x1274270851b0fce 0x8da190c0f71016 0x37d41058ab30506 0xf341bc83f70d5e) (w 0x11f40f78321093e 0x8e2190c3990582 0xd1c24f825f079a 0xc8416a831b1f3e))) (q (q (w 0xc6e07b82c108fa 0x3e5c3538f8f093d 0xb0475b884f0636 0xc6e1cc87b508fa) (w 0x662190c40b0da1 0xb1c72482fd063e 0x84439e80ad0552 0xfcc2068e811ef6)) (q (w 0x2b657e849d0e3e 0xb5a0ccc63f0d91 0x304c16286b11f0e 0x23aa18fc47d1012) (w 0xc7a1e6c8d7183a 0xe7c609431f873e 0x4f46f143f386f2 0xde41f983f7098a)))) (q (q (q (w 0x159c2b080e508fa 0x131401c8f7889c3 0x9c13a47b5827a 0x131213ac5b7004f) (w 0x1c4c4724c13827a 0xb7275bc8ed183b 0x1c827bcc1ef0676 0x1f0c40284c50272)) (q (w 0x1d2228dc4090a36 0x17243f047498272 0xfdc105884f086a 0x16e46fa87e51eda) (w 0x143958f9d0e5a 0x218419a81910e92 0x215c7c88a2b162e 0xb0416b84e31bf6))) (q (q (w 0x11f425084a30812 0x278c0f78859136e 0x1634888630e72 0xc7c3e1c1390989) (w 0x155475f8ac315fa 0x1024002851b0aa6 0x26dc25084a309c6 0x1ce47c8894310b2)) (q (w 0xb046fd885710c6 0x3a02002c47d0d22 0x1314180831f8422 0x11f409f856709c2) (w 0x250c270c0e50582 0xc0418d831e8fcb 0x250c23e813f098a 0x39457e8de30582))))) (q (q (q (q (w 0x1f9424f83f50ad2 0x21644db8785162e 0x3dc42b886115de 0x2df40028de31016) (w 0x37ec43187391f22 0x155c23e86910582 0x8ac1ec400596fa 0x1f1c3ee837d0b92)) (q (w 0x218457788571456 0xe7c02e83d68637 0x10d4396831a863f 0x13147bf81390856) (w 0x14443628f93109e 0x278c27182d70a0e 0x2ed44a184a10946 0x1ce47c88859136e))) (q (q (w 0xb046fd885710c6 0x172218dc47d0d22 0x159c7cb43f58422 0x37ec18d80e515fa) (w 0x1ce47c8847d0582 0x127a3f2c69110c6 0x2df418d87e509c2 0x26dc0028943162e)) (q (w 0x218c39c8f9110b2 0x1a441608dfb10ae 0x5e43a4400588fa 0xc6e1cf8c1282f3) (w 0x1dac1be87c50ed9 0x131401a803b07b2 0x1386000842f0856 0x1743b5803b0989)))) (q (q (q (w 0x1e54561876d073e 0x3da2270c00109c2 0x4f473084c5074e 0x3d47c487b5063e) (w 0x1e4c3b687c901c6 0x127423e87950f1a 0x159c2708a88827b 0xb240bc431f8ac2)) (q (w 0xfd20bccaef063e 0x1bb442747c58c12 0xdec54a83aa8ddb 0x1e340bc87c90006) (w 0x159c26284e10f26 0x250c4318785027e 0x138c4308aef10ae 0x11f425084a30812))) (q (q (w 0x5e63488859136e 0x1f96341861d1c75 0x4e45e4480b9526 0x278440588e6952b) (w 0x1bb454a480b8cea 0xbe426246ed8592 0xdec00a82350756 0x1bb4427872d003a)) (q (w 0x15944a1847d0fc2 0x7400a823485f3 0x3a025e4ce5b0e5a 0x2ba609c01b07e6) (w 0x3dec05681bf0392 0xe9c201840d0606 0x202c18f83f30422 0x2c5c7c188e501c6)))))) (q (q (q (q (q (w 0x131446b87450ec2 0x159c2b0847d027e 0x250c4308aef0ad2 0x1a44431878510ae) (w 0x2be0bc801b0a96 0x31454a83630d61 0x159c2b4831f1586 0x250c09f84c50ac2)) (q (w 0xacc76b46b18036 0x178402a888d11ce 0x16741f383e903d2 0x22841ff88df08ce) (w 0x14c41bc8eb70a42 0xe5c58b80af0d62 0x4fc26288ed11ca 0x250c4308aef08fa))) (q (q (w 0x1a44431878510ae 0xddc2a581790ad2 0x4f42898f82815f 0x235c057849f09ee) (w 0x21644db88630f0a 0x15a40bc886115de 0x215c4a185610ace 0x2be475847d0d22)) (q (w 0x83c09ec0390ed5 0x83c09e84c482f3 0x4f63b387230282 0x1c2a358c601040d) (w 0x171c30486431836 0x2ba3b3c21107ea 0x202e1a18b7d000a 0x3da416387691f29)))) (q (q (q (w 0xfcc3e48dfb02f2 0x1e1423e813d1826 0x6c42b894310c6 0x5e6163884e827b) (w 0x1cf41168c090551 0x1b0440542a995fa 0xa1430c480b844e 0x3ea604c6310c72)) (q (w 0x202a609ce5b185e 0x3e1a405cb7d0aae 0x99c0fb4e61858e 0x186415586389ed3) (w 0xac431b4f6d8c62 0x82c1b18f7b8f1e 0x396c54a83cb1cba 0x219418f8ac3107a))) (q (q (w 0x2bbc4318785162e 0x6c42f884710c2 0x142b085670ad2 0x250c09f84c516fa) (w 0x3dfe23e869110ae 0x255c5bd80e30279 0x159c42f884710b2 0x250c09f84c50ac2)) (q (w 0x3dfc205840310ae 0x12745be8e03015e 0x89c1a180050d22 0xac4319413d88fa) (w 0x213c1b186c30f1e 0x5e2062c0c5152a 0xac47c541798d52 0x1b0c06280fa8d87))))) (q (q (q (q (w 0x397410581790f1e 0x1d443e5883d1826 0x14542888f9710ca 0x142b48567015e) (w 0x1e1458b8e030686 0x217c423885710c6 0x21644db813d093e 0x89c5be847d0d22)) (q (w 0x7240568f24818b 0x1314201840d037e 0x4fc18f83031ca6 0x1d143b08b7d08fa) (w 0x30bc72f886115de 0x89c00283430f0a 0x215c4a18a2b16be 0x218c58b82111cb6))) (q (q (w 0x397c28a849f0d22 0x84472d8b5f185e 0x89c1a1800508fa 0x218c3c28b17018a) (w 0x28ac4a18859136e 0x380c057869110ae 0x89c1a1800516fa 0xf2c0bc8f7a815b)) (q (w 0x84472e83ab0fc2 0x20f43e08bc90416 0x21942628f9707ee 0x211c58b813f0ace) (w 0x128428884e110be 0x2bbc251880b11d6 0x21644db84e310c2 0x1e1442b8943015a)))) (q (q (q (w 0x2df4002869110c6 0x84417c40af88fa 0x3e5c3ca8bc90f82 0x2bc2b286a50f6e) (w 0x128c271851109c2 0x26dc4a18aef0942 0x215c4308b170f0a 0x23ac348886310b2)) (q (w 0x202c0028b7d08fa 0x18b41ed4005815a 0x2be1b189f0815b 0x235c45080f11451) (w 0x3ee1608dfa818b 0x1944368413d9bc6 0x19e4176833305e6 0x178c72988e68393))) (q (q (w 0xbd217cc8c9137a 0x16cc33185f518f6 0x127c1bb82f90b6a 0x215c4db89571286) (w 0x36409a869110b2 0x23240fe88a111d6 0x11f40628679000a 0x7f40e4431f84de)) (q (w 0xda44bd41c99336 0x2bf475983370f16 0x39416080fb1bee 0xddc00d81c911ae) (w 0x1ce44db8957093e 0x1a2c4318859162e 0x14464847d01b2 0x726137831f11d6))))))) (q (q (q (q (q (q (w 0x15418fc9bd07d9 0xfcc46f839706ee 0x37c23e849f19f6 0x2234049831e8687) (w 0x237c1a1815903c2 0x33ec1bb839707e6 0x1d7c4db8943093e 0x218c42c8857026a)) (q (w 0x153413780df0d22 0x11f445080051192 0x22dc0758a28863f 0xc7c75b88e5146e) (w 0x1acc23e88a1018a 0x2142062c1c911da 0x35bc18fc6590596 0x23242a583438cea))) (q (q (w 0x1662206c0d9000a 0x3dc45b82af144a 0x152c20688d709c3 0x314476826f11ca) (w 0x9be2ab81c91d6e 0x21644db84e10941 0x239413789ed0d22 0x72406285571d6e)) (q (w 0x3162a5800508fa 0xb5209ec47d0279 0x178c6ca41c98c7e 0x10362df821884df) (w 0x138645480f111b5 0x227a0e4c1c90d99 0x138e45a889d01ee 0x2e3a328c6090e15)))) (q (q (q (w 0x3bdc39646c388fa 0x257c0ac8bd701de 0x3bc7b34751827e 0x2a54181803f15fa) (w 0x26dc4a18751037e 0x216442b8b170ebe 0x4fc361869110c6 0x1b0e1fb8aff1142)) (q (w 0x31426f85110ace 0x73c611475191d6 0x128c75b8ddc8f6f 0x10243488859136e) (w 0x137c23e8d370f26 0x13dc35986c10aae 0x1b0a405c567018a 0x1d442b3880b0a26))) (q (q (w 0x2392361c0c509be 0x1446447518aae 0x227e0f288b69017 0xbe473248b58a2a) (w 0xd241a78b19163a 0x13141cb810f1a4a 0x19e40fe826e85f3 0x394c17c88e691b7)) (q (w 0x11f434588571286 0x43c52e88df000a 0x202c09f8515060e 0x3143618751116a) (w 0xbe60628515116e 0xd0a45ac2951b35 0x9121a1c713060e 0x86c20a83ff116a))))) (q (q (q (q (w 0x67400685951b32 0x40c08982eb02ca 0x2a4c42886570686 0x1c4c4f086df0696) (w 0xc1c47586b30cea 0x202c06284f70a96 0x23ac389859882cb 0x1b0c3a882f902ca)) (q (w 0x235c06284f70a96 0xda419e80ae82cb 0x2c5c09e897b1092 0x14441fb868b10c6) (w 0x159c06284df02ca 0xbe60978df085d7 0x1f9c3b9840d109d 0x3e4072813d0e46))) (q (q (w 0xda41b184090946 0x25ec3c98301098a 0x141758567027e 0x1d442bd80c509be) (w 0x2c5c160847d01f6 0x250c42c89b710c6 0x4f60b2868d10ae 0x64419d87491d2d)) (q (w 0x278c16b84a3003a 0x1ce44db813d01ee 0xb04431885910c2 0x11f40b2868d01f6) (w 0x2df447680c5000a 0x3162228704800b 0x223209ec52907fd 0x7340f1858b08ca)))) (q (q (q (w 0xbae00e8f9c82cb 0xffa183c12f1141 0x1a9c27243438bfe 0x128c17582d8881b) (w 0x6ce08081b285d7 0x18da294c509118d 0xa1c10c46c38c1e 0x338421483f68e93)) (q (w 0x3bc2c58bd11d16 0x394a3a8c555029a 0xdec76047e78272 0x37c077872c9017) (w 0x266e30986f2916b 0xe7c262803507ad 0x218457788571286 0x297620283da9453))) (q (q (w 0xb52002ceeb0009 0x7644464a9584ce 0x2d7e13181f49633 0x17625bdc40507a5) (w 0x17525bec5e71c3e 0x26cc7294b8f96aa 0x108e21185b29367 0x13025e4cb2b0c6d)) (q (w 0x2af44e289330ea2 0xe141f4475188fa 0x9a45ff4c1388da 0x3b4c37c85c898f7) (w 0x1c443504d378c16 0x20ac4428f528d43 0x388a6b7c7fb157a 0x365625089b71022)))))) (q (q (q (q (q (w 0x179c6664df18a0e 0x387e0fc8a6e999b 0x2e6a673cce719f5 0x75c6594e5d80aa) (w 0x3a5e55e8f669ccb 0x1e9c3d689b70eba 0x10cc1cc8cf09d83 0x33c600288e88867)) (q (w 0x2dba5b3c60b16cd 0x180412c4b6f86a6 0x2e5453782589e4b 0x9341498a931baa) (w 0x2542f78a6f8492 0x4e44054dd583fa 0x22403e800c9ef7 0x29b613d8a6c9eff))) (q (q (w 0x34945ce85b50b62 0x34960fe85ed0cde 0x19542da8b1b0b61 0x19bc24b85ed047a) (w 0x7f46788d250226 0x25432a872e9a4b 0x33c43378d25061a 0xbb41a588508e5f)) (q (w 0x3dea692c2f30cb2 0x249c72983d30a9a 0x11f418d839d124a 0x29be0fe8a6e9ef7) (w 0x33c42f685db1efe 0x3b6c3ff45db8e5e 0x36ae33f8daa8e5f 0x16d42d8802d1635)))) (q (q (q (w 0x195432c82f31637 0x17b40fe869d1db7 0x3dfe678866f092e 0x3e0e1d382170ff9) (w 0x288a7c3c63f0de5 0x1cda511c67d0e22 0x3e262a984530746 0x368a7c7c50716ad)) (q (w 0x3c342da85b10706 0x17c433784370caa 0x8542e2443783fa 0x17dc7704f918c1e) (w 0x33c421b8f7e9dc3 0x3e4e38b89b4886f 0x14246ef89f5116d 0x27d44454f9b8cde))) (q (q (w 0x27d60ee81e11bbe 0x32cc7cfc55511d9 0x23947cd813513ea 0x2340498f931142) (w 0x10dc5378a230102 0x19bc23e8f7f0be2 0x399221bc5db19e2 0x19a451045db8aae)) (q (w 0x10de21b88d693eb 0x28865358ecd0019 0x288e251801316a1 0x128a537c28b0de5) (w 0xc244744b51802a 0x1dda21bc005086e 0xe545484e65806e 0x3e4e1518dee9eff))))) (q (q (q (q (w 0x325a21bc43711ad 0x1a0c71d4c97889a 0xb2c12c4f9b8c36 0x20ac77182fe9f43) (w 0x394c3ff87fb162e 0x3e8e1d983fe9dc7 0x39ac1b086091dc5 0xffa676c67d19da)) (q (w 0x55a735c5210a62 0xe5c2604ee380b6 0xfc421d83c69f4b 0x18242eb4fa787da) (w 0x4d47608ec49f53 0x3eb630d83c29f57 0x2aa60fc8aa9048d 0x250c3ae8a1f1ecd))) (q (q (w 0x24fc7b3c7990f42 0x259600e89649f5f 0x3ebe07881351f5d 0x8927d8cb2f02a9) (w 0x82418042938526 0x250c59f8f7a9f67 0x23b27bdc7e90fde 0x33c447287151702)) (q (w 0x3ede15386369f6b 0x3ee628884ff13e1 0x1d940fa801d1445 0x265c48f4a238e96) (w 0x36527dac0051f6a 0x298c46f4d9581e2 0x269c06c81cd08be 0x141c23e8af51966)))) (q (q (q (w 0x27a449249a78aae 0x4fc4d349e988be 0x33c44758fb51142 0x11f447585071b2a) (w 0x2b7a4d3cfb5086e 0x11f43528e190c52 0x261440885830a0e 0x11f425087e9136e)) (q (w 0x33643184a638a0e 0x249431d8ce29967 0x155466ccf1d073a 0x15545314ce38c16) (w 0x3656232858c94c7 0x11f46f84fb583c2 0x37f42c14df181e2 0x12844dc85829bfb))) (q (q (w 0x3eee199893e9373 0x2d5c3f981bf1a91 0x3c423e84a115ea 0x15bc1ff4d49825e) (w 0x1e9c27b87349f7b 0x34fe4e68d3e9f7f 0x33c44d38227000a 0xc041438a22934f)) (q (w 0xcdc19e8b231d8a 0x4d47d78f671d82 0x3c4113847d0582 0x269e4758437134e) (w 0x27a2511c67f16f9 0xe8c5444b7d8aae 0x85c4aa4fc1874e 0x3ea61cb8fa89f87)))))))))) (q (q (q (q (q (w 0x269c36081691361 0x119431b49a7800a 0x28344db82ea9f8b 0x2e5e2f78b9685d7) (w 0x3f1e15c82b704b1 0x2d4a406c80d1265 0x27827e4c217074e 0x9427e5c535069a)) (q (w 0x3f3e18b8fcd84c6 0x3f4628481dd16ad 0x1e4a39ac7350f4d 0x182c66c479388b2) (w 0x3f4e3aa815499b3 0x162a7eac34d0dc5 0x4f2595c6311656 0x89c69f413d8a7a))) (q (q (w 0x344a69fc9a70d12 0x2c8c104805503da 0x1d7c39c830102ae 0x11f426187ff162e) (w 0x344e09a82c101e2 0x23b446f85f113e9 0x26042be8ac09faf 0x344c2aa8fd7073a)) (q (w 0x33344734fd781e2 0x3df27ebcfd70cd2 0xccc13186e316ba 0x1ce4442893f1646) (w 0x13e428287ff157a 0x2bd4261836509ee 0x3c423e8555101a 0x1ce47dd480d8582)))) (q (q (q (w 0x130c27b87ff0dc6 0x3eee078847d15ea 0x254c762857d0e69 0x3eec2a5870906c2) (w 0x19a423e86b30cfa 0x313404b473581e2 0x196c35185e7110a 0x130c7dd88e7157a)) (q (w 0x1cd44768555101a 0x1a2423e8fd71b9e 0x344a39ac2270cd2 0x203621b8d3f0ad2) (w 0x26d446f8ced11d9 0x152c09a847d101a 0x10dc4d38d3f1a26 0x13dc4f0891c901b))) (q (q (w 0x3ebc1998d490ad2 0x1cd4689880d1222 0x269c66684371a7e 0x15a47dd47358cd2) (w 0x19a42f886970ca6 0x196c0f68b42901b 0x1fdc3718b23136e 0x394c27b89bb1ece)) (q (w 0x3c4334847d1302 0x203446f8faf0666 0x269c34482271b9e 0x254e21b87351a7e) (w 0xcbc51180070729 0xc040f6820904de 0x3d9c76085a51646 0x20344a988e70bce))))) (q (q (q (q (w 0x3c433484bb092e 0x89c6e789a71a7e 0x10dc39a82c10d12 0x3b147df8dee901b) (w 0x1c1438483610546 0x1acc33e8fbb0a96 0x1cd46e7880d11da 0x10dc4d38d3f01e2)) (q (w 0x19a4344847d044e 0x16e60f885b8886f 0x3f2239ac13f15d1 0x2af4260480d8282) (w 0x26d63348d5492a7 0x2d425a1c8871ea5 0x8d43d082a9143e 0xd942dc82d90462))) (q (q (w 0xbac3d3877d1d9e 0x239a154c2110582 0x1cd2175c6691aaa 0xb0446482110aaa) (w 0x152c39a4b5188fa 0x23941578a250b32 0xb0407b88b716a2 0x2284175821108fa)) (q (w 0xaa239ac4371192 0x1554574813919c6 0x84423e82c1101a 0x128c0c8851a96a3) (w 0x1d1c55e82d70942 0x1eb42af8a0d136e 0x4e472d8ae90f4e 0xe160847d0006)))) (q (q (q (w 0x2d4400186fd0551 0xbac40682110e6a 0x1b0423e82c11192 0x1b45cd4003886e) (w 0xaa62308ba28323 0x37fa175c5df11cd 0x1c1c54183610a96 0x254a37ec6b30a37)) (q (w 0x2bf43d683791d7e 0x3dec4068ab3093e 0xe7423e82c10422 0x20360368b1e8e6b) (w 0xfd20d8c2110361 0x1fee26087fb1056 0x1cd24a9c67d1a31 0x239c384845f06c2))) (q (w 0x1acc37e861b0892 0x3944a988df0cfa 0x13dc21b88c901f2 0x3dc45b813d055e) (w 0xdfb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,633901773859255879738145021976),(2,8120885333),(18,66800826099900788803485832),(19,98967322140813),(23,108312969494662),(36,13825794191),(41,8191322753158112985223),(67,923348437818286213),(75,9187550532977523703905),(76,15089778950056423038980),(86,12101564052048842203144),(87,3320765255824324280364),(92,828761849185075333),(98,77380661420849020725223623),(100,130869245464505973024653331),(102,108312298430598),(106,12081062043),(125,1697904893777846279),(127,25389360799403214108672004),(130,117111478493331),(148,12617996332616565071891),(158,139103053660317),(164,14362534021),(178,12987232993753462218846),(180,8523538517),(188,1860055372158091323),(192,562996686222671901),(193,9224371956933029240979),(200,1477220814515675153),(204,1711436585126035507),(206,102265387180181),(212,1121513419298078868),(216,3800421137436423634985),(217,4462669911486872350413504776413324),(228,114859316620739711664037924),(229,15827729787694776270870),(286,1121531562716209305),(296,4575067281746162974748),(309,9445872477612233072813),(311,1099005315826131108),(314,73753182877616450571665549),(324,170427658133519),(326,990909029768831124),(328,126941269622481847775969294),(329,126455716831366),(334,138551150149788),(336,7047444454062500708488),(340,12101501001654058950673),(343,139103052759068),(367,10330415389651463372805),(373,16712015974),(374,846777897163456660),(379,9445881522749001547966),(380,1261055727976554521),(386,572025879065714726),(387,10201260055),(390,9187586568369598701721),(397,1540278906820042759),(399,9445881522747390468275),(400,14020088496555383365692),(401,126035017979635242799349786),(407,1139538264241840292),(412,1711436584052023325),(417,139104127500494),(422,139100905914525),(424,572025877857476637),(426,1153058409375523029),(428,120960574455877),(429,1661854653530554376),(431,1098996520874180756),(435,210015244501051),(441,2080959),(442,1148554810553540792),(455,141304358969440),(478,999917328669024391),(486,6567824606745649446964),(490,1589788262325714952),(505,27204041057644087159070738),(506,1612349146650951721),(507,224306412503116),(518,126035128804232467466305562),(528,7416419879479216906373),(529,76170886807767536089759877),(537,4685864851875574652936),(539,1139547606264504405),(540,124825649582289029129879566),(547,14228119639),(600,120960574849172),(604,1130537661654278292),(613,9408961004756541432034),(617,122060220711062),(620,1013428127551529110),(624,8264952076524132671509),(625,810733705034899477),(626,126035018123768025208995866),(653,5192928284428645743149201014562869),(660,9371648620262064889941),(673,1135030266232471708),(675,5192920848324896149781944565596316),(676,544988887400448032),(721,26106183779),(729,129757942939812),(732,767561209891769560786784108550),(741,1076488417469587590),(742,9298203972522273767557),(743,37783433282889047305846804),(747,1071984270166769830),(749,3579082729299630039062),(794,111232096363470263503101960),(803,1544801748974714930),(808,1153061707239112815),(842,544961945942654984),(847,140754200363192),(848,9408979025203170083004),(856,9335119953376042066052),(862,74357940935341591244529842),(865,1657381293090275375),(880,1720444884832018526),(882,1153060608667254972),(884,1540284404713701401),(886,1022632168886658640546066219027),(890,1720444882952626235),(892,3137895),(894,5192928284428608736988049648820245),(895,77682892848727232232439986),(901,1153061708313116862),(902,1044959372659728548),(911,2804229396311381688324),(912,213856219611140),(913,216055242866692),(914,29319661241973535297241117),(915,1265540635704983572),(916,124824616366432827151122451),(917,222652312633348),(918,224851335888900),(919,1544748417559986184),(920,15385147558008749203476),(921,170427859386390),(923,29319919505397767626555414),(924,3547445),(925,1108007568553975958),(926,21761550277852453192908804),(928,3350793),(929,905307647540011140),(930,3547409),(931,126033542186047456325828627),(932,10847144917140509089798),(933,213858904293420),(934,216057927548972),(936,1062190940680720776838831611925),(937,1612345298024325127),(940,2892057),(942,3514649),(943,3547417),(944,3547421),(945,9445746397715132317841),(947,886458769325233916285786046505),(948,3252517),(949,89471283784231328468238340),(951,3350821),(952,3186983),(954,3252519),(955,30829305680793252013326340),(956,3350823),(959,10920801280799883444249),(960,3481897),(962,3547433),(963,128452426897000134244352014),(964,213861052039244),(965,217707194990636),(966,216060075294796),(967,222105241501740),(968,224854020571180),(969,307038147393944825487071715356),(970,222657145061452),(973,1481701871268839432),(974,11400650838089163833364),(977,1477234008990990404),(978,2548009),(980,3137847),(983,4686036005155095838768),(984,124826092304153396034289690),(986,103374078441400680801665031),(987,544951499508334612),(988,3350845),(989,7859263343236157448361),(990,3252549),(992,3252551),(993,1540278906820018195),(994,1612420065150943273),(997,26643054691),(1001,140754200109240),(1002,1139527817807241369),(1003,2941257),(1004,1878069772278399068),(1005,4422080338314117699579800034803847),(1006,27381252195),(1007,12618144960200697258009),(1008,27112816739),(1009,1878068121400131634),(1010,9408979015306290380975),(1011,12618036865013211799571),(1013,12544222866021097381908),(1014,4612100396326377136148),(1016,4612068869479718101021),(1018,2810153),(1020,1098995421160382485),(1021,33249260492067685704187945),(1022,31133049957879183223078934),(1024,762589200042650530362150666244),(1025,762589200042650530363560067078),(1028,3652860698394811244615),(1029,27203967239142594794635270),(1030,12101501001654193168401),(1035,2891897),(1036,14131746243216962732054),(1038,69827377684533),(1039,140202833862860),(1040,77380587633871627382128813),(1041,170432825843765),(1042,38388006922701498757808169),(1043,1873554076412198953),(1044,3449191),(1045,3481959),(1049,4575283472122610548780),(1053,9408969982265559056532),(1058,207265190248496),(1059,3481969),(1060,66524480446484),(1062,1265571975679049776),(1063,1860053722890649650),(1064,9445881522749001416890),(1065,14647106647829904506884),(1066,119998505593084561550655492),(1069,207265324466224),(1070,633901773859782876769910694036),(1074,222657480679500),(1075,117112149426308),(1076,544994933439070225),(1077,62644818754065449564296782821318008902),(1078,3136320334185749331972),(1080,1265544484197122068),(1081,1477234008990973960),(1082,1121526065158439108),(1085,69827377963105),(1086,27808430103891370167156756),(1095,900799093062967305),(1103,123705863905308),(1114,1842018978516606982),(1130,13209264933140576059430),(1132,1612349146651058246),(1133,127006747828393),(1134,2810165),(1170,12618036868861838114889),(1171,12618036870511105556559),(1172,84122438606985),(1173,29319919527889374464344072),(1174,309514329740841444447195701270),(1175,1720444885033271358),(1176,210015244755038),(1177,1540282755446382614),(1178,6383316631413488566420),(1179,114860497212369227316109380),(1180,1720444882952806462),(1181,110511187443849),(1182,11363577188362718978073),(1183,1387155418501259289),(1184,1148536116574019782),(1185,3383639),(1186,26297162171447533184950280),(1187,1481735960290443286),(1188,13209264929290070573078),(1189,3383607),(1190,2547993),(1191,154485544861718),(1192,2287634973514098982932),(1193,1153061709319971017),(1194,2140029502323630850052),(1195,3416445),(1196,37782916796576829731733536),(1197,37783433354953239219109968),(1198,120960574455941),(1199,1261055726567235604),(1200,1720444884832018494),(1201,29319845686892426971840520),(1202,126033652911562739270451205),(1203,1153061708313116883),(1204,66498963579883003948712076),(1205,28412966877236173258014740),(1206,14094708658023879393302),(1207,1544804497485185046),(1208,1540282755446104086),(1209,959353042293014660),(1210,1098999269653364937),(1211,9445872506202152935572),(1212,170428463489046),(1213,170430141284405),(1214,1148557009912430812),(1215,9445881522748330311893),(1216,31133234447846165530746900),(1217,1148539965200285846),(1218,3383679),(1219,572025878327517244),(1220,1711436586065240109),(1221,968391031363379333),(1222,11363464594523139842073),(1223,136901614051368),(1224,101715094208552),(1225,99516876472454),(1226,141304224751712),(1227,141303955292256),(1228,9445872512251077689564),(1229,1720444884831682607),(1230,3137657),(1231,990909030104211609),(1232,210015244755031),(1233,141304358969468),(1234,141303955308668),(1235,141298586280021),(1236,38387896273767753061204000),(1237,4686022490508124356633),(1238,1153058410315186389),(1239,3121461),(1240,141295700902008),(1241,13245226163519336554518),(1242,140754468937959),(1243,3416405),(1244,29319919527918515348176916),(1245,15637348392),(1246,15636955176),(1247,9003074081740625051817),(1248,29319919527919614859722784),(1249,74357498236005668642955430),(1250,3514721),(1251,15827743316089871400992),(1252,1878030185027371028),(1253,1040449724912705683),(1254,101712878960664),(1255,1139547611433017528),(1256,37782326446705681365180436),(1257,115465033918161135642271766),(1258,968384434159108228),(1259,15790975927630359339028),(1260,101716972601368),(1261,1139527817807634633),(1262,9445881522748867313852),(1263,9408852905719019782279),(1264,9408979022453115945148),(1265,169328347742228),(1266,61151627840759842286550525659614412832),(1267,9445746396066401747101),(1268,31133418946815949248544841),(1269,139104663568468),(1270,101715093651496),(1271,1855536379099480096),(1272,3320765255823988736044),(1273,1153058410180829368),(1274,1148557009912398008),(1275,117110136283270),(1276,1108020212937572502),(1277,3088693),(1278,2531449),(1279,66524010545172),(1280,1121517267924459668),(1281,9445872513898734067869),(1282,1139527817807241364),(1283,995415378712182941),(1284,121510330744989),(1285,1044947826982305928),(1286,3416373),(1287,1153060607593439420),(1288,136901614051380),(1289,1535760461839351828),(1290,25692699239112873404039188),(1291,7674552683927042113669),(1292,959379434061930643),(1293,945888956936517634263725096980),(1294,29319845709414273399390228),(1295,3514709),(1296,60755311558116503454810246),(1297,616563963369094323334083297414),(1298,88521223381088),(1299,3449209),(1300,13909236889829459394567),(1301,3383655),(1302,1720444883154198590),(1303,1139534415481462938),(1304,31131979875570177766735876),(1305,1540353673946349638),(1306,4685968442363652587568),(1307,9445872513899069612189),(1308,15237506057473788264470),(1309,2793593),(1310,115465033918152339079282710),(1311,12544348966810663755796),(1312,37783433305389451108917273),(1313,1108003719926767639),(1314,3121529),(1315,119861063303365),(1316,4543769842966944693432111093366920),(1317,29319919505393919335858198),(1318,959379434061930644),(1319,1387154318989631508),(1320,1135011022027194523),(1321,117112082866324),(1322,117108257235078),(1323,7416311777694326096017),(1324,1098995421160833157),(1325,1157563659545469103),(1326,12101482989454908489736),(1327,9003056067342652514500),(1328,1099005867595538637),(1329,4686035998007800537108),(1330,136905708339384),(1331,5792966772360890876038),(1332,2531625),(1333,7416419867934143488133),(1334,138554371514557),(1335,14093884496541143916583),(1336,83023128215684),(1337,85770296074293),(1338,3449175),(1339,1544804499364569182),(1340,38387896242240905932324934),(1341,3449161),(1342,1589814653826416708),(1343,3579082721602243395592),(1344,29319919473868721944264712),(1345,9445881522749001547998),(1346,9003060563795521085588),(1347,1396172515172565033),(1348,3320765255821304053764),(1349,73751411801025942761144454),(1350,95668719894569),(1351,3320792278522472734724),(1352,9298258019017209512132),(1353,139100905971886),(1354,11363685274753373192237),(1355,1878069772278267964),(1356,37783433305410893599178784),(1357,227052506890262),(1358,9445881522749001416894),(1359,169328817643556),(1360,178676679950412),(1361,15385147554160458506269),(1362,62870046267194771252543621),(1363,2793801),(1364,73753035303651215773319304),(1365,1585336894332993561),(1366,9335151507164628623556),(1367,1044959372659425413),(1368,76473634987712128386293907),(1369,170428463489062),(1370,114860497212369227316109332),(1371,218254736023556),(1372,109413085282471),(1373,1724931989905834064),(1374,3514711),(1375,2878034374362090676251),(1376,3210116313278843133972),(1377,3320765255824928448516),(1378,1121530463137636536),(1379,1711437685778645084),(1380,1531278304836354068),(1381,76473634987712128990462130),(1382,12544200348022960726045),(1383,12544222866021097578525),(1384,1396185710385864745),(1385,1585320401457250329),(1386,9076870067985173766183),(1387,1153058410180968679),(1388,815249949046530182),(1389,140754200477928),(1390,1153058410315030712),(1391,37783433354950489835978772),(1392,1585320401322975264),(1393,1540278906014556182),(1394,140204578291884),(1395,1121531562716471480),(1396,3468379744108309430294),(1397,136904701427878),(1398,73753182904654541010337960),(1399,3514697),(1400,77077544414117043620905126),(1401,23112737964108463971812826934081216541120718536872),(1402,3468402264857574031380),(1403,193520556818449),(1404,9187519004480523280552),(1405,114860497212360430753120276),(1406,218254266122244),(1407,217709342736460),(1408,1535771458297954312),(1409,13909259409475521249300),(1410,224306882363473),(1411,103915996954781),(1412,1585336894333091872),(1413,1711471770639220828),(1414,10330361346455935041553),(1415,11437981243027986300966),(1416,9076811512392852299974),(1417,1261090910939324436),(1418,15385147574503101579341),(1419,3547447),(1420,9664471073),(1421,73753035303672658330419349),(1422,1040433780048076967),(1423,1477234008990990344),(1424,12101501001654193168409),(1425,1387155418031357977),(1426,170432825442329),(1427,1711436584052219964),(1428,15385147558010427047996),(1429,4058770138308480204832),(1430,1337586683192983560),(1431,2531609),(1432,15384967400829044949012),(1433,29319845686869884097691656),(1434,1130538760830238870),(1435,11363577184513824161817),(1436,12986944728738130296861),(1437,1108009218089869510),(1438,959382182505652377),(1439,3481929),(1440,1153058410180960440),(1441,15939599238177552580646),(1442,66497856775238581375606917),(1443,572010484694687769),(1444,1396172513494769689),(1445,85768416796697),(1446,1697926884815781926),(1447,2287567419519688425480),(1449,3210102802481169088534),(1450,139654017376430),(1451,27808430166941764950343700),(1452,38387195193903562189250585),(1453,170427658059801),(1454,38387490413869084560539692),(1455,1315084628981489668),(1456,1261030437799796743),(1457,9187586568371612229816),(1458,828754151395762311),(1459,1612358493842235462),(1460,828750302635278469),(1461,117107921231941),(1462,16711999672),(1463,9334881263145278742681),(1464,9076843046387409543207),(1465,563017031751532604),(1466,3088727),(1467,544987237797380118),(1468,4464575988282216226838),(1469,12101482989454908506180),(1470,3800466178931396591689),(1471,936859236700323909),(1472,69827377684565),(1473,572025880273731646),(1474,954848886466486293),(1475,105014636109975),(1476,1035944471051493460),(1477,9076843046387410083975),(1478,4612231000717047078932),(1479,628947897455209185316324098214),(1480,10330320812410021150725),(1481,5030646720144626139966433471561894),(1482,1022420481855627428),(1483,1148544912062750855),(1484,1477288985042165768),(1485,1477220814515478536),(1486,1022418282630906004),(1487,968391031027835033),(1488,1148541614467629206),(1489,12101424440460393652241),(1490,1143993478645424169),(1491,1135011021691650204),(1492,3375225),(1493,8560329696077853819015),(1494,572023680042401840),(1495,1148541614467727510),(1496,1657394489109307440),(1497,684626311486185496),(1498,12544348966810663952413),(1499,9664077865),(1500,1720444885033402430),(1501,93701196901652660139024406),(1502,37782953658532082641051652),(1503,1585320401323122720),(1504,1585320401255530525),(1505,9445881521099733065823),(1506,1720545490481430553),(1507,14905536726140107472942),(1508,194071184932912),(1509,170428463259667),(1510,544961945942671368),(1511,12987079838376621506589),(1512,12987079838376621940768),(1513,77380661434351023514378446),(1514,1585320401255964704),(1515,1261054627055607827),(1516,1148540514956067020),(1517,170429872848918),(1518,3394583749617892139028),(1519,1612345298024710185),(1520,210015244632161),(1521,7674777890300112208007),(1522,990910129817165981),(1523,1139527817807437981),(1524,9408979025203169960124),(1525,1148536116574019785),(1526,1823973793681547270),(1527,1720545490481061935),(1528,1396143375027191815),(1529,539803519761609985081052635269),(1530,1585320401323008032),(1531,10330505466592283009046),(1532,170428463464473),(1533,1589840493758890006),(1534,12987070831176964505632),(1535,2250764014361342476316),(1536,940872212773663045762414903324),(1537,1711436584052031547),(1538,9408965508355497582782),(1539,1720444884831576111),(1540,111234678988720772987093070),(1541,1040453574143393993),(1542,1139542110049312935),(1543,170427591024662),(1544,1396143375564267558),(1545,8301958181607116439685),(1546,10330559509787811454981),(1547,544983385345523720),(1548,544953148775776264),(1549,170437120507942),(1550,141304359002208),(1551,2515249074903823188992562502352900),(1552,77380587498732848476881044),(1553,544953148775776276),(1554,130857387614409),(1555,9003002018100078477460),(1556,9445872513900345000045),(1557,12101424440460527869977),(1558,12101501004952929615880),(1559,1333088032240345093),(1560,631425591586668718407550746814),(1561,11437206528223762104329),(1562,14508622630536774728974344),(1563,544975691784421384),(1564,8117535783463230546077),(1565,118203875909655),(1566,1720444884026376251),(1567,623995532539951397781544075412),(1568,2941049),(1569,1711436584052285500),(1570,74357719596934553157623974),(1571,1860056473280430142),(1572,1333122117302255624),(1573,1040453574143418569),(1575,571978045544669192),(1576,74357129229057800092704914),(1577,693273625967052098185692708889),(1578,2941239),(1579,1824027674583752780),(1580,1144052860663341242),(1581,14508622639543973983731720),(1582,9261364504478491115668),(1583,9076798001593969074199),(1584,1265564827913945120),(1585,29319919473846178935898120),(1586,981902929958609095),(1587,15054128484548317233184),(1588,13614134027244725207072),(1589,1044947826981871749),(1590,1040453574143320214),(1591,8560221605838304977032),(1592,74357498236005667501834374),(1593,70125962606845551457730696),(1594,70125962683406745123029128),(1595,1044949476249747589),(1596,9002970490152766840979),(1597,4021664959535279095836),(1598,29319808824936074953621524),(1599,77380661420849021262217422),(1600,1040453574142902404),(1601,1720444885033402462),(1602,66498484090639526938181777),(1603,139654017458350),(1604,106397573627092320303743008),(1605,12544348966810663755801),(1606,1108007568553951303),(1607,12027664488512367419431),(1608,1396172512689307655),(1609,51509674068471730866171793022356987908),(1610,1612345298024800335),(1611,1477295590097887300),(1612,544988887534764064),(1613,1585320400517718048),(1614,140202431144134),(1615,563016480049487932),(1616,1076486768202145926),(1617,1013431426489106636),(1618,123709890928846),(1619,9003024534998502457540),(1620,1585320401457348681),(1621,9445746397715132653728),(1622,1139534415078654100),(1623,140204444491960),(1624,117112082825364),(1625,13577925161558420881477),(1626,544988887534608416),(1627,6789217058628868120709),(1628,1657384043010195473),(1629,136905708085432),(1630,609136020496080754009288392838),(1631,9187514494832574906515),(1632,1612345298024783945),(1633,1720444883556876350),(1634,4058720595962860273696),(1635,4464548966684317450269),(1636,828750302635262087),(1637,135805256892580),(1639,9445872510599729422493),(1640,5132053810961823121390707389276308),(1641,55616491367525793297211525),(1642,136905037242564),(1643,136904701411437),(1644,4685936917166730920009),(1645,1108003720128938134),(1646,120960574890132),(1647,136905171460193),(1648,1842020078028251140),(1649,4685936918815998361673),(1650,161084493905996),(1651,31133455808773400576704537),(1652,1098999269653364805),(1653,1098999269787607236),(1655,1477220814515544081),(1656,16643711061),(1657,9445872506202488479932),(1658,29319919527921814218211350),(1659,4612122917624860639254),(1660,572025880273862718),(1661,1540278906820018201),(1662,544986138151632964),(1663,66524614664230),(1664,66524614639641),(1665,9224480056519031406770),(1666,1126036811544150194),(1667,169328817643540),(1668,1098999269653364869),(1669,1121517267790217349),(1670,66522601168916),(1671,73751743860435318383739014),(1672,10330415389651731947542),(1674,12544222866020157857817),(1675,1153058410315284681),(1677,136904700715105),(1678,120960574963860),(1679,1153060609606779068),(1680,990909029500035205),(1681,9408884439714182586569),(1682,5192928284428424274104244937982100),(1683,544759511306622050728527675525),(1684,8302025743298712903840),(1685,936859236700463237),(1686,1040449725517054102),(1687,8560239617486827618436),(1688,8560329699926145007752),(1689,9335178530960543547549),(1690,2140029502325107499012),(1691,4686036001305194381350),(1692,1062977069704093860),(1693,1139534415078768788),(1694,9335178535359059959996),(1696,1108003719927685270),(1697,1121518367436087446),(1698,13023838211936606199833),(1699,170428463489049),(1701,1153058410180960457),(1702,1098995421161300116),(1703,1148544913002610895),(1704,1612420065151172678),(1705,1878068121400131637),(1707,1153058410315284711),(1708,170432825565209),(1709,238052790673433),(1710,1013427027905642644),(1711,1153061709051494632),(1712,1148554810553598177),(1713,1108007568553951367),(1714,1121518367436087431),(1715,75264192600716641195188359),(1716,17181909223),(1717,8744680027829260558468),(1718,76775608134141813517041800),(1719,1544804498089426982),(1720,1153045214429700177),(1721,9445854496202830799045),(1722,77380661420850670529659086),(1723,1139528917520589001),(1724,67628085788694),(1725,1139528917520195737),(1726,1387177408263856148),(1727,8560329692229227577479),(1728,138003609215111),(1729,66526292459573),(1730,69827377963102),(1731,8302034753246612496544),(1732,572025880273805374),(1733,69827377963111),(1734,990909029500231833),(1735,1098999269652856979),(1736,990910129817165977),(1737,117111478452371),(1738,1585320401322639377),(1739,153933775577108),(1740,9408852908469007302810),(1741,1153061706366836926),(1742,1044952225498603718),(1743,1153060607123661005),(1744,7674750867053080682629),(1745,138554371571901),(1746,83573018247301),(1747,1108007568822427783),(1748,68009789020199388517245081),(1749,1121530463137497257),(1750,1121523315238314152),(1751,38387453493361538668937248),(1752,9187469458837173674137),(1753,1387141674135953433),(1754,118211795820692),(1755,64987400661665223802036359),(1756,1585320401323089952),(1757,609136020754357694537387278470),(1758,120960574963913),(1759,120960709206217),(1760,1108007568822427798),(1761,7416419867933875028103),(1762,1139534415078768836),(1763,1148557009039925461),(1764,7859141737249454194841),(1765,9445872506202152755387),(1766,1837521980522930254),(1768,12618969113984703447062),(1769,8301958157414907936913),(1770,9334957825989352431769),(1771,9408911461862038323398),(1772,1837528577726980174),(1773,4685878361574743728172),(1774,77380587633858423040450581),(1775,139100905971740),(1776,114860054490519153861533766),(1777,1842018980395655174),(1778,15385147560759206117436),(1779,1013429776953229513),(1780,123709689569481),(1781,12618969113984703643670),(1782,1860038328989499417),(1783,77380587633871626241040558),(1784,4612122915425703338009),(1785,1585320401457192977),(1786,6287762396230122753600748932710404),(1787,15385147558008279416877),(1788,16040902799),(1789,1697904893777821703),(1790,479174403733819261588376388718254826782726),(1792,129757941899301),(1793,66526963753045),(1794,544953148775759880),(1795,1540353673946349590),(1796,68009751991575211039375496),(1797,1261061223655587860),(1798,9335065929424987136153),(1799,9002961468658854166676),(1800,1153058408234393753),(1801,4686022494354066022438),(1802,9408961008055076266168),(1803,9187523500931043066009),(1804,14093884498193632993367),(1805,12987070831177568526409),(1806,1076477972109123718),(1807,1139538264241578153),(1808,990909030104375444),(1809,1585320401323089945),(1810,74357498236005667703169159),(1811,8744801638765309755528),(1812,12618969113984703447065),(1813,1585320400853245984),(1814,7416352313939464470676),(1815,1153045214430617760),(1816,307037240588872628475169177628),(1817,136905707946153),(1818,169877902245910),(1819,95508275970799701485330437),(1820,10920936384940078211079),(1821,9408979023553500029150),(1822,1387177408666705956),(1823,1153060607526084765),(1824,1860038328989302806),(1825,255041945254959759420305866760),(1826,9445746396615218036881),(1827,12618036865012607426579),(1828,170428396429350),(1829,13209264929288661360678),(1830,13208364209366475923529),(1831,1261055726097432584),(1832,544989986912116756),(1833,12618036865013211799574),(1834,9408839397120100843670),(1835,56494725332533973593065928753254809604),(1836,170426852622355),(1837,170430141087763),(1838,1477255999223529489),(1839,15717068780756244143063044),(1840,1860040527677202491),(1841,7932928713543084351635),(1842,30829305680793252013350916),(1843,210029673177175),(1844,85771571437601),(1845,139103322218702),(1846,9408852905719624155286),(1847,202315508604967),(1848,111225750692521606445121612),(1849,122060220457095),(1850,122060220211335),(1851,1040455223679312073),(1852,1720444884026613847),(1853,14094852773212559433753),(1854,1540281106178916377),(1855,14093884495994609451030),(1856,30830486416546749686530052),(1857,38386900045993434027507756),(1858,123709689569425),(1859,9445872513900345000109),(1860,1022438075987951764),(1861,1585320401457225760),(1862,240187571441019956135555612716),(1863,191870819483724),(1864,13208332681418627137543),(1865,1112523263144796361),(1866,27203967239144242988359686),(1867,1062255322732092060519150829588),(1868,1148557009912447198),(1869,1657385142522028080),(1870,136905774579814),(1871,3468379745756368805908),(1872,12101501009351378804804),(1873,1697917539570728982),(1874,544996034963906582),(1875,544988887534706717),(1876,170437120811061),(1877,572024229797994543),(1878,8191322730618124664967),(1879,29017651170518961356374044),(1880,67103316016415098771914884),(1881,762589200042668544762002423814),(1882,1697926886695206991),(1883,141304223744096),(1884,103915929854108),(1885,8560329705974398263431),(1886,15717068780757343856017412),(1887,1783478785128718412),(1888,11474266673745844420628),(1889,990909029500002437),(1890,1396163717401845785),(1891,169334790332452),(1892,459421593857802316),(1893,3800421137436423733286),(1894,828750302635253896),(1895,1396172513494868009),(1896,544988887400448017),(1897,1720444885033345086),(1898,4464548965584470253585),(1899,1333122117772058632),(1900,10330559516384411435016),(1901,611616132442218471465571229860),(1902,136903627710648),(1903,75264118773201901591314632),(1904,4612176960270029504558),(1905,10330505457795518857223),(1906,13245226167367962869833),(1907,12101528030949210136644),(1908,9445881521099197178046),(1909,8523817047),(1910,1860038328989302809),(1911,12618144956902162350105),(1912,170435510525977),(1913,12101951365465422241817),(1914,153933305774088),(1915,12618969110132251762695),(1916,1540282755446358035),(1917,28715308994614063085436932),(1918,1396168115448234017),(1919,1697904892972613657),(1920,1139534415213011077),(1921,8560226109437932413073),(1922,74357424408490929508958408),(1923,97318457409577),(1924,161082346160172),(1925,1711436585126027349),(1926,1112492474403037348),(1927,10920801280799883427865),(1928,201764276387884),(1929,33551491928951996283306028),(1930,1711437685778645052),(1931,108202919603130168215150629),(1932,12987079838376689066064),(1933,10367565622014466637846),(1934,4686022490507923087433),(1935,1400689311490039870),(1936,1531339877957410836),(1937,2140029502324100751364),(1938,139104127238318),(1939,807162900397201507375384698886),(1940,1657394487230062640),(1941,12101424440460393652249),(1942,8302034753246343725201),(1943,10920756244804012417032),(1944,1787951594671849476),(1945,17531121683047830522052612),(1946,1711436585126060123),(1947,15054128499941815599136),(1948,1711436585125765173),(1949,1783495278876639276),(1950,27203708975711765798461486),(1951,1720444885033345118),(1952,202317522141229),(1953,1657385142253649997),(1954,12986944723789992796192),(1955,30829748429675369062522886),(1956,1697925787183595597),(1957,1612358492499787814),(1958,222104771739692),(1959,1040453574143418518),(1960,1612356293946564646),(1961,14094924830806597419046),(1962,1657368647565705263),(1963,227055460081702),(1964,1612476689999912967),(1965,1612345298024652847),(1966,7859141721854412128389),(1967,1657368647431487533),(1968,1139540463667921060),(1969,88256049182648739656007684),(1970,14647097629632178044934),(1972,1315111018065862660),(1973,9408979023552627589310),(1974,911234490275600572310266429481),(1975,14093884498192559104071),(1976,563016480049553468),(1977,123709890871453),(1978,10920688686960572833809),(1979,10330361342607443001351),(1980,11363433064927097757716),(1982,1720513054888542302),(1983,623995532835135331207757758596),(1984,911233885738777675266622283817),(1985,3800421137435886534663),(1986,2089311044680134223620899460161575),(1987,1720444884026376243),(1988,3800466176182080241686),(1989,1333091880732368901),(1990,202317387915335),(1991,309514329408786528776199782420),(1992,196819494387759),(1993,77380587633871627516346559),(1994,217707195015209),(1995,1783494178157273166),(1996,99134869016251544799338533),(1997,9408979015306290381007),(1998,841824919413315696059228405764),(1999,139644487065687),(2000,99517816225964),(2001,981896882443313287),(2002,1540340480276619346),(2003,70126184003803232857030790),(2004,1044962118283944007),(2005,3210116308882205909012),(2006,77077839584549018143350918),(2008,1391629878721429524),(2009,170435509895190),(2010,1585320401322582033),(2011,202322018680912),(2012,37782363340203724858834988),(2014,1148541615004565708),(2016,31133160660864922755940356),(2017,31131979884579026288918532),(2018,1657385142521823249),(2019,102266461036689),(2021,9408979022453115568285),(2022,4575067281746162917404),(2023,4575076290594685100060),(2024,29319587441458402151284756),(2025,1855500640340590612),(2026,77380587633871626240901277)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596745,get4 s2596745 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596745 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1acc38384491539 0x19a437e86e28e6b 0x187428d46fd8d66 0xe740d8451b8d66) (w 0x19f4160851b11ce 0x10dc464895311be 0x22dc37e834d08fa 0xcac33341b181ee)) (q (w 0x96427384e90e12 0x2fa4371860107fe 0x19f4359866913ba 0x19f43348d568657) (w 0x152c3e2870489d3 0x1fa44a18a2b0982 0x11f437184f70942 0x28cc3b3451b8d66))) (q (q (w 0x1e644a589431456 0x146c19982c105ae 0x237c27488e7073a 0x23b433e81b112a6) (w 0x19a423e80031192 0x15a43fd4003886e 0xbaa0d8c60b073a 0x1a6446f847d19c6)) (q (w 0xc2c4e788e50cd2 0x13a609f84c285d7 0x18242a58ee507e9 0xe743598707153a) (w 0x146c1b08eca8a37 0x177c473839d0422 0x11f434c82eb11da 0x237c18588c90cd2)))) (q (q (q (w 0x23b40d888e685d7 0x237c175867d0cfe 0x232446b830b0fa6 0x10dc23e80031142) (w 0x6c670e8c708007 0xc175c1691349 0x2bf47ca40038d82 0xbae36082ea8a37)) (q (w 0x25aa37ec1e11619 0x1b8a383c12f03ae 0x2af427b88851efa 0x24ca3b3c93315ea) (w 0x824575472f8e5e 0x15a439747c5872e 0x25aa3fdc06f025e 0x3ac0978569039e))) (q (q (w 0x1c1e2ab870692a7 0x2c360018a3381e2 0x2d461608ec10601 0xd341954c4d826a) (w 0x169466f861b0c3a 0x223472288de999b 0x13dc034806f039a 0x25ae57a872f12d6)) (q (w 0x7340ed87631119 0xabc2908b5707fe 0x23944ca84f70a62 0x345c3fd88de99c7) (w 0x23243348b0d132a 0x1fee00180f1086e 0x345c46f806f0e5d 0xc07888c90cd2))))) (q (q (q (q (w 0x33b65868995086e 0x2a7471d8ce31f25 0x19a423e8ced0a96 0x23944ca800301e2) (w 0x1fec47686b3161a 0x17623fdc003025e 0x3774104813d088a 0x1bc431f86a315d2)) (q (w 0x177c2d28cdf0c12 0x155407588b708fa 0x239c1088f52961b 0x1d44442882d161a) (w 0x10dc46480030aaa 0x8d43fa8cfa8ea3 0x17542e98209072e 0x1bc5ac88e70c3e))) (q (q (w 0x16a42ff88df07fe 0x7b413b82591a2e 0x3084372865b0d6e 0x11f447282af146e) (w 0x36421b88c90cd2 0x3ac45b8e3f1bbe 0x1d443fd88d70006 0x239c2f280968ea3)) (q (w 0x237c304860b0cb6 0x13dc03787671406 0x2bd439788b71bbe 0x19a423e85551fa2) (w 0xfcc40486ec8ecf 0x250c25184c506f2 0x55c3ab8755136e 0x345c76088df00de)))) (q (q (q (w 0x1d9c472896b0abe 0xc3a8866908fa 0x1fec46b84371192 0xfaa1f9c003025e) (w 0xddc02a888d08d2 0x127c3b586fd0bd6 0x26dc3c0875d11be 0x1eac3d68397073a)) (q (w 0xc0c3fe876d0f4e 0x239c7c182110e56 0x10dc464847d199a 0x1fec27b80df01de) (w 0x22dc09e873506c2 0xc3598ddd01d6 0xcaa376c3f311da 0x1c1a195c61b1526))) (q (q (w 0xcaa376c0030dda 0x152c2d28e3b0fca 0x1bc721872f11ce 0x22dc0758d1711be) (w 0x11f437688e5146e 0x10dc46480030cd2 0x23b435987fb11ae 0xcae001812f07e6)) (q (w 0xcaa1f9c453183d 0x18fc53b42eb85d6 0x11f42aa8ae91266 0x239c108867d11da) (w 0x4d421b88c90cfe 0x3132195c00305d6 0x254c45b46ed81e2 0x239437688d7146e)))))) (q (q (q (q (q (w 0x239c108832b132a 0x194c33e867f11da 0x10dc00188c905d6 0xbae59781568007) (w 0x16d2195c273040d 0x10de33885af0d62 0x1ac61c582050b69 0x1752376c04d0bb1)) (q (w 0x7fc13747078c3a 0x26147a9426f8716 0x2e3c2ec472f9456 0x2c8c5af893e8ea3) (w 0x1c1a3f2c7650ecf 0x1c1e3418259163a 0x37523fac3831559 0x1fee46488a113b2))) (q (q (w 0x81a001c00319e1 0x8247d447fd800e 0x24ce13e81ac9013 0xaea17bc62505ed) (w 0x254e05f80b7052e 0x1df63be87f70f69 0x1b7a3dac6b71e49 0x357a3fbc5ff0a7a)) (q (w 0x1ea4661496b8e22 0x1640ac4a039d9e 0x29de1b08ece946f 0xd3437187b50dc9) (w 0xbde39a82f68f6b 0x10da556c32506ad 0x2c7a21bc007072a 0x14d43da4b0d80ba)))) (q (q (q (w 0x2d6638b89b4963b 0x16625afc60d1e25 0x7bc16a4b8f9f7a 0x2d160868b44989b) (w 0x13c606b84f10929 0x39525f4c66917d1 0x1a044e74ccd8aee 0x333e33c8cce99c7)) (q (w 0x1ac2676c66b1a2d 0x19c43fb46b18cf2 0x33c62418e7c8fef 0x2c723dac6710f69) (w 0x14544e84b1d8ce2 0x344e3248eda93a3 0x31f268bc2151c95 0x11442194c7d8906))) (q (q (w 0x5960b28a248867 0x334268cc86d1cad 0x47417686750a76 0x169c34f4cd186a6) (w 0x14b436f8657095e 0x1c5c3348add0ca6 0x2a8e19f8aa29a7f 0x393a2edc12f0bb5)) (q (w 0x10ec2e94d4980de 0x11640338a889aab 0x2d0638b8b409aaf 0xfba6afcd6111d9) (w 0x31542e34dcf80fe 0xf4c6ab83d698ab 0x2a6e54d87549aaf 0xb626eacf110c31))))) (q (q (q (q (w 0x38bc5c74ddd83e2 0x32ae2ba8caa971f 0x4d4673864316a5 0xee41108aea99cf) (w 0xe2c2f583ec9bff 0xe741088f4a9c3b 0x177c30d84ca9c87 0xc941b84e458b4a)) (q (w 0x1eaa725ceb905ee 0x3d444b04e55908e 0x25ae334896a92c3 0x3272bc9f511f1) (w 0xf3c2c54e7d8772 0x3b6e38b89ac9d97 0x28125e4cbc90b15 0x2b82772c109091a))) (q (q (w 0x1d640aa4f1189ee 0x155c097858b0eb3 0x237c22f8f1383ae 0x1bc22f8c629e4b) (w 0x2abc01584b098c7 0x1bc1ea4f4b8726 0x1acc410897e87ab 0x120c58248218ce6)) (q (w 0x3a026fec5831bfa 0x74c44e4f678862 0x16942f0870c9ef7 0x99c12e86389efb) (w 0x149429b83fe9f07 0xa5614a82589f27 0x3b6a7d4c4590c61 0x2aba7d7c67f0bce)))) (q (q (q (w 0x1e3a7ddc5a503fe 0x1dda7dec3350676 0xc5c7a34fbf890a 0x341c1438ef704c6) (w 0x250c76283011c9e 0x215c58b875f0e72 0xb044ff868f10c6 0x20244e94fc9826a)) (q (w 0x3f22404ceef1c82 0x4d416089ff1866 0x2c5c3af8e4f11ae 0x30ce2dd868f10c6) (w 0x393e4748faf11c1 0x3904261836b1f7d 0x37b609a89431bda 0x4d44a189851011))) (q (q (w 0x1d5470548098aaa 0x239456b89b11012 0x1b044748e4f0bce 0xc61989eb026a) (w 0x2d064f58b409c17 0x2c82727c5e515cd 0x252c59f83010f8a 0x4d46a487550eb6)) (q (w 0x2d8c46f47c58582 0x2d0446488e50f8a 0x27ac18788e90cfe 0x235c70580031866) (w 0xfc26347c59142 0x2d8e0a083011683 0x3f52619cf431ce1 0x3bca705c6730a76))))))) (q (q (q (q (q (q (w 0x120c57f84b708b2 0x3bce261885508f6 0xd66037835910e5 0x274c03780591ecd) (w 0x28da7b3c159098e 0x11ec50241338266 0x238445b87771bf6 0x2c5c762830106d6)) (q (w 0x4d4001868f10c6 0x1bbc7b34a378582 0x9a411c863302a6 0x2bf416a878f1f2a) (w 0xd9410785b90e56 0x211c762830106d6 0x1e1439c8943130a 0x215c42f8b170ebe))) (q (q (w 0x36451b868f10c6 0x3b407482c1026a 0x1bbe2dd88e901ba 0x235a51bc20f01fd) (w 0x37d2377c7c50dde 0xfc7774f6783de 0x4d44a18e411bda 0x2d046f64faf8aaa)) (q (w 0x2d064a181351c82 0x250c2aa8d1b13a5 0xe244334d1b930a 0xfbc1f884b30772) (w 0x2e2c0064ded8bca 0x12c40118661091a 0x19fc2f28ded0966 0x3efe5ac88e49bdb)))) (q (q (q (w 0x117c5694fd18dde 0x16ec1138faf101e 0x321a569c0ed0aaa 0xe042e983ff0c3e) (w 0x12c41ee86610916 0x237c29d8ded140a 0x37b633f8669116e 0x1bac06c85e715a6)) (q (w 0x3e5411c4ad381d2 0x25bc58b83650b72 0xe7c7798afd0ffe 0x1f3c0378b210866) (w 0x346c464853b0ef6 0x3a433480d9116e 0x4d42aa80dd01da 0x179446f443395a6))) (q (q (w 0x3647e884331bda 0x1f1407486ef0dd6 0xffa219c00311c2 0x10cc46b46ef887e) (w 0x1ffe1608f668867 0x187458b8ea91dd1 0x23a43458fcb10c6 0x19cc47687130d66)) (q (w 0x3a421988b711ca 0x2b4e00188e10f8a 0x302268dc18307fd 0x130c57088371bb2) (w 0x53c0a987230e5a 0xddc4398ea11452 0x117c50284b108f6 0x14ec06e80ed01b2))))) (q (q (q (q (w 0x271457788571286 0x1a3c42f884710c2 0x30262298e809453 0x23a26ecc0e9116d) (w 0x2b4c6ec85bb1452 0x3022514c7c50866 0x1ba40ac858b0072 0x1d7c2dd81d70aae)) (q (w 0x271442b894310c6 0x3b4097868f10c2 0x1f145698a2901ba 0xe41f94a2991d2) (w 0x388c0ac858b1d16 0x75c2ab86e919e2 0x1d7c4a189c5025e 0x1a3c431885710c2))) (q (q (w 0xc3608a291202 0xfce56987c501da 0x562219c43311d9 0x1bc22f890198c2) (w 0x28a609781d70aae 0x1c4466f861d1c15 0x10cc45b88e50d66 0xfcc3e280e916b2)) (q (w 0x10ce00188e087e7 0x19843fa43f387e6 0xfce1f988d68f8b 0x130a569c32906ad) (w 0x1d3c07e4b598906 0x17ec79d40fd8e42 0x3e5422c86390c6e 0x6416a45fb95fe)))) (q (q (q (w 0x121477c474f81fa 0xfce1f988a09813 0x37661b5820b1565 0x23b26f6c50d13e1) (w 0x399c4764e0b8ad2 0x23a2733c9851286 0x1bba5d4ce671752 0x399c42b44118822)) (q (w 0x5045f846ef8d1e 0x384079872a97e3 0x2ea67df8ba89ccf 0x25aa733ce671f79) (w 0x122c2574ea18bd6 0x2dda754c6730a4a 0x2cbc6834b77827e 0xda47a34b2f82aa))) (q (q (w 0x3a443881549dd3 0x21c6160813503ba 0x215c58b89431bd5 0x1a426f5c69110c6) (w 0x122c3334ea39d46 0x94c12a83709de7 0x3cee7208fd29df3 0x31523cdc79b07b1)) (q (w 0x31565a983010c82 0x31527b3cfb30bb1 0x12ba673cce70c8a 0x4d46734faf8cba) (w 0x2b4a7d9c21119cf 0x122c6cc899f0faa 0x2b4e339852d13c2 0x3efe108839d19cd)))))) (q (q (q (q (q (w 0x366c4b3899f1559 0x38bc2ca81e5087e 0xefc2ee4d9b8aea 0x2a727e8c61f0442) (w 0x12dc32b847b1c0e 0x3b14683836101b2 0x1ce458b81350ce6 0x2a7642b894310c6)) (q (w 0x3bfc51c83610ca1 0x1652703c13510ae 0x32c0904eff88ce 0x1c9e3938d489fa7) (w 0x3b6a6e2c65d1b89 0x19cc42e4edb8ca6 0x169c6e2485d8a5a 0x14b43398cf30dc6))) (q (q (w 0x371c2ba834299e7 0x1b8c6798eda9b8b 0x55a679c52d0ce6 0x15d47cd4edb81b2) (w 0x250c2a584c69f37 0x381e09a88571c0e 0x3dee2c38e231ef5 0x115c7eac50d0b19)) (q (w 0x25bc40c8a3c9faf 0x231a40cc36d027e 0x74c45b496f83a6 0x5540738c1e947b) (w 0x257a7ecc13516c2 0x155440c495f83ba 0x11ec7d283e89fb7 0x2a1a7d2c9db0122)))) (q (q (q (w 0x3cc3964a878582 0x3024160884917e2 0x215c4a18863162e 0xccc7eecb050d26) (w 0x27142c384fd0b16 0x3f7e46b869310c2 0x212409a8f8b01f9 0x120c26180fb1812)) (q (w 0xccc00186c11c62 0x215c4a188630f0a 0x38a407e40fb8d26 0xb545f881f10452) (w 0x2c5c60482c11092 0x215c4a188630e72 0xccc00180fb0d26 0x3a2c2c38fdf11ae))) (q (q (w 0x21844e2858b08a6 0x3f6445040fb8d26 0x377c46f84fd1b1a 0x218c3af86c101f6) (w 0x114c65a8e8b0b0e 0x1a4c43089c50b16 0x8a66ef88d681f7 0x3ee464855701f5)) (q (w 0x1a4c43089c51b71 0x3ee07d84f71bbf 0x1abc7678f5b0f1d 0x120c3d88dfd0c76) (w 0x64c2c1845f1fba 0x21844e28a2b031a 0x1cb439581ef1092 0x250c60487230f92))))) (q (q (q (q (w 0x1ce416a81f110ae 0x218c58b82c117e2 0x29dc385418d8d26 0x18e430482850c32) (w 0x154c2bf883d0c62 0x3840c6872b0a96 0x2fc4424885f108e 0xb0416a81f1162e)) (q (w 0x63634988630e72 0x75c2bfcc0901f9 0x2fc40f8818d0aae 0xc160884905aa) (w 0x218c39c8b170666 0x17d434988571286 0x74c114418d92fe 0x28f20c6c8ed031a))) (q (q (w 0x232407d818d0a76 0x6360e98dde81f7 0x14ec27b8a3d1bbd 0x3ec33986b30dc6) (w 0x1abe7d786e281f7 0x30a207dc0fb11d9 0x3f6c07d47b18d46 0xfa47d1800c81f7)) (q (w 0x4147d28ec31d52 0x20f646f83870122 0x25fe78e863d19b1 0x1cba357c6730d5d) (w 0x3cc3ff4a778422 0x3ec4724c2981c2 0x1b843d88bb081f7 0x217c4238857130a)))) (q (q (q (w 0x3cc109872c8f63 0x7bc7bc823101c2 0x18dc20383f71066 0x1e143058bb11cf2) (w 0x215c4c288630e72 0x84e346885f108e 0x3a92203c5691031 0x116c7ea4bb18c16)) (q (w 0x1476747851c99b3 0x27c26efc06319c1 0x14342c14dfd8562 0x18c5c8450d88b6) (w 0xb7e03182de9723 0x56406d80590e59 0xfdc5c88ce11846 0x1d7c45081dd19b2))) (q (q (w 0x1a4c43089c510c6 0x38a61f988e699c3 0x2232747cfa307d1 0x32d4232883d907a) (w 0x161c2c584f7089a 0x21844e288571286 0x19c1bf4f1d8d26 0x3e8e22f8b1f07a6)) (q (w 0x3db430c824f1065 0x1efc41b8fa3073a 0x117c73887890f1a 0x1e362ab8f1c849f) (w 0x3382419c5e107e1 0x21844e2858709fa 0x27142c584530d26 0x20de3c6869310c2)))))))) (q (q (q (q (q (q (q (w 0x211c4308aef049d 0x3382127c69310be 0x1e3441b85530a9a 0x130c41e83068f1b) (w 0x114c2328e310906 0x13dc00186c1196a 0x27142c58587089a 0x250c464878d10c2)) (q (w 0xc1e2ab869310ae 0x3a2a3c6c1110961 0x21844e283070aae 0x215441c43078d26) (w 0x103c4398f6d00ce 0x12f425b824f06ee 0x215c4a1847b0906 0xe6442f884715de))) (q (q (w 0x160c27b886b073a 0x1a4c43089c508be 0x17ca25bc11109d2 0x7b42db85b30b4a) (w 0x18e411c83770bea 0xf24159806d1746 0x17439087be89d3 0x2c7c7d1848500ce)) (q (w 0x13f412783990982 0x2bbc42b89430a1a 0x21844e2845f0b06 0x12dc45b424f8d26) (w 0xc33986eb049e 0x1a4c42b89430d82 0x15ec07d86890e36 0x38a2127c5571192)))) (q (q (q (w 0x2c841ac839d023a 0x23244508b4b0a76 0x21845778307049e 0x11a41ff424f8d26) (w 0x1e3225bc46f06b3 0xe1c0e988b70a76 0x93e127830711be 0x93c286c1d71141)) (q (w 0x64c424424f860e 0x13f45824195832a 0x39e2183c58b0b0e 0x1d3c42445f38c16) (w 0x130c23d87d48e9f 0x212241bc13f116e 0x30cc2c1483981e6 0x1de441f861908be))) (q (q (w 0x120c1ce83990432 0x131c17f803f050e 0x4fc72084c312e2 0x250c11386c11032) (w 0x218c58b8857049e 0x217c4238861138a 0x25d446f42198d26 0x19cc09f84c308f6)) (q (w 0x1de62f783f08c33 0x13dc42b89430c31 0x1a4c43089c50b0e 0x2543bc42198432) (w 0x74c10c4619870e 0x1a4c42b8943106e 0x1de666888b68433 0xf641e9801506fd))))) (q (q (q (q (w 0x1c8c24287c29033 0x3d9a038c0710e7e 0x1c225fc397097e 0x3d641e983d9002a) (w 0x3844244071873a 0x20de32d85dc8f87 0x235a10cc5570431 0x640fa47fb8ff6)) (q (w 0x3f0419d8838907b 0x22ac27e842913e2 0x30242c5836906c6 0x360c5bb82f91ef6) (w 0x250c431875f0aae 0x1a4443089c510ae 0x4d468848398316 0xfcc66c8838907f))) (q (q (w 0x1a4443089c505a6 0x120c28e48398432 0x161c74584c30852 0x155c09f8b770b16) (w 0x21844e288571286 0xc36088390d22 0x3b406e872c8a3b 0x864286851c9073)) (q (w 0x162c1e784c68a3b 0x307a1e7cfd71d7e 0x3a2c263842909fa 0x3f52435c58b0b0e) (w 0x1d44358ebf08ba 0x2bf4391873f079e 0x302203ac01101b6 0x3bdc03a80ff0aae)))) (q (q (q (w 0x1b040aa81590022 0x75c09a82270006 0x2c5c3af8943138a 0x1a4c431885710c2) (w 0x864127851d1142 0x866160874e80eb 0x199a127c5ef0e19 0x1c1c1a582cb0f76)) (q (w 0x276a1e7c6b30d06 0xfb421d83ff0f8a 0x19cc04a86191d52 0x3efc450445d870e) (w 0x1cfe62083f48a3b 0x3adc3a7c56912fd 0x244403a88f301f6 0x2b4c1ff40fb80ea))) (q (q (w 0x278441085ff1b36 0x1eee29686731b8e 0x23b43e2ce0b12fd 0x239c46f851d0f76) (w 0x1cfa07dc0fb1192 0x239c46f860b073a 0x1d407d8eb71192 0x147608a8d2e81f7)) (q (w 0x159464a863b0dc1 0x261451582130c6e 0x1a3442f884710ae 0x1d447242138c16) (w 0x208673d8eb68e7f 0x211c3d88d710c6d 0x22823d8c60b10be 0x3c5c3d847bb8f76)))))) (q (q (q (q (q (w 0x28ac16e82d70c86 0x1a3443188570e72 0x1ec4349486b8c16 0x70420281968f63) (w 0x130426186ad1f0a 0x7347a986e11986 0x11342ca859f0a96 0x26144238e790c62)) (q (w 0x217c3b089431456 0x182c349886310ae 0x21ac11487b10562 0x17d43dd819791da) (w 0x19cc35786df0666 0x36f423d865d070e 0x1ec62968cdd01b2 0xacc0258e091119))) (q (q (w 0x37a410983e9054e 0x3446b88b700fe 0x22847618d8d0f1a 0x1d436087b11d6e) (w 0x36f424683871d52 0x3bfc1ff42138a5a 0x17fc1c38ea91b8a 0x36f432e86730dbe)) (q (w 0xccc2fa81970a5a 0xe1c33986af0dbe 0x3646de847b0cba 0x2614410852d19ba) (w 0x84c34988571286 0x3ec464873f00ea 0xccc54e40fb91ce 0x2394296867313c2)))) (q (q (q (w 0x2f6c729419780ea 0x4a624281288427 0x23b2357c1e71e59 0x17bc22e47b18f76) (w 0x28e417d85c89043 0x3adc3d842fb9456 0x1f1446f47b180ea 0x208439f87b10dd6)) (q (w 0x198412747b181f6 0x1ec445047c59b7a 0x1a4470388ec8f63 0x1f7c03a8eb71043) (w 0x1a4442b8943073a 0x65c1c388de8fbf 0x1d475b88ed0d22 0x20820cbc7df1dd6))) (q (q (w 0x7f43e288df073a 0x14b403a8eb711ae 0x3ec3d881970e7e 0x237c0fe87c48fbf) (w 0x65c3ef874f11ae 0x3ec3d8873f0a5a 0x65e03283d681f7 0x56207dc0fb11cd)) (q (w 0x1f1609787b1839e 0x38923efc2b31ee9 0x208633086570bd2 0x3f2435cc4710ad) (w 0x16b417a49718186 0xf3e33983ce92eb 0x2ea40a58c1d0f75 0x1d607d807507e6))))) (q (q (q (q (w 0x2a4c1e685ad0dcd 0xe4c00683ff1fa2 0x1994246848b071a 0x267c65686570cba) (w 0x169433986c1022e 0x1f121e6c2d30a5a 0x1bc34988630ebe 0x1d41e688c91142)) (q (w 0x1de23ddc0fb0e7e 0xf3434487bb0626 0xf3607d873f00ea 0x237a3bcc3930b6d) (w 0x8143bc43cd879a 0x1d603a873e8ef3 0x236c70f83cf0ddd 0xf3403a85e30b4a))) (q (q (w 0xee41f343cd81f6 0x3aa4085800d1bd2 0x81439f852d19ba 0x3df41c385e100ea) (w 0x1e5a03ac0fb079a 0x15cc26840fb8e96 0xf3e2448a58879b 0x3d72377c7151ad1)) (q (w 0x2914346473f8116 0x1f1624484d08f77 0x276e26d812302ad 0x174a522c64f09a1) (w 0x71c0aa4a598bbe 0x291c2574a9d837e 0x293e52784a095a7 0x16225d1c0f102a9)))) (q (q (q (w 0x82c7994ba98ab6 0x3e5c28180fc97b7 0xc8a281cafd15fe 0x1ffc16a4c1d82f6) (w 0x30ce1608b170e72 0x12ba620c38719a9 0xc0228ec4b10a3a 0x3740768bdb156e)) (q (w 0x2ae42e94c478582 0x26bc3674ab98baa 0xcfc07b851505ae 0x1d7450f8e968d9f) (w 0x3dc5098bb4935f 0x192432a8a909427 0x2f4e3898bd2976b 0x344194819f030d))) (q (q (w 0x11da656cd1f192b 0x14846de83fb07fa 0x1a044714ce18916 0xb940b84d1199da) (w 0xca42da819d06ae 0xf8c1f286e31d0e 0x134c324865507ba 0x123c5178cad09aa)) (q (w 0x16640f285950d6a 0x238a172c8e30a42 0x7ac2cc43578006 0x13521eec59508e6) (w 0x67c3718cad0c92 0xd5c2478a2f07ba 0xc2cc86b505ca 0x2c1e242e58a42))))))) (q (q (q (q (q (q (w 0xca464a818709a6 0xd5e6b183c4830f 0x61c37186491e09 0xfec1fe8da8830f) (w 0xb9429085990b2a 0x19246288dc087bb 0x123c517819f0dc6 0x148435a81830b32)) (q (w 0x22f40758d0c87cb 0x3702453c003114e 0x61e0c38687195a 0x79c453848f145e) (w 0xff417283dd08ee 0x7342ca86b507f6 0x61a1eec5210b32 0x14842cc86b507fa))) (q (q (w 0x61e1f28a2f091e 0x7aa1f2c00311c6 0x135432486e3033e 0x242c2478a2f195a) (w 0x1ad41f284731a22 0xc29085950b32 0xb9423b419f87ba 0xfec1fe819f03d2)) (q (w 0x67e29085950b32 0xfec1fe8da9030d 0x61e29085990b2a 0x23840f5c07511c5) (w 0x61e0cf818705cb 0x34ec27a83290339 0x238429086b50916 0x1ad40c389eb0dc6)))) (q (q (q (w 0x61e0cf85210b32 0x67c2398ce111c1 0x61e2908595030e 0x2bbc0ac8c5f07b1) (w 0x67643188610ebe 0xfdc092812b0e59 0xca60ea888c833f 0x13421eec0691c09)) (q (w 0x2e4a1f2c571075e 0x266a453c3970c12 0x19842ee436f86de 0x38ea485c68709a2) (w 0x10ec1ff49eb8d0a 0x216e159885a9727 0x26623b1c5710ec5 0x15b40c349998c92))) (q (q (w 0x29163248a4498a3 0x2cd21e6c6850799 0x27e436f4b358ca6 0x1bda4fccb351332) (w 0x11d259ac5590c22 0x542524475887e 0x206c3af80ef02b6 0x21c264ac811136e)) (q (w 0xeec6eb4cad867e 0xcfc6d94ce18c36 0x56400881549a23 0x237c65a88e49a3f) (w 0x1a142b98f6a9ae3 0x1b9c359871a9b37 0x169452c4da98dca 0x14ac2574a598cfe))))) (q (q (q (q (w 0x19dc6d9c3ff148e 0x313619e8c4c9b8b 0x128401a801510d9 0xd60aa815b094a) (w 0x371e32c866509a1 0x13a26ebc00511c5 0x20d42fe44e988c6 0x15544bf45fd8f22)) (q (w 0x381e2ef85b4906b 0x382635486a71dc1 0x18c2525c39d1495 0x2f0c2634e0b96be) (w 0x365a51cc9431472 0x15e45ec4bc383ae 0x20ac44389609b2f 0x84476787ab162e))) (q (q (w 0x389628f8a4692c3 0x27aa5bdc40916f5 0xe3430349eb8ae6 0x38c62ff85b69c53) (w 0x34f26c3c5331b0d 0x38b41884d3d8a7a 0x3947b24e2d82de 0x85c1d085c89cf3)) (q (w 0x3a1e24084a09cf7 0x152c6464e9781ca 0x160c0df8548991b 0x3bae64f84a09d6f) (w 0x160a77fc36d1405 0x2e646134f058ab6 0xad25ccc0d902a6 0xd9461e40fb81f6)))) (q (q (q (w 0xde42fb89369e2f 0x3c760a384da926f 0x3cb664c84f71b7d 0x323e2e28c8f0b85) (w 0x21644db89571569 0x237467d4ab58d1e 0x3cce29784b091bb 0x2d527a9c5730e75)) (q (w 0x177c57585d51ac2 0x3baa7aec67f0cd6 0x2e3251dc0eb1476 0x3bd25c6c515193e) (w 0x14bc5f24c9f80de 0x1a346ad886297cb 0x3bd634084d09dd7 0x319a7b2c4ff0d99))) (q (q (w 0x17dc3644c6797aa 0x3dae0788c229ecf 0x330a49bc511126d 0x3bc395499d933a) (w 0xa7c3134f6d81be 0x2d0a7bac5d90ba6 0x2d0e3d58b171056 0x12ba7bdc06f1db1)) (q (w 0x15cc77a4f858cf6 0x3e8e2f28c709deb 0x3e96336852f095d 0x2a427d1c67f1f45) (w 0x141c5be4faf8bda 0x4d45254fd588fa 0x18fc5b94fd983ae 0x3f762a685829fb7)))))) (q (q (q (q (q (w 0x155c2c14fdf88be 0x3f8e2b88d629fc3 0x13127f2c56d1ac5 0x1ae477944c58c7a) (w 0x127c5538ee69de7 0x1c4c0c34fe788fa 0x297e52f8a90830f 0x841f54fe987ce)) (q (w 0x16bc13b8415040e 0x120c0bc4feb9522 0x3fbe08a84b49fdb 0x379a391c0dd0e45) (w 0x1664717859f0ade 0x237449f4de78e2a 0x19142e748dd88fa 0xb6e3ce82db0c7e))) (q (q (w 0x72650689570391 0x284a2e7c63b0d99 0x3afc261479d867e 0x284e07e8afd026a) (w 0x12cc2588d7312ed 0x19fc72749778ce6 0x393e32b8a849ae7 0x8e27f8c3990f29)) (q (w 0x142c2c64239965a 0x24027f9c457165b 0x844399490180de 0x1c9a7fbc1351feb) (w 0xe1c69747278582 0x2fc22080b49a5f 0x34be6978a528883 0x3156108839d18a9)))) (q (q (q (w 0x1cda7fcc13f1495 0x56239bc553089e 0x3fee02d82171536 0x15c46d9c56d1b65) (w 0x2e4a7fec6770912 0x16642ce851f0a56 0x139c2218a469fff 0x1a1c2448c8109ae)) (q (w 0x174c22484d08887 0x112426950018d0e 0x1bc6244449888a 0x400e037819c9893) (w 0x2c42376c6ed18e1 0x31e2588c6870776 0x4c460c4c798cf6 0xd844bc500580b6))) (q (q (w 0x32c06881aca00f 0x6262768188a013 0x123463c500b836a 0x40360df84c698f3) (w 0xfaa807c33717b5 0x1b421f5c3b900f6 0x6d21a0c3410bf2 0x2a7a528c1af14a2)) (q (w 0x100c1bf49fd93fa 0x1e4e2288792a023 0x381a809c56d1b81 0x3fba703c66b0b4a) (w 0x4447994fef8712 0x405629785969e67 0x19ec246810b0965 0x22c41983c6a02f))))) (q (q (q (q (w 0x8c4334833800e 0x3ccc66481750966 0x135a799c1e50a5e 0xff42a250198286) (w 0x17ac6ce501b87f2 0x407621e84789b3b 0x131a80fc0cb1b69 0x4d44a18eed16e2)) (q (w 0x35761c68d5c96e3 0x14ce1fd85331a4d 0x5b2693ca1116d9 0xa940555021821a) (w 0x35bc5a18dd0854b 0x1c0904d6f8422 0x2c5c41488d48243 0xebc1da8c7e9ba3))) (q (q (w 0x15cc6b08a450c96 0x3bd2811c6810e2a 0x172e32e8d810b96 0x172277ac06d1dad) (w 0x176a3ebcb210fae 0x31822edc47d0a0e 0x1bf60f086fd08ca 0x2b82630c2c717b5)) (q (w 0x374444043d587aa 0x18e26e8c6f3110e 0x7642c650258562 0x13542778666a04f) (w 0x199a065c0cb019e 0x12d4275844301a6 0x19dc24480cb0966 0x1632065c5a50d0e)))) (q (q (q (w 0x2406540d38eb2 0x13be2ae8cb48887 0x40a664e8da70789 0xa92815c7bb158d) (w 0x16c57e42a58896 0x74c2a4502d80ca 0xbfc3b98748a05f 0x2f6c18050318602)) (q (w 0x2502819c6450902 0x40d621f843b12ce 0x1f126bacd691ae9 0x10ec29f90378d02) (w 0x21aa81cc41307fa 0xdb4096868f1af2 0x32463a98c9090d7 0x199a137c26f0019))) (q (q (w 0xe5c2e1466781aa 0x11ec32084d12077 0x178414f85d8a07b 0x189c34383b50b4a) (w 0x1fc1f446238c46 0x2f4e2b98bd2a07f 0xf4a435c55d10d5 0xeb41eb44318862)) (q (w 0xf6c01c83aca083 0x113c2c143ad87a6 0x178c75d50438ab2 0xdb46d74ebb8b4a) (w 0x3bc436849ea08b 0x2a262a88a88a08f 0x2a02696c3c11a59 0x135c26a83970a96))))))))) (q (q (q (q (q (q (q (q (w 0x41262a889f09503 0x350a08dc11b12e5 0xffa4b9cd6514e2 0x2c0904a718a56) (w 0x12bc06684f48243 0xf6480883d6819b 0x309e33b8c26a097 0x31fa826c06b0f35)) (q (w 0x19b4257504f8d72 0x37bc1518a82a0a3 0x28026f7c6b30e12 0x414e2448d0b12e6) (w 0x326a82ac1e70b2d 0x2bf457f9057889e 0x14ca092c1250256 0x4ae0f28009021a))) (q (q (w 0x387e2d285e31c3d 0x1076014841d0729 0x9042ec83e11c0d 0x19fc2d285eb047e) (w 0x1c8e076872287c3 0xa56192826d0529 0x13445d08491028d 0x1092192c6850ae6)) (q (w 0x9ec17a427584ea 0x416633c82010b62 0x264e4c98aaf0019 0x2b2a61bc06f186d) (w 0xe447184acb891e 0x38c633c820507fe 0x1b9a82dc6bb15e1 0x3bcc1ff505d8a6e)))) (q (q (q (w 0x4640064ef38c36 0x3dc4e84107820e 0x291c2d741818302 0x417e23e879c93a3) (w 0x381a4e8c67713a1 0x169452389d11ad6 0x95c35f4d6b8bbe 0x13fc206506196aa)) (q (w 0x20cc103506388fe 0x31ee18b8c7a9067 0x2a2e17686791515 0x340a832c6450635) (w 0x1a147a94d038cee 0x162c27d8e8c9ea7 0xc02746ce8b0b0e 0x37ba3a4c2ff0e92))) (q (q (w 0x419e29a86710e26 0x1c3a823d0470949 0x3546351863b1aa2 0x8f27ddc5e31f75) (w 0x15bc0c350698d02 0x2d160f18b44830f 0x21723fac6710fe9 0x1c5c679485d8e2e)) (q (w 0x1de633c877899e7 0x40627f2c48f1fc9 0x122465850198922 0x40d62bc90349963) (w 0x14ca82ec67320b9 0xeec80045338012 0x40e621e9038a003 0x60232dc65b20b5))))) (q (q (q (q (w 0x16947ae4181867e 0x34f63598d3c9ebb 0x349239bc3990e6d 0x4d479d4d258cea) (w 0x147633b851c9e77 0xa727fdc1311ff5 0x89c2744e4b9c96 0x2dc14b80aa89d3)) (q (w 0x2e5c13740ab817e 0x1e544cd878e84df 0x294413981b4972f 0x3dc6834027804e) (w 0x294676487e284e7 0xcf478a8267153d 0x21644ab88630e72 0x2e9e1298ba684cf))) (q (q (w 0x1b32764c55d2089 0x130a822c6a709be 0x26a4440814d14ea 0x5362aa860b0dc2) (w 0x56c0ac81311169 0x115c7a249a9a05a 0x14d41a981b494eb 0x375e6eb88e09e8b)) (q (w 0x3044118505b91d2 0x320c31485829823 0x263619f898ca0d7 0x41b62f0838b0b69) (w 0xc6618c831705fd 0x1a1c2d285e11385 0x12c420f8a909387 0x15cc6b1506f8b4a)))) (q (q (q (w 0x4246c750718d0a 0x41ce1848daa9b1f 0x41d603180ef02ad 0x41de001807511fd) (w 0x165a83cc5fd0c61 0xf12235c46b0ae2 0x16546c084d108da 0x11b632e865307f2)) (q (w 0x3d9a217c42f1edd 0x10ac64144098812 0xa3c2e44f67885a 0xc2c34d4f6f850e) (w 0x41ee81a859c8d37 0x1c5483ec68119d9 0xd5e1ab8a44a0ff 0x3152840c41f19a9))) (q (q (w 0x22c8105083827e 0x42161748f7ca043 0x421e33e871519d9 0xc0a6e8c60b1ba1) (w 0x35a2844c77f0f4a 0x28ac4a4508b932e 0x25264318857162e 0x3192846c2110d22)) (q (w 0x147c6de508f9b0e 0x17044e950918916 0x1f8e2df87e293a7 0x2d4609a821116a1) (w 0xfe4849c0071efd 0x42562d28f7518e2 0x1cf284bc3c318e1 0x426611a82310566)))))) (q (q (q (q (q (w 0x84409f855715d1 0x15546b74ae98582 0x12fc74f4d6f826a 0x1c62560cec11582) (w 0x2a405d4e9f8cfa 0x2a7c73389e28153 0x3df41c38feaa137 0xc1a7f5c6770b4a)) (q (w 0x3fc57e872d1d7e 0x122c28f899e9d7f 0x31763258c5c933f 0x202a707c64f1c1d) (w 0x1294250847f0902 0x370e0a28dc2a13b 0x2eba4b6c36d12d9 0x306284fc1430922))) (q (q (w 0x14ec61c50a1825a 0x42961d983eea147 0x56a495c06f1255 0x2cb26efc1551bbe) (w 0x15341fb8b2d960a 0x409a79bcf370aa6 0x370c510502788ca 0x429e1e28b3a9443)) (q (w 0x29ac766804f0019 0x8342e250a982e6 0xe6461650ab8c1e 0x250c57182fe985b) (w 0x193c1ab4ae39296 0x90420a85b286af 0x9061c18a0b07ce 0x299e1db809114cd)))) (q (q (q (w 0x3542798d050789 0x6be4b481af07fa 0x6b4682832705a1 0xff427684eb078a) (w 0x1a0426881af0a7e 0x123c29f8968835f 0x26cc5ef41af835e 0xc9e62a86430c8a)) (q (w 0x3fa413b84151065 0x13ce7038cd51522 0x20ce408863d152d 0x2702278c4f10ccd) (w 0x1b32333c54d0906 0x26ce3528ac718f6 0x3c2c31884510f11 0x136c2e8870e952f))) (q (q (w 0x3156359871c8ba3 0x2f5c1fb89a915fd 0x42b6227858a9353 0x2f5453a90571351) (w 0x29d63388dee9353 0xa1614082850b91 0x394a857cd1f1f81 0x42ba5bac68b16ea)) (q (w 0x75c374812f0252 0x75c4d44e538aae 0x42be3048be09353 0x19041808c5f0b8d) (w 0x1a52858c64508f6 0x4092859c015003a 0x17847f550258bf2 0xa0c13085fc9fd7))))) (q (q (q (q (w 0x42d603283da8bfb 0x3062771c1311dc5 0x4152035c06b03aa 0xff482741d58a5e) (w 0x41561648748a09f 0x18c431b826101f5 0x986071895481f7 0x1bc419d842d1bb5)) (q (w 0x1ce44c28d071272 0x1a3c201886310ae 0x2b3c252863d08fe 0x27142c18a1f01ee) (w 0x1e14608442d8a12 0x324a378c20b162e 0x3dc6be4c1186c6 0x28ee28a8a3a9927))) (q (q (w 0x3f8e7f28fe307fd 0x3fa2fdcafd0bf5 0x1ae438450b7985e 0xd9419150b98d06) (w 0x2fc2191c6ad058e 0x155c4805065a0ca 0x23c18850bb83ae 0x2e5a85ec16d02de)) (q (w 0x24be49786f3086a 0x1b825cbc3691cc9 0x5146964b6796ce 0xad63cb82b49a5b) (w 0x31823cbc83b11ad 0x3424006483b8592 0x413a630c67b202e 0x141c2504e658aee)))) (q (q (q (w 0x430620388faa17f 0xb040748fb11319 0x2be2861c12d1f63 0x19144e450c58c9a) (w 0x3c45d18f8f0eae 0x2e8e0f68ec69393 0x185c10a8d170f0d 0x1e1a763c36b0512)) (q (w 0xa2430b821517de 0x60c4ea461786d6 0x341a0c1c6b90aee 0x1aa45b94bef866e) (w 0x1ea449850c7866e 0xa1c7e650c99ab2 0x432e18082ff0632 0x1c7a41bc8370e1d))) (q (q (w 0x1204205801d0066 0x42fc55a84a5001a 0x364080810d13fe 0x1a3c42c89b70a0e) (w 0xed481f800ca19b 0xa1c7e1503f9396 0x3f0e16089790602 0x1d0e810874302d9)) (q (w 0x48c810c36d12f1 0x1a142bb8dc0a19f 0x434e55187a6a1a3 0xa3608b852b0519) (w 0x10847318dc30019 0x100c0988efa8843 0x56c240847f002a 0x345459c81550b1a))))))) (q (q (q (q (q (q (w 0x77428480eb0fd6 0x21644db88630ebe 0x100e3478861138a 0x1fae33d8d0f06bd) (w 0x263419f850f1fb5 0xe47298e809673 0x1ba42c58e8b0852 0x215c4a1855719ee)) (q (w 0x347c0ac8861138a 0x10a60eb88630ebe 0x27ee34789fb1671 0x2c0a3ddc7bb1e29) (w 0x144824b0381e2 0x17d4700490f921e 0x26142ae906a9673 0x2b1c43089c510ae))) (q (q (w 0x141c345885912ae 0x343e80581ac958f 0x3456283850f1175 0x24226e1c01f0019) (w 0x38a42d84e01a0ee 0x177c2d2866b1c0e 0x24ca729c2071c53 0x24ce49a85b104f6)) (q (w 0x321c1118dcf2129 0x19fc55c8f5d16aa 0x1c542ef85a50cd6 0x41bc66a49359ad2) (w 0x19ac7be838705d2 0x2bb26e7cb6d0bbe 0x181c1ca85b1040a 0x8841e183f91522)))) (q (q (q (w 0x2ae42ea85d304a6 0x2a9c2524e638b4a 0x117c6598872954f 0x177c2d280970c12) (w 0x17341c99080812f 0x17362ef85a51e96 0x32ce16b80dd1d65 0x1ae4740c4931a09)) (q (w 0x3c563038aec9df7 0x220c53d8847012d 0x1c5c62840979102 0x3f6e1c883fe9e97) (w 0xfce1f98717120d 0x2c4a805c003120d 0x105c23a4b138ebe 0x11d66c7800c882f))) (q (q (w 0x11c42cf506b9a42 0x135c0b18c74a0df 0x2be41da866109a2 0x19843764c758cfe) (w 0xeec2b88b1109a6 0x2b168628ac4a0ef 0x2bfa840c2ab13e1 0x3740a7902d0e6e)) (q (w 0x43163968f368e6f 0x1e6a86ac53b1401 0x2a040918901191a 0x2a0622f890180de) (w 0x3422646c12f2175 0x1146b650bb9412 0x16945758fa3053e 0xa7e84981b0808b))))) (q (q (q (q (w 0x94c12b861f15e5 0x31c41fc843695e7 0x10de2d28b550c4e 0x31c6334871715ad) (w 0x26a26b6c7191ad1 0x19bc83949a9938a 0x41ce3ae89d69f47 0x424e166810b05e9)) (q (w 0x3b0c258811f061d 0x52c1878b6ca1af 0x2d662a68b58a1b3 0x288a675c66d19d5) (w 0x223286dc0330b4a 0x1eb423489c51f6a 0x82411f830107de 0xffc1d8861b0bae))) (q (q (w 0x8fe27b85270a72 0x113425980d91e25 0xee404083ef1042 0x8fe09a823f20d6) (w 0x3a419f9073107d 0xec645b8b4b0a1e 0x36ac1d8823f1e49 0x23ac6f888e10cda)) (q (w 0x25ac7d188d70582 0x284a410c8ed0bce 0x142c259847b0636 0x271471180d909ee) (w 0x37c4470866d157a 0x25ac47583b10316 0xc6e46b80ed01ba 0x82414390db0eed)))) (q (q (q (w 0xc6c3d68ec50602 0x237c41080dd01da 0x19b46d583b1047e 0x235c1608df111c2) (w 0x16ec4b58fa311d6 0x4d425d85e7044e 0xe7c263423f91da 0x10441f741418282)) (q (w 0x87c18dc3ed0bae 0xec683583b90102 0x34122ebc9cd16d9 0x175a35bc6b7059e) (w 0x322ebc2270d12 0x402c47e4821828a 0x2ae45aa80449427 0x2d562ef85a50cfe))) (q (q (w 0x36ae17f883b0605 0x388e12986271571 0x1a6a789c36d11d9 0x1bbc472469b8cde) (w 0x1bbc4764f139e26 0x20864108c808ddf 0x22dc44f8f730b31 0x81c01580269e4b)) (q (w 0x1b3c70388b7113e 0x3c542fa841b083e 0x125c49a825315da 0x19ac16082d30d82) (w 0x384a49ac5df0b4a 0x3d7455c82090c12 0x23842e68e5304a6 0x177c6b088ed126a)))))) (q (q (q (q (q (w 0x3c4c33f866b0b4a 0x23942eb82d30d82 0x1a9437749359142 0x228469388e5126a) (w 0x1fac46b46efa116 0x35ec57984368fd7 0x1694334867f1b5a 0x101c47144378bbe)) (q (w 0x337c2eb8437126b 0x8f4475896b0dde 0x35a44d8867f0bbe 0x74c76444378d12) (w 0x24d46d688df08be 0x18244d88437116e 0x175c3448cdf1ad2 0x1bac6b644378dde))) (q (q (w 0x1bbc21b86c10af6 0x179411e84f295db 0x13ce2d2866b0cfe 0xb54579c33d201d) (w 0x39407c877d2132 0x1df623e82c1142a 0x3ce422d84532101 0x16c42fa86310c66)) (q (w 0x1e144db877d03da 0x1fbc42387f30e72 0x11f424f8a1f10ee 0xffc26e825b0a0e) (w 0x13cc1bb83831e2a 0x169466f8e450c12 0x1b0446488e10cd6 0x238c57688ed0dde)))) (q (q (q (w 0x8f446b85d70792 0x1df621b867f0bca 0x1df4722838709e5 0x23b421b86c10bae) (w 0x391447644f395da 0x2c12a82d08efb 0x340c84b823d1ca6 0x122c2d285df0b9a)) (q (w 0x1b0433f83ff0d72 0x2bb4279877d11da 0x1df61c685d7086e 0xf4c2c182c1097d) (w 0x2c5c59f88111422 0x26dc2d285df16da 0x11f424f87f30fde 0xddc3be88e10a0e))) (q (q (w 0x237c22f84370cfe 0x1df647186ef09e6 0x425c11e86030ff9 0x391466a8e071522) (w 0x19fc33585a50bbe 0x1b042eb84f30efa 0x13ce57688ed086e 0x2b1463a80911a61)) (q (w 0x1bbc2bd85d70bca 0x16340e680268efb 0x2a8c4e28507116e 0x210c425802b11c2) (w 0x107c31882070a3a 0x2a4430485f50c06 0x177c66f8cd51c0e 0x2844185866b0b4a))))) (q (q (q (q (w 0x1bbc22f84370d82 0x175c279877d11be 0x584499402796da 0x14fc78a90d109da) (w 0x5840d7402b8832 0xffc68d800721a2 0x6be20e830b072a 0x107641081431901)) (q (w 0x60445b802b035d 0xf24360857b11c2 0x1734335830b1422 0x1bec20e8391005a) (w 0x337c6b48e450e02 0x175c5b685a50bbe 0x23b437784370d82 0x9e01384f315da))) (q (q (w 0x3274781846f07fd 0xed463a86611282 0x237c2f28ac515f2 0x2bb447684f3004e) (w 0x9e377857b0bae 0xae77983fb1ad5 0x1bfa013c0271141 0x2eaa016c61d1f42)) (q (w 0x88457841af9716 0xe4629e89688617 0x36b221bc7111bdd 0xb34740446f9f46) (w 0x187c1ff800d0d6a 0x1ac45aa87f51bfe 0x25ac7d185a519be 0x1c5c2378a130bca)))) (q (q (q (w 0x9a279c66f1a96 0x23ac47188e10bb6 0x296229fc8d709e6 0x1752022c5e5008a) (w 0x31da2ebc6091de2 0xb1c77046039bd2 0x238c5c088e08d63 0x235c27988eb11da)) (q (w 0x19bc6a5853f071e 0xe3e46b846f11ae 0x123433085e51325 0xee45c583ec88df) (w 0x179433084a708de 0x27dc25a446f8cfe 0x11bc33783b9070e 0x352c3888dce8773))) (q (q (w 0xee47d180450cde 0xc6a022c8d7071e 0x435a18dc043009a 0x10442e943898712) (w 0x12cc25886610916 0x19fc337869d210a 0xe2473e8d9d0bca 0x1a741c78045202e)) (q (w 0x3e8c337867f0bca 0x47c4ae404591ae 0xc2a1c4d017001a 0xc2e583834f0692) (w 0x34142d886d30e31 0x12cc17182e90dfe 0x19fc337869d15ae 0x12ac4ba42e38b4a)))))))) (q (q (q (q (q (q (q (w 0xba4703438f8cca 0xe3c37342e98962 0x3bcc12c87190696 0xba4255838d20b2) (w 0x884171865d0cca 0x2b5c2d28a5915d6 0x19bc33f85df0d3a 0x291c17442218712)) (q (w 0x8841df848b16da 0xb8c2ea42e98712 0x14417485a50bbe 0x88633f83890442) (w 0x223444782b30471 0x1f6c47181351192 0x358449a88ec8473 0x16942ef89931ace))) (q (q (w 0x235c3378221202e 0x341412b8c588443 0x340d882cd1572 0xb8e2ef85a50cfe) (w 0x254c0f683290471 0x9c15d8e290146 0x19fc2ef85a51716 0x2c5c44389a08473)) (q (w 0xafc471812d0602 0x3d74104823920b2 0x291c58882e31fa2 0x173454884a7095a) (w 0x164447685a50bbe 0x9c33f87150b1e 0x14ac28f866f1f46 0x35a429688eb0a5e)))) (q (q (q (w 0x340a15dc8e50473 0x33542d884a705c2 0x19bc33f86d50dae 0x2742171c5df0b4a) (w 0xb4779848b083e 0xb62d2820105c2 0x237c037845f12c5 0x19fc0168e0706ee)) (q (w 0x337c2ef84f70cde 0x406c15d80271696 0x35a417182390e32 0x8845b68fa31192) (w 0x291a016c8d7008a 0x35a454887191c8a 0xbd215dc5a50bbe 0x1c144b3865f150a))) (q (q (w 0x149c29c82ba85c7 0x88411c802d0a76 0xb602288d70cde 0xffa110c1e720dd) (w 0x79c11089e70ec6 0x169414f8e628473 0x23942ed88e0853f 0x238c016802711d6)) (q (w 0xba621988e28577 0x430215dc02d0576 0xaec6b088ed005a 0xd2e2ef88d70cde) (w 0x125470382e11a09 0x2514005906106ee 0xa7c1cb81b107f6 0x11f42d290951cc6))))) (q (q (q (q (w 0x31c46b0867f0d3a 0x177c464806f0576 0x19bc7d18045005a 0x238c1a5802711ae) (w 0x134a14fc04511be 0x2b6437f42bb8dda 0x3f6c70342e1899a 0x4344640834b840a)) (q (w 0xf0417043899c8a 0x132c38082bb0712 0x3e8c013814b0cfe 0xaee2d2866f15ae) (w 0x341452d90611571 0x3475882cd0922 0x19bc56b90130696 0x359c33f8fa320ee))) (q (q (w 0x95c55c42e18b4a 0xfec68290610d7e 0x16940068f7f059a 0xe2633f866f212a) (w 0x16c41fd8e230c0d 0x13341c482050696 0x425483b8d6705c2 0x19fc2d282bb0e32)) (q (w 0x1143378ad71f46 0xa7c46b85df005a 0x1bc04b90ae805b 0x237c47288c919be) (w 0xb438b896b11da 0x19bc01385df15ae 0xb602288d71f46 0x11630d85791505)))) (q (q (q (w 0x153427d86a712b5 0xe644a38c2c812f 0x13f467a429f8aa6 0x17e40cc42bb8a9a) (w 0x23b2170c2ff1b56 0xc5478b82590c3a 0x1c7c823434b8c12 0x8ec3fe82228713)) (q (w 0xb4c222861f15d6 0x1ad46814223805a 0xd0c4e8423b8916 0x1ada11dc2d10476) (w 0x1d740ab43b9891a 0x2fec55543bf8f5a 0x1046096855d06da 0x291a219cd5b110d))) (q (q (w 0x11be675800d0196 0xc3c7c98ebb1f76 0x16942ef8b6d2002 0x52c4da83f30912) (w 0xfce01682d3004e 0x1fd41118ea907fd 0x177c2d28f7d070e 0x8ea111ce1f16da)) (q (w 0x189c1e182570016 0x3211dc5a51eea 0x1d4412c821f0772 0xb4c33f823b0c3e) (w 0x387c2ef85a5005a 0x11ba111c2231f76 0x12248008ebb1f26 0x337c1878fbb0446)))))) (q (q (q (q (q (w 0x1c442d285df16da 0x9c0a583f3136a 0x2d1c470802d05a6 0xb42ef896b11da) (w 0x25347bd4223804e 0x1e2c5ed8ab70602 0xb4c86c423b8582 0x265212bc027005a)) (q (w 0xffa111c9b50446 0xfbc21f8c87193a 0x270c12083e1043a 0x17941da8dad184a) (w 0x3c443e424196da 0x23f411f88fa8773 0x24cc0e6812d0772 0x13d438384f70a86))) (q (q (w 0x124c27880cf059e 0xffc1bb83871df6 0x904111867f1f5e 0x1c0437d8d230dd6) (w 0x9bc2f285a50996 0xb4c6b4830f0cd6 0x9c0a58b6d005a 0xe0c7138cd4819f)) (q (w 0x52c18783e1019e 0x179401682d3004e 0x35a4111871916da 0x23844d38d68819f) (w 0x2dc2137c8e304ae 0x24fc3cc894b097e 0xec2167c2c111ba 0x31021d8c52f2122)))) (q (q (q (w 0x1ce443c86cb0bea 0xec445b898d067e 0xb4c6b9830f0582 0x1a94013814b005a) (w 0x17943368d6111da 0x9bc11180cf11d6 0x430c01640cf8482 0x88c475802703ba)) (q (w 0xddc66b86ce8483 0x14543ce84a50c7a 0x26343d08a1f01d2 0x2384013802d0582) (w 0x329a137c22311d6 0x2c4433690531c4a 0x12245888db30912 0x239413788e30cda))) (q (q (w 0x51c6a042418482 0x19fc00480072176 0x122433680270296 0x9be11188ea8013) (w 0x75c1d8c75917f9 0x9c46f845f01e2 0x9c09680cf005a 0x281c6c7426f84de)) (q (w 0xc3c75d800d0196 0x16942ef8b6d2002 0x22dc33684890012 0xb4c013814b11c2) (w 0x26120826f005a 0x24ba065cfbb08e9 0x24fc49b8989066e 0x28344db8957110e))))) (q (q (q (q (w 0x43243d38b170ac6 0x9c4708d5906da 0x358447686a5005a 0x33c46f866b0bbe) (w 0x9bc29780ca84df 0x359c5b6830f116e 0x19ac2d285df11ca 0x9c0a5800911d6)) (q (w 0x904111802d05a6 0x33c46f400991c6 0x1d44222802a8197 0xb44129866b15d6) (w 0x88c0038e5304aa 0x6c4005802d05a6 0x2425d80cf0bbe 0x27ba005c67f0b4a))) (q (q (w 0x179c11f88090aaa 0x1cda015c009004e 0x5640aa8ae10a16 0xc043d6875d138a) (w 0x232c66f800b0412 0x117c67b8df10056 0x32c09a802d0582 0x2b02005c0270012)) (q (w 0xae09a82c101e2 0x341c1a5833d0e99 0x1d5c3aa8a0d130a 0x2aa43b9872302aa) (w 0x17540198b8b0e92 0xc0410482871446 0xb0433f85bb1d8a 0x4d425d80cf005a)))) (q (q (q (w 0x19ac2f380270012 0x3d7447241b18b4a 0x13144c4878b04fe 0x175455483970696) (w 0x179c2d2866b15d6 0x2af43d389570cfe 0x2bf402a8b17110e 0x56402d815501ba)) (q (w 0x6c43d6875d1a3e 0x4d4016800b04ae 0x8fe01380090196 0x219c259852f116d) (w 0x2394470866b1f76 0x55406c823f043e 0x1eb4506875d131a 0x19fc01581b10f4e))) (q (q (w 0x9c00481350582 0xb400582570bce 0x70c394400b8b4a 0x7c43ff8855090a) (w 0x250c3c58c470e4e 0x252c180820b1d8a 0x1462015c2c1026a 0x201c3f08f371fda)) (q (w 0x37457e872b0e5a 0x2cbc0f886cd0bee 0x38f4354893d1e72 0x31345f8802b066e) (w 0x255c4a5881b131a 0x1d5c3aa875f141a 0x32c005806f02b2 0x2409a82c10b76))))))) (q (q (q (q (q (w 0x3aba005c02d004e 0x412c24188730732 0x1f843df817906fe 0x17dc06e872b0e42) (w 0x3ce468381f10d9a 0xcdc71e86a9127a 0x2cfc6268bf10056 0x1d6c50689571296)) (q (w 0x1bc16087570eaa 0x252c1b18ec48363 0x13ec54788728387 0x1f84323423f853e) (w 0x120c822872b0986 0x20148258519073e 0x8da120c6cd0f7e 0xe7c1078c2b0c5e))) (q (q (w 0x17dc11f82410e42 0x1dec3e78f390d9a 0xcdc35481c310de 0x4d47bd806f0582) (w 0x6c46a480ed01ba 0x2bf41cf904a8387 0x1f3c11b8f950f7a 0x1bc0158bdb0ef6)) (q (w 0x31345348f0e8057 0x263211fc2b103de 0xaa120c0e905d6 0x35240768f7b01ba) (w 0x90411f81b10386 0x16ec160813500de 0xae0168009004e 0x2e01381d70015)))) (q (q (q (w 0x8247a380331445 0xc0419e833706d2 0x3c476082cf1f56 0x23b438a89ad11c2) (w 0x33c160867f0b76 0x9c00481350976 0x239420388c9005a 0x2c2ef85a50012)) (q (w 0x11c42cd40098056 0x9e1108b8e8017 0x88c47580090195 0xcf454a86ca8013) (w 0xb60628c7e8057 0x1c546f38cab1ee5 0x1c242e5870a8197 0x33e2b987150cfa))) (q (q (w 0x192c52280c506ad 0xfe421f8546818b 0x6c68278c7f0e0a 0x2d7a0e1c30911ad) (w 0x8863198639080a 0x3c7a111c52f1b1d 0x239c11fcd5906da 0x95e47582418012)) (q (w 0x9be33487170d2d 0xa7e1ff8de92149 0x141c23e814d14c5 0x1c697414d8d4a) (w 0x195c49d823d1f4e 0xe1c2f580090352 0x1a0459d41a9820a 0xb3e29d8d20847b))))) (q (q (q (q (w 0x149433980cd0965 0x3ffc81b40cd8d6a 0x19f42b7904e85a3 0x73c7d842eb8012) (w 0x2fac2b98c7e8613 0x3cfa1a5c64f0c96 0x17dc40c43579576 0xee63b68766873f)) (q (w 0x10cc5f043c38e56 0xfce3058ec887c3 0x10167c98a4719d5 0x2a0a1f0c60b07c1) (w 0x1a142bc8941088a 0x3846fd8eb28867 0x37dc5b98d070c7a 0x218c39c82c1067e))) (q (q (w 0x154c2c1446f90b2 0x143c237447588a6 0x143c0c6446f8d1e 0x10e61cd8438831b) (w 0x25e2249ce952139 0x2d224aceb7037a 0x44452944a7854a 0x12b66078f548957)) (q (w 0x4a4347812f0851 0x4a634788571286 0x10a6325865d0969 0x12d603280ed02ad) (w 0x235a035c12d00d5 0xebc6db44bf93b2 0x4a62ab81288997 0x235a266c3870a39)))) (w 0x47446b44f197ca 0x13ce38a869a823b 0x28cc4fb0ccd 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,8120885333),(4,2040039),(5,77379554490089513793355921),(18,66800826099900788803485832),(19,77380661308244732228640913),(21,114859316620756203868667949),(22,77380661420849021262217415),(23,108312969494662),(26,6896712539471997906047565113270292),(34,77380661434359820211380431),(36,13825794191),(41,8191322753158112985223),(53,66525352632337),(56,59489890207579233004888689873069998096),(58,139102516093015),(67,923348437818286213),(75,4612172460519565484112),(76,15089778950056423038980),(84,62871780364736985262334092),(85,62871743399174749788635270),(86,12101564052048842203144),(87,3320765255824324280364),(92,828761849185075333),(98,633902378212016725990781411528),(100,130869245464505973024653331),(101,9408960997607634895005),(102,9335052420825128517766),(103,77078208528443739909718206),(105,29319845686869884097708052),(106,12081062043),(125,111225234048561959288504336),(126,25388475337673277540712452),(127,25389360799403214108672004),(130,117111478493331),(131,99516339626118),(141,117108525670534),(142,117108525670452),(144,810733705035423879),(146,7139648368056644528211489827512324),(148,4612231007314452742169),(149,1013422626637553797),(153,10330568516987066195975),(158,139103053660317),(160,1540282755446284295),(164,14362534021),(166,38388006922706997457100825),(178,1585355590057795678),(180,8523538517),(188,1860055372158091323),(192,68725181423645),(193,631415919036265033522105000068),(195,140204712927451),(196,121508518387858),(198,563016480385064989),(200,1477220814515675153),(202,544986685759561757),(203,12101392913613734486021),(204,1711436585126035507),(206,62644859323837023775022166175402631176),(207,3320765255821773955076),(212,75263528436851446637600916),(215,74357498236005668173193351),(216,42540468503563585849271541239979344028),(217,4462669911486872350413504776413324),(225,136901614182452),(228,15385147558008749203492),(229,15827729787694776270870),(234,8302034749398522765457),(245,139102583955577),(265,103374595022295089633804310),(268,6247281764803877612504511823364102),(272,911156513711617640744901541932),(273,1099002018432000147),(276,139100904914972),(284,9445746396616157536401),(285,14124528214732862243056539596235096068),(286,1121520016971980998),(287,572025879065436185),(288,1121466134592659481),(295,1017930627264356516),(296,4575067281746162974748),(299,1135044003818283033),(304,210467337800197687965095346180),(307,1697926886896082989),(309,9445872477612233072813),(311,1139547611433074913),(313,1387155418501259293),(314,4949492319301976595413297863753896),(322,1612345296145489967),(324,170427658133519),(326,8301994212603360354457),(328,126941269622481847775969294),(329,126455716831366),(330,12819341489),(334,138551150149788),(335,70125999554378543873982599),(336,7047444454062500708488),(338,16040190086),(340,12101501001654058950673),(343,139103052759068),(346,14314894102872073764880),(349,3579078225696647258134),(359,1139527817203261573),(360,77380439947316950917095584),(365,37782326446705681499455508),(367,10330415394599735599109),(368,940928126220009526365092233220),(369,348491517859483579957110046450364102123668),(370,139102583201876),(372,16980295892),(373,1153061709051338971),(374,846777897163456660),(379,77380661434359820144066734),(380,1261055727976554521),(381,15237506057473788264511),(386,572025879065714726),(387,15054128484548450975773),(388,562979092425809942),(389,631419243840446822992326140039),(390,9187586568369598701721),(396,170428396429334),(397,70126220915305778919956615),(399,9445881522747390468275),(400,14020088496555383365692),(401,1878070867628875802),(402,9408852905718818472070),(403,3800421132488621236246),(404,9663946777),(405,851279296895164548),(407,1139538264241840292),(412,1711436584052023325),(416,1711436584051908637),(417,139104127500494),(421,633902378212016725990982738121),(422,139100905914525),(424,572025877857476637),(426,1153058409375523029),(427,38388006922706997926920272),(428,981899631423725713),(429,1661854653530554376),(431,1098996520874180756),(435,210015244501051),(439,210015244730415),(441,2080959),(442,1148554810553540792),(452,56494056013015844088317307332916723716),(455,73753219712566050313175221),(456,626463553899457148871869874316),(463,812186593374775202268605653062),(470,812187196989031197201966637124),(472,309514329408777521576945041428),(476,122112871358262059798306820),(478,999917328669024391),(479,1400633229484130312),(481,762596755828996089751233675268),(486,1148541614467727558),(487,1098996520873787525),(490,29319845655349634978226196),(494,4464296731016297611281),(496,572013784034877465),(498,9076811512392852299977),(501,70126220870269782511984775),(505,572013784035098656),(506,1612349146650951721),(507,224306412503116),(513,544988886930268185),(514,9335174017465445949646),(515,1040471),(516,1711436586065436741),(518,126035128804232467466305562),(520,69825498578969),(523,1076483470271250573),(526,1040453574142926980),(528,7933005276387426435225),(529,76170886807767536089759877),(532,138003005079700),(534,1062190941566178007024063127581),(535,1720444885033148487),(536,12101564055897871294532),(537,9445881522746920943823),(539,77078356174465470442488028),(540,1022571721710216170903888797710),(544,7637744768020833730696),(545,1040451924875976851),(547,14228119639),(548,131406069620886),(558,9335097453522061697177),(565,8302025743298712567953),(566,633901168695811224612172914893),(567,37783396411919995588902941),(570,1585320401323089999),(585,6896247073412763693256891206901766),(586,7140175739883330064585249601789985),(595,72239811696543703319511174),(597,959382182841000089),(598,13578199798119408197654),(600,120960574849172),(602,10330505473188882989061),(603,119860794826897),(604,1130537661654278292),(607,101708315557912),(610,1540298698364862486),(613,7933032307332046069895),(614,70125815064418157965148313),(617,122060220711062),(620,1013428127551529110),(624,8264952076524132671509),(625,810733705034899477),(626,126035018123768025208995866),(628,911223011752837800407041646609),(631,572023679639691296),(632,1013428127953821748),(633,9408961009154117771417),(641,2535531480880623379406947543465988),(646,10201341985),(652,4612122917624860950560),(653,2140043011473245519876),(660,9371648620262064889941),(665,8301958159064376705157),(676,544988887400448032),(703,6936816843473492692218193844944900),(721,26106183779),(729,129757942939812),(732,767561209891769560786784108550),(743,1711436584522055740),(744,42374213577181429352227435052864430230),(747,767597181855171776100193656857),(761,1720444883556851799),(765,61147063894978577734055766905736708100),(766,4575283464425022373937),(769,8560302679977648242821),(779,128462463042712374295805999),(780,959381083329470617),(785,1144045711421718729),(794,111232096363470263503101960),(808,1153061707239112815),(813,9408970008105223291046),(842,544961945942654984),(845,1153058410314768537),(847,140754200363192),(848,9408979025203170083004),(855,8302034753246343700625),(856,4612176960270029447214),(862,74357940935341591244529842),(865,1657381293090275375),(880,1720444884832018526),(882,1153060608667254972),(884,1540284404713701401),(888,1950086129596571684),(890,1720444882952626235),(892,3137895),(894,3579091711206292111377),(901,1153061708313116862),(902,1044959372659728548),(911,2804229396311381688324),(912,213856219611140),(913,1769943792292634630),(914,29319661241973535297241117),(917,222652312633348),(918,224851335888900),(919,1860056472005361702),(920,15385147558008749203476),(921,170427859386390),(922,9445881522749001294014),(924,3547445),(925,1108007568553975958),(926,21761550277852453192908804),(927,7859218300090709098629),(928,3350793),(929,60754426100887967289737362),(930,3547409),(931,126033542186047456325828627),(932,93702598165043754723098630),(933,213858904293420),(934,216057927548972),(935,69825901289545),(936,76775866388575340004229286),(937,1612345298024325127),(942,3514649),(943,3547417),(944,3547421),(947,93098061391700600899706884),(948,3252517),(949,89471283784231328468238340),(951,3350821),(952,3186983),(954,3252519),(955,30829305680793252013326340),(956,1062973771169046661),(959,10920801280799883444249),(960,3481897),(962,3547433),(963,128452426897000134244352014),(964,213861052039244),(965,217707194990636),(966,990909029164490905),(967,222105241501740),(968,224854020571180),(969,37480242601799905454923804),(970,222657145061452),(971,9408969982263881269300),(973,24181209932196912868540424),(977,1477234008990990404),(978,2548009),(980,3137847),(983,4686036005155095838768),(984,1261023840260243464),(986,1153060607593136285),(987,544951499508334612),(988,3350845),(989,572025880273846332),(990,3252549),(992,3252551),(993,544968543817670675),(994,1108007568553976006),(997,26643054691),(1001,140754200109240),(1002,1139527817807241369),(1003,272377942061635888737165819929),(1004,1878069772278399068),(1006,27381252195),(1007,1333088032106160145),(1008,27112816739),(1009,126035018164294922954752039),(1010,117277168079803543099482116),(1011,12618036865013211799571),(1013,64987621964039613358063668),(1014,4612100396326377136148),(1016,4612068869479718101021),(1018,1139538264241840329),(1019,1153060609606656157),(1020,1098995421160382485),(1021,1139521210133315608),(1023,6287762396230233434063541922578436),(1024,762589200042650530362150666244),(1025,762589200042650530363560067078),(1029,27203967239142594794635270),(1030,12101501001654193168401),(1035,2891897),(1036,99143871076905710380458054),(1038,69827377684533),(1039,140202833862860),(1041,170432825843765),(1042,38388006922701498757808169),(1043,1873554076412198953),(1044,3449191),(1045,3481959),(1049,1589839394113216572),(1050,572013784035156041),(1051,631423777755140872551546732710),(1052,1842001386330562566),(1053,229707773003489284),(1054,1315075283132653589),(1055,10330568523584135995417),(1058,207265190248496),(1059,3481969),(1060,66524480446484),(1062,1265571975679049776),(1063,1860053722890649650),(1064,9445881522749001416890),(1065,14647106647829904506884),(1069,1697917538027249681),(1070,1139547610023633044),(1074,222657480679500),(1076,544994933439070225),(1077,69827109330969),(1078,3136320334185749331972),(1080,3579060196456140087321),(1081,1477234008990973960),(1082,1121526065158439108),(1085,69827377963105),(1086,27808430103891370167156756),(1103,123705863905308),(1107,5030646718633210493919930423828551),(1114,1842018978516606982),(1130,13209264933140576059430),(1132,1612349146651058246),(1133,127006747828393),(1134,3210116313280722411545),(1152,4990005140187388196255666880643097),(1157,8781690632659889864870),(1159,1144031967324389497),(1170,12618036868861838114889),(1171,12618036870511105556559),(1172,84122438606985),(1173,240188780772654411993527296020),(1174,309514329740841444447195701270),(1176,210015244755038),(1178,1753215),(1179,14021056788617746817097),(1180,1720444882952806462),(1181,110511187443849),(1185,3383639),(1188,1697913689065439254),(1189,3383607),(1191,154485544861718),(1192,2287634973514098982932),(1194,2140029502323630850052),(1195,3416445),(1196,37782916796576829731733536),(1199,10330613578271906013204),(1200,4685968447310246879273),(1202,126033652911562739270451205),(1203,1153061708313116883),(1204,66498963579883003948712076),(1205,140204713124072),(1206,1720545490481430550),(1207,1144000075715584033),(1208,25388475337674377253666820),(1209,9187478466036428349572),(1211,9445872513348978516116),(1212,170428463489046),(1213,170430141284405),(1214,1148557009912430812),(1215,572013783833829449),(1216,31133234447846165530746900),(1217,1148539965200285846),(1218,3383679),(1219,572025878327517244),(1220,1711436586065240109),(1221,968391031363379333),(1222,11363757328498918924313),(1223,136901614051368),(1224,101715094208552),(1225,8560307180827153940614),(1226,141304224751712),(1227,141303955292256),(1228,1153060609405583580),(1229,1720444884831682607),(1230,572023680042516542),(1231,1013430326977274009),(1233,141304358969468),(1234,141303955308668),(1236,15828567476470477824025),(1237,4686022490508124356633),(1238,1153058410315186389),(1239,15827698275141298602004),(1240,141295700902008),(1241,940872817863762157630843633692),(1243,3416405),(1244,29319919527918515348176916),(1245,15637348392),(1246,15636955176),(1247,9003074081740625051817),(1248,29319919527919614859722784),(1249,127008023060646),(1250,3514721),(1251,15827743316089871400992),(1252,309514329408655926586499080214),(1253,1040449724912705683),(1254,101712878960664),(1255,1139547611433017528),(1257,7748727257969004527485739950465046),(1258,968384434159108228),(1259,15790975927630359339028),(1261,5679683822625112160228870109429768),(1262,9445881522748867313852),(1263,9408852905719019782279),(1264,9408979022453115945148),(1265,169328347742228),(1266,61151627840759842286550525659614412832),(1268,31133418946815949248544841),(1269,1148557009174143191),(1270,101715093651496),(1272,3320765255823988736044),(1273,1153058410180829368),(1274,1148557009912398008),(1275,117110136283270),(1276,77380587570808036982833302),(1277,4612231007312170688537),(1278,66524480446500),(1279,66524010545172),(1280,1121517267924459668),(1281,4685936917165052960809),(1282,1139527817807241364),(1284,121510330744989),(1285,1044947826982305928),(1286,3416373),(1287,1153060607593439420),(1288,136901614051380),(1291,7674552683927042113669),(1292,959379434061930643),(1293,945888956936517634263725096980),(1294,29319845709414273399390228),(1295,3514709),(1296,64987179224154252283945096),(1298,88521223381088),(1299,3449209),(1300,436896997510029337),(1301,3383655),(1302,1720444883154198590),(1303,1139534415481462938),(1304,31131979875570177766735876),(1305,436896998315434009),(1306,4685968442363652587568),(1307,207989644148407546186546954244),(1308,8377269068686499480202566817071126),(1309,4612231000715570683929),(1310,10469777441),(1311,12544348966810663755796),(1312,37783433305389451108917273),(1313,1108003719926767639),(1314,134705074331846),(1315,119861063303365),(1316,4543769842966944693432111093366920),(1317,31133418946813199529541654),(1318,959379434061930644),(1319,102770058275970783923052564),(1320,1032478868765046555544121868338),(1321,117112082866324),(1322,117108257235078),(1323,7416311777694326096017),(1326,12101482989454908489736),(1327,9298258019017209553092),(1328,1099005867595538637),(1329,4686035998007800537108),(1330,136905708339384),(1331,64987179291706597158600849),(1333,7416419867934143488133),(1334,138554371514557),(1335,14093884496541143916583),(1336,1013431426824708302),(1337,85770296074293),(1338,9445881522749001416924),(1339,1860056472005361705),(1340,38387896242240905932324934),(1341,3449161),(1342,1589814653826416708),(1343,3579082721602243395592),(1344,609131486839280781825302331417),(1345,9445881522749001547998),(1347,1396172515172589609),(1348,29319956358351315886194692),(1349,846777897163325574),(1350,95668719894569),(1351,3320792278522472734724),(1352,9298258019017209512132),(1353,139100905971886),(1355,7890798281476144269944053889073225),(1356,37783433305410893599178784),(1357,154484739457046),(1358,1261060126694121492),(1359,169328817643556),(1360,178676679950412),(1361,1878069769794920477),(1362,62870046267194771252543621),(1363,1481734860644581396),(1366,860291444757594268),(1367,1044959372659425413),(1368,76473634987712128386293907),(1369,170428463489062),(1370,4612231013362102345748),(1371,218254736023556),(1374,3514711),(1375,2878034374362090676251),(1377,3320765255824928448516),(1379,572025880273756245),(1380,1531278304836354068),(1381,76473634987712128990503090),(1382,12544200348022960726045),(1383,12544222866021097578525),(1384,1396185710385864745),(1385,9003002019749346033870),(1386,9076870067985173766183),(1389,140754200477928),(1390,1153058410315030712),(1391,37783433354950489835978772),(1392,1585320401322975264),(1393,1860034479557951510),(1394,140204578291884),(1395,1121531562716471480),(1396,3800466176182281740329),(1399,3514697),(1400,77077544414117043620905126),(1401,37781182604447477131264004),(1402,3468402264857574031380),(1403,193520556818449),(1405,114860497212360430753120276),(1406,218254266122244),(1407,217709342736460),(1408,1535771458297954312),(1409,13909259409475521249305),(1410,224306882363473),(1411,103915996954781),(1412,1585336894333091872),(1413,1711471770639220828),(1414,12101501001654193168391),(1415,11437981243027986300966),(1416,1040455223410835663),(1417,1950141653927010324),(1418,15385147574503101579341),(1419,3547447),(1420,9664471073),(1421,73753035303672658330419349),(1422,1153060607928680605),(1423,1477234008990990344),(1424,12101501001654193168409),(1425,1387155418031357977),(1426,170432825442329),(1427,1711436584052219964),(1428,15385147558010427047996),(1429,4058770138308480204832),(1430,123323420671523353120055328),(1432,15384967400829044949012),(1433,29319845686869884097691656),(1434,1720444883154100286),(1435,11363577184513824161817),(1436,127550664253477),(1437,1108009218089869510),(1438,959382182505652377),(1439,3481929),(1440,1022576859608056048776135254020),(1441,1400689310013571110),(1442,8117414155484079988869),(1443,572010484694687769),(1444,1396172513494769689),(1445,85768416796697),(1446,1697926884815781926),(1447,2287567419519688425480),(1448,31133049971380634846961684),(1449,3210102802481169088534),(1451,27808430166941764950343700),(1452,1540284404982276118),(1453,170427658059801),(1454,38387490413869084560539692),(1455,4095641104608263618604),(1456,1261030437799796743),(1457,12618969113984703545351),(1458,828754151395762311),(1459,14094924830806597419078),(1460,828750302635278469),(1461,117107921231941),(1463,9334881263145278742681),(1465,563017031751532604),(1466,4464575984433589985302),(1467,66526762426438),(1468,4464575988282216226838),(1469,1477231810236194886),(1470,3800466178931396591689),(1471,936859236700323909),(1473,572025880273731646),(1474,954848886466486293),(1475,105014636109975),(1476,1035944471051493460),(1478,4612231000715570683924),(1480,10330361346456203501573),(1481,119860794851527),(1482,1022420481855627428),(1483,30829932870091758138105860),(1484,54503297279883446703684443379410870293),(1485,1477220814515478536),(1486,1022418282630906004),(1487,968391031027835033),(1488,1148541614467629206),(1489,169335864860725),(1490,1143993478645424169),(1491,138551150108828),(1492,12986944727638283509792),(1494,572023680042401840),(1495,1148541614467727510),(1496,572023680042082326),(1497,684626311486185496),(1498,1135042911354323140),(1499,9664077865),(1500,1720444885033402430),(1501,93701196901652660139024406),(1502,37782953658532082641051652),(1503,1585320401323122720),(1504,1585320401255530525),(1505,153938137653268),(1506,1720545490481430553),(1507,14905536726140107472942),(1508,4058720597062371901472),(1509,170428463259667),(1510,544961945942671368),(1511,12987079838376621506589),(1512,12987079838376621940768),(1513,9408979014756534509774),(1514,1585320401255964704),(1515,1261054627055607827),(1516,1148540514956067020),(1517,2140020493476518051844),(1518,3394583749617892139028),(1519,1612345298024710185),(1520,210015244632161),(1521,7674777890300112208007),(1523,1139527817807437981),(1524,1148557009912176828),(1525,1148536116574019785),(1526,1823973793681547270),(1527,1387177408666705940),(1528,1396163716596441095),(1529,539803519761609985081052635269),(1530,1585320401323008032),(1531,10330505466592283009046),(1532,170428463464473),(1535,2250764014361342476316),(1536,940872212773663045762414903324),(1537,1711436584052031547),(1538,9408965508355497582782),(1539,1720444884831576111),(1540,188022797295635),(1541,1040453574143393993),(1542,1139542110049312935),(1544,51509674080851131259025595771348230148),(1545,8301958181607116439685),(1546,10330559509787811454981),(1547,544983385345523720),(1548,544953148775776264),(1549,170437120507942),(1550,126035017979635242799349789),(1551,2515249074903823188992562502352900),(1552,77380587498732848476881044),(1553,544953148775776276),(1554,130857387614409),(1555,990910129817288852),(1556,6287762396230233434063541922668565),(1557,12101424440460527869977),(1558,12101501009351378804744),(1559,1333088032240345093),(1560,631425591586668718407550746814),(1561,8782498778084036304985051952726020),(1562,14508622630536774728974344),(1563,4464440867097980248089),(1564,8117535783463230546077),(1565,118203875909655),(1566,1720444884026376251),(1567,623995532539951397781544075412),(1569,1711436584052285500),(1570,74357719596934553157623974),(1571,983018085083673099553510465557),(1572,10920936402532599889945),(1573,1040453574143418569),(1574,11363757328498919055401),(1575,571978045544669192),(1576,1153060607929049303),(1577,693273625967052098185692708889),(1578,1157565308813115616),(1579,1824027674583752780),(1581,14508622639543973983731720),(1582,1130504673687797908),(1583,9076798001593969074199),(1584,990909030104211590),(1585,29319919442325929816432660),(1586,981902929958609095),(1587,15054128484548317192224),(1588,13614134027244725207072),(1589,1044947826981871749),(1590,1040453574143320214),(1591,8560221605838304977032),(1593,70125962606845551457730696),(1595,1044949476249747589),(1596,117111143178387),(1597,4021673968383801278492),(1598,3579078225700204052500),(1600,1040453574142902404),(1601,1720444885033402462),(1602,66498484090639526938181777),(1604,106397573627092320303743008),(1605,12544348966810663755801),(1606,3579060207452598640665),(1607,886463599641378489965073776712),(1608,13209264929291949719559),(1609,1387177410411536413),(1610,13023815693936053395461),(1611,1477295590097887300),(1612,544988887534764064),(1613,1585320400517718048),(1614,140202431144134),(1615,1261048030589820948),(1616,1076486768202145926),(1617,1013431426489106636),(1618,123709890928846),(1620,1585320401457348681),(1622,4612122915423555657753),(1623,140204444491960),(1624,118211795779732),(1625,762589200042668544762002481158),(1626,544988887534608416),(1627,6789217058628868120709),(1628,1657384043010195473),(1629,136905708085432),(1630,609136020496080754009288392838),(1631,9187514494832574906515),(1632,1612345298024783945),(1633,1720444883556876350),(1634,4058720595962860273696),(1635,4464548966684317450269),(1636,828750302635262087),(1637,135805256892580),(1638,1148538315932745878),(1639,1153060607123431581),(1640,1139527816062607517),(1641,55616491367525793297211525),(1644,1585320400316006429),(1645,1108003720128938134),(1646,120960574890132),(1648,9408884439714182652111),(1649,1139547610023649464),(1650,161084493905996),(1651,463918595072901145),(1652,1098999269653364805),(1653,1121517267924459716),(1654,140754200477897),(1655,1477220814515544081),(1656,188022595969049),(1657,1139547610023633084),(1660,572025880273862718),(1661,1540278906820018201),(1662,544986138151632964),(1663,66524614664230),(1664,66524614639641),(1665,9224480049370997866674),(1667,169328817643540),(1668,1098999269653364869),(1669,1121517267790217349),(1670,66522601168916),(1671,56826376431345253139759244),(1672,1387177408263856153),(1673,74659729605326637284892836),(1674,954848891298914397),(1675,1612459097813557295),(1676,6896328775943940990410314177626116),(1677,75566055071188231870718099),(1678,120960574963860),(1679,1261025489527685125),(1680,990909029500035205),(1681,9408884439714182586569),(1682,633902378470167534939766292628),(1684,8302025743298712903840),(1685,936859236700463237),(1686,1040449725516685447),(1689,9335178530960543547549),(1690,2140029502325107499012),(1691,4686036001305194381350),(1692,1062977069704093860),(1693,1139534415078768788),(1694,9408979022451773505693),(1695,1139547610023633080),(1696,1108003719927685270),(1697,1121518367436087446),(1698,13023838211936606199833),(1699,170428463489049),(1700,10330568534579856220180),(1702,1098995421161300116),(1703,1148544913002610895),(1704,886442146226130697281895981126),(1705,1878068121400131637),(1706,74357719601440902302277839),(1707,6652853202781566289913570828369926),(1710,123709353992340),(1711,1121530463204941950),(1712,1148554810553598177),(1713,1108007568553951367),(1714,1121518367436087431),(1719,4685936918815998025753),(1720,1008916275814711328),(1722,9445881521099935301838),(1723,1139528917520589001),(1724,67628085788694),(1725,1139528917520195737),(1726,1387177408263856148),(1727,8560329692229227577479),(1728,138003609215111),(1729,66526292459573),(1730,69827377963102),(1731,8302034745000006516893),(1732,572025880273805374),(1733,69827377963111),(1734,990909029500231833),(1736,990910129817165977),(1737,117111478452371),(1738,1585320401322639377),(1739,140202699579596),(1740,9408852908469007302810),(1741,1148557008301646014),(1743,1153060607123661005),(1744,7674750867053080682629),(1745,138554371571901),(1746,83573018247301),(1747,1108007568822427783),(1748,76473708774693921722433724),(1749,11437260573068826427396),(1751,38387453493361538668937248),(1752,9187469458837173674137),(1754,118211795820692),(1756,1585320401323089952),(1757,609136020754357694537387278470),(1758,120960574963913),(1759,120960709206217),(1760,1108007568822427798),(1761,81923415285894),(1762,1013429777221697742),(1763,122060220711091),(1764,7859141737249454194841),(1765,9445872506202152755387),(1766,1837521980522930254),(1768,572024229798068262),(1769,8301958157414907936913),(1770,38085258954455229361668140),(1771,14363033721),(1772,1396185707030372393),(1773,4685878361574743728172),(1774,11363433067675876753413),(1775,123622995624112820179902484),(1776,114860054490519153861533766),(1777,1842018980395655174),(1778,15385147560759206117436),(1780,123709689569481),(1781,544987237797314582),(1782,240188478467435059386320781341),(1783,77380661434359821083853020),(1785,1585320401457192977),(1786,6287762396230122753600748932710404),(1787,15385147558008279416877),(1788,16040902799),(1790,27203708975710115927015465),(1792,1139537163924217958),(1793,66526963753045),(1794,544953148775759880),(1796,563017580701925422),(1797,911156513711604124449669333036),(1798,9335065929424987136153),(1799,950360688592978068),(1800,1153058408234393753),(1802,9408961008055076266168),(1803,9187523500931043066009),(1804,14093884498193632993367),(1805,12987070831177568526409),(1806,1121506821422514309),(1808,990909030104375444),(1813,1585320400853245984),(1814,74960817217960544197329044),(1815,1153045214430617760),(1816,9335070434673412186245),(1817,136905707946153),(1818,169877902245910),(1819,95508275970799701485330437),(1820,10920936384940078211079),(1821,9408979023553500029150),(1823,1153060607526084765),(1824,1860038328989302806),(1825,13208440770559402909737),(1827,12618036865012607426579),(1828,170428396429350),(1829,77380661402825823907905692),(1830,13208364209366475923529),(1831,9113790578828997075092),(1832,544989986912116756),(1834,3023159),(1835,76473745614119079718666312),(1836,170426852622355),(1837,170430141087763),(1838,1477255999223529489),(1839,15717068780756244143063044),(1840,1860040527677202491),(1842,9445881518899636953303),(1843,2250741493063529701382),(1844,85771571437601),(1845,139103322218702),(1846,9408852905719624155286),(1847,202315508604967),(1848,111225750692521606445121612),(1849,122060220457095),(1850,122060220211335),(1851,1040455223679312073),(1852,1787975784867209222),(1853,1612349146650976263),(1855,14093884495994609451030),(1857,38386900045993434027507756),(1858,123709689569425),(1859,1531274456545263635),(1860,1022438075987951764),(1861,1585320401457225760),(1862,7139717694815128776633433838682144),(1863,65894131933376791251583111),(1864,13208332681418627137543),(1865,1112523263144796361),(1866,27203967239144242988359686),(1867,1531274456545533971),(1868,1148557009912447198),(1869,1657385142522028080),(1870,136905774579814),(1871,1157563659411448032),(1872,140204713124041),(1873,544996034963882006),(1874,544996034963906582),(1875,544988887534706717),(1876,139102919499972),(1877,572024229797994543),(1878,8191322730618124664967),(1879,29017651170518961356374044),(1882,1697926886695206991),(1883,12987052816778924785727),(1884,103915929854108),(1886,15717068780757343856017412),(1887,479133691278907881077194854882483724402692),(1889,990909029500002437),(1890,1396163717401845785),(1891,128461577598996836237328431),(1893,106389051217816168939388937),(1894,828750302635253896),(1895,1396172513494868009),(1896,544988887400448017),(1897,1720444885033345086),(1898,4464548965584470253585),(1899,1333122117772058632),(1900,10330559516384411435016),(1901,1261089810957910024),(1902,136903627710648),(1903,75264118773201901591314632),(1904,4612176960270029504558),(1905,1261048029516038151),(1906,139102516387987),(1907,12101528030949210136644),(1908,30829932951159301686484998),(1909,69827108970521),(1910,1860038328989302809),(1911,12618144956902162350105),(1914,10920936402533069692945),(1915,12618969110132251762695),(1916,1564845),(1918,1396168115448234017),(1919,572013783833550889),(1920,1139534415213011077),(1921,8560226109437932413073),(1922,1585320401323032655),(1923,97318457409577),(1924,161082346160172),(1925,1711436585126027349),(1926,1112492474403037348),(1927,10920801280799883427865),(1928,1585388571379441696),(1931,210015244632123),(1932,12987079838376689066064),(1933,10367565622014466637846),(1934,609133602644441523648273203334),(1936,1531339877957410836),(1937,2140029502324100751364),(1938,9445746397715065151516),(1939,807162900397201507375384698886),(1940,1657394487230062640),(1941,12101424440460393652249),(1942,64987622022551770474725408),(1943,10920756244804012417032),(1944,1787951594671849476),(1945,73752776990693435192320148),(1946,1711436585126060123),(1947,15054128499941815541792),(1949,3468379719917845553172),(1950,27203708975711765798461486),(1951,1720444885033345118),(1952,202317522141229),(1953,1657385142253649997),(1954,76472859940697968619978892),(1956,1697925787183595597),(1957,1139547610023682263),(1958,222104771739692),(1959,1040453574143418518),(1960,1612356293946564646),(1961,1148541614467752086),(1963,227055460081702),(1964,1612476689999912967),(1965,1612345298024652847),(1967,1657368647431487533),(1968,1139540463667921060),(1969,88256049182648739656007684),(1970,14020088513048997437500),(1971,1720444885033164879),(1972,1315111018065862660),(1973,4464494900945243807766),(1974,1824004580007124998),(1975,1612345296145604655),(1976,563016480049553468),(1977,123709890871453),(1979,10330361342607443001351),(1980,11363433064927097757716),(1981,84627943648308485461057558),(1982,127007888842916),(1984,911233885738777675266622283817),(1985,202315508588581),(1986,990909030104334517),(1987,1720444884026376243),(1988,3800466176182080241686),(1989,1333091880732368901),(1990,202317387915335),(1991,309514329408786528776199782420),(1992,196819494387759),(1993,139103053717710),(1994,217707195015209),(1995,1783494178157273166),(1996,99134869016251544799338533),(1997,1148557008704381135),(1998,841824919413315696059228405764),(1999,139644487065687),(2002,9187491975735597891741),(2003,70126184003803232857030790),(2004,1657385143260258377),(2006,77077839584549018143350918),(2009,463918595072925721),(2011,202322018680912),(2012,37782363340203724858834988),(2014,1819487788119474205),(2015,463918595274252313),(2016,31133160660864922755940356),(2017,767553956336851874659996680196),(2018,1657385142521823249),(2019,102266461036689),(2020,36573769570975876607320084),(2021,9408979022453115568285),(2022,4575067281746162917404),(2023,4575076290594685100060),(2025,6641530511650326749316),(2026,4612149942521160179785),(2027,12986944719391476154397),(2028,3800466180030908145689),(2029,119860593467525),(2030,12986944727639021772880),(2031,12986944727639021772873),(2032,1585320401323090000),(2033,9076811512392852275335),(2034,1108009218089869447),(2035,31133234447846166000902212),(2036,76171329691788980122075332),(2037,76170849990860926656872616),(2039,9002970490153102155909),(2040,14942268071505056833607),(2041,12987070831176427577376),(2042,1396172512890789910),(2043,11437445244293854076953),(2044,3800466180030908145696),(2045,3800358069446904061959),(2046,123710025162965),(2048,8560329705974398599375),(2049,62644859323837023775022166176006668313),(2050,544975689233932295),(2051,170437120532502),(2052,6936696433976968110220),(2054,12617964798072049639446),(2056,1459212464192790532),(2057,1108009218089869462),(2058,8302034749398522790045),(2059,120960574726291),(2060,1108003719121936531),(2061,1135030266232430748),(2062,1008928926104912016),(2063,968391031363133587),(2064,170432825565206),(2065,9408961001457536655561),(2066,1657393387718156329),(2067,193520556802065),(2068,631423777459952433327421112520),(2069,572025880273846364),(2070,1787969185918369801),(2071,544988887400448029),(2072,118486167762954011510226950),(2073,767548517093023330513600036868),(2074,1153061706769506511),(2075,1121518367436087494),(2076,76171514123198172359172303),(2077,1612398075388420194),(2078,108207937653510898394652755),(2079,69823399119555766512722052),(2080,6653437517734143558468562321473542),(2081,12987079838376689000521),(2083,841827035144207538489986850822),(2084,29319956358351318570876972),(2086,24181209932196912868540433),(2087,9445881518899636977883),(2088,1121517267790217412),(2089,1121518367771648213),(2090,93702598165038255956975622),(2091,1585320400450560032),(2092,8560307163234766790804),(2093,16644751572),(2094,9335178530960543686844),(2095,4612077878327770497053),(2097,15385147559110341468186),(2098,12618969110135473250311),(2099,9408979023552627589277),(2100,1121523864993964185),(2102,9003051563742487937157),(2104,1148541614467727495),(2106,10330559509787341668357),(2108,911161349673091961801796861996),(2109,77380661308245835431665824),(2110,140754200223945),(2111,1148554809278390473),(2113,463918595274326057),(2115,140204444491977),(2116,22065183820427447075282966),(2118,544992184458616854),(2119,557140121105158536195325821085),(2120,123709756711113),(2121,9002970478057132163219),(2125,11363433065476518027270),(2126,102762089251001896586608646),(2127,1148541614467260563),(2128,66522601168904),(2129,9335020892328060952733),(2131,609136020865056176126933139590),(2132,60755865068526755334267016),(2133,1612345298024521769),(2134,12986944728737727979552),(2136,886458768956150412175601197094),(2137,544973491284549637),(2138,12101424440460393521157),(2139,6003801232325042848530973300244486),(2140,9445881510652762874046),(2142,74960042364633607356711057),(2143,12544348973407935283220),(2146,871547570167830851751321321476),(2147,563016480049291317),(2149,93696326087411108552081430),(2150,3184717162462432594576088660246581),(2151,170434436784181),(2152,140202431144086),(2153,1400688209293647901),(2154,9335174015816043831444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596745 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x40a2087c10f11ad 0x29f228ec3fd0aee 0xb3446b452588be 0x184c6038636859b) (w 0x150e0e988ba8a7f 0x151e204845907b5 0x2bea2a6cb4b1845 0x1e1a2b7c7f310f2)) (q (w 0x1d840cd458f8512 0x235a0cdc5150ade 0xbbc46b434f869e 0xbce17988d685df) (w 0x235a178c2f111ad 0xbd446b4117822e 0xbb617688d685eb 0x235a2b7c67911ad))) (q (q (w 0x40c46b41198232 0x42e08588d68207 0x235a089c11311ad 0x47c46b42e785ce) (w 0x164633a88d6823f 0x235a2e5c67b11ad 0xb2c46b41fb83f6 0xd261a488d68597)) (q (w 0x235a0fec1fd11ad 0x81446b42018402 0xc3e169830e840b 0x81a188c2d30621) (w 0xb4c14e420785a6 0xd4e1a988d6853b 0x3522e6cb0711ad 0x2cf446b40d585a6)))) (q (q (q (w 0x177e5cf88d68bb7 0x235a135c26b11ad 0x2e446b45e59526 0x179e5ca88d68173) (w 0x235a30fcb9d11ad 0x30e446b462797ce 0x199e61088d68c8f 0x235a337cc0d11ad)) (q (w 0x384446b46759b1a 0x19ee70688d68cf3 0x235a33fcdc911ad 0x364446b46b59316) (w 0x1afe71f88d68d6f 0x235a367ce1711ad 0x333c46b46d3996e 0x1b5e4fb88d68dab))) (q (q (w 0x3ae2376cf0d11ad 0xb4c27046ef85a6 0xc7e18f88d689c3 0x235a271c2d309c5) (w 0x344c46b46fb91b6 0x1c0669288d68dff 0x235a383cb6f11ad 0xb4c725472799a2)) (q (w 0x1cde1698aac8e53 0x3f4a3acc77911ad 0xb4c716476185a6 0x1dce83488d68ec7) (w 0x235a3bcd01711ad 0xb4c195477b9f0a 0x1df663c88d68657 0x235a3c3c99311ad))))) (q (q (q (q (w 0x416446b479d9c62 0x9d616982748fb7 0x482083c10711ad 0x2a2c46b412185a6) (w 0x20164cf88d68ffb 0x235a403cf4511ad 0xb4c7f5480998ba 0x210e85188d69043)) (q (w 0x235a42ace0f11ad 0x318446b44218842 0x21de16990bc90cf 0x235a447d09311ad) (w 0x1a6c46b428d851a 0xc2e18588d68d37 0x235a1c7c38f11ad 0xb4c26642e385c6))) (q (q (w 0x133627988d685a7 0x4c2518645166d 0x202c0564015802a 0x13ce1598694815b) (w 0x41b234ac1311eed 0x10bc1ec48bb8b4a 0x42cc5de48cb9ece 0xd8c1b4878e91af)) (q (w 0x7c44ff48db8e56 0x259416e48fb81f2 0x218c39c885901f2 0x6f40dd8b82925f) (w 0x82445385b29267 0x17d431b83d90c9a 0x13a411b837703da 0x2e6c279886908c6)))) (q (q (q (w 0xf2434482b300da 0x218457788630f0a 0x89c345885f108e 0x8dc56a83d889e7) (w 0x1ede07587b68c9b 0xb041808dd91e45 0x128432085c490d3 0xefe1df8300914f)) (q (w 0x21a249ec0ed1bb9 0x7c40f78ab306ca 0xc5c6038f3c90d3 0x1eec75a86331e6a) (w 0x217c423885912ae 0x215c4c28c8319f2 0x1eee352868d1e92 0x1a0c3878c550e15))) (q (q (w 0x277439485e4927f 0x39d414f83e90b4e 0xfe46288573064a 0x3f2c5e9844508ce) (w 0xa8c38986850696 0x2c214fcd9b13d6 0xd2417a40b18e8a 0x291c3bd43258596)) (q (w 0x119e33b8ad28697 0x198452947458912 0xfc402386d70f0e 0x1cba1f3c77d07ce) (w 0x368481f472f8aaa 0x2e1c3874941876a 0x348c30d85e91216 0x1344330865d09a6)))))) (q (q (q (q (q (w 0x3da2485c3b50d0e 0x2faa4a2c5f91e12 0xcac2db49478912 0x12bc2588661022a) (w 0x404c63284d68657 0x13624a6cfe3028e 0x14ac28f83ff203e 0x39d46e144d99b7e)) (q (w 0x12241c38a5307d2 0xffc6f48c650ae2 0x13646df852b0a3e 0x14842988c6489b3) (w 0x254e75786cc8a3f 0x28ac17e864317bd 0x256e4318857162e 0x196433282cd1299))) (q (q (w 0x257600188ea929b 0x369400686770445 0x366c4758d11116e 0x2c5c39c897906c2) (w 0x12246b1869110c6 0x52c343873b0246 0x23a2111c00911d2 0x88c47680091dd6)) (q (w 0x15cc77588ec8447 0x14ac1a5800911d2 0x1224588856d07fe 0x329411188668697) (w 0x1224588834b1ac6 0x188c61242238d0e 0x21b440581968697 0x11fc240845108b2)))) (q (q (q (w 0xdec1e186fa832f 0x12040cb83d306ee 0x1c840938748832f 0xb043b387650ee2) (w 0x128c1bb837b0df6 0x2c5c2dd88c9032e 0x2bbc42c89b70e72 0x218c3af8ee310c2)) (q (w 0x327c00488e90d22 0x23a434888630ebe 0x23aa0cbc8df0012 0xccc114880b1886) (w 0xc4c61587fd08a2 0xddc24e86fb1192 0x255c0a583c1072e 0x1a444308aef10b2))) (q (q (w 0xed446f800911d2 0x37c07880eb01b2 0xffc04f88068787 0xfdc7cb84dd11d6) (w 0x114422c81e7208e 0xf0c67783d3111a 0x26dc1dd88b515fa 0x1a444308aef10b2)) (q (w 0x3bc07880d911be 0x65c07588b701be 0xe5c1da800911d2 0x3c221e1c22311c2) (w 0x1dac141831d0562 0x83c1818301179a 0xf5c1bb86fb1192 0x3bc1e1813100b6))))) (q (q (q (q (w 0x1e14577819701e2 0x1a444318861162e 0x23a41cb822311c2 0x65e1da88df0012) (w 0x371c269816105e5 0x17045874283948a 0x1964179431d872e 0x15cc83d43c38c92)) (q (w 0x1706108895a89bb 0x28ac1b0865107e9 0x2c22328c8570b82 0x26dc527465983a6) (w 0x70455946fb941a 0x83c09d83008383 0xb040e083008e77 0x23942328ed08383))) (q (q (w 0x1fc0a2816c900f 0x1a8633486a090cf 0x256e1088b170e65 0x1a6a0a4c1490e7d) (w 0x1cfe7278a110786 0x25824b1c1ed05e5 0x2596305896186da 0xa2e145828f19fd)) (q (w 0x2dcc6fb86a91a69 0x25d62a88ee0851f 0x262e155828b0c6d 0x22f21bfc37f10e5) (w 0x264e06c81111afa 0xbc236ec6dd0c0d 0x77c6ca499f859a 0x269e18881709343)))) (q (q (q (w 0x80c2db827d0061 0x3418881488407 0xfa41f885eb0766 0x41449d8619070e) (w 0x1b7417a41498912 0x80c0a482050eb2 0xecc52a800d19ba 0x1984332867707f2)) (q (w 0xe1c082893b07d2 0x152431682308293 0x239c472821107ea 0x215c3c28a2b137a) (w 0x7b4474868d10c6 0x107c0b685b7039a 0x19d408b828d09ee 0x17ac33086770792))) (q (q (w 0x13c24583ff072e 0x17842448149078e 0x24ec1c383e907e2 0x12a44d34203820a) (w 0x12241e3804f0bd6 0xe1c1f483f10bc2 0x4140a482031276 0x2a1c459427d8c32)) (q (w 0x2c5c4c9833f1182 0x2a1c48d428d8e72 0x2124146890d11a6 0x1a344318b1701b2) (w 0x1e342ff88e90912 0x80c13e8cdd04ea 0x17ac2f0814907fe 0xe1c33b861907e2))))))) (q (q (q (q (q (q (w 0x41449d848b0cc2 0x80e20985448293 0x74c2ab89c713ad 0x244c461850f067e) (w 0x113416985eb123e 0x337406c848911c6 0x122c0a48de90406 0x7e420a860684eb)) (q (w 0xe1c33b824f137e 0x23a2127c1490cc2 0x122413a81110352 0x1c14476424f849e) (w 0x1c745db86370c16 0x211c34489bd11ce 0x195c1e4868d10be 0x10fc6f4844d0cba))) (q (q (w 0x1984548843d08d2 0x10ec4108677070e 0x524245841307fe 0x190c8554275849e) (w 0x28ac7bc82d71006 0xcfc43188570e72 0x233c48888bf0d1a 0x190c855880084fb)) (q (w 0xb7416b81ef03e2 0xf1e15586c2851b 0xfe63638fdd1dc1 0x27c4445840106b1) (w 0xfe431c80970566 0xcf445e8927078e 0x11ec146833f066e 0x250c4318739089a)))) (q (q (q (w 0x21844e288571456 0x25e346885f108e 0xd6619f850f0e61 0xd6446080971165) (w 0x25e13e868d10b2 0xcd481784fd1bd9 0x3de4493828d078e 0x1ce44a18a2b108e)) (q (w 0x1a3c431885710be 0x234c48d88c5122a 0x17840198097121a 0xb4c3c6800d01b2) (w 0xe1c13a8ec319ba 0x37a4226848908f6 0x93c082848b0292 0xfb420a8b92812f))) (q (q (w 0xe1c33b85ef137e 0x41449d848b0cc2 0x1fd45c9424f8292 0x417213ac66107da) (w 0xffc7c984150656 0xb4e245865d0cee 0xcae33b832b0dcd 0x12a636089651361)) (q (w 0x182c2aa8c690c6d 0x2344254891889fb 0x13f2254c48903d6 0x225c46181df0566) (w 0x238c46889131232 0x182c42d868c89fb 0x1d470088cd1122 0x12a454188ed09fa))))) (q (q (q (q (w 0x195c19584f70a76 0x2112195c4890cba 0x2334448868d0566 0x84439744a980ea) (w 0x24844d88a8289fb 0xacc31c884109fa 0x23444898919112e 0xcac2fa84a911c6)) (q (w 0xb4c21f8469087a 0x1b0413a85eb0bc2 0x122432b8387012e 0x5246f4844d1276) (w 0x25e12781050916 0x244448b8bb71759 0x3c644764275919e 0x9d43458861138a))) (q (q (w 0x9d647184f7089a 0x1c1447180750e39 0xfb42f088e904ea 0x10fc234843b087a) (w 0x45c20981a907fe 0x37a412780970cea 0x122c244893b0292 0x4141c386570cba)) (q (w 0x11e40f5901a812f 0xd6448641498826 0x18e20d4c907117a 0x119415983c707f2) (w 0x2304459888b08ea 0x93e3988359066e 0x226446284651da9 0x21844e28859049e)))) (q (q (q (w 0x93e346885f108e 0x93c13ac27d1229 0xfa41d98f930352 0x216401984f70292) (w 0x37a474741498d1a 0x36f41c390910a56 0x3fbc082800d00fe 0x2f8a127c677012e)) (q (w 0x7346dc427d88d2 0xfa4025802485a7 0x942268fe0804b 0x3e4c0d4827505a6) (w 0x216443089c504fa 0x13dc06c81490d1a 0x35fa012c07f0066 0x139c10141498bc2))) (q (q (w 0x132c26983e91f26 0x9403f8145076e 0x5cc059824a804b 0x2d40fc80a28353) (w 0xdcc1988fc7048e 0xa7482781a902ce 0x13b427586630e3a 0x11e45da8a9109ce)) (q (w 0x80c02780510096 0x18641f6901b0826 0x1a2401285ef08ba 0x1fc0a48a530bb6) (w 0x3fbc082800d049e 0x25c2558dbd0cee 0xc344744025870e 0x117430c8413176a)))))) (q (q (q (q (q (w 0x25c6de86770bde 0x209a025c025070e 0x23ac47388e506b2 0x168406c88c9116e) (w 0xf8c21d8f931522 0x52452985db072e 0x414006824f00fe 0xe1c25586771fde)) (q (w 0x25c6de84130096 0x28e2f588e88097 0x9403f804b07da 0x19dc7f78105001a) (w 0xfc2025c387012e 0x1fc012804b0146 0x3fbc1c38105001a 0x2d02012c0970cee))) (q (q (w 0x4d47768eef13a6 0x12e4c289430aaa 0x9f204bc1091b25 0x42c006407b80f6) (w 0x20e2051cdb50d6a 0x41679b8ddf0266 0x250c51588d90981 0x4262a9860d0746)) (q (w 0x1d744e28d1f2189 0x206c3c883068267 0x6a667281f48293 0x1cb2127c71119d9) (w 0x80417a42758072 0xa762ae836684fb 0x492169c579148d 0x10cc2024125979e)))) (q (q (q (w 0xc366f48594860f 0x128a195c67d086d 0x3ee47b8437388f6 0x4640da43e393e2) (w 0xddc3d141198136 0x1016228863087f3 0x1de03b814502d5 0x1a0411e8fe50789)) (q (w 0x14fc7378f5082d7 0x215c4c28a2b0c16 0x2e4a11ec85f108e 0x1974268859508da) (w 0xe401b85c68827 0x2adc24f8c190c82 0xd407788b51586 0x218c3af83f715fe))) (q (q (w 0x215c5158859136e 0xff40b544378d1e 0xde4672416b8012 0x129400e81f508fe) (w 0x26dc0788b030942 0xec4bc443b90b2 0x1d7c4d4403b9566 0x1dca21ec86310c2)) (q (w 0x1a04137445d8bd6 0x34ac006446d8bd6 0x1a34551885888eb 0x122e22f879288f3) (w 0x15cc38981870619 0x427421383fe830f 0xc3627b85310a42 0x2c8a254c9651155))))) (q (q (q (q (w 0x35456544ab90d2 0x10fc6aa44c1945e 0x15c458884128997 0x1b8a275c65d0ca6) (w 0xbde35982f70dde 0x2aca27ec36312f5 0xdac4a5898514de 0x14ae3fc86cc8a43)) (q (w 0x4122298c6a71ec9 0x3a422a2ce8d20ae 0xb140f8828d1462 0xb5c16e86430586) (w 0xf4c0088274851b 0x141c55a427587b6 0x49c09887208587 0x3b6401b8748858b))) (q (q (w 0x1d943b882c50e66 0x3eb42ec40378ece 0x1ce43f245a18baa 0x1ce401b42c5858a) (w 0x1a3c4318b170ebe 0x18f43ec8858806f 0x23922e3ccfd0d1e 0xddc64b4619832e)) (q (w 0xed41e646758b2e 0x1b7630e83708d87 0x2d5a01bc2c1006d 0x19409246ef8c8a) (w 0x27140ad81551fae 0x7f446441258eba 0x1cbe37d885883fb 0xfa2126c24d1191)))) (q (q (q (w 0xbc23a4c41b082a 0xbca3acc64f0cca 0xfa23b3c103059a 0x5140a18283005e) (w 0x23bc28488b88ee3 0x1e4e081899e8f1b 0x1f96327866505dd 0xcc203bc10f00ed)) (q (w 0x328438743318596 0x38245158cc08ff3 0x16344ac863b101e 0x1d6426b48039532) (w 0x11e0a28171008e 0x9861a0833904c1 0x224a3acce331191 0x74673488bf03a2))) (q (q (w 0x244203ec07d1191 0x1be41fa474f8e9e 0x32fa37cc60b1e7e 0x341a410c0090286) (w 0x14ae50689570a56 0x2322413c1111e65 0x143c36845ed8bda 0x9244644839867e)) (q (w 0x211639c89e28493 0x355a42dc9cb0019 0x1ccc2289011097a 0x1c84579898b0f7e) (w 0x218457781f10ffe 0x2c5c5f8885f108e 0x1214160869110c6 0xf5a25ec3370906)))))))) (q (q (q (q (q (q (q (w 0x19c00d85471fe2 0x278c37880fd0f1e 0x120c10c8337097a 0x21644ab863d090a) (w 0x2c5c5f8886115de 0x1a444318739189a 0xc5c61e42198582 0x35dc0668c64897b)) (q (w 0x25c2066c3b70912 0x402468748698032 0x27612a834f013a 0x1a2a0dac1070369) (w 0xfec1c8443d887a 0x222e00488e68723 0xbaa447c5cb111d 0x2476f42eb8e2a))) (q (q (w 0x22660f18cd2912f 0x112459c6851cc9 0x1a1428e40458d06 0x22d62bc890a8a3b) (w 0xe3a195c6690655 0x24618438f8b96 0x9e0f38026917b 0x24fa062c6490189)) (q (w 0x1a0c2d046498012 0x174634185d08b43 0x523ffc1f10ffd 0x194c209401581de) (w 0x230e866810e8827 0x232215cc2b91191 0x178c46445f18be2 0x17be2f788c88bc7)))) (q (q (q (w 0x23222f4c5e91191 0x90c46442b7856e 0x23e04788c88487 0x2322049c0931191) (w 0x2244644095812a 0x21604288c88113 0x232203cc0791191 0x7ec46440818102)) (q (w 0x86e10d88c883f7 0x232210ec21d1191 0x7e4464421f843e 0x7fe0ff88c883f3) (w 0x2322046c08d1191 0x91446441c38386 0x92e12588c8848b 0x81a123c2471191))) (q (q (w 0x89c1894207844e 0xc3e113830e8627 0xb8a113c2270621 0x13ec5df42e38b96) (w 0x15bc0fe85b48623 0x81e13b8206918b 0x9de33588750b6a 0x81e2da82070b5d)) (q (w 0x19ac340898f0d39 0x9de3b982770d3b 0x23823b9c09507d9 0x8da43ac8df004a) (w 0x1dda464cf8b146e 0xfe01f839d096a 0x3b40ab801305b1 0x233e2e582f4919b))))) (q (q (q (q (w 0x23467b68e870e55 0x234e442882d16cd 0x101246cc4531751 0x114440c44058c1a) (w 0x40b43968aff0f8e 0x2ea3e3c06500b6 0x1cca020c0bf0082 0x190409a8cfb0b7e)) (q (w 0x18ec81d84d28177 0x1bcc05fc1230a96 0x2c5c1b68979133a 0x215c4c28a2b10c6) (w 0x32c22dfc60b0d1a 0x3e43bb481981b2 0x88e11188e6920f 0x10fc0d78c770019))) (q (q (w 0x30942f085a50c46 0x34820d7c3b50d0e 0x149c0c146239412 0x60e4a38623193a) (w 0x32293c5ed0d39 0xc1a046c08d0102 0x173c5ef43078912 0x1e6439c8a2b10f2)) (q (w 0x190c60d8c048b9f 0x28ac1fa8bdf0c12 0x299234ec2111296 0x242e2f6867d131e) (w 0x177a486c2a7048d 0x32f466d49138726 0x16940ff8aae922b 0x10c66d49198bc6)))) (q (q (q (w 0x3e1c5fc4921876e 0x218c42b8b17130a 0x2442493c68d06da 0x6ba49fc009047e) (w 0x44c05c49719396 0x45c39f869e8173 0x1b3a34dca110d36 0x7ec17646cf83fa)) (q (w 0x7f4179473f8226 0x81e3308206931f 0x263a48ac4891229 0x263e2e589ed059a) (w 0x922367c5ed0d9d 0x1a62149c24d0526 0x6c4f149938bda 0x3754318499d803a))) (q (q (w 0x3784057499fa04a 0x26a62f88ae6934f 0x17ac1c3820720a1 0x3c468642078cda) (w 0x26d647088a103ae 0x4282397c72f0d21 0x75c68649bf80de 0x2c5c10888d493a3)) (q (w 0x235642b8a2b10c6 0x14e248805308e9 0x42747bd86410ea5 0x26dc515843b0942) (w 0x216442b833b0ebe 0x11d6348872f10c6 0xffc42884151b95 0x39ac6cd8c510b2a)))))) (q (q (q (q (q (w 0x1162b98685008a 0x10560038085094d 0x112c219903500a5 0x147c2b989eb1cd6) (w 0xc7446a4053830e 0x218c58b836d0b82 0x1cfc3c9800c863b 0x3ac23a444b93da)) (q (w 0x15cc8388dba88eb 0x73485044a78d0a 0x1114253451f80de 0x15cc24487c50e16) (w 0x12cc6a68ca28b83 0x3444460472f8dae 0x39b23a9c91b1156 0x3f94853479392ce))) (q (q (w 0x248c568891a90a3 0x2f420b80b49237 0x18246fc8637054e 0x1b9c1a688b6816b) (w 0x16c21a6c4f70a12 0x7e6338860103f2 0x1f420bc0890019 0x248e0fe87068c03)) (q (w 0x238445081d71ed5 0x274e1cb8b7a92cf 0x275e072849d04e9 0x1cb4405801310e5) (w 0x432c09d813713b3 0x37344eb884913fe 0x15245ea90570a12 0x2bbc4318b170582)))) (q (q (q (w 0x117c3488861138a 0x3d0430683f693bb 0x3f0c27c850513ae 0x2c5c0dd83631d6e) (w 0x211c43089c515de 0x394497845f10be 0x1a4443187391a0e 0x10e6306843893cf)) (q (w 0x6f46f185831b9a 0x279c4bc803b0372 0x1ce458b88571a0e 0x1a4443089c510c6) (w 0x97c7af49e788be 0xd8c1b4825093df 0x13e44ec8dcc93ef 0x27644eb8b3093b3))) (q (q (w 0x13e421c8dcd1016 0x6e40de81370b06 0x27bc4fb89790076 0x21644ee81d313ce) (w 0x2bbc4318b1710ae 0x217c4238861138a 0x237c0dcc45f0d22 0x276636088e111ce)) (q (w 0x27144318b170929 0x12562a4869110c2 0x279e283845f1c36 0x276447588e111be) (w 0x27663488861138a 0x4c23f848b07b5 0x26744ff84a50946 0x26dc431873901f2))))) (q (q (q (q (w 0x1a444308aef10b2 0x122e4ec88e487b7 0x22da404c8090e09 0x248e4f685091246) (w 0x8a445b80770895 0x409c0e681d3111a 0x27b42c889230a92 0x1a4443089c508be)) (q (w 0x2d4087880880ef 0x22340fe88b7011e 0x409c2a581cd03a6 0x23ac2838e1b0a92) (w 0x27b434480770e3a 0x21844e2868508be 0x237c348885f108e 0x239424588e11bae))) (q (q (w 0x237c21e88a080ef 0x134203bc07711c2 0x1c2c32e8d811942 0x239205ac6850e12) (w 0x113c782407780ee 0x112e2a89062887b 0x1292245c4950b05 0x3c458182c31672)) (q (w 0x12562838859136e 0x1c4c83387f7103d 0x11ec56647098d66 0x37bc21984f7055e) (w 0x1a143898bd3018a 0x26dc82d88eb0ae6 0x15ec344868b10b2 0x140c147443380ee)))) (q (q (q (w 0xffc1438217084e 0x48c095873312f2 0x394756816d001a 0x24bc4fe884901b2) (w 0x2c5c42c86010296 0x1d92147c2c110c6 0x26740fa8b5f152e 0x128c4ff84ff0d8e)) (q (w 0x5b423d80d90942 0x1ce484f8601175e 0x24dc42f884710c6 0x1a2c42c8957136e) (w 0x3d8a385c337067a 0x1d2c3c587651cf2 0x341438217001e 0x48c0a2873312f2))) (q (q (w 0xa3c19e83370e16 0x24dc64988b7113e 0x2c5c39c89b712ae 0x1474345886310b2) (w 0x416c4738573213e 0xa3e03b86890866 0x128c219c47b1cd9 0x10fc2cd470b8246)) (q (w 0x1c4c5e989eb0a6a 0x1a14384459b8ae6 0x11d427b8a748e13 0x2f4c2138709116e) (w 0x239c34285730e26 0x262466081a888eb 0xb5c16e863f0c86 0x218c39c892f0a62))))))) (q (q (q (q (q (q (w 0x26dc49b88571456 0x39420d4c85912ae 0xb7666084050d8e 0xa141e58ac90b89) (w 0x2d7c11086310502 0x10ec27f86c71f72 0x2fbc0d4833d05ba 0x3c423a88eb126e)) (q (w 0x211c82d88e71142 0x1ce44db89571456 0x218c42c885710be 0x1dc344828f0d26) (w 0x8861d285c28353 0xa0a0d4c1a911bd 0x111422481fd02ba 0x1c4c5e989eb09ba))) (q (q (w 0xbd2140c57311d6 0xc3406c81fd063e 0x16444f086091cf6 0xa0e2b9871313d6) (w 0x794756841702e9 0xffa0bac9ed021e 0x10405e809f014e 0xff442840419d0a)) (q (w 0x29e34280790082 0x123c1e28d1b1e39 0x1a141fe83fb0d72 0x34406b84d6817b) (w 0xf142998dd3001a 0x190466040d187fe 0x41c0f380a681af 0x189421f80b6850b)))) (q (q (q (w 0xcc460281a11bf2 0xadc2e6825915ca 0x79c03c82850572 0x18da05bc1070ae6) (w 0x211c5af83e308a2 0x255c49b853110be 0xa163498859136e 0xddc2fa861f0b6d)) (q (w 0x2e3459486d101b2 0x22dc0fe856f0a2a 0x12fc84f828102ea 0x21644ab85731142) (w 0x179414142818d16 0xa0e6cd89eb0546 0xa163a582b50509 0x301405e862101a1))) (q (q (w 0xadc35184f7014e 0x17e412c86cb0da2 0x2dc192828504b6 0xd8c1b4888d03ce) (w 0x255c342857300d6 0x22dc2b781fd0296 0x28ac14188eb1476 0x1a2c42c89b710ae)) (q (w 0x29e1b0828111ce 0x85436585f90509 0x2fe41818d79058e 0x218c58b806b025a) (w 0x29c345885912ae 0x26dc140828311d6 0x1a2c42b8a2b10b2 0x7f43f240a791ce))))) (q (q (q (q (w 0x427c39f800d20e2 0x29c19988a1097e 0x182432f8c04817b 0x97c05b863305ea) (w 0x1edc5ff8c7b116e 0x1ac0968369111a 0x7f442f88470ae6 0x2f4199868b0ade)) (q (w 0x1ae053831706c2 0x3ac77182dd2139 0x26dc431875f0a2a 0x211c42b8a2b10b2) (w 0x128a05bc68b10be 0x36476d89ef07a2 0x191410a82f517fe 0x2fe418c8303057e))) (q (q (w 0x218c3af8b17025a 0x217c4238859136e 0x2dc03583330d16 0xa0c47581fd0ade) (w 0x26dc51580a7017a 0x239c345885910ae 0x6a403b868920b6 0x37ba035c8e111be)) (q (w 0x141c81340779cd6 0x21844e289e6814f 0x85c4a440b78d22 0x10da05ec3a10276) (w 0x182460240d197aa 0x4c00889fe8353 0x2a22008c99d10e6 0x32d482b8ff301ba)))) (q (q (q (w 0x27140eb89d1017a 0x1ce44308aef0022 0x382a009c68b10c6 0x97e27d850b0d8e) (w 0xffc140c7491b51 0x134c26b85790c9e 0x68c0d290d113aa 0x1a140ae8101021a)) (q (w 0xa163048f408507 0xd8c147cc0513e2 0x48c4bc836106d2 0x23ac359828302e2) (w 0x152c2ad84650a0e 0x22347158bd5204e 0x218c58b868902ca 0x217c4238861138a))) (q (q (w 0x28840f181cd0d1e 0xffc09e82808507 0x134c26b85790c9e 0x341c86889d50666) (w 0x3640af8101021a 0x1052140c6850d12 0x301422686091f6e 0xa8e1d784cf0156)) (q (w 0x2fcc23482431e05 0xe441518c9d07fe 0x219c35980950136 0xa0447542438286) (w 0xa3a140c3c91186 0x13e4282854b0ab6 0x2234403846515ee 0x90e03586b30486)))))) (q (q (q (q (q (w 0x1e2c7e18e791d0d 0x90c47585071bee 0xda41b18217001e 0x25e4399800d06c2) (w 0x1d8c43381230286 0x2c5c16086890502 0x21644db88630e72 0x217c4238861138a)) (q (w 0x1ac04a82830d1e 0xe140ff80308487 0x3194248800d0142 0x152c26984d5076e) (w 0x5840b390d102ca 0x21844e286850486 0x1ac04a82830d1e 0x32444aa40a191ce))) (q (q (w 0xcec19a899d1f22 0x9cc74384a50c82 0x22dc07b8509159e 0x1ce458b82c111ce) (w 0x28ac42c89b710c6 0x2394050868f10ae 0x5962298c9a8143 0x381457f8015156d)) (q (w 0x75c5ea81651c56 0x2714431873912ce 0x1a4c42c89b710c2 0x239200ac8a101e2) (w 0x14a050c0a1136a 0x138c79040538e26 0x61c29a83e509ee 0x1d1a0c3c68517a6)))) (q (q (q (w 0x5dc0078fc30902 0x2cec6cc812313aa 0x34a41ff848f2026 0xf920bbc2c10d0a) (w 0x13dc7b984a108f6 0x2fbc19e81770487 0x361c4db86851a0e 0x3e346a841778ae6)) (q (w 0x26242fc8df71f2e 0xd8c10b8fc31cf2 0x48c4bc873306c2 0x36407280f90ec6) (w 0x22dc44f82c102ee 0x1ce44ab8a2b108e 0x215c42f8479162e 0x1a2c475886310b2))) (q (q (w 0x15cc342868900a6 0x1ac050909f11ce 0x48c1948c2282ef 0x1abc69483ff2026) (w 0x9ce2b98d870d0a 0x90c13981cd1a19 0x61c4758479116e 0x26dc45080f10d0a)) (q (w 0x1ac0bb868f10b2 0x354a050c8e10142 0x2846eb41778902 0xa4c0fd800c8143) (w 0x61e4f681450286 0x2d6a121c7fb11d5 0x2bf417a8217057e 0x2f5c68f80d915fe))))) (q (q (q (q (w 0x4b44e88bd502ca 0x38ac431875f162e 0x16443458861138a 0x7f447284030452) (w 0x23ac12188e503ae 0x38dc1be421791ce 0x18ec85f849f0d9a 0xce45af8c8f207a)) (q (w 0x1f040f188b70682 0x152c44687b90f7e 0x409c633878915fe 0x38ac2c38bd502ca) (w 0x228425f8421039a 0x141c47386850792 0x236471580d08487 0x141c47383c903ae))) (q (q (w 0x26dc00282170486 0x215c515885912ae 0x23943458861138a 0x3466eb80a100d6) (w 0x85e0358053053d 0x79c1f78523211d 0x24e23980930d5e 0x44c0ae89df0019)) (q (w 0xaf4122415da13e 0x2e9c018822504f2 0x1dc40fd873f07be 0x5140c38593001a) (w 0x5743cb81710362 0x427c210817503d2 0x1a1445084bf012a 0x28410b806b0ae6)))) (q (q (q (w 0x18dc104890c8063 0x57630684551d46 0x14c457f85f70da1 0x253417a41759f2e) (w 0x5d468c83330802 0x15402b8afd02ba 0x2f5c68f815901b2 0x2234194812d1a1a)) (q (w 0x52c47583c90126 0x255c4db88630ebe 0x1a2c42f884710b2 0x15e2b781fd0bde) (w 0xce41a0840916bd 0x129431e847f207a 0x24e0758c8b0a2a 0x28ac0498057116d))) (q (q (w 0x216442b89b712ae 0x23ac47380310d16 0x15cc34280a1042e 0xc66eb806b01a2) (w 0x26dc4ab8b27217d 0xc447040578a0e 0x92402882928063 0x22bc053888880a3)) (q (w 0x1c7c306822080d7 0x1b342fb8bbd0c76 0x141c6f285310da2 0x1f0c57e409392ae) (w 0x2f044f88aff066a 0x2860e9816519b2 0x2c5c6808c1113a1 0x29e160868b10c6))))))))) (q (q (q (q (q (q (q (q (w 0x3362068c0d913a1 0xf04152415d83ba 0x12602485d50bb2 0x22dc446808f1491) (w 0x2dc4ee81d303b2 0x8741a6417591be 0x17d42ea86b30ce2 0x122c31c860911d6)) (q (w 0x237c22f8e9b016e 0x1a0c0248175054e 0x217c4238861138a 0x178c2d28ce10d1e) (w 0x12647288a10062 0x1d7c160812d1199 0xdc34788630e72 0x375c01885bb0092))) (q (q (w 0x193c7ed85b48093 0x1120bacbaf21a2 0x19d421140458e26 0x8240868f730bb2) (w 0x60439988b7113e 0x7fc0ba88eb0246 0x427c20e80450c02 0x218c58b85730d06)) (q (w 0x3384347886115de 0x10ca0bac5a50bc6 0x1c2c46641818246 0x3c459b8037003a) (w 0x16ec0ba88a1032e 0x218c39c875f0582 0x237c3478859136e 0xde6eb80490062)))) (q (q (q (w 0x17a43b9838b10b5 0x1264e1821f076a 0x2ac400681ff1175 0x7e41ff8259091e) (w 0x16942f487f50ce2 0x5d64e1821d043e 0x327445a8a0b07fd 0x61e1da85e9012a)) (q (w 0x1254691817511d5 0x22842f486830b4a 0xdc47281870d1e 0x380c47141978062) (w 0x320cbc19711ca 0x2e8430184910636 0x6c673b83b50d86 0xdc2f4819720b6))) (q (q (w 0x277201bc0310d12 0xb041808cff0376 0x65e3478863162e 0xbb20f3c5e90361) (w 0x7f42d88b1b0db2 0x5d20ffc5910b4a 0x17a434185a51a46 0x106c6d182ec82eb)) (q (w 0x15bc2d885b51636 0x85e2d285e303fa 0x16d42fa83770b8d 0x16940fe856f0b62) (w 0xcbc5ec87008443 0x7f40ff8ce11636 0x7fe2c885a50bc6 0x23aa112c2cb05dd))))) (q (q (q (q (w 0xc44f6818703fe 0x36946e04187806e 0xffc1ca85771b4e 0x7f42da8ce1065e) (w 0x178c2c886830b4a 0x23ac0188037030e 0x5d6475803102ea 0x61e28385e30441)) (q (w 0x9542bb83712171 0x106c30383ff04a6 0x15bc2d888c519c2 0xc42d285e303fa) (w 0x5d4360871d006e 0x257447141758d12 0xc40c3817503ff 0x1da0bac8e5006e))) (q (q (w 0x1da0c3c5730e26 0x1a0c38985911f36 0x48c2e840778ae6 0x2c5c17e830106c2) (w 0x1994104868f10c6 0xbd412382bf0cbe 0x9c413d83950046 0x16d458d841b0c0e)) (q (w 0x178c0fe856f0b62 0x79c03b80310b4a 0x5d401b80310ae6 0xde470868920b6) (w 0xda40a08c090eed 0x250c4bd85571eae 0x3745cb41418022 0x4b45ad8d1f1832)))) (q (q (q (w 0xb040eb89d11a8e 0x1a3c431875f162e 0xe8458641758b76 0x8865af907883cf) (w 0xa0c121c0911119 0x9ce2a8849284ab 0x386c49b81e7087a 0x7bc4ff42798a0e)) (q (w 0x161c6e689f11bc6 0x71c0b28e2b17aa 0x3fd41b183690376 0x1cec43089c51d9e) (w 0xb043498863162e 0x1a720ddc03711ce 0x1354269865d072e 0x6ec472427b8d0a))) (q (q (w 0xa06091827a8377 0x6ec2b9828f9fea 0x1a444318b1710ae 0x1447188e7006e) (w 0x1c4c26e8bd28377 0xa8e0f18c84853f 0x3e62152ce791001 0x1ce468382d5093a)) (q (w 0x1a4c4308aef10c6 0xf0400642b58582 0xae61ff8d1b199a 0xfec04f81b30545) (w 0x89c44688990572 0x22dc09186b30d12 0x4dc57e8aff084e 0x27bc12883150632)))))) (q (q (q (q (q (w 0x13e428282b50666 0x764245898b09ee 0x277422f8197039a 0x21844e281bb07b6) (w 0x2c5c39d885f108e 0xdc160869310c6 0x89c14188b68367 0x6cc46f89cb1276)) (q (w 0x6ce01b81bb0d12 0x38ac0f8845f0e3d 0x27fc2528e970916 0x26dc07b850903a6) (w 0x1cec43089c510b2 0xb043498863162e 0xffc35c82b88507 0xa0c0d988ea8573))) (q (q (w 0x95446f41b3806e 0x9563448227116e 0x122c229845b1a31 0x218c58b873b016e) (w 0x23ec1608861138a 0x21644db85071d2e 0xdc0d980b78d26 0x1e2c3ee81788367)) (q (w 0x341c1528de30936 0x1f2c0bb8afc857b 0xaf419b86c50f16 0xaac1b4858e82ef) (w 0x2c5c42f820b0516 0xaf6160869310c6 0x3a5c57e90c70f15 0x215c39d82bd02ee)))) (q (q (q (w 0x23ec42c89b7162e 0x1a4c4318739189a 0x6cc47241778582 0x398424c83d28367) (w 0x20c457f87e11f02 0x4dc3908afd0e56 0x13e44f782510632 0x117c0cb848b056a)) (q (w 0x271457788570b76 0x23ec42f884710c2 0x1a4c4318b170e76 0x65e15e82830582) (w 0x6ec1418af704aa 0xdc3498861138a 0x15dc1ff84010a96 0xdc05b81b30af2))) (q (q (w 0x2bca00ac01511ca 0x2de7bd877f024e 0x6c200ac01511c9 0x5dc47541b18bc2) (w 0x6ec02285bb006e 0x2adc7ca4015802a 0x238a022cf7b016e 0xc9200ac005002a)) (q (w 0xa6c12c823103da 0xd840d440b78412 0x218c58b83031d4a 0xa040bbc2110d26) (w 0x239c34988570d66 0x8a469e88b68353 0x152c6cb8ea70b22 0x239447581a90367))))) (q (q (q (q (w 0x2f1a0d4c015006e 0x27943ca8e710556 0x6ee0b28e2b17aa 0x3be405b8c450279) (w 0x18242fa86490dce 0x1acc3428e9b0c72 0x41e205bc45f0b22 0x3adc60285050c12)) (q (w 0xae2128c36106c6 0x22dc114813d0232 0x6f41a685828233 0xa6c17a83030b52) (w 0x136c2ee86650412 0x186c1dd8ce10c92 0xaac15882510232 0x78c69e81bb016e))) (q (q (w 0x1a242d284e9111a 0x1e1458b86b30dd6 0x21844e28aef10c6 0xdc349885f108e) (w 0x1a142c881a90b76 0x22dc08788eb0452 0x237c00a88e508be 0xac41288daa8233)) (q (w 0x1acc2d280b70556 0x27144318785162e 0x1a4c42f884710c2 0x23ac11481a9006e) (w 0x237c22f88b7021e 0x3c091801511ca 0x4640a18145001a 0x3274330879c816f)))) (q (q (q (w 0xed4605841d116a 0x6a400a88eb016e 0x327404383fe816f 0x4661da841d116a) (w 0x1524446845f11be 0x2dc28481d31342 0x23943498861138a 0x23ac47281b30352)) (q (w 0x2f5462940b7802a 0x1d7c0d4ce2b02ca 0x1a4c43089c510c6 0x22840eb80370367) (w 0x3e7205bc8e5016e 0x5440a983010592 0x3b5c3bf806300b2 0x26dc4318785162e))) (q (q (w 0x18e108869310b2 0x33f20a8c8670155 0x1944858839716fe 0x237c44680910422) (w 0x1a14226845f08ca 0x28ac4318b170a0e 0x54e01b868b10ae 0x98472f8ebd1cb1)) (q (w 0x3b5c31581988377 0xf401c8ea50602 0x42c485f8c2f0376 0x54c1e382110ca2) (w 0x26dc4ab8a2b108e 0x215c42f8b170f0a 0x1c74345886310b2 0x54344814b11ce))))))) (q (q (q (q (q (q (w 0x141c36080370d0a 0x27140d44153816e 0x1cf2128c75f0377 0x3b5c061803d029e) (w 0x18a43178ea507ea 0x33f46178ac31e16 0x141c10890b1217e 0x2c5c232845b08be)) (q (w 0x255c4db88630f0a 0x1a3c42b8a2b10b2 0x2d8406f8388807b 0xf44558035182a) (w 0x117c22d875f136e 0x152443188590856 0x141c342868f1932 0x160c75b8efc806b))) (q (q (w 0x53c229803c829f 0x2c5c34288ab0422 0x1a3c43089c510c6 0x54c01a81d70a0e) (w 0x54201ac0b7006e 0x160c46f844d0122 0x43c04f89c51c36 0x1a2c45b888d10c2)) (q (w 0x152c28381d303b2 0x365c64c850d039a 0x5401a854b0af2 0x223201ac0b70a0e) (w 0x117c23288df0232 0xd405b85070a92 0x129431788d6807b 0x26dc22f85070586)))) (q (q (q (w 0x1daa08cc68b10b2 0x2a34617803300e6 0x30944e1861d0412 0x319c3b787410232) (w 0x119464c842b0aa2 0x21844e288630f0a 0x152422f88a30d16 0x2dc01a803d0a0e)) (q (w 0xdc0d98037002a 0x42fc23f8118807b 0x114c3498859136e 0x39bc35886c880e7) (w 0x3adc2ad8bbb05fe 0x2c5c0de8551029e 0x211c42c895710c6 0x21844e2858310be))) (q (q (w 0x46628386850d26 0x107445a80290155 0x3644a0809110ce 0x119403988df111a) (w 0x1c7408c844d08be 0x2dc36080370d12 0xa601e81cd006a 0xbfc1638ee10331)) (q (w 0x15442ad81bd1cde 0x2c5c2c1814f1d6e 0x271442c895710c6 0x1a4c42f884710c2) (w 0x21b41bb8cfc8157 0x30bc546803307d6 0x30942f082090c3a 0x1a4c43187851386))))) (q (q (q (q (w 0x114c22d80731146 0x1ac055844d08be 0x1a4c43089c50d82 0xf4014806b8a0e) (w 0xa605b8037006a 0xa601481d70079 0x216a01ec5071931 0x22341da8867010e)) (q (w 0x119403980d911be 0x21844e28e1b0b06 0x141c01e81cd0d16 0x1aa01ecd970a96) (w 0xf440b858703ae 0x141c01a80290a96 0x3c9a014c0b7006e 0x3a940ac87cd0c1a))) (q (q (w 0x2f5c096872d211a 0x218c3af8c1516c2 0xa447240358d16 0xf615880628053) (w 0x3a948318b1516bd 0x6fc1b181b70c7e 0x21645a48b5b025a 0x8443458863162e)) (q (w 0x1b74382403d807a 0x18e32f82cb117a 0x136c104809d15e1 0x198c33282cb16b6) (w 0x1e2a035c685057e 0x1ce6d5836306d2 0x186c35d832d1809 0x6d40d68f730312)))) (q (q (q (w 0x1e04d80070ae6 0x197435c8b1107fd 0x18741508c04810f 0x20c04d80070b9a) (w 0x21c089909f0ae6 0x22d41ff40078256 0x1dc14f40879cee 0x239c77a88de8157)) (q (w 0xa5c78340b78566 0x2747428441154a 0x223413d80830136 0x14741ff80b711ce) (w 0x1a34431878510ae 0x43c756800d0256 0xf3204ed09f0ae6 0x42340bb83970cba))) (q (q (w 0x48c47381198ae6 0x427c087809d0e86 0x53e27988de813b 0x274003888d010e) (w 0x3409580370d0a 0x15cc00a810f1d5a 0x982003c029213e 0x128475280f50c1e)) (q (w 0x9ec28a90b10246 0x237c45b80bd0422 0x218c58b868511ce 0x28ac42c8957136e) (w 0x8d204ec68d10ae 0x9840fb8bdb00ba 0xda451f876901c6 0x48c170903300e6)))))) (q (q (q (q (q (w 0x53c446808302da 0x22dc28a83390682 0x1074007811311be 0x1e1458b8685013a) (w 0x21644ab89b710c6 0x48c08c40838d1a 0x1a3442b857304f6 0x22c60983fe813b)) (q (w 0x10741da8e77116a 0x15cc041809d11ce 0x18ac01c8ed68107 0x3c3c585c515fa) (w 0xda432182c90332 0xc0c4a48301001a 0xce41a08123028a 0x22dc108827b0a2a))) (q (q (w 0x218c3c28b1711ce 0x215c515885912ae 0x1c04140398d1a 0x5401b80ab11d6) (w 0x235444a40078052 0x14c05b860906c2 0x5403b89eb1b36 0xdc34688630f0a)) (q (w 0x14e014800703d2 0x20e0f4814f1119 0x31b40458de90ee1 0x44c04183b51cee) (w 0x14c4758039083a 0xdc342800703ca 0xa484f80150ae6 0x15bc1a7827c800f)))) (q (q (q (w 0x186c1dd87928073 0x361c04340538ae6 0x21e2f38b1a8107 0x84401a90b10079) (w 0x12ec45088eb11ce 0x215c5158863162e 0xdc2b986850d1a 0xd600380290b36)) (q (w 0x228409687b7116d 0x239a01ac035000e 0x41c3fe403d813a 0x3dcc00582b8813b) (w 0x2282005c57300a6 0x1f947364053800e 0x41c76d83c10246 0x11c421240ab85da))) (q (q (w 0x3dcc1ff82f10342 0x16ac1658331030a 0x196c30d87030b52 0x8242ee85d915e2) (w 0x2ac0f68201046a 0x15bc2d2806f0d0a 0x1ac4b18234816f 0xc2c57881070412)) (q (w 0x15bc2d28349069e 0x2f616586bc80d7 0x8240218af10082 0x3c3c11a800b054e) (w 0x2dc0f68201040a 0x223403580ab013a 0x1bc2d2856f09d2 0xc4c02988df0c32))))) (q (q (q (q (w 0x2c5c2b9857b0d0a 0x2bbc43187850ebe 0x1a3442f884710c2 0x540148035006e) (w 0x15cc04180070d12 0x602005c0350052 0x3ac64581570c32 0x1bc47588b70af6)) (q (w 0x21644db88630ebe 0x2c45080770d1a 0x1c00a8029006a 0x2152005c8df006e) (w 0x10c006801f0042 0xc4c2cb841907d2 0x134c2488de907fe 0xed43618e77116a))) (q (q (w 0xdc34480350016 0x1c0148573002a 0x228428f88de8017 0x1e01b80070016) (w 0x6c401b803d0051 0x144718029000e 0xb24240884e800f 0x564a281988017)) (q (w 0x2bfa00fcff30a89 0x37457e872d165a 0xb7c0ac8c2300b2 0xc440b288630ebe) (w 0x863498861138a 0x82014c50b17e9 0xb7c0b28311033e 0x271401488630ebe)))) (q (q (q (w 0x860eb869310c2 0x1a144f58449030d 0xb04378909a806b 0xde34688630e72) (w 0x1cca003c00711c1 0x212454f88690456 0x18e430486c70c9a 0x1ce43c28b171d36)) (q (w 0x211c4308aef10c6 0xf622f868d10be 0x8bc4f88f8d163d 0x21244ff8bef0d8e) (w 0x217c423886115de 0x218c39c82c1189a 0x10628584fb0d1a 0x1cc11687bd06fd))) (q (q (w 0x10407e81370e66 0x4405085a5007a 0x313458b873b15de 0xaf443187390582) (w 0x271422f848b0a16 0x278a01ec68d10c2 0x4dc46d81f1185e 0x1e147678ff50422)) (q (w 0x2c5c160873b0e72 0x55c1b18c468083 0x10e0968d4700e6 0x3e32029c635133d) (w 0x27f41d5848b0d8e 0x1ffc10c87c1160a 0x3024261878b0f22 0x6345ac8ff516ee)))))))) (q (q (q (q (q (q (w 0x4fc2ab82bd09fa 0x21844e288571286 0x2c5c5f8885f108e 0x1a3c4318739189a) (w 0x121452840598582 0x82c41d840b1c12 0x18e47c580ff185a 0x41943bf8f2b204a)) (q (w 0x2d6422f8d4900de 0x1e2a035c943026a 0xda41b1873b054a 0x30c18040778582) (w 0xb0462640838592 0x2dcc13486c8813b 0x2ae19b8c028143 0x45c36d80470fd5))) (q (q (w 0x358c3fc40478d6e 0x2de24486850f8a 0x106c683833320b9 0x14dc6a684af01b2) (w 0x48c80340c38ce6 0x365c26a80b701fb 0x1c24486850186 0x27b402340b78d66)) (q (w 0x218c58b8739016e 0x1a14344871d0d26 0x3f426a40c3800e 0x1c2448685016a) (w 0x5b40a1896881fb 0x23c5048111013e 0x7340e9888d116e 0x35c447288df1be6)))) (q (q (q (w 0x3f42a58d970af2 0x218c4308b17138a 0x30c003851d0d1e 0x11140178808811f) (w 0x365c1ff87c51ac6 0x45c4f68419131e 0x30c04785df0d6e 0x1c24486850a3a)) (q (w 0x1c3a017c007004a 0x12b41b080a7050a 0x218c58b812d1a8e 0x1a14347885f108e) (w 0x4445088e70d66 0x218c39c886115de 0x239446f845f0d1e 0x14346b84011805e))) (q (q (w 0xbc47280110a96 0x307c3048f428023 0x1b041b08a9d0e1e 0x23e2a584df0d66) (w 0x2adc26d89d315fd 0x3f5c07f409f8246 0x5540478c1f1796 0x117c360812d20ae)) (q (w 0x194047cae109be 0x32d42a5819d00b6 0x1c2448685092e 0x117c344871d0022) (w 0x1d7c58b88e511be 0x211c43089c510c6 0xbc450869310be 0xbc47288a103ae))))) (q (q (q (q (w 0x1e4042800c814f 0x4400988ea80f3 0x228446f88e511ce 0xb243f14011805e) (w 0x2eec8168083018e 0xf4c04f8aff1a1a 0x22dc32383771912 0x37bc4758ff30a1e)) (q (w 0x67403280110b96 0x2b842a584df09ee 0x1c2448685196a 0x237c22f88e7014e) (w 0x218c58b885911ca 0x1a4c43089c515de 0x22840eb802f1142 0x1342008c02f11ca))) (q (q (w 0x1a146bb8d97019a 0x2041f440138912 0x282410189d5001a 0x122435a877b0efa) (w 0x2932032c3ff0702 0x22844fd88b701a2 0xffc03288eb11ca 0x251c009871d1166)) (q (w 0x1c344802f0022 0x30141c984288023 0x218c58b897906c2 0x1a2c84f8a55001a) (w 0x3d4c09190711142 0x1f1424484a7088a 0x32017c685000e 0xbc450909f1226)))) (q (q (q (w 0x1c244801120e2 0x19622f848a805f 0x374243817f0191 0xcdc4738fc313e2) (w 0x1a8c6f089890a56 0xd841438c050c96 0x12d416089790e66 0xe5c2138f530246)) (q (w 0x2184577875f162e 0x218c42c895711d6 0x1f142228e3b0d26 0x4424484a70d0a) (w 0x20e46f8007005e 0x1f1c46786a71615 0x51c06082cd03fa 0xf4c1eb845911d6))) (q (q (w 0xd7c1bb814b092e 0x255c24484b309ee 0x1a4c4308aef10b2 0x20c36b88df0b96) (w 0x1f141cb84451c76 0x447a984a720e2 0xbc00384890d0a 0x1c26c8010805f)) (q (w 0x3e4c6844011805e 0x19cc244841d1a9e 0x22840ba8010805f 0x4448c841c8107) (w 0x20e4728083000e 0x291c6138ba30b69 0x82441b40858bc6 0x48c4bc873306c2)))))) (q (q (q (w 0x1a1430d83bb09b6 0x340a04fc0070912 0x21435c84f501aa 0x1c33b84890d0a) (w 0x12245888ca50b4a 0x1ce400380830022 0x2282041c68d10c6 0xbe0038011005e)) (q (w 0x107403181fb0cfd 0x1c74450868513da 0x440038689005e 0x16c047402f8106) (w 0x75c68f8159196a 0x2c5c0038497025a 0x21844e288630ebe 0x2394349885f108e))) (w 0x44625868511be 0x18e003802f0106 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(2,8120885333),(3,17114497145),(4,2040039),(5,1860053722890674195),(8,9408875427566386618408),(9,1148557007630541001),(10,7707625162204890013832922853056516),(15,871547570167767815652068655136),(16,4612231007312170786841),(18,14295834777),(19,9445881507354093265041),(20,1585335794821341216),(21,114859316620756203868667949),(22,77380661420849021262217415),(23,77077286141694954663378968),(24,1148544363044741160),(26,9408979022453115904150),(27,4464350779160366653446),(28,801735851965055028),(29,170428463489031),(30,40878446416526190034095102980067237912),(31,381130707786696944611212244686591058165778),(32,1950115267057385513),(33,767607451119861847218169380868),(34,402940847949755285124471458068355837272068),(35,636377653827542561888771711028),(36,1040449724912705576),(37,124826276785102179809828868),(40,70126183936239890450153512),(41,500944828099358587820077307203751124475912),(43,15385147560759206051860),(44,309521583406448620907595636760),(49,77078356061862283671707688),(50,12987052816778924728373),(53,1405457136852568888945455656619746317173856036211796693654862150467609),(56,59489890207579233004888689873069998096),(57,14611217446454457188356),(58,139102516093015),(59,6288309573888215852482260778688516),(60,80274080735272),(61,932355636938809479),(62,84121834545192),(64,110510113611816),(65,9408839394914768166952),(67,4949482411549683983873408609984564),(68,84121834528808),(70,110510717607976),(73,69293270692442990413374057413527879684),(74,110511187370024),(75,117111478526099),(76,15089778950056423038980),(78,1387177408263987241),(79,767599901901331882429826146357),(80,14020088513051010760749),(81,968391031362994228),(84,62871780364736985262334092),(85,1711436584052023349),(86,54500599397502455747529273178922745862),(87,3320765255824324280364),(88,130869171668525777130995720),(90,77380661330763833568460990),(91,6288309625274573714553017897787445),(92,828760198239789108),(93,103374595022301687643021337),(94,74357940935341591244529716),(95,108206793509464240462487575),(98,77380661398322226495414472),(101,9408960997607634895005),(103,77078208528443739909718206),(105,29319845686869884097708052),(107,1612345297018150985),(125,111225234048561959288504336),(126,6288180879509639448748240730529845),(129,84122639949876),(130,7140101464689898725333144715919385),(132,1860043277463117903),(133,117107988783156),(135,86321931657268),(137,84122639835188),(139,117108257234996),(141,117108525670534),(142,117108525670452),(143,117107988668468),(144,702645114753835061),(146,1062190940680626171006328971284),(148,4612231007314452742169),(153,8701463234296048960194611979108358),(158,139103053660317),(160,562200974789527107962271149270305132159016),(164,1069609513861943332197833637917),(166,38388006922706997457100825),(174,1585320400315981849),(178,193520556695584),(180,8523538517),(181,1121520016971981000),(188,1860055372158091323),(193,9408825884122061283485),(200,1477220814515675153),(202,544986685759561757),(203,4685543664146863736780576885481513),(204,1711436585126035507),(205,37782068079683264107937804),(206,62644859323837023775022166175402631176),(212,106395802739664540573892633),(215,1144041313375166610),(220,37481164984043435765342261),(221,129667624767246152186986521),(224,170427859386395),(225,136901613223976),(228,15385147558008749203492),(229,15827729787694776270870),(232,123155772473377),(234,8302034749398522765457),(243,12101528036446298251271),(245,139102583955577),(252,1139538264241578024),(254,11073388584),(255,14362312789),(259,75263749797780328735481897),(265,103374595022295089633804310),(267,76170849986356776333115432),(269,96218475716648),(270,127005338427432),(271,127004801294376),(272,7464233774406718119660487948222508),(273,1013428127953371161),(274,9002857887516893413428),(275,136351857418281),(276,139100904914972),(284,9445746396616157536401),(285,14124528214732862243056539596235096068),(286,1697926885419909167),(287,572025879065436185),(288,1121466134592659481),(289,110511187370000),(290,6789194543930004275240),(291,8560081975006121230376),(292,8560118003803140194344),(293,8560118009300832550952),(294,8560118009300698333224),(295,1148557009912512713),(296,130882047716594746808074265),(299,1135044003818283033),(303,7464236250287055003387064060690476),(304,7707625162205886110979209098739716),(307,1697926886896082989),(309,9445872477611964604468),(311,1139547611433074913),(313,56494157449826894704814126735041142790),(314,123624766480036293507194898),(315,75264192578192593797718148),(316,517287690648472392452808653541583155011625),(321,4464548961734367715357),(324,170427658133519),(325,66527902998575),(326,7261865240304031155979034317627412),(327,1022632173609583635741276545065),(328,126941269622481847775969294),(329,70126183868674899044253736),(330,12819341489),(334,210015244525627),(335,9408979014756534509728),(337,66498484090637877402304657),(340,12101501001654058950673),(343,139103052759068),(347,97318524297256),(349,3579078225696647258134),(354,130869356158488910946820100),(357,12550823988),(359,1139527817203261573),(360,77380439947316950917095584),(361,9408843900169972523205),(365,37782326446705681499455508),(368,940928126220009526365092233220),(369,42540468488704678120736752740846436404),(370,139102583201876),(371,103916265185332),(372,16980295892),(373,140204444491995),(374,846777896022474804),(377,9002839868169239298100),(378,9002857882567748780084),(379,42540468506038256928235708114837667893),(380,1261055727976554521),(381,15237506057473788264511),(386,572025879065714726),(387,77380661434361468606406869),(388,562979092425809942),(391,101715026550825),(392,1585335794821455904),(396,170428396429334),(398,13909844948900301824041),(400,14020088496555383365692),(401,1878070867628875802),(403,3800421132488621236246),(404,9663946777),(405,1148557009912316124),(407,1139538264241840292),(412,1711436584052023325),(416,1711436584051908637),(417,139104127500494),(421,1144041313375207625),(424,572025877857476637),(425,139100905775156),(426,1153058409375523029),(427,38388006922706997926920272),(428,15385147560757058314260),(429,1661854653530554376),(435,210015244501051),(439,210015244730415),(441,1531339877487509524),(442,1148554810553540792),(455,8744716073670656098356),(463,812186593374775202268605653062),(470,812187196989031197201966637124),(472,309514329408777521576945041428),(476,122112871358262059798306820),(478,999917328669024391),(479,1844845557902167146504),(481,1112490274037334068),(483,1657381293090267177),(487,1098996520873787525),(490,29319845655349634978226196),(494,4464296731016297611281),(496,572013784034877465),(498,9076811512392852299977),(499,8560248631284561641524),(501,70126220870269782511984775),(505,572013784035098656),(506,1612349146650951721),(507,224306412503116),(508,1477288986183016518),(514,1657384043413102665),(515,1040471),(516,1711436586065436741),(518,126035128804232467466305562),(520,69825498578969),(521,633901168695811224612172939479),(526,1040453574142926980),(528,7933005276386017091636),(529,76170886807767536089759877),(534,1062190941566178007024063127581),(535,1720444885033148487),(536,12101564055897871294532),(540,124825391327871997196181518),(545,1040451924875976851),(547,14228119639),(549,15385147560759608909850),(558,1121514518205374516),(563,990911779084845262),(565,8302025743298712567953),(566,1139547610023649481),(567,37783396411919995588902941),(581,12987052816778924785717),(596,8486186890872299528216),(597,767615916330901926714271907865),(600,120960574849172),(603,119860794826897),(604,1130537661654278292),(606,1720444884026368059),(607,101708315557912),(608,626472017819337763989004935221),(610,1540298698364862486),(613,9076843046387410673871),(614,9408961009154117541940),(617,122060220711062),(620,123709488275657),(622,9445881507353758130336),(624,8264825944947502260245),(626,126035018123768025208995866),(628,911223011752837800407041646609),(629,77380513734292146445017295),(631,572023679639691296),(632,1013428127953821748),(633,1107952033685905425),(638,170430141259829),(641,2535531480880623379406947543465988),(652,4612122917624860950560),(653,2140043011473245519876),(654,1148544363515273416),(656,1860056473280094255),(658,1589823999675252804),(659,136903627317288),(660,9371648620262064889941),(671,14094969866804146077743),(673,954848889419759649),(675,114860054490519153861533704),(676,544988887400448032),(678,5755929139880283783188),(695,2007092),(703,6936816843473492692218193844944900),(720,631419546256495281921452195974),(721,26106183779),(729,129757942939812),(732,767561209891769560786784108550),(735,968343746994036789),(736,5192928282312287594472423474921662),(741,16443416628),(742,103915527053364),(743,93394131715169874986106921),(747,767597181855171776100193656857),(749,959382182505422900),(751,968391031027605556),(753,15638257704),(754,139100905914420),(758,16712015912),(759,15638011944),(760,136904835670056),(761,1720444883556851799),(765,61147063894978577734055766905736708100),(766,4575283464425022373937),(779,128462463042712374295805999),(783,1022418281489924148),(785,959379983817744517),(787,1139527817807241268),(812,1585336894333091869),(819,77380587498732847335899188),(823,1139542110049198132),(828,1153058408234164276),(829,9335065929424986906676),(842,1261030437329993735),(845,9445854496201219711028),(846,1022615550695096493853028958249),(847,140754200363192),(848,1148557009912299708),(859,990910129816936500),(863,1153060607525888052),(871,1121513415471693864),(873,6789122479187865673780),(874,1153060607123234868),(880,1720444884832018526),(882,1153060608667254972),(884,1540284404713701401),(886,1112492474402897972),(887,27808430027330176501858324),(890,1720444882952626235),(892,4686036001306805059625),(893,15384998935372755279892),(894,3579091711206292111377),(895,74659729605326637284753460),(899,9334881253798960111668),(902,1044959372659728548),(913,1769943792292634630),(914,29319661241973535297241117),(915,1139527816062410804),(916,77380661402825823907708981),(919,73752776990707732131659828),(920,15385147558008749203476),(921,170427859386390),(922,9445881522749001294014),(923,860291444220592181),(924,3547445),(925,170427658084359),(927,6936804518167793008680),(930,990911779219087566),(933,213858904293420),(934,216057927548972),(935,8486511150048356261961),(936,76775866388575340004229286),(937,93096586305253282469953589),(940,136905707946024),(942,3514649),(943,3547417),(944,5756068781163868618805),(945,74960817127884703157878837),(947,9002839860471919697972),(948,3252517),(949,89471283784231328468238340),(954,3252519),(955,30829305680793252013326340),(956,120960574447668),(960,3481897),(962,3547433),(963,8560307180824805031988),(965,217707194990636),(966,7822320292946741272648),(967,222105241501740),(968,224854020571180),(970,222657145061452),(973,24181209932196912868540424),(977,1477234008990990404),(978,2548009),(980,3137847),(983,4686036005155095838768),(984,1261023840260243464),(986,1153060607593136285),(988,3350845),(989,572025880273862764),(992,3252551),(994,1108007568553976006),(995,6652853204595065713311854167736329),(997,26643054691),(1001,140754200109240),(1002,1139527817807241369),(1003,272377942061635888737165819929),(1004,1878069772278399068),(1005,8560307161585163599924),(1007,1333088032106160145),(1011,12618036865013211799571),(1014,4612100396326377136148),(1016,4612068869479718101021),(1019,1153060609606656157),(1022,846777894948618292),(1023,767549120633573417244084707346),(1025,2535556245424397278222462065426464),(1026,1013430326977044532),(1029,27203967239142594794635270),(1030,12101501001654193168401),(1036,118211795779605),(1038,69827377684533),(1039,140202833862860),(1040,1121514518138265747),(1041,170432825843765),(1042,38388006922701498757808169),(1043,9003024534996757225625),(1044,3449191),(1045,3481959),(1049,1589839394113216572),(1050,572013784035156041),(1052,14020088505352818434077),(1054,1315075283132653589),(1055,10330568523584135995417),(1057,9335020892328060756020),(1058,238047824478228),(1059,3481969),(1060,66524480446484),(1062,1265571975679049776),(1065,14647106647829904506884),(1066,950360687451996212),(1070,1139547610023633044),(1074,222657480679500),(1075,7933005263191407755399),(1077,69827109330969),(1078,3136320334185749331972),(1080,3579060196456140087321),(1081,1477234008990973960),(1082,10268344392),(1083,74959304463343812181368885),(1085,69827377963105),(1086,27808430103891370167156756),(1093,2039910),(1095,959370085729984564),(1099,9187478466036428816584),(1103,123705863905308),(1107,886467830881747137868582928404),(1122,1044959371517657128),(1124,6003801232325301116458804116078600),(1125,115464517409335317105287176),(1127,7859159749997756579892),(1128,122416283436329223074136068),(1129,1927610466415919174),(1132,1585320401323024416),(1133,283750966988161028),(1134,3210116313280722411545),(1152,4990005140187388196255666880643097),(1155,2069016245399113288403397306892294),(1157,140204443901992),(1159,1144031967324389497),(1161,968391028141760564),(1162,74357424376964631934189702),(1164,127007888285736),(1165,93701123101156763748442153),(1168,9076766475296462413959),(1170,12618036868861838114889),(1171,69827109437465),(1172,84122438606985),(1173,240188780772654411993527296020),(1174,309514329740841444447195701270),(1176,210015244755038),(1177,572025880273231895),(1178,1753215),(1179,14021056788617746817097),(1180,1720444882952806462),(1181,110511187443849),(1182,11363433067675876794373),(1183,75263896984381566600257561),(1185,3383639),(1186,37782953514402599168942084),(1187,1148536116775346377),(1189,3383607),(1191,154485544861718),(1192,2287634973514098982932),(1193,63140865403070347547829645467779039260),(1195,3416445),(1196,37782916796576829731733536),(1197,1950115267057360918),(1198,8322211925),(1199,10330613578271906013204),(1200,572017632728227881),(1202,69825901010985),(1205,140204713124072),(1206,1720545490481430550),(1207,1144000075715584033),(1208,1144041313375166617),(1209,9187478466036428349572),(1210,37782953690066626284044334),(1211,9445872513348978516116),(1212,170428463489046),(1213,170430141284405),(1214,1148557009912430812),(1215,572013783833829449),(1216,31133234447846165530746900),(1217,1148539965200285846),(1218,3383679),(1219,572025878327517244),(1220,1711436586065240109),(1222,11363757328498918924313),(1223,7859002107516982558760),(1224,101715094208552),(1225,9445854497302811967528),(1226,141304224751712),(1227,141303955292256),(1228,1153060609405583580),(1229,1720444884831682607),(1230,169329421623301),(1233,141304358969468),(1234,141303955308668),(1235,517283698603256931044871857372156026798124),(1236,9187586551327168593960),(1237,4686022490508124356633),(1238,1153058410315186389),(1239,15827698275141298602004),(1240,141295700902008),(1241,940872817863762157630843633692),(1243,3416405),(1244,29319919527918515348176916),(1245,15637348392),(1246,15636955176),(1247,544975689837969433),(1248,29319919527919614859722784),(1250,3514721),(1251,15827743316089871400992),(1252,309514329408655926586499080214),(1253,1040449724912705683),(1254,101712878960664),(1255,1139547611433017528),(1258,968384434159108228),(1259,1012734087484126712123477106709),(1261,5679683822625112160228870109429768),(1262,37481164957015240125882400),(1265,169328347742228),(1268,31133418946815949248544841),(1270,101715093651496),(1271,202315508719661),(1272,3320765255823988736044),(1273,1153058410180829368),(1274,1148557009912398008),(1276,77380587570808036982833302),(1278,66524480446500),(1279,66524010545172),(1280,1121517267924459668),(1281,4685936917165052960809),(1282,1139527817807241364),(1284,121510330744989),(1285,1044947826982305928),(1286,3416373),(1287,1153060607593439420),(1288,136901614051380),(1291,7674552683927042113669),(1292,959379434061930643),(1293,945888956936517634263725096980),(1294,29319845709414273399390228),(1295,3514709),(1298,88521223381088),(1299,3449209),(1300,436896997510029337),(1301,3383655),(1302,1720444883154198590),(1305,436896998315434009),(1306,4685968442363652587568),(1308,8377269068686499480202566817071126),(1310,10469777441),(1311,12544348966810663755796),(1312,37783433305389451108917273),(1313,1108003719926767639),(1315,119861063303365),(1317,31133418946813199529541654),(1321,117112082866324),(1322,117108257235078),(1323,7416311777694326096017),(1326,12101482989454908489736),(1327,9298258019017209553092),(1328,1099005867595538637),(1329,4686035998007800537108),(1331,64987179291706597158600849),(1333,7416419867934143488133),(1334,138554371514557),(1336,1013431426824708302),(1337,85770296074293),(1339,1860056472005361705),(1340,38387896242240905932324934),(1341,3449161),(1343,3579082721602243395592),(1344,609131486839280781825302331417),(1347,1396172515172589609),(1351,3320792278522472734724),(1352,9298258019017209512132),(1356,37783433305410893599178784),(1357,154484739457046),(1358,1261060126694121492),(1360,178676679950412),(1363,1481734860644581396),(1371,218254736023556),(1374,3514711),(1375,2878034374362090676251),(1377,3320765255824928448516),(1379,572025880273756245),(1384,1396185710385864745),(1386,9076870067985173766183),(1389,140754200477928),(1390,1153058410315030712),(1391,37783433354950489835978772),(1392,1585320401322975264),(1393,1860034479557951510),(1394,140204578291884),(1395,1121531562716471480),(1396,3800466176182281740329),(1399,3514697),(1402,3468402264857574031380),(1406,218254266122244),(1407,217709342736460),(1408,1535771458297954312),(1410,224306882363473),(1416,1040455223410835663),(1417,1950141653927010324),(1419,3547447),(1420,9664471073),(1421,73753035303672658330419349),(1422,1153060607928680605),(1424,12101501001654193168409),(1425,1387155418031357977),(1426,170432825442329),(1429,4058770138308480204832),(1433,29319845686869884097691656),(1434,1720444883154100286),(1435,11363577184513824161817),(1439,3481929),(1441,1400689310013571110),(1442,8117414155484079988869),(1443,572010484694687769),(1445,85768416796697),(1446,1697926884815781926),(1447,2287567419519688425480),(1448,31133049971380634846961684),(1449,3210102802481169088534),(1452,1540284404982276118),(1454,38387490413869084560539692),(1455,4095641104608263618604),(1457,12618969113984703545351),(1458,828754151395762311),(1460,828750302635278469),(1461,117107921231941),(1466,4464575984433589985302),(1467,66526762426438),(1468,4464575988282216226838),(1469,1477231810236194886),(1470,3800466178931396591689),(1474,954848886466486293),(1476,1035944471051493460),(1480,10330361346456203501573),(1484,54503297279883446703684443379410870293),(1490,1143993478645424169),(1491,138551150108828),(1495,1148541614467727510),(1496,572023680042082326),(1497,684626311486185496),(1499,9664077865),(1500,1720444885033402430),(1505,153938137653268),(1506,1720545490481430553),(1508,4058720597062371901472),(1509,170428463259667),(1511,12987079838376621506589),(1512,12987079838376621940768),(1517,2140020493476518051844),(1518,3394583749617892139028),(1519,1612345298024710185),(1520,210015244632161),(1524,1148557009912176828),(1525,1148536116574019785),(1526,1823973793681547270),(1527,1387177408666705940),(1528,1396163716596441095),(1531,10330505466592283009046),(1532,170428463464473),(1536,940872212773663045762414903324),(1547,544983385345523720),(1548,544953148775776264),(1550,126035017979635242799349789),(1553,544953148775776276),(1556,6287762396230233434063541922668565),(1557,12101424440460527869977),(1561,8782498778084036304985051952726020),(1562,14508622630536774728974344),(1563,4464440867097980248089),(1565,118203875909655),(1567,623995532539951397781544075412),(1572,10920936402532599889945),(1573,1040453574143418569),(1575,571978045544669192),(1579,1824027674583752780),(1581,14508622639543973983731720),(1583,9076798001593969074199),(1585,29319919442325929816432660),(1586,981902929958609095),(1589,1044947826981871749),(1591,8560221605838304977032),(1593,70125962606845551457730696),(1598,3579078225700204052500),(1600,1040453574142902404),(1606,3579060207452598640665),(1610,13023815693936053395461),(1618,123709890928846),(1620,1585320401457348681),(1622,4612122915423555657753),(1623,140204444491960),(1625,762589200042668544762002481158),(1626,544988887534608416),(1628,1657384043010195473),(1629,136905708085432),(1632,1612345298024783945),(1633,1720444883556876350),(1634,4058720595962860273696),(1635,4464548966684317450269),(1636,828750302635262087),(1637,135805256892580),(1644,1585320400316006429),(1645,1108003720128938134),(1646,120960574890132),(1649,1139547610023649464),(1651,463918595072901145),(1652,1098999269653364805),(1653,1121517267924459716),(1654,140754200477897),(1655,1477220814515544081),(1656,188022595969049),(1657,1139547610023633084),(1661,1540278906820018201),(1663,66524614664230),(1667,169328817643540),(1669,1121517267790217349),(1674,954848891298914397),(1675,1612459097813557295),(1676,6896328775943940990410314177626116),(1678,120960574963860),(1679,1261025489527685125),(1680,990909029500035205),(1686,1040449725516685447),(1689,9335178530960543547549),(1691,4686036001305194381350),(1692,1062977069704093860),(1693,1139534415078768788),(1695,1139547610023633080),(1696,1108003719927685270),(1697,1121518367436087446),(1698,13023838211936606199833),(1700,10330568534579856220180),(1702,1098995421161300116),(1704,886442146226130697281895981126),(1705,1878068121400131637),(1710,123709353992340),(1711,1121530463204941950),(1712,1148554810553598177),(1713,1108007568553951367),(1714,1121518367436087431),(1719,4685936918815998025753),(1722,9445881521099935301838),(1723,1139528917520589001),(1724,67628085788694),(1725,1139528917520195737),(1726,1387177408263856148),(1729,66526292459573),(1730,69827377963102),(1732,572025880273805374),(1733,69827377963111),(1739,140202699579596),(1743,1153060607123661005),(1745,138554371571901),(1747,1108007568822427783),(1748,76473708774693921722433724),(1749,11437260573068826427396),(1751,38387453493361538668937248),(1752,9187469458837173674137),(1754,118211795820692),(1758,120960574963913),(1759,120960709206217),(1762,1013429777221697742),(1763,122060220711091),(1766,1837521980522930254),(1768,572024229798068262),(1770,38085258954455229361668140),(1771,14363033721),(1772,1396185707030372393),(1773,4685878361574743728172),(1776,114860054490519153861533766),(1777,1842018980395655174),(1780,123709689569481),(1781,544987237797314582),(1786,6287762396230122753600748932710404),(1787,15385147558008279416877),(1788,16040902799),(1790,27203708975710115927015465),(1802,9408961008055076266168),(1804,14093884498193632993367),(1805,12987070831177568526409),(1806,1121506821422514309),(1808,990909030104375444),(1815,1153045214430617760),(1818,169877902245910),(1820,10920936384940078211079),(1824,1860038328989302806),(1825,13208440770559402909737),(1827,12618036865012607426579),(1828,170428396429350),(1830,13208364209366475923529),(1834,3023159),(1835,76473745614119079718666312),(1837,170430141087763),(1838,1477255999223529489),(1843,2250741493063529701382),(1847,202315508604967),(1849,122060220457095),(1855,14093884495994609451030),(1857,38386900045993434027507756),(1858,123709689569425),(1860,1022438075987951764),(1861,1585320401457225760),(1865,1112523263144796361),(1866,27203967239144242988359686),(1868,1148557009912447198),(1869,1657385142522028080),(1870,136905774579814),(1871,1157563659411448032),(1872,140204713124041),(1874,544996034963906582),(1876,139102919499972),(1877,572024229797994543),(1879,29017651170518961356374044),(1882,1697926886695206991),(1887,479133691278907881077194854882483724402692),(1890,1396163717401845785),(1891,128461577598996836237328431),(1893,106389051217816168939388937),(1894,828750302635253896),(1895,1396172513494868009),(1897,1720444885033345086),(1902,136903627710648),(1904,4612176960270029504558),(1905,1261048029516038151),(1906,139102516387987),(1907,12101528030949210136644),(1908,30829932951159301686484998),(1909,69827108970521),(1910,1860038328989302809),(1915,12618969110132251762695),(1916,1564845),(1919,572013783833550889),(1920,1139534415213011077),(1928,1585388571379441696),(1931,210015244632123),(1933,10367565622014466637846),(1938,9445746397715065151516),(1940,1657394487230062640),(1941,12101424440460393652249),(1942,64987622022551770474725408),(1943,10920756244804012417032),(1944,1787951594671849476),(1949,3468379719917845553172),(1951,1720444885033345118),(1952,202317522141229),(1956,1697925787183595597),(1957,1139547610023682263),(1958,222104771739692),(1959,1040453574143418518),(1961,1148541614467752086),(1964,1612476689999912967),(1965,1612345298024652847),(1968,1139540463667921060),(1975,1612345296145604655),(1980,11363433064927097757716),(1981,84627943648308485461057558),(1982,127007888842916),(1985,202315508588581),(1988,3800466176182080241686),(1991,309514329408786528776199782420),(1993,139103053717710),(1994,217707195015209),(1999,139644487065687),(2002,9187491975735597891741),(2003,70126184003803232857030790),(2004,1657385143260258377),(2009,463918595072925721),(2012,37782363340203724858834988),(2014,1819487788119474205),(2015,463918595274252313),(2016,31133160660864922755940356),(2018,1657385142521823249),(2020,36573769570975876607320084),(2022,4575067281746162917404),(2023,4575076290594685100060),(2026,4612149942521160179785),(2027,12986944719391476154397),(2028,3800466180030908145689),(2031,12986944727639021772873),(2034,1108009218089869447),(2035,31133234447846166000902212),(2036,76171329691788980122075332),(2042,1396172512890789910),(2043,11437445244293854076953),(2044,3800466180030908145696),(2045,3800358069446904061959),(2046,123710025162965),(2048,8560329705974398599375),(2049,62644859323837023775022166176006668313),(2050,544975689233932295),(2054,12617964798072049639446),(2058,8302034749398522790045),(2060,1108003719121936531),(2061,1135030266232430748),(2062,1008928926104912016),(2064,170432825565206),(2065,9408961001457536655561),(2066,1657393387718156329),(2069,572025880273846364),(2070,1787969185918369801),(2072,118486167762954011510226950),(2074,1153061706769506511),(2075,1121518367436087494),(2076,76171514123198172359172303),(2080,6653437517734143558468562321473542),(2081,12987079838376689000521),(2086,24181209932196912868540433),(2088,1121517267790217412),(2089,1121518367771648213),(2090,93702598165038255956975622),(2093,16644751572),(2095,4612077878327770497053),(2098,12618969110135473250311),(2104,1148541614467727495),(2106,10330559509787341668357),(2110,140754200223945),(2111,1148554809278390473),(2113,463918595274326057),(2115,140204444491977),(2116,22065183820427447075282966),(2118,544992184458616854),(2120,123709756711113),(2125,11363433065476518027270),(2126,102762089251001896586608646),(2132,60755865068526755334267016),(2133,1612345298024521769),(2134,12986944728737727979552),(2138,12101424440460393521157),(2139,6003801232325042848530973300244486),(2151,170434436784181),(2153,1400688209293647901),(2154,9335174015816043831444)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596745 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bfc3ba90552059 0x4b4014819d200a 0x1a140eb81650622 0x218c58b80070912) (w 0x117c3498861138a 0x18c46f88e511d6 0xbc0088c4b0b76 0x2c443974029800e)) (q (w 0xa42e5848920e2 0x4600380110106 0x60c4ea8a1918c9 0x23aa014c9470c46) (w 0x218c39c8b17016e 0x1c7407e402f8d1a 0x1a344318b170d12 0x94017c02f0d82))) (q (q (w 0x317c34e4063800e 0x10a041c6851fea 0x1d4a021c09d127a 0x215c58b8739051e) (w 0x1344014868d10c6 0x1a14031802f0026 0x4e00880070912 0x454014c677079d)) (q (w 0x4c003841d005f 0x276a042c8a100c7 0x1bc80183971732 0x1a1422f80851642) (w 0x2184577875f0912 0x2c5c04f8f930ce6 0x44003869310c6 0x312c47588df0026)))) (q (q (q (w 0x2164728013000e 0x1c34284970079 0xf600880210022 0x21401e80211145) (w 0x440038c4b00c6 0x1ce402140218026 0x1bc4318b170ebe 0x23cc45486930582)) (q (w 0x312c03180850042 0x4e00880070026 0x8622f81d72005 0x358c0a1802f0019) (w 0x1c244868509aa 0x177c1cb83f8807b 0x2bbc34280070f8a 0x4c450869110c2))) (q (q (w 0x18e6b180a28087 0x82021c04311bd 0x1a4c00384890d0a 0x8602188df0022) (w 0x84244868500c5 0x4e4728013000e 0x2282010c12d0f61 0x20640ab403d807a)) (q (w 0xddc34888630ebe 0x4401e8c3700de 0x1f141cb8f530246 0x237c00386850026) (w 0x46003801309b2 0x172c24481171a99 0x160c27b84668027 0x15e4003848908be))))) (q (q (q (q (w 0x1a4c43089c50aee 0xa3201ec0110a96 0x2fbc22f902504be 0x15cc01e88e48087) (w 0x35dc451403d8022 0xf446f4063915e 0x22840038025007b 0xf42a58f2c810b)) (q (w 0x2140eb80070022 0x46008857311ca 0xf648281b91239 0x13bc00889dd1209) (w 0x24142838548810b 0x21422f84ef0022 0x23e2948904810b 0x27e008855d11f1))) (q (q (w 0x29e45c878d0cb1 0x2122042c08511bd 0x23b205bc9ff1f9a 0xdb459a40c18022) (w 0x27fc13183468187 0x31e3dc89d71092 0x3261b5828b0ded 0xec09b8907016d)) (q (w 0x25b41458615169a 0x218c58b8be106da 0x373442b898506ce 0x141c063c367018e) (w 0x26140c585810afa 0x1a444308aef10ae 0x3a52066c0850182 0xdb405b8a2d0076)))) (q (q (q (w 0x35622b80d1958e 0x15742c183670192 0x26144318b170316 0x21844e2904310ae) (w 0x33606680c10d22 0xd9c06480c301a1 0x2c5c0c5857d0a0a 0x1a2c42b898510c6)) (q (w 0x342061c01111f2 0x2c5c0c5845b08a6 0x1a2c42b898510c6 0x3242c1801111f2) (w 0x2714061809f06ce 0x1a2c42b8861130a 0x21400880cd11f2 0x444b7409f91c2))) (q (q (w 0x21404f855d0187 0x15f468a80c6819b 0x26143c681950b02 0x1a3c4308aef10ae) (w 0x31e042809f0186 0x160c45c844f01a9 0x33421683670192 0x215c4c28863162e)) (q (w 0x31c3478861138a 0x150c042809f0186 0x23e2042c085013e 0x65c01e409f814e) (w 0x14142838011010a 0x12742278430807b 0x2f8414e80b701a2 0x3764053c5050a0e)))))) (q (q (q (q (q (w 0x26144308aef0316 0x1a4c4318b1710ae 0x29a01ec085007a 0x21845778857130a) (w 0x1a4c4318b171bb2 0x21844e28064814f 0x35424540658d26 0x192061d043053a)) (q (w 0x1844068403d807a 0x1414032cbe1053a 0x62c00888f91bb2 0x218c58b8857130a) (w 0x116c03240c78d26 0x271442b89850916 0x2c5c6ec818b10c2 0x218c00888f9018e))) (q (q (w 0xf6042803d0d26 0x440478509014d 0x231a032c03d010a 0x1964061408f8506) (w 0x2c5c6ec8857130a 0x1a4c43089c510c6 0x2140088065011e 0x4401e809f007a)) (q (w 0xf63498861138a 0x19630982ab1d35 0x23e16b8fcf05b1 0x1c4435987f71b2d) (w 0x3d04110409f8656 0xcac2ff8d96814f 0x31bc1ff40c392fa 0x14942c540c798ca)))) (q (q (q (w 0x2c4c66d40cd88be 0x3342c583971036 0x181439b40cd88be 0x1a843888d9705ee) (w 0x1a04004897d0656 0x36fc48a40d18cd2 0x16c206ac7610242 0x19ac4c940fd8bc6)) (q (w 0x41e0f18a5681ff 0x12245008d0b01a9 0x9ba06ac6810012 0x104c6ba41158bda) (w 0xbac2b98595206a 0x13ac1a141198e2a 0x46600481188243 0x32095c11511d5))) (q (q (w 0x141c47541479fca 0x2d1c450414f91ca 0x23820a8c8e511c2 0x103c2fe4153829e) (w 0x2cac5e48daf0d5a 0x237c22f89ab03ae 0x182c2a584f71b7e 0x2447288a111ce)) (q (w 0x59636084f720a6 0x5d62ae81d718c5 0x1d545068a2b0519 0x5420bbc1ef0eae) (w 0x10c46f415182ca 0x20a442389bb1b7e 0x221c44088830e72 0xd542a580d90dc2))))) (q (q (q (q (w 0x1c6435290531402 0x239447588e702a6 0x10e375800909ee 0x59644382511109) (w 0x211c7638f17014d 0x1e7c4a58a2b130a 0x18da053c60b0f32 0x544021417f855a)) (q (w 0x23b404f80d08087 0x15dc169409f89ee 0x23b40a9905319d6 0x75c066415189ee) (w 0x36fc1c68d9711f2 0xddc829854b0d02 0x33650080d919d6 0x5420c0c12d077d))) (q (q (w 0x1042021c043013e 0x10c474409f88be 0x15b42b887448087 0x60e1bd90b482a3) (w 0x10c47486810255 0x61612088ec8257 0x4ac27b81878232 0x4ae02188e91142)) (q (w 0xccc37281210dc5 0x28345158f79051a 0x1bc0ad87570eaa 0x73c23688a111be) (w 0x228406a88b7170a 0x19a44cb800911ce 0x3562bd88eb1e96 0x3c42fa884d02b5)))) (q (q (q (w 0x414c20988e10dbe 0x23b400488e70c16 0x4867a586690232 0x56c61a833302ed) (w 0x23842ff80f10dca 0x4842b8815107fe 0x2447388df08c6 0xca423680691e96)) (q (w 0x35411c888d176e 0x22842bd88eb132e 0x23a409588a1030e 0x3bfa021c4f70086) (w 0x149c47440d58aba 0x23b2095c0430243 0x23ac06880d581aa 0x222c27b88b70a1e))) (q (q (w 0x34609588e911ca 0x13dc44580c301a9 0x4ac0688db102a6 0x10c47484f711ca) (w 0x23b44b2852681a3 0x23a444580d10232 0xb12021c4f70086 0x1634069881b192a)) (q (w 0x23c49c40d181e2 0x203c2908739130a 0x26e42c1863d1036 0xcf43c540d58582) (w 0x20440d44119866e 0x30ec2c1412b8eae 0x1f444088f7b1642 0x34620bbc45f0eae))))))) (q (q (q (q (q (q (w 0xda45a74187936e 0x206c055801f17b6 0x1d5c3af89571bee 0x3b4160812d17ee) (w 0x7e0eb806f01ba 0x60e1bd8aa70305 0x1e3c252837b11a1 0x1e643d08521143e)) (q (w 0x120411d418981e2 0x26dc290893d0942 0x3c43ab8755141a 0x1e94022418d8582) (w 0x624591893d0b72 0x6347bd8ee3024e 0x1fb419e83370582 0x192022c6a501e2))) (q (q (w 0x10e2032cdd91caa 0x29622f855b014a 0x26dc4ab8b3f04f1 0x6fc76787a70f56) (w 0x49e22f8e1b0b1a 0x71c225843913e1 0x24dc05583c7038a 0x211c7678ff50382)) (q (w 0x2c5c4db89571bee 0x206c408880f102a 0xb04108845f024e 0xe841cd8272824f) (w 0xaa41ec858506f2 0x1eb44db8b3f138a 0x118403687a70f56 0x152c4e3418983b2)))) (q (q (q (w 0x25d42c4418d8f06 0x119465c88d9078e 0x2bf20cac1d90566 0xee209dc13b026e) (w 0x153c1608c57014e 0x3b1c78b80fa814f 0x2c5c5158985108e 0x12943f987e90fde)) (q (w 0x3540f080a706f2 0x239c30582c101a2 0x3c422f81830012 0x2bf414e8f94814f) (w 0x29fc40783a1130a 0x117c0378ae1198a 0x5d40eb80ed01ba 0x23bc0048b8911fe))) (q (q (w 0xaac106835a81a3 0x3444524175878e 0x65e58084a481a3 0x1ce458b82110955) (w 0x1db40fa8b36833b 0x128446889ef0c8a 0x1ce44db86fb108e 0x206c408881500b6)) (q (w 0x28745708b3306f6 0x365c041405b88be 0x1284199847b17d2 0x1d544db86fb1296) (w 0x1bc359815b0eae 0x238447381d701e2 0x75c1ea40838012 0xb041088180833f))))) (q (q (q (q (w 0x3e4c67487a28303 0x29ec66d8d41072e 0x2b8406988130246 0x23840eb848908be) (w 0x23a434086690086 0x22dc86a88e08343 0x23a40d080d901d2 0x77405388ec8343)) (q (w 0x23a40d080f100b6 0x2b6a02dc6c10086 0x16c38c80a78bda 0x22842bd88e90d02) (w 0x1a0438880a680b7 0x46202dc05b11d2 0x2bf41808cb31cde 0x2c5c39c8df7108e))) (q (q (w 0x204440a80dd01da 0x2b847fd80d31036 0x23ac160812d03ae 0x10c00488e708be) (w 0x1d6202dc05b11d2 0x23a434081a1939a 0x75c480405b80b6 0x6a6244845f0d02)) (q (w 0x427455b894f0d29 0x26dc1bc8aff011e 0x65c2ac854f141a 0xb0406a81770306) (w 0x77448e88ff00ca 0x19622f806f1666 0x18344db909d1209 0x2c843eb87d10c16)))) (q (q (q (w 0x48c09884d3072e 0x1bc1608211077e 0xb040478ece81ab 0x160c40d8b170e72) (w 0x1940ba80d50a96 0x117c0378b3303ba 0x2412032c6c10012 0x3c4032408f81a2)) (q (w 0xc1a032c1a9011e 0x1474041808f8e22 0x240a032c00900ca 0x1940cf80f1003e) (w 0x10c02d88a10352 0x29a00fc8df11d2 0x45202dc681132a 0x3a142ce40658d02))) (q (q (w 0x23a400f805a8107 0x88c11f88ec80b7 0x6840c288ea81a3 0x16e474805b0d02) (w 0x17b43358d6111c9 0x16e00f88e900b6 0x3c04296815112e5 0x35624488e51a76)) (q (w 0x354475893f122d 0x15c45388150822b 0x23ac068811482a3 0x346474801f01aa) (w 0x1a94366895b10f1 0x48c44e88eb067e 0x414c6a1852f0a5a 0x2445588a902a2)))))) (q (q (q (q (q (w 0x34445488b102d6 0x23a402d801f0086 0x1fcc41788a681a3 0x182c270819d0422) (w 0x24488891711fa 0x1a0418789ce822b 0x7c02d80d1022a 0x23fa08ac8e90086)) (q (w 0x602022c91d008a 0x11411f890501e2 0x454475806f0012 0x344474805b0086) (w 0x16c00484a8808b 0x237c02288b111d2 0x7e00f88e4808b 0x1c54062830f13e5))) (q (q (w 0x11400f80090ae6 0x204200fc8e900b6 0x48400f404580ae 0x340a28d4080b7) (w 0x4562e78d0681a3 0x239c305896111cd 0x16c0bac8ed0012 0x1ca45f4417791d2)) (q (w 0x60638880090a82 0x3b3c50b81891119 0x3a641b0800d1bf2 0x365c39a9035077a) (w 0x23840c0853d027a 0x1a040618711011e 0x239c472851d1042 0x29cc08a408f8012)))) (q (q (q (w 0x35341cb80d90222 0x35940a28d9719b6 0x1a04244802f001a 0x49c470402f8cd6) (w 0x208404788eb005e 0xbe472800911ce 0xd614f81610069 0x15cc44f84dd1e49)) (q (w 0x3d4c0b082d0811f 0x3b3a08ac7150ae6 0x239c04788e121a6 0xd8401a88eb022a) (w 0x1c5406280b513e6 0x5dc004802f0ae6 0x16c474801f0086 0xf84472401f91be))) (q (q (w 0x2445088ed11ce 0x1a041378256805f 0xbc45088ed0be2 0x3b82017c01f11d2) (w 0xc0441c828711b2 0x1e9c408887905fe 0xd6439c86a70d52 0x282445b898d1482)) (q (w 0x36d46df81d701b2 0x2394475812d0582 0x10c4a38ae7139a 0xbc4b590230d02) (w 0xd6474801f0be2 0x156c00e845b1585 0x21f44e480d308fe 0x75c0968f8f125a))))) (q (q (q (q (w 0xf243408ced1346 0x238445088e501e2 0x17c48118043006a 0x76474801f005e) (w 0x3b72017c1310751 0x7c00e88e9061e 0x22345db8fc4803b 0x16e0ba8526806b)) (q (w 0xe5c1478a0b1b2d 0x1cc43cc85cf0f4e 0x1dc767408f9a0e 0x2714055819480ef) (w 0x1eac3d68957108e 0x173c04e80770f4e 0x23944468c73072e 0x7240f6842280ef))) (q (q (w 0x3fd400687a70716 0x41c43381230286 0x3e445b807703c6 0x149c04780d901ee) (w 0x33b438889a320fe 0x222c1e488750d02 0x8da03bc05b0bd6 0x2edc4c18465031a)) (q (w 0x1540488163111a 0x239476e8beb00ee 0x149c108805b20fe 0xef4006408f9116) (w 0x1dc1d785791c3a 0x27602d84911276 0x23c03b81d90485 0x41fc472809d17d6)))) (q (q (q (w 0x27140ca407780b6 0x23e3d587ad108e 0x162402f80b11035 0x4dc0e381c511b6) (w 0x23c767873b1fea 0xb044468bb708ca 0x23e53384d680bf 0x2d140d684ed018d)) (q (w 0x57c006809b18d6 0x78c0478143028a 0x76402f408f8d02 0x31ac13b405f911a) (w 0x198424780c70706 0x2442f58edd011e 0xcdc19e8a7300be 0x268c47280770666))) (q (q (w 0x149c3408ced20fe 0x7c00e805b1116 0x29e200ec04311d2 0x2ee200fc3a30aca) (w 0x376c3098ec50f52 0xcf419b85651d06 0x16e32584b88087 0x17e2d2867701f9)) (q (w 0x27a203bc80b1fcd 0x23e22f85831066 0x444413864f1a39 0x143c54c40918a5e) (w 0x399c16c409b867e 0x20d445c409d85aa 0x237a055c8c1118e 0x3c6a058c8e7106a)))))))) (q (q (q (q (q (q (q (w 0x23b205ac83f026a 0x7447180c58162 0x31e47288e90012 0x3a6430480b51141) (w 0x152c7fc40b5873a 0x23a4471888b016a 0x2d60e980c7003a 0x152c4078f110655)) (q (w 0x1c4433e8a4b1472 0x4bc07ec39d0d66 0x238c00488c1113a 0x22740eb88e9003a) (w 0x21c205ac0c7016a 0x336410a87951f7a 0x3e244a5881b0602 0x4d43aa875f0576))) (q (q (w 0x22e40ee82c1107e 0x2405a88f51146 0x2d6474801d11c6 0x2642083c88b11d1) (w 0x19f44708add2106 0x7447180030e22 0x2d406382c111d2 0x2d647288df020e)) (q (w 0x23aa08ac01d11c5 0x42aa093c8a1195a 0x203c770890b1456 0x163431d86a90aa6) (w 0x26c4ac8519011e 0x117c475833f0a1e 0x23a4093888b073a 0x2d408a80c703a6)))) (q (q (q (w 0x23e47288df116e 0x25443af82870291 0x20fc19a833b1e76 0x26e0748871026a) (w 0x2d63348e931359 0xf24063c8751141 0x3e7c04d895d024f 0x27204dc08f022a)) (q (w 0xd945f88e5b0ffe 0x280c5a1879906d6 0x276160821114ee 0x33b204dca3d0135) (w 0x23a404d867d1346 0x99404c409b811e 0x119422d8b05002e 0x1c9463e819b05b6))) (q (q (w 0x5e287833f01ee 0x49a04cc0251141 0x26c0478cad002e 0x11f43f84017822a) (w 0x23c00b81dd024e 0x5e04d833f022a 0x22da047c9c50209 0x23b200bc8e5002e)) (q (w 0x265c053867d080e 0x23a400b857b022a 0x238469f814b061e 0x5c475811512ba) (w 0x4d4184409b91d2 0x23b204dc1150136 0x152c6cf881f013a 0x22840b385990b3e))))) (q (q (q (q (w 0x14b469f885d139a 0x265c471800311c2 0x222c2bd801d11d6 0xbec769409d91d2) (w 0x3b82082c60b130a 0x17cc78b86cb0aca 0x1ce44c288791e7e 0xb0475582d70f32)) (q (w 0x238c093c6a50c16 0x4c6474888b003a 0x234c0c9818f0395 0x15a41b68987027e) (w 0x27341ba88ed0262 0x74471839d067e 0x4c6474866d1116 0x38407983651865))) (q (q (w 0x49c69b8eab105e 0xe7419f86a51c86 0x252c54340f38422 0x1c1427b805a827b) (w 0xfd431d86090d9a 0x3fd43d5882b17be 0x35741ff8575027e 0x21bc3cc8d0701b2)) (q (w 0x19f438a82eb027a 0xcfc09880f311da 0x7447188df073a 0x5c474809b1116) (w 0x4c648588ec81e7 0x3cc09ed05f11c1 0x27400e88e30582 0x23b204dc0170136)))) (q (q (q (w 0x17ac05a409d995e 0x238c00188e10a5a 0x23a44758717003a 0x49a001c09b002e) (w 0x23b4063833f01d2 0x239c24b866d1ac2 0x238c160813d0012 0xf24474801d0be2)) (q (w 0x341c09a8e3481e7 0x3a444582c10422 0xf2424b80c7067e 0x3a684388ec818f) (w 0x45406388e106a2 0x5c04d88e901e6 0x10144f840038006 0xcdc19e82151096))) (q (q (w 0x26bc28884ff0d8e 0x4d44c088dd16a6 0x5e1ce847d0582 0x22da04dc5f10169) (w 0x31447240038006 0x3f205ac8e30012 0x2b72062c13503ae 0x237c47580c5139a)) (q (w 0x2d433e89a311ca 0x7447488e31116 0x3aa403d83fe816b 0x26a432b87d480f7) (w 0x23b41f089cd1142 0x222c47288eb12d6 0x23a400180b50be2 0x74471895d11c2)))))) (q (q (q (q (q (w 0x22840888976816b 0x23ac4d2853b1f7e 0x239446f80b111ce 0x23a447180030012) (w 0x81a058c0b5003a 0x2d405888e9059e 0x238400188eb0a76 0x2c600e88e312ba)) (q (w 0x17b43da82b7048d 0x41443308a5e816b 0x316336838707e2 0x2d2063cd21040d) (w 0x3e9423b85ad00f2 0x2664717859f0fee 0x68c10d86530cae 0x26c6798b1d014e))) (q (q (w 0x46c77287170a6a 0x444187409b90ba 0x23ac69f885d0136 0x238c4ae80b111c2) (w 0x26e00188e9003a 0x18c41cf84091541 0xe7430586a51dce 0x21bc4bf85650abe)) (q (w 0x254a058c8410f9e 0x21bc05884590086 0x157c1ce86a5020a 0x452021c97f0aca) (w 0x3f6446f40b18aae 0x23a408a888b0162 0x3e9c1d98a088163 0x25c04680c507da)))) (q (q (q (w 0x2362f88009070e 0x26c360801d0162 0x25e47288e90006 0x3fda047c75d011d) (w 0x75c445808f0f5a 0x23a404d8097022a 0x4c4450408f91ca 0x237c4458835012f)) (q (w 0x23c47288e311d2 0xc474808d003a 0x2c600e809b0d82 0x222c46f82c12105) (w 0x2c405ac01d11c6 0x23e047809911d2 0x734446844d2099 0x1c542cc80270b2a))) (q (q (w 0x4d41ce804311da 0x7447188e711be 0x125c04d818b0012 0x23c29788e90af6) (w 0x26ec6af40278006 0x454445866d12fe 0x152c46f88e9011e 0x27344134027804e)) (q (w 0x23c33680271142 0x237a013c8e90006 0x9c08a81071f7e 0x3b844208fa88087) (w 0x28ac1588365015e 0x209469b855f0aca 0x182c37c8eab1c86 0x2c61ce82110d4a))))) (q (q (q (q (w 0x152c2cc8a251141 0x2af45ef86410992 0x3fd43d587ad1056 0x2c44768715027e) (w 0x222c297857b073a 0x9c02188e311be 0x23c474809b003a 0x7404640278006)) (q (w 0x23a404d86c10006 0x23a401380c7004e 0x9e001808f0a5e 0x238200bc0f1002d) (w 0x45401388e51466 0x23847ea888a8087 0x7447288e311be 0x236013809b11d2))) (q (q (w 0x3ee474183a314f1 0x23e352847d0a22 0x2bd456f85f71d05 0x3aac19b833d011e) (w 0x23e23e86a5024e 0x21fc22d83a7030d 0x39407c835714f2 0x298c2aa801f1c32)) (q (w 0x141c23e86a50c16 0x9c470888b012e 0x26c1e4801d11c6 0x11f4574401f91d2) (w 0x238c470801f1116 0x23a400e804311ca 0x238200fc08d004e 0x5c4454027804e)))) (q (q (q (w 0x26c013811511d2 0x27340b4809c802f 0x23a400f8027022a 0x3a200bc8df002e) (w 0x239c04d8135011e 0x5c47180f10012 0x9c00e88e9003e 0x92c15387ae8087)) (q (w 0x182c2b4844d16ca 0x3b3447683ef001a 0x29ac04a87152152 0x2734450869f113e) (w 0x17c447188e70086 0x23a4004801d002e 0x7c04d80030316 0x5c05a88e8802f))) (q (q (w 0x222c0788b50803b 0x4544748017004e 0x84418288ec802f 0x32c40e88ec804f) (w 0x5c0c588a1113e 0xc474801d022a 0x32001c01f0136 0x77409240178066)) (q (w 0x7e7758002803b 0xce1558f2f1335 0x10e1d682750f99 0xc046c01111c5) (w 0x40143919030811f 0xc1608fc9026a 0xa1c01f900c812f 0x4d476280dd0e66))))))) (q (q (q (q (q (q (w 0x218c3af8b171f92 0xc34588571286 0xe642288c2a807f 0x120c4c489a68137) (w 0x33ec2628f5b1982 0x2c5c09a8ec50176 0x250c42c895710c6 0x218457788571456)) (q (w 0x2761ce80030d16 0x1ce458b814110ad 0x1a344308aef10c6 0x2d627d8fde8163) (w 0x130453084cb07fd 0x2ee33885a50bc6 0x23c062c01f11d9 0x2bfc42983d6811f))) (q (q (w 0x142a380c7951e 0xfc04b40cb8006 0xc3458863162e 0x11642fb8052807f) (w 0x1e1406580c70d52 0x211c42c895710c6 0x26c037800510be 0xc345886115de)) (q (w 0x23aa029c94319e2 0x314003808f00ea 0xfc04740978006 0x1bc60b8002807f) (w 0x3740768052818f 0xc3458857018e 0x23c06286eb007e 0x274047403f812e)))) (q (q (q (w 0x55a01fc03f012e 0x2282029c15b1266 0x15b41ff403f807e 0x23604688ec813b) (w 0x155c0eb8ecb02b1 0x23aa062c12f0dd2 0x42b43ca40c785ca 0x32e7eb8bcf18ae)) (q (w 0x212443182631089 0xa06ec0030d1a 0x10d449240e990f6 0x18ec31e85031c9a) (w 0x37dc01581f316f6 0x3d6406e89fd0272 0x218c39c839d0582 0x28ac4a1885912ae))) (q (q (w 0x1a344308aef10ae 0xf4a076c33d0006 0x3c622b850b0642 0xb0407684c50055) (w 0x255c4318739073a 0x1a3442b894310b2 0x20f4424402b8006 0x1dda076c00313fa)) (q (w 0x218c58b8cff0076 0x5fa079c0030d26 0x16947b040fd88ca 0x4447c41058bc6) (w 0x1c482410791e2 0x46e2f78d38822b 0x308c2a581cd2029 0x337423d80d90986))))) (q (q (q (q (w 0x37a445b852f1b7a 0x1d7c09782f92122 0x1a3c42b894310c6 0x23c0018005022a) (w 0x7e01f88df003e 0x239208ac51b0461 0x7c04b803f0252 0x7e4508003011e)) (q (w 0xfe5af80fd13e1 0xd2c0d7849107c9 0x30ec1fa408f8d0e 0x24647fe841c812f) (w 0x24c4521897881fb 0x464076412586da 0x354c2d187cb0eca 0x2c5c42c812508f6))) (q (q (w 0x1484133898510c6 0xc34688570d4a 0xdcc58840ed8d0e 0xcbc2da83ff06ee) (w 0x19c42d289e303da 0x152c06480f28233 0x227c157859706da 0x46407280f901ee)) (q (w 0x23ac33880bb0982 0x1ce42d286870bc6 0x261442c89b710c6 0x2384001868d10ae) (w 0x238c00f80fd01da 0x2394001808d11ce 0x1762064c4070177 0x37d2027c21f009e)))) (q (q (q (w 0x38458b88471f06 0x217c1b183690032 0x360c4fe884910c6 0x237c19f84630d1e) (w 0x7a444f888d11d6 0x38600182c1003e 0x3640888d7d116d 0x397444640e5803e)) (q (w 0x7c344887702da 0x8242d040ed8006 0x3b4091804f0e66 0x3946ae8a9106ee) (w 0x218458b873915de 0x237c341868f10c6 0x16942f188ed11d6 0xc00f80250cee))) (q (q (w 0x1d401280c901c2 0x2ec00f88e50976 0x2ec00288e10006 0x7a002c8e70006) (w 0x234001404f804a 0xc05880048193 0x32403a88f70b76 0x2d8c2bf40b18006)) (q (w 0x250c58b801f0296 0xb5c16a801910ae 0x1a3c43187390582 0xc23785570006) (w 0x3ba43994019800a 0x218c58b813f12f6 0x155c5b180030d1e 0x250c4318b170582)))))) (q (q (q (q (q (w 0xc002868f10ae 0x32400c8337067a 0x9405885bb092e 0x2c62038019803e) (w 0xc2dd887b0009 0x271432c40c98032 0x12cc34784f710c2 0x122445b8d2d14aa)) (q (w 0x23ac47186731af6 0x16ec0028003003e 0x6606480b10032 0x212058c0031bae) (w 0x1400f80b10092 0x6600180190b76 0x2de446f40b191ce 0xc0588557027e))) (q (q (w 0xa2c7b782908163 0xb0410a82891a2e 0x28ac4318b17144e 0x326001868f10ae) (w 0x159c2b084c5134d 0x218c58b813f12f6 0x215c4a1886115de 0x255c00f814b0056)) (q (w 0x324001868f10b2 0x237c1ce8b77073a 0x1d447580050006 0x9447180b10006) (w 0x77c0654005803e 0x14018890e8057 0x238c20380030032 0xc600180c1000b)))) (q (q (q (w 0x7cc57e40b181d2 0x2d7409b909b15fe 0x2f3c745803b0c2a 0x15745f0829d12da) (w 0x35ec45b8a3d06da 0xb0430b80b111d6 0x2c5c42f801f11ce 0x215c4c288630e72)) (q (w 0x143468861138a 0x2c601880030032 0x2c405d85bf0005 0xc601880050976) (w 0x1d8c1fb81cd1d15 0x2dc09180d91bc6 0xec516842d0c2a 0x15745f0829d05fe))) (q (q (w 0x261400f868906da 0x23840428861138a 0x23b41608ec70062 0x2c5c42b8a2b11ce) (w 0x44346885f10c6 0x2b1c0018019000a 0x1400888e111da 0x2ea00cc0310006)) (q (w 0xc00284bb0b7e 0x1425d808d0032 0x169c4fc40058006 0x113448d83ef07d2) (w 0x152c2c3858b0a0e 0x43447089d509a6 0x5c400881a50202 0x89c00f8173039a))))) (q (q (q (q (w 0x6600280030d12 0x156422d899d1585 0x331c5e88549094a 0x6445b88e10a12) (w 0x1ce458b871b009e 0x271442c89b710c6 0xf24008868d10c2 0x5c406c8173039a)) (q (w 0x140018689044e 0x3740204019803e 0x1a344318019123a 0x89c0b880d90022) (w 0x7c00280030d12 0xc00889708033 0x408200cc019003e 0x48c0468863162e))) (q (q (w 0xc34684bb0032 0xc656888e68033 0x2c5c00f89cb000a 0x34001868d10c6) (w 0x7c00c808b00fe 0x239400184bb011a 0x218c58b80308033 0xc600180050d1a)) (q (w 0x7342c38b6b07ad 0x5bc2a5839700aa 0x1a1c7a78cdb02e2 0x7c2448d2d14aa) (w 0x1a2411388df219e 0x27145778863162e 0xc002868d10c2 0x2382018c0190062)))) (q (q (q (w 0x640018031007a 0x239400184bb011a 0x152c37a85b88033 0x364640884913c6) (w 0x4dc473816f16d2 0x1cec17f8ecf0246 0x1a2411382c106da 0x218c39c8b17003e)) (q (w 0x23b43468857130a 0x289400180050022 0x6600f80190af6 0x16e435683351839) (w 0x1cec17f8037026e 0x2c5c42c82c106da 0xc002868d10c6 0x22dc001801111da))) (q (q (w 0x261446540198032 0xc64308aef10ae 0x125c00c80c70005 0xf600c88e28077) (w 0xf400f814b00b1 0xc24b803b000a 0x89c04888b68083 0x239400280030d12)) (q (w 0x30a401b401f803e 0x13f41b4801f1afa 0xb045f8873912f6 0x10401e8863162e) (w 0xc01d80050d1a 0x2c5c411803c800b 0x1c487868d10c6 0xe00280030032))))))))) (q (q (q (q (q (q (q (q (w 0x27b44c783c301a1 0x244c244811703fa 0x406400640058006 0x663438d2d0776) (w 0x237c22f8a3d0a91 0x1adc27b88eb1af6 0x19ec01288e50006 0x11a00fc00311d6)) (q (w 0xc33c8a110d02 0x7e475801f11d2 0xde00183531a65 0x7c01dc1eb11d5) (w 0x10600186ce807b 0x222c47288351349 0x23a446f885d0d36 0x9400f803d11c6))) (q (q (w 0xc2b7811711d6 0x96400180bc803f 0x178452f83e6807b 0xc2d2856f070e) (w 0x13e3058926808f 0x36fc1a5811d2035 0x16600184d91b6a 0x17bc1db808107d9)) (q (w 0x1fe00183870146 0x3d043c7802b01f5 0x2614305823d1e2e 0x211c43089c510ae) (w 0x2282015c45f10be 0x1fc46f4081803e 0x1564547804280ff 0x2f3c65a80e701b6)))) (q (q (q (w 0x2d2c0ae801d0056 0x1c6c22f86d5116e 0x2bbc03a8689092e 0x15ec3498861138a) (w 0x88a00ec0110006 0x23ac00e88e5009e 0x1d4046808100fe 0x7647581eb11d6)) (q (w 0x182c1b6855d1469 0x2ecc44488ab08ca 0x22a4085807b035e 0x13646da83870146) (w 0x7c45888a300c6 0x7e001801111d6 0x18e6da80d91785 0x1d7c031886b020d))) (q (q (w 0x18e03a869310c6 0x1ec44981d107b9 0xe1c05180d9023a 0xc26c8db51aee) (w 0x23ac00f806311be 0x18b4464401f803a 0xdb449381571796 0x210c1bb8f2b025a)) (q (w 0x2c5c03784970316 0x2bbc43187850ebe 0x18e001869310c2 0x1d7c0378021116d) (w 0x23ac031869310c6 0x23400e801f0102 0x7601d88eb00ea 0x7e00181c30eb1))))) (q (q (q (q (w 0xedc2f5892107d9 0xc34083870146 0x18e340801e8077 0x23a2014c11f0051) (w 0x23a203ac01d00c6 0xec46f401d803a 0x189c3408b4b1502 0x7406a80030912)) (q (w 0x1d603a88eb0102 0x281401b838f0961 0xc29d811d06a6 0xc29d811d00b6) (w 0x82402a8248806f 0x33ca02acce70f36 0xc42e8d3f05ce 0xe1c66589a880b7))) (q (q (w 0xc2f681c303fa 0x1d7c68f804a80f7 0x117c2c5881b101e 0x155405581dd026a) (w 0x265c34f404b8dd6 0x1c9c03d88df0096 0x20400481c30bda 0x23ac00e807511c6)) (q (w 0x1bf444a404b8006 0xf9c75484b7026a 0x35bc47a83870bd6 0x1fe00180090aaa) (w 0xacc034c06918b5 0x4d4108889303b6 0xdc75488bf096e 0x24441c385eb07ce)))) (q (q (q (w 0x16c004807f11e6 0x28a43a7407f8006 0x204004804b00fe 0x7402d807511c6) (w 0x1ec72b404b91d6 0x1ee00181c30bda 0x7745d280691135 0x3aa44b588c7096e)) (q (w 0xe1c2f583e7006e 0x4d410888df0006 0x3a84479403780f6 0x93a034c05b122e) (w 0xdc47a891d1d3a 0x15201bc00900d2 0x27d446381dd08be 0x7f40e185ed0e4e))) (q (q (w 0xc1ce81351f7e 0x23ac040804b006e 0x15600e807511c6 0x1c447df81c301fd) (w 0x16c02a89170cfa 0x23ac040804b006e 0xc00e807511c6 0x117c64680a680ab)) (q (w 0x247474e89110e22 0x204025803700aa 0x2447188eb00b6 0x369a00ec075003a) (w 0x1d9c1ff800d09ce 0x1435b89130786 0x7f42b7811713da 0x1600180130006)))))) (q (q (q (q (q (w 0x22aa01bc8e31142 0x1340b8404b9b16 0x9b4006807d048a 0x176c165835d0726) (w 0x215417988270ece 0x15bc08b89ed05da 0xc0fe801d0d82 0xde2038036809b)) (q (w 0x1568488de907cd 0x16e00183870bde 0x1a600e887b11d1 0x342218019148d) (w 0x244c2ef84891a5a 0xc7447340198006 0x6440281510d1a 0x1a447488e311ca))) (q (q (w 0x233a00cc003006e 0x6201bc2bf03da 0x16d200cc8a1080e 0x15bc2f1805f14da) (w 0xc0fe801d0d82 0x9601288de80d3 0x3c41ec8061151d 0xe740848ee700e2)) (q (w 0x239c22f8a2b1286 0x2bbc4e28025016a 0x216442b886112ae 0xccc47184970d1e) (w 0x1a4002804d11ca 0x7f430f82ed003a 0x23a400189ed022e 0x142c1cc80ae800b)))) (q (q (q (w 0x32a42638deb0416 0x250c09f85571c82 0x21844e280b510ae 0x217c423845f204a) (w 0x23400e80250d1e 0x4232026c019000a 0x2b541814061873a 0x120c206407195c6)) (q (w 0x3d2455f886513e2 0x1c3c6ea878f0d46 0x186c038836106d2 0x18447385a50d06) (w 0x2c5c42b8427027e 0xce41a088ed10c6 0x13dc347885912ae 0x3a140ea8597116e))) (q (q (w 0x15d4274888d03d2 0x1e14577884711da 0x1a3c431886110be 0x20146ae83ff004a) (w 0x15bc046804d11ca 0x1408b8019003a 0x1645088e90006 0xc0c17f820b1e99)) (q (w 0xd8c1b487908033 0x661fb87950032 0x234002886b11c9 0x3a2429c8606804b) (w 0x74360811d0072 0x4ca01cc0030cc6 0x2d2c45b854d01b6 0x1c344738f590072))))) (q (q (q (q (w 0x26f41c3811b1efa 0x250c43081fd11be 0x4d434788571456 0x3afa01cc003003a) (w 0x39c60c80db1dee 0x2c5c0ee815d12be 0x215c4a188630ebe 0x4d43478861138a)) (q (w 0x31401c404d8006 0x215c4a188630ebe 0x943478861138a 0xa2012c8e5000a) (w 0x16c46f40298006 0xc27888e28073 0x1c66c5801c80c3 0x347c5e590050eed))) (q (q (w 0xdb40e78b2506de 0x218c3af8b17025a 0x22dc3458857130a 0xe400e86a500e2) (w 0x28201cc08d00c2 0x120c30680af1d5e 0xbec2628de11ede 0x2c5c1ce821316ea)) (q (w 0x250c42c895710c6 0x218457788571456 0x1e444640618d1e 0x33bc138821f048e) (w 0x223c1bb86070f0e 0x17c03488c50836 0x7436085a50bc6 0x239a02fc00303fa)))) (q (q (q (w 0x82030c49700c2 0x13146f084830f8e 0x4d41ce8e4716ea 0x21644ab88630ebe) (w 0x218457788571286 0x17c03088e70d1e 0x1a3c4308aef11be 0x15ec02d8039026a)) (q (w 0x1400e8497004a 0x2ec447a402191d2 0x9426c8910804b 0x74435812d1b16) (w 0xc043e4802e804b 0x17e421786430e9a 0xdac3dd85c90b8a 0x8446c4860b06ca))) (q (q (w 0x28ac4318b171212 0x943468857130a 0x51a012c08d003a 0xa46528dc50ef2) (w 0x1a1c43588f31622 0x74360848900b2 0xbe00186eb004a 0x74360804711e1)) (q (w 0xbc0028021004a 0x3882017c0050042 0xfac3c3848d0216 0x1f7c008841f1122) (w 0x23b454885af14be 0xe1c7be85e103da 0x942d2802f020e 0x218c3c286c10ade))))))) (q (q (q (q (q (q (w 0x8400e80050d1a 0x158c6fe40118006 0x14c5e588c9058e 0xdb40e78bf91262) (w 0x1a94019875f162e 0x215c4c288630f0a 0x125c4df80030d1a 0x255c35285470062)) (q (w 0x1a344308aef10b2 0x84008801d00de 0x2972008c08d000a 0x42da012ceaf0812) (w 0x396c1818a9d0006 0x4d41088f591dda 0x237a017ca2b1286 0xbc018c8e7008e))) (q (q (w 0x2c5c42b86c1092e 0x1a3c43187850ebe 0x145c0cc402f803a 0x33c45c88ee11f82) (w 0x183c16383a3039e 0x3ecc7528e5b0602 0x1d7c58b81350422 0x250c42c895710c6)) (q (w 0xc2019c68f10ae 0x7401780330d82 0xbe01080050022 0x2a3c27b85f71801) (w 0xddc00d84b10556 0x117c439902500d6 0x4d424b8b59009a 0x21644ab8785162e)))) (q (q (q (w 0x217c42388571286 0x2bbc04d8fbf00de 0x1d7c6a480d910c2 0x6e001868f10c6) (w 0x151c01280a10031 0x21644ab8863162e 0x66347886115de 0x18f46bc81bf0985)) (q (w 0x250c24b8cf10032 0x2184577809b10ae 0x740378c190d1e 0x44017801b026a) (w 0x6600e80050042 0xce43b68bdb0ed5 0x39c0c98bed0682 0x352460c801901b6))) (q (q (w 0x250c017806f20ca 0x2c5c3af878512ae 0x1a3c431885910ae 0x1400e8011026a) (w 0x3122002c0030042 0x252c3c08301006e 0xc10887550eb6 0x1bc09681d702b2)) (q (w 0x1600288e88023 0x1a9400cc36d1ba1 0x3594006401b8422 0xc41080131b2e) (w 0x8600d888a8027 0x23b2009c0131141 0xa400e80130042 0x238c00280630076))))) (q (q (q (q (w 0xb8c5d38ae48027 0x170434b802d1df2 0x2427886810e2a 0xc44b9037088a) (w 0x16c41c68da28043 0x7c37686551996 0x15bc0fe81c30bda 0xc002801d0d82)) (q (w 0x1403188e2804b 0x661088018805f 0x244200dc01b0039 0x237c004801b013e) (w 0x88a00dc0050076 0x74352801b0032 0xa9c0548bb68037 0x316c2e681ab034e))) (q (q (w 0x4b40eb80112072 0x844037811d1412 0x24aa008c0030af6 0x30fc06c854b03ae) (w 0x4480d889709ce 0x1b042bd80cd09ee 0x1401d88df0912 0xc00d856f003a)) (q (w 0x23b44b980208023 0x1b042b7816b02a2 0x14014803b003a 0x4447340218006) (w 0x2400d802111ca 0x238c002802f0026 0xe1c2f580548023 0xc9a009c003000a)))) (q (q (q (w 0x34a00dc13f073a 0x294c82880d909ee 0xf9c2268a5f0cc2 0x1b042b783870bd6) (w 0x860018005003a 0x2282014c11d14a5 0x237a017c0050082 0x222c017801b0132)) (q (w 0x2d2a017c0050022 0x847f486610052 0x1b042b783870bd6 0x237c0018005003a) (w 0x4d47df8fb3072e 0x239c0128011005e 0x9a010c0050012 0x744508a11195e))) (q (q (w 0x9400180051116 0x4c472401d91ca 0x4400e8fbf11be 0x244738021004a) (w 0x2241494005800a 0x2cc80e4011801a 0x179411282588027 0x934124826b0436)) (q (w 0x179200ec00300fa 0x22439f8249043a 0x1d9c00e800d0022 0x282c009401d8006) (w 0x9240288e7307de 0x2542108011049a 0x15bc3b380490bde 0xffa009c00303fa)))))) (q (q (q (q (q (w 0xa8c50785a92002 0x43c2b78da90cce 0xc2d286bf06a6 0x40c00b909c8043) (w 0x5e00180d90226 0x14fc01589b31da5 0x54c10b86a511ce 0x117c25f857b11d6)) (q (w 0x215c4c2885912ae 0x14348885f108e 0x239a012c00311be 0x1c1c2f188b70056) (w 0x237c3488025003a 0x15bc0fe84bf0026 0x2ec2009c0030af6 0x239c3058a77012e))) (q (q (w 0x28ac002800712e2 0x238456388ea804b 0x182c4734027811a 0x36a42fa86310042) (w 0x13dc2848229116e 0x1c38d88e10ade 0x86001857b000a 0xa625280e30085)) (q (w 0x9c010855d1951 0x237c22f84e9111a 0x2bbc4e28847004a 0x215c430885f0f0a) (w 0x1c6c009868f10c6 0x1c046857b0ade 0x228400188e3000a 0x111c476401391d2)))) (q (q (q (w 0x23a40098005000e 0x1c43588ec8027 0x2a6a003c013000a 0x23a2009c1550dde) (w 0x3b843ec4007800e 0x1d5c31e847f08a6 0x3e3c1d8836906c6 0x4b42838bdd02aa)) (q (w 0x75c095402183ae 0x75c3ae81ba804b 0x24c18c8114804f 0x32015c2111c72) (w 0x43c0f18cc90da6 0x21c176402f8006 0x9743b480728063 0x252c3c08c490ed6))) (q (q (w 0x316c3aa875b01de 0x1bc0968bf70026 0x4e0eb80030422 0xc2019c00511c1) (w 0xc600180050ade 0xde3e98e9f1975 0x7f40e185ed0061 0xba401b40398006)) (q (w 0xc508800508ba 0x152c5158d50806f 0x270414a880f1532 0xe740a9824d0b1a) (w 0x1f438c895d08fa 0x1a6447182e90666 0xe437f87670022 0x15bc0fe85ed0a4e))))) (q (q (q (q (w 0x24508888b000a 0xdc46f845f0066 0x4600180070af6 0xee44583f311d9) (w 0xdec43681791289 0x64405285bd0466 0x2edc01a806d101a 0x62c0178c01111a)) (q (w 0x40941e381e70422 0x112a01ac00308be 0x24dc052803f157e 0x28fa01fc957136e) (w 0x5e06c801701ae 0x15a020c92902e1 0x34199800f04c2 0x5c02081450ffa))) (q (q (w 0x22dc19c803f111a 0x26dc49b8a2b006a 0x40941e381e712ae 0x29ec423800308be) (w 0x203c40988150f0a 0x54c2c6881b1022 0x208401d87111346 0x222c002856f13e6)) (q (w 0xdc46f845f1422 0x1f9a00bc0030af6 0x17440780771286 0x146453f858d0aa6) (w 0x11f41ce81531382 0x5c47182e912ba 0xcc44580050022 0x15ec01b88df08be)))) (q (q (q (w 0xbc58c4011800e 0xc5088821147a 0x11f40a98b7c802f 0x4400b88e305d2) (w 0x15ec002803711be 0x2284003888b0066 0x2b841bb8d448023 0x53447140178b66)) (q (w 0xc0e18edd03fe 0x7c33e88ec805f 0xbc473401f800e 0x440198009003e) (w 0xd4c38c401f800e 0x1b6400b402f8006 0x22dc38c88df0a12 0x15ec375802f1696))) (q (q (w 0x1bfc05380390066 0x70c00285ed03fa 0x117c40140178006 0x173446f827f03ae) (w 0xbe00180390666 0x237c57080eb0089 0xbc2838b4b116e 0x1a2400b89b10a0e)) (q (w 0x29c01c83330066 0x142f681fd0dfe 0x7c44580030386 0x2f8200bc011000e) (w 0x182c01981d702ca 0x41f200fc00911ce 0x52017c1ff134a 0xc04015836906c6)))))))) (q (q (q (q (w 0x1eb43c1882d05c2 0x9c07780df12ae 0x141c0968021004a 0xbc1e480030422) (w 0x564458033003e 0x4c27b80c3029d 0x23b446f8fbf11c6 0x7c00a80330af6)) (q (w 0x1c004801711ce 0xc17a40078022 0x4e00183448023 0xb2a00ac0030add) (w 0xc25f40178006 0x86001866e803f 0x1f6a012c0030451 0xc26640278006))) (q (q (w 0xbe0018a108057 0x231201ac003021d 0xc0e140378006 0xee00181fc8073) (w 0x1d9a01fc00313d9 0xc05c40418006 0xe00182168087 0xc2017c02f19c5)) (q (w 0x4142f1801d0db2 0x7600a803b007e 0x2d14151809d0839 0x36aa018c46b006a) (w 0x1c47240358276 0x10d416385fa808b 0x158c83a8bcb041e 0x2c945e28bf9124e)))) (q (q (q (w 0x1d7c58b812d06da 0x211c42b898510c6 0x39fa023c68b10be 0xdb437b86f3017e) (w 0x215c4c28a2b0c16 0x2282024c8e70d1a 0x1bac024808f003a 0x3200ec04511d6)) (q (w 0x134c6e381450086 0x152c31d85c3072e 0x26143058cc30de6 0x194474400d9456) (w 0x7602288eb003a 0x1a2c42b836d0019 0x5401f804111ce 0x3600e804b0076))) (q (w 0x18c00681211159 0x23c00f8002801b 0x1400e86c1001a 0x13c001c0450dd6) (w 0x3603188e911ce 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,118206023139352),(2,213),(3,97),(4,2040039),(5,1860053722890674195),(6,126458266640424),(8,1098981675118133396),(9,1423205656064114732),(10,245),(11,1532083),(12,69827176489001),(13,56630687899689),(16,139104261480615),(18,16980090908),(19,1044959370310688916),(20,462838519429337078395718843947791254323229),(21,1148554810687758489),(22,77380661420849021262217415),(23,1139547610023649433),(24,4685793757960067314576520782225553),(25,84),(26,14648110944497682423812),(27,127558517030952),(28,16711622696),(29,1351720),(30,74357940935341591244423340),(34,224),(35,4686017977011281403929),(36,126458266640505),(49,16711868456),(65,9445746397715870515345),(70,8456708182),(71,1144041314046369993),(86,54500599397502455747529273178922745862),(103,77078208528443739909718206),(157,26642407428),(252,1139538264241578024),(270,127005338427432),(284,9445746396616157536401),(291,8560081975006121230376),(343,139103052759068),(373,140204444491995),(396,170428396429334),(401,1878070867628875802),(404,9663946777),(435,210015244501051),(526,1040453574142926980),(566,1139547610023649481),(606,1720444884026368059),(617,122060220711062),(626,126035018123768025208995866),(633,1107952033685905425),(747,767597181855171776100193656857),(753,15638257704),(758,16712015912),(925,170427658084359),(933,213858904293420),(936,76775866388575340004229286),(992,3252551),(997,26643054691),(1059,3481969),(1171,69827109437465),(1178,1753215),(1179,14021056788617746817097),(1195,3416445),(1218,3383679),(1243,3416405),(1293,945888956936517634263725096980),(1399,3514697),(1407,217709342736460),(1419,3547447),(1421,73753035303672658330419349),(1447,2287567419519688425480),(1495,1148541614467727510),(1499,9664077865),(1575,571978045544669192),(1654,140754200477897),(1712,1148554810553598177),(1724,67628085788694),(1730,69827377963102),(1773,4685878361574743728172),(1802,9408961008055076266168),(1828,170428396429350),(1882,1697926886695206991),(1940,1657394487230062640),(1944,1787951594671849476),(1994,217707195015209),(2015,463918595274252313),(2069,572025880273846364),(2080,6653437517734143558468562321473542),(2093,16644751572),(2111,1148554809278390473),(2116,22065183820427447075282966)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596745 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x4612c80170021 0x218c58b85d7124d 0x178c34380030d16 0xffa001c00d0b4a) (w 0x17541dd821d007a 0x4200bc6870ba6 0x91a008c021043a 0x5c00887510532)) (q (w 0x18c001891f03f2 0xe540118b1b0d0e 0x5401d85b10836 0x114375808f000a) (w 0x342d285e3006e 0x3ad46ed82fc8007 0x144427f8863162e 0x14815868f11c2))) (q (q (w 0xafc10488e90d4a 0x94c12d80270ea2 0x106c00186c10c0e 0x2c6c2d880370bea) (w 0x1694343808f0bc6 0x5401d8063001a 0xe02286eb000a 0x23ac450802f11d1)) (q (w 0x8e2006c049008a 0x73c19488b7055e 0x84446f806f189e 0x23a4473871708da) (w 0x1c024800d11d6 0xc8a006c0450006 0xabc018401182f6 0x5e0f488b7004a)))) (q (q (q (w 0x4e3a587b30025 0x158c2b5822d0159 0x392425e873b026e 0x4c163831906ce) (w 0x1072009c2ab0562 0x3c07a837b1436 0xd40088f94801f 0x461b682b10026)) (q (w 0x35e4181800b1e61 0x1392005c7cb0276 0x158c280847f02fa 0x114479440138d56) (w 0xde42898028803b 0x4c00e8aff08b2 0x5c00780110016 0x23ac450888d06da))) (q (q (w 0x26dc4318b170b76 0x211c4308aef10b2 0x1a3442b898510be 0x1a1c00184f30976) (w 0x1bac006808f11be 0x1c00288e1008a 0x144708003008e 0x1bac006808f11be)) (q (w 0x3400488e9008a 0x12404788de801b 0x4102007c0450dd6 0x2c000806706f6) (w 0x15ac2b18aff0f82 0xcc49b836d1b0a 0x2bbc02485bb001e 0x218458b89b712ae))))) (q (q (q (w 0x1a34431885910ae 0x600680030976 0x34352801911cd 0x2447440038006) (w 0x649a80010006 0x416a001c8e9011a 0xe00280030976 0xe40228e1511d9)) (q (w 0x400a80030bda 0x600088ec800b 0x1a04000802b1141 0x20a005c003008a) (w 0x42245a78bb7039a 0x1974016400d80de 0x340918baf09a6 0xd8447388df0422))) (q (q (w 0x35842b9907f019e 0x2c000871505d6 0x1400a8681008a 0x237a005c0030012) (w 0xac67688ab0036 0x238c00087150cfa 0x24002800711ca 0x238a003c00b0006)) (q (w 0x33b447388df1f7e 0x400487150cfa 0xc0058007008a 0xa) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h52 h56 h58 h59 h64 h91 h96 h108 h114 h120
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have good : Claims4 f s2596745 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3733,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u114 Z927 114),Z1905,(R u114 Z2797 114)⟩,⟨⟨Z177,Z3883,Z177,Z177⟩,(R u21 Z1130 21),(R u57 Z2074 57),(R u121 Z3028 121)⟩,⟨⟨Z486,Z4121,Z486,Z486⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2336,Z3245⟩,⟨Z650,Z1749,Z2450,Z3512⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,Z981,(R u101 Z1940 101),Z2852⟩,⟨⟨Z291,(R (R Z3925 u32 32) u96 96),Z291,Z291⟩,(R u85 Z1169 85),(R (R Z2140 u44 44) u58 58),(R Z3104 u108 108)⟩,⟨⟨Z506,Z4166,Z506,Z506⟩,(R u21 Z1462 21),Z2358,Z3318⟩,⟨Z702,Z1775,Z2488,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1029,(R u101 Z1988 101),(R u57 Z2926 57)⟩,⟨⟨Z406,Z3954,Z406,Z406⟩,(R u57 (R u27 Z1239 27) 57),(R (R Z2191 u44 44) u59 59),Z3158⟩,⟨(R u27 Z532 27),Z1520,Z2377,Z3359⟩,⟨(R u15 Z736 15),Z1811,Z2613,Z3635⟩⟩,⟨⟨⟨Z154,Z3863,Z154,Z154⟩,(R u21 Z1080 21),Z2029,(R u121 Z2942 121)⟩,⟨⟨Z465,(R (R Z4068 u32 32) u96 96),Z465,Z465⟩,Z1316,(R u37 Z2284 37),Z3206⟩,⟨Z597,Z1553,(R u15 Z2395 15),Z3458⟩,⟨Z795,Z1848,(R u114 Z2676 114),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3746,(R u65 Z21 65),(R u65 Z21 65)⟩,Z936,(R u37 Z1910 37),Z2806⟩,⟨⟨Z181,Z3895,Z181,Z181⟩,(R u21 Z1141 21),(R u121 Z2093 121),Z3052⟩,⟨⟨Z492,Z4126,Z492,Z492⟩,Z1435,Z2342,Z3260⟩,⟨(R (R Z670 u69 69) u79 79),Z1753,(R Z2459 u64 64),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3787,(R u65 Z68 65),(R u65 Z68 65)⟩,Z990,(R u37 Z1959 37),(R u56 Z2862 56)⟩,⟨⟨Z336,Z3931,Z336,Z336⟩,Z1188,Z2150,(R u57 Z3112 57)⟩,⟨Z516,(R u85 Z1481 85),Z2365,Z3323⟩,⟨Z715,(R Z1787 u33 33),(R u114 Z2580 114),Z3575⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1039,(R u101 Z1998 101),(R u121 Z2930 121)⟩,⟨⟨Z429,(R (R Z4019 u32 32) u96 96),Z429,Z429⟩,(R u57 (R u27 Z1251 27) 57),(R Z2196 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨(R (R Z564 u79 79) u91 91),Z1532,Z2381,Z3403⟩,⟨(R u15 Z744 15),Z1818,(R (R Z2619 u52 52) u59 59),Z3644⟩⟩,⟨⟨⟨Z158,Z3870,Z158,Z158⟩,(R u21 Z1085 21),Z2044,(R u121 Z2973 121)⟩,⟨⟨Z471,(R (R Z4076 u32 32) u96 96),Z471,Z471⟩,Z1328,(R u101 Z2307 101),Z3210⟩,⟨Z605,(R u27 (R u15 Z1570 15) 27),(R u15 Z2401 15),Z3491⟩,⟨Z821,(R Z1866 u108 108),Z2683,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3759,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u27 Z945 27),(R u101 Z1932 101),(R u56 Z2814 56)⟩,⟨⟨Z185,Z3908,Z185,Z185⟩,Z1154,(R u121 Z2106 121),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z498,Z4134,Z498,Z498⟩,(R (R Z1442 u91 91) u96 96),Z2346,Z3291⟩,⟨Z681,(R u114 Z1757 114),Z2477,Z3525⟩⟩,⟨⟨⟨Z87,Z3810,Z87,Z87⟩,(R (R Z1011 u28 28) u52 52),(R u37 Z1970 37),(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z378,Z3939,Z378,Z378⟩,(R u56 Z1195 56),(R Z2165 u108 108),(R Z3129 u53 53)⟩,⟨(R u27 Z520 27),Z1496,Z2369,Z3331⟩,⟨Z720,Z1797,(R u114 Z2589 114),Z3591⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3835,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u56 Z2017 56),(R u121 Z2934 121)⟩,⟨⟨(R u65 Z443 65),Z4031,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1282 u81 81) u91 91),(R Z2217 u108 108),(R (R Z3184 u58 58) u64 64)⟩,⟨Z570,Z1544,(R u15 Z2386 15),Z3415⟩,⟨(R u15 Z779 15),Z1831,Z2639,Z3653⟩⟩,⟨⟨⟨Z162,Z3874,Z162,Z162⟩,(R u85 Z1106 85),Z2052,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z475,Z4104,Z475,Z475⟩,Z1337,(R u101 Z2320 101),(R (R Z3232 u59 59) u64 64)⟩,⟨(R Z615 u108 108),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2413,Z3498⟩,⟨Z897,(R Z1870 u108 108),Z2693,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z959 u17 17),(R u101 Z1936 101),(R Z2832 u53 53)⟩,⟨⟨(R Z270 u5 5),Z3916,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1159 85),Z2122,Z3100⟩,⟨⟨Z502,Z4151,Z502,Z502⟩,(R u21 Z1452 21),Z2351,(R (R Z3314 u96 96) u120 120)⟩,⟨Z695,Z1770,(R Z2484 u108 108),Z3563⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,(R (R Z1015 u28 28) u52 52),Z1983,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨Z402,Z3949,Z402,Z402⟩,Z1220,(R Z2169 u108 108),(R u121 Z3143 121)⟩,⟨(R u27 Z528 27),Z1510,Z2373,Z3339⟩,⟨(R u15 Z729 15),Z1801,(R u114 Z2593 114),Z3604⟩⟩,⟨⟨⟨Z149,Z3859,Z149,Z149⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u56 Z2023 56),(R u121 Z2938 121)⟩,⟨⟨Z459,Z4038,Z459,Z459⟩,(R (R Z1312 u28 28) u58 58),(R Z2221 u108 108),Z3199⟩,⟨(R (R Z590 u28 28) u44 44),(R Z1548 u96 96),Z2390,Z3434⟩,⟨(R u15 Z786 15),(R (R Z1843 u44 44) u52 52),Z2644,Z3660⟩⟩,⟨⟨⟨Z173,Z3879,Z173,Z173⟩,(R u85 Z1110 85),(R Z2061 u120 120),(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z479,Z4113,Z479,Z479⟩,(R u27 Z1355 27),Z2330,(R Z3237 u59 59)⟩,⟨(R u15 Z619 15),Z1723,Z2425,Z3506⟩,⟨(R u114 Z922 114),(R u101 Z1889 101),(R u56 Z2768 56),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3735,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u114 Z928 114),(R u37 Z1906 37),(R u114 Z2798 114)⟩,⟨⟨Z178,Z3884,Z178,Z178⟩,(R u21 Z1131 21),(R u57 Z2076 57),(R u121 Z3036 121)⟩,⟨⟨Z488,Z4122,Z488,Z488⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2339,Z3246⟩,⟨Z651,(R u114 Z1750 114),(R (R Z2456 u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z983 u81 81) u91 91),(R u101 Z1941 101),(R (R Z2853 u117 117) u120 120)⟩,⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1170 85),(R (R Z2141 u44 44) u58 58),Z3105⟩,⟨⟨Z512,Z4167,Z512,Z512⟩,Z1470,Z2359,Z3319⟩,⟨Z709,Z1782,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1033,(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z408 1),Z3958,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3166⟩,⟨Z542,(R Z1521 u32 32),Z2378,Z3380⟩,⟨(R u15 Z740 15),(R Z1813 u97 97),(R (R Z2615 u52 52) u59 59),Z3637⟩⟩,⟨⟨⟨Z155,Z3864,Z155,Z155⟩,(R u21 Z1081 21),(R u56 Z2030 56),(R u121 Z2943 121)⟩,⟨⟨Z466,(R (R Z4069 u32 32) u96 96),Z466,Z466⟩,Z1317,(R u37 Z2287 37),Z3207⟩,⟨Z599,(R u27 (R u15 Z1565 15) 27),(R u15 Z2398 15),Z3465⟩,⟨Z814,Z1850,(R u114 Z2677 114),Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3749,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u27 Z941 27),(R u37 Z1911 37),(R u56 Z2811 56)⟩,⟨⟨Z182,Z3896,Z182,Z182⟩,(R u21 Z1142 21),(R u121 Z2096 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z495,Z4130,Z495,Z495⟩,Z1436,Z2343,Z3261⟩,⟨Z671,(R u114 Z1754 114),(R (R Z2460 u44 44) u64 64),Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3789,(R u65 Z69 65),(R u65 Z69 65)⟩,Z992,(R u37 Z1960 37),(R u56 Z2863 56)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3933,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1189 56),Z2152,(R u57 Z3117 57)⟩,⟨(R u15 Z517 15),(R u85 Z1484 85),Z2366,Z3325⟩,⟨Z717,(R Z1788 u33 33),(R u114 Z2583 114),Z3577⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1040,(R u101 Z2000 101),(R u121 Z2931 121)⟩,⟨⟨(R u65 Z434 65),Z4023,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),Z2207,(R (R Z3180 u58 58) u64 64)⟩,⟨Z565,Z1533,Z2382,Z3408⟩,⟨(R u15 Z747 15),Z1819,Z2626,Z3645⟩⟩,⟨⟨⟨Z159,Z3871,Z159,Z159⟩,(R u85 Z1103 85),Z2046,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z472,(R (R Z4077 u32 32) u96 96),Z472,Z472⟩,Z1331,(R u101 Z2310 101),Z3211⟩,⟨Z612,(R u27 Z1571 27),(R u15 Z2402 15),Z3493⟩,⟨(R (R Z824 u79 79) u96 96),Z1867,(R u114 Z2687 114),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3760,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,(R u101 Z1933 101),(R u56 Z2815 56)⟩,⟨⟨Z186,Z3909,Z186,Z186⟩,(R u85 Z1156 85),(R u121 Z2109 121),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z499,Z4138,Z499,Z499⟩,(R (R Z1445 u91 91) u96 96),Z2347,Z3293⟩,⟨Z684,(R u114 Z1758 114),Z2481,Z3539⟩⟩,⟨⟨⟨Z88,Z3816,Z88,Z88⟩,(R Z1012 u52 52),(R u37 Z1971 37),(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z399,Z3943,Z399,Z399⟩,(R u56 Z1201 56),(R Z2166 u108 108),(R u121 Z3132 121)⟩,⟨Z521,Z1500,Z2370,Z3333⟩,⟨Z721,Z1798,(R u114 Z2590 114),Z3598⟩⟩,⟨⟨⟨Z139,Z3840,Z139,Z139⟩,(R u85 Z1060 85),(R u56 Z2019 56),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),Z4032,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1288,(R Z2218 u108 108),Z3186⟩,⟨Z576,Z1545,Z2387,Z3417⟩,⟨(R u15 Z781 15),(R (R Z1839 u44 44) u52 52),Z2641,Z3654⟩⟩,⟨⟨⟨Z163,Z3875,Z163,Z163⟩,(R u85 Z1107 85),Z2055,(R u121 Z2978 121)⟩,⟨⟨Z476,Z4105,Z476,Z476⟩,Z1338,(R u101 Z2322 101),(R (R Z3233 u59 59) u64 64)⟩,⟨(R Z616 u108 108),(R (R (R Z1602 u79 79) u91 91) u96 96),Z2414,Z3500⟩,⟨Z900,(R u37 Z1873 37),(R Z2698 u120 120),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,(R u101 Z1937 101),Z2849⟩,⟨⟨Z284,Z3917,Z284,Z284⟩,(R u85 Z1166 85),Z2124,(R Z3101 u108 108)⟩,⟨⟨Z503,Z4152,Z503,Z503⟩,(R u21 Z1456 21),Z2353,(R (R Z3315 u96 96) u120 120)⟩,⟨Z697,Z1771,Z2485,Z3564⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1017,(R u101 Z1985 101),(R u57 Z2923 57)⟩,⟨⟨Z403,Z3950,Z403,Z403⟩,(R (R Z1230 u96 96) u120 120),Z2170,(R u121 Z3144 121)⟩,⟨(R u27 (R u15 Z529 15) 27),Z1517,Z2374,Z3341⟩,⟨(R u15 Z730 15),Z1808,Z2594,Z3613⟩⟩,⟨⟨⟨Z150,Z3860,Z150,Z150⟩,Z1076,(R u56 Z2025 56),(R u121 Z2939 121)⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,(R Z1313 u58 58),Z2222,Z3200⟩,⟨(R (R Z591 u28 28) u44 44),(R Z1549 u96 96),(R u15 Z2391 15),Z3436⟩,⟨Z788,(R (R Z1844 u44 44) u52 52),Z2645,Z3661⟩⟩,⟨⟨⟨Z174,Z3880,Z174,Z174⟩,(R u85 Z1111 85),Z2064,(R u121 Z2982 121)⟩,⟨⟨Z480,Z4114,Z480,Z480⟩,(R u27 Z1358 27),Z2332,Z3239⟩,⟨(R u15 Z621 15),Z1727,Z2435,Z3508⟩,⟨Z923,(R u101 Z1891 101),(R u56 Z2769 56),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3742,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u114 Z929 114),(R u37 Z1907 37),Z2799⟩,⟨⟨Z179,Z3885,Z179,Z179⟩,(R u21 Z1133 21),(R u57 Z2080 57),(R u121 Z3037 121)⟩,⟨⟨Z489,Z4123,Z489,Z489⟩,(R (R u27 Z1367 27) u59 59),Z2340,Z3258⟩,⟨Z654,Z1751,(R Z2457 u44 44),Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3784,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z988 u81 81) u91 91),Z1957,(R (R Z2855 u117 117) u120 120)⟩,⟨⟨(R u15 Z309 15),Z3929,(R u15 Z309 15),(R u15 Z309 15)⟩,(R u85 Z1171 85),(R (R Z2143 u44 44) u58 58),(R u57 Z3106 57)⟩,⟨(R u15 Z513 15),(R u85 Z1475 85),Z2361,Z3321⟩,⟨Z710,Z1784,(R u121 (R u114 Z2516 114) 121),Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1036,(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨⟨(R u1 Z414 1),Z3959,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3168⟩,⟨Z547,(R Z1522 u32 32),Z2379,Z3399⟩,⟨(R u15 Z741 15),(R Z1814 u97 97),(R (R Z2616 u52 52) u59 59),Z3639⟩⟩,⟨⟨⟨Z156,Z3866,Z156,Z156⟩,(R u21 Z1082 21),(R u56 Z2031 56),(R u121 Z2944 121)⟩,⟨⟨Z469,(R (R Z4070 u32 32) u96 96),Z469,Z469⟩,Z1325,Z2299,Z3208⟩,⟨Z602,(R u27 Z1566 27),Z2399,Z3488⟩,⟨Z816,Z1851,Z2681,Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3756,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z943,(R u37 Z1912 37),(R u56 Z2812 56)⟩,⟨⟨Z183,(R (R Z3903 u32 32) u96 96),Z183,Z183⟩,(R u21 Z1143 21),(R u121 Z2100 121),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z496,Z4131,Z496,Z496⟩,Z1440,Z2344,Z3262⟩,⟨Z672,(R u114 Z1755 114),(R (R Z2461 u44 44) u64 64),Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3791,(R u65 Z70 65),(R u65 Z70 65)⟩,Z995,(R u37 Z1961 37),(R u56 Z2869 56)⟩,⟨⟨Z370,Z3937,Z370,Z370⟩,(R u56 Z1192 56),Z2161,(R u57 Z3118 57)⟩,⟨(R u27 (R u15 Z518 15) 27),(R u85 Z1487 85),Z2367,Z3327⟩,⟨Z718,(R Z1791 u33 33),(R u114 Z2586 114),Z3578⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1041,Z2011,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z437 65),Z4024,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u121 Z1271 121),Z2211,(R (R Z3181 u58 58) u64 64)⟩,⟨Z566,Z1536,Z2383,Z3410⟩,⟨Z777,Z1822,Z2630,Z3651⟩⟩,⟨⟨⟨Z160,Z3872,Z160,Z160⟩,(R u85 Z1104 85),Z2048,(R u121 Z2975 121)⟩,⟨⟨Z473,(R (R Z4078 u32 32) u96 96),Z473,Z473⟩,Z1335,(R u101 Z2311 101),Z3227⟩,⟨(R Z613 u108 108),(R u27 (R u15 Z1572 15) 27),Z2409,Z3495⟩,⟨Z883,(R Z1868 u108 108),(R u114 Z2688 114),Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3761,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z954 27),(R u101 Z1934 101),Z2823⟩,⟨⟨Z187,Z3911,Z187,Z187⟩,(R u85 Z1157 85),(R Z2112 u97 97),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z500,Z4139,Z500,Z500⟩,Z1447,Z2348,Z3296⟩,⟨Z687,(R Z1760 u97 97),(R Z2482 u108 108),Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3817,(R u1 Z90 1),(R u1 Z90 1)⟩,(R (R Z1013 u28 28) u52 52),(R u37 Z1972 37),(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z400,Z3944,Z400,Z400⟩,(R Z1203 u32 32),(R Z2167 u108 108),(R u121 Z3137 121)⟩,⟨(R u27 Z522 27),Z1506,Z2371,Z3335⟩,⟨Z723,Z1799,(R u114 Z2591 114),Z3601⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,(R u85 Z1062 85),(R u56 Z2021 56),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z449 65),Z4033,(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2219 u108 108),Z3187⟩,⟨(R (R Z588 u28 28) u44 44),Z1546,Z2388,Z3432⟩,⟨(R u15 Z782 15),(R Z1840 u44 44),Z2642,Z3656⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,(R u85 Z1108 85),(R Z2058 u120 120),(R u121 Z2979 121)⟩,⟨⟨Z477,Z4107,Z477,Z477⟩,Z1339,Z2325,(R (R Z3234 u59 59) u64 64)⟩,⟨(R Z617 u108 108),(R (R (R Z1604 u79 79) u91 91) u96 96),Z2416,Z3501⟩,⟨(R (R Z906 u17 17) u50 50),(R u37 Z1879 37),Z2753,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u101 Z1938 101),Z2850⟩,⟨⟨Z287,Z3918,Z287,Z287⟩,(R u85 Z1167 85),Z2135,(R Z3102 u108 108)⟩,⟨⟨Z504,Z4153,Z504,Z504⟩,(R u21 Z1458 21),Z2354,(R (R Z3316 u96 96) u120 120)⟩,⟨Z698,Z1773,(R Z2486 u108 108),Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3824,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1020,(R u101 Z1986 101),(R u57 Z2924 57)⟩,⟨⟨Z404,Z3951,Z404,Z404⟩,(R (R Z1232 u96 96) u120 120),Z2185,(R u121 Z3150 121)⟩,⟨(R u15 Z530 15),Z1518,Z2375,Z3351⟩,⟨(R u15 Z731 15),Z1809,Z2606,Z3620⟩⟩,⟨⟨⟨Z151,Z3861,Z151,Z151⟩,(R u21 Z1077 21),Z2026,(R u121 Z2940 121)⟩,⟨⟨Z462,Z4048,Z462,Z462⟩,(R (R Z1314 u28 28) u58 58),Z2276,Z3204⟩,⟨Z592,(R Z1550 u96 96),(R u15 Z2392 15),Z3437⟩,⟨Z790,Z1845,Z2646,Z3663⟩⟩,⟨⟨⟨Z175,Z3881,Z175,Z175⟩,(R u85 Z1112 85),(R u57 Z2067 57),(R u121 Z3026 121)⟩,⟨⟨Z481,Z4115,Z481,Z481⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2333,Z3240⟩,⟨(R u15 Z622 15),(R (R Z1735 u33 33) u50 50),Z2439,Z3509⟩,⟨(R u114 Z924 114),(R u101 Z1895 101),(R (R Z2778 u50 50) u53 53),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3745,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z930 u81 81),(R u37 Z1908 37),(R (R Z2803 u117 117) u120 120)⟩,⟨⟨Z180,Z3886,Z180,Z180⟩,(R u21 Z1140 21),(R u57 Z2083 57),(R u121 Z3039 121)⟩,⟨⟨Z491,Z4124,Z491,Z491⟩,Z1434,Z2341,Z3259⟩,⟨(R (R Z665 u69 69) u79 79),(R u114 Z1752 114),(R (R Z2458 u44 44) u64 64),Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3786,(R u65 Z67 65),(R u65 Z67 65)⟩,Z989,Z1958,(R (R Z2856 u117 117) u120 120)⟩,⟨⟨Z333,Z3930,Z333,Z333⟩,Z1182,Z2148,(R u57 Z3111 57)⟩,⟨(R u27 Z515 27),(R u85 Z1478 85),Z2362,Z3322⟩,⟨Z713,Z1785,(R u114 Z2579 114),Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1038,(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u1 Z415 1),Z3960,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u57 (R u27 Z1248 27) 57),(R (R Z2195 u44 44) u59 59),Z3178⟩,⟨(R (R Z559 u79 79) u91 91),(R Z1524 u32 32),Z2380,Z3401⟩,⟨(R u15 Z743 15),(R Z1817 u97 97),(R (R Z2618 u52 52) u59 59),Z3641⟩⟩,⟨⟨⟨Z157,Z3868,Z157,Z157⟩,(R u21 Z1083 21),Z2042,(R u121 Z2945 121)⟩,⟨⟨Z470,(R (R Z4072 u32 32) u96 96),Z470,Z470⟩,Z1326,(R u101 Z2304 101),Z3209⟩,⟨Z603,(R u15 Z1569 15),(R u15 Z2400 15),Z3489⟩,⟨Z818,(R Z1865 u108 108),Z2682,Z3680⟩⟩⟩,⟨⟨⟨⟨Z35,Z3758,Z35,Z35⟩,(R u27 Z944 27),(R u37 Z1913 37),(R u56 Z2813 56)⟩,⟨⟨Z184,Z3906,Z184,Z184⟩,(R u21 Z1144 21),(R u121 Z2102 121),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z497,Z4132,Z497,Z497⟩,(R (R Z1441 u91 91) u96 96),Z2345,Z3263⟩,⟨Z678,Z1756,Z2475,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3792,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1001,(R u37 Z1969 37),(R u56 Z2875 56)⟩,⟨⟨Z377,Z3938,Z377,Z377⟩,Z1194,(R Z2164 u108 108),(R u57 Z3124 57)⟩,⟨(R u15 Z519 15),(R u85 Z1490 85),Z2368,Z3328⟩,⟨Z719,Z1796,(R u114 Z2588 114),Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3833,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1044 21),Z2016,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z440 65),Z4025,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1280 121),Z2214,(R Z3183 u58 58)⟩,⟨Z567,Z1543,Z2385,Z3412⟩,⟨(R u15 Z778 15),Z1825,Z2636,Z3652⟩⟩,⟨⟨⟨Z161,Z3873,Z161,Z161⟩,(R u85 Z1105 85),Z2050,(R u121 Z2976 121)⟩,⟨⟨Z474,Z4103,Z474,Z474⟩,Z1336,(R u101 Z2316 101),Z3231⟩,⟨(R Z614 u108 108),(R u15 Z1573 15),Z2411,Z3496⟩,⟨Z894,(R Z1869 u108 108),(R u114 Z2689 114),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z956 27),(R u101 Z1935 101),Z2824⟩,⟨⟨Z191,Z3915,Z191,Z191⟩,(R u85 Z1158 85),Z2117,(R Z3099 u108 108)⟩,⟨⟨Z501,Z4140,Z501,Z501⟩,(R u21 Z1449 21),Z2349,Z3302⟩,⟨Z694,Z1765,(R Z2483 u108 108),Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1014 u28 28) u52 52),(R u37 Z1974 37),(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨Z401,(R (R Z3946 u32 32) u96 96),Z401,Z401⟩,Z1214,Z2168,(R u121 Z3138 121)⟩,⟨(R u27 (R u15 Z524 15) 27),Z1507,Z2372,Z3337⟩,⟨(R u15 Z727 15),Z1800,(R u114 Z2592 114),Z3602⟩⟩,⟨⟨⟨Z146,Z3858,Z146,Z146⟩,(R u85 Z1066 85),Z2022,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),(R (R Z4035 u32 32) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2220 u108 108),Z3198⟩,⟨(R (R Z589 u28 28) u44 44),(R Z1547 u96 96),(R u15 Z2389 15),Z3433⟩,⟨(R u15 Z784 15),(R (R Z1842 u44 44) u52 52),Z2643,Z3658⟩⟩,⟨⟨⟨Z172,Z3878,Z172,Z172⟩,(R u85 Z1109 85),(R Z2060 u120 120),(R u121 (R u114 Z2980 114) 121)⟩,⟨⟨Z478,Z4112,Z478,Z478⟩,Z1340,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨Z618,Z1712,Z2420,Z3505⟩,⟨(R (R Z908 u17 17) u50 50),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u56 Z2767 56),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,Z972,(R u101 Z1939 101),Z2851⟩,⟨⟨Z288,Z3923,Z288,Z288⟩,(R u85 Z1168 85),(R (R Z2138 u44 44) u58 58),(R Z3103 u108 108)⟩,⟨⟨Z505,Z4165,Z505,Z505⟩,(R u21 Z1461 21),Z2356,Z3317⟩,⟨Z700,Z1774,(R Z2487 u108 108),Z3568⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3825,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1023,(R u101 Z1987 101),(R u57 Z2925 57)⟩,⟨⟨Z405,Z3952,Z405,Z405⟩,Z1235,Z2188,(R Z3155 u117 117)⟩,⟨(R u27 (R u15 Z531 15) 27),Z1519,Z2376,Z3352⟩,⟨(R u15 Z734 15),Z1810,Z2610,Z3632⟩⟩,⟨⟨⟨Z153,Z3862,Z153,Z153⟩,(R u21 Z1078 21),(R u56 Z2028 56),(R u121 Z2941 121)⟩,⟨⟨Z463,(R (R Z4067 u32 32) u96 96),Z463,Z463⟩,Z1315,(R u37 Z2278 37),Z3205⟩,⟨Z594,(R Z1552 u96 96),Z2394,Z3439⟩,⟨Z792,Z1847,(R u114 Z2675 114),Z3665⟩⟩,⟨⟨⟨Z176,Z3882,Z176,Z176⟩,Z1129,(R u57 Z2070 57),(R u121 Z3027 121)⟩,⟨⟨Z484,Z4117,Z484,Z484⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2335,Z3242⟩,⟨(R u15 Z631 15),(R (R Z1737 u33 33) u50 50),Z2444,Z3510⟩,⟨(R u114 Z925 114),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u114 Z2796 114),Z3724⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
