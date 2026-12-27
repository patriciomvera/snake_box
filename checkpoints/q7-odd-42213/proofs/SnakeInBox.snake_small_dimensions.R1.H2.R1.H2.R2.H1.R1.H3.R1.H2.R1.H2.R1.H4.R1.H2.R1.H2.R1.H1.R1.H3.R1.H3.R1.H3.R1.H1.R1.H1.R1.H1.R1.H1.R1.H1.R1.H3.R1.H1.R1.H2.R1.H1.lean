import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2722851 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (lf 864779649611399312) (lf 1630279) (lf 128108608643271)) (node (node (lf 918828892453707908) (lf 3408255) (lf 918828892453707908) (lf 918828892453707908)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 1144046262788341934)) (node (node (lf 117108257235077) (lf 139650191573046) (lf 117108257235077) (lf 117108257235077)) (lf 1387141674136125460) (lf 136903762043033) (lf 8523833435)) (node (lf 10404369013426366930962) (lf 103915996946589) (lf 6376054863) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (lf 1026919682631049348) (lf 1695949) (lf 66528037642341)) (node (node (lf 7674638256168252850316) (lf 131951059927056) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16040468655) (lf 5839151123) (lf 132507192107217)) (node (node (lf 3691192343) (lf 2031736) (lf 3691192343) (lf 3691192343)) (lf 1396146124410372118) (lf 6376087579) (lf 15839494332)) (node (lf 88521223397525) (lf 69823216705591) (lf 1585320401457348688) (lf 3309867))) (node (node (node (lf 4764852231) (lf 3506535) (lf 4764852231) (lf 4764852231)) (lf 15637733541) (lf 14027432077) (lf 1639371844329701420)) (node (node (lf 12013756563) (lf 98966515908636) (lf 12013756563) (lf 12013756563)) (lf 12953460911) (lf 117112149942421) (lf 2023651)) (node (node (lf 118209782145171) (lf 126458870415456) (lf 118209782145171) (lf 118209782145171)) (lf 8254906427) (lf 12839366271999406669852) (lf 3162371)) (node (lf 10551960982613844508686) (lf 1581121) (lf 194620404039779) (lf 3522871))) (node (node (node (lf 1188959098322862084) (lf 3252619) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12483674284) (lf 14966989007) (lf 69826572574799)) (node (node (lf 46731190509573) (lf 117659824472116) (lf 46731190509573) (lf 46731190509573)) (lf 3959857203) (lf 1540282755446259734) (lf 17114783927)) (node (lf 119307280507029) (lf 35738221912093) (lf 14832738461) (lf 3227913)) (node (lf 53328528777233) (lf 869299194305052832) (lf 1062977070778040516) (lf 3211591)))) (node (node (node (node (lf 1204357) (lf 3539285) (lf 1204357) (lf 1204357)) (lf 55528894341157) (lf 1468229558850871302) (lf 131407143526599)) (node (node (lf 96216999387271) (lf 3539327) (lf 96216999387271) (lf 96216999387271)) (lf 3288719375) (lf 123709085573265) (lf 1974385)) (node (node (lf 117110136348821) (lf 123158187999296) (lf 117110136348821) (lf 117110136348821)) (lf 103915996995733) (lf 136904298930329) (lf 2056411)) (node (lf 102265051635858) (lf 7084401006900703232156) (lf 140202833862875) (lf 3178789))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (lf 1324087980348203014) (lf 1679437) (lf 15638257893)) (node (node (lf 1812111379) (lf 98966247473176) (lf 1812111379) (lf 1812111379)) (lf 12819226767) (lf 14295916691) (lf 8892402629997261095088)) (node (node (lf 47832447000599) (lf 125358553464916) (lf 47832447000599) (lf 47832447000599)) (lf 100617327796375) (lf 14967070931) (lf 1720444884832075870)) (node (lf 121506840682645) (lf 8523341879) (lf 1585320401323032608) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3342701) (lf 9597689991) (lf 9597689991)) (lf 127555161342116) (lf 15906611405) (lf 132507057823949)) (node (node (lf 29138736029715) (lf 116558702215196) (lf 29138736029715) (lf 29138736029715)) (lf 132504104607919) (lf 990910679573217476) (lf 2056403)) (node (node (lf 963870386017198214) (lf 126459138850916) (lf 963870386017198214) (lf 963870386017198214)) (lf 12685107355) (lf 123709890978005) (lf 3252619)) (node (lf 2214830097) (lf 1441187619047702576) (lf 59930162520101) (lf 3350935))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (lf 7315267629) (lf 16040714439) (lf 13503521126143398363182)) (node (node (lf 83418980732527781374738436) (lf 131953475846196) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12282405043) (lf 122609976533143) (lf 2039929)) (node (lf 119307817394325) (lf 106115557187765) (lf 69825498701915) (lf 3490067)) (node (lf 53330676293657) (lf 55531042086981) (lf 1062977070777794724) (lf 3162443)))) (node (node (node (node (lf 1409359877) (lf 3473751) (lf 1409359877) (lf 1409359877)) (lf 12148121765) (lf 127008023044231) (lf 8781695141208057757862)) (node (node (lf 113259362508934) (lf 100065222246416) (lf 113259362508934) (lf 113259362508934)) (lf 7449468967) (lf 1080987069898670284) (lf 62129856716849)) (node (node (lf 7822230220957885309074) (lf 136352327729216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 99517749035156) (lf 1117015867454570648) (lf 16846119099)) (node (lf 1286173) (lf 69823350956091) (lf 140202699612375) (lf 3211559))) (node (node (node (lf 13221798021) (lf 3342691) (lf 13221798021) (lf 13221798021)) (lf 15503581351) (lf 6241755205) (lf 136905372803301)) (node (node (lf 82814444134824463330082835) (lf 116558433779736) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 1450033) (lf 981902380739747986) (lf 1007715)) (node (node (lf 5838659591) (lf 139652204838996) (lf 5838659591) (lf 5838659591)) (lf 1107989974220161174) (lf 1810525) (lf 14093884496544365527102)) (node (lf 8117414155484147122316) (lf 106115691372719) (lf 123709890961569) (lf 3391797))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (lf 127555161325704) (lf 5436465223) (lf 15906676941)) (node (node (lf 46732801122323) (lf 126454307012636) (lf 46732801122323) (lf 46732801122323)) (lf 106114751766673) (lf 990910679573102740) (lf 1728691)) (node (node (lf 10330320810210796666888) (lf 131956831289446) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12550824091) (lf 123709890928845) (lf 3350935)) (node (lf 4362346521) (lf 1441187618913386528) (lf 13134568226422340206628) (lf 3473729))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (lf 12685025453) (lf 16040714383) (lf 132507192058031)) (node (node (lf 117108257235091) (lf 1490998) (lf 117108257235091) (lf 117108257235091)) (lf 12282388627) (lf 9076770979996205891734) (lf 25233924200)) (node (lf 7969714099905612644488) (lf 12685107381) (lf 6510338135) (lf 3375385)) (node (lf 123705863938201) (lf 1459212463857246212) (lf 57731273252903) (lf 3293515)))) (node (node (node (node (lf 2483200005) (lf 3178845) (lf 2483200005) (lf 2483200005)) (lf 15369412773) (lf 647245) (lf 1908841)) (node (node (lf 82209907356971112272592904) (lf 117657408552976) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 91277957943850287122137102) (lf 5839167571) (lf 111225344864161882050265136)) (node (node (lf 1677910035) (lf 1835104) (lf 1677910035) (lf 1677910035)) (lf 34638307680295) (lf 6241869907) (lf 16779149532)) (node (lf 51131384602653) (lf 4362592303) (lf 1144036915530088654) (lf 3162411))) (node (node (node (lf 2617319431) (lf 3539301) (lf 2617319431) (lf 2617319431)) (lf 100617059360903) (lf 100344827939109294114897932) (lf 1117024664621465828)) (node (node (lf 14161191059) (lf 126454038577176) (lf 14161191059) (lf 14161191059)) (lf 62126769446957) (lf 1531274456545771588) (lf 811059)) (node (node (lf 118207768879251) (lf 131955757547606) (lf 118207768879251) (lf 118207768879251)) (lf 4228358203) (lf 53332555767885) (lf 1148555360443547838)) (node (lf 6375858209) (lf 140200551833775) (lf 1013431976714698912) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3482023) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 163831125229612) (lf 7449731143) (lf 1957999)) (node (node (lf 29138736029701) (lf 100067638165556) (lf 29138736029701) (lf 29138736029701)) (lf 16174686353) (lf 52232641372183) (lf 16712130775)) (node (node (lf 1261025489527685128) (lf 139654083887216) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738222026781) (lf 123709890863261) (lf 3547567)) (node (lf 6510092321) (lf 106115557105825) (lf 130307766132933) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 3342715) (lf 95118293082253) (lf 95118293082253)) (lf 15906218149) (lf 53331750412305) (lf 140203773452495)) (node (node (lf 86321931657349) (lf 125356540198966) (lf 86321931657349) (lf 86321931657349)) (lf 33538661834789) (lf 136903762043093) (lf 16712122584)) (node (lf 972865490711117960) (lf 12953559221) (lf 69825364451415) (lf 3522841)) (node (lf 106113677861009) (lf 125907840311429) (lf 13208364209916567371846) (lf 3293521))))) (node (node (node (node (node (lf 155653) (lf 3391829) (lf 155653) (lf 155653)) (lf 1008911880453062800) (lf 56630687948871) (lf 131407277777095)) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (lf 1433647) (lf 12396716465226540220432) (lf 1080995317645164718)) (node (node (lf 117110136316053) (lf 1572928) (lf 117110136316053) (lf 117110136316053)) (lf 1387137825643986964) (lf 136904298930389) (lf 8523833403)) (node (lf 102814874558611) (lf 12685058221) (lf 8523604055) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 1794253) (lf 1621357445551800420)) (node (node (lf 7674638256168252850312) (lf 136349106503696) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819226791) (lf 12470404365078758055954) (lf 132507192107185)) (node (node (lf 5838675991) (lf 2080894) (lf 5838675991) (lf 5838675991)) (lf 1396149973036613654) (lf 104576584825608357357961242) (lf 2089087)) (node (lf 88521223397517) (lf 8523341883) (lf 1585320401457348640) (lf 3326251))) (node (node (node (lf 2617434119) (lf 3539303) (lf 2617434119) (lf 2617434119)) (lf 15637733513) (lf 14832738501) (lf 1639371844329504812)) (node (node (lf 7748434236364146507923) (lf 100066027552796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11879702673) (lf 121510599237829) (lf 2023635)) (node (node (lf 118209782145159) (lf 131956428636256) (lf 118209782145159) (lf 118209782145159)) (lf 94905178124558541550665754) (lf 12839366271999406604316) (lf 3187075)) (node (lf 10551960982613844475918) (lf 35738356260897) (lf 15504023779) (lf 3391803))) (node (node (node (lf 84122371432583) (lf 3375481) (lf 84122371432583) (lf 84122371432583)) (lf 1417261) (lf 16040730831) (lf 69826572574767)) (node (node (lf 46732801187861) (lf 123157382692916) (lf 46732801187861) (lf 46732801187861)) (lf 3557187603) (lf 122610110881991) (lf 16577781975)) (node (lf 88520954929289) (lf 33538661785629) (lf 8265136760400524181660) (lf 3326217)) (node (lf 53330676293661) (lf 106115624206496) (lf 1062977070778040484) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 127008023109831) (lf 131407143297191)) (node (node (lf 113809185431687) (lf 83572547584016) (lf 113809185431687) (lf 113809185431687)) (lf 7449485359) (lf 132506252353741) (lf 62129856946257)) (node (node (lf 117110136283269) (lf 125357211287616) (lf 117110136283269) (lf 117110136283269)) (lf 103915996881045) (lf 1117015867454570708) (lf 2056379)) (node (lf 119857237680274) (lf 1564735) (lf 123710025162959) (lf 3195173))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (lf 1324114368627269638) (lf 5436448837) (lf 136905372803303)) (node (node (lf 5570207763) (lf 100065759117336) (lf 5570207763) (lf 5570207763)) (lf 16040583343) (lf 14698602707) (lf 1085498367919390896)) (node (node (lf 3691175955) (lf 126458065109076) (lf 3691175955) (lf 3691175955)) (lf 105015642742935) (lf 16846151899) (lf 1720444884832075838)) (node (lf 8117288054694580748428) (lf 8523341871) (lf 123710025212065) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3244399) (lf 10134560903) (lf 10134560903)) (lf 1044931881714614408) (lf 14832738445) (lf 132507057823917)) (node (node (lf 46730922074131) (lf 117658213859356) (lf 46730922074131) (lf 46730922074131)) (lf 12953460909) (lf 990910679573217428) (lf 2056371)) (node (node (lf 963870385950048390) (lf 131956697071716) (lf 963870385950048390) (lf 963870385950048390)) (lf 16845873339) (lf 15101305051) (lf 3260675)) (node (lf 4362346525) (lf 1441187619047702560) (lf 55531981545509) (lf 3375425))) (node (node (node (lf 9731907717) (lf 3473785) (lf 9731907717) (lf 9731907717)) (lf 4094009381) (lf 13893165199) (lf 13503584177088541343790)) (node (node (lf 83418980840616371454885892) (lf 136351522422836) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12550840499) (lf 9076798002144061571270) (lf 25233924200)) (node (lf 119307280490633) (lf 106115557187741) (lf 6510338139) (lf 3522835)) (node (lf 53330676293649) (lf 46734412128261) (lf 1892455) (lf 3195211)))) (node (node (node (node (lf 2483101701) (lf 3490135) (lf 2483101701) (lf 2483101701)) (lf 11611185285) (lf 117661570228358) (lf 9076843046387410583718)) (node (node (lf 113261375774854) (lf 105562780467216) (lf 113261375774854) (lf 113261375774854)) (lf 4228243471) (lf 1008921229322190992) (lf 62129454063665)) (node (node (lf 7822230220957683957892) (lf 139650862661696) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 846776247694688404) (lf 1117015867454554264) (lf 16846266589)) (node (lf 51129237069845) (lf 35738356211759) (lf 140202699579599) (lf 3227943))) (node (node (node (lf 1105927) (lf 3375461) (lf 1105927) (lf 1105927)) (lf 12282290311) (lf 7315497029) (lf 16175145189)) (node (node (lf 10134659219) (lf 117657945423896) (lf 10134659219) (lf 10134659219)) (lf 35737416622097) (lf 1744981) (lf 1007699)) (node (node (lf 5838921751) (lf 123159664394326) (lf 5838921751) (lf 5838921751)) (lf 1107986125593821334) (lf 53332555817045) (lf 140204578824383)) (node (lf 8117414157133615890572) (lf 140200686117047) (lf 1013431976714764496) (lf 3506485))) (node (node (node (lf 11208417415) (lf 3375473) (lf 11208417415) (lf 11208417415)) (lf 385069) (lf 6376005711) (lf 15906676909)) (node (node (lf 15944596496389) (lf 131951865233436) (lf 15944596496389) (lf 15944596496389)) (lf 132504104607917) (lf 1761367) (lf 1126035161941164210)) (node (node (lf 10330320810210796666888) (lf 136354877866086) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 9224227824150620029082) (lf 15101305045) (lf 3416479)) (node (lf 6509830169) (lf 106115691421873) (lf 13134550210374361710628) (lf 3506497))) (node (node (node (lf 24740957921293) (lf 3219847) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 8781650092566125265038) (lf 140203907735759)) (node (node (lf 99516339626131) (lf 116560447045686) (lf 99516339626131) (lf 99516339626131)) (lf 12550824083) (lf 9076798002144061472918) (lf 25233924200)) (node (lf 972865490711134356) (lf 12685107357) (lf 69825498701903) (lf 3408153)) (node (lf 106113677893777) (lf 1459221259950268420) (lf 61029808365607) (lf 3342667)))) (node (node (node (node (lf 4630683653) (lf 3277149) (lf 4630683653) (lf 4630683653)) (lf 15369281669) (lf 745549) (lf 62129454243941)) (node (node (lf 6493974569610265067656) (lf 123154966773776) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702695) (lf 6107603027) (lf 13577312605488242360368)) (node (node (lf 30238247673875) (lf 1867876) (lf 30238247673875) (lf 30238247673875)) (lf 34638307581975) (lf 8255152219) (lf 16779149500)) (node (lf 51131384569877) (lf 69823350956079) (lf 1843297) (lf 3195179))) (node (node (node (lf 4764803079) (lf 3359079) (lf 4764803079) (lf 4764803079)) (lf 127005875364007) (lf 14027432133) (lf 1941613)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 1531274456545771540) (lf 679987)) (node (node (lf 100615582834823) (lf 136353804124246) (lf 100615582834823) (lf 100615582834823)) (lf 4094124083) (lf 53332555767837) (lf 1148555359906676926)) (node (lf 10551816850932691550222) (lf 864796144299327662) (lf 1013431976446263456) (lf 3424567))) (node (node (node (lf 1122313) (lf 3539313) (lf 1122313) (lf 1122313)) (lf 1433773) (lf 7449862223) (lf 69826572574823)) (node (node (lf 46730922074117) (lf 105565196386356) (lf 46730922074117) (lf 46730922074117)) (lf 8855301943827497320592) (lf 1540282755446358086) (lf 16712130743)) (node (node (lf 1261025489527668744) (lf 139654620758136) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 33539064504349) (lf 15101304989) (lf 3383707)) (node (lf 18143888220177) (lf 869299194305052832) (lf 130307766132901) (lf 3227973))) (node (node (node (lf 112710479126669) (lf 3416479) (lf 112710479126669) (lf 112710479126669)) (lf 12684992653) (lf 62128917192781) (lf 140203773452463)) (node (node (lf 99516339658901) (lf 126456051843126) (lf 99516339658901) (lf 99516339658901)) (lf 29140480991253) (lf 119311441764505) (lf 136905708339416)) (node (lf 1946378259) (lf 106115557073053) (lf 6376087639) (lf 3244315)) (node (lf 123705863905425) (lf 125908377182341) (lf 13208364209916567371814) (lf 3342673))))) (node (node (node (node (node (lf 141838207991812) (lf 3473749) (lf 141838207991812) (lf 141838207991812)) (lf 1351717) (lf 56630687883271) (lf 131407277777063)) (node (node (lf 1140973575) (lf 3473791) (lf 1140973575) (lf 1140973575)) (lf 3288719399) (lf 12396716473473078771728) (lf 1144046262788145326)) (node (node (lf 99516339626117) (lf 116561118134336) (lf 99516339626117) (lf 99516339626117)) (lf 11363464594523139899412) (lf 123709622493337) (lf 1702429936633724986)) (node (lf 120407060603027) (lf 12685058205) (lf 8523604047) (lf 3490079))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (lf 56628540203047) (lf 1794255) (lf 132506789404901)) (node (node (lf 7674638256168252833928) (lf 139647641436176) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11745419407) (lf 14430150867) (lf 1085498367919587536)) (node (node (lf 30238247673863) (lf 117661971955796) (lf 30238247673863) (lf 30238247673863)) (lf 11437260579116744491030) (lf 14967087323) (lf 69827243663423)) (node (lf 103914654638235) (lf 4228309039) (lf 12986944728738600452128) (lf 3457327))) (node (node (node (lf 4764917767) (lf 3342697) (lf 4764917767) (lf 4764917767)) (lf 15637717129) (lf 15906480325) (lf 1639370194458083372)) (node (node (lf 1220629) (lf 105563585773596) (lf 1220629) (lf 1220629)) (lf 16174686383) (lf 121510599237781) (lf 2023603)) (node (node (lf 963853893275631750) (lf 136354475212896) (lf 963853893275631750) (lf 963853893275631750)) (lf 12819341499) (lf 12839352759550854397980) (lf 3195139)) (node (lf 1318945) (lf 35738221944865) (lf 15436906723) (lf 3277117))) (node (node (node (lf 9731907719) (lf 3408249) (lf 9731907719) (lf 9731907719)) (lf 3288703013) (lf 14027448463) (lf 69826438291535)) (node (node (lf 46732801122309) (lf 125356405981236) (lf 46732801122309) (lf 46732801122309)) (lf 3959873587) (lf 122610110881943) (lf 16577781943)) (node (lf 119307817394327) (lf 11658630518499585654812) (lf 1826911) (lf 3326223)) (node (lf 35736342700049) (lf 106115489988768) (lf 1044961022799544484) (lf 3293511)))) (node (node (node (node (lf 9798992004) (lf 3408215) (lf 9798992004) (lf 9798992004)) (lf 1315079681447600132) (lf 118211393151111) (lf 9076870068535266394310)) (node (node (lf 113811198713999) (lf 85771570872336) (lf 113811198713999) (lf 113811198713999)) (lf 4228243495) (lf 123709085556881) (lf 62129856913489)) (node (node (lf 6641530511650192507012) (lf 126456722931776) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 103366241173668) (lf 1008925627905638552) (lf 17114816731)) (node (lf 119859250954395) (lf 35738356244535) (lf 140202833862871) (lf 3227941))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (lf 12282355879) (lf 6241787981) (lf 16175145191)) (node (node (lf 1812127763) (lf 105563317338136) (lf 1812127763) (lf 1812127763)) (lf 16040452239) (lf 14430134419) (lf 1085498367650955440)) (node (node (lf 5838659603) (lf 131955623329876) (lf 5838659603) (lf 5838659603)) (lf 855784546461073558) (lf 14967070875) (lf 1720444884831944766)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 123710025179297) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3285391) (lf 11208302727) (lf 11208302727)) (lf 127554490237064) (lf 15906480269) (lf 16175177933)) (node (node (lf 29139004465171) (lf 123155772080156) (lf 29139004465171) (lf 29139004465171)) (lf 11879686289) (lf 972894631594852500) (lf 1859795)) (node (node (lf 1253401) (lf 136354743648356) (lf 1253401) (lf 1253401)) (lf 12819325083) (lf 14832853205) (lf 3293443)) (node (lf 6509830173) (lf 11806208975238779502624) (lf 57731139018789) (lf 3408193))) (node (node (node (lf 10268778629) (lf 3506553) (lf 10268778629) (lf 10268778629)) (lf 7315234853) (lf 16040845519) (lf 140203907735783)) (node (node (lf 86321931657363) (lf 139650057355316) (lf 86321931657363) (lf 86321931657363)) (lf 12148170899) (lf 8191327264458147414166) (lf 25233924200)) (node (lf 119307817394313) (lf 12953559227) (lf 53332690001999) (lf 3178773)) (node (lf 88521223381137) (lf 55530505150469) (lf 61029942616135) (lf 3244363)))) (node (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (lf 15369347237) (lf 126457663250566) (lf 9076870068535266164902)) (node (node (lf 26939175854089) (lf 1179664) (lf 26939175854089) (lf 26939175854089)) (lf 7449600047) (lf 1080978823360118928) (lf 13577312605488510992464)) (node (node (lf 7822230220957885309060) (lf 1736788) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 103366241058964) (lf 1794139) (lf 16846266557)) (node (lf 51131384569883) (lf 4362592311) (lf 1008928926708973774) (lf 3309863))) (node (node (node (lf 1006706695) (lf 3391845) (lf 1006706695) (lf 1006706695)) (lf 15503646887) (lf 7315628109) (lf 16712016101)) (node (node (lf 10403094675) (lf 123155503644696) (lf 10403094675) (lf 10403094675)) (lf 62126769446959) (lf 51132995624981) (lf 1007667)) (node (node (lf 47832446984199) (lf 125358687682646) (lf 47832446984199) (lf 47832446984199)) (lf 1107989974220062870) (lf 53332555816989) (lf 1148555360443678942)) (node (lf 4228128791) (lf 140200686117039) (lf 8302034753247350751392) (lf 3522869))) (node (node (node (lf 13355901063) (lf 3408241) (lf 13355901063) (lf 13355901063)) (lf 483373) (lf 7449747535) (lf 15906480301)) (node (node (lf 29139004497941) (lf 136349911810076) (lf 29139004497941) (lf 29139004497941)) (lf 12953460881) (lf 52232641470535) (lf 17114800375)) (node (node (lf 1261025489527685140) (lf 139653412798566) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 1548349) (lf 123709890928797) (lf 3449251)) (node (lf 4362346513) (lf 106115691421857) (lf 13134568224772871192612) (lf 3522881))) (node (node (node (lf 42333143965709) (lf 3277179) (lf 42333143965709) (lf 42333143965709)) (lf 12684992677) (lf 1712209) (lf 140203907735727)) (node (node (lf 117108525670547) (lf 117659958689846) (lf 117108525670547) (lf 117108525670547)) (lf 837769598330101906) (lf 9076798001593970114710) (lf 136905708339416)) (node (lf 972861642219094152) (lf 106115557138605) (lf 6510338127) (lf 3424537)) (node (lf 123705863938193) (lf 125908377247941) (lf 56631493189671) (lf 3440973)))) (node (node (node (node (lf 4630814725) (lf 3293533) (lf 4630814725) (lf 4630814725)) (lf 125906229502117) (lf 745551) (lf 66527500755045)) (node (node (lf 7674566190327676371080) (lf 125353990062096) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819243183) (lf 5704933395) (lf 13577312604388730732592)) (node (node (lf 47830433718291) (lf 1884262) (lf 47830433718291) (lf 47830433718291)) (lf 1396149973036711974) (lf 6241869851) (lf 16779018428)) (node (lf 85837127663781805736280084) (lf 8523358271) (lf 53332690051153) (lf 3244331))) (node (node (node (lf 1543626759) (lf 3424615) (lf 1543626759) (lf 1543626759)) (lf 127005875298439) (lf 14832771277) (lf 62129722662989)) (node (node (lf 12013723795) (lf 136349643374616) (lf 12013723795) (lf 12013723795)) (lf 11215908654132681342992) (lf 1531270608053633044) (lf 1666398938913718322)) (node (node (lf 118207768879239) (lf 139652339056726) (lf 118207768879239) (lf 118207768879239)) (lf 4094124059) (lf 53332555702301) (lf 1148553160883421374)) (node (lf 10551960966120767406094) (lf 1144019871287689390) (lf 1013430876934635680) (lf 3473719))) (node (node (node (lf 13745036271623) (lf 3359091) (lf 13745036271623) (lf 13745036271623)) (lf 1532077) (lf 7449731087) (lf 62129856897103)) (node (node (lf 46732801155093) (lf 1474612) (lf 46732801155093) (lf 46732801155093)) (lf 1466419) (lf 1540282755446358038) (lf 17114783975)) (node (lf 88520954929301) (lf 35738221977645) (lf 14832804045) (lf 3178761)) (node (lf 35736342732825) (lf 106115624304816) (lf 128108474179749) (lf 3293509))) (node (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (lf 15906349229) (lf 53331750395921) (lf 131407143362735)) (node (node (lf 117108525703317) (lf 131953610063926) (lf 117108525703317) (lf 117108525703317)) (lf 33538661720085) (lf 136904298930391) (lf 16712007896)) (node (lf 3959660571) (lf 12953559213) (lf 8523604059) (lf 3293467)) (node (lf 123708011454617) (lf 116561924366468) (lf 13208337187768711561254) (lf 3277139))))) (node (node (node (node (node (lf 1106053) (lf 3490133) (lf 1106053) (lf 1106053)) (lf 29140078338053) (lf 1468220762757849094) (lf 128108608413863)) (node (node (lf 9961593105863934074886) (lf 3506559) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 4228259887) (lf 132506252353743) (lf 1144045712428351662)) (node (node (lf 117108525670533) (lf 117660629778496) (lf 117108525670533) (lf 117108525670533)) (lf 1387141674136010772) (lf 136903762026649) (lf 2089211)) (node (lf 120409073868947) (lf 12684992669) (lf 123710025195735) (lf 3522847))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (lf 56628540137479) (lf 14631420108) (lf 136904835916005)) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 14698586323) (lf 1085498367919587504)) (node (node (lf 47830433718279) (lf 123159530176596) (lf 47830433718279) (lf 47830433718279)) (lf 105015642841239) (lf 14832853147) (lf 69827243532351)) (node (lf 103914654638229) (lf 69823216672815) (lf 1585320401457250336) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (lf 96768164659336) (lf 13758931085) (lf 16175177957)) (node (node (lf 15944596496403) (lf 1277980) (lf 15944596496403) (lf 15944596496403)) (lf 106114751783057) (lf 121510330671253) (lf 2056419)) (node (node (lf 963870386017198226) (lf 139653010145376) (lf 963870386017198226) (lf 963870386017198226)) (lf 12685107379) (lf 12839366271999003951132) (lf 3227907)) (node (lf 2214830105) (lf 11806208975238779502624) (lf 1876069) (lf 3309885))) (node (node (node (lf 10268778631) (lf 3424633) (lf 10268778631) (lf 10268778631)) (lf 4094042157) (lf 14966972615) (lf 69826438291503)) (node (node (lf 83417800140907063963435012) (lf 126455917625396) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3691405331) (lf 118211661586583) (lf 16577650871)) (node (lf 88520954912905) (lf 11658617006051033448476) (lf 53332690034775) (lf 3522833)) (node (lf 53328528744465) (lf 1613893) (lf 1062975421309026468) (lf 3342663)))) (node (node (node (node (lf 1089541) (lf 3424599) (lf 1089541) (lf 1089541)) (lf 1315106069726666756) (lf 127007486173319) (lf 9076870068535266394278)) (node (node (lf 95667176464518) (lf 98965710602256) (lf 95667176464518) (lf 95667176464518)) (lf 3154436111) (lf 132506252353681) (lf 62129856913457)) (node (node (lf 7822122132367603810436) (lf 131954281152576) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 103366241173652) (lf 1117012018962530456) (lf 17114816699)) (node (lf 119859250946194) (lf 4362592315) (lf 140202833862863) (lf 3309861))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (lf 11745419399) (lf 7315529805) (lf 16712016103)) (node (node (lf 5570224147) (lf 1245208) (lf 5570224147) (lf 5570224147)) (lf 8781505959783715618958) (lf 14698569875) (lf 1085497268139327664)) (node (node (lf 47832446984211) (lf 136353669906516) (lf 47832446984211) (lf 47832446984211)) (lf 1107989974220161190) (lf 9224371956933029675162) (lf 1720444884026638398)) (node (lf 8117414157133615939724) (lf 140200686117051) (lf 123710025113761) (lf 3375413))) (node (node (node (lf 13355786375) (lf 3309935) (lf 13355786375) (lf 13355786375)) (lf 127555161342088) (lf 1695823) (lf 16175177901)) (node (node (lf 46731190509587) (lf 125354795368476) (lf 46731190509587) (lf 46731190509587)) (lf 16174686381) (lf 990909030104334484) (lf 1859763)) (node (node (lf 18143619768341) (lf 139653278580836) (lf 18143619768341) (lf 18143619768341)) (lf 16845889723) (lf 14832853149) (lf 3326211)) (node (lf 2214797329) (lf 1441187619047604256) (lf 13134568226422340206660) (lf 3440961))) (node (node (node (lf 10268844169) (lf 3539321) (lf 10268844169) (lf 10268844169)) (lf 11879686309) (lf 14966972559) (lf 132507192058063)) (node (node (lf 99516071190675) (lf 105565330604086) (lf 99516071190675) (lf 99516071190675)) (lf 12550856883) (lf 9076798002144061571222) (lf 3080313)) (node (lf 720660063086346376) (lf 103916399665309) (lf 69825498701911) (lf 3277077)) (node (lf 106113677893785) (lf 55531042021381) (lf 61029942616103) (lf 3260747)))) (node (node (node (node (lf 2483134469) (lf 3391835) (lf 2483134469) (lf 2483134469)) (lf 12148056197) (lf 126458200121478) (lf 9076870067985174806694)) (node (node (lf 44531361898505) (lf 116557896908816) (lf 44531361898505) (lf 44531361898505)) (lf 7449468943) (lf 1728595) (lf 13577312605488510992432)) (node (node (lf 1237015) (lf 1753174) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 6376104027) (lf 15906611389)) (node (lf 51129505521685) (lf 69823350956087) (lf 1144037465621479630) (lf 3326247))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (lf 15503515783) (lf 6241755149) (lf 16712081641)) (node (node (lf 12013707411) (lf 125354526933016) (lf 12013707411) (lf 12013707411)) (lf 35737416605713) (lf 51132995510293) (lf 811091)) (node (node (lf 100615582834835) (lf 126458199326806) (lf 100615582834835) (lf 100615582834835)) (lf 9076653868811560468630) (lf 51133398294557) (lf 1148555360443678910)) (node (lf 6375612439) (lf 140200551866551) (lf 1013431976714764448) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3457393) (lf 13356032135) (lf 13356032135)) (lf 483375) (lf 6375989319) (lf 1080994217999302828)) (node (node (lf 46731190542357) (lf 139648446742556) (lf 46731190542357) (lf 46731190542357)) (lf 16174817457) (lf 47834326425623) (lf 16712130791)) (node (node (lf 1261021641035644936) (lf 136355548954736) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 35738222026805) (lf 15101305037) (lf 3514795)) (node (lf 6509830161) (lf 106115691323553) (lf 13134568226422339960868) (lf 3547567))) (node (node (node (lf 86321394720901) (lf 3309947) (lf 86321394720901) (lf 86321394720901)) (lf 11611185293) (lf 62128917192783) (lf 132507191861423)) (node (node (lf 117110136283283) (lf 123157516910646) (lf 117110136283283) (lf 117110136283283)) (lf 1482805) (lf 123709622509781) (lf 16712122600)) (node (lf 972865490711134344) (lf 106115557138589) (lf 8523620447) (lf 3490073)) (node (lf 123708011454621) (lf 117111747289221) (lf 61029808136231) (lf 3178833)))) (node (node (node (node (lf 9463472261) (lf 3342685) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 181425459019852) (lf 66528037642343)) (node (node (lf 7674638247921714299016) (lf 126453501706256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 11879702671) (lf 6107619411) (lf 132507192107241)) (node (node (lf 1677910023) (lf 1966192) (lf 1677910023) (lf 1677910023)) (lf 1396149973036711958) (lf 6376087635) (lf 137454792966332)) (node (lf 85837127663781805736230924) (lf 4228341815) (lf 53332690051105) (lf 3260715))) (node (node (node (lf 2617368583) (lf 3457383) (lf 2617368583) (lf 2617368583)) (lf 1035927981531652230) (lf 15906513101) (lf 62129722662957)) (node (node (lf 14161207443) (lf 139648178307096) (lf 14161207443) (lf 14161207443)) (lf 11216124826914795126800) (lf 1531274456545656852) (lf 2056439)) (node (node (lf 118209782161559) (lf 125359358771296) (lf 118209782161559) (lf 118209782161559)) (lf 8254890043) (lf 51132995575837) (lf 9408965512754617893054)) (node (lf 10551960982613844508694) (lf 1144019321196298414) (lf 6913040483) (lf 3506487))) (node (node (node (lf 13745036271621) (lf 3391859) (lf 13745036271621) (lf 13745036271621)) (lf 1532079) (lf 14027448519) (lf 62129856897071)) (node (node (lf 29139004465157) (lf 116560312827956) (lf 29139004465157) (lf 29139004465157)) (lf 3691421747) (lf 1540278906820018198) (lf 17114783959)) (node (lf 84122774184073) (lf 35738221977629) (lf 14832803997) (lf 3211529)) (node (lf 53328528777241) (lf 106115624304800) (lf 130307497435301) (lf 3342661))) (node (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218125) (lf 62128917192721) (lf 140203773255855)) (node (node (lf 99516071190661) (lf 136351656640566) (lf 99516071190661) (lf 99516071190661)) (lf 1387141674136125476) (lf 123709622509721) (lf 2056315)) (node (lf 6107144219) (lf 12953559197) (lf 69825364418639) (lf 3326235)) (node (lf 123708011454609) (lf 125358017388676) (lf 13208364209916567142438) (lf 3342675))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25760e583950795 0x257e201856d09b5 0x258647d861f11f9 0xcb619686c50669) (w 0xc5219ac2e90661 0x13724b1c105042e 0xed413049658932 0x1acc3964967875e)) (q (w 0x25ae43d883492d3 0x202c270485590aa 0x1fa4b6c7710eb6 0x15c4270496f888e) (w 0x25ce06e830092e3 0x164c275497585be 0x21fc40549778dbe 0x25ee43f87b692f3))) (q (q (w 0xb7c0aa831f0ee2 0x83a4bfc0dd12fb 0x1d043a189818f12 0x1b3c3074983800a) (w 0x4a40aa49858d8a 0x262632d872a930f 0xc4c10c82110cad 0x262e36884c1088a)) (q (w 0x109c040808b013d 0x1b0c3648734931b 0x191c01783fe931f 0x1c2438c84c90996) (w 0x2d40c44991894e 0xd240c741a18342 0x1dc20d5c1ab0366 0x265626e899392f2)))) (q (q (q (w 0x1cb44cbc6b5063d 0x1d5c44187bf1333 0x266e40788130eaa 0x132a4cec6bb09b9) (w 0xc7a4cfc7190d92 0x268e09989a185be 0x13ba4d2c7070e31 0x3fc00649a78dbe)) (q (w 0x21f24d5c0ef1353 0x266c26e49ad90fe 0x26be24c81330b06 0x13b627686c309e5) (w 0x5460ee80d702a1 0x1c62279c12312e1 0x16fc2fc49718d7e 0x26ce28389149363))) (q (q (w 0x26de45789b59242 0x24844dcc5091231 0x21fc43149bb915e 0x26fe37789bd90fa) (w 0x132a4e0c7070e39 0x21fc40049c38206 0x217435e49c59016 0x21ec3e6485d8eb6)) (q (w 0x272632389a4938f 0x272e489890f1216 0x22fc4e6c3791381 0x21fc41149cf915a) (w 0x169c4e9c87d13a3 0x1c1c1c1871c93ab 0x2464282891493af 0x276e41285a493b3))))) (q (q (q (q (w 0x245a4eec8230b4d 0x20424efc91909fe 0x1eba4f0c83f10b2 0x21ec40149e392f6) (w 0x1bba4f3c82513cb 0x209c3aac75510ce 0x202e4e8880a93d3 0x200c3a988250b51)) (q (w 0x27ae40584da93a3 0x208c3ad887d0e5d 0x20ae416882a93db 0xc0a4e3c9c70f61) (w 0x1d5e40387570f66 0x1cb24f7c6b30e51 0x219437749f193aa 0x27d640189f38ea6))) (q (q (w 0x1c6a4fbc499097a 0xe5c39649f98e0e 0x27f643f87ca93f7 0xf3c3aac7550f9d) (w 0x280630e893e93ff 0x1d6c501c7cb079d 0x25ec3e54a0590fa 0x28261088260940f)) (q (w 0x982505c6c5061d 0x259c4984a0d8596 0x27ce4f987b0941f 0xc72508c2df0606) (w 0xf92149c293051e 0x113438f4a1385ae 0x285e16f8302942b 0x286636a86d91279)))) (q (q (q (w 0x245450dc10311b9 0x287e43f8852943b 0x24ba510c6db0df5 0x1c82511c8eb0206) (w 0x1b2c38d4a258c8e 0x23b40818930944f 0x28ae10c830c9453 0x107c3d088210fe1)) (q (w 0x1b6437c4a2d84b2 0x28c64908917145f 0x1be2519c2330665 0xbb41874a358db6) (w 0x3251cc0f7146f 0xb5c1ee4a3b81ee 0x191c33a86a6947b 0x29061bc871c947f))) (q (q (w 0x1e8e12c87510f45 0x290e3d8887b10c9 0xcc2522c4a50995 0x8cc1964a478dc2) (w 0x292e4b383dc9493 0xcc2526c3790422 0x8cc02c4a4f85e2 0x294e1c2871c94a3)) (q (w 0x1cba52ac70b04c1 0x157c2654a578cb6 0x296e174830e94b3 0x1ec252ec26f04c1) (w 0x19343904a5f90f6 0x1eca531c56114c3 0x299e4038a65905a 0x245a3abc7570979)))))) (q (q (q (q (q (w 0x2012534c9210a02 0x12f4402c83710b2 0x188445b4a6b8ba6 0xe141874a6d9176) (w 0x29c6116832c94df 0x21f2539c3b704c1 0x281439749fd93fa 0x27464e884be940b)) (q (w 0x29d618986d1099d 0x1bda403c82d100d 0x7f446d4a778daa 0xb5c1284a7991c6) (w 0x7c40f7890894f7 0x219e434886694fb 0x2a063768a7f8f9e 0x27944324a83879e))) (q (q (w 0x20ee43f883a950b 0xcca543c7010e59 0x14ba544c6c30da2 0x155c2d94a8b8e12) (w 0x2a3e3708332951b 0x12f2548c54f084d 0x1e8412c4a938d76 0x2a5636a86f88f43)) (q (w 0x93a43eca1f10f9 0x156c5294a1f846e 0x12bc0c2852e952f 0x2a6654286ea830b) (w 0x1ad41814a9b897a 0x2a7e2f6872e953b 0x2a86165821104a1 0x1372551c2cf0d5d)))) (q (q (q (w 0x1b9c1994aa592d2 0x29be1748a6e954f 0x2aa609d81370019 0xdfc1f24aab9202) (w 0x281c1e54aad83de 0x1d6c3db8320955f 0x1ede0858a3a8eb7 0x28ee1cb8aaf0639)) (q (w 0x1b4a558c0f902f1 0x21a440747118e22 0xf3a559c883101f 0x1cd255ac1d9073a) (w 0x21a43dd4ab78e0e 0x1eee396831d1106 0x1e7455cc8610e8d 0xe0c1304abb800a))) (q (q (w 0x2ae43f64abd86e2 0xc4255cc41f000a 0xb7c17f4abf9412 0x2b0e43087ec9583) (w 0x136a562c2e90621 0x15dc2d34ac78ade 0x2b2e1cb83ce9593 0xc3a566c6510bc5)) (q (w 0x1ae418e4acf86aa 0x2b4e16f831c95a3 0x2b561b9838704c1 0x24a548c5611521) (w 0x274c3964ad7854a 0x7642bb89f095b3 0x1d443a749f1873a 0x12e435b85ce8e9f))))) (q (q (q (q (w 0x1d463a98803106a 0x178241ac2ef0da5 0x204a56dc4b907ce 0x2b763df8813905a) (w 0x98251bc0f3146d 0x4145374adf85de 0x2b8e1cb8ad295c3 0x12ea572c7090da5)) (q (w 0x1bda573c53b01c6 0x181e3038ae98dae 0xc8a4f5c9eb0b45 0x279c2d14aeb8f7e) (w 0xc044e383ca95db 0x1ab413986a495df 0x2bce40585a295e3 0x98257acadd09c1))) (q (q (w 0x2b74190470f8e1e 0x1de63ac877895bb 0x230257bc47f0b4d 0x1d1c0024af981ae) (w 0xd544ba47478e92 0x12ec4e28ac68e93 0xa6c1ee4afb8932 0x12ac3884afd8546)) (q (w 0x8ec56f833095ff 0x2c0e06284be9603 0x1f02582c2e90619 0x8c413047c18eb2) (w 0x2c2606e8a16960f 0x246a3acc7590f69 0x2aec12c47b587de 0x8141f385e49577)))) (q (q (q (w 0x1e763ce82589617 0x107a586c23511e1 0xdbc13047ed8fda 0x2c3e462836f8702) (w 0x2afe365834b157d 0x20a442bc85910ad 0x2c4612e83ba9053 0x1dca4e8c53b13a1)) (q (w 0x231a3d8c7b110f6 0xb41874b1381ae 0x9d613a830e962b 0x25fa58bc0dd0605) (w 0x2be258cc1210752 0x30417a4af981ba 0x2c76049809e9637 0x2c6258fc6b513f5))) (q (q (w 0x11fc44a4b2183a6 0x2c9603b81b29647 0x178a593c7cf079d 0x4841914b298ca6) (w 0x7a40ef88c49657 0x2cbe35a872c965b 0x12598c9e50ee5 0x2caa3a0c7430e82)) (q (w 0x200c25d47438752 0x14ec25d47538ea6 0x261c4c984de9007 0x168a4c9c4990252) (w 0x77c2d14b2b8a76 0x2cd608b84e09667 0x2cde25d8b3102a9 0xc8259ccb310975))))))) (q (q (q (q (q (q (w 0x21a43ba4b3b8242 0x2cf60aa87cf0eeb 0xc8a59fc0c502a9 0x2bcc5634b41872a) (w 0x1c1c39b4af38ade 0x2d1624c8ac69687 0x15745a3c54d084d 0x2d2e34885a69693)) (q (w 0x17925a6c5711279 0x3640ad4b4f87f6 0x2d4e27c86fa96a3 0xc025aac5710b4d) (w 0x29960aa877714ca 0x202e270880b0b4d 0x1b4a5abc3fb09a1 0x1bea5acc4a905e2))) (q (q (w 0x14ec57d4b5b8a0e 0x140437d4afb81c6 0x2d7e1d489ae96bb 0x12ea5b0c39515a5) (w 0x13ba5b1c5d1100a 0x7642d14b65894a 0x2da62bb85a296cf 0xc025b5c5090df9)) (q (w 0x2cf41e849e393c6 0x160c1ce872c96db 0x2dc635c85d096df 0x2dce356843f0d4d) (w 0x137c5bac6b70bf1 0x2de606b88c296ef 0x1b1438d85db0619 0x2dee37e86f90d7e)))) (q (q (q (w 0x259a5bec0b3021d 0x2dfe1ef83e505a2 0xc325c0c4fd145d 0x9cc38d86cb04de) (w 0x2e1632d87289707 0x5f60be817f1459 0x1be25c3c8691105 0x9741de4b898a06)) (q (w 0x1c0a24b8b84b6 0x19ec1304b8d8012 0x2e462c584ea971f 0x2c561748b151609) (w 0x1b9c0a084ad09e1 0x2e560a0800c9727 0x1b9c1d9858d0e71 0x13d42d684f0972f))) (q (q (w 0x25944e284ba9733 0xdac1bd8260938b 0x2ce659c81529737 0x2e7602a80570665) (w 0x28b25cfc4690d09 0x17f25d0c6650cce 0x170c3074ba38d6e 0x2e9e0268176974b)) (q (w 0x2e6a42ac8550d2d 0x2ea61f183e50762 0x173a5d5c6b10bf1 0x2e1c41e4805900a) (w 0x20fe42c883e970f 0x2eb6243858b0b75 0x20da5d7c4010c2d 0x3ec18a483790b2))))) (q (q (q (q (w 0x2ece02a86169763 0xc3a5dac29b07c5 0x31438e8bb78d96 0x2ee625c84bd0a62) (w 0x195c5ddc27307c9 0xec41698260977b 0x2efe1ef83e5075a 0x218a5d1cba309bd)) (q (w 0x1bac2708bc192f2 0x26f64de86ea9787 0x12643758bc109b9 0x2f1e1d68260978b) (w 0xcba5e4cab312c9 0x13ba5e5c6e10766 0x19643064bcd8b62 0x1bac54284ba979f))) (q (q (w 0x2f46323871a950b 0x2f4e496865b1255 0xbac52ec29d14b9 0x2f561f2830f062a) (w 0x17925ebc1030999 0x160c5e24bd9804a 0x2f76367830c97b7 0xf8a5efc6cf0621)) (q (w 0x12945eb4be18542 0x2f96150873697c7 0x2025f3c43f0b79 0x1d3c0024be9889a) (w 0x67c039817c8e9f 0x13b2039c1c9033a 0x8f4199419d8b0e 0x2fb61a283bc97d7)))) (q (q (q (w 0xc42539c3b914e5 0x196439b4bef843e 0x2fce153832e97e3 0x1b8438383b90e6e) (w 0xcd4151833297eb 0x121c3564bf785d2 0x1c2c5fb826097f3 0x16fc2fd4bfb8d7e)) (q (w 0x2ffe372833497fb 0x300619a8bf717d9 0x269a13ac2750621 0x219437549a78b1a) (w 0x24003814a9807 0x88c1c5832c980b 0x302632d8696980f 0xcb23eac7d70fa9))) (q (q (w 0x29cc19a4c0b8536 0x303e2df85fc981b 0x160c5b78ab309b9 0xba4600830e9567) (w 0x30363708c0c9803 0x2af2608c2790e41 0x1cda609c2e917ea 0x2e43694c158e1e)) (q (w 0x5240058146982f 0x2c003810e828f 0x3066029832e8293 0x20f260dcb870e5d) (w 0x154c265483d90d2 0xdf41b6826090d3 0x2f3e2008bce983b 0x307e60e82a11685)))))) (q (q (q (q (q (w 0xf8a610c5c30c19 0x2712605c3b11816 0x9426649c58932 0x1e1e3eb87869847) (w 0x1c3a612c5d90e31 0x309e39e87390cea 0xfcc20f8ac30fb5 0x30a636385e69587)) (q (w 0x2f561bc8bd507bd 0x1cee39d86bf0e79 0x2b5a39ec02b12dd 0x1b6c19a405180a2) (w 0xd461a88b1a92df 0x2d4a56bc6db0ded 0x13ec5f14b1b8db2 0x2d060998b4096a7))) (q (q (w 0x2c025c1c3831705 0x1d340024b018dca 0x1d163a280048e9b 0x2c2002c74b0009) (w 0x1dac058474b8ed2 0x1da63cc82588163 0x9623b5c79b04b1 0x1e9414c42598f3e)) (q (w 0xd0e3e183428533 0x107a3ccc7e9083d 0x1fbc20f479b8fd6 0x1e963f8841e8f3f) (w 0x10e220fc7f3083d 0x1ff425144398fea 0x128e3ff84a28f87 0x1702291c8170a45)))) (q (q (q (w 0x217c35e45c19062 0x1fa643a87048d7b 0x1c123f5c8790e09 0x21fc3c1470590ee) (w 0xd0e43d83428f07 0x1af2291c87b0a45 0x216414c46bd90f6 0x1dde41687768533)) (q (w 0x1d2a3c2c82d0f09 0x1f5c3c0474b905a 0x1d9e3eb87668f03 0x1da2058c7d70161) (w 0x21c43cc476990e2 0x1e2e439878a8f33 0x1daa3a2c8730e89 0x21cc3cd476b90e6))) (q (q (w 0x1d8643087608f37 0x1e4a3c6c8610f19 0x21843ed479390c2 0x1f6e43087e28faf) (w 0x962002c84d0009 0x21343cf4259909a 0x1df6410877c8f3f 0x1f923eec8210fb9)) (q (w 0x20843fc47e39042 0x1fbe410881c8fcb 0x1e923a6c8210e99 0x1f243b247a59042) (w 0x1dfe3e4877e8ecb 0x1d8a3cbc7c90f2d 0x2c0419647638f92 0x1fc621189908f93))))) (q (q (q (q (w 0x26321e9c3d3183d 0x1ae418147f3800e 0x1fe654083d08feb 0xe544d18a07078d) (w 0x1ff61ce8a82878f 0x1ffe17182e11575 0x205e1ca8133063d 0x8d440ec6e50c25)) (q (w 0x20b63e0831e9043 0xb3c1c448319112 0x1c8438c86af0e16 0x109a426c6330c8e) (w 0x1c7242cc5890b1e 0x218632b885f84fa 0x132c26884450d92 0xb6a438c553133e))) (q (q (w 0xea44d14873853a 0x1bb4521830090eb 0x291a43cc2df10ef 0x29fc1e5487b94e6) (w 0x26361ce86ef10ff 0x1bb24c8c35f0ff1 0x29fe1ce887f90fe 0xeea580c35f1319)) (q (w 0x1c1c55b87390556 0xe741ca890097c7 0x30ae16f8816983f 0x2572616c2bb1505) (w 0x85c1884a819502 0x2392618c2e9185f 0x2562619c8e90c42 0x23f261ac94f0c42)))) (q (q (q (w 0x246a61bc8f90c42 0x18844a84c398c42 0x8cc0064c3b8c3a 0x1c6261fca89187b) (w 0x121c2d9486190c2 0x310e1ca88f09883 0x3116264844510c1 0x311e2a989a50e0e)) (q (w 0x268a1e3c35f078d 0x25924f1c2df13c6 0xed41f14c499336 0xf4e60e83d31897) (w 0xf7c16382d1178d 0xec41f14bc787ca 0x2f1c60e82c7189b 0x31461f384ce989f))) (q (q (w 0xc7a1e9c3d307bd 0xaa404d4c5385ba 0xb41864c55853a 0x127424d8ab898af) (w 0x112413c865698b3 0x1c6c38e830d18b7 0xc0262ec6bf0d8a 0x317e52f89e51526)) (q (w 0x1c8438e827314a9 0x1b6427c86f894ab 0x318e383873898c3 0x982629c12118a5) (w 0x1d1a168c2d1058e 0x15a45434c658236 0x11dc23d841e98cf 0x31ae31e869498d3)))))))) (q (q (q (q (q (q (q (w 0x168a636c6c909e1 0x4844cc456b8ad6 0x274c2d14c6f8752 0x31c6299856918ce) (w 0x46c639c2e7063d 0x31de2b485a298eb 0x1b7c6314c798a66 0x15ae299856a98f7)) (q (w 0x31f6065811902a9 0x12ea63fc4490cad 0x208c4f289ad12d2 0x109a640c5a3104a) (w 0x1aec18f4c838b22 0x27944bd84bb190b 0x4840aa87730ee2 0x3226385871c990f))) (q (q (w 0xd9c3e2c2590f89 0x16002876e86cf 0x1cb23b7c53518ed 0x15dc3974c778aca) (w 0x112438e4c8b8752 0x323e08584ca991b 0x17e2648c0c70e99 0xc72649c5bf0cb6)) (q (w 0x11ec2d44c958d6a 0x32661d1872c992f 0xc7a632c12518c9 0x63c0d74c9b8242) (w 0x1f044d68998835f 0xf8264ec82f1046 0xac1ff4c9f8716 0x1cfa223c4cf088e)))) (q (q (q (w 0x50c5ca4ca18dbe 0xa1c145872a9947 0xa1c145872e994b 0xa1464a8ca4994f) (w 0x1e643fb4c95850e 0x9a432144838906 0xfc43a787de8c87 0xa9c55e47df8036)) (q (w 0x32a635c85fc8fef 0x32ae14382850645 0x17f2002c00501d5 0xa145fe40eb808a) (w 0x20dc4354cad8516 0x20de2df86f10ba2 0x12ec25f83e918b1 0x115c22d85f8995f))) (q (q (w 0x32ce1bc8a5a9963 0x21ba075c04301d5 0x1bc40ac8cb58ef2 0x1eae3a387aa996f) (w 0x70265cc5bf0b9d 0xde44fc4cbb8302 0x32fe1bc8b04997b 0x330621884350bad)) (q (w 0x206c06580c70a89 0x330e3f6879f0e8e 0x331618986cb0e39 0x1e8c4244cc786f2) (w 0x1c0c39646438c86 0x10d42e74cc98722 0x333665a86f29997 0x133a667c5bf01d5))))) (q (q (q (q (w 0xd541e54cd1894a 0x335631d871899a7 0x15cc2d384550e51 0x3366018800c99af) (w 0xcda65dc2891975 0x1b9c19a4cdb8476 0x337e3588cd699bb 0x13b2670c38b0e59)) (q (w 0x8142eb4ce38aca 0x338e2008ce299cb 0x1caa673c399079d 0x19cc55b4ce98e06) (w 0xe0c32789f899d7 0x33be3ed87ec99db 0x33c6338823b0c1d 0x33ce3738ca309dd))) (q (q (w 0x1c1c6768a730e71 0x1dd43e783ca99eb 0x33e63c281c299ef 0x25ec4d68b1f063d) (w 0xb244b38c14963f 0x42452d4c1585a6 0x26b43964cfb86ee 0x33fe20084ec99fb)) (q (w 0x184c30682a704c1 0x1c7432786c70e16 0x110c1ff4d018e42 0x3dc681c4cb099a) (w 0x1c2c38d4d058012 0x342633886149a0f 0x2af4685c64f0e35 0x1f044214d0d84c2)))) (q (q (q (w 0x1e92688c31d1a1f 0x1fb2689c5730ad2 0x132a68ac5730ad2 0x168a68bc4a509f2) (w 0x35c6434d198a62 0xb4c1648260990f 0x347667689669a37 0x321a68fc6cb0621)) (q (w 0x31a42d44c878a76 0x1f2c4bd831e9a43 0x349621585ce9a47 0x2c9a58fc397163d) (w 0x2c7c5014b278eea 0x279c25d4a03872e 0xc3a694c5a31a4f 0xaac3414c5798ae))) (q (q (w 0x34b663d8ab71a57 0x32646cc8d13f1 0x274c3944d2f895a 0x15744d249d38b46) (w 0x1b5437a4d318c9a 0x34d61598ce69a67 0xf3a69bc9e90b45 0x147c35e4d39995a)) (q (w 0x4841ca831e9a77 0x34fe22283fe9a7b 0x101a658ccb10b4d 0xe540e14d41808e) (w 0x89418e4d438242 0x89c1904d458726 0x1e843ce874d18ca 0x115422885f89a8f)))))) (q (q (q (q (q (w 0x8141884cb19962 0x28c00f80a09a93 0x35362ba85a69a97 0x13aa6a7c22d065d) (w 0x36c25f4d518b22 0x219c3754d5387de 0x355e2d18d55904e 0x180c6acc4690829)) (q (w 0x119c27484128c07 0x2fc25844e980aa 0x1b6428086f88963 0x3576415886c9ab7) (w 0xcb26afc1e31655 0x3ec1874d61822e 0x359635e88809ac7 0x2d0a6b3c4991509))) (q (q (w 0x16ac38e4d698dc2 0x35b632387189ad7 0x13426b7c5091469 0x1b841e94d718aa6) (w 0x346c62643d38766 0x35ce5df836d183a 0x1a6a5f5c6e517d5 0x25ac6014d7590ae)) (q (w 0x1b743368c149807 0x162c0278414982b 0x2a526bbc4ef09e2 0x25e426e4d798a12) (w 0x5d26bec8231af7 0x13726bfc333009a 0x35f42d14d818d66 0xf7435189f89afb)))) (q (q (q (w 0x1a8e5a18675183a 0x5e26c1c2390659 0x25e44b24d8580d2 0x4fc54484f09b0f) (w 0x362e23384149b13 0x12b42788d8d89de 0x15dc52b4d8f8db2 0x35545954d91873a)) (q (w 0x365609989649b27 0x5e26cbcd550b51 0x35f26ccc1730096 0x1f641f94d9b8d66) (w 0x1e40524d9d8e82 0x3686329871e9b3f 0x368e325821d0bc5 0x1bda6d2c1331b0d))) (q (q (w 0x183a6d3c6d70c56 0x2d52303c60d0c0e 0x218c3754b5583b2 0x36ae2e185e29b53) (w 0x2fca318c6310ded 0x12942784bf38556 0x1b6c60c896e9b5b 0x1acc6bd4daf85d2)) (q (w 0x27c62d389f11046 0x1a8a6bdc04b013d 0x157c4e04db19a3a 0x1a5a6dac37f1b67) (w 0x2b642d14db78562 0x36e6330872895b3 0x17e26ddc27307b9 0x18c24f0c4e113c2))))) (q (q (q (q (w 0x1a526dec64712e2 0x1b546314dbf90fa 0x1ce45f9870e9b83 0x2dda6e1ca730e76) (w 0x1dc25bbc9791076 0x160c4e24d879b0e 0x371e0918bda9b8b 0x12f26e4c5530e41)) (q (w 0x7fc6274805900a 0x372e0a18dac989f 0x37362df861b0ba1 0x12ea6e7c49f1af9) (w 0x137a6e8c5170a3e 0x2f043774dd38252 0x375e4fa84b89bab 0x1bbc6ecc97b10c5))) (q (q (w 0x170c3694ddb863e 0x377e16f83009bbb 0x3786264802f0995 0x5526f1c06d1561) (w 0x3540aa4de58ef2 0x37a60f481549bcf 0x12fa6f5c0d71325 0x266a6f6c0d70a76)) (q (w 0x357a6f7c56f072e 0x19d439d4df18ade 0x37d60eb8af69be7 0x4cc2b881cd1af9) (w 0x37e643186ee9bef 0x16e24e1c5051385 0x375426f4dfb891e 0x37fe10c83149bfb)))) (q (q (q (w 0x380636e866d0e69 0x1cea03ec07d0355 0x38c18041ab8b1e 0x381643686ee9c07) (w 0x1c82703c6e309e1 0xdfc38e4e0986fe 0x383616b8aac9c17 0xc52707c3fb099d)) (q (w 0x157c38f4e1186f2 0x1c1c1be871a9c27 0x1e341074e158ca6 0x38663838a969c2f) (w 0xc02416c82d1029 0x7c0b84e1b8eb2 0x20e270ec0f90366 0x119c27848398eb2))) (q (q (w 0x13e42774e1f89de 0x32742d14e218db2 0x388e0f483950242 0x389627884670b2d) (w 0x5ba713c2df1935 0x1b5c37a4e2980de 0x38b628188689c57 0x38be26584430999)) (q (w 0x25da718c02502f1 0x348c1e54e338816 0x38d60e985a29a47 0x18ae36b862b0de9) (w 0x389a715c6271c55 0x38e63e08e378752 0x13ba71dc55109a1 0x195a71ec4eb00aa))))))) (q (q (q (q (q (q (w 0x10342764e3f888a 0xe540ec83ce9c83 0x129427c8e3c9c87 0x1e143df4e458db2) (w 0x34f41ca81bf0f0b 0x191c2f14e478242 0x2b341fe85e49c93 0x393602984f09c97)) (q (w 0x35c436185d90de9 0x19341ff4e4f933e 0x34ac39c4e518c8e 0x394e36a8d2b8e6a) (w 0x2bda72ac067049d 0x1ad46ed4e5783ce 0x396607e8a589bb7 0x395272dc4a509f6))) (q (q (w 0xd240c44e5d85ae 0x18ec7094e5f8e3a 0x1afc3648e3c9cc3 0x39960d2871c9cc7) (w 0x16da5f3cbe70e41 0x7741e54e6783fa 0x38163bb8e049cd3 0x7441e54e6b82b2)) (q (w 0x1aba737c3951cdb 0x4846f24e7185ae 0x30a6f2c6f110de 0x4e407782ed095a) (w 0x92415183e29ce7 0x39de3aa83d09ceb 0x1aaa683c6471a0d 0x4f47204e79853a)))) (q (q (q (w 0x179273dc58b1c83 0x161c5454e7d8b86 0x3a0616a83e49cff 0x14ba741c3970791) (w 0x1cea742c5890e1a 0x1c62743c46108c6 0x10fc2648e898d92 0xe5c18f4e8b8876)) (q (w 0x4a4747c2df1d1b 0x3a4e2558e3c9d23 0x1bea74ac54b10c1 0x18dc37e4e978c5e) (w 0x3a6e1378b289d33 0x1bda74ec9d50e5d 0x118c3534e9f8c6e 0x1a9a751c6af1d43))) (q (q (w 0x78c1e54ea58cee 0x3aa62b885a29d4f 0x1aaa755c41509d5 0x2a6425c4ead9d0e) (w 0x3ac60ec83ca9d5f 0x291608184fb1489 0x2e5a759c4ab09dd 0xbc41994b978e0e)) (q (w 0x35fe09d8d7e9d6b 0x3ade38f863b0d39 0x1be275cc6e7066d 0x14c466a4ebb8a0e) (w 0xecc1964cd58b9e 0x3afe1af8a7e9d7b 0x2692760c5530991 0x8d41994ec38aa6))))) (q (q (q (q (w 0x3b1e08183109d8b 0x3b26012802f02e9 0x1b9c026804f1b11 0x3b3621185969d97) (w 0xc025b2c6e716c9 0x72c5804ecf85ba 0x36ee6dd89f89603 0xc42768c5310e3d)) (q (w 0x33aa769c21901de 0x8645624ceb8b1e 0x3b5e4ce83209dab 0x13b427784111a5d) (w 0xbac1864d2f8dc6 0xb045064ed98432 0x19c416286a6941b 0x93a76dc72115aa))) (q (q (w 0xcba76ec231058a 0x12646fe4edf8dca 0x2b9c0e68aec9bfb 0x1b743064ee18a76) (w 0x10d428b841e9dc7 0x20d637288349dcb 0x3b9e1d083a71459 0x8a237ac5030de9)) (q (w 0x3ba62fc85fd0522 0x1d3a775c5c31041 0x39fa776c0d101ca 0x35a273fc54b0956) (w 0x267418f4d6994e6 0x25e44bd81291ddf 0x9f41a282609de3 0x379a779c71d0e32)))) (q (q (q (w 0x7c1234ef5838e 0x84123401f8052 0x1ffc1804029805a 0x1b7c2558d508fff) (w 0x48c6ea84dc9aa3 0x13fc2764ef78932 0x18a47754ef9827e 0xab423886829dd7)) (q (w 0xc8402384de855b 0x21bc43187c112f2 0x11442044471826a 0x3bf62b78aa49df7) (w 0x204c4b24eff872e 0x268c0998f018f7e 0x1c163d287049e07 0x25a2782c4970d79))) (q (q (w 0xe746ea84dd137e 0x33340aa4f078b06 0x3c2e07f8bee9e13 0x55260bc34f182d) (w 0x2f5a67bc11719ee 0x42c6174bd78a0e 0x28ce0a18a32985f 0x29fa786c0ff1861)) (q (w 0x56a787c3550396 0x55265ac6ef196a 0x16c1284f119c0a 0x3c1e0918f069e27) (w 0xd4c11980bb0289 0x72c1e54f15865e 0x3c662b284dc9e2f 0x212a5d2c23b1749)))))) (q (q (q (q (q (w 0x27bc26e484b8fb6 0x3c6e765817693df 0x1c6a78ec6d10621 0x137278fc5570cae) (w 0x1b745a14add95ba 0x1c7a791c66d1e43 0x14c431d8f2586aa 0x7ac2d4869d0ff2)) (q (w 0x13d2793c2bb08fe 0x1f0a304c6d30c12 0x306c2fd47c38f3e 0x3ca600383fe9837) (w 0x3422795c44507f9 0xda476c4d098462 0x183c234841286d3 0x3cbe033816e9e5b))) (q (q (w 0x18b41274f318276 0x3cd679688209e67 0x3aa279bc5030df9 0x74c2d34f3983a6) (w 0x113413f86569e77 0x3cfe28581729e7b 0x288264bc539192d 0x156c38e4f418a1a)) (q (w 0x3d1636484ce9e87 0x30727a3c1f907c5 0x11842de4f498cea 0x3d360fe8e671e97) (w 0x15127a7c39d0795 0x1acc5634f51885a 0x2e927a9ccd708a2 0xecc5a14ba58dca)))) (q (q (q (w 0x1b40bc4f558dc2 0x1abc23186869eaf 0xc41fe46878d4e 0x193424586ae9eb3) (w 0x2f9e2ab8be69eb7 0x3d760fd848f0b75 0x3d7e25284f710d1 0x38a27b0c37f14c5)) (q (w 0x2e1c5c24f6383da 0x38862528e209ecb 0x333a607c61d181d 0x1b5c3034f678c3a) (w 0x3a2e21e8e8a8c0f 0x372a7b4c6d50e71 0x1b9c5194dcb8dce 0x3b763168edc9467))) (q (q (w 0x1fc2684c62d1a11 0x186c64947f18a9a 0xf1e0e583c69927 0x362241bc61d106d) (w 0x7446a14d898dce 0x363e0058d8e9a87 0x34d2646c7071919 0x1b8467a4d3583aa)) (q (w 0x34b636f8d2c99eb 0x391a73ac2c11ce9 0x1b846e14e4783a2 0x182637186089b87) (w 0x3b6a4f8c56f13e1 0x2408a4edb8c5a 0x1b0430a41118222 0xbb476941158c22))))) (q (q (q (q (w 0x18562548d048c23 0x107a682c211197d 0x3242769c5330a72 0x2edc52940d381a6) (w 0x32462af8109070a 0x1c847b5cf3d0365 0x3dbe10583029edb 0xd5425d8a67060d)) (q (w 0x299e38c871b0a62 0x63e0d88009031d 0x1b4a0d8c55b1189 0x11143904f718b8a) (w 0x3b5a7bac3ff1ee7 0x3d6276bc97b12f2 0x18dc56b4f778886 0xc0c41c85d29ef3))) (q (q (w 0x3dee28785b69073 0x2aa26c3cd8702a9 0x1eac15f4f7d81fe 0xce419d831c8f57) (w 0x2b4656885fa9eff 0xffa7c0c28b050e 0x55a7c1c0310bba 0x1b843694f858252)) (q (w 0xe0c3904f878e0e 0xe41144f898c9e 0x3e3609c800c9f17 0x376418f4f8f827a) (w 0x1c0894f918de2 0x18f42e74f938016 0x1d043b680e69f2b 0x361607f8d8481cf)))) (q (q (q (w 0x384608182171c21 0x2d327cbc3ff099d 0x30e448f4b4d8aee 0xbb472a800c9f33) (w 0x3e6e1608103061e 0xc3c176822f0019 0x19ec39f4f9d8206 0x35f27cfc565169a)) (q (w 0x355c4da4fa18266 0x2d344b38f9e9f47 0xaac5d94f9f9f46 0x2ece0b783db0296) (w 0x3e8e1ff84450e3d 0x7147cf8531099e 0x186412286391766 0x12cc1608f9d1f36))) (q (q (w 0x37fc28384fb1c22 0x1b3c36586c514b6 0x84418782ed0da2 0x9840818379062a) (w 0xc54108830f05d6 0x355a5d9c10306f2 0x290429889b5169a 0x5b44b3824f0c32)) (q (w 0x284c1ee8afd038a 0x8445d982d704c2 0xc3c18a86cb05d6 0x13ec08184b306f2) (w 0x3e6e2df89409767 0x4cc2c183a91549 0x2ece5d989189f3b 0x37fc18786d11a05))))))))) (q (q (q (q (q (q (q (q (w 0x2ecc70883790206 0x7340eb888c9767 0x1b745c786169c23 0x3e7e23f891e971f) (w 0x1a6a7a5cf4b0b6d 0x36e27d2c2850522 0x13dc7604db98d66 0x2f2e11a8bca9f4f)) (q (w 0x13b24eac9d51709 0x13b27d4c05300ae 0x28b27d5c04b009e 0x174c2e884330c7e) (w 0x1c042bc87289f5b 0x48c2c189ee9f5f 0x48c2bd84dc9f63 0x3ed66ed872a9f67))) (q (q (w 0x3ede3a787e70811 0x5640aa803b01b6 0xfac25e4fb998fa 0x1f843cd874501b6) (w 0xc8c63a80470812 0x25e46e98fb90372 0x15ec3e0877913ca 0x2f14437886510c6)) (q (w 0x6e609184990de2 0xfae29889f50975 0x1c624fac2e112e5 0x5627dcc8610ca6) (w 0x3ef60918fbb83a2 0x3efe2d3842d0b45 0x24b2736c39d1cd9 0x2bba7e0c8bb0a0e)))) (q (q (q (w 0xe742bb8b2f03b2 0x1d343ca822a9f87 0x23e430e88fa9f8b 0x3f263cf881a9f8f) (w 0xf43a74fcb9ea2 0x64c06681bf0382 0xf40e0419381be 0x3447768181037e)) (q (w 0x1dfc40c81931ea2 0x3efc22a841f0f32 0x1f2c3c185a30b4e 0x165a0c9c7d31056) (w 0x64c1e547838a4a 0x1c0c633872f03b2 0x3f0c1ce85770e5a 0x1d343ca82288327))) (q (q (w 0x38962a68e249f87 0x3f3624182b71459 0x2bba7e7cad71155 0x18a43074fd181ba) (w 0x14ba7e9c5c3046a 0x3bb420f4fd5816a 0x22243ea83ca9faf 0x3f660ec839d0326)) (q (w 0x1c2c199822d04c1 0x306a7edc6bf0d96 0x3f762df865b0c36 0x1d7603087410eb9) (w 0x32ea7efc74d0f1d 0x1d343a387a10ef6 0x32ee03781768ef7 0x1e4c1144fe183da))))) (q (q (q (q (w 0x15fc3974fe38f3a 0x32bc28d87049fcb 0x1cba382c9e50d7a 0x19c0bb4caf8ade) (w 0x378c554800d1fcf 0x1b5436b89549fd3 0x3fb60948d869fd7 0x29c02284511571)) (q (w 0x25942d0801b07d2 0x20ac25d84b909b6 0x220c44389e5101e 0x3fbe2b784991102) (w 0x34761bc8d1d1479 0x355a7f8c525084d 0x36d44534ff3839a 0x1b9c0a084ee9feb))) (q (q (w 0x110c7b94ff7895a 0x1c8438485629ee7 0x3d245a14ff98e36 0x93c01182489e93) (w 0x3ff636587189ff7 0x24547ffc1c71631 0x23c446e88c71246 0x37406a88c8a003)) (q (w 0x7f427f85bca007 0x9fc13e81b2a00b 0x40265838114a00f 0x3eae09e8fab02e1) (w 0x260a5b2c13f16c9 0x402e17f83010032 0x40360e881231b0d 0x403e12d825f0711)))) (q (q (q (w 0x404611b84110c25 0x1fb2073c0a701cd 0x2b7a809c56d0ace 0x4056196887b045a) (w 0x257280bca730e7d 0x281e1ca831f140e 0x5e280cc35f1c05 0x406e1fe8025005e)) (q (w 0xc7a762c6e51d89 0x183a80ec2df0252 0x1b947e9501f8446 0x408e0278412a043) (w 0x1bb443787c11345 0x183c02b860ca04b 0x1fb43ed8408a04f 0x40ae0998bc4a053))) (q (q (w 0x3e42816c13f0665 0x2cc0bc4f9185be 0x314784502f82ee 0x40ce06e8156a063) (w 0x3bd267fccff0bfd 0x35443b50358eee 0x40e60ff85bca06f 0x218c4bc89ad1f39)) (q (w 0x100408a503b8dde 0xcdc2008b34a07b 0x40fe01783fc966b 0x410619086bb1ba5) (w 0x1372821c0f902dd 0x4ec2095045825e 0x2e9e0298ba6a08f 0x412609c80f102e9)))))) (q (q (q (q (q (w 0x280a825c13f02ed 0x280e2b781e90252 0x41362b78def09c1 0x2ae2827c1d10ff9) (w 0x2cbc18e505188a6 0x21bc43187c1135a 0x4a46428dd2a0a7 0x218c4bc886f0f82)) (q (w 0x3e9e2528fa6990b 0x41562a984a51bc1 0x415e1ce81d1079d 0xcba82cca8909dd) (w 0xb7440b505b85d2 0x417e09f832ca0bb 0x41861ab835d0f45 0xcda4e3c9c70791))) (q (q (w 0x2e8a831c38b022e 0xf3a5d1c405026a 0xd5438d506583d2 0x41a6362830ca0cf) (w 0x39326b0c38b1ac1 0x15c20a4e4d80ae 0x41ae2808a2080af 0x2d72557caaf2039)) (q (w 0x20c43974b5d8db2 0x4a41cb8def133a 0xae4516506d8ade 0x26742fb87baa0df) (w 0x41b42b78def209a 0xc1a3ddc129072e 0x74c4ea504d840a 0x30bc1ff50718aee)))) (q (q (q (w 0xe7439750738da2 0x41de07e8172a0eb 0x41e631f863d1459 0x5da418c99d1061) (w 0xe2c80e507b80c6 0x41fe00c85d2a0fb 0x136a840c39119d1 0x1d3a6dcc4511b72)) (q (w 0x104a841c11d024e 0xae41e4508580aa 0x422632d8fb0a10f 0x4102845c3e713ed) (w 0x4106094803b0072 0x182846c0470e9d 0x423e20f8763039e 0x1e42848c12302a9))) (q (q (w 0x10b434e50938ed6 0x425e1c583caa12b 0x1e82849d0930455 0x262284cc39b0722) (w 0x156c704509b9756 0x427e01581b2a13b 0x2e14850c6b10bf5 0x115451650a38cb6)) (q (w 0x429e0369042a14b 0x15c4099899d102d 0x218c3e090a992f2 0x42b637990ab90de) (w 0x17ea5d1c2271745 0x5d2857c28d052a 0x7bc83b50b18202 0x406435d8ae6a0ef))))) (q (q (q (q (w 0x42d63ac89e52167 0x3b8285bc0e50e8d 0x15c426e50b98ae2 0x116c229869aa177) (w 0x42f60f28c2c88b7 0x3c22073c04501cd 0x137a85fc1d10246 0x4306841874f080a)) (q (w 0x332e1f48ccb0971 0x182861c51b10b9 0x206c2a150c583ca 0x10742a1479f8f3e) (w 0x206e77d84da883b 0x168c22885330fd9 0x12642d384db1f7e 0x32fc016810ea18f))) (q (q (w 0x420c76950c99966 0x43360918bc4a197 0x423a867c0c51965 0x374421883ef2082) (w 0x12ec25e89871f0a 0x259424c8dd308ae 0x156c7bd508f8252 0x1bfc39450d183ee)) (q (w 0x1caa86ac71f21a7 0x434449f50d7872e 0x32cc47c50d9919e 0x437600a8d9ca1b7) (w 0x55c22b80151585 0x10c44b28dd109be 0x374624c84bb097a 0xc1a3e2c7c506c9)))) (q (q (q (w 0x431286fc35d0412 0xecc63150c58076 0x386445350e18dc2 0x386645488b5117e) (w 0x29ba871c589084d 0xde41f250e581f6 0x428c6038a56a1cf 0x43a611e8612980f)) (q (w 0x1afc37f8ce10661 0xeb41d8826099c3 0x3392876c33121d7 0x33163908cc50c76) (w 0x1c1c47b8a971185 0x2a3e1748a8e99cb 0x43be22884590d29 0x3262878c1fd21cd))) (q (q (w 0x1c0420f4c998e06 0x43ce397872d08b2 0x1cbc38084590f3d 0x19c430b50f58e5a) (w 0x23e45df894aa1ef 0x1afc36590ec977f 0x2894329871d11fa 0x156c39081fd177e)) (q (w 0x1cba5dfc8c706fe 0x73459550f98cc6 0x22a465988aaa1f7 0x11440da85a6a1fb) (w 0x6d629c8ed321e6 0x23ba87fc6e1066d 0x233a880c8c306fe 0x231a881c93f0ab6))))))) (q (q (q (q (q (q (w 0x2422882c9190ab6 0xe643ce41b18362 0x106420e5107871e 0x12f42188d9c8833) (w 0xcfc3f5441d8976 0x6c07351098a36 0x27944bc84b909b6 0x1bac5e2886510c6)) (q (w 0x20ac87d40e78932 0x1b845398c62a1f7 0x35b438c88fd0ca6 0x2b54390510b8e0e) (w 0x2adc2dc86750d42 0x233c88186e103e2 0x24fc45b88f91296 0x440e38484268d43))) (q (q (w 0x4252350d10b0d41 0x116c28b879f086a 0x1d2e097874a88b7 0x425637083b30e71) (w 0x2172886c6c70bc1 0x18942f0510f8e4e 0x31ce0978c72a223 0x3eda887c2e7221e)) (q (w 0x7f45ea51138036 0x445645f89471226 0x445e0cd81970795 0x444288ad11511d9) (w 0xc6442e51118b86 0x7bc0fe88cca233 0x44761c987a0a237 0xc3c80b8bf31579)))) (q (q (q (w 0xba4370870704ea 0xba44eb8dc2a23f 0x44861c289c09b87 0x32c1f490c1083d) (w 0x12646a984bb0972 0x448e0bd80b09aa7 0x27944bc8d530371 0x6e6378886510c6)) (q (w 0x2e6a6a9c0dd1509 0xecc1f183df0582 0x2be446c88e303ee 0x3146b3512581ba) (w 0x11c616f8470a24f 0xb2c4b351299dda 0x178a895c3df07ca 0x44b631982150c96))) (q (q (w 0x446e53c80e32235 0x18cc10a864b0bd1 0x42546729124a25f 0x6e2892c0d70e0e) (w 0x434457c41b98af6 0x6e2898c4b311c6 0x159445791250b02 0x235a0dcc5711ace)) (q (w 0x22fc25980d721a2 0x6e42b889471ace 0x6e62b286e909a6 0x4362892c0dd2261) (w 0x35c89283791bfe 0x2a1425980c5115e 0x1ba424c84d30ae2 0x28320dcc1b90aca))))) (q (q (q (q (w 0xc541878a4d05d6 0xdb45064a4d86f2 0x259c50683e2a1b3 0x44ac1be836d2263) (w 0x1a0c3028246a267 0x96c16582111542 0x347462e86570e6a 0x7f40b38563084a)) (q (w 0x27e407d912b0892 0x1c1c1bc89cd149a 0x2a860fe91328c0b 0xda470a8a0d1495) (w 0x44ca302c3790c0a 0x15c43028a852236 0x6e42b284990966 0x6b41a68a0c9497))) (q (q (w 0xdfc2ad8aad07be 0x31488a80e311ae 0x44564a381fd029a 0x29541b4870b1e3d) (w 0x284c1608b83141a 0x283278fc37921ce 0x439e1f283df075a 0xdb460e8a0d1899)) (q (w 0x44545424c4da1ce 0x12640dc8a4b0ae2 0x292e6098a5a8373 0x2a1636282eb17c5) (w 0x240a88aca4b061e 0x37445541b98372 0xbbc78a511b91b2 0x3c56370901504c2)))) (q (q (q (w 0x2252894c4992251 0x423426f513580de 0xe540998b4118e6 0x16042bd908d883e) (w 0x39f63148e7c8af7 0xbfc80582650791 0x44e62fa822aa26f 0x44ee1ab835d0f41)) (q (w 0x44f645a80dd11c5 0x223289fc557084d 0x191c2f4514183ca 0x25e42bd51438c66) (w 0x1bc443788630f82 0xfbc0dc849911e2 0x16fc2e9457b87d2 0x12642bd8eaea28b))) (q (q (w 0x86454283108af7 0x240447c91271d5f 0xd5454051478782 0x24fc54b9115119e) (w 0x44561e087071d5e 0x253c10c905d0621 0x21bc3e08565222a 0x279425d80c50de2)) (q (w 0x15ec8a386f110ca 0x6e42b284990ae2 0x248c8938a4a8af7 0x38c454457b8af6) (w 0x22da82ecaf9114e 0x195a88ac8e501ba 0x6cc38f807900f6 0x15ee2bd88dca28f)))))) (q (q (q (q (q (w 0x21bc3e088f11856 0x27020dcc1b90de2 0x452e2ad914995aa 0x7140fa8c2d1115) (w 0x45361dc914a9117 0x359c82e913d18c6 0x30b4446514f8dc2 0x45460e281f103f6)) (q (w 0xee48829149118d 0x359c2bd80e318c6 0x6e42b286e10ae2 0x8cc19741b99246) (w 0x71c784457b801a 0x454e1aa887ea293 0x240a8aac2191cf9 0xd84540515783fa))) (q (q (w 0xb948148225145a 0x2d0440b84df008e 0x21bc43187c112f2 0x273446251598de2) (w 0x3abc48d515ba242 0x12f435c80c51996 0x1f044f2896b102e 0xf04378886f10ca)) (q (w 0x12643cf843122b6 0x27344814eaf8a62 0x4cc757853f22b2 0x159424c858111e2) (w 0x15c40dc85170a62 0x456606290be9d5f 0x37f28adcaa91819 0x29cc6a7515d822e)))) (q (q (q (w 0xba41c08b0f22bf 0x457c1b74b0f8dc2 0x3aba1c0ca5b0702 0x6e429885651b86) (w 0xdac1bd91309b87 0x15c4471436ba256 0x370e6e188dc9d5f 0x3bca898c05d02b1)) (q (w 0x1c1c8afc7390772 0x4ec52451618dc2 0xb1416782609493 0x423c0948dd0a2c7) (w 0x145c2c0879ea11f 0x279424c84bd0862 0x3bd28b2c6f110ca 0x1de48b291678246))) (q (q (w 0x22d489e86f110de 0x370c17b81b90ae2 0xc041ab8704a2cb 0xfbc2df874705c6) (w 0xf4a382c9e5097a 0x2628b4c90914fa 0x4c404284df0076 0x218c4bc886f0ece)) (q (w 0x2ff47008940810b 0x1c1c4a186a10cd6 0x19ac15d845a8cd7 0x1d1442887910452) (w 0x226c69a80851dda 0x10dc29881c503da 0x23dc4669169085a 0x218c41d886f0faa))))) (q (q (q (q (w 0x344072886b10ae 0x1bac43289e5097a 0x16043cf84310932 0x5342b885170aca) (w 0x2166e181b922ca 0x1a846658e011f35 0x25ac4f287071286 0x1e41c381b28cd7)) (q (w 0xaec32c889b202e 0x214335845b0d2a 0x279442b84bd018a 0x1264375886510d6) (w 0x10d437087070a62 0x16043cf8431085a 0x6e40a685170aca 0x15c447b88cd22d2))) (q (q (w 0xe645164085a2ca 0x1fe443f82e104ca 0x21bc3ac9019060e 0x72c1af80e30dd6) (w 0x21429f90e11212 0x145c2b288f70b02 0x2162b88dc30372 0x205c4848a7d2265)) (q (w 0x21bc3e082df119a 0x1d1c2c087ec88b7 0x12f400e81950e96 0x38c29f8a170602) (w 0x21b43ac89e508b6 0x11c416f886f10ca 0x45942b880850de2 0x370c0dc85170932)))) (q (q (q (w 0x116e0919148810b 0x29f4461836b11dd 0x23121b5c59b1186 0x23c2335c1fd03e2) (w 0x6e4298856522c2 0x3e6e89988ee8d43 0x1fac3c8913910b9 0x39406891290e8a)) (q (w 0xe941cf8431097a 0x268c3cf832109be 0x6e428b85810266 0x126423880850b36) (w 0x279443787c105be 0x1bc4431897910ca 0x83a042cdc30d42 0x1fac3c4885d0b96))) (q (q (w 0xd8c3a5874f0e82 0x12f400e835b032a 0x2140718a170602 0x218c436875913ca) (w 0x11c416f886f10ca 0x12646e186a10de2 0x2c12042c1b90a2e 0xdfc87341958432)) (q (w 0x248a26fc1f70373 0x8648a34085810a 0xe1418783150d96 0x358c3658a968b03) (w 0x433445746a1870a 0x21b44158b668e97 0x2143a547eb8dd6 0xb041658f149b87)))))))) (q (q (q (q (q (q (q (w 0x1a8a78ac3b307ba 0x234c351c6e10766 0x7bc79f51399186 0x168c0e28f3ea28f) (w 0x359c43680c51056 0x1ba426984b30dd6 0x11b42ca51498b36 0x40528b2cc631686)) (q (w 0x45c8a4501594e6 0x11fc4465149978a 0x7bc0fc85a72272 0x21b44159133038a) (w 0x193c4d251398dd6 0x224a8b5c90f22d3 0x7140f685a708fe 0x9e413982469127))) (q (q (w 0x3b400682330e3e 0x9ce1c3816f01f2 0x3428580ed02e5 0x224c139806d00ce) (w 0x45c415901522d6 0x12cc3758bc510da 0x1c1c2cd86e909a6 0x14ec89c88ef118a)) (q (w 0x370c81591490a62 0x442442e4273810a 0x1aaa2e5c74f0b96 0xdc455e91630cea) (w 0x193438c871b087a 0x3dbc2e548938e0e 0x172e25e83030602 0x2c12884d12111b9)))) (q (q (q (w 0x230460683830422 0x4cc08b91091186 0x1fac29d8531178a 0x2bda884c08504e6) (w 0x7648634af783d6 0x11405380e50e8e 0x40a2890c49909b6 0x169c86384510e0a)) (q (w 0x272444a891b03d6 0x4484285891f1fc2 0x166c37484d30966 0x126426d8045022e) (w 0x14cc298886d1056 0x21bc3ac88650a72 0x1bac4318979178a 0x21413987eb2212))) (q (q (w 0x3f8444a47059b86 0x1ba426984b30a16 0x370c5e281170b36 0x21b4415870515ee) (w 0x231c04282730dd6 0x21413987eb0a76 0x238c76a893e84e7 0x1fae5bc88aa8e0b)) (q (w 0x2f125bcc1231155 0x48c0734dc3822e 0x1faa073cd67178a 0x31407381911496) (w 0x32073c0851ace 0x229c7f0c0f3020a 0x2de44eb9014a18f 0x39c2988bc5022e))))) (q (q (q (q (w 0x433445440e7810a 0x214815808501ce 0x275e178800c81cf 0x23c417482751819) (w 0x4cc5e29127022e 0x442646e8085178a 0x136a893d02b11ed 0x292c47851399026)) (q (w 0x1bac5e084da9497 0x91c14f80590802 0x2af40068067045e 0x3bc07f89c10616) (w 0x12645e281171496 0x21407391090a62 0x39e46e80852056 0x448a5e0c01d0839))) (q (q (w 0x172c5e0510985c6 0x448e25e84bb0606 0x45ae32983870e3d 0xbfa8b6c2731231) (w 0x1e828b7c35d0412 0x91a8b8d00b06ae 0xdf478a51738096 0x405409188ad0e0e)) (q (w 0x2f1408b84d316f2 0x2de6042902b010a 0x43bc34a82bb0901 0x35a445d86590d2e) (w 0x109c21486550c9a 0x18ec8a7858f0b12 0x441c44588baa1df 0x26941319169200e)))) (q (q (q (w 0xd0c3d0488b8ab6 0xad417e82fb220e 0x147434b85d70572 0x150c45d91150a36) (w 0x109c214864d0ca2 0x318c32c858f0b12 0x12dc4458a731ad2 0x156c4d2863b21de)) (q (w 0x1d1c3fd881f0dc2 0x3bb488d905d0e9a 0x37405380e301ca 0x25ac8b682f7018a) (w 0x114432886b10ae 0x1bc4431897909b6 0x2de40428bc50932 0x22e21a1c27301ce))) (q (q (w 0x196411182350bf6 0x1b845398d69066e 0xf222a1c6b905ba 0xbe43d09107056a) (w 0xfbc2e8874d0e8e 0x45a432988bb116e 0x1ae4170854304c6 0x27022a1c9a50c76)) (q (w 0x12ec298830106aa 0x45c455812d0a86 0x25ac43787590faa 0x25e426d80451076) (w 0x14c40428bc510c6 0x12641a184bd0976 0x2de4378886513ca 0x40ac04290cd01ce)))))) (q (q (q (q (q (w 0xbc47624343810a 0x4dc03e8aa88a87 0x269480390148baf 0x163c2c484270bae) (w 0xf4c0d888c522c2 0x38c815866b06d6 0x39c1398085018a 0xf8a139c34322da)) (q (w 0x405448183b30596 0x455c7cd8bc5022e 0x9ac2e5898286d7 0xc0425d84bd003a) (w 0x4bc3ac89e5142e 0x2f14437886510c6 0xdac16f86f108e2 0x39c042849904e6))) (q (q (w 0x441a139c34322da 0x7543fc83cb056e 0x7c40fd888c856f 0xf4e0f888c686d7) (w 0xade69a913b056d 0x175e2ad90071349 0xf4c4789015118e 0x207e07180c5022e)) (q (w 0x18b433682cf0d4d 0x2f14099881e9117 0x39c8b68343010a 0x437c88383ca903f) (w 0xc1c00e8747083a 0xf4c80c835f05c6 0x21bc3ac87d5038a 0x279424c84bd008a)))) (q (q (q (w 0x6ba1e9c6f110ca 0xe1c13f858901da 0xedc4d291610bae 0x4b489182dd0662) (w 0x14c447890150dc2 0x231c08b84990976 0x3b1448e41af808a 0x1d1c3f688f10806)) (q (w 0xb741718307003a 0x6bc80c835f0a6e 0x21bc3ac811707a6 0x218c4bc84db008a) (w 0x45b41a18085178a 0x207c25e84bb0862 0x1bc443289e50932 0x260a0d7c0e704e6))) (q (q (w 0xc042e5801d06ba 0x6bc16f812f142e 0x11440f84bb097a 0x1d644f2897909b6) (w 0x2f14437886510c6 0x126407382730de2 0x5da042c923010a 0x39e00680670a16)) (q (w 0x4be8738c0b1839 0x31406b8a6f11ad 0x9ce1748ec4835f 0xd0e1c982b513fd) (w 0xf4e76286cf1041 0x22b22e5c5830109 0x114420f45d7a1fa 0x169c63c8fbf2106))))) (q (q (q (q (w 0x207e2b7814f01b6 0x1d2a4c1c123115d 0x28525bcc0850ade 0x1604108807f0d96) (w 0x258c18a81b3061e 0x258e65988f68b03 0x1de44f28979211d 0x32cc4614a158f82)) (q (w 0x40ae86685d69f37 0x4cc5ed5083818a 0x172c042908317b7 0xde45db8a40a107) (w 0x14c431d8b62a1df 0x22e4520871b0b7e 0x2cc45b82731fb6 0x34148648195040a))) (q (q (w 0x22ac1bc84df197e 0x40ac86684b3116a 0x172c8418b790932 0x22b25b1c08517b6) (w 0x2d8e2e58b63219a 0x2145b18dc71151 0x218c6d28f9a96c7 0x7bc8a486eb0a76)) (q (w 0x2de45ed896296f3 0x14ec463496383fa 0x2f6e0f7914916f3 0x449c68290eb1491) (w 0x3fc5ed8da5801a 0x2140fe896301de 0x39a4b1c5cb16c6 0x45c79f80ef01fe)))) (q (q (q (w 0x134c259859b178a 0x370c79f40e78dd2 0x3c7c37484d30966 0x2f6e5b185cb12c6) (w 0x39e78f80e71b49 0x36961178067048d 0x3fc0734dc3941a 0x2d8c4b18bdb01de)) (q (w 0x14ec8a440e78b96 0x39e073890292c7 0x29e40f789631181 0x4cc46c496391b6) (w 0x236c5e28117025e 0x39c5b185cb12c6 0x93c319822081cf 0x1f8c2044963848e))) (q (q (w 0x17dc148822b0f2a 0xe5c397905308b2 0x126426d8045135a 0x2f14375886312f2) (w 0x36c3a74b63810a 0x29bc4674bdb8196 0x3e6e331872a9b8f 0x23c2382c70511ed)) (q (w 0x420e48d902b9daa 0x107c3a7801b20fd 0x1cbc22c90831996 0x2dbc1ce86b10e02) (w 0x26b4432896b13ca 0x25e424c84db008a 0x2f1405386eb10c6 0x41fe04280e70b96))))))) (q (q (q (q (q (q (w 0xe74096874f21e5 0x1144d6908307de 0x10c44bc849909b6 0x279483f8d67097a) (w 0x1bac431849910ca 0x21407385cb178a 0x247c6b6891aa0ff 0x1d3c81483ef14ae)) (q (w 0x1c0439790f308b2 0x2dbc1ce812d0dfe 0x126426d8045135a 0x2f14375886312f2) (w 0x420e2188531010a 0x12f2866cdf1118d 0x41fc0628d672106 0x12642e5886513ca))) (q (q (w 0x332a83fc0e70dd6 0x420e4b589e50b7e 0x39c2e58b6320fd 0x3bac5cf8fd281cf) (w 0x39c46e4b638dca 0xbdc89e8a9a81cf 0x2a6e88d8a9a9fa7 0x30a83fc4870b71)) (q (w 0x3446380ed0306 0x29c419882610d86 0x5ba87ec8f11492 0xadc1b59115a26a) (w 0xdae375886f0faa 0x98c13082ef21f9 0xe2c1d58a710f3a 0x240c32d8bbea1fb)))) (q (q (q (w 0x43cc3588ccb0812 0x1b487e872f0e5a 0x10641b5866b02de 0x1d3c64c87e11032) (w 0x1d143a0874d0e8e 0x34407180e5008a 0x26b425e84db018a 0x45c4f2896b12f2)) (q (w 0x1bac5e2886510c6 0x172c07380850932 0x34247794bbf8b36 0xf4e31683d2a1fb) (w 0x226a097c12f1205 0x233453e81ed056e 0x1d343a3874f036a 0x38c07280451e7e))) (q (q (w 0x12f426d80c501a2 0x27944bc89ad1056 0x218c43681170faa 0x1bac5e2886f10ca) (w 0x1ba424c84d30966 0x2efc2e580e7010a 0x1134803807e977f 0x23bc880909d0366)) (q (w 0x5bc1b5806d00de 0x1d1c46181f10a62 0x38c07280450e9a 0x12f426d80c501a2) (w 0x218c08b89e512f2 0x12643758bc510ca 0xdae5df85cb01ce 0x4484062914711dd))))) (q (q (q (q (w 0x27944bc882b097a 0x2194431886d022e 0x14ec3758bc51186 0x12cc5df836b11ee) (w 0x39c374849909a6 0x199c8b8436b8b96 0x332c89b840906ba 0x1ad4358872f21e6)) (q (w 0x22b420c8b6f073a 0x1d3c26f87e11032 0x1143a287410e9a 0x34407180e520ba) (w 0x26b425e84db01ba 0x1d644f2896b12f2 0x21bc43288630faa 0x21424c86eb178a))) (q (q (w 0xdac2e580e705ee 0x1d3c0da44198b36 0x136c06880e5008a 0x25e44d6882b097a) (w 0x2194431886d13ca 0x21424c86eb178a 0x2a6a0dac5cb01ce 0xdac0da8fd30832)) (q (w 0x6d607382f70932 0x10c4580839d21e9 0x25e426d89ad0b36 0x455c097436b8932) (w 0x2f14431811706d6 0x172c07380850dd6 0x191c886436b836a 0x1d2a20ccd6d0c66)))) (q (q (q (w 0x9221b5c36b0b96 0x250254dcffb0442 0x2e843974bbf8b4e 0xd740c94fd3a132) (w 0x10c43cf87a51fa6 0x3f4e3808b6e8327 0x2efa0c9c4030325 0xc0419683c3046a)) (q (w 0x1ca439786b50716 0x64c814845108b2 0x12dc6648b011fa6 0x64e02281170862) (w 0x231a5dfc1ef1ae5 0x3326481891f1c1a 0x33247e9cae71231 0x19c00650f58932))) (q (q (w 0x38740bb82f12237 0x24741bf81ef1d8a 0x12cc2858903118e 0x43d46038fd30a62) (w 0x26b441584db0326 0x1d644f289791076 0x2194431886d022e 0x134c3758bc510de)) (q (w 0x39c04286e90932 0x64e1b581b50b96 0x1d2a0dac45116a9 0x1fb20c9c5cb0326) (w 0x23c21b5c2290f26 0xadc89a41938326 0x231c0f8812f02de 0x136c02287470e9a)))))) (q (q (q (q (q (w 0x218c08b87d512f2 0x172c3758bc510de 0x39407180d1018a 0x64c24c8a990976) (w 0x1d3415b412f81ce 0x29f4022889b0e8e 0x3cfc46684db03da 0x38c07287d512f2)) (q (w 0x218c08b80c501a2 0x2f146b3914910de 0x1ba426984b30dd6 0x172c097849901ce) (w 0x354c457412f8326 0x4bc24c80e70326 0x9ac107412f91e2 0x1f0443a41938602))) (q (q (w 0x21437882b790de 0x6e2042c12f01ce 0x3cb430940e783de 0x2e7c307412f8c5e) (w 0x235406b88bc8373 0x23ac6b7905c8b97 0x256c37083808e97 0x378c554438185d2)) (q (w 0x2a665ce861294fb 0x23ac476914d1b81 0x251a5e2c08514de 0x8b419783b9169a) (w 0xe0436d830f06de 0x20a434d438185d2 0x2f141c08eae9aa7 0xe062b2808509a6)))) (q (q (q (w 0x314042911f12b5 0x447c0d788be978b 0x6be0628bc51ade 0x22fa5e2c5711289) (w 0x2aac6b3c8d701ae 0x35be06283171802 0x1b6c5628217223e 0x31404281af178a)) (q (w 0x1d2a0d7c5650782 0xe040d78eaf010a 0x29ba0d7c0c50b06 0x2144904381818a) (w 0x12c42118e948e97 0x2b5c31785c50da6 0xba425986ff1ef2 0x3b542698b6f0db6))) (q (q (w 0x45c4b28813110e 0x31436d87231802 0x35c45a44b18782 0x1a441e64bc5919a) (w 0x37c40ec8b5511a6 0xe2c3978aa9178a 0x3de455e822d065e 0x208c44383810962)) (q (w 0x20544bc88130faa 0x85c1aa811712ca 0x1b6c562830f1802 0xf0406282e90e96) (w 0x1d320d7c723035e 0x6bc46e4381824e 0x259440f84da835f 0x12c624c88131056))))) (q (q (q (q (w 0x30c44ad915b0b95 0x172e06282e904ea 0x171436980bf0019 0x36bc19782350d23) (w 0x35bc3838c0d14e6 0x1b6c5628275042e 0xba476a8a6f0b96 0x23741e080c5010a)) (q (w 0x32cc48841af835e 0x221c39645cb818a 0x43b4600481f9026 0x2aa26b7c2e904ea) (w 0x231270ecac5042e 0x38742eb80d706f2 0x1b6c1878a6f1ade 0x31418b82e90b96))) (q (q (w 0x143437c45cb8e46 0x172e2e588dc8baf 0x6441bb8b0f1225 0x35c55488ac86ef) (w 0xde448988c5181a 0xc3c13a821706ee 0x237406282e9158a 0x6be04281af0b96)) (q (w 0x349a1bbc4310f3d 0x172e24c8df10a76 0x43a587c2110619 0x45cc0a24d27971a) (w 0xdbc116832f053a 0x3eb274ac6db05d2 0x1ac438086630cc2 0x221c5b78c990e5e)))) (q (q (q (w 0x2594406881312d6 0x22dc7bc85831176 0x27c404b80869d5f 0x10c420f879f0eca) (w 0x1cbc28e829708ba 0x54c0df81c3097a 0x1de43c389e5110e 0x259440a880d1026)) (q (w 0x12642c181d1138a 0x36bc1c58eaf012f 0x65410281450066 0x29bc0798385160a) (w 0x6440d784d3022e 0x35ba14bc74b21ca 0xa5c19982331fc2 0x1d2c36d82e90e46))) (q (q (w 0x3cc1858e94852f 0x3a56539892293e3 0x8440a28f2d9b5e 0x3cc26989f1160a) (w 0x43d661e83329fa7 0x29bc07981051fa6 0x1b6c17490e5052e 0x2f245b742978e96)) (q (w 0x171436986ff0b06 0x2f261748ed50db6 0x2f247e9c62f15ad 0x45c2698145017e) (w 0x5ec22e8ab89793 0x70c25e872f002a 0x27944438153037e 0x203440987790f0e)))))))))) (q (q (q (q (q (q (w 0x259429f8537102a 0x160c0e88097138a 0xe2c7578bc90066 0x81476a81170932) (w 0x6bc3a58e1d158a 0x8d455f8690812f 0x36bc197817b845a 0x2b141878217012e)) (q (w 0x1d2c36d82e91daa 0x2cc7be8d26812f 0x134c2598097035f 0x2fec3694097852e) (w 0x43c10885c50172 0x2af458a8b05032a 0xccc1198d6f1356 0x1c8c04b827317ee))) (q (q (w 0x1d2c36d82e90966 0x3a541974097852e 0x5ec36d82e904ea 0xba41878ed50db6) (w 0x9d47968ac5042e 0x2cc4d4417b85d2 0x25c0bd80b3028a 0x43a348c4d30e96)) (q (w 0x26a605980070276 0x1d2c259817b0d22 0xc3a04bc097052e 0x2fdc55e417b957a) (w 0x305c00642978db6 0x65410885c504c2 0x5ec14b8b15160a 0x25bc5fb83330466)))) (q (q (q (w 0x1b6c04b817b84e6 0x51204bc2e90e96 0x134c48190eb1b5e 0x134c4f88b050422) (w 0x41487a80f301f6 0x1d2c36d8a6f01e6 0x6ba079c09705d2 0x244465984d30966)) (q (w 0x2d40064105810a 0xcb4130823306a6 0x43b487586bf14e2 0xde462b8b050422) (w 0x2144888cb3020a 0x58437c40b585d2 0x2cc1bc8b15021e 0x1b6c25989031966))) (q (q (w 0x1b6c0bd4105816a 0x3cc08282e9016a 0x93a04bc8dd012e 0x18bc57440b5a046) (w 0x41610a8b2881e7 0xc3c10280c514d5 0x19c43074161861a 0x12f4598898682f7)) (q (w 0xb1412841af8932 0x1a461128a2c852f 0x1aaa4f8c48f0b79 0x1c5c1628abf8cee) (w 0x420c8794ae9957a 0x15bc7f78af3104a 0x12641cb8df118e2 0x259258ac1e30a76))))) (q (q (q (q (w 0x5f2598c56f1bde 0x6fc39782b908ba 0x1e1c44383cd0386 0x259440a88130faa) (w 0x20320bec1cb0b06 0x25941f4863d0ea2 0x91a0bec58302fa 0x204c6e843cd8586)) (q (w 0x1ee43df89e50eee 0x1d4632d8baa88bb 0x1ee632386330bc5 0x9825d5c3851761) (w 0x2ca41304bb18ca6 0x2f260fe8f1e9653 0x2af476c8bdd1651 0x2ca612682510536))) (q (q (w 0xa5a60bc1f307b5 0xbac6b14d278c6e 0x1be21b7c36f04c2 0x3fbc52b4e1d8a12) (w 0x14ec0f1839718e2 0x231c481891f123a 0x3a5647889190ade 0xc541b8837917c5)) (q (w 0x3e82757c3110d8a 0x14ec0f18eaf0aca 0x246446389031246 0x18dc3178e9511e2) (w 0xc541bc8bab0932 0x1bdc18886c51c3a 0x16ca76cc3110d8a 0x1084211843f0b32)))) (q (q (q (w 0x23c2796c8610e32 0x25e44d689231f3a 0x3cb429884bb1002 0x35e474c8e1d0d7e) (w 0x35e624c84d30a12 0x5a41758a0d07c9 0x3df61bc86f9061a 0x5ac12682370019)) (q (w 0x3df474a862f0df6 0x3fc0778bab1d3e 0x5ac6938abc9f43 0xde474a86370dfa) (w 0x2eac7d086d720d2 0x27944128ea882d7 0x246429d81e30976 0x31424c88c71206))) (q (q (w 0x248a693cbab1efa 0x35e40b58d270daa 0x5ae48d8ed9018a 0x183c09782a11ca9) (w 0xdbc6b182310d9e 0x257c7d6412f870a 0x25ac40787030e02 0xb7444088830d7a)) (q (w 0xdbc6b1872f0506 0x15bc32d8397070a 0x84410284991d2a 0x195c4fc436f8b7e) (w 0x14ec6fb4d27991a 0x349c1c288c71cab 0x1264481836f1246 0x24640b5821111e2)))))) (q (q (w 0x247474f891f1c3a 0x7bc6fb88c686df 0xdbc8778bd50a62 0x23c470e84991232) (w 0x4ba1b7c0970e96 0x1bda097c62f0422 0xdbe3a5836f0c5e 0x14c40ba811702f9)) (w 0x1bf4796891f048a 0x134c48c89b91d32 0x17d9246 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,25389360799403214108672004),(15,96768164470917),(20,96768164536453),(40,13825794191),(43,126457663250599),(57,5760432131981160568197341918691345),(62,544759511306622050728527675525),(66,66527433515093),(75,824215912252612660),(88,130869245464505973024653331),(90,8560253133784543002790),(105,1823973793681547270),(115,106115154288793),(117,13208337187768711176199),(121,2040039),(130,127558718603437),(136,954862087519273109),(138,1071984270166769830),(151,616568497025385308484954988697),(163,117659959230615),(164,954848893111279751),(168,84627943612266493228793864),(176,3813541193581771697897370725007428),(181,616563055051267495295774810197),(189,74357830281905344559308966),(190,104502095119903540669370821326278403341258197211833011508156416029),(194,9224371956933029240979),(199,544759510679549845812714504325),(201,762659319474213650280048918532),(202,125906699346101),(206,8302021240249378193558),(208,102265387180181),(213,1148548761964372158),(215,26297272829385728552280084),(216,995401077208121372),(218,12986944724889437265985),(220,5152341178370962201361576002699430),(300,220455974060076),(313,127005875413142),(314,99517749108884),(329,1396146124410445839),(331,1085495065290506376),(332,128452426897000134244352014),(342,131957436235919),(347,1697926884345962549),(360,106115355779217),(406,104465886920854),(410,1107989974220185750),(417,4464621008333423632416),(424,100067639189659),(435,2250764014361342476316),(436,125907034923189),(437,27203708975707916702375942),(439,40878385707956336767261321866779467828),(443,3542193746400837672988),(448,14942254526617757040644),(483,3210026233041367990301),(486,788221205261983880),(489,1085494517078352022),(501,995362043807285268),(524,132506520879300),(526,841829452995864751357164568580),(527,224306412503116),(540,126941195970631135958433804),(547,8412706206641659478157),(557,4464580488029660192788),(558,93997672215712058747043860),(568,13909236889828251312135),(577,4132476041012858945552),(593,15052948535398095282194),(600,1062190940680720776838831611925),(623,123708011634845),(628,14966907031),(630,999917878962077846),(633,1540284404713701401),(657,126035018123768025208995866),(673,127005875159187),(693,1585320401255964704),(701,9076653868811560304772),(704,72543666591046429171753108),(736,224307217989731),(741,38386973832974677137661972),(747,9187586557375355191448),(769,131407277514886),(770,9408839393270333612185),(771,1121527164670107874),(772,619042261483807790925434208406),(776,125906229338259),(778,1026939476591943827),(789,136905372786904),(792,136905708413157),(801,33853944681723146380099628),(821,1013398437112578076),(835,76775681939149551442460846),(840,255042851801764046745549242407),(848,123707206115481),(849,140203907358903),(862,1878068121400131634),(890,1121531562716569813),(898,8264807932748754239540),(903,140204578291884),(904,9076816018191502762162),(925,140203706269886),(926,108313439240333),(928,213856219611140),(929,1396185707164516377),(930,216055242866692),(931,218254266122244),(932,11364045576467592421401),(933,136346421878869),(934,222652312633348),(935,224851335888900),(936,108203546882508916916019270),(937,1878051627853299732),(938,2629753),(939,25692699239112873404039188),(940,3547445),(941,1860016886029533206),(942,81073589989720068),(944,3252489),(945,3350793),(946,3350799),(947,3547409),(948,213858904293420),(949,216057927548972),(951,12987079838376621506589),(954,3449113),(955,3514649),(956,3547417),(957,3189134524514913987693455437427224362512072708),(958,3318043),(959,3350811),(960,3547421),(961,1144037465621504206),(962,2547999),(963,3547423),(965,3219749),(966,3252517),(969,3252519),(971,3350823),(972,213861052039244),(973,216060075294796),(974,217707194990636),(975,3542193746400837730332),(976,222105241501740),(977,224854020571180),(978,222657145061452),(981,277313379838514083846355468292),(984,2531609),(986,125350030385157),(987,117110136283270),(988,132506520928420),(989,314473646016451012195346997273),(992,3547447),(993,27204004159657838140555282),(994,2361457992901016780828),(996,1040435979809554582),(1002,3547457),(1003,3252549),(1005,3252551),(1006,3318085),(1007,3099395315889445421062),(1009,3318087),(1010,3318097),(1012,1801509128435875898),(1013,6715317487940734992405),(1014,217709342736460),(1015,3318109),(1016,132505849757909),(1017,4422080338314117699579800034803847),(1018,1387163114612752404),(1019,131404324577447),(1020,4464580475937112850464),(1022,4686017987456105054240),(1023,762589200042650530362150666244),(1025,12544222866021097381908),(1026,267426484283635822124312592404),(1027,3514709),(1029,29319919505397767626555414),(1031,3449175),(1033,3514711),(1035,1396163717603188786),(1037,846849518089057877544720277510),(1038,8560329705973257527462),(1039,1544804499364495422),(1040,1044962122311188663),(1044,3023201),(1045,3514721),(1046,1544768760739938326),(1048,115767265224433358701256726),(1050,9224412492627606724791),(1051,544994935452770340),(1052,257522057164172478927826354196),(1053,3383655),(1054,3449191),(1055,3481959),(1061,3006791),(1062,72846230231473446867861660),(1066,13171484235866900856880),(1067,3481969),(1068,140202833862860),(1070,1860053722890649650),(1071,137454860075181),(1072,1126031863540580556),(1075,3449209),(1076,1013428677710069908),(1080,8855464099805180633236),(1081,8855301951524280041616),(1082,1396185709312139317),(1083,4464580473187864035348),(1084,4464580473187998277652),(1085,1148518522240204950),(1086,3137905),(1087,4464580475937247166496),(1093,1148550411970207917),(1097,140203907457205),(1198,1441187618913443869),(1199,12618036870511105556559),(1200,8855473083358559150134),(1201,72844422252376046773010564),(1202,1540282755446382614),(1203,140200686117036),(1204,1720444882952806462),(1205,3416421),(1206,1265563178176659478),(1207,1121500773102297238),(1208,16577822940),(1209,11363577188362316300313),(1210,11363577188362450542617),(1211,9408812373322977894598),(1212,3383639),(1213,3383607),(1214,18740379584583234373206036),(1215,25691961310803128658108438),(1216,1747451633954234372),(1217,10201260055),(1218,1071984270166614182),(1219,10330568524683647590420),(1220,14093884496544566927422),(1221,72544293892951421138469045),(1222,572023677492101152),(1223,140203706269907),(1224,36573843258872980180303901),(1225,26297272838392927807021076),(1226,1265563178176757782),(1227,1396183508611162134),(1228,115463853326531619990200342),(1229,12655038443398636167190),(1230,1540282755446104086),(1231,1062970472835752084),(1232,1396149973036736534),(1233,1396163717401862197),(1234,17114693852),(1235,9408852906269715611798),(1236,7822243731756700311687),(1237,99516071190662),(1238,3383679),(1239,572004987136622647),(1240,13208364209916567396422),(1241,136903761535060),(1242,119307280253012),(1243,119305065365528),(1245,119305065463832),(1246,25703686248),(1247,3137657),(1248,17114562748),(1249,8302025742199402438809),(1250,3468402264857574031380),(1251,1391648023146627120),(1252,140203907653852),(1253,8117432152837407408192),(1254,140202498072757),(1255,8117382627536096722968),(1256,29319587432472643843104788),(1257,38387896273767753061204000),(1258,314473646385412920766806753312),(1259,100617327526020),(1260,119307280056404),(1261,15348127970173423058976),(1262,1855536379099480096),(1263,119307280056406),(1264,272378244514564324466885181462),(1265,3210012724991399206932),(1266,3416405),(1267,2892117),(1268,2891897),(1269,29319919527919614859722784),(1270,1589840494832894014),(1271,115465033918161135642271766),(1272,8892344074404938121361),(1273,2531449),(1274,11363577188362718978073),(1275,544983389372448788),(1276,17114693820),(1277,14093884496543291547703),(1278,3137857),(1279,544971293200875552),(1280,8412724170455587283040),(1281,38386973832963681350451225),(1282,38387453479834795660148768),(1283,2398346975799809384470),(1284,102266729513125),(1285,135802303979668),(1286,12953534641),(1287,7822288786995836600404),(1288,544965795038658580),(1289,132504104698016),(1290,1072182119775236607938710937620),(1291,1387138925356941332),(1292,136905774579798),(1293,117108257234996),(1294,84122639433780),(1295,1044962118955237511),(1296,136904768684215),(1297,9150274193224595308596),(1298,132506520879292),(1299,15839232179),(1300,9371635122109512581172),(1301,125906699329714),(1302,3320765255823988736044),(1303,16711876823),(1304,14496497750),(1305,118209782366343),(1306,16711876791),(1307,103366241001619),(1308,117110606307475),(1309,38385793119740276106379296),(1310,132504104714428),(1311,9408924972660785807535),(1312,137453719003317),(1313,3088693),(1314,990910129817165977),(1315,1148522370866495638),(1316,104465886814343),(1317,140199880458294),(1318,140200686035092),(1319,1107989974219931795),(1320,7305734894393693896839),(1321,137453718904989),(1322,120958896971950),(1323,14093884491596093440062),(1324,972894631594533012),(1325,103366375415956),(1326,105015844151461),(1327,3416373),(1328,132505916776636),(1329,132504910004381),(1330,18135842874288826065534996),(1331,75566570971968166187794452),(1332,119307280253014),(1333,257522057164249056065618214932),(1334,8855464059666629992472),(1335,100617461932180),(1336,104465886994582),(1337,140200551833772),(1338,66498779274588898083504276),(1339,17114800360),(1340,6641553030194527731764),(1341,1085495066498465928),(1342,7969817686545802666135),(1343,4686017987456105152544),(1344,4464580475937112907805),(1345,4464580475937247068192),(1346,9408839382274479136947),(1347,1720444882952871998),(1348,116010759012502),(1349,999920078253867162),(1350,1013431976446263501),(1351,1148518522441482390),(1352,14832746653),(1353,1531270607113969684),(1354,17114800344),(1355,137454054449309),(1356,609136625549358419929361334407),(1357,8560316169884131492006),(1358,1387176308752285716),(1359,115457101719126400442097726),(1360,140202833617049),(1361,1085497268139327661),(1362,115465033918152339079282710),(1363,968374537145335958),(1364,100615582834820),(1365,9371635123209427206198),(1366,106114684526745),(1367,215421214167891416914290016281),(1368,7969714102104837128325),(1369,4686022481711024578582),(1370,1441221706257014832),(1371,140204243271902),(1372,3320765255821304053764),(1373,2140029502323630850052),(1374,12685058222),(1375,8892393607403165581487),(1376,1387141674270367780),(1377,3689754181594427990020),(1378,100617461989524),(1379,12618144956902162448454),(1380,1585336894332993568),(1381,11806488200064608370720),(1382,1044961022799618212),(1383,99517748903997),(1384,886458763938104537795170590758),(1385,1396149973036736550),(1386,12685000861),(1387,16712007863),(1388,38387896215219308503482400),(1389,841870561897736548819600580690),(1390,28412966863738020437475350),(1391,100617327853740),(1392,100617461932165),(1393,11437553318590417379366),(1394,1108009767845642418),(1395,12544222866021097578525),(1396,8892326053408755130549),(1397,1927574729066332182),(1398,1535780805556273184),(1399,19647332235247982129446932),(1400,1085498367650955437),(1401,38386973855493775927328800),(1402,1400671166997774358),(1403,12987016787982039916561),(1404,810733700538114069),(1405,38386973832974677473402909),(1406,106115489980583),(1407,9076816018191838306482),(1408,572023677492043805),(1409,1531305793096949828),(1410,103366375415972),(1411,127006076666023),(1412,11363577185613537116185),(1413,1044961022798503973),(1414,15503515702),(1415,103366241173677),(1416,864796144030826669),(1417,85767611424789),(1418,555361926419030302868532225172458527186973),(1419,11363577184513824161817),(1420,4685855830930679398425),(1421,136904768676053),(1422,515045322516465967765447049350),(1423,15237582613718174720022),(1424,4685909890619016650777),(1425,79172421296209),(1426,66497856775238581375606917),(1427,1265547233580154912),(1428,1044961019779383432),(1429,12986944728738130296861),(1430,864776896871931929),(1431,1720444882952634419),(1432,38386973832974677137874966),(1433,12986944728738600034329),(1434,6937193211099269804917620864696407),(1435,27808430166941764950343700),(1436,227806659927586938473215590408),(1437,1396146124410372121),(1438,1445673074249875476),(1439,1261089811427696662),(1440,1396163717603188774),(1441,140204243271870),(1442,12618144956902162473030),(1443,121510330745036),(1444,14832804046),(1445,106389641590200916993515552),(1446,139652338819167),(1447,8560320698775009263749),(1448,10330415389651463372805),(1449,968391031027835033),(1450,1585320400987488321),(1451,8449599696438547349637),(1452,9224480046622218576019),(1453,1121531562716471449),(1454,136904768675993),(1455,69824827531319),(1456,1396151622304178214),(1457,9372026980363983577262),(1458,8191327264458348617881),(1459,1585320401457348673),(1460,1585336894333091872),(1461,136904768757913),(1462,19647258394216945212899348),(1463,1720444884831887425),(1464,13134568226422339821604),(1465,1085498367650930864),(1466,13208364209916567248966),(1467,124825649627337670324174870),(1468,85768417288277),(1469,1121522215793688757),(1470,7822122132367738052740),(1471,1148524020469334161),(1472,16711950551),(1473,12148154541),(1474,14093884496544566927454),(1475,3137895),(1476,136905708282069),(1477,139650863194285),(1478,117657945956485),(1479,77077544414117043620905126),(1480,74357239914028594649227462),(1481,972895730301067411),(1482,968374535333134468),(1483,1148541614467588279),(1484,74357239909522245437104278),(1485,106115557081245),(1486,1107994922022486151),(1487,1144046262788087982),(1488,38387490413869084560539692),(1489,108211478896886720403791879),(1490,8781695141208258961583),(1491,972869339471618183),(1492,869295345208918173),(1493,99516809453721),(1494,8892344072205848141984),(1495,9076870067985174544455),(1496,130307497345198),(1497,1008923427472842905),(1498,869299193432563872),(1499,138001327235220),(1500,12544632746363947991108),(1501,1067459227176771744),(1502,72544293960501566989893792),(1503,1085473625350578329),(1504,6896266878942124263804720187064326),(1505,4464580491881843572758),(1506,8264843990133075779605),(1507,869298094457749649),(1508,123708011618457),(1509,1148544911525994674),(1510,609134509597110200597730304150),(1511,9076843046387409870919),(1512,137455128584380),(1513,8855473099851636269140),(1514,106115020095636),(1515,9187437930889862357145),(1516,8560320698771720708229),(1517,1842018978516606982),(1518,124807187701924),(1519,124806717800596),(1520,1076466426565746848),(1521,9408947485158881575094),(1522,9408965512751396298927),(1523,1013428677173018784),(1524,1067447680156934276),(1525,1040432131183132807),(1526,1144019871287713966),(1527,1031423832416747653),(1528,1148555360443285615),(1529,1108016912255041711),(1530,140200014921903),(1531,1107986125795221654),(1532,8892402627797768069296),(1533,1130504123932049558),(1534,13208364209916567396390),(1535,1040435979809628310),(1536,76775866208404963610247316),(1537,23958855784),(1538,117659959222405),(1539,7748766888976957276835357435682910),(1540,111225861386506744800010288),(1541,869295345141809302),(1542,1148518522441531542),(1543,13208413748962578186278),(1544,120958896939173),(1545,140200417616053),(1546,1148550411634352305),(1547,7121298999746992775313),(1548,9076653868811560345735),(1549,314470019275912684102266372134),(1550,12953559214),(1551,139650191073343),(1552,9076870068535266418886),(1553,7969952822021810364549),(1554,1126028015316992197),(1555,9408947495606255337644),(1556,1130533264211607716),(1557,1396163717603188789),(1558,36574175475913290428973073),(1559,117110136520837),(1560,100617461858437),(1561,8855464075059792781364),(1562,9372026978707803414633),(1563,8855464076159304409142),(1564,125352446664809),(1565,1080990362527146085),(1566,100616522317956),(1567,950360136756641924),(1568,8892344075504718643407),(1569,12214345791),(1570,619042563936650647814188736722),(1571,77077876464532415068152018),(1572,38386863152510234679238678),(1573,1148524019664150688),(1574,12953510048),(1575,123708011634833),(1576,990909030103941189),(1577,1396214294936739865),(1578,7047444454062500708488),(1579,103366241173637),(1580,3136320334185749331972),(1581,1080994217999442085),(1582,1112521064658206901),(1583,15384967400829514850324),(1584,16711868629),(1585,140204243140798),(1586,1787959290313760772),(1587,1720444883154198590),(1588,1837530776884428881),(1589,111225344864159682825683021),(1590,9261373529272213880982),(1591,14094708658023879335961),(1592,4685909893919564873760),(1593,1396163717401862163),(1594,1396149973036507155),(1595,1720497661725851710),(1596,12987079838376621940768),(1597,140202632470718),(1598,1261054627055607827),(1599,1080994217999442092),(1600,314466089898014508338383159316),(1601,1148540514956067020),(1602,13909236883231651323929),(1603,29319587351400703724855321),(1604,14765490363),(1605,1720444884026662967),(1606,17114439868),(1607,8117540287063797440645),(1608,14295670941),(1609,13208440776058035019846),(1610,14094708658021262041135),(1611,12987016787981436035104),(1612,210015244501051),(1613,1396149973036711961),(1614,13023973324872827199510),(1615,869298093987987519),(1616,9408965508355497582782),(1617,118209782145156),(1618,1720444884831576111),(1619,1720444882952527919),(1620,13208337187766832357414),(1621,1396146124343336982),(1622,13208337187768912715823),(1623,14093884489946423287870),(1624,886471457437845056170932953120),(1625,106115154485396),(1626,544953148775759880),(1627,4464580457792821968904),(1628,13134568226422474448964),(1629,972865490711134353),(1630,140203571814581),(1631,106115154485412),(1632,13134550210374026240036),(1633,230284051016056423103342886916),(1634,881479805828060564950971359300),(1635,990898033041637524),(1636,84120156241948),(1637,881516070503235683983752314957),(1638,18858582120),(1639,13208337187768912502791),(1640,990910129817288852),(1641,1441255788969967648),(1642,107603621786168744485822532),(1643,115465402853049207104331808),(1644,108312969494662),(1645,74357461157846294518423702),(1646,968378385771700374),(1647,115465402853036562720612384),(1648,115461676862978686790393950),(1649,972895727079120967),(1650,9408659232236297961500),(1651,1441187618108071968),(1652,1720444884026376251),(1653,1148553161084772559),(1654,140203907260589),(1655,179776191578188),(1656,74357830281905344559374511),(1657,8191327264458147291268),(1658,1148550411030290613),(1659,45639348046437997980360724),(1660,15827729787694776238094),(1661,959372835784401053),(1662,1860056473280430142),(1663,7261652348774667755357265938145318),(1664,74357830281905344156844220),(1665,8412688192243149996164),(1666,106115154485421),(1667,132506520617147),(1668,1108018014988058799),(1669,137455128248493),(1670,1126032410477502638),(1671,2941239),(1672,1616826354777866278),(1673,1824027674583752780),(1674,1783495277937418316),(1675,1121517267924459668),(1676,1585388571379613728),(1677,132504104681649),(1678,140203907358901),(1679,138000857333908),(1680,123323420617480157725933600),(1681,19647332235249081641074710),(1682,107598382910851810973065293),(1683,1148549861677170860),(1684,29319919527918515347783700),(1685,77078245480486929828659406),(1686,9408920467961177366734),(1687,8523395679932774531204),(1688,140203907522765),(1689,140204444549336),(1690,175926222905361),(1691,544988887534764064),(1692,7261894951168312449307894763348000),(1693,15385134050510751096882),(1694,1396151622304153625),(1695,130307430326404),(1696,1468220762757849127),(1697,10551960984264655446030),(1698,11437445232199360462895),(1699,51509674068472335329081600336944316420),(1700,99517748903973),(1701,7674638256168252850309),(1702,1585320400517718048),(1703,1107989974220161199),(1704,1148538315999994054),(1705,13023910283276955811888),(1706,23690420328),(1707,4464580493531580956704),(1708,131407076188294),(1709,16711868569),(1710,3088737),(1711,12986944728738130567197),(1712,100616454529047),(1713,846776247694631065),(1714,1724945734069534770),(1715,9371648634557662142485),(1716,140203705950380),(1717,1126023616867565729),(1718,137455128584412),(1719,9372053975570247237780),(1720,1013428677709955220),(1721,132504104657056),(1722,15680241429891131244592),(1723,609136020865042665328319053961),(1724,616563056637691983182680465428),(1725,62870636553997930703454343),(1726,29319919527919614859411478),(1727,74356907723996135383269511),(1728,1540298698834763798),(1729,855784546259615879),(1730,7969808679346279424133),(1731,28412966877236173258014740),(1732,7969961822626344386713),(1733,126458804101254),(1734,609136020532996765652402487430),(1735,9187514495383337353363),(1736,14093884491596093464641),(1737,36573843403010710727557149),(1738,1540282755446382647),(1739,4464580493531446640672),(1740,972865490711117959),(1741,37178048044889095121666070),(1742,3689691126247949647876),(1743,62870636653085369849487496),(1744,1126025815689494701),(1745,8892375604550803300525),(1746,792729752691744903),(1747,16712081639),(1748,27649843304),(1749,1062977070912282788),(1750,9076770979996407218326),(1751,1121500773102297223),(1752,1148553161084510389),(1753,140202028269725),(1754,140202028310685),(1755,13577600837514064396392),(1756,945889557857589533980372901967),(1757,1148524020603781293),(1758,136905372770524),(1759,14130714927699797540944),(1760,140204444467390),(1761,7121280978200852373639),(1762,4685887373722404438036),(1763,8412539555859099582492),(1764,129757473317052),(1765,7969961830873688367239),(1766,13134590746619634556964),(1767,29319919527921814218211350),(1768,6937425968304082457275573987360788),(1769,12617964804669589348377),(1770,2809977),(1771,544986138151632964),(1772,3088695),(1773,554009278781251606),(1774,9224480049372071608498),(1775,1387141674270367764),(1776,990910679573217413),(1777,972865490979594373),(1778,4464580470437675474964),(1779,10330415389651731947542),(1780,10330613566177009647636),(1781,26297272838392927807053849),(1782,12544222866020157857817),(1783,103670074941846170930438166),(1784,106390158035979087915786269),(1785,1148550411030347951),(1786,1585329197751713809),(1787,3579082729299630284829),(1788,3375225),(1789,8892344075504718184593),(1790,544983389372465174),(1791,125906699329684),(1792,1148555360108077278),(1793,11363577188362316300317),(1794,2302073),(1795,8523368657784919343254),(1796,129757137608861),(1797,137453719003293),(1798,132504104444057),(1799,8449599694789078581381),(1800,85771571437601),(1801,1126029663510429853),(1802,140203102052525),(1803,1787984030600568836),(1804,5608377704740800397336),(1805,1950091627557437460),(1806,136905708282009),(1807,9076770979996205965462),(1808,1121518367436087446),(1809,38386973864503722820165657),(1810,42207978893598120644347820229944557718),(1811,1396149973036736537),(1812,720660063086346385),(1813,136904701681880),(1814,1121520016569286804),(1815,972894631594926228),(1816,7969880736940317376645),(1817,9408879927867479834831),(1818,1585320401457348633),(1819,1396185707164639257),(1820,1950128461331210265),(1821,8302007727800557535380),(1822,9076798002144061571207),(1823,1080994217999245484),(1824,8191327264457945718919),(1825,1441205211435032624),(1826,1121518367436087431),(1827,3468280650073100206105),(1828,1085495068914892964),(1829,8560320698774942154884),(1830,9076770979996205637767),(1831,616563358869318058268887244948),(1832,132507057561732),(1833,77078245493997728710770894),(1834,3579060210201981804573),(1835,12987016787982039588881),(1836,972894631594533017),(1837,118211795460249),(1838,8892375584755567239303),(1839,1126020863591932050),(1840,1126017017448734829),(1841,1130525566757953671),(1842,1126020863927492763),(1843,8302034753247350628505),(1844,11806208975238779346969),(1845,544953148775776264),(1846,1441221704109490201),(1847,1441187618913443865),(1848,1085497268139327681),(1849,968373436022988947),(1850,1044941228167430304),(1851,544971293066657824),(1852,8892402629995650343087),(1853,8302007728900203028615),(1854,127008962543780),(1855,123709756727450),(1856,106115489857681),(1857,11806488200064943972400),(1858,9408852908469007302810),(1859,140201759989950),(1860,15839494355),(1861,118761551700173),(1862,11437553318590417354774),(1863,11437553318590417379350),(1864,93696436884977388666396697),(1865,9076798003793396162695),(1867,136905708331224),(1868,16712081624),(1869,1044961022799388845),(1870,38387453493361538668937248),(1871,16712122609),(1872,8892393620597439586480),(1873,1085497268139319472),(1874,8892393620597305114799),(1875,11806353092076257116189),(1877,609136020754362200886062203014),(1878,77077913403062605470744752),(1879,9408839376776853749908),(1880,1441205211435089980),(1881,9076798003793396162710),(1882,1107986124788383891),(1883,911199434895179927940709875760),(1884,7932955736241568268438),(1885,136905708183705),(1886,1148524020133838998),(1887,38387859353240412939878429),(1888,1013428677710069956),(1889,140203572076757),(1890,127005875388566),(1891,959366238378950809),(1892,972885831676248197),(1893,7969961814377993674887),(1894,1144037465621381325),(1895,1387207095547764756),(1896,137454792704093),(1897,1837521980522930254),(1898,125906363785364),(1899,15237433991081509568534),(1901,1085497268072317085),(1902,132506654728328),(1903,1040435979809603750),(1904,3579091735399373381661),(1905,9408911461862038323398),(1906,1837528577726980174),(1907,38386715538020300621275180),(1908,886453928013460644046087569414),(1909,127008962560183),(1910,1842018980395655174),(1911,103374594981762692249214998),(1912,15237433991081979469849),(1913,137453718986926),(1914,1261037034668236822),(1915,544987237797503001),(1916,8302034750497363517593),(1917,1468229559052197894),(1918,115465033918153988346724374),(1919,945889557857517472536567668758),(1920,1400671166997897238),(1921,3468379745758382317621),(1922,1878117051278311474),(1923,572023678968537113),(1924,4464580457792821968916),(1925,1031423832416788613),(1926,100617461899397),(1927,6973441283542319898653),(1928,544953148775776276),(1929,127555161325577),(1930,77078245336345900410658968),(1931,1441187619047702557),(1932,1540353673946349590),(1933,65289927183388373549236359),(1934,116010624778388),(1935,123708011618464),(1936,140203706343614),(1937,140203907670206),(1938,137454792966205),(1939,7464798319493799970670217594937361),(1940,125358017388679),(1941,130306356584580),(1942,628949106676163193777623335126),(1943,720660063086346375),(1944,824246703007891591),(1945,1085494515601817736),(1946,609136625549358436972127109254),(1947,136904768757973),(1948,1585320401323089945),(1949,1585320401457250329),(1950,131957302001805),(1951,614085967227608350223638904980),(1952,75264192569184845861150872),(1953,137454054506653),(1954,1130524467044843668),(1955,869299193499558033),(1956,9408947495604309180605),(1957,1013430876934627488),(1958,8302025743848468652185),(1959,1441221704109490208),(1960,12839352759550854438940),(1961,7748752081750438496603893685411872),(1962,140203706032311),(1963,972865490711117957),(1964,116561924366501),(1965,1085495068646285488),(1966,8892344075504449691793),(1967,123709488275604),(1968,132504910045341),(1969,707149264204234897),(1970,13245334269153927553118),(1971,13208413748962577801223),(1972,1148555360644874430),(1973,594282856124500891624589729940),(1974,72543961883070644891132052),(1975,11363649242107861958661),(1976,9224480048822248685746),(1977,13758931132),(1978,1026941674541514884),(1979,121510263562405),(1980,16712081591),(1981,614086269754247217548077826200),(1983,1396149423549374502),(1984,886458763716739078921877053478),(1985,128106796458149),(1986,10330568524683177787400),(1987,1148542163887775922),(1988,132505916580013),(1989,1324087980348203017),(1990,968358042658717828),(1991,118207768879236),(1992,4464580474287509905430),(1993,954862087519248519),(1994,107598567378292548068548676),(1995,68916889244808478203216004),(1996,131956697145449),(1997,14093884496544566591535),(1998,1720563082667417655),(1999,131947905556497),(2001,9224398978529317322884),(2002,13577312602188096593959),(2003,123709488275652),(2004,999917878961823879),(2005,67103352950413652806238343),(2006,59152937982236026147248892085931458596),(2007,1720444884026613847),(2008,14094852773213029195801),(2009,1540281106178916377),(2010,115457101791187840623108118),(2011,3763487110841554223108),(2012,1126031863003578541),(2013,1261043631469543432),(2014,1261055728781828104),(2015,1585320401457225760),(2016,9187559531922454118424),(2017,1992455546985175367684),(2018,3763342978061292322820),(2019,8486529194685113376822),(2020,191870819483724),(2021,28110846098320300186370076),(2022,2271852729299684337512623165022254),(2023,1121523860765065240),(2024,210469454010749894714980565017),(2025,16711999671),(2026,75566055071195379098886291),(2027,27203967239144242988359686),(2028,572010483352567861),(2029,138000991617174),(2030,38387564200851427920691238),(2031,161079661477892),(2032,99516339626118),(2033,2140065532221906542598),(2034,14093884489945752133694),(2035,972865490711134343),(2036,7969817686545802666130),(2037,136905774579814),(2038,28412966877248818111520788),(2040,122610379243724),(2041,4464580493531580956701),(2042,9408798850425574096920),(2043,999917878961954963),(2044,8707872125669363646620),(2045,127555161342085),(2046,15839494323),(2047,4685855830930679373849),(2048,9371900852633093767193),(2049,954848886466486293),(2050,8302025743298779947161),(2051,8744747577974843482260),(2052,8781695141206178611372),(2053,762601289559132622183368638470),(2054,3468379745758583398420),(2055,864795044384989340),(2056,9076843046387410722951),(2057,1783478785128718412),(2058,140200014872726),(2059,77078245480485829779841196),(2060,11363577191111095369757),(2061,7969948315126936633497),(2062,11437373172956055117849),(2063,9076870068535266394151),(2064,130857387729079),(2065,117661570228361),(2066,4464580488031875031093),(2067,9076870068535266394247),(2068,3763541157889266212870),(2069,125906229297206),(2070,9076766458802244731033),(2071,972865490711109768),(2072,5497674726697110544406),(2073,10330559516384411435016),(2074,1932073379146440726),(2075,36573843236354982177644569),(2076,8302025743848535761041),(2077,69827109249079),(2078,1071984270166507591),(2079,116561924366485),(2080,103374594950219900188172295),(2081,5903665252851260653701),(2082,12617996332616565317651),(2083,7896134314484615553175),(2084,7969961830870668173448),(2085,7969961814378463568008),(2086,1387199398966370324),(2087,4686017987456105054233),(2088,28715308994614063085436932),(2089,13909417040410885677094),(2090,1013428677844312197),(2091,1441221704109391897),(2092,74357129233564150579642518),(2093,1107989974220185766),(2094,810733705034899477),(2095,968378385771577497),(2096,1842007985816510510),(2097,9076622340864583655447),(2098,11806353092076257017881),(2099,16779149373),(2100,135802303979684),(2101,1121523864993980569),(2102,38387453493357689371549721),(2103,279801652587471656092023791662),(2104,38387896287281850679427097),(2105,8412674680344354005173),(2106,1720444884026638401),(2107,7969952812676565639318),(2108,34156176249234388490338350),(2109,7969714099905612619911),(2110,11437841561061196996633),(2111,8892344075504718569632),(2112,1720444884026400827),(2113,126034354081518715711144013),(2114,117661570228375),(2115,11806425149670295044141),(2116,115465033918162785513693209),(2117,887275652884635668),(2118,56830784589637789818031593786381361156),(2119,6937425977377666932251830249529364),(2120,1261055726567235604),(2121,3763397025106856566790),(2122,1148555358832697527),(2123,1441256888481579040),(2124,1819524072808636460),(2125,7748766872050630666602952947974206),(2126,129757473153181),(2127,66498188942734347585355909),(2128,13208422760010325221414),(2129,945894393560867997995703713830),(2130,33551012273072582468943916),(2131,720662262310944901),(2132,15238406774100727439415),(2133,1697910391671627831),(2134,4464580493531110973495),(2135,13208337187768711503919),(2136,7969952790685863182469),(2137,102770058298488782395449373),(2138,130881604994736979389620253),(2139,14647097629632178044934),(2140,3579060210201981788189),(2141,1540284404713799702),(2142,36574175475913290428915729),(2143,4464580488032076111892),(2144,1012738319093439253095324467204),(2145,15237452008780970213426),(2146,79791723824976111685672964),(2147,6678405983748827086872),(2148,64080189707046046227693714),(2149,240188478356786131135161884676),(2150,106391228082248849583415361),(2151,106115154485269),(2152,614086269754220194849526882456),(2153,1720513054888542302),(2154,115461123627295157731049566),(2155,14093884496544365289527),(2156,12953559217),(2157,8412584591855373287478),(2158,3689691126247949672454),(2159,11363649248705133256724),(2160,140202632290487),(2161,1148541615004565708),(2162,100617461932185),(2163,106115490046112),(2164,74357498236005667501957255),(2165,106115691372716),(2166,9076667379610442629270),(2167,120959232549012),(2168,1013416031178588313),(2171,74357830277398994273820838),(2172,14093884491595489198127),(2173,1932097572764819485),(2174,75566940609493107073401023),(2175,9408695262138332397718),(2176,851280389426561052),(2177,16846012620),(2178,14831845404),(2179,217707664891948),(2180,130869245478018421174206483),(2181,9408870923967094718518),(2182,1130533264413204676),(2183,8377402727519507583353374466564115),(2184,1085497268072390852),(2185,30830486412042050748956678),(2186,720660063086346256),(2187,11806335077677747380245),(2188,124826092322162295106363431),(2189,84122438541444),(2190,14905261980171605827628),(2194,41210571094161076857303765134042406933),(2196,123626574292487310632460309),(2197,140200686092448),(2198,132506520928429),(2199,132506520682669),(2200,10330320810210796642311),(2201,17114341536),(2202,10268778512),(2203,53175367061162214819954161126564052998),(2204,1932095923027591238),(2205,1819489987679658030),(2206,8264952076524132671509),(2207,123709890969806),(2208,5756032705080064180249),(2209,132506520682660),(2210,13134550211474074664996),(2213,140202833461405),(2216,4563940823760152959125989561450524),(2217,6973414252596089569312),(2218,127008962543797),(2220,5497674726700801859609),(2222,680110070025592902),(2223,9408965512753544134839),(2225,16174760113),(2226,9408947486260138262718),(2227,1261055727976554521),(2229,1126025815689371805),(2231,11363649248705133297709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722851,get4 s2722851 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722851 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38406784050e9d 0x78c2e58b1513d6 0xe5c0be856f0a76 0x24744818923118e) (w 0xe1455e828311e2 0x1b5c505835506f2 0x12641b786bf0daa 0x5ae04b874b02d6)) (q (w 0x23c44638e551231 0x31407d8d790932 0x246c04b874b02d6 0x5f610c8b2882d7) (w 0x5f41b7c06d2235 0x18d458ac6111373 0x1caa0b5c74b02d6 0x26b442e85fb0632))) (q (q (w 0x196c6e688331076 0x43146e943198b7e 0x1ddc409815502ae 0x7740d7485d8252) (w 0x1b5c74b41af81ae 0x2a5c1c28bb69653 0x2ede06280d7118e 0x5840d783791205)) (q (w 0x443c3a741618932 0x1dc4202841f12f6 0x264c59b85170afe 0x12640ee8fed130e) (w 0x16c45204d798252 0xfbc6bc89031e3e 0x2a5c463816107d2 0x29dc35f86c51246)))) (q (q (q (w 0x16fc31b8e991d3e 0x39565db80f3123a 0x3b9c2fd8ce90d21 0x231a348c65b0af2) (w 0x27e454b830902c2 0x1a4449187071d5e 0x374c4b284030aca 0x18f44bc883b135a)) (q (w 0x2004102863b04da 0x126425e8a6b100a 0x2edc2df88f10252 0x18ec102831882c3) (w 0x1b2c37f8721061a 0x441454b838504db 0x2902184c59b118e 0x2714298837904da))) (q (q (w 0xc246bc89030b06 0x24742df81290932 0x395448f8bb701e6 0x25ec4bc908c84db) (w 0x2cdc3b884030a6e 0x12640ee89871326 0x16c44e643098252 0x231c18489031e3e)) (q (w 0x248c54a8707152e 0x5841f483ef04da 0x24745db8e55123e 0x1a5a0b0c8f101e6) (w 0x3b9c7d6863f04ca 0x295c7d782250742 0x20fc42b88870bf6 0x204c201896b2106))))) (q (q (q (q (w 0x25944f0880d1022 0x24742b7865b0b7e 0x3a645948923123e 0x5842868919152a) (w 0x12cc47888af0252 0x1d2c04b849909a6 0x3caa04bc91b02d6 0x5862f285e3005e)) (q (w 0x5ae36086c50622 0x9b631a82190dee 0x25e3a584b3012e 0x1c0c1728d6519d1) (w 0xc6635a872a8613 0x922348c397135d 0x181c55e87f70542 0x2822303cbdf062a))) (q (q (w 0x2016187831505d6 0x1d3c42e87bf18e9 0x11dc201880a930f 0x4a4598480b8ada) (w 0x290435f86f6935f 0x197c11285fa9413 0x25e04b88dc94d7 0x12e26b2c6b11f59)) (q (w 0x11c5754cd599aa 0x7746f5885d130e 0x12dc20f879f0ec6 0x4a424c83e907de) (w 0x1a7422a86968f3f 0x261e15a83ce90bb 0x3bca575c0391f89 0x38744a14d798556)))) (q (q (q (w 0x3a6270ecf790db6 0x2ba272ac8fd0a12 0x18cc4dc4ae9890e 0x301476446118c22) (w 0x3a5629285629373 0x2f740b04e978892 0x15e43cf4ea99bfe 0x1e7e2868a948af3)) (q (w 0x1b5474f4ed9928e 0x284c0b48a0a9e57 0x3a6474f890306f2 0x3e862868e989efb) (w 0xde452681692255 0x3fbe2a5913e82d3 0x1af425e82fb0ba5 0x2d2846c9e512d6))) (q (q (w 0xbbc4c2846922c6 0x2d611a8ec507a6 0x136a862c1d102a9 0x196408a50f38802) (w 0x15fc20189e0a1eb 0x447e4ce8300a21f 0x44863ea8759226d 0x25e43bb88071ba1)) (q (w 0x317a6e8c7af0f66 0x1b042f25123803a 0x44fe317891ca24f 0x325b3c57116cd) (w 0x38c2e55147973a 0xa6e14d823ea293 0x3c0e2b883951e05 0x40728a6c6611459)))))) (q (q (q (q (q (w 0x18d437d514f8f82 0x455e1d48a568df7 0x456e0f3847f0b51 0x204c41f8887180d) (w 0x77c57651619022 0x441a576cae70a76 0x1d1c8834e179c2e 0x206e40d85a0a2d3)) (q (w 0x16f28b6c4872045 0x4a459b51718916 0x1d4e2988752a2e7 0x25fa8bac63515ad) (w 0x4a44bfc1d1072a 0x45e631a86f6a2ef 0x28b2895cb9b2255 0x2e6c1f2517b8412))) (q (q (w 0x7bc8954b9b83de 0xed416083e2a257 0x18d437e512ba256 0x45fe4dd891b22fb) (w 0x2ae2895c1ef2255 0x2aea55cc4050806 0x100487a5181844e 0x1014146836aa1eb)) (q (w 0x295c851910f1f5e 0x16fc32d90831926 0x204441f880d0932 0xdae4b28813110e) (w 0x205a408c47f0d35 0xf3a780c5711e02 0x3c020f5c1eb0576 0xd741074f018266)))) (q (q (q (w 0x2592887c3010606 0xddc25d482d905a 0xfbc8654377897a 0x432e24c84bd0976) (w 0x4472503c35f140d 0x1b1c3dc511d871a 0xe7452b51839ada 0x460c10a8fdaa30b)) (q (w 0x29528c3c6470e32 0x458c75251898582 0x3a8a8c5c37315aa 0x191c8c58d0722c6) (w 0x160c8064ea38c66 0x46362458426a317 0x2134384918f890e 0x2f04183484d9ada))) (q (q (w 0x2f0652f89e518be 0xf728c8c26b0f89 0x464e16b864f21d6 0x2cda78ac7071e29) (w 0x2bda8cac53b03be 0x2bde23f82bb1aa6 0x354e47b8e551155 0x38767bc8e1d1175)) (q (w 0x34066848ad51a01 0xb7c1cb81331059 0x1d2c70e8d531cab 0x465e2c1809701ba) (w 0x44142e386bf1e59 0x26ec8bf86f91232 0x134c8cb86892333 0x38c391874b010a))))) (q (q (q (q (w 0x23c28cbc09701ba 0x1d2c48f8f791e06 0x36428cdd197012e 0x45c4b28813110e) (w 0x2bdc44a81ed222a 0x3cc463891d0cb6 0x25c07180c50e96 0x22bc8cd91970b06)) (q (w 0x25a8cbc09701ba 0x1d2c70e8d531caa 0x354e8cb918b0b06 0x23c470ecf79123d) (w 0x354a8cdc74b1cab 0x354e8cd80971e06 0x3c0e4dd8a3511e1 0x44fc8cdcad711e1))) (q (q (w 0x3c0c8cb918aa33b 0xef28c5c74b010a 0x294419982a905de 0x3b40068a490466) (w 0x7b42009115214e 0x458444a8b4500de 0x231c32d811715ee 0x246c89f850d06d6)) (q (w 0x1b6c8ba8ad70df2 0x1d2c26984b311e2 0x166c6a987230782 0x25c8c591490ade) (w 0x1bfc66a436b8d22 0x1a464f2896b211a 0x2ae2528c1232189 0x209426d8c970ad6)))) (q (q (q (w 0x2d162b88499101a 0x18ec6e682fd0795 0x45941c3838b0e36 0x20bc28a90150faa) (w 0x35f42d18ab9022e 0x420c34884b713d6 0x3440728b4512d6 0x16fc36d80970932)) (q (w 0x166c3a584d30e0e 0x394a25bc1d90ae2 0x218421084230b2a 0x231c25b8d290a62) (w 0x1c1c2b881d91dc2 0x3cc48d913f1246 0x3de48ba8ad70b36 0x134c4788e551e06))) (q (q (w 0x1d2c04b80850932 0x14c48af44b786d6 0x7448068b370aca 0x1b6c49187070246) (w 0x1c7228ac8f10932 0x37428a49eb95aa 0xdac3a58097096e 0x14564dd86f8896f)) (q (w 0x2d1604289230daa 0x20a634a88290b4d 0xdac3a58f011689 0x45dc04b84b705be) (w 0x3c0a1b5c097096e 0x143451a44b7810a 0x27947cf89da968b 0x14ec57388950ae2))))))) (q (q (q (q (q (q (w 0x313446381c503f2 0x28d4286890301ce 0x12dc2cd88f11ef2 0x25c24c84d30966) (w 0x44ac8ab8922896f 0x221c57388c71992 0x1374406881313ca 0x126448181330ae2)) (q (w 0x1ab41558c1c93b7 0x71423a83e507c6 0x22ba66acd290b42 0x3cc04b891d13b6) (w 0x4cc6e24d53896e 0x466479680e30a62 0x171c35f89191246 0x45fc28a8a951d32))) (q (q (w 0x145637484d31376 0xf946e2c70b1419 0x39561bf81f71e86 0x25c25b8d530a29) (w 0xd541ef8902896f 0x20541c5875912ea 0x361c26e882d038a 0x4a416f80dd0932)) (q (w 0x166c3cf8b4c8a2b 0x53426984b30a2a 0x15bc24c8aec8f3f 0x1c7435f85d695db) (w 0xdfc09189c50a62 0x134c2598aed118e 0x15bc2cd80dd029a 0x28d448045d79206)))) (q (q (q (w 0x1e7c2eb850d152a 0x166c0a684d30966 0x1c745d090d295db 0x25d4584835504d6) (w 0x20544098759110e 0xe8429885330a72 0x15bc41689c509ba 0x354e16f80dd0932)) (q (w 0x205438e87590e91 0x12644e284dd0a62 0x160c28a474981ba 0x35e2780c097096e) (w 0x44cc39c8ab70b62 0x248c38386d5152a 0x3c0476c89031af3 0x2bb40a684d30966))) (q (q (w 0x25c25b85150aca 0x1a443da8ab88a2b 0x14dc40a880d2212 0x13744f088c70a7e) (w 0x48c2c18e55138a 0x2d1448d865b0b7e 0x12cc47891751c3a 0x3740a6849909a6)) (q (w 0x2d1447b453f812e 0x12dc28a853e8d23 0x16b4626453f9206 0x1a444788d79146a) (w 0x2bb425984d3029a 0x14548ce853f1206 0x295225bc097096e 0xdfc7a14515853a))))) (q (q (q (q (w 0x137408b8c068a7f 0x16b64bc883b135a 0x1ce4348ce1512cd 0x2bb61bf89c08f6b) (w 0x1c1c39b846d18c5 0x385609984dc968b 0xf8270ed1951181 0x234444f837f05a2)) (q (w 0x79c6a9870b0716 0x1d246249195038a 0x15bc24c81291fda 0x2cc199474981ba) (w 0x160c1d4882c9893 0x3b66153832c9aa7 0x330a780c759060d 0xa9c3414f0388ee))) (q (q (w 0x3d0e32789669e5b 0x12dc806c6190ded 0x2c242e684bca107 0x2054406875913ca) (w 0x37424c812912ca 0x2c2636b891c901b 0x9247fd837d0441 0x2b741c5822307ba)) (q (w 0x1432416c499105a 0x166c26984b313b6 0x2c2430c86fd11e2 0x2b7684186db096e) (w 0x3172846cfa11175 0x423446e83791efa 0x166c584861b15ba 0x420c25b84d30966)))) (q (q (q (w 0x26ec37e4add8b8e 0x18643748add1377 0x12cc2864add896e 0x3df637e859b09a6) (w 0x9b447889db11b9 0x12cc5848f7d1236 0x420c36d84b70c32 0x186437489bb15ba)) (q (w 0x3e8462e49db896e 0x2c248414add86f2 0x175c3cf89009613 0x1cc22ebc6db0daa) (w 0xf741c587430bde 0x417470e45ef86fe 0x126441686b50bde 0x20543e0814d0c32))) (q (q (w 0x15bc4b28813110e 0x171c47482d70252 0x2b7447688d90c36 0x134c259859b0bae) (w 0x171c0a686db0daa 0x12dc84189db1612 0x160c6bc89468baf 0x2b722f7c80d0aca)) (q (w 0x282462e8a130b62 0x17bc46e873186f2 0x171c37e85d711e2 0x12dc30c84d30966) (w 0x53484186db0daa 0xde451545d793b6 0x1b143a488e70bdf 0x1b5c36d88fb1fd6)))))) (q (q (q (q (q (w 0x9b47ff88e68e87 0x1d0c4a0853f11a2 0x12cc7f588fb1292 0x1d0e36d86d70d7e) (w 0x17c41ef81c51325 0x407419083550716 0xb7c22e8dd10602 0x1b6c47880dd0252)) (q (w 0x420c4ed85d70e86 0x1cc4472445d896e 0x17bc46e47318dfa 0x186426984b30e62) (w 0x11740a686c5096e 0x240c84189db0bae 0x3c8c7a189f888bb 0x175e0998d52896f))) (q (q (w 0x2f522f7ce9b21d5 0x175a398c1ef01f6 0x17bc1f245d785be 0x2f845d245ef87be) (w 0x17bc1be8c1d21d6 0x198c51645ef8b86 0x198c3308d648e87 0x1d2664c872f0e5a)) (q (w 0x40a23a5c45d0e95 0x11ec6dc868d1f5e 0x25e44d688250b42 0x271440089e5008a) (w 0x12640718ae715f6 0x2482346c53b0ade 0x3d0c353479f88ba 0x203660a866d1e46)))) (q (q (q (w 0x1f9a416c2c107b9 0x126425d881b1dda 0x1ca437f871c8fcf 0x14e4299902908b2) (w 0x259402287e70a62 0x25e44d6882b158e 0x2194431886d13ca 0x206e24c856f0dde)) (q (w 0x2d24c9c5d711ed 0x58e11a824f02c6 0x7f40b1881b1325 0x264e16b84d307ca) (w 0x3fec35386470441 0x307458386710492 0xb5c4c9837d06da 0x175c478499385ee))) (q (q (w 0x24640fe90e7138b 0x206e3cf88af1036 0x23c24edca0d049d 0x24640fe85d70bde) (w 0x3e6448f88c70d1a 0x18644c9881b06fe 0x17be457879f0e96 0x7f44688ee11281)) (q (w 0x175c47d8c4d01ce 0x22bc24c85ef0b06 0x17be33d8f2081cf 0x24fa346c80d1245) (w 0x459240dc9430c42 0x1a444e08c630a4a 0x44cc0fe89938dba 0x134c7cc89231457))))) (q (q (q (q (w 0x183a56ec6190d1a 0x248c36e8afb8cf6 0x3fec12482210b86 0xdb460e8a0d160e) (w 0xbdc30c8add06fa 0x7f485c894095bb 0x2554895913311a2 0x126445780e715ba)) (q (w 0x444a073c79f0e96 0x26b43978bb908b2 0x208c02280a713ca 0x168c5798d29104a) (w 0x2b7624c856f1afa 0x58c29d8df711b1 0x2ab41f288c114f2 0xb5c24c84d31152))) (q (q (w 0x2b7429d8cc89613 0x3bc1874add838a 0x43c456e89189773 0x284c1ee838b115e) (w 0x39c3a586191612 0x92256ec2d70d12 0x8640828a0d160e 0x23f2584c5c306d2)) (q (w 0x7346fb8d29219e 0x2f8624c88d30a76 0x37dc69480c521b5 0x1884467853b039a) (w 0x206c24c856f17c2 0x2c245368bc90e62 0x1e7c56e861911ba 0x237240dc74b01ce)))) (q (q (q (w 0x39c40d8a6d86f2 0x28ac619481b923a 0x3a5c4fc4a2b91da 0x2c2461a89cd0c0a) (w 0x1a345158bc90e62 0x29b430c84d30966 0x39c40d88af123a 0x2592073c79f0e96)) (q (w 0x2d346ca46059baa 0xa84341468d89a6 0x20ec4d690a28e63 0x3fe421e86ae8e97) (w 0x7f448d8647144a 0x12cc16b8aad07ca 0x21430c88af123e 0x1e7c042861f0c3a))) (q (q (w 0x279c66a481b81ce 0x12642b7853b15ce 0x259607180850c32 0x7f42eb8c4d11e1) (w 0x247c68d89651232 0x206c4578cc906da 0x39c3cf80850c3e 0x30745068a3e92cb)) (q (w 0xdb445d88bf116e 0x285c32388f893cf 0xa9c11682050d4e 0x1ca515c9db04a2) (w 0x2254039c19f00ea 0x257c515806f1c22 0x20043ac878112f2 0x126429d8ae71012)))))))) (q (q (q (q (q (q (q (w 0x38c042861d0c32 0x2a8449140758506 0x247c68d80751232 0xdfc1b68355183a) (w 0x279c66480850c3e 0x187c30c881b12ca 0x39c3cf80850c3a 0x1d640d837911ba)) (q (w 0x2f4429886c715b5 0x2e92073c647144a 0x6e4309419f8542 0x34148758ede8373) (w 0x17ba400c2e9046a 0x202660e837d12ce 0x361a40dcd0521d5 0x313453881c5022e))) (q (q (w 0x1076171841c92cb 0xf824f3c04b00e1 0x4a43024a2ba312 0x25845848c368c0b) (w 0x20344764a3f8c32 0x71464f480d91ce 0x2d142248ff09543 0x30d4584895495b7)) (q (w 0x5348924add8c32 0x28442e689f69793 0x285443145cd810a 0x2856377886f10ca) (w 0x28525f0c5831ded 0x159426985711792 0x1e7c22e80751dee 0x23c478a892288bb)))) (q (q (q (w 0x534269845d142b 0x117603a879f17c2 0x2b725e4cd1d1245 0x45ca56ec9590c3e) (w 0x28fc29881c5018a 0x3c544e69133149a 0x12642698bc915ba 0x2f8422e8085029a)) (q (w 0x21ba22ec0750f3e 0x8b454d4a3f9e02 0x23c42e688dc9537 0x18642e38a0d1536) (w 0x413256ecaf9010a 0x2a6c47c4bc98eb2 0x21943a9841897c3 0x12644fb86ef07ce))) (q (q (w 0x18643028be115f2 0x39f23a9c583010a 0x1bbc1f3886f1792 0x2f26042896113ee) (w 0x23624b2d0eb12c9 0x18145f089651792 0x1d4c2c180850c32 0xd5460e8add141a)) (q (w 0xdfc57c836d06fa 0x2034619475386f2 0x203630e85c70c32 0x25e43bb8807211d) (w 0x25d43d787b312f6 0x2a6c40688f112cb 0x21430c85c7141a 0x2be44b288dc901b))))) (q (q (q (q (w 0x25961aa837906fe 0x191c35386751245 0x2404404896095bb 0x45c6e883069793) (w 0x2fd260ad0eb14e2 0x305400688ed05e2 0x29c47fd82050096 0x43ac1168249049e)) (q (w 0x28345f08add1792 0x186460e880d12ca 0xdb41be8355010a 0x1d4c1bc837f15f2) (w 0x1d603a879f08ba 0x11764a5861f1291 0x1d4e35386711839 0x3aa23cfcd071a35))) (q (q (w 0xd1476f480d8432 0x222a4a4d163068e 0x2c1c57d488b8c9e 0x240a4b2c6dd04c2) (w 0x14c46eb407580ea 0x2bee2a7871c95bb 0x1c845e4c64f04c1 0x1c74363870b19e2)) (q (w 0x193c13886a697c3 0x30ce3268426982b 0x2b541c386751ad1 0x335633b86a4993f) (w 0x35a24fec9fd165d 0x88c87a469f8d3e 0x1a7e327869e9a0f 0x294268ec55b1381)))) (q (q (q (w 0x18946d54d538ef2 0x35e633d8d689acb 0x37326cac6831685 0x1d3489d485590aa) (w 0x36e6331914c9b57 0x1c625d8c70b1761 0x1c726e8c6510ac2 0x28b26eacc8d1fe2)) (q (w 0x10fc4304dd785c2 0x1c745d887209bef 0x2d146ca4bb195aa 0x38761a283889b2b) (w 0x1c6274bcb4521c5 0x19543904df79bee 0x406274dcad504c2 0xad489d4ea985be))) (q (q (w 0x3bde77887709dc3 0x2e92790c55b1761 0x3e45924f7d8cf6 0x27f64fe8aee964b) (w 0xb7c1cb89c70601 0x103e2078612938f 0x2d927d0c2e9185d 0xba47854b6589f6)) (q (w 0x3fae27b90549e17 0x33c27f8c4fb2091 0x9a43214cf18dca 0x3ece24f8fb28c87) (w 0x405a604c61f1811 0x1b9c82c4fff8dc2 0x41260669108a02f 0x2a126fac5771be9)))))) (q (q (q (q (q (w 0x4844bf4a8585d2 0x2c263148b0892ff 0x33827c0c2251f01 0x35422d4ce18d96) (w 0x16061c2858088b7 0x2d2184c3a10611 0x186c42a40b58c5a 0x34063168d0090ab)) (q (w 0xffa51bc385146d 0x111437e85d91bc2 0x1c6428186c30992 0x2e265c486bf0aa6) (w 0x181a826c03b21b9 0x189c53b46078c5e 0xe1407d8a0a8c4f 0x14ec52988c68c5f))) (q (q (w 0x11447db50558a62 0x420e2e588c6a0b3 0x42364a085cb11a1 0x1c6a847c45f0c19) (w 0x3f7c10650a384f2 0x3f7e53b8922841b 0x18641b550a78c6a 0x3f7e03a8fdf06d7)) (q (w 0x1c74390870b1791 0x440a85ccad51793 0x466a862c71d14c6 0x175c867c07506d6) (w 0x23c2869c8dd1fbe 0x115c2bc4f419e82 0x6bc6f58fed166e 0x1afc54b88c703ba)))) (q (q (q (w 0x246437b826d1236 0x126425981291662 0x6be03a839706d6 0x3a7c48e861b123d) (w 0x246c5d5862f025e 0xbdc04b84d32106 0x1d41b588af162a 0x433c7ef81af1376)) (q (w 0x6be03a836b21a6 0x15e66758fef1391 0x1c6a4ddc5832309 0x122444a4b31977a) (w 0x6be0d789208913 0x421259bc6c70e3d 0x408477580b508d2 0xf9c886871e977b))) (q (q (w 0x74445e4deb8a62 0x198432d8fb69fdb 0x212e4258668a107 0x1dc2842c1dd02a9) (w 0x27f41e5475b8eb6 0x2f3e5e7872e93fb 0x13744bc88232199 0x12642698b4d1246)) (q (w 0xf04600811721ca 0x433606286db00ea 0x22ba0b8c06902e1 0x38c4614b139626) (w 0x231c07188dca19f 0x36541a283baa1b7 0x48c55950dda01e 0x439e42b87bc9567))))) (q (q (q (q (w 0x43d68328ef10f95 0x374c19180471f6d 0x31cc24c80db0252 0x44363288858a213) (w 0xdac25984d31e81 0x420c3974f4180ea 0x35f457989ad026a 0x37c40f1853b1046)) (q (w 0x24644d78fdea107 0x3d0603a8f41115e 0x208c57989ad153d 0x41544638df103c6) (w 0x1bdc48e86bf0c5e 0x15bc03a84991b4e 0x38406790828c5f 0x1b5c303812f118e))) (q (q (w 0x18bc48f861b123a 0x15bc48d88f1072e 0x3f7c13690cd012e 0x134c1b58a771232) (w 0x31417b84990966 0x3d0403a90d3035e 0x2edc5b588ae819f 0x434c03a81af06d6)) (q (w 0x35c46840cf819e 0x8b412740e19172 0x296c1b88abd22c6 0xae415a87a2825f) (w 0x9b655e8804835f 0x12ea067c0cf1241 0x186424c89f71bd6 0x1bbc43289e5010a)))) (q (q (q (w 0x20ac0da436b819e 0x218c4bc8ac710da 0x40a20dac4990dde 0x1143f385390a66) (w 0x6d4303c49909ba 0x279424c856f158e 0x20ac431897910ca 0x1cba0dac6ef10da)) (q (w 0x15bc56390531a0e 0x18be43189ad12f2 0x1f9e3238add0e3d 0x3b8a402cb0b060d) (w 0x2d0254fc56521e6 0x10043e086130446 0x18643778dfd10de 0x2b7636e8133010a))) (q (q (w 0x239a579c3970c5d 0x21422c85ed0c0e 0x10048ae87c89617 0x8ec5d286130556) (w 0x170c04286190dca 0x160c5e784da976f 0x341e3728bcf873a 0x2d5426d84510c0d)) (q (w 0x126426988ed169a 0x218c4bc886513ca 0x29ca303c86d1056 0x251a445cf231116) (w 0x2a7c70046078c0e 0x126430387070cda 0x17ac042861900ea 0x33c377886312f2))))))) (q (q (q (q (q (q (w 0x6c2278fb6953f 0x12ec25c8595014e 0x342477985310a4a 0x137426d8401008a) (w 0x181c7918e010aca 0x134c54f86c10d8e 0x27942f580750932 0x1bbc431897910ca)) (q (w 0x3fbc7794607819e 0x159426d84011a12 0x3c8c70086dd19d6 0x25e430389230e0e) (w 0x33c24c86ef10c6 0x253c30e8954953f 0x280650089409bd7 0x2146fec61d1239))) (q (q (w 0x2a7c7a0c91b019e 0xcdc1c5872e953f 0x184c08a86cf0cb2 0x2b1c26e8401022e) (w 0x15bc3728979135a 0x1752841cdf91fbf 0x1ac41f484b91dca 0x3f9439582fd083e)) (q (w 0xa447418faf0e5e 0x3947768fc5192a 0x2b8c2e6847118e6 0x12640da88f7072e) (w 0x21bc3e087d50bd6 0x26b4432896b13ca 0x238a2e6c6ef10c6 0x23e22eac8d915e6)))) (q (q (q (w 0x17542e6893f15e6 0x21430c84990dde 0x1b3c08b8ec48b9b 0x26b42c18bcf09ba) (w 0x1264377886312f2 0x173404286e50c32 0x17360678075153e 0x231c26d84011a01)) (q (w 0x25e45808583220a 0x1d424c86ef10c6 0x237437280cf0b36 0x23622e6c5cd153e) (w 0x2a7c2e689c516be 0x44a447b45cd9e82 0x21431181b5108a 0x1bba0dac6ef0bd6))) (q (q (w 0x1a3448045d58baa 0x25e425c85311392 0x1bbc432886313ca 0x341a311c0cf0932) (w 0x218c0da89ad12f2 0x186424c86ef13ee 0x2ef42ea41b5810a 0x12642698607036a)) (q (w 0xf9c34485c700ea 0x173432385c30bc2 0x6d606780850c32 0x1756323855b1db5) (w 0x1754426855707f9 0x35942f0821b036a 0x21430c84b30b86 0x191c06780750782))))) (q (q (q (q (w 0x14c45b341b58b9a 0x21b441589231392 0x33c03a85cd0dde 0x2c2c39745d59232) (w 0x12642b78ac7073a 0x26b44bc886513ca 0x1bbc436882b10c6 0x450a303c0cf00ea)) (q (w 0xd541f38307040a 0x191c24c836b097a 0x21944f2886f0eb2 0x136a1b5c0cf0dde) (w 0xe742c1872f0bda 0x21424c86071282 0x1bbc43189ad12f2 0x17540da80cf00ea))) (q (q (w 0x255464f88d0836b 0x155c67584268bab 0x1b042bc45ed8a96 0x1c1c53382050f72) (w 0x27242ad90db0c8e 0x6d42e684991246 0x3cc409b8cd88af3 0x7c48c191870832)) (q (w 0x31445790db0ab6 0xb7c23891368c0f 0x21bc3ac87d5072e 0xd5430388f10dde) (w 0x34406e89e501ce 0x15e4377836b10ca 0x21430c80750932 0x6d42e685c7019e)))) (q (q (q (w 0x3c3455540e791ba 0x222c49141b5862e 0x11b4294842686d7 0x33b467a88931ad2) (w 0xdac2e28deb1f0e 0x100487e436b85d2 0x25e425d84db0a62 0x1264432886313ca)) (q (w 0x1b7479180cf0dde 0x248c3838e010aca 0x15b48208fb688e3 0x18140948dd302b2) (w 0x126406580db03d2 0x25e443787790f82 0x408a294c6ef10c6 0x9b476e8d0908ce))) (q (q (w 0x380406280e709a6 0x11c449186dd0e0e 0x10ac30e8d9c88e3 0x5642d4803b0a52) (w 0x32c0f481291ba6 0x25e44378779010a 0x6c436882b10c6 0x21944f284bb0972)) (q (w 0x22e22bcc4990dde 0x1bba2e6c8b70c3a 0x28047e38607a156 0x1d4042836b08e2) (w 0x420a1b5c0e7019e 0x33c04286190932 0x11c61b58919046a 0x12644788af30ddd)))))) (q (q (q (q (q (w 0x33c03a80850c32 0x11c61b584711232 0x169c82684512195 0x25e4415815b158e) (w 0x47429c877913ca 0x21bc432886310da 0x1bbc4fb8d871a52 0x1a362b7849903d2)) (q (w 0x4394846861d119d 0x1d42e5868d0b9a 0x172e06780851402 0x38406b861d1b8d) (w 0x3cfa070c0c50b9a 0x3840378aa90406 0x3146188a6f025e 0x1ba425984d30b96))) (q (q (w 0x39c03a83c10c32 0x33c042847106d6 0x3845af8fc681c3 0x33c042836b08e2) (w 0x43c0598bf681c3 0x3b541c28abd005e 0x188c5e2410f832a 0x43c3f3838513ee)) (q (w 0xf9c30884b30d82 0x8643dc86c72286 0x3840738499019e 0x20ac6f888a6825f) (w 0x1fac5e2886d135e 0xe1409789f70dde 0x1b1c1f3810f0fce 0x8643dc91430d82)))) (q (q (q (w 0x126425980e10c22 0x38607380cf00ea 0x43e55e8c8904c1 0x1ab2097cdfd1235) (w 0x19c476e900922da 0x43c1b5c25f058a 0x134c1f58f8908e3 0x39c07086190932)) (q (w 0xdaa1f5c0cf010a 0xfac062826d04b6 0x21430c84d3025e 0xdae07080e7019e) (w 0x1b1c5e88ae9084d 0x460c3dc854b0aae 0x39c070836b0432 0x39e61d845c81c3))) (q (q (w 0x25921b5c6c70e39 0x29cc76f86cf05de 0x3e6404243eb846a 0x2d8a22ec0e1019e) (w 0x187c47345cb8556 0xfac5b145cd91d2 0x4140428619176e 0x33c04286190b86)) (q (w 0x247a1f5c45d01c2 0x187c48e462381c2 0xfac311c6230ce3 0x402a1f5c0cf010a) (w 0x21ba12ac25506ae 0x247a3dcc6ef1aa6 0x30ac47846718ce2 0xfac377886f0f82))))) (q (q (q (q (w 0x23b23f3c0cf00ea 0x1f9c46c8b5f15ba 0x1d41f5845d0b86 0x45c74747e7819e) (w 0x17346158960908b 0x1bbc43787c10fce 0x1d41f580e1010a 0x422c8aa43eb819e)) (q (w 0x173622e83eb019e 0x1f9e06780850c46 0x37fc38a90551231 0x1bbc43289e50972) (w 0x178c3f380c50932 0x33c04286190b86 0xfac8aa83e70432 0x4304769484d88ba))) (q (q (w 0x257c2bc80cb01b6 0x12644a189511176 0x250429488b88af3 0x14a604285790c3e) (w 0x5f45ef806d1c95 0x1bbc43189790a52 0x31476a884d12c2 0x186403a84b30fce)) (q (w 0x86407080cf010a 0x40aa070c45d07d6 0xe54884417d818a 0x12643028dd308ae) (w 0x218c4bc817d0bd6 0x1d4377886f0f82 0x33c2e6845d07d6 0x17345af817c8a53)))) (q (q (q (w 0x25722bcc45d07d6 0x166c17b8e190336 0x12e40be85290af2 0x21bc43287d513ca) (w 0x33c03a84990dde 0x17348aa83e701c2 0x186458a845d07d6 0xfac22e80cf010a)) (q (w 0x1d606780850c46 0x128408e899502a9 0x3864b68154819f 0x1ffa0bec1270076) (w 0x66e86f83070416 0x1e9477d851909b5 0x49c26e43eb8fc6 0xfae3d283eb0a32))) (q (q (w 0x12a452c445d88ee 0xecc5a2449981ea 0x237c5c488e28973 0x15e62af8e088a53) (w 0x13422e6c8091381 0xb1c52a4605805a 0x33340ad462387c2 0x1c1c42f89a48fcf)) (q (w 0x217e0918f10909b 0xcda449cf530b4d 0x3b841e7496185ba 0x265684c896d8796) (w 0x26be03b81070365 0x271635c83f10ba5 0x179e32883f50bcd 0xf924fbc1c52121))))))))) (q (q (q (q (q (q (q (q (w 0x88228ac3df0a2a 0x28061248ffb04f2 0x982533cefd12b5 0x3bcc7914a9f853a) (w 0x8d43728f3495bb 0x2bce7e9892095d3 0x2bce57980f311fd 0xf2a585c5311a6d)) (q (w 0x2c560ee908520c6 0x3ce25afc2b92131 0x3b3c58a4b638a62 0x86c5a74b1586be) (w 0x1ee45794b678b86 0x4544c28b34976f 0x25a4394838b0cb2 0x1b942b78fdf0d66))) (q (q (w 0x217a08ac9ad12f2 0x2bcc5db890903a6 0x154c2ad88c8966b 0x172e2e59020976f) (w 0x154c8a5884d1af1 0x196481e84e0977b 0x2ef44898fb10b06 0x26b40919167118a)) (q (w 0x21bc431877912f2 0x1ee448288db0dde 0x2cd411a8af300ea 0x1b446228ffc966b) (w 0x44ec0cd4bc58d96 0x30ee1e1819a979f 0xf0c0aa811d0701 0x1e821c0c3011ede)))) (q (q (q (w 0xf42639c35906c2 0x42fa5afc3cb16be 0x2cd65798b350c32 0x32261ad83630f41) (w 0x3e8a666c43b07fd 0x2cd44814d0186aa 0x27de4fb8c4c966b 0x2cd462681c510bd)) (q (w 0x542e94af395e6 0x2d7c129913a966b 0x2bcc4784253932a 0x2dbc2c18d80932b) (w 0x26564ca88ae95e7 0xf161aa83c51d6d 0x3b7a5afc2e10601 0x19641c586170d9e))) (q (q (w 0x13844f789690802 0x1b944bc89ad09ba 0x19645d784da9a0f 0x236a5d7c72f12d2) (w 0xf0c48147b98f72 0x1d6480e81551bbe 0x1bbc43787c10ef2 0x1ee64ca87b90252)) (q (w 0x410413583392125 0xc847c28ddf051a 0x1de43ac8979203a 0x1bbc43788630f82) (w 0x342609482df1422 0x265207ac0f50019 0x77c42f4d53a076 0x1734460855311c6))))) (q (q (q (q (w 0x237c6a988ed1b6a 0x17ac03a87b91a12 0x9941e847b9932a 0x248242fc35d060e) (w 0x2aba3dcc7b901e6 0x1732460c39503a2 0xae44e348df8aa6 0xadc377499586ba)) (q (w 0x26b44b4862e856f 0x1382317c56f10c6 0x342609a8321008e 0x30aa3dcc7b9115d) (w 0x157c4f54d538f82 0x8c485c88c293d7 0x458c7ad4d87846a 0x1c24307866f084e))) (q (q (w 0x18b435f86c70e16 0x183c23484269b3b 0x133c58383f50c26 0x1afc364870b0e12) (w 0x240a6e3c6290b86 0x371a6e9c9211e0e 0x7d46fd4deb8aa6 0x37ee1fa84269be3)) (q (w 0x2aca22ec45d04a5 0x452559c49f0e02 0x1f5422e4115846a 0x3efc431897910de) (w 0x21b4415856f03d2 0x21b441585a30b4e 0x21fa22ec1e90ade 0x10bc34b4dfd83d2)))) (q (q (q (w 0x37fe2888a58885f 0x341a08ac1151bf1 0x8d40918e098b06 0x3db43298dea9c33) (w 0x37ae84e81f70e3a 0x230c47b91010abe 0x1bbc43183c11c32 0x3ade0fb85149c97)) (q (w 0x1ee406a80c51c95 0x361c6ce4e4b9ba6 0x23dc880855f0e3a 0x392c1e08e191186) (w 0x3546e986ef10c6 0x48c6834d878f72 0x37fa6cec56f046a 0x44042af871d0d92))) (q (q (w 0xf042698d9d1186 0x1bbc4318d870b36 0x1ee406280d51ba6 0x109c2878f4a9b0f) (w 0x6b40d9852d089a 0x2edc0fb909d21a2 0x249a226c8c906fe 0x361c479844d1b3a)) (q (w 0x1d426986ef10c6 0x374c3dc80d5018a 0x1cf487586228a1f 0x14b61bf81b3200e) (w 0x296429681f70a21 0x15e438e86c9099e 0x24bc46a837f0abe 0x1d4269850f11fe)))))) (q (q (q (q (q (w 0x374c3dc80d5018a 0x1bbc68388628a1f 0x23642c182350246 0x240a287c50f11d6) (w 0x1bbc43787c11d1e 0x204c579452d8252 0x3a3c3e088890f7e 0x14b629689110252)) (q (w 0x2372311c1291dfd 0x37aa296c50f0a5a 0x299a39ec55f06fe 0x40744cd87c11112) (w 0xea42b781290e46 0x1d4497873d128a 0x299e1bf8eb68e7b 0x31415b873d11a9))) (q (q (w 0x1ee406a850f0a5a 0x361e15b850e8e7b 0x144469f81f7213d 0x1c7436484cf0996) (w 0xdfc2af8579144a 0x1cf46c3892f11aa 0x31403a84d301aa 0x23aa296c52d0f72)) (q (w 0x143e287852d2076 0x14b62818e2b10e1 0x1cf61bf81f3178d 0x143a5e3c8891f39) (w 0x18ac296450f81e6 0xe2c8a9452d8a06 0x7441c5887e8c57 0x235c46f88cc9b0f)))) (q (q (q (w 0x157c533894691bf 0x248a46fc8df1b6a 0x2ef44784a678a1e 0x35e44f54bbd94ce) (w 0x35e6383855f109a 0xaec69a913b1ced 0x21bc3ea874d0eba 0x2ef448c4d9d8dde)) (q (w 0x2ef63dc80d5118e 0x1bbc4378c43229d 0x37ae18b89211206 0x21bc3e082df1a79) (w 0x237c6f58bbc9a7b 0x237e3dc80d50a1e 0x225c2b281f51ef5 0x134c01d805d09c2))) (q (q (w 0x48c0e88fbd1b3a 0x218c4bc886f0ef2 0x1134482892f0dde 0x2324493892d176e) (w 0x31403a84d311be 0x1ee406480d901aa 0x2ef664f8a62889b 0x1624778842711e6)) (q (w 0x33ac431838b0aca 0x1c1c36e8f231c02 0x24c446489270dde 0x1d422688df125e) (w 0x11363dc80d50a1e 0x13cc46fc03b1b39 0x11dc8144d9d9f7a 0x169c7df81590076))))) (q (q (q (q (w 0x2d340918fb309e6 0x25642f584d303a6 0x21b43bc89791056 0x256c377886f10c6) (w 0x36726f5c44d0a1e 0x218c4bc886f0ef2 0x17344628b2d0dde 0x235446980c901b2)) (q (w 0x21b44158b6301aa 0x367606a88d50dde 0x218c4bc81232175 0x144452c84970dde) (w 0x3674062859b09a6 0x24843dc844d1bd6 0x3efc01d8f0294b3 0x3ecc79c81590b4e))) (q (q (w 0x48c0e9857109e6 0x21b43bc89791056 0x24b4377886f10c6 0x36403a8a59125e) (w 0x330a52cc44d0f72 0x3efc01d8d9d88a2 0x3ecc79c81590b4e 0x2d3409181d309e6)) (q (w 0x2d8c7794deb89a6 0x37ac3838f230772 0x296422687b901b2 0x218c4bc886f0ef2) (w 0x2d8e377886d1056 0x74c38e8cd311dd 0x4074461855f1b6a 0x37ac3838f230716)))) (q (q (q (w 0x1de44bc882b16c6 0x218c43687d50f82 0x36406a86ef10de 0x2d8e52c844d0f72) (w 0x3bc41aa87cb1cdd 0x159438e891111fe 0x157c6da8d790716 0x23543838f231c02)) (q (w 0x3542878b6312b6 0x1dea5b1ca590f72 0xf3c0ac833d006a 0x3ecc13189050796) (w 0x48c0e981bf0386 0x3bc44798a730766 0x1f543bc878712f2 0x21bc431838b0aca))) (q (q (w 0x1bbc3838f231c02 0x29645b1892f1262 0x3542878075089a 0x6fe3dc80c901b2) (w 0x113621084230b29 0x11343138da710c1 0x36d438e837317c6 0x1c1c7e988c70abe)) (q (w 0x314269852d14ce 0x6fc36b87b901aa 0x14b67e981be86e7 0x14fc1aa88c11209) (w 0x14fe38380751a3a 0x24148b2854f0b99 0x134c80e88170716 0x4162313c2df00ea))))))) (q (q (q (q (q (q (w 0x56427985a70076 0x1efc3bb88131056 0x249c0e985710c4e 0x48c29688f30a7e) (w 0x1d41b989311192 0x36406a850f0bd6 0x6fc36b87b90192 0xd241c441bf91ba)) (q (w 0x143e24f84dc86e7 0x3a63a0876d01d1 0x41120dfc1bf115d 0xe2c8a8452d8942) (w 0x4ec0338a4902ee 0x45c5798aaa8a7f 0x26b418082dd1d8a 0x21bc431875912f2))) (q (q (w 0x2bba313c3170dde 0xb741c58177038a 0x34762832d00ce 0x189a36bc2351552) (w 0x189e4a288cd06be 0x1414463835f0dad 0x3c408080fd0c4e 0x2bca313c1bf018a)) (q (w 0x382443146d7822e 0x7c47f4476d822e 0x256c70487ca8ef7 0x18640e5887f0796) (w 0x35fc08b838b15d2 0x134c11a83331dbe 0x4dc2a147b98dca 0x12a43bd88c68a87)))) (q (q (q (w 0x6fc03a89d910d2 0x1ee40df477b8c4e 0xd7c43486cd0da2 0x1d44ec86270ef6) (w 0x1452313c919037e 0xc023bdcc0b183a 0xb7436585cb1a02 0x2a24199832d1d82)) (q (w 0x14142a986e5046a 0x21bc3ac8101018a 0x7f43bd47b98dde 0x2aa42a987b91222) (w 0x1dee0df86270202 0x1ee628286e51afd 0x1b443dc8ec90019 0x14146b888690952))) (q (q (w 0x399c2c189128f73 0x7f471848c18aca 0x218c37789111552 0x45c46084dd12f2) (w 0x21a46b884970f72 0x6fc2a985050ef6 0x160c5d746278c4e 0xccc19686cf0716)) (q (w 0x404006477b8dca 0x8d43bd47b981e2 0x1bbc43189ad12f2 0x160c11a8d068ef7) (w 0x1bbc431877b022e 0x23743138945128e 0x1dee5c588728c4f 0x230a439c35f1bbd))))) (q (q (q (q (w 0x29667ce89d99602 0x1bbc4318979135a 0x235c439890094cf 0x1bbc437875914ce) (w 0x299e16f8e1a90e7 0xd7c5338815178d 0x29644d18900902b 0x205446a4a67983e)) (q (w 0x3f4439895b11fe 0x3b2488d4815818a 0x21a46b881750952 0x6fc2828627102a) (w 0x2aae43a8912902b 0x23ba574c0890135 0x347f381fd1556 0x189c377886f0f82))) (q (q (w 0x40407888150a0a 0xd544f14aab837e 0x1c241d4871d13c7 0x16f47a58e8b084e) (w 0x256c48888ff03fa 0x154c31380c51556 0x2aae40a81bf0a0a 0x2bce4778f9d1225)) (q (w 0x2d8e4d6897903fa 0x24425c5c50502e5 0x2e2c0fe8b631bf2 0x189c0df88151556) (w 0x4cc58f8df8902b 0x40ec46c4aab8b06 0x189c40a88ed11d6 0x235416f8a06902b)))) (q (q (q (w 0x31407e887311fe 0x134c0a54873822e 0x141443988690952 0x118c2134a07837e) (w 0x299a5e3c43b1717 0x13742b285b503e2 0x218c3e08979135a 0x1372533c6ef10de)) (q (w 0x30ac3df85831026 0x2f1c533895b11fe 0x281c02a80530c2e 0x1b0c24b86cd094e) (w 0x189c43988691ae2 0x45c0df85050aa6 0x14545794053902a 0x26b44ce830106aa))) (q (q (w 0x21bc431875912f2 0xea44f148738dde 0x256c48888ff0a2a 0x3140ae88c110e6) (w 0x21ce08b85050aa6 0x256c47f83a91335 0x13744bc88630dde 0x21cc43484971182)) (q (w 0x14142a9862700a6 0x14e40a8117037e 0x125462a82c707c5 0x396460e808102be) (w 0x301438e8fb910d2 0x3a2c2138709094e 0x236c53c85bd1e96 0x23b447588d91556)))))) (q (q (q (q (q (w 0x154c282881500a6 0x14e31381bf09a6 0x25144a382b711ed 0x14e313805311c6) (w 0x16f47a587f12319 0x2dba15bc5050aa6 0x189e1aa871d0dfe 0xadc5f0894902c5)) (q (w 0x1b942a9862d046a 0x14c0df84d3102b 0x7c452c8b6290e7 0x26b44bc8901056e) (w 0x23046a98b629183 0x1bbc439886f10c6 0x21ce0df8053056e 0x25ec4d1881511fd))) (q (q (w 0xe741af83cb0f96 0x21cc4ad891111aa 0x7c40fe81c509a6 0x21ce0df8053056e) (w 0x25e44d686d70169 0x1b5e26986ef10c6 0x35cc31682d702c5 0x6fc26986d71212)) (q (w 0x33406f874c82c7 0x58c43a88f68daf 0x2514377886f0f82 0x58e0298873128e) (w 0x134c555881511b1 0x23ac15b8a79037e 0x14c0b188ed11c6 0xffc7604053837e)))) (q (q (q (w 0x14c2838b2882c7 0x1d448a4053837e 0x21d6036800c902b 0x3222460c0531029) (w 0x3d2c21346d78dae 0xd7c5f38bb71293 0xa8c60e49e386aa 0x360a503c3e307ca)) (q (w 0x12e252ccc1d07aa 0x37c7b744b98dc2 0x218253ccab914cf 0xecc22691650a9a) (w 0x2bce38386e121c2 0x2ca62a684a70991 0xc0459d83551429 0x25e4279899d0be2))) (q (q (w 0x1dcc3b88a5f12f6 0x48c2b8916708b6 0x254445d80d509a6 0x243c6da88d30e46) (w 0x12de40484b68be3 0x377a50ac2590fd1 0x2423d8c1550f62 0x81439d846f1b4a)) (q (w 0x307417f8675055e 0x88c1c583dd06aa 0x218c3e08ed71346 0xb5c09982df10de) (w 0xf72048d13303f2 0x230a5b7c9f91e86 0xb5c5b74bc788b6 0x1c5c756859497c3))))) (q (q (q (q (w 0x34fa2cac73b0a9a 0x27244d284c91bc2 0x3d2433a86c30b2a 0x44cc5b783d5183a) (w 0x240c2cd84d305ae 0x77c06a8a6496df 0x447a602c2df0252 0x1dcc3b88a5f12f2)) (q (w 0x48c605c0d502aa 0x1a9c3238a009857 0x1efa669c62d160e 0x3406099901d206a) (w 0x34762cd84d30a21 0x1bc443787590121 0x15944e4812f11e2 0x134c33a873b0b2a))) (q (q (w 0x28344b38c1d0b36 0x44cc0b2901506da 0x24668e891f06fa 0x2460488be1123d) (w 0xe2c47e8f992049 0x15344c9916515e6 0x1b7425b85cd1012 0x2462cd84d30122)) (q (w 0x205a0b2c1331785 0x165616f813315ea 0x43da4c9ca6d17c1 0x3e241b5810f0d7e) (w 0x3bba1b5c3791482 0x21bc43187c112f2 0x25ec8544af58de2 0x1fce02787f29787)))) (q (q (q (w 0x2f8612d825d077d 0x34761be89671e91 0x17141c483470da5 0x153425389c9109a) (w 0xd1e3838f2322ca 0x354e32782710d55 0x35e6477835f1185 0x19d438e89eb068d)) (q (w 0x1c1c8b28b430a9a 0x27ae2308d52868f 0x2a617380a91c8d 0x109a173c25b1621) (w 0x2dc17a4b118ca2 0x34026a9c6d3099e 0x1b1c5e84d838752 0x369e2af8e0a9b4b))) (q (q (w 0x191c6de84c30bc1 0x36f62838e988987 0x35b420c87091bf5 0x218422284d08833) (w 0xada268c707134a 0x1b242644deb83fa 0x307468d8abe9bf3 0x29cc1a34dff86da)) (q (w 0x27ac55b4e098dc2 0x27ae33986e11ad2 0x3a1c35582b1078d 0x162470043c78ce6) (w 0x160c1d48af49c33 0x7148184af58266 0xde46288cc49c37 0x2f22628ca410d92)))))))) (q (q (q (q (q (q (w 0x2a847844bc9983a 0x21bc3e08129203a 0x2d2420c4aa18de2 0x458c7528260998b) (w 0x191c363870b020a 0x3a9460e4e2b8c66 0xd5481b4e3185ae 0x391e6d3871d11ae)) (q (w 0x43120d5c3b50355 0x22ac22d88c32202 0xed62a98deb0782 0x29c45c689e712c5) (w 0xb5c62790eb045a 0x30cc6e449e784b6 0x1fc4619899e9c97 0x4bc3838adc9d4b))) (q (q (w 0x297c43286f11246 0x403c75280c51bbe 0x1fc40f88e4b06aa 0x22bc2a98505056e) (w 0x129c1a48e8495bb 0x270442684270712 0x23b415b81f11a62 0x22a656e85531152)) (q (w 0x16ca56ecd31084d 0x2b7421385990916 0x2b762a985050fe2 0x29cc213858918c5) (w 0x22ac698884d0dc2 0x22a456e8553117e 0x1f0483e48a989a6 0x1bc433a886f0e76)))) (q (q (q (w 0x38041a4812f04c2 0x109c25385891d0a 0x34c44e0884d11ba 0x1d3256ec5530e0e) (w 0x380606480d92082 0xd241c48c9f11e1 0x21344e084a71d0a 0x248c69884270aa6)) (q (w 0x2407b8f968713 0x109c2538e850312 0x43c12f8c911a62 0x392e49185531f12) (w 0x69c20b8f29099d 0x3bcc1548e1d08e6 0x1b0c36e873b20fe 0x33ac339884d0b1e))) (q (q (w 0x10842a987071382 0x38043d04ceb890e 0x3c240ac8393071a 0xb7c094901d22de) (w 0x21bc3ac87790f82 0x3806378886312f2 0x33ae2698ceb1245 0x270c08190731ae1)) (q (w 0x105a752c5530a0a 0x80415484730fe6 0x10842c7873b20fe 0x43c33b8487084a) (w 0x1ab431689231f12 0x134c08782c50cee 0x32447528f89090e 0x105e210855319d6))))) (q (q (q (q (w 0x58e2a98de102c5 0x16f233bce2b0831 0x134239dc50503fa 0x1fce2a985050206) (w 0x154c28290e31ccd 0xdca675cec30ca2 0x129c74289c31cb2 0xdce28285531382)) (q (w 0x2ba6006806315d1 0x6aa715c5051e99 0x270c70e41ab8cfe 0x7c42318e87131e) (w 0x163c2828f4b0b66 0x1cec6758df69d0b 0x2a6a39dc7070aa6 0x3544634a9b8c72))) (q (q (w 0x1d6446e8ddf19d7 0x3ab66da86f110de 0x154c4e689c106aa 0x234c22d88e89d6f) (w 0x27344268a9a9d9f 0x27041b68a0d183a 0x2f1c54dc5530b9a 0x23644578eb71b6a)) (q (w 0x154c4e68eb71536 0x17340734a9b915e 0x3ab254dc5531536 0x2f1e87088f1139a) (w 0x22bc5e385cd0ce1 0x1cec54d8b110b12 0x154c76189c106aa 0x21dc06a88d68e77)))) (q (q (q (w 0x43ba5e3c35506fe 0x386e4768f1f1c36 0x240426f916711ad 0x864365830c9d5b) (w 0x307275bc3791482 0x3b5e2a989c10356 0x28ac06a81f711ad 0xb6c1234a2b9542)) (q (w 0x403c11090dd046e 0x59c361800d03f6 0x16f407e810101e2 0x270428284d1188e) (w 0x154c3838df7109a 0x3f40ae8e1d148e 0x1fcc5e284d10b7a 0x37dc42689c10a0a))) (q (q (w 0x318a0b3c5530e0e 0x133c36184971e32 0x40746ef838b018a 0x21bc3ac87c10252) (w 0x133a16dc86312f2 0x2cc0864aa18d86 0x2c3c32b8dc8978b 0x154c43086cb06f2)) (q (w 0x3b76231860c9db7 0x1bf251ac5071469 0x3a8c6624ee18a0e 0x3b9636481629d47) (w 0x3b92776c6c91d81 0x3bbe2a98df71d16 0x38b237ac6bf0de9 0x38b628185531c9e)))))) (q (q (q (q (q (w 0x30963848c251651 0x372438e85d91dd9 0x3a247604e4f8aa6 0x3a262a98dfb1622) (w 0x154c38e8e4f0de9 0x3bdc52846f58a06 0x403c6ca4e4f872a 0x270442681a71c3a)) (q (w 0x3e240874ec18aa6 0x10ce21983f09ddb 0x35ca77bc6591ad1 0x7e44524efb83f2) (w 0x3ce40e688a6914b 0x14f42d44efd8b46 0x120c02f874e9e07 0x56c067817d083e))) (q (q (w 0x169c7df876f01aa 0x264c48140cf8ade 0x20c4552417d85ee 0x120e1d481331336) (w 0x2362418c3e705b5 0x212c204499b9c12 0x2b1c2fb829108b2 0x25a43978b2f063a)) (q (w 0x15bc77f8397026a 0x2f0c37088f8826b 0x10261e084d3068e 0x24222cc1cd1a6d) (w 0x2a82048c6890dd2 0x4a4478484b818a 0x34de7ce88fc9543 0x3d1a704c1cd11ad)))) (q (q (q (w 0x440445390eb058e 0xdfc0e681d31c22 0x16b277fcc1d06fa 0x3b7a786cb850d66) (w 0x37e438e4f19847a 0x16b426b89ee9bf3 0x20ec4bc865b1926 0x1b2422344d7935a)) (q (w 0x7bc7b581b31c26 0x111e1bf855f01fa 0xf441e582b92239 0x3ca623d8f028b5b) (w 0x1512798cfb31f95 0x100c4d84f359f92 0x25e44494f3f8cba 0x21b44158863135a))) (q (q (w 0x3d062b786ef1127 0x136c26e80452051 0x159c29a85a29e87 0x383e24b8e0e9e8f) (w 0xba435f8c1917f5 0x30660488b6e97f7 0x30627a4c3c112aa 0x3d364918c198782)) (q (w 0x120c7a689931245 0x7148998e089ea7 0x21e442591649ed7 0x21841aa8423088a) (w 0x21344b389a51382 0x592425c4d30e0e 0x235c4aa853514f2 0x21bc3ac884b129e))))) (q (q (q (q (w 0x3efc43189790a5a 0x111c7b585a30a62 0x21b4415859b1ea6 0x40a253cc2df0de6) (w 0x59446b84510a6a 0x342453c884b0bd6 0x25e443787c105be 0x168c2988fbf10c6)) (q (w 0x20ac2238f6b0b4e 0x166c7a986f310da 0x11fc0fc888e9097 0x212c47688e92266) (w 0x21b44158f6b0b4e 0x2ecc7a984470de6 0x65c43c484b8b36 0x14d463441978332))) (q (q (w 0x212a0ccc5a70b46 0x37c4e2484b8906 0x3224104830705fe 0x1fb43d28a2d0fae) (w 0x326448d8cc90ede 0x3efc2988bc90506 0x1d6403a88930b46 0x20ac432896b10de)) (q (w 0x26b434483c110da 0x3a2447c6f310c6 0x29c00c8045039a 0x2a9418082ff09b6) (w 0xd541c58b2f12d2 0x223c0e283e507c6 0x1d640a680751e9a 0x218c4d6897910de)))) (w 0x2ecc46e82d70de6 0x88f8b36 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,25389360799403214108672004),(15,96768164470917),(20,96768164536453),(40,13825794191),(41,9371986438068443545687),(43,126457663250599),(57,5760432131980570209328891848458257),(58,712789),(62,544759511306622050728527675525),(66,66527433515093),(72,5172611201622196407729338498867253),(75,57180443811892),(84,3468280650071422443539),(88,130869245464505973024653331),(90,1085494518152093846),(103,479164098180677176164206359967410860302361),(105,1823973793681547270),(112,28412966809682178847457300),(115,1080990369707925609),(116,25388475337673277540712452),(117,13208337187768711176199),(121,2040039),(122,959353042293014660),(130,127558718603437),(135,120958427185324),(136,954862087519273109),(138,70126220757639104863936599),(151,126459139006569),(154,7748727313278246299640854676512823),(163,117659959230615),(164,954848893111279751),(168,84627943612266493228793864),(176,8560320698774942154901),(177,8412728726289265606860),(178,4464580491881843572791),(179,77077876464532414866653337),(180,1148537214944583833),(181,9113736533434378395812),(184,65287897906426778783719557),(189,74357830281905344559308966),(190,140203907260480),(194,9224371956933029240979),(199,544759510679549845812714504325),(201,762659319474213650280048918532),(202,125906699346101),(203,36573843384974869593858077),(204,123323420617480157859676189),(205,762601591975086493424551100422),(206,8302021240249378193558),(207,8560329707621518287023),(208,102265387180181),(213,1148541613930717359),(215,1842034374364053553),(216,995401077208121372),(218,9371770247692332228734),(220,628947897750361596845895303334),(223,127005673848919),(245,11806425167262682431505),(262,1918659562391570792452),(297,122113314269304000203890720),(298,762601289743627086167898472454),(300,220455974060076),(310,12148129940),(313,127005875413142),(314,99517749108884),(329,1396146124410445839),(331,1085495065290506376),(332,128452426897000134244352014),(333,1035927981732978822),(342,131957436235919),(347,1085491219549913241),(360,106115355779217),(365,62645041860571091503527337274722656281),(371,105565935550637),(388,4685968444562810036279),(396,1720444884026376243),(406,104465886920854),(410,1107989974220185750),(417,4464621008333423632416),(419,5172623588276550102215660234326196),(424,100067639189659),(435,2250764014361342476316),(436,125907034923189),(437,72846304018444244215046310),(439,10268852361),(441,77077323021671208454553753),(443,841828244254526122352854663188),(448,551308615369082809278711963235729008697364),(452,596755108872147437881159303222),(474,328069590569829464748995874353241215385653),(482,7464545770658546917533647077089313),(483,42374031010728940965400165061203763229),(486,788221205261983880),(489,1085494517078352022),(501,67299104123263996139504997664673071129),(516,4605451011558451353031601627803607801807953985),(519,74357498236005668105797767),(523,596756016009265540066603679831),(524,1085493419043365070),(526,6896266878942124191754822730432516),(527,224306412503116),(535,111225344864159681483481136),(537,1459226208289464324),(540,126941195970631135958433804),(547,8855464093206566903961),(550,123160269340877),(556,544988887534764061),(557,4464580488031270838297),(558,7646782891502576213219246019616793),(568,596757225156500133924123877548),(577,69825297309751),(580,123709085573136),(588,118761551274131),(593,15052948535398095282194),(600,1062190940680720776838831611925),(603,140203907670209),(604,140201625657527),(609,75264524646615216929054933),(616,77077876464529666289082516),(619,8377088290750082539626955390304343),(623,123708011634845),(628,14966907031),(630,999917878962077846),(633,1540284404713701401),(647,1540282755714834454),(650,120959232606368),(657,126035018123768025208995866),(660,1121495269704892468),(662,1540282755446136851),(671,37388918835057448458446483941552037916),(673,127005875183763),(693,1585320401255964704),(700,129756667846813),(701,9076653868811560304772),(704,8855428046815147303060),(714,3468379737512246435893),(726,122113314206227216806109216),(736,224307217989731),(741,9372026980363983642807),(742,140203236491457),(746,72846266985336257513308188),(747,572004987136565301),(755,1031448573777649828),(758,1148553161084772573),(759,140203236245679),(760,347127895764712397449094745175423577489461),(769,131407277514886),(770,8117540287062857785477),(771,544988887064780855),(772,619042261483807790925434208406),(776,132506520559769),(778,1026939476591943827),(785,945889557857517472536567668761),(787,14094303334056946311229),(789,7047507483014055075872),(791,933476915841682148304714448951),(792,136905708413157),(801,4132561606655657517102),(821,1013398437112578076),(824,131956831363177),(827,1130536012990873813),(835,76775681939149551442460846),(838,314473343563590142557753122836),(840,140203102052543),(847,1148550412037333175),(848,123707206115481),(849,140203907358903),(862,1878068121400131634),(875,2250741493063529701382),(890,1121522216397873340),(893,136905708314840),(898,8264807932748754239540),(903,140204578291884),(904,9076816018191502762162),(920,1080995317645164721),(925,5172628539734512677813802104725591),(926,106115154288785),(928,213856219611140),(929,314470926228473254314601037868),(930,216055242866692),(931,218254266122244),(932,63477857651019558896096098025445244964),(933,124826276857169123925016614),(934,222652312633348),(935,224851335888900),(936,108203546882508916916019270),(937,72846488539946318780932272),(938,2629753),(939,25692699239112873404039188),(940,3547445),(941,1265541735216627734),(942,81073589989720068),(944,3252489),(945,3350793),(946,3350799),(947,3547409),(948,213858904293420),(949,216057927548972),(950,113949781718690854937288791),(951,12987079838376621506589),(954,3449113),(955,3514649),(956,3547417),(957,9372026958920956649616),(958,3318043),(959,3350811),(960,3547421),(961,1144037465621504206),(962,2547999),(963,3547423),(965,3219749),(966,3252517),(969,3252519),(971,3350823),(972,213861052039244),(973,216060075294796),(974,217707194990636),(975,1085493417231220913),(976,222105241501740),(977,224854020571180),(978,222657145061452),(981,277313379838514083846355468292),(984,18135916674775919785852948),(986,9408965512754013913281),(987,117110136283270),(988,117108257235078),(989,314473646016451012195346997273),(992,3547447),(993,27204004159657838140555282),(994,2361457992901016780828),(996,1040435979809554582),(1002,3547457),(1003,3252549),(1005,3252551),(1006,3318085),(1007,3099395315889445421062),(1009,3318087),(1010,3318097),(1011,4464580457792821952520),(1012,1801509128435875898),(1013,6715317487940734992405),(1014,217709342736460),(1015,3318109),(1016,132505849757909),(1017,77077876464532414866563225),(1018,1387163114612752404),(1019,131404324577447),(1020,4464580475937112850464),(1022,4686017987456105054240),(1023,762589200042650530362150666244),(1024,127006546518197),(1025,12544222866021097381908),(1026,762641190346958535041931976724),(1027,3514709),(1028,140203236270269),(1029,34155954870289456265691158),(1030,1044961021859954869),(1031,3449175),(1032,111225344864159682556985361),(1033,3514711),(1034,1736791),(1035,1396163717603188786),(1037,106115691372725),(1038,8560329705973257527462),(1039,1544804499364495422),(1040,1044962122311188663),(1044,279807698323500492044639010848),(1045,3514721),(1046,106115624304815),(1048,62645041860571087482056064412747735065),(1050,9224412492627606724791),(1051,544994935452770340),(1052,257522057164172478927826354196),(1053,3383655),(1054,3449191),(1055,3481959),(1058,11437661439067005837365),(1061,37887318511006781224896341191089119287),(1062,17114562733),(1066,34156213174254881670037540),(1067,3481969),(1068,140202833862860),(1070,13577312604388730724400),(1071,96725429056282854917668884),(1072,1126031863540580556),(1075,3449209),(1076,1013428677710069908),(1080,8855464099805180633236),(1081,5152346127410777913242639049351221),(1082,84122438541446),(1083,4464580473187864035348),(1084,4464580473187998277652),(1085,1148518522240204950),(1086,3137905),(1087,4464580475937247166496),(1093,140203907670199),(1095,40047618289831016303700929920094683223),(1097,113945944408574368682729504),(1106,9371815272693489451024),(1108,328070089273734134426196368045598357250072),(1120,1144041311025496151),(1135,2454451357951562230837368345141252),(1188,8302025744948584349856),(1198,1441187618913443869),(1199,12618036870511105556559),(1200,9076653868810755031091),(1201,72844422252376046773010564),(1202,9408884439714182414508),(1203,140200686117036),(1204,1720444882952806462),(1205,3416421),(1206,122113314206227216940310560),(1207,1121500773102297238),(1208,16577822940),(1209,11363577188362316300313),(1210,11363577188362450542617),(1211,9408812373322977894598),(1212,3383639),(1213,3383607),(1214,18740379584583234373206036),(1215,382841706145816601),(1216,1747451633954234372),(1217,10201260055),(1218,1071984270166614182),(1219,11806425149670294937632),(1220,14093884496544566927422),(1221,72544293892951421138469045),(1222,572023677492101152),(1223,140203706269907),(1224,36573843258872980180303901),(1225,140203907358772),(1226,38387564029689350561570836),(1227,1396183508611162134),(1228,115463853326531619990200342),(1229,42374030981020496491758532645964136500),(1230,1540282755446104086),(1231,1062970472835752084),(1232,1396149973036736534),(1233,1396163717401862197),(1234,17114693852),(1235,9408852906269715611798),(1236,7822243731756700311687),(1237,99516071190662),(1238,3383679),(1239,66498779238544706290983045),(1240,13208364209916567396422),(1241,136903761535060),(1242,119307280253012),(1243,119305065365528),(1244,7969957318476893986949),(1245,14093884491596093382721),(1246,25703686248),(1247,3137657),(1248,17114562748),(1249,8302025742199402438809),(1251,38385793119740276307787796),(1252,140203907653852),(1253,8117432152837407408192),(1254,140202498072757),(1255,8117382627536096722968),(1256,29319587432472643843104788),(1257,38387896273767753061204000),(1258,314473646385412920766806753312),(1259,100617327526020),(1260,55011880748640302321287221),(1261,1044941228905644168),(1262,1855536379099480096),(1263,119307280056406),(1264,272378244514564324466885181462),(1265,557138912105304182961383907381),(1266,3416405),(1267,596755108908982374285620666520),(1268,2891897),(1269,1148550410023706807),(1270,1589840494832894014),(1271,115465033918161135642271766),(1272,8892344074404938121361),(1273,2531449),(1274,11363577188362718978073),(1275,10331045976616584028180),(1276,17114693820),(1277,14093884496543291547703),(1278,314465182133603519358027694100),(1279,544971293200875552),(1280,8744801651408284024998),(1281,38386973832963681350451225),(1282,38387453479834795660148768),(1283,106114684608672),(1284,1121523865329606837),(1285,135802303979668),(1286,12953534641),(1287,7822288786995836600404),(1288,544965795038658580),(1289,132504104698016),(1290,4649133498810889519148),(1291,1387138925356941332),(1292,136905774579798),(1293,117108257234996),(1294,84122639433780),(1295,1044962118955237511),(1296,136904768684215),(1297,9150274193224595308596),(1298,132506520879292),(1299,15839232179),(1300,9371635122109512581172),(1301,190085919751728929927449983195987933915761097417596953),(1302,3320765255823988736044),(1303,16711876823),(1304,14496497750),(1305,118209782366343),(1306,136903493345433),(1307,12147990675),(1308,117110606307475),(1309,38385793119740276106379296),(1310,132504104714428),(1311,1697890048424574996),(1312,137453719003317),(1313,3088693),(1314,990910129817165977),(1315,1148522370866495638),(1316,104465886814343),(1317,140199880458294),(1318,140200686035092),(1319,1107989974219931795),(1320,1261055728781828116),(1321,137453718904989),(1322,120958896971950),(1323,14093884491596093440062),(1324,7121294493397579645063),(1325,103366375415956),(1326,105015844151461),(1327,3416373),(1328,132505916776636),(1329,132504910004381),(1330,18135842874288826065534996),(1331,11363649242107862032389),(1332,119307280253014),(1333,108203030288100962167349295),(1334,12953559092),(1335,100617461932180),(1336,104465886994582),(1337,140200551833772),(1338,66498779274588898083504276),(1339,17114800360),(1341,1085495066498465928),(1342,7969817686545802666135),(1343,4686017987456105152544),(1344,4464580475937112907805),(1345,4464580475937247068192),(1346,1148539963656544435),(1347,1720444882952871998),(1348,116010759012502),(1349,999920078253867162),(1350,1013431976446263501),(1351,1148518522441482390),(1352,14832746653),(1353,1531270607113969684),(1354,17114800344),(1355,137454054449309),(1356,609136625549358419929361334407),(1357,42374172997506034993768760782294556759),(1358,1387176308752285716),(1359,105015844151468),(1360,100061396803607),(1361,1085497268139327661),(1363,968374537145335958),(1364,100615582834820),(1365,572023678968537143),(1366,106114684526745),(1367,215421214167891416914290016281),(1368,7969714102104837128325),(1369,572007186294120473),(1370,1441221706257014832),(1371,140204243271902),(1372,31133160660864922755940356),(1373,2140029502323630850052),(1374,12685058222),(1375,8892393607403165581487),(1376,1387141674270367780),(1377,3689754181594427990020),(1378,100617461989524),(1379,12618144956902162448454),(1380,1585336894332993568),(1381,11806488200064608370720),(1382,1044961022799618212),(1383,99517748903997),(1384,886458763938104537795170590758),(1385,1396149973036736550),(1386,12685000861),(1387,16712007863),(1388,38387896215219308503482400),(1389,9408947493407299444926),(1390,347128061877676780356473368303603527639065),(1391,100617327853740),(1392,100617461932165),(1393,11437553318590417379366),(1394,1108009767845642418),(1395,12544222866021097578525),(1396,435807790236709231395010084996),(1397,3763342978061292347396),(1398,140202498072733),(1399,19647332235247982129446932),(1400,1085498367650955437),(1401,631421963997445039539162194103),(1402,572023680109568055),(1403,34156213156237184156049425),(1404,810733700538114069),(1405,137453651853469),(1406,106115489980583),(1407,9076816018191838306482),(1408,572023677492043805),(1409,1531305793096949828),(1410,103366375415972),(1411,127006076666023),(1412,127008962519221),(1413,995362044612689952),(1414,15503515702),(1415,103366241173677),(1416,130307497607374),(1417,85772108210197),(1418,435612610616322763330503279049835930656788),(1419,11363577184513824161817),(1420,4685855830930679398425),(1421,136904768676053),(1422,515045322516465967765447049350),(1423,15237582613718174720022),(1424,4685909890619016650777),(1425,79172421296209),(1426,66497856775238581711151237),(1427,1265547233580154912),(1428,120411020501188),(1429,12986944728738130296861),(1430,864776896871931929),(1431,1720444882952634419),(1432,75566719190002582183968928),(1433,12986944728738600034329),(1434,107598235323386768985759749),(1435,129757607592124),(1436,227806659927586938473215590408),(1437,1396146124410372121),(1438,1445673074249875476),(1439,1261089811427696662),(1440,1396163717603188774),(1441,140204243271870),(1442,140204243017918),(1443,121510330745036),(1444,14832804046),(1445,106389641590200916993515552),(1446,139652338819167),(1447,8560320698775009263749),(1448,10330415389651463372805),(1449,968391031027835033),(1450,1585320400987488321),(1451,8449599696438547349637),(1452,9224480046622218576019),(1453,1121531562716471449),(1454,136904768675993),(1455,1387141674538803220),(1456,1396151622304178214),(1457,1022615247541124212841704513600),(1458,999917329071923353),(1459,1044962122512638085),(1460,1585336894333091872),(1461,136904768757913),(1462,19647258394216945212899348),(1463,77077913303970761902055488),(1464,13134568226422339821604),(1465,1085498367650930864),(1466,13208364209916567248966),(1467,124825649627337670324174870),(1468,85768417288277),(1469,1121522215793688757),(1470,7822122132367738052740),(1471,1148524020469334161),(1472,16711950551),(1473,12148154541),(1474,14093884496544566927454),(1475,3137895),(1476,16711950549),(1477,131406270963916),(1478,117657945956485),(1479,77077544414117043620905126),(1480,74357239914028594649227462),(1481,972895730301067411),(1482,968374535333134468),(1483,1148541614467588279),(1484,74357239909522245437104278),(1485,869291496783978649),(1486,1107994922022486151),(1487,1144046262788087982),(1488,38387490413869084560539692),(1489,108211478896886720403791879),(1490,8781695141208258961583),(1491,972869339471618183),(1492,869295345208918173),(1493,99516809453721),(1494,8892344072205848141984),(1495,63477573991950504935607605853692813374),(1496,125908846755997),(1497,1008923427472842905),(1498,869299193432563872),(1499,123709889871900),(1500,846776247694598291),(1501,1067459227176771744),(1502,1148550409889439901),(1503,1085473625350578329),(1504,8458012418423302845925057982775302),(1505,1860039978256965687),(1506,6641530511650326749316),(1507,5152209941309082545759249274126361),(1508,132505916678318),(1509,1148544911525994674),(1510,609134509597110200597730304150),(1511,1000348642757232654570198564870),(1512,137455128584380),(1513,8855473099851636269140),(1514,106115020095636),(1515,9187437930889862357145),(1516,8560320698771720708229),(1517,1842018978516606982),(1518,124807187701924),(1519,124806717800596),(1520,139650796011693),(1521,9408947485158881575094),(1522,9408965512751396298927),(1523,1013428677173018784),(1524,1067447680156934276),(1525,1040432131183132807),(1526,1144019871287713966),(1527,1031423832416747653),(1528,1148555360443285615),(1529,1108016912255041711),(1530,140200014921903),(1531,1107986125795221654),(1532,8892402627797768069296),(1533,9261121309548857360519),(1534,13208364209916567396390),(1535,1040435979809628310),(1536,76775866208404963610247316),(1537,23958855784),(1538,29319661129369800717606937),(1539,7748766888976957276835357435682910),(1540,111225861422538290866479152),(1541,232759023736076107085114449942),(1542,1148518522441531542),(1543,13208413748962578186278),(1544,120958896939173),(1545,140200417616053),(1546,1085498367650799789),(1547,7121298999746992775313),(1548,631422265675357958261644648501),(1549,314470019275912684102266372134),(1550,12953559214),(1551,139650191073343),(1552,9076870068535266418886),(1553,7969952822021810364549),(1554,8597214183624296562901),(1555,9408947495606255337644),(1556,1130533264211607716),(1557,28412966764657727915663385),(1558,36574175475913290428973073),(1559,117110136520837),(1560,100617461858437),(1561,132507057733838),(1562,9372026978707803414633),(1563,8855464076159304409142),(1564,125352446664809),(1565,6247232241460019234598365744496646),(1566,100616522317956),(1567,950360136756641924),(1568,8892344075504718643407),(1569,12214345791),(1570,619042563936650647814188736722),(1571,77077876464532415068152018),(1572,9076622340864584360083),(1573,1148524019664150688),(1574,12953510048),(1575,123708011634833),(1576,881479806750451829976872058981),(1577,1396214294936739865),(1578,7047444454062500708488),(1579,103366241173637),(1580,3136320334185749331972),(1581,1080994217999442085),(1582,1112521064658206901),(1583,15384967400829514850324),(1584,16711868629),(1585,140204243140798),(1586,1787959290313760772),(1587,1720444883154198590),(1588,1837530776884428881),(1589,111225344864159682825683021),(1590,9261373529272213880982),(1591,14094708658023879335961),(1592,4685909893919564873760),(1593,1819489987679600669),(1594,1396149973036507155),(1595,1720497661725851710),(1596,12987079838376621940768),(1597,140202632470718),(1598,1261054627055607827),(1599,1080994217999442092),(1600,314466089898014508338383159316),(1601,1148540514956067020),(1602,13909236883231651323929),(1603,29319587351400703724855321),(1604,1819487788119474205),(1605,1720444884026662967),(1606,17114439868),(1607,8117540287063797440645),(1608,14295670941),(1609,13208440776058035019846),(1610,14094708658021262041135),(1611,12987016787981436035104),(1612,210015244501051),(1613,1396149973036711961),(1614,13023973324872827199510),(1615,1148550408815698077),(1616,9408965508355497582782),(1617,118209782145156),(1618,1720444884831576111),(1619,1720444882952527919),(1620,13208337187766832357414),(1621,1396146124343336982),(1622,13208337187768912715823),(1623,14093884489946423287870),(1624,886471457437845056170932953120),(1625,106115154485396),(1626,544953148775759880),(1627,4464580457792821968904),(1628,13134568226422474448964),(1629,972865490711134353),(1630,140203571814581),(1631,106115154485412),(1632,13134550210374026240036),(1633,230284051016056423103342886916),(1634,132506520821966),(1635,990898033041637524),(1636,84120156241948),(1637,881516070503235683983752314957),(1638,125358352932996),(1639,13208337187768912502791),(1640,990910129817288852),(1641,72846562322394274107621548),(1642,8892393620597372477615),(1643,115465402853049207104331808),(1644,108312969494662),(1645,74357461157846294518423702),(1646,968378385771700374),(1647,115465402853036562720612384),(1648,14094442976435948740702),(1649,972895727079120967),(1650,9408659232236297961500),(1651,1441187618108071968),(1652,1720444884026376251),(1653,85765463941141),(1654,140203907260589),(1655,179776191578188),(1656,8892375605650314944687),(1657,8191327264458147291268),(1658,1148550411030290613),(1659,45639348046437997980360724),(1660,15827729787694776238094),(1661,959372835784401053),(1662,1860056473280430142),(1663,7261652348774667755357265938145318),(1664,3210012722242485723161),(1665,8412688192243149996164),(1666,106115154485421),(1667,1022608294668062850242652594198),(1669,137455128248493),(1670,1126032410477502638),(1671,2941239),(1672,1616826354777866278),(1673,1824027674583752780),(1674,1783495277937418316),(1675,1121517267924459668),(1676,1585388571379613728),(1677,132504104681649),(1678,1148553161084510397),(1679,138000857333908),(1680,123323420617480157725933600),(1681,19647332235249081641074710),(1682,107598382910851810973065293),(1683,1148549861677170860),(1684,29319919527918515347783700),(1685,77078245480486929828659406),(1686,9408920467961177366734),(1687,8523395679932774531204),(1688,140203907522765),(1689,140204444549336),(1690,175926222905361),(1691,115465034427107478168535127),(1692,7261894951168312449307894763348000),(1693,15385134050510751096882),(1694,1697892797338001433),(1695,130307430326404),(1696,1468220762757849127),(1697,10551960984264655446030),(1698,11437445232199360462895),(1699,51509674068472335329081600336944316420),(1700,99517748903973),(1701,7674638256168252850309),(1702,1585320400517718048),(1703,1107989974220161199),(1704,1148538315999994054),(1705,41543364900656515875497789603230171316),(1706,23690420328),(1707,4464580493531580956704),(1708,131407076188294),(1709,16711868569),(1710,3088737),(1711,12986944728738130567197),(1712,100616454529047),(1713,846776247694631065),(1714,1085497268072390820),(1715,9371648634557662142485),(1716,140203705950380),(1717,1126023616867565729),(1718,137455128584412),(1719,9372053975570247237780),(1720,1013428677709955220),(1721,132504104657056),(1722,15680241429891131244592),(1723,609136020865042665328319053961),(1724,7084369465202650300469),(1725,62870636553997930703454343),(1726,29319919527919614859411478),(1727,74356907723996135383269511),(1728,1540298698834763798),(1729,4685864838129934114841),(1730,7969808679346279424133),(1731,7047201228890927759385),(1732,7969961822626344386713),(1733,126458804101254),(1734,609136020532996765652402487430),(1735,9187514495383337353363),(1736,14093884491596093464641),(1737,36573843403010710727557149),(1738,9408947495057036394670),(1739,4464580493531446640672),(1740,972865490711117959),(1741,37178048044889095121666070),(1742,1886486946830228789941339699593220),(1743,62870636653085369849487496),(1744,1126025815689494701),(1745,8892375604550803300525),(1746,132506520936636),(1747,137453249241245),(1748,27649843304),(1749,19647295310230786880356356),(1750,9076770979996407218326),(1751,1121500773102297223),(1752,1148553161084510389),(1753,140202028269725),(1754,140202028310685),(1755,13577600837514064396392),(1756,38387564236874176417710124),(1757,1148524020603781293),(1758,136905372639385),(1759,14130714927699797540944),(1760,140204444467390),(1761,7121280978200852373639),(1762,16845906097),(1763,75868618608025309768155284),(1764,129757473317052),(1765,7969961830873688367239),(1766,13134590746619634556964),(1767,29319919527921814218211350),(1768,137454323081373),(1769,1116998269227687961),(1770,1148555358899912892),(1771,27203708975707367282163756),(1772,3088695),(1773,554009278781251606),(1774,9224480049372071608498),(1775,1387141674270367764),(1776,990910679573217413),(1777,972865490979594373),(1778,4464580470437675474964),(1779,10330415389651731947542),(1780,10330613566177009647636),(1781,1085491219550183577),(1782,12544222866020157857817),(1783,103670074941846170930438166),(1784,8892344075504718160017),(1785,1148550411030347951),(1786,1585336895406874641),(1787,1126031863540580561),(1788,990910679573102780),(1789,1031444175731146949),(1790,36573843402994766265679897),(1791,8892393607403165720765),(1792,2454429084098610451897224452636697),(1793,11363577188362316300317),(1794,2302073),(1795,8523368657784919343254),(1796,1144000075715584033),(1797,137453719003293),(1798,132504104444057),(1799,8449599694784917708883),(1800,85771571437601),(1801,1126029663510429853),(1802,1540282755446358071),(1803,3689641583355258773508),(1804,9408965510005369086171),(1805,42207552953083853196029488416547872790),(1806,7084410015749225414812),(1807,9076770979996205965462),(1808,1121518367436087446),(1809,38386973864503722820165657),(1810,42207978893598120644347820229944557718),(1811,1396149973036736537),(1812,720660063086346385),(1813,8302025742199201210521),(1814,1121522216397873300),(1815,972894631594926228),(1816,8892393620597305254077),(1817,9408879927867479834831),(1818,1585320401457348633),(1819,1396185707164639257),(1820,1950128461331210265),(1821,8302007727800557535380),(1822,9076798002144061571207),(1823,1080994217999245484),(1824,8191327264457945718919),(1825,1441205211435032624),(1826,1121518367436087431),(1827,345768427629199291095239831291978133684249),(1828,1085495068914892964),(1829,72846193360506047304212606),(1830,9076770979996205637767),(1831,3468379734762796032020),(1832,132507057561732),(1833,77078245493997728710770894),(1834,15101075613),(1835,12987016787982039588881),(1836,972894631594533017),(1837,118211795460249),(1838,8892375584755567239303),(1839,1126020863591932050),(1840,1126017017448734829),(1841,1130525566757953671),(1842,1126020863927492763),(1843,8302034753247350628505),(1844,11806208975238779346969),(1845,544953148775776264),(1846,1441221704109490201),(1847,1441187618913443865),(1848,1085497268139327681),(1849,968373436022988947),(1850,1044941228167430304),(1851,544971293066657824),(1852,8892402629995650343087),(1853,8302007728900203028615),(1854,127008962543780),(1855,123709756727450),(1856,106115489857681),(1857,11806488200064943972400),(1858,5172571588447633703360947228606617),(1859,140201759989950),(1860,8449622215536397689038),(1861,118761551700173),(1862,11437553318590417354774),(1863,11437553318590417379350),(1864,93696436884977388666396697),(1865,9076798003793396162695),(1866,8265145769249046364316),(1867,9408947486810229539006),(1868,16712081624),(1869,990904630447030429),(1870,38387453493361538668937248),(1871,16712122609),(1872,8892393620597439586480),(1873,132506520821917),(1874,8412728724639393947801),(1875,11806353092076257116189),(1876,11363577191111229612061),(1877,609136020754362200886062203014),(1878,5679703630571623055921607508140057),(1879,9408839376776853749908),(1880,1441205211435089980),(1881,9076798003793396162710),(1882,1107986124788383891),(1883,125908846911669),(1884,7932955736241568268438),(1885,136905708183705),(1886,1148524020133838998),(1887,38387859353240412939878429),(1888,42374132432687432153337719654502899861),(1889,140203572076757),(1890,127005875388566),(1891,959366238378950809),(1892,972885831676248197),(1893,7969961814377993674887),(1894,1144037465621381325),(1895,594265626274794338396364529689),(1896,137454792704093),(1897,1837521980522930254),(1898,125906363785364),(1899,1148541614333485249),(1900,1076464776828543126),(1901,72543961905602389876416693),(1902,74357498236005668240351430),(1903,1040435979809603750),(1904,136904768659609),(1905,9408911461862038323398),(1906,9261292469426790768844),(1907,38386715538020300621275180),(1908,886453928013460644046087569414),(1909,127008962560183),(1910,132505916580014),(1911,8855464099805180633297),(1912,15237433991081979469849),(1913,137453718986926),(1914,1261037034668236822),(1915,140200014872687),(1916,8302034750497363517593),(1917,1085473625350545553),(1918,106391228194838840737497175),(1919,7121294446112069304353),(1920,1950091627557322772),(1921,12986944721041012031517),(1922,1878117051278311474),(1923,572023678968537113),(1924,4464580457792821968916),(1925,1031424932129742981),(1926,8377581007811196144948184091443287),(1927,6973441283542319898653),(1928,544953148775776276),(1929,127555161325577),(1930,9408803354027618656408),(1931,1441187619047702557),(1932,1040435979809603719),(1933,65289927183388373549236359),(1934,116010624778388),(1935,123708011618464),(1936,125909182300317),(1937,140203907670206),(1938,137454792966205),(1939,7464798319493799970670217594937361),(1940,12987016787980898795549),(1941,17114800369),(1942,1080995317645164711),(1943,720660063086346375),(1944,6936814367593414360178114802450457),(1945,1085494515601817736),(1946,3431499767861163425820),(1947,136904768757973),(1948,1585320401323089945),(1949,1585320401457250329),(1950,131957302001805),(1951,108203030288100962368938063),(1952,4686017983609291005984),(1953,846781817947993538733074399308),(1954,1130524467044843668),(1955,12986944727088997072925),(1956,40047658854650222610917596734769782837),(1957,1013430876934627488),(1958,596751481356458504036830339125),(1959,1441221704109490208),(1960,12839352759550854438940),(1962,140203706032311),(1963,972865490711117957),(1964,116561924366501),(1965,1085495068646285488),(1966,8892344075504449691793),(1967,123709488275604),(1968,132504910045341),(1969,707149264204234897),(1970,13245334269153927553118),(1971,13208413748962577801223),(1972,1148555360644874430),(1973,869280498445983777),(1975,11363649242107861958661),(1976,9224480048822248685746),(1977,13758931132),(1978,1026941674541514884),(1979,121510263562405),(1980,16712081591),(1982,9408884439714383716527),(1983,1396149423549374502),(1984,108210298305266000844955695),(1985,128106796458149),(1988,132505916580013),(1989,1324087980348203017),(1990,968358042658717828),(1991,118207768879236),(1992,4464580474287509905430),(1993,954862087519248519),(1994,107598567378292548068548676),(1996,131956697145449),(1997,14093884496544566591535),(1998,1720563082667417655),(1999,131947905556497),(2000,117110270763141),(2002,13577312602188096593959),(2003,123709488275652),(2004,999917878961823879),(2005,67103352950413652806238343),(2006,59152937982236026147248892085931458596),(2007,1720444884026613847),(2009,188022595969049),(2010,115457101791187840623108118),(2013,1261043631469543432),(2014,1261055728781828104),(2015,1585320401457225760),(2016,9187559531922454118424),(2017,1992455546985175367684),(2018,3763342978061292322820),(2021,28110846098320300186370076),(2022,2271852729299684337512623165022254),(2023,1121523860765065240),(2024,210469454010749894714980565017),(2026,75566055071195379098886291),(2027,27203967239144242988359686),(2028,572010483352567861),(2029,138000991617174),(2030,38387564200851427920691238),(2032,99516339626118),(2033,2140065532221906542598),(2035,972865490711134343),(2037,123709488275589),(2038,1116976278525190177),(2039,15101305038),(2040,968391028141875336),(2041,4464580493531580956701),(2042,9408798850425574096920),(2043,999917878961954963),(2044,8707872125669363646620),(2045,127555161342085),(2046,15839494323),(2047,9408965508355497320620),(2048,9371900852633093767193),(2049,954848886466486293),(2050,8302025743298779947161),(2054,16712122473),(2055,864795044384989340),(2056,9076843046387410722951),(2057,1783478785128718412),(2058,140200014872726),(2059,8191327264456335212694),(2060,11363577191111095369757),(2061,7969948315126936633497),(2062,11437373172956055117849),(2063,9076870068535266394151),(2064,130857387729079),(2066,4464580488031875031093),(2067,9076870068535266394247),(2069,125906229297206),(2070,9076766458802244731033),(2071,972865490711109768),(2072,5497674726697110544406),(2073,10330559516384411435016),(2076,8302025743848535761041),(2077,69827109249079),(2079,116561924366485),(2080,103374594950219900188172295),(2081,5903665252851260653701),(2083,7896134314484615553175),(2084,15975249692140920553491),(2085,7969961814378463568008),(2087,4686017987456105054233),(2088,28715308994614063085436932),(2089,13909417040410885677094),(2091,1441221704109391897),(2093,1107989974220185766),(2094,810733705034899477),(2095,968378385771577497),(2096,1842007985816510510),(2098,11806353092076257017881),(2099,16779149373),(2100,135802303979684),(2101,1121523864993980569),(2102,38387453493357689371549721),(2103,279801652587471656092023791662),(2104,38387896287281850679427097),(2106,1720444884026638401),(2107,7969952812676565639318),(2108,34156176249234388490338350),(2109,7969714099905612619911),(2112,1720444884026400827),(2114,10330469431197724491796),(2115,11806425149670295044141),(2116,115465033918162785513693209),(2119,74357719601440902302277839),(2121,3763397025106856566790),(2122,1148555358832697527),(2123,1441256888481579040),(2124,1819524072808636460),(2125,7748766872050630666602952947974206),(2126,129757473153181),(2128,13208422760010325221414),(2129,137451571355813),(2130,33551012273072582468943916),(2131,16711983230),(2134,4464580493531110973495),(2135,13208337187768711503919),(2136,7969952790685863182469),(2137,102770058298488782395449373),(2138,130881604994736979389620253),(2139,14647097629632178044934),(2142,36574175475913290428915729),(2143,4464580488032076111892),(2145,15237452008780970213426),(2147,6678405983748827086872),(2148,64080189707046046227693714),(2151,6715317451105015078933),(2154,115461123627295157731049566),(2155,14093884496544365289527),(2156,12953559217),(2157,98966516178965),(2159,11363649248705133256724),(2160,140202632290487),(2162,100617461932185),(2163,3023159),(2164,74357498236005667501957255),(2165,106115691372716),(2166,9076667379610442629270),(2167,120959232549012),(2168,1013416031178588313),(2170,240188780588150954005828599833),(2172,14093884491595489198127),(2173,1932097572764819485),(2175,9408695262138332397718),(2177,16846012620),(2178,14831845404),(2179,217707664891948),(2181,9408870923967094718518),(2182,1148548212477141215),(2183,762659319474267695125717221380),(2184,1085497268072390852),(2187,11806335077677747380245),(2188,124826092322162295106363431),(2190,1819489987813892140),(2192,8782530966036362604872121761021958),(2193,126033652911562739270451205),(2195,1112516666678870180),(2197,140200685838489),(2198,132506520928429),(2199,132506520682669),(2200,10330320810210796642311),(2201,17114341536),(2202,10268778512),(2204,1932095923027591238),(2205,1819489987679658030),(2206,8264952076524132671509),(2208,5756032705080064180249),(2210,13134550211474074664996),(2211,9076694401208206639236),(2218,127008962543797),(2220,5497674726700801859609),(2221,12987016787981905371153),(2225,16174760113),(2227,1261055727976554521),(2228,2398360480549229871108),(2229,1126025815689371805),(2231,11363649248705133297709),(2232,8892344074404938490016),(2236,16712122597),(2237,250091091644622525645818544165),(2238,16711983320),(2240,255033179546521786635035754500),(2241,132506520879268),(2242,14093884491596093440065),(2246,1085491219885859022),(2247,132506252427473),(2248,2361457992901016723484),(2249,1085497815277732023)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722851 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x271647e8af312b1 0x240444881f92265 0x313457988a49123 0x166c4e2847f1122) (w 0x111c7b584d30b4e 0x22961d5872e9123 0xf941f182a91839 0xb5403781f90146)) (q (w 0x29e61e08efe938b 0x71453c8e811c21 0xfc434585ce94f3 0x1acc35b8a670e52) (w 0x1e643ec8f430d76 0x231c7df85a70ede 0x247c478891b09ae 0x25ac43787591126))) (q (q (w 0x218c4d6897910ca 0x135e379886d1056 0x231a345c1cd1185 0x111c03a84d7039a) (w 0x20ac425888f1122 0x2ecc46e86f310da 0x2f0c48144478b36 0x135e3798863088e)) (q (w 0x3c8c1a386e111f5 0x212c315871c9097 0x18ae2cd84d30e0e 0x3d3c3fe8ca718e5) (w 0x166c204894e9097 0x66c3ef85ce8813 0x136c09681310d6e 0x10247e6845109c2)))) (q (q (q (w 0x1d6403a838f0c86 0x218c4bc886512d6 0x3efc2d382f70d12 0xa1c436882b1e8e) (w 0xd7c1e5838b1322 0x21bc3ea84471206 0x32c43cc412d8de6 0x20ac431883b0b7e)) (q (w 0x2134539413190da 0x23e44a784090fbf 0x3d4409888188813 0x223e52389228263) (w 0xbe46568643106d 0x223c1c5887f079e 0x45c16e82e111e2 0x127c28d84dd0d7a))) (q (q (w 0x219403a85bf0262 0x20ec4bc886f0faa 0x3efc2d1868910c6 0x1bcc436882b0b4e) (w 0xbe631589008263 0x45bc104826916e1 0xe3c89d87690ff2 0x146e3f788190732)) (q (w 0x18ae1aa89c11245 0x1d47a8851b10fe 0x21944b5886f0eb2 0x168c29884090b4e) (w 0x218c17b886d1056 0x111c481812d0de6 0x17544e0451b89ae 0x45c20083d312aa))))) (q (q (q (q (w 0x146c24f84dd09b6 0x25e4204813105f2 0x111c26b890310c6 0x20ac2d1853105ee) (w 0x76409686f310da 0x266a096c4471206 0x248a098c8ed109a 0x14c409881031496)) (q (w 0x20ac2cd84d30b46 0x240c09681d910da 0x4b626b84470de6 0x2ad46338ca71f99) (w 0x240c098cc99073a 0x1f5444985a71f7e 0x111c436882b10de 0x218c4d6812d0d12))) (q (q (w 0x764481412d8de6 0x4b6223812d05f3 0x16b46398393130d 0x11dc83744098f4a) (w 0xf2c143838f123e 0x21bc3ea835f1322 0x21ec491451b8de6 0xba4425825b1552)) (q (w 0x23743d2826d1f42 0x26b443787d511e2 0x146c48f847710c6 0x3efc22389031e8e) (w 0x20ac2d3812d09ae 0x146c50e86f310da 0x169c4818fbf1e8e 0x111c096886d1056)))) (q (q (q (w 0x5d2136c0750de6 0x3d8c46344d79552 0x137408b851b912a 0x231a2eacf35093e) (w 0x11dc23f85d501fa 0x218c4bc85d5923e 0x20ac2d18fbf0b4e 0x1d413686f310da)) (q (w 0x111c17c412d825a 0x37c43c412d825a 0x9b615887f881bf 0x111e16b8aad14f1) (w 0x52e11b80bb0295 0x18cc3238e711205 0x3e7c4e288948c87 0x169c23a86431206))) (q (q (w 0x4b4379886d1056 0x272409a89229033 0x2f0c40c41358d12 0x20660e686f310c6) (w 0x385209ac1350c85 0x247c23b8fcb093e 0x3efc23a8531026a 0x4d603a85a70b46)) (q (w 0xbe44918db51ed5 0x157c46342f98906 0x206417c81349097 0x26b44bc886f0f82) (w 0x1bcc436882b10c6 0x383c26e4135825a 0xbe60b781171552 0x2924123821521d5)))))) (q (q (q (q (q (w 0x404078800d0466 0x1bc0fc82d505f2 0x190c4818f9f112a 0x425c52442f988ea) (w 0x3c450e800d06be 0xae43d146438202 0xe3c4e4891f0332 0x14c458089230732)) (q (w 0x26441af83cb0b46 0x1d43218ed511ba 0x23c417c886f0faa 0x169c2d18531026a) (w 0x25e4096886d1056 0x4c2321c6f310c6 0x1a244e489231126 0x218c4d6886f0faa))) (q (q (w 0x168c2988fbf0b4e 0x1754098c86d1056 0x14c447882f90c86 0x1d42d385a31f7e) (w 0x21b4415886312f2 0x4b609a812d0de6 0x23c444a80771551 0x3f41bf851b0366)) (q (w 0x73442581d7118e 0x4b40ec81c51206 0x2ecc481412d826a 0x31cc2d6413591ba) (w 0x4b62b8812c85f3 0x21fa28dcf290811 0x2dbc2f845ad86be 0x240a2eac2f7037e)))) (q (q (q (w 0x6fc2ea85f10122 0xd8c06f409185ee 0x14d42288a2d1572 0x169c1d2839f1172) (w 0x5948b38efd0a5a 0x21bc3bc8571204a 0x21b4415886312f2 0x379a06fc1910de2)) (q (w 0x3ca406f439f8252 0x21b441582f7037e 0x24609686f10122 0x1374228849f1e69) (w 0x5942d385a31f7e 0x218c4bc85710266 0x37e378886d1056 0x37a0b2cff51159))) (q (q (w 0x592048c0750122 0x4b404881cd03a6 0x114429a8cc28123 0x169c2d18fbf09c2) (w 0x404c23e8f0281bf 0x1d143af806101be 0x31e00880c70e8e 0x31c00285710a59)) (q (w 0x5540ac80112082 0x20ac0e9812900ea 0x21b43e0877912f2 0x22bc379886f10c6) (w 0x246856812d0122 0x22fc06fc56f0905 0x3e720b2c12d0122 0x127c6ce4451937a))))) (q (q (q (q (w 0x13742d385a31f7e 0x41040088b4d09c2 0x25e4415815502b2 0x218c43687c10ef2) (w 0x59409486f310de 0x5940e9809109a6 0x59609688ae8123 0x11f635b84d50bf1)) (q (w 0x3ecc27984031f95 0x1bc4431897908b6 0x20ac2d385a31f7e 0x59403a86f110da) (w 0x13564d68f0c893f 0x127c46e44f39b52 0x36d48b388d08a5b 0x1bc44378779121a))) (q (q (w 0x116c79845d582ca 0x116e378886312f2 0x3efc2ea89551126 0x21b441585a70b46) (w 0x1d429688e70de2 0x14b609681bf02ca 0xd546fe838b068d 0xf042cd84d31382)) (q (w 0x121a3c6e102ca 0x4401d80c70942 0x5640aa84dd09c2 0x25e4436882b0246) (w 0x1bcc437877910c6 0x59424f8075018f 0x2d441058b34893f 0x254423b845a89bb)))) (q (q (q (w 0x169c7df8075068e 0x21b441585a30a62 0x23ec0b2852d0de6 0x6fc24f88e70122) (w 0xe6c3344091825a 0x213c7e58c671f5e 0x3d0422e83eb019e 0x127c473809112aa)) (q (w 0x20ac2d385a31f7e 0x21b43bc8979135a 0x14b4379886f10c6 0x4b40df816500ea) (w 0xbdc06340918ae2 0x2460b280750122 0x31e1bc881b1479 0xf9c53a40cf9206))) (q (q (w 0x18ec41b85cf040a 0x242096c5bf0e3e 0x2460b281d30ae2 0x25620b2cc191325) (w 0x24430f88ed1e9a 0xfae24188f0868f 0x2443388b0b0b99 0x248a22dc57102ca)) (q (w 0x116c5a6845b07d6 0x2421f5c90309a6 0x181c1f5445b8ce2 0x10ec2f043eb91e2) (w 0x1b045a2443b887e 0x23c406f892288bb 0x4bc048417d82fa 0x166c09a88ae893f))))))) (q (q (q (q (q (q (w 0x3e64048413585ee 0x19c458489028a5b 0xbac4c586d28b9f 0x1c1c36e896506e2) (w 0x306406f83468bab 0x3d221a3c8dd1206 0xd1c473890d01be 0x120a06fc8f102fa)) (q (w 0x134c0b28923169a 0x111c47741659206 0xfac09a81bf02ca 0x7641f581d301be) (w 0x4d622d80df87d6 0x5962b78483186d 0x240c0b291331869 0x24406f83eb038a))) (q (q (w 0x5bc0a5824e82cb 0x194403f806f05aa 0x371c0d981ad1c26 0x231c2af80fd06fe) (w 0x6fc0828903039a 0x5942e785c316ce 0x24430c84d3026a 0x76406f83eb038a)) (q (w 0x1574249407f87d6 0x3bec35384630832 0x240c32382d71ce2 0x24430c859b093e) (w 0x3a2c5c540df80fe 0xb5c73886a70fe2 0x144448181358c8e 0x37c24f86190dd2)))) (q (q (q (w 0x37e048859b09a6 0x347fd82d71205 0x8d430c80b50276 0x33c0df40b58a86) (w 0x37c04884d3016a 0x35458a40b580fe 0x27e44f58b48819f 0x1bba06fc6471392)) (q (w 0x248c2b781d90262 0x1fc05a849f01be 0x186408a8922816b 0x1fc05a888b0122) (w 0x4560628a50816b 0x14b2098c0b508b5 0x29cc2e5414b816a 0x15413981bf1492))) (q (q (w 0x170c23481050826 0x4c40a590211dd6 0x24430c807f016a 0xe5c43f407f89a6) (w 0x2d63138f4e8123 0x19447428373084d 0x154c76189c1109a 0x1b0c76085bc8263)) (q (w 0x311c26887f31bee 0x22b20a5c5530e0e 0x28a445f41658262 0x6b603f891882fb) (w 0x1b0c60e83d51a9d 0x37ac48141b38da2 0xdce0d688af068f 0x7f41f5ceef0b79))))) (q (q (q (q (w 0x240c223c5050aa6 0xdce45781ad06e6 0x18ec1aa88311971 0x25ac2a98ec31382) (w 0x28aa22dc6f110ca 0x40741c5845b178e 0x21bc3e0855305be 0x6ac1da445b8de2)) (q (w 0x3ab42a986a31792 0x21bc3bc82d708b6 0x279c47841ab8de2 0x154c0a684d31792) (w 0x246a1dacaf505ee 0x386a0d5c3b50356 0x154c0948af51326 0x23621dac12f0356))) (q (q (w 0x31c478449393ce 0x53426983b50926 0xdcc09781ab1792 0x120a0d5c1ad0aa6) (w 0x6ac48143b58b06 0x116c6e28e468357 0x247a22dc2df0aa6 0x218c4d689792112)) (q (w 0x27da22dc45b0dd6 0x1de447884df19d6 0x116e22d86eb10de 0x3c7c62881c5167d) (w 0x1de42a9812911ba 0x1bac432896b10de 0x3dc5fd800c8907 0x206c7d08d051482)))) (q (q (q (w 0x120c47888dd1966 0x6b454d855308b6 0x116e48d86e9029a 0x26b47da87272231) (w 0x39c22d83728907 0x35478441ab8356 0x6ae0d5890286e7 0x22a222dc35f1e2d)) (q (w 0x105c7254493882e 0x99400e820c893f 0xd546e68cb90792 0x154c76189c10c76) (w 0x124e24f8492841b 0xadc0e285530169 0x218c4d6886f0faa 0x124c45786eb0356))) (q (q (w 0x2d60d681ab0782 0x7c424c8de30019 0x141422d88d70a7e 0x6d43618d6e856f) (w 0x154c476817d1386 0x14140a5892282fb 0x2d40d681ab0782 0x26ec48f414b915e)) (q (w 0x52c3758863135a 0x2d609781ab016a 0x248a0a5c1dd0b59 0xf0420b82f715ba) (w 0x6d605a81ab035a 0xf040da849f11b9 0xe220dac1ab035a 0xf0420b81b5093e)))))) (q (q (q (q (q (w 0x2d478381ab035a 0x3643a641b58356 0x45bc180911d0192 0x2e8c70082df0786) (w 0x138406488de8713 0x48c85f8fbd09ba 0x25ac437877903a2 0x1bcc431897910ca)) (q (w 0x26c42028fc28787 0x1014270441797fa 0x36461d449f824e 0x16fc1e144d189ba) (w 0xb8c06483808787 0xe0426884168703 0x26c420282290f2a 0xe062df90af17fa))) (q (q (w 0x196439f85650785 0xe2447b86e10702 0x25ac43787590ef2 0x218c41d897910ca) (w 0xe2c4a387070de6 0x421406982f88713 0x42409642f983ba 0xbe2084c55f070a)) (q (w 0x15ea096c1291746 0x1b841748fa116b2 0x424466812d11ee 0xe2c857838911c6) (w 0x25ac43787790faa 0x218c41d897910ca 0x251c38385bf0de6 0x42446642f980fe)))) (q (q (q (w 0x29ac80e812d11c6 0x21bc3bc87c10faa 0x20ec4bc886512d6 0x1fc2df86f310c6) (w 0xe261e189428213 0x28521e1c75d1f79 0x1af4180833d0a42 0xb8c06480b122de)) (q (w 0xe241e184a1023a 0x21bc3ac877910ca 0x250c85e85bf0de6 0x1f9424083c48163) (w 0x174c5e7819b07da 0x2c410584dd01b2 0x25ac43787590ef2 0x16fc435885710ca))) (q (q (w 0x1bcc431883b1e7e 0x250c85e89470e0e 0x303c01c8fbc8163 0x21bc3bc80b1080a) (w 0x2c637988631076 0x197c56a8e610d2d 0x157c0588283056a 0x21ac42b814b119a)) (q (w 0x250c4a387070de6 0x456418740b180fe 0x2c447182e91826 0x1c1c17c810911ee) (w 0x2c603f8943128e 0x2fc2084c3950355 0x23f44ac83810dc2 0x3c14267411d8716))))) (q (q (q (q (w 0x32e412c83e70fd2 0x3eb483c820905f6 0x42fc7d9838f018a 0x219479f85bf12d6) (w 0x16fc857855312f2 0x2c437988631076 0x17140d581b501ce 0x1c1c08e419b816a)) (q (w 0x1d643bc819b12b2 0x20ec432896b10de 0x6d407386f310c6 0x47608481ab016a) (w 0x66e47e8c1311d1 0x3ecc1c7906f0ff1 0x1bcc431897903a2 0xd54214819b1e7e))) (q (q (w 0x154c38389c110c2 0x218c41d85bf215e 0x35247d6419b8de6 0x42fc7d9838f018a) (w 0x24044768f3f05d2 0x42408e819b12b2 0x218c41d8979215e 0x25ac2e280b10b7e)) (q (w 0x6d407386f310ca 0x21fa084c1ab016a 0x39c4e0835503a2 0xbf47d6411d8aa6) (w 0xf3c43f8cad06ae 0x1f540e890bf1f66 0x25e4432896b10de 0x218c41d8f3f0b7e)))) (q (q (q (w 0x2c408e89590de6 0x2d40da80e70b8a 0x247a0cdc1090356 0x21944b587d5041a) (w 0x218c4bc883b1746 0x1bcc43787c118ea 0x456452d420d9246 0x235c0ee887f06aa)) (q (w 0x47448088ed1922 0x2c4084819b041a 0x39c0d580b50b8a 0x2ae45bb40b1836a) (w 0x35a406480d90cb2 0x23e409190bf1f66 0x1bcc431897905b6 0x27041aa8ec304fa))) (q (q (w 0x1fc49f8553129e 0xa0c09688f88213 0x32440878c13119e 0x10a4222810911ca) (w 0x3b0c4e0827d0cae 0x24fc4a5894f0aa6 0x1de43ea807f0162 0x218c41d897910de)) (q (w 0x2d40da80e70de6 0x10145bb40b18356 0x3c1c0584109824e 0x272a058c1ab016a) (w 0x154c51284191c62 0x1a2432386330b8e 0x331471889f8816b 0x18cc05a8909128e)))))))) (q (q (q (q (q (q (q (w 0xf1c47b40b58c8e 0x3a8c66280df119a 0x37e05a8647128e 0x4762a986771ad9) (w 0x27e43398c151c39 0x251c7518cc501be 0x191c05a83c1023a 0x1cea05ac2f70c66)) (q (w 0x1ba40b280df9dae 0x145486c83e2824f 0x49c48988bf03fa 0x1fc05a81ad0aa6) (w 0x24243488946825b 0x39d42ef871882cb 0x30743848c251652 0x38ac73385150b32))) (q (q (w 0x244c45f850503fa 0x4b40b28553024e 0x49e03f80b509a6 0x3a5c39c412d872a) (w 0x194409888ab0dc2 0x248c0b2c7071d86 0x49c1e0838b025a 0x22aa096c1ad0162)) (q (w 0x194c812816514e6 0x5961e08ec30262 0x256481282b71201 0x6b40968165117e) (w 0x49c376886f0faa 0x19c403f80b1016a 0x2d6058807f016a 0x20ec5bb831b0bfd)))) (q (q (q (w 0x4b61d480b4824f 0x23c448f858309a9 0x2c408e86eb10c6 0x4b60d680b5025a) (w 0x26b448f858314ad 0x2c408e86eb10c6 0x2d605a81ad025a 0x4b6338811d1231)) (q (w 0x32441aa8a811199 0x40c18a89090e0a 0x22d447182191766 0x2c409680b50b8e) (w 0x207c228416580fe 0x3c744e1419b8b06 0x1d446e8a1d0432 0x154c03f812d016a))) (q (q (w 0x2d645780b102ca 0x240a096cea11989 0x248c08e86e901be 0x6ae08e8d3682cb) (w 0x27bc2fa847d0905 0xc840d5865b024e 0xc5c09482df203a 0x20ec4bc886f0f82)) (q (w 0x5943788863135a 0x137c7674127835a 0x49c844890f11fa 0x218c4bc89ad02ca) (w 0x6b408e82f70de2 0x59675b88dc824f 0x6b42a981271206 0x47433880b1016a))))) (q (q (q (q (w 0x1bca093c0b1035a 0x443488541ab9a7a 0x6d62a989591d86 0x4072106c2e104a9) (w 0x21bc3e083171886 0x3bdc08442558de6 0x36415d875d1886 0x3ef473b887f0192)) (q (w 0x1de443181d1217e 0xd5442686f310de 0x9540da85531382 0x2d40d6811d024e) (w 0x49c78389230162 0x18ac7374109816a 0x1bcc43787d50aa6 0x40ac46e41b5835a))) (q (q (w 0x21bc3bc81b5022a 0x2c40848f070de6 0x47433880b5024e 0x59a058c0b1035a) (w 0xd5453f40b58926 0x2c6058891c8213 0x205c54082dd159d 0x49e376886f0f82)) (q (w 0x111c46d816710e5 0x6fc03f86e9068e 0x2d212ac1ad0162 0x2d60d6814d0e46) (w 0x2c40df807f1182 0x133a12ac2550782 0x9e436486571ee6 0xde46638a410e42)))) (q (q (q (w 0x304408742598aa6 0x33f443142b7957a 0x35fc5b18da885b7 0xfdc00681671b32) (w 0x35c412c86c30da2 0x270c75283470c2a 0x6b42a985050206 0xea40cd416784aa)) (q (w 0x200452088ab0dfe 0x2c40b389cf115a 0x59e12a81ad0aa6 0x1c20cdc25f1dd9) (w 0xdac0ff8ffb009e 0x240c78f82d713b6 0x18b47c4819b160e 0x9540d685530162))) (q (q (w 0x40c20cdc167029a 0x3c7c12c81c50246 0x59c12a81ad1206 0x321437941678336) (w 0x3e2431684708337 0x6b405884d30aa6 0x49c480425984aa 0x1a8405a817d11ae)) (q (w 0x6b403a88af0206 0x59c1e0825505ee 0x49e0b38aab016b 0xfdc0068d7f11e1) (w 0x18546b886c30da2 0x154c28289c31d4a 0x9cc3b686ea82fb 0x5f4139c8ab046a)))))) (q (q (q (q (q (w 0x2d412a81ad0162 0x40c139417d824e 0x2c405a812702fa 0x6d40b340b584aa) (w 0xae43344127816a 0x1e5c741876b10a2 0xc3c11583550f22 0x11c16e82e50522)) (q (w 0xc8c18f8fb50afe 0x49c1cb8b1f0336 0x95405885eb0252 0x26b443787c10faa) (w 0x2d40b386f310c6 0x5f6372905a824f 0x2af40be85ef1201 0x361c1c18371160e))) (q (q (w 0x296c480417d86aa 0x49c783817d1382 0x9540d685530162 0x1de408a80b502ce) (w 0x59c05a86f310de 0x2d412c8f98816b 0x29e05380e8816b 0x1fc0df813100a5)) (q (w 0x14c06f80b50162 0x474058807f0dd2 0x103a029c1ad016a 0x129c0068dfb046e) (w 0x21a46b886c30952 0x40c3148b670b86 0xa84125407f8a0a 0x1754783892281bf)))) (q (q (q (w 0x178c03f88af1206 0x14c10c91551d6e 0x154c314811d020a 0x2c405a85c3035a) (w 0x1eec6f78d8080a7 0x1d2203fc56f0252 0xd7c7ec40b1950e 0x1c0c1d0872c816b)) (q (w 0x456234868281d3 0x195a08ec0570659 0x32342ed82790d3e 0x2b5c6098b0513f2) (w 0x129427b84ea824f 0x59e2808a948263 0x405c1c585650e5d 0x12b46bb417d865a))) (q (q (w 0x6b63378c208337 0x5520dac41509e9 0xd4c68d423781ba 0x15d42d2425587ba) (w 0x9ce32c8a0484b3 0xbe61af8a3f0de1 0x2ed217dc6371a65 0x6940c4433d8546)) (q (w 0x1c741a3c0bb0692 0x13b4005841486d7 0x1c741a483470312 0xd1e6018cb88313) (w 0x1c242db8e651cfd 0x1d448b43818a96 0x1b8c1b58eb28713 0x16dc38484250312))))) (q (q (q (q (w 0x245c1c08e7f0a96 0x14c483418980ea 0xd240d0436b920a 0x1c2425388690a5e) (w 0x1c2438e89150a96 0x6260c4854b0b6e 0x107c08c811f0e9d 0x14c27b89168343)) (q (w 0xf0e0c489150703 0xf1635d82e31781 0x9821e3c7091cbd 0x1c721f6d0eb19b6) (w 0x13d420a83ed06fa 0x2c05d81870182 0x152c21281f7078e 0x12ac38486e71cfe))) (q (q (w 0xdf4390440f8b0e 0xfb420cc64f082f 0x61c06084f5082a 0x12541e3800b0176) (w 0x12ac3738423084a 0x152c2dc8e7f189e 0x152c3848e0b0b0e 0x6cc38e40bb881e)) (q (w 0x91c2ed82208183 0x162484a4187849e 0x2ee05d8916878f 0xfb646a8b891191) (w 0x103e45e8b891161 0x103c615852911d5 0x1c741aa83ed0b06 0x1c242a58a410b36)))) (q (q (q (w 0x2ec03a81fd038a 0x103e029891487db 0x2e24498444780ea 0x1d422383ed12b6) (w 0x313438483c70176 0x279c5e440bb89be 0x24821e3c553018e 0x11465c483ed80a6)) (q (w 0xf72238cb891241 0x114448a447d941a 0x3fac086886888a3 0x3a22241c4a509ee) (w 0x13dc7f58cf30b16 0x114405d8917094a 0x128608b83728927 0x1cac32d89371d8a))) (q (q (w 0xf74431838b135a 0x1bfc3858a0d0dda 0x3c5438e893d0d96 0x71426f88cb0aa6) (w 0xf1c49c8621189a 0x24ec4598493126a 0x29c2268cb8908a2 0x13441ea8c1d0942)) (q (w 0x137c46588b311c2 0x24e43108c4d038a 0x24d45c4893b078e 0x43a1e3c49308a2) (w 0xde4682881b105a 0x3b6a1e3c553078e 0x11461bc80c71ee6 0x162c1ea8f73084d))))))) (q (q (q (q (q (q (w 0xbc40a08ff70662 0x114426f8c4d0906 0xf1c37384f71f4e 0x43b21e3c0bb0926) (w 0xba468290c90282 0xf1e1e3891488a3 0x632228c6e708a1 0x50419880c3075a)) (q (w 0xeb637382f1095a 0x255a241c0e70fcd 0x25344ad89531926 0x56c3b8883b0906) (w 0x120c13c8f128907 0x1c8432991930c72 0x15c2c584ef0b62 0x2e5c3738b990802))) (q (q (w 0x2be462681c51702 0x16c241449389be 0x13b4200863904a2 0x84c2d886532326) (w 0x30fc060871b1ad6 0xf541eb84930d92 0x3b1419890ed0666 0x7145c08b970dce)) (q (w 0x137c1d68af9189a 0x29c460e40c18176 0x2f3438e448387aa 0x1b2c36884831ad6) (w 0x30662686e70182 0xc9e177832708f9 0xd4e1ee83531419 0x13ac36986010b89)))) (q (q (q (w 0x11f424b8b3888fb 0x9e4124824700b6 0x43ac1eb832b0ca6 0x1c7429885b106a6) (w 0x714373871b1ad6 0x2ec26f818b189a 0xa02193c327022e 0x1c4c0068213003e)) (q (w 0x21b43788920803f 0x186402d81530eee 0x194c13c8a01048e 0x43ac195801f0e42) (w 0xc9c3858a0d07ba 0x2be462681c51702 0xeb40a1811709be 0x7e06080bb09be))) (q (q (w 0x109c2358469055d 0x155c2d585b109d6 0x248443b88dc864f 0xd4e5c08ffb0c32) (w 0x2be41a98071030d 0xcbc16e83271ffa 0xf6460e81b3045a 0x7c1aa837d07aa)) (q (w 0x114408880c10286 0x2ec26f8c4d189e 0x22bc37383c70966 0x7c1c483c6803f) (w 0x2ee57e832e803f 0x3132060c3ab1f35 0x185a00fc01f03fa 0x44637184eb0d9a))))) (q (q (q (q (w 0x13aa0c3cdd915a5 0x6ce2f291270d9a 0x109a193c6df156d 0xa4040435388be) (w 0x27145038c55091a 0x2ab40bc837d183a 0xb5403783e507c6 0x67421343ad83fa)) (q (w 0x334c7c9815f082a 0x3c7c27f8deb12c6 0x2ab419e825f04b6 0x7f416083e30556) (w 0x40142a5842682bf 0x13fc1d6815f092a 0x237443c892082bf 0x1b1c307861911e2))) (q (q (w 0xd5419e8f1f003e 0xb041f182ab07ca 0x25c46bb871903fa 0x44c09c902f095a) (w 0x155c8028e8b087e 0x3c7c6ad80c502be 0x7f41608aad09fe 0x5cc6cc8f8c82bf)) (q (w 0x57e0fe84ff02be 0xcf40af80291ead 0xa627f81fd0582 0x2f9a0afc5870311) (w 0x109c0fe84ff183a 0xa627f815f0052 0x62630c81b31f31 0x45c0c48f9111e1)))) (q (q (q (w 0x41220c4c38b09da 0x1cc644874d093a 0x18ec34c885b0f02 0x196c11282270e36) (w 0x45c111811112a6 0x1ce0e4895709da 0x254c31d865b0d31 0xc920cece7d0e36)) (q (w 0xb7c039819d21ce 0x228c4ad88d512ae 0x45c0c4892f11fe 0x6cc30c838b09da) (w 0x3c7c6ad801f11ba 0x156c298844f075a 0x11d47a585532036 0xac41ef8463064e))) (q (q (w 0x2eb42108b3107ca 0x162c0fe85bb08be 0x3141a784ff0052 0x3c7ab802d141a) (w 0x307400683e507be 0x117c2768139027a 0xa42c581fd0b76 0xcf4123407389fe)) (q (w 0x1b47ab802d0582 0x4f409c800d00e6 0x162c2dd845f09da 0xa627f81fd0052) (w 0x1c64039c6bf18d9 0x15cc330872e8313 0x19e42058ee2833b 0x56400881548367)))))) (q (q (q (q (q (w 0x350c3c28b408023 0x318a0e4c0350072 0x132212fc6df0b1a 0xcf62138dfb0aa2) (w 0x1b2437f8c7709dd 0x5462c43ad8d7e 0x56c25f84bb006e 0xec2fe43c782aa)) (q (w 0xf5e7b381590072 0x27fc3778dd91955 0xb9401c8aba87c7 0xc7c191801102b2) (w 0x1f0463a877907c6 0x27fa172c6ef10de 0x26fc64a432383d2 0x1b1436884ea87c7))) (q (q (w 0x11ae03a88f288a3 0x214483447d91ea 0x2124322436b86d6 0x11ec63544938f46) (w 0x134605981448943 0x249a26ec4fd1d31 0x29ea26fc07500a6 0x206c66e44e18c6e)) (q (w 0x14a62c98c828a43 0x3592296c6d51b29 0x1634193453f8c8e 0x2d946c584f08a87) (w 0x13ec25286e7027e 0x15ee71783fe8a97 0x42da2bfc70717a1 0x127425d458381a2)))) (q (q (q (w 0x16ae09082e48b33 0x16b63b587a90579 0x17e21d0c3a119d1 0x3dba2e5c5fb1a82) (w 0x82c52f896b16e2 0x161c2a485b68b9f 0x123624680a48ba7 0x21ba2eac03902ad)) (q (w 0x17be37685db9c72 0x16aa2f8c56b1a41 0x26f452b45ab8572 0x32c06d874c8beb) (w 0x183415386848197 0x1f6c2e545ff8c26 0x181e0e982368c03 0x38f2309c5550991))) (q (q (w 0x161c71e46178b16 0x18ae1da895a8c4f 0x2a4a247c48f2071 0x279452f901901c6) (w 0x16fc8578d388c87 0x38bc7c184cc8c8b 0x140c71688708cbf 0x141c2bd8bd68cd3)) (q (w 0x6b620581ac8af7 0x96c13782790d0d 0xc6018860484df 0x181605284650135) (w 0x2b02324c6490bc1 0x2b7c87646778eb2 0x4d631981348d0b 0x1a1e234846d09d9))))) (q (q (q (q (w 0x1a66371840b1721 0x268234fc55122e1 0x170c40e46a18716 0x1c4e2c38eb28e0b) (w 0x1c9e1af8e5911ad 0x1cee25480f70995 0x1d2641790b51049 0x1db61338265060d)) (q (w 0x2de01680b70019 0x274a3c0c6210de5 0x1a4c50247859b36 0xfd471d46939d3a) (w 0x15262a484268f2b 0x1f23ddc63516d5 0x3f7203ec4230ab2 0x208c79c4423872e))) (q (q (w 0xaac13045599de2 0x34543808b848fd3 0x1fc63f087db0f36 0x2b42086c0070219) (w 0x463a3f9c7c1107a 0x20062db85bd0b0e 0x1abc356827d0fd1 0x1a7c2a446ad868a)) (q (w 0x1fa627b8801175a 0x18fc60482651b99 0x1cdc39883dc902f 0x7bc6258b9a8e63) (w 0x22243f988829033 0x30743cf47f38e56 0xbcc061479f8592 0x6b637181ac9037)))) (q (q (q (w 0x10566a88e930829 0x207e25284fb09d5 0x118c22f898f12ed 0x20ec4d6909a905b) (w 0x376c16d48318cb6 0xb6e1d481210dde 0x2d1241bc57720e9 0x3fca41ec6df0d22)) (q (w 0x1b7c3da48498aee 0x212e2bb8f3a8f6b 0xca6368832909e9 0x435a427c4010bf1) (w 0x11c7f14851932e 0x216e2c68d2c808f 0x3b3216dc57705b5 0x355456448718842))) (q (q (w 0x19cc2c9832690e7 0x6b631281ac864f 0x1fe2339c9e91655 0x9ec04047f983d2) (w 0x222e1d48e9c84f7 0x2ae28f80ab0f85 0x24228fc4111c0d 0x504199409183d2)) (q (w 0x308a3e1c6e705e2 0x21c41ff488f8202 0x3d608380f49123 0x391471080b30019) (w 0x1aa631986a89127 0x432454c5771c69 0x162c213410d8016 0x120c1ee48b98b0e))))))))) (q (q (q (q (q (q (q (q (w 0x24413383ce8907 0x1f540f4839705ca 0x34aa46cc6f310de 0x99c17248db8e1a) (w 0x3bcc1558ab685cb 0x345a39cc7070e72 0x129427c8de11126 0x27c0d180a29127)) (q (w 0x2407c807c8347 0xf5c55d400983e2 0x324a03ec5bf195a 0x321ebd185170e) (w 0x237e05980210096 0x9c61a28271153d 0x4c50848e1848e 0x232a471cb5101b2))) (q (q (w 0xfc2472c8b301aa 0x211c32043f1802a 0x47c8b446418ed2 0x47c3a348478232) (w 0x1adc41c48e78232 0x151c20d85409073 0x12be25787108a83 0x8ec5d282ab066d)) (q (w 0xd1452d45478dca 0x1c4405f8bfe8e23 0x2cc5ff40b98172 0x1b4c1a5834f14b6) (w 0xba42e186e50172 0x178c13e8b048173 0x170c11d8261043a 0xba462440bf8172)))) (q (q (q (w 0xc4a11dc6e5017e 0x9f610e85e304fa 0x8ec13e8bf304c1 0x1b9405c80bf0c1e) (w 0x2fba05cc2e90b86 0x2a6205fc21f02c2 0xba42e186e5047a 0x170c05f80b9001a)) (q (w 0x192421340bf85d2 0xd3c36984a71bf6 0x182c2098055066e 0x33c46d1826105d2) (w 0x19bc37280bf0b86 0xd3e5a7800c8477 0xd3a11dc23b1dd5 0x8f41a7c00d043e))) (q (q (w 0x2fc05c85c30c1e 0x13042f2460b8dca 0x29cc369821d04fa 0x151c19b8b9f0e66) (w 0xd3c11e881d00aa 0x2fc05c82e90b86 0x182c11d860b0dca 0x170c05c834e817f)) (q (w 0x1b9420890e8843b 0x12ac38a86d28477 0x5841fc8313084e 0x3410f85e50bc6) (w 0x87405c82e90dca 0x3bac20585c30476 0x12ac57240b9817e 0x8762ae871e817f))))) (q (q (q (q (w 0x300210fc13b17d5 0x8f6174827510f6 0x9d645880751165 0x226a05cc6290171) (w 0x37ec2f0427d83aa 0x24bc03a893a866f 0xfe61778a5c869f 0x14fa20bc655082d)) (q (w 0x130632391111eee 0x1ce22a3c14f0795 0x7b4592460b8ab6 0x1c461ba8b0e8c93) (w 0x189a38ac55b1be1 0x140c30946278956 0x20762c9882c8c27 0x1ab2416c5611d35))) (q (q (w 0x4ec78d46ad84e2 0x40e081857a9137 0x1562216c42d1f95 0x78c28d45598ae2) (w 0x1f630e807c8a37 0x29404e829f0125 0x2763868e188127 0xa7e3708a73184d)) (q (w 0x19b404e918f15e1 0x94128409d8c32 0x854357848b07fa 0x4bc167864b225e) (w 0x11ca04ec619013a 0xb5c7cc42cf890e 0x15ee2bb888a88e7 0x2f6a357c0751251)))) (q (q (q (w 0x222e0ad8159024a 0x1b9c00581410369 0x23a6875832e836b 0x23ae4828075120d) (w 0xc7a476c13d0019 0x2f4219dc33b0672 0x40a4a7c6471852 0x25c3dd8915185e)) (q (w 0x1b1436186e91462 0x142437e86190df2 0x163471e409791ba 0x14c49541038dbe) (w 0x398c755450980ea 0x1eee36486bf0842 0x39c24a9cad51c25 0x4bc30c8647025a))) (q (q (w 0x16ea096c67105ae 0x221442845bb903a 0xe5c421883f0f82 0xda45068248903b) (w 0x77c1b949658432 0x2b0436b8a1686e7 0x3fc07791468daf 0xba4553498785d2)) (q (w 0x263e1d489989317 0x13fc09c84ad134d 0xafc0ce851a9327 0x34c3d387e700be) (w 0xf8c63987690e9a 0x26b44158acb18ce 0x49408d87d50f82 0x218c436835906c2)))))) (q (q (q (q (q (w 0x1bcc04888d910de 0xd1a048c39703d2 0xea464d40d38c3a 0xd661be8dba868f) (w 0x293a1b0c5751459 0x10441e943e38716 0x1f0c7fd800d0286 0xf4e316823505ae)) (q (w 0x102c28dc58b1df1 0x98438788348aeb 0x5c607c81708e1f 0x2fa23d3c3930ed1) (w 0x754616427f84fe 0x109446d4835872a 0x236e7f7873891b3 0x1a5434d82690b59))) (q (q (w 0xd8c22a8ee684d3 0x26b46ef89690e52 0x10ac43788630eb2 0x12fc359849b0dde) (w 0x168440380e315ce 0x232a22ac53b1056 0x2ee22d6c93321f6 0x1104040480785da)) (q (w 0x96c1638c550146 0x169c13390a48103 0x329c6338c991f7e 0x26b44158f4f106e) (w 0x21bc431886d0faa 0xb1e1ce81d913fe 0x1bc2220cdff0e35 0x3d146d34187830e)))) (q (q (q (w 0x265e78f88dc906f 0x237222bc4570bf1 0x16241e1436986d2 0x162608d8d468787) (w 0x185e3138617084d 0x368a313c411171d 0x174a4ccc5c30c4a 0x1a4439845d389ee)) (q (w 0x1a46383883d0dbe 0xde45ea84c50a29 0x1abe02986ae9337 0x348a4bac9f312e9) (w 0x7a46f7856f133a 0x269e0298916933b 0x1dc04f49b19242 0xe961d28aea80ef))) (q (q (w 0x2e124dec51f0019 0x4f428f47518ea2 0x26fe1748ec68a3f 0x26cc374807514d1) (w 0x26cc74c891e9367 0xde45bd8c5c9367 0x1d449649c38df2 0x272e36c8e9e938b)) (q (w 0x2e041c449cf8a1a 0x266c48a89cf13b7 0xde4509499b9d32 0x23744cd891e93cf) (w 0x164446c499b9366 0x245c60288c691b3 0xf9436c835506fe 0x35cc47882d71d3e))))) (q (q (q (q (w 0x26cc457891f1336 0x3a6427e838893d3 0xbea4f5c9151232 0x27ac48c89230a06) (w 0x245a17dc91f13d2 0x140c27e89150bae 0xbec4cd891f1d32 0x23c217dc9e91232)) (q (w 0x246417d85d7803e 0xa8c11f42fb93d2 0x138412483dd009a 0xc0c180820506aa) (w 0x3de407988f105be 0x8fe06a863705ae 0x23c436c839f122d 0x1ddc31b8f790dee))) (q (q (w 0x8fe0e2823f0f66 0x1afc36c8da70a19 0x231c0fb86fd0dee 0xbec4d98637047e) (w 0x138603a8930847f 0x1ece74f8a771432 0x8fe4d9823f115d 0x15bc6be86b315b1)) (q (w 0x14c431b8a089337 0xb5c1ee838b1336 0x24640e2812906f2 0x3de447849e98a06) (w 0x22bc74c881513d2 0x27a4795892293d3 0x26cc17d823f11ba 0x2e0463089ce847f)))) (q (q (q (w 0x8fc37489171462 0x1bba11fc91f1366 0x3e0414c42fb8bb6 0xe9c1498667044a) (w 0x26ce4718c648bb7 0x199c1128c950531 0x2712149c3a70526 0x15542db429980a6)) (q (w 0xa348c8455583ee 0xcee190831f0676 0x2684190828d2301 0x1644759428d85be) (w 0xa644ab45b78dbe 0x10ac09290508533 0x56c24e849b002a 0x37b459581550b52))) (q (q (w 0x77c29d80d71006 0x21944f2886f0ef2 0x1276377886d1056 0xc52333c4530b51) (w 0xde44fc89cd18b6 0x19ce2bb867286f3 0x2322270c4e11279 0xcb2401c8cb00ea)) (q (w 0x24aa49ec04d0096 0x436a4e7c93700ea 0x15dc64080c51966 0x7141c583b31246) (w 0x231c29d83e507ba 0x248a4f4c2d306fa 0x245c3738d1d0ce6 0x231c6b98075038a))))))) (q (q (q (q (q (q (w 0x2efc4f490eb147a 0x19ce48f801f1232 0x129409f888f02e9 0x223e08089b109f6) (w 0x129409f8e2516c9 0x26c45e486e709f6 0x342a4f4c3b30762 0x3411c868514b2)) (q (w 0xcc419686cb05e2 0x26c211cc88f1552 0x24544f482390dce 0x247c11f86731ae6) (w 0x33ec46e4239803e 0x223e68688dc8ce7 0x193c1be8b0b0e41 0xecc49181d30aee))) (q (q (w 0x20ac45449e9a1d6 0x246445786ef10da 0x27ac351892293d7 0xb5c2418c4c8d47) (w 0x21bc3bc8155022e 0x120e4f481d30dde 0x191c69f802b031d 0xdfc41b870b0e12)) (q (w 0x24544638da70af2 0x120c06280dd01aa 0x1a8c29880c711ba 0x247c11c8919115e) (w 0x20ec30040c7803e 0x8e62848936831f 0x2492241c4df1265 0x1abc49a44df8a76)))) (q (q (q (w 0x15e61ab89f48a13 0x57a257c4af084d 0x2cf4832460189fa 0x1abe0df89168d47) (w 0x26f241bcd1304a5 0xecc1ac49bd9946 0x5ee118817a86b3 0x27a617680f70625)) (q (w 0x143a0dfc2f7037d 0x13e4264450f8ace 0xe5469149eb894a 0x27d61ae8db893e7) (w 0x2dfa4fbc7d51d61 0x154c1f54a0183f2 0x281e4768d2e87d7 0x281e50381391a5d))) (q (q (w 0x2742187c30f11b9 0x32745a549d183c6 0x42c0188f1c9427 0x4847dd4031991e) (w 0x19e42c98ab6942b 0x22867cf88a09433 0x373a514cc9111b9 0x245a2b3c5670a6a)) (q (w 0x28c648a8a2b89f2 0x37524f6c9ed0b45 0xbdc3574a3f8e0e 0x82c41c87568d5f) (w 0x20e61ab8aee8eaf 0x6e22e6cb490b99 0x17ac11190930506 0xbce17984ae9493))))) (q (q (q (q (w 0x2e04257c3891229 0x7748a04a4b9712 0x18fc1048854949f 0xe343d342098572) (w 0x21566fd84c88f4f 0x274a2bdc65b0af5 0x77c3c249d38d66 0x2ada3c2c56f0252)) (q (w 0x164c4bb8a5188d2 0x14ec22c49778dbe 0x296662b88dc88b3 0xb1a52dc8e71de9) (w 0x26b442842c78aee 0xe5c43788630f82 0x29762458a8c90a3 0x19d633a8e790e6d))) (q (q (w 0x237207dc0fb11b9 0x164420a496f92de 0xbb446e4415884a 0x217c6eb830085db) (w 0x299e1e583d1050e 0x1a6e3318ca50d35 0x32bc4b485f7158d 0x77406a885e8bef)) (q (w 0x84610888dc94d3 0x237217ac2f705e9 0xc4446e430d861a 0xcd619a88dc8623) (w 0x23721bac37511b9 0xc5446e43138626 0x44e17b8112862b 0x2372077c0ef11b9)))) (q (q (q (w 0x3fc46e40f781ee 0x42e08588dc81ff 0x237210bc21711b9 0xbac46e42e985d2) (w 0xdc61b888dc85d7 0x88210cc21911b9 0xc2c46e422185ee 0xe161c288dc8617)) (q (w 0x23721c1c38311b9 0x294c46e4a6f94de 0x29c658288dc94a7 0x237253acae111b9) (w 0xbdc1a84a77958a 0x29e65a988dc86a3 0x237253dcb8311b9 0x304c46e4a87957a))) (q (q (w 0x2a6660688dc951b 0x237254dcbf711b9 0x2f7c46e4a9f97ba 0x2a9e61888dc954b) (w 0x2372555cc5d11b9 0x32fc46e4aad9966 0x2ae667a88dc956b 0x237255dcced11b9)) (q (w 0x273446e46158c2a 0x1fde3fb88dc939b 0x237254bca9711b9 0x36bc46e4abd9b62) (w 0x290652088dc958b 0x2372563ce7311b9 0x3b5446e49ab9356 0x291652288dc9593)))))) (q (q (q (q (q (w 0x2372505ca0b11b9 0x2ecc46e4acf9ac6 0x2b566c288dc95a3 0x40023dbc7b711b9) (w 0x41a446e4ad985ee 0x2b7e78588dc95bb 0x2372570c2f7201d 0x439446e4ae5a1e2)) (q (w 0x2bbe67288dc95d7 0x2372547ca8f11b9 0xbdc89e4af19ade 0x2a1654288dc95e7) (w 0x237257ac2f720b9 0xbdc4b14af9a18e 0x6560ca88dc92c7 0x2372582cbd511b9))) (q (q (w 0x43bc46e45818b02 0x293652688dc9613 0x2372504ca0911b9 0x5ac46e416982d2) (w 0x2c2e75788dc82d7 0x2372587cbab11b9 0x203446e46118c22 0x28de51b88dc901b)) (q (w 0x354a58ac2f721b5 0x43c46e4b1f85ee 0x2c9617b8e1c821f 0x2302388c71111b9) (w 0xadc46e48c185ee 0x2ca677688dc856f 0x2372290c52111b9 0xbdc5e24127824e)))) (q (q (q (w 0x1cee39d88dc966b 0x237251cca3911b9 0x3f8446e423d847a 0x43617b810c9673) (w 0x237205cc0b911b9 0x259446e42f79316 0x262e68f88dc92cb 0x23724c3c98711b9)) (q (w 0x279c46e49bf937e 0x27a64f488dc93cf 0x237259eccbd11b9 0x266446e4807900e) (w 0xde61bc88dc9333 0x23724e1c9c311b9 0x2a4c7b740318062 0x1aec58b48dd87de))) (q (q (w 0x540098a93897a 0x24941da8a0e802b 0x2cfe16f8e02941f 0x18840588ccb22f5) (w 0x25a4432896b13ca 0x198c330872d0d62 0x2d0643189ad0e5e 0x2d2e2df865b0b95)) (q (w 0x21940729123060d 0x3c425a7c86f0eb2 0x252206bc0d7038e 0x1c1c39f494997ce) (w 0x2dcc2134b518dba 0x2d66368830e96a7 0x21520c6c5270319 0x1d2a293c4f7094a))))) (q (q (q (q (w 0x202439048558ade 0x2d5e0808b5696c7 0x24925b5cf2510fd 0x29b41874b6f876a) (w 0x24bc4da89c296e3 0x1c342c887349387 0x40fc1894b738dbe 0x2f444a784430d96)) (q (w 0x3e9a4a7ca6d144a 0x2dde6e48feb1ca2 0x2b52228c4510621 0x1b141884ad583f6) (w 0x16ee2c685ba96f7 0x2dfe2bb83a91fb9 0x424a5b4c1cd16d1 0x1d64106912106ba))) (q (q (w 0xb7c1af8d229707 0x2e1e5bd86f8970b 0x42825c5ca4b1275 0x196c3de87f3107e) (w 0x197a3dec39715c6 0x3aec7708b870d86 0x1e9c4c04b879436 0x2d0c13886a68f4f)) (q (w 0x26061c28ace8d4f 0xa461488295030d 0x23d214ac2c70ddd 0x109a567c1230242) (w 0x335454344a7894e 0x554111875a9687 0x25e44d689ee8eb7 0x20ec5ba84da93df)))) (q (q (q (w 0x15b432e840312f2 0x15bc32d89ee89b7 0x27be2bb8c988cbb 0x157c1bf81f3135d) (w 0x2dd616386f2935f 0x2e461ca81331709 0x2d7a5cbc6d50e71 0x25cc1c24b5f86ae)) (q (w 0x1ca486a86b506aa 0x2e661aa8e6c92e7 0x1ce224bc4970979 0x1e725cdc6df0b1a) (w 0xe6c87c4ba391ce 0x2eae1328ac0974b 0x178c1f382051525 0x1fb2549c0dd0bc2))) (q (q (w 0x3e948504a5b94b6 0x26b441d865b0d36 0x1a6e435885710c6 0x13ac2d987bb06a5) (w 0x1f842e543538d92 0x33a4395876b0d62 0x329414290a089d7 0x12b40a084f48b97)) (q (w 0x10c4d047bb8dce 0xe5c7534bb395a6 0x12fc21583c6976b 0x10ae5818312878f) (w 0x426483082b30645 0x2374533803700c2 0x37411b8cb521be 0x21bc3ac87790faa)))))))) (q (q (q (q (q (q (q (w 0x20ac63c886513ca 0xace0f486ef10da 0x2da2191c0e511b9 0x155c53048dd8a76) (w 0x1bc45218a1694c3 0x71c3e0833a9487 0x290c6f2887710de 0xcee16f81210de2)) (q (w 0x1ec2533cbe107b9 0xc5c56781c506aa 0x88c16082ae9607 0x1dc41c5897b0642) (w 0x1c2c130815512fa 0xb066e4871d0ca6 0x11bc2368acf1606 0x71416f83170b16))) (q (q (w 0xb02236c5531e96 0xaba160c55305be 0xf541ec8c1d0eb6 0xb7c18b8acf0582) (w 0x2cd427642af838a 0x117c1578feb0583 0x11b42d9846508c6 0x154c7a581f71c56)) (q (w 0x2c0c38e42af818a 0xabc0b186c9094a 0x154c7a58421018a 0x11960e287b0855f) (w 0x354472805311a9 0xd545c4846508db 0x1b24252871d159e 0x3d2c0fb82af0996)))) (q (q (q (w 0xabe2a98e2b062e 0x3c441d48ed712b5 0x7dc567846d12fa 0x140c2a98e2b038a) (w 0x119615784f7062e 0xe2c2c78e870b71 0x23546c18d0112b6 0x140c27b85531276)) (q (w 0x13dc4d38465055e 0xe041574465855e 0xe04315893a8703 0x140c27b84651b6a) (w 0x117c16042af855e 0x13dc2aa85b30996 0x22cc2c58feb094a 0xabc5c488bd00a6))) (q (q (w 0x12ba157c5531c56 0x22bc15782c18052 0x117e5c088bc8703 0x3da2232cb81122d) (w 0x24c41c587070b1e 0xe041578d831a02 0x2e0472a89251006 0x11b649082af13b6)) (q (w 0x3e64239866f17f1 0x11b22aac619025e 0xabc48a80dd0676 0x16e22c7c3c10702) (w 0x156c0fb81cf0912 0x20f44918ad91632 0xe242c5858f0aaa 0xabc1c0846d122a))))) (q (q (q (q (w 0x2747cc42af862e 0x163463d87b512ce 0x12cc17d89230e0e 0x292c4908075122e) (w 0x3e642398f5a813b 0x13dc0af833d084e 0x18640298917094a 0x274457433d88e2)) (q (w 0x245403a89170052 0x2fa04ec2af067a 0x1eca19ece7f06a2 0xe0631b8b89076a) (w 0x259c69888591be5 0xe041a78bc90c56 0x2e2c1578fef0832 0x1c542c384268703))) (q (q (w 0x73c46a88a31ec2 0x24bc1578b19038e 0x11b61c08029117a 0x11ce2c6896718f5) (w 0x1064239846d12b5 0x11b61c082af1fde 0x3d6c35586030311 0x43459a8e8b0c9a)) (q (w 0x21a41bf82c9084e 0x13dc5bb8bc902be 0x3fbc2368feb094a 0x13741c08029055e) (w 0x2bd445841898702 0x1c841aa8ddf2006 0x1d642ab864d1ec2 0x62404e86f110de)))) (q (q (q (w 0xe0671b89308593 0xf0e21388b10786 0x27406e83c10675 0xf0c45781890677) (w 0x1bc443787c10592 0xb040c4809d055e 0x174c34f84268593 0xa9c4b1446d89ee)) (q (w 0x34fc13080710d56 0xdfc1ec810d199a 0x57c744848f06da 0x13dc5bb846d10d2) (w 0x245c7d38feb094a 0x154c02984191bd6 0x62615781890592 0x109c7b9835510f1))) (q (q (w 0x13dc434815f018a 0x2741578fa7094a 0x2e244908053122e 0x24bc58c895a8593) (w 0x11cc5c081c507b3 0x2482236c557082e 0xabc23684270c02 0x2d8c4048bba88db)) (q (w 0x11b40c4885b08e6 0x122616482af1fde 0x123679e848d0cad 0x123432891030e39) (w 0x55c1f0805b17c2 0x1ddc16a909d06fe 0x71c3df88a311aa 0x256c1ec8e37039e)))))) (q (q (q (q (q (w 0x24bc06e81210912 0x62415783171fde 0x117c5c082c908da 0x73c19d88ae839f) (w 0x105c23983808677 0x22bc19d8fef0786 0x73c378886f0f82 0xe24164809d055e)) (q (w 0x145204ec2c9122a 0xabc04e8fef03fa 0xb06160809c839f 0xb4443480f115d1) (w 0x3a2c24a827b094e 0x14141f585bd16ae 0xdb41bf8c1d0582 0x2740fe8fef039e))) (q (q (w 0x283a04ec2af0312 0x2c141ef8a7b1436 0xa40fe838915ca 0x423a078c09d14da) (w 0x140c4d841cf88c6 0x2ddc3268a2502c6 0x29043648a6d1b92 0x9ee48a809d0aa6)) (q (w 0x22cc7cc8acf1e11 0x2c2406283ed1276 0x265c0b281c51712 0x2742a980f1062e) (w 0x320b2c27b122a 0x13dc7b9873b0c2e 0x1b240b28fa71fd6 0x24542a98a410d7e)))) (q (q (q (w 0xd4a0b2c09d14da 0x1b2435f858b0d32 0x37946378d6684f7 0x21bc43187c1135a) (w 0x24847cc88af0de2 0x194421f85b30aca 0x25240e281f7084e 0x1c844e680f102ca)) (q (w 0x9ec619809d14da 0x2e045368a410e42 0x2dc213dc15f013a 0x85c18a42af85da) (w 0xb265898de48583 0xb4630c880d0aa9 0x248416882c9115d 0x155c2138997038a))) (q (q (w 0x29b40af827b0ab6 0x59404e8b810966 0x3794457427b81e2 0x2bf412786191242) (w 0x2964506810f00e2 0x524365870b0e22 0x16c45848a41018a 0x265c0e281f703fe)) (q (w 0x2745c084b314da 0x245c13d80f102ca 0x424a038c16500ea 0x2ecc7e2409d9766) (w 0x1c747b98ee481e3 0x1c72087c5531bf2 0x5263838d9515c2 0x1c720b2cf651925))))) (q (q (q (q (w 0x320fbc71b18fe 0x9d2035c06b00ca 0x26220ffc4d300a6 0x196c41d89ad2142) (w 0x9ee2e1912c84eb 0x2592164c53b114d 0xb463148369160e 0x16a219dc4e721fd)) (q (w 0x22621a9c47f03c2 0x158a1c0c89700ea 0x23d21e1c421084a 0x34a21ecc071003e) (w 0x18ec41443df93a6 0x36fc39543e1934a 0x2b14268896e882f 0x11b606e8a648843))) (q (q (w 0x3fc239ca6d0629 0x2af41bc447f842e 0xabe07782ae86f3 0x11fe23f8489801a) (w 0x29b44e6844913f1 0x1236367830e8893 0x24640fe84ff1fcd 0x11fe48b847f027a)) (q (w 0x123e07782ed0621 0x231a253cb231141 0x139e49184d196d2 0x18c1df80890101) (w 0x3aca031c1f9000e 0x5741e184271d2a 0x5a44e684492256 0x1b7c5688a4d2266)))) (q (q (q (w 0x18644068f988103 0x16a441388670dd6 0xb447cc4089894e 0x2241ba8d970ce2) (w 0x166c0404089894e 0x4ba040c47f122e 0x15dc6c98619143e 0x24544918cc9001a)) (q (w 0xb5c15786890782 0x7142cd8ad10c22 0x223a0b4c21713ce 0xc3415186cb05d6) (w 0x29b41ee8169048e 0x5a616b808108fe 0x5a403680670911 0xb4607d858082d3))) (q (q (w 0xb04006813d1e5d 0x24521bac2af14da 0x14c416883bf96f2 0xefa168c59b15a2) (w 0xb440f7859b15a2 0x166c568808885a3 0xb440e281f90113 0x3ec70880888913)) (q (w 0x21b441584e68113 0x18c1b48f990dd6 0x29b404482d507b6 0xabc07f800d01f6) (w 0x3fc006813d0a42 0xb44157848906ea 0x11fc48b808102d2 0x20636c86fa80c7))))))) (q (q (q (q (w 0x356c49040898a02 0x18e48b806302d3 0xc92157c13f1535 0x356439f42d19a1e) (w 0x7e60fc907a864b 0x13c2160c0ff0581 0x4f40ba804f16b2 0xdd6365830e86d3)) (q (w 0x259c1308be507b9 0x11fe2b8892687b7 0xbac1ba8a0b07b5 0x122618a821116e2) (w 0x270a273c40f00c5 0x18c03a84e715a2 0x13c60fe8b0489cf 0x8c00644e789ce))) (q (q (w 0x139a011cd9902f2 0x4cc4cd452193ce 0xe2c20788ff128a 0x248c38e83dd0a62) (w 0xbac1748d1b00ea 0x14840e284e706ea 0x3a7c5b880630912 0x29b427884e71416)) (q (w 0x18e0318075143a 0x363a10fc2e9043d 0x122628080f30272 0x1d4273cd5b122d) (w 0x1486622871889e3 0x299a2aac9b907fd 0x155e38b86570596 0xdb460e82211b85)))) (q (q (w 0x1ee42ab871b06fa 0x15742aa84cd0202 0x18c6de917d0a42 0x1afc51a85071ab6) (w 0x245475d86d50d86 0x3af4478410189e2 0x3409e86df1c9a 0xcb41d88ef28443)) (q (w 0x165c3c1852b11e2 0x88471e8e4d1c3e 0x3409e817703fa 0x1b9c47842219fe2) (w 0x11144d242218442 0x404490437d884e 0x17642ef824c899b 0x278c7191a7e)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,25389360799403214108672004),(4,1013422626637553797),(8,1261025489527685125),(10,841892317138354110433968857093),(15,15101075639),(17,7969736621752241520786),(20,123709488111769),(24,990910679572586548),(35,2619698896935045136423),(40,13825794191),(41,14295179351),(43,126457663250599),(49,12953264180),(53,9799082121),(56,15101075511),(57,1130522268155822230),(58,712789),(59,62870636581019528467644549),(62,3992214526894595767931420418098451497250603012),(63,38387195238940657437827097),(64,136904567357655),(66,66527433515093),(68,136904567349401),(72,314473343821889584590173216793),(73,62871743399174749788635270),(75,136904298405940),(78,6287799535640522323066149486821415),(83,25388475337674377253666820),(84,3468280650071422443539),(85,28715161434176124608938005),(88,7748761920290473498058605715767332),(90,572010483352510493),(91,98417364869254),(92,127008962437172),(93,74356059205299441707139247),(95,1108009767845683378),(96,1720444884832100399),(99,106115153993840),(101,1824004580007124998),(103,53175367506875337320618076055888175129),(105,544994935452770372),(107,544982286102372374),(111,8818588598565124472968),(112,28412966809682178847457300),(115,1080990369707925609),(116,1720444882952609847),(117,13208337187768711176199),(119,84122639949876),(120,6287799535640411633590659214098436),(121,2040039),(122,117108525670534),(123,117107988783156),(125,86321931657268),(127,84122639835188),(128,16711688345),(129,9408852906269715611783),(130,127558718603437),(132,6973441283542319898656),(133,117107988668468),(134,702645114753835061),(135,1026944424595857596),(136,71939609662750368669941926),(137,7822122130718134927413),(138,1080995317645107374),(142,8486430124843791212694),(147,140204444147764),(150,1035945025236574313),(151,126459139006569),(152,9076811516241478590662),(154,1085493418774929601),(163,117659959230615),(164,5172623587974540035250940212903989),(165,36573843258877928318148633),(168,84627943612266493228793864),(175,123709756735703),(176,8560320698774942154901),(177,8412728726289265606860),(178,38387896287281850947977286),(179,140204444410009),(180,14429659256),(181,9113736533434378256436),(184,65287897924442826694860933),(189,9076883579334148505775),(190,945851479941213921694813511790),(194,9224371956933029240979),(195,4464580474287509905446),(196,1085491218206875701),(198,121508518396059),(199,1022658462396072986221040287822),(201,762659319474213650280048918532),(202,125906699345972),(203,36573843384974869593858077),(204,123323420617480157859676189),(205,609136020865042665324292497545),(206,14093884491595690663998),(207,8560329707621518287023),(208,3320765255821773955076),(209,62870636581025026227159176),(213,4464580475936777347097),(214,1085494519158989007),(215,1842034374364053553),(216,995401077208121372),(217,9408884439714182652111),(218,69521425950599287018021011),(220,628947897750361596845895303334),(223,127003794268213),(228,28412966787176825094217735),(231,9076843046387410673871),(245,11806425167262682431505),(251,1126031863540318380),(252,7969862718693315846279),(255,83571004596248),(260,34156213151735781605679149),(262,93090977751907603291717638),(264,11611185204),(267,11074052148),(268,15369281588),(270,1126029663510569148),(271,1040432129505288244),(272,4381532852988701921359624315895862),(283,10330559516384881221654),(284,126458199482470),(285,8560329705974398378119),(286,9076662876008936013876),(287,16711688304),(297,122113314269304000203890720),(298,75566755925857045728084122),(300,12986944727638283509792),(303,140202833797310),(308,7464206541841990534447508020903952),(310,6530692394827060314144),(311,9372031484513433788581),(312,12819341489),(313,72238003618342918676676640),(314,124826276857169123924754470),(317,132506655170733),(318,1008885487811174433),(319,130302598029444),(326,6287802010311564384735479185162244),(328,4464612022574645682223),(329,1052364497245899770231578312751),(330,69827109331009),(331,1085495065290506376),(332,136355548889175),(333,1035927981732978822),(335,1148550411030290604),(342,131957436235919),(343,9076766458802043297844),(345,37364140714160592449822041957582184627000043806745),(347,120957957349428),(352,103364361756724),(355,1697926886628008001),(356,5756068751473296187416),(359,72846562295392469364818062),(360,13245041498340280549398),(365,572023679639543833),(370,2454332512987560175262018752946198),(371,105565935550637),(372,12282388532),(373,12550823988),(374,12013690932),(377,9076816011044274528403),(378,837769598262722613),(379,968374536339898420),(380,36573843258872979374972948),(381,572023676820955161),(388,4685968444562810036279),(389,103914923008052),(390,103366039732276),(391,103366039601204),(392,97867541938228),(393,846774597487591476),(394,103365100077108),(396,1720444884026376243),(401,12545173134338767101957),(402,631424986976103888760514003078),(403,140203907539151),(404,74357129229051205103542439),(406,104465886920854),(410,1107989974219931700),(411,71335183677961896652873934),(413,631414407583770546413858341030),(414,74357276848051338073260085),(417,4464621008333423632416),(419,1396185707164614681),(423,136353804877944),(424,100067571884085),(425,12987016787981905403921),(428,140200686051501),(432,29319956412394514099322924),(435,2250764014361342476316),(436,609131789255612997773428842548),(437,963875881494577216),(439,10268852361),(440,12685107252),(441,36573843402988166981034006),(442,138001326964788),(443,841828244254526122352854663188),(444,9408947488457483255860),(446,1148538865889951941),(448,117661972430864),(449,12684992564),(450,12684861492),(452,1753173),(463,84628017354219986402648089),(464,1720444884026351671),(466,30829932937645752548663300),(470,115461677011617815458734142),(474,8523538487),(479,116558702321757),(481,1008927826794635420),(482,1032472219045714252643984113670),(483,6896712539471997919559463507009556),(486,788221205261983880),(489,1085494518219284663),(491,38387564200851427920756801),(492,123709421002838),(493,77078245480461088486539436),(495,314470019017617731374547206164),(496,5172559176704674681664688848764960),(497,1107986123714617407),(501,8855464099805180633248),(502,16644743255),(504,1459212463857246217),(508,860288146155643045),(516,6490650874821122007319212233850909),(519,8120885332),(522,9408947489558740271319),(523,314473646385444452012183388222),(524,132505916678317),(526,6896266878942124191754822730432516),(527,224306412503116),(528,75263528333258758529654836),(529,314470925933374897526504087590),(533,841856052795360005665344487476),(534,3431499767861364768796),(535,111225344864159681483481136),(537,1459226208289464324),(540,126941195970631135958433804),(541,1044961022799651021),(544,9224457534121304514753),(547,991319),(548,140201491439668),(550,123160269340877),(552,67103352950434544265363508),(554,8701468193310130233541125275557917),(555,108202919607636519910367311),(556,544988887534706717),(557,1441187619047645213),(558,140202967949502),(559,1013428123859877912),(562,16711950422),(565,116560447070262),(566,25691887514817985297719318),(568,15101239416),(569,106113879146548),(574,117661972742198),(575,1008922871139590228),(577,123159664599136),(580,136903627317395),(582,124807187431476),(583,90170222338100),(585,4021840609816753848364),(587,1531339877487509524),(588,118761551274131),(590,4464548961734501834777),(591,12618036868861837647879),(592,111225344864159682825822285),(593,15052948535398095282194),(595,131951059804241),(599,1753300),(600,1062190940680720776838831611925),(603,140203907670209),(604,140201625657527),(608,1085494519159038164),(609,75264524646615216929054933),(614,12953264248),(616,1585352839265001564),(618,1022593785491953435013056020567),(619,7969817682696907849860),(621,124825760307802113252712527),(622,136905372737751),(623,7896161280001246412829),(624,139652339761278),(627,16711360598),(628,14966907031),(629,520010942184143745065625499635463871643692),(630,999917878962077846),(632,9224362937085833838724),(633,453124442237842974866498371671),(644,125358687854692),(647,1540284404982276118),(650,120959232606368),(653,8302003220901925413017),(655,8523368657784918974599),(656,75566719190011379820699858),(657,126035018123768025208995866),(659,69219305198682468769243342),(660,140202699579596),(662,9408961005855918506158),(671,132506655170724),(672,1567305453124878364),(673,140203706294487),(675,96716463925156080141918229),(676,1013431426489106636),(677,8486470664936548933766),(684,3579082729298288107545),(691,3579078225696647258134),(693,1585320401255964704),(698,8523409190181364228249),(700,11363577191111498047513),(701,38387564200849227957854240),(703,140203907653820),(705,1787975784867209222),(708,51509674068472335329081600336944357380),(714,3468379737512246435893),(716,1531274456545263635),(725,299615644059822122798770552857),(726,129665559258870089339551829),(731,1148538315999994006),(733,9408852906269715587232),(736,224307217989731),(741,945894393560854487196821233711),(742,1148544912868360385),(743,126034501659974902866935813),(746,10330352335408188260359),(747,15101075510),(749,8620910540316525224013882622099503),(755,1031448573777649828),(758,1148553161084772573),(759,4686017987455434006553),(760,123323420617480157725892640),(762,38387859393794253418905662),(763,7748727257969004541000388197204007),(767,628947897750361596845895565510),(770,7637744768020833730696),(771,10330613577174004998166),(772,619042261483807790925434208406),(773,1148553160011006109),(777,9187491975735597891741),(778,1026939476591665204),(785,945889557857517472536567668761),(787,631419243840523382536120090759),(791,933476915841682148304714448951),(792,136905708413157),(800,4132561619849797025836),(801,15384967400829850394653),(802,886461786031288140784654999584),(804,8117414155484079988869),(814,124826276857168573766492182),(815,8597155632980245651604),(819,12986944729288356257824),(820,1121528263711826068),(821,1013398437112578076),(824,131956831363177),(825,959372835784204340),(826,77078245480487479987011759),(827,1950091627691679780),(834,9076667379610174193814),(835,1076479072627450006),(837,819740900598399009),(838,314473343563590142557753122836),(840,77077876473541813278875836),(841,2576145827361974932342054689685536),(844,8523409190731657134287),(845,113945944480637461352546351),(848,1396220891536728086),(849,240180014953544966570481205268),(851,77078097884015242906501309),(852,8892402629997059768496),(854,1085495067505320125),(855,127007955550261),(862,1878068121400131634),(875,93089317490890625937285126),(890,1121522216397873340),(893,136905708314840),(898,8560329707622524969126),(903,77077544414123640489361580),(905,9076811514592278274198),(915,5152266893807543788071336395907125),(920,5172633493308612027640250415694012),(924,140204243140828),(926,106115154288785),(928,213856219611140),(929,314470926228473254314601037868),(930,216055242866692),(931,218254266122244),(932,13023838211936405069853),(933,124826276857169123925016614),(934,222652312633348),(935,224851335888900),(936,945894393560867997995703713862),(937,72846488539946318780932272),(938,2629753),(939,257522056684557133011377881093),(940,3547445),(942,81073589989720068),(944,3252489),(945,3350793),(946,3350799),(947,3547409),(948,213858904293420),(949,216057927548972),(950,1387137825576951828),(951,12987079838376621506589),(954,3449113),(955,3514649),(956,3547417),(957,9372026958920956649616),(958,3318043),(959,3350811),(960,206716307120229),(961,1144037465621504206),(962,314470019017608721424500105241),(963,3547423),(965,3219749),(966,3252517),(969,3252519),(970,8449622214436684669076),(971,3350823),(972,213861052039244),(973,216060075294796),(974,217707194990636),(975,132506520658097),(976,222105241501740),(977,224854020571180),(978,222657145061452),(979,30225543850852327656562692),(981,277313379838514083846355468292),(986,9408965503407695257793),(987,117107988676660),(988,117108257235078),(989,999917328065290387),(990,314470925970277376929588224038),(992,3547447),(993,118209782268051),(994,2361457992901016780828),(996,1040435979809554582),(1002,3547457),(1003,3252549),(1005,3252551),(1006,3318085),(1007,140202498056375),(1009,3318087),(1010,3318097),(1011,4464580457792821952520),(1012,1085491219684565152),(1013,6715317487940734992405),(1014,217709342736460),(1015,3318109),(1016,945885024385765984069441142860),(1017,314473646274736963220564008998),(1018,1387163114612752404),(1019,131404324462644),(1020,36573843402994766131363865),(1022,4686017987456105054240),(1023,762589200042650530362150666244),(1024,8892344074404938571936),(1025,117661972529180),(1026,762641190346958535041931976724),(1027,103364361871412),(1028,140203236270269),(1029,34155954870289456265691158),(1031,3449175),(1032,111225344864159682556985361),(1033,3514711),(1034,1736791),(1035,911231467998003576728762228781),(1036,1148524019664003225),(1037,7748474768760792842387),(1038,13245334262553636167702),(1039,9076798001594171441305),(1040,1044962122311188663),(1044,279807698323500492044639010848),(1045,3514721),(1046,112712425521309),(1048,124826276857169123924820030),(1050,4464621029774571528209),(1051,6490685544094246522600269032103968),(1052,19647332230744382502076436),(1053,3383655),(1054,1148543813490958529),(1055,3481959),(1058,11437661439067005837365),(1059,2398360480549699772420),(1060,4686017987458252898333),(1061,1585336894332993561),(1062,17114562733),(1063,13208765033582005379170),(1064,13909417049207180025878),(1066,1022576860013929463193937829926),(1067,3481969),(1069,9408920467961378693326),(1070,13577312604388730724400),(1071,96725429056282854917668884),(1072,1126031863540580556),(1075,3449209),(1080,139653010940109),(1081,4686017987458252800032),(1082,84122438541446),(1083,4464580473187864035348),(1084,4464580473187998277652),(1085,1148518522240204950),(1086,3137905),(1087,4464580475937247166496),(1093,123622995615113317506555912),(1095,1126032410477445172),(1096,9371972933319761895556),(1097,1121518367771648213),(1101,7969961814378463568007),(1106,1720444884026638383),(1108,1585336894333091865),(1116,123710025162956),(1120,1144041305388277813),(1132,9408947495057036632279),(1133,1148553160011006158),(1134,1585336894333034525),(1135,10134659209),(1136,860291443818004616),(1137,84629271732816998652125189),(1139,218254736023556),(1140,9076667379610442629286),(1141,117661972824128),(1142,968358042658816132),(1182,104465886683271),(1191,8892362084403857621044),(1193,1126029663510315165),(1198,1441187618913443869),(1199,12618036870511105556559),(1200,9076653868810755031091),(1203,140200686117036),(1204,1720444882952806462),(1205,3416421),(1206,122113314206227216940310560),(1208,16577822940),(1209,63476884365261852901275314015701737497),(1210,4464494904795078238233),(1211,1148536666665402575),(1212,3383639),(1213,3383607),(1214,18740379584583234373206036),(1215,382841706145816601),(1216,97867072217140),(1217,10201260055),(1218,1071984270166614182),(1219,9076694401206528942132),(1221,137999716352052),(1222,572023677492101152),(1223,14094708658023879335958),(1224,36573843258872980180303901),(1225,1148541614467260563),(1226,38387564029689350561570836),(1228,1085494519158644788),(1229,38386973855493774584840214),(1230,2576106206327918440218564071989270),(1231,1062970472835752084),(1232,1396149973036736534),(1233,1396163717401862197),(1234,17114693852),(1235,14363041913),(1236,7822243731756700311687),(1237,84122639843380),(1238,3383679),(1239,959372834039275653),(1241,983009020464324755268556759063),(1242,119307280253012),(1243,119305065365528),(1245,14093884491596093382721),(1246,69823436044574058253271172),(1247,959367336950964276),(1248,17114562748),(1250,131955623329879),(1251,38385793119740276307787796),(1252,140203907653852),(1253,16712081623),(1254,140202498072628),(1255,126458200227942),(1256,29319587432472646057697300),(1258,314473646385412920766806753312),(1259,100617327526020),(1260,55011880748640302321287221),(1262,1855536379099480096),(1263,119307280056406),(1264,272378244514564324466885181462),(1265,557138912105304182961383907381),(1266,3416405),(1268,959370085729984564),(1269,1121517267924459716),(1270,38387453493361539474243616),(1271,210015244525627),(1272,8892344074404938121361),(1273,2398346975799809409046),(1274,2576145827663652890331965334962229),(1275,1950111969327956028),(1276,17114693820),(1277,14093884496543291547703),(1278,314465182133603519358027694100),(1279,544971293200875552),(1280,1148524020469276817),(1281,38386973832963681350451225),(1282,38387453479834795660148768),(1283,8523395679932774555780),(1284,1121523865329606708),(1288,544965795038658580),(1289,21103786620222760761853058180589027350),(1290,1261043633482833928),(1291,1387138925356941332),(1292,1148553160413601999),(1293,117108257234996),(1296,136904768684215),(1297,9150274193224595308596),(1298,132506520879292),(1299,15839232179),(1300,14295474228),(1301,136903762026582),(1302,3320765255823988736044),(1303,16711876823),(1304,136903760986196),(1305,118209782366343),(1306,136903493345433),(1307,10537295924),(1308,117110606028852),(1309,38385793119740276106379296),(1310,132504104714428),(1311,140202699505852),(1313,4464580470439084851220),(1314,990910129816936500),(1315,1148522370866495638),(1316,42207978933214922353553953089818779654),(1317,2040033),(1319,702640711069343769),(1320,1148553159809556679),(1321,137453718708276),(1322,120958896971950),(1323,14093884491596093440062),(1324,103366039478324),(1325,693273625708788661309315162116),(1326,1085491220154351821),(1327,3416373),(1328,132506252320956),(1329,132504910004381),(1330,18135842874288826065534996),(1332,96725429056282854917644313),(1333,108203030288100962167349295),(1334,12953559092),(1335,100615851245620),(1336,103366375276596),(1337,140200551833772),(1338,100615851122740),(1339,100616321007668),(1340,968391031027605556),(1341,11879686196),(1342,7969817686545802666135),(1343,4686017987456105152544),(1344,4464580475937112907805),(1345,4464580475937247068192),(1346,1148539963656527924),(1347,12685000756),(1348,116010759012502),(1349,999920078253867162),(1350,140200417615924),(1351,1148518521434718260),(1352,14832746653),(1353,6896781907640951416353291023851545),(1354,17114800344),(1355,137454054252596),(1356,1148518521837371444),(1357,1107986125392363572),(1358,1387176308752285716),(1359,124807187562548),(1360,100061396803607),(1361,1085497268139327661),(1362,124805576818740),(1363,100615247142964),(1364,100615582834820),(1365,1112521064658206772),(1366,106115154214964),(1367,215421214167891416914290016281),(1368,7969714102104837128325),(1369,572007186294120473),(1370,106115154346036),(1371,140204243271902),(1372,1148550411030290484),(1373,140203907194932),(1374,1148553161084510260),(1375,8892393607403165581487),(1376,1387141674270367780),(1377,3689754181594427990020),(1379,968358592548855860),(1380,125906363514932),(1381,11806488200064608370720),(1382,1044961022799618212),(1385,1396149973036736550),(1386,8302007694811181654068),(1387,16712007863),(1389,9408947493407299444926),(1390,135802303840308),(1391,1031424930250530868),(1393,11437553318590417379366),(1395,12544222866021097578525),(1397,100615851286580),(1398,140202498072733),(1399,9408659185504235192348),(1400,9372053975568166846516),(1401,8264825944947502260245),(1403,34156213156237184156049425),(1404,5608481308422950846488),(1405,137453651853469),(1407,9076816018191838306482),(1408,572023677492043805),(1413,9408839376775712768052),(1414,15503515702),(1415,90170490822708),(1416,130307497607374),(1417,85772108210197),(1418,85767611654165),(1419,11363577184513824161817),(1421,136904768676053),(1422,515045322516465967765447049350),(1423,41543364900656515875497789603230171189),(1424,4685909890619016650777),(1425,79172421296209),(1426,7084410015748688412725),(1427,1265547233580154912),(1428,132505916522548),(1429,12986944728738130296861),(1430,864776896871931929),(1431,1720444882952634419),(1432,75566719190002582183968928),(1433,12986944728738600034329),(1434,5756068781163868618805),(1435,129757607592124),(1436,86321663098932),(1437,1396146124410372121),(1438,140203571814452),(1439,11363577188362450542621),(1440,513166913265659655461827211709876946812981),(1441,72846488539933675336736820),(1442,140204243017918),(1443,121510330745036),(1444,14832804046),(1445,7261909813400476285068477719035982),(1446,139652338819167),(1447,1697903792789823493),(1448,1148548762367148222),(1449,8892402627797298299056),(1450,1585320400987488321),(1453,1121531562716471449),(1454,136904768675993),(1455,1387144423317872660),(1456,1396151622304178214),(1458,999917329071923353),(1459,1044962122512638085),(1460,1585336894333091869),(1461,619041354383159785736951545888),(1462,19647258394216945212899348),(1463,963886877013344311),(1464,106114818670644),(1465,140203706245335),(1466,572023680109649985),(1467,1085491219684565180),(1469,135800693096500),(1470,7822122132367738052740),(1471,38387564200851428121960486),(1472,16711950551),(1473,589386009192413587706524269546141305159686),(1474,19647332212729982784610326),(1475,1121515068766494772),(1476,16711950549),(1478,117657945956485),(1479,77077544414117043620905126),(1480,3210026233041367859229),(1481,972895730301067411),(1482,968374535333134468),(1483,140204444467420),(1484,1441255793130741785),(1485,140202833838295),(1486,1107994922022486151),(1487,1144046262788087982),(1488,38387490413869084560539692),(1489,2140029502324100751364),(1490,14093884491595489222703),(1491,972869339471618183),(1492,869295345208918173),(1493,11363464595622852960301),(1494,8892344072205848141984),(1495,63477573991950504935607605853692813374),(1496,125908846755997),(1497,1396149973036736519),(1498,96718751479049958212427805),(1499,123709889871900),(1502,1148550409889439901),(1505,1860039978256965687),(1508,132505916678318),(1509,1148544911525994674),(1511,1000348642757232654570198564870),(1512,137455128584380),(1513,8855473099851636269140),(1516,8560320698771720708229),(1521,9408947485158881575094),(1526,1144019871287713966),(1530,140200014921903),(1534,13208364209916567396390),(1538,29319661129369800717606937),(1539,7748766888976957276835357435682910),(1541,232759023736076107085114449942),(1543,13208413748962578186278),(1547,7121298999746992775313),(1549,314470019275912684102266372134),(1550,12953559214),(1551,139650191073343),(1555,9408947495606255337644),(1558,36574175475913290428973073),(1561,132507057733838),(1564,125352446664809),(1566,100616522317956),(1568,8892344075504718643407),(1569,12214345791),(1577,1396214294936739865),(1580,3136320334185749331972),(1583,15384967400829514850324),(1584,16711868629),(1585,140204243140798),(1586,1787959290313760772),(1587,1720444883154198590),(1588,1837530776884428881),(1591,14094708658023879335961),(1592,4685909893919564873760),(1594,1396149973036507155),(1596,12987079838376621940768),(1597,140202632470718),(1598,1261054627055607827),(1601,1148540514956067020),(1603,29319587351400703724855321),(1604,1819487788119474205),(1605,1720444884026662967),(1606,17114439868),(1610,14094708658021262041135),(1611,12987016787981436035104),(1613,1396149973036711961),(1615,1148550408815698077),(1616,9408965508355497582782),(1617,118209782145156),(1620,13208337187766832357414),(1624,886471457437845056170932953120),(1626,544953148775759880),(1627,4464580457792821968904),(1629,972865490711134353),(1632,13134550210374026240036),(1639,13208337187768912502791),(1640,990910129817288852),(1643,115465402853049207104331808),(1644,108312969494662),(1647,115465402853036562720612384),(1648,14094442976435948740702),(1649,972895727079120967),(1651,1441187618108071968),(1652,1720444884026376251),(1655,179776191578188),(1659,45639348046437997980360724),(1660,15827729787694776238094),(1663,7261652348774667755357265938145318),(1665,8412688192243149996164),(1667,1022608294668062850242652594198),(1672,1616826354777866278),(1673,1824027674583752780),(1674,1783495277937418316),(1675,1121517267924459668),(1676,1585388571379613728),(1678,1148553161084510397),(1681,19647332235249081641074710),(1682,107598382910851810973065293),(1683,1148549861677170860),(1686,9408920467961177366734),(1688,140203907522765),(1690,175926222905361),(1693,15385134050510751096882),(1695,130307430326404),(1696,1468220762757849127),(1698,11437445232199360462895),(1701,7674638256168252850309),(1702,1585320400517718048),(1707,4464580493531580956704),(1709,16711868569),(1710,3088737),(1711,12986944728738130567197),(1712,100616454529047),(1717,1126023616867565729),(1718,137455128584412),(1720,1013428677709955220),(1721,132504104657056),(1722,15680241429891131244592),(1724,7084369465202650300469),(1725,62870636553997930703454343),(1727,74356907723996135383269511),(1732,7969961822626344386713),(1734,609136020532996765652402487430),(1736,14093884491596093464641),(1737,36573843403010710727557149),(1738,9408947495057036394670),(1739,4464580493531446640672),(1740,972865490711117959),(1743,62870636653085369849487496),(1744,1126025815689494701),(1746,132506520936636),(1749,19647295310230786880356356),(1750,9076770979996407218326),(1753,140202028269725),(1754,140202028310685),(1755,13577600837514064396392),(1760,140204444467390),(1765,7969961830873688367239),(1768,137454323081373),(1769,1116998269227687961),(1774,9224480049372071608498),(1775,1387141674270367764),(1776,990910679573217413),(1778,4464580470437675474964),(1780,10330613566177009647636),(1786,1585336895406874641),(1788,990910679573102780),(1789,1031444175731146949),(1790,36573843402994766265679897),(1794,2302073),(1796,1144000075715584033),(1798,132504104444057),(1801,1126029663510429853),(1803,3689641583355258773508),(1807,9076770979996205965462),(1809,38386973864503722820165657),(1811,1396149973036736537),(1812,720660063086346385),(1815,972894631594926228),(1817,9408879927867479834831),(1819,1396185707164639257),(1822,9076798002144061571207),(1823,1080994217999245484),(1824,8191327264457945718919),(1825,1441205211435032624),(1828,1085495068914892964),(1830,9076770979996205637767),(1831,3468379734762796032020),(1833,77078245493997728710770894),(1835,12987016787982039588881),(1836,972894631594533017),(1837,118211795460249),(1838,8892375584755567239303),(1841,1130525566757953671),(1844,11806208975238779346969),(1845,544953148775776264),(1846,1441221704109490201),(1851,544971293066657824),(1853,8302007728900203028615),(1857,11806488200064943972400),(1862,11437553318590417354774),(1863,11437553318590417379350),(1864,93696436884977388666396697),(1866,8265145769249046364316),(1868,16712081624),(1870,38387453493361538668937248),(1871,16712122609),(1875,11806353092076257116189),(1876,11363577191111229612061),(1877,609136020754362200886062203014),(1882,1107986124788383891),(1884,7932955736241568268438),(1885,136905708183705),(1887,38387859353240412939878429),(1892,972885831676248197),(1893,7969961814377993674887),(1896,137454792704093),(1897,1837521980522930254),(1900,1076464776828543126),(1902,74357498236005668240351430),(1903,1040435979809603750),(1904,136904768659609),(1908,886453928013460644046087569414),(1909,127008962560183),(1914,1261037034668236822),(1916,8302034750497363517593),(1920,1950091627557322772),(1923,572023678968537113),(1924,4464580457792821968916),(1927,6973441283542319898653),(1928,544953148775776276),(1932,1040435979809603719),(1936,125909182300317),(1937,140203907670206),(1939,7464798319493799970670217594937361),(1940,12987016787980898795549),(1941,17114800369),(1942,1080995317645164711),(1945,1085494515601817736),(1946,3431499767861163425820),(1947,136904768757973),(1955,12986944727088997072925),(1957,1013430876934627488),(1962,140203706032311),(1964,116561924366501),(1965,1085495068646285488),(1966,8892344075504449691793),(1967,123709488275604),(1971,13208413748962577801223),(1975,11363649242107861958661),(1976,9224480048822248685746),(1978,1026941674541514884),(1982,9408884439714383716527),(1983,1396149423549374502),(1989,1324087980348203017),(1991,118207768879236),(1994,107598567378292548068548676),(1996,131956697145449),(1999,131947905556497),(2002,13577312602188096593959),(2004,999917878961823879),(2005,67103352950413652806238343),(2015,1585320401457225760),(2016,9187559531922454118424),(2018,3763342978061292322820),(2023,1121523860765065240),(2024,210469454010749894714980565017),(2026,75566055071195379098886291),(2027,27203967239144242988359686),(2028,572010483352567861),(2029,138000991617174),(2030,38387564200851427920691238),(2033,2140065532221906542598),(2037,123709488275589),(2038,1116976278525190177),(2039,15101305038),(2040,968391028141875336),(2043,999917878961954963),(2044,8707872125669363646620),(2046,15839494323),(2047,9408965508355497320620),(2054,16712122473),(2056,9076843046387410722951),(2058,140200014872726),(2063,9076870068535266394151),(2064,130857387729079),(2067,9076870068535266394247),(2070,9076766458802244731033),(2073,10330559516384411435016),(2077,69827109249079),(2081,5903665252851260653701),(2083,7896134314484615553175),(2085,7969961814378463568008),(2087,4686017987456105054233),(2089,13909417040410885677094),(2091,1441221704109391897),(2095,968378385771577497),(2096,1842007985816510510),(2098,11806353092076257017881),(2099,16779149373),(2101,1121523864993980569),(2102,38387453493357689371549721),(2104,38387896287281850679427097),(2107,7969952812676565639318),(2108,34156176249234388490338350),(2112,1720444884026400827),(2115,11806425149670295044141),(2121,3763397025106856566790),(2122,1148555358832697527),(2123,1441256888481579040),(2128,13208422760010325221414),(2129,137451571355813),(2131,16711983230),(2136,7969952790685863182469),(2137,102770058298488782395449373),(2142,36574175475913290428915729),(2145,15237452008780970213426),(2151,6715317451105015078933),(2155,14093884496544365289527),(2159,11363649248705133256724),(2160,140202632290487),(2165,106115691372716),(2166,9076667379610442629270),(2170,240188780588150954005828599833),(2175,9408695262138332397718),(2178,14831845404),(2179,217707664891948),(2183,762659319474267695125717221380),(2187,11806335077677747380245),(2197,140200685838489),(2200,10330320810210796642311),(2202,10268778512),(2204,1932095923027591238),(2205,1819489987679658030),(2210,13134550211474074664996),(2211,9076694401208206639236),(2221,12987016787981905371153),(2225,16174760113),(2229,1126025815689371805),(2236,16712122597),(2241,132506520879268),(2242,14093884491596093440065),(2246,1085491219885859022),(2248,2361457992901016723484)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2722851 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ae30c8e5d0ce1 0x13247318fa909e1 0x4d425385a489e3 0x322c6338ba10a7a) (w 0x3a43e280e90752 0x18c16f83c10bb6 0x20ac50b826b1246 0x1f043ac883b135a)) (q (w 0x21bc431886d10d6 0x247403188790dda 0x159428f887107fe 0x16dc2c9837c826b) (w 0x147c110852b026a 0x5dc0fe81c503f2 0x133409e8175018a 0x4d2135c4f10992))) (q (q (w 0x9ac72686df025a 0x7140fc851f0442 0x5d4062817703fa 0x13c426484cd027a) (w 0x5dc0fe8918826b 0xe2c0c3426b827a 0x956220871704aa 0x129c3768d5d0b49)) (q (w 0x1b1402c822304aa 0x11bc230812d0d7e 0x147c3c18e1f081a 0x5dc0fe81c503f2) (w 0x14c4135856500c6 0x4f483b85250316 0x14ac6ab418b9fe2 0x14c40c586df1c9a)))) (q (q (q (w 0x147c2b2826b026a 0x133409e8177038a 0x2d2427841358442 0x1a9209ac1351c82) (w 0xce4674418b887a 0x46c092875c83f3 0x1efa092cf090fce 0x15c44d1813319f2)) (q (w 0x88616982808267 0xf2c53482870ffd 0x21bc01b87d50eb2 0x1bbc65a8f111cee) (w 0x29a12ac0d506be 0x3fc55340a78032 0x229a135c137001a 0x22d2169c1cb03a2))) (q (q (w 0x200a19cc1d903a2 0x141427f837d8396 0x34034888c881b 0x5e409b81cb03aa) (w 0x1a60e281731b32 0x26a45d382f706f9 0x10340348a1b1356 0x9f2034caeb038a)) (q (w 0x4ec135427d83b2 0x233407d8e2884d7 0x9ac0e581d904fa 0x2be2034c1c500d2) (w 0x7fc4598a6f1466 0x64403482e903a2 0x9f61748a3284d7 0x3fb21bec0690671))))) (q (q (q (q (w 0xdf413580691496 0xdf61088a7084d7 0x9ac169440d950e 0x2b6c4fc406980d2) (w 0x1b8453989c11572 0x347f5891884d7 0x11f2169c4a51c7a 0x3532220c8f500a6)) (q (w 0xd748308a2d18d2 0x2d24267446183b2 0x74c6f2446f818a 0x133e03188ae899b) (w 0xca2278c0f30a59 0x7b40b843298d8a 0x149636f88d882e3 0x1052295c6dd1431))) (q (q (w 0x3cc72944158dbe 0x14f638387b48a5b 0x6d22aac2e911d1 0x1b6c6bf41b5895a) (w 0x158e1cb899c8aaf 0x172a2c0c1cb1d7d 0x15bc258428b8516 0x163e38b8b428963)) (q (w 0x1a8a279c61f09e5 0x36c00a459783d2 0x36e30d8b4a802b 0x16c64ff82e50795) (w 0x21ba2d9c2190bc9 0xecc51e45b78cee 0x174e31985b28b97 0x322ecc2350659)))) (q (q (q (w 0x1072300c06d0f86 0x10c41f9441d8d76 0xe48194603897a 0x1b9c81646119ece) (w 0x1d14171910e8c2f 0x4c780462b8f16 0x1bbc12a8cb510de 0x77412ac0d506be)) (q (w 0x32c2cc874c8cef 0xe4c593888a8197 0x1a7e11f89028b33 0x1a8e384837f15f5) (w 0x3b4a364c5771c45 0x1c462d485a70ae6 0xa76116829d0659 0x1c5644388410ea1))) (q (q (w 0x3212cc47704b1 0x1b403382431d6a 0xfe01f80868487 0x43ac20980550f91) (w 0x12405040559042 0x14c4e74049814a 0x2eba043c4d3037e 0xcb4199838b0d9e)) (q (w 0x1b9411a8d07022e 0x83a0dfc9ad12f2 0x213c27644138032 0x1cac08b85650d62) (w 0x1f041d489a10bea 0x218c4d6883b10de 0x4d2276c65b0dda 0x50c196473b80ce)))))) (q (q (q (q (q (w 0x387c08e41438466 0x47637384a51b5a 0x16d239fc35d210d 0x7c45547459dba) (w 0xec02281568eb7 0x60e0c1881a808b 0x4723c5c6351635 0x155c006411d827e)) (q (w 0x26fa254c6d10952 0x1bc1014557842e 0x42c23d8c17502e6 0x36346d647b380da) (w 0x1f263148b668f6b 0x1f044d683191935 0x1bb41d4886f10c6 0x15941118cfe8633))) (q (q (w 0x20ec4d68c0702fa 0x3b2c09a417d8cb6 0x1cea09ac4a5000e 0x458a39dc007094a) (w 0x203630b824f05de 0x26b452b8ce31061 0xfee1fd8a789037 0x15a410c2190621)) (q (w 0xb445fe405788ce 0x26fc254865e85a3 0x1ed2233ca211436 0x13c6d644a9894a) (w 0x8d4300404b8096 0x18541768820809f 0x5dc03387b88c2b 0x1d4493465f82e6)))) (q (q (q (w 0x94414d824c8f6b 0xccc1fc824e8537 0x8d479943f9865a 0x7400d8a169043) (w 0x20ec65482fe8037 0x1bc443788630eb2 0x914247800c904f 0x932122c06700da)) (q (w 0x9c412443f987f2 0x314c186484f865e 0x9e4378886f0f82 0x12e41c5896711ee) (w 0x11245368427168a 0x120c36f84cf167a 0x21dc08b896084f3 0xdfc46680d51dea))) (q (q (w 0x1bc4437877906aa 0x3d546ca82a7191a 0x149413c86df0766 0x90413742798906) (w 0x8d42a58ff884df 0x289c22583330466 0x43ac20c864f0442 0x4fc37382d707ba)) (q (w 0x106636f8d1c8443 0x1c64543843d0ce9 0x112e383864d191a 0x1b7c2c8854f0e71) (w 0x21662bf85c48ceb 0x21a62bf84191205 0x109c32686a70e41 0x1b7c336862d16e6))))) (q (q (q (q (w 0x458c5a946a7864e 0x3c8c33683b70c5a 0x1c84316818a876f 0x1a9a0c5c64d164a) (w 0xedc173818b0ac2 0x19b45b98f23064e 0x9420c5c6df0896 0x8bc02682610422)) (q (w 0xede108830c809b 0x28922b0c5b70de1 0x16de32387530982 0x1a9e4108067009d) (w 0x345c980571fed 0x19c036816d0c02 0x1a14137822080af 0x4fc706822d183a))) (q (q (w 0xf54851416d8dce 0x417c12386cb21d6 0x1b9c02b816d0666 0x5b616b8d73027e) (w 0x8863cf86250b6d 0x8bc262804b048d 0xbac006871d111e 0xc54186810b0d96)) (q (w 0xb5c53689e915ba 0x5ee316817a84df 0x25dc4b386d1076d 0xede53686df168a) (w 0x26921eac2050491 0x14f45a485911622 0x1394290453d907a 0x43841ac90151692)))) (q (q (q (w 0x14f425287070972 0x11141b68b1e8b6f 0x273443089a50e3a 0x14ac2e6436d8e0e) (w 0xb9c1a281f68b9b 0x3d6c7ac42e78776 0x1b1c8b185e11c92 0x191c5128d6d0696)) (q (w 0x162c62043458c66 0x444152808e8697 0xb3c27f8f5d1c82 0x175a047c58b0816) (w 0x7c479411180e2 0x236a152c90500e2 0xb3e2c686df0a56 0x163c1ddcda51c91))) (q (q (w 0x2a8a295c6330432 0xa7c2ebc6330c96 0x18cc10c85e8853f 0x16340818eaa8bc3) (w 0x38bc2a446018dbe 0x9222a4c7b70996 0xb34140404d809a 0x26a312c21500f2)) (q (w 0x93c13b860500a2 0x14603782cd04a2 0x116a04dc24302ed 0xbe40ec885f1c2e) (w 0x3c06280f91006 0x4dc1b7800d02f2 0x18e42e3809b0276 0x21bc3ac87d50dd2))))))) (q (q (q (q (q (q (w 0x200a13bc6710de6 0x3b46cb8b5509be 0x5cc028836f094e 0x21b4415901502ee) (w 0x2642028c1d90de6 0x3e412888030562 0xdbc0068179005a 0x764028813b026e)) (q (w 0x146178836e805b 0x1b8433882770059 0x3c9c5aa8938805b 0x245207cc381094e) (w 0x3e40f688032166 0x279443787590e0e 0x215c436882b10ca 0x120c1b586f310d6))) (q (q (w 0xdac2858441005a 0x103454c402d8906 0x3e636f813f1536 0x4de09b80ef0479) (w 0x8f454780ff1879 0x91a09dc6e1026e 0x25b2032c23300ca 0x22ba13bc8470e9a)) (q (w 0x21bc3bc81d9046e 0x3c9c03042f98de6 0xdc315875f123e 0x22bc06e87e7002a) (w 0x21bc3ac870705f2 0x21b4415886513ca 0x764379886b10ae 0x19145d142f98b8e)))) (q (q (q (w 0x217c48e891b002a 0x37411b85790fce 0x1f5448a82f9115e 0x279443787590ef2) (w 0x1bcc431883b10ca 0xbe648181d90ce2 0x217c08f801504ed 0xce463e8f090fce)) (q (w 0x24244a188b515e6 0x1d644f282f9124e 0x21bc43287d50ef2 0xe0c1be42778de6) (w 0xdae0378d9e85f3 0x325c15a856b08c1 0x21fc1e78357123e 0x1b7c12d8d950716))) (q (q (w 0x21bc436882b0faa 0x18121bec6710de6 0x109c03781ed00f2 0x23240f5882d112e) (w 0xdf41af82b1125a 0x1f540ec887f079e 0xe2c48186f310de 0x405412d825d1b2a)) (q (w 0x1b7c33888f1027e 0x1ba401689190a4a 0x314714402d8ce2 0xbe40ca81f686fb) (w 0x1c1c4788381951a 0x4fc09d402d805a 0x19c401682768277 0x9de3838380805b))))) (q (q (q (q (w 0x9da0d7c1af083d 0x1182016c8f1005a 0x351464b856b06ae 0x310c48e891f10fe) (w 0x21bc3e082df062e 0x19c4378886d1056 0xb4481891503b2 0x86431c43819232)) (q (w 0x1cd2127c247049e 0x32c451643839316 0x88c18e8f7f0d72 0xac415c887f049e) (w 0xe5464b856b0686 0x1f5437481d91c86 0x218c41d886f0f82 0x19c4379886d1056))) (q (q (w 0x24743388835226a 0xb41c08915123e 0x1622127c9191206 0x15e4471823706ba) (w 0x22bc6a2897503d2 0x16c215cc2df123a 0x7a418ec3950242 0x19c4379886f0faa)) (q (w 0xd0e016824f115e 0x7a472183950b55 0xd0e1a189028703 0x1f54484831d1169) (w 0xce433886eb10de 0xb412783431212 0x1b4c1b88858805b 0x16442558a8517c6)))) (q (q (q (w 0xc9c07c844b084e 0x3ff207cc6df0e0e 0x31ec52385651a32 0xe2c833887e849f) (w 0x4fc80a864f049e 0x1c1c379886d1056 0x93e042891711e2 0x3e42208a8d04d5)) (q (w 0x93c016426b9576 0x11d414f424f83b2 0x1d246af85a90aca 0x15fc2988c9f118e) (w 0x23c4097826b1392 0x93e016824f03b2 0x298c1aa8c4310fd 0xc9c4638675084e))) (q (q (w 0x21bc3ac8ea9062e 0x9ae04289170dde 0x9ac07cc0f9122d 0x764127802d010a) (w 0xe2c22e842684d7 0x27dc6e8854f1c92 0x3aa456088c7040a 0x272438386190eb2)) (q (w 0x3e4097857f06aa 0x1bbc437826b00ea 0x231a07cc02d049e 0x105421388f1177a) (w 0x93e0428917064e 0x1d643bc87c10571 0x144c01690b3049e 0x279443787590dd2)))))) (q (q (q (q (q (w 0x93e07c86f310ca 0xc9c20a844b084d 0x93c48b826b8dbe 0x2143748513005a) (w 0x1594613424f81f2 0x175c35687491abe 0x109c6e8843d118e 0x1c1c4e4857f064e)) (q (w 0x105436f812f0c32 0x144c1358075122e 0x3e412783890dd2 0x1464861402d805a) (w 0x240c016891481f3 0x4fc6bc402d9232 0xe2c34381c510fe 0x97c2a1860b0b76))) (q (q (w 0x13fc36f858d10b6 0x19fc173424f8ce2 0x1c1c42d825f0a86 0x156c23185b8853f) (w 0xae62c6885b0a86 0x93c5cd8ea92209 0x1bb443787590b36 0x1d448b86711206)) (q (w 0x22540fa82b8849f 0x22bc0a590bd118e 0x247c4818671049e 0x1d448b825f0716) (w 0x574228414b805a 0x16ec23486870432 0x4ec42d8543053e 0x9fa0aec58d09fe)))) (q (q (q (w 0xac438d80a11a96 0xf2454381c5149e 0xab415584630796 0x97c2a18a970716) (w 0x1a52050c70710b6 0x1fac31d81dd078e 0x196438d853115de 0x270413b8a97089e)) (q (w 0x166c383885b0a86 0x7d60e8831c83bb 0x5e2127c86f0faa 0x3ec0f88fab10ea) (w 0x22c213425f89fe 0x12602480a300f6 0x4ec4638a8111e1 0x240c338899304be))) (q (q (w 0x282045c9170b1a 0x22bc375886f0faa 0x240c0a586710116 0x22e0168075122e) (w 0x1d448b81dd123d 0x21bc3bc88af06aa 0x21ac42b886513ca 0x1f540fa86710dd6)) (q (w 0x57445786eb10de 0x52c48189170116 0x2454338802d00ea 0x16342f687388117) (w 0x245c016808b0dbe 0x3fbc1a2402d80ea 0x2860fa88ae8117 0x417a016c02d1229))))) (q (q (q (q (w 0x3d541d98683054e 0x4ee01688f10972 0xd6c1b18a6b0f45 0x73459f85f10d6e) (w 0x247c46383bf15ce 0x279443787591232 0x20ac431883b10ca 0x19c409d86f110da)) (q (w 0x2474016912b00c6 0x341b790428277 0xdfc398414b827e 0x5761d987070972) (w 0x22d425c8279084d 0x159422c88c683bb 0x23c40ee90e102ba 0x105433886df005a))) (q (q (w 0x576374813b0a26 0x8dc52983b71521 0x74c3838121118e 0x1de448c88af093a) (w 0x109a0eec6eb10de 0x77212fc449076e 0x144c016815d0ce2 0x172a09dc6e90276)) (q (w 0x4ec01688f10832 0x246c1f4836082bb 0x377c25f8b2b06b6 0x231c1df88690ad6) (w 0xf0448e8225162a 0x21b4415886513ca 0xe2c56983e5038a 0xf744b382630f82)))) (q (q (q (w 0x1bbc43787590832 0x2064031815d1232 0x576016813b05ae 0x172c0978de511e1) (w 0x9ac43480dd03a6 0x144c1e088af0832 0xb409d86e902ba 0x444016413b9232)) (q (w 0x2ac2016c9150276 0x21448b413b83de 0xb60168388810b 0x24520aec1cd1191) (w 0x11dc6a6402d805a 0x11840d783d083bb 0x1e944b68399071e 0x21bc3ea8c9703ba))) (q (q (w 0x9ae436882b0ad6 0x1e7213bc2bb1021 0x47c473875d1a6a 0x15e400a827998fa) (w 0x3c2214fc0dd10be 0x1bbc43787791366 0x4c08f8060854f 0x1d643f383071e22)) (q (w 0x209a155c6ed10de 0x32dc1078f8b0076 0x3643a688e700fa 0x1e343c982ab0192) (w 0xe3c88387a10ec2 0x218c41d886f0ef2 0x3ba201dc2870dda 0x4c20382878fea)))))))) (q (q (q (q (q (q (q (w 0x441c42387930fb6 0x218c41d886f0eb2 0xa1a155c11f0dda 0x1e7400984070f26) (w 0x25b415a875d0fc6 0x47c155906503d6 0x1f543f38f110232 0x218c41d886f0eb2)) (q (w 0x7a40ee835706ba 0x187c376886d1056 0x7ae0ec826a8233 0x194c312426b8dde) (w 0x29641168a86850f 0x21ec5398ca3065e 0xaae36f82e905f2 0x22ea15cc1f51169))) (q (q (w 0xd5413642bb83ea 0xfa47ca426d838a 0xf9c367842a85cf 0x3d1a18ec5e90bc6) (w 0xcac470433983c6 0x7742b581a08657 0x21bc3bc81d3046e 0x305a0d0c86d1056)) (q (w 0x540d0434385aa 0x1a420d0cc970fce 0x77c794436194da 0xede090860686c7) (w 0x9ae48f826b1205 0x1814140843f0921 0x2462140c079014a 0x93c377426b84d6)))) (q (q (q (w 0x4fc02783f8879f 0x18a42e1823b046a 0x1c3c368833a87cb 0x3df42e1810514e6) (w 0xcee11a86290e0a 0x245c13582cf0059 0x261430b426b80ea 0x2dcc21343e9846a)) (q (w 0x19b4193818b081b 0x62e1c4802d04d6 0x1b74404835907b5 0x9ae5e586cb05de) (w 0xf6e0c5802d11e2 0xefc1a98a011129 0xedc457912b118e 0x62c016891f1012))) (q (q (w 0x21b4415886f0ef2 0x12dc48c83db0dde 0xf6a1a9c18b005a 0x62e0c5835300e2) (w 0x84412086270019 0x2c3c160848d05d6 0xe1407d8981146e 0x62c15588f08483)) (q (w 0x98433d902686a7 0x12341758211001a 0x260451b8b0f0582 0xf6e36e838501f6) (w 0x19b4193844b0819 0x2b346418b0a881b 0x18a410c81b302c2 0x15ac20444198b86))))) (q (q (q (q (w 0x357c6cb8c9708a6 0x10ae1df88c703c6 0x20ac120886f0faa 0x10647cc86eb10da) (w 0xb40c58353062e 0x984175830c8483 0x90448f430d950e 0x247a120c9191206)) (q (w 0x20ac43787d50856 0x10647cc86eb10da 0xb40c583db062e 0xd4c12089191206) (w 0x21bc3ea80a08483 0xd4c12089030dde 0x357c33384088143 0x1032120cc970a76))) (q (q (w 0xb4050818b0dba 0x7d447b40a18712 0x2f2a1edc7d506a7 0x1a8c463440d85d2) (w 0x144c267849d04be 0x103403188f10dd2 0x97e016818b0142 0x18a410c816108e5)) (q (w 0x97c48c440d8b86 0x10347cc808484bf 0x97c016818b0142 0xb436e80a1157a) (w 0x163446d40858316 0x21416783888143 0x169a016c915005a 0x3ca420484770ada)))) (q (q (q (w 0xe92042c1e30672 0x2cec0088e6b0192 0x74c2668e270242 0x21bc3bc87c105be) (w 0x3b647ff418b8dde 0xca212fc25b0772 0xcb45238ca1022a 0x2174240411584be)) (q (w 0xb3e1758afe84bf 0xc92194c13f0669 0x129436f881f1c7a 0xd5410e432589f6) (w 0x132406284451bbe 0x1a8210ec55d1c5e 0x14a42778325022e 0x13ec25286df043a))) (q (q (w 0x1f043ac8707005a 0xc9647886ef10de 0x38f42348cd90705 0x18542948427103e) (w 0x29e45228a1b0886 0x129436f8415064a 0x22ba192c02d09f6 0x1f54478891f0702)) (q (w 0x19c419286f310de 0x1bcc43787d50572 0x240c4788671064a 0xc9615d88fc8573) (w 0xb419acb65115d 0x47627d811c8673 0x179a19cc3390571 0xfe43678639042a)))))) (q (q (q (q (q (w 0x12c1199015228e 0x4fc00580071b96 0xb4374854b09f6 0xce429488af0dbe) (w 0x45ac7ff400b8572 0x1a5406986591236 0x145c79a8431086a 0x20ac25985a71b2e)) (q (w 0x1bcc435885710da 0xb4463855f0e0e 0x37f401d87f88097 0x1d643ea811910be) (w 0xee0f486f310de 0x328c31d8db700ed 0x1eec27a895300d6 0x129436f84690cfe))) (q (q (w 0x27a03bc6590e0e 0x1a0c035807b0542 0xab403b81b5084e 0x246c1ab807c813f) (w 0xe1c6d08dfd1506 0x32847ff838b04c6 0x218c41d886f0ef2 0x231c2af87070de6)) (q (w 0x1f601681e904aa 0x1a0c03582a10345 0x27c03b81850a5e 0x32406c807d055a) (w 0x157c02584750076 0x247444a8255118e 0x134c18b84a503ba 0xb479382ab03d2)))) (q (q (q (w 0x20ac43588570e0e 0x247c33886f310da 0x3e2025c00b0572 0x246c36985bf05ba) (w 0x11bc2168dfb0b8a 0x11dc48e803b01aa 0x134c25286df0966 0x169c2c8859310c6)) (q (w 0x21b441585650b46 0xb438381e90de6 0x3e7c18b82ab123e 0x21b441585650b4e) (w 0xee0f486710de6 0x246400582b90096 0x2d1c39c400b9206 0x12e36f8d31064e))) (q (q (w 0x4c203bcaa71945 0x2c27b860114a2 0x2e01684a50dbe 0x2f417a407da1c2) (w 0xebc23486d309ea 0x20f46318ab70b8a 0x34b425286df0e0e 0x1f603e800b005a)) (q (w 0x1ce41bc84c512ed 0x129436f83611a5a 0x2e016800b00fa 0x281c7198b491bc1) (w 0x23c203ec4a509f6 0x22bc00585eb0316 0x27e005802d00fa 0x22bc04f83531211))))) (q (q (q (q (w 0x1f4379886f0faa 0xcda04fc02d0016 0xd4454584270ca2 0x170c3838b491bba) (w 0x18647cc85c30366 0x2c25286df013e 0xb400585cd005a 0x2f627d8a06813f)) (q (w 0x13dc34c86df0141 0x27c00584a50143 0xb419a809f805a 0x43fc20889d681a7) (w 0x8d436f8ca309ea 0x33447ea84268233 0xd543908d3f0caa 0x29cc2088dfd001a))) (q (q (w 0x328c08c84f50716 0xcec38384a50dbe 0x4c60168b490016 0x38fc12d82cd1639) (w 0x225404981a50e42 0x9421384910a5e 0x41c66883f70056 0x20ac793800b0676)) (q (w 0x1bcc435885710da 0x34c09880070e0e 0xb45a484a5013e 0x8d436f80cf118e) (w 0x1d643bc87d501a6 0x2c04f86f310de 0xae48f89191206 0x564158805b048d)))) (q (q (q (w 0x1f5448181e920ca 0x2464379886f0ef2 0x29cc08b8ca30426 0x102c5a884f50716) (w 0x1b7c069802b0cf2 0xb40058235094a 0xb400585cd013e 0xb4252800b0142)) (q (w 0x1ccc17886088057 0x46411d860f001a 0x3e643e485c31946 0x27c11a802b0c32) (w 0xb400584a50dbe 0x2c03e88ae8057 0xe04478407d805a 0x1bcc43783db0faa))) (q (q (w 0x1f540a6832500fa 0x240c03e86f310de 0xb42e6800a80fb 0x42c03b407d80fa) (w 0x9f43e182f7001a 0x1a642a44077846a 0x24e25284f70206 0x377417690110019)) (q (w 0x6cc2f28dfb0e1a 0x3e643e482190b86 0x1dc049807d0c32 0x129436f800b0056) (w 0x2e016804b005a 0x21941fa8f990dd9 0x8742ae8a5f0992 0xae01687071a62))))))) (q (q (q (q (q (q (w 0x173429e85c506d9 0x129436f8d310aba 0x4fc2ec811c8097 0xbbc4268b8e80ef) (w 0x138c2728eb90d9e 0x1644213855d0fbe 0x37ec668407d8b26 0x3e642228b6a8127)) (q (w 0x554062809319a2 0x1c1c09083951c0a 0x1644213855d1a62 0x24e016800b0b26) (w 0x37ec2f282150e1d 0x18647cc8f7d0b86 0x286c717409f805a 0x243a050c4a509f6))) (q (q (w 0x396c46640cf8576 0x1f7c03b40d386be 0x12942ae802b11e2 0x164c2c88427005a) (w 0xb445784fb0016 0x7640e688c48057 0xac05088ae80ef 0x164c2c88427005a)) (q (w 0x8d403e402b8016 0x7d44788d310076 0x109c379886f0faa 0xac01685930b22) (w 0x24c478407d8016 0x164c2528671013e 0x34c4005802d0b22 0x1644213807d0127)))) (q (q (q (w 0x2c015802d0b26 0x26f41788eb880fb 0x1f7c6f082351946 0x23c42988d310076) (w 0x1f5441581f50b46 0x1294379886f10da 0x164c2c884270aca 0x1f4005802b005a)) (q (w 0x164421389030126 0xac016800b0b26 0x109c2db804a8077 0xb401d85930b22) (w 0x16442138d310016 0x74c005802d0b26 0x163448c402b8056 0x602005c02b0016))) (q (q (w 0x20c0e181c1015a 0x3b40c1402b8716 0x3413084ad0272 0x294324808d00f2) (w 0xb541bf80490146 0x12616488b08077 0x12e00588731245 0x1e600585771245)) (q (w 0xb541a1802b0145 0x27bc0f5890306fe 0x1bc0f6877f00f2 0x124402584a718d2) (w 0x26b443787870b36 0x20ac63c891f10c6 0x2c49186eb10da 0xec481402b8322))))) (q (q (q (q (w 0x1e42d1853104a6 0x11d4253806f03da 0x109422787a50096 0x325c43787d50056) (w 0x21b44158c79123e 0xae00589230dd6 0x20ac01583bf09a1 0x248c45786eb10da)) (q (w 0x682015c00b122a 0x1d6448a891f01ba 0x20ac43289e510de 0xac01dc6f310da) (w 0xb5412989028057 0x1ec0f687a5014a 0x11d4253847700de 0x20ac63c80790b4e))) (q (q (w 0x1bac437886d0faa 0x248c48f803b115e 0xac214800b122a 0x231c2bb8d928057) (w 0xac01dc9151246 0x1f0c1b7402b8016 0x12e3168235101a 0x21e203dc13f02dd)) (q (w 0x240a03eca432322 0x1bac4578e0d058e 0x240a041c00b1246 0x23c41f980c70566) (w 0x316408d87d7097a 0x1d8c3a78d151a26 0x3742d487110a72 0xf1a046c9230ae6)))) (q (q (q (w 0x248c2b9808d0b3a 0x248a046c23701ba 0x1fb2049c00b16ea 0x23c4153812508f2) (w 0x169c0498903018e 0x5401b808d1f7e 0x20c06e82370fce 0x1d644f2882b18f2)) (q (w 0x21bc432886d0ef2 0x2c48a89230dd6 0x2c01d802b0d12 0xcc4178814a8057) (w 0x67201dc6e70286 0xa4439740838752 0x2ecc7eb408d874e 0x24e1d4807d18ce))) (q (q (w 0x22545a082871235 0x15dc4f781d7018e 0xe2c8758c6706f6 0x22bc0e2813f0076) (w 0x248c3758863135a 0xac0ec89030016 0x247c0418092813f 0x14e4074808d1c1a)) (q (w 0x21bc3e081910b3e 0x248c3758863135a 0x24a041c9030016 0x64448f847b08ee) (w 0x218c4d6886f0f82 0x383400589230dd6 0x1e4074808d0b42 0x240c04f88f10106)))))) (q (q (q (q (q (w 0x21b44d6882b03b2 0x248c45786eb10c6 0xac0e9802b0016 0x3304102828080f3) (w 0x24a479a8243112e 0x36840ce83e903ae 0xdfc4968bd30596 0x7644828d7321d6)) (q (w 0x167c670872f0cb2 0x6440e2859b0a62 0xe2c633813f0dce 0x225c23a836a8107) (w 0xb2c2bb81d70b42 0x20c0ec890521d6 0x20e0e2813f0076 0x1f444b811706f9))) (q (q (w 0x1f040e281d7131e 0x26b404680e910de 0x1f62bb86eb10c6 0x1f2049c21504a1) (w 0x22c404188f303b2 0x21944b581910056 0x21b44158863135a 0x2c03c89310dd6)) (q (w 0x382203cc02b03a6 0x1e42bb807d8016 0xe2c5a040838056 0xf9482f88cf13de) (w 0x234c60388d1046a 0x229c462813f1ae6 0x26b441d85330a76 0x27e37386eb10c6)))) (q (q (q (w 0x12ec08983e312d1 0x1ec05280c5004e 0xb54373813f00de 0x22bc48181e1112a) (w 0x27c2d08475118e 0x27940e280830d16 0x20ac43189ad10ca 0x76403e86eb10da)) (q (w 0xac0e9802b00f2 0x20c22a88c6804f 0x9c03e86ef10da 0x1e40ae802b00f2) (w 0x2c49140278056 0x2ea203cc2950057 0x7bc01d90eb0596 0x22bc478813f1206))) (q (q (w 0xb5c049403b80f2 0x8b409786710d0a 0x16c48183f9046a 0x18647888cb5022e) (w 0x23c437381d301ba 0x9c01d807900f7 0x279485988c68077 0x1bbc43788650eb2)) (q (w 0x19c41f28f9880fb 0x2c0b640838dce 0xb5c35380830b36 0x23c448188af0106) (w 0x1ec013803b00fa 0xee013803b00fa 0x4bc3238b371c91 0x1e4481407b8c32))))) (q (q (q (q (w 0x196480f905280f3 0x26b42bb8c8b0752 0x1b8c2e1807d90c6 0x1bbc30c86711f32) (w 0x20c70688ae8107 0xec013802b00f2 0x1bbc4378779076e 0x237446340278076)) (q (w 0xac377886d1056 0x1f12013c915004e 0x139454a403b83f2 0x45432a852880f3) (w 0x1c1c19682350e42 0xb8441c4083a02a 0x40541c380828127 0x2e5c54a87df09ca))) (q (q (w 0x56a041c9211246 0x297c4f28775002a 0x165c3e687cf11ce 0x1e943f681af12da) (w 0x27e06e81e90126 0x2f3c1e282070609 0x1f3408f88e714be 0x28b483083d116da)) (q (w 0x31a43d287ed035e 0x2860f480dd08ee 0x6ba041c5310105 0x28e74e8a0508ee) (w 0x20dc0d78d750fa1 0x28c052c5730b3a 0x2484079891d0cb6 0x7a404985390a66)))) (q (q (q (w 0x27d405140ad81ba 0x2b2081c09313fa 0x11a056c083073a 0xd5c42984a71f4a) (w 0x5f40f68c1b07ae 0x16fc2bb839d1fb2 0x246c32d809b0412 0x22409f891d20d6)) (q (w 0x248445780f30a02 0xc5c3738083015a 0x279400a4083923e 0x16643e68c6514be) (w 0x6bc516896d0b2e 0x14cc76987a50fda 0xd7406e80930a72 0x26e16f81e91fa2))) (q (q (w 0x22ba056c97f11e1 0x2b4490892302ce 0x29408140ad8106 0x29629c85330126) (w 0x18ec3ac89ad12e5 0x169c414882f1046 0x41e32d857308ee 0x317c183801d1585)) (q (w 0x94c10487cd14be 0x3b4c3d28a2d20c2 0x2941c8839b020e 0x14cc29888fb0cb6) (w 0x3cc0f480dd0a72 0x26c2b98102803b 0x7a406e85390a66 0x7600e809b872e))))))))) (q (q (q (q (q (q (q (q (w 0x7600e809b11fd 0x8242df83090f39 0x29448d84b50b06 0x196c0448225044e) (w 0x3cc48e88af0f7a 0x26e47881d9072e 0x40c05285730e85 0x14e429989950126)) (q (w 0xd5c0514093872e 0x28ea051c5771fb2 0x41843a78d230086 0x28c33186611da6) (w 0x14cc04980d101ca 0x7641cb82df0a72 0x2b400e809b11fe 0x1d5a00ec91f0106))) (q (q (w 0x272c490404387de 0x337c658401d803a 0x20e41788431112 0x7449086d92019) (w 0x1fbc3ea8252803b 0x20e79a85450106 0xffa00ec01d1229 0x269443840938f16)) (q (w 0x27ac049859b088a 0x13e425288931bc2 0x762988921003a 0x30ca049c6470d51) (w 0xc9c4d28b970b22 0x52432a8b248137 0x26945cb89c10a52 0xefa051c6d901e6)))) (q (q (q (w 0x26c05140a5803a 0x2cd408684a88137 0x28c04488908147 0x13e468b8de10136) (w 0x294252889313d6 0x7449080f30db2 0x762cd83c10a62 0xb7c052c12113e5)) (q (w 0x2e5c6e88528815b 0x129438385210e0e 0xe3c050410389f2 0x27e23b809f0732) (w 0x13e468b8de10145 0x28636c80f3094a 0xe5c4bd88451035 0x1e603c90148147))) (q (q (w 0x765c0801d1231 0x1fa2086cb811231 0x44e7af8b77034e 0x92a00ec01d1241) (w 0x340cf821b17b2 0x18a42e1823b0372 0x109a08ac2350dce 0x46652e815f0696)) (q (w 0x23f2092c1fb1975 0xec405d41319642 0x1be42698a308177 0x196c20b41438db2) (w 0x29541ee838b123a 0x1b2c37f863b0176 0x1cf438e87211646 0x1bdc30c80f306fe))))) (q (q (q (q (w 0x1b64298891f077e 0x41c459088fa8177 0x145437f81f31646 0x230a0a4c37f0e3a) (w 0x2ec09881491642 0x3cc29881430a76 0x744e58c611206 0x1c5205dc919115e)) (q (w 0xeac31f874b008e 0x20a4411882b0e06 0x11b2098c9d51d3a 0x1e447782df0242) (w 0x74c1aa8387120a 0x26c5cb89c10206 0x248a04dc9cb1226 0x26c63083bf15da))) (q (q (w 0x12204dc01d0a62 0x22b445f8aed0142 0x12600e85310136 0xcb43658f2d0e6d) (w 0x2ec024409b948e 0x8d43e140499232 0x12449040a1822a 0x196c09885a68093)) (q (w 0x7c47f40bb8c36 0x162c293410380e2 0x40c48841158b0e 0x1245c08049003a) (w 0x20627e80808093 0x2ee2bb857b0175 0x2484080801d1205 0x15dc1ef401d8092)))) (q (q (q (w 0x15ac04f40498cb6 0x27e0f48c970b52 0x279411b829f02b5 0x20943ea87790eb2) (w 0x2c4204fc09f105e 0x45408c41038816 0xd12098c4f70aa6 0x8020a1c55b0226)) (q (w 0x2dc123414985b2 0xdbc3bd841102ea 0x4d609a854a816f 0x1b34764821b0bc9) (w 0x390470f8ff7001a 0x13fc09f86e70b16 0x23e337808e8297 0x5dc0b980ed06dd))) (q (q (w 0x3e3c1b7813a81db 0x39ea09cc0ed0272 0x162c3a2413b89fe 0x1220aec6e30816) (w 0x74c1ef404983a6 0x37402441678aee 0x245448f88af123a 0x13f448c84f901e6)) (q (w 0x5b6490801d1246 0x28fa03cc35900f1 0xe2c1aa8c63168a 0xb7c090897d14ca) (w 0x23c403c90e082df 0x1e649086d902de 0x74c03c809f1205 0x37448f816d003a)))))) (q (q (q (q (q (w 0x22bc49084f9122a 0x28bc49084fd1232 0x1544213401d9242 0x7203cc58b022a) (w 0x4f470f401d82d2 0x272c00e409f801a 0x19f402a401d9242 0x8d40dc860f04b6)) (q (w 0x1562e186290dca 0x1c54359881312bd 0x5a62b7840302ca 0x59438a86b32271) (w 0x7a41af8c0a82cb 0x136c23b89dc82db 0x186202806082df 0xfe20bec1e72261))) (q (q (w 0x18b411a833300a2 0x154c1a740518dca 0x197455088ae8307 0x27840098060833f) (w 0x246c1f885bf228a 0x1e643b191790fb2 0x20cc0a98fbf0332 0x5bc2b387711046)) (q (w 0x247c4c1865b09aa 0x1b6c07980d5123a 0x1dc41cf4061915e 0x22bc0ef819f11e2) (w 0x208c72b806082a7 0x1d437b861909aa 0x1b6c45781df0ade 0x3cc48e891f02a6)))) (q (q (q (w 0x248400e8917118e 0x248a030c9191246 0x231c0808903016a 0x18603089191242) (w 0x2d2432c861907c1 0x3d5428685650dee 0x1b5454a90950972 0x322460240b58e0e)) (q (w 0xc8479482250f4a 0x159c405897b105e 0xe7c09487710ef2 0x35ea0a9c1df05be) (w 0x26945c6814504fe 0x26c15682a105e2 0x129c2788bf51692 0xecc25c8f5508ea))) (q (q (w 0x26e36a80f3016a 0x240c2b8898302d9 0x77c0a988f10136 0x247c45788c7122a) (w 0x1d403080f3123a 0x26e490801d122e 0x1b5405acebb1209 0x7448b810100ea)) (q (w 0x26c0308b911242 0x11f20a2c01d122e 0x7436a81451d76 0x516030809b1242) (w 0x1b540a281e30169 0x26c080807500c2 0x2d6490801d122e 0x200a0a2ca351229))))) (q (q (q (q (w 0x51436a80b51d76 0x245c03080750136 0x18648c8921003a 0x295a04dc01d122d) (w 0x26b432e88550636 0x516038890e816b 0x248403a8b891229 0x2472030c0610136)) (q (w 0x129c4ea415381e6 0x1c740e281f30dfe 0x15bc1bf855f0a2a 0x54c49189171232) (w 0x36d4481416d9206 0x74490806102da 0x7448b8075122a 0x2acc041416d923e))) (q (q (w 0x135441185a31f7e 0x15bc0f480750322 0x1a4a041c07f11e2 0x7a432d8083073a) (w 0x20e0a989190ade 0x18d45d882c30495 0x27041aa80ac82df 0x20c2af892311e2)) (q (w 0x74490891700c2 0x195a056c16d03d2 0x26944269179089a 0x2b436d8923172e) (w 0x245c0b680830abe 0x24644908061003a 0x9dc43e89ba8107 0x7b432d8619112a)))) (q (q (q (w 0x1b0c0bc892316b6 0x3f472c836f152a 0x1d44db88af0932 0x2484030891702a6) (w 0x5b400e80831232 0x20c00e84ae8107 0x69c1f54083923e 0x1ac0b740ad821e)) (q (w 0x374430984950bbe 0x1b0c4b88f4b0b7a 0x1bec0d3822f0d7e 0x156c05686f51e42) (w 0x19a407a85030932 0x2454041892100c2 0x18600e891700ea 0x20e45781011205))) (q (q (w 0x1a7a056c12912f9 0x3d649080610d12 0x204c44486231231 0x3d474887bf0f82) (w 0xd546d941018136 0x2e1455788d1021f 0x273c4aa81e9072a 0x2484079801d1282)) (q (w 0x37020b6c09b0252 0x2b4070838b0aca 0x26c094892103d2 0x2abc08788c681c3) (w 0x24640f48c43170a 0x26c09480f51246 0x15947df8a2c821f 0x20bc631850f10be))))))) (q (q (q (q (q (q (w 0xe4c52f89790fa6 0x1de4201838b071a 0x2b43b987710eee 0x26c0948de901c2) (w 0x2b649086d503d2 0xa243d5809502b1 0x1dc41ae85950082 0x2f0c052813321ea)) (q (w 0x364064847f072a 0x249c49881e9015a 0x184344816d021e 0x40409482df01ea) (w 0x3cda020c8f10136 0x245449080610c6e 0x18431b8ad70082 0x1d404d40419242))) (q (q (w 0x130c37e40418082 0x18204ac6310d82 0x1044db89211d32 0x7600e891700ea) (w 0x151c180404185f6 0x19842b9872880c3 0x233c81088c28137 0x28402a40a591a2)) (q (w 0x10ec0e7842680ab 0x2862e18629067a 0x18a477581031525 0x279443787590b86) (w 0xf6448340ad90ca 0x17e402385fa81c3 0x1e943e3836481eb 0x40e7af82a48203)))) (q (q (q (w 0x43e038801f1201 0x23f2081c10301c1 0x72099c071003e 0x1f54067416d8cee) (w 0x26f2067c6ef10de 0x13dc2528feb0932 0x67e038875a82df 0x24020d0c5ef0039)) (q (w 0x24da0d1c8f50016 0x2e0a0d2c9550016 0x2b2c63a8bb3050a 0x1f5416f839715c6) (w 0x1f04747814f0f82 0x69e2608344829f 0x6be489800b120d 0x6ce499800b128d))) (q (q (w 0x1820dac6330775 0xe5c7468bb31b56 0x32406c82df0bb6 0x7061ae8e6c80c3) (w 0x2f220e6c0530549 0x191c0bd83370a9a 0x1b8c31681ad0b86 0x2eac74141cf8442)) (q (w 0xeb410e41d786ba 0xe5c09884f702c6 0xbc487641d9894a 0x21e20f0c6e70282) (w 0x7ae00e85610826 0x1dbc052837f0685 0x1f12052c38b03a6 0xb7c0f580f91666))))) (q (q (q (q (w 0x19646338895014a 0xaf434e869718d2 0x26b42498d131cae 0x215c436882b10c6) (w 0x1e8400e86f310d6 0x1dac3d487a30b82 0x212a052c79d0f1a 0x21b441580a508f6)) (q (w 0x26b44f7801d0de6 0x29600e86f310c6 0x3e6249825f0d39 0x1af4392842f04d1) (w 0x2b4c07c841b0946 0x6c15e84bf2126 0x76c0cb80030002 0x35450882a7041e))) (q (q (w 0x1f0416f81eb0f8a 0x21944f2886f0eb2 0x74379886b10ae 0x1ea43d185c10ff6) (w 0xe3ce878d0ed6 0x247207cc01f127d 0x1a2447880f900aa 0xe05280030e46)) (q (w 0x3e4810801f1281 0xe8c674419791e2 0xc0d081970cb2 0x1bcc43189ad014a) (w 0x15dc4524003803a 0x743798863135a 0x76e00180a58cc6 0x2e7c4788eeb01f1)))) (q (q (q (w 0x76c0d081970d02 0x1c8c34480030506 0x1f0407881868007 0x3c600e86f310de) (w 0x3e683c8c690d39 0x61e170835b0601 0x1e8c3d08d130331 0x3540ef8363030e)) (q (w 0x74c08f815481ab 0x1f14183820b0ffe 0x21b441580d50ef2 0x74379886f0eb2) (w 0x218c4d689ef030f 0x65e00e86f30006 0x5f421b803d0131 0xaf40f3915b00ba))) (q (q (w 0x1de45168c6901f2 0x21b4415886f0ece 0x1e8c379886b10ae 0x6f201ec76b0f52) (w 0x47c0ac851d006a 0xf42b481d31152 0x1e1c3bc87a10e9a 0x1bcc436882b10de)) (q (w 0x36406489ef007b 0x218c4d68661032e 0x17600e86f30006 0x1d6418082e1030d) (w 0x26600e86f310de 0x456c15e85c90d2d 0x2ac79a87ad0d7a 0xbfc39485691a26)))))) (q (q (q (q (q (w 0x219401e82e10e06 0x37443588570942 0xec04c80c901b2 0x1d64436882b01aa) (w 0x1bcc43189ad10de 0xd04134403b803a 0x11dc0ce809b1cae 0x26b402e803b0ae6)) (q (w 0x215c436882b10c6 0xc00e86f310d6 0x2cbc2be90788077 0x21bc3ac8f6f0b9e) (w 0x1bcc43189ad10ca 0x7c48c403d803a 0xd40ac405d91e2 0x246201ac8e70376))) (q (q (w 0x38449940998206 0x31406e80988137 0xec0d0805c8133 0x17615289268077) (w 0x25ac31e8d250d29 0x2ae435885710ca 0x3dbc2c28a5b0201 0x21bc3ac87790602)) (q (w 0x264001801d0de6 0x1ac4380872f0156 0x29406083ab0d6a 0xc01d82570cc6) (w 0x743798863135a 0xee13589228007 0xec04cc18b0345 0x43c4a3403b834a)))) (q (q (q (w 0xec04dc09b0016 0xe4818003003a 0x2b8a01dcb750039 0x246a04ec397013a) (w 0x239a052c8f12042 0x554052839d007a 0x1d645af891d0ef2 0x196400e86f310de)) (q (w 0x5bc48c403d8cc2 0x2ae463891511e2 0x2a7201ec1d10079 0xe74473872b0026) (w 0x1d643bc81550fce 0x1bcc43189ad10de 0x27401e81d1003a 0x1d643e08b5f0f3a))) (q (q (w 0x4e00e86f310de 0x60201ec39701e1 0x2c401ac0350afa 0xe741ab82fd0f3a) (w 0x1df43a680a51cda 0x1e1c3bc87d504a6 0x26b4432896b10de 0x5b448e86f310c6)) (q (w 0x4c06c80c9007a 0x1cba01ec1d1003a 0x1e1c3bc839d006a 0x26b432c908110de) (w 0x74400e86f310c6 0x1e843ce877d0e9a 0x32401e86592102 0x26b40b6801301b2))))) (q (q (q (q (w 0x4e00e86f310c6 0xd6491800b122d 0x339a009c01d0026 0xc00982b503a2) (w 0x74379886f0faa 0x31c71b88fa8007 0x1bcc43787c1121a 0xf4c4784013803a)) (q (w 0x31c47a403d9206 0x247c0d0803d120e 0x4e0018013003a 0x29648181891231) (w 0x6bc1e980990135 0x247c00981a5122e 0x1f9a009c003003a 0x3740e88155053e))) (q (q (w 0x24644638113122a 0x21bc3ac87790faa 0x74379886513ca 0xec48b891f02da) (w 0x2562001c0130006 0x72009c9390016 0xc01dc9170056 0x170c03e88f08007)) (q (w 0x18644818c3900aa 0x1a2437186ef0016 0x38dc01e407d803a 0x74377886f0f82) (w 0x241406388f28133 0x1f404c891e8163 0x1bbc163891d0006 0x2d7c524407d803a)))) (q (q (q (w 0xe5c571814f1766 0x443a04cc7590f82 0xb743c6800d001e 0x1c2405f879d030a) (w 0x15e405682830b0e 0x2ac11d81b901ba 0x170c04c88f1161a 0x186434486211872)) (q (w 0x1bbc43787590016 0x5b446391050dc6 0x7448c81111206 0x55413c815a801f) (w 0x74406e85790646 0x44c0a189151236 0x5b4463800f123e 0x1f5448c81111206))) (q (q (w 0x279443787590ef2 0x1f400e86ef10ca 0x3d6a001c003123a 0x58c08987e90292) (w 0x3e25286191f32 0x7400580031245 0x1abc11c4003922e 0x74043800280fb)) (q (w 0x2c17d89228007 0x26bc4634087803a 0x328c42583731646 0x17647cc8027022e) (w 0x43ac06380551232 0x23c4481803d003e 0x248c377886d1056 0x1f540e0801d0016)))))))) (q (q (q (q (q (w 0x248c13186ef10de 0x2474043801d0016 0xe00e807d0006 0x1d2c7df87f11a81) (w 0x74c2bb81dd0ea2 0x248c02088f1018e 0x240c013800b025a 0x26b441d85eb122e)) (q (w 0x1bbc436882b10c6 0x2c200fc003003a 0x15bc1da844109e6 0x1d4029802d09c2) (w 0x74001801f09a6 0xf614a801c803f 0x2c491801f803e 0x269c00e4041803a))) (q (q (w 0x15401684e080ab 0x7e00e8041003e 0x10648181111231 0x37420e8193162d) (w 0x32c057860280fb 0x1e243c787410fba 0x303a03ec0dd00fa 0x7406e80450c22)) (q (w 0x26603a81cc810f 0x7204dc09b035d 0x34ec4fd40ab8b02 0x121421c841f0e02) (w 0x219c43286650be6 0x2b8c16f8863135a 0x115a056c86f0f82 0x435c275872f0d62)))) (q (q (q (w 0x79447140af872e 0x2bc32d8641015a 0x6c7b780170a82 0x41843a687e50fde) (w 0x31d45d98b5f2276 0x18450b8ddf0bb6 0x21ac16f839703ae 0x1d643bc87c10faa)) (q (w 0x26b4269883b10de 0x7402086ed10c6 0x415c13a82be802f 0x6e0ad805f073a) (w 0x3d47748665080d 0x3f8c0e8801a80c3 0x1ea43bc87d50002 0x21bc3ac8b5f0ed6))) (q (q (w 0x600e86ed10c6 0x11407585d50bf9 0x443c35c82e30e9a 0x1e843b487890002) (w 0x2d7c431883b0ef2 0x74376886f0eb2 0x43b6904e8003 0x74376886f0eb2)) (q (w 0x1e843f180608003 0x200dc76b0f22 0x18602080ab002e 0x46142c2835d09d5) (w 0xd54512892d17a6 0x3d7c494839d1cda 0x1840628919176e 0x20ec43787d50bd6))))) (q (q (q (q (w 0x743768863135a 0x18602084d30156 0x1140ab8039181d 0x218c41d886f0ef2) (w 0x2d7c86f801b199e 0x134c41d886f0eb2 0x7402086ed10c6 0x10cc2e840398b7e)) (q (w 0x44ec17e87dd228a 0xe406c8e6d0b7e 0x25ac43787d500c2 0x5c00e86ed10ca) (w 0xc00f80410156 0x20ec145904e802f 0x743768863135a 0x1160d5801c8073))) (q (q (w 0x16fc04390df0035 0x3742bc80450002 0x1042698039002e 0x21bc3ac8779003e) (w 0xc37688631076 0x3c1c48b4001803a 0x7c000801d0082 0x13dc098800e8003)) (q (w 0x246448f8915001f 0x187c00f80410782 0x5e001801d0002 0x56c00a803700f9) (w 0x247a00ac0dd02aa 0x6e463891b0286 0x1d644f281d10029 0x1bbc43788650ef2)))) (q (q (q (w 0x187400f8041002e 0x6001801d0002 0x448b8053095d 0x103c48b4001803a) (w 0x32d2001c01d0056 0x1f540e88f11053e 0x1d6443289e50ef2 0x37400e86ef10de)) (q (w 0x7c00080410006 0x235c00588ca8003 0x5601689308007 0x2ba000c001115d) (w 0x12c48b401783ae 0x4bc000801d1f32 0x411c028401f803a 0x3bac1f284691272))) (w 0xde00086e52042 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,702630819223224348),(2,25389360799403214108672004),(4,1013422626637553797),(5,17114521721),(7,596755108945965939371510014057),(8,1261025489527685125),(9,1080933187922559062),(10,116556689252436),(11,34897343860278451666432660677175009342106267721774),(13,1013428121175359516),(14,983093),(15,1026921327401549877),(17,7969736621752241520786),(19,968390476238168117),(20,123709488111769),(21,14429438073),(22,17114497145),(24,990910679572586548),(26,8456708182),(27,8523427186981311529013),(29,8456421429),(30,69825498456117),(31,9961593105865477586959),(32,786496),(33,31435797935118356612022277),(35,2619698896935045136423),(36,314470925933356882029824909332),(37,1085494518219202713),(38,8560127016499953066036),(39,8523364136589280223366),(41,14295179351),(42,14363041845),(43,8486470648442398122121),(46,116554675683392),(49,12953264180),(50,824255499839086727),(52,100609676443681),(53,9799082121),(56,15101075511),(57,1130522268155822230),(58,712789),(59,105563586043937),(60,8449622218285310992597),(61,72846267124950597291155561),(63,38387195238940657437827097),(64,136904567431383),(65,16710631448),(66,871606505891877941518291886109),(68,136904567349401),(69,1085493419378901198),(70,945824577873383786378923778095),(71,8892371098751414689945),(72,314473343821889584590173216793),(73,1085498367449628848),(74,1121528813937533141),(75,136904298405940),(76,123703179010112),(77,567520079945318464),(78,6287861444732003056155116987334700),(79,609131789255712106652380577924),(80,609136323244112053971868631093),(81,68625776815223275156389486424987459637),(82,1085420291049840693),(83,25388807397082652425232390),(84,3468280650071422443539),(85,572014331643207709),(88,7821964484386050539574),(90,8376949637234110162484739172917303),(91,190087290032199336372671585734834399396080757278654608),(92,127008962437172),(93,38387564200851428122165280),(94,8523395679382884524164),(103,8855301930080044711991),(105,554662125221656728397125492789),(107,544982286102372374),(109,886463600268612827217258004558),(111,8818588598565124472968),(115,1080990369707925609),(116,1720444882952609847),(118,972865490979594390),(119,84122639949876),(120,257522358067403262482607915012),(121,2040039),(122,7261375016351812576077789421486124),(123,117107988783156),(125,86321931657268),(127,84122639835188),(130,127558718603437),(131,299474571565988952370287807692383254216729),(132,6973441283542319898656),(133,117107988668468),(134,16711868512),(138,8449622218285445210325),(140,8892344075504718643415),(142,8486470664937018941593),(146,1013428673683046545),(147,140204444147764),(150,1035945025236574313),(151,126459139006569),(152,1085493419378925781),(153,131956496408688),(154,69521204589672050898428057),(155,9076662876009137332276),(156,7969961819876021739673),(157,1013428127551135879),(162,1080987613143760951),(163,117659959230615),(165,70126147159862378658979993),(168,84627943612266493228793864),(169,2039910),(174,4706091024657948218013163070283936),(175,123709756735703),(176,8560320698774942154901),(178,314470925970277396723415048262),(179,38387453493360439492550676),(180,314470925970277396723616374863),(181,9113736533434378256436),(184,7969700589106730508421),(189,1108018014988288175),(193,1117016417478819960),(198,121508518396059),(199,1022658462396072986221040287822),(202,125906699345972),(204,123323420617480157859676189),(205,609136020865042665324292497545),(207,123708011380760),(209,819724409534857270),(210,1035897191648772182),(211,1085494519159070932),(214,1085494519158989007),(215,864760405808562240),(216,995401077208121372),(217,1008875593884500054),(218,132506520617124),(220,628947897750361596845895303334),(223,15238051037011849756759),(228,28412966787176825094217735),(231,1085494519158988993),(235,96725429335512629555666989),(236,520002636821649543918495982894040652111925),(240,968380035039068307),(250,1441218405574565913),(251,1126031863540318380),(255,83571004596248),(262,93090977751907603291717638),(264,11611185204),(267,11074052148),(268,15369281588),(271,1040432129505288244),(284,126458199482470),(286,9076662876008936013876),(287,16711688304),(288,58492522465413235592721545631300321309),(290,128103373414452),(295,1697923584334684185),(300,12987016787981905813536),(310,6973666485515062149185),(311,8892299034558830247988),(312,12819341489),(313,72238003618342918676676640),(314,124826276857169123924754470),(317,132506655170733),(318,118209782014004),(326,6287802010311564384735479185162244),(329,1052364497245899770231578312751),(330,69827109331009),(331,1085495065290506376),(332,136355548889175),(333,8560325178182092259462),(334,100617193644182),(338,123709285892160),(343,9076766458802043297844),(347,120957957349428),(352,103364361756724),(355,1697926886628008001),(359,9076816018191838306356),(360,2231322579063421482364384059899926),(361,74357129233564152592744544),(365,572023679639543833),(370,2454332512987560175262018752946198),(371,107598567378292548068614221),(372,12282388532),(373,12550823988),(377,9076816011044274528403),(379,968374536339898420),(380,12282339380),(389,103914923008052),(390,95669055684660),(391,103366039601204),(392,97867541938228),(393,846774597487591476),(394,103365100077108),(396,4686017990757257240601),(398,6896603643066257636832965005320244),(401,12545173134338767101957),(404,9076766462650870865972),(405,7047507517102942773384),(406,104465886920854),(414,74357276848051338073260085),(417,869299194304897169),(419,1396185707164614681),(421,8892344074404938571983),(435,2250764014361342476316),(436,609131789255612997773428842548),(439,10268852361),(440,12685107252),(442,138001326964788),(443,841828244254526122352854663188),(444,9408947488457483255860),(450,12684861492),(452,1753173),(464,1720444884026351671),(470,115461677011617815458734142),(474,8523538487),(479,116558702321757),(481,1008927826794635420),(486,788221205261983880),(487,66524816007193),(490,127555161341989),(491,38387564200851427920756801),(498,9076838541687533265049),(502,16644743255),(508,9076843019995104592008),(509,8449577176787116400692),(528,75263528333258758529654836),(529,314470925933374897526504087590),(544,117659958976566),(547,991319),(548,140201491439668),(557,1441187619047645213),(559,1013428123859877912),(562,16711950422),(563,75263602223817844864352308),(565,116560447070262),(568,15101239416),(580,136903627317395),(583,90170222338100),(587,1531339877487509524),(591,12618036868861837647879),(595,131951059804241),(596,74357424381469331945603206),(599,1753300),(600,129661980063560699528552469),(608,1085494519159038164),(618,1022593785491953435013056020567),(619,7969817682696907849860),(622,136905372737751),(627,16711360598),(628,14966907031),(630,4381532826993512918885066319781941),(633,55313042265361691200700503),(644,125358687854692),(650,120959232606368),(653,8302003220901925413017),(655,8523368657784918974599),(657,126035018123768025208995866),(660,140202699579596),(661,8892362089352666931252),(662,9408965514404019552462),(671,132506655170724),(677,8486470664936548933766),(682,9076667379610039926836),(683,959367336212602932),(684,3579082729298288107545),(689,314466089639638480372145266710),(698,8523409190181364228249),(701,38387564200849227957854240),(704,4686017987456105095197),(711,72846340916441489759248436),(726,129665559258870089339551829),(729,1044961022799544372),(745,1085493419445878836),(749,8620910540316525224013882622099503),(752,1085497267937902644),(762,38387859393794253418905662),(763,7748727257969004541000388197204007),(767,628947897750361596845895565510),(778,972894627433701428),(779,968374537145335961),(791,933476915841682148304714448951),(792,136905708413157),(801,15384967400829850394653),(802,886461786031288140784654999584),(814,124826276857168573766492182),(815,972894628239057046),(821,1013398437112578076),(824,131956831363177),(825,959372835784204340),(838,314473343563590142557753122836),(844,8523409190731657134287),(845,113945944480637461352546351),(868,4685909894467978453017),(875,93089317490890625937285126),(893,136905708314840),(905,9076811514592278274198),(915,5152266893807543788071336395907125),(925,7969961830873352577159),(927,11806425149670294986797),(931,218254266122244),(934,222652312633348),(938,2629753),(940,3547445),(946,3350799),(951,12987079838376621506589),(954,3449113),(956,3547417),(960,206716307120229),(961,1144037465621504206),(962,314470019017608721424500105241),(963,3547423),(965,136904567349461),(969,3252519),(970,8449622214436684669076),(971,3350823),(973,216060075294796),(976,222105241501740),(979,30225543850852327656562692),(981,277313379838514083846355468292),(984,67707815756635976940830868),(985,972894627769270405),(986,123159530176599),(987,117107988676660),(988,117108257235078),(992,3547447),(993,118209782268051),(996,127008962683013),(1002,3547457),(1014,217709342736460),(1017,314473646274736963220564008998),(1019,131404324462644),(1022,4686017987456105054240),(1024,8892344074404938571936),(1025,117661972529180),(1026,762641190346958535041931976724),(1027,103364361871412),(1031,3449175),(1034,1736791),(1035,911231467998003576728762228781),(1037,8377170021390408568896684271919166),(1038,13245334262553636167702),(1045,3514721),(1048,124826276857169123924820030),(1050,4464621029774571528209),(1053,3383655),(1055,3481959),(1060,4686017987458252898333),(1063,74357498046830842310082724),(1064,13909417049207180025878),(1067,3481969),(1080,139653010940109),(1084,4464580473187998277652),(1087,4464580475937247166496),(1093,123622995615113317506555912),(1101,7969961814378463568007),(1116,123710025162956),(1120,1144041305388277813),(1135,10134659209),(1141,117661972824128),(1142,968358042658816132),(1182,104465886683271),(1191,8892362084403857621044),(1198,1441187618913443869),(1205,3416421),(1212,3383639),(1213,3383607),(1219,9076694401206528942132),(1222,572023677492101152),(1223,14094708658023879335958),(1226,38387564029689350561570836),(1228,1085494519158644788),(1229,38386973855493774584840214),(1231,1062970472835752084),(1232,1396149973036736534),(1235,14363041913),(1237,84122639843380),(1238,3383679),(1242,119307280253012),(1243,119305065365528),(1246,69823436044574058253271172),(1250,131955623329879),(1251,38385793119740276307787796),(1254,140202498072628),(1256,29319587432472646057697300),(1260,55011880748640302321287221),(1263,119307280056406),(1265,557138912105304182961383907381),(1266,3416405),(1270,38387453493361539474243616),(1271,210015244525627),(1272,8892344074404938121361),(1281,38386973832963681350451225),(1283,8523395679932774555780),(1284,1121523865329606708),(1289,21103786620222760761853058180589027350),(1290,1261043633482833928),(1291,1387138925356941332),(1293,117108257234996),(1297,9150274193224595308596),(1300,14295474228),(1301,136903762026582),(1307,10537295924),(1308,117110606028852),(1310,132504104714428),(1314,990910129816936500),(1316,42207978933214922353553953089818779654),(1317,2040033),(1323,14093884491596093440062),(1324,103366039478324),(1328,132506252320956),(1334,12953559092),(1338,100615851122740),(1339,100616321007668),(1341,11879686196),(1342,7969817686545802666135),(1343,4686017987456105152544),(1347,12685000756),(1348,116010759012502),(1354,17114800344),(1357,1107986125392363572),(1359,124807187562548),(1362,124805576818740),(1364,100615582834820),(1365,1112521064658206772),(1366,106115154214964),(1370,106115154346036),(1375,8892393607403165581487),(1376,1387141674270367780),(1379,968358592548855860),(1380,125906363514932),(1381,11806488200064608370720),(1382,1044961022799618212),(1385,1396149973036736550),(1386,8302007694811181654068),(1387,16712007863),(1391,1031424930250530868),(1393,11437553318590417379366),(1397,100615851286580),(1400,9372053975568166846516),(1403,34156213156237184156049425),(1404,5608481308422950846488),(1408,572023677492043805),(1415,90170490822708),(1417,85772108210197),(1425,79172421296209),(1428,132505916522548),(1430,864776896871931929),(1432,75566719190002582183968928),(1436,86321663098932),(1439,11363577188362450542621),(1444,14832804046),(1446,139652338819167),(1447,1697903792789823493),(1454,136904768675993),(1455,1387144423317872660),(1456,1396151622304178214),(1458,999917329071923353),(1460,1585336894333091869),(1463,963886877013344311),(1464,106114818670644),(1467,1085491219684565180),(1469,135800693096500),(1470,7822122132367738052740),(1471,38387564200851428121960486),(1472,16711950551),(1475,1121515068766494772),(1476,16711950549),(1482,968374535333134468),(1484,1441255793130741785),(1486,1107994922022486151),(1488,38387490413869084560539692),(1490,14093884491595489222703),(1491,972869339471618183),(1494,8892344072205848141984),(1497,1396149973036736519),(1498,96718751479049958212427805),(1505,1860039978256965687),(1512,137455128584380),(1521,9408947485158881575094),(1526,1144019871287713966),(1551,139650191073343),(1558,36574175475913290428973073),(1564,125352446664809),(1584,16711868629),(1587,1720444883154198590),(1591,14094708658023879335961),(1592,4685909893919564873760),(1603,29319587351400703724855321),(1604,1819487788119474205),(1605,1720444884026662967),(1606,17114439868),(1610,14094708658021262041135),(1613,1396149973036711961),(1617,118209782145156),(1639,13208337187768912502791),(1643,115465402853049207104331808),(1655,179776191578188),(1659,45639348046437997980360724),(1665,8412688192243149996164),(1672,1616826354777866278),(1673,1824027674583752780),(1674,1783495277937418316),(1683,1148549861677170860),(1695,130307430326404),(1698,11437445232199360462895),(1709,16711868569),(1712,100616454529047),(1717,1126023616867565729),(1720,1013428677709955220),(1724,7084369465202650300469),(1732,7969961822626344386713),(1736,14093884491596093464641),(1750,9076770979996407218326),(1769,1116998269227687961),(1775,1387141674270367764),(1786,1585336895406874641),(1788,990910679573102780),(1789,1031444175731146949),(1801,1126029663510429853),(1807,9076770979996205965462),(1828,1085495068914892964),(1831,3468379734762796032020),(1835,12987016787982039588881),(1837,118211795460249),(1844,11806208975238779346969),(1846,1441221704109490201),(1863,11437553318590417379350),(1866,8265145769249046364316),(1868,16712081624),(1871,16712122609),(1875,11806353092076257116189),(1876,11363577191111229612061),(1896,137454792704093),(1897,1837521980522930254),(1903,1040435979809603750),(1904,136904768659609),(1916,8302034750497363517593),(1923,572023678968537113),(1924,4464580457792821968916),(1927,6973441283542319898653),(1928,544953148775776276),(1932,1040435979809603719),(1941,17114800369),(1965,1085495068646285488),(1967,123709488275604),(1976,9224480048822248685746),(1978,1026941674541514884),(1983,1396149423549374502),(1991,118207768879236),(1996,131956697145449),(2015,1585320401457225760),(2016,9187559531922454118424),(2018,3763342978061292322820),(2023,1121523860765065240),(2029,138000991617174),(2030,38387564200851427920691238),(2039,15101305038),(2077,69827109249079),(2085,7969961814378463568008),(2089,13909417040410885677094),(2102,38387453493357689371549721),(2107,7969952812676565639318),(2112,1720444884026400827),(2123,1441256888481579040),(2128,13208422760010325221414),(2131,16711983230),(2151,6715317451105015078933),(2165,106115691372716),(2166,9076667379610442629270),(2178,14831845404),(2187,11806335077677747380245),(2205,1819489987679658030),(2241,132506520879268),(2242,14093884491596093440065),(2246,1085491219885859022)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2722851 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25440a581310115 0x7c01b82391282 0x7e30c8001003a 0x245a01ccc390039) (w 0x19c400086e507ca 0x7400f86890072 0xac40e28272803f 0x3d6c2b285bd0d4a)) (q (w 0x109c08c848b0c9a 0x57c1cb808f1fde 0x427f80291206 0x7c4788f990c32) (w 0x7448b800b1246 0x11600e812f1232 0x1ee4006879505e5 0x9ec25282610a3e))) (q (q (w 0x5ec0d684ff0f92 0x1e2028c6e30b86 0x1863e480bd0b0e 0x1460008051034d) (w 0x292430786590741 0x75c5718bb30446 0x1f043ac89ad00f3 0xe5c43788630faa)) (q (w 0x23f4014890f0dde 0x170c00080510026 0x146371801d0016 0xd5406984c10e3d) (w 0x8143ac870b1582 0x14fc43782611212 0x5ec32381cf020a 0x1444a188f70dde)))) (q (q (q (w 0x742e189170dc6 0x11400f86190002 0xe8404e4045923a 0x25ec4d682b50d1e) (w 0xd7c3d78995138e 0x3b203ecea901c6 0x16d40ae85ff09d2 0x7c40509105010f)) (q (w 0x170c30c807d118e 0x23c400589230dc6 0x1a2448c8061122a 0x245c020801d0002) (w 0x1144ef801f0072 0x11434486710002 0x9b42de401f803a 0x3fbc2458a611eb6))) (q (q (w 0x7c0af808f084e 0x74000862d09fe 0x11601488ee8073 0xe4000804b014a) (w 0x116c00488d28073 0x1c4c1c589bd084e 0x4fc544832d0f86 0x427f8575046a)) (q (w 0x6dc3fe40098dc6 0xc8c7e28c95011a 0x234c72d892d0256 0x2b8c0558e8f1766) (w 0x26b400488fd072e 0x1f543e0875913ca 0x1bb4437886510c6 0x2600e80130002))))) (q (q (q (q (w 0x4e44d804f2095 0x252c0048029121d 0x245c000801f0072 0x3b2004c919123a) (w 0xcb201cc00114fa 0x49430b8d89016e 0x2c11a813f0f86 0x12e00084ff003a)) (q (w 0x2434483c111e2 0x231a027c917123a 0x27203ec01f0156 0x3142b28b5f174a) (w 0x40b88173140e 0x20d444a8e8f022e 0x13c0eb807d03e2 0x1f543e08759135a))) (q (q (w 0x2474376886f10c6 0x427f8009003e 0x4a004c01d122e 0x427f804b03fa) (w 0x2401489028027 0x246401d89170002 0x18a401b80508013 0xde0048917123a)) (q (w 0x35e486788050c85 0x21a025c3c11186 0x28402581f10ab6 0x13fc00e800b11e6) (w 0x170c00986e30c52 0x1d64432800100c2 0xe5c03c404b90de 0x1f043ac89ad0096)))) (q (q (q (w 0x1bb443788630faa 0x1b8c314801d0016 0x114000404b8b86 0x14609c8000809f) (w 0x109c1f384970d31 0x285c1028acd0bca 0x1e62e1800109fe 0xea42b2808d01e1)) (q (w 0x38c33581b10b6a 0xcf403c80d101ca 0x1b8c31484ff0142 0x279443787590b86) (w 0x1bb443189ad10ca 0xa9400e8013009e 0x245c025800100c2 0x7c00480370d12))) (q (q (w 0x247400089170052 0x2924095820c8097 0x2d8439f8bb31342 0x68c00586e3183e) (w 0x26c00e86890026 0x21bc3ea87c10eb2 0x69431485c30dd6 0x7401b89170096)) (q (w 0x246400485c7003e 0x4e029801c8013 0x7e39188c10011 0x1d400f80530029) (w 0x200fc01d0012 0x7c11c40378cbe 0x7e00e800909a6 0x7c00e803d0069)))))) (q (q (q (q (q (w 0x12e00e80530bd6 0x53417f80a70601 0x13ec028404f8002 0x74029803a80c3) (w 0x1460f780508077 0x14c4436882b16d1 0x1ee403cc4cb0dde 0x13ec25288c50a3e)) (q (w 0x7400089071cb6 0xec02585eb003e 0x18402a40138026 0x231c009800103de) (w 0x1ee403c801c8097 0x15427d84a50e76 0x4c01d85eb003e 0x12bc009c04b0002))) (q (q (w 0x4c2f5801f004e 0x26b42fb4013803a 0x7e431905312f2 0xee2fa84d91061) (w 0x1d32025c055095d 0x1e8414687a7199e 0x3341e8838d04ca 0x396c00181e31d4e)) (q (w 0x3514431883b0faa 0x643e0895505be 0x6bc3938ac11bbe 0x1d64252800109f6) (w 0x4c00586ed10de 0x7402584d30346 0xc7af81b28007 0x6bc3938ddf018a)))) (q (q (q (w 0x68c252800109f6 0x1bb4437875909a6 0xe00e804b0016 0x1b5c3f682070e8d) (w 0x2ecc3328ba10256 0x27bc4c7876f1f7e 0x1dc1d485771916 0xb7c1498e5b118a)) (q (w 0x21ac000890d11de 0x26b443787590f82 0x1bb4436882b10c6 0xc00e80130096) (w 0xc00e86ed058e 0x2ddc276890e8033 0x3d7c062887906aa 0x13ec00e88ef1212))) (q (q (w 0x76446940558002 0x26b43ac80011cb6 0x1f04747811710c6 0x2ecc02780d310de) (w 0xe5c0558e8f0146 0x1d643e0886305be 0x12cc00e86ed10de 0x134c004800109f6)) (q (w 0x396c4ec40618096 0x64004805500c2 0x7402584d30002 0x9c02540038006) (w 0x278a00cc01d0006 0x1eaa027c04f02be 0x2d3c4c683c903aa 0x13fc0f8804e80ab))))) (q (q (q (q (w 0xb7c00088c9124e 0x1f540eb8054809f 0x4ac1cb8bb30eb2 0x1bb443787c11d1e) (w 0xc8c00d4055803a 0x15489d874d1232 0x2ac43289e50eb2 0x3a3c09583971766)) (q (w 0x134c00482df0bb6 0x21bc3e088631076 0x7402586ed10d6 0x15432d801680ab) (w 0xc3ac87d5009e 0x176c74780ab135a 0x134c00c800905be 0x2ecc43588631076))) (q (q (w 0x1bb443787c1072e 0x463200bc01d0096 0x23f2027c5bd0696 0x1a6a02ac8f71002) (w 0x159402385b508ea 0x20c413a873f2102 0x7c402a865b230a 0x16041ce88c30ab6)) (q (w 0x26b4004886f0faa 0x7426986ed10c6 0x402588f709fe 0x13a00bc019002e) (w 0x13fc0af866b0362 0xc8c48540479212 0x322410281b50e9a 0x11c59f86d706aa)))) (q (q (q (w 0xc7c5d9890f0256 0x27943ac83a909da 0x448484ff10ca 0x134c00482df0bb6) (w 0x21bc3e088631076 0x7402586ed10d6 0xc00b890511de 0x12c26980350032)) (q (w 0x6c48c4003803a 0xf4004861f0c3a 0x74001804b09a6 0x248c481801d1602) (w 0xe00e804b0016 0x16941a48bd1094d 0x340c0618531031a 0x1bc0e286c50996))) (q (q (w 0xdc83b84a9001a 0x45c37f87b302ea 0xea42bb831f0e5a 0x1ee425282df0026) (w 0x12c01384fb0e76 0x26b44158001003a 0x21bc431886d0f82 0x5e00e80030dda)) (q (w 0x6602580510001 0x7400b812d004d 0x5e001804b0026 0x5c00e802b0095) (w 0x6e01488cc802f 0x1b5c16b863307a9 0x1ee40fe89431a06 0x129439d87b3006e))))))) (q (q (q (q (q (q (w 0x24fa01ec0010096 0x32243a681b50086 0xc0c10280291286 0x17459f80e306aa) (w 0x88c08b812b007a 0x13b4569831f1766 0x176c3ac83c10752 0x2416f88631076)) (q (w 0x21ac43787c109a6 0x6400d801d0dda 0x44ef80010096 0x247a00cc04b09a6) (w 0x641e0861f014a 0x12c269801d0012 0x12c26980170136 0x23c400183c1003a))) (q (q (w 0xb0c2ee80648007 0x3f41de83ff0406 0xfe417788710992 0x8cc5ce878309ae) (w 0x36b43d98e1f00ae 0xdc2a5811d16ca 0x166c01384fb094a 0x1b9c00e800b0026)) (q (w 0x12c0008003027e 0x4c0cd836e8013 0x4001813f0dce 0x7c401c400b8096) (w 0x400489df1232 0x26001804b09a6 0x240c4638b010039 0x12c00e802b0012)))) (q (q (q (w 0x7f4005904a8013 0x24001804b0002 0x5e01389188017 0x7400b84fb0269) (w 0xc02580130002 0x13fc00540038012 0x6000804b0006 0x86430a8b7b013d)) (q (w 0xfec25284fb1436 0x45228b490002 0x41c28e128007 0xe00189a68013) (w 0x2dec4da86fb1241 0x450d84b30432 0x416740038006 0x174c6fd800b84c2))) (q (q (w 0x170c4cc81ad02f6 0x158a009c0010dc6 0x4a4501839705ca 0x196c18c401783d2) (w 0x214408b881a8033 0x6e32d839710c6 0x2b2200ec003115d 0xc4a013c27d0f6e)) (q (w 0xa6000807b098e 0xa41aa87551769 0x9bc48140298122 0x1b3c00488c70052) (w 0x392448c85e10d8e 0x4c432386330026 0x14c01a801d0432 0xb6c48c40098002))))) (q (q (q (q (w 0x1bca009c053006a 0x1b8c338891d0036 0x13dc07b811505a6 0x4c2cd8f5f0aa6) (w 0x448f8053006a 0x4c16d80408027 0x7402980350012 0x23c400080268013)) (q (w 0x3c22004c9a70012 0x2482009c87f1ac2 0x460a013c0090f16 0x2482014c0010432) (w 0x18d404a40098012 0x2a1c151884e8057 0xba40ca8ac90842 0x431a82190db6))) (q (q (w 0x240c2988a08806f 0x196c478807f0f0a 0x247c48e8919118e 0x28a401b800101e6) (w 0x7400186350056 0x245c48027122e 0x1fc47840038002 0x429a00ec91d1232)) (q (w 0x24f2001c0090006 0x8cc124824d04e2 0x4768831c8013 0x2be423a89d0804f) (w 0x1fdc07780931162 0xb140268249001a 0x2a1c1b880c5005e 0x178454f8aa507ce)))) (q (q (q (w 0x86400186471c92 0xa6a015c0010c66 0x22fa017c00d00da 0xde45e802d052a) (w 0x93453d822f0619 0xe6000806704a2 0xb041268231150d 0xe4006802f00da)) (q (w 0x90201cc001091e 0x319c48f88c703c6 0x26b443787d5072e 0x1bac436882b10c6) (w 0xd4001891511e2 0x2c3c01c86191242 0xdc000802b0432 0x18c483402b8006))) (q (q (w 0x240a01bc0011166 0x22bc015800100c6 0x19c14b8a868057 0x14fc724802f153e) (w 0x410c848f0c66 0xac0018814805f 0xe1436380268057 0x18cc10c86471c92)) (q (w 0x5c498403d8002 0x21b200bc075005a 0x240434686ef0962 0x5e016801711e6) (w 0x8ac02f865b057d 0x1e4c3a387ad1116 0x335c68a8d131da6 0xcfc07483a11efe)))))) (q (q (q (q (q (w 0x4133853906ce 0xf3c14a81a28087 0x5e0158003002e 0x31409081d31e21) (w 0xb6c4898a6d062a 0x4001802d0432 0x248447880170056 0xae0e9857a802f)) (q (w 0x458780fb0045 0x18d40b586f68047 0x400180170432 0x11e0008384802f) (w 0xa47f784870a55 0x400b802f116a 0x12e0008310805f 0xc4a026c001061d))) (q (q (w 0x418a404f8002 0x15600080ee80a3 0x3fa02bc00101ed 0x4085405d8002) (w 0x18600082e880bf 0xc2a032c00105d5 0x4536406d8002 0x1de0008a2280df)) (q (w 0x29da03cc00114e9 0x4543407b8002 0x1fe0008a9a80fb 0x2ab2043c0011555) (w 0x455a408b8002 0x24600089cc811b 0x1fda002c0010009 0x452c40938002)))) (q (q (q (w 0x26e0008ac6812b 0x2baa04ec00115bd 0x4578409f8002 0x28e0008b0e8143) (w 0xada052c001146d 0x459440a78002 0x2b600081268157 0x28e2057c0011451)) (q (w 0x411e40b78002 0x2fe00087b6817b 0x155205cc0010171 0x404b40c18002) (w 0x30e00082f6812f 0x19ca063c001130d 0x44d540c98002 0x33600080fa8197))) (q (q (w 0xc2068c0011435 0x459c40318002 0x356000894e81a7 0x163a06cc00115a9) (w 0x42d940dd8002 0x38e000821881c3 0xde2031c00100c5 0x422440e58002)) (q (w 0x3ae000880681d3 0xdd2076c00116e1 0x41b440ef8002 0x3de000821e81e3) (w 0x1a207cc001042d 0x410840698002 0x3f6000846681f7 0xaba07fc001170d))))) (q (q (q (q (w 0x424741018002 0x42e00082448207 0x2b22087c0010329 0x416041118002) (w 0x45600081368227 0x9f208ec00105f1 0x42ab411f8002 0x60008328824f)) (q (w 0xe2017c02f123d 0x9a01cc0e30c52 0x23343638e6906aa 0x38c319803d1c92) (w 0x21944f2886f0faa 0xe5c32389270dde 0x5c001802d128e 0x242407180d4804f))) (q (q (w 0x250c0018017004e 0x18c2013c017005e 0x9c4a289430db2 0x5c3da4027802e) (w 0x5c01389330006 0x3fbc24380dc804f 0x18cc0718029036a 0x33a01ec0270053)) (q (w 0xbc1e0803d029a 0xbc0408956805f 0x9c0a2803d004e 0xc4e24027807a) (w 0x9e01e80271272 0x5c47b802911f9 0x5c48c4027804e 0x240c4ef801a8053)))) (q (q (q (w 0xa403884d3115e 0x9c34486710dda 0x22ba00bc91d002e 0x248200bc0170072) (w 0x5c5c088bd0112 0x19c400c40178052 0x6600b80270d12 0x1a24338824f0de5)) (q (w 0x243200bc017004e 0xa400c801700e2 0x5e01480811242 0x661308065009d) (w 0x102c118800b084d 0x2e371860d0c1e 0x6604982310031 0x2c00c80df0371))) (q (q (w 0x940b086e3020a 0x38c2f1844507fa 0x9c34487230006 0x5c2e1862901c2) (w 0x22bc04b89208017 0x1ad468890a0802f 0x5fc29140198fe6 0x1c042be85370936)) (q (w 0xe240018b6e804b 0x54497400b8016 0x2c01a8920802b 0xc005801500ea) (w 0x2e478800b214e 0x22c406586330011 0x43c0718003125a 0x22ea004c00b0222)))))))) (q (q (q (q (q (q (q (w 0x1b9c30b884f0c66 0x8b40048075122e 0x43c071806100fa 0x8b442740098016) (w 0x392403e86c1002b 0x184001892d0c66 0x9e005810f01c6 0x18cc00ac01500f9)) (q (w 0x38c03089570053 0xcc2017c00b021e 0x21bc08b87d5212e 0xd5403086ef1e22) (w 0x1a408880c5021e 0x18d400a40398016 0x1843738039005e 0x24005810f01c6))) (q (q (w 0x32004c0270712 0x2c071809d0206 0x1bc014890e802b 0x2c08780e300c2) (w 0x23448340298012 0x2c03a80290dce 0x26013800901c6 0xcbc65180210655)) (q (w 0x18403e822d00fe 0x1b9c088810f01c6 0x237c19540218016 0x184116807f065e) (w 0x2c088810f01c6 0x19c14e8246804f 0x38c04e80151552 0x22c200ac00b045a)))) (q (q (q (w 0x24bc30f80150026 0x1f411680270db6 0x444062810f06aa 0x2e449580690012) (w 0xe22004c0030016 0x23aa004c0090042 0x38c0058003011a 0x24ea001c0210012)) (q (w 0xb6c479400985b6 0x2dc04a800c8017 0x17c07c804a8027 0x3402b80bc802b) (w 0x18408f80151946 0xa5448c40158dce 0x3bc07d81f68043 0xc02380cd0146))) (q (q (w 0x240c0108920804f 0xd3407d82608043 0x3402a809b00a2 0x47c03e80298226) (w 0x32017c1010002 0xa201cc0a500f2 0x404000811f17da 0xa603188ae8003)) (q (w 0x14201ec06f1479 0x2fc027c00d01f2 0x1bc0094051816e 0x23c2009c061023e) (w 0x84014801305b6 0x43b401c8b7c80ab 0x47c045811d012a 0x1bc03180610dce))))) (q (q (q (q (w 0x13e069804e80af 0xa402a80570015 0x784006400b8042 0x15608f80fb01f2) (w 0xb7402fc0c501d9 0x4840e383471e22 0x21bc3e080af119a 0x22d400988f70dde)) (q (w 0x84005892700c6 0xb6c01480208017 0xa602a808c8027 0x4c259805711e1) (w 0xdda009c0210016 0x1aec2c2857d00be 0x326c63780d705ba 0x21bc3e081210752))) (q (q (w 0x218c4d6886513ca 0x2c03188b50dde 0x23da005c0210026 0x84009800b0052) (w 0xdc00489328017 0x2601083c10016 0x218c29a818f0fd9 0x1bac424847708f6)) (q (w 0x24e42df865b0176 0x3c6401e893701ce 0x1bc08e805121d6 0x24d406488cb03be) (w 0xc03083c1006e 0xd0c6fa88988027 0x43ac01e893900de 0x2d342d64029823a)))) (q (q (q (w 0x1e04436882b0052 0x474875803d1272 0x2447a8013124a 0x1c8c00589351266) (w 0x2649080030042 0x1ec05080f91729 0x2e36c811f01a6 0x245a009c0031235)) (q (w 0x3c2010c00918c2 0xa636c8501019a 0x46c56580430795 0x1f043bc882b110a) (w 0x210441f881d0faa 0x1e6c3f080db1086 0x6442988539020e 0x186c32d8019044a))) (q (q (w 0x1b241cb81e918e2 0x22bc48f8033122a 0x11c052804f0052 0x1b6474f80210026) (w 0x2c4788009122e 0x247400489170e46 0x2e481800901e6 0x2204203802519dd)) (q (w 0x15dc12c8d9107ae 0x206c411883305ce 0x186c2df8033027a 0x88c1e6401983c6) (w 0x45c16e82d10406 0x5e40ba804b00fa 0x3402e80f90226 0x4c30d83970032)))))) (q (q (q (q (q (w 0x841df89150cb6 0x1224280800b118e 0x2448b8b5d0216 0x6400088f08033) (w 0x3a7c391891f115e 0x247400489170db2 0x122000c00901e6 0x24541df891d1626)) (q (w 0x1b6474f891f029a 0x245c010800101e6 0x2464481800b0012 0x14c40f985148003) (w 0xac1d489ed1646 0x20c03781d30aee 0x3cc48e865b0782 0xefc58981668017))) (q (q (w 0x23c448a865b0016 0xf040798083123a 0x15c11f804100c6 0x41e0800918c2) (w 0x4fc0504001922e 0x2e1f680008013 0x23ac3778397003d 0x42b784d3125e)) (q (w 0x6600080750016 0x1bbc1cb862d0c5d 0x134c49788eb1256 0x1d400c800b0002) (w 0x6600082990002 0x49c55489b50f61 0x24bc03b88ff013e 0x403a8447117a)))) (q (q (q (w 0x1f402840198032 0x6200fc22d0466 0x3a6200cc0011ba6 0xe2448f86e9136e) (w 0x8600084d30032 0xc5c079801d1205 0x8600c80210002 0x9631b8ee11f9d)) (q (w 0x3f04014c12701f9 0x245401288bb11fa 0x240c36d801c804b 0x7600080f31d3e) (w 0xae3b2803f0385 0x84012801d123d 0x400c84d30712 0x760ff88bc8033))) (q (q (w 0x37e2010c44111fd 0x48c4cd85311eea 0x1c01e81df0716 0x2bc028895711aa) (w 0x18c00e806f00a6 0x18c26985110006 0x2c2003c0010032 0xf0403a892f076a)) (q (w 0x8fc00380010032 0x284c83640078032 0x15bc0f481291406 0x661cb80070002) (w 0x20ac04280271005 0x1bbc437886d0faa 0x2414497801903fe 0x1c34484d30016))))) (q (q (q (q (w 0x2532012c00100ea 0x8e2013c0030a12 0x203c24f4033837e 0x3f7452b82291106) (w 0x134c2798032807b 0x2c497878110c6 0x1d40128021004e 0x1c000856f09a6)) (q (w 0x66408b802a8043 0x231c08581e302ea 0x22bc05780d11dc2 0x89444488230f0e) (w 0x26dc0b480b515ee 0x186c32d842314ae 0x12cc37480010ade 0x240c0a98397000e))) (q (q (w 0x240a012c0210026 0x23c200cc0250032 0x1ba445789b70052 0x186c0b240258966) (w 0x1e1c14781c28053 0x295c3cb8889007a 0xe2c08b81991fba 0x135419783331046)) (q (w 0x231c03086db003e 0x4c30d80af11e2 0x2bc59681530ade 0x1c0108019004a) (w 0x3fc45740138002 0x6625986e9136e 0x4c010c8150001 0x16415480a68027)))) (q (q (q (w 0x14c4200824707ba 0xb5403581470446 0x231c5bf8b690052 0x14405b891b112a) (w 0x208c72b806f015e 0x18c2b784d30cba 0xc00c8129062e 0x30200cc0f3123a)) (q (w 0x21c478801f023a 0x2c00c800300de 0x4c00386890002 0x3fba000c9190042) (w 0x2405580c70a36 0x1b9c00087230202 0x2940f88022800f 0x4ec006400b89fe))) (q (q (w 0x298408980eb084e 0x27c2009c4ff02be 0x7545d6888d1fde 0xd544ae887f038a) (w 0x1bb443787d50026 0xe5c48f800b09fe 0x109a00cc8af0002 0xb147ad812f011e)) (q (w 0x1864009815f00fa 0x3e6400fc00309fe 0x400c88af0006 0x3c3c4614019922e) (w 0x2c0038013003e 0x1b9c01740218002 0x64457802111fa 0x121c55f4019922e))))))) (q (q (q (q (q (q (w 0x8603e8fef0e2e 0x3e40368f8f02e9 0x1aac0858093048e 0x22e42d7864d1eb6) (w 0xb1401088010232 0x2e044ab801300fa 0x22f2011c00109fe 0x245c01188bb09ba)) (q (w 0x1c6200cc0010032 0x109c396864d0dfe 0x8408c834b0aca 0x1f443182c5135a) (w 0x57c00f80130dda 0x1141d4800109fe 0x18c4878001000e 0x22b2003c019006e))) (q (q (w 0x640008007033e 0x18c6ad8910800f 0x6401b800708be 0x1bbc12780078002) (w 0x3f6c11a8f708027 0x3425681410f86 0x1b9c08f811d012a 0x23c400cc00300c2)) (q (w 0x21bc3ea8e6d06aa 0x7e00380130dda 0xe740618b1319ed 0x6411a803906aa) (w 0x4bc48a8069023e 0x400f800f11e2 0x4c1e08007029a 0x166c02040078006)))) (q (q (q (w 0x245c003800f8002 0x1a40848018800f 0x3e6400f89388027 0x200fc003000e) (w 0x1c00f890f0266 0x1c5c08920800f 0x111c003c9170002 0x267c0188d3e803f)) (q (w 0x34428281831ae2 0x22f426980010006 0x24bc03a80068043 0x7e00f80070042) (w 0x1a010cf07000d 0x8404c4023876a 0x248400f80070002 0x8c56b846a803f))) (q (q (w 0x7c31b8e990a06 0x7a010c001000e 0x1c4e280011712 0x45c09240078042) (w 0x6c42888991166 0x196c00086ed185a 0x231a00dc0070c36 0x22bc00089170016)) (q (w 0x49407588ec8017 0x29fc44e835501b2 0x1c4a68c39185a 0xc00084ff073a) (w 0xe7400d8016803f 0x6e00084ff0396 0x5dc44f8d6b140d 0x4f40338125075a))))) (q (q (q (q (w 0x26b40758113001a 0x30b453f886306aa 0x13fc1ce80070dda 0x7c00d80170002) (w 0x6e0e58001122e 0x7c00d8621002d 0x448b81cb000e 0x2e00588f1115e)) (q (w 0x3be40398d6b174d 0x1f402e80c7001a 0x40400481150186 0x1c8c27f86e7027e) (w 0x2c1e089170002 0x22f431080128013 0x1c00488b3116e 0x423280030016))) (q (q (w 0xc1e788f88013 0x1f540fa80088017 0x2c31086ed10de 0x248447880070012) (w 0x4e5cc80188017 0x191440b908101e9 0x21944b5865b0b7e 0x215c43189ad1076)) (q (w 0x5e00386ed10d6 0x4e00580130011 0x16c195401b8eaa 0x45c651815101f2) (w 0x2354116807f065e 0x6401c892f00fa 0x1841e0811f002a 0x4c3e787750dce)))) (q (q (q (w 0x2600580090036 0x245c0048b810001 0xec4314009801e 0x243768851072e) (w 0x264003865b0c42 0x2426980270002 0x1f5400b400b8dd2 0x188403486ed10de)) (q (w 0x110400386e9004e 0x26400484d30016 0x22005c0090002 0x3c1c00e400fa076) (w 0x254059800d01ee 0xe2c43f8355009a 0x26476f833300d2 0x9c3108001046a))) (q (q (w 0x1b9403080070dd2 0x2c11c800f0882 0x4238800909a6 0x440a80088003) (w 0x445a003c0350003 0x15645e18e4f0f96 0x12004c3950ae2 0x393c3b880a90022)) (q (w 0x4a42b880091786 0x4491400583d2 0xb402980068013 0x321a003c9210012) (w 0x72450a400b872a 0x15c40028bc30ee2 0x362738006800b 0x32341e18e950a59)))))) (q (q (q (w 0x2a52007c7070e3a 0x4600380090a0e 0x2452006c0750019 0x36457800d0022) (w 0x2a5448c80051455 0x2400688f11712 0x14a45f14005800e 0x11c6938c8d04ba)) (q (w 0x1600289148023 0x3cac36c83c10021 0x231a008c003000e 0x248c47880110016) (w 0x141c4800d03d2 0x4341c440018002 0x60008005000e 0x400380ad0011))) (q (w 0x131407240019206 0x1c54a86d50122 0x1600480030002 0x39400781a91661) (w 0x1bc38380e90122 0x40048f2b0daa 0x292c0028003000e 0xe))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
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
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h62 h64 h79 h92 h100 h122 h126 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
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
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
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
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2722851 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3707,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z824 u79 79),Z1765,Z2623⟩,⟨⟨(R Z298 u69 69),Z3882,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1128,(R Z2033 u36 36),(R Z2854 u117 117)⟩,⟨⟨Z500,Z4064,Z500,Z500⟩,(R (R Z1311 u28 28) u58 58),Z2259,(R u57 Z3117 57)⟩,⟨(R Z643 u5 5),Z1543,(R u15 Z2400 15),Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z934 u81 81),(R u101 Z1889 101),Z2658⟩,⟨⟨Z403,Z3914,Z403,Z403⟩,(R u85 Z1159 85),(R u57 Z2080 57),Z2888⟩,⟨⟨(R u15 Z518 15),(R (R Z4111 u36 36) u100 100),(R u15 Z518 15),(R u15 Z518 15)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2291 37),(R (R u126 (R Z3210 u122 122) 126) u128 128)⟩,⟨Z698,Z1566,(R (R Z2456 u44 44) u64 64),Z3524⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3791,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u84 Z1019 84),(R u101 Z1935 101),(R (R Z2775 u53 53) u62 62)⟩,⟨⟨(R u65 Z449 65),Z3944,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u84 Z1213 84),Z2152,(R u121 Z2936 121)⟩,⟨⟨Z554,Z4134,Z554,Z554⟩,(R u21 Z1462 21),(R Z2352 u62 62),Z3317⟩,⟨(R u15 Z748 15),Z1606,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3579⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3854,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),Z2814⟩,⟨⟨Z477,Z4040,Z477,Z477⟩,(R u57 Z1242 57),(R (R Z2195 u44 44) u59 59),(R u121 Z3038 121)⟩,⟨Z595,Z1514,(R u126 Z2375 126),Z3353⟩,⟨Z792,(R Z1656 u128 128),(R Z2588 u122 122),Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3715,(R u65 Z21 65),(R u65 Z21 65)⟩,Z901,(R (R Z1788 u33 33) u36 36),Z2632⟩,⟨⟨Z332,Z3886,Z332,Z332⟩,(R u21 Z1132 21),Z2046,Z2859⟩,⟨⟨Z504,Z4070,Z504,Z504⟩,Z1320,Z2268,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R (R Z665 u69 69) u79 79),Z1547,Z2411,Z3488⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z957 u17 17) u20 20),Z1905,(R u84 Z2677 84)⟩,⟨⟨(R u1 Z411 1),Z3923,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u85 Z1169 85),(R u121 Z2100 121),Z2908⟩,⟨⟨Z522,Z4116,Z522,Z522⟩,Z1381,(R u101 Z2313 101),(R (R Z3232 u59 59) u64 64)⟩,⟨Z710,(R u15 Z1572 15),(R (R Z2461 u44 44) u64 64),Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R u84 Z1037 84) u92 92),(R u101 Z1939 101),Z2791⟩,⟨⟨Z462,Z3950,Z462,Z462⟩,Z1217,(R Z2164 u122 122),(R u121 Z2940 121)⟩,⟨⟨(R Z563 u79 79),Z4141,(R Z563 u79 79),(R Z563 u79 79)⟩,(R u85 Z1481 85),Z2356,Z3322⟩,⟨(R u15 Z779 15),(R (R Z1628 u28 28) u64 64),Z2548,Z3613⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R Z2829 u53 53)⟩,⟨⟨Z481,Z4046,Z481,Z481⟩,(R u121 Z1265 121),Z2214,Z3052⟩,⟨Z604,Z1527,Z2385,Z3408⟩,⟨Z796,Z1729,(R Z2593 u122 122),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3721,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z920 84),Z1811,Z2643⟩,⟨⟨(R (R Z348 u69 69) u79 79),Z3902,(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u21 Z1142 21),(R Z2058 u100 100),Z2869⟩,⟨⟨Z508,Z4076,Z508,Z508⟩,(R (R Z1338 u92 92) u122 122),(R Z2274 u100 100),(R u121 Z3150 121)⟩,⟨Z671,Z1557,Z2420,Z3500⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3774,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z969 84),(R u37 Z1910 37),Z2684⟩,⟨⟨Z429,Z3929,Z429,Z429⟩,Z1182,(R Z2112 u97 97),(R u57 Z2923 57)⟩,⟨⟨(R u15 Z530 15),Z4123,(R u15 Z530 15),(R u15 Z530 15)⟩,(R Z1390 u92 92),Z2329,(R Z3237 u59 59)⟩,⟨Z722,Z1584,Z2474,Z3564⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u84 Z1041 84) u92 92),(R u37 Z1959 37),(R u126 Z2796 126)⟩,⟨⟨Z469,Z3954,Z469,Z469⟩,Z1222,(R Z2169 u122 122),(R u121 Z2944 121)⟩,⟨⟨(R Z586 u28 28),Z4150,(R Z586 u28 28),(R Z586 u28 28)⟩,(R u85 Z1490 85),Z2366,Z3328⟩,⟨(R u15 Z783 15),(R (R Z1632 u28 28) u64 64),(R Z2563 u58 58),Z3617⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3866,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1104 85),(R u101 Z2000 101),Z2839⟩,⟨⟨Z489,(R (R Z4053 u36 36) u100 100),Z489,Z489⟩,(R u121 Z1277 121),Z2220,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨Z613,(R u126 Z1533 126),(R u15 Z2389 15),Z3432⟩,⟨Z816,(R (R Z1734 u33 33) u36 36),Z2604,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3742,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z924 84),(R u37 Z1873 37),Z2647⟩,⟨⟨Z375,Z3908,Z375,Z375⟩,Z1154,(R u57 Z2067 57),Z2882⟩,⟨⟨(R u15 Z513 15),(R (R Z4105 u36 36) u100 100),(R u15 Z513 15),(R u15 Z513 15)⟩,Z1352,(R u37 Z2281 37),(R (R u126 (R Z3205 u122 122) 126) u128 128)⟩,⟨Z687,(R u15 Z1561 15),(R Z2434 u79 79),Z3517⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3783,(R u1 Z91 1),(R u1 Z91 1)⟩,Z979,Z1931,(R Z2694 u100 100)⟩,⟨⟨(R u65 Z441 65),Z3933,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1197,(R (R Z2138 u44 44) u58 58),(R u57 Z2927 57)⟩,⟨⟨Z542,Z4129,Z542,Z542⟩,(R u21 Z1449 21),Z2340,(R Z3260 u128 128)⟩,⟨(R u15 Z734 15),Z1597,(R Z2485 u128 128),Z3574⟩⟩,⟨⟨⟨Z139,Z3830,Z139,Z139⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),Z2806⟩,⟨⟨Z473,Z4034,Z473,Z473⟩,(R u84 Z1227 84),Z2188,(R u121 Z3028 121)⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4164,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1503,Z2370,Z3339⟩,⟨(R u15 Z787 15),Z1646,Z2579,Z3632⟩⟩,⟨⟨⟨Z287,Z3872,Z287,Z287⟩,(R u85 Z1109 85),Z2020,Z2849⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,Z1293,Z2252,(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨(R Z617 u92 92),(R u126 Z1539 126),Z2394,Z3439⟩,⟨Z820,Z1757,(R Z2615 u59 59),Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3708,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z827 u79 79),Z1782,Z2626⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,Z1129,(R Z2034 u36 36),(R Z2855 u117 117)⟩,⟨⟨Z501,(R (R Z4067 u36 36) u100 100),Z501,Z501⟩,(R (R Z1312 u28 28) u58 58),Z2261,(R u57 Z3118 57)⟩,⟨Z650,(R u126 Z1544 126),(R u15 Z2401 15),Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,Z936,(R u101 Z1891 101),(R (R Z2670 u20 20) u36 36)⟩,⟨⟨Z404,Z3915,Z404,Z404⟩,(R u85 Z1166 85),(R Z2086 u33 33),Z2889⟩,⟨⟨(R u15 Z519 15),(R (R Z4113 u36 36) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,(R (R Z1366 u28 28) u59 59),Z2299,Z3211⟩,⟨Z699,(R u15 Z1569 15),(R (R Z2458 u44 44) u64 64),Z3525⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3792,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1025 84),(R u101 Z1936 101),(R (R Z2777 u53 53) u62 62)⟩,⟨⟨Z455,Z3945,Z455,Z455⟩,(R u84 Z1214 84),Z2154,(R u121 Z2937 121)⟩,⟨⟨Z558,Z4137,Z558,Z558⟩,Z1470,(R Z2353 u62 62),Z3318⟩,⟨(R u15 Z749 15),Z1609,(R u121 Z2516 121),Z3591⟩⟩,⟨⟨⟨Z172,Z3858,Z172,Z172⟩,Z1076,(R u101 Z1987 101),Z2815⟩,⟨⟨Z478,Z4041,Z478,Z478⟩,(R u57 Z1245 57),Z2201,(R u121 Z3039 121)⟩,⟨Z596,Z1517,Z2377,Z3359⟩,⟨Z793,(R (R Z1657 u92 92) u128 128),(R Z2589 u122 122),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R u65 Z25 65),(R u65 Z25 65)⟩,Z903,Z1808,Z2639⟩,⟨⟨Z333,Z3895,Z333,Z333⟩,(R u21 Z1133 21),Z2051,Z2862⟩,⟨⟨Z505,Z4071,Z505,Z505⟩,Z1331,(R Z2270 u100 100),(R u126 (R u121 Z3138 121) 126)⟩,⟨(R (R Z666 u69 69) u79 79),Z1553,Z2413,Z3489⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z959 u17 17) u20 20),(R u37 Z1906 37),Z2678⟩,⟨⟨(R u1 Z415 1),Z3924,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u85 Z1170 85),(R u121 Z2102 121),(R Z2909 u128 128)⟩,⟨⟨(R u15 Z524 15),Z4117,(R u15 Z524 15),(R u15 Z524 15)⟩,Z1384,(R u101 Z2316 101),(R (R Z3233 u59 59) u64 64)⟩,⟨Z719,(R u15 Z1573 15),Z2465,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u84 Z1038 84),(R u101 Z1940 101),Z2792⟩,⟨⟨Z463,Z3951,Z463,Z463⟩,(R u84 Z1219 84),(R Z2166 u122 122),(R u121 Z2941 121)⟩,⟨⟨(R Z564 u79 79),Z4144,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u85 Z1482 85),(R u126 Z2358 126),Z3323⟩,⟨(R u15 Z780 15),(R (R Z1629 u28 28) u64 64),Z2551,Z3614⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3862,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R Z2830 u53 53)⟩,⟨⟨Z484,Z4047,Z484,Z484⟩,(R u121 Z1268 121),Z2217,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z606,Z1529,(R u15 Z2386 15),Z3410⟩,⟨Z797,Z1730,Z2594,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3722,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z921 84),(R (R Z1813 u97 97) u100 100),Z2644⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z3903,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1143 21),(R Z2059 u100 100),Z2878⟩,⟨⟨Z510,Z4078,Z510,Z510⟩,(R Z1339 u122 122),(R Z2275 u100 100),(R u126 Z3192 126)⟩,⟨Z678,Z1558,Z2425,Z3501⟩⟩,⟨⟨⟨Z88,Z3775,Z88,Z88⟩,(R u84 Z970 84),(R u37 Z1911 37),(R u84 Z2686 84)⟩,⟨⟨(R u65 Z434 65),Z3930,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1190,Z2117,(R u57 Z2924 57)⟩,⟨⟨(R u15 Z531 15),Z4124,(R u15 Z531 15),(R u15 Z531 15)⟩,(R Z1391 u92 92),Z2330,Z3252⟩,⟨Z723,Z1586,(R Z2482 u128 128),Z3569⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3826,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1044 21),(R u37 Z1960 37),(R u126 Z2797 126)⟩,⟨⟨Z470,Z3957,Z470,Z470⟩,Z1223,Z2170,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z587 u44 44),Z4151,(R Z587 u44 44),(R Z587 u44 44)⟩,Z1496,(R u126 Z2367 126),Z3331⟩,⟨(R u15 Z784 15),Z1634,(R Z2565 u58 58),Z3618⟩⟩,⟨⟨⟨Z261,Z3868,Z261,Z261⟩,(R u85 Z1106 85),Z2009,Z2840⟩,⟨⟨Z491,Z4054,Z491,Z491⟩,(R u121 Z1280 121),Z2221,(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64)⟩,⟨(R Z614 u92 92),(R u126 Z1536 126),Z2390,Z3433⟩,⟨Z817,(R (R Z1735 u33 33) u36 36),Z2607,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3746,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z925 84),(R u37 Z1875 37),Z2648⟩,⟨⟨Z400,Z3909,Z400,Z400⟩,(R u85 Z1156 85),(R u57 Z2070 57),(R Z2884 u64 64)⟩,⟨⟨Z515,(R (R Z4106 u36 36) u100 100),Z515,Z515⟩,Z1358,(R u37 Z2284 37),(R (R u126 (R Z3206 u122 122) 126) u128 128)⟩,⟨Z690,Z1562,Z2435,Z3519⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3784,(R u1 Z92 1),(R u1 Z92 1)⟩,Z980,(R u101 Z1932 101),Z2753⟩,⟨⟨(R u65 Z443 65),Z3936,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,(R (R Z2140 u44 44) u58 58),(R u57 Z2928 57)⟩,⟨⟨Z546,Z4130,Z546,Z546⟩,(R u21 Z1452 21),Z2342,(R Z3261 u128 128)⟩,⟨(R u15 Z745 15),(R Z1600 u79 79),(R Z2486 u128 128),Z3575⟩⟩,⟨⟨⟨Z141,Z3832,Z141,Z141⟩,(R u85 Z1060 85),(R u37 Z1972 37),Z2811⟩,⟨⟨Z474,Z4035,Z474,Z474⟩,Z1232,(R (R Z2191 u44 44) u59 59),(R u121 Z3029 121)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4166,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1506,(R u126 Z2371 126),Z3341⟩,⟨Z788,(R Z1653 u92 92),Z2580,Z3635⟩⟩,⟨⟨⟨Z288,Z3875,Z288,Z288⟩,(R u85 Z1110 85),Z2025,Z2850⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1296,Z2253,(R (R Z3102 u92 92) u122 122)⟩,⟨(R u15 Z619 15),Z1540,(R u15 Z2395 15),Z3445⟩,⟨Z821,Z1758,(R Z2616 u59 59),Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3712,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z883,Z1785,Z2627⟩,⟨⟨(R u15 Z305 15),Z3884,(R u15 Z305 15),(R u15 Z305 15)⟩,(R u21 Z1130 21),(R Z2036 u36 36),(R Z2856 u117 117)⟩,⟨⟨Z502,Z4068,Z502,Z502⟩,(R Z1313 u58 58),Z2262,(R (R Z3129 u53 53) u62 62)⟩,⟨Z651,(R u126 Z1545 126),(R u15 Z2402 15),Z3465⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,Z954,(R u101 Z1895 101),Z2674⟩,⟨⟨Z405,Z3917,Z405,Z405⟩,(R u85 Z1167 85),(R u121 Z2093 121),(R Z2906 u128 128)⟩,⟨⟨Z520,Z4114,Z520,Z520⟩,(R Z1367 u59 59),(R u101 Z2304 101),Z3226⟩,⟨Z700,(R u15 Z1570 15),(R Z2459 u64 64),Z3540⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3800,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1031 84),(R u101 Z1937 101),(R (R Z2778 u53 53) u62 62)⟩,⟨⟨Z459,Z3946,Z459,Z459⟩,(R u84 Z1215 84),Z2156,(R u121 Z2938 121)⟩,⟨⟨(R Z560 u79 79),Z4138,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u85 Z1475 85),(R Z2354 u62 62),Z3319⟩,⟨Z777,Z1620,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3602⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3859,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u21 Z1077 21),(R u101 Z1988 101),Z2823⟩,⟨⟨Z479,Z4042,Z479,Z479⟩,(R u57 Z1248 57),Z2203,(R u121 Z3040 121)⟩,⟨Z598,(R Z1524 u62 62),Z2382,Z3390⟩,⟨Z794,(R (R Z1658 u92 92) u128 128),(R Z2591 u122 122),Z3649⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3718,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R (R Z904 u17 17) u20 20),Z1809,Z2641⟩,⟨⟨Z336,Z3896,Z336,Z336⟩,(R u21 Z1140 21),Z2052,Z2865⟩,⟨⟨Z506,Z4072,Z506,Z506⟩,(R (R Z1336 u92 92) u122 122),(R Z2271 u100 100),(R u121 Z3143 121)⟩,⟨(R (R Z668 u69 69) u79 79),Z1554,Z2414,Z3491⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z967 84),(R u37 Z1907 37),(R u84 Z2680 84)⟩,⟨⟨(R u1 Z417 1),Z3925,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u85 Z1171 85),(R u121 Z2106 121),(R Z2910 u128 128)⟩,⟨⟨(R u15 Z525 15),Z4120,(R u15 Z525 15),(R u15 Z525 15)⟩,(R Z1388 u92 92),(R u101 Z2317 101),(R (R Z3234 u59 59) u64 64)⟩,⟨Z720,Z1580,Z2468,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R u84 Z1039 84) u92 92),(R u101 Z1941 101),(R u126 Z2793 126)⟩,⟨⟨Z465,Z3952,Z465,Z465⟩,(R u84 Z1220 84),(R Z2167 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z565,Z4145,Z565,Z565⟩,(R u85 Z1487 85),(R u126 Z2361 126),Z3325⟩,⟨(R u15 Z781 15),(R Z1630 u64 64),Z2557,Z3615⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3863,(R u84 Z181 84),(R u84 Z181 84)⟩,(R u21 Z1083 21),(R u101 Z1998 101),Z2837⟩,⟨⟨Z486,Z4049,Z486,Z486⟩,(R u121 Z1271 121),Z2218,(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩,⟨Z609,(R u126 Z1530 126),Z2387,Z3412⟩,⟨Z814,Z1731,Z2600,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z922 84),(R (R Z1814 u97 97) u100 100),Z2645⟩,⟨⟨Z359,(R (R Z3906 u36 36) u100 100),Z359,Z359⟩,(R u21 Z1144 21),(R Z2060 u100 100),(R Z2880 u64 64)⟩,⟨⟨Z511,(R (R Z4103 u36 36) u100 100),Z511,Z511⟩,(R (R Z1340 u92 92) u122 122),Z2276,(R u126 Z3193 126)⟩,⟨Z681,(R u15 Z1559 15),(R Z2430 u79 79),Z3505⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z971 84),(R u37 Z1913 37),(R u84 Z2688 84)⟩,⟨⟨(R u65 Z437 65),Z3931,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1191,Z2124,(R u57 Z2925 57)⟩,⟨⟨Z532,Z4125,Z532,Z532⟩,(R Z1392 u92 92),Z2333,(R Z3258 u128 128)⟩,⟨(R u15 Z730 15),Z1588,Z2483,Z3570⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3827,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1046 21),(R u37 Z1961 37),(R u126 Z2799 126)⟩,⟨⟨Z471,Z3958,Z471,Z471⟩,(R u84 Z1225 84),Z2181,(R u121 Z3026 121)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4153,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1500,Z2368,Z3333⟩,⟨(R u15 Z785 15),Z1635,(R Z2566 u58 58),Z3619⟩⟩,⟨⟨⟨Z262,Z3870,Z262,Z262⟩,(R u85 Z1107 85),Z2011,Z2841⟩,⟨⟨Z492,Z4055,Z492,Z492⟩,(R Z1282 u81 81),Z2222,(R (R Z3099 u122 122) u128 128)⟩,⟨(R Z615 u92 92),Z1537,(R u15 Z2391 15),Z3434⟩,⟨Z818,Z1755,Z2610,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3747,(R u1 Z45 1),(R u1 Z45 1)⟩,Z927,(R u37 Z1879 37),Z2649⟩,⟨⟨Z401,Z3910,Z401,Z401⟩,(R u85 Z1157 85),(R u57 Z2074 57),(R Z2885 u64 64)⟩,⟨⟨Z516,(R (R Z4107 u36 36) u100 100),Z516,Z516⟩,(R (R Z1363 u28 28) u59 59),(R u37 Z2285 37),(R (R u126 (R Z3207 u122 122) 126) u128 128)⟩,⟨Z694,(R u15 Z1563 15),Z2437,Z3521⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3787,(R u1 Z99 1),(R u1 Z99 1)⟩,Z982,(R u101 Z1933 101),Z2765⟩,⟨⟨(R u65 Z446 65),Z3937,(R u65 Z446 65),(R u65 Z446 65)⟩,(R Z1203 u20 20),(R (R Z2141 u44 44) u58 58),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z547,Z4132,Z547,Z547⟩,(R u21 Z1455 21),Z2344,(R Z3262 u128 128)⟩,⟨(R u15 Z746 15),(R Z1603 u79 79),(R Z2487 u128 128),Z3577⟩⟩,⟨⟨⟨Z146,Z3833,Z146,Z146⟩,(R u85 Z1062 85),(R u37 Z1974 37),Z2812⟩,⟨⟨Z475,(R (R Z4038 u36 36) u100 100),Z475,Z475⟩,Z1235,(R (R Z2193 u44 44) u59 59),(R u121 Z3036 121)⟩,⟨Z592,Z1511,(R u126 Z2372 126),Z3351⟩,⟨Z789,(R (R Z1654 u92 92) u128 128),Z2583,Z3639⟩⟩,⟨⟨⟨Z291,Z3880,Z291,Z291⟩,(R u85 Z1111 85),Z2026,Z2851⟩,⟨⟨Z498,Z4061,Z498,Z498⟩,Z1305,Z2255,(R (R (R Z3104 u92 92) u122 122) u128 128)⟩,⟨(R u15 Z621 15),(R u126 Z1541 126),(R u15 Z2398 15),Z3447⟩,⟨Z822,(R (R Z1760 u97 97) u100 100),(R Z2618 u59 59),Z3703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3713,(R u65 Z19 65),(R u65 Z19 65)⟩,Z900,(R (R Z1787 u33 33) u36 36),Z2630⟩,⟨⟨(R Z323 u5 5),Z3885,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1131 21),Z2045,(R Z2858 u117 117)⟩,⟨⟨Z503,Z4069,Z503,Z503⟩,(R (R Z1314 u28 28) u58 58),Z2265,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z663,(R u126 Z1546 126),Z2409,Z3467⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,Z956,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2675⟩,⟨⟨(R u1 Z408 1),Z3918,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u85 Z1168 85),(R u121 Z2096 121),(R Z2907 u128 128)⟩,⟨⟨Z521,Z4115,Z521,Z521⟩,Z1379,(R u101 Z2311 101),Z3227⟩,⟨Z709,Z1571,(R (R Z2460 u44 44) u64 64),Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R u84 Z1036 84) u92 92),(R u101 Z1938 101),(R u126 Z2790 126)⟩,⟨⟨Z460,(R (R Z3949 u36 36) u100 100),Z460,Z460⟩,Z1216,Z2161,(R u121 Z2939 121)⟩,⟨⟨(R Z561 u79 79),Z4140,(R Z561 u79 79),(R Z561 u79 79)⟩,(R u85 Z1478 85),(R Z2355 u62 62),Z3321⟩,⟨(R u15 Z778 15),(R Z1627 u28 28),Z2541,Z3603⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3860,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u21 Z1078 21),(R u101 Z1995 101),Z2824⟩,⟨⟨Z480,Z4043,Z480,Z480⟩,(R u57 Z1251 57),Z2211,(R u121 Z3041 121)⟩,⟨Z602,(R Z1525 u62 62),Z2383,Z3399⟩,⟨Z795,Z1712,(R Z2592 u122 122),Z3651⟩⟩⟩,⟨⟨⟨⟨Z35,Z3719,Z35,Z35⟩,(R (R Z906 u17 17) u20 20),Z1810,Z2642⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z3901,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1141 21),Z2057,Z2866⟩,⟨⟨Z507,Z4075,Z507,Z507⟩,(R (R Z1337 u92 92) u122 122),(R Z2273 u100 100),(R u121 Z3144 121)⟩,⟨(R (R Z670 u69 69) u79 79),(R u15 Z1556 15),Z2416,Z3495⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z968 84),(R u37 Z1908 37),(R u84 Z2682 84)⟩,⟨⟨(R u1 Z421 1),(R (R Z3928 u36 36) u100 100),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1180,(R u121 Z2109 121),(R Z2911 u128 128)⟩,⟨⟨Z528,Z4121,Z528,Z528⟩,(R Z1389 u92 92),Z2325,(R (R Z3236 u59 59) u64 64)⟩,⟨Z721,Z1583,Z2470,Z3563⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3824,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R u84 Z1040 84) u92 92),Z1958,(R u126 Z2794 126)⟩,⟨⟨Z466,Z3953,Z466,Z466⟩,(R u84 Z1221 84),(R Z2168 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z566,Z4147,Z566,Z566⟩,(R u85 Z1488 85),(R u126 Z2365 126),Z3327⟩,⟨(R u15 Z782 15),(R (R Z1631 u28 28) u64 64),(R Z2562 u58 58),Z3616⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3864,(R u84 Z184 84),(R u84 Z184 84)⟩,(R u85 Z1103 85),(R u101 Z1999 101),Z2838⟩,⟨⟨Z488,Z4050,Z488,Z488⟩,(R u121 Z1274 121),Z2219,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z612 u92 92),Z1532,Z2388,Z3417⟩,⟨Z815,Z1732,Z2601,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3735,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u84 Z923 84),(R (R Z1815 u97 97) u100 100),Z2646⟩,⟨⟨Z360,Z3907,Z360,Z360⟩,(R u21 Z1145 21),Z2064,(R Z2881 u64 64)⟩,⟨⟨Z512,(R (R Z4104 u36 36) u100 100),Z512,Z512⟩,Z1341,(R u37 Z2278 37),(R u126 Z3204 126)⟩,⟨Z684,Z1560,(R Z2432 u79 79),Z3506⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z972 84),(R u37 Z1914 37),(R u84 Z2691 84)⟩,⟨⟨(R u65 Z440 65),Z3932,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1196,Z2135,(R u57 Z2926 57)⟩,⟨⟨Z541,Z4126,Z541,Z541⟩,Z1393,Z2336,(R Z3259 u128 128)⟩,⟨(R u15 Z731 15),Z1592,(R Z2484 u128 128),Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3829,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1050 21),(R u37 Z1969 37),(R Z2802 u117 117)⟩,⟨⟨Z472,Z3960,Z472,Z472⟩,(R u84 Z1226 84),Z2185,(R u121 Z3027 121)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4162,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1501,(R u126 Z2369 126),Z3337⟩,⟨(R u15 Z786 15),Z1640,(R Z2567 u58 58),Z3620⟩⟩,⟨⟨⟨Z284,Z3871,Z284,Z284⟩,(R u85 Z1108 85),Z2019,Z2842⟩,⟨⟨Z495,Z4056,Z495,Z495⟩,Z1288,Z2250,(R (R (R Z3100 u92 92) u122 122) u128 128)⟩,⟨(R Z616 u92 92),Z1538,(R u15 Z2392 15),Z3437⟩,⟨Z819,Z1756,Z2613,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3749,(R u65 Z62 65),(R u65 Z62 65)⟩,Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2652⟩,⟨⟨Z402,Z3911,Z402,Z402⟩,(R u85 Z1158 85),(R u57 Z2076 57),Z2886⟩,⟨⟨(R u15 Z517 15),(R (R Z4110 u36 36) u100 100),(R u15 Z517 15),(R u15 Z517 15)⟩,(R (R Z1364 u28 28) u59 59),(R u37 Z2287 37),(R u126 (R Z3209 u122 122) 126)⟩,⟨Z697,(R u15 Z1565 15),Z2439,Z3522⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3789,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z988 u81 81),(R u101 Z1934 101),Z2766⟩,⟨⟨(R u65 Z447 65),Z3939,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1205 u20 20),(R (R Z2143 u44 44) u58 58),(R u121 Z2935 121)⟩,⟨⟨Z548,Z4133,Z548,Z548⟩,(R u21 Z1456 21),Z2347,Z3263⟩,⟨(R u15 Z747 15),(R Z1605 u79 79),(R u57 Z2490 57),Z3578⟩⟩,⟨⟨⟨Z152,Z3835,Z152,Z152⟩,(R u85 Z1066 85),(R u101 Z1985 101),Z2813⟩,⟨⟨Z476,Z4039,Z476,Z476⟩,(R u57 Z1239 57),(R (R Z2194 u44 44) u59 59),(R u121 Z3037 121)⟩,⟨Z593,Z1512,(R u126 Z2374 126),Z3352⟩,⟨Z790,(R (R Z1655 u92 92) u128 128),Z2586,Z3641⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3881,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1112 85),Z2031,Z2852⟩,⟨⟨Z499,Z4062,Z499,Z499⟩,(R (R Z1310 u28 28) u58 58),Z2256,Z3105⟩,⟨(R u15 Z622 15),(R u126 Z1542 126),Z2399,Z3449⟩,⟨Z823,(R (R Z1761 u97 97) u100 100),(R Z2619 u59 59),Z3706⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
