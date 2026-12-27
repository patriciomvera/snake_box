import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s2696908 : Store4 := (node (node (node (node (node (lf 155655) (lf 12819341499) (lf 69825498701903) (lf 3219847)) (node (lf 117108525670547) (lf 9445602264933595480224) (lf 495453140528414790) (lf 117108525670547)) (node (lf 1315106069726666756) (lf 14832771277) (lf 62129856716849) (lf 1315106069726666756)) (node (lf 8781505959783715618958) (lf 990909030104334484) (lf 140204310388927) (lf 8781505959783715618958))) (node (node (lf 4764852231) (lf 106115557138589) (lf 1008928926708973774) (lf 1966192)) (node (lf 5838921751) (lf 1630279) (lf 15638257893) (lf 5838921751)) (node (lf 11745419399) (lf 14966989007) (lf 9445818464106941382832) (lf 11745419399)) (node (lf 132504104607917) (lf 9076798002144061472918) (lf 17248821441) (lf 132504104607917))) (node (node (lf 1187977) (lf 4362592303) (lf 123709890961569) (lf 123157516910646)) (node (lf 51129505521685) (lf 14027382981) (lf 16175177901) (lf 51129505521685)) (node (lf 1433773) (lf 132506252353743) (lf 1859795) (lf 1433773)) (node (lf 12550824083) (lf 9224371956933029675162) (lf 3227943) (lf 12550824083))) (node (node (lf 12013707411) (lf 1144019871287689390) (lf 486445941139456036) (lf 126458199326806)) (node (lf 6509830173) (lf 1044953874766004360) (lf 132507192058031) (lf 6509830173)) (node (lf 8707709976289488437388) (lf 14698586323) (lf 2056379) (lf 8707709976289488437388)) (node (lf 34088551858214) (lf 15101305045) (lf 3244363) (lf 34088551858214)))) (node (node (node (lf 1204359) (lf 1548349) (lf 6376087639) (lf 85771570872336)) (node (lf 117110136348821) (lf 55531042086981) (lf 9076870068535266394278) (lf 117110136348821)) (node (lf 12148056197) (lf 13758931085) (lf 508966138500743216) (lf 12148056197)) (node (lf 35737416605713) (lf 52232641372183) (lf 9445881521099733975230) (lf 35737416605713))) (node (node (lf 10134560903) (lf 12953559197) (lf 1144036915530088654) (lf 116558702215196)) (node (lf 100065692762246) (lf 1468220762757849094) (lf 16175145189) (lf 100065692762246)) (node (lf 15503515783) (lf 16040845519) (lf 1007667) (lf 15503515783)) (node (lf 132504104607889) (lf 15101272279) (lf 3187075) (lf 132504104607889))) (node (node (lf 95118293049477) (lf 8523341883) (lf 9445746397716005191840) (lf 139650191573046)) (node (lf 103914654638229) (lf 15638077639) (lf 15906480301) (lf 103914654638229)) (node (lf 1417261) (lf 132506252353741) (lf 17114783975) (lf 1417261)) (node (lf 33538661720085) (lf 51133398294557) (lf 3309867) (lf 33538661720085))) (node (node (lf 7748434236364146507923) (lf 35738289143840) (lf 130307766132933) (lf 126458870415456)) (node (lf 53330676293661) (lf 181425459019852) (lf 140203773452495) (lf 53330676293661)) (node (lf 4228243495) (lf 14698569875) (lf 15906611389) (lf 4228243495)) (node (lf 279253416822489110) (lf 14832804045) (lf 3178833) (lf 279253416822489110)))) (node (node (node (lf 4630814725) (lf 35738221977645) (lf 8523604047) (lf 1474612)) (node (lf 954862087519248530) (lf 14295867589) (lf 9076870067985174806694) (lf 954862087519248530)) (node (lf 125906229436549) (lf 1695823) (lf 141303419363505) (lf 125906229436549)) (node (lf 12953460911) (lf 51682885550102) (lf 17249067249) (lf 12953460911))) (node (node (lf 11208351879) (lf 7084401006900703232156) (lf 53332622934048) (lf 100067638165556)) (node (lf 102265051635858) (lf 13893165191) (lf 1941613) (lf 102265051635858)) (node (lf 96768164659336) (lf 62128917192783) (lf 67076786634802) (lf 96768164659336)) (node (lf 3557187603) (lf 6376104027) (lf 3293443) (lf 3557187603))) (node (node (lf 113261375774854) (lf 106115691405495) (lf 1859683) (lf 125357211287616)) (node (lf 6936696433977169445004) (lf 14564335813) (lf 62129856897103) (lf 6936696433977169445004)) (node (lf 12685025453) (lf 8855446076609906966672) (lf 16577781943) (lf 12685025453)) (node (lf 32988905898004) (lf 51132995575837) (lf 3227973) (lf 32988905898004))) (node (node (lf 46732801122323) (lf 106115691421857) (lf 1062977070778040484) (lf 131956697071716)) (node (lf 123708011454621) (lf 14631420108) (lf 1144046262788341966) (lf 123708011454621)) (node (lf 11879702695) (lf 50583239802900) (lf 137454792966332) (lf 11879702695)) (node (lf 1107989974220161174) (lf 8265136760400524181660) (lf 3342685) (lf 1107989974220161174)))) (node (node (node (lf 13221601413) (lf 106115557187765) (lf 140202833862871) (lf 1753174)) (node (lf 5838659603) (lf 15369543813) (lf 7584161895) (lf 5838659603)) (node (lf 56628540137479) (lf 6375989319) (lf 141303419314353) (lf 56628540137479)) (node (lf 12953460909) (lf 9076798002144061571270) (lf 141304358904001) (lf 12953460909))) (node (node (lf 9731907719) (lf 69823350956091) (lf 123710025212065) (lf 131953475846196)) (node (lf 1286173) (lf 127008023109831) (lf 16175177957) (lf 1286173)) (node (lf 127555161342088) (lf 12396716465226540220432) (lf 2023603) (lf 127555161342088)) (node (lf 12550840499) (lf 14967087323) (lf 3227925) (lf 12550840499))) (node (node (lf 1543675923) (lf 140200686117039) (lf 1876069) (lf 123159530176596)) (node (lf 423355958903881742) (lf 972891882010476680) (lf 69826438291503) (lf 423355958903881742)) (node (lf 15906218149) (lf 5704933395) (lf 8523833403) (lf 15906218149)) (node (lf 99517749035156) (lf 14832853205) (lf 3227975) (lf 99517749035156))) (node (node (lf 46732801122309) (lf 106115557105825) (lf 1892455) (lf 139654083887216)) (node (lf 1351717) (lf 6241755205) (lf 1144045712428351662) (lf 1351717)) (node (lf 11745419407) (lf 121510330671253) (lf 69827176546366) (lf 11745419407)) (node (lf 1531963) (lf 6510338139) (lf 3244399) (lf 1531963))))) (node (node (node (node (lf 141838207991812) (lf 12685107379) (lf 6510338127) (lf 3309947)) (node (lf 117110136283283) (lf 1153027620231053472) (lf 495453140528414758) (lf 117110136283283)) (node (lf 12148121765) (lf 15906513101) (lf 508967238281003088) (lf 12148121765)) (node (lf 1450033) (lf 990910679573102740) (lf 140203773386943) (lf 1450033))) (node (node (lf 2617434119) (lf 12953559221) (lf 1144037465621479638) (lf 2080894)) (node (lf 47832446984199) (lf 56630687948871) (lf 16175145191) (lf 47832446984199)) (node (lf 15503581351) (lf 16040730831) (lf 9445818463007429755056) (lf 15503581351)) (node (lf 12953460881) (lf 9076798001593970114710) (lf 141303419248833) (lf 12953460881))) (node (node (lf 86321394720901) (lf 69823350956079) (lf 123709890896033) (lf 125356540198966)) (node (lf 103914654638235) (lf 14564253893) (lf 132507057627309) (lf 103914654638235)) (node (lf 1532077) (lf 15101206733) (lf 1859763) (lf 1532077)) (node (lf 1482805) (lf 1810525) (lf 3309863) (lf 1482805))) (node (node (lf 14161191059) (lf 1581121) (lf 468429893160960036) (lf 131955757547606)) (node (lf 4362346513) (lf 647245) (lf 140203907735759) (lf 4362346513)) (node (lf 3288719399) (lf 14295916691) (lf 17114816731) (lf 3288719399)) (node (lf 34088551858198) (lf 123709890928797) (lf 3260747) (lf 34088551858198)))) (node (node (node (lf 9798992004) (lf 35738222026805) (lf 69825364418639) (lf 117657408552976)) (node (lf 117110136283269) (lf 55531042021381) (lf 8781695141208057757862) (lf 117110136283269)) (node (lf 15369412773) (lf 15906611405) (lf 132507192107241) (lf 15369412773)) (node (lf 62126769446957) (lf 51682885648454) (lf 9445881521099197104318) (lf 62126769446957))) (node (node (lf 11208302727) (lf 12685058221) (lf 1843297) (lf 117658213859356)) (node (lf 117657878806662) (lf 1468229558850871302) (lf 16175145189) (lf 117657878806662)) (node (lf 127005875364007) (lf 16040714383) (lf 811091) (lf 127005875364007)) (node (lf 1466419) (lf 15101272277) (lf 3195139) (lf 1466419))) (node (node (lf 918828892453707908) (lf 4228309039) (lf 9445746397716005126304) (lf 116561118134336)) (node (lf 121506840682645) (lf 14027382921) (lf 1080994217999302828) (lf 121506840682645)) (node (lf 3288703013) (lf 16175079633) (lf 17114783959) (lf 3288703013)) (node (lf 32988906012708) (lf 53332555767885) (lf 3326251) (lf 32988906012708))) (node (node (lf 1220629) (lf 292768064666468384) (lf 130307766132901) (lf 131956428636256)) (node (lf 53330676293649) (lf 1695949) (lf 140203773452463) (lf 53330676293649)) (node (lf 3154436111) (lf 1744981) (lf 140754267504860) (lf 3154436111)) (node (lf 105015642742935) (lf 121510330736797) (lf 3342673) (lf 105015642742935)))) (node (node (node (lf 10000343173) (lf 35738221977629) (lf 123710025195735) (lf 1490998)) (node (lf 954862087519248516) (lf 15369609413) (lf 1908841) (lf 954862087519248516)) (node (lf 1026919682631049348) (lf 5436465223) (lf 141303419347177) (lf 1026919682631049348)) (node (lf 16174686383) (lf 423386199232135190) (lf 17249067233) (lf 16174686383))) (node (node (lf 11208417415) (lf 1564735) (lf 436900847076114464) (lf 123157382692916)) (node (lf 119857237680274) (lf 15503909063) (lf 62129722662989) (lf 119857237680274)) (node (lf 127555161342116) (lf 62128917192781) (lf 2056439) (lf 127555161342116)) (node (lf 3959873587) (lf 6241869907) (lf 3326211) (lf 3959873587))) (node (node (lf 1187857) (lf 140200686117051) (lf 6913040483) (lf 126456722931776)) (node (lf 8117414157133615939732) (lf 15638143173) (lf 69826572574799) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 1728595) (lf 16577650871) (lf 15906250925)) (node (lf 103915996881045) (lf 12839366271999406604316) (lf 3293509) (lf 103915996881045))) (node (node (lf 29139004465157) (lf 106115691323553) (lf 1044961022799544484) (lf 139653278580836)) (node (lf 123708011454609) (lf 1679437) (lf 1144046262788341934) (lf 123708011454609)) (node (lf 12819243183) (lf 46734747664404) (lf 140753327849660) (lf 12819243183)) (node (lf 1107986125593821334) (lf 1826911) (lf 3318163) (lf 1107986125593821334)))) (node (node (node (lf 11074183301) (lf 12953559227) (lf 140202833862863) (lf 1835104)) (node (lf 47832446984211) (lf 125908377247941) (lf 7584161893) (lf 47832446984211)) (node (lf 1324087980348203014) (lf 7449731143) (lf 9445818464107210014928) (lf 1324087980348203014)) (node (lf 11879686289) (lf 8191327264458147414166) (lf 141304358772929) (lf 11879686289))) (node (node (lf 1122439) (lf 35738356211759) (lf 123710025179297) (lf 139650057355316)) (node (lf 51129237069845) (lf 127007486173319) (lf 132507057823949) (lf 51129237069845)) (node (lf 127555161325704) (lf 15101206735) (lf 2056419) (lf 127555161325704)) (node (lf 12148170899) (lf 14832853147) (lf 3178789) (lf 12148170899))) (node (node (lf 3025491222364862709779) (lf 140200551866551) (lf 55531981545509) (lf 126458065109076)) (node (lf 423372451980984334) (lf 1044949476048404616) (lf 13503521126143398363182) (lf 423372451980984334)) (node (lf 12684992653) (lf 6107619411) (lf 1702429936633724986) (lf 12684992653)) (node (lf 846776247694688404) (lf 121510733455517) (lf 3293511) (lf 846776247694688404))) (node (node (lf 10182836931262867980292) (lf 869299194305052832) (lf 61029942616135) (lf 10182836931262867980292)) (node (lf 55528894341157) (lf 7315497029) (lf 1974385) (lf 55528894341157)) (node (lf 16040452263) (lf 990910679573217476) (lf 69827176415294) (lf 16040452263)) (node (lf 4228358203) (lf 53332690001999) (lf 3285391) (lf 4228358203))))) (node (node (node (node (lf 1106053) (lf 12685107355) (lf 8523620447) (lf 3342715)) (node (lf 99516339626117) (lf 1153027620096835744) (lf 468430992672604198) (lf 99516339626117)) (node (lf 11611185285) (lf 14832738501) (lf 508967238281003056) (lf 11611185285)) (node (lf 35737416622097) (lf 1761367) (lf 9445881521099734106334) (lf 35737416622097))) (node (node (lf 4764917767) (lf 106115557073053) (lf 1144037465621479630) (lf 98966515908636)) (node (lf 118209782145171) (lf 47834057990151) (lf 16175145191) (lf 118209782145171)) (node (lf 12282290311) (lf 14966972615) (lf 1007715) (lf 12282290311)) (node (lf 16174817457) (lf 123709622509781) (lf 1157564758318907584) (lf 16174817457))) (node (node (lf 95118293082253) (lf 8523358271) (lf 9445746397716005191888) (lf 126456051843126)) (node (lf 121506840682651) (lf 13356277897) (lf 15906676941) (lf 121506840682651)) (node (lf 1532079) (lf 16174948557) (lf 1728691) (lf 1532079)) (node (lf 33538661834789) (lf 53332555817045) (lf 3195179) (lf 33538661834789))) (node (node (lf 10403111059) (lf 35738356162593) (lf 486444291670442020) (lf 139652339056726)) (node (lf 6509830161) (lf 745549) (lf 140203907735727) (lf 6509830161)) (node (lf 4228259887) (lf 14698602707) (lf 17114816699) (lf 4228259887)) (node (lf 30239925518358) (lf 15101305037) (lf 3293515) (lf 30239925518358)))) (node (node (node (lf 2483200005) (lf 35738222026781) (lf 6376054863) (lf 123154966773776)) (node (lf 810733704834072708) (lf 1459212463857246212) (lf 9076843046387410583718) (lf 810733704834072708)) (node (lf 15369281669) (lf 15906480269) (lf 132507192107217) (lf 15369281669)) (node (lf 62126769446929) (lf 51682885648406) (lf 9445881518900173848766) (lf 62126769446929))) (node (node (lf 13355786375) (lf 12685058205) (lf 53332689952801) (lf 123155772080156)) (node (lf 6107144219) (lf 14430101703) (lf 1908965) (lf 6107144219)) (node (lf 127005338427527) (lf 8781650092566125265038) (lf 811059) (lf 127005338427527)) (node (lf 3691421747) (lf 123159866687700) (lf 3227907) (lf 3691421747))) (node (node (lf 113809185431687) (lf 69823216672815) (lf 9445746397715736690848) (lf 117660629778496)) (node (lf 121506840682637) (lf 14564253833) (lf 1957999) (lf 121506840682637)) (node (lf 4094042157) (lf 15101206673) (lf 17114783927) (lf 4094042157)) (node (lf 32988906012692) (lf 53332555767837) (lf 3211569) (lf 32988906012692))) (node (node (lf 29139004465171) (lf 35738289045536) (lf 130307497435301) (lf 139653010145376)) (node (lf 106113677893777) (lf 1794253) (lf 131407143362735) (lf 106113677893777)) (node (lf 7449468967) (lf 51132995510293) (lf 140754267504828) (lf 7449468967)) (node (lf 855784546461073558) (lf 14832803997) (lf 3178845) (lf 855784546461073558)))) (node (node (node (lf 11074084997) (lf 35738221912093) (lf 140202833862875) (lf 1572928)) (node (lf 1237015) (lf 15369674949) (lf 62129454243941) (lf 1237015)) (node (lf 1368103) (lf 6376005711) (lf 141303419347153) (lf 1368103)) (node (lf 106114751783057) (lf 122609976533143) (lf 17249067201) (lf 106114751783057))) (node (node (lf 13355901063) (lf 35738356244535) (lf 53332622835744) (lf 125356405981236)) (node (lf 119859250954395) (lf 14430036103) (lf 62129722662957) (lf 119859250954395)) (node (lf 1044931881714614408) (lf 62128917192721) (lf 2023651) (lf 1044931881714614408)) (node (lf 3691405331) (lf 8255152219) (lf 3350935) (lf 3691405331))) (node (node (lf 7674638247921714299016) (lf 106115691372719) (lf 15504023779) (lf 131954281152576)) (node (lf 8117414157133615890572) (lf 14564237449) (lf 69826572574767) (lf 8117414157133615890572)) (node (lf 12684992677) (lf 5839167571) (lf 2056315) (lf 12684992677)) (node (lf 103366241173668) (lf 12839352759550854397980) (lf 3342661) (lf 103366241173668))) (node (node (lf 46731190509573) (lf 141300197744817) (lf 1062975421309026468) (lf 131956831289446)) (node (lf 105563922071696) (lf 5436448837) (lf 1080995317645164718) (lf 105563922071696)) (node (lf 16040468655) (lf 50583239688212) (lf 2089087) (lf 16040468655)) (node (lf 1107989974220062870) (lf 53332690034775) (lf 3342697) (lf 1107989974220062870)))) (node (node (node (lf 13221666949) (lf 12685107381) (lf 140202699612375) (lf 1867876)) (node (lf 3691175943) (lf 125908377182341) (lf 1621357445551800420) (lf 3691175943)) (node (lf 1324114368627269638) (lf 5302181903) (lf 9445818464107210014896) (lf 1324114368627269638)) (node (lf 16174686381) (lf 9076798002144061571222) (lf 17248952545) (lf 16174686381))) (node (node (lf 9731907717) (lf 4362592311) (lf 123710025113761) (lf 105565330604086)) (node (lf 51131384569883) (lf 127008023044231) (lf 132507057823917) (lf 51131384569883)) (node (lf 385069) (lf 16174948559) (lf 2056403) (lf 385069)) (node (lf 12550856883) (lf 14967070931) (lf 3309861) (lf 12550856883))) (node (node (lf 10134659219) (lf 140200551833775) (lf 57731139018789) (lf 123159664394326)) (node (lf 1318945) (lf 1044953874094915720) (lf 140203907735783) (lf 1318945)) (node (lf 15906349229) (lf 5839151123) (lf 2089211) (lf 15906349229)) (node (lf 103366241058964) (lf 14832853149) (lf 3342663) (lf 103366241058964))) (node (node (lf 10182981046450943836164) (lf 1153027620231151792) (lf 56631493189671) (lf 10182981046450943836164)) (node (lf 55528894275589) (lf 7315628109) (lf 62129856946257) (lf 55528894275589)) (node (lf 16040583343) (lf 990910679573217428) (lf 69826371108926) (lf 16040583343)) (node (lf 4094124083) (lf 69825498701911) (lf 3252619) (lf 4094124083))))) (node (node (node (node (lf 1204357) (lf 9224227824150620029082) (lf 69825364451415) (lf 1179664)) (node (lf 117108525670533) (lf 1613893) (lf 9076870068535266394310) (lf 117108525670533)) (node (lf 15369347237) (lf 15906480325) (lf 508967238012370992) (lf 15369347237)) (node (lf 62126769446959) (lf 47834326425623) (lf 9445881521099734106302) (lf 62126769446959))) (node (node (lf 4765048839) (lf 12953559213) (lf 1144037465621446862) (lf 100066027552796)) (node (lf 118209782145159) (lf 56630687883271) (lf 1908967) (lf 118209782145159)) (node (lf 15503646887) (lf 16040714439) (lf 1007699) (lf 15503646887)) (node (lf 16174686353) (lf 14564384981) (lf 3162371) (lf 16174686353))) (node (node (lf 112710479126669) (lf 4228341815) (lf 8302034753247350751392) (lf 131953610063926)) (node (lf 121506572230797) (lf 14564335815) (lf 15906676909) (lf 121506572230797)) (node (lf 12483674284) (lf 14027432081) (lf 1126035161941164210) (lf 12483674284)) (node (lf 29140480991253) (lf 53332555816989) (lf 3244331) (lf 29140480991253))) (node (node (lf 12013723795) (lf 35738289143856) (lf 486445941139210276) (lf 125359358771296)) (node (lf 6510092321) (lf 745551) (lf 132507191861423) (lf 6510092321)) (node (lf 7449485359) (lf 14430134419) (lf 17248788669) (lf 7449485359)) (node (lf 34088551759894) (lf 15101304989) (lf 3342667) (lf 34088551759894)))) (node (node (node (lf 4630683653) (lf 33539064504349) (lf 8523604055) (lf 1277980)) (node (lf 954848892909928580) (lf 1459221259950268420) (lf 9076870068535266164902) (lf 954848892909928580)) (node (lf 125906229502117) (lf 8707854109071898083468) (lf 132507192107185) (lf 125906229502117)) (node (lf 11216124826914795126800) (lf 47834259308566) (lf 9408965512754617893054) (lf 11216124826914795126800))) (node (node (lf 10134610055) (lf 12684992669) (lf 53332622934096) (lf 131951865233436)) (node (lf 120407060603027) (lf 15503843527) (lf 1974505) (lf 120407060603027)) (node (lf 1035927981531652230) (lf 1712209) (lf 679987) (lf 1035927981531652230)) (node (lf 3959857203) (lf 1794139) (lf 3252619) (lf 3959857203))) (node (node (lf 113259362508934) (lf 8523341879) (lf 9445746396616225063072) (lf 123158187999296)) (node (lf 121506572181645) (lf 15637995657) (lf 69826572574823) (lf 121506572181645)) (node (lf 4094009381) (lf 16174948497) (lf 16577781975) (lf 4094009381)) (node (lf 29140413874196) (lf 53332555702301) (lf 3178821) (lf 29140413874196))) (node (node (lf 46731190509587) (lf 35738154827808) (lf 1062977070778040516) (lf 126459138850916)) (node (lf 123705863938193) (lf 1794255) (lf 140203773255855) (lf 123705863938193)) (node (lf 7449600047) (lf 50583239802948) (lf 140754267373756) (lf 7449600047)) (node (lf 1107989974220161190) (lf 14832738461) (lf 3277149) (lf 1107989974220161190)))) (node (node (node (lf 13221568645) (lf 33538661785629) (lf 123710025162959) (lf 1736788)) (node (lf 3691175955) (lf 14295801989) (lf 7047274597) (lf 3691175955)) (node (lf 56628540203047) (lf 7449747535) (lf 132507057660081) (lf 56628540203047)) (node (lf 132504104607919) (lf 135804653068439) (lf 141304358904033) (lf 132504104607919))) (node (node (lf 13356032135) (lf 4362592315) (lf 53332488618016) (lf 126455917625396)) (node (lf 119859250946194) (lf 15503777927) (lf 1639370194458083372) (lf 119859250946194)) (node (lf 127554490237064) (lf 12396644407632502292496) (lf 2023635) (lf 127554490237064)) (node (lf 12282405043) (lf 6241869851) (lf 3178773) (lf 12282405043))) (node (node (lf 7674638256168252833928) (lf 140200686117047) (lf 15436906723) (lf 139650862661696)) (node (lf 4228128791) (lf 1044953874766020804) (lf 69826438291535) (lf 4228128791)) (node (lf 11611185293) (lf 6107603027) (lf 8523833435) (lf 11611185293)) (node (lf 103366241173652) (lf 15101305051) (lf 3211591) (lf 103366241173652))) (node (node (lf 46732801187861) (lf 141300197744801) (lf 1062977070777794724) (lf 139653412798566)) (node (lf 123156108116112) (lf 6241787981) (lf 1144046262788145326) (lf 123156108116112)) (node (lf 12819226791) (lf 121510599237781) (lf 69827176546398) (lf 12819226791)) (node (lf 9076653868811560468630) (lf 69825498701915) (lf 3244397) (lf 9076653868811560468630)))) (node (node (node (lf 13221798021) (lf 12685107357) (lf 140202699579599) (lf 1884262)) (node (lf 5838659591) (lf 1026937276964839556) (lf 15638257893) (lf 5838659591)) (node (lf 12282355879) (lf 7449862223) (lf 9445818464107209818288) (lf 12282355879)) (node (lf 106114751766673) (lf 9076770979996205891734) (lf 17248952513) (lf 106114751766673))) (node (node (lf 1122437) (lf 69823350956087) (lf 141302345490593) (lf 117659958689846)) (node (lf 33537319477269) (lf 1035945575865442438) (lf 16175177933) (lf 33537319477269)) (node (lf 163831125229612) (lf 14027448465) (lf 2056371) (lf 163831125229612)) (node (lf 12282388627) (lf 16846151899) (lf 3211559) (lf 12282388627))) (node (node (lf 10403094675) (lf 864796144299327662) (lf 486445941139456068) (lf 125358687682646)) (node (lf 4362346525) (lf 1044953874766020744) (lf 132507192058063) (lf 4362346525)) (node (lf 15906218125) (lf 14430150867) (lf 2056411) (lf 15906218125)) (node (lf 1499191) (lf 123709890928845) (lf 3162443) (lf 1499191))) (node (node (lf 99516339626131) (lf 1153027620231151776) (lf 61029808136231) (lf 99516339626131)) (node (lf 1315079681447600132) (lf 14027432133) (lf 62129856946225) (lf 1315079681447600132)) (node (lf 16040452239) (lf 972894631594852500) (lf 141304358887615) (lf 16040452239)) (node (lf 4501284810151336230938) (lf 6510338135) (lf 3187075) (lf 4501284810151336230938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19ee06f823d04d1 0x19f615183fb0715 0x19fe32284990c8d 0x7b60f6853903e9) (w 0xe320fac1b703e1 0x55c068468186aa 0x9640a3468382aa 0x149c2bd468584a6)) (q (w 0x152c20f83988d0f 0x16a42dd81008d13 0x1222345c0030b4e 0x15e2346c5390a86) (w 0x13402a468f899e 0x78a026c2f10096 0x14bc1c646918a52 0x15ac29e837c8d27))) (q (q (w 0x1a5e0d681e28d2b 0x15742b546998142 0x1a762a5839c8d37 0xe3234fc0a1071d) (w 0x1a861aa80a1081e 0xe6e1cd85370741 0xdfa1d0c417055a 0x1a9604586a3852e)) (q (w 0x1a9e31c84b90c69 0x15ba354c4530901 0x1a6a355c55d0b2a 0x195c32a86510972) (w 0x1abe2ae856e8d5b 0x15ba358c2230d55 0x1ace2c9855d0456 0x123235ac4ad0c39)))) (q (q (q (w 0x1ade159854f024e 0x186235cc2b30919 0x129c309861f0d6e 0xacc1cf46b78c3e) (w 0x1af629385768d77 0xdca35fc29106f5 0x15742b646c186aa 0x1b1611f857a8d87)) (q (w 0x75a363c5930d5d 0x6640a346c98a72 0x1b360d681ce8d97 0x15ca367c23304d9) (w 0x17cc2f246d18972 0x1b4e09f82e90b92 0x75a36ac12503e5 0x1b6604186d78376))) (q (q (w 0x2a36dc1a504f9 0x88c2b746dd856a 0x4fc2da85ca8dbf 0x1b861af837c8b97) (w 0x7c2371c54d03e1 0x8b42b746e5837e 0x1ba62b081468dcf 0xdf2375c4cf0af9)) (q (w 0x6dc0eb46ed87da 0xb7417f82de8ddf 0x1bce25f85728de3 0x126c30e46f587de) (w 0x10d237cc6210def 0x8b40eb46fb87fa 0x1bfe08f81ec8dfb 0x15ba380c25b028d))))) (q (q (q (q (w 0x155c2bd443f887e 0x14dc2a281f28e07 0x1c1e2af83c08e0b 0xdca384c3e50889) (w 0x172409f470b8a5e 0x129c09481388b93 0x1c3e1f386e68e1b 0x2be1b480af0781)) (q (w 0x1c46260819d0a45 0x1bf2389c6870719 0x69409c46fd836e 0xa542394715895e) (w 0x1c6629781cc8e2f 0x9b238dc3ff0715 0x1c7e073871d848a 0x16b2390c55d0b09))) (q (q (w 0xc2e387238bfa 0x87411581468e4b 0xc39185e08e4f 0x6b40e5472385d2) (w 0x1cae2fe85e08e53 0xe2a396c1b703b1 0x1314237472f87fa 0x7042b085468e63)) (q (w 0x1cd60d681e08e67 0x1cde10f822f028d 0x16ca0bcc17900a1 0x1fc36b45b38b6a) (w 0x1b5e03f86fc8b6b 0x51a39cc5550af5 0x21437e473b837a 0x1cfe11f87348e7b)))) (q (q (q (w 0xdc23a0c55f0a8d 0x1d161e6874380ee 0x1d1e29081530a35 0x10d22b2c565028d) (w 0xcbc21b4749866a 0x16bc2d680028e97 0x16be1aa83708b5b 0x1d36095873b03e1)) (q (w 0x51a3a7c1b703a9 0x1c9409f47518246 0x43e087874e8e4b 0x4fa0e0c1c10a8d) (w 0x178417445c78b8e 0x1d4e0a1825e8bc3 0x1b123aac15503ad 0x131c23846c58a52))) (q (q (w 0x1d66294857a8eaf 0x169e2d485a70005 0x10c22d4c3cd06e1 0x2541c8475b879a) (w 0x1d7e0de82068ebb 0x161a3b0c23d03cd 0x8cc0f347638aba 0x19961ff866483cf)) (q (w 0x10d23b2c29d08e5 0xa741c1476787fe 0xd8c0df85468ed3 0x1dc1e685ae8ed7) (w 0x1dbe03583708edb 0xdfa3b8c0e70861 0x9142bd477386be 0xc0c28e4775881e)))))) (q (q (q (q (q (w 0x133c2bb47778a42 0x5040a182608ef3 0x1c00280aa84c3 0x1df620b83988ef7) (w 0x1dfe1b284130731 0x154c0528367073d 0x95c20c85888f03 0xc9c27b47838aa6)) (q (w 0x1e1e0ab80d48f0b 0x1e2626b84d90da5 0x1222295c52b0909 0x14bc1c9478b88aa) (w 0x1e3629284808727 0x1e3e1f28343089d 0x1e461a084170899 0x1e4e26581530509))) (q (q (w 0x15b42b7830b0882 0x9540d081468f2b 0x1e5e13f828504a2 0x23a295c52b071d) (w 0x16842b783e107ce 0x51a3ccc0050012 0x95c0f7479b84a2 0x540ee479d8a9a)) (q (w 0x1334243479f8026 0x1e0e2cd87828f43 0x12323d1c4b90ad9 0x150c0ea47a5805a) (w 0x1ea62a4848c8f4f 0xa3d5c54303b1 0x104c1cd45b38b66 0x1ebe20c839a8f5b)))) (q (q (q (w 0x7ba380c25d0e01 0x9742c387b182f6 0x7ca3d9c54d0aba 0x7d60db81f502ee) (w 0xb7a3dac4530905 0x1d540ec47b7856e 0x45411981ec8eab 0x1eee22984848f73)) (q (w 0x1ece0db87b30e4d 0xb7a3dec5650b0d 0xdf23dfc34b0946 0x86c0a347c187c2) (w 0xa843d047c3844e 0x1f1629f85868f43 0x15923dfc2b70f7d 0x1f1e2c6858909ca))) (q (q (w 0xa3c174872b0ba1 0x1cae29d84748ba3 0x14cc2c647c98ad6 0xc40bc458b8b16) (w 0x5e61d483a08063 0x1d821d0c03b0e19 0x15443a6458d8142 0x1d362d087948e1b)) (q (w 0xa2d8c5b10005 0x171409f40038b56 0x16ae2ef82e8827f 0xba22e2c5e305d1) (w 0x179c17445df8bca 0x178e302855a85d3 0x16aa2adc6030ab5 0x180400145ab8bfe))))) (q (q (q (q (w 0x4fe300813e8007 0x17022dcc5fd0b71 0x17f42ec45c18bfa 0x17162fd85c48bb3) (w 0x176a2e9c5f30ba5 0x17cc2d845db8be6 0x177e2f985de8b63 0x1322f2c70d03d9)) (q (w 0x8f434c404d800a 0x17ce20d82f08bcf 0xe0c1b182970015 0x1c922fdc3e106fa) (w 0x78a2fec1b1035e 0x12322ffc23d0142 0x180e09386018aa2 0x148c2b0819d0461))) (q (q (w 0x12ac25c85730ad6 0x1c3620a85f28c0b 0x132c3b0c15d0add 0x1f2e183853d0f2b) (w 0xf8434a837d0706 0x1f3e12786988f9b 0x7623e8c1ad0399 0x1b8a3e9c10b0376)) (q (w 0x91413446e38e02 0x1f5e109826e8fab 0x1f661a584af05bd 0x97a3edc2130fa9) (w 0x1574390858902fa 0x1f7e0c6826c8fbb 0x19d20ecc10903b1 0x2a3f0c4970936)))) (q (q (q (w 0x15aa3f1c705024a 0xd0422247958f2a 0xdec18387948fcb 0x1f9e1f0869b0aba) (w 0x9fc0ca819f0f35 0x9541414195850a 0x12442668578833f 0x752141c53b0aaa)) (q (w 0xd5c391479b8036 0x56426547e986b2 0x1ba23f6c30b0fd7 0x1ba62b9856f02a6) (w 0x1c0a3f7c55d0b11 0xccc17447f187ee 0x14f41cf47f38662 0xfe61fc84308feb))) (q (q (w 0xdba3fbc1b503c5 0xfdc21847f9878a 0x152c3f743f7878a 0xfe61e283f88ff7) (w 0x12a3fec5610add 0x10142be47ff8612 0xc2c2b74801849e 0x1a2615686889007)) (q (w 0x1202402c3e90d7d 0x782403c453099e 0xf402b48098a52 0x16543f7403d8086) (w 0x202e19f80568087 0x15ea406c333086d 0x133c28142498492 0x20461d3837c901f))))))) (q (q (q (q (q (q (w 0x15e2409c54b0b1d 0x15f240ac16502ce 0x1b0a0b3c16502ce 0x202440a48178b2a) (w 0x17a20b1c16502c6 0x17522f4c3390b56 0x1756007828d0b66 0x1212404c5910e41)) (q (w 0xa243f44485804a 0x12021bac37106ea 0x1bba40ac319063e 0x8c24248198446) (w 0x206e26e8520890b 0x1d3a40ec45308bd 0x95c13e481f8446 0x18f42cf86469043))) (q (q (w 0x20461af88108c8f 0x208e11c85590af5 0x20962c885950ca9 0x209432b859f0cf1) (w 0x209617e845e8cf3 0x15da413c2b3090d 0x10062008435062e 0x1aea00fc01f0015)) (q (w 0x15ea414c35f074e 0x2541cd482b8466 0xa841f9839a905b 0x20c6120826c905f) (w 0x1c82419c5590af1 0x1304361483589c6 0x164435748378456 0x20ee2ec85e09073)))) (q (q (q (w 0x20f6270812b0911 0xe7a41fc591106d 0x21062a982b5014e 0x20dc421c7010b11) (w 0x15c2422c55d0b22 0x1b140f148478ac2 0x166434287c68d8b 0x65c34287bc9093)) (q (w 0x51a3dec5990342 0x1584246848702f6 0x15cc2b784c10a76 0x2136287856c9097) (w 0x15b2427c2b305bd 0x138424748518ac2 0xe6401a80a890a7 0xd5e1ab87f890ab))) (q (q (w 0x51a3fcc3c30861 0x1a1242bc1a1032e 0x32c0474837906e 0x216e15682f090b3) (w 0x1a9242ec0830015 0xa7c16e485f86be 0x8fc36246f18de2 0xe41a782de8d8b)) (q (w 0xb7c00b82d68073 0x218614f82d6802f 0x75a431c08306fd 0x5f427a479b8f36) (w 0x1fee3fd872110cb 0x1a6a34ec8550d39 0x20c242ac4bf07d2 0x205421a4185830a))))) (q (q (q (q (w 0x20c601382a8902b 0x219e11d811703c1 0x1202434c11903c9 0x205640a83170626) (w 0x7ba435c4030869 0x19405b486d823e 0x21c6074875a90df 0x1d8a226c33b0899)) (q (w 0x10e421f48738a9a 0x21d62ce856a887f 0xf841c148778972 0x21ee25c856a90f3) (w 0x86c3e18857033d 0x13743de47978f2e 0xac3d247bd8a92 0x21f625d85228f4b))) (q (q (w 0x1f0c13e850f102d 0x1d8a287c76309ca 0x167c3cb487f8b2a 0x22061ff86808f2f) (w 0x11ca441c0a10d01 0x173c14747ab8f56 0x39c3b3428f8b4e 0x1d9e0be87b08b9f)) (q (w 0x143a3d8c35f073d 0xfb4355450f906e 0xd7c1bd48858452 0x22263a582da910f) (w 0x222e1d5829506f5 0x15ca370c3a50dc1 0xd2c291488d87c2 0x114c24a8460911f)))) (q (q (q (w 0xdec00e837c9123 0x75c0dd801e9127 0x21c200fc38103ba 0x3943a4489587fa) (w 0x22660708430912f 0x226e1a583a90889 0x227604382970705 0x121a44fc34d088d)) (q (w 0x22862a484e9055e 0x228e2a484dd0b09 0x229620b833b088d 0x162a453c54f104d) (w 0x1dc0e648a98836 0x22b611485729157 0xdfa35dc54f0d75 0xfb42b848af852a))) (q (q (w 0x12fc00b88609163 0x2186447834b0752 0x131c2ae82270ad9 0x1c3e2ae870e9167) (w 0xc961ce8325073d 0x22d61cc80350739 0x9b245bc3070995 0x11c245cc23d01ce)) (q (w 0x21942c448bb8972 0xe9c40248658b0a 0xcf4170480586be 0x115409487a8917b) (w 0x14f445a47a9856e 0x30c2b748bf8a66 0x230e0d285229183 0xdf2462c2950705)))))) (q (q (q (q (q (w 0x12e442848c786c6 0x23260b9851e90a3 0x1c1a465c45508e5 0x8fc13347078826) (w 0xc84191858a919b 0x153c159848e919f 0x157411687a291a3 0x235619e852091a7)) (q (w 0x235e29183230a39 0xcf4254829505ad 0x139c28e48d9855a 0x237619082d891b7) (w 0x9a246fc8cf0a3d 0xa5444348e181ce 0x238e1b2839c910f 0x1b42472c55d0f05))) (q (q (w 0x16442b548e78b3a 0xdea474c55d0972 0x164c34d48eb87c2 0x49c0f948ed87c2) (w 0x1096176842491df 0x1f6a478c1ab0399 0x106c41a47db81be 0x1cb6085872c906b)) (q (w 0xb5c00b8307053d 0x23d60ba84f691e7 0x23de08581b903a9 0x1472365c1910d95) (w 0x15cc39b84e10326 0x48c0c9813891f3 0x23f62a881ee91f7 0xa7a47fc355071d)))) (q (q (q (w 0x121a480c01d06f2 0xec417444878a92 0x153c41442fd85fa 0x13742a4848e9053) (w 0x241622a86029207 0x241e114859f0ae5 0x211e0a38737108d 0x242603880790b65)) (q (w 0x1c1e1eb83650e0d 0x242e19d834305e1 0x51a439c70110e5 0x15bc2b5815d0402) (w 0x7740658284921b 0x17f62fe81cc921f 0x15b2482c4a11209 0x1afa488c53b0452))) (q (q (w 0x9c1c743df87be 0xaaa35fc0a303ca 0xff438949138626 0x177c2ad4915847e) (w 0x103c1228712922f 0x246e19780549233 0x76248ec25510d9 0x29c36a41d98116)) (q (w 0x217e1d3885e8dab 0x81c09280650155 0x4ac3c5420783de 0x17e62ec85f88f17) (w 0x19ea35ec6bd0719 0xe9c457491f8412 0x15243b1492186be 0x8242b8492389ba))))) (q (q (q (q (w 0x142413783c30962 0x63419a80eb086e 0x209e22a8826924b 0x23da429c12310a5) (w 0xa541c042198432 0x235627188d4924f 0x24a609482b70919 0x132a495c1bd03dd)) (q (w 0x2032186c30d02be 0x13943e1480d8796 0x24be17b83d4925b 0x113e1a583ab089d) (w 0x100418985270e5d 0x1e2e2a8878a8803 0x13e2498c32f0869 0x13e628e85230646))) (q (q (w 0x24ce25f83490a45 0x240249ac2290de9 0x16544594901860a 0x248e2c889229167) (w 0x24d2443c3a7110d 0x125c3dd49358b3e 0x24de24b87b48f77 0x1b52452c3a91149)) (q (w 0x164446946d58aa6 0x23ee25288fa91a7 0x214a46cc3a711b1 0xeac2fd4853894a) (w 0x201e24a88068bf7 0x1ab20c2c0e30309 0x164c3f346ad8cf2 0x21162a688448fcf)))) (q (q (q (w 0x20da3fdc54b0ff5 0x88448748378b32 0xa0e2998282921f 0x2182287c5990a1d) (w 0x129447c48618b3a 0x244003809291f3 0x108c1778426800f 0x122c29a848e8123)) (q (w 0x108e081881e8127 0x109e002800910b1 0x122e1e283cb05d1 0x123e2b9830d01a9) (w 0x1c820e7c0fd039d 0xf7437348598b26 0x115c2a349398abe 0x24f618385729277))) (q (q (w 0x151a49fc34b0895 0x15ca4a0c55d0a9a 0xbc24a1c4c10456 0x251e1eb894587ca) (w 0x25261a583ab0889 0x117a4a5c5951159 0x22c42e494d8966 0x152c1b283a2929f)) (q (w 0x26c0da81e48747 0x169c2db807a92a3 0x1996202866492a7 0x1c4a4aac4eb0125) (w 0x255e050840f049e 0x182607080e50c11 0x254e04d80a312a5 0xe6a475c3a511d5)))))))) (q (q (q (q (q (q (q (w 0x1b4a4acc029005a 0x118c23082fb096a 0x153c159877e92b7 0x155c20385768eff) (w 0x1a463488578880f 0xe024aec5dd0555 0xbdc218495f8a82 0xee421042f7886a)) (q (w 0x258e04a838c92c3 0x25962d885c30239 0x259e32184970c89 0x24bc4b4c5c50bdd) (w 0x209e24f882692d7 0x1b4a4b6c24511c1 0xe322f4c5e90312 0x1284244496f813e))) (q (q (w 0x7ca4b8c455024e 0x211c299853f023e 0x47c0a348478ae2 0x14cc29f856103e6) (w 0x133c24a848292e7 0x16c42de497588a6 0x171c2e0811a8b7b 0x102e205857c8237)) (q (w 0x14c41ba83b5122d 0x12fc1a2851a86eb 0xfbc1ee82f0922f 0x2a4bcc6e712ef) (w 0x1e7e0ea879f0376 0x25ee1dc832905e1 0x88c2ca88370db5 0x13a41dc82f0906f)))) (q (q (q (w 0x16542a4887f0fde 0x88c40b86b10616 0x21fc4bd87ee92fb 0x205c358830b0b2a) (w 0xccc2e8497b8446 0x37421b836f0cfa 0x132c140807508b2 0x13d40a081750b5e)) (q (w 0xbc41d7861f0c42 0x183c30d861706aa 0xbc44bc83d707b2 0x25e618583c30446) (w 0x54c2658219028d 0x16544bc84ef04fa 0x88c40b830b0aba 0x20dc358854b0c32))) (q (q (w 0x183a10cc97d12f6 0x185c44288999132 0x186c05089798d02 0xfcc1dc82f10836) (w 0x184c30c82190b16 0x16544bd854d0a96 0x205c358830b0786 0x221430742198446)) (q (w 0xf0c1ff897892f7 0x95c30980a10d62 0x1dbc0ed49798432 0x1c823b7c3550a72) (w 0x185c3b783d70be6 0x16544bc861b07c2 0x564358830b0786 0x8643428223102e))))) (q (q (q (q (w 0xee420f82f08be7 0x18623b7c54b0e42 0xc2c2ca876f0be6 0x17ce11188170d62) (w 0x24043cc879f05b1 0x186c11181dd0e9a 0xbc4193832312f2 0x20dc358830b0aba)) (q (w 0x22cc111881702b2 0x1dbe10c85f30d0a 0xf6430d88810c2d 0x1ac4050876f07ae) (w 0x1dbe10c82570c26 0x1443cf891b086d 0x3dc1f8842705de 0x1a743a683770c36))) (q (q (w 0x77406e85450376 0x165414281d5121e 0x1ac418583c30aba 0x1dbc30c815f04b2) (w 0x5642f985810b06 0x95c111881702a6 0x86434288b3106e 0x95c34c86128433)) (q (w 0x2941ce43778466 0x15c2213c3670aa6 0xc1449e45818786 0x17ce496887e8b07) (w 0x4e434ec03f0015 0x4ca3a6c4a70742 0x122200ac139002a 0x1dbe2a18539094e)))) (q (q (q (w 0x1e660af815d01a9 0x72c0e6800d0d15 0x5040a282308d17 0xfec1fa85e08f3f) (w 0x1b8c08f873a906f 0x1c042c7473b83da 0x220610988aa8b1f 0xb62477c55111dd)) (q (w 0xa5c1c189018026 0x17842ec82aa921f 0x24b62d9895c9237 0x1d760fb82a10eb9) (w 0x21fa49ec09b0719 0xf0c21b487f8a92 0x7402f800a92bb 0x17e3ac81e0803b))) (q (q (w 0x224a475c35f11d5 0xe724bcc3e106be 0xf0c1b747058e0a 0x82c10885ca92fb) (w 0xa9c051852a92ff 0x260629c81d48a57 0x7424c1c24504cd 0x9142be498581f2)) (q (w 0x12d425986d2930f 0x12d61a983708967 0x99a419c2391065 0xa1c36049898316) (w 0x263601385b29317 0x8e612182390b91 0x1b12121c78d0d1d 0x22b2347c40f0142)))))) (q (q (q (q (q (w 0x1da2362c5a107ce 0xb1423b4769810e 0x149424142cf859e 0x26462678779131f) (w 0x17fa18bc3170da5 0x17fe1ff80a10d26 0x1d12295c1190a55 0x1cd24c9c8810a5e)) (q (w 0x16b24cac233022a 0xc54283499780f2 0x2fc1334999863e 0x164c3f740bf84da) (w 0xa24412836e9337 0x17142f783d2904b 0xb9e17383d28b8b 0x17822f7c9130715))) (q (q (w 0xbdc2188313078a 0x26761aa84350716 0x206440f801b011d 0xf9c49f848e811f) (w 0x14c2247c0f10b42 0x8a4247455b8ab6 0x157c19d82f0891f 0x8a42b7844b098a)) (q (w 0x3c42d083e70d8a 0x84407d81d08897 0x183c2c9870e8d8b 0x1c3e308861b0c46) (w 0x24fe25c84a90a45 0xb5a4cfc41505e1 0x1b9c2d285150a26 0x8b421583c30b02)))) (q (q (q (w 0x188a289c3cd0c1e 0x1baa28ac6110432 0x7c22c0c9910f72 0x1ee629985551056) (w 0x20ae1288255028d 0xf4439149a183e2 0x240a03ac0750792 0xc6c28149038946)) (q (w 0x5b42e349a38626 0x9262ac8248934b 0x15ec18d855705d1 0xc6c2e249a78afa) (w 0x26a62bd857d0aae 0x184a4d5c0e10eb5 0x10d240cc6111032 0x35e4d3831301ae))) (q (q (w 0x15662ac81fb0af5 0x35e1e580d70915 0x11da4d6c54d03ed 0x171a4d7c4b90952) (w 0x36a4d8c2370482 0x30405d8075063a 0x2ee17182e680eb 0x3060b4816b01b5)) (q (w 0x18e206dc7c30d55 0x5ae31d863511d2 0x1b4410489850f91 0x167c32742e78972) (w 0x112c30e431d8b3a 0x16b42fb444b8c1e 0x153412b80428bef 0x1b462d0866c8087))))) (q (q (q (q (w 0x1f262ca85930c9d 0x1b463e486d10cad 0x16a225c44b0c35 0x14ec237405b8136) (w 0x152427588588f93 0x26e04d87f69367 0x1c9a3fbc23b0b91 0x1d540eb858f0ece)) (q (w 0x1acc2a688428b1f 0x188c30985930aba 0xb5a3aac6110c36 0x6b435f4843894e) (w 0x17424dac9090d7f 0x12f423b45d1901a 0x183a4dbc4ab020e 0x145403b861b091e))) (q (q (w 0x16bc22c83f300d6 0x1dc28a448f87fe 0xd541ff83710896 0x1b2a225c48f07e6) (w 0xa16142827f04a2 0x86c3e186cb033d 0x112c30a419f850a 0x123e3d986ee8897)) (q (w 0x1ece29c81b90fb9 0x1cec0a381bd040d 0xd544da42078a9a 0x47423e855a936b) (w 0x26c4a8823b046a 0x170403d8001036a 0xfec41b85df0b72 0x1ee074800f07ea)))) (q (q (q (w 0x6d608584ad0f55 0x163404d898d071d 0x156e174823d0142 0x232a204c40d0812) (w 0x52c13344a18942 0x4722dcc1cb0d16 0x8442e447ab88fa 0x251448648378416)) (q (w 0x21643f784eb09d2 0x3c20448cb8a92 0x112c1b8836f0512 0x79c3f7440986aa) (w 0x187c4968549004e 0x164c2ae88ca83cf 0x102620486129197 0xbec0f182650a11))) (q (q (w 0xe3c0ed807b0356 0x10b43078953045a 0x42c0e185d101d2 0x3c03584090c3a) (w 0xd54309836f06e2 0x1ee22583f507f6 0x79c281847f0b19 0xfcc2ad82f505f6)) (q (w 0xd541b78371001e 0x188c30d85930896 0xa9c14741e78712 0xb941d788cb0c3e) (w 0x3c31183f303ce 0x186c1aa836f06e2 0x99626282f083cf 0x1c3c03781e70d3d))))))) (q (q (q (q (q (q (w 0xa1c4d7862100f6 0x102430e810b06de 0xd5430983710386 0x28c2fb84b683cf) (w 0x26641c785030316 0xb8c18c8315063e 0x1ec387806f03ce 0x3c14389af0c42)) (q (w 0x1874085837106de 0x70c22583550c26 0x1ac2c7406f8812 0x188c2ae854d0b5e) (w 0x1be1f9806f036e 0x1ee30780770c21 0x79e11e86990c21 0xa3e225806f0c26))) (q (q (w 0xf9c171c7370d5d 0x1f7c30342e58b26 0xb9218cc0dd01de 0x186c2c987ef04ba) (w 0xc7e2a685af00f6 0xc7a1fdc4af111d 0xa3c03783f307fe 0x4940f7406f8c46)) (q (w 0x1d3c08187010016 0x6dc11686d70e7a 0xffc387428f8a9a 0x185448f86c68813) (w 0x1ac430984090c36 0x10261ff806f0786 0x10b60d384af0271 0x186a225c10b0941)))) (q (q (q (w 0x25447f44b787fe 0x156e380886c8a13 0xffc20481df0ea9 0x184403783c307e6) (w 0xb8e2c982e28813 0x163e0c9819d028d 0x6c40e6820b06e9 0xdcc14584530b5a)) (q (w 0x52c12086d28363 0x7441378269035e 0x37c10980771102 0x1fbc12e82e286eb) (w 0x183c309854d0b26 0x12dc03783c307e6 0x184c021861484bb 0xf44206837505c7))) (q (q (w 0x1bc1d883f304ba 0x1eac298425d8812 0x26d400185e30b7e 0xbe41b9807900e2) (w 0x7941c7824b048e 0x103405086990b8a 0x12dc215806f0762 0x9740d683550d7e)) (q (w 0x116c08043758812 0x169c2f185bb0a62 0x2f410b805b0b66 0x7341b98011041e) (w 0x6b41ba80770d9a 0xd54204825d0d7e 0x1d3a02dc06f0762 0x8a4142406f8216))))) (q (q (q (q (w 0x188a080c0f1017b 0x254340405b80b6 0xa1628a861484bb 0xa3c30743758ee2) (w 0xdd41e686110c26 0x664103428f80b6 0x81e12b827d0322 0x81c113825d0e75)) (q (w 0x184c12b855d0b2a 0x97602d8615070a 0x246c16b81b10d69 0x122c48486c1050e) (w 0x10d44ce832f0626 0x10ac1b58385075a 0xf141aa838b0542 0x943b880e70796))) (q (q (w 0x97434083550716 0x16c441805b051e 0x36405682e88363 0x1082010c021054a) (w 0x2b63f787630652 0x1a6a06cc7010e75 0x5d4393428f8982 0xd1448b856d0a46)) (q (w 0x139428f42a5897e 0xc0410e87270b1e 0x157425f856b0ada 0xa3e2c8828e86eb) (w 0x248a075c0eb0e91 0xafa1c7c903132a 0xb641708035094e 0x184a15fc41b087a)))) (q (q (q (w 0x164c2d7806b091e 0x2a1d8c1b10c36 0x183c03fc07f010a 0x184c35980d887a3) (w 0xf0c30d8681012a 0x18440d8805b0762 0x1b3a1d8c05b1106 0x12bc29044098306)) (q (w 0xe2a21ec34b081b 0x6c430d445b8542 0x1a2c10585c8891f 0x16c441825c8417) (w 0x140c0c6833684bb 0x188426685051346 0xbcc26484bf10e6 0xc7c20d841505e2))) (q (q (w 0x18820c6c4b10b26 0xa3c3cc89b10632 0xf9c2c9869b0292 0x26c40ff85c88633) (w 0x62c0c381c9038e 0xed41db850508ce 0x13141e986210c3a 0x105417882f3097e)) (q (w 0x21cc3f784cd0836 0x6341b683190e02 0xf9c2c9869b0962 0x16b42f585f10a9a) (w 0x2424309807b0b62 0x1ac02c807700f2 0xe2c012848f0386 0x97402d868106aa)))))) (q (q (q (q (q (w 0x187a0c6c1b10762 0x133408a81270906 0x1534380887303ee 0x99a0d8c52d0356) (w 0x7142e489b1030e 0xa2c23085b10b5a 0xa3c26386210c3a 0x14b40d781b10292)) (q (w 0x1b1a0d8c69b0962 0xdc41e181cd0412 0x184c2c980990362 0xe2c0128095091e) (w 0xdc41e1805b0d02 0x9741aa818d06e6 0x16e02d88830762 0x9bc13481891361))) (q (q (w 0x6260c2883701c6 0x129426e819d0a39 0x16e02d8622831b 0x23ba0cec28b0e45) (w 0x61c13641b1836e 0x180a0ffc23b038f 0x976477823b8a86 0x5a408e428f894e)) (q (w 0x16a18cc9510136 0x206430a431f881e 0xff40358883066f 0x12c4230436d80b6) (w 0x211c22980f90763 0x187c30e881f0846 0x88c03781b10c1e 0x185434080950c26)))) (q (q (q (w 0xdc41e683c307fa 0x184402d835506da 0xdb602d83fd1106 0x187c2b684530761) (w 0x17430e81b112e6 0x108c047806f01f2 0x88c2d08101103e 0xcdc1b5861b0c26)) (q (w 0x67430e433786da 0x16c3508336833b 0x168408043378c2a 0xcde19b861086db) (w 0x18d435384ab0a39 0x176c15543b18c72 0x11fc0b6811d0b86 0x8fc2be805f0636))) (q (q (w 0x1a041aa838b004a 0x203c30f411d80b6 0x11cc4d784550c42 0xbec30e810b095a) (w 0x16cc174828905ea 0x15e21e9c287001e 0x5cc098446789aa 0x6c430f448f8e4e)) (q (w 0x114c41244b78c26 0x187c30e89a90b77 0x1cb40d8824500ea 0xe2c01280950c26) (w 0xdcc02c806b06de 0xc7c02d868106aa 0x1bf43074075866e 0x1ac03a88950c26))))) (q (q (q (q (w 0x16c19b835506e6 0x155c15183d280eb 0x9402d8775096e 0x1641aa838b012a) (w 0xc7c03a83370d02 0x167443d861c87a7 0x1bac2d986210516 0x186c25b8555134e)) (q (w 0x9404a8775048a 0xc7c34083550716 0xf4c2d782f90786 0x26403a805b066e) (w 0x144a25bc31f0d02 0x15d430981b70f72 0xa84340809504c6 0x10ac1d683550716))) (q (q (w 0x16bc25b836b070a 0xc7c03a828707a6 0xc7c08e805b066e 0x55c0894075866e) (w 0xf609a803d00ae 0x1544482878512e1 0x1d603a861080af 0xf6020834d0079)) (q (w 0x82a08ec4a504b9 0x16e4155821109b2 0x14942be89a7104a 0x2ec3ba82450a52) (w 0xdb42eb85ed0c2a 0xc2d385b10b66 0x1dc03c807b004a 0x1a041b9838b00e2)))) (q (q (q (w 0x1d40e1805b06aa 0x1852001c42b063e 0x2ee0e1807b06da 0x1e401285b301ad) (w 0x1a041b9838b00e2 0xc7c03a805b06aa 0x186c001861281af 0x9144d4400381ae)) (q (w 0x35e21582f90fb6 0x21ec25584b90f91 0x1d406b805a8417 0x35e18f83550716) (w 0x185412ec36d0c1d 0x12e4151819c866f 0x12bc447861f0132 0x18842d081a5023a))) (q (q (w 0x185401282a1012a 0x187a04cc3550716 0x15f411981ed024e 0x2642c0891b0636) (w 0x9406b83370792 0xd5434080950716 0xc17c831f00b6 0x1884105861c8133)) (q (w 0x49c49b861e81af 0x44c099411d822a 0x1e242be4015802a 0x8444b6419d8472) (w 0xbe42e285df033a 0xc4c2e7419d8546 0xf140ce891b066f 0xbe441187db0c36))))))))) (q (q (q (q (q (q (q (q (w 0x1a041aa838b004a 0x23cc06e8930833b 0x241c25787970972 0x18541e1860f0c42) (w 0xe2c150861b079a 0xeb402d819d06aa 0xc04c836b070a 0x9ea1b6c075063e)) (q (w 0x8cc0c186ff0f86 0x10d42be850701ba 0x160448d83130636 0x186c1e2836d0c2a) (w 0x9404a82f9033a 0x1d434083550716 0x16c18f80030132 0x12b416d40038c26))) (q (q (w 0xa241a680410c3a 0x9140c489a70c0e 0x26615082870176 0xbd448985810671) (w 0x10c421780e50626 0x17742f580990c36 0x9448485ad0b62 0x1c403c836f0716)) (q (w 0x16c34085af012a 0xd5403a8003063e 0x1f3c02d40038c26 0x1e12001c00300ea) (w 0x23bc3b781ed02fa 0x123a02dc127051e 0x40c0ea407583a6 0x2ee08387568133)))) (q (q (q (w 0x1dc20c4c0410859 0x48409c419d87fe 0x139c28f41d38326 0xa3e39385690326) (w 0x11c217ac4cf0f19 0x51a17cc4b90956 0x1d5c0a3431f898e 0x5c439388f70f4e)) (q (w 0x9ea19cc1370276 0x42c19c427b81da 0x23ec16688528673 0x6e4081814686db) (w 0xba21d6c1d703ba 0x45c24143c98b76 0x10b6292895a87a7 0xec2147c341051d))) (q (q (w 0x87c39b858f09ca 0x133404943b189f6 0x1b2c13a892a891f 0x10be2f7842e896f) (w 0x1b4a283c3450a45 0xa8c391451381f6 0xa8424745af854e 0x16e625687a8891f)) (q (w 0x1fda2ddc3c31219 0x14ec17c4235846a 0x91437545bf90ee 0xd261a482f08b87) (w 0x21dc302855f0682 0x17460d688808b8b 0x694260882b04f9 0x81e2ae82068baf))))) (q (q (q (q (w 0x178e42987371095 0x24322f5c7370add 0x1fbc46589b307ae 0x2542c045ef8aba) (w 0x22cc3424581871a 0x1fba2fbc5890be3 0x18162ae85870652 0xb6a340c20903a1)) (q (w 0x1304342468b853e 0x1a9e26688008d3f 0x146a357c4df0a41 0x134c21644df89be) (w 0x9242be857b09aa 0x248c34f851c885b 0x11ca359c7bd09ba 0x184a088c2990222))) (q (q (w 0x1b3e3cb86b58d42 0x20ac37d832f0e21 0x49c3a681bf03de 0x37435086130aa2) (w 0x1ad2367c1a50d9e 0x10f427087c30bae 0x694367861b111e 0x20ac0c8827c8d9f)) (q (w 0x15d4350861300ae 0x20ac0df88fc8323 0x1d443a686a10c26 0x2ec0c8821b0d96) (w 0x188424d861d08aa 0xc30f84930d9e 0xee413286c28323 0x181427580db0f86)))) (q (q (q (w 0x22cc34287ef10fe 0x1acc310849b0c3a 0x187c0c886230a92 0x177206dc0030926) (w 0xd541b8842f1212 0xa4c46b82f08323 0x10be237855f10ae 0x1b04143898508e5)) (q (w 0x1b3e0de88fc8bbb 0x10ba36bc6cb0271 0x12e43d188510a76 0x1bee275887e885f) (w 0x1d32387c4eb0911 0x20ac0f784b700ce 0x16e2a8812700b6 0x19e14c810d0941))) (q (q (w 0x1654311805b0d69 0x1be424984550176 0x16e00180db0b3e 0x187a06dc6a70125) (w 0x5d427a405b80b6 0x1884217861c8943 0x19ae3a2866a896f 0x1a9e0018493096d)) (q (w 0x125c353859f0c41 0x1a9e02d80030932 0x12e4447876d0c35 0x188430e860f0d96) (w 0x8a410d80030926 0xc24b84990d4e 0x1a9c111861100b6 0x18bc33586388e47)))))) (q (q (q (q (q (w 0x1264391859f0b42 0x1a9c11482230006 0x1d7a02dc05b06aa 0x20ac47e462f8ac2) (w 0x19ae0db81270846 0x1f0c11386850df5 0x10be254842e8d4f 0x24fa37dc4231055)) (q (w 0x117436047238696 0x10f222ec0030d9a 0x47c00a473b89c2 0x19c424c866e802b) (w 0xb9e1e182e68ce3 0x185239ec85110ad 0x13040c6405b80b6 0x51c3a8870e831b))) (q (q (w 0xa4c398470f8a92 0x1abe19e86ae8e63 0x51a3a2c3dd0add 0x20f42b987498982) (w 0x1d362b7853b0ac2 0x1cdc11784e510e5 0x1d46273851a845f 0x1d562af83dd0ae1)) (q (w 0x51a247c115091d 0x1d5e29d8561107a 0x139417883210a35 0x87c1f783dd0fba) (w 0x12e432486270e6e 0x57e0af80d0843f 0x1d8a275c4eb10e5 0x16c441b475f89ea)))) (q (q (q (w 0xc7e2b0831e8edf 0x1dc626283ef0ad5 0x15ca181c3030f29 0xc7e39b856f063e) (w 0x8c23afc6050ebd 0x18144cf478d8402 0xc0e181856a8f53 0x1cdc0a384c90ae5)) (q (w 0x1eae0c388368993 0xfbc1a38047061d 0x1ffa023c4c50526 0xea43bf40198032) (w 0xe8e20e83a2861f 0x209a0ecc1b703b1 0xe944bc477f8a9e 0x1f762c988348f73))) (q (q (w 0x1c8a3f7c59d1265 0x154c38247238b3a 0xdd62c883748e0b 0x8ba359c5990d65) (w 0x6dc3d9422f8b22 0x175e2cf85d68f67 0xc623fbc72310c1 0x165410340018002)) (q (w 0xc662c883b0840f 0xa3a1d8c5490bdd 0x3bc01e428f8b3a 0x178e25285e2807b) (w 0x132a2dac22d0b69 0xc1c16a82d303a6 0x5640dc814706fa 0x15141c0846d003e))))) (q (q (q (q (w 0xfb40eb853f0ae2 0x7e116808903ba 0xec20e9c22d0631 0x1b9c30743198b26) (w 0x3fa1d8c3c3079a 0x15843a440ff8b7a 0x1482236c56f0ae6 0x170a273c33d09ce)) (q (w 0x1e4c2b645bd881e 0xa1c3e485708bdf 0x17e426d46e78786 0x17e640186c289b7) (w 0x183a3a4c7a10af9 0xee42c5479381d2 0xa9428e83f102e6 0x234c43d84b90952))) (q (q (w 0x15743d1872709ca 0x80412f42a58b22 0x2a12fc79f0ebe 0x1f4c19c82990076) (w 0x47c09c41b5836a 0x1bbc10e87270b1e 0x62c0c385ca8533 0xeb639383ac8ddf)) (q (w 0xd5436086e706e1 0x1cba373c0030926 0x246a19bc355066e 0x940c883cb078a) (w 0xcdc0c8c355071a 0xcde1aa83fd0e5e 0x1cbc02f848f0af9 0x25f42b843c587fa)))) (q (q (q (w 0x139428d43cb8972 0xa943d1834b0e4e 0xa9625c855d0b22 0x124c03b82130bb9) (w 0x116c243448f8006 0x4542c6445b87e6 0x124c47f82a1091a 0x15242c6c0a10006)) (q (w 0x1e8611f83c48bbb 0xc6c23d81910c6d 0x14242f247c98006 0x1e2c246817d0542) (w 0xc24985510256 0x1d241c5412b88aa 0x1544284c245081e 0x1d2615b800a8bcb))) (q (q (w 0x173c1c583130321 0xd541c2863b0cca 0x248c0c687008323 0x644336418d8b22) (w 0x137422d88a28323 0xd540c8855d0b22 0x11e4001849300b6 0x3c188892c88b7)) (q (w 0xdc41b7842100b2 0x214c48683c30772 0xe341c582a1004a 0x164449188a307e6) (w 0x116c29a853b0322 0x11e402d8355070a 0x214c4a3890c801f 0x1f741f9838b0542))))))) (q (q (q (q (q (q (w 0x157449188a30a92 0xd54007859d0c46 0x19cc24b86768323 0x18d424b86368623) (w 0xbdc189891a8773 0x173c1fc838b12de 0x125c33483ff01ce 0x190a22dc00306aa)) (q (w 0x25438880d90bfe 0xffc2e7838d065e 0x124c1aa845b0cce 0xc0c883110b22) (w 0x125c30f445b80b6 0x362332c0030c6b 0x1f1c1f9838d012a 0x15341a587110e02))) (q (q (w 0xc442c8849306aa 0x179c321478b8006 0x6441dc878b0cca 0x64622d805b0006) (w 0x13340fb82330af9 0x25424680930a86 0x1544397838d0542 0xbf4232445b87fa)) (q (w 0xba4292828906de 0x15f420585790392 0x58c0b688cd080e 0x26c03c890912ca) (w 0x8fc39f845d0d7e 0x11e41aa83370c82 0x18c43d086328393 0x199c3d0864285fb)))) (q (q (q (w 0x124c1aa82fd0392 0x25447741c98006 0x103c284838d0a86 0xc2a8849306aa) (w 0x72602d81910392 0xe2c1f382a10bc5 0xd543ed840f0c1e 0x18442a8805b0b3a)) (q (w 0x64435a81c90322 0x726332861c8323 0x26d432041918322 0xc24e83370bea) (w 0xd5436085e508f2 0x3c30880030926 0xa1c27d845900b6 0x64425c845508de))) (q (q (w 0x23e2007c0030926 0x102e2ce84b907ce 0xf94178834b09bd 0x167420585c507ae) (w 0x98c0018493001e 0x3e0c884b900b6 0x192433e89b50915 0xdbc1e188e90cee)) (q (w 0x3c0c883550d82 0x1c403c876e86df 0x1b3435f88670396 0xd5433b8649035a) (w 0x824394821e8817 0x102c2c888e90d86 0x26bc23780f90a6a 0x124c3b6836f050e))))) (q (q (q (q (w 0x64425c82630006 0x67210fc05b001e 0x64431188e90786 0x1d0c316436f80b6) (w 0x23a4361822f0786 0xd541b7866d0b22 0x19021b7c1910972 0xdbc10f840b8bce)) (q (w 0x1d2c291421f80b6 0x3a41b7c26f0306 0x74c1e182090c4a 0x5ac31985910d86) (w 0x124c02d821f0c76 0x64425c84590006 0x1f242be416b89f6 0xd541fe872f048a))) (q (q (w 0x3e44d741d380b6 0xdcc104828703a2 0x87e25c83550dce 0x103c2be847b0715) (w 0xd540e98669048a 0x5ac007805b0006 0xc7c0c98722801f 0x1dc2ce860f07ce)) (q (w 0x18440078191043e 0x5ae0c68622801f 0x21cc19483bd05e1 0x20fc2c8884506ea) (w 0x5ac22b83111282 0xec40ce416b836e 0x1644007805b0c36 0x18720c8c6230aba)))) (q (q (q (w 0xd5422d419d8c6a 0x186c09380030926 0x1e8430941d38322 0x186c001849306aa) (w 0x7240e9805b0322 0x186c44a860e8393 0xa1c1e5822d0322 0x42c17c89af0a76)) (q (w 0x3c02d83550392 0xc0b5800e8323 0xa0c2dd837082d7 0xd5447f82a110a6) (w 0x2542a881910b3a 0x6dc47e82330362 0xeb20e4c00f024e 0x724150806b10a6))) (q (q (w 0x6c42a8809511fe 0x51a0b5c16b001e 0x6720e4c7270ffa 0x1cea0b5c00302d6) (w 0x250c0e9c1c90326 0x3c1aa83710786 0x1c3210fc1910b3a 0x188c2ae88a306ea)) (q (w 0x60c05f42838b3a 0xf9c178860f0d5e 0x74c2ce83d707ca 0x184c11f834b0e22) (w 0xc249821f0506 0x16c0c8859d001e 0x2fe001819d02d6 0x14ec3d1828f05e1)))))) (q (q (q (q (q (w 0x16fc17c83d707ca 0x6442ce80bf0216 0x1f84338400f801e 0x5ae29d856e817f) (w 0x646001800f0df1 0x23f42a181bd0e1d 0x1c6a0e9c1270e02 0x64448282a106aa)) (q (w 0xa0e24c8620843f 0xc10f828f8c3e 0x18da10fc61b001e 0x15a17cc6390932) (w 0xc249812b03a6 0xc24984550176 0x70202bc191001e 0x16e4178800b06d2))) (q (q (w 0x1524450870f0257 0x19c39886490aba 0x2ec23c805b066e 0xc249819108aa) (w 0x70602d821f0bfe 0x19c39888a10255 0x18ec2ae85490e1e 0x16c10f835505fa)) (q (w 0x124c0c884550176 0x704205412b8006 0x4ae02d821f0256 0x70617c85e70cfd) (w 0x16c001821f0256 0x3c310412b801e 0x74c24c861e83a7 0x15e001805703a7)))) (q (q (q (w 0x87e02b86b50c45 0x189c387814505c9 0x123c10f85490b1a 0x2ec02d80570256) (w 0xc249819108aa 0x1a842ee863a8257 0x64422a812b0c62 0xc0e0805b00ae)) (q (w 0x3e02d8057001e 0x644007898b0895 0x6d202bc00303a6 0xc249805700d6) (w 0x17f2007c191001e 0x15e36281d101fa 0x177c48983b30715 0xd8c376405b8bb6))) (q (q (w 0x95c30240fd8102 0xff402186228257 0x8a40ca414587e6 0x384072860f0c0e) (w 0xfb4456419181ba 0x6d635386aa832b 0xe0a0e0c4e10a41 0x6e14e87650036)) (q (w 0x1d343e182790381 0x15441a5844f0946 0x1a6a0e9c5a107c2 0x10d210fc55d0ec2) (w 0x1fe410f429d8802 0x248c451870107e6 0xfa417842f98aba 0xcde09582fd87b2))))) (q (q (q (q (w 0xd562ce85910cd9 0xda613487ab04d9 0x127c38b43758472 0x5cc0a343b188aa) (w 0x180c449874882e7 0xece2a18545037e 0xef60d285d70a45 0x122430187670f09)) (q (w 0x15442b7816b0a7e 0x62c11c43cb824e 0x5640a981348473 0x115408687648803) (w 0x24c346875c821b 0x1a1c2bb8233099a 0x15441fe845b0a4e 0xb9410f84ea8897))) (q (q (w 0x15a22dc3e10b26 0x8542e4445d906e 0x8e41374465841a 0x1a9c103423984d2) (w 0x8e409e883688f7 0xd8c005413d86ea 0x8e6253810d1116 0xb8416f82970e91)) (q (w 0x183c1a6804101fa 0x129c07180df0c0e 0xdd600786170756 0x1f7c0c1803d0c0d) (w 0x122e12286210e3a 0x8e648282b70471 0x122c3ea82130c1d 0x184c09384a70472)))) (q (q (q (w 0xdd4007861707c2 0x8243ea448b8c22 0x1674252874d091f 0xf8430985510916) (w 0x122e1ba800f0c2e 0x73402b80210725 0x9bc0c581870b96 0x7e417984c50c3a)) (q (w 0x824307823105e2 0x18841f9841b082a 0x23b4363845b043e 0x188c0c685930632) (w 0x184430983750916 0x3c30b83e10c2a 0x60c01e860e8043 0x181c134826d0426))) (q (q (w 0xecc0fb82330fbe 0xdd425383ab0472 0x184c09385510c42 0x3c30b83e10c22) (w 0x14a43ba403d812a 0x12943a68209039a 0x184c2a8803d0b3a 0x3c30b83e10c22)) (q (w 0x1c040de81f6807b 0x1b1c22d821f0462 0x25401e86230b26 0x49c2a883e10042) (w 0x185400786170c26 0x49c253844a8043 0x16e43b5800a807b 0x129c2a88455021a)))))))) (q (q (q (q (q (q (q (w 0x84c2f6892e80af 0xcc41ad81cd0b56 0xe34349843105ee 0x188407383ff0b9e) (w 0x184c01e8623031a 0x71a086c61b001e 0xcc402d845d0482 0xffc2e7843105ee)) (q (w 0x39c02b861d013e 0x188c2ae818d0c42 0x8430d810d007a 0x185c30984790c2a) (w 0x7ba010c611001e 0xf2c0cf83b304e2 0x12442a188fc80b7 0x1a1c15084cd0466))) (q (q (w 0x15441c683910d7a 0x74c1d5805a821b 0x49c2a885a107c2 0x112c30d405b894e) (w 0x3c30b84a700b6 0xe1423d8623024e 0x255c010c6130042 0x842f3861480b7)) (q (w 0x1f3c30841bd8c22 0x7363c782f0838f 0xf840da81c70c45 0x6f4010800f0c2e) (w 0x6d430282fc838f 0x188c2a481d386ee 0x6f4007861700b6 0x1a1c1e2405b8c22)))) (q (q (q (w 0x9c1c841f787fa 0x20f2c0a303ca 0x17242e385b10b82 0x79425381f7049a) (w 0x15641d8861d039e 0x16c2ca862307fa 0x1b3407c87d1029e 0x11e40de81c70c36)) (q (w 0x18440d6800f0c2e 0xfb42f540018042 0x16e1d588c48043 0x1bb41c187cb0d29) (w 0x25408641bd87da 0x71e14d82f0821b 0x12940f2c1270895 0xeac02d81bc83ef))) (q (q (w 0x13ac01041bd87da 0x8e62ae83ed043e 0x132a126c22f0de9 0x255439b88b10802) (w 0x1bb449382c30522 0x129c1f6855d0702 0xfb41c086ed05aa 0x15fc3bd89ac8537)) (q (w 0x180c24482b70016 0xa6c2a2854106c6 0x8e42a48127094e 0xbac17684208473) (w 0x14dc2a087a48537 0x17ec251837d0f7e 0x16dc03e42c38756 0x241430e407d8b4e))))) (q (q (q (q (w 0xa8403e800d085a 0x155c02c809f0716 0x1f6c12289190a4e 0x1f3c309840f0eea) (w 0x1be42d086150c22 0x18841d5805b0f9a 0x185c1f0800100d6 0x186c1f082c3001e)) (q (w 0x3c30b800100d6 0x36311803d0c46 0x184a01ec35d1279 0x1844311800d0f9e) (w 0x1c0409389ac801b 0x79c1c68613012a 0xc1c1c0854506a6 0x106c20a861505e2))) (q (q (w 0xc640da821f07e6 0x1ac47683e10b26 0x3400786170002 0x16e1c2823880b3) (w 0x172417d85d30519 0x14b40d7846308c2 0x62c09a80f90396 0x9bc134818302ca)) (q (w 0x183c039821301d2 0x2494303804100b6 0x49c30e86f90c2a 0xe14253805708f6) (w 0x1574007861700d6 0xcdc0da40578c42 0x202dc5490b2a 0x16430d861100ae)))) (q (q (q (w 0x39c17c4001801a 0x16c30a80010b22 0x186c006800f0c2e 0x179c309400180b2) (w 0x74a000c6110002 0x152400786170b2a 0x15c000861480af 0x2462000c00d0c22)) (q (w 0xc8c1784057812a 0x1534095405985fe 0x1f603981ce80b7 0xa6c05683d90f29) (w 0x15742a6804304ae 0xf641b0837a813f 0x138c467840c81d3 0xf6426082f10d0a))) (q (q (w 0x69442a86ab102e 0x15a446f82f08257 0x1f44035837d07b2 0x1a1427285f30a6e) (w 0x4ac10482270f86 0x9f2095c855034a 0x1f420b2c8170d3e 0x4ac30a41cb80d6)) (q (w 0x74e2a686128257 0x6940b241e78be6 0x89c34281e68473 0x1a140e980ac83cf) (w 0x1aac40b83d90982 0x74e215838503ce 0xa3625882871039 0xf642b488df0841)))))) (q (q (q (q (q (w 0x4ac0e9429b8b16 0x2841c8412b8c2a 0x1ac3e881d28587 0x148429b82d10702) (w 0x1a1427285f30536 0x82421583850f86 0x72c0f341d3844e 0xa6c29b82d30702)) (q (w 0x215c27285f303a6 0x89c10d87c30d0a 0x72e21583850412 0x59413f81a901ed) (w 0x72c40b84c10d0a 0x18420b2c42b110a 0x72e11c81a98446 0x115c11882030a8d))) (q (q (w 0xf641b088e9043e 0x74e2ae8923015a 0x79e26081510a3d 0x13942b7802103a5) (w 0x1574056876307b2 0x74e19081e68043 0x1e8a0f3c1410ea5 0x3ec39242038a76)) (q (w 0x82c2af81c68437 0xf6417841c790f6 0x8c629e837a8417 0x153443981d30e41) (w 0x105445141d389c6 0x9fe3e1846c8473 0x51a14dc2fd038d 0x158405d858f11b6)))) (q (q (q (w 0xb4625584b90a76 0xbb60d288db0f85 0x5217cc2591151 0xbee0a081a5095e) (w 0x9fc17d89570c25 0x21544cf42ff87c2 0xf844a486230633 0x10f42728622866f)) (q (w 0xf844a181c90326 0x1ba439b80f486bb 0xca421e8193034e 0xca61f0844f1292) (w 0x222a168c2d1038d 0xbe2132c26506c2 0xf8436387c309de 0x4b415d849085f3))) (q (q (w 0x1b42ea412d89da 0xaee00787d10a56 0xafc055c0290155 0x153406c876b0876) (w 0x98c30982e3033e 0x15743ca8307043e 0xf840da845711da 0x114c15d845e857f)) (q (w 0x1be40da861f057e 0xe1430e85150c1e 0x82425888850aea 0xf843ca82f30d8e) (w 0x99415dc8ed0aba 0x1112132c3e111da 0x17404642bf8676 0x1e3c06481bc85c7))))) (q (q (q (q (w 0x132c44640c98756 0x1e5429f82230132 0x47c3e1409987c2 0xbce3b882f0837b) (w 0x183a0e4c9430391 0xf3c21b437581c2 0x70c0e5861486ef 0x93c05087128397)) (q (w 0xc6c26d82aa8703 0x784397847f02da 0x28c343857d0eb2 0x28e1fe8915047e) (w 0x177a155c4a30d5d 0x149c2c0431b880e 0x8c42b743918ef2 0x4b609682f08463))) (q (q (w 0x201c2c083870d79 0x62c11a4387899e 0xdda11ac26f04d2 0x25a41ea43338666) (w 0x134415186a886ef 0xfd41e384308547 0xece0b2812a8727 0xf0c29084e104fd)) (q (w 0x167c21a8431065e 0x167c13183b2878b 0x1fc40b385e88767 0xf2e12482450e3e) (w 0x177c11a81ff08c9 0x8d62cf88c283ff 0x71a1e7c0730fa1 0x1474197832312ba)))) (q (q (q (w 0x12ac2cf81a5046a 0x4ac31043d58972 0x1852095c5750cf2 0x19e4095862102ca) (w 0x85c1e7412b8aea 0xf1c18986d30b5e 0x10d412582470c3e 0x1a641618899007a)) (q (w 0x419980b907fe 0xdda01ec12b0386 0xbdc1c6831306b6 0x28416184350862) (w 0x25ec30a40a187fe 0x3c01e80a08257 0xf4070812a807b 0xf62ff8575050a))) (q (q (w 0x188c050c3fd0701 0x234493403d807a 0x1d9c06c81bf0ef6 0x89c3e1809f06c2) (w 0xecc056876312c2 0x95c02d8207050a 0x15342ca88850432 0x10ac1c285750086)) (q (w 0x1c4400a409f8c2a 0x167c0d284af04fe 0xe44310401587aa 0xcbc1e18015015b) (w 0x3430f84350862 0x188c30a81450386 0x5601e8613013e 0xa41c387150c41))))))) (q (q (q (q (q (q (w 0x2c30e812503da 0x764041861f00de 0x206433582230df6 0x188c30a81450c22) (w 0x36601e8613013e 0x37430f87970159 0x3640e18015001a 0x18540a2809f0c46)) (q (w 0x82006c03d0c26 0x20e410f822f0f1a 0x172200ac54d0b22 0x62c0c38269046e) (w 0xe4c3eb82130bbe 0xa5416d40218662 0x714448409f895a 0x2b628084fd04de))) (q (q (w 0x1c0406081490235 0x2b408e8483135a 0x114c29881ab035e 0x94150809f0c3a) (w 0xed41c6838b012a 0x844b5835b076e 0x249419886070082 0xe142ae80150c42)) (q (w 0xf4309842b001e 0x70c000861f04c6 0xf0c21a832f05ee 0x10d200ac00d0862) (w 0x8614e82f70796 0x8409e84cf0635 0xbdc00a8623053a 0x340e180010c3e)))) (q (q (q (w 0x862568338802b 0x25041a989630fc5 0x15342ae84570ed6 0x1c9a012c03d0c26) (w 0x15340db822b0ab6 0x49c38088fc815b 0x1bc3a780250206 0x184c0db81d9015a)) (q (w 0x21741d64025807a 0x7640f686ff024a 0x854135405780ae 0x10d417b85e90f12) (w 0x1a1c2be867d09b2 0x208c02b82330fe2 0x184c00f860f001a 0x18440128623007a))) (q (q (w 0x7dc30f4057802a 0xf4309862100ae 0x5430880250c46 0x841c3861c80af) (w 0x8607586070082 0x187c0d881270219 0x9431180570042 0xf430980150c22)) (q (w 0x3407383ff001a 0x5601d869c801b 0x88c37d859f0db5 0x9625687168043) (w 0xbb406b83450415 0x12dc25c8295046a 0x126423c859f033a 0x18540068493092e))))) (q (q (q (q (w 0x187a01ec00d0506 0xf601e80578002 0x1e8c1e1820906dd 0x16442ae84b911d2) (w 0xf40068493033a 0x15c006828308f2 0x184c05186228183 0x30401e800d0932)) (q (w 0x16440e5403d80ae 0x3424b861c80af 0x42c14a89ae8147 0x35e05086728183) (w 0x35a051c0c10145 0x88c21740c18182 0x30431e89670c8e 0x125c23c84fb00ae))) (q (q (w 0x28c01e40c1801a 0x6941fe83c48147 0x124c30f8615050a 0x28c01e81c3001a) (w 0x35e05086768147 0x28e30985ff0145 0x42c11187a70049 0x126405f865501b3)) (q (w 0x36405f40dd88f2 0xec206cc0dd0ca6 0x3206cc0d90216 0xa3c00640dd8df2) (w 0x37408583b101d7 0x194201ec03d0146 0xc42051c653092e 0xee405183b30142)))) (q (q (q (w 0xd3c30440a1801a 0x18542cf8235032a 0x28425c800d0926 0x15c06080d68143) (w 0x15e309803d0142 0xf4000801f06e9 0x15e01e80e700ae 0x15c06e40a181d6)) (q (w 0x28c06c80008147 0x39c02b800d0142 0x674006403d807a 0x7bc0de842e80af) (w 0x150c30a859f1056 0xa544db846f0a6a 0x3424980570972 0x64c0e040a1807a))) (q (q (w 0x79432b40a38392 0x3424980010042 0x28601e80a1031a 0x23a436181d305f9) (w 0x1842060c4b90b22 0x1a0206bc6230fb6 0x14ec4af857100d6 0x1ac1f6860e80d7)) (q (w 0x3e406080d70c22 0x124c14a89af08de 0x12e4050803d001a 0x47c099406b80ae) (w 0x1bc10e87270b1e 0x124c02b806b0216 0x402bc03d001a 0x1d5c288884c80d7)))))) (q (q (q (q (q (w 0x24c09c829900ea 0x2c01a802904c2 0x23f40d8818d0aa2 0xdfa01ac127036e) (w 0xeb41b68853058a 0xd41b180830532 0x124c03581d90aa2 0x15c0508263001a)) (q (w 0xd6075800d807a 0xf636b82510d9d 0x2006c00d01b9 0x3402bc3b10216) (w 0x139c214400d806a 0x1b7c35881970abe 0xb8401682d6806b 0x46c07d895a80d7))) (q (q (w 0x1bac12482a702d2 0x1f3c40387b5080e 0x1d622984cf081e 0x14dc3e1827110d9) (w 0x3430d40a18a8a 0xc6417f862281af 0x12bc4a4803509ce 0xc7430a827f034a)) (q (w 0x35c1f0800d070a 0x18741518074806b 0x168415d86230c42 0x88c148823080eb) (w 0xeac03a86110132 0xd405f86150b42 0x1a4201ac0d707c2 0x133c40386eb0712)))) (q (q (q (w 0x1674194833680eb 0x1a3c2ce835c81b3 0x3fa06ec5e70c22 0x2074133814b0022) (w 0x1b1c25882091122 0x188a008c3e111da 0x8f404d801100ea 0x187406e86210bce)) (q (w 0x4601a80d70a56 0x21d4150828d05ad 0xe2c1d584af0696 0x103c3ba86870aaa) (w 0x36430e83e1048a 0x1d606b803504c6 0x1d7c05680c90f3d 0x1b1c10f87010f2a))) (q (q (w 0x188c2ae85930a9a 0xf8401a82630c26 0x4603a801101ae 0x4404dc5bd0c41) (w 0x460ce803500ea 0xd619e834505e1 0x1ab203ac0ef113d 0xf8447381c705da)) (q (w 0x13ec25c84ab08b2 0xa6c1768816815b 0x12ac056864f0cda 0x102a056c3550972) (w 0x2b6056866d0182 0x3061f082d110ed 0x992056c355015a 0x35c311861505f2))))) (q (w 0x8f400686d1015a 0x15343d48588815b 0x23b42c984c50c26 0x2b431180c98aba) (w 0x2b606b80110466 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15503622231),(1,6980034645),(3,116560313417877),(6,14294982743),(7,712789),(8,1035953272915812439),(10,1196169),(11,1044953874766020741),(12,108313439338637),(13,70126147164368727669645445),(14,108312298430598),(15,14295670941),(16,132504104657077),(18,125909249728676),(24,13825794191),(26,16175022289),(28,8892375597402098376839),(30,8560329687830308896904),(33,140202632290487),(35,125907839983761),(38,4422080338314117699579800034803847),(43,127008962682967),(44,131406270963909),(45,1153061706232504503),(47,572008833883758630),(51,15504023685),(53,1044953874766004359),(55,125906699346101),(58,8302034753247350333585),(61,98966516178965),(62,454892702778236933),(63,99516339626118),(71,7822288782598394314898),(72,139653010940118),(73,1071984270166769830),(76,633897844076020303138228019381),(77,1080933736470208577),(79,1031441426616467592),(80,950365636932329633),(81,77380144830941917093691573),(85,117657878806665),(86,69521093508326761551093813),(87,9224371956933029240979),(93,127558718603437),(94,1153027619761160349),(95,131956832239721),(96,1153054011127767253),(100,9408870925615893037110),(107,15034130519),(109,70126220825214540153888823),(116,120411020501188),(126,118761551274131),(128,1153045212618481821),(135,1031427681043259565),(136,1044961022799421573),(141,2140065532221906542598),(150,74357461319995124302078087),(159,216057927548972),(175,71635791567149200395419796),(177,69822679752751),(179,69825296998447),(181,140752723869884),(185,105015844151468),(188,123709488226454),(194,4362461201),(196,16174596241),(198,140203907670199),(200,1153027619760644129),(206,15436906601),(207,140750441865376),(212,12953559092),(218,140203236491457),(230,9445746395516713418912),(231,454892702778163205),(243,105565935550637),(250,1107986125795221654),(255,279801652587471656091822325789),(257,1153054011127783612),(268,17114341557),(269,250081419315593285390900969476),(279,1148550408815698077),(284,77380661420846272550281435),(285,1044962120432017587),(289,38387564232378275183771710),(292,8523595835),(294,9445881516149179867293),(302,123708011634716),(303,42540468488705282472830974429813440668),(317,7121298999746992775313),(319,1153054010523525294),(322,8456241204),(327,16108011625),(338,9408924972660786102453),(341,1153054011261837488),(351,9445746397716005191887),(359,1062975419496824969),(369,810733704968315012),(370,140202833461405),(371,77380144817411868233998356),(372,224306412503116),(377,9445858991554845851805),(378,4686026999605779816518),(379,53332622811168),(381,8892357570358198829231),(382,14832804046),(385,9445858997602831007953),(390,131957302001805),(391,127008694296791),(395,33551012273072582468943916),(398,141303418191936),(399,1153047413453602973),(402,9076770979996205965462),(409,508960089374457885),(420,1085491219885859022),(427,53332421550148),(436,14905478154053499658272),(455,9408924972108948627509),(456,55313042229327946379411543),(461,999917878962077846),(464,15503589511),(465,1148538315932745878),(478,77380144830929270897868983),(484,1010190507928664476906487955534),(488,99515802632220),(489,4058752127208773836847),(495,1013428677710069965),(507,572010485097603104),(508,53332421550112),(509,1153054011597529264),(516,105015239254048),(529,106115154485421),(530,1144037465621381325),(531,999917878961954963),(534,314470925970268385675600969764),(535,1153054011127505084),(543,1126023616867565729),(550,9445746397715736682656),(563,572024230469156911),(578,468430992672219143),(579,9408911461862038323398),(583,103912372183072),(592,1080995317645164721),(601,34156176249234388490338350),(602,116004651442196),(612,9445723870369737457821),(627,9445818460806728515759),(636,633902075796053850299794063534),(643,9445818463007429730480),(647,1148553161084510389),(649,250091091644622525645818544165),(690,140204578291884),(705,140751247286460),(709,1153061708313116862),(711,16174760113),(724,436895898602283028),(726,218254266122244),(729,224851335888900),(730,12147990675),(735,1085493419378966692),(737,572019281996005441),(739,217707194990636),(744,382841706145816605),(747,1085497815277732023),(748,3252551),(751,222657145061452),(752,217709342736460),(759,633900866833304703330535571616),(760,140203102052543),(763,77380661420849021195108545),(764,1153061709118283964),(765,123709353525382),(768,8560329705973257527462),(770,1153061708849864894),(791,855787295844262042),(828,141295700803648),(829,35738154885149),(833,6383316631413488566420),(834,140200686117036),(835,69825297276990),(836,1148536666665402575),(837,574473094822490829554969542788),(840,572017629976780822),(843,34088551882774),(844,47832917008437),(849,972894631594459269),(850,972894631594729605),(851,140203236270269),(856,140202498072757),(857,1148550411701772481),(859,124251659747382),(860,9076843046387410722982),(861,1040450275608510614),(865,140754603049148),(868,135802303979668),(869,12953534641),(870,30240126828564),(873,3320765255823988736044),(874,118209782366343),(876,117110606307475),(877,1153054008711561404),(878,118210855846020),(879,1153058958325850293),(880,1013430876867567764),(881,1148518522240204950),(882,1107989974219931795),(885,572019281996005438),(887,1842034374364053553),(888,70126110225840184721735812),(889,1153054010523623612),(890,1153054009516851357),(891,15301746793),(892,16107995241),(894,100617461932180),(895,104465886994582),(896,140200551833772),(897,69825297342526),(898,8191327264456335212694),(899,123709756727450),(900,9445746397715736690893),(901,46733808001044),(906,132504104517768),(908,45633759518740),(912,1153061708850118878),(913,132506520920240),(915,12685058222),(916,32989040255012),(917,1130533264211607716),(918,125906363785364),(920,127558718603469),(921,1108009767241474195),(922,34088551882790),(923,12685000861),(924,137997232881726),(926,9445818459156521648305),(928,1108009767845642418),(930,1153058958258700445),(931,9445818464106941382829),(935,103366375415972),(936,77380144848956864553672879),(938,129757070459037),(940,69825297104947),(941,436900846605959197),(945,1153061708850118846),(947,1108016912255041711),(948,8449599696438547423365),(953,972895731307806868),(955,9445818464106941358256),(956,572024230469492830),(957,14362534021),(958,74357239914028594649227462),(959,130857387729111),(960,972895730301067411),(961,9408965501208202059959),(963,66497856833789775383339156),(966,7084410015749225414812),(967,1153045214162165920),(968,77380144799408473029337248),(969,85768417058849),(972,8744747577974843482260),(973,103366241173637),(974,1148524020133937318),(977,1153058959735431356),(978,9076843046387410083975),(979,124807187701924),(982,8302021240249378193558),(983,9408852906269715513494),(984,9076770979996407218326),(985,9445881505702946971827),(987,8560329700476370092167),(988,123709488275589),(989,56631627399206),(990,1148550411634352305),(992,1013428677710069908),(993,12953559214),(994,9445881518900173586611),(995,77380661402831873436532908),(1000,32989040254996),(1002,69823350931488),(1004,1085491219751551112),(1005,69823350874141),(1007,508942496181780497),(1010,77380144799411771899838671),(1011,77077876464532415068152018),(1012,3136320334185749331972),(1013,1080994217999302821),(1014,1080994217999442085),(1015,1085495068646285488),(1016,69825498669118),(1017,1837530776884428881),(1018,9261373529272213880982),(1019,72846340934459736895045808),(1021,77380661375804228358561998),(1024,69826371133495),(1026,14430150861),(1028,1148553161084879070),(1029,7637744768020833730696),(1030,508960089911697440),(1032,120960709206164),(1033,9408965508355497582782),(1034,3837386691975785865248),(1035,140203571814588),(1037,77380661380308928101482672),(1039,106115154485412),(1040,9445881489759759950000),(1042,3837377684775725842509),(1044,127008023158934),(1045,106115691372716),(1046,999917878962077719),(1047,972895727079120967),(1048,1468220762757849127),(1049,69826370871355),(1052,140203907580092),(1053,179776191578188),(1056,972895731106373767),(1057,1040450275138650308),(1060,9408947495606255362220),(1063,8560329700476840444040),(1066,1153061708514369741),(1067,132504104681649),(1068,1148553160883445982),(1069,119861197504711),(1071,118211795656837),(1073,7969952822025031950483),(1074,633902378359595187678180262094),(1076,463901001544548359),(1077,53331683303456),(1079,119859250946199),(1080,436900846606229533),(1083,1126032413363544284),(1084,1013428677709955220),(1086,77380144830940816776732848),(1088,382841706011574301),(1091,125908847091925),(1092,70125003331081981381017632),(1093,1031448024491663570),(1094,1153051262080164028),(1095,9445818463007429894320),(1097,990910679573217413),(1099,62128917299217),(1101,9445818456959444811991),(1102,990910679572783237),(1104,1148545463832297679),(1105,9445881521099398504670),(1106,1013430876867518624),(1107,1071984270166999255),(1109,382838957232504861),(1111,1031443076219551892),(1114,9076798002144061571207),(1115,1080994217999245484),(1116,53330676473904),(1117,1085495068914892964),(1118,8892375597402702774408),(1119,1130525566757953671),(1120,9445858986603217920155),(1123,990910679572709523),(1124,77380144857966262831538351),(1128,1071984270166909094),(1130,9445881516150992003248),(1132,1085493418707820751),(1134,8228220748206714683528),(1136,53330676531260),(1137,9076798003793396162710),(1138,1148541614467588279),(1141,123709488275652),(1142,140203572076757),(1144,98410317651988),(1145,71637415128356456358346950),(1146,1144046262788145329),(1150,1040435979809603750),(1152,7969930297429825069189),(1157,15101280465),(1158,1153058958325833902),(1159,8117540287063663362181),(1160,1153051262214217885),(1163,1153054011731804365),(1166,1107991623487602863),(1168,125908511531156),(1169,140203907670206),(1170,9223881000793783410705),(1172,1108013067185963143),(1178,132504910045341),(1180,140752186679453),(1181,9224480048822248685746),(1187,15101305038),(1188,9445818456959444811989),(1189,1148547662117085341),(1190,4169432590551519699012),(1191,117110136283270),(1196,999917878961578119),(1202,3763342978061292322820),(1206,69825498456124),(1209,138000991617174),(1210,572019281996062758),(1211,14832746653),(1215,1842007985816510510),(1216,135802303979684),(1217,69823350931504),(1219,69826371108929),(1220,508942496182009901),(1223,554003234286264358),(1224,4685981958661636603942),(1225,436895897461628957),(1227,14647097629632178044934),(1229,1148553160011006142),(1232,9076667379610442629270),(1234,1783486479226732583),(1237,53332622876701)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696908,get4 s2696908 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696908 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a6406487010c25 0x2b431188ed098e 0x302056c01101ae 0x93c05640c9863a) (w 0x184c207839081b3 0x32405680d90c42 0x366006801101ae 0x364310840f0dd5)) (q (w 0x4400680d70192 0x167406040c9815a 0x32406b809b0183 0x186a04dc0ad0022) (w 0x92056c28f0182 0x1844085888b0a82 0x2b404d80d707c2 0x3630f8011001a))) (q (q (w 0x129c49440018002 0x76a008c5410a6e 0x1c9a012c5710fd6 0x9601285fb025a) (w 0x9204dc3070ae1 0x15142a083610522 0x1f0443c85370a7a 0x28a012c3ab07c2)) (q (w 0x28e253859d0696 0x1f9c19d88f50741 0xec008809305be 0x22c00582b70252) (w 0xeac05180250106 0x35c1f0800d094e 0x600680570002 0x10b2006c23311f9)))) (q (q (q (w 0x84c4b640118e06 0x10641d48398804b 0x154c3c1853d00af 0x28e38c83708117) (w 0x10ca056c3211201 0x164c3fd40c18806 0x81406180b08193 0xc0a032c56f00ca)) (q (w 0xf5c2af834b1116 0x3c30c40c386c2 0x3e40e8861081af 0x15bc18184730412) (w 0x1ec29a82c10592 0x19436f839d0736 0xd341a5844901ea 0xd9438388c1088a))) (q (q (w 0xf5c224855f01ae 0x194061861680cb 0xea4032c3d7088a 0x44a061c5a10826) (w 0x36609c813108d6 0x604278887705f5 0x1dec06c803b009e 0x9e43e1811f0dfe)) (q (w 0x15bc2b5822704e2 0x1b7c177854d0aa2 0x30c2d0855f07ae 0x2ac06c404f81e6) (w 0x1bfc0f7877b037e 0x9c413c87c3023e 0x1b7c2b7856b044e 0x30c2d0855f07ae))))) (q (q (q (q (w 0x16840cf404f809e 0x1b2c13e404f809e 0x30e00086168157 0x1f0206cc2ad0731) (w 0xd7c1d287b9011a 0x3ae20b82be81bb 0xf840cf80a11115 0x20ac05540a18b42)) (q (w 0x22342b784c70ac2 0x2861f085a10142 0x262055c0c30c31 0x168411180210b06) (w 0x9c42c182f08133 0x29421381f1082e 0x4040cf80dd037e 0x154c1d288eb0132))) (q (q (w 0x13c2d080a10156 0x47c47881ee8133 0x28610482710f86 0x108c04780a51341) (w 0x26430b408f836e 0x23e2a9808e8133 0x7c403482510169 0x154c0df8367014a)) (q (w 0x9c437f87c2816b 0x1b2c13c862e8187 0xfc09840dd84e6 0x263c2bc40ef820a) (w 0x187c14780f3899e 0x20ac0778115024e 0x3fe310827d0466 0x10fc2b784410e09)))) (q (q (q (w 0x1b5409280c30a7e 0x30e2d0819f014e 0x147a07fc0ff0c45 0x110c178839b064e) (w 0x15cc1f284390882 0x2d405980dd0bae 0x2641b5808f000e 0x67c027825d0172)) (q (w 0x3bc0f580ff0b42 0x374472827d1056 0x2c2d0819f0166 0x23c00380b50186) (w 0x97405c809906d6 0x1ec2a980a1009e 0x23c2d0819f0c22 0x97405c809906d6))) (q (q (w 0x13e04c800f0c32 0x23e20b83a901b1 0x113204cc0170015 0x2162050c3a9082e) (w 0x104c03240b38a96 0x30e1278696816b 0x1f4202bc54b00ad 0xf8430b861100f6)) (q (w 0x824027861307ce 0xa7c234856d0446 0x22fc4ac82d905be 0xbc4075841707c2) (w 0x2d442d800b1216 0x4c206cc5a10752 0x89c11182790226 0xcc16c85830526)))))) (q (q (q (q (q (w 0x16843c783430052 0x1fd206ec2b50752 0x3fe2b580ef8a66 0x3fc183803b05b1) (w 0xd0c1d485a107ca 0x36400580dd056a 0x36400280a881b3 0x13a415c848681bb)) (q (w 0x29c052800a81ff 0x152c20c899a814f 0x15c42ae85a48203 0x22437041058ae6) (w 0x6fc05280688113 0x432c406986ce 0x1074178410d801e 0x2ca08ec41f0227))) (q (q (w 0x8fc34840b38832 0x15742c887a2824b 0x1c603889968257 0xaa2096c35906e1) (w 0x20c4240413d9076 0xf8c04441458906 0x17842ec81448113 0x11d40aa87868293)) (q (w 0x105c45a414b8f32 0x59620988b482ab 0x26a032c59300c9 0x1df204dc53b060a) (w 0x2da0b4c54f0572 0xd8c43140b78776 0x660ab80188303 0xdcc1b8828705cd)))) (q (q (q (w 0x65620988e28317 0x6be1b1808306f9 0x141a0d8c5971035 0xc841a841bd8986) (w 0x1460bf80508383 0x52640688150291 0x5fe2c384a104f9 0x1cf20e2c34510f9)) (q (w 0x151a0e3c1970f86 0x174030839d077e 0x146195805080c3 0x21a20e4c4cf0485) (w 0x10144c341cb890a 0x71e2cf81c683a3 0x5120e9c8d905f9 0x17c43024145899a))) (q (q (w 0x152c2fb41d98a96 0x16540ec41e58b2a 0x19e033800a83db 0x12320f8c2a10901) (w 0xacc22a849f02f6 0x7de27884f70a9e 0x322013c0270235 0xfdc0a440c98832)) (q (w 0x52617584248237 0x216a103c54b1011 0x107c103420b8fde 0x56c025420789c6) (w 0x56e2a588488097 0x154c0df80a503e5 0x8762cf827e83e7 0x27e01d82b1013d))))) (q (q (q (q (w 0x761bd801d0781 0x215210fc56310c9 0x5f439042278b22 0x8c62ae8589121a) (w 0x8d614b80a71051 0x546100815102e5 0xe643d783670151 0x1d020b9c54b0832)) (q (w 0x88c087420186ca 0x35c30b410f9056 0x91e071860c8487 0x19202dc59500b5) (w 0xeac1ef4065882a 0x3ae1d480ea84bb 0x7120b2c36502c9 0xfbc26441c58952))) (q (q (w 0x9962cf842e84c3 0xef2133c4a90549 0xd2c0d8426b8b3e 0x165c2b1823884e3) (w 0x9e638087c68473 0x38e11980e304d9 0x6c213cc54d04f1 0x5c4244427f8f7a)) (q (w 0x5c62a4853b0aca 0xa0e325800f0c99 0x7ee0fe81fb03c5 0x153c22a849f0d71) (w 0xa3604088c683fb 0x198400780010cb5 0x3ae07582f08523 0xf214cc2b105bd)))) (q (q (q (w 0xac097403d824e 0x87e177821e8057 0xbdc21a814d062d 0x7440b387f10492) (w 0x914073826d0faa 0x71e0e3872282cf 0x7461a584a304fd 0x5560b2815505e1)) (q (w 0x7642a585f102fd 0x167438441658aba 0xa6e17a877884ff 0x87a14ec00f0cc5) (w 0x21c351421f883a 0xa8604a80c2810f 0xa8e2a5841d11c5 0x1d6a152c315086d))) (q (q (w 0x1fb40ee42a787e6 0x88e11188170d62 0xac615684170659 0x18a20d0c1a10379) (w 0x216a15bc62b001e 0xea40528781032a 0x8430842b98aa6 0x244407b40218c42)) (q (w 0xf409382cb0c02 0x67c13584f9069e 0x20ac42b84c1095e 0x944310859f009e) (w 0x1b6c12a87c304aa 0x197201ec6210b3e 0x65c13e410d821a 0x47c0c480f6832f))))))) (q (q (q (q (q (q (w 0xf411487c3033e 0x3de310859f009e 0x1a0c238815d02bd 0x2de05b80d082bb) (w 0xb74049805905bd 0x57e3d287b680b3 0x5a0c4c1d70c21 0xcc02c40179216)) (q (w 0x107c39040598052 0x242c14c419f89d2 0x741be41d785e2 0x1842135c55f07b2) (w 0x1e6c30842218442 0x59e20281668533 0x1842138c4a304e1 0x23242c340898112))) (q (q (w 0x6ec30842bb89ca 0x40e08186108377 0x18420eac1d50c21 0x77430841db83b6) (w 0x2360e1808c83bb 0x1842042c0850c21 0x42430840838106 0x6de0db86108213)) (q (w 0x18420dcc1b90c21 0x8b4308410b8216 0x8ae1158610845b 0x184215fc6fd0c21) (w 0x1c9c30842c18e9e 0x7d60fa86108587 0x1842162c7a70c21 0x1a9430842c9903e)))) (q (q (q (w 0xb4635886108597 0x184216bc50f0c21 0x217c30842e78dbe 0xbbe396861085db) (w 0x184217ac6c90c21 0x253c30842f79272 0x1e0e1800685f3 0x184210cc2190c21)) (q (w 0x1ecc30842fb9302 0x1ee0e1807a85ff 0x1842181c3d10c21 0x7c308406f80de) (w 0xc162da8610803f 0x97a088c1110c21 0x99c308425f8386 0xc460e1878c84cf))) (q (q (w 0x18420e1c1c305c5 0x60430841af835e 0xb8e36c86108303 0x1842087c10f0c21) (w 0x88c308407f80fe 0xa2c38581ce8447 0xc560d688aa8627 0x126c00888250a25)) (q (w 0x134c2bd85250d0e 0xbc218bc57d09aa 0x97c16143198eee 0xa7c23481d90d86) (w 0x144ac81d705b2 0xbac05a841902e6 0xb9406483270676 0x5f42c9854b0752))))) (q (q (q (q (w 0x13d2080c1010166 0xea442741738ece 0xd7c1d3868882fb 0x7661af825c83af) (w 0xea4449425f8572 0xd7c420800b06be 0x9aa12fc25f0752 0x104c1af83a902aa)) (q (w 0x117c20884b285cb 0x14b40d9875908ce 0x2fc33a81e30a52 0x2543ec824f0cde) (w 0x744ac82b50736 0xdec1be8677050e 0x191417285330a96 0xea41d7830f0826))) (q (q (w 0x6ce12f888706be 0x133409280d90ca5 0x174005802f0562 0x254487864506fa) (w 0xcec0b482ad0cee 0xd7c1d481d702f2 0x6cc17841d784be 0x6ce1af825d03ae)) (q (w 0x70c0bc801d05e1 0xd7c1d485331126 0x640ea401d83b2 0xbc28c80550096) (w 0x256429c839b0072 0xd2c1d48155056a 0x65442d839e8033 0xe61d481550152)))) (q (q (q (w 0xea40bc87ad05e1 0x6407a404b856a 0xd2c4a484470b46 0xd7c1bd889303b2) (w 0x22dc2b840198752 0x2c60588143040a 0x5d402680d901e9 0x229415884f30282)) (q (w 0x2c41e082f11216 0xe5c014802f0032 0xdec046800b0096 0xe4299854b1126) (w 0x97c443835f0752 0x660ec81b308f2 0xbc4209801d11c5 0x240d7805d02f2))) (q (q (w 0x6600c81d90752 0x25430980c30c45 0x152c0ec804b003b 0x2c12f80190112) (w 0x6404083a9113a 0xd7c00c80810072 0xea41be81d904be 0x6941fd401986be)) (q (w 0xf8400c402f8b46 0xf5c1f2885a8033 0x5e41b380dc8073 0x1612025c3a902d2) (w 0x1362a58563083a 0x17616782d50731 0x352044c1f70efd 0x2c60a18225016e)))))) (q (q (q (q (q (w 0xa4c25d84a908dd 0x6942cc8820816f 0x12b408584768187 0x3762cc819681b3) (w 0xd6254803505c1 0x5063b181510a39 0x50e0b6816f0e69 0x1f0c27287c51239)) (q (w 0x30e12b854d0186 0x55600081d30c31 0x15041b1801b0119 0xa540aa837b0706) (w 0x22f4178401b8952 0x2c05b81558076 0x1da4146854106c2 0x6c254829506f6))) (q (q (w 0x2c19e809e816f 0x2a04fc36305e2 0x55404f88af0102 0x6c05b83eb07b6) (w 0xd2040c2950952 0x2dc1ed8081007e 0xb2a00dc2950036 0x4e201ac1110a82)) (q (w 0xb401b80d90a2e 0x60401a800b00d6 0xb614a84a90036 0xb401bc03b05b9) (w 0x6c0c080350016 0x186200dc2950952 0x6e00d83a70002 0xb62b387510585)))) (q (q (q (w 0x248417680830015 0xee2028248806b 0x111202ac18300a9 0x14bc0c5406b9216) (w 0x1a5a040c0771102 0x1cda011c7350046 0xd1425f86f50576 0x27e267811a8107)) (q (w 0x1aa05bc0790625 0xea420c859300ca 0x1ae1f286f280cb 0x4041f284e905e1) (w 0x2ce00c80650166 0xbc2055c0d70155 0x2cc1a5820704fe 0x16841d48419016a))) (q (q (w 0x2ce0ef86230156 0x73206cc0010485 0x2861d480b50142 0x11140f180391059) (w 0x1bac2bc83f30a52 0x242c12784cf0752 0xea405a80b30c42 0x23ca01cc5a10156)) (q (w 0x12bc01781a50416 0x16841d480b50032 0x2ac01c81c70696 0x82418a81a8805f) (w 0xc1c42140398ae6 0xbc41a183e50072 0xbc30f82b30096 0x2d405080f10c1e))))) (q (q (q (q (w 0x2ac00c83a90c2e 0x362017c5a103be 0x248430c4039870a 0xb4c1cf404b8002) (w 0xc24437885b08e2 0x52c06a80d302ae 0x15c413b853b0a7a 0x28626387550ae6)) (q (w 0x31c055c10702c1 0x181c07284308167 0x9dc05980d1008a 0x13c30d840504ea) (w 0xf0c26382570c46 0x1f0c12185530142 0x2ce128882b04aa 0x1cac05382d30649))) (q (q (w 0x3340ab804902ba 0x2aa024c53d0aa6 0x1a402480b104e6 0x90c2a980a112ee) (w 0x2cc2b6891104a2 0x9543e1882b098e 0x12406280bc8093 0x1f0c12880a10166)) (q (w 0x90c2a9882b04aa 0x1244d5860e8093 0x13c30d84050c2e 0x181a024c2570c46) (w 0x12c024406981ca 0x15c406780aa8093 0x1f0c11982750e72 0x13c30d840504aa)))) (q (q (q (w 0x20ac26382570c46 0x644218404b8092 0xc7c1e1804f0c36 0x186c20282550096) (w 0x12e12b8623009e 0xc941cc80ad0385 0x221c07482fd10b6 0xd7c1d38805052a)) (q (w 0x1c00086190aa6 0x1e08780490096 0xa5c16c80130ee5 0xc941cc80a70642) (w 0xf6417e83a710b6 0x18641af855307d2 0x4544ba40498002 0x2c11a81f30c3e))) (q (q (w 0xe9c420837b1126 0x430c804906be 0xc5c07c82c88093 0x1be401d87f10022) (w 0x186c30e84050c42 0x13ec01e4011809e 0x4630b86230022 0x1874311804901ed)) (q (w 0x8cc3e180070022 0x1d2003c25504ae 0xacc02b40118752 0x12616b8222807b) (w 0x6a4168830b102d 0x15e2a181888097 0xe540a481c105b1 0x286081868480eb)))))))) (q (q (q (q (q (q (q (w 0x76a055c3010a35 0x10243bb4085810a 0x9ac42d40ad8b0e 0x2c615a835f100a) (w 0x183a059c4bf05e1 0x39c30d40bd81be 0x31e0738246818b 0x186415f86d50605)) (q (w 0x2e605c81b70072 0xb02066c1b70da9 0x2e405e40cf8206 0x1ae2ce806a8173) (w 0x184a05ec55d0bf1 0x1fcc43540d1847a 0x39c108897f0da6 0x3562a5821e81a7))) (q (q (w 0x37206cc549033d 0x6c13340dd84b2 0x3c62ae81e481d3 0x182087c0190fed) (w 0x1e40e7406180c6 0x1e62c8814080c7 0x242016c5690059 0x50c1e9407580ea)) (q (w 0x157c11487448123 0x30619880c08237 0x1e720a0c5910499 0x7c41cd4143824e) (w 0x15e404a83f30a4a 0x133c12786970dd6 0x52e10889888293 0x2620aac04f0c25)))) (q (q (q (w 0x11540fb832302be 0xacc2a7877f093e 0x55e18085728133 0x31a0aec8930385) (w 0x20bc0e440c7834e 0x1e40ab415f8dd6 0x107417884bf0a36 0x15742a488a309ba)) (q (w 0xc0415d415781b2 0x12fc05e856b0586 0x12940ab41698aba 0x10741ee823082af) (w 0x20c178416f8a96 0x1574316808382de 0x5be086854b040e 0x89c17e81130461))) (q (q (w 0x15aa089c54b040e 0x28c1e182010166 0x84c44080770356 0x81c2ae845702de) (w 0x55c08986590a96 0x1cda059c64f021a 0x12ac03c862d09ca 0x2cc25c812b0102)) (q (w 0x44c32c854b0c9e 0x1e42b94081821a 0x129402682f1097e 0x1e6103854b09ba) (w 0x2ce15182c70745 0x96c252858f0631 0x2aa086c92309ba 0x12fc1888573094a))))) (q (q (q (q (w 0x2ac1f780788157 0x248c103810d03ce 0x152c0b484dd009a 0x16b404885c680f3) (w 0x3ec051812d041e 0x114c0d686cd00c6 0x12f4345406380ee 0x10741d1815b0052)) (q (w 0x2400286dd05e2 0x1f92004c50d0a16 0x251c1184029882e 0x1de20c854b01b2) (w 0x42c01682031175 0x1d1c0b8402d8956 0xbc2048c4dd0362 0x14fc0b940a38f22))) (q (q (w 0x22c3c1858b0566 0x2ae2a5841904ae 0x564004812f0265 0x74420c815b0342) (w 0x148427288d5111e 0x26257834b034a 0x41c022819b02c1 0x33e11580ce821b)) (q (w 0x202089c6ef05d1 0x8a40bf40818b22 0x95c2ca855d00b6 0x1644103808280b7) (w 0x21aa041c54b0aba 0x44c137412b8662 0xda4120823701a6 0xfe4406812b0bbe)))) (q (q (q (w 0x185406280d38c42 0x130413c40c58c36 0x25dc1788573083a 0x5041178591040e) (w 0x18544c9860f0c26 0x34a040c0c50102 0x20c30740d381ce 0x186c30a80d30ba2)) (q (w 0x1ec25a40818102 0x1941f3808f0786 0x251a032c54b0192 0x10642cb889b040e) (w 0x19630b808100ca 0x20614e84990521 0x35a041c0030c31 0x131c086406580ca))) (q (q (w 0x19603286168193 0x204a068c0d104d1 0x51c0bb817b023a 0x42c09a80470192) (w 0x11e020855d095a 0x7bc14c811f0585 0x33c3718701014e 0x184c064c54b036e)) (q (w 0x802086c06501a7 0x115c178841d05fe 0x81c2c880e902d2 0x13fc22f41138a96) (w 0xaa4229828b0902 0x25c04e861d0b66 0x17640fc81fb008e 0xba42f086d30c1e)))))) (q (q (q (q (q (w 0x61c406820903fe 0x4ac3038183029a 0x22e407380d107f2 0x157449281df0006) (w 0x187c30d810d00ca 0x11c0898620808f 0x15d4142404780ca 0x39e144894c81a3)) (q (w 0x20c032804701a1 0x3260648100808f 0x186402380650226 0x11e14780038006) (w 0x197a068c0650226 0x3c14880e9092e 0x3440018065008e 0x54409840038c2e))) (q (q (w 0xfcc078404783d6 0x189c32080e10eb6 0x7b406a82f280cb 0x34600185950aba) (w 0x824074c59502c9 0x1ec00180650fa2 0x17640a2406581a2 0xfe41f985e10e42)) (q (w 0x34607288970256 0x98417880411015 0x1a141298259008a 0x16540d180ed0502) (w 0x39c06840458452 0x11430e860708a6 0xe14310859501aa 0x186c30f80bf0a96)))) (q (q (q (w 0x114c0e58062808b 0x6b4307861d079a 0x186c30f80bf00c7 0xc0328613008a) (w 0x1140408083008b 0x1140808242808b 0x1960d1827a808b 0xa9a02dc54d00b5)) (q (w 0x183c2ca80430322 0x114001805b0c36 0x22c15680aa8087 0x11400180430b36) (w 0x1982022c0830087 0x11402dc499001e 0x3a2021c0430c42 0x11600180430352))) (q (q (w 0x3542f780cb07e1 0x12c16881a90092 0x1142a585950aba 0x10c06480030086) (w 0x10c02d80828087 0x11da021c6170c42 0x41c25e813b00ba 0xbc420e836502b6)) (q (w 0x12bc0d288d5038a 0xe8a022c54b0b32 0xbc409c82a3059a 0x1a5c0de8115012a) (w 0x9f411986850e6a 0x12bc0d288d50452 0x67403140498b32 0x114024861b0c3e))))) (q (q (q (q (w 0x35c00180430c26 0x4ec0158132808b 0xae0d284af01ba 0x11402185990185) (w 0x13c00440458006 0x10c2cc80450486 0xaa004c6170006 0x16640d2827d0142)) (q (w 0x240d484fb0042 0x142001c0030086 0xc4244848d057a 0x862c980768013) (w 0x51c1b2873300cd 0x129c39880bb05e2 0x7f4091812908aa 0xd9c02c800a8057))) (q (q (w 0xacc01e87af002e 0x129c30c83a9061e 0x5e062800f0006 0xbc43bb80c70159) (w 0x15741038591009a 0xf602682f08063 0x15d433c820700f2 0xc2021c4dd09f6)) (q (w 0x5c26e84a50a92 0xc00b80430006 0x20e410488e08063 0xabc15b82f107ba) (w 0x63431f838f0ba2 0x164449189170466 0x129426e800f0cba 0xa0c01880170006)))) (q (q (q (w 0x3fc1a440318062 0x1064451853b0122 0x182a021c2390b2e 0x60c0d3858701c6) (w 0x15241a582710122 0x10c007859709ba 0xc00b84a50062 0x129401880430506)) (q (w 0xfc2007c003002e 0x6d405e841d12ee 0x165406c86a701e2 0x184c11d8142802f) (w 0xc00784a70566 0xc00b800e8063 0xa040768606802f 0x78419a81830466))) (q (q (w 0x133408a85030a0a 0x5ac25888a7091a 0xacc2a489771296 0x165406c81ad0c42) (w 0x1b4c12580228087 0x83c06083f90fd2 0x1f42d48333029e 0x1f4430e83cd01c2)) (q (w 0x10c03d860f0d9a 0x1be40d686210d4e 0x3c2538031002e 0x5e06b861b0006) (w 0xc00b84a50d65 0x84121400f801e 0x3e001800f002f 0x152422a88a10055))))))) (q (q (q (q (q (q (w 0xcbc02a4021894e 0xc3428185050012 0x13344bb81050962 0x129c2a488a71142) (w 0x260108041045a 0xf2015c00f01a5 0x1374103859102d2 0x40c09481348063)) (q (w 0x2bc26581530152 0xbc4082841d0166 0x129c19f834712ee 0xf6020822d0aba) (w 0x118c14f80f90109 0xf416d82870136 0x104004854308a2 0xacc253802b03be))) (q (q (w 0x3c11680030042 0x1574492861d0c0e 0x2222004c0030042 0x183c30383cd0082) (w 0xa940ff403d850e 0x183c40683cd10e2 0x243c9803d06ae 0x157449282b3094e)) (q (w 0x8437b802b0006 0x15d414286210006 0xc2004c61b001e 0xc004800f0a92) (w 0x3c10c400981ae 0x185c00180170012 0x47405883988007 0xe9c1af854b100a)))) (q (q (q (w 0x1b9400540098006 0x194034400f814e 0x5e30a8613000e 0x182010c0970b59) (w 0x201444382f108ae 0xd7c0e1808d064a 0xc60ae837c8057 0xdec44982350055)) (q (w 0x154c1af83a71022 0x1fbc42d810e8057 0xf61d4859d016a 0xbc2010c09d0041) (w 0x6c30e4043867e 0x11601781548037 0x2682024c0fd0015 0x12e2a980a5037e))) (q (q (w 0x10a026c4a711a1 0x21040244043868e 0x1261af83a7010e 0x2431189830c29) (w 0xa403582f0809f 0x167405a83e70e6e 0x183c109804e8053 0x18540c181930052)) (q (w 0x12bc02283a9007a 0x244b686228053 0x186431080290c36 0xaac17e8030807b) (w 0xc61af83a71052 0x464394803b0435 0x17c039806d022e 0x6c018861f0fa2))))) (q (q (q (q (w 0x101430789ab0c2e 0x6e0048623049e 0x46c10e84e705e1 0x13e49a859f07da) (w 0x200403880fb1349 0x8c3e887290076 0x1874027861700be 0x93c00d822904ca)) (q (w 0x3dc2cf8613080a 0x188c01e8615034a 0xa430d84af0012 0x171a00dc6190c42) (w 0x45c34b807d0042 0x185c018861f00be 0x6b4202824f1356 0x167c13286130c3a))) (q (q (w 0x85c30a81a501ee 0x188c307820f0426 0x1884014861b0012 0x8600d82090c32) (w 0x24018c1670c45 0xf2201dc0290c36 0x25942d9849709ae 0x1a1c3f8809702da)) (q (w 0x8c34b80b71002 0x187430b824f00be 0x3dc132804f0c26 0x101401d8615034a) (w 0x186c00d82090042 0x188c31084af0052 0x185200dc6190012 0x2431180450fb6)))) (q (q (q (w 0x1d2010c6190c1e 0xc9416c83990086 0xbf401f829710b6 0xac420800f07b2) (w 0x6c27d8553000e 0xd7c1d380250c2a 0x10144d58617100a 0x2431180210c36)) (q (w 0x184a003c6190c1e 0x2400e400f8542 0x187c1478148803b 0x1c309801d1052) (w 0x13ec4d58617074e 0x186c202860f0036 0x186400486230042 0x1e0400786ba800f))) (q (q (w 0x242c0be801506ce 0x188c253830f0566 0x3e30c83a90012 0x9c00881850c0d) (w 0x170c0e480f307e6 0x185412288330296 0x133c0a4804507ce 0xea4007861f051e)) (q (w 0x13ec30c80090c46 0x15f2007c0070036 0x150c04984cd001a 0x101430986b7024e) (w 0x24311800f0c36 0x186415984a708f2 0x17c08a80da801b 0x129c159800d049e)))))) (q (q (q (q (q (w 0x188c007861b080a 0x27a006c6190012 0xa6c00b861708fa 0x184c4c882290092) (w 0x1bac122824f0c2a 0x1014006861f051e 0x24311800f0c36 0x1c00d84fb0c32)) (q (w 0xd9c04740078072 0xea42a780890132 0x12b415a8036801b 0x1c14a8035074e) (w 0x49404a815e801f 0x1862008c4cf047e 0x16fa007c001001e 0xc200bc0070216))) (q (q (w 0x4da00dc00f0006 0x5400581470242 0x6ec0dc80bb0222 0x12b40d481d5058a) (w 0x6c30a80070216 0x251c1a0802c8037 0x6c30d859d002e 0x1c0ee4017800e)) (q (w 0x8600381b6803b 0x8b2011c0070351 0x1c1614025800e 0xa600381f4804f) (w 0xa62015c0070591 0x1c173402d800e 0xd600382ec8063 0xbda01bc00705e9)))) (q (q (q (w 0x1c17d403b800e 0xfe0038302807b 0x7a021c0070609 0x1c171401f800e) (w 0x13e00382f88093 0x1fa028c0070441 0x1c0854055800e 0x15e003805680b3)) (q (w 0x2e202dc0070211 0x1c081405d800e 0x186003806e80bf 0x33a031c00705dd) (w 0x1c0664065800e 0x5e00b8620800f 0x4200dc01b0c35 0x18541d4861f051e))) (q (q (w 0x6c017801709f6 0x15d400b84fb001a 0x1264008400d8036 0x6e0078242802f) (w 0xc311400d801a 0x36006800f0007 0x3e11e80df04d9 0x11a006c00d0c25)) (q (w 0xa40f780a70026 0x9c2a98021023e 0x34030806300b2 0x59c30a400d8036) (w 0x167c26540138c36 0x3401180310ae2 0xde446e82fc8037 0xdc01e805f0036))))) (q (q (q (q (w 0x543d8839b01de 0xd401180490dba 0x66402f8130804f 0xf0c39c801a8053) (w 0xcc2188029080a 0x201400a800b004e 0x8c0248035074e 0x384309824f080a)) (q (w 0x7200dc01f0c1e 0x13c00ec00b00b6 0x1c00d401f8092 0x6e30b8023003e) (w 0x4a00ec0550039 0x12c005401b8036 0x7e003805f00b6 0x187a00dc01b0c35))) (q (q (w 0x1c5431084cf009a 0x4f43dd4023899a 0xfc02b402789ae 0x187c09484a7114e) (w 0x4540f4809d004e 0x133429288250046 0x1fc42bd87590d0e 0x93c202861d1002)) (q (w 0x8e006860f00a2 0x24d4155803b05e1 0x1be40ce81a50b3e 0x183c02180150046) (w 0x6c20289ab001a 0x7c015401b8026 0x186c009801b0c26 0x3aa009c0390c32)))) (q (q (q (w 0xf9c012803b0dea 0x2d4051401b8b3a 0x14c07a83a90b3a 0x1ac09f85cd031e) (w 0x58c1048215041a 0x183c131800f0cf6 0x186400986210036 0xb415c800a801f)) (q (w 0x4c247802100d6 0x1884309800700ba 0x1852007c619001e 0x3c00dc013008a) (w 0x25cc093893a801f 0x2c1b380a503e6 0x154c0038065005a 0x174247800d0042))) (q (q (w 0x2e01c800e800f 0x3e00980190c31 0x1bc400884a70c3d 0x1415a83a90936) (w 0x5430c861d0c26 0x940058013003a 0x183c007800d0086 0x197c1d48016800b)) (q (w 0x36006800b0026 0x2c24a80110c31 0x461d48618801f 0x4c008800f0019) (w 0x242c02082de801b 0xacc18784a70c0e 0x2c30c861f0fbe 0x2e0098011048a))))))))) (q (w 0x37c005800d0c25 0x1c30c4005800a 0x1601c801b000a 0x2430c40078c46) (w 0x140018001000e 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h15 h20 h28 h44 h58 h59 h60 h62 h64 h76 h79 h81 h92 h100 h122
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u84 := (R (R (R Z3922 u12 12) u20 20) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u126 := (R (R (R Z3938 u12 12) u62 62) u76 76)
  have u137 := (R Z3401 u205 205)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2696908 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1475 85),Z2390,Z3868⟩,⟨Z492,Z1656,(R (R Z2615 u59 59) u179 179),Z492⟩,⟨(R (R Z906 u17 17) u20 20),(R u101 Z1933 101),Z2869,(R (R Z906 u17 17) u20 20)⟩,⟨Z1180,(R Z2168 u122 122),Z3255,Z1180⟩⟩,⟨⟨(R u1 Z101 1),Z1538,(R Z2430 u79 79),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u15 Z531 15),Z1765,(R u84 Z2677 84),(R u15 Z531 15)⟩,⟨(R u84 Z968 84),(R u101 Z1986 101),Z2910,(R u84 Z968 84)⟩,⟨Z1223,Z2221,(R u126 Z3306 126),Z1223⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u15 Z1561 15),Z2474,Z4056⟩,⟨Z684,(R u100 Z1845 100),(R u126 Z2794 126),Z684⟩,⟨(R u85 Z1060 85),Z2045,(R u121 Z2942 121),(R u85 Z1060 85)⟩,⟨(R u121 Z1280 121),Z2325,Z3501,(R u121 Z1280 121)⟩⟩,⟨⟨(R u65 Z440 65),(R Z1603 u79 79),(R (R Z2563 u58 58) u178 178),Z4126⟩,⟨(R u15 Z781 15),(R u100 Z1870 100),Z2839,(R u15 Z781 15)⟩,⟨Z1128,(R u121 Z2096 121),(R u126 (R u121 Z3138 121) 126),Z1128⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R u126 Z2367 126),Z3665,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1500,(R u15 Z2395 15),Z3896⟩,⟨Z504,Z1729,Z2642,Z504⟩,⟨(R u84 Z923 84),(R u101 Z1938 101),(R (R Z2885 u64 64) u184 184),(R u84 Z923 84)⟩,⟨Z1196,Z2188,Z3260,Z1196⟩⟩,⟨⟨(R u65 Z116 65),(R u126 Z1542 126),(R Z2434 u79 79),Z3950⟩,⟨(R (R Z559 u76 76) u79 79),(R (R Z1787 u33 33) u36 36),(R u100 Z2685 100),(R (R Z559 u76 76) u79 79)⟩,⟨(R u84 Z972 84),(R u101 Z1998 101),(R u57 Z2925 57),(R u84 Z972 84)⟩,⟨Z1228,(R u100 Z2254 100),Z3318,Z1228⟩⟩,⟨⟨Z290,(R u15 Z1569 15),Z2484,Z4064⟩,⟨Z709,(R u100 Z1850 100),(R u126 Z2799 126),Z709⟩,⟨Z1076,Z2051,(R u121 Z3036 121),Z1076⟩,⟨Z1305,Z2336,Z3524,Z1305⟩⟩,⟨⟨Z455,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2579,Z4134⟩,⟨Z793,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2849,Z793⟩,⟨(R u21 Z1140 21),(R u121 Z2109 121),(R u126 Z3204 126),(R u21 Z1140 21)⟩,⟨(R (R Z1367 u59 59) u155 155),(R u126 Z2372 126),Z3689,(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1511,(R u15 Z2402 15),(R (R Z3923 u12 12) u76 76)⟩,⟨(R Z508 u76 76),(R u100 Z1749 100),Z2646,(R Z508 u76 76)⟩,⟨Z929,Z1958,Z2894,Z929⟩,⟨(R u84 Z1213 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u126 Z3292 126),(R u84 Z1213 84)⟩⟩,⟨⟨(R u65 Z126 65),Z1547,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4034⟩,⟨(R (R Z665 u69 69) u79 79),(R u100 Z1798 100),Z2753,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u84 Z1036 84) u92 92),Z2019,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R u84 Z1036 84) u92 92)⟩,⟨(R u57 Z1245 57),(R u37 Z2278 37),Z3325,(R u57 Z1245 57)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z1580,Z2488,Z4071⟩,⟨Z718,(R u100 Z1855 100),Z2812,Z718⟩,⟨(R u85 Z1104 85),Z2061,(R u121 Z3040 121),(R u85 Z1104 85)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2347,Z3635,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z469,Z1635,(R Z2589 u122 122),Z4144⟩,⟨Z819,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2853 u117 117),Z819⟩,⟨(R u85 Z1156 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u126 (R Z3209 u122 122) 126),(R u85 Z1156 85)⟩,⟨(R Z1390 u92 92),Z2377,Z3749,(R Z1390 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1527,Z2414,(R (R Z3930 u12 12) u76 76)⟩,⟨(R u15 Z525 15),(R u100 Z1754 100),(R u60 Z2652 60),(R u15 Z525 15)⟩,⟨Z956,(R u37 Z1969 37),Z2903,Z956⟩,⟨(R u84 Z1219 84),Z2217,Z3299,(R u84 Z1219 84)⟩⟩,⟨⟨(R u100 Z174 100),Z1557,Z2465,Z4046⟩,⟨Z671,Z1808,(R u126 Z2790 126),Z671⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2034 u36 36),(R u121 Z2938 121),(R (R u84 Z1040 84) u92 92)⟩,⟨(R u121 Z1268 121),(R u101 Z2304 101),Z3415,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),Z1588,Z2541,Z4115⟩,⟨(R (R u15 Z746 15) u143 143),(R u100 Z1866 100),Z2824,(R (R u15 Z746 15) u143 143)⟩,⟨(R u85 Z1109 85),(R u57 Z2074 57),(R u57 Z3118 57),(R u85 Z1109 85)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u126 Z2361 126),Z3645,(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨Z479,Z1646,Z2594,Z4164⟩,⟨Z883,(R u37 Z1910 37),(R Z2858 u117 117),Z883⟩,⟨(R u85 Z1167 85),Z2161,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1167 85)⟩,⟨Z1447,(R u15 Z2386 15),Z3821,Z1447⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1478 85),(R u15 Z2391 15),Z3871⟩,⟨Z495,(R Z1657 u92 92),(R (R Z2616 u59 59) u179 179),Z495⟩,⟨(R u84 Z920 84),(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),(R u84 Z920 84)⟩,⟨Z1182,(R Z2169 u122 122),Z3257,Z1182⟩⟩,⟨⟨(R u1 Z102 1),(R u126 Z1539 126),(R Z2431 u79 79),(R (R Z3939 u12 12) u76 76)⟩,⟨Z532,Z1782,(R u100 Z2679 100),Z532⟩,⟨(R u84 Z969 84),(R u101 Z1987 101),Z2911,(R u84 Z969 84)⟩,⟨(R u84 Z1225 84),Z2222,Z3310,(R u84 Z1225 84)⟩⟩,⟨⟨Z284,Z1562,Z2476,Z4057⟩,⟨Z700,(R u100 Z1846 100),Z2795,Z700⟩,⟨(R u85 Z1062 85),(R u100 Z2048 100),(R u121 Z2943 121),(R u85 Z1062 85)⟩,⟨Z1288,Z2329,Z3505,Z1288⟩⟩,⟨⟨(R u65 Z441 65),Z1606,(R (R Z2565 u58 58) u178 178),Z4129⟩,⟨(R u15 Z785 15),(R u37 Z1873 37),Z2840,(R u15 Z785 15)⟩,⟨(R u21 Z1130 21),(R u121 Z2100 121),(R u121 Z3143 121),(R u21 Z1130 21)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2368,Z3666,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1501,Z2399,Z3908⟩,⟨Z505,Z1732,Z2643,Z505⟩,⟨(R u84 Z924 84),(R u101 Z1939 101),Z2886,(R u84 Z924 84)⟩,⟨Z1197,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3261,Z1197⟩⟩,⟨⟨(R u65 Z117 65),(R u126 Z1544 126),Z2435,Z3951⟩,⟨(R (R Z560 u76 76) u79 79),(R (R Z1788 u33 33) u36 36),(R u84 Z2686 84),(R (R Z560 u76 76) u79 79)⟩,⟨Z980,(R u101 Z2000 101),(R u57 Z2926 57),Z980⟩,⟨Z1235,(R u100 Z2260 100),Z3319,Z1235⟩⟩,⟨⟨(R Z298 u69 69),(R u15 Z1570 15),Z2485,Z4068⟩,⟨Z710,(R u100 Z1851 100),(R Z2802 u117 117),Z710⟩,⟨(R u21 Z1077 21),(R u100 Z2054 100),(R u121 Z3037 121),(R u21 Z1077 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2340,Z3525,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z459,(R (R Z1630 u64 64) u160 160),Z2580,Z4137⟩,⟨Z797,(R u101 Z1889 101),Z2850,Z797⟩,⟨(R u21 Z1141 21),Z2117,(R u126 (R Z3205 u122 122) 126),(R u21 Z1141 21)⟩,⟨Z1384,Z2373,Z3696,Z1384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1512,Z2409,(R (R Z3924 u12 12) u76 76)⟩,⟨(R Z511 u76 76),(R u100 Z1750 100),Z2647,(R Z511 u76 76)⟩,⟨(R Z934 u81 81),(R u37 Z1959 37),Z2896,(R Z934 u81 81)⟩,⟨(R u84 Z1215 84),(R (R Z2196 u59 59) u171 171),(R u126 Z3293 126),(R u84 Z1215 84)⟩⟩,⟨⟨(R u65 Z128 65),Z1553,(R (R Z2459 u64 64) u176 176),Z4041⟩,⟨(R (R Z666 u69 69) u79 79),(R u100 Z1799 100),Z2765,(R (R Z666 u69 69) u79 79)⟩,⟨(R (R u84 Z1037 84) u92 92),Z2025,(R u121 Z2935 121),(R (R u84 Z1037 84) u92 92)⟩,⟨(R u57 Z1248 57),(R u37 Z2281 37),Z3327,(R u57 Z1248 57)⟩⟩,⟨⟨Z353,Z1583,(R u57 Z2490 57),Z4072⟩,⟨Z720,(R u100 Z1858 100),Z2814,Z720⟩,⟨(R u85 Z1106 85),Z2064,(R u121 Z3041 121),(R u85 Z1106 85)⟩,⟨Z1331,(R Z2353 u62 62),Z3639,Z1331⟩⟩,⟨⟨Z476,Z1640,(R Z2591 u122 122),Z4147⟩,⟨Z823,Z1905,(R Z2854 u117 117),Z823⟩,⟨(R u85 Z1157 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u126 (R Z3210 u122 122) 126),(R u85 Z1157 85)⟩,⟨(R Z1391 u92 92),Z2382,Z3756,(R Z1391 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u126 Z1530 126),Z2416,(R (R Z3931 u12 12) u76 76)⟩,⟨Z528,Z1755,(R u60 Z2658 60),Z528⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1970 37),Z2906,(R (R Z957 u17 17) u20 20)⟩,⟨(R u84 Z1220 84),Z2218,Z3300,(R u84 Z1220 84)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1558,Z2468,Z4049⟩,⟨Z678,Z1810,Z2791,Z678⟩,⟨(R (R u84 Z1041 84) u92 92),(R u100 Z2042 100),(R u121 Z2939 121),(R (R u84 Z1041 84) u92 92)⟩,⟨(R u121 Z1271 121),(R u101 Z2311 101),Z3488,(R u121 Z1271 121)⟩⟩,⟨⟨(R Z429 u137 137),Z1592,Z2551,Z4117⟩,⟨(R (R u15 Z748 15) u143 143),(R u100 Z1867 100),(R Z2829 u53 53),(R (R u15 Z748 15) u143 143)⟩,⟨(R u85 Z1110 85),(R u57 Z2076 57),(R (R Z3129 u53 53) u62 62),(R u85 Z1110 85)⟩,⟨(R Z1339 u122 122),Z2362,Z3649,(R Z1339 u122 122)⟩⟩,⟨⟨(R Z480 u12 12),(R Z1653 u92 92),Z2600,(R Z480 u12 12)⟩,⟨Z901,(R u37 Z1911 37),Z2859,Z901⟩,⟨(R u85 Z1168 85),(R Z2164 u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1168 85)⟩,⟨(R u21 Z1449 21),Z2387,Z3823,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1481 85),(R u15 Z2392 15),Z3872⟩,⟨Z502,(R Z1658 u92 92),(R (R Z2618 u59 59) u179 179),Z502⟩,⟨(R u84 Z921 84),(R u101 Z1936 101),(R (R Z2881 u64 64) u184 184),(R u84 Z921 84)⟩,⟨Z1190,Z2170,Z3258,Z1190⟩⟩,⟨⟨(R u1 Z103 1),Z1540,(R Z2432 u79 79),Z3944⟩,⟨Z554,Z1783,(R u84 Z2680 84),Z554⟩,⟨(R u84 Z970 84),(R u101 Z1995 101),(R u57 Z2923 57),(R u84 Z970 84)⟩,⟨(R u84 Z1226 84),Z2250,(R Z3315 u124 124),(R u84 Z1226 84)⟩⟩,⟨⟨Z287,(R u15 Z1563 15),Z2482,Z4058⟩,⟨Z701,(R u100 Z1848 100),(R u126 Z2796 126),Z701⟩,⟨(R u85 Z1066 85),(R u100 Z2049 100),(R u121 Z2944 121),(R u85 Z1066 85)⟩,⟨Z1293,Z2330,Z3519,Z1293⟩⟩,⟨⟨(R u65 Z443 65),Z1614,(R (R Z2566 u58 58) u178 178),Z4132⟩,⟨(R u15 Z786 15),(R u37 Z1875 37),Z2841,(R u15 Z786 15)⟩,⟨(R u21 Z1131 21),(R u121 Z2102 121),(R u121 Z3144 121),(R u21 Z1131 21)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R u126 Z2369 126),Z3668,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1503,(R u15 Z2400 15),Z3909⟩,⟨(R Z506 u76 76),(R (R Z1734 u33 33) u36 36),Z2644,(R Z506 u76 76)⟩,⟨(R u84 Z925 84),(R u101 Z1941 101),Z2888,(R u84 Z925 84)⟩,⟨Z1202,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3262,Z1202⟩⟩,⟨⟨(R u65 Z118 65),(R u126 Z1545 126),Z2444,Z3952⟩,⟨(R u15 Z622 15),(R u100 Z1796 100),(R u100 (R u84 Z2689 84) 100),(R u15 Z622 15)⟩,⟨Z981,Z2009,(R u57 Z2927 57),Z981⟩,⟨(R u57 Z1239 57),(R (R Z2272 u76 76) u124 124),Z3321,(R u57 Z1239 57)⟩⟩,⟨⟨Z333,Z1571,Z2486,Z4069⟩,⟨Z712,(R u100 Z1853 100),Z2806,Z712⟩,⟨(R u21 Z1078 21),(R u100 Z2055 100),(R u121 Z3038 121),(R u21 Z1078 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2342,Z3546,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z465,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2586,Z4140⟩,⟨Z817,(R u101 Z1891 101),Z2851,Z817⟩,⟨(R u21 Z1142 21),Z2135,(R u126 (R Z3206 u122 122) 126),(R u21 Z1142 21)⟩,⟨(R Z1388 u92 92),(R u126 Z2374 126),Z3742,(R Z1388 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1514,Z2411,(R (R Z3925 u12 12) u76 76)⟩,⟨Z512,(R u100 Z1752 100),Z2648,Z512⟩,⟨Z936,(R u37 Z1960 37),Z2899,Z936⟩,⟨Z1216,Z2214,(R u126 Z3294 126),Z1216⟩⟩,⟨⟨(R u65 Z129 65),Z1554,(R (R (R Z2460 u44 44) u64 64) u176 176),Z4042⟩,⟨(R (R Z668 u69 69) u79 79),(R u100 Z1800 100),Z2766,(R (R Z668 u69 69) u79 79)⟩,⟨(R u84 Z1038 84),Z2031,(R u121 Z2936 121),(R u84 Z1038 84)⟩,⟨(R u57 Z1251 57),(R u37 Z2284 37),Z3328,(R u57 Z1251 57)⟩⟩,⟨⟨Z402,Z1584,(R u121 Z2516 121),Z4075⟩,⟨Z723,(R u100 Z1859 100),Z2815,Z723⟩,⟨(R u85 Z1107 85),(R u57 Z2067 57),Z3105,(R u85 Z1107 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R Z2354 u62 62),Z3641,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨Z477,Z1641,(R Z2592 u122 122),Z4150⟩,⟨(R (R Z824 u76 76) u79 79),(R u37 Z1906 37),(R Z2855 u117 117),(R (R Z824 u76 76) u79 79)⟩,⟨(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3211,(R u85 Z1159 85)⟩,⟨(R Z1392 u92 92),Z2383,Z3800,(R Z1392 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u126 Z1533 126),Z2420,(R (R Z3932 u12 12) u76 76)⟩,⟨(R u15 Z529 15),Z1758,(R (R Z2670 u20 20) u36 36),(R u15 Z529 15)⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1971 37),Z2907,(R (R Z959 u17 17) u20 20)⟩,⟨(R u84 Z1221 84),Z2219,(R u126 Z3304 126),(R u84 Z1221 84)⟩⟩,⟨⟨(R u100 Z180 100),(R u15 Z1559 15),Z2470,Z4050⟩,⟨Z681,Z1811,Z2792,Z681⟩,⟨(R u21 Z1044 21),(R u100 Z2043 100),(R u121 Z2940 121),(R u21 Z1044 21)⟩,⟨(R u121 Z1274 121),(R u101 Z2313 101),Z3495,(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1597,Z2557,Z4124⟩,⟨Z777,(R u100 Z1868 100),Z2837,Z777⟩,⟨(R u85 Z1111 85),(R u57 Z2080 57),(R u126 (R u121 Z3132 121) 126),(R u85 Z1111 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u126 Z2365 126),Z3651,(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R Z481 u12 12),(R Z1654 u92 92),Z2610,(R Z481 u12 12)⟩,⟨Z903,(R u37 Z1913 37),Z2862,Z903⟩,⟨(R u85 Z1170 85),(R Z2166 u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1170 85)⟩,⟨(R u21 Z1452 21),Z2388,Z3854,(R u21 Z1452 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1496,Z2394,(R (R Z3895 u12 12) u76 76)⟩,⟨Z503,Z1712,Z2641,Z503⟩,⟨(R u84 Z922 84),(R u101 Z1937 101),(R (R Z2884 u64 64) u184 184),(R u84 Z922 84)⟩,⟨Z1191,Z2185,Z3259,Z1191⟩⟩,⟨⟨(R u1 Z104 1),(R u126 Z1541 126),(R Z2433 u79 79),Z3945⟩,⟨Z558,Z1785,(R u100 (R u84 Z2683 84) 100),Z558⟩,⟨(R u84 Z971 84),(R u101 Z1996 101),(R u57 Z2924 57),(R u84 Z971 84)⟩,⟨(R u84 Z1227 84),(R u100 Z2251 100),Z3317,(R u84 Z1227 84)⟩⟩,⟨⟨Z288,(R u15 Z1565 15),Z2483,Z4061⟩,⟨Z706,(R u100 Z1849 100),(R u126 Z2797 126),Z706⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u100 Z2050 100),(R (R u121 Z2945 121) u122 122),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1296,Z2333,Z3521,Z1296⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z4133⟩,⟨(R u15 Z787 15),(R u37 Z1879 37),Z2842,(R u15 Z787 15)⟩,⟨(R u21 Z1133 21),(R u121 Z2106 121),(R u126 Z3200 126),(R u21 Z1133 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u126 Z2371 126),Z3670,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1506,(R u15 Z2401 15),(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z507 u76 76),(R (R Z1735 u33 33) u36 36),Z2645,(R Z507 u76 76)⟩,⟨Z927,Z1957,Z2889,Z927⟩,⟨(R Z1205 u20 20),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3263,(R Z1205 u20 20)⟩⟩,⟨⟨(R u65 Z125 65),(R u126 Z1546 126),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3957⟩,⟨Z651,(R u100 Z1797 100),(R u100 (R u84 Z2692 84) 100),Z651⟩,⟨(R Z988 u81 81),Z2011,(R u57 Z2928 57),(R Z988 u81 81)⟩,⟨(R u57 Z1242 57),Z2276,Z3322,(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R u15 Z1572 15),Z2487,Z4070⟩,⟨Z715,(R u100 Z1854 100),Z2811,Z715⟩,⟨(R u21 Z1081 21),(R u100 Z2056 100),(R u121 Z3039 121),(R u21 Z1081 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2344,Z3632,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z466,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2588 u122 122),Z4141⟩,⟨Z818,(R u101 Z1895 101),Z2852,Z818⟩,⟨(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u126 (R Z3207 u122 122) 126),(R u21 Z1144 21)⟩,⟨(R Z1389 u92 92),(R u126 Z2375 126),Z3746,(R Z1389 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1517,Z2413,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u15 Z524 15),(R u100 Z1753 100),(R u60 Z2649 60),(R u15 Z524 15)⟩,⟨Z954,(R u37 Z1961 37),Z2901,Z954⟩,⟨Z1217,Z2215,Z3298,Z1217⟩⟩,⟨⟨(R u65 Z130 65),(R u15 Z1556 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4043⟩,⟨(R (R Z670 u69 69) u79 79),(R u100 Z1801 100),(R (R Z2778 u53 53) u62 62),(R (R Z670 u69 69) u79 79)⟩,⟨(R (R u84 Z1039 84) u92 92),(R Z2033 u36 36),(R u121 Z2937 121),(R (R u84 Z1039 84) u92 92)⟩,⟨(R u121 Z1265 121),(R u37 Z2285 37),Z3412,(R u121 Z1265 121)⟩⟩,⟨⟨Z405,Z1586,(R (R (R Z2537 u81 81) u97 97) u117 117),Z4078⟩,⟨(R u15 Z730 15),(R u100 Z1865 100),Z2823,(R u15 Z730 15)⟩,⟨(R u85 Z1108 85),(R u57 Z2070 57),(R u57 Z3117 57),(R u85 Z1108 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u126 Z2358 126),Z3644,(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨Z478,Z1642,(R Z2593 u122 122),Z4153⟩,⟨(R (R Z825 u76 76) u79 79),(R u37 Z1907 37),(R Z2856 u117 117),(R (R Z825 u76 76) u79 79)⟩,⟨(R u85 Z1166 85),Z2156,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1166 85)⟩,⟨Z1393,Z2385,Z3813,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u126 Z1536 126),Z2425,(R (R Z3933 u12 12) u76 76)⟩,⟨(R u15 Z530 15),(R Z1763 u97 97),(R u100 Z2676 100),(R u15 Z530 15)⟩,⟨(R u84 Z967 84),(R u37 Z1972 37),Z2909,(R u84 Z967 84)⟩,⟨Z1222,Z2220,(R u126 Z3305 126),Z1222⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),Z1560,Z2471,Z4055⟩,⟨Z683,(R Z1817 u97 97),(R u126 Z2793 126),Z683⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u100 Z2044 100),(R u121 Z2941 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1277 121),(R u101 Z2316 101),Z3500,(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z1600 u79 79),(R (R Z2562 u58 58) u178 178),Z4125⟩,⟨(R u15 Z780 15),(R u100 Z1869 100),Z2838,(R u15 Z780 15)⟩,⟨(R u85 Z1112 85),(R u121 Z2093 121),(R u126 (R u121 Z3137 121) 126),(R u85 Z1112 85)⟩,⟨Z1341,Z2366,Z3661,Z1341⟩⟩,⟨⟨Z491,(R Z1655 u92 92),Z2613,Z491⟩,⟨(R (R Z904 u17 17) u20 20),(R u101 Z1932 101),Z2863,(R (R Z904 u17 17) u20 20)⟩,⟨(R u85 Z1171 85),(R Z2167 u122 122),Z3246,(R u85 Z1171 85)⟩,⟨(R Z1470 u157 157),(R u15 Z2389 15),Z3866,(R Z1470 u157 157)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
