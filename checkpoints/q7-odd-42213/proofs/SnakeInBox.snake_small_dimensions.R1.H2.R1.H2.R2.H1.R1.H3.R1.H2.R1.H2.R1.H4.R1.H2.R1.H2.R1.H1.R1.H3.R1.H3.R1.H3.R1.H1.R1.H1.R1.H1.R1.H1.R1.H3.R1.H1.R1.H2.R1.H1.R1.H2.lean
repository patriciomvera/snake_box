import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2716915 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126456051843126) (lf 57349) (lf 57349)) (lf 16040583343) (lf 14698569875) (lf 9445818464106941382832)) (node (lf 113809185431687) (lf 104465886920854) (lf 12839492374438441861196) (lf 1153061709118554302)) (node (lf 2214797335) (lf 140200551866551) (lf 1859683) (lf 3293473)) (node (lf 11745419399) (lf 3984911095072614285324) (lf 62129722466349) (lf 3342687))) (node (node (node (lf 882795696314450053) (lf 1753174) (lf 882795696314450053) (lf 882795696314450053)) (lf 132504104607919) (lf 51682885648406) (lf 2039929)) (node (lf 936845489248239752) (lf 35738222026805) (lf 14832804045) (lf 141304224751809)) (node (lf 12550627475) (lf 141300197744817) (lf 128108474179749) (lf 3309867)) (node (lf 127554490237064) (lf 5302181903) (lf 1080994217999302828) (lf 3342703))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 3959873587) (lf 123709622509721) (lf 17114816731)) (node (lf 5704687641) (lf 106115557138605) (lf 140202833862875) (lf 3227907)) (node (lf 122058542596238) (lf 116561924366468) (lf 468430992672604198) (lf 3227973)) (node (lf 7315234853) (lf 1712209) (lf 132507192058031) (lf 131951059927056))) (node (node (node (lf 10268778629) (lf 136354877866086) (lf 10268778629) (lf 10268778629)) (lf 103366241173668) (lf 4501428942933745877018) (lf 1139548160517701820)) (node (lf 100615582834835) (lf 69823350956079) (lf 1843297) (lf 3178773)) (node (lf 15369347237) (lf 745549) (lf 136904835916005) (lf 3260753)) (node (lf 4228259887) (lf 132506252353681) (lf 62129722499121) (lf 105565196386356)))) (node (node (node (node (lf 1204357) (lf 139650191573046) (lf 1204357) (lf 1204357)) (lf 35737416622097) (lf 50583239802948) (lf 1007667)) (node (lf 11745222791) (lf 8254890043) (lf 139103322218715) (lf 141304359002361)) (node (lf 119307280507017) (lf 17114325175) (lf 15436906723) (lf 3309861)) (node (lf 15503515783) (lf 14027432077) (lf 13429788193594314162220) (lf 3309923))) (node (node (node (lf 2617319431) (lf 1966192) (lf 2617319431) (lf 2617319431)) (lf 16174686381) (lf 122610110881943) (lf 16712007896)) (node (lf 679955) (lf 68723839311925) (lf 1826911) (lf 141303956250849)) (node (lf 14765490330) (lf 1153027620231151792) (lf 1044961022799544484) (lf 3309873)) (node (lf 483373) (lf 4058707078566841466894) (lf 69826572574823) (lf 3277179))) (node (node (node (lf 13356032135) (lf 139652339056726) (lf 13356032135) (lf 13356032135)) (lf 12550840499) (lf 136903762026649) (lf 68727732019293)) (node (lf 1243039680132431876) (lf 139101174472877) (lf 15101321431) (lf 3318163)) (node (lf 53330676293649) (lf 47834057990151) (lf 1071984270166999238) (lf 3211591)) (node (lf 11879686309) (lf 62128917192781) (lf 140203773452495) (lf 100065759117336))) (node (node (node (lf 9731940485) (lf 138554572243056) (lf 9731940485) (lf 9731940485)) (lf 12617949348) (lf 14967070875) (lf 69827243663423)) (node (lf 14429659287) (lf 11732696719620923932718) (lf 53332555735073) (lf 3326229)) (node (lf 99517413499013) (lf 1794253) (lf 16712016103) (lf 3277139)) (node (lf 3154436111) (lf 1080987069898653840) (lf 508966138500743216) (lf 123157382692916)))) (node (node (node (node (lf 73733) (lf 123158187999296) (lf 73733) (lf 73733)) (lf 62126769446957) (lf 118761551708356) (lf 67076786634802)) (node (lf 44533509398537) (lf 4501284810151336230938) (lf 16980353243) (lf 141304358969585)) (node (lf 118757524684936) (lf 35738356260913) (lf 55531981545509) (lf 3227943)) (node (lf 1035927981531652230) (lf 15906611405) (lf 132507057823917) (lf 3244397))) (node (node (node (lf 2617434119) (lf 117661971955796) (lf 2617434119) (lf 2617434119)) (lf 12953460881) (lf 999917878962176150) (lf 8389615707)) (node (lf 14161207443) (lf 11658900736126696767532) (lf 69825498701911) (lf 9482770506747171700960)) (node (lf 12819062935) (lf 55531042086981) (lf 61029942616135) (lf 3309885)) (node (lf 1532079) (lf 14027448463) (lf 69826572574767) (lf 98965710602256))) (node (node (node (lf 13745036271621) (lf 138553498501216) (lf 13745036271621) (lf 13745036271621)) (lf 12550824083) (lf 1117012018962530456) (lf 68727664902204)) (node (lf 30238247673863) (lf 16980091061) (lf 140202699612375) (lf 3211529)) (node (lf 1351717) (lf 1468229558850871302) (lf 1071983720075411622) (lf 3162443)) (node (lf 11611185293) (lf 12396644407632502292496) (lf 1144046262788341934) (lf 117657945423896))) (node (node (lf 11610988677) (lf 34088551858214) (lf 68725987057755) (lf 69827176546366)) (node (lf 12282159251) (lf 140200686117051) (lf 53332488618016) (lf 3293463)) (node (lf 1368103) (lf 5436448837) (lf 16712081641) (lf 3277149)) (node (lf 4058562945784431820814) (lf 6107619411) (lf 141303419363505) (lf 138550545711156)))) (node (node (node (node (lf 11074084997) (lf 136352327729216) (lf 11074084997) (lf 11074084997)) (lf 12953460911) (lf 52232641470535) (lf 1859795)) (node (lf 792713258540826760) (lf 12819325083) (lf 139103322218701) (lf 141304358904001)) (node (lf 155037179535378) (lf 35738289143856) (lf 486445941139456036) (lf 3162411)) (node (lf 15637717129) (lf 6376005711) (lf 139104127590605) (lf 3244399))) (node (node (node (lf 9597689991) (lf 131955623329876) (lf 9597689991) (lf 9597689991)) (lf 1466419) (lf 123709622509781) (lf 13946306041455445753914)) (node (lf 5704458259) (lf 139101174472891) (lf 12913153249393756520526) (lf 9482761497348356702400)) (node (lf 104463940632718) (lf 125908377247941) (lf 56631493189671) (lf 3309887)) (node (lf 4094042157) (lf 16040845519) (lf 13503584177088541343790) (lf 117657408552976))) (node (node (node (lf 9731907719) (lf 136354743648356) (lf 9731907719) (lf 9731907719)) (lf 4094074931) (lf 6241869907) (lf 141304224653501)) (node (lf 47832446984199) (lf 35738356244535) (lf 14967038159) (lf 3293453)) (node (lf 1315106069726666756) (lf 127008023044231) (lf 66528037642343) (lf 3293515)) (node (lf 15906218125) (lf 132505178595473) (lf 62129856946257) (lf 131951596797976))) (node (node (lf 1216014783430656015) (lf 100617327796375) (lf 68725987057741) (lf 141304358887615)) (node (lf 14429642887) (lf 12953575599) (lf 1153045214564942040) (lf 3293467)) (node (lf 1324087980348203014) (lf 7315497029) (lf 62129722662989) (lf 3244383)) (node (lf 12819226791) (lf 14698586323) (lf 9445818464107210014928) (lf 116560447045686))))) (node (node (node (node (node (lf 155655) (lf 131953610063926) (lf 155655) (lf 155655)) (lf 16040452239) (lf 981902380739747986) (lf 9445818463007429755056)) (node (lf 11745239183) (lf 855784546461073558) (lf 12839492372788973043788) (lf 1153061709118423230)) (node (lf 1677910025) (lf 17114325179) (lf 6913040483) (lf 3178789)) (node (lf 15503581351) (lf 14027432133) (lf 68726792429645) (lf 3162467))) (node (node (node (lf 1105927) (lf 1835104) (lf 1105927) (lf 1105927)) (lf 132503030849681) (lf 47834259308566) (lf 140754200363224)) (node (lf 1204243) (lf 68723839311931) (lf 16980353237) (lf 141304224686305)) (node (lf 14698111123) (lf 106115624304816) (lf 130307497435301) (lf 3326251)) (node (lf 127555161342088) (lf 7449862223) (lf 1135039063399170220) (lf 3252619))) (node (node (node (lf 13355835527) (lf 125358687682646) (lf 13355835527) (lf 13355835527)) (lf 3691405331) (lf 136903762043033) (lf 17114816699)) (node (lf 5704687621) (lf 12953559221) (lf 15101321435) (lf 3252619)) (node (lf 35736342700049) (lf 125358017388676) (lf 495453140528185382) (lf 3293509)) (node (lf 4094009357) (lf 62128917192783) (lf 140203907735759) (lf 138548129792016))) (node (node (node (lf 10268844169) (lf 138553901154406) (lf 10268844169) (lf 10268844169)) (lf 12617949362) (lf 14967087323) (lf 1153060608667254972)) (node (lf 118207768879251) (lf 69823216705591) (lf 53332690051153) (lf 3227925)) (node (lf 12148056197) (lf 745551) (lf 15638257893) (lf 3293521)) (node (lf 3288719375) (lf 1080987069898670284) (lf 508967238281003088) (lf 1474612)))) (node (node (node (node (lf 1204359) (lf 1572928) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 121510599237829) (lf 811091)) (node (lf 13892968591) (lf 4228341811) (lf 15101305051) (lf 141304359002353)) (node (lf 10268885128) (lf 17114325167) (lf 1876069) (lf 3326245)) (node (lf 127005875364007) (lf 14832738501) (lf 13429788191944442740780) (lf 3342691))) (node (node (node (lf 4764803079) (lf 2031736) (lf 4764803079) (lf 4764803079)) (lf 106114751766673) (lf 119311441649815) (lf 140754200363224)) (node (lf 1812127763) (lf 68723839311917) (lf 53332690034775) (lf 141303956250817)) (node (lf 120958896783500) (lf 140750441922736) (lf 1062975421309026468) (lf 3309875)) (node (lf 483375) (lf 14027448519) (lf 62129856897103) (lf 3309947))) (node (node (node (lf 7305658333200028598407) (lf 125359358771296) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12148170899) (lf 136904298930329) (lf 68727732019261)) (node (lf 1237015) (lf 16980123837) (lf 140202833862863) (lf 3326211)) (node (lf 1297071879269580816) (lf 56630687883271) (lf 1071984270166999206) (lf 3227975)) (node (lf 12685025453) (lf 53331750395921) (lf 140203773452463) (lf 105563317338136))) (node (node (node (lf 95117487743109) (lf 139654083887216) (lf 95117487743109) (lf 95117487743109)) (lf 1499191) (lf 9224371956933029675162) (lf 69827243532351)) (node (lf 100615582834823) (lf 11732696719070832541742) (lf 53332622934096) (lf 3211543)) (node (lf 125906229502117) (lf 1794255) (lf 136905372803301) (lf 3293523)) (node (lf 7449468967) (lf 1728595) (lf 141303419363565) (lf 125356405981236)))) (node (node (node (node (lf 106501) (lf 125357211287616) (lf 106501) (lf 106501)) (lf 62126769446929) (lf 120960574963908) (lf 2056419)) (node (lf 44533509529617) (lf 12819341499) (lf 123709890928845) (lf 141304358969569)) (node (lf 118757524684936) (lf 35738356260897) (lf 59930430971973) (lf 3260711)) (node (lf 15637733541) (lf 15906480269) (lf 139104396091597) (lf 3309933))) (node (node (node (lf 4764917767) (lf 123159530176596) (lf 4764917767) (lf 4764917767)) (lf 16174817457) (lf 972895731106496662) (lf 8389615675)) (node (lf 12013756563) (lf 11658900734477227950124) (lf 69825498701903) (lf 9482770506747171569856)) (node (lf 14966546583) (lf 55531042021381) (lf 57731273252903) (lf 3211583)) (node (lf 12483674284) (lf 14966972615) (lf 69826438291535) (lf 100065222246416))) (node (node (node (lf 1188959098322862084) (lf 139653010145376) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 837769598330101906) (lf 1117015867454570648) (lf 68727664771132)) (node (lf 47830433718279) (lf 16980091053) (lf 14967070935) (lf 3227913)) (node (lf 55528894341157) (lf 127008023109831) (lf 1908841) (lf 3195211)) (node (lf 15906218149) (lf 12396716465226540220432) (lf 1080995317645164718) (lf 123155503644696))) (node (node (lf 13758472325) (lf 34088551858198) (lf 68725718605909) (lf 69827176415294)) (node (lf 14429642899) (lf 106115691372719) (lf 141302345490649) (lf 3326231)) (node (lf 30239724199943) (lf 6241787981) (lf 1117024664621465828) (lf 3293533)) (node (lf 11879702695) (lf 5839151123) (lf 141303419347121) (lf 139650057355316)))) (node (node (node (node (lf 13221568645) (lf 138551351017536) (lf 13221568645) (lf 13221568645)) (lf 11879702673) (lf 47834326425623) (lf 1859763)) (node (lf 936828446616682632) (lf 12550824091) (lf 15101305037) (lf 141304358772929)) (node (lf 1269907) (lf 35738289143840) (lf 468429893160960036) (lf 3195179)) (node (lf 96768164659336) (lf 7449747535) (lf 139104127590573) (lf 3260783))) (node (node (node (lf 10134560903) (lf 136353669906516) (lf 10134560903) (lf 10134560903)) (lf 3691421747) (lf 136903762043093) (lf 17114833147)) (node (lf 5704687635) (lf 12685107381) (lf 12913288357932669026382) (lf 3162371)) (node (lf 122056126677134) (lf 117111747289221) (lf 61029808136231) (lf 3326271)) (node (lf 7315267629) (lf 14966972559) (lf 13503584176538181550126) (lf 123154966773776))) (node (node (node (lf 10268778631) (lf 138553766936676) (lf 10268778631) (lf 10268778631)) (lf 3557187621) (lf 8255152219) (lf 1153060609606910172)) (node (lf 10256632912558071889926) (lf 69823350956091) (lf 17114587351) (lf 3162383)) (node (lf 1315106070263537668) (lf 117661570228358) (lf 66528037642341) (lf 3342667)) (node (lf 8707709976289488437388) (lf 132506252353741) (lf 62129856946225) (lf 138548666662936))) (node (node (lf 1216014783430647814) (lf 104465887019174) (lf 68725718556749) (lf 141304358756543)) (node (lf 14429905047) (lf 140200686117039) (lf 1153045214564942032) (lf 3326235)) (node (lf 1324114369164197927) (lf 5167947789) (lf 62129722662957) (lf 3277151)) (node (lf 11745419407) (lf 14295916691) (lf 9445818464107210014896) (lf 117659958689846))))) (node (node (node (node (node (lf 141838207991812) (lf 136351656640566) (lf 141838207991812) (lf 141838207991812)) (lf 8781505959783715618958) (lf 1744981) (lf 1007715)) (node (lf 13892722831) (lf 4228358203) (lf 12839492374438441812044) (lf 1153061708313116862)) (node (lf 2214797321) (lf 12819292335) (lf 194620404039779) (lf 3227941)) (node (lf 12282290311) (lf 14832771277) (lf 68726792429613) (lf 3195235))) (node (node (node (lf 1006706695) (lf 1867876) (lf 1006706695) (lf 1006706695)) (lf 12953460909) (lf 51682885550102) (lf 17181909224)) (node (lf 188435) (lf 68723570860085) (lf 16980353229) (lf 141304224686273)) (node (lf 12617728140) (lf 1153027620231151792) (lf 1062977070778040516) (lf 3178801)) (node (lf 127555161325704) (lf 6375989263) (lf 1135037413527748780) (lf 3187075))) (node (node (node (lf 11208417415) (lf 126458199326806) (lf 11208417415) (lf 11208417415)) (lf 11289668611578937106450) (lf 136904298930389) (lf 16846119099)) (node (lf 1243022086067339268) (lf 139101174472885) (lf 123710025162959) (lf 3260675)) (node (lf 53328528744465) (lf 1630279) (lf 128108608413863) (lf 3342661)) (node (lf 7315365933) (lf 53331750412305) (lf 140203907735727) (lf 139647641436176))) (node (node (node (lf 1155085) (lf 139653412798566) (lf 1155085) (lf 1155085)) (lf 12148162724) (lf 14832853147) (lf 2089087)) (node (lf 10268893319) (lf 69823216672815) (lf 53332690051105) (lf 3277077)) (node (lf 15369412773) (lf 181425459019852) (lf 136905372803303) (lf 3162451)) (node (lf 7449485359) (lf 1080978823360118928) (lf 508967238281003056) (lf 116560312827956)))) (node (node (node (node (lf 9798992004) (lf 116561118134336) (lf 9798992004) (lf 9798992004)) (lf 62125695688721) (lf 990910679573217476) (lf 811059)) (node (lf 927837190414786694) (lf 4228341787) (lf 139103053766869) (lf 141304359002337)) (node (lf 118757524684936) (lf 9371810785588751548590) (lf 59930162520133) (lf 3162407)) (node (lf 127005338427527) (lf 15906480325) (lf 139104396091621) (lf 3228009))) (node (node (node (lf 1543626759) (lf 2064508) (lf 1543626759) (lf 1543626759)) (lf 132504104607917) (lf 122609976533143) (lf 2056315)) (node (lf 3422740499) (lf 68723570810925) (lf 69825498701915) (lf 141303956119745)) (node (lf 14765490316) (lf 140750441906352) (lf 1062977070777794724) (lf 3178813)) (node (lf 163831125229612) (lf 14966989007) (lf 62129856897071) (lf 3342715))) (node (node (node (lf 1122313) (lf 126458870415456) (lf 1122313) (lf 1122313)) (lf 12550856883) (lf 1117015867454570708) (lf 68727731888189)) (node (lf 30238247673875) (lf 12685058221) (lf 15101321423) (lf 3350935)) (node (lf 1297089471455625232) (lf 1468229559387799623) (lf 1044962122311188646) (lf 3293511)) (node (lf 15906250925) (lf 62127843418129) (lf 131407143362735) (lf 1245208))) (node (node (node (lf 11611021453) (lf 139654620758136) (lf 11611021453) (lf 11611021453)) (lf 34638307680295) (lf 1810525) (lf 69826438225983)) (node (lf 118207768879239) (lf 106115691405495) (lf 53332622934048) (lf 3227927)) (node (lf 125906229436549) (lf 14631420108) (lf 16175145189) (lf 3342675)) (node (lf 4228243471) (lf 5839167571) (lf 132507192107217) (lf 126455917625396)))) (node (node (node (node (lf 303109) (lf 126456722931776) (lf 303109) (lf 303109)) (lf 11215908654132681342992) (lf 120960776315076) (lf 2056403)) (node (lf 2951623176328392572936) (lf 12685107355) (lf 139103322218709) (lf 141304358969537)) (node (lf 14496768136) (lf 35738356162593) (lf 59930162274341) (lf 3309863)) (node (lf 11879637129) (lf 1695823) (lf 139104396091565) (lf 3342701))) (node (node (node (lf 4765048839) (lf 125358553464916) (lf 4765048839) (lf 4765048839)) (lf 16174686353) (lf 999917878962077846) (lf 8523833435)) (node (lf 945853788618670227) (lf 106115557187765) (lf 69825364451415) (lf 9482770506746634698944)) (node (lf 14966841499) (lf 1459212463857246212) (lf 61029808365639) (lf 3244351)) (node (lf 1417261) (lf 16040714439) (lf 69826438291503) (lf 105562780467216))) (node (node (node (lf 1188963496369373188) (lf 126459138850916) (lf 1188963496369373188) (lf 1188963496369373188)) (lf 1482805) (lf 1117015867454554264) (lf 68726725247036)) (node (lf 47832447000599) (lf 9298023808194401697964) (lf 17114587355) (lf 3326217)) (node (lf 55528894275589) (lf 118211393151111) (lf 62129454243941) (lf 3244363)) (node (lf 12684992653) (lf 132506252353743) (lf 1144046262788145326) (lf 125354526933016))) (node (node (lf 13758734477) (lf 30239925518358) (lf 53332555767885) (lf 69826371108926)) (node (lf 118209782145171) (lf 12953575607) (lf 141302345441489) (lf 3244315)) (node (lf 56628540203047) (lf 7315529805) (lf 1941613) (lf 3342685)) (node (lf 12819243183) (lf 12470404365078758055954) (lf 132507057660081) (lf 105565330604086)))) (node (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (lf 16174686383) (lf 52232641372183) (lf 1728691)) (node (lf 936845489248256140) (lf 9224227824150620029082) (lf 16980386013) (lf 141304224751857)) (node (lf 1532059) (lf 35738289045536) (lf 486444291670442020) (lf 3244331)) (node (lf 127555161342116) (lf 6375989319) (lf 130307497500845) (lf 3285391))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 3959857203) (lf 119311441764505) (lf 16980599003)) (node (lf 3556974597) (lf 139100906021045) (lf 12913288357382577635406) (lf 3187075)) (node (lf 122058542629014) (lf 125907840311429) (lf 495453140528414790) (lf 3350935)) (node (lf 4094009381) (lf 16040714383) (lf 140203907735783) (lf 125353990062096))) (node (node (node (lf 84122371432581) (lf 139653278580836) (lf 84122371432581) (lf 84122371432581)) (lf 4094074917) (lf 6376087635) (lf 1153060609606910140)) (node (lf 10256777027746147745798) (lf 35738356211759) (lf 17114587343) (lf 3211535)) (node (lf 12148121765) (lf 126457663250566) (lf 1621361844068098150) (lf 3178833)) (node (lf 1433647) (lf 123709085556881) (lf 62129856716849) (lf 139648178307096))) (node (node (lf 9731956871) (lf 104465887019158) (lf 12839366271999406669900) (lf 140204578824383)) (node (lf 118209782145159) (lf 17114341567) (lf 1153045214564909264) (lf 3211553)) (node (lf 1324114368627269638) (lf 7315628109) (lf 68727060930637) (lf 3293535)) (node (lf 16040452263) (lf 14698602707) (lf 8892402629997261095088) (lf 123157516910646))))) (node (node (node (node (node (lf 1106053) (lf 138550679928886) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 6241820741) (lf 1007699)) (node (lf 113811198713999) (lf 4094124083) (lf 123709890978005) (lf 1148555359906676926)) (node (lf 17593863946248) (lf 140200551833775) (lf 15504023779) (lf 3260709)) (node (lf 15503646887) (lf 15906513101) (lf 13429734148748914294828) (lf 3228003))) (node (node (node (lf 1543577607) (lf 1884262) (lf 1543577607) (lf 1543577607)) (lf 11879686289) (lf 122610110881991) (lf 17181909208)) (node (lf 417811) (lf 35738221977645) (lf 9298167940976811344076) (lf 141304224555201)) (node (lf 14765211788) (lf 140750441922748) (lf 1062977070778040484) (lf 3211569)) (node (lf 385069) (lf 7449731087) (lf 1957999) (lf 3219847))) (node (node (node (lf 13355901063) (lf 138552827412566) (lf 13355901063) (lf 13355901063)) (lf 12282405043) (lf 123709622493337) (lf 2072701)) (node (lf 1243039678253383684) (lf 12953559213) (lf 140202833862871) (lf 3293443)) (node (lf 53330676293657) (lf 56630687948871) (lf 131407143297191) (lf 3162439)) (node (lf 3984766962290204639244) (lf 62127843434513) (lf 132507191861423) (lf 98966247473176))) (node (node (node (lf 1207006484530044932) (lf 136355548954736) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 103366241173668) (lf 14967070931) (lf 69827243663455)) (node (lf 12282175639) (lf 11732417495893935570990) (lf 53332689952801) (lf 3293461)) (node (lf 15369281669) (lf 1695949) (lf 16175145191) (lf 3227987)) (node (lf 4228243495) (lf 1080987069898670224) (lf 508967238012370992) (lf 117659824472116)))) (node (node (node (node (lf 1089541) (lf 117660629778496) (lf 1089541) (lf 1089541)) (lf 35737416605713) (lf 120960776315090) (lf 679987)) (node (lf 26940249612301) (lf 8254906427) (lf 14832853205) (lf 141304359002305)) (node (lf 14496768150) (lf 1581121) (lf 59930162520101) (lf 3211559)) (node (lf 127005875298439) (lf 13758931085) (lf 132507057823949) (lf 3178861))) (node (node (node (lf 2617368583) (lf 2080894) (lf 2617368583) (lf 2617368583)) (lf 132503030833297) (lf 999917878962176198) (lf 8523849851)) (node (lf 12013723795) (lf 11658630518499585720364) (lf 53332690001999) (lf 141303419248833)) (node (lf 10403111055) (lf 1613893) (lf 1892455) (lf 3277117)) (node (lf 1433773) (lf 16040730831) (lf 69826572574799) (lf 83572547584016))) (node (node (node (lf 13745036271623) (lf 131956428636256) (lf 13745036271623) (lf 13745036271623)) (lf 12282388627) (lf 1008925627905638552) (lf 68727664902236)) (node (lf 47830433718291) (lf 139100905971885) (lf 17114603743) (lf 3178761)) (node (lf 1297089473536073744) (lf 1468220762757849094) (lf 1071984270166769830) (lf 3342663)) (node (lf 12684992677) (lf 62128917192721) (lf 140203773255855) (lf 116558433779736))) (node (node (node (lf 13758505101) (lf 139654889193596) (lf 13758505101) (lf 13758505101)) (lf 34638307581975) (lf 53332555817045) (lf 69827176546398)) (node (lf 118209782161559) (lf 12953575611) (lf 53332622835744) (lf 3277079)) (node (lf 1026919682631049348) (lf 1679437) (lf 16712016101) (lf 3178845)) (node (lf 7449600047) (lf 6107603027) (lf 132507192074417) (lf 131953475846196)))) (node (node (node (node (lf 565253) (lf 131954281152576) (lf 565253) (lf 565253)) (lf 11216124826914795126800) (lf 1761367) (lf 2056371)) (node (lf 2951695233922430500872) (lf 16845873339) (lf 15101305045) (lf 141304358904033)) (node (lf 155035032051730) (lf 35738221944865) (lf 486445941139456068) (lf 3326247)) (node (lf 11879620745) (lf 5436465223) (lf 132507057627309) (lf 3211631))) (node (node (node (lf 2582715319200744800263) (lf 126458065109076) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 132504104607889) (lf 999917328870719638) (lf 8523833403)) (node (lf 3556974611) (lf 12953559227) (lf 69825364418639) (lf 9482770504547611443392)) (node (lf 12819030159) (lf 1459221259950268420) (lf 61029808365607) (lf 3277119)) (node (lf 3288703013) (lf 13893165199) (lf 13503521126143398363182) (lf 1179664))) (node (node (node (lf 84122371432583) (lf 131956697071716) (lf 84122371432583) (lf 84122371432583)) (lf 33538661834789) (lf 6376104027) (lf 139105067180221)) (node (lf 47832446984211) (lf 1564735) (lf 140202699579599) (lf 3178765)) (node (lf 1315079681447600132) (lf 127007486173319) (lf 66527500755045) (lf 3260747)) (node (lf 15906349229) (lf 123709085573265) (lf 1974385) (lf 126454038577176))) (node (node (lf 918828891648401540) (lf 34088551759894) (lf 68725987057749) (lf 141304358887647)) (node (lf 12282159239) (lf 140200686117047) (lf 1013431976714764496) (lf 3277083)) (node (lf 56628540137479) (lf 6241755205) (lf 68727060930661) (lf 3211615)) (node (lf 16040468655) (lf 14430150867) (lf 141303419314353) (lf 1490998)))) (node (node (node (node (lf 13221798021) (lf 1736788) (lf 13221798021) (lf 13221798021)) (lf 106114751783057) (lf 51682885648454) (lf 137454121795762)) (node (lf 936845489248256136) (lf 1548349) (lf 139103053717709) (lf 141304224751841)) (node (lf 1794203) (lf 35738154827808) (lf 486445941139210276) (lf 3260715)) (node (lf 1044931881714614408) (lf 7449731143) (lf 139104127393965) (lf 3309935))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 3557187603) (lf 136904298930391) (lf 16980598971)) (node (lf 5704458245) (lf 16980091067) (lf 123710025195735) (lf 3195139)) (node (lf 122058542629006) (lf 125908377182341) (lf 495453140528414758) (lf 3178821)) (node (lf 3020201997) (lf 8781650092566125265038) (lf 132507192058063) (lf 126453501706256))) (node (node (node (lf 9731907717) (lf 131956831289446) (lf 9731907717) (lf 9731907717)) (lf 32988906012708) (lf 8255168603) (lf 1153060609606779068)) (node (lf 10268893331) (lf 69823350956087) (lf 9371954918371161194702) (lf 3326223)) (node (lf 11611185285) (lf 647245) (lf 132506789404901) (lf 3211601)) (node (lf 3288719399) (lf 132505178579089) (lf 62129722695761) (lf 100067638165556))) (node (node (lf 96216999387271) (lf 100617260679318) (lf 12839492374438441861204) (lf 1153061709118554334)) (node (lf 1253401) (lf 12819325111) (lf 1153045214430691536) (lf 3244321)) (node (lf 12282355879) (lf 6241755149) (lf 68727060930605) (lf 3318163)) (node (lf 12819226767) (lf 14430134419) (lf 9445818464107209818288) (lf 125356540198966))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21c61a384af083d 0x21ce40085591005 0x5a60b482cd04d1 0x9a243ac24704f9) (w 0x18bc339487782c6 0x21ee1f6842090f3 0x21f632786070811 0xbee17882fb0365)) (q (w 0x56243fc6070ce5 0x1aec35e88818e06 0x80c0464883800a 0x221e30d854a910b) (w 0x1682444c5a90ce1 0xe34133816502ba 0xfe4207488b8c3a 0x223e3048272911b))) (q (q (w 0x1334448c4c306d9 0x225630784209127 0x196c44bc615081d 0x226e11d82729133) (w 0x10c244ec63b0cb5 0x394006489f81d2 0x228e03488a181be 0x2272389c79d0e25)) (q (w 0x16343f548a58d12 0x6ca453c7ef0fe2 0x14f2177c2ef05f2 0x112440f42f98a06) (w 0x208a454c7cd1056 0x22ae3e6882b0896 0x22b631d868f0cbd 0x22be34a86891035)))) (q (q (q (w 0x22bc43786a11039 0x22c63d38752915f 0x22b2459c63b0cbd 0xc2c0d948b5858a) (w 0x208c223881e916f 0x208c22088209173 0x22f6305841e9177 0x22fe17e82f51011)) (q (w 0x9f2460c3090501 0x18bc33748c38612 0x231e303866e918b 0x18bc33848c9883e) (w 0x233631d865c9197 0x6ca467c2471185 0xb7c33948d182ba 0x12a46ac62f11a7))) (q (q (w 0x1a3445948d78312 0x236e2ab884a91b3 0x9c246ec2250365 0x19820f4c1ed03d2) (w 0x1a2441748df8726 0x238e2c6866291c3 0x1d62378c6c90de1 0x6b41b287210efe)) (q (w 0x239e2e281b291cb 0x98a474c18504fd 0xe9c46448eb8496 0x8cc19243a78742) (w 0x23be162865e91db 0x1c8a478c2fd0655 0x103a391c1ad0d9a 0x61414048f387ee))))) (q (q (q (q (w 0x9f247bc2f511eb 0xb4432f48f9849e 0x23f631f81b291f7 0x1bb244fc4db113d) (w 0x16a433a46ed8f46 0x2406251840e91ff 0x240e24784a106d9 0x6ca379c6cd0de5)) (q (w 0x164c33141c98392 0x110c4104905894a 0x1f642ad87d4920f 0x242e08d80b49213) (w 0x98a486c1870a9d 0x5fc140490f85a2 0x244e18081b29223 0x2456133861d0825))) (q (q (w 0x1f6a48bc6890c49 0xbd413e491988ee 0x8cc352832c9237 0x247e31a8672923b) (w 0x11aa490c61d04fd 0x12441b649238c7a 0x1c8639081ac924b 0x23ea364c1b50d92)) (q (w 0x47c09d4927893a 0x24ae1c5836c9253 0x48e200812308d5 0x1006112815d0349) (w 0x1082496c2330655 0x8640d1492f90fe 0x24ce123890e9263 0x208249ac2cb0659)))) (q (q (q (w 0x240c207493786a6 0x24ee26d882e9273 0x9c249ec62f0ca5 0x7cc191493f85be) (w 0xe342d1494183f2 0x11a623484de9287 0x137e0a081390766 0x1e5a322c6450c3d)) (q (w 0x16dc4a2c3651162 0xd6c1fb8938928f 0x182446949398092 0x12c44a4c93f11a7) (w 0x253631d867e9297 0x168a4a7c7a30d81 0x2546292852903a6 0x254e0e681d30349))) (q (q (w 0xb3c0d949558b46 0x253c3aa4957857a 0x9924a7c365000a 0x8ec12f495991a2) (w 0x25763d1875492b7 0x9924afc6050a31 0x12c420f4961848e 0x47c248846a92c7)) (q (w 0x259e16f831c92cb 0x9c24b4c5990a4d 0x8ec138496b8c1a 0xafc16981b292db) (w 0x2496252892492df 0x50409d82990619 0x1b2e36686ca861b 0x14a40e685f31285)))))) (q (q (q (q (q (w 0x17ce0b28527034a 0x1b36204860b0a2d 0x25c6204832f0a49 0x25ce43b88eb0019) (w 0x107a4bac24d0365 0x18bc327497787da 0x25ee16f896c92f3 0x19fa4bec2ed064d)) (q (w 0x51c276497f89b6 0x260e1d9835a9303 0x26163ff85771005 0x17ec1d5859706d9) (w 0x151431249878c02 0x18040e685f89313 0x26360c387f89317 0x263e2fc898b0b49))) (q (q (w 0x10924c8c6430365 0x19424c9c4b101aa 0x176c32849958afe 0x26664a587f6932f) (w 0xcac4cdc2c705dd 0xf3c277499d865a 0x26861e084f0933f 0x6b24d1c5750c9d)) (q (w 0x1b04361871d8e3a 0x1b0400249a5800a 0xe1c2d246c18d86 0x4f2361c5fb0c02) (w 0x15dc41449a7823a 0xff432249a9904a 0x26ae15486528c8b 0x193a4d6c7230f41)))) (q (q (q (w 0x61c3fb49af86f2 0x26ce0c387de9363 0x62c4dac97504f9 0x26e61238260936f) (w 0x19c24ddc1830365 0x176c19189bd85ae 0x47409549bf840e 0x270e06087e29383)) (q (w 0x193a4e2c3331049 0x8c419149c78aee 0x272e4e187cc9393 0x6c4e6c38d0681) (w 0x274634a882e939f 0x272a4e9c6951015 0x182432749d584aa 0x2766302851693af))) (q (q (w 0x6ca3aac75506c9 0xaec0d949db856a 0x277e4b989dd859a 0x256630b829712b1) (w 0x2786024818313bd 0x278e20486070ca5 0x27964ea89e10fc5 0x13544f3c11f08d5)) (q (w 0x167429349e98c82 0x27ae0e782628b3b 0x20a24f6c69d0c49 0x2cc12949ef8d3a) (w 0x1af436780528167 0x1eda4f8c0050d76 0x134c1b649f3879e 0x27de034812c93eb))))) (q (q (q (q (w 0x149a14ec11d0539 0x182433949f98b36 0x1af435d800493f7 0x1af608d813c8d77) (w 0x108a4fec2f50645 0x12c44bb49ff81aa 0x280e06584249403 0x13b2502c62f138d)) (q (w 0x113c3144a0788ee 0x282e16889729413 0xdb2506c97b0ff5 0x252c4d94a0f823e) (w 0x18ec340494b8fe6 0x28461d5835a9367 0x207a509c23b04e9 0x28343f349e593ca))) (q (q (w 0x28562588171101e 0xe2c50bc48d06d9 0x285a50cc411081e 0xfdc50c4a1b893e) (w 0x1a8450a83530876 0x25243fb4a15830e 0x1a844058171142a 0x23844c4818713ca)) (q (w 0x255c4b949499312 0x252450ac0490306 0x28661fd800c9293 0x2876211860f04e9) (w 0x108a50fc33f0a51 0xc243434a218c1e 0x289621d86289447 0xd6a513c9e50a8a)))) (q (q (q (w 0x32c26f4a298092 0x28ae138827505ae 0x28a2516c11b0251 0x1f345138993126e) (w 0xedc1ad4a27868a 0x289e51387f6945f 0x24e2518c06d0139 0x264249cca290876)) (q (w 0xd940c187590d92 0x18b4329847908e2 0xb5c16e82d90d0e 0xaa42a3817112da) (w 0x2872364c3b3072a 0x1b244248a2981aa 0x5c41a2893906a6 0x1f343fb8a2713ca))) (q (q (w 0x27444058949105a 0x8bc04e46c9944e 0xfec127861e845f 0x252618186869273) (w 0x27840c386c90fc5 0x27460c387f48d93 0xf8a364c6c91311 0x278604c809f00de)) (q (w 0x1a84344894b0fc1 0x110c0b887f10fce 0x252e36485450c52 0x18944a58a151059) (w 0x17404d494b8a8a 0x2856224862893cb 0x1514513c4430c51 0x5c44cc4a338d92))))))) (q (q (q (q (q (q (w 0x61c4a58171141a 0x1a8440549999466 0x26662a289990c4a 0x5c4404823b1455) (w 0x1a240c3894b09c2 0x1894024835b076e 0x252e2a28a331332 0x20b24ccc11f0251)) (q (w 0x184450494b9296 0x21aa506c10f022a 0x16da515c81d0d56 0xfdc2184a35935a) (w 0x28e62168982946f 0x28ee2bf82ad0ca1 0x22c61b288b10eed 0x1a44f24a3d897a))) (q (q (w 0xb5614a82d493cb 0x324a4c6431291 0x290608d8a3f80c2 0x32c09d8a438216) (w 0xedc02483450846 0xfb4024835b0766 0x7ec0464a459042 0x228408d813a948f)) (q (w 0xeac1db89e5001a 0x291436449e58766 0x29261e784f0948b 0x2872517c049145d) (w 0x25b416b81410196 0x292e517834502e2 0x1b242a28a151319 0x20c24c6ca451496)))) (q (q (q (w 0x1b242a2898d142a 0x289c0248983148a 0x13c24c1c6c90a8a 0x29161e7898d8292) (w 0x5243d889e506b5 0x74404c49e58092 0x1ec41138063034a 0x25240d98a2f1492)) (q (w 0x60c4f28a070952 0x28043f986910fde 0x252c23b8547068a 0x15143648a150fca) (w 0x7464c18a330fce 0x1f8434a89630fe5 0x1f9c3f283ed03a2 0x28545198983068a))) (q (q (w 0x277a0e8c5450d92 0x1ad43d8c2c31282 0x12432384e10bae 0x1f944b18a2a8fcb) (w 0x1ec23f2c34507da 0xb044ed47b18092 0x1f943d8880e8fcf 0x1f964a58a3303a2)) (q (w 0x6944a0c24b147d 0x274c3f2498384ca 0x1f943d8880c8fcb 0x1b242a281d1142a) (w 0x1f9650a881e8f63 0x18a24e9c5450d92 0x280441749db920e 0x260a4edc69113b6))))) (q (q (q (q (w 0xa4c0d981cf0396 0x25644ed86b50d0e 0xc3c4b989d30306 0x7441ad83b30f62) (w 0x151402483451466 0x191c36484e10a8e 0x11dc49e41d19296 0x2622364c82f0a8b)) (q (w 0x112c31541d183a2 0x4f41db8a0e8f63 0x208a4a5c8930282 0x7444c4882f0d26) (w 0x260e073827c92e7 0x262630083870bf5 0x274e211860b0a79 0x27a4edc43f0c4d))) (q (q (w 0x16a433749df8106 0x28ae222862693cb 0x1594517c6a90c49 0x292e036812c9467) (w 0x276a526c5cb0365 0x131421749db8d5a 0xff425f842e949f 0x294e07a800c94a3)) (q (w 0x295615b82c70365 0x14fa52bc4cf0d05 0x12413f4a598a06 0x5441344a5b808e) (w 0x297e1da85d494bb 0x29862d985b511c9 0x152a531c60b0a81 0x16a452c4a658a0e)))) (q (q (q (w 0x29a6110832a94cf 0xcac19682f314a9 0x6cc52a897c94d7 0x25f6535822d0442) (w 0x13f2536c6050a79 0x132427e4a6f87aa 0xf5426284fc94e3 0x29ce2bb8650898b)) (q (w 0x29d62d383450aa1 0xc9c196822b05dd 0x29e6041820494ef 0x197c53dc61704c5) (w 0x9ea53ec40908da 0x298c2114a7f8316 0x2a0617b827a94c7 0x4a2541c439146d))) (q (q (w 0x163432e4a85823a 0x7260fa81c8950f 0x722544c03f0a99 0xcb413182690492) (w 0x2a3652e851e9517 0x1544547c6130d01 0x2a4e30d82609523 0x104254ac61b04c9)) (q (w 0xe1c27f4a9787ee 0x1b2e36580049533 0x244a54dc0830281 0x5b41324913860e) (w 0x13f61e084fc953b 0x99254fc1fd04f5 0x131c21849eb93d6 0x5c416b82809543)))))) (q (q (q (q (q (w 0x1792552c6751547 0xa7c52e4aa78b52 0x2aa62d3868694bb 0xc1414081fb0281) (w 0x2ab628185409557 0xcaa557c9910d01 0x11413d4ab185de 0x2ace24a840e808b)) (q (w 0x6ca55ac1f71321 0x152255bc2c90572 0xbd41404ab98a0e 0x1a0c2e289909577) (w 0x25743a04abd8d0a 0x15f44aec33706ca 0x39c4614abf8aee 0x22dc55e4ac1848e))) (q (q (w 0x2b162de89491587 0xb06160822d0659 0x26440d983030d05 0xb145458326958f) (w 0x22161de88849517 0x2ca020c041148d 0x10f454b40b38536 0x23de07b88f68537)) (q (w 0xe9a523c55514cd 0x1b1c00243a7896e 0x1afe35f80048d8f 0x6b2002c6c50009) (w 0x1c6c0d646c58e32 0x6b638f81ac8e33 0xd92122c72b0489 0x1d4c1b2471b8ea2)))) (q (q (q (w 0x1cae3ab83648e3f 0xd923a8c75906c9 0x1dac1fa43658eb6 0x1d5e3b383f48ea7) (w 0xfd23acc76907e9 0x1d941fa475b8eda 0x1d963c3850487eb 0x14123b3c78b0a09)) (q (w 0x1e2428247698f0a 0x14163c185048ed7 0x18e23b6c7a90c71 0x1eac31c47838f5a) (w 0x1b6e3d286da8c73 0x1d1a386c7a50e19 0x1e9436247478f4a 0x1c6e3d2871a8d8b))) (q (q (w 0x14121fac7a507e9 0x1e9c35f45058f4a 0x1c663d387188d7f 0x1da238fc7a70e3d) (w 0x1e8c36947698f4e 0x1b8e3d186e28da7 0x1c42382c7a30e09 0x1e8c3a047118f46)) (q (w 0x1d2e3d1874a8e83 0x1d5a3c2c7a30f19 0x1e8c3b247578f46 0x1c1e3ce87068ecb) (w 0x1d823c3c79d0f35 0x1e7400247618f3a 0x6b63ce81ac800b 0x1b62395c79d0e55))))) (q (q (q (q (w 0x1dfc37346d98efe 0x1be63bf86f88dcf 0x1d0a380c77f0e01 0x1dfc3a647438efe) (w 0x1d8e3bf87628e9b 0x1df23b9c77f0ee5 0x1dfc363477d8efe 0x1d463bf87508d8f)) (q (w 0x1cea3a9c77f0ea5 0x1cf436f473b8e7a 0x1c2e39e870a8dbf 0x1c5a37dc73d0df5) (w 0x1cf436a47178e7a 0x1ba639e86e88dab 0x17ca39ec9b70501 0x15d429545f38ade))) (q (q (w 0x61c2a6477f8caa 0x16a45528a588f13 0x1e360eb865e8f17 0xe3430a879b8b42) (w 0x1e7644c840f082a 0x1e8e0b2824b04c9 0x17ea3d2c91304f9 0xc723d3c5670b7a)) (q (w 0x58c13247a98426 0x200a3d6c2470f57 0x209244cc7ff0ab6 0x156c42f49b78ab6) (w 0x614006485f8aae 0x1e6e3cd865a94cf 0x2a5e2de8567110d 0x2a962de81870a95)))) (q (q (q (w 0x1a0c34281cb1569 0x2ad617e832b064e 0xbcc1954ac989b6 0x15442d386709597) (w 0xcd2566c6130c5a 0x18143274acf8e7e 0x73447e4ad18a32 0x189a47ec6630cbe)) (q (w 0x18ec3414ad38876 0x15d42d385e495ab 0x8ac10f81b295af 0x2b6606686c08457) (w 0x247a56dc2d70645 0xf241b2491f895a 0x2ac08c4add8786 0x2b7e31a866e8157))) (q (q (w 0x15e42f14ae195ba 0x2b7e2568ade95c7 0x2692572c2490539 0xff44b24ae78482) (w 0x2d24b2c63d09a6 0x46c12583ff01e6 0x2bae00286ee95d3 0x2bb63a887930b15)) (q (w 0x334577c24304e5 0x246e07d891a95e3 0x12b42764af3848e 0x136c56a4af588de) (w 0x2be61c885a095ef 0x9ca57dc4d106d9 0x18fc32f4afd8c1e 0x2c060d6872e95ff)))))))) (q (q (q (q (q (q (q (w 0x1f40a04b038566 0x136c17e8ad4960b 0x143724b078d1e 0x2c2e1c8865e9613) (w 0x14f24fac4d913e9 0x9c2586c5030b52 0x1a3c56a4b0f8c12 0x2c4e2ba85e29623)) (q (w 0x2c1258ac2fd0651 0x1b404c4b0581f2 0x13c258cc07d162f 0xe8c2f14b1b8792) (w 0x2b660688ad8963b 0x13c258fc5a90bc5 0x18bc5394b2188ee 0x1b1439682ae9647))) (q (q (w 0x1ac2592c2890e5b 0x2c9e196832305ee 0x2ca62bb847715a1 0x2cae17481ad0e6d) (w 0x2c943274b2d850a 0x741a14b258caa 0x2cc6209838f165f 0x18cc3294b33825a)) (q (w 0x2cde17e8686966b 0x2ce607980f90019 0x19c2529c0fd14a5 0x19d259dc1e103ca) (w 0x162259ec1e103ca 0xdd459fc71b0f1e 0x6ec59f4b418376 0x77c5878b3a967f)))) (q (q (q (w 0x1a6458a4b0f83c2 0xf4c38d875c962b 0x16260dd85888ebb 0x5c19a86cb0e89) (w 0x2d1612382629687 0x253253cc30514f1 0xc2456a4b478d16 0x2d2e3458ad49693)) (q (w 0x2d360f081df04ed 0x18425a7c2870c21 0x6e432a4b518a06 0x160c19886cc96a7) (w 0x2d561518b348d9b 0x1502064cb090191 0x77c52c4b098066 0x140c28c4b5783ca))) (q (q (w 0xe741d1853c96b3 0x2d761628b4496b7 0x1a0a584c0311611 0x2d7e31d830909b6) (w 0x21ba5b0c3750b11 0x16f43004b6389b6 0x2d9e281851696cb 0xf4a5b4c2c51371)) (q (w 0xc925b5c36306c2 0x1a944014b6d85ee 0x147a5b7c8070fea 0x120a5b8c37706fa) (w 0x1cac36087710172 0xb9c3384b738eaa 0x99c30b865e96eb 0x2cfe1be8b3e96ef))))) (q (q (q (q (w 0x16262c487230f29 0x2de616d86370ce5 0x2dee345868f102d 0x2dec40e86a510d5) (w 0x206c34c886e96fb 0x145a5becb7d10d2 0x140c5844b7f86fa 0x2e061fb84129613)) (q (w 0x19ba5c1c5750cb5 0x2e1625984ef0736 0x18425c3c2db0635 0x19263248b898a1e) (w 0x325c5c9d90ca1 0xde41b24b8d803e 0x2d4e0dd8b52971f 0x1a0c34385bd0d71))) (q (q (w 0x2e4e16b86729723 0x2e561a284a90869 0x19c25cbc4b30ce5 0x170c4a64b998c6e) (w 0x2e762ca88cc9737 0x169c4de4b9f859e 0x16fc1a983be937b 0x2e8626c808507b2)) (q (w 0x22ca5d1c4a30f85 0xdd443e4ba58d16 0x8b41944ba786e2 0x2ea634c82fd157a) (w 0x2eae3a887930b0d 0x2e1a5d6c2ab1349 0xb8418e4b878546 0x17040c5854a975f)))) (q (q (q (w 0x2ece3458b9e9763 0x1a0a5dac73705d5 0x18ec3458b9f1226 0x2ee61fb8436976f) (w 0x10225ddcb7911c9 0x18fc3304bbd87de 0x234e4698272977f 0x8b411082fb155d)) (q (w 0xbf43424aaf8d32 0x2f0e31e836c9783 0x19ba11bc2370651 0x1d3c1a74bc58b4e) (w 0x2f261a28434978f 0x15342a481fd0365 0x197c2ca86130c7e 0xe2c1a14bcb8cc6))) (q (q (w 0x245e6c40f0822 0x1024289864e8013 0x25341008ac6979f 0x153a5cfcb9f15aa) (w 0x165432e4bd18b82 0x10425e9c1b312ae 0x2af2495c40f1256 0x12b43a84bd58616)) (q (w 0x12b43aa4bd78966 0x115c25e4bd98966 0x2f6e1688b76897b 0x2f761fb843b081d) (w 0x23325efc0fb1185 0x11b42764be18d12 0x2f961d583e297c7 0x6ca5f3c3cb09e1)))))) (q (q (q (q (q (w 0x992116c22d0442 0x18642a64be98c2e 0x11dc4034beb886e 0x2fbe161826897db) (w 0xc7a5f8c6310c9d 0xb7c4694bf38556 0x2fd610085d291a7 0x2f825fbcad5129a)) (q (w 0xffc0064bf99616 0x263e2e1898e97f7 0x22725fec06f0259 0x2725ffc593093e) (w 0x1a02600c2230106 0x29fa601c5c50616 0x27741314a7f860a 0x301e03e8098980b))) (q (q (w 0xc72604c3af0ba9 0x8740d94c0b96ae 0x17f44a48c0d8452 0x30461c68342981f) (w 0x303a5adcb5b09dd 0xd41a74c0f8b7a 0xcdc3a187929827 0x71400b8c158b0e)) (q (w 0x160c198887c982f 0xb740ba82709833 0x2b640bb82749837 0x3076390871d0d8e) (w 0x307e1cd83970a79 0x159c6074b5b96b6 0x3086034800c981f 0x308e02c805f0019)))) (q (q (q (w 0xc7a612c2390c21 0x5fc13d4c27841e 0x30ae2ba86549853 0x55a616c4d1085d) (w 0x159c5524c2f8382 0x15244b9854a954b 0xaa432849738cca 0x30ce243836c9863)) (q (w 0x11c51c44938926 0x30d622186269473 0x30de00286ef01b5 0x23261cc0d902f9) (w 0x30ee09e813b03fe 0x1a0261ec5a91189 0x1a7c3134c3f8ba6 0x310e34986269883))) (q (q (w 0x2a2a622c5770bc9 0x1a8c32d4c478d4e 0x312e24a84149893 0x2aba626c58d0cb5) (w 0xf45444aaf8b7a 0x313e2258c429513 0x314615485770ca9 0x452629c68f1365)) (q (w 0xecc1ae4c5580ba 0x315e1ff84330862 0x15c62cc0e50225 0xb0417d832698b7) (w 0x43c01d811498bb 0x2a4651c8a908077 0x14a25e7c62f179d 0x1cfc19b4c5f952a))))) (q (q (q (q (w 0x22143434c618d76 0x31962cd866098c7 0xc8a631c61718c5 0x5ac2934c67858e) (w 0x7442a54c698b22 0x141c2934c6b8a92 0x1a442b5862498db 0x31c602e810a98df)) (q (w 0x21d254fc201153d 0x2672022c247008a 0x22b2639c2b70456 0x31aa63ac2cb0946) (w 0x19ba63bc5610a0e 0xe9c1d44c798b5e 0x29de6398a7698f7 0x1a143418a9f1321))) (q (q (w 0x10e44794a9f9226 0x140c2aa851898e7 0x4ce099812698fb 0x31fe23884ab09d9) (w 0x32061558b53063d 0x9cc578817515cd 0x141c30f4ae784ee 0x321603081149907)) (q (w 0x9a4131824b1719 0x32261618c878826 0x1a124cbc9970ce1 0x80c0a04c8b8b8a) (w 0x103a647c685191b 0x6b43b64c91888e 0xf861f084fa8edb 0x19fa649c16504d1)))) (q (q (q (w 0x10f444f4c958b7a 0xb2c331489f87ee 0x24d61198934992f 0x326634c823311e1) (w 0x104a64dc2cb0cbd 0x13743424c9d8a46 0x128c3304c9f8b86 0x18ec164865c9943)) (q (w 0x1c140ac4ca38b36 0x329e31d8926994b 0x300a654c5990cc1 0x1a7c4934cab8c76) (w 0x10c41d98432995b 0x32be031810a8767 0x1042658c68915a9 0xc6a659c40f0716))) (q (q (w 0x1ab43154cb58552 0xb5c1954cb78896 0x11c2184cb9840e 0xee42ea4cbb885e) (w 0x32f62a68549031a 0x188a65fc0f9086d 0x330e21f8cc18d52 0x1a0a662c58d0a4d)) (q (w 0x23525fac67f17ea 0x16c0d14cc78962 0x332e0a2899e9993 0xc8a666c355086d) (w 0x15d46504ccf85de 0x334e11d861099a3 0x232a66ac0e50215 0xb0c6494cd78b52))))))) (q (q (q (q (q (q (w 0x336e119860299b3 0x103a66ec16504c9 0x7d42ff4cdf87f6 0x338e0ec85a299c3) (w 0xc62672c5070a51 0x19042354ce785be 0xebc3424ce98982 0x185432d4ceb875a)) (q (w 0xe0c1c3840d19db 0x26561558994881b 0x8ec677c2df04e5 0x1842679c0d519e3) (w 0x75c2d14cf58c5e 0x33e61fe8cba99ef 0x28267dc5690c51 0x238a67ec3df00de))) (q (q (w 0xebc2fd4cff85a2 0x32ae3458caa9a03 0x14b25cfc68b173d 0x171c2fd4d0382a2) (w 0x3416074810c8b8f 0x1022683c35d085d 0x10f44794d0988ee 0x34361fe84309a17)) (q (w 0x196a687c1870341 0x344631d858d0d16 0x189a689c1eb0b71 0x1a3444e4d158d12) (w 0x61c13f4d17892a 0x346e2b289ec9a33 0x5e25cdc4cb1735 0x5944b04d1d8e26)))) (q (q (q (w 0xd9c1ea898e9a3f 0x225413a498f8d2e 0x2b961818ae49a43 0x10d4218835917f5) (w 0xd6403e88d697f7 0x348e0fb85d491af 0x34960b2824904c1 0x17ea46ec21911b9)) (q (w 0x198c4b785c1043a 0x60c10e81a29a4f 0x34ae1f684229a53 0x34b61be845706c9) (w 0x34be17182e511c9 0x1e22698c4450c45 0x1a6c5644d338a0e 0x6cc4b78bbe9593))) (q (q (w 0x2ec06186ca977f 0x34de23b89e29a6b 0x9ca69cc9131365 0x6ca69dc0d5112a) (w 0x196c0eb8d3d8526 0x1b2c6964d3f8cbe 0x97c3298651002a 0x350e07382809a83)) (q (w 0x194a616c3fd1859 0x11340874d45855a 0x34ce2b18d329a8f 0x1e0a6a4cca50e39) (w 0x21ec69a8d4b88be 0x35361f685390c22 0x11ec6a7c1c10ca9 0x34d436383650e42))))) (q (q (q (q (w 0x353412f80c30176 0x14e4308845f073a 0x353643d83ed1a56 0x353415382a90ed9) (w 0xfb429c861108be 0x174a3b6c87b1a56 0x97a6a6c203077a 0x108a6a7c2ad1a9e)) (q (w 0x354606c8275006a 0x24ba6a9c39706a1 0x18426aac2df0962 0xb5c4c14d578c62) (w 0x23a607e88e89307 0x35660bf83050501 0x1a1c6adc4a90841 0x29960c58a649abb))) (q (q (w 0x10826afc74b0f31 0x187413248c7918e 0x358e0b589f89ac3 0x19826b2c5bd1365) (w 0xc7c2368575053e 0xf3c0a484f10bd2 0x16446b4d678426 0x35a6395875891af)) (q (w 0x18926b5c0070685 0x10da6b6c5710d22 0x310a6b7c6870c2a 0x1a4c3124d71887e) (w 0x18bc258866e9ae7 0x35de2c386509aeb 0x25525e8c18317a1 0x35e62938529071a)))) (q (q (q (w 0x29a26bdc2b51a49 0x317416087e705f6 0x24b617b892c94d3 0x31762a583b506b5) (w 0x35f6075805b0215 0x10926bfc5670345 0x31743c44d818202 0x25ce2de89729b07)) (q (w 0x16826c2c24d04f5 0x2c6a6c3c39303b2 0x18542094d8988ea 0x36362e28ab69b17) (w 0x18c4efc21b13bd 0x36461d684fe9b1f 0x120a6c9c6350c21 0x12c44c04d9586e6))) (q (q (w 0xe5c30389629b2f 0x93414e4d99970a 0x366e1e084ee853b 0x186c2128a75118d) (w 0x12c4140827b0196 0x1a442b2862494eb 0x25ce2b289729b3b 0x367e2c983db0c05)) (q (w 0x36861fb84391565 0x338a6d1c38f0685 0x17845b04ce38726 0x328e3478ca296c3) (w 0x2ab26b2c68b1ac9 0x155c52c4aad8aae 0x2c262ab8b089b4b 0x235a206c3850819)))))) (q (q (q (q (q (w 0x159c69448d781f2 0x2f462b38bd09a53 0x2c32446c48d1119 0x155c5ac4b0d8aaa) (w 0x17862f08b4096b3 0x315a5a0c47b1831 0x18ec5fc4c198016 0x29a634c8a6897f3)) (q (w 0x349a5f9c21117e5 0xd9c1f34c578ace 0xfec00443e787d2 0xfa63448bf88013) (w 0x2e9a366c47b0d99 0x155c3df4ba788f6 0x5745b44bf98f7a 0x11bc23a836496d3))) (q (q (w 0x33fe24e8cfe9a4f 0x198c5bb86151939 0x327616884a30cbe 0x1854209801f1821) (w 0xb4447d8b770cc6 0x361c0964b778946 0x25326d4c6631b4f 0x1a5c1f04dab8d1a)) (q (w 0x36b66558ac687c3 0x1e4a4f6c57113d9 0x33c21147638ec6 0x15c43124daf87e6) (w 0x36ce22884f89b63 0x36d6142828704e1 0x7940f0896b0a7d 0x7c290834292d7)))) (q (q (q (w 0x16c006401f9966 0x36de31d861e8a43 0x36e62ca82cf0cc5 0x1266244849906d9) (w 0x6826ddc0cf0841 0x253a6dec05b030a 0x1ddc25d4dbf868e 0x90c13a47778e3e)) (q (w 0x26bc2044dc181ae 0x5c5d64dc388f6 0x16ea5d6c4090ca6 0x1b840624dc583d6) (w 0x111c08a4dc78d76 0x372e46e832a9b93 0x13746e6c4d506d9 0x37464db88289b9f))) (q (q (w 0x19526e9c0df0019 0x172c3434dd59352 0x57410c8cce9baf 0x9240d982c304d2) (w 0x3766134815d04c6 0x257c5394ddb8586 0x293652685509bbb 0x13e26efc3cf1051)) (q (w 0x1a244a64d919b22 0x35c06c8dc69bc3 0x12743304de381aa 0x379e26384369bcb) (w 0x37a61ed849b09f5 0x37ae22c845d09d5 0x37b60ef81eb0bcd 0x295a63cc60718f1))))) (q (q (q (q (w 0x61c5404def85fa 0x179c0dd8aec9503 0x11743ac4df18bc6 0x37ce15586528eb3) (w 0x34f26fac143184d 0x49c09481ff03aa 0x3720eac13d0276 0x37613982710062)) (q (w 0x19ba0ffc7a30011 0x19c269ec635096a 0x1d3c1a84df7911e 0x12d425b88e49bf3) (w 0xf741eb836c9bf7 0x37f63468b4887bb 0x13b26ffc6190825 0x188a700c4ef06e6))) (q (q (w 0xaa449e4e038d3a 0x381e2b786289c0b 0x3826363871502f9 0x382e3ff85571001) (w 0x3654706c72b0ee1 0x1b1c38a81789c1f 0x1d7410788e49c23 0x384e443827e841f)) (q (w 0x141c0c385630a95 0x385e031819a9c2b 0x6ca70ccd3506c9 0x185c31f827f02fe) (w 0x1c7438881789c37 0x387e25b86749c3b 0x19d2710c43f1881 0xb944b64e238962)))) (q (q (q (w 0x36346294e2582ea 0x68c00c819c98a7 0x389e30b865a9b1b 0x38a60ec81d70259) (w 0x11f2715c9bb0a9d 0x220a716c71b0ede 0x25b2441c25f002a 0x34bc47288cb03d6)) (q (w 0xab4152847b08e6 0x19bc1cc85e29c5f 0xd642a64e318b5e 0x2946e34e338312) (w 0x12bc25587549c6b 0x38e60f285b69c6f 0x9f471dc17f12e9 0x38ec3d24e3d8502))) (q (q (w 0x244c34347a58502 0x8ec06a82729c7f 0x390e01f835a9c83 0x1522722c5630a4d) (w 0xd42723c54b0092 0x32fa724c7550e96 0x7ac0be4cbf86b2 0x39361ad85509c97)) (q (w 0x3112727c0ef04fd 0x2f242a14c458b52 0x39462bf88e49793 0x3482729c3450a9d) (w 0x1b2c6fc4e5581aa 0xa0c1a28a029bf3 0x27fa72bc5511407 0x184272cc2750c1e))))))))) (q (q (q (q (q (q (q (q (w 0x35c2104e5b87e6 0x12c406a88d29cbb 0x39864fd82709cbf 0x2bf606a8afd13fd) (w 0x44a731c9210861 0x91c13d4e6581ce 0x6f40e285189ccf 0x39ae074810a9cd3)) (q (w 0x3112736c0fb0501 0x58c0d04c458aaa 0x3645314e6f80c2 0x51c18e4a638696) (w 0x18c4239864e9ce3 0x3ec49084369ce7 0x39d631786509243 0x298273bc2df19ad))) (q (q (w 0xbd47364e7988e2 0x39ee25884ea9cdb 0x39f62bd857911c9 0xd7273fc0e9021d) (w 0x2dc60e4e818086 0x253a742c0bd1d07 0x8f412f494f816e 0x12cc2d9866e9d0f)) (q (w 0x132421c84f69d13 0x3a3658486c69d17 0x2ef2745c4971d15 0x3c44854e8f88e6) (w 0x3a4e1fd8e91849e 0x2e6274ac34b1559 0x7ac3914e9785b6 0x18c422b864e9d33)))) (q (q (q (w 0x3a76080887a9d37 0x13b4277847115b9 0x33c06986ca9d3f 0x18cc15286509d43) (w 0x3a9628a825e9d47 0x2392753c3750b15 0x51c65a4ea98372 0xac0148e589d57)) (q (w 0x114c4804e5981aa 0x3abe2368db29d5b 0x17a2758c7190e1d 0xb5c18d4eb386e6) (w 0x193c1b985e29d6b 0x15dc2f14eb78afa 0x2a0e07d8a829d73 0x1c82758ceb102f9))) (q (q (w 0x222275dc2e105b6 0x34aa536c5a914da 0xfb46e14ebd9612 0x1a9c24e8c969d7f) (w 0x3b0e0b882769d83 0x14fa762c01d0259 0x16a44f28ec78c0a 0x3b2e030810a9d93)) (q (w 0x2f9a766c4ab11c9 0x12ac1b24be788f2 0x3b4616c871c9d9f 0x14fa531c17714c5) (w 0x372769c1e703de 0x30c3604aeb95d6 0xe8c1cc85e69dab 0x3b660a187a89daf))))) (q (q (q (q (w 0x37f276dc0331c69 0xe742114edd899e 0xd2c2114edf90f6 0x17a2770cea10d96) (w 0xc62771cba70afa 0x3b96122828b050e 0x2d62773c6a3124d 0xacc0ab86110c96)) (q (w 0x39a438487311dca 0xc7418f86c7050a 0xace28181011612 0x192e1988b7f0811) (w 0x2dfe351849d17b5 0x1d5418d81011dbd 0xa8c30884730516 0x1b04390863316aa))) (q (q (w 0x2e405f83ed0d8e 0x3b7e22d861097b7 0x107c772c39f1189 0xd2c75e4ee9896e) (w 0x1cac3b884809d7b 0x3bae1b184808ee3 0x35921f0c4cf07c1 0x18c43294eed8612)) (q (w 0x16143284eef88e6 0x3bce16e8ae69de3 0x3bd6245849b06d9 0x1a9c77bc49d1b65) (w 0x34bc7348ef09df3 0x1a8c67f4efb896a 0x1e3c3198d769dfb 0x3bfe31986509aef)))) (q (q (q (w 0x2072780cabb100d 0x1842781c7f51692 0xb7c3384f058a72 0x3c2616888d89e0f) (w 0x3c2e6fb853b04ed 0xac26e1c6091b85 0x7bc1734b019602 0x24f44628879050a)) (q (w 0x3c3e36382449e1b 0x2ea65d482c71579 0x12dc3178ebf06c9 0x51c2784f11896a) (w 0x3bc61558ef09e27 0x329a5a8cb5106a1 0x1f4c3ee87db0d1a 0x3b743e44ca78f8e))) (q (q (w 0x3c5e34b8db29e2b 0x3c663fb8edd105d 0x184278dcac10fed 0x34f41a88f1d8a6a) (w 0x3bfa78fc36308b6 0xa243084eff8546 0x3b2455188fe9e43 0x3c8e0c7854c9547)) (q (w 0xbb617682f30365 0x1a344934f2584fa 0x3ca631d87fd1e4f 0xf8641483e10f6d) (w 0x178a795c30b1535 0xd92796c397073e 0x19cc1cf8f2f8c6a 0xbd41934f318cea)))))) (q (q (q (q (q (w 0x3cd62d886749e67 0x1c72295c59b0a55 0x3cde43c82ad05ca 0x19ca79cc07d0095) (w 0x217279dc637050a 0x3b763ff884b1dba 0x184279ec7510ed5 0x11cc3aa4f3f8ed6)) (q (w 0x12744114f4188f6 0x3d1624e88109e87 0x3baa743c2a51d0d 0xa243c14eeb86be) (w 0xa3c3084f4788b6 0x5c76d4f4984e2 0xfb443d8409083e 0x166c4898ad49db7))) (q (q (w 0x18ec626865b1006 0x1a34345884e9e97 0x215c3458b489e9b 0x25bc6544f4f8ffe) (w 0xef46a685cb06da 0x4f40a08687023e 0x3d2c34588030612 0x200a654c63b1e9e)) (q (w 0x3d2c34587d901ce 0x1ff2654cf4f1952 0xde42f44f4b9692 0x1dc41be8eb29e9f) (w 0x3d2e7a588529d67 0x3ace76b84571d65 0x3d3e56e8f4f06c9 0x1fd27a8c2f71621)))) (q (q (q (w 0x16f43404f539692 0x3d5e17b86829eab 0x3cfa7accdb30fa5 0x1c22333c6670b52) (w 0x3d5a3a1c3370e86 0x1fcc3ef87e10c76 0x3d5e30985249e7f 0x3d6e3fe86a31005)) (q (w 0x1fcc3f0868f1e7d 0x36ae2e58daa9e7f 0x37e2577c0d715dd 0x9043084f5d802e) (w 0x3d261208f489ebf 0x3c827b0c0171b8d 0x9b43084f218482 0x3d8e0528c3684db))) (q (q (w 0x3d7a7b2cdd3021d 0x5c4ae4f5f8c66 0x3da610383229ecf 0xa027b5c69b1569) (w 0x53418f4f6d81ee 0x3dc616e87209edf 0x2b4452eca5d0ca9 0x3dd616183269ee7)) (q (w 0x1f743ec86971eb1 0x3cfe79f87f09eb3 0x19841c98e290b41 0x1f727bbc12d174a) (w 0x2dfc4014f159e2a 0xb4431d8f7696ff 0xcc477083649eef 0xfb405f84090172))))) (q (q (q (q (w 0x19540de81569ef3 0xbe27bdc5771652 0xcc43bb839d0746 0x3dd27bec3ed0812) (w 0x5e27bac69b05fa 0x1b1c78787150356 0x140c17c853f0696 0x7ac74a8f0e9eff)) (q (w 0x1e847bf85b90356 0x184405f80a71dc2 0x1f4a74ac50307da 0x3dfe3e587dd1eea) (w 0x213a7c0cf7510a1 0x19527c1c69b0d32 0x354470c4f8584ba 0x1f1c684823b0662))) (q (q (w 0x1f7270cc3ed0fb6 0x29527c3c7f30182 0xcac1938f898432 0x3e2e17b869b0657) (w 0x3e3606087df0fd2 0x35427b9c5771ee5 0x1a644144f8f8476 0x3dea7c8c4a9156a)) (q (w 0x20b42bb8b291f0a 0xccc1988e370e0a 0xcce1f68f910812 0x2c727bdcf831569) (w 0x15dc74d87770732 0x1024198882d163b 0xccc25483ed1ef6 0x3e3c69a43339016)))) (q (q (q (w 0x8cc1608ab09ef7 0xccc41742c18d5e 0x3e0e7c28ad08667 0x25727c2ccd910ad) (w 0x7945924f919b12 0x2afc77185e316a6 0x3e44273801712ba 0x12ac2578255157f)) (q (w 0x2c961f68d09002e 0x2d4e0b2856d18bd 0x29a65928a691f09 0x29a65348cd910b5) (w 0x2c941978b5310d5 0x29a4437885d1a12 0x212a534c33307da 0x317e7ba8b2599b2))) (q (q (w 0xccc62f8cd910b9 0x1a645d44a6994d2 0x264414e4ba985fa 0x2c9c10c822511ba) (w 0xde47284b2785fa 0x194c32a81dd0c66 0x3d3a62fc29f14aa 0x2c9c10387c91ef6)) (q (w 0x342427086210646 0x1f643ed82fd07da 0x34245d487d918be 0x2c9e1f687db0f8e) (w 0x34245d48abf0fdd 0x2c9c05f80c10fe2 0x12a41f684af0956 0x3e1c7b587d2957f))))))) (q (q (q (q (q (q (w 0x29a47c38abf0952 0x12a45d44b278666 0xa7c7778c5e99b3 0xcb411282fa98bf) (w 0x1fbc62f8ee3864e 0x10244ff839d19b2 0x3043f887e90d36 0xccc55f8b271f1a)) (q (w 0xcce1f68a691f0e 0x15b40b085910a4d 0x3944428d5c94d3 0x47409e813f0196) (w 0x8c411288dd1322 0x221617e83230432 0x283255fcd4f1105 0x317e2028b27889a))) (q (q (w 0x3d3a106c20d0295 0x97c69a8883036e 0x2ec1f6823b1f1e 0x105c2708c5e99b3) (w 0x113262fc3330c42 0x108c065810f1ed6 0x117c1bc8777073a 0x101420486530caa)) (q (w 0x221414f8621082e 0x2142442c3ed0952 0x317c25488851ed6 0x164429643338666) (w 0x1dfa442c56d02c2 0x20ba3bfca95053e 0x1dfc13443338666 0xcce199880a8eff)))) (q (q (q (w 0x1e923bfc1650efd 0x317e07387a58612 0xc2446186170d05 0x83438e4f6b81ce) (w 0x318c0a0420d8dfe 0x39c18488c3195e 0xd8425d4c639afa 0x1a3c55a4f8586be)) (q (w 0x101477c87e89f1b 0xccc2548f8c9f23 0x3e3646e83228667 0x23727c9c24911b9) (w 0x1a3c4788ee30572 0x372e17d8dca9f2b 0x3e5e66781610349 0xae455b88dd1595))) (q (q (w 0xccc4174acb9e66 0xc2c64543339016 0x16827ccc9571917 0x197c0ae83911b5a) (w 0x18ec6498269119a 0x15d460788009b5b 0x1f243ff8ad11ef2 0x239c3434c0f900e)) (q (w 0x1f22473c6170492 0x3e763ef8f9b8182 0x1f547cfcebd0fad 0x1f8c7d0c0c11a6a) (w 0x3e8e310830f1722 0x1f1c3f680b91dc1 0xfb47bd4fa587da 0x41c72c86c09ef7))))) (q (q (q (q (w 0x3dec3e380b915b2 0x3645a64fa79f3a 0xb74577831d0d82 0x3eae64087209f53) (w 0x239c1314fad905a 0x239e18786210d72 0x6e46a882410e45 0x2bbc18e831b0d82)) (q (w 0xd947d488e705ae 0x12a41b884e71c6e 0x102425584af09c2 0x3c4c3e648e787da) (w 0x209c52c895c9f5f 0x303a7d8c6870b4e 0x3ebc1e088e7168a 0x9a45a9815102ba))) (q (q (w 0xcbc25584af0952 0x1ae41f68409002e 0x239e2708621061e 0x139c71b8fa706c9) (w 0x5c25584af06e2 0x2ec11d8abe981f 0x38643e382a91f1e 0x3e746078f130fb6)) (q (w 0xfb420484ab095e 0x185c6148990981f 0x5c4ae850b1f46 0x3e9270cc37106ca) (w 0x3e8c3098aa51f42 0xdc41b28e19110a 0x188435c8017065e 0x303c1848faf061e)))) (q (q (q (w 0x102425584af0952 0x3eb2552c4e107da 0x5c7d4831b05b2 0xfb420483710ea2) (w 0x61c4ac8fb09c33 0xdc413d817102fe 0x38643fb8eb5048e 0xa7c1b884e71c6e)) (q (w 0x12a455288e71f5e 0x102400b84ab095e 0x2d547d548e787da 0x20b2552cfa912b3) (w 0x1fdc70ccfa912b2 0x1d445608eb5802e 0x12bc1b884e71c6e 0x239c1f684090956))) (q (q (w 0x18e42c286549f43 0x14e43908f670c22 0xb7416c831302fa 0xc1218aef1b82) (w 0x1d443718711018a 0x5c25584af1c6e 0x3e8e19888248487 0x3e9e0b180690041)) (q (w 0x108c7d182431e35 0x13c45a98d470196 0x105c20282551f42 0x1ae41f68409065e) (w 0x3fc18784e10c42 0xc6a7d0c33311ce 0xaa44ac831f03c2 0x1fc27d5c7df100e)))))) (q (q (q (q (q (w 0x3eac7bd8fa912b2 0x318c1f68409002e 0x139c71b83650ea2 0x12ac25784a906e2) (w 0x4524acc3ed0812 0x10143d98063089a 0x378c12184229f53 0xd947d48f7b0487)) (q (w 0x12bc2708621082e 0xfb420480170956 0x19527d4c14901fe 0x1f7c4038fab8552) (w 0x1954189888e9f5b 0x1fc46f18faf9d7e 0xfb42048379002e 0x3ec47d5882c9f63))) (q (q (w 0x10247d483791f5a 0x25642788c6307da 0xccc47384a91f42 0x1b2c015842291cf) (w 0x51c05c8ea1020e 0x90c5524fa187da 0x3e843ed87c91f67 0x12bc71b83650ea2)) (q (w 0xfb420480170956 0x1f6c3bf87d49f6b 0xcbc19883711e26 0x91c4f58a9e9f6f) (w 0x10242548fb71f6a 0x954473833307da 0xfb475a84089f6b 0x18c7d3800c9d6b)))) (q (q (q (w 0x351c3d980df01ca 0x105c2028eb50292 0x102419784e10c42 0x5c70c4eb587da) (w 0x3ad412183ed0812 0x12ac2578e370ea2 0xccc1f68409002e 0x90e7da80ff04aa)) (q (w 0x3866403877f0ffd 0xfb420483791f5d 0x32c70c882d1d6b 0xcc41b884f11a8e) (w 0x188420b84050486 0xccc204832f09c2 0x3ed45608fb507da 0x3e9e304825e8487))) (q (q (w 0x3d7416e82d90ed9 0x1db6211889b04ea 0x3eac3e18caf0196 0x3ec405d8f8f0476) (w 0x5247d483791f5a 0x12bc607895909e2 0xccc1f684090486 0x3e944d587da92b3)) (q (w 0x3c4c3ed4c0f9f42 0x303c1b283711d7e 0x185c316827b030e 0x102400b83090d06) (w 0x90c4ac8f6b07da 0xccc25584af0952 0xfb43b6424391ce 0x33623b6c23b0176))))) (q (q (q (q (w 0xc5e7bd8f4f062e 0x239e3ed89ab0f8d 0x3c4c7d0837106c9 0x25661f68409002e) (w 0x12bc71b87511f65 0x21724d5c0170956 0x9544d583310efe 0x21bc1f68409065e)) (q (w 0x3dec5c78faa8eff 0x21bc404877f0fe6 0x25641f684090486 0x1dfe19984af0956) (w 0x1f744d5c0e71a8d 0x188420b84050486 0x12bc255895909c2 0x1f32121c77f0666))) (q (q (w 0xe743fb877f93fe 0x2e3e1f682430eee 0x3a5434b8ac51001 0x1f2470c89851ee6) (w 0x102419782550ffa 0x9a40ae816507da 0x37e2562c653053e 0x2d5472c8bad1de6)) (q (w 0x303e1f684231be6 0x9dc01a8ae71bf1 0x2b9e60781070626 0x378c21187cd0172) (w 0x3a6c3298df3158a 0x95412183330952 0xd8c1f68409002e 0x2b164168b8f08be)))) (q (q (q (w 0x2e3e08580630f6d 0x9541ce8de30845 0x303e1f68409002e 0xd436282dd04ed) (w 0x33660628dc70dc2 0x143429c87230ecd 0x2bbc6e0861105ba 0x378c2118cd9014e)) (q (w 0x1ddc22f8e9b1be6 0xccc5aa87f7181e 0x102400b82550486 0x20b4607c0ff07da) (w 0x1df45524ac5958a 0x378c25d8eb50ef2 0x10241b0835f002e 0x3864416877987da))) (q (q (w 0x1024198832f04aa 0x37cc5734aa587da 0xe743bb845f1dde 0x1f7405c89ff01aa) (w 0x2b144378809181e 0x5c1218333154a 0x3392552c3ed0812 0x158c4004ac58ac6)) (q (w 0xe741d1852d0a7a 0x54428a87770ffe 0x3bbc304860504be 0x3eb415485750ca6) (w 0x102419782430fbe 0x2b9e1f68333154a 0x353c12f85151105 0x3e3c11d8fab0552)))))))) (q (q (q (q (q (q (q (w 0x303e1f684090176 0xccc5528ae70fc6 0x3eb47d5877895cf 0x10241218ae706f2) (w 0x1de61f68333154a 0x97c44181b70631 0x2b9e29c817c954b 0x1074139827505ba)) (q (w 0xa8415387209b8f 0x1de63bc882c9be7 0xcdc7be88c310c9 0x32c7508d190e8a) (w 0x90c3bb839d0846 0x91c1f68409002e 0x178c42b4e198ef2 0x2a7c71f86970b4e))) (q (q (w 0x18b414f826902ba 0x3afc42e884b0caa 0x3864198837106f2 0x90c2548d1f0f9a) (w 0x1de412383ed0812 0x340b48a9e9c33 0x95406280a31afa 0x20a434b80ff048e)) (q (w 0xe741b286e91046 0x102400b82430952 0x1de47b983ed1c32 0x5c455688268147) (w 0x108c0658d1904fe 0x1de41f682470146 0x2b0442e40a3905e 0x38643bc8d1f0146)))) (q (q (q (w 0x2a7e14f82628147 0x102405183790caa 0x28e3bc824707da 0x3dc560c0f10019) (w 0x91c54f86529c33 0x28e3bc80a308be 0x2a7e3e980c10fd1 0x18247d582a91d49)) (q (w 0xa0a74ac8e70f8e 0x1fb41848187152e 0x3ae417c80cb0fde 0xe741cc83a30846) (w 0xcc474a80c10eee 0x3e1c19984090486 0x2a5e3bc83ed0146 0x14f429685630fad))) (q (q (w 0x97c1ce83a302a2 0x3eac15487770aea 0x1f1c3ea86090c0a 0x1024197824311ce) (w 0x2a5c05183ed0666 0x108c0698c609d4b 0x3a9405c8777073a 0xfb420480170486)) (q (w 0x1e047c24ea5952e 0xd146998fa51d6b 0x108c7508eb49d73 0x3eac3e387eb1d72) (w 0x90c54b8ea506f2 0xfb420480170ef2 0x239a121c0a30666 0xccc121845f1386))))) (q (q (q (q (w 0x3e9c32942438146 0xaa454bc51511cf 0x1fca752c7e31f56 0x90c05184a918c6) (w 0x1d0c0ac42438ef2 0x194c3048d4f04be 0x90c7d582a906f2 0x102400b80a31d4a)) (q (w 0x21da051c33307da 0x5fc121c00d13ba 0x230c13d80f701e2 0x20b23a1c2470612) (w 0x12ac4ac40a38146 0x3c9c4114779895e 0x1de405189598c76 0x3a9641783330f9a))) (q (q (w 0x3ad62b6858d0a59 0x184275cc59906d9 0x108c6e382d90c72 0x378c00180a715de) (w 0x9543238dc7818a 0x12bc3a880170146 0x38dc38886e30956 0xfb419984090662)) (q (w 0x2022779cea501fe 0x3bce7528ef31e36 0x1ffc789c2d11925 0x3c4e78988569e4f) (w 0x17a47898b531f45 0xdc41bc84f1062a 0x5c1978aef12ba 0x71a789c3ed0812)))) (q (q (q (w 0x3364278829f062a 0xde41bd815b04c6 0x8e4120827706e2 0x354401a895d0e0e) (w 0x3c4c0628f610dca 0x3fc12a8de30846 0x3c9c1f68409002e 0xccc25784ab1de6)) (q (w 0x20ba0adcea50146 0x56e0ad80a312b2 0x5020e3c5030a35 0xc2c64743159a9a) (w 0x5fc1828d428dcb 0x1c1e123826312ae 0x56e0518ea502b6 0x36ca4acc7790f99))) (q (q (w 0x105c202849d0d1a 0x256454f84a90c42 0x28c199815b1f0e 0x1b403785a092b3) (w 0x375a647c12d0cc2 0x1c40064cd98616 0x47408d81b300e3 0x371a6ebc12d0252)) (q (w 0xd9437187111ef6 0x12bc1f68e370ea2 0x191c7d18ea58956 0x3fc1f68409002e) (w 0xccc05189590fee 0x1b9415f81b29de7 0x20a43458a87110a 0xc5c3b680cb0c76)))))) (q (q (q (q (q (w 0xdc427887e31f1e 0xcbc32384a91d4a 0x3fc1f68409002e 0x25643fb84ab095e) (w 0x142c19980a302b6 0x3d2438e43179de6 0x82c108850d02fa 0xe8c76b85e305f2)) (q (w 0x17923b6c39d0732 0xb74105896d03d6 0x97c15082a70e3a 0x117c308850d0a22) (w 0x1db611d876d0eee 0xe741d182f902f9 0x18e43bb81ab1e92 0x117e38a861108be))) (q (q (w 0x1db47a68f431165 0x117c288825f053e 0x3e1436080a30c8e 0x1b1c38a8f7b0f02) (w 0x2ec20480171f1e 0xccc3fb823b07da 0x1e047c28337062e 0x5c3f18f7b0e8a)) (q (w 0xc5c1f6815b0812 0x82c2dd43178fee 0x1b94563445f8bc6 0xc5e18b882e8edb) (w 0x47c0d9807506d9 0x24940968129023a 0x18ec66c85c912de 0x3a962548c6292b3)))) (q (q (q (w 0x351a3bcc7790f9a 0x39c779c417080a 0x25bc4594f1389c2 0x3d26346849d1e4f) (w 0x1de47528dfd153d 0x56c05183330952 0x13844d54333862e 0x26ae08d800c8ef3)) (q (w 0x39c0858a4103a9 0x214c24e8a419afa 0xc5c1998f870ef2 0x105c20280a302b6) (w 0x2dca051c4a90c42 0x35405f81071cb2 0xc5e40387db02b7 0x56e3fa815b0f95))) (q (q (w 0x1f34199c0bf1f41 0x11b418b88b502b6 0x11d4272847708ae 0x56e05184af1a4e) (w 0x21dc1618dc71035 0x37c072800d001e 0x188420b88071a8e 0x324c7bb431781fe)) (q (w 0x3c006477985a2 0x56c3bc83169b8f 0x138423683ed080a 0x11d422b875108ee) (w 0x28c69386e90e2e 0x3e645d2415b895e 0x1d0c0ad43178d16 0x1ff47ba87f482b7))))) (q (q (q (q (w 0x3a961f689fe9bfb 0xdb26fecf7f1bfa 0x19404a87b300de 0x196094812d023e) (w 0x1dac04a8b1d042d 0x150c0d48bdb00ce 0xc7c0f0817905d6 0x1ce4032829f0636)) (q (w 0x1b1c36b87250e2a 0x40408180d30d76 0xe5423687c9017e 0x2941d183a50732) (w 0x115c3bb839d1a56 0xfb43bf80a308f6 0x115c3bb839d1bfa 0x3aca032c0a308f6))) (q (q (w 0x1e1c770886908be 0x206c3bd87811e2e 0x188420b8f810976 0x21443ed846d0952) (w 0x115c3b8837306fa 0x3a941ce80bf0172 0x101403288070fb6 0x3ca4032c0a307da)) (q (w 0x2e477085ba8207 0x3acc3c381e5017e 0xdcc3bd87810bc6 0x15d41ce87710976) (w 0x329c3308f4d1d4a 0x11b41f682d111f6 0x191c0ad80a308ae 0x56c03281030c76)))) (q (q (q (w 0x11ec3bc882c80cb 0x28c22b846d0eee 0x46c61d410382b6 0x184031805b001a) (w 0x34ac06583950216 0x19408184a9073a 0x40e151831a80cb 0x2b120adc5770a3d)) (q (w 0x32c695445f82ca 0x1963a180648daf 0x115c23b847b0eed 0x1de6752839d0146) (w 0x3b8c15b82c71b95 0x1f8a163c69b056f 0x86c04c406580ca 0x4b4097896f0ef7))) (q (q (w 0x2623bfc069024e 0x1a3479347878106 0x30ee0c38d4c97b7 0x23d2653c04f020d) (w 0x3b2c00648f581d6 0x28c23b88229b97 0x25647cf8df09bfb 0x1a2c34387d90b4e)) (q (w 0x1f6c5a483090c76 0x138c25480c11a6a 0x12bc6938f7b1f36 0x194051845708ea) (w 0x37f40328255153e 0x1a2c64a880092b3 0x18ec65488031d7a 0x375e4b78dd69953))))))) (q (q (q (q (q (q (w 0x32c6b38f2b0f65 0x3364400834b0846 0x3e543fa8ca91bae 0x3fc1f688070c76) (w 0x18847894ca98046 0x349c7bd8d351952 0x1946fe8959095e 0x32a625480a308da)) (q (w 0x1b46f8c11d0365 0x3ace4b7812d0252 0x3275ec2270131 0x3c4e40d8ee391ee) (w 0x23040a08c3b0d0d 0x30ee07383090d16 0x3d2a78bc63b1692 0x12a43fe863b1876))) (q (q (w 0x37f4654885112b2 0x12ec69a878092b3 0x3dec3ba4c3b88ae 0xfb47c78c3b1dd6) (w 0x37f465489591877 0x1f2a4acc0650146 0x194654c0c1058e 0xf740504dfd92b2)) (q (w 0x341b6807500be 0x47c03e80830366 0x81c3d7811d0236 0x3b5c1098141027a) (w 0x13842548f590612 0x32c06087c9072a 0x1ddc1ce8dfd1a56 0x11b43108417080a)))) (q (q (q (w 0x2564270806508ae 0x1f6a6fec0a308f6 0x1946fe80c11e2a 0x318c3fb4dfd92b2) (w 0x220a631cdfd0952 0xb1c4054dfd8176 0x220a793c9591e2b 0xaa458e8ed70422)) (q (w 0x19263248b8a963b 0x3ca60df81b7012d 0x2c741f086491106 0x30c35d86cf00aa) (w 0x108c12f840701ae 0xe741cc83a50552 0x11ec3bc87771e4e 0x1384051845708da))) (q (q (w 0x8ec1f68f8f12b2 0x18421d2c06518c6 0xe9461d43e195ce 0x318c4ac84e10146) (w 0x5944dc406580ca 0xc1417f81b28147 0x196032882e874b 0x323a3bbc11d1f19)) (q (w 0x98c134861702ca 0x1d0c403477985a2 0xcc74e8c368e87 0x102420f84ed002e) (w 0x25661f6887b014a 0x1d0c45a89330fe9 0x22b23a1c47708da 0x1d0c3f087f10596))))) (q (q (q (q (w 0x1d0e4ac847708da 0x22d63ed89330f91 0xe5c6934ae78f8e 0x2b9c0a3833309de) (w 0x256423b8743083e 0x319a199c06507da 0x30c7b14743844a 0xcce4ea833292b3)) (q (w 0x1f34573c0d510f5 0xcce0328333163b 0x138461dc6211de5 0x194199887b0196) (w 0x30342e285fe8667 0x19741c282bd12ae 0x318e31d85930cb6 0x319e0c080890095))) (q (q (w 0x318c74ecdcf062d 0x137461f4ef38d16 0x23047b58617030e 0x267a61fc3091186) (w 0x73c3314f278292 0x3cae08d81d4839f 0x1fda7a5c9570cbd 0x19443d80cb119e)) (q (w 0x233e0328b1d0fc6 0x3caa58ec0ff1db5 0x184065800d099e 0x11b4065810b00b6) (w 0x2c7443d80cb1876 0x30ee127800c963b 0x233e0328b1d119d 0x208a58ec46d1de5)))) (q (q (q (w 0x3fc4ac4ef38666 0x6dc04b8f6e9e9b 0xe844418055037e 0x101c7a08649072e) (w 0x3d3411d8c0f04be 0x1afc36086d10dfa 0xfb415480a50186 0x97a0dfc03301fe)) (q (w 0x1c821d0c2a702a6 0x3bca368c8830542 0xcda607c8cf1952 0x102474a8fab06f2) (w 0x32a6323825507da 0x256601980c112b1 0x3a5643d83ed083e 0x3cb27a6c8cf00ca))) (q (q (w 0x19247ac81590afe 0x97c23684071e82 0x105c20282a91952 0x8ec26783330c42) (w 0x1d143608ae71de6 0x30c35d87031a6a 0x35c1f6841f0066 0x233c607887b1e9a)) (q (w 0x1b945ed464980ca 0x1f6c3468bdb893a 0x3bcc26780cb0c92 0x1947a68ae710f6) (w 0x303e78a8ef28c93 0x532654c24f1a31 0x133c5ed414d812e 0xb744b64bdb8d1a)))))) (q (q (q (q (q (w 0x20b22ddc5bb1b8a 0x107c06581bf17b6 0x303c43d8ef307da 0x192419988cf00ca) (w 0x91c68c4065905e 0xb74105831c837f 0x25bc54281b28667 0x1e22467c1dd0c93)) (q (w 0x2f6e68c8a858c36 0x2bbc607c1e702f9 0xe5c1b24dc59b82 0x13bc57a8e011d42) (w 0x3bce2588101017e 0x3b6e25884771db5 0x3b6c3ed82c51bb1 0x21ec77987c70f96))) (q (q (w 0xfb403289630962 0x1fd4499881a9bb3 0x20b449987f69db7 0x1dc30b88de9e5b) (w 0x4b4131877902ba 0x2a323bcc87704d2 0x29cc4e3829f080e 0xb043ea87d90aee)) (q (w 0x237e3e987c91a3e 0x16142868b4f055d 0x10244bc893d066e 0x61c13d42af8c5e) (w 0x2d3e4d58128951b 0xabc23682c310ee 0x1cc439f86c10046 0xfb43a8871b0eaa)))) (q (q (q (w 0x2e475f84b7096a 0x376431788df017e 0x3c412148df80ca 0x205401181bf14fe) (w 0x2fc1238ee10d96 0x1f2c3fa8f110172 0x90e03283ed11be 0x5444e3840702b5)) (q (w 0xb0c64982690faa 0x18bc3e982c10fb2 0x3d363bb812891bf 0x9dc23682d70586) (w 0x2fc3658035055e 0x237c06a89ff0172 0x1cc47888dd907da 0x90c38d873f0ea2))) (q (q (w 0x12d43178ebf096e 0x337440942af80ca 0x8e430682771df6 0x2fc3658d51006a) (w 0x1f2c06a89ff0172 0xfb41218f11055e 0x1943178ebf096e 0xabe17787768487)) (q (w 0x1de2121c2430fc5 0x337613186171dce 0x204440d82d11e8a 0x311c3ed4ee79bb6) (w 0x2d744284efb8fa6 0x3c47894b5d8ffa 0x311c40382471e4a 0x3d16134815d02c6))))) (q (q (q (q (w 0x3c0407887ab1e25 0x1f9c403817f048e 0x1eae5ae8f45058a 0x2d766ec82431dcd) (w 0x1fc2773c1851ed9 0x105c5ae87e11f22 0x90c2548dd90c42 0x19ac17283e08487)) (q (w 0x3c321f0c27304ea 0x2fc36087351e82 0x21ec01980a511be 0x107c317866f073e) (w 0x237a5aec3ed00ca 0x237e0328b5d15ce 0x237c3d58ae71df5 0x21d23d5c2431bb2))) (q (q (w 0x21e443d82d70196 0x237e57387f51db6 0x2d764ab83a51221 0x1943d588df0f95) (w 0x1a9c56542438486 0x90e12187e28f57 0x333c0cb88a10215 0xb0c134816302ba)) (q (w 0x3352121c24311bf 0x37c7954acb80b6 0x90e121880a999f 0x350c19181950215) (w 0x1f8a66ac2f501ce 0x89417742438486 0x2ac26ecc327065a 0x376416482b911ba)))) (q (q (q (w 0x17ea558c6a70573 0x1fbc3f588a70ada 0x1c543a68350914f 0x7ac01a8edb82fa) (w 0x108c6fb82770a76 0x7ac76d4efb87da 0x19d4730839f0a76 0xfb420f803305be)) (q (w 0x32780c06510f6 0x38645ae4f0d81ee 0x2d763d68b4513d6 0x3c4e05c80bf0d95) (w 0x143430880a70489 0x101c4ae8b5512f2 0x9163a8862f002e 0x3c4286c7ad0019))) (q (q (w 0x30ba4aec7f701ee 0x140c28d8517002a 0x2772617c7d50fae 0x143408d81291556) (w 0x11b46178f130046 0x12a41f682450812 0x18bc75f84b7096a 0x1941218f110e16)) (q (w 0x1fdc4ae81bf1a3e 0x1de43518a7c8a1b 0x24423bcc2d1093a 0x1f6a4aecee71582) (w 0x218a53ec24716ba 0x30be0df8b5d9266 0x3cb2773c93310b5 0x12dc77d450d8a1a)))))))))) (q (q (q (q (q (w 0x99a77dc06505be 0x3543e64f2b93ba 0x143628682431df6 0x912796c5b10ce1) (w 0x9163178ebf07da 0x29e00180a716a1 0x400a81c706a1 0x347c41280a7018a)) (q (w 0x6fa053c0ff0fee 0x29c2114b5181ce 0x12dc38f87490c5e 0x406240a7896a) (w 0x91405380a501b6 0x3afc25b84b507da 0x3c4437986e90c5e 0x194121850d01fe))) (q (q (w 0x9165a88826814f 0x1bce02d8ccf0019 0x5fc5a8c3a51a85 0x20b438387f69a87) (w 0x42a053c50d014e 0x5c204846d0de6 0x372a379c00f07da 0x1bcc6f147079596)) (q (w 0x2b2c00646f38196 0x3bec25486f29b97 0x29e28680a70486 0xb843768f411759) (w 0x2de4317887901b6 0x21ec1f6841f0066 0x20b41a3850d80ca 0x351c3fb8779048a)))) (q (q (q (w 0x105c2028c37002e 0x107c01980cb0c42 0x21ec05280ff07da 0x1bce68f87f6848b) (w 0x91612180a70489 0xd943bcc0bf1d41 0x18bc75f850d08e6 0x21ec1f680a50812)) (q (w 0x107c462839f00ca 0x145a286c06507da 0x1e2c2818f1f167e 0x3b9c3a783470566) (w 0x2fc7898b5d1e1e 0x2de468f8a7d037e 0x102420f80330196 0xace43d83ed014a))) (q (q (w 0x2dfa325c5030c95 0x192c3ff8165163e 0x12046fc837d06e6 0x1d3c3ba8f1f1dd6) (w 0x201c05f8f131e1e 0xacc1f687c90ffa 0x91420f803316f2 0x21ec1f680a50812)) (q (w 0x90c053850d00ca 0xacc77988b48567 0x29c20f887b0a1a 0x914032824307da) (w 0x2942038bac848b 0x2de4317887905c2 0x21ec1f6841f0066 0x3de2159c0650486))))) (q (q (q (q (w 0x3b9c1a385031b26 0x12061f68d1f185e 0x201c168849d19b9 0x32c7b184810ffa) (w 0x107c00b84070066 0x365c032887b07da 0x5c2038f0f1ec6 0x107c0198b79014a)) (q (w 0x194121887b07da 0x91605382450566 0x912159c16519c9 0x1f8c12180a71e02) (w 0x34cc52f8e14814f 0x60c0c48dd68487 0x12062f6854e848b 0x102423684a91481))) (q (q (w 0x70412f450d87da 0x19c42ed83188f17 0xaa43288a3b1d76 0x3aec46548b58c5e) (w 0x19c471c831894fb 0x14344ea80a696bb 0xf5427d450d8fee 0x25f25d6c6a316ff)) (q (w 0x269c0d94c2f8d5e 0x1ddc09e4cdd874a 0x29543bb4ce594aa 0x1436203850c8eef) (w 0x202a6ebcb3b0631 0x24f414f82a919aa 0x290266ac0a700ca 0x12a466a882d1e86)))) (q (q (q (w 0x143628680650962 0x290635782331339 0x3392286c50d0fed 0x16c42f24aab9556) (w 0x29c28689d499ab 0x297c1828c8c8a1b 0x3d02646c7890a96 0x102405d80c30d82)) (q (w 0x2f6e2b38bda99cb 0x29a61bc033186d 0x3d5a286c50d1d2a 0x3a56626856d0b1a) (w 0x3b9e38c873305cd 0x20a449ac6a51269 0x3bee405882d1de7 0x202a17fc2ff0391))) (q (q (w 0x32e433a4f0f926a 0x32e61cb839f0bce 0x1d34308853906a1 0x9d413987150cd6) (w 0xf8625b841d07c2 0x2c3c0f4814d0639 0xa9c368414d85be 0x5f432586d1954a)) (q (w 0x1b3c3878055029a 0x1b1c1b9837f0dfe 0x1dc436086bb0d7e 0xb7c4bd8ce50186) (w 0x12dc25a84070476 0x3e3c1f0842301ae 0xfb405380650476 0x64b8a1a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289377796),(4,125358822826131),(15,8597155632980245913765),(29,14496768135),(32,113260906021007),(34,104465887043719),(50,567520080482197589),(56,95117554851974),(81,125906699346101),(83,544992735355641908),(85,155037179535383),(89,100067639189659),(100,378330957209452548),(110,84023517582450822507331602),(129,562985691710447648),(145,1126021967399051411),(153,122610311684236),(166,392026390134663607453209853033052555542536),(173,4612194982366663966756),(180,12148121733),(214,220455974060076),(223,127005875413142),(227,468430992873914404),(228,105015844151461),(231,9445872506202152607909),(232,1121523314164293729),(234,122060555894934),(244,30239925592079),(255,118761551470739),(262,980482665629869768148489871384),(263,2271852729299684337512623165022254),(277,106115355779217),(278,132504104681649),(279,8892267487367984693388),(283,9445818439365111021713),(289,9372026980363983577262),(290,139103724863655),(310,4501446951832817950759),(333,118211795779737),(334,1126004373065261239),(343,106115489955995),(345,1044962122512498869),(347,17181958337),(348,17181941953),(352,132506252222645),(355,17114603713),(362,9298023808193998979227),(374,106115691372716),(375,12953575596),(380,495453140528439366),(381,140200686117036),(383,105015642824869),(390,76774980764688875326193806),(394,8855513642150263242902),(395,9408979020803647176885),(405,17181450430),(409,508942495712141344),(434,224306412503116),(464,454899300049502253),(466,12819292332),(467,69824827482127),(473,972895731106570390),(494,123709689569425),(496,314465485176805240298537369606),(499,131956429430928),(500,1148557009912176828),(506,14351972260597132320786),(512,1044941228570157192),(518,9445872495206566863053),(559,127008962543797),(564,9371954918370892693659),(576,72846525433434467273851046),(585,123709890928846),(588,139103322218702),(606,12913288357382778961998),(610,9445818456959042117839),(623,76775054650753708889129102),(638,1153045214564909137),(642,213861857525859),(646,544992735355641910),(656,84122438541444),(661,9335083949869669654692),(674,572025878663045180),(708,307042983687456031321362907180),(718,8560320698774472466596),(733,906210194015852816455990435893),(739,77380144848956864486310063),(752,4575283472122811891761),(761,77682782190775290553606280),(796,14905536733288342437946),(802,1017933926738911410),(804,139102986289324),(805,2454429082587748451402501237252120),(819,1000293939306824141793743487026),(861,213856219611140),(862,122058542596243),(863,216055242866692),(864,218254266122244),(865,633901471333153050184327233708),(866,213858904293420),(867,222652312633348),(868,1143983031339098172),(869,224851335888900),(870,563007134804648013),(872,8194341087530464131050804546256902),(873,3252489),(874,3350793),(875,83018967064646),(876,3318029),(877,3186959),(879,3350799),(881,3252501),(882,1153061707238989974),(883,3318037),(884,3350805),(886,3252503),(888,3318039),(889,15369412662),(892,3318043),(893,3350811),(896,3318049),(898,3252517),(899,10268885138),(901,3350821),(902,3186983),(904,3252519),(905,3285287),(907,3350823),(908,216057927548972),(909,213861052039244),(910,217707194990636),(911,216060075294796),(912,222105241501740),(913,224854020571180),(917,220458121805900),(918,2361457992901419450412),(925,3350847),(926,1040435979809554582),(928,3252549),(929,12953567405),(931,3187015),(933,3252551),(934,3318087),(936,222657145061452),(937,14942268070955837972498),(938,217709342736460),(939,14647120165776485146642),(940,14757823148216879308818),(941,15052948535398095282194),(942,4132476041012858945552),(944,3285329),(945,2990417),(946,218259904036963),(947,224307217989731),(948,216060880781411),(949,222108194734179),(950,1153061707238965398),(952,4575224926977527496780),(953,3318109),(955,106115624190107),(956,1842020082054799383),(957,788209658913456264),(958,3318111),(959,9335043376237914423429),(961,15053110685878018850874),(962,3252585),(963,792729751416569992),(964,1044962122311188663),(965,490925348289396781),(966,9445872513899875238061),(973,77380587633869427754893516),(974,77380587588826833874518229),(977,15369412755),(978,140200014872726),(979,9445881516151260635312),(980,508942496181780497),(981,139103321989303),(982,12282404997),(984,1153058409375604889),(1010,136904768168020),(1011,106115557138606),(1071,1080990362527146085),(1080,463924093772251215),(1081,8855473083358559150134),(1082,104465887043734),(1083,12617949317),(1084,69827377741886),(1085,51682885672982),(1086,563009333223923780),(1087,69825297276990),(1088,1747451633954234372),(1089,30225359338372845508116486),(1090,132506520682669),(1091,1071984270166614182),(1092,572024230469492798),(1093,8855504624503970300085),(1094,139102919524565),(1095,67624126308374),(1096,123710025089228),(1097,15101321420),(1098,51682885394454),(1099,138003475005653),(1100,8855464076159304409142),(1101,34088551882774),(1102,1153061709319864540),(1103,140202162692249),(1104,10268893316),(1105,84122774151309),(1106,1148557009912430812),(1107,633897237842002339431340343348),(1108,119305065365528),(1109,119305065463832),(1110,1148557007965921468),(1111,1157562001888608320),(1112,192970331111500),(1113,1153061709319733436),(1114,14905541237437054328885),(1115,140200551858348),(1116,119307280056404),(1117,119307280056406),(1118,54432134520902),(1119,106115690905654),(1120,140200014823574),(1121,140200014921878),(1122,69827377872990),(1123,572017632124526614),(1124,572017632124526662),(1125,69827377872958),(1126,1153061709319864508),(1127,139102986272815),(1128,102266729513125),(1129,572008834085085206),(1130,572025878461554743),(1131,127008022601863),(1132,1148557008301686972),(1133,8412724170455587283040),(1134,12953534641),(1135,12953493657),(1136,141304224751742),(1137,9445872508951536042172),(1138,3320765255823988736044),(1139,563000534983155748),(1140,118209782366343),(1141,12617949331),(1142,1153054008711561404),(1143,9445872513898734166197),(1144,140754602696880),(1145,120960776331477),(1146,104465886814343),(1147,12953510023),(1148,104465886789779),(1149,1153060609606779061),(1150,9445872497403912134830),(1151,572019281996005438),(1152,139102718173394),(1153,14832804046),(1154,1153060609002676412),(1155,136903761535062),(1156,8855464059666629992472),(1157,115460667523219),(1158,1071984270166769847),(1159,16980025522),(1160,104465886994582),(1161,140200551833772),(1162,8117526766917590098084),(1163,140204713124072),(1164,9297843613625530097688),(1165,118210453495986),(1166,139104395731132),(1167,69825498669118),(1168,999917328065290406),(1169,9335052421375286984858),(1170,16980353230),(1171,1153060609606820021),(1172,122060488753294),(1173,981903480318476494),(1174,1153061708514205879),(1175,572008835561537558),(1176,1044941228167446664),(1177,16980041909),(1178,16980517057),(1179,127007486173270),(1180,1126024165952250003),(1181,14967038078),(1182,69827377725500),(1183,571992890495352870),(1184,815249949113524358),(1185,1135039063399112876),(1186,201766424133708),(1187,33854018585810625662386222),(1188,140203706269883),(1189,1013422079700615318),(1190,1153061709319880926),(1191,27203708975707365537005572),(1192,76171182117838041390874820),(1193,130307698565256),(1194,9298240007367881752712),(1195,139100905971886),(1196,382845004613591063),(1197,32989040255012),(1198,104465886994564),(1199,554002134774620196),(1200,12282405028),(1201,572010484829143110),(1202,16980336855),(1203,571992890495336480),(1204,9335097462319832735908),(1205,3837386668333064380454),(1206,34088551882790),(1207,16980091054),(1208,71335183677961888196108370),(1209,1148554810352263394),(1210,100617327853740),(1211,51682885673030),(1212,69827377856604),(1213,571992890495377446),(1214,140753663172791),(1215,1153061709118554327),(1216,436900847075991577),(1217,100617260572735),(1218,8855464076159572877366),(1219,633898146676441616215547707565),(1220,9445818464106941358256),(1221,9445818464106941382829),(1222,436899746759057425),(1223,77078319244940828349309135),(1224,140204578291884),(1225,4685909891719534927897),(1226,563017031214440493),(1227,38388007008284184792236081),(1228,14765744316),(1229,12953575613),(1230,17181450416),(1231,508960090515308561),(1232,114905475416096),(1233,130300517498972),(1234,2140029502323630850052),(1235,122058542899350),(1236,131956697178221),(1237,10402971780),(1238,201764276387884),(1239,563017029805252677),(1240,15503515702),(1241,1153061709319880894),(1242,855784546192687254),(1243,125352446664809),(1244,103366375415972),(1245,127006076666023),(1246,131404458352762),(1247,58337607344201802940522545),(1248,120958897053836),(1249,12080291865),(1250,125350030385157),(1251,563017031214735452),(1252,106115624304785),(1253,12080840789),(1254,130306356584580),(1255,130306356584585),(1256,1040437078246555702),(1257,4058752127208035762198),(1258,10201243701),(1259,68726725247027),(1260,554002134774620228),(1261,136904298913985),(1262,12685058222),(1263,114360954527880),(1264,72543814246061062355009672),(1265,563000536661000252),(1266,572024230469492830),(1267,1126021967399051474),(1268,140202498285778),(1269,12148162733),(1270,16980582641),(1271,141304224751728),(1272,81073589989720068),(1273,79172421296209),(1274,14967038156),(1275,120958896709765),(1276,9335097462319832473764),(1277,69825297104947),(1278,106115490046128),(1279,391858252256043033),(1280,572010484829167686),(1281,60151070112832410555760727),(1282,572025879736918108),(1283,563003286044188704),(1284,9187523506980572004504),(1285,16980025478),(1286,1769625),(1287,13826097307),(1288,117661771554950),(1289,30240126844950),(1290,136904768659609),(1291,1139532216055480524),(1292,117112149426308),(1293,139103053717710),(1294,391851654179504150),(1295,8560320698775009263749),(1296,47833453846550),(1297,1148555359906676919),(1298,136904768676053),(1299,136904768675993),(1300,391851654179504153),(1301,140754200305877),(1302,14765490323),(1303,136905372795105),(1304,936845491127328910),(1305,136905372786913),(1306,33854018585804027250196524),(1307,999917878962200726),(1308,14966907031),(1309,563017031214342189),(1310,4649007398023202455628),(1311,84122438541446),(1312,16175079617),(1313,85222420037766),(1314,508960090381361169),(1315,572019281996062758),(1316,508960090381090833),(1317,120958896939153),(1318,77077544414117043620905126),(1319,8302007728900404797638),(1320,1013430327178879174),(1321,118209782145156),(1322,12953559214),(1323,1153061709118447806),(1324,495453140528439334),(1325,109413689344135),(1326,815220259279306789),(1327,1144046262788087982),(1328,38387490413869084560539692),(1329,468430991934283783),(1330,8781695141208258961583),(1331,100616522317956),(1332,132506520928429),(1333,140750441865392),(1334,4685981958661636407358),(1335,9445818456959444779215),(1336,1153045214162247888),(1337,563017031214735420),(1338,69822476669742844266422359),(1339,17181450385),(1340,8781474434586324025489),(1341,16845865141),(1342,14905541237436853002284),(1343,127005875388591),(1344,1148544911525994674),(1345,1013431976379195575),(1346,1044962120432017587),(1347,9445872513900143747260),(1348,1044962122310688903),(1349,140754468479157),(1350,127006345191602),(1351,1153061708313157822),(1352,633902377916805766566206816407),(1353,124807187701924),(1354,15235195044),(1355,37782953708079374922121269),(1356,9445800442560801079501),(1357,999903582626168977),(1358,125906229543045),(1359,1008905282778824789),(1360,9408852906269715611798),(1361,55313890842610679671480414),(1362,247607655189311302961954177030),(1363,4685981960860727042096),(1364,1148555358832672879),(1365,999905232900513942),(1366,544992186539229222),(1367,1148550411634352305),(1368,16980385985),(1369,1139534415280120018),(1370,140754602934465),(1371,139101174472878),(1372,1071984270167023814),(1373,106115154362518),(1374,9445881516150320775340),(1375,309515236361306589134762164230),(1376,100615448477828),(1377,9445881516150320742572),(1378,127008962543780),(1379,1153061707238981804),(1380,140202833797313),(1381,1253511),(1382,9261305965378909757502),(1383,1747442840008957956),(1384,4612172464368527310884),(1385,140754200223957),(1386,1153061709319749822),(1387,1076490610653593648),(1388,1787959290313760772),(1389,106115489988671),(1390,1837530776884428881),(1391,69826371133531),(1392,123315119582654135588864081),(1393,4169459613798752714829),(1394,1148555356550946997),(1395,423386199433338905),(1396,14429888659),(1397,212944427136656475319624056836),(1398,37480722248671019093557292),(1399,47832917008403),(1400,34088551653395),(1401,118210453495989),(1402,572010485097603104),(1403,1153061709319692478),(1404,1080994217999442092),(1405,1148540514956067020),(1406,391851654649405465),(1407,1153060607593251003),(1408,4575080794195117850668),(1409,4575067281746565644332),(1410,999917327528108167),(1411,140204712845505),(1412,544992186538844167),(1413,9445872513899875115196),(1414,572019281996062790),(1415,69822679752751),(1416,1148557008100139198),(1417,1067415241476603984),(1418,1148550409084174512),(1419,792728651904958600),(1420,792728651904909447),(1421,508960090381459488),(1422,1148557009375109213),(1423,4685981960860727042128),(1424,563003285440167968),(1425,572025879736918076),(1426,1008912431550595168),(1427,1117015867253227673),(1428,37783101295547713162223652),(1429,4648867771589467684908),(1430,4648867771589669011500),(1431,125358017388685),(1432,1026941675615436941),(1433,1026941675615436988),(1434,68725651243067),(1435,1148555359906676929),(1436,14429642884),(1437,69827176046639),(1438,69825296998447),(1439,37480832969669508069965873),(1440,68726255427661),(1441,378344154771636230),(1442,12617965749),(1443,1148557009375576286),(1444,1153061709319749815),(1445,1148557009375445182),(1446,30239858483222),(1447,120958896619652),(1448,100616858026137),(1449,132506520682677),(1450,68725651284027),(1451,468430992873758767),(1452,544994935452770340),(1453,3837386691975785865248),(1454,7423676388582859890083266424193084),(1455,1153061709319692471),(1456,1639378441399312433),(1457,1135029716073300092),(1458,77380661380308928101482672),(1459,486445941273698372),(1460,1139516820879220909),(1461,1513271053555212304),(1462,9445881489759759950000),(1463,9482446177196128600118),(1464,468429892825489444),(1465,307037240588845604125068541956),(1466,787368252881775604444546121774),(1467,1153060608130326709),(1468,69825297129531),(1469,1157565308946219072),(1470,1157494381789184064),(1471,9445818456959444811983),(1472,120960709206212),(1473,1153060609606778989),(1474,572024229395554336),(1475,572025876515348512),(1476,4501496501875354517541),(1477,4612172464368527114300),(1478,108312969494662),(1479,10268885008),(1480,5172638446277990141194655717916862),(1481,105011884277854),(1482,972895727079120967),(1483,572024229395554366),(1484,69826370846779),(1485,9445881522748665897167),(1486,9445881522748665594029),(1487,1148557009375445173),(1488,1085494518219399313),(1489,995412625301930000),(1490,1148557009375428796),(1491,68725181653069),(1492,140203907596481),(1493,33853944789827131569438764),(1494,9335137992517187502287),(1495,571992890025566240),(1496,8892375605650314944687),(1497,1148557009375109293),(1498,14757962747159199006766),(1499,9408979020803646873781),(1500,999917329072046230),(1501,314465183056012789434441646124),(1502,50583642480708),(1503,1139540462862188716),(1504,1153061708313116865),(1505,139105066926284),(1506,131400163344478),(1507,1837515932202229766),(1508,549710667369743584149977751590),(1509,633901773564580931693564182716),(1510,1026939476592181380),(1511,38388006931716396070641746),(1512,132506654916783),(1513,77380587633869974691815598),(1514,9445881516150320652460),(1515,1824027674583752780),(1516,1783495277937418316),(1517,1085494517078352022),(1518,136903963369685),(1519,140202162446514),(1520,1148557009912430780),(1521,121502545199136),(1522,1080987069898653895),(1523,563003284902903825),(1524,16845807780),(1525,70126220933327874010955926),(1526,9297978721614351212598),(1527,12953493668),(1528,68726725247067),(1529,563012080190726176),(1530,77380661420845722727334094),(1531,77380661434356521609445582),(1532,8486529173794392449040),(1533,8523395679932774531204),(1534,120960037912721),(1535,9445881522748665798861),(1536,1085481871150817420),(1537,1153061709118578863),(1538,12148162734),(1539,792713258406576263),(1540,1144046262788169902),(1541,31435871794158843363450912),(1542,16174760113),(1543,1324114369768120326),(1544,130307430326404),(1545,1468220762757849127),(1546,33853944789819434383802372),(1547,4132561619851005173821),(1548,1035946675980648595),(1549,463906499438460975),(1550,2089231806845254059076751080964100),(1551,468430992672694351),(1552,80274080768134),(1553,9799082121),(1554,98414478770258),(1555,292766964148076561),(1556,104465887019183),(1557,130300517253180),(1558,1148538315999994054),(1559,132506252222647),(1560,563017030878896181),(1561,1013431426489106636),(1562,140754200223897),(1563,2619680866042317520900),(1564,88859811269309688327757847),(1565,100617327526020),(1566,572025879736934494),(1567,77380661375778386613575830),(1568,139104932864216),(1569,140204444491992),(1570,4686036006804967432240),(1571,139103321989301),(1572,9335178533710866424028),(1573,1139534415280120004),(1574,9445872513900143747292),(1575,140204444491929),(1576,4612194980716792520757),(1577,9408979020801700774077),(1578,118757524643973),(1579,9445872508952005894364),(1580,118757524570247),(1581,118757524643975),(1582,70126220951341722831732870),(1583,140200014872729),(1584,3689691126247949647876),(1585,9445881522748665733301),(1586,9335178527112722612397),(1587,891808943554232455),(1588,8892375604550803300525),(1589,9187550532977523703905),(1590,1062977070912282788),(1591,140204444623077),(1592,84122707042437),(1593,123709823836373),(1594,140204712829121),(1595,1121527164602982497),(1596,572019281391935567),(1597,38387453479846891496267846),(1598,508966138433806372),(1599,563003285842878496),(1600,563000535318634528),(1601,1126026915805282482),(1602,14496768133),(1603,8117526774614171492486),(1604,8117526774614507036806),(1605,1153061708514443439),(1606,5152326320672602221560673210777750),(1607,76473782543651419735949457),(1608,1013430876733325465),(1609,15369470133),(1610,9445881521099398504670),(1611,1153060608667254977),(1612,17114734785),(1613,1153060609606779073),(1614,1153060608197435573),(1615,1153061708514320574),(1616,1139548160517644476),(1617,1148557008569901229),(1618,1787984030600568836),(1619,144128933447737351),(1620,127005875159187),(1621,140204713058479),(1622,1139548161390158005),(1623,10268885137),(1624,1148557009912316094),(1625,118761551708365),(1626,562985691710398496),(1627,1121523865665151129),(1628,633883635470893065267063676999),(1629,999917878962176135),(1630,628946084066479763374172848263),(1631,1040453574143393927),(1632,1121528813937500376),(1633,1121528813937500375),(1634,9335137996365948010660),(1635,4686035998007800373303),(1636,1044931881714524295),(1637,508960090515251217),(1638,8191322758109539254407),(1639,122060555886739),(1640,1139548158973935725),(1641,549493036112338997),(1642,4685981960860726591535),(1643,572025879736934462),(1644,1148555359436914863),(1645,9445818463007429755073),(1646,999899734268543126),(1647,120960776315027),(1648,77380144857966262831538351),(1649,138554573168781),(1650,37782068178787747295043590),(1651,571992890830938160),(1652,9408852908469007302810),(1653,1153061706366836926),(1654,1153060608667254995),(1655,571992890495352854),(1656,571992890495377430),(1657,4685864843627626668057),(1658,572025878730129458),(1659,1135039063399170237),(1660,999919528296767623),(1661,16711999704),(1662,1085480221950484616),(1663,9445872508951536083125),(1664,77380144848956864620781744),(1665,1062977070777794597),(1666,118761685459080),(1667,69521425955105635693084806),(1668,563003285440184388),(1669,120960709206169),(1670,999919528296767638),(1671,1044962119425228936),(1672,1148557009375502556),(1673,13503584177088541343783),(1674,140204713124056),(1675,1148557009039925461),(1676,127005875388566),(1677,139104932995303),(1678,1805973140476846086),(1679,15369429173),(1680,423386197419933718),(1681,1144046262788145329),(1682,125906699378869),(1683,1837521980522930254),(1684,132506654728328),(1685,47834460635158),(1686,1837528577726980174),(1687,38386715538020300621275180),(1688,1153058409375604949),(1689,127008962560183),(1690,224855832567814),(1691,563003285440069692),(1692,9445881522748464226476),(1693,423386197889835033),(1694,69826371084375),(1695,9445872513898734149806),(1696,2535603286540910613948541442342918),(1697,100617059401881),(1698,563017029805056045),(1699,9150593984538441097366),(1700,3689610048812018343940),(1701,15053110685878018891834),(1702,131957436235919),(1703,563000534513369133),(1704,391858251249369095),(1705,1468229559052197894),(1706,4685909891719199383574),(1707,563003835598651442),(1708,12282355862),(1709,122601385639958),(1710,77078245444430635421286422),(1711,3006791),(1712,14161453220),(1713,9335097462319832539309),(1714,1148557009375518910),(1715,76473781971626089083576337),(1716,27204004159657838140555282),(1717,125358017388679),(1718,17114800369),(1719,77077802650529023699435670),(1720,140204444491991),(1721,140204444549345),(1722,572025879535558743),(1723,960679253549839124742575448108),(1724,76171182117838041390547080),(1725,125907034923189),(1726,12282175623),(1727,1085494515601817736),(1728,423386198426525721),(1729,70126220951341721757991046),(1730,104466155495590),(1731,131957302001805),(1732,508960089911697440),(1733,138003474981060),(1734,127555161342085),(1735,114360954593425),(1736,1153045214430691535),(1737,572011034853392434),(1738,12839492372788973043793),(1739,4685909894469454929945),(1740,4685909891720273322016),(1741,114905475432480),(1742,140204444623079),(1743,77380587593332632860598448),(1744,139103322169557),(1745,125357547167876),(1746,544996034964398118),(1747,1080994217999433916),(1748,9445872508401713119420),(1749,9408979015306290380975),(1750,9445881522747390525621),(1751,47833453633555),(1752,17181909233),(1753,633900261816965561004399952024),(1754,33539064520742),(1755,1148557008368713906),(1756,9445872508950931742893),(1757,423386199231766547),(1758,1044935729871003783),(1759,255042852133805447216663412740),(1760,47832447107091),(1761,562996688169050163),(1762,10847144930335655092230),(1763,9798991877),(1764,123709353566344),(1765,10268852356),(1766,140202699505868),(1767,17114587340),(1768,131956697145449),(1769,84122774061188),(1770,1080989263283847228),(1771,4686022469615054454831),(1772,17181450428),(1773,1581237),(1774,37783101313563761207377956),(1775,131947905556497),(1776,1148557009912447198),(1777,391843407640846340),(1778,1139548160517742780),(1779,9408852905719624155286),(1780,1153054010859307213),(1781,53332421533776),(1782,508963937866604583),(1783,1153061709118447809),(1784,11678351515),(1785,1819489987679658030),(1786,292766964148019217),(1787,572017629976780822),(1788,3763487110841554223108),(1789,38386900045993434027507756),(1790,30226281707103378047598598),(1791,124809335447748),(1792,53332622811168),(1793,1139547611097530584),(1794,572025878327337013),(1795,16711983320),(1796,3763342978061292322820),(1797,8486529194685113376822),(1798,191870819483724),(1799,37480131907821365780660300),(1800,1992455546985175367684),(1801,8781695141205171814550),(1802,130857387729079),(1803,792724804889419921),(1804,12282159236),(1805,1139548706716352662),(1806,2140065532221906542598),(1807,572017631654699070),(1808,139104932864215),(1809,572017632325853246),(1810,572013781216305199),(1811,1153060608667254963),(1812,15906603181),(1813,8781695141206178611372),(1814,3542193746401240399948),(1815,314474552341826793549437788213),(1816,4686022496006420889679),(1817,1044962122311327879),(1818,234200376306352132),(1819,1783478785128718412),(1820,13503521126143398363185),(1821,100617327837351),(1822,104465886970006),(1823,9408965508355497320620),(1824,391847256133115929),(1825,117661570228361),(1826,1062976521022226596),(1827,1071984270166999175),(1828,3763541157889266212870),(1829,1324119320187691014),(1830,71939609680763667063554182),(1831,968374537145335961),(1832,309519165997544756920166334510),(1833,1071984270166507591),(1834,423386197419933721),(1835,4827785482278566801817606686490711),(1836,391843405828792327),(1837,549493036447842323),(1838,423386199232012307),(1839,4685909891719199383577),(1840,572008833883758630),(1841,8191327264456335212694),(1842,118759537975432),(1843,104465887043750),(1844,468429893160902701),(1845,14429659272),(1846,118210453495974),(1847,1044934630493593733),(1848,436884902143983641),(1849,68726725238869),(1850,69827377856572),(1851,4686036006804967137335),(1852,2576175538225075449395465706487852),(1853,572010485164728400),(1854,34156176249234388490338350),(1855,14497276057),(1856,126457663250575),(1857,2089231806845364757556692634509316),(1858,255033179546553315131432206361),(1859,68723436593188),(1860,572024229798355023),(1861,123709488275664),(1862,122408203811973330150506500),(1863,68725584339012),(1864,14094360723),(1865,14295687315),(1866,9445872508951536042180),(1867,69826370871355),(1868,1842033274382549031),(1869,68726725271643),(1870,9408979020803512828085),(1871,15053106176229332729888),(1872,1842020078028251140),(1873,68726724976693),(1874,391859901523484697),(1875,13429788191944442781740),(1876,27203708975711765798461486),(1877,4612122903329531928601),(1878,76473708684609833808838808),(1879,633900261816965557705730359389),(1880,3763397025106856566790),(1881,139102986289297),(1882,1139543212245418148),(1883,4612235519711716900941),(1884,1139541013222342862),(1885,1819524072808636460),(1886,779202459658715272),(1887,563017029469773901),(1888,139104060448961),(1889,91813382119446),(1890,120959501041797),(1891,554003234286264358),(1892,4685981958661636603942),(1893,10268885125),(1894,240189082819664412155060797484),(1895,15052980065543490486348),(1896,14610114074992051601452),(1897,468430992672546863),(1898,1787975784867184646),(1899,508963938873499696),(1900,508942496181723153),(1901,3763487110843433541638),(1902,9335079391288017813558),(1903,441403896880578610),(1904,123616465476733266517180420),(1905,106115154198660),(1906,572025878461669447),(1907,2361467000100808409132),(1908,572025877991931983),(1909,1567320846489067599),(1910,1148557009375518903),(1911,68725584339004),(1912,563017030409134125),(1913,16980123760),(1914,15101305038),(1915,633901773822803818579901448344),(1916,626472621581253276056335949976),(1917,8322416704),(1918,1139543212245655733),(1919,68726725025851),(1920,36573843389496063555018807),(1921,77380587507742243063070774),(1922,4501469469831491633191),(1923,572024230267854903),(1924,1148557008301686965),(1925,4685936904520669257750),(1926,100615448576132),(1927,16980516928),(1928,15053115190025522962517),(1929,224855832338438),(1930,17114603584),(1931,1148557008100057241),(1932,139103321440310),(1933,140199880499254),(1934,4501505510174121058354),(1935,6612379995671306050116424070217734),(1936,441397847553171511),(1937,8560329705973257527431),(1938,869295345343234198),(1939,508960090515578897),(1940,2951681734118866010120),(1941,99517749117092),(1942,572024230469156911),(1943,1837538475210555468),(1944,15053115172981817532478),(1945,140750441906359),(1946,572019281391763503),(1947,980486899120903332527761449013),(1948,7305658333200229924999),(1949,69825297096763),(1950,3763586205431351590988),(1951,67102024384000181699788852),(1952,1783494178157273166),(1953,16980353120),(1955,15053110685878018875453),(1956,140204712927406),(1957,9445872513898734067886),(1958,120959232622780),(1960,1148557008100139191),(1961,77380661434346623453364278),(1962,9445881521099398504638),(1965,9482765964655509372982),(1967,563003834994483255),(1969,243207575561093124),(1970,118757524553860),(1971,450409445995413573),(1972,106115624304689),(1973,1153061707239055513),(1976,14905261980171605827628),(1977,6678284366765666115676),(1979,1148557008503013557),(1981,1842020082055045173),(1985,4612172464368527310901),(1988,12953559217),(1989,140202833617079),(1991,391858251249393671),(1993,106115020251313),(1994,17114833089),(1995,8560320680631389782152),(1998,819754098429173814),(2003,67623992074276),(2005,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2716915,get4 s2716915 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2716915 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec3178e2f1a81 0x32bc03080769a83 0xb2c714812d0216 0xdbc416880b1d82) (w 0x3504270846d0ee2 0x108c06580d70c96 0x8ec25a84b707c2 0x29c03283ed1f1e)) (q (w 0x38be07f84e10a1a 0x392e4b68e4b0ce9 0x20b44148cb919c9 0x333c5588a4109e6) (w 0x42c5658061001a 0x32c203880b021e 0x38bc4bb8f0110f6 0x29c03283ed1f1e))) (q (q (w 0x3be265cc46d0a1a 0x35043ed8e2f880a 0x108c32580d70f96 0x12a425b83e11d4a) (w 0x8ec0328621082e 0x29c28683ed1f1e 0xe7c67243e189c2 0xdbc449464b918a)) (q (w 0x3bac3ed87711c5e 0x1d3c3ba8f1f0c96 0x8ec31084171ef6 0x25dc27083ed1f1e) (w 0x2b9c78087cb080e 0x29c0328cb907c2 0x12c441143e18a1a 0x25a325c3e100ca)))) (q (q (q (w 0x97a0e1c1c30372 0x1c740a581c31e52 0xe9c17282e309de 0x11d46938f31072e) (w 0x70e37f89770476 0x1540e18d47153d 0x3dec36086bb0d9e 0x21ec06580d70186)) (q (w 0xf843258ae71e02 0x9543108417080a 0x29c03283ed1f1e 0x53436841c38a1a) (w 0x178a0a6c23b05be 0xde40a68efb0cce 0x154198837b06e2 0x12d425b8f1106ca))) (q (q (w 0x304032823b0962 0x1bfc3638f7b0812 0x30c35d86cf0d82 0xfb40e180bb1f1e) (w 0x3cda0a6c0a70a1a 0xe9e43c893d05c6 0xf864058ab11059 0xe4c1b6464b9a8e)) (q (w 0xb2c26684c3025a 0x1f6c717849d1d82 0x101432587d30f96 0xd942818d928c97) (w 0xe5c1b88d53066e 0x32c1d3864b09d6 0x5344bb8f0110f6 0x3dec36087450e9e))))) (q (q (q (q (w 0x30420480bb0186 0x8ec31084170386 0x29c03283ed1f1e 0x8b419440658a1a) (w 0x3ccc7c48a6a814f 0x70e073810e829b 0x27ac4ee83a51851 0x1532116c24704c6)) (q (w 0x152a1d3c56918ba 0x112c087450d94be 0x199e2b78d728c97 0x82368c3071a7d) (w 0x20aa3a7c52d19c6 0x714396477180ca 0x29ae2548aa89127 0x22ca116c22d0fc5))) (q (q (w 0x390c0d148b38d12 0xed40d982291553 0x221c3c4820114be 0x93430d82810ad2) (w 0x15a43124c5d84fe 0x33960b089f89973 0x152a6a0c4b110f5 0x26445724d938b82)) (q (w 0x8740d24ae58366 0x3a962668bac9c5f 0x1e6c32d838709f5 0x3bae31d868d099e) (w 0x313258cc0591631 0x15b42934ef98d46 0xb441344efb8b1a 0x3c462cd81b29e03)))) (q (q (q (w 0x6ca78fc1f50281 0x255c6928a9313f2 0x34960d081a503e6 0x112c64288a10c95) (w 0x33062b88cc08c97 0x374e087803b1ba5 0x271a794c64b0ee1 0x15c471749d993b2)) (q (w 0x3cc623b86529c5f 0x32bc3db814909d9 0x350446f80cb1016 0x3ca441184770962) (w 0x35b423b8dd491bf 0x9a414f882f1046 0x2b92799c7710a16 0x11dc4e34ae593ba))) (q (q (w 0x35b441489a912be 0x3ccc0a8882f1046 0x3ca4285877111be 0x2b2c4a0810a91bf) (w 0xa7c32a494184ca 0x1482799c26912bf 0x9241314f3780c2 0x20b27a2c9dd0366)) (q (w 0x17cc31248df91be 0x2b2c54a800d00c2 0x212c2b781650f46 0x32c0b289409e9f) (w 0x25067a78d41104a 0x14a44a1c9430a4d 0x324c6378a95059a 0x2094417856f02ca)))))) (q (q (q (q (q (w 0x237c3b8864b1282 0x25064e6852691bf 0x31024e6c9dd04d1 0xb7c47f4c418896) (w 0x12c44058829104e 0x196a7a7c7f71046 0x332254cc79b1532 0x186c2a583a703ee)) (q (w 0xb447a282630306 0xfa42d08be083ef 0x3d3c41782d117c3 0x27b46208f0102ba) (w 0x31043508a8a9883 0x2a2e116877111be 0x7de2b4815d03ed 0x2a2a620c4b109d9))) (q (q (w 0x237c780841703ee 0x196429341f78ee2 0x349232cc269152a 0x332679b8a8b82ca) (w 0x1dc40fb856f0f46 0x385c3db41f791be 0x34962d48f0691bf 0x20a470bce771015)) (q (w 0x1fdc7a2c827105a 0x9827a7c6a90d5a 0x3d14161899d1f26 0x3d3c31285710fee) (w 0x6727a2c771045a 0x20a27a7c1830436 0x9a414f882d1646 0x20943b88f451466)))) (q (q (q (w 0x28be2b88a2e9e8b 0x185c52b82d704e5 0x1f3406a82650472 0x295e3fb882f0d26) (w 0x295a7abcd73105d 0x7dc3b8822d1e8a 0x3d1606a8d4094af 0x208c4d484771e65)) (q (w 0x113c3148571105a 0x1dc420b840514ae 0x2cec66a4a5783ee 0x3d6678983649e67) (w 0x27fc7aec0351bf1 0x101c5684f6184ee 0x20b441489a902b6 0x28bc4128a5702a2))) (q (q (w 0x2ca44144ad18ee2 0x3546a0882f1ada 0x1fdc3e6882d1046 0x295c0a88771045a) (w 0x295e41281f715a2 0x29ea568c5711c05 0x31f253dccad05a2 0x9842ba8e0382a2)) (q (w 0x32b416886170cc6 0x209c34f84e11e86 0x27b4414869f1972 0x3db66a0882e995b) (w 0x32b422788231a2a 0x10143fb87cd01aa 0x7dc3b8822d082e 0x149a52bc82514ae))))) (q (q (q (q (w 0xacc65c85f3139e 0xace0b2856f0a0e 0x1fdc4168e77105d 0x1ab441388291016) (w 0x15bc3338a2f0c4a 0x113c34f84050566 0x295c2b786290c4a 0x1dc41168417080a)) (q (w 0x92446841f783ee 0x2774159c26304d2 0x199e1138b188be7 0x234625783470849) (w 0x5ba4e7c57d1ca1 0x7dc3f14a57800e 0x2c6616587e083ef 0x1792656c1eb0ce1))) (q (q (w 0x1a1a728c5e90736 0x1a4c3114f6f8b9e 0x25461a089508c47 0x33025eacbd5158d) (w 0x15bc312444b8896 0x1e8c2b68cc89eeb 0x68c0fc86849993 0xaf44ab8c0d0b8a)) (q (w 0x165417741f99b5a 0x229a192c3250cba 0xafc4b78c0d0b8a 0x146a453c5d70c8e) (w 0x30345544dad84b6 0x2f6c1268887076a 0x375a554c1871a32 0x15dc28b4dd785c2)))) (q (q (q (w 0x3de61548a730c0a 0x15dc7bc84071f55 0x3df606081f69ef3 0x20ba66ac20b19a9) (w 0x1aa44144f7f8c5e 0x7dc1548a729f03 0x3dfe3498f811efe 0x3e060fb82a91645)) (q (w 0x3dfe3b88f7f1059 0x31727c2c5a70a9d 0xb5c66b4f87830e 0x3dfe7bf88249f1b) (w 0x1a1a7c8c5c906b5 0xe9a7c9c1411a9a 0x22ac3144f99830e 0x13840328f7d0ade))) (q (q (w 0x38f61d28e3c9f37 0x8ec16f80d91549 0xaa412a80bb1f3a 0x1dc47cd8f7e9f3b) (w 0x97c28a8faa9eff 0x8ec23b82a91a6e 0x9d41ce8f5c9f37 0x3d761f6842310f6)) (q (w 0x3e7e3fe8cf110a5 0x151442e8f9b1011 0x1a440738f9f0552 0x213a2a2c0cb03ee) (w 0x3d727cfc84b1ef2 0x31444144fa18476 0x20947d1c1f708ee 0x1dc47bf85451f3e))))))) (q (q (q (q (q (q (w 0x11dc702454583ee 0x7dc15486c89c0b 0x221a364cf7f1046 0x61c68c82810cf2) (w 0x26366ef898c9f3f 0x11dc7d18caf0f7a 0x151436486911046 0x208a2a2c7711efe)) (q (w 0x27540fb46c99efe 0x296c00645458a8a 0x15162a2882c94b7 0x113a7d1c5691f3d) (w 0x18a420b840501ce 0xa42a04fa58ade 0xe3403089549f53 0x93c2948527001a))) (q (q (w 0x5844618dbd0c36 0x15bc4178c6f0f4a 0x3dfc3b885451f4a 0x113c0fb86c91c0a) (w 0x15bc3148417080a 0x36f67bf87710a8a 0x38bc2f88c770321 0x1840b381a50342)) (q (w 0x1ad407280df001a 0x642717c56f061e 0x3e960d281a103e6 0x3e947d6c1671141) (w 0x3eb46bc4faf81ca 0x18a40848faf0a0e 0x15bc7bf8e2f0d22 0x1b246de87710a8a)))) (q (q (q (w 0x11dc1a58abe9af3 0x2afe0fb80bb0476 0x2afc06180bb1f41 0xfb46bc87c90846) (w 0x36f415485450a16 0x32c0fb86c90182 0x2afe70288088a8b 0x2afe55f8cc7105d)) (q (w 0x11dc657898d0f6d 0x35e60b88274931b 0x7dc55f86911319 0x1b2406085450f9a) (w 0x20b43b881f71b7a 0x3d3409881288a8b 0x11ec23988e48263 0x1dc4356880a8d93))) (q (q (w 0x1024c6c8230a8a 0x4f409c8231099a 0x244452a87770646 0x202a020c2f51576) (w 0x1d0c71e47778a8a 0xa7c56d474385ea 0x9d40f38b2c957f 0x1f326dece4115b7)) (q (w 0x12c44174e2f81ce 0x1dda7d0c6951eff 0x3db23a1ce2f0e86 0x1dc43bb86950196) (w 0x377c2754e2f931a 0x1aac7d08477171e 0x3db64c687710eee 0x12c41e7814b140d))))) (q (q (q (q (w 0x36435f86fd09d6 0x12c405d80c31a82 0x38bc7b687c90fba 0x7dc23b87431052) (w 0x1aac34a898d0a8a 0x151641687710eee 0x151237ec1451491 0x36122a2c1f70182)) (q (w 0x3daa190c8dd0642 0xc0c4d34743899e 0x263618282828eef 0x390a4d3c1870486) (w 0x3dc7cc4a4987aa 0x1dc42a28db09b0b 0x1f647c087dc9c5f 0x192c3ea4f6b8c96))) (q (q (w 0x192c3e54f6b9ed6 0x15a4315464b9ed6 0x3dd4717864a9ed7 0x1f32325c5450ee2) (w 0x192e32585450e86 0x1f246788f811f39 0x3ca40fb87d90fba 0x1f3462787708e87)) (q (w 0x38bc325880b0e86 0x13e2325cf7d105a 0x47c0934743899e 0x39c4888c3e9e53) (w 0x381461fc82f0612 0x15140fb88230f9a 0x3df4325880b1c5e 0x208c7cd87f69c5f)))) (q (q (q (w 0x3dd44124f6d83ee 0x15143b88f6d1f03 0x20b44058e2f0c96 0x38be45586268c97) (w 0x1dc42a28f6d80ca 0x3e6e65c88269f33 0x8ec67a88f1105d 0xfb4119897d0fee)) (q (w 0x35d2478cf9b0a06 0xadc417497d8b52 0x3e6c478882912fa 0x192c2a281f71f32) (w 0x36340b7464b8ee2 0x7dc060864a91e3 0x31be637882e8c97 0x3e02315c56f0c55))) (q (q (w 0x20b432587710a8a 0x192e1a58dbe8a8b 0x3e1267ac1771349 0x5243d44dbf868a) (w 0x3e1610d81b28f53 0x14ec7254f99844e 0x28064bd8a010cea 0x13ba725c6c71d75)) (q (w 0x8c44fe4f9d8786 0x3dc616c8f709f43 0x3eb62e5830b1365 0x3ebe77c86131df5) (w 0x31247d781611c35 0x86447e4c498b1a 0x114622884fe9c37 0x186c1268d930365)))))) (q (q (q (q (q (w 0xdb27d8c3a50506 0x3ed61ea8fb387b6 0x15143b8869f1045 0x151425888e09f6f) (w 0x1dc2470c7711f6e 0x209a4f7c54513de 0x1dfc4504fb99f0e 0x238443d4fbb80c6)) (q (w 0x1a2420b8fb89f7b 0x19d27dcc7710a8a 0x35f4006824f1306 0x23847dc85a91d96) (w 0x1a7441487f70f9a 0x3ef406585450ee2 0x1dc42a28689105e 0x260e678880a91c3))) (q (q (w 0x32c4f787a9171d 0x238416f8fb71f7a 0x1514350880b0f9a 0x1514344882f0ee2) (w 0x23860fb80c10ee2 0x27be5e8896f1795 0x15143b889ed1051 0x3ede1088e1c9797)) (q (w 0x23840328f7d1c5d 0x3c9c5c74f7d8ee2 0x189c227887b0196 0x23843b88417080a) (w 0x3df425884e11796 0x138461f844e9797 0x1fdc71789ed0c4e 0x1dc40328417080a)))) (q (q (q (w 0x30fe5e588e10a8a 0x10143138f19089d 0x197a717c0ff082e 0x2f2c7174f7d92de) (w 0x30fc2a2877111c2 0x1dc44708f9a987f 0x3e6e5e5882e9c5f 0x7340e98a4511bd)) (q (w 0x197c32e8be108da 0x3dd431d896f0322 0x290a46fcd6d1052 0x1e6c1c981270266) (w 0xdb2521cacb0cb6 0x135426e8a43094a 0x2b2c46f830b1962 0x1f347ba8d6d0c76))) (q (q (w 0x3db4717852f1f36 0x9ac47087710a8a 0xb5c7204771987e 0x2b9c254882f15aa) (w 0x7dc5e58c3f0ee2 0x202a2a2c8e10a8a 0x1c1a047718572 0x290e0fa88fc91bf)) (q (w 0x2f2e21080cb1545 0x2b5261fcca305f5 0x328e31d86810772 0x1dc2658c1fd0501) (w 0x20ac3b8c80b0d42 0x3db62e5854a9c5f 0x339446e89bb0339 0x3e6e2838d7b02ca))))) (q (q (q (q (w 0x21ec6a3c0cb1a8d 0x208c2588417080a 0x1a3c41786a70ee2 0x25c23b8c2b90f9a) (w 0x238c543846d0c26 0x14342a648e38b1a 0x2da4176827a8a1b 0x27924b8c247030e)) (q (w 0xbbc0534b698c0a 0x386e70d8328814f 0x154c4398f9b1131 0xbd40c38a749f73) (w 0x3efe4e187709f7b 0x25c42588ae716dd 0x191c2ad885f109e 0x1a9471780650ee2))) (q (q (w 0x2dbe7df82b90d4e 0x2c9657384b11649 0x3f0642b855910a9 0x2c947dc80a312e2) (w 0x1943b88fbf16de 0xae435386a51c5e 0xae4347882e8ee3 0x3efc162877092e3)) (q (w 0x26ec7b6477192e2 0x1dc440549718366 0x2c9623684088ee3 0x6ca5b7c4910cbd) (w 0x2ec43318e2f8b2a 0x3db632f86130c7e 0x153c7d880f706b5 0x3ee64b7818b1d4a)))) (q (q (q (w 0x34e214ec29d0365 0x3efe4b782d30b8a 0x18ec4668c0312dd 0x5c46df4c038b1a) (w 0x22de18188b69f87 0x25bc16985c11f71 0x3f1660188089f73 0x31b27e3c3a50281)) (q (w 0x172c69c4c6d8abe 0x3f2e2e989b29f93 0x1cf25a4c4a91691 0x1b1c6f94fcd874a) (w 0x3c4631f8f109f9f 0x19842cd83a50539 0x1664252865a853b 0x3f4e1ba8aec9fa3))) (q (q (w 0x198a3cdc3870f35 0x3c464b7865f1e22 0x196a7e5cca31f95 0x167c331479b8f36) (w 0x26327eac96f0366 0x73c4fc498d8316 0x19b42f341cf8b36 0x3f5e1058df293f3)) (q (w 0x288a7ecc5cb14c9 0xc5618480e7062a 0x3f327edc149063d 0x15327eec507039e) (w 0x80c7264fdf86ae 0x3d1a044c08b0112 0x1a345cd408b8c9a 0x193634d8dee8407)))))))) (q (q (q (q (q (q (q (w 0x2e7a5cdc6a31b3d 0x6ec2c44b9f89b6 0x2a9e2ac8aa68b13 0x318a496c6991259) (w 0x1a2c7df4c638d16 0x37be2b18f9a9b3f 0x222601c68b1805 0x5d44b5408983f6)) (q (w 0x25ae0018dc483f7 0x229a6e2c2e31731 0x159c55448a78d16 0x27be2b389ee9553) (w 0x3042726c2d111d5 0x104c2918c87000e 0x98c30b86610c3a 0x148e16882690946))) (q (q (w 0x2dda643c69f1455 0x110473f4b77993a 0x229e16888a6993b 0x3dca14ec96f0539) (w 0x36ac69f4f478ab6 0xc0c5e94dab95aa 0x3e6e23688fa9ee7 0x3efe31d830b1ee5)) (q (w 0x20ba7e9cfd30bcd 0x15544704fe1922e 0x3f962a985449fc7 0x38ba7f0c7711fc2) (w 0x25bc32f86630c7e 0x105c2028a089c5f 0x1dc407f8fe79fca 0x18fc67281b29fd3)))) (q (q (q (w 0x189214ec29d0c26 0x1dc47f28fe90d3e 0x3fae1a0852c9fd3 0xa740b0859b094a) (w 0x209c0d78555104a 0x39c7658f871c7a 0x1f342a289ed1052 0x19947f28417080a)) (q (w 0x3f843fb87711fd2 0x18f42448a989c7b 0x32360c38c8c8913 0x2e72765c6170505) (w 0x1ddc37281b312de 0x7142f24b9d8d16 0xe9454d8cdc9fd3 0x357e6af85b69537))) (q (q (w 0x18ec7d68f731ac9 0x2c2c4664f738d16 0x13741858f6e9617 0x3fb602e810c9edf) (w 0x3d82186cf1f0619 0x2bbc1f680bf01aa 0x1dc47f286249e3f 0x3fbe0658b8e9ec3)) (q (w 0x208c4148d410f52 0x3d8434e8e3d05be 0x1dc44e58e3d9fc2 0x1a7c7f287b09ec3) (w 0x1ec64e587711ec2 0x1dc24e5cfe70ee1 0x1ec24e5c9cb1c7a 0x1c8a3d8c9cb14f6))))) (q (q (q (q (w 0xaca4e5c2110416 0x1ec44154a7b92ae 0x38f6704897a8f63 0x12c4210895912c5) (w 0x3f0c33a495987da 0x3d8625889631cc2 0x2c962c68b250cc1 0x9f27f0c2df1ec1)) (q (w 0x3f844ac4fe58c36 0x3f9e032855307da 0x8041a286d70e79 0x154c0c58a650a9a) (w 0x3c7a36bc50700ca 0x20ba78fcae7096e 0x261c4b84ff19dda 0x152426a8987981a))) (q (q (w 0x35942de8c950606 0x1e9a7f9c63b0d16 0xc0c60681b30b2a 0x20bc3458d651956) (w 0x32c1a28d2a9957 0x154c0c38fb10f12 0x155c4324ff580ca 0x155c4134ff790ba)) (q (w 0x3fee3d880651ff3 0x21327feccab104a 0x3f9c41148db91b6 0xa0c16b86749fff) (w 0x15342a7861b0b4e 0x258c21083450196 0xfb43f490018962 0x3ffc0c380650aa6)))) (q (q (q (w 0x1024696851c9fff 0x9741b286050662 0x34f433a8e1f0ce2 0x382458781eb19ce) (w 0x3e3c57780c31a6a 0x3f9c3fe82df12f6 0x1fa228ec52f07da 0x1ffa70fc7df1fc2)) (q (w 0x387c28e884b1fc2 0x3ffc032855307da 0x14763d887711ffa 0x1f3462b859516a1) (w 0x1a8c27080c11e86 0x2d4628e87e3030e 0x315c0ee85950c91 0x2bbc0618e091e86))) (q (q (w 0x1fdc16f897b1f1e 0x1a8c270852f07da 0x1dc47fe8b510a3a 0x14764128ffb0fc6) (w 0x97c3b3808b19a5 0x202411d8f7b0812 0x22e29783ed1fea 0x3f844b18c370841)) (q (w 0x77471e4b518962 0x2d443fe8bbf1f1e 0x30c060840908da 0xfb40458ff50176) (w 0x3394297850b0ee2 0x14941978c6d02a2 0x154c2838ff30b1a 0x387a045c7b100ca)))))) (q (q (q (q (q (w 0x3fcc04587f31fea 0x141c672877107da 0x1ec403285530a3a 0x163424e8c568117) (w 0x14740458b518d46 0x1f746a1829c8117 0x1024060846d1a22 0xfb46728525065e)) (q (w 0x1ec42c680650aa6 0x350e0738fe4986f 0x2c9270fcc030fb9 0xc14442896f065e) (w 0x30470f8d43074a 0x14741f68c370c26 0x21c47bd8d26986f 0x11b468888651012))) (q (q (w 0x22c28e83ed0812 0x2ec0618fce9a87 0x8ec7c78c1b04be 0x20261f688651012) (w 0x233414f895b1f89 0x3ad40a888090d16 0x14742c68d43065e 0x214a404c7710116)) (q (w 0x147461b88091806 0x81c4d086029013 0x229c46649a1863e 0x142c40487f30d16) (w 0x107a404c51d0b1a 0x256441145318a62 0x7ac70448a784d6 0xb7c4bd86750a66)))) (q (q (q (w 0x258c4ac88d30066 0x1dc403283ed0962 0x3f3c5524c038f62 0x25ec11d8f8f02ea) (w 0x300c42687fd05be 0xfb405d80c3114e 0x2024045851d0a16 0x2192045c7e30ee2)) (q (w 0x127468848099b3e 0x229e045851d105e 0x3a546be80e11719 0x1a8c24e8faf1892) (w 0x3e3c5524c038f9a 0x1fdc552c2df0476 0x304471829f1806 0x1dc41f688a70176))) (q (q (w 0x142c3d880650aa6 0x1f8c04586a30a3a 0xee4233836c8117 0x1a2c5db8c631a72) (w 0x14247fb8db71766 0x37e2233c2471fe2 0x27fc08384af1cb2 0x2fc0a38ae701aa)) (q (w 0x318228ec3ed0172 0xac28e83710aae 0x3544ff810709e2 0x5c03280b9028e) (w 0x1f5a1b8c3ed0812 0x7e228ec7d50aae 0x5242548bf900c6 0x18041e084f109d6))))) (q (q (q (q (w 0x147453d821d0b8a 0x236c7058b1d06e2 0x119c6558ff70d16 0x1ec43b880650aa6) (w 0xfb480041f98116 0x61c3d880650aa6 0x1fda1b8c1f91046 0x1942a983ed1fc2)) (q (w 0xdc441187b10ee2 0x24cc045437183f2 0x35046a3851c88cf 0x236c2338e0b1e8a) (w 0x101420b81f906e2 0x7e63d880650c42 0x184c19782d11649 0x7e40b28efb1d6a))) (q (q (w 0x6ca0fcc08b07da 0x20921b8c95715fe 0x292430044679ff2 0x8742e08d291c56) (w 0x236e1b888a78362 0x119c53d81af114d 0x1ec40328553082e 0x33fc0fc86a30116)) (q (w 0x22e04581f90d46 0x25c20fcc85f1f81 0x244c13d861b049a 0x3744032485f830e) (w 0x90a453c08b0f62 0x3f6414e48e38402 0x1fbc2ac87ec9493 0x1b5c42f824295cf)))) (q (q (q (w 0x141c67280650aa6 0x22c3d880650aa6 0x22c4144243914e 0x217e2ac88268daf) (w 0x19412186d78dae 0x156442742438f62 0xa844414aff909a 0xcdc5de4b1d8352)) (q (w 0x2c963c1836108de 0x1d143b38cd3163a 0x3f8411d8f8f1ef6 0x191c05d80c30fee) (w 0x142c032855307da 0x1ec43b88243114e 0x2ece3f188230a5e 0x14a43c1850119a5))) (q (q (w 0xcbc630815106c2 0x37cc2048aa504be 0xfb44388c1b1a4e 0x8ec58e80650aa6) (w 0x2ec06186c70a16 0xb7c2588a008f07 0x1e0c3b38cd3164a 0x2c7435f87450e1e)) (q (w 0x142c05d80c31ef6 0x2bfc1f6823b1f1e 0x90c5d98ae710e6 0x1ec43b880650c8e) (w 0x20a23c1c8a70116 0x233c71e485f90be 0x1fdc7c78f43105e 0x14bc3c184e107da))))))) (q (q (q (q (q (q (w 0x141c121855319ca 0x30c05d8771114e 0x3d22121c7b100ca 0x1e0c12189710362) (w 0x154c453850719ca 0x90e3f187b100ca 0x20a23b8c0cb19e1 0x90c42f47838ab2)) (q (w 0x22e3d8808b00ca 0x324c32c86571f35 0x141c29383ed0812 0x5943d880650aa6) (w 0x229c045845f065e 0x22e3d880650dae 0x242a121cfb91ed9 0x116420f465787f6))) (q (q (w 0x19663a687511aa6 0x116436bc0d30841 0x19661e187510cb2 0xc6a3d8c4a30cbd) (w 0x1a7c69848a79d76 0x1ec614f87b0919f 0x325a485c3fb1201 0x3bb441f4a018946)) (q (w 0x1e3444e4aa59072 0x884194478d8c76 0x13ba110c2cb1c5e 0x1a2c429489d9b32) (w 0x3f5c18e4aff8d46 0x2ece75d8b258636 0x47c09783dd0135 0x2ede0428140825f)))) (q (q (q (w 0x2140a083ad013d 0x7040db85e897f3 0xc9c521832c9807 0x28262b48a089487) (w 0x30de0c38fa318b9 0x6746c681d302dd 0x6b60d68bb482df 0x39120e9c1f50365)) (q (w 0x1a7c65c41f58a0e 0x31260c38d82976b 0x4b4330801d1b15 0x32e262ec4951b4e) (w 0x84475d4c638d42 0x3b2c4de854a9927 0x165433086130c5a 0x17c3bf49bd9f62))) (q (q (w 0x59c50f477f9c32 0x221c5014c978a0e 0x19bc16b85a70a9e 0x12c4800860710fe) (w 0x197c7528bc29407 0x36ca5e1c49d120a 0x343a655c36d0986 0x3c400683a502be)) (q (w 0x238c70a4cff81ee 0x252c1c6841291c7 0x186c30e8e270f12 0xb4c4b783a5131a) (w 0x2141b64d0f892a 0x3d243c68fc89a83 0x32aa6a1c4950d1a 0x12643518c570b26))))) (q (q (q (q (w 0x4be034812e9957 0x324e18d8c93063d 0x12d41f8863508c1 0x1a342678daa9a8f) (w 0x69c6f94d538c76 0x1b1c5d9cbb31926 0x35f602c8f389927 0x360e489824d0505)) (q (w 0xb5c2a8861b04f5 0x231c43f83450b4e 0x2bf26ccc421084a 0x3546fb85a71ca6) (w 0x38226d5c0d51d86 0x3f0c4634db387e6 0x36ca6dbc9931a42 0x34ec690842105ca))) (q (q (w 0x3546db4db381aa 0x37c409f4db78962 0xebc1d682051c3f 0x1bc35283e31c57) (w 0x38f604c809f1c36 0x3916258887f1ec1 0x9d4729c0350849 0x30e44bd4eb581b2)) (q (w 0x128c7be4c3999e2 0xeac1ee83e49d87 0x17342a843e58706 0x3d160c18e2e9df7) (w 0x17b40cf8e430a9d 0x159c27d8bad0bea 0xdb46068b9a8bdb 0x18fc31e854b0b7e)))) (q (q (q (w 0x15422fac5670c26 0xf944dd836d075e 0x36a427d82d30706 0x17b452b835a87cb) (w 0x159c27d8481175a 0x18f41f284128903 0x1e6c15f86130c2a 0xf9624a84fb1b52)) (q (w 0x17d43fb8fb90cbd 0x142c1f285671e8a 0x17b624a84a9082e 0x34cc62480471919) (w 0xdb252bc5630a0e 0xce42a6854b076a 0x18fc31e84131376 0x2e6e2b185070c2a))) (q (q (w 0x1fda121c2430ffd 0x90a1f2c3e514ae 0x17b41f2856716a2 0x12a43328417092a) (w 0x114c251879c8487 0x3dc50845ed882e 0x8742e08fb10c02 0x3db44f78e2f05a6)) (q (w 0x170625181870ace 0x158c64b8e191fb9 0x1ff425185c10bda 0x395a121c4170486) (w 0x184c30b862d178a 0xa0a3cec62d1726 0xe4c20981330c3a 0x1e741d2865b071a)))))) (q (q (q (q (q (w 0x130c6d4836d05a6 0xf943fb89b1099a 0x27be24a8665082e 0x38541a285a71191) (w 0x12545cd48c99a66 0x34cc51c8d0e9423 0x19941f285630fee 0x141c0e78a110cbe)) (q (w 0x12544f784170ac6 0x3a944488480839f 0x196c2c9865f05a6 0x2d4420b84950bea) (w 0x73e24a81cf1e8a 0x1ff42e088c90bd9 0x73e1218417039e 0x2632121c33906d9))) (q (q (w 0xe1c1c48e270266 0x3f446d4896f08a2 0x1334261879d06da 0x61c20b8ef70952) (w 0x4cc7528caa8267 0x1fe4419849d082e 0x2eca099c08b039e 0x365c2778e010cb2)) (q (w 0x280c2b185ec839f 0x73a1c4c4e1030e 0xe243fa8803028e 0x280a1c4c4b10a5e) (w 0x8740b743e5830e 0x38bc7a2858d02df 0xe242b384a318ae 0x62c78843898266)))) (q (q (q (w 0x51c25881ce88a3 0x32c1698fcc839f 0x12063ce8d990cbe 0xf92266c1470635) (w 0x73c41c85ed8ace 0x4cc1c487f9101a 0x324a099c52f0116 0x2dc05e80d30202)) (q (w 0xe261a18d8a839f 0x369c09680751bca 0x17d64b7864918ba 0x17d40d7877f1535) (w 0x12740a185f58f6e 0x105c33284a914ae 0x73c65386c68cb3 0x2dc05e85f51766))) (q (q (w 0x196441484a9093a 0x105c33284a914ae 0x13cc2fa46599016 0xfac1a28ab31a66) (w 0x4040a18421084a 0xac21244f3893a 0x2f40e786c7020e 0x13cc4148bb3016e)) (q (w 0x1adc3fb86591016 0x207a0e7c1330cca 0x73e0e784f38116 0x31244b780f71379) (w 0x114c48086191b26 0x105c0c385670946 0x1a8c7ad808b1066 0x73e09981cf0bae))))) (q (q (q (q (w 0x152c4b785eb0cc1 0x3ab430a86191b26 0x1adc2f687f68beb 0x4cc0e7866509c2) (w 0x36a42cd8a108267 0x4ca0e7cec10cbe 0x4c455d42b98572 0x1ff416584a3030e)) (q (w 0xae4353808b1066 0x38a417641318266 0x61c3ce8a751942 0x1fdc25182cb0962) (w 0xae47de87f88573 0x1f8c099808b0262 0x4ce06a89828263 0x128c31e83f913cd))) (q (q (w 0x315c0c1816e8573 0x159c3518b511c5e 0x4c409987e282df 0x166e1658e1a8267) (w 0x20ca2f6c49d0d4e 0xfac4c985ed1d5a 0x105c7048f8f006a 0x8ec06a82750116)) (q (w 0x2f472082e505ae 0x1a9c0e745ed816e 0x17b20e7c4a30596 0x4c609881330a5e) (w 0x3546908e531b65 0x4c609887e28267 0x37fc13d801b19fd 0x386407b83a70c36)))) (q (q (q (w 0x1ff43128c37030e 0xe9e2b488cf082e 0xd142d389b10a9d 0xe9c2588425118e) (w 0x30dc31243a78ad2 0x32c3fb86598ad2 0x128c0988417074e 0x61c5018832874f)) (q (w 0x22c1d387f9176a 0x1eda1d3c1310ad2 0x318c4054891933e 0x4c406a8cf11193) (w 0x2dbc1b64131874e 0x4c609887e2874f 0x27dc647806f0711 0x354a1c4c4a3025a))) (q (q (w 0xb7470448cf892a 0x214a4c1ce4104ea 0x20ba0e7cc75039e 0x350c3fb498d8262) (w 0x3eb476149bd931a 0x48c1b649e78c76 0x26f64de88228247 0x27be2518d53105d)) (q (w 0x172c041821b0409 0xb5c0a187bb1d66 0x35413a81711c82 0x39647044a038476) (w 0xb745018a11820e 0x214c4088e4104ea 0x26f406a823b13de 0x128c05b80bd0a5e))))))))) (q (q (q (q (q (q (q (q (w 0x73e09881cf0262 0x20fc419849d1aa5 0x73e098808b039e 0x5be0e784a302dd) (w 0x2bfc0b789e710a5 0x24120b7c131039e 0x34ec1b687f91b3e 0x80c16b84a90982)) (q (w 0x20cc31d8d65192a 0x73c57f816f107e 0x260a0b7c1310116 0x73e11d80d51aa2) (w 0x86c041830b0409 0x3acc4c1c5cb0306 0x154c5248dd0937b 0x26f431d87b71ace))) (q (q (w 0x20a463a880b0946 0x73a4f7c98d02de 0x114c3fb890107d6 0x202c270852f082e) (w 0x5bc05b80bd18ea 0x20ac4f781cf931a 0x17d42e044f389e6 0x13842518567030e)) (q (w 0x5be279841702de 0x73a2e0c39716e5 0x2a943fc416f82de 0x325416b84a91a76) (w 0x20fc31d868b1aca 0x22c27985d702de 0x13746f0416f8262 0x1a244f341cf8b92)))) (q (q (q (w 0xe9a279c16f131a 0x3eb40e7896f07d2 0x13cc41f86890c76 0x4c60b781310116) (w 0x1f8a0b7c5a71445 0x6c04d41cf8262 0x38221a1c343003a 0x339c4bd80d90416)) (q (w 0x33b420943a799e2 0x1082279c383070e 0x263625a85f587e2 0x27be38e87111871) (w 0x31a501c1cf0f99 0x97a51cc6bb0dc2 0x3972524ca39002a 0xfcc2104a5787e6))) (q (q (w 0x258a53aca391ec6 0x21fc33a81711b7e 0x2a9616f84b1127e 0x32a257fc4a31379) (w 0x61c55d4b5181c2 0x541d34b6f81ce 0x33c406b823b04be 0x2e4e04588b8874f)) (q (w 0x32140064bb5821e 0x2b2c5c98bb501be 0x22347d94b939406 0x111c24a84ff1b22) (w 0x8ec5244bb58d46 0x18fc2ca80a6978b 0x36a2053c65f0cc6 0x11443ce4c378946))))) (q (q (q (q (w 0x114625884a30cbe 0xafc240c9bb0901 0x184c77d479d85a6 0x13cc3cd8be513c2) (w 0x3acc4ef821b0106 0x1e743d989bb00c6 0x128c61b82bf05a6 0x1adc29783a71e4e)) (q (w 0x30e625884e1061e 0x200c11d83a113dd 0xb4c4b7848103ba 0x14bc2518c37057e) (w 0x12c461c885716f2 0xafe270830f0d6e 0x128c258879d08a1 0x2f942e6854e88a3))) (q (q (w 0x3acc4ef84f307c6 0x1ecc2b1824500c6 0xe9c79384a308a2 0x91625884e10a5e) (w 0x200c1d3c2df1c89 0xafc122856307ca 0x916270830f0d6e 0x205a15fc0e71181)) (q (w 0x170c2fd445198ea 0x34442c6856d1436 0xdb424688ac8903 0x13ce2e285c3156e) (w 0xbf42798dcf0d09 0x322c76144f397fe 0x18ec5ff8dcf0bf7 0x22b6279880a8f3b)))) (q (q (q (w 0x29e16584a3014d 0x2fe409c84690281 0x5445ac44698106 0x2f96651836c93df) (w 0xbbc30b815d04c1 0xb1411988ed064a 0xdb41818c9e864b 0xbec62948ed97a6)) (q (w 0x72c2ff42fb8592 0x34fa5e9c3ad0b2a 0x326a5fcc63b0616 0x18f41214c378946) (w 0x253261ccc4d1d2a 0x2f4e2e18d3917a6 0x30e2626c4c11929 0x171c0d94c539436))) (q (q (w 0x184c31f8ce5181a 0x2b0a2e3c56d0b1a 0xfe42608ce9052a 0xdb424a878d11b2) (w 0x1e6231fc82f17fe 0x2fe434247998e22 0x2fe6101882e9587 0x2cbe2098b2f024d)) (q (w 0x22322e3c5c71871 0x10341b64c39888e 0x125422384ff0912 0x12262238d90881b) (w 0x17340c683570aa1 0x59430b8260831b 0x2b521abc2c511de 0xb5c20983eb1ab6)))))) (q (q (q (q (q (w 0x10321f5c0d51c82 0x2aca206c4950912 0x23be24a879b0c2a 0xbee11982fb16d9) (w 0xc5c645848d11d9 0x2ffc31d87ed1b9e 0x123426a831691db 0xc5e7df8c9f06da)) (q (w 0x183c5b6c3a11c39 0x317602b800c98af 0xd4218bcbff062d 0x14ec0f5839f1abe) (w 0x19d44fd827112c6 0x355416f80d910fe 0x96c5ac4c858962 0x2c62646c31f0b12))) (q (q (w 0x295c51c4b1985a2 0x326e5bb87f29927 0x23fc4f2828f05cd 0x2e0e3168b829953) (w 0x2f2e4f286071795 0x16a45538ea70bcd 0x27945c18aa69957 0x328430a8b309707)) (q (w 0x128c598cda7025a 0x8447b84ce98596 0x1b1a676c31f0636 0x343e6f98cff817a) (w 0x1084067891f05c2 0x128c7bb4d3987e2 0x120e70684829a87 0x369c6504d5396e2)))) (q (q (q (w 0xd1c17c4d558946 0x28642094d5b8b56 0x1a404f834300ae 0x88c600808300de) (w 0xd0e3e284a31d66 0xf7c600c3d906d9 0x13bc0a487c50686 0xfe408f8b2e87bf)) (q (w 0xf7e25183df06d2 0x32a2597c4b11139 0x32a676488ff03ce 0x16de33781ef0b6d) (w 0x39226afc60710fe 0x364620f84210066 0x13ca111c22308d1 0x16a469e44698d4a))) (q (q (w 0x33a649a8ce889e7 0x7840db82d91349 0x97c18f831b002a 0x18ec4174d998476) (w 0x202c6cc829f0cbe 0x11b452b823b1d6a 0x3a743f14d9989da 0x36644178bff1b53)) (q (w 0x3666276846d19d2 0x36646d9c68b105d 0x197c14f8a489b33 0x378631d823b0116) (w 0x5241ef83c10685 0x128c6f04343903a 0x295c674834301fe 0xd0e11d8eb51b32))))) (q (q (q (q (w 0x20bc5ff84a31b51 0x3aca1a1cdb30686 0x321440543df9b1e 0xd0e2eb8ce90686) (w 0x1ecc6e78fbb1739 0x128c3c68b9d98be 0x1e326c7c68b17fe 0x1ffc42e8c5f0d16)) (q (w 0x140c5ad871a98bf 0x2d626cccd950ede 0xc7412b8b570b12 0x1fdc13e82d70636) (w 0x18440658239047a 0x36641f8845b0842 0x175c04586470a06 0x95e2778e0109da))) (q (q (w 0x2f6c43288091749 0x2e741e284828b13 0x191c3458bff0f1a 0x13bc417846d0116) (w 0x1fda3c6ce0109da 0x107c06583450b12 0x95c3c683f10842 0x202c276846d18be)) (q (w 0x20ba12bcce90686 0x202c12b81491b1e 0x1f8a12bcce90686 0x95c41785899e36) (w 0x309c5b542578686 0x1bc438c87611be6 0x36a375c6eb0dde 0xb8401986eb014a)))) (q (q (q (w 0xfc448f8421083e 0x3fc4058b790906 0x13b4277889d0bae 0x148c3f140339c02) (w 0x22c323803301b7 0xce12b834319d2 0x5243fb80e7171d 0xcc375c80b04af)) (q (w 0x1eda019cce90686 0x20a41e7834387be 0x13bc1e0803307bf 0x1082377c4ed08da) (w 0xf3c24183f11fde 0x2922378c8290786 0xb443f1823b1d6a 0x22c3db8389053e))) (q (q (w 0x202c0a480ff14ae 0x1bac377803319d2 0x336a019cce90dde 0x60c55b43898d4a) (w 0x202a375cf970346 0x1bbe2b6858d0712 0x1d866888c85105d 0xf7c377c6ef0bae)) (q (w 0x13bc27683c108da 0x2e8c11a848087bf 0x32144178db31a22 0x175c49a880b0292) (w 0x120601983df0c8e 0x4a45168071055d 0x1c61658acb025a 0x3407281811af9))))))) (q (q (q (q (q (q (w 0xeb41d58069199e 0x20c10d89e10132 0xd0c3db80631d66 0x128c038880b0292) (w 0xcc27083df0902 0x39c6ac829c855f 0x1fdc378856d053b 0x13bc2768e0108da)) (q (w 0xabc019808b0c8e 0x202c25180708067 0xce157803304ae 0x158c03182310dd5) (w 0xabe6ed880a80e3 0xae41b643ad8fc6 0xc6c16b8c9f0903 0x1a2c5ff8ba5053e))) (q (q (w 0xb7416c8eb08dd7 0x2072378c89b04ea 0x12c43238b7d115a 0xa7c4d0478d8bae) (w 0x34443458a8708da 0x2f02404c58d0c76 0x11a47a948ad8d1e 0x2022234c4a90d16)) (q (w 0x1a2c2fd49a18ada 0x32c6bc45fb8c76 0x15425b5c2051493 0x3e544054b8f8c26) (w 0x1afc38b896a973b 0x3e3c2dd87970f42 0x145c0aa860b0a06 0x120c1bb837d1aa6)))) (q (q (q (w 0x120c1be85e3104a 0x22c32386eb1052 0x12ac25784b10952 0x13c42368b9d0066) (w 0xc2c5b5814082ab 0x1edc1b68eb3010a 0x17a415c85a7040e 0x359c1b7837d0bc6)) (q (w 0x5544d088290906 0x22c32384f108da 0xcc25584af0952 0x55611d8b9d0c76) (w 0xc6c16b8c9f06d9 0x12343d8868b17fe 0xcc254868b0dd6 0x33b215ccb9d0c76))) (q (q (w 0xf2419987511be6 0x12bc0aa82b91052 0x5565ce80330956 0xae601984a90bf5) (w 0x27840a08a491c55 0x6bc18580830436 0x1edc1a18eb300c6 0x5540a482b90946)) (q (w 0xcc25484e10476 0x12c441780db173a 0x3c5c3fb41558066 0x20bc01984a902aa) (w 0x1142019c0330962 0x19943238b7d0f3a 0x178c1be848282ab 0x2f405b86ca8573))))) (q (q (q (q (w 0x114663a880a8687 0x128c480888b0829 0xcc3e6448d88a6 0x10841f88d948b77) (w 0x3c12375c4ef09da 0x359c2dc89d30832 0x12bc255863913e2 0x1b1c3cb876f0dd6)) (q (w 0x396470486bf0d76 0x2f405b82dd05b2 0x354720810704ea 0x199404586470b76) (w 0x16e6228823b0c76 0x16e431cc1470f99 0x32822dcc03308a2 0x1bae168848d891a))) (q (q (w 0x1e5e0088a570191 0x105c2fd86eb0fdd 0x12a431d84e10c42 0x3540838e590f2e) (w 0x22c01985b90b76 0xae615c84f08bf7 0x17ec2eb86eb0fc5 0x18ec2708621082e)) (q (w 0x12322fdc5b90066 0x350c25182d11a22 0x16e42fd81470f8e 0x188420b863b08a2) (w 0x107a246c03309c2 0xfc422d8d3d1e3a 0x8ec50187d70906 0x2274045864704aa)))) (q (q (q (w 0x1f742588e0109da 0xc922dcc033091a 0x148c3e343258d4a 0x17022dcc0330b72) (w 0x13bc2768e0107e2 0x145a2e0c4250842 0x220c1bb8d2d0a6e 0x6a414284f10572)) (q (w 0x1d545be82e90792 0x1b2c19481e70e66 0x9d416b86bf0d82 0x8ec72080b711ba) (w 0x280c3f9811d10ca 0x128c1658ddb0252 0x12c425784ab103a 0x41c72c80110b82))) (q (q (w 0x22c32385b901aa 0x29a0d4c48d0066 0x191c40e85b996fa 0x14ec05e8df88b83) (w 0x21aa2fdc035073e 0x17ec463881d0b72 0x3542128a570c8e 0x191c5be8c9a8b73)) (q (w 0x357c3cc817c8dd7 0x1bac463839f0a76 0x109401a84210b72 0xdf41b2439f81aa) (w 0x2b741a384eb0bc6 0x280c463834310ca 0xfc401a82550bf6 0x35469084250842)))))) (q (q (q (q (q (w 0x376c3f945fb94ae 0x1d3438a46eb903a 0x31e44f28eda8f2f 0x181c1cf85fb0dd6) (w 0x109421081e7006a 0x12340198d3b1a42 0x38f21cfc5bb01aa 0x164333807d02e2)) (q (w 0x3904006827505ae 0x28b411889f70476 0x1f1437582cb0946 0x5141cf84b1103a) (w 0x13840d485bb01aa 0x397c41741a9891a 0x12340d485bb073f 0x14e461282828353))) (q (q (w 0x8e4441448d82e2 0x177410882831b4a 0xa7c4b7831f02fe 0x182c20c853c8bf7) (w 0xfcc05e89f08833 0x10941a58421020e 0xfc405e8b728dd7 0x1e7670084ed0842)) (q (w 0xb9c39980bd0d7d 0x34c0678611047a 0x108420f81ef0a6a 0xfc422d891f1a7a) (w 0x38042e0889d1c1e 0x191c04584ef09da 0x1ec60d485bb08a2 0x205c17a82cb1e99)))) (q (q (q (w 0x11b40d487f70f62 0x34f438f47b189da 0x1f1e65485a90e66 0x1f1411882cb0645) (w 0x268640e88bf1203 0x1ec41e183cf0f8e 0x11440d484ef1c02 0x280c41347b18fc6)) (q (w 0x1fda3d8c7b10066 0x328c6e647c78352 0xa7c26682d715aa 0x16ec3458bff174a) (w 0xf14015879c93e3 0x13bc3758107084a 0xfc45ad8e0e8f3b 0x27c44144a498c16))) (q (q (w 0x295e3d884ed08da 0x2b5620f83f11c1d 0x27dc00681851af9 0x114c3db890b0bf6) (w 0x123418484e10c42 0x106c1848e0f08b6 0x22c20b8647068a 0x18ec6b3846d0066)) (q (w 0x33c06980cb0786 0xf0c7008ad50b76 0x13b46b386eb0f8e 0x191c04585bb09de) (w 0x1f8c3d88a570c76 0x15b42c685fc891b 0x18441038c8d104a 0xb842d38535063e))))) (q (q (q (q (w 0x2de448f8d3d1a72 0x106c06983c1105e 0x38043ce8e0f08b6 0x191c045834709de) (w 0x14d641485bb09da 0x383c22d89e5105d 0x2924438841f0a6a 0x13bc700808b0c8e)) (q (w 0x1ec424687e309da 0x116e0198a03104e 0x12365bd8b491005 0x14d625584af0905) (w 0x18ec51188ad0fe9 0x12ac25782b88bf7 0x2f405b8ee08573 0x12ac56e82b88dd7))) (q (q (w 0x169c15cc4190dd6 0x191c234848d0bf6 0x16ec25481a90116 0x12362e0886a88d3) (w 0xdf42f482cb1ed1 0x22c32384f10a6a 0x240229ac4b1117e 0x22fc2468535079e)) (q (w 0x191c79f8469103a 0x116c25884a90352 0x20a425189f088d3 0x3dfc22d446988d2) (w 0x288c3fb446988d2 0xae42d3863b0952 0x6a42dd845b08d2 0x29e215cc6470116)))) (q (q (q (w 0xae47bf446982fe 0x280c41387e308b6 0xd142a142b98066 0xae629182b888b7) (w 0x145c0a8832f1229 0x140c330857516b2 0x170670c81be8a6b 0x16ec15c814708a1)) (q (w 0x24747d087c08bf7 0x51c40586eb8596 0x1f1c2dd82b9028a 0x1f1445f89c88f3b) (w 0x34723d8c2cb1796 0x231c59e87370062 0x16a45c18ca91d92 0x1ec440e86b70946))) (q (q (w 0x18842fd879d0bae 0x5140a381a909c2 0x17ee3e385bb0572 0x191c3758b7d1e05) (w 0x1ed43bf8f928dd7 0x18ec7a883090946 0x12c437585d71342 0xb2c7d046eb8952)) (q (w 0x1bac2fd88150f7e 0x51c0d480331406 0x1f1c2dd82b9028a 0x3c3c3c140338a46) (w 0x280c3eb41a98066 0x374403888908573 0xcc779885f0066 0x3dfc0d489350572)))))))) (q (q (q (q (q (q (q (w 0x1232038c80b1f2a 0x34820d4c0330ab2 0x35401985590b72 0x18042d38d3c891b) (w 0x13b470083c10906 0x6a4258889d09de 0x22c32382330d4a 0x12320d4c0330aa6)) (q (w 0x21ac57388730962 0x73c01985590352 0x6a663a807101fe 0x20043f685ed10c9) (w 0x73c3108c750352 0x12320d4c07101fe 0x156440b878d02aa 0x6a43f088150fea))) (q (q (w 0xcc03880ff039e 0x2024297846680e3 0x55603880330aa6 0x6a6019852f10be) (w 0xcc2a9880908cd 0x366c300448d80e2 0xb5c254831d040e 0x12342de8d65192a)) (q (w 0x1c401985530d16 0x217c019448d8c76 0x37441ef87f68b73 0x374401943df8066) (w 0x336425186488b77 0x16ec2838ce50c76 0xcc2a983df0952 0x6a415c848d0b72)))) (q (q (q (w 0x3fdc6428e0a8353 0x1fda15cc5590a5e 0x13b41e0846d0dde 0x1c415c8f7f09de) (w 0xae601987830066 0x2a9441743df8352 0x1fdc01985530476 0x6a40198467091b)) (q (w 0x321443245ed80e2 0x2e6c65045fb9002 0x8ec12f829f0946 0xcc2a9850719ca) (w 0x17ec63681510fee 0x6a403885ed0b1a 0x1fb22f6c5d707be 0x17b43ef87f3074e))) (q (q (w 0x6a403880330aa6 0x123403843df87be 0x1f8c1ef85b90352 0x5560aa82b88353) (w 0x2dc16e8a1104e9 0x35411d889b017a 0x20a215cc8010fda 0x73c15c855902aa)) (q (w 0xcc03881a901fe 0x556345831680e3 0x14bc2338cc90f99 0xc9440541a98066) (w 0x1c40aa81a9073e 0xabc03841558fee 0x3dcc34588ec8353 0x175c2fd41cf84aa))))) (q (q (q (q (w 0x154c1d3882e855f 0x1c40e782af0066 0x5563fb81a902aa 0x6a642f8def1015) (w 0x1f343d185211515 0x222c30f41cf8aa6 0x18ec4b882bd0492 0x73c6db882f055f)) (q (w 0x141c64b8d630a4e 0x16ec0b285b908be 0x5543fb80330aa6 0x155c409407180e2) (w 0x119c0194155902a 0x202c3528a008573 0x1d8215ec2b90b1a 0xcc23385d70946))) (q (q (w 0x95c3e443179e1e 0x1c47878317028e 0x20bc34589e684af 0x154c3f1823b154a) (w 0x95c78787f70066 0xc5e2dc82578a46 0xc9601982571ba1 0x1dc03182311f2d)) (q (w 0x2e6c0968ca10b32 0x339440584a30596 0x6a42838c971406 0xcc2a98317064a) (w 0x2bfc3db407784ae 0xa7c12287e28353 0x6a441786b70cbe 0x33940e784a31736)))) (q (q (q (w 0x18846e88507192e 0x524187855309c2 0x1c403b814710be 0x73a0d4c03304ae) (w 0x6a45018909192e 0x95c03b814710be 0x1c6019855300e2 0x1de1f885311a79)) (q (w 0x346c682331015 0x61c2a98aa901d6 0x1eb42e040eb96a2 0xcc20b80eb1406) (w 0xa72075c071057a 0x1c415c85530946 0x2f4c1b641a98066 0x1a2c4668bff111a))) (q (q (w 0x1dc41341cf8b1a 0x13b42778e011c1e 0x20bc31c84b1165e 0x191c0d48453039e) (w 0x1384310808b082e 0xae407580710066 0x154c1f2882e80ef 0x1c403b8eed0066)) (q (w 0x16ea075c5b900ef 0x244c47141a980ee 0x11c0df8a0311ea 0x141c1da8ce506b6) (w 0x3ac0d48e151a66 0xcc2a9807100ee 0xb7c18d4033882e 0x18ec3468a9880e3)))))) (q (q (q (q (q (w 0x3b641e84077892a 0x1d4438f8ebb0ebe 0x17942f3857b0af2 0x6a61fc89e881d7) (w 0x1f320dfc0331045 0x10320e7c1bf176a 0x6fc0e7880b0d4e 0x9161e685e2839f)) (q (w 0x166a0e7c1cf0f99 0x1a9c24a8e4105ae 0xa763d587f684af 0x311c3f1425784ae) (w 0x9b212bc1bf04ae 0x1afa136cdf70cd6 0x5e4308870f047e 0x73a15cced30cd6))) (q (q (w 0x37da0e7c80b04ae 0xb7c4174257883a 0x2c3412b88fe857b 0xaf441788290b52) (w 0x111c0e78bb500ee 0x107429e4257837e 0x19c433a82bd8c0a 0x21742d482df1bee)) (q (w 0x95c5da807710ae 0x1de0e781bf088e 0x1f3212bc4951dd5 0x70c3fb407780ee) (w 0x2a9a18bc4470387 0x8445534325836e 0x34f41a58e1d1cfa 0x16a45868d5b14b2)))) (q (q (q (w 0x1f321cfc2e105b6 0x1de0df8077062e 0x1dc0fc8bb50a39 0x3c2c57e4077837e) (w 0xe9e06a82df062f 0x19bc1a5860916d9 0xb8416d8a5905f2 0x107c5848c5687a3)) (q (w 0xae21efc53b084a 0xbe420c834b017a 0xae6281866d14b2 0xe8458480cf1349) (w 0x2de44fd892f0b6a 0x18fa1f2c0bd0cea 0x10360df86a317f2 0x22541f983a11c95))) (q (q (w 0xde4646441d8842 0x54c080851b16b2 0x1b1c3088ebb1be6 0xd2c20e80cf0836) (w 0xf4433483df0a82 0xb8416d8503074e 0xae61d382b9017a 0xf6c24043d18bae)) (q (w 0xf942548bad09f6 0x191c1e886a3092a 0x1eb44ae837087a3 0x36e43fb83a50fee) (w 0xf4424a86a30fc6 0x73c0df840d074e 0xdc6233882500ee 0xe847b880b719fd))))) (q (q (q (q (w 0x35721e8ca630476 0x38421efc3f3019e 0x103652c82f90696 0xfc4147828b0c21) (w 0x1b0439b875505d6 0xd2c212428b800a 0xdbc14542eb81a6 0x137426a83df06da)) (q (w 0xa2e42982d70cee 0x10321efc3f31b75 0x214c145841b82de 0x2f43fe85031da6) (w 0xf446ad82eb07be 0x2dc05e840c8517 0xa2a20ec5031da6 0x169c4d986870952))) (q (q (w 0x214c31d83d1083a 0xb4429a428b85ae 0xa2c1e8c7e90946 0xa2e01988530c76) (w 0xf460198e4107a1 0x81c647846912dd 0x1b1c2d38df30632 0x3b643dd83df081a)) (q (w 0x1ff220ec7fd109e 0x107425480b70836 0x106e05e88530c76 0xbac20684a902dd) (w 0x18ec20d80030002 0x17920b7c7fd10a6 0x82c2d6896f19a2 0xf44251816f03ba)))) (q (q (q (w 0xcc42788530c76 0x5bc49987e882df 0x18ec14583d10ffa 0x5be019884f10a6) (w 0x5bc417837104ad 0x1dc0e7837103f2 0x1a341f58edc82df 0xcc425849510ba)) (q (w 0x95c5bb87ea84af 0x23640eb85a1071a 0x217424a8d170d1a 0xdc4019816f1096) (w 0xe7c15c416f80ee 0x2d5c70e4257874e 0xd2c30483a101d6 0x2c344448a591732))) (q (q (w 0x12dc25a88290b52 0xcc323825707ca 0xe7c4144257874e 0x148c3f7428b874e) (w 0x3ac5ab8fb68573 0x34f452c8b990696 0xae42d48d5b161a 0xe9c01982570516)) (q (w 0xdc40fc816f104a 0x274a03bc1cf00ee 0x3be2075c0d30696 0x312a0b7c4950b8e) (w 0x111c2448c390486 0x20bc3e684950d1a 0x150a0e7c077037e 0x202a0fcc9d304de))))))) (w 0x5ba12bc1bf1562 0x16f8d46 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,220453289377796),(4,125358822826131),(15,8597155632980245913765),(25,1139527811834060887),(29,14496768135),(32,123708011634838),(34,104465887043719),(50,66527433515093),(56,571992890830938144),(59,76473044619837022843756631),(68,1040455773099253903),(69,16979255381),(81,125906699346101),(83,1153060609002741953),(85,155037179535383),(89,100067639189659),(100,378330957209452548),(109,16980287540),(110,84023517582450822507331602),(117,4058752127208035393543),(129,562985691710447648),(145,9224371956932157210771),(151,8301732974134400450693),(152,76473081297118850762317849),(153,38387158331941710465277956),(166,17181450423),(170,8486529200182671515712),(173,4612194982366663966756),(180,12148121733),(183,1139543212245655765),(198,1040455772629491847),(212,140202498285781),(214,4648863265240792809516),(223,1139533865322225751),(225,14496768054),(227,468430992873914404),(228,105015844151461),(231,626467180971910755757186539544),(232,1121523314164293729),(233,105015844151468),(234,122060555894934),(244,30239925592079),(250,129757876101284),(251,57180443811892),(252,33249297426088228964261943),(253,468430989786751023),(255,118761551470739),(257,1148557009375469775),(262,980482665629869768148489871384),(263,2271852729299684337512623165022254),(272,9445872508950931841214),(273,5152328794134201801638031211503752),(277,106115355779217),(278,1499188),(279,8892267487367984693388),(283,9445818439365111021713),(289,1031444175731146949),(290,4169459615997977272337),(299,1139527811833978944),(310,314470019054515717622022332438),(333,118211795779737),(334,139103321989174),(343,42374274409556773593550513404382716076),(345,12617949358),(347,17181958337),(350,37178527705277055694987287),(351,140200014823577),(352,132506252222645),(355,17114603713),(362,9298023808193998979227),(373,463922444504342535),(374,106115691372716),(375,12953575596),(380,495453140528439366),(381,9445881522748665634999),(383,105015642824869),(390,76774980764688875527520398),(394,77078245453459833969107097),(395,38387195193890916597440534),(400,1157531219388670118),(402,38387859393796452441759781),(405,17181450430),(409,508942495712141344),(417,224853684854790),(427,9445872502353862074549),(434,224306412503116),(452,9335137998565172445377),(464,454899300049502253),(466,12819292332),(467,4685936913316963606553),(470,524340),(473,972895731106570390),(494,123709689569425),(495,51682885181459),(496,15100510272),(499,131956429430928),(500,1148557009912176828),(506,14351972260597132320786),(512,1044941228570157192),(524,4058752127208572772435),(549,136905372737689),(552,140204712828992),(557,896276805966422054),(559,127008962543797),(563,126459139006569),(577,4575211414528975290444),(585,123709890928846),(588,139103322218702),(606,12913288357382778961998),(610,9445818456959042117839),(614,436884902144081945),(623,76775054650753708889129102),(633,572019281995980887),(638,1153045214564909137),(642,213861857525859),(646,76775645027646455489609894),(656,84122438541444),(661,9335083949869669654692),(664,4095650118955552137298),(674,57180443811905),(708,140198000640052),(718,8560320698774472466596),(731,906210496653181138927253831743),(752,4575283472122811891761),(761,1482926),(762,51683154124822),(785,1148554809748234456),(789,140754200338648),(796,83569393803297),(802,1017933926738911410),(804,139102986289324),(805,31133160660864922755940356),(806,140204511600833),(811,117109934964883),(812,1121523315171057814),(819,11611021447),(861,213856219611140),(862,122058542596243),(863,216055242866692),(864,218254266122244),(865,633901471333153050184327233708),(866,213858904293420),(867,222652312633348),(868,37782363340203724858834988),(869,224851335888900),(870,563007134804648013),(872,77380661434362018496241847),(873,3252489),(874,3350793),(875,423386199231766535),(876,3318029),(877,3186959),(879,3350799),(881,3252501),(882,1153061707238989974),(883,3318037),(884,3350805),(886,3252503),(888,252559415088166880182555295750),(889,15369412662),(892,3318043),(893,3350811),(894,508960090381033489),(896,3318049),(898,3252517),(899,10268885138),(901,3350821),(902,3186983),(904,3252519),(905,3285287),(907,3350823),(908,216057927548972),(909,213861052039244),(910,217707194990636),(911,216060075294796),(912,222105241501740),(913,224854020571180),(917,220458121805900),(918,2361457992901419450412),(925,3350847),(926,1040435979809554582),(928,3252549),(929,1153061707440685272),(931,3187015),(933,3252551),(934,3318087),(935,623994323909329218578687262853),(936,222657145061452),(937,14942268070955837972498),(938,217709342736460),(939,14647120165776485146642),(940,14757823148216879308818),(941,15052948535398095282194),(942,4132476041012858945552),(945,2990417),(946,218259904036963),(947,224307217989731),(948,216060880781411),(949,222108194734179),(950,1153061707238965398),(952,680113367083835445),(953,3318109),(955,140202632241302),(956,1842020082054799383),(957,788209658913456264),(958,3318111),(962,3252585),(963,792729751416569992),(964,1044962122311188663),(965,490925348289396781),(971,2679079),(972,3006759),(973,77380587633869427754893521),(977,15369412755),(978,140200014872726),(979,9445881516151260635312),(980,508960088569397265),(981,139103321989303),(982,12282404997),(1010,136904768168020),(1011,106115557138606),(1071,131956831363177),(1080,463924093772251215),(1082,104465887043734),(1083,12617949317),(1084,69827377741886),(1085,51682885672982),(1086,563009333223923780),(1087,69825297276990),(1088,1747451633954234372),(1089,30225359338372845508116486),(1090,132506520682669),(1091,1071984270166614182),(1092,572024230469492798),(1095,67624126308374),(1097,4021678471983831351342),(1098,51682885394454),(1099,138003475005653),(1100,8855464076159304409142),(1101,34088551882774),(1103,140202162692249),(1104,10268893316),(1105,84122774151309),(1106,1148557009912430812),(1107,14905541204448148553760),(1108,119305065365528),(1109,119305065463832),(1111,1157562001888608320),(1112,192970331111500),(1113,1148557009912299708),(1114,14905541237437054328885),(1115,17114325164),(1116,119307280056404),(1117,119307280056406),(1118,54432134520902),(1120,140200014823574),(1121,140200014921878),(1122,69827377872990),(1123,572017632124526614),(1124,139104932913216),(1125,69827377872958),(1127,1148557008704381141),(1128,463924093772226582),(1129,572008834085085206),(1130,572025878461554743),(1131,127008022601863),(1133,42540427911504256962039218507670266028),(1134,12953534641),(1135,116561924366471),(1136,141294224203861),(1138,3320765255823988736044),(1139,563000534983155748),(1140,118209782366343),(1141,12617949331),(1143,633901773527669425848832401617),(1144,70126110063690805182513317),(1145,120960776331477),(1147,12953510023),(1148,104465886789779),(1149,1153060609606779061),(1150,9445872497403912134830),(1151,572019281996005438),(1153,14832804046),(1154,1153060609002676412),(1155,136903761535062),(1157,139102718173331),(1158,1071984270166769847),(1159,16980025522),(1160,104465886994582),(1161,140200551833772),(1163,140204713124072),(1164,9297843613625530097688),(1165,118210453495986),(1167,69825498669118),(1168,999917328065290406),(1169,9335052421375286984858),(1170,16980353230),(1171,1153060609606820021),(1172,122060488753294),(1173,981903480318476494),(1174,140203907358903),(1176,1044941228167446664),(1178,16980517057),(1179,127007486173270),(1180,1126024165952250003),(1181,14967038078),(1182,69827377725500),(1183,571992890495352870),(1184,70126147164364328347664516),(1185,623994323909329235073576566948),(1186,201766424133708),(1187,33854018585810625662386222),(1188,140203706269883),(1189,1013422079700615318),(1190,1153061709319880926),(1191,27203708975707365537005572),(1192,623994323909329235074583462020),(1193,130307698565256),(1194,9298240007367881752712),(1195,139100905971886),(1196,4685909891720541552693),(1197,32989040255012),(1199,103912238317660),(1200,12282405028),(1201,572010484829143110),(1202,16980336855),(1203,571992890495336480),(1204,9335097462319832735908),(1205,1324114371378864147),(1206,34088551882790),(1207,16980091054),(1208,9408884439714182414508),(1209,1148554810352263394),(1210,100617327853740),(1211,51682885673030),(1212,69827377856604),(1213,571992890495377446),(1214,4686036006804967399511),(1215,1153061709118554327),(1216,436900847075991577),(1217,140203236122769),(1218,8855464076159572877366),(1219,42540468476325277691030001389921689786),(1220,9445818464106941358256),(1221,9445818464106941382829),(1222,69825095983126),(1223,77078319244940828349309135),(1224,140204578291884),(1225,4685909891719534927897),(1226,563017031214440493),(1227,38388007008284184792236081),(1228,14765744316),(1229,12953575613),(1230,17181450416),(1231,508960090515308561),(1233,130300517498972),(1234,2140029502323630850052),(1235,76775645023141753464963222),(1236,131956697178221),(1237,10402971780),(1238,201764276387884),(1239,563017029805252677),(1240,15503515702),(1242,855784546192687254),(1243,125352446664809),(1244,103366375415972),(1245,127006076666023),(1246,1148557008704340113),(1247,58337607344201802940522545),(1248,120958897053836),(1249,12080291865),(1250,125350030385157),(1251,563017031214735452),(1252,106115624304785),(1253,1842034374364053553),(1254,12148129956),(1255,37783101318059662709833774),(1256,1040437078246555702),(1257,4058752127208035762198),(1258,10201243701),(1259,68726725247027),(1260,37783101313563761207640132),(1261,136904298913985),(1262,12685058222),(1263,114360954527880),(1264,72543814246061062355009672),(1265,563000536661000252),(1266,572024230469492830),(1269,12148162733),(1270,16980582641),(1271,743160466218213477),(1273,79172421296209),(1274,14967038156),(1275,120958896709765),(1276,38387564205351728073662512),(1277,69825297104947),(1278,106115490046128),(1279,391858252256043033),(1280,1153060608667197633),(1281,1139537711398584407),(1282,572025879736918108),(1283,563003286044188704),(1284,9187519003380944634008),(1285,16980025478),(1286,1769625),(1287,13826097307),(1289,30240126844950),(1290,136904768659609),(1291,1139532216055480524),(1292,117112149426308),(1293,139103053717710),(1294,391851654179504150),(1295,8560320698775009263749),(1296,47833453846550),(1297,1148555359906676919),(1298,136904768676053),(1299,136904768675993),(1300,391851654179504153),(1301,140754200305877),(1302,14765490323),(1303,16712081633),(1304,936845491127328910),(1305,136905372786913),(1306,33854018585804027250196524),(1307,999917878962200726),(1308,378315564046663684),(1309,563017031214342189),(1310,4649007398023202455628),(1311,84122438541446),(1312,16175079617),(1313,1153060607593291964),(1314,508960090381361169),(1315,572019281996062758),(1317,120958896939153),(1318,77077544414117043620905126),(1319,8302007728900404797638),(1320,1013430327178879174),(1321,118209782145156),(1322,12953559214),(1324,495453140528439334),(1325,896316943107244164),(1326,815220259279306789),(1327,1144046262788087982),(1328,38387490413869084560539692),(1329,468430991934283783),(1330,8781695141208258961583),(1331,100616522317956),(1332,132506520928429),(1333,1148555356684542047),(1334,4685981958661636407358),(1335,9445818456959444779215),(1336,1153045214162247888),(1337,563017031214735420),(1338,28412966872744668191309828),(1339,17181450385),(1340,8781474434586324025489),(1341,16980025518),(1342,14905541237436853002284),(1343,127005875388591),(1344,1148544911525994674),(1345,1013431976379195575),(1346,1044962120432017587),(1347,9445872513900143747260),(1348,1044962122310688903),(1350,127006345191602),(1351,1153061708313157822),(1352,633902377916805766566206816407),(1353,124807187701924),(1354,15235195044),(1355,37782953708079374922121269),(1357,999899734134145169),(1358,125906229543045),(1359,1008905282778824789),(1360,9408852906269715611798),(1361,55313890842610679671480414),(1363,4686017992406793510960),(1364,1085494518152093846),(1365,999905232900513942),(1366,544992186539229222),(1367,1148550411634352305),(1368,16980385985),(1369,1139534415280120018),(1370,140754602934465),(1371,139101174472878),(1372,1071984270167023814),(1373,106115154362518),(1374,9445881516150320775340),(1375,106114683756605),(1376,100615448477828),(1377,9445881522748464546012),(1378,127008962543780),(1379,1153061707238981804),(1380,140202833797313),(1381,1253511),(1382,9261305965378909757502),(1383,1747442840008957956),(1384,139104932995288),(1385,140754200223957),(1387,1076490610653593648),(1388,1787959290313760772),(1389,311980235037594166445973274646),(1390,1837530776884428881),(1391,69826371133531),(1392,123315119582654135588864081),(1393,4169459613798752714829),(1394,140199880671404),(1396,14429888659),(1397,212944427136656475319624056836),(1398,37480722248671019093557292),(1399,47832917008403),(1400,34088551653395),(1401,118210453495989),(1402,572010485097603104),(1403,1153061709319692478),(1404,1080994217999442092),(1405,1148540514956067020),(1406,391851654649405465),(1408,4575080794195117850668),(1409,4575067281746565644332),(1410,999917327528108167),(1411,140204712845505),(1412,544992186538844167),(1413,9445881522749269713084),(1414,572019281996062790),(1415,69822679752751),(1416,1148557008100139198),(1417,1067415241476603984),(1418,1148550409084174512),(1419,792728651904958600),(1420,139100905013300),(1421,508960090381459488),(1422,30225543832836830037950470),(1423,4685981960860727042128),(1424,563003285440167968),(1425,572025879736918076),(1426,14905478154053499658272),(1427,1117015867253227673),(1428,37783101295547713162223652),(1429,4648867771589467684908),(1430,4648867771589669011500),(1431,572010484829118496),(1432,9335133490566693298364),(1433,1026941675615436988),(1434,68725651243067),(1435,1148555359906676929),(1436,14429642884),(1437,69827176046639),(1438,69825296998447),(1439,37480832969669508069965873),(1440,68726255427661),(1441,378344154771636230),(1442,12617965749),(1443,1148557009375576286),(1445,1148557009375445182),(1446,30239858483222),(1447,120958896619652),(1449,132506520682677),(1450,68725651284027),(1453,3837386691975785865248),(1454,7423676388582859890083266424193084),(1455,1153061709319692471),(1456,1639378441399312433),(1457,1135029716073300092),(1458,77380661380308928101482672),(1459,486445941273698372),(1460,572019281996046430),(1463,127006546518169),(1464,468429892825489444),(1466,787368252881775604444546121774),(1468,69825297129531),(1471,9445818456959444811983),(1472,120960709206212),(1474,572024229395554336),(1475,572025876515348512),(1476,4501496501875354517541),(1477,4612172464368527114300),(1478,108312969494662),(1479,1130534363857469606),(1480,5172638446277990141194655717916862),(1481,1139537711398125655),(1482,972895727079120967),(1483,572024229395554366),(1484,69826370846779),(1487,1148557009375387829),(1488,1085494518219399313),(1490,1148557009375428796),(1491,68725181653069),(1492,140203907596481),(1493,33853944789827131569438764),(1494,9335137992517187502287),(1495,571992890025566240),(1496,8892375605650314944687),(1497,14905541230836763238432),(1499,999912929481638033),(1500,999917329072046230),(1501,314465183056012789434441646124),(1502,50583642480708),(1503,1139540462862188716),(1505,1153060609002840252),(1506,25389656068923175989297158),(1507,1837515932202229766),(1508,549710667369743584149977751590),(1509,55313042229327946379411543),(1510,1026939476592181380),(1511,38388006931716396070641746),(1512,132506654916783),(1514,1153061708514443436),(1515,1824027674583752780),(1516,1783495277937418316),(1517,1085494517078352022),(1518,136903963369685),(1519,140202162446514),(1520,77078356174462170833584300),(1521,121502545199136),(1522,9445881522747122221246),(1523,563003284902903825),(1524,16845807780),(1525,70126220933327874010955926),(1526,9297978721614351212598),(1527,12953493668),(1528,68726725247067),(1529,563012080190726176),(1530,77380661420845722727334094),(1531,77380661434356521609445582),(1533,8523395679932774531204),(1534,120960037912721),(1535,9445881522748665798861),(1536,1085487370991141009),(1537,508963937866588197),(1538,12148162734),(1539,792713258406576263),(1540,1144046262788169902),(1541,31435871794158843363450912),(1542,16174760113),(1543,1324114369768120326),(1544,130307430326404),(1545,1468220762757849127),(1546,33853944789819434383802372),(1547,4132561619851005173821),(1548,1035946675980648595),(1549,463906499438460975),(1550,2089231806845254059076751080964100),(1551,468430992672694351),(1552,80274080768134),(1553,9799082121),(1555,292766964148076561),(1556,104465887019183),(1557,130300517253180),(1558,1148538315999994054),(1559,132506252222647),(1560,563017030878896181),(1561,1013431426489106636),(1562,140754200223897),(1563,1153060609606721729),(1565,100617327526020),(1566,572025879736934494),(1567,1148557008569901247),(1568,572010485164728352),(1569,140204444491992),(1570,4686036006804967432240),(1572,8560329705974331269254),(1573,1139534415280120004),(1574,77380661420846272550281435),(1575,140204444491929),(1576,4612194980716792520757),(1577,9445872508951535984846),(1578,118757524643973),(1580,118757524570247),(1581,118757524643975),(1582,689131017068421252),(1584,3689691126247949647876),(1585,139104932913345),(1586,9335178527112722612397),(1587,891808943554232455),(1588,8892375604550803300525),(1589,9187550532977523703905),(1590,1085497268072390820),(1591,136905372770430),(1592,84122707042437),(1593,123709823836373),(1594,140204712829121),(1595,1121527164602982497),(1597,38387453479846891496267846),(1598,508966138433806372),(1599,563003285842878496),(1600,563000535318634528),(1601,1126026915805282482),(1603,139104932864213),(1604,8117526774614507036806),(1605,1153061708514443439),(1608,1013430876733325465),(1609,28412966872745217947123716),(1610,9445881521099398504670),(1611,1044962122512638085),(1612,17114734785),(1614,15101255833),(1616,1139548160517644476),(1617,1153061709319626942),(1618,1787984030600568836),(1619,144128933447737351),(1621,60482449981279039897517304902351978540),(1622,572024227046481959),(1623,10268885137),(1624,1076464776828543126),(1625,118761551708365),(1626,562985691710398496),(1627,1121523865665151129),(1628,17181909223),(1629,999917878962176135),(1630,628946084066479763374172848263),(1631,1040453574143393927),(1632,136905372737752),(1633,1121528813937500375),(1634,9335137996365948010660),(1635,4686035998007800373303),(1637,508960090515251217),(1638,8191322758109539254407),(1639,122060555886739),(1641,549493036112338997),(1642,4685981960860726730799),(1643,572025879736934462),(1644,1148555359436914863),(1646,999899734268543126),(1647,120960776315027),(1648,77380144857966262831538351),(1649,138554573168781),(1650,1139538264443338925),(1651,571992890830938160),(1653,1153061706366836926),(1654,14905478154053365456928),(1655,571992890495352854),(1656,571992890495377430),(1657,4685864843627626668057),(1658,255033179546521786635035754500),(1659,1135039063399170237),(1660,999919528296767623),(1661,16711999704),(1662,1085480221950484616),(1664,77380144848956864620781744),(1665,1062977070777794597),(1666,118761685459080),(1667,69521425955105635693084806),(1668,563003285440184388),(1669,120960709206169),(1670,999919528296767638),(1671,19647295310230787350216710),(1672,1148557009375502556),(1673,13503584177088541343783),(1674,140204713124056),(1675,1148557009039925461),(1676,127005875388566),(1677,139104932995303),(1679,15369429173),(1680,423386197419933718),(1681,1144046262788145329),(1682,4686022496006085025847),(1683,1837521980522930254),(1684,132506654728328),(1685,47834460635158),(1686,1837528577726980174),(1687,38386715538020300621275180),(1688,1153058409375604949),(1689,127008962560183),(1690,224855832567814),(1691,563003285440069692),(1693,423386197889835033),(1694,69826371084375),(1695,9445872513898734149806),(1696,119860458823823),(1698,563017029805056045),(1699,572007736318550042),(1700,3689610048812018343940),(1701,15053110685878018891834),(1702,131957436235919),(1703,563000534513369133),(1704,391858251249369095),(1706,9335178533160573640892),(1707,563003835598651442),(1708,12282355862),(1711,110621398472192531379150926),(1712,14161453220),(1715,76473781971626089083576337),(1716,27204004159657838140555282),(1717,125358017388679),(1718,17114800369),(1719,77077802650529023699435670),(1720,140204444491991),(1721,140204444549345),(1722,572025879535558743),(1723,960679253549839124742575448108),(1725,125907034923189),(1726,891803995751981191),(1727,1085494515601817736),(1728,423386198426525721),(1729,9408681751339047633046),(1730,9187519004480456024215),(1731,131957302001805),(1732,508960089911697440),(1733,138003474981060),(1734,127555161342085),(1736,30831076793430702073430092),(1737,8892375605650314879142),(1739,4685909894469454929945),(1742,140204444623079),(1743,1148557009375174839),(1744,139103322169557),(1745,125357547167876),(1747,1080994217999433916),(1749,70126220505415531538866201),(1750,3837377684774584754227),(1751,47833453633555),(1752,17181909233),(1754,33539064520742),(1755,70126220505421030774726681),(1756,9445872508950931742893),(1758,20937105661722705870220209271324483606),(1759,1044962118283944007),(1760,47832447107091),(1761,562996688169050163),(1762,69826370822199),(1763,9798991877),(1764,123709353566344),(1765,10268852356),(1767,17114587340),(1768,131956697145449),(1769,14496768132),(1770,1080989263283847228),(1771,572024227247915055),(1772,17181450428),(1773,1581237),(1774,37783101313563761207377956),(1775,131947905556497),(1777,391843407640846340),(1779,9408852905719624155286),(1780,1153054010859307213),(1781,53332421533776),(1782,508963937866604583),(1784,11678351515),(1785,1819489987679658030),(1786,292766964148019217),(1789,38386900045993434027507756),(1790,30226281707103378047598598),(1791,124809335447748),(1792,53332622811168),(1793,743156068171702373),(1794,4686035998007666155573),(1795,16711983320),(1796,3763342978061292322820),(1801,8781695141205171814550),(1802,130857387729079),(1803,7084121750184204754999),(1804,12282159236),(1806,2140065532221906542598),(1807,999903582559240334),(1808,139104932864215),(1809,572017632325853246),(1810,572013781216305199),(1811,1153060608667254963),(1812,15906603181),(1814,3542193746401240399948),(1816,4686022496006420889679),(1817,1044962122311327879),(1818,234200376306352132),(1819,1783478785128718412),(1820,13503521126143398363185),(1821,100617327837351),(1823,9408965508355497320620),(1824,391847256133115929),(1825,117661570228361),(1826,70126220505421030774784055),(1827,1071984270166999175),(1828,3763541157889266212870),(1830,16980025491),(1831,968374537145335961),(1832,508966138500735024),(1834,423386197419933721),(1836,391843405828792327),(1837,549493036447842323),(1839,4685909891719199383577),(1840,572008833883758630),(1841,8191327264456335212694),(1842,118759537975432),(1843,104465887043750),(1844,468429893160902701),(1845,14429659272),(1846,118210453495974),(1847,1044934630493593733),(1848,436884902143983641),(1849,68726725238869),(1850,69827377856572),(1851,4686036006804967137335),(1852,2576175538225075449395465706487852),(1853,572010485164728400),(1854,34156176249234388490338350),(1855,14497276057),(1856,126457663250575),(1857,2089231806845364757556692634509316),(1858,255033179546553315131432206361),(1859,68723436593188),(1860,572024229798355023),(1861,123709488275664),(1862,122408203811973330150506500),(1863,68725584339012),(1864,14094360723),(1865,14295687315),(1867,69826370871355),(1868,1842033274382549031),(1869,68726725271643),(1871,15053106176229332729888),(1872,1842020078028251140),(1873,68726724976693),(1876,27203708975711765798461486),(1877,4612122903329531928601),(1879,633900261816965557705730359389),(1880,3763397025106856566790),(1881,139102986289297),(1882,423386197420032007),(1883,4612235519711716900941),(1884,1139541013222342862),(1885,1819524072808636460),(1886,779202459658715272),(1887,563017029469773901),(1889,1153060609606721710),(1890,120959501041797),(1891,554003234286264358),(1893,1130507972356915350),(1894,240189082819664412155060797484),(1895,15052980065543490486348),(1896,14610114074992051601452),(1897,468430992672546863),(1898,1787975784867184646),(1899,508963938873499696),(1900,508942496181723153),(1903,441403896880578610),(1904,123616465476733266517180420),(1905,106115154198660),(1906,572025878461669447),(1907,2361467000100808409132),(1908,572025877991931983),(1911,68725584339004),(1912,563017030409134125),(1914,15101305038),(1918,1139543212245655733),(1919,68726725025851),(1920,16980025508),(1923,572024230267854903),(1924,1148557008301686965),(1926,100615448576132),(1929,224855832338438),(1930,17114603584),(1932,139103321440310),(1935,38387158300415414032064537),(1936,441397847553171511),(1937,8560329705973257527431),(1938,869295345343234198),(1939,508960090515578897),(1940,14765744268),(1941,99517749117092),(1942,572024230469156911),(1943,1837538475210555468),(1944,563017030140862524),(1945,4686022496006420889647),(1946,572019281391763503),(1947,10268852361),(1948,7305658333200229924999),(1949,69825297096763),(1950,3763586205431351590988),(1952,1783494178157273166),(1953,16980353120),(1955,6678284371164316606556),(1957,9445872513898734067886),(1958,120959232622780),(1959,1044962118888358033),(1962,9445881521099398504638),(1963,136904768757886),(1964,3320796782122099744774),(1966,252566065286988412263367589892),(1967,563003834994483255),(1970,118757524553860),(1971,450409445995413573),(1973,140754200355032),(1975,140204511453359),(1976,1819489987813892140),(1978,17181909221),(1980,37783101295547712356753461),(1981,1842020082055045173),(1984,17181909092),(1985,4612172464368527310901),(1986,102266461061265),(1987,9372067512759623278742),(1988,12953559217),(1989,140202833617079),(1990,860257356205662311),(1991,391858251249393671),(1992,9408915964910768808070),(1993,77078245453459833969164438),(1996,12483698833),(1998,508960090515693600),(1999,9482774999350541475990),(2002,8560325178182092259462),(2003,67623992074276),(2004,3837386691973973352455),(2005,563009333223759925),(2006,1153061709319823535),(2008,72846340961463739788607638),(2009,1085491219885859022),(2010,132506252427473),(2013,1139531662272684177),(2019,999899734134145166),(2021,77380661434356521609183406),(2024,1153060609606852813),(2025,20605326119331164377508251374140653612),(2026,9445872497405053059246),(2028,9408884439714383716527),(2029,436884902009765905),(2031,8560329705973861367943),(2033,9482135417276229935189),(2034,124807321936022),(2036,4169459613796068098093),(2037,71335183677954199131553924),(2038,972861642219069573),(2043,9371981942711529709673),(2044,126451958227045)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2716915 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a444482bd11fd 0x70c16f8cf11052 0x5bc12b81cf088e 0x2a9a0e1c077037e) (w 0x1c3c108871f0b02 0x1f320bcc1791c3a 0x5bc41141c38386 0x358464841cf90be)) (q (w 0x73c0e187e302ca 0x1dc0df84950066 0x73e35383568387 0x314a0e1c1c30f99) (w 0x114441742579a02 0xa2e0b7882884df 0x231c29c841904d9 0x9d414585a903f2))) (q (q (w 0x9bc06a823b1c82 0xa7440541f9837e 0x1f8a0fcc1bf03f2 0x12540fc880b039e) (w 0x217c03b81c3037e 0x7e603b81bf02de 0x2b5a136c23d1639 0x1a342678ac30422)) (q (w 0x20a4417871d1a2e 0xb6405b80bd0d82 0x8ec7208a631836 0x5bc0fc8f19092a) (w 0x9be03b81c3037e 0x220c3c783111955 0x2a9a145c26d0d8a 0xa2c10882a70f16)))) (q (q (q (w 0x14fc30686051112 0xa2e2d4826d02f2 0x69c1058fd319a9 0xd1c05b81a78516) (w 0x3ac679850b13a6 0x69a145c5a91a7a 0x69e2d48d3d068e 0x222425b82e102f1)) (q (w 0x150c29e860516d2 0xa2c067826d034e 0x20a42d480eb1a7a 0x142c323826f19e6) (w 0x7e403b81bf02de 0x3c2441741798386 0x69e0df84950fc6 0xe9c136c6f30fc5))) (q (q (w 0x7e403b8179034e 0x6fc0b7885f0386 0x36aa03bc82700ee 0xcc5c9417985be) (w 0x159c46d403380ee 0x105c35184951b72 0x69e01981bf00ee 0x6fc16884951661)) (q (w 0x399a0d3c1a70066 0x29451c41c3830e 0x90c0c48fde83f3 0x312c1fd83f9001a) (w 0x158c64b85071566 0x5e4136426f888e 0x954405826f0f9a 0xabc4178495039e))))) (q (q (q (q (w 0x6fc0b781650a4e 0xcc22f856319ca 0xce03b81a70a0e 0x85c03bc6c50e49) (w 0x69e16b827a82df 0x6fe31b82e30ce5 0x151c0e7c3b50ba5 0x1854765843703fa)) (q (w 0x129a136c6830d0a 0x10e4217426f88ca 0x12a433a428b87ee 0xabe1408e6305ae) (w 0x161a15cc5bf1571 0xe6445e42bd86f2 0x5d452c4311983e 0xeec01c808c86af))) (q (q (w 0xe6084813d0272 0xa0a046c033103d 0xb2433140498092 0x18642a842c98b2a) (w 0xe7e1d5836c86e3 0xe9e25985af0ce9 0x15220d4c48f0351 0x39fa1ddc5c906a6)) (q (w 0x334a1e8c8211176 0x15642ad8f7b0ece 0x20a43fb83e58c5e 0x3c545208041105e) (w 0x194558882d061e 0xb046e8404187da 0x37c02087e30f46 0x35ec4dd404180ca)))) (q (q (q (w 0xb047378dd110be 0xfae03085530802 0xb1c41483e5105d 0x1fdc1f587e31482) (w 0x34030810b01ce 0x22ac03283ed0082 0xf444168a0d1172 0x1f344118ab11596)) (q (w 0x23146df841e8083 0x46008810687a3 0xf960bb834b1451 0xfae15582a31bf5) (w 0x34ec2578be706c9 0xaac15182090e46 0xfe663f831b063a 0xfee6408b550e39))) (q (q (w 0x198c330863b0d6d 0x10666498a74881b 0x5b60b68a95143d 0x150220dc47106c9) (w 0x2c2408380290056 0x824105875c883b 0x11465a6831c885f 0x41c12080291349)) (q (w 0x114413982770022 0x22c3fc445195e2 0x19440744658ff6 0x1c8c3ca858a88d3) (w 0x12261e48ae28903 0xe92246c5610a51 0x3302253cd8d0452 0x6c4aa451b887e)))))) (q (q (q (q (q (w 0x148e154825e8a3b 0x2bea159c7e70565 0xaa418c453589ae 0x16063448fca8a87) (w 0x38b22c5c58d18d9 0x22c425c459b86fa 0x105423686548b43 0x2a1a2d6c32f0a2a)) (q (w 0x369a2dcc63b0d16 0x12945d286610b32 0x2ec0618aea8b77 0xef46b745c18476) (w 0x3b522e3c141076e 0xeac1ae45d38176 0x1c6439382148bdb 0x14fc609853c8bf7))) (q (q (w 0x18062388bf08a7f 0x13e231fc4970829 0x121c27c4663870a 0x1a9e07d827e890f) (w 0xc7a375c4070ca9 0x31ca377c2130286 0x1dcc23e46f3892e 0xb7c4cb8ce68e6f)) (q (w 0x12d436b475f8c5e 0x2dc23e86c707e2 0x1b5e3b980bd0182 0x10da3b0c0fb1535) (w 0x2fc363477f89b6 0x7f42ea47838172 0x2b4a0fec54d0a92 0x1b4092478d8d2a)))) (q (q (q (w 0xab40a98fa68f3b 0x111462147b19476 0x18fe223863e8f6b 0x152225fc4bf1975) (w 0x184c3208643130e 0x1a5c64a85bd0ace 0x1f1e30384228f8b 0x1f5e76b85af1189)) (q (w 0x32235fc0b70d7d 0x302a3efcaef1c82 0x1d0a3f0c5031da6 0x11dc43747438d26) (w 0x11e427847e98116 0xae61a982b88fd7 0x26200fc01f0821 0x37621d8c0a10762))) (q (q (w 0x31f2208c99d1f12 0x363470c47ef8aee 0x20264ba8f248fe7 0x128424783b106d9) (w 0x21761a98a4e90af 0x21ce0e281bb063d 0x1942445c5070a99 0x3b841ce88e71a5a)) (q (w 0x8fc44a80bd0846 0x223612f86090c1e 0x1da448cecf09d9 0x148a03bc21705b2) (w 0x329c10b48958476 0x1c64363872701a6 0xc7c18d81e10e42 0x49c16a812c913b))))) (q (q (q (q (w 0x22b656d827285ab 0x3e92246c5070919 0xb1467b48b18036 0x103c00d8a18858b) (w 0x125c31f803b022a 0x18fe34b8b648077 0x22e623b8ba709e1 0x17540e88e431261)) (q (w 0xee433b81fd0d6a 0xcb414f865083a3 0x18bc2bb8c45040e 0x2f6431a89e4865b) (w 0x22f63a4874b0e3e 0x2fea45fc0fb1a31 0x1ab47ba48cd9672 0x236e074843691b3))) (q (q (w 0x149c294838d0a39 0x136c5d4451d82ce 0xb8c172872c91c7 0x22f645e853e91db) (w 0x2d247ac4b110f1 0x33e41ae40b584a2 0x3ec21b4901985a 0x245634c8c949213)) (q (w 0xdb2476c2df11d9 0x51c1fc491d99d6 0x144009809487f3 0x1a3c61f8ca28027) (w 0x187413c8436925f 0x223e4478f0684f3 0x2d1a498c0351c39 0xae2499c5c309ae)))) (q (q (q (w 0x16dc33942b98abe 0x25560a3831e8b6f 0x2a622e80a91ad1 0x9fa22ec14700e1) (w 0x27d24aec24f01ea 0x6f428f49758672 0x239415582e6930f 0x19cc46281ef1e76)) (q (w 0x1ce63a887390c5e 0x199c6338df10275 0x67a333c0f900fa 0x3ca24cbc567030e) (w 0xedc0a0499d891e 0xbd447b818706ba 0x6e418e48f79576 0xb7c228845d1343))) (q (q (w 0x1f404e49a5828e 0x8ac52a89c09367 0x19045fa421f843e 0x270619f8b808457) (w 0x2ffa4e9c1b908a1 0x8044a649e78d16 0x27a631d86831a7e 0x3e466649f18d16)) (q (w 0x109e213868693eb 0xd02508c2010ba9 0x1afa1c7c01d071e 0xe5c18846bf817a) (w 0xa4c0e581d28623 0x12141b0847e83a7 0x29941008282872f 0xa4c131418b8316))))))) (q (q (q (q (q (q (w 0x2c443a447f848e 0xa5c5a240b188fe 0x91c28380b10c3e 0x149c0eb82668163) (w 0x3c40c5429782d6 0x141c05882970366 0x63c00640b1848e 0x141c54e8a5b0a9a)) (q (w 0x3c8a058c0b1048e 0x5ac29540f186b2 0x2c62b180b08317 0xa5e30f867d0505) (w 0x6ca23fc2430a49 0x2b147ec81611b06 0x149612184858ac6 0x934293816112e1))) (q (q (w 0x141c2428297071a 0x14942018e150ac6 0xdb40c78359008e 0xe8c22b8946831f) (w 0x19cc33881e50bb6 0x18bc618837d0632 0x7220f2c2a9127a 0xdd447241c9849a)) (q (w 0xc7c18d865503c2 0x224a14bcc8116aa 0xa450e4403850a 0x1e5c607402b8056) (w 0xdf44a2448586a2 0x18bc49e865116ba 0xe8c317865308ae 0xbe2292c8cb10f2)))) (q (q (q (w 0x1f7a295caad1a26 0x2bf413b8011006a 0x14cc13b479781aa 0x26b23efc0d515fa) (w 0x194243ace39161e 0x224e15583190376 0x251643c81ef1189 0x2a0a4d6c563192d)) (q (w 0xbcc4884a1d8992 0x12fe1fe84be85e7 0xbea252c4a51fa9 0x1a9405342fb8d1e) (w 0x171e26e85c6814f 0x16ea242c0350909 0x1a9411045bb8c76 0x83e217820e8443))) (q (q (w 0x340a20ec5570839 0x101c7d588e70aea 0xb52203c2a9065e 0x1022217cce31c52) (w 0x305c5de49119ece 0xd842398eef1ce6 0x1a5c3208c4c943f 0xb7c3ef8f1e9453)) (q (w 0xfac6bb47df80ca 0x29f42da871b14c2 0x14c44624a398ea2 0x9d46e1864a8a63) (w 0x34ac29980bf0172 0x3541f68065143e 0x293e1558df49493 0x39cc50f85131779))))) (q (q (q (q (w 0x3aea52bc06508e6 0x18bc0f28c310b0a 0x1f1626787c494b7 0x17ca532cbcf1221) (w 0x7cc2a54a7597a2 0x262a53ec6131322 0x154c2de8a291f6a 0x6c0d24a838d2e)) (q (w 0x58430183db0682 0x119c1148591110a 0x221634b85531506 0x2af40328405116e) (w 0x1942678405110a 0x2c0c748858d2e 0xd9c2838d331892 0x1a6c217400b86d2))) (q (q (w 0x117c24d838709f6 0x22c4428dd110be 0x148c78a418f80ca 0x8ec0c7852d02a2) (w 0x22c416845f0fc6 0x374442f800b0fee 0x19444284170aa6 0x8ec7c78dfc831f)) (q (w 0x25c40da82cd0fc6 0x49c096829f052a 0x141c285855307da 0x22143fb885f1ba2) (w 0x63c1c7838b00ca 0x374442f800b080a 0x105c0328553110a 0x122c0ea400b899e)))) (q (q (q (w 0x15242e4836d023e 0x107c43d83450196 0x217c267800b0a0e 0x22141f685531ba2) (w 0x1c4a8418f80ca 0x24a20eac5071892 0x10e1ad836d0086 0x9c43f182391e55)) (q (w 0x152c0b8829592da 0xc2c0b080430b92 0x32c4a582d7116e 0x1fdc28383451a56) (w 0x2c0c784a903aa 0x22c2a98dd110be 0x1944428417080a 0x4f416b82948087))) (q (q (w 0x1ddc4b88161141e 0x217c6e885070aa6 0x1f8c0b28f2a852b 0xd9e6e882390476) (w 0xd9c13a80cb0529 0x15240b881830b92 0x7543fb80430a9a 0x141c005818f0952)) (q (w 0x105c4428dd110be 0x1942a9808b080a 0x3d0408b8d468017 0x1dac3b286f90ea2) (w 0xd9c138861105c6 0xfb40b881831b82 0x1fdc317852f0a16 0x141c2a984171892)))))) (q (q (q (q (q (w 0x22c416885f1ba2 0x3cf4308404380ca 0x117c0b28942831f 0x8ec1b387e3035e) (w 0x10c1e884b5031e 0x154c20b8c490fee 0x14bc6e885070a16 0x3ba43178ebf10be)) (q (w 0xfb4032808b105a 0x117c0b289408087 0x3dc4d341d58a0e 0x63c11c823b0fee) (w 0xf4425a81d50fc6 0x3ba402180070312 0x142c297862f1d7e 0x374442f882d105e))) (q (q (w 0x154c1f6808b080a 0x22c416400780ca 0x1fdc05887e28087 0x1de456587cc8163) (w 0x12d472483651a56 0x18bc75f83d11dd2 0x8c416882f0312 0x1942a983ed0116)) (q (w 0x34aa07bc52f0016 0x1d5472486c1015a 0x36455487f6815b 0x202a14ac4170196) (w 0xc02080c514b6 0x29d43f140418002 0x34ac1a280410182 0x1b843a88825052a)))) (q (q (q (w 0x18bc75f852f0e36 0x20b477485d714ae 0x1c41783ed0116 0x371a020c4e10016) (w 0x1f3471a8295999e 0x392469a8f131a56 0xd9423684a90082 0x175c52b8a651b22)) (q (w 0x3afc07b852f000e 0x2c4178ee90c5e 0xfb40458065105a 0xd9425a85b68083) (w 0x6d466e43678f42 0x161c0738bb106d3 0x9646698e750fee 0x12a4306878f018a))) (q (q (w 0x36440c7871b0dd2 0x18bc7748ebf06ce 0xfb44178a1f0f9a 0x1c2eb80650aa6) (w 0x141c285852f0016 0x31600080030082 0x202c53286af1d5d 0x18bc3ef84a91d7e)) (q (w 0x20bc50f80b110f6 0x34c69583490182 0x101420b80c501fe 0x175c1f6862100ca) (w 0x104285800b000e 0x3ba475f8f588163 0xfb44178a1f0c5e 0x142c00580070bae))))) (q (q (q (q (w 0x2b2062c0b10082 0x63c23684a9052a 0x3ba475f8a651b22 0x20bc50f87cd0c5e) (w 0xfb403280b1018a 0x14bc00580070bae 0x106020850b01ee 0x20b2056cf2f06cd)) (q (w 0x270a020c08b0082 0x119c52487f71a3e 0x1c2eb8ff9104e 0x104045882d0016) (w 0xda451c40b180ca 0x30bc073880b1ab2 0x3afc41385310952 0x3fe450f8ee90c5e))) (q (q (w 0x2c41780070bae 0x104045882d07da 0x31605887cd00ca 0x2d4c56588b10019) (w 0x1fdc7bd87e302ca 0x2c43e68ccf018a 0x14c41b2846d0952 0x3ba44138a1f14ca)) (q (w 0x3fe4416862f1d7e 0x175c0208467105e 0xfb42a9800b000e 0x256a003c0650116) (w 0x2e1568e750382 0x1dbc4e7847d12f1 0x1aac31240418e36 0x115c32940b18ae2)))) (q (q (q (w 0x22c41a40c58c62 0x41c0688f1281ef 0x9660db8518831f 0x20644068007101d) (w 0xd26076800c852b 0xa1e143828504e5 0x330a1b3c4c71975 0x14cc7ae43698ad6)) (q (w 0x34ac05f80b907a3 0x10be06a827500ca 0x27fc21084af0909 0x117e41183ed01aa) (w 0x15144178ab51015 0x14cc25484b111c2 0x208c1f689ff0842 0x354139827508be))) (q (q (w 0x20bc2a98d7288bf 0xcaa24dc2df0a8a 0x117c24d880b0d5a 0x9cc16b842f1056) (w 0xb04414432b81aa 0x3dd441388250aaa 0x1c41586ad1972 0x10be29989fe8583)) (q (w 0x39242be847b13ad 0x28cc41489ff006a 0x12dc25a842f104e 0x202c16f88d504ee) (w 0x154c6b9882f0582 0x22c41683ed03ee 0x1c41587e301aa 0x29c20fbc32b0476)))))))) (q (q (q (q (q (q (q (w 0x20da160c4c90cc6 0x3b92195c08b0066 0xe64462445f873a 0x37fc294439b8736) (w 0x14660b3833f0937 0x95a2dbc96f1941 0x154c2c683890d4a 0x95e42f823308ce)) (q (w 0x201a1c4c4c3090d 0x84c4b34487943a 0x122c235458d8286 0x14ec463446b823e) (w 0x18c61478d4a8917 0x10060d184011375 0x2bbc69585330909 0x35e03280d71b82))) (q (q (w 0x8041ad804709bd 0x22652f83b50112 0x1a0a26fc34b0a81 0x113a26ac64109aa) (w 0x9c015453381fe 0xae34c8b64804f 0x110407183ff1541 0x198e0688e088a83)) (q (w 0x341ac8371086d 0x12a42d38663001e 0x36d40df8e9702e2 0xb7c5788b0315d2) (w 0x1fc406588630372 0x211c4d280d11a1e 0x2c3c16f8af108ba 0x198e72f814712ce)))) (q (q (q (w 0x18f4566893706d9 0x1adc278846d0cbe 0xdbc71c85d715ba 0x1c3c38b871f0f42) (w 0x3a5c5cb817102fa 0x198c58182891b6a 0x1994187862109c2 0x6e448f8e5f053e)) (q (w 0x2c3c4d280d11a1e 0x117416f8af112ce 0x193a31ec52f028e 0x21d447289cf08f2) (w 0x18bc46582a3172e 0x2c3c297863d0d37 0x259c0dc82df123e 0x1a6a31ec45d028e))) (q (q (w 0x6e416f891f161e 0xd546be87be8d37 0xdbc71c836d0426 0x1c5c006871f0f42) (w 0x38240be800f0e1e 0x36d474b8b9702e2 0x198c58189650512 0x21143f68ae90d36)) (q (w 0x32c0dc891f1cbe 0x2c3c4d280d11a1e 0x117416f8af112ce 0x2e0222ec63d028e) (w 0x155c5b3463d8946 0x15dc70182648cc7 0xd9456e87ea8d37 0x1aae74f84af0956))))) (q (q (q (q (w 0x7660ec83930b49 0xe4e2c28e691ce9 0x1e82357c4b11289 0x29ac2f346e99d32) (w 0xd74528471789d6 0x1c6e38d8ace8ecb 0x2b723b5c1471641 0x39c23b7c5770c02)) (q (w 0x288413947798416 0x1e8619d84148f1f 0x3541f6842f04ed 0x1e0c390442f85be) (w 0xd942c38e728f7f 0x21cc73a47958f2a 0x25e420186528fbf 0x1b411744038c5e))) (q (q (w 0x3f41ac8bda845f 0x8cc4ae8d8d001a 0x1a1a3f5c567030e 0x1ae22a3c4370a8e) (w 0xa5c27847ed8c76 0x13ac1ba864e852f 0xb7436247f188f2 0x221625689ce90eb)) (q (w 0x28404f806f1a81 0xaa458c23500c6 0x8aa494c2330ace 0x6ec2fd422b86d6) (w 0x3a022fdc5e30bce 0x132c53743b7876e 0x132e2658b7e9283 0x30da3f3c7e70fc5)))) (q (q (q (w 0xe7429e49439b16 0x25461bb89ae9297 0x30724b8c0331059 0xd6452640cd819a) (w 0x269e00b871a934b 0x157e283855f18d1 0xa424d7c6410d05 0x26ee31b824105c6)) (q (w 0xa3c33587230c61 0x2bbc16e8ed08c63 0x1c2438286e7018e 0x1062373c01502b2) (w 0xcc07b44199d6a 0x295410f878681ef 0x3dc663885a843f 0x123e247899881ef))) (q (q (w 0x20a23c3ca191799 0x1d341a740b18162 0x266629d8992869f 0x11aa4e1c4d10455) (w 0x7ec0f8446b8986 0xb940f485b502ea 0x130e58781f083f7 0xb940f485b502ea)) (q (w 0xcc0458838941f 0x1fc405e864a9433 0xf7c212860707e2 0x305250fc0d50842) (w 0x195428a837986f2 0x30c2048d4f11ce 0x8ec23b8f310c0e 0x14565c786868813)))))) (q (q (q (q (q (w 0x226c13a81e719e9 0x13446864a218476 0x8fe11f8e5a9473 0x20a21c8c3910b49) (w 0x117c51a45a5985e 0xbcc52a89fc9493 0x39c1798a5493fb 0x20a417a82330646)) (q (w 0x1edc165823685e7 0x23da11bc6a5028a 0x23de1fb890901f6 0x23dc528c0c1103d) (w 0x12c44108af30fc6 0xbd411b84ed0952 0x20ba11bc8230f9a 0x88211bc23705f6))) (q (q (w 0x8de17a823708da 0x20c2d3817f0409 0xc8c3db88c514aa 0x357a17dc14509ca) (w 0x18443ab841d0962 0x23de05b850f04b6 0x1834546841d104d 0x23de47b825f0472)) (q (w 0x337c2298a5304f9 0x97c28c8239001a 0x2eac41281c10ada 0x207c2368e7511ee) (w 0x1d443cf875508ee 0x2e141b286cb0046 0x18bc17a823305f6 0x11c40a68699105e)))) (q (q (q (w 0x8dc416882308f2 0x2f405888290b4a 0x53617987cd016e 0xbd40a6829f1e99) (w 0xa7c191414d88da 0x24b4417862f0ca6 0x20b417a814d0466 0x169441482f3046e)) (q (w 0xb0c1198322829b 0x20a40a687e305ea 0xf4c3b18586829b 0x2afc49e423786ea) (w 0x380424142f390f2 0xcae195884485f7 0x11fa1e9c4791cf1 0xef4518447f9d72))) (q (q (w 0x14660d78c090baa 0x7522eac0470281 0x2f44a741d58ac2 0x1d8e05b88828ac3) (w 0xf8a32ccd850cb1 0xcf41b6479f875e 0x210450186b4867b 0x1e2421586589107)) (q (w 0x19e413d86598c36 0x189431481871f3e 0x196414046798ad2 0x15a4314818704f6) (w 0xee40c389208cb3 0x19641008a5f1422 0x280c41043b98cf2 0x1ad453d86b511ef))))) (q (q (q (q (w 0x74c17f82609243 0x80452f87890c36 0xbfe2b486590cf2 0x81c32c82d70a85) (w 0x15a4312869f105a 0xbfc40585438fc6 0x18940c383211242 0x15a433c86590402)) (q (w 0x34640c387f30772 0x80452f87890c36 0x39c2b486790cb2 0x297c3c4861b1a32) (w 0x19642b486790402 0x280c73887d08403 0x202c2a186b51106 0x81c19083a513d6))) (q (q (w 0x39c16b8625030e 0x15a431486590856 0xbfc6c68ac085ff 0xc240238569030e) (w 0x8044868e13110e 0x8062b481870cb2 0x32e217fc9f7169d 0x8043fb43218d2a)) (q (w 0xee65eb8bb28403 0x2f72215c2ab0e45 0x15dc6ee45438946 0x19642538e188cf3) (w 0x25cc2de8a8e894f 0x208c51982008cb3 0x220e47b882c8fe7 0x16fe2df83530a9d)))) (q (q (q (w 0x3c42f88d8d0019 0x1fcc100856518d6 0x186c3fb895d1972 0x129c7c345f1917e) (w 0x80465c86910aca 0x61c2f887f7030e 0x1ab47b542018fee 0x17c65d388e4894f)) (q (w 0x364a137c26f0249 0x92c13347f38306 0x4347f68c5c84cf 0x17d625585f4821b) (w 0x22fe0c182190339 0x1f8a47bc57713b1 0x33dc134490d97de 0x141c293848d0672))) (q (q (w 0xdb448187a0891b 0x128403a812c8f43 0x24860428b1680eb 0x1de2496c1a906d9) (w 0x51c355872305ba 0x253e6ce88288ef3 0xaac4a78211063d 0xb640814973828e)) (q (w 0x8040a387790207 0x20b46ce882912e6 0x20bc2b4880b122e 0x7523bcc82f0642) (w 0x7562b485070a3a 0x31a28ec2131fb5 0x136c466497392d6 0x27666598c32919b))))))) (q (q (q (q (q (q (w 0x3dc406c80150d8d 0x9d46e0825f0742 0x1f324f5c23b12da 0x39ea3f2c5690fca) (w 0x193c65c88e10bbe 0x11dc190882f0c5e 0x318c41688210fca 0x32dc41143218162)) (q (w 0xc8619085690f9a 0x177e31088ab19f5 0xaa44f184071049 0x19542bb8a0388ee) (w 0x20bc4a782a908ee 0x11dc2b482a9127a 0x7546ea494f8fca 0x101449e882f1b3a))) (q (q (w 0x1f8c3f284770c8e 0x372a508c5df129e 0x284414f887711d6 0x202c2ef894f0fc6) (w 0xc42e043218642 0x22c4838cfa8b83 0xc863f28321105a 0x1f9420284e11411)) (q (w 0x2faa190c3210bbe 0x177e1ac80f90312 0x15a43f2ca270f99 0x1d0c41743218642) (w 0x9cc2e08270920f 0x23bc27f45c18476 0xd245fd4495892a 0xd240718bfa8693)))) (q (q (q (w 0x2e2c2d686788693 0x31547b244ff8aee 0x297459445ad98b6 0x34da33cc4770aee) (w 0x115c24148ef853e 0x1a244f4494f89de 0x20c185813e9413 0x2b944ee879c827f)) (q (w 0x2b923cec11b027e 0x49609f812500da 0x16822a7c3590a9d 0x22c4074a118c6a) (w 0x58c7a74a33901a 0x2ba446b800d0be6 0x33ec21f88228be7 0x271e23d89c694af))) (q (q (w 0x295c67d85330641 0x8040fb83208a67 0x7de52b85331042 0xb5c16f8659105d) (w 0x7dc40f45338402 0x172426b894c83ef 0x7dc22288228cb3 0x2242a541f799f6)) (q (w 0x22fc1594a578a9a 0x186c544840094b7 0x98c00681b10432 0x58c16188eb0566) (w 0x1f020d8c56914b6 0x6242a742b39bbe 0x752200c569001a 0x15a43f18165091a))))) (q (q (q (q (w 0x20b4663882083ab 0x7dc67d82010876 0x36744f6882f103e 0x1236058880b1052) (w 0x322a7cd1b1051 0x12a443b88eb0bbe 0x20bc49e84ed053e 0x20a42b2844f1b3a)) (q (w 0x1f8c19080ff028e 0x153c416847709c2 0x7dc2468cfb080a 0x1f8a246c0b11016) (w 0x16bc4e741b18362 0x19940d886b48a9f 0x15a431287790363 0x191c2eb84e10642))) (q (q (w 0x20822efc1f7091a 0x13840d847c18876 0x191c2b4862503ee 0x2faa0d8c48d0bae) (w 0x6241ac867701f2 0x21dc475800d0802 0x3fc22785690c4a 0x1f8c0d8882f09c2)) (q (w 0x33ec2ef87c10642 0x207c23b895f03ee 0x177c3e081f71352 0x175c32381d519f6) (w 0x1f0440f41b1891a 0x1ea42f987b683ab 0x245c405882f05be 0x7dc3f1820118c6)))) (q (q (q (w 0x6c44168569091a 0x123604588208803 0x10040d885df905a 0x7543bc81f68803) (w 0x17ce1908cfb0802 0x20b42f98d971191 0x33ec190840103aa 0x202a200c1b103ee)) (q (w 0x17ce06a84b111a6 0x282c719861b121d 0x138419080ff089e 0x33ec2b487c103ee) (w 0x80463185f30fc6 0x3d2a0fbc1f70642 0x20bc344863b1f5a 0x1004236882d03ee))) (q (q (w 0xc820d8c7e30362 0x6c20fbc1b10182 0x7dc0ea44018182 0x3fc0d882550262) (w 0x3ac449f45f38642 0x20842f988f28c4b 0x3fc0d882550262 0x100440f84a30642)) (q (w 0x2c440541318642 0x17ce098882c8803 0x226a3e0c43b19f5 0x1f0440f487795b2) (w 0xab438e41f783ee 0x86447888be8f83 0x208245fc1af0306 0xaa403841f783ee)))))) (q (q (q (q (q (w 0x188c405882f00e3 0x8040d88445094e 0xc840d88a510ad2 0x188e6db8778894f) (w 0x208c2b4820103ee 0x188c41148c98642 0xc841008569094e 0x29546ec44a783ee)) (q (w 0x6c412a88bf0d5a 0x1ed441746238ad2 0x60c1de8e1e917f 0x7f416b81d10a32) (w 0x3dd41188a570112 0x202c3db866511ea 0x51c0a2877918ee 0x105c098832109c2))) (q (q (w 0x226283856903ee 0x30467988bf103d 0x208c46c880b03a3 0x6c419082010112) (w 0x22625385d703ee 0x6c419081d10401 0x188c40541d183ee 0x20b4464808903a2)) (q (w 0x1e2c32840898262 0x331c4054131855a 0x7dc10080b103a3 0x29420fec5f30112) (w 0x208c2b286a91a62 0x6c419081fd1052 0x39020fec82f0112 0x20a440586910a66)))) (q (q (q (w 0x7dc04481fd0162 0x22610083210362 0x28ac4108545103d 0x35cc2a986931ae2) (w 0x30f441741b19e2a 0x6c404488271052 0x2e2a0fbc82d0952 0x123440f41fd8dd6)) (q (w 0xc866438e210403 0x111466041f783ee 0x33040fb43bd83ee 0x1514298882c894f) (w 0x10fc410808b07da 0x202c1de881f094e 0x175c0588827105e 0x6c404484a903ee))) (q (q (w 0x347c52887e283ef 0x1554412842f0fee 0x207c04488270a8a 0x1ab47c043bd905e) (w 0x28bc41483bd1016 0x1884455843f1042 0xcb40d8844509c2 0x20a41de880b0d5a)) (q (w 0x207c045882d145e 0x10fc22288ab1042 0x22441384e10c42 0x202a217c1b1105e) (w 0x330441483bd065a 0x20b42178089104e 0x6c4417881f0116 0xef47f18828877b))))) (q (q (q (q (w 0x10bc04488271982 0x1d2c7a043bd903e 0x281461e839d0a7e 0x20b458685a90aaa) (w 0x140c354869f1052 0x189c253c089104e 0xef421781b1105e 0x129c61a43bd903e)) (q (w 0x13f458f44a79042 0x15544d484a711c2 0x112c1908829105a 0x7dc28583bd0f9a) (w 0x6c44178089104e 0x381a0fbc81f085e 0x7de0fb8825085e 0x10bc6608d251051))) (q (q (w 0x20b43178089104e 0x6c441781f7190e 0x347c680448643 0x7fc19087f70f5a) (w 0x6c44178089104e 0x20b42178cc11052 0x2092022c1f7190e 0xaa43178e0714e6)) (q (w 0x330441480450fc6 0x7dc643882d085e 0x2092022c1b1105e 0x202c356862b065a) (w 0x321c414882d008a 0x20bc04488271982 0x1160fb842f0362 0x22f20d8c57703f9)))) (q (q (q (w 0x140c7448a0508f2 0x7de2d4862f0aaa 0x7f62bd815318f9 0x21d20ffc3ed1a11) (w 0x2e7c3f1432185b2 0xb0e16187e2877b 0x8ae04484c10455 0x268a217c4af09d5)) (q (w 0x129e33f85ff0c5a 0xbf426d80f30d79 0x193c28989108983 0x9d227ec3ed1d7e) (w 0x5c27e860907a2 0x1940ff80d71a56 0x14e47af40d788ee 0x5d40bb87be87a3))) (q (q (w 0x21e4697873889fb 0x12dc17280408a17 0x23144658dc51d6e 0x17b2289c62f1a7a) (w 0x1b45188099007e 0x1f7c75d4519876e 0xcec4ce836c8a67 0x151648180691702)) (q (w 0x1a022b2c2df111d 0x2f522b4c5c519c2 0x1a6c3f1457b89b6 0x17b62be86548b8b) (w 0x17ce1b584d11201 0x13b2125c24b0fc5 0x160c32a45ff88e2 0x8f459187628c47))))))))) (q (q (q (q (q (q (q (q (w 0x193e3178a3b054a 0xb2234dc9f90639 0x14ec4b142c98d4a 0x3e9a35ece2310fe) (w 0x21cc18f8c31036e 0xb343f146eb854e 0x5760ae87e2859b 0x1f8a129c25504a5)) (q (w 0x9943f1426184c2 0x5a60b487e284cb 0x1f8a131c2630fc5 0x9a43f142b5856a) (w 0x58e0b187e284d3 0x1f8a123c2470fc5 0xaec3f142498492 0x5960b287e28577))) (q (q (w 0x1f8a0b5c16b0fc5 0xb3c3f142d185a2 0x1de647d87e2859f 0x1f8a3c5c9b90fc5) (w 0x25843f147ad93ba 0x2ce12a80b28f7f 0x1f8a3efc9570fc5 0x2a543f148739526)) (q (w 0x21fe57487e290eb 0x1f8a3d1c7a30fc5 0x249c3f1488f980a 0x22f664487e29157) (w 0x1f8a45fcefd0fc5 0x95454f48c99e8e 0x236657287e291a7 0x1f8a470c8eb0fc5)))) (q (q (q (w 0x376c3f140a38146 0x23c64e687e291d7 0x1f8a479cf010fc5 0x70c3f148f59c9a) (w 0x5b60b687e28387 0x1f8a16ac25505a9 0x31a43f142c5858a 0x62e0c587e291f7)) (q (w 0x1f8a480cbe90fc5 0x99c3f1490f9ac2 0x95612a888284cf 0x1f8a2afc55f0fc5) (w 0x1e743f146798cf2 0x49609287e28f3b 0x1f8e28185a90a7d 0x19c443c83a30b41))) (q (q (w 0xe0c29648838c5e 0x3aa2301c58f0c06 0x179474d82851676 0x23144658e751c62) (w 0x1a12488c62f1d6e 0x23da3f6c6870fda 0x39cc36488e50662 0x292c46c43318aee)) (q (w 0xaec13048f78f5a 0x21d429442bb8492 0xee223803a924f 0x1eb2215c2a30855) (w 0x1fba092c125027e 0x11e42f6413f82a6 0x1fbe2bb89108bdb 0x144a2b2c5a90ac9))))) (q (q (q (q (w 0x6ec12c45139aea 0x1904268867e84b3 0x2144243884689a3 0xa744114487907a) (w 0xb94405829d905a 0xf2c009495785c2 0x161a009c21700f6 0xaa43298c3106fa)) (q (w 0x161e5c288e480f7 0x22024afc23904c9 0x17044ad88818642 0x101c69b49618186) (w 0xb4413144078552 0x7ac0f7896c92c7 0x18cc2bb8d4883df 0x268e3298d4f0caa))) (q (q (w 0x195a4dcc2491499 0x11c02446578496 0x16440b5852c8093 0x264c245813282d7) (w 0x2f425880d51caa 0x264e615852c8917 0x231a39cc7f10e71 0x16a446349cd8962)) (q (w 0x19ec36848c78962 0x14cc18d467b8c76 0x108406a82e68a67 0x251c05683f10e76) (w 0x6ec5c38586815b 0x375c18f847908e2 0xaa449e8c31028e 0x12b42ff41bb8c5e)))) (q (q (q (w 0x1b462508bfc8b0f 0x84412f81c10bc9 0x71418c473b854e 0x11aa18cc2110bca) (w 0x3cd2235c64107fa 0x6dc4ad49dd85c2 0x282e06085c093f3 0x14fa4d0c9a10635)) (q (w 0x19c438c86050e92 0xedc0a0453f9732 0xffc07a84369497 0xb940b9896c81eb) (w 0x25b4018889a82e7 0x8ec6a78960949b 0x18246a749618552 0xe3c1c5826e94af))) (q (q (w 0xe2e663804284df 0xaa47d58a971a6d 0x7144c34a5b88ee 0x21ec25780d6838b) (w 0x208206bc0431bc6 0x114415487b8066 0x29760b18268930f 0x3822532ca4d1d61)) (q (w 0x2943784a6b949a 0x197a001c23b0006 0x25b2052c65d15f2 0x37ea378c2e5195a) (w 0x30f475b8e9705c2 0x18bc4ca85a919ae 0x16cc25b8c7a94df 0x3b1c444439b8736)))))) (q (q (q (q (q (w 0x141c53445b38b52 0x129e23684a69113 0x1fe238bc9910e2d 0x11dc40f4a6997da) (w 0x20fc045884894e3 0x152c7c8854c94eb 0x9be137812c8a9b 0x1ff43fc80070ff5)) (q (w 0x2a0e1ca836c94f7 0x1354543cfd106d9 0x1356344863b1946 0x2eba3bdc0830ef5) (w 0xd94299842b1676 0x5245f385870ea2 0x186c13145338c5e 0x2a2e30e82628b0f))) (q (q (w 0xaca546c24b04c9 0x7dc41342b393e6 0x2a3e2218e0693e7 0x44401f8a8b0865) (w 0x7fc021403f81da 0x7fe30b82628223 0x209a219c55900c9 0x1144114a8b8112)) (q (w 0xade34a82b6808b 0x20bc549c97d1515 0x2a5602280b1056e 0x306254bc4431cfd) (w 0x2a66221808901c6 0x2a5454bca971041 0x2a540218a96952b 0x112408a4a95903e)))) (q (q (q (w 0x374a54eca95152f 0x2a542248a9d00c2 0xeec3098914952b 0x159c1c3836d09ae) (w 0x134455787a71252 0xaa268c5bd0d32 0x19045578989123a 0x1a642de82fd0d02)) (q (w 0xa145cc402b8ace 0x135e31d897e850b 0x3c1c320c3a31469 0x3cb2304c60913f6) (w 0xdd4508469992ae 0x7e600a81f88f4f 0x1eb248ac89b149a 0xc240e1491d82fe))) (q (q (w 0x23a612388e88387 0x1ebe3d781470f75 0x1eee0a181490fa5 0x2c8a3c5c15d0f15) (w 0x18ec5854929853e 0x1fec019846492ff 0x1bc09a812693f7 0x4e408e8f98826b)) (q (w 0x3a402b807d0132 0x13641b6813500de 0x1743bd409992ca 0x26475981271356) (w 0x259426c836d00de 0x277c037839e80bb 0x259402e86670ef6 0x201204cceb300ae))))) (q (q (q (q (w 0x26423289fb0892 0x43202bc05718b2 0x20142248cdf1f76 0x3aca04cc46513f6) (w 0x3403180690ef6 0x15c04c805d199e 0x1761b98e2c80af 0x17fa04cc37d09e1)) (q (w 0x128c4a1410d818a 0x4e6074877e826b 0x1eba115c6930455 0x2242c043738f76) (w 0x119634b84ca873f 0xd5a265c0891721 0x5dc26f43578b6a 0x1606034885689bf))) (q (q (w 0x153a2dac0890fd9 0x155c295454f8b62 0xd1e1a3839a8a57 0x1f8a1cdc5591795) (w 0x140c20e46678aaa 0x144e0328512883b 0x1dfe18e89d30635 0x15b43d7c1650a51)) (q (w 0x1f8e0c382808f77 0x229a3f6c0fb13f9 0x2c5242bc143149e 0x2cec0b748a78466) (w 0x9040f5860882df 0xa5a304c27304ee 0x3162788399018a 0xa5e30089791479)))) (q (q (q (w 0x10743f086c107f5 0x3c1c77886089287 0x265a304c62f05be 0x5840cf4997846a) (w 0x20402549d38452 0x10dc00683fd06da 0x282025ca5301ea 0x3d6035822700be)) (q (w 0x3f94140893914cd 0xc2c2e585b487fb 0x24047b788d89273 0x2a2c41549fd82d2) (w 0x18541db88da9423 0x3a426d8f930282 0x2a7623b8faa91b7 0x2a7e1fb833b0825))) (q (q (w 0x1cf2550c2310141 0x1e24176835b008e 0x6600c849a85db 0x3544ff85391425) (w 0x1846e4449b8c16 0x1f6c01987ce8e7b 0x2a9600a815893ff 0xa02553c1670339)) (q (w 0x2efa07ec18501fa 0x16662cc896902c2 0xcc205ac1210169 0x2f22090c5771dfe) (w 0x2a8c15784a902e2 0x2e5453642af8b52 0xcfc14d48ff91fe 0x263d180088537))))))) (q (q (q (q (q (q (w 0x68a3d1c56f1429 0x68e140827f0392 0x299a0e4c2290349 0x25a646188c1049e) (w 0x14923dfc1650f7d 0x35fa50ac2df0ebe 0x3a8c5954a6d830e 0x1082554c5770f62)) (q (w 0x321cec423073a 0x16c0308199151a 0x17bc2fb86808843 0x17de02c8c068bdf) (w 0x672340c1a30341 0xbaa0e9c27b03a6 0x13444264aaf8962 0x2ace42788531022))) (q (q (w 0x196c3ef83850ad1 0xe1631d859312fe 0xd745dc84550869 0x6cc0ae81a48ad3) (w 0x304201ec181007a 0x159c3f941819d8a 0x196e558880c8b27 0x126632c849913d1)) (q (w 0x5942964659898e 0xd9c68347df8ada 0x163c3ef4367898e 0x1ba4295458f8486) (w 0x29f2295caad05f2 0x18fe2de863f1316 0x172c0d981610b39 0x26bc342864306da)))) (q (q (q (w 0x103a2cec5070d06 0x185c32646e993b2 0xf40ce464d9502 0x12fe25f8764807b) (w 0xb041c484c506d9 0x136c18a42c18872 0x1fdc31086b90c76 0x68c0af8a66862b)) (q (w 0xe261278f368347 0x27ec07388c30226 0x188435c8315089a 0x13163638b24862b) (w 0x18741da80490ad1 0xc242188a23086a 0x188422a863b09b6 0x1fdc31086b901f6))) (q (q (w 0x188435c8201062a 0x806167878a8093 0x207c167c0651041 0x11a4406431590be) (w 0x1fe403287fa88d3 0xc2407d826c8ad3 0x1fdc024826d89b6 0x272c1b24049862a)) (q (w 0x1e2e16b8a0a8ecb 0x12440f841711b6 0x296c23b89608fe7 0xb3a4b0c82d1187) (w 0x1fcc18a497f90be 0x1fce0318e6a862b 0x18ec6b389af8f6e 0x217c03288211052))))) (q (q (q (q (w 0x27660ae88f09397 0x24ec074876d0dca 0x19441089cb0d72 0x207c42f86650c42) (w 0xc56411880b062a 0x207a262caf10989 0x22da372c31513aa 0x136c21a8f930a32)) (q (w 0x8e40b18260886b 0x32c07c8273001a 0x1e7c04d427390fe 0x3402685bb00d2) (w 0x353406580f9020e 0xb4431d86871f26 0x10d204dc4db10fe 0xb5c45b8273044e))) (q (q (w 0xb446b387b70136 0x217c0a388290c76 0x2fc19b8e8e8137 0xe643a08a3d0242) (w 0x281c3b583fb1902 0xccc04d882d08ee 0x1f3441081471b12 0x115433280651052)) (q (w 0x12418a86e50c42 0x208c405881f10be 0x12a45f18e268093 0x26e3458b4b04fa) (w 0xb5c18d829f0cb9 0x3bc3d285950136 0x20843fb868b0c76 0x314276409b80ca)))) (q (q (q (w 0x20b4090c2a908ee 0x1242c4809b04e7 0x1ecc49280568137 0x1a2c0a4893316be) (w 0x1ee40318e6480af 0x188402b844d13f6 0x9e45ef40578292 0x18c67e8c710096)) (q (w 0x19943e18b630a32 0x12e07787a50452 0xc560ac87050f21 0x30c4738d37057a) (w 0xaa454e8a5b08ee 0x3bc3d281b50096 0x16243fb82cf0bae 0x19404d814900ae))) (q (q (w 0x367c2dc404b8092 0x20b202bc7f708ce 0x1efc2a98057080e 0x12402584670fee) (w 0x2414169857a8097 0x1a2c499896506da 0x208202bc0651042 0x1484085409b877a)) (q (w 0x2084450887f0187 0x13b4062829f14ba 0x15c139882d08ee 0x23ba02bc0650092) (w 0x5944938269065e 0x26bc41040c58ada 0x15e03280570292 0x3f4424882d717c9)))))) (q (q (q (q (q (w 0x1a2c045863b0b82 0x22c04d84671a22 0x101c062408b81fe 0x154c233808b105a) (w 0x12e024804b00ae 0xe141b6405793aa 0x1a2c49985f30117 0x12402b88210137)) (q (w 0x12c032862108aa 0x2fc4a1837880af 0x28f47478e730172 0x13b41cc88270f9a) (w 0x175c45c8c8109e2 0x1a1a05cc47700ca 0x184c2bd88b70bd6 0x136c3d787df02d6))) (q (q (w 0xa7c13740c58ada 0x5ae197838f1a6e 0x199441686390171 0x15e025804900ae) (w 0x18ec3458933150d 0x10c41085f308ce 0x119c2a98407105a 0x28c48e81d28173)) (q (w 0x119c0b28553048e 0x20b40b580c483a7 0x188422a80b90136 0x8dc4eb409b88ce) (w 0xc7410481df04e2 0xe643ca872305ba 0x13b445c8c8109e2 0x1fdc31c847716aa)))) (q (q (q (w 0x26c246882d03a6 0x115402b8ff90172 0x1242eb86210096 0x12e22c8ede8093) (w 0x87401e8a3f0349 0x2a342b688f10576 0x12440f405782ca 0x3a3451040499016)) (q (w 0xc6c16c8f711102 0x26e44a82a90dd6 0x3412024c0491045 0x2e62a08f370882) (w 0x1244ea80071042 0x1a3431d88aa82d7 0x1bc040836c83a7 0xf74040c9b3013e))) (q (q (w 0x18541db8de68413 0x5062638f930282 0x27c036807f0365 0x270c25f84f51366) (w 0x1fe02c820906d6 0x34092805f025d 0x49643f84c701f2 0xf5c07a412f8282)) (q (w 0x1b4096800d1dea 0x874113807e843b 0x21fc09788b70606 0x40427e827680ff) (w 0x9be64e8820843b 0x1fc09782cd116d 0x9bc3e686ef0f6e 0x2084414880b02d6))))) (q (q (q (q (w 0x9a2097c049000e 0x20b44d4882513de 0xa7c3fb81d30146 0x13c3c140a3904e) (w 0x32c09281070f6e 0xb5c1898f710282 0x1eda092c0071042 0xaac0928ed900fe)) (q (w 0x1f3405181d3105a 0x2084097829f0172 0x1c0b5880b1052 0x1ea03fc81f0092) (w 0xef4416407b862a 0x1192051c16b00fe 0xdb41ea85c3094e 0x131c34b8de908d6))) (q (q (w 0x1fc34b857b0452 0x1c41080a30092 0x276446c40498092 0x126024881e80ff) (w 0x81c11282190e2d 0xbf446d40a38646 0x86446c40b98092 0xb0c17e8323044a)) (q (w 0x4be583882c824b 0xb0c19141418092 0x1bf417e87b70462 0x208c41487cd08ee) (w 0x12405c814113aa 0x12205cc0491932 0x3faa05cc0b91592 0x2e440f41418b22)))) (q (q (q (w 0x207c0248c9912fe 0x2e6003881e8093 0x5c40cd416b9042 0x74e35c826c8337) (w 0x255416c82111d05 0x2f4199823b099a 0x1ec743426d828e 0x78405e81ad0c66)) (q (w 0x51c37589550636 0x13946a7407b8552 0x160c7d5426f8dd6 0x1b9c137841884e7) (w 0x9be44a80150476 0x14aa0e4c15d0391 0x37d416c8f71069e 0x96403b42bd899a))) (q (q (w 0x1de18f84cd057a 0x28f41d18b130819 0x17a212cc46d08de 0xaf67398e510be2) (w 0x15d4166c8730a4d 0x278c19789928607 0x10743f080768627 0x1de0a3850316b6)) (q (w 0xa8c2158bc70a55 0x2ca218ac0770556 0x1c410433784ba 0xc0e14f8302869f) (w 0x3624277825909e1 0x52440542598c42 0xacc20b82590f6e 0x3364657882912de)))))))) (q (q (q (q (q (q (q (w 0x18ec33280e909b6 0x96641186210d72 0xec40ed838707c5 0x4e20edc06d0142) (w 0x154c12c41398c32 0x105c3c58af686f3 0x202c20b8960870b 0xe144284387870a)) (q (w 0x2044425884f1ef2 0x158c2a98379070e 0xdb21bcc7f70f9a 0x20b449289650b32) (w 0x136c49c880b080e 0x1241bc85070776 0xdb412c84a4870b 0x1f34074877712ca))) (q (q (w 0x96626d89391ba2 0x105c1dd89370271 0x1f34461882d04b2 0xe144058049082e) (w 0x208c02483790fee 0x101c2ef41398182 0x96609c80490ac6 0x208c12c8dd1059d)) (q (w 0x230209cc80b0272 0x1240c387cd01de 0x89c0ed42598272 0x966060825883b7) (w 0x153454480470d01 0x61c28385631116 0x19415f87d086f3 0x3040c383791ba2)))) (q (q (q (w 0x4e6024813904b2 0x96651c833d0a51 0x96219ec68d0cb1 0x22ec1a4816701d2) (w 0x131c00384e10f9a 0x141c2b183bb0272 0x1a3424c42598092 0x32743ea8f790fb6)) (q (w 0x9644148dd1098e 0x202c06081390092 0x4e609c80071042 0x7a40a5820d012d) (w 0x36241e4837b00aa 0x221c72740558e42 0x1a2c26b414b830e 0x83602485bd105a))) (q (q (w 0x1f3212cc8c31045 0x83412c87f70296 0x12409c85670b7a 0x221c353414b882e) (w 0x3040a5420d830e 0x3034536414b9016 0x9ec07083011e6e 0x159c0c388871c26)) (q (w 0x3043fb87cd0b7a 0xaa441184090092 0x52c09c85d70bbe 0xeec7d9414b9016) (w 0x131c64a86130c7e 0x52c1a78a290d2e 0x4e602481390ace 0x1a1c213842d0225))))) (q (q (q (q (w 0xc8c11281951322 0x152c2a4818314aa 0x4be09781388227 0x19dc0d980e90eed) (w 0x29541918327044a 0x141c17e81130b96 0x28c4e482b28297 0x141c08985cb14aa)) (q (w 0x6c2051c2fd0ac6 0x44e4148825066e 0x11dc08980a313a9 0x52c4ea40a39052) (w 0x20a40518553136e 0x208c09c8049025e 0x44e5428a808147 0xb3a097c0a30bbd))) (q (q (w 0x11c2a6414b8aa6 0x61c17b82810226 0x1fdc0a58a810c36 0x44e05181390092) (w 0x1f420a5c621164d 0x1b3c02a41958182 0x1aec3638c611ebe 0x2ec2ad87670dfe)) (q (w 0x1f6469a85d3002e 0xfb40608d510222 0x11dc6a7819500ca 0x44c0a588d30476) (w 0x12429780a3025e 0x1240158139061e 0x5e09c82c70272 0x5740c989a50019)))) (q (q (q (w 0x23cc52e85870492 0xae168896311ea 0x340d985cb1c8d 0x29742c3824902ba) (w 0xb444b188f511e6 0x340b4891280ab 0x61c4ae88e904f6 0x5c02487f7048e)) (q (w 0x15d4197887c8147 0x141c0b285270a52 0x4be15d81b28227 0x141c2af81650b26) (w 0x5c015882c8273 0x5c02a402b8092 0xae416802b0092 0x63c7b880910639))) (q (q (w 0x51c1e283650ea2 0x1b411380a080ab 0x1561e580548123 0x1ef2089c5630225) (w 0x11dc52288c90fe6 0xf0c4d482968297 0x51c3b58a071172 0x11dc20b814b0f9a)) (q (w 0x5c02481131052 0x208c015880b08ee 0x164c3098cd88297 0x5c26d807f0327) (w 0x177c0a5c0490296 0x378c2fa80d6832b 0x5c0e187f681af 0x271406b41b18092)))))) (q (q (q (q (q (w 0x11dc08988210222 0x1240a580170362 0x5c0928823032a 0xe34162826881af) (w 0x158c0b285270a52 0x336446c41118a0e 0x151a0a5c1691202 0x9c413a82d70196)) (q (w 0x8e430b861d02e2 0xd0400d8261033e 0xe342d181cd03ae 0x158c0b285270a52) (w 0xaf20cac0490a0e 0x84c52781430666 0x58c0a541b19dfe 0x6c43db88d7001a))) (q (q (w 0x20a43e689a910fe 0x37442638c9d1016 0xcf401580a3032a 0x35c00b8049098e) (w 0xae06b80071042 0x22e34b82030115 0x76414c82930255 0x17e460683911eaa)) (q (w 0xf6c4c4898b0c7e 0x22c09c898f06da 0x16f42b38a290d2e 0x35c00b80490056) (w 0x5c564834e802f 0x89c490401781ae 0x245419086e08057 0x207a045c015018e)))) (q (q (q (w 0x15dc5524017802e 0x1c2c3918eff1d0e 0x255435586eb0416 0x22a051c2a9028e) (w 0x9bc0a980038006 0x1c444b586c08117 0x159c2de820c818f 0x22e045889481af)) (q (w 0x3a8c3038f8f1d61 0x15dc3d88a7313d6 0x8ec29188810552 0x52e1c68cf68257) (w 0x4438e8027018d 0x293c1998103020e 0x38fa063c0d50286 0x54e0d783071962))) (q (q (w 0x9f434381cf04f1 0x185c0a9c1530502 0x230430e8546832b 0x6c65ef80fb0c2e) (w 0x2c6a0e1c2490c89 0xa9459a41cf88f2 0x76648a889483af 0x3a12101c89f002d)) (q (w 0x83660d82a70542 0x208c41387cd04da 0x202c12cc23b1052 0xdb2136c2030fee) (w 0x6a4650838d0b9e 0x18ec31e82d111ee 0xb5c34382938946 0x5c31d8d670f6e))))) (q (q (q (q (w 0x198c41242979052 0x28f445b837718ca 0x178c2d385ab0d0e 0x11b422b840d0aea) (w 0x199431084ef09e2 0xa66414863b082e 0x62a149c293002d 0x1a1c45b8c650816)) (q (w 0x14f441285010526 0xd1414c85dd05f2 0x11440658431086e 0x133473889a1053e) (w 0x359c0a387b7052e 0xfdc41488270f9a 0x1fdc13680170c76 0x217c10186210d72))) (q (q (w 0x62e405882309b6 0xebc45b82271461 0x2fd4341867f010a 0x2ee4065845084db) (w 0x253414b83b51342 0x24ec0a3801717ee 0xa4e332885f0fee 0xe5414bc2431701)) (q (w 0x178c23684bd1352 0x5c33284f109de 0x98214cc829082e 0x20940868165053e) (w 0x1df414c876f15ba 0x169c4ca8f710e46 0x1a0c34286170c5a 0x199449d82d705b2)))) (q (q (q (w 0xa66414882d0666 0x32c21b85190ed9 0x1ea43bf82070f6e 0x24ec14982991ce2) (w 0x1fdc3e68259028e 0x5c1fb86651052 0x217c101818b1386 0x5740ed418b9046)) (q (w 0x76e18588b70f5a 0x3e4a0c5c18b1015 0x62c31d830901f6 0x136c0c5862103a6) (w 0x24cc50b89f08317 0x26ac093425993ce 0x1284037805900be 0x1f32093c23519fa))) (q (q (w 0x1bc2fb42938406 0xa662a2836d001a 0x2f405b809b104d 0xaf60a3882d0fee) (w 0x814343822f1321 0x5c42e183d9010a 0x226c509836d05ae 0xdcc0808235024e)) (q (w 0x2dc05e81a90136 0xaf442687fd10a2 0x3fc0c5801704b2 0x96400b409b8526) (w 0xaf619f80c4840b 0x62c102c2051059 0x5942b6819e858b 0x1dc14f8b32833f))))))) (q (q (q (q (q (w 0x163c2508467104a 0xfdc20b866506da 0x1de00b81a90bae 0x20943f0841d0629) (w 0x27d400682bd08ce 0x199443f8077072a 0x175c00b83f7082e 0xb1441381470fee)) (q (w 0x208c04d82930316 0x26e3478bf680ef 0xd9c14583ab1d15 0x5c0c5843907ee) (w 0xedc2ea835c8317 0x270455488248517 0x226c509800d03ce 0xa2c21b80cb01f2))) (q (q (w 0x20b448182fd0982 0x5c1fb86650fee 0x20a40c5809b061e 0x10dc05782528137) (w 0x142417883b50c3e 0x24bc3478b11129a 0x1c72057c3f70c76 0x11b436081d71a9e)) (q (w 0x2aa441289c1016e 0x226c50981e702ee 0x171c00680cb001e 0x8ec26082fd13ea) (w 0x20a441387f7105a 0xfdc332809b015e 0xa4c0c5830f002e 0x3ec0ca827c8137)))) (q (q (q (w 0x49404d818b05ee 0xfdc65f409b8316 0x25bc17f40af802e 0x1fd46b38cd90f66) (w 0x3364759418b8c76 0x18ec4058d670f6e 0x5c50d809b1052 0x200c057818a832b)) (q (w 0x10dc16b80cb1136 0x6542e483530b6a 0x26c00b83f70946 0x6d400140af9046) (w 0x1f2c44a8939158e 0x5c20287db0f92 0x62e31086b90a5e 0x132c440862d14e5))) (q (q (w 0xb5c05e86eb032b 0x225475582a9028e 0x1fdc414882d1016 0x2bc101809b0316) (w 0x32d4080889a84a7 0xa2c16b81948517 0x2f449c8ac7036a 0x1ff442888950552)) (q (w 0x62c129884f1022 0x2bc35c809b0406 0x248c23f40af8c42 0x18ec50d8c830166) (w 0x7340ce40b38a0e 0x9440d981610a4e 0x172c33e800d1906 0x5c421b854b06b2))))) (q (q (w 0xfdc44d896d0196 0xb5c2838017135a 0xeec05986b90b3a 0x154c3fb8dd10a0e) (w 0x26c1fb8621015e 0x5c428a40af802e 0x32c44d8a1305ae 0xfdc2e48353086e)) (q (w 0xcec6c540b3802e 0x29520c5c4c1001a 0x1cc0c5812d19b2 0x240c0d4800d06da) (w 0x5c1fb8cbf0982 0x2bc3fb809b0166 0xe7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,252565157854753939993848487960),(2,220453289377796),(3,123703179010133),(4,118761551192116),(5,572025875844210733),(8,17593863946245),(9,27771541862351575932242049542045798232490286039045),(11,17114497145),(12,70126147137343280271925381),(15,1049457474729033893),(19,47832446869511),(21,113811064496264),(25,139102516093015),(28,65591236260552650184065161),(29,15101239449),(30,8560127016499953066036),(31,7969961817126772727860),(32,21104030014089462360109902238228889646),(33,8322211925),(34,2039904),(36,140203169316985),(37,53882311630898),(42,1967616586453945731687391428812817),(43,132506520330292),(46,3542193746401240424526),(50,66527433515093),(56,4686035980413466746912),(57,631421963849862080297905889333),(58,117111747215533),(59,5172583969057284454200448715268161),(61,2555893128923544553395338852343833),(63,17114185780),(64,8043717261626612711559),(68,2040039),(69,2535553769544134258031175299145752),(70,139096341798996),(72,114360820310152),(76,490945691066671136),(77,9408920467961177366649),(81,37783101264014817041489945),(82,77380587633869427754631340),(83,139104395894977),(84,3505268729757827711052),(85,155037179535383),(86,11601918239147480104742537701976965884848447537177),(88,16711688304),(89,631419243692949441487892308021),(90,115461271502995),(92,123709286195287),(97,84122707050628),(98,9408924971010579005492),(99,309519165739276821941115363345),(100,378330957209452548),(102,2089231806845254059076751081005060),(107,1148550411634532535),(109,16980287540),(110,84023517582450822507331602),(117,4058752127208035393543),(120,8560329705974398378119),(122,114360820310149),(123,564539045773468648962899058743),(126,118210252169351),(129,562985691509088288),(134,563003285842657312),(136,1080990919531438132),(137,8523427155094132138036),(144,4612122914324849532960),(145,9224371956932157210771),(146,17114341428),(147,132505447014545),(149,170159960874930894455067215619193787744260),(151,95669055684660),(152,563017027187785773),(153,38387158331941710465277956),(154,1153060607123554497),(156,132506655170612),(159,4612194981816908029997),(160,596757225082654602035285229700),(165,1135039063399112893),(166,106115153993840),(169,5172633491494854327312983044579478),(170,8486529200182671515712),(173,4612194982366663966756),(174,11611185204),(177,11074052148),(178,15369281588),(180,11610923060),(181,123709421158521),(182,1044961021926613044),(183,38387896282753508818911248),(185,571987392802971655),(188,70126220505415531740192793),(192,1067478470777938108),(198,1040455772629491847),(199,15089819488501457166344),(201,1148550411634589871),(205,96768030212135),(207,8892362064610836152372),(209,70124449825192925140762760),(211,100617260679231),(212,17114554581),(214,4648863265240792809516),(216,9408879931166014554295),(221,4686035998006323879961),(223,69825297080375),(225,1017933926738911284),(226,468429891147636781),(227,468430992873914404),(228,1085495065156059188),(231,563012082338471968),(232,7084121750183130882103),(233,631425591512845709466798653623),(234,136903760986196),(235,68725651234869),(236,37782031208729609245204504),(237,77077876446499320095637556),(242,4686036000755103023157),(244,30239925592079),(247,61026586763311),(250,129757876101284),(251,38388006967746293205311574),(252,378322711275036678),(253,4685941425712012869679),(254,508963389520125997),(255,16845865012),(256,139100503253044),(258,9408924967162287718521),(260,8302016714654820139143),(262,31132238206556100886937625),(263,277325772619590373231521382449),(270,255041340054112651657076809753),(271,8117436691073865973896),(272,1139543211641413822),(273,5152328794134201801638031211503752),(277,1148554810285105371),(278,1499188),(279,1085481871016599694),(283,33853944789822183766851600),(287,549493036447866899),(289,1031444175731146949),(290,4169459615997977272337),(291,12282388532),(292,12550823988),(293,12013690932),(298,1040449171868319797),(299,9335088446322269692009),(300,9408979020803647135957),(304,103366039732276),(305,12617924660),(306,11946721332),(307,103365100068916),(308,12617809972),(310,77380661420845722727334033),(311,2535548817783977116510075702648856),(313,4612140932572455116853),(316,8191322751510859112615),(322,69826370838587),(323,33539064520726),(325,4611978786491718869017),(330,9150598488138068787264),(331,8449599697538193727694),(332,65894390228328967268614289),(333,1031442526463271045),(334,106111194366006),(343,534855083486272505822936105063),(345,131951059804241),(346,106115557187636),(347,17114800321),(348,1085494519158989007),(349,12550701108),(351,140200014823577),(352,1153054010859249877),(353,12953559092),(356,1139543211641413805),(358,8707908163811157508148),(360,16980090932),(362,9298149910632295661621),(373,463922444504342535),(374,574474002033391397287658709164),(375,12953575596),(377,7121235915813681872988),(381,307038449662306733038871625760),(385,8560320664683168636980),(390,76774980764688875527520398),(392,468430991934496847),(393,70126146885093315647807548),(395,38387195193890916597440534),(396,4169459613796336648237),(402,38387859393796452441759781),(405,1139537163924217958),(406,77378373470574598805053541),(408,2535581006341135234067634657280044),(409,508942495712141344),(417,224853684854790),(419,572025879065714767),(427,4685941425715099918383),(434,224306412503116),(436,1121528813736173783),(440,1071983719068778662),(441,1008889889078911009),(452,100617327681673),(453,4685909891720541642807),(455,14228693133),(457,4686036001857030864941),(459,1567320846489067604),(461,55313042265361691200700503),(462,47834259382294),(463,9408979025202901401774),(464,454899300049502253),(466,12819292332),(467,572019281593229374),(470,524340),(472,932341889620869256),(473,972895731106570390),(476,314470925711986937148620578848),(477,9408884439714182652111),(488,37782732261570551944241191),(489,314474553005990655443782287404),(494,123709689569425),(495,51682885181459),(496,15100510272),(498,463918594066161671),(499,131956429430928),(500,1148557009912176828),(501,314474552415622775944287592494),(506,14351972260597132320786),(508,309514329482496960372060397585),(509,14610384306913283522592),(510,9224331408041292513412),(512,16711024704),(513,38388006873149258003284014),(515,70126146709437536547643445),(518,626472622134718654160500687036),(520,2097345),(524,28412966872745219692101636),(525,15053106167432971141196),(526,4464575992126815543303),(528,128103373414452),(533,1842040971433844782),(535,436899747228942415),(537,544997684231725141),(549,136905372737689),(557,896276805966422054),(558,38387859344250806676676633),(559,69827377619015),(562,1148550411231920335),(563,126459139006569),(564,7896161332229927927872),(576,37480722248663321169739820),(577,4575211414528975290444),(578,459410047710519335),(579,9297717512285738139702),(580,4169459613798752854093),(581,4685909891718528278553),(583,14698586300),(585,123709890928846),(586,77380587588826834210062549),(589,3800475183379724541977),(609,38387453335714109019439118),(610,2292073236158125441925010654543876),(613,631425591586592153365460287678),(616,1148550411634532545),(618,1148557009912373438),(623,3837386691975114579975),(633,572019281995980887),(639,65289853135177458511552572),(642,213861857525859),(645,314474552378742799696000426028),(646,76775645027646455489609894),(649,314474553374970580061811040311),(653,136905372737751),(654,508960088569380881),(658,38388006963242141405921340),(661,20937795382504471522075606384950853676),(664,38388006931717495716503634),(665,4686035998007196393489),(666,140202699579596),(671,2576138397908276654113774499119148),(673,139104932782293),(679,38388006967750691788636218),(687,1085494519158644788),(688,3320765255823653019654),(690,4685981958109330333718),(692,7896161326732369788982),(701,1153061708514386092),(704,8154420244067006873733),(707,15235252276),(709,1139543212379906212),(710,4685981937217938071569),(713,132506655146159),(717,4021822604766240997454),(720,3542202753600629358668),(722,123708011634800),(726,14496768145),(729,4685981958661636341798),(730,631421964366411451708906930366),(731,1139548160517644462),(735,8892375605649576943782),(738,6567603902323341697076),(745,218258762801158),(751,14362312789),(752,4575283472122811891761),(758,563012082338471996),(759,9408965510005503017137),(761,1148544363515281623),(762,53332421566486),(765,279807698175818434919547650064),(767,563003286044237856),(768,68726725288027),(769,77380144830940816575168676),(772,314474553042879642188718202902),(785,563005484933161020),(786,2576118579078961000193125115068422),(789,140754200338648),(792,4575346525265165926444),(798,139102651064516),(800,33854018585813373099032620),(804,139102986289324),(805,31133160660864922755940356),(806,1148544913673560247),(807,38388006967722100727685126),(811,117108055892020),(813,1139534415010627648),(819,98532140280550389485060174),(828,37783101295547713162223668),(829,9408979010907908071607),(832,1044935730005196936),(844,4686031508153813434415),(845,314470925970241356379577516064),(853,15053106176229332672544),(855,572025878663061551),(862,38387195238944507204976679),(863,216057591832582),(864,218254266122244),(865,633901471333153050184327233708),(866,213858904293420),(867,222652312633348),(868,37782363340203724858834988),(869,224851335888900),(870,563007134804648013),(872,117111747215505),(873,3252489),(874,3350793),(875,1002769818758124531896023425049),(876,3318029),(877,3186959),(879,3350799),(881,3252501),(883,247614305092998441762881314840),(884,1013428677710069966),(885,562985691106353184),(886,3252503),(887,508942496047505425),(888,572024226576769071),(889,15101255893),(892,3318043),(893,3350811),(894,508960090381033489),(896,3318049),(898,3252517),(899,10268885138),(901,3350821),(902,3186983),(904,3252519),(905,3285287),(908,216057927548972),(909,3320792278522472734724),(910,217707194990636),(911,216060075294796),(912,222105241501740),(913,224854020571180),(917,220458121805900),(918,2361457992901419450412),(923,14942295096402295554124),(924,2576175541549400078894363406999606),(925,34156213156219589218418733),(926,123709353566341),(929,1148554809278431448),(931,3187015),(933,3252551),(934,3318087),(935,623994323909329218578687262853),(936,222657145061452),(937,14942268070955837972498),(938,217709342736460),(939,14647120165776485146642),(940,14757823148216879308818),(941,15052948535398095282194),(942,4132476041012858945552),(943,4686036006802416959543),(944,999917327058567313),(945,30225359338372845508173830),(946,34155475169369098644045873),(948,216060880781411),(949,4612122914325856264217),(952,680113367083835445),(953,3318109),(956,1153060609606778932),(957,96216999362696),(958,3318111),(959,2398355982997856133142),(961,222656809082886),(962,3252585),(963,1026939476591558788),(964,1044962122311188663),(966,1148554808607285441),(967,391851654649405462),(971,3210111805282712813593),(972,3006759),(973,77380587633869427754893521),(974,1148539960636350516),(976,981903480318443653),(977,136904567333017),(978,140200014872726),(979,314473948469262345536983933006),(980,508960088569397265),(981,139103321989303),(982,12685000756),(983,1044961022799544372),(986,140204444491989),(989,1085493419445878836),(991,15369429044),(992,14610384289870383587374),(994,140203907670241),(995,67625804152854),(1003,4686036006805034360880),(1008,3837386693622905561120),(1009,127006345191574),(1010,136904768675864),(1011,106115557081140),(1012,9371513496330056687701),(1013,1085494518219284663),(1014,118210453495984),(1015,4686036006805437218917),(1016,563017030140936269),(1017,14429659281),(1028,869295345074798742),(1067,122106193817057960447385617),(1070,8523409190731657134287),(1071,131956831363177),(1080,463924093772251215),(1081,124807187562548),(1082,15235055668),(1083,14646994047942407692292),(1084,69827377741886),(1085,139102583955577),(1087,14429610036),(1089,38388006891177951707627582),(1090,2576175538829759720132764454305838),(1091,1071984270166614182),(1092,132506655170733),(1094,309516142871203859368608210966),(1095,11946803252),(1096,123314012683421475182051360),(1097,563017027993190445),(1098,562985691240636452),(1099,138003475005653),(1100,8855464076159304409142),(1101,34088551882774),(1102,18610956671574681050394325957069651972),(1103,140202162692249),(1104,10268893316),(1105,84122774151309),(1106,1148557009912430812),(1107,140203907358908),(1108,119305065365528),(1110,38083524775852071021019158),(1111,1157562001888608320),(1112,1085487370923614353),(1113,1148557009912299708),(1114,14905541237437054328885),(1115,17114325164),(1118,8117526774614506651700),(1119,1139543212245655604),(1122,69827377872990),(1123,4685981958111478079510),(1125,69827377872958),(1126,1148544913069760644),(1127,1148557008704381141),(1128,463924093772226582),(1130,572025878461554743),(1131,127008022601863),(1134,12953534641),(1135,116561924366471),(1136,12617670708),(1137,140203907539137),(1138,3320765255823988736044),(1139,563000534983155748),(1140,118209782014004),(1141,1581108),(1142,4685756755037546512428),(1145,16979886132),(1146,16979746868),(1147,1148538862936662068),(1148,104465886789779),(1149,8892375604550803234868),(1150,9445872497403912134830),(1151,534855082268683806469490794558),(1152,16845668404),(1153,14832804046),(1155,1121520017039097982),(1156,999917328870719671),(1157,139102718173331),(1158,12953354292),(1159,14161313844),(1160,4686036006805437251688),(1161,140200551833772),(1163,140204713124072),(1164,9297843613625530097688),(1165,118210453495986),(1167,69825498669118),(1170,16980353230),(1171,1044961020786016308),(1172,851250156950921317),(1173,981903480318476494),(1174,140202028417228),(1176,2619698896935045136423),(1178,16980517057),(1179,127007486173270),(1180,77077876478042664596930735),(1181,14967038078),(1182,69827377725500),(1183,571992890495352870),(1184,9445881516150522314959),(1185,170161290143531123540902925155333061099524),(1186,69827377741871),(1187,33854018585810625662386222),(1188,140203706269883),(1189,4058752127208774164559),(1191,307038449625372706996845379616),(1192,68727664648261),(1193,130307698565256),(1194,436884902009765913),(1195,572025328839942191),(1196,4685909891720541552693),(1197,32989040255012),(1198,118209782268051),(1199,11006279731),(1202,16980336855),(1203,571992890495336480),(1204,140200014692484),(1206,34088551882790),(1207,16980091054),(1208,117106310848599),(1209,727992162744884661441249083396),(1210,1031446924644491461),(1211,51682885673030),(1212,69827377856604),(1213,571992890495377446),(1214,4686036006804967399511),(1216,436900847075991577),(1217,140203236122769),(1218,8855464076159572877366),(1219,1843320),(1222,69825095983126),(1225,70126147029229946415054908),(1227,8892371075658247446664),(1228,314470321470447071964445335577),(1229,12953575613),(1230,14698586252),(1231,508960090515308561),(1233,2535581002712844998079120905904132),(1235,405370151186825285),(1236,131956697178221),(1238,127008962683013),(1240,15503515702),(1242,855784546192687254),(1243,125352446664809),(1244,631419243840446817494164095028),(1245,571990141984759834),(1246,1148557008704340113),(1247,58337607344201802940522545),(1248,1031445275377049733),(1251,4612235519711112765517),(1252,106115624304785),(1254,572017632325853206),(1255,37783101318059662709833774),(1256,1040437078246555702),(1257,8892375604547246407816),(1258,10201243701),(1261,136904298913985),(1262,572019281391788079),(1263,114360954527880),(1264,72543814246061062355009672),(1266,572024230469492830),(1270,16980582641),(1273,69517920663847982378786902),(1274,999917328870793351),(1275,120958896709765),(1276,270246217769164845),(1278,1148531715439894580),(1279,5608368711287790272536),(1280,1153060608667197633),(1281,70122309674080214276644917),(1282,572025879736918108),(1284,1148557009912316124),(1285,387356301359243317),(1286,1769625),(1287,572013781216280623),(1288,983142),(1289,30240126844950),(1290,4686036000755103006775),(1292,1139542655241158743),(1293,139103053717710),(1294,123709488275639),(1295,309516143240291881923102810137),(1298,136904768676053),(1299,136904768675993),(1301,140754200305877),(1302,14765490323),(1303,16712081633),(1305,1139528367697559616),(1306,33854018585804027250196524),(1307,999917878962200726),(1309,563017031214342189),(1312,16175079617),(1313,1153060607593291964),(1314,508960090381361169),(1315,572019281996062758),(1316,2576175538527602074710204653879340),(1317,1035949973442117782),(1318,34088551882759),(1319,562985690569318417),(1320,14227513369),(1321,118209782145156),(1322,12953559214),(1323,563017579560869933),(1324,495453140528439334),(1325,4612140935321771057205),(1327,1144046262788087982),(1328,38387490413869084560539692),(1329,468430991934283783),(1330,252558508504491642501588156455),(1332,9298113876332685008950),(1333,252558508393802167011315433476),(1334,1085494516071661704),(1335,38388006967746843095261249),(1336,116556621946973),(1338,1144053407936053374),(1339,17181450385),(1340,8781474434586324025489),(1341,7896161326732369723446),(1343,127005875388591),(1344,1148544911525994674),(1345,14631403599),(1348,1044962122310688903),(1349,2039910),(1350,11007057972),(1351,136904567349401),(1352,633902377916805766566206816407),(1353,9187050574587093590103),(1354,16711688345),(1355,136903493099656),(1356,136903627317395),(1357,999899734134145169),(1358,4612172460519162650677),(1359,990910129817362565),(1360,936854835097075848),(1361,55313890842610679671480414),(1362,160535408902181),(1363,1044961019443855493),(1364,311998673001197845845612339246),(1365,999905232900513942),(1367,4685936918815997894663),(1368,16980385985),(1369,67707778565886061436469312),(1371,139101174472878),(1384,139104932995288),(1388,1787959290313760772),(1390,1837530776884428881),(1391,69826371133531),(1392,123315119582654135588864081),(1398,37480722248671019093557292),(1400,34088551653395),(1402,572010485097603104),(1408,4575080794195117850668),(1409,4575067281746565644332),(1410,999917327528108167),(1414,572019281996062790),(1415,69822679752751),(1420,139100905013300),(1425,572025879736918076),(1429,4648867771589467684908),(1430,4648867771589669011500),(1431,572010484829118496),(1433,1026941675615436988),(1435,1148555359906676929),(1438,69825296998447),(1439,37480832969669508069965873),(1440,68726255427661),(1441,378344154771636230),(1450,68725651284027),(1453,3837386691975785865248),(1456,1639378441399312433),(1459,486445941273698372),(1463,127006546518169),(1464,468429892825489444),(1466,787368252881775604444546121774),(1468,69825297129531),(1472,120960709206212),(1474,572024229395554336),(1475,572025876515348512),(1476,4501496501875354517541),(1478,108312969494662),(1483,572024229395554366),(1488,1085494518219399313),(1491,68725181653069),(1494,9335137992517187502287),(1497,14905541230836763238432),(1499,999912929481638033),(1501,314465183056012789434441646124),(1505,1153060609002840252),(1506,25389656068923175989297158),(1509,55313042229327946379411543),(1510,1026939476592181380),(1515,1824027674583752780),(1516,1783495277937418316),(1518,136903963369685),(1520,77078356174462170833584300),(1523,563003284902903825),(1529,563012080190726176),(1536,1085487370991141009),(1537,508963937866588197),(1542,16174760113),(1549,463906499438460975),(1550,2089231806845254059076751080964100),(1551,468430992672694351),(1552,80274080768134),(1553,9799082121),(1555,292766964148076561),(1556,104465887019183),(1560,563017030878896181),(1565,100617327526020),(1566,572025879736934494),(1568,572010485164728352),(1569,140204444491992),(1575,140204444491929),(1576,4612194980716792520757),(1586,9335178527112722612397),(1591,136905372770430),(1594,140204712829121),(1598,508966138433806372),(1599,563003285842878496),(1600,563000535318634528),(1603,139104932864213),(1605,1153061708514443439),(1612,17114734785),(1614,15101255833),(1618,1787984030600568836),(1619,144128933447737351),(1625,118761551708365),(1630,628946084066479763374172848263),(1631,1040453574143393927),(1634,9335137996365948010660),(1635,4686035998007800373303),(1637,508960090515251217),(1639,122060555886739),(1642,4685981960860726730799),(1643,572025879736934462),(1646,999899734268543126),(1650,1139538264443338925),(1651,571992890830938160),(1654,14905478154053365456928),(1655,571992890495352854),(1656,571992890495377430),(1657,4685864843627626668057),(1659,1135039063399170237),(1660,999919528296767623),(1662,1085480221950484616),(1669,120960709206169),(1674,140204713124056),(1680,423386197419933718),(1681,1144046262788145329),(1683,1837521980522930254),(1684,132506654728328),(1686,1837528577726980174),(1689,127008962560183),(1696,119860458823823),(1698,563017029805056045),(1703,563000534513369133),(1704,391858251249369095),(1706,9335178533160573640892),(1707,563003835598651442),(1708,12282355862),(1715,76473781971626089083576337),(1717,125358017388679),(1718,17114800369),(1720,140204444491991),(1722,572025879535558743),(1728,423386198426525721),(1731,131957302001805),(1732,508960089911697440),(1733,138003474981060),(1744,139103322169557),(1745,125357547167876),(1750,3837377684774584754227),(1751,47833453633555),(1752,17181909233),(1754,33539064520742),(1758,20937105661722705870220209271324483606),(1760,47832447107091),(1762,69826370822199),(1767,17114587340),(1768,131956697145449),(1772,17181450428),(1780,1153054010859307213),(1781,53332421533776),(1782,508963937866604583),(1785,1819489987679658030),(1786,292766964148019217),(1789,38386900045993434027507756),(1792,53332622811168),(1794,4686035998007666155573),(1795,16711983320),(1796,3763342978061292322820),(1802,130857387729079),(1803,7084121750184204754999),(1804,12282159236),(1808,139104932864215),(1810,572013781216305199),(1814,3542193746401240399948),(1816,4686022496006420889679),(1819,1783478785128718412),(1820,13503521126143398363185),(1821,100617327837351),(1824,391847256133115929),(1826,70126220505421030774784055),(1836,391843405828792327),(1839,4685909891719199383577),(1840,572008833883758630),(1842,118759537975432),(1845,14429659272),(1846,118210453495974),(1848,436884902143983641),(1850,69827377856572),(1851,4686036006804967137335),(1854,34156176249234388490338350),(1855,14497276057),(1857,2089231806845364757556692634509316),(1858,255033179546553315131432206361),(1859,68723436593188),(1860,572024229798355023),(1864,14094360723),(1865,14295687315),(1867,69826370871355),(1869,68726725271643),(1872,1842020078028251140),(1873,68726724976693),(1877,4612122903329531928601),(1880,3763397025106856566790),(1881,139102986289297),(1882,423386197420032007),(1883,4612235519711716900941),(1885,1819524072808636460),(1886,779202459658715272),(1889,1153060609606721710),(1890,120959501041797),(1891,554003234286264358),(1894,240189082819664412155060797484),(1899,508963938873499696),(1900,508942496181723153),(1904,123616465476733266517180420),(1905,106115154198660),(1907,2361467000100808409132),(1911,68725584339004),(1912,563017030409134125),(1914,15101305038),(1923,572024230267854903),(1926,100615448576132),(1929,224855832338438),(1936,441397847553171511),(1939,508960090515578897),(1942,572024230469156911),(1944,563017030140862524),(1945,4686022496006420889647),(1947,10268852361),(1948,7305658333200229924999),(1953,16980353120),(1963,136904768757886),(1964,3320796782122099744774),(1967,563003834994483255),(1975,140204511453359),(1976,1819489987813892140),(1978,17181909221),(1985,4612172464368527310901),(1986,102266461061265),(1989,140202833617079),(1990,860257356205662311),(1998,508960090515693600),(2002,8560325178182092259462),(2004,3837386691973973352455),(2005,563009333223759925),(2008,72846340961463739788607638),(2019,999899734134145166),(2034,124807321936022),(2036,4169459613796068098093),(2043,9371981942711529709673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2716915 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c46681a90f41 0x26c1fb843910ba 0x30ea039c01700e6 0x294c21b828306b2) (w 0xcec49640af830e 0x167c091418b9702 0x244c1ac85b7001a 0x294c0578437060e)) (q (w 0x62c50d863b07ee 0x5c039809b1436 0x2be039862103a6 0x2422091c94f09e1) (w 0x26c1fb80af06a6 0x6c2057c073002e 0x1cc04d80af05ee 0x1ce00b8073143a))) (q (q (w 0x2e04006833b06d9 0x32fc43f81a91206 0x5c039809b07ee 0x17c0358ebc815f) (w 0x3cc1df800d07ce 0x17244fa8137116e 0x17242da8353086e 0x5c04d83f7015e)) (q (w 0x6241ac89b8815f 0x22f40ae82630b0e 0xfdc48682c31206 0x7fc2e48b36826f) (w 0x26c00b82c3026e 0x1ba2039c0af00e6 0x1cc1fb843910ba 0x202a039c0170136)))) (q (q (q (w 0x1de03988e300ee 0xe3e580031129 0xe0c16b8d8b0995 0x202c2fe8eab0942) (w 0xc0d4836d0b2e 0x101410287f70166 0x13442b3852f04b2 0x6d46068017113e)) (q (w 0x64c2de89490366 0x284a001c07700e6 0x5c438e809b95b2 0xa2c0ce82dd05b2) (w 0x1f4c44a8151002a 0xc3fe88511566 0x252460681b3036a 0x16f42b3889f0326))) (q (q (w 0x175c33280770a5e 0xe00b807304b2 0xeec03ac07506d9 0x6a43d682610c36) (w 0x16f44a481b302ba 0x5c03985670326 0x2422001c00300ee 0xc2400b83f71496)) (q (w 0x1cc06b800301f6 0x1a5c16040038006 0x136c00b80730006 0x294c47c800c8007) (w 0xfdc21e8cb280e7 0xffc07180b480ef 0x21c036800d0366 0x20404f80a113ee))))) (q (q (q (q (w 0x20b2036c2310596 0x13c4043c47712ca 0x25943588a76815f 0x138431083b91016) (w 0x2ce4148003105e 0xacc059808709d9 0x20a46c4836d015e 0x2be79b8e6a810f)) (q (w 0x11b425480b3999e 0x2eda05ac4f109de 0x202c074809105de 0xc41784a90772) (w 0x1b440540d780c6 0x11b423b882d1766 0xacc03180d709da 0xe543a880b50782))) (q (q (w 0x20a46c4808706d6 0x1f34001882f15ea 0x3f2036ca51103e 0x11b4059408785ea) (w 0x2a82059c4a909e2 0xf04159806300de 0xdbc1dc880b0166 0x2ce001882f1052)) (q (w 0x2841188bb31015 0xf0c031806f0ea2 0x2cc27783c10566 0x20a452887cd15ea) (w 0xdbc001881f105e 0x3bc085406d80da 0x3aec59e831c80df 0x5ba050c7511776)))) (q (q (q (w 0x27a059cb870a66 0x37ca04fccfd1a82 0xb7c18e831b161e 0x24d4405806f0fee) (w 0x333c4168bd71e6e 0x13c4236847708ea 0x2d6001882f0952 0x1bc79b83ff1d21)) (q (w 0x8ec16f80dc81af 0x2f6437680d70fee 0xc41787cd082e 0xf2c45887b681af) (w 0x484416896501ae 0x1f3405a80bb0782 0x75c37888e48177 0x1fdc317800b174e))) (q (q (w 0x8cc49a87ed105a 0x2d427180bb1016 0xc4178af50966 0xa9c18f40b58f9a) (w 0x13bc70080a1041e 0x8d467e40a196f2 0xf141b687b700c6 0x202c4b280a1072a)) (q (w 0x13b423b882d126a 0x175c3e680b509de 0x304001882f15ea 0x27a036c06d103e) (w 0x27e11a8cfd1802 0x1ba050c06300dd 0x1be13e824f1e6e 0x39ac094811b1e6d)))))) (q (q (q (q (q (w 0xb940f78674816b 0x86407d88088177 0xb7c50540d7844a 0x5243db80a10fee) (w 0xc41787cd082e 0x3bc17a806e8143 0x1b4050880b0f9a 0x20b416580b480df)) (q (w 0x2d6405846d08ee 0xb5c09e811b015d 0x105c25480e91416 0x1fcc15940af8f9a) (w 0x24d4179882c81bb 0x2bc27580dd0466 0x202c03787f7016a 0xc41787cd0142))) (q (q (w 0x1b640f80c100da 0x39b2037c003105d 0xa1458040a1830e 0x8bc26c8fc6815f) (w 0x21607d83d9010a 0x10340a9859f0a69 0x18ec1408187073e 0x1e9416987a5035e)) (q (w 0x38ea05ac67b0852 0x37613e8281036a 0x1984472859f1505 0x5fc0d9896f036a) (w 0x9f41408617049a 0x38e16b82db05c2 0x110c54c8f371cc9 0x282405a8d1481fb)))) (q (q (q (w 0xc3c236882b105e 0xee433a40b589c2 0x20ac04488270b52 0x48605a814708ea) (w 0x48407d896501c5 0x2d423a846f08da 0x20ac07e87cc816b 0x282205ac829016a)) (q (w 0x11b4415882f1276 0x3f62598f9c81c7 0x11bc07e87511765 0x1c72090c14708ea) (w 0x20942e981fd1b8a 0x16a4547817502ee 0x22441387cd12f6 0x38c090882b0fee))) (q (q (w 0x198205ac829016a 0x27b441540e38c2e 0x21414c40b5816a 0x207a042ce93046a) (w 0x15bc51240b5816a 0x20ac2a180b48243 0x4a62368bdc816b 0xb6410880151d05)) (q (w 0x3aac18f8c1b12b6 0x29c209bc23b0552 0x2d4416882b0252 0x54e2b88a24816b) (w 0x37616b80dd1d75 0x23fa0b7c3a51369 0x3aca0c5c2df0ee2 0x5fc0b74193835e))))) (q (q (q (q (w 0x6567f2828119ca 0x2d641580b50089 0x13246f48bad06d9 0x82461041b18d46) (w 0x37a41b641cd8762 0x206a0e9c4650d2e 0x10020fec81108ee 0x7f440642038bae)) (q (w 0xb241778220840b 0x83e1658a428413 0x83a110c41703a9 0x2d440586a108da) (w 0x21a423b8838841f 0x94648c87ce845f 0x4a44118a711059 0x27040064129841e))) (q (q (w 0x347628b80841f 0x6cc55b8c6484a7 0xa0430b824d02fe 0x96617a80fb1236) (w 0x38c4a9801b1701 0x5fc2b98ab702de 0x21c1408073030e 0x1ce17a80fb1236)) (q (w 0x4f2043c1291055 0x38e08d8a2d1336 0x158c28380f1041d 0x38e07980e28253) (w 0x32fc079c9ad0019 0x17c10f413d87ee 0x2a9a10fc9f700d2 0x152c1a9800d1a46)))) (q (q (q (w 0x61c3c480f112ba 0x20aa078c5630a0e 0x202c043828593b6 0x37b42614087816a) (w 0x1ca05ac2e503d2 0x35c3f6407384b2 0x7a615287c081af 0xb7c67880d10989)) (q (w 0x86c4b788fc84b3 0x1d8426c82990517 0x64e25189650326 0x1d82042c9650109) (w 0x3cdc08a42938992 0xb2c3508dd8822b 0x2754110882a8533 0xaf606b88008443))) (q (q (w 0x20aa160c6951ee9 0xb163e68a510a86 0x20b40fb8e071049 0x88420b882f058a) (w 0x20a44158089104e 0x381c628882483ef 0x20b4414878d1016 0x21c0fb8a511a2a)) (q (w 0x7de41587cd0442 0x1160fb80451055 0xaba0c5c5550315 0x20bc0c587f701de) (w 0x155454a880b0886 0x209c4148a8f104a 0x26a47d540ef8112 0x202c0778d15105a))))))) (q (q (q (q (q (q (w 0x2a542218087151e 0xeca022c0451056 0x2942043c00d01da 0x11441587cd02a6) (w 0x110c2b8862881db 0x116415804501da 0x152c0d785cd05d9 0x141c2b181870a1a)) (q (w 0x21e44a28ee681db 0x8ec6de40ef896a 0x15dc5b3415381aa 0x8fc60e418b934e) (w 0x7de0a28ca6835f 0x74e24b81a903a5 0x18bc49e859b0ca1 0x8fe0c38fb08443))) (q (q (w 0x3aea157c4790c45 0x3552162c31b1bea 0x4b44d6801d1b16 0x9fc1c48680803b) (w 0x1c1a13fc567030e 0x88a073c0e71d26 0x128c7594223860a 0x8419d83e2858f)) (q (w 0x3d4035815f0762 0x237c2964021844e 0x274c0b085910322 0x38479b406b8ada) (w 0x3d6301814081c3 0x69429382250b45 0x57e02288208283 0x5864058a950f99)))) (q (q (q (w 0x22443182991029 0x197c31689e48323 0x12c416584a30d42 0x89e4108823105a) (w 0x64411388af0821 0x646022882b1016 0x64441e82991019 0x11441588210086)) (q (w 0x205c14c88688323 0x231a0c8c82b0322 0x19d416b81950196 0x397c3fb84b10b52) (w 0x12c42aa8bca832b 0x20942b78194844f 0x208c72f87f7044e 0x1e6c04e41959516))) (q (q (w 0x135414580831b0e 0x147418d87b705ae 0x22cc4528ec3053e 0x128c417863b0d12) (w 0x1144158821032a 0x20e4118191028e 0x86034802105a9 0x452041c0831059)) (q (w 0x10c45487cd1216 0x27602280831042 0x2743ed84491419 0x13b2041c82b0106) (w 0x10c40f409d85f6 0x1140c8c821022b 0x1252041c8290106 0x20b4222869f0c56))))) (q (q (q (q (w 0x10c40f80831056 0x2aaa041c0451042 0x643a7419585ea 0x3b8a00cc167067e) (w 0x11c40eb42279d26 0x87c61185808593 0xb3e74982270462 0x57c508897d1045)) (q (w 0xadc41742ed8106 0xade41582ed1016 0x25a2176c2a919d9 0x11b44c942f19e1a) (w 0x6600c8167067e 0x191c0c588250ade 0x64412418b880a 0xbc40c585530aaa))) (q (q (w 0x1d4417687f71d26 0x20c15486471056 0x20bc25784ab028e 0x17b40af8a110962) (w 0x6604182b70552 0x8209bc147026d 0x191c74982f11846 0x1fdc276846d0106)) (q (w 0x1edc61e882f026e 0xc3c00c851d1422 0xadc0a380830552 0x22a200cc8291046) (w 0x1f32010c019080a 0x640108137941a 0x863568a2a8033 0x62e41580191016)))) (q (q (q (w 0x211473b87b51091 0x644158089008a 0x33cc43242ed8106 0x241a178c0890e86) (w 0x125c22282f11cee 0x62c415801905da 0xb6c49842ed8106 0x2c3466b8a4705c2)) (q (w 0x310c412882f027e 0x20c1768a8b1c0e 0x62c4158019088a 0x62e01d87cc827f) (w 0x664148019027e 0x207c412856f080d 0x20c15b80191056 0x2a7440f413f9046))) (q (q (w 0xadc00c813f0aee 0x192a00cc8230106 0x20e23c84e507be 0x664c380191051) (w 0x17c034899d013d 0x27344cc8d2080bf 0x80c00c413f8962 0x68c0b742039056)) (q (w 0x308c11a81a50446 0x20ac6d8801882df 0x20b403887f68347 0x20ac00c81a30d3a) (w 0x33cc3fe40718406 0x1aa41018071028e 0x20ac0af80190346 0x20ac0d18691105e)))))) (q (q (q (q (q (w 0x1a7441640718032 0x88e41580190346 0x1b1c30b800f07f9 0x1092007c0dd04fa) (w 0x17fc05e80b70c96 0x3762588c4108f2 0x32c06780d3001d 0x20ac0388a8b01ba)) (q (w 0x80c1118eab05ae 0x208c060881f02be 0x6441581a30d52 0x5bc02f8e18801f) (w 0x3c1b98a511d26 0x80c2b880ff008a 0x640d186a90d22 0x1a44417882b00e2))) (q (q (w 0x3e00c882b0346 0x20b440f8c871045 0x3c3e6405f8086 0x3c454813680e3) (w 0x642b88a02801f 0x11441080431056 0x33e4118203001e 0x208c1018a5b0085)) (q (w 0x114410800f019e 0x6441580710896 0xa5c0c6820e801f 0x33942518649145a) (w 0x6624785070ac6 0x11638e8eb10135 0x2d200ec01d1b45 0x2992038c23b03de)))) (q (q (q (w 0xb7c4bd8967161e 0x2b6437a409b828e 0xa44256889b0232 0x5431b81bf05c6) (w 0x2d611d80b712b6 0x2dc60e81c10649 0x3c11d895b002a 0x3760dc8fe8819f)) (q (w 0x14143088deb07e9 0x19ba09bc1590e06 0x3b20afc5af0966 0x3a4c0c940ed81e2) (w 0x5c422d827881e3 0x3ec55182810952 0x5be2d482f51236 0x203a0c6c32b10c5))) (q (q (w 0x21da0c9c84718ea 0x75c6a7871d1656 0x2f412c41a38476 0x80e558880e83df) (w 0x211a107c65b1079 0x368410742038406 0x93446e42038406 0x83e17a827b0646)) (q (w 0x263407780d30c9d 0x32077c62f1476 0x1a47864223997e 0x24416a8cdd046b) (w 0x133c4c18c2307ba 0x4d41658180849b 0x162c35284a31402 0x6064b281b0826b))))) (q (q (q (q (w 0x6c643280031089 0x1d64b282d300e9 0x9664378003108d 0x2f405b84e9026d) (w 0x8ec317895b127a 0x161473a42798016 0xaf440a4281855a 0x166c0eb4297908a)) (q (w 0x6ec3fe42b79d46 0x212c4d68e18857b 0x61c0da8ef11f62 0x21344198ebb0ace) (w 0xdf40f281bb0dae 0x18bc61882a9127a 0x9c215eccf3057a 0x265a138cb2d1d62))) (q (q (w 0xa9405a42d39846 0xbb611d8e8485b7 0x33611d8c1b0199 0xbc615389f919cd) (w 0x2c04179caa512b5 0x2b7448f8ee705eb 0x2f5c66582150bd2 0x1c9c39187210902)) (q (w 0xbde38e87050e32 0x19d42f18d2d0df9 0x28442142f98bf6 0xbfe3fb8e1505f7) (w 0xa5c17c83018b4e 0xf2458082f31dce 0x1c7438282f706be 0x2f470442f38e46)))) (q (q (q (w 0xb8c578896d149a 0x414080803685ef 0xd3402584ed05f3 0x2b7403c8bd702f6) (w 0x1b6c38687470a0a 0x1c2438583cf0792 0x2dc0ac81370e06 0x30412f8763002a)) (q (w 0x4de31b815f047a 0x4dc0578301052d 0xbd209bc2f305ee 0x216a179c71d0e0a) (w 0x2dd217ac84b0f56 0x8541e388e50c6a 0x1c9c24085e30bca 0x19d217bc7190e66))) (q (q (w 0x2132180c2e70972 0xbd470a88630f56 0xd8418043058fee 0xc142d382f706be) (w 0x1c643c0873305e6 0x1d62179c1370e46 0x1df430884b907de 0x1c3c38a87130ed2)) (q (w 0x2bc44b68a4d02fa 0x6fc1718dc50746 0x208a17bc637047a 0x30424382038406) (w 0x4de09b82f305ee 0x12cc2f283c915d9 0x2ec58780710c6a 0x209205dc5b10de2)))))))) (q (q (q (q (q (q (q (w 0xbce3fb88271c2a 0x297c3fb8d3305f5 0x175c05d829705fe 0x2ee09b81dd0cca) (w 0x179476b83750b41 0x1c62d88b0f00e2 0x297c3fb8d3305e9 0x19d403883050ba2)) (q (w 0x2ec34c89570c6a 0x175c09b81dd0b62 0x29ac4b640718cca 0x39f456e85e88177) (w 0x37ac5c485e8826f 0x145c305846085eb 0xcd417a85d909d2 0x332c10a813706c2))) (q (q (w 0x1d142d7866d0cd2 0xbd638c87270e46 0x12242fd8bd715c1 0xa408382f503ee) (w 0x2b644ad81171426 0x1c740228b010df2 0x2ec17187230e42 0x8ec06080bd016e)) (q (w 0xb9e173891e85eb 0x7dc1bf802d0129 0x8540a286fd009e 0x1c8c4728add026e) (w 0x1ccc17387190e4e 0x13e39087190d8e 0x46428f825d0521 0x1c6c09186f70bb2)))) (q (q (q (w 0x207a04ac23d0e56 0x954039c82d00e6 0xf24278846d0fee 0x3c2eb8621012a) (w 0xd3403c8036812b 0x1b0436e807982f6 0x1d5438f87110e96 0x1c343a380788233)) (q (w 0x1c9435f80798db6 0x15e42f482150e4e 0x5142738119026f 0x19cc04a81050202) (w 0x13c14b86370182 0xbd42d780bd016e 0xf2409b409580e2 0x27408281010232))) (q (q (w 0x30404a866d1996 0xbd42d780bd016e 0x1cc1ad409580e2 0x1f8c2a88047126e) (w 0x12c28087f7030e 0x11e007862108da 0xcd45a180790e7d 0x4042ec860b0a2e)) (q (w 0x13b42758461020a 0x332c16b828d008e 0x2541b084ad123e 0x13c11e8637052e) (w 0x16bc06080bd016e 0x1c417a85d70b4e 0x85428785e4808f 0x120c39486110dfa))))) (q (q (q (q (w 0x19bc2568bd70152 0x13c11e863704be 0x2dc05e80c10912 0xa3c2fd404f815e) (w 0xf0c1d3815f1996 0xbd4023804f0966 0x14441c0404780e2 0xf342f48611011e)) (q (w 0x1c844728e7d0ea6 0x17642ed8096809f 0x19c19a860b0a2e 0x19a4027836108c2) (w 0x1c8c3a285af0cda 0x912027c7210db2 0x1792033c8e51cfa 0x1842039c5e30126))) (q (q (w 0x19c31a866f0152 0xea4318861080cf 0x19c1b183c70ea6 0xd403985790a1e) (w 0xa4083814f009e 0xe5c08b8a13005e 0x1be43808ad912b6 0x1c740228b010eea)) (q (w 0x2ec17187230e42 0x8ec06080bd016e 0xd65c4825e805f 0x20b2027c60d1b59) (w 0xbc14e40678406 0x19a017c04700e2 0xb40f840478182 0x940f8402d8062)))) (q (q (q (w 0x2d8401681070052 0x78c01b40258246 0x4042738ded0bce 0x1d2c1a68025020a) (w 0x1d5428b87930686 0x269c302875106ca 0xe9c796891f0cea 0x9606085b10912)) (q (w 0xd433582f90139 0x1d5c02782b1069a 0x269c39883430e96 0x3043a883650eaa) (w 0x179c1e18adf016e 0x79c0f681e10bca 0x16c40d58489004a 0x96038802f008e))) (q (q (w 0x20bc00b80030325 0x964058025001e 0x84c4cf83cf0d35 0xbe2d382f2805b) (w 0x207c3fb80f10f6d 0x18d456e4031905a 0xee457085e2806b 0xde74b87230902)) (q (w 0xdc1e480990bc5 0xb1c3fc402f805e 0x61c0c188070f66 0xb1c1458a78806f) (w 0x1fec42387b90946 0x209c01b80311062 0xd427740378b4e 0x122439183b90cde)))))) (q (q (q (q (q (w 0x30401780371d2e 0x51c22e86b7005a 0xc3c2eb862109c2 0x25ea017c00f0cca) (w 0x208a01ac2df14ca 0x208401bc81f1b42 0xb7c05d4047890e 0x3040178046809f)) (q (w 0xbe05e80b7009e 0x359c25189bd0f71 0x5c001863b008f 0x2102027c00f105e) (w 0x20bc00b8003119e 0x13e00781b1009e 0x962023c0471081 0xbe007802f009e))) (q (q (w 0x3b5c7968e710f4d 0x16c44ee82e10bce 0x11a027c20b19aa 0x5c001863b119e) (w 0x13c0d88259105e 0x960078025005e 0x256c0a881351015 0x2ec1718b01005f)) (q (w 0x20a441380b7017a 0xac40174047804a 0x6ac0b980050e5e 0x20a405e80b7008e) (w 0x1fda002c025104e 0x1fea017c80b0fd6 0x14017880f029a 0x94413800f1052)))) (q (q (q (w 0x16060882d103e 0x20b44058ab11045 0x11e0378820805f 0x8fa002c00f000a) (w 0x26c42df80fb00ea 0x3c416806d0fee 0x209c410804f8ace 0x19e007845d1052)) (q (w 0x20b44118f430301 0x9403388211052 0x1bc0074005800a 0x1600280259042) (w 0x94c09e83591979 0x141c16584a3145a 0x154c405806d136e 0x20b400785d70006))) (q (q (w 0x20b4053806c80cf 0x19c414800f1016 0x4a2033c827000a 0x7bc4db87f71d26) (w 0xa8405a4071801e 0x1c441440738136 0x20b4036804f0946 0x19c0398147001e)) (q (w 0xda002c827000a 0x20bc002882d0182 0x16410800f0006 0x105c027c2550319) (w 0x72002c00f000a 0x824165812d0032 0xfdc251880b0826 0x20bc060881f05e2))))) (q (q (q (q (w 0x202a00cc00f0006 0x3200ec7f70142 0x93c036849f153e 0x1364141882306da) (w 0x3ec1d2829312ca 0x37d43db88d70ec2 0x3c0da801d054e 0x209c00c89b10fee)) (q (w 0x3c027882d000a 0x33c06e80ae800b 0x8ec0fd85a91b8a 0x6405388288033) (w 0x3c297880b04ae 0x1fdc0b7814c8033 0xc12b882f0032 0x14bc410880b00da))) (q (q (w 0x23200cc005001e 0x6600780190086 0xbc418d82a10199 0x2f441782df19e2) (w 0x760078003028e 0x156435b802d0061 0xc3c27086210bae 0x6400e8003028e)) (q (w 0xb6202800f000a 0x27044ba89f50019 0xb12018c3f70486 0x10740e386c704ba) (w 0x1edc1978031104a 0x3a4404289651702 0xfdc3fb88290946 0x51c05b80bd001e)))) (q (q (q (w 0xc45c0404f803a 0x119c25189651d26 0x3c297804f0fee 0x1400c802d003a) (w 0xc417800f00da 0x21ec0074003801e 0x832001c0030322 0xb6417640058476)) (q (w 0xc7c18d895b036e 0x8ec60d8147000a 0x6600b8a74800b 0x14fc33a86051295) (w 0xda00ec2df1e0e 0x2082001c0c10006 0xc060800f011a 0x2c8c13c4003905a))) (q (q (w 0x175c3588329053e 0x199427086470c42 0x38c006402d801e 0x240c1b6821f09a6) (w 0xb441481271742 0x1edc0148231020e 0x3440fb82d71426 0x1b40228023149a)) (q (w 0x2c41088271016 0x3c31786f105b6 0xa605e80c10006 0x208440580d70fed) (w 0x3a1a014c029005b 0x3b9c3aa8b23194a 0x28ec0af80ef0a16 0x21e405e862f0fe2))))))) (q (q (q (q (q (q (w 0x2cba018c6af0962 0xde258845f1b02 0xdc4a382c90159 0x35d443c87f10062) (w 0xa424584b10d5e 0xc0dd80030c5e 0xc600780470053 0x3ad408384e50345)) (q (w 0x284c0f38e091cb2 0x390406a80bd016e 0x3dbc52a40378476 0x6a43d0820f0c2e) (w 0x26c43fb82271502 0x114c405881f105e 0x7dc1a1404f904e 0x30401b804e80cf))) (q (q (w 0x3c31084e1082e 0xde00180290062 0x2272027c017107d 0x2f416c80b70146) (w 0x51c3758eab0552 0x17f41c18dce80e3 0x26a426585bd0ace 0x20bc0fa8415112e)) (q (w 0x15d4323882708a6 0x3a1c751846d02a2 0x81c03881ad03ae 0x255437582d703c2) (w 0xc3c15481471d56 0x105c060804f006e 0x138431080290062 0xbb2014c00f0006)))) (q (q (q (w 0xb6c005823b141e 0xa4016800f008e 0x6ec023402d8006 0xb60078003005a) (w 0xd940f484711279 0x1fc405e83430d82 0x3a2435784b107be 0x1582018c62f155e)) (q (w 0x287c0d184af08f2 0x5d40bb80bd0bea 0xde01880d51426 0x65435580cb00cd) (w 0x1e843db84dd028a 0x1fdc11382cf0352 0x1884229880b105e 0xc4027841709c2))) (q (q (w 0xb401b800f0182 0x106a01bc0030052 0x20c212406788f2 0x13ba038c5f509ca) (w 0x202a039c4af0622 0x10ba03ac82f114e 0xa7c03a4079983e 0xd0c75081f68107)) (q (w 0x19c4484085817a 0x41a042cbe7010a 0x3b84750860b1f52 0x11c4033864b0686) (w 0x1cc05b80bd08f2 0xdd40418654811f 0x13b427884ab0eba 0xc40398085011e))))) (q (q (q (q (w 0x4c40ac40739052 0x3a843e3860f111a 0x19c325870b1dc2 0x70411b409388f2) (w 0x24c27888e70caa 0x21403a829f021a 0x2dc05e88290062 0x21600780730aae)) (q (w 0x181c09880830ec5 0x12bc43882eb0c1e 0xc40398557010a 0x1d8a039c829001e) (w 0x194c12d87c70696 0x1d603a829f111a 0x14ac7c185830c95 0x2dc05e882900ea))) (q (q (w 0x3512041c00f03ae 0x1e4041408594ae 0x21403a85570a06 0x1cc08085f500e2) (w 0x20a40078031017a 0xa40168003006e 0x23c2ab807a806f 0x3c00281470146)) (q (w 0x140f081ad03ae 0x51c75589550dd6 0xb401880370552 0x103a002c0030052) (w 0x1bcc4114029892e 0x3040028821103e 0x83c4948824805b 0x202c4d887f701da)))) (q (q (q (w 0xc633285d7104e 0x202c417864d0fed 0x1fda01bc823104e 0x1c6411880b0b4a) (w 0x209c4db8a2d01e5 0x39d4236829f001e 0x144c01189cf12f2 0x19b44c68045096e)) (q (w 0x1bc4171881f0266 0x18bc51d8e4101aa 0x2f40608031001e 0x1c22011c003005a) (w 0x19440ac857d0e6e 0x181c51d815312b6 0x2aa40d18d5108b2 0x35450981e71c12))) (q (q (w 0x8c01b823b1c82 0xb405b80bd0182 0x202a011c003000a 0x20a441180319482) (w 0x6ba011c0050046 0x389400582e3017a 0x18bc11d8e410936 0x3adc0758560806f)) (q (w 0x18bc2ac84f30b52 0x1c2022c00f068e 0xada01bc045006e 0x1dd4174847d06be) (w 0x30435f83430e66 0x5dc0ba81a30096 0x35424d80bd1426 0x1fda022c23b1c82)))))) (q (q (q (q (q (w 0x208c405882f1f16 0xb40118037008a 0xd42011c0050006 0xfc44c6841f01a6) (w 0x11f2016c363096a 0x1d343b9802d0182 0x24f473a88b50afa 0x125c126402d8552)) (q (w 0x1fdc3db81a91d26 0xc3c3238827105e 0x1c02782a90dde 0xb60168823001e) (w 0xde007855914dd 0x24416a82351535 0x3a4c24b8c2307ba 0x1fdc3db84cf0352))) (q (q (w 0x13c4118647105e 0xc3c0168433006e 0xb6154800f0dde 0x382451d86071aa1) (w 0xde16e823b0256 0x300c02585ab00b9 0x156424d82ed0e76 0x2f44d180b7006e)) (q (w 0x30416c82dd1426 0x8ec44a8e4101aa 0xb600782a9005a 0x8fc41281671e19) (w 0x1edc0da828105a6 0x1b5c74988571d76 0x1fdc40f856703ca 0x33cc01688271052)))) (q (q (q (w 0xaa449e8e7506fa 0xaf201bc00f000e 0xb401b884f0182 0x20bc3e28828806f) (w 0xdc4118045904e 0xc0028023005a 0x4043758eba806f 0x1b5c25a898d10f2)) (q (w 0x39d41be83470442 0x3c00382a9127a 0x133c0e9404b9046 0x13c417882900bb) (w 0x12c411800f000e 0x8c002802d006e 0x1bcc40f40038006 0xc06088210047))) (q (q (w 0xe3e680051046 0xa002c04313fd 0xb64118821193a 0xde411803b0005) (w 0x207a025c03b1045 0xb44118007006e 0x43c001402d801e 0x1c639e88a1006f)) (q (w 0x1fdc039c0e70005 0xc07f808a80eb 0xcc4168079805a 0x1d400784050a5e) (w 0x97a03dc00f008e 0x20e00180ff03f2 0x28da042c2c70f71 0x214423408b887a))))) (q (q (q (q (w 0x19d40a484a90116 0x7740ef81eb063a 0x293404182a1006a 0x226c06582f1127e) (w 0x1014297802d0006 0x1ec03a82df0476 0x1ec16f852f03ca 0x331c416403580ea)) (q (w 0xb403d80350066 0x13fa01ac075001e 0x25c4012407b8ab6 0x1c444b94085801e) (w 0x364041408b8dc6 0x3fc20c40838476 0x8ec12f80150006 0xba423c81d6811f))) (q (q (w 0x284c0f3808f1c6e 0x22c39a80831136 0xc07f825f002a 0x202a00ac02d0476) (w 0x46c01c408b806a 0xbf408589c91e6e 0xdc13881dd105e 0x8ec45680cb01b2)) (q (w 0x5415282ad053e 0x14bc2028035004a 0x56001808b010a 0x20744e882bf0fe9) (w 0x960018035002a 0x540128b6f0fed 0x8cc35840158006 0xb5c14f8323064e)))) (q (q (q (w 0x13843108879011e 0x9600784b10cca 0xd4202880b105a 0x3c019802d002a) (w 0x38453640358fee 0xc119803504fe 0x1ac420840358116 0x13843108035006f)) (q (w 0x5400780330cca 0x39fa00ac08b005a 0x544104035887a 0x25da00ac003006a) (w 0x35d401281bf1492 0x2c323802d0962 0xa005c62f0de2 0x3c310844d141a))) (q (q (w 0x1b400a802d09c2 0x560078015005a 0x2052042ce050ff1 0x9ca03cc01500f2) (w 0x12ac391875100ce 0x23c16c8f71095e 0x9bc1d082a903b2 0x8ec00180ff1836)) (q (w 0x20b420280791016 0x1b9a03cc00f0066 0x1a5c414807b1806 0x3fc27b84f90782) (w 0xaa4223800f080a 0x225424b84cf0006 0x250424984f880f7 0x133c03d885f0d2e))))))))) (q (q (q (q (q (q (q (q (w 0x111c00a880b105e 0xcc416800f0006 0x1e603c8823001e 0xe203dc015104d) (w 0x89408581b3023a 0xc8c4e480cb0432 0xe6187829f115a 0x79c21183d11655)) (q (w 0x2f1444d8a1307e6 0xbf450680390106 0xc3c11d840501fe 0x20bc64c885f14c6) (w 0x1ec00780150006 0x256c2718c028073 0xe46a782ad011e 0x20bc64c885f1052))) (q (q (w 0x3c11d8405002a 0x1e40078033105a 0x208c22380708073 0x11c001803900e3) (w 0x1fda01cc075001e 0xe44058075998e 0x12dc25a8e2c80f3 0x39d449e887906fa)) (q (w 0x202c20282df0552 0x20b401c80790fee 0x1fda03cc00f0066 0x10140388025804a) (w 0x1e400780330072 0x3c019882d0006 0x21201cc82100e6 0x20a038c80b198e)))) (q (q (q (w 0x202c0038cf10552 0x20bc038882314f6 0x3c00a80390092 0x175c298800a80e3) (w 0xfb4032885f0fee 0x5400784b1004a 0x2e4411400b8c8e 0x644038800b004b)) (q (w 0x5401c8049105e 0x1af4730400b801e 0xe4024882e80e3 0x207a00ac00f002a) (w 0x2c135803912b2 0xe40078025002a 0x11cc441400b9042 0xd4036401588f6))) (q (q (w 0xb400780030016 0x10f400480868007 0x26001829b07ee 0x90c0d980030385) (w 0x157c15c85930f76 0x32005c0030a0e 0x33dc0a088e11512 0x7d44d687af071a)) (q (w 0xc0b285070ac6 0xc06d882c801f 0xcfc4ba8222804b 0x397c3fb402d87ee) (w 0x118c67c40399046 0xa6c546836d001a 0x2421e8d0b00ee 0x208400181650f9a))))) (q (q (q (q (w 0x240e880248013 0x240c588228013 0x195a004c00311d6 0x52c29440498006) (w 0x94323856303ea 0x104a036c00302ca 0x6a47b782431206 0x2404487882f00fe)) (q (w 0x26004800302ca 0x1e7447b8c2313bd 0x1ce00184cf092e 0x1de00181651219) (w 0x39c40a388930165 0x3a2403b880b05be 0x208c005862f104e 0x20a40128821008e))) (q (q (w 0x24440af88848017 0xb8c172862f1046 0x9466b85a9187a 0x1174007880a80f3) (w 0x943238823104e 0x3e00585d700f2 0x1b43d782670059 0x156441088270a0e)) (q (w 0x175c0b2800f0aa6 0x2e02380030016 0x224c5cb80b31ce1 0x3e31782df028e) (w 0x22016c0031219 0xaec606400b8016 0x20a40018165033e 0x39640648dc102e2)))) (q (q (q (w 0x51c0838011009a 0x2400580d5080a 0x13603b880b0006 0x6740b8895f04e9) (w 0x3540b2856d0466 0x134411406d8006 0x1d442158cec809b 0x3241f9839d0d56)) (q (w 0x73c08380111cb2 0x3542fa81470666 0x1014012880b0006 0x134004800b00ee) (w 0x1bcc410400b9046 0x209a03cc00b009b 0x5e43c782770a76 0x35431782df1e0e))) (q (q (w 0x1ec02e882e80f7 0x942b6806d1016 0x2c00480791052 0x1ec2b1882680db) (w 0x1ca03cc0d50aca 0x12ea039c1a907ba 0x36bc1ce85391aae 0x3241f98dc107be)) (q (w 0xf9476c8f710efa 0x3540a18011149e 0x98411c80c70006 0x1cc3db86ef053e) (w 0xc41784e1080a 0x1340b2807900f7 0x202a026c003004a 0x2c036804d005a)))))) (q (q (q (q (q (w 0x2600181650012 0x20aa005c0031519 0x1efa004c7f70012 0x26004802d8006) (w 0x13600481211041 0x149a036ce070011 0x249c43a833919ee 0x1e600180250c8e)) (q (w 0xad43f382190079 0x243d187cc8107 0x1e46378008810b 0x1114042804d0072) (w 0x15bc036816504d2 0x20ba03cc0030012 0x1e440582c1027e 0x24026808501aa))) (q (q (w 0x1360048089104e 0x111400680831021 0x1b4005826902da 0xc00481650ade) (w 0xb43fb8079009a 0x2e18189788013 0x15b40b288751989 0xc02b404d8006)) (q (w 0x340308fa480af 0x25e4181831280db 0x1f3c3ee825100f3 0x15b40b2800900ae) (w 0x20e001804d105a 0x2404180171055 0x594479882c8107 0xc03c40858006)))) (q (q (q (w 0x29a43af822e80f3 0xa7c0238647127a 0x20ac001800904d2 0xc0418165010a) (w 0x232c5aa854e8107 0x3cc2043c47712f2 0x2034102800b8016 0xc31784e10012)) (q (w 0x20c00183ac8117 0x23e47588188107 0x1d603a80090229 0x20b4219811310c9) (w 0x6441f886b0fd2 0x2400b841700ea 0x6604180570006 0x1f243ee8cc70009))) (q (q (w 0x20c00480170032 0x254c16640059056 0xc0b281a50396 0x28cc0b2808a8033) (w 0x207420b84690aa6 0x23ac4068043002e 0x1404180030012 0x160018005011e)) (q (w 0x85a02bc009103d 0x63c0be80510b52 0x349c38886c10e52 0x36d45c28bd917ae) (w 0x2c0c14481bf1b8a 0xc0dc847708ea 0x2b74394821680a3 0x13c402a8f130f06))))) (q (q (q (q (w 0x2c3c0dc80d100a2 0x2bd43bf831b15e2 0x1460a382df12ce 0x2402b8017105e) (w 0x2032002c0050fee 0xbba02ac00900ee 0xb0c191887311f6 0x15b40b2881b0466)) (q (w 0x11dc026c04d0006 0x2a03ac00500aa 0x1d402680030c5e 0x1402a81650ada) (w 0x594134400b8006 0x1dc40e404d8006 0x1400480170016 0x335c08988148017))) (q (q (w 0x24f44bc857f11da 0x20740fe881b102e 0xc004801709c2 0x154270803680ab) (w 0x5c002800b00ae 0x2c64134400b8012 0x14005800302ca 0x582002c82b0fee)) (q (w 0x31bc002400b8716 0x289c41080570016 0x1f343fb80050ad6 0xc15d400b9052) (w 0x3400d8926806f 0xdc606803d034a 0x113c001816510fe 0x15ac07f84e11c0e)))) (q (q (q (w 0x20a4002800b0012 0xf600182688017 0x640d081f3025d 0x2a34036805b034a) (w 0x142b781650112 0x69200cc7cd0006 0x113c10d887f1846 0x15bc02686290f5a)) (q (w 0x156001800902ca 0x1daa03ac2d10d69 0x138404280550566 0x6400580ff0bae) (w 0x1d200cc057000a 0x138433280030586 0x1367ba804d0bae 0x13440582c1105d))) (q (q (w 0x16002800b0032 0x992005c00304c1 0xc0b440198006 0x1560018262809b) (w 0x55a03ac0030495 0xc12340838006 0x22e0018248810b 0x1de2047c00305a1)) (q (w 0xc3d640918006 0x256001887e8127 0xb0a04bc0031605 0xc06440998006) (w 0x276001888e8137 0x1cb2050c003117d 0xc47940a38006 0x2a600188e0814f))))))) (q (q (q (q (q (q (w 0x1712056c00311e9 0xc48040af8006 0x2d600184028167 0x36a05bc003121d) (w 0xc33c40b98006 0x2f6001879c8177 0x592060c0030f5d 0xc47540c98006)) (q (w 0x33e00181fe819b 0x58a01fc003007d 0xc11640d38006 0x366001815c81af) (w 0x49206dc0030841 0xc03f40dd8006 0x386001820080ff 0x312071c0030391))) (q (q (w 0xc4fe40c58006 0x3ae00188e881cf 0x76a076c0030221 0xc09c40ef8006) (w 0x3c63548f748007 0x1902079c0051045 0x21e446582a30556 0xc43040ff8a4a)) (q (w 0x18d422b86728007 0x3cc050882c820b 0x207c00a80788143 0x5616f80050012) (w 0x105c064856d0142 0x180c00d806a80f3 0x314645822901ea 0x15b406480090af6)))) (q (q (q (w 0x1bc4368697098e 0x3cc1b4852f00f2 0x164c01b81b280d7 0x540d885071112) (w 0x15b4050806b0006 0x3cc1b484170192 0x3cc004816a8007 0x20aa001c003006f)) (q (w 0xe079800301e2 0xe00180771015 0x1ae40a80890529 0x381a001c0031051) (w 0xc3fb406f887e 0x1de04c80548007 0x1e63e68c9d01e5 0x16cc18c81750039))) (q (q (w 0x28600185a905be 0x217c0508005005d 0xbe20b80030bae 0x2d44df87d70d91) (w 0x202c2bf862f0132 0xb942d48dc51222 0x284017805719ae 0xc2eb885f082e)) (q (w 0x1f4186402f904e 0x1bec0558cee8143 0xd9412082a31376 0xbc41540ab91ca) (w 0x2a017c0f300de 0x1dec4b781b30116 0x20b4672858d0f6e 0x6c1c780031016))))) (q (q (q (q (w 0x324293838d0682 0x3b403c80090182 0x141c2b180030bae 0x22c0d9401b805e) (w 0x6c00a880a80df 0x324017856301da 0x5620b80030bae 0xda00dcec70ce1)) (q (w 0x385a017c82b002a 0x2244138f750d5a 0xc02b85df005e 0x20ea001c01501e6) (w 0xc0234015809e 0x1c429402f9056 0x50c5f94037802e 0x13c3c18f70809f))) (q (q (w 0x20aa027c04307ca 0x54002802f006e 0x24a002c0090006 0x3ca004c0690ef6) (w 0xc002856f1eae 0x3e405080808007 0x12741ee89f7001a 0x2546118965011e)) (q (w 0xc3fb40058992 0x3344064003805a 0x4ec08f809e805b 0xbe07c807d00b2) (w 0x30a01ac0350f99 0x3a4053809501a6 0x208401a881e806f 0x166007882c80af)))) (q (q (q (w 0x13c2034c0031049 0x1a428b8b3f0bc2 0x1e60a3845d0a6e 0x221c65f8b8d0015) (w 0x169c03c855308ce 0x37145cb81710952 0x25c31b8db5037e 0xc6c587891f0372)) (q (w 0xb7c1fb814712ce 0x23c31e8003065e 0x1fdc02c8647012a 0x1caa02cc0571056) (w 0x1c9436f86cb0026 0x51c1fa875b0eb2 0x16602c881e8027 0x140c0be87991c71))) (q (q (w 0x6fc5c280131e42 0x25c31b8db51b8a 0x2c3c48f80d10372 0x39c43bf831b15e2) (w 0x1fec42182df001e 0xc02b814700b2 0x62007c8231016 0x35c007401381a6)) (q (w 0x16a4108801c801f 0x374422e83331ce2 0xc0a385d705be 0x20ac00780350fee) (w 0x202c4118821103e 0xdc416400f81ae 0x65c0cc86c2803b 0x169c01e810b01b2)))))) (q (q (q (q (q (w 0x24f446586b3053e 0x199400e864708ee 0xc00780e905be 0x208c3fb87cd1052) (w 0x247c043801c806b 0x1f34007803505be 0x1fda00ec8230fee 0x3c00e882300a2)) (q (w 0x33c06c80a4801f 0x76001808f014e 0x1e143388a610ab9 0xa8c3b583cb17b2) (w 0x247c317893d0556 0x202a01ac98105be 0x1341d2400f801e 0x3ec04a827d001a))) (q (q (w 0x3c01bc0eb010a 0x34c01e400f9042 0x146054804d801a 0x1f92007c0cd001d) (w 0x235441640578ae2 0x1fdc00785d70802 0x1b344724059806e 0xbc026407986ae)) (q (w 0xaac03c80350f6e 0x25449e829f0546 0x1004416882708ee 0x12a42eb86210112) (w 0x12b425981d500d2 0x15c4314805700b2 0x208401b87f7001e 0x11dc5028828805f)))) (q (q (q (w 0x189c416806903aa 0x3c332802f0d6a 0xd605c802f9046 0x199a01fc443007d) (w 0x11d407e871f0e92 0x15e16f8147123e 0x3ce4186835513c1 0x13b425480f900fa)) (q (w 0x207c3db8c2300ae 0x6c0b887a9028e 0xb7c41485550b52 0x2b4026803f0f9a) (w 0xd40348037011e 0xbc41089ed0cca 0x208401b87f7001e 0x202c0078089104e))) (q (q (w 0x27cc416401b9046 0x2c40018089104a 0xa64411800f0036 0x204a007c01b001e) (w 0x6e001885901ee 0xbe00780331055 0x105c51982df00e1 0x20b4017800f0962)) (q (w 0xfe663800e806b 0xb8c1c983d30169 0x55443c88c506ae 0x14bc00784b11032) (w 0xd401f80030a06 0x391200dc00f0036 0x28cc41b82df0ace 0x6c017800f082e))))) (q (q (q (q (w 0x6e0078043105a 0x20b400d8a1910cd 0x1bc04e401b801e 0xbe2b38d2901c6) (w 0x1e1c00681090091 0xbe017806100b6 0x6c01ac1d1001d 0xfe06b87f68037)) (q (w 0x25bc028401b8036 0x9ea02bc17f030a 0x22a45684059874a 0x177c41688290c42) (w 0x1be00784170036 0x3c13580391015 0x27b4416403980de 0x15c070805880df))) (q (q (w 0x21a44018057810a 0xd400d803900de 0x3a00dc0cd007e 0x397c0074039822a) (w 0x1adc00e882c80b3 0x76332801b0bae 0x180439c406f806a 0x1c62ad8e311646)) (q (w 0xe6c04e8a7f10a9 0x12c442c87ff010a 0x12c403840798006 0x21e2038c5770c5e) (w 0x21404e817f034e 0x1bc03c8071100a 0x7400d800f0962 0x1f342d687b6803b)))) (q (q (q (w 0x3c25888a91e4e 0x202c00d84050c42 0x164405406f803a 0x15c3fb405980de) (w 0x3c5498059105a 0xd401c801d0036 0x3e41180cd007e 0x7ac18e810104ed)) (q (w 0x18bc78382df161e 0x3a4c7868d588037 0x760428013013a 0x3a01ac0030ffe) (w 0x60201cc7cd193a 0xe4410403f893a 0x3c01f882c8073 0x3d7c10e8942807f))) (q (q (w 0xfbc0828503017e 0x6c5a080ab01fe 0x224c46588790746 0xe40348af10c5e) (w 0x15e007802305be 0xd8c77782a31469 0x2d0400d88931106 0xe400784e11196)) (q (w 0x8c31782df00d2 0x3c01f80570aae 0xdc3fb401b80d2 0xf84007401b8036) (w 0xc6018800e8047 0x20ac41488210036 0x20a4410800f0a36 0x33401d82948037)))))))) (q (q (q (q (q (q (w 0x207a01fc417001e 0x1f3400780070076 0x182202bc82b0036 0x6c06a82df062e) (w 0x2f0a00dc7f700d2 0x3c41686a3011e 0x16406b801a80b3 0x2cca00dc0570062)) (q (w 0x138402f40318c3a 0x3c517801a80af 0x125c01880768037 0x20a2018c0030132) (w 0x143db401b8036 0x1634187800f0cca 0x1fdc01c882d0036 0x12e44d48e9a800b))) (q (q (w 0x16bc50a842b0f02 0x39dc43c88cb0b62 0x175c00784e105be 0xe600180050036) (w 0xaac37983310ff1 0x39d471885b10546 0x1ffc44c89851222 0x18bc00d85d7001e)) (q (w 0x20ac00280390006 0x38844164005806e 0x335c00d4039801e 0x224413805985be) (w 0xdc3fb80050072 0x3c1f080059042 0x16002880a8073 0x17e36287030105)))) (q (q (q (w 0x16a42ac87ef00d1 0x132037c0390036 0xdc2038c099012a 0x1c465f818906b2) (w 0x24442d3800f0992 0x6c2ad8577104e 0xe4037800500d2 0xe414280048073)) (q (w 0x20b2002c821001e 0x140078007011a 0x183400086248073 0x25445b8851700be) (w 0xa8c15585b11bf6 0x25e473a88cb10f2 0x18bc00285770ab6 0xb7c01c801b1cee))) (q (q (w 0x63fb8003104a 0x3c00380351069 0x201ac26b000a 0xc43e5400181ae) (w 0x1c310802d007e 0x712016c005001e 0x138402080a312a2 0x3ccc718800f000e)) (q (w 0x1401c85770c5e 0x2634143801b0ab6 0x15dc73a800101aa 0x1e00280390036) (w 0x1c3fa80310ad1 0x3c034855b005a 0x400284170036 0x1e00180350003))))) (q (q (q (q (w 0x39d414f808500a9 0xe400d80070aee 0x321c41540018002 0x20aa003c001001e) (w 0x154c0ad40018002 0x2dc197862902a2 0x6c24b8029082a 0x20b4000800f088a)) (q (w 0x12003c069000e 0x3cb41f54029822a 0x235416f862f0036 0x20dc4e38b23000a) (w 0x22400d806900b2 0x401487f70c5e 0x2c8c00d4007800e 0x84003880a8053))) (q (q (w 0x31f2010c001001e 0xd5c6e280a3037a 0x15dc2aa80290b52 0x105c007881300d6) (w 0xa6001801b000a 0x209c00d832d00d1 0x8c00780290d5a 0x1ab419640298112)) (q (w 0xa43fa87ff1002 0x8c00080890042 0xc003801b001e 0x1402b800e800f) (w 0x3e3413d40058002 0x16a42aa8a5902e2 0x1400d8007010a 0x2244138003104a)))) (q (q (q (w 0x1602380018002 0x10c023400792e2 0x20ac0008007002a 0x3e002882a800f) (w 0x19c472842b184d 0x3204766401b88e2 0x2d6c5f3801b09da 0x155c28181030fc2)) (q (w 0x228c085401b8292 0x6c3db80630ef6 0x20bc01d882300fe 0x19400a80070f9a) (w 0x400780690aae 0x19c1fd40218fee 0x6c02986d50da6 0x2d6c3f081070022))) (q (q (w 0xf9406a8503028e 0x54403d401b8aae 0x17441489a918fa 0x400d882f1046) (w 0x5401087f70006 0x1a4003855700ca 0x1c1a003c001001e 0x1c415400f8092)) (q (w 0xaac5f388e4800f 0x239200dc2dd028e 0xb7400d82af149e 0x6e06a83f911a2) (w 0x30a2010c04f1db1 0x20ba011c085060e 0x7400340298002 0x19401b8848803b)))))) (q (q (q (w 0x7400a80171fee 0xc00080070a5e 0x8c042809c800f 0x1e003882a802b) (w 0x15cc2f7819b04e9 0x4c03680b30472 0xc2c065806101a6 0x3c45080e501be)) (q (w 0x5a009c00300fe 0x24e200ec003005e 0xc2c2e581831522 0x7435c807f001e) (w 0xcc270830f0026 0x12c0148017000a 0x1fdc3e68029002e 0x37041ce8484801f))) (q (w 0x9c04d83f31b5e 0x51c08380110f2e 0x31c3db401181aa 0x400b804500e6) (w 0x208c00b8033105a 0x5c20280070022 0x1fdc00780050052 0x59056))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,127),(1,229),(2,16644489281),(3,16643842113),(4,103913580724357),(5,12617924772),(10,2089143),(12,1458340),(13,170158299319678520064031984387635225501713),(15,1049457474729033893),(16,279805581928467329360058327057),(18,1745020),(20,254),(21,113811064496264),(30,1540260),(38,12617662598),(40,1540230),(42,1540274),(52,100),(58,1466515),(66,1499315),(68,2040039),(69,1532083),(71,2072765),(72,140754468946140),(74,1761427),(86,2072723),(87,801709460732829797),(93,4612194982366664204373),(94,140202631913617),(103,2056380),(108,1417381),(109,15637618825),(110,2089153),(115,140201625419909),(119,9408920464660561535112),(129,562985691509088288),(230,68010121066080918129746056),(277,1148554810285105371),(310,77380661420845722727334033),(494,123709689569425),(500,1148557009912176828),(623,3837386691975114579975),(666,140202699579596),(751,14362312789),(758,563012082338471996),(761,1148544363515281623),(872,117111747215505),(946,34155475169369098644045873),(986,140204444491989),(1128,463924093772226582),(1153,14832804046),(1161,140200551833772),(1163,140204713124072),(1170,16980353230),(1173,981903480318476494),(1181,14967038078),(1274,999917328870793351),(1298,136904768676053),(1314,508960090381361169),(1355,136903493099656),(1410,999917327528108167),(1510,1026939476592181380),(1520,77078356174462170833584300),(1553,9799082121),(1575,140204444491929),(1599,563003285842878496),(1717,125358017388679),(1718,17114800369),(1720,140204444491991),(1732,508960089911697440),(1845,14429659272),(1914,15101305038),(1964,3320796782122099744774),(1975,140204511453359),(1986,102266461061265)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2716915 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x3e000801510c9 0xa448980d90031 0x1c007818704f6 0x2a5c002c005010a) (w 0x155405d4007903e 0x22441288271052 0x177c00180051ada 0x313c0038e6b1046)) (q (w 0x20a2003c0050052 0xc4128827015e 0x3448b8075105a 0x1c030805b01b6) (w 0x140148d6d0112 0x2f34073892a800f 0x3dbc481400f803e 0x187404581b30826))) (q (q (w 0x33c01e805501b2 0x1e00387cc8023 0x17cc51283f7001d 0x3e00180890876) (w 0x42009c025103d 0xc02886d11ad6 0x17b43b2831e8023 0x6c3db8011053e)) (q (w 0x35463f88d10206 0x20940a3800f1042 0x1c3fb8089104e 0x140148d6d1052) (w 0x208a007c0030026 0x14014800f0f6a 0x18744fa400f903e 0x249406c85350016)))) (q (q (q (w 0x2445f083e9009a 0x18ec6b6808f015a 0x20b400180050d12 0x400785df105e) (w 0xa46b688288007 0x132008c0050017 0x3bc582800d0012 0x1edc49d80951846)) (q (w 0xc23b84e1148a 0x140148d6d001e 0x3d62004c0010022 0x35463f84df11a2) (w 0x209c41085030aaa 0x22400480691b12 0xc0078147000a 0xe3fb8011000e))) (q (q (w 0x734321802b1f09 0x2f41368ef51846 0x1edc26783dd09f6 0x1a4c11588210042) (w 0x20bc41188271ae2 0x175c003800f0112 0x400280030016 0x202c01480150fee)) (w 0x2901ba 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h14 h20 h28 h36 h44 h58 h59 h64 h79 h80 h92 h100 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3949 u14 14) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2716915 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4058,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1170 85),(R u121 Z2109 121),Z2910⟩,⟨Z333,(R (R Z1392 u92 92) u123 123),(R Z2353 u14 14),(R Z3259 u123 123)⟩,⟨(R u10 Z566 10),Z1592,Z2488,Z3473⟩,⟨(R u84 Z968 84),(R Z1931 u166 166),Z2769,Z3757⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4104 u36 36) u100 100),(R Z87 u74 74),(R Z87 u74 74)⟩,Z1217,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3052⟩,⟨(R Z405 u80 80),Z1501,(R u78 Z2373 78),Z3303⟩,⟨(R u78 Z650 78),Z1641,Z2583,Z3524⟩,⟨(R (R u84 Z1039 84) u92 92),(R u37 Z1971 37),(R Z2802 u117 117),Z3825⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1248 57),Z2256,(R u121 Z3143 121)⟩,⟨(R u10 Z475 10),Z1537,Z2411,Z3321⟩,⟨(R (R u79 Z775 79) u80 80),(R (R Z1760 u97 97) u100 100),(R (R Z2618 u59 59) u179 179),Z3635⟩,⟨(R u21 Z1083 21),Z2011,Z2839,Z3914⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4151,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R Z1336 u92 92) u122 122),(R Z2299 u173 173),(R Z3209 u122 122)⟩,⟨Z541,Z1562,Z2435,Z3412⟩,⟨(R u84 Z922 84),(R u37 Z1875 37),Z2675,Z3692⟩,⟨(R u21 Z1131 21),Z2057,Z2875,Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4064,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1190,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2925 57)⟩,⟨(R u79 Z343 79),(R u21 Z1456 21),Z2358,Z3291⟩,⟨Z600,(R u79 Z1598 79),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3495⟩,⟨(R u84 Z972 84),(R u101 Z1935 101),(R Z2777 u53 53),Z3773⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4110 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u84 Z1221 84),Z2203,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z415 1) 10),Z1513,Z2382,Z3307⟩,⟨(R (R u78 (R Z720 u74 74) 78) u80 80),(R Z1656 u80 80),(R Z2591 u122 122),Z3550⟩,⟨(R u21 Z1046 21),(R Z1983 u167 167),Z2811,Z3870⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 Z1268 121),Z2265,Z3166⟩,⟨(R (R u10 Z484 10) u14 14),Z1541,(R u79 Z2415 79),Z3326⟩,⟨Z797,Z1783,(R Z2641 u123 123),Z3644⟩,⟨(R u85 Z1103 85),Z2025,Z2849,Z3924⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4163,(R u78 Z284 78),(R u78 Z284 78)⟩,(R (R (R Z1340 u74 74) u92 92) u122 122),(R u101 Z2317 101),Z3226⟩,⟨(R u79 Z545 79),(R Z1577 u15 15),Z2450,Z3420⟩,⟨Z926,(R u101 Z1891 101),(R u84 Z2682 84),Z3703⟩,⟨(R u21 Z1141 21),(R Z2063 u100 100),(R (R Z2885 u64 64) u184 184),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4070,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,Z1197,(R (R Z2167 u74 74) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z372,(R Z1470 u157 157),(R u78 Z2365 78),Z3295⟩,⟨(R (R Z615 u74 74) u92 92),Z1608,Z2551,Z3501⟩,⟨(R Z988 u81 81),(R u101 Z1939 101),Z2792,Z3813⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4114,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u84 Z1225 84),(R Z2219 u123 123),(R u57 Z3111 57)⟩,⟨(R u65 Z447 65),(R Z1524 u14 14),Z2388,Z3311⟩,⟨(R u79 Z762 79),Z1729,Z2600,Z3603⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),Z2815,Z3901⟩⟩,⟨⟨⟨Z152,Z4139,Z152,Z152⟩,(R u121 Z1280 121),(R Z2273 u100 100),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z520,(R u78 Z1545 78),Z2420,Z3352⟩,⟨Z883,(R (R Z1788 u33 33) u36 36),(R Z2646 u123 123),Z3661⟩,⟨(R u85 Z1108 85),(R Z2033 u36 36),(R Z2854 u117 117),Z3930⟩⟩,⟨⟨(R u78 Z290 78),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2332,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z550 79),Z1583,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3428⟩,⟨Z936,(R u37 Z1906 37),(R u84 Z2691 84),Z3746⟩,⟨(R Z1154 u151 151),(R u57 Z2076 57),Z2894,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4076,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1213 84),Z2181,(R u121 Z2942 121)⟩,⟨(R Z400 u80 80),(R u85 Z1487 85),Z2369,Z3299⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2563 u58 58) u178 178),Z3517⟩,⟨(R u84 Z1031 84),(R u37 Z1960 37),Z2796,Z3821⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4120,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1235,Z2250,(R Z3129 u53 53)⟩,⟨(R u10 Z463 10),Z1530,(R Z2404 u15 15),Z3316⟩,⟨(R (R u79 Z771 79) u80 80),Z1755,Z2610,Z3611⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R Z2830 u53 53),Z3908⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4145,(R u84 Z173 84),(R u84 Z173 84)⟩,(R u10 Z1294 10),(R u37 Z2281 37),Z3199⟩,⟨Z532,Z1554,(R u79 Z2426 79),Z3378⟩,⟨(R (R Z906 u17 17) u20 20),Z1811,Z2652,Z3668⟩,⟨(R u85 Z1112 85),Z2047,Z2862,Z3936⟩⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z1381,Z2343,Z3246⟩,⟨(R u79 Z556 79),(R u79 Z1587 79),(R Z2484 u80 80),Z3447⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1911 37),Z2765,Z3753⟩,⟨(R u85 Z1166 85),(R u121 Z2096 121),Z2906,Z4054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4061,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1171 85),(R Z2112 u97 97),Z2911⟩,⟨(R u79 Z334 79),(R Z1393 u123 123),(R Z2354 u14 14),(R Z3260 u123 123)⟩,⟨(R u10 Z567 10),(R u79 Z1595 79),(R u57 Z2490 57),Z3488⟩,⟨(R u84 Z969 84),(R u101 Z1932 101),Z2770,Z3765⟩⟩,⟨⟨⟨Z88,(R (R Z4105 u36 36) u100 100),Z88,Z88⟩,Z1218,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R Z3099 u122 122) u123 123)⟩,⟨Z406,Z1504,(R u78 Z2374 78),Z3304⟩,⟨(R u78 Z651 78),(R (R Z1653 u80 80) u92 92),Z2586,Z3525⟩,⟨(R (R u84 Z1040 84) u92 92),(R u37 Z1972 37),(R Z2803 u117 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4125,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1251 57),Z2259,(R u121 Z3144 121)⟩,⟨(R u10 Z479 10),(R u78 Z1538 78),(R u79 Z2412 79),Z3322⟩,⟨Z794,(R (R Z1761 u97 97) u100 100),(R (R Z2619 u59 59) u179 179),Z3639⟩,⟨(R u21 Z1084 21),Z2019,Z2840,Z3916⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4152,(R u84 Z184 84),(R u84 Z184 84)⟩,(R (R (R Z1337 u74 74) u92 92) u122 122),(R u101 Z2304 101),(R Z3210 u122 122)⟩,⟨Z542,Z1566,Z2437,Z3415⟩,⟨(R u84 Z923 84),(R u37 Z1879 37),(R u84 Z2677 84),Z3694⟩,⟨(R u21 Z1132 21),(R Z2058 u100 100),(R (R Z2880 u64 64) u184 184),(R (R Z4038 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4067 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1191,Z2154,(R u57 Z2926 57)⟩,⟨(R u79 Z346 79),(R u21 Z1458 21),(R u78 Z2359 78),Z3292⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R u79 Z1599 79),Z2541,Z3496⟩,⟨Z980,(R u101 Z1936 101),(R Z2778 u53 53),Z3774⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4111 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1222,Z2205,(R (R Z3104 u92 92) u122 122)⟩,⟨(R u1 Z417 1),Z1515,Z2383,Z3308⟩,⟨(R (R u78 Z721 78) u80 80),(R (R Z1657 u80 80) u92 92),(R Z2592 u122 122),Z3560⟩,⟨(R u21 Z1050 21),(R u101 Z1985 101),Z2812,Z3871⟩⟩,⟨⟨⟨Z139,Z4133,Z139,Z139⟩,(R u121 Z1271 121),Z2268,Z3167⟩,⟨Z512,(R u78 Z1542 78),Z2416,Z3327⟩,⟨(R (R Z798 u14 14) u15 15),Z1785,(R Z2642 u123 123),Z3645⟩,⟨(R u85 Z1104 85),Z2026,Z2850,Z3925⟩⟩,⟨⟨⟨Z285,Z4164,Z285,Z285⟩,Z1341,Z2325,Z3227⟩,⟨Z546,(R Z1579 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3424⟩,⟨Z927,(R u101 Z1895 101),Z2684,Z3704⟩,⟨(R u21 Z1142 21),Z2064,Z2887,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z4071,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,Z1202,(R (R Z2168 u74 74) u122 122),(R u121 Z2939 121)⟩,⟨Z373,(R u85 Z1475 85),Z2366,Z3296⟩,⟨(R (R Z616 u80 80) u92 92),Z1609,Z2553,Z3503⟩,⟨(R u84 Z1019 84),(R u101 Z1941 101),Z2793,Z3816⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4115,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u84 Z1226 84),(R Z2220 u123 123),(R u57 Z3112 57)⟩,⟨(R u65 Z449 65),(R Z1525 u14 14),Z2390,Z3313⟩,⟨(R u79 Z763 79),Z1732,Z2604,Z3608⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1995 101),Z2823,Z3902⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4140,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,(R Z1282 u81 81),(R Z2274 u100 100),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z521,(R u78 Z1546 78),(R u79 Z2421 79),Z3353⟩,⟨Z901,Z1808,Z2647,Z3663⟩,⟨(R u85 Z1109 85),(R Z2034 u36 36),(R Z2855 u117 117),Z3931⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2335,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z551 79),Z1584,Z2467,Z3430⟩,⟨Z953,(R u37 Z1907 37),(R Z2694 u100 100),Z3747⟩,⟨(R u85 Z1156 85),(R u57 Z2080 57),Z2900,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4077,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u84 Z1214 84),Z2185,(R u121 Z2943 121)⟩,⟨(R Z401 u80 80),(R u85 Z1490 85),(R u78 Z2370 78),Z3300⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3519⟩,⟨(R (R u84 Z1036 84) u92 92),(R u37 Z1961 37),Z2797,Z3822⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4121,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1239 57),Z2252,(R u121 Z3132 121)⟩,⟨(R u10 Z469 10),(R u78 Z1532 78),(R Z2406 u15 15),Z3317⟩,⟨(R (R u79 Z772 79) u80 80),Z1756,Z2613,Z3612⟩,⟨(R u21 Z1080 21),(R u101 Z1999 101),(R Z2832 u53 53),Z3909⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4146,(R u84 Z175 84),(R u84 Z175 84)⟩,(R u10 Z1296 10),(R u37 Z2284 37),(R Z3205 u122 122)⟩,⟨(R Z533 u15 15),Z1557,(R u79 Z2427 79),Z3382⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z1813 u97 97) u100 100),Z2658,Z3670⟩,⟨Z1128,Z2051,Z2863,Z3938⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R (R Z1389 u92 92) u123 123),Z2346,Z3247⟩,⟨(R u79 Z557 79),Z1588,(R Z2485 u80 80),Z3449⟩,⟨(R (R Z958 u17 17) u20 20),(R u37 Z1912 37),Z2766,Z3754⟩,⟨(R u85 Z1167 85),(R u121 Z2100 121),Z2907,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4062,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1180,Z2117,(R u57 Z2923 57)⟩,⟨(R u79 Z335 79),(R u21 Z1449 21),(R Z2355 u14 14),(R Z3262 u123 123)⟩,⟨(R u10 Z576 10),(R u79 Z1596 79),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3491⟩,⟨(R u84 Z970 84),(R u101 Z1933 101),Z2771,Z3767⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4106 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u84 Z1219 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1507,(R u78 Z2375 78),Z3305⟩,⟨(R (R u78 (R Z718 u74 74) 78) u80 80),(R Z1654 u92 92),(R Z2588 u122 122),Z3545⟩,⟨(R (R u84 Z1041 84) u92 92),(R u37 Z1973 37),(R Z2804 u117 117),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1256 u17 17),Z2261,(R u121 Z3150 121)⟩,⟨(R (R u10 Z480 10) u14 14),Z1539,Z2413,Z3323⟩,⟨Z795,Z1765,Z2630,Z3641⟩,⟨(R u21 Z1085 21),Z2020,Z2841,Z3917⟩⟩,⟨⟨⟨Z247,Z4153,Z247,Z247⟩,(R (R (R Z1338 u74 74) u92 92) u122 122),(R u101 Z2311 101),Z3211⟩,⟨(R u79 Z543 79),Z1571,Z2439,Z3417⟩,⟨(R u84 Z924 84),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2678,Z3697⟩,⟨(R u21 Z1133 21),(R Z2060 u100 100),(R (R Z2881 u64 64) u184 184),Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4068,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1192,(R Z2164 u122 122),(R u57 Z2927 57)⟩,⟨(R Z349 u69 69),(R u21 Z1461 21),Z2361,Z3293⟩,⟨(R (R Z613 u74 74) u80 80),Z1601,Z2547,Z3498⟩,⟨Z981,(R u101 Z1937 101),Z2790,Z3795⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4112 u36 36) u100 100),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1223,Z2214,Z3105⟩,⟨(R u1 Z420 1),Z1518,Z2385,Z3309⟩,⟨(R (R u78 (R Z723 u74 74) 78) u80 80),(R (R Z1658 u80 80) u92 92),(R Z2593 u122 122),Z3598⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1986 101),Z2813,Z3872⟩⟩,⟨⟨⟨Z141,Z4134,Z141,Z141⟩,(R u121 Z1274 121),(R Z2270 u100 100),Z3168⟩,⟨Z515,(R u78 Z1543 78),(R u79 Z2417 79),Z3328⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z1786 u33 33) u36 36),(R Z2644 u123 123),Z3649⟩,⟨(R u85 Z1106 85),Z2027,Z2851,(R (R Z3928 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u78 Z287 78),Z4166,(R u78 Z287 78),(R u78 Z287 78)⟩,Z1352,Z2329,Z3231⟩,⟨Z547,Z1580,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3425⟩,⟨Z929,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u84 Z2686 84),Z3706⟩,⟨(R u21 Z1143 21),(R u57 Z2067 57),Z2888,Z4043⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z4072,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R Z1203 u20 20),(R (R Z2169 u74 74) u122 122),(R u121 Z2940 121)⟩,⟨(R Z375 u136 136),(R u85 Z1481 85),Z2367,Z3297⟩,⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z1614,Z2560,Z3505⟩,⟨(R u84 Z1021 84),Z1958,Z2794,Z3817⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4116,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u84 Z1227 84),(R Z2221 u123 123),(R u57 Z3117 57)⟩,⟨(R Z455 u74 74),Z1527,Z2394,Z3314⟩,⟨(R u79 Z766 79),(R (R Z1734 u33 33) u36 36),Z2606,Z3609⟩,⟨Z1076,(R u101 Z1996 101),Z2824,Z3903⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4141,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,Z1288,(R Z2275 u100 100),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z522,Z1548,(R u79 Z2424 79),Z3359⟩,⟨Z903,Z1809,Z2648,Z3665⟩,⟨(R u85 Z1110 85),Z2045,(R Z2856 u117 117),Z3932⟩⟩,⟨⟨(R u78 Z293 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2340,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z554,(R u79 Z1585 79),Z2478,Z3445⟩,⟨Z954,(R u37 Z1908 37),Z2753,Z3749⟩,⟨(R u85 Z1157 85),(R Z2086 u33 33),Z2901,Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4078,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z1215 84),Z2188,(R u121 Z2944 121)⟩,⟨(R Z403 u80 80),Z1496,(R u78 Z2371 78),Z3301⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R Z2566 u58 58) u178 178),Z3521⟩,⟨(R (R u84 Z1037 84) u92 92),(R u37 Z1969 37),Z2798,Z3823⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u57 Z1242 57),Z2253,(R u121 Z3137 121)⟩,⟨(R u10 Z473 10),Z1533,(R Z2408 u15 15),Z3318⟩,⟨(R (R u79 Z773 79) u80 80),Z1757,(R (R Z2615 u59 59) u179 179),Z3613⟩,⟨(R u21 Z1081 21),(R u101 Z2000 101),Z2837,Z3910⟩⟩,⟨⟨⟨Z178,Z4147,Z178,Z178⟩,(R u10 Z1305 10),(R u37 Z2287 37),(R Z3206 u122 122)⟩,⟨(R Z534 u15 15),Z1558,(R u79 Z2428 79),Z3384⟩,⟨(R u84 Z920 84),(R (R Z1814 u97 97) u100 100),(R (R Z2672 u20 20) u36 36),Z3689⟩,⟨Z1129,Z2052,Z2869,Z3939⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z1390 u92 92) u123 123),(R Z2351 u14 14),Z3252⟩,⟨Z558,(R u79 Z1589 79),(R Z2486 u80 80),Z3470⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1913 37),Z2767,Z3755⟩,⟨(R u85 Z1168 85),(R u121 Z2102 121),Z2908,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4063,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,(R u10 Z2135 10),(R u57 Z2924 57)⟩,⟨Z336,(R u21 Z1452 21),Z2356,(R Z3263 u123 123)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1597,(R u121 Z2516 121),Z3493⟩,⟨(R u84 Z971 84),(R u101 Z1934 101),(R Z2776 u53 53),Z3769⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4107 u36 36) u100 100),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u84 Z1220 84),Z2201,(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨(R u10 (R u1 Z414 1) 10),Z1511,Z2376,Z3306⟩,⟨(R (R u78 (R Z719 u74 74) 78) u80 80),(R (R Z1655 u80 80) u92 92),(R Z2589 u122 122),Z3546⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),Z2806,Z3868⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 Z1265 121),Z2262,Z3158⟩,⟨(R (R u10 Z481 10) u14 14),(R u78 Z1540 78),Z2414,Z3325⟩,⟨Z796,Z1782,Z2639,Z3642⟩,⟨(R Z1102 u150 150),Z2021,Z2842,Z3923⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4162,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R (R Z1339 u74 74) u122 122),(R u101 Z2313 101),Z3225⟩,⟨(R u79 Z544 79),(R Z1574 u15 15),Z2444,Z3418⟩,⟨(R u84 Z925 84),(R u101 Z1889 101),(R u84 Z2680 84),Z3701⟩,⟨(R u21 Z1140 21),(R Z2062 u100 100),(R (R Z2884 u64 64) u184 184),Z4040⟩⟩⟩,⟨⟨⟨⟨Z35,Z4069,Z35,Z35⟩,Z1196,(R (R Z2166 u74 74) u122 122),(R u57 Z2928 57)⟩,⟨Z367,(R u21 Z1462 21),(R u78 Z2362 78),Z3294⟩,⟨(R (R (R Z614 u74 74) u80 80) u92 92),Z1606,Z2548,Z3500⟩,⟨Z982,(R u101 Z1938 101),Z2791,Z3810⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4113 u36 36) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1224,(R Z2217 u123 123),(R u57 Z3106 57)⟩,⟨(R u65 Z446 65),(R Z1521 u14 14),Z2387,Z3310⟩,⟨(R u79 Z761 79),Z1712,Z2594,Z3602⟩,⟨(R u85 Z1060 85),(R u101 Z1987 101),Z2814,Z3895⟩⟩,⟨⟨⟨Z146,Z4137,Z146,Z146⟩,(R u121 Z1277 121),(R Z2271 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z516,Z1544,(R u79 Z2418 79),Z3351⟩,⟨(R (R Z801 u14 14) u15 15),(R (R Z1787 u33 33) u36 36),(R Z2645 u123 123),Z3651⟩,⟨(R u85 Z1107 85),Z2031,Z2852,Z3929⟩⟩,⟨⟨⟨(R u78 Z288 78),Z4167,(R u78 Z288 78),(R u78 Z288 78)⟩,Z1358,Z2330,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z548,(R u79 Z1582 79),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3427⟩,⟨(R Z934 u81 81),Z1905,(R u84 Z2688 84),Z3742⟩,⟨(R u21 Z1144 21),(R u57 Z2070 57),Z2892,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4075,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R Z1205 u20 20),Z2170,(R u121 Z2941 121)⟩,⟨(R Z376 u136 136),(R u85 Z1482 85),(R u78 Z2368 78),Z3298⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1620,(R (R Z2562 u58 58) u178 178),Z3506⟩,⟨(R u84 Z1027 84),(R u37 Z1959 37),Z2795,Z3820⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4117,(R Z113 u131 131),(R Z113 u131 131)⟩,Z1228,(R Z2222 u123 123),(R u57 Z3118 57)⟩,⟨(R u10 Z462 10),(R u78 Z1529 78),Z2399,Z3315⟩,⟨(R u79 Z767 79),(R (R Z1735 u33 33) u36 36),Z2607,Z3610⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R Z2829 u53 53),(R (R Z3906 u36 36) u100 100)⟩⟩,⟨⟨⟨Z172,Z4144,Z172,Z172⟩,Z1293,(R u37 Z2278 37),Z3193⟩,⟨Z528,Z1553,Z2425,Z3372⟩,⟨(R (R Z904 u17 17) u20 20),Z1810,Z2649,Z3666⟩,⟨(R u85 Z1111 85),Z2046,Z2859,Z3933⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2341,Z3245⟩,⟨(R u79 Z555 79),Z1586,(R Z2483 u80 80),Z3446⟩,⟨Z956,(R u37 Z1910 37),Z2764,Z3752⟩,⟨(R u85 Z1159 85),(R u121 Z2093 121),Z2903,(R (R Z4053 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R (R Z4103 u36 36) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1216,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨(R Z404 u80 80),Z1500,Z2372,Z3302⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3522⟩,⟨(R u84 Z1038 84),(R u37 Z1970 37),Z2799,Z3824⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u57 Z1245 57),Z2255,(R u121 Z3138 121)⟩,⟨(R u10 Z474 10),(R u78 Z1536 78),Z2409,Z3319⟩,⟨(R (R u79 Z774 79) u80 80),Z1758,(R (R Z2616 u59 59) u179 179),Z3632⟩,⟨(R u21 Z1082 21),Z2009,Z2838,Z3911⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4150,(R u84 Z179 84),(R u84 Z179 84)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R Z3207 u122 122)⟩,⟨(R u79 Z539 79),Z1560,Z2429,Z3390⟩,⟨(R u84 Z921 84),(R u37 Z1873 37),Z2674,Z3690⟩,⟨(R u21 Z1130 21),Z2053,Z2871,Z4034⟩⟩,⟨⟨Z332,(R (R Z1391 u92 92) u123 123),(R Z2352 u14 14),(R Z3258 u123 123)⟩,⟨Z565,(R u79 Z1591 79),(R Z2487 u80 80),Z3471⟩,⟨(R u84 Z967 84),(R u37 Z1914 37),Z2768,Z3756⟩,⟨(R u85 Z1169 85),(R u121 Z2106 121),Z2909,Z4057⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
