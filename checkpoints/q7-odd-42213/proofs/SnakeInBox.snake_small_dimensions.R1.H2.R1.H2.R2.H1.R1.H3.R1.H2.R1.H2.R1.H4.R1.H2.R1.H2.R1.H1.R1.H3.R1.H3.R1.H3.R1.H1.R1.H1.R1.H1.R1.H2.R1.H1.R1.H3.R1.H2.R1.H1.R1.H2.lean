import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2721147 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391845) (lf 57349) (lf 57349)) (lf 127005338427527) (lf 972891882211819716) (lf 13134568224772871192612)) (node (node (lf 110512261177481) (lf 10469531676) (lf 110512261177481) (lf 110512261177481)) (lf 11879702697) (lf 12396576851988690042896) (lf 17114718415)) (node (node (lf 10182981059645553156114) (lf 109963242962996) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 68723570810925) (lf 14564384969) (lf 1711436586065690716)) (node (node (lf 18143888236565) (lf 126458199326806) (lf 18143888236565) (lf 18143888236565)) (lf 46734412161093) (lf 1826911) (lf 3326245))) (node (node (node (lf 2483200005) (lf 3482023) (lf 2483200005) (lf 2483200005)) (lf 1433773) (lf 1053962173398220994) (lf 61029808365607)) (node (node (lf 1171471) (lf 105563719991326) (lf 1171471) (lf 1171471)) (lf 417811) (lf 6107603027) (lf 15839396016)) (node (node (lf 117110136283269) (lf 123158187999296) (lf 117110136283269) (lf 117110136283269)) (lf 103915996946589) (lf 14967087323) (lf 1720444884831944766)) (node (node (lf 1302559) (lf 138553766936676) (lf 1302559) (lf 1302559)) (lf 125908377182341) (lf 69825364353055) (lf 3408193))) (node (node (node (lf 2617434119) (lf 3391869) (lf 2617434119) (lf 2617434119)) (lf 12684992677) (lf 15906480325) (lf 893035)) (node (node (lf 82209907429036952849072140) (lf 12885426211) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 846776247694688404) (lf 1531274456545656852) (lf 1859763)) (node (node (lf 10134659209) (lf 15301640259) (lf 10134659209) (lf 10134659209)) (lf 8523341855) (lf 53332555767885) (lf 3293443)) (node (lf 53330676293663) (lf 118211393167559) (lf 140202699579551) (lf 3260747))) (node (node (node (lf 1188959098322862084) (lf 9664225296) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12819243183) (lf 14966989007) (lf 15906676909)) (node (node (lf 12013707411) (lf 1376323) (lf 12013707411) (lf 12013707411)) (lf 94905178124558541550665754) (lf 122610110881991) (lf 2040024)) (node (node (lf 10404369013426501148690) (lf 13422649416) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 106115624304816) (lf 123709890928845) (lf 3178773)) (node (lf 99517145063557) (lf 57729259987013) (lf 123709958095064) (lf 3539287)))) (node (node (node (node (lf 1106053) (lf 3359079) (lf 1106053) (lf 1106053)) (lf 92919941079177) (lf 972891882211819656) (lf 129757741859012)) (node (node (lf 24740957921293) (lf 117658213859356) (lf 24740957921293) (lf 24740957921293)) (lf 106114751766697) (lf 14027448465) (lf 140203773452463)) (node (node (lf 99516339626131) (lf 125356405981236) (lf 99516339626131) (lf 99516339626131)) (lf 106115557187765) (lf 14564368585) (lf 1711436585126035516)) (node (node (lf 33537319477269) (lf 139652339056726) (lf 33537319477269) (lf 33537319477269)) (lf 55530236715013) (lf 53332690001999) (lf 3309867))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (lf 128655344124076) (lf 7315529805) (lf 13208364209916567142438)) (node (node (lf 9961593105863934074886) (lf 116558836432926) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 102266662445202) (lf 14430150867) (lf 811091)) (node (node (lf 5838659603) (lf 15772155968) (lf 5838659603) (lf 5838659603)) (lf 9298023808194401632412) (lf 16846151899) (lf 140203773386943)) (node (node (lf 105014032031895) (lf 136354877866086) (lf 105014032031895) (lf 105014032031895)) (lf 8412670172895966150788) (lf 123710025195679) (lf 3178821))) (node (node (node (lf 10134560903) (lf 3539325) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 15906480269) (lf 1941739)) (node (node (lf 792713258540826760) (lf 14227767331) (lf 792713258540826760) (lf 792713258540826760)) (lf 516119) (lf 990910679573217428) (lf 16712130791)) (node (node (lf 10067542152) (lf 1925187) (lf 10067542152) (lf 10067542152)) (lf 140200686117039) (lf 53332555702301) (lf 3416479)) (node (lf 10625612834976808796176) (lf 118210990497927) (lf 9371950412022486253726) (lf 3178833))) (node (node (node (lf 110510650499207) (lf 117657408552976) (lf 110510650499207) (lf 110510650499207)) (lf 11745419407) (lf 16040714439) (lf 139104127590605)) (node (node (lf 14161207443) (lf 14362673238) (lf 14161207443) (lf 14161207443)) (lf 12819325107) (lf 8191327264458147414166) (lf 8389615675)) (node (node (lf 102814874558611) (lf 139651399532616) (lf 102814874558611) (lf 102814874558611)) (lf 12953567408) (lf 123709890863261) (lf 3326235)) (node (lf 125906229502117) (lf 57729796874249) (lf 1859683) (lf 3211615)))) (node (node (node (node (lf 1597575) (lf 3506535) (lf 1597575) (lf 1597575)) (lf 96768366002340) (lf 1679555) (lf 129757741613220)) (node (node (lf 95118293082253) (lf 10469859356) (lf 95118293082253) (lf 95118293082253)) (lf 106114751733905) (lf 15101206733) (lf 16040960177)) (node (node (lf 12147990677) (lf 136351522422836) (lf 12147990677) (lf 12147990677)) (lf 139100906021045) (lf 16711950553) (lf 139105000063164)) (node (node (lf 103914386186381) (lf 15772418144) (lf 103914386186381) (lf 103914386186381)) (lf 97926681115943859833552900) (lf 53332689936415) (lf 3424565))) (node (node (node (lf 11074117765) (lf 3424633) (lf 11074117765) (lf 11074117765)) (lf 4094009381) (lf 7315628109) (lf 1071983720075411622)) (node (node (lf 113810124972175) (lf 126454441230366) (lf 113810124972175) (lf 113810124972175)) (lf 4094074917) (lf 14430134419) (lf 2056439)) (node (node (lf 10671546515) (lf 13422362691) (lf 10671546515) (lf 10671546515)) (lf 4362592303) (lf 9224371956933029675162) (lf 1148555359906676926)) (node (node (lf 999903581552459918) (lf 16644923512) (lf 999903581552459918) (lf 999903581552459918)) (lf 56630687899719) (lf 140202833862863) (lf 3375433))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (lf 3288719399) (lf 7449747535) (lf 1941613)) (node (node (lf 936845489248239752) (lf 15435874339) (lf 936845489248239752) (lf 936845489248239752)) (lf 4228177943) (lf 1761367) (lf 16577781975)) (node (node (lf 14496743560) (lf 16913031292) (lf 14496743560) (lf 14496743560)) (lf 864796144299262110) (lf 68725718556701) (lf 3383707)) (node (lf 811043) (lf 127007486173319) (lf 12986944728738600452128) (lf 3473749))) (node (node (node (lf 9731907717) (lf 136349106503696) (lf 9731907717) (lf 9731907717)) (lf 16040452239) (lf 16040714383) (lf 69826438291535)) (node (node (lf 1220629) (lf 1376363) (lf 1220629) (lf 1220629)) (lf 9224227824150620029082) (lf 9076798001593970114710) (lf 16980599003)) (node (node (lf 120409073901723) (lf 126458065109076) (lf 120409073901723) (lf 120409073901723)) (lf 581699) (lf 139103053717661) (lf 3359007)) (node (lf 1026919682631049348) (lf 12101532530700077023240) (lf 1053968771944571074) (lf 3440993)))) (node (node (node (node (lf 1409359877) (lf 3244399) (lf 1409359877) (lf 1409359877)) (lf 96768365985928) (lf 1794255) (lf 61029942616135)) (node (node (lf 112711552966797) (lf 139648446742556) (lf 112711552966797) (lf 112711552966797)) (lf 1466419) (lf 15101206673) (lf 15973843120)) (node (node (lf 14295670933) (lf 13087801408) (lf 14295670933) (lf 14295670933)) (lf 139101174472885) (lf 6376104027) (lf 2089087)) (node (node (lf 990878240020267148) (lf 126459138850916) (lf 990878240020267148) (lf 990878240020267148)) (lf 125908377215173) (lf 69825364451359) (lf 3522871))) (node (node (node (lf 13221798021) (lf 3539321) (lf 13221798021) (lf 13221798021)) (lf 11879686309) (lf 14832771277) (lf 66527500755045)) (node (node (lf 783713206245908614) (lf 138549069316126) (lf 783713206245908614) (lf 783713206245908614)) (lf 103915996881045) (lf 1531274456545771588) (lf 2056419)) (node (node (lf 14429642887) (lf 14362001475) (lf 14429642887) (lf 14429642887)) (lf 69823350956063) (lf 53332555816989) (lf 3187075)) (node (node (lf 35736342749213) (lf 17047576702) (lf 35736342749213) (lf 35736342749213)) (lf 56630687883271) (lf 122610245099679) (lf 3490121))) (node (node (node (lf 13356032135) (lf 86871082516496) (lf 13356032135) (lf 13356032135)) (lf 7449468967) (lf 5302181903) (lf 13429720636300764741676)) (node (node (lf 1812127763) (lf 16912449571) (lf 1812127763) (lf 1812127763)) (lf 991297) (lf 1540282755446358038) (lf 16712122584)) (node (node (lf 32437673631771) (lf 117661166649416) (lf 32437673631771) (lf 32437673631771)) (lf 35738356260897) (lf 123709890977949) (lf 3178765)) (node (lf 10773132750418740527108) (lf 8486430125394151096454) (lf 1585320401323032608) (lf 3408215))) (node (node (node (lf 13490004101) (lf 10469269532) (lf 13490004101) (lf 13490004101)) (lf 35737416605713) (lf 53331750395977) (lf 13503584176538449985582)) (node (node (lf 46732801187861) (lf 17047027838) (lf 46732801187861) (lf 46732801187861)) (lf 68723570860061) (lf 14564384981) (lf 16846119099)) (node (node (lf 981886983952629915) (lf 138552693194836) (lf 981886983952629915) (lf 981886983952629915)) (lf 1630403) (lf 9298167940976811344028) (lf 3178789)) (node (lf 10847144907794593103878) (lf 110514274869385) (lf 59930430971973) (lf 3228003))))) (node (node (node (node (node (lf 155655) (lf 3424613) (lf 155655) (lf 155655)) (lf 95668787273862) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 13490266249) (lf 13087506460) (lf 13490266249) (lf 13490266249)) (lf 106114751783057) (lf 123709085573321) (lf 17114718383)) (node (node (lf 10537312403) (lf 116560312827956) (lf 10537312403) (lf 10537312403)) (lf 68723570810909) (lf 16711885015) (lf 1711436586065690684)) (node (node (lf 33537319477275) (lf 15772336214) (lf 33537319477275) (lf 33537319477275)) (lf 55530505183301) (lf 53332690034775) (lf 3309863))) (node (node (node (lf 4630683653) (lf 3359091) (lf 4630683653) (lf 4630683653)) (lf 1532077) (lf 1679437) (lf 13208364209916567371846)) (node (node (lf 17043571204103) (lf 10603749406) (lf 17043571204103) (lf 17043571204103)) (lf 12550840499) (lf 5704933395) (lf 1007715)) (node (node (lf 7822230220957683957892) (lf 125357211287616) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 139100905971885) (lf 14832853203) (lf 1720444884026638398)) (node (node (lf 34636831121435) (lf 139653278580836) (lf 34636831121435) (lf 34636831121435)) (lf 7822338331541218279556) (lf 105785658228184424664121374) (lf 3506497))) (node (node (node (lf 4764917767) (lf 3416479) (lf 4764917767) (lf 4764917767)) (lf 11611185293) (lf 13758931085) (lf 909419)) (node (node (lf 82209907429036952849072136) (lf 548899) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 103366241058964) (lf 121510599237829) (lf 1728691)) (node (node (lf 14563860629) (lf 15302418532) (lf 14563860629) (lf 14563860629)) (lf 106115691405471) (lf 68725987057749) (lf 3326211)) (node (lf 53328528777233) (lf 127007486189767) (lf 140202699514015) (lf 3293515))) (node (node (node (lf 1188989884648439812) (lf 13087408144) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 11879702671) (lf 16040730831) (lf 16980484301)) (node (node (lf 14161191059) (lf 1597608) (lf 14161191059) (lf 14161191059)) (lf 12819341499) (lf 119311441649815) (lf 2056315)) (node (node (lf 87421711769747) (lf 15772221512) (lf 87421711769747) (lf 87421711769747)) (lf 106115624304816) (lf 139103322218709) (lf 3227925)) (node (lf 125906229469349) (lf 57729796874311) (lf 123709958095056) (lf 3391835)))) (node (node (node (node (lf 1204357) (lf 3408231) (lf 1204357) (lf 1204357)) (lf 97318121824393) (lf 972891882211803272) (lf 129757741858980)) (node (node (lf 42333143965709) (lf 123155772080156) (lf 42333143965709) (lf 42333143965709)) (lf 11879686313) (lf 123709085556937) (lf 131407143362735)) (node (node (lf 117108525670547) (lf 126455917625396) (lf 117108525670547) (lf 117108525670547)) (lf 106115557187741) (lf 16711885013) (lf 139105067180253)) (node (node (lf 85837127663781805736280084) (lf 125359358771296) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 55531042086981) (lf 69825498701911) (lf 3326251))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (lf 3288703013) (lf 6241755205) (lf 13208364209366475784230)) (node (node (lf 87420906365063) (lf 117658348077086) (lf 87420906365063) (lf 87420906365063)) (lf 1482805) (lf 14698586323) (lf 811059)) (node (node (lf 2080563207) (lf 136352327729216) (lf 2080563207) (lf 2080563207)) (lf 9298010295745849426076) (lf 14967070875) (lf 1148555360443678942)) (node (node (lf 855771350710796430) (lf 138553901154406) (lf 855771350710796430) (lf 855771350710796430)) (lf 1630279) (lf 123710025162959) (lf 3227973))) (node (node (node (lf 11208302727) (lf 3359103) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 1695823) (lf 1958123)) (node (node (lf 936828446616682632) (lf 14362001443) (lf 936828446616682632) (lf 936828446616682632)) (lf 319511) (lf 972894631594852500) (lf 16712130775)) (node (node (lf 118757323341960) (lf 16643981379) (lf 118757323341960) (lf 118757323341960)) (lf 140200686117023) (lf 68725987057693) (lf 3449251)) (node (lf 303139) (lf 127007083520135) (lf 1843297) (lf 3375445))) (node (node (node (lf 11342520455) (lf 123154966773776) (lf 11342520455) (lf 11342520455)) (lf 16040452263) (lf 13893165199) (lf 139104127590573)) (node (node (lf 12013756563) (lf 15033761888) (lf 12013756563) (lf 12013756563)) (lf 12819325083) (lf 9076798002144061571222) (lf 8523833435)) (node (node (lf 120407060603027) (lf 117661971955796) (lf 120407060603027) (lf 120407060603027)) (lf 12953551024) (lf 139103322218653) (lf 3440925)) (node (lf 125906229436549) (lf 12101532530700077023300) (lf 6913040483) (lf 3318163)))) (node (node (node (node (lf 1597587) (lf 3178861) (lf 1597587) (lf 1597587)) (lf 792726454291169416) (lf 1794253) (lf 1892455)) (node (node (lf 112710479126669) (lf 15771861020) (lf 112710479126669) (lf 112710479126669)) (lf 12953460905) (lf 14027432081) (lf 16040730801)) (node (node (lf 14295474325) (lf 138550545711156) (lf 14295474325) (lf 14295474325)) (lf 139100906021021) (lf 16711885001) (lf 139104999932092)) (node (node (lf 121508719730843) (lf 136354475212896) (lf 121508719730843) (lf 121508719730843)) (lf 117111747322053) (lf 69825498701855) (lf 3506485))) (node (node (node (lf 13221601413) (lf 3449251) (lf 13221601413) (lf 13221601413)) (lf 7315234853) (lf 7315496973) (lf 1108012517094375590)) (node (node (lf 96217938911367) (lf 10604077086) (lf 96217938911367) (lf 96217938911367)) (lf 4094074901) (lf 14698569875) (lf 2023651)) (node (node (lf 14429642899) (lf 13423370312) (lf 14429642899) (lf 14429642899)) (lf 4362592287) (lf 1810525) (lf 1148553160883421374)) (node (node (lf 999903581552427150) (lf 16912449643) (lf 999903581552427150) (lf 999903581552427150)) (lf 47833655336967) (lf 123710025097375) (lf 3408201))) (node (node (node (lf 13355835527) (lf 3506559) (lf 13355835527) (lf 13355835527)) (lf 4228259887) (lf 5436465167) (lf 68726792429645)) (node (node (lf 1204243) (lf 876579) (lf 1204243) (lf 1204243)) (lf 1396149972701069334) (lf 47834326425623) (lf 1144050661371723990)) (node (node (lf 14496727176) (lf 17046683715) (lf 14496727176) (lf 14496727176)) (lf 1144019871287689390) (lf 68725718491165) (lf 3457287)) (node (lf 1351717) (lf 127008023044231) (lf 1585320401457348640) (lf 3490133))) (node (node (node (lf 92918464454789) (lf 138548129792016) (lf 92918464454789) (lf 92918464454789)) (lf 8781505959783715618958) (lf 8781650092566125265038) (lf 69826438291503)) (node (node (lf 46731190509587) (lf 1925288) (lf 46731190509587) (lf 46731190509587)) (lf 1548349) (lf 123709622509781) (lf 16980598971)) (node (node (lf 120409073868947) (lf 14227955796) (lf 120409073868947) (lf 120409073868947)) (lf 680003) (lf 139103053652125) (lf 3440927)) (node (lf 1368103) (lf 12101532530700077006856) (lf 1876069) (lf 3490145)))) (node (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (lf 385069) (lf 1925327) (lf 61029942616103)) (node (node (lf 918828891648401540) (lf 10603487262) (lf 918828891648401540) (lf 918828891648401540)) (lf 434227) (lf 8265082710607389065360) (lf 130857723101360)) (node (node (lf 99516339626117) (lf 109964048269376) (lf 99516339626117) (lf 99516339626117)) (lf 106115557073053) (lf 8255168603) (lf 69826438225983)) (node (node (lf 990895282651873428) (lf 15301697636) (lf 990895282651873428) (lf 990895282651873428)) (lf 117111478853765) (lf 69825364418639) (lf 3391803))) (node (node (node (lf 7231862348606289805445) (lf 3187075) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12685025453) (lf 15906513101) (lf 57731273498697)) (node (node (lf 927837190414786694) (lf 139648580960286) (lf 927837190414786694) (lf 927837190414786694)) (lf 103366241173668) (lf 1531274456545771540) (lf 2056403)) (node (node (lf 118208171532435) (lf 14362894422) (lf 118208171532435) (lf 118208171532435)) (lf 8523341883) (lf 68725718605909) (lf 3195139)) (node (node (lf 53328528793629) (lf 138555109113976) (lf 53328528793629) (lf 53328528793629)) (lf 98530627489893313900199942) (lf 140202699612319) (lf 3162443))) (node (node (node (lf 7305658333200028598407) (lf 11275468816) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7449600047) (lf 7449862223) (lf 13429788191944845393964)) (node (node (lf 82814444134824463330082835) (lf 17046683683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 8120705077) (lf 1540278906820018198) (lf 2040054)) (node (node (lf 50029859676187) (lf 123158724870216) (lf 50029859676187) (lf 50029859676187)) (lf 4362575905) (lf 139103053766869) (lf 3326223)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 123710025212121) (lf 3424599))) (node (node (node (lf 110512261111941) (lf 11275567132) (lf 110512261111941) (lf 110512261111941)) (lf 1369121227842879504) (lf 44535388905489) (lf 17114718439)) (node (node (lf 46732801122309) (lf 105565196386356) (lf 46732801122309) (lf 46732801122309)) (lf 68723839311925) (lf 123709622509769) (lf 9372081034554964132026)) (node (node (lf 981886983818403986) (lf 139652204838996) (lf 981886983818403986) (lf 981886983818403986)) (lf 1728707) (lf 9298167940976811278492) (lf 3195173)) (node (lf 96218610196615) (lf 114912455614601) (lf 13134568226422340206660) (lf 3309923))))) (node (node (node (node (node (lf 286727) (lf 3457381) (lf 286727) (lf 286727)) (lf 126455515504774) (lf 936859236700815496) (lf 125909316706469)) (node (node (lf 7379454313395251101828) (lf 109961632350236) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12953460911) (lf 14027448521) (lf 16040714415)) (node (node (lf 12147925139) (lf 117659824472116) (lf 12147925139) (lf 12147925139)) (lf 68723570745373) (lf 123709622493385) (lf 1711436586065559612)) (node (node (lf 33537051025429) (lf 136353804124246) (lf 33537051025429) (lf 33537051025429)) (lf 55531042054213) (lf 69825498701915) (lf 3162411))) (node (node (node (lf 78582687194285503361908741) (lf 3391859) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 1925293) (lf 5436448837) (lf 13208364209916567371814)) (node (node (lf 25840603766799) (lf 13087522846) (lf 25840603766799) (lf 25840603766799)) (lf 12148170899) (lf 6107619411) (lf 1007699)) (node (node (lf 1237015) (lf 126456722931776) (lf 1237015) (lf 1237015)) (lf 139100905971869) (lf 16846135515) (lf 14093884496544365527102)) (node (node (lf 86441664369572614550798358) (lf 15435915366) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 8412634141899923931268) (lf 123710025195735) (lf 3522881))) (node (node (node (lf 79187223900077411688054791) (lf 3441021) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 15906218149) (lf 15906611405) (lf 876643)) (node (node (lf 114908697059469) (lf 1597475) (lf 114908697059469) (lf 114908697059469)) (lf 417815) (lf 121510330671253) (lf 1126035161941164210)) (node (node (lf 14563860617) (lf 15435874371) (lf 14563860617) (lf 14563860617)) (lf 140200686117051) (lf 53332555767837) (lf 3350935)) (node (lf 53330676293661) (lf 113812943986823) (lf 9371954918371161194702) (lf 3342667))) (node (node (node (lf 9731907719) (lf 109960827043856) (lf 9731907719) (lf 9731907719)) (lf 16040468655) (lf 14027448463) (lf 16980484269)) (node (node (lf 10403111059) (lf 13423149128) (lf 10403111059) (lf 10403111059)) (lf 12685107355) (lf 122609976533143) (lf 8523849851)) (node (node (lf 102815008792731) (lf 136352864600136) (lf 102815008792731) (lf 102815008792731)) (lf 12953567420) (lf 123709890928797) (lf 3326229)) (node (lf 125905424130181) (lf 57729259986953) (lf 123709958062288) (lf 3440987)))) (node (node (node (node (lf 1597573) (lf 3424615) (lf 1597573) (lf 1597573)) (lf 97318121808009) (lf 12175328519692063703106) (lf 125909249589412)) (node (node (lf 9887797121270329483268) (lf 125354795368476) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 106114751766673) (lf 14027432137) (lf 140203773255855)) (node (node (lf 117110136283283) (lf 12080472116) (lf 117110136283283) (lf 117110136283283)) (lf 139101174472891) (lf 136904298930377) (lf 139104127525053)) (node (node (lf 85837127663781805736280076) (lf 126458870415456) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 55531042021381) (lf 53332690001951) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3375481) (lf 13221568645) (lf 13221568645)) (lf 4094042157) (lf 7315497029) (lf 1108016365720846534)) (node (node (lf 113809185431687) (lf 123155906297886) (lf 113809185431687) (lf 113809185431687)) (lf 33538661834773) (lf 14295916691) (lf 679987)) (node (node (lf 5838725143) (lf 138551351017536) (lf 5838725143) (lf 5838725143)) (lf 1564735) (lf 14698569883) (lf 1148555360443678910)) (node (node (lf 999886538786652302) (lf 139653412798566) (lf 999886538786652302) (lf 999886538786652302)) (lf 47834058006599) (lf 140202833862871) (lf 3211591))) (node (node (node (lf 13355786375) (lf 3383707) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 5436465223) (lf 1925347)) (node (node (lf 936845489248256140) (lf 15033172003) (lf 936845489248256140) (lf 936845489248256140)) (lf 4228276247) (lf 990909030104334484) (lf 17114783975)) (node (node (lf 14496743572) (lf 16644595832) (lf 14496743572) (lf 14496743572)) (lf 140200551866527) (lf 68725718556749) (lf 3514795)) (node (lf 319523) (lf 127008023109831) (lf 53332690051153) (lf 3391829))) (node (node (node (lf 13490004103) (lf 125353990062096) (lf 13490004103) (lf 13490004103)) (lf 12819226767) (lf 16040845519) (lf 9298226494919463764140)) (node (node (lf 14161240211) (lf 15302197348) (lf 14161240211) (lf 14161240211)) (lf 16845889723) (lf 9076770979996205891734) (lf 8523833403)) (node (node (lf 102815008776339) (lf 123159530176596) (lf 102815008776339) (lf 102815008776339)) (lf 1597507) (lf 139103053717709) (lf 3490077)) (node (lf 810742502202318980) (lf 12101424440460528091144) (lf 106993846205060452603936802) (lf 3375457)))) (node (node (node (node (lf 106662426886276) (lf 3342701) (lf 106662426886276) (lf 106662426886276)) (lf 92919873962120) (lf 1925325) (lf 61029942616163)) (node (node (lf 112711552868493) (lf 136349911810076) (lf 112711552868493) (lf 112711552868493)) (lf 11879653521) (lf 15101206729) (lf 15906513073)) (node (node (lf 12147925125) (lf 139650057355316) (lf 12147925125) (lf 12147925125)) (lf 106115557138605) (lf 9150593986187843240136) (lf 1139548160517701820)) (node (node (lf 121508719730829) (lf 138553498501216) (lf 121508719730829) (lf 121508719730829)) (lf 125907840344261) (lf 69825364451415) (lf 3522869))) (node (node (node (lf 11074183301) (lf 3473785) (lf 11074183301) (lf 11074183301)) (lf 7315365933) (lf 100344827939109294114897932) (lf 1108016365720617126)) (node (node (lf 113810124955783) (lf 15771877406) (lf 113810124955783) (lf 113810124955783)) (lf 11363464594523139899412) (lf 8043744303020015894674) (lf 2023635)) (node (node (lf 10671546503) (lf 14227767363) (lf 10671546503) (lf 10671546503)) (lf 8523358271) (lf 53332555817045) (lf 9408965512754617893054)) (node (node (lf 8191210140077751713934) (lf 16913358972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 56629748359175) (lf 140202833862815) (lf 3424585))) (node (node (node (lf 11208417415) (lf 3539327) (lf 11208417415) (lf 11208417415)) (lf 3288719375) (lf 6375989319) (lf 68726792429613)) (node (node (lf 1543675923) (lf 1925155) (lf 1543675923) (lf 1543675923)) (lf 532533) (lf 52232641372183) (lf 2039929)) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (lf 1144019321196232862) (lf 123709890978005) (lf 3522823)) (node (lf 55528894341157) (lf 8486466157489772093634) (lf 12986944728738600452128) (lf 3539285))) (node (node (node (lf 110510650499205) (lf 139647641436176) (lf 110510650499205) (lf 110510650499205)) (lf 1450033) (lf 1712209) (lf 69826438094895)) (node (node (lf 46732801122323) (lf 16644374648) (lf 46732801122323) (lf 46732801122323)) (lf 68723839311931) (lf 119311441764553) (lf 17114816731)) (node (node (lf 837756402579759250) (lf 15772319828) (lf 837756402579759250) (lf 837756402579759250)) (lf 811075) (lf 9298167940976811344076) (lf 3522847)) (node (lf 6912598055) (lf 114912455614661) (lf 59930162520133) (lf 3514795)))) (node (node (node (node (lf 4630585349) (lf 3309935) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 1794243) (lf 57731273252903)) (node (node (lf 918828892453732493) (lf 11275583518) (lf 918828892453732493) (lf 918828892453732493)) (lf 3557187603) (lf 1728595) (lf 130857723101360)) (node (node (lf 117108525670533) (lf 116561118134336) (lf 117108525670533) (lf 117108525670533)) (lf 139101174472877) (lf 8255135771) (lf 1720444884832075870)) (node (node (lf 990895282651873420) (lf 15772450916) (lf 990895282651873420) (lf 990895282651873420)) (lf 125907571875973) (lf 52232641437727) (lf 3178813))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 14027432077) (lf 66527500755017)) (node (node (lf 927837191354310790) (lf 1376291) (lf 927837191354310790) (lf 927837191354310790)) (lf 103366241173652) (lf 1531270608053633044) (lf 2056371)) (node (node (lf 118208171532423) (lf 15033172035) (lf 118208171532423) (lf 118208171532423)) (lf 69823216705567) (lf 51133398294557) (lf 3227907)) (node (node (lf 35736342749201) (lf 139654620758136) (lf 35736342749201) (lf 35736342749201)) (lf 98531217785703672605851654) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 1122313) (lf 98965710602256) (lf 1122313) (lf 1122313)) (lf 7449468943) (lf 7449731087) (lf 16980484325)) (node (node (lf 10134659219) (lf 12080971828) (lf 10134659219) (lf 10134659219)) (lf 4228358203) (lf 1540282755446259734) (lf 16712122584)) (node (node (lf 10404368998033204142098) (lf 125357748158536) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11806208975238779502624) (lf 121510733455517) (lf 3522833)) (node (lf 95119098552453) (lf 1646665) (lf 123709890961617) (lf 3473751))) (node (node (node (lf 11342585993) (lf 98966515908636) (lf 11342585993) (lf 11342585993)) (lf 106114751783081) (lf 53331750395921) (lf 16040911055)) (node (node (lf 10182836931262867980292) (lf 12080144436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 68723839311917) (lf 136904298930391) (lf 2072701)) (node (node (lf 981886983952621714) (lf 123159664394326) (lf 981886983952621714) (lf 981886983952621714)) (lf 1859779) (lf 9298154428528259072156) (lf 3227941)) (node (lf 127005338443943) (lf 114912455598217) (lf 13134568226422340206628) (lf 3342691))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3506533) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 97318121824421) (lf 972888033719779464) (lf 130307497435301)) (node (node (lf 15944059559941) (lf 116558702215196) (lf 15944059559941) (lf 15944059559941)) (lf 11879702673) (lf 15101206735) (lf 140203773452495)) (node (node (lf 14295408787) (lf 123157382692916) (lf 14295408787) (lf 14295408787)) (lf 95507501207548606221221916) (lf 15101272277) (lf 14020088513050138345532)) (node (node (lf 51129237069845) (lf 138552827412566) (lf 51129237069845) (lf 51129237069845)) (lf 46734143692805) (lf 53332690034719) (lf 3244331))) (node (node (node (lf 9463472261) (lf 3424627) (lf 9463472261) (lf 9463472261)) (lf 1532079) (lf 6241787981) (lf 13208337187768711561254)) (node (node (lf 43432789811215) (lf 109961766567966) (lf 43432789811215) (lf 43432789811215)) (lf 12550824083) (lf 5839151123) (lf 1007667)) (node (node (lf 2080563219) (lf 12885778496) (lf 2080563219) (lf 2080563219)) (lf 139100905906333) (lf 14832853147) (lf 140204310388959)) (node (node (lf 86441664369572614550765582) (lf 15772467302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 8412670170696942895236) (lf 140202833862875) (lf 3547567))) (node (node (node (lf 9597689991) (lf 3506557) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 14832738445) (lf 1007723)) (node (node (lf 114908697059465) (lf 13422362659) (lf 114908697059465) (lf 114908697059465)) (lf 516135) (lf 990910679573217476) (lf 17114800375)) (node (node (lf 14563844233) (lf 15436636262) (lf 14563844233) (lf 14563844233)) (lf 106115691307167) (lf 68725987057741) (lf 3375365)) (node (lf 53330676293649) (lf 127008023060679) (lf 8265145767599913156766) (lf 3391821))) (node (node (node (lf 92918464454791) (lf 116557896908816) (lf 92918464454791) (lf 92918464454791)) (lf 12819226791) (lf 14966972615) (lf 15906480301)) (node (node (lf 12013723795) (lf 14228455508) (lf 12013723795) (lf 12013723795)) (lf 16845873339) (lf 9076798002144061571270) (lf 8389615707)) (node (node (lf 120407194837147) (lf 138551887888456) (lf 120407194837147) (lf 120407194837147)) (lf 106115624304816) (lf 139103322218701) (lf 3277083)) (node (lf 99517413499013) (lf 57729796874309) (lf 123709823844560) (lf 3490139)))) (node (node (node (node (lf 1204359) (lf 3457383) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 1695949) (lf 1062975421309026468)) (node (node (lf 86321394720901) (lf 126454307012636) (lf 86321394720901) (lf 86321394720901)) (lf 12953460909) (lf 114912724066449) (lf 16040960209)) (node (node (lf 10537312389) (lf 15772057652) (lf 10537312389) (lf 10537312389)) (lf 103916399665309) (lf 15101272265) (lf 139105000063196)) (node (node (lf 85837127663781805736230924) (lf 15033262176) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 97926681079912863791333380) (lf 69825498701903) (lf 3375413))) (node (node (node (lf 10000375941) (lf 3408249) (lf 10000375941) (lf 10000375941)) (lf 7315267629) (lf 5167947789) (lf 1108016365720846502)) (node (node (lf 96217938927759) (lf 125354929586206) (lf 96217938927759) (lf 96217938927759)) (lf 29140480991253) (lf 14698602707) (lf 1666398938913718322)) (node (node (lf 5838659591) (lf 139650862661696) (lf 5838659591) (lf 5838659591)) (lf 4362592315) (lf 16846119067) (lf 1148555360443547838)) (node (node (lf 999903581552459926) (lf 16643981419) (lf 999903581552459926) (lf 999903581552459926)) (lf 56630151028807) (lf 123710025162911) (lf 3227975))) (node (node (node (lf 10134610055) (lf 3408255) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 6376005711) (lf 2056427)) (node (node (lf 936845489248256136) (lf 15301640227) (lf 936845489248256136) (lf 936845489248256136)) (lf 3422871575) (lf 990910679573102740) (lf 17114783959)) (node (node (lf 118757323341960) (lf 16912449603) (lf 118757323341960) (lf 118757323341960)) (lf 140200551768223) (lf 51132995575837) (lf 3547567)) (node (lf 417827) (lf 118211393151111) (lf 1585320401457348688) (lf 3424597))) (node (node (node (lf 110512261111943) (lf 126453501706256) (lf 110512261111943) (lf 110512261111943)) (lf 16040583343) (lf 14966972559) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 15436415078) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12550824091) (lf 9076798002144061472918) (lf 17114833147)) (node (node (lf 120407194820755) (lf 125358553464916) (lf 120407194820755) (lf 120407194820755)) (lf 565315) (lf 121510330736797) (lf 3522845)) (node (lf 1026915284316102788) (lf 12101532526851584983048) (lf 15504023779) (lf 3408225)))) (node (node (node (node (lf 1089541) (lf 3211631) (lf 1089541) (lf 1089541)) (lf 96768366002312) (lf 1695939) (lf 57731273482279)) (node (node (lf 95118293049477) (lf 138548935098396) (lf 95118293049477) (lf 95118293049477)) (lf 12953460881) (lf 14027399313) (lf 15973843152)) (node (node (lf 14295408773) (lf 12885450816) (lf 14295408773) (lf 14295408773)) (lf 106115557138589) (lf 1794139) (lf 139104060407996)) (node (node (lf 846763051944411276) (lf 139653010145376) (lf 846763051944411276) (lf 846763051944411276)) (lf 112713432342661) (lf 52232909938719) (lf 3506487))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (lf 7315234829) (lf 14027432133) (lf 9076870067985174806694)) (node (node (lf 113811198828687) (lf 136350046027806) (lf 113811198828687) (lf 113811198828687)) (lf 103915996995749) (lf 1744981) (lf 2023603)) (node (node (lf 14429708439) (lf 14228676692) (lf 14429708439) (lf 14429708439)) (lf 69823350956079) (lf 68725987057755) (lf 3162371)) (node (node (lf 18144022470673) (lf 17046683755) (lf 18144022470673) (lf 18144022470673)) (lf 56630687948871) (lf 140202699612375) (lf 3457353))) (node (node (node (lf 13355901063) (lf 85771570872336) (lf 13355901063) (lf 13355901063)) (lf 7449485359) (lf 7449731143) (lf 68726792233005)) (node (node (lf 1812111379) (lf 16643981347) (lf 1812111379) (lf 1812111379)) (lf 991285) (lf 1540282755446358086) (lf 25233924200)) (node (node (lf 17044376608787) (lf 116561655005256) (lf 17044376608787) (lf 17044376608787)) (lf 1581121) (lf 139103322218715) (lf 3211529)) (node (lf 55528894275589) (lf 7896134315035445444742) (lf 1585320401457250336) (lf 3359063))) (node (node (node (lf 11342520453) (lf 86871887822876) (lf 11342520453) (lf 11342520453)) (lf 35737416622097) (lf 53331750412361) (lf 13503516619794991923246)) (node (node (lf 46731190509573) (lf 16912810108) (lf 46731190509573) (lf 46731190509573)) (lf 68723570860085) (lf 136903762043093) (lf 17114816699)) (node (node (lf 981871590655615122) (lf 136353669906516) (lf 981871590655615122) (lf 981871590655615122)) (lf 1614019) (lf 8265136760400524181660) (lf 3211553)) (node (lf 6912532487) (lf 119310502125765) (lf 59930162520101) (lf 3539297)))) (node (node (node (node (lf 2483134469) (lf 3342703) (lf 2483134469) (lf 2483134469)) (lf 10994736881380318609442) (lf 1925339) (lf 61029808365639)) (node (node (lf 918828892453707908) (lf 98966650126366) (lf 918828892453707908) (lf 918828892453707908)) (lf 483379) (lf 5839167571) (lf 15973613744)) (node (node (lf 117110136348821) (lf 117660629778496) (lf 117110136348821) (lf 117110136348821)) (lf 139101174472861) (lf 104576584825608357357961242) (lf 1720444884832075838)) (node (node (lf 990895282651824268) (lf 136354743648356) (lf 990895282651824268) (lf 990895282651824268)) (lf 125908377247941) (lf 69825364418591) (lf 3350935))) (node (node (node (lf 4764803079) (lf 3375485) (lf 4764803079) (lf 4764803079)) (lf 15906250925) (lf 14832738501) (lf 66527500738633)) (node (node (lf 1187857) (lf 12080021539) (lf 1187857) (lf 1187857)) (lf 99517749035156) (lf 12544200348022960848916) (lf 1859795)) (node (node (lf 963857191810515078) (lf 15033983072) (lf 963857191810515078) (lf 963857191810515078)) (lf 8523341871) (lf 68725718605853) (lf 3252619)) (node (node (lf 53328528793617) (lf 139654889193596) (lf 53328528793617) (lf 53328528793617)) (lf 98531217821735768159698950) (lf 122609976598687) (lf 3244363))) (node (node (node (lf 40133315338247) (lf 105562780467216) (lf 40133315338247) (lf 40133315338247)) (lf 11879702695) (lf 14027448519) (lf 15906676941)) (node (node (lf 10403094675) (lf 12886278208) (lf 10403094675) (lf 10403094675)) (lf 8254873627) (lf 12617996332616565440534) (lf 16712122584)) (node (node (lf 10404369013426366930962) (lf 126457259802696) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 106115691421873) (lf 139103053766813) (lf 3522835)) (node (lf 125905692598437) (lf 44535120453701) (lf 1013431976714764496) (lf 3490135))) (node (node (node (lf 13490069641) (lf 105563585773596) (lf 13490069641) (lf 13490069641)) (lf 97318524493969) (lf 53331750363153) (lf 16040911023)) (node (node (lf 10182981046450943836164) (lf 13087703092) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 68723839311901) (lf 15101272279) (lf 68727732019293)) (node (node (lf 1286173) (lf 125358687682646) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 9298167940976408625308) (lf 3309861)) (node (lf 127004935774343) (lf 119310502109321) (lf 13134550210374361710628) (lf 3375461))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135a4e0c3b109ad 0xb0a4e1c3b70b12 0x1c8208dc11b03c2 0x271e1a089c58dca) (w 0x12e24e4c49f09b1 0x8a24e5c7010d4a 0x1c824e6c3450692 0x210c40049cf8d4a)) (q (w 0x274e221809a93a3 0x139a4eac3170579 0x1f5a4ebc6cf0b7a 0x276e3d889d9909a) (w 0x21024eec593138d 0x27863f789df9086 0x27962e989e38e02 0x2ea105c20b06c1))) (q (q (w 0x1b0431749e784e2 0x1aec39549e98d6e 0xdc1d249eb8d6a 0x1c3c26384c90cba) (w 0x10824f6c4ab0de2 0x13624f7c5b30b52 0x1aec26449f18d5a 0x1bbc38749f38e1e)) (q (w 0x27de24f84ba93eb 0x4dc4fcc6cf09d5 0x27f6426884a93f7 0x1c1439089ff907e) (w 0x136a500c6e50b3e 0x281624f8a03825a 0x13a627486b509dd 0x132a277c5ab0782)))) (q (q (q (w 0x28260908a078736 0x282e489865d1211 0x8a2506c6b10e1d 0x188a507c343068e) (w 0x144c4ab4a118bd6 0x14244bb4a138a16 0x256a50aca1312ca 0x259250bc5130a22)) (q (w 0x286650b89930a1e 0x286e48085091205 0x2876425884d1059 0x132250fc6ef0e25) (w 0x21343e54a218232 0x20cc3b54a238fae 0x208c3574a258f22 0x210c3d048238ea2))) (q (q (w 0x28a641e87bc944f 0x28ae473850711d5 0x1fb2516c319143d 0x28c64258a2f909a) (w 0x288c25e4a338bae 0x127c51bc4d7146b 0x28ee1a782289473 0x28f64ad850912d9)) (q (w 0x28f4287850712ad 0x1d343f985d6947b 0x14044be47a38f46 0x143c4ac4a3f92b6) (w 0x1f7251fca3f09fe 0x1f02520c80f1042 0x1d9e20687671036 0x1f323e0c6a90bfd))))) (q (q (q (q (w 0x290e3f7881b9086 0x2472522c65d0c11 0x1f5a523c91b0a12 0x29262e88a2f945e) (w 0x1f343a487ef0bb1 0x63c51282b49497 0x293651784d6944b 0x1fca527c3c70c65)) (q (w 0x1e8c1ae47f38fea 0x147416f81608f47 0xb7e1e384ec82c3 0x1f3a28ec6e50e39) (w 0x12fc3b587cf9066 0x16bc275476b831e 0x294e352871c94a3 0x131a52aca330e41))) (q (q (w 0x143c4904a578726 0x1b9438f4a599236 0x2976377871094b7 0x76c0f1899d0451) (w 0x297e1e484e8933b 0x1b94530c3350e41 0x21f408c888694c7 0x299e35b82bc94cb)) (q (w 0x2442534c2890451 0xdaa535c9010a26 0x12542f34a6d8526 0x2214287888a94df) (w 0x1b1c365898894e3 0x239c08c88dc94e7 0x255c08c890094eb 0x244408c897694ef)))) (q (q (q (w 0x29ee32e871694f3 0x1c5a3b6c74d0ed9 0x4644bd4a7d8632 0x1fac3e14a7f922a) (w 0x2a0610f840d0f12 0x2a0e32586830451 0x1b72542c30d063a 0xa9415e4a878d96)) (q (w 0xd8a545c10d1513 0xf2400a4a8d8526 0x2a460ed82c2951f 0x48a549c3190e25) (w 0xd2c1b44a9581be 0x87c3a2878a952f 0x2a6625484c88f17 0x1c4a54dc0590429))) (q (q (w 0x1bcc1144a9d864a 0x27ee2e089fa953f 0x299408881131205 0x2a862b884c894cb) (w 0x2a8e20384370811 0x52552c2390451 0x198c38b494d929a 0x2612554c573154f)) (q (w 0x2562555c5010a26 0x2ab655589650a06 0x2abe40288210fa1 0x133a558c5ff097a) (w 0x2ace1c9856f0216 0xaf255ac58b0bad 0x292c2604ab7864a 0x2ae63fa87d29497)))))) (q (q (q (q (q (w 0x862547c379151d 0x2af60f18abb8526 0x20ba55fc8331061 0x8fc1144ac19036) (w 0x2b161a383431587 0x2022563c5af09d1 0x2b263ff8809909a 0x14c2565c6eb0e41)) (q (w 0x159c2ef4acd8de2 0x1e263c4821e959f 0x85a568c6c70db9 0x15ac54e4ad383fe) (w 0x2b5e220869695ab 0x119c290843f0841 0x14c256cc5e50bce 0x1b5a0b5c4b302d6))) (q (q (w 0x18643914adb9582 0xa240ed821895bb 0x2b86149836895bf 0x2b8e332828b0d41) (w 0x212c572c9cf09b1 0x1fb4425c7510fae 0x4440a94ae78bae 0x2296452801495d3)) (q (w 0x1a62575c54b031d 0x162c5734aed848a 0x2bbe149821695cf 0x2112578c31f06d5) (w 0x152c3824af39066 0x2bde29286c495eb 0x175257cc6c90dbd 0x14cc38245d58386)))) (q (q (q (w 0x289e513884095f7 0x1b1257ec10f02a5 0x28a440b46f98df2 0x2bfe33b8a29881a) (w 0x2144580c8330fb5 0x1ed641987b49607 0x1bbc3954b058fe2 0x2c26415873c960f)) (q (w 0x8a2585c2450431 0x1efa586c3110646 0x2c2620680071612 0x1c124f1c9e30b9d) (w 0x1c12587c7491082 0x2c4e2ec8b1193c2 0x1eca58ac58b09ad 0x14c258bc7cd1086))) (q (q (w 0x8a258cc1670abe 0x19a43054b1b8546 0xc4c1938228963b 0x2c7e5188720864f) (w 0x295619c859314a9 0x6cc0d682eb06a5 0x1d0e3a2874286a7 0x1eea3a2c2a501dd)) (q (w 0x1d6620687591076 0x200425c86a90bf5 0x173a400c7490f9a 0x164c590c8530fe6) (w 0x1fd43ef4b2393ba 0x2a223cbc797164b 0x1b8c3904b278212 0xd644e24b29865a))))) (q (q (q (q (w 0x20fc42885d30e0a 0x1f6c3a8874b0fda 0x1b9424f84d70fae 0x1b9438043598a86) (w 0x2cb637886c49657 0x2cbe2a280f90975 0x1c12598c6c90db5 0x27842ec4b338dca)) (q (w 0x293652685d293c3 0x2cd649183851235 0x108259bc49f09ad 0x1a7c34c845f0cce) (w 0x2c442e9466786f2 0x1a7c11f86969673 0x2cf651785d29677 0x19b227bc4f70db1))) (q (q (w 0x8a236cc6971676 0x1fd43dc4b3f8dee 0x2d0632886988f73 0xdac1b4831b141d) (w 0x283c18583649687 0x2d165a182890452 0x21125a3c3850971 0x1c042608b498f9e)) (q (w 0x182c306865106fe 0x1c1435284ba9697 0x1d3442287d3169b 0x1d2e3c887930e96) (w 0x1cf639f873d000d 0x12ec39fca231629 0x126c34b474d893e 0x1f4e23a86968f23)))) (q (q (q (w 0x1a6434f843b0cd9 0x24041c28908969f 0x2d4e216870096a3 0x1e621d3c039074d) (w 0x7f411447998e9e 0x6760b2819c96ab 0x1c023a7c74f0f29 0x2c142ec47958ca2)) (q (w 0x1e1e3c3821e960b 0x1c045abcb490975 0x1efe3df840c96b3 0x8a25adc3090451) (w 0x21fc5aec321061e 0x1a943824b5f9252 0x1f3442084b916c3 0x59c29847498e92))) (q (q (w 0x292a3e6c6f50b76 0x27443d948418a8a 0x2d9612082bc96c7 0xaa23dbc8210f6d) (w 0x2c5c25e42a981d6 0x2da6047819e96cf 0x12e25b5c66b0c15 0x1cdc0034b6d8a82)) (q (w 0x151425d47378e72 0x27643c74739912e 0x2dc62a285d296df 0x2cfa1acc58b06b1) (w 0x16ec39a4b3f8c9e 0x1f5c26d4b738dea 0x1d4625d87cb0ea2 0x2dd62c58b3d1629))))))) (q (q (q (q (q (q (w 0x2c525bbc6ef0e59 0xe843064b79893e 0x2df60b1819a96f7 0x175a04bc097033d) (w 0x2dfe26e8a2f945e 0x162c47c4b818b1a 0x58c0774b8391d2 0x2e1e1a68734970b)) (q (w 0x2e2607c85450e99 0x1b7a5c5c50b0dbd 0x1f40674b8d8a06 0x2e460b3819a971f) (w 0x1b825c9c5130dbd 0x1741f84b958a26 0x2e6607884ba972f 0xc0c5cdc1bb1671))) (q (q (w 0x2e7e23c85ce973b 0x2e86092805d0291 0x2ea5c3c6f7170d 0x20c0a94ba384d2) (w 0x2e9e3648b92974b 0x136a5d4c7d909b5 0x2d6a3cbc2d30f2e 0x9041944b5b862a)) (q (w 0x2e3e14a8b8e9757 0x152c5d6c1c31671 0x14443704baf8dca 0x2ece28886de9763) (w 0x1c245dacb490971 0x12a42654bb7870a 0x2eee42687fe9773 0x2ef62cf83390e41)))) (q (q (q (w 0x15444fb8b490e09 0x1e5a5dfc30301f2 0x1a625e0c341025a 0x1c925e1c69f0876) (w 0x2d6a5e2c6230d46 0x2f1e1b483650506 0x27325e4c55113ed 0x2f2e1b2836b051a)) (q (w 0xaea27ec4fd150d 0x8fc38886bd0472 0x2de05b81b0950f 0x12ea5e6c0af019d) (w 0x56c5404bcf8aa2 0x20cc4284bd182b2 0x2c5e58b83f297a7 0x139a5eacaf31005))) (q (q (w 0xb0a5ebc4af0b4a 0x26f25ecc36b0472 0x288c25d4bdb8b3e 0x26d45ad4bdd9392) (w 0xc6c1144bdf8632 0x16d4397430b8616 0x67c2ac817c97c3 0x8f61b5823d032e)) (q (w 0x1c125f1cb350979 0x2f962a88b5796ae 0x290426d4be78dca 0xa8c0f782ba97d3) (w 0x2d8c1f74beb8446 0x19c43398a8096c7 0x2fbe354862697db 0x18ba4edc9db07dd))))) (q (q (q (q (w 0x12c0a84bf18bde 0x127c1d8875097e7 0x54c01582be8ea3 0x167c4e34bf5822a) (w 0x2fe6142836897ef 0x1aac3fa88110c4d 0x1aae26d87970fbe 0x122e2b3848b0bcd)) (q (w 0x12fc3cbcb490e0d 0x200e41988028fbf 0x1c425fdcaaf0bf5 0x2f4c4064bfd8ca2) (w 0x243c4f7889e97a7 0xa3c507490f91fe 0x203a4f7c36506d6 0x121c2f2480f9042))) (q (q (w 0x121c2d585e497ff 0x16942ac85e09803 0x2dbe5b782b49807 0x2f42602c07915f9) (w 0x288c25c4c07814a 0x26fc2cf88b89813 0x2f543834c0b930e 0x20844024c0d8c06)) (q (w 0x544014814c900b 0xaf41718baa981f 0x4441614bab857e 0x304e12f83689823) (w 0x305618a8b5b141e 0xd941b5828d141d 0xa0c0578272982f 0xc545ad8c15141e)))) (q (q (q (w 0x1af415e4c15982e 0x14cc0788c198e26 0x180a60dc4b9097a 0xaf40e986bd17fa) (w 0x2bcc4184bfd8586 0x1b94418c6d70e0a 0x30765f784da95e7 0x137460fc9d91059)) (q (w 0x2bca610c3b10dae 0x287436b4c238aa2 0x1b5c60f84d8943b 0xbc2613c49f184b) (w 0x2c0c4e44c2982ca 0x30b650e89c49857 0x30be014802b0585 0x2b0636b8ac10975))) (q (q (w 0x99c618c0550405 0x30d632e87109867 0x136c2ff8bbb0fad 0x2eee2f583b1070a) (w 0x2fda552c2611549 0x30de096859f1856 0x3c40888bcf1129 0x30ee02686329873)) (q (w 0x2a925ecc31517b1 0xaf41618c3d8546 0x307c36b4c3f86d6 0x310608c84ca983f) (w 0x2592621c59f184d 0x1b0415d4c458ea2 0xafa624c60b188f 0x12a46204c4b8d82)))))) (q (q (q (q (q (w 0x313e21d85e6989b 0x27a628c4950d3d 0x1d0c0034c538892 0x31562d284e88e87) (w 0x315e2f786d10c65 0x280262cc0ab019d 0x7ac15f4c5b8672 0x12e40c381a498bb)) (q (w 0x20cc3e58773097a 0x13643eb87db109a 0x18920c3c49f070a 0x2b6c5e747738bd6) (w 0xafa3edc49f0faf 0x20bc36b4b6596ca 0x2c004813e98bf 0x2d9e5b383ee98c3))) (q (q (w 0x318e17f855118b5 0x1e92632c3b11249 0x21541ae87a58f4e 0x31a6018819e98cf) (w 0xec4635c5eb0c4d 0x2ef458184d898db 0x1cb2581c6e50b3e 0xe640f74c6f967e)) (q (w 0x1022638c2bf0996 0x283c1b44c73892a 0x2036419880c98eb 0x31de18e830d0451) (w 0xcaa63cc0f9179d 0x18b263dc221044e 0x127c5ee4c7d8bde 0x31fe01684ca97bb)))) (q (q (q (w 0xce43728c671779 0x1dd63d3877498cf 0x2ef2286c50d0dc1 0x1a0c59f4c818dca) (w 0x1082641c7330e5e 0x1ae437a8637128e 0x320a642c72b0c9e 0x1b3433d8b871476)) (q (w 0x321e09688b89477 0x322618a828f06d5 0x2cfc114834d0e5d 0x1af432487109917) (w 0xc641b282bd187e 0x1cc43588732987f 0x1cce09688b08e63 0x32364b383851341))) (q (q (w 0x7ba647c2a5027d 0x279a648c0310486 0xcc4e949e788e2 0x2e8e0288ba293a7) (w 0xf6a37dc64f0df5 0xde41ea43db86f2 0xf661bc83d887ab 0xf5a2f8c37d0be1)) (q (w 0xdec25a43d786f2 0xea61bb83a8896b 0xe921d1c3770745 0x13ec27743a586ee) (w 0x19b6324866c89df 0x13da1d3c377074d 0xbbc15444f78d96 0x313627c8c4c8553))))) (q (q (q (q (w 0x196a4eac11113a9 0x190432c465b8c82 0x7e60e681f88cb3 0xe3a1c8c36f0721) (w 0xdc41dd438f86de 0xefe1b883be8777 0x7621dec3710779 0x190c33c41d98396)) (q (w 0x19de32186768cf3 0x2b4a2f6c6450bd9 0x18ec6364c9380de 0x2a1e1918a8698db) (w 0x199a56cc37715b1 0x10744f64225844a 0x27b62a58b9c8ccf 0x8f25cec64317d9))) (q (q (w 0x1d04003423d8446 0x1e39d80068e83 0x112012c7470049 0x1d54022473b8ea6) (w 0x36e3af80da808b 0xb8210fc785043d 0x1eec20642e18f36 0x1d4e3de840c8e8f)) (q (w 0x10323aac7c30819 0x1f1c21a440d8f8a 0x1d7e3f1851e886b 0x147a3c2c7e70a3d) (w 0x1fe42f6451f8fca 0x1eee3fe85ec8f37 0x1aba2f6c7fb0bd9 0x209c35747bd904a)))) (q (q (q (w 0x1abe41486ae8f87 0xb823b8c84d0ee1 0x210c21a42e19086 0x1d7e421875e886b) (w 0x1cea3dec8430f79 0x20cc3e1473b9042 0x1e163fa87848f87 0x1d723b7c7a70edd)) (q (w 0x1e9c022475d8f4e 0x36e3d380da808b 0x1d1a10fc83b043d 0x20f43bd47479076) (w 0x1e41e80068ef7 0x1d8a3a9c83d0ea5 0x20ac3be47639056 0x1e9e41587aa8efb))) (q (q (w 0x1e6a3d5c82b0f5d 0x1fac3a0479b9056 0x1d563f587548e83 0x1e023adc79f0eb5) (w 0x1e7c3b447818f3e 0x1d963cf87648ed3 0x5220bc4170029 0xddc00a437b86f6)) (q (w 0x1e7e462801486ef 0x521b6c36d0029 0xdf400a437986f2 0x1046208801486fb) (w 0x5220ec41d0029 0x250c00a47af91c6 0x1f1e49980148f8b 0x523f1c9370029)))))))) (q (q (q (q (q (q (q (w 0x254400a47e59232 0x1fae4aa80148fcf 0x523fac93b0029 0x24fc00a47f9928e) (w 0x1ff647f80148ff7 0x52410c8630029 0x4c21040159106 0x3600684208027)) (q (w 0x1eea008c0110841 0x7442f6442183a2 0x1e6e0e8879a8bdb 0x2952333c4130ccd) (w 0x18f461047bb8382 0x8f618d823c904b 0x183a413c63b1775 0x7ba307c7090ca2))) (q (q (w 0x20a615f8b650056 0x3400880131299 0x1984194482b9362 0xafc419c60b0546) (w 0x20ee0f18c4b0586 0x20f632f84910d2d 0x210e2d385b10021 0x324c10a823903e1)) (q (w 0xca415e484d83fe 0x218e35e86f716ca 0x220e0f182a5057d 0x231648083b11215) (w 0xd42471c67b0d31 0x1bbc583872f04de 0x129c1d9873c86a3 0x10d247fc4d909ba)))) (q (q (q (w 0x154c1c1808b08f6 0xe144b444358ca6 0x18fc4d1447b9346 0x18fc453491992d2) (w 0x18fc4ab4933915e 0xbfc43e493792de 0x121c2ef42fb85f6 0x24fe25683769277)) (q (w 0x24224a1c4cf1442 0x259a4a3c9010c7e 0x1daa4a8c9a10c7e 0x69a3b5c38d010e) (w 0x69c05381a5180e 0x19840fe8b3e814f 0x19ec471872d0c5e 0x3224aac5ef0d9a))) (q (q (w 0xaea52ac26104da 0x2fac1518bbb806a 0x2a1c130822917d7 0x2fb661f836b06ca) (w 0x301e1618c91033d 0x2c2625184a11611 0x17fa582cb0507e5 0x1aa41618c2183a6)) (q (w 0x274426084b901e2 0x8fc54f4c919036 0x1cba54fc7170e26 0xc645f64c958dde) (w 0xa8c5f582bc97db 0xa34141822897d7 0x2b2e2c28aca992f 0x13b206cc0d902b9))))) (q (q (q (q (w 0x161c2e9415d8d76 0x1aee1518c288b0f 0x1bc42dc84af1631 0x12c409d80ee9633) (w 0x4240b182a51853 0x326651885d28213 0x326e29a85851596 0x174a64ec5350971)) (q (w 0x1b3c64a4c9f8b0a 0x161e29a85869943 0x327a651c5b71055 0xa3404f4c9f8a72) (w 0x164c391428d8886 0x11143894ca58682 0x32a61e089d6994f 0x1322655c56d14ad))) (q (q (w 0x16e44154cad8242 0x4c3f24caf8b7e 0x342658c00d0022 0x443f54cb3811e) (w 0x316265ac9b9001a 0xcf4390406980d2 0x7442fe88ce867b 0x4f452f4cb78396)) (q (w 0x21543ba81a494bf 0xc1e3ce83069973 0x1c023cec0330749 0x13d42644cbb8c8e) (w 0x32fe2df84e8997b 0xbe4660c6e90e09 0x94c12b871e9987 0xdcc1b784b8998b)))) (q (q (q (w 0x1d1c409865a998f 0x1d1c3e44cc98c82 0xf1c27344818902 0x9ac58647c98da2) (w 0x190465d4ccb8c96 0x195411687089977 0x194c1c58800845b 0x333e0218626999b)) (q (w 0x94612b82510ee5 0x188a668c8051069 0x335622a8cd388b6 0x335e18c8317112d) (w 0x1a7a667c041199d 0x17ac2fd4cd98cf6 0x32f62548cbc99b7 0x337632386430e39))) (q (q (w 0x94e1298255034d 0x18b212ac4310bf5 0x338633d8cdf878e 0x1c3a667c5eb199d) (w 0x11dc1f84ce38ca2 0x339e01c837699cb 0x1cd2674c66503dd 0x164c6164ceb8cf6)) (q (w 0x12a408f84cc99db 0x32c64948cb099df 0x33c621284291001 0x17ea679c8190ced) (w 0x1c7a67ac6410c8a 0x10fc2bd4cf78dda 0x203c41a4cf98996 0x33ee3328a5c906b)))))) (q (q (q (q (q (w 0x4c1bc4cfd8646 0x320c147836699ff 0x207c33b4d018696 0x3400887f4903f) (w 0x1cd2681c9830026 0x2d946384d058d72 0x341e50482a5021a 0x20ac24683930805)) (q (w 0x139c27685b70092 0xf2425486cf1952 0x15cc2af882a9a13 0x34364e68c829a17) (w 0xa3c14289cd18dd 0x343e40e867698df 0x1f2627a84a90f91 0x2a2688c33f0f11))) (q (q (w 0x13a2054c1a70eb6 0x11d42e8475b8756 0x34561e384089a27 0x345e242848d1055) (w 0x1324265843f0749 0x346e005810d1a33 0x1c0268ec6f30e21 0x277c68fc4b90bf2)) (q (w 0x32644e24d219036 0x2c1c1378c8a9933 0x26fa691ccfd1942 0x1c42692c8b90b26) (w 0x349e1148b0d0cca 0x2ce2694c37f07dd 0x34b62c98d2b8dca 0xe92697c01119cd)))) (q (q (q (w 0x132c21f8d31801a 0x1ae43164d338992 0xd3c6414d358e56 0x163c2c287549a6f) (w 0x32762508c9c9a73 0x26e64dc80131969 0x30545e3826f16b5 0x150c2e94c15982e)) (q (w 0x34ee2a585d2996b 0x34f614782850451 0xd8a69fccfd1399 0xbcc3a44d419a7a) (w 0x30544334d439922 0xdaa6a2c9751152 0xf2467f4d47852e 0x4341bc4cff8782))) (q (q (w 0x28262548a089a93 0x101a6a5c3970815 0x80a6a6caa30752 0x80e319862d04d6) (w 0x17c26a7ca430981 0xb420045f18c9a 0xea4200464d8812 0x354e52184ba9aa3)) (q (w 0x2eec15e4d558ba6 0xe5c24784029777 0x12c41bd407580ea 0x123e34086d8872f) (w 0x355e331856d13e9 0x356614380af0199 0x356e341834f0e59 0x357608f8b5d0579))))) (q (q (q (q (w 0xaea6a0cbeb1a81 0x1adc3888bbb19d2 0x7642ff4ce98d62 0x334e1d78cd29abf) (w 0xe0e1c186530bf5 0x8a26b0ccc71269 0x1a6c5c3828b0502 0x359622083a49ac7)) (q (w 0x358a66accd50bad 0x2ae425c4d638cf6 0x11343114d67900e 0x335666a8d6988a2) (w 0x24c26b5c8170cf1 0x35b61b8836f07d6 0x175a6b7c67b0d35 0x7cc10b45918b22))) (q (q (w 0x35ce32887089ae3 0x7626bac5b709cd 0x1b3c6704d778466 0x20c6352883099c3) (w 0x35e63f88abf0dad 0x13941eb4d7b8ba6 0x2e326bec05708ce 0x2fd43d74b8d8d96)) (q (w 0x15e26bfc131026a 0x22722bcc57f0826 0x44455b457f8b1a 0x7145b84ab78d6e) (w 0x360e5d888f49b03 0x17926c2c1110579 0x36262d98d878906 0x6bc0d6826d0175)))) (q (q (q (w 0x363620c85a91b17 0x2b026c7c2d511bd 0xb5c46e4ac1893e 0x23d44798bed1b23) (w 0x1b43d74d938a1a 0x36560a68151020a 0x8a432e82ed0e21 0xc641b58261150e)) (q (w 0x364c6c882ed91e6 0x143447a82d911be 0x1e408a81529b27 0x35326cacd951b2f) (w 0x8fc11c8c470c16 0x23e44e6831506d6 0x15c4748bdd0b3e 0x21ec3d785510272))) (q (q (w 0x44408c81050282 0x49447980f114ea 0x143c46e8d971b2a 0x2f665ec89cc8473) (w 0x239c5ec8c3711f1 0x3a40998d0711d2 0x8e40a9806d0f5e 0x365c6ca82d911be)) (q (w 0x364c47b82d711ba 0x143447a850f11e6 0xc2469e40e9913a 0x237c46e836506d2) (w 0x23d447982d905ae 0x1eba074c0e90a1a 0x365c6ca8131026a 0x23d407482d711ba))))))) (q (q (q (q (q (q (w 0x1c3a074c50f0a1a 0x18f436b42398cba 0x28ac53a814c9a0f 0x36662b184ce9b27) (w 0xbb65f682ed06c9 0x360a6cdc8f30632 0x367e46e8d9d85ae 0xb646c14d9b9b36)) (q (w 0x366e6cd88df1b43 0x317e1c28d4318bd 0x237a6d1c2d911e9 0xe40f74da585b2) (w 0x250c2998a009b4f 0xec45808a0511ce 0x2be45fb88ef10a2 0x4c4099889d11d2))) (q (q (w 0x1b724a1c0490f5e 0x1aa43ef46dd8d6e 0x2ae425f47df8d46 0x1c1c2fd86a5100e) (w 0x4e44744af98fbe 0x21ec3d7881b1792 0x1b5c5748115105e 0x366c47b82d711ba)) (q (w 0x36a60a880dd01e2 0x1f6c43d81111b21 0x2d6c1428c749b57 0xb5c46e8c891b5b) (w 0x36be6d088df11e6 0x36bc6d8cc371139 0x366c47b8bb111ea 0x36cc4f78db09b67)))) (q (q (q (w 0x237c6cd88f711e6 0x117c1eb4db39b42 0x18b434f80571b6b 0x23e4366867b18de) (w 0x13fc51588e91b66 0x172c47981530292 0x23b431e88ef0bde 0x237c5d888f50c7e)) (q (w 0x36de07488e51b42 0x31bc3178c3306d1 0x36e647986cd0cf6 0xd401b868f0c21) (w 0x15c6be83790bca 0x3742f786330c5e 0xb5c61b8a748d1f 0x227434786d111d2))) (q (q (w 0xda41b58c331b5e 0x23d46cd88f701d2 0x36e447c81431762 0x36be6d088df0bde) (w 0x23a416b8db314e9 0x17bc6dc88f90da2 0x18f4477863f11da 0x3a44728bb111ea)) (q (w 0x1a3a6d9cda111be 0x36bc1428db31862 0x23b431e88ef0286 0x237c5d888f50c7e) (w 0x1a3e07488e51b42 0x22746448dad13dd 0x23cc16b8c3711ba 0xda433089cc9863))))) (q (q (q (q (w 0x1b346374dad8d32 0x30c447c867b1b5a 0x54427f8a2b11d2 0x23bc4768db70d1e) (w 0x2ec447a863d0c7e 0x3a447285cb11e6 0x368446f8d9b11ee 0x1b3433d8c6e8d1f)) (q (w 0xd945ad8d9e98df 0x237c1428d3d068a 0x23d21a2c8f31b42 0x14445684d9f85ae) (w 0x237416b88f515a3 0xda41b5834916b6 0x368446f88f3068a 0x2ec46d488f49b5b))) (q (q (w 0x29d2347c1530d1e 0x1a3e0a9868f1b3a 0x23d46cecc3111d1 0x1a3c28884ff1456) (w 0x23dc2e58dad11f2 0x1a3e6d088df1b36 0x237c2888c3111e9 0x30c66cd88f71b42)) (q (w 0x3c46cd8dab11ed 0x360e6c18c31029a 0x178457dc2f315f5 0x20bc2c08c2f13be) (w 0xb5c36b8c2711ba 0x23dc3728bb111ea 0x1ebc0928c311b36 0x1a3c6c180490262)))) (q (q (q (w 0x30c66cd88f71b62 0x294627f813714a1 0x360e61884fd11d1 0x154443d82850615) (w 0xd941b482f315e6 0x36a6616832d11e6 0x303c071804706f5 0x4dc52881b3029a)) (q (w 0xcb427f8341113a 0x18a409b875a81c7 0x23bc1a082c7113a 0x1a3c38d80e30da2) (w 0x1d1a314c58109fe 0x196444e88130b32 0x8d41c0838513de 0x2bcc38083f305e6))) (q (q (w 0x17842f2853308ea 0x1b9447888e111e6 0x20dc3dc882f13be 0x1c7c22d85810dae) (w 0x20244fe8da90c52 0x360c47a86d7105a 0x239461888e909fe 0x1746d088df01d2)) (q (w 0x366c47b86e50d1e 0x184434a83688c53 0xdfc607802b1866 0xeac02683ed010a) (w 0x17bc02e862d0c5e 0xbcc587471b88ea 0x1a4c38f836b109e 0x18423adc6e50cde)))))) (q (q (q (q (q (w 0xac01687010ca2 0x1343d9808513be 0x12643ad862d0e36 0x17842f280e30a66) (w 0x13fc2f786e511ca 0x3404240e38da2 0x1c6e24c84910022 0x18423adc04b1875)) (q (w 0xac016800d0cbe 0x30ce32f86a09863 0x2143d782970026 0x169438d875b1862) (w 0x13fc3688c0101c6 0x23b46ce85ef11e6 0x23d431e863f11de 0x3a447286291762))) (q (q (w 0x23dc3478da111be 0x2d6c6c840e39b36 0x23cc1b4836b0692 0x23e21a2c3450c53) (w 0x237a071c0e31b5a 0x22721a2cda1068a 0x2fdc46e8d931afe 0x172c0718a2b05ae)) (q (w 0x366c47b834511f2 0x277c57d471b8d6e 0x29d44278a21057a 0x1adc16b871b11ba) (w 0x38c51588e70d6a 0xd1447c86e50b96 0x23a46cd88f711ea 0x35f45ff83d68e37)))) (q (q (q (w 0x23bc47685ef0406 0x80e472863d0c7e 0x1b0c3d7802d1881 0x2fdc44e8d7f0262) (w 0x80c36b882d13fa 0xb5c46e8d930092 0x38c51588e70d1e 0x23e46cd88f70b96)) (q (w 0x1c6c07488e9068a 0xb43d740e991ea 0x364c62680490266 0x23d407482d711ba) (w 0x172c07188e70d1e 0x74c3a782b481c7 0x38e5d880e281d3 0x137435482cb0c4d))) (q (q (w 0x80e4ec880909ae 0x1fb41a2c9d909b1 0x27b238dc5cf0d1f 0x1a3c2e949ed8dca) (w 0x28ae59988f68d1f 0x239257dc54b1af5 0x164c4f64c3188fe 0x1b94587884e93db)) (q (w 0x30ee2a58303138a 0x2ce26bfc6e11b3d 0x15fc4744d838d4a 0x364e03881528aff) (w 0x23a45c1849f0d1d 0x136416487209b37 0x12ea6cec9d913fa 0x20fc3e587050566))))) (q (q (q (q (w 0x127c2a186e51b3a 0xd9456287108567 0xdea562cb43063e 0xa944ea4d9f80da) (w 0x5340248c2f0f5e 0x2ba60888ae9062e 0x23da617c58d0d1d 0x1b1c6cd4da18a86)) (q (w 0x23dc2a186df0d96 0x36a60e388e7064a 0x237c6d486dd0579 0x23d4088812515d2) (w 0x237c07188eb05b2 0x1b766bf88dd15d2 0x237436e81110299 0x368434746dd9afe))) (q (q (w 0x70424f858d064a 0xa9444e88e9057a 0x1c43d781310266 0x5340a981250092) (w 0x2ba446f86dd10b6 0x237407188eb0222 0xf6236ec8e71afe 0x1eba6d0c4eb08ce)) (q (w 0x54c098813500e2 0x36ae44e8da9829a 0x1946d6c13502a1 0x45408287ae9b5f) (w 0x2dc26d4cdaf1b52 0x1b846d14db19af2 0x36de32e8a5c9b67 0x34fc6a04db98632)))) (q (q (q (w 0x350647983191b72 0x32246dcc9cd06c9 0x2d3a6dec8f31b77 0x2d6c18a82850d06) (w 0x36fe46e88f31b7a 0x70c44e8da910b5 0x16344e44da98376 0x370e44e88e91b83)) (q (w 0x371609281310266 0x5326e3c12d1391 0x35ca6e4c7af1b8a 0x1b04161860b05e6) (w 0x36fc62ecc5d03d6 0x23dc473887b0a8a 0x36cc46f88eb1a82 0x38c36e8d7f11ba))) (q (q (w 0x370a6b9c7ef13be 0x370e09281350272 0x23bc36685ef0eb5 0x1b44728dbf0c7a) (w 0x37246e1814f0dae 0x2afc3f689d91ae6 0x36cc46f8d410fe2 0x23ac6bf88dd11ce)) (q (w 0x18f4477475b81c6 0xf241e98d7391ca 0x370c36786d709da 0x2f3c3d788e9093a) (w 0x3c408a81051792 0x206c4ec8abf0eb6 0x21ec3f787ed0fe2 0x23ac6a088f711ce))))))))) (q (q (q (q (q (q (q (q (w 0x237436e8db311be 0x216a3adc0e31afe 0x1940368c319862 0x372e6e18dc982a2) (w 0x1eba6e6c1050299 0x30c26e7cdcd181e 0x4540a98d9700e2 0x372c6e78dc50f5e)) (q (w 0x36a42a2875b0bb2 0x237447386dd10f6 0x30c607188eb1afe 0x15fa62ec11518b9) (w 0x15fa6e2c1310266 0x37143d781350272 0x23dc2a28dbf18ba 0x239c3ad8b711a82))) (q (q (w 0x237c36e887b1b52 0x23ac6bf88dd1b66 0x30c43ec89df01c6 0x15fc6e48dce8aff) (w 0x36a42a2875b0bb2 0x35fc46e86dd10f6 0x15fe47380e311d6 0x1d6e17983191455)) (q (w 0x23ba515c1051511 0x2394276863d0da2 0x23a40a88d95009a 0x12ec36b849d093e) (w 0x1fbc3f8881b157e 0x373c0a680f116e2 0x542544c5451b52 0x16045c184e9009a)))) (q (q (q (w 0x23ba544cdcf1512 0x2eec0f9861b13d2 0x1b5c33786a705a6 0x2afc3ad8ca50e42) (w 0x1fc43cc89df13fa 0x2dc43fb87ef0fda 0x1ebc44e85930682 0x366c09c8133026e)) (q (w 0x15fc47c8a89024a 0x36cc46f88e70a8a 0x237436e887b1b52 0x15fe07188eb1afe) (w 0x15fe2bf86e111e9 0x237418c8db311bd 0x181c6d3461b9afe 0x1b0c3888c41048a))) (q (q (w 0x186c15e82c30d7a 0x35fc46e857f0232 0x1b766bc85d88c37 0x15fc16c8b8b11e9) (w 0x1243d749e991be 0x12b40a68bf502a6 0x7ba544c1190d86 0xafc5b286c50c0a)) (q (w 0x53402481528c0b 0x181415287af17eb 0x10fc2bd85250232 0x38c30d8ae91882) (w 0x15fc4f48a891442 0x54a302cd7f11ba 0x310430289e9805a 0x23742bf81191512))))) (q (q (q (q (w 0x36ac04246059afe 0x54c4a180490682 0xbcc36388f9029a 0x2d9463888e5057a) (w 0x46462082bf0072 0x1a3a4a1c6b50d6e 0x30c659c8a898d4a 0x1ebc0998dc511d2)) (q (w 0x54c6d481250092 0xbcc574887b029a 0xe44a188f51b4a 0x288415e82bf0a66) (w 0x181435a86b71882 0x15fc08c80e311d6 0x186c47b8d7f11ba 0x181609b814c8aff))) (q (q (w 0x23cc5ad8285152d 0x163444e82d911be 0x38c4758b8311d2 0x15fc28988f50a02) (w 0xb6446f834b06ca 0x23ac5c1858d113a 0x23d428088e901c6 0x36e230dc57f0a26)) (q (w 0x1b94690494391e6 0x2ba45f688f695d3 0x23cc4a188f9184e 0x23b424f84d90fb2) (w 0x15fc2898da29287 0xb0c0f3894295d3 0xc6438488f683cf 0x23b42fc81e705e6)))) (q (q (q (w 0x1f6440d84b913be 0x79e613849f09b2 0x7ac4a1cc4b0c19 0x206c25c837f03ce) (w 0x237c24f84d90fb2 0x524092861b15d2 0x144c47a850911ce 0x1e42bf850111d2)) (q (w 0xb0c0f58c0683cf 0x151447b887b064a 0x23ac0f385330a86 0x15fc28488e701c6) (w 0x186e1928c1883cf 0x150c2a288f710f6 0x15fc28488e70a66 0x10125f6c0e311d6))) (q (q (w 0x173c1bf8c1988ea 0x163440d87ed0972 0x370c44e87d913b2 0x1b40a4813500ae) (w 0x305442d4c71893e 0x1a3c0dd81c3113a 0xe3a690c49f11e6 0x3dc21687370f52)) (q (w 0x277c3a484bb0e12 0x70c2e987ef1036 0x4bc0a4807f10b6 0x238445e8d21024a) (w 0x23dc179849f07ba 0x2784384438f8632 0x1fc4f38730885b 0x273444e81490366)))))) (q (q (q (q (q (w 0x16045c1858d1b8a 0x27545b2887b071e 0x34c47985f3057a 0x23a463887af054a) (w 0x23ac28488e70a02 0xafc5b281ee871f 0x31c43d782a5071e 0x239c28088e917da)) (q (w 0x38c475857f0a12 0x144c47a8da503ce 0xa3406541e78afe 0x227420280ab019e) (w 0x70c0dd847510b6 0x135c2e985cf0756 0x2d6c1b2428d90f6 0x22741a581b30166))) (q (q (w 0xa342c08b830b1a 0x27643f78ae911be 0x151425d87cb1036 0x444082887b0f5e) (w 0x3c40a18147022a 0x38c47588f303ce 0x23a428488e7093e 0x3420f3c57f0a02)) (q (w 0x79c6c8428d8122 0x79e2bf851311ea 0x16341c7cd790b9d 0x22741478a968f53) (w 0x16045c1858d1a1a 0x27024f0c8e911e6 0x27024f3c3851812 0xa3c3144ae997de)))) (q (q (q (w 0x140c36788f51a1a 0x2372314c57f11e6 0xb5c4f7828516b6 0x1b1c44e88f5152e) (w 0x18a447489e10b1a 0x160407188eb11e6 0x19840f4860a8c53 0x227447989ee83d3)) (q (w 0x1b445f849e18b26 0x9a413888ed11de 0x2bcc0d9863f0c7a 0x2d6c47b8a0f0a86) (w 0x27841798319062a 0x23d409b82d711ba 0x13e4281889d11ce 0x18a447c8b830b26))) (q (q (w 0x38c47588f30b02 0x18a60f388e50afe 0x283c05784e10365 0x19fc44e885b0c5a) (w 0x6ec0e186d10bde 0x18f459c88ed11de 0x23cc28188f50c7e 0x332270c6e50a96)) (q (w 0x103c230800b013e 0x6ac29585c502f6 0xa0c50780af0366 0x3345cd889c819b) (w 0x1b942708baf10b6 0x23942bf88f311f2 0x21ec2a5862903ce 0xda2270c0e311d6))))) (q (q (q (q (w 0x171647989cd1a7a 0x127c6ce883f0eb5 0x140c28588e911ce 0x21ec2a586290afe) (w 0x1b9407188eb062e 0x33a4f0c31911ee 0x216c2e780af08ea 0x70c14287f3113a)) (q (w 0x1d6c59c88470376 0x23e427086e5028a 0xbcc314857f0b8a 0xc244798b5b062a) (w 0x21ec18c88f70a96 0x138607188eb062e 0xbcc4f08af311e9 0x21ec18c88f70a96))) (q (q (w 0x171607188eb062e 0x216a3adc6c70db5 0x23d46bd81c3178e 0x171447c89cd0eb6) (w 0x23dc43d854b09c2 0x23cc18c8315062e 0x138631480e311d6 0x17522e2c12d17b9)) (q (w 0x2274066885b08fe 0x206c092812d0fde 0x151407c8b2f17ba 0x31dc186831f10f6) (w 0x23e415988f7063a 0x23a4473849f0eb6 0xb5c47a85030a16 0x23ac47984e111ba)))) (q (q (q (w 0x79c472857f01c6 0x3e45ee40cd8c52 0x17561a5836489c3 0x216a4f0c0cd1b79) (w 0x23da42dc47f1a8e 0xd9419689c505da 0x216c2e787ed13fa 0x239407188eb11e6)) (q (w 0x23e4066862903ce 0x181c6b242ed93c2 0x1b0c38a84cd0072 0x29d416182bd0d7a) (w 0x21ea303c2ab11ce 0x181c35e854513aa 0xdaa303c5330e26 0xb0c15e8365187a))) (q (q (w 0x181c47b854314ea 0x23ac47982ab05da 0xbb606681e701c6 0x23ac159875b11f1) (w 0x140c474862901c6 0xb5c47a850b11ce 0x181e2bf82ed11ba 0x23e43718b210e41)) (q (w 0x8a411f8a5d0e22 0x27864798a9f0a66 0xd0c44e812d0e35 0x98454f853313c2) (w 0x216c1b2836b065a 0x239c24f860711ee 0x23d4281850b11d2 0x33417688dd05ae))))))) (q (q (q (q (q (q (w 0x38c47588f30c52 0x3360f388e50afe 0x23ba176c6b10db5 0x1f2c4ec89c11662) (w 0x197447683850972 0x127c38887130a66 0x142c47488e705da 0x79c472857f0a06)) (q (w 0x181e06688df1b46 0x368c281875b1705 0x15fc07188eb0c0e 0x237a303c0cd11be) (w 0x175a314c0cd1b46 0x363a38dc1c10b1a 0xec45ba485b819a 0x1b2436388ef11f2))) (q (q (w 0x21ec2a281c50db6 0x145442d88dd064a 0x15fc07188eb096e 0x33446f81e711ca) (w 0x368a303c4d10c0e 0x181c42dc8e70a16 0x181e06688df0afe 0x15fc303849f10b5)) (q (w 0x368a303c0cd11be 0x15fc30388e90a06 0x182a303c0cd11be 0x18fc62f485b8bde) (w 0x23e41d88358913b 0x1b6c36486c711de 0x140c47481e711ca 0x33446f80e311d6)))) (q (q (q (w 0x142c473860711ee 0x522066c6290afe 0x1822038c10f00e2 0xbfc59940e38bde) (w 0x15fe25484ec83cf 0x1eec3f686a50689 0x11d434e43458bae 0x1372314c6510c0f)) (q (w 0x2c7c2e947bb8762 0x29d61198cc893c3 0x2c7e26e8a410c45 0x283632e8a0d0db5) (w 0xc2a5c1c4a9098d 0xd2c1b2873104ca 0xe145584b9b9686 0x2fb61428362975f))) (q (q (w 0x1cc25f7ca2d11ed 0x12543504bf184ca 0x2f4e5e9871e9813 0x130261ecbfb0979) (w 0x12943474c5f870a 0x348629b858318e3 0x2a926a0c4950bc9 0x351e1b5836505d6)) (q (w 0x35e626380370991 0x331a6bfc07715f9 0xa946734d8f8a86 0x13346c8c2c3057a) (w 0x366e08f83171b2b 0x35e46d1c0df06d9 0x149c296850b0992 0x15140e28b749b4b))))) (q (q (q (q (w 0x36a616a88fc9b4f 0x154417f8bb51665 0x36ae28885e0976b 0xdc45bc8db3927a) (w 0x36062c58d809b7b 0x36f44ec87ed1b66 0x149c29581671102 0x6940e08db29b7b)) (q (w 0x167c26f87e10eea 0xdc46de88a3025a 0x149c295815506e6 0x369449a4db3866a) (w 0x15446634db39b66 0x23f45c488809b7b 0x253c3898a93063e 0x2c543ec881b1b1e))) (q (q (w 0x369449a8dab127a 0x1b1c4a98db3122e 0xdc45c689390db6 0x149c295852f06e6) (w 0x36ae34187309b4b 0x36ce39882710365 0xdb26d1c1171b45 0x2a4c47e4dbf822a)) (q (w 0x149c2978dc385ae 0xb5c47e4dc5929e 0x1adc68689529b93 0xe431f82bf15e6) (w 0xbcc18a89310a96 0x36542848881074a 0x368c5108d9b099a 0xdb26cac9411292)))) (q (q (q (w 0x7f40f0822902e6 0x20c577821915be 0x18fc31c8931128a 0x33441782930dae) (w 0x365449a8d8f1036 0x371420989491282 0x23f4296852b0a4e 0x37c441417385ae)) (q (w 0x3344238c5d06da 0x36566c785431572 0x372e2c681bb0d1d 0x5bc4518dcf825a) (w 0xe8449c854b06da 0x366c26684f91102 0x365449a8da31442 0x149c6e2837302e6))) (q (q (w 0x5ce16b88fd0a5a 0x3694296c2d71295 0x238455e89409b2b 0xfac1f6863f00ba) (w 0x22026cdc36f06e2 0x30fc0b3894f1b7a 0x12f450280f11146 0x1ecc3d8881b13b2)) (q (w 0x24e449a89311b36 0x11d427f85070a1e 0xdcc1b885e30bc2 0x1ec6293852b06de) (w 0x23f26e2c5071441 0x5cc49e8d950f62 0x133a0b9cda51296 0x17ea6cac11d0736)))))) (q (q (q (q (q (w 0x194432e89410c7e 0x178a6e8c37506de 0x18fc4984dd38932 0xdcc1b88a029bab) (w 0x375e16c89169407 0x5ce6d2894b02e6 0x1a1c6d2c3c30c59 0x78c1614dd98d9a)) (q (w 0x1b3433d872a9bb7 0x337e3688cde9bbb 0x377e1b9837109b5 0x331a6b1c6cd1ac5) (w 0x23826f0ca031446 0x1f44704de383c2 0x366c23f88610292 0xb9418b817a9bcb))) (q (q (w 0x379c6f182c29bcf 0x334666885fe9bc7 0x378e6d18de306d9 0x33431f81e31281) (w 0x37943dc88370dae 0x141c284893d1262 0x39407582bf029a 0x30ba6f1cda31bc6)) (q (w 0x1b442764c2f825a 0x37ae12281ec9bd3 0x2e6a6f6c31f0e2d 0x254c44088a30b02) (w 0x2c542a28a0309ae 0x143c280893d1272 0x27641b9894906e2 0x11d42f14b9b905a)))) (q (q (q (w 0x16040a4805d07da 0x145426d84d7024a 0xdbc1b983711272 0x1ee441689d90daa) (w 0x2bc26f7c931106e 0x253c4408df18526 0x13fc49e8d8f0a8a 0x12f40788b9b1bde)) (q (w 0xdbc1b989351ac2 0x2e6e470882f1036 0x228c6f7c293152d 0x24e458a8a0312a6) (w 0x2e6c28384f9127a 0x27641b9837111c2 0x20c0a74b9b905a 0x37d60b188809be7))) (q (q (w 0x36fa16fc6d105bd 0x351c1614dbf81be 0x376c4418de69a8f 0x2b6c0418dd49bef) (w 0x22040728dbd0292 0x37dc4a083171bce 0x375604181489b7b 0x24c431f8cd10dad)) (q (w 0x7841b680e51baa 0xdbc6de82c303a6 0x25046f1893506ea 0xdb2668cdbf1bee) (w 0xaf416182a503c2 0x33444a783191b7b 0x33416b88fd1b7e 0x132a668cdd702e6))))) (q (q (q (q (w 0x170c3984dbf8732 0x37444984dd58d02 0x35463268d509ba3 0x302424a84fb0cc6) (w 0x37c08e836c9813 0x37d66fa88a29bc7 0xb9416a8bbb11f9 0x2eea6fbc91702f6)) (q (w 0x27645bc4df9864a 0x140c25c89390f96 0x37ee1b7837306e2 0x37dc48b8df91b51) (w 0x37e63778d5a9bef 0x37de0b98df706d9 0x5ec192811b11c1 0x5cc6fb82a905de))) (q (q (w 0x2d1447042a986da 0xd94175826102fa 0x5cc18f894906d6 0xbac1b242ef8552) (w 0xbbc0bd82e5168b 0x1b82154c1730552 0x14440a642ef8a16 0xdac1308ac29bef)) (q (w 0x2b0e5a2894906ca 0xaf46d44b458e22 0x3ae48b80eb01be 0x37d60e081c51be9) (w 0x3ae1768b4501d5 0x144c64b827d0109 0x283c0a683690292 0xc7c18e8c7702f2)))) (q (q (q (w 0x522042c2e51292 0xdc45ba42ed80fa 0x1d6c4a94b4586e6 0x37d42a28b451bfb) (w 0x1444285893d126a 0x37c0a681631102 0x36a25a2c91701ca 0xb945a28179064a)) (q (w 0x37c0a64b45922e 0x2d1449c80e50a06 0x39406f800b010a 0x252c0b982a901d6) (w 0x10fc265408599a2 0x33e426440eb8992 0x2d1603b81528553 0xaa4076837b11c2))) (q (q (w 0x2e2a076cda30a16 0x33e6668894b0d6a 0x33e46d1c9e90995 0x378c668894b0a16) (w 0x252c04280ed06da 0x53267cc17319a2 0x378c67c850b01ca 0x33444a5817301da)) (q (w 0x2e344a540ed810a 0x174a0b9c93919a2 0x2de46fe4cf98382 0x2764668894b06e2) (w 0x253c49e8d8f0f96 0x5cc0768935010a 0x3b61968368810b 0x33440b9cbb11295)))))))) (q (q (q (q (q (q (q (w 0x15c2754085810a 0xf3c2744cd189ce 0x5dc008813d079f 0x4f6007856b0ace) (w 0x18326d4c65d0c15 0x13b258ecb1d0746 0x144449e4de380aa 0x12440084df58dc2)) (q (w 0x17842f3852b08c2 0x380609a81b29bff 0xdcc1b88b151bf9 0x218414a869e9bfb) (w 0x188c23a847f0cde 0xdd41b7837107d6 0x19bc6b8862a9c07 0x218414a80670d3e))) (q (q (w 0xdd41b8847508fe 0x18ae6fe87dd101e 0x71c3ad8ab512a5 0xa541498861122e) (w 0xb541b18916956b 0x8a447e82e505d6 0x8640fd81e303be 0x18ec4a08949042e)) (q (w 0x18ac1f6805d156a 0x1edc40787ed1c06 0x23846fe87dd13b2 0xdbc1b88b951262) (w 0x25145c68939010a 0x298a315cdf51662 0x20dc36b4ab58b16 0x1ac10b4d718f72)))) (q (q (q (w 0x37f651c89349beb 0x381625484f51955 0x14be379852f02f5 0x12a427c81131541) (w 0x381e16c894a9543 0x382627c81190299 0x102a705ca0f06c1 0x3722706c3a9090a)) (q (w 0x2502704c1391c12 0x7fc0f189450c72 0x1ac14982170432 0x1b5c16b88e111fa) (w 0x1b46e887169c1f 0x2e6c440814b063e 0x14cc2a280f1129e 0x274466384bd1b1e))) (q (q (w 0x24d4707882f1036 0x4e41b783731c12 0x18ac4a580851bae 0x245c18c8dc8998f) (w 0x1cfc4a94dd185b2 0xb5c47e8a2d1836 0x375c1b7837306e2 0x175448b473f9ba2)) (q (w 0x64c0bd45d585b2 0x2c544a985d505ca 0x358445187cb13b2 0x1cfc29985271bc2) (w 0x12dc007837306e2 0x1cfe4178e0e8bab 0x363c16c881b122e 0x252c49c85d5129e))))) (q (q (q (q (w 0x374603588e08bab 0x1ac704c1190291 0x4d416b88e111fa 0x14245d24e11926a) (w 0xa4c06788609c27 0x366c027847508fe 0x46470989311bca 0xb5c06688fd00d6)) (q (w 0x1f7416c87b7122e 0x24d470888a31406 0x21466389390baa 0x381a027c62b1296) (w 0x370c48b45d58c56 0x18ac4a585630baa 0x3c297804f127a 0x8e44a04cc7810a))) (q (q (w 0x143c4988d6d0c7e 0x35b62f185e108ea 0x4417580b51c01 0x35b4293856702f6) (w 0x27643db8a031146 0x28e43e587d10b02 0xdcc4a48371097a 0x14be007852f06de)) (q (w 0x3e447e83191a8d 0x22044a4852f01e2 0x21466389351bae 0x13c49e862b1296) (w 0xc7c56187168a5f 0x14bc2b585d5122e 0x5da297c04f127a 0x1c5a0bbc52b0b5e)))) (q (q (q (w 0x442b582e5189e 0x16bc2d5817702fa 0x13fc00789490a56 0x252409e8dfe82ef) (w 0x149c2f0413d89fe 0x24e427f8177027a 0x13c49e80850a5e 0x5de14d87bc827b)) (q (w 0x5f607881191bf9 0x49409c8ddf1271 0xd943d88de68a57 0x1abc37289530696) (w 0x228c16b82c511fa 0x2ae44ec8a031bbe 0xdbc1b984bd0f96 0x13fc49c800f06ea))) (q (q (w 0xc2a297c507126a 0x27341b2836904fa 0x254c2a88881047a 0x4d44518c371bc2) (w 0x24d429780f10292 0x252427f85071272 0x8f66e888e1001e 0x12f449a81191b91)) (q (w 0x14ac07887d91036 0x374411e815102a6 0x175448b836f06e6 0x13c49e813d129e) (w 0x13e315894b010a 0x1a82042c3171bb5 0xc64536413d8526 0x4641cc84ce847b)))))) (q (q (q (q (q (w 0xa9425880ee8a57 0x1b5a297c133020a 0x99c1b445d58c72 0x2d6c315c2810422) (w 0x252447081e314da 0x1ec632e8d1c8d5f 0x2d3a357c6af1bad 0xda418c8b5b04de)) (q (w 0x25241498a6d1912 0x1abc16c891711c2 0x280e130869c8d5f 0x16ac1e7c139079d) (w 0x2b0e2568dbe9473 0x2502627c5ef0c19 0x14c2663c63f186a 0x1cc268ec5a70dea))) (q (q (w 0x362a6b6c46108c6 0x52c0238465018e 0x1abc6e44047835a 0x1b441e38634818f) (w 0x366e2578cd08d5f 0xb7a063c0c702e5 0x28cc39141738962 0x370e04188289467)) (q (w 0x250450685331bf5 0x253c4708e030c76 0x206c3db880f1b1e 0x251458a87d90fba) (w 0x1b6c36386c912a6 0x140c2858939126a 0x24f41b983710dc2 0x363e5ca8931018e)))) (q (q (q (w 0x3746249809301a1 0x1a626f0c4850d3d 0x10026f2c6a108c6 0x379e1e084850732) (w 0x85a6fdc6850d31 0x37fe13e8dfd83f6 0xa8c0ed806b0452 0xc6415e82c31b7a)) (q (w 0x238448b88fd0232 0x252c4a482d905ae 0x4cc1b64e019b1e 0x12b43a24e038272) (w 0x1ac03b836c9c0f 0xb5c70488fc9c23 0x38560928d8f1296 0x49470a8e071c21))) (q (q (w 0x23f408c88e1009e 0x381e6c7894b05ae 0x1fb40dd858d0ba5 0x4c444089d91146) (w 0x24e43a289d51bbe 0x13c29784ad054a 0x228e08c80c7127a 0x7845ad8dff06d9)) (q (w 0x38444a482bf057a 0xd8415b82189bff 0x2b7c11489cd04fa 0x1f643de86e512a6) (w 0xdd41b989491bbe 0x139a14cc2a30532 0x13e40a94ddf87b2 0x253c6ff82991272))))) (q (q (q (q (w 0x228c70881191c02 0x245c16b88fd1c0e 0x252c470853305b2 0x35b434e42999b1e) (w 0x20c56f8db89147 0x1b5c4a48cc71262 0xb6448b831911c2 0x206c41782d711fa)) (q (w 0xdbc1b985330972 0x363c4a58299126a 0x140470181509b73 0x331c61f8931022a) (w 0xb6448b83190dae 0x2c5449c852f1c22 0x23f43e589d906e2 0x20bc470804f05ae))) (q (q (w 0xdcc29984b91036 0x24f414c893506de 0x254c6c7894b018e 0x383c1b64c3f9b72) (w 0xc6415e8bbb020a 0xb5c47e82d9122e 0x14cc25c881b105e 0xa6449a836f06e6)) (q (w 0x30fa5ddcd8f1296 0x2e3a5ddcbbb0d7a 0x125c0fe8a0f017a 0x25147078aef06c2) (w 0x106414b807d1262 0x15d404d863f0c72 0x376c22382431282 0x46c08881970586)))) (q (q (q (w 0x23f45dd8579062e 0xb6416b88e1122e 0x12e440d882f0dae 0x25242998299126a) (w 0x31c027836f06e6 0x66a121cd8f1296 0x7fc10a42998222 0x12e440d873e9777)) (q (w 0x41408a893506da 0x252c1b783730232 0x324c6de473f9b1e 0x18e449889450526) (w 0x1cfc6ed89410c7e 0x13c14c88810a96 0x363c4a580c7127a 0x384261fc94f0486))) (q (q (w 0x331e0f182191106 0x251404181fd15dd 0x250431f86391262 0x22042a5873f198e) (w 0x30fc5ad831704fa 0x252c063893d1292 0x252c6eb894f1b1e 0x1424295473f9b1e)) (q (w 0x1cfe39f88e08a57 0x21844708295198d 0x20dc3dc83eb08fe 0x46429589310dae) (w 0x24f4121836f06e2 0x14ae6c7894b018e 0x21862a18adb0971 0x31c49e836f06e6))))))) (q (q (q (q (q (q (w 0x375a4a2cd8f1296 0xafc3618a211736 0x17fc0e981190486 0xdbc1ba882f13a2) (w 0x252c36b852b1282 0x1cfc4a289351b1e 0x363c4a58dc9129e 0xdbc1b8817c8a57)) (q (w 0x245c51689530b16 0xb5c47e852b05b2 0x24f41218d8f1296 0x383c6de417d818e) (w 0x2c544ec882d02fa 0x23f4516831912a6 0xb6416b88e1122e 0x14ac121837306e2))) (q (q (w 0x363c4a580c7127a 0x14b66c7852c82fb 0x1cfe08c84f91531 0x4e46de83191bad) (w 0x14bc4708e11029e 0x14b447e852b009e 0x363c4a5817d1272 0x13c1928298928b)) (q (w 0x14b447e852b0486 0x254e31f86d69293 0x15146b0881b105e 0x1cfc49a89491102) (w 0x5f449c852d11fa 0x252c063893d0486 0xf246a640c79b1e 0x251408a836d1103)))) (q (q (q (w 0x384406389310a02 0x23f4297873f11c2 0x90c02789410a5a 0x23f2027c17d1272) (w 0xb6416b891714fa 0x19741218d8f1296 0x2e0a027c52b009e 0x12bc27540c78732)) (q (w 0x90e35f860882fb 0x18221b6c1051105 0x102a295c60d1bd6 0x41c561452d892a) (w 0x24c6036815091c3 0x24d62fd853319c5 0x1b5a49cc2af0f79 0x102a41acc6b106a))) (q (q (w 0x158c26349418106 0x252608c82be928b 0x29f60168037029d 0x54254cc1bb15f5) (w 0x2bee2878ac38106 0x123a5c1cdc3029d 0x1f8a247c40f090e 0x25d4008800d0026)) (q (w 0x1aee1a686ba92eb 0x2e6e08281150fc5 0x13a427583d3072d 0xa8c15d43978da2) (w 0x9f45344c3f83c6 0x7f4140821694d3 0xdc26283a8998f 0x3586366862c99c7))))) (q (q (q (q (w 0x363e33d86cd0c69 0x36e619d833f1501 0x21fa0f6c03903d9 0x97c10a4dbd864a) (w 0x3ec3a14dc38432 0x150c3a440fb81ea 0x12b408687449b93 0x5ee175817a9baf)) (q (w 0x9246f5c2e30451 0x83a6ffc7130e1e 0x83a013c031004e 0x35d2700c0350052) (w 0x6b26bac6cf095e 0xc0c57a417b82f6 0xc043824af58dca 0x380e28481528603))) (q (q (w 0x381e23f81bf0bad 0x2ec1e6846f09e1 0x295e2b08a5688df 0x1ac03b88830f3d) (w 0x209e24f88269c1f 0xec46368a4109b9 0x152c17f8b389c23 0x385e1d584dc9c2b)) (q (w 0x174a5f4cbe90c4d 0xec43134e198b26 0x38762858c409c37 0xdfc1c28c411191) (w 0x387e0e881cb0bfe 0x17fa504c4f51411 0x7440e58e21870a 0x41408a879e9c47)))) (q (q (q (w 0x294e52984d89c4b 0xafa42dc65d10b5 0x8f44604e278d86 0x38a646b88bd05b2) (w 0x14447144e2b8dc2 0x2e344654e2b9c56 0x233c0f18da89c5b 0x2cdc3ee880f18da)) (q (w 0x2324463858b0762 0x142c28988db11a2 0x1b8435986c70d92 0x7345c688cb0db6) (w 0x38ae45e8e2b119a 0x38be25484f51b7d 0x38c633d86cd16ed 0x389411482a30579))) (q (q (w 0x20c6498cc715be 0x38a2719c29311aa 0x78c6244e299c56 0xaf40ed8b1a9c57) (w 0x1fb258dc8d50586 0x4541614e359b3a 0x38e622083a29c6f 0x7440e7849f0f79)) (q (w 0x2e2c35b89489c77 0x1b942c5871c9293 0x38ec3ec8b369c7b 0x162c1d8850b1192) (w 0x1b2446d88d10dca 0x236436d86e10d8e 0x23345ca88c71c52 0x38fe5c688cb1762)))))) (q (q (q (q (w 0x235a4fbc54313ed 0x1e7a720ce3f05b2 0x5340a9813300ee 0x2d143cf4e4389fe) (w 0xf4c712813309c6 0x3916712814c89c7 0x383c10a81fd16b5 0x22744678ddb03c6)) (q (w 0x391427c88c90a86 0x235472188cd09c6 0x38fc46b8e2911b2 0xf1c4638e411182) (w 0x138e45e83d31c4a 0x182c306865f0745 0x17bc0f18c5d1c87 0x23247118543119e))) (q (q (w 0x27441ee8e2911b2 0x233a722c82f13be 0x387c290857b010a 0x46427c873f01d6) (w 0x39044608e291c8a 0x172c41789d1117a 0x150c62e88ce810b 0x13e43cf88c91c46)) (q (w 0x13c427381390266 0x138c71488d9010a 0x20bc4ef89d10da2 0x16b44e388da810b) (w 0x2944273889b0b02 0x294671488d909fe 0x1b4452880851199 0x1b5c41689fd09c6)))) (q (q (q (w 0x383a042ce3f11ae 0x8640ff8a519c4a 0x233c1498c5703c6 0x235c45e80850c7e) (w 0x138c72088c11c7e 0x4cc6cb879e810b 0x231c28082df0272 0x11b40084085810a)) (q (w 0x4e403684e91546 0x9ac5ad82bd1c4a 0x1b4446a862d0c66 0x1afc3618e411182) (w 0xf1c2808085095e 0xafc0ff8e2489c7 0x22f414981e30422 0x138c463889d119e))) (q (q (w 0x275446488790aa2 0x236404286c30952 0x230471f88d71c52 0x30fc11440859c82) (w 0x7f433084e396b6 0x17bc0f182110c16 0x18fc46788bd0526 0x230471f88d711aa)) (w 0x79f9c82 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019703812),(6,1053962173398220933),(8,1053962173398220935),(9,1053962173398220947),(10,702641815212294172),(18,124521868339641412000743429),(19,792726454290980997),(34,130868802688602808906743815),(35,67103352923391505353326740),(39,67),(52,7674750854955969683591),(56,86321730297989),(58,7969916788280344584325),(66,127008022896675),(75,8117414164280441471109),(83,26125523834744210752942738446213621525698821931025),(84,556749474090244277097970156648469169831942),(91,8191286718315256602778),(99,8449599696438682099913),(102,168),(108,10404368998033204142103),(109,130869245464505973024653331),(113,129757876101316),(116,15975623494759893843988),(117,972894631594926228),(118,12953452607),(125,123615801299355078483943430),(132,968373436358566035),(141,846776247090651269),(158,129756332302505),(174,9261373529272213880982),(176,1270082716897075218),(181,9224371956933029240979),(185,8523368657784314970259),(187,1878068121400131637),(189,549711270947250233615007760526),(190,9076798003793396162710),(195,16783410208714565355257269412828520470),(206,8117414171977157157004),(236,1315079681447600132),(243,14020097521897586565149),(244,125909249466541),(246,887308094182588581),(252,1324114368627269638),(257,15237479035876493942854),(261,7121298999746523095177),(271,14352044302795457003554),(274,1071976571437711533),(278,14020088501504192159789),(284,139105000005852),(286,139101174407337),(289,129757741736132),(296,13208337187768912715823),(297,86441664311034065799340054),(298,107598235323386772811522116),(326,7674638263315883761800),(332,990895284262510746),(340,623989487689483388551901184148),(345,38388006895683750425436213),(367,8523368657784919367830),(368,126035017979635242799349786),(374,92918800089233),(375,2040021),(381,810733703222796349),(384,14020088513049064284205),(387,117268165960611931365933084),(389,1053948428361777309),(403,1139539361270186141),(414,14093884496543291498527),(418,2576106208444350362350948876279830),(424,77078356160941473930887326),(425,76774980764684476273049742),(428,38388006895679902000398401),(438,125906229469331),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(449,107599010100150317097787465),(455,4464580493531580956752),(456,11953940565911115702276),(459,8523395679932774531204),(465,954875284611965060),(466,1026932878649892996),(467,1026937276696404133),(468,1026937276964839556),(477,12027664488512367419398),(478,12027736546106405347334),(479,12027736550504854511622),(487,999917878962151559),(490,1035945575865450695),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(518,15053020595190753755202),(520,112709740839044),(523,113809252466820),(526,120406322233476),(528,1837524729771876418),(534,37782916796576829731733536),(538,126035128835749417312296977),(567,4990044755783971990484111563284614),(573,9371972920119111884869),(576,262470492148165809933201719312),(581,1139534415280054473),(583,9408974513356131803343),(602,981902380739747986),(624,28413151353713248545513494),(625,70730609925535811258122409),(628,999917878962077846),(631,1013428127551529110),(635,16711868629),(638,16711950551),(646,16711950537),(654,1720444885033402462),(655,126941712488478997090025498),(661,8449626707038980866180),(662,1013428676904648840),(663,118209647952019),(700,1135030266232471708),(703,9076770979996407218326),(707,12986944727088862855199),(712,12986944721041146249247),(738,3468402264857574105108),(746,206716307038309),(758,1819510331262394434),(760,15436906723),(770,118761685508244),(771,130857722839121),(775,940903649198873063455611125820),(781,1139531664151781524),(788,130853695758417),(789,106114617516196),(806,972891882211819653),(812,1639370194458083372),(813,1639378441399271468),(819,9335043413626075128008),(822,1135037413527748780),(827,1648378493358686254),(828,1648386740299874350),(839,29319919527919614859411478),(853,257522661221316976362240917526),(855,1071983719337238694),(861,77078245219249011094184093),(876,9298230998519091167436),(878,4464580493531446640672),(892,9076816018191502762162),(893,1144052860663316666),(909,12986944724889504325663),(920,140203706269886),(921,1035914782559625239),(923,14351864145614343290884),(924,841875394796636959252603879444),(925,128450951049373550557331463),(926,14647012050793696116740),(927,120960709206197),(928,14942159955973048942596),(929,15089733908562725355524),(930,7748447747163028619411),(931,14352044320389790793794),(932,15385147558010427047996),(933,11400650838089163833364),(934,38386973855493776128655380),(935,3547445),(936,31133234447846165530722324),(937,14499618272979467206722),(938,14942340130748496445506),(940,9924825742699498405954),(941,2089209),(942,3547409),(943,126035018123768025208995866),(945,3252501),(946,3350805),(947,10441334576763365851202),(948,3350811),(949,16783369638942690720659733891573227525),(950,3514653),(951,3547421),(952,3383583),(953,13208364209916567396390),(954,3547423),(957,3219749),(958,3252517),(960,3350821),(962,129661795582611912733114394),(963,14610298719827390726178),(964,14905446625006743552034),(965,15089914065743839068194),(968,71939794139192806723879056),(970,1711498158918287452),(971,12581242475300793319484),(972,3547447),(973,1787985133870800962),(974,1026932878649893005),(975,1040431026771927075),(977,240188780329896536974230421536),(978,3547457),(979,3252549),(980,36573843403009611350540319),(981,3252551),(983,92368775725188),(984,139103590383803),(986,3449161),(987,3481929),(988,3514697),(989,12618036868861838041110),(990,1878068121400131634),(991,14610298737421724516418),(992,13134550210373355077668),(993,1896082519909613618),(994,1026900988382969956),(995,900800198816596040),(996,1040453574143418569),(998,9408830389920510238877),(999,3449173),(1001,15973843025),(1003,37783396443444095414935572),(1005,37783396443445195127889940),(1007,309517654471344368206515503124),(1009,954843394345042004),(1010,864771401797632064),(1011,1134987379439861884),(1013,1143994578694602878),(1017,3514721),(1018,963850593599782998),(1020,1035908187637710950),(1021,1008886589873487968),(1022,810728206269186100),(1024,126034501659974905484714052),(1025,3449189),(1026,3481957),(1028,3383655),(1030,3449191),(1031,3481959),(1037,3416405),(1039,1837529677708247086),(1040,657604719426961424),(1041,1860053722890649650),(1042,4464575988282216226838),(1043,31133566489239492302766102),(1044,8412530547011919970441),(1045,1117012568181407864),(1048,4612231011163079073852),(1049,5111734264969606860231311350857884),(1050,4464580496830585421862),(1053,76170776109298042581254292),(1054,130857253478605),(1056,29319587432472643843104788),(1057,9408893443614701092999),(1061,15237582613719651172374),(1062,571997214337965579348380541060),(1069,139103724937380),(1072,37783396443450692686463044),(1073,77078319289954831235776660),(1088,564565947841447420655591022724),(1089,1031423831812767891),(1102,54708505568571483967103049),(1105,9408911464059450671280),(1106,711649014467035166),(1122,8486403092793753395252),(1136,1031443076219478163),(1137,140203572125872),(1151,8052963392049551181626759792738308),(1159,8302039248048467902494),(1164,9371972920119112179817),(1176,118760745910407),(1177,8412616104406569263134),(1178,881489781753121847771413585988),(1179,8412670170691841892436),(1180,126035018141776923609833493),(1181,1013431976714764495),(1183,959382732328190084),(1184,972891882211803305),(1185,1031432078955413652),(1186,9335065929974743187652),(1187,8412616116501197168692),(1188,136903493329060),(1190,1116972980930379896),(1192,9298185943824139755625),(1193,206716307021897),(1194,9408879935012627415209),(1210,981901280825409620),(1230,6863004042621361627236),(1244,1144034165945630846),(1248,12618036868861838114889),(1249,12618036870511105556559),(1250,1720444885033271358),(1251,1720444885033271327),(1252,1540282755446382614),(1253,114860497212369227316109380),(1254,1148546560793501868),(1255,1720444882952806462),(1256,3416421),(1257,108313439240333),(1258,106115020243101),(1259,9408812373322977894598),(1260,3383639),(1261,12654934849062871531528),(1262,1720444885033295903),(1263,3416445),(1264,38387896215219308503482400),(1265,37783433354953239219109968),(1266,37783433354953239219109920),(1267,255046176938135870873455444041),(1268,118760477458565),(1269,140203706269907),(1270,4686035998005518393373),(1271,128655814000799),(1272,1540282755446104086),(1273,9335115471769868869780),(1274,140204713017564),(1275,12544348973408069525524),(1276,9408839395470833500310),(1277,1148536666665402527),(1278,3383679),(1279,3137917),(1280,38388006873161902319960095),(1281,1071986467646464175),(1282,1540278907021344799),(1283,7969952822025367224453),(1284,968391031363379333),(1285,1067452076055625780),(1286,139104932896988),(1287,1053948428495978655),(1288,13208364209916567396422),(1289,136903760969800),(1290,119305065365576),(1291,136903761068104),(1292,119305065463880),(1293,977380080823631924),(1294,25703686248),(1295,140204712886460),(1296,990910679573217461),(1297,2810197),(1298,1866130252360779871084523250941964),(1299,3121473),(1300,13540387581146570522690),(1301,12617949331),(1302,1148557007965921461),(1303,1544788004810915872),(1304,3137889),(1305,38387453493361538668937248),(1306,1544781406935744532),(1307,28412966877263664068984852),(1308,1013428677844263047),(1309,9408893446913168605343),(1310,119303454752840),(1311,119303454769224),(1312,2941271),(1313,2892117),(1314,139103590695108),(1315,977386677893398592),(1316,12654903335411828523040),(1317,29319845709414273399390228),(1318,29319919527919614859722784),(1319,9076838540038265970854),(1320,8449424030209456259107),(1321,115465033918161135642271766),(1322,860283745827127432),(1323,8302007727800893153481),(1324,977386678698704960),(1325,1720444885033402430),(1326,140204713017532),(1327,8191327264457543114887),(1328,1720444884831944769),(1329,1720444885033271361),(1330,81919253839900),(1331,135802303979668),(1332,1053948428160475305),(1333,977380083239551028),(1334,12953551017),(1335,123709823844553),(1336,977366887489404956),(1337,136905774579798),(1338,37480722203628425615786021),(1339,900801844728102964),(1340,1116974629257904180),(1341,139103590645948),(1342,118760477474949),(1343,1143996227424780340),(1344,2150158270771006118241827568320546),(1345,140203773083820),(1346,1148557009240989885),(1347,139100369068205),(1348,37178048044889095121666070),(1349,117110606307475),(1350,106115624304809),(1351,968384434159108228),(1352,846776247359185044),(1353,1139548159443738805),(1354,7822230220958086635652),(1355,140200685994143),(1356,37783396443450693290024989),(1357,896309245586243719),(1358,1139548159443640477),(1359,9335106464568734785710),(1360,139102651064477),(1362,1053947328648847525),(1363,139102986543292),(1364,139101979771037),(1365,119310501478486),(1366,119305065381960),(1367,2924885),(1368,257522057164249056065618214932),(1369,7969952819276588228755),(1370,14093884498192760496193),(1371,139104798285981),(1372,3514709),(1373,106114214822024),(1374,1031430429688012936),(1375,3449209),(1376,4464580490782332067860),(1377,118760746066070),(1378,9335178529859689504925),(1379,8302007728899599098006),(1380,2941285),(1381,1720444883154198590),(1382,9335052421375286984858),(1383,9335065933273479381197),(1384,17114800353),(1385,1040428282288341127),(1386,1139548159779184797),(1387,130855844028613),(1388,8634089655173444591813),(1389,22885113960),(1390,115457101719126400442097726),(1391,869294245496037512),(1392,12953567401),(1393,139102180974761),(1394,115465033918152339079282710),(1395,38386973832971928157290518),(1396,7261949420530040974526888299511846),(1397,703187724824897537175839735820),(1398,130853696282789),(1399,106114214838408),(1400,139101174366365),(1401,4686036011203080978492),(1402,14020097521897922011165),(1403,9076816019291618558130),(1404,63140865368410444705342629295335899156),(1405,123708548391062),(1406,118757793005701),(1407,274854729019115366590001463342),(1408,3449175),(1409,38388006850641155605127190),(1410,257520848017045989605989679112),(1411,1148557009711120606),(1412,2150145892881844370974053398265860),(1413,1067449880321269896),(1414,1139539361270243502),(1415,1878069772278267964),(1416,1589839396126556220),(1417,37783433305410893599178784),(1418,12618144956902162448454),(1419,12581147876616525348872),(1420,1139531116677685405),(1421,6936791018916199694371),(1422,76473007717341131716198532),(1423,272378244514564324466885181462),(1424,1724931989905834064),(1425,4686035998008136040479),(1426,3514711),(1427,103366241001619),(1428,1720513059183648862),(1429,1711437685778645084),(1430,9335160511064878760114),(1431,12544222866021097578525),(1432,2040039),(1433,1711437685778513980),(1434,8412616123095850721344),(1435,1540282755446382662),(1436,37783433305411993916112928),(1437,15973613741),(1438,1544788004811014176),(1439,140204578291884),(1440,15973351533),(1441,1053948427489239197),(1442,118758598410373),(1443,12544240884268099321929),(1444,3121493),(1445,567044848352607465658708041748),(1446,114860497212360430753120276),(1447,9298230998519090905260),(1448,8412616116498780954676),(1449,14020088513049064480837),(1450,8634116660276118233255),(1451,37783433282889047305846804),(1452,37783433354950489835978772),(1453,1053948428361834670),(1454,1053946228801650845),(1455,7084401004151520624668),(1456,1711436584052219964),(1457,13171443683126738976776),(1458,99517749108884),(1459,257517220870620737397615394824),(1460,8117414155483744444549),(1461,1139536614974136484),(1462,12544222866021097775172),(1463,12654736679682808512532),(1464,12986944728738130296861),(1465,9408947493956786569375),(1466,38386973855493775927328800),(1467,1148557009711120574),(1468,12618144956902162473030),(1469,1031448573777313925),(1470,8117414156583860076691),(1471,29319919505397767626555414),(1472,29319661219450038192955414),(1473,68916741616796748334940308),(1474,63475173286816934754680979),(1475,9408947493956987871391),(1476,38386973832974677473402909),(1477,16712122581),(1478,2040023),(1479,114360551874702),(1480,8117553784115361456276),(1481,16712122569),(1482,2040009),(1483,12101681162682389569606),(1484,1531305793096949842),(1485,954862636805177428),(1486,2576140873485644109582156943425570),(1487,12986944728738600427593),(1488,9932300297),(1489,113260906021007),(1490,118760746066068),(1491,16711999689),(1492,1873545279245434902),(1493,76169411045732989051043988),(1494,309521885637935054160797081617),(1495,257522057164249056065953759252),(1496,2040033),(1497,16712122593),(1498,38388006841633956551991325),(1499,309517654545131344502293340220),(1500,972895731307806868),(1501,1040424433662099591),(1502,14093884496542821785631),(1503,4612235505416387600413),(1504,38386604875566957466009631),(1505,15973589168),(1506,7748766872050519959116362566647870),(1507,1053948428428943505),(1508,12544348967910376710164),(1509,1148546560793477265),(1510,7674638264415529607304),(1511,12544348966810663755796),(1512,17613853160286055090968586459025743899),(1513,1616862093402554430),(1514,3121509),(1515,9076811514592278274246),(1516,9408893426020367376532),(1517,9372062948129113825311),(1518,3468402264857574031380),(1519,869298644079460476),(1520,9408965512753745215647),(1521,841868142865338988141386137620),(1522,37783433251362199170162708),(1523,38388006841633956014825492),(1524,257522661627167870579594543126),(1525,1026924081684324520),(1526,106115624304815),(1527,9408830375624912994428),(1528,1148539963522293935),(1529,118758464209031),(1530,14496727175),(1531,1720444885033213983),(1532,12953567407),(1533,12581165904211053658180),(1534,881489779466072385641662685252),(1535,123709958062287),(1536,123709555400911),(1537,1013430327178879133),(1538,118760745967749),(1539,68916889132202542184505492),(1540,626466576952123676612821041328),(1541,9372081014208897974367),(1542,2535603290470878943056945564057636),(1543,14496743557),(1544,103366241058973),(1545,106115624198311),(1546,1053948427824783505),(1547,1053948428294545553),(1548,905332389907071057),(1549,102768029566521018336034884),(1550,886468435123296013548869959702),(1551,23019331688),(1552,13134824931601100324932),(1553,38388007003775638906044445),(1554,4464580491881843671062),(1555,4464580491881843695638),(1556,7932901679850289528979),(1557,1724930340168572950),(1558,4686036011203080994878),(1559,3579082729299630096415),(1560,309514329740872988338164072470),(1561,125908041703600),(1562,139105000005820),(1563,572025877991956511),(1564,841874186793267153695102640210),(1565,38388006895683748747452445),(1566,267426484283635822124312592404),(1567,1031427681311695017),(1568,972894631594852533),(1569,38387859353252509715259414),(1570,5030532793992903449345937555767316),(1571,124807187701924),(1572,1062975418758766756),(1573,124806717800596),(1574,118211795779765),(1575,127008962543780),(1576,130856984846512),(1577,1067447680156934276),(1578,8302021240249378193558),(1580,7674638255618496987271),(1581,38388006873161902521286687),(1583,12544240884268099248148),(1584,117658348609669),(1585,38388006850642804872568861),(1586,8486367012868504215616),(1587,314474552120375782775898505247),(1588,8117414159882394960005),(1589,13208337187768912887846),(1590,13208332683068834390054),(1591,1148546563343655089),(1592,29319919527921814218211350),(1593,1013428676904665224),(1594,1053948427489345695),(1595,1139539361538744494),(1596,12544348966810663952413),(1597,1135011022027219100),(1598,1108016365720871110),(1599,7969952822021810364549),(1600,14093884498192089227295),(1601,1148553159809417388),(1602,5172623587369781914494649096257638),(1603,1134993975838171159),(1604,12953493677),(1605,77078097852481245260644511),(1606,9298185943824139460677),(1607,7896021713497137275014),(1608,1032498818955718821412696924228),(1609,1040442026653720711),(1610,1148557009710989502),(1611,1053948428160475281),(1612,38388006895683750760792096),(1613,4685909893919564873760),(1614,1531277205727518788),(1615,12987079838376621506589),(1616,1148557008100319422),(1617,77078171589914098054824056),(1618,1720444884026662943),(1619,1139548160584687804),(1620,9408812373322977894601),(1621,9335025395928628043977),(1622,8117540287063797440645),(1623,9150589481488032718968),(1624,981897982156210240),(1625,7674638254518985359493),(1626,12987070831177568526368),(1627,1603406818918072355),(1628,115758115495227372037423126),(1629,208915598762076),(1630,990910129817329812),(1631,7969961827575153287318),(1632,1711436584052031547),(1633,1711436584052023325),(1634,1720444884831576111),(1635,127005338443912),(1636,37480722203628425615786028),(1637,1139542110049312935),(1638,126035128849273411609469005),(1639,13208337187768912502791),(1640,9076798002144061571207),(1641,108202698242201286787850313),(1642,886471457437845056170932953120),(1643,869298644079050780),(1644,140203236393136),(1645,13134568226422474448964),(1646,210015244607582),(1647,1071983720075550921),(1648,1148544913740849353),(1649,1026942224767164565),(1650,99135754568059523376398344),(1651,108312969494662),(1652,9335165015761937146024),(1653,9408965512754148131006),(1654,38388007003775639711367199),(1655,8117535783463230546077),(1656,126034354072506568654069837),(1657,1783486482179801134),(1658,1603340298196131908),(1659,1720444884026376251),(1660,12986944728738600329247),(1661,140204712624301),(1662,140204712566957),(1663,70730204196258027646017668),(1664,9408947485158948700319),(1665,981902380337037398),(1666,9408947493957323702462),(1667,206716307038281),(1668,631424381406321878081274437752),(1669,9335169515514481582200),(1670,9408947491757964665004),(1671,1819515279198765102),(1672,122106193731488467881656354),(1673,12987449133546267705376),(1674,8523368657784785150088),(1675,1117012568382709880),(1676,68916741670855888258367620),(1677,68916741670855888258637971),(1678,9408852908469007302810),(1679,7708157486397782161131526119137362),(1680,4612122917624860639254),(1681,631425893670486614131978182815),(1682,9372080983420290474079),(1683,9335178529859219923118),(1684,12101951378659562012680),(1685,38388006895683750760775712),(1686,38388006895682649101434911),(1687,70730204155725630730969234),(1688,70730573144651400432124101),(1689,4746648413806832134428326526255252),(1690,9408947493957592137926),(1691,9408947485157740609695),(1692,122408425186410819356295234),(1693,12987070831177568092189),(1694,128655813984433),(1695,9408979016953410085045),(1696,123709958062281),(1697,1032496701269499159556171407428),(1698,7822288781492372094992),(1699,8633945524590393647252),(1700,7859209291241918349444),(1701,7969930301278451204229),(1702,68916741666347340694356100),(1703,1589821251701473300),(1704,68916741666351189388239046),(1705,1589821251701587988),(1706,29319919527918515347783700),(1707,140204712829133),(1708,936844940431990924),(1709,1148555360443162783),(1710,8634035592734449189021),(1711,7221260807318735326679160785829892),(1712,1148548762367180998),(1713,631420755293017883389604470943),(1714,1067478469435760772),(1715,1607835650211070020),(1716,13208337187768711651407),(1717,1765480330611507246),(1718,140201759989950),(1719,1148547662855405744),(1720,22079807592),(1721,1035937876733272169),(1722,1148538315999994054),(1723,1315111018065862660),(1724,990910679573217413),(1725,4464580493531580956704),(1726,122608969900183),(1727,118758598484101),(1728,106390158035979087915786269),(1729,37782510954696409440813088),(1730,103366241173661),(1731,1013431976446255305),(1732,1013428677307343007),(1733,67102983763327300746215558),(1734,68010157743384189075587206),(1735,140203236311206),(1736,887312492832915590),(1737,118757189099653),(1738,8117540287063193264261),(1739,118760746164357),(1740,9335065929974743072916),(1741,9076798003793396162695),(1742,15237582629113283928146),(1743,950370032092782724),(1744,4990042280206309504225034221305990),(1745,972894631594459269),(1746,9076870067985174880457),(1747,314466089639728564460327542813),(1748,139103590695076),(1749,140202632265903),(1750,118757927223431),(1751,118757927297159),(1752,36573843403010710727557149),(1753,9408839381174497566870),(1754,963885232645791878),(1755,140204712960188),(1756,2576128490155799620174094440693794),(1757,1148546560793477301),(1758,9334917296341484306460),(1759,8449581680390569533588),(1760,12618009843415648559126),(1761,96218610172040),(1762,1013430876733325493),(1763,1540282755446382623),(1764,15385147560759206117436),(1765,29319845718422569682706454),(1766,118759403733139),(1767,3579082729299630088221),(1768,923334691171475592),(1769,123709958094993),(1770,140201625632927),(1771,959366236768223379),(1772,1148544913740783817),(1773,1031427680908943508),(1774,140204511650014),(1775,4990042282019735149658621567631494),(1776,130855776886960),(1777,74356907868128918665224327),(1778,15839387824),(1779,8449581681490282537161),(1780,8523368657784919343254),(1781,1053947328850149548),(1782,1139540462862344349),(1783,140200685936799),(1784,139101174309021),(1785,972888031773245588),(1786,96768366002311),(1787,136904298381460),(1788,1148557009710604447),(1789,129756265054383),(1790,792729753027149959),(1791,9335178529861501706414),(1792,792726454291046533),(1793,117111478452360),(1794,1139528917520589001),(1795,12986944728737324982289),(1796,117110136291464),(1797,8633945524590058242207),(1798,564565947730744439868826386564),(1800,31133566520765789206003734),(1801,117111478624404),(1802,37783433305411992103944221),(1803,1540340480276619286),(1804,12987079838376688615455),(1805,108202698242201286250930214),(1806,1121513419298078901),(1808,107598235323386772274618404),(1811,116010624778388),(1812,16980025379),(1813,1062975418758766761),(1814,16710811683),(1815,1031442526463664276),(1816,140204712976574),(1817,69822882543160560402636835),(1818,13023973340268137734226),(1819,103366241058949),(1820,1067469673342738564),(1821,1878068120661958691),(1822,14093884498193632993367),(1823,16711589923),(1824,12147236899),(1825,8449626715836416032900)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721147,get4 s2721147 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721147 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x198410881fd09c5 0x390446088d50526 0x138e2f781e30c16 0x384a551c47f0bb1) (w 0x331c5ad4c578232 0x230446a80831c66 0x2f2443c4c5d9c82 0x3c408c81111192)) (q (w 0x2c6a707ce2911b2 0x390446088d516b6 0x19fc34c4b1b917a 0x1e7c65b86511636) (w 0x138c72088c10526 0x206c4e88e0f117a 0x232c3cf86d7105e 0x21671f88d7010a))) (q (q (w 0x231a271c67b169d 0x21645e808518ba 0x29423cfc309187d 0x1e7c534821900d6) (w 0x390446088d503c6 0x27345fc48bd917a 0x29466dd8c8916b6 0x234445e85d5119d)) (q (w 0x175671f88d7010a 0x1d4c37384a10f79 0x23241c283bb0f5a 0x140e784d1189a) (w 0x32dc32988d31186 0x20bc4e885ff06fe 0x115c71488d90396 0x20b440486270c4a)))) (q (q (q (w 0x233c31c81d10baa 0x235c04288d1117a 0x19e2002c1cd1c7e 0x87437286e71452) (w 0x32dc32988d31186 0x38a446c882f13a2 0x2024313862508ae 0x18e40e885d5105a)) (q (w 0x21446888bd119e 0x8760e68e3f11ae 0x127446485091881 0x231c10e87bd1c76) (w 0xdfc00288cb0762 0x274440485ff0c4e 0x18e42ea882f105a 0x21446888bd119e))) (q (q (w 0x73c0e68e3f11ae 0x235a002c1d10396 0xb5c45f408585ae 0x1a046f041cb800a) (w 0xeee0e588d6843b 0x23240e582ef11ad 0x1416a88be8397 0x1c1417989ee8bab)) (q (w 0x208c460889b107e 0x236c37282d5186e 0x73c2a186db0d8e 0x1445f81d111aa) (w 0x23320e5c1cb093e 0x22fc04281cb1762 0x143c53741cb800a 0x1eb6287852c83a3))))) (q (q (q (q (w 0x145245ec50f1749 0x230e0a681490106 0x2e2444d8ac510f1 0x233446383b11782) (w 0x236c46885110a26 0x1b8435886c70d92 0x23540e781cd0db6 0xeec24f8005117e)) (q (w 0x23020e5c1cb11b2 0x23220e5c1cb0baa 0x31da0e5c1cb05de 0x11842f341cd8d06) (w 0x175637587bc839f 0x1445f81cb0109 0x4cc0b940059c5a 0x5ce3f98b70810b))) (q (q (w 0x1a820e5c0390745 0x30d243cc6630922 0x12642f2489b863e 0x230618f8aa8917f) (w 0xeea463c1170551 0xdd42f64005800a 0x17b61ba879a8777 0x338a210c3750841)) (q (w 0x4645cd479b887e 0x31e27a80c69193 0x212465c50911c1 0x18e463540858a02) (w 0xa6618b8298919b 0x199a467c4f51bcd 0x1bbc43146678ab6 0x123e20d848e90c7)))) (q (q (q (w 0x3422426c0091099 0x162c15948d189ea 0x11be368846e8567 0x33aa3b5c0f70ed5) (w 0x162c1a248d38d9a 0x18c43598634868b 0x18d62568d1a8c63 0x3332426c06f1099)) (q (w 0x109c67848d58a9a 0x23663678d2291af 0x236e20380371a99 0x238629a85410819) (w 0x186a514c0131a5d 0x12f208fc571023e 0x2e742f6461b9272 0x8d412d82dd0f0e))) (q (q (w 0x32ec38089c50e3a 0x277c3de875f10a6 0x35c4e487d9164a 0x127c02782a10252) (w 0xb743c345ed800a 0x271438e823504b6 0x277c4298cbb0e02 0x4bc26d87d9164a)) (q (w 0x1d843b187370766 0x34423b1c005009e 0x1c044e2823505ba 0x2c944ef88531976) (w 0x1e1a537c0050fb2 0x20fc66e8701046a 0xcfc3de8823109e 0x1e1e00282cd05ba)))))) (q (q (q (q (q (w 0x103407e81850f09 0x277c3de8cbb055a 0x1e1c390884f10a6 0x135c1d683b10842) (w 0x1cf43a0874314de 0x143b1804f025e 0x87c4098658830b 0x271411a82dd067e)) (q (w 0x277c4298cbb0e02 0x6144e487d9164a 0xe1c1c2849f0bda 0x208a0c2c0050702) (w 0x4a416687430842 0x13644e283b30762 0x13c4ec89fd09ae 0x61425d45ed800a))) (q (q (w 0x17b441f87cb0e0a 0x61624f8385070e 0xcfc11a878b103d 0x1c141d683b105ba) (w 0x271438e8cdd0e02 0x27644fe884709ae 0x61425c87cb1572 0x12e20c2c005093e)) (q (w 0x127c1c285ed962e 0x1bc42af8a9c8cb3 0x1b6c0888a668ec7 0x17c43624785864a) (w 0x29be22087168f0f 0x182c0e5c43f0395 0x2aa632e8a0d0c12 0x1f6440d8b471246)))) (q (q (q (w 0xec42a2849f162a 0x24bc490891d1236 0x14442858513124a 0x247c35986c90d8e) (w 0x21fc5c686db0dc2 0x1ac1bd4ac58f0a 0x20a6361802b1052 0x17ac311c3b10c45)) (q (w 0x19941918716962f 0x4e409987ea9637 0x3c00481229737 0x1d4c3f485a2974b) (w 0x1fa61d884da8b47 0x13225fcc1211a91 0xfde5fc84cd07ee 0x317636784af09e1))) (q (q (w 0x206c2a68b530971 0x1d8407e4b5393be 0x364a39bc0050e6e 0x4cc6e64c6b822a) (w 0x32ee2838152996f 0x25a4453854b1a59 0x1b72666c967110a 0x338e2a5847f0386)) (q (w 0x83a675c35f0431 0x192c5ad8a6904d6 0xb0c6758ae099e3 0x33ae08c807703c2) (w 0x10741bb857b0999 0xa4c1074d098822 0x1b0c1528d0900aa 0x344618b8319057e))))) (q (q (q (q (w 0x149468dc3a50999 0x193c52886fb0826 0x2622327c3090632 0x22ea37dc5930b1a) (w 0x348e37d88ab0b16 0x154697c2931be9 0x26740fe89989a93 0x33324cec63f0c7a)) (q (w 0x2214666ca510376 0x24cc10b899d12c6 0xc5c184831905e6 0x221466688a6933b) (w 0xc5c18c82f312c6 0x16344c18a50999b 0x331c44746fb8df6 0x224c4448b5b104a))) (q (q (w 0x1bee37d8a99062e 0x152c5288af31175 0xbcc37d8877116a 0x1b4c3c346fb862e) (w 0x26d45ef8a51198e 0x267437d46d38632 0x34b44de46fb999a 0x225452881bb0a96)) (q (w 0x1b4c37d88b71362 0x342409882930c9e 0xc6417984f91a92 0x344415b8125062e) (w 0x33ac284850b028a 0x35241bd42b78232 0xade67582b7095a 0x260c4d38d231049)))) (q (q (q (w 0x29a439689631362 0x15c107863706be 0x33c4684813500aa 0x312c35b86bd0d86) (w 0xadc1b681e3057e 0x33ac08c8125028a 0xc6428584f90a12 0x52215bc3170612)) (q (w 0x1b0c327cd0900d6 0x4641b681e3057e 0xadc18b831919d6 0x1b0c152864e8da7) (w 0xc646758119057e 0x20a40a4464f862e 0xe942bd84cd095a 0x142408c8415083e))) (q (q (w 0x16a37dc3170632 0x149c68d478787aa 0x12b46eb81790826 0x22d615b8e089127) (w 0x20a608c88291a11 0x1ac4148c751125 0x193c37d8a69116a 0xc2418b82b70da6)) (q (w 0x33ac08c83150632 0x2b9215bca6d0a12 0x193e096859f0682 0xaf41518a6906d5) (w 0x1b4e15b89910232 0x1bee2cf83411859 0x224a45ac1fb041d 0x51403587fb06da))))))) (q (q (q (q (q (q (w 0x262a449c5090232 0xdb431e83b1106a 0x7ec0fe87fb131a 0x33ac449821703e6) (w 0x13e44be850912b6 0xc245348b5b062e 0xadc4c986d31322 0xc5463a48358a16)) (q (w 0x1b4c41a830914d2 0x1fea15bc2b71322 0x20a2369c1350262 0xc6467582171bea) (w 0x54a414c1e3062e 0x20c31a4835841a 0x20d40f182171052 0x8a2414c119056e))) (q (q (w 0x107c0358a69116a 0x1b0c15282a91a12 0xc5418c8309062e 0x33ac08c82c3057e) (w 0x8240a9441f856e 0x20d620f82b70232 0xa942658d2f06ed 0x33ac08c82bd0d86)) (q (w 0x20d44148835056e 0x70c43b42b7883e 0x6fc42b441f90b2 0x178220fc41f0376) (w 0x4bc39b41cf839e 0x15a42f148298252 0x13cc4a248358922 0x2de1a780b69127)))) (q (q (q (w 0x66c13682471bd5 0x258e0d781ad0332 0x260e08688830c69 0x267602a805909d1) (w 0x126024804d09d1 0x269e36883c717ad 0x174a4dac6bf0999 0x2f4254cc5d7084e)) (q (w 0x145ce4ae5800a 0x1e0028006973b 0x1d0a584c0051611 0x1439e4743800a) (w 0x1d0600287408e7b 0x29a3c4c0050f11 0x143c540a7800a 0x87e002821e8f17))) (q (q (w 0x2a0247fc00511fd 0x146dc4a81800a 0x1600280fa97a3 0x261207dc5210b8d) (w 0x25aa5ebc50b09f2 0x43c4a64ccd8a06 0x35c0d24ceb8206 0x1cf440c40d781aa)) (q (w 0x120413c8a8099e3 0x34462eb8a991a13 0x333636a8bd71999 0x86268dc11706f1) (w 0x1f410c4d498106 0x259c23f88729b27 0x12f4002840c9b73 0x37363a0877e9b77))))) (q (q (q (q (w 0x37862c185351aa9 0x26b25d7c5eb175d 0x1a5a6f3c6c70d92 0x10326f5c663091a) (w 0x10c2268e098e86 0x173c011838b01aa 0x12ec25c84d71392 0x214c40d8b010fe6)) (q (w 0x162c24f884f10a2 0x11dc1d683ea889b 0x34ee0e28d3a9c1f 0x1f7a70fc30b06d5) (w 0x1d3c41182b50bee 0x12fe25f87d50f96 0x1a826bdc1bb1af5 0x29ba711c4950cba))) (q (q (w 0x1bc42bb4a6f887e 0x2dda712c7110e2e 0xac10841cd839a 0x1af43874e29842e) (w 0x38ce27f85e69c5b 0x17ea71dcb550c61 0x1240a54e3f96c6 0xf642744e418272)) (q (w 0x8fc1b34e45872e 0xeb426b43678492 0xf4c3194e478b36 0x1cda724c6d103fe) (w 0x160c3df4e4b81aa 0x95c33b4e4d8b12 0x393e1c08e0884af 0x2f2425c80f701e6)))) (q (q (q (w 0x39461d983ad093e 0xe8c016803702a5 0x33e62a18cf89ca7 0xe6c08b8509099d) (w 0x395e14988f29cab 0x310272cc04d07ad 0x2fd415e8d910d86 0x1eac1de4e5b8232)) (q (w 0x162c0c243bd8f7e 0x3740a941858dca 0xeac60c4e5d82a2 0x397e08b8cba9833) (w 0x1ef2730c6cd0e59 0x43c0a44e63894e 0x399e09484d89ccb 0x53a5f9c05517e5))) (q (q (w 0xde2734c133020e 0xde206fc03701be 0x39ae0a5810f0206 0x1cdc29e854f0f7d) (w 0xb644944e6d8e7a 0x12a444949299cae 0x395e02b83da9127 0x17f2737c02103b1)) (q (w 0x522118c231046a 0xa543c84e71826e 0x105432585cb0a26 0x24a44d886490836) (w 0x10542888990882b 0x270220ac9291362 0x106e4ec89fd139e 0x1e4603b81e10429)))))) (q (q (q (q (q (w 0x24a44d884150dc1 0x24a61d88ae8882b 0x26461dc812f1839 0x13a220ac41511e5) (w 0x1adc15d48f3826e 0x2ba602c8de29363 0x24a64ec88091251 0x1a6260ec6e50e05)) (q (w 0x1056324864b082a 0x188a324c5371739 0x2c0440689c10d52 0x192e2c58e3d10a2) (w 0x15ea6f1c58b0b9d 0x39ce26384cb0226 0xf625a4cb49168d 0xe1425e405380a6))) (q (q (w 0x39de2a1889c9ceb 0x35de2ff8d770bf5 0x39e62c786710e39 0xec4252859509ad) (w 0x204e10f88129cf7 0x176273ec4a70e79 0x11541f54e7f8a82 0x127c5a94e81889e)) (q (w 0x386e0f98e1a96a7 0x17b2741c3f90c21 0x44446145ed88ea 0x399603b8e649d0b) (w 0x53a4c8c1f71321 0xb41d14e87822e 0x3a2e2808df29d13 0x83a746c1c316e1)))) (q (q (q (w 0x1f02747c1f303a6 0x95425c47c1870a 0x2ac1ed42558716 0x3a4620280cf08d6) (w 0x36f2749c6550e05 0xcd438f4dbd8632 0x340418d8c829d2b 0x1b945a9840c9907)) (q (w 0x3a4a680c5950b36 0x125420042fd85fa 0x44418b8c069d27 0x3a5e3778238980f) (w 0x3a661c383ad1c11 0xd9274dc31906d5 0x3822594c7131652 0x382607b853d0a9e))) (q (q (w 0x178423a83f314b1 0x103274ec9210bc6 0x1bb419e4e9f8702 0x115c375840c867b) (w 0x1c82750c7230e42 0x3582751c6ed05ba 0xeea752c67b0bde 0xeee1d683b10eaa)) (q (w 0x12e2753c65d0c21 0x1b9c7284e9f9d3e 0x241c51689949ca3 0x3a5c4914ea9932e) (w 0xecc74c4e97925a 0x143c6a04e998702 0x3aae09484da9a83 0x18ba730c67b1cc1))))) (q (q (q (q (w 0x3ab636685ef0cf6 0x3822757c6b90c11 0x1a245834e0981e6 0x287c4928b0d0d9a) (w 0xd92758c415145a 0x2c1a759c41517b2 0x38a75ac6cd0cf6 0x3ade484890b1416)) (q (w 0x8a24e6c4151399 0x105456c4229882a 0x283e20a8a0e95b3 0x2d3a5a1c4151685) (w 0x10541934b4f882a 0x2d7620a8b5c864f 0xc2a5adc41516b5 0x105436c430b882a))) (q (q (w 0x27be20a89ee8db3 0x2a9251dc4151475 0x105460b4aa5882a 0x31d620a8c74982f) (w 0x2c3263bc41518ed 0x10546454b0d882a 0x2f1e20a8bc69917 0x2f2a006c4150019)) (q (w 0x105454f4bcb882a 0x325e20a8c96953f 0x4a008c4150021 0x10544214013882a) (w 0x236620a88d89087 0x34ca693c4151a4d 0x10546864d33882a 0x34c620a8d309a1b)))) (q (q (q (w 0x2f626aec4151ab9 0x10546b14bd9882a 0x305620a8c149ac7 0x294269ec4151a79) (w 0x105469f4a51882a 0x31be20a8c6e9a7f 0x351a67fc41519fd 0x10546ff4d47882a)) (q (w 0x29a620a8a689bff 0x382a4b1c41512c5 0x10545144e0b882a 0x138e20a84e29453) (w 0x38ea70fc4151c3d 0x10545aa4e3b882a 0x73620a81cc96ab 0x176220ac29f1045))) (q (q (w 0x1d0c0e2840d084a 0x3ae6011804f0e6e 0x3acc1b4826516b5 0x105637484149d67) (w 0x1fa2759ceb30e61 0x54c0a48a59024a 0x1741f88a589d77 0x2b0275ec149029a)) (q (w 0x343fe4ebf8a86 0x3b0e19887889d83 0x222a762cd4116a1 0x301e4838921180e) (w 0xd92183c21f060d 0x3aa44904ec7862e 0x3b2608287e49d53 0x287a765c4950bbd)))))))) (q (q (q (q (q (q (q (w 0xd2c7634ecd864a 0x3b1e49688b9112e 0x29b206dc15701b5 0x2f647594ecf862e) (w 0x3ace0788ac097b3 0xa4c54b82d7113d 0x2d1a768ca51019a 0x37bc44f4ed39036)) (q (w 0xa045ae809c9bdf 0x864123848d092e 0x78401d84050586 0x4d426d87e50756) (w 0x12dc46181250262 0x228436a849f09a2 0x276404180f10b96 0x27646f86d7105a))) (q (q (w 0x27476ac2d711f5 0x218475f837f166a 0x27649685f3093e 0x19bc33d8b171249) (w 0x3b6656d8b469daf 0x22f448d4edb893e 0x248446f80f11db6 0x276768809d1582)) (q (w 0x784768c2d71229 0x4d43f582930432 0x3c404181490262 0x127c4308ebf08f6) (w 0x31d2430c8f90be6 0x25a275fc2931912 0x127c07888bd1db2 0x3b664cb8ac111f2)))) (q (q (q (w 0x26fc45d892f10c2 0xa4c108409d813a 0x3b6e18a89cc90c3 0xd9276ec36906d6) (w 0x9f41448b5b139a 0xc6c4e64edd9dba 0xa4c76fc36906d6 0x3e4771c88b1dc3)) (q (w 0x1fa2772c9071582 0x12e40968ee79446 0x127c76289011216 0x273412488e305ae) (w 0x1ff2762c2930be6 0x3b141b54ee985ae 0x22f4772829306d2 0x238a762cee501e2))) (q (q (w 0x3b145604ee58ca2 0x2944066858d0b02 0x2742c68ed9013a 0x3b66041852c9d8b) (w 0x12e448d8a5906fe 0x34d2775c921168e 0xeac4928d358d9a 0x3b5c0968a050fd2)) (q (w 0x3bac3e589d91012 0x237c24f88bd1236 0x3b144978eb31242 0x2762c0809d0b1a) (w 0x3b024a1c1e31285 0x3b160098eb38022 0xd941b582891399 0x77c330860a9daf))))) (q (q (q (q (w 0x3bb603582049dd7 0x198410c821111c6 0x24244e68eef83be 0x2232778c3490526) (w 0xa4c18589cd1dde 0xda477880f90692 0x334528829306d6 0x19843084eef813a)) (q (w 0x18ac5ad4ef383be 0xdac7688ef583c6 0xda277bc9a30526 0x376c5ad8a69068e) (w 0xbcc30743478f3e 0x183e0f18ddb1896 0x33404e8eef1ded 0xdfc02e85ec9ddf))) (q (q (w 0x17b677982190d42 0x3b52777ceef1581 0x334c2d1460f8c1e 0x86228dc6a30a36) (w 0x183a669c3a300ee 0x127c40d84b906fe 0x3c436b882f13be 0x3bbc46f892d1246)) (q (w 0xd8204ecac1013a 0x29a2307ca0f14d2 0x227c54b8ed7061a 0x34fe69f8a8c9ddf) (w 0x1ebe00680130f5d 0xc344e68a6906d1 0x34fa77bced7063a 0x3bdc0664d3f8632)))) (q (q (q (w 0x8f47684ef9813a 0x3be604e8ef911f2 0x36aa6adcd5b1915 0x3bee5868dab869e) (w 0x33f46ad86b7057a 0x3b544978efd8dde 0x3bfe4508ac101e2 0x3bfa780c34f0451)) (q (w 0x3be404e85810b1a 0x1adc15183509dff 0x76c6fc8c8a9e07 0xaf416186b71e06) (w 0x3c1641389229bf3 0x6cc0e981e3024a 0x1b3413882bf124a 0xd3c64a87310d6e))) (q (q (w 0x78c78289249e0f 0x4b415f86cd03a6 0x3c1c4508f0306a2 0x246c6fc8311161a) (w 0x248446f8581117a 0x6ca782ced501e2 0x5ee09a80b502f6 0x2744978f051581)) (q (w 0x1cd204ecef91dfe 0x2a0e35e82a31506 0x1b6204ec2d90139 0x143c6f94ef98cf6) (w 0x143c0418c729dff 0x3c1e1d984da9e0b 0x17fa76cc50f1db1 0xd3c64a4f098bd6)))))) (q (q (q (q (q (w 0xafc58686b71e06 0x36ca785c1e31bb6 0x11d45cb4db3869e 0x3c1e0978f069e1b) (w 0x24b2787c3270e2d 0x46c18b8f1185b2 0x230c09881350fce 0x134445c88f7112e)) (q (w 0x21fa789c0f10daa 0xb6478aca2d1d9a 0x14cc25b8f131e2f 0x15142a1858d0b96) (w 0x2e8c0134f13813a 0xd3c05b81b104c6 0xec5ae8191011e 0x1f9c03b81e10236))) (q (q (w 0x4444618131026a 0x9e45c88f7112e 0x9a01dcefb143d 0x3c4c25e837f1e2e) (w 0x1b5424f84d1096e 0x16342e585330b02 0x20bc40d85450a86 0x3b1a013c09d0dae)) (q (w 0x168c2a682d91e2a 0x13c04e85190a66 0xc5c6a340b7804e 0x3af20c8c1110532) (w 0x27643dc84db024a 0x1b5c131c82d106e 0x14cc24f81110322 0x21ec76e887e8533)))) (q (q (q (w 0x230c47542998532 0x115416c829890f7 0x9c04e80b7089e 0xa6616c8ea8816f) (w 0x24b25f7cbef11bd 0x36cc5864bd997b2 0x1bbc51687131142 0x307c26d812517b2)) (q (w 0x3b744964bd9893e 0x2c3409a8db2983f 0x28b438988a10fca 0x41408a8c1f0dde) (w 0x115416c8bef17b2 0x2dc2a8854f0b46 0x27428c85330b02 0x85a05bc04f004e))) (q (q (w 0xb644904519852a 0x23ae4758ee317b3 0x14cc47585510531 0x21fa14cc027013a) (w 0x78c62748eb85b2 0x351e1bf8b35183f 0x34c64280550fc9 0x20d4243867b18c2)) (q (w 0x17400c81490e6e 0x1b346a384bd1d3a 0xeac1d983b1124a 0x20dc131881b0f72) (w 0x13c24f84d1105e 0x22f42f184751236 0x154436b81910222 0x9c06682d90a66))))) (q (q (q (q (w 0x2dc14c85810342 0x3b744754263813a 0x2742a880cd04c6 0x23ae1308d6c84c7) (w 0x27429982d917dd 0x246c52c8eca97df 0xafc49181d3104e 0x83a642ceb11e16)) (q (w 0x24b2475ccb111d6 0x21fa6b6c1911d9a 0xb646b68897145a 0x7ec4754d6d8a66) (w 0x1ad40ba87e51a3a 0x41408a82b9028e 0xc445868c8506a2 0x3c0c2f185e10876))) (q (q (w 0x24b4377870f143e 0x35b40bf82d91dba 0xa64131812d17de 0x14cc2c080b70342) (w 0x66a013c027013a 0xb6447d40b781ca 0x98e46e8ee101cb 0x9c04e855110fa)) (q (w 0x23ae05780c88533 0x244c16c8ef711f5 0x9e01388dd0532 0xa66140828b0451) (w 0x5941144bef8426 0xc9c0cf819b0122 0x2964561891a8123 0x9e16b80269587)))) (q (q (q (w 0x14cc49781911da1 0x9c04e85511132 0x1af456a409d85b2 0x24ba0c8c3251b0a) (w 0x26fc47c82d9047a 0x9c7688027013a 0x2b0407888c2804f 0x172c36a84d1096e)) (q (w 0x2ddc23685c6813b 0x157c658446d992a 0x309c092809c990b 0x325616b8912813b) (w 0x49477b88971d0a 0x1b5426884b7184e 0x2742a285430b96 0x21fa68ec027019a))) (q (q (w 0x170c6584d6d9d0a 0x1a0c34e4db38b76 0x10e41888b0d0532 0x1bbc331870f0e22) (w 0xbc61a682f09d3b 0x3aa606680270139 0x150c4968f151da9 0x347475485330a8a)) (q (w 0x7ec059805a9a3b 0x347616c8d1c80b7 0x309a754c027184d 0x351c6324ebd824a) (w 0x276425c84d718cb 0x127c417882d1036 0x2b0c36b8ec787ba 0x3b2e61381251dba))))))) (q (q (q (q (q (q (w 0x5c03581630fc9 0x21fc414814912c6 0x24b425e855101e2 0xec44928eb11a8e) (w 0x20b440d89d909ae 0x14cc027849f105e 0x4b445085b5024a 0x58c4b14eb187ba)) (q (w 0x2b0c75886d69d9b 0x3b744908ea9024a 0x9c68e80cd1d96 0x135c72889009d53) (w 0x277c4ec88bd0e0a 0x2b6c417882d01e2 0x13c24f86d71582 0x21f476b82f30aa2))) (q (q (w 0x241c77b8ee11226 0x9c0668ea911f6 0x9441ae4adb9a3a 0x1d7e373875e9a3b) (w 0x1dc436836d1041 0x1ff2728c06b00fa 0x258c03b806b02c6 0x2d1c45749638292)) (q (w 0xdfc76c4ea9914e 0x2b6e16c8ada9d63 0x2b6a06dc29d01b5 0xa2c34c4adb85ae) (w 0x9dc0614ecb8cf6 0x1ebe00887ae8187 0x22ea76bc5430139 0x2454613812d1d7e)))) (q (q (q (w 0x2b6c49788f9004e 0x17f2013c2d905ae 0x183a56dc1d30ca2 0x3b8e0cd860f82ca) (w 0x26a77dc0dd0ff9 0x65c1b084470522 0x26e3078a0f1dc6 0x3a64411861f0779)) (q (w 0x10c22b8129059a 0x12f426b871d06de 0x14ec40d89d913fa 0x309c417882d0a9a) (w 0x1b9461686d71582 0x17f2166c027093e 0x1b4c45643bd955e 0x3b3c43b444790f6))) (q (q (w 0x22f475f8ea90aa2 0xb0c6ed81e1088e 0x1b5424f84d1096e 0x111e36b882f1036) (w 0xc5c6118ebf10ed 0x162c2cf844705e6 0x3afc6054447804e 0x9c38c84d1047a)) (q (w 0x3a7a30fc4470c1f 0x187a43dce090e86 0xeec411461f81e2 0x1d0c09482a109b6) (w 0x5445388387070a 0xf40358135097a 0x21dc40d8d0113b2 0x20bc416854d002a))))) (q (q (q (q (w 0x2b040888105022a 0x1b943ed84470dae 0x167c2c5804f093e 0x111e30f80270b2a) (w 0x183a2a6c9ef1159 0x18ba223c0cd088e 0x1c7c0b2866f16aa 0x21fc5e889250336)) (q (w 0x154432a85e90bd6 0x2d1c30185ff0a66 0x74c0ed8923166a 0x13c1618a671bb6) (w 0x5220b2c91b0dca 0x3b32307c06b026a 0x331c492461f8262 0x187c3f280771d76))) (q (q (w 0x21fc5af85330c1e 0x5941798c2315e6 0x16542c0849f117a 0x206c49088a10b36) (w 0x1b944178b5313a2 0x1b5c41689fd13b2 0x596013858b0b3e 0x3c408887db10fd)) (q (w 0xa943f2416582ca 0x2d7e16182bd03c2 0x21ee07b80f310f5 0x24943f280771d75) (w 0x12f45f18d4706da 0x206c4ec8f0710f6 0x13c24f882f105a 0x21ee49088bd1236)))) (q (q (q (w 0x1b5a301c6510c05 0x183c5af8dbd10f6 0x167c450859b0b2a 0x59449680270b16) (w 0x249409487e882cb 0x12f41c38d470e86 0x153c40d89d9081a 0x1b5c560882f105a)) (q (w 0x9c2cd8595093e 0xf409a8ac307ba 0x41408a887f0fca 0x22840b280f10222) (w 0x162c02780cd088e 0x3b8a0b2c0270b3e 0x14cc2a8887d012e 0xa843de83bb168e))) (q (q (w 0x136c3fe80170e86 0x183c02781250262 0x25e24f8f071036 0x3dc299896310f9) (w 0x1cf41c384bd0972 0x52403b87fd01a6 0x13c24f8f07012e 0x1ef204bc81b0c1e)) (q (w 0x9f463a44478776 0x308c43e830b0636 0x27643df809705e6 0x20bc4168d0116a6) (w 0x160402786e50dae 0x227c47d859b0b2a 0x241c45e89010b3e 0x594013858b019a)))))) (q (q (q (q (q (w 0xdac1448a0e812f 0x29a463a454f86ca 0x153c18e830d12c7 0xa8422384da97c7) (w 0xe1c1c287430252 0x4d40a8850f1202 0x40c3fe803d00d6 0x276443e84bd021e)) (q (w 0x1f6c40d8d0116a6 0x1b5c078882f105a 0x2f8c48986e5012e 0x59448388fb113e) (w 0x127c2c5859f0b2a 0x25e02780cd004e 0x27f47428b29112d 0x1514416812519ae))) (q (q (w 0x3b5c36b8c270a66 0x134425b85cb013a 0xd820b2c0270daa 0x2bfa150c2c3041a) (w 0x2bcc538853b0762 0xa8417983171846 0x135c28e845704b6 0x27644fe8149029a)) (q (w 0x20bc416812516a6 0x30b436b8c27065a 0x13c013849f0dca 0x111e066809702ca) (w 0x321c0a48a0f0541 0x309c16181db024a 0x3afc64347db847a 0x111c3ed8319184e)))) (q (q (q (w 0x1532223c0cd012e 0x5960b28c27025a 0x143c4b381291d31 0x1f9c29e806b02a2) (w 0x135c092804f112e 0x20b440d89d9097a 0x1b5c6138ac1105e 0x5960b2823d093e)) (q (w 0x29a40fd806b041d 0xc245ef82b90fce 0x45416681650632 0x111c0788111020a) (w 0x35b20b2c097019a 0x2746138545024a 0x1b5426884b71242 0x111e0968c26813b))) (q (q (w 0x1d541d8825b1a1d 0x14ec26b8e470a3a 0x3b1c5a989d913fa 0x30b436b882f105a) (w 0x246c027849f0dca 0x9c04b809d117a 0x5222a6c165019a 0x1f6e5af806b1d7a)) (q (w 0x14f43078e4710f5 0x20b476388a113b2 0x9c24f86d7088e 0x153449687db1b7a) (w 0x2742e588bd1236 0x111e066809702ca 0x12f426b83dd18c9 0x49440d89d91586))))) (q (q (q (q (w 0x1b5c613882f105a 0x172c22380f1093e 0x25c0668165013a 0x12dc75e88c2813b) (w 0x18c20b2c6d509a2 0x1474196866f0416 0x4b444f420b985a 0x82c223c91317c6)) (q (w 0x96c29d8afe8417 0x30b428e8af316a6 0x27f4417804f0dca 0x135c1d880271c8e) (w 0x127c36b882d13b2 0x82c1798447012e 0x52426b83ab118a 0x20b409289d913fa))) (q (q (w 0x23ec24f86d7184e 0x25c0b288bd1202 0x59604e8027019a 0x310a105ca0b0d31) (w 0x244c5f1889f025a 0x23ec0b280f1059a 0x9c0668097013a 0x25e1c38e4e804f)) (q (w 0x83a04ec0770f8d 0x19da0b2cb0d04c2 0x8c41ae42cd84b6 0x19cc5ce8d11088f) (w 0x17522a6c5eb0e46 0x17ac12a44218842 0x3b122eac9d11036 0x9a3edc5a90b66)))) (q (q (q (w 0x3c40a4402785b2 0x29c624385e290f7 0x3ba560c2931685 0x276c26b4ac382d2) (w 0x3c1448d4b298762 0x8e432e8eae96a7 0x302e76c891a96bf 0x246c4b38df11109)) (q (w 0x25c3a18420984f 0x9a1c3c387070a 0x3afc493402785ae 0x193c38f88b3066a) (w 0x1b5c41689d913fa 0x9c47886430c8e 0x22f2210c027121a 0x3b7449348b38222))) (q (q (w 0x26dc48688f105b2 0x20ba210c0270842 0x127c32386d702ee 0x9e01384210c8a) (w 0x31e42a883030f2d 0x1fa45208c6c8843 0x310e0e0868e8f2f 0x96c183c235060d)) (q (w 0x1c1438082dd18cb 0x1b942a189c50a3a 0x2eb61798bac9a03 0x127c6c085451aa5) (w 0x59615c81649a1f 0x2f9637282ff17c9 0x2ef62cf8c2b1779 0x1762615c0970979))))))))) (q (q (q (q (q (q (q (q (w 0x30aa60cc4db1832 0x17a45a54c2b9036 0x1e5c4d44d118d46 0xa0410781f303fa) (w 0x78408d807716ba 0x4940988135129a 0x15445a48b329a8f 0x351c44a4d5385fe)) (q (w 0x22dc24f89651aa6 0x22cc6b6c027186e 0x2f9407888bc9c13 0x127c6b68e09112a) (w 0x4d44a64d6d804e 0x6246804e098262 0x277c429870514c6 0x272434787d9164a))) (q (q (w 0x127c2c5854317ba 0x2a4404d4d018dca 0x24aa04dc3170236 0x264c6b68a919d7e) (w 0x30dc45b81251a02 0x19fc3174d6d804e 0xec45b185fe9c8f 0x82472389a90bd6)) (q (w 0xaf415f8b5d03a6 0x58c07786b50d7e 0x17403b894d054a 0xe14088860f0292) (w 0x9c61b88b712ca 0x134425b8e851166 0x36044c94b639ada 0x25944238eff0fe6)))) (q (q (q (w 0x2f946a9870501e2 0x2d8c44a82ff0aa2 0x35b43728027093e 0x35b6088809a96c7) (w 0x30dc45b8b631521 0x351c4b24a91804e 0x1a0c1408b4e96c7 0x2d741908d478be6)) (q (w 0x35f43184e4f8dfa 0x2cfc5a78ddd040e 0x26a42f98d470cf6 0x259409281d3104e) (w 0x393c16181db004e 0x9c4de86fd0222 0x8a459f86ba9a8f 0x2a444598d468d77))) (q (q (w 0xa947278d849a8f 0x52403b806b129a 0x9c4de80270222 0x22da6a3ca911a8e) (w 0x4944e4858d16c6 0xe146a187d9093e 0x2d8e2a1802712ca 0x3702551c1c71545)) (q (w 0x370645b8d7d825a 0x134425b8b631d09 0x2d725b1c0271326 0x38240f0811b1b86) (w 0x310a727c0270106 0x393c45b8c438b1a 0x9c4c98543093e 0x29444954e4f824a))))) (q (q (q (q (w 0x2d8c0138e4f1d33 0x37f61408dfc96c7 0x2d8c26884b71d09 0x393e0968c4296c7) (w 0x2a444de8d4716c5 0x1b9c2d14b63804e 0x136c4e4870508aa 0x2ae432987d9108e)) (q (w 0xe145a38bb71a86 0x365c7044455893e 0x351e4b285cb1432 0x1544013812508aa) (w 0x11560d082ff0b96 0x26a41d8851b166d 0x211c38286e31bba 0x2ae432987d91016))) (q (q (w 0xe145a38bb71a86 0x16d40d085cb093e 0x259274fc027137a 0x9c22a8e9f15f6) (w 0x26a222ac2ff0aa2 0xd743f4827511c6 0x350c32887a10fb2 0x9c24f8385176e)) (q (w 0xeac6a18ba89d3f 0x127c76c8c7306fe 0x3a7c4b28a190106 0x22dc09683330372) (w 0x15444de82ff08aa 0x11562e58027112a 0x13c22a8edd1255 0x9c5b18a91137a)))) (q (q (q (w 0xcc468e89a888ab 0x160c23a8a811ac6 0x34ec2ec8cc30b02 0x1fbc40588471c1e) (w 0x195432987a10f66 0x2edc6a18ab90ca2 0x9c24f8385168e 0x2ea617f81c50aa2)) (q (w 0x12e41d5837f0809 0x11d44ec87cf09b6 0x1c24216883f108a 0x7142a8849f05fe) (w 0x1dac3518d5e976f 0x201442384810e0a 0x1fbc3e88ab90bb2 0x7142a88d430972))) (q (q (w 0x9dc1ae4d1d85fe 0x1e9420a8a810662 0x176443887f70fda 0x2a026afc475092e) (w 0x203c661862703ea 0x136c3ec87dd13be 0x358c20289a90756 0x34741bf85f51abe)) (q (w 0x19543298e4d0efa 0x16042c48bb70ca2 0x154424f868f1a42 0x259404182ff038a) (w 0x225422a89931752 0x2d8c0278a91137a 0xe3468e45f5804e 0x194c726877d0e7a)))))) (q (q (q (q (q (w 0x16242c1849f0caa 0x2f3c75c84b88efb 0x211442387cf0fe6 0x160c2c4877d0e12) (w 0x1df617f8551093e 0x1e2422c80630185 0x21c423a8d5f0eae 0x195420280070e82)) (q (w 0x1c241bf838d05da 0x277c46a8d431872 0x1ba41d5875d1036 0x1fdc3f786a30dce) (w 0x1df465a8b39149a 0xbfc0e28551093e 0x264c5d489650106 0x2a444de889508aa))) (q (q (w 0x4a40928b63009e 0x18e01385f5025e 0x7140318c2f116d 0x2d8c44a8551093e) (w 0x3a6401384551326 0x18e0138a91137a 0x2bc4158b0d154d 0x12645c785b30b52)) (q (w 0x351c57d40c39ba6 0x16cc415445592ca 0x209c747879688b3 0xa0424f8cc71352) (w 0x1ba66da869e8beb 0x209c4d4867f1c76 0xa9408282bf03a6 0x17d403b806b129a)))) (q (q (q (w 0x134458683110502 0x16cc53845f592ca 0x1bc4331882b0efb 0x2c6c2fa87130e2e) (w 0x264c2998a7183a2 0x2a4601389bb004e 0x45415c88b51299 0x363245ac149020a)) (q (w 0x21e44154b6382de 0x1dc035894d16c6 0x26ec5868281116a 0x1bc4331882a96c7) (w 0x1df45b187130e2e 0x494061c0c31376 0x264c4dd85331522 0x81c15d477d804e))) (q (q (w 0x1a7c31885f50546 0x26a433e8ae31c76 0x276426d87e90756 0x35044b28b470f96) (w 0x159c41585b3090e 0x81e24f8a710aae 0x30c4dd4a91804e 0x1a76342869c8187)) (q (w 0x2b8e586870d0502 0x41408a817b1299 0x121c5718bfd02f7 0x155c2b3882b0b66) (w 0x4944dd81910186 0x2d1c3e888051522 0x26ec24f8455070a 0x6463be80271326))))) (q (q (q (q (w 0xc94742811b1c11 0x27643f78c188b67 0x1f2c40d806b12ca 0x26a425d894d0ea2) (w 0x3c408281150f36 0x160401d8efd1bba 0x1a3c2c589bd0dde 0x16cc44a8545093e)) (q (w 0x17cc25b84d10b96 0x172c2d98895038a 0x1df601384b709a2 0x454548c06b1299) (w 0x22d646188b5020a 0x2dd43f785d51d41 0x360464d858b089a 0x7142a2849f066a))) (q (q (w 0x2d8e2dd882a8bab 0x172c58682811169 0x22d601384b709a2 0x206c4e882551d41) (w 0x3dc3f786a30e86 0x162c2268b750e42 0xcd46878d811936 0x11360e28545093e)) (q (w 0x74c25d85eb0779 0x37744d880f11352 0x19442dd8d5b1bf2 0x22d450f8a5d0aee) (w 0xd5c24f8cfd1d3a 0x26f437781250a8a 0x1df4094812f089a 0x13442e585b3112a)))) (q (q (q (w 0x22521dec027096e 0x1df62998545153a 0x26ec02783bd0321 0x332c10b4191804e) (w 0x17d4140808318a2 0x1b8c5de43bd961a 0xef450f8713137a 0x3ac464845f59636)) (q (w 0x27240c387d912ca 0x3b6462248b5804e 0x3ad4078879b1352 0x16042cf89bd1bf2) (w 0x6e42438ae3116a 0x155c2b388951056 0x9c2fa85330ad6 0xccc09683570be6))) (q (q (w 0x127c7738b468beb 0x26ec2fa8992916b 0x17d60138191116e 0x19dc06b8e750a99) (w 0x329419e825d02be 0x7041998a1f137a 0x1d5440e8895064a 0x1c6c22988e10ed2)) (q (w 0x1fb442981a7034a 0x1e943ba881b13a2 0x14cc2a285410a6a 0x1f843ec89d9164a) (w 0x16340e089c90d1e 0x22dc09683330bea 0x26ec027849f0322 0x8f449540d7804e))))))) (q (q (q (q (q (q (w 0x9c03180d71376 0x11041408cd280c7 0x312c4a18b5d0c16 0x78c45981110586) (w 0x9ac132820e81af 0xd3c4a6873500ee 0x3c144b2415f8c1e 0x136c02c89a90762)) (q (w 0x1ac4ec82151776 0x45461c894d0f96 0x127c25b80d71076 0x35e1b686fd03c6) (w 0x78c15f8c4b1065 0xd5c06b41918dfa 0x35e0138993133e 0x183c0a480771299))) (q (q (w 0x25c21483ea8a9b 0x1b9c311845b0a36 0xec438287090d46 0x26a41d884d705fe) (w 0x20243db88471776 0x15445f2806b13b2 0x25343e587d11572 0x44408a8c39112a)) (q (w 0x11541b6854d01e2 0x4b4094812f116e 0x127c4c980d7024a 0x9c4cf81e3009e) (w 0x20ac1ca894281af 0x35fc2e185bb0a2a 0xdb47428e0902be 0x1af435b82c316ba)))) (q (q (q (w 0x57e0f18111057e 0x6460f181910585 0x864198827506b9 0x1c2421982371502) (w 0x1dbc4238aeb1986 0x1f5455c806b0f4a 0x3c408a8c39129a 0x348434785890322)) (q (w 0x57c44a82ff038a 0x78c26884b706da 0x310c45b85cb06ae 0x34044de849f0a86) (w 0xcc61bf874882bf 0x10cc0b085890ecd 0x62c69d87050e12 0x1dbc3f7884715d6))) (q (q (w 0x37843ea881b1572 0x7140c880f11872 0x4a4742889505fe 0x150c0af8125025a) (w 0x12dc1ab80d70b96 0x267c268804f093e 0x312206bc02700c6 0x2f9c5ac82f30ca2)) (q (w 0x22542a8834701e2 0x1b9461b88b71ada 0x78c24f8edd137a 0x35c4958063133e) (w 0xc9460840d7804e 0xafc35e823882bf 0x9c4cf81e30a66 0x64670480c282c3))))) (q (q (q (q (w 0x206c25e837f1d4d 0x22dc2cf89c90fb2 0x58407881150322 0x26ec0f1849f0a66) (w 0x36a20b0c027133e 0x267c0c8c1e31896 0x11543f489a8868f 0x1ac45b89d91776)) (q (w 0x12ec4a6859f0f96 0xd1c078811517ba 0x26ec0f1849f02c2 0x586013899f06da) (w 0x20ac2b386691c59 0xafc78585b10b4e 0x5945f8434783c6 0x19a40fd8843041e))) (q (q (w 0x78c50f870f161a 0xf14204445b8dde 0x20ac4b28a190906 0x14cc2ab85670ea2) (w 0x1ac5dd89a908b6 0xd1c0788115129a 0x78c1ab8161137a 0x267c1b685cb1376)) (q (w 0x29a474d4161804e 0x267c0b0892b0f3e 0x8a20b0c0271376 0x2c347158c3f0cd6) (w 0x276426d83ab00b6 0x253470487cb00d6 0x127c07881150976 0x3c2c4de434786da)))) (q (q (q (w 0x71434785810b16 0x22dc1a3823d1256 0x57c44a85451b96 0x5844c981e3093e) (w 0x58601389bb133e 0x5941ea84670365 0x2c340fd80b300b6 0xd1e13081b282cb)) (q (w 0x159c2ed817b1055 0xaec35e87130aae 0x1ac5dd815102ca 0x2bec2a68115129a) (w 0x5960f1815f06da 0x30fc1eacb6b0451 0x7ec3138b0d0bd2 0x26a426a821503e6))) (q (q (w 0x20243f78bbb0ba6 0x25343e5881b00d6 0x64407881150976 0x15141b6849f038a) (w 0x134409281651326 0x9c0f1815f112a 0x64621f83a282cb 0x29a46238b6b1c15)) (q (w 0x59449583190f3e 0x26ec0b0812d116e 0x18c4cf81e301ae 0x2a6c7824063804e) (w 0x104c2e440d78106 0x12542ef83a908ce 0xea20b0ced91e0a 0x58676c81610ace)))))) (q (q (q (q (q (w 0x59676c8e9d0751 0x2c3461f8c4707a9 0xf5610a821904be 0x25a22dc1e30106) (w 0x2d2438244838252 0x276152809c89ab 0x18a28dca0f06c9 0x1dc6e1454d9762)) (q (w 0x150c456860f0ff6 0x2d74179849f09aa 0x44415f82a50586 0x1c144ff8a628bb7) (w 0x256c48d85430b16 0xb0c17983170bb6 0x176e61b86e50222 0x263430f85811651))) (q (q (w 0x1afc26a8e470a66 0x2d7402e82090d6a 0x2c9c0a4874505e6 0x183c3fd813102c6) (w 0x784088849f115a 0x150c0c245f5870a 0x30dc37285f5030b 0x21940e38b388beb)) (q (w 0x246c59382ed05e6 0x183c6b681250f8e 0x256c2a1858b1a02 0x176c0f085f5114e) (w 0x4442a686e5186e 0xafc35b86da8bb7 0x18c30fc1110beb 0x19ae3ad89968cd3)))) (q (q (q (w 0x1b6a3a2cb311359 0x17fc2f587679bce 0x2d1c3e888051067 0x127c1c2866b0a86) (w 0x2bae3ad89689537 0x176c33481d31536 0x153a2edc54d00c6 0x354c26a892105e6)) (q (w 0x61444588ad0aa2 0x19a661b86e5093e 0xafc307809d0291 0x1f1c0358aba813b) (w 0x2a6e04e8105022a 0x5244328bad0541 0xae42a742a185da 0x2a6c0ed8a0f0542))) (q (q (w 0x4a4097844d1236 0x15142c58d01024a 0x19a4442895b114e 0xa8602786e5186e) (w 0x1b6a226c06b0fd5 0x19a626a82f31362 0x6c1f783b10ecd 0x103432a878103b2)) (q (w 0x1b9c2fd83830bfe 0x18c02786690d46 0x127c5a387d1100a 0x150c6a187b31c1e) (w 0x74c4194669870a 0x2d1c3e888050cd2 0x127c1c2866b0a86 0x176c1508aeb00c6))))) (q (q (q (q (w 0x1f9a150c54d00c6 0x370c2edc07700d6 0xb0c15f8b5d054a 0x6441446698222) (w 0x127c4138baf1652 0x2a6e59889aa9067 0x162c33481d31066 0x17cc6468967009e)) (q (w 0x3612334c17f132a 0x20ce5ae82290546 0x19a458dc75b137d 0x2a6e4e08a9a8cd3) (w 0x276458d849f0b16 0x225c2a28b470f96 0xa844b389950cd2 0xa86031849f0a9a))) (q (q (w 0x15363e28131115d 0x262c334c1e30be9 0x78c04e4b498222 0x34044ae88a7024a) (w 0x44461b8b49030a 0x2d263ad89a2813b 0x2ec404e861f03c6 0x22ba04ec2a100c6)) (q (w 0x268c0358c371b5a 0x38e4305461f8f8a 0x2ecc3598e4296b3 0x12dc2888ad10c3e) (w 0x262c0c28b4896d7 0x3bd46234b4992ba 0x15445f28b4b1242 0x246a5d4c6e51116)))) (q (q (q (w 0x2f94035805b16b6 0x229c09283ab188e 0x1d345a588850f8e 0x2ea42a181851a02) (w 0x2d2e24f86e5186e 0x2eec10a8e1b1359 0x1d6c4b487eb00d6 0x12ec3e588091a22)) (q (w 0x2d245a5866b0a86 0x3c4082811516d6 0xa8404e849f0bea 0x15340a6409d80c6) (w 0x187a2a6c8af0c1e 0x268c61b854d020a 0x7845a4851115a2 0xa84031809d03c6))) (q (q (w 0x4445ae82c2813b 0x15143a68b1a8a9b 0x26ac1d88bb1132a 0x3c408a87e71776) (w 0x97c2a688970cd2 0xdb42ed8219042a 0x2744b389a103c6 0x383204ec0630542)) (q (w 0x16410242a1881e 0x85415f825f11b6 0x1adc28980831a92 0x272307cb930d92) (w 0x2c3204ec063172a 0x26c437081471b86 0x120a2fac5f50db6 0x270c3f483eb0b06)))))))) (q (q (q (q (q (q (w 0x127c78383b11382 0x3a0400c8e6c8907 0x2ae459b83ef168e 0x1ffc40389d90f72) (w 0x209c2ff8129025e 0x127c2f583b1175e 0x359c2ff461f870a 0x26c636d80628cd3)) (q (w 0x15146c08a43168d 0x223c5d8898d1387 0x127c30f8de7124a 0x18c36481d3009e) (w 0x27453383250632 0x285e50b86e09693 0x3dc07983b90e85 0x71468785d5149a))) (q (q (w 0x221450b858b0a8a 0x2d244af891b12d2 0x1b245338319064a 0x13c24f89b10d8e) (w 0x1756031809d0bea 0x373c48d851b114d 0x22144ad85451a1e 0xcb41b2451b92d2)) (q (w 0x162c4fe89250e42 0x263435187cb1a1e 0x2ac425e8de7111e 0x1b2424f8385175e) (w 0x2ec436d86c70a36 0x175407881110572 0x17d40ed81d3093e 0x262a28dc063013a)))) (q (q (q (w 0x248c4468bb11b4e 0x127c5338319064a 0x26641d886c71346 0x305443645d58d92) (w 0x7140e188af1246 0x162c2a28a4d1b9e 0x4444468bb11316 0x268c4cc83b10baa)) (q (w 0x257436d86c70d92 0x274031849f0a36 0xf560f183d48a37 0x1dc035837d1639) (w 0x146c0f1836d07aa 0x18c5ca809d096e 0xfac33787d280c7 0x38e204ec3b1162e))) (q (q (w 0x146e306860b006e 0x175635986b7057e 0x17d61dc81f70d55 0x8a2355c06f1775) (w 0xaf416182a303b6 0x1ff2436cb5d0fa7 0x1d6c48a49b18262 0xdaa58ec1851563)) (q (w 0x1fa25a4cc750482 0x240448588c513b6 0x15642b48012918b 0x2ec458e890693b7) (w 0x18c48889011226 0x4940a84b1d804e 0x12e25b5cd011697 0x1b1c5c94ba997f6))))) (q (q (q (q (w 0x2ec44838b6b122a 0x9c4888a6b0106 0x2c741ee80631226 0x7cc02e8214963b) (w 0x209c3cb88c503a6 0x240424f890916a2 0x2ec448847979216 0x1e5a462c02700c6)) (q (w 0x18c01389111662 0x2d1c70788e08f2f 0x1f743a1881b0f6e 0x2704594801b0fb2) (w 0x242a30fc49f0c3e 0x4bc30f8b299662 0x13c2c587970252 0x231448380271222))) (q (q (w 0x18c5a889011212 0x18c01389111562 0x18c0138911172a 0x18240f281908c3f) (w 0x283436d86b31b52 0x24442f986fd1416 0x187c5ca84b7004e 0x18c58e80271222)) (q (w 0x64649a84b880c7 0x187e43e831f11f5 0x1e5e6028e5d0ff9 0x127c5a38a231e0d) (w 0x1a363468734918b 0xfc249ac1e50745 0x34dc6454a238f6e 0x203c4298bc4963b)))) (q (q (q (w 0x19c426b87dd164a 0x2b8a2cdc3b70b36 0x175436d4ae3890e 0x19445d44b6b83c6) (w 0x20241c285eb013a 0x2d1c3e887b70f96 0x125456c409d893e 0x81a56cced91e0a)) (q (w 0xef2103ca710a66 0x206c60d83bd8646 0x22dc2cf89c90fb2 0xdf2538c49f040e) (w 0xf546d4807700d6 0x26a25c9c1e306da 0x22d45d4c5811bba 0xccc0dc8533030e))) (q (q (w 0x81c1de88b7143e 0x2b5444a8b93133e 0x318453e42078dde 0x197c1ca8610877b) (w 0x22d45d489c895ab 0x127c5a387cb13b2 0x2d8e2e18b629753 0x1a0c5d6c2810d3d)) (q (w 0x33f43b188331a2e 0x85c13387308ec7 0xc4458682990d06 0x28c3a148339bf2) (w 0x114c1c58481081a 0x69c25c85d102b6 0x1dd440d87ed034a 0x1f843ec89d90666)))))) (q (q (q (q (q (w 0x16045b189c9116e 0x3c407980f71066 0x3a741ab804f093e 0x259404186ef0efa) (w 0xd340d740a3838a 0xeac293805b1a4e 0x136c704894d0aee 0x276408a81050076)) (q (w 0x16343e58833116e 0x28c5ee84bb0b02 0xd5c2e5849f096e 0x267c377877d1d3a) (w 0x16e44a89650106 0x15da051c34d0531 0x311c28d44538a42 0x8f456244819bb6))) (q (q (w 0x2b16786869e8aef 0xc2c18d8683169d 0x15644ed8eb2975f 0x8a45aa8e4693b7) (w 0x155c2b38ec49767 0x1f6440d861a976f 0xe1424f87e9104e 0xabc2ff461b8bd6)) (q (w 0x206c4e887bd097a 0x209e16a8062855f 0x101c205845f07b5 0x7941ce86109777) (w 0x2f3e3de880a977b 0x2f9e09a81310fd5 0x279a3b9cbd30ee5 0x97c10249e7893e)))) (q (q (q (w 0x2fc610c821517a7 0x3c43db8b970291 0x127c3f487510fba 0x1edc2414b978762) (w 0x120e3e587d113b2 0x66a5dfcbbf1115 0x4b445b419b8352 0x2fee17983608353)) (q (w 0x186c45a86ff0bf5 0x1f644e885eb070a 0x24aa5fec49f0fd2 0x9c0318c1185aa) (w 0x2ccc4ff8ab49833 0x306e61b88b693ff 0xad42fb85ed133d 0x1f543e588230e9e))) (q (q (w 0x31e42a884210536 0x2d2444a824901f2 0xdac1798ac118ea 0x121c72c45ed8526) (w 0x26a46638e3b0d3e 0x214c16987250c42 0x1f6459287990f7a 0x88413789c90fc2)) (q (w 0x167c1aa829b025a 0x26f437285ed116e 0xf74013849f09a2 0xda4196836b05c6) (w 0x1d444d445ed8526 0x4b407c85511d96 0x273445b88950492 0xda42f68a971dc2))))) (q (q (q (w 0x17b6149802706d6 0x4b45a4c4e11129 0xdac1b483490616 0x26f454b88b70b1a) (w 0x17b44c98543030a 0x2b622f6c293004e 0x30be4b289931432 0x1f843cc80ed05a5)) (q (w 0x163414d812d1392 0xacc4de8a97116e 0x20c57781f3185e 0x9c14985ed12ca) (w 0x17b6136836881db 0x9c4dd80ed00c5 0x12442f340ed9832 0x173c33786289833))) (q (w 0x1b942c58e3d0e02 0x30fe5d880ec8c53 0x30f471f805d10f5 0x39340eb873c90f7) (w 0x279c1c186690252 0x23141c285eb17fa 0x150c5a387d1100a 0x669893e)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(3,1769950938648330244),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(18,124521868339641412000743429),(19,66527433515093),(29,9408979010358152175775),(34,130868802688602808906743815),(35,67103352923391505353326740),(36,999917878961578119),(39,67),(41,1035941177416278159),(45,1563334791415117841340070879930495797214482877753835659286),(49,6235476935654773530676),(52,7674750854955969683591),(56,86321730297989),(58,7969916788280344584325),(66,127008023060627),(72,76472675441731484377055377),(75,2150158272886700121074969509773318),(77,7121258456903845126292),(78,31435871794173688448458825),(81,1148522920219582623),(83,3189150858733424164177580376726053472253952017),(84,556749474090244277097970156648469169831942),(91,8117414155483945795731),(97,5030594721220891247617668658724984),(99,1031445275377049801),(102,168),(107,1013420428419694727),(108,10404368998033204142103),(109,1072080858955935917306779172883),(111,896324638145159302),(113,129757876101316),(114,105565196853300),(116,15975623494759893843988),(117,972894631594926228),(118,76171476981948816066011221),(125,8265145769249180598430),(132,968373436358566035),(141,846776247090651269),(143,139102516584605),(158,129756332302505),(174,9261373529272213880982),(175,139100368961693),(176,345768926251986704783418882359792153903236),(178,5172640915508128068266314360496260),(181,9224371956933029240979),(185,15827743316089401245725),(187,1878068121400131637),(189,5030587292977151910263733504614520),(190,9076798003793396162710),(194,4686035998007800537161),(195,16783410208714565355257269412828520470),(200,59157542458167219491669574446014414916),(205,66497967581804913314947220),(206,8117414171977157157004),(212,1116979577060253719),(229,995412079304810661),(230,9408979023550479843517),(231,123709823844559),(232,15101296841),(236,1315079681447600132),(243,14020097521897586565149),(244,125909249466541),(246,887308094182588581),(252,1324114368627269638),(257,15237479035876493942854),(259,2843689419778610299949418465525609229804118038),(261,8781460923784018821172),(270,140201625723056),(271,1751958533056086060),(274,1071976571437711533),(276,12483674284),(278,14020088501504192159789),(280,13134550210374361653293),(284,139105000005852),(286,139101174407337),(289,129757741736132),(296,13208337187768912715823),(297,86441664311034065799340054),(298,881516070503235683983752314957),(299,1648378493358686257),(305,1148516871563059252),(326,7674638263315883761800),(332,12483698857),(336,68916741666350639430566020),(340,623989487689483388551901184148),(343,8458066893528130193255825274339381),(345,4686035998007800537141),(347,1008923427472842921),(358,1648378493358686271),(367,8523368657784919367830),(368,126035017979635242799349786),(374,92918800089233),(375,2040021),(376,77078245219249010892857498),(381,810733703222796349),(382,14020088513049668362285),(384,14020088513049064284205),(387,269902967459890680502558244892),(389,106115557081245),(403,139100905914525),(408,15385471835326009483324),(414,1720444882952609823),(418,314466089639706037113791438870),(419,8191151602079024464014),(424,77078356160941473930887326),(425,76774980764684476273049742),(428,38388006895679902000398401),(435,130305081458861),(438,125906229469331),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(449,107599010100150317097787465),(451,38091802664553436955885051710210602767118512570374),(455,4464580493531580956752),(456,11953940565911115702276),(459,8523395679932774531204),(465,954875284611965060),(466,1026932878649892996),(467,1026937276696404133),(468,1026937276964839556),(477,2150183035919168982243682177048642),(478,972895180477939845),(479,12027736550504854511622),(487,999917878962151559),(490,1139536611954204808),(491,963883583378350214),(492,1035941177416278150),(493,1035945575865442438),(507,66498779337646440900370566),(518,15053020595190753755202),(520,112709740839044),(522,1860055372158091323),(523,113809252466820),(525,124826276812127629019258942),(526,120406322233476),(527,711654512695975969),(528,37783433354946641343717405),(534,37782916796576829731733536),(538,126035128835749417312296977),(547,59157136441023982042914050379499282464),(550,9371707178055021658238),(553,8265145769249046364316),(554,74961702666184630087909448),(556,74961702855362755492569208),(557,1139536613296480425),(566,631425893670441575936614187166),(567,571993285661066193087746924678),(573,9371972920119111884869),(576,69218825493248064817012900),(577,56660493513272687749864098435200262210),(581,1139534415280054473),(583,1148556458747240655),(602,981902380739747986),(607,170161456236156128327495548679529095905300),(618,309521885785499995704404811836),(624,28413151353713248545513494),(625,9408974511706863960236),(628,999917878962077846),(631,1013428127551529110),(635,16711868629),(638,16711950551),(646,16711950537),(652,92919873806472),(653,8449626715836416032917),(654,1720444885033402462),(655,126941712488478997090025498),(661,8449626707038980866180),(662,1013428676904648840),(663,118209647952019),(678,99517480599709),(679,106115489931423),(699,1139547607070482496),(700,1135030266232471708),(703,9076770979996407218326),(707,12986944727088862855199),(712,12986944721041146249247),(717,38387232159450403762200638),(721,2555846082366163931527589801771038),(729,42041865958941493048282514720147349624),(738,3468402264857574105108),(746,9113723013288842141860),(749,1135000024628928636),(758,106114684674191),(760,15436906723),(762,31435871731117794428895239),(769,13135149190774270754852),(770,118761685508244),(771,130857722839121),(775,75264044941181911750221988),(781,302088503152122026567689216022),(783,9334903780586948034588),(785,108202919607636519910301769),(788,7748821409416760942983965125083223),(789,106114617516196),(792,130857387475110),(794,8412688192242479177875),(804,21104030009139818081447655068085469228),(805,314474552969101674194794111049),(806,972891882211819653),(807,1720563082667417631),(812,257522056942897136030431387656),(813,1639378441399271468),(819,1139531116745236680),(820,170158797841039026823825797066164212875317),(821,136904231075936),(822,1135037413527748780),(827,1648378493358686254),(828,1648386740299874350),(838,77078245480477032680243375),(839,29319919527919614859411478),(846,1062963875161702575),(853,1040442026183917703),(855,1071983719337238694),(861,77075957791451526288629917),(873,1008893737839919200),(876,1135037963283595468),(878,4464580493531446640672),(884,8781614059370522738822),(892,9076816018191502762162),(893,4686036011203080937503),(909,12986944724889504325663),(920,140203706269886),(921,1035914782559625239),(923,19949194611137382822494212),(924,841875394796636959252603879444),(925,128450951049373550557331463),(926,1787965337157812228),(927,120960709206197),(928,1823994134176776196),(929,1842008532686258180),(930,139654687866982),(931,14352044320389790793794),(932,15385147558010427047996),(933,11400650838089163833364),(934,38386973855493776128655380),(935,3547445),(936,31133234447846165530722324),(937,14499618272979467206722),(938,14942340130748496445506),(940,9924825742699498405954),(941,2089209),(942,3547409),(943,126035128804232467466305562),(945,631425893744124949096037589112),(946,3350805),(947,16711139430),(948,3350811),(949,2048751176628746425861783922286597),(950,3514653),(951,3547421),(952,3383583),(953,314473646274736963223181312038),(954,3547423),(957,3219749),(958,626473226892528611492075642965),(960,3350821),(962,139104932503709),(963,4665484109443757495728421985124487),(964,1819512527466643500),(965,1842030525603495980),(968,99517145071749),(970,1711498158918287452),(971,65289410661041860391256116),(972,3547447),(973,125359158239381),(974,1026932878649893005),(975,1031430430090764457),(977,240188780329896536974230421536),(978,3547457),(979,3252549),(980,36573843403009611350540319),(981,3252551),(982,123708548612232),(983,119860593524904),(984,139103590383803),(986,3449161),(987,3481929),(988,3514697),(989,12618036868861838041110),(990,1878068121400131634),(991,14610298737421724516418),(992,107598235323379625314820132),(993,1896082519909613618),(994,1026900988382969956),(995,900800198816596040),(996,1040453574143418569),(998,9408830389920510238877),(999,3449173),(1001,846776247426293908),(1003,37783396443444095414935572),(1005,8302039248048468779060),(1007,309517654471344368206515503124),(1009,954843394345042004),(1010,864771401797632064),(1011,1134987379439861884),(1012,12618036865013211799574),(1013,1143994578694602878),(1017,3514721),(1018,963850593599782998),(1020,1035908187637710950),(1021,1008886589873487968),(1022,810728206269186100),(1024,126034501659974905484714052),(1025,3449189),(1026,3481957),(1028,3383655),(1030,3449191),(1031,3481959),(1033,1643872141999194156),(1037,3416405),(1039,1837529677708247086),(1040,657604719426961424),(1041,1860053722890649650),(1042,4464575988282216226838),(1043,6235476935654773530689),(1044,26296571781038489540403204),(1045,1117012568181407864),(1048,4612231011163079073852),(1049,631425892784853724866494496904),(1050,123709957972125),(1053,76170776109298042581254292),(1054,130857253478605),(1056,29319587432472643843104788),(1057,1148541615004549255),(1061,15237582613719651172374),(1062,8523422693281852891271),(1069,139103724937380),(1072,106114214838436),(1073,9408969986663605567636),(1078,815247201408360596),(1084,139103322087600),(1085,24925215678726424161601224749349388356),(1088,564565947841447420655591022724),(1089,1031423831812767891),(1097,1139534415213011140),(1101,1139548160047718557),(1102,54708505568571483967103049),(1105,9408911464059450671280),(1106,711649014467035166),(1113,1013420429225042077),(1114,31133566511758590756855830),(1118,123708548391060),(1119,123709958062225),(1120,139101979811997),(1121,74961665921338910543364244),(1123,623989487689483388551901184133),(1124,99515802632276),(1125,125908377215123),(1126,13208413748962578186278),(1127,1031442526463713481),(1128,77078171553884201188122744),(1129,1148555359436914878),(1130,15385147564608570695757),(1131,15385052987366054699085),(1132,9408979010357816631455),(1133,68916741666347340694462600),(1136,123314344747336099095494722),(1137,140203572125872),(1141,6494042131301458346120),(1145,999917878962077855),(1151,983027757818548728225922727940),(1159,8302039248048467902494),(1164,9371972920119112179817),(1172,124825428261900238379884582),(1176,118760745910407),(1177,8412616104406569263134),(1178,69218825511269061470003365),(1179,8412670170691841892436),(1180,126035018141776923609833493),(1181,1013431976714764495),(1183,959382732328190084),(1184,972891882211803305),(1185,1031432078955454612),(1186,9335065929974743187652),(1187,8412616116501197168692),(1188,136903493329060),(1190,1116972980930379896),(1192,9298185943824139755625),(1193,206716307021897),(1194,9408879935012627415209),(1201,869296994207998111),(1210,981901280825409620),(1217,7969952816526467080339),(1224,13209409045030117236743),(1230,999917878961823879),(1235,8523409192380991725769),(1240,6641544021898312056884),(1242,1022438075987951764),(1244,1144034165945630846),(1248,12618036868861838114889),(1249,2576116112871359032631466687733789),(1250,1720444885033271358),(1251,1720444885033271327),(1252,1540282755446382614),(1253,114860497212369227316109380),(1254,140200686117036),(1255,1720444882952806462),(1256,3416421),(1257,108313439240333),(1258,106115020243101),(1259,9408812373322977894598),(1260,3383639),(1261,68010231742057156204273716),(1262,1720444885033295903),(1263,3416445),(1264,38387896215219308503482400),(1265,37783433354953239219109968),(1266,37783433354953239219109920),(1268,118760477458565),(1269,140203706269907),(1270,4686035998005518393373),(1271,12953551007),(1272,1540282755446104086),(1273,9335115471769868869780),(1274,140204713017564),(1275,12544348973408069525524),(1276,9408839395470833500310),(1277,1148536666665402527),(1278,3383679),(1279,38388006895682650913644604),(1280,38388006873161902319960095),(1281,1071986467646464175),(1282,1540278907021344799),(1283,7969952822025367224453),(1284,968391031363379333),(1285,1067452076055625780),(1286,139104932896988),(1287,106115691282591),(1288,13208364209916567396422),(1289,136903760969800),(1290,119305065365576),(1291,16710893640),(1292,119305065463880),(1293,977380080823631924),(1294,25703686248),(1295,140204712886460),(1296,990910679573217461),(1297,15680200880999730036744),(1298,1866130252360779871084523250941964),(1299,3121473),(1300,981897982156251301),(1301,12617949331),(1302,1148557007965921461),(1303,1544788004810915872),(1304,3137889),(1305,38387453493361538668937248),(1306,1544781406935744532),(1307,28412966877263664068984852),(1308,1013428677844263047),(1309,1148544913472061599),(1310,119303454752840),(1311,119303454769224),(1312,2941271),(1313,2892117),(1314,139103590695108),(1315,977386677893398592),(1316,12654903335411828523040),(1317,29319845709414273399390228),(1318,29319919527919614859722784),(1319,9076838540038265970854),(1320,17114341557),(1321,115465033918161135642271766),(1322,860283745827127432),(1323,8302007727800893153481),(1324,977386678698704960),(1325,1720444885033402430),(1326,140204713017532),(1327,8191327264457543114887),(1328,1720444884831944769),(1329,1720444885033271361),(1330,81919253839900),(1331,135802303979668),(1332,106115355779241),(1333,977380083239551028),(1334,12953551017),(1335,139101979844796),(1336,2821381865110318314411165007771684546758082582),(1337,136905774579798),(1338,37480722203628425615786021),(1339,900801844728102964),(1340,1116974629257904180),(1341,139103590645948),(1342,118760477474949),(1343,1143996227424780340),(1344,262470492037476332793191841836),(1345,77078097798420458015973548),(1346,1148557009240989885),(1347,139100369068205),(1348,37178048044889095121666070),(1349,117110606307475),(1350,106115624304809),(1351,968384434159108228),(1352,9150346249170507038840),(1353,1139548159443738805),(1354,7822230220958086635652),(1355,140200685994143),(1356,1585320401457225760),(1357,846827158384872876413043753033),(1358,1139548159443640477),(1359,1139531664621707438),(1360,139102651064477),(1361,12986944727637813633041),(1362,105015844151461),(1363,139102986543292),(1364,9335174023513498091720),(1365,119310501478486),(1366,119305065381960),(1367,2924885),(1368,136901278285876),(1369,7969952819276588228755),(1370,14093884498192760496193),(1371,139104798285981),(1372,3514709),(1373,106114214822024),(1374,1031430429688012936),(1375,3449209),(1376,106114214781085),(1377,63475505413778654446649491),(1378,99140698651287536016105542),(1379,8302007728899599098006),(1380,2941285),(1381,1720444883154198590),(1382,9335052421375286984858),(1383,9335065933273479381197),(1384,17114800353),(1385,1040428282288341127),(1386,125907840344228),(1387,130855844028613),(1388,123709555286185),(1389,13135149224309576999010),(1390,115457101719126400442097726),(1391,869294245496037512),(1392,12953567401),(1393,76472860120867794385805481),(1394,2150128559605231334346751075393563),(1395,38386973832971928157290518),(1396,9076770979996205637767),(1397,136902620463176),(1398,130853696282789),(1399,106114214838408),(1400,139101174366365),(1401,4686036011203080978492),(1402,14020097521897922011165),(1403,9076816019291618558130),(1404,63140865368410444705342629295335899156),(1405,123708548391062),(1406,118757793005701),(1407,274854729019115366590001463342),(1408,3449175),(1409,38388006850641155605127190),(1410,257520848017045989605989679112),(1411,1148557009711120606),(1412,262468981064678267941168398340),(1413,1067449880321269896),(1414,139100905971886),(1415,1878069772278267964),(1416,1589839396126556220),(1417,37783433305410893599178784),(1418,12618144956902162448454),(1419,108202919607636520111628361),(1420,1139531116677685405),(1421,138555176239228),(1422,1148553159809269919),(1423,272378244514564324466885181462),(1424,1724931989905834064),(1425,4686035998008136040479),(1426,3514711),(1427,103366241001619),(1428,136901278089268),(1429,1711437685778645084),(1430,9335160511064878760114),(1431,12544222866021097578525),(1432,2040039),(1433,1711437685778513980),(1434,8412616123095850721344),(1435,1540282755446382662),(1436,37783433305411993916112928),(1437,15973613741),(1438,1544788004811014176),(1439,140204578291884),(1440,15973351533),(1441,106114684543133),(1442,118758598410373),(1443,12544240884268099321929),(1444,5030423855269114294488419661160470),(1445,14496628759),(1446,114860497212360430753120276),(1447,1135037963283333292),(1448,8412616116498780954676),(1449,8301926651459975839808),(1450,1040433780048076967),(1451,37783433282889047305846804),(1452,69219342056131922356371588),(1453,106115557138606),(1454,103915996954781),(1455,139103590645956),(1456,1711436584052219964),(1457,9408956492908697215096),(1458,99517749108884),(1459,257517220870620737397615394824),(1460,8117414155483744444549),(1461,9187509989583680348329),(1462,12544222866021097775172),(1463,12654736679682808512532),(1464,12986944728738130296861),(1465,9408947493956786569375),(1466,38386973855493775927328800),(1467,1148557009711120574),(1468,12618144956902162473030),(1469,1031448573777313925),(1470,8117414156583860076691),(1471,29319919505397767626555414),(1472,29319661219450038192955414),(1473,68916741616796748334940308),(1474,63475173286816934754680979),(1475,9408947493956987871391),(1476,38386973832974677473402909),(1477,16712122581),(1478,2040023),(1479,114360551874702),(1480,8117553784115361456276),(1481,139103590326441),(1482,2040009),(1483,3042618963209156370535432711643158),(1484,1531305793096949842),(1485,1144032512986611838),(1486,314470321470415540720478142508),(1487,12986944728738600427593),(1488,9932300297),(1489,113260906021007),(1490,954862087519248519),(1491,16711999689),(1492,42374213582099637353208573973972459542),(1493,76169411045732989051043988),(1494,130855843782825),(1495,77078319186372590099103901),(1496,2040033),(1497,9076838540036319576233),(1498,38388006841633956551991325),(1499,9335065932723052249140),(1500,972895731307806868),(1501,69521204585161854402232454),(1502,1062975419631083653),(1503,554644290319050844056945598517),(1504,38386604875566957466009631),(1505,15973589168),(1506,7748766872050519959116362566647870),(1507,106115624247441),(1508,12544348967910376710164),(1509,140200686092433),(1510,7674638264415529607304),(1511,1616859343012642866),(1512,314468809833471633322033012780),(1513,126455716831366),(1514,3121509),(1515,119311306784854),(1516,123158188204128),(1517,9372062948129113825311),(1518,3468402264857574031380),(1519,869298644079460476),(1520,9408965512753745215647),(1521,139101174309023),(1522,38388006841633956350369812),(1523,1144001726661034110),(1524,257522661627167870579594543126),(1525,1026924081684324520),(1526,106115624304815),(1527,837762450564874376),(1528,1035920834034729094),(1529,14496882823),(1530,14496727175),(1531,1720444885033213983),(1532,959376134184804486),(1533,106115624206397),(1534,2535558723118196651330077731495958),(1535,123709958062287),(1536,123709555400911),(1537,1013430327178879133),(1538,118760745967749),(1539,564568365877355874538238672924),(1540,626466576952123676612821041328),(1541,8301917644260721098816),(1542,2535603290470878943056945564057636),(1543,14496743557),(1544,136352327729205),(1545,106115624198311),(1546,106115020087441),(1547,106115489849489),(1548,123709823844557),(1549,74959230559260181256659029),(1550,1711437685778645052),(1551,1040457421158785193),(1552,13134824931601100324932),(1553,38388007003775638906044445),(1554,4464580491881843671062),(1555,7379458805995399544860),(1556,7932901679850289528979),(1557,567608602120696846113410996416178353750022),(1558,4686036011203080994878),(1559,1116985624374280264),(1560,309514329740872988338164072470),(1561,125908041703600),(1562,139105000005820),(1563,572025877991956511),(1564,841874186793267153695102640210),(1565,38388006895683748747452445),(1567,76170628431721425426636885),(1568,972894631594852533),(1571,124807187701924),(1573,124806717800596),(1574,118211795779765),(1575,127008962543780),(1576,130856984846512),(1577,1067447680156934276),(1578,8302021240249378193558),(1579,117111478722729),(1580,7674638255618496987271),(1581,38388006873161902521286687),(1582,9408839397120100843670),(1583,12544240884268099248148),(1584,117658348609669),(1585,38388006850642804872568861),(1586,2251617368972795316747496375877660),(1587,314474552120375782775898505247),(1588,8117414159882394960005),(1589,118759403692165),(1590,13208332683068834390054),(1591,140203236270257),(1592,29319919527921814218211350),(1593,1013428676904665224),(1594,106114684649631),(1595,139101174472878),(1596,12544348966810663952413),(1597,1135011022027219100),(1598,1108016365720871110),(1599,7969952822021810364549),(1600,14093884498192089227295),(1601,77078097798422107887231133),(1602,76472712479359561232523328),(1603,1134993975838171159),(1604,12953493677),(1606,9298185943824139460677),(1607,7896021713497137275014),(1608,1032498818955718821412696924228),(1609,1040442026653720711),(1610,138550545711225),(1611,106115355779217),(1612,38388006895683750760792096),(1614,1531277205727518788),(1615,12987079838376621506589),(1616,1148557008100319422),(1617,77078171589914098054824056),(1619,1139548160584687804),(1620,9408812373322977894601),(1621,9335025395928628043977),(1622,8117540287063797440645),(1623,9150589481488032718968),(1624,981897982156210240),(1625,7674638254518985359493),(1626,12987070831177568526368),(1627,118761685688467),(1628,115758115495227372037423126),(1629,123709353525384),(1630,990910129817329812),(1631,7969961827575153287318),(1632,1711436584052031547),(1633,1711436584052023325),(1634,1720444884831576111),(1635,127005338443912),(1636,37480722203628425615786028),(1637,1139542110049312935),(1638,136903760986196),(1639,13208337187768912502791),(1640,9076798002144061571207),(1641,64080595611985658938466468),(1642,886471457437845056170932953120),(1643,869298644079050780),(1644,140203236393136),(1645,13134568226422474448964),(1646,210015244607582),(1647,1071983720075550921),(1648,1148544913740849353),(1649,37783396443450691880722449),(1650,99135754568059523376398344),(1651,108312969494662),(1652,9335165015761937146024),(1653,1116979029250982008),(1654,38388007003775639711367199),(1655,8117535783463230546077),(1656,1652857348336697348),(1657,1783486482179801134),(1658,1603340298196131908),(1659,1720444884026376251),(1660,106390084249006641368277023),(1661,140204712624301),(1662,140204712566957),(1663,8043748802220925706372),(1665,981902380337037398),(1666,9408947493957323702462),(1667,206716307038281),(1668,144294679032498808326202026140991415001134),(1669,9335169515514481582200),(1670,1148553159809441964),(1671,38386973832974677137661972),(1673,12987449133546267705376),(1674,8523368657784785150088),(1675,1117012568382709880),(1676,68916741670855888258367620),(1677,959376132037296262),(1679,7708157486397782161131526119137362),(1680,4612122917624860639254),(1681,1144031963700273247),(1682,9372080983420290474079),(1683,1139548157161939118),(1684,12101951378659562012680),(1685,38388006895683750760775712),(1686,38388006895682649101434911),(1687,106114214838407),(1688,8412697195593711812805),(1689,564566552341255224669725327508),(1690,1148548762367148230),(1692,122408425186410819356295234),(1694,12953534641),(1695,1148557006153883817),(1696,15101313225),(1698,7822288781492372094992),(1701,7969930301278451204229),(1702,68916741666347340694356100),(1703,1589821251701473300),(1704,68916741666351189388239046),(1706,29319919527918515347783700),(1707,140204712829133),(1708,936844940431990924),(1709,9408965512753543741599),(1710,959366238379032733),(1712,1148548762367180998),(1714,1067478469435760772),(1716,13208337187768711651407),(1717,1765480330611507246),(1719,1148547662855405744),(1720,22079807592),(1721,1035937876733272169),(1722,1148538315999994054),(1723,881501563393400308432514744324),(1724,990910679573217413),(1725,36573843403010711197311005),(1726,1540284404713824287),(1728,106390158035979087915786269),(1729,37782510954696409440813088),(1731,1013431976446255305),(1732,1013428677307343007),(1733,67102983763327300746215558),(1735,140203236311206),(1736,887312492832915590),(1737,96768365985937),(1738,8117540287063193264261),(1739,118760746164357),(1740,9335065929974743072916),(1741,9076798003793396162695),(1742,15237582629113283928146),(1743,950370032092782724),(1744,4990042280206309504225034221305990),(1745,972894631594459269),(1746,9076870067985174880457),(1747,314466089639728564460327542813),(1748,139103590695076),(1749,140202632143007),(1750,118757927223431),(1751,118757927297159),(1752,36573843403010710727557149),(1753,9408843892471847182400),(1755,140204712960188),(1756,9298059812248247607377),(1757,462801633109047799366691630839095225655302),(1758,1139514621720789020),(1759,8449581680390569533588),(1760,103372307873746072707457109),(1762,1013430876733325493),(1763,1540282755446382623),(1764,15385147560759206117436),(1765,29319845718422569682706454),(1766,1319590975911280644),(1767,3579082729299630088221),(1768,923334691171475592),(1770,140201625632927),(1771,959366236768223379),(1772,1148544913740783817),(1773,1031427680908943508),(1774,140204511650014),(1775,4990042282019735149658621567631494),(1777,12987079838376689066064),(1778,15839387824),(1779,136905774579814),(1780,8523368657784919343254),(1781,139104194502857),(1782,1139540462862344349),(1783,9408708771287342153758),(1784,139101174309021),(1785,972888031773245588),(1786,96768366002311),(1787,136904298381460),(1789,129756265054383),(1790,96218609942663),(1791,1139548159443722414),(1792,792726454291046533),(1793,117111478452360),(1794,1139528917520589001),(1795,12986944728737324982289),(1796,1116980128896811128),(1797,869298093988085919),(1800,31133566520765789206003734),(1801,117111478624404),(1802,37783433305411992103944221),(1803,1540340480276619286),(1804,12987079838376688615455),(1806,1121513419298078901),(1807,106114684666013),(1808,107598235323386772274618404),(1809,1139536614907257008),(1810,76473265962750964663812252),(1811,116010624778388),(1812,96768366002309),(1815,1031442526463664276),(1816,140204712976574),(1817,123709823836368),(1818,13023973340268137734226),(1819,103366241058949),(1821,8781690619463803961513),(1822,14093884498193632993367),(1824,999917878961668231),(1826,549710667369995835210221011076),(1827,1108012517094187174),(1828,1040455773166313607),(1829,19949194611138482535448580),(1831,3579082729299630366751),(1832,815244450481340432),(1833,972894081436418245),(1834,120960574890117),(1835,1035945575865442455),(1836,963883583378350217),(1837,118761551528117),(1838,14496718984),(1839,123709353427077),(1840,140204511649982),(1841,15385134050510213890067),(1842,92919269867653),(1843,1540282755446358035),(1844,972895731307405448),(1845,7969889742490103251078),(1847,1315079681447600149),(1848,118208171507848),(1849,623989487689483388551901577412),(1850,12544240880419607224340),(1851,54708505568571484302647369),(1852,14093884496543895789647),(1853,12618144960200965808201),(1854,14647106653327127003140),(1855,12986944723789992796192),(1857,8707894637619850805385),(1859,972894627567829125),(1860,954875284611965065),(1861,968384432145875092),(1862,12986944728738130272273),(1864,4665484110048257434146167604781192),(1865,1013428676904665284),(1866,1720444884832075841),(1867,9408830375071331418176),(1870,1148557006959190185),(1872,8276168942867201469388755357417534),(1873,1720444882952626235),(1874,140203236565190),(1875,139103590449316),(1877,1540278906820018195),(1878,140203236565158),(1883,7231934393003637768244),(1888,65894058146388948185825332),(1889,14905446628856175214636),(1890,981897982156111924),(1892,7084364957759631818816),(1895,106115020169373),(1896,139650057355385),(1897,15385039471619370270793),(1898,105565196853312),(1900,123708548612265),(1901,1148524020670898357),(1902,140200686035113),(1903,140200685994141),(1904,140200685936797),(1906,140203236130925),(1908,810728206269186169),(1909,125909249401001),(1910,1035923583149596809),(1911,77078355922227602391466014),(1912,77076142303931557990924340),(1913,125907236135081),(1914,1031430430224982185),(1915,140204712665257),(1916,9408974511706864222412),(1917,6641507992001781465140),(1918,9408979010355534749844),(1920,1148522920823586975),(1921,77078356052838589461323934),(1922,123708548628649),(1923,1540278906820042759),(1924,13134550211474074664996),(1927,1139540462862188701),(1928,138551351017593)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721147 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6c3638185125d 0x24840768b951236 0x24b2462cc3f104e 0x2632462c8c5104e) (w 0xc0c25f49e79762 0x9bc5a744bf8aa2 0xdac18d830b187b 0x3e44458c3f86d2)) (q (w 0x30fc25f888a9887 0x12fe2f982931886 0x2d9a61fcb3113cd 0x37dc0a880f100ba) (w 0xec41c2849f0a22 0x144661f8bfd024a 0x12fa43dc38510f5 0xa6c43d809d0dfe))) (q (q (w 0xec45fe81250a22 0x30fc2f5849f070a 0x286437080ec813b 0x23140318027013a) (w 0x18a43b3409d81da 0x1fbc55c88470526 0x2d1c3e589fd1036 0x3b4462849f0a86)) (q (w 0x19a403144bf813a 0x12fe04e804f097e 0x14465ca8b3112bd 0x20fc3f6884f0c51) (w 0x18a637288230f7a 0x3e44428baf06d5 0x229c2c6812d17ba 0xa6c3148969152e)))) (q (q (q (w 0x150c2f9849f0526 0x2745ca85110bd6 0x3b446284bf00c6 0x12fe1108c3c813b) (w 0x288a288cbb11315 0x1a7c3ee805d08ea 0xad2314ca05042e 0x19443a7860b03a6)) (q (w 0x31e418184210faa 0x99c31488ac8cd3 0xda470f8b4304de 0x18a614980f91116) (w 0xbcc0e98b6f1409 0x2d0c1b5862b115a 0x222a3b3c29b1c3e 0xec431487670cd2))) (q (q (w 0x127c5d8898d0536 0x1b840138a190526 0x18a636d86b31662 0x1b94334cbb1132d) (w 0x18a6288875b0c52 0x1a7c0a28475172d 0x22ec1378217025a 0x387c5a1836904ce)) (q (w 0x74c6c947678526 0x1d3c23f82b510ea 0x2cbc18187d50906 0xa6c3b3889901f2) (w 0x18c24f875b135a 0x231437085430526 0x2e544b4448381da 0x120c43dc75b0ecf))))) (q (q (q (q (w 0x18c31482b31662 0x13c04e80ed118a 0x9bc5628216813b 0x1edc70f836904ce) (w 0x27045c487dd112e 0xa4c59889ab0762 0x259c5d889950b16 0x2314031849f172a)) (q (w 0x3b458d809d01da 0x6c1f7409d813a 0xeac1bf8a368037 0x155c2b3882a81db) (w 0x3bdc5ed88b68907 0x20aa314c92b17c6 0x122c2f08d890aae 0x18a2462c9651432))) (q (q (w 0x288e013809d104e 0x264c4b28a190915 0x2b166f88894946f 0xe146174b6781f2) (w 0x1f6440d8b67097a 0x127c413892b1392 0x9c511809d00c6 0x36242d4882a96cf)) (q (w 0x24ac5f181a896df 0x2745b38b97904e 0x2cbc5624b67804e 0x127c4e487d91036) (w 0x18c413892b158b 0x2d9c5118027013a 0xcbe1978ec29447 0x1b34344834f16ed)))) (q (q (q (w 0x2745cb8a2296cf 0x23144c94a23804e 0x231451b8b6e918b 0x23164c989651432) (w 0x2bc418f827d153d 0x12f41bf8b5e946f 0x127c51b889501f2 0x206c0318a23133e)) (q (w 0x22dc09689c90fb2 0x209c314892b17c6 0x2d22511c027013a 0x4b451185330ad6) (w 0x24ac3148be3116e 0x2740318993104e 0xa646fd456b804e 0x3792189c313064e))) (q (q (w 0x197418987b10532 0x22dc0968ac48627 0xc7c4de854f0b16 0x16342e2431f9dc2) (w 0x15145f188b7064f 0x24ac18f889501f2 0x274031856b104e 0x1bac04b409d804e)) (q (w 0x4c409a87e4863f 0x206c4e881908ad7 0x1fa430d87d90dc6 0x17162f58385093e) (w 0x274415786e30321 0x3e444c41919036 0x16043378b06855f 0x1f644058b37162e)))))) (q (q (q (q (q (w 0x127c2f583850322 0x26e230dc3b10d8e 0x8e4189855f0ae6 0x17ac1c281909373) (w 0x248c6f8888c8323 0x1ef418f84b89447 0x166c002862111c2 0x2f041a081f7178a)) (q (w 0x1f6440d858b0536 0x2c9442987dd101e 0x3d41d8849f162a 0xc7e44d88a081eb) (w 0x283418985731909 0x14cc506431397c6 0xc7c09680f517ba 0x1ac42c5804f0626))) (q (q (w 0x1f640c88a230db6 0xec40318b89162a 0x3d415a4313893e 0x36a443b82f303a6) (w 0xc4c43f8be3186a 0x288c36d86b10d66 0x1f843ec874f0322 0x13c24f8b89162a)) (q (w 0x3d61d880630536 0x22620c8c1bf0ba1 0x1f6440d8b2f1372 0x24bc5f188bb140a) (w 0x127c36d86b10d8e 0x268c77089228627 0x24bc5f188ba863f 0x17162e2861b025a)))) (q (q (q (w 0x22bc2a280f9064d 0x248c18f8be3111a 0xec407a83130b8a 0x37c444740f580c6) (w 0x13643ec881b165e 0x2f8c39988b10b1a 0x18c24f80f5124a 0x2cbc61340f59662)) (q (w 0x163426c87d91036 0x246c5f188a7025a 0xc4e37e849f172a 0x1b8207ac06301ea) (w 0x36c615431f9432 0x166c3f087d90a7a 0xd0450287510bea 0x2f8c07c88ad025a))) (q (q (w 0x18c24f8bb11116 0x248206dc3b1009e 0x285c06d83279762 0x37c419340db81ea) (w 0x2cc44f380f501b6 0x1d6c33440db81ea 0x36e06680f501b6 0x217a07ac51311c9)) (q (w 0x1b476443279c0e 0x365c2b58151029a 0x25e1b780968a7b 0x136431282d10e49) (w 0x17163ec880b109e 0x2a4c2998b9914cd 0x206c0bb890d0632 0x191c24f858b0b8a))))) (q (q (q (q (w 0x26dc35886450c86 0x171636489a50d8e 0x1b6c2e28bb1131d 0x18c206dc0db124e) (w 0x19944e645c58cfa 0x223c0dd81868c37 0x22c43998af10682 0x257c4778be30526)) (q (w 0x379c2c586e10a26 0x199450746258d92 0x3d2323c71106c6 0x189431d86e10626) (w 0x29aa189c6db01b6 0x1b8407a83130aee 0x36c36a86250c76 0x18ec18f40f58db6))) (q (q (w 0x36c36a80f513ce 0x2aa207ac6db0d92 0x12dc4cc8313972a 0x2aa2312c6c90d66) (w 0x2422399c8ed0a26 0x288c1d885771712 0x144c363895d1346 0x1ccc2898aa90dc2)) (q (w 0x1acc25b86250dc2 0x2aa22bbc0f50db6 0x14443708a1907ba 0x1b5425b80f50aee) (w 0x246a07ac6db0d66 0x248a288c63b172a 0x36c25b85110626 0x3d436489250d66)))) (q (q (q (w 0xc7453740db8db6 0x182c01c81ed0746 0x3d62f7865d0c12 0x5220f6c5451129) (w 0x27447a431380da 0x1a62288c0db004e 0x31bc33d8e310c36 0x18ac07487e08aef)) (q (w 0xbcc63b89c901f2 0x2bc41b5812d112a 0x2f8c3148293116e 0x3a606d829b11ea) (w 0x2b7a30dc23d11e9 0x186c48846258106 0xe8a074c0db01d2 0x18a60f5861b94de))) (q (q (w 0xe5451484850d41 0x182c30486f11a7a 0x226e53482168e67 0x30d43d886b90e65) (w 0xb5c07447338cba 0x1a26344862e91c3 0x226a4dcca6d0199 0xc645aa89010106)) (q (w 0x3344dc831d061a 0x8f447749e791c2 0x238647089e71216 0x18a2477c083042d) (w 0x3d430586090632 0x35cc47685ef0cba 0x79430d860881eb 0x186e2f78da90cba))))))) (q (q (q (q (q (q (w 0xf7431f8a6d01e9 0x37d41eb4629896e 0x19fc34f8e3b08be 0xc745aa829318ee) (w 0x281626889e7861a 0x2814506c2d71215 0x18fc07a86290632 0x144425b88e107ba)) (q (w 0x79462740f581d2 0x281430d4511873a 0xf7431f88f11336 0x26bc4d2802711c2) (w 0x3d606d84b701ea 0x22542a2849f1b9d 0x22dc617829315e2 0x186e06d88f517c6))) (q (q (w 0x18a6472873311d9 0x23864538733115d 0x9c31c8a6d0c51 0x1a62314c0f50c36) (w 0x186a472c89b04d6 0x29a447248ed85ae 0x2374505808318ee 0xc3437e88ed1202)) (q (w 0x9c31c86290632 0x267a30dc0f50c36 0x18f401346299726 0x3d430d80e911cb) (w 0x3400887c681d3 0x19fc63b40f58026 0x1ec469e461b8d32 0x12060f184808f63)))) (q (q (q (w 0x36c0748ed51255 0xf0e1e185c491db 0x1b341148b550d11 0x2a7c3cd84048b8b) (w 0x7fc64986310d26 0x45408287e50796 0x237c0418cc70fa6 0x23b431c89250be6)) (q (w 0x24ac013863f1236 0x331a344c0e901b6 0xa0471d869f07f6 0x2c3418883230cfe) (w 0x246c46f88ed0d12 0x9c31c89250c7e 0xc8e07480db1256 0x1a8466583fd17dd))) (q (q (w 0x18f4140891b0d32 0x30d44928b0d0622 0x3a9c30586b90bde 0x248c32e88df03c6) (w 0x3a449580270646 0x8a206dc8ed01b6 0xd3411440e98cca 0x1a261438bcc8647)) (q (w 0x1a62476c67d1b49 0x3c02135c26b04be 0x43c5b448f1869a 0x269e27d89a6940b) (w 0x39a2511c5b718b9 0xdcc5844a2989f2 0x23662e088d886e7 0x392a39bc04f0e6d))))) (q (q (q (q (w 0x1bf475b4a6f809e 0x1aee5ae86ba9527 0xd1254fc50f15b1 0xdd41dd43458382) (w 0xeee35b8a8286eb 0x30222fac12f0be9 0xd2c6414a839c46 0xdc61b88ea0958b)) (q (w 0x29a0bdc41902f5 0x143c0b040a7836e 0xdbe1b7838682c3 0x2c5a1c3c325164d) (w 0x19141ba4ad98c76 0xdc666e837086eb 0x2aa20bdc11102f5 0x349a322c6db0d66))) (q (q (w 0x2a744424aa9869a 0x221254ec5330a8a 0x343c4474b099a1e 0x369c4464b17931a) (w 0x7625a4c49f1316 0x1bcc0744b5f9b9a 0x1a7a074c7130e2e 0x36a5b4c4850d0a)) (q (w 0x29ac3704b6f85aa 0x1e145844a6b96de 0x21ec18f80db172a 0x33d4413431f94d6) (w 0x1d1431d882690f7 0xb545944745936e 0x201443d80db0c76 0x127c1c28e750fa2)))) (q (q (q (w 0xb544844a6b81b6 0xf7406d84b70c8a 0x29ae066831f14d6 0x1d164d1874501b5) (w 0x74c0af8b31162d 0x19dc10d8cc90c02 0x173c2a08753102e 0x1c8c1d683e30d46)) (q (w 0x2c545658cdd14c2 0x27f41c286fd0b16 0x206c3f787d1100a 0x13c06d83350c76) (w 0x127c73a87cb13b2 0x86c598898c8437 0xf745b587450c76 0x201443d875b096e))) (q (q (w 0x127c1c28e750fa2 0x2cc44cc421b81b6 0xec43c28b488c03 0x2dac3a2821b0c02) (w 0x36c3ad84b707ba 0x33418f8a6b1762 0xc7e2d484588437 0x1a0410e80a30e61)) (q (w 0x36c16a89108147 0x3b622d4c21b08b3 0x3b624f8f0501da 0x22da300c21b11e9) (w 0x26f407684550b3e 0x37f44a640ed87ba 0xc9408d8b270fa6 0x343c44a81110f0b)))))) (q (q (q (q (q (w 0x180404180ed1326 0x86c4de85a901b6 0x16cc32788b681db 0x1f2c44a89d913fa) (w 0x2e4c4cf8e751a1e 0x127c25b84d111ea 0x36c07689650b52 0x16ce10d89bd1326)) (q (w 0x5ec43dcbad0fa5 0x20ac2438ae30cfa 0x30c2b38557063e 0x49409689a9116e) (w 0x267c1c2863b14e2 0x36c41386fd1726 0x16cc06680c3935e 0x86c4de80ed12ca))) (q (q (w 0xbc469340ed8b52 0x2aa4718417b961a 0x5ea178c6ef16ce 0x1adc4a685271bfa) (w 0x356c08281151056 0x20c41980a30076 0x1bbc09688b716c6 0x28e47a8e9d19fa)) (q (w 0x2e4c4d4863b133d 0x5ee09688b705e2 0x28a178cca714b9 0x3b42d480db06ae) (w 0x3b6218fc21b12ca 0x28640b2c165077a 0x2e4c02d8993118a 0x26bc25b84d10ec6)))) (q (q (q (w 0x3b42d4831f12ca 0xc7e10d80db0c02 0x267c4c9877d1751 0xc7c0bd8b93040e) (w 0x3b43778601104e 0x86c4d780db0b52 0x86e0b381ae81db 0x58676c83bd02c1)) (q (w 0x26620b2c45b02c9 0x174c1d887ef1da6 0x1a3218fc49f149a 0x24022d4c5c3069e) (w 0xd4a2d9c88501f2 0x4c7604347868e 0xd4e2d885a71086 0x1914594863b1211))) (q (q (w 0x2dbc48680631202 0x180606684b7172a 0xf541ce806f06ed 0x35321eac9431106) (w 0x183c0f082a11cae 0x2e9c041845b029e 0x27f456e42a18a26 0x36040e287ed16ea)) (q (w 0x1ac455b8a9d110a 0x127c59886db12be 0x18c19a858b01b6 0xa844ad896115d6) (w 0x33415584b709a2 0x36c30080ed01e2 0x7142a2831e8543 0x116e31d8062863f))))) (q (q (q (q (w 0xc7c448888f111a 0x116c4c5431f8b16 0x2adc18f898f187e 0x2dac1558b310db6) (w 0x2dac3a284b707ba 0x33430084b70eb6 0x2ec415083dd01b6 0x16a18fc4590543)) (q (w 0x36c1ab80a30ec6 0x25944d783d51326 0x3c4066831f0542 0xe2c1b8405b81da) (w 0x27f409784b90e86 0x1fb45ba868f1036 0x36040e285450fde 0x1e1444a80f701e6))) (q (q (w 0x26f42c58083066a 0x127c1ea899f00b6 0x36c4a580ed01e2 0xa844b28993019a) (w 0x2c343e9405b863e 0xe1c08d8a908147 0x225208dc3250f0a 0x2e4c4cf811b1386)) (q (w 0x36c07680f1093e 0x244402d8993019a 0x18a2076c2a116de 0x1bbc0bd877d1752) (w 0x2dbc48880ed137a 0x264c4d780cd013a 0x58202dc05b0542 0x259422a8a1902ca)))) (q (q (q (w 0x26f2076cb930b96 0x12dc02d80ed0186 0xa8418f80cd09a2 0x30c0bd82068187) (w 0x36c25b84d101da 0x16c4d780cd013a 0xde202dc2a1063e 0x8942e2409d8796)) (q (w 0x18e44d640c38532 0x18e448540ed9346 0xb6406d411b9212 0x186426b40db80b6) (w 0x596088886c82c3 0x5ee0418cc70145 0x81e31f863912bd 0x81c4ae863d1331))) (q (q (w 0x331c72c8e3a840f 0xdf214cc2270cfe 0xa860088013001a 0x2e1218fc1351361) (w 0xeac6944371895a 0x156c2b687ae87ab 0x116601a84ce88ab 0x476047811d033d)) (q (w 0x844714824503e1 0x156c2b6882a88b7 0x180613082288b8b 0x183e2f781e516f5) (w 0x165425286eb0a3d 0x42e0858b7c8a3f 0xe7c008801306ed 0xdec266439f8742)))))))) (q (q (q (q (q (q (q (w 0x440068d310026 0x23fc22b8cf28743 0x273a30cc4dd14a6 0x186452984d904b6) (w 0x3b1230cc9d913fa 0x32a314c55b0ada 0x32e1d28033005a 0xe962ca84a509b1)) (q (w 0x2a422cac4a71ccd 0xddc4a2468d80ee 0x44006801306f6 0x179c0e786670922) (w 0x199e283856303a2 0x31da3a2c78b103d 0x1d8e1b4836b04ce 0x19741cc82431b7d))) (q (q (w 0x156c25584c68487 0x287c54287308efb 0x355c3d784550b76 0x174222ac34b1baa) (w 0x181e299870d0c0e 0x156c38688a30b8d 0x20c57745c78e62 0x1a6432e845a8f0b)) (q (w 0x11fc4af481f96aa 0xe24678483390de 0x28416381a69087 0x7cc3f082730eea) (w 0x4b41d88e1109ba 0xb1e77b88dc84e7 0x34fc67448918632 0x30d44e6846d058e)))) (q (q (q (w 0x199450f855b0dde 0x13442e5889114ba 0x23e42e582b6858f 0x291c510446d922a) (w 0x2ddc2e382730d6a 0xa0434180db09a2 0x9ce58688a111be 0x194433c88430bf5)) (q (w 0x6944fa845d02ae 0x1ffc3ba8607034e 0x80c0fb87e10fda 0xec470884dd163e) (w 0x17ac09681bb0b1a 0x694477891a834b 0xa04139832d04ce 0x245c2e5863911be))) (q (q (w 0x47c43f81bb0b1a 0x2c34341824f1142 0xa0446f41a591f6 0x69e34184d10b8e) (w 0x19740d382610d31 0x1bf40d289231d2e 0x23ec58686830b96 0x331c0418298834b)) (q (w 0x377446f8e3b08ce 0x2c3434181a5124a 0x1bbc67e84d10622 0x46453341a591f6) (w 0x118408c887a834f 0x1a0446f81a7160e 0x23ec50f855b1962 0x36aa0d2c1a51aae))))) (q (q (q (q (w 0xc3476282290b76 0xd2c6ea8319063a 0x3b1469f8454834f 0x37540d38a1f0ab6) (w 0xaea0d3c34b1aae 0x191c50786bd03b6 0x80e18c8293151a 0x349c658834d1ba9)) (q (w 0x884111835484c3 0xc744e681cc84e7 0xc363788238839b 0x37721a6c441099d) (w 0x170c6d544418b4e 0x117616b890688ab 0x2702074cc7701d1 0xb5449745c3894a))) (q (q (w 0x13343ce81988b8f 0x191e2848caa8c0f 0x1a2c10083d10c6d 0x1a2e1428c7687a3) (w 0xc8a0d3c1a7058d 0x273a163cdd508aa 0x24a441289c105a2 0x11e42a485d88647)) (q (w 0x52c2568d9e88ab 0x36cc01d479d8992 0x355c1558a2d034a 0x36cc6d582609087) (w 0x1bbc42181a50ab6 0x98615581a71aae 0x1e762848e550f39 0x133c09a813106ed)))) (q (q (q (w 0x1e7672a85090f3a 0x187a0d5c2e50355 0x1940a4461f9b7a 0x133425687ea9087) (w 0x23c06780cb00ca 0xa1c6ac80af0126 0x21d42b881130122 0xe82048c8991176)) (q (w 0x21d404884930912 0x175c45d81c70f3a 0x226408985710e36 0x59c3ce86068197) (w 0x32c45d84130956 0x226408985710e36 0x59e166871c8197 0xa1e34f867f01d1))) (q (q (w 0xb364fe89d90645 0x174c23a8533050d 0x69c23642878bae 0x6960d2892e8647) (w 0x71c06584750121 0xbb2048c92f038a 0x23ec42f856b0232 0x70c5aa87911142)) (q (w 0x21fc1108227124a 0x46408f80a3059a 0x2502065c0cd11f6 0x4f448d8a470732) (w 0x14244a042cd8cba 0xc8c0d243a18732 0x1b5c41689fd0c9e 0x69616c82d70342)))))) (q (q (q (q (q (w 0xc8e15b8be3113d 0x28c236c0af171d 0x23ec450885f0232 0xadc49140a38646) (w 0x11d423f80a28c0f 0x27643f981a50bae 0xb6436b882d106e 0x28e06685cb05ae)) (q (w 0x32c47d82610121 0x28c1ee81a50646 0x1fcc41689d905ae 0x33416c86d7106e) (w 0xc8c47d40918b96 0x15c451b40cb9726 0x187c6ed88fb10fa 0x36c06581bb14ca))) (q (q (w 0x33416b82d90b96 0x53a048c0910146 0x20c72a81190ad6 0x246c52388a111f6) (w 0x397409a87fc8147 0x286c0418e5502a2 0x28c15b8901113e 0x1fcc2e98533034a)) (q (w 0x36c416883713b2 0xb5c04880cd0b96 0xadc48d40a385b2 0x28c36b40cb9202) (w 0x6962848df28147 0x227a130c1251849 0x29943fe81bb026a 0x54472e8119022e)))) (q (q (q (w 0x32c28480831c26 0x15ae2e582d705b2 0x33406d80910146 0xadc77789148123) (w 0x228408c8efc8147 0xb5c05188fb125e 0x162c2c080cd0b96 0x2692048c0910b1a)) (q (w 0x35aa051c64315b2 0x2b64636875304b2 0xb64048471b8146 0xfac00e83908123) (w 0x129c755439187e2 0x740308757000e 0xec44c883eb07e2 0xb5c0d34007809e))) (q (q (w 0x46c23a82cc803b 0xd0409682d715ce 0x18f430980cd01b6 0x9ac57740618122) (w 0x229c32e8c770106 0x2f8c03088af11c2 0x24431e8639019a 0x42030c01d1da2)) (q (w 0x121424687e50efa 0xb344658399022e 0x291c491891b0486 0x18e406680db00c2) (w 0xc8a030c0910c7a 0x3342e5864f05ae 0x1fb44ec89fd1da2 0x2f8c6918a0d050e))))) (q (q (q (q (w 0x69e06684d10526 0x101a121c2d70195 0x20c4658399013a 0x69a04ec60f0a12) (w 0x248a00ec061003a 0x7476a40618c7e 0x10ec21b8608803b 0x7616c801c834f)) (q (w 0xb64143cb930c0d 0x24431c80cd0b96 0x2492191c01d059b 0x4640bd43f1856e) (w 0x18fc1f880cb8196 0x24406685cb050e 0xb64191801d0556 0xa4c3b18784803b))) (q (q (w 0x249431c892282f7 0x24416b811a8647 0x172c31e8242894f 0x32c2121c091019a) (w 0x5ec323877d090a 0x1afc1cc85090742 0x283412183990c12 0x5ee06684a70cba)) (q (w 0x172c0bd82cd07e1 0x18fc48d417b819a 0xb5c4a342439246 0x15aa1f8c091059b) (w 0x33406d83f107ba 0x18fc065401d803a 0x32e2e582ab050e 0x3b5414989e706d5)))) (q (q (q (w 0x32c268801d013a 0xb640bd80cd0122 0x24631f888c803b 0x32e492863d1235) (w 0x5ee4d6863d12d1 0xa1e485863d1201 0x11721f8c4ab0f99 0x33400e8921056e)) (q (w 0x113200ec2d90cce 0x1234006444d820e 0xa441b0445d890a 0x18bc02c83d6894f) (w 0x1ac3fd456b8c5a 0x7140e388568c0f 0x1bb419d87208c8f 0x177429385748eaf))) (q (q (w 0x3440cf81970872 0x1df603c8e86833f 0xe1462f8aaf19b5 0x1e761c28cf48f23) (w 0xdda42bc67d18f9 0x10cc046487b8c9a 0x10ce0e385d6811b 0x1dce19f81f50ee5)) (q (w 0x34f2448c59f1b8d 0x27bc63a88a38612 0x2d0438348c59912 0x16c60d89ba8e0f) (w 0x237e1338c1280b7 0x247a470c5570bc1 0x2ec44c248ef85b2 0x245e16c891c91ff))))))) (q (q (q (q (q (q (w 0x1c5e332831d0e2d 0x250e48180db1209 0x336a473c01d11cd 0x16ac6c34945870a) (w 0x122c3d7895d89f6 0xddc67f8e928f5f 0x13ec0088013001a 0x340c06d89749323)) (q (w 0x139c35f863692eb 0x315400946378da2 0x2e94091814107b2 0x13fc3338217103e) (w 0x237c1138221047a 0x9f41b4826f15e2 0x12447194141819a 0x5060a08567103f))) (q (q (w 0x2fd40998ee91299 0x2e3427f8141029a 0x2d120a0c0cd047a 0x9f446f81411c02) (w 0x23820a0c0cd09fe 0x31dc536423d8b4a 0x13fc60080cd0282 0x238613e820e8283)) (q (w 0x13fc11e87af0281 0x122c0068cff1e0a 0x5044ae84ff047a 0x83e10780cc8283) (w 0x57638786b102b9 0xfc2245c06f0199 0xf346b043f18aba 0x18c53246878d0e)))) (q (q (q (w 0x28523d7c90d120a 0x1fc480495d8dae 0xc74507407f90ba 0x3a9402c8eac934b) (w 0x270e0b683289363 0x152c3f18cef0029 0x247a4f3c5330a86 0xc2c1b249f5804e)) (q (w 0x181e03b8606941b 0x28b606d801d12d9 0x28de2de85b71d89 0x14042008ae910f5) (w 0x21ee1e386d1010a 0x2986482801d1285 0x1f92535c4ff0bc9 0xb444124a7185b2))) (q (q (w 0xebe1d783ea85a3 0x11ac0d64a859ad2 0x2532548c4e91b16 0x117c1ec4a9d85ae) (w 0x287650e851c9553 0x173a535c5ad14d5 0xcec67b4aaf9a9e 0x2b8e2b284ce95bb)) (q (w 0x1f5e2a888310fad 0x2b1e27f8137158d 0x39ca1efc3df0bf5 0x141c5714ae78a16) (w 0x1bdc0618d6095c7 0x377433d86b90dea 0x2ba635284da8187 0xaf2575c1170995))))) (q (q (q (q (w 0x4440a44b098232 0x2c5e2a8889c962b 0xad435386ad16ad 0x150c4df46a78e96) (w 0x27443e084b88d5b 0x19c569474b9036 0x11e42a385d880cf 0x215e1e688568f83)) (q (w 0x32222cc03908b1 0x5f2064c0d108ca 0x11340a64ad38b72 0x54a226cbe702a2) (w 0xae22681170056 0x2dfa226c2ef1379 0x283a594c58908ee 0x305c14883690482))) (q (q (w 0x1136226897a9683 0x2d2622682d714fd 0x5325abc2d90899 0x13e426580391736) (w 0xe64bd8b490952 0x13b42908467073d 0x119e36884a9072e 0x2d262b7855d0019)) (q (w 0x3b425b3c5611831 0xd45a24b6f856e 0x2fd431a813e96eb 0x29fc62b81e3029a) (w 0x141c01582d7122a 0xe4226897b16de 0xae47c8b57125e 0xe642d893501c5)))) (q (q (q (w 0x2baa09fc3c71d25 0x1574264444d8736 0x24d60898ae291f3 0x29fe256810d0991) (w 0x3912571cef50901 0xb449f45af8b5e 0x24d45fa81530992 0x10642bd45658aca)) (q (w 0x162c6954935881e 0x33fc1e0800c927f 0x118421c8ec495d7 0x8840f84b578a42) (w 0x2dde2aa8ec496df 0x332138c2710179 0x2df60a98b7b80ee 0x1ff25c4c06b11b9))) (q (q (w 0x8a25c9c1390266 0x4dc44f4b9784de 0x2e9e3f988069737 0x244c26882ef1285) (w 0x2ea62448ec49287 0x250e4a18b8d1209 0x3b142b9866302b9 0x15ce58c84e90b7e)) (q (w 0x2c6624384911d89 0x300441a89db0bc1 0x179c2d28b18906b 0x9245cb49db8bc2) (w 0x2e5e17186a10d3e 0x276c6008b6716ed 0xf7c5084b7789e6 0x20fc42288091006)))))) (q (q (q (q (q (w 0xbbc48143df8bd6 0x1b6c3658905030a 0x24444a18bb1120e 0x2eb602582048d97) (w 0x2ac25d7c1d31c41 0x2ce2365c9110d96 0x2e544804ab18b02 0x150c24f8d54979b)) (q (w 0x24443658bcc97b7 0x2c4658885ce8d97 0x124c7624bcd8a86 0x27bc142830a8927) (w 0x12346194bdd9686 0xa1463b87b097df 0x1ebe3d781488f63 0x1b125fec2a701dd))) (q (q (w 0x37407084eb0a52 0x119c07386c481bb 0x37426484cb0a4a 0x3762f786d10952) (w 0x38a070c6d110ad 0x3b141cf84678cbe 0x183c3fe80dd01c2 0xa1c2f788dd1c92)) (q (w 0x1bc77d84e881bb 0x10042038b5700f6 0x2ef434a821880df 0x3b14465841d03ca) (w 0xf24467848d07f6 0xe6471780c700de 0x1be06e88dd0742 0x2e4a063c0831a29)))) (q (q (q (w 0x31c5ab80dd9caa 0x46c46e87c905be 0x13e4254806f128e 0x31e51b89f880df) (w 0xb7e6ba8d9b07b1 0x240a138c47104e1 0x13fc2838905004e 0xf6603e88dc873f)) (q (w 0x21721fdc1c711f5 0x13e427344718912 0x140447945298952 0x39234ac1bf113e) (w 0x31f242bca610282 0x233e14389470da2 0x2372238c1c708e1 0x11c4479c8fb17c6))) (q (q (w 0x233c29984750dba 0x2984231845f090a 0x11c4563890688e3 0xe3a238ca6108be) (w 0x233c29984750b26 0x215c483845f090a 0x2c1a1c7ca6108c6 0xe3c48a88cf8d9e)) (q (w 0xe3e5ab8a6108c6 0xe3e1c78471113d 0x283c63b86651c49 0x4dc0d681af015e) (w 0x71444f885d11f6 0x11d436e81bb0386 0x149c5308b570a66 0x10e4762855f10fa))))) (q (q (q (q (w 0xe3c5db89070c52 0xf1c0f2811a815f 0x140427584e71726 0x81432e826a88e3) (w 0x267423886d10236 0xa4c04187850432 0x394530850111ba 0x10e4762852316ae)) (q (w 0x2372135c0af071e 0xa1c4a3865d0072 0x10e4057826b0073 0x29ba057c38f0c52) (w 0x135c4e480230086 0x206c4ec84bb0972 0x162c2e787ef0fda 0xa9c1144043893e))) (q (q (w 0x1ff4779810301de 0x2ac46e8e650746 0x6b4136849b128e 0x4dc5ab8527035e) (w 0x227c0bf8043120a 0x14cc48984751646 0x15d420c8523120e 0x2bc2bc89030872)) (q (w 0x297c24b8a9081df 0x227c09b80ef0a02 0x11d40218b23120a 0x241c4898b570a66) (w 0x10e42ba817f0a4e 0x10e48180af0af2 0x3be75289b107ad 0x2452135c287128e)))) (q (q (q (w 0x15e4021826384c6 0x3bcc1954043815e 0xdac729836905c6 0xe3e47d88dd0526) (w 0x10e44a38b190ab2 0xb6402185dd015e 0x2c62021c043092a 0x135e02184718aaa)) (q (w 0x227c0b183430361 0xb6459187fd11f6 0x18c471d891503fe 0x118c22f84651d4a) (w 0x14cc23a8ec50af6 0x2bc489843916ae 0x17bc77584d7120e 0xa1c02188dd0c1e))) (q (q (w 0x129c47d41b1928e 0x1c8416c82f3065a 0x1fb44ef89fd0e0a 0x1b942c585cf0fde) (w 0x1064135849b122a 0x14cc23a88dd0362 0x241c05789130872 0x10c037890509ae)) (q (w 0x101c0838d1a8363 0x12dc50d80830996 0x54a135c4ab07ba 0x6c426183fd098a) (w 0x274426826b0086 0x27646e80430362 0x9ac3c28059080d 0xf7425b8a1b0106))))))))) (q (q (q (q (q (q (q (q (w 0x46c07288dd0732 0x10e0d88043013a 0x6c402184851d89 0x1b4429440438872) (w 0xfac1c78b50813b 0xbec1d588370f72 0x2bcc36884e70dae 0x37740138915120a)) (q (w 0x14942ac85231206 0x125458c89010aaa 0x2d5c29984750bba 0x10c05789130872) (w 0x9ae6ee89148363 0x5f409b889f1646 0x40c087841c85f7 0x6b41e980c5032e))) (q (q (w 0x164c44f813709e2 0xbcc41b87f30b9e 0x149c3688af30dae 0x244c02189070a46) (w 0x126c23a853316ae 0x15e421c85750832 0x149413581b1015e 0x2bc21c81b10aea)) (q (w 0x1a5436e426b96ae 0x9ac24b83c710ba 0x10c5ab853308ea 0xbea135c1b1120e) (w 0x1b44299852509f2 0x3b1422f852885f7 0x10e45ab847505f6 0x2bc48981b1120e)))) (q (q (q (w 0x3772135c26b0da2 0xfec42e42fb8a4a 0x3b142bd8489158a 0x162c48a86cd05f6) (w 0x227c41b87f30b9e 0x24143d486d70dba 0x2d5c299847504d6 0x6c448380430872)) (q (w 0x1e1447d41b1815e 0x7cc5ce88dd05ea 0x24244668a110ca6 0x2cac32882350c12) (w 0x20bc41689df1012 0x24543598af30dae 0x140447e80c702fa 0x6fc36e426b8a2e))) (q (q (w 0x125c24a885d120e 0xbee09b889f08ea 0x2bac1fa852304d6 0x10e45ab85330756) (w 0x242c02180af1226 0xbec274426b8362 0x10c5ab850104d6 0x2ac0d6426b8a66)) (q (w 0x130202bcaa900ae 0x67c3a980f10702 0x9b4062858f0616 0x6b40d784e9122a) (w 0x4dc02b87771446 0x243447e889f0392 0x24040d88b570a66 0x9ac05783d9017e))))) (q (q (q (q (w 0x5fc1ab85270a2e 0x2452055c55d1206 0x3b1405585931dbe 0x2ae14b84390912) (w 0x227c09b805709d1 0x21f42bc81bb09f2 0x9ac0d880af16ae 0x2ac07240578b96)) (q (w 0x1224762852700ae 0x173c417881b0872 0x1b7436b88370fe6 0x15e29984750086) (w 0x15d409b84f909d1 0x6fc20c845f113e 0x1b7402b885d0936 0x2d5c29984750b96))) (q (q (w 0x9ac02180af0872 0x2aa45d2804680af 0x3902023cac7026e 0xe3c48440ab974a) (w 0x1c7c1828b9d11aa 0x24543728af30682 0xb640558aa91aea 0x10e447e8047113e)) (q (w 0x145c41689fd04d6 0x2ddc4818b190a4e 0x177441a887d1986 0x277c02b890716ae) (w 0x242c02186d7105e 0x14cc05789130362 0x15e4f589d6808f 0x217443e83f11751)))) (q (q (q (w 0x1ea40e381c5113e 0x10e429984750dba 0x11c48280271206 0x1a4c1b440ab8086) (w 0x227c47d834b0e62 0x11c448387a90156 0x240c5ab853308ea 0x10c0238905004e)) (q (w 0x378c23889068157 0x245436b88370fe6 0x241401389030156 0x14cc23a8043008e) (w 0x118c22f80568087 0x15e13b878a808f 0x2442055c0430d95 0x2fe4a180af85b2))) (q (q (w 0x13a2062c3a10199 0x6c62c085931736 0x37426383fd02a1 0x102427a84a90156) (w 0x29d42ff40dd8106 0x14cc263837f0bf6 0x175c2e98a9908a2 0x12a4037887d0376)) (q (w 0x242447e84f91542 0x204a0e4c91314c2 0x9ae664865b0cea 0x173c4818893120d) (w 0x298421584250716 0xdfc48989431222 0x11d44a088dc84ef 0x2e4c1e48e6a85f7)))))) (q (q (q (q (q (w 0x1fc50284970806 0x6fc43e861f10ba 0x175c29985450382 0x298428082fb0b9e) (w 0x1b5c41b87f31226 0xbee4e389431222 0x314416c829311f5 0xe1417d890711ba)) (q (w 0xd04391866f16a2 0x17cc4e389431222 0x72448342fb86fe 0x1bac35187231126) (w 0x244453083410e42 0x27444e389131286 0x72641b87f3105e 0xdfc0e482fb1205))) (q (q (w 0x271c4a189110dae 0x8cc13541c98be6 0x23f40e485fb0bfe 0x1a8c3918757121a) (w 0x27441a087210dd6 0x250c48886d7105e 0x158c38741c9938e 0x10a421885cf120e)) (q (w 0x9dc48185fb0ca2 0x244c4e781c904aa 0xd0439086a30dc6 0x1fcc41789d11036) (w 0x250c48886d7106e 0x2aec47d41c9938e 0x21420382d919ce 0x29841e385010106)))) (q (q (q (w 0x213437e89431222 0x9ae378823911ba 0x117213bcc770e65 0x10246a680ab04d6) (w 0x237403785010106 0x244408d8a61078e 0x3b12037c6fd1286 0x1a845b480ab061a)) (q (w 0x1ec408dc27717de 0x2444072806f0cba 0x3b12037c6fd1286 0x2fa135c5b90b7e) (w 0x4ec3fe40bf8dfa 0xa4c05f88fa8277 0x46c47d427791ba 0x46e32e8277017e))) (q (q (w 0x101a13bc13702a1 0x381406342fb99ce 0x244453084a909ea 0x367a063c6fd1286) (w 0x157c389407980f2 0x20b44fe81c8861b 0x46c484806f0dae 0xd0e08387fc8393)) (q (w 0x3b121c5c6291af1 0x2304072438f8162 0x13ec5db85de8743 0x24445308907092a) (w 0x2b321ecc6fd1286 0x38142638aeb01be 0x29841e489030952 0x37e37e89431222))))) (q (q (q (q (w 0x32f21fac0bf11e5 0x240c29984f501be 0x227a06fcb710ba6 0x24442c083f50392) (w 0x20421fdc6fd1286 0x37ac3378a1102e6 0xeac08d890900de 0x244453083c71216)) (q (w 0x21f20b9c6fd1286 0x240c0df81730742 0x16b451b80c7120e 0x160427283fb122a) (w 0x1bf44a1891114c2 0x31e1fa889f10ba 0x2b2c5ce8d09088d 0xce419e8a990bae))) (q (q (w 0x96446789150b26 0x284466a86270cde 0x274440489fd0fe6 0x20bc41688370f4a) (w 0x243447e86d71072 0x17ac1d5806f07ba 0x46c48483c71216 0xf0406383d9037e)) (q (w 0x1bf44a1891114c2 0x5ce42e83f5113e 0x230457586f10619 0x2444530817f0c3e) (w 0x5cc47d86fd1286 0x24542c980de82e7 0x1fcc508866f119e 0x1b5c41688371012)))) (q (q (q (w 0xeac08d890900de 0xf640df83c71216 0x244453083c1018e 0xfd444f86fd1286) (w 0x31e0b9887d10ba 0x84a06fc13d11b9 0xa54040869b15b6 0x189c33781f311ba)) (q (w 0x20b44e888091422 0xeac03786d7105e 0x29841e3890b0bd6 0x242437e89431222) (w 0x20606384970236 0x241c0408f050199 0x3b1421f8400818f 0x10c53080811aea))) (q (q (w 0x140437e89431222 0x1bf44a1891114c2 0x233c650826f1bfe 0x244448a86ef14c2) (w 0x21f2021c6fd1286 0x174c5b885331e1e 0x99436b88370fe6 0x123403786a11bd6)) (q (w 0x298470289030cc6 0x1bf44a18911018e 0x198c06f88fb0382 0x170451b889f091a) (w 0x298448a80430b02 0x31c37e89431222 0x37e28081b08087 0x16e42748a5f0275))))))) (q (q (q (q (q (q (w 0x24440e480428277 0x9aa0b9c6fd1286 0x2984274815d0cc6 0x20437e89431222) (w 0x244409b8a6082bb 0x5cc44f86fd1286 0x2dc40e1885c8363 0x15cc135887d00ea)) (q (w 0x20453081b109d2 0x31c36b88370fe6 0x1bf44a1891100de 0xe2a03ac173113e) (w 0x298403a89030952 0x1d637e89431222 0x52c201879b02b9 0x2dc40e1807f026e))) (q (q (w 0x3814460890310fa 0x1d409d8ec5091a 0xf745308173113e 0x1fcc05f88fb0102) (w 0x1bc06386d7106e 0x1bf44a189110236 0x250c4888a610a02 0x31c02180df0dfa)) (q (w 0x250c4888a610102 0x3746a840438dfa 0x1214207808111ba 0x2984021811b0a02) (w 0x10e37e89431222 0x1be34085bd119d 0x1e2a03ac38116d9 0x37b437688fb066e)))) (q (q (q (w 0x115c43e87230e3a 0x173c1f585330a8a 0x196c2c78477102a 0x240448688fd1992) (w 0x20632886fd0086 0xfac010803f16bd 0x235c25184c107e6 0x8cc04082550a82)) (q (w 0x274447e8e210bf6 0x1fcc3dc882d13fa 0x20bc40d8c9d106e 0x10c480863f0dae) (w 0xfe37e89431222 0xfac2e681670e41 0x205c07e8003077e 0x1efc3a987610f56))) (q (q (w 0x115c1f540038e8e 0x2062c784770e3a 0x400c83bf07dd 0x2043df80030f56) (w 0x1d45a38e750a8a 0xfc35186a90bd6 0x243447e8b51193a 0x20bc40d8a6109a2)) (q (w 0x20dc3dc882d13fa 0x2404484863f0dae 0x1bf44a189110086 0x163c23b85ce8003) (w 0x1c04632851c8007 0x20b416e89df13fa 0x1b5c6168af3105e 0xa1c1cf40198dca))))) (q (q (q (q (w 0x1b2c4838afb17e6 0x387a01fc05503fe 0x11d400340758526 0x33c4ec88090f72) (w 0x217441688370522 0xa1c4898ce30dae 0x142450d890514c2 0x5fc09184b709f2)) (q (w 0x242c0288009001e 0x52401f86cb03fe 0xfe5f9805500d6 0x7ec01f807510f9) (w 0x2ac2f0403f9a5e 0x1b3c68640758bca 0x2fe1e98de88103 0x19c44e08e7d0f7d))) (q (q (w 0x41c0a640c78b16 0x45c63f40dd8ffa 0x13e425480dd01bf 0x3745bd8b9281bb) (w 0x1f406640dd9712 0x2e4c08b815281fb 0x34208dc4f901ba 0xfc3fe4123852e)) (q (w 0x53c46e88fb022e 0x37427c82d91452 0x13dc48840dd8236 0x5b461440dd81ba) (w 0x325c185819c8237 0x9bc583413b8506 0x52e377872f1bfe 0x13220aec4770b21)))) (q (q (q (w 0x110c1d1416797ae 0x44444240338066 0xf1c17d41739202 0x18020cec501010a) (w 0x1c6a0d8c2e30476 0x71470a41c98c26 0x129466780c68427 0x17fc4e084dd0712)) (q (w 0x2744580880d0706 0x17ac2c5884f10a2 0x8ee31d864b0762 0x129406383890035) (w 0x2b6426e83830082 0x8ec31d8c6d1382 0x213c4e8858b0762 0x214440687b51602))) (q (q (w 0xb3c3e1401b8bd6 0x1064ae849f1392 0x18e430e8b791429 0x2afc2c586e50082) (w 0x1062f588511602 0xab41c681890e6d 0x1f0c25c870501aa 0x27242a183b90976)) (q (w 0x2574313849f196a 0x2afc42789df1036 0x1fcc428880d1602 0x347a063c5eb10a6) (w 0x18e450a849f0a86 0x162c3728041018e 0x10642789df1036 0x184c02080a30035)))))) (q (q (q (q (q (w 0x6e428880d009e 0x2bda020c07d0a31 0x12cc37c40a38966 0x3562578b2c818f) (w 0x6264bb80db1309 0x8ee250853b0ebd 0x9560838117082d 0x101a132c5090ef9)) (q (w 0x102a135c37906ee 0xc1a156c393091a 0x72c42d42dd85ba 0x2d72071c65d01c6) (w 0x376c41d862f03fa 0x17bc0f1851b0baa 0xbee09a88428397 0x1472183c4b10ff9))) (q (q (w 0x20aa186c9c504b6 0x2cca19bc5550ac2 0x8dc046433d944e 0x46e153811a811b) (w 0x4fa1c0c50514ad 0x16f4023413f89f6 0x6c60d88b96808f 0x1d1216ec64105b9)) (q (w 0xeb459443898c86 0xe361c2874a8717 0xf7a14cc2210531 0x143c204439f8c76) (w 0x259c31e89aa8743 0x19fc436883a8747 0xefe2f781cb0a36 0x8121e9c51104d5)))) (q (q (q (w 0x18e445740d781ae 0x18e44d043d99162 0xb6476a43df9356 0x18f41df892487eb) (w 0xf4a1dfc1e31236 0x85412f80d70d56 0xefc041850f0432 0x136a06bc36d03c6)) (q (w 0x12e43e589d91696 0xfe4459887f0aa2 0x246c52c837f0756 0x248c31f8c0b16a6) (w 0x172c49683f501ae 0x127c06d8027096e 0x33206bc2d9019a 0x2d6c16643bf953e))) (q (q (w 0xdac0d884870532 0xefc103829306d2 0x334c77942cd819a 0xb5c14343d383be) (w 0x12441e982290532 0xdac0d882e3090e 0xb34066829306d2 0x2a7c16680cd15c6)) (q (w 0x12dc26880cd01ae 0x2d5443040d7804e 0x17bc0f481e30f3e 0xfd61ca8466859b) (w 0x7421fcc6f50881 0x14720e8cd410a42 0x2b5c36c416182c2 0x2cfc12f862e87f7))))) (q (q (q (q (w 0x11ca12fc6cd0d72 0x78c5ac43fd890e 0x862205c5ef183e 0x72c305802d0d22) (w 0x17bc60f81e30816 0xe544c841cb859a 0x4fe09f80e1134e 0x20a21cac4791cfd)) (q (w 0x206c25c802305aa 0x32d46aa868f0fde 0x17f2011c543093e 0x35c48f440b8456) (w 0xe22212c92b123a 0x173c5ce825b08a2 0x219212dcc2d0a3a 0x2734546442b8386))) (q (q (w 0x11061ce860c8863 0x110e36885ef149d 0x111e36785ad19a1 0x303c0a8804d0b5d) (w 0x114609b8ac709fe 0x86a231c8e711ed 0x35c4c3421b8b76 0x141c27f846592f2)) (q (w 0x127c51a87e888cf 0x11ce24f8e7488e3 0xfba24dcc8d07e5 0x8421f7c7b7012e) (w 0x129e0f1879f14d2 0x176c4c18cb708c9 0x26ea232c4670106 0x26ea259cbb101ae)))) (q (q (q (w 0x2af464a44c385b2 0xe8c1ef88f70106 0x372a1efc9bb004e 0x225c45c8c870a8a) (w 0x331c5ef8e1f0a9e 0xb3414989510106 0xf7c16b891311ee 0x26544dd8027093e)) (q (w 0xf7e261892d0966 0x273226bc1e50431 0xa4c47189550cc2 0x3c4088873889cb) (w 0xee40978be889ef 0x166c2fa83ee8a23 0x26ac3ee80d30762 0x2cc4448805d0bb6))) (q (q (w 0x2d0c46f88b91136 0x14d42a288971c3e 0xcb45ca8967093e 0xf7c149836b05c6) (w 0x26cc413892d15c2 0xfbe47b84b3132a 0x27042ca83ad06dd 0x276425c8b791e0e)) (q (w 0x17443f787ed1036 0xdac0d8847507de 0x209c496829315c2 0x2e544b3849f1366) (w 0x26542c583df11ee 0xf8c2e8436f8966 0x206c4ec87ef16f2 0x2de21f7c58b0f96)))))))) (q (q (q (q (q (q (w 0x12e41f083e71492 0xfbe2c5849f07de 0x140f9812f0e75 0x103425e80410142) (w 0xfa41f38db9171e 0x26cc517847508ee 0x150429a849f129e 0x162c14d836f07de)) (q (w 0xf7c47b8b9512ce 0x206c3ee84b3132a 0xf846dd40058fb2 0x206c00283b3075a) (w 0x127c4a789b30fb2 0xdbc1f785410a6a 0xf7c5ca89670536 0x162c54d84b3132a))) (q (q (w 0x259c2598995093e 0xf7c58d83df172a 0xa445a08218800b 0x24b445c887300fa) (w 0x140e281bb0386 0x286259899511ee 0x237c0df804110e5 0xa4c5608e1f1172)) (q (w 0x12cc4ca82d5125a 0x28444b800511ee 0x2dac31d89a0800b 0x1b244d58b9512ce) (w 0xf7c4a184b70db6 0x26cc47b800500c6 0x286233814c800b 0xa4609c81330fcd)))) (q (q (q (w 0xdbe25585551b89 0x26ec47b846502a5 0x4644ca8bb10a0e 0x54c4c185da87bf) (w 0xfa647b81191c26 0xfa61f4850b0985 0xfa449682b711ed 0xe8a1efc3df0b96)) (q (w 0x72e1ef89510396 0x8641d1c69319bd 0x2fc21f4cbf10c9a 0x78462583e9078e) (w 0x140474581390522 0xf7c4bc8005130e 0xdfc55743e98106 0x1024203854508ea))) (q (q (w 0x3c40418c73132a 0x13a42c08111112e 0x140408287e70792 0x144c381150522) (w 0xfa61f483df12f2 0x261c65b85db02a5 0xfbe1ef8979000a 0x11964df8edd1e21)) (q (w 0x176c6dc836d0935 0x259c0e5805d00fa 0x119e1ef897907d2 0x3c4466b81bb16e1) (w 0x52409b88b91a4a 0x20dc3dc87f308ce 0x261c23287190dae 0x72c1ef8979000a))))) (q (q (q (q (w 0xfbc27f899507d2 0x25e400289870586 0x35c423343ef87be 0xa441f481cb0292) (w 0xf7c4bc8005130e 0x2652232c3ef03c2 0x78414884650142 0x25e4002898707de)) (q (w 0x2e344dd40a187be 0x25e400289870142 0x294478840a187be 0xa440a885031376) (w 0x28408285db022a 0xf7c4bc8005130e 0x1284251809687df 0x13dc260800308cb))) (q (q (w 0x20bc41b881b0fe6 0x72c1f789bf0dae 0x140c4ca89bb0a8a 0x1f9c01e815109fe) (w 0x41444b82910bb6 0x2840788111022a 0x261c4d983e912ce 0x2861ef8979000a)) (q (w 0x72e26084650975 0xa4609c85011261 0x54a050c0a111ed 0x112433643df8226) (w 0x8c460e43e98496 0x8c64ef89d10caa 0x174c57981830031 0x1fcc55f85370a3e)))) (q (q (q (w 0x1e5a00cc58b106e 0x21f403f85010522 0x1d203fc9010376 0x33920c1cb6706a6) (w 0x11a436c4353875a 0x1ff42468d4a87df 0x12c403c83c915d6 0x112627584e902fa)) (q (w 0x1c12232c6d50d95 0xb763728b2b05ba 0x3bca233c4770bad 0x317c260890906fe) (w 0x123614a80cc88d3 0x1c0224dc2ed0199 0x10a62a385cf0852 0x6960d282650685))) (q (q (w 0x1a614b849700d1 0xc7a132c07b09ad 0x27c4169434396ea 0x215442887991602) (w 0xd0c44f89dd0682 0x69410c81f3024a 0x324c50d80830f0a 0xf7416c88fb0526)) (q (w 0x119448880431226 0x374482858b096e 0x2dba0d2c8dd120e 0x2eec102839b0732) (w 0xa4c01f87850432 0x20c25b83dd1436 0x23ec46e81a50687 0x119448880dd05b2)))))) (q (q (q (q (w 0xa4c132831e834b 0x3c42fc88c31212 0x1f2c59584bb0972 0x127c2688543107e) (w 0x23ec61b889f004e 0xb6446e81a51206 0x244448380431226 0x127c2c58d9d08ca)) (q (w 0x241c0d289030dca 0x1fa132c0431226 0x164c4f0807f837e 0x140413b889f0682) (w 0x1b941ee88dd0106 0x241c0d289030a86 0x99448280431226 0x99657088dc834b))) (q (q (w 0x244416c88fb065a 0x9bc105431f88ca 0x41b585f318ee 0x23ec14989071226) (w 0x2374232891105b2 0xdfc7798b508417 0x17442e847f07e6 0x11a4078814905da)) (q (w 0x277444f8137141e 0x27f43dc82650416 0x20bc41688371036 0x240448388dd0dae) (w 0x23ec06e8903034a 0x82e232891105b2 0x3bcc1e984371865 0x2e3c42e42658526)))) (q (q (q (w 0x2c8c05e847508fe 0x283c5d9889f044e 0x694480890704ca 0x2f62f788dd007e) (w 0x213c1f38bfb1b91 0x2a52113c9dd1646 0xbb41858219006a 0x18bc5d181fd00fa)) (q (w 0x160433781b3035e 0x20fc4fe89c50e3e 0x4dc1b082f30e0a 0x1b9405e8227113e) (w 0x3744818901120e 0xb6447d8293063e 0x17bc07086d111ba 0x6941058947050e))) (q (q (w 0x4f205ec4651222 0x282c01c8a93086e 0x18fc31e80bd1226 0x244416c88fb0416) (w 0x69448088dd08ca 0x1224249403981ba 0x244c6f680e4817b 0x240c2a1854510fa)) (q (w 0x37448380390a66 0x209ec4651222 0x4f42a189130cba 0x37448380391206) (w 0x3 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1008924526111612980),(1,12987079838376689000521),(2,138546787311701),(3,7261949488229923806966666618282000),(6,119860593524869),(8,119860593524871),(9,119860593524883),(10,702641815212294172),(12,513166913346809102428588700418322601607220),(13,948327659004351385512732008535),(14,139102516093015),(17,2535541389237047044021604480974876),(18,124521868339641412000743429),(19,66527433515093),(21,139649050722388),(25,116561655931021),(29,9408979010358152175775),(31,869293695471509556),(32,11342758033),(33,139101711269940),(34,130868802688602808906743815),(35,1148536666665394383),(36,999917878961578119),(39,67),(41,1035941177416278159),(43,123616576058105324443631633),(45,9150296699128104280149),(48,8412580055267511181376),(49,6235476935654773530676),(51,1040428282288414855),(52,905329638645047431),(55,140204712845519),(56,86321730297989),(58,1013431976446033972),(60,116011966808201),(63,64986404069041603342508063),(64,1148539965200146604),(66,127008023060627),(70,1207024624592855044),(72,8412417925680925843484),(75,262470492295739760873408970758),(77,7121258456903845126292),(78,1040453574143418566),(80,16912916604),(81,9076816019291618295955),(83,389300641935232441916208542080267184160785),(84,556749474090244277097970156648469169831942),(85,121510062096436),(87,136351521972276),(91,8117414155483945795731),(94,981899629812654132),(95,8523368657784918950023),(97,140203236507817),(98,125908377272521),(99,9076816018189959184531),(100,932341889620869256),(101,8486403099393105141824),(102,168),(106,9335160511064878801074),(107,123703179010133),(108,10404368998033204142103),(109,16979255381),(110,118211795648564),(111,972894631594369157),(112,127008962699471),(113,9335092958719869878472),(114,105565196853300),(116,139102986444974),(117,972894631594926228),(118,9371981942711529709673),(119,9408879935014238273736),(122,981897982156275784),(125,8265145769249180598430),(126,1187977),(132,968373436358566035),(133,8117526762517597233299),(141,968376734893375635),(142,8117526762517462917253),(143,139102516584605),(145,936854835097075848),(157,66498041319241612252029068),(159,1040457423105220809),(160,139103322169537),(165,1148557009710989532),(174,12986944720490987782175),(175,139100368961693),(176,7748727257969816233773376708730962),(178,99517480640669),(179,8117526774611486638166),(181,9224371956933029240979),(185,900801843922632732),(187,1878068121400131637),(189,9371981927318366920809),(190,9076798003793396162710),(193,9408852906269581148212),(194,4686035998007800537161),(195,16783410208714565355257269412828520470),(196,1139547059529613432),(200,106389051217826614903824401),(205,66497967581804913314947220),(206,8523364146485690171526),(207,41875083675052245073436103541651505288),(210,1008916829530218548),(211,125909249695949),(212,1116979577060253719),(213,7010614031154211373198),(216,13960208573),(228,59485508650031222213458178638443257922),(229,841831266642862133021270769670),(230,1148557009710751933),(231,123709823844559),(232,15101288649),(236,1315079681447600132),(243,14020097521897586565149),(244,125909249466541),(246,9150287688079015387221),(252,1324114368627269638),(257,1139516820744904863),(259,1035953272043544681),(263,96768164659336),(265,4612235510914549817373),(269,9408825870374541697174),(270,140201625723056),(271,1751958533056086060),(274,1071976571437711533),(276,12483674284),(278,14020088501504192159789),(280,126035202730826948493983789),(284,139105000005852),(285,15385147559110341468186),(286,1139534415481471191),(289,8412616123098266935360),(296,13208337187768912715823),(297,86441664311034065799340054),(298,117111881113734),(299,1648378493358686257),(301,285878490688016077614988061141964178084869912538857516),(303,9408970011955728621740),(304,5571461702996110008402),(305,810734253046177844),(309,7969898743641104498820),(312,131402243891334),(313,139650795937950),(315,118761685508232),(323,8486403092796035375156),(326,7674638263315883761800),(328,14430052487),(332,8523359645637191000233),(336,124809201172684),(340,623989487689483388551901184148),(342,972894631259349128),(343,9371648620261259255829),(345,4686035998007800537141),(347,1008923427472842921),(355,140201625485471),(358,1040457420957458601),(360,36573806496007915330592807),(366,7707630123939939599821518391328796),(367,5172623584951930333818784113606856),(368,126035017979635242799349786),(374,92918800089233),(375,2040021),(376,1148557009979285692),(381,87421107708039),(382,14020088513049668362285),(384,14020088513049064284205),(387,7933050310181522538548),(389,106115557081245),(390,1720444885033271343),(393,110510986133639),(401,8486529200182671515712),(403,871567821409348409803521130527),(407,1819512527936544812),(408,15385471835326009483324),(411,9150598491986426708088),(414,1445725307763654716),(417,569517103461842614154767441972),(418,38386973832971928358608918),(419,76774980764686125540491406),(422,8744747601617900642452),(424,77078356160941473930887326),(425,99135754568063921825587208),(428,38388006895679902000398401),(435,130305081458861),(438,125906229469331),(439,123709756711093),(440,64381867651527906635710611),(441,32039670540121858879045636),(442,30226798351064124178899015),(443,108311694327940),(444,109411205955716),(445,116008275722372),(446,124804368744580),(448,1013427028241260745),(449,107599010100150317097787465),(451,139100368904339),(452,4095636594410358423596),(453,3579060206902842753046),(454,126034354072506568654004260),(455,65893984251314717351600180),(456,6653432566578965862614287772098630),(458,12986944723789791436832),(459,8523395679932774531204),(463,115154243088435036375621705),(464,1013424278858154120),(465,8523413693781125963953),(466,1540300897656692758),(467,1026937276696404133),(468,1026937276964839556),(471,99135754595081671299113028),(477,9408839381174900383916),(478,972895180477939845),(479,1843401),(481,127007486189734),(487,999917878962151559),(488,9076838540037728886919),(490,12101960436988187844616),(491,963883583378350214),(492,8486529181490973843486),(493,1035945575865442438),(495,118761551274120),(500,138554371768461),(503,9298185948227756982471),(504,1148538315798208669),(506,127008962617545),(507,66498779337646440900370566),(508,140203236532443),(509,1135037963283595461),(510,8781663611061588770958),(517,107598382910851810972803117),(518,15053020595190753755202),(520,112709740839044),(522,1860055372158091323),(523,113809252466820),(525,124826276812127629019258942),(526,120406322233476),(527,711654512695975969),(528,37783433354946641343717405),(530,9150598488138068787264),(532,114860939934234693262360653),(533,7379346201161308053533),(534,37782916796576829731733536),(536,1148524020469432489),(537,12986944728737795022865),(538,126035128835749417312296977),(544,1031448572972007557),(545,1040457422434017446),(547,9408852906269715611783),(548,609133602681357531444975681588),(550,972894631594893445),(552,1013428127484412063),(553,8265145769249046364316),(554,12986944719391476154397),(556,990910679572848773),(557,8744783610621226983590),(558,119860794826885),(561,756672915240050772),(562,16711581748),(563,12986944728737727979552),(566,936844941103194257),(567,571993285661066193087746924678),(568,31133049971391631775154196),(569,12544240881519320178708),(573,9371972920119111884869),(576,8449563658843757912233),(577,9335169517714511872120),(581,13490004103),(582,1450129),(583,1148556458747240655),(589,10067542161),(595,1031430429688012966),(602,981902380739747986),(607,1135032463242166447),(618,309521885785499995704404811836),(624,28413151353713248545513494),(625,9408974511706863960236),(626,1148544913941995689),(628,999917878962077846),(631,1013428127551529110),(638,16711950551),(646,16711950537),(648,31435871780660140451348487),(653,8449626715836416032917),(654,1720444885033402462),(661,8449626707038980866180),(662,1013428676904648840),(663,118209647952019),(670,7969898768932892041280),(678,99517480599709),(690,1013428677709635732),(693,74357719596934553090506952),(699,140204712976577),(703,9076770979996407218326),(707,12986944727088862855199),(721,2555846082366163931527589801771038),(724,9408965512752537133215),(729,7379508363184359145493),(737,12618036868862106591305),(738,9335169515514951745656),(739,139650862661685),(746,9113723013288842141860),(758,106114684674191),(760,15436906723),(769,13135149190774270754852),(770,118761685508244),(771,1008899235062554720),(775,1040457422299537541),(780,8376949633909195151592244694401028),(781,9335115477815639122096),(785,108202919607636519910301769),(786,905329640121671849),(789,106114617516196),(792,130857387475110),(794,8412688192242479177875),(795,71939609662750368669941926),(802,1139547610292060360),(803,702640713217089569),(804,21104030009139818081447655068085469228),(805,314474552969101674194794111049),(807,1720563082667417631),(812,257522056942897136030431387656),(819,16980386005),(820,139654687866976),(821,136904231075936),(822,1135037413527748780),(827,1648378493358686254),(828,1648386740299874350),(835,1148544913740849359),(836,936844940431990920),(837,139101174472881),(838,1116985626119446648),(839,29319919527919614859411478),(846,1062963875161702575),(851,37782326446705681499455508),(854,9372080965826292457557),(855,1071983719337238694),(861,9408654724793481027741),(873,1008893737839919200),(878,4464580493531446640672),(884,8781614059370522738822),(893,4686036011203080937503),(899,114856734306271119425634364),(907,139102986444973),(921,1139536613296578748),(923,1918587496001439842308),(926,1787965337157812228),(927,120960709206197),(928,1823994134176776196),(929,1842008532686258180),(931,14352044320389790793794),(932,15385147558010427047996),(934,38386973855493776128655380),(935,3547445),(936,31133234447846165530722324),(938,14942340130748496445506),(939,210015244501051),(940,9924825742699498405954),(941,2089209),(942,3547409),(943,126035128804232467466305562),(945,139101174366375),(946,3350805),(947,139654687866952),(948,3350811),(949,2048751176628746425861783922286597),(950,3514653),(951,3547421),(952,3383583),(953,38387896273771601955954735),(954,3547423),(957,3219749),(960,3350821),(962,110513871986854),(963,4665484109443757495728421985124487),(964,1819512527466643500),(965,1842030525603495980),(968,267426484357436313066524975124),(970,1711498158918287452),(972,3547447),(974,13134563722822712729673),(977,240188780329896536974230421536),(978,3547457),(979,3252549),(982,123708548612232),(983,529892744711700527601391403036),(984,139103590424753),(986,3449161),(987,3481929),(988,3514697),(989,12618036868861838041110),(990,1878068121400131634),(991,14610298737421724516418),(992,12987070831176427577376),(994,1026900988382969956),(995,900800198816596040),(996,1040453574143418569),(998,9408830389920510238877),(999,3449173),(1001,846776247426293908),(1003,37783396443444093938540564),(1005,8302039248048468779060),(1007,309517654471344368206515503124),(1009,954843394345042004),(1010,864771401797632064),(1011,1134987379439861884),(1012,12618036865013211799574),(1013,1143994578694602878),(1017,3514721),(1018,963850593599782998),(1020,1035908187637710950),(1021,1008886589873487968),(1022,810728206269186100),(1024,126034501659974905484714052),(1025,3449189),(1026,3481957),(1028,3383655),(1031,3481959),(1037,3416405),(1039,123709823836365),(1040,657604719426961424),(1041,1860053722890649650),(1042,4464575988282216226838),(1045,1117012568181407864),(1048,4612231011163079073852),(1049,8486403073003550941265),(1054,130857253478605),(1056,29319587432472643843104788),(1061,15237582613719651172374),(1067,1139534412863447092),(1073,9408969986663605567636),(1084,139103322087600),(1085,8523364151436378710183),(1088,564565947841447420655591022724),(1089,1031423831812767891),(1096,1540300897388240927),(1102,54708505568571483967103049),(1105,106115557138609),(1106,711649014467035166),(1114,31133566511758590756855830),(1118,123708548391060),(1119,123709958062225),(1122,12953493663),(1123,623989487689483388551901184133),(1124,99515802632276),(1125,125908377215123),(1128,77078171553884201188122744),(1129,1148555359436914878),(1132,1148557007630278815),(1133,68916741666347340694462600),(1135,12953444519),(1136,7121231435306550722696),(1137,140203572125872),(1138,544992185599828041),(1141,6494042131301458346120),(1142,1108012517094449353),(1143,117660630065238),(1144,140200551743647),(1148,8080646798916378140820),(1151,123709420404822),(1159,8302039248048467902494),(1163,116561118437460),(1164,9371972920119112179817),(1172,124825428261900238379884582),(1177,8412616104406569263134),(1178,1135030266232430748),(1179,8412670170691841892436),(1180,126035018141776923609833493),(1181,1013431976714764495),(1183,38388006895682650913603616),(1186,107598382910852910686052425),(1187,8412616116501197168692),(1188,136903493329060),(1190,1116972980930379896),(1193,206716307021897),(1201,869296994207998111),(1210,9335034403677772824780),(1234,1139516821416157343),(1242,1022438075987951764),(1244,1581244),(1248,12618036868861838114889),(1249,623979815212817127169307402387),(1250,1720444885033271358),(1252,1540282755446382614),(1253,114860497212369227316109380),(1254,140200686117036),(1256,3416421),(1257,108313439240333),(1258,106115020243101),(1260,3383639),(1261,8302025743849005416500),(1262,1720444885033295903),(1263,3416445),(1264,38387896215219308503482400),(1265,37783433354953239219109968),(1266,37783433354953239219109920),(1267,4361203391989789400602839052197981),(1268,118760477458565),(1270,4686035998005518393373),(1271,12953551007),(1272,1540282755446104086),(1273,9335115471769868869780),(1274,7896071221203576725568),(1275,12544348973408069525524),(1277,1148536666665402527),(1278,3383679),(1279,38388006895682650913644604),(1280,38388006873161902319960095),(1281,1071986467646464175),(1283,7969952822025367224453),(1284,968391031363379333),(1286,106115624190109),(1287,106115691282591),(1289,136903760969800),(1290,119305065365576),(1291,16710893640),(1292,119305065463880),(1294,4686036011203483730014),(1295,140204712886460),(1296,990910679573217461),(1297,1148538315932745878),(1298,1866130252360779871084523250941964),(1300,118211795378312),(1301,12617949331),(1302,1139533859148005463),(1304,3137889),(1305,38387453493361538668937248),(1308,1013428677844263047),(1309,1148544913472061599),(1310,119303454752840),(1311,119303454769224),(1312,2941271),(1313,2892117),(1314,139103590695108),(1315,977386677893398592),(1317,29319845709414273399390228),(1318,29319919527919614859722784),(1320,17114341557),(1321,115465033918161135642271766),(1322,860283745827127432),(1325,1720444885033402430),(1326,140204713017532),(1328,1139528365549494324),(1329,1720444885033271361),(1330,81919253839900),(1331,135802303979668),(1332,106115355779241),(1333,140202833797328),(1334,12953551017),(1336,864771401797632121),(1337,136905774579798),(1339,900801844728102964),(1340,1116974629257904180),(1341,139103590645948),(1342,118760477474949),(1343,990910679572979859),(1344,262470492037476332793191841836),(1345,76472860093848946206097584),(1346,886464203882927368394676707396),(1347,139100369068205),(1348,37178048044889095121666070),(1349,117110606307475),(1351,968384434159108228),(1355,140200685994143),(1358,1116972980930379829),(1359,15101141161),(1361,12986944727637813633041),(1362,105015844151461),(1363,139102986543292),(1365,119310501478486),(1366,119305065381960),(1368,67402226679026490905428000),(1369,7969952819276588228755),(1370,14093884498192760496193),(1371,139104798285981),(1372,3514709),(1373,106114214822024),(1374,1031430429688012936),(1377,63475505413778654446649491),(1379,123709488152735),(1380,2941285),(1381,1720444883154198590),(1383,9335065933273479381197),(1384,17114800353),(1385,9076784491345179041942),(1386,125907840344228),(1390,210015244632123),(1391,869294245496037512),(1392,12953567401),(1394,2150128559605231334346751075393563),(1395,623997043697225916068012851396),(1396,1540298698364862486),(1397,981902929958609095),(1398,130853696282789),(1399,106114214838408),(1400,139101174366365),(1401,4686036011203080978492),(1402,14020097521897922011165),(1404,63140865368410444705342629295335899156),(1406,118757793005701),(1407,274854729019115366590001463342),(1408,3449175),(1409,38388006850641155605127190),(1410,257520848017045989605989679112),(1412,117110606307506),(1413,1067449880321269896),(1414,139100905971886),(1415,1878069772278267964),(1416,37783433305411993916276796),(1417,37783433305410893599178784),(1418,99516339634312),(1419,54708505568571483497242653),(1420,1013429776953016372),(1422,1148553159809269919),(1423,272378244514564324466885181462),(1424,1724931989905834064),(1425,4686035998008136040479),(1426,3514711),(1427,103366241001619),(1429,1711437685778645084),(1431,12544222866021097578525),(1432,2040039),(1434,8412616123095850721344),(1435,1540282755446382662),(1436,37783433305411993916112928),(1437,15973613741),(1438,1544788004811014176),(1439,140204578291884),(1442,118758598410373),(1443,12544240884268099321929),(1444,995412629462950021),(1446,114860497212360430753120276),(1447,1135037963283333292),(1450,1040433780048076967),(1453,106115557138606),(1454,103915996954781),(1456,1711436584052219964),(1457,9408956492908697215096),(1458,99517749108884),(1459,123709555384525),(1461,9187509989583680348329),(1465,9408947493956786569375),(1469,1122437),(1470,14496727173),(1471,29319919505397767626555414),(1472,29319661219450038192955414),(1473,68916741616796748334940308),(1474,63475173286816934754680979),(1475,9408947493956987871391),(1477,16712122581),(1478,2040023),(1479,114360551874702),(1480,8117553784115361456276),(1481,968372886065676340),(1482,2040009),(1484,1531305793096949842),(1486,314470321470415540720478142508),(1487,12986944728738600427593),(1488,9932300297),(1490,954862087519248519),(1491,2924897),(1493,76169411045732989051043988),(1494,126455515504777),(1495,107600485839676213861982281),(1496,2040033),(1497,9076838540036319576233),(1498,38388006841633956551991325),(1500,972895731307806868),(1501,69521204585161854402232454),(1503,554644290319050844056945598517),(1504,38386604875566957466009631),(1505,15973589168),(1506,7748766872050519959116362566647870),(1507,106115624247441),(1508,12544348967910376710164),(1509,140200686092433),(1510,37783433305411993446514748),(1511,1616859343012642866),(1512,314468809833471633322033012780),(1513,126455716831366),(1514,3121509),(1515,119311306784854),(1516,123158188204128),(1517,37782510954693660795731988),(1518,12953313437),(1520,9408965512753745215647),(1521,139101174309023),(1522,38388006841633956350369812),(1523,1144001726661034110),(1525,1026924081684324520),(1526,106115624304815),(1527,125907840344240),(1529,14496882823),(1530,14496727175),(1531,1720444885033213983),(1532,959376134184804486),(1534,7748474768760792842387),(1535,123709958062287),(1536,123709555400911),(1537,1013430327178879133),(1538,118760745967749),(1539,564568365877355874538238672924),(1542,2535603290470878943056945564057636),(1543,14496743557),(1544,136352327729205),(1546,106115020087441),(1552,13134824931601100324932),(1553,38388007003775638906044445),(1556,7932901679850289528979),(1558,4686036011203080994878),(1560,309514329740872988338164072470),(1561,125908041703600),(1563,572025877991956511),(1564,841874186793267153695102640210),(1565,38388006895683748747452445),(1566,9298185938879827533996),(1568,972894631594852533),(1571,124807187701924),(1573,124806717800596),(1574,118211795779765),(1577,1067447680156934276),(1578,8302021240249378193558),(1580,7674638255618496987271),(1581,38388006873161902521286687),(1583,12544240884268099248148),(1584,117658348609669),(1585,38388006850642804872568861),(1587,314474552120375782775898505247),(1588,8117414159882394960005),(1589,118759403692165),(1590,13208332683068834390054),(1591,140203236270257),(1592,29319919527921814218211350),(1594,106114684649631),(1595,139101174472878),(1596,12544348966810663952413),(1597,1135011022027219100),(1600,14093884498192089227295),(1607,7896021713497137275014),(1608,1032498818955718821412696924228),(1612,38388006895683750760792096),(1615,12987079838376621506589),(1616,1148557008100319422),(1617,77078171589914098054824056),(1620,9408812373322977894601),(1622,8117540287063797440645),(1623,9150589481488032718968),(1625,7674638254518985359493),(1626,12987070831177568526368),(1627,118761685688467),(1628,115758115495227372037423126),(1629,123709353525384),(1631,7969961827575153287318),(1632,1711436584052031547),(1634,1720444884831576111),(1637,1139542110049312935),(1638,136903760986196),(1640,9076798002144061571207),(1644,140203236393136),(1645,13134568226422474448964),(1648,1148544913740849353),(1649,37783396443450691880722449),(1651,108312969494662),(1653,1116979029250982008),(1654,38388007003775639711367199),(1660,106390084249006641368277023),(1661,140204712624301),(1662,140204712566957),(1666,9408947493957323702462),(1667,206716307038281),(1669,9335169515514481582200),(1673,12987449133546267705376),(1674,8523368657784785150088),(1675,1117012568382709880),(1676,68916741670855888258367620),(1680,4612122917624860639254),(1681,1144031963700273247),(1686,38388006895682649101434911),(1689,564566552341255224669725327508),(1690,1148548762367148230),(1692,122408425186410819356295234),(1694,12953534641),(1696,15101313225),(1698,7822288781492372094992),(1702,68916741666347340694356100),(1707,140204712829133),(1710,959366238379032733),(1714,1067478469435760772),(1719,1148547662855405744),(1721,1035937876733272169),(1722,1148538315999994054),(1723,881501563393400308432514744324),(1724,990910679573217413),(1725,36573843403010711197311005),(1726,1540284404713824287),(1729,37782510954696409440813088),(1735,140203236311206),(1736,887312492832915590),(1738,8117540287063193264261),(1739,118760746164357),(1740,9335065929974743072916),(1742,15237582629113283928146),(1744,4990042280206309504225034221305990),(1745,972894631594459269),(1748,139103590695076),(1750,118757927223431),(1751,118757927297159),(1752,36573843403010710727557149),(1753,9408843892471847182400),(1755,140204712960188),(1760,103372307873746072707457109),(1762,1013430876733325493),(1764,15385147560759206117436),(1765,29319845718422569682706454),(1767,3579082729299630088221),(1768,923334691171475592),(1771,959366236768223379),(1772,1148544913740783817),(1773,1031427680908943508),(1774,140204511650014),(1775,4990042282019735149658621567631494),(1777,12987079838376689066064),(1778,15839387824),(1783,9408708771287342153758),(1786,96768366002311),(1793,117111478452360),(1795,12986944728737324982289),(1796,1116980128896811128),(1797,869298093988085919),(1800,31133566520765789206003734),(1803,1540340480276619286),(1804,12987079838376688615455),(1806,1121513419298078901),(1807,106114684666013),(1808,107598235323386772274618404),(1810,76473265962750964663812252),(1811,116010624778388),(1812,96768366002309),(1818,13023973340268137734226),(1819,103366241058949),(1822,14093884498193632993367),(1827,1108012517094187174),(1828,1040455773166313607),(1831,3579082729299630366751),(1832,815244450481340432),(1834,120960574890117),(1837,118761551528117),(1838,14496718984),(1839,123709353427077),(1840,140204511649982),(1841,15385134050510213890067),(1847,1315079681447600149),(1848,118208171507848),(1851,54708505568571484302647369),(1852,14093884496543895789647),(1853,12618144960200965808201),(1857,8707894637619850805385),(1859,972894627567829125),(1860,954875284611965065),(1861,968384432145875092),(1862,12986944728738130272273),(1864,4665484110048257434146167604781192),(1866,1720444884832075841),(1873,1720444882952626235),(1874,140203236565190),(1890,981897982156111924),(1895,106115020169373),(1897,15385039471619370270793),(1901,1148524020670898357),(1902,140200686035113),(1903,140200685994141),(1904,140200685936797),(1906,140203236130925),(1909,125909249401001),(1910,1035923583149596809),(1912,77076142303931557990924340),(1914,1031430430224982185),(1915,140204712665257),(1916,9408974511706864222412),(1918,9408979010355534749844),(1921,77078356052838589461323934),(1924,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2721147 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eba01cc2d11251 0xd4c02e8de30a96 0x137409288dd0f72 0x6401c8aff075a) (w 0x20bc4ef842905b2 0x38f437288370fe6 0x23f4616833f13fa 0x27640d28901121a)) (q (w 0x298448986d7105a 0x241c00089050b16 0x2bfc23b84651222 0x1fcc2148e3d0072) (w 0x6419f89df13fa 0x30b4417882d106e 0x240447e890d0dae 0x244c16c86e50b16))) (q (q (w 0x2414232891114c2 0xe648381a50002 0x4f658082c909b9 0x2bfc34d85370f29) (w 0x21144288e3d0cde 0x1b942c5833f027a 0x49408381488417 0x19c03e84dd0ffa)) (q (w 0x82c4e288511602 0x11e423b83e310ba 0x23f4486847508fe 0xb6447d82930b16) (w 0x240c4a3860f0c7a 0x24145308913030a 0x237448089070002 0x11944888039050e)))) (q (q (q (w 0x2e8426e4067834a 0x134c3de420b87da 0x2b0c1144227858a 0x18cc12781450d6e) (w 0xb4c0f981f915de 0x1d543c1822713e2 0xeac1d683b306ea 0x21f4264837f0416)) (q (w 0x152c08384ad099a 0x378c3fe85330a6e 0x1ed43f9803f0852 0x214c3cc89df1602) (w 0x271442a884f10a2 0x1b942c588fd121a 0x18f431f82d911f6 0xa1c2f78eeb0c1e))) (q (q (w 0x240c01c894711ba 0x29844898901030a 0x448284651222 0x7e60338907034a) (w 0x1d843a181010049 0x10342a58233046e 0x1c143818bd10e8e 0x27f44ef87f30852)) (q (w 0x23f4486884f10a6 0x195c4f140258dca 0x38f457f83890a8e 0x162c47e890d004a) (w 0x9619f833b0dca 0x14dc2528e350b9d 0xbcc3fe80d3004a 0x1b942c58e0b007e))))) (q (q (q (q (w 0x18f416c88fb0526 0xa1c2f78eeb0c1e 0x614481894711ba 0x11944888a611226) (w 0xd0444f8067120e 0x24141d983ad03f2 0xe41f283e10002 0xc2a012c1a51202)) (q (w 0x112c1498e0b0532 0x14dc2a58aff10fa 0x21446f184291c7a 0x9409e88450fe2) (w 0x7e41a0833f113e 0x18f42f78eeb00ce 0x23ec01c8947050e 0x162c48986e505b2))) (q (q (w 0x2404000890514c2 0x241c47e890d034a 0x646e84651222 0x3440678093071d) (w 0x98a012c29500fa 0x152c01cc87d0002 0x13445308913120e 0x92033c4651222)) (q (w 0x3b944f24025817a 0x6ec41286a51216 0x21f4096858d1b96 0x23741498ee11bde) (w 0x29844898001122a 0x241c232891109a2 0x119448880e500ce 0x2be23280ae8127)))) (q (q (q (w 0x23740578def11f5 0xd0a05ec001122a 0x2794481865111c6 0x372c0dd86a5093e) (w 0x23741498ee110fa 0x29844898001122a 0x19c232891109a2 0x163409680931202)) (q (w 0x24440728907017a 0x1fc483406788ca 0x3a2a03fc067120a 0x27ec09b849d1732) (w 0x1fcc2e9807f113e 0x237441788371036 0x14041ee8001122a 0x241c02189130a86))) (q (q (w 0x19c48280dd1206 0xd8c63d820480ff 0x3bc41498ee115de 0x448a890b0c72) (w 0xb6447d803f0dae 0x24e46e84651222 0x24c0ce8c6f0431 0x1fc16c88fb007e)) (q (w 0x245446e80430106 0x244403389050002 0x1394072403f88ca 0x11944888947050e) (w 0xfc000891511ba 0x6ec770887c807f 0x3bdc48985430ba6 0x240c000891511ba)))))) (q (q (q (q (q (w 0xfc36b88370fe6 0x19c48280dd120e 0x2bc47d84651222 0x237405788fb1bde) (w 0x3b1201fc001122a 0x1b3c0be84e908d6 0x448a8067120a 0x13c2021c03f0b02)) (q (w 0x1b3c23580ad060e 0xfc2c08001122a 0x1fe03389051726 0xe623280391221) (w 0x288a049c24b18a5 0x10c762850100a6 0x19c4828001122a 0x25404080e48087))) (q (q (w 0x1fc0498d6f0086 0x448a84651222 0xe40bf803f0b02 0x3445c78067120a) (w 0x10e46e807d052a 0x344021802f0291 0xbe46e829500fa 0x241436785010891)) (q (w 0x1604000891500ce 0xa4c66c4043807e 0x1fc14386dc80ff 0x2444017885d08fe) (w 0x240c01c854508ca 0x241c033890501ba 0x245405788fb11ba 0xbe02189010002)))) (q (q (q (w 0x1b744a384e5050d 0x2374021802f08ea 0x11944888001122a 0x37448180390a8a) (w 0x23ec4838067120a 0x77410c402f815e 0x2040178b9300ee 0x237405788fb0526)) (q (w 0x19c4828001122a 0x37ba017c03f0b02 0x241c770887d0376 0xbc000891511ba) (w 0x23c4055828c8073 0x4dc257821b0f9a 0x227c03e8295004a 0x7140e0885d10fa))) (q (q (w 0xbc01c88fb038e 0x448a8067120a 0x60a000c90711ba 0x1d2012c0010a0e) (w 0x35c48285ad09fe 0x119448880251206 0x215c48840258002 0x2412017c00108ca)) (q (w 0x141c27f890301ae 0xe600084651222 0xfe23280e51221 0x241453086fb1225) (w 0x119448885a5121e 0xa6414340438002 0x2c643ed804306aa 0x276c2f381cf0922))))) (q (q (q (q (w 0x213c4ef87050a66 0xcb417182f30e42 0xa4c5708a9f06d6 0x244c2c086e5019a) (w 0x940178075122a 0x1194488803f0072 0x11ac02940018002 0x33c21e809e804b)) (q (w 0xbe110828314aa 0xe61b288a306d1 0xc643d88beb1a79 0xfe18c836b0526) (w 0xc541498ef5169d 0x29b45ad836904de 0x2ffa021c293007e 0x294400040538b62))) (q (q (w 0x1d65ad800080cf 0x28203fc3190001 0x17bc0f44093803a 0xa7c19d82e0812b) (w 0x15144bc409f8dda 0xc2c09d88ea8157 0x2be2ae8b90815b 0x328a05ec0030395)) (q (w 0x4e405f40d38b7a 0x3764318000817f 0xc0c59786a51625 0x150c2ec87ef1036) (w 0xa1418585b281cb 0x4064f783690072 0x4ee06d82b30009 0x1f3c0d881010975)))) (q (q (q (w 0x1c145e6884508ea 0x30dc45389ef05e6 0x1b1c3b3858b0dca 0x150c289849f0db6) (w 0x286455680db000a 0x4063708a130daa 0x25e209ec06d1b59 0x12ea0bec987000a)) (q (w 0x99c102417f8a86 0x6962c58bda8307 0x162c34786a513c1 0x16dc0b58a8e83bb) (w 0x4cc745416b8dea 0x20c55e41f9820a 0x86e14e8e628417 0x25ea113c4450cd9))) (q (q (w 0x221a11bc98901ae 0x2712125c88901ae 0x68c11d42638b26 0x3a8c2e9842904b6) (w 0x27f43728593185a 0x8d441b87f3105a 0x1b5c41789df1656 0x24c0be41a38a86)) (q (w 0x10a412d4093930e 0x644ef89fd0fe6 0xbe4417882d106e 0x1b9457986d7060a) (w 0x152c44340198a96 0xa420b42358a86 0x96e516897c8477 0x4a132c5470c91))))))) (q (q (q (q (q (q (w 0x79406640c7818e 0x9be06d897c83cb 0x2222141cb3d09b9 0x282142c88701b6) (w 0xa1e17983191a5a 0xa362a58a890425 0xa664288b0109b9 0x2d3a14ecb0f0fb1)) (q (w 0xf34318429f95da 0x27dc00242b38cfa 0x7f472342d181b6 0xbe6124866c85c3) (w 0xc1e29b86e71621 0x162c4ff835b0045 0x25b2011c543009e 0x4dc65f426f84de))) (q (q (w 0xd040dd89e08633 0x3b6c5e3431f8b26 0x12ac47c433f9796 0xaf615e80008687) (w 0x32441a9c2f31b91 0x714420435b8a86 0xe3e006837a86eb 0x32b409084591c4d)) (q (w 0x247c17f88888767 0x247406d891e87a7 0x8542f48c2087c3 0xe3a1f2c1ff1c92) (w 0x14e4638438f8022 0xa9c06343f38b06 0xa9e16a8920818f 0x5864ec89fd02c1)))) (q (q (q (w 0x10de24f85430971 0x10f606d8bc90009 0x21cdc39b1775 0x2e743924317862e) (w 0x116672d80008893 0x68e2a181a315e5 0xd9218cc3c10631 0x11a61b484658d16)) (q (w 0x2b3a231c02708c5 0x280c396446b8922 0x170458e44938d06 0x44608880008967) (w 0xb7e20c85b705bd 0x2932152c2a50001 0x14dc59c44b99b06 0x11f421644bb8dce))) (q (q (w 0x3bdc231442d8ca6 0xb5c000447d8dfa 0x25ec32788a90406 0x7437e846308fa) (w 0x20b44fe89d9004e 0x11c53542038dae 0x1f544248b4c88c7 0x11f43b7818e88fb)) (q (w 0xc8400044bd8aa2 0x76e0ed80008643 0x2261c9d50001 0xafc00042bb8576) (w 0xc261848000857f 0x218ac3150001 0xb0400041198232 0xb0e16180008583))))) (q (q (q (q (w 0x2082c1050001 0x454000410d821a 0x4860908000822b 0xcaa0f0c1e10001) (w 0xa8c000432b8556 0xc3e18780008547 0x2188c3110001 0x7ac00041e383c6)) (q (w 0x7c615581f083d7 0x215cc2b90001 0x28840004325864a 0x135e56f800089a7) (w 0x2272cb5d0001 0x313400044eb9882 0x145e543800089ef 0x228ccb650001))) (q (q (w 0x2c34000451f9756 0x149661c80008a47 0x2294cc470001 0xaac63d45359896) (w 0x42608480008a77 0x22a0cc910001 0x220c000454f991e 0x157e67e80008ab3)) (q (w 0x22b9c8d90001 0x332c00045758c6a 0x16466ae80008af3 0x22cacd450001) (w 0x365c000459b982a 0x16ce6ed80008b5f 0x22dccd910001 0x14bc00045bf9b8a)))) (q (q (q (w 0x173646480008a5f 0x22edcb830001 0x282400045dd9bae 0x179e39f80008bcb) (w 0x21b6c36d0001 0xfdc00045e994ce 0x17d64a4800087ef 0x215bc2b70001)) (q (w 0x31ac00045fb996e 0x17fe44e80008bfb 0x2e92300cbf90001 0x39dc000460b8556) (w 0x187678180008c1f 0x21ddc3bb0001 0x3bf4000403b8076 0x18a655e80008c3f))) (q (q (w 0x2319c6bb0001 0x3b740004635964e 0x192676780008c83 0x2326ce510001) (w 0x1534000409b8136 0x17562ea80008a9b 0x20afc15f0001 0x14f4000464f96d6)) (q (w 0x47e08f80008a7b 0x232bc7d30001 0x2adc00044818902 0xe1e1c380008cb7) (w 0x116a336cb090001 0x2314000445b8556 0x1a2e4f380008ceb 0x2155c2ab0a55)))))) (q (q (q (q (q (w 0x29fc000452b962a 0x1a4e70e80008d23 0x234aca8b0001 0x7a400042cd859a) (w 0xdbe1b7800083d3 0x2050c0a10001 0x38dc00046a39c4e 0x1aee58b80008d57)) (q (w 0x201fc03f0001 0x10c00040398072 0x24e04980008087 0x20b2c1650001) (w 0x7e400046c99456 0x1896312800083f3 0x2105c20b0001 0x2540004287850e))) (q (q (w 0x129e2538000812b 0x219fc33f0001 0xecc000435b86b6 0x25dc59889708003) (w 0x1b2e27f82de8767 0x1b664c2805b1379 0x10a220c5ef0881 0x260236ec0cd05ae)) (q (w 0xaf2375c3b301b6 0xa8c36246ed8d86 0x13ec68a46f98dee 0xa8c18782c08e37) (w 0x5e629381788583 0x1592187c5350c19 0x10e441545278a0e 0x1bc0c445218a42)))) (q (q (q (w 0x2be2241c4830ac6 0x32a22b2ccdb17aa 0x84a38ec4a909ea 0xb644cf47238d4a) (w 0xe0625483808e4b 0x42397c2d91245 0xf2427d84ef18aa 0x41c26383770272)) (q (w 0xe0425484fb1caa 0xe0625484fb0992 0x1554009813309dd 0x8ea263c3810ac2) (w 0x12626284030092 0x12a40248a07082d 0x13ec2d583cf0782 0x12624a84c70702))) (q (q (w 0x341bc83770801 0x131c24a80490022 0x13ec1c085550ac2 0x8be117840a8093) (w 0x1b3c37a85b70e55 0x19bc22d86988477 0x25ea1c0cb1f03e6 0x3842200c9770eb6)) (q (w 0x139a201c12d0b1a 0x121ffce8307fe 0x1adc15f400581b6 0x92e12588948817) (w 0x386222dc04311d1 0x3bb410844c78376 0x15f40e744c98432 0x17820e7c40f0832))))) (q (q (q (q (w 0x103e2d68a6b0872 0x54c09c81151299 0x10662fd868d02a2 0x13be23489a513dd) (w 0x71c1e9833d06b9 0xa54140886902ca 0x2d3a0b2c91f04ea 0x19bc03e86991616)) (q (w 0x213c551871f10d2 0xe141ad81650fde 0x193c2a1897f0c76 0x256416a82ef12d6) (w 0x260419a86e5172a 0x247c37e89851662 0x26120b2c8ff12fa 0x12b468c42958eb6))) (q (q (w 0x59414a8988867b 0x3c4328879082cb 0x18ec35885e90e22 0x11d42368d22852b) (w 0x2a8c2ec85d310d2 0x74c078840a87a7 0x1fbc40d838d0982 0x71414a852307a6)) (q (w 0xb5432d88890a8a 0x19144bf863b070a 0x1b843ad8aad1556 0x25f459889810db6) (w 0x247c25b898511fe 0x25aa0b2c165130e 0x5964c2816505de 0x261214ac8051e11)))) (q (q (q (w 0x12fc57043d38db6 0x1322236c2931c3e 0x20145d784bf8c56 0x222407c84c10fa2) (w 0x18ec021829308da 0x33345568543070a 0x1bf40b288ff12fa 0x2cc44c0897f0bd6)) (q (w 0x38a40f8446d930a 0x19141398763097e 0x10c17784690526 0x5945988b9517c6) (w 0x10e4c283d30d8e 0x11d45078b231155 0x11b40d881df0a86 0x2b841b584bf199a))) (q (q (w 0x25f459882930dc2 0xf4c539816511fe 0x10e0218987130a 0x23a2072c1c301c9) (w 0x206c62f40438086 0xc9408882bc82cb 0xdc6152837087a7 0x54a236c2d90085)) (q (w 0x1b7402144bf8222 0x247a2bec91f0ac3 0x34222dc46d08b6 0x117c1c743e987d2) (w 0xe6430484070876 0x1e425586bf0a12 0xaaa03cc0c51196 0xde41be84070106)))))))) (q (q (q (q (q (q (q (w 0x11341cc84eb1196 0x3042062c50900f2 0x1645ca88f50f0a 0x13ac062806d080e) (w 0x1b61cc850900f2 0x142403c82d709d5 0x332036c06d0732 0x12ac1c7407983c6)) (q (w 0x1acc68240c5895a 0x43608682be8557 0x3321c7c2930199 0x162c529407b80f6) (w 0x621ccc9fd13b2 0x11fc21940198b16 0x19409c81488867 0x10ee631800480cb))) (q (q (w 0x12275c03d0395 0x159c55340238046 0x182613e80cc8bc3 0x193e4b287bb1309) (w 0x196e5d886670311 0x196a2d2c5a51055 0x1e744cd465b8282 0xb5c32d466792c2)) (q (w 0x120449b465b807e 0x1b744c2471f819a 0x1ce603f82bc8e63 0x1c5239dc1e10585) (w 0x78406646038c06 0xb54355c6ab0e2b 0x1d1616a82c28e7f 0xa0c1d883d11351)))) (q (q (q (w 0x1a543608a15129a 0x17a415e84590cae 0xb5408c874503de 0x22dc39f858d025a) (w 0x15c444a81c5058e 0x1bc4c2818901b6 0x199432e870d0a66 0x3520f7c4831326)) (q (w 0x37741a885f105d2 0x114c65086cf0966 0x342c2e2882b0312 0x1114385848303de) (w 0x7be1ab86650cba 0xe1431d82950fa1 0x3924066428398be 0xba60c28004852b))) (q (q (w 0x2ee20efc1df0199 0xbcc29440298052 0x16b406180cc87a3 0x111631d89448187) (w 0x2cc44dd85430765 0x2ac44b44538c26 0x36c4c440ab846a 0x70c2ec445992f6)) (q (w 0x206c4ef89ca8907 0x15c627f8b448967 0x36e43380db10d1 0x1c8232bc6d50085) (w 0xadc06646659972 0xc240bc852e8e17 0x179c2dc8377062e 0x46427c860509ee))))) (q (q (q (q (w 0x13e408c8bf482f3 0x37c65d870a8b73 0x13e425485b902f2 0x33206fc5610232) (w 0x4540a941798432 0x16e430380cc8b73 0x1cec06645b98016 0x301a303c11500fe)) (q (w 0x262c2ff86bb0a66 0xd5c161873b03d6 0x9f410c473b822a 0x262c06681eb00ee) (w 0xc5c03a888b0d76 0x264c30380a10e76 0x25b42dc8a3f0a06 0x3320f5c0df0ac2))) (q (q (w 0x158408a81eb0ae2 0x33416687c483d7 0x9f631e863f0ff2 0x19241798c230029) (w 0x284066827d14da 0x13f44a687e30282 0x1f1a166c4ff0bf6 0x19c3f582cd077e)) (q (w 0x262a166c4ff0bf6 0x15c631f80cd0ab2 0x1fea2dcc3170585 0x37c0f582cd0d92) (w 0x19c4cb46078ac2 0x222c2a88af30c93 0x181c17983170e77 0x2842fd8a3f0ae2)))) (q (q (q (w 0x1fec08282a50e72 0x15840f582cd12da 0x76c066457181be 0x264c28185fa8c0f) (w 0x7ac16687fb0ae2 0x3320f5c0df0ac2 0x15c60a882cd80d6 0x262a39cc1ff0199)) (q (w 0x1cfe31f80cd0902 0x5223a2c6c10579 0xe141f24747859a 0xb3406684811316) (w 0x1cfc36b882f13a2 0x2e34148899312b6 0x1ac47043e592da 0x1d415c8201019a))) (q (q (w 0x80609c874707ca 0x1fc18b873b0141 0xe3c1b043e585e6 0x8044c6863d07ca) (w 0x2e344c9829112b6 0x37d4066420192da 0x26e403a835f04ce 0x7ac06f85610402)) (q (w 0x37c27f857081bf 0x37e2b081eb0272 0x7ae45489dd12f5 0x80643a89dd10b1) (w 0xafa133c1110b71 0x25a21afc105054a 0x131a1f2c8a70346 0x223445784818a8a)))))) (q (q (q (q (q (w 0x131c44245b99346 0x2a3c6a644c7914e 0x20c55d862903c2 0x25a20fcc1f90a02) (w 0x20c44d1897b168e 0x7860f08aba8e77 0x33239dcaf30e75 0x131c4b4473f9576)) (q (w 0x7ac2ff85b8898f 0x1cec1798e0b098e 0x20dc40d89fd0fe6 0x8d436b882f105a) (w 0x1cfc0ed81e303d7 0x172c15b81f90526 0x37c06680670ac2 0xc7c0488884898f))) (q (q (w 0x1b941848e0b1266 0x78c103891916aa 0x131c26b8219042e 0x7e41498067046a) (w 0x172c06682b70ac2 0x17fc3f1409181be 0x4e434587c70f8a 0x16cc0a483a70266)) (q (w 0x244088831704ce 0x172c15b81f903c2 0x2462b080cd01be 0x2440f0c03f0141) (w 0x7ac5d982068123 0x1d141b081db05d6 0x7e414985e90586 0x156429785cb056e)))) (q (q (q (w 0xa1c48c43a7820a 0xe9c18a81eb1266 0x172c15b81f90526 0x68a143c1050ab2) (w 0x1f8c3e388a504fa 0x130c14341a38fd6 0x7e402781a3054a 0x24403b806b056e)) (q (w 0x172c0338561019a 0x26a143c0a101be 0x11fc326409b8222 0x2243c544c38c7e) (w 0x2bfc206818d15ba 0x130c4b0888510ca 0x113c2c2876f13fa 0x2ce42118849107e))) (q (q (w 0x1b9415087051626 0x1b445aa82e10566 0x93c10389190c26 0xbcc18a807503d6) (w 0x46c1d3815502de 0xa4c027852f0ab2 0x172c03e82b703f2 0x338a08dc09b0142)) (q (w 0x543e3882104fa 0x554082811a82ab 0x7e403382870136 0x158406f85cb056e) (w 0x24403e807700d6 0x193208dc0a1019a 0x22120b7c88d0386 0x24dc0b785ff0856))))) (q (q (q (q (w 0x15641d3831503d6 0xa4c04d8155020a 0x1ac2e582b703f2 0x255a0aac07d00ee) (w 0x6fc457416f87ca 0x22a20c6c38d0402 0x5bc0c6897b19da 0x1b5c417882d13fa)) (q (w 0x76c5d9832d040e 0x17a43a2836103a6 0x156418b826702d2 0x68c20f81050a5e) (w 0x13c050811b02aa 0x172c15b81f90526 0x24403e807700d6 0x158406f80cd00ce))) (q (q (w 0xcb46764077807e 0x25ec38f88a906c2 0x2ac2a183170136 0x7e403b803f0142) (w 0x33415b85610526 0x1de03380df0b96 0x2464ab85451109 0x1f40328271019d)) (q (w 0x11d423f88710d36 0x213c2598b230ca2 0x2844ee83850a86 0x16cc01f88b7133e) (w 0xa4c08883170136 0x7e45c6896512ee 0xc7a032c5cb056e 0x51c26b407d8a8a)))) (q (q (q (w 0x22dc70581db0586 0xadc4bb86e500fa 0x11fc241409b8b96 0x317c07882ed10e2) (w 0x1c143f788450f9e 0xe1404d82f30e92 0xadc4bb86e50a8a 0x1a3410c409b8b96)) (q (w 0x106208dc36d03c6 0x1f445b81370136 0x172c15b89770dca 0x225408d899f03c2) (w 0x2e344de896500ca 0x1dc2b0829303f2 0x19606f85cb056e 0xdac1b282a31549))) (q (q (w 0xe1423f8a4a80ef 0x4cc09c894c80fb 0x19603280cc8137 0x26a206fc1fd0199) (w 0x46e1c6863b052a 0x13b2032c06700c9 0x4e40a7804d0dda 0x287c0f78a5c82ab)) (q (w 0x1b3c0aa416f8142 0x46c3f741558086 0x74c0b7854319f2 0x16cc1618745133e) (w 0x16042e088b7019a 0x1340a4411b9256 0x4e415e86c309e2 0x13e44bb811b0d9e))))))) (q (q (q (q (q (q (w 0x55455684ff1326 0x12026c0650086 0x4d4189411b886e 0x5be35e82bc82ab) (w 0x63606681db0861 0x68e4b6858d1151 0xaf20edc9370df5 0x25b203bc2c300ee)) (q (w 0x22b461b80cd056e 0x17220f0c065132e 0x22f406641cf839e 0x134406b86d883d7) (w 0xc2418a896303df 0x30f41b441f980ca 0x1fc0f1820d00ea 0x18ac03a41fd862a))) (q (q (w 0x1dc066815303fa 0x22a425381da83fb 0x1d45348c7511be 0x7f4283897712f6) (w 0xc2418a806503f2 0x7ac03b807f0142 0x33432080cd1762 0x76e13e87c680eb)) (q (w 0x34f418a89cd06d1 0x30c20f5c0770612 0x6dc43541f9825a 0x6de20f88ad1116) (w 0xd5446f80410199 0x1dc184829706d2 0x3320fec59b03d6 0x1dc184831512c6)))) (q (q (q (w 0x24fc38582348403 0x1fc050831705e6 0x152c0fc426780ca 0x348c13388991176) (w 0xc5c179806509a2 0x2840f0807f0142 0x8040db81eb00fe 0x1dc18b807503fa)) (q (w 0x9c4d7806280eb 0x35040e881ce80ef 0x167c4128a77147a 0x1c6433a88a9025a) (w 0x196c2e5811109a2 0x1d408c806501ae 0x1fc033823680ff 0x19403a811909a2))) (q (q (w 0x19c5d889bc80ff 0x19d40f741cf80fe 0x1d40328bb114f2 0x1fe0e7871900fe) (w 0x26f40d2c1c30349 0x22dc034806710e2 0xb443e589d91afa 0x3c44c98895129a)) (q (w 0x1d40828111022a 0x1403f83dd0202 0x18e46bd41cf80ca 0x25bc45481a30156) (w 0x29e4532896d007e 0x1fc08c811100ca 0xae470581010416 0xa4c03a80831576))))) (q (q (q (q (w 0x74606683dd0c4a 0x6341ec8c3701d9 0x74400281cf00ee 0xa4c55d82b91c16) (w 0x1d403281010c4a 0x82c04183dd0c26 0xcb464c40ed819a 0xc7c2ca81c30072)) (q (w 0xfc05080ab0dca 0x25b453281110b16 0x1d408c806500fe 0xe4033897a8073) (w 0x1d3201cc0750232 0x22b201fc005046a 0x27644e0859f0cea 0xfc445843d0f96))) (q (q (w 0x1d408c811101e2 0xec403f8039093e 0x1922055c0650202 0x19d445d418d80fe) (w 0x27644e0858d00ce 0x2ac0c682d10f96 0xe424f807501e2 0x9a055c10100ca)) (q (w 0x25920bdc9bd02f6 0x162c1d88161004e 0x1f2c24f8005007e 0x1ac314416185a2) (w 0x1f1c01382071ae6 0x41408a806512ca 0xe4076861300ea 0x19c0bd40278156)))) (q (q (q (w 0x46408880f102c2 0x3b401c861300ea 0x264a076c0ab00ca 0x2ac01380ed11ca) (w 0x9e032807f0072 0x85c0f181ff1331 0x1ac01382931576 0x45431f827d019a)) (q (w 0x26b201cc075020a 0x1a4033886f034a 0x257c11a8dcf1162 0x444078898d111e) (w 0x1401380750232 0x1a603280d7093e 0x334035c1ff0f09 0x1a601c806900ff))) (q (q (w 0x373c45381350ae1 0x14540b9895b0122 0x46408884d100d2 0x35c01c849f00ea) (w 0xae4705406980ca 0xa4c31280830432 0x8d46e788a5019a 0x1a43fd801503b6)) (q (w 0x464088811501ae 0x1424f8075020a 0x1ac4a6406980ca 0x26a403a8105022a) (w 0x1ae03480cd004e 0x19433a806703dd 0x162c1f185ce8123 0x2a5c6e0403f807e)))))) (q (q (q (q (q (w 0x264c01f89bd18de 0x206c4ec87ef0122 0x1ac4b2843d0f96 0x1a444a89a90aa2) (w 0x1d408c811101e2 0xfe0328005004e 0x19401f80770199 0x22a437d8236807f)) (q (w 0x284268867500ce 0xecc03280390406 0x1d408c803f14ee 0x2fdc4544069804e) (w 0x19c6d789fd12f6 0x338c36b8867105a 0x284034851512da 0x134453b80390406))) (q (q (w 0x9c03283b314ca 0xfc03a81190b9a 0xfc2e6897100fe 0xe601380750232) (w 0x19d4458403f972a 0x276456889ad1122 0x25c4078843d0f96 0xe4598888f0232)) (q (w 0x19401380750222 0xfc0c2895e80cf 0x46437580a112e2 0x19403a86d509a2) (w 0x2cc40138067131a 0x120c43740698072 0x1a44d6833f1066 0x206c3f78067131a)))) (q (q (q (w 0x2842a8803f087a 0x1b543758971111e 0x46401380391662 0x134403a80f10222) (w 0x11d40c8402780ca 0xdac02081b110ea 0xabc70f88df15c2 0x3343a887ed0526)) (q (w 0x22ec4e0812d13b2 0x127c26880271a46 0xe659882e9135a 0xa4c15a81d30991) (w 0x2cbc3ea80cd0e9e 0x226415782f30a76 0xba401c8bdd13de 0x1bf459885430202))) (q (q (w 0x9c14d875b093e 0xfe3ad86690073 0x214c31086171789 0x1f745928177101e) (w 0x167c1a08bc10fb2 0xec414d849f1122 0x22b45ee8bbe8083 0x2cc45d8898d0082)) (q (w 0xfc3728039004e 0x10a01cc039142e 0x1b5401c803f971a 0x1062b4881e8073) (w 0x1b5401c8005007d 0x2e34177817c8073 0x4b41c0840280cb 0x2f8c14988a90346))))) (q (q (q (q (w 0x25bc2f5863b019a 0x4041ee83b10c8a 0xbbc1d9865b12da 0x9c5c6804300ca) (w 0xd9a032c0390daa 0x271434c8b4f065a 0x192c00d858b0cde 0x2ec41498ccd12da)) (q (w 0x19437e84010dc2 0xe41d9896f0c76 0xfa033c1010daa 0x19c066403f8daa) (w 0xa645fb40678be6 0xa4c63a88a9025a 0x25b42c580cd1dd6 0x1d6c359897b1762))) (q (q (w 0xec4033896f0db6 0xecc0328101007e 0xe617780390daa 0x54201fc1130a4d) (w 0x85406640658272 0x1404042826a80cf 0x31bc22f869e80d3 0x1ae752867b01de)) (q (w 0x16f434386b91bb9 0x1c443798d3c80eb 0xa3c12640778d42 0x21627f846280ff) (w 0x261414880bd12c9 0x1fcc67582d1007a 0x213c42988951036 0x26bc1a089dd1876)))) (q (q (q (w 0x9c07885930072 0x70443b40918a86 0x35c43340ab838a 0x2f9205ec86910e2) (w 0x25f405080ed893e 0xbc2077c96d04de 0x140413541018dde 0xe454e41618106)) (q (w 0xb543f24173804e 0x744a6417382e6 0x5cc27b86930fea 0x5ce1bd87e706ee) (w 0x5cc4ba81610199 0x1f9c20b8411083a 0x105c208841d01ea 0x18fc52287c481eb))) (q (q (w 0x520b0c37706fa 0xa4c4528af10902 0x1fcc16d87e517c6 0x5cc3f186d7106e) (w 0x3343f380f502c2 0x3d677b87e6802b 0x3d40b0c2db0fc9 0x5606680150fd6)) (q (w 0x543fd865b02c1 0x2e3441540158fce 0x10740b98975002a 0x5620b84110fce) (w 0x1f9c20e8b8d12e9 0x3d60b984170822 0x14820b0c5010631 0xd64002417388c2))))))))) (q (q (q (q (q (q (q (q (w 0x5ee61b800482ef 0x11320c2c6cf05bd 0x13fc207418d8a12 0x68e1a48bec8323) (w 0x1b2a0d2ccb50009 0x12454141cf8d9e 0x76e013853c83a3 0x14420f0c6730ee5)) (q (w 0x190c57f41e383ee 0xbe136802e83d7 0x24e20fcc52514f1 0x17ac45a84450dfe) (w 0x17cc33380cd00c6 0x2744784847107ba 0x18ec24f87e90fb2 0x332031c385000a))) (q (q (w 0xa2c06641fd8512 0x80614080cc83ff 0x332101c27f0199 0x20c066420b841a) (w 0x1ce03980cc8107 0x3320fdc1fb0199 0x84406642098412 0x33610b80cc841b)) (q (w 0x54108c02714e1 0x183200ac0f5129a 0x20c20340f580f2 0x84210bc501042b) (w 0x2b24710421185ae 0x85210cc5eb18da 0xb8c19542158a12 0x844370894c846f)))) (q (q (q (w 0x5dc3ad87ea849b 0x144c3fa87c70762 0x2b9c3f1824d0a06 0x1bf41bb8bb10ff6) (w 0xe43f287f9002a 0x2cc420e841106f6 0x27fa00ac211129a 0xde4316417785fe)) (q (w 0x1b343f5837d0cf6 0x125438d42118fd6 0x7fc1008228849b 0x24284839a84cf) (w 0x9b6041840884d7 0x1a82137c5ab0b49 0x9c6248865f071e 0x5213ecb7b1cbd))) (q (q (w 0xb34032427f859a 0xa06083801480cb 0x5aa143cb491b29 0x1c741438d750aba) (w 0xa26098801482d7 0x5a45fe428b826a 0x6e4572818a82d3 0xf2c39c8630851f)) (q (w 0xa565bd8e868527 0x15fa14bc48d02f1 0x1e415f42999b42 0xabe03c85f48543) (w 0xa214cc4a90531 0xa941504029805a 0xb5408c402d8aea 0x339c16a840a8567))))) (q (q (q (q (w 0x3464265800b0012 0x24845c586b50566 0xe4153400b8072 0xa9c157800a854f) (w 0x1e42ea86de8017 0x444077888a855f 0x265c0a680ef81e2 0xe449086df0d8e)) (q (w 0xabc4c58063024a 0x256c598898d09a2 0x248416a800b12da 0x2f4c033400b8072) (w 0x1b4c0f282af82f2 0x134463041e5826a 0x39c16a82a08567 0x19c16a807881cf))) (q (q (w 0xacc073801500aa 0x50c031898b03ca 0x2cc44c68125028a 0x25b44ad80391242) (w 0x19aa073c00b0a16 0xe4490812d1606 0x142c4b6849f000a 0x7fc0bc41438016)) (q (w 0x50e0a188ac83cb 0x2cc410282cd03c9 0x7fc10642a18442 0x7ec00a41ff8542) (w 0xafc15182a50452 0xb5401c892101de 0x142c01c892109a2 0xaea077c1ff0016)))) (q (q (q (w 0x14411482a30356 0xd7c3fd41ab83f6 0x265c47882d50356 0x39c01c892101de) (w 0x19a073c1ff0286 0x39c1af8015059a 0x109c2d140e7854e 0x1b9c1f58a85168e)) (q (w 0x1ee455c8b370dca 0xb3c4ec88091046 0x388410c87ff100e 0x17ac31d8063070a) (w 0x24f415380791316 0x26344ad83b1131e 0x25b4002849f1662 0x50c0d0800b0a16))) (q (q (w 0x39e073800b83a6 0x245bd800b055d 0x2e5ca8b3101ce 0xb6416b80271241) (w 0x2e00580e79326 0x2bc2077c5f90e11 0x1b3c0e64143871e 0x148c21c84928343)) (q (w 0x1bbc33181010e1e 0x6ae6db85f08203 0x5e20e6c67b0525 0x7ec02582290c0e) (w 0x1a04023869e8097 0x68e29d81a2808f 0x38a0ffc31d06d5 0x197430d8a7b0e66)))))) (q (q (q (q (q (w 0x37c72340e38f62 0x4400980148527 0x159c2ab800d801a 0x4e2d5893a8023) (w 0x2b1c31b82690171 0xff427f88bf079e 0x247205cc5ab079a 0x1b243f242698cb6)) (q (w 0x1d6404642a18d56 0x62c0c7815b003e 0x23603c8610803f 0x1b3c2d684471bbd) (w 0x336459d825e854f 0x73c006425f8cf6 0x832042c191010a 0x169c2f141918096))) (q (q (w 0x121c00641cf8aaa 0xe3c66c8bc30567 0x3215bc67b07f2 0x1066008c030082) (w 0xb3415ccb7b0029 0x8fc1228178857b 0x9164fa891c847f 0x1532167c00b12f9)) (q (w 0xc440d542db8c0e 0x12bc30e83510d8a 0x15cc080800d0b6e 0x6ae36786ef00de) (w 0xc3c161837f06a5 0xae40bc42df80f2 0x153416082010322 0xae603c835f0222)))) (q (q (q (w 0x18f412282d70355 0x6ae16c891b124a 0x3c428d83d10fad 0x1e415c82df10fe) (w 0x18f416b860f1246 0x24744928d07105e 0xb640d5892d1236 0x2c400641ab97b2)) (q (w 0xb0616d86328163 0x6ac36a80850849 0x28320d5c6dd05b2 0x3b7c0fe8609139a) (w 0xabc38a801483fb 0x79216dc1390266 0xb6c0a841e58c0e 0xb5c0d580830a02))) (q (q (w 0xb6c16c824485b7 0x277c5b0817e85bf 0xaea170c5431036 0x99c0da83bb05ca) (w 0x5e402a88f100a2 0xabc6d981e500ce 0x127c6e788a10106 0x1e456a82b910fe)) (q (w 0x248449683230a86 0x6ac16c83e1123e 0x6ae16d82df05ae 0x6ac16fc2d90849) (w 0x6ae48b86d505b6 0xb6e2878083097d 0xbb60338059055d 0x1842178c5b70019))))) (q (q (q (q (w 0x77c330817907fe 0x342db84af0102 0x1b3c1c7821d17de 0x6ae36e81aa8613) (w 0x20c10b839d00d1 0x85e2218739078e 0x21ec0348d7508b9 0x1abc0e680830a02)) (q (w 0x338435f83c70cf6 0x54c09882bc80d3 0x8ec03a800c861f 0x8ec00640758cf6) (w 0xafa11dc06f0202 0xa4c28d82290546 0xc4e2f7809500f2 0x84218ac2a30575))) (q (q (w 0x28203dc48b00f6 0xc5e366867b0476 0x246c189860f1245 0x1b3418b82d900d2) (w 0x33218bc1ab05ae 0x2f6218cc20101be 0x144774317862e 0x31c108431d862e)) (q (w 0x11041498dd90452 0x17bc04a807907ea 0x2560e686cd0e32 0x18648d831300c1) (w 0x16042c68b871141 0x1c2417982a0818f 0x206c4ef811b0bf2 0x46e49181cd0a86)))) (q (q (q (w 0x101408a810506ed 0xeac09284750292 0x1fbc59b84d90b9e 0x8a4063811b0fb2) (w 0x1b3404181e50632 0x73424f85430cf6 0x247c1228061012a 0x6ac366831d05b2)) (q (w 0xc5c167831705ae 0x19ec5e1807480c3 0x9c0304075871e 0x30c16f406185ae) (w 0xadc03081ab0daa 0x892030c1ab00c2 0x2e1c51d8d3504ce 0xfe433d86cd0b6a))) (q (q (w 0xb64013891c818f 0x1d52030c2d700c2 0x46e2c3839502ba 0x3284037810105e1) (w 0xbdc660415d8d9e 0x84601389228357 0x19ec1fc883d0019 0x9162ad800c844b)) (q (w 0x1b3c6ab806f0296 0x54014815285bf 0x13e408c8cd1005a 0x2baa014c4a90d9e) (w 0xa1c0b58a8f1566 0xaa20b5c71d09ea 0x5ac1fb82a50146 0x139c2f88a8f0c02))))))) (q (q (q (q (q (q (w 0x13d403685e519a2 0xa416f84a90d9e 0x52014c06105ae 0x2fc08c802d16fa) (w 0x2cfa016c4a909f2 0x19ec46982ab0526 0x1843e4802c8147 0x11a014c2d70052)) (q (w 0x1a0439586f704ce 0x13cc02484a9054e 0x18401480c30d9e 0xb608b80148053) (w 0x12a427c811901d5 0x16dc00682d7008f 0xa603080290b7a 0x228205fc0830559))) (q (q (w 0x3ae055887f0376 0x2c66e880b1019d 0x320b5c0fd091a 0x12346e880b10912) (w 0x1fc01986108163 0x28ca019c66103be 0x1fe2c784770ce2 0x11d423f816b10e1)) (q (w 0x1a140d3800c82d7 0x69e35086990d72 0x1b3c0a58d5701a5 0xbec03880148297) (w 0xa4472e801480e3 0x32143c083180a 0xa46235823d0026 0x247449085431259)))) (q (q (q (w 0x8e432e81a6854f 0xaa6356897a834f 0xe3c11c86f1034d 0x1cc05641a781d2) (w 0xa02039c11d011e 0x2f5c0b38d7900ca 0x2b626889770952 0x26ec299814303da)) (q (w 0x4764c982d51256 0x54c0a681330579 0x22545eb811302cf 0x4742a1854b12ee) (w 0xa0208ec4d11326 0x7b627f806504fa 0x43c675809b0ae1 0x7b44bb8551112a))) (q (q (w 0x5044dd84ff02ce 0x43e16a892b023a 0x43a020c4ff0081 0x37942e2410f971a) (w 0x4761c781a70cba 0x59e2b7855d0019 0x52e03785c50295 0x5e20d3cad30019)) (q (w 0x7420f6c6111d12 0x13ec11e887915d6 0x181408382bc83a3 0x26a11cc13702a2) (w 0x12a414c8185118e 0xa0636784d117ae 0x194514818d0029 0x20c28089770952))))) (q (q (q (q (w 0xaae6d18d188533 0x2b408e85c504aa 0x2f5c254892b00ca 0x8e212ac4d112ee) (w 0x22dc11cc4d117ae 0x2bd441f89fd13ba 0x22544bb82551376 0x1a9422442559326)) (q (w 0x56c0ac842f0112 0x62c0c784c1165e 0x1fb43b7881b13fa 0x11fc2e887f70fde) (w 0x63e2c981bb01f2 0x83c63b8035005d 0x1d8c234836b0292 0x1da017c38f01fa))) (q (q (w 0x197453d8e250872 0xbcc1588283133e 0x225407c84b71256 0x31dc0188a54806b) (w 0x11a41b5809b041e 0xe3c07e802f0ec6 0x21c401a818e805f 0x13bc45b8341005e)) (q (w 0x2254495894b021e 0x39443840359326 0x189c0bc83e701fa 0x72c35481f7076a) (w 0x1f3c00184c1165e 0x21143f7880b03a6 0xc0c57a82e10d4e 0x43c1c780351376)))) (q (q (q (w 0x225407c892b135e 0x26a44b282551326 0x2f5c0328280806b 0xd44de814b09a2) (w 0xd8c67d89cc80cb 0x3961c780778342 0x63e1068bad02f1 0x34c3f98d131865)) (q (w 0xad404087930b02 0x43c0c781d303be 0x112040c38f0536 0x7d409583b500be) (w 0x2b9400f8743014a 0x2a140ad8157081a 0x20243db86530316 0x1f2c3e885650ede))) (q (q (w 0x18ec0eb81d50faa 0xa0c2f58c5f070a 0x68c1818081133e 0x22dc0dd80e51376) (w 0x26bc087838f152e 0x3e449589a91296 0x26f40328977112a 0x7e4c98965006a)) (q (w 0xf3434f81730139 0x25dc05685c50cfa 0x5943f74035871e 0x3e407185d1133e) (w 0x164c23f8035096e 0xbc45b8871036e 0x264c44a810f09de 0xd64958075137a)))))) (q (q (q (q (q (w 0x5b45078caf0369 0x198432f80bb0452 0xf406f80fd057a 0x8340bc80e10c22) (w 0x12844cf837f012e 0x130400181d30946 0x3e4353817f18be 0x22dc09b823912ee)) (q (w 0x27f43e787f313ba 0x2bd441f8845108e 0x26f401a89bb0606 0x26bc087838f00ea) (w 0x7c4c9892b112a 0x171438b401f92ca 0xdac1398236806b 0x5041c7836908a2))) (q (q (w 0x214022c4ff1802 0x112032c92b003e 0x24ac00f806500ea 0x11dc1d7401f85aa) (w 0x19633e80b8808b 0x182c3c4824f0409 0x49c0ac814f0e82 0x29c0c581250256)) (q (w 0x22c04387710eda 0x28943c787930112 0x60a040c29b056a 0x1ccc1b181f10012) (w 0x3e4438808105e6 0xa6401781ff096e 0x43c1a08c3b1376 0x74c06689af1296)))) (q (q (q (w 0x22540dd838f02f2 0x9dc45b89bd0b26 0xbe00f85010106 0x81400488d11101) (w 0xbc18480770346 0x14041c78083019a 0xb544c9892b003e 0x33439c819c8013)) (q (w 0x24ac1c7808302f2 0xefc16a801f0012 0x940d64009803e 0x4dc258816309e2) (w 0x39c45c282bc803f 0x9635b86b5026e 0x26bc07884eb19d5 0x53408182bc805f))) (q (q (w 0xaf457e407782a2 0x1de03b81330136 0x194c7058033133d 0x1c041808b9d05e6) (w 0x296c56587050356 0x1f2c55c89fd108e 0xce372838f1296 0xe73c8a310005)) (q (w 0x160423f8b211389 0xaf407e801f10e2 0xcc0178e71004a 0x1b9400184f912ee) (w 0x259400481431376 0x2f32019c10f1352 0x7c438858108fe 0x39c401282bd01fa))))) (q (q (q (q (w 0x1c1442287cf005e 0xcc196836105e6 0xc27c8977071e 0x240a189bb0dca) (w 0xe08789a912ca 0x3440a4808f0135 0x11d423f887101fa 0xc45b80911646)) (q (w 0x259408784f912ee 0x240a189bb071e 0x7e03b80088007 0x7c0018edf1379) (w 0xb544958009071e 0x140400f40039326 0x9b2001c003004b 0xbe28084850782))) (q (q (w 0xc019c4ff003d 0x20627f8a388007 0x51c67587390199 0x6b404c8cae810b) (w 0xc2c114846f032e 0x58c61486c10526 0x21c423f8b23116e 0xb3407e84b102d2)) (q (w 0x1b440878149057a 0x1d44de81431376 0x7c495838f010a 0x21c2043c0090006) (w 0xc2c018847f033e 0x22dc18c81791646 0x21c09b809b028a 0x13e44dd89bd010a)))) (q (q (q (w 0x7c1c7814300ea 0xc004810f1256 0xcc4b2899305aa 0x1192001cb8d004a) (w 0x26f445b8a970696 0x3822004c58b0b1a 0x7e0a88153022e 0x11d407e85ed019d)) (q (w 0x381c2eb80e910e2 0x212c0ee87ed0a66 0x22540dd8009071e 0x259427788b70286) (w 0x24ac27788b70682 0x7c46308294804b 0x1424041817903fe 0x13bc1c78985004a))) (q (q (w 0xc0c4892b023a 0x203c23c81c8804b 0xec41f987dd16fe 0x252c4b2864f0716) (w 0xd40f84031930a 0x20c10e817904d6 0x26f42bb89a90062 0x267c44a81bb004a)) (q (w 0x4740a18009116e 0x2614495838f09de 0x26ec004c0030312 0xce0398e08804b) (w 0xc3422b8b9f03d5 0x1fcc32784dd074a 0x211c4ec89fd0732 0x252c2a58af5107e)))))))) (q (q (q (q (q (q (w 0x26144de858b12ca 0x185410d40358006 0x1e9c15a80ff0722 0x1efc32a82330eca) (w 0x147473c8bd1081a 0x1edc4298703138a 0x1f74592874f13be 0xec432787e10fb2)) (q (w 0x162c4b289af1296 0xa6c3728003130a 0x5e41858c6880e7 0x11fc03989a90632) (w 0x14dc2a3803310e2 0x12dc4de89650a66 0x44c0a48e09002e 0xe3c54b8035112a))) (q (q (w 0x276432786188067 0x5c0198705107e 0x25944a581491c12 0x1b9400189850b16) (w 0xd444a8113137a 0x274a00bc38f152e 0x42c26681990636 0x2c42019c163095a)) (q (w 0x21c423f80330a66 0x44c00b82bd01fa 0xc4c2858b12ca 0xd444a89bd0dca) (w 0x25da00bc38f152e 0x26f400b807385d2 0xe3c0018985152e 0xa7c0bc401792ca)))) (q (q (q (w 0x1ae1c7867b00d6 0x48c1b482471399 0x11d423f88711796 0x193c4ec87ed0ba2) (w 0x25941c7806b1352 0x1a9433d870680d7 0x276432784d91352 0x17443f787ed13be)) (q (w 0x1ac07e887108fe 0x1bf42a581bb006a 0x22dc2c68965071e 0xd60018985002e) (w 0x1ae592885313b9 0xc2c39c80b71299 0x26a418c80cd18c2 0x16341c7806b0c9e))) (q (q (w 0x26140898149116e 0xd840ca80c880d7 0x28040df832d10e2 0x1ac2998167127e) (w 0x1ae45b8985071e 0x27f41cc830d03d5 0x2dfc3f685470762 0x381c1838b130716)) (q (w 0x1b942c6847f037e 0x3f4035807280eb 0x7f44de807510e2 0x5c45b8035112a) (w 0xc4c2894b12ca 0x25dc50a801e802f 0x150c14e89c8803f 0x162c372801f006b))))) (q (q (q (q (w 0x225200fca97137a 0xf7a035c9bd13da 0xd44bb40738a12 0x26f4372806b00e6) (w 0x20c00f88b70b1a 0x26141c7801707ba 0x8fc34c40358006 0x1ae1c7867b09c6)) (q (w 0x53c10a84c50a61 0x3c02a805902ea 0x1a641b18729040a 0x7c4111823f0482) (w 0x31437a806b04d6 0x142403680bf1056 0x20c0bc80cd0006 0x7f40d1838f043a))) (q (q (w 0x154270897680ab 0xd40fe88950a96 0x20c00f88b70b1a 0x26141c7801707ba) (w 0x9437e892b0006 0x26ec27781a8802f 0xc4c280171256 0xaf407e8032803f)) (q (w 0x25dc44a81130292 0x9629985430a96 0x20fc4fe82c91389 0x26f42c586e50e0a) (w 0xc4c2838f152e 0x5c092801f004a 0xc4c281a91256 0x6a40044017802e)))) (q (q (q (w 0x24ac001898509de 0x14cc0cd80248013 0x44c057816b1bc6 0x1fcc4bb8303112a) (w 0xd8419689c510a6 0x5c179892b071e 0xba400489bb0b16 0xc4c289bd12ca)) (q (w 0x7cc07e80cc803f 0x4b470382d310e2 0x1e643f9801f116e 0xcb44e2885510a6) (w 0xe3c00489bb06c2 0x5c179892b0536 0x26144de858b12ca 0x244dd401f8006))) (q (q (w 0xc0c0fe88948013 0x5c495801f0012 0x1cc09d8976803f 0xc0c44a801f0106) (w 0x240018985002e 0xc0c44a81fd137a 0xb5449580170012 0x5e083802c8013)) (q (w 0x7142a587231499 0x9607e80b0803f 0x38242b880170299 0xb64c9827d0a0e) (w 0x7ba019c03f1325 0x56c3af403583fa 0x9c40f640558b2e 0x208c15a85f7133e)))))) (q (q (q (q (q (w 0x31e43ea87cb0e9e 0x25dc24f80f90842 0x26f413986e5005a 0x26ec14d8003130a) (w 0x92444a82f3077e 0xda4171832b0482 0x264c1c7836b0cb6 0x63a016c92b0012)) (q (w 0xcac120802d056e 0xda4171865b0a76 0x244c9838f06d6 0xd44bb402d9256) (w 0x24ac016803317ba 0x244c98003130a 0x158c0c4400985aa 0xce01c85c6805b))) (q (q (w 0x247201ac039125d 0xe448d40598072 0x1ae2c184ba8073 0xb5400482ef00b1) (w 0x1d619e801480db 0x2162c185890391 0xb3a043cb950071 0xcc004408f9762)) (q (w 0x1b4001804305d2 0xc04780090eb6 0xb5400480870012 0x196c48f400385ae) (w 0xce13489788013 0x26d2004c009130d 0x1b6317863107aa 0x21e4be8029132d)))) (q (q (q (w 0x1d52047c4910565 0x115464f8d3908ce 0x25e2b682448123 0x1162004c00912f9) (w 0x74019409980c2 0x2612d800901ae 0x247a019c06112f5 0x97c6ee409d8e62)) (q (w 0x29e041824c814b 0x292056c501050d 0x29611284870b62 0x246a012c3f10049) (w 0x2be16c891d05d2 0x140409b8161034d 0x2d9c0e7800c8163 0x14e283849900a6))) (q (q (w 0xc03c85351b51 0xc05080030232 0x2e6001845a816f 0xc15c81e90651) (w 0x32600183708177 0xb0c15f82a30175 0x46401380790a6a 0x2de00180b70dfa)) (q (w 0x156252853f00a9 0x2ee00182a50219 0x6bc05a81711055 0x8040c840b58366) (w 0x6440828014819f 0x148c18880370402 0x36a404685290a6a 0xde00180790cba))))) (q (q (q (w 0x20c0338bf3055d 0x14040018079042e 0x1afc55884f0811b 0xaec15f82f30a36) (w 0x123413386470546 0xb3409c817905da 0x1e42ea8313046a 0x1b9405b82b9011a)) (q (w 0x2dec15740d18006 0xb644de40d3802a 0x175418980d301a2 0x1e405b835f011a) (w 0x2e401b80a10006 0x3c417040d18006 0xa8c55182bf0fde 0x5e4246826710e2))) (q (w 0x259418980d3059a 0xd7c44a808d05fe 0x1b3c4bb85430572 0xdc05080d100c2) (w 0xc05c8079016e 0x1a3 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,990910679572586548),(1,53),(2,8322211925),(3,7261949488229923806966666618282000),(4,9335016339795132284992),(5,15033172055),(6,14631420108),(8,139103322218702),(9,1013430876934693071),(10,9798992004),(11,14295408774),(12,172884214037704915515739414656665107464221),(13,948327659004351385512732008535),(14,139102516093015),(15,37782510954693659789369373),(17,4685909891720541642780),(18,1148535013639430289),(19,1581108),(20,17114521721),(21,139649050722388),(22,9335169517714511937656),(23,14430101705),(24,2765583719557137368244853642566498690418319382),(25,116556689252436),(26,139654687866944),(27,2072805),(28,136902620020800),(29,9408979010358151995444),(31,15101239453),(32,15101255837),(33,14362280022),(34,99135754595091017147949124),(35,118211795853364),(36,123709488275657),(37,837766298922442804),(38,631424380373002425892116021300),(39,67),(41,140202833780881),(42,15385147557460805148701),(43,123616576058105324443631633),(44,136903425425472),(45,9150296699128104280149),(48,17114497145),(49,3800484190580992712726),(50,127008694264015),(51,11141415048),(52,140203236450505),(53,4612122917624860868640),(54,446491343988927130693065823062946577195016),(55,140204712845519),(56,5866771763054439973009),(57,117111478526088),(58,68916741670850387210453124),(59,1117011469273374840),(60,15369281588),(61,1040442024640192638),(62,250093207781356225952315768849),(63,38387195238936259928244256),(64,123709488226439),(65,1646729),(66,59485508650031222471748629415198269506),(67,1008875593884500054),(70,15369691337),(71,15101280465),(72,8215247437653889348809568934952989),(73,1135024762164027444),(74,1148544913942061108),(75,139103053717710),(76,1139528367697019001),(77,1117010915222388856),(78,136353803845696),(79,1878070867628875802),(80,16912449588),(81,9408947490108697198764),(82,140203236565217),(83,127008694264009),(84,556749474090244277097970156648469169831942),(85,711654509541597217),(86,14430052509),(87,64080448001965785644539991),(88,1108003719524982943),(90,5030587288745284379335622629843064),(91,1876181),(92,1753174),(93,14295531667),(94,9150598488138068394000),(95,118761551667401),(97,140203236532439),(98,117112150016204),(99,140203236532383),(100,7859029134062751219859),(101,8486403099393105141824),(102,11812520072),(103,837765748965302324),(104,1117018608179527745),(105,126454844244102),(106,9335160511064878801074),(107,123703179010133),(108,10404368998033204142103),(109,1139528367697166352),(110,9408969986661927780404),(111,15503581351),(115,16644833376),(117,864778000343506977),(118,38388006850642804872552468),(119,114852565022341691370676284),(122,125909249589300),(125,8265145769249180598430),(126,1187977),(128,1148557009710850100),(130,10000425012),(132,968361341596360756),(136,10537312308),(138,10000310324),(140,14295408692),(141,8215247431306696700396243467370527),(143,139102516387892),(144,117107988668468),(158,118760745984135),(159,1040457423105220809),(165,9408979024651468054648),(170,110511590113415),(174,1148557007630352436),(175,139099228053556),(179,121510330744989),(180,7748474770410060284051),(181,614084151809489360198329573449),(183,138001326964788),(187,38388006895682650913644573),(188,11812503688),(189,69824827531295),(190,138552828133500),(194,9408875425917187055816),(195,16783410208714565355257269412828520470),(196,1139547059529613432),(198,117112082866309),(210,12986944728738264948768),(212,1116979577060253719),(216,13960208573),(228,59485508650031222213458178638443257922),(230,140203236335751),(232,1139534415212912816),(236,1315079681447600132),(237,972888031101452340),(238,38386973855493774584840214),(240,4686022491058282995759),(241,3837386691975114801159),(242,11610947636),(243,14020097521897586565149),(245,33551455035463848864268334),(252,102767844923409111796301876),(253,11745419399),(256,1450159),(257,11879702673),(259,1035953272043544681),(260,11208532105),(261,11879620745),(264,125351036977204),(265,4612235510914549817373),(268,257522661737848336671320621092),(271,1751958533056086060),(275,1135037413527888044),(276,12483674284),(278,14020088501504192159789),(279,13134550210374361554989),(280,126035202730826948493983789),(285,9408979023553499947060),(286,1139534415481471191),(289,8412616123098266935360),(293,9150598488138068492316),(296,13208337187768912715823),(297,86441664311034065799340054),(299,1648378493358686257),(303,140204578758864),(304,5571461702996110008402),(305,14093884498192760291359),(306,2576175538225075449395465035399212),(307,1523889),(310,118761216090310),(311,9150598493086072537208),(319,9799016580),(322,1139528367697264668),(324,87421308944516),(325,10671546500),(326,309514329740850458243520241686),(327,25942836127355921462632722268036149248402267545620),(328,9335065933273747882199),(329,135255434215599),(331,11007041672),(336,864794491541258292),(337,12550823988),(338,12013690932),(339,9298167936027263213632),(340,9372081013107238641757),(341,8412688192243150422164),(343,126454844162182),(348,15369216052),(349,103366039732276),(350,1196169),(351,97867541938228),(352,1148513573162688564),(353,103365100077108),(355,140201625485471),(358,1122439),(359,15034138720),(360,1531277205459083284),(365,123708548292660),(366,7707630123939939599821518391328796),(372,572010484829167689),(374,126457193201800),(375,2040021),(380,1135037413527748797),(381,87421107708039),(382,14020088513049668362285),(391,118757927346324),(392,139100906020916),(393,9076838541687332077620),(394,103366643712052),(396,15503581320),(399,4686022487209253527581),(400,103915459944500),(401,8486529200182671515712),(402,139100905775156),(403,871567821409348409803521130527),(407,1819512527936544812),(408,15385471835326009483324),(411,9150598491986426708088),(417,986407079945412756),(418,38386973832971928358608918),(419,76774980764686125540491406),(422,8744747601617900642452),(429,1032479775533247790653549084724),(431,11007057972),(439,123709756710964),(441,32039670540121858879045636),(442,29319587432472646057697300),(449,107599010100150317097787465),(451,139098758209588),(452,4095636594410358423596),(453,3579060206902842753046),(454,126034354072506568654004260),(459,8523395679932774531204),(463,115154243088435036375621705),(464,1013424278858154120),(465,8523413693781125963953),(468,1026937276964839556),(473,116556286443604),(477,9408839381174766108724),(478,972895180477939845),(481,127007486189734),(489,139100167577652),(491,963883583378350214),(493,1035945575865442438),(496,1139528367697559616),(500,76171071419347652396064904),(503,9298185948227756982471),(504,1148538315798208669),(507,66498779337646440899985460),(508,140203236532443),(509,1135037963283595461),(513,31133566534276588088115231),(517,135800693096500),(518,15053020595190753755202),(522,1860055372158091323),(525,124826276812127629019258942),(530,9150598488138068787264),(532,114860939934234693262360653),(534,309515538777373061912037949457),(537,12986944728737325260817),(538,126035128835749417312296977),(541,4685864854623413854237),(553,9298199461219823001693),(556,1144053407936053374),(557,14362001460),(566,14362001473),(569,12544240881519320178708),(573,9371972920119111884869),(574,15938549880221713530900),(582,1450129),(583,1148556458747240655),(589,10067542161),(602,981902380739747986),(604,309514329740872988338835390496),(606,37782068079683264107937804),(617,990910679573217332),(618,309521885785499995704404811836),(626,103915527053364),(628,999917878962077846),(635,118211795779636),(638,16711950551),(646,16711950537),(651,139100100599860),(652,97868145918004),(655,76169411045731338307141684),(657,139100905914420),(660,124807187562548),(661,86321730224180),(662,1013428676904648840),(663,118207835955252),(666,124805576818740),(672,1032498816114906718314271637556),(678,95668518756404),(679,7896012694752540540980),(687,140204712501300),(693,74357719596934553090506952),(697,1148557007630098484),(698,8412688192242478899252),(700,1139542110049198132),(702,14362001472),(712,959364588843016244),(724,9408965512752537133215),(727,118760745771060),(735,1013430876733325364),(737,12618036868862106591305),(746,9113723013288842002484),(749,68916741616795097188433972),(750,959351393092788276),(752,139103322087612),(754,968391031362986036),(755,120960709206068),(756,135802303709236),(760,15436906723),(762,136903493189684),(765,118761685409844),(766,118756987674676),(769,7221164292125854213384987365376036),(771,11611185204),(775,37783396429939893804277812),(782,77078356052838589326934068),(783,9408979010354058264628),(785,108202919607636519910301769),(792,130857387475110),(794,103364630306868),(802,1139547610292060360),(805,314474552969101674194794111049),(807,846825948168123464490605592598),(811,16711860310),(812,257522056942897136030431387656),(813,16980385985),(818,314473645684251962642765398038),(822,117110606282804),(827,1648378493358686254),(828,1648386740299874350),(836,936844940431990920),(839,29319919527919614859411478),(840,990910679572701236),(842,117110606028852),(846,1062963875161702575),(849,116009483796532),(853,12617556020),(861,37783396429933295929032733),(868,12617670708),(884,8781614059370522738822),(892,9408947487359112798260),(893,4686036011203080937503),(906,11074052148),(913,4612122919273859915805),(914,136354743484481),(919,125357211459684),(923,1918587496001439842308),(924,15503515783),(926,1787965337157812228),(928,1823994134176776196),(929,1842008532686258180),(930,124807187431476),(932,15385147558010427047996),(936,31133234447846165530722324),(938,14942340130748496445506),(939,210015244501051),(941,2089209),(942,3547409),(948,3350811),(949,2048751176628746425861783922286597),(951,3547421),(954,3547423),(957,3219749),(960,3350821),(963,4665484109443757495728421985124487),(977,240188780329896536974230421536),(978,3547457),(982,123708548612232),(986,3449161),(988,3514697),(992,12987070831176427577376),(1007,309517654471344368206515503124),(1017,3514721),(1024,126034501659974905484714052),(1025,3449189),(1028,3383655),(1037,3416405),(1042,4464575988282216226838),(1048,4612231011163079073852),(1084,139103322087600),(1129,1148555359436914878),(1133,68916741666347340694462600),(1142,1108012517094449353),(1144,140200551743647),(1177,8412616104406569263134),(1178,1135030266232430748),(1193,206716307021897),(1249,623979815212817127169307402387),(1256,3416421),(1260,3383639),(1263,3416445),(1264,38387896215219308503482400),(1268,118760477458565),(1273,9335115471769868869780),(1278,3383679),(1290,119305065365576),(1292,119305065463880),(1294,4686036011203483730014),(1304,3137889),(1305,38387453493361538668937248),(1312,2941271),(1313,2892117),(1315,977386677893398592),(1329,1720444885033271361),(1340,1116974629257904180),(1342,118760477474949),(1344,262470492037476332793191841836),(1351,968384434159108228),(1361,12986944727637813633041),(1365,119310501478486),(1370,14093884498192760496193),(1386,125907840344228),(1396,1540298698364862486),(1408,3449175),(1410,257520848017045989605989679112),(1423,272378244514564324466885181462),(1426,3514711),(1432,2040039),(1434,8412616123095850721344),(1439,140204578291884),(1443,12544240884268099321929),(1447,1135037963283333292),(1457,9408956492908697215096),(1465,9408947493956786569375),(1469,1122437),(1470,14496727173),(1471,29319919505397767626555414),(1472,29319661219450038192955414),(1478,2040023),(1482,2040009),(1486,314470321470415540720478142508),(1491,2924897),(1496,2040033),(1498,38388006841633956551991325),(1505,15973589168),(1511,1616859343012642866),(1515,119311306784854),(1516,123158188204128),(1520,9408965512753745215647),(1523,1144001726661034110),(1529,14496882823),(1530,14496727175),(1542,2535603290470878943056945564057636),(1543,14496743557),(1558,4686036011203080994878),(1580,7674638255618496987271),(1581,38388006873161902521286687),(1583,12544240884268099248148),(1587,314474552120375782775898505247),(1590,13208332683068834390054),(1600,14093884498192089227295),(1612,38388006895683750760792096),(1625,7674638254518985359493),(1634,1720444884831576111),(1649,37783396443450691880722449),(1674,8523368657784785150088),(1675,1117012568382709880),(1676,68916741670855888258367620),(1680,4612122917624860639254),(1689,564566552341255224669725327508),(1702,68916741666347340694356100),(1707,140204712829133),(1714,1067478469435760772),(1723,881501563393400308432514744324),(1735,140203236311206),(1740,9335065929974743072916),(1742,15237582629113283928146),(1748,139103590695076),(1751,118757927297159),(1752,36573843403010710727557149),(1764,15385147560759206117436),(1767,3579082729299630088221),(1774,140204511650014),(1793,117111478452360),(1796,1116980128896811128),(1803,1540340480276619286),(1831,3579082729299630366751),(1834,120960574890117),(1840,140204511649982),(1847,1315079681447600149),(1853,12618144960200965808201),(1862,12986944728738130272273),(1864,4665484110048257434146167604781192),(1866,1720444884832075841),(1897,15385039471619370270793),(1916,9408974511706864222412),(1924,13134550211474074664996)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2721147 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7ec29183150451 0xb340bc80670a2e 0x37c29140e18006 0x34c5bd86ab00ce) (w 0xc1af80e1002a 0xb3414b885e81c3 0x32c43f80d319c6 0x9c15c835f1236)) (q (w 0x2dc03c85d50626 0x32e00180a10006 0x148c18880cf01a5 0x32c6d4852906be) (w 0x2dc04685d50626 0x34405c800300f2 0x32e013892a811b 0x23600180d1011a))) (q (q (w 0xcd401181c51931 0x8e00285430b16 0x4d447880b504cd 0x34c0f2817916c6) (w 0xd7c04a808315aa 0x2a8a04ac00300f2 0x53c43881f91486 0x34c16681351b5e)) (q (w 0x259428a85d50626 0x172c03c835f012a 0x150c24f8e4f116e 0x25dc01189bd000a) (w 0xb6404684d1016e 0x3a3442f40958006 0x5e46ce848d0fda 0x1e415c808310fe)))) (q (q (q (w 0x2bc372858b093e 0x24740028061125e 0x23400180b7004e 0xc04a80cb012a) (w 0x2dc5ca8644811b 0x25604680030142 0x221a05acb950119 0xec42c582b9003e)) (q (w 0xecc02c895712f6 0x2e3422d86d5016e 0xe202cc0030eb6 0xd1a01cc2e90046) (w 0x16040bc806700a2 0x34c00f82cd026a 0x1e415c835f1132 0x116c4b483b1004e))) (q (q (w 0x2cc43ad89ad171a 0x393c45d8003011a 0x150c3ad8039006a 0x25405a8059093e) (w 0xc0468b8d08b6 0x2fd42fe8014806b 0x195a028c0030222 0xb644bb4059800a)) (q (w 0x9c48e8bb1011b 0xc01a80b712da 0x2d60018320812b 0xafa065c0030575) (w 0xc16140cf8006 0x38e001810481a3 0x482072c0030229 0xc15240e98006))))) (q (q (q (q (w 0x3fe00181d881f3 0xc92081c0030545 0xc26941058006 0x42e0018a78820f) (w 0x13da086c00309c9 0xc28c410f8006 0x456001851e8227 0x14d208bc0030a45)) (q (w 0xc084411d8006 0x48600185408213 0x372091c0030a9d 0xc2af40dd8006) (w 0x4ae0018572824f 0x15e209dc0030ae9 0xc2c841418006 0x51e00185ae8287))) (q (q (w 0x176a0abc0030a5d 0xc2ee415b8006 0x58e00185e482c3 0x17a20b2c0030bcd) (w 0xc1fb416d8006 0x5ce001873682e3 0x17ea0bac0030be9 0xc2fe417f8006)) (q (w 0x62e001860e8307 0xeea0c7c0030c39 0xc01d41918006 0x656001861e8077) (w 0x15320cbc0030c69 0xc2ea41998006 0x57e001815e8337 0xe1a0cec00303b5)))) (q (q (q (w 0xc08f419f8006 0x686001852a823f 0x1a420d1c0030cd9 0xc34a41a78006) (w 0x6b60018d768357 0xb7208cc0030231 0xc35141af8006 0x6d600186ba8367)) (q (w 0x24a050c0030141 0xc00c40938006 0x6de001836e8033 0xd6a0ddc0030b7d) (w 0xc08841bf8006 0x600180008223 0xf4a0e5c0030df1 0xc20541cf8006))) (q (q (w 0x1e6001807883ab 0x1b22013c003004d 0xc3a241d78006 0x5be001816e83b3) (w 0x1320edc0030e29 0xc303404d8006 0x7a6001835e83bf 0x4020f6c0030571)) (q (w 0xc35541018006 0x7c600182da83df 0x7920f9c0030581 0xc15041e58006) (w 0x3d600180f483eb 0x12a0fcc0031cdd 0xc0ae404b8006 0x7f6001821082bb)))))) (q (q (q (q (q (w 0xc4a0ffc0030475 0xc02342058006 0xde01b80a08007 0x24845c682d91325) (w 0x2fca023c027059e 0x34c166806709fe 0xe82033c07903d2 0x6a43a8420d892a)) (q (w 0x8340cd896517c2 0x35c2a880ed137a 0x19c05c824b084a 0xb9c07880471762) (w 0x40c06580cf05c6 0xb340bc82ed04ce 0x9c0f681e901a6 0x1e43098035016e))) (q (q (w 0x532023c037012a 0x51c145801501c6 0x2f644c94067827a 0x263459880e680f3) (w 0x81201ac047006a 0x32e09f86d1016e 0x9c02382d9124a 0xd406b80b9006a)) (q (w 0x32c4d440b9812a 0xdfc5da40cb89fa 0x2dc0f680f50496 0x2944de85ef093e) (w 0xdc06580431762 0x2ec402389a9012a 0x2ec449580b9006a 0xd601a80270172)))) (q (q (q (w 0xde45c865b1141 0x8a2023c05110e1 0x2ec44b240518206 0x5f402c8188812b) (w 0xce0198976814b 0x1da043c0871325 0x2c043407789fe 0x5f404c80a4816f)) (q (w 0x296013891c8133 0x464254802f0555 0xd40b28097005f 0x59c27c802e8173) (w 0x2252017c03502ca 0x98a065c2d903ce 0xb6445b40e78666 0x32c41f89fd01ce))) (q (q (w 0x21fa073c1650a66 0xbc07388a1063e 0x59429980a10dca 0x3205cc4f90172) (w 0x11b448f40e791da 0x247203cc0790172 0x56a03cc079011a 0x29f468c80b10d6e)) (q (w 0x43c00184f9026e 0x2c601a84a90232 0x19a05cc2d912ee 0x2e423640ed8a12) (w 0x2474058891e8173 0x33a03cc0790172 0x261205cc0e903b6 0x236a067c91f05b2))))) (q (q (q (q (w 0x53c07180e5151e 0x3a601a85010106 0x180a07ac8db02a5 0x4840b781d30a66) (w 0x2744088810502be 0x4fe3bf81ac827b 0x5e408e83a31a29 0x26c07281db01a6)) (q (w 0x20c07481390266 0x1a94769411d8a02 0x4e64f085d30fde 0x21c409b810900e1) (w 0x2592038c1c7116e 0x12c0664147823a 0x40c00a8267059a 0x4140e7819f03de))) (q (q (w 0x1c2025c5430142 0x264a038c1110382 0xaf40a4404b8096 0x22dc09b8109020b) (w 0x1c402581390b26 0x1e425b8111028e 0xb644c98335133e 0x12dc0a3404b806a)) (q (w 0x4fa084c07905b2 0xe3440087410bee 0x3dc079805f13a2 0x2a8c03e8b050fde) (w 0xe140e2854508fe 0x5423a8c58827f 0x3c407180e506ea 0x3c624680fd0292)))) (q (q (q (w 0x19dc12b825d0181 0x1cf41b988190116 0x13c41d583ed00be 0x1b44352849d1d2a) (w 0x27f43da89a9168e 0x3cc31d875d1036 0x1fbc3f687f101ee 0x2a8c03e813f0fee)) (q (w 0x26bc078887108fe 0x267c1c281c50a8a 0x163c45b8035026e 0x42409c85810b26) (w 0x12c44a8545038a 0x1e44cf8335009e 0x12e01a82d91326 0x17e2eb8a310ead))) (q (q (w 0x62c417813d0141 0x90c48d8b350dae 0xd44918921015a 0x1f602580791256) (w 0x3d2045c19d01d5 0x20c2808323078e 0x39454740ad806a 0x4dc0a784e901c6)) (q (w 0x36c42c085931142 0x1404041808b015a 0x22e43f8921096e 0x87c0488181013d) (w 0x3fc12787790efe 0x8411982f3022e 0x200409087f318be 0x20dc050881b071a))))))) (q (q (q (q (q (q (w 0x2cd436b818b105e 0x248c04582431236 0x248443f8545124e 0x24ac027807d006a) (w 0x8a2025c0790096 0x55c06882eb03be 0x1e60f7801501c6 0x342025c04b019d)) (q (w 0x6ac08c801503b6 0x22e0ed801480fb 0x12f2025c0270095 0x5e2044c3050112) (w 0x2e9c3e0409183b6 0x2e3402540ad8706 0x30432b804a8183 0x30617f84d48097))) (q (q (w 0x33e01a872f133d 0x69c06283c50029 0x2fc72a826d020e 0x1dd405440c58a12) (w 0x2c7c12c81f7081a 0x100c03f847f0fc2 0x259432783b10c76 0x15241a28475018a)) (q (w 0x162c26885330a72 0x7144d785eb009e 0x4b44958335112a 0x4b40ee804b116e) (w 0x22540e280cf116e 0x744958335023e 0x45c03e407f8096 0x21c407e82fb0d12)))) (q (q (q (w 0x1fb42eb843308ea 0x1fc07689650836 0x225449581c5066a 0x162c08c811f003a) (w 0xb641f0407f8096 0x2a602584d112ee 0x12c050800500fe 0x10241f7800c80ff)) (q (w 0xd404180bf1a2e 0x4ec2198046817f 0x4641a180bf12ca 0x152c0bb4047806a) (w 0x1fcc02380bf912a 0x2ad416c88530036 0x6e37e804b0b16 0x277c1188265035d))) (q (q (w 0x28740f0882f0676 0xc8c36b8c2d0032 0x12c2c589271256 0x1b942f58613009e) (w 0x6c4bb40e3806a 0x1fc07182d90046 0x68a00dc04b019e 0x79408b82290206)) (q (w 0x112c1eb407f8632 0x19fc13c86310712 0x28cc3d1824f01be 0x11fc179811700be) (w 0x20c438807d12ca 0xcd403f80fd059a 0x225449589a9038a 0x162c268811f003a))))) (q (q (q (q (w 0x284054804b0036 0x50a02fc04b000a 0x14618c81e500a2 0x51437d80c91141) (w 0x20c03a80150486 0x4640288b7b059a 0x3b445040a9806a 0x152c00c831f0486)) (q (w 0x249c49280a910fe 0xd4372804f05b2 0x285421988708033 0x12dc028804701fa) (w 0x298c42987f3017e 0x162c00c892b1352 0xa2200cc6fd0096 0x6640aa814903b6))) (q (q (w 0x1a3a023c0830222 0x2a62c58c990592 0x123424b83e90d41 0x21fc05481c310be) (w 0x5ec18c88a1008e 0x24741538083093e 0x12c16c80af124a 0xeca023c0350dfa)) (q (w 0x64023892b0046 0x6600d805f0096 0x504389401b85de 0x14cc23a869f019a) (w 0x174c2eb848d01fa 0xa1421981c501b6 0x285420d81cf0fda 0x1b8419a86b10d6e)))) (q (q (q (w 0x5f41d9891d0db6 0x16436a858b0036 0x11e02584d10032 0x76c0928e171a99) (w 0x20c08881d502b6 0x221a02cc0350d6e 0x16436f40238046 0x1da406c40598a26)) (q (w 0x103417a809f025a 0xbf43388b9d09ba 0x18ec32583b11cf6 0x255c1d9896f12e6) (w 0x10a401180590072 0x214c4ef8b010fe6 0x298c109884f10a2 0x13c37286d50b16))) (q (q (w 0x144c0334023806a 0x24740bd80391142 0x6400d804b0046 0xe4c0734019808e) (w 0x41c26786bf0956 0x24ac00e892c8037 0xe604989ba8047 0x62023c6c31a31)) (q (w 0x80c0664019804e 0x64005804a80b3 0xbb4099808a8017 0x9b404180e90792) (w 0x6627f8049092a 0x7f2024c30f0299 0x267a025c03505b2 0xd4005804b1762)))))) (q (q (q (q (q (w 0x3404080148097 0x8f42f081ef03ae 0x303c13f405f89fe 0x4dc0bf808182a2) (w 0x194006408b89fe 0x8040e88879040e 0x13fc02f823d022e 0x29c00c4065806a)) (q (w 0x1c34243869c8033 0x53a008c1170022 0x21e413740938136 0x45c10080110522) (w 0x27e27f84fd00be 0x1c8433186e30e1d 0xa440098581001a 0x20b410089fd0022))) (q (q (w 0x9c27e892a8023 0x29e020800a8027 0x27a008c0110dad 0x3462054c00b05b2) (w 0x12a4057c10f13d2 0xd427f810b12ee 0x10343c081f8817f 0x3c241c1822f051e)) (q (w 0x7e2067c2ff0bd6 0x30343ef877b0456 0x95c3298383102e 0x16842cc80cf03d6) (w 0xd745318e95198a 0x1e943b789fd1006 0x32c424883f108a 0x25405f8551070a)))) (q (q (q (w 0x640dc833905fe 0xb644d788b7112a 0x13c02580a70016 0x2a605480a10dca) (w 0x17c11e8011022d 0x28401b834109fe 0x46405740118016 0x246c0da891d0952)) (q (w 0x9c27f801910fe 0x2c0088037806a 0x29c00580a90026 0x46005808b0096) (w 0x17e4c282d90139 0x13f402140118022 0x4600580110daa 0x19416c80370141))) (q (q (w 0x12c00580410016 0x26c1cb40378022 0x1045bd80908083 0xd7453182750b02) (w 0x212441f87a513fa 0x18ec2a889a90196 0x6e419c8095017e 0x28417f88b70032)) (q (w 0x4c44a84ff0116 0x2c0258077013e 0x2c27e8011006e 0x260431d89588027) (w 0x4c02f8b310a1a 0x46005804b0022 0x4e28381190091 0x46b284950189))))) (q (q (q (q (w 0x141c0168d9913e6 0x9fa000c0350232 0x7bc70481a1032e 0x80433f8b4e8033) (w 0x2864033402d806a 0x2d4016403792ca 0x30200cc019021a 0x2401c402d8aa2)) (q (w 0x582004c4d10b96 0x5c00a81131386 0x228200bc0b900fa 0x9c43f4039804e) (w 0x46404181528083 0x1404640498a0a 0x10ec01b88b6800b 0x7c412582d912ee))) (q (q (w 0x13442e583dd0092 0x74000405f8016 0xeb426f406589a2 0x94c17e849d1502) (w 0x1dd44ef8b010376 0x14cc29f855302b2 0x199442a884f10a2 0x32040dc8c5b18ce)) (q (w 0xcd417f859f025a 0x26bc44a8095116e 0x19405086e505b2 0x2c0258013007e) (w 0x196008805f009e 0xb2c1628bcf18d9 0x19e24f85eb00c6 0x26a400c802d0495)))) (q (q (q (w 0x25424f805b00ce 0xb6437e86e512ee 0x12c02f8065000a 0x2ec4005801109a2) (w 0x12400540058016 0x90c37d80388033 0xd400580270026 0x12e013892a805b)) (q (w 0x12c00480190059 0x12c06b80a50016 0x2ec400280110016 0x3945be40058016) (w 0x260bf80810136 0x1c92005c08300e5 0x52c4de4011806a 0x6616c80050086))) (q (q (w 0x163401880831c05 0x47c05b80ab112a 0x42c45b8001025a 0x4400c84d1003a) (w 0x600284b70142 0x660ed81b30319 0xb616c80b10085 0x26f40ca8d5716c5)) (q (w 0x647044031800a 0x42c0418509029e 0x7bc0234019896e 0x1e1a023c0350346) (w 0x8a405981fb0b52 0x4d4166810303be 0x1f40d1816d01a2 0x74085803080b7)))))))) (q (q (q (q (q (q (q (w 0x28425b8001005a 0x340c780d48003 0x57403781010e52 0x17c41ab86cf03fe) (w 0x1401a89bd0c26 0x26416c89bd0256 0x1405080010066 0x342dd803a8003)) (q (w 0x355c09382c7012e 0x4640b18092801b 0x26140418aab023a 0x6142bd402d85b2) (w 0x2f5c001802f02ca 0x11d4659809a8007 0x1c408885d90292 0xee09b80f08063))) (q (q (w 0x19e432a839f0459 0x1e3440e825104f6 0x22dc199811b06ba 0xbfc0e285d90076) (w 0x123407e8031112a 0x202c0228aa310e2 0x6fc3d087b30fde 0xc0198543070a)) (q (w 0x172c01689650c76 0x437e804f0c26 0x26144de89af0022 0x22001c00505b2) (w 0x2614001808709fe 0x170a001c00505b2 0xd32016c1c9010a 0xd417c8249044e)))) (q (q (q (w 0x2c942c084de8063 0x34cc40885df093a 0x19bc3408623066e 0x25941d8808f137a) (w 0x34a01dc005006a 0x524704813103b6 0x116041811102aa 0x382402fc1db055d)) (q (w 0xedc00f4065826a 0x5bc02d401f8b12 0x444064810480b7 0x2dfc2c0819080cf) (w 0x940b58871038e 0xfc40f9834f0442 0x382405c8005137a 0x964b28067024a))) (q (q (w 0x12d42ef87270395 0x1a0c209843f0452 0xef41fd83a9001e 0x123c0f2852d07b6) (w 0x20c2f8849504da 0x144de86fd006a 0xec34b400f806e 0x373a01bc1b7011e)) (q (w 0x2c44a854b0e46 0x22dc00180010b1a 0x2da005c2d90032 0x2e002800b0092) (w 0x1e9420a805706b9 0x22423e87cb065e 0x1d543a180f305a2 0x127c216876b081a))))) (q (q (q (q (w 0x71417f806b0a86 0x125c1bf8e908077 0x15e04180f1091a 0x1f644ef80ef1b91) (w 0x4bc1dc81e309b6 0x1be2a1849f0bd6 0x2254041806500ad 0x1bc01d8871008a)) (q (w 0x11444a82ff003e 0x13c2a18e4f116e 0x134400880010bd6 0x127c16c89af0c26) (w 0x14001800b0066 0x2dc50c800e808b 0x184c1ee800b008a 0xb6400184d10002))) (q (q (w 0x29040e4400b800a 0x34841c580ad0c9e 0x17ac09681c10b1a 0x144b2863b09a2) (w 0x21c4092849a801f 0x1fcc3828aa315d2 0x202c40889df164a 0x71403580ad0392)) (q (w 0x2254179854b003e 0x3c45b802500b6 0x134400085eb009e 0x4431d89bd0c26) (w 0xc00589650762 0x3e00282d90232 0xc445b812d006d 0x2dc2838013008e)))) (q (q (q (w 0x1bf42f58119001e 0x259431d80030002 0x1400882d90016 0x842a88172801f) (w 0x202c40d8473168e 0x4a41658c6d0432 0xcc24f806303c6 0x2c4b2863b001e)) (q (w 0xc00080110bd6 0x5c2000c00505b2 0x8246c783c302ce 0x73403d84ad0176) (w 0x1b2001c00500a2 0x19c0c988a71266 0x4340a2816101be 0xb3403e8075002a))) (q (q (w 0x19ec028805d16f6 0xd436680610232 0x5407c80168017 0x3e5bd82cd0516) (w 0xfe40478bc31df1 0x8a2008c0350cf6 0x77c14984b102d2 0x3440ec809b002a)) (q (w 0x26f4366804d03de 0x5e0028111130a 0x1fbc07e8aa310e1 0xbcc08687490632) (w 0xecc2298385002e 0x1a44b2899f005e 0x1b3433d81ff1376 0x26f44c280c3016e)))))) (q (q (q (q (q (w 0xd400280011352 0x26145eb8008802f 0x1ce417180788013 0x79406682290146) (w 0x160407e848d0632 0x1fbc55185d310e2 0x241d983850e92 0x225417f81c50a96)) (q (w 0x25940ff89bb002e 0x30c034867b016e 0x44d486cd133e 0xd40028985137a) (w 0x454469400985b2 0x1fc49a80fb0246 0x73400d814d01ba 0x6400180830a12))) (q (q (w 0x1408c89bd0d9a 0xeac0968b808007 0x8240338d8f116e 0x2ec0a281c708fe) (w 0x3f400a807510e2 0x26f40288b7b059a 0x134400189650232 0xd5c16c80011352)) (q (w 0x1401a80090b96 0x2e47048148802f 0xc640f282290206 0x26f408c800d001e) (w 0x5c1ab80011352 0x363a006c00505b2 0xb34104820b0dd2 0x3e33d807f01c2)))) (q (q (q (w 0x1634007828d1375 0x71400688b7025a 0xd5c0018017112a 0x134400089a9137a) (w 0x1416c80090b96 0x1fbc19884048007 0x345c25c81a50756 0x2dcc0e282ff0b02)) (q (w 0x2cfc478889511a6 0x20c18c81e503e6 0x150c72788b70d9a 0xecc24f84d10132) (w 0x26a433d80090006 0x1416c89bd0002 0x60c7048150801b 0x1fbc551887101fa))) (q (q (w 0x259428a8b471036 0x150c72788b7133e 0x127c2e584d10132 0x2400080030766) (w 0x3401a800505b2 0x1cb40d880468007 0x1b3433d808f0092 0x360db85070232)) (q (w 0xd5c01f811901ba 0x264c00089a9137a 0x3e00282d90006 0x225200bc0830f59) (w 0x15ac0c381d90222 0x6c40de801712ca 0x377473080bd0b02 0x97c246812d0666))))) (q (q (q (q (w 0x4424783fb116e 0x19ec06383f9011e 0x26f44d486cd133e 0x41d980031326) (w 0x24268800f0312 0x6002803505b2 0x1425b802b02e9 0x15c23d80f08007)) (q (w 0x226400f803b10ea 0xf416680098342 0x7bc0eb8be7002a 0x2cc44d685eb136e) (w 0x393c45d89a30132 0x1164154897b093e 0x2ec44cb8b8d0006 0x3e01a80050002))) (q (q (w 0x25a423f863b0cb1 0x17407e808310ea 0x4601a80051346 0x22ec2f589b70011) (w 0xbcc037849f1c9e 0x444d18099001e 0x25ec5c684590552 0x26b45d889970006)) (q (w 0xd400280011662 0xa2c09a805e8013 0x393c45d80110012 0x25ec22c82a9093e) (w 0x265c5c680430006 0x26b402786d51762 0xe00280011662 0x8a400a81fb00b1)))) (q (q (q (w 0x40c07c81df03b6 0x43ad80028013 0x4013892e8003 0x291c0a94003800a) (w 0x448d80830232 0x3e01380050066 0x2c07e858d064d 0x2e1ee800100a2)) (q (w 0x49409680670071 0x17ac1c18085104a 0xa42be800b124a 0xf7400082431246) (w 0x8c0278035000a 0x202441789d10afa 0x20dc3f987b9105a 0xa4000892312a6))) (q (q (w 0xb2005c0350006 0x17ac003838308ee 0x16041304007800a 0xb9439a883102c2) (w 0x7d400a811505e6 0x8a439c81db0012 0x19ec0f280cd02f2 0x1c49283190d9a)) (q (w 0x7408c80fd01ba 0x90c49180290afa 0x123443f854b07ba 0x338c01a800110be) (w 0x20243dc800b10fe 0x20b441b89d113b2 0x8c1218953105e 0x15f41ee804f1246))))))) (q (q (q (w 0xd400080030052 0x3c000804b004e 0x2092003c0050066 0x15449281c90b3a) (w 0x22840068435025a 0x4c02080dd10be 0x202408c8053007e 0x8c4a9882f105a)) (q (w 0x15f402789211246 0x1400080030052 0xcc0078027006a 0x40258005000e) (w 0x184000804a800f 0xe0018007096e 0x4001875b125d 0x27000a))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h44 h58 h59 h64 h76 h80 h81 h91 h116 h120 h122 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u92 := (R u28 Z1394 28)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2721147 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3776,(R u1 Z3 1),(R u1 Z3 1)⟩,Z981,(R Z1865 u116 116),(R Z2566 u58 58)⟩,⟨⟨Z186,Z3947,Z186,Z186⟩,(R u120 Z1215 120),(R Z2034 u56 56),(R u120 Z2840 120)⟩,⟨⟨(R Z482 u12 12),Z4038,(R Z482 u12 12),(R Z482 u12 12)⟩,Z1518,(R u76 Z2258 76),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z672,Z4126,Z672,Z672⟩,Z1723,Z2382,Z3496⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3830,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z2607⟩,⟨⟨Z300,Z3966,Z300,Z300⟩,(R u57 (R u27 Z1251 27) 57),(R u57 Z2070 57),(R (R u120 (R Z2911 u116 116) 120) u128 128)⟩,⟨⟨Z505,Z4070,Z505,Z505⟩,Z1543,(R u101 Z2304 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z724,Z4146,Z724,Z724⟩,Z1758,Z2402,Z3615⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3874,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1107 85),(R u101 Z1937 101),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z377,Z3987,Z377,Z377⟩,(R Z1339 u122 122),(R (R Z2143 u44 44) u58 58),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z593 76),Z4087,(R u76 Z593 76),(R u76 Z593 76)⟩,(R u27 Z1572 27),Z2340,Z3325⟩,⟨Z787,Z1796,Z2427,Z3666⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3904,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u85 Z1157 85),(R u101 Z1986 101),(R u120 Z2792 120)⟩,⟨⟨(R u65 Z440 65),(R Z4020 u20 20),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1470,Z2201,(R (R (R (R Z3104 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨(R Z644 u5 5),Z4108,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R Z1653 u80 80) u92 92),Z2366,Z3412⟩,⟨Z923,Z1821,(R (R Z2484 u80 80) u128 128),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3784,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1018,(R Z1869 u116 116),(R (R Z2588 u116 116) u122 122)⟩,⟨⟨Z261,Z3951,Z261,Z261⟩,Z1219,(R u120 Z2047 120),Z2850⟩,⟨⟨Z491,Z4042,Z491,Z491⟩,Z1527,(R u76 Z2264 76),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z683,Z4132,Z683,Z683⟩,Z1728,Z2387,Z3524⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1908 37),(R Z2619 u59 59)⟩,⟨⟨(R Z323 u5 5),Z3970,(R Z323 u5 5),(R Z323 u5 5)⟩,(R (R Z1282 u81 81) u91 91),(R u121 Z2093 121),(R u57 Z2926 57)⟩,⟨⟨(R u27 Z528 27),Z4074,(R u27 Z528 27),(R u27 Z528 27)⟩,Z1550,(R u101 Z2316 101),Z3257⟩,⟨⟨Z762,Z4151,Z762,Z762⟩,Z1763,Z2412,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3879,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1111 85),(R u101 Z1941 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z400 u80 80),Z3995,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u28 (R u27 Z1347 27) 28),(R Z2166 u122 122),(R u121 Z3027 121)⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4092,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,Z1588,Z2344,Z3331⟩,⟨(R Z798 u12 12),Z1800,Z2434,Z3689⟩⟩,⟨⟨⟨Z174,Z3908,Z174,Z174⟩,(R u85 Z1167 85),(R u101 Z1996 101),Z2796⟩,⟨⟨(R u65 Z447 65),(R Z4024 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1484 85),Z2218,(R u57 Z3112 57)⟩,⟨⟨Z650,Z4113,Z650,Z650⟩,(R (R (R Z1657 u80 80) u92 92) u128 128),Z2370,Z3449⟩,⟨Z927,Z1837,Z2488,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3791,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1037 u92 92) u116 116),(R u101 Z1890 101),(R (R Z2593 u116 116) u122 122)⟩,⟨⟨Z287,Z3955,Z287,Z287⟩,Z1225,(R u120 Z2051 120),(R u120 Z2889 120)⟩,⟨⟨(R u76 Z497 76),Z4047,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1533,(R u76 Z2268 76),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z705,Z4136,Z705,Z705⟩,Z1737,Z2391,Z3566⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3860,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1081 21),(R u37 Z1913 37),(R Z2643 u116 116)⟩,⟨⟨Z335,Z3974,Z335,Z335⟩,(R u28 Z1299 28),(R u121 Z2106 121),(R u121 Z2935 121)⟩,⟨⟨(R u76 Z539 76),Z4079,(R u76 Z539 76),(R u76 Z539 76)⟩,(R u27 Z1558 27),Z2325,(R Z3261 u128 128)⟩,⟨⟨(R Z774 u80 80),Z4157,(R Z774 u80 80),(R Z774 u80 80)⟩,Z1773,Z2416,Z3652⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1130 21),(R u37 Z1961 37),Z2753⟩,⟨⟨(R Z405 u80 80),Z4003,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u27 Z1358 27),Z2170,(R u121 Z3039 121)⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4100,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,(R Z1600 u91 91),Z2348,Z3341⟩,⟨(R u21 (R u1 Z849 1) 21),Z1810,(R Z2457 u44 44),Z3712⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3915,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u85 Z1171 85),(R u101 Z2000 101),Z2823⟩,⟨⟨Z459,(R Z4028 u20 20),Z459,Z459⟩,Z1496,Z2222,(R u121 Z3137 121)⟩,⟨⟨Z660,Z4117,Z660,Z660⟩,(R u37 (R u1 Z1672 1) 37),Z2374,Z3460⟩,⟨(R Z934 u81 81),(R Z1843 u44 44),(R Z2537 u81 81),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3821,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R Z1041 u92 92) u116 116),(R u101 Z1895 101),Z2600⟩,⟨⟨Z293,Z3960,Z293,Z293⟩,Z1235,(R u120 Z2057 120),(R (R u120 (R Z2907 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z501 76),Z4066,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1539,(R u37 Z2278 37),Z3211⟩,⟨⟨(R Z719 u80 80),Z4141,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1752,Z2398,Z3579⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3864,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1103 85),(R u101 Z1933 101),Z2649⟩,⟨⟨(R Z347 u69 69),Z3979,(R Z347 u69 69),(R Z347 u69 69)⟩,Z1331,(R (R Z2138 u44 44) u58 58),(R u121 Z2939 121)⟩,⟨⟨(R u76 Z547 76),Z4083,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1563,Z2333,Z3318⟩,⟨⟨Z780,Z4161,Z780,Z780⟩,Z1785,Z2421,Z3658⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3897,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1142 21),(R u37 Z1971 37),(R Z2776 u56 56)⟩,⟨⟨(R u1 Z417 1),Z4013,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u28 (R u27 Z1401 27) 28),(R (R Z2193 u44 44) u59 59),(R (R (R Z3099 u116 116) u122 122) u128 128)⟩,⟨⟨Z621,Z4104,Z621,Z621⟩,Z1609,Z2359,Z3372⟩,⟨(R Z904 u20 20),Z1814,(R (R Z2461 u44 44) u64 64),Z3718⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3941,(R u76 Z182 76),(R u76 Z182 76)⟩,Z1196,Z2022,(R Z2830 u56 56)⟩,⟨⟨Z478,(R Z4033 u20 20),Z478,Z478⟩,Z1510,(R u76 Z2253 76),(R u121 Z3150 121)⟩,⟨⟨(R Z668 u69 69),Z4122,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u101 (R u65 Z1698 65) 101),Z2378,Z3488⟩,⟨(R Z959 u20 20),Z1848,Z2553,Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3778,(R u1 Z9 1),(R u1 Z9 1)⟩,(R (R Z983 u81 81) u91 91),Z1866,(R Z2567 u58 58)⟩,⟨⟨(R u76 Z187 76),Z3948,(R u76 Z187 76),(R u76 Z187 76)⟩,Z1216,Z2042,(R u120 Z2841 120)⟩,⟨⟨(R u76 Z486 76),Z4039,(R u76 Z486 76),(R u76 Z486 76)⟩,Z1519,(R u76 Z2259 76),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z674,Z4128,Z674,Z674⟩,Z1724,Z2383,Z3505⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3833,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1062 85),Z1905,(R Z2615 u59 59)⟩,⟨⟨Z305,Z3967,Z305,Z305⟩,(R u121 Z1268 121),(R u57 Z2074 57),(R u57 Z2923 57)⟩,⟨⟨Z510,Z4071,Z510,Z510⟩,Z1544,(R u101 Z2307 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z727,Z4147,Z727,Z727⟩,Z1760,Z2406,Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3875,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1108 85),(R u101 Z1938 101),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z378,Z3989,Z378,Z378⟩,(R (R Z1340 u92 92) u122 122),Z2154,(R u121 Z2944 121)⟩,⟨⟨(R u76 Z595 76),Z4088,(R u76 Z595 76),(R u76 Z595 76)⟩,Z1582,Z2341,Z3327⟩,⟨Z792,Z1797,Z2428,Z3668⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3905,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u85 Z1158 85),(R u101 Z1987 101),(R u120 Z2793 120)⟩,⟨⟨(R u65 Z441 65),(R Z4021 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1475 85),Z2205,Z3105⟩,⟨⟨Z645,Z4109,Z645,Z645⟩,(R (R Z1654 u92 92) u128 128),Z2367,Z3415⟩,⟨Z924,Z1824,(R (R Z2485 u80 80) u128 128),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3786,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1021,(R Z1870 u116 116),(R (R Z2589 u116 116) u122 122)⟩,⟨⟨Z262,Z3952,Z262,Z262⟩,(R u120 Z1221 120),Z2048,Z2851⟩,⟨⟨Z492,Z4043,Z492,Z492⟩,Z1529,(R u76 Z2265 76),Z3192⟩,⟨⟨Z694,Z4133,Z694,Z694⟩,Z1729,Z2388,Z3525⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1077 21),(R u37 Z1910 37),(R Z2620 u59 59)⟩,⟨⟨Z331,Z3971,Z331,Z331⟩,Z1288,(R u121 Z2096 121),(R u57 Z2927 57)⟩,⟨⟨(R u27 Z529 27),Z4076,(R u27 Z529 27),(R u27 Z529 27)⟩,Z1551,(R u101 Z2317 101),(R Z3258 u128 128)⟩,⟨⟨(R Z771 u80 80),Z4152,(R Z771 u80 80),(R Z771 u80 80)⟩,Z1765,Z2413,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3880,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),Z1958,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z401 u80 80),Z3997,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u28 (R u27 Z1349 27) 28),(R Z2167 u122 122),(R u121 Z3028 121)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4097,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,Z1589,Z2345,Z3333⟩,⟨(R u21 (R u1 Z836 1) 21),Z1801,Z2435,Z3707⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3909,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u85 Z1168 85),(R u101 Z1997 101),Z2797⟩,⟨⟨(R u65 Z449 65),(R Z4025 u20 20),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1487 85),Z2219,(R u57 Z3117 57)⟩,⟨⟨Z651,Z4114,Z651,Z651⟩,(R (R (R Z1658 u80 80) u92 92) u128 128),Z2371,Z3454⟩,⟨Z929,(R Z1839 u44 44),(R u57 Z2490 57),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3810,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1038 u116 116),(R u101 Z1891 101),Z2594⟩,⟨⟨Z288,Z3956,Z288,Z288⟩,(R u120 Z1226 120),(R u120 Z2053 120),(R u120 Z2895 120)⟩,⟨⟨(R u76 Z498 76),Z4048,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1536,(R u76 Z2269 76),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨Z707,Z4138,Z707,Z707⟩,Z1749,Z2392,Z3569⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1083 21),(R u37 Z1915 37),(R Z2644 u116 116)⟩,⟨⟨Z343,Z3975,Z343,Z343⟩,(R u28 Z1300 28),(R u121 Z2109 121),(R u121 Z2936 121)⟩,⟨⟨(R u76 Z542 76),Z4080,(R u76 Z542 76),(R u76 Z542 76)⟩,(R u27 Z1559 27),Z2329,(R Z3262 u128 128)⟩,⟨⟨(R Z775 u80 80),Z4158,(R Z775 u80 80),(R Z775 u80 80)⟩,Z1774,Z2417,Z3653⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3885,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1131 21),(R u37 Z1962 37),Z2770⟩,⟨⟨Z406,Z4005,Z406,Z406⟩,(R (R u27 Z1367 27) u59 59),Z2185,(R Z3050 u91 91)⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4101,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,(R Z1601 u91 91),Z2349,Z3345⟩,⟨Z883,Z1811,(R (R Z2458 u44 44) u64 64),Z3713⟩⟩,⟨⟨⟨Z179,Z3916,Z179,Z179⟩,Z1180,Z2009,Z2824⟩,⟨⟨Z466,(R Z4029 u20 20),Z466,Z466⟩,Z1500,Z2250,(R u121 Z3138 121)⟩,⟨⟨Z663,Z4118,Z663,Z663⟩,(R u37 (R u1 Z1677 1) 37),Z2375,Z3463⟩,⟨Z936,(R Z1844 u44 44),Z2541,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1044 21),(R u101 Z1896 101),Z2601⟩,⟨⟨(R Z296 u69 69),Z3961,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u57 (R u27 Z1239 27) 57),Z2059,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z502,Z4067,Z502,Z502⟩,Z1540,(R u37 Z2290 37),Z3231⟩,⟨⟨(R Z720 u80 80),Z4142,(R Z720 u80 80),(R Z720 u80 80)⟩,Z1753,Z2399,Z3591⟩⟩,⟨⟨⟨Z87,Z3866,Z87,Z87⟩,(R u85 Z1104 85),(R u101 Z1934 101),Z2650⟩,⟨⟨(R Z349 u69 69),Z3980,(R Z349 u69 69),(R Z349 u69 69)⟩,(R (R Z1336 u92 92) u122 122),(R (R Z2140 u44 44) u58 58),(R u121 Z2940 121)⟩,⟨⟨Z551,Z4084,Z551,Z551⟩,(R u27 Z1566 27),Z2335,Z3319⟩,⟨⟨Z781,Z4165,Z781,Z781⟩,Z1787,Z2424,Z3661⟩⟩,⟨⟨⟨Z139,(R Z3900 u20 20),Z139,Z139⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R Z2777 u56 56)⟩,⟨⟨Z429,Z4015,Z429,Z429⟩,(R u28 Z1407 28),(R (R Z2194 u44 44) u59 59),(R (R (R (R Z3100 u92 92) u116 116) u122 122) u128 128)⟩,⟨⟨Z622,Z4105,Z622,Z622⟩,(R u28 Z1618 28),Z2361,Z3390⟩,⟨Z920,Z1817,Z2462,Z3719⟩⟩,⟨⟨⟨Z183,(R Z3943 u20 20),Z183,Z183⟩,(R (R Z1205 u20 20) u56 56),Z2024,(R u120 Z2837 120)⟩,⟨⟨Z479,Z4035,Z479,Z479⟩,Z1513,Z2254,Z3155⟩,⟨⟨(R Z669 u69 69),Z4123,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u101 (R u65 Z1703 65) 101),Z2379,Z3489⟩,⟨Z968,Z1851,(R Z2562 u58 58),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3780,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z988 u81 81) u91 91),(R Z1867 u116 116),Z2577⟩,⟨⟨Z190,Z3949,Z190,Z190⟩,(R u120 Z1217 120),(R u120 Z2043 120),(R u120 Z2842 120)⟩,⟨⟨(R u76 Z488 76),Z4040,(R u76 Z488 76),(R u76 Z488 76)⟩,Z1520,Z2260,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z677,Z4130,Z677,Z677⟩,Z1726,Z2385,Z3517⟩⟩,⟨⟨⟨Z61,Z3835,Z61,Z61⟩,(R u85 Z1064 85),(R u37 Z1906 37),(R Z2616 u59 59)⟩,⟨⟨Z308,Z3968,Z308,Z308⟩,(R u121 Z1271 121),(R u57 Z2076 57),(R u57 Z2924 57)⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,Z1545,(R u101 Z2310 101),(R Z3237 u59 59)⟩,⟨⟨Z747,Z4148,Z747,Z747⟩,Z1761,Z2409,Z3619⟩⟩,⟨⟨⟨Z113,Z3876,Z113,Z113⟩,(R u85 Z1109 85),(R u101 Z1939 101),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z383,Z3990,Z383,Z383⟩,(R u28 (R u27 Z1344 27) 28),Z2161,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R u76 Z600 76),Z4089,(R u76 Z600 76),(R u76 Z600 76)⟩,Z1583,Z2342,Z3328⟩,⟨Z793,Z1798,Z2429,Z3670⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3906,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u85 Z1159 85),(R u101 Z1988 101),(R u120 Z2794 120)⟩,⟨⟨(R u65 Z443 65),(R Z4022 u20 20),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1481 85),Z2214,(R u57 Z3106 57)⟩,⟨⟨Z647,Z4111,Z647,Z647⟩,(R (R (R Z1655 u80 80) u92 92) u128 128),Z2368,Z3420⟩,⟨Z925,Z1828,(R (R Z2486 u80 80) u128 128),Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3787,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1027,(R u37 (R Z1888 u5 5) 37),(R (R Z2591 u116 116) u122 122)⟩,⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1222,(R u120 Z2049 120),Z2852⟩,⟨⟨Z495,Z4044,Z495,Z495⟩,Z1530,Z2266,Z3204⟩,⟨⟨Z695,Z4134,Z695,Z695⟩,Z1732,Z2389,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3858,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1078 21),(R u37 Z1911 37),(R Z2641 u116 116)⟩,⟨⟨Z333,Z3972,Z333,Z333⟩,Z1294,(R u121 Z2100 121),(R u57 Z2928 57)⟩,⟨⟨(R u27 Z531 27),Z4077,(R u27 Z531 27),(R u27 Z531 27)⟩,Z1553,(R u101 Z2320 101),(R Z3259 u128 128)⟩,⟨⟨(R Z772 u80 80),Z4153,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1770,Z2414,Z3644⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3881,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u37 Z1959 37),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z403 u80 80),Z3999,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u27 Z1353 27),(R Z2168 u122 122),(R u121 Z3036 121)⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4098,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,Z1595,Z2346,Z3337⟩,⟨(R u21 (R u1 Z842 1) 21),Z1808,Z2437,Z3708⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3910,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u85 Z1169 85),(R u101 Z1998 101),Z2804⟩,⟨⟨(R u65 Z450 65),(R Z4026 u20 20),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1488 85),Z2220,(R u57 Z3118 57)⟩,⟨⟨Z656,Z4115,Z656,Z656⟩,Z1659,Z2372,Z3456⟩,⟨(R Z930 u81 81),(R Z1840 u44 44),Z2511,Z3758⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3817,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R (R Z1039 u92 92) u116 116),(R u101 Z1892 101),Z2595⟩,⟨⟨Z289,Z3958,Z289,Z289⟩,(R u120 Z1227 120),(R u120 Z2054 120),(R u120 Z2901 120)⟩,⟨⟨(R u76 Z499 76),Z4049,(R u76 Z499 76),(R u76 Z499 76)⟩,Z1537,Z2270,(R Z3209 u122 122)⟩,⟨⟨Z717,Z4139,Z717,Z717⟩,Z1750,Z2394,Z3570⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3862,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1085 21),Z1931,(R Z2645 u116 116)⟩,⟨⟨Z344,Z3976,Z344,Z344⟩,(R Z1313 u58 58),Z2112,(R u121 Z2937 121)⟩,⟨⟨(R u76 Z543 76),Z4081,(R u76 Z543 76),(R u76 Z543 76)⟩,(R u27 Z1560 27),Z2330,Z3263⟩,⟨⟨Z776,Z4159,Z776,Z776⟩,Z1775,Z2418,Z3654⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3886,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1132 21),(R u37 Z1969 37),Z2771⟩,⟨⟨(R u1 Z408 1),Z4006,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u28 (R u27 Z1395 27) 28),Z2188,Z3052⟩,⟨⟨Z618,Z4102,Z618,Z618⟩,(R Z1605 u91 91),Z2356,Z3349⟩,⟨Z901,Z1812,(R Z2459 u64 64),Z3715⟩⟩,⟨⟨⟨Z180,Z3917,Z180,Z180⟩,Z1182,Z2011,Z2826⟩,⟨⟨Z469,(R Z4031 u20 20),Z469,Z469⟩,Z1504,Z2251,(R u121 Z3143 121)⟩,⟨⟨(R Z665 u69 69),Z4119,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u37 (R u1 Z1678 1) 37),Z2376,Z3467⟩,⟨(R u27 Z954 27),Z1845,Z2547,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3824,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u101 Z1898 101),Z2604⟩,⟨⟨(R Z297 u69 69),(R Z3963 u20 20),(R Z297 u69 69),(R Z297 u69 69)⟩,(R u57 Z1245 57),Z2064,(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,Z1541,(R u37 Z2296 37),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z721 u80 80),Z4143,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1754,Z2400,Z3598⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u85 Z1105 85),(R u101 Z1935 101),Z2655⟩,⟨⟨(R Z352 u69 69),(R Z3981 u20 20),(R Z352 u69 69),(R Z352 u69 69)⟩,(R (R Z1337 u92 92) u122 122),(R (R Z2141 u44 44) u58 58),(R u121 Z2941 121)⟩,⟨⟨Z556,Z4085,Z556,Z556⟩,Z1569,Z2336,Z3321⟩,⟨⟨Z785,Z4166,Z785,Z785⟩,Z1788,Z2425,Z3663⟩⟩,⟨⟨⟨Z141,Z3901,Z141,Z141⟩,(R u21 Z1145 21),(R u37 Z1974 37),(R u120 Z2790 120)⟩,⟨⟨(R u65 Z434 65),(R Z4017 u20 20),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1449 21),(R (R Z2195 u44 44) u59 59),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩,⟨⟨(R Z640 u5 5),Z4106,(R Z640 u5 5),(R Z640 u5 5)⟩,(R Z1630 u64 64),Z2362,Z3399⟩,⟨Z921,Z1818,Z2472,Z3721⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3944,(R u76 Z184 76),(R u76 Z184 76)⟩,Z1213,Z2026,(R u120 Z2838 120)⟩,⟨⟨(R Z480 u12 12),Z4036,(R Z480 u12 12),(R Z480 u12 12)⟩,Z1515,Z2255,Z3158⟩,⟨⟨(R Z670 u69 69),Z4124,(R Z670 u69 69),(R Z670 u69 69)⟩,(R u101 (R u65 Z1704 65) 101),Z2380,Z3491⟩,⟨Z969,Z1857,(R Z2563 u58 58),Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3782,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1016,(R Z1868 u116 116),Z2586⟩,⟨⟨Z258,Z3950,Z258,Z258⟩,(R u120 Z1218 120),(R u120 Z2045 120),Z2849⟩,⟨⟨(R u76 Z489 76),Z4041,(R u76 Z489 76),(R u76 Z489 76)⟩,Z1521,(R u76 Z2262 76),(R Z3183 u58 58)⟩,⟨⟨Z678,Z4131,Z678,Z678⟩,Z1727,Z2386,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3837,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1066 85),(R u37 Z1907 37),(R Z2618 u59 59)⟩,⟨⟨Z309,Z3969,Z309,Z309⟩,(R u121 Z1280 121),(R u57 Z2080 57),(R u57 Z2925 57)⟩,⟨⟨(R u27 Z524 27),Z4073,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1546,(R u101 Z2311 101),Z3254⟩,⟨⟨Z749,Z4149,Z749,Z749⟩,Z1762,Z2411,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3878,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u85 Z1110 85),(R u101 Z1940 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z386,Z3993,Z386,Z386⟩,(R u28 (R u27 Z1346 27) 28),(R Z2164 u122 122),(R u121 Z3026 121)⟩,⟨⟨(R u76 Z606 76),Z4090,(R u76 Z606 76),(R u76 Z606 76)⟩,Z1587,Z2343,Z3329⟩,⟨Z797,Z1799,Z2430,Z3672⟩⟩,⟨⟨⟨Z173,Z3907,Z173,Z173⟩,(R u85 Z1166 85),(R u101 Z1995 101),(R u120 Z2795 120)⟩,⟨⟨(R u65 Z446 65),(R Z4023 u20 20),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1482 85),Z2217,(R u57 Z3111 57)⟩,⟨⟨Z648,Z4112,Z648,Z648⟩,(R (R Z1656 u80 80) u128 128),Z2369,Z3446⟩,⟨Z926,Z1830,(R (R Z2487 u80 80) u128 128),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3789,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R u101 Z1889 101),(R Z2592 u122 122)⟩,⟨⟨Z284,Z3954,Z284,Z284⟩,(R u120 Z1223 120),Z2050,(R u120 Z2888 120)⟩,⟨⟨(R u76 Z496 76),Z4045,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1532,(R u76 Z2267 76),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z697,Z4135,Z697,Z697⟩,Z1735,Z2390,Z3563⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3859,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1080 21),(R u37 Z1912 37),(R Z2642 u116 116)⟩,⟨⟨Z334,Z3973,Z334,Z334⟩,Z1296,(R u121 Z2102 121),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u27 Z532 27),Z4078,(R u27 Z532 27),(R u27 Z532 27)⟩,(R u27 Z1554 27),(R u101 Z2322 101),(R Z3260 u128 128)⟩,⟨⟨(R Z773 u80 80),Z4156,(R Z773 u80 80),(R Z773 u80 80)⟩,Z1771,Z2415,Z3645⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3882,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,(R u37 Z1960 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R Z404 u80 80),Z4001,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u27 Z1355 27),(R Z2169 u122 122),(R u121 Z3037 121)⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4099,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,Z1599,Z2347,Z3339⟩,⟨(R u21 (R u1 Z847 1) 21),Z1809,(R (R Z2456 u44 44) u64 64),Z3710⟩⟩,⟨⟨⟨Z177,Z3911,Z177,Z177⟩,(R u85 Z1170 85),(R u101 Z1999 101),Z2806⟩,⟨⟨Z455,(R Z4027 u20 20),Z455,Z455⟩,(R u85 Z1490 85),Z2221,(R u121 Z3132 121)⟩,⟨⟨Z657,Z4116,Z657,Z657⟩,(R u37 (R u1 Z1666 1) 37),Z2373,Z3458⟩,⟨(R Z932 u81 81),(R Z1842 u44 44),(R u121 Z2516 121),Z3759⟩⟩⟩,⟨⟨⟨⟨Z35,Z3820,Z35,Z35⟩,(R (R Z1040 u92 92) u116 116),(R u101 Z1894 101),Z2598⟩,⟨⟨Z290,Z3959,Z290,Z290⟩,(R u120 Z1228 120),(R u120 Z2056 120),(R (R u120 (R Z2906 u116 116) 120) u128 128)⟩,⟨⟨(R u76 Z500 76),Z4065,(R u76 Z500 76),(R u76 Z500 76)⟩,Z1538,Z2276,(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R Z718 u80 80),Z4140,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1751,Z2395,Z3578⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1086 21),(R u101 Z1932 101),Z2646⟩,⟨⟨Z346,Z3978,Z346,Z346⟩,Z1319,Z2117,(R u121 Z2938 121)⟩,⟨⟨(R u76 Z545 76),Z4082,(R u76 Z545 76),(R u76 Z545 76)⟩,Z1562,Z2332,Z3317⟩,⟨⟨Z779,Z4160,Z779,Z779⟩,Z1782,Z2420,Z3656⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3896,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1133 21),(R u37 Z1970 37),Z2773⟩,⟨⟨(R u1 Z411 1),Z4011,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u28 (R u27 Z1398 27) 28),(R (R Z2191 u44 44) u59 59),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z619,Z4103,Z619,Z619⟩,Z1606,Z2358,Z3352⟩,⟨Z903,Z1813,(R (R Z2460 u44 44) u64 64),Z3716⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3940,(R u76 Z181 76),(R u76 Z181 76)⟩,Z1190,Z2016,(R Z2829 u56 56)⟩,⟨⟨Z477,(R Z4032 u20 20),Z477,Z477⟩,Z1507,Z2252,(R u121 Z3144 121)⟩,⟨⟨(R Z666 u69 69),Z4121,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u101 (R u65 Z1692 65) 101),Z2377,Z3470⟩,⟨(R u27 Z956 27),Z1846,Z2548,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3825,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),Z2606⟩,⟨⟨(R Z298 u69 69),Z3964,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u57 (R u27 Z1248 27) 57),(R u57 Z2067 57),(R (R u120 (R Z2910 u116 116) 120) u128 128)⟩,⟨⟨Z504,Z4069,Z504,Z504⟩,Z1542,Z2299,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R Z723 u80 80),Z4145,(R Z723 u80 80),(R Z723 u80 80)⟩,Z1755,Z2401,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3873,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1106 85),(R u101 Z1936 101),Z2661⟩,⟨⟨Z353,Z3983,Z353,Z353⟩,(R (R Z1338 u92 92) u122 122),(R Z2142 u58 58),(R u121 Z2942 121)⟩,⟨⟨(R Z564 u91 91),Z4086,(R Z564 u91 91),(R Z564 u91 91)⟩,(R u27 Z1571 27),Z2339,Z3322⟩,⟨⟨Z786,Z4167,Z786,Z786⟩,Z1791,Z2426,Z3665⟩⟩,⟨⟨⟨Z148,Z3903,Z148,Z148⟩,(R u85 Z1156 85),(R u101 Z1985 101),(R u120 Z2791 120)⟩,⟨⟨(R u65 Z437 65),(R Z4019 u20 20),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1467 21),(R Z2196 u59 59),(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨⟨(R Z643 u5 5),Z4107,(R Z643 u5 5),(R Z643 u5 5)⟩,Z1634,Z2365,Z3410⟩,⟨Z922,Z1819,(R Z2482 u128 128),Z3722⟩⟩,⟨⟨⟨(R u76 Z185 76),Z3946,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1214,Z2029,(R u120 Z2839 120)⟩,⟨⟨(R Z481 u12 12),Z4037,(R Z481 u12 12),(R Z481 u12 12)⟩,Z1516,(R u76 Z2256 76),Z3166⟩,⟨⟨Z671,Z4125,Z671,Z671⟩,Z1712,Z2381,Z3495⟩,⟨Z972,Z1859,(R Z2565 u58 58),Z3775⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
