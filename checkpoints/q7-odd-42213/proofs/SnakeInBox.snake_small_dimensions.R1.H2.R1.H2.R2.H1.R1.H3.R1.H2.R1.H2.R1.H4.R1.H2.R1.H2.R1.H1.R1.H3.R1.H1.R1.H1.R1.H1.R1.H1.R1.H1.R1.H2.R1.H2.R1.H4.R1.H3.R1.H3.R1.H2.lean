import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s2570404 : Store4 := (node (node (node (node (node (lf 286725) (lf 34088551858214) (lf 123709958095056) (lf 117659019165736)) (node (lf 1220629) (lf 1564855) (lf 139104127590573) (lf 139653010145376)) (node (lf 303139) (lf 1794253) (lf 8523833403) (lf 303139)) (node (lf 1925307) (lf 423386749323591702) (lf 3260741) (lf 1925307))) (node (node (lf 10000343173) (lf 12416639145) (lf 1062975421309026468) (lf 12080472116)) (node (lf 12147925125) (lf 12752224432) (lf 16040960177) (lf 138555109113976)) (node (lf 125906229469349) (lf 14832771277) (lf 139104999932092) (lf 125906229469349)) (node (lf 4228259887) (lf 14832853147) (lf 3162479) (lf 4228259887))) (node (node (lf 13355835527) (lf 68723570860085) (lf 66527500755045) (lf 14362001475)) (node (lf 14429642899) (lf 1876165) (lf 679987) (lf 14429642899)) (node (lf 88859811084653856798556166) (lf 14966972559) (lf 3195139) (lf 88859811084653856798556166)) (node (lf 1369121227842879504) (lf 16980353229) (lf 10469269532) (lf 1369121227842879504))) (node (node (lf 1384585) (lf 16980091061) (lf 876643) (lf 17046683715)) (node (lf 120407060603027) (lf 15637995717) (lf 16712130743) (lf 120407060603027)) (node (lf 97318121824393) (lf 1794259) (lf 3227943) (lf 97318121824393)) (node (lf 12550856883) (lf 15101321423) (lf 12214255651) (lf 12550856883)))) (node (node (node (lf 1106053) (lf 7010591510958326464662) (lf 6913040483) (lf 11275165736)) (node (lf 10537312403) (lf 2089151) (lf 69826438291503) (lf 136354743648356)) (node (lf 1351717) (lf 1925327) (lf 17114816731) (lf 1351717)) (node (lf 4094009381) (lf 1108007568553951430) (lf 3211591) (lf 4094009381))) (node (node (lf 13221798021) (lf 1515689) (lf 495453140528414758) (lf 139650057355316)) (node (lf 1252030384766599174) (lf 565315) (lf 15906513073) (lf 1252030384766599174)) (node (lf 125906229436549) (lf 1695823) (lf 69827243532351) (lf 125906229436549)) (node (lf 7449600047) (lf 9224371956933029675162) (lf 3342703) (lf 7449600047))) (node (node (lf 1122313) (lf 68723570810909) (lf 15638257893) (lf 15301640259)) (node (lf 118209782145159) (lf 1630279) (lf 2023635) (lf 118209782145159)) (node (lf 127005875364007) (lf 1712335) (lf 3293443) (lf 127005875364007)) (node (lf 1450157) (lf 1826911) (lf 10469531676) (lf 1450157))) (node (node (lf 13892722831) (lf 103915996946589) (lf 1925347) (lf 126458199326806)) (node (lf 1286173) (lf 14027366537) (lf 16577781975) (lf 1286173)) (node (lf 6789194545579406164104) (lf 14698569875) (lf 3244331) (lf 6789194545579406164104)) (node (lf 32988906012708) (lf 17114587355) (lf 15033172003) (lf 32988906012708)))) (node (node (node (lf 1597587) (lf 9076653869361651826838) (lf 486445941139456068) (lf 139649252048936)) (node (lf 12147925139) (lf 140200551833775) (lf 16040911055) (lf 136354877866086)) (node (lf 29139809902597) (lf 1679437) (lf 68726792364093) (lf 29139809902597)) (node (lf 12685025453) (lf 1108007568553853078) (lf 3244363) (lf 12685025453))) (node (node (lf 2617434119) (lf 4094124083) (lf 128108608413863) (lf 123157516910646)) (node (lf 14429642899) (lf 1614019) (lf 130857723101360) (lf 14429642899)) (node (lf 1368103) (lf 6375989319) (lf 1148555360443678942) (lf 1368103)) (node (lf 11745419407) (lf 68725987057693) (lf 92368640737296) (lf 11745419407))) (node (node (lf 11342520455) (lf 12685107381) (lf 1908965) (lf 876611)) (node (lf 10067542152) (lf 14430101703) (lf 2056371) (lf 10067542152)) (node (lf 1035923583082487942) (lf 1712333) (lf 3178773) (lf 1035923583082487942)) (node (lf 3691421747) (lf 69825498701911) (lf 125354795368476) (lf 3691421747))) (node (node (lf 936845489248256136) (lf 69823216705591) (lf 68726792429613) (lf 138552827412566)) (node (lf 990895282651873428) (lf 127557309087880) (lf 16712122600) (lf 990895282651873428)) (node (lf 385059) (lf 14094467220) (lf 3178801) (lf 385059)) (node (lf 32988905898004) (lf 17114587343) (lf 1925155) (lf 32988905898004)))) (node (node (node (lf 4630585349) (lf 12416639157) (lf 486445941139210276) (lf 117659824472116)) (node (lf 1220741) (lf 12819308721) (lf 16040714415) (lf 16644923512)) (node (lf 55528894275589) (lf 6241755205) (lf 563017030879117372) (lf 55528894275589)) (node (lf 15906349229) (lf 4501428942933745877018) (lf 3318163) (lf 15906349229))) (node (node (lf 10134560903) (lf 12819325083) (lf 9076843046387410583718) (lf 15772074038)) (node (lf 12282159239) (lf 1613893) (lf 1007699) (lf 12282159239)) (node (lf 56628540153895) (lf 14966989007) (lf 1148553160883421374) (lf 56628540153895)) (node (lf 16040452239) (lf 15101305037) (lf 117657408552976) (lf 16040452239))) (node (node (lf 11342520453) (lf 139100906021045) (lf 1908905) (lf 16643981379)) (node (lf 12349243528) (lf 14430036103) (lf 1126035161941164210) (lf 12349243528)) (node (lf 468396903785332744) (lf 1728595) (lf 3178785) (lf 468396903785332744)) (node (lf 3691405331) (lf 140202833862875) (lf 138548935098396) (lf 3691405331))) (node (node (lf 10403094675) (lf 12819325111) (lf 15906676909) (lf 15033262176)) (node (lf 122058542629014) (lf 745551) (lf 8523849851) (lf 122058542629014)) (node (lf 1532077) (lf 48934106587207) (lf 3211583) (lf 1532077)) (node (lf 846776247694688404) (lf 3579091739248066953248) (lf 98967321215016) (lf 846776247694688404))))) (node (node (node (node (lf 286727) (lf 34088551858198) (lf 15101313244) (lf 123156577386536)) (node (lf 29139004465171) (lf 17114325175) (lf 9298226494919463764140) (lf 126459138850916)) (node (lf 319523) (lf 1925325) (lf 17114833147) (lf 319523)) (node (lf 128655344124076) (lf 396364601467912214) (lf 3293509) (lf 128655344124076))) (node (node (lf 11074084997) (lf 16711622839) (lf 1062977070777794724) (lf 15772057652)) (node (lf 1237015) (lf 12752191664) (lf 16040927409) (lf 139654620758136)) (node (lf 125905424130181) (lf 15906513101) (lf 1139548160517701820) (lf 125905424130181)) (node (lf 7449485359) (lf 14967070875) (lf 3211631) (lf 7449485359))) (node (node (lf 11208417415) (lf 68723570860061) (lf 57731273498665) (lf 14362894422)) (node (lf 118209782145171) (lf 1613957) (lf 67076786634802) (lf 118209782145171)) (node (lf 96218610196615) (lf 1712209) (lf 3227907) (lf 96218610196615)) (node (lf 11879702697) (lf 14832738461) (lf 92369446043676) (lf 11879702697))) (node (node (lf 95118293049477) (lf 12684992669) (lf 1007723) (lf 17047249022)) (node (lf 12550627475) (lf 13356277897) (lf 17114783975) (lf 12550627475)) (node (lf 128104984289447) (lf 1728659) (lf 3260711) (lf 128104984289447)) (node (lf 12282388627) (lf 17114603743) (lf 548899) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 9076653869361651925158) (lf 106993846205060452603936802) (lf 15771959336)) (node (lf 12147925139) (lf 12819325111) (lf 13503516619794991923246) (lf 138553766936676)) (node (lf 29140078370853) (lf 1794243) (lf 17114816699) (lf 29140078370853)) (node (lf 7315234853) (lf 999917328870719638) (lf 3293511) (lf 7315234853))) (node (node (lf 1105927) (lf 16711622825) (lf 468430992672604198) (lf 12214362166)) (node (lf 1252047976952643590) (lf 581699) (lf 130857723298000) (lf 1252047976952643590)) (node (lf 810742502202318980) (lf 5436465223) (lf 69827176546398) (lf 810742502202318980)) (node (lf 11879702695) (lf 1810525) (lf 3252619) (lf 11879702695))) (node (node (lf 22541129293831) (lf 68723570745373) (lf 15638257893) (lf 15302418532)) (node (lf 12416376981) (lf 56630687948871) (lf 2023603) (lf 12416376981)) (node (lf 127005875298439) (lf 15101206735) (lf 3326211) (lf 127005875298439)) (node (lf 1450153) (lf 53332690034775) (lf 13087506460) (lf 1450153))) (node (node (lf 11745222791) (lf 139100905971885) (lf 2056427) (lf 14362173526)) (node (lf 33537319477275) (lf 127557309087940) (lf 16577781943) (lf 33537319477275)) (node (lf 8560118005452542083208) (lf 14832672917) (lf 3260715) (lf 8560118005452542083208)) (node (lf 32988906012692) (lf 140202699579599) (lf 15301640227) (lf 32988906012692)))) (node (node (node (lf 106662426886276) (lf 9076653868811560468630) (lf 486445941139456036) (lf 100067638165556)) (node (lf 10537312389) (lf 17114325175) (lf 16040911023) (lf 138553901154406)) (node (lf 55528894308389) (lf 5436448837) (lf 68727664902236) (lf 55528894308389)) (node (lf 15906250925) (lf 66526963769431) (lf 3293515) (lf 15906250925))) (node (node (lf 4764917767) (lf 8254906427) (lf 9076870068535266394310) (lf 125356540198966)) (node (lf 1237127) (lf 1630403) (lf 130857454665904) (lf 1237127)) (node (lf 30239724216359) (lf 7449731143) (lf 1148555360443678910) (lf 30239724216359)) (node (lf 16040452263) (lf 15101305051) (lf 98965710602256) (lf 16040452263))) (node (node (lf 1122439) (lf 12685107357) (lf 15638241449) (lf 1925187)) (node (lf 12349259924) (lf 15503843527) (lf 1859795) (lf 12349259924)) (node (lf 1384489) (lf 15101206733) (lf 3277077) (lf 1384489)) (node (lf 3959857203) (lf 69825498701903) (lf 126454307012636) (lf 3959857203))) (node (node (lf 1204243) (lf 69823216672815) (lf 13429720636300764741676) (lf 139652339056726)) (node (lf 990895282651824268) (lf 127557309071496) (lf 136905708339384) (lf 990895282651824268)) (node (lf 483363) (lf 120960373522580) (lf 3178813) (lf 483363)) (node (lf 846777897163571364) (lf 9371954918371161194702) (lf 16643981347) (lf 846777897163571364)))) (node (node (node (lf 2483200005) (lf 136901614297269) (lf 1062977070778040516) (lf 123157382692916)) (node (lf 1482901) (lf 104466222612656) (lf 140203773452495) (lf 16912449643)) (node (lf 88255274378863047984037892) (lf 7315497029) (lf 68726725247036) (lf 88255274378863047984037892)) (node (lf 15906218125) (lf 14967087323) (lf 3342691) (lf 15906218125))) (node (node (lf 11208302727) (lf 9224227824150620029082) (lf 9076870068535266164902) (lf 136351656640566)) (node (lf 14429642887) (lf 1459208065340948484) (lf 1007667) (lf 14429642887)) (node (lf 56627600613383) (lf 16040730831) (lf 9408965512754617893054) (lf 56627600613383)) (node (lf 1450033) (lf 16980386013) (lf 125353990062096) (lf 1450033))) (node (node (lf 1122437) (lf 139100906021021) (lf 1925227) (lf 16644595832)) (node (lf 10537361555) (lf 15503777927) (lf 17114800375) (lf 10537361555)) (node (lf 468400752277372936) (lf 6107619411) (lf 3178789) (lf 468400752277372936)) (node (lf 12282405043) (lf 15101321435) (lf 139648446742556) (lf 12282405043))) (node (node (lf 10403111059) (lf 1564859) (lf 16980484301) (lf 15772418144)) (node (lf 122058542596238) (lf 12175328519692063703106) (lf 8389615707) (lf 122058542596238)) (node (lf 1925293) (lf 48934106488855) (lf 3277119) (lf 1925293)) (node (lf 846777897163456660) (lf 436900847076180000) (lf 100066832859176) (lf 846777897163456660))))) (node (node (node (node (lf 286739) (lf 30239925518358) (lf 15101313232) (lf 125355600674856)) (node (lf 29139004465157) (lf 1564847) (lf 1957999) (lf 15301697636)) (node (lf 417827) (lf 1695939) (lf 16980599003) (lf 417827)) (node (lf 4094042157) (lf 423386749323493398) (lf 3342661) (lf 4094042157))) (node (node (lf 13221568645) (lf 12416622761) (lf 1892455) (lf 136351522422836)) (node (lf 47832446984211) (lf 12617973936) (lf 16040730801) (lf 139654889193596)) (node (lf 125906229502117) (lf 14832738501) (lf 139104060407996) (lf 125906229502117)) (node (lf 4228243495) (lf 14698569883) (lf 3244399) (lf 4228243495))) (node (node (lf 13355901063) (lf 33538661785629) (lf 66527500754985) (lf 15033172035)) (node (lf 14429642887) (lf 15369543813) (lf 2056439) (lf 14429642887)) (node (lf 100616656707719) (lf 53331750395921) (lf 3252619) (lf 100616656707719)) (node (lf 1450159) (lf 16980353181) (lf 98966515908636) (lf 1450159))) (node (node (lf 918828891648401540) (lf 16980091053) (lf 1941739) (lf 123159664394326)) (node (lf 14698111123) (lf 15638077639) (lf 17114783959) (lf 14698111123)) (node (lf 97318121808009) (lf 14698602707) (lf 3162411) (lf 97318121808009)) (node (lf 12550824083) (lf 140202699612375) (lf 1597475) (lf 12550824083)))) (node (node (node (lf 1204359) (lf 9076653869361651925142) (lf 15504023779) (lf 136350717116456)) (node (lf 1220755) (lf 17114325179) (lf 13503584176538449985582) (lf 139653278580836)) (node (lf 24741763391493) (lf 1925339) (lf 16846119099) (lf 24741763391493)) (node (lf 7315365933) (lf 1108007568553951382) (lf 3162443) (lf 7315365933))) (node (node (lf 1543577607) (lf 2039993) (lf 495453140528185382) (lf 13087719478)) (node (lf 1237139) (lf 680003) (lf 130857723297968) (lf 1237139)) (node (lf 1026915284316102788) (lf 6376005711) (lf 69827176546366) (lf 1026915284316102788)) (node (lf 12819243183) (lf 68725987057755) (lf 3187075) (lf 12819243183))) (node (node (lf 22541129293829) (lf 11658617006051033448476) (lf 1908967) (lf 15435874371)) (node (lf 12416360585) (lf 56630687883271) (lf 2056419) (lf 12416360585)) (node (lf 819750800968704134) (lf 14027448465) (lf 3350935) (lf 819750800968704134)) (node (lf 1450129) (lf 69825498701915) (lf 117658213859356) (lf 1450129))) (node (node (lf 13892706439) (lf 139100905906333) (lf 1941613) (lf 15772336214)) (node (lf 33537319477269) (lf 114362498449544) (lf 16577650871) (lf 33537319477269)) (node (lf 8560118009301034123400) (lf 14765670596) (lf 3309867) (lf 8560118009301034123400)) (node (lf 29140413874196) (lf 14967038159) (lf 15435874339) (lf 29140413874196)))) (node (node (node (lf 1089541) (lf 12416639157) (lf 468429893160960036) (lf 12080144436)) (node (lf 1286293) (lf 17114325167) (lf 17114718415) (lf 139653412798566)) (node (lf 55528088969221) (lf 6241787981) (lf 68727664902204) (lf 55528088969221)) (node (lf 12684992677) (lf 1794139) (lf 3342667) (lf 12684992677))) (node (node (lf 4765048839) (lf 12685107379) (lf 9076870068535266394278) (lf 126456051843126)) (node (lf 1499287) (lf 1728707) (lf 129757943038128) (lf 1499287)) (node (lf 56628003282983) (lf 7449862223) (lf 1148555360443547838) (lf 56628003282983)) (node (lf 12819226767) (lf 16980353243) (lf 100065222246416) (lf 12819226767))) (node (node (lf 11342520455) (lf 16980091067) (lf 15638241449) (lf 1597547)) (node (lf 101165137297544) (lf 13893165191) (lf 1859763) (lf 101165137297544)) (node (lf 22542605918217) (lf 1843409) (lf 3211543) (lf 22542605918217)) (node (lf 3557187603) (lf 69825364451415) (lf 15771861020) (lf 3557187603))) (node (node (lf 1543675923) (lf 1432179320012849198) (lf 16980484325) (lf 125359358771296)) (node (lf 104463940632718) (lf 745549) (lf 16712007864) (lf 104463940632718)) (node (lf 10994736881380318609442) (lf 14765555860) (lf 3277117) (lf 10994736881380318609442)) (node (lf 846777897163571348) (lf 1843297) (lf 16912449571) (lf 846777897163571348)))) (node (node (node (lf 4630683653) (lf 12416639145) (lf 1062977070778040484) (lf 125356405981236)) (node (lf 10537312389) (lf 104466222612656) (lf 140203773452463) (lf 16913358972)) (node (lf 95119098552453) (lf 7315628109) (lf 139105000063196) (lf 95119098552453)) (node (lf 1433647) (lf 14832853203) (lf 3309933) (lf 1433647))) (node (node (lf 13355786375) (lf 1548349) (lf 9076870067985174806694) (lf 138550679928886)) (node (lf 14429905047) (lf 1679557) (lf 811091) (lf 14429905047)) (node (lf 56628540203047) (lf 16040714439) (lf 3162371) (lf 56628540203047)) (node (lf 26941189333009) (lf 15101304989) (lf 15771762704) (lf 26941189333009))) (node (node (lf 11342520453) (lf 12685058221) (lf 893035) (lf 16912449603)) (node (lf 12550643867) (lf 8486466157489704943750) (lf 16712130791) (lf 12550643867)) (node (lf 468400752277356552) (lf 5839151123) (lf 3227941) (lf 468400752277356552)) (node (lf 12550840499) (lf 15101321431) (lf 11274616867) (lf 12550840499))) (node (node (lf 14161240211) (lf 17114325179) (lf 16980484269) (lf 136354475212896)) (node (lf 53328528777233) (lf 1695949) (lf 8389615675) (lf 53328528777233)) (node (lf 1532079) (lf 52232641372183) (lf 3309887) (lf 1532079)) (node (lf 1499191) (lf 436900846807679008) (lf 11274838056) (lf 1499191))))) (node (node (node (node (lf 9518817198302440767492) (lf 34088551759894) (lf 15101296848) (lf 126455112319016)) (node (lf 1243008891726479364) (lf 17114325167) (lf 69826438291535) (lf 15772450916)) (node (lf 811043) (lf 1794255) (lf 16980598971) (lf 811043)) (node (lf 7315267629) (lf 122609976533143) (lf 3162439) (lf 7315267629))) (node (node (lf 11074183301) (lf 1515701) (lf 495453140528414790) (lf 138550545711156)) (node (lf 47832446984199) (lf 1597507) (lf 15906709681) (lf 47832446984199)) (node (lf 125905692565637) (lf 15906480325) (lf 2089087) (lf 125905692565637)) (node (lf 7449468967) (lf 16846119067) (lf 3285391) (lf 7449468967))) (node (node (lf 13356032135) (lf 68723570810925) (lf 66527500738601) (lf 15033983072)) (node (lf 14429905047) (lf 15369543813) (lf 2023651) (lf 14429905047)) (node (lf 127005875314855) (lf 1513254010252525584) (lf 3260675) (lf 127005875314855)) (node (lf 11879686313) (lf 9298167940976811278492) (lf 100066027552796) (lf 11879686313))) (node (node (lf 11745239183) (lf 16980091037) (lf 1958123) (lf 125358687682646)) (node (lf 981886983818403986) (lf 15637995657) (lf 17114783927) (lf 981886983818403986)) (node (lf 128104447385737) (lf 14430134419) (lf 3195179) (lf 128104447385737)) (node (lf 1482805) (lf 14967070935) (lf 14362001443) (lf 1482805)))) (node (node (node (lf 1597575) (lf 9076626847213796245654) (lf 1876069) (lf 138549740404776)) (node (lf 10537312403) (lf 12819292335) (lf 17114718439) (lf 15772467302)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 2072701) (lf 55528357437477)) (node (lf 11879686309) (lf 1108003719927611542) (lf 3195211) (lf 11879686309))) (node (node (lf 4764803079) (lf 4228358203) (lf 131407277777063) (lf 117659958689846)) (node (lf 12282159251) (lf 811075) (lf 1071986469257216176) (lf 12282159251)) (node (lf 1026919682631049348) (lf 7449747535) (lf 69827176415294) (lf 1026919682631049348)) (node (lf 12819226791) (lf 68725987057741) (lf 3219847) (lf 12819226791))) (node (node (lf 1188959098322862084) (lf 11658900734477227884572) (lf 15638257833) (lf 15436636262)) (node (lf 101165137297544) (lf 12027664488512300269574) (lf 2056403) (lf 101165137297544)) (node (lf 1035927981531660455) (lf 15101206733) (lf 3178761) (lf 1035927981531660455)) (node (lf 1466419) (lf 53332690001999) (lf 123155772080156) (lf 1466419))) (node (node (lf 927837190414786694) (lf 1564735) (lf 68726792429645) (lf 136353804124246)) (node (lf 990878240020267148) (lf 127556637982856) (lf 2039929) (lf 990878240020267148)) (node (lf 8560118009301034107016) (lf 14765670548) (lf 3326251) (lf 8560118009301034107016)) (node (lf 270245118056103956) (lf 17114587351) (lf 876579) (lf 270245118056103956)))) (node (node (node (lf 1409359877) (lf 101717107974313) (lf 486444291670442020) (lf 13087703092)) (node (lf 12147925125) (lf 12819341489) (lf 17114718383) (lf 16643981419)) (node (lf 55528894341157) (lf 7315529805) (lf 68727664771132) (lf 55528894341157)) (node (lf 15906218149) (lf 6376104027) (lf 3211601) (lf 15906218149))) (node (node (lf 9597689991) (lf 12685107355) (lf 8781695141208057757862) (lf 12214689846)) (node (lf 1761431) (lf 1859779) (lf 1007715) (lf 1761431)) (node (lf 30239321546759) (lf 14027448519) (lf 1148555359906676926) (lf 30239321546759)) (node (lf 16040583343) (lf 14832853149) (lf 13087408144) (lf 16040583343))) (node (node (lf 9731907717) (lf 103916399665309) (lf 2040041) (lf 1925315)) (node (lf 12349259912) (lf 15503909063) (lf 1728691) (lf 12349259912)) (node (lf 468400752277372964) (lf 1712273) (lf 3277079) (lf 468400752277372964)) (node (lf 3959873587) (lf 69825364418639) (lf 136349911810076) (lf 3959873587))) (node (node (lf 10134659219) (lf 1432213954964701230) (lf 15906676941) (lf 126458870415456)) (node (lf 122056126677134) (lf 647235) (lf 2056315) (lf 122056126677134)) (node (lf 1433773) (lf 1761367) (lf 3162431) (lf 1433773)) (node (lf 828761849185206420) (lf 436900847076180048) (lf 17046683683) (lf 828761849185206420)))) (node (node (node (lf 4630814725) (lf 1515703) (lf 1044961022799544484) (lf 126455917625396)) (node (lf 12147990677) (lf 12752224440) (lf 9372022478413690945710) (lf 17047576702)) (node (lf 99517145063557) (lf 14027432133) (lf 139105000063164) (lf 99517145063557)) (node (lf 3288719399) (lf 16846135515) (lf 3342701) (lf 3288719399))) (node (node (lf 11208351879) (lf 33539064504349) (lf 1908841) (lf 139650191573046)) (node (lf 12282159251) (lf 15369609413) (lf 811059) (lf 12282159251)) (node (lf 56628540137479) (lf 16040845519) (lf 3187075) (lf 56628540137479)) (node (lf 26941055115281) (lf 139103322218653) (lf 139647641436176) (lf 26941055115281))) (node (node (lf 1187977) (lf 12685058205) (lf 909419) (lf 16913031292)) (node (lf 14698127515) (lf 14027382981) (lf 16712130775) (lf 14698127515)) (node (lf 92919941079177) (lf 1761491) (lf 3309861) (lf 92919941079177)) (node (lf 12148170899) (lf 140202833862863) (lf 12080021539) (lf 12148170899))) (node (node (lf 7748434236364146507923) (lf 12819292335) (lf 15906480301) (lf 138553498501216)) (node (lf 158331889221648) (lf 1679555) (lf 8523833435) (lf 158331889221648)) (node (lf 1925295) (lf 423386749323591750) (lf 3178821) (lf 1925295)) (node (lf 34638307581975) (lf 436899747296051232) (lf 13087604776) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1a9e31783930c61 0x1aa616583cf06fd 0x82610484cb0421 0x14ba108c1db0419) (w 0xa1c0c146ab89f2 0x12e4297427d84fa 0x1abe11381f48d5b 0x1ac627283eb0711)) (q (w 0x1ace21584bf0409 0x5d413981330401 0x15142ad85690236 0x1c29e85430a7e) (w 0x132c26a84348ab7 0xf841ed830e8d6b 0x1ae626083808d6f 0x147235dc1d10405))) (q (q (w 0x13941c646bd8a06 0x145a360c0b70d7f 0x13241c846c389f2 0xb0c1b8438b8716) (w 0x39a362c0a10723 0x158a363c1e303c2 0x11d430e45638b4e 0xa140c146c98c4e)) (q (w 0x140c29046cb84f6 0x1b3e04d836e8d9b 0x163a27ac45709e9 0x8a430646d18b5e) (w 0xd5420046d3845a 0x1b5613086cc8803 0x3d236bc2930411 0xa4c10646d98526)))) (q (q (q (w 0x106a36ec4e70db7 0x1b8616086df88ea 0x17ea371c4550835 0xe3a372c21f0452) (w 0x12e429546e785ae 0x1bae15e836c8dd3 0xe2a376c5030a3d 0x110433a46ef85b2)) (q (w 0x2a62aa80a88de3 0x60a2aac09b0b89 0xaf41ba46f3838e 0x1bde1aa84068deb) (w 0x13ca37cc1d103d9 0x11d429246fb89c2 0x1bfe04d80d48dfb 0x1c0611382290bf1))) (q (q (w 0x164a381c09b0c51 0x5d417d856d0b32 0x119c24b81828e0b 0xa72383c25504ca) (w 0xb6400947098396 0x1c3614482a28e17 0x15be0ba854d0add 0x832387c35f06dd)) (q (w 0x12fc20a471183c6 0x1b061f786c08e27 0xbc22aac0950aa9 0x60a18fc2ef063e) (w 0x196c0094715831e 0x1c5e16c838e8cb7 0x1492385c2b30e15 0x13fc297471988da))))) (q (q (q (q (w 0x132426b820e8e37 0x1c7e03c80f48e3b 0x10122b6c56d02e9 0x3841d443e387c6) (w 0x72c15140e186d2 0x1c861c9838486d3 0x1c8e22c81cb02d9 0x1c961d882490a2d)) (q (w 0x1bd2393c1d103d5 0x17c06846f58786 0x1cae02f80d68e53 0x107a396c2c706e1) (w 0xd44179472f8582 0x1cce0e882008e63 0x168a39ac4bb0a2d 0x1b4624582fb0da2))) (q (q (w 0x150a39bc5030a61 0x1ce600385690b56 0x1cee12c826b0305 0x7a239ec4d10a75) (w 0x76c0fb473f83a2 0x1d0e1e8837e8e83 0x96e12d826d0305 0x1fa136c54d0a95)) (q (w 0x6540c1454b83be 0x8440fb81f50516 0x44c0ab454d83b6 0x1d1e0f081828e8b) (w 0x7b23a4c50509b1 0x9e414f474b8212 0x1d3e11e82a08e9b 0x12b419b847f061d)))) (q (q (q (w 0x12aa3a8c2b30966 0x12ac24184b30326 0x1d5628581828ea7 0x1b2a3abc4dd09e1) (w 0x1d6615282a304c6 0x150e2a28543000d 0x15160d781ab0539 0x12b425983230905)) (q (w 0x1d6e11e85168907 0x144a3aec56f0b51 0x1d1c106475f8636 0x76c0f947478292) (w 0x1ce639c81748ec3 0x5d23b1c46d0a25 0x164417d45698ad2 0x1d9612881828b23))) (q (q (w 0x95e13482570305 0x14241f480df0751 0x1d9e0ca81f484d3 0x1a3b4c4bb0a5d) (w 0x14ca29ec53f0a7a 0x11ac3aa453f8506 0x1dae28185328eab 0x107a3b6c1d10409)) (q (w 0xa4c29d42c7858e 0x1dc606d80f08edf 0x1842392c4f90e49 0x1fa3b9c60107a2) (w 0x1d5a3bac08f01b6 0x37c07844318862 0x1de61af838c8eef 0x3620d8c1b100dd)))))) (q (q (q (q (q (w 0x12e41bf477b80c2 0xa4c39e86dc8efb 0x9743b2473d816a 0x1dfe15c83748ecb) (w 0x104a3c0c35f06e1 0x1e160f68783897e 0x1e1e25983230959 0x147c268818f03e5)) (q (w 0xd9c1c741938326 0x1e2e27680c30f13 0x1e36130869d0ec9 0x94e12982630305) (w 0x5e40ee812d03e5 0x114023820e8f1f 0x121c24487048f23 0x1e5625e842a8f27))) (q (q (w 0x8343c881af02a1 0x1e4605e838f041e 0x25c06c802303ed 0x1e660e282a28f2f) (w 0xa8c152827f04a5 0x60c129874c8f37 0x1d363cd81c9038a 0x14621a7c34f080d)) (q (w 0x188c35b451988e2 0x72436546b78c2e 0x10123cdc29f054a 0xf74202479d8696) (w 0x146612585188f3f 0x8340d580b902a1 0x10bc10547a18416 0x34a217c2830a66)))) (q (q (q (w 0x60a010c0d70042 0xa9413c827f0392 0x1e541c14279853e 0x1e8e06e823a8f2b) (w 0x1e9627382830415 0x10ca3d3c2b90829 0x37407847a9890a 0x1eb623a851e8f57)) (q (w 0x7ec0ee81ad0e29 0xdc238ac2a503ea 0x1ec61af87af8136 0x12c2136c26d000d) (w 0x6de0e282a3036e 0x103422484e90871 0x14cc0d9820a8873 0x1ece27385030522))) (q (q (w 0x76c10881af041d 0x1ede20484288f6b 0x8223b3c76703ed 0x102421547b98356) (w 0x15363da854c8f77 0x4b23dec7550a65 0x7dc1b887bf8582 0x1f0e04d81f68f83)) (q (w 0x1f1613282550305 0x14ca3d4c2c90f51 0x1ee415147c789a2 0x941b8427f84fe) (w 0x1f2614082088f73 0x1d523e5c4f90a59 0x1f3629c8535092e 0x1f3e0ed80b50db9))))) (q (q (q (q (w 0x1f4612e81c90549 0x1c5426884650a3d 0x1c56130829f03ea 0x14de29b84c50a71) (w 0x127a0d8c03f0361 0xacc16e449f88ce 0x14e610c87ce85bb 0x502239c45d08e5)) (q (w 0xaac16741418206 0x123622f848c859f 0x122a15dc2a90575 0x1184205448b88be) (w 0x46e080811a8817 0x1d1a0c9c26b0325 0x5ec3a8474789d6 0x10be273842e8ea3))) (q (q (w 0x156a3c9c45f0f25 0x1524003455b8202 0x15062a080068a93 0x5d2003c547000d) (w 0x159c0ba45478aca 0x5d62b581748acb 0xbea2b3c58d05f5 0x164c17d456b8b1e)) (q (w 0xbee2ca82fa8b1b 0x15da205c59b0815 0x16b42c345778b5a 0x163e2d685a08b0f) (w 0x159a2a3c5ad0a8d 0x16bc2a045678b5a 0x15962d785648a83 0x15722b5c5af0ad5)))) (q (q (q (w 0x16ac2b0455d8b56 0x16062d385808ac3 0x5d2003c5a7000d 0x16642c141758b4e) (w 0x162e2cc858a8b07 0x16322a4c5990a91 0x195c009458d8b32 0xc1618280128b27)) (q (w 0x4a15ac2b50025 0x179400942b18562 0x166632a80128b2b 0x4a153c2a70025) (w 0xadc00942b38566 0xbfe17f8012856f 0x4a185c30b0025 0x192c009459b8bfe))) (q (q (w 0x169e32f80128b43 0x4a2d5c6630025 0x18b400945ad8c86 0x179632780128b5f) (w 0x4a2ffc6470025 0x16dc00946178c2e 0x4e2e580128b6f 0xc3a008c011061d)) (q (w 0x3c187400b8016 0xc3e083840a801f 0x1e42205c7470411 0x44c3c245cb89da) (w 0x146c23684208c5b 0xdd41b883ab09a6 0x191e08984188c87 0x192e089871303d1))))))) (q (q (q (q (q (q (w 0x193e22882c105e5 0x8c096465586aa 0x196a32bc1f70ece 0x1a64005800f0022) (w 0xd5416282f28cbf 0x2bc158466388a2 0x2642cd47138172 0x123c2564747811a)) (q (w 0xacc1774785889e 0x1e4605780b90e26 0x166a08fc11f03ed 0xa8a3e7c0b9015e) (w 0xae41b94287850e 0x1f5601381f28fa7 0x60c3c7c78f03ba 0xa9414f8193035a))) (q (q (w 0x12dc28941938e2a 0x42420a41ad8826 0x4d409d8738896f 0x1c562818534826b) (w 0x7d20c9c2610325 0xa6a3c7c1dd0f1e 0xf3438d47d784de 0x1f6609c87b68e37)) (q (w 0x55a0eec1dd0f45 0x1fa3d1c1030202 0x10f23edc3670182 0x76410147dd85ae) (w 0x1f86140820c8fbf 0x10243f1c1390855 0x1f9e16886b08fcb 0x197a375c3c10dd5)))) (q (q (q (w 0x8123f4c3ed07ce 0x3c2d547eb826e 0xa823f6c69f0016 0x104c2f547ef8512) (w 0x1bba3f8c101020e 0x15cc12647f3818a 0x9dc0ba857a849b 0x2041b74573845e)) (q (w 0x31606287168feb 0x145a3fbc3ed0715 0x68c29647f989fa 0x151c2b841a38342) (w 0x7420c41c18382 0x13a416b83888ae3 0xaec13685848ff7 0x7d23fec2a9003a))) (q (q (w 0x1c523ffc1db042a 0x118420948018526 0x200e0d0820088c3 0x104a402c0330855) (w 0x9843ff48078812 0x201601888048fff 0xaea00ec01d0829 0x123c25943138626)) (q (w 0x202e20484109013 0x1d822b8c1150ae1 0xd1a3b0c21504c2 0x106217ac2f905ea) (w 0x84217cc319063a 0x117c2954211842a 0x1404297434788c6 0x118e24785368833))))) (q (q (q (q (w 0x123c22682d70865 0x117622e8460901b 0x4b2230c0290561 0x6c0ac480f88fa) (w 0x4400785a09023 0x123c29d48138016 0x20560e685b48a77 0x16fa40bc3d30a5d)) (q (w 0xc941e34819839a 0x11f4376432586e2 0x44159426b84d6 0x1f340e482a09037) (w 0x1674239481d8512 0x16a4245459d8b1a 0x208613e8532903f 0x124e24981490869))) (q (q (w 0x44005800f0b59 0x1d9c3e048238cda 0x1d9e36281df0122 0x13b416c80c9071d) (w 0x209613e87cc8f83 0x7240e2827d0f79 0x209e20484148f7b 0x110c3ec83330855)) (q (w 0x1e1a414c1390812 0x123c3de844d091e 0x20b615e83709057 0xbc23fdc35f0ff5) (w 0x197a417c44d05ae 0x147a418c34906a2 0x11f428f48338a0e 0x118239dc1830e76)))) (q (q (q (w 0xf342c64835801e 0x443f6483787a6 0x110c3f247ed8d3e 0x20e61a283fe8fcb) (w 0x20ee0e481c50305 0x206a135c26b04f9 0x1b1240dc2d105b2 0x94175483d86be)) (q (w 0x2441b8483f85e2 0x210622b84f28123 0x55a3eac7d503e9 0x24415948438272) (w 0x20f41af82d905c2 0x211627c852a85c3 0x11ee23d83c10d79 0x7ca278c4db09e1))) (q (q (w 0x132c28f87d5101e 0x1d7424646bd898a 0xd4167413d827a 0x203e1f283888ebb) (w 0x211e247844d0865 0x1e72406c4e51019 0x6d4037479d87c2 0x166a0dac0f901ee)) (q (w 0x25c06c484980a6 0x2cc2cd484b80b6 0xeec1ba484d815a 0x214623a851c909f) (w 0xa0413f87c5053d 0x2f4069427f816a 0x138c24787bc90a7 0x215e23b84b490ab)))))) (q (q (q (q (q (w 0x83c42cc03b01a9 0x217605e838c90b7 0x1f1414e84a10dd9 0x166a250c76b092e) (w 0x1c741c7485f8586 0x14c15a471d817a 0x218e05980d690c3 0x21963e8827d053d)) (q (w 0x362433c0bb01a9 0x1efa434c0d30072 0x10c421a47bf8586 0x103420e44318866) (w 0x24c02b80ce90d7 0x21b61af838e80af 0x52424e87c70f49 0x127602181508293))) (q (q (w 0x1e9613383c50d99 0x21b23e3c2c106d9 0xd5420240c98192 0x40c082820090df) (w 0x21ce161836c90e3 0x7ec0fa81df08c1 0x21de03c82a690eb 0xe841d2887306de)) (q (w 0x21ee24b853690f3 0x6e629b81b901f5 0x109a43bc09910ed 0x1214247864d0882) (w 0x130c27c86610a62 0x192415782ad0556 0x21fe124872690fb 0x220604e82c306e9)))) (q (q (q (w 0x10061d083a30801 0x1984441c4f90985 0x14ee271853a910b 0x126c443c2d30865) (w 0x111c20a449b89c6 0x138c24785309113 0xab415587428a63 0x1b061af86c09117)) (q (w 0xab4446c1d10985 0x2c153488f855e 0x224e1a588918022 0x225611b825f01cd) (w 0x7d443a84d70f5d 0x89c43b889510eb 0x225e03d80d2912b 0x225643b8227112a))) (q (q (w 0x36244cc113104d 0x225c153889b80b6 0x16c068489790ee 0x44c444489d854e) (w 0xdc2444c2af0552 0xd7c43b889f8582 0x228e44486489143 0x21e444a86151142)) (q (w 0x228644b82290bfa 0x16c452c1970255 0xb0432a872f0836 0x111c3268649081a) (w 0x19562fe843f088a 0x192408482c10c85 0x92432a864b03d2 0xeec1de865d0b92))))) (q (q (q (q (w 0x21dc15483930c8a 0x190e2fe861503a2 0x28c44e807d113d 0xaac44483830c92) (w 0x225430a8877055a 0x225445086410c86 0x8a42fe862b10f2 0x99c2924643912e)) (q (w 0x225e0e5870c8cab 0x35244ec22901a5 0x22742fe48a180c2 0xa9c444807b113b) (w 0x185416082c30c92 0x1ee43b8375112a 0x1f8a373c4e90dcd 0x1ea43bc2af0556))) (q (q (w 0x224a03dc64310f2 0xd7c320435386a6 0x12541f885368c87 0xab427b84c290f3) (w 0xaac1c14893855e 0x115c2784895855a 0xc96192836e914f 0x22a632688770bf9)) (q (w 0x13d21a9c65306a5 0x1ec32c88ab845a 0xe24022838c80f7 0x22be19c800e915b) (w 0x106a458c043071d 0x2040f548b38582 0x22de1f6800e916b 0x39a45cc35f0dd5)))) (q (q (q (w 0x22da1d3c507074e 0xb6445c838b0746 0x89c04d80d2916f 0x22de05d88b69177) (w 0x185427281d11109 0xd7c45d865d071e 0xab432982d9116e 0x18ac03d80bb055e)) (q (w 0xf04036800e910b 0xa2429080fb0742 0x13dc11e82490cba 0x17240e8888f03d6) (w 0x20404d80950c2a 0x14c059865301a2 0xdfc1e487430cc2 0x22de1c982ad0556))) (q (q (w 0x22f61d283a106dd 0x1ec44288b70c81 0x221631588ab0cb2 0x39a45bc3ed0fe5) (w 0xe9c29082370802 0xb6c17742378776 0x1ec0068236874f 0x22ba11bc8850c8a)) (q (w 0x14742038403064e 0x22f41b7884f099e 0xefc03d8653012a 0x8de4428645046e) (w 0x17221dfc0b301a1 0x26c04a861510fe 0x14c1df84018102 0x18ac03d82370cba)))))))) (q (q (q (q (q (q (q (w 0x8de1af87c680f7 0xdd21a9c00f06a5 0x22a21dfc09b0582 0x1fa2e4c44d08b2) (w 0x2c404581df06ce 0x22161af86e6909f 0x2242454c5071075 0x11d44194891801e)) (q (w 0xd2c32983529067 0x194c44843538642 0x22441f084049123 0x1bdc1dc83b306a6) (w 0x22be02d866286a7 0x14da45fc363113d 0x220a460c3390676 0xa9a441c2af055a))) (q (q (w 0xd9c37348c3811a 0x231e04c88c2918b 0x195a45ac8b50e1d 0xd24259465780c2) (w 0x12d419d84ac9193 0x233628483249197 0xd2422882c105d5 0xed444888cf85a2)) (q (w 0x213c15348d18782 0x17f44448615107e 0xd24178805300c2 0x22ac32c807b05a2) (w 0x172621f85c891a7 0x18ac468864911a6 0x23461e083b51122 0x12aa2e4c5c90c55)))) (q (q (q (w 0x230c44f48d3892a 0xbcc26982d50046 0xb0420d842305d6 0x235616982f09187) (w 0x11042fe864d00c2 0x235e4558659088e 0x230e1a484751185 0x1d0c23688d30cc1)) (q (w 0x230c32488d70822 0xab415585c90692 0xd4c32282af0552 0xed444888d10c82) (w 0xce417648c38782 0xc1405d838b00a6 0xb4404c808d06d6 0x2346029830486d7))) (q (q (w 0xce426582f100fe 0x234e168838b071e 0x235e05d80b1054d 0xdc42e482c311a6) (w 0xe4c320835f06d6 0xed41e088911186 0x19641a9864500f6 0x21dc44e436b9156)) (q (w 0x235c373864d0882 0x227c1b886490586 0xe4c320835f0c56 0x22ac32c83530c8a) (w 0x1974200862a8b93 0x45c09e440186d6 0x105427e87bb084e 0xaac22088830986))))) (q (q (q (q (w 0x19442f182ad05ee 0x22ac32c82af0552 0x172208bc62b03a2 0xf2443e413d8802) (w 0x138c20784f703a2 0x13e433081170c9a 0x18ac4558659111e 0xdfc360864085ef)) (q (w 0xab415582f70803 0x4f444784f90cc2 0xbde1b5865d0c56 0x4f415682ab0801) (w 0x235c04c872c8803 0x17261af84e5071a 0x28c328c28901f1 0xf242e48641112a))) (q (q (w 0x13e4330807b0802 0x1974315813d111e 0xbde17b864906d6 0xa9a1b5c0b701a1) (w 0xdac012840180a6 0xdfc320884f0f62 0x26c03d82ad0556 0x172602980d0804b)) (q (w 0x1b1446b86ef054d 0xf2403d835f109e 0xd8c2a546ef804a 0x34401b805b054e) (w 0x190444a80a301ee 0xf2404d807b0dde 0xbdc30a8025804a 0xd7c3f34037827a)))) (q (q (q (w 0xe4c32186ce827b 0x19641a98645004a 0xdba012c0371156 0xa9a17bc35f006e) (w 0x26404688d70e2e 0x192217bc35f05ee 0xdb432682c1022e 0xdc1af82f709d2)) (q (w 0x45e32e80250c2a 0xdfc05183c90ca1 0x13e417bc661112a 0x45c3208393111e) (w 0xaac32e80250c2a 0xd4c322807b055a 0x9631588ab0cb2 0xab4155874305ed))) (q (q (w 0xd4c322839300f6 0x104203dc8ab0cb2 0x45e15782a90882 0x20bc254822902dd) (w 0x1934084843f00c2 0x45c20b84110bfa 0x190415782a91112 0x11b4455865900f6)) (q (w 0xdc4498522822f 0x45c31581d1004a 0x9411e88b4804b 0x74403d8641006e) (w 0x26c38740258c56 0xdc32480250c2a 0x8da012c07b0c82 0x9403d8641006e)))))) (q (q (q (q (q (w 0x1e2c46882ee804b 0x94329881b1122 0x18406685ca806f 0x1fa03dc0bd0dce) (w 0xe8c15381e3011a 0xdc1b2838d0f82 0x1cc401280bd09da 0xd9c03d889e806f)) (q (w 0xdc02982a703c6 0xd941c64037804a 0xd941f3838c80f7 0x33601284ed00ff) (w 0xcdc06683511121 0x2f402d82f305de 0x106a01bc037004a 0x8c15340cd89a6))) (q (q (w 0x13540f1803b083e 0x8e012820d0412 0x134c20f88a50835 0xbde10f8024822f) (w 0x35420f80810e95 0x1b7401181cf09aa 0x28c33084e70526 0xab415583830e86)) (q (w 0x19041c982f7004a 0x14e43304023806e 0x18541bf802507a2 0xe4c15682ab0046) (w 0x8e32280370c82 0x2e40578663054d 0x8c17b80d7004a 0x8404684008047)))) (q (q (q (w 0xde01182f701a6 0xe4057805b054d 0x8e0128023006e 0x35a01bc08d117d) (w 0xd4e05c829380a6 0xbdc01186fb0cb1 0x2e442d4023804a 0x8e228802285ef)) (q (w 0x1cf2200c21f04fd 0xf241e88661091e 0x19341bf802509d6 0x12a61c982ad0556) (w 0x198405181310dad 0xaac3a183830f76 0x11041c98025055a 0x138442042ab8952))) (q (q (w 0x1964254c025055b 0xaae01186490556 0x1964270c8890bf9 0x86411182210c2a) (w 0x8c32480250556 0x1f0446383708557 0xaac320835f004a 0x9411182ac8557)) (q (w 0x190e03082f28c57 0x192422385fd06aa 0x196415586450046 0x18427042ab8c56) (w 0x8c324862b0cb2 0x36405c88c689c3 0x87c270802501ae 0x10fc15544e1804a))))) (q (q (q (q (w 0xaac25b87c28557 0x138430a81db0432 0xabc15480230c92 0xf438e4023804a) (w 0xa4a154c4ed0076 0x8c01282c30e26 0xa4c46380d28527 0x8c01282c30e26)) (q (w 0x8c16088a28527 0x86430a82210bfa 0x12a2011c0250526 0x9401186590446) (w 0x88e04d87fe8047 0x8ea149c65701a9 0x4843a040e381c6 0x1ae41024121842e))) (q (q (w 0x77614681dc8557 0x82a146c1c30de5 0xe5c17d44a989d6 0x138c21d431d863a) (w 0x9cc3824397891e 0xa409544b784e2 0x8e611c80e689c3 0x145400d826d0639)) (q (w 0xc760f4851703d6 0x87c315c0b50411 0xd9440746498362 0x8e407b464d89ca) (w 0x194612385168473 0x157405387eb0235 0x15762b685690a92 0x91c0f4818b0a35)))) (q (q (q (w 0x81401a83828caf 0x86c1564659814e 0xab605e838e8437 0x121c2b3835b059d) (w 0x161c2f684290856 0x11bc15d857f089a 0x130c2f587f1082a 0x4082810308a2)) (q (w 0x178c08381010006 0xe27c843f0bde 0x1232050c0a1023d 0xaec165857f0b1e) (w 0x105423787bb0f6e 0x11342f587f10bda 0x404000810308a2 0x47e21f8171020e))) (q (q (w 0x1652170c2e10f15 0x179c1af82e10f82 0x47a170c003023e 0xb8441e85e70006) (w 0xc11185f48007 0x2e405785948007 0x85c0ed8292823f 0x47a090c09b0242)) (q (w 0x85c0ed81210142 0xeac3df8372823f 0x47c3ff85f50d86 0x139c2fb81f70992) (w 0x5dc0ed81f5047a 0x85e1d586ce8243 0x26c09080b50f69 0x17ac16b84388243))))))) (q (q (q (q (q (q (w 0xd7c44f4223888e 0x48610a81208527 0x42170c6e10be9 0x118415f83670e92) (w 0x10e623a841d0836 0x14ac1ac83c90711 0x10e42fa84f90986 0x10cc2fb84850922)) (q (w 0x88c16b880d0296 0x13ac08385f1020a 0x17b422385eb081a 0xeac3b14223888a) (w 0xd6416087c70836 0x123c2fb84f90986 0x10e62068107020a 0x16540c1850d0021))) (q (q (w 0x106c094812508ee 0x4842f882c10e5e 0x10cc16984350296 0xc22385eb081a) (w 0x17cc22285ed09d6 0x48608f85dd0436 0x13e41e4876f0bed 0x13641ac84c306fe)) (q (w 0x10e421982c90242 0x10342758107020a 0x88c2f384450bda 0x47c2ee84470bd6) (w 0x76c10d85f30006 0x17ac206800305c2 0x177422285ed088e 0xe10d85f3023e)))) (q (q (q (w 0x22bc17b80370b29 0x17ac0ed82190136 0x11142f684eb088e 0x47c2ee821b0be6) (w 0x4a605e88848243 0x4842f483930bce 0x86c2f984450bda 0xe001811f0bba)) (q (w 0x40c0ac80490dfd 0x47c2ee80030202 0xe02001c0b50432 0x2c2ca411f8dd2) (w 0x86e15480d68243 0x2c00780110b29 0x123c271876a8447 0x48600781208553))) (q (q (w 0xb8627c83d10a55 0x40c10280a31175 0xe00185e1020a 0x120a17bc3630ecd) (w 0x12406a4439891e 0x1d9413e879888c3 0x1702241c8650fa2 0x20404a81ef0492)) (q (w 0xc2ef8101020a 0x104c23782ba83df 0x41c0808001082a 0x17b43ab85f2882b) (w 0x143621f8443088e 0x14342ee82290ef5 0x21c2a98581082a 0x4082824903da))))) (q (q (q (q (w 0xc2ef8101000a 0x227c2f581e903de 0xc2ef8101020a 0x41c261835903de) (w 0x3c2ca41ef820a 0xf0c1db8222882b 0xd2420b877f0be2 0x123c3c284b308da)) (q (w 0x227c2f584410bda 0x72c21f81070202 0x9242e084f90bee 0x177c080810503d2) (w 0x125446441078006 0x11dc09184148447 0x17b422085eb0e5e 0x17c425984b5091e))) (q (q (w 0x88c1b1836109a6 0xd440904123887e 0x17c40e582230246 0x4861b18361087e) (w 0x484083808103d9 0xc2ef8101020a 0x13ca083c4f90bee 0x41c2f984db0456)) (q (w 0x41e21f84f90bee 0x103420d84791041 0x17ac271848f0582 0x17cc22284470bda) (w 0x17c408385dd09e2 0x10fc27c85f709ee 0x15dc13b8870820f 0x21c10f85510bc2)))) (q (q (q (w 0x4140f681e90492 0x5c408080050002 0x13e400185df02e6 0x28c069400183de) (w 0x1dec3d185dc800b 0x1784141829b0376 0x17dc0818005040a 0x8f40f6808109f2)) (q (w 0x177c082810103d2 0x40f781070006 0x1611e87188003 0x40e22387ad0bd5) (w 0x7a2083c0810efd 0x40408282a1047a 0x6ec13780030bbe 0x48e114829e8243))) (q (q (w 0x1e8c2ee81e9047a 0xc2ef81010242 0x486082887104de 0x40a0b8c4970f89) (w 0x48c15085dd1152 0x17c409081e9047a 0x9bc00185df0202 0x42fa810510e2)) (q (w 0x9e2000c8ab0be6 0x7a411e85f1043e 0xc2ef8101020a 0x1bda000c0010bc2) (w 0x16406c40038776 0x2c446241018452 0x12d419d849e8207 0x2044504105895a)))))) (q (q (q (q (q (w 0x1bda0b9c2290243 0xabc18741ef877a 0x9e622087ba8457 0x1fba157c4410f6d) (w 0x1374218430f839a 0x32627680c88677 0x20aa20ac441100d 0x13ac0a4441789c6)) (q (w 0x10c622187d88293 0x10ea24bc443104d 0x105a21bc437098e 0xa440a444178606) (w 0x111422386828293 0x10ee03b87888523 0x20d226dc1130df1 0x110444c44dd8022))) (q (q (w 0x1d4402873889e3 0x7b40f481a1045e 0x744399820502ae 0x7a2279c0010272) (w 0x7442798157030a 0x5c0f644f38272 0x7f401281d109e6 0x4e422184f382b2)) (q (w 0x117c286c1130812 0x8ac26145538862 0x159e08c81ec8457 0x20022bbc1390409) (w 0x1a1c409457f89ce 0x2940ec82048b03 0x2c404580d283b3 0x28426b86c48b0f)))) (q (q (q (w 0xf1c1b940a1844e 0xbfe17f830b0562 0x17fa0a1c14302d1 0x3622c7c0b3015a) (w 0x1840b6416582ca 0x59604d822702ca 0x14414681430305 0x77c19282ff061a)) (q (w 0x984128825f09ae 0x26c0fd81f704ba 0x362028c0a1044e 0x144113809b02be) (w 0x50e1c983808143 0x2840b281670e45 0x16da028c22700a2 0x16f4007800b0022))) (q (q (w 0xf541eb87048143 0xc541fd415f8002 0x43c9416587fa 0x4d6000813482cf) (w 0x1a0efc0010a79 0x42a040078002 0x946000826c83ef 0x1522136c0010a85)) (q (w 0x42b6428d8002 0xc56000856e85ff 0x151a1fec0010ad1 0x42b2453d8002) (w 0x5d600081748a83 0x7022a1c0010e09 0x43fe41c18002 0x152600085728a8f))))) (q (q (q (q (w 0xc7225bc001096d 0x42ae431d8002 0x157616182ee8003 0x12ba2b2c26d0b49) (w 0x153a0c7c197031e 0xa342af454f83be 0x3c2ff411b8236 0x157e33d80110016)) (q (w 0x15a610284bf0851 0x1daa2b6c11303d9 0x664079417182e2 0xe9407341998336) (w 0x87c106407d80fa 0x66e26b84c9017a 0x7a40f5801b0235 0xe96113884a8237))) (q (q (w 0xdd2054c1f70151 0x182a0fbc2c30132 0x15ce223856f8396 0x119423383550955) (w 0x1194235851e8b2b 0x119422588b28b4b 0xf4435545b788d2 0x9bc144869f0b7b)) (q (w 0x80c05188848b83 0x208c140863903a2 0xc242af826f0b82 0x169434e830d0606) (w 0x11342ca45c1852e 0x16dc34345958b82 0x10d22b9c5730b6f 0x21a443a45c18892)))) (q (q (q (w 0xa6414b85dd8136 0x16562ca8623052f 0x7d22efc4cb0fa9 0x4e410045e18136) (w 0xd4c31c45e383a2 0xa642b7826f0bc6 0xa5c31185950d1e 0x179e04680d28adf)) (q (w 0x1dc06c45e9815e 0x178c31c45eb81ae 0x164c0e5860b0bd2 0x1a3c14c826f0ade) (w 0xa5e14b86230b2a 0x15be05780b90b25 0xa6414b80991135 0x11a423288b2852f))) (q (q (w 0x17a609c815a8b2b 0x164a2f6c4510b29 0x17be2f580d70176 0x1f0a2f6c5ed0d0d) (w 0x4240898623044e 0x164a2f8c1bb02ae 0x4e42f845f3811a 0x14cc26584e70c72)) (q (w 0x119c14b860b0886 0x17ba2fac5ed08d6 0x1d122f7c0d90132 0x127410645f78272) (w 0x1274105465d8416 0x164a24ec1db0422 0x35c2f583a50166 0x6ec22185e90092))))))))) (q (q (q (q (q (q (q (q (w 0x198630586390bda 0x1e3436183ab10e5 0x13240bf85df047a 0xec437b867a8bbf) (w 0x97c36185d50756 0x1d840f9869d047a 0x76c24e85df025a 0xa5c0bf817b0cc2)) (q (w 0x1a7c2f6840f084a 0x4c431541f38bea 0x110c14b81bb02ae 0x188c30585ed0226) (w 0x210c31c45df83e6 0x7cc31181130bbe 0x182c2f684430376 0x4e410f863883e7))) (q (q (w 0x110c0dd811302ae 0x177e2f681f30c16 0x7cc2ef82270c45 0x177e04c80d883e7) (w 0x11ac1af84ed09b1 0x7ca26cc1db08d2 0x138c29941f38396 0x17d627c85128bdb)) (q (w 0x18ae0f9844d0d1d 0x1692330c4e90fb9 0x169634e817f0f1a 0x424089841d0d0d) (w 0x11a4232815d0cc7 0x1074270841a8d07 0x11a4232817b09c3 0x119c16f84aa8d3b)))) (q (q (q (w 0x1be4040837108ca 0x17c40e5860b02aa 0x13ac31c869d0b02 0x10d435a84370992) (w 0xc34234868303ce 0x182c23383030612 0x6ec0f9868f0396 0x4c4331815682ab)) (q (w 0x182c23281bb02aa 0x1a642b984690396 0x11a40f9868f0676 0xd74261415588ce) (w 0x55631581548607 0x1c4219dc093019d 0xe0221ac5930ade 0x2d410844ab814a))) (q (q (w 0x7cc347829709d6 0x164a108c1550c46 0x34a04bc08b012e 0x212c159808b015a) (w 0x554311408b844e 0x7cc34782db0116 0xa5e22684368117 0x58c0a6804310b1)) (q (w 0x5fc233843d0866 0x22c0f9868f08d2 0x188c04d82270422 0x85c28b404382aa) (w 0x1a7c11e878d09f2 0x132426584e303ea 0x188c113809b0086 0x7cc347817f02aa))))) (q (q (q (q (w 0x22e10f88528087 0x556058808d01a9 0x58e1ac87f503d5 0xdca0f9c0990be5) (w 0x63420942118f4e 0x219c2c942178312 0x1a1a0aac1550136 0x17da16dc4410b2a)) (q (w 0x153c027443d8886 0xb340538794809f 0x15be05b838a8a9f 0x7a408984510d0d) (w 0xd7c36281548ae7 0xec0b0815082ab 0x53c02380c882c3 0x11c45840c982a2))) (q (q (w 0x123418a85a8808f 0x145627c8514829f 0x10c23284670959 0x17c602985928b2b) (w 0x16522f9c11303d1 0xec42ea445788ae 0x17561e883f68b2b 0x119c23584e70a7d)) (q (w 0x119c22c84ac88d7 0x4aa29fc04308ca 0x165436145f7804e 0x7a22cac23d04be) (w 0x121c295462b83a6 0x2fc3ba448787a6 0x9e205fc36303c6 0x12c209dc13b059a)))) (q (q (q (w 0x4dc13642cd86aa 0x1194210413787fa 0x6c407d466388d2 0x119423382cc8363) (w 0x1f5a166c67b0086 0xb3402186ab0b2a 0x1a7c1e885a5044e 0x15c3634595859a)) (q (w 0x544275820d086a 0x3e41048649007e 0x87c14080b501f6 0xfe186830902fe) (w 0x7440f481130b6d 0x409c81d880af 0x6c089810b0d1e 0x116c39381e900ae))) (q (q (w 0x9cc13881d10ca6 0x9bc021874e80af 0x1a7c2ca862300ae 0x1a3c164829680af) (w 0x1ab42f181310e86 0xfc31c80570e66 0xc241fa83f308ce 0xe4c1e88377061a)) (q (w 0x165431182cd0d3e 0xfe30584570d32 0xa0410f80430545 0x9bc05181b080af) (w 0x12bc399820506ae 0x18439184590262 0x10c232830908ce 0x15c31c81d10452)))))) (q (q (q (q (q (w 0xc3418483f507e6 0x165431182cd06ee 0x15e235803f807e 0x1c320d8c3af1071) (w 0x188c01f82270086 0xc26053826c852f 0x1fbc256823d0ae5 0x744021846508ce)) (q (w 0x15c31c82970c16 0x153a01fc53f007e 0x6a42144057827e 0x1364336413f834a) (w 0x2041c84297807e 0x73c0f181eb0b26 0x84c11080c888cb 0xd7c3e08465041a))) (q (q (w 0x2f40bf826f110a 0x188c01f866d09da 0xb5c0a84213852e 0x87c104838f008e) (w 0x5fc05e84ed0336 0x17c2110c03f0cda 0x89c41e815505ee 0x1a1a0aac03f0cda)) (q (w 0x2040f481130526 0x55431181d10e4e 0x19b413782210c72 0x14214bc60b007e) (w 0xbde14b82cd07ea 0x164c098805902d1 0x28c05d80b1040a 0x7a408481730086)))) (q (q (q (w 0x84c31c81d10e4e 0xa5c114803f0cda 0x552021c2f70c46 0x55616683f500a2) (w 0x4c40b4c6610d1d 0x11a423387330bc6 0x34a0b9c03f0cda 0x1a7c3b481eb0102)) (q (w 0x18e410f82210506 0x188c305804302e6 0x5cc31c421382aa 0x19b43058213017a) (w 0x5543118043007e 0x51404c843482e7 0xa0427682290412 0x1c9a109c2291142))) (q (q (w 0x19b410986390242 0x8a40aa8623007e 0x1aec31c412182e6 0x19b409080a3017a) (w 0x5543118043007e 0x4c409c81688087 0x1ec2090c46908ce 0x25c2c981fb0052)) (q (w 0x89c45d80bb0162 0x10c11e803f0cda 0x10e10f87c88053 0x25e089840909e5) (w 0x198a0aac89f0d0e 0x4ac08986870582 0x5ec04080990df2 0x4840aa860b0c46))))) (q (q (q (q (w 0x1a3c06480430c72 0x188c22d817f0dce 0x19b4305835f0052 0xfc33680b7007e) (w 0x8a403080d68053 0x1642f740438052 0x10c05d80b10b26 0xfc33680290452)) (q (w 0xdc417180d08053 0x19b41e4835f0716 0x3da021c029007e 0x7cc07380418082) (w 0xe2c0218095011a 0xfc336830d0302 0x19b405b80290792 0x111c2db4029807e))) (q (q (w 0x115c34c82db0d1e 0x182a014c029087e 0x2112014c0290a7e 0xf5c1bf803f8666) (w 0x16601a81588087 0x61412781750ae9 0x207413187cc8193 0x11341aa82ea8243)) (q (w 0x5a610f86d682ab 0x20420b9c21f0db5 0x6c0ae4175802e 0x11341cb4017802e) (w 0x5fe0de83fc82f7 0x18ca0c0c281053d 0x156a0f9c0290802 0x84e08981d10216)))) (q (q (q (w 0x886280822f0a5d 0x34a0b9c4e702e5 0x6fc0bf424f843e 0x67c027815882ff) (w 0x8c13683fd02fe 0x67e120862a82ff 0x8c09a817f02ad 0x80411984c2826b)) (q (w 0xbe017805882ff 0xe0c018802d02b1 0x14a4115402d805e 0xbe10282030272) (w 0x138c206848f0b81 0x139c141853480b3 0x8ae09c842c837f 0x1f7a119c4490835))) (q (q (w 0x640ac4297814a 0x7e0ec8251003e 0x187431480590c3d 0xb36240812a80b3) (w 0x1b24119c40d0465 0x9f216dc61d0c3e 0xa40c1427d8052 0xbde01486ca8307)) (q (w 0x1532186c0290815 0xa43ac43338052 0x96e014825a8707 0x1d9212bc02904ad) (w 0xa412943978052 0x1006014875284a7 0x1f12205c0290f35 0xa4005442d8052))))))) (q (q (q (q (q (q (w 0x64e01481928017 0x42007c029001d 0xa43de40118052 0x115e014873a886b) (w 0x128222dc0291049 0xa441d44658052 0x11a6014848288cf 0x2152135c02904d5)) (q (w 0xa413f446b8052 0x1206014874c84ff 0x1372241c0291035 0xa421c44a18052) (w 0xa601481708873 0x2a20b8c1d702fd 0x55a054c02300ea 0x185a0bfc1090376))) (q (q (w 0x14f412641d78016 0x2c00885ae849b 0x4400785e4895f 0x3c0eb44c38016) (w 0x9ac38441d78022 0x2c008859a89b3 0x136613084d889bb 0x3ea279c29510f5)) (q (w 0x1b6059806d0472 0x8e628b84bb03d1 0x14da0dcc2950371 0x24c2ff4295890a) (w 0xa2c0c145298112 0x1164177428b851e 0x440078012851f 0x3c26e453f8016)))) (q (q (q (w 0x12be00784ae89bb 0x185a0a0c1a50281 0x71c17b407780ee 0xa822a6c123054a) (w 0x634126454f88ce 0x2cc32d424d8352 0x1d540ee455b815a 0xf8432f41dd8306)) (q (w 0x15d624c84b08ae7 0x185a2c9c3e90a6d 0x1140204595815a 0x1160d3852c8083) (w 0x108e23b82bf0845 0xbbc179833705b9 0x16de24284368b4b 0x170610281a50a91))) (q (q (w 0x3ba2f7c3510969 0x94c15240ef81be 0x16de16485b6854b 0xda22f8c06900e1) (w 0xda62a6826505ee 0xfc61f483f1095d 0x191a109c1110425 0x104a2a6c52508da)) (q (w 0x10d2305c4090226 0xcfc38a44a38946 0x197219fc5030a66 0x18b22a2c20b0a8a) (w 0x10da311c1f1000a 0x11f413e44378922 0x18e623e82f68c57 0xcea259c4910965))))) (q (q (q (q (w 0xb3420f433b80b6 0x18ac25642cd8836 0xaa6235848f0552 0x1282315c0530cb5) (w 0x141423382bf1196 0x19d220ec41d0836 0x1072250c603088e 0x11d43d68833099a)) (q (w 0x187422385f8883b 0xaa622682a88ca7 0x127220ec4510839 0x76c27382830f66) (w 0x107433a449d842a 0x198617b854e8cbb 0x10da331c83308cd 0xd24259443785a6))) (q (q (w 0x123c24887ec8967 0x19ee23e81828cdb 0x221a315c05b0c55 0xd240eb44918922) (w 0x1a1e22188068d07 0x21aa2dbc1310b6d 0xa2c186468f8892 0x147426684e0861b)) (q (w 0x1a7610981e88d33 0x7a234fc0330151 0x9c20f46ad8216 0xb1602d82c501a2) (w 0x108a0b0c1ab02c1 0x113421b442388a2 0x1ad62218898886f 0x124a112c22509b1)))) (q (q (q (w 0x1134248449389d6 0x136622285e88923 0xb6a027c023009d 0x95c0ee42db8a1e) (w 0x95e114836883bb 0x482006c00d00d9 0x8a444b406d8512 0xda6221860a8243)) (q (w 0x19ea006c3070019 0x17a629085250a0e 0x9bc2f1425b84b6 0x15ce1ed85728c17) (w 0xbc233dc4510dbd 0x37c07c42f180a6 0x12cc0d5814c81bf 0x9fa0d5c44d086e))) (q (q (w 0x9643c746c7843e 0x1814220860684b3 0x65427046c98522 0x187a270c40d0d1e) (w 0x19da365c61d0882 0x2cc2ca46cf8de2 0x188e08986228b2b 0x1b5e1da83c109b9)) (q (w 0x195236dc283067d 0x7141504655878a 0x1cba12dc26704b6 0x197a36ec40d0896) (w 0x12ba36fc3b50782 0x197a370c3b50782 0x1ba626785050dd6 0x14fe1da83c10a7d)))))) (q (q (q (q (q (w 0xf541ad84ff0731 0x8fc12282fe8733 0x195431c825a87ab 0x74e0e981ea84b7) (w 0x185a08fc5b7023d 0x23c3b844ff811e 0x16de12a8466811f 0x744089810b0001)) (q (w 0x75a000c1fd004a 0xe02085c3b50782 0x1a7c1bf463986b6 0x77c2a880868d3f) (w 0xd7425540878046 0x2a41ae838083bf 0x4cc39940a9810e 0x2642ff44ab84e6))) (q (q (w 0x69418a4551811a 0x76414b81df005e 0x136c109835d014a 0x1be4393818903a2) (w 0x62605387ea805f 0x192a017c1d1005e 0x1e0c2f9435d847a 0x147433a846d0226)) (q (w 0x2043e9451d90a2 0x7c2375c6230c96 0x41e089864b020e 0x1982377c315103d) (w 0x1484292850708fa 0x20c042828c88fb 0x8fc1ea802f051b 0x8f423e83c50b9e)))) (q (q (q (w 0x12ac0e881890cf2 0x19d423a868e805f 0xbc0f485f30212 0x18c40e882570c06) (w 0xf52017c0230d8e 0x7442f9428d851a 0xb4c17881aa87ab 0x87c14184648cc3)) (q (w 0x139c36d446589ce 0x1b140bb812c8d1f 0x96426884d708ae 0x89c20e81fb03ea) (w 0x227a028c05104c2 0x11d41608451019a 0x7d60428566819b 0x7c60f881d50a8d))) (q (q (w 0xc6c376823d03d2 0x44c20a813b08da 0xd841b641fb89e2 0x7442bb4259876a) (w 0x1b34383853688af 0x137436b84f187d2 0x15de144887908f6 0x1b343d683b50b01)) (q (w 0x1602362c47b0a06 0x6e404083e9019a 0x1b1411e842d0e4e 0xa2443c847b03f6) (w 0x74409c82050146 0x130c1da84f0819b 0x11ec12b8577019a 0x12c2066c28910f2))))) (q (q (q (q (w 0x44c20a41b98692 0x13cc27383f083f7 0xfc6144842d0052 0x1b341da8465095d) (w 0xa2443c847b07e2 0xfc615480cd819a 0x119611480610e45 0x3ec07a83a301cd)) (q (w 0xdbc04682b100d6 0x138207dc36d10e6 0x3d21d1c4750892 0xf1423e407d80fa) (w 0x132426b820a89c3 0x1ae40b183808417 0x9e4331868c82c7 0x814137837d0542))) (q (q (w 0x18fc0e881390bc6 0xdf630886950d8e 0x8461ac84bd0421 0x75c0c183e909e5) (w 0x21e4130826504aa 0xf241fc44f18512 0x12142c285370626 0x104402b8431003e)) (q (w 0x9409c8415022a 0x7e204844103fa 0x15dc00f849d0b5d 0x4400580fd044a) (w 0x28400784c303ae 0xeac1da853f08da 0x1b34376830f0d8a 0x11ec154887909e2)))) (q (q (q (w 0x14200fc2890f4a 0x2861fa86290e06 0x2820c9c2270325 0x9f401440a1803e) (w 0x134136402984ca 0x61c13883fd0382 0x5640ec81890956 0x10f422183690e66)) (q (w 0x7f401281d10272 0x7ec33b41d98226 0x186c33e86030cea 0x1bac267851c83f7) (w 0x9f615c8646844b 0x1494267846d06e6 0x204112823d0a42 0x87c31842258c46))) (q (q (w 0x19d433c867703b2 0xa32189c61b0c06 0x74425586f90312 0x6e624c81b887f3) (w 0x19dc1a4844d0cc1 0x19e410f863103b2 0x1cfc31841d98c06 0x9fe089823d04fe)) (q (w 0x99423a84510d31 0xf040dc855e8823 0x10b42338411076a 0x103c32e847504aa) (w 0x10842fb83728373 0x10b423385748823 0x89c35e441584aa 0x9ac1da855f067e)))))))) (q (q (q (q (q (q (q (w 0x9ae23d82610daa 0x1aba028c09b00a1 0x98432e433f8136 0x10b42f44421881e) (w 0x99e13384e088f7 0x157a24cc28910f1 0x25a24ec3b50782 0x7c42f940978272)) (q (w 0xc6c23686ed047a 0x44c09d86b50826 0x9ac30d44138812 0x44c22e809684d7) (w 0x21c06480168987 0xfe411081df0193 0x62401183d10956 0x1b1c31f43f983a2))) (q (q (w 0x13c62bb861089c3 0xdbc068836310c1 0x58c04080a309e7 0x7dc23e823d0e4e) (w 0x73402f85f082c7 0xd2407e85b10a3b 0x14961d586d707f6 0xf4413385c302c6)) (q (w 0x14fc36385fa8a7f 0x14fe0c984f10bf2 0xfec2a383ab0a99 0x99c2ed454d82ca) (w 0x77c2a680ed07e2 0x3b611e84db088e 0xf043f6800d0355 0x1a54133847d076a)))) (q (q (q (w 0x8f407683c907e2 0x74404b85f30312 0x111c089845d03fa 0x15342a3835c801b) (w 0x8440a1802d00ea 0xfec1d586230102 0x25e089844702ca 0x28400683f109c1)) (q (w 0x79c050400d8a7e 0x136c1fc85f281db 0x111c1a3850f03a2 0x13ca0a1c11307a2) (w 0x1b8423d416583ee 0x17c038806900ce 0x3f440a85b506ae 0x25c13386c70b8e))) (q (q (w 0xac2033c14307a2 0x5941ba80b3015a 0x1ac03e409783ee 0x234065861701f6) (w 0x71414282a3012e 0x7dc12d847b02fa 0xfec1d5806b8326 0x14742d9407d87a2)) (q (w 0x17140eb834301fa 0xf141da83c107ee 0x1f40c9806b0756 0x3429f806707a2) (w 0x1a341f8801e801b 0xfec1d58162803f 0x1602033c1f307a2 0xed41e0807100d2))))) (q (q (q (q (w 0x58c0e6835700be 0x99c2e880fd0b76 0x7c03381f307a2 0x7c0c9861c803f) (w 0x104c33b400d801a 0x19d430182a904d6 0xa042a2401f8942 0x105428f84c509a2)) (q (w 0x130c23683130c62 0x127433b81fb0692 0x13bc0f38225005e 0x1a0433a84a10c06) (w 0x186a017c00d003e 0x36006802f00a2 0x12ca017c4850b25 0x9fc2054067889a))) (q (q (w 0x186c112849d03b2 0x19d4250860300a2 0x341c9801f0d02 0x9841608410801b) (w 0x1bf426684cf04ca 0x149400fc47510a2 0x19542e184f107a2 0x1461c9800d08ea)) (q (w 0xf2428185310199 0x12d4224837c80d3 0x1a43f684150cc6 0x7c1e083b508ea) (w 0xfec1ff83430142 0x1a61c9801f0756 0x11d437683a30199 0xa84305869480d7)))) (q (q (q (w 0x12c427084150cda 0x3f42df8819069a 0x11d403585db0fda 0x7c1e083b5078a) (w 0x1a61c980a100d2 0x1a6034839301d9 0x6240ef82710d39 0x1064109406b83a2)) (q (w 0x77c03581e90312 0x12ba035c34703a2 0x10b420a81b7043e 0x8f403583c1076a) (w 0x12c2035c88b07a2 0x13dc29584850cc6 0x11d403580718f5a 0x75a035c39307a2))) (q (q (w 0x11d40388261082a 0xd0c03583c1076a 0xe4c00f83ab07ee 0x34028806907a2) (w 0x3421081b8803f 0x77c043400d803e 0x14609c8568803f 0x26c10c80b50665)) (q (w 0x1ae11385dc80d3 0x44c2f981f10c95 0x7dc08b836c80e3 0x14ac0d4848a80fb) (w 0x26e04a8374812f 0x28622982c10c85 0xdc2052c0a50611 0xc00640cb85c6)))))) (q (q (q (q (q (w 0x361b082688007 0x336179803d05d5 0x2a001c2570005 0x21a076c34906a2) (w 0xa342f9408780ea 0x9c429740fb8ada 0x1d440c141178a02 0x142428584930866)) (q (w 0x123c23585ed099a 0x44c22e41438506 0xd7c1c441638d0a 0xd4424f818e82fb) (w 0x4da0c7c17705fa 0x13b415641378266 0x361db800c8327 0xbda0d5c05f0b65))) (q (q (w 0x95407141b784ca 0x91c35640e38a0e 0x73626b882c8373 0x10ba00fc01f0151) (w 0x6440c18755046a 0xa0c0a482a3053e 0x5260f084668153 0x6461f583e503ad)) (q (w 0x55a0ecc0030c31 0x43e0878687030e 0xe3a0f8c5030f59 0xee41a741f385ce) (w 0x8461e1809a83f7 0x84e214875d084d 0x100a112c3bd06e9 0x2641b842358766)))) (q (q (q (w 0x95e39a85f284ab 0x96e1e183b70015 0x8e2132c2b9092d 0xd8c04842398492) (w 0x9a62b2848c8123 0x80a080c0270201 0x87c10d426b8b82 0x95616182548437)) (q (w 0x15b213fc2b90d69 0x25411242a98102 0xab623f85ee844b 0xe3a173c0530c2d) (w 0xb4400543098162 0xc840eb43138906 0xdba199c39b0672 0xd361d583b10aaa))) (q (q (w 0xd3e1a583b303ad 0x7ec35b84050806 0x24e04980d086bb 0x2ec1b7c0b10c2d) (w 0xa760a4829c86fb 0x1892143c2870549 0x8b431242a5914e 0x8b427a8624845b)) (q (w 0x102c0e28252845b 0x21143d4837e8713 0xe8e1a8885686ff 0xef60e2842d0cc5) (w 0xbaa1e2c4770465 0xfc63fd82d70666 0x17402a80770715 0x15617582ef0666))))) (q (q (q (q (w 0xdc02ec0990615 0xb64467835103ae 0xb04149823700aa 0x187c22285f90142) (w 0x10fc160823707e2 0x1de030882e80ab 0x75a050c1f706f9 0xd4419c823787ce)) (q (w 0x1b2c32987fb00ee 0x9c1b9405580aa 0x11e42fa812b0756 0x8cc20f862708da) (w 0x1034212840f05b6 0x64435f40278892 0x646174837480ef 0x42a16dc4ed10b9))) (q (q (w 0xc841a742e98692 0x16cc07e83fe869f 0xeac1abc34306ae 0x18641a7861b0726) (w 0x1a0c1db85c500aa 0x2dc03d43738642 0xcdc0be43f189d2 0x75a0bec4e90666)) (q (w 0xc84199817d07e2 0xfc61cf853082fb 0x138c1f8806d078d 0x18641fb83d10c52) (w 0xccc1d5834302fa 0xba41aa861b0642 0xe4c3fd861882fb 0xccc1aa861b02fa)))) (q (q (q (w 0xfc6190868282fb 0xb7c1b8808d00b9 0x1761f8835f05b2 0x1741c5825506f9) (w 0xccc1c9861906be 0xd3e1a7861a80bb 0x11942fc405d80ba 0x187413c81310272)) (q (w 0x131c2fa846d0836 0x184c03b807b0c52 0xb941ce80b705b6 0xc84164831305be) (w 0xeac0be861f0666 0xccc2b782e90c4e 0x28c028870080ef 0xa8c0df80f90c26))) (q (q (w 0x1214252839f0742 0xa24460853703ae 0x5f430f83210666 0x17541a7405186e6) (w 0x1dc30c80510c52 0x1461d5834300ba 0x8b202ec4790465 0xaf411b405180a2)) (q (w 0x2841c5833906da 0x75a03bc35f00a2 0x2182050c3e707da 0x22e40ec417d80b6) (w 0xe2a119c8ab0c4a 0x185a11bc0b70142 0x7640fb870f011a 0xb4408588ab0c4a))))))) (q (q (q (q (q (q (w 0x22ac31281d905b2 0xe2c3f9836e85bf 0x18940ec82df07ce 0x7641b288731156) (w 0x75c08588ab0c4a 0x8dc0ec410b8466 0xbf416f88ab0c4a 0x25c297410b8216)) (q (w 0x144c1268844812f 0x13e435586c3045e 0x8ce272845a83b3 0x13b40f180c3041d) (w 0xbb415e80a0841f 0x14c05d80770716 0x2643dc407785b2 0x93602d837c8143))) (q (q (w 0x10ac164882d046d 0x23409c861d0812 0x17e430b861f006e 0x1dc030805b0dce) (w 0x184c02a824d06be 0x78c10f85ca846f 0x16c3738617046e 0x8de1af807700c2)) (q (w 0x185c04682e30f01 0x137c050838f007a 0x9341af82370c4a 0x2641618780807b) (w 0x1dc30b40a186fa 0xf40688099011a 0x1554068403d8142 0x286277822c80ef)))) (q (q (q (w 0x75a116c09d09fd 0x4fc29642378772 0x6a41108274849b 0x15f427c852f108a) (w 0xedc07742df8b1a 0x8de1d9823681df 0x35a172c0bb0b91 0x6415d42e9816e)) (q (w 0xaee1e085228033 0xc1604680990609 0xcce1d983b909b9 0x55407b86d907e5) (w 0xc2c158806f01ce 0x254182805f0566 0x34c06b8021011a 0x5e40bb8353110a))) (q (q (w 0xb0402e406f861a 0x80c0a0820480bb 0x1aac0d4884481a7 0x3de1dd849c81cf) (w 0x60204fc09f0459 0x9ec0714141843e 0x55622883a281c7 0x50a0bbc3670611)) (q (w 0x2e410d414389ce 0x60622f86ee82f3 0xb7a087c443021d 0xafc1e2421b868e) (w 0x9ee2358808845b 0x55c0c381850a29 0x62c39f410d821a 0x16ba0c2c2470a2a))))) (q (q (q (q (w 0x61e15982b50326 0x6020c5c80302ad 0xfdc0b381a9065e 0xb1a0c9c6ab108a) (w 0x2ec2ff42c78896 0x8bc10142df8162 0xcc401f422f8462 0xcbc1968844807f)) (q (w 0xc16001860e8463 0x24a11ac3db0469 0x4e4359409380b6 0x8a41514309888a) (w 0xfa429a432d8396 0x113416e43318a12 0x1cfc14686f88673 0xd3e07682ec868f))) (q (q (w 0x1c321b2c4411015 0x35c0b4806f02c2 0xf8a037c0b5043e 0x1bc309416186aa) (w 0xbcc19c82ec80df 0xb0c02d81f700a2 0xce601e80b30b2a 0x114416482790c39)) (q (w 0x10c213cc2f305da 0xaf430e800f005e 0xbe09c82790582 0xbc30f844d04f5) (w 0x185c1ab82890932 0x3441d88099011a 0x4842fc839300ee 0xf430c81610c36)))) (q (q (q (w 0x126419c810b0c4e 0x1460288190805f 0x187c09880cb02f5 0x32e02484d902b6) (w 0x10c4414811504d1 0x45609c81590276 0x45430f844d1011 0x186430a81bb037a)) (q (w 0x1bc0658527007a 0xdc30e865300a2 0x185c0398363011a 0x16c02981ab0bf2) (w 0x146152804900c2 0x1452039c09501b1 0x762065c471042e 0xe641fd86c301d6))) (q (q (w 0x3ae1e88393075a 0x1862073c3d101cd 0x4861c98115807a 0x5ee17e84950801) (w 0x171403b809305cd 0x144a03bc5c5017e 0x2fe1d783f7062e 0x646141819b05b5)) (q (w 0x189c1d880b500ed 0x1d6c3f740778216 0x116c0df81c909ee 0xf241e8862909ce) (w 0x66e03b810b0c4e 0x2fc28b80eb0435 0x1854310823109f2 0xfdc085862703fa)))))) (q (q (q (q (q (w 0x6ae05086250242 0x66c0d5806f0c51 0x1be08a81fd00ee 0x1be037835d0c35) (w 0x184c3128051005d 0xbe314806f0142 0x12dc3688139021d 0xd641a685d480a3)) (q (w 0x18840288043065e 0x1aac17080e70c2a 0xf430c83d1017e 0x48427c806f0c26) (w 0x187a028c0a10c4a 0x10c2438359004e 0x13e405086250242 0x94203bc03d0c32))) (q (q (w 0xbec09c8057021a 0x185403b84b70da2 0x1aac0ef82e101ce 0xb0427c83d1017e) (w 0x186407580510c3a 0x1bc3098121007a 0x17e431080a10c4a 0x14ea017c61b005e)) (q (w 0x75c0d7850907d2 0x18a402c849b029a 0x1034223843f00de 0x1b740958009045a) (w 0x17e4222861f00ba 0x42c313802f0ca6 0xdfa01ec0a10c4a 0x9c1e884c906b2)))) (q (q (q (w 0xb042068619007a 0x111432980550c3e 0x42c313802f087e 0x189430d81210bf2) (w 0x4042ca40278142 0x8a403080d702de 0x9c22c81cb004e 0x8da017c6f7004f)) (q (w 0x9e01780270f3a 0x147a017c1330315 0x89c234403d882a 0x5fc0aa4051804e) (w 0x5243d040558846 0x100a02bc21f0546 0xe5c013405987b2 0x1be130802680bb))) (q (q (w 0x1dda03bc3190ebd 0x8643e140a1876e 0xe241c1410183b6 0x43602988628217) (w 0x41204ec09d0721 0xa6417b828508f2 0x3fc1a28472820b 0xc5429e859f0ab2)) (q (w 0x1aac05f84b681ff 0x1c2a08ac4f9030a 0x38628483e501c2 0xeac288827d06e9) (w 0x13941f2807a8243 0x4ce16a82ea80f7 0x60c14487550475 0x3e41a080f48293))))) (q (q (q (q (w 0x53610a802681eb 0x15120aac1d50605 0xd543cf417f853a 0x66e0e482ac8317) (w 0xee01d80390411 0x6ae057808d049d 0x1eaa054c0a90285 0x50e0e2846704a6)) (q (w 0x90c07580bf0325 0x13e41c986c30496 0xc33241938762 0x7160018666837b) (w 0x7562a0857904e9 0x75e1e880e70d56 0x48206fc3e901bd 0x44c0d6862d0102))) (q (q (w 0x41c1d582568243 0x134c248825a835b 0x18e204ec09d1102 0x62407d42098796) (w 0x7440fe8025005e 0x25437a40258226 0x7f605b87f681f7 0xad210ac10903d1)) (q (w 0xac210bc00f0016 0xdb443983a900f2 0x86616185a480f3 0x1372116c6d70a41) (w 0x8de11a81fb0f3a 0x1cda020c04105b9 0x13941f586b1067a 0xa6014822c8477)))) (q (q (q (w 0x1e02116c3ef0c21 0xd7c27288ad0e8e 0x22b4058885e8497 0x92c272835f071a) (w 0x1642058c611045a 0x1964136811b08de 0x12e427d8083010a 0x195c28b87270a36)) (q (w 0x1aa208dc1d10492 0x92408d85170972 0x209a116c3930762 0x42409286050d92) (w 0x9c1cb81f90292 0xdc445e82b9045a 0x181c26484cb064a 0x17f4298887b0a6a))) (q (q (w 0x183c07483f50c12 0x204455860d0aee 0x49426788cc824b 0xa2407483f50102) (w 0x21fc02840e98aee 0x3a62bb860f01d2 0x46c28b832b0ef9 0xf241fb80510492)) (q (w 0x2c4300839301d2 0x17f42bb860f0762 0x1844455860d0c12 0x170c272806c8163) (w 0x1b630880b107de 0x126426e82bd0135 0x145c074c3ab001a 0xb2c069411b845e)))))))))) (q (q (w 0x15e42bd856b0ac6 0x12e405f811b04ee 0x1ae41c08035034a 0x17f410487210556) (w 0x1b430083930c12 0x2c42e187a50c1e 0xd6455860d0c22 0x13742cd80db01e9)) (w 0x34437a809300a6 0x28c06f80f5812a 0x237 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,17614035657403322253988199937570127876),(1,16979533911),(2,139102985756733),(3,1805979735667294212),(5,119860593524869),(6,17114554525),(7,119860593524871),(8,119860593524883),(9,702641815212294172),(11,468400752277233669),(12,178125984538633),(14,3837377684772437008389),(15,28413003779729320640036868),(16,12349259909),(17,67),(18,262474724126444744934194225181),(19,1474612),(20,77078356178969067519279144),(22,31435318328795581733175303),(23,3837170492802037260324),(26,415985937942297356488042414102),(27,1876115),(29,855785096552194183),(30,1139548160517603535),(31,69827377619015),(32,8486502190685240221850),(33,4686035993059998187599),(34,572024227046481959),(35,1108003719927357575),(39,81073589989720068),(40,2089012),(42,1031437021589348390),(43,1108011964922519720),(44,140202833838299),(46,12685000756),(51,15503843504),(52,16510279861),(53,1540277),(54,7932856625708247998504),(55,16980090932),(56,31435797894589808457883654),(57,12349317256),(59,68727664648261),(60,75566055071195379098886278),(61,140202431144086),(62,8560320695475333660840),(63,135254628819094),(67,126113435359428612),(69,14429905044),(71,120958896808083),(72,13154820243),(73,10537320581),(75,13503588686185123004494),(77,14765555869),(78,135255433650309),(79,86321663098932),(80,120409140994196),(82,14647106643980540108804),(84,140203236196535),(88,6198673515649463287837),(95,4612235510914550005837),(98,135254360342663),(100,168797668373251273008837990743641180749830),(101,4686036001857030864941),(102,127557309071495),(105,88859811125191751070040070),(111,1148538314254688406),(112,77077138554231571340304516),(113,139100771729555),(115,572025878663061551),(116,1148510274493063208),(117,314474553374939047716721451060),(118,14631444613),(119,120407060545676),(122,8043636192436078952488),(123,139103053660256),(125,1679517),(127,18112881625604793142214793353322831900),(128,12282405028),(129,15503909011),(130,9371990951017208864953),(131,8117035822322813411369),(133,1507485),(134,1507463),(135,463926289976598566),(138,172884213733446485517684422509100114829365),(139,69825297080375),(141,9408695253890584870935),(143,4706090994732200541057700115832854),(144,37782916828106973650526249),(145,12752224425),(148,15503909047),(153,1044949476652384391),(154,17614380569782094230370428678681182212),(155,2150098843603716459575852614696964),(157,4464575992130506661895),(158,17114521807),(159,468430992672546863),(160,1540279),(161,120958158610580),(166,12416639028),(167,38085258972469627871150124),(170,549493036447866899),(175,2576128491667288936085707345477676),(176,2089185),(177,1026879545892315177),(178,14765179028),(179,314470321470415540720478142508),(180,140200014823574),(184,441397847418920998),(185,140200014921878),(186,468396903785209861),(187,135254360244371),(188,14429905031),(189,9408974512256620036303),(190,14161166473),(191,74357424264360896281108648),(192,4095636594410358423596),(193,12483674284),(194,572025875844210733),(195,968354193227153462),(196,391843407506776071),(197,1843415),(199,9371990951015598104741),(200,140202632470711),(201,21104030033899525561524481184890257437),(204,1067474069576982676),(205,15570935981),(207,68723436593188),(209,69827176046639),(213,1499283),(214,4612154448317998604329),(216,4612122915974922108945),(218,8191282194922742087814),(219,16980107453),(220,562979093835259945),(222,1139533865389334624),(223,140204511576247),(224,3910970979345934680080),(226,1139536064412590180),(230,13758783636),(233,32989308690452),(234,3910993502292410744876),(235,314474552821496187609015566380),(236,38388006936216147407044636),(238,1148517422460141725),(239,423386749323370515),(247,1843357),(248,140204712960188),(249,9076847541189870796937),(250,454892702778236933),(251,1802373),(253,1843405),(254,14430101702),(260,436899197540294678),(261,950363987329343654),(263,968375087236694163),(264,13758922909),(265,98531513050719486512644174),(266,90713736257586),(267,981900731069595794),(268,8560325195772399239301),(269,2576175533086661015109635825705014),(272,69825297096763),(273,140203303493808),(274,15101100189),(277,4058752127206894788649),(280,69827377635407),(281,140202632470700),(282,1843419),(283,15100870696),(284,563000534513254429),(285,1148557007630516431),(294,38387896273771601955930159),(295,12282151060),(296,1842008532686258180),(298,1720453),(299,4612140932571314167849),(300,16980336836),(301,121509860581509),(306,887265758219149348),(307,2072733),(309,38085074302354262623354902),(310,1787965337157812228),(319,887265758219247657),(323,140200082014365),(325,12819292332),(326,262463237855265752723526688774),(327,108864805871752),(328,1035953266741813289),(329,15369691284),(330,140202632265839),(331,47832917008403),(339,80273342496835),(340,671091873372586025),(341,3468384250457051414550),(343,544996034964398118),(344,108311694327940),(345,109411205955716),(346,116008275722372),(347,124804368744580),(349,1139548160517578940),(354,1044961022799167621),(355,1040457423171911813),(358,626467786025566774630070681732),(359,1468220762757849094),(366,1035945575865442438),(367,1008924524165496928),(368,572025879535558743),(370,14429618311),(372,14429913224),(376,127557309087879),(378,184724061036560),(379,1564844),(380,468429892825489444),(383,1819512527466643500),(386,756672915240050728),(388,4464575975085928947734),(389,120406322233476),(390,1040432681274671254),(391,17114300561),(393,119861197504711),(394,1842030525603495980),(398,170161456337575601869779096912309474443270),(399,127557107761288),(406,1556649),(408,140204243116222),(409,1013431426019033128),(413,101165607075973),(415,12617949362),(419,262463237633904823839481896966),(423,981893583572369541),(425,12349530247),(434,544994935452770372),(436,486445391383273513),(437,14429618312),(453,122060220711062),(466,1482885),(467,1044962120297414791),(478,16980418737),(479,15369732277),(490,454896551404675113),(510,1783483730447679532),(517,1540280),(523,17114652877),(526,16980418748),(529,15369609380),(534,16980091054),(536,495452590638030889),(538,140204243271857),(539,15503843494),(540,77078319204407881946759340),(541,1108003719121903763),(542,3800484172986658979881),(555,463901001746030614),(560,101165137297417),(561,140203236507838),(562,1384614),(565,17114652849),(569,1639370194458083372),(576,12349530269),(579,572024229798355023),(588,2089167),(593,140204243230897),(596,8523251547150365376678),(597,571987392802971689),(603,2576128490155799620174094440783916),(620,4464575966839121977352),(621,454893802491289620),(622,981897982156013608),(646,3911173669917072728105),(650,69827377856572),(652,4612235513113438691357),(660,1008892638194090080),(668,17114259637),(672,1769972931565568044),(673,262470492037476332793191841836),(676,4649056922774018572332),(677,7748447747163028619411),(679,12752224442),(680,123155302629472),(681,463926290647785513),(685,136349576364152),(686,127556637491333),(687,1008926177124515936),(688,3252519),(691,454892702778163205),(693,14499618272979467206722),(694,454892702778335252),(696,3984965149810598518789),(697,1117016417612955768),(699,140204712460328),(703,140204712902839),(705,3318085),(707,118209849499795),(709,3318087),(710,14942340130748496445506),(711,123155436830816),(716,80273342496875),(717,756685010740740136),(718,269902968788186869195566759980),(720,1026900988382969956),(722,8560325195776425787526),(723,1134987379439861884),(725,1143994578694602878),(726,963850593599782998),(727,819735405523927094),(731,16980091057),(734,572025878663061566),(746,4685909894469522219088),(751,12349145221),(752,103366442524850),(753,463904850171043881),(754,1035908187637710950),(755,12349259923),(757,12349235336),(762,69827377856604),(767,1008886589873487968),(789,136349240860792),(804,927845989125062799),(806,140202431144134),(807,15369633928),(808,563017029805056045),(813,1116972980930379896),(815,1117012568181407864),(829,139103590695108),(835,486445391383175204),(839,140204712779959),(847,232759326963785807206142877700),(851,8265105215405815439414),(853,69827377741886),(858,463926291520200745),(860,423386749323337750),(861,34088551882774),(864,2089175),(865,69827377725500),(868,1035953269896061033),(870,140204712886460),(871,8486529217774857560160),(873,12416122920),(875,1139532215585407016),(879,1139547059999326328),(881,1062975421309026473),(882,12415582248),(883,127008023134358),(884,1139548711078707320),(890,13758603412),(891,1843420),(892,30240126828564),(896,12415565864),(902,17114267824),(903,14765711508),(909,69825498669118),(911,855766402572902542),(912,4464548966684451979286),(914,572025878662783005),(915,32989040254996),(916,10067542161),(917,12349259921),(920,127557107744904),(921,34088551882790),(927,32989040255012),(930,3837377660034230853670),(931,92368977051688),(950,30240126844950),(953,9371909852130196578344),(956,135254830145686),(963,130857454641328),(968,1044935728998449284),(971,101167217918085),(972,12752191663),(978,17114833053),(983,14094467253),(995,15369732306),(996,101167352037526),(997,69827377872958),(999,824251100920053800),(1002,846777897163571333),(1005,968371786755506323),(1008,1107986675685277846),(1009,3837386691973973729321),(1010,463926291654434857),(1012,1117015317564457080),(1015,17114300592),(1017,14899929223),(1020,68725651243067),(1021,15503966423),(1028,1148545463832150192),(1035,572024229395554366),(1041,981902380337037398),(1044,463926292258414633),(1046,14094540948),(1047,127008023117960),(1048,136354073288824),(1051,122408425186410819356295234),(1055,127557309087877),(1058,69827377872990),(1059,1148553160413692102),(1060,756685010942066728),(1062,92369111253032),(1078,135254360244374),(1079,1843422),(1087,562980193548083220),(1088,14765236357),(1090,15503909014),(1094,549493036112338997),(1103,15369650324),(1107,2089209),(1109,249),(1115,14430101639),(1116,16980304077),(1120,140201759989950),(1130,1044962121103302792)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570404,get4 s2570404 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570404 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x46c35c80350405 0xa24455860d0726 0x170c308806d0c02 0x73c19f40358162) (w 0x1aec013825f0406 0x126426e41258b86 0x9dc2bc856b0622 0x12ec27e8205034a)) (q (w 0xf3c1e5800d024a 0x18243d2860f006a 0x184403686010bfa 0x1fba01ac0b10b86) (w 0x74401381dd0392 0x15240ce81a5040a 0x145c289823d031a 0x1824092803501d2))) (q (q (w 0x170c30887a50c1e 0x1844144811b0162 0xa201ac0b10b86 0xa6273868f0a06) (w 0xec42e186e50215 0xa62fd80290c1e 0x5cc02387470399 0xd7c27380bd02d2)) (q (w 0xf941f584dc808f 0x11e2fd80470322 0x8f412487d5004d 0x13dc0b985170f9e) (w 0x15fc30781bf09a2 0x21434f838080db 0x73c28b81eb0972 0x183c01381730492)))) (q (q (q (w 0xf242bb8539016a 0xa42fd86e500da 0x183402386010726 0x78c42440299156) (w 0x2d40b980cf0676 0x170c2fd86e5012a 0xa630880350052 0x101420383df0665)) (q (w 0xccc02c84dc806b 0x180c0fd80350696 0x7f2014c6110052 0xd6c446403585a2) (w 0x150c0eb840901d6 0x17d405f84710302 0x88407382e109f2 0x3fa023c3930d86))) (q (q (w 0x39c11080470e4a 0x17d40c685d507f6 0x762023c3930d86 0x3d2023c0470326) (w 0xec40fb85c3109a 0x1aac13780470756 0xd43008773060a 0x180c29386090bfa)) (q (w 0xa4455860d046e 0xa7a023c329060e 0x166a02cc2a30b6e 0x1c041d2810d0b0e) (w 0x8842a1406d804e 0x18043b980e7017e 0x63429386090bfa 0xa427c85130a2e))))) (q (q (q (q (w 0x1aac25b821a8163 0x28441684dc819f 0x90c12085c3013e 0x1b24204821302ce) (w 0xf243fd87f30c0e 0x15ac2078589019e 0x183430485fd0b3a 0x8f402380291156)) (q (w 0x27e1af8377031a 0x18143f987470525 0x27c05f846f0792 0x180c28985170162) (w 0x27e01484f9046e 0xbd407e82110b85 0x6a415e85410b2e 0x21141fd83f70442))) (q (q (w 0xe541e6871b09ba 0x145c0c680470c12 0x13e411b86030a26 0xf4c1fb40b18052) (w 0x180c058809f0462 0x59204fc029046e 0x2c60fb8095109a 0x284077826300c9)) (q (w 0x2c42e140658602 0xeac11b86030762 0x1fcc03c409f813e 0x1c3c26e850507ce) (w 0x1b5c300835f1172 0x170a03cc60f060a 0x1b401480b10e4a 0x1e404f83930c02)))) (q (q (q (w 0x180c455860d008e 0x1c9401440b1846e 0x27c1c9860100da 0x22ac306804700f2) (w 0x1372014c2370c06 0xa42e180fb076e 0xe2a014c0470162 0xb0403e40478182)) (q (w 0x1e6001869a80db 0x9a03ec227004d 0x974013406b80d6 0x2c60ed8026813f) (w 0x4ba05fc1e70255 0x1ebc01340c183ce 0x3a63cb8026819f 0x9a075c3bf004d))) (q (q (w 0x79c16640ef8a96 0x3fe2f0802681eb 0x9a048c091004d 0x404013406980d2) (w 0x1b60f3806c804f 0x2aa080c40d058d 0x1f8a003c0070aae 0x47c1c240ab859e)) (q (w 0x12fc3f1410b8556 0x3f40d8411b8402 0x46e09c811a81fb 0x46c13782950455) (w 0x11dc228841a8237 0x6dc205411f857e 0x22ac337405980b2 0x25443f85cc824b)))))) (q (q (q (q (q (w 0xf54333412b8102 0x208c11e87870892 0x11ac24783e90fde 0x4be24c828908c6) (w 0x46c1f480551045 0x5d403a80070066 0x1264320823d0e4e 0x154c33381390eda)) (q (w 0x1440978669088a 0xa241968601024a 0x21fc06f85cc8067 0x1c21180751046) (w 0x55c026804b0212 0x16e40dd867109b2 0xcc18787ef03e2 0x1db42a980a30cce))) (q (q (w 0x4bc3348139088a 0x180409284990c82 0x1e0288289065a 0x139c10f80a900ad) (w 0xa2419680070c5e 0x87c091817e800f 0x13604a889e8067 0x1462e382490c79)) (q (w 0x15601b817d0c9d 0x85a02bc45100d9 0x154036c3210692 0x15e02b803706c2) (w 0xbbc1918337042d 0x134c16084550dc6 0x15401b817d06c2 0x1b4075405780ae)))) (q (q (q (w 0xdc1b0805500ae 0x15e22583a680ab 0xbcc17580530565 0xe6c02b804080db) (w 0xd24190800f0742 0x1f1c01b825500da 0x14c17782d900aa 0x3d2020c2c108a2)) (q (w 0xadc17783c700c2 0xd5402082b30616 0x954228806d0642 0x154067804d0f8e) (w 0x4ca01bc2c1006e 0x332020c00f0692 0x1aea020c04106a2 0xa2018c7330062))) (q (q (w 0x114399404d8452 0x640ae404584e6 0x1e00386728033 0x1a2202ac16f0051) (w 0xbdc3cc4057806e 0x1ac04f807d00ba 0x1ae01b863280bb 0x1d612483b10a35)) (q (w 0x19fa03ec16b0051 0xacc147409f90fe 0x23042af40a98562 0x142423587871012) (w 0x123c27182890a66 0xdc33a40cd889a 0x119401483d501bf 0x6cc037823d0c62))))) (q (q (q (q (w 0x20a4055406f885a 0xf9c2af40ab8812 0x1ba429040eb87da 0xcd40c040f58dbe) (w 0xc400d80868213 0x21e00185cc8037 0x1de237807706c9 0x2a208dc0030c5d)) (q (w 0x74415440a980c2 0xc2d6818706e2 0xa42d082b1056a 0x22ac32d85a70152) (w 0xac415b867b00ba 0x116401440a98b4e 0x38e0f280e28247 0x2075c3dd01d5))) (q (q (w 0x4840d640018222 0x4860e380288223 0xa208ec11d0051 0x72c01441258386) (w 0x4ce2278028825f 0xa20a4c21d0051 0x51c014406180c2 0x5160a28028828f)) (q (w 0x542014c16d0051 0x54c096415182a6 0x2fe0a980be825b 0x54e20d841f032e) (w 0xbba0abc12f0051 0xac40aec12300c2 0x122412641658566 0x5ae271884682cf)))) (q (q (q (w 0xca0b6c0370b41 0x8f42d784e70506 0x57422081ad0aa6 0x179401b85a1019e) (w 0x2a415b82b102d6 0xa1a019c2b3056a 0xac404d40cf809a 0xa6c0dd801882bb)) (q (w 0xbfc38d858304de 0x44c35a81670a86 0x1664153840900ee 0x2a427c8445090e) (w 0x8f4120821f02da 0x5741d585170ca2 0x16ac27c87250026 0x1b9a00cc0a90066))) (q (q (w 0x16842a985e5016e 0x61c1af8165006e 0x111c0b640778b5a 0x59e0d680a882bb) (w 0x4c37b83ab0471 0x44c15880a9044a 0x5b60b280370b42 0x16842a980190b5d)) (q (w 0x5940b685ff006e 0x16ac1a185d48033 0xeac226803300da 0x17941c982b10136) (w 0x59c12480130032 0x574054816d0bfe 0x59401b85a100ee 0x2c40a680fe8027))))))) (q (q (q (q (q (q (w 0x4e009805c8033 0x4e00988ab0cb5 0x7a403884c10059 0xce0a48156805b) (w 0x1f4254811d0515 0x4940c1406d8292 0x1de004821880e3 0x17ac06b80b90025)) (q (w 0x26c01d80128137 0x5e404480128077 0x2f410f808b0042 0x162c01580aa8113) (w 0x146404882ff0026 0x13e404f827104e6 0x13b434086310d56 0x19fc332867909ca))) (q (q (w 0x10ec01c80128123 0x173c091809110da 0xc841e182ed05d6 0xeac1cd80810abe) (w 0x19941af836d06e2 0xe61e480370cea 0x382048c25b1101 0x4f4048864d076e)) (q (w 0x2a409e855e8153 0x2ae11e80f08153 0x25437a800d0abd 0x1842c780d081c3) (w 0x48c16985a481e3 0x3c400482c3069e 0x3c6183809500c2 0x154c11e81410c61)))) (q (q (q (w 0x120207fc447035a 0x3fc33b411d843e 0xdc33a80f1019a 0x1bd405481bd0cfe) (w 0x53a078c0e1012a 0xde41038171027e 0x1f8c218810f06f6 0x3ba07fc4090272)) (q (w 0x134c00980ad01b6 0x11340b5809d05e2 0x3fc33b82d309c6 0x19d42938679088e) (w 0x2a41948665006e 0x3841a480950dea 0x1c0406c409d81e2 0x4b2054c09500c2))) (q (q (w 0x64058819501d2 0x2743188027029a 0x6607880370152 0x2f433b83090c61) (w 0x1ec16482d70146 0x229c33e40278c9a 0x3da00cc01900f7 0x92433f86cd0476)) (q (w 0xbaa04ec35f047a 0xaf41a8804105ba 0x99417540a98abe 0x41a058c6770cea) (w 0x2a428481bf0736 0x19fc33b82490886 0x5ea054c0370cea 0x18c414180a91182))))) (q (q (q (q (w 0x33401b867507aa 0x642e7867f0492 0x2a6455867d037a 0x7340b987e50c61) (w 0x8cc2a882c9070e 0xd440cd80410162 0x4f4013855f057a 0x19dc455867d0152)) (q (w 0xdc33a8113019a 0x87c0f982e8804f 0xd7c1ea8631017a 0x274272802701be) (w 0x1c32020c0190b9e 0x18c4273821f0946 0xdc124867507aa 0x173c02081bd0cfe))) (q (q (w 0x17403d80270032 0x9e01b86ce8033 0x10605c814502d1 0x64026812f0e19) (w 0xe615e80388033 0x1ee026806101ad 0x21b416c85510115 0xe2045c0bd09da)) (q (w 0x19dc01a80eb1172 0xddc01b88850d9e 0xe2c00488ab0cfa 0x3b2004c0bb05b2) (w 0x4c41f80b700fe 0x40c16b84e9089a 0x16c2ae40398012 0xbac13f8674813b)))) (q (q (q (w 0x1ec0758351023e 0x17fc1c58177098e 0x2402e809d05be 0xdaa04ec0390cee) (w 0x44c0ac80490aa2 0x114409c80a98cea 0x22c318843f0246 0xe433b800900ba)) (q (w 0x1ec0a9805c8163 0x2c404e82e3016e 0x63c05f40bb80b6 0x1fc1898423017f) (w 0x17402d80bb098e 0x1ec058809d0072 0x12b200cc019016e 0x107423a83bd00de))) (q (q (w 0x20429485cf013e 0x2402e801906d6 0x2a404586310162 0x2dc03d84450272) (w 0x18c400480390cee 0x22ac33e805d0116 0x19421b855e8013 0x6ac318850d0cee)) (q (w 0x92409885cf0dea 0x15442ff81ad02b2 0x14c02d84470226 0x19e4024806100be) (w 0x19d40de867f00ba 0x22ac33e8009006e 0x19dc21b825a8033 0x154c09881f70b9e)))))) (q (q (q (q (q (w 0x1343b68013004a 0x36405180ad0166 0xdc33a867901a2 0x27c2e7403980ba) (w 0x6401c8081012a 0x19f400481bd0cca 0x362029c05d1156 0x111c026810d0aa2)) (q (w 0x19f401b867500a6 0xca029c0191156 0x10fc22386cf028e 0x784036405f8cea) (w 0x48409280c10306 0x4cc0a3802900fa 0x5142a880d48053 0x48c03b80330f22))) (q (q (w 0x87c02e80290067 0xdc00c80530c62 0x1cc2e740298012 0x17c01481ad0492) (w 0x640298631043e 0x6f401b867f0cea 0x174455867d0012 0xafc22887308013)) (q (w 0xa62ef809a8033 0x83c10681af02a1 0x37a029c1e30186 0x154401c405f8aa6) (w 0x18c40268061021a 0xe403080328073 0xce1bb8425009a 0x541a981ab0025)))) (q (q (q (w 0x32c0aa819f026a 0x19d4204813b0226 0x19fc27c8679006e 0x19f40198377037a) (w 0x5610f805d1156 0x5402fc05f0c61 0x19f4013805d0066 0x1f2200ac4251156)) (q (w 0x19dc0a38149016a 0x13ac0344027802a 0x1182019c0150cee 0x4c40a581590aa2) (w 0x5433b80b50f92 0x9c22380330226 0x402013c8ab0cfa 0x19d40f185ff024e))) (q (q (w 0x1f240a5830d004e 0x1f8400a8677016a 0x5433b84eb016a 0xb6089802c804f) (w 0x1ea013c21f004d 0xce22380d30146 0x7a01cc0270071 0x44c2b882f902be)) (q (w 0x1454124803909b6 0xff42b080330a26 0x61433c84f9008a 0xdc33a81d10c8a) (w 0x241bb81bd0cfe 0x19f400a80270c62 0x57c04b401f9156 0xc542d484f908de))))) (q (q (q (q (w 0x18c038829a8073 0x17fc137804d01ba 0x25404780ab01e6 0x173c01580310312) (w 0xeac11e8249003e 0x19e401c85130a2a 0x7440c280370cea 0x5432284f9008a)) (q (w 0x22ac33e81bd0cfe 0x7e013863106ee 0xcc2b381190039 0x12f41c280a7014a) (w 0x7c02183d7007e 0x19d433c83fd0ac2 0x1140e88185006e 0x18c4322800909f2))) (q (q (w 0x19f40de867f004e 0x2600a83771156 0xf5c14b80310639 0x2408b82710482) (w 0x13e433c864503a2 0x6f433f80270c62 0x174455867d06ee 0x5622387448013)) (q (w 0x7600480cd0d01 0x22ac33e82af01bd 0x48c03b8790803f 0x1544026806101aa) (w 0x90400040278082 0x74a015c6f90e4e 0x121429940318482 0x5a42688131003e)))) (q (q (q (w 0x1a04273828302e6 0xce00e86770012 0x19dc02e80a300be 0x10d41514039803a) (w 0x87c273801f090a 0x18c400486810506 0x7433b803908ae 0x82c12a401f80ba)) (q (w 0x2bc2ff801f0262 0x87c14180330172 0x1a0401c84570c62 0x7433b805d0012) (w 0x7441248214803f 0x48c31885cf00aa 0x18401380f1025e 0x19f41bb81bd0cfe))) (q (q (w 0x17400486811156 0x2600f804d003a 0x1d140ac804b0381 0x8fc1a38083026e) (w 0x44c2b6802f048a 0x760e881f507aa 0x4a00fc0370d19 0x2e0058011001e)) (q (w 0x21bc0fd823507c2 0x260048664801f 0x460e8802f068d 0x56a013c0210075) (w 0x7440dc4033809e 0xee12087f88073 0xc9c393823d0575 0xf04416836d0102)))))))) (q (q (q (q (q (q (w 0x10e1da800a8083 0x174a022c0990025 0x162025c5d10aa6 0x141ea404f809a) (w 0xedc005400586d2 0x91c1fe40558786 0x1fc00540598482 0x1b4c03082e880bf)) (q (w 0x1401a86de80c7 0x1a4431d80370d12 0xf5402b400580c6 0x18ec00286a10492) (w 0x196a002c0630bae 0x2f40bc802100a6 0x18c002821f09da 0x108c02d80be800b))) (q (q (w 0x20ba00cc4510032 0x1fc373883102fa 0x8608184e9016e 0x14e04a8005800a) (w 0x1a24089844302b1 0x6d426a87e9023e 0x196c02480db0fb6 0x14c39482e501a2)) (q (w 0x4e405b80350126 0x18c00280890c76 0x150a002c0210d22 0x22ac00240218636) (w 0x36404c855a800b 0x4bc067404981ae 0x1b4c030804880a7 0x87c1ea863a80af)))) (q (q (q (w 0x196a031c0370d12 0x43402d855b0bce 0x12602b80630092 0x1a42027c04f0d41) (w 0xf421e84a711aa 0x38c28381bb0c56 0x1074344854f0542 0x1a4201ec0f50692)) (q (w 0x9bc14c80670bc6 0x1a8407a840b007a 0xf60278049047a 0x8f401e81410c75) (w 0x154c04b403d8092 0x1a24050865f0652 0x1a8c01b809501f6 0xf4412485d7047a))) (q (q (w 0x39c18a85a909f2 0x1433786a300ae 0xf41208697048e 0x18ac01440058092) (w 0x1431d821f0356 0x126402a8142800b 0x1540cc404f8fde 0x11ac21c84ad0446)) (q (w 0x154c348844d091e 0x14c01b80950d12 0x175c002811d0c76 0x12401e850f0492) (w 0xf60468044800b 0x15cc437404581b2 0x16002867d03f6 0x93c324871f004d))))) (q (q (q (q (w 0x9e05a821f0502 0x1260f4828d03d9 0x12029c0370d15 0x21c2ec40059156) (w 0x1aac08487ca80ab 0x1b0431f405783aa 0x11c428a40638c5e 0xb8433c4067848e)) (q (w 0x46c31e406988be 0x67c00d820280db 0x1f2a00dc1d104e2 0x68c00a81a7034a) (w 0x10a00ac4f9000a 0x1b0433340438782 0x1e4335406f8d1a 0x8f4188802c80e3))) (q (q (w 0x1264027868b0016 0x18ca039c00d006e 0x1de22382910252 0x54355819f03a9) (w 0x1de42e883c90226 0x1e627680c70112 0x11bc38d88170b19 0x4440cf81d505fe)) (q (w 0x1e43198113002a 0x1de002807709f2 0x1ad4343871b0041 0x67c02b81d5090e) (w 0x13e4089801500ce 0x95c17c802c802b 0x8600284470226 0xfb445b80470025)))) (q (q (q (w 0xed402182c30626 0xb61af870f06e2 0x134030810d0089 0x2dc01a805e8087) (w 0x2c3948064808b 0x11e07d8091012a 0x2c2b6804100a5 0xb9426283e70102)) (q (w 0xd402180c50fe6 0x1a2a020c35f03a2 0x13602186930aa6 0xf402688b90059) (w 0x12a016c0370082 0xdc023802d0e4a 0xb601a80b70086 0xb8c07c810505d1))) (q (q (w 0xe2c009815301ca 0x131c1f382c50fe6 0x6422880450016 0xd405b86c10086) (w 0x96445c800a8033 0x19c03b403d806a 0xae401e863d0e4a 0xb431986350d6a)) (q (w 0x10c00c81630046 0x19dc2a98674805b 0x10c00c802d0c62 0x154c01b806e805b) (w 0xddc016869500c6 0x2dc44286c10086 0x64148402d8316 0xc7a00cc0050086)))))) (q (q (q (q (q (w 0xb5c373804502fa 0x10fc00c84e90206 0x1cac0134019816e 0xd400c802d043e) (w 0x1240644019816e 0x77c000873f0df2 0x6241c983d1022e 0x1400c80710046)) (q (w 0x9e02184ab03a2 0x74016c0370389 0x1c401182670b9a 0x1402180270ce2) (w 0x1cc021401d8032 0x19c41c9801d0d4a 0x1400c8055012a 0x9c0128052804f))) (q (q (w 0x1b403880430ce2 0x1a013c019000a 0x1b400e80270006 0x22001c0050032) (w 0xc00c800f801e 0x7601b86668007 0x25a00dc01b0061 0x28441b88230652)) (q (w 0xf54088823d08de 0xdc07d86670aa6 0x173427c812b0046 0x6c2a085a305fe) (w 0x6433584ab0e4a 0x6400380430072 0x1c8401f8114800f 0x9b40ba81ff0412)))) (q (q (q (w 0x6c0ef83fd0056 0x1c942de83d100d2 0xfd401c80230956 0x10c0e881890726) (w 0x3ec0054027800a 0xdc2e88499001a 0x10dc023400d803e 0x6ec3f785db0d2a)) (q (w 0x29439980170262 0x16413585490146 0xf5426d802f047a 0x8c00681130aa6) (w 0x9c021803903a2 0x3f4019400d800e 0x167c39984730342 0xec0008251026e))) (q (q (w 0x1d40088083010a 0x34012887f0762 0x6241c980390046 0x1402181d1000e) (w 0x401b81628003 0x64001800f0086 0x2400a806a8003 0x431b80430046)) (q (w 0x6b2003c0030032 0x1c03581ef00a2 0x4001850f0086 0x26000806a800f) (w 0x8f40288095009d 0xc28780430042 0x1a9c003863f0c5e 0x2400c8001000a))))) (q (q (q (w 0x4003863f02c2 0xd4c02d80128003 0x410f81ab0052 0x111c00c802c8003) (w 0xe02180050002 0x422380190039 0x11a003c043000a 0x6c05181810652)) (q (w 0x111421f810b0072 0xb841e882910726 0x1c39285d101ce 0x111c01b800300a6) (w 0x1e02180050002 0x1744003811d00d5 0x111c00180530e4a 0x40218005006e))) (q (w 0x1264198800a8007 0x7c27184170512 0xdc14884470006 0x3c0008043000a) (w 0x5d0032 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h42 h56 h58 h59 h64 h76 h79 h81 h96 h100 h106 h108 h120 h122 h128 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2570404 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z2482 u108 108) u128 128),Z4024⟩,⟨Z459,(R u96 (R u79 Z1585 79) 96),Z2797,Z4140⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1891 101),(R u57 Z3118 57),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1073 85),(R (R Z2193 u59 59) u171 171),Z3637,(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z63 65),(R u76 Z1428 76),(R Z2592 u122 122),Z4044⟩,⟨(R u106 Z505 106),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u120 Z2889 120),Z4165⟩,⟨Z924,(R u101 Z1933 101),(R (R Z3207 u122 122) u128 128),Z924⟩,⟨(R u21 Z1131 21),(R u101 Z2311 101),Z3818,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1507,Z2649,Z4083⟩,⟨(R u79 Z551 79),(R u106 (R u100 Z1752 100) 106),(R u57 Z2928 57),(R u79 Z551 79)⟩,⟨Z959,(R u101 Z1999 101),Z3319,Z959⟩,⟨(R (R Z1206 u32 32) u56 56),(R u106 Z2372 106),Z3941,(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u96 Z1539 96),(R u37 (R u21 Z2719 21) 37),Z4101⟩,⟨Z651,(R u100 Z1847 100),(R u121 Z3029 121),Z651⟩,⟨Z1021,(R u121 (R u106 Z2096 106) 121),Z3501,Z1021⟩,⟨(R u121 Z1274 121),(R u79 Z2417 79),Z3985,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1388,(R u57 Z2490 57),Z4028⟩,⟨(R u76 Z486 76),(R u96 (R u79 Z1589 79) 96),Z2824,Z4145⟩,⟨Z883,(R u101 Z1896 101),(R u121 Z3143 121),Z883⟩,⟨(R u21 Z1081 21),(R Z2217 u108 108),Z3644,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u96 (R u76 Z1437 76) 96),(R (R Z2616 u59 59) u179 179),Z4049⟩,⟨(R (R Z533 u12 12) u15 15),(R u37 (R u1 Z1666 1) 37),(R u120 Z2901 120),(R (R Z533 u12 12) u15 15)⟩,⟨Z929,Z1958,Z3227,Z929⟩,⟨(R u21 Z1144 21),Z2325,Z3825,(R u21 Z1144 21)⟩⟩,⟨⟨Z141,Z1519,(R u120 Z2674 120),Z4087⟩,⟨Z558,Z1765,(R u121 Z2937 121),Z558⟩,⟨Z980,(R u120 (R u100 Z2043 100) 120),Z3325,Z980⟩,⟨(R u120 (R u96 Z1223 96) 120),Z2382,Z3947,(R u120 (R u96 Z1223 96) 120)⟩⟩,⟨⟨(R u79 Z335 79),Z1543,(R u101 (R u85 Z2745 85) 101),Z4126⟩,⟨Z671,(R u100 Z1857 100),(R u121 Z3039 121),Z671⟩,⟨Z1036,(R u121 Z2109 121),Z3521,Z1036⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3999,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1392,(R (R Z2562 u58 58) u178 178),Z4033⟩,⟨(R u106 Z495 106),Z1597,(R u120 Z2838 120),Z4151⟩,⟨Z897,Z1905,Z3178,Z897⟩,⟨(R u85 Z1104 85),(R Z2221 u108 108),Z3665,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1452 21),Z2630,Z4056⟩,⟨(R u76 Z542 76),(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2909 120) u128 128),(R u76 Z542 76)⟩,⟨Z936,(R u37 Z1969 37),(R Z3258 u128 128),Z936⟩,⟨(R u85 Z1167 85),Z2345,Z3900,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z175 76),(R u96 Z1527 96),(R u120 (R u100 Z2685 100) 120),Z4091⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),(R u100 Z1796 100),(R u121 Z2941 121),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨(R Z985 u81 81),(R u120 (R u100 Z2049 100) 120),Z3412,(R Z985 u81 81)⟩,⟨(R u57 Z1239 57),Z2388,Z3953,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z404 u80 80),Z1566,Z2771,Z4131⟩,⟨(R Z720 u80 80),(R (R u100 Z1869 100) u108 108),(R (R (R Z3099 u108 108) u122 122) u128 128),(R Z720 u80 80)⟩,⟨(R u21 Z1049 21),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3545,(R u21 Z1049 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u79 Z2428 79),Z4006,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u76 Z1423 76),(R (R Z2567 u58 58) u178 178),Z4040⟩,⟨(R u106 (R u76 Z500 76) 106),(R u96 Z1637 96),(R u120 Z2842 120),Z4157⟩,⟨Z903,(R u37 Z1910 37),(R (R Z3183 u58 58) u190 190),Z903⟩,⟨(R u85 Z1111 85),(R Z2299 u173 173),Z3756,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1487 85),Z2644,Z4060⟩,⟨(R u76 Z546 76),Z1712,(R u57 Z2924 57),(R u76 Z546 76)⟩,⟨Z945,(R u101 Z1986 101),(R Z3262 u128 128),Z945⟩,⟨(R u85 Z1171 85),(R u106 Z2366 106),Z3908,(R u85 Z1171 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1533,(R u120 (R u100 Z2692 100) 120),Z4097⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R u100 Z1800 100),(R (R u121 Z2945 121) u122 122),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R (R Z1013 u28 28) u148 148),Z2064,Z3469,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),Z2411,Z3959,(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z437 65),(R u96 Z1580 96),(R u120 Z2792 120),Z4135⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1879 37),(R u57 Z3106 57),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1062 85),Z2172,Z3608,(R u85 Z1062 85)⟩,⟨(R Z1339 u122 122),(R Z2457 u176 176),Z4017,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2484 u80 80) u108 108) u128 128),Z4025⟩,⟨Z465,(R u96 Z1586 96),Z2804,Z4141⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1892 101),(R u121 Z3132 121),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R (R Z2194 u59 59) u171 171),Z3639,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z64 65),(R u76 Z1430 76),(R Z2593 u122 122),Z4045⟩,⟨Z512,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R u120 Z2892 120),Z4166⟩,⟨Z925,(R u101 Z1934 101),(R Z3209 u122 122),Z925⟩,⟨(R u21 Z1133 21),(R u101 Z2317 101),Z3820,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1510,Z2651,Z4084⟩,⟨Z554,(R u106 (R u100 Z1753 100) 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z554⟩,⟨Z968,Z2011,Z3321,Z968⟩,⟨(R u96 Z1213 96),(R u106 Z2373 106),Z3943,(R u96 Z1213 96)⟩⟩,⟨⟨Z290,(R u96 Z1540 96),(R u37 (R u21 Z2720 21) 37),Z4102⟩,⟨(R u79 Z656 79),(R u100 Z1848 100),(R u121 Z3036 121),(R u79 Z656 79)⟩,⟨Z1022,(R u121 (R u106 Z2100 106) 121),Z3503,Z1022⟩,⟨(R u121 Z1277 121),(R u79 Z2418 79),Z3989,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1389,Z2511,Z4029⟩,⟨(R u76 Z488 76),(R u79 Z1591 79),(R Z2829 u56 56),Z4146⟩,⟨Z894,(R u101 Z1898 101),(R u121 Z3144 121),Z894⟩,⟨(R u21 Z1083 21),(R Z2218 u108 108),Z3649,(R u21 Z1083 21)⟩⟩,⟨⟨Z88,(R u96 Z1438 96),(R (R Z2618 u59 59) u179 179),Z4051⟩,⟨(R (R Z534 u12 12) u15 15),(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2906 120) u128 128),(R (R Z534 u12 12) u15 15)⟩,⟨(R Z930 u81 81),(R u37 Z1959 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z930 u81 81)⟩,⟨(R u85 Z1156 85),Z2329,Z3854,(R u85 Z1156 85)⟩⟩,⟨⟨Z147,Z1520,(R u100 Z2676 100),Z4088⟩,⟨(R u76 Z594 76),Z1782,(R u121 Z2938 121),(R u76 Z594 76)⟩,⟨Z982,(R u120 Z2045 120),Z3327,Z982⟩,⟨(R u120 (R u96 Z1226 96) 120),Z2383,Z3948,(R u120 (R u96 Z1226 96) 120)⟩⟩,⟨⟨(R u79 Z343 79),Z1544,(R u101 (R u85 Z2746 85) 101),Z4127⟩,⟨Z674,(R (R u100 Z1865 100) u108 108),(R u121 Z3040 121),Z674⟩,⟨Z1039,(R u106 Z2161 106),Z3522,Z1039⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2425,Z4001,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z1393,(R (R Z2563 u58 58) u178 178),Z4034⟩,⟨(R u76 Z496 76),(R u79 Z1598 79),(R u120 Z2839 120),Z4152⟩,⟨Z898,(R u37 Z1906 37),(R (R (R Z3179 u58 58) u64 64) u190 190),Z898⟩,⟨(R u85 Z1106 85),Z2229,Z3668,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1462 21),Z2641,Z4057⟩,⟨(R u79 (R u76 Z543 76) 79),(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2910 120) u128 128),(R u79 (R u76 Z543 76) 79)⟩,⟨Z941,(R u37 Z1970 37),(R Z3259 u128 128),Z941⟩,⟨(R u85 Z1168 85),(R u106 Z2356 106),Z3901,(R u85 Z1168 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u96 Z1529 96),(R u120 Z2686 120),Z4092⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),(R u100 Z1797 100),(R u121 Z2942 121),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z989,(R u120 Z2051 120),Z3417,Z989⟩,⟨(R u57 Z1242 57),Z2390,Z3954,(R u57 Z1242 57)⟩⟩,⟨⟨Z406,Z1571,(R Z2776 u56 56),Z4132⟩,⟨(R Z723 u80 80),(R (R u100 Z1870 100) u108 108),(R (R Z3102 u108 108) u122 122),(R Z723 u80 80)⟩,⟨(R u21 Z1053 21),(R (R u106 Z2168 106) u122 122),Z3598,(R u21 Z1053 21)⟩,⟨(R Z1336 u122 122),Z2429,Z4011,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1424,(R Z2588 u122 122),Z4041⟩,⟨(R u106 (R u76 Z501 76) 106),(R u96 (R Z1653 u80 80) 96),Z2849,Z4158⟩,⟨Z906,(R u37 Z1911 37),(R (R (R Z3184 u58 58) u64 64) u190 190),Z906⟩,⟨(R u85 Z1112 85),(R u101 Z2304 101),Z3774,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z117 65),Z1496,Z2645,Z4062⟩,⟨(R u76 Z547 76),(R (R Z1734 u36 36) u42 42),(R u57 Z2925 57),(R u76 Z547 76)⟩,⟨Z946,(R u101 Z1987 101),Z3263,Z946⟩,⟨Z1182,(R u106 Z2367 106),Z3910,Z1182⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1536,Z2700,Z4098⟩,⟨(R u79 Z645 79),(R u100 Z1801 100),(R u121 Z3026 121),(R u79 Z645 79)⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2076 57),Z3488,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 Z1265 121),(R u79 Z2412 79),Z3960,(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z443 65),(R u96 (R u79 Z1582 79) 96),(R u120 Z2793 120),Z4136⟩,⟨(R (R u79 Z775 79) u80 80),(R u37 (R Z1888 u5 5) 37),(R u57 Z3111 57),(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1064 85),Z2179,Z3610,(R u85 Z1064 85)⟩,⟨(R Z1340 u122 122),(R (R Z2458 u64 64) u176 176),Z4018,(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2486 u80 80) u108 108) u128 128),Z4026⟩,⟨Z476,(R u96 (R u79 Z1587 79) 96),Z2806,Z4142⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1894 101),(R u121 Z3137 121),(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1078 21),(R (R Z2195 u59 59) u171 171),Z3641,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1431 96),Z2594,Z4047⟩,⟨Z528,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R u120 Z2895 120),Z4167⟩,⟨Z927,(R u101 Z1936 101),(R (R Z3210 u122 122) u128 128),Z927⟩,⟨(R u21 Z1140 21),(R u101 Z2320 101),Z3821,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1517,Z2656,Z4085⟩,⟨(R u79 Z556 79),(R u100 Z1754 100),(R u121 Z2935 121),(R u79 Z556 79)⟩,⟨Z970,Z2026,Z3322,Z970⟩,⟨(R u120 (R u96 Z1217 96) 120),(R u106 Z2374 106),Z3944,(R u120 (R u96 Z1217 96) 120)⟩⟩,⟨⟨(R Z296 u69 69),(R u96 Z1541 96),(R u101 (R u85 Z2736 85) 101),Z4124⟩,⟨(R u79 Z657 79),(R u100 Z1850 100),(R u121 Z3037 121),(R u79 Z657 79)⟩,⟨Z1027,(R u121 Z2102 121),Z3517,Z1027⟩,⟨(R u121 Z1280 121),Z2420,Z3990,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1390,(R u121 Z2516 121),Z4031⟩,⟨(R u106 (R u76 Z489 76) 106),(R u79 Z1595 79),(R Z2830 u56 56),Z4147⟩,⟨Z895,(R u101 Z1901 101),(R u121 Z3150 121),Z895⟩,⟨(R u21 Z1085 21),(R Z2219 u108 108),Z3661,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u96 (R u76 Z1439 76) 96),(R (R Z2619 u59 59) u179 179),Z4052⟩,⟨(R u79 (R u76 Z539 76) 79),(R u37 (R u1 Z1677 1) 37),(R (R u120 Z2907 120) u128 128),(R u79 (R u76 Z539 76) 79)⟩,⟨(R Z932 u81 81),(R u37 Z1960 37),(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z932 u81 81)⟩,⟨(R u85 Z1157 85),Z2332,Z3866,(R u85 Z1157 85)⟩⟩,⟨⟨Z153,(R Z1521 u32 32),(R u120 (R u100 Z2679 100) 120),Z4089⟩,⟨(R u76 Z605 76),Z1785,(R u121 Z2939 121),(R u76 Z605 76)⟩,⟨(R Z983 u81 81),(R u120 Z2047 120),Z3328,(R Z983 u81 81)⟩,⟨(R u120 (R u96 Z1228 96) 120),Z2385,Z3951,(R u120 (R u96 Z1228 96) 120)⟩⟩,⟨⟨(R u79 Z344 79),Z1546,Z2753,Z4128⟩,⟨Z683,(R (R u100 Z1866 100) u108 108),(R u121 Z3041 121),Z683⟩,⟨Z1040,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3524,Z1040⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2426 79),Z4003,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1421 96),(R (R Z2565 u58 58) u178 178),Z4036⟩,⟨(R u106 (R u76 Z498 76) 106),(R u79 Z1599 79),(R u120 Z2840 120),Z4153⟩,⟨Z899,(R u37 Z1907 37),(R (R (R Z3180 u58 58) u64 64) u190 190),Z899⟩,⟨(R u85 Z1107 85),Z2276,Z3670,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1478 85),Z2642,Z4058⟩,⟨(R u79 (R u76 Z544 76) 79),(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2911 120) u128 128),(R u79 (R u76 Z544 76) 79)⟩,⟨Z943,(R u37 Z1972 37),(R Z3260 u128 128),Z943⟩,⟨(R u85 Z1169 85),(R u106 Z2361 106),Z3902,(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z177 100),(R u96 Z1530 96),(R u100 Z2689 100),Z4093⟩,⟨(R (R u76 Z615 76) u108 108),(R u100 Z1798 100),(R u121 Z2943 121),(R (R u76 Z615 76) u108 108)⟩,⟨Z992,(R u120 (R u100 Z2054 100) 120),Z3424,Z992⟩,⟨(R u57 Z1245 57),Z2394,Z3956,(R u57 Z1245 57)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1574 u15 15) u32 32),(R u120 Z2790 120),Z4133⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1875 37),(R (R (R Z3104 u108 108) u122 122) u128 128),(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3602,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R Z1337 u122 122),Z2435,Z4013,(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u96 Z1425 96),(R Z2589 u122 122),Z4042⟩,⟨(R u106 Z503 106),(R (R u96 Z1654 96) u128 128),Z2850,Z4159⟩,⟨Z921,(R u37 Z1913 37),(R (R Z3205 u122 122) u128 128),Z921⟩,⟨Z1129,(R u101 Z2307 101),Z3816,Z1129⟩⟩,⟨⟨(R u65 Z118 65),Z1500,Z2646,Z4063⟩,⟨(R u76 Z548 76),(R u106 (R u100 Z1749 100) 106),(R u57 Z2926 57),(R u76 Z548 76)⟩,⟨Z954,(R u101 Z1996 101),Z3317,Z954⟩,⟨Z1188,(R u106 Z2368 106),Z3913,Z1188⟩⟩,⟨⟨(R u100 Z183 100),(R u96 Z1537 96),(R u37 (R u21 Z2710 21) 37),Z4099⟩,⟨(R u79 Z647 79),Z1817,(R u121 Z3027 121),(R u79 Z647 79)⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2080 57),Z3491,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 Z1268 121),(R u79 Z2415 79),Z3981,(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z450 65),(R u96 Z1583 96),(R u120 Z2794 120),Z4138⟩,⟨Z792,(R u101 Z1889 101),(R u57 Z3112 57),Z792⟩,⟨(R u85 Z1066 85),Z2188,Z3611,(R u85 Z1066 85)⟩,⟨Z1341,(R (R Z2460 u64 64) u176 176),Z4020,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2487 u80 80) u108 108) u128 128),Z4027⟩,⟨(R (R Z481 u12 12) u42 42),(R u96 Z1588 96),Z2823,Z4143⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1895 101),(R u121 Z3138 121),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1080 21),Z2214,Z3642,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 (R u76 Z1432 76) 96),(R (R Z2615 u59 59) u179 179),Z4048⟩,⟨Z532,Z1659,(R u120 Z2898 120),Z532⟩,⟨Z928,(R u101 Z1937 101),Z3211,Z928⟩,⟨(R u21 Z1142 21),(R u101 Z2322 101),Z3823,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1518,Z2662,Z4086⟩,⟨(R u79 Z557 79),(R u106 Z1758 106),(R u121 Z2936 121),(R u79 Z557 79)⟩,⟨Z971,(R (R Z2034 u36 36) u56 56),Z3323,Z971⟩,⟨(R u96 Z1219 96),Z2379,Z3945,(R u96 Z1219 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u96 Z1542 96),(R u101 (R u85 Z2742 85) 101),Z4125⟩,⟨(R Z669 u69 69),(R u100 Z1854 100),(R u121 Z3038 121),(R Z669 u69 69)⟩,⟨Z1031,(R u121 Z2106 121),Z3519,Z1031⟩,⟨Z1288,(R u79 Z2421 79),Z3997,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1391,Z2541,Z4032⟩,⟨(R u106 Z492 106),(R u79 Z1596 79),(R u120 Z2837 120),Z4149⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),Z3158,Z896⟩,⟨(R u85 Z1103 85),(R Z2220 u108 108),Z3663,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1449 21),Z2627,Z4055⟩,⟨(R u76 Z541 76),(R u37 (R u1 Z1678 1) 37),(R u120 Z2908 120),(R u76 Z541 76)⟩,⟨(R Z934 u81 81),(R u37 Z1961 37),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z934 u81 81)⟩,⟨(R u85 Z1166 85),Z2343,Z3868,(R u85 Z1166 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),(R Z1524 u32 32),(R u120 Z2680 120),Z4090⟩,⟨(R (R u76 Z612 76) u80 80),(R Z1787 u36 36),(R u121 Z2940 121),(R (R u76 Z612 76) u80 80)⟩,⟨(R Z984 u81 81),(R u100 Z2048 100),Z3351,(R Z984 u81 81)⟩,⟨Z1235,Z2387,Z3952,Z1235⟩⟩,⟨⟨(R Z349 u69 69),Z1553,Z2770,Z4130⟩,⟨(R Z719 u80 80),(R (R u100 Z1868 100) u108 108),Z3052,(R Z719 u80 80)⟩,⟨Z1041,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3525,Z1041⟩,⟨(R (R Z1313 u58 58) u154 154),(R u79 Z2427 79),Z4005,(R (R Z1313 u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1422,(R (R Z2566 u58 58) u178 178),Z4037⟩,⟨(R u76 Z499 76),(R u96 Z1634 96),(R u120 Z2841 120),Z4156⟩,⟨Z901,(R u37 Z1908 37),(R (R (R Z3181 u58 58) u64 64) u190 190),Z901⟩,⟨(R u85 Z1109 85),(R u37 Z2278 37),Z3690,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1481 85),Z2643,Z4059⟩,⟨(R u79 (R u76 Z545 76) 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57),(R u79 (R u76 Z545 76) 79)⟩,⟨Z944,(R u101 Z1985 101),(R Z3261 u128 128),Z944⟩,⟨(R u85 Z1170 85),(R u106 Z2362 106),Z3905,(R u85 Z1170 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1532,(R u120 (R u100 Z2690 100) 120),Z4094⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R u100 Z1799 100),(R u121 Z2944 121),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨(R (R Z1011 u28 28) u148 148),(R u120 (R u100 Z2056 100) 120),Z3427,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),Z2399,Z3958,(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1577 u15 15) u32 32),(R u120 Z2791 120),Z4134⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1878 37),Z3105,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1060 85),Z2170,Z3606,(R u85 Z1060 85)⟩,⟨(R Z1338 u122 122),(R (R Z2456 u64 64) u176 176),Z4015,(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u96 (R u76 Z1426 76) 96),(R Z2591 u122 122),Z4043⟩,⟨(R u106 Z504 106),(R (R u96 (R Z1655 u80 80) 96) u128 128),Z2858,Z4161⟩,⟨Z923,(R u101 Z1932 101),(R (R Z3206 u122 122) u128 128),Z923⟩,⟨(R u21 Z1130 21),(R u101 Z2310 101),Z3817,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z126 65),Z1506,Z2647,Z4064⟩,⟨(R u79 Z550 79),(R u100 Z1750 100),(R u57 Z2927 57),(R u79 Z550 79)⟩,⟨Z956,(R u101 Z1998 101),Z3318,Z956⟩,⟨Z1194,Z2371,Z3917,Z1194⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u96 Z1538 96),(R u37 (R u21 Z2716 21) 37),Z4100⟩,⟨(R u79 Z648 79),(R u100 Z1845 100),(R u121 Z3028 121),(R u79 Z648 79)⟩,⟨Z1018,(R u121 (R u106 Z2093 106) 121),Z3495,Z1018⟩,⟨(R u121 Z1271 121),Z2416,Z3983,(R u121 Z1271 121)⟩⟩,⟨⟨Z455,(R u96 Z1584 96),(R u120 Z2795 120),Z4139⟩,⟨(R (R (R Z798 u12 12) u15 15) u32 32),(R u101 Z1890 101),(R u57 Z3117 57),(R (R (R Z798 u12 12) u15 15) u32 32)⟩,⟨(R u85 Z1068 85),(R (R Z2191 u59 59) u171 171),Z3632,(R u85 Z1068 85)⟩,⟨Z1358,(R (R Z2461 u64 64) u176 176),Z4021,Z1358⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
