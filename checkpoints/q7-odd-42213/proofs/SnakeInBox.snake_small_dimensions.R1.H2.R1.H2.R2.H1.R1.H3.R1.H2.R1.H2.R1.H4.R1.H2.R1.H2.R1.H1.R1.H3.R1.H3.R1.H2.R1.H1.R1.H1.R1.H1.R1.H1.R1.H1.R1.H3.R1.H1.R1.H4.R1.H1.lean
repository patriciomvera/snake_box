import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s2613440 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116560447045686) (lf 57349) (lf 57349)) (lf 11879702671) (lf 132506252353741) (lf 17114800375)) (node (lf 1207006484530044932) (lf 34638307680295) (lf 9150562459341049888920) (lf 141304358904001)) (node (lf 87971199090824) (lf 11732696719620923932718) (lf 1843297) (lf 3326257)) (node (lf 56628540203047) (lf 1035941177416278150) (lf 62129722466349) (lf 3219847))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (lf 62125695672361) (lf 14698586323) (lf 8389615675)) (node (lf 2951695233922430500872) (lf 8254906427) (lf 16846119067) (lf 3162371)) (node (lf 12684796045) (lf 35738356162593) (lf 141302345441489) (lf 3195205)) (node (lf 26940786663461) (lf 1794253) (lf 62129856897071) (lf 92369177608216))) (node (node (node (lf 13355835527) (lf 126458199326806) (lf 13355835527) (lf 13355835527)) (lf 132504104607917) (lf 1761367) (lf 68726725247036)) (node (lf 99516071190675) (lf 68723570810925) (lf 139103322218715) (lf 3227927)) (node (lf 12953329817) (lf 46734412161093) (lf 61029808365639) (lf 3211601)) (node (lf 1532079) (lf 15906480325) (lf 1144046262788145326) (lf 1572928))) (node (node (node (lf 79790579942186610048679940) (lf 139654620758136) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12148170899) (lf 136904298930391) (lf 141304358756543)) (node (lf 5838675987) (lf 12685058221) (lf 53332690034775) (lf 3162407)) (node (lf 99517413531813) (lf 1630279) (lf 1892521) (lf 3195235)) (node (lf 15906218149) (lf 62127843418185) (lf 1007667) (lf 123156577386536)))) (node (node (node (node (lf 1106053) (lf 131953610063926) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 123709085524113) (lf 17114783975)) (node (lf 13758505101) (lf 34088551858214) (lf 6376104027) (lf 141304224686305)) (node (lf 118757994471560) (lf 140200686117051) (lf 53332555735073) (lf 3178813)) (node (lf 10847144912193109417990) (lf 44535120453641) (lf 1639378441399271468) (lf 100065222246416))) (node (node (node (lf 11074183301) (lf 131954818023496) (lf 11074183301) (lf 11074183301)) (lf 62125695639569) (lf 14698569875) (lf 17114833147)) (node (lf 7674566190327676371080) (lf 16845873339) (lf 68725987057755) (lf 3227907)) (node (lf 990895282853200012) (lf 35738289045536) (lf 9445746397716005126304) (lf 3162439)) (node (lf 22542538801160) (lf 5436448837) (lf 1648386740367253550) (lf 109961363914776))) (node (node (node (lf 22541666164743) (lf 139652339056726) (lf 22541666164743) (lf 22541666164743)) (lf 132504104607889) (lf 51682885648454) (lf 1153060609606910140)) (node (lf 117110136283283) (lf 106115557187765) (lf 16980353243) (lf 3277083)) (node (lf 15101075617) (lf 1459212463857270853) (lf 60480052543558) (lf 3178845)) (node (lf 4094042157) (lf 14027448519) (lf 62129856716849) (lf 1835104))) (node (node (lf 92918464454791) (lf 1482805) (lf 136903762043033) (lf 9445881521099734106302)) (node (lf 5838921747) (lf 9298023808194401697964) (lf 1576312652513886294) (lf 3309863)) (node (lf 99517413499013) (lf 1468220762355195910) (lf 1974473) (lf 3178861)) (node (lf 1433647) (lf 62127843385361) (lf 67076786634802) (lf 139649252048936)))) (node (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 1450033) (lf 1728595) (lf 16577781943)) (node (lf 918828891648401540) (lf 135252212596902) (lf 6376087635) (lf 141303956250817)) (node (lf 155037179535378) (lf 140200551866551) (lf 53332488618016) (lf 3326269)) (node (lf 127005875314855) (lf 40136872591368) (lf 139104396091565) (lf 117657408552976))) (node (node (node (lf 4764803079) (lf 117661971955796) (lf 4764803079) (lf 4764803079)) (lf 91882494649641645491191824) (lf 5704925252) (lf 17114816699)) (node (lf 7674638256168252833928) (lf 16845856923) (lf 68725987057741) (lf 3318163)) (node (lf 35736342700049) (lf 141300197728433) (lf 23757373539) (lf 3342663)) (node (lf 97318121808009) (lf 7315497029) (lf 140203907735759) (lf 126454038577176))) (node (node (node (lf 40133315338245) (lf 138553498501216) (lf 40133315338245) (lf 40133315338245)) (lf 3691421747) (lf 1108004270019068102) (lf 2089087)) (node (lf 99516071190661) (lf 139100906021045) (lf 139103322218701) (lf 3277089)) (node (lf 123708011454609) (lf 13758963909) (lf 16040911047) (lf 3293533)) (node (lf 4094009357) (lf 14966972615) (lf 508967238280806448) (lf 2064508))) (node (node (lf 92918464454789) (lf 3557179428) (lf 119311307448473) (lf 9408965512754617893054)) (node (lf 1252047979033067526) (lf 35738356211759) (lf 140202833862875) (lf 3244331)) (node (lf 810742502202318980) (lf 127007486189767) (lf 1646761) (lf 3342701)) (node (lf 4228243495) (lf 12396716473473078755344) (lf 2023603) (lf 116560312827956)))) (node (node (node (node (lf 4630814725) (lf 131954281152576) (lf 4630814725) (lf 4630814725)) (lf 35737416622097) (lf 6107619411) (lf 140754200477912)) (node (lf 1187857) (lf 4228358203) (lf 14967070931) (lf 9482770506747171700928)) (node (lf 12684894363) (lf 1144019321196298414) (lf 141302345490641) (lf 3309887)) (node (lf 127005875298439) (lf 7969930299079227113608) (lf 15906480301) (lf 136349106503696))) (node (node (node (lf 9597689991) (lf 136353669906516) (lf 9597689991) (lf 9597689991)) (lf 132503030849681) (lf 990910679573217428) (lf 68726792364093)) (node (lf 12013707411) (lf 68723570860085) (lf 12839492374438441861196) (lf 3227913)) (node (lf 1297071879269580816) (lf 9445602264933595480224) (lf 1613989) (lf 3260747)) (node (lf 483375) (lf 14832771277) (lf 140203773452463) (lf 139648178307096))) (node (node (node (lf 22541666230281) (lf 139653412798566) (lf 22541666230281) (lf 22541666230281)) (lf 3691405331) (lf 119311441764553) (lf 69827176546366)) (node (lf 14295408773) (lf 139101174472885) (lf 14832804045) (lf 3195173)) (node (lf 29139809902597) (lf 14295867589) (lf 9076870067985174806694) (lf 3277151)) (node (lf 12685025453) (lf 16040714383) (lf 17248952557) (lf 105564391079976))) (node (node (lf 110511187435657) (lf 99517749035156) (lf 136904298930329) (lf 141304359002305)) (node (lf 2147688456) (lf 69823216672815) (lf 140202699612375) (lf 3178801)) (node (lf 56628003282983) (lf 118211393151111) (lf 1117024664419893416) (lf 3309935)) (node (lf 7449600047) (lf 123709085573265) (lf 1859795) (lf 138550545711156))))) (node (node (node (node (node (lf 155653) (lf 117659958689846) (lf 155653) (lf 155653)) (lf 16040468655) (lf 123709085556881) (lf 16712130791)) (node (lf 9731940485) (lf 4228309043) (lf 9150593986187843141784) (lf 141304358772929)) (node (lf 972865490711117960) (lf 11732696719620923899950) (lf 53332690051153) (lf 3162419)) (node (lf 56628540137479) (lf 1646665) (lf 1639378441600868428) (lf 3309947))) (node (node (node (lf 13221568645) (lf 117661166649416) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 14295916691) (lf 8523833435)) (node (lf 2951695242168969052168) (lf 4501284810151336230938) (lf 9224371956933029675162) (lf 3187075)) (node (lf 846764701211852940) (lf 35738221944865) (lf 9445746397716005191888) (lf 3227973)) (node (lf 22542605918217) (lf 1794255) (lf 69826572574767) (lf 98966247473176))) (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 6376054867) (lf 141304224768189)) (node (lf 117108257235091) (lf 11658630518499585720364) (lf 15101305051) (lf 3277079)) (node (lf 15100813465) (lf 42336097181701) (lf 61029808365607) (lf 3293521)) (node (lf 12483674284) (lf 13758931085) (lf 1974385) (lf 1638472))) (node (node (node (lf 79791760533807327459983364) (lf 139654889193596) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12550856883) (lf 123709622509721) (lf 140204578824383)) (node (lf 3691192327) (lf 139100905971885) (lf 69825498701915) (lf 3211559)) (node (lf 11611218085) (lf 56630687899719) (lf 16175128777) (lf 3228003)) (node (lf 15906349229) (lf 62128917192781) (lf 811091) (lf 126455112319016)))) (node (node (node (node (lf 1204357) (lf 138550679928886) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 132506252353681) (lf 17114783959)) (node (lf 112711552868493) (lf 104465887019174) (lf 6241869907) (lf 141304224686273)) (node (lf 972865490711117960) (lf 106115691372719) (lf 53332622934096) (lf 3244349)) (node (lf 100617059377319) (lf 44535120437257) (lf 16980517101) (lf 105562780467216))) (node (node (node (lf 7231862348606289805445) (lf 136352864600136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 62126769446929) (lf 1744981) (lf 16980599003)) (node (lf 7674638247921714299016) (lf 12819325083) (lf 68725718605909) (lf 3252619)) (node (lf 990895282450497676) (lf 35738154827808) (lf 9445746397715736690848) (lf 3211591)) (node (lf 26391030841352) (lf 6241787981) (lf 1648386740300070958) (lf 116558433779736))) (node (node (node (lf 40133852209159) (lf 126458870415456) (lf 40133852209159) (lf 40133852209159)) (lf 8855301943827497320616) (lf 9076798002144061571270) (lf 1153060609606779068)) (node (lf 10268876933) (lf 12953559227) (lf 123709890928845) (lf 3178785)) (node (lf 106113677861009) (lf 1459208065542299652) (lf 60480052543526) (lf 3195229)) (node (lf 7315267629) (lf 14966989007) (lf 62129722499121) (lf 1884262))) (node (node (lf 92919001325703) (lf 33538661834789) (lf 123709622493385) (lf 9445881521099733975230)) (node (lf 5838921735) (lf 1564735) (lf 1576329145255452762) (lf 3326247)) (node (lf 12148121765) (lf 1468229558448218118) (lf 1974441) (lf 3195245)) (node (lf 3288719399) (lf 62128917192721) (lf 2056439) (lf 100067638165556)))) (node (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 35737416622121) (lf 5839167571) (lf 16577650871)) (node (lf 96216999387271) (lf 135252682399910) (lf 4501428942933745877018) (lf 141303956119745)) (node (lf 14698111123) (lf 140200551833775) (lf 123710025212065) (lf 3162431)) (node (lf 100617059360903) (lf 43985364631560) (lf 132507057627309) (lf 123154966773776))) (node (node (node (lf 319495) (lf 123159530176596) (lf 319495) (lf 319495)) (lf 106114751783081) (lf 6174711876) (lf 1144052860663316666)) (node (lf 1204243) (lf 1548349) (lf 68725718556749) (lf 3326211)) (node (lf 53328528744465) (lf 869299194305052832) (lf 1892579) (lf 3162443)) (node (lf 792726454291169416) (lf 7315628109) (lf 140203907735727) (lf 131951596797976))) (node (node (node (lf 22541666164741) (lf 139653010145376) (lf 22541666164741) (lf 22541666164741)) (lf 3959857203) (lf 1108007568621101254) (lf 69827243663455)) (node (lf 117108257235077) (lf 16980091067) (lf 15101305037) (lf 3293473)) (node (lf 1351717) (lf 112713432342661) (lf 16040911015) (lf 3342685)) (node (lf 7315365933) (lf 16040714439) (lf 62129789599792) (lf 2080894))) (node (node (lf 92919001325701) (lf 4026966052) (lf 136903762026649) (lf 141304359002361)) (node (lf 1252047979033018374) (lf 69823350956087) (lf 123710025162959) (lf 3260715)) (node (lf 1368103) (lf 127008023060679) (lf 16712081609) (lf 3211631)) (node (lf 3154436111) (lf 12396716473473078722576) (lf 2056419) (lf 123157382692916)))) (node (node (node (node (lf 306264566675865605) (lf 136352327729216) (lf 306264566675865605) (lf 306264566675865605)) (lf 62126769446959) (lf 5839151123) (lf 2056315)) (node (lf 26940249612297) (lf 4094124083) (lf 16846151899) (lf 9482770506746634698944)) (node (lf 10805747853) (lf 1581121) (lf 141302345490593) (lf 3326271)) (node (lf 819750800968704134) (lf 745549) (lf 139104127393965) (lf 138548129792016))) (node (node (node (lf 11208302727) (lf 138552693194836) (lf 11208302727) (lf 11208302727)) (lf 106114751766697) (lf 972894631594852500) (lf 68727664902236)) (node (lf 12013756563) (lf 35738221977645) (lf 12839492372788973043788) (lf 3178765)) (node (lf 1297089471455625232) (lf 1153027620231053472) (lf 15906414757) (lf 3293515)) (node (lf 163831125229612) (lf 15906513101) (lf 131407143362735) (lf 1376296))) (node (node (node (lf 40133852274697) (lf 136355548954736) (lf 40133852274697) (lf 40133852274697)) (lf 11289668611578937106450) (lf 136903762043093) (lf 69827176415294)) (node (lf 14295670933) (lf 12953559213) (lf 16980353237) (lf 3227941)) (node (lf 29140078338053) (lf 13758931077) (lf 1974503) (lf 3293535)) (node (lf 15906250925) (lf 8781650092566125265038) (lf 9445818464107209818288) (lf 109962437656616))) (node (node (lf 110512261243017) (lf 846776247694688404) (lf 136903761928345) (lf 141304358969569)) (node (lf 119307817394325) (lf 11732417495893935570990) (lf 140202699579599) (lf 3244337)) (node (lf 30239321546759) (lf 127007486173319) (lf 1941613) (lf 3342703)) (node (lf 4058562945784431820814) (lf 132505178595473) (lf 1859763) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 123157516910646) (lf 155655) (lf 155655)) (lf 12819226791) (lf 132505178579089) (lf 16712130775)) (node (lf 95117487743109) (lf 3691405351) (lf 9150593986187708924056) (lf 141304224751841)) (node (lf 118757994471572) (lf 11732696719070832541742) (lf 53332690051105) (lf 3227955)) (node (lf 10846928735012546469894) (lf 44535120453701) (lf 1639378441600868396) (lf 83572547584016))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 35737416572945) (lf 14698602707) (lf 8523833403)) (node (lf 114910844559501) (lf 12819341499) (lf 1810525) (lf 3195139)) (node (lf 990879889287708812) (lf 35738289143856) (lf 8302034753247350751392) (lf 3293509)) (node (lf 26940786647049) (lf 14631420108) (lf 69826438291503) (lf 100065759117336))) (node (node (node (lf 891803995215036551) (lf 136353804124246) (lf 891803995215036551) (lf 891803995215036551)) (lf 106114751733905) (lf 5839151175) (lf 139104127525053)) (node (lf 12147925139) (lf 11658900736126696767532) (lf 139103053766869) (lf 3293463)) (node (lf 12953329809) (lf 46734143692805) (lf 56631493189671) (lf 3162451)) (node (lf 1417261) (lf 15906611405) (lf 62129856946257) (lf 1736788))) (node (node (lf 79791760605864921497911300) (lf 12282388627) (lf 136903762043081) (lf 140203773386943)) (node (lf 5838675975) (lf 16980091061) (lf 69825498701911) (lf 3227943)) (node (lf 99517145063557) (lf 47833655336967) (lf 15503794345) (lf 3309923)) (node (lf 15906218125) (lf 62128917192777) (lf 811059) (lf 131952670539816)))) (node (node (node (node (lf 1204359) (lf 139650191573046) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 8855446076609906966728) (lf 17114783927)) (node (lf 13758472325) (lf 1107989974220161190) (lf 8255152219) (lf 141304224555201)) (node (lf 1269787) (lf 140200686117047) (lf 53332622934048) (lf 3277117)) (node (lf 96218610196615) (lf 43985364631620) (lf 16175177901) (lf 109960827043856))) (node (node (node (lf 1105927) (lf 138551887888456) (lf 1105927) (lf 1105927)) (lf 91880723694654925561987088) (lf 50583239802948) (lf 16980598971)) (node (lf 7674638256168252850316) (lf 16845889723) (lf 53332555767885) (lf 3260675)) (node (lf 990895282853150860) (lf 106115691421873) (lf 9445746396616225063072) (lf 3227975)) (node (lf 26391030824968) (lf 7315529805) (lf 140203907735783) (lf 117657945423896))) (node (node (node (lf 40134925950983) (lf 131956428636256) (lf 40134925950983) (lf 40134925950983)) (lf 8855234388183685070992) (lf 999917878962176198) (lf 1139548160517701820)) (node (lf 12147957909) (lf 139101174472891) (lf 139103322218709) (lf 3211553)) (node (lf 123705863905425) (lf 1459212463857246212) (lf 56631426072614) (lf 3244381)) (node (lf 4094009381) (lf 16040730831) (lf 62129789829200) (lf 1966192))) (node (node (lf 110511187370119) (lf 32988906012708) (lf 136904298930389) (lf 9445881521099197104318)) (node (lf 1252030384833708038) (lf 35738356244535) (lf 1576329145188302934) (lf 3162411)) (node (lf 11611185285) (lf 1468229559387742214) (lf 2040009) (lf 3244397)) (node (lf 4228259887) (lf 12396644407632368042000) (lf 2023651) (lf 105565196386356)))) (node (node (node (node (lf 2483134469) (lf 123158187999296) (lf 2483134469) (lf 2483134469)) (lf 26941189333009) (lf 6107603027) (lf 2039929)) (node (lf 113809185431687) (lf 1107989974220161190) (lf 14967087323) (lf 141303419248833)) (node (lf 119859250946194) (lf 864796144299327662) (lf 141302345490649) (lf 3211583)) (node (lf 127005875364007) (lf 43985364615176) (lf 16980484301) (lf 126453501706256))) (node (node (node (lf 581639) (lf 126458065109076) (lf 581639) (lf 581639)) (lf 106114751783057) (lf 121510330785941) (lf 2072701)) (node (lf 417811) (lf 35738222026805) (lf 12839366271999406669900) (lf 3350935)) (node (lf 53330676293657) (lf 1153027620231151792) (lf 1941701) (lf 3195211)) (node (lf 385069) (lf 3984911095072614285324) (lf 132507191861423) (lf 136349643374616))) (node (node (node (lf 40133852209157) (lf 131956831289446) (lf 40133852209157) (lf 40133852209157)) (lf 3557187603) (lf 1108007568553951430) (lf 69826438225983)) (node (lf 117110136316053) (lf 106115557138605) (lf 16980386013) (lf 3326241)) (node (lf 29140078370853) (lf 14295834821) (lf 15503777959) (lf 3211615)) (node (lf 3984766962290204639244) (lf 13893165199) (lf 62129655382064) (lf 98967321215016))) (node (node (lf 110511187370117) (lf 103366241173668) (lf 136904298930377) (lf 141304359002353)) (node (lf 1253401) (lf 69823350956079) (lf 140202833862871) (lf 3309867)) (node (lf 30239724216359) (lf 118210990497927) (lf 16174882985) (lf 3244399)) (node (lf 7449468967) (lf 123709085573321) (lf 2056403) (lf 126455917625396)))) (node (node (node (node (lf 9463472261) (lf 138551351017536) (lf 9463472261) (lf 9463472261)) (lf 35737416605737) (lf 12470404365078758055954) (lf 8523849851)) (node (lf 44532435656713) (lf 8254890043) (lf 14967070875) (lf 9482770504547611443392)) (node (lf 12684894357) (lf 35738356260913) (lf 141302345474265) (lf 3350935)) (node (lf 1035923583082487942) (lf 22146662476) (lf 1957999) (lf 139647641436176))) (node (node (node (lf 13355786375) (lf 139652204838996) (lf 13355786375) (lf 13355786375)) (lf 97318390276241) (lf 990909030104334484) (lf 68727664902204)) (node (lf 945853788618653843) (lf 68723839311925) (lf 12839492374438441812044) (lf 3162391)) (node (lf 1297089473536073744) (lf 1153027620096835744) (lf 129757540286628) (lf 3342667)) (node (lf 1433773) (lf 14027432077) (lf 140203773255855) (lf 1474612))) (node (node (node (lf 40134926016521) (lf 138554572243056) (lf 40134926016521) (lf 40134926016521)) (lf 12282405043) (lf 119311441764505) (lf 69826371108926)) (node (lf 117110136283269) (lf 139101174472877) (lf 16980353229) (lf 3309861)) (node (lf 1315075283132653572) (lf 14295801989) (lf 2040039) (lf 3318163)) (node (lf 12684992677) (lf 1712209) (lf 1007715) (lf 116559507521576))) (node (node (lf 7379454313395251101828) (lf 103366241058964) (lf 9150593986187843240136) (lf 141304358969537)) (node (lf 119307280490633) (lf 96114251527134608856891438) (lf 1008928926708973774) (lf 3260721)) (node (lf 56628540153895) (lf 127008023044231) (lf 68727060930637) (lf 3252619)) (node (lf 11879702695) (lf 123709085556937) (lf 1728691) (lf 105565330604086))))) (node (node (node (node (node (lf 141838207991812) (lf 126456051843126) (lf 141838207991812) (lf 141838207991812)) (lf 11745419407) (lf 132506252353737) (lf 16712130743)) (node (lf 11611021453) (lf 4228309031) (lf 1794139) (lf 141304224751809)) (node (lf 118757524668552) (lf 106115691405495) (lf 53332689952801) (lf 3309875)) (node (lf 10847144907794660253702) (lf 40136939708425) (lf 1639371844329504812) (lf 1179664))) (node (node (node (lf 13221601413) (lf 126457259802696) (lf 13221601413) (lf 13221601413)) (lf 62126769446953) (lf 14430134419) (lf 13946306041455445753914)) (node (lf 6493974569610265067656) (lf 12685107355) (lf 53332555817045) (lf 3219847)) (node (lf 990895282853200020) (lf 35738289143840) (lf 9445746397716005191840) (lf 3342661)) (node (lf 26391030841380) (lf 1679437) (lf 1648379043718676526) (lf 105563317338136))) (node (node (node (lf 1122313) (lf 138552827412566) (lf 1122313) (lf 1122313)) (lf 132504104607913) (lf 6376054855) (lf 1153060609606910172)) (node (lf 14295408787) (lf 11658900734477227950124) (lf 14832853205) (lf 3326231)) (node (lf 15100813457) (lf 46734412128261) (lf 61029808136231) (lf 3277139)) (node (lf 3288703013) (lf 8707854109071898083468) (lf 62129856946225) (lf 1753174))) (node (node (lf 84122371432583) (lf 837769598330101906) (lf 119311441666201) (lf 9445881521099734106334)) (node (lf 5838921753) (lf 16980091053) (lf 69825364451415) (lf 3260711)) (node (lf 12148088997) (lf 56629748359175) (lf 2040049) (lf 3342691)) (node (lf 8707709976289488437388) (lf 53331750363153) (lf 679987) (lf 138549740404776)))) (node (node (node (node (lf 9798992004) (lf 109964048269376) (lf 9798992004) (lf 9798992004)) (lf 16040452239) (lf 8855378520966094717072) (lf 16577781975)) (node (lf 13758734477) (lf 135252682399922) (lf 6241869851) (lf 141303956250849)) (node (lf 155035032051730) (lf 140200686117039) (lf 53332622835744) (lf 3309885)) (node (lf 100616656707719) (lf 360328107062231048) (lf 139104396091597) (lf 116557896908816))) (node (node (node (lf 73735) (lf 139651399532616) (lf 73735) (lf 73735)) (lf 91882494582086001678942224) (lf 6174711890) (lf 17114816731)) (node (lf 7674638256168252850312) (lf 12550824091) (lf 68725987057749) (lf 3293443)) (node (lf 1318945) (lf 106115691421857) (lf 1859683) (lf 3293511)) (node (lf 11342766217) (lf 6241755205) (lf 132507192058063) (lf 123155503644696))) (node (node (node (lf 13745036271621) (lf 136354475212896) (lf 13745036271621) (lf 13745036271621)) (lf 1466419) (lf 1108007568621101266) (lf 1153060608667254972)) (node (lf 14295441557) (lf 12685107381) (lf 15101305045) (lf 3244321)) (node (lf 123708011454617) (lf 117111747322053) (lf 60480052314150) (lf 3277149)) (node (lf 7315234853) (lf 14027448463) (lf 62129789829168) (lf 2031736))) (node (node (lf 84122371432581) (lf 4026966066) (lf 123709622493337) (lf 9445881518900173848766)) (node (lf 1252047977019752454) (lf 69823350956091) (lf 123710025195735) (lf 3195179)) (node (lf 12148056197) (lf 118211393167559) (lf 2039977) (lf 3309933)) (node (lf 7449485359) (lf 12396716465226405969936) (lf 2023635) (lf 109963242962996)))) (node (node (node (node (lf 4630618117) (lf 126456722931776) (lf 4630618117) (lf 4630618117)) (lf 62125695688745) (lf 5704933395) (lf 17249018073)) (node (lf 113261375774854) (lf 1531963) (lf 14832853147) (lf 9482770506747171700960)) (node (lf 10805797013) (lf 1144019871287689390) (lf 123710025179297) (lf 3277119)) (node (lf 127005338427527) (lf 13490512009) (lf 16980484269) (lf 131951059927056))) (node (node (node (lf 4765048839) (lf 131955623329876) (lf 4765048839) (lf 4765048839)) (lf 132504104607919) (lf 990910679573217476) (lf 68727731888189)) (node (lf 679955) (lf 68723839311931) (lf 12839492374438441861204) (lf 3211529)) (node (lf 53330676293649) (lf 1153027620231151776) (lf 1941669) (lf 3244363)) (node (lf 483373) (lf 14027432133) (lf 140203773452495) (lf 138548666662936))) (node (node (node (lf 40134925950981) (lf 138553901154406) (lf 40134925950981) (lf 40134925950981)) (lf 3959873587) (lf 123709622509781) (lf 69827176546398)) (node (lf 12147925125) (lf 12953559221) (lf 139103053717709) (lf 3178789)) (node (lf 24741763391493) (lf 117111478853765) (lf 131407143297191) (lf 3244383)) (node (lf 11879686309) (lf 16040845519) (lf 17248952559) (lf 100066832859176))) (node (node (lf 92919001391241) (lf 103366241173652) (lf 123709622395033) (lf 141304359002337)) (node (lf 2214797321) (lf 69823216705591) (lf 140202833862863) (lf 3326251)) (node (lf 25841275035655) (lf 127008023109831) (lf 16711753897) (lf 3285391)) (node (lf 4228243471) (lf 132506252353743) (lf 2056371) (lf 131953475846196)))) (node (node (node (node (lf 10000343173) (lf 139650862661696) (lf 10000343173) (lf 10000343173)) (lf 26941055115281) (lf 14430150867) (lf 8389615707)) (node (lf 44533509529617) (lf 4228341811) (lf 14698569883) (lf 9482761497348356702400)) (node (lf 14832378005) (lf 35738356260897) (lf 123709890961569) (lf 3178821)) (node (lf 1384489) (lf 1695949) (lf 69826572574823) (lf 1245208))) (node (node (node (lf 11208351879) (lf 123159664394326) (lf 11208351879) (lf 11208351879)) (lf 106114751766673) (lf 990910679573102740) (lf 68727664771132)) (node (lf 10268876947) (lf 68723839311917) (lf 123709890978005) (lf 3211543)) (node (lf 10805780625) (lf 1613893) (lf 1892455) (lf 3178833)) (node (lf 1532077) (lf 14832738501) (lf 1080995317645164718) (lf 1490998))) (node (node (node (lf 40134926082057) (lf 139654083887216) (lf 40134926082057) (lf 40134926082057)) (lf 12550840499) (lf 123709622509769) (lf 141304358887615)) (node (lf 3691192339) (lf 16980123837) (lf 1826911) (lf 3326245)) (node (lf 1315079681447600132) (lf 954875284611965060) (lf 1892553) (lf 3162467)) (node (lf 11611185293) (lf 53331750395977) (lf 1007699) (lf 117659019165736))) (node (node (lf 7379454317793297612932) (lf 1499191) (lf 8265118743802991411352) (lf 141304358904033)) (node (lf 119307817394313) (lf 11732696719620923932726) (lf 1144037465621479630) (lf 3309873)) (node (lf 56627600613383) (lf 1035945575865450695) (lf 68727060930605) (lf 3187075)) (node (lf 12819243183) (lf 114912724066449) (lf 1126035161941164210) (lf 109963377180726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xa4a432c3630891 0x9f2145c28b0be2 0xa4e06b816905c2 0x9f2433c25d051d) (w 0x196a434c0d702ca 0x77c091486b8c3a 0x177c216486d83ba 0xc3c0e1486f8c76)) (q (w 0x177c32d43098612 0x1b403a800e90e3 0x21d61e1809090e7 0x9da43bc25104dd) (w 0x13ec225487985ae 0x5d4144487b8c16 0x1bc40ae81bb05f2 0x1aa435186ab0dae))) (q (q (w 0x196243ec0070d42 0x17d4333487f8b3e 0x162c32348818bde 0x452442c62b1107) (w 0x221e092812d054e 0x10e2444c0c7001d 0x191a445c6470bea 0x104c217488d8c52)) (q (w 0x2246305844e911f 0x113622685ef08a5 0x10ea229c4f306de 0x1ddc373489386ae) (w 0x2256339888c8dcf 0x225e3fb858b0ff1 0x226623d84791049 0x226442784771055)))) (q (q (q (w 0x1ea423a87ae9057 0x192a415c82b0f6a 0x10e2427c6290cf2 0x19cc40e489981aa) (w 0x1a1c40f489b8cfa 0x223244dc89b10c6 0x1f943f487e70b16 0x227e3c08734913b)) (q (w 0x192a450c14f0f91 0xb6442748a38c52 0x229e3418526914b 0x18a418685ad0cd1) (w 0x1f443e987cd0c22 0x1ed2454c7bf0f96 0x15c440748ab8ada 0xdcc22848ad8fb2))) (q (q (w 0x203c23b8814915f 0x20bc23b88529163 0x1f0c23b87c89167 0x22de3148648916b) (w 0x196a45cc3750899 0x19dc45148bb85e6 0x22fe0a087c0917b 0x1ef2460c6bf01d9)) (q (w 0x17c413b48c3819a 0x231e35f80ee918b 0xa22464c23b0385 0x10fa465c1f703e6) (w 0x101c29648cd869e 0x23461288270919f 0x234e252857b0c99 0x235641080d50fdd))))) (q (q (q (q (w 0x1b1246bc58b0c9d 0x35441e46b18d62 0x35441b46c58ff6 0x1d7439d48d98fee) (w 0x236e0dd839d0dea 0xa4246ec6050c31 0x181c30c48df831e 0x238e130827691c3)) (q (w 0x32400748e58192 0x23a61ba800e91cf 0x192a475c16104f9 0x1ad437b48ed85b2) (w 0x107c21c46f78376 0x23c6306828e91df 0x192a479c18f0515 0x18b40e148f585ca))) (q (q (w 0x23e6175832891ef 0x1fc2360c77d0d81 0x10e23f8c0cd019e 0x13641d248fb89b6) (w 0x1ad436348fd898e 0x70a47fc0ed0d8f 0x163c327490183ae 0x31c21f490389ba)) (q (w 0x9da482c34f09b2 0xc440e1490785ca 0x1fcc0a787ec9213 0x50c0a088149217) (w 0x243e0a187c8921b 0x22e2488c4130861 0x50c081491389de 0x245e311865a922b)))) (q (q (q (w 0x24662f785fd0521 0xa4248dc62b0945 0x13241d2491d8c1a 0x247e2f384308993) (w 0x186237ac6f50375 0x135447a49218c02 0x10a408984a29247 0x504066810a8227)) (q (w 0x249630982908853 0xcf2483c25d120d 0x208a493c14105be 0x239a1b8c37706e2) (w 0xd641d248e781ba 0x24ae1aa843a9253 0x24b606980c3001d 0xca2497c0790205))) (q (q (w 0x4bc1954931844e 0x24d630e863e9267 0x10da49bc2f30651 0x24ee1d2893986b2) (w 0xcca49ec2f30511 0x3a49fc20503fa 0x250e0658941817e 0x42a4a2c2bd1269)) (q (w 0x179c13749478196 0x24e626b89389293 0x252e1ce889f0ee5 0x178445d494d8b4e) (w 0x199a4a7c4e5127a 0x1743c249518c52 0x25563be86a892a7 0xd324abc0070de2)))))) (q (q (q (q (q (w 0xe7439986a30e3e 0xb4417181c292b3 0x1c4aa873685a3 0x640d44955873a) (w 0x1a9435388c092b7 0x94413646a7800e 0x257612e82789183 0xa224afc4e50891)) (q (w 0x224054496184a2 0xb4c17381c292c7 0x132626e84c885a7 0x1aca4b2c207012d) (w 0x98405e46b38d6a 0x35c062800e8d6b 0x1a8c38f834a92cf 0x25ae1ce873312d3))) (q (q (w 0x196a471c0c511c5 0x70a4b6c2eb0c36 0x35c483496f84c6 0x25ce209844892e3) (w 0x25824bac61d0c75 0x178c218497785e6 0x25ee31585fe92f3 0xcda4bec5950749)) (q (w 0x4d4286497f860e 0x260e15e863e9303 0x70a4c2c3e50a21 0xaf419549878c62) (w 0x89c0d54989826a 0x26361f283929317 0x39c3df498f80be 0x264e1b0898e9323)))) (q (q (q (w 0x143a4cac57f0c79 0x171c31e499787ca 0x266e1f5850e9333 0x1a4cec57b0c75) (w 0x10ba354c6ab0d52 0x7f419a46ab8bce 0x1aac138499f840a 0x268609a80f88d57)) (q (w 0x1dea4d1c2b30c7d 0xec431d49a58dee 0x26a63b48586934f 0x26ae1ce87330d46) (w 0x26b60ca896f051d 0x17fa4d7c25d04e9 0x70c4d68263055a 0x98400742ad832a))) (q (q (w 0x26ce12283329363 0x26c24abc9570375 0x26c613e827702de 0x14424dac16b135d) (w 0x178413749b787ce 0x260e4c182bd1373 0xe324ddc2bd10ed 0x1bc40dd49bd87ca)) (q (w 0x26fe2f282888de3 0x270621785df0c75 0x3e24e1c05f0721 0x1cdc1ce49c5825e) (w 0x271e16481c28e6f 0xb3e17082cf0385 0x10b44e4c5df0c7d 0x273648f82709397))))) (q (q (q (q (w 0x5724e7c1dd04ed 0x1a8435189d18dae 0x4d43e049d3800e 0x2ee05d826693ab) (w 0x99e1f283eb0f19 0x19324ebc0830259 0xcfc21849d98b2e 0x27762f0865a93b7)) (q (w 0x1a4efc4ad0859 0x38c351c6a30d42 0x1c4b486a093c3 0x25a627289728d43) (w 0x10b24f1c4af111d 0x137c28649e5867e 0x27a634387c093cf 0x1f4a4f5c71505f5))) (q (q (w 0x18a433449ed8ce6 0x27c607387c693df 0x7e42d382ef1349 0xe924f9c6570cb6) (w 0x143a4fac4d7098a 0x178431f49f789ca 0x139428549f984de 0x27f6127828e93f7)) (q (w 0x10da4ffc35d087d 0x13943f44a0186aa 0x9942ff4a038fbe 0x2242064a058846) (w 0x169a503c0a7015e 0x107c2274a09934a 0xac415785fe9417 0x15fc160863c941b)))) (q (q (q (w 0xe7444f8754941f 0xba2508c4ed113f 0xc4433842a7854e 0x66e0e086310336) (w 0xcaa174c1370f0d 0xf943e64a13844a 0x285e1f2850a942b 0x271a50cc4e50fa5)) (q (w 0x5bc13c49c785aa 0x28762d186569437 0x287e252812f0a51 0x9ca510c4f50f91) (w 0xcfc21f4a2382a6 0x289e2bd85ce944b 0x6aa514c41f0875 0x167c2e94a2b80be))) (q (q (w 0x192429b8274945b 0x18642f585f1145f 0xcf411f83089463 0x2372519c2d7066e) (w 0x75c13a48dd88c2 0x28d60ed86490bee 0x195a51bc3e90725 0x11b430c4a398b3e)) (q (w 0xc5c0df824a9477 0x6fc18b4a3d83fe 0xc2c0e14a3f837a 0x16e40e14a41860e) (w 0x80c0ec824c9487 0x2372522c33b066e 0x13cc2254a478d26 0x76416581c29493))))))) (q (q (q (q (q (q (w 0x112a525c33b066e 0x1142526c42509de 0x29463098a4f884e 0x294e19e81d704f9) (w 0x295602f80590f19 0x295e16582db0385 0x1c8252cc33f0a79 0x52419e47218f02)) (q (w 0x2976021829094b7 0x153252fc5a511b5 0x8140ce4a618bc6 0x29960be854e94c7) (w 0x298a533c03b0211 0x1144148828f14ba 0xcf41858a5694c7 0x295c4bf4a698676))) (q (q (w 0x29a412082370386 0x29ae2ee854892ff 0x29b626883fd0a59 0x14aa537c61d0cad) (w 0x13cc2954a7187ee 0x130c2934a7387ee 0x1d44a34a7589de 0x14e629c843a928f)) (q (w 0x167453bc3610ab1 0x42400f810494f3 0x29f6066827c94f7 0x17453fc3e90729) (w 0x2a0e0fe833a9503 0x70a542c5f704ed 0xcf4183830b0482 0xc1c0e14a87866e)))) (q (q (q (w 0x1834186828c9513 0x2a3622b8a0a9517 0x8600f802104f9 0x1922547c57b0a79) (w 0x7fc4804a918b16 0x9dc13e825f1203 0x35421d4a93867a 0x2a5e2cf8a6e952b)) (q (w 0x9e254cc5fb04e9 0x107c54a4a9b8bf6 0x2a761018668952b 0x1a54fc3bb0a59) (w 0x1741ca46b38d66 0x2a8e11b89c69543 0x2a0e1858a830519 0x271a552c1990521))) (q (q (w 0x2a9e19e833b0616 0x2aa642f82290f39 0x153a555c409015d 0xa9418b4aad86c6) (w 0x24261898908955f 0x19a4558c2090519 0x2ace30686290626 0x97443382050521)) (q (w 0x28b61f48a2c956b 0x2aba55bc61110cd 0x2062557c867156a 0x9e255cc6470b16) (w 0x13d444849cf939e 0x5cc175828a9577 0x2afe2cf85ce957b 0x1e5a560c59d0ce1))))) (q (q (q (q (w 0xa32561c227044a 0x7f41454ac585d6 0x2b264848866958f 0x2b2e2bd861b0c99) (w 0x9da0ebc1d70495 0x2b22557c25d155e 0x7843274ac98c1a 0x2b3e2cf8aac959b)) (q (w 0x2ace12e8ab305a1 0x2382568c9870cd1 0xfc0534ad38d26 0x15743d84ad58076) (w 0x2b661f4878495af 0x70a56dc4cd0871 0x27ba56ec2dd059a 0x19a256fcadd0406))) (q (q (w 0x2b1c19d4ae18bee 0x8a440c4ac78616 0x187432c4ae38f16 0x19ac2d9898695cb) (w 0x15f44b54ae78cde 0x2a9c5518a8695d3 0x2a9e2f9853c9547 0x2a4c19b4aeb8c8e)) (q (w 0x17ac3374a9385b2 0x9c43a466d8cda 0x21d601f89648cdf 0x219a229c45f08a5) (w 0xabc05d49658c0e 0xabe22e8a948177 0x28d243cc0cd10f1 0x18444d64a3585c6)))) (q (q (q (w 0xcc61988ade935b 0x1a156c6110559 0x1a9400346af8d5e 0x1e35680068d4b) (w 0x6ea356c6ed0375 0x1bcc0dd46ed8dde 0x1bbe382825a8377 0x96a379c70704b5)) (q (w 0x1ccc1ce425b8e06 0x1c1639a839c8e07 0xe72383c7390739 0x1cf41ce47338e76) (w 0x1cd63a3841c873b 0x14c220ec7450839 0x1d9c29847398ec6 0x1cf63b085308e77))) (q (q (w 0x14c23a2c7650a61 0x1e0c31345318ebe 0x1c4e3bf87128c4f 0x1b8235ec77f0d79) (w 0x1dfc39446e18efe 0x1ab63bf86ac8e53 0x1c0a12dc77f04b5 0x1dfc20e47038efe)) (q (w 0x14c63bf8530883b 0x1d2a36cc7810db1 0x1e043b547478f02 0x1a963c086a48e97) (w 0x1c12376c7810dd9 0x1e0439e47058f02 0x1ae63be86b88e7b 0x1b9236dc77d0db5)))))) (q (q (q (q (q (w 0x1df439146e58efa 0x1cb63be872c8e47 0x1ce2377c77d0ddd 0x1ddc37e47398efa) (w 0x1e3bb80068dfb 0x1c1a0ddc7770375 0x1d7436947078eee 0x1c963ae87248da7)) (q (w 0x1d0a397c75d0e5d 0x1d743a847438eba 0x1d6e3ae875a8ea3 0x1cca357c75d0d5d) (w 0x1c7438d47338eba 0x1b7e38e86de8e37 0x1c42375c71d0dd5 0x1c7436a47118e3a))) (q (q (w 0x1c0638e87008dab 0xcc238ec9ad0515 0x184c531432d865a 0x95412989568663) (w 0x9cc13781590ebb 0x13c427b83a48ebf 0x1d8e0f1864a8ec3 0x1d960b3826104f1)) (q (w 0x1fd23b3c90911e1 0xca23b5c7ef06c6 0x59413c47778456 0xfdc291477d84ba) (w 0xc3c19d477f89ee 0xcb656e832d0f03 0xcdc11a823f1511 0xc2c19d4783867a)))) (q (q (q (w 0x1e0c56e8235135b 0x2a2619f843c94c7 0x1962196c32d066d 0x186c2ac8a958b3a) (w 0x4d44c24adf8be6 0x7fc10580a695db 0x2bc6014827495df 0x2bce20b841512a9)) (q (w 0x9ba57ac3e50729 0x76c47b491f923e 0x255a47bc64f0c96 0x19aa57bc17902fe) (w 0x5cc0d34af98c52 0x8fc11a81c295f7 0x2bfe06f86a895fb 0x245a580c2eb0665))) (q (q (w 0xf8c1ce4b0389c6 0x2c143118656960b 0x2c262fa8450960f 0x234e28888d30ba9) (w 0xcaa585c2870355 0x1c3614b0d844e 0x1dbc2c446c381e6 0xec42194b0f8e66)) (q (w 0x2c4e253842c9623 0x2c5625384e30a19 0xc0a58bc60b15f1 0x1f4a17fc2ff0372) (w 0xe92181c7bf061a 0x18b43254b1989f2 0x1c360dd870c9637 0x5f42a642c7858e))))) (q (q (q (q (w 0x136c06d8438963b 0x2c861b7887a963f 0x2b2e2e68acb0cad 0x2be2591c5e10511) (w 0x15ec2e64b258cf2 0x1c6c31282fa964f 0x2cae1f185109653 0x173257fc0e315fd)) (q (w 0x5143c34b2d8b3e 0x1ab438482c2965f 0x2cce0dd87169663 0x2cde14c8b358602) (w 0x18fa59cc2eb0671 0x182c3384b3b8c42 0x7b40f78658967b 0x7b40f7865c967f))) (q (q (w 0x2d0e33c88b69683 0x7b40f58b23167d 0x1be635686f89647 0x1c0c39f4b458462) (w 0x2d2617b8288968f 0x2d2e30783730895 0x9da5a4c2571691 0x11642274b4d84ba)) (q (w 0x19d44a84b4f883e 0x2d4e33a8b1696a3 0x2d5614f86ef0de1 0xc3419a82d515cd) (w 0x17942a64b578d02 0x1c06380839c96b3 0x19025adc1ed0511 0xadc59d4b5d8392)))) (q (q (q (w 0x2d8601a854c96bf 0x2d825b1c05301f1 0xbac1444b618066 0x2d9e1cd83ee96cb) (w 0x202c3fe868b1011 0x9ec2fb864a96d3 0x2db6312865a96d7 0x19e440c4b6f85de)) (q (w 0x1a2c42f4b718cea 0x218a5b9cb71103e 0x2dcc42e881d0d02 0x2dd62d6866c96e7) (w 0x191a5bbc41f0879 0x17c1c94b798af6 0x2df6177832696f7 0x2d725bfc05f01f1))) (q (q (w 0x16b434f4b5d8396 0x219a5c0c66b0ce2 0x137c4354b838c26 0x2e1e3408338970b) (w 0x2e2620f80db0879 0x11325c5c2eb0cb5 0x19625c6c36109be 0x136c3e24b8f8c4a)) (q (w 0xb8c2c888b69723 0x2e5633a88a29727 0x21ba5cbc1730529 0x26aa5ccc3a9075a) (w 0x1dec2d34b9b83a6 0x2e7e30f863e973b 0x1bd25bec2b716f9 0x2e4a5d0c213043a)))))))) (q (q (q (q (q (q (q (w 0x9045734b938cea 0x1a04306830d16ae 0x2e8e38b830496af 0x11425d2c613089d) (w 0x11525d3c61306ea 0x2dbc46d4ba9883e 0x2eb620a842c9757 0x2ebe340830915cd)) (q (w 0x90411b830915a1 0x36c5a64ad18d02 0x5f40d44bb185ae 0x2ed6208842c9767) (w 0x2d2e22c841f1695 0xe925dbc3610899 0x18b432445af8b5e 0x2eee27187329773))) (q (q (w 0x13b25dec4e30e6d 0x105458944ed8912 0x107c22d84389627 0x2f0633988b6977f) (w 0x70a5e1c4af0a19 0x9e25e2c241046e 0x1cac1b64bc78bee 0x2f2e1b084549793)) (q (w 0x9f25e6c4af1015 0xdbc1d24bcf85ae 0x2f4e15f832a97a3 0x9da5eac3730899) (w 0x5f40d34af195e2 0x2f6610685be97af 0x1f2a58bcb1712a2 0x109c0074bdb8b3e)))) (q (q (q (w 0x2f7e044812c97bb 0x2f862c784d71119 0x2f8e06d82cf04ed 0x268a380c701045d) (w 0x12442f449a38c36 0x2f9e01b836897cb 0xd2c5f4c7250edd 0xa225f6c58717d7)) (q (w 0x1bc25f7c2f10302 0x1c40074bf195fe 0x62c146407180d2 0x2fd627c844a97e7) (w 0x1774338859d0a95 0x18f25fbc63f0c36 0x11a430c4bf9857a 0x1ab44d44bfb8c0a))) (q (q (w 0x4cc1f3850e9353 0x2ffe179832697fb 0x14aa600c1730515 0x1a1430c4c0387ea) (w 0x301e33d8920980b 0x294a604c06d001d 0x294e341830905aa 0x3012605c60d13dd)) (q (w 0x10fa606c4790c0e 0x76c1264c0f899a 0xc34306832c9823 0xcf4608864e865b) (w 0x2b745e289ac9823 0x2a92543ca87059a 0x2af432c4aa58c22 0x304e30e859f0a9e))))) (q (q (q (q (w 0xc3460acac71495 0x16b45684c178d06 0xf41c04c198c12 0x113c22884f31837) (w 0x301e23c8c06983b 0x41a490c67d1241 0x192260fc2910076 0x19e41964c218b2e)) (q (w 0x308e33c89ee865b 0x42a543c68b150d 0x1a1c30c4c2580de 0x30a648c8450984f) (w 0x2a3a615c3eb0ba9 0xf441c04a8f867e 0x109c228844f185b 0x167c32e4c2f8c0a))) (q (q (w 0x30ce18483369863 0xcca61ac23f0665 0x29844324c3785b6 0xbac145817314c3) (w 0x30ee1b1886b1873 0x193461ec53b0879 0x30fe13b85f70bfa 0x402620c5370c91)) (q (w 0x2ac2621c0cb00de 0x107c2284ab1841a 0x311e1aa843e988b 0x312616f84db109d) (w 0x312e07080e50d65 0x1b6c39b4c4d873a 0x314619f8436989f 0x2be2629c41f086d)))) (q (q (q (w 0x11ac5004c558c02 0x311e2358c469403 0x29fa62bc45711dd 0x7f40ce4c5980b6) (w 0x316e266864e83fb 0x298a62ec05b146d 0xb844da4a6382a2 0x12a4270850c98bf)) (q (w 0xafc5ae832a98c3 0x117c203852a98c7 0x1224248842e98cb 0x31a634588d698cf) (w 0xcf419b82ab1201 0x31b629985fe98d7 0x1962637c6930a4d 0x1a1c47649999332))) (q (q (w 0x2266237889898e3 0x101e203845f0a45 0xd5e06c8357087d 0x9f2639c40b0a51) (w 0x2344434c7582ce 0x13cc1fa852498ef 0x16c427b866c98f3 0x31f6307845098f7)) (q (w 0x249a63fc2df0c9d 0x183c4574c81848e 0x320e16f864a915f 0x31ac13e4c858cf2) (w 0x321e26d864c98d7 0x165c31482dd0c91 0x322e31489229913 0x32c096801d0205)))))) (q (q (q (q (q (w 0x32361fc852a803b 0x323e22783d108a1 0x113a648c14f0209 0x16543274c9388b6) (w 0x31563398c54992b 0x325e21c83bf0875 0x19aa64cc2250651 0x22ea158c2b10556)) (q (w 0x5242944c9b8c3a 0x327e179887e993b 0x1132650c4cb087d 0x107c6494ca386f2) (w 0x2f643354c938c0a 0x32963008bd98cce 0x326a4a7c17d129d 0x33c47d4ca789ca))) (q (q (w 0x32a620f845d11f7 0x113a655c089110d 0x193a656c5eb0bea 0x53c2934a9f953e) (w 0x133c6234caf8d1a 0x32ce1fe85249963 0x32d61fe83510731 0x31d265bc59f15c9)) (q (w 0x244c1d24cb985ae 0x108c21c491388a6 0x2ee62c58bb89977 0x328a65ec1ff0bb5) (w 0x32d44894ca389e6 0x24aa489c06d06ea 0x13bc48d4cb58846 0x32fe34688ec9237)))) (q (q (q (w 0x128a660c2f30649 0x19b2661c4f10c5e 0x191a662c3cb079a 0x1d41cc4cc78bea) (w 0x265615f89949993 0x174a665c425089d 0x109c4574ccd844e 0x33460668104999f)) (q (w 0x235a669c0890161 0xb945484cd585ca 0xf2c1cc4cd78c52 0x176a66cc44d00da) (w 0x3340934cc5998a 0x117447741278282 0xd5462948ef81aa 0x32d60618cb498a7))) (q (q (w 0x175266dc06d0211 0x337e3268cdd8af6 0xa52670c68911ad 0x19d43234ce38c26) (w 0x1862672c6290b16 0xc341454ce78ce6 0x33ae266843699d3 0x33b626686771119)) (q (w 0x9e2677c1910521 0xf46144cf181aa 0x282a679c6130076 0x30413c4a0b8c26) (w 0x1ec0844cf582ce 0x62267cc47719ef 0x59c4ae4cfb8dca 0x113c1be8bdc99fb))))) (q (q (q (q (w 0x9d25eec60f089a 0x232267fc16704be 0x184414648c98466 0xecc244839c9a03) (w 0xbdc17c88da9a07 0x15340fa81849a0b 0x3dc2874d078a92 0x36c13c4d098726)) (q (w 0x4d43cf4d0b84ba 0xb7c345864e9a1b 0x272e25789ca9a1f 0x246a688c2bd0b11) (w 0xe9248dc4c1084a 0x302a1fec3f507fa 0xa940e14c0b9212 0x78e325864703c6))) (q (q (w 0x2fd23aec75d04dd 0x18fa5fac60b084a 0x1e423e4d138582 0x1a9a68ac101020a) (w 0x9cc12882550032 0x118c2264d1784de 0x16662cc853c9a33 0x346e2f982df0c91)) (q (w 0x347637a80eb0d5d 0x16fa68fc1cf0c81 0x9b2690c20f07b2 0x2a0a691c2c11a3e) (w 0x46c0554a838bee 0x129449a40ab815e 0x34964e78ac88237 0x1dd2693c4f51a31)))) (q (q (q (w 0x16407c47758e5a 0x33ce67981089a53 0x24aa695c5fd04f1 0x27ba696c41f08b2) (w 0x1932697c5ad0c12 0xcac252857b0566 0xfac09b85110baa 0xec41c64d318456)) (q (w 0x34d62fa84549a67 0xb541844d378ce2 0x18742728a389a73 0x187427286569a77) (w 0x34fe2c3863c9a7b 0x142a164c2c919fd 0x4bc4f34cff870a 0x24ae238892a93cf))) (q (q (w 0x233a6a0c06b0201 0x1a2444148cf88ee 0x351616f83369a87 0x414080807b08f9) (w 0x35262568b2a9a8f 0x192a6a5c6751521 0xf2c2964d4d89b6 0x353e31185e88797)) (q (w 0x26026a8c3ab0975 0x12bc4fc498189ca 0x22be23388ae9aa7 0x14aa54fc4d1153d) (w 0x19aa6aac14d0816 0x19e46444d578c36 0x34be33a8d2e9913 0x314a673c60119cd))))))) (q (q (q (q (q (q (w 0x11c465a4c5388b2 0x333e2338cce996b 0x31e23bfc67f0efd 0x184c46f4c7988be) (w 0x335e33a8cd691bf 0x2212093c2d7024d 0x184c6144885898a 0x30be0068c2e9853)) (q (w 0x2c5a489c4671225 0x1a345314b178c16 0x35660a08c1694c7 0x2b7a688c1cd1a21) (w 0x52460b4adf8bd6 0x2e063048b80982f 0x2e6267ac26119e9 0x13944324b998966))) (q (q (w 0x129c256839c9ab7 0x357e26a8cd49abb 0x193c5b585f51879 0xb9426d8b6b8c96) (w 0x254c3d44c3d81b6 0xa64378495394aa 0x1acc39d85e89ac3 0xd941b180e90506)) (q (w 0x6a2141c44910d6 0x25426b1c17f0092 0x19fc6394d658cee 0x359e1e0864e98e7) (w 0x35a614c829b0511 0x7b44dfc9bf0a95 0xd8c2a44d6b83de 0xe342088a889adb)))) (q (q (q (w 0x118c6aa4a898892 0x178c2174d5589ea 0x35c607089549adf 0x35ce382875509d5) (w 0x35d6305842508a9 0x35de25989a70859 0x57a6bcc1f50b55 0x1b5c0af4d7b838e)) (q (w 0x11bc0a7810a9afb 0x360650c87c69aff 0x156267accf5001d 0x20a2521c6091486) (w 0x149a6c1c3eb07ce 0x19cc4a843cb8796 0x10cc1a28af29b0b 0x361e31c857d085e))) (q (q (w 0x362630584f508a9 0x362e20084d30a51 0x363624584910a15 0x363e0f581f50ba5) (w 0x2c3a6c8c45719d5 0x364e2e685d30396 0x18fa39ac4910e69 0xcc0774d95857e)) (q (w 0x10c2264d978512 0x366e01e844c9b33 0x293630783731499 0x367631184e70cad) (w 0x236a6cfc73106d5 0x94c1374da189ce 0x100c1fc83a49b47 0x143c1d5850c9b4b))))) (q (q (q (q (w 0x1ed422e88449b4f 0x116c23987ac908b 0x11a43d54845908a 0x1ba40c34da99062) (w 0x1c1c3a74dab8d5e 0x13fa6d7cd511b5b 0xd9c2a64db1892a 0x18544228da89b67)) (q (w 0x36a61f28822908b 0x4aa6dac56d104d 0x2c0148025022a 0x4fc03b81088257) (w 0x1bc437281849b6f 0x36ee3008d849b73 0x174a6dec4611809 0x139432e4dbf87ca))) (q (q (w 0xcac1768ba09b83 0x295c52d4dc3864e 0x37160a2833894b7 0xc226e3c5e50a95) (w 0xbe44b04dc99912 0x109c5d24dcb8302 0x12bc32687b69b9b 0xefc6b34dcf894a)) (q (w 0x37462fb86469acf 0x2b663d98ad90f51 0x374e0a784630a59 0xa3a6eacd9b0205) (w 0x12d26ebc5fd0bde 0x123c6ecc7030e92 0x2bf404280a6891f 0x6ec5d1408580de)))) (q (q (q (w 0x24be233892e9747 0x169a6edc4e10e6d 0x62c4b74ddd83de 0x286a4b7c28b0ece) (w 0x24243384ddf81a2 0x378e1a089549bc3 0x10fa677c61119dd 0x5cc53b4de588e2)) (q (w 0x37a60b985589bcf 0xdaa6f5cd8110d5 0x1cda6f6c7370e5a 0x150c1444def8e72) (w 0x37ce0be89609be3 0xfb252cc15314b1 0x2edc2a74df5968e 0x37e62bf88da9bef))) (q (q (w 0x35fa6fdc17d0355 0xd8c1c64d7f81a6 0x37fe30486689bfb 0x367a700c0590355) (w 0x106c2f44d9f8d66 0x381639c85e89c07 0x308a703c0cb0201 0x250c0814c238c12)) (q (w 0x133c2944e09827e 0x38364ee82889c17 0x113a6c8c41f1b21 0x73437649199232) (w 0xaec37b4e0f8dc6 0x21c44324e11856a 0x385625789829c27 0x24f270bc1350651)))))) (q (q (q (q (q (w 0x1cc270cc17d16b2 0x231a70dc3690d66 0x5640d648c78d4a 0x29861b18a609c3b) (w 0x387e30f84ab0c75 0x2d660be8b590511 0x3832710c5f104e9 0x17c0d64e2389be)) (q (w 0x38642238e0c9c4b 0xe02713c17d05e6 0x168446d4e298086 0x38b630e863c9c57) (w 0x34261f283631a11 0x32da717c4e5132d 0x264c2254e3185e6 0x38d60be8ace9c67))) (q (q (w 0x38de43285e31ad9 0x4124fdc3e513f5 0x19c0844e39819e 0x38f6208842e9c77) (w 0x14f271fc0410701 0xa40b84e4182a6 0x5c62728c3a8053 0xdb261dc25304d9)) (q (w 0x95c1444e438e5a 0x2d265a48b449c8b 0x1b0a5d6c4ab1759 0x151c0d44e4784aa) (w 0x2d1e5a383f09c93 0xf7c1ca83af0a21 0x39361778b8e9c97 0xfb2700c1f11c01)))) (q (q (q (w 0x17c1ca4e4f80b2 0x394e20485249ca3 0x1aa272ac1f10355 0xc9272bc6f102f6) (w 0x122431d4e59844e 0x12a45824e5b8c3e 0x18f272ec50d0a1e 0x236c72fc6210572)) (q (w 0x398e175866c9cc3 0x1bc2732c3ad0b11 0x72446d4e678b46 0x39ae2bf8d049cd3) (w 0x39b615f82230649 0x39be2e981cb0b99 0x144235cc6b90de1 0x86c46d4e71895a))) (q (q (w 0xeac2ea4e73856a 0x39de17583269ceb 0x15f431d83ab0b99 0xbd417786f49cf3) (w 0x29ae535887e9cf7 0x363a73ec4131aed 0x8c21f4e7f87d2 0x1a3426a8c7e8047)) (q (w 0x3a0e0668d469d03 0x28e4742c5dd0a95 0x5f45304e878b3e 0x3a2e07586a89d13) (w 0x3a360f881f90a95 0x36ca747c0d3020d 0x6841364e9182fe 0x1752749c32512c2))))) (q (q (q (q (w 0x119c67b4e9583a6 0x38e60a08e389d2f 0x326274cc5fd08a9 0x640d64c99826e) (w 0x3a7633b8af89d37 0x17a274fc02f0355 0x1d3c25c4ea1891a 0xdac224474f8e0e)) (q (w 0x39ec6ee8b8e9d47 0x3a9e2558b9e9d4b 0x2e543268b271031 0x3952593c81f0c52) (w 0xa7c3794ea99682 0x6b40f581889d57 0x134c1d24ead8352 0x312c6ae4eaf8986))) (q (q (w 0x12e2758c413085e 0x2ca432e4eb38e92 0x1bca75acd5d0cae 0x3ab42f4815f036e) (w 0x313437186dd091a 0x1a94357873b00be 0x3840738c4b0d42 0x357a75bc3af01ca)) (q (w 0x214c42f8d5f8d12 0x3aee45e87c89d73 0x335c4064eb99d72 0xb9475c4ebd9012) (w 0x151c11383210cba 0x2d8c0d481ad026a 0xd8c35080130032 0x3afe397836a9d73)))) (q (q (q (w 0x3b0600c8ead0dd2 0x3b0e75b83450026 0x104c22482691d72 0x129407280e101ce) (w 0x188469f4eb9875e 0x1c0c46d87691a7f 0x8743e88ec58956 0x6b41918179044e)) (q (w 0x4c00c8b630352 0x3b1e1d783630d42 0x3b0a764c6210c79 0x10c43e08eb91d8e) (w 0x104c2248269085e 0x3ae607280e101ce 0x57c0d581b50311 0x1f22763cead1af6))) (q (q (w 0xb6419e8ecb8d1a 0x22943e9831b1d6a 0x5e42a38211094a 0x2d8c0d481ad025e) (w 0xd8c35080130032 0x112407280e101ce 0x104c2178431075e 0x39407382691d86)) (q (w 0x104c21784310892 0x3adc1b186a09d6b 0xebc22480e501c2 0xc0c16b83329d6f) (w 0x3ab2761c7d114de 0x3b0c2a3839d0dd6 0x4bc10887d10956 0x645b181a9035a))))))))) (q (q (q (q (q (q (q (q (w 0xebc75a8eb70026 0x39c134842f0862 0x3ad6209844901ca 0x3ae2761c6831009) (w 0x18d43a74eb59d6a 0x3b362a185e89d73 0x3ace3818ec51d65 0x1f041918227043a)) (q (w 0x364a767c1eb0a0a 0x3b3c0d44ed18b3e 0x2d8c0098019035a 0x10c463383af189a) (w 0x3b3e75a8413085e 0xa6414d8ecd15c9 0x87c30e88db1d66 0x3ab409e84eb0452))) (q (q (w 0x1c1c37586d50eb2 0x7ac2828413073a 0x3ae43e881ad0352 0x2d8c767831b0a0a) (w 0x39c62680130032 0xebc0728eb518ce 0x87e209842f0862 0x1f22383c2b71a7d)) (q (w 0xbcc32c47598292 0x3ad631385e89a7f 0x1abc37186dd1d8d 0x35ec0d54eb98d4a) (w 0x7340d64d7b8352 0x4c1c386a09d9b 0x3b4e00980f89d9f 0x10c42178eb10a0a)))) (q (q (q (w 0x87c3dd4eb18826 0x3b5611585d4843f 0x2e8451581f10649 0x94c13586f50f82) (w 0x1d4c25c848d0bd2 0x55435787451896 0x1b8c35083631d5a 0x3940708ecf0d4a)) (q (w 0x3adc07383af0892 0x3b5e2098431085e 0x3b5c76cc4ab1899 0x104c2178431075e) (w 0x1c3638682c49daf 0x151c32e4edb8392 0xc8c13987bc9dbb 0x645b181ad0f82))) (q (q (w 0x104c2188ed70026 0x7cc0504ed7843e 0x94c37a82150356 0x20409e848d0bd2) (w 0x1d1475681550972 0x1a8407c8363070a 0xc6c0738eb71d9e 0x1b3462587530d5e)) (q (w 0x1a8c35d86a50dc6 0xebc072844901c2 0x3b64209842f0862 0x104c2178431075e) (w 0x2860fc82fa8103 0x9c413982531db5 0x3ab20f9c31b0f7a 0xb0446d46bb8a8e))))) (q (q (q (q (w 0x1ef4138827304a6 0x6b40f581f30956 0x10c41d780190352 0x3b5c0408053085e) (w 0x3132040c21f0826 0x10bc21883af18ce 0x1bca0f9c0810826 0x39f41ce46f38d5e)) (q (w 0x1ef275bc4e70c3a 0x7ac46d4ed7843e 0x72476cc1a9035a 0x3b5c138827304a6) (w 0x319c1d78019035a 0x7cc029842f0862 0x1aea040c4130102 0x6a41ce8d930dd6))) (q (q (w 0x7240f5870c83e7 0x9cc0d481ad04a6 0x4d4626801904e2 0x12b42578ecf01f2) (w 0x1ef42178431094e 0x104c22480e101ca 0x20610f80811d62 0x39ec32d848d0739)) (q (w 0x162c207421f8d5e 0x7e446d440f953e 0x1eea35dca6f10d6 0x1a244674ed78102) (w 0x1f4c33b8c8a919f 0x664060800e9917 0x2d34308829115e2 0x15042f44edb84ba)))) (q (q (q (w 0x3b7e2468d9d06d6 0x1ca43a68ee18972 0xd2c05a871f0e46 0x112401a83af0d42) (w 0x3b8e36f873a8e9b 0x1cdc36b86e51d8d 0x3a47634ee58e06 0xe7436f86eb0d66)) (q (w 0xe92773c38706c6 0xa0c7634ee989e2 0x18744b5838706c6 0xa0e1ce86eb0dbe) (w 0x4c00c8e491bd9 0x12ac5378283068a 0x241e06689069dd7 0x3bb62f482851af5))) (q (q (w 0x1cec36b86eb1d8d 0xd8c2f48eef8a62 0x1a9c3a680b5070e 0x3bc622480351176) (w 0x3bc42468ee70e99 0x1f042248035075e 0x3b7440b474d8826 0xa2c14882eb0c22)) (q (w 0x205a76ec17304ba 0x3b743fe817d0abe 0x104c22487ed101e 0x1bbc76f88da9dbb) (w 0x389c1b546ef8de2 0x8745d0872f0dde 0x6a40f58edd16de 0xd140098019035a)))))) (q (q (q (q (q (w 0xd41d7874d0006 0xebc77584130892 0x1bbe2098449006a 0x12943e982e51179) (w 0x1f4464587bc8e9b 0x12347724c8b8f92 0x3ae405a8eef0bd2 0x1b742468eec9d73)) (q (w 0x1ac40764edd8e76 0x17a439787449dcb 0x212a773c48d06d6 0x3bb64128eeb8abe) (w 0x3492645c6ef1915 0x207c3fe80cd04ba 0xebc4b54d258fda 0x236c15b8eb29ddf))) (q (q (w 0xadc7644eb38956 0x1d2c38386ec9d93 0x8741138eb28e0f 0x640d681a903d6) (w 0x3ae2759c3af0026 0x3acc777838706c6 0xd41d784131a4a 0x256c3504d258956)) (q (w 0x256e767836302fa 0x37b4759c34512a9 0x12ac69280e912b6 0x10c41d786ef1916) (w 0x104c2248035085e 0x35ea377ced70f3e 0x1c9c2f486df0a8a 0x25ac1a580b5091a)))) (q (q (q (w 0x151601a83af0d42 0xb644e38ac71015 0x1a5442e4c8b867a 0x322e0a78c8b0d1a) (w 0x214442682d918d1 0x8a41f64c699916 0x1fda0f9c1ad03e6 0x1fbc3fc890b119e)) (q (w 0x1cfc0f98c690fe6 0x8442a38d9d0e06 0x151400c81ad0352 0xc6c01a83af094a) (w 0x7ce209844906c6 0x12342f485411b39 0x4c767896b016a 0xd41d7836303e6))) (q (q (w 0x3b1a0f9c4130892 0x1c7c39386e10dbe 0x3ae22a2cec10696 0xebc2098545068a) (w 0x3b6c4254545806a 0x1f4465f82d9100a 0x14c42f4861b0f7a 0x3b3c1a580b50e3e)) (q (w 0x7cc2a28013070e 0x112401a83af094a 0x3b9c6f641f38826 0x1a8400c81a9050a) (w 0xd4074895b1d9e 0x1abc76e4545875e 0x104c1a28eb30d66 0xd4074895b1d9e))))) (q (q (q (q (w 0x7cc2a286e1875e 0x214a0f9c4130892 0x1f443de88a50e9a 0x1a3419e4545894a) (w 0x7cc2a2473f85b2 0x64724836a83e7 0x1cdc141872d068a 0x104c224803514de)) (q (w 0x2d34761880c8507 0x33409382d718d6 0x1faa2a2c31b121a 0x15143f987fb182e) (w 0x1d364598cd08a8b 0x1a0c19e8d390675 0x1ef4776814f0e9a 0x1a8400c81ad0422))) (q (q (w 0x151407486e112b6 0xd41d784a50506 0x7cc25584130892 0x4c1c3896a8507) (w 0x1bbc0f984ab0506 0x10c41d78ed70f3e 0x7ce2098449085e 0x1a7210fc6b3043d)) (q (w 0x12946e788f50bb2 0x12bc3db82e50a02 0x15160bc88da8507 0x20322ecccfb0de1) (w 0xb9459346ef920e 0xa742f4474d903a 0x1b1c00180ec9167 0x22ec485cd5d12d6)))) (q (q (q (w 0xd41d782830c36 0x2c9e32887a7094e 0xd141c386e11d71 0xd41d7841310ca) (w 0x3a44ad8dec8dc3 0x129c1d7890a92b7 0x2d360098e9a9217 0x256c485c0351215)) (q (w 0xd41d78ed70dc2 0x1b8625384130892 0x21e24adc30d051d 0x18a46424c1784ba) (w 0x10c437081f298d3 0x30c20f9c413085e 0xa3a370ce87157a 0x32162f5861b1716))) (q (q (w 0x2e82645ca41051d 0x19dc4914cfb9dca 0x34e612e891c9a4b 0x1ee20a6c14d0f0d) (w 0x19d447a46ef8dde 0x1a9a47ac6290f66 0x104c2248dcf806a 0x3a6e76b879e9c93)) (q (w 0x9ca39fc14f0e7d 0x277275cc1550576 0x9c413981ad063a 0xebc10f80130032) (w 0x9ca760c4311d72 0xe72761c1550392 0x6b2763c65b0c46 0x36744b54edb8396))))))) (q (q (q (q (q (q (w 0x3b1a76ec3630b3e 0x3b96109831d0dee 0x196c776c6230e9d 0xd8c0c481aa9ddf) (w 0x1c94372834b070e 0x3bbc17a8e7b0de2 0x1f04772cb6f1dca 0x954138826f02aa)) (q (w 0x18d422480351c92 0x104c2178431075e 0x3acc17b89169de3 0x23440aa86a110fa) (w 0x112401a825101d2 0x104c2178431075e 0x3ab2778cef1122f 0x1bc440c86e51472))) (q (q (w 0xacc0e481eb19c2 0x6a440a85e104a6 0x23441388273035a 0xc0ac80131d82) (w 0x10bc21884a51de2 0x7cc2098449006a 0x56448b4ef19dae 0x17dc645491791a2)) (q (w 0x165c32588090bd6 0x3bce346864f19c2 0x287432d87391ac1 0x3b74325861b0bd2) (w 0x9bc0aa82b31de6 0x1124724825504e2 0x10c41d784a50d1a 0x62250ec413085e)))) (q (q (q (w 0x1bb477986e31472 0x94c15981c903d6 0x9cc0d681a90bc2 0x28740ac801304e2) (w 0x12942188449006a 0x287648b8413085e 0x35861c383631d59 0x21f2779c2f716d9)) (q (w 0x192a43ec25102aa 0x3b5c50e4ef58c36 0x14f250ec1f31de2 0x28743e44ef18b2e) (w 0xd4772881c943b 0x10bc21883af0892 0x1aea772c26f0826 0x3b9477bc4ab0572))) (q (q (w 0x554724825504de 0x10bc21883af02b2 0xb0435d4ee58826 0x94c760881d0956) (w 0x3b94138827304aa 0x10c41d78449006a 0x1f4235dc413085e 0xebc12a826f1dee)) (q (w 0x3b96209842f0862 0x3ab42a38a6f0589 0x1bc435686e50e12 0x6b412981eb1d86) (w 0x4c13882730352 0x10c4224803502b2 0x5547724ef78826 0x3bdc724825504e2))))) (q (q (q (q (w 0x7cc48b86bb0636 0x3aaa35dced7143a 0x3ab250ec9dd0e66 0x6a437885450dca) (w 0x3aae432896a8a8b 0x3b9631282990cb5 0x6ac73d81f50cb9 0x1c441c38b41058a)) (q (w 0x35746f6873311b6 0x3b9425784ad094e 0x392412a826f1d56 0x112401a815902aa) (w 0x10bc25684a70862 0x3bdc7244eab8826 0x3aac13882551d82 0x104c2248035085e))) (q (q (w 0x1aec76b81f3122e 0x245e45e884c8d77 0x2bac2c5885f05a6 0x7d42e84e49867e) (w 0x1a822e8c2170356 0x5643534d619ac2 0x33ec0d64eab806a 0x9c41298dcf0026)) (q (w 0x256a67dc0351d56 0x202c40e895b8c1a 0x17445b98e4910c6 0x93c12986f103d2) (w 0x123425585e90b12 0xd8c75983850e8a 0x1abc76786a10ee2 0x5640aa86b30d52)))) (q (q (q (w 0xebc252841302a6 0x1a943718d609b9f 0xd42178431075e 0xb126b0c4130892) (w 0x1ab42a287090956 0x6a40d68ec303d6 0x9cc1298d610026 0xebc67d8dcf04e2)) (q (w 0x112401a842f0862 0x19dc42645458826 0xe142ea8e4910be 0x173c48b885e8e13) (w 0x162c3848ee70a82 0xcfc252853d0af6 0x104c24685e90a5e 0xaf415981530fa2))) (q (q (w 0x1d3a384c21303d2 0xd8c1a54917875e 0x17a437887390e46 0xaf448b848d0e12) (w 0x5541d78413056a 0x33ee1b18dee8e13 0x245c31b85e912d6 0x213c3e94d61875e)) (q (w 0x358425587d10f82 0x373e15984a50826 0x392667d87331d69 0x373a755c7450bd1) (w 0x954138826f0e12 0x10bc21885450006 0x7cc2098449006a 0xa522a2c6bb1dae)))))) (q (q (q (q (q (w 0xb7c3fe47098c1a 0x88410b86f09b9f 0x3b061d985889d6b 0x3b0e25984ab0e6d) (w 0x30ea773c4d51049 0x1bac0c44c3b8572 0x3a8277bc363073a 0x10c41d78eb30e8a)) (q (w 0xd8c2098251085e 0x10c41d786a09df3 0x13543e84efb885e 0x3bfe0ac88d09dfb) (w 0x1abc2098ef91df5 0xec43204ef99dfe 0x3ac0748ef89e03 0xa2415085e89df3))) (q (q (w 0x3c162f0863a9e07 0x15142248ef903e5 0x33fc21645458826 0x3924459826e99ff) (w 0x104c67d8eb304aa 0x104c25384ad0862 0x112401a8cff1c93 0x12bc67f4f078826)) (q (w 0x33fe20984491e0e 0x3be4209890b0891 0x10c467f84130892 0x1514209842f0826) (w 0x7ce0f98ed70d76 0x217c2a2c14112fd 0x2be235dc7b9101a 0x20242cb860d1212)))) (q (q (q (w 0x242e31488830c8e 0x242c67fc6750f99 0x129426f87d11217 0x2baa77cc413085e) (w 0x1a24511c2b31446 0x235a783c58b19c2 0x3902511c58b1446 0x95432682710be6)) (q (w 0x129468b80ed0566 0xe4c1a54e41867e 0x111c7208001005e 0x376c3608723075e) (w 0x162c78388530a06 0xcfc77c886310be 0x10bc21884a5075e 0xd947594e418826))) (q (q (w 0x39040f94eb38682 0xbc0d44e419dae 0x245c2184ef98066 0x13942738f07885e) (w 0x39062098e4103e6 0x3c26344868b1029 0x1d3a687c58b1a1d 0xebc58785d50a06)) (q (w 0x10bc2188c671d72 0xec42ea4f0b844e 0x1d3c1d98e749e1b 0x3c341ce4e758912) (w 0x104c7854f0d960a 0x2c92785ce4103e6 0x214a787c60d061a 0x3c463e086790d1a))))) (q (q (q (q (w 0x18346e784d51145 0x53c6a24dcf964a 0x1f241818dcf0f72 0x35644284d458f82) (w 0x218c40e87b71016 0x35647888d449ab3 0x19e43e04d4589be 0x18343df4d599b02)) (q (w 0x1f041818b251b9f 0x35143e884df1b02 0x3c2c0f98ed70882 0x3acc0268392964b) (w 0x1ce42f482550d66 0xd146c986530b3e 0x32bc29488b507ba 0xe7426f84130f92))) (q (q (w 0x139445084e70e6e 0x1f026a2c7c10f3e 0x12941d78d451d96 0x3b5c209842f0862) (w 0x2c940f984e51e16 0x1a8a592c7d11c82 0xebc25c874901d2 0x351607486a88973)) (q (w 0x319c1d784b91bb6 0x3ac77f842f0862 0x19542a744b98826 0x37fa720c17d1be6) (w 0x12e40f94dff8b5a 0x95435344b9964a 0x13ac52f854e964b 0x236c39c875502f2)))) (q (q (q (w 0x17a4765c7370e0a 0x55415c86371ac2 0x2c94138826f1ac3 0x319c21784b3095e) (w 0xfc2592c4130862 0xe4c0d58217042a 0xd94026874102ee 0x3c2e4b5870511b6)) (q (w 0x3c4e77c815504a6 0x3c4c13782b91e15 0x12bc5928ef902aa 0x10c4633842f0966) (w 0xb0476c4b258826 0x4c138827304a6 0x319c2598b2502b2 0x2c96209842f0862))) (q (q (w 0x3b66306830d0cd5 0x3be61b2804d0721 0x12cc10982271d89 0xc9473d84ea9d8b) (w 0x1ccc38287551d8a 0x13ae2598489095e 0x12e40f98ed71649 0x12bc2598d608eab)) (q (w 0x10c44688c6704de 0x104c1288eff085e 0x12e63aa84b903e6 0x1f323aac0b50d65) (w 0x167c7554b258d12 0x1c9436e46538ca6 0x35ea6b0c34b0e4b 0x25ac36e804d0066)))))))) (q (q (q (q (q (q (q (w 0x202236ec0010e66 0x1e7a755c8050d12 0x1f443de87bf120e 0x2e82762c4b91dae) (w 0x6b410e82271d4a 0x1de435980190026 0x3a436e8733073a 0x2ae2752cd731c4e)) (q (w 0xa140d44ab991da 0x17a435980190026 0x3c2e209874501d2 0x1acc00c80130351) (w 0x1cfc40c4f1381d2 0x2ae478487b3109a 0x4c0d682110442 0x18943598da10032))) (q (q (w 0x5f478580e90c36 0x1ccc1ce8f1302ea 0x1ef47528d730dba 0x10c41d784a518ce) (w 0x2ae63e88413085e 0x214c40f814f1525 0xcda752cf110f72 0x2172529c14f14a6)) (q (w 0x89c2ea4f158ab6 0x17945b2866c9e2f 0x5f4532854d0b3a 0x134426083a49e33) (w 0x2ae655c8ec49e37 0x3c7676b81f30972 0x1ef2752cea50ff5 0x95c2f44f1f914a)))) (q (q (q (w 0x67c31a8f1c9e43 0x3c0e12b8f029e47 0x22945b98cd510bd 0x1ef431a874d1b26) (w 0x1de4789817d1af2 0x12b439986dd1aba 0x10bc21884a50a06 0x18d476284b90826)) (q (w 0x7cc79184e109ca 0x95c459474d833e 0xca414085e899ab 0x3c4c66a8ba10c4e) (w 0x1ccc36e87451b86 0x10c428284ad1aba 0x3b1425c8413085e 0x7cc27084e50c6a))) (q (q (w 0x189e791874d033e 0x10c42568f130739 0x189c0be80eb085e 0x18d47628f2309c2) (w 0x189e0cf81f30826 0x17342d582170ba9 0x212c2ad884c8e9b 0x3c962ad87b09e47)) (q (w 0x256a790c6211e41 0x305c3df4f2784ba 0x3c4c0be8f0a982f 0x3ca610883329e17) (w 0x12cc0f98c671ae5 0x67c209842f13c6 0x3cb631387d11e57 0x305e3de8c170f3d))))) (q (q (q (q (w 0x3adc39986dd1e15 0x67c0f984e70972 0x305c785c4b30c3a 0x204209888f0862) (w 0x67c79687c10972 0x20479684e51572 0x2ae60cf84b903e6 0x89c07687070d7d)) (q (w 0x69a383c213043a 0x38143784c17850e 0x4c38381ac9e5b 0x10c436e80030032) (w 0x2ae4633842f0966 0x67c04081f30972 0xafc76547078826 0x17409d4ecb856e))) (q (q (w 0x8740e7832b035a 0x33ec76584eb0c7a 0x25ac36a87550bd2 0x1c1c795861d1d6e) (w 0x10c404084b90dba 0x12cc4f181f318ce 0x67c55c8413085e 0x4ee17886f48103)) (q (w 0x319c2188f0b1ae5 0x104c21784b313c6 0x2060cf81f30102 0x35e442b8d931e29) (w 0x13ae399877902fa 0x13ac21886dd1e25 0x223c28184ad1aba 0x3b1478e84e509c2)))) (q (q (q (w 0x7cc20986270102 0x2b92040c19f0972 0x295a0f9c1f503e2 0x1a0c19d83370466) (w 0x8ec18444b9861a 0x1eea275c337067a 0x242457346278102 0x232419d46dd8c1a)) (q (w 0xb7416687078612 0x5043aac67909d6 0x3b1616488c89573 0xcf419b83071191) (w 0x2b7446489ac9d97 0x33524d6cecb059a 0x2d846834cd58a86 0x3c2e041802a9d97))) (q (q (w 0x9b2789c2bd0c81 0xaec37a4f158bc2 0x15843d84f1d856a 0x3cbe0f8854e9e57) (w 0x1f32798cf150c7d 0x3cd63e18f338ad2 0x1f0a79bc13f0f0d 0xb4c4514f398ae2)) (q (w 0x1e1c69887cc9e77 0x18a4172813f172a 0x3cfe63a87ba9e7b 0x1e9a7a0ceb10f6d) (w 0x33541444f439d62 0x95c17685ab064e 0x88c2bd86f70b9a 0xb94469864d0436)))))) (q (q (q (q (q (w 0x3d0c75887a511ea 0x104c7a08629114a 0x141428184af094a 0x122439987791aba) (w 0x3cfa47ac88f095a 0x23d43e882e5019a 0x23d644784af0102 0xb9466ac167135d)) (q (w 0x12bc74d87d11e7f 0x241c3e84f41911e 0x223c25788f51e82 0x3d061d7843091eb) (w 0x223c24484131ae6 0x2fca47ac8f51e87 0xb3c4754f459212 0x2472475c3131212))) (q (q (w 0x23d43de491d831e 0xb2c16d870691eb 0x3cea275c68309d6 0x12bc3e447078cee) (w 0x15844254f3b911e 0x10c400c8d449e8f 0x104c075825104e2 0x1f24758879e9a8b)) (q (w 0x1f4419687c09d63 0x7e41824f49917e 0x1ddc19585d30532 0x1e1c4858f4b8456) (w 0xc9c0e28e729e9b 0x39ce17589090652 0x12b439b8d450f7d 0x3d3e47a888f0912)))) (q (q (q (w 0x140c252813f1e99 0x1f447a4871b0a0a 0x12b439b8d451e9e 0x223c24488f51aba) (w 0x3d3626f8f3b1d62 0x242c7a58d150f0d 0x3d243e88f4d0c2a 0x12b439b8d451e76)) (q (w 0x357438d848911ea 0x223c25285030a0a 0x3ac47a7842b0882 0x39cc4854f4b89be) (w 0x32c3dd800f11e6 0x12943e88f4b017e 0x2047a78f490a0a 0x122425687371a8a))) (q (q (w 0x137c79d8eb1111e 0x1f0247ac7c911ea 0x73c4e8490b8292 0x178400c863d0d46) (w 0x38448f826f04e6 0x3d0a4e8c08101ca 0x1f0247ac8f50a02 0x158440b4d459e1e)) (q (w 0x22c467b880e9ce7 0x33de2af87fe9163 0x3ac63fe87551015 0x26b247ac8f50fa5) (w 0x3cfc3fe4f3b8292 0x129474d87d1114a 0x31a43fc48a5895e 0x12bc25288a50fda))))) (q (q (q (q (w 0x3cfc3d248a5911e 0x312c76984309e7f 0x3cfc3db4ed38826 0x357279fce9b0f46) (w 0x3cfc09a8ed39da6 0x229644784af114a 0x25bc61bc23b186d 0xcd411d896e9e7f)) (q (w 0xb744b74f43861a 0x1edc18686791e86 0x35c27a1c7a50f4e 0x39409780f90026) (w 0x1f041818f3e9e93 0x3d0c2188f491d62 0x12bc2538e9b0826 0x1ea2758c88f095a))) (q (q (w 0x223c7248f3f8ae2 0x104c22480351d36 0x229647a88a513c6 0x229409a8ed3085d) (w 0x1e7a452c4131d62 0x22964528eb181ce 0x13f27a1c3d30ccd 0x3d2657c89ef07ae)) (q (w 0xcb24b7c90912dd 0x1f5c3ec87e70282 0x25bc0a08c369e97 0x3d2c55c880b061a) (w 0x16444464c378102 0x1e2a5b8cb711032 0x4bc09f850f07d6 0x7840ed81b29e9b)))) (q (q (q (w 0x2fc007818f0c9a 0x76e17381010196 0x3c23e80bf0209 0x76c039806b00f6) (w 0x10ac4b78b711e9a 0x18a428086150882 0x3d2c61b881d0ffa 0x20444784a5095e)) (q (w 0x78600c8efa83b7 0x2dc61c188d10862 0x1fe45b88e491059 0x2ae40a084491d06) (w 0x110421580e901d6 0x12bc28086150826 0x22940ed8627111e 0x12bc72441db91ea))) (q (q (w 0x76e0ed87c08ff3 0x140430a8f3d1d05 0x1f443dd84410f7a 0x223c25284af0856) (w 0x2ae604088a503b6 0x223c5b8c4af0fa1 0x392609b899a986f 0x223c2528ce50f99)) (q (w 0x36dc3c64e83986e 0x1104215857108fa 0xd43fc85010c2a 0x223c55c84130892) (w 0x3a0c7248627114a 0x25ba0edc8f503b6 0x1ef474d87bf18be 0x229630f84928ff3))))))) (q (q (q (q (q (q (w 0x24723fcceb10ff1 0x1cc67a491d84ba 0x189c066810100d6 0x21724b7c7bd121e) (w 0x25ba55cc6770cfe 0x1f223fcc7f903b6 0x250c6a3496f83b6 0x647598efa98bf)) (q (w 0x9bc139843104aa 0xd415e8ea70826 0x10c40f0827099eb 0x1efc3ac84b883c3) (w 0x25bc74d81db0f82 0xacc45e44b99d62 0x36de2b088569a8f 0x5cc0c8854b0f95))) (q (q (w 0x242460582950b3a 0x165c2f2824f0c1a 0x15843e54e8383c2 0x22347418f3d86c6) (w 0xd474d87d10cee 0x10bc252844919ea 0x1e7c3df80e10826 0x23d43fc896f0972)) (q (w 0x13ac3e044b99d62 0x25bc04087bb0286 0x100c1d24e838972 0x3d3e67c87c29e97) (w 0x345a67cccf91059 0xd8c6db84a51a8e 0x10bc01a80f51e9e 0x243c31384130862)))) (q (q (q (w 0x12e447a844919ea 0x3a0c20981db12de 0x14320edc7d30ff2 0x174a25cc1351da6) (w 0x97467747f98b42 0xbc410d832891eb 0x12ac67d85e892df 0xb5c66a87be99f7)) (q (w 0x1ef43e08eb10c4e 0x17a42a087449a8f 0x3a0e30e8657053e 0x2a1616c8a8511d9) (w 0x32e2769c68d1e75 0x1f046a38627019a 0x1ac0d94cb98f7a 0x184455a4d47831a))) (q (q (w 0x3d4623b8cda9e77 0x378a7a9c3450861 0xd1c2184de3868a 0x61c37187050d4a) (w 0x3834311854703ea 0xbcc45d80e90cba 0x104c22480350102 0x33f43df434783b6)) (q (w 0x15c43ff4f558c4e 0x104c2188de31eaf 0x39407081db09ce 0x14bc68388269eb3) (w 0x18f42bd853d0ae2 0x33bc0b38cd50566 0x3947ac8de304ba 0x18743cf844701c2))))) (q (q (q (q (w 0x1ccc374833f0102 0x10c4273888f075e 0x13943a781db0826 0x10c4273888f075e) (w 0x3cfa297c1db0826 0x39c07480eb1bc6 0x189c20984310a5e 0x1962297c1db09ce)) (q (w 0x23d43e54d078b46 0x3d560668f549e7f 0x378c2184f598a5e 0x3ac07484131eb7) (w 0x4bc3bb814c9ebb 0x15d403d81090f9a 0x3d743e487c3116a 0x139c2978f5905e6))) (q (q (w 0x189c0ed8cb909ca 0x104c30e8cfa8a5f 0x1e9447a87b08eef 0x1bcc39d8d4e916b) (w 0x3841a28eb31896 0x189c1b188b51222 0x104c224803516de 0x3d540ed8cb90a5e)) (q (w 0x17a405a8a1c91eb 0x223c2558ded0a82 0xd430e8a6f1cfa 0x28760ed84130892) (w 0x2d543b4858303a9 0x28e42a085e904b6 0xc7c19086231b3a 0x3e4777874f05ea)))) (q (q (q (w 0x6400b8f3f0f3e 0xebc5b784130026 0x1cc43a98ee0802f 0xd45b786b30de6) (w 0x3d5a0eac4130892 0x104c2248627002e 0x223c1d781d51eaa 0x32e429788f5143a)) (q (w 0x28e200bc91103b6 0x15a43d941d59dda 0x38445a87a91dba 0x112431380170006) (w 0x14bc47a8f550826 0x24440ed888f075e 0x96e2098efa802f 0x185400989a1164d))) (q (q (w 0x321414145838636 0xc6c32887a504ba 0x160c12d42838c2a 0x223c00b828301c2) (w 0xd47aa88f51222 0x32e429784130892 0x32e4297834703b6 0x73c13640178f7a)) (q (w 0x19642e3832484b7 0xaf431e8a0f1cf6 0x377419242838c3a 0xfdc29443478cb2) (w 0x18f40e7815c8a5f 0x25fa2c1c2bd04e6 0x1a2440e46278d2a 0x93c67746f38d2a)))))) (q (q (q (q (q (w 0x1d4e3a287cb0bd2 0x111c31387cd1826 0x104c1a285830f82 0x76c30e80170102) (w 0x1ccc272890f1e9e 0x139c1d7839d0dbe 0x2cfc192458383b6 0xebc2c1874e916b)) (q (w 0x24440ed84e709ca 0x76c27287c9111e 0x3acc12a87768b07 0x160e2c187be8e9f) (w 0x9cc0e7801902b9 0x173a3bbc2bd0c7a 0x3cbc6d048f58b46 0x1d4c15c8cb70b3e))) (q (q (w 0x1f3422389d1141e 0x1e7c3e0890b0c4e 0x39f439984130b06 0x3adc36f877709ce) (w 0x5c48881db0c3a 0x76c27287c90102 0x139c27289168b07 0x223c2c1891103b6)) (q (w 0x160e04087bb0f7e 0x1c54741877705f5 0x3b0c38287330db6 0x7e430e8e7d0956) (w 0x104c2248a6f0862 0x204209886b085e 0x1d4e2c1801703b6 0x64440b8ed310ad)))) (q (q (q (w 0x26860a789ac8eef 0x140467c89ad1161 0xaec12a8f2c935b 0xbd43118d170d4e) (w 0xebc2098eef122e 0xd8c1a28b6f006a 0x3b412a8ede93a3 0x39ec358872f0e66)) (q (w 0x3bbc4e88d170576 0xd407a8501075e 0x2682076c4130892 0xd8c6db87c10d1a) (w 0x26b434688b09343 0x22b2458c50119f2 0x3b44d088b1029e 0x76c04084130892))) (q (q (w 0x24443a98583002e 0x312c5ce8d9c81db 0x3bbc4e8891705ea 0x22c61b18345075e) (w 0xc8413981cf0ba9 0x38407c821f063e 0xe1c77789d11162 0xebc0ed8345070a)) (q (w 0x160c2098449006a 0xc7c139421f802e 0x3b3c77d80f90032 0xd41d7841301c2) (w 0xebc777879f1163 0x5c0ed821f0a02 0x160c20984490a02 0x242c379897e9343))))) (q (q (q (q (w 0x26b63e08ed310ba 0x168c31281c50ded 0x197432d8ec70386 0xa2c17583070616) (w 0x26b40ea87771ce6 0x1dde28083af03b6 0x28e41ce81f11651 0x27aa4d6cc311d0e)) (q (w 0x26843bb49d18dda 0x3b448887530b06 0x9540ae827081db 0x345c35386df0576) (w 0x5c040821f1aba 0x104c2248345006a 0x1ac007421f8b06 0x2cc53d81090eef))) (q (q (w 0x39cc07a86a70282 0xd141b1847d043e 0x1854220842b0706 0x3d407689110ea6) (w 0x160c2098449006a 0x39ec52f865c8d4f 0x268415d8d169343 0x317a4d0c3af0e66)) (q (w 0x3bbc175890f11e6 0x1854220842b094e 0x37b401a89a091e7 0xebc5b788f31343) (w 0x3202479c03501ea 0x203c41688290d16 0x27ac2ba87cc93d7 0x424132877693d7)))) (q (q (q (w 0xb7c0a08cef003a 0x11f4407882d104e 0x212c2538dec803b 0x1294215801d0aca) (w 0x1a9c47989eb0dc2 0x104c2208449006a 0x160c00b81db0c2a 0x3b448883af0ea6)) (q (w 0x129c6268f2a803b 0x104c22483631e8e 0x3bba353c3af068a 0x1dde1d787af1162) (w 0x1ddc25384b91341 0x112401a83af16de 0x343c3d944b98826 0x3a3417d47778f6e))) (q (q (w 0x9c42f2825313ba 0x1c6c3bb8d710032 0xd42528ded1aba 0x11243e484a7115a) (w 0x1a9c3a984b90826 0xebc00e80ed03b6 0x20400b85831222 0x1d4e3708dec8973)) (q (w 0xebc3e484a70972 0x1a9c2098449006a 0x160c48880ed003a 0x268200ec7bf03b6) (w 0xd425383af16de 0x7600e888e81db 0x5c67a821f0861 0x7420984491dae)))))))))) (q (q (q (q (q (w 0x12ac3a7421f8b06 0x104c30e8e7d0862 0x2b1c56e8c108973 0x1f9c531868d150e) (w 0x87c3ec814f0972 0x1f5c74d801703b6 0x20400e84130892 0x3afa10fc4a50b06)) (q (w 0xaec3f28e7b03aa 0x3bbc0a18d17119e 0x33d43f38431075e 0x3a6c76b801703b6) (w 0x160c2098449006a 0x87c3ed84a50a02 0x25020eac01d0102 0x53c7a8810514f6))) (q (q (w 0x1f6c23b81d50fb2 0x20400e8e9b043e 0x5720eac413085e 0x9c4137821f839a) (w 0x3acc6ae82550dbe 0x1f9223bc4a7068a 0x1f640a08a870ea6 0x24443f3847701da)) (q (w 0x76c25784ad094e 0xd43eb8e9b1dae 0x7543f085830892 0x20400e80170826) (w 0xe3200ec413085e 0x644aa40818756 0x3a42188271075e 0x104c075825109ce)))) (q (q (q (w 0x3b600e801703b6 0x1aa437882f91d8d 0x3b9400c81cd0d66 0x10c41d78d1704e2) (w 0x94407a80ed01d2 0x5c0ed841301d6 0x10bc00e8eb1003a 0x11e408240178826)) (q (w 0x322c557401d8286 0x2cc2076c25d139e 0x76e0fc81d583a6 0x2b0223bc0170f9d) (w 0x19cc45144b989be 0x1a9e0e288da8b07 0x176a3a7c137136d 0xeb41c645b58b6a))) (q (q (w 0xb24464873e8ea7 0x1f861728a7c8eef 0x378a456c5970385 0x51419948b181d2) (w 0x23ce257842e919f 0x268606682cf04f9 0x30124dbc56f08ed 0x167c6b649eb88f2)) (q (w 0x29f60f481c2943b 0x37e2560c4e510d5 0xb7c3f64ac78afa 0x2ca60fa8658964f) (w 0xb4a5aacd8f1b55 0x11fc4904b9d841a 0x22d2608c853102a 0x26e45fc48b585ea))))) (q (q (q (q (w 0x86c47a4c13857a 0x320600c891e98bf 0x3a65cc4af1289 0xd8c4b44cef94ba) (w 0x12cc25588da92d3 0x2c061598b0099eb 0x144267cc1f1166d 0x176a67dc13307d6)) (q (w 0x14b268bc5b10b1a 0x5242754d4f8802 0x50452b833c89d7 0x36ae3118a389ae3) (w 0x5726dbc3eb0ba5 0x37b613782710576 0xe326fcc6af1cf5 0xbc44ab4e7387ba))) (q (q (w 0xbb409d495785da 0x1c1e26a87068277 0xe9273ec04f01f1 0x7343864e838802) (w 0x30c275bc2991d37 0x25a43e54ebf85e6 0x25ce1b189729da7 0x3ac128841303c1)) (q (w 0xc8c2ea41e181d2 0x3b7630087d29daf 0x21f2707ce0f030d 0x3904224487d82b2) (w 0xcdc0ff88f69c83 0x39043dd4edf867a 0x15bc20981e106c6 0x27ac30187ca9c83)))) (q (w 0x3bb62ae884a9dc3 0x3b867768ee115ad 0x10c42538eb30891 0x104c27280e9085e) (w 0x3bb61ef83949d67 0x39067208eb31dc1 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(11,8120885333),(14,136904298406036),(16,103366240837765),(17,8117540287059636330629),(20,810742502202318997),(56,92918531629193),(64,418877101442646084),(66,477901076598062975933941399685),(80,11732629165626513375286),(85,7674638250120938897544),(93,100067639189659),(118,1144049557564727444),(137,1126021967399051411),(141,121504558719036),(147,990898033041555609),(149,8117549280517546090629),(157,1819489987813892140),(166,123705863905296),(184,55313042283370591749333065),(205,631423777755100320911433457798),(221,220455974060076),(234,4021678471983831351342),(235,8855301943827497287845),(237,33551713172779043142451252),(240,391859901657702453),(241,9445872513898734149806),(249,69827377356839),(254,1035925232349929606),(271,1315084628981489668),(301,490925348289396781),(307,900799097895395409),(321,14905541237437054328885),(325,12752183462),(329,12148121733),(339,9298023808193998979227),(342,8523413691030601826471),(343,968391031027835033),(344,9445881518899099820187),(355,4575067281746565644332),(356,106115422920873),(359,12685058222),(360,139100905971886),(361,16980091054),(372,79171347292193),(383,1432213955031851062),(385,106115690905654),(388,140200686117036),(406,1148557006153900192),(408,69521204589670400959856808),(419,906210496653181138925307543612),(427,990910679573143685),(440,1040445326731427912),(462,27381153868),(485,9445746396616225054880),(510,123709689569481),(515,77380144799411771899830473),(519,348491185369895898923806418571888220700816),(526,14351972260597132320786),(532,972883634532065416),(550,122060287959238),(553,123709488226505),(571,16643711061),(583,432396697156026395),(604,9408965512751395758175),(612,16980353230),(629,140202833617065),(630,1576329145188327510),(663,77380144799411771899764896),(664,26106183779),(668,972894631594598548),(674,1153054008711504025),(705,1148557009912299708),(716,1017926228882333860),(727,1085498917339742412),(730,77380144848943670346776751),(744,4169450593401734242312),(748,30829748465705265861550086),(787,1085491218207924384),(809,122106193763040056035655730),(822,1153061708313116862),(823,108313439240333),(848,2804229396311381688324),(849,213856219611140),(850,216055242866692),(851,779172218659094574),(852,218254266122244),(853,50583239565348),(854,213858904293420),(855,222652312633348),(856,3318039),(857,224851335888900),(858,945855437886095507),(860,145689183371308),(861,77380624270589716465106968),(862,3186967),(864,3252503),(865,387339255975821316),(866,9371635122109512581172),(867,3350807),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(878,9445881516150320717996),(879,3350821),(880,824228558381310046),(882,3252519),(883,3285287),(885,3350823),(886,216057927548972),(887,9372085499664435429400),(888,217707194990636),(889,1157557610485874752),(890,222105241501740),(891,224854020571180),(892,167679415926828),(894,3285297),(896,277325772434992311611148271632),(897,26106085452),(898,26374520908),(899,140204712927406),(900,1148522370866495654),(902,4575080794195117850668),(904,3350845),(905,3187007),(909,3350847),(910,127006345191596),(912,3219781),(913,3252549),(914,2662693),(916,3187015),(918,3252551),(919,3318087),(921,27179827276),(922,14757823148216879308818),(923,26575847500),(924,26643054691),(925,27381252195),(926,26374619235),(927,9335065917328211706009),(929,3318097),(930,27112816739),(931,3219805),(933,3219821),(934,110621361583211282659147817),(935,436899746289295377),(936,3318109),(937,490934695480574020),(938,1148557006153785504),(940,12953329760),(941,3318111),(942,2213848004917117108228),(943,2213848004917117394950),(944,140202833862860),(945,9445872513899875238061),(946,99517144924307),(947,140200014921900),(949,8486403092793753395252),(954,3006791),(955,9335065917328211648665),(958,824258248953725061),(959,9408924968811891458255),(960,9445881489758954578080),(961,9445602263833748177041),(1008,139100368961689),(1016,84122639433780),(1020,508963388110798895),(1045,977347096280104984),(1058,1121515609998917656),(1063,1148557007965921468),(1074,463922444504809545),(1075,135252682399925),(1076,103366241099909),(1077,69827377741886),(1078,779213455983067284),(1079,563009333223923780),(1080,69825297276990),(1081,110511187443849),(1082,13825794191),(1083,4026982453),(1084,106115020243097),(1085,9408812373322977894598),(1086,314454301432251563378183651334),(1087,572024230469492798),(1088,1153061708313116883),(1089,1153060609606951132),(1090,1153060609002791125),(1091,8117549265121833009292),(1092,117107988676740),(1093,77380587570808037050065044),(1094,1153061709319864540),(1095,6174728277),(1096,1148539965267435730),(1097,7969952822025367224453),(1098,1148557009912430812),(1099,1067452076055724084),(1100,8302025742199402438809),(1101,1157562001888608320),(1102,77379369779402714337116200),(1103,23555948620),(1104,106113677860960),(1105,1153061709319733436),(1106,4612109407376003186714),(1107,77077323035185857238147232),(1108,77378373466070449354752054),(1109,110511120121880),(1110,139104127238318),(1111,1040449725517078681),(1112,27204041057644087024738310),(1113,441397847553171506),(1114,572024227247915055),(1115,1153061709319864508),(1116,999917878962102407),(1117,572024229194113079),(1118,1148557008301686972),(1119,10805780544),(1120,32989040255012),(1121,10268876852),(1122,135802303979668),(1123,387322763301404676),(1124,106115355779241),(1125,30239925592079),(1126,8117540287063462060180),(1127,869299194305052817),(1128,3691421732),(1129,626473224678613065226743316512),(1130,7379386762146062336052),(1131,1153060609002799292),(1132,8855126288044705611828),(1133,405365751797891116),(1134,140754200305879),(1135,968374537145360519),(1136,140754200232119),(1137,12617949331),(1138,117110606307475),(1139,117110136283270),(1140,968384434159108228),(1141,9408699765738161119380),(1142,9445872513898734166197),(1143,990910129817165977),(1144,140200484724914),(1145,68725986992210),(1146,572019282331172911),(1147,9445872497403912134830),(1148,105007722922016),(1149,1139529467276443801),(1150,14832804046),(1151,1842001936019243014),(1152,105015844151461),(1153,1153060609002676412),(1154,972894631259349139),(1155,139100503318681),(1156,140200551833772),(1157,15100813376),(1158,88520954478656),(1159,10805780576),(1160,5839167556),(1161,1013428127148482695),(1162,1013428673683030152),(1163,558499136593936453),(1164,9076798002144061350054),(1165,1139534415481462938),(1166,1148518522441506951),(1167,46733808074805),(1168,140204444418241),(1169,1153060609606820021),(1170,118209782366374),(1171,1153060605781213337),(1172,119861063303365),(1173,959382182840967316),(1174,117108257235078),(1175,7933005263191407755409),(1176,508942496181854240),(1177,88515048603696),(1178,69827377725500),(1179,571992890495336480),(1180,1139529467276443853),(1181,8117549295912521187534),(1182,571992890495352870),(1183,869298093920936096),(1184,84122639843460),(1185,10268876934),(1186,572025878327337013),(1187,972888031169290373),(1188,5570527285),(1189,24629690444),(1190,4132570628150711124014),(1191,38387195238940657437827113),(1192,9445881522749001547998),(1193,900803498021822473),(1194,405365749113208836),(1195,19647369106213181461676036),(1196,405370151052550148),(1197,140200686051506),(1198,100617461989524),(1199,572010484829143110),(1200,34088551882790),(1201,7674768860557446594696),(1202,136901949841589),(1203,12147925126),(1204,4685936918815998386249),(1205,405365752737603588),(1206,138001528119390),(1207,508942495712141344),(1208,139100503318661),(1209,463922444504834121),(1210,69827377856604),(1211,571992890495377446),(1212,6644473924),(1213,9335160511064878760114),(1214,139104127500494),(1215,1153054008711504032),(1216,4685909894469454929945),(1217,68725651284021),(1218,508960090381426720),(1219,140204578291884),(1220,4612122903328927907865),(1221,508942494772543496),(1222,508960089106333704),(1223,4169401049959085973529),(1224,12214525977),(1225,7342313101425507639321),(1226,563017031214440493),(1227,508960090515644448),(1228,38388007008284184792236081),(1229,508960090515308561),(1230,130300517498972),(1231,1153027620096827559),(1232,99517480599705),(1233,138001393885276),(1234,201764276387884),(1235,563017029805252677),(1236,4132561606655657492524),(1237,504463087689629740),(1238,314470925933343370130827509814),(1239,103366375415972),(1240,103366240927878),(1241,7121298999746523037841),(1242,103366375415981),(1243,11342110805),(1244,8254881845),(1245,68723839262773),(1246,508960089106333764),(1247,495452588020785190),(1248,68726725247061),(1249,328801260268757017),(1250,10804731912),(1251,106115557138606),(1252,68725651431484),(1253,563003285440069692),(1254,46733808017444),(1255,99517749108884),(1256,2361467000100808409132),(1257,1623493642813708484612),(1258,105559626096665),(1259,8117414157133011886213),(1260,1139548159443697837),(1261,13221142610),(1262,69825297104947),(1263,436895898602676292),(1264,1751930493294755844),(1265,68725987008597),(1266,108308070047826),(1267,122606351818844),(1268,141304224751680),(1269,1139547611433017497),(1270,141304224751742),(1271,9445881522749001547966),(1272,14361747481),(1273,38387896282777701094793260),(1274,139103053717710),(1275,572010484829126688),(1276,68725651243061),(1277,4685981954812607651913),(1278,135252682399795),(1279,990910679572709509),(1280,1013430876733325513),(1281,9371909852130196578344),(1282,9224480046622218576019),(1283,4868332964281059952614886513688712),(1284,4132570628148563394604),(1285,999917878962200759),(1286,1108009767241474203),(1287,563017031214342189),(1288,567505785891504204),(1289,292766963879641105),(1290,131947905556553),(1291,508960090515800137),(1292,139644487065687),(1293,99517748904069),(1294,4685981958111545188425),(1295,9445746397715198877729),(1296,140202699579488),(1297,9445872508950931865653),(1298,990910679572709445),(1299,130299712094256),(1300,972895731307806868),(1301,328789163828887577),(1302,4685981958109867147281),(1303,9445872513896586584242),(1304,9445872513348709875893),(1305,9445881489759289999505),(1306,1153060604975915181),(1307,508946894765039624),(1308,572024230469492830),(1309,1153058410315129045),(1310,9372026958920956649640),(1311,139650863194285),(1312,106115691372716),(1313,77077544414117043620905126),(1314,633897844481704544924962390160),(1315,136904298913985),(1316,74357239914028594649227462),(1317,1153027620231037088),(1318,8523409192380991725769),(1319,1108004270018969747),(1320,972895730301067411),(1321,633902377437019264621860823188),(1322,900799093062967305),(1323,12953559214),(1324,129757539246117),(1325,1153045212618424494),(1326,1107994922022486151),(1327,38387490413869084560539692),(1328,463922444504735782),(1329,1139534413736370321),(1330,495452588557656105),(1331,972869339471618183),(1332,1153027619761291424),(1333,4685981961960171290686),(1334,77380587521266241387438240),(1335,69827377872990),(1336,77380144799411771631329440),(1337,77380144799408473029337248),(1338,9445746396066469306528),(1339,9076870067985174544455),(1340,9076838540034976899143),(1341,118757994471557),(1342,12483657775),(1343,508946894630821896),(1344,508946894631018513),(1345,77380513828852892863684768),(1346,9445872497404247711892),(1347,1139543209829392544),(1348,544757998046121431976292982854),(1349,1148524020133937318),(1350,1108009218291196117),(1351,124255820685381),(1352,1153060609606951100),(1353,9445872482560035258516),(1354,131400163344446),(1355,572025879736934494),(1356,124807187701924),(1357,124806717800596),(1358,77380661420849018577494191),(1359,77380587521266241387331744),(1360,360328106927792145),(1361,9445818439364641202336),(1362,127005875388551),(1363,138004548583588),(1364,9372026932528314458153),(1365,68009493737162027396350088),(1366,495452589698654246),(1367,9372053980518184034452),(1368,1108016912255041711),(1369,9445881522745175892149),(1370,135252212621487),(1371,127006345191605),(1372,1157565307067269232),(1373,1148541614534877394),(1374,12281438247),(1375,572019282331623472),(1376,572025878663061566),(1377,1080943079768596521),(1378,1107986125593821247),(1379,4612194985114704756782),(1380,140200014946476),(1381,626464157735029014700822872144),(1382,9445872497403912102053),(1383,4685981958110806876198),(1384,9408947495607329104049),(1385,1121520016770474167),(1386,6494006103054195196039),(1387,136899399041048),(1388,8855337958878606925848),(1389,9335065929974743187604),(1390,139101174472878),(1391,9261305965378909757502),(1392,9445881518900173586611),(1393,8855301925678172479529),(1394,69827377872958),(1395,77380661402831873436532908),(1396,37783101318059662307270660),(1397,9445872506202152796324),(1398,4169401060404647960601),(1399,7047444454062500708488),(1400,103366241173637),(1401,382851603159367684),(1402,508960089106317320),(1403,31131979875570177766735876),(1404,9445881522749001416894),(1405,91812442480676),(1406,106115355779217),(1407,218256749305860),(1408,869291495843684413),(1409,69825498669118),(1410,1837530776884428881),(1411,123315119582654135588864081),(1412,1130538760897487046),(1413,283757016315666440),(1414,508942496047636512),(1415,558506283218075692),(1416,59929558425677),(1417,53332421550148),(1418,572010485097603104),(1419,633902378470248625024578281678),(1420,1148540514956067020),(1421,1153060607593251003),(1422,463924642386993193),(1423,1139529467276443829),(1424,9408812373322977894601),(1425,69822679752751),(1426,141304224555120),(1427,1139514621653680180),(1428,572024227046481959),(1429,508960090381459488),(1430,572019282331623504),(1431,12953329680),(1432,2361457992901419450412),(1433,175375997321260),(1434,4648867771589467684908),(1435,4648867771589669011500),(1436,9445602263833278414911),(1437,68725651243067),(1438,9408965508355497582782),(1439,69827176046639),(1440,69825296998447),(1441,1148557009039663292),(1442,33852284393686771224117264),(1443,4132503067558626820112),(1444,2576143337577404545406726624821264),(1445,1040453574143418569),(1446,37936372719621),(1447,1108007568553976009),(1448,9408979023553701462238),(1449,9408979020803647135934),(1450,279805279438555332391464910852),(1451,9408924967160811806901),(1452,463909248687333417),(1453,247725470584791078),(1454,68725651152941),(1455,68725651284027),(1456,6913015815),(1457,22542136057861),(1458,105007051849766),(1459,12396716470724299653136),(1460,9482446177196128600118),(1461,77380587498746592842129556),(1462,69825297104955),(1463,69825297129531),(1464,138544975421525),(1465,1157494381789184064),(1466,9445881516150925017278),(1467,990910129817288852),(1468,1153060609606778989),(1469,360328107062009881),(1470,572025876515348512),(1471,40134926139417),(1472,5172638446277990141194655717916862),(1473,118210252169397),(1474,122604070346814),(1475,77077913200375332196450464),(1476,990910129817288885),(1477,105011884277854),(1478,118761684983879),(1479,69826370846779),(1480,16980353108),(1481,1148557009375109293),(1482,1148557009375428796),(1483,1107989974220161063),(1484,68725181653069),(1485,504463087689629757),(1486,139104261497021),(1487,68725651497020),(1488,1819489987478298665),(1489,4648863265240792809516),(1490,999917878962176183),(1491,7969961829224622252167),(1492,1108007568553976006),(1493,38386863166016085960278060),(1494,68725584339012),(1495,9408947495606255362220),(1496,117110941868213),(1497,463901000940683272),(1498,116004651442244),(1499,122060287959111),(1500,1153060609002537147),(1501,1824027674583752780),(1502,1783495277937418316),(1503,1121517267924459668),(1504,1148557009912430780),(1505,563003286044188704),(1506,132504104681649),(1507,138000857333908),(1508,1765467134794194950),(1509,1108007568553951303),(1510,9297978721614351212598),(1511,106115020128404),(1512,981902929958609095),(1513,562985690770808864),(1514,1040453574210543817),(1515,463901001410486308),(1516,633902378359595187678180262094),(1517,126452360945775),(1518,1040453574210543748),(1519,8117490733720645304465),(1520,9445881522748665798861),(1521,117110136520878),(1522,549493036985049138),(1523,1468220762355195943),(1524,2990405),(1525,1643855650264489988),(1526,33853944681730844303654916),(1527,463906499438460975),(1528,2140070035821533798404),(1529,9076653868811560542377),(1530,1148538315999994054),(1531,5172623582532897679568312717508646),(1532,563017030878896181),(1533,140754200223897),(1534,436900845800595473),(1535,571992890830938144),(1536,12752183335),(1537,77379554490087314904653984),(1538,1139547611433017560),(1539,140204444491929),(1540,905307647540011140),(1541,9445881522748464226476),(1542,1139547610023387289),(1543,9335065929974743072916),(1544,5050874653132219455599430888849472),(1545,68726725025845),(1546,1153027620231110816),(1547,283757016315666468),(1548,1148550411634352305),(1549,1035941177416278153),(1550,609136020865042665328319463561),(1551,74356907723996135383269511),(1552,1153060609606516909),(1553,9408979019154983493822),(1554,7969714099905478402181),(1555,1139547611432943809),(1556,972895730301067430),(1557,508966138030718993),(1558,1035950523265114246),(1559,9187514495383337762963),(1560,572019281996005438),(1561,9445881489759759859872),(1562,7121298999746791473297),(1563,138544975372373),(1564,55312156700034667538595903),(1565,68723436593188),(1566,140754468642997),(1567,76472675617387814373859476),(1568,1153060609606516901),(1569,87971199066245),(1570,1108004270019092678),(1571,1013430876733251732),(1572,140204712829121),(1573,224855966556164),(1574,405371800319631364),(1575,19663634508),(1576,990910679573217349),(1577,120960709206217),(1578,1148557009912316094),(1579,1013430876867567764),(1580,508946894630887441),(1581,9445872506202488479932),(1582,508946894765105169),(1583,572019282331312175),(1584,563003285842878496),(1585,563000535318634528),(1586,77380144799411771564171424),(1587,6376087637),(1588,140204712886465),(1589,77378373745324965554774164),(1590,1126035162276708530),(1591,75263934305763913476087968),(1592,9335178538107838931125),(1593,77077913344508114605703313),(1594,103366241099924),(1595,66498963782546636447826053),(1596,8302025743298712903840),(1597,9445881516150522241214),(1598,1040450275608510662),(1599,1153060608667254977),(1600,382838957232398341),(1601,1153060609606779073),(1602,1130504123730354270),(1603,1139548160517644476),(1604,140204712665261),(1605,1107991623487602860),(1606,77379554490087314904318097),(1607,1108004270019068111),(1608,1013428676367425684),(1609,136904097587413),(1610,1153060607593390268),(1611,972894631594926228),(1612,436884902143926289),(1613,572025878461554743),(1614,9445746397716005126337),(1615,4686022496006085025847),(1616,8302007727800557535380),(1617,1013428677844263047),(1618,633902378359608698477062373582),(1619,4686035998007800373303),(1620,139102651064473),(1621,66498963782546636447826065),(1622,138003609223383),(1623,76472860125378542650794137),(1624,123709353959572),(1625,68010268698602297154412704),(1626,117111478493331),(1627,572025879736934462),(1628,4686035998007666155573),(1629,990910679572709523),(1630,77380144857966262831538351),(1631,9335178524913699397813),(1632,571992890830938160),(1633,9408852908469007302810),(1634,633902378027517763353822347440),(1635,1153060608667254995),(1636,65289669010057028514816133),(1637,1108007568822436055),(1638,508967236401635369),(1639,1040449724912705683),(1640,118759403815065),(1641,7674768869354546274440),(1642,103366375415977),(1643,140204713058485),(1644,534855084371945943980223701127),(1645,972888031169290375),(1646,130299711848496),(1647,76473782453557429774450736),(1648,1139543211977179324),(1649,968378385771675814),(1650,140204713058524),(1651,140204713124056),(1652,140200686051494),(1653,9335065929974743187652),(1654,1148557009039925461),(1655,9076694401208206639236),(1656,959366238378950809),(1657,7969961814378463568007),(1658,4612104899925870231596),(1659,127005807411254),(1660,4648867771589668995111),(1661,508960090381033489),(1662,100617462030484),(1663,141304359002224),(1664,1040435979809603750),(1665,224307687710813),(1666,4685878360474359619628),(1667,572024230469156911),(1668,34155954870293305093595161),(1669,117110270763172),(1670,83569393803297),(1671,139104395952321),(1672,110016271317448633482649637),(1673,563017029805056045),(1674,614085967227608350223638888593),(1675,77380661380295732351074477),(1676,1013431976379072665),(1677,1153060608667312321),(1678,26296276646654006083600388),(1679,563000534983090213),(1680,131957436235919),(1681,563000534513369133),(1682,1148557009979449525),(1683,1148541614467629209),(1684,22542136057873),(1685,116010624778388),(1686,118211795820692),(1687,1148557009375518910),(1688,9335178463332792803345),(1689,490936345016475718),(1690,1130538761300140230),(1691,77078097870495646521802942),(1692,140200014946470),(1693,4686036006804967399511),(1694,572025879535558743),(1695,572024230267854903),(1696,761196308224704647),(1697,1139548160853287132),(1698,1148557008100057152),(1699,6494042136800291659911),(1700,508960089911697440),(1701,1148557009979580604),(1702,1153060609606721724),(1703,77380144799410672119685280),(1704,12839492372788973043793),(1705,563003285440004149),(1706,77380661380305078736593041),(1707,9445881518899099844731),(1708,9482765982246688776256),(1709,4685936918815998361673),(1710,224306882388053),(1711,139104395993269),(1712,1319596477093814276),(1713,463893304023654407),(1714,9408979023553500029150),(1715,1153060606586691772),(1716,33539064520742),(1717,463901001477644326),(1718,495452590436966473),(1719,6644531285),(1720,1153027619291512985),(1721,567506335982895180),(1722,1148539965468762310),(1723,563017029335531597),(1724,1648386740300070951),(1725,10773132748769539981316),(1726,1747425245675167748),(1727,8301994206003068993669),(1728,139652338819167),(1729,1080973868241920017),(1730,9408979025203304448222),(1731,37783101318056913595244550),(1732,1148541614467727558),(1733,9445818456959444689056),(1734,53332421533776),(1735,62127776063527),(1736,1139534415213011140),(1737,4575301497517041647692),(1738,563017029805154349),(1739,84023517582450822507331602),(1740,999917878961823879),(1741,999917878961578119),(1742,69826371084375),(1743,3763460089243790000132),(1744,38386900045993434027507756),(1745,4027015221),(1746,123709689569425),(1747,53332622811168),(1748,7896107245602079424593),(1749,572019281996005467),(1750,23421730892),(1751,4575211414528975315020),(1752,1144037465621504206),(1753,463924642588180487),(1754,136904633532488),(1755,508967237542346769),(1756,17531416839961858464342022),(1757,1148557009912447198),(1758,1139547611433017559),(1759,508967237542551600),(1760,572017632325853246),(1761,14905261978522136944672),(1762,9445602264933595480209),(1763,60480052158502),(1764,140204712665279),(1765,572013781216305199),(1766,999917878961954963),(1767,17114783798),(1768,1153060608667254963),(1769,77379554481079565961142425),(1770,67103352950413652806238343),(1771,14161526967),(1772,432396697558745164),(1773,1783478785128718412),(1774,1648379043718676529),(1775,99517748945029),(1776,77078245480485829779841196),(1777,3320796779372850855942),(1778,8117526769666905809044),(1779,9076870067985173766183),(1780,9076870067985174806567),(1781,9371909829592087273534),(1782,10773191302162571132932),(1783,56081737531468),(1784,4095641109555126394930),(1785,463904850171043881),(1786,3542180230654019043344),(1787,8191327264451435749414),(1788,38385793133245025526792196),(1789,463901001410486280),(1790,463918595744276548),(1791,9445881521099398504638),(1792,2324505951910792208401),(1793,549493036447842323),(1794,1787996129121157170),(1795,87971198992517),(1796,972861641883451526),(1797,9445746397715535364256),(1798,572008833883758630),(1799,252558206272996199300352745478),(1800,1842007985816510510),(1801,4685936917166730846270),(1802,563003285440045109),(1803,436884902143983641),(1804,4685936903971114770473),(1805,3173164278885084348420),(1806,238717171281231877),(1807,68726725238869),(1808,135802303979684),(1809,1004372540053184550),(1810,328789163828871193),(1811,4685936913316963606569),(1812,1035941177416278183),(1813,34156250045217882449068076),(1814,69827377856572),(1815,4685981954812271992864),(1816,4686036006804967137335),(1817,40878264100173258244856219515085987865),(1818,38387564200843729929953321),(1819,495452590168531017),(1820,118761551569049),(1821,972865490711093383),(1822,14160724053),(1823,1035941177416278159),(1824,5132066162250041625714960290455576),(1825,1787985132931047430),(1826,34088820334630),(1827,3173083204198401622020),(1828,508960090515578897),(1829,436891499951816712),(1830,69826370871355),(1831,831924723608161148930202214409),(1832,360328106927792153),(1833,68010268698602296885641361),(1834,283753167957860360),(1835,143617668984422448746939432964),(1836,508942496182009897),(1837,68726725271643),(1838,15053106176229332729888),(1839,68726724976693),(1840,37782916765042834435063852),(1841,1153061708313116735),(1842,1639378441399312428),(1843,14610393325660497461292),(1844,3320756240378396811310),(1845,314474553079804649486953209911),(1846,563012080190865453),(1847,62129789599789),(1848,436895898468458528),(1849,114903864623172),(1850,4575301489820795904048),(1851,105007723020320),(1852,563017031214809165),(1853,1819524072808636460),(1854,17593863905285),(1855,508946893221715985),(1856,139104060448961),(1857,1085491219885859022),(1858,67627347927078),(1859,572019281996005414),(1860,3800452665382795665449),(1861,1787976884513030148),(1862,56631426015279),(1863,972894627769155717),(1864,463924642588205063),(1865,19647332235249081842548777),(1866,508950742452011053),(1867,968384432145957017),(1868,1108007568553853107),(1869,4575080794195117850661),(1870,9408979023552627589310),(1871,26391030841351),(1872,441403896880578610),(1873,98531217857769513719234566),(1874,628950009975867557095984758808),(1875,68725584339004),(1876,4685896367724969664520),(1877,9482765964655509372982),(1878,88859811120683203371794438),(1879,15101305038),(1880,10201260087),(1882,1783487578738401321),(1883,4575080795294830805029),(1884,35737685041193),(1885,1148557007965880416),(1886,9334872255943473496118),(1887,4685981958111276572727),(1888,1639378441399410732),(1889,217711691669589),(1890,106115020234921),(1891,1837538473264382014),(1892,68726725025851),(1893,10847149439983603335208),(1894,274745968568901640),(1895,2804224892711754342406),(1896,38387970074258145047871564),(1897,8486074284391222911049),(1898,508966136890007569),(1899,4169450593402942365729),(1900,9445881521098123124919),(1901,490917101146767368),(1902,16712130686),(1903,9445872497404247769248),(1905,19663732835),(1906,69825297096763),(1907,1139532215182164040),(1908,1148541615004565708),(1909,123158792028256),(1910,436891499952111624),(1912,1139534963693428900),(1913,69825297080375),(1914,1153060607593250939),(1915,1825632288867770111421064421892102),(1916,391853304319385607),(1917,3136315827283694764036),(1918,15101304956),(1919,30240126869509),(1920,563000536124137532),(1921,441397847418920998),(1922,68726725247027),(1923,558499136392568914),(1924,1157564208629153856),(1925,7231862348606625349765),(1926,15053052124237241294896),(1927,1148557008100139191),(1928,1157564200911634496),(1929,563009333223759925),(1930,67623992074276),(1931,508966136890007593),(1932,77380661294669605875671081),(1933,139103322218702),(1934,1819489987679658030),(1935,1148557007965921332),(1936,563003834994483255),(1937,123152819339360),(1938,132501352529944),(1939,140200686051509),(1940,869299194304921649),(1944,563000534983155748),(1945,1646704),(1946,917576),(1947,10805780496),(1948,1384520),(1949,127005875413167),(1950,92914571616327),(1952,51132995616845),(1953,77380661420849020725223623),(1954,77078097622773475076047017),(1956,633902378470275643323539177662),(1957,1013429776953229457),(1958,58034379882206806766501952),(1961,46734747705349),(1965,3320796784320921616390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613440,get4 s2613440 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613440 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x782759c2110359 0x22ac23f41e19c82 0x309c30a842b0a02 0xe4a455c4410c0e) (w 0xd8c4a9856715b2 0x1ebc415847514c6 0x181c6138ad71156 0x11d630a87a10f4a)) (q (w 0x14f2415c55d100d 0x165c2528d1b13ca 0xc1c4808a4111ee 0x50419b81ff1056) (w 0x15bc23a82df124e 0x1ffa415c41303c2 0x159c2b688290dc2 0x104c272886509ca))) (q (q (w 0x1f22415c82b03c2 0x11d441587bf181a 0x205a23ac1e10ade 0x11ec40789690aba) (w 0x303430388150c32 0x78423a87a70ffa 0x11d66e4866a83c3 0xb7c23dc1411865)) (q (w 0x37cc181482b9912 0xcdc175855d10b2 0x22ae3f482df0282 0x11ee45b859708f5) (w 0x1e7c2b7882b1155 0xf5c57c41e183c2 0x1f02415c6290cd2 0x17dc62041e183c2)))) (q (q (q (w 0x25a62b687c29157 0x2314613851f08fd 0x1e8c16c8a93150a 0x9f445582768a3f) (w 0x1fd46ad87f28f47 0x104c2ae87a31157 0x1e8c3fd49e593d6 0x356c3fa47a393ca)) (q (w 0xb643fd87f30aba 0x104c4f587a30fe7 0x5f456788968f47 0x1f543fd87f50fd6) (w 0x17ac31a88c50c92 0x225e3d186070c06 0x5f42b38acf0fed 0x1f543fd87f50fd6))) (q (q (w 0x180c303889705b2 0x1104215851f0f46 0x97c517451f8706 0x1e8e51a81c30c5a) (w 0x15743d188ab0ff5 0x104c19b833d03fe 0x309c4f580fb0fe6 0x356c3e440fb8826)) (q (w 0x28c423c87d30f96 0x3ec30184130f7a 0x180e16c87bc81f7 0x25a428f879f01f6) (w 0x11ea07dc1e10ade 0x78407d879f0c06 0x34a207dc9e90f82 0x264407d41e18266))))) (q (q (q (q (w 0x18642b6847e88f7 0x3ec07a84410856 0x3ad228fc5010d0e 0x1e8e75681ad0dca) (w 0x1ffa3f9ca6314a9 0x1fd620980e710ca 0xe443fa84e71bc5 0xd8c02f80e501c2)) (q (w 0x15b407388070ffe 0x39c3eb47f58aba 0x1f0a3fac7f5112f 0x22ae20987cb10ca) (w 0x111c3e18de30721 0x22ac27380e501c2 0x10ac2b6847f0fe6 0x18642ae80f50882))) (q (q (w 0x11fe3dd86870fea 0x11fa3f9c0e70ffd 0x11ea23fc0fb0ade 0x378a23dc47f0c0e) (w 0x824145447f81c2 0x11ec76e851e8feb 0x22ae07380fa8a3f 0x1efc78785170659)) (q (w 0x1f4c30c856d1822 0x3d4220842b1156 0x147c23d868701f6 0x181c073880c865b) (w 0x11ec07d832d0c02 0x8242df40fb8f82 0x93c56289dc865b 0x3ee07d847688f7)))) (q (q (q (w 0x195a28bc97d116d 0x2ee45e2451f9dea 0x2b742dc8c229157 0x19e43e949e59b92) (w 0x27ae34587cc93d3 0x21da45bc595116d 0x70a517c8d1043e 0x16cc6054a318b22)) (q (w 0x223a52ac2d305ce 0x159c3e74a63894a 0x2b3e26a88bc950b 0x27ba56bceb90ebd) (w 0x4c407c4ad98b7e 0x1abc78e4af980b2 0x22b631688ac9773 0x30462ca84dd0c8d))) (q (q (w 0x308e1e58ee90a4d 0x1d7a620c2f31be5 0x21f41364c8985ea 0x34a626f865c9a37) (w 0x2dfa6adc3ad161d 0x16746664e41826a 0x25ce4b987ca9dbb 0x3b746c24ee18aba)) (q (w 0x3bbe0268de29dbb 0x137c50c86011db9 0x3b843e680fb07ca 0x3b7612988da81f7) (w 0x2ba07dc0fb0f75 0x298c0f14ee1828e 0x192c456864e94c7 0x83453148ad85a6)))))) (q (q (q (q (q (w 0x112426f8d8518aa 0x1804314884b06c6 0x8343834a638826 0x137c6c28c550e0f) (w 0x298e3008a6312e6 0x3ba256cc82b15b1 0x298c3e94c559056 0x215207dc0fb0aba)) (q (w 0x15747694a6390ca 0x3b4e07d8d858f92 0xb4c0e1859b0c9d 0x1abc78e8ad68b37) (w 0x139c2098f0695af 0x25ce280863512e6 0x25ca774c1dd0a79 0x3ee07d8ed30aba))) (q (q (w 0x26324b9c13f0201 0x89c6df4ed3809a 0x3cae2ae87ca9deb 0x3ec3428d8513d9) (w 0x27b610d8f1c81f7 0x3ee54280fb12d1 0xf1a6c2c4d51159 0xd4426e83ff0112)) (q (w 0x55413643518b2a 0x275e06589d6878f 0x45262acc550cd5 0x1340d54f2d893a) (w 0x3cfe033800e9e5f 0x35d2526c45f1499 0x18146de4d7589f2 0x282e22e8a0a9b7b)))) (q (q (q (w 0x35526efc25d1bbd 0x18346f04d558cfe 0x246630989189bc3 0x2952313c1490c4d) (w 0x1a0c5294a558cea 0x35ae0c08d6a94a7 0x3bda642c5f71909 0x3d344864ef786ca)) (q (w 0x238e17288e2921b 0x36c13e84db187d 0x14d421b4c3f85ca 0x1334323846d0bde) (w 0x28ee3428a3b0bd6 0x212767c0311d9d 0x50448640858296 0x3d1e60883a4921b))) (q (q (w 0x23127a6cd8110c9 0x1f22066c2e5019a 0x15c4aa4f4f980e 0x356c2e9495587c2) (w 0x3d4611387cc9ab7 0x3ea4b5c96b0861 0x18b451840fb936e 0x26de169864b0c9e)) (q (w 0x4c4518c05b01f1 0x3d5e2fb82949eab 0x3ec3e74f598bd6 0x3d760e985ce81f7) (w 0xe422d3c7750b4d 0x16aa3bac38d12aa 0x5641384955934a 0x3c6c27b8c029ebf))))) (q (q (q (q (w 0x376c2864f619846 0x30343df4f638d52 0x3d9e18f89b89ecb 0x17b62f685fb051d) (w 0x257a07dc01701f5 0x38425680f91d9e 0x104c09a89110a1a 0x2c6c0e1491189ca)) (q (w 0x17cc3254b1b85a2 0x3dae15a826e9ed3 0x11227b6c25504e1 0x1cbc399836b0916) (w 0x3dc607d87c49edf 0x280a7b9c55d0f9d 0x31fa7bac4df1e1e 0x27944274c7f89b6))) (q (q (w 0xce411a88f6909f 0x16bc4a887d29eef 0x131426b87cd0c22 0x260428684df0f8a) (w 0x9ca2d7c0fb094a 0x32124c0c32b034a 0x158c42f4f7989ca 0x192c3148f79105e)) (q (w 0x17c2d789810566 0x30822d7c7bd01f2 0xbac38e828f0bee 0x89c19582b31c2e) (w 0x20322d7c6110b5e 0xca417a84db1146 0xacc15a8ba11e3a 0x14c4c080e10d5e)))) (q (q (q (w 0x1fac40080e501f2 0x22322d7c0fb0b5e 0x1eea3b1c6290ec6 0x139445445af8b5e) (w 0x228e29f86350a1a 0x14c07083e31ec5 0x228c07280f90a22 0x158c3e648a38f82)) (q (w 0x2c122b1cb7f0f86 0x367c4af84190d66 0x1f4a454c4e50a1e 0x3844548c21909e) (w 0x158c07280f900a6 0x12943e08b7f0a7e 0x158e3dd85af1146 0x3dda2d7c0fb1721))) (q (q (w 0x192a451c79705be 0x139416f8f7712da 0x27542d78c210f0e 0x158e2b18133025e) (w 0x19d43268a270f99 0x7e414787d30bee 0x136c19482eb1cf6 0x26041598f1d0426)) (q (w 0x1f043de8eb90d5e 0x3e402980e11ee2 0x16be308856301ca 0x1eea4b6c2eb13f9) (w 0x157c41445af8b5e 0x22a42af882e93fb 0x14c070853f13fa 0x1a2c5bf80e501f2))))))) (q (q (q (q (q (q (w 0x28432b49fd8cf2 0x9c477285e113ba 0x3dbc008871904e6 0x14346d3802f1152) (w 0x1fa4070899701f2 0x27f43ea8f750fca 0x16bc18d868b0cf2 0x1efc2b1853f0882)) (q (w 0x9cc77287a28143 0x2bd41d7834c8b5f 0x94c13847d593f6 0x106458247a38f46) (w 0x1d7a454c50b1d46 0x17542e88eb51dca 0x1da445485091d82 0x1a8c35986a90e56))) (q (q (w 0xa52454c4e50d4a 0x1c9c3ea49fd849e 0x5540ac8c4b1152 0x18d407080f70b5e) (w 0x1f343e984e501f6 0x1a2c33c80e50f7a 0x2842b1853f13aa 0x6544fe40a18f76)) (q (w 0xb7456e826f1482 0x70a2b1c6110566 0x2843cf45af832a 0xa442cb82ac8143) (w 0x193c156c5f50bee 0xacc3088f690c96 0x1f1426d87c11302 0x316a3eac0f901f6)))) (q (q (q (w 0x1f543dd48a98b2e 0x136c75d87d28fab 0x39ec5d0832893fb 0x3ae44c086af056a) (w 0x37e41944a279e12 0x2e4675c87cd044e 0x2e44610c55f101d 0x3ec3e289fd144e)) (q (w 0xacc4c08c2093fb 0x3845bf805313fa 0x1f563ea80f901ca 0x260619389ed0651) (w 0x1f543dd49ed9cf6 0x1f563df87bd0142 0x316c7b482ad0c95 0x1d72156c4cd0c22))) (q (q (w 0xa3c17583250426 0x9bc139824f02b2 0x3ae43e482ad0566 0xbac68342ad8c22) (w 0xab43e049fd8ebe 0x29f40c442ad8f8a 0xa443718a3f04c6 0x5640b986a50516)) (q (w 0x1f3411381ad0356 0x14fc3e486770d12 0x5647564a278c22 0xab451387c0947f) (w 0x38407d80e50142 0xab63de87d501ee 0x4b23eac55f0f85 0x1eea513c08301b2))))) (q (q (q (q (w 0x17c67b42ad855a 0x5643574a7d8fae 0x1e8c3af8f1d1723 0x156c6c2880903d2) (w 0x1f5c3f58eb90a7e 0x363c1d68d109843 0x39ec0c4832518be 0x1a9435787710dc6)) (q (w 0x20340d581591896 0x3aac33b82270f46 0x3ae453e80e11842 0x1fac40287fd01ca) (w 0x14fc05082ad0fae 0x23dc0ca8f58855b 0x1f223d1c3390c96 0x158c3d140a18142))) (q (q (w 0x2b7445481c28ac7 0x13342b1830b060e 0x1752183c7bd0d1a 0x1e1a2b1c1cf038e) (w 0x54407c87bb00b2 0x3dc40508307025e 0x2863cf8991055a 0x3532156c1ff0385)) (q (w 0x88c73d43078c52 0x2823d1c3270656 0x6d478e40a18ac2 0x337a3d1c9ed0f46) (w 0x11223f5c2b30646 0x1974438859d14ee 0x28042fa8c829153 0x27b634688f7899a)))) (q (q (q (w 0xcaa050c0e70141 0x29de15d8273038e 0xe92050c0a10f3d 0x15c3544a7d94da) (w 0x337e1e483a49843 0x186c5c585f71a01 0x34060ca88ac99ef 0x28926c2c135064d)) (q (w 0xe0c02f8af50906 0x34760aa8d1c944b 0xcac19382ef1741 0x37e608983a49b3f) (w 0x13f2481ca551205 0x399a1cfc39f0742 0xf842ea85d30b02 0x9b2733c7371d6a))) (q (q (w 0xcc4c54ea38bce 0x5d44b04eab809a 0xf7478b4ead85f2 0x3aee323852d0af6) (w 0x322675c8c890649 0xdec2ac83d90089 0x137c65787c087b3 0x8a402e81aa995f)) (q (w 0x33c0a181049e13 0x3da60508f6388de 0x3ac46880e910f9 0x110c35786529ee3) (w 0x2e3c77280e902f6 0x5647b882f71ad2 0x1f22329c25111a2 0x22147414f699ed2)))))) (q (q (q (q (q (w 0x11bc266852d0796 0x1c727b8c1430d12 0x340467b4f759482 0x33de27284db0c96) (w 0x34062628421086d 0x3d226e4cdc91055 0x13f2442c60d110a 0x19b42628645198a)) (q (w 0xc245e285b319ca 0x110416e82cd15ba 0xf9c3e144c58a02 0x131454844fd8f0e) (w 0x58413a44c58c52 0x6f40df83188c8b 0x33162f388648633 0x10da7a4c4db1905))) (q (q (w 0xa421e4f798bea 0x2f142da4f7b8a7a 0x9da166c2cd15ba 0x108447d45b581aa) (w 0x50c1e54f7d88de 0xdec2ac4f7f88de 0x148a0cbc5bb032e 0xe921bdc46b07ea)) (q (w 0x33aa1facf7d1efe 0x316c32585350bea 0x13dc4be4c5b899a 0x331c6754f7d99da) (w 0x331e266892912fa 0x1bd262dc46d18b5 0x52c5434f7f85ee 0x3e0e10983289f03)))) (q (q (q (w 0x1064311886513e5 0x131626287c09f0b 0x151c0fa85a706d5 0x19744ee828912be) (w 0x139417980eb10e2 0x3e0e17a8f828b4f 0x1f4a7c3cc490f81 0xbdc68d44c5898a)) (q (w 0x346e12880eb01d2 0x205c4078b9714c1 0xd5468d8c7f0ffa 0x162c6e88a230ab6) (w 0xbac46b82b30bd6 0x1394441861b0cb6 0x1dac7394dd1898a 0x15a419f85db0fde))) (q (q (w 0xb742ad8f7b178a 0x17cc46b858b05b2 0xb76441862d0bea 0x374416e8c3d0fd9) (w 0x220c30d86570b3a 0x21f216ec4c509ca 0x346c13680eb16da 0x27d23f6c25101d2)) (q (w 0x22ac2ed42cd859a 0x2a4430d86570b3a 0xf743e0858b059a 0x139416e84a50a16) (w 0x3d62166c7bb098a 0x298417587d702e6 0x1f8c3ed865b1176 0x186c220889d1406))))) (q (q (q (q (w 0x21940d18ea285bb 0xd8c1c88d8114c2 0x68e2208859105e 0xcac1ee82110bb5) (w 0xfec3c344c58a1e 0x22b411c878687f7 0x131409b83fb0bb6 0x68c27286570b3a)) (q (w 0xcfc1aa892905ba 0x170c31a855b1446 0x18ac30d858b19ca 0x1ef446b82b31106) (w 0x1f2416684db187a 0x8e60a58f768347 0x2c3c46d81f90b9d 0xb760d187cc859b))) (q (q (w 0x1f021fdc2d90f81 0xb9459344c585be 0xc1e26283069107 0x217c5548c2b0f39) (w 0xc1e18387d2913b 0x30c451c82a105f5 0x2c9e30d8b788543 0x2db651c85df10c9)) (q (w 0x2de61aa8471086d 0xbac11c87971b06 0x192c2fa861b0cb6 0x30ae286850f094a) (w 0x29040f08b2f1145 0x2024252864f0b2e 0x1ecc27280e70a1a 0x13143dd84e51856)))) (q (q (q (w 0x1fb20d1c1a3060e 0x1e320f0c4e50ca6 0x192c2fa8b790472 0x1f2c61e80a08473) (w 0x28e432d82eb0472 0x266c252864b0c36 0x13940d189970a1a 0x3b7a0d1c4c5060e)) (q (w 0x192a11cc12f09b6 0x84459c43079ef2 0x3c0cb83a48ca7 0x228e0be8e868fdb) (w 0x1f040d184c50471 0x3ac5c8826c8347 0x8e609d80e904a2 0x1d0c3998f8507dd))) (q (q (w 0xc9c2878da71cf6 0x1394195821d044a 0x8e412883c687df 0x16746e789ee8473) (w 0x1f4c446857b0b9e 0xbac11c84db044e 0xacc3de8227064a 0x39942e94239987a)) (q (w 0x3222262c59f157e 0x1f2a4cdc2271d56 0x13144cd89ef8faa 0x9cc0aa86f70ee2) (w 0xbd42728b6f0c6a 0x1eec11383250472 0x1ef40d182b305ba 0x7e45d14239987a)))))))) (q (q (q (q (q (q (q (w 0x192c31487d29337 0x1f2a59cc23909b6 0x167c45d87bf19ee 0x1394325851f0c36) (w 0x8e416e8b3909b6 0x2afa0d1c7c90346 0x4ea11cca39164e 0xb7619583270446)) (q (w 0x1abc4328e7d16cd 0xaec78e89f30e86 0x2c0c17a8623026a 0x12ea28fc41901c2) (w 0x14c62544bb9b5a 0x2ce60508816964f 0x39409a851f07dd 0x7c4150451f89ca))) (q (q (w 0x1f02150ce871862 0x14040d18b678d16 0xe3402b834c96f3 0x2c3a5c8c3e5131a) (w 0xd8c3a685ab036a 0x1c1438f87731722 0x1d361f28d930e06 0x143a5c8c9e90f81)) (q (w 0x30ae5bc8a15942a 0x1fbc0f0871d0ffd 0x24340968087187e 0x1e3441382df019e) (w 0x2436067843e83c3 0x7841aa8c8988e2 0x39c5d887fe83c3 0x33de41387a90142)))) (q (q (q (w 0x312c0c480530355 0x33dc2af87b101ce 0xdac374873103c2 0xfac51c85c91ede) (w 0x7e401a8c2b0f9a 0x2c0c6ce844905d6 0x1a746d784190c46 0x143c2528b910ca2)) (q (w 0x185407d86350a1a 0x14040d187bb16f2 0x7862208d588313 0x62628081a30312) (w 0x68c0c481e11b4d 0x111454441898a02 0x7861f2850b094a 0x4e42f4873d0d99))) (q (q (w 0x3dd4406436b84a2 0x3d404c808706d6 0x29640d6436b90b2 0x227402e8aa10af6) (w 0x9c2222caa90f3a 0xebc2ea8af5034a 0x1234326874d0af6 0x11141b585e10c36)) (q (w 0xd8c42c853303c2 0x30fc0968a890ff6 0x3ec31a82df019e 0xf9428584a5025e) (w 0xdae06a87bc83c3 0x15c35486cf0271 0xebc77c8af51502 0x111620c841b0976))))) (q (q (q (q (w 0x1bb402b82210355 0x3c2409c45c98d4a 0xa1c17b85c90d9a 0xa7c2f445c981d2) (w 0x1b2c39e871305f6 0xa7e07a81390d9a 0x54c29e85330af1 0x17540d6833f0af6)) (q (w 0xe0c114805d1542 0x9cc3f881008e9b 0x4e436686ed1dca 0x168c11081a5008e) (w 0xebc2e685d515ea 0x142c09784bb0766 0x18d407d80f507ca 0x7e42e4829e913b))) (q (q (w 0x22743118b031b3a 0x111422483650e9a 0xf9428581e116da 0x185407d863513d6) (w 0x19e43dd80f50312 0x360428081a30d16 0x14040d184410cf2 0x1c0c36581388313)) (q (w 0x6260c487c083c3 0xd8c2088c510721 0x39c404429f90ca 0xa7c42a80a11762) (w 0x1ecc272805f09b6 0x120c31a87e516e6 0xe0c22086150312 0x111628081a30d16)))) (q (q (q (w 0x1f8c0508bb1112d 0x11043d08a031a12 0x1e8606d80a08b93 0x1ee46848a2510b2) (w 0x142c25285010882 0x14d464347e587ca 0x2c7c06d85f5087e 0x225e3d882df0142)) (q (w 0x225c51287a10af1 0x142c25287e516da 0x19e42e483e50d16 0x110430a84830346) (w 0x263a3d0c3830a02 0x1e8427287b9088e 0x68c33c84450b92 0x205a222c5010312))) (q (q (w 0x139414f85c98ab6 0x136c31a8b731032 0xd8c06d8b38853f 0x136c14f898f144a) (w 0x11143ec87a700be 0x11041c181890906 0x62628081a30c2a 0x167c4518d9d1359)) (q (w 0x11c426d890c853f 0x1e86417844586aa 0x6243ecc4450f85 0xa7e272829e8313) (w 0x167c14f83e31595 0x27ac0d1429f89ca 0x27a40d147e58a02 0x2843e548978a02)))))) (q (q (q (q (q (w 0x22745d88990913b 0x1eec16f829f0f3e 0x136c0c487e5112e 0x178c76541898f82) (w 0x1f964328363053f 0x68a44bcc090731 0x1f8a44ec50119fe 0x3b3419547e38ab6)) (q (w 0x1f8c3e989f3043a 0x123422488650712 0x3ec31a8daf0832 0x68c30a831b0d3a) (w 0x6242868da70a02 0x9ac2f447e38a1e 0xc742a38541034e 0x1fbc2ad83ef104e))) (q (q (w 0x2c0c6ce89070892 0x36bc3ff8419091a 0x1f8c3ed87a10b4e 0x18d4286850f1b4e) (w 0xc6c44e869d01f6 0x14040d186150312 0x9ae220889d1b02 0x9ac1f7c9970f85)) (q (w 0xecc78b87ba891b 0x18d41f285110976 0x123427087c301f6 0x9ae222818904d6) (w 0x369c07d86350975 0x1ea44328f24888b 0x17d4643448d8832 0x147c3f782e5163e)))) (q (q (q (w 0x120c2468e41105e 0x143c28086150882 0x15a428684450b16 0x68c3dd87cd0cea) (w 0x11160c4826b0a02 0x440e686b900c5 0x1ec42a381ab034e 0x6a031c7a90abe)) (q (w 0xd240e881cd00a6 0x1c5439086ed0d4a 0x18c07080e7060a 0x15ec01a85cf03f2) (w 0xa6420c864d0892 0x2c341948daf0566 0x194431487bb044e 0x170c4cb83eb0d3a))) (q (q (w 0x143c6d384a5088a 0x185407d86350a1a 0x62418d85010346 0x2dfc417401b84d6) (w 0x19d42b484e50f72 0x5f46bc40638f9a 0x1de418281a70b9e 0x6d40e681d30e36)) (q (w 0xa641668b050e66 0xacc31488d307c6 0x89c586869d0652 0x13843dd80630b86) (w 0x18d4135801b09ca 0xc6c28081a30c2a 0x156c3e5401b8312 0xe340e8c36300c7))))) (q (q (q (q (w 0x18d428584bb075e 0x30841c8426b81f6 0x106c21e833f1df2 0x33c0e884490822) (w 0x1eec13583df0e6e 0x201c483876a83a3 0x22ec4f98eb90ab6 0x188c20c844910ca)) (q (w 0x1eec0c481d10fa6 0x136c28081a30cea 0x7463e685690f86 0x6dc0e78c170609) (w 0x1dec3a5871b1d82 0x7e443285ab0ee6 0x1fac25d83250832 0x142c78b84a50766))) (q (q (w 0x3ec31a83e51b7e 0xd546f2426b844e 0x18a413580cf0f86 0xc6c2e1869d0ca2) (w 0x74428081a30c2a 0x136c0c4801b0f76 0x7460c4801b1a1a 0x9ae22086751b01)) (q (w 0xbac33886090af1 0x33343f583250b3a 0x136c3dd87cd044e 0x1a7431484df0706) (w 0x6c0e8850704d6 0x68c30a81890636 0x6c68687d90a02 0x1d1c6a8401b8312)))) (q (q (q (w 0x21943f284190dc6 0x1f4c44287be8313 0xc4c26d89b68347 0x68e33a87bf0346) (w 0x1ef20e8c56b0035 0x3cf4544426b98ea 0xf9428584a5019e 0xb3600d81d10f9a)) (q (w 0xb34182cf390035 0xd262528510859b 0x20243fb88d919f9 0x10f60748e8a8723) (w 0xd32222cc3f0f79 0x120e1c9838d0026 0x376a246cd450f7d 0xebc28fc4830e46))) (q (q (w 0x144479e85a7871a 0x3ec2b587cd07ca 0x144235cc2cd0036 0x1d543e045a78b4e) (w 0x1f343f588768e43 0x6c39084db19ca 0xb3435c8507025e 0x3a435247218c52)) (q (w 0xe4c00980610d6e 0x1861b180eb071a 0xb3450c87210889 0xb3426f848c8e43) (w 0x1dc080448d8e42 0x1234067812f05d2 0x11046c086b90036 0x3c7416e42cd859a))))))) (q (q (q (q (q (q (w 0xb343ec42dd8e66 0x12361b185a6859b 0x12322d3c2cd0f3d 0x39c2d3448d87ca) (w 0xb8c7a282d08d73 0x1f32390c60d04ba 0x62418241d183a2 0x67c35c850f0a1a)) (q (w 0x1f2c31a80fb0036 0x1f320c4c2cd0142 0x1ae428084410346 0x11046c0818909ca) (w 0x123479c41a38312 0x3ec00d81890346 0x62616680a10f96 0x6220d1c6b90f7d))) (q (q (w 0x4d47c34189987e 0x26ca182c5a70312 0x1b84246c79d0606 0x1b9c0c2474785be) (w 0x3a1c5a087170066 0x1a7426d82390542 0x7442e18747103e 0x67c2808615060a)) (q (w 0x4d409786b90036 0x68c2d381890266 0x207c16f848c8347 0x74609784e51f0e) (w 0x2840e881a30f95 0x4d435c82cd0036 0x30fc2d381890266 0x6261b189c28037)))) (q (q (q (w 0x1f0a0d1c01b0f91 0x3dea0e8c33f0312 0x7443e542cd9dd2 0x17d43dd879f059a) (w 0x162c6708d430be6 0x30f40d184cd1ee2 0x7462b481a30d12 0x219419f841119d5)) (q (w 0x149c1ee84df071a 0x13340a7846f0a5a 0x88459942cd86c6 0x8e415081790c4a) (w 0xfd211cce871472 0xa862668ced0b2a 0x15e2182ccaf16d9 0x1f02246c61503a2))) (q (q (w 0x4bc76f45a78d1a 0xcac04e81ac8d73 0x1d040e981cf07da 0x33341d68705161e) (w 0x167c1138d9d157e 0x1b9e0678438813b 0x6b238bc5e51d19 0x1c140e787411c9e)) (q (w 0x2afc2e983ad161e 0x1e9a3a0c59f1b3a 0x8e2150cc490542 0xf7429184df1146) (w 0xe9211cc59f0b9a 0xd546808f7d06f6 0x17d4323859508d6 0x1d1e266837b9402))))) (q (q (q (q (w 0x1d1c11c8f49103d 0x11ac323857b0f9a 0x169c2668a010bea 0x89c4998eba8473) (w 0xd5418382b30f9a 0x133450085f508d6 0x12343dd81a30472 0x32243d9474783a2)) (q (w 0x1e843dc475586aa 0x774014476b8706 0x2afc2bd853d0c9a 0x89c1aa82690ed6) (w 0x77636287b88053 0x18d43aa8029013a 0x311c1c1801b01f6 0x133450085f90bea))) (q (q (w 0x1d043e940298472 0x19dc01487cd044e 0x1eec0d182390e8e 0xe0c0e8801b0c6a) (w 0xec14a4029891a 0xa601487ca813b 0x17bc56e832f17e5 0x15220e8c3070bfa)) (q (w 0x394a11cc5dd088e 0xacc43b4307828e 0x123626688bd065f 0x1654266867707e9) (w 0x183462a43f599da 0x19dc2ca83f50f4a 0x1e92362c62919da 0x165c24686c51212)))) (q (q (q (w 0x68c3e98ced07ea 0x1b16143854e891b 0x19643a0c5dd1ad9 0x167c36247478b3e) (w 0x15c43e183630f9a 0x1d5624680290ad6 0x1b82166c68d0599 0xb3440c87fd195e)) (q (w 0x15c43e1846f099a 0x1d543cf80290ad6 0x20a23aac1a3091a 0x1f0a166c819059a) (w 0x167c32c85dd1ada 0xa42b58571059a 0x12340d187550f3e 0xe341a186ae859b))) (q (q (w 0x14941ee8f1d1b42 0x2fbc1b18e1309be 0xbcc07480eb04a2 0x8e461847558576) (w 0x1d54414859f10fe 0x944487826f1ed6 0x88c2e9423985e6 0xcc2928db907ba)) (q (w 0x167c5b6854f09be 0xd8c17a82ef1012 0x167c600854e8eab 0x67c1b187550f9a) (w 0x1d563e182eb08de 0xf741c980470211 0xd8c70984df0a4a 0x1d543e1846f099a)))))) (q (q (q (q (q (w 0x133400d8239121e 0xb34246857108de 0x8e601481a30ad6 0x88c3828581157d) (w 0xb360c28db90dc6 0x36741b1854f0066 0x123617a82ef0b3e 0x3a9211cc2390f3d)) (q (w 0x3ec78882a103ba 0x1ddc40c42a18036 0x1ddc40745818fee 0xa842c083050fde) (w 0x11bc2b584cd0472 0xa8601485710346 0x1fec56d81671a55 0x1f320eec46f03ba))) (q (q (w 0x2262182c2f30e8e 0x1fbc46a81671a56 0xe4424687468b03 0xfd40ee8581060a) (w 0x67c07d85710542 0x68c2b584cd0472 0x1f4a0eec79f0052 0x1541c942399f0e)) (q (w 0x1b8c38286a507c2 0x177432c81f1030a 0x3946ce8d6d0a9e 0x8e407387cd0b3e) (w 0x15ac0cf836301c2 0x207c4f6882e830b 0x74429342399f0e 0x1f0c23583551402)))) (q (q (q (w 0x1a343df86e109be 0x39c3e687c1099a 0x68c2b581850472 0x9ba0c2c02903ba) (w 0x302c2ce8d6d0bca 0x22f43b182b30f7e 0x3daa0e8c4cd0cee 0xb9c0f3423984a6)) (q (w 0x7443e942a1810e 0x1f0a0e8c1a301ce 0x744266867706f6 0x7463e981dd0346) (w 0x9bc3b4831d0989 0x2afa173c2390d5a 0xb9c11182bb04b6 0x152c2f285dd10fe))) (q (q (w 0xb362cf8239059a 0x6d410d8d5b18bd 0x3942cf8d9d059a 0x18d40e880e70f9a) (w 0x614014856b033e 0x59c3de402983ba 0x1f2c014844482cf 0x61617a83248053)) (q (w 0x7461688acd1635 0x776326853b04f5 0x6e014801b1ed1 0x6c26683fb16d5) (w 0xb360d185a70346 0x16542cb87ed0385 0x193c2f5862d0c56 0x1f0429982d9197e))))) (q (q (q (q (w 0xb3406480dd0b4e 0xa40d1801b099a 0x3c0cb82d0859b 0x10841ae892903ba) (w 0x17bc2fa85fd0846 0x11bc06a8899181e 0x6a06ac4cd0a66 0x3d440d6419785ca)) (q (w 0x54c3dd879f00be 0x13340cb8ce104fa 0x68c166801b01aa 0x1f0c00d80db0052) (w 0xa42af80290ac2 0xa637c822e8037 0x3560238f370215 0x155c0cbc3d30b7d))) (q (q (w 0x17d47ac84550412 0x68e306866b0cda 0x77627a845f0895 0xa2a166c1470a51) (w 0x14dc5e042e79c52 0x1b0a182cab3135e 0x115c225437b816e 0x11a46734391883e)) (q (w 0x24641758d2887eb 0x109c60e43fb8516 0x13160a48c6e891b 0x69a29dc949085d) (w 0x5d472b45818022 0x1d5649a87d28b4f 0x143a3b1c3b10b0d 0x19dc58b476b826e)))) (q (q (q (w 0x246c08c864a8eef 0x1e8607d87c68233 0x1304293862b0232 0x2b6c08b84a28233) (w 0x1f14260862b0842 0x45e08c84c10a4e 0x391a08ccbcb0725 0x9bc017805504a2)) (q (w 0x6c3e244a381f2 0x1e1a3edc7c70fb3 0x1f963e087e38262 0x1f623f5c0430529) (w 0x130464147ed81f6 0x1f3a3f7c68d0c56 0x28ec3e747f788da 0x112a3fdc7c50036))) (q (q (w 0x13cc663488586de 0x1f1c20f8457174a 0x1fec3e2868d0fde 0x227674286588ff7) (w 0x1e843fd48d38b3e 0x13cc22f88848ff7 0x23564cf828c910b 0xe9246ccb3f0355)) (q (w 0x1fbe74085950fde 0x243629483c908a9 0x192c2fa87ef09e6 0x184c34682df0292) (w 0x16bc2ac47fb8ff6 0x13543fd45af8a66 0x117c2798c028ff7 0x246e3058d649233))))))))) (q (q (q (q (q (q (q (q (w 0x2baa499c1530359 0x54c1d283bb076e 0xede159825104da 0xf2c1db840f0c9d) (w 0x149c2778dd30d1a 0xede346814f08c6 0x1e24200874d1011 0xedc1d287ff0fae)) (q (w 0xf741e58bfb0ff6 0x118c29384ef1ba6 0x13543de868d029e 0x374c1d28403076f) (w 0x118c29384ef0796 0x3c6a207c68d029e 0x13cc1d247d787f2 0x1a34231814f0a56))) (q (q (w 0xeda260c4c109a2 0x103c260840f0fae 0x103e2798c8c876f 0x3b7c0ff824d1e36) (w 0xb6451a88ab066e 0x118c0a783b70e7e 0x8cc49343b78d1a 0x45a1dbc3b70d1a)) (q (w 0x2b7454f44c189de 0xe940a7868d08c6 0x118c34684c1076e 0x14ac1e4844c876f) (w 0x118c0a783b709e6 0x130453e43b78d1a 0x53c1db891908c6 0x13041d243b78d1a)))) (q (q (q (w 0x77630581dc8983 0x1cfe32385eb1611 0x1134228849909fd 0x1f5e10e8bd28933) (w 0x252630584f51d39 0x193c32686290d39 0xf1e16083c6933f 0x2bca4d6c4a90739)) (q (w 0x10cc217802f0026 0x36c62b49b381f2 0x109c13280bc936f 0x200c07d8800817b) (w 0x27ae00b881293d3 0x16224f6c3e90e99 0x9da501c6f70ee2 0x286613482b30fe2))) (q (q (w 0x25fa512c4e516d9 0xc9251ac1410d22 0x38ac2e64a59857a 0x292e0a48a4a94fb) (w 0x2a0620c84e710c9 0x2a2607d801b1065 0x2c62550cec50365 0x1cb43784acb89f6)) (q (w 0x3c0c3764acd86d2 0x2d841b48af30e56 0x2d470d4adb802e 0x3a346fd82890062) (w 0x772575c17d1ad6 0x14aa0eec4f51102 0x133c2924b0988c6 0x106424484489637))))) (q (q (q (q (w 0x2061d78080963f 0x13a259cc3b31bb1 0x13d448d489f913e 0x282c61684509237) (w 0x2dae22e841f0c26 0x352a5b9c5950a79 0x134c6594b798c52 0x60c1b3854e9723)) (q (w 0x2f4e20b842e9783 0x10ba5f9c38108a9 0x13d458449c99392 0x2eec73d4b098d06) (w 0x1be637c822c9803 0x21ba601c2f7171d 0x1522437c3410afa 0x9ba5f3c54b17ce))) (q (q (w 0x10fa31bc5e10c6e 0x13d45464c0b899e 0x13bc25f8526981f 0x8ac098832a982f) (w 0x26de26789b6983b 0x187417989991981 0x21be259886e9333 0x308639b872d17cd)) (q (w 0x30ae19b89010679 0x16ba616c4af0a15 0x396c22445af9562 0x13842854ab18832) (w 0x11bc6054c3d87ca 0x30fe279844e9817 0x286a453c14f114d 0x104c2164a1b84ba)))) (q (q (q (w 0x45e33b8116988f 0x218a509c1371425 0x14d44454c51895e 0x190c13b488b887e) (w 0x12c428846438bee 0x29a62bc3df18ab 0x295a1e7c0b1079e 0x89c0d34c5f846a)) (q (w 0x31d61138a5898df 0x114424a83d11251 0x320e307841f17ba 0xf5e1e983d70899) (w 0x462643c05f1765 0x32be26f8c8d80be 0x292630783771491 0xe92659c4cb1a9d))) (q (q (w 0x305e5398cb3182e 0x32fe0e981cb0655 0x169a24bc4970229 0x7c45d14cc78572) (w 0x339e3b8858699c3 0xa9e09282a70259 0x332a675c3a90699 0x1a3c2914ced89de)) (q (w 0x131c21c4cf787ee 0x302e0678c0a99fb 0x9ca67fc4730209 0x1f42680c1c9038e) (w 0x2e642884d099476 0x1fc421c4d1b895e 0x32823f8c42b094a 0x134c63b4ca186b2)))))) (q (q (q (q (q (w 0x291433443a18742 0x1c145de8daa948b 0x308263bc72b0e5a 0x14d463f4c219a92) (w 0x46e08d852898ff 0x35c260bc457182d 0x2cc2694c1410f02 0x1752695c2f705f2)) (q (w 0x317c3c14d438442 0x2bac56d478394d2 0x8dc56e88aa95b7 0x113c24d85fe846f) (w 0x320c21d40b98172 0x183c20f80b90872 0x1aa205cc00b0a66 0x112a21dc0550096))) (q (q (w 0x21ea24dc41f08ba 0xbcc695487b9102 0xf341e4887a9157 0x2b76391848290f7) (w 0x8da535c59f14d5 0x182c6e442378d16 0x19e4305847495d7 0x2bae33c8aea88eb)) (q (w 0x107c6298b2113e9 0x1dde27a877698bf 0x1c72610cb151841 0x182c5a84c35986a) (w 0x320e1248dc496a3 0x2d462d884fb16a1 0xdb24efc34113bd 0xc61c683950062)))) (q (q (q (w 0xa6431d81db14dd 0x76e30e886b126a 0x31f2695c60b175d 0x4d45ff4c7d86fa) (w 0x184c132829097ff 0x8e06980229a8b 0x352e22784df0a1d 0x353e0a582490161)) (q (w 0x222248ac0cf1229 0x132c1d2488981b2 0x143409a81da9aa3 0x35660e4832883b7) (w 0x2dd26adc62f17b1 0x2c4434b758d02 0x2f8633a8be09adb 0x19ac0f1820d12a1))) (q (q (w 0x51c29241e38c52 0x36ae33a81e29af3 0x234a6d6c2f31931 0x8342e04daf85e6) (w 0x2c06583a08b83 0x5ac4ae43a18286 0xd7a6e2cac90182 0x19c2013c0270786)) (q (w 0xab21afc60d1eae 0xa960d982a503b2 0x323c22883971835 0x106420d8774855b) (w 0x26542f083c6872f 0x106e00888d08787 0x2fa4675477581f2 0x2fa600c81cf0ec6))))) (q (q (q (q (w 0x161214fc29f0891 0x12da2c2c6ad0ed2 0x1f3225bc4bd0736 0x10944bd44bd8ab6) (w 0xe941ad8b7292f7 0x100c770435b82de 0x306e6a2800e96e7 0x155412e86110521)) (q (w 0x1eb471288229b9f 0x1f1a6e8c0170fbe 0x16bc0e14de5802e 0x373c12e86110b5f) (w 0x273c15485ae9c37 0x3246e7825d11ca 0xaa62998611140a 0x16622d7c4d70c99))) (q (q (w 0x89c2e7459982d6 0x281648485c091cb 0x26d652089c71369 0x286a723c25d1549) (w 0xaa4723800f01ba 0x2adc55a89b48553 0x36243194a1b8c22 0x17fc2428a0d0942)) (q (w 0x18ce2138a51017a 0x156414a820d059d 0x28ac0a9817304f6 0x184431987ad1ba2) (w 0x18ce113801704ba 0x18443198dc5155d 0x15842ae855f0a66 0x12f450d82a91b9e)))) (q (q (q (w 0x377c552800e8c67 0x281414a4ab784ba 0x11c0b983d90ab2 0x5ac0d681a7001e) (w 0x14cc308815302de 0x25746e7855b04ba 0x1f5425e82270c66 0x273c3b38aae87b3)) (q (w 0x13d434f463384ba 0x154c0cc819b0cd2 0x386c484863119c6 0x15842ae825d0c22) (w 0x1eea0cdca1b0ab6 0x1f121ecc56107b2 0x1f421ecc3d90552 0xbac2e783251b0e))) (q (q (w 0x5cc2ac82950b3a 0x9743088a2b0066 0x361c19249cf844e 0xa542ce82eb0b9e) (w 0x259c01681990ab2 0x97430889cf0f6e 0x273e3e287c3044e 0x276a502c0c1156d)) (q (w 0xe942ff85990822 0x35d40cd85b70cc6 0x16741758ae50fd2 0x259c0cc8559052a) (w 0x1f743f380170fbe 0x9742998611139e 0x12f41548dcf0abe 0x66e1ec8a050ac2))))))) (q (q (q (q (q (q (w 0x66e0cd8a1b0f81 0x2adc6e28a05155d 0x3dca1ecca1b0c22 0x3ec3d6419b8336) (w 0x1e843e244bd8f56 0xb8c6b385988cc7 0x14542798e1b074a 0x17fc22a84850c5a)) (q (w 0x198c4bd842714a2 0x15746e782a907b2 0x14cc12e819b0abe 0x170414a45158c22) (w 0xd6c00781990ab2 0x373c154866312f6 0x14cc12e819b0ab6 0x3bc22e0c5150c22))) (q (q (w 0x239442f45ff82d6 0x239440847dd903e 0x19643118f07106e 0x147432647dd8fba) (w 0x1f743dd451d8c92 0xb44175851d0af6 0x16742a985bb052a 0x17d4280863504ba)) (q (w 0x113430884550822 0x66c33185c109e6 0x373c2ad82a91436 0x2b0c571451d8ac2) (w 0xb44578800e8aa7 0x16ee2ac81950332 0x9740cd8dcf0a3a 0x147628a86110a66)))) (q (q (q (w 0x147424283d70b75 0xaa41ec86630b82 0x66c2af855d1b9e 0x1454308853304ba) (w 0x1564332829487af 0xd6c00781990a3b 0xaa4331897b09f6 0x14cc12e819b1b9e)) (q (w 0xd6e1eb85150c22 0xd6c2268d250909 0xf6433183d70c52 0x15746e782a90336) (w 0xc34199419b8abe 0xd6e3b887628553 0x22921ebc0170f89 0x25321ecc4150956))) (q (q (w 0x19640f785c70912 0x2fe41d983250cb6 0x145615e89350c3a 0x19040f683ad11b5) (w 0x318c5af832b064e 0x75614c81d48b77 0x178449e45c18c7e 0xd1c1d9894a8fbb)) (q (w 0x122430e89350c7a 0xd1e435861d0c7e 0x31ca166c40b0599 0x26dc3de47df828e) (w 0x1ef44db87c88fcf 0x22963058c0e8fd3 0x2692472c67703c5 0x1d4a4a5cddd1646))))) (q (q (q (q (w 0x20435789750686 0xd0e2d28a5f0dea 0xafc19281cb0c79 0x95c6f88f208ea7) (w 0x3a427383430886 0x110e075836310d6 0x3a443284190685 0x3ac22182f70caa)) (q (w 0xeb4699434386c6 0x1cca221c08112ea 0x1bd46d084490832 0x26960fc8a6e92f7) (w 0x181c61349b790d6 0x276e3438bfa939f 0x21208bc4f1022d 0x4fc4eb4085837e))) (q (q (w 0x191616a864493af 0x2c22342c68518b5 0x13ec43d4a05829e 0x2456237891490f7) (w 0x166a4dac30b1369 0x19cc182459b89ba 0x286e2338104860b 0x25a4f6c19f13d9)) (q (w 0x80605880a90402 0x1f42153c66f054d 0x1a0c64e466f81f6 0x2b8e6f785e8956f) (w 0xb0471681cf1181 0x2b1c25a89749613 0x18fa607c7030e92 0x122431f4c27895e)))) (q (q (q (w 0x13d44724c5b8c3e 0x31ce1ef8e7091cb 0x6fc0e085bf1bc1 0x184c0068bf28383) (w 0x3276520828c97e7 0x206c4f5c9eb1021 0x2d6e5ad81a699c7 0x32ea692c0d104f9)) (q (w 0x3d2c2964cbb818e 0x20d2207ca75081e 0x201a699c0fb0036 0x319c44f4dc58c26) (w 0xfe427985249b9f 0x37be27783a49ba3 0x153a6f8c7110739 0x36ba70dc1f103f2))) (q (q (w 0x2e445e84daf82fa 0x108425f8a009c8f 0x394e2338bd49c9f 0x7645228a830499) (w 0x766186833b066e 0x1ef2126ceb9161d 0x12fc44c419b8336 0x30e470948998842)) (q (w 0x33ba522c36309ca 0x2a0e12e80d10182 0x10bc20a84171bc5 0x119c66d4c398866) (w 0x249612e892499b7 0x384e23184271575 0xe9272bc7751771 0x192c3158adf06e2)))))) (q (q (q (q (q (w 0x1a7428884a50102 0xdb46ee85c3160a 0x1c14397877b074e 0x61c37186e90dd6) (w 0xb1c6b48e4d02e6 0xc6c30a85010fa2 0x2c0c07382b30ca2 0x2c8c0718e570392)) (q (w 0x2ffc17980df126e 0x18ea1b8c53f026a 0x252c46d8ac70962 0xdc430e8ae5056e) (w 0xbcc5818b230a7e 0x2ffc09a89370392 0x12cc5a343718f96 0x1b1c6cb46e98956))) (q (q (w 0x105420b839d1a0a 0x2c9c07c46eb8bce 0xe745828c549297 0x26da56fce5d09c2) (w 0x12e42e94b2789ca 0x119c08444b98a16 0x16840bc854a97ff 0xdd403c8e0898ab)) (q (w 0x12bc4c24e09889a 0x397625887329caf 0x19c21adc6f706b5 0x387a732c5bf130e) (w 0x39c63b8839d0b0e 0x170630e85c112e9 0x39ce1bb84f31a31 0x19c2011c0231afd)))) (q (q (q (w 0x1a7a2abc4550aae 0x119c7044e7d8c52 0x30960658c249c13 0x27d22ddc5bb0a21) (w 0x153a6d5cdab16a2 0xca4740c1eb03de 0xeb431d4e8b9c36 0x147a74ec4b10a16)) (q (w 0x2240564ea38a06 0x3aae37b8e709d4b 0x76275dc3411ca1 0x76634184eb0f06) (w 0x1532275c3df1d75 0x3aee20885e31796 0x350a762c2f10d59 0x177c4ef4ecb8afe))) (q (q (w 0x3b362718ac693bf 0xe5276fcbb71c31 0x133c6bc4ee180aa 0x15f476b863c9af3) (w 0xe8c6ad4ed787c2 0x174c0e586f88747 0x2bcc21846f98b9a 0xf561ea8e3e9ab7)) (q (w 0x38fe13080c104ed 0x29c25adc17516b5 0x29b47b04a7189ee 0x14be27b852e94db) (w 0x3ba625f84f1114d 0x1ef24e3c9c70f79 0xebc4d342c98592 0x5f43ee8658934f))))) (q (q (q (q (w 0x6c3e847dd85e6 0x33b461f83a49de3 0x95c17b82a2987f 0x17bc3194ef98c4a) (w 0x3c1e09a832a9e07 0x174a784c9a711b5 0x3a53cc38d14f2 0x9746784f1198fa)) (q (w 0x1f342b987c299e3 0xb6411b833c8ae7 0x3c8627c83a285b3 0x10ca449c0d91125) (w 0xf1c4d44f398ec6 0x3d1631783a49e7b 0x1f327a5caff1779 0x21f44684f518ace))) (q (q (w 0xbdc43ec0df01c6 0x34127abc17d12c2 0x1874584886b1d3a 0x6046b581fa9eb3) (w 0x3d8617c88cb0b4a 0x20da7b4c77515fd 0x23a27b5c01b01f6 0x44e31784f90226)) (q (w 0x2fb259dc2b91675 0xb43504f6f8762 0x3c20b83b10032 0x234447989c10866) (w 0x3dc625780bf0196 0x2704219801917d9 0xdcc44b4bed91a2 0x40a44bc467199e)))) (q (q (q (w 0x332a4a3c9471812 0x2332604c60b09f2 0x34b442148cd8996 0x333c21383309eef) (w 0x3a5c53d800f04ca 0x380a198c46719b6 0x36844354cdb84aa 0x10c01d83989c07)) (q (w 0x3de667a842e9d2f 0x20f27bdc4f50db9 0x3e164248f7d802e 0x1f327c3c3d70f8d) (w 0x2a8c3de46278c4e 0x3e2601d828a9547 0x23327c5cced0749 0x5246c548cd88d6))) (q (q (w 0x2d5e5ab87bc9f1b 0xb6c09184970259 0x3e465a68af69f1f 0x9ca5d8cbb10f79) (w 0xb047168f93839e 0x5a60b48d249f2b 0x24d243cc8790f79 0x2102580c86b1602)) (q (w 0x2a2441f4d259a66 0x3e662b487c29f2f 0x367e7c18f1d1b3d 0x10327cdc4730f3d) (w 0x89c4c4440d879a 0x3e7668688f89313 0x1f227cfc6930f91 0xaf45864fa188c2)))))))) (q (q (q (q (q (q (q (w 0x3e965dd87a29f47 0x3a1dec3bd0819 0x14b2206c3571976 0xafc37b452d8806) (w 0x7660a481d89f4f 0x2b7a569c46d15a5 0xf946a54fa99296 0x3eae167812c9a97)) (q (w 0x236a61bc0fb186d 0x32413d4b999732 0x309479f4fad84c2 0x13bc4944c258206) (w 0x107c22d84369e7f 0x1ef406d8bce9f5f 0x3ec6254850a979f 0x2f22730ca0f1cc1))) (q (q (w 0x9447494bc98d4a 0xe3e1b6838e9d27 0x3ece0a18eaf0a4d 0x3342663c2c1198d) (w 0x108467e4fb58282 0x9de13b87bc8843 0x255e74980eb12ad 0x1e3a668c46919a1)) (q (w 0x122425d4cfd9b5a 0x19cc0f14fb78a1e 0x4fc66887bc9f73 0x3eee11481ac99a3) (w 0x103a296c1470a59 0x89c70b440f828e 0x3efe311889e9f7b 0x25462db84fb12a1)))) (q (q (q (w 0x3ec23cbcd830f2d 0x35a41634d8389c2 0x3f065b18afe9f63 0x4bc07c805b165d) (w 0x3f1620185289f87 0x18f2296c52d1845 0x2f6212dc2c104b6 0x38c43e54bd99e86)) (q (w 0x17541d58e2a9847 0x50c29543ab8b9e 0x25164a287d09e87 0x31ba65dc4cf1975) (w 0xbb47624c6f82fa 0x3f1e30583a29d8b 0x120a16bc2d70f79 0xd7451444838afa))) (q (q (w 0x176c30d899c9f93 0x924669499d8cce 0x33c4954cd3828a 0x2bc657887bc9257) (w 0x300c73c82f9181d 0x367630e8d9d15ca 0x174a66cc36f19b1 0x25d27e5c5a31682)) (q (w 0x12bc2218c271736 0x396a5cdc4e30c3a 0x336a673c6f719ce 0x36c3de4fcd8c42) (w 0x3f4633d86189f9f 0x32f62d98cbd0cd1 0x33c26c8359087d 0x25964b287bc887f))))) (q (q (q (q (w 0x9ba130c2610f79 0xcac0f68a771dba 0x12a42864edd864e 0x96e2f3825a9fa7) (w 0x174a06dc0db1f55 0x368a7d5c5a3167e 0x32541d24fd58572 0x3f5e0e78abe992b)) (q (w 0xcac5fc81c71e29 0x3b2a65fc2bb197e 0x236c6078f1587ca 0x269c1f083949fb3) (w 0xe5c05a8ae29fb7 0xe241c586a91c36 0x341c7d58e671cf2 0x15c026861d0b46))) (q (q (w 0x1bdc39d8cda872f 0x167c6a18f171662 0x3f643548e7907c2 0xe5c5638e2d1cce) (w 0xe5e02b804d0c3a 0x1bc435780b51c09 0x26dc1c48ecb0dea 0x1064273844916da)) (q (w 0x15c026861d072e 0x2814341887a872f 0xb8617087bc8893 0x1ef20b0c1610f79) (w 0x9e43de427584ea 0xa4e14987bc84f3 0x1ef2433c8670f79 0x9ec3de42d585aa)))) (q (q (q (w 0x9f613e87bc84f7 0x1ef2434c8690f79 0x3143de40d781ae 0x30606087bc818b) (w 0x1ef2064c0c90f79 0x3743de40d181a2 0x5960b287bc81bb 0x1ef212ec25d0f79)) (q (w 0x5ac3de425f84be 0x5be0b787bc82d7 0x1ef2172c2e50f79 0x10a43de42e385c6) (w 0x26be4d787bc8853 0x1ef24b8c9710f79 0x25743de42cf859e 0x2ee13480ba92bb))) (q (q (w 0x1ef2010c0210f79 0xb443de42af855e 0x2abe55787bc85a3 0x1ef2559cab30f79) (w 0x2ad43de4ac99592 0x2a6654c87bc956b 0x1ef254dca9b0f79 0x2a4c3de477d8efa)) (q (w 0x1d963b287bc9527 0x1ef2598cb830f79 0x2e243de4b839726 0x239e47387bc9713) (w 0x1ef25c9cbe30f79 0x259c3de49239246 0x2f8e63587bc92cf 0x1ef2476c8ed0f79)))))) (q (q (q (q (q (w 0x335c3de4c6b98e2 0x49e09387bc98e3 0x1ef235ac6b50f79 0x342c3de48ef91de) (w 0x342e6af87bc99af 0x1ef26a1ce210f79 0x3af43de4d5f9bbe 0x1bbe37787bc9bbf)) (q (w 0x1ef2483c9070f79 0x34e43de4a5394a6 0x3b607687bc9a73 0x1ef2710cf270f79) (w 0x33543de4e679e76 0x23ae47587bc99ab 0x1ef2462c8c50f79 0x1f843de49a19342))) (q (q (w 0x33606687bc8fc3 0x1ef2471c8e30f79 0x19143de45b58b6a 0x1c8639087bc8c8b) (w 0x1ef20e8c1d10f79 0x2a843de4a199432 0xc1618287bc9543 0x1ef2050c2690141)) (q (w 0x190c3de491d923a 0x26d64da87bc8c87 0x1ef2319c6330f79 0x9a415345998b32) (w 0xa9e4d887bc84d3 0x1ef22ffc5ff0f79 0x24943de48999132 0x26c65e387bc924b)))) (q (q (q (w 0x1ef2541ca830f79 0xb643de4bc799e2 0x33c678187bc85b3 0x1ef275ecfad0f79) (w 0x38fc3de416982d2 0x3c0e7da87bc9c7f 0x1ef2519ca330f79 0x444e640db81b6)) (q (w 0x157441a47bd8026 0x227c43548399072 0x232616488c89e4f 0x9ca79dcb4d15d1) (w 0x18544f64c819902 0x379c1c94fad8b86 0x32c7854de78356 0x3ed60aa82729e17))) (q (q (w 0x3f664ba8d131355 0x340a7eec5e30a95 0x2cfc7344d039c22 0x38b42e78e5b0532) (w 0x187473c8a6f15ca 0x299c0d7819c9cd3 0x19b20d7c1090522 0x39f630486711cfa)) (q (w 0x20e641c80fb1081 0x1c1e4a487071235 0x31941fe8a4d1f8d 0x24ea632c4f50a56) (w 0x2ea249dc457083e 0x13947434ba98c16 0x3e9e15b8fa69d0f 0x225e1b98cc9112d))))) (q (q (q (q (w 0x33262d38f2f0d5d 0x3f1e27884c30fbd 0x2c8620f84591641 0xe924ffc0d313fd) (w 0x314c26584bf08a6 0x367669e8d9c9fbf 0x182c31784f90ccd 0x69c0e58e2c9fc3)) (q (w 0x1f027f1c1550582 0x1f247f2c7bf0ff6 0x3f9e17a82f90fa2 0x36446478ced1251) (w 0x2fea7f4c41f08ae 0x33c45d2468f8d1e 0x9e62f8827899e3 0x2fb64e08b1117d9))) (q (q (w 0x3fae20b8b61118d 0x3b6a7c7c1bf1f1d 0xee44534edb82aa 0x40a453c4f5140a) (w 0x1baa502c06d08ce 0x1bae21784330762 0x161a7f6c0250121 0x1240d64fef8766)) (q (w 0x8d40a583329fe3 0x3fce7d58ecc846b 0x33327fac1670fc1 0x230c13b4ff78b3e) (w 0x178c7f54ff985ca 0x7d40fc89609fd7 0x3ff610b85d31ff7 0x3ba6d4cda90a21)))) (q (q (q (w 0x2d6449e803504b2 0x1bc450486c102fa 0x3fbc72f4fff85e6 0x7940154fef836e) (w 0x41a0b6c16d0a7a 0x32d44398471086a 0x1d720f2c3551912 0x5540ac85e518aa)) (q (w 0x1fe221ac27304de 0x79449547f9842e 0x24ae2668f9683cb 0x32264c889f11005) (w 0x1f1a65ac1330f21 0x313c0ae50018036 0x31ee33f8c7aa007 0x236a3b5c3e70ed5))) (q (q (w 0x12c425481cb16fa 0x2fe409a88b50656 0x72e30e82bd126a 0x1ab45dd89a51605) (w 0x161c3b4876f1356 0x18047dc476f83a6 0x9b40e785ce934b 0x36e27dcc2bb0446)) (q (w 0x74c1924db9806e 0x1dba111c2230b9e 0x12bc4ba8e9d0532 0x1dbe30e886b184e) (w 0x2e7e46d8cf5173d 0x30b2802ce2d0afe 0x71c4604c2d87ca 0x40261f285cca00f))))))) (q (q (q (q (q (q (w 0x402805c4631749 0x2a3c219500d80ce 0x18142308ceca01f 0x3eac6c78e84a023) (w 0xf7c1c650138b3e 0x356419350158682 0x2e6c1b38c389ab3 0x1cac5f35017895e)) (q (w 0x2e3c32c86ed0bba 0x2cfc0f58e848e57 0x3dec48481a2a033 0xb461c501b82d6) (w 0x407e2d28ae4a03b 0x4086309842708a9 0x57420a8341189d 0x1aac21784330032))) (q (q (w 0x408e0198960989f 0x26ca812c3410865 0x30824d9c4330752 0x2e743274c218b3e) (w 0x135433b891b1292 0x409e2528c38973b 0x40a63e387a10fb1 0x17ac2fa85130895)) (q (w 0x1302289c6490c9e 0x2462260c68d08be 0x1a342ca84c10292 0xacc43b8602a057) (w 0xdbc48c8513205b 0x144e815845f0d1a 0x1304268902d0c9d 0x198c346902b0a26)))) (q (q (q (w 0xf2a260c68d11ee 0xf2e34684cd0292 0xf2c22b90010fee 0x1e7c1db90288797) (w 0x12f46de87b489a3 0x198a268c4d10796 0x13461e584d1076e 0x1f12289cf2b0f9d)) (q (w 0x17ac69a43cb8796 0xf2413782b30c96 0x18d477e84f30a52 0xf2c3d0868d04a2) (w 0x54451887868793 0x1f0c26883c9025e 0x1f3a1e4c7ef0982 0x180c3e3801b0d0a))) (q (q (w 0x30fa1e5c7c50792 0xf2c6c884571ace 0x133447685eb0bea 0xf24301868d0f8a) (w 0x98430182768797 0x13360b2827c8983 0x3252268ccc90de9 0x1354476862b0c06)) (q (w 0x2432342c68d0792 0x23b42fa85eb0292 0x13cc34683c909aa 0x1e841e543c98d0a) (w 0xd8c78c43c98792 0xbe459489608797 0x2d8c3578d9e8d0b 0x1c603887ba8f43))))) (q (q (q (q (w 0x1eda3f7c1150251 0x1fde3d387b31f46 0x1d360cf86150e99 0x1c844d781610ecd) (w 0xa94146472184ba 0x393417a8da0854b 0x167c65b8a971cf2 0x2b72476c61d132a)) (q (w 0x113247bc737168e 0x15843dd490d9c8e 0xc1e22f83068ac3 0x36ca56eccd50f75) (w 0x9540ac843515ee 0x9bc13985e504a6 0xec28c80aa886b 0x28f4148844d007e))) (q (q (w 0x29742b3846111ba 0x12e2055c25d0c0e 0x12bc4e04519930e 0x278606f89e09383) (w 0x28f617c8b091efd 0x2122594cbcd1001 0x200a5e6c83d01f6 0x3eca61fc801002e)) (q (w 0x59c3dd4c9588c6 0xf243fd880282cf 0x33561f48ed49993 0x38e254aca950bb5) (w 0xb5c0104d6788ba 0x53c231810b1b3f 0x36ce3e380d10f92 0x2a4a3b2c7650f75)))) (q (q (q (w 0xb5c13e4e478d16 0x36cc71f800e9dab 0x137c5374db385ae 0x3dfe4da8b309c7f) (w 0x2d0a755cd771d55 0xf163018f1f078a 0xeee1e083bb0731 0x9da5a1c9b51009)) (q (w 0x54c7594f1f8bf6 0x1eec16b827d0666 0x3ace080804700d6 0x3aca7d1c15304e9) (w 0x198418c4eb39186 0x2a842fe804308aa 0x70c0b086451a86 0x1ac464833d0592))) (q (q (w 0x93c43c42c984fe 0xb243dd817d0512 0x175c42642c985d6 0x156410882291ae2) (w 0x1e4c023803b035a 0x40340808f1f02a6 0xdf430788c31342 0x158475982c91096)) (q (w 0xb2675982c91096 0x17e478f80fd08a1 0x183c1be8559008a 0x1ac5d987ba8633) (w 0x2d640b345d7808e 0x54c2eb804506c2 0xa2412782748c8b 0x19146a387bb02fa)))))) (q (q (q (q (q (w 0x82c0ff83191096 0xbac164893f041a 0x22847598b431d66 0x7fe16b87c71b66) (w 0x412105cdfb0f95 0x53c231820d9186 0x1f120ffc7c703fe 0x98443c42c9895e)) (q (w 0x9da18ccd9f001e 0x137c46284550bfa 0xb2449a8b010566 0x17c62f88e988c8b) (w 0xf9c285887909be 0x20f4417879d095e 0xc64033803d0c8a 0x844106845d01fa))) (q (q (w 0x5ac18440fd8282 0xb5c199827d041b 0x84407e81411186 0xc662338f0281fb) (w 0x3f60ff87c701fa 0x3b52322cb9f0f89 0x6b40a9893f9186 0x3f607e80470f76)) (q (w 0x10a20b4c2d502d1 0x10a607e87c708ce 0x1e5a550cd670f89 0x13f4288426784ce) (w 0x12bc080812f0296 0x52c08044fd9542 0x230c27e479784ce 0x7fc3e380fd0852)))) (q (q (q (w 0x4b42ca809081fb 0x137c28584a50c9a 0x3c080803d08aa 0x17f40b7816b04ce) (w 0x3345498e470c86 0x5044718ff90fc2 0x7fc3e386031186 0xb62048c0fd0fa2)) (q (w 0x30426040cd8d16 0xccc57781c282df 0x2bf40108169004a 0x1f84806825f001e) (w 0x2440a588c31ff2 0x3f43e8816f0c06 0x402010c7c70632 0x58418483330362))) (q (q (w 0x230c16b8141127e 0x2461338510804b 0x82012c0250041 0x2f8c09340fd8ad6) (w 0x1a5c46182d70282 0x3a093c4a50a02 0x5bc30184cd1a82 0x18547fa812682d3)) (q (w 0x4bc0a58090824f 0x5be2b881270123 0x5a60b788c302d1 0x1d52048c0910679) (w 0x49c46480910566 0x1f4430a85010d2e 0x9407e857102d2 0x863e781ff0042))))) (q (q (q (w 0xcf419b825f1201 0x50449f8879004b 0x3f62fe82748123 0x1f1c01084691e05) (w 0x49e0a58e3a8043 0xcd20b4c5f704ed 0x5ac18481c3153a 0x97c3e7867d02df)) (q (w 0x9f40b488c504ee 0x2314340816e8363 0x9dc12f827d02d2 0x7fe0f287c282df) (w 0x48c4368afd1fd9 0x19841cf8f2d0666 0x77c7c742d99856 0x50416c86710612))) (q (q (w 0x5a446280210882 0x98412f827d14a6 0x3eec3ca41df84ee 0x1efc02280470bae) (w 0x1eec22081e506fe 0x1f343e282a702a6 0x83c2de826b002e 0x70c11a85b90412)) (w 0x97412f802104fa 0x77c0b781b104ee 0x9f4106827d02d6 0x2df))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(11,8120885333),(13,139102516093015),(14,136904298406036),(16,106113140441140),(17,68010194893609953733582981),(18,77378373745323866378731572),(19,116561655931021),(20,33852062992223840661471248),(24,12027736550504988745796),(48,255041945181172799619350069264),(49,1974374),(56,80274080735272),(64,51132458672198),(66,7121222419309793493125),(72,1153027620096647220),(78,9076653868811560231047),(80,1139537709519003701),(85,2832533598839740968626897822033707924607524916),(92,8523382169133892935827),(93,100067571884085),(94,968374535534575763),(96,84122639949876),(98,10000425012),(100,117107988783156),(102,1139543209829204020),(104,84122639835188),(106,972861642083794953),(107,10000310324),(109,8117526754821082808372),(110,117107988668468),(118,1144049557564457012),(125,16979255381),(126,116011094540340),(137,77077138554231571474866308),(139,1148557008301678808),(140,74357129229057795260227592),(141,633893310382759229058416877628),(147,972883632652951687),(149,8117549280517546090629),(157,1819489987813892140),(166,123705863905296),(176,95119098552372),(178,92919806599220),(179,11073388584),(180,138001326964788),(181,11611185204),(182,8338811121961370976389),(183,9408708775684315709492),(184,55313042283370591749333065),(194,571992890830880815),(196,3800421132488487018521),(203,1080995317645107374),(205,15503646772),(209,77380661375799829842084023),(215,609136020532852632870462947481),(221,220455974060076),(224,631424986754742959876469121207),(229,4686035998006323879961),(232,9445872497402972512308),(234,4021678473083544305710),(235,8855301943827497287845),(236,9408947495056700874935),(237,38388006895683750760710169),(238,77380661366794279854874822),(240,3320756242025986326544),(241,9445881522749001416924),(242,14295834777),(249,69827377356839),(254,1035925232349929606),(255,14295441480),(256,62871743399174749788635270),(261,1035858154086539272),(271,1315084628981489668),(273,508967235394977837),(283,139104395731121),(284,4362559541),(294,37480722203627325365854249),(301,563017029201076269),(302,12282388532),(303,12550823988),(304,12013690932),(307,1080973871396167761),(308,5111711973284187454607561032073269),(314,103366039732276),(315,103366039601204),(316,135800693096500),(317,846774597487591476),(318,103365100077108),(321,14905541237437054328885),(325,12752183462),(329,11610923060),(335,88859848194340626935234600),(336,9335115447577726976145),(338,609123627825693951110115786888),(340,9408708775686329204896),(342,9076834030941080535177),(343,968391031027605556),(344,9445881518899099820187),(355,4575067281746565644332),(356,116556621946973),(358,9445818456959444811921),(359,12685000756),(360,139100905914420),(361,16980091054),(362,106115557072948),(363,12953559092),(366,279801652513635134703390801952),(368,12684992564),(369,139100905906228),(370,16980090932),(371,8486430125394151063735),(372,79171347292193),(383,1432213955031851062),(385,106115690905654),(386,1148557009911996468),(387,8302034753247283585169),(388,140200686117036),(406,1080995317645164711),(407,12684025909),(408,968384433085481113),(417,314474553005990649944881946668),(419,38388006963242141405921340),(420,121502545084448),(424,139101979877521),(427,990910679573143685),(429,4132561602807366795308),(431,9408911456361728368806),(437,117108257234996),(440,314473343748102608295335100441),(445,387355201310343172),(455,807167736395668421063154401286),(456,9076811516241478590662),(459,2576175538828948004834630107996169),(462,27381153868),(464,123708816695429),(465,77380661402831324217852123),(469,279807093676073700546348187692),(475,1139534415212847257),(477,8744729581171271843976),(478,8855513638850856026253),(481,4612194960922965811241),(482,1148557006959288372),(483,562979093835259945),(484,139103321989175),(485,633902377325933420680554405929),(487,7637744768020833730696),(490,126457260597391),(491,14228070487),(492,563001636575420442),(503,900782054391398432),(506,1148557009912258713),(509,7969961814378866008174),(510,123709689569481),(515,77380144799411771899830473),(518,990910679573143686),(519,9445746396616225120401),(525,30240126607365),(526,14351972260597132320786),(528,120411020501140),(538,34155954762188220057092137),(541,1787969185918369801),(542,218258897035268),(543,118761551667353),(545,572025877320769606),(546,16980287540),(548,77077323008161510090875033),(550,122060287959238),(553,123709488226505),(570,9408979025751449460929),(571,16643711061),(573,9076622334264896897075),(575,27204041057644087024492550),(577,802222928558244474498941788230),(582,609136020865042665327647940745),(583,432396697156026395),(587,121508518387858),(588,76775866352538295910121670),(589,9076798001594171441305),(593,3173168776439746789401),(603,1567320846489067604),(604,5172633493306766826251792895574064),(605,558497487125119052),(606,1139528367697231896),(610,9187491980684071469249),(612,16980353230),(616,1480759518735630159382039777918980),(629,3579051198604076458009),(630,1576329145188327510),(649,983142),(650,4686036000755103023157),(651,9445881522747122237628),(652,42374132308876501307519803347486507056),(654,5172623585254309380679531840815270),(655,240189082819691435953056456774),(662,77380661308244735986761873),(663,77380661380305079072579744),(664,26106183779),(668,972894631594598548),(669,50583239622709),(674,1153054008711504025),(681,1080969473349263401),(683,5172633493308279950223075567976615),(688,1892392),(689,62127776047141),(697,16711024712),(704,216195324652363781),(705,1148557009912299708),(706,4575296993365510701100),(716,1017926228882333748),(717,1153060606586601646),(723,17531453724441157293981700),(727,9335178530960543686844),(730,959370086669557812),(733,37782510945688109466484768),(736,38388006873149258003284014),(740,132504036884544),(744,4169450593401734242312),(748,30829748465705265861550086),(758,15235268791),(760,122060220711091),(767,1139534963693428788),(769,139101174472756),(787,123708011634800),(793,1107991073731543092),(795,68727731888181),(802,64077680467900334569013292),(809,9445602263832203878449),(817,16980295892),(822,1153061708313116862),(823,8322211925),(834,572024226576769071),(839,1121528813467656345),(848,2804229396311381688324),(849,213856219611140),(850,216055242866692),(851,779172218659094574),(852,218254266122244),(853,50583239565348),(854,213858904293420),(855,222652312633348),(856,3318039),(857,224851335888900),(858,945840594076459060),(860,9445872497404247769121),(861,77380624270589716465106968),(862,3186967),(864,3252503),(865,387339255975821316),(866,495452588557721655),(867,3350807),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(878,9445881516150320717996),(879,3350821),(880,824228558381310046),(882,3252519),(883,990910679573217433),(884,37783064366026369872306192),(885,314469716601659354332835184664),(886,216057927548972),(887,9372085469423033810968),(888,217707194990636),(889,1157557610485874752),(890,222105241501740),(891,224854020571180),(892,279807697290302658488111005712),(894,3285297),(896,277325772434992311611148271632),(897,26106085452),(898,26374520908),(899,140204712927447),(900,1148522370866495654),(902,4575080794195117850668),(904,3350845),(905,3187007),(907,56629077106735),(909,3350847),(910,127006345191596),(912,1148557005482696756),(913,3252549),(914,2662693),(916,3187015),(917,314470019238942620465383194668),(918,3252551),(919,3318087),(921,27179827276),(922,14757823148216879308818),(923,26575847500),(924,26643054691),(925,27381252195),(926,26374619235),(927,77380587570808037050081478),(928,554003234219024457),(929,3318097),(930,27112816739),(931,4685981958110806876222),(933,3219821),(934,72540013797894331451121681),(935,436899746289295377),(936,3318109),(937,563017027993190445),(940,12953329760),(941,3318111),(942,2213848004917117108228),(943,2213848004917117394950),(944,140202833862860),(945,1639371844329447468),(946,81373725884456),(947,140200014921900),(949,436900845800923153),(951,4686036006254808907861),(954,247727118711201797),(955,77078356133924276428005582),(958,824251650474549300),(959,9408924968811891458255),(960,9445881489758954578080),(961,1153027619761160337),(971,594271672269095607978177601617),(976,314456416978594864540265103366),(977,14905541230836763238432),(990,46732801024005),(1002,1892424),(1003,562985690569449504),(1004,139096341798996),(1005,139102583201876),(1006,4685968447310448222249),(1007,9408924968812025708689),(1008,139099228020788),(1009,79169199546393),(1010,105562780213273),(1011,123709488275508),(1012,118211794960436),(1013,9076694405056833142919),(1014,16979533911),(1015,66498963705999737238995084),(1016,7969952822022145548340),(1017,900819986871287833),(1018,131404391702703),(1019,623994322433242836887278977048),(1020,508963388110790697),(1021,139103321989303),(1045,9445881522749001294014),(1052,9335088446873300566118),(1058,1121515609998917656),(1063,1148557008704340161),(1074,463922444504809545),(1075,135252682399796),(1076,103365435498548),(1077,69827377741886),(1079,563012081533165641),(1080,69825297276990),(1081,110511187443849),(1082,13825794191),(1083,4026982453),(1084,106114818711604),(1085,9445881502405955821775),(1086,4685734233740740468761),(1087,572024230469492798),(1088,1153061708313116883),(1089,139100905013300),(1090,9076811512392852299977),(1091,8117549265121833009292),(1092,14295408774),(1093,9445872497405791477908),(1094,1153061709319864540),(1095,6174728277),(1096,1148539965267435730),(1097,972894631594893445),(1098,1148557009912430812),(1099,69823436044572959950012569),(1100,1013430326977044532),(1101,1157562001888608320),(1102,572017632728301606),(1103,432397797070389324),(1104,106113677860960),(1105,4685981958111276490793),(1106,140202833797333),(1107,77077323008161509956657305),(1108,609136323133165828765366542398),(1109,4685756755037546512428),(1110,140754468700334),(1111,1040449725517078681),(1112,27204041057644087024738310),(1113,441397847553171506),(1114,572024227247915055),(1115,1153061709319610556),(1116,999917878962102407),(1117,572024229194113079),(1118,1148557008301686972),(1119,10805780544),(1120,32989040255012),(1121,10268876852),(1122,135802303709236),(1123,387322763301404676),(1125,30239925592079),(1126,1013427027905683604),(1127,869299194305052817),(1128,3691421732),(1129,572019281995743270),(1130,633899656173320000190058741935),(1131,1153060609002799292),(1132,4686022459718040338440),(1133,405365751797891116),(1134,140754200305879),(1135,968374537145360519),(1136,140754200232119),(1137,16979746868),(1138,9408979023552627572951),(1139,117107988676660),(1140,968384434159108228),(1141,9408699765737355640884),(1142,4686036006804967317569),(1143,990910129816936500),(1144,140200484724914),(1145,68725986992210),(1146,572019282331172911),(1147,277327586340388210100356562960),(1148,105007722922016),(1149,1139529467276443801),(1150,14832804046),(1151,1842001936019243014),(1152,105015844151461),(1153,9445881522748665733303),(1154,972894631259349139),(1155,139100503089204),(1156,140200551833772),(1157,15100813376),(1158,68010268689595098570760352),(1159,10805780576),(1160,4685909891720541642777),(1161,1013428127148482695),(1162,123709353566344),(1163,558499136593936453),(1164,9445746393866841956512),(1165,1148557009174143191),(1166,1148518521635921972),(1167,46733808074805),(1168,140204444418241),(1169,1153060609606819892),(1170,118209782267956),(1171,1153060605781213337),(1172,119861063303365),(1173,9335047914476721348704),(1174,117108257235078),(1175,7933005263191407755409),(1176,508942496181854240),(1177,90712930852872),(1178,69827377725500),(1179,571992890495336480),(1180,1139529467276443853),(1181,8302025744948517314766),(1182,571992890495352870),(1184,84122639843460),(1185,10268876934),(1186,1134976931260276789),(1187,7969898751338826858642),(1188,1148557008301646014),(1189,1842020079102066713),(1190,4132570628150711124014),(1191,38387195238940657437827113),(1192,77380661434359820211380431),(1193,900803498021822473),(1194,4649079462212430839852),(1195,1764730585858719101101665677361156),(1196,405370151052550148),(1197,140200686051506),(1198,100616321007668),(1199,572010484829143110),(1200,34088551882790),(1201,7674768860557446594696),(1202,136901949841460),(1203,10000318516),(1204,2039880),(1205,3320796784321123385348),(1206,135252211654707),(1207,508942495712141344),(1208,139100502925364),(1209,84122572824712),(1210,69827377856604),(1211,571992890495377446),(1212,6644473924),(1213,38386604848545360238723116),(1214,139104127500494),(1215,1153054008711504032),(1216,14905478154053499658272),(1217,68725651284021),(1218,508960090381426720),(1219,140204578291884),(1220,37783101264002721608179737),(1221,508942494772543496),(1222,508960089106333704),(1223,4169401049959085973529),(1224,12214525977),(1225,7342313101425507639321),(1226,563017031214440493),(1227,508960090515644448),(1228,4686036006802416959543),(1229,4649079440771954163756),(1230,42540468488705584999568901700238418012),(1231,626472622134718654160500687036),(1232,95668518723636),(1233,138001393885276),(1234,1148557009912316124),(1235,68727664648261),(1236,4132561606655657492524),(1237,504463087689629740),(1238,1837537373954220108),(1239,103366375276596),(1240,137999716352052),(1241,414377900398346265),(1242,106115691372596),(1243,69827377741871),(1244,8254881845),(1245,68723839262773),(1246,508960089106333764),(1247,495452588020785190),(1248,68726725288021),(1249,328801260268757017),(1250,10804731912),(1251,106115557081140),(1252,68725651447868),(1253,563003285440069692),(1254,46733808017444),(1255,1139547609419489463),(1256,2361467000100808409132),(1257,1623493642813708484612),(1258,105559626096665),(1259,990895282383364229),(1260,1139548159443697837),(1261,1139547609352380569),(1262,69825297104947),(1263,553996086185402441),(1264,213858702794756),(1265,68725987008597),(1266,1148557008704118973),(1267,122606351818844),(1268,1139528367697477686),(1269,963886881375723584),(1270,9150665986597812772881),(1271,835656),(1272,14361747481),(1273,38387896282777701094793260),(1274,139103053717710),(1275,572010484829126688),(1276,68725651243061),(1277,4685981954812607651913),(1278,3874254707943854270215715213877254),(1279,990910679572750469),(1280,1013430876733325513),(1281,4575283464424686731308),(1282,7933005263191407755399),(1283,4868332964281059952614886513688712),(1284,4132570628148563394604),(1285,999917329071923353),(1286,1108009767241474203),(1287,563017031214342189),(1288,567505785891504204),(1289,436884902009708561),(1290,1080917243191697440),(1291,508960090515800137),(1292,801724851949117492),(1293,968384431541919892),(1294,4685981958111545188425),(1295,9445746397715198877729),(1296,140202699579488),(1297,9445872508950931865653),(1298,4685981958111478079561),(1299,8117526762517664243845),(1300,972895731307806868),(1301,328789163828887577),(1302,4685981958109867147281),(1303,1315081331319046148),(1304,40134322102289),(1305,9445881489757880590388),(1306,1121528811319910553),(1307,508946894765039624),(1308,572024230469492830),(1309,139104932864213),(1310,14905541237433698803765),(1311,727939572700690847966047551493),(1312,106115691372716),(1313,77077544414117043620905126),(1314,6752080344761731047497),(1315,136904298913985),(1316,8523409190731657134287),(1317,1153045212618539182),(1318,1040455223679312073),(1319,1108004270018969747),(1320,972895730301067411),(1322,1148557009375174839),(1323,12953559214),(1324,562985691710398512),(1325,1153045212618424494),(1326,1107994922022486151),(1327,38387490413869084560539692),(1328,463922444504735782),(1329,72544035183606498027257929),(1330,495452588557656105),(1331,972869339471618183),(1332,1153027619761291424),(1333,572019281995808830),(1334,77380661434348274332541088),(1335,69827377872990),(1336,77380661380305078804144288),(1337,77380144799408473029337248),(1338,9445746396066469306528),(1339,35737685041184),(1340,4990044759106894406187790411268144),(1341,118757994471557),(1342,279807093676060184251115978796),(1343,508946894630821896),(1344,572013783632502857),(1345,9076694401206528942132),(1346,1974392),(1347,1139543209829392544),(1348,1139533859148005463),(1349,1148524020133937318),(1350,1108009218291196117),(1351,124255820685381),(1352,1153060609606951100),(1354,633898146602546530435076145214),(1355,572025879736934494),(1356,124807187562548),(1357,124805576818740),(1359,77380587521266241387331744),(1361,9445818439364641030196),(1362,127005875388551),(1363,138004548583588),(1364,9372026932528314458153),(1365,68009493737162027396350088),(1366,495452589698654246),(1367,9372053980518183764020),(1368,563009333156831302),(1369,9445881522745175892020),(1370,135252212572212),(1371,9408852909568586023105),(1372,1157565307067269232),(1373,1148541614534877394),(1374,12281438247),(1375,572019282331623472),(1376,572025878663061566),(1377,1080943079768596521),(1378,1107986125593821247),(1379,4612194985114704756782),(1380,140200014872628),(1381,140202699579596),(1382,25994561772648603899494406),(1383,140204712927420),(1384,9408947495607329104049),(1385,1121520016569147575),(1386,6494006103054195196039),(1387,19647000130797661356867588),(1388,633902378470275652120437309614),(1389,11053754754097656404162726119832296047181140639748),(1390,103366374359080),(1391,15053106176229332672544),(1392,9445881518900173586611),(1393,4501464970630649184306),(1394,69827377872958),(1395,77380661402831873436532908),(1396,37783101318059662307270660),(1397,1148557007630491841),(1398,4169401060404647960601),(1399,7047444454062500708488),(1400,103366039478324),(1401,382851603159367684),(1402,508960089106317320),(1403,31131979875570177766735876),(1404,35736879570961),(1405,91812442480676),(1406,106115355779217),(1407,218256749305860),(1408,58337164770965571198763100),(1409,69825498669118),(1410,1837530776884428881),(1411,123315119582654135588864081),(1412,572025875844210733),(1413,283757016315666440),(1414,508942496047636512),(1415,558506283218075692),(1416,59929558425677),(1417,53332421550148),(1418,572010485097603104),(1419,633902378470248625024578281678),(1420,1148540514956067020),(1421,8302034751048126169248),(1422,463924642386993193),(1423,51133398310982),(1424,1148536116775346377),(1425,69822679752751),(1426,141304224555120),(1427,572025878663061551),(1428,9298113876332685008950),(1429,508960090381459488),(1430,572019282331623504),(1431,12953329680),(1432,118210252169268),(1433,175375997321260),(1434,4648867771589467684908),(1435,4648867771589669011500),(1436,490945142183379028),(1437,68725651234869),(1438,9408965508355497582782),(1439,69827176046639),(1440,69825296998447),(1442,33852284393686771224117264),(1443,4132503067558626820112),(1444,2576143337577404545406726624821264),(1445,1040453574143418569),(1446,37936372719621),(1447,1108007568553976009),(1448,1148557009375387855),(1449,9408979020803647135934),(1450,279805279438555332391464910852),(1451,9408924967160811806772),(1452,463909248687333417),(1453,247725470450524196),(1454,68725651152941),(1455,68725651284027),(1456,6913015815),(1457,22542136057861),(1458,105007051849766),(1459,141304224686144),(1460,9482446177196128600118),(1461,69521167687169556727668870),(1462,4685981958111276752969),(1463,69825297129531),(1464,138544975421525),(1465,8301958167859664371848),(1466,9408924972110560370878),(1467,990910129817288852),(1468,140204713058492),(1469,360328107062009881),(1470,572025876515348512),(1471,40134926139417),(1472,5172638446277990141194655717916862),(1473,1148557009375043636),(1474,122604070346814),(1475,77077913200375332196450464),(1476,990910129817288756),(1477,105011884277854),(1478,118761684983879),(1479,69826370846779),(1480,8302034751047589240992),(1481,117109935161396),(1482,1148557009375428796),(1483,1107989974220161063),(1484,37782252659740931868966956),(1485,314474553042857120893388791878),(1486,1148557009039925463),(1487,37782068151756253255024684),(1488,1819489987478298665),(1489,4648863265240792809516),(1490,999917878962176183),(1491,7969961829224622252167),(1492,1148539965200310470),(1493,38386863166016085960278060),(1494,68725584339012),(1495,9408947495606255362220),(1496,117110941868084),(1498,116004651442244),(1499,122060287959111),(1500,19647295310230786880356356),(1501,1824027674583752780),(1502,1783495277937418316),(1503,1121517267924459668),(1504,495452588758982663),(1505,563003286044188704),(1506,132504104681649),(1507,959367336950964276),(1508,3763523139638573187076),(1509,1108007568553951303),(1510,1144053407936053374),(1511,117110941712436),(1512,981902929958609095),(1513,6174711827),(1514,1040453574210543817),(1515,463901001410486308),(1516,633902378359595187678180262087),(1517,126452360945775),(1518,1040453574210543748),(1519,8117490733720645304465),(1520,1148557009375371469),(1522,549493036985049138),(1523,12027772588649064611912),(1524,4132561611055247695909),(1525,1643855650264489988),(1526,309518863138878033458666840108),(1527,463906499438460975),(1528,2140070035821533798404),(1529,569519521387309359252769267859),(1530,1148538315999994054),(1531,5172623582532897679568312717508646),(1532,563017030878896181),(1533,140754200223897),(1534,436900845800595473),(1535,968384431541919880),(1536,38386973868998526354579500),(1537,69826370822199),(1538,1139547611433017560),(1539,140204444491929),(1540,140202431152343),(1541,123709353918617),(1542,1139547610023387289),(1543,2576175538829280073255603166199854),(1544,140754468946125),(1545,68726725025845),(1546,1153027620231110816),(1547,9445818456958974992544),(1548,1148550411634352305),(1549,968374536339767428),(1550,508942496047505425),(1551,74356907723996135383269511),(1552,2576145825246096493595024995975200),(1553,8486074299786130366519),(1554,7969714099905478410385),(1555,563017030140862524),(1556,972895730301067430),(1557,9445602263833949544608),(1558,4612194978517903646793),(1559,9187514495383337762963),(1560,572019281996005438),(1561,9445881489759759859872),(1562,69822587381744582301843601),(1563,6510272597),(1564,50583239729158),(1565,68723436593188),(1566,4169401060405856100425),(1567,963886880704634934),(1568,4685936901221664596009),(1569,87971199066245),(1570,1108004270019092678),(1571,50583374045252),(1572,140204712829121),(1573,224855966556164),(1574,405371800319631364),(1575,3394583755666615533608),(1576,9372080965826292457557),(1577,120960709206217),(1578,508963389318750249),(1579,563003284903239712),(1580,508946894630887441),(1581,68725852823612),(1582,508946894765105169),(1583,9408979007059282010313),(1584,563003285842878496),(1585,563000535318634528),(1586,77380661308242536896733344),(1587,6376087637),(1588,140204712886465),(1589,9335178538107838930996),(1590,1126035162276708530),(1591,4169428067157797052452),(1592,140204713058356),(1593,436895898267099168),(1594,4612194960923569856553),(1595,12064742643488042786892),(1596,8302025743298712903840),(1597,1148550411231813822),(1598,1040450275608510599),(1599,1153060607123562689),(1600,46733271146501),(1601,9445818439365111021713),(1602,138000991248478),(1603,3800358072196287201305),(1604,14362787865),(1605,1107991623487602860),(1606,609133602644441458771784704025),(1607,1108004270019068111),(1608,1013428676367425684),(1609,136904097587413),(1610,9445746397715669565593),(1611,972894631594926228),(1612,436884902143926289),(1613,572025878461554743),(1614,9076667379610442629286),(1615,4686022496006085025847),(1616,1013428677710028948),(1617,1013428677844263047),(1618,633902378359608698477062373582),(1619,4686035998007800373303),(1620,139102651064473),(1621,66498963782546636447826065),(1622,138003609223383),(1623,609131486839271778476485845017),(1624,123709353959572),(1625,77380144799408472895103136),(1626,7895855035226115022873),(1627,572025879736934462),(1628,4686035998007666155573),(1629,123709555384467),(1630,633902378359595188228338614447),(1631,562985691106353184),(1632,571992890830938160),(1633,9408852908469007302810),(1634,463922444504735795),(1635,309503447969474753250602401796),(1636,1139534415145738326),(1637,1108007568822436055),(1638,508967236401635369),(1639,1040449724912705683),(1640,1121514514984083508),(1641,8892267504963391987848),(1642,508966136420245521),(1643,117110270623796),(1644,65289927291497307480203399),(1645,549493036447866899),(1646,130299711848496),(1647,119860794851527),(1648,4648863265240792793127),(1649,1117010369560707136),(1650,140204713058524),(1651,309518863249585521697912897580),(1652,140200686051494),(1653,1459212464192790532),(1654,1108009218089877719),(1655,9076694401208206639236),(1656,67103352950431247005548596),(1657,7969961814378463568007),(1658,4612104899925870231596),(1659,75264524615086170844102863),(1660,4648867771589668995111),(1661,508960090381033489),(1662,524930102672417253277450035241),(1663,1121513415942283412),(1664,3557171245),(1665,32946733884743153392984110),(1666,4685878360474359619628),(1667,572024230469156911),(1668,136904298897532),(1669,139104395993140),(1670,83569393803297),(1671,139104395952321),(1672,110016271317448633482649637),(1673,563017029805056045),(1674,614085967227608350223638888593),(1675,77380661380295732351074477),(1676,1013431976379072665),(1677,563003285440143392),(1678,1764713253186938012756388855562244),(1679,563000534983090213),(1680,131957436235919),(1681,563000534513369133),(1682,1139537163924217958),(1683,1148541614467629209),(1684,1153061705292841113),(1685,9408924967162288283820),(1686,118211795820692),(1687,1148557009375518910),(1688,9335178463332792803345),(1689,1139537157682937943),(1690,1130538761300140230),(1691,77078097870495646521802942),(1692,140200014823476),(1693,4686036006804967399511),(1694,572025879535558743),(1695,572024230267854903),(1697,135802303840308),(1698,118209782268051),(1700,508960089911697440),(1701,609131789255712054971575377952),(1702,1153060609606721724),(1703,72845455346594921403482248),(1704,1013431426824708302),(1705,563003285440004149),(1706,9408924968811555397777),(1707,9445881518899099844731),(1708,35738289020960),(1709,382847754331799556),(1710,224306882388053),(1711,100615582687284),(1712,1319596477093814276),(1713,463893304023654407),(1714,9408979023553500029150),(1715,118211795755161),(1716,33539064520742),(1717,56628540219439),(1718,8117549265121832960133),(1719,6644531285),(1721,567506335982895180),(1722,140202431144134),(1723,563017029335531597),(1724,8302034751048126169233),(1725,10773132748769539981316),(1726,1747425245675167748),(1727,8301994206003068993669),(1728,139652338819167),(1729,563003285842878544),(1730,436884902144081945),(1731,37783101318056913595244550),(1732,1148541614467727558),(1733,9445818456959444689056),(1734,53332421533776),(1735,62127776063527),(1736,1139534415213011140),(1737,4575301497517041647692),(1738,563017029805154349),(1739,84023517582450822507331602),(1740,999917878961823879),(1741,999917878961578119),(1742,38388006967750140556378167),(1744,38386900045993434027507756),(1745,4027015221),(1746,123709689569425),(1747,53332622811168),(1748,64684910555972235048960032),(1749,77078356160951921304854741),(1750,4685909879623900274705),(1751,4685981958109330333737),(1752,1144037465621504206),(1754,136904633532488),(1755,508967237542346769),(1756,21460573363691889757585447),(1757,1148557009912447198),(1758,139104932864215),(1759,508967237542551600),(1760,572017632325853246),(1761,14905261978522136944672),(1762,1112515566226948150),(1763,60480052158502),(1764,9445881522749001294017),(1765,572013781216305199),(1766,999917878961954963),(1767,432397796801945676),(1768,68010194893611054184792209),(1769,77379554481079565961142425),(1770,67103352950413652806238343),(1771,14161526967),(1772,432396697558745164),(1773,1783478785128718412),(1774,1648379043718676529),(1775,9334872225705963733044),(1776,9408965508355497320620),(1777,3320796779372850855942),(1778,14362288213),(1779,4990062091780815136696132941717512),(1780,9076870067985174806567),(1781,9371909829592087273534),(1782,10773191302162571132932),(1783,1013432526134952140),(1784,21274247244),(1785,463904850171043881),(1786,3542180230654019043344),(1787,8191327264451435749414),(1788,9224371956932157210771),(1789,463901001410486280),(1790,463918595744276548),(1791,9445881521099398504638),(1792,2324505951910792208401),(1793,314474552120425323471982411820),(1794,1787996129121157170),(1795,87971198992517),(1796,999917328266371217),(1797,9445746397715535364256),(1798,572008833883758630),(1799,252558206272996199300352745478),(1800,1842007985816510510),(1801,1148541614467260563),(1802,563003285440045109),(1803,436884902143983641),(1804,4685936903971114770473),(1805,56629546967087),(1806,238717171281231877),(1807,68726725238869),(1808,140200686051380),(1809,1004372540053184550),(1810,328789163828871193),(1811,4685936913316963606569),(1812,1035941177416278183),(1813,34156250045217882449068076),(1814,69827377856572),(1815,4685981954812271992864),(1816,4686036006804967137335),(1817,40878264100173258244856219515085987865),(1818,38387564200843729929953321),(1819,495452590168531017),(1820,118761551569049),(1822,14160724053),(1823,122604070346862),(1824,436889300391763993),(1825,1787985132931047430),(1826,34088820334630),(1828,508960090515578897),(1829,436891499951816712),(1830,69826370871355),(1831,123709756711113),(1832,360328106927792153),(1833,1040453574143320217),(1834,283753167957860360),(1835,4612194978517299568672),(1836,508942496182009897),(1837,68726725271643),(1838,1824026575072108634),(1839,68726724976693),(1840,309521886228293913815848230958),(1841,1153061708313116735),(1842,5172623587974540044265836049186988),(1843,127005875363892),(1844,572025879736991852),(1845,314474553079804649486953209911),(1846,563012080190865453),(1847,62129789599789),(1848,15053106175678771462188),(1849,1040455223410811033),(1850,4575301489820795904048),(1851,105007723020320),(1852,563017031214809165),(1853,1819524072808636460),(1854,5172628539734992374234409397125310),(1855,508946893221715985),(1856,56629546852399),(1857,1085491219885859022),(1858,67627347927078),(1859,4685981958111478079526),(1860,3800452665382795665449),(1861,463909248888594464),(1862,56631426015279),(1863,972894627769155717),(1864,463924642588205063),(1865,2398355985748178935849),(1866,508950742452011053),(1867,7969930299079092658311),(1869,4575080794195117850661),(1870,563017030140936269),(1871,26391030841351),(1872,441403896880578610),(1873,240189083041065877835476443206),(1874,7674768869354546274446),(1875,68725584339004),(1876,4685896367724969664520),(1877,309521886191296838477745078316),(1878,571987392802971689),(1879,15101305038),(1880,10201260087),(1882,1783487578738401321),(1883,4575080795294830805029),(1884,35737685041193),(1885,9076798001586788524070),(1886,959370085729984564),(1887,4685981958111276572727),(1888,1639378441399410732),(1889,217711691669589),(1890,1751935993403334700),(1891,1837538473264382014),(1892,68726725025851),(1893,563012081197359145),(1894,314474553079804653336518934574),(1895,342312608973602825),(1896,38387970074258145047871564),(1897,4169401049959085973511),(1899,37783433377460240830177313),(1900,9445881521098123124919),(1901,490921499461754888),(1902,3320756242577554317344),(1903,549710667369639997507639894057),(1904,360328106927661061),(1905,19663732835),(1906,69825297096763),(1907,1139532215182164040),(1908,77077323021672859131453593),(1909,123158792028256),(1910,436891499952111624),(1911,27203967216622395755479049),(1912,117106310848599),(1913,69825297080375),(1914,4169459609948582846505),(1915,222855504012178968679329153063),(1916,571990141984759834),(1917,3136315827283694764036),(1918,15101304956),(1919,30240126869509),(1920,563000536124137532),(1922,68726725247027),(1923,436884902009765913),(1924,37783433273873050347356204),(1925,7231862351355404419205),(1926,15053052124237241294896),(1927,1148557008100139191),(1928,8523368657784918917252),(1929,563009333223759925),(1930,4612194978516494032937),(1931,508966136890007593),(1932,77380661294669605875671081),(1933,139103322218702),(1934,1819489987679658030),(1935,124807187431476),(1936,77380661402831324217827543),(1937,123152819339360),(1938,132501352529944),(1939,38388006891177951707627582),(1940,869299194304921649),(1941,2039910),(1942,122608030015634),(1943,328789163828887559),(1944,563000534983155748),(1945,1646704),(1946,917576),(1947,10805780496),(1948,13429734148748377497644),(1949,309519165997544753621161607209),(1950,2535578531971291479010751478612009),(1951,8302039254097997709509),(1952,51132995616845),(1953,9445746397715736690841),(1954,140204578554060),(1955,1153060609606762702),(1956,1153060609606721729),(1957,38386973868998525683179524),(1958,76774685215916594054185033),(1959,140204443902048),(1960,2039920),(1961,46734747705349),(1962,40136536694801),(1963,4685936895723972141081),(1964,38388006895683750626517045),(1965,3320796784320921616390),(1966,508967235126427693),(1967,29140413915141),(1968,572013781216280623),(1969,15101239449),(1970,1139547610023141430),(1971,553978492522766369),(1972,1787959292192882713),(1973,1139542655241158743),(1974,3557064723),(1975,4132561604457372418052),(1976,378854689120229923381209129013),(1977,1892472),(1978,127006546518188),(1979,8855396532612066312278),(1980,4612068869479583825964),(1981,77380661380305078736838828),(1982,1144030862041358423),(1983,118210453495860),(1984,9335137974922383663249),(1985,571992889958408224),(1986,1144031967324389497),(1987,14363033721),(1988,104465886683271),(1989,9076811512942943649996),(1990,9445818456959444689089),(1992,255036504203215198506912636946),(1993,59927410679853),(1994,69827377405997),(1995,1139533865389334624),(1996,1974344),(1997,136903762026520),(1998,860271098221568048),(1999,141303955857504),(2000,136903762042976),(2001,103366038814757),(2002,314470925711986937148620578848),(2003,1842040971433844782),(2004,37783101264014815430705177),(2005,572024230469304367),(2006,544997682218082321),(2007,1121517267924459716),(2008,37478951158557066876256294),(2009,9445746397715736674457),(2010,32988905971753),(2011,37480279495284754272059424),(2012,4169459592355054501933),(2014,4169401045560502591513),(2015,4686026990259326861388),(2016,1787959291387576345),(2017,106113677205529),(2018,77379554490089513793355921),(2019,1148550411231912081),(2020,972895731307413637),(2021,572019281391910959),(2022,4612127419023585878035),(2023,14295408692),(2024,1148554810687758552),(2025,563003286044237856),(2026,8389091381),(2027,4685981958108189401125),(2028,314474553411859554713058508853),(2029,4612235519709502054408),(2030,60480052420646),(2031,123709488275657),(2032,1153061708313092311),(2033,4686035973815725793318),(2034,139103320932406),(2035,572025328839942191),(2036,1139545960756207829),(2037,3800416635486935908356),(2039,13429792697192867651637),(2040,216195324518277127),(2041,2576175541549990442262565954912314),(2043,4685981958110337048617),(2044,139100167544884),(2045,61026586763311),(2046,4169324478868675223593),(2047,172882053839338139600892095113155341262872),(2048,139102583955577),(2049,3320756231031339917316),(2050,314474553079696555398241140782),(2051,270246217769164845),(2052,508967238280945737),(2053,8302034750498168823961),(2054,720660062952104071),(2055,1017903683054829653),(2056,136904298946775),(2057,572019281995890735),(2058,436895898267099206),(2059,314474553042884143591335829577),(2060,572017632728195119),(2061,633902377437149883854595858484),(2062,74223209586761),(2063,572025879065509935),(2064,999917328065290387),(2065,34088551882759),(2066,50583239761993),(2067,121501739720710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613440 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4120d8c56f0f75 0x5040b786970c2e 0x11143e240918122 0x246010809101f6) (w 0x840efc3d70f9d 0x83e6488090841b 0x83c23784790419 0x11046f540918122)) (q (w 0x2f1419982eb0f92 0x11f42da87d304be 0x3343e8816f0882 0x33608280210122) (w 0x33413b86910049 0x960a0809104fa 0x3363e8868b1521 0x21e2106c12f1785))) (q (q (w 0xcca107cbc504be 0x1874106820f1716 0x8340f287c4841b 0x24401287c91b02) (w 0x1f4c010844102de 0x2440b480cd02de 0x30ac12f82768043 0x244010814f0d2a)) (q (w 0x15a4412402184fa 0x230c16b8020804b 0x1ae03587ba8043 0x1efa048c9e31e9d) (w 0x2092066c47911c2 0x1e4c108856d145a 0x28d43c18a69109a 0x334425880510a6)))) (q (q (q (w 0x5a6048855d0282 0x21620b7c4411e99 0x104c2ae816f13f6 0x298a0b7c4af0122) (w 0x1aec27287bf146a 0x104c07a855d02de 0x20ba0b7c1690122 0x5bc2b988271a76)) (q (w 0x15b40b480910aba 0x2444f18f9e8123 0x10f4761888e8123 0x25a404884131ea6) (w 0x5a633e86188123 0x33cc6178a7b001d 0x1746fd880c82df 0x11a42ae816e841b))) (q (q (w 0x1eec554820c82df 0x1e7442c85c30ade 0x15740a0816f02d2 0x2443e3860508d2) (w 0x217a0b4c9690706 0x1f1c23489210ace 0x3a0b4c1690122 0x15746178a7b024e)) (q (w 0x1f1c093c14b08d2 0x5a44b483830122 0x134c2008dd282d3 0x83654b87ca82df) (w 0x1f2c3c382291459 0x15bc09387bb0aba 0x3d441c180910f8e 0x1f42048c96902d2))))) (q (q (q (q (w 0x24433787c713b6 0x2b4c3df40918f8a 0x2442398e38824f 0x5a60f287fe8123) (w 0x1bda107c299171d 0xc9c19582ef043a 0x79a11acf831c22 0x118c224426b8482)) (q (w 0xb665048d3e854f 0x2cb218ccfe71a0d 0x62c152437f8afa 0x1df4578801f05a2) (w 0x3c9a152c16504ba 0x5c49a84ab0966 0x2b221cfc7d30fa2 0x230c12e827705c2))) (q (q (w 0x100c75242779a1a 0x4a425086708853 0x3abc2df83a50ec2 0x2a412183f90806) (w 0xfc01d808715aa 0x102c4b183a48487 0x14841d1444998f6 0xfe420583a50842)) (q (w 0x11f65b980af0ec2 0x6f410184a11bc1 0x36c09288870ec2 0x133c00680a50806) (w 0x3d146f040a59f9e 0x1f7c125820307b6 0x2a404380890ec2 0x133c7e7847d014a)))) (q (q (q (w 0x3443be40a58c1a 0x30430686328407 0x247418d8203001e 0x77c3e342038f3e) (w 0x349c237847903bf 0x34e40ce804314ce 0x4bc3e4860d156a 0x10e101879f04ee)) (q (w 0x6ac3e180471555 0x19fc3e682271456 0x10a41d242038cda 0x82410184f109ee) (w 0x6740fe8313040e 0x4b20fec7bb02e6 0x7f4148412d92ce 0x9743f1860d025e))) (q (q (w 0x24044d741fd8086 0xe941fc8095015a 0x21c17084c309a6 0xf402080a8812b) (w 0x1f1c2278d750a42 0x127c33d87cf002e 0x3cb408a87df0746 0x25406d81290f8a)) (q (w 0xc4418982e1010e 0x106006860d1212 0x1484224824b015d 0x13d46cc8d750cd6) (w 0x90c00b89870f8e 0x1f3c05282cf0f8a 0x1fac01d803f0326 0x7f4020829512ca)))))) (q (q (q (q (q (w 0x4bc18d825d0fc6 0x3a020c0430c1a 0x23ac0c78293018a 0x10443382911592) (w 0x4d43e4860d04ba 0x34343e440418086 0x2560cd80408087 0x1e443cc80170f1d)) (q (w 0x118c23781de814b 0x230c097801d020a 0x2a617487c8803b 0x1f2206dc60701d9) (w 0xc840d64193803a 0x1dc3e387bb1582 0x5c43c841df808e 0x4dc0ef87950f1a))) (q (q (w 0x117448387d10202 0x1f4c097810508e2 0x2e4c7338bc702a6 0x64c461809504ba) (w 0x34543098aae8327 0x230c0c980a901b6 0x7418d8095025e 0x7444698b24803b)) (q (w 0x219c55a817305d6 0x2a9430987cb124a 0xb944d7800f0cc6 0x3bf44718971088a) (w 0x38f20c9c25d0fa2 0x137c2d2845519ea 0x21ac5728753052e 0x219c55a82eb062e)))) (q (q (q (w 0x9745528a5d0f96 0x7463e9861d0636 0x1ad20efc19b0339 0x21a400780c5084e) (w 0x5c3e3892503be 0xacc18d83170556 0xbac31a8501073e 0x2ad404a87d30326)) (q (w 0x64c00b87c703a2 0x74643380950fa6 0x25418d8fcf155d 0x37620e8c1d10f8a) (w 0x2c7c6ec41df89ce 0x38b41b183b303fb 0xacc3e18203926a 0x3f3c21c88c508d6))) (q (q (w 0x1f1c00b87c5099e 0x17bc30886130f96 0x2543e9819303a2 0x74600e80430a02) (w 0x1e7a103c01d0085 0x1f1a00ec7e3003a 0x1f4c3e587cd0e8e 0x2bc20480ab0f86)) (q (w 0xec01f818f03ae 0x254097831b001e 0x31406b82eb0aba 0x2ad42b382cf135e) (w 0x181c4b280db0522 0x74103809504ba 0x2b9200ec1d10f9e 0x129418f89750b8a))))) (q (q (q (q (w 0x4bc1ee85290236 0x2ae63384e8812b 0x237c15288e3001d 0x2b3c0c987d2818b) (w 0x234a06dc7d105ca 0x2494433817305d6 0x46e30987210fa6 0x89c70b82eb10cd)) (q (w 0x66c3e5811b0f76 0x3bd43e1411b8c26 0x1f220c9c59f0ada 0x36e3e880db0236) (w 0x1f4c3e48e2f12d1 0x1fb43e783051476 0x7406d87c70cc6 0x3e0c16340db8fa2))) (q (q (w 0x1f4c1938d59052e 0x2ad463882eb062e 0x184c00e831b10ce 0x1f3c3f687bb0f8e) (w 0x1f4406d87cd0ace 0x1fb43e38613018a 0x36c3e685670f9e 0x30e2062c25d0fa2)) (q (w 0x284206dcd6f16c2 0xf9409a850f1f4a 0x2a9c326411b802e 0x75e8118c3883a3) (w 0x2b12103cc5b1fa5 0x15d43dd42098c26 0x92e010879e8487 0x310a13bcd251071)))) (q (q (q (w 0x182c7904293827e 0xa9633f852e852f 0x3362188c60912a1 0x11e47e8431788ce) (w 0xe8e2028cd2873f 0x3c2a1edc4fb17a9 0x117c63243f980de 0x102623188a68807)) (q (w 0x1e0a214c55d1949 0x18a423a4449828a 0x11d612e8c9c88e3 0x3dea23ec42717e5) (w 0x181c60f449f8cfe 0x130623388968943 0x2e02266c02119e1 0xaf450c44fd8aba))) (q (q (w 0x14be30588e48a43 0x4062296c1470a59 0x157473e456f83de 0x15d62d18ac68ae7) (w 0x1ba22abc6090aad 0x187445a45bd895e 0x175e09f8c248b7f 0x230a30bc1591a39)) (q (w 0x8ec3dd46439ee2 0x8f611e87ba8477 0x1eea0b0c1610f75 0x9143dd42338466) (w 0x91e12387ba848b 0x1eea2bbc5770f75 0x15c43dd456b8ad6 0x15962b287ba8ae3))))))) (q (q (q (q (q (q (w 0x1eea03bc0770f75 0x1cc3dd407b80f6 0x1a603487ba80e7 0x1eea0b2c1650f75) (w 0x6343dd418b8316 0x6460c887ba831b 0x1eea0b1c1630f75 0x6cc3dd418f831e)) (q (w 0x6760cf819c8367 0x1f22bcc19f0af1 0x67c03f407d833e 0x67e00687ee80ff) (w 0x27b2348c0171b39 0x170c3a646b58b86 0x1ba612b8ffe8d77 0x1c861608edb1c59))) (q (q (w 0x1d1e40781e51021 0xa323a6c18f001d 0x34a23aac60d15c2 0xe4a3bec681048e) (w 0x26e431e478387ce 0x54c29e857b0f1f 0x9742da453d84e6 0x1e460c8828a8b6b)) (q (w 0xa23c9cf9513a1 0x316c2dd4029967e 0x1eee0398c1a8f33 0x1a943efc2551bd9) (w 0x17dc2ab47eb8db2 0x155e6eb8ce912b6 0x236a3f7cbd30d5d 0x187425885031f56)))) (q (q (q (w 0x1ec404888169073 0xc0ae48698aba 0x1ac435680ef0dae 0x9c478e82b50576) (w 0x944144818304de 0x21b62578f128307 0x250c1ba818f1851 0x1ee03d8467020e)) (q (w 0x267a43cc6751205 0x64454545958b2a 0x225e03f8200910f 0xe605880390159) (w 0x1fa058cf5f1899 0x1a0c3e9401f803e 0x1bc42088e0480ff 0x1582453c2b90872))) (q (q (w 0x123c1ca8ef9072e 0x38b449a857d0b8a 0x1a142cf87cb114e 0x33c5848691067e) (w 0x18742378c0b099e 0x1f443e687c50f86 0x123e1288501002e 0x35fa061c0c30209)) (q (w 0x27f47c448a780e6 0x424007802d00d6 0x53c23780c30046 0x22d62378e388047) (w 0x25ec2f282b904dd 0xd8c50e8a0f1cf2 0x1f343e1861d0b3e 0x2f6c3e648c58fa2))))) (q (q (q (q (w 0xd8c70d48c995ca 0x1a544628ae50f86 0x167c3e388df8d1a 0x1f2c346807f0fa2) (w 0x23142d288de91cb 0x1f44472884310aa 0x1fe03f868d0d2a 0x1a364358fd513a1)) (q (w 0x231630e8a0f136e 0x368246fc4470885 0x237c30e8a0f1faa 0x23963e187ed0fa2) (w 0x91419d856100fd 0xfa4515878702a2 0x341c7d582eb03e2 0xa0c3e088e5167e))) (q (q (w 0x360446f87c90e66 0x1e7c328844109ce 0x1f0c3f687d10c3a 0xa0e7ea88da80ff) (w 0x9cc2e280190729 0x10ec35482bd17f2 0x237e50786f113a2 0x39446f8b6f1189)) (q (w 0x26dc43580e101ce 0x1f0c30e807f14de 0x1fe3f6879f0fa2 0x23163db801b0f55) (w 0x1104050801b04ed 0xbac2fd88a88143 0x18440c8828b0522 0x424035800e8c23)))) (q (q (q (w 0x2284061c8a70186 0x2ce45fc48a188de 0x22843e082bd126a 0x1f443e287c90c3a) (w 0x18442738d810fda 0x1762450c4410ca2 0x25ec1cb81ab06ca 0xf0c17782270afa)) (q (w 0xaf428a8bf90b7e 0x1fb43e887c10c3a 0x27447ed8e02914f 0x1e1a1cbc61d072e) (w 0x8c35a86970892 0x194430a8935094a 0x1f4430e8a0f0b86 0x22d459387c88047))) (q (q (w 0x283c01182b9072e 0x1fb43e887c50c3a 0x9fc45088a70636 0x27ec2548f588047) (w 0x1efc24787c909ca 0x1fc2e187ed0fa2 0x1f0c00b807f0046 0x6c41040238f96)) (q (w 0x153c55e88c880ff 0x1fb43e887c306c6 0x8c2cf853f0b86 0x1f4434887be872f) (w 0xe5c011859f0fda 0xe5e7ea86ec8047 0x41453d8cf31281 0xa2a348c141091f)))))) (q (q (q (q (q (w 0x323c17348a1831e 0xb9e309841f188a 0xcea453c7fb0f49 0x23f41ab48a9861a) (w 0x2fd4263811286af 0x1132089cb2106ae 0xdcc2fe85f90a3a 0x9f2263c60b115e)) (q (w 0x198430c451d8566 0x2e942288e290516 0x17e664786010aba 0xc4c3308d990339) (w 0x238414888f10362 0x3a457c6010aba 0x108e2fe84230942 0x16742f28b651679))) (q (q (w 0x12860be8a65163a 0xaba464c0731d1d 0x63c67448df86ba 0x23ae1868b3091cb) (w 0xfec26f81731bed 0x10e21fdc59f0dc2 0x2e3453549039b62 0x388c76f491d9862)) (q (w 0xf461e88e289243 0x24fe068816504f9 0xdac5e384230a71 0x258e26d8c5292a3) (w 0x6724b8c03d1889 0x9946a2828f040a 0x25466af8950840b 0x414084806b1259)))) (q (q (q (w 0x424035894292f7 0x62c0e14987820a 0x1d9c48482630516 0xd0c3628ae493b7) (w 0x59c4ae46c586c6 0xbcc4cc834692bb 0x27b611981c293c7 0x23424fdc26512b5)) (q (w 0xae430b49fd8032 0x173230bc8d110ee 0x212a50ccecb12aa 0x4ec7224a1d8ab6) (w 0x287251ac21d1742 0xecc4d44a1d82fa 0x9742908b0c9477 0xbd480f4521803a))) (q (q (w 0x2976002875c94a7 0x3872531c0e10875 0x91c4934a6780a6 0x271c0c58474924f) (w 0xee465e447585aa 0x163c45b864705a2 0x132467243b98c52 0xd144e9458f96a2)) (q (w 0x16cc0c587548c8f 0x271e22e88908eab 0x274e0d9815311a1 0x3c52883d11b99) (w 0x1ac03980ff0f76 0xf46301864881ff 0x27d427c897d1119 0x26fa238caeb08e2))))) (q (q (q (q (w 0x8946fd464982fa 0x1332446c05d0f77 0x1fec3ff44cd9506 0x1fec400497d8792) (w 0x78a4dfc8110792 0x13d430583111e36 0xacc19f891e83c7 0x3d0a4fac8d71446)) (q (w 0x129406d4a2387ee 0x244e489800e94d7 0xe945e885b103b9 0x13d420384d30986) (w 0xa5c20483a483bb 0x115c55d42a7854e 0x31ec7a2866a880f 0x2a0e1fb8d168813))) (q (q (w 0x1674440c8811b11 0x13d478c864906c2 0x32cc77483a49517 0x14a2548c46f029e) (w 0x176a25fc4bf09e2 0x53c06144f18b26 0x106405840c388de 0xe92058c8650bce)) (q (w 0x53c5398a7502de 0x2bc1de80a682df 0x167469085d30422 0x9bc4b68326814f) (w 0x1444252864d0566 0xa821dec2670152 0x18a430583bd047a 0x58c3e487c113b6)))) (q (q (q (w 0x1a7c3df89db0b2e 0x59c3f041638c2a 0x58e30a869f02c6 0x1ac039c073001d) (w 0x1a7c0b1866280d7 0x5844d741638c2a 0x306060863282c3 0x18cc69c80d10e99)) (q (w 0x2602150c60d0182 0x319c08d43bd8d5e 0x46e63987cd132e 0x46c4148d3100c9) (w 0x1ef401787eb0d6e 0x3434314879f01f2 0x1f24032c7c10f8a 0x46e0b186150d3e))) (q (q (w 0x24920b1c0810975 0xb8c0b0418f831e 0x62c1688adc82c3 0x9740b08909051a) (w 0x1a7c3df860d0236 0x1d6c276411b8c2a 0xf944cb89810a22 0xbac22086510f9a)) (q (w 0x1f0c30581bd15b2 0x21c1e783a482c3 0x2a42cd8077047a 0x5840df81bd025e) (w 0xa5c3df89db0f82 0x58633187c90236 0x1f341f28b710a21 0x38543e8418b8f86)))))))) (q (q (q (q (q (q (q (w 0x5843e087c5047b 0x2acc56e41618f92 0x58415087be851b 0x12bc6d4884282c3) (w 0x743e487c5002e 0x1f14686818a8543 0x5843e480650f82 0x63c4b3895c80cb)) (q (w 0x27aa0b0c7bf00ca 0xa340b087d10542 0x19608d87bf00ca 0x265c288848905b9) (w 0x9445f78c7307ca 0x1f0c3e587cd0237 0x2fbc18f818282c3 0x1f2c43b818b84a2))) (q (q (w 0x60a0b0c44102c2 0x582146c25117de 0x3a520b0c7c501ea 0x5843e042a18392) (w 0x9ba0b0c7c900ca 0x210c411811b0316 0x94407a80171082 0x340c195411b93d6)) (q (w 0x8ac3b58cd50e9e 0x2fbc1f28061026e 0x208441a88371062 0x27ac12880f50236) (w 0x46e03281610f92 0x28420b0c1670365 0x31cc4cb85110912 0x267a0c5c3e5002e)))) (q (q (q (w 0x15ec25282d185ca 0xbac19085d50972 0xf94314860b0c2a 0x403449f800e85bb) (w 0x1e1c46182e511c6 0x1944698818b025e 0xb8e3e687d10c52 0x29c0b389b10ccd)) (q (w 0x4bc3c388c300ee 0xf94616851109be 0x1f34257874f0c16 0x185417186350d3e) (w 0x1f143e180170f8e 0x29e3e487c10236 0x1b5a08dc0df0779 0x62a171ca2f13c2))) (q (q (w 0x1f3405380430ca2 0x20450843bd8f86 0x1944220844d06c2 0x4d44cb848909be) (w 0x20c41b18162879f 0x4d44cb8489079e 0x12c40738a1082c7 0x4d44cb848902c6)) (q (w 0x1eac41a883715da 0x19432883bd1042 0x1f0430a80a7090a 0x1e6428640658f92) (w 0x192053c2bd095e 0x29dc5f840658ad6 0x4d400e87a482c7 0xf3e2458ea0877b))))) (q (q (q (q (w 0x1f422cdc1430211 0x118c2cd45db8e0e 0x1946f28e1300d6 0x13541e685288b37) (w 0x13d433b87771236 0x176e2ed8064879b 0x29433b84d50a59 0x12043d687d11eaa)) (q (w 0x19400b86150bb6 0x73c80140a58b36 0x260c60982730966 0x29415e8ea71902) (w 0x17845079002814b 0x3204753826f04e6 0x2ccc17e448190de 0xe144bc854a85fb))) (q (q (w 0xeac2e681eb1d02 0x12ac31c8cf51c56 0x3f5424082c1189e 0x2064383881d10de) (w 0x18540528ce3102e 0x3b9c29740a580ca 0x5c411882d0a02 0x247c5748c1289ab)) (q (w 0xaf475388291902 0x194052880f09aa 0x19dc3148922814b 0x29403287d109ab) (w 0x3754039810a8a5f 0x384c23188c30286 0x19603280a509ea 0x1ce4b3818f0f7d)))) (q (q (q (w 0x1ce039895d0f7d 0x1b241ca8345000d 0xa8c2e5811101ee 0x3a9c3108ec904ae) (w 0x51c3c3400781be 0x4464378b9e8217 0x38c06f85df1eb5 0xbb47538111132a)) (q (w 0x4463cf807305e2 0x3b2400385c71781 0xc9c736886f173e 0x4443e583250436) (w 0x1e3e6879f00e6 0x178c1c286390859 0x3a3474585d30b9e 0xc7c18e8ba30b42))) (q (q (w 0x1efa039c2b7057e 0x3e2088c2b315ba 0xa8e4b786f10876 0x361c61c8e1f0755) (w 0x37c151832301c6 0x4443e582bf056e 0x1943cf80070f9a 0x1e6f2852f014a)) (q (w 0x1f02032c38b0861 0xa3a003c7c3000e 0x1c3e240a59cee 0xac418a40078ad6) (w 0x130c7f08cc30b66 0x182c27a867f084a 0x12942d8899c8223 0x1f9451842a3874a)))))) (q (q (q (q (q (w 0xac653582cd0f16 0x50418ac23b1865 0x1c33c8d2905be 0x1ac70343858fa2) (w 0x23944fd8425801e 0x1462261c7bf0282 0xccc108823b0466 0x146417581d68a33)) (q (w 0x12bc1f288770566 0x5043e487cd0c16 0xe143e184c30042 0x2bac7a34385800e) (w 0x30243e886790c52 0x18541c28485000e 0x1f0c25780da870b 0xe161c287cb0f92))) (q (q (w 0x295a261c58f0fa1 0x15ac1c245198eaa 0x14be45387b6870b 0x194418189490fa1) (w 0x38ac1ee85cc8b37 0x12942558639156e 0x21bc24082c1189e 0x182c0ec8fd51012)) (q (w 0x764403448189ea 0x1206305859b0902 0x52416b83150679 0x120624083158d06) (w 0x27b22cdc3c90fa1 0x19ac19c86310476 0x176e0288a7e8b67 0x1f2c0c08cf5189d)))) (q (q (q (w 0x3f0c2d982eb12c2 0x21dc15982c10572 0x355a2d9c6830f3e 0xacc16a863f0612) (w 0x166c2d983148d6f 0xa9c27a860b0902 0x1f0c00383850d06 0x2bd2003c7c50ad6)) (q (w 0x29f2153c9fd0836 0xc5625484b10c72 0x1e3e280071bc9 0x267a1c2ca4f001d) (w 0x13ec1d2841b8776 0x47c60488e9089a 0x119c05f80cb023a 0x2ffc2338615020e))) (q (q (w 0x2ffc09780a70fa2 0x348c5f640a78f82 0x8ac6db448184a2 0x13e42c886dc8457) (w 0x2d4426483a50c9e 0x164643c8a550cea 0x10c42568d611bd9 0x1b0c12a841717a6)) (q (w 0x1a2cdc7bd005e 0x19fc0ee40078ae2 0x10bc208888483bb 0x3e2a2d9c4a51d5e) (w 0x117c5c8860b18f2 0x26a460946dd89ea 0x1c5c5d1474d9faa 0x1f3238bcfd504de))))) (q (q (q (q (w 0x133469347558486 0x1752266c4f50c16 0x3d1a3bbce1f1732 0x19e43148aeb052e) (w 0x2bac14b85168f33 0x91446745178cf2 0x145e30185168f5b 0x52419d82331495)) (q (w 0x1e2b080068677 0x1bc20f1c67703c5 0xf945aa47e59ed2 0x132442747eb854e) (w 0x1efa188c6790622 0x198c3e8484f8336 0x86c7ea86f690f3 0x4d47838adf197e))) (q (q (w 0x376c4cb421b857a 0x1fd46f0488598ae 0x17c20dec1bd0626 0x65e4788b3d032e) (w 0x30e2189c17f1e5d 0xc4c3fc8e111aba 0x39643e5822707ca 0x1674314867105d6)) (q (w 0x9322f8c2271b7e 0x142c3fac4a7095a 0xf942ea85f109be 0x1f0c3058635044e) (w 0x17c600387c90f9a 0x234159812b0055 0xcac26e81c106a6 0xdbc47488731286)))) (q (q (q (w 0x113445c8ac317a2 0x18a40038e091b9a 0x382405484671812 0x129c58783aa8057) (w 0x2c3428682bb056a 0xba2046c2270c6a 0xe941d3808d06a2 0x302401584df09f6)) (q (w 0x17c423380070f7e 0x319c4b5402b8f96 0x124361808d082e 0x10c5b180f91a92) (w 0x23607d87cb0f3e 0x232095c1bd032d 0x17c41c180070056 0x12e2015c7c90f9a))) (q (q (w 0x89c1f285d50fea 0x3ec01587c6811b 0x232015c7c9047a 0x1f2c3e18df305d6) (w 0x23630586290c6a 0x1bc40538aff0f3d 0xbb40aa8159008e 0x2fbc6f98c6f1bf6)) (q (w 0xac18d82510f96 0xac0468007044e 0x1f243e68663000e 0xd8469a866a811b) (w 0x182c6f98f1905d6 0x65e046823c814f 0x2340cb89bb10a1 0xd9c769402b8056))))))) (q (q (q (q (q (q (w 0x65e01587c0811b 0x65c07d87990f8d 0x1f4461687c28383 0x17dc095435389be) (w 0xc0c3df895b0257 0x65c0e083530ca2 0x56420a8ae8832f 0x270435588f30866)) (q (w 0x65c1c187d1095e 0x5c3e380070382 0x3aec47987d0832f 0xdbe0be860b06a6) (w 0x11342fa83610941 0x1e1a25cc60b089e 0x142c1f58643125e 0x12bc0a084b909be))) (q (q (w 0xdbc1c184670fa2 0xd4c24284b886df 0x3bea26ec0070c2a 0x1edc7af80df01c6) (w 0x182c75d88f304a2 0x1a8421945f182fa 0xe9c7af80df01c6 0x1f441d2879f095e)) (q (w 0xe0c2f884fb09f2 0xac3e0836f09ba 0x65c12880070382 0x5647f5402b8f96) (w 0xdbe00b88d111e6 0x38c219857d0d41 0xdbc4e080db1ebe 0x1f4442084af17a6)))) (q (q (q (w 0x5c0cb82510056 0x1f243e681c1000e 0x173c2bd8b9c8057 0x13d43058d650b3a) (w 0x1f0400382270fa2 0x1c5c63a41978056 0x1f0432882bd0786 0x68a0cbc007032e)) (q (w 0x1a0c27a81c1861a 0x65e3df81970056 0x1f441b7c9bb0f81 0x29c33b868309bb) (w 0x1c01584f5032e 0xae6f287cb0f9a 0x173c0cbc57b133d 0x16746df87c88be3))) (q (q (w 0x89c72c82eb0ae6 0xddc71e84548c87 0x15ec4cf84a50992 0x182430a83e51e2e) (w 0xacc0038f0f0056 0x3c3c01586430f92 0x1f043e180070f7e 0xac72987bf1e1e)) (q (w 0x1c5e127826e8d43 0x250c453c13f17bd 0x1c240ca819905a6 0x396417482eb0e2e) (w 0x65c78b4195961a 0x1f2418d861507ca 0x333c439841a832f 0x65c3e1837308ce))))) (q (q (q (q (w 0x1f2426481950566 0x1c01586150636 0x13ec27c83a50f7e 0x19e445b41958d42) (w 0xe940ca87c113ca 0xac35084fb09f2 0xb4e1868556832b 0x68a0cac1950fa1)) (q (w 0xc6c63a869f05d6 0xb4c3e041a38c6a 0x1f220d1c6150346 0x80211ec635047a) (w 0x119c03c84c70332 0xb4e407878b0112 0x21d41338085001d 0x33a47ba83310332))) (q (q (w 0xfac09782d313f6 0x30b4285850d07ba 0x3cb40914085895e 0x98c16d808f1286) (w 0x33a44ad8f750332 0x21440a814113f6 0x13ec27c83a5047a 0x1efc0ca81a309be)) (q (w 0x2552042c0070056 0x36fc15d82b51ffa 0x14fc328864307ca 0x89c18d80850056) (w 0xac72987c3000e 0x55450141958f92 0xacc72c826d05da 0xf940cb8ffd1e2e)))) (q (q (q (w 0x13243ea83a704a2 0x13ec1d2802b0fa2 0x26ec3e4800709f2 0x3a0cac085032a) (w 0xe946fc8d7506fa 0x1f020cbc3a50c5e 0x65401581a38622 0x9b61508b36847b)) (q (w 0x309a11ec23d0fa1 0xba615c82d38c42 0x2cd446382171d3d 0x2f4c17485a712c2) (w 0x194411e83c7095e 0x65412880f50882 0x21600380851dfe 0x2f4c3548b3b0de1))) (q (q (w 0x21604287c8832b 0x15ca11ec1a30fa1 0x265a188c31b1f3a 0xc4426f83318086) (w 0x1c1138dbf0b3a 0x8f4042802b0faa 0x38cc3e1423d8056 0x10442af848506a6)) (q (w 0x18d430a879f11e6 0x1c0158609047a 0x169a042c7c9010a 0x331a11eca2b01be) (w 0x1f32188ca2b01be 0xe841d24085810a 0x2f742318e731812 0x21427a802b08c6)))))) (q (q (q (q (q (w 0x2140f1802a87d7 0x28ac3e141e38fa2 0x12945d1830703e2 0x1e7c3f189831b46) (w 0xaf41e18c75161a 0x1c27a8651044e 0x1f0434181c0860f 0x13d40f183070f7e)) (q (w 0x78a0e0c3eb010a 0x3ad2183c1c11376 0x1b72188c31115fe 0x3f54188880f0b66) (w 0x1e9c48588771ebe 0x3f54188441b84a2 0x1f0c43b8f5f098f 0x1a0c3ac84030f3e))) (q (q (w 0x9440f183070836 0x182400383eb0382 0x1f3404285010056 0x23c2015c0170f8e) (w 0x21612e801d11f2 0xb740e78fb11cb1 0xf940c587f91e2e 0x1f2c3e18c6f02fa)) (q (w 0x2143df80210ca2 0xac3e88007044e 0x13e41a883a48317 0x1f2c3c384b909f6) (w 0x2143df818b08ce 0x18a40038d31044e 0x2163e4802b0fa2 0x3c7c6f3804d1871)))) (q (q (q (w 0xb94461864d094a 0x36fc78b859d0af6 0x89c314860b07ca 0xefc168418b8fa2) (w 0xe941dd83ff0982 0x119c1ed807917ea 0x1e1c0c587c306e6 0x18a469880210c2a)) (q (w 0xac04280070fa2 0xac01087c10f92 0x1e7c06287be810b 0x173c0e982c712de) (w 0xbac14c8b3d0b3a 0x89c0218b0d0652 0x18a40158007010a 0x143425285948317))) (q (q (w 0xacc18d86150383 0x2b2c02187c9161a 0x1c042818b09be 0x16245f58b1283c7) (w 0x36fc2e781d3161e 0x78e0f187d085a3 0x78c01585170f81 0x3dc6fd41e38fa2)) (q (w 0x78c0c581a285bb 0x2c3415981c08317 0xf143e086150086 0x1c0c584df1596) (w 0x1f443e480850056 0x62e6338a10810b 0x11043288d1b0a1a 0x3aec47941a3895e))))) (q (q (q (q (w 0x78e3e581c182fa 0x68c305801d0f7e 0xb96003802b010a 0x1e44618a050401) (w 0x10c054808907fe 0xb9427d8acb06a6 0x18d401581a3025e 0x843e041a3810a)) (q (w 0xb9647587be8403 0x78c0d187c10056 0x78e042860b000e 0x270447985c51fb9) (w 0x12bc28582e502fa 0x78c26f87c10f96 0x214003802b0346 0x10cc2e58f3a8347))) (q (q (w 0x78e1f284af1382 0x62a172c01d0f7d 0x12bc78b850b0afa 0x23cc20a81e2860f) (w 0x78e2208651060e 0xc1e257900f1381 0xd465d68a8f1c3d 0x1c01581e30401)) (q (w 0xdce3cf81e3810a 0xe0c4c78485176d 0x78c00387d50c2a 0xd4a0f1c3730346) (w 0x18d40d181e30abe 0xb72042c7c9010a 0x18e43f741a3844e 0xafc15b813b0eee)))) (q (q (q (w 0x89c4b78b0d0652 0x2cf20f1cb6301c6 0x125c2db86310556 0x13d409681231d5e) (w 0xe92004c0830012 0x4b62fa862f1492 0xb3c2dc8aef1679 0x13d403780830012)) (q (w 0xe8409680d11c26 0xf6c1d2406f88c6 0x13343df40d1949a 0x4b6015808508c6) (w 0x28da155c4f50971 0x209c3ca8361008e 0x12e422685d70206 0xac4618007025a))) (q (q (w 0x21470984f508c6 0x1bc7d68786825b 0x3c003812d0f86 0x118c01588c31baa) (w 0x251c0428e1309ea 0x2142318e131186 0x1be04281430056 0x4b627a8c091219)) (q (w 0x13d42db83771101 0x117c5c880d085bb 0xca40398b0c81a3 0x1efc00e87cb0f86) (w 0x1f440158651044e 0x1ce0038085079a 0x1cc3df8e210f81 0x117c09640738056))))))))) (q (q (q (q (q (q (q (q (w 0xac427808500e6 0x18c457e878480e7 0xbac33583390d6a 0x182c3d887a91516) (w 0x1a0c30a800709ea 0xd4e037879e825b 0x215c416805f1bf5 0x89c02f820a86e7)) (q (w 0x82e1a9800700e6 0x78c10581a3104d 0x1c039822706e6 0x1f041a98085079a) (w 0x2a2c3298a2a8347 0x1a0c3e587c302fa 0xac0d182d7025a 0x214003807300de))) (q (q (w 0x117c15587ca825b 0x1c0428073025a 0x333403281ac825b 0x2cf413a859d02a6) (w 0x89c2fa85fd0822 0x54c57d855880cb 0x17f403282750cbe 0x65a032c2270c16)) (q (w 0x13d416e8eaf1f8a 0xdf40328d88832f 0x13d454c827d12ce 0x1961138e2502a6) (w 0x19415982871cb1 0x214039802b1456 0x1960038227025a 0x259c1be80fd1b11)))) (q (q (q (w 0x16e4731407384fa 0x1cc15982cf1cb2 0x1f0c712806502a6 0x21427a802b044e) (w 0x1f041a98007025a 0x2c06b800880cb 0x1a0c7d68787032e 0x1c03287c305ae)) (q (w 0x3440158085025a 0x26096808509ea 0x4bc0a3895301f1 0x21403780090f3e) (w 0x31440e4065800e 0x38045d1406f9016 0xca415b82bf0216 0x242c0978651161a))) (q (q (w 0x51c26a855300de 0x2141a980090056 0x78c42b402b800e 0x240978707102e) (w 0xd4c032845f0556 0x157c0158007010a 0x214004814900ca 0x118c26640098f9a)) (q (w 0x19667a80da8057 0x2dfc190828904ae 0x5f45158213043a 0x260048de480df) (w 0x1ce12c84170bd1 0x1f12042c67714d9 0x12c459540098012 0x2bf452b82a881a3))))) (q (q (q (q (w 0x256c2fb8263037a 0x360c77b40d78296 0x1a8a07ec3e51b1e 0x1c7c35685311f9a) (w 0x6a410b8159069a 0x3b2c02f80fd1456 0x3f61b2836307ca 0x15f472f85d11431)) (q (w 0x263c728836301fa 0x3ea207ec3e500be 0x16040d5412d826a 0x52e02f8b0a828f) (w 0xf0c15f801d1619 0x31d400e8328832f 0x6f61a584308347 0x78e0ac8b4d1399))) (q (q (w 0x1f1c3e885910f7d 0x130c3e3420b8012 0x3854154c0090cde 0xe2c7b742ab8f92) (w 0x6ac5898e1f0022 0x2e8c0f88a11034e 0x14446318d1b0a1a 0x19445af87bf003a)) (q (w 0x12bc00380090b86 0x379415482ab0882 0x268c19c42ab8f92 0x23ca167cc191bfe) (w 0x1a042a242dd8bc6 0x2a8a1a5c8170f62 0x243408b5713ce 0xd962ad834a86a7)))) (q (q (q (w 0x354c4e082c11e71 0x1d2c25780090b86 0x194415582ff0e2a 0xd4c3e043738552) (w 0xaac1b983a18f7e 0xaae3e482a9095e 0x1bdc4638d5d17a5 0x5f401781a702aa)) (q (w 0x3bfc17882ed1bf6 0x1f2c69787d086e7 0x2400383730777 0xdce22082ab05d6) (w 0xdcc09a8eb90fc9 0xaac17882ed000e 0x2d441dc8b1886e7 0xee6305867516a6))) (q (q (w 0x241b983c38fa2 0xf1c1ad437385d6 0xaf4128886d1396 0xf367628d7c878b) (w 0x441e682bf1a3d 0x466fd817d034e 0x12bc4e587630c81 0x12bc0088062879b)) (q (w 0xbb41788373078a 0x1c00485c30556 0x17c24040119bca 0x2f4c77f802f118e) (w 0x2f4c1e385a70356 0x12bc77f825105d2 0xdce25789c8805f 0xf162578f391381)))))) (q (q (q (q (q (w 0x57c36d870b0585 0xdcc14c8cf9034e 0xdce5a684328587 0x12bc1b9802f0585) (w 0x17409c8510805f 0x1fbc38c42c38716 0x73c0d3817b0602 0x6dc25783730c82)) (q (w 0x74c4e041cf836a 0x1944220802f039e 0xaac00380090b86 0x466f282a90022) (w 0x18fc31e84b31351 0x4600887c8805f 0x1c220e7ca1d034d 0x15a44168a2b02e6))) (q (q (w 0x17d480587b70bee 0x252427a866b1016 0x24003867f0c16 0x5c3e3801105d6) (w 0xcac50f863e8557 0x7c47d181a68603 0xacc15e82b71746 0xaac00386510602)) (q (w 0xe94200861b0bee 0x13d4305866b0c5e 0x441758c7b0cfe 0x2072155cde50012) (w 0x242e1880b0c4e 0xfae7c687a687b7 0x161c3b4871305fd 0xbfe1d385c30c7a)))) (q (q (q (w 0x2a9c013c02704d5 0xffe2c987fd0ad2 0x100e004867f07d5 0x17c3138569101d) (w 0x54c1ff900b0806 0xbf40f881a70356 0x194417f82b30532 0x18bc1d2861b0bea)) (q (w 0x2b9c1ed8c7b0cd6 0x252433f860b09ea 0x242e187c705d6 0x1c00882ab002e) (w 0xbf60b582748557 0x100418082b3057a 0x186c31783a50fa2 0x13d4573866b0bee))) (q (q (w 0x31ec33f860b1292 0xbfe17587c70012 0x118c0978fc107d5 0x161c29185290eda) (w 0x170c31f863d094a 0xbf2180c401074e 0x9a17ec817014e 0x15a42c9859902d6)) (q (w 0xbf41208334804f 0x17dc00383010566 0xe9433685ad0c36 0x2b9c63d866b0c5e) (w 0x5c3e384f50c16 0x25243e880090cfe 0x5c15582ff0f8e 0x2b9a155c2eb0022))))) (q (q (q (q (w 0x1f1c33f860b09ea 0x4400b82ab038a 0xb92008c00905d6 0xc9410582ab857a) (w 0xb9600b80110652 0x178c4d38ecf0a99 0x6ac21784330bbe 0x2f4c0f182e915ee)) (q (w 0xb943e041e3895e 0x1c0f187ca85cb 0x1efa0f1c00916ea 0x1f2425781e306a6) (w 0x1efa0f1c2a905ca 0x4bc004868112fe 0x1f2426f84af0a1a 0x78e15481e305ca))) (q (q (w 0x34bc1dc8df30f95 0x1c00880090fa2 0x240e0806285cb 0x1c17281c18c16) (w 0xd8469b42fd83c6 0x182c3248b590b3a 0x17dc7d181ce85ff 0xbf417f884b09fa)) (q (w 0x18d4159831b0012 0x1c19282e5057a 0x27020e7c1e30022 0x48c08683d91356) (w 0xacc09788c30112 0x10c0548325057a 0x1f24086c3a70652 0x137c27d84f9074a)))) (q (q (q (w 0x242e182e5039e 0xeea091c1e30022 0xf0c00480071be6 0x2f4c2d341cf8012) (w 0xb96257896105d2 0x17cc31780270749 0x1adc336866b0b62 0x2440b86811a56)) (q (w 0xdcc172855b0c16 0x170c17f8f23095e 0x48c0e780070012 0x2b6a013c01103c6) (w 0x19245ac85410712 0xb9600b8dfb02fa 0x1f2c3e08681059d 0x1434285812f05ca))) (q (q (w 0x4400484af06e6 0xe941d384df000e 0x9c3e484f909f6 0x440f18123039e) (w 0x48e5bc8008804f 0x1f4400883250566 0x202c186881c839f 0x9c0e780090b1e)) (q (w 0xca4155832483c7 0x194418187c08557 0x440f182ab059f 0x7043e841e3804e) (w 0x1c19282b30246 0x4341d242ab8022 0xaac26f84fb09f2 0x242e181230fa2))))))) (q (q (q (q (q (q (w 0x78c00883250566 0x130c004410d8f92 0x70600381c10557 0xc2456883dd09e1) (w 0x19943e0850b074a 0x137c33084fb09f2 0x2415584af0382 0x4340f180270c16)) (q (w 0x9e00b87c70f92 0xacc15f81230fa1 0x4360138011064a 0xaa425782c11e61) (w 0xe82091c00702aa 0x1f241548123095e 0xf1a086c027021a 0x74c31d412384a2))) (q (q (w 0x18c00441c18c7e 0x7042f0828902fa 0x9c00882a9095e 0x9e3e4810d000e) (w 0x13d4305867f0811 0x26744808274821b 0x199c25285f70c62 0xe941fb85b1054a)) (q (w 0xacc6c5810d0222 0xca4192812f003a 0x182c18d80090cfe 0x9c0e78a5909ea) (w 0x3252088cde50022 0xac440741cf89ea 0x16b440b81d383ba 0x3e3427a867f0cda)))) (q (q (q (w 0x43463d81cf0806 0x43600484f50cfe 0x9c08880170f8e 0x118c5118fb2839f) (w 0x1e9a0f1c4f50cfe 0x13d433f881703a6 0xc3c1208a5a83a7 0x19fc0f181d30612)) (q (w 0x74e004855b0012 0x194418181110f81 0x2a2c0314111839e 0x1f1c0088111000e) (w 0x24013867f002e 0x3c146bb89a88023 0x21b41ad89ca804f 0x82a088c2bd05d2))) (q (q (w 0xecc4d541cf802e 0x3a9c10e8ec916be 0x177474841e3857a 0x84c0f1802f0eba) (w 0x78e15e8c81043a 0x170c088884b004a 0x240e7821d0426 0xf0c012c0070022)) (q (w 0x377c40541118012 0x1f420e7c5c30ca2 0x4440e789091706 0x39c2012c0250012) (w 0x1da41e683231a36 0x12bc5af86ad0dee 0x84c10e87c90223 0x4400380090b86))))) (q (q (q (q (w 0x1da41e24025804a 0x2d7400485c30d5a 0x73e2578b3b0022 0x7bc0f582dd0a95) (w 0x205c0a28b8683d7 0x354c15981eb0f2a 0x84400481cf042a 0xe8416780070022)) (q (w 0x1f2401282a9095e 0x1aba012c0170f8e 0x84c08841cf81be 0x170c00884af16ba) (w 0x9a088c0070012 0x9e2f085e704ae 0xa2459a8b3705a5 0x2d740be8d6b004e))) (q (q (w 0x194408887cb095e 0x1c00880090b86 0x156c01282a90f92 0x7743ff40258012) (w 0x242e1880703c6 0x1c01282a90022 0x44675782cc804f 0x44108878d1506)) (q (w 0x9427a80090cfe 0x78c088879483d7 0x8442e18a8303d6 0x4411280090cfe) (w 0xaa4003802509ea 0x24013849f0ad2 0x134c1514027804a 0x1e2420582cd1f8e)))) (q (q (q (w 0x44627a860b0cfe 0x79c0438b7f0f09 0x406c020802b05c2 0x44424f858d09ea) (w 0x19fc1548225004e 0x9400480110422 0x8940f54027800e 0x15a40138011000e)) (q (w 0x1c1128111093e 0x4410880250552 0x156c00440278012 0x12e43ca4027804e) (w 0x1c0048d5508c6 0x33d45fb402b89ea 0x2a2c17582ed063a 0x87410987b102fa))) (q (q (w 0x1f2a020c4f50c16 0x2433f804100de 0x894013802b0552 0x1f0c0128011000e) (w 0x156c012800903ba 0x432003cde50012 0x1c00b87c703a6 0x16ba003c7c5004a)) (q (w 0x10dc1e088770566 0x2b2c227401189ae 0x107c3058011004b 0x46314800708ba) (w 0x9e003841f1121 0x1f0400889bb0fa1 0xefc01240118f7e 0x182c00882af11de)))))) (q (q (q (q (q (w 0x46003845d083e 0x204012c3611751 0xae24484bb000e 0x2bb409a899709be) (w 0x20143fe87ff0f4a 0x18d4003842b1012 0x9445f781628083 0x443cf406f826a)) (q (w 0x4ec52e86ae8023 0x16746df8fb9063a 0x46c4b782eb0cda 0x4d44cb84df04a2) (w 0x10ec3ab84ec821b 0x4d44cb865101be 0x46e62b8a108223 0x137c08c81110f7d))) (q (q (w 0x110457683e5132e 0x4d4003841f0c16 0x1f243e187cd0022 0x116462f40118f82) (w 0x107c47e84368223 0xa5c1d2834f08b2 0x2c8408881198d3e 0x4600386150022)) (q (w 0x58e0038a0b0f3d 0x1ea20e9c45d05cd 0x420eec7b30662 0x33c083416382c6) (w 0x2dac22e897103c7 0x7740f3c60b000e 0x1ebc008816309be 0x2612008c01103ce)))) (q (q (q (w 0x10ac3e189970056 0x1f3431a8135000e 0x46c3e8402b8022 0x19444cb89850912) (w 0x1f343e181350882 0xfba015c0110056 0x46e3e6813509be 0x1f043e480110056)) (q (w 0x2c8430a81188023 0x4600380110222 0x1ba015c60b1b55 0x4d43ba8877056a) (w 0x446452800680df 0x1c20f84070021 0x58e33c8b168233 0x77643b8fd50629))) (q (q (w 0x79e003841f138d 0xc2473241eb8f3e 0x582105c23b0466 0x11541c08e29007a) (w 0x182c1bc845482c3 0x1e1a120c007083e 0xe4c02d8b2f140e 0xf41b087c907ca)) (q (w 0x1e0a01ec3d50702 0xf422a429780b6 0x1c20f81190416 0x1f343e181eb0c16) (w 0xf457587d0807b 0x7744c2403d8232 0xe4c2ea80f71a02 0x115438f83610906))))) (q (q (q (q (w 0x107c215860b13c2 0x77615383e5000e 0x1efc3e481eb0f96 0xf63e187cd007a) (w 0x1c01e8457004d 0x182c095828e804f 0x464013830d007b 0x3260648764804f)) (q (w 0x107c305820b02c1 0xc2459e412b800e 0x9f44d883d305aa 0x3c06e816508aa) (w 0x182c064812b0482 0x1c08c8027083e 0x3763058b4e804f 0x9e2b08007004e))) (q (q (w 0x43615380e30219 0x37c4b090230fd5 0x4ae7db85108233 0x44c474890517a1) (w 0x44e590845906ae 0x397a015c02b0fa1 0x112a0b0c1b71356 0x9a0b2c4590226)) (q (w 0x2f2c25040278ad6 0x3bd440b420b8c16 0x16741058855104e 0x182c31480410ce2) (w 0x79c0138007083e 0x207434f810c8483 0x1edc405885d105a 0x3ef43d842a38c2a)))) (q (q (q (w 0x82c1758855102e 0xa8c31480410482 0x9c0f38007083e 0x212c314820a8083) (w 0x58a105c851100a 0x2f2c4c7416395d6 0x1edc42e882d0483 0x182c105804102c6)) (q (w 0x9c0f38007083e 0x1e944dd87a68083 0x20244c487fc82c7 0x209c08688168417) (w 0x58c10580a710aa 0x29c425410d804e 0x185434f810d100a 0x10431a802703ce))) (q (q (w 0x1ffc12087a4821b 0x1d7a0b1c41f1012 0x2341f28ffd04da 0x1ecc3d887a91be6) (w 0x7743e1408d8246 0x774120882683bb 0x9c003841f0c16 0x1db47f78b3a83bb)) (q (w 0x6ac57f8d6b17e2 0x2154414817d00be 0x48c0468f5f03ba 0x1c328816304a2) (w 0x1f2418d80270c16 0x5940f38041021a 0x106003841f0c16 0x11745ee80d31f91)))))))) (q (q (q (q (q (q (w 0x1e7c0208007011b 0x107c30583e5191a 0x2d2c3e18027000e 0x1f243e68041000e) (w 0x1e7c12087c28083 0x104505841f0c16 0x902020c027000e 0x1f32069c41f0c16)) (q (w 0x107c30581650082 0xac020c7c9000e 0x29c792402b800e 0x1e944dd87a70d02) (w 0xac020802703ce 0x81c4ac89c2821b 0x4d45b1802518ae 0x9c003842b057a))) (q (q (w 0x26ec40740258f82 0x1f2a0b1c0250ffe 0x1a0401387bf014e 0xac08681630ab6) (w 0x29e02085690082 0x282c01580250f3d 0x963e18007014e 0x136404789c50251)) (q (w 0x17c0df811505b6 0x11f43e180070f3e 0x19b431785b1074a 0x2ebc1868ed916ea) (w 0x9c30580250d02 0x29c0038a0b0082 0x963e480410ad2 0x9a015cb7f004d)))) (q (q (q (w 0x745bf40419c82 0xcfc4de87cc811f 0x1c24d82af06c2 0x1f0c012879f0c16) (w 0x10602087c0814f 0x1f3401380d3000d 0x1e1a013c7c3014e 0x9ac0158133010e)) (q (w 0x2ebc16a816b0b1a 0x9430581eb0082 0x1c06e87c3004e 0x2bfc39b40258f92) (w 0x960888024804f 0xae003845d0f3d 0x107c3e88939000d 0x13ec27c83a5000e))) (q (q (w 0x19e42384041804a 0xac02040a78fa2 0x1f240218a148057 0x13d426f87c101ea) (w 0x2f843e84041804a 0x13ec27c83a50082 0x29c00380250056 0x1e440e9402b800e)) (q (w 0x29e4948b768083 0xac3e089bb0f7d 0x1e7c6b3800681a7 0x31b43e540dd81a6) (w 0xb0418a80bb0c62 0x21dc7ea8129033e 0x2b54022809314ae 0x11612283e500d2))))) (q (q (q (q (w 0x13e400388fd014d 0x1f2a034c02509f6 0xb0418a804506fa 0x1a444488771faa) (w 0x1e1c1f280890a16 0x23f450a812f0f9a 0x13e41d2841f0c16 0x2ff4069802b09f6)) (q (w 0x9426f80070f7e 0x9427a87c901ba 0x2b43c08096808b 0x288401240698072) (w 0x2cbc04480688127 0x1e1c2028681048e 0x11404980dd17fa 0x13e41d284df01a6))) (q (q (w 0x3c42022c02509f6 0x11740c888c91a8a 0x1c20f879f0022 0x29a008c02509ea) (w 0x1e7a034c8fd1112 0x1c008830d0082 0x1f02008c0450706 0x9400883830236)) (q (w 0x13ec27c80688023 0x444728007004a 0x9427a87c9008a 0x1e7c22e86e68023) (w 0x13e41d284d9083e 0x106003802509f6 0x32fc7e981ed0e01 0xaf40218d850656)))) (q (q (q (w 0xe941d384f50f82 0x170c01584fb09f2 0x137c5fe80f50022 0x13d43e48041004a) (w 0x146419a402b804a 0xac18682470d02 0x325a008c0450022 0xae20f845d06d6)) (q (w 0x13ec27c83a50f3e 0x1160038011004a 0x1e1c7e788fd1955 0x265c09781330192) (w 0xe9426f80450f9a 0x1c01284fb09f2 0x13d43e4856b0022 0x117421f4011804a))) (q (q (w 0x13ec27c83a5000e 0x275450a4045804a 0x9426f80450f3e 0x3b2c18a8434808b) (w 0x1f42034cfd507ca 0x3cb2049c0071892 0x14f41598129141a 0x31c03487cb0a66)) (q (w 0x142c19f841f014e 0x2bd404488fd165e 0x24c3e6878707ca 0x1c020805f17fa) (w 0x13e41d284df0c16 0x114008802509f6 0x24a447e8b88808b 0x13ec27c8007008a)))))) (q (q (q (q (w 0x7c6b64045804a 0x22426c8039112e 0x1e1c20282490746 0x3d41d2812f13aa) (w 0x1140208bfd16fe 0x13e427d84df000e 0x460088383004a 0x7e15e8ca910a1)) (q (w 0x9427a80110f91 0x11640898c448023 0x44003860b0f86 0x4082012c7d30023) (w 0x11c035839306c2 0x122476887ca8073 0x14444cb84ad095e 0x15bc708404187ca))) (q (q (w 0x29dc73d83270652 0x10ec10f8f6c808b 0x1a63de8bbd0db6 0x226287838b1ab5) (w 0x102034c0690945 0x1f343e280250ac2 0x178401440418f86 0xd1419482191bda)) (q (w 0xc473d82b51e3a 0xe740228a771dba 0x249a014cc73162a 0x24e3e880458d16) (w 0x1cb401480978f82 0x11045de8bbb0db6 0x14442578c730b86 0x29dc0ae86aa8053)))) (q (q (q (w 0x2ee17981d6814f 0x30e400086db014d 0xa42818c73177a 0x177c7ec8092814f) (w 0x29c3e085c3085e 0xa42818c73162a 0xa601280410f3e 0x2eac73d8b410651)) (q (w 0x31cc58a8a770e66 0x234474d88768127 0x29044e98b68814f 0x3c3d6833d007e) (w 0x21c08080bf0242 0x1dc6a780af0106 0x91c0a080450f36 0xf743e0803f8b86))) (q (q (w 0x343c3db40458a1e 0x24c02280878f4e 0x14341f384a50b7a 0x1042e180290a1e) (w 0x1a2014c7c5004a 0x22407c8c730882 0x3e402a804b004a 0x1f0c01487c518e6)) (q (w 0x138c30e8fd88053 0x11680e89428083 0xacc1918cdd0c9d 0x64423d826e80d3) (w 0x1a430986e10f96 0x12943e687d10f7e 0x44c5050a12 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,17114497145),(4,140203840405625),(8,17114521721),(11,8120885333),(13,139102516093015),(14,100609676443681),(15,554662125221656728397125492789),(16,12953264180),(17,7379269653164534194229),(18,14429438073),(19,405365751596392452),(20,532378297340395711921486364704),(21,968391031631585332),(23,309521886191296826383117172780),(24,12027736550504988745796),(28,549710363957710585415950999592),(30,77077876473537964988154039),(31,4888575755872711348939600121102352),(32,314474553042857120893858578485),(33,123155503390753),(34,689132662778667081),(48,255041945181172799619350069264),(49,1974374),(50,37782732275082450270797868),(52,633901772789281669218575032353),(53,84122438541352),(55,3800466164085841895449),(56,80274080735272),(57,549493036313665555),(59,84122371432488),(61,968384433085423656),(62,7379346223155702169641),(63,9334953287748799856712),(64,51132458672198),(66,9408979012007151345824),(67,8892321519017231122456),(68,2854822092209742422819224250242905124792238113),(70,1040453574143418521),(71,6751837129488111837209),(72,16711688345),(73,314466089897982976544123297824),(74,5192853998652575074272923622055969),(75,1085451631157837864),(78,9076653868811560231047),(80,9334737114967692730421),(82,9076622340857805635616),(83,4575080792545649139758),(84,123154966519841),(85,1576312652513853525),(88,255044061059625062947698843673),(92,8523382169133892935827),(93,38386789356520143717851189),(94,968374535534575763),(96,9076662876009137332276),(97,1013427027099983912),(98,824226905892225049),(102,1153058408905252918),(104,563012082338471968),(106,972861642083794953),(107,9408839382824301830289),(109,56631023542345),(118,1144049557564457012),(125,16979255381),(126,171523084407739596773551004225328808009753),(127,569517405213601089508321861672),(133,15100813328),(139,1148557008301678808),(140,2292164854299797605025054921654297),(145,562980193548214313),(147,1121520016569147446),(149,4575229425628681437216),(150,37783101264014817041391641),(157,1819489987813892140),(163,26391030841349),(165,2693508391777910202393),(166,123705863905296),(176,4612190471068777406517),(179,11073388584),(180,959366786456289334),(181,11611185204),(182,8338811121961370976389),(183,77380144799408473029222553),(184,55313042283370591749333065),(193,2089301134510211351803833256050712),(194,571992890830880815),(196,3800421132488487018521),(197,567505785623060556),(198,96218475716648),(199,968374534258720808),(200,127005875298344),(201,75260318252968777603358761),(202,309512818251381413798393987076),(203,6752071343057886617641),(205,15503646772),(206,1035923583015108649),(209,55312968442330208312623145),(215,609136020532852632870462947481),(216,2039848),(217,792724804889280552),(221,220455974060076),(222,11953873010817193541636),(224,68727664771117),(229,4686035998006323879961),(231,1823988087332585476),(232,9335115471768526487716),(234,4021678473083544305710),(235,3394583755667219603509),(236,9408947495056700874935),(237,38388006895683750760710169),(239,38386936975519726260879436),(240,3320756242025986326544),(241,118761551241352),(242,14295834777),(249,69827377356839),(254,3542193744751972941894),(255,14295441480),(256,10268180532),(257,314474552710811219568875872316),(258,74357424376948135702872105),(259,563003285842657312),(260,968374537145335871),(262,1035897741673111646),(263,69826370838587),(269,37783101264014817041489945),(273,508967235394977837),(277,508967237542486033),(281,106114751782952),(282,15090008645184774283296),(283,139104395731121),(284,4362559541),(285,106114751766568),(286,180756777189407977340477317124),(289,16174882856),(290,106114751537192),(291,132504104607784),(293,12952436760),(294,37480722203627325365854249),(301,563017029201076269),(302,12282388532),(303,12550823988),(304,12013690932),(307,1080973871396167761),(308,5111711973284187454607561032073269),(314,103366039732276),(315,1139537163924963430),(316,135800693096500),(317,846774597487591476),(318,103365100077108),(321,4612091384178850250796),(325,12752183462),(326,255041642396266034155741315096),(329,10268844165),(331,436889300727177233),(335,88859848194340626935234600),(336,62127776178221),(339,4169401049958079438853),(342,9076834030941080535177),(343,968391031027605556),(353,5841574154027289832424932825563145),(355,4575067281746565644332),(356,116556621946973),(360,2515298598550724719111942181355524),(363,12953559092),(364,2576168110887034154394895247589420),(369,247727119248072708),(371,69521204589672051368247479),(372,563003285439995957),(385,106115690905654),(386,1148557009911996468),(387,1017903684128612437),(392,20771479527182207147364574256085278724),(393,463910897015136263),(394,2535581006038756241241284419207212),(395,7933032307332046069895),(396,4686031508153813434415),(406,1080995317645164711),(407,12684025909),(413,1153045212618539048),(417,314474553005990649944881946668),(419,38388006963242141405921340),(420,121502545084448),(421,77077913367004664346181656),(424,1017903684128563285),(431,9408911456361728368806),(434,9408924945714227183640),(437,117108257234996),(439,105561505325109),(440,314473343748102608295335100441),(441,414377898183827461),(445,387355201310343172),(447,4686036006804967260237),(450,9076770979995400061060),(455,807167736395668421063154401286),(456,9076811516241478590662),(459,1769983376590487596),(462,27381153868),(463,1148554810687758489),(469,279807093676073700546348187692),(475,1139534415212847257),(478,5608247083309310836769),(483,562979093835259945),(484,139103321989175),(485,633902377325933420680554405929),(487,53882311630898),(488,9445872513899807907892),(491,14228070487),(506,1148557009912258713),(508,882795697186939013),(509,7969961814376248647783),(510,123709689569481),(518,990910679573143686),(519,9445746396616225120401),(526,14351972260597132320786),(528,120411020501140),(529,616559429417641902412424970372),(530,720660062817796136),(532,77380661420850671200747726),(541,1787969185918369801),(542,218258897035268),(545,572025877320769606),(546,16980287540),(548,140750441865361),(550,122060287959238),(553,123709488226505),(570,9076667382909312073768),(571,16643711061),(575,27204041057644087024492550),(582,609136020865042665327647940745),(583,972895729294246041),(588,76775866352538295910121670),(593,3173168776439746789401),(603,1567320846489067604),(605,558497487125119052),(606,1139528367697231896),(607,77380661308244186030014624),(610,9187491980684071469249),(611,2535580996970484257406627931693060),(612,16980353230),(616,1480759518735630159382039777918980),(622,138551350452277),(629,3579051198604076458009),(649,983142),(650,4686036000755103023157),(654,90169886089268),(655,240189082819691435953056456774),(656,453132300403244411548143616041),(662,9445881507354093748369),(663,8301904111468586385432),(664,26106183779),(668,972894631594598548),(669,50583239622709),(688,1892392),(689,62127776047141),(690,15503794216),(693,1974312),(695,69825900978223),(696,1646632),(698,38388006967750691788636218),(699,16711753768),(700,1117024664419893289),(705,1148557009912299708),(706,4575296993365510701100),(711,140204713058519),(717,1967606682933299407251316312178697),(730,959370087005102132),(733,37782510945688109466484768),(735,572025876515356719),(736,38388006873149258003284014),(740,132504036884544),(747,972861642084860049),(748,30829748465705265861550086),(749,508946894630821893),(758,15235268791),(760,42041865998558596915161175307383062576),(764,631424684744585930860884721847),(767,1139534963693428788),(769,139101174472756),(776,8523219990610918957096),(779,37782141844153106822406162),(787,123708011634800),(793,1107991073731543092),(795,68727731888181),(802,64077680467900334569013292),(803,210471872120571476263527661574),(817,16980295892),(823,8322211925),(834,572024226576769071),(838,314474552378625692910005633068),(839,1121528813467656345),(840,972895729965523097),(849,213856219611140),(850,216055242866692),(851,779172218659094574),(852,218254266122244),(853,50583239565348),(854,213858904293420),(855,222652312633348),(856,3318039),(857,224851335888900),(858,1116954834894135313),(860,9445872497404247769121),(861,4464621016580968751121),(862,3186967),(864,3252503),(865,387339255975821316),(866,38388006922701498959192108),(867,3350807),(873,3318049),(874,3350817),(876,3219749),(877,3252517),(879,3350821),(880,824228558381310046),(882,3252519),(884,172882053839338139600781396634314574471192),(885,314469716601659354332835184664),(886,216057927548972),(887,9372085469423033810968),(888,217707194990636),(889,1157557610485874752),(890,222105241501740),(891,224854020571180),(892,279807697290302658488111005712),(894,3285297),(897,26106085452),(898,26374520908),(902,4575080794195117850668),(904,3350845),(905,3187007),(909,3350847),(910,127006345191596),(912,4686035973815725793288),(913,3252549),(914,2662693),(916,3187015),(917,314470019238942620465383194668),(918,3252551),(919,3318087),(921,27179827276),(922,14757823148216879308818),(923,26575847500),(924,26643054691),(925,27381252195),(926,26374619235),(927,77380587570808037050081478),(928,554003234219024457),(929,3318097),(930,27112816739),(931,864775246732394560),(934,37783064275938982014337068),(935,436899746289295377),(936,3318109),(937,563017027993190445),(938,13489799208),(941,3318111),(942,2213848004917117108228),(943,2213848004917117394950),(944,140202833862860),(945,1639371844329447468),(947,140200014921900),(949,436900845800923153),(951,4686036006254808907861),(954,247727118711201797),(958,1148550409083887656),(959,9408924968811891458255),(967,68726724984885),(968,127006345191464),(969,314474551271816547086895587374),(971,594271672269095607978177601617),(972,9408979020254428192961),(976,314456416978594864540265103366),(977,14905541230836763238432),(982,869299194304798760),(989,3800322043399268081672),(1002,1892424),(1003,562985690569449504),(1004,139096341798996),(1005,139102583201876),(1006,4685968447310448222249),(1007,10773191302161899872260),(1008,139099228020788),(1009,79169199546393),(1011,123709488275508),(1012,118211794960436),(1014,16979533911),(1015,1824008432324231172),(1016,7969952822022145548340),(1017,900819986871287833),(1018,307042076550446038618598711337),(1019,623994322433242836887278977048),(1020,508963388110790697),(1021,139103321989303),(1045,9445881522749001294014),(1052,2576175538829316989266697464004652),(1058,1121515609998917656),(1074,463922444504809545),(1075,135252682399796),(1076,136896043286552),(1077,69827377741886),(1079,563012081533165641),(1080,69825297276990),(1081,110511187443849),(1082,13825794191),(1083,4026982453),(1084,14363033724),(1085,9445881502405955821775),(1086,4685734233740740468761),(1087,572024230469492798),(1089,139100905013300),(1090,119688268336826805729697824),(1091,9408879915220948369448),(1092,14295408774),(1093,9445872497405791477908),(1094,3800358077694784905233),(1095,6174728277),(1097,972894631594893445),(1098,1148557009912430812),(1100,1013430326977044532),(1101,1157562001888608320),(1102,572017632728301606),(1103,432397797070389324),(1104,104465886666792),(1105,4685981958111276490793),(1107,8117490733720175542417),(1108,9445881489759424348320),(1109,4685756755037546512428),(1110,140754468700334),(1111,9408960992660772282546),(1112,27204041057644087024738310),(1113,441397847553171506),(1114,123709353894041),(1117,572024229194113079),(1118,1148557008301686972),(1119,10805780544),(1120,32989040255012),(1121,10268876852),(1122,5608368711287790272536),(1125,30239925592079),(1126,1013427027905683604),(1128,3691421732),(1129,572019281995743270),(1130,633899656173320000190058741935),(1131,1153060609002799292),(1132,4686022459718040338440),(1133,405365751797891116),(1134,140754200305879),(1135,968391028141760564),(1136,140754200232119),(1138,1148524020133584936),(1139,117107988676660),(1140,968384434159108228),(1142,4686036006804967317569),(1143,990910129816936500),(1144,140200484724914),(1146,572019282331172911),(1147,277327586340388210100356562960),(1149,1139529467276443801),(1151,1842001936019243014),(1153,628941248031092350388593606804),(1155,139100503089204),(1157,15100813376),(1159,10805780576),(1160,4685909891720541642777),(1161,8302003217600370327684),(1162,123709353566344),(1163,558499136593936453),(1164,9445746393866841956512),(1166,7969961783588983463998),(1168,4381532826992848619902537696616486),(1170,118209782267956),(1172,119861063303365),(1173,9335047914476721348704),(1174,117108257235078),(1176,508942496181854240),(1177,90712930852872),(1178,69827377725500),(1179,571992890495336480),(1181,8302025744948517314766),(1182,571992890495352870),(1184,84122639843460),(1186,1134976931260276789),(1189,1842020079102066713),(1190,4132570628150711124014),(1191,38387195238940657437827113),(1192,9187451443337139265588),(1193,900803498021822473),(1195,1764730585858719101101665677361156),(1196,405370151052550148),(1198,100615246479400),(1199,572010484829143110),(1200,34088551882790),(1201,139102651064521),(1202,136901949841460),(1203,10000318516),(1204,2039880),(1207,508942495712141344),(1209,84122572824712),(1210,69827377856604),(1211,571992890495377446),(1213,972894628239056936),(1214,1139534414206214216),(1215,1153054008711504032),(1217,68725651284021),(1218,508960090381426720),(1219,118757994471464),(1221,508942494772543496),(1222,508960089106333704),(1223,4169401049959085973529),(1224,12214525977),(1225,7342313101425507639321),(1226,563017031214440493),(1227,508960090515644448),(1228,4686036006802416959543),(1229,4649079440771954163756),(1232,95668518723636),(1234,1148557009912316124),(1235,68727664648261),(1236,4132561606655657492524),(1237,504463087689629740),(1238,1837537373954220108),(1241,414377900398346265),(1242,106115691372596),(1243,69827377741871),(1244,8254881845),(1245,68723839262773),(1246,508960089106333764),(1247,1139534415010627648),(1249,328801260268757017),(1254,46733808017444),(1255,1139547609419489463),(1256,2361467000100808409132),(1258,105559626096665),(1259,990895282383364229),(1260,1139548159443697837),(1261,140200014872616),(1262,69825297104947),(1263,553996086185402441),(1264,213858702794756),(1265,4686036000755103006775),(1268,1139528367697477686),(1269,963886881375723584),(1271,835656),(1272,14361747481),(1273,38387896282777701094793260),(1274,9445872508950930956341),(1275,572010484829126688),(1276,68725651243061),(1277,140200686051475),(1278,37936842579973),(1279,990910679572750469),(1280,1013430876733325513),(1281,4575283464424686731308),(1284,4132570628148563394604),(1285,999917329071923353),(1287,563017031214342189),(1288,567505785891504204),(1289,436884902009708561),(1291,508960090515800137),(1293,968384431541919892),(1298,4685981958111478079561),(1299,8117526762517664243845),(1300,972895731307806868),(1301,328789163828887577),(1302,4685981958109867147281),(1304,40134322102289),(1305,9445881489757880590388),(1306,14905261975772955222054),(1308,572024230469492830),(1309,4132561616001506328620),(1310,14905541237433698803765),(1311,727939572700690847966047551493),(1312,106115691372716),(1313,77077544414117043620905126),(1314,6752080344761731047497),(1315,136904298913985),(1316,8523409190731657134287),(1320,972895730301067411),(1321,572025879065534511),(1322,1148557009375174839),(1324,562985691710398512),(1327,38387490413869084560539692),(1328,463922444504735782),(1329,1787976885721047049),(1330,495452588557656105),(1331,238717171281371141),(1332,1153027619761291424),(1335,69827377872990),(1336,77380661380305078804144288),(1340,4990044759106894406187790411268144),(1341,118757994471557),(1344,572013783632502857),(1346,1974392),(1347,1139543209829392544),(1348,1139533859148005463),(1350,1108009218291196117),(1352,633902378027459203914215727257),(1354,633898146602546530435076145214),(1355,572025879736934494),(1356,124807187562548),(1357,124805576818740),(1359,77380587521266241387331744),(1366,495452589698654246),(1368,563009333156831302),(1370,135252212572212),(1372,1157565307067269232),(1373,1148541614534877394),(1375,572019282331623472),(1376,572025878663061566),(1377,1080943079768596521),(1379,4612194985114704756782),(1381,140202699579596),(1382,25994561772648603899494406),(1387,19647000130797661356867588),(1390,103366374359080),(1393,4501464970630649184306),(1394,69827377872958),(1398,4169401060404647960601),(1401,382851603159367684),(1402,508960089106317320),(1403,31131979875570177766735876),(1404,35736879570961),(1407,218256749305860),(1408,58337164770965571198763100),(1409,69825498669118),(1410,1837530776884428881),(1411,123315119582654135588864081),(1412,572025875844210733),(1414,508942496047636512),(1415,558506283218075692),(1416,59929558425677),(1417,53332421550148),(1421,8302034751048126169248),(1422,463924642386993193),(1423,51133398310982),(1425,69822679752751),(1427,572025878663061551),(1428,9298113876332685008950),(1430,572019282331623504),(1431,12953329680),(1437,68725651234869),(1439,69827176046639),(1442,33852284393686771224117264),(1443,4132503067558626820112),(1444,2576143337577404545406726624821264),(1446,37936372719621),(1452,463909248687333417),(1453,247725470450524196),(1455,68725651284027),(1456,6913015815),(1457,22542136057861),(1459,141304224686144),(1460,9482446177196128600118),(1462,4685981958111276752969),(1463,69825297129531),(1464,138544975421525),(1467,990910129817288852),(1469,360328107062009881),(1470,572025876515348512),(1471,40134926139417),(1474,122604070346814),(1478,118761684983879),(1479,69826370846779),(1480,8302034751047589240992),(1482,1148557009375428796),(1483,1107989974220161063),(1485,314474553042857120893388791878),(1488,1819489987478298665),(1489,4648863265240792809516),(1490,999917878962176183),(1491,7969961829224622252167),(1493,38386863166016085960278060),(1496,117110941868084),(1498,116004651442244),(1500,19647295310230786880356356),(1501,1824027674583752780),(1502,1783495277937418316),(1503,1121517267924459668),(1505,563003286044188704),(1507,959367336950964276),(1508,3763523139638573187076),(1510,1144053407936053374),(1511,117110941712436),(1513,6174711827),(1515,463901001410486308),(1516,633902378359595187678180262087),(1518,1040453574210543748),(1522,549493036985049138),(1523,12027772588649064611912),(1524,4132561611055247695909),(1528,2140070035821533798404),(1533,140754200223897),(1536,38386973868998526354579500),(1537,69826370822199),(1538,1139547611433017560),(1539,140204444491929),(1541,123709353918617),(1542,1139547610023387289),(1543,2576175538829280073255603166199854),(1544,140754468946125),(1545,68726725025845),(1546,1153027620231110816),(1547,9445818456958974992544),(1550,508942496047505425),(1552,2576145825246096493595024995975200),(1553,8486074299786130366519),(1555,563017030140862524),(1558,4612194978517903646793),(1560,572019281996005438),(1562,69822587381744582301843601),(1563,6510272597),(1564,50583239729158),(1565,68723436593188),(1566,4169401060405856100425),(1567,963886880704634934),(1568,4685936901221664596009),(1570,1108004270019092678),(1571,50583374045252),(1572,140204712829121),(1573,224855966556164),(1575,3394583755666615533608),(1576,9372080965826292457557),(1577,120960709206217),(1578,508963389318750249),(1579,563003284903239712),(1580,508946894630887441),(1581,68725852823612),(1582,508946894765105169),(1584,563003285842878496),(1587,6376087637),(1588,140204712886465),(1589,9335178538107838930996),(1591,4169428067157797052452),(1593,436895898267099168),(1594,4612194960923569856553),(1595,12064742643488042786892),(1598,1040450275608510599),(1599,1153060607123562689),(1600,46733271146501),(1601,9445818439365111021713),(1602,138000991248478),(1603,3800358072196287201305),(1604,14362787865),(1605,1107991623487602860),(1607,1108004270019068111),(1609,136904097587413),(1612,436884902143926289),(1613,572025878461554743),(1615,4686022496006085025847),(1616,1013428677710028948),(1617,1013428677844263047),(1619,4686035998007800373303),(1620,139102651064473),(1622,138003609223383),(1623,609131486839271778476485845017),(1624,123709353959572),(1625,77380144799408472895103136),(1626,7895855035226115022873),(1627,572025879736934462),(1628,4686035998007666155573),(1629,123709555384467),(1632,571992890830938160),(1634,463922444504735795),(1636,1139534415145738326),(1637,1108007568822436055),(1638,508967236401635369),(1639,1040449724912705683),(1640,1121514514984083508),(1643,117110270623796),(1645,549493036447866899),(1646,130299711848496),(1647,119860794851527),(1648,4648863265240792793127),(1649,1117010369560707136),(1651,309518863249585521697912897580),(1653,1459212464192790532),(1654,1108009218089877719),(1655,9076694401208206639236),(1657,7969961814378463568007),(1658,4612104899925870231596),(1659,75264524615086170844102863),(1661,508960090381033489),(1662,524930102672417253277450035241),(1663,1121513415942283412),(1664,3557171245),(1666,4685878360474359619628),(1667,572024230469156911),(1668,136904298897532),(1669,139104395993140),(1670,83569393803297),(1672,110016271317448633482649637),(1673,563017029805056045),(1676,1013431976379072665),(1677,563003285440143392),(1686,118211795820692),(1689,1139537157682937943),(1693,4686036006804967399511),(1694,572025879535558743),(1695,572024230267854903),(1697,135802303840308),(1698,118209782268051),(1700,508960089911697440),(1701,609131789255712054971575377952),(1702,1153060609606721724),(1704,1013431426824708302),(1710,224306882388053),(1711,100615582687284),(1713,463893304023654407),(1715,118211795755161),(1716,33539064520742),(1717,56628540219439),(1719,6644531285),(1721,567506335982895180),(1723,563017029335531597),(1724,8302034751048126169233),(1725,10773132748769539981316),(1734,53332421533776),(1735,62127776063527),(1736,1139534415213011140),(1737,4575301497517041647692),(1738,563017029805154349),(1739,84023517582450822507331602),(1740,999917878961823879),(1741,999917878961578119),(1745,4027015221),(1746,123709689569425),(1747,53332622811168),(1750,4685909879623900274705),(1751,4685981958109330333737),(1754,136904633532488),(1756,21460573363691889757585447),(1757,1148557009912447198),(1758,139104932864215),(1759,508967237542551600),(1760,572017632325853246),(1761,14905261978522136944672),(1762,1112515566226948150),(1763,60480052158502),(1764,9445881522749001294017),(1765,572013781216305199),(1767,432397796801945676),(1768,68010194893611054184792209),(1770,67103352950413652806238343),(1774,1648379043718676529),(1777,3320796779372850855942),(1778,14362288213),(1779,4990062091780815136696132941717512),(1780,9076870067985174806567),(1782,10773191302162571132932),(1783,1013432526134952140),(1784,21274247244),(1785,463904850171043881),(1786,3542180230654019043344),(1789,463901001410486280),(1790,463918595744276548),(1794,1787996129121157170),(1797,9445746397715535364256),(1798,572008833883758630),(1799,252558206272996199300352745478),(1800,1842007985816510510),(1803,436884902143983641),(1804,4685936903971114770473),(1805,56629546967087),(1810,328789163828871193),(1811,4685936913316963606569),(1814,69827377856572),(1816,4686036006804967137335),(1818,38387564200843729929953321),(1819,495452590168531017),(1822,14160724053),(1823,122604070346862),(1824,436889300391763993),(1825,1787985132931047430),(1828,508960090515578897),(1829,436891499951816712),(1830,69826370871355),(1831,123709756711113),(1832,360328106927792153),(1834,283753167957860360),(1835,4612194978517299568672),(1836,508942496182009897),(1837,68726725271643),(1838,1824026575072108634),(1839,68726724976693),(1840,309521886228293913815848230958),(1844,572025879736991852),(1845,314474553079804649486953209911),(1846,563012080190865453),(1847,62129789599789),(1850,4575301489820795904048),(1852,563017031214809165),(1853,1819524072808636460),(1855,508946893221715985),(1857,1085491219885859022),(1858,67627347927078),(1859,4685981958111478079526),(1860,3800452665382795665449),(1862,56631426015279),(1865,2398355985748178935849),(1867,7969930299079092658311),(1869,4575080794195117850661),(1870,563017030140936269),(1873,240189083041065877835476443206),(1876,4685896367724969664520),(1877,309521886191296838477745078316),(1878,571987392802971689),(1879,15101305038),(1880,10201260087),(1882,1783487578738401321),(1883,4575080795294830805029),(1884,35737685041193),(1886,959370085729984564),(1887,4685981958111276572727),(1888,1639378441399410732),(1889,217711691669589),(1891,1837538473264382014),(1893,563012081197359145),(1894,314474553079804653336518934574),(1899,37783433377460240830177313),(1903,549710667369639997507639894057),(1904,360328106927661061),(1905,19663732835),(1906,69825297096763),(1909,123158792028256),(1910,436891499952111624),(1911,27203967216622395755479049),(1912,117106310848599),(1913,69825297080375),(1914,4169459609948582846505),(1915,222855504012178968679329153063),(1918,15101304956),(1919,30240126869509),(1920,563000536124137532),(1924,37783433273873050347356204),(1926,15053052124237241294896),(1930,4612194978516494032937),(1931,508966136890007593),(1933,139103322218702),(1934,1819489987679658030),(1939,38388006891177951707627582),(1940,869299194304921649),(1941,2039910),(1942,122608030015634),(1943,328789163828887559),(1945,1646704),(1946,917576),(1947,10805780496),(1950,2535578531971291479010751478612009),(1951,8302039254097997709509),(1952,51132995616845),(1956,1153060609606721729),(1957,38386973868998525683179524),(1960,2039920),(1961,46734747705349),(1962,40136536694801),(1963,4685936895723972141081),(1966,508967235126427693),(1967,29140413915141),(1968,572013781216280623),(1969,15101239449),(1970,1139547610023141430),(1971,553978492522766369),(1972,1787959292192882713),(1973,1139542655241158743),(1974,3557064723),(1977,1892472),(1978,127006546518188),(1979,8855396532612066312278),(1980,4612068869479583825964),(1982,1144030862041358423),(1983,118210453495860),(1984,9335137974922383663249),(1985,571992889958408224),(1986,1144031967324389497),(1987,14363033721),(1992,255036504203215198506912636946),(1993,59927410679853),(1994,69827377405997),(1995,1139533865389334624),(1996,1974344),(1997,136903762026520),(2000,136903762042976),(2002,314470925711986937148620578848),(2003,1842040971433844782),(2004,37783101264014815430705177),(2005,572024230469304367),(2006,544997682218082321),(2007,1121517267924459716),(2010,32988905971753),(2015,4686026990259326861388),(2016,1787959291387576345),(2021,572019281391910959),(2023,14295408692),(2026,8389091381),(2027,4685981958108189401125),(2029,4612235519709502054408),(2031,123709488275657),(2033,4686035973815725793318),(2034,139103320932406),(2035,572025328839942191),(2036,1139545960756207829),(2040,216195324518277127),(2041,2576175541549990442262565954912314),(2043,4685981958110337048617),(2044,139100167544884),(2045,61026586763311),(2046,4169324478868675223593),(2047,172882053839338139600892095113155341262872),(2048,139102583955577),(2050,314474553079696555398241140782),(2051,270246217769164845),(2052,508967238280945737),(2056,136904298946775),(2057,572019281995890735),(2058,436895898267099206),(2059,314474553042884143591335829577),(2062,74223209586761),(2064,999917328065290387),(2065,34088551882759),(2066,50583239761993),(2067,121501739720710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613440 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc14989410201 0x1a7465c8088815f 0x140430a80110636 0x3fec70788768113) (w 0xbcc019865d051a 0x31e5b788d112ee 0x228414782650849 0x15ac04440c98c26)) (q (w 0x2262208505018e 0x4bc3c3901d015d 0x14040218089026e 0x2902044c029004a) (w 0x1f343e085a30d4e 0xbac32d865d0c4a 0x129c09787bf0192 0x2be0148505095a))) (q (q (w 0x2ba063cf290ba5 0xb12057c0250112 0x1c4443b88d1039a 0x12bc2828ef31aba) (w 0xa40128089015e 0x2242578096815f 0xe408040af815e 0x4bc26f85070f7e)) (q (w 0x206403b87968073 0x2c0401f40c984ce 0xf9406487c1048e 0xe428583dd07ce) (w 0xe6012812f008a 0x341404d834115e9 0xbe473785d30df2 0x75c32a87cd05ee)))) (q (q (q (w 0x40204dc50709c6 0x26c285826700ee 0x940228039025e 0xd043978030808b) (w 0x25c0208a3d202e 0x170c220850703ae 0x1b4c51e803e8083 0xf9c0eb81390f82)) (q (w 0x114020850b07ba 0xa40578039004a 0xe63e1879f0112 0xfe1758655018d) (w 0x9ba020cee51b45 0x236c17d82a113ba 0x12b42538d5d0e36 0x313a022cfcb0082))) (q (q (w 0x2da44fa4077839a 0x2a1c3e840899016 0x12bc02287cd0112 0x1f4c25285090a0a) (w 0xa40978039026a 0x1dc29d40898022 0xa44ea80890d56 0xd1417140778072)) (q (w 0x22628480f7072a 0x2245e986470865 0x21dc46880e3039a 0x1f0c01c802900ee) (w 0x167c08c40298f8a 0x197201ccc0305ee 0x3fda03bc6571ece 0x15e4014408987ca))))) (q (q (q (q (w 0x3fcc61640978c2a 0x1f3404dc61d07ca 0x2be25782e912ea 0x31d2063c20f0e19) (w 0x2772064cccd1336 0x3c5a069c24f0412 0x129c25687c1049a 0x379a06ec63507ca)) (q (w 0x1b2c0268139044e 0x364c3818c390b3a 0x1444285902509c6 0x1152080c3e50a66) (w 0x321414884df0aaa 0x3dd44ec85f50bee 0x40425280dd05be 0x1efc31a860f01ea))) (q (q (w 0xa401283e50d76 0xd461c410d812e 0x374088c101131e 0xa41f286bb0c1e) (w 0x141402240dd8c6a 0xc6c1f2879f16fe 0x18d408680dd0222 0xf9435d80970c1e)) (q (w 0x40206ec029004a 0x1aec40e8f170fea 0x1e6c07a844907ca 0x9ba080c3e50d76) (w 0x3db40208fcb1d36 0x113436184df016a 0x4d401a8361068a 0x1edc4c78e5116fe)))) (q (q (q (w 0x2bc4058101090a 0x18541f280dd0d2e 0x110401485010022 0x1f3401280970c1e) (w 0x326432a822a812f 0x25c3e140af9c92 0x319c0fb88da812f 0x31cc05182b50576)) (q (w 0x326402e83e70ed6 0x28e09b82251426 0x357206ec205001d 0x297a080c505046a) (w 0x1dc25684a71d72 0x436080809316de 0x14ec61c83230625 0x8d41ce41118a22))) (q (q (w 0x44e27183df0a0e 0x4561c68eef0725 0x44208ccde31769 0xc4c61c41118226) (w 0x4863998ba10237 0x48458183210235 0x24c5b7850b07be 0x1e1a088c10d0222)) (q (w 0x3c2051c0290146 0x1dc46d81f51e5e 0x1ccc3638ba11d72 0x2dbc25684a71aba) (w 0xfe208dc1010126 0xdc00781a902a6 0xcfc6f18387005a 0x11548108411085a)))))) (q (q (q (q (q (w 0x138c089811506c2 0x2eaa01bc61309be 0x1340bb81ad02aa 0x1ccc5d08c391e5e) (w 0x5540d6411396de 0x2c4c4f983210716 0xf7c08986231606 0x2f4c01b80930a16)) (q (w 0xa408880a30236 0x9404b85c30882 0x1e6a01bc7bf01ea 0xb12049c78b150e) (w 0x50404940a382aa 0x5fc0d440938f16 0xd9c0784111809a 0xf9c363805d0726))) (q (q (w 0x3204189875c81e3 0x6dc0dc8ee50462 0x1f447c087c08227 0x12bc6ae80f10126) (w 0x1efc07a80970882 0x1152049c029006e 0x3c61b083670232 0x4440e3856f0461)) (q (w 0xf9c37f8c390626 0x3c480a81151776 0x3c65e984df09c6 0x44c1b38e1b05f5) (w 0x1c4c37e8c391606 0x1b3436586d10e0a 0x14341f383df0272 0xa404980f10a16)))) (q (q (q (w 0x184c01280970b86 0xde01b87bf01ea 0x24e13780a304e1 0xde01b8063012d) (w 0x3b1a051ce410235 0x9bc3888e9b1d52 0x1b0c12a8f6d0126 0x39440208035068a)) (q (w 0x2dfc284850516f6 0x12b4051808700be 0x1e7a043c4a5095e 0x38f422740939c82) (w 0x3a6a051c61309be 0x30e401985df11b2 0x1aac020842f0a76 0x28c3b7879f00be))) (q (q (w 0xdc24280870126 0x140430a80250f7e 0x25c2e184410052 0xcbc32740378f86) (w 0xf9411385d50af6 0x12bc252885f10c6 0x140430a831b0d3a 0x3a4c7088ec68083)) (q (w 0x10475682f30202 0x1972020c4ad0022 0xbcc080810d129a 0x1042e180251d5a) (w 0x12b425380370052 0x68458785d48083 0x234405382a11ad2 0x21e1f28ffd10ee))))) (q (q (q (q (w 0x37cc8118af315c5 0x944053862505ee 0x12b425384af1dfe 0xdc01480251d5a) (w 0x2ec01240418082 0x319c1a080868127 0x21e1f2850b0866 0x21c4ba8b3b0135)) (q (w 0x30e40bd8d68810f 0x1f3204bc877014e 0x21e0498025010e 0x1dbc5cd80350329) (w 0x3ab404b409b9612 0x3ab477f809b004a 0x24c04385c3004a 0xde01b80290082))) (q (q (w 0xbcc74990231771 0xdc3e140419d5a 0x168c10b8dbe806f 0x9bc75b8270810f) (w 0x12a425881608127 0x18a46088aca812f 0x1f4a04dc9a50ce6 0x15dc3e140a3934a)) (q (w 0x3c60d887ce8177 0x1f4a080c1ef1411 0x39043e1410d9596 0x1f12089c0f10223) (w 0x1294257811318a6 0x45606787b88227 0x1f145df80cf0f3d 0x129425787cf0226)))) (q (q (q (w 0x466234848e8227 0x46e252809b0fa5 0x17f42fc41218fa2 0x11a4302856d115e) (w 0x1f340c981208253 0x144c3e7811301e2 0x3a0a089c7cf0ace 0x13cc79f4121a022)) (q (w 0x4de7d78c930f92 0x148c43d8cad0851 0x1f120b1c67b09ea 0x4de08984a5026e) (w 0x1f220b2c2f31239 0xf7466641778226 0x67e6de81768327 0x18142ae800d0409))) (q (q (w 0x1f3444f8a96801b 0x6862ae84410f96 0x1f4c0b1c46102c5 0x12ac25285670342) (w 0x44c0cf87d10966 0x482089c177026e 0x13d40b1852319ee 0x2012090c4610cf6)) (q (w 0x1f3a09bcc4107f6 0x12bc40e41138226 0x116c3e24163902a 0x1f145b887c882ef) (w 0x1f043438c7e833f 0x68608984a51f5e 0x12b425386351b25 0x24a0dbc3e50b3e))))))) (q (q (q (q (q (q (w 0x22b41288df303d2 0x12944e787cb0f7e 0x6fe34386350aba 0x1f2a0e9c30b11a9) (w 0x1f342ae87c3036e 0x1f043e281bf08ca 0x6c408985670342 0x165c0e981c28343)) (q (w 0x192c32785f70c5a 0x6843e441b78d0e 0x1f2c7ab87be8343 0x74e61887ca837f) (w 0x2e9c17382eb0f9a 0x222464984df0aba 0x107c22d84a5177e 0x1eca0dfc55d037e))) (q (q (w 0x6fc3d887b7152e 0x137c2b381a10aba 0x20da0dfc1b11926 0x1f420ebc85d095e) (w 0xb047da41dd8592 0x6840df819e83cf 0x686634880c833f 0x3ebc64983590219)) (q (w 0x314441e410d894a 0xc342ae803c837f 0x17dc1968668807b 0xf427d88f10516) (w 0x19f4302855d061a 0x46c08681dc807b 0x4363e787c9033e 0x49208dc0190699)))) (q (q (q (w 0x289c04182cb1e5a 0x2e06c800b028a 0x24ea041c11b04e1 0x3b8206cc4ef09e6) (w 0x8ec5204125868a 0xf243df419f94d2 0x8343e941dd8ff6 0x1f4426284df0f9a)) (q (w 0x484230855d03ba 0x1f0408684a50f9e 0x4363e785670226 0x5ba090c695182d) (w 0x1f020b7c4630d2a 0x1f3c08981dd8122 0xb04378410d821a 0xd044d541138572))) (q (q (w 0x10bc219863b082a 0x27e415c887c83d7 0x7de2cf8dbe83df 0x2b1a104c4631945) (w 0x2bb43cf420b8572 0x86611c8bf0841b 0x21fa10fc4e3161d 0x10bc2f385df0126)) (q (w 0xf9431a8f2b0ff2 0x8ae22d87c515da 0x2cb44fc84e30415 0x3cac3fc87d1152e) (w 0x1f0c3cf83e50456 0x5e42b781aa8457 0x3e8411587cc8463 0x1f3c08680f10fa6))))) (q (q (q (q (w 0x8d62ae87988457 0x1e9a11dc9d516fd 0x8d411d87b3041a 0x1f4408989f8841b) (w 0x4943df8aff0ff2 0x5dc2ae87cb07ca 0x8343cf87cd007a 0x1e9c68687f6807b)) (q (w 0x1f0c106803d0476 0x118411580f10f92 0x113201ec7cf021a 0x137c28541779326) (w 0x1e7c3e683e502ee 0x1f0c01e810d01e2 0x5240cf833a82ef 0x8ae4c18818841b))) (q (q (w 0x8d62798d5101b1 0x301211dd0111926 0xf40bb87c90c0a 0x7bc40342418f9e) (w 0x38fc29341ef90b2 0x14ac66f844c8493 0x92475784d309e6 0x7bc3e9859f0292)) (q (w 0x40442ae869311c2 0x7bc4c187c083df 0x7bc523822a83df 0x4343e482410fa2) (w 0x1f3c0788177007a 0x5dc3e4403d8f3e 0x5dc33d88dc82ef 0x1f4a01ec7cf007a)))) (q (q (q (w 0x5de0ee8f2b1882 0x20343ce813f0231 0x5dc795874f0112 0x4dc429408983ba) (w 0x11a4044884b102a 0x3c2044c55d0122 0x4de3e7803d02ee 0x2c320bbcf651289)) (q (w 0x1f4408c82bd025e 0x4dc0bb880d181a 0xf4078808903ba 0x2263e6810d0f9e) (w 0x167477a8df31095 0x2b2c4158dbb05d6 0x19cc04d8c110992 0x4662ae86050c52))) (q (q (w 0x77408c89830fa1 0x46409487be8233 0x46433d8bfa8233 0xf408680890f9a) (w 0x15b43e180f10f9e 0x2c141bf403d8f9e 0x1f22044c4e31776 0x159c01e410d9fbe)) (q (w 0x170c7a8403d8f9e 0x8a45338c4a8233 0x4de25984ab073a 0xeaa0bbc61d1cc1) (w 0x5dc0dc81b5042e 0x9540ac86a882ef 0x5dc31c826f04e6 0x12cc255873701ca)))))) (q (q (q (q (q (w 0x6d6072875e82ef 0x27420f7c13d1295 0x8a6273886b136e 0xcda115ca551729) (w 0x175a0cfc697033e 0x906067846f1976 0x206440b8a25101d 0x93601e87c68493)) (q (w 0x99e40f80910f71 0x20720b4c1690f49 0x2042135c7b70122 0x1e7a136c7ab0122) (w 0x2afa145c7c10122 0xbd417784e7158e 0xa361138b6d196e 0x682147c6870fa1))) (q (q (w 0x1fcc0738805144a 0x1a1c7a485eb036e 0x1f1c3e882df09b6 0x68628987cf007a) (w 0x9ac5128c4904cd 0x144c0d087c90f52 0xf43e787c70122 0x6861b18b7a8123)) (q (w 0x1e9c06784731115 0xf9444d84db0342 0x203c1248817103a 0x1f1c2ae8091102a) (w 0x246078803d0f9e 0x246048856d0f9d 0x39c27286e113d1 0x13220d0c55d04ee)))) (q (q (q (w 0x2f343008c691b92 0x204413686870342 0x19bc048883b1066 0x1f3401e87cf0f8e) (w 0xf9409a89f68123 0x28e26d80a28343 0x4bc02180cf19fd 0x289405184df0a1e)) (q (w 0x1f1c79580bb07ca 0x24401e87c90f9e 0xacc58640a38fa2 0x4d40d088590b06) (w 0x136c2ae8db50aba 0x6de1b1898e8177 0xf43e380bb12d2 0x1f4404880a30f9e))) (q (q (w 0x27fc21140bb8f92 0x203423988fb04cf 0x136c3e787b9022a 0x9ae4b487ce822b) (w 0x36fc02b85a115ad 0x89c0758dfb01d2 0x45466e889484db 0x9ac51283e504da)) (q (w 0x1f3c3e384db0a26 0x2ec3e480a3044e 0x2463e88091007a 0x1f34048803d10f1) (w 0x28e06782668123 0x1f143e78d090121 0x24601e87c70cde 0x138c730820b10ed))))) (q (q (q (q (w 0x18746e583e506fe 0x283c3af40bb952e 0xd9c1f287f90c3a 0x144c0db87c2822b) (w 0x1f3c2b680f1049a 0x1f3a0dbc7cd0f92 0x3e6c3e7420b8516 0x5744604267836e)) (q (w 0x147c2be8f1684d7 0x1e7a149c36307ca 0x7763e781dd036e 0x129421c80a30f7d) (w 0x33c1368293142e 0x1f1c1338f2b0f3e 0x3c40ee87cf0122 0x10ac0db803d0f92))) (q (q (w 0x1f343e7856d0f86 0x6de073824c8147 0x1f3c05181270f81 0x64c2924127836e) (w 0x1f4c2cf8b6d09be 0x133c15e8c1d0216 0x64e29687868217 0x133c60e810b0cf6)) (q (w 0x144c3e182bd08da 0x28c0488127049a 0x1e7a085c7cf01e2 0x28c08581279ec6) (w 0x28e3e687cf0ada 0x1f240518c370f89 0x1f12085c03d0f8e 0x5dc21741b78146)))) (q (q (q (w 0x264412641778826 0x1f04349820c83bb 0x82c3e7810b03ba 0x1e5409b888e8417) (w 0x39c34988070892 0x1e1a09bc55d102e 0x30541088303145a 0x9fc3498a690892)) (q (w 0x20ba106c90b0f82 0x83440781d902ee 0x93409b81dd0c0e 0x6dc08580910f9e) (w 0x15b43e7828b0416 0x11fc0c441378f9e 0x260c25580e50f86 0x28c1268f2b0f8a))) (q (q (w 0x1f3c07881370122 0x144c14687c282ef 0x1f1c07881370122 0x48c4ab41b7807a) (w 0xaf42098f5301d2 0xf43e387c50f86 0x244051813701e2 0x19ec066879e807b)) (q (w 0x5dc0db803d0fa6 0x1f3c2b6810b0f9e 0xf63e781190f9a 0x1d7a048cf510f9d) (w 0x3843d040a38b7e 0x1f2a066c13501ca 0xa8438640f18ac2 0x3d8405d83e50072)))))))) (q (q (q (q (q (q (q (w 0x392c5de403984a2 0xe43e640bb95fe 0x35ac6df403990ee 0xe43e9410b9ff6) (w 0x3d84053403980de 0x4662cf8c0304a2 0x18e462c80db0105 0x1874734813d1cf2)) (q (w 0x1c8c43b8f690232 0x300c37a86d30de2 0x20e1288f610b3e 0x121209bc1c91eb9) (w 0x1a74428861b1a9a 0xc6c7188d3f02ca 0x21dc15981370106 0x214c2cf80e7107e))) (q (q (w 0xe0c30a8039109a 0x2a5a01cc03d01e2 0x1c3413540898112 0x39bc37886db054e) (w 0x2246f68c0307ca 0x1bc437a86f70db6 0x167c0858e6f1806 0x1ebc3dc83e5054e)) (q (w 0x94407880390f66 0xe4c01a80f28073 0x9544ee843b09ca 0x22636083e504de) (w 0x222085c22d1e19 0x215a044c6f113a2 0x284272880b0c22 0x363420e4165807a)))) (q (q (q (w 0x57436b85310bd2 0x2266d1808882ef 0xf9404489b91f55 0x7762b08840836f) (w 0x82e02580350725 0xf940db856304e5 0xdb439486d6836f 0x4ac02a808102ba)) (q (w 0x8361f280f9130a 0x8b602a801915e9 0x1bec099810b0061 0x1b7c36d820d0e52) (w 0x5dc0ae80050dae 0xe0c0ee80290856 0x9c411685a307ca 0xa6414d8b03007a))) (q (q (w 0xa840b2870d0c4a 0x162d183e5036e 0x2c0c5608f090061 0xae408989d10e5a) (w 0xa842d180050c3a 0xc2002c3e5036e 0x5741d886d70e52 0x1784138822d161e)) (q (w 0x1c347e58fab09c6 0x40241f282a102ca 0x3eac4e8410b841e 0x83c085861d15ca) (w 0xf940db82a1000a 0xc2002c0390f9a 0x1e8c7d2872f075e 0xf9457681a1132e))))) (q (q (q (q (w 0x1f4c00287cd026a 0x39bc8098088800b 0x32da044c3e50b3e 0x224107870d13a2) (w 0xf942cf90131cde 0xecc7d240898f9a 0x167c57689972012 0x1f4c04487cd026a)) (q (w 0x1e7c3e48039000a 0x17c05d8996800b 0x408c06f8bc88073 0x3bcc053403f807e) (w 0xf944c782df007e 0xa9c01c812f010e 0x143e8803d0fda 0xfc2638876807f))) (q (q (w 0x265a01fc005054e 0x1efa044c3e5195e 0x3b94386403f807e 0x34c13782a1014f) (w 0x222422a819909be 0xf9420f84db16ee 0x2bd419f898f06c2 0x2ee309808700be)) (q (w 0x2ec069c0370f89 0x1f1c01e83830f96 0x143e8803d0142 0x21c34640a1807e) (w 0xa0a05dc3e51d96 0x3b2c7ed80bb09c6 0xfc13f80a10c3a 0x14043805f07ca)))) (q (q (q (w 0x39043e687d30f82 0x188c25d403f800a 0xf9451c8a17008a 0xec47ab8b7f026a) (w 0x17c57a859f2012 0x402473783b1043e 0x17c1f28af50b3e 0xa6408a40458fa6)) (q (w 0x3d5c0e58cb713a2 0xf9476587f9131e 0x1401f80450fa6 0x3bfc4f040058f9a) (w 0x1600287c8807f 0x11651580330ebd 0x28610b8e551a0d 0x1b3409e82bd2009))) (q (q (w 0x3f6c5078fd50dda 0x2ee02f861d0142 0x30ea002c0050f3d 0x1cb437a80310236) (w 0x2eec27284af0e46 0x315c4cb8511177a 0x44800403187ca 0x143e8803d0012)) (q (w 0x45622382968217 0xf400280111911 0x59600887c68237 0xb6c5214177807a) (w 0x98c3d6835f0aa2 0x64418688870bf6 0x4543e587c10f0e 0x265c26f81770436)))))) (q (q (q (q (q (w 0x45608d810b000a 0x1f043e5830d0f21 0x1408d8115026a 0xa9c5f841158f9a) (w 0x46e1f28ecb1ffa 0x46e08d80fd1005 0x46c13f80fd0f8d 0x10ac328810b1faa)) (q (w 0x45400280110012 0x4aa07ec7cd007a 0x26141f283630102 0x44004842b0f8e) (w 0x42e01e80fd000a 0x3bc44238c491025 0x44004810b026a 0x2172085c03d000a))) (q (q (w 0x2408588430036 0x42e01e80050022 0xe4c53180f71109 0x1f1c3e6836307ca) (w 0x3f400280110216 0xc0794005807a 0x1e7c00287c881fb 0x42e0748616800b)) (q (w 0x256208ac4a91879 0x46e1c980138026 0x4f2095c60f1b89 0x185401f86cb0d6a) (w 0x3f9401e8b7f0a02 0x3324409403f800a 0xfe01f80f082ef 0xcfc4e183611889)))) (q (q (q (w 0x7420c8c4571b22 0x10c42bd82b3067e 0x7c420b85cf1cb2 0x409c2ec86c303ea) (w 0x1f1411c8033047a 0x5640aa81531456 0x6420ccc2271c4a 0x1f2c0cc87c70c1e)) (q (w 0x1f4400280f1007e 0x6467ea8bf0807f 0x283c3ba81998d0a 0x132c00541a18c3a) (w 0x2cc1d2800f0f0e 0x1b0c5468ced18fa 0x28c407c804b00aa 0x2e22b841f1492))) (q (q (w 0x29bc1ee84df1635 0x2ce30e85a31f56 0x684095800b0f95 0x103c3c3400b8fa6) (w 0xaf460e8457099e 0x185400587c10d32 0x4f2005c635007a 0x2fc436989fd0bb6)) (q (w 0x1a145848fd50dea 0x6de28087d30c3a 0x137c62e83610721 0x2744369886b027a) (w 0x2cc7ea85010dea 0x4ac097861d141e 0x1f4c22b800b036e 0x129420787e28167))))) (q (q (q (q (w 0xaf434c87d3126a 0xf430a80b30636 0x1f1c00584570c6a 0x57477185e88017) (w 0x1b0c12a8f6d082e 0x283c07c804b00aa 0x2c0d087c50c3a 0x2162025c03f000a)) (q (w 0x12e02580b38ac2 0x3eac1058cf50329 0x187450783e9024a 0x373c53741959faa) (w 0x4f436683970b46 0x1874507886f032a 0x1404025800b0f8a 0x19120d0c03f000a))) (q (q (w 0x145476b85bf05de 0x187450781a1057a 0x12c002803f0016 0x3d7c0c8400b8166) (w 0x3abc06c404b84a2 0x12c0958a8d191e 0x17c30e80a1141e 0x2c0028457083e)) (q (w 0x2ea025c7d3007e 0x1428087c5032a 0x3bfc18888768167 0x31d409e40bb9faa) (w 0x36637a8ba30da6 0x2bcc31b82551c09 0xcc61c86c31d86 0x85c7128a2b02b2)))) (q (q (q (w 0x79c4378fad01b2 0x20f405d803d1faa 0x14045bf804b0166 0x2e005803f000a) (w 0x4f411382bd0089 0xce7ea86f50da6 0x10ea005c00b0f8d 0x1bc438686db0fbe)) (q (w 0x3e42518055041e 0x4dc251403f8b3e 0x3efc618403f807e 0x404c7f3831907c2) (w 0x167c280803f008b 0x34047eb8272807f 0x1562cf804b826e 0xfe005803f0009))) (q (q (w 0x1962059c9bf1075 0x9bc2f0825313a2 0x2ee2cf8083018e 0x34fc06cc62309d1) (w 0x36e42a5412b8b3e 0xc7c43f41958a92 0x6542f285dd04de 0x1dc37a875b0256)) (q (w 0x167c05d812b9c9a 0x167c0258501008a 0x2ee2cf812a8097 0xfc005804b0009) (w 0x17941298194807f 0x211a025c0c704de 0x1fec406412b82ee 0xfc3e941778792))))))) (q (q (q (q (q (q (w 0x404c1c48e1a807f 0x128c15e808313a2 0x283c65b8fd501f2 0x3f40ae41958c3a) (w 0x1b3436586d90d7a 0x17941b3813d04e2 0x404c7468e1b07d2 0x283c65b808313a2)) (q (w 0x20e7ea81950c3a 0x18745078a530175 0x14043e98083032a 0xfe0058005007e) (w 0x20e1b3817f0a9d 0x167c04180c70ebd 0x2ee02a8501008a 0x333455f83e11a21))) (q (q (w 0x3cc7b680bb044e 0x1bd437b86b10ee2 0x3d5c02a875f041e 0x1404022859f0106) (w 0xfc00580050fa6 0xcc09889d0808b 0x283c0508b7f1faa 0x17c65b8f570c3a)) (q (w 0x140401f80450fa6 0x762005c00b000a 0x59400540338c1a 0x28fc354400b807a) (w 0x6c431403f8dca 0x1f4a022c4411f0a 0x8e1c1803d0046 0x3ad409e8e7f1455)))) (q (q (q (w 0x2962041c6cf0de2 0x3ad40418a2b03e2 0x394070803f0de2 0x20e5bf81e701ce) (w 0x32dc7ca8e1b13a1 0x8c00540bb9faa 0x8c77880088047 0x20a07ec03d0016)) (q (w 0x1404078805f1faa 0x20e07e800b000a 0x2a019c0330f11 0x54412288a91322) (w 0x39c01186830066 0x20c1b18c5d000a 0x15f40fe40338016 0xd8c00b8c131306))) (q (q (w 0xcc28087c1007a 0x20c07e800b000a 0x2cec7c88aac8067 0x2c7c50785c50b96) (w 0x2c46b9861f1562 0xcc0c48b7b07c2 0x3f4041836301c2 0x140400580230ca2)) (q (w 0x2b92002c7cd000a 0x3e5452f88db1c36 0x3f541b18a810886 0x14bc1e487b68017) (w 0x16002879e8047 0x3412019c6131fd1 0x1cc2f48d97082a 0x21dc08986c10e72))))) (q (q (q (q (w 0x3ab4128861d141e 0x4cc07c407390de 0x9401e405b80b6 0x3f601287c68107) (w 0x54640180111019 0x57642c80111081 0x5964318011108d 0x5fe01e80371069)) (q (w 0x6aa0cac0630009 0x68630e8b3f03e6 0x204a0dbc1cb0f91 0x214a0e8c81f0022) (w 0x120ecc83f0022 0x1d6c05541dd8ad6 0x2ae4e886f510d6 0x1e3a0f8ca8910a1))) (q (q (w 0x1c320f9c2c11f26 0x9cc129856f1a02 0x4d40ac8f5f1c4a 0x150445941fd96fe) (w 0x554105c0c70e1a 0x9547b680b704de 0x8c47ab81fd0d86 0xd9c5bf813500be)) (q (w 0x6ac2a38ae483fb 0x3f540f38b4513a2 0x17c1188f5703fa 0x79e5bf813500b6) (w 0x2d142f28ee504dd 0x1d7a0fec31316c2 0x3892053c1fd014e 0x29a0aac1551a02)))) (q (q (q (w 0x79c5bd85070d1a 0x5545bf805b026a 0x29e02f82311eae 0x94c7af837b0415) (w 0x5541b3875f0e1a 0x79e7ab805f0462 0x151c03b80d90cb1 0xc7c191875b1456)) (q (w 0xd9c3af81e71e3a 0x17c118815516fe 0x17945b04077814e 0x6aa06cc75f04de) (w 0x1b542a1813d013e 0x33ac24887270bd2 0x3b947af8dcf113e 0x31c3868253053a))) (q (q (w 0x8c406c80a716fe 0x2dec1d4805f02aa 0xfc20f3c0771386 0x79c7aa8f1d0e86) (w 0x1dc5bd89c30752 0x55411880d9014e 0xe6c673407780be 0x274432d875b09d2)) (q (w 0xaf415c861d0dea 0x8c405380d900ee 0x3f40aa805f1eae 0x654002803d0b86) (w 0x382c059407783ba 0x7c409781310de6 0xe740058b471296 0x5c2e18a8109ca)))))) (q (q (q (q (q (w 0xea405884df07ba 0xf41b18b7b0312 0x7c477880b28017 0x1b5410a81ee814f) (w 0x1dc47128fd51352 0x29c558876317d2 0xea401e80170b86 0x382c41d40a782aa)) (q (w 0x1f243ec80451572 0x35cc58f80a71306 0x5c5bf812f0a0e 0xea405884df07ba) (w 0x2c1b18b7b0312 0x77403b85c3007a 0x2342002c005032a 0x1e7a005c877039a))) (q (q (w 0x401c6604005800a 0x99464540458576 0x3a8c66240778c26 0x5c1b189f904de) (w 0x3c041c640a7807a 0x257a058c3df0962 0x80a06cc61d04b6 0x55615e803d002e)) (q (w 0x282404bc0971675 0x1bd20c4cb271a7a 0x236a0cacb27012e 0x23dc0b0805d0462) (w 0x110c39981950886 0xd8c01e80171502 0x26a4558839c82c3 0xe4a0cac6f706c6)))) (q (q (q (w 0xf7c258838d0586 0xd8c37a86d3032a 0x20458f89aa83bb 0x79e1b18b3b1cbe) (w 0x1c8406c805d11ed 0x5c540844302c2 0xc920b0c363007a 0x1d020f7c2131c36)) (q (w 0x2043bd863f0b52 0xd8c0f381950dee 0xfb42ea408182c2 0x4ac41f41959406) (w 0x79e05988328257 0x178438782c504dd 0x6e46838b030e66 0x440bb88528373))) (q (q (w 0x17320b2c1650256 0x1bdc5018fa5160e 0x1479a41779c9a 0x7f603187cc83e3) (w 0x80e421801110bd 0x3e2049c5e10125 0x82e3e281350b36 0x1f2a106c0050f85)) (q (w 0xdc410420f8aca 0x129c6f882c4842b 0x1f2c2af820c8437 0xce01987fe841b) (w 0x9cc12983af0435 0x86e13886ab139a 0x87e00289630f85 0x143e181190ea9))))) (q (q (q (q (w 0x46601e80fd041a 0x12e2cf80550095 0x31dc70d803506d1 0x12c80983e30372) (w 0x3cd4106800500aa 0xf407e8119000a 0x1f1a08cc03d0fda 0x6e601e801b043e)) (q (w 0x1f1210ac2150079 0xb44137423d8372 0x352407c85e5034a 0x6960ac859f1842) (w 0x85c80983e305a1 0x28e2122c59f018e 0x9bc29d85e10a0a 0x86c0ac81a5048a))) (q (q (w 0x110411e81a580aa 0x3cd4002820d0232 0x694418421b800a 0x28e40bc8092834b) (w 0x6942728e871b82 0x86c07e40938b3e 0x3cd20d2c03d0882 0x1c0d28bcd0126)) (q (w 0x1401e81190372 0x87c1054093841a 0x834049806f0882 0x400401e4119800a) (w 0x208c3378820834b 0x4640d286628373 0x6960038bcc8233 0x174c15d83e302ed)))) (q (q (q (w 0x5de113859f161a 0x5dc10f8f330429 0x83409a8f83000a 0x210a105c1190126) (w 0x3340bb88230ad2 0x1410581351f06 0x33608c8093041a 0xad45d181f90be1)) (q (w 0x2c3419482b30576 0x21241158843044e 0x1bc00d84db02a2 0x140430a8083034a) (w 0x33401e81350636 0x1be10680930232 0x434407897d1049 0x3362b587cc8127))) (q (q (w 0x2c7b080c70b3e 0x373a086c25110ee 0x404c47a865d075a 0x167c025856f1fce) (w 0x79c08684411e6a 0x6c059404b8126 0x24e7cb812b002e 0x1caa025c03d0096)) (q (w 0x3a1418c410d93a2 0x43208cc59f02f2 0x15408c80c71b46 0x12c7ab8f350b3e) (w 0x12e01e80930882 0x16940bc8fe71139 0x12c0b281d080ab 0x12e01e80930882))))))))) (q (q (q (q (q (q (q (q (w 0xe743118be51175 0x9442a183f3076a 0xbcc395409392ee 0x24c0988774818f) (w 0x12dc063859f0b0a 0x1d0c3a889fd002a 0x8e478e8e110d5e 0x21dc7b080df2046)) (q (w 0x944179804511a2 0x3ca00ac04b0882 0x1bd435880030002 0x2d8435740038472) (w 0xc6f685e504aa 0x8e437a86ad0dae 0x56c5b086c28007 0x9bc13985e504aa))) (q (q (w 0x54001c0030576 0x834037804b0882 0x1cb43ab4015800a 0x17743118be709d2) (w 0x169417a86590cba 0x105427488708127 0x1bd400c875b0862 0xbcc02288d10432)) (q (w 0xc022c2390126 0x12c2208093002a 0x56106800500de 0xf43ec85711045) (w 0x114049800281e7 0xf400a80f3002e 0x14106806f0096 0x2e9c44980dc8007)))) (q (q (q (w 0x201422c841f0c26 0x5629f88251066 0x1f12019c0331041 0x310400a80331fbe) (w 0xeb40ca40158096 0x89c2cf8abf0ba6 0x114c78d89f48067 0x1f0c01987cd0d12)) (q (w 0x3ae43e486f50e86 0x15400a8af90472 0x1fc41140158096 0xf400a87da8067) (w 0x1bc00180151bca 0xe002803d041a 0x20bc4298fdf1079 0x47446640158022))) (q (q (w 0x2141fe85230ec2 0x212445e81170cee 0xcc00d892b08d6 0xf400a81a51f2e) (w 0xf433780fc802b 0x140378003002a 0x83c3e140038fa2 0x15d441c8974802b)) (q (w 0xce572886b1606 0x20ba022cfd50f25 0x20f2025c8230022 0x34b43e34055800e) (w 0x21ac073804480df 0x1fe59384e50396 0x43a042c4b11359 0x106430f849301c2))))) (q (q (q (q (w 0x371c137409389c2 0x3f5428483151b1e 0x157c3e540dd8b42 0x1f3412187c281e7) (w 0x203c31387fe821b 0x1f0431387be821f 0x43e0878824822f 0x46600285710f85)) (q (w 0x1f4a08ecfdf0f8d 0x4743e1412b800e 0x16fc67a411d800a 0xaf44c181f30472) (w 0x373a0adc7c50263 0x167c54b81659cf2 0x140408b80f30c3a 0xc08e87c502b6))) (q (q (w 0x45c77f8198822f 0xc08c861d03e6 0x168c0b28a6e822f 0x7cc30e810f0156) (w 0x3ab40c840ab9faa 0x2ac087c1f31dfe 0x47408b88210262 0xc08c80050a02)) (q (w 0x2dc05d8ae28157 0x1cb4354836904aa 0x29bc73c84e3177a 0x6842d180530092) (w 0x3f540f9803313a2 0x6dc79987c90c3a 0xc0028119021e 0x12600287c30156)))) (q (q (q (w 0x1d32051c2bd0145 0x14c01f40ab83e6 0x32dc39d8cdb0d5e 0x11437a86f70de2) (w 0x283c07280a31faa 0x39e46fa403f8c3a 0x2842d18fab00b2 0x3f540518229007e)) (q (w 0x3ccc30e8a0f01ca 0x1243e180e70a02 0xfe00280030232 0x12401f807f0f91) (w 0xf407e803f8006 0xf1c2f08a0e808b 0x39c14887be8093 0x10342f785fd1d2e))) (q (q (w 0x393c1fe84cf1402 0x5c02a846b06aa 0x1f0c01e803f008a 0x3740da403f800a) (w 0x1f2c7d4804913f2 0xfc0f887c90abe 0x14e0018119008a 0x1b2431d8093158d)) (q (w 0x315437b81bb010a 0x15602485e10bca 0x1aa457b8eb50355 0x3d7c07b80e501c2) (w 0x3ea402480f300aa 0x7c43e480530572 0xc08c8045007e 0xe3cf80050f86)))))) (q (q (q (q (q (w 0x2992002c66f1189 0x48201fc8a3171a 0x261c0014045829e 0xc06187c080a7) (w 0x1664bd800280ab 0x203203fc1e50005 0x91c34b4093833e 0xbac1598333066e)) (q (w 0x185443588770282 0xf427286510a02 0x50402940b78006 0x3fec70d81fa80a7) (w 0x9440c088cb1ad6 0xf400d84dc8177 0xa9c3be87cc81bb 0x1f4c0898003087a))) (q (q (w 0x3c41b180bb10ee 0xf400d87d10f86 0x11bc02c40bb81ba 0x2ec3e48003029e) (w 0xc0f287c701ba 0xd8c05880a68177 0x3c415e87c3014f 0x50c02c40dd8f82)) (q (w 0x3863e4800308de 0xf400d87d101ba 0x1efa06ec00303ca 0x1df400140e58176) (w 0x5b2079c0dd0fa6 0x3c4ed85ed06ba 0x27ec186892d00d6 0x24a07bc00311ca)))) (q (q (q (w 0x315c058812f0566 0x4541f289bd0236 0x2164417885f06c6 0x158430a80f301ee) (w 0x1f2400d80bb0856 0xc06e80e50186 0xf400d87d1007a 0x24e3e3800303ca)) (q (w 0x1ff44078b090685 0x1ffa05dcd3d102e 0x329c15e80f1014e 0x29e04985610176) (w 0x1ff4407800b0d89 0x21ac1d981de8017 0xbcc15e8e2d126a 0x2ee078800b0856))) (q (q (w 0x2c05d81550ffd 0x1f4404980a701e2 0x1c12005c03d0036 0x110c14f86e31502) (w 0x2dc40387ff06c6 0x1f22053c56109ca 0x6c04980a700aa 0x1f44005831b007a)) (q (w 0xc0f2803d0036 0x3840b887c28017 0x794005809301e2 0xf400d87d10006) (w 0x1f1c01e83d70f8e 0x1560f2882e8017 0x110400180f50305 0x9441798f610016))))) (q (q (q (q (w 0x3f43e087bf01e2 0x24e0058441007a 0x14a053ca1b0005 0x2de005800308ce) (w 0x1174029c0530005 0x2c01e80b70052 0x1f2205bc0930006 0x2ee00187d1076e)) (q (w 0x14c061c4630f91 0x24c05b800b0006 0x2c001807b00a7 0x16407f81e280f7) (w 0xf42b0802908ba 0xa6005800300a6 0x184c2b0848d00d5 0x14e005800300a6))) (q (q (w 0x16603d80290f91 0x164029890f0211 0x30c03d80290006 0x2c001807b0052) (w 0x200467e88108017 0xe6429a873e8053 0x143c25783dd0fa2 0x23a422684df0a1a)) (q (w 0x47c05f80cb0052 0x4240978107027e 0x1a7403f800b0006 0xf430a80110ad2) (w 0xa601e844101fa 0x2c3df8dad0f0d 0xc05f80a7117e 0x1d4036800f00f2)))) (q (q (q (w 0x1e72029c0030052 0x21640a881d10f76 0x1b40078ccf00a6 0xa4023807900ea) (w 0x2c00884410006 0x31047754029807a 0xa440281d9102a 0xa601e800b0882)) (q (w 0xdc4008c411021 0xde01e800b02fe 0x31044dd8ca910ad 0xdc3df800b0006) (w 0x36b479b40378f82 0x3cda029c00b0006 0x137c02987ff0ed6 0x31f4496808d020a))) (q (q (w 0xdc3e08003083e 0xa401e80d30052 0xa601e844101fa 0x1cec21883cf122d) (w 0x3bfc020841717a6 0x3a4c00f8e111066 0x3ab462082f31376 0x20140ec881504a2)) (q (w 0xf400584410006 0x117423380d2803f 0xc00f8029006f 0x33c210401f807a) (w 0xf4008800309fe 0x282c309841f191e 0x1f12014c01f0006 0x126418b833f0862))))))) (q (q (q (q (q (q (w 0x2e9c1ba80418822 0xc309803d0022 0x369c15d88da80a7 0x2c7c187871426) (w 0x1ae04c8f3680b3 0x1d4081812f00b2 0x121c24e80bd001e 0x323c26f84ff16de)) (q (w 0xc3098011174a 0x7c0148053007a 0x1e1c0578f3280a7 0x21cc081806b0016) (w 0x14e0018053084e 0x23a4007804108a1 0x4400180bf0196 0x7c3098053007a))) (q (q (w 0xa406987c10052 0x61200fc7c9007a 0x20a014c00b0426 0xdc001401f803e) (w 0x7e3e4803d003e 0x2c75c80290ebd 0x50c23181048053 0xa01bc003003e)) (q (w 0x1ad43e640419226 0x2a7c34487c30f0e 0x366c27783a50fa2 0x118c30a810900ce) (w 0xacc02082090286 0x3c01680a30052 0x32c01e800b1d72 0x7c01b8003017e)))) (q (q (q (w 0x1f0401e844101fa 0x167c01f800a803f 0x15a43e687bf0053 0x110407e800308ce) (w 0xb62af87cb007a 0xc00f84670d21 0x107c47d402d805a 0x34c01e40378006)) (q (w 0x117401b403f805a 0x1f441db87c9007e 0x26a201bc01f0006 0x25d4023833f1dda) (w 0x1bdc04281031452 0x5043e180cf012e 0x48c016801f0006 0x1f22020c00b1d5a))) (q (q (w 0x7c0018041008a 0x1f2201bc0370b86 0x7c001803f02de 0x10422e80368083) (w 0xf422080fd0006 0x1f2c01487cc806f 0xfc3e44029806e 0xc014845d08c6)) (q (w 0x1efc01e844101fa 0x323c481808c8053 0x107c63e892d0c1e 0xa401e801108ba) (w 0x8d201bc5010006 0x183c04687c919da 0xdc001845d0052 0x2ec01fc03f006f))))) (q (q (q (q (w 0x5bc3e64041803e 0xc01f87c9003e 0xde01b87c4807f 0xc07a80730f85) (w 0xa429f802d0882 0x1040058037007e 0x1efc01e844101fa 0xc6b380d28053)) (q (w 0x1f24016801f007a 0xe9404580ac806f 0x35141bb823f10ea 0x3694528820500ee) (w 0x424679807d001e 0x53c2318ced14f6 0x7c016800b006e 0x7e00180290c26))) (q (q (w 0x7c01e8ef10f8d 0x212016c36f0053 0x9544af803511fe 0x12a42ba8f3d0bce) (w 0x24d47168e9d05de 0x18745608d3d09ca 0x2c00180f5164e 0xb43df4035857a)) (q (w 0x7e00f87c6805b 0x2a01bc1ff0005 0x31841ce403f8216 0x6ac02e813918ae) (w 0x1acc35181ed0d96 0x2d6c074896102b2 0xc07a803f02ea 0xdc005825101d6)))) (q (q (q (w 0x185a01fc31b003e 0x3f54378873919b6 0x48c362861d1d5a 0x10600f80370016) (w 0x1a543e98a711521 0x1f34001846f029e 0xb4020803f0f92 0x133c0c940458052)) (q (w 0xf400586150d6a 0x1f4c341800308de 0x114020800303fe 0xa4016803f0f92) (w 0x344c2548ef6805b 0x5840c480d91fc6 0xfe593861d0016 0x772016c02d0f7d))) (q (q (w 0x7d47ea85e7078e 0x784018404194c2 0x2c9c2728d3b1d3a 0x12400180f50c3a) (w 0x782018c00b022a 0x3d450b89970962 0x7a022c1150006 0xb601e802d07ae)) (q (w 0x2aa029c4211251 0xaf41b181ef0162 0xdc0fe800b003e 0x32202cc7c90052) (w 0xd401b83e50472 0x164024802d04fe 0xa4005801f0f92 0x2042ad8794806b)))))) (q (q (q (q (q (w 0x8941098ac30f1a 0x71414a82eb064a 0x17f448a82690076 0x10e400782410bde) (w 0x302c2678cbb06ba 0xc6c01680cf0286 0xf400f801b0016 0xd42378029057a)) (q (w 0xe9201dc00303ca 0x19fc5388cb3097e 0x17f404e89148093 0x32ec21c800f0bde) (w 0x302c067846f06ba 0xb402cc4cf0006 0xec63a82eb006a 0x25fa01ac00b0052))) (q (q (w 0x3a7401f403b8d02 0xb413f861d09ca 0xd8c1a5403f803e 0xf9c02e83930ab6) (w 0x2c016800301ea 0xec3c5405d803e 0x22fc01687d300ba 0xdc01f87cd0006)) (q (w 0x1763e48029006a 0x38da033c03f0fa5 0xc07a88650082 0x19a020c01f0016) (w 0xc01680f506ca 0xc3461a40678082 0xb6c38e406b805a 0x206442a830d00d6)))) (q (q (q (w 0xfc020806710be 0xfe001813f005a 0x4fc3e9803b0f81 0xfc27287cd0006) (w 0xb4014805d006e 0xee3e48035003e 0x185401b86b50f0d 0x1f0201fc03d0016)) (q (w 0x11426f87d301ae 0x26401b80290062 0xd4016803b007e 0xa6001801f0f92) (w 0xfdc40f8b850a49 0x16402982eb0efe 0x302c067814308de 0xc45a881d099e))) (q (q (w 0x6c01a8029005a 0x1e2a00dc03d003e 0x6c12088191f5a 0xf400588b5006e) (w 0x1f1401a80030052 0xe01e801f002e 0x2e179817d1241 0xdac0b38279191d)) (q (w 0x6e001841f08ba 0x183c63e83770709 0x8740a386a4803f 0x2d40778fff0d7e) (w 0x169449e836704ae 0xa63ee817d1c32 0xb6001847312a1 0xc600184450fa1))))) (q (q (q (q (w 0xd60c788e712b9 0xd201bc3c90f81 0x3d2c45140358006 0xf600187e88077) (w 0xfe02f817d1315 0x9e41d284951995 0x6c22e88ef0083 0xac020404586d6)) (q (w 0xdac00d845d11de 0x6e00181670f3e 0xac00181670089 0x6c3e340418006) (w 0x329c2b082488037 0x11601881e50ad6 0xc40228ca70f4d 0x49c3e4401b8036))) (q (q (w 0xc125401b8036 0x3a00dc01b008b 0xacc79b8dd51d7a 0x21ac49a8c9909be) (w 0x107c22e87f106d6 0x237c1b585390006 0xc018841f08ba 0x1f0400d87c705e6)) (q (w 0x1663f3884a80a7 0xbcc43584df1dbe 0x7c494405d8006 0x107c63e800f0172) (w 0xc46f82af08ba 0x1f1c018845d00ba 0x3e3e080530036 0x253200fcca70061)))) (q (q (q (w 0x170425488db1e2a 0x3a2417b82f91d3a 0x7c3a38ac114de 0xc430e842b09ca) (w 0x54c13d401f8006 0x5d449e81a7049e 0xacc15b81011412 0x2b9471383470ea6)) (q (w 0x14e00182f30c3a 0xc018836b0b86 0xadc56385d480bb 0x89c1948cc1012a) (w 0x14c26f84e70b46 0x17434c886b15ca 0x1f241b586510c6a 0xc1798031003e))) (q (q (w 0x1e7c00d800f0f82 0x1444ac400f808a 0x37f403080b10726 0x4543e583e506c6) (w 0x1f1c21581ff019a 0x1047b187c90566 0x59c13e80310ac2 0x2c200dc00306d6)) (q (w 0x1dcc3bd87051f4e 0x13845ac82f10b52 0x5f47448363155a 0x170c01880fd00c6) (w 0x2c40ea863a803f 0x16a43b987050962 0x2d6458e8e1b0bba 0x3a241b18aad09c2)))))))) (q (q (q (q (q (q (w 0x7c2e4800302fa 0xc407e80210b86 0x15c21e401f8006 0x2562022caf50e6e) (w 0x3c5c2be8045169a 0x1f3411383e5022a 0x3f40ff801f0856 0x7e018800f0036)) (q (w 0x7c022c0030401 0x53402487d2803f 0x18c1fb846f111a 0xdac2378ca1074a) (w 0x205a024c0031132 0x13dc2ad867f0796 0xe940108049103e 0x22641b5846f1942))) (q (q (w 0x36946bc40498006 0x13dc3e686b50f0e 0x11bc65083a50fa6 0x7fc024889906d6) (w 0x6c07e801f0f92 0x1e7c3e78003001e 0x20947668e68801f 0x2a5c17b82f90ae2)) (q (w 0x540188cb70b3e 0x205a00ac0fd021a 0x16c37c401b979e 0x32dc2cf82f305ee) (w 0x7e30e83e51f56 0xdc42b080030035 0xc0188167003e 0x3c06680150f92)))) (q (q (q (w 0x315c2548a108037 0x7e09a8aed132e 0x742024c003179d 0x6c0ec8049003e) (w 0x3c0b38015019a 0x3c07380030062 0x6e3f38822802b 0x7e00187e70f8d)) (q (w 0x17a41278fcf04f5 0x3e9c0dd873b0e6a 0x37c68382b3056e 0x266464d8995196e) (w 0x59c215861d05e6 0x14607e80030062 0xc3f380491025 0x39c001816700a2))) (q (q (w 0x1f3c0078015019a 0x3e0c5be8acc802b 0x2dfc02588271c32 0xb62024c0e30fae) (w 0x14630e8f8316fa 0xc42b4855b0091 0x34b429f804880a7 0xc9c15f8fcf00a2)) (q (w 0x14c101884305e6 0x18f2024c0030062 0x178412b863f1476 0x84c19083230512) (w 0x5f46438dfb038e 0x164420405180be 0xc09a87c300a2 0x28240ba8a2a80a3))))) (q (q (q (q (w 0x34fc3a982b70646 0x3f430e82f313c6 0x15a4028853f0f86 0x1f9c42640518062) (w 0x12409a80511086 0x24dc07e40498006 0x3f2028c049044e 0x2092029c0311846)) (q (w 0x147200dc0030036 0xc0ec8cc11f9e 0x6c7128153003e 0x14409a80530abe) (w 0x3c00a8049044e 0x26aa00fc00f01ce 0x71c5a44049875a 0x5f46438dfb0462))) (q (q (w 0x4cc3e5805180be 0xd32029cf3516fe 0x644d38d7b0e4a 0x37ec028809f1ca2) (w 0x187402f817d190e 0x1f9c42040198006 0x2dfc02987c90032 0xc21580311e6a)) (q (w 0x2dfa028c55b01fa 0x1443e640198032 0x3f3c69687c280a3 0xea029c7c70006) (w 0x15e201dcc87045a 0x14402983830b86 0x1660078015003e 0x76c0718e431779)))) (q (q (q (w 0x3bcc37b405b8006 0x3b2c02d8505010a 0x28404483e5131e 0xf402f861d1fb6) (w 0xc4028841f0c1e 0x14c02c87c70a7e 0x3f40078015003e 0x3e3e7800f01ce)) (q (w 0x5601a80410f49 0x5a45e385710f51 0x4a00fc00302ce 0xd8c1c98dfd0162) (w 0x202440383e5022a 0x1f24159856b0ac2 0xdac7b18bc704fa 0xc0b380310856))) (q (q (w 0x543e3801f0f3e 0x184c1b580ec8027 0x443df879f0006 0x1efa008c00f0f8e) (w 0x3f3c6584015801e 0x39742dd401f8006 0x81c19380551cf6 0x743b382b30fae)) (q (w 0x2f1c3a385b502d6 0xc412e842b0042 0xd6009879f0006 0x205c25485211299) (w 0x139452289351d3a 0x10ac30e8d3d164e 0xc2da82b30042 0xf43b387d2807b)))))) (q (w 0x66c0188bc702d6 0xd43cf800304ba 0x3c00a80130f92 0x2572008c1270022) (w 0x9c0031f9e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,684615321202122776),(3,17114497145),(4,140203840405625),(5,65289926931155452428738601),(6,1121514516997365801),(7,16644743223),(8,136353737023512),(9,14295687208),(10,16644743350),(11,8120885333),(12,21104030011615697680312991111079862297),(13,959376678235848776),(14,100609676443681),(15,15101239497),(16,12953264180),(17,1013416029232005144),(18,14429438073),(19,405365751596392452),(20,2576143349365575092878768225984536),(21,968391031631585332),(22,136903493345433),(23,309521886191296826383117172780),(24,1745020),(25,38388006967742992052863020),(27,139103320932407),(28,2576145823431785237793468837994500),(29,2576145825246059505524136562991129),(31,34155954762190968970354713),(33,123155503390753),(34,1253440),(36,504463087689670700),(37,900789202827526216),(49,1974374),(50,37782732275082450270797868),(52,633901772789281669218575032353),(55,117111478452310),(56,80274080735272),(67,4685981954811332255785),(71,6751837129488111837209),(72,983152),(74,5192853998652575074272923622055969),(77,1148557009912299735),(80,4686022496002326732808),(82,9076622340857805635616),(84,123154966519841),(89,1013426472713093184),(96,9076662876009137332276),(98,824226905892225049),(99,2576138397605417946854069002158124),(104,563012082338471968),(106,972861642083794953),(109,56631023542345),(125,16979255381),(126,8456708182),(136,900773256150458393),(146,382849953690755077),(148,1148554808607039641),(149,14228111481),(150,37783101264014817041391641),(155,62129789444141),(157,1819489987813892140),(165,2693508391777910202393),(166,123705863905296),(174,1035897191648772182),(177,9298167925025503092800),(179,11073388584),(197,567505785623060556),(198,96218475716648),(203,6752071343057886617641),(205,15503646772),(206,1035923583015108649),(209,55312968442330208312623145),(210,1139528367697019001),(215,609136020532852632870462947481),(216,2039848),(217,792724804889280552),(220,963886881912619080),(222,11953873010817193541636),(223,9372081013107238641757),(224,68727664771117),(231,1823988087332585476),(233,1035897740867649598),(235,9298239993615932465245),(237,38388006895683750760710169),(245,37783433372964888345387052),(251,4685981958111477964848),(255,14295441480),(257,1080933187922559062),(273,508967235394977837),(280,572013780679335944),(281,106114751782952),(283,139104395731121),(285,136904298914005),(302,12282388532),(303,12550823988),(304,12013690932),(314,103366039732276),(315,1139537163924963430),(317,846774597487591476),(318,103365100077108),(325,16710631448),(327,141303955857532),(336,62127776178221),(342,9076834030941080535177),(355,4575067281746565644332),(363,12953559092),(386,1148557009911996468),(387,1017903684128612437),(419,38388006963242141405921340),(420,121502545084448),(424,1017903684128563285),(441,414377898183827461),(447,4686036006804967260237),(455,807167736395668421063154401286),(463,1148554810687758489),(478,5608247083309310836769),(488,9445872513899807907892),(506,1148557009912258713),(550,122060287959238),(570,9076667382909312073768),(571,16643711061),(606,1139528367697231896),(616,1480759518735630159382039777918980),(629,3579051198604076458009),(668,972894631594598548),(688,1892392),(689,62127776047141),(693,1974312),(696,1646632),(698,38388006967750691788636218),(711,140204713058519),(736,38388006873149258003284014),(740,132504036884544),(767,1139534963693428788),(769,139101174472756),(793,1107991073731543092),(817,16980295892),(823,8322211925),(839,1121528813467656345),(852,218254266122244),(854,213858904293420),(855,222652312633348),(858,1116954834894135313),(860,9445872497404247769121),(873,3318049),(877,3252517),(882,3252519),(884,172882053839338139600781396634314574471192),(885,314469716601659354332835184664),(887,9372085469423033810968),(888,217707194990636),(890,222105241501740),(913,3252549),(923,26575847500),(925,27381252195),(926,26374619235),(930,27112816739),(937,563017027993190445),(1002,1892424),(1003,562985690569449504),(1006,4685968447310448222249),(1008,139099228020788),(1011,123709488275508),(1015,1824008432324231172),(1020,508963388110790697),(1058,1121515609998917656),(1074,463922444504809545),(1075,135252682399796),(1076,136896043286552),(1077,69827377741886),(1079,563012081533165641),(1087,572024230469492798),(1089,139100905013300),(1094,3800358077694784905233),(1101,1157562001888608320),(1103,432397797070389324),(1105,4685981958111276490793),(1107,8117490733720175542417),(1109,4685756755037546512428),(1112,27204041057644087024738310),(1121,10268876852),(1129,572019281995743270),(1131,1153060609002799292),(1133,405365751797891116),(1134,140754200305879),(1142,4686036006804967317569),(1155,139100503089204),(1159,10805780576),(1160,4685909891720541642777),(1164,9445746393866841956512),(1170,118209782267956),(1176,508942496181854240),(1177,90712930852872),(1178,69827377725500),(1179,571992890495336480),(1182,571992890495352870),(1191,38387195238940657437827113),(1193,900803498021822473),(1202,136901949841460),(1203,10000318516),(1207,508942495712141344),(1209,84122572824712),(1210,69827377856604),(1221,508942494772543496),(1222,508960089106333704),(1223,4169401049959085973529),(1228,4686036006802416959543),(1232,95668518723636),(1237,504463087689629740),(1241,414377900398346265),(1242,106115691372596),(1259,990895282383364229),(1260,1139548159443697837),(1263,553996086185402441),(1265,4686036000755103006775),(1269,963886881375723584),(1271,835656),(1272,14361747481),(1284,4132570628148563394604),(1291,508960090515800137),(1301,328789163828887577),(1305,9445881489757880590388),(1306,14905261975772955222054),(1309,4132561616001506328620),(1315,136904298913985),(1321,572025879065534511),(1335,69827377872990),(1340,4990044759106894406187790411268144),(1346,1974392),(1354,633898146602546530435076145214),(1355,572025879736934494),(1356,124807187562548),(1357,124805576818740),(1370,135252212572212),(1373,1148541614534877394),(1379,4612194985114704756782),(1381,140202699579596),(1390,103366374359080),(1394,69827377872958),(1401,382851603159367684),(1409,69825498669118),(1414,508942496047636512),(1415,558506283218075692),(1416,59929558425677),(1425,69822679752751),(1428,9298113876332685008950),(1431,12953329680),(1446,37936372719621),(1455,68725651284027),(1457,22542136057861),(1459,141304224686144),(1463,69825297129531),(1464,138544975421525),(1470,572025876515348512),(1471,40134926139417),(1474,122604070346814),(1479,69826370846779),(1480,8302034751047589240992),(1483,1107989974220161063),(1488,1819489987478298665),(1496,117110941868084),(1501,1824027674583752780),(1502,1783495277937418316),(1505,563003286044188704),(1511,117110941712436),(1515,463901001410486308),(1516,633902378359595187678180262087),(1518,1040453574210543748),(1533,140754200223897),(1536,38386973868998526354579500),(1537,69826370822199),(1539,140204444491929),(1543,2576175538829280073255603166199854),(1555,563017030140862524),(1558,4612194978517903646793),(1564,50583239729158),(1567,963886880704634934),(1571,50583374045252),(1581,68725852823612),(1587,6376087637),(1589,9335178538107838930996),(1591,4169428067157797052452),(1601,9445818439365111021713),(1603,3800358072196287201305),(1609,136904097587413),(1615,4686022496006085025847),(1619,4686035998007800373303),(1626,7895855035226115022873),(1627,572025879736934462),(1632,571992890830938160),(1640,1121514514984083508),(1643,117110270623796),(1647,119860794851527),(1648,4648863265240792793127),(1649,1117010369560707136),(1655,9076694401208206639236),(1661,508960090381033489),(1666,4685878360474359619628),(1669,139104395993140),(1676,1013431976379072665),(1677,563003285440143392),(1686,118211795820692),(1689,1139537157682937943),(1697,135802303840308),(1701,609131789255712054971575377952),(1711,100615582687284),(1713,463893304023654407),(1716,33539064520742),(1719,6644531285),(1723,563017029335531597),(1725,10773132748769539981316),(1737,4575301497517041647692),(1738,563017029805154349),(1740,999917878961823879),(1751,4685981958109330333737),(1761,14905261978522136944672),(1767,432397796801945676),(1768,68010194893611054184792209),(1774,1648379043718676529),(1778,14362288213),(1779,4990062091780815136696132941717512),(1780,9076870067985174806567),(1783,1013432526134952140),(1789,463901001410486280),(1798,572008833883758630),(1803,436884902143983641),(1810,328789163828871193),(1814,69827377856572),(1816,4686036006804967137335),(1818,38387564200843729929953321),(1835,4612194978517299568672),(1836,508942496182009897),(1837,68726725271643),(1844,572025879736991852),(1845,314474553079804649486953209911),(1846,563012080190865453),(1850,4575301489820795904048),(1852,563017031214809165),(1853,1819524072808636460),(1877,309521886191296838477745078316),(1880,10201260087),(1887,4685981958111276572727),(1888,1639378441399410732),(1913,69825297080375),(1918,15101304956),(1931,508966136890007593),(1939,38388006891177951707627582),(1952,51132995616845),(1960,2039920),(1973,1139542655241158743),(1977,1892472),(1979,8855396532612066312278),(1980,4612068869479583825964),(1982,1144030862041358423),(1983,118210453495860),(1985,571992889958408224),(1986,1144031967324389497),(1987,14363033721),(1996,1974344),(2003,1842040971433844782),(2006,544997682218082321),(2016,1787959291387576345),(2023,14295408692),(2029,4612235519709502054408),(2040,216195324518277127),(2044,139100167544884),(2047,172882053839338139600892095113155341262872)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2613440 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x300201acf771051 0x32dc54b819701a2 0x20fc4208813077a 0x66c018801f1a5a) (w 0xf60018fcf1762 0x65c73d8e791775 0x203c65b859f152e 0x187401e88270036)) (q (w 0xc5d8819b0062 0x6c037804a8037 0x4c07a8f99006a 0x23a00dc0031f9e) (w 0x2ec43e080358006 0x54001801b0026 0x1f3200dc011001e 0x6c0188f99025a))) (q (q (w 0xf600880150026 0x10649a8a3b1c59 0x1463e588ed0f99 0x7e414801f1099) (w 0x9ec0a98ce1034d 0x2c340d182b3056e 0x3e64028801f044e 0x66c00e87d7007a)) (q (w 0x3c00a801304ba 0xc7e780310036 0xc00a8bb10f82 0xc5d887c0801f) (w 0x54009800f006a 0x324a007c7cf0022 0x1862008c02b1596 0xc00840158d36)))) (q (q (q (w 0x3a008c00f0f3e 0x159c007401b8516 0x1ec464f87b2803f 0x4400a402b8f4a) (w 0xc6c30280310c6a 0x8ec00785670036 0x3c21588450f8e 0x1f0c01f87cc8023)) (q (w 0x212c09a8d4a802b 0x352a018c82710aa 0x1ffc4028809077a 0x107c07a8031002a) (w 0xc2ae860508b6 0x5400187e6802b 0x3c2b681b1003e 0x2f3a008c0110f8e))) (q (q (w 0x107c7e787c10a72 0x56007800308b6 0x52018ca470f81 0x3a008c7c70022) (w 0x15b400740158362 0xf60ff87a8806b 0x5f43e680d51315 0xf47e78eb1111a)) (q (w 0x4400a801f006a 0x3c2ae87cb0006 0x542398eb0802b 0x1f0a00ac00f0022) (w 0x39c00a4035806a 0x39c00d87bf0022 0x1e7a008c7bf0022 0x56008800f005a))))) (q (q (q (q (w 0x89c001893319ad 0xd400a805f0f9a 0x4e008801f0026 0x4c3e089b512c9) (w 0x3e0018011001e 0x167c43f89df1b25 0x1f843e8401187ca 0x75a009c00302ce)) (q (w 0x18d449a8b291332 0x2d7c5638640802b 0x20f40df885f06a2 0x9f40f482b3002a) (w 0x3c46189a11536 0x59c00980030c6a 0x1f3a00dc0030ad6 0x15ac00d800f0012))) (q (q (w 0xa441a40098f3e 0x3ffa00dc83d1042 0x18743ee8a531b2a 0x6c25780fd16be) (w 0x7e00785c30fa2 0x278c4ba82bf0dd5 0x6c257801f02ba 0x6e00787d10b86)) (q (w 0x6a00fc00b0f95 0x3c2b480070ab6 0xb600187e08037 0x93c49e89730f39) (w 0x11c00188c31ff2 0x5f45eb81a9044a 0x54c2ad87cb000e 0x1efc007801b005a)))) (q (q (q (w 0x6e3cf80090f9e 0x3f4233855f003d 0x7e3e380090f3e 0x20dc0eb81eb1051) (w 0x543a982b70066 0x3c3e882f30c3a 0x30b4437818a802b 0x5441e885f0096)) (q (w 0x5600780070fa2 0x29e2019c00f0f89 0x183c1a08d6902e6 0x1f2c58782c70a66) (w 0x89c72c8f170542 0x1f341f280870022 0xc1798b030f86 0x1a425286ea8023))) (q (q (w 0xd61f28f170542 0x5401986350021 0x46004801b003e 0xd672c80350651) (w 0xd2008c01101f9 0x20c442182f3044e 0x18d400881a50372 0x1a74004801f002a)) (q (w 0xc6c00d800f000e 0x1143e787bf0a02 0x140c6c940098f3e 0x152a008c59f1146) (w 0x562cf817d1ade 0x6e3da80211035 0x1f444a7855b1a65 0x11040078c3f194e)))))) (q (q (q (q (q (w 0x3c003856b1efa 0x329c61f401f8012 0x3df4220800f0026 0xb1a009c00f000e) (w 0x330477983e50542 0x38340ba855f0372 0x3dac75f82271a66 0x3c65382f30fa2)) (q (w 0xd600184e50882 0x3df201ec0171001 0x7c009803d006a 0x4e00780070012) (w 0x1e943dc8ca70009 0x2400780070026 0x138402688b0800b 0x104c4328dfb188e))) (q (q (w 0x1f3a009c66f095e 0x844f54005800a 0x1e7c001800f0882 0x1400d80050012) (w 0x244440640058006 0x2600380e71002 0x28d4601817d1bb9 0x1de409a89371742)) (q (w 0x2d8c0e780fd0037 0x15ac2e1813501c6 0x1efc002800f0012 0x13c2cf822e803f) (w 0x1aa437f80f9030e 0x35a45de8bbb0dca 0x12b41638ef31806 0xd600181c9095e)))) (q (q (q (w 0xd401ec9b30a21 0xc9c06f8b2301c6 0x3f409a82f3126e 0x89c00d40358066) (w 0x16aa00dc135126e 0x4ec09b81cd18de 0x217c4b782271c2e 0x73c3bc8dc30036)) (q (w 0x1c01a80e316c6 0x7c3df8135001e 0x2600780050012 0x143428884e30091) (w 0x220c5b388d68037 0x2401984a516e2 0x2c444d5401f8006 0x7044ba88ab1606))) (q (q (w 0x170c3e8861d184e 0xd6001801f0066 0x112a01fc0090f81 0x1e1c26f840519be) (w 0xbac32d8a950cc6 0x180c09781330672 0x18ac30d85f50bd6 0xf4001868b07a2)) (q (w 0xfc11b8569090a 0x140400f80350b16 0x3c002803301ea 0x59c54c8306803f) (w 0x3c09540358006 0x7e3df801f007b 0x10cc3548b4d0ac1 0x38c39b88170b8e))))) (q (q (q (q (w 0x37c5818cb715ca 0x25d42bf857d1156 0x58c40e8819126a 0x3c0038501103e) (w 0xd43e8403f8006 0xcc01f800305ae 0xd60028009003e 0x38c35485c706e5)) (q (w 0x22ac5de80df15ca 0x25d40e0857d03b6 0x1f443e6861d126a 0xcc01a8b710006) (w 0x1c3e98005003e 0x32d407c4035801e 0x12140238071055a 0x6342b085710366))) (q (q (w 0x59c00780f50a02 0x70c11989670006 0x98412f89d9007f 0x9d46a185f70bfa) (w 0x129444187c104fa 0x11e001816701f6 0x10cc19f85ff007d 0x2a642fe826104be)) (q (w 0x180c13e82751a86 0x59c07d80470f82 0x3f0439b403f8006 0x2d8c01c87d4808f) (w 0x1f0c09280268073 0x1f2c01c85090abe 0x129c31a84ad0022 0x544f740118f9a)))) (q (q (q (w 0x443e684eb002b 0x7c0198035007e 0x52013c0050012 0xcc01a803f0022) (w 0x560028009003e 0x1b6c2ce8de91af5 0xd84299860f1b26 0x1f2c09284e3177a)) (q (w 0xf9450b898d0076 0x198c013801500be 0xfc00887cd0c6a 0xcc004801f006a) (w 0x1f4c0018005001e 0x1f3c3df800f000e 0x263e68567000b 0x6c2008c56d0009))) (q (q (w 0x1400482f31262 0xf941a4809a802b 0x7e2b687a90f72 0x5400f83f50fa5) (w 0x143e8866f0f8e 0x1f2a00ac0090066 0x4e3e387c30026 0x540088e570f85)) (q (w 0x2a200ac0330012 0x7e001850119a2 0x4a013c1b10009 0x15740138227003e) (w 0x4400a8009000a 0x140400a80430066 0x4c14580048027 0xc0a28a328027))))))) (q (q (q (q (q (q (w 0x4e00987be802b 0x89c09a814b1261 0x4400480270f86 0x11a008c7bf0026) (w 0x236a00fc4ad094e 0x129c2568d05171e 0xd9c1108c39006b 0xf944c787f903ee)) (q (w 0x7a01cc59f101e 0x129416b86870d72 0x88401a401f8006 0x20b41f287f903ee) (w 0xcf200fc59f003e 0x1f0c0fb8211051e 0xb5c00f8cfb165e 0xc019856d0072))) (q (q (w 0x17342718e6a803f 0x167c1f28a9706fe 0x7c30e86590f86 0x15743e5856d0b3e) (w 0x17dc29b8274803f 0x226c3e88c6b0c9e 0xc16b84a5095e 0x5467d878c806b)) (q (w 0xd406d882f0cfa 0x7c2b680330f82 0x142ae80270f96 0x1efc00880130012) (w 0x26001825c800b 0x2592008c00302bd 0xc55a40138006 0x7e00182c6802b)))) (q (q (q (w 0x357a013c0031a15 0xc37740358006 0xee00189068073 0x22aa01fc0030609) (w 0xc4da40438006 0x1260018632808f 0x2492025c0030335 0xc2e0404d8006)) (q (w 0x14600188c2809f 0x59a029c00305ad 0xc01040558006 0x16600180c48043) (w 0x2b7200ec0030039 0xc7bf405b8006 0x18600180c080bb 0x219a033c00308e9))) (q (q (w 0xb43d940038006 0xb63e880550ad6 0x209202ac4670015 0x118c00540698052) (w 0x19bc3e3805500d2 0x1f0401680050066 0xa43d440558042 0x8c3d3800b08be)) (q (w 0x3c02a87af097a 0xcc33787d1000a 0x3f44304023805a 0x19bc3e385670b1e) (w 0xa601180330fa2 0x1ecc42f8c0710b5 0x8c014884d0406 0x8e01980050cde))))) (q (q (q (q (w 0x92014c0050f91 0x1f3c02284630016 0x1d4c374400b8d1e 0xbcc3ee85a5127a) (w 0x5c7c28ce30c3a 0x2a140be8615000e 0xa4005800f0042 0x1e01980230ad6)) (q (w 0x1d4c2f382571d55 0x5f4179893d14a6 0x8440d5400b8c3a 0x14c641833912a6) (w 0x1e7a00bc6950292 0x2822003c7cd000e 0xd1c57282b7057e 0x1e00380628047))) (q (q (w 0x275c4538def17b9 0xb66e8805108c6 0x10ba003c0070f99 0x10c02040559e82) (w 0x95c7bc404185ee 0x1f42031c2890bce 0x2c3e54027804e 0x9c00787c50ab6)) (q (w 0x1f3c01280290ad6 0x35dc6e7400b8ace 0x1c00589f0804b 0x9e01b87d08017) (w 0x1a600580378052 0x6600780191041 0x8c40e3804100c5 0x5f402f8c871bf6)))) (q (q (q (w 0xa242f380248083 0x960be861d10d6 0x203c01282eb002d 0x140be80190082) (w 0x15a4220800b0052 0x1a4003856b01ea 0x30e42598dce8033 0x71c031402582f6)) (q (w 0x940d581a91646 0x5a012c05f10d6 0x9417580f5050e 0xcc2e4855b104e) (w 0x15ac2b480690032 0x1c014800b0882 0x1f3c22080fd000a 0x3c7c340078ace))) (q (q (w 0x1f3400380910017 0x73400f40078f7e 0x5e0d581ad02ea 0x319c2f18055113d) (w 0x5f42cf88a30a96 0x1734760842c8033 0x1ab41f083410ed2 0x177c311818111b6)) (q (w 0xbcc111887f11a6 0x604063859f1806 0x38c446982230f8a 0x1c2cf800f05e6) (w 0x962208037003f 0x13c3a48c5b0969 0x39a42bf86ad0086 0x39e45378c03000a)))))) (q (q (q (q (q (w 0x32dc17c859f0c3a 0x1943e14041800e 0x167c6018e690afe 0x940208cb705f2) (w 0x15c40038441003e 0x1f2a00fc5610f96 0x9600f80071b5e 0xb2013c029004e)) (q (w 0x396415984631dfa 0x9c7d6814d0f0e 0x7c00382f30052 0x1f3c01387d50f3e) (w 0x30e2016c0270aba 0x5c0bd8b6f1cea 0x1f143ea805f1456 0xbcc002800f1cb2))) (q (q (w 0x9c0168007044e 0x2dfa00bc037003e 0x1bd2013c6d3027a 0x17a2016c221042e) (w 0x2bcc39b8623050a 0x158c0ab83e10d52 0x28ac0bd81750dea 0xde013802d1c4a)) (q (w 0x117c48c8b910749 0xc6c34c87d5104e 0x10626f80070b86 0x402b8b4d071d) (w 0x17a412c804109a2 0x3c5c2ba84870922 0x4bc04a87310e76 0x39b419482b71f4e)))) (q (q (q (w 0x21ac2d184df1cb2 0x170c30a8ae50d32 0x18d401484410ca2 0x327c11382f30636) (w 0x1c00b861d003e 0x47b980248003 0x1f1400c87ca8003 0x7c2208005001e)) (q (w 0x1d1401b4019800e 0x1f5400c4025804e 0x17142e38de6804f 0x21ac793859d1cb6) (w 0xde30e8fdb15ca 0xb42f482810355 0x122c36686d30e7a 0x1874050804f027a))) (q (q (w 0xdc17b8c0f05ee 0x17c5bf80a11fb6 0x204401087ab0d6a 0x18742208005001e) (w 0x7c00b86150002 0x6430785330a7e 0x1e7a010c027000e 0x37c012402d808a)) (q (w 0xb402f803705ee 0x183c01380210d6a 0x185400c853f0a66 0x5c00f8441000a) (w 0xc43e78001000e 0x2c000c0290002 0x5e0d8800b8f9e 0x663e1856d0015))))) (q (q (q (q (w 0x19bc0598daf04ed 0x2c3e3855d0fa2 0x1c0148001002e 0x144082401f801e) (w 0x140158479121e 0x1874014855d0b86 0x7e00f80070016 0x1f1c00f8e3510d1)) (q (w 0x400c80170016 0x43e380e7000e 0x2e3e7803d0003 0x2f62000c0010fa5) (w 0x13d455d844d0bea 0xa423080010cf6 0x157400385c30c0a 0xe7c75840078016))) (q (q (w 0x1f243e380010c02 0x1efc003800b000a 0xacc00480a48003 0x16000801d00b6) (w 0x184c003c0670f81 0x12005c00100b6 0xcc6f280010c26 0xbac00940058f9e)) (q (w 0x160d88004802f 0x14c671400b8016 0x14000805b001e 0x181c003400b8016) (w 0x402d80050016 0x1e7c01d8000800b 0x1e00080590fa2 0x2e257801b12e9)))) (q (q (q (w 0x2c3d780510091 0xcc3eb86130636 0x2e0028001003a 0x89c0d182eb0005) (w 0x1400086130016 0x105c25981bc8017 0x3e35787ef16fe 0x4025884b1ac6)) (q (w 0x2eec5e14019800a 0x2d8c00880191a36 0x1bd436d87230016 0x1f5c5be8f830de2) (w 0x140008033003a 0xd46778d188017 0x6600086130012 0xc03082eb170a))) (q (q (w 0xc6c3cf80010c26 0x3c00240038016 0x3fc418e80228017 0x1c8c37a800b1ac6) (w 0x2d8c37886db0022 0x2df43eb861d005e 0x7401980031f06 0x2a007c0050002)) (q (w 0x4400782271fe2 0x1bc437a86db0e46 0x1f5c5be8f8316c6 0x4019801d0006) (w 0x1f3c003803d000a 0x6ba003cf510007 0x2400a80190a36 0x2e00086130096)))))))) (q (q (q (w 0x401f827f0071 0x1a6c26f81d30006 0x4a42348bfb1b32 0x54175819d0f3e) (w 0xc6c3098013009a 0x12c00280070b86 0x1f22007c0010006 0x15b4002800f0222)) (q (w 0x2e5c515400f8006 0x1e7c3e1832905d6 0x3c23088dd0016 0x15b40068007044e) (w 0x1400486130006 0xe3e38001003a 0xc003c4770065 0x263e685670007))) (q (w 0xc11380170651 0x14000801d0012 0x1f1c02e80038f82 0x4a002c0070002) (w 0x40028003008e 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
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
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h11 h14 h15 h28 h39 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3940 u14 14) u15 15) u79 79)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613440 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4054,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1158 85),Z2051,(R u121 Z3026 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1352,Z2273,Z3299⟩,⟨(R (R Z612 u75 75) u92 92),(R Z1577 u15 15),Z2435,Z3551⟩,⟨Z954,(R Z1814 u97 97),Z2769,Z3868⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4103,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1195,(R u121 Z2096 121),(R u57 Z3112 57)⟩,⟨(R Z376 u136 136),(R u21 Z1462 21),(R u101 Z2322 101),Z3317⟩,⟨(R u78 Z714 78),Z1614,Z2478,Z3633⟩,⟨Z990,(R u101 Z1891 101),Z2813,Z3922⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4126,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1223,Z2170,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z488,Z1518,Z2358,Z3425⟩,⟨(R u78 Z815 78),Z1723,Z2606,Z3690⟩,⟨(R u85 Z1066 85),(R u101 Z1937 101),(R Z2856 u117 117),(R (R Z3966 u15 15) u79 79)⟩⟩,⟨⟨⟨Z162,Z4166,Z162,Z162⟩,(R u121 Z1271 121),Z2255,Z3247⟩,⟨(R u11 Z516 11),(R u78 Z1543 78),Z2383,Z3498⟩,⟨Z920,Z1765,(R u116 (R u114 Z2677 114) 116),Z3767⟩,⟨(R u85 Z1109 85),Z2023,(R u57 Z2925 57),Z4025⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4061,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),Z2055,(R u121 Z3036 121)⟩,⟨(R u78 Z288 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3304⟩,⟨(R (R Z616 u75 75) u92 92),Z1583,Z2450,Z3598⟩,⟨(R Z962 u17 17),Z1825,(R (R Z2778 u50 50) u53 53),Z3902⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1201,(R u121 Z2109 121),(R u121 Z3132 121)⟩,⟨Z401,(R u85 Z1482 85),Z2332,Z3321⟩,⟨(R u78 Z721 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2485,Z3642⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1906 37),(R (R Z2830 u39 39) u53 53),Z3928⟩⟩,⟨⟨⟨Z149,Z4132,Z149,Z149⟩,Z1228,(R (R (R Z2191 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨Z495,Z1527,(R u78 Z2365 78),Z3446⟩,⟨(R u78 Z819 78),(R (R Z1733 u33 33) u50 50),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3742⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),Z2869,(R (R Z3972 u15 15) u79 79)⟩⟩,⟨⟨Z173,Z1288,Z2259,Z3259⟩,⟨(R u11 Z528 11),Z1548,(R (R Z2404 u15 15) u39 39),Z3505⟩,⟨Z926,(R (R Z1787 u33 33) u39 39),(R u116 (R u114 Z2685 114) 116),Z3810⟩,⟨Z1129,Z2030,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1182,Z2064,(R u121 Z3040 121)⟩,⟨(R Z296 u69 69),(R (R Z1391 u75 75) u92 92),(R u37 Z2287 37),Z3308⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1592,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3604⟩,⟨Z971,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2794,Z3908⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4114,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1206,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨Z405,(R u85 Z1493 85),Z2343,Z3326⟩,⟨Z794,Z1647,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3651⟩,⟨Z1027,(R u37 Z1911 37),Z2840,Z3933⟩⟩,⟨⟨⟨Z154,Z4139,Z154,Z154⟩,(R u57 Z1239 57),(R Z2220 u75 75),Z3211⟩,⟨Z499,Z1533,Z2369,Z3472⟩,⟨Z823,(R u114 Z1750 114),(R u116 Z2626 116),Z3747⟩,⟨(R u21 Z1084 21),(R u101 Z1995 101),(R (R Z2882 u52 52) u184 184),(R (R Z3979 u15 15) u79 79)⟩⟩,⟨⟨Z179,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2264,Z3263⟩,⟨(R (R u11 Z537 11) u15 15),Z1558,Z2411,Z3521⟩,⟨(R Z930 u81 81),Z1797,(R u116 (R u114 Z2689 114) 116),Z3817⟩,⟨(R u21 Z1140 21),(R Z2035 u39 39),(R u121 Z2938 121),Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4075,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1190,(R u57 Z2076 57),(R (R Z3101 u92 92) u122 122)⟩,⟨Z353,(R u21 Z1449 21),(R u101 Z2313 101),Z3312⟩,⟨(R u78 Z700 78),(R Z1605 u79 79),Z2469,Z3611⟩,⟨Z982,Z1866,(R u114 Z2798 114),Z3915⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4121,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1218,(R Z2166 u122 122),Z3178⟩,⟨(R u65 Z440 65),Z1507,(R Z2353 u14 14),Z3353⟩,⟨(R (R Z798 u14 14) u15 15),Z1656,(R u116 (R u114 Z2583 114) 116),Z3666⟩,⟨(R u21 Z1050 21),(R u101 Z1933 101),Z2850,Z3939⟩⟩,⟨⟨⟨Z158,Z4153,Z158,Z158⟩,(R u57 Z1251 57),Z2251,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z503 78),Z1539,(R u78 Z2373 78),Z3489⟩,⟨Z897,(R u114 Z1755 114),Z2646,Z3754⟩,⟨(R u85 Z1104 85),(R u101 Z2000 101),(R u116 Z2896 116),Z4019⟩⟩,⟨⟨Z185,(R (R Z1338 u92 92) u122 122),Z2268,Z3294⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1571,Z2420,Z3545⟩,⟨Z943,Z1809,(R u116 Z2698 116),Z3824⟩,⟨(R u21 Z1144 21),Z2046,(R u121 Z2942 121),Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4055,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1159 85),Z2052,(R u121 Z3027 121)⟩,⟨(R u78 Z284 78),(R u11 Z1353 11),Z2274,Z3300⟩,⟨(R Z613 u75 75),(R Z1578 u15 15),Z2437,Z3553⟩,⟨Z956,Z1818,(R (R Z2774 u50 50) u53 53),Z3871⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4104,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,(R u121 Z2100 121),(R u57 Z3117 57)⟩,⟨(R Z378 u136 136),(R Z1470 u157 157),Z2325,Z3318⟩,⟨(R u78 Z718 78),Z1620,Z2482,Z3635⟩,⟨Z992,(R u101 Z1895 101),Z2815,Z3923⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4129,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R u11 Z2183 11),Z3188⟩,⟨Z489,(R Z1521 u14 14),(R u78 Z2359 78),Z3427⟩,⟨(R u78 Z816 78),Z1725,Z2607,Z3694⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1938 101),Z2859,(R (R Z3969 u15 15) u79 79)⟩⟩,⟨⟨⟨Z163,Z4167,Z163,Z163⟩,(R u121 Z1274 121),Z2256,Z3252⟩,⟨(R u11 Z520 11),Z1544,Z2385,Z3500⟩,⟨(R u114 Z922 114),Z1773,(R u116 Z2679 116),Z3769⟩,⟨(R u85 Z1111 85),Z2025,(R u57 Z2926 57),Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4063,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),Z2057,(R u121 Z3037 121)⟩,⟨Z289,(R (R Z1388 u75 75) u92 92),(R u37 Z2281 37),Z3305⟩,⟨(R Z617 u92 92),Z1584,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3601⟩,⟨Z967,Z1831,(R u114 Z2790 114),Z3903⟩⟩,⟨⟨⟨Z87,Z4111,Z87,Z87⟩,Z1202,Z2117,(R u121 Z3137 121)⟩,⟨Z402,(R u85 Z1487 85),Z2335,Z3322⟩,⟨(R u78 Z722 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2486,Z3644⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R (R Z2832 u39 39) u53 53),Z3929⟩⟩,⟨⟨⟨Z150,Z4134,Z150,Z150⟩,Z1230,Z2217,(R Z3207 u122 122)⟩,⟨(R u78 Z496 78),(R u78 Z1529 78),Z2366,Z3469⟩,⟨Z820,(R (R Z1735 u33 33) u50 50),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3743⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),Z2875,(R (R Z3974 u15 15) u79 79)⟩⟩,⟨⟨Z175,Z1293,Z2260,Z3260⟩,⟨(R u11 Z532 11),Z1553,(R (R Z2406 u15 15) u39 39),Z3506⟩,⟨(R u114 Z927 114),(R (R Z1788 u33 33) u39 39),(R u116 (R u114 Z2686 114) 116),Z3811⟩,⟨(R u21 Z1130 21),Z2031,(R u121 Z2935 121),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1187,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨Z332,(R (R Z1392 u75 75) u92 92),(R Z2299 u173 173),Z3309⟩,⟨(R u78 Z651 78),Z1597,Z2465,Z3606⟩,⟨Z979,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2795,Z3909⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4115,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1213,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),(R Z3155 u117 117)⟩,⟨Z406,Z1500,Z2346,Z3327⟩,⟨Z795,(R Z1653 u92 92),(R u121 (R u114 Z2516 114) 121),Z3661⟩,⟨(R Z1036 u92 92),(R u37 Z1913 37),Z2841,Z3936⟩⟩,⟨⟨⟨Z155,Z4140,Z155,Z155⟩,(R u57 Z1242 57),(R Z2221 u75 75),Z3225⟩,⟨Z500,(R u78 Z1536 78),(R u78 Z2370 78),Z3473⟩,⟨Z883,Z1751,(R u116 Z2627 116),Z3749⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R (R (R Z2884 u52 52) u64 64) u184 184),(R (R Z3980 u15 15) u79 79)⟩⟩,⟨⟨Z181,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),Z2265,Z3291⟩,⟨(R (R u11 Z538 11) u15 15),Z1560,Z2413,Z3522⟩,⟨Z936,Z1799,(R u116 Z2690 116),Z3820⟩,⟨(R u21 Z1141 21),(R Z2036 u39 39),(R u121 Z2939 121),Z4041⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),Z4076,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z1191,(R u57 Z2080 57),Z3105⟩,⟨Z370,(R u21 Z1452 21),(R u101 Z2316 101),Z3314⟩,⟨(R u78 Z708 78),Z1606,Z2471,Z3612⟩,⟨(R Z983 u81 81),(R u37 Z1875 37),Z2799,Z3916⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4122,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1219,(R Z2167 u122 122),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z449 65),Z1511,(R Z2354 u14 14),Z3372⟩,⟨(R (R Z799 u14 14) u15 15),(R Z1657 u92 92),(R u114 Z2586 114),Z3668⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1934 101),Z2851,(R (R Z3963 u15 15) u79 79)⟩⟩,⟨⟨⟨Z159,Z4162,Z159,Z159⟩,(R Z1256 u17 17),Z2252,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z504 78),(R u78 Z1540 78),(R u78 Z2374 78),Z3491⟩,⟨Z900,(R u114 Z1757 114),(R u116 (R u114 Z2674 114) 116),Z3755⟩,⟨(R u85 Z1106 85),Z2009,Z2909,Z4022⟩⟩,⟨⟨Z187,(R Z1339 u122 122),Z2269,Z3296⟩,⟨Z604,(R Z1574 u15 15),Z2425,Z3547⟩,⟨Z944,Z1810,Z2753,Z3825⟩,⟨(R Z1154 u151 151),Z2047,(R u121 Z2943 121),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4056,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),Z2053,(R u121 Z3028 121)⟩,⟨Z285,(R u11 Z1355 11),Z2275,Z3302⟩,⟨(R (R Z614 u75 75) u92 92),(R Z1579 u15 15),Z2439,Z3557⟩,⟨(R Z957 u17 17),Z1819,(R (R Z2775 u50 50) u53 53),Z3895⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4105,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1199,(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨Z395,(R u85 Z1475 85),Z2329,Z3319⟩,⟨(R u78 Z719 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2483,Z3639⟩,⟨Z1001,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2824,Z3924⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4130,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1225,(R u11 Z2185 11),Z3204⟩,⟨(R u78 Z491 78),(R Z1524 u14 14),Z2361,Z3428⟩,⟨(R u78 Z817 78),Z1727,Z2610,Z3697⟩,⟨Z1076,(R u101 Z1939 101),Z2862,(R (R Z3970 u15 15) u79 79)⟩⟩,⟨⟨Z164,(R u121 Z1277 121),Z2257,Z3257⟩,⟨(R u11 Z521 11),(R u78 Z1545 78),Z2388,Z3501⟩,⟨Z923,Z1774,(R u116 Z2683 116),Z3773⟩,⟨(R u85 Z1112 85),Z2028,(R u57 Z2927 57),Z4030⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),Z2058,(R u121 Z3038 121)⟩,⟨(R u78 Z291 78),(R Z1389 u92 92),(R u37 Z2284 37),Z3306⟩,⟨Z618,Z1586,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3602⟩,⟨Z968,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u114 Z2792 114),Z3906⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,Z1203,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3138 121)⟩,⟨Z403,(R u85 Z1488 85),Z2340,Z3323⟩,⟨(R u78 Z723 78),Z1634,Z2487,Z3645⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1908 37),Z2837,Z3930⟩⟩,⟨⟨⟨Z151,Z4137,Z151,Z151⟩,Z1231,(R Z2218 u75 75),(R Z3209 u122 122)⟩,⟨(R u78 Z497 78),Z1530,Z2367,Z3470⟩,⟨Z821,(R (R Z1737 u33 33) u50 50),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3745⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),(R (R (R Z2880 u52 52) u64 64) u184 184),(R (R Z3977 u15 15) u79 79)⟩⟩,⟨⟨Z176,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2261,Z3261⟩,⟨(R (R u11 Z533 11) u15 15),Z1554,(R (R Z2408 u15 15) u39 39),Z3517⟩,⟨(R u114 Z928 114),(R (R Z1791 u33 33) u39 39),(R u116 (R u114 Z2687 114) 116),Z3813⟩,⟨(R u21 Z1131 21),(R Z2033 u39 39),(R u121 Z2936 121),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4070,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1188,(R u57 Z2070 57),Z3052⟩,⟨Z333,(R Z1393 u75 75),(R u101 Z2304 101),Z3310⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1600 u79 79),Z2467,Z3608⟩,⟨Z980,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u114 Z2796 114),Z3911⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4117,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,Z1216,Z2150,Z3158⟩,⟨(R u11 (R u1 Z420 1) 11),Z1501,(R Z2351 u14 14),Z3328⟩,⟨Z796,(R Z1654 u92 92),(R u116 (R u114 Z2579 114) 116),Z3663⟩,⟨(R u21 Z1044 21),(R Z1931 u166 166),Z2842,Z3937⟩⟩,⟨⟨⟨Z156,Z4150,Z156,Z156⟩,(R u57 Z1245 57),(R Z2222 u75 75),Z3231⟩,⟨Z501,Z1537,(R u78 Z2371 78),Z3475⟩,⟨Z894,(R u114 Z1752 114),(R u116 Z2630 116),Z3752⟩,⟨(R Z1102 u150 150),(R u101 Z1997 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4017⟩⟩,⟨⟨Z182,(R (R Z1336 u92 92) u122 122),Z2266,Z3292⟩,⟨Z565,Z1562,Z2414,Z3524⟩,⟨Z941,Z1800,(R u116 Z2692 116),Z3821⟩,⟨(R u21 Z1142 21),Z2042,(R u121 Z2940 121),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4077,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1193,(R Z2086 u33 33),(R u57 Z3106 57)⟩,⟨Z371,(R u21 Z1456 21),(R u101 Z2317 101),Z3315⟩,⟨(R u78 Z709 78),Z1608,Z2473,Z3613⟩,⟨(R Z985 u81 81),(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39) u53 53),Z2806,Z3917⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4123,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1220,(R Z2168 u122 122),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R Z455 u75 75),Z1513,(R Z2355 u14 14),Z3422⟩,⟨(R (R Z801 u14 14) u15 15),(R Z1658 u92 92),(R (R u114 Z2592 114) u122 122),Z3670⟩,⟨(R u85 Z1060 85),(R u101 Z1935 101),Z2852,(R (R Z3964 u15 15) u79 79)⟩⟩,⟨⟨⟨Z160,Z4163,Z160,Z160⟩,(R u121 Z1265 121),Z2253,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z505,Z1541,(R u78 Z2375 78),Z3495⟩,⟨(R (R Z906 u17 17) u50 50),(R u114 Z1758 114),(R u116 (R u114 Z2675 114) 116),Z3756⟩,⟨(R u85 Z1107 85),Z2011,(R u57 Z2923 57),Z4023⟩⟩,⟨⟨Z190,(R (R Z1340 u92 92) u122 122),Z2270,Z3297⟩,⟨Z606,Z1575,(R Z2430 u79 79),Z3548⟩,⟨Z945,Z1811,Z2767,Z3854⟩,⟨(R u85 Z1156 85),Z2048,(R u121 Z2944 121),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4058,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u85 Z1167 85),Z2054,(R u121 Z3029 121)⟩,⟨(R u78 Z287 78),(R u11 Z1358 11),Z2276,Z3303⟩,⟨(R (R Z615 u75 75) u92 92),Z1580,Z2444,Z3560⟩,⟨(R Z959 u17 17),Z1822,(R (R Z2776 u50 50) u53 53),(R (R Z3897 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4107,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1200,(R u121 Z2106 121),(R Z3129 u53 53)⟩,⟨Z400,(R u85 Z1481 85),Z2330,Z3320⟩,⟨(R u78 Z720 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2484,Z3641⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1905,(R (R Z2829 u39 39) u53 53),Z3925⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,Z1226,(R u11 Z2188 11),(R Z3205 u122 122)⟩,⟨(R u78 Z492 78),(R Z1525 u14 14),(R u78 Z2362 78),Z3430⟩,⟨(R u78 Z818 78),Z1730,Z2613,Z3703⟩,⟨(R u21 Z1077 21),Z1957,Z2863,(R (R Z3971 u15 15) u79 79)⟩⟩,⟨⟨Z172,(R Z1282 u81 81),Z2258,Z3258⟩,⟨(R u11 Z522 11),(R u78 Z1546 78),Z2394,Z3503⟩,⟨(R u114 Z924 114),Z1775,(R u116 (R u114 Z2684 114) 116),Z3774⟩,⟨Z1128,Z2029,(R u57 Z2928 57),Z4032⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4067,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1171 85),Z2060,(R u121 Z3039 121)⟩,⟨(R u78 Z293 78),(R (R Z1390 u75 75) u92 92),(R u37 Z2285 37),Z3307⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3603⟩,⟨Z970,(R (R Z1841 u52 52) u164 164),Z2793,Z3907⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z4113,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z1205,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨Z404,(R u85 Z1490 85),Z2341,Z3325⟩,⟨Z777,Z1635,Z2488,Z3649⟩,⟨(R u116 Z1025 116),(R u37 Z1910 37),Z2838,Z3931⟩⟩,⟨⟨⟨Z152,Z4138,Z152,Z152⟩,Z1235,(R Z2219 u75 75),(R Z3210 u122 122)⟩,⟨(R u78 Z498 78),(R u78 Z1532 78),(R u78 Z2368 78),Z3471⟩,⟨Z822,Z1749,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3746⟩,⟨(R u21 Z1083 21),(R u101 Z1988 101),(R (R (R Z2881 u52 52) u64 64) u184 184),(R (R Z3978 u15 15) u79 79)⟩⟩,⟨⟨Z178,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2262,Z3262⟩,⟨(R (R u11 Z534 11) u15 15),Z1557,Z2409,Z3519⟩,⟨(R u114 Z929 114),Z1796,(R u116 (R u114 Z2688 114) 116),Z3816⟩,⟨(R u21 Z1133 21),(R Z2034 u39 39),(R u121 Z2937 121),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4072,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1189,(R u57 Z2074 57),(R u116 Z3095 116)⟩,⟨(R (R Z352 u69 69) u79 79),Z1447,(R u101 Z2311 101),Z3311⟩,⟨(R u78 Z698 78),(R Z1603 u79 79),Z2468,Z3610⟩,⟨Z981,(R u116 Z1854 116),(R u114 Z2797 114),Z3914⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4120,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1217,(R Z2164 u122 122),Z3168⟩,⟨(R u11 (R u1 Z421 1) 11),Z1504,(R Z2352 u14 14),Z3352⟩,⟨Z797,(R Z1655 u92 92),(R u116 (R u114 Z2580 114) 116),Z3665⟩,⟨(R u21 Z1046 21),(R u101 Z1932 101),Z2849,Z3938⟩⟩,⟨⟨⟨Z157,Z4152,Z157,Z157⟩,(R u57 Z1248 57),Z2250,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z502 78),(R u78 Z1538 78),Z2372,Z3488⟩,⟨Z895,Z1753,Z2639,Z3753⟩,⟨(R u85 Z1103 85),(R u101 Z1998 101),(R u116 Z2890 116),Z4018⟩⟩,⟨⟨Z184,(R (R Z1337 u92 92) u122 122),Z2267,Z3293⟩,⟨(R u11 Z570 11),Z1566,Z2416,Z3525⟩,⟨Z942,Z1808,(R u116 Z2693 116),Z3823⟩,⟨(R u21 Z1143 21),Z2045,(R u121 Z2941 121),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4078,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1194,(R u121 Z2093 121),(R u57 Z3111 57)⟩,⟨Z373,(R u21 Z1458 21),(R u101 Z2320 101),Z3316⟩,⟨(R u78 Z710 78),Z1609,Z2474,Z3632⟩,⟨Z989,(R u101 Z1889 101),Z2811,(R (R Z3919 u15 15) u79 79)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1222,(R Z2169 u122 122),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z486 78),Z1515,Z2356,Z3424⟩,⟨(R u78 Z814 78),Z1712,Z2594,Z3689⟩,⟨(R u85 Z1062 85),(R u101 Z1936 101),(R Z2855 u117 117),(R (R Z3965 u15 15) u79 79)⟩⟩,⟨⟨⟨Z161,Z4164,Z161,Z161⟩,(R u121 Z1268 121),Z2254,Z3246⟩,⟨(R u11 Z515 11),(R u78 Z1542 78),Z2382,Z3496⟩,⟨(R (R Z908 u17 17) u50 50),(R Z1760 u97 97),(R u116 (R u114 Z2676 114) 116),Z3765⟩,⟨(R u85 Z1108 85),Z2022,(R u57 Z2924 57),Z4024⟩⟩,⟨⟨Z191,Z1341,Z2271,Z3298⟩,⟨Z609,(R Z1576 u15 15),(R Z2432 u79 79),Z3550⟩,⟨Z946,(R Z1812 u97 97),Z2768,Z3866⟩,⟨(R u85 Z1157 85),Z2050,(R (R u121 Z2945 121) u122 122),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
