import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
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
private def s2596662 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 109960827043856) (lf 57349) (lf 57349)) (lf 7449485359) (lf 53331750412305) (lf 1957999)) (node (node (lf 92919001325701) (lf 117661166649416) (lf 92919001325701) (lf 92919001325701)) (lf 3355754518) (lf 122610110881991) (lf 17114800375)) (node (lf 5838675991) (lf 4228358177) (lf 68725718556749) (lf 141304359002353)) (node (lf 1315079681447600132) (lf 468418346611146760) (lf 141302345474209) (lf 3244337))) (node (node (node (lf 11074084997) (lf 126454038577176) (lf 11074084997) (lf 11074084997)) (lf 16040452239) (lf 123709085573265) (lf 140203907735759)) (node (node (lf 96216999387271) (lf 131955757547606) (lf 96216999387271) (lf 96216999387271)) (lf 4501284810151336230938) (lf 123709622509721) (lf 13946306041455445753914)) (node (lf 14563877015) (lf 13758963909) (lf 123709890863261) (lf 3195139)) (node (lf 6912532487) (lf 745551) (lf 129757540286628) (lf 3244363))) (node (node (node (lf 13355786375) (lf 139648446742556) (lf 13355786375) (lf 13355786375)) (lf 91882494582086001678942224) (lf 6107603027) (lf 4169459615997977296944)) (node (node (lf 417811) (lf 138555109113976) (lf 417811) (lf 417811)) (lf 4094074925) (lf 9150562459341049888920) (lf 141304224768221)) (node (lf 6241394717) (lf 56630687948871) (lf 69825498701911) (lf 3326229)) (node (lf 11342766245) (lf 14027432133) (lf 1071983720075411622) (lf 3293535))) (node (node (node (lf 40133852274697) (lf 123156577386536) (lf 40133852274697) (lf 40133852274697)) (lf 12550824083) (lf 121510330785989) (lf 1007667)) (node (lf 5704491033) (lf 139100905906333) (lf 14698569883) (lf 69827176546366)) (node (lf 6509830173) (lf 963883583378350214) (lf 1144037465621479630) (lf 3227941)) (node (lf 3020201997) (lf 7449862223) (lf 68727060930637) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 126453501706256) (lf 1106053) (lf 1106053)) (lf 4228243471) (lf 53331750395921) (lf 69826572574799)) (node (node (lf 110511187435657) (lf 136352864600136) (lf 110511187435657) (lf 110511187435657)) (lf 16711590041) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 118207768879251) (lf 4161241136) (lf 105181121531399715726917660) (lf 141304358904033)) (node (lf 11342749829) (lf 119311039013063) (lf 8302034753247350751392) (lf 3178821))) (node (node (node (lf 13221798021) (lf 139648178307096) (lf 13221798021) (lf 13221798021)) (lf 62125695688745) (lf 114912724066449) (lf 140203773452463)) (node (node (lf 26940249612297) (lf 126458870415456) (lf 26940249612297) (lf 26940249612297)) (lf 12819325107) (lf 123709622493385) (lf 17114816731)) (node (lf 1269787) (lf 13490495621) (lf 139103053717661) (lf 3293443)) (node (lf 127005338427527) (lf 1794255) (lf 57731273252903) (lf 3178833))) (node (node (node (lf 13355901063) (lf 1736788) (lf 13355901063) (lf 13355901063)) (lf 97318390276241) (lf 12470404365078758055954) (lf 132507192107185)) (node (lf 12013723795) (lf 8389107757) (lf 6376104027) (lf 141304224653501)) (node (lf 103914654638221) (lf 12027736546106405347334) (lf 12913153249393756520526) (lf 3293463)) (node (lf 385069) (lf 15906480325) (lf 66528037642343) (lf 3228003))) (node (node (node (lf 79791760533807327459983364) (lf 138549740404776) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 4094074917) (lf 118761551708356) (lf 67076786634802)) (node (lf 3557007365) (lf 1564735) (lf 53332555817045) (lf 141304358985951)) (node (lf 6509830161) (lf 1646665) (lf 53332690051105) (lf 3211559)) (node (lf 12685025453) (lf 14966989007) (lf 1639378441399271468) (lf 3342703)))) (node (node (node (node (lf 1089541) (lf 85772107743256) (lf 1089541) (lf 1089541)) (lf 12819243183) (lf 62128917192721) (lf 69826438094895)) (node (node (lf 1155085) (lf 123159530176596) (lf 1155085) (lf 1155085)) (lf 16644472984) (lf 9076798002144061472918) (lf 140754200477912)) (node (lf 1253401) (lf 1613893) (lf 123709890977949) (lf 141303956250849)) (node (lf 1368103) (lf 972891882211819716) (lf 9445746396616225063072) (lf 3162439))) (node (node (node (lf 2617319431) (lf 109961632350236) (lf 2617319431) (lf 2617319431)) (lf 26941055115281) (lf 123709085524113) (lf 1144046262788145326)) (node (node (lf 6493974569610265067656) (lf 139653010145376) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 16845856923) (lf 119311307448473) (lf 2072701)) (node (lf 102814874558611) (lf 14295801989) (lf 9298167940976811344028) (lf 3178761)) (node (lf 26940786663461) (lf 6241787981) (lf 495453140528414790) (lf 3178845))) (node (node (node (lf 13745036271623) (lf 1966192) (lf 13745036271623) (lf 13745036271623)) (lf 1080961229026328744) (lf 14698602707) (lf 1153054011731837136)) (node (lf 1946361875) (lf 68723570745373) (lf 4501428942933745877018) (lf 1153060609606910140)) (node (lf 990895282853224602) (lf 113812943986823) (lf 140202833862875) (lf 3293467)) (node (lf 1532077) (lf 8707854109071898083468) (lf 66527500754985) (lf 3228009))) (node (node (node (lf 92918464454791) (lf 117659824472116) (lf 92918464454791) (lf 92918464454791)) (lf 12685058213) (lf 52232641470535) (lf 2023603)) (node (lf 10182836931263069306884) (lf 1040447) (lf 51133398294557) (lf 140204578824383)) (node (lf 123705863938193) (lf 57729796874311) (lf 436900847076114464) (lf 3162411)) (node (lf 11611185293) (lf 13893165199) (lf 139104396091597) (lf 3219847)))) (node (node (node (node (lf 303109) (lf 109961363914776) (lf 303109) (lf 303109)) (lf 11745419407) (lf 123709085573321) (lf 13503584176538181550126)) (node (node (lf 112710479093893) (lf 138552693194836) (lf 112710479093893) (lf 112710479093893)) (lf 4094124083) (lf 136903762043093) (lf 8389615675)) (node (lf 2214797321) (lf 46734412128261) (lf 123709890928845) (lf 1157564758855909600)) (node (lf 2751782919) (lf 972891882211819656) (lf 15906414757) (lf 3293511))) (node (node (node (lf 4765048839) (lf 126454307012636) (lf 4765048839) (lf 4765048839)) (lf 3288670225) (lf 8855378520966094717072) (lf 62129722695729)) (node (node (lf 7674638256168252850312) (lf 139653412798566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094124061) (lf 136904298930329) (lf 68727664902204)) (node (lf 119859250946194) (lf 56630151028807) (lf 1826911) (lf 3178773)) (node (lf 468396903785332744) (lf 5167947789) (lf 127008828350631) (lf 3342685))) (node (node (node (lf 13745036271621) (lf 98967321215016) (lf 13745036271621) (lf 13745036271621)) (lf 483379) (lf 1744981) (lf 1153054011731607728)) (node (lf 5704491027) (lf 139100906021021) (lf 14832853147) (lf 2089087)) (node (lf 2214830105) (lf 127008023109831) (lf 140202699612375) (lf 3277089)) (node (lf 3288703013) (lf 7449747535) (lf 62129453998121) (lf 3244397))) (node (node (node (lf 110512261111943) (lf 136351522422836) (lf 110512261111943) (lf 110512261111943)) (lf 3422871575) (lf 51682885648406) (lf 1859795)) (node (lf 1677910035) (lf 12819316910) (lf 53332555767837) (lf 9445881521099197104318)) (node (lf 29140078370853) (lf 468418346611163204) (lf 141302345490649) (lf 3309867)) (node (lf 8707709976289488437388) (lf 1712209) (lf 16980484269) (lf 85771570872336))))) (node (node (node (node (node (lf 155653) (lf 116557896908816) (lf 155653) (lf 155653)) (lf 4228243495) (lf 53331750395977) (lf 69826572574823)) (node (node (lf 110511187370117) (lf 123158724870216) (lf 110511187370117) (lf 110511187370117)) (lf 4161060886) (lf 119311441649815) (lf 16712130791)) (node (lf 5838659603) (lf 4228259873) (lf 51132995575837) (lf 141304359002337)) (node (lf 99517413531813) (lf 114912455614661) (lf 141302345441489) (lf 3309873))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 1450033) (lf 132505178595473) (lf 140203907735727)) (node (node (lf 113809185431687) (lf 136353804124246) (lf 113809185431687) (lf 113809185431687)) (lf 12819341499) (lf 136903762043081) (lf 17114833147)) (node (lf 14563942553) (lf 112713432342661) (lf 139103322218653) (lf 3227907)) (node (lf 10847144907794660253702) (lf 181425459019852) (lf 15839297700) (lf 3260747))) (node (node (node (lf 11208351879) (lf 1376296) (lf 11208351879) (lf 11208351879)) (lf 97318524493969) (lf 5704933395) (lf 508967238012370992)) (node (node (lf 679955) (lf 139654620758136) (lf 679955) (lf 679955)) (lf 4094074909) (lf 9150593986187843141784) (lf 139105067180253)) (node (lf 6241624093) (lf 47834057990151) (lf 69825498701903) (lf 3211543)) (node (lf 11879653543) (lf 14832771277) (lf 1108012517094375590) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 126455112319016) (lf 40134926016521) (lf 40134926016521)) (lf 102266662445202) (lf 121510599237829) (lf 811091)) (node (lf 3556974597) (lf 851282596235411612) (lf 16846119067) (lf 69827176415294)) (node (lf 2214797329) (lf 1035941177416278150) (lf 1144037465621446862) (lf 3260709)) (node (lf 7315234853) (lf 7449731087) (lf 68727060930605) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 131951059927056) (lf 1204357) (lf 1204357)) (lf 7449600047) (lf 62128917192777) (lf 69826572574767)) (node (node (lf 110512261177481) (lf 138551887888456) (lf 110512261177481) (lf 110512261177481)) (lf 16711491737) (lf 8191327264458147414166) (lf 16577781975)) (node (lf 118207768879239) (lf 4161241120) (lf 105181121517887267174711324) (lf 141304224751857)) (node (lf 12148121765) (lf 114912455614601) (lf 9445746397716005191840) (lf 3227973))) (node (node (node (lf 882795696314450053) (lf 1277980) (lf 882795696314450053) (lf 882795696314450053)) (lf 3288719377) (lf 132506252353741) (lf 131407143362735)) (node (node (lf 44532435656713) (lf 131956428636256) (lf 44532435656713) (lf 44532435656713)) (lf 12819325083) (lf 136904298930389) (lf 17114816699)) (node (lf 1270046982634954770) (lf 14295867589) (lf 139103053652125) (lf 3318163)) (node (lf 95668787273862) (lf 14631420108) (lf 61029808365639) (lf 3211601))) (node (node (node (lf 13356032135) (lf 1753174) (lf 13356032135) (lf 13356032135)) (lf 132503030833321) (lf 14430150867) (lf 141303419363537)) (node (lf 12013756563) (lf 8389107741) (lf 8255152219) (lf 141304224522429)) (node (lf 121506840682637) (lf 12027736550504854511622) (lf 12913288357932669026382) (lf 3326231)) (node (lf 483373) (lf 13758931085) (lf 62129454243913) (lf 3309923))) (node (node (node (lf 79791760605864921497911300) (lf 139649252048936) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 32988906012708) (lf 120960574963908) (lf 2056439)) (node (lf 5704491013) (lf 516155) (lf 68725987057755) (lf 141304358953199)) (node (lf 10625756950164750401552) (lf 44535120453701) (lf 53332689952801) (lf 3227943)) (node (lf 11879686285) (lf 16040730831) (lf 16980517101) (lf 3252619)))) (node (node (node (node (lf 73733) (lf 1245208) (lf 73733) (lf 73733)) (lf 11879702671) (lf 101553310987325458780586000) (lf 13503584177088541540430)) (node (node (lf 86321394720901) (lf 126458065109076) (lf 86321394720901) (lf 86321394720901)) (lf 16644374680) (lf 9076798001593970114710) (lf 2056315)) (node (lf 2214797335) (lf 46734412161093) (lf 139103053766869) (lf 1157564759124410608)) (node (lf 3154452519) (lf 7969930299079227113608) (lf 1859683) (lf 3211591))) (node (node (node (lf 4764803079) (lf 116558702215196) (lf 4764803079) (lf 4764803079)) (lf 62125695672361) (lf 132505178546321) (lf 1974385)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 9224227824150620029082) (lf 136903762026649) (lf 68727731888189)) (node (lf 120407060603027) (lf 954875284611965060) (lf 9298167940976811278492) (lf 3211529)) (node (lf 22542605918217) (lf 7315529805) (lf 495453140528414758) (lf 3244381))) (node (node (node (lf 22541666164743) (lf 2031736) (lf 22541666164743) (lf 22541666164743)) (lf 1466419) (lf 14430134419) (lf 1153054011731837104)) (node (lf 3556974611) (lf 95509714816837451367415836) (lf 14967087323) (lf 1153060609606779068)) (node (lf 990895282651873420) (lf 127008023060679) (lf 123710025162959) (lf 3178785)) (node (lf 1532079) (lf 1695823) (lf 57731273269289) (lf 3342697))) (node (node (node (lf 110510650499207) (lf 123157382692916) (lf 110510650499207) (lf 110510650499207)) (lf 103366241173668) (lf 47834326425623) (lf 2056419)) (node (lf 10182981046451145162756) (lf 8523341871) (lf 68725718605853) (lf 9445881521099734106334)) (node (lf 123705863905425) (lf 44535120453641) (lf 53332622934048) (lf 3195179)) (node (lf 15906218149) (lf 16040845519) (lf 139104396091565) (lf 3309947)))) (node (node (node (node (lf 565253) (lf 116558433779736) (lf 565253) (lf 565253)) (lf 16040452263) (lf 132505178595529) (lf 140203907735783)) (node (node (lf 112711552966797) (lf 139652204838996) (lf 112711552966797) (lf 112711552966797)) (lf 8254890043) (lf 119311441764505) (lf 8523833435)) (node (lf 17593863946248) (lf 1459208065542299652) (lf 139103322218709) (lf 1157563659344281824)) (node (lf 6912548903) (lf 972891882211803272) (lf 15839543492) (lf 3342663))) (node (node (node (lf 9597689991) (lf 131951865233436) (lf 9597689991) (lf 9597689991)) (lf 7583703081) (lf 8855446076609906966672) (lf 62129722499121)) (node (node (lf 7674638256168252833928) (lf 136355548954736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8389107771) (lf 136903761928345) (lf 68727664771132)) (node (lf 1286173) (lf 56630687899719) (lf 53332690034775) (lf 3227925)) (node (lf 468400752277372936) (lf 7315628109) (lf 131407143297191) (lf 3211615))) (node (node (node (lf 40133852209157) (lf 109962437656616) (lf 40133852209157) (lf 40133852209157)) (lf 417811) (lf 6241820741) (lf 1153054011597390000)) (node (lf 5704687635) (lf 103915996946589) (lf 14967070931) (lf 69827243532351)) (node (lf 53328528777241) (lf 118211393151111) (lf 140202699579599) (lf 3293473)) (node (lf 4094042157) (lf 6375989319) (lf 66527500509225) (lf 3309933))) (node (node (node (lf 84122371432581) (lf 138550545711156) (lf 84122371432581) (lf 84122371432581)) (lf 4228177943) (lf 47834259308566) (lf 1859763)) (node (lf 47830433718291) (lf 17047216314) (lf 68725987057741) (lf 9445881518900173848766)) (node (lf 29139809902597) (lf 3837283095438648967176) (lf 123709890961617) (lf 3326251)) (node (lf 1433647) (lf 53331750412361) (lf 15906480301) (lf 1179664))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 3154436111) (lf 62127843418185) (lf 62129856897103)) (node (node (lf 110512261111941) (lf 126457259802696) (lf 110512261111941) (lf 110512261111941)) (lf 12148088985) (lf 118211661586583) (lf 16712130775)) (node (lf 5838659591) (lf 4094042145) (lf 68725718556701) (lf 141304358969585)) (node (lf 11611218085) (lf 119310502125765) (lf 123709622460577) (lf 3277117))) (node (node (node (lf 11074117765) (lf 136349643374616) (lf 11074117765) (lf 11074117765)) (lf 3288719401) (lf 123709085556937) (lf 132507191861423)) (node (node (lf 95667176464518) (lf 138552827412566) (lf 95667176464518) (lf 95667176464518)) (lf 12685107355) (lf 119311441666201) (lf 16980599003)) (node (lf 14563877001) (lf 14295834821) (lf 139103053717709) (lf 3252619)) (node (lf 127005338443943) (lf 1695949) (lf 1892455) (lf 3293515))) (node (node (node (lf 13355835527) (lf 1474612) (lf 13355835527) (lf 13355835527)) (lf 132503030849705) (lf 6107619411) (lf 508966138500743216)) (node (node (lf 3422740499) (lf 139654889193596) (lf 3422740499) (lf 3422740499)) (lf 8389107765) (lf 9150593986187708924056) (lf 139105067180221)) (node (lf 3394471143134332141580) (lf 56630687883271) (lf 69825364451415) (lf 3227927)) (node (lf 11342766217) (lf 15906513101) (lf 1108016365720617126) (lf 3342687))) (node (node (node (lf 40134926082057) (lf 131952670539816) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 990910679573217476) (lf 811059)) (node (lf 5704458245) (lf 1135011022429913260) (lf 9224371956933029675162) (lf 69826371108926)) (node (lf 53328528744465) (lf 1035945575462789254) (lf 1843297) (lf 3309861)) (node (lf 7315365933) (lf 4058707078566841466894) (lf 68726792233005) (lf 3285391)))) (node (node (node (node (lf 1204359) (lf 138548129792016) (lf 1204359) (lf 1204359)) (lf 4058562945784431820814) (lf 53331750363153) (lf 69826438291535)) (node (node (lf 110512261243017) (lf 139651399532616) (lf 110512261243017) (lf 110512261243017)) (lf 12080971928) (lf 9076798002144061571222) (lf 2039929)) (node (lf 83573018345606) (lf 4161142816) (lf 123709890978005) (lf 141304224751841)) (node (lf 12148056197) (lf 119310502125705) (lf 9445746397716005126304) (lf 3293509))) (node (node (node (lf 1105927) (lf 92369446043676) (lf 1105927) (lf 1105927)) (lf 7583703087) (lf 123709085556881) (lf 1144046262788341966)) (node (node (lf 44533509398537) (lf 136354475212896) (lf 44533509398537) (lf 44533509398537)) (lf 16845889723) (lf 123709622493337) (lf 16846119099)) (node (lf 1270064574820999186) (lf 117111747289221) (lf 9298167940976811344076) (lf 3326211)) (node (lf 126455515504774) (lf 1679437) (lf 56631493189671) (lf 3293521))) (node (node (node (lf 7305658333200028598407) (lf 1835104) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 132503030833297) (lf 14698586323) (lf 141303419347153)) (node (lf 14161240211) (lf 68723570810925) (lf 6376087635) (lf 139104127525053)) (node (lf 846764701413228684) (lf 118211393167559) (lf 12913288357382577635406) (lf 3244315)) (node (lf 163831125229612) (lf 15906611405) (lf 62129454243881) (lf 3342691))) (node (node (node (lf 79791760605869319544422404) (lf 109963242962996) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 12685058227) (lf 120960776315076) (lf 2023651)) (node (lf 5704687645) (lf 8523341883) (lf 53332555816989) (lf 141304358887647)) (node (lf 88521223381137) (lf 57729259987013) (lf 53332555735073) (lf 3309863)) (node (lf 15906250925) (lf 14966972615) (lf 16175177933) (lf 3187075)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 101553901283135817486237712) (lf 13503521126143398363182)) (node (node (lf 95118293082253) (lf 131955623329876) (lf 95118293082253) (lf 95118293082253)) (lf 1531963) (lf 123709622509781) (lf 8523849851)) (node (lf 1677910025) (lf 42336097181701) (lf 121510733455517) (lf 1157564759124410592)) (node (lf 25841275035655) (lf 936859236700815496) (lf 23757373539) (lf 3227975))) (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 3288702993) (lf 132506252353681) (lf 62129856946257)) (node (node (lf 7674638247921714299016) (lf 136354877866086) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1548349) (lf 136904298930377) (lf 68726792364093)) (node (lf 120409073885339) (lf 1630279) (lf 9298154428528259072156) (lf 3227913)) (node (lf 216195324652584968) (lf 6241755205) (lf 468430992672604198) (lf 3277149))) (node (node (node (lf 40133852209159) (lf 2064508) (lf 40133852209159) (lf 40133852209159)) (lf 434227) (lf 14698569875) (lf 1085498367919390896)) (node (lf 5704458259) (lf 103916399665309) (lf 14832853203) (lf 1139548160517701820)) (node (lf 990895282853224588) (lf 118210990497927) (lf 140202833862871) (lf 3211553)) (node (lf 12483674284) (lf 5436465223) (lf 66528037642313) (lf 3178861))) (node (node (node (lf 92919001325703) (lf 126455917625396) (lf 92919001325703) (lf 92919001325703)) (lf 4228276263) (lf 52232641372183) (lf 2056403)) (node (lf 10182981059645553131524) (lf 8523341883) (lf 53332555767885) (lf 9445881521099734106302)) (node (lf 88521156264080) (lf 57729796874309) (lf 53332622835744) (lf 3244331)) (node (lf 15906349229) (lf 16040714383) (lf 132507057627309) (lf 3342715)))) (node (node (node (node (lf 4630814725) (lf 117657945423896) (lf 4630814725) (lf 4630814725)) (lf 12819226767) (lf 114912858284177) (lf 132507192058063)) (node (node (lf 918828891648401540) (lf 123159664394326) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341787) (lf 123709622509769) (lf 8523833403)) (node (lf 10805780631) (lf 1459212463857246212) (lf 123709890928797) (lf 3162371)) (node (lf 56627600613383) (lf 647245) (lf 15839543460) (lf 3162443))) (node (node (node (lf 10134560903) (lf 136349911810076) (lf 10134560903) (lf 10134560903)) (lf 62125695639569) (lf 1728595) (lf 508967238281003088)) (node (node (lf 1204243) (lf 138554572243056) (lf 1204243) (lf 1204243)) (lf 68723570860085) (lf 9150593986187843240136) (lf 68726725247036)) (node (lf 4093878299) (lf 47833655336967) (lf 69825498701915) (lf 3277077)) (node (lf 468400752277356552) (lf 6241755149) (lf 1108016365720846534) (lf 3244383))) (node (node (node (lf 40134925950981) (lf 116559507521576) (lf 40134925950981) (lf 40134925950981)) (lf 12550840499) (lf 50583239802948) (lf 1007715)) (node (lf 1946361861) (lf 139100905971885) (lf 16846151899) (lf 69826438225983)) (node (lf 2214830097) (lf 127007486173319) (lf 1008928926708973774) (lf 3178789)) (node (lf 7315267629) (lf 7449731143) (lf 13282160193960348811304) (lf 3342701))) (node (node (node (lf 92918464454789) (lf 139650057355316) (lf 92918464454789) (lf 92918464454789)) (lf 4161159206) (lf 51682885550102) (lf 1728691)) (node (lf 1677910023) (lf 17047216302) (lf 53332555702301) (lf 9408965512754617893054)) (node (lf 29140078338053) (lf 468414498119122952) (lf 123709890961569) (lf 3178801)) (node (lf 3288719399) (lf 62127843434569) (lf 139104127393965) (lf 92368640737296))))) (node (node (node (node (node (lf 141838207991812) (lf 123154966773776) (lf 141838207991812) (lf 141838207991812)) (lf 7449468967) (lf 62128917192781) (lf 62129856897071)) (node (node (lf 92919001391241) (lf 131954818023496) (lf 92919001391241) (lf 92919001391241)) (lf 16711590057) (lf 122609976533143) (lf 17114783975)) (node (lf 10256777027746147745798) (lf 34088887386144) (lf 105180088500219139439820828) (lf 141304358969569)) (node (lf 12148088997) (lf 110514274869385) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 26941189333009) (lf 132505178579145) (lf 140203773452495)) (node (node (lf 113261375774854) (lf 139652339056726) (lf 113261375774854) (lf 113261375774854)) (lf 16845873339) (lf 136903762043033) (lf 16980598971)) (node (lf 972865490711134344) (lf 117111478853765) (lf 121510330736797) (lf 3260675)) (node (lf 127004935774343) (lf 1794253) (lf 61029942616135) (lf 3342667))) (node (node (node (lf 11208417415) (lf 1638472) (lf 11208417415) (lf 11208417415)) (lf 132503030849681) (lf 5839151123) (lf 141303419363565)) (node (lf 10403111059) (lf 4094009373) (lf 1794139) (lf 141304224653533)) (node (lf 103914654638235) (lf 12027664488512367419398) (lf 69825364418639) (lf 3277079)) (node (lf 792726454291169416) (lf 14832738501) (lf 9076870067985174806694) (lf 3195235))) (node (node (node (lf 79790579942186610048679940) (lf 136350717116456) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3557187621) (lf 120960776315090) (lf 679987)) (node (lf 5704687641) (lf 1135011022429847708) (lf 1810525) (lf 141304358985967)) (node (lf 6509830169) (lf 1035945575865442438) (lf 53332690051153) (lf 3326245)) (node (lf 11879686309) (lf 14027448519) (lf 1639371844329504812) (lf 3309935)))) (node (node (node (node (lf 9798992004) (lf 139647641436176) (lf 9798992004) (lf 9798992004)) (lf 11879702695) (lf 62127843385361) (lf 69826438291503)) (node (node (lf 7379454317793297612932) (lf 117661971955796) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 16644473000) (lf 9076770979996205891734) (lf 17249018073)) (node (lf 117657878806662) (lf 4026925088) (lf 139103322218715) (lf 141304224686305)) (node (lf 810742502202318980) (lf 119311039013061) (lf 9445746397715736690848) (lf 3342661))) (node (node (node (lf 1543577607) (lf 98966515908636) (lf 1543577607) (lf 1543577607)) (lf 3288703017) (lf 132506252353737) (lf 1080995317645164718)) (node (node (lf 2951695233922430500872) (lf 138553498501216) (lf 2951695233922430500872) (lf 2951695233922430500872)) (lf 12550824091) (lf 136903762026697) (lf 1144052860663316666)) (node (lf 1270064576834265106) (lf 13758931077) (lf 8265136760400524181660) (lf 3350935)) (node (lf 1384489) (lf 5436448837) (lf 61029808136231) (lf 3277139))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 132503030800529) (lf 14295916691) (lf 141303419347121)) (node (lf 945853788618670227) (lf 68723570810909) (lf 8255168603) (lf 1153060609606910172)) (node (lf 990879889489084556) (lf 127007486189767) (lf 123710025195735) (lf 3277083)) (node (lf 1433773) (lf 15906480269) (lf 66527500755017) (lf 3211625))) (node (node (node (lf 84122371432583) (lf 116560312827956) (lf 84122371432583) (lf 84122371432583)) (lf 12148170917) (lf 1761367) (lf 2023635)) (node (lf 5704687621) (lf 516143) (lf 68725718605909) (lf 141304358887615)) (node (lf 123705863938201) (lf 40136939708425) (lf 53332622934096) (lf 3326247)) (node (lf 12684992677) (lf 16040714439) (lf 16175177901) (lf 3195259)))) (node (node (node (node (lf 4630585349) (lf 98966247473176) (lf 4630585349) (lf 4630585349)) (lf 12819226791) (lf 101553901350691461298487312) (lf 13503584177088541343790)) (node (node (lf 112710479126669) (lf 136353669906516) (lf 112710479126669) (lf 112710479126669)) (lf 4228358203) (lf 119311441764553) (lf 8389615707)) (node (lf 18143619768329) (lf 46734143692805) (lf 139103053766813) (lf 1157564759124345056)) (node (lf 56628003282983) (lf 972888033719779464) (lf 1892579) (lf 3260743))) (node (node (node (lf 4764917767) (lf 123155772080156) (lf 4764917767) (lf 4764917767)) (lf 7583703085) (lf 8855446076609906966728) (lf 62129856946225)) (node (node (lf 7674638256168252850316) (lf 138553901154406) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4094124085) (lf 123709622395033) (lf 68727664902236)) (node (lf 102265051635858) (lf 47834058006599) (lf 9298167940976408625308) (lf 3326217)) (node (lf 468400752277372964) (lf 7315497029) (lf 495453140528185382) (lf 3293533))) (node (node (node (lf 40134925950983) (lf 2080894) (lf 40134925950983) (lf 40134925950983)) (lf 3959857203) (lf 981902380739747986) (lf 9445818464107209818288)) (node (lf 3557007379) (lf 139100906021045) (lf 16846135515) (lf 1153060608667254972)) (node (lf 1318945) (lf 127007083520135) (lf 140202833862863) (lf 3244321)) (node (lf 1417261) (lf 6376005711) (lf 66528037642281) (lf 3195245))) (node (node (node (lf 110511187370119) (lf 131953475846196) (lf 110511187370119) (lf 110511187370119)) (lf 4228276247) (lf 51682885648454) (lf 2056371)) (node (lf 1237015) (lf 8523341871) (lf 68725987057749) (lf 9445881521099733975230)) (node (lf 1351717) (lf 44535120437257) (lf 53332488618016) (lf 3260715)) (node (lf 15906218125) (lf 8781650092566125265038) (lf 16980484301) (lf 83572547584016)))) (node (node (node (node (lf 9463472261) (lf 123155503644696) (lf 9463472261) (lf 9463472261)) (lf 16040583343) (lf 132506252353743) (lf 132507192058031)) (node (node (lf 918828892453707908) (lf 126458199326806) (lf 918828892453707908) (lf 918828892453707908)) (lf 8254906427) (lf 136904298930391) (lf 8255135803)) (node (lf 10268893321) (lf 117111747322053) (lf 139103322218701) (lf 3187075)) (node (lf 6912598055) (lf 745549) (lf 15168209060) (lf 3195211))) (node (node (node (lf 11208302727) (lf 138548935098396) (lf 11208302727) (lf 11208302727)) (lf 7583703057) (lf 5839167571) (lf 508967238281003056)) (node (node (lf 188435) (lf 139654083887216) (lf 188435) (lf 188435)) (lf 68723570860061) (lf 8265118743802991411352) (lf 141304224768237)) (node (lf 4093911069) (lf 56629748359175) (lf 53332690001999) (lf 3293461)) (node (lf 97318121824421) (lf 3984911095072614285324) (lf 1108016365720846502) (lf 3277151))) (node (node (node (lf 22541666230281) (lf 117659019165736) (lf 22541666230281) (lf 22541666230281)) (lf 12148170899) (lf 121510599237843) (lf 1007699)) (node (lf 3557007385) (lf 139100905971869) (lf 14967070875) (lf 69827176546398)) (node (lf 53328528777233) (lf 127008023044231) (lf 1144037465621479638) (lf 3195173)) (node (lf 4094009381) (lf 5302181903) (lf 1941613) (lf 3211631))) (node (node (node (lf 110510650499205) (lf 116561655005256) (lf 110510650499205) (lf 110510650499205)) (lf 4161159190) (lf 119311441748167) (lf 1126035161941164210)) (node (lf 47830433718279) (lf 4228358193) (lf 68725987057693) (lf 141304359002361)) (node (lf 1315075283132653572) (lf 468418346611163144) (lf 141302345474257) (lf 3211569)) (node (lf 4228259887) (lf 62128917192783) (lf 1135039063399170220) (lf 98965710602256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11da463c33b08ed 0x1b8a464c3410a7e 0x10fc23c48cb8d2a 0x1adc32f845c919b) (w 0x234632f86e2919f 0x234e03b8083001d 0x122246ac3cb0139 0xa0246bc6890ab6)) (q (w 0x11f246cc5b50cca 0x19ec2df48db8676 0x180c37048dd8ce2 0x19f40c3827291bf) (w 0x27c05180b491c3 0x19d437948e38756 0x17ac36748e58cde 0x4e2474c6a511cf))) (q (q (w 0x23ae0a78155054a 0x11e2476c66104fd 0x19d423348ef8cce 0x95413f48f18d9e) (w 0x23d635186ce91e7 0xd8a47bc6890919 0x23e6245848d0d16 0x122e245866f0921)) (q (w 0x11a2248c553069a 0x1bfc47a48fb864e 0x21dc2f5887a91fb 0x22542f5889891ff) (w 0x12cc25d887e9203 0x222425888969207 0x12bc40d49039206 0x240e48188251032)))) (q (q (q (w 0x241625d84b91105 0x241445684b71111 0x206425a881e920b 0x23d2482c905104a) (w 0x21ac43489078bd6 0x1fc43cf490990ca 0x243635186d29217 0x219e142828910cd)) (q (w 0x2272487c6ff0d21 0x2202488c883094a 0x244648884a1096e 0x123a489c3550099) (w 0x197c36f491586a6 0x119248cc477122f 0xa2c43c491b863e 0x1b4242cc86710b2))) (q (q (w 0xd5424548678d46 0x247617886e290f3 0x9f248fc7031219 0x1642102c209040a) (w 0x12dc41b4209885e 0x177c36a49219062 0x1a14453492389ce 0x17ac36b49258d02)) (q (w 0x1d263958748924f 0x1e92494c19104f9 0x7341d187790f86 0x24b631181d49257) (w 0xf8e1ef83e31231 0x1dea48cc355001d 0x119a3bdc1cd0e5e 0x234423b492f8896))))) (q (q (q (q (w 0x24ce16f86d29263 0xc3249ac6a703a9 0x1fac3a2493785d2 0x24e629484668e8b) (w 0x24ee28a85270755 0x24f61cb83c10731 0x1b5a3a5c72f0e95 0x2506295893f8be2)) (q (w 0x250e25284bb1145 0x250c44484a71101 0xc7c293846c9287 0x9cc33e846a928b) (w 0x209a4a3c187064a 0x5bc426494989ee 0x21e62a788789297 0x19424a6c69b0dc5))) (q (q (w 0x1a94272494f8bd6 0x254e28f858692a3 0xeaa4aac5eb0ca5 0x1de40e649578a2e) (w 0x1cae0eb872b0ef3 0xeaa4acc5231265 0x13924adc4d3078e 0x11e2099c4550266)) (q (w 0x424007495d91a2 0x2586425895f8216 0x258e1ac834f1101 0x259627f82cf0d75) (w 0xeaa4b3c93b08cd 0x8413949698656 0x14941e182e70736 0xeac007831f08da)))) (q (q (q (w 0x25ae33e844d089e 0xeac12f84d70cfd 0x119c193831f001e 0xeaa4b5c96b08d2) (w 0x25164b3844d128a 0xc7c1cd83c308d9 0x113422783ab11a6 0x25be192846892db)) (q (w 0x224093496d92da 0x25ce11d830c92e3 0x177c2ce497585e2 0x25e60ab830e92ef) (w 0x11a24bdc04f0735 0x135c299497d8662 0x11a42338967065a 0x257c131867f12ff))) (q (q (w 0x256c23349818212 0x1ba4357495b88d2 0x123226ec1d309ba 0x1aea374c44b12b6) (w 0xf142cd49838d2a 0x261e21b83c1130b 0x25fe225897f12bd 0x119c13186c10cfd)) (q (w 0x262622586e90212 0x11924c5c2f10619 0x263e1d5898d8656 0x260a4c8c2f104f9) (w 0xd3c4b64993858a 0x2656192859e92db 0x19fa4cbc44d0755 0x25144b549998d5a)))))) (q (q (q (q (q (w 0xa1c0d581cf03a6 0x14944c6496b895e 0x266e0e986ae931b 0x26761d1890b0fbd) (w 0x5dc0db499f8c2a 0xd8422589669343 0x198448e49a38096 0x15044d3c991134b)) (q (w 0x26ae35186f29353 0x1dd44d6c7eb0e45 0xc442cd49af800e 0x1c7c3c4831c9363) (w 0x17fa4d9c3a30f3a 0x26d62cd859f03e6 0x752098c13102a5 0x1e824dbc2d705ba))) (q (q (w 0x26b61d18007135a 0x26d24dcc01d0371 0x95413549bb8662 0x26fe2a08476937b) (w 0x7524e0c5df0b35 0x17dc2cd49c384ba 0x271e2fb859c938b 0x272613086a70cfd)) (q (w 0xcbc0c2800f03aa 0x272e2fb859b0b3a 0x7524e6c25504f9 0x255a4e7c2d905c2) (w 0x86405349578a56 0x1cb6397872c93a3 0x1c5c13186a90cfd 0xccc00585ff03a2)))) (q (q (q (w 0xa1c1d589b508a2 0x25de4bb86b68e5f 0xc6a4d8c9b108b9 0x1e744e9c71f0f12) (w 0x9bc14649d58746 0x276621f847693af 0x27324edc6950d6d 0x1a9433f49dd85e2)) (q (w 0xeac2fe81d493bf 0x1b5c36986a50d4e 0x1ada4f0c957139e 0x17dc1d549c19382) (w 0x27960b3857293c7 0x27924f3c4810d21 0x27a627b88130a72 0x25da4f5c40b0aed))) (q (q (w 0x17d41d549ed89ee 0x27be32c865307ce 0x85c0d581c113d9 0x27a437986fb0d26) (w 0x16e42dd804b0d06 0x19640f6865093d3 0x1aac10b82f893db 0xd841f686f30df6)) (q (w 0x12c4478691095e 0x27ce24086f293e3 0x1a424f3c9e70df5 0x27de42489f58932) (w 0x27c24fcc2c50615 0x40414149f193ee 0xfb4354855c93f7 0x15724fec6fb0dea))))) (q (q (q (q (w 0x1bcc33f83ed09b6 0x85c17c82ad0552 0x1a0c4f8846f13fa 0xab62dc85bb0aca) (w 0x12bc1c486591129 0x83c0e181aa8abb 0xab64f482ac93e3 0xc3a4f4c6ab03a9)) (q (w 0x27fe0b389fd858a 0x6ac14389dd10e1 0x8ec0dd4a018322 0x28160328a038bb2) (w 0x281e2ec840b06fd 0x217c4508a0980ca 0x280410781a50cb2 0x12bc1b0888107ce))) (q (q (w 0x12c19a88a7111e 0x280634186910b76 0xa02505c10108f9 0x15045054a0d84aa) (w 0x28460c889a8941f 0x15d2509c5e30d71 0x28445004a158816 0x285e2ec81ba9403)) (q (w 0x22fa500ca0110ad 0x18dc35c4a199352 0x28764d488569437 0x204c34189f71401) (w 0x3dc08d49f7855a 0x287e070882e9403 0x1ada510c3f90aed 0x7044bb4a238bbe)))) (q (q (q (w 0x13dc2dc887d0d2a 0x1a4bbc28701ce 0x168a391c7250e46 0x28962ef872582ee) (w 0x27dc513c0e71025 0x1abc27180ce9453 0x9bc0c6867f001e 0x6ac42280cf83a6)) (q (w 0x1adc2ef859d0d62 0xc4446744e38d2a 0x28ae2ce859f0bbe 0x138c43e81ab019e) (w 0x11fc24184f70d62 0x15943418691097e 0x28a41b484590b72 0x204c15689f712ee))) (q (q (w 0xad435d40cf8096 0x28be0b38974945b 0x11ea518c05f0235 0x28d621f8a338202) (w 0xcd44468353114e 0x28e62a0884a946f 0x159425f83851381 0x270634a84f708b2)) (q (w 0x2704241847f09c5 0x28a40678691146e 0xab44fb84f712ee 0x204c2dc804b0d06) (w 0xab61e08332819f 0x11444cc44838052 0x25de014818e89c7 0x1c824e0c77b0fd1))))))) (q (q (q (q (q (q (w 0x185400387df0fe2 0x28de1db86b69453 0x1c7c51dc7d50bcd 0x75251ec3a30f3a) (w 0x39c4224a3f834a 0x26be4d781cc9483 0xcca521ca411025 0x74c0d54a458792)) (q (w 0xe9c33f86af148f 0x3c199845304be 0x12c2cd859d0052 0x1a5427b8a229493) (w 0x16740c38a489497 0x1a0c36c8a431496 0x1ac41a984590b72 0x29360b285769497))) (q (q (w 0x280c40582390369 0x17c0da4a4f80ca 0x293c44388010476 0x293e4f58864836b) (w 0x2d40b381b510b6 0x1c140ea8219041e 0xf2c33f8a490d56 0x23c229825f0782)) (q (w 0x61c0c5800f0666 0x166c2ce802902ee 0x1ada524c04b0322 0x114c12f867f0d26) (w 0x177c025818d001e 0x294e206857694a3 0x223405a8167101e 0x83c2ff87050c9a)))) (q (q (q (w 0x9c0d581cf0432 0x167c1e483330046 0x12c524828714a2 0x98433f464d8d62) (w 0x1c144f588769493 0x39c436887d02ce 0x1a0c525864d09ee 0xd4c22c88130b72)) (q (w 0xde2326c0cf09ee 0x1dd40e64a4b8816 0x2946332827c8eeb 0xe8a52ac06506f9) (w 0xb540ea47a18f42 0x197c35d4a5785b6 0x22f252dc45d14b3 0x22fa52ec6ff0e0a))) (q (q (w 0x297e52e88c50e16 0x27ce35189f30d21 0x1962530c88d1116 0xa1c43e4a6393e2) (w 0x17ec2ce4a6581ce 0x7041d581d514cf 0x1bcc0d586a90d56 0x1a444f38481042e)) (q (w 0xf243974a698096 0x21a40e0859d0b3e 0x29a452f8705140a 0x1594341888b118a) (w 0xd4c2dc85bb0322 0x2994435472f86b2 0x297c37f888d140a 0x116439783530322))))) (q (q (q (q (w 0x17ac50288be94d7 0xcca536c1910b3a 0x120c2cd4a6f8052 0x281445f8a630bd6) (w 0x27cc532886b14da 0x1a0c3978a6b14c2 0x16e42dd804b0322 0x63a241c35308b2)) (q (w 0xf1c36b827103de 0x1cbe2cd80290666 0x1cba4ebc1c113ad 0x19fa397c1c108b2) (w 0x17dc1d586a513ae 0x1a0c348847f0e5e 0x1cbe1ac83530b72 0x298642d8975110d))) (q (q (w 0xf041e5808f0169 0x202c531c59b0052 0x2984502898b0472 0x298c3fe4a6182ce) (w 0x2984432898b047e 0xeac0d58219041e 0x12c341867f0d4a 0x193424183590b72)) (q (w 0x1c2c0e0816713ae 0x204c0c883530e5e 0x298607088308ffb 0x114c00780290b35) (w 0x1ff62dc804b0ffa 0x1afc33f845113c5 0x16e434189d70ffa 0x23a397c72f06b2)))) (q (q (q (w 0x70c4aa47fd8042 0x1d740bf49d78e16 0x1c38e871f14c7 0x29ae0c889dc94cb) (w 0x29b6409864d0906 0x16ec53689d710ed 0x39c50f49d7850e 0x32e0658262943f)) (q (w 0x139433f82af03a9 0xeac36386bf0bf2 0xeaa35fc9cb0b3a 0x1afc4e5c451138e) (w 0x6941ac85b90096 0x29b60b385748d7f 0x29b420584111001 0x9c21b80a7016a))) (q (q (w 0x14e42cf89c70666 0x15940e181c50d7e 0xd4c22c85b90096 0x1a0c0d2872f06b2) (w 0x71640989d70c66 0x71414389e1143d 0x7164098359034a 0x9ca35fc09302a9)) (q (w 0x2824421480184a6 0x275e0e28813066a 0xc3a4f0c5f90b39 0x275c4234a6d8586) (w 0x94c4c849d786a6 0x1a3c4aa885094e3 0x12c0d5820f0b76 0x1b8a0e2c1c513ae)))))) (q (q (q (q (q (w 0x3dc14149558cc2 0xbc44d3853911f2 0xd4c0258191038a 0x204c326848306b2) (w 0xd642dc872f1396 0x120e27a845c838b 0x1c7e38f871d000d 0x71442a472f81fa)) (q (w 0x274c38e41c58c9a 0x13e42b9464d800e 0x23e62a089d88e3b 0x15ca4e5c31108b9) (w 0xcd451a49d38a72 0x71640981c51096 0x215a4ebc0fd0235 0x10fc23d4a738dfe))) (q (q (w 0x29de35186f494eb 0xd8253cc0ed1081 0x228253dc88f095e 0x258c32c885f140a) (w 0x277a53ec3e706b2 0x194c2f883ab14e2 0x226c42e8a05112a 0xd4c4fa847f10fe)) (q (w 0x12c0c88a7d14f6 0x1a440e285b90b76 0x226a4fac8130d06 0x2232538c4af1422) (w 0x644508886b140a 0xf9c32c8a1914f7 0x27d42378a7106c2 0x85c10781a514ee)))) (q (q (q (w 0x204c2dd804b0322 0x27d63418691038a 0x82c30a82ed1381 0xd8250cc6df0dc6) (w 0x18cc32c855d07ce 0xfb44d58a1c8abb 0x226a50ec46f06c2 0x282c4d485391356)) (q (w 0x64419a8a1d095e 0x71440985bb0096 0x223a50ec6830d22 0x226a538c353095e) (w 0x21bc4f982551322 0x16ec0c88565097e 0x7143488a1d14e2 0x212a437c683050e))) (q (q (w 0x1a4450e886f0932 0x12c0d5486f8d06 0x21be4fa886f13e7 0x119a4fac1c51091) (w 0x144c1d54a1d89ce 0x11a423383c714e3 0x2a062928a7094ff 0xd6424c844b14fd)) (q (w 0x28144404a399472 0x269a53fc8a110be 0x29cc4fa81911472 0xd3c4b5486f90de) (w 0x25ae2dc804b0d06 0x3a51cc5410ae9 0x6340074a83889e 0x2a1e1438842950b))))) (q (q (q (q (w 0x2a2623d86670501 0x1c144288a05108d 0x64434186af0df6 0xea443788130b76) (w 0x2816025836107da 0x22f2545c3310b3d 0x2a2c0074a7b94f6 0x281433f844f151b)) (q (w 0x16e4341826d04e2 0x25ac10b81d3150e 0x97c546426d8096 0x2a3e333847a940b) (w 0xb9a544c1011511 0xd6424c844b12ce 0x74c0e7886f04da 0xb9e12f810c84db))) (q (q (w 0xf1c1d584d70cfe 0x256c2338469091a 0x1a0c1ac84990896 0x29ea4b3c04b0b72) (w 0x27dc37d8a7d0aba 0x16ec0c886830d1e 0xd841f6886f038a 0x3a2aec8130096)) (q (w 0x113c13989f78052 0x1574233846d0cfa 0x83c10b82870096 0x29ee4b3826d12d6) (w 0x2d2502c26f1409 0x19540da80b90296 0x3c22784690b32 0x9cc0bb87fd031a)))) (q (q (q (w 0x29ec299855d140a 0x204c2dc85bb0322 0x2a1c2b2886f050e 0x9b410782170432) (w 0xd841f383a9074a 0x6ac025896b12ce 0x714424804b050e 0x6d633089908297)) (q (w 0x12c1b084af1289 0xd4c24c89a2838b 0x1cac4f441c5838a 0x29fc1d181a50f4a) (w 0x1aec27d84eb1512 0xbbc17586fd0d26 0xcd438289cd05d2 0x204c2dd81910d06))) (q (q (w 0xd3c1ac83d3058a 0x2a24453426d87da 0xcd40e2835904da 0x204c53589f50322) (w 0x71640980df1056 0x2152136c0f70501 0x15ba0e2c86f038a 0x102c423455d8a82)) (q (w 0x1ff6198846c8e57 0x11924a2c3250735 0x1944214967864a 0x1cae395885092d7) (w 0x268e42f854110d5 0x52e0a581c51089 0x21bc0a580cf10a9 0x2e404b8436819f)))))))) (q (q (q (q (q (q (q (w 0xc320a5c16d0162 0x1ffc0a5882f02c2 0x21b4501804f00c6 0xbc4438835306b2) (w 0x21dc43e823b1352 0x6ac38586ff0432 0xa2c42c89f110f6 0x12c34681910512)) (q (w 0x21f20e2c0cf0aca 0x21c41f689ab1352 0x12ec144836110f6 0x6440e28691094e) (w 0x33c2dd804b0d06 0x216603d80b2838b 0x2014437c0631405 0x250e42f89431142))) (q (q (w 0x271c4fac9770b35 0xccc2cf4a058bee 0x98c005818f14f7 0x28141d586a50cfe) (w 0x29fe22883aa94fb 0x74c4c48a0514fa 0x1a4414581ab039e 0x12c34184a706b2)) (q (w 0x71413280cf0b72 0x714508884a838b 0x281638586589313 0x2e445f886f101d) (w 0x48c092886b140a 0x1a4414589f1111a 0xfc44c48a731356 0x7141b083ed07ce)))) (q (q (q (w 0x16ec02586830322 0xd4c42541c5819e 0x1a4437f88571352 0x33c0e286830976) (w 0x7d42ff41c58322 0x7160e288549313 0x71453ec4f71325 0x2a464e08614950f)) (q (w 0x2472549c4bb06c1 0x2a5e0e28a958d2a 0x1ba254cc44b0919 0x12cc42586e986b2) (w 0x150442480cf0d06 0x2472543ca87152e 0x212c54bc6950a82 0xd6422589809537))) (q (q (w 0xa2c0d581d31536 0x16e402586830966 0x71435880cf0aca 0x19fa4c0ca8704ca) (w 0x2122543c2b1055e 0x26060e2898114fa 0x29f62f182cd0d71 0x1eea4c0c98110ad)) (q (w 0x1534485c3a31216 0x216604988589537 0x7a454ec2a505c9 0x2a7e05b8155029e) (w 0x2a7c04a85ff0b35 0x99435888590666 0xda454fc4590e0a 0x1fec0b081571056))))) (q (q (q (q (w 0xea41f383f10a5a 0x12c1b48361074a 0x5a422c86b10aca 0x2a8e0b487fa9543) (w 0x134c26f81511055 0x10a41d586a90dfa 0x86410b82e50172 0x2240e781d3041e)) (q (w 0x137e14581aa82a3 0x12c341834f02a2 0x99435880cf0b76 0x2a8c4238151838a) (w 0x16e406789811542 0x2a860b08157038a 0x20aa0a8c0ed02a1 0x2a9e0b68aa581da))) (q (q (w 0x2a7a0a8c0cf02a2 0x20ac1f883e7074a 0xea42968aa701da 0x12c0a88361074a) (w 0x260422c86b10aca 0x5460e285b9019e 0x1fea54fc239061d 0x214427b85770822)) (q (w 0x26043828aa102a2 0x26ec04f4151838a 0x13c05c80b502da 0xf9c4378a030ff6) (w 0x21441b48361074a 0x21bc4b6884690df 0x1a3c0d581cf1086 0x12c0c8828b13e2)))) (q (q (q (w 0x71435880cf0b72 0x54442489810e0a 0x21be10c81aa82a3 0x33c025828b02a2) (w 0x20ac04c814c82a3 0x474084895f0272 0x19d4354848d0756 0x73c10b82e50dfa)) (q (w 0x1ac41458a470356 0x25b613280ed094e 0x15ba523c40b10a1 0x13dc4b685390e56) (w 0x1bf24b6c7050096 0x85c374895b12fe 0x1a0c225828b0356 0x1ac42b285bb0096))) (q (q (w 0xd6406784a7038a 0x256e205856e8dd3 0xd64374896d1091 0x1a0c4c0815106a6) (w 0x5460e280cf0b76 0x33c0e2c2891089 0x150442b415182a2 0x33c02584de8dd3)) (q (w 0x25fe259869092db 0x1a424c0ca6f0b39 0x25fc508888f094e 0xfb454986909423) (w 0x226a549c9e70df6 0x250a508c97f1422 0x48c09280b911f2 0xf9c32c84a70d1a)))))) (q (q (q (q (q (w 0xcd425384bb06c2 0x284410c81910d22 0x69402582171526 0x33c0a8896d041e) (w 0x2a4c42b86830b76 0x33c0a8896d042e 0x33e2dd804b0d06 0x48e45884b90d21)) (q (w 0x48c549821709bd 0x2a2444e41238096 0xd8425a8125903e 0x279c37d83ed0d22) (w 0xcd40c881ab042e 0x273440b41518096 0x273443844df93f6 0xfb437d82e909be))) (q (q (w 0xcd409284b506c2 0x49602581910d22 0x49226fc4b50d21 0x1a0c0678151050e) (w 0xd6453441258b76 0x16ec2dc8683024a 0x54651a889a824b 0x229a2dcc6830d21)) (q (w 0x16e424f84ab02a2 0x49441488b1066a 0x1a0c2dd80cf0246 0x496073889a8247) (w 0x16720a8c5fb031d 0x25dc2ce48718792 0x21024a1c5ff136a 0x33c426496d8a3a)))) (q (q (q (w 0x48e09188570e0e 0x11a24f3c7071099 0x19450b49fb8896 0xd641a784be9423) (w 0x29a603281ba942f 0x11ec549c6630b61 0x2a9e207837e9543 0x170a554c6030dbd)) (q (w 0x2ab63418aab8b2e 0x1222557c5530911 0x18c2558c4510a9e 0x183c4954ab387de) (w 0x198c2da4ab58c1a 0x2ae60cd85b6956f 0x1b7a55dc65d0b61 0x107c2c74abd8d2a))) (q (q (w 0x2b0619a85c6957f 0x139c2364ac38c02 0x18c2078380958b 0x2b2655b847a958f) (w 0x221254cc4951531 0x1b42565c5db0ba2 0x1042e14acd8bd6 0x2b463018abc959f)) (q (w 0x170a569c6730de9 0xf3c04f4ad58d0e 0x1cb6396800695af 0x170a56cc5550915) (w 0xe0256dc5970d16 0x8f44074add80c6 0xcec23d4adf917e 0x2b8e19d85b695c3))))) (q (q (q (q (w 0xe62572c33508ed 0x155447b4ae786ae 0x2bae301863e95d3 0x202a576c6010df9) (w 0x1b52577c23b0472 0x10c0584af18d26 0x1a4c33f4af3807e 0x2bde28d846695eb)) (q (w 0x2be62f683210b35 0x16f257dc5390b15 0x1a543704afd8b2e 0x1fec1658a9e95ff) (w 0x27a2580c8551056 0x2c0e37d86f70c46 0x2c1645b82cb1071 0x2c1e44582cb1061))) (q (q (w 0x2c262ed85d7110d 0x1be637c866b0df5 0x274237dc02711a9 0x127424848d58086) (w 0x32e15780ca8923 0x2162157c49b13f5 0x151c1f1485982da 0x1ca6394800687c7)) (q (w 0x1a390c721000d 0x1dc40e640078e4e 0x1dc63b981cc8e4f 0xe8a0e6c7770399) (w 0x1e7c1d147738f3a 0x1e763d183a28eef 0xe8a3cfc7a50745 0x1ebc22443a38f4e)))) (q (q (q (w 0x1e8e3e485948893 0x16523d2c7cd0b29 0x1f2c2ca47a78f8e 0x1ebe3fa86a08b2b) (w 0x1a823e3c7ef0d41 0x1fb43c846a18fe6 0x1c9e3f687268f23 0x1d7a3b9c7ed0ee5)) (q (w 0x1fc43eb475f8fe2 0x1c863f887208f93 0x1dda3b8c7f10ee1 0x1fc43d347778fe2) (w 0x1f1e3f887c68f4f 0x1cea39ac7eb0e69 0x1fac3b0473b8fd6 0x1dae3f5876a8ec3))) (q (q (w 0x1e523c5c7eb0f15 0x1fac3e847958fd6 0x1e8e3f587a28f97 0x1f8a3b1c7e50ec5) (w 0x1f943cb47cd8fca 0x1e3f280068f2f 0x1e720e6c7e50399 0x1f0c39f479d8fca)) (q (w 0x1d463e187508e7f 0x1e323adc7c30eb5 0x1f0c3cc478d8f86 0x1eb63e187ac8f33) (w 0x1f023dbc7c30f6d 0x1f0c39447c18f86 0x1e7e3e1879e8e53 0x1dba3b3c7870ecd))))))) (q (q (q (q (q (q (w 0x1e1c39b476f8f0e 0x1d063c387408e6f 0x238a3c3c5d9158d 0xb1441f47c38012) (w 0x10bc4a247d18586 0x10bc194839a8faf 0x1a9c12582e28fc7 0x17ac36b86cf0cb6)) (q (w 0x17b421586508fcb 0x15442ab83aa8fd7 0x1fbe21783988fdb 0x1fc6436833b10e9) (w 0xbe23f9c61b0ca5 0x1a8c4d586f7043e 0x238e19e87228feb 0x251623c847d088e))) (q (q (w 0x161a4e8c23f0619 0x2c2e2ab8ac7883e 0x2c362ea840f0c89 0x1b82587c31108d5) (w 0x1a4c2e38b118c02 0x94c13f4b138ce6 0x2c5e0b389ea962b 0x2c66108821d0161)) (q (w 0x110e22184411359 0x1bda58dc40b0701 0x3e43914b1d8d46 0x2c8629e894c963f) (w 0x2c8e1ff84070745 0x248e2bb89230c89 0x46c592c27b0375 0x180429c86f2964f)))) (q (q (q (w 0x2cae12c89ae9653 0x1d1a596c23b061d 0x2c541394747800e 0x1f6c2f44b158226) (w 0x96c13f4b2f8f3e 0x1172599c0f91663 0x14f42b94b3589d2 0x2c7259cc4e9166f)) (q (w 0x15641d54b3b8d12 0x2cfe333827e967b 0x1b4a5a0c04f0379 0x7343c24b438d4e) (w 0x1c39e42d385a6 0x2cde2768b368f0b 0x1b4a5a2c19b0b69 0xd3446b4b47879a))) (q (q (w 0x246e292891a9693 0x9f25a5c0d10e51 0x6641404b4d8cc2 0x2d462ef863c969f) (w 0x2c7a5a9c4070aed 0x19408d4b1f81fa 0x2d5e27b857696ab 0x1aea5acc49708cd)) (q (w 0xafe15f8b5b8d32 0x1b825aec6890df9 0x1b925afc1ff0402 0x2d7a5b0c1ff0402) (w 0x2d360ff81fd169a 0x1ea23bec7270ef9 0x2d8e20a87a98ee6 0x2cea5b2c7011355))))) (q (q (q (q (w 0x86c4db4b678e02 0x2dae33285b496d3 0x2db60ff81fd0505 0x1af25b7c1ff04f9) (w 0xaec5ad4b7183b6 0x3d63c280f496e7 0x16c23c2c0370b69 0x1e125bac3db07c2)) (q (w 0x1c8c3c04785806a 0x2dde174827c8f03 0x142a5bcc61b0cb1 0x1c8c3da80d501a2) (w 0x2d625bdc7a10f3a 0x19dc3694b598896 0x1a743714b7d84e6 0xd4c2de4b7f85da))) (q (q (w 0x11aa5c1c61b1703 0xad41854b858896 0x2e262ef86ce970f 0x1b7a5c5c06506fd) (w 0x2e362a1857507b2 0x3d25c7c2ed0615 0x14c4eb4b91817e 0x2e5600c81b89727)) (q (w 0x1c6a5b8c1dd16e1 0x2e5e37b86fd0c36 0x2e6619a85390915 0x1b8a5cdc7e10c29) (w 0x1a743704b9d8a86 0x2e86294882a973f 0x20325d1c6211355 0x233a5d2c7f90a52)))) (q (q (q (w 0x28f25d3c3af0766 0xb244d74ba983ca 0x2eb634b86ba9757 0x1de25c7c2bb171d) (w 0xc325d7c225045e 0x19cc37e4bb185e6 0x2ed622584929767 0x13425dbcb7f1255)) (q (w 0x110422e413d827a 0x2eee35386d49773 0xeaa4d2c9a504fd 0xcd42454bbd8d4a) (w 0x109c1d54bbf81ee 0x1a9c3684bc18836 0x26dc2f986d09787 0xc441be4bc583aa))) (q (q (w 0x6560ca81ba978f 0x186c37986730b7d 0x19cc2de4bc98e0a 0x2f2430d80cf0de6) (w 0xb2c35d4bc98e0a 0x1e7a5e6c4ff1797 0x1e825e7c5430a7a 0x15325e8c5430a7a)) (q (w 0x110459a454d8992 0x112c24c8466966b 0x2f5637f886697a7 0x15ca5ebc3ef0df9) (w 0x10242bb4bd989ee 0x2f7627f857297b7 0x2f7e07b83350925 0x23ea5f0c34d0755)))))) (q (q (q (q (q (w 0xb241874be38896 0xd54039839897cb 0x269617889a497cf 0x170c2de821b0355) (w 0xe6449e843a97d3 0xe6401183908877 0x2fb615a86bc97d7 0x18ba5f7c19b036d)) (q (w 0x2cec4d58bf1843e 0x2d1e5a38bd49677 0x1fc19184290725 0x2fce26b86ae97ab) (w 0x5525fac453001d 0x149447a4bf7812e 0x1c143484bf98be2 0xfac3184bfb8d02))) (q (q (w 0x2ffe3cd834a97fb 0xfec1bc83db0ae9 0x300e02a811a9803 0x15d2602c3730235) (w 0xe41a34b7596ea 0xc6c3c687da980f 0x79400d8c098bce 0x30360d681c69817)) (q (w 0x303e177819f04f9 0x2c7c608c1a10501 0x304e3bc87750e52 0x30561ec83d50b61) (w 0x7c05b4b7596ea 0x8d4187401f8172 0x305e2ac8488846b 0x16ca5c1c6891705)))) (q (q (q (w 0x1a4c32e86fd0c02 0x48c2df4c198d76 0x1a0436c81238b7a 0x307616286b89837) (w 0x14c260fc3ef06c5 0x28ea298c537074e 0x10342ba45378e4e 0x308608281a29477)) (q (w 0x1c72611c5eb0da9 0xbc4185471d82c2 0x309e20c858e984b 0xbee17d81d305f9) (w 0x3a17ec3ed06cd 0x146c2364c2980ee 0x30b602083629857 0x2b3a617c5df0b45))) (q (q (w 0x17b432d4acf807e 0x30ce30186e49863 0x30d642d85cf10c5 0x231a61bc66d0b3d) (w 0x62c2ce4ab7956e 0x17544324c398bde 0x30f62cc846a9877 0x33e2de80cf0b7d)) (q (w 0x166a61fc5970b39 0xc442ef8c418b2e 0x311652d86bd1887 0x33a623c32508d9) (w 0x1b7a624c6830b2e 0x3fc3964c4b8c12 0xe8c4a28c4d81f6 0xf8c1f24c4f8f42))))) (q (q (q (q (w 0xf96304833707c7 0x2c72628c31108c9 0x12a44b34c538d02 0x31562548c4692cf) (w 0x15ca62bc495125d 0x27aa62cc4eb0a76 0x2dc41874c5b89f6 0x67c5954c5d8592)) (q (w 0x2cae141827f1666 0x127462fc42f0b1d 0x318e2cb867e98c3 0x1b82632c15b0aed) (w 0x18046244a1b9436 0x31a62a0871c98cf 0x161a635c4ad08cd 0x11b2636c42f093a))) (q (q (w 0x10d42c64c6f864e 0x31ce1a785bc98e3 0x1bca63ac6870c4e 0x23aa63bc6870c36) (w 0x155c37c40998132 0xe4a63dc62118f3 0x1a2c2474c7d8652 0x32060f9818e98ff)) (q (w 0x1b5248ac68b1229 0x1d840bf4c838a52 0x321e3518958990b 0x168a644c5971329) (w 0x17dc36a4c8b864a 0x323e3868958991b 0x324624683ed091d 0x2bda629c6ff18a5)))) (q (q (q (w 0xf1c2344c938956 0x8e41864c9588ce 0x326630085b0992f 0xac615882ab0ded) (w 0x1a0464dc7070d21 0x327e12a8668993b 0x237a650c2cb1305 0x14642364ca385e2)) (q (w 0x1224024848c994b 0x1a142258499194f 0x6a41f986309953 0x29fa655c5c30b7a) (w 0x24f4247848b07d2 0x11c34284a30732 0x1c44348493d807e 0x32ac53fc685093e))) (q (q (w 0x11c24f8ad90916 0x32b6342835f0b86 0x1672657c5eb0b39 0x19bc3484cb184e2) (w 0x18408d4c939926 0x1bcc5f886f69967 0x166a65ac68117e3 0x66c4d44cb7864a)) (q (w 0x112c24d89389353 0x32ee20d839a9973 0xd5c2cb81a715a9 0x32fe33a86d2997b) (w 0x33063358675194d 0x3152661c1590615 0x10942c44cc58a3a 0x10941908392998f))))))))) (q (q (q (q (q (q (q (q (w 0x332e3018afe9993 0x124624888790755 0x119a43cc5550b0d 0x17ac5e14ccd889e) (w 0x333e10886569787 0x12423f1c0830fc5 0x1dc08583551992 0x12460fb85fe86ab)) (q (w 0x167a664c44f12dd 0x153c4a84cd18b2e 0x3dc027812699a7 0x335e178830899ab) (w 0x33662a886a909c9 0x31f266dc3250721 0x19d43674c7d8106 0x33761e083c508ca))) (q (q (w 0x171266fc0830725 0x284a670c68b06a6 0xbc413f4a138592 0x404672c25519c7) (w 0x8fc207864299cf 0x33ae2288ca699d3 0x190a676c68318c5 0x24f45f44cef8476)) (q (w 0x114c48a493d955a 0xd4c342893c922b 0xb7c493493d8b2e 0x1a8c16f8acc99e3) (w 0x33d620d865899e7 0x194a67bc3251881 0x5841854cf98c4a 0x33f6310865899f7)))) (q (q (q (w 0x311a67fc3630911 0x13dc22e4c478962 0x24be24d892e9a03 0x166a681c4510919) (w 0x32042cd4d058cf2 0xe6a640c6790b3e 0x177c3224d07885e 0x1c043674d098daa)) (q (w 0x1192685c6a30bd6 0x1c0c47a4d0d8a36 0x14e42c448f58a36 0x2e8e2ab8ba29a1f) (w 0x2e0a688c1f1031d 0x23bc1404b838b2e 0x12341af8bf49a27 0x53a5fac68b0916))) (q (q (w 0x26ba68ac521012e 0x303c14082eb017e 0x8543184d1784fa 0x187c12286529a33) (w 0xd9a68dc6d7139e 0xe441cd83ef0082 0x347e34385bc9a3b 0x34861dd84c90745)) (q (w 0x348e30d86870b89 0x349617a82f71255 0x25da693c4ab0d21 0x16744bbc59b03de) (w 0x249c36786731a53 0xde2695c70b0bd6 0x178420286b7076a 0x34be0b388129a5b))))) (q (q (q (q (w 0x2eee0ea89cf1775 0x34c606d80ef0e59 0x334a699c4f714b5 0xeaa669c50f08a2) (w 0x22ca20cc419084a 0x9fa69ac5cf0baa 0x75269bc10111de 0x1b4c36781f50546)) (q (w 0x1a242288c169a73 0x34ee16686ba982f 0x1682555c3531555 0x2d3c0bf4d3d8bf6) (w 0x1dd43948761020a 0x78c35e4d3f8ef2 0x8841fa862e9a83 0xb346a0826a9a87))) (q (q (w 0xa0401c847a9a8b 0x15044ae4d47820a 0x139c4c1495d85e2 0x2f8e24b8be29a93) (w 0x253a6a5c7950fc1 0x245c23c494f8e1e 0x353628d892e922f 0x25ba6a7c18b13c1)) (q (w 0x29da6a8c44b092e 0x1b526a9c61b0d0e 0xc3c27385df056a 0x10440b485770c8a) (w 0x165c5c04d55847e 0x355e1db83789703 0x356630085390df1 0x356e37e86750925)))) (q (q (q (w 0x357634a85410dbd 0x1ae26afc4ff0aed 0x3dc2494d618bce 0x35961b5856e9ac7) (w 0x25ba6b3c99d0c2d 0xfbc1b04d698962 0x35b6192846a9ad7 0x344a67ac62119e9)) (q (w 0x186c60d4d6f8202 0x82625b82089ae3 0x308a6b9c70f11cd 0xc44611c45d09ce) (w 0x35de27a8b529aeb 0x1b4a6bcc7011599 0x2340934d7b8a46 0x146c65f8af69afb))) (q (q (w 0xfa42c84cbf895a 0x36061d8850a9aff 0x26fa6c1c54113c9 0x36165c683d50cbe) (w 0xe5a6c3c3f90ae9 0x42448a4d89866a 0x17c4215865a922b 0x5cc21a858e9b17)) (q (w 0x112c24a8af69b1b 0x364628e84669b1f 0x354a248c3cf0921 0x12c46644d538e02) (w 0x245625289149b27 0x2c2a3ebc4a90fad 0x1a1c5e44b0b8e12 0x33e34180ce9793)))))) (q (q (q (q (q (w 0x1f8a66ec3c319b9 0x1c0467947e3896e 0x34560b88d1499e7 0x2d1a6cac51311d1) (w 0x12941aa4b478d46 0x2cee3448b3a86ab 0x2f92589c66b1625 0x151c1f24be5846e)) (q (w 0x2e5e3438b9687cb 0x157e2af83a90ac5 0x158e2e0866d0b89 0x2e9a2e0c6ff168d) (w 0x150446345c58a02 0xf961fe83e4968f 0x2e9e27484f50745 0x33c25a5c0dd1695))) (q (q (w 0x19d461e4cf18a46 0x14a436986d716fa 0x2b2c61a4c3d85be 0x365e3d28668986b) (w 0x6e26ccc77b0f49 0x26aa6cdc19d00a6 0x1c246384d9d8e06 0x936126865a98e3)) (q (w 0x24ca6cfc1011199 0x19426d0c6a50a2e 0x1eb43ed4da3871e 0x36961e486d68fb7) (w 0x16746d3c3c714dd 0x111c07d847a9b53 0xa6413e4dab8676 0x29442d94dad852e)))) (q (q (q (w 0x36be10081ff14a3 0x2c3a6d8c33b0b61 0x11dc1bc8b0f887a 0x17cc16e86d69b67) (w 0x15542508d8c9b6b 0x36e61a089ac9b6f 0x36ee3bb87bb0a95 0x36f634484510925)) (q (w 0x19341d184ef08b9 0x96c1404dbf8e5a 0x28dc22e4dc18206 0x6c5d54dc38a02) (w 0x18625d5c45d0d76 0x1ce40784dc5840e 0xf5c1bf4dc78e3e 0x6026e4c33713b2))) (q (q (w 0x1d740c04dcb83b2 0x373e374884a9b9b 0x1bae37586e70cfd 0x26aa6bfcd7f0b15) (w 0x4146e34dd18dfe 0x124a6e9c1010206 0x16326eac6890aaa 0x312a6ebc42b0a42)) (q (w 0x7745974c4b8cbe 0x11226ecc63d0c86 0xb2435d4449899a 0x8d60b182349bb7) (w 0x9fc13e8035020d 0x11c025848a9bbb 0xf4020848a9bbf 0x1a2c1a98ab09bc3))))) (q (q (q (q (w 0x1a6c2a286de9bc7 0x379e47686e09bcb 0x24aa6f4c79b0691 0xeaa6f5c5450a8e) (w 0x1b3a6f6c42d0842 0x19e42354def8bf2 0x15d41d885729be3 0x1a1438586909be7)) (q (w 0x226438588949beb 0x37e607b84789bef 0x37ee394876d0345 0x36046fec79d0f69) (w 0x380626985609bff 0x380e4408c89113d 0x26fc1ee833d1451 0x1c7c3984a29918e))) (q (q (w 0x3742703c06b1c0b 0x102c3214e098d02 0x38362a086e49c17 0x383e34086831171) (w 0x38462f884270ca1 0xc2c18782eb175d 0xfec19b83789c27 0x2f760b08bdc9c2b)) (q (w 0x16ca70bc40b13a9 0x66c70cc2810cca 0x67c17b89cc9c37 0x387e2f5865a9c3b) (w 0x3a6d2c3c71b49 0x37c4194e21810a 0x7dc0fa81549c47 0x42c6f081269c4b)))) (q (q (q (w 0x377c6f089129c4f 0x1ec428349138216 0xd8c2454ddf8ee6 0x645324e2997ea) (w 0xf5c31e4a6584d6 0x11da715c6090dbe 0x1e92716c547066e 0x38be19d833d1a62)) (q (w 0x38c60e781d305c5 0x69c719c35f0b85 0x12944b84e358d16 0x38de05f8dc692e3) (w 0x38e629f853b0f41 0x26b271dc2010c29 0x3ac06c8e3d8626 0xcf419b843f08ba))) (q (q (w 0xc9c258846c9c7f 0x2b060c88ac0864f 0x390612a810104fd 0x16f2721c04106c1) (w 0xd22722c5bf0096 0x1e82723c7a10f2a 0x66c4e64e498f46 0x39362f1892a9c97)) (q (w 0xa0a727c19b0375 0x1a1c37a4e518dba 0x395619a85629ca7 0x37a272bc05f0375) (w 0x199c5194de98e5a 0x27d42ce4e598502 0x396e3d1866893eb 0x269272ec10308f1))))))) (q (q (q (q (q (q (w 0x49a72fc5410202 0x255413e4e6182da 0x40459f8a329cc7 0x127c25a8360967f) (w 0x399e177892a9ccb 0x1dea734c4750505 0x231a735c2b70582 0x2241cc4e6d91a2)) (q (w 0x39c60b3830c9cdf 0x39ce0cd8b6b1321 0x2ada737c4a51cdd 0x38140344ab78676) (w 0xd140828ac89c0b 0x39d63b087749593 0x39de34b84ef0d6d 0x2dae0cd8b6b04f9))) (q (q (w 0xa0a73cc5391cc5 0x1940de4e7b8336 0x123c61681269cfb 0x39cc7348e62985b) (w 0xd8a734c19b05e2 0x5dc1354e7f8096 0x3a0e303892a9d03 0x1ae2742c269061d)) (q (w 0xbc43724e878d2a 0x3a2e1788cca9d13 0x36c2746c4eb1569 0x1572747c8c70cc6) (w 0x1141b1455d8816 0x3a4e0698c129d23 0x5dc2d04e9581c6 0x3a6658f87749d2f)))) (q (q (q (w 0x9aa74dc0d31359 0x96413e4e9d84ae 0x150c30686de9d3f 0x1cb43c7831c9d43) (w 0x3a962778bb89d47 0x1e0220bc7a9082d 0x1e06120805b00aa 0x11da3d4c2ed173d)) (q (w 0x1622753c3d51896 0x6643914ea98862 0x1a2c5c04eab8eea 0x3ab611d83089703) (w 0x1ada757c4470e45 0x2c8a758c6970992 0x3ace2b9857509d6 0x3ad634c82bd0d71))) (q (q (w 0xc2275bc1db1255 0x18f275cc2c9046e 0x3af63218ebb83ba 0x27e239ac7350ee9) (w 0x13d42bb4ebf82ce 0xcc0188e589d83 0x1dc43b44ec38202 0x3b1e1d886449d8b)) (q (w 0x178435b83b10c79 0xf5c1ed83789d93 0x68a766c3111d97 0xbb43bc4ec59d8a) (w 0x237a768c2f31d9f 0x10fc6e14ed39576 0x3b5e34e88de9dab 0x16ca76cc1910505))))) (q (q (q (q (w 0x66c6e04edb8cba 0x3b7e0cd8ab69dbb 0x1c8a5edc4fb17b5 0xbac3ba4ee1820a) (w 0x321664287749dc7 0x16ca772c1a11591 0x9aa773c2030416 0xc24774c9cd0362)) (q (w 0x1d1e3a38ddc9dd7 0x325a776c1e50c89 0x12946be4eef82d2 0x3bce07787229de3) (w 0xd2401980390375 0xf841eb86429deb 0x3be601b8e369def 0x3bee21f88cd08ee))) (q (q (w 0xc2277ec01d0379 0x1cb209fc30d027e 0x1c0c58e4eff820a 0x3c0e326845c9e03) (w 0x1cb4782c34508f5 0x13245dc4f07989a 0x3c263c783a30636 0xd140dd802f14e9)) (q (w 0x321c45c4f0b833a 0x3c364548839116e 0x2af2787c6170b65 0x151c23b8f1187ba) (w 0x1e743da85089e27 0x3c561d085088f6b 0x151c78bce3b173d 0x1dd278cc7751da2)))) (q (q (q (w 0x2eb278bc7e11e2e 0x13a43d04f1b89de 0x11dc6f9857307aa 0x2caa78ec43f0aea) (w 0x14841d54f1f85de 0x6e2791c5111e43 0x1ec42844f258072 0x33c63878cf09e4f)) (q (w 0x2132794c8b1117e 0x3cae4158f29123e 0x3cae79582df1055 0x35863ea86991ac1) (w 0x3cb627787731256 0x170a797c6990d71 0x3cb47934f318cd6 0xedc22e4f278ee6))) (q (q (w 0x3cce1d785769e5b 0x1b8279ac5ad0cd1 0x1a8c4204f3785e2 0x3ce649388e705be) (w 0x37a279dc6a10cd1 0xa0c0cc83a30626 0xf6c2a282f11cd2 0xa4a79ec43f08f6)) (q (w 0x3d060888f3f8d1a 0x66c7278dcb0371 0x3d0e3948de90eca 0x3ca64628f291081) (w 0x6ea7a2c5450745 0x6f27a3c1b91b96 0xdbc3264f4983be 0x16bc1414f4b802e)))))) (q (q (q (q (q (w 0x152c1788f4d9bce 0xf6c3908de90f76 0x3d4611f86449e9f 0xe8a7a9c6611b85) (w 0x15142a386951daa 0x3d5e1d7864c9eab 0x321a7acc1670aed 0x20a440888270e06)) (q (w 0xe42643c817103e 0x15441d54f5b885e 0x21dc38189069ebb 0x3d7e439887b10fa) (w 0x3c9a7b0c181036d 0x3c9e277892b0576 0x1932797c2bb1e5d 0x3d2c19d819b1372))) (q (q (w 0xc5c19b89ac9373 0x2b562cb8ad49ec7 0x3bf27b2c29b0cd1 0x10cc1ca4efd802e) (w 0x223440788bf0112 0x3da656a88b29ecf 0x391a7b5cd23116d 0x140c4d64f6d87ba)) (q (w 0x2e527b7c0eb09e2 0x640de4b958026 0x270471d4f718026 0x3bec7b8823b045e) (w 0x398c1ee82071ede 0x2fc73482f10dca 0x233421f8477006e 0xe027b9cf4116fe)))) (q (q (q (w 0x211a7bac337082e 0x5bc42887090412 0x22a469188aa8413 0x14042778f750412) (w 0x204c42b882b10aa 0x8ec0c8819b1e56 0x647b881b90472 0x116c2738efb0026)) (q (w 0x348e21f8477066a 0x1ca40a181411c25 0x5cc3fd4f7581d6 0x3dbc1a087a49eef) (w 0xbac13b86a10cd2 0x50c0a0843f060e 0x1ca4396850509e2 0xc1e01b80bf01d6))) (q (q (w 0x11dc01b80bf1ee9 0x3dcc69188cd087e 0x1c0449944f19e82 0x3dce35188111046) (w 0x9942784f759052 0xbc45d7813e9ef3 0x38dc05f872916fe 0xdc7bc845d0036)) (q (w 0x994466843f08ee 0x89c3ba4f799e82 0x3d8c13d894c844f 0x1ca43b283131e8e) (w 0x233421f8477006e 0xf7434d83a2929b 0xa3a7bdc6e50dc6 0x3de67bc8f7d8d1a))))) (q (q (q (q (w 0x25327bfc4b71eb5 0x253621f847706de 0x3d5a7c0c60b0dc9 0x13e422e856f129a) (w 0x10fc23b80371c6e 0x38ea4a6c8cd017e 0x1dec3cf82330fce 0x1b8c7bd83dd0d3a)) (q (w 0x9ec0cd84f50dca 0x6e422e8b3516c2 0x4c00d80191ee2 0x11dc4668f41129a) (w 0x1b8a4a6cf79087e 0x37a27c1c69d052e 0xf7430a84f50aba 0x27343728f7b0326))) (q (q (w 0x34c43f482f11c96 0xdc4a6810301de 0x3de4466843f08ee 0x6ec1038640929b) (w 0x165c68f46418452 0xcec7244f798c36 0x1e7c79d4e49866e 0x17a27bdc3371c92)) (q (w 0x13bc3d04f858776 0x8c41134f878a02 0x220c2918830844f 0x3e262f585a28463) (w 0x89c0fe8e050371 0x3a727c5c7230eea 0x13c47af4e9d857a 0x3c52278c94d09ce)))) (q (q (q (w 0x6cc1c04f15873a 0x142417583b1139a 0x38bc33484cb0f5e 0x116c3dc8255087e) (w 0x6dc0c987748a13 0x64c102820c9ebf 0x1a7c69f8baf05de 0x117433483131ec6)) (q (w 0xcec30985091c5e 0x1fa4394843f066e 0x5e412a80ed0e5a 0x3e3e0cd8d169f1b) (w 0x3c0e1ce8f151e05 0x20aa7c8c6cd0b41 0x2c927c9c8550a46 0x8ec22e830906de))) (q (q (w 0x10fc7c682690a12 0x41407680ef0e5a 0x2ebc7af45098206 0x95413582c1056e) (w 0x1af479683a2964b 0x9a42848f1b1f0e 0x1c8c396843f164a 0x40c08280ef0e52)) (q (w 0x6cc4e64509866e 0x1cb43dc8f029e5b 0x9540bc8f8e9e07 0x10fc0768f031bd2) (w 0x76c6d68f8a9ebf 0x66c7af81b704d6 0x10fc12a8f031bd2 0xbbc3ba4f5f81da)))))))) (q (q (q (q (q (q (q (w 0x8e43348309053e 0x384c7c7816b0b2a 0x95459282c502f2 0xedc35e4f8b8eae) (w 0x3e1c6df845d1f1b 0x10fc7c54f958e46 0x3d7c07687230e52 0x40c7a080ef0a12)) (q (w 0x241c4284509820a 0x165c427490790aa 0x3e427afcacd1f22 0x3dbc22e4f918b2e) (w 0x5127cbc1bd06de 0x3d0c0978e0502ba 0x1174326839d073e 0x1c8c3a6843f060e))) (q (q (w 0xc22097c1050206 0xdbc7a3874d84f6 0x6040ef8f6f08ba 0x3e5e39487651f2e) (w 0x19a45d7869f1ec5 0xdbc1898f4704f2 0x1d9411d84f108ba 0x1ca419d85951f2e)) (q (w 0x25342848efb066e 0x2334081810508ee 0x4ba34fc43f1e82 0x6dc3ba83b903be) (w 0x9ec17782eb0c9a 0x10fc183813f08ba 0x11dc08281030e46 0x4be4668efb087e)))) (q (q (q (w 0x3d0c22e839d0c99 0x8e411d8e0509e2 0x1a7c09781050206 0x233421f84770a12) (w 0x512097cf41129a 0x9646d6827d053a 0x66c70280a9044e 0xe741dc8de91e86)) (q (w 0x2a6391845b0c9a 0x10fc78d86970279 0xb447b0413d8a0a 0xe7477a8f950336) (w 0x4f471f864d0152 0x3bec097850508ba 0x253421f84770a12 0x1ca43b2872d0f36))) (q (q (w 0x23340828f410206 0x4be33086b68153 0x3ac7a08d231089 0x1424054801b08ba) (w 0x10fc4a688cd08ee 0x4f66b2845c8153 0x4f419b8d31174d 0x10fc4668477006e)) (q (w 0x6ec134874c827b 0x3c740b48e05164a 0x2fc07787290e46 0x233421f8477006e) (w 0xadc1818ee8828b 0x1c8c5d78f1d04ae 0xdc05f80ef0e52 0x23340a2843f08ee))))) (q (q (q (q (w 0x4f67a080a9027a 0x21f443d8d0b10ed 0x19a414d8e12828b 0x3dec724879f0ada) (w 0x3da2113c3370702 0x3cc46ba429d9a16 0x22fc7b382df0b2e 0x3dd414e88411172)) (q (w 0x23147b588bc853b 0x9e40cd8227053a 0x8ec0c88335028a 0x6f40dc84770472) (w 0x233477d80130032 0x139c4a68f41087e 0x13e427b84f509d2 0x89e09e845b0152))) (q (q (w 0x3d0c2b8815f1c09 0x3594326839d075e 0x11dc00d80371df6 0x10fc46680bf08ba) (w 0x89c09e80a91e82 0x1c0c38088aa8153 0x89e3808850827b 0xa76189833d1ec5)) (q (w 0x2c0c4d582a31259 0x3e242cd81ef0cda 0x1c043518acd0bd6 0xc1e25b8c5e83df) (w 0x6e2278c0331e49 0x13c423d8035005e 0xc2c11c816a89e3 0x5e41348ed10612)))) (q (q (q (w 0x15b61db86448a13 0x15c63da83bb1d8d 0x15c2012c0251a21 0xe8a2b8cef70992) (w 0x2cba2b6cb230ada 0xc3c2b58645076e 0x34c4278817904d2 0x10fc11d8ef70ada)) (q (w 0x9a4278469f8a76 0x2e9c2b48d31061e 0x8ec77b869f08ba 0x40c23d469f887e) (w 0xbac796837e8e9b 0x1ebc1ed83d71e06 0x142426787c50a96 0x5e47c787a50cd2))) (q (q (w 0x1ca469880ed164a 0x36c38f87530e46 0x3bc21f82551a8e 0x19a414f87ae8a13) (w 0x9544e685b70f4a 0x392c36e85b6853f 0x1b6c6cb494d8336 0x3d0428480a89a23)) (q (w 0x9ec0d883088a13 0xd24309847b053e 0x2c940bc82691f1e 0x1fa43cd87290d3e) (w 0x1174189853b0a82 0x38e4698853f174e 0x351c07780db0e46 0x394a309c43f04aa)))))) (q (q (q (q (q (w 0x184c284469f8c36 0x3bdc2f345098152 0x2ebc0ca46138746 0x27543cf892b00ae) (w 0x1f541128726832b 0xbc01a85e70376 0xf5c1f0847b19de 0x184a0cac19507b6)) (q (w 0x3c6c6a286bd076e 0x1f741628b73175e 0x2c9626786688c27 0x1a1c2cb861b0b7d) (w 0x1af41db81949a47 0x65621f8b731e36 0x359619e805706f9 0x1ae42f387a30fb1))) (q (q (w 0x13dc7c54d758cd2 0x36c391872901da 0x3bc21f82551a8e 0x365c309845c9b2f) (w 0x3d0406d8d310e52 0x351c07785090152 0x1d92284c43f04aa 0xdfc7a3831b0f1a)) (q (w 0xf5c23d802f006a 0x11ea309c00107b6 0xcf402b8f47006a 0x184c3cf89d50eca) (w 0x140c2b846138002 0x38fe1f786509b2f 0x3dba724c6730b35 0x1b6c3344ec781b2)))) (q (q (q (w 0x1a1c3148d9c9dd3 0x1b4c47388b3136e 0x239c4554efb8d46 0x3bee351813d1df6) (w 0x165c781c5eb0b35 0x3c9677d88b9117e 0x2ae4792823b1ded 0x3c9629c83db07c2)) (q (w 0x3ba4598c1031661 0x5c0dc4ee984b6 0x3cb66e0872d003a 0x8ec7b8813f1b8d) (w 0x6c14e8de89e63 0x3d8600983809e87 0x3d1a7b1cd231179 0x3da60cc8f678066))) (q (q (w 0x4140cc8f6708f5 0x63a3afc75f0e42 0x14244224f678bf2 0x3dbe11d86449ed7) (w 0x3dd61b58ae11df6 0x3cb43c8819b0691 0xc6c3b387891ed2 0x3dd23c8c39f1e12)) (q (w 0x3c2635186cf0bbe 0x3d7c1398f911165 0x2ebc79881bd02ee 0x3d1c129825904ea) (w 0x1ca43d2875d0cd2 0x6c188872d0e3e 0x20aa796c7030d46 0x25647848f2d01b2))))) (q (q (q (q (w 0x2b8419e86a30e06 0x3a5a784c36f087e 0x8ec32281bd0bbe 0x3a5c78188be9d2f) (w 0x213274bc8b90b2e 0x2b841b78e971e12 0x10fc23a879106d6 0x133c00d83110a72)) (q (w 0x19a413b8f308f23 0x9de05f87a51df6 0x18043328b770df1 0x3a5e0cd8ab90b6a) (w 0x1b342d0866d0fe9 0x6dc0bb827305ae 0x94c12c8279175e 0x3a5c3d282770cd2))) (q (q (w 0x1ca439683110e06 0x6da781c01b017e 0x8ec7c7864503c6 0x3d1c09e866506ee) (w 0x6c0cd8e970b6a 0x2ebc4d085a09e13 0x165c12c82790bee 0x9dc45486690a5e)) (q (w 0x11647818f090f4a 0x1cb418880a90a72 0x14246e9813b0e52 0x41405f871f0eba) (w 0x6c7a0843f08f6 0x2fc082864d10ae 0x131c267879108f6 0x2a47a0843f073e)))) (q (q (q (w 0xd2213bc01b0a12 0x11ec0cd8dbb0626 0x1e5c00281031b82 0x152c3dd87bf0ebe) (w 0x1424054843f04ee 0x143c1d542778036 0x3c9442687918a3e 0x2a4188827707a6)) (q (w 0x365c6dd42779ed6 0x3c3a3cbc4c90476 0xa04141866505de 0x140c79449a18336) (w 0x1e5c4d08efb1b76 0x11d42a587bf0f9a 0x1324273853907b6 0x1d7c0758f2a9343))) (q (q (w 0x139c2a587970f76 0x268423d80bf0992 0x215a3cbc43f08ba 0xf8455c8cef1df6) (w 0x139c4d0879707ae 0x14e421f827708ba 0x9de7b580a90a12 0x3cf414181990e59)) (q (w 0x3c623cbc2f11662 0x1ca409f8225045e 0x4146e98f310e46 0x6c3af87df0f2e) (w 0x39a41788b31087e 0x3dc411787708f2f 0x3b1c30a8dc70fbe 0x9640cc81931e62))))))) (q (q (q (q (q (q (w 0xbc413f82831bce 0x50c0a0830a9343 0x1d640b5830a9b2f 0x19a434e81cd05a6) (w 0x8e413c8f170f46 0x3dc40dc8225045e 0x365c6e980130032 0x11744d081051e62)) (q (w 0xbc45988e690f2e 0x348a34ec43f0a8e 0x9dc42a47598322 0x3d0405485090d3a) (w 0x21d447f8c4084ef 0x6bc35882768d3b 0x191410086189343 0x2e540784efb8c7a))) (q (q (w 0x3ccc1d14f039b82 0x6c6e3872d02c2 0x15dc1818ef49e13 0x11ec14183af0626) (w 0x3c2408281990c26 0x142421f875f0f26 0x2a429d853f1e82 0x6c22d89a1035e)) (q (w 0x1e9c3e386689deb 0xd241898f7a8f8f 0x11ec17587c70f26 0x1408180c11662) (w 0x14fc358843f1dea 0x2a44d0853b0a82 0x9647b247c7835e 0xc3413a86689deb)))) (q (q (q (w 0x3c0c77a8baf0d42 0x1e7c3a085951c26 0x13e42b484f5174e 0x142421f87c708ba) (w 0x150429d853f1e82 0x6bc05486b11342 0xebc1bb864c8f8f 0x1d7422e85771e8e)) (q (w 0x371c38f84f902c2 0x66c6e08ac9172a 0x142421f89a10f8e 0x6021bbc1af1e82) (w 0x6023e3c73d0ec6 0x8a4322418183c6 0x38ea4d0c63d0c32 0x3dc46f586e10466))) (q (q (w 0x19a46e3825904ea 0x6640c987e71dd2 0x1d04781879f0f46 0x1a5428285011f0e) (w 0x3d04284843f1eaa 0x2b260d780a90992 0x1d0457080bf01e1 0x3ba600d83a313aa)) (q (w 0x13c478587631b95 0x10fc0788dc70e7a 0x1cf60d78f410a12 0x184c14e89b91c8d) (w 0x6bc28480a9087e 0x3c2462e8194853b 0x142406c81610596 0x2a429d853f1e82))))) (q (q (q (q (w 0x340400d81af09ee 0x3b7439e4195887e 0xa0c0cc8f088e7b 0x60435e47639662) (w 0x2ebc1b782c9037a 0x1e7c4ea892b0ec2 0x2dcc29d853f1c72 0x15dc18086bc9373)) (q (w 0xbbc4dc83af076e 0x6546e9847b0ec6 0x14ec27b8d010036 0x1424054843f0a7e) (w 0x3c20cac1af1e82 0x13c600284f10f8e 0x1f1e23d83db1b75 0x4fc4dcc27b036d))) (q (q (w 0x11ec3ae8baf0302 0x351c1ed871f0e52 0x1af43dd86610a96 0xb2c3af8f1b0d76) (w 0x3640758505057e 0x6bc28480a9087e 0x2c942a5475f832a 0x7343ba87bf0f46)) (q (w 0x371c0608dc10326 0x374c23d83db09e2 0x1af41db8dba89e3 0x65427882c91e36) (w 0x11ec1ed873d16e6 0x142422e801b1ba6 0x2a421f8f410ebe 0x374c3e344f1835e)))) (q (q (q (w 0x1d7c0ca8509087e 0x14040d780a90992 0x396c3ba47a389e2 0x2eba359c2bb0d66) (w 0xc2c34c816b0eb6 0x9e413d86b31aea 0x66c79383db08f6 0x89411782390476)) (q (w 0x14043d18f71172a 0x2a421f875f09e2 0x6560ca81af1e82 0x1e5c7348ac908b9) (w 0x3d0421f81950a8e 0x6560d785090152 0x1de213cc16b061d 0xc3416484f185de))) (q (q (w 0x3c22359cbaf1c26 0x11741d780d90c26 0x10fc0b084f90aee 0x14ec29f8f410a12) (w 0x6bc0ca82770152 0xa740608f7a8c27 0xbac23d854113aa 0x184c00d8dd30ec6)) (q (w 0x14ec29f843f08ba 0x3d0428482770152 0x347a14ec1af032a 0xedc7b788bd0c36) (w 0xcd42cb829d075e 0x374c39e847b116e 0x142421f845d0036 0x2a413b8541118a)))))) (q (q (q (q (q (w 0x184c0ca8377035e 0x22dc6ec8f62853b 0x23140c8819b1b8a 0x1d04781879f0fce) (w 0xa742b384f5174e 0x14fc2a0853b0c26 0x2a41bb819504ee 0x2a60d78f410a12)) (q (w 0x65601a802f0375 0x34c413bc2551a8d 0xdde0468d06853b 0x14262bb8d771c2d) (w 0x2992309c0a91085 0x7642b6473d9a8a 0x9dc1358d3114ca 0x36c054843f04aa))) (q (q (w 0x6142f785a28eb7 0x177c5f682728ebf 0x1d8e2cf85a30cf6 0x16540cf86070b6d) (w 0xe7c2a547979c5e 0x9743fa47a3873a 0x24b437e47c78ce2 0xa72496c67704ba)) (q (w 0x3b0c391429d887e 0x205c06a8b1f0236 0x4145b64ac9853a 0xbbc598830d0e46) (w 0x2fb662e8778964b 0x15ac71c8ac90745 0x6c29d853f075e 0x36c12a873c9593)))) (q (q (q (w 0x205c39ec2c504ee 0x2a45648f59104e 0x2752564c43f08ba 0x2dcc5f64d0195c2) (w 0x21a46bacb2517db 0xbbc77481a29b97 0x3c40028b311b82 0x14fc71c873b0ed6)) (q (w 0x385e0b0801b0a76 0xc2a717c0930055 0x396e5f6830f03fe 0xa745928bed10f5) (w 0x2c9621f845d0036 0x1af25f6c29d1c2d 0xc044764edd858a 0x374c774ced50d7a))) (q (q (w 0x11741db801b10f6 0x3b7442a4ef5887e 0x385c6e54ef59dea 0x14ec29f8e390f3e) (w 0x374c4764dcb8036 0x15dc35e81610602 0x372c1d783b71daa 0x6c132828510d2)) (q (w 0x372e088843f08ba 0xe8c3cf8bed1649 0x44429d853f1c72 0x2a421f845d1b96) (w 0x15dc0b08ef4964b 0x11ea5f6c3af076e 0x313408d872d0066 0x3bd621f816701aa))))) (q (q (q (q (w 0x3bd44138e171ae9 0x14fc71c83a30f3e 0x10fc22e801b0a76 0x11741db8ee89c2f) (w 0x19841354ee9887e 0x5846e98ee89e07 0xebc7ac8577104e 0x2a41328dcb1c2e)) (q (w 0x372e21f845d0036 0x2b266e58b251591 0xa742b683050eb5 0x372c5f68ac88adb) (w 0xe8a3adc43f08ba 0x6c7ac8ef5075e 0xc6a564c43f08ba 0x396c0ae80671b92))) (q (q (w 0x1c7c394878f0e62 0x374c08282cb0e5a 0x2eac78f8de8964b 0x2dcc22e8ec306de) (w 0xdbe21f847b1bb6 0x40408d8ec31e95 0xbbc1414bed9466 0x371c39c80390e4e)) (q (w 0x16b46cc4dcb81e2 0x2cc46e0866905de 0x1f046ba4d998182 0x374c2a58ee90f7a) (w 0xe7400d86bd0596 0x10fc22e83b7073e 0x28cc05f8b248f83 0x6c05483db08f6)))) (q (q (q (w 0x190a592c43f08ba 0x81c6f485e706d6 0x1c8c5d58b2b0fb2 0xc0418282830072) (w 0x36646e5836f0236 0x376c1658dd308f6 0x36ec2678eb11e36 0x6c132875b164a)) (q (w 0xdbe5b9843f08ba 0x167a3ecc2850c25 0xdba592c2730cf6 0xdbe132875b0f82) (w 0x1f0620c808b0729 0x222c19d8cd1116d 0x58c40681870f82 0xc446dd84c717da))) (q (q (w 0x3543ad88af08ba 0x209c51983db066a 0xdbc0548869050a 0xd147a747c1887e) (w 0x61c2cf8597116e 0x4043e0839f0626 0xa1441380d51466 0xc4400d836f10d2)) (q (w 0x1d6c054843f08ba 0x1984392826a86df 0x1cf2392c5df0d76 0x2a4422873d887e) (w 0x12dc6be47c186de 0x29940ec8308901b 0x67c2ca4b2b84d6 0xb0435087750cd2)))))))))) (q (q (q (w 0xa7c13d8b2b056e 0x36ec1ed83e108f6 0x1ca439180a9087e 0xa7e3e282550f46) (w 0xbbc5d5c5ad0345 0x2fb623a827f0502 0x16dc0b58b0d0c2d 0x7640f1827b061e)) (q (w 0x9541358a651656 0xadc1608778961b 0x16546078b0d1aeb 0x11ec07b880d1116) (w 0xe84267866917da 0x5bc3ab876d053e 0x20fc3f487230e52 0xa7413b8255104e))) (q (q (w 0x22bc07380ed01b6 0x2a43e0886910f6 0xdbc22e801b0eb6 0x2343f7429f887e) (w 0x14ec564436f896e 0x58c3fc475b8a7e 0x61c16f8b248f83 0x20aa592c8371593)) (q (w 0x1a8c592870312b2 0xc44070875b053e 0x21023adc43f08ba 0x384188875b1592) (w 0xa7c21f881308ba 0x75b9e7e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(15,7674638256168252850309),(18,98967322140813),(76,66498963782546637051805829),(84,544992735355641897),(101,12081062043),(103,1121527164602957921),(122,3099287206958198734852),(145,9187586565073077551230),(146,1144030862040801305),(151,68726725247027),(152,8117414171977022857356),(153,9224371956933029240979),(158,1157565308946219104),(159,4161142813),(162,8117378109642684366900),(165,39881383643390443131807643919503704200),(168,8744680027829260558468),(192,1315111018065862660),(202,468400752277250055),(218,8523833382),(226,16711360564),(230,220455974060076),(247,1148557009375445188),(258,3355828239),(260,77077323026144019138609224),(275,141304359002224),(280,9335047906772287815708),(282,32988368936977),(294,9445818463005818855569),(310,10133848102),(315,47834259169287),(316,87046201057357820613296144),(334,224855967047733),(335,623959865427730011800096923733),(342,954878033391034500),(343,118211795779737),(344,9445881518899099820187),(351,68725651234845),(361,37478951172067865758367772),(371,815249949046530182),(381,2080959),(382,1035950524204638342),(387,77380144799411770624311449),(403,990909029500002437),(426,1013428127148482695),(439,8892344063958369771673),(443,72846082639502610659614873),(465,224306412503116),(497,38387453479846891496267846),(498,572019280922140745),(523,33853465129440271045066768),(524,123709689569481),(541,594278926672802243065335120008),(545,3136320334185749331972),(548,14757823148216879308818),(577,436895898602676292),(581,999917878962077846),(584,138554573168781),(622,1157563659545469103),(623,1153058410315129033),(625,9076816018191838306482),(632,222105577144364),(644,2292152473388874769597962473701380),(664,1135030266232471708),(667,4132561606655657492524),(678,12913288357382778961998),(686,4685981954812607651913),(687,139653010940118),(689,130857387475110),(694,164715443044785464604414221782382641848353),(696,307043285734533586578026397724),(714,27112816739),(732,140754200355032),(736,1148557009912176828),(738,68725181653069),(777,756671264831758421),(800,34156139369251540314693640),(806,2804229396311381688324),(846,7231934393004308873268),(847,9445881521099398504638),(848,14905536733288342437946),(857,1819522972827066400),(863,8117414157133615865989),(884,139644487065687),(885,9482775003198496850098),(892,1153061708313116862),(893,108313439240333),(910,53332622876701),(911,213856219611140),(912,216055242866692),(913,218254266122244),(914,7231686686777123766325),(915,213858904293420),(916,222652312633348),(917,131954817900625),(918,224851335888900),(919,1751914000486121476),(922,145689183371308),(923,3350793),(925,3252501),(926,4612100397427566485544),(927,3318037),(928,3350805),(930,3252503),(931,25994192743172843956649988),(932,3318039),(933,3350807),(934,47834259308563),(936,3318043),(940,140203907670055),(941,3671492510118523000691272754847829),(943,132504305901737),(944,3252517),(945,882805043773808732),(947,3350821),(949,3252519),(951,3350823),(952,216057927548972),(953,213861052039244),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(958,167679415926828),(960,18610672678221916912980718385530798089),(962,468430992672219143),(963,508946894631018513),(965,3252549),(966,3318085),(968,139103322218702),(970,3252551),(971,8194373285759877504383671480000559),(972,3318087),(974,220458121805900),(975,222657145061452),(976,217709342736460),(977,1576329145255452749),(978,27381252195),(979,26374619235),(980,8523726907),(982,3318097),(983,15053110685878018850874),(986,37480242601799905253621788),(987,3318109),(992,702640708921819161),(993,4422080338314117699579800034803847),(995,9445881522747390468275),(996,3219821),(997,3252585),(998,3285359),(1000,138548934582325),(1003,1085491219550249096),(1004,6678410471953278885973),(1005,2990417),(1009,1085491218744549509),(1010,633901773564526875850967425180),(1013,1153054011731747021),(1014,140202833862860),(1015,8892344072204908544136),(1016,8486403092793753395252),(1017,9445881516151260635312),(1018,9445881522749001416890),(1022,120960776315013),(1024,103366241058867),(1030,8301940149613870915734),(1068,7674552683927042113669),(1075,1153061709319864508),(1079,92370185085062),(1080,124258572869796),(1084,77380661308244735987212496),(1123,463922444504809545),(1124,463924093772251215),(1125,69827377741886),(1126,51682885672982),(1127,563009333223923780),(1128,69825297276990),(1129,110511187443849),(1130,13825794191),(1131,9408812373322977894598),(1132,468430990793293846),(1133,463922444504735766),(1134,130857387319462),(1135,572024230469492798),(1136,116011094679721),(1137,14647106647829904506884),(1138,1153061708313116883),(1139,1153060609606951132),(1140,1153060609002799323),(1141,8117549265122436989068),(1142,8254898198),(1143,51682885394454),(1144,9445872506202152960213),(1145,4161183766),(1146,1148557009039925461),(1147,9408839395470833500310),(1148,572010484829167686),(1149,972894631594893445),(1150,1148557009912430812),(1151,1067452076055724084),(1152,1067469668241768532),(1153,977347095474798616),(1154,977347096280104984),(1155,1153061707104354416),(1156,77379369779402714337116200),(1157,192970331111500),(1158,1153061709319733436),(1159,1148557009912512728),(1160,977365238222078024),(1161,67103352950436192794558599),(1162,1040449724912705683),(1163,572017632124526614),(1164,968384434159108228),(1165,9335025395928628043977),(1166,8523825246),(1167,1148557008301686972),(1168,8006589573650897764380),(1169,5132068656567198261872026636910624),(1170,136905774579798),(1171,1153060609002799292),(1172,11207688242),(1173,3320765255823988736044),(1174,631423777865780787003830722732),(1175,120960709206169),(1176,572008835561603134),(1177,9445872513898734067869),(1178,139105066664108),(1179,12818186272),(1180,1139529467276443805),(1181,121510330744989),(1182,1121523315238314152),(1183,9445872508950931939516),(1184,9445872508949925167261),(1185,76171182090802696644034728),(1186,14647138180724011745284),(1187,8117526769666369167529),(1188,9297843613625530097688),(1189,88521223381088),(1190,38387232159454801003192361),(1191,1139543212849635536),(1192,9335052421375286984858),(1193,77380587521269540660576461),(1194,69825297104947),(1195,139103053660317),(1196,9445872513899069612189),(1197,508960090515800137),(1198,69825498636310),(1199,118207768879236),(1200,84122774044758),(1201,1040445326731427912),(1202,563017030140600349),(1203,1013430876733325513),(1204,119861063303365),(1205,92363875885065),(1206,9371959420870940672028),(1207,118761551708361),(1208,7933005263191407771793),(1209,62126568054816),(1210,69826572001312),(1211,8707881120222623891621),(1212,10805018672),(1213,972891882211803145),(1214,118761551708293),(1215,1153058410315030681),(1216,8707881132868618485957),(1217,69827377725500),(1218,124258841370820),(1219,8855455092055700259016),(1220,1135039063399170237),(1221,8523218976),(1222,1139529467276443853),(1223,8117549295912521187534),(1224,8523235366),(1225,69827377725493),(1226,124259109773476),(1227,117112150016204),(1228,9076816018191502762162),(1229,1144052860663316655),(1230,201766424133708),(1231,33854018585810625662386222),(1232,7423673909982550660257605707481129),(1233,9371909852130196578344),(1234,8523595798),(1235,8523595814),(1236,572013784035156009),(1237,9445881522749001547998),(1238,3320765255821304053764),(1239,2140029502323630850052),(1240,1062973763048087634),(1241,3320792278522472734724),(1242,1135039062660972740),(1243,139100905971886),(1244,3837206520499141902359),(1245,9298240001319292731525),(1246,4026966052),(1247,572010484829143110),(1248,201764276387884),(1249,99517816225964),(1250,139103389196484),(1251,139103389196452),(1252,9335160511064274591891),(1253,108308070047826),(1254,4161183782),(1255,139100905914525),(1256,62126567981073),(1257,122602056810528),(1258,3320765255824928448516),(1259,17593863831559),(1260,51682885673030),(1261,69827377856604),(1262,8523259942),(1263,9335160511064878760114),(1264,139103388934308),(1265,139104127500494),(1266,53332622934041),(1267,141304358969440),(1268,140204578291884),(1269,508960090381426720),(1270,1153054011731607725),(1271,77380144857956366622785709),(1272,11879637126),(1273,109413085282471),(1274,1062973768954380456),(1275,108312969494662),(1276,68723637919776),(1277,118761685950660),(1278,68723033899040),(1279,563003283292422169),(1280,83015275585544),(1281,508946892819054600),(1282,9335174030111373131952),(1283,4169401049959085973512),(1284,4169401049959085973529),(1285,51682885550105),(1286,3557081110),(1287,572010484829044761),(1288,4169292949822187552793),(1289,68727664943149),(1290,508960090515644448),(1291,69823731201487537983512728),(1292,38387896282777701094899756),(1293,38388007008284184792236081),(1294,118761551708253),(1295,98966516178969),(1296,114905475416096),(1297,130300517498972),(1298,13154230309),(1299,10201243701),(1300,172882053839365383047538598453573272616964),(1301,1017903684128571477),(1302,103912238432348),(1303,572019281592918041),(1304,184665178586136593),(1305,47834259308569),(1306,47834460635161),(1307,563017029805252677),(1308,572010484829126688),(1309,436900845800652817),(1310,4132561614353581309996),(1311,1040433780048076967),(1312,12080291865),(1313,12080840789),(1314,1067469673342738564),(1315,131947905556553),(1316,9224480046622017282195),(1317,4169432588350818664516),(1318,436899746758729745),(1319,72541747719786263180804128),(1320,495453140528119846),(1321,436899746289025041),(1322,3837251568591855493145),(1323,103915996954781),(1324,68725651431484),(1325,563000536661000252),(1326,1157565308677881968),(1327,1157562001888608368),(1328,900805693085909017),(1329,1747420847360221188),(1330,18135842874295424141901830),(1331,124258572673188),(1332,3837251556495415623705),(1333,11208220725),(1334,29140279623709),(1335,954875284611965093),(1336,1139532216055480524),(1337,141304224751742),(1338,47834460635158),(1339,9445881522749001547966),(1340,1144000075715485749),(1341,8338883196601329025156),(1342,563017031214342189),(1343,136905372737751),(1344,139103053717710),(1345,117112149426308),(1346,99516876472454),(1347,1108009767241474203),(1348,47833453740057),(1349,124259109470341),(1350,1017930624781140102),(1351,47833453846550),(1352,33854018585804027250196524),(1353,495453140528291910),(1354,8523849822),(1355,69827377766487),(1356,9076811516241478590614),(1357,4649007398023202455628),(1358,1135011022027194523),(1359,32988100558865),(1360,4058752127208035762198),(1361,9664471073),(1362,10469679157),(1363,4169432575156477370376),(1364,572024230469492830),(1365,1108012516356202662),(1366,136904701427878),(1367,74357239914028594649227462),(1368,9076811514592278274246),(1369,1144046262788087982),(1370,38387490413869084560539692),(1371,3837386689776091471910),(1372,495453140528185385),(1373,554003234286264390),(1374,69827377872990),(1375,77380144799411771631329440),(1376,9076870067985173766183),(1377,9076838540034976899143),(1378,118761551593565),(1379,77380144799411771899838671),(1381,1035937873579024425),(1382,1153060609606951100),(1383,1108012517093875847),(1384,572025879736934494),(1385,9445881518900173889726),(1386,140203236311206),(1387,1067447680156934276),(1388,9408852906269715513494),(1389,127008023036070),(1390,3837283095438514528273),(1391,9372026932528314458153),(1392,463918595878494230),(1393,4058752127208035786790),(1394,109407715909714),(1395,8523368653936024158343),(1396,9408852906269715611798),(1397,4685981960860727042096),(1398,9408965512753543889007),(1399,131951059410985),(1400,1139540462862303355),(1401,6494006103054195196039),(1402,1108009767241400443),(1403,1139534415280120018),(1404,132506319429833),(1405,9445746396616224669791),(1406,135255904018630),(1407,69827377872958),(1408,1134992877668343840),(1409,77380661402831873436532908),(1410,1135033560404377661),(1411,1135017067729715261),(1412,1080973869852729385),(1413,9408924968811891458255),(1414,10105127261620873235530162750213320259420939695960372402507352141472088070),(1415,120960573923397),(1416,131400163344446),(1417,9261305965378909757502),(1418,6936791013411459964953),(1419,508960090381426713),(1420,7047444454062500708488),(1421,4169432588350818648072),(1422,9445881522749001416894),(1423,218254736023556),(1424,69825498669118),(1425,1837530776884428881),(1427,31434395815928970195705864),(1428,9445881521099733065823),(1429,18740564052033868079972358),(1430,62126433837088),(1431,4575283472122610548780),(1432,5838979091),(1433,4160954387),(1434,53332421550148),(1435,572010485097168925),(1436,572010485097603104),(1437,633902378470248625024578281678),(1438,1148540514956067020),(1439,47833453936665),(1440,617050326775963684),(1441,1153060607593251003),(1442,468430992672604201),(1443,4685936918815998361673),(1444,9408812373322977894601),(1445,222653050986502),(1446,8523227183),(1447,27490542338055),(1448,1067415241476603984),(1449,508960090381459488),(1450,328785314934104086),(1451,563003285440167968),(1452,120960709206217),(1453,68725651243067),(1454,9408965508355497582782),(1455,69827176046639),(1456,69825296998447),(1457,33853243727977340482420752),(1458,9408979023553701462238),(1459,9408979020803647135934),(1460,1139542110049312935),(1461,468430990793490473),(1462,3288719382),(1463,27491079413798),(1464,68725651152941),(1465,8389361723),(1466,3837386691975785865248),(1467,12818202662),(1468,9445881516150924902576),(1469,307037240588845604125068541956),(1470,9445872497403912167588),(1471,8523595835),(1472,130857387614409),(1473,1148550411634532553),(1474,120960709206212),(1475,12684083232),(1476,1153060609606778989),(1477,3837283095438648746009),(1478,572024229395554336),(1479,69827377455136),(1480,3099287206958534279172),(1481,22542136057863),(1482,57177356419077),(1483,631425591586668718407550746814),(1484,972895727079120967),(1485,14610325770565971460142),(1486,572024229395554366),(1487,69826370846779),(1488,139103053717532),(1489,77380661434359820882550991),(1490,8154420226473410658320),(1491,1837521980522930254),(1492,4132561614353581310013),(1493,88859700516782703827542022),(1494,68725651497020),(1495,222105241526313),(1496,69822209974304),(1497,9408947493957323702462),(1498,9076798001594171441302),(1499,38386863166017186210103340),(1500,50583642480708),(1501,9335115471767049961629),(1502,139105066926284),(1503,999917878961037335),(1504,132505782591689),(1505,1153060609002537147),(1506,77380587633869974691815598),(1507,887266306096152584),(1508,9408961006405741690977),(1509,68727664771101),(1510,68727664812061),(1511,1824027674583752780),(1512,1783495277937418316),(1513,136903963369685),(1514,7969916788280344584325),(1515,77078245480477032680317118),(1516,563003286044188704),(1517,563003284902903825),(1518,68725987065885),(1519,9076798001593969074199),(1520,981902929958609095),(1521,118211795820677),(1522,68727060406304),(1523,7969961828125110313095),(1524,9076838540037124849798),(1525,972891882211819653),(1526,727938667519112289921173618694),(1527,468430989316923428),(1528,633902378359595187678180262094),(1529,1144052860663341242),(1530,8523395679932774531204),(1531,8117490733720645378193),(1532,9445881522748665798861),(1533,140204444623064),(1534,1144046262788169902),(1535,15053002578593220976646),(1536,3837359659931050475552),(1537,328780366661992455),(1538,2988701341748555882518),(1539,12027664488512367419431),(1540,33853944681730844303654916),(1541,4132561606656597205053),(1542,69519728665474378209755270),(1543,6912622639),(1544,56628204453895),(1545,255033179362054345897000714244),(1546,468430992672694351),(1547,1148538315999994054),(1548,42374132388109497791028127430919815206),(1549,1148554810150936802),(1550,68727664902197),(1551,1076486768202145926),(1552,88859811269304740122779671),(1553,76473782548133020070199364),(1554,8523317280),(1555,77379554490087314904653984),(1556,905307647540011140),(1557,1139534415280120004),(1558,40878426359450087458638502489129951382),(1559,13154680941),(1560,1153054009718317232),(1561,572019281996005438),(1562,1035937876733272169),(1563,16577495204),(1564,132506319233197),(1565,8855193826645483528232),(1566,1153060607123431581),(1567,15839584420),(1568,15839584452),(1569,15503040581),(1570,1040400239574032444),(1571,120960574890137),(1572,136905171460193),(1573,572019281391935567),(1574,1842020078028251140),(1575,232759931426677612220204130308),(1576,990910679573217349),(1577,1148557009912316094),(1578,123709823819977),(1579,123709823836373),(1580,563003285842878496),(1581,4612194978516762697760),(1582,68725651120160),(1583,77380144799411771631280288),(1584,77380144799411771564171424),(1585,1126035162276708530),(1586,436899746758762521),(1587,136904700715105),(1588,572010484829167645),(1589,1013430876733325465),(1590,77380144799411771899830473),(1591,990910679573143685),(1592,77077913344508114605703313),(1593,9076870067985174880457),(1594,1148544913740783817),(1595,9445881521099398504670),(1596,9445881514501254799550),(1597,9445881516150522241214),(1598,7969930299079226761349),(1599,8523368657784919343254),(1600,950367285595668612),(1601,9335178530960543547549),(1602,2140029502325107499012),(1603,45943830283361617287807000),(1604,127007888842916),(1605,129756667912356),(1606,1139548159443837116),(1607,9335178538108174377117),(1608,9076770979996205965462),(1609,9445872513349314085077),(1610,118761551708365),(1611,34087612186641),(1612,1076417492459208774),(1613,1148554810687758552),(1614,140204444491992),(1615,67076786634805),(1616,69827377725469),(1617,69827176570983),(1618,1013428677710028996),(1619,9076798002144061571207),(1620,1121518367436087431),(1621,628947897750357090497287733383),(1622,9187519004481194483847),(1623,139104396001444),(1624,129757540229301),(1625,328780366661992465),(1626,633902378359608698477062373582),(1627,129757540425929),(1628,1139528917520195737),(1629,8892303534860459868296),(1630,1148544912062750855),(1631,9445872500154369015961),(1632,1130525566757953671),(1633,34088887230489),(1634,123709353959581),(1635,68010268698602297154412704),(1636,118761551634579),(1637,572025879736934462),(1638,120960776315027),(1639,77380144857966262831538351),(1640,15503753380),(1641,1139534415481462938),(1642,972865490710093833),(1643,8523317296),(1644,9408852908469007302810),(1645,972894631460675782),(1646,9445872495206566863053),(1647,65289669010057028514816133),(1648,1071983719337238694),(1649,8523235350),(1650,8523259926),(1651,69824827269145),(1652,508967238012313617),(1653,9076798003793396162695),(1654,1126036811544150194),(1655,508967238012370985),(1656,1139543211976859805),(1657,1148557009375109277),(1658,9445881516149314232496),(1659,129757875970249),(1660,9445818463005751771311),(1661,53330475188253),(1662,9445881516149381390512),(1663,4990042282019735149658621567631494),(1664,2089311044680355616084878648590340),(1665,9076798003793396162710),(1666,15839420612),(1667,8892344072204908527752),(1668,626473225859542464713911304240),(1669,140204713058524),(1670,9335065929974743187652),(1671,8302025743848535490655),(1672,123315119533106292343693362),(1673,51682885287958),(1674,1013422626637562001),(1675,3800254483357342154756),(1676,1144046262788145329),(1677,633901773564598946092073427101),(1678,72241804197143180798927044),(1679,1148548762367180998),(1680,1837528577726980174),(1681,140203907670182),(1682,4685878361574743728172),(1683,1153058410315129045),(1684,1062973769558425768),(1685,9335174030110164943016),(1686,37783433377475084505653318),(1687,10201341985),(1688,224855832567814),(1689,563003285440069692),(1690,1080990362527146057),(1691,51682885484569),(1692,9445872513898734149806),(1693,563017029805056045),(1694,1017926228882333860),(1695,215419098104922177101034045444),(1696,563000534983090213),(1697,131957436235919),(1698,563000534513369133),(1699,47834259144711),(1700,121504558719036),(1701,3006791),(1702,1139534415213011097),(1703,139103388999853),(1704,14430150857),(1705,1148557009375518910),(1706,9335178463333262827537),(1707,4021858626415561875526),(1708,1153061705090981983),(1709,631423777755100336306609701014),(1710,572025879535558743),(1711,563003285104230429),(1712,117270416693082401068769324),(1713,9076798001593970114583),(1714,3837314620635906121735),(1715,38085295888482371839295534),(1716,117112082866329),(1717,1076477972109123718),(1718,120960574963913),(1719,51682885287961),(1720,1148554810352263394),(1721,1139548160853287132),(1722,222105442885678),(1723,508960089911697440),(1724,1148557009979580604),(1725,9445872513899069669533),(1727,9445746396616225054880),(1728,105181121517887267174752284),(1729,572010485164728345),(1730,4685909891720273322016),(1731,114905475432480),(1732,972888033585070151),(1733,9445872508951267483824),(1734,77380144799411771630887057),(1735,139103322169557),(1736,1013428677710069917),(1737,117111478493331),(1738,1153060609002791125),(1739,6241632285),(1741,3837386660635610390535),(1742,9408979023553500029150),(1743,51682885672985),(1744,1153060607526084765),(1745,77380144857966263435600069),(1746,1153060606586691772),(1747,995412079304810661),(1748,8707881137816957681861),(1749,463918595274121235),(1750,4094124070),(1751,468430989384081446),(1752,4058752127208774099017),(1753,544757996422807953489852440646),(1754,9445872508950931742893),(1755,77380661380305078736593041),(1756,255042852133805447216663412740),(1757,4649011904371877331020),(1758,9408839397120100843670),(1759,2535511675048994654128691340165124),(1760,5838782483),(1761,563017029335531597),(1762,13503584176538181550119),(1763,1918587497650707283972),(1764,3837314627233714348040),(1766,1747425245675167748),(1767,139652338819167),(1768,9408979025203304448222),(1769,391841756762791940),(1770,9408852905719624155286),(1771,77380144799411770892746909),(1772,307043285955930541509908742220),(1773,68727664771117),(1774,10256777048638680662034),(1775,29017651170518961356374044),(1776,999917878961578119),(1777,8523409192380991725769),(1778,69826371084375),(1779,69826370846742),(1780,30830486416546749686530052),(1781,38386900045993434027507756),(1782,123709689569425),(1783,1153060609606779053),(1784,124809335447748),(1785,53332622811168),(1786,1139547611097399511),(1787,9482747966750479745108),(1788,83019436843090),(1789,30829305680793252013326340),(1790,191870819483724),(1791,307037240588872628475169177628),(1792,1144037465621504206),(1793,7896165820435117293640),(1794,21761550277852453192908804),(1795,21762140573662811898560516),(1796,1148557009912447198),(1797,4169459613798484222000),(1798,572017632325853246),(1799,136905774579814),(1800,9445872508952139899081),(1801,222105375678496),(1802,3837359664329499680836),(1804,495453140527923222),(1805,495453140527947798),(1806,69825901010991),(1807,1153060609002700976),(1808,905316443633033350),(1809,954848888547090457),(1810,1067474069577007261),(1811,8191327264454791602311),(1812,549710667369995835210221011076),(1813,4686022496006420889679),(1814,572004986935435337),(1815,7231862353554427674757),(1816,103915929854108),(1817,9076838540038265684103),(1818,1040455773166313607),(1819,1918587497651042828292),(1820,1783478785128718412),(1821,13503521126143398363185),(1822,222854899623056136557652131844),(1823,9445818463005819134151),(1824,47832916992025),(1825,963883583378350217),(1826,1108016365720846471),(1827,30830929165428868883472390),(1828,16846258372),(1829,56629010014249),(1830,309519165997544756920166334510),(1831,468430989316923400),(1832,572018181947047958),(1833,9445881521099197178046),(1834,130857387212871),(1835,3837138962656239230993),(1836,391851653038546966),(1838,51682885648403),(1839,69825498636313),(1840,7969700589106730508424),(1841,69825297104934),(1842,9187491977934352736390),(1843,3320765255824324378668),(1844,572014334193623081),(1845,224854221955118),(1846,4685936917166730846270),(1847,7933036810931807658129),(1848,53330475089945),(1849,572014334193483817),(1850,161082346160172),(1851,68726725238869),(1852,122604069830694),(1853,56629009915926),(1854,3837251556495415607321),(1855,1035941177416278183),(1856,90713736257586),(1857,279808000370424894123485380652),(1858,29140279664672),(1859,69827377856572),(1860,8523726942),(1861,69827377897575),(1862,2576175538225075449395465706487852),(1863,4058752127208505663561),(1864,1035941177416278159),(1865,255033179472752825838554259460),(1866,31131979916107522685370393),(1867,77380661294670157846200361),(1868,2140029502324100751364),(1869,27203708975707365537005572),(1870,68723436593188),(1871,4161232934),(1872,572024229798355023),(1873,3099395315889243996164),(1874,68725584339012),(1875,4685981953163004616783),(1876,68010268698602296885641361),(1877,17531121683047830522052612),(1878,62126568210473),(1879,1787976886391980036),(1880,68726725271643),(1881,15053106176229332729888),(1882,68726724976693),(1883,27203708975711765798461486),(1884,68727060545581),(1885,4169459613797343174701),(1886,508967238012370989),(1887,563003283896442905),(1888,436895898468458528),(1889,47830433603591),(1890,30829748429675369062522886),(1891,418881499824365574),(1892,4612235519711716900941),(1893,468426593351049284),(1894,887266307572621385),(1895,1819524072674279468),(1896,222109872152620),(1897,38387564232378275183771710),(1898,563017029469773901),(1899,572019281995743291),(1900,11207688214),(1901,554003234286264358),(1902,68726725247029),(1903,3837386689776091471913),(1904,1787976882365546500),(1905,217707530534956),(1906,57181517570055),(1907,468430992672546863),(1909,279256165802983465),(1910,4169432579004164341805),(1911,53330475032593),(1912,7933005268139679883414),(1913,1787975784867184646),(1914,15089873549292728426500),(1915,508963938873499696),(1916,2619671861042153185284),(1917,906210194089666828644727259214),(1918,468412297619251205),(1919,1842020077893992452),(1920,9408979023552627589310),(1921,67623992074276),(1922,463918595878076423),(1923,123616465476733266517180420),(1924,1967621539725149485275083136188422),(1926,633894820027031418338370387996),(1928,572025878461669447),(1929,572025877991931983),(1930,12839492374438441771036),(1933,68725584339004),(1934,14610258207224705490976),(1936,1013431426824650909),(1937,123709890871453),(1940,76773467834405365738111004),(1943,8389492795),(1946,4501469469831491633191),(1947,8523825262),(1948,77380587593326032837394460),(1949,1000293637481139055464473378866),(1951,11275534457),(1953,2069028635076814626122624875511814),(1954,15053115173532311601228),(1955,88255421988844984502124548),(1956,3837197513300155637768),(1958,572013782290120726),(1959,1947346557761512175194606942601220),(1960,508966138500743185),(1961,562996688169050163),(1962,15053115190025522962517),(1963,2988696837048477204484),(1964,53332488618009),(1965,8892344072204908544196),(1966,1148541615004565708),(1968,468418346611146757),(1971,9335119953376042066052),(1974,33551455035462749084246022),(1975,508966138500743209),(1976,57177826205701),(1977,631425892711017193029010423832),(1979,123705863905296),(1980,140203907670214),(1982,12080971897),(1983,8892344063958369992857),(1984,572019281391763503),(1985,69825297096763),(1986,1639378441399410732),(1987,1783494178157273166),(1988,139104395755684),(1990,563000536124137532),(1993,123709890199580)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596662,get4 s2596662 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596662 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ec5f682eb1e75 0x374c00280c11662 0xcf423d40c181e2 0xdde25b83769593) (w 0x205a3adc7d90eb5 0x2c9650f881101da 0x11ea6bec75b1485 0x362607b81211b12)) (q (w 0x1cec3b5829d0181 0x10fc71c879f0746 0x371a060c53b0a7e 0xc0c59882830072) (w 0xe5421988770c8a 0x1ffc046847b066a 0x1cee088886d1ba6 0x1cec2b681ef10a1))) (q (q (w 0xedc2bb81691efa 0x4ec06083af0626 0xc4435885390152 0x44421f845d0036) (w 0x1d6c6be853b0a7e 0x414680473b853e 0x142478483af0d3a 0x20bc0b080d90aee)) (q (w 0x6c18886b1087e 0x15b40f7883a8a13 0x3b406083af0aee 0x14fc29d873b0a12) (w 0xa7c35885390152 0x1d6c22e801b0622 0x7be6be8111087e 0x19a284c75b1089)))) (q (q (q (w 0x2a477b8dc9047e 0x1a7630086f88adb 0x20aa39dc1051591 0xb043ba475b9296) (w 0x1e5c23d8b0d056e 0x133c3348bed0b2a 0x3b4054856d1b76 0x1f143d187230fd2)) (q (w 0x1d4c3988255053a 0x9dc394876d0e3e 0x241a267c0db087e 0x3a022b6c6b10a46) (w 0x20ec5668f89056a 0x133c09e884d0ada 0x36c3e287a30c9a 0xa7413b825501da))) (q (q (w 0xa7c35181ef0a12 0x10fc22e801b0622 0x7be42b8d7d0222 0xa7e415816d0ff5) (w 0x1fe2267c9cf1219 0x55c0b7817313a2 0x46c7618b7a8a13 0x15b6413810101ca)) (q (w 0x71a2cac0e51de9 0x964175808b1252 0x2c6c3bd8819030e 0x1fdc111822d046e) (w 0xb7c4918d550026 0x16544088f730182 0x2a479f856d0d46 0x13e427b84c909ce))))) (q (q (q (q (w 0x2e9c27a85690ace 0x3060f7845b0a7e 0x2a406082851085 0xf6c51a88128183) (w 0x1404264856d9b76 0x18622cac85503de 0x80407280d51e0e 0x1f1431e85710f9a)) (q (w 0x1ed42a583b10f7e 0x4f451a85df07b6 0xb7c4998c870daa 0x1324273843f0276) (w 0x1a8c35880c103de 0x20ac281856c827b 0x16540f784c9027a 0xc2a060c7d90182))) (q (q (w 0x61c668413d8576 0x30606088448a07 0x46a267c703099d 0x92c0ea405180a2) (w 0x289c060456d848a 0x1d4e14e8ba68b2b 0x213406081ef0a7e 0x152c69887c48f2f)) (q (w 0xa743dc47a38992 0x10fc13b87a31e2a 0x3bdc11b8a648f47 0x82441847b9858a) (w 0x16543ad8613101a 0x3dc0818ecb0f72 0x36ec1ed847b08b6 0x132427380a90a02)))) (q (q (q (w 0x9dc3cb856503de 0x8260608255087e 0x1e8a2cacbab0cd1 0x1e5c2b281ef0412) (w 0x215c06080ed0182 0x3046cf88128183 0xfb41f786f283df 0x8544db420986ce)) (q (w 0x3844368865b0f2f 0x19323d1c5f1084e 0x2fc00d83af06d6 0x11dc01b856f08ba) (w 0x21121b5c8cd087e 0x1f3642187b9850a 0x27323ecc0a903de 0x190c11683030346))) (q (q (w 0xdac27b88548fff 0x342c42849078182 0x3041b584e71253 0xf743ff4907920e) (w 0x2c8c78e87691192 0x34c43918721174e 0x2a4483810301de 0x11dc466803709d2)) (q (w 0x3041b587d9087e 0x1ffe4db86d286d7 0x1342483c3c50729 0xcdc763494b8d2e) (w 0x2c361b5884c9593 0x7840ec80af04f1 0xf7c19b8a6500da 0x1cf41358f8707aa)))))) (q (q (q (q (q (w 0x1c8c399875504aa 0xb1405f80ef0e42 0xdc08880a901da 0x299415b877883c3) (w 0xf7e7c3845c84f3 0x1cf60b781730ff1 0x273a057c0af02d5 0x165c48f85c3034a)) (q (w 0x213c0b5c6870a46 0xcd442a88470676 0x2a40f08843101a 0x10fc23b875b01ee) (w 0x3b406088cd161a 0x20ac0f7836b0fb2 0x30642b87d901da 0xc320f0c6070c85))) (q (q (w 0x29b20f7c2ef045a 0x80c0d1436b847e 0x1f666e08b310eab 0xa0436d82f70b29) (w 0x23fc329459584fe 0x81c0d148ff90ee 0x2b2411b8570961b 0xc641a4861508ba)) (q (w 0x1dc43cc87e91eaa 0x1db43b787770e42 0x96401c81a30ed2 0x9fc14185af040e) (w 0x15c621f847b1bce 0x2b2618b801306f9 0x3d825d5c3171c79 0xc641a48615080a)))) (q (q (q (w 0x1ddc39087990fd2 0x68c3b4876d0ede 0x1a6c1ee85af040e 0x247408186e51cc6) (w 0x11dc01b80a905e2 0xc6606088cd087e 0x2fb606a80e50e59 0x15142a080a90ae1)) (q (w 0x3041788b310a8e 0x340608088128ae3 0x182c37045718ae2 0x11ec017837c9afb) (w 0xa142b84d99867a 0x15c642283190c26 0xc22309c1e304d5 0x29f476886e10c6e))) (q (q (w 0x371e34a82c50d72 0xc226e4ced115fd 0x16326e5c6e11c76 0x2d7c1844e11883e) (w 0x38f6305863e9c2f 0x36c07787231f0d 0x17ac7244e5b88ba 0x78c3224e4991ce)) (q (w 0x9fc3b78d109d8f 0x10fc23a833b0b2a 0xec41bc4d1184aa 0x1cb45d583a31dd3) (w 0x344423d8ac90206 0x15c421f82770152 0x2b2606085470a8a 0x1e6433485ad0691))))) (q (q (q (q (w 0xa0413f876d0db6 0x16562a384750b2a 0x2d3410280af0619 0xb0413c40af85e2) (w 0x1b4057c0af1656 0xec41de87570e62 0x1ed4391871f0e52 0x3b41788e5b01de)) (q (w 0x151c2a2845b04aa 0x2b242ca847b0206 0x2a4060825504ee 0x1b9213cc43f0ae2) (w 0x9e21d8c9cd161a 0x15045648595146a 0x10fc13b82550152 0x9e618c85710182))) (q (q (w 0xebc12a82f1015d 0x2eac1d1806d0772 0x2a42a085450a8e 0x3b422e80e70182) (w 0x1c8c3ab8729053a 0x9dc077871f0e62 0x15c421f827901b6 0x2acc2df406d8632)) (q (w 0x2be07088128153 0x3062d184910055 0x9e642080e11051 0xc6641b80e1103d) (w 0x2c6a1dcc7f108ed 0xe4a1dec0130036 0x20aa2b8c4250646 0x14e457640af815e)))) (q (q (q (w 0x1b6e37f890c8b2b 0x2782398c70d1af5 0x15044664757830a 0x1fc630f85be8f6b) (w 0x59c5198c050aed 0x5a4529490d8202 0x914312865694a7 0x152a564c9b70d9a)) (q (w 0x17e40ea4aed85e2 0x2916522859c961b 0x37a25d5cbed0745 0x7ec0ea4c058072) (w 0x35ee761811a9a23 0x232a72dcf07174d 0x17847264ef58a82 0x1ed2784c6971c9b))) (q (q (w 0xf6431f4f0b8202 0xc443b14f0f8c8a 0xccc4da476388ba 0x3c5e20f8ac89e2b) (w 0x3c662f683210b45 0x14ba78ec597195d 0x165c6b84f1f89a6 0x75451f87f09e4b)) (q (w 0xeaa793c6730d4e 0x188c47f4f2b86a2 0x1ac416c89cf0ada 0xbcc70b48ff8c66) (w 0x38f61168e3c9c2f 0xe5c1cd83e706cd 0x3cc630085629e5b 0x3cce2a587230f79))))))) (q (q (q (q (q (q (w 0x233414083db1809 0x95479dc43f08f6 0x3d0614588129e7b 0x215a7a5c5930b69) (w 0x115c6764f55952e 0x3d8611186429ebf 0x24aa7b1c49102a9 0x15da7b2c50109de)) (q (w 0x16427b4c1650822 0x12d462f4f6b8856 0x13c19a839498bf 0x3dd614588269ee7) (w 0x26ba6dcc3451b71 0xcd47984f7b8342 0x27460b489d09e63 0x23e437285af0761))) (q (q (w 0xfac1d543b193ba 0xbac17789ae91f3 0x13c617584f09efb 0x32ba267c523099d) (w 0x3e3e6b98f8b8ce6 0x107c7c8c42b0755 0x35cc3f286a51f2b 0x276619d89d88fcb)) (q (w 0x215a7cbc9cf0da5 0x4147824f998d02 0x25364a684769e0b 0x16327cdc4030701) (w 0x211a7cec3ed07ce 0xfcc58e4f9f8976 0x2fa258ec6a30dea 0x5945184d6b9ad6)))) (q (q (q (w 0x3e860cd8d129463 0x11e27d1c61d0ca1 0x3d9c2cf4fa5820a 0x6342cf4f678b36) (w 0x11c2e14fa78652 0x3eae584885a9f53 0x3eb642885d71085 0x3ebe43585d7117d)) (q (w 0x3d0a7d8c6290b7d 0x61c78e4f4387ba 0x218c2eb88b29f67 0xca40c48cd09f6b) (w 0x139c33989b09f6f 0x26c62f58927159a 0x219a054c0a90b85 0x10bc70f4fb98bee))) (q (q (w 0x75451f8fb09c3f 0xc844e24fb18d0e 0x9cc1298f3a938b 0x3ef630f81d49f77) (w 0x22c2639c61d18e5 0x20e27dfc88d096a 0x19427e0c8a90e62 0x79c32d4fc38c4a)) (q (w 0x31044fa859d071e 0x31042dc8da90b2e 0x34a4566438f8b2e 0x1c2c2f5866b0cda) (w 0x3f160ac88369b53 0x36a43488f9f0519 0x240c74da98e16 0x27d40f3859c9f3f))))) (q (q (q (q (w 0x36a66d4885283cf 0x3f1e35285170da9 0x29ba7e4c1911e61 0x19cc2cd859d1b4a) (w 0x36962f5870b159a 0x66c4e58f4b0b35 0xcec27385eb087e 0x34ac1c7884f0ba6)) (q (w 0x36a422c870b0bd6 0x29da1c7c8531086 0x84c1284da98c5e 0x35d27a5c0bb0166) (w 0x1a9c5864fcb8e52 0x1a4425d828c961b 0x17dc29586ce9f9b 0x211c3408fcc9f9f))) (q (q (w 0x392a7e6ca7310ae 0x31244104fd185e2 0x27d27e9c6010c06 0x1b927eac6cf0ce6) (w 0x2243fd4fd39fa6 0x3f4c25d829f024e 0xbc43da89d101ee 0x21442a080e701da)) (q (w 0x3e067c08d748f6b 0x3f023dac7b5108d 0xbc466b82b51c96 0x16e433588510476) (w 0x210c3da80ed0d22 0xe3c07387b5120a 0xecc59747b59f9a 0x3bc3948f80920b)))) (q (q (q (w 0x3e927c0c54101b6 0xc2421f8f810a82 0x214442182f10476 0x3f343da870d109a) (w 0x46a3dac845071e 0x246b54f8180a6 0x3f363008cee9f83 0x3f4e20585d91892)) (q (w 0x21447e989d9109d 0x1a047e68dd093b3 0x102c2ec85390dd2 0x276642189d910a2) (w 0x1b5a6e8c4b90b71 0x2c364e786d3161a 0x5bc6bf8f5d0fe9 0xb6429186810972))) (q (q (w 0x1cc63518fcf0e62 0xb8a6d4cb1d1b51 0x1cc45134fcd8546 0x215c076882b109a) (w 0x231c459473193b2 0x3f5e1998f6693b3 0xcec4a64fd98016 0x34c419e89be929b)) (q (w 0x13d427483e50746 0x2144426843f0aba 0x3744146455d8e62 0x5bc57d4dd18aba) (w 0x276641d89d90a46 0xbc40fd8d750611 0x14e47d28729161a 0x10fc291816f0b16)))))) (q (q (q (q (q (w 0x8ec25c80db01de 0x2bec4a6883895f7 0x290c25c89d90bb2 0x10fc076855d1ba2) (w 0x382a2aec8430e62 0x253611d87318bb2 0x10fc5a38fd3109d 0x21443868a73109a)) (q (w 0x8b46ba455d8aba 0x21142ae884293b3 0x2c321c7c38f0f6a 0x1814741455d8a46) (w 0x10a404b83d08f6b 0xf462fb83210a56 0xc3a539c38f10a5 0x5e41354afb82d2))) (q (q (w 0x3342708456968f 0x374602b81ba89c3 0x3a741c35d0b85 0x12746f1406f80de) (w 0x36f62ac8dbc9bc7 0x36da5d1c7031745 0x1c3c6c54db78e12 0x244e25289129b17)) (q (w 0x387a62fc71118bd 0x17245754e1f8e1e 0x3e962e88e4e95d7 0x36ba496c6711259) (w 0x143ec4daf833e 0x23fe38088fe8fb3 0x3a9a78bc70f1e2d 0x47c6c44ea787ae)))) (q (q (q (w 0x36fe2218dbe9b13 0xc3a47fc2df11fd 0x32c45664fdb82c2 0xc841d54fdd8bd6) (w 0x26b602e89ac9fbf 0x21342a08c670dc9 0x3f864d4884e98cf 0x3f8e2ec85d31165)) (q (w 0x32ba7f2c3510729 0x1e446854fe7830e 0x347668e86509fd3 0x18fa7f5c3c70d9d) (w 0x352c30a4fed83ca 0x3fbe2e681b69a97 0x19427f8c9c10c31 0x1b1c2ce47978f2e))) (q (q (w 0x17ac71f83669fe7 0x20423f7c7ef085e 0x309271fc16102ce 0x6a45564ff582c2) (w 0x66c1404ff786ae 0x17c0b1811a9ff3 0xbc46338fe080bf 0x214c42688571086)) (q (w 0x46c027839498cf 0x12fc3118da29fc3 0x9c43488bc50b46 0x11642f58acd05ae) (w 0x2f1637f86810d46 0x15cc29c893718a5 0x2f1442881670476 0x1a8c49984e708de))))) (q (q (q (q (w 0x29cc05788130dfe 0x1a043fa493398ce 0xa2449947f58dfe 0x24ce429884314e6) (w 0x1be249bc2171a45 0x194c297821109a6 0x33cc47385eb0f46 0x1a8c56689b70c46)) (q (w 0x1ec09347a38e02 0x165c3138c1a94e7 0x24ce499884c978b 0x48a530ca611031) (w 0x16fa633c3ab0c56 0xbc41d5862b1db2 0x28ca633c10118ce 0x368e7df8f0d0676))) (q (q (w 0xa0c786c19b109d 0x4046338da305e2 0x4ec2b2843f0d62 0x19ac34886731b42) (w 0x204c421870d191e 0xb7c36b85f70aba 0x24cc057870d0a46 0x319e1c78289071e)) (q (w 0xa243518c8f015d 0xe3e499838f18ce 0x24ce41880ed10d9 0xa0a1c7c38f10a5) (w 0x3940808a33180a 0x16e2602cb31087e 0x1a044874c678e16 0xe3c1458a42921f)))) (q (q (q (w 0x208407088389487 0xe3c1438a42991f 0x8b43bd438f90a6 0x3f3c3f64a43846e) (w 0x21842e888a88fdb 0x20542e888209b47 0x17242e888649f7f 0x21ac2e888b89ff7)) (q (w 0x2c2461d8faa9ffb 0x398c7e486e49877 0xab27d5c541137e 0x27c432a82ad8706) (w 0x187c3f885bd0352 0x308c33586a703aa 0xa41478d4f04e2 0x165c61f859b0622))) (q (q (w 0xe3c346843f08b2 0x188c3284fff8bd6 0x1e8c566842f136e 0x1e8e2f586a30e02) (w 0x1b943498f431845 0x247408182df1642 0xdc634883905e2 0x10fc2a08479137e)) (q (w 0x3d0c2d38e889e87 0x1b421f8541137e 0x1e5c4d84e89871e 0x368c387842f1c3e) (w 0xa3c3d18ffd1d12 0x11642f58fff186a 0xe3c036868d087e 0x368e7d6806c8f2f)))))))) (q (q (q (q (q (q (q (w 0x3eaa3cbc38f0f2e 0x25dc61f4e8985e2 0xd5c00749778b2e 0x367c2a38c049e87) (w 0x15b44f78fb0980b 0x3ffe744887293df 0x139c800cd0b10ad 0x1fca801c43f08ba)) (q (w 0x30fc3808d23037e 0xc4480147f38bd6 0x17ac2cb859b2007 0x10fc744884ca00b) (w 0x148c68d5005a00a 0x3e8a68dc70f0bd6 0x147c19983ab085e 0x1c3c68d87e50a1e))) (q (q (w 0x30fc2cd8189200a 0x17ac3cb84590b2e 0x22e446487529a37 0x10fc22e84e71a16) (w 0x3bc7e547539a36 0x9dc607826b01b6 0x3e8e21f88b904aa 0x1c0443382b51379)) (q (w 0xc447c481771f46 0x1d4e68d85eb0ea6 0x2132740ce81195d 0x288432d47538ea6) (w 0x584510c30f0446 0x23fc27382b5105e 0x514439870110ce 0x17ac358875310fa)))) (q (q (q (w 0x11da0a2c7970c66 0x81c6fd45a78b4e 0xbc44ee86e50b52 0x15044df89a5006e) (w 0x1e5c0d7806d087e 0x3f2c5954753871e 0x277412a8277033e 0x3bc3a988a905e2)) (q (w 0x1e5c0d7843f01b6 0x51642281451a36 0x143c28f8ba30755 0xeac3368ba28ea7) (w 0x143c28f82b51d02 0x22e4685886704aa 0x29e2439c70f0bd6 0x223470f82450aba))) (q (q (w 0x51443985cf0e1e 0xe3c03687971a36 0x23479587ee91ff 0x2c94499892106de) (w 0x143c28f852301da 0x21cc2e788ff1a16 0x346c3cb806d08de 0xe3c0a2870f0aca)) (q (w 0x95413b8b2a8fdf 0x26c415a887385e2 0x6bc21f87ef01b6 0x1fbe0a2870f0f2e) (w 0x1e441f7836f1649 0x1944122855d0fca 0x173c436842f1c3e 0x51438787ef10ea))))) (q (q (q (q (w 0xe3c03685eb1a36 0x3b0c6f441458f2e 0x404519811b0a7e 0x35407281671b3e) (w 0xcc7ab455d887e 0x28cc486811b0aee 0x6c06a81670202 0x3e223f2c43f08ba)) (q (w 0x1e5c0a281872006 0x3c2c63488108fdf 0x308c16f87ef0632 0x32bc7c486730622) (w 0x1e5c21f8285030e 0x2d0c0ea47ef828a 0x3c5c1d548ff936e 0x143c28f8673159a))) (q (q (w 0x1c3c0c38f8f195e 0x5163cb81450fde 0x3cec3ad80f71019 0x21423f7c56506d2) (w 0x1724427490d828a 0x21dc2e488749243 0x22a42e488aa9267 0x3c22a8a48934b)) (q (w 0x29924d8ccbd0756 0x2ee2524c1cb056e 0x1ebc1cf84e90636 0x21442ea8a4914f3) (w 0xa743c787a5193e 0x3bc744825504ee 0x1b421f86b101b6 0xe3c0a28797035e)))) (q (q (q (w 0x31d44d84b258b4a 0x1a1c7d88fb7138a 0x175443e886d0d46 0x51421f88771ffe) (w 0x1b43cb85970eae 0x2c9442649b1871e 0x164c64f49b19362 0x5dc1cf859f0f5e)) (q (w 0x21cc13583110c9a 0x303c5d38d7508ba 0x954524843f1192 0x1ebe06d80ef0e52) (w 0x29e417885410761 0x1da43d787a5193e 0xa7452487210f1e 0x95413b80db01de))) (q (q (w 0x34d449989a5087e 0xe3c03686b11362 0xec60a28797035e 0x211a3d7c7990691) (w 0xec451382550fde 0x36c07687970b4a 0x1b448685d501de 0x2082439c845071e)) (q (w 0x21423f7c8850fde 0x3bc3f7890d8b92 0x95407680e701b6 0x1b44398d351266) (w 0xe3c1d881450f2e 0x208c04688868763 0x21ce14288228fdf 0xb7c18c8e8904f1)))))) (q (q (q (q (q (w 0x61c346871916fa 0xc4421f845d09ce 0x1e5c0a283b10a06 0x4cc18c49a5871e) (w 0x157429c83ab001e 0x32f463a88131b3e 0x61c4e385a51f6e 0x17544d286a309ce)) (q (w 0xc4421f845d10a2 0x5141d885970a06 0xc661c7806d0f2e 0xc64441855d1031) (w 0x51442885d50b4a 0x1e5c142838f00da 0x39472d43198762 0x208c46487e501aa))) (q (q (w 0x269621f88ab1166 0x1724454855d1041 0xa140368d35134a 0xec40a2838f0632) (w 0x94c67143198f2e 0xb7c0b582731e52 0x384519883b066a 0x10fc35888230202)) (q (w 0x5141d88565030e 0xb7c057416b8f2e 0x39479d825304e6 0x61c2d280d50202) (w 0x1e5c1d8816b0baa 0x204c1c7806d0632 0x5ae1d88797050a 0xa0218cc2851041)))) (q (q (q (w 0x20ec2d482df1002 0x208c08080e11466 0xec40c3843f1166 0x5140b5806d0f2e) (w 0xb7c7dd455d871e 0x323c06a810101ca 0x61c2ae85c91042 0x1b43cb83b11a6a)) (q (w 0x5161c7814502d6 0x5ae44385c91109 0xec43cb82850289 0xe3e2578690828b) (w 0x349a1d8c0ff08f1 0x12a4615455d8e1a 0x10cc32c4797864a 0x26966c285749003))) (q (q (w 0x26c638787011161 0x276618589d90619 0x5ec3944a799da2 0x2d0e10881d4964b) (w 0x21025bec3fb189d 0x139c29488371b06 0x31a611b8ed09847 0x32f62cb81891515)) (q (w 0x346e15c82c70ef1 0x31a61858c69061d 0x1514222869b09a1 0x31a40e48d7489a3) (w 0xc146844a7994f2 0x395459f4c69856a 0x3b640808de70c02 0x10c41cd4d098202))))) (q (q (q (q (w 0x37ea6c1c4a9064a 0x3f2448b4e55888e 0x395272dca0f1a26 0x34dc689847905ee) (w 0x40472d4e558202 0x12ac2dc4e5b8a82 0x15044688faa9d03 0x3c5e01c847c9db3)) (q (w 0x3a02794c1050502 0x30844ee4e818e1a 0x1743914c2199ca 0x3d5e2948f969e57) (w 0x18f27cbc3e70755 0xfbc1d54fa38baa 0x28fc19585c30b7e 0x19d435386a508d6))) (q (q (w 0x211a7d5c5970cd6 0xc3a7dbc51b18aa 0x2bbc4214fbb847e 0x3ffe0b3830a9f93) (w 0x20aa587cb0f06f9 0xf745cd500381be 0x251623e8917128a 0x37a25cdc96908d9)) (q (w 0xbcc51450058066 0x313c2228de51642 0x130a514c54107f6 0x401e21e89391ada) (w 0x3e02804c3af06f9 0x3fc6014f8181fe 0x34261788d089807 0x34fa805c2f11db1)))) (q (q (q (w 0x3c5c72a4d3f82f2 0x35ca72ac1011a26 0x3a140de4f178d4a 0x4036740884c9d0b) (w 0x34fa659c1631965 0xcf45874d3f84aa 0x9ac69f8dfb04ee 0x34c07181190602)) (q (w 0xbac12a81010502 0x37ea587ce4105de 0x2c3c08d806500aa 0x1754720828105de) (w 0x40406980e31186 0x18a42674d3f84aa 0x1c0c72082e914ee 0x16942948d3f0d0e))) (q (q (w 0xbbc0328dfa899f 0x1cec72082810236 0x175449c8b0f087a 0x14a426788ad0986) (w 0x34242d2846f1056 0xda406980e301be 0x212442882550202 0x1e5c41844cf828a)) (q (w 0x14a462a4b0f906e 0x4ce09983aa9a7f 0x2c3c4268d3f108d 0x51442480df099e) (w 0x2e8c2f88f5c899f 0x1a8c34388f518ee 0x2c3e4d88841106e 0x342c5d1cd0910ad))))))) (q (q (q (q (q (q (w 0x37c2678b0f0a52 0x14e469b4b0f9a12 0x1a8c6a98c7705d2 0x133c4d88b0f1136) (w 0x3bea267cd09028a 0x11e44f587df1a42 0x45408c87210e5a 0xc4458d8e151b32)) (q (w 0x130c49c846d087a 0x11bc1b485d50816 0x14a42b280d301c6 0x2c3e7618dfa9363) (w 0x400c2d289b110a1 0x26c64298d09099e 0x11e423d853f2009 0x11bc08d90071a7f))) (q (q (w 0x4040b385290aca 0x400c06980e30b4a 0x51442489b1099e 0x354c1748e40899f) (w 0x133e2678d0910ae 0x1bfc62486291ead 0x2e8c415884d0d46 0x212426780df1d02)) (q (w 0x37c42cd44cf828a 0x2e8e33c89c49363 0x3de26ccc4cf1089 0x111423c4e8187da) (w 0x30827abc5451df7 0x68a610c7750ed6 0x4fc1358b4d0362 0x1ce43b480f30586)))) (q (q (q (w 0xbc412a871f0e42 0x1ce407941b193ba 0x366440950038e3e 0x39762238e5ca00b) (w 0x26fa803c66704d5 0x234437281911e62 0x3cc617885411322 0x16442ef83f91edd)) (q (w 0x8ec421500f8d9e 0x5cc7e48a6ca023 0xfd4026501382ae 0x1d6a026c35d0b8e) (w 0x55c4288f7706d6 0x1d4026896886d7 0x30ac198800f034e 0x113422786790cde))) (q (q (w 0xa3c80284ad15ee 0x113c237810e809b 0x43e80284ad15ee 0x162247cc3c111f1) (w 0x23e423c853906d6 0x43c02480470b8e 0x19bc21e8679089a 0x12b428d8af71856)) (q (w 0x211402680f7200a 0x43e0828b4e809b 0x3e42026c04d1099 0x146c2c88d7f1b2a) (w 0x30925a7c70f095a 0x55c41588570586 0x40140268b4f02de 0x9ac00c81b0809b))))) (q (q (q (q (w 0x13442641b184aa 0x16e2026d00d108a 0x365625c8b4f8e1a 0x17ac1928d0512dd) (w 0x144c22684649a0b 0x3fe612a8ff8a02b 0x11da4bbc5eb12ed 0x108c32b50178cc6)) (q (w 0x14a46855019901e 0x4076226867ea037 0x407e2f981e90cad 0x40860e781d105f1) (w 0x25a2811c6731599 0x39264738e490d4a 0x187423188e912d1 0x319c2f58c491882))) (q (q (w 0x23a62a88c7688c7 0x1d5c2b68cf903a9 0x33e62f586730d4e 0x3922812c76b0fc1) (w 0x33e628d88e719f2 0x2a2248dc4b11235 0x11346354e498336 0xcec54450278a36)) (q (w 0x23946354a898336 0x155c256858707d6 0x6a41ae85c6a053 0x34d40b5502b8c56) (w 0x2a84174869c82d7 0xeaa34ec101167e 0x32c2813d0272052 0x239c4938d2b0ce6)))) (q (q (q (w 0x19ac2ae4cb18bd6 0x324a2aec51b11ce 0x17344424c938956 0x46a7f1cfe3110e) (w 0x36d447f50298202 0x40b629c847c9b6b 0xeaa34ec1010d3a 0x9ec468502f8be2)) (q (w 0x40c655b88db118e 0x15da819cd1b1c25 0x40de201903589fa 0xbbc81cc2250619) (w 0x231c50c5033a066 0x30a281dc4450d36 0xc9c2338127089e 0x3b9c68d503d8962))) (q (q (w 0x2d8c11c8eef061e 0xd22773c1610f3e 0x16bc10383dd1a96 0x1b944aa827d137e) (w 0x2574178810511a2 0xb1c11a49558a82 0x36146a5cb631256 0x2dfc2ba8df3166e)) (q (w 0xbcc81c503f8a82 0x24244d1891ca073 0x401a820c69308de 0x373c55b88c70366) (w 0x22e4446833b06fa 0x88c32b41b388de 0x2ade2ba830f07f2 0x1fea803c4230ff5)))))) (q (q (q (q (q (w 0x195c1718b0d048e 0x2adc0b49007203e 0x6cc2a086df0c02 0xc944b48c352082) (w 0x9944bb846b0622 0x17ac68586330d62 0x1a9435386930cea 0x6ce49382b511ce)) (q (w 0xc3c11182392031 0x58423589690c4a 0x242443e8db51e72 0x342c2f586330d62) (w 0xad447386a50cea 0x6cc4224247924e 0x24260b0882a8c4b 0x150436f8601156e))) (q (q (w 0x6cc1238625187a 0x239c4938693056a 0x188442b41b38bd6 0x88c1fc86570756) (w 0x58415a830f0aee 0x149428985eb1742 0x215a123c1b309ce 0x91e2f5824710ce)) (q (w 0x91c2a089090ae5 0x21340d9852909ce 0x20440af87f68367 0x91e572839282bf) (w 0x24ac292c20b0c7d 0x6cc4284625965e 0x25de72e90028fef 0x37e255bc6931711)))) (q (q (q (w 0x197c4634ae5887a 0x2c941354b0d9552 0x13c472e82551e52 0x1e7c81d8414964b) (w 0x37cc7688d850f5a 0x8bc11c830b0aea 0x1e7a5c4c541061e 0x15d46f98b371b0a)) (q (w 0xc3c185822f1da2 0x2cb44214db58a82 0x2d1a6fcc7f7056a 0x8ec1848b2504aa) (w 0x1be442b4b25908a 0x14e42b58cef0c02 0x175c18482e9164a 0x20aa592c2b50476))) (q (q (w 0x335c0b08b25187a 0x1fdc6fc88430476 0x35642b94b25856a 0x1b4c2ef84e70c7e) (w 0xba442b86a310ce 0x215a433c23b061a 0x5845d086d30d46 0x1fdc592884310ce)) (q (w 0x165c63a8a8090cf 0x30ec3518fb50da6 0x6cc4338faf1ff6 0x1a4c48e41b3964a) (w 0x5845d085410da6 0x1fdc0d9884312ea 0x2baa0d9c84d164a 0x3f523fbcaa9156e))))) (q (q (q (q (w 0x13c2433caeb0bbe 0x2ade187830b046e 0x39c2592c0dd189d 0x2c9481f82f316c2) (w 0x2cdc6f985751b0a 0x18cc380886b1346 0x40d25b0c16108de 0x38c3944d59880e)) (q (w 0x2c841798d859aea 0x37e6222847901f6 0x40f26fecdfd0a15 0x2b96258846715ca) (w 0x3ca277fce5d1dfd 0x39743968eff11de 0x40e459b8bb691df 0x15046da89a5058e))) (q (q (w 0xbcc6a54bb782c2 0x2d8c11c830d05da 0x59c2a08b370aea 0x2d8e2a089a485db) (w 0x231c7b8822f1431 0x59c2ba8b631452 0x28a62a0847901f6 0x3fc0b38df91711)) (q (w 0x2e262a0844508f2 0x352e163822f061d 0x36d62a081611be5 0x185636f820b0c29) (w 0x91a6fcc65f11a2 0x1194007843d00ee 0x11e401b8e46848f 0x17418e4f3988ee)))) (q (q (q (w 0x281e2058a0706f2 0x268430c81c9165d 0x1e243ef8a070676 0x102c6ec87730eee) (w 0x14c7838de88393 0x313423d811b01a2 0x1e261d1805381ba 0xe524d0ca470ae9)) (q (w 0xc9464481771682 0x166c3638c46940f 0x30ec7da83250b2e 0x102c0a0856e948f) (w 0x6f41888a249683 0x8f40318add0c8a 0xcec2398944944b 0x82c1c08db300ba))) (q (q (w 0xc44468865f0dbe 0xdf2239c43d08d6 0x231c19d843d18a2 0x56e0ad8812928b) (w 0x2b76214841d0755 0x14a42364c51a02a 0x223442083250962 0x168633c85a09e0f)) (q (w 0x30fa0cbc1970c2d 0x28544944faf82ee 0x210c5db88569253 0x2142494d0371252) (w 0x1ac468588430392 0x14fc2a09037028a 0x24a46e789290a76 0x89c6e741c988de))))))))) (q (q (q (q (q (q (q (q (w 0x139c2bb85730816 0x15940d9846f0392 0x14ec27685728393 0x149659785249253) (w 0xc3416382b90ef6 0x8ec5968b2307fe 0x22327eacdf30aea 0x3f544438bb70e02)) (q (w 0x401e49486b11be6 0xe4a0e4c1c9108d 0xc9c12350199852 0x15cc2ba84e707f2) (w 0x91e6c984b1064a 0x89e2b282270365 0xc9e2588d050e31 0xc3416385251a35))) (q (q (w 0x210c11d8b2d0f3e 0xc9c1138d590a4b 0x24a40e482470a7e 0x15940d9868d0d62) (w 0xc9e48e886a8393 0x28641178f49061d 0x231c1b9832710ae 0x37fc22284cb08ee)) (q (w 0x7240a286b107f6 0xc9e2ba85731be6 0xc9c50cc9551e0d 0x89c6e782270392) (w 0x2854423422788de 0x210a783c227064f 0x15dc6fe83bb1ede 0x211c0a286b10816)))) (q (q (q (w 0x89c783853f0a76 0x2e8462342278392 0x2c920e4c1c9044e 0x89e443882307f6) (w 0x401a592cb611029 0x2edc41480dd16fa 0x24a41138701164a 0x3b9a113cdf30aea)) (q (w 0x164c2cb88b916ea 0x17ac592859b176e 0xda419288510e02 0x6cc2ba8df3044e) (w 0x89e49481c90aca 0x3741d18c4d0235 0x20a45bed03700ca 0x24a43808b25111a))) (q (q (w 0x208a5dbc53f0a82 0x2edc443886516fa 0x38e25bec53f1252 0x37429f87891d5e) (w 0x16d43f481968f13 0x111c238872d0b62 0xcd423a8fe0976f 0x16c40cb85b49d5f)) (q (w 0x2edc02987e91d5e 0x1e2427e857707f2 0x164c2cb88b91b36 0x20a42cd817701ba) (w 0x1c042f58f89164a 0xda429f85411252 0x2df4192885116fa 0x7242b281b3044e))))) (q (q (q (q (w 0x11f40198b7a80a7 0x2c8c06e8c4d0236 0x356449486b1102a 0x3f542ba83ff0ae6) (w 0x14920cbc9290d62 0x14c6ac81970a7e 0x14e0e486b11252 0x26941ea8a0b1051)) (q (w 0x15d40a286b11bfa 0x247441441979be6 0x37cc5148856844f 0x24e433a8c8289fb) (w 0x2e24436852585be 0x89c27e8831111a 0x1594346846f0986 0x65c22284cb0bd6))) (q (q (w 0xc944d841978ae6 0x1c042f58197044f 0x210c428857309ce 0x14c0e485650366) (w 0x77c39a8068832f 0x16bc0dd81b7002a 0xcd440c8a071042 0xdc31f820b0202)) (q (w 0x1b5423c84770bbe 0x37fc15a8297088a 0x210c11d8b2d061a 0x10441ff87190d46) (w 0xfe40cb8633142a 0x15cc2ba8df309ce 0x6cc34681450d62 0x1a602981c90aca)))) (q (q (q (w 0x46c23a8bc708d9 0x11bc261888d00ca 0x150441485650d1a 0x17ac4208529044e) (w 0x65e42885410e02 0x6dc31f819b1b89 0x1e7c0ef81e50fce 0x248c20382970c4a)) (q (w 0x1c6418682b50d46 0x65c319823b165a 0x150429f853b1086 0x1ac40e4805300d2) (w 0x14e2b281b30d1a 0x5c22380570e3d 0x38543d8847706fe 0x1a66fe850b066e))) (q (q (w 0x65e380847310ad 0x65c42b8e89109d 0x1a41da83790676 0x5840a286b10ade) (w 0x6cc380884300a6 0x3ebc0de41978aca 0x72619d83731072 0x72423b865f1239)) (q (w 0x7264208b7f175e 0x6f40bb8c3f109d 0xdcc42b8b7f175e 0xdf2239c5eb0676) (w 0x11ac1888d651e56 0x11cc23b843d088e 0xfec201879f0f42 0x6cc3808843032e)))))) (q (q (q (q (q (w 0x1a6c48e41978aca 0x1c040cb885708e7 0x7220cbc5650366 0xf4c20184730f3e) (w 0x14a4540856f1082 0x14c0b0819709ce 0x6cc38085eb1086 0x34120cbc8470aca)) (q (w 0x21440cb81c98962 0x3e140f189b8832f 0x231c30c87df0f92 0xe84222820b08f2) (w 0xeec63480690612 0x382c2b78f6f09ce 0x5840a286b10816 0x311c42340698476))) (q (q (w 0x1b6435180690997 0x6cc34686330e32 0x14c42181970aca 0x34bc02981611742) (w 0x1c046e7406980a6 0xb7c4fa419788de 0x1bf4641866d05c2 0xc2430085df05d2)) (q (w 0x8ec6778f6f18d2 0x20ac294884310a2 0x65c38c86a30a72 0x14c0b080690ad6) (w 0x14e2b281b30d1a 0x2232034c5290995 0x91c2ed819792aa 0x15940d987010c66)))) (q (q (q (w 0x20c2123c0531086 0x91c0b0883919ee 0x14c42185d10bb6 0x176c42342478bd6) (w 0x91c2948c471086 0x3fec523424780a6 0x14c2b281b3048e 0x20545b0882c848f)) (q (w 0xb862b281b3048e 0xbb66da8b6305d9 0x132e40c8831111a 0x3ff441082ed1071) (w 0x132c192859b0b2e 0xb8471f85db0ba2 0x1c04319824700a6 0xb862f585650366))) (q (q (w 0x30d426185252009 0x14a4113868d08de 0x14c2b285eb05c2 0x265c6b64247848e) (w 0x166c63a86c705c3 0x3ed41928597138a 0x91c7fd8c3b0e32 0x14c2b281b30d1a)) (q (w 0x165c65b888c848f 0x17ac4d18ffd0bb6 0x91c2a08fad0e02 0x15940d9846f00a6) (w 0x6ce5a08a1480a7 0x37f2123c4030745 0xbb60a286b108e6 0xb0437282071841))))) (q (q (q (q (w 0x2dfc0d889dd05e2 0x11ce57288468363 0x1e7c55b81ef1a35 0x13f61de90028997) (w 0xe8c47780e91089 0x37cc1fd84ed050a 0x58402985750ae6 0x342c17688568a4b)) (q (w 0x15d41fd8df30a4a 0x2854428857309ce 0x397481881b085db 0x1962312c2551e52) (w 0x108c310824f0e02 0x14a45408ba51082 0xee239ac6b12002 0xbc43128ed911a2))) (q (q (w 0x51414281690e6a 0xda40888053035e 0x2142176c2ed0a4a 0x51412a8f2909fa) (w 0x14941768e5d0222 0xee6142882e85db 0xbb602982ed0f71 0xc9427ec4b10735)) (q (w 0x149608887ef110e 0xe6a312c2ed108d 0x1cd619284b1011a 0x14c2ba83f90c4a) (w 0x18cc68581968c4b 0xfe439a8846832f 0x18940a0856f0f13 0x65a312c2ed00a6)))) (q (q (q (w 0x15d20cbc0530e6a 0x1cd23c4c0530f12 0x14a42b7883107f2 0x314439a47c989ce) (w 0x20c43fc83250962 0x55c3e484728fdf 0xbb402986250f12 0x11ce273857685db)) (q (w 0x2ada312c1031dc1 0xad451047899a36 0x342c3808acd09ce 0x373c3e4c5eb0d46) (w 0xc72417c2ed08de 0x23be1bf8379002e 0x11d419d8dc50501 0x1e2c3ef8dd911de))) (q (q (w 0x14fc2a08e390eee 0x2b5248ec40b0a76 0xcec140884f0322 0xed41bc833508ea) (w 0x214448e840b0aee 0x268e17587709253 0xcec30c88f30fbe 0xde4116823708ea)) (q (w 0xeec1da863d0c8a 0x95429f8541123a 0x5143588928934b 0x24a61768255105e) (w 0x22fc20589a50aed 0x514358882f1252 0x14c3dc82ed0a82 0x23bc3c58e38905f))))))) (q (q (q (q (q (q (w 0x15dc1bc83b51253 0x1d36223874c934b 0x26c619d8ee52006 0xefc16c809102a9) (w 0x1d5c18885df1f62 0x213c2cb8cd10b3a 0x9ac00c81771362 0x342c428891d18d2)) (q (w 0x1ac40b0882b0a52 0x55c0888053028a 0xbb441785690ad6 0x1c82048c2550d46) (w 0x5c03387330e9a 0xcec772837906fe 0x14c04887b885b3 0x311a048c2ed0dd2))) (q (q (w 0x1cd41fc857709ce 0xbb60488053108e 0xefe3cf8d75156d 0x5840b480690fdd) (w 0x1a6048805305da 0x5fa048cd590995 0xcec34e42ed8032 0x38c069872c8d3b)) (q (w 0x15d41b9847c8dd3 0x20be81b8e390e9b 0x11f41ea84ed16f5 0x13b62ba85731be6) (w 0x13b471c84092069 0x1c84399882f00d6 0x34600980d10e46 0x1da43bb801b1f35)))) (q (q (q (w 0xcdc6fd81a300b6 0x24e2276c0390676 0x251c261482f91c2 0x3b944d7491d905e) (w 0x35c17782eb03b2 0x37c185826b1042 0x58453680e90586 0xcec4d249b184aa)) (q (w 0x26e60348812934b 0x15cc23c84451b01 0x102c4d24a078aea 0x14fc19d8aa10c2e) (w 0x2a842388f34934b 0x26947038d550c2e 0x281c29f853b0d42 0x1c7c39487df0f62))) (q (q (w 0xbac7618dfb0e42 0xa0407180d305de 0x26e40808e410236 0x14c0d781450d62) (w 0x26c412a86a30db2 0x34bc0348265200a 0xb7c48e447180d2 0xc3a350c8110a52)) (q (w 0x3d47038143015a 0x39742ba85730e9a 0x1ac406841438026 0x1c7e08d8053035e) (w 0x214441587011879 0x46c761871f108a 0x1c7e23889b90202 0x1dc459182371245))))) (q (q (q (q (w 0xda403587330e6e 0x20ac16f882f0986 0x6bc2b2846f108a 0x3704599820305d6) (w 0x1c7c6aa80d101ea 0x3b0c00981430a76 0x1ac44dc81010236 0x14c0d7868d028a)) (q (w 0x1ae23880690d46 0x59c0b086a1102d 0x1a34237847100d6 0x1a603480530aca) (w 0x16bc6fc90250345 0x6bc42b891707ba 0x11f401c847900a6 0x1e643b6406b8202))) (q (q (w 0x312c55481a30692 0x1114276806b10ae 0x11e410180390cbe 0x34dc6898e5d08fa) (w 0x4040348053035e 0x1a42378dcf1372 0x1ae192839480d3 0x1aa068c0791c41)) (q (w 0x361c29241438116 0xf762e785c91046 0x2082238d0150755 0x3d0c1cb44eda00a) (w 0x12c40468d93064a 0x1f244284525997a 0xefa350c0690b92 0xeac29f853b075a)))) (q (q (q (w 0xe5c80a83e70aea 0x1cd419281ef07f2 0x5ac45984b1011a 0x1c7e034805310ea) (w 0x1a43a6c5d5108d 0x1ec6029852510a2 0x21dc29285d510d9 0x1f243d8871e905f)) (q (w 0x65a350c6a109da 0x15d42b983f909ce 0x15040e4888c832f 0x65e03485cf032e) (w 0xf720e4c9551051 0x7240cb88bf0a82 0x1a402985c90b9e 0xdc449841978d42))) (q (q (w 0x15044aa82f10aea 0x3eac64143719172 0xad416188410a52 0x1d5c12a8f3104d6) (w 0x5dc1eec0530b2e 0x1a42f58371187e 0xdc631981970d42 0xdc443e900b10e9)) (q (w 0x22fa1b8c1970d42 0x149444647b1a016 0x175402982551e62 0x1c7c35080690f62) (w 0x20bc0cb84ed06e2 0x65c27683710e3e 0x2c720cbc06900a6 0x308c11343718cda)))))) (q (q (q (q (q (w 0x159472f80df111a 0x1a42e781970bd6 0x397c43e42278f92 0x89e0cb87c9044e) (w 0xbbc1408b0f0235 0x95447980e301a6 0x28ca350c8750202 0x14a42d48d6d087a)) (q (w 0x95406f883b0502 0x89c43b88870202 0x366435085c90b9e 0x14c0d781970222) (w 0xc947c4419780d2 0x14c14281871032 0x26aa113c0690b9e 0x19b4564862107d2))) (q (q (w 0x3f9c6858acd1502 0xfa602987010d46 0x3e24192895d1119 0x173c0298101030e) (w 0x65c1f4822700d2 0x14c7d98318887b 0x22e2350c43d032e 0x3ecc08083e912ba)) (q (w 0x65c21e86a100a6 0x20842e4882287d3 0x213c4868068887b 0x175414288188d43) (w 0x238433f471f90e6 0x1a1c7d882d704ba 0x20be45f87b18d46 0x20bc2ea87b11119)))) (q (q (q (w 0x32246a7871f1cb6 0x14c0c386a10b2e 0x65e0cb83e900d2 0x28621f4c5cf108d) (w 0x14c3f785291a16 0x39740d846a18c66 0x342c45c85411e52 0x20e443a852904aa)) (q (w 0x6c602981af028a 0x1a84408901b0391 0x58431981b10b9e 0x1a40cb816702d2) (w 0x6c411383188363 0x6c60cb816700a6 0x5dc1ee900b10f9 0x14c3f985eb187e))) (q (q (w 0x14c0d88fb30362 0xeac5d1891a8363 0x1cd480a839707ce 0x72619284b1011a) (w 0x89e41c85c91075 0x149418cc74d10a1 0x5ac0e4843c87bb 0x65c0b383dd0a4b)) (q (w 0xf7602980690362 0x40140c38c890e3d 0x6c40b3852507ba 0x14e0348053032e) (w 0x1a643a85cf10d9 0x65e41085cf1031 0x2a2442741b182ce 0xcec52a43dd908e))))) (q (q (q (q (w 0x1c7e029884c8d43 0x146c25685eb11e1 0x1a8442347358e1e 0x204c235884f0622) (w 0x1cd46b986751086 0x11ae61a871f0a36 0x10bc2f583251a39 0x1c7c387846b0952)) (q (w 0x17dc813446b88de 0x1d3628d873591ea 0x247c80782b512f1 0x2ef23f7c23b0d46) (w 0x35fc2c8900f19ba 0x404c42047f38a36 0x12b443e87f302de 0x21ce0eb8904905f))) (q (q (w 0x219c5758cef1bca 0x1fbc417860307ca 0x1ac425688510476 0xf9642188130a36) (w 0x33bc6f2854710e5 0x180c3fb886715d6 0x8ec25687ef111a 0xf9442d88871032)) (q (w 0xf9628d8c3b0d62 0x21140ce817b1d45 0x214411d8a11037a 0x1943508b8b075e) (w 0x51419d8dab1086 0x11ac61d871f07ca 0x39a445f417b908e 0x1fca1f2c8230e9a)))) (q (q (q (w 0x12b465f82b512f2 0x210c1f288130476 0x1d36626878e87cb 0x56406e811b063a) (w 0x1a845c583af1056 0xcec1f2884300ca 0x5ec4238c3d028a 0x37638f846b1876)) (q (w 0x180c6d8865d1945 0x231a0bdc86510d6 0x198c1fc81731a1e 0x33a46d88cef101e) (w 0x166c33c8d0c87cb 0x3dbc1bc85df0622 0x111c3c289ac8fdf 0x236c4a28663088a))) (q (q (w 0x5cc2c48539118e 0xfe4202840f101e 0x12b41f286050fde 0x3a8a1f2c33b0a36) (w 0x6f4202819d003a 0x1943508b8b1422 0x20a200ec33b1b56 0x22fc11d801d07ca)) (q (w 0x30ec0bd8e69028a 0x2ac0de401d8e06 0x7940f18413061e 0x3a9c3bb8b2f0f56) (w 0x37945758cef0766 0x221c44686030476 0x374381801d10b6 0x11ac61d80530d62)))))))) (q (q (q (q (q (q (q (w 0xe4200ec84f0e3e 0x1c7a055c39b0082 0x304200ec01d0f2e 0x13c43ba87290c4a) (w 0x11d42d840dd85d6 0x3d3459f417b8cba 0xdf20cec10105e2 0x2d2c3c443e58036)) (q (w 0x5c4754441382b2 0x146c381873488d7 0x1c7c42b88130e6b 0x2a8413d85b68f2f) (w 0x1b8432e8db08f57 0x1c3c67c47ef8c06 0xde418a87288fe7 0x16241fc8d751bd6))) (q (q (w 0x303c19d8e6d0a72 0xbc45988ee504aa 0x5ec61947f78582 0x1fdc443860311be) (w 0x2cc41b58b2b1492 0xbc467282551dca 0x12b428d81af00a6 0x1c7c3f987970392)) (q (w 0x207a0bdc813003a 0x173c3f988830392 0xa1443e436b8a4a 0xbc43f788508a4b) (w 0x1e5c142886c8f2f 0x5ec0e487350a4a 0x1c7c3f9805306d6 0x19e44ca417b803a)))) (q (q (q (w 0x5ec40941c992ce 0x2a8436e847c82f7 0x7221b5c101167e 0xf8479941c9830e) (w 0x236c55080e3088a 0xcec0808ee51466 0x95c52445259b56 0x3edc029852484af)) (q (w 0xdf2292c17b0e3e 0x149218ac31500b6 0x1c82292c17b19ce 0x152c6dd87bb062a) (w 0x2a8423e844507c2 0xcec0808ee51466 0x1e5e02983159b56 0x211a3ddc1871089))) (q (q (w 0x146c3cb88450392 0x74292819d0e3e 0x10641cd417b82f6 0x259c80a844f01a2) (w 0x5ec0b584a9064a 0x7438f851b0fe6 0x35ec209401d909e 0x346080884102b2)) (q (w 0x400a0bdc6c91a51 0x1664139419d817e 0x132292c6d50393 0x7402990050e6a) (w 0x3c81589b6809b 0x113419889690a4a 0x19bc33a867d089e 0x165c2568c6b1856))))) (q (q (q (q (w 0x1c7c0268f3f0a36 0x13438f4053803a 0x25a40d38e82809b 0x19bc227844d001e) (w 0x32f42cb8af71856 0x8540e34599895a 0x28fc0ea8acf11ba 0x19c412f825d001e)) (q (w 0x342406888be8d93 0x26dc0fd82df1026 0x166428d8fab0a4a 0x1b2438f87f30f62) (w 0x1d5c02681870a06 0x742cb8053197a 0x136161826a803b 0x14b2029c77d0481))) (q (q (w 0x127424440d189b2 0x127c64e45258aaa 0x166638385b88a5b 0x1c7e22584950911) (w 0x3a39ac61d15f9 0x1c2c231477d97d6 0x1e5e00a81b688c7 0x3ab23d8c1931d55)) (q (w 0x400a3f7c1c50fa2 0x1c8c3d08f8709e6 0x20dc388883a89e7 0x22bc38888bc8fe7) (w 0x20be6cb89828fef 0x219e3838711117e 0x22ac382882f1161 0x1fbc3f987f710ce)))) (q (q (q (w 0x9aa3f7c1c50fa2 0x1a5460e85df1f5e 0x21ac4328e8b10c6 0x21a443087070e22) (w 0x9543e8828b0fde 0x279c42b47ef838a 0x3f6a3f7c7ef05e2 0xa2c808882b0fa2)) (q (w 0x1fce3f781c510a2 0x20ac27f898310ad 0x1f443f9870510aa 0x179a3f7c7ef038a) (w 0xf5c80b47f3876e 0x5a42ba47f7982a 0x1ec458f8280905f 0x219e12a80d301c6))) (q (q (w 0x21ae2df89f30b79 0x4da436c7031675 0x21ce06382a5028e 0x8fc4c548778da6) (w 0x1a1449288a1100a 0x2282457c42f09be 0xad40a38cd31f76 0x5140ab86a50da6)) (q (w 0x161c2188175085e 0xb8a46ec50f0b16 0x37bc152859f04e2 0x122c33683830da6) (w 0x11446698877091a 0x162c0b785870d4a 0x237442582e38a1e 0x51442548dd828a)))))) (q (q (q (q (q (w 0x10c40ba858a91c3 0x51c36941758b0e 0x51c5a886d691e3 0x17241fc858b02ea) (w 0x202c404880f0c06 0xb8c2c3842f0862 0x20146698de31676 0xea4217843111ba)) (q (w 0x51e0a2850f0b0e 0x4dc245800d06c5 0x5d636982a510e6 0x1a942c588f119a5) (w 0x143c78b42a58a1e 0x1a2c43b8d0285c7 0x2384669817582ea 0x51c171843902e2))) (q (q (w 0x161c35283a70752 0x5d20a3c50f0b16 0x143c2c586a50752 0x51442582a519a6) (w 0x10c40ab88ae82eb 0x161c2c5817510a6 0x51e0a381450a1e 0x51c424844d15ed)) (q (w 0x46c5ef837e828f 0xa9600e884882eb 0xa92171c1630ff5 0xd342444439828a) (w 0xf9c1e283aa8b17 0x180c76d86e09017 0x16740f889f490e7 0x154c24e858a90ef)))) (q (q (q (w 0x12742a98c268b17 0x23763448d9c915f 0x1492478c54f028d 0x136c2b045258d12) (w 0x1b9226dc48b091e 0x347a2b0c5430c12 0x46a47ac62706b2 0xaec6f540138026)) (q (w 0x2f6c1d149058592 0x8ac3bd8d370a7e 0xc2c18682c90576 0x2dcc3ba491b98b2) (w 0x1554780491d98ba 0x1a8c38c491f8d12 0x71a498c6d70daa 0x25160c4859f0046))) (q (q (w 0x348a4aac68315f9 0x2d1a4aecf790096 0x77c0db4979859a 0x26b627583a2934b) (w 0x26ba4d8cb6d0619 0x4c08d82590062 0x2ccc4d8827f0506 0x27ce38885b89373)) (q (w 0x17a2503c40f1449 0x2c322f4c77b0fba 0x1a647844a118a82 0x288616283089433) (w 0x28965508b2908f9 0x28a62228545118d 0x291e0a2801d1121 0x2cf2524c2c504d5))))) (q (q (q (q (w 0x23942924a558ab6 0xed47744a6d8aaa 0x2b2631d88ee9553 0x1522566c3bb1bbd) (w 0x155446e45499216 0x242e3518d7891bb 0x323256ac521198d 0x3bc3a34ae58a56)) (q (w 0xa3a575c25501b6 0x36c7794af79de2 0x68419f85b695fb 0x2c361f383628b6f) (w 0x233e18985e1119d 0x16c2587c10d0925 0x2a6258ec5b3180e 0x177c4ed4b258aaa))) (q (q (w 0x8fc0b1830e9653 0x2d0628e8c569677 0x1a541788a1b19ad 0x11142a283b09437) (w 0x37c06985070e52 0xec63db80e301ce 0x233a5a3cf9d06c1 0x39439448cf8a02)) (q (w 0x86c3184b5181aa 0x11a25b0c5c30b7a 0x12542324b638932 0x2df627b856e96db) (w 0x11925c4c68317d1 0x14ec2b74ba1895e 0x154c6534ba38816 0x2ede2a78ca6974b)))) (q (q (q (w 0x1aa435589ef1a3d 0x1c2463b861b0ce6 0x2f1e32f847a93df 0x11725efc6a92039) (w 0x1c0c0a34c07887e 0x26164c289b4828f 0x305677b86091579 0x329c084897d001d)) (q (w 0x1c824bec49b091a 0xb2c35e4c2181a6 0x2a7e0b48a9e9847 0x514613c4f71189) (w 0x30ee27d85769857 0xd6439a4c478806 0x24945448e0e9897 0x31461928c80924b))) (q (q (w 0x25ba646c5ed0b35 0x8ec7f74c5198a2 0x288611d8a20996f 0x2d8a65fc53f08f9) (w 0x73c3184b638896 0x134c1f68968998f 0x1a2c2258bf5091e 0x16f41f9848899bb)) (q (w 0xfcc2454ce98d16 0x3ea45f44cef87de 0x1a2c1ac8aae99ef 0x33e628c8f6a955f) (w 0x34360f281dd061d 0x23ca4ebc05513ad 0x136409c4d1d85d2 0x136622784688273))))))) (q (q (q (q (w 0x347e1ab80730729 0x1af2694c3db1c8d 0x2922168c2d10bc6 0x1441204d3784aa) (w 0x1dc4394877f01fe 0xc3c18581ff0ef2 0x1dfe2ed8e7c80a3 0x15dc2b983d70829)) (q (w 0x35ce3ee85e69acb 0x53e0a78a9d02a9 0xc3a18ec3af0639 0x340a54ec2cb02ba) (w 0x1c442c34d798a9e 0xd4c7ad4d7b883e 0x360628a84669aff 0xc944b786790b3d))) (q (q (w 0x128c6fa4d87895e 0x165c70781229b33 0x366e041839a8247 0x21626dac2cb1849) (w 0x1c245bc4dc5814e 0x37be1128e7096f3 0x37ce27b85c50aed 0x14ca6fcc109091d)) (q (w 0x32926ffc3a50752 0x2c342454ca58656 0xe9c29080989c0f 0x88611080a68133) (w 0x3692710c21f03a9 0x37ec6d64e47856a 0x19640fa8e209d07 0x1632710c2a30cb6)))) (w 0x2b4c0674d499a92 0xcf8d02 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(9,17593863946245),(14,139102516093015),(15,7674638256168252850309),(18,98967322140813),(38,29140413874205),(40,18610956659194675678103867431114129412),(41,33852062992223840661471248),(47,22541666271249),(52,8486403092796035375156),(53,959381083329708168),(54,66527433515093),(55,689131017068421252),(72,4169401059305471606813),(76,8301958159064376688773),(84,76775866424604137023193254),(85,972891882211803271),(87,10470228053),(96,9298239984823329423493),(101,12081062043),(103,77380661416341023655182433),(104,9298167940976408625307),(110,255041944553879913374261854212),(122,3099287206958198734852),(135,47832111587335),(145,1121527164602138726),(146,1144030862040801305),(151,68726725247027),(152,8117414171977022857356),(153,75566055071188231870718099),(156,121508518387858),(158,68723637968928),(159,4161142813),(161,7859249834636969582737),(162,16979255381),(163,9408979012007554146520),(165,39881383643390443131807643919503704200),(167,76170444013856571874582668),(168,8744680027829260558468),(173,83569393541149),(175,5756068777312087449624),(181,1080990367828877417),(186,40878264097695863098152565067800059912),(189,9482765988849933254824),(192,1315111018065862660),(202,468400752277250055),(203,8486403077402872586264),(206,3099179118368454131716),(216,69520614010084332227272737),(217,508960090515644445),(218,8523833382),(226,16711360564),(228,1067461426200092850),(230,220455974060076),(240,4169432591649823129647),(243,1062973768954421416),(247,7583686688),(258,3355828239),(260,633902378359595182179548192902),(272,131405465116806),(275,8855473069064907989020),(280,9335047906772287815708),(282,32988368936977),(291,15052980062794308763721),(294,9445818463005818855569),(299,265741517757497350),(310,10133848102),(315,47834259169287),(316,1144000077460652117),(334,224855967047733),(335,88520953921552),(338,139096341798996),(342,954878033323925636),(343,118211795779737),(344,9445881518899099820187),(351,68725651234845),(360,563012082002665501),(361,37478951172067865758367772),(364,257522661221307970810777108496),(368,990909029835964617),(369,9663946777),(371,815249949046530182),(374,160531650773029),(381,2080959),(382,1035950524204638342),(387,77380144799411770624311449),(394,38085000704551694606344217),(396,131954818097257),(398,1459212464192790532),(403,900782054391398432),(426,1013428127148482695),(437,4685941425714160517145),(439,8892344063958369771673),(440,9445881522747726225598),(443,8892344063958235553945),(455,1153058410315030729),(465,224306412503116),(472,1002769818758124531896023425049),(476,761194109200662556),(478,508963939007668229),(479,34155475169369097838641184),(488,1139523419156750481),(494,1035937871296798745),(495,14610384303066133938244),(497,38387453479846891496267846),(498,468414498118631429),(500,109959283810407),(521,508932048606666758),(523,33853465129440271045066768),(524,123709689569481),(540,16979533911),(541,594278926672802243065335120008),(542,8855473066865884733464),(545,3136320334185749331972),(548,14757823148216879308818),(561,9335174030110903410785),(565,68010268698602296885616785),(568,9335025395928359600324),(569,121502545084448),(577,436895898602676292),(581,999917878962077846),(584,138554573168781),(613,4169369527510876028957),(615,9335092916379678318617),(616,572007736318550042),(620,118761551593619),(621,628947897159993720095716720790),(622,1157563659545469103),(623,1153058410315129033),(624,117661972979867),(625,9076816018191838306482),(630,9334863232799689334808),(632,27112497196),(633,309513120224685471118810726404),(638,7859249834636835233928),(641,127006747828393),(644,8301759996829528211484),(658,9408852905719624179910),(662,140204444491991),(664,1135030266232471708),(667,4132561606655657492524),(676,3542202753600629358668),(678,12913288357382778961998),(686,9445872513350387900629),(687,139653010940118),(688,572019281593229374),(689,130857387475110),(694,132503634845865),(696,68010047270111171421732997),(709,9076811512392852299977),(714,9408965512751395758175),(716,1148554809681125592),(720,129756533653668),(723,4095650118955552137298),(731,495453140528209927),(732,140754200355032),(736,1148557009912176828),(738,68725181653069),(756,4575283464424686731308),(777,490925348289396781),(778,906210496653181138927253831743),(786,218258896773124),(800,34156139369251540314693640),(806,2804229396311381688324),(846,77380660763244850986950681),(847,9445881521099398504638),(848,31435871731112847029379097),(857,1819522972827066400),(863,8117414157133615865989),(868,571996609137181507137266024580),(877,1148557009912299708),(884,224853684854790),(885,9482775003198496850098),(892,1153061708313116862),(893,108313439240333),(910,53332622876701),(911,9076811516241478590662),(912,216055242866692),(913,218254266122244),(914,7231686686777123766325),(915,213858904293420),(916,222652312633348),(917,131954817900625),(918,224851335888900),(919,1751914000486121476),(920,4169459609948582707241),(922,1108018014988132550),(923,3350793),(925,47834259333127),(926,1013398437112283152),(927,3318037),(928,3350805),(930,3252503),(931,25994192743172843956649988),(932,3318039),(933,3350807),(934,1463717709329129476),(936,3318043),(937,9408979023553701355741),(938,10847144917140509089798),(939,139103388934313),(940,140203907670055),(941,88520954478620),(943,132504305901737),(944,3252517),(945,6678460013747397894226),(947,3350821),(949,3252519),(951,3350823),(952,216057927548972),(953,213861052039244),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(958,7969930299079226704006),(959,4464440855001540362265),(960,18610672678221916912980718385530798089),(962,468430992672219143),(963,508946894631018513),(964,1819516374951919645),(965,3252549),(966,3318085),(968,139103322218702),(970,3252551),(971,3837138962656239099909),(972,3318087),(974,220458121805900),(975,222657145061452),(976,217709342736460),(977,9408979020802975932597),(978,27381252195),(979,26374619235),(980,8523726907),(981,4058752127208035762239),(982,3318097),(983,14942322109752514502662),(984,2140020493476518051844),(986,34156250045217882449068076),(987,3318109),(988,11342651444),(989,11342749748),(992,702640708921819161),(993,4422080338314117699579800034803847),(995,9445881522747390468275),(996,1148557009374421024),(997,3252585),(998,10268082216),(1000,138548934582325),(1003,1085491219550249096),(1004,1324114371378741267),(1005,2990417),(1009,1085491218744549509),(1010,436899747228983321),(1013,1153054011731747021),(1014,77380661434362018832048285),(1015,1157563659410702489),(1016,9076883578784056729766),(1017,1639371844329447468),(1018,1148557009912316090),(1019,3837386685927398170694),(1022,120960776315013),(1023,9445872513898734067886),(1024,9445818464104860745873),(1029,130306759336135),(1030,8301940149613870915734),(1047,53332622835729),(1068,7674552683927042113669),(1075,14646976032443782733849),(1077,9076870067985174610088),(1078,631425893449107672498691563726),(1079,92370185085062),(1080,124258572869796),(1081,4685981958661636341798),(1083,1062973768954347661),(1084,77380661308244735987212496),(1111,9445746393866841956512),(1123,463922444504809545),(1124,463924093772251215),(1125,69827377741886),(1126,51682885672982),(1127,563012081533165641),(1128,69825297276990),(1129,110511187443849),(1130,13825794191),(1131,9408812373322977894598),(1132,468430990793293846),(1133,463922444504735766),(1134,1148557009174143191),(1135,572024230469492798),(1136,16980295765),(1137,14647106647829904506884),(1138,1153061708313116883),(1139,1153060609606951132),(1140,77380661420846272550281435),(1141,8117549265122436989068),(1142,8254898198),(1143,97926828689898649003040838),(1144,9445872500154771898583),(1145,4161183766),(1146,1148544913740849359),(1147,9408839395470833500310),(1148,131406270963909),(1149,972894631594893445),(1150,1148557009912430812),(1151,9445872497403442348204),(1152,1067469668241768532),(1153,977347095474798616),(1154,38388006886672702141603886),(1155,8744680039376146169992),(1156,10469777441),(1157,140204713058492),(1158,131949516365927),(1159,140204713124056),(1160,977365238222078024),(1161,8191322753158112985223),(1162,1040449724912705683),(1163,572017632124526614),(1164,968384434159108228),(1165,37782510923154715951964177),(1166,1783494178089844768),(1167,1148557008301646014),(1168,126451958292585),(1169,5132068656567198261872026636910624),(1170,9187591007089449050137),(1171,1153060609002799292),(1172,2109610787862593415526467190202438),(1173,3320765255823988736044),(1174,77077913330979720920457388),(1175,120960709206169),(1176,76473708756679523212951740),(1177,8855473082259047522356),(1178,139105066664108),(1179,1148550411634335919),(1180,1139529467276443805),(1181,121510330744989),(1182,1121523315238314152),(1183,9445872508950931939516),(1184,9445872508949925167261),(1185,76171182090802696644034728),(1186,1017910284151734405),(1187,8117526769666369167529),(1188,9297843613625530097688),(1189,4612109407376003186714),(1190,508967237542551593),(1191,1139543212849635536),(1192,9335052421375286984858),(1193,77380587521269540660576461),(1194,136905171460294),(1195,139103053660317),(1196,9445872513899069612189),(1197,508960090515800137),(1198,140203907670151),(1199,118207768879236),(1200,84122774044758),(1201,1040445326731427912),(1202,563017030140600349),(1203,1013430876733325513),(1204,119861063303365),(1205,92363875885065),(1206,9371959420870940672028),(1207,118761551708361),(1208,7933005263191407771793),(1209,62126568054816),(1210,69826572001312),(1211,28412966872730374540148740),(1212,562979093835259945),(1213,972891882211803145),(1214,9076798001594171539609),(1215,1153058410315030681),(1216,8707881132868618485957),(1217,69827377725500),(1218,1135039062661013700),(1219,8855455092055700259016),(1220,1135039063399170237),(1221,8523218976),(1222,1139529467276443853),(1223,8117549295912521187534),(1224,8523235366),(1225,69827377725493),(1226,124259109773476),(1227,117112150016204),(1228,9076816018191502762162),(1229,1144052860663316655),(1230,201766424133708),(1231,33854018585810625662386222),(1232,1080917243191697440),(1233,216058263093292),(1234,3837197513300155637798),(1235,8523595814),(1236,572013784035156009),(1237,9445881522749001547998),(1238,15053106167432971141196),(1239,2140029502323630850052),(1240,34088014839830),(1241,3320792278522472734724),(1242,1135039062660972740),(1243,139100905971886),(1244,279247368300470294),(1245,9298240001319292731525),(1246,4026966052),(1247,572010484829143110),(1248,201764276387884),(1249,99517816225964),(1250,139103389196489),(1251,139103389196452),(1252,9335160511064274591891),(1253,108308070047826),(1254,4161183782),(1255,139100905914525),(1256,62128917037073),(1257,122602056810528),(1258,3320765255824928448516),(1259,40134322102279),(1260,1819516376025833504),(1261,69827377856604),(1262,8523259942),(1263,9335160511064878760114),(1264,139103388934308),(1265,139104127500494),(1266,53332622934041),(1267,141304358969440),(1268,140204578291884),(1269,508960090381426720),(1270,1153054011731607725),(1271,9408924972110761935017),(1272,11879637126),(1273,1121528813870391512),(1274,1062973768954380456),(1275,108312969494662),(1276,68723637919776),(1277,118761685950660),(1278,68723033899040),(1279,563003283292422169),(1280,83015275585544),(1281,508946892819054600),(1282,9335174030111373131952),(1283,508963937396793361),(1284,4169401049959085973529),(1285,51682885550105),(1286,3557081110),(1287,572010484829044761),(1288,4685981958111478079561),(1289,68727664943149),(1290,508960090515644448),(1291,69823731201487537983512728),(1292,4612240023311276949550),(1293,69827377897532),(1294,118761551708253),(1295,98966516178969),(1296,563012079989465129),(1297,130300517498972),(1298,5192928283521803164900275335512086),(1299,10201243701),(1300,572013783632502857),(1301,1017903684128571477),(1302,103912238432348),(1303,572019281592918041),(1304,436871705521209361),(1305,47834259308569),(1306,47834460635161),(1307,563017029805252677),(1308,572010484829126688),(1309,436900845800652817),(1310,4132561614353581309996),(1311,1040433780048076967),(1312,12080291865),(1313,224857711657009),(1314,8338883194402104443012),(1315,1139533859148005463),(1316,68723033915428),(1317,4169432588350818664516),(1318,436899746758729745),(1319,72541747719786263180804128),(1320,495453140528119846),(1321,53332488560657),(1322,140202699579596),(1323,103915996954781),(1324,68725651431484),(1325,563000536661000252),(1326,1157565308677881968),(1327,1157562001888608368),(1328,900805697582309448),(1329,1747420847360221188),(1330,18135842874295424141901830),(1331,124258572673188),(1332,3837251556495415623705),(1333,11208220725),(1334,77380661366794279854874822),(1335,954875284611965093),(1336,1139532216055480524),(1337,7969714099905612619909),(1338,47834460635158),(1339,9445881522749001547966),(1340,1819524076029780000),(1341,8338883196601329025156),(1342,563017031214342189),(1343,136905372737751),(1344,139103053717710),(1345,117112149426308),(1346,99516876472454),(1347,1108009767241474203),(1348,463918595274252313),(1349,124259109470341),(1350,1017930624781140102),(1351,47833453846550),(1352,33854018585804027250196524),(1353,495453140528291910),(1354,8523849822),(1355,69827377766487),(1356,9076811516241478590614),(1357,4649007398023202455628),(1358,68722698199057),(1359,53330340814865),(1360,4058752127208035762198),(1361,9664471073),(1362,10469679157),(1363,4169432575156477370376),(1364,468425493705203782),(1365,1108012516356202662),(1366,136904701427878),(1367,8523409190731657134287),(1368,9076811514592278274246),(1369,1144046262788087982),(1370,38387490413869084560539692),(1371,222108932603936),(1372,495453140528185385),(1373,554003234286264390),(1374,69827377872990),(1375,77380144799411771631329440),(1376,9076870067985173766183),(1377,9076838540034976899143),(1378,118761551593565),(1379,77380144799411771899838671),(1380,6571780518979085598911168256720945),(1381,1035937873579024425),(1382,32946770778245046251143196),(1383,1108012517093875847),(1384,572025879736934494),(1386,68010268680581851062206621),(1387,1067447680156934276),(1388,9408852906269715513494),(1389,127008023036070),(1390,119860794826897),(1391,9372026932528314458153),(1392,463918595878494230),(1393,4058752127208035786790),(1394,1139548158437064861),(1395,8523368653936024158343),(1396,9408852906269715611798),(1397,3173222820734786797574),(1398,12913153249393756454975),(1399,131951059410985),(1400,1139540462862303355),(1401,6494006103054195196039),(1402,1108009767241400443),(1403,74961333821381195825619094),(1404,132506319429833),(1405,53330340872209),(1406,218258762801158),(1407,69827377872958),(1408,1134992877668343840),(1409,77380661402831873436532908),(1410,1135033560404377661),(1411,1135017067729715261),(1412,1080973869852729385),(1413,9408924968811891458255),(1414,1035942826683719814),(1415,609133602644441523648273203334),(1416,131400163344446),(1417,9261305965378909757502),(1418,6936791013411459964953),(1419,508960090381426713),(1420,7047444454062500708488),(1421,4169432588350818648072),(1422,807170154911494033511581073480),(1423,218254736023556),(1424,69825498669118),(1425,1837530776884428881),(1426,9408947486809692741782),(1427,31434395815928970195705864),(1428,130300651741276),(1429,18740564052033868079972358),(1430,62126433837088),(1431,4575283472122610548780),(1432,5838979091),(1433,4160954387),(1434,53332421550148),(1435,572010485097168925),(1436,572010485097603104),(1437,62126433706001),(1438,1148540514956067020),(1439,47833453936665),(1440,123709488275613),(1441,105015844151468),(1442,468430992672604201),(1443,633893310308999296356407574662),(1444,9408812373322977894601),(1445,222653050986502),(1446,8523227183),(1447,1139547610426384600),(1448,222656809082886),(1449,508960090381459488),(1450,328785314934104086),(1451,563003285440167968),(1452,120960709206217),(1453,68725651243067),(1454,9408965508355497582782),(1455,69827176046639),(1456,76775866424604137023455430),(1457,136903627808964),(1458,9408979023553701462238),(1459,9408979020803647135934),(1460,1139542110049312935),(1461,468430990793490473),(1462,8302025743299115630788),(1463,27491079413798),(1464,68725651152941),(1465,8389361723),(1466,3837386691975785865248),(1467,12818202662),(1468,9408924972110761820336),(1469,307037240588845604125068541956),(1470,563003286044188752),(1471,8523595835),(1472,130857387614409),(1473,1148550411634532553),(1474,120960709206212),(1475,12684083232),(1476,9187519004479382159494),(1477,3837283095438648746009),(1478,572024229395554336),(1479,69827377455136),(1480,3099287206958534279172),(1481,22542136057863),(1482,57177356419077),(1483,631425591586668718407550746814),(1484,972895727079120967),(1485,990911779286196430),(1486,572024229395554366),(1487,69826370846779),(1488,9187469457737461080260),(1489,4169401060405856100425),(1490,74357239914028594649227399),(1491,1837521980522930254),(1492,4132561614353581310013),(1493,3320796782122099744774),(1494,68725651497020),(1495,222105241526313),(1496,69822209974304),(1497,9408947493957323702462),(1498,9076798001594171441302),(1499,74357239927539943622721671),(1500,50583642480708),(1501,9335115471767049961629),(1502,139105066926284),(1503,999917878961037335),(1504,132505782591689),(1505,1153060609002537147),(1506,140204444541135),(1507,67625804152854),(1508,9408961006405741690977),(1509,68727664771101),(1510,68727664812061),(1511,1824027674583752780),(1512,1783495277937418316),(1513,136903963369685),(1514,7969916788280344584325),(1515,77078245480477032680317118),(1516,563003286044188704),(1517,563003284902903825),(1518,68725987065885),(1519,9408947487359716991154),(1520,981902929958609095),(1521,118211795820677),(1522,68727060406304),(1523,7969961828125110313095),(1524,9076838540037124849798),(1525,972891882211819653),(1526,224855832338438),(1527,468430989316923428),(1528,633902378359595187678180262094),(1529,1144052860663341242),(1530,8523395679932774531204),(1531,8117490733720645378193),(1532,9445881522748665798861),(1533,140204444623064),(1534,1144046262788169902),(1535,15053002578593220976646),(1536,3837359659931050475552),(1537,391853301903335431),(1538,38387158300415414703210521),(1539,50583374045252),(1540,33853944681730844303654916),(1541,4132561606656597205053),(1542,69519728665474378209755270),(1543,6912622639),(1544,56628204453895),(1545,255033179362054345897000714244),(1546,4686036006805034360880),(1547,1148538315999994054),(1548,42374132388109497791028127430919815206),(1549,1148554810150936802),(1550,68727664902197),(1551,1076486768202145926),(1552,1769943792292511748),(1553,68726725247005),(1554,8523317280),(1555,9372080965826292457557),(1556,905307647540011140),(1557,9371513496330056687701),(1558,40878426359450087458638502489129951382),(1559,13154680941),(1560,1153054009718317232),(1561,572019281996005438),(1562,1035937876733272169),(1563,16577495204),(1564,132506319233197),(1565,563003285104599072),(1566,1153060607123431581),(1567,15839584420),(1568,15839584452),(1569,15503040581),(1570,1040400239574032444),(1571,563003284903239712),(1572,136905171460193),(1573,1108018014988198095),(1574,1842020078028251140),(1575,232759931426677612220204130308),(1576,7969952817076155777156),(1577,1148557009912316094),(1578,123709823819977),(1579,123709823836373),(1580,563003285842878496),(1581,4612194978516762697760),(1582,68725651120160),(1583,9187564039927510933664),(1584,77380144799411771564171424),(1585,1126035162276708530),(1586,436899746758762521),(1587,1139547611097522392),(1588,626473225859204689792445423649),(1589,1013430876733325465),(1590,77380144799411771899830473),(1591,990910679573143685),(1592,77077913344508114605703313),(1593,9076883578784056991945),(1594,1148544913740783817),(1595,9445881521099398504670),(1596,9445881514501254799550),(1597,9445881516150522241214),(1598,7969930299079226761349),(1599,8523368657784919343254),(1600,950367285595668612),(1601,9335178530960543547549),(1602,2140029502325107499012),(1603,45943830283361617287807000),(1604,127007888842916),(1605,129756667912356),(1606,132506319429828),(1607,1035913686403563605),(1608,9076770979996205965462),(1609,1153060609539711189),(1610,118761551708365),(1611,34087612186641),(1612,1076417492459208774),(1613,1148554810687758552),(1614,140204444491992),(1615,67076786634805),(1616,69827377725469),(1617,69827176570983),(1618,123709555384525),(1619,9076798002144061571207),(1620,1121518367436087431),(1621,628947897750357090497287733383),(1622,9187519004481194483847),(1623,139104396001444),(1624,9445872513350387859624),(1625,40133852315665),(1626,633902378359608698477062373582),(1627,508963385493471268),(1628,1139528917520195737),(1629,8892303534860459868296),(1630,127007888580741),(1631,436896997912920086),(1632,1130525566757953671),(1633,34088887230489),(1634,123709353959581),(1635,1144046262788145325),(1636,118761551634579),(1637,572025879736934462),(1638,120960776315027),(1639,77380144857966262831538351),(1640,15503753380),(1641,1139534415481462938),(1642,972865490710093833),(1643,8523317296),(1644,9408852908469007302810),(1645,972894631460675782),(1646,571995099271341226138918895748),(1647,65289669010057028514816133),(1648,1071983719337238694),(1649,8523235350),(1650,8523259926),(1651,69824827269145),(1652,69823804983961882663182534),(1653,9076798003793396162695),(1654,1126036811544150194),(1655,1076479072627450006),(1656,1139543211976859805),(1657,1148557009375109277),(1658,9445881516149314232496),(1659,9076838540037124849815),(1660,77380144799408472895103136),(1661,53330475188253),(1662,9445881516149381390512),(1663,4990042282019735149658621567631494),(1664,10201260055),(1665,9076798003793396162710),(1666,1139543211373142217),(1667,8892344072204908527752),(1668,127002116546585),(1669,140204713058524),(1670,7315234848),(1671,8302025743848535490655),(1672,12483657775),(1673,51682885287958),(1674,1013422626637562001),(1675,3800254483357342154756),(1676,1144046262788145329),(1677,222105442828317),(1678,12818227222),(1679,8523332621290379026567),(1680,1837528577726980174),(1681,140203907670182),(1682,4685878361574743728172),(1683,1153058410315129045),(1684,30831113686912801507434502),(1685,9335174030110164943016),(1686,37783433377475084505653318),(1687,10201341985),(1688,224855832567814),(1689,563003285440069692),(1690,1080990362527146057),(1691,8389042212),(1692,9445872513898734149806),(1693,563017029805056045),(1694,1017926228882333860),(1695,2069045966237253913933491984211972),(1696,563000534983090213),(1697,131957436235919),(1698,563000534513369133),(1699,47834259144711),(1700,633893310382759229058416877628),(1701,24741763350557),(1702,1139534415213011097),(1703,139103388999853),(1704,14430150857),(1705,1148557009375518910),(1706,9335178463333262827537),(1707,4021858626415561875526),(1708,508960089374457885),(1709,631423777755100336306609701014),(1710,572025879535558743),(1711,563003285104230429),(1712,117270416693082401068769324),(1713,9076798001593970114583),(1714,831929559901807477600748306448),(1715,38085295888482371839295534),(1716,117112082866329),(1717,609138741169542762574323712134),(1718,120960574963913),(1719,51682885287961),(1720,1148554810352263394),(1721,1837530227933806636),(1722,222105442885678),(1723,508960089911697440),(1724,9076811514592278274198),(1725,75264524615086170844102863),(1726,572024230469156911),(1727,72846304040972139433107652),(1728,986407079945846941),(1729,1013427027636789384),(1730,2250741493063261241350),(1731,136903493492900),(1732,7416473907280978042962),(1733,1139543211977056432),(1734,77380144799411771630887057),(1735,139103322169557),(1736,1013428677710069917),(1737,117111478493331),(1738,1139547610426384537),(1739,6241632285),(1740,1139547611097391305),(1741,7969930299079092543621),(1742,9408979023553500029150),(1743,51682885672985),(1744,1153060607526084765),(1745,1080956277666537557),(1746,9335174030109628235964),(1747,995412079304810661),(1748,633902378470275652120437309614),(1749,463918595274121235),(1750,4094124070),(1751,57181517258799),(1752,4058752127208774099017),(1753,544757996422807953489852440646),(1754,69827377233949),(1755,9408924968811555397777),(1756,31133160660864922755940356),(1757,4649011904371877331020),(1758,1148538315932745878),(1759,309510702373046268248740380676),(1760,5838782483),(1761,563017029335531597),(1762,515045322442602434675325583493),(1763,1819524076835577909),(1764,1819524076835553324),(1765,906210496653181138926179958844),(1766,1747425245675167748),(1767,139652338819167),(1768,3837251556495415623687),(1769,391841756762791940),(1770,9408852905719624155286),(1771,77380144799411770892746909),(1772,307043285955930541509908742220),(1773,68727664771117),(1774,10256777048638680662034),(1775,29017651170518961356374044),(1776,999917878961578119),(1777,1040455223679312073),(1778,69826371084375),(1779,69826370846742),(1780,30830486416546749686530052),(1781,38386900045993434027507756),(1782,123709689569425),(1783,436883251869851673),(1784,124809335447748),(1785,563003285440143392),(1786,1139547611097399511),(1787,9482747966750479745108),(1788,74356907868128918665109651),(1789,30829305680793252013326340),(1790,37480131907821365579317276),(1791,1135030266232430748),(1792,1144037465621504206),(1793,7896165820435117293640),(1794,21761550277852453192908804),(1795,569519521424225367047592394886),(1796,1148557009912447198),(1797,4169459613798484222000),(1798,572017632325853246),(1799,136905774579814),(1800,77380144799411771899764896),(1801,222105375678496),(1802,3837359664329499680836),(1803,69827176136751),(1804,495453140527923222),(1805,495453140527947798),(1806,69825901010991),(1807,1139543211977023664),(1808,9445818447611515347120),(1809,954848888547090457),(1810,1067474069577007261),(1811,8191327264454791602311),(1812,549710667369995835210221011076),(1813,4686022496006420889679),(1814,572004986935435337),(1815,7231862353554427674757),(1816,103915929854108),(1817,9076838540038265684103),(1818,1040455773166313607),(1819,1918587497651042828292),(1820,1783478785128718412),(1821,13503521126143398363185),(1822,572019282331631663),(1823,85772108308513),(1824,47832916992025),(1825,963883583378350217),(1826,1108016365720846471),(1827,9335174030109628235837),(1828,463918595072925721),(1829,56629010014249),(1830,37783101318059662709833774),(1831,468430989316923400),(1832,572018181947047958),(1833,9445881521099197178046),(1834,38387158331941709458644996),(1835,3837138962656239230993),(1836,391851653038546966),(1837,1040401339421220889),(1838,6308945939),(1839,69825498636313),(1840,7969700589106730508424),(1841,69825297104934),(1842,9187491977934352736390),(1843,3320765255824324378668),(1844,572014334193623081),(1845,224854221955118),(1846,4685936917166730846270),(1847,7933036810931807658129),(1848,53330475089945),(1849,572014334193483817),(1850,161082346160172),(1851,68726725238869),(1852,122604069830694),(1853,56629009915926),(1854,3837251556495415607321),(1855,1035941177416278183),(1856,1148550411634598095),(1857,252558206309889687446362308612),(1858,3837161484502868164616),(1859,69827377856572),(1861,69827377897575),(1862,2576175538225075449395465706487852),(1863,4058752127208505663561),(1864,1035941177416278159),(1865,255033179472752825838554259460),(1866,31131979916107522685370393),(1867,77380661294670157846200361),(1868,2140029502324100751364),(1869,27203708975707365537005572),(1870,68723436593188),(1871,4161232934),(1872,572024229798355023),(1874,68725584339012),(1878,62126568210473),(1879,515043812096705396166329892889),(1880,68726725271643),(1881,15053106176229332729888),(1882,68726724976693),(1883,27203708975711765798461486),(1884,68727060545581),(1885,4169459613797343174701),(1886,508967238012370989),(1887,563003283896442905),(1888,436895898468458528),(1889,47830433603591),(1890,30829748429675369062522886),(1891,4169432579003291901989),(1892,4612235519711716900941),(1893,468426593351049284),(1894,887266307572621385),(1895,1819524072674279468),(1896,222109872152620),(1897,38387564232378275183771710),(1898,563017029469773901),(1899,572019281995743291),(1900,1040401339421220926),(1901,554003234286264358),(1902,68726725247029),(1903,3837386689776091471913),(1905,217707530534956),(1906,57181517570055),(1909,279256165802983465),(1910,4169432579004164341805),(1911,53330475032593),(1914,572025878663061566),(1915,508963938873499696),(1916,2619671861042153185284),(1917,51683154124822),(1918,468412297619251205),(1919,1842023930479697924),(1921,67623992074276),(1922,56630687973383),(1925,572010484829167641),(1926,15435374631),(1927,508966138500735024),(1928,572025878461669447),(1929,572025877991931983),(1930,76171182090807096301387908),(1932,132504910110884),(1933,68725584339004),(1934,139104396042404),(1935,8265145769249046364316),(1936,1013431426824650909),(1937,123709890871453),(1938,140204444623079),(1939,76473819464168312482922665),(1940,51682885386247),(1942,69521204585161854402232454),(1943,8389492795),(1947,8523825262),(1948,252568181091784311385539313736),(1949,252566065287064973457032888324),(1950,252566065287064975106300329988),(1952,16711491608),(1953,1040442028197036164),(1954,15053115173532311601228),(1955,88255421988844984502124548),(1957,594274089346039146732810502280),(1959,1947346557761512175194606942601220),(1960,508966138500743185),(1961,562996688169050163),(1962,139646366130263),(1963,69825095983126),(1964,53332488618009),(1966,1148541615004565708),(1967,619045283798338812550239895698),(1968,797199263834374224),(1969,76171182140351089174904989),(1970,37782363340203724858834988),(1971,9335070422577039343748),(1972,508960090381033489),(1974,33551455035462749084246022),(1975,508966138500743209),(1976,57177826205701),(1977,936859236565573641),(1978,1135044006637436952),(1979,123705863905296),(1980,140203907670214),(1981,31131979884579026288918532),(1982,283750966988161028),(1983,8892344063958369992857),(1984,391835709717291015),(1985,69825297096763),(1986,1639378441399410732),(1987,1783494178157273166),(1989,139105067212964),(1990,563000536124137532),(1991,1139543211977179300),(1992,1085491219885859022),(1993,123709890199580),(1994,132506252427473),(1995,119860794851527),(1996,16712130686),(1999,810742502202318983),(2000,463922444504473622),(2001,4464621033075992297545),(2002,544992182982221832),(2003,124258304303237),(2012,1153061709319610556),(2013,62126433763345),(2014,1085498917339480236),(2015,8486258962214796730392),(2016,609138741169542762574323712133),(2017,9445818463005819134127),(2018,1008892084880678937),(2019,1139540462795194525),(2020,131952670801969),(2021,2250741493062791380996),(2022,860291444757594268),(2023,1153060609606656157),(2024,69825901010985),(2025,9187518942350196416553),(2027,626465972009548977187404972164),(2028,626465972009548977187404972179),(2030,9445872513900143722677),(2031,119860593500357),(2033,1080990367828746281),(2034,7674777890300112208007),(2036,1148557009375469774),(2037,9445872513899808006341),(2038,4169459613796068098093),(2040,38085258954455229361668140),(2041,1157564207623544996),(2042,69825498415133),(2043,1121523314298577031),(2044,56628405936150),(2046,9371981909726180876393),(2047,53330475188249),(2049,3099179118368118587396),(2050,1139537711398584407),(2052,3837287601237500936200),(2054,1139547610426286176),(2058,1139531116745236676),(2060,534852968530387177593373868164),(2064,1564845),(2065,1153060609002856636),(2068,47830903496712),(2069,9076838540037728886919),(2070,122601385541654),(2071,1139543212782469326),(2073,222104100536349),(2075,436891499951816733),(2076,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596662 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2fea569c2590f61 0x8f472b4e898946 0x17641198644847b 0x16fc0258b468467) (w 0x1a0c26f859712aa 0x16fc02589f0968f 0x109c618404b8b7a 0x3374064867e93e3)) (q (w 0x112c233846909ae 0x312a064c5970d16 0x17b462044d78d16 0x312e00580c89863) (w 0x337660b8ceb06c5 0x1c8a110c3f50441 0x1222751c05b00aa 0x15da753c44b0936))) (q (q (w 0x25741b04ea982c2 0x239446b4eab9ef2 0x246a770c3eb07ce 0x17bc620491b82ce) (w 0xc9433c89b49dcf 0x1af2774c4af12de 0x180c7694c2f985e 0x3bc62058ea89da7)) (q (w 0x2752608c7851821 0x274a779c45d0036 0x2d2454049d389ce 0x170a780c44b16b2) (w 0x1a2c1a985970436 0x21b2316c62d0c62 0xf247f5486d8aaa 0x156c3448b649e0f)))) (q (q (q (w 0xc4c2414b658c42 0x185630a86e28907 0xde41c080330695 0x150c1fd856e9e13) (w 0x38d62cb8e349e2f 0x309263fc35f18fd 0xd440354f2b82ce 0x14e42ba406b80f2)) (q (w 0x1232799c48d1e63 0xb244954f358d16 0x1b8c55e820b1f06 0x76c1864f3f8d2a) (w 0xbc44dc8f2b1e93 0xc741be4f4d82ce 0x1aa45f8431d86fe 0x3d6e0ed89b897e3))) (q (q (w 0x26aa5fcc70117f1 0x1a8c37b8d39043e 0x3dae0b885889a73 0x3bba7c4c7011a71) (w 0xaac5a14f9b85e2 0x3ea617888729f3b 0x2d405c816d013d 0x26600580989f57)) (q (w 0x165c3ab4fad82de 0x9c1e583328eaf 0x3dd67ba8868804f 0x15b2610c0e31841) (w 0x15b632c86f30d56 0x2d0a1eac3d50fed 0x4320f4c2a303d2 0x15542448ad908a6))))) (q (q (q (q (w 0x37c41a47f78d12 0x82c4e04b43903a 0x379446586151f06 0x2f5a6f2c6950a8a) (w 0x26621f6c36107da 0xeac0ea899988aa 0x16740fa827297af 0x2a145464f838316)) (q (w 0x1942ed837c950b 0x277e22889de951b 0x9ca7d7c06d1095 0x34f216ec18b05ba) (w 0x2f7c1d54d3d8316 0x51440e4bdf8c4e 0x51442f4fb19036 0x23844244fb390ba))) (q (q (w 0x3ede06f88369f6b 0x1f441354fd5903e 0x3f863ee87f29fb7 0x20ea7f3c9690b35) (w 0x228a7f5c89501da 0x21227f7c897028a 0x11342344ffb81ce 0x3f9c0a88cd0a003)) (q (w 0x31020a8c59712d2 0x2aca1e5c3cf0796 0x13bc4a543cf9336 0x13244cf44418882) (w 0x1b84100863707c2 0x30741dd83090dc6 0x252e16289830d2a 0x3b9a4cdc2391539)))) (q (q (q (w 0x366c0c74a9d864a 0x7fc1d9892a9b37 0x2dcc187830b0d7a 0x369c78e4ee798ba) (w 0x26726d3c5eb1882 0x260c35c8dcb0776 0x1a5435d84c90d2a 0x267657f88cb07c2)) (q (w 0xa0a638c17118e1 0x372e0808b3f0b52 0x2c92803c1130615 0x1d541404b258d12) (w 0x1c0c69c475584fe 0x1bf2807c5232017 0x3266349865d1932 0x270671d8b4d1381))) (q (q (w 0xb2418481dd0d71 0x276c1d98d56a023 0x10c4374d579552 0x48a021c56307ee) (w 0x1c142dc41238b4a 0x51e2a8814690df 0x324a35fc16d0d7d 0x11445db4c938e1a)) (q (w 0x336e2578cda976f 0x35fa6fcc4531bf1 0x156c7704d7f893a 0x3c9e3358f269dc3) (w 0x1a82674c35919d1 0x7a471046a18ba6 0x404e2e88ab89c43 0x32fa572c6a315c9)))))) (q (q (q (q (q (w 0xbbc4d84cbf866e 0x30b66488c2c9363 0x29a31cc6391591 0x29e05d80b30426) (w 0x84e04684b70731 0x2b2644585cf116d 0x213a80bc42f16f1 0xedc326490d921a)) (q (w 0x3ac282845d0d7a 0x1c9476e501b8596 0x1c96162831108b6 0x38962488e25029d) (w 0x3d7237dc6fb029d 0x9dc7a74f5d98ea 0x1b449980db01de 0x30fa13bc8cd087e))) (q (q (w 0x389437d8277030a 0x84c27384c90862 0x2334188833508ba 0x203407b8d8914ea) (w 0x5141b4843f0aca 0x24ca109cda3050a 0x1b411380ed050a 0x3622113c2131b46)) (q (w 0x141422e880d0622 0x21ea13bcda3087e 0x5141dc8277050a 0x3cf2109c2131b46) (w 0x36c077880d01ee 0x16946d183690426 0x3b43dc4213844e 0x1f447dd42279b46)))) (q (q (q (w 0x55c41d83b90e7a 0x514109822702de 0x51442a42139b46 0x9de1098a26844f) (w 0x1e743df8d090a95 0x159422e850109de 0x29d446683db087e 0x46c18086ba8773)) (q (w 0xe401986610506 0x35422d8de91e76 0x23341ed83b901ca 0x89c1b48a750b4a) (w 0x1efc57682828773 0x13bc6df879d0072 0x3543b183db0a02 0x233453a843f01ca))) (q (q (w 0x15941dc8933030e 0x368c113836900da 0x204a13bc10104ee 0x2312109c2770426) (w 0x3de422e8f871a12 0x51453a83350686 0x3945f68c4d087e 0x6bc2ee87cb0fa6)) (q (w 0x84c2d283690c66 0x9de281831100da 0x186c5bc86870095 0x3a1a1a1c2851052) (w 0xd0c4138273056a 0x1b242ef8277050a 0x61c61c8fa7187e 0x165c109842f028a))))) (q (q (q (q (w 0x151c7c3885484ef 0xcd4188845d08ee 0x10fc0a2836f06ee 0x1a5464f43438426) (w 0x5141a18827102e 0x1e9c3e583b9887e 0x18cc0d785dd0f9e 0x1b41b482770b4a)) (q (w 0x3d744f746c98426 0x15444f746fb9052 0x1cf414e887c8e7b 0x1bec1b7834f0756) (w 0x1f4c2cb8f190d92 0x84c31981af0bba 0x1b41b482770b4a 0x21f469b88c48d93))) (q (q (w 0x20a21a1c1450686 0x348a1a1c3430772 0x5dc1a18b79037e 0x1e9c3e5842f0d92) (w 0x18cc0d785dd0f9e 0x16941b4806d0426 0x9dc520434384ee 0xd3c02142778686)) (q (w 0xd0e1908c308087 0x16221a7cd091025 0xd3c1dcc4b70eb6 0x139c2828f390a72) (w 0xda42b284c71de6 0x3b542d28213085e 0xd3e21f8f130d2a 0x10a1dcc5650771)))) (q (q (q (w 0x3ce429c83ab0c3a 0x1694109842f06d2 0x10fc78986951daa 0x39dc0f28de48087) (w 0x3c4c1a780431e36 0x18cc21f8343044e 0x10e13b85a50426 0x3c6c73b8c0b1771)) (q (w 0x215a13bc39f09de 0x10c2cb83ab18ea 0x16fc107886a869f 0xd0c1a746c98caa) (w 0x1aa4474434f8426 0xd3c42b86fb8e12 0x2fb2021c0430426 0x370c3e286611a8e))) (q (q (w 0x29d41ed8dbb0a96 0x231421f85651b3e 0xd3e4148101028a 0x11743ad850510a9) (w 0xd9c1888049024e 0x12dc046836f06ee 0x10fc0a2846f0aca 0x174442740498426)) (q (w 0x12439ec8430a97 0x10c40983a900da 0xbc46e58c048093 0x215c024876380da) (w 0x3947a7404986d2 0x1b42d483451b82 0xd160808a751b3e 0x10c1b48565109e))))))) (q (q (q (q (q (q (w 0x3c1480d479d898e 0x204a3d3c43f01b2 0x20b23dcc79d050a 0x218c18387a702de) (w 0x20e23dfc369102a 0xc1c404816f1336 0x174441084b71b1a 0x21d414e87d28f8b)) (q (w 0xc1a14ec06d0bba 0x1c242b288130eb6 0x1ee414e87a70aa2 0x1b43ce87c50f7e) (w 0x1c24021863306d2 0x89c02485510426 0xa7639183de8093 0xc1e27385050771))) (q (q (w 0x1dcc55a89051ac1 0xee63cf8dc90c1e 0xd3a1efc5a71579 0x18cc1b4870904ee) (w 0x22e21a7c2270426 0x9dc0218565068a 0x89c1b482130c66 0x1dce67a83aa8b4f)) (q (w 0x84c4f880490b4e 0x169c3b988288b4f 0xd3c024821313e2 0x26c47c3891c8b4f) (w 0x20242ee81630f96 0x367c519834507b6 0x9dc21f806d0202 0x18cc11380430aca)))) (q (q (q (w 0x93c40983690426 0x36e21a2c2130b4e 0x39406a82811ea6 0x1b413b8a750b52) (w 0x20544318101087e 0x84c3198369068a 0x8d21a2c2270086 0xda43b142358592)) (q (w 0xbc480883b88b4f 0x3c4c2d38821152a 0xd1434a82771daa 0x84c3198369087e) (w 0x3d921a2c2270086 0xa0c14a86b70326 0x177c0ea88ed2022 0x19444f682e90422))) (q (q (w 0x55c75742118df2 0x14e421783211bae 0x33d431082108773 0xd3c7fe83b90756) (w 0xf6c07088390b4e 0x10bc6cf8a750a72 0x89c0d780490426 0xd142e888210202)) (q (w 0x213a108c04300da 0x139c58543458086 0xc44190845d0756 0xcd41b78f7f1ffa) (w 0x84c21f847707be 0x12dc11380490086 0xc1a021c06d0422 0x8441138213085e))))) (q (q (q (q (w 0xddc42140498a72 0x10c024845d0622 0x17441088213087e 0x16fa021c34500da) (w 0x1a1c33989e9041e 0x1bec7ca89ec8093 0x3032107c7090c36 0x10ac19980090046)) (q (w 0x17bc3af81850cb6 0x73c1078c350496 0xfa4427420f8e12 0x10c1f4806c8423) (w 0x11bc2ab8eab109e 0x24dc4f442138086 0x1c2430d8c770df2 0x17b40df8a7a860f))) (q (q (w 0x167a0dfc6510cb2 0x6fc21583330382 0x27a400486f30cda 0x1be422c8217035a) (w 0x14447ed41bf8e12 0x209a1a2c255028a 0x5541a7c16f1492 0xaac172813701ce)) (q (w 0x1a412a834519b2 0x1bcc61b8177030e 0xeac199809d0d52 0x51420f842b086a) (w 0x1be44728307186a 0x10c10782130e12 0x24006845900da 0xb961a28cd8826f)))) (q (q (q (w 0x14d4073834f0299 0x2a921a7c25508b2 0x2c2c2c684c102de 0x1a417283ab069e) (w 0x2742cf8177030e 0x93c7ce866d0666 0x19642b68e210bda 0x11bc00481370ca2)) (q (w 0xc1c61a868d028a 0x84c38486f911ca 0x11640368043041e 0x87412780a4826f) (w 0x29620f83f70cb2 0x3c55283450265 0x5dc0c3818900d2 0x1b402183ab186a))) (q (q (w 0x1a42888aa4843b 0x7a47ce827319b2 0x19c42cf8333128a 0x1aa4379866d043a) (w 0xd943f580a50756 0x1be447281bf026e 0xc1c61a870908de 0x10c22c820f0426)) (q (w 0x173c41c40a580da 0x6fe07681379062 0x9c0a9421d80da 0x144466c86790b3e) (w 0x1a2172c2a30556 0xeac172821d04e6 0xa8c10983070c42 0x29431181d50552)))))) (q (q (q (q (q (w 0x1b40218459041e 0x31c404e815285cb 0x624034821d068a 0xa8c1728177030e) (w 0x188c0ea8c350556 0xc1c05286210756 0x10c22c820f0426 0x4d410e409d80da)) (q (w 0x14440df41358086 0x61c034813519b2 0xeac31181d5186a 0x19bc18380a50c42) (w 0x1164107809d1606 0x1c2403680430426 0x19240048c0c826b 0x30dc2ce83330046))) (q (q (w 0x274581866d026a 0x84c1838c350e12 0x10c0368459041e 0x1a204ec0a50c46) (w 0x1304142816f043a 0x11bc346858d0b0e 0x30d404e87090856 0x11641078213060e)) (q (w 0x1a2052c04300da 0x4dc2d1818701da 0x17b40528521078e 0x84c1838c35013a) (w 0x10c0368459041e 0x276021884680d3 0x2742ea806910a1 0x1754428406980da)))) (q (q (q (w 0x29609584d0813b 0x165c28181871489 0x4d618c806c8257 0x6fe3f48f450c29) (w 0x1f744ed8d3b0bcd 0x3bc06d8d3109e6 0x10fc39d420f8d2a 0x2eaa109c043108e)) (q (w 0x9dc34a8f131daa 0x4d4319843f111a 0x876021821300d2 0xdb407280d50539) (w 0x10fc10e8a33066e 0x215a10ec21300da 0x83c422406980d2 0x3b5421f8f13050a))) (q (q (w 0x4aa107c6330d2a 0x2cc440b872d0022 0x83c17881bf1296 0x3c4c2d2863308b2) (w 0x210c34a8ed5087e 0x84c10e806d0bb6 0x211c0348043026a 0x213c0a288550086)) (q (w 0x10c423806d0b9e 0x3a1c0f189bc8087 0x13dc35d4069859a 0x135c6f18fde8257) (w 0x132435d41359afe 0x155480541bf8d2e 0x46c07e8bec841f 0x2f441d18ea30427))))) (q (q (q (q (w 0x100c760421d8a86 0x16c02a8b7a850b 0x13dc0b383a30426 0x2fb214ec4f509d2) (w 0x6da151c21300aa 0xca42cf42e596de 0xd16085800e860f 0xa6614c829704fd)) (q (w 0x220a1a7c68b1555 0x361c44e88a91512 0x6341988b6319a2 0xeac1ae873486cb) (w 0xdb63418597191a 0x329a1b7c2bb1ec9 0x1b221bbc6890aaa 0x16f40c68187055a))) (q (q (w 0x310461f85970d16 0xab60ae8c96830f 0x4045198d2908f1 0x3e045a886b28773) (w 0x51400e889287d3 0x10842a9858887ef 0x122421283628843 0x19ac1d285871982)) (q (w 0x153c1d544258cea 0x13061ed8f10896f 0x2af2268c1411305 0x163a274c3d907ae) (w 0x1a1426f45039dc2 0xf34620456d8e0e 0x16a631489e88b4f 0x17762e6819b1f51)))) (q (q (q (w 0x137a30ac083024d 0x2362324c6810e0e 0x1b262e886b38336 0x259a39acad517c1) (w 0x245a39dc44d0a1a 0x2478a475f8b5e 0x165c5b08be9074a 0x1dce1b08be88ec7)) (q (w 0x3e8206ecc0f01b9 0x33a3cec1010a82 0x166a067c7050c36 0x31aa3d3c321120e) (w 0x2ba23dcc44d0a1a 0x1efe250810908a6 0x262c5a68b4b1a35 0x59c7958f4d01fa))) (q (q (w 0x2c4c4b183aa8f8b 0x139c55486d30d4a 0x18cc59187190aee 0x1fa41d6834b1c76) (w 0x1db43b787770f32 0x2e740c881a30ed2 0xb4c14d8dad0f52 0x1b64346856510aa)) (q (w 0x76c5908e5f056a 0x2d347a680fd1b0a 0x3cac1788b331316 0x1db62d287c502ce) (w 0x39343b7c4fb0d6d 0xaec5ce89c11256 0x16943b6869515fe 0x76c1788b21169a)))))))) (q (q (q (q (q (q (q (w 0x213c79581671316 0x1f2e1a883988edb 0x30ea3e7cbed17fd 0x14fc29d83a31646) (w 0x165432147d19d66 0x40241bf45958ade 0x1f7c3f087771d46 0xd8c55847d38c2e)) (q (w 0x20360b38b568fc3 0x9fa40bc22d1ce1 0xcb42364863951e 0x21d65a88778865b) (w 0x265243dc0891cc1 0x8633c8c810042 0x59c43ec4f713d5 0x23a60b08d5e919b))) (q (q (w 0x2fa2482c6651689 0x366a483ce43159e 0x31044da81f3078a 0x13dc603493399a2) (w 0x25165e28eaa926f 0x258e27080cb0cfd 0x15d24b3c77b1fc1 0x17bc126499b87f6)) (q (w 0xe8c2f38e76849b 0x343474349c18fba 0x27be2ed8b8a93d3 0xeaa4f8c4ff18c9) (w 0x186c37d87090fd6 0x124c2dd86fc8fd7 0x2906351871a8b77 0x15da43dc4a510f5)))) (q (q (q (w 0x2d945404a459dce 0x3a8c71c4a759f12 0x15bc1d986b694f7 0x10cc0a14a8f89f6) (w 0x2aae2b389288287 0xc6a574c2ef0e4d 0x178c1194aed8036 0x120e32f84828467)) (q (w 0x2b5a589c53d1c99 0x2efc1414ad783ee 0xbc40cd85d11ce6 0x2d8e28e8f6a96af) (w 0x1cd25b7c3a917e1 0x96c3aa4735893a 0x4047288d6e96f7 0xfc61f88e909717))) (q (q (w 0x2eae41d80e11045 0xe5a5dcc6ad0565 0xb92405c59b1016 0x155c55f42e58326) (w 0x2efe2ab8e10957f 0x1a1c30d859710d5 0x2ffe6a9889e97e3 0x28da2d8c3db0b61)) (q (w 0x6d43704a37876a 0x21520dac2f10336 0x2e941d54c05803a 0x165c61c4ba5976e) (w 0x1a1c35486f6980f 0x303627c88989817 0xa3a4a9c70f12a5 0x3b8a61ac127010e))))) (q (q (q (q (w 0x1cfc0798b3105de 0x640bf87650ec2 0x1cfe794897682ff 0x190a3b2c167061d) (w 0x31fa4bbc3791586 0x96c5694ac38216 0x2cc62ac8b6e95a7 0x25ba61bc8e110a9)) (q (w 0x186c0914c39895e 0x319635483aa9877 0x6b2635c4b51099 0x39c4484c8d842e) (w 0x67c6d7820c992f 0x327e17b82050c1e 0x183c0cf8b4d0419 0x2252102c2f7040a))) (q (q (w 0x2d6a106c01d028a 0xedc60442bd857a 0x24541a9901896b7 0x80c7bd4cf5894a) (w 0x34a612a88f30502 0x34c61028ea11255 0x185630a8c29024d 0x30a634485591a05)) (q (w 0x15da69dc3510721 0x287c7114d5f87ae 0x10c4244a1f908a 0x229c021889a9ac3) (w 0x36166b0884a9aff 0x361e41a80431065 0x224a6c4c54f18d9 0x2af26c6c89f0086)))) (q (q (q (w 0x179a308c5430c22 0xece1d984150fb6 0x105627b84ff1065 0x224a3edc4e71ad9) (w 0xfdc44f4d9b81ce 0x291e523889c9b3f 0x17fa6d1c4fb1d19 0x165c668859d0656)) (q (w 0x278e4f18fe69b73 0x31fa6dcc18f1b71 0x27d263fc35f19ee 0x239a6e0c631039e) (w 0x37263ab8f271b4e 0x1962658cda71961 0x16162c28dcb8096 0xccc2ce818d13e9))) (q (q (w 0xd841d289b50bfe 0x16fc2de81cf0352 0x3a6a6f2c59710d6 0x26641d54de981c6) (w 0x384625988129333 0x1ff44dd83310b4d 0x1c9452d45a78b2e 0x26ee22a8cec8e4b)) (q (w 0x39c44a4e238d52 0x21a47e9888a9c87 0x10de1f584369ca3 0x27fa721ce431045) (w 0x1ff400749ff8476 0x200c3c3887e9cc3 0x21fa746c85d112a 0x325c40f4e9181ce)))))) (q (q (q (q (q (w 0x3ace24f884c9d37 0x2cb2197c32f0755 0x51444e4ec1858a 0x12ac4264ed59092) (w 0x1ab426a8cec9dc7 0x1ab65e78a7889ab 0x2abc245867919ed 0x1dea773c3590aa6)) (q (w 0x51441a4ef38592 0x3dc5aa48339066 0x308a782c40b1e66 0x19cc7294c2389fe) (w 0x3c466b88e538c36 0xfc1cc864b17f9 0x165c5568b890436 0x192e2e2892a807f))) (q (q (w 0x32c2068c0d10299 0x97c1394bfd8e16 0x49c539806e9e27 0x29ce29d8efa80df) (w 0x3bee225849908c9 0x3c9e0ac82cb1659 0xcb61d5893b0659 0xa046fd80310235)) (q (w 0x59c0808e4105de 0x6bc07180d304aa 0xbbc40b40318b4a 0x205e0b387d10ef6) (w 0x4f2794c2871089 0x59c40b8f3385d6 0xc60188f289e73 0xe6257dc23f15f5)))) (q (q (q (w 0x158e1cb856311f2 0x1c9627b82c50e49 0x2774575c03515d5 0x9f279dc2f119ca) (w 0x2bae12a827f15d6 0x15644ef82a918a5 0x1a9c1308cec8553 0x372c2bd8b4698a7)) (q (w 0x15ee2dc85970d06 0x1a0c4358ab3007d 0x3fc2559c5b90b2e 0xa0a6e5c2f105de) (w 0x21aa569c27f15a6 0x215a79ec1cf0c62 0x189c63c4f4585e2 0x213425c859898f3))) (q (q (w 0x3baa2ccc8131e8a 0xd2c1bd4eeb84aa 0xdee1628eea8697 0x16644268d9510aa) (w 0x16667a088431026 0x7121a2c34517e9 0x24ca2ccc8130b32 0x98a499c5970512)) (q (w 0x4245fa4d9583a2 0x17ec0f34345868a 0x36022fdcf4b0176 0x7b40f34d81889a) (w 0xdee178837a83cf 0xa2443b86470921 0x21de2cb84bb0b72 0x2f7a474c40b11d1))))) (q (q (q (q (w 0x191c38b8db91b2a 0x1674199828912fe 0x15947a0868319a2 0x342cc8c490b2e) (w 0x62c69b884492ff 0xa240c74d9582ee 0x1ac47a0897f1b2a 0x18a44e186ea92ff)) (q (w 0x21c64388cd09387 0x306a573cacf15cd 0x3df26cac6831ad6 0x43e12a8eeb021e) (w 0x2ab421d816d15e5 0x165c3418acf06ae 0x3f24187443b8976 0xe1c05a8af39546))) (q (q (w 0x10ec5c482210706 0x24cc190894303ce 0x1fbc4228bc5058a 0x16e443b82890e2e) (w 0x1ac42b28f410976 0x166462485971026 0x5b4552884883cf 0x5441628af30bf6)) (q (w 0xf2c1d38f41108a 0x16642b283a5130e 0x2b3c4bf82890b2e 0x1a0c0f38d6b0012) (w 0x31242cb88131e82 0x35c47aa41518b32 0x212c0a885990b2e 0xbc4067885682a3)))) (q (q (q (w 0x37120f3c59905d2 0x1bb44c383450012 0x16e438b8bc50c52 0x129c2cb8c49127a) (w 0x3d04409882b1546 0x5840a886b10aca 0x3b0442141518b32 0x54442881c51e82)) (q (w 0x2c4462441519026 0x5440f385990d2a 0x79c61d885683cf 0x253452e415182a2) (w 0x243c300888b1eea 0x129c624893d0b72 0x79e0a885991e82 0x5441c1c90f10a9))) (q (q (w 0x3f5c7838f66870f 0x2435186ff0512 0x12ec2598d9510aa 0x5447a08597070e) (w 0x13541d541e783ce 0x7542e0838784ba 0xa346a789b70ffe 0x2f1435186ff0c52)) (q (w 0x79c41385971892 0x79e0a885991e82 0x211c300894d0b31 0x278221dcf411086) (w 0x2bbc05a8fab03e2 0x10ec42841f18446 0x10ee2cc8c490c3a 0x165c1448c671b81))))))) (q (q (q (q (q (q (w 0x27d46958cc68bf7 0x17dc62083c70512 0x5447a088550756 0x165c21d881303ce) (w 0x1c5a21dc5991892 0xfbc1d589c50686 0x165c62485b9007e 0x12ec2cc85651e82)) (q (w 0x10ee40981e70876 0x25423ffc44d1871 0x1a944b185650abe 0x16e41d485fb0d8e) (w 0x165c14487ff10aa 0x79c0a886830876 0x31247a088130976 0x134419455f8b32))) (q (q (w 0xc1c0bb802502a6 0x1b1c2af8455001e 0x1a942fd817b12c6 0x211412a87ff10aa) (w 0x16e401f828906ae 0x5447a086830976 0x10ec1d4881303ce 0x962cc8c490b2e)) (q (w 0x11340e9826319d9 0x319c3528fd70c62 0x21542cb83a70752 0x204c0f381510512) (w 0x2400685991892 0xea42cb80250ee6 0x1363418f410876 0x3eac0f88aa30619)))) (q (q (q (w 0x2d8468c8437008a 0x3f5c6208d4f0bd6 0x12cc42a8fb30666 0x1dcc4838009009a) (w 0x3d042b28683004a 0x79c42b82f102a2 0x10ec1d383a91026 0x962cc8c490b2e)) (q (w 0x74c5e98fd904c5 0x17ec4ef86310d8e 0xea40f3868318ce 0x31242cb843b074e) (w 0xa247a0893d0b32 0x204c01284a70b72 0x27dc0648332808b 0x191c2ce8c410052))) (q (q (w 0x16e463f80450e2e 0x94253893d08a2 0x10ec1d385971892 0x3d0434181e71026) (w 0x23aa012c5990aca 0x1bfc69c40298a56 0x1362948834808b 0x26ea0a8c2871279)) (q (w 0xeac00786a504be 0x2acc4e28ff70c56 0xa1c2cb8c491f4e 0x54476a890f18ce) (w 0x46a0bdc5b90e1a 0x59c07280d51a7e 0x4041b485a5087e 0xb2459641e7804a))))) (q (q (q (q (w 0x7c60b38f33102e 0x21bc0f3885d112a 0xa1c0128e5b10ae 0x9c415941e7908a) (w 0x3e0c19081d519a2 0x1bbc71184e10756 0x165c37586290dce 0x187c5eb428984be)) (q (w 0xa2438b8c070686 0x3c5c4825f07de 0xa262cb8fa70d06 0xa2457383f91019) (w 0x79c44785971892 0x16e414380250aca 0x21140bd88550d06 0xfe01f895482f7))) (q (q (w 0x79e19a8a351091 0xfa144c41917d5 0x212c143802503ce 0x5ec4f388450b72) (w 0xfe42281510b72 0x5461788fc90619 0x5ee22786791509 0x79e1ab8acf072d)) (q (w 0xace42a8ca1106d 0x19e423081e702f5 0x211401f896f0d06 0xf4023856282f7) (w 0x113447c85bc83cf 0x1a0c233846d0cf2 0x33346378f4319b6 0x398201fc03f02f6)))) (q (q (q (w 0x3ce4434417b999a 0xdb21abc85f10ca 0x7221b6c61d12d2 0x1c5c16b86d50cfa) (w 0xcac7c18bdf03aa 0x19f4226836d08da 0x2ab40d484670cea 0x1a0c2dc859712aa)) (q (w 0x11345cd41a982f6 0x119c0bd81a906ba 0x25a4226846682f7 0x33342cb8a8506ba) (w 0x1a5479b41a988da 0xd763e181508393 0xd7421bc17102a1 0x119c33e8f8304a2))) (q (q (w 0x40ac1f5858902ae 0x2d844aa8cab0752 0x2b3c64e88570352 0x165c542846d0656) (w 0x27cc1438ccd0d06 0x2fca0bdc84502f6 0x97c4358ced03a6 0x165c341800f1ad6)) (q (w 0x3d2c171835c8353 0x2b3c0128251013e 0x542128c6830b2e 0x7dc059815185c6) (w 0xfd4128818b0b3a 0x6a48158e45159e 0x26d42308969155e 0x160442b85970b4e)))))) (q (q (q (q (q (w 0x9434187070afe 0x146428689f3050e 0x27a0d4c51b0a3a 0x2ce05c80b303d6) (w 0x3fca0d4c1a90b71 0x3c9c0de885502ee 0x20dc03285d90476 0x940d488831156)) (q (w 0x318a0f5c5b90b2e 0x31042ce846104de 0x165c34186c10d8e 0x11341e68fe683ef) (w 0x62c13789c317be 0x308c41842518b2e 0x40a21aecfd31ca2 0x221c450843b80ca))) (q (q (w 0x16742ef802506ba 0x7dc2cb868304a2 0x94601281671892 0x112c007825f18c5) (w 0x1bb437382511952 0xa1c34181eb1892 0x169c0d487171bfe 0xa1c42185b903ee)) (q (w 0x75413784d483d7 0x187c3238c3f1fce 0xaca0fbcc070b2e 0x37fc27381f71892) (w 0x319c2dc870510ae 0xfc0bd81a903d6 0x2fcc67641eb908a 0x3c0e9825f089e)))) (q (q (q (w 0xeac30e8e4510d6 0x94341886106ca 0x18740fb42518b2e 0x16e438282511892) (w 0x25a20fbc1a9050e 0x16e44da8717178a 0x145429381f70b2e 0x5ec0d481eb0a52)) (q (w 0x3c520bdc03f108a 0x6a62cb8de51f82 0x9442a88cd1099 0x7ac7e9889083d7) (w 0x2114143817b1086 0x22840b3843a83d7 0x210c01281eb1156 0x399a0f5c845050e))) (q (q (w 0x2f9418683ad0a7e 0x6a462c8f330ae6 0x21fc0b384f70476 0x7ac44188871102) (w 0x210c012868310aa 0x2114143803f02f6 0x2204785887e83d7 0x9467e988a083ef)) (q (w 0x9440a28fd31129 0x3b54487885703ee 0x5ec421802503d6 0x7ae4228287007e) (w 0x37940fbc6011e6d 0x5ec42a86950d06 0x215c5a78287007e 0x7ae42281eb193a))))) (q (q (q (q (w 0x1baa159ccf70915 0x3342173c48505ce 0x2fd41aec18d065e 0xb9a1b2cbc51852) (w 0x1bb4159836506be 0x9408886831836 0xace2cb85b9050e 0x33b426e83cf10d5)) (q (w 0x3c714825f08a6 0x3b9c2dc8d7906ba 0x165c6568683050e 0x1abc0e9886a85cf) (w 0x97c1d38ced079e 0x1d8c2cb800f1e2a 0x3cf42ff43658d06 0x6341ae859d074e))) (q (q (w 0x32b4173848506ca 0xacc38b87631dce 0x16e414386830b2e 0x7ac422817b007e) (w 0x221c517888283d7 0x1b92159c02510b6 0x2d5407c8b21043a 0xa1410ec16705e2)) (q (w 0x3f4c173c601112a 0x94624816706bb 0x5ec2dc870d0566 0x215c4228287007e) (w 0x1c3442681eb121e 0xa1c42181eb0b72 0x87442441eb908a 0xeb4423821d9086)))) (q (q (q (w 0x310461f818d0666 0x9462486010c8e 0x16e43828857050e 0x211401f89f3109a) (w 0x7da01fc1eb02f6 0x5ee6b888570d2a 0x16142bd41eb8b2e 0x7ac38885970d06)) (q (w 0x1c441438cb110aa 0x9408884bf108a 0x165c43841eb807e 0x16a41e7876283ef) (w 0x7dc0c5826f19da 0x340d483a708ae 0x1a0c2cb82871ad6 0x147c13886d68353))) (q (q (w 0x2ef21b2c9c70bee 0xf3e47f86d30c56 0xf3c28786c31ebd 0x3344620826f04e2) (w 0x6a46a783650666 0x165c6b5800d0012 0x5420d4c2870d06 0x94291857d0166)) (q (w 0x2d4577830c8167 0x55c1788437013e 0x27c0598b46813f 0x3ecc0258123011e) (w 0x16fc10c83651a9e 0x391473283e710d6 0x6a46f289550b2e 0x9408884bf0d1e))))))))) (q (q (q (q (q (q (q (q (w 0x1a0c4228287007e 0x22043c38804811f 0x2d474681451142 0x334418880270046) (w 0x8641f3808f031a 0x16fc0258fb31cca 0x37944aa8e4510d6 0x1a0c143868f0352)) (q (w 0x44425f8597108a 0x12e0f5803f004a 0x12e0258c6b007d 0x12e0258eb3007d) (w 0x26ba047cd630505 0x40e45998b9301ca 0x215a04fc2f1171e 0x2ce17482f11e22))) (q (q (w 0x48e313855b1355 0x12e01f8ee30095 0x46a0a8ce5b10ad 0x6a6012810112d6) (w 0x6a20f5c68f1879 0x6a6012804b02ce 0x2a1c5dc43659e52 0x295c0ea844d04ba)) (q (w 0x31246b5861f06da 0x1a0c24c8597180e 0xdb6025803f108a 0x135c1d583ad0439) (w 0x12fc12e84e30c02 0xfc012811106da 0x301c0ea83690aca 0x12c624861f108a)))) (q (q (q (w 0xb4a10ec6830b2e 0xa744f5436d9b5a 0x2194178856102ce 0xd7462443cf90ba) (w 0x12c0128167079e 0x7ae01f884503d6 0x31247e9849905cd 0x12c0b3803f04a2)) (q (w 0x21f442e4251804a 0x217c43488650932 0x8740f5816704a2 0x941b2804b007e) (w 0x36842e083aa83d7 0x21a437f812305be 0x219424c885d119a 0xfc422868310be))) (q (q (w 0x214210ec0250096 0xd94025821d1fa6 0x215c06781eb10ae 0x7ae794804b03d6) (w 0x54a128cc490095 0x33b45ef845f0796 0x1a0c17c825d0556 0x211410f8a57007e)) (q (w 0x9440f586f10b2e 0x8744a6885082a7 0x11bc12886011e52 0x940888153097e) (w 0xda40258565007e 0xbec79281eb05f6 0x724452415383d6 0x22844a2846310ae))))) (q (q (q (q (w 0x217c6248fd30c02 0x9408884bf0352 0xda40258565007e 0x20fc07088988353) (w 0x2eac44a41eb8392 0x4440f588571876 0x3124300802502a6 0x20ea0f5c04b1fa6)) (q (w 0x7ac5fe889501c2 0xfc24c815306d2 0x12c01281a91fa6 0x21a40e4885683d7) (w 0x31245fe8d710c02 0x7ac02583690b2e 0x293c01f81a90932 0x20b402584f902ce))) (q (q (w 0x7ac42e802502a6 0x3ca401f81a90932 0x346c07e8b4a82a7 0x221c25788948353) (w 0x200c11188008393 0x1c14174891b1ce2 0x2a5c42b861b019e 0x128c44780250096)) (q (w 0x33e01f815310fe 0x186c50282231ce1 0x10cc0a8804b004a 0x37dc059805f1006) (w 0x223c08080cf1132 0x12c42e887f0946 0x54c0e48f29004a 0x251442b40b3807e)))) (q (q (q (w 0x12bc24c88811cb6 0x724012804b0166 0x2282059c03f02a6 0x24d2067c8870946) (w 0x31246038fdd0c3e 0x514067870b0b2e 0x54c025803f108a 0x5ec62441518166)) (q (w 0x12c0a888550b2e 0x33e01f8153019e 0x14e45e483e910c9 0x3ccc4f288570062) (w 0x940b384f71e16 0x12c059815110aa 0x178c09740b3819e 0xd5a067c27f15a6))) (q (q (w 0x59c7998be507d2 0x12c05986b10c66 0x21720a8c02508de 0x12c059815103e2) (w 0x7c442d4151804a 0x54c01f8151095e 0x546012804b0166 0x5420bdc6091c99)) (q (w 0x126444041519e52 0x3c9c41841c9895e 0x3ca401280b310b6 0x3c9c42f41eb82a6) (w 0x2cc0f584a3106a 0x5447948025007e 0x1e7c2788e7083d7 0x59c11d8be51aee)))))) (q (q (q (q (q (w 0x3ca401280b310b6 0x212a0f8c1530096 0xfc0a881f10946 0x216c251885e83e3) (w 0x9461c28846843b 0xb9e3bc82ef1bdd 0x7c459a8c431ced 0x9445f441f18096)) (q (w 0x94455642fb805a 0xb9c14a81d50436 0x16740c582fb16a2 0x1a0c2ef85e31882) (w 0x31242cb8025108a 0x5447948153043a 0x62e01f804b0166 0x12441e68131001d))) (q (q (w 0x34f40ea802d031a 0x19346688c41136a 0x35407283110c52 0x197c34a845d10ae) (w 0x311415a818b0d6e 0x18cc0a98845004a 0x31242cb80b30d62 0x7c41ce81eb0096)) (q (w 0x21fc251888e8263 0x13dc098418b8392 0x12c01f81510316 0xaa41d5413182a6) (w 0x26dc0ea85c102a3 0xacc42b8bc50c52 0x1a0c2cb8c491a9e 0x18cc0258565108a)))) (q (q (q (w 0x54c09888550166 0x2114143803f0946 0x59c4ba821c8317 0x54c0988855028a) (w 0x9401f804b0166 0x726347803e8167 0x18a447f838703a9 0x215c6a789c5178a)) (q (w 0xa1c05985971892 0x5140c588810392 0x54c025884510aa 0x12bc424404b8262) (w 0x54c423803f0096 0x12e2518846807f 0x12c059c4cf1095 0x12e01f80250222))) (q (q (w 0x9408880b3007d 0x165c4c08c408167 0x7047cf81aa8263 0x9941f7862b155a) (w 0x1a946314153807e 0x62e13189e3089a 0x69c007844f18a5 0x28fc55641c183aa)) (q (w 0x4c47eb84810bf2 0x12c1b483a712a2 0x19f42cb80b30932 0x994131800b0196) (w 0x1a3c3674131807e 0x19dc09883ab0bee 0x33b43498f368263 0x23f442b8b6108fe))))) (q (q (q (q (w 0x4c44ef83ab0bee 0x165c62486010d06 0x255c50f41318166 0xfc13280250262) (w 0x32c2098c0b30932 0x12c1b4870b1b92 0x2132025c0b30932 0x2cc24f804b0262)) (q (w 0x17dc0a886308263 0x99434189f510d6 0x74c0e88597007e 0x13944ab8fb682a3) (w 0x2d8431884811892 0x1a0c22882a9150e 0x165c24f803f004a 0x12c09886a703a6))) (q (q (w 0x114c62941c98166 0xeac0fb8189001e 0x4c40a88e350392 0x2ab2025c04b0166) (w 0x127c50b885714d6 0x2cc24c80250222 0x12e0258bc5007e 0x3244b440b38b72)) (q (w 0x11c2098cefb001e 0x322419289c502a6 0x5463ab804b0b2e 0xd840e9800d0315) (w 0x362cb8b610c62 0x3431581c10151 0x319c01f82650d06 0x32f43ab85970096)))) (q (q (q (w 0x2a04098400d82a2 0x342258ce91c6a 0x165c624828d197a 0x44480680b30dfe) (w 0x12c01f8265004a 0x7ec054400d9092 0x12e2d281911d8a 0x34059c0e7007d)) (q (w 0x9844cc400d804a 0x2ce05980248263 0x5466928b1f11e5 0xeac7f383cd1df5) (w 0x33a400780c912d2 0x165c24c844b197a 0xa3405988491c6a 0x9401f82650222))) (q (q (w 0x30843b440b39096 0x219c3ba40c98eaa 0x404140819302a7 0xbac720418b84aa) (w 0x9412a89790316 0x210a0c5c03f0166 0x94059818b0062 0x1c1c69388488063)) (q (w 0x39c42b884d0d06 0x2cc01f803119ce 0x360068855004a 0x9616686130d71) (w 0xc612a897902a5 0xfe16584d11b69 0x161c2c7816f0a69 0x213a059c3a9074a))))))) (q (q (q (q (q (q (w 0xbc44fc4153801a 0x70638686908317 0x1f2a0e4c1590f81 0x32da0e9c3ab0832) (w 0xbac57441eb8336 0x7de3428ab083e3 0x2dba10ec52918dd 0x15445b742518d12)) (q (w 0x3bea130c00d0d02 0x26aa131ca8112d2 0x1a242ad88d707de 0x35c6a38a64850f) (w 0xb3c6a286bb0cbe 0x14fc2b7429584aa 0x13fc14a42a987fe 0x195c3498a22852b))) (q (q (w 0x88405842b38de6 0x67c0d088748163 0x4ac5d489da85cf 0x14f434a84f71aae) (w 0x27a476842fb8a86 0x1dec6b98eb086af 0xd861788de686bb 0x254a1b2c5531af5)) (q (w 0x25a462043858856 0x333c37a43878bd6 0x14fc4cd43cb8c46 0x149c195846c879f) (w 0x11562f086bc886f 0x115e1d4855919b9 0x15ca12fc25f1089 0x2d7c321445f89d6)))) (q (q (q (w 0x173c1b544618c16 0x16bc4df436b8676 0x3c0a231ce0d11a2 0x34341878c1d03b2) (w 0x10141c044718582 0xb6c422447f946e 0x60e0c1884485b7 0x2112139c2731089)) (q (w 0x974422426f84de 0xb5616a884484bb 0x211216bc2d71089 0x994146418d831a) (w 0xa461328290851b 0x63a147c265051d 0x9c4422418f84ca 0xb7e16f884484e3))) (q (q (w 0x2112240c9471089 0x994065448594ae 0x12ee4db88448197 0x2112267cb151089) (w 0x256442244d196d2 0x1376679884489ab 0x2112270c2651901 0x30f442244e599e2)) (q (w 0x14ae1328e308a47 0x21122afc7c71089 0x3e9c4224563925a 0x15f63d188448af7) (w 0x13b22bfc2651f99 0x99480244ed84ca 0x16161328af68b03 0x21120a7c265029d))))) (q (q (q (q (w 0x3e0c4224599950a 0xb7616e88448b4f 0x21122d4c2651c49 0x9940104187830e) (w 0x16e61328c348043 0x31422e0cf131089 0x301c422426584ca 0x225c00688928bb3)) (q (w 0x184e25084568bf7 0x1522183c597060d 0x1a5437088cb07c2 0x18ae2ea8a068c3b) (w 0x18c60dd8ac106fd 0x17b432d83c10b45 0x191e7358d208783 0x3ac414b8b5f1d6d))) (q (q (w 0x2bfc7438e2b0c7e 0x193634a8ec9157a 0x1a1c37e8a410df1 0x17ec0a2889e8caf) (w 0x1fdc6f081d28d07 0xfbc1d288f10aaa 0x2374381849d10da 0x1aac12e867e83a7)) (q (w 0x1a96070882a8d1f 0xb5612e82d504e5 0x318420c8de304a1 0x263a128c5550b1e) (w 0x25ba353c4950896 0x1042cc86af8cf2 0x10626c83910736 0x3bca360c6891769)))) (q (q (q (w 0x337c67a46c38576 0x19e463a46c786a6 0x1bae1a9868b0912 0x1bb63d88dd10e51) (w 0x6062f18e750301 0x2d2222ac4fb08a9 0x3b42377c44b092e 0x5843cf8cfb1a96)) (q (w 0x35e45f0848e8de3 0x1bd624e8ba5021a 0x1c3624e844b12dd 0x143e287851f17c1) (w 0x9646ab835d1569 0x183c141827f0b5e 0xd762e788cb15fe 0x1bca3abcb8b1c31))) (q (q (w 0x1d8e34486a90ab2 0x19c433e825f0de9 0x9f41a389048ce3 0x2e0237ac19b1726) (w 0x47424547738c5a 0x140e2aa85028f0f 0x123e24785790925 0x21342088aa30aed)) (q (w 0x129408581268af3 0xb04762407780ee 0x11a212bc2571656 0x13445244698cde) (w 0x179a026c2c50586 0x2e3449545e78776 0x1f063dd85a28f47 0xe7e1cf8c091ced)))))) (q (q (q (q (q (w 0x298a3e1cbc10735 0x2bac4de87c783e2 0x7a432947cb81de 0x82c4e641e994ee) (w 0x1a64642420b840e 0x190a329c6bb1a8a 0x82e2eb82290416 0x41a3acc759113d)) (q (w 0x2644141803704b6 0x1d140cd85d116d6 0xde17887751522 0x72e0e585e71d69) (w 0xc946c988d309f9 0x179e1e1853289fb 0x202a0f0c22903c1 0x113433c84b1064a))) (q (q (w 0x35a427e8d9311a6 0x204452687f88963 0x37c0af857689fb 0x10cc7ea84fd0962) (w 0xc941c883f9085e 0x25ba0afc4e70962 0xd0c2998391889a 0x11bc00e8dff06ce)) (q (w 0x2d0a27ec56502be 0x13f625884fd1aa2 0x13f627e84b11fa9 0x3a010c02112dd) (w 0x21401047459992 0x1f5c3a28021864a 0xe3a27ec85309fa 0x11a6192871108d2)))) (q (q (q (w 0x37fc2f5870b0ca1 0xd9c1c583ef08d2 0x354427e800d1e5a 0x14ca0afc32502be) (w 0x19e403c8af90fae 0x40044b78d0504ca 0x11b4192815f0012 0x32ec1d5415f864a)) (q (w 0x13840078af900f2 0x1ff46668679089a 0x1aa132c32508ca 0xeac270800f0836) (w 0x34ea035c325089e 0x25ba1b3c3ab0836 0x994293851500d6 0x843e1406b82be))) (q (q (w 0x57c132851500d6 0x109c0554021864a 0x19e447d406b86ce 0x1ac3a240ab8af6) (w 0xe4401080ab064a 0x204c0b287fa8043 0x35b2035c4b10aee 0x10cc03584e7089a)) (q (w 0x106c21383ab07f2 0x2ae3ed857680d7 0x84254806b1099 0x84254884c80d7) (w 0x99603c8fe482bf 0x19cc3548af90755 0x13042d7899e86cf 0x13ac6b78a0f122e))))) (q (q (q (q (w 0x3bd44ed82f709f6 0x21541c5c1010a82 0xe462f585df0c66 0x66c55a81db1349) (w 0x10ce54b88268837 0x12c42f5815f0722 0x267c1e982e08723 0x174420d42e18c66)) (q (w 0x2af446582f705c2 0x1b7437a441b96fe 0x11365c983472026 0x2ac3378c73132d) (w 0x17b40af889f0b2e 0x1132055c021092e 0x15a43ca80ab0ba2 0x106c2b3854317a2))) (q (q (w 0x139c27d84eb1d0e 0x2074452885f13b6 0x125c25883690722 0x17b42ef815f0042) (w 0x3ad469840ab8bd6 0x13ec34a825500d2 0x5421c8c9db09d6 0x5462a18bd101c6)) (q (w 0x3cfc55e861105c1 0x1204034839102a2 0x13ec2758e87056a 0x207445289db09ce) (w 0x57c01084970962 0x2ac2f585ed0bbe 0x12c41c588128157 0x57c05585df0c66)))) (q (q (q (w 0x245c2d788b682a3 0x40472d8d6f141e 0x2ac2a08151104e 0x2ae0af84b10bd6) (w 0x35bc507875f1ca9 0x38c0a8c5410202 0x6bc026801d104e 0x227c70e8c12809b)) (q (w 0x54612a80e302a2 0x11147508a8f1e7d 0x54440e88210a82 0x1a474e86690186) (w 0x35b4135804d0d2a 0x12c40d787c104aa 0x31040af8021092e 0x5dc2cd85930cf2))) (q (q (w 0x13619280ab0b46 0x66c0dc8f730b69 0x217c44f85d10187 0x17440cd875682a3) (w 0x6647b642e18202 0x2a3c5078a73122e 0xb8445b86951a26 0xda442181010a82)) (q (w 0x54400e8433003a 0x168c2c98177009a 0xc94055859b1882 0x1ac01084970962) (w 0x30c427404d82be 0x1cf4421806b064a 0xee43b788b68157 0x28cc1408a730b5a)))))))) (q (q (q (q (q (q (q (w 0x198c32e86650202 0x13ac6d68eb68187 0x1adc35c81b709f6 0x209c0cd88c905ca) (w 0x30c40a88211f7e 0x164c6a3859b0bbe 0x2ac332865d0cc6 0x12c40af832506d2)) (q (w 0x3cbc3b840ab803a 0x36bc0ec86170fbe 0xd041ca804f0376 0x66c5a285b3066a) (w 0x20544108fbf104e 0x15a475740c38c66 0xa04333812f1466 0x210a0a8c1011ade))) (q (q (w 0x21542ef81511e1a 0x168c2c985df0186 0xc940558177132a 0x1340af806b0962) (w 0x158c33f40ab803a 0xeac524869309a6 0x85c273812f0d6e 0x1a1c69189971ada)) (q (w 0x215c2ef8c7517e2 0x310454e885502ee 0x2ac2cb8c890686 0x2ae00e804d064a) (w 0x212a061c66d1765 0x2ae01084970156 0x5460bb8d370f75 0x57e01084971095)))) (q (q (q (w 0x204c08082e30235 0xe540a1804f05c3 0x125c25880c305fa 0x9942cb815f0042) (w 0x1884192806b0156 0x13c04582e08187 0x50e0af80ab0962 0xe540e3864f0411)) (q (w 0x9940618c8d0286 0x2ac0358021092e 0x168c2cb86730cda 0xb2c415406b864a) (w 0x37c427385150d7a 0x177c03583ab10aa 0x57c00e8f190b46 0x54442a406b864a))) (q (q (w 0x57c00e80ab00d6 0x1ac026885680d7 0x22dc1608c1280d7 0xa5c0c88d2302a2) (w 0x3904506826b0406 0x5dc00e80d301c6 0x1eec12a804d10ae 0x40403580ab132a)) (q (w 0x544413404d82be 0x740358995009a 0x13625880ab02be 0x214a035c01d1095) (w 0x8601084af009a 0x1363658fc30975 0x1af435d86351575 0x30e7c086e88157))))) (q (q (q (q (w 0x18141a08a9308ed 0x180c48b41438a7e 0xd5c18541518a82 0x8263848c7a82bf) (w 0x1e8a132c40d105d 0x13ec27581dd171e 0x30740b38e17061e 0x77634a82c51306)) (q (w 0x98a170c53d08bd 0x10642c34263850e 0x116340804485cb 0x18fa17ec4190081) (w 0xb0411b826b03c6 0x18fc0f283088687 0x14145e54357846e 0x24ac7b28bac8717))) (q (q (w 0xe5626b87ea8723 0x26f21dcc40b16f9 0xf5c4e0440d83b2 0x106e2058fa28833) (w 0x2baa219c3fd0c79 0x2edc1b1444d81ce 0x7de342849f03ee 0x113e189840306f1)) (q (w 0x3e5a234cf490615 0x19d42448587084a 0x19743c98b1c884b 0x12065cf86e10ee2) (w 0x13065af81fd1db5 0x134e1eb8ebb1ded 0x7de00683a903ed 0x23ca270c60f15fd)))) (q (q (q (w 0x1f2a27ec9cd006a 0x14ce16282551a8a 0x14c401383c701a1 0x14c663e800e81a3) (w 0x17c44a083cb139d 0x9940334427884e 0x1c843d087331d96 0xde401980db15fa)) (q (w 0x102c59a8b1b09ea 0x1c0c0a382e48af7 0x37420a3c49d0aaa 0x147c49f42e58bb6) (w 0x212c47082a48a3f 0x16b6544887e854b 0x1de22d9c15310a5 0xbbc4d146118dda))) (q (q (w 0x2fc3aa88f30ed2 0x2b82002c255000a 0x37606e827b088e 0x9ee17782eb0c21) (w 0x1a8c6d4852b0da5 0x122409084928a57 0x1ea41798dea8243 0x180c6658ad11d92)) (q (w 0xf8a327c6951426 0xf8e274860d0a8e 0x1aea274c0211031 0x3bc531466f943a) (w 0x19fe12a8a4903e2 0x38da365c2f11295 0x264422e80351b2e 0xd8479b86610cbe)))))) (q (q (q (q (q (w 0x3e4397403585e2 0xbdc0348ece81f3 0x1054606883e8da7 0x226c0a288a6882b) (w 0x1b86392889a8dbb 0x1492068c0d102a9 0x18041a146ed86a6 0x19fc37e831910a2)) (q (w 0x9541b4827f05d2 0x1bd62288af48cff 0x1cbe40181451009 0x210a399c2711b49) (w 0xea4297473d8f76 0x103c7a8452f874a 0x1b0c5af8bb0881f 0xb843cf83a302be))) (q (q (w 0x57e34a816917b6 0xb861e483c50725 0x1ca415f82d10ef1 0x245400742bf81b2) (w 0x1d1660f86fc878b 0x211a3aac937044d 0x175c03647578962 0x1da62e4806c8ebf)) (q (w 0x211a03ac0751085 0x28ec3fd476f9422 0x64472c4771908e 0x4042de85bf066a) (w 0x1e561f08a908f27 0x640ce47a39e6e 0x1eee47984fd033b 0x11d41bf8aa914f5)))) (q (q (q (w 0x59c50a8b170baa 0x187207dc0fb0816 0x204a23ac4ef0a02 0x21323e0c82b02b2) (w 0x3f1440f47c39a5e 0x1ec3fd47cb9c7e 0x576415800f02ba 0x2bfa3ebcaa31099)) (q (w 0x139c18089db0c6a 0x55c1fc858d1a92 0x1f6e15a82728c6b 0x211a3fbc17704e5) (w 0x10bc4a747ff8042 0x147e387851e9003 0xa2401cea306fd 0x1c2443c4029874e))) (q (q (w 0x117e0df845e900b 0x9823edc7db1a65 0x367c34142618e0e 0x202e3448b308d07) (w 0x48a40ac709177d 0x1a2422b41238d0e 0x1bae2ad86ea88af 0x32d2128c49d04a1)) (q (w 0x842be4817801a 0x20b60108ee88afb 0x1b1a309c6890c25 0x17340f046c7894a) (w 0x20be0068b9683c3 0x89a422c00d10a5 0x1a24107427784ee 0x216e2e98ede841f))))) (q (q (q (q (w 0x195a260c2010981 0x182c0bd4657801a 0x16ee34385ba82f7 0x7a2037c16d00dd) (w 0x1b3402641e98e02 0xf8e1a083e2809b 0x109231cc5e10c71 0xa2c42144258cd6)) (q (w 0x92612488428517 0x210a125c24b1085 0x93c42141838306 0x9161228842849f) (w 0x210a121c2431085 0x21c42141c38386 0x22e0458842810f 0x210a046c08d1085))) (q (q (w 0x1f442140818102 0x1c6038884280fb 0x210a03cc0791085 0x69c42141a5834a) (w 0x6160c28842834f 0x210a0c4c1891085 0x3ca44214085810a 0x71e0e388428cd7)) (q (w 0x63a0d5c1af0355 0x6bc149418f835e 0xa360d7828c8527 0xc2a0d7c1af051d) (w 0xda147c30d1eb6 0x1cf42cf46cd84b2 0x166c0f9818e9087 0x2341cb418f8b3e)))) (q (q (q (w 0x85c0d541f3894a 0x13ec2f286bc90bb 0x2ebc0e5891c8bcb 0x1f7406987290e46) (w 0x72e0618f8101c6 0xfa60b38f3307d1 0x2912029cb5f00a5 0x1f762bb83d7037e)) (q (w 0xe419d80e31bf5 0x159c230892a8073 0x118634a84fb0a86 0x916125824503a9) (w 0x3022b3c4f71db9 0xe62060c1890652 0x17dc498485f811a 0xd9624f83648bef))) (q (q (w 0x21862f6832b0b45 0xcac425844b16d9 0x1e3c18e432b8a32 0x10ce30284328a33) (w 0x1e843c783fd11dd 0x16c02a8ea30e5a 0x2ec01d80b68e5b 0x2ee0718c4e8077)) (q (w 0x2196413801d1035 0x11bc2c0801d0d05 0x219e36588548b03 0x193c42a48698872) (w 0x21a643485c90872 0x1df2435c2ed1d39 0x165c31683eb15ce 0x18b61a9868b1702))))))) (q (q (q (q (q (w 0x3a3bec329072d 0x98a042c08500f2 0x2ddc5ae42638896 0x2ae45a286010cca) (w 0xcc415746658336 0x165c0c48a8a90df 0x220c01088aa90e3 0x21e648a862c90ef)) (q (w 0x21f66198b991da5 0x2d5a448c2071d89 0x14a45ac48979cf2 0x63e33c818e914f) (w 0x2672468c3af082d 0x11e2469c2f11436 0x18f223dc47b07b6 0x22a246bc2331fe2))) (q (q (w 0x9d406e48e19a46 0x2ebc2788e9e81bb 0xb243d84275845e 0x66c47047b18576) (w 0xbcc27048e18322 0xc940c78ba089c3 0x17242e78876831f 0xf0c1e548779152)) (q (w 0x17c47dc86cf0976 0x145c69c43cb8d46 0x36f22f8c6890ab2 0x19621c4cc290712) (w 0x2232367c6211dc2 0x6943f848eb8042 0x157e2af82728fe3 0x23e6076873d0976)))) (q (q (q (w 0x14c247dc19b14a1 0x3fa2298c4531226 0x362c53748ff96ca 0x19cc122859b195e) (w 0x17ac49388e7054e 0x18c11c8fa4854f 0x166e2a98ac680c7 0x48c482c7911a71)) (q (w 0x2c2091c5550d12 0x14c203ec00900fa 0x1e441fa82871dc2 0x143c24e855511ba) (w 0x408c65740b1828e 0x61a026c73d009a 0x2c2c7c841478bd6 0xa1e2508613100a))) (q (q (w 0xfd62f7824b0cb5 0x168a059c41f0165 0xddc67f45318e7a 0x3a32dc6890aaa) (w 0x340a3f1c7e306aa 0x341c1918535023a 0x155442f808d1232 0x1efc217849d0d12)) (q (w 0x1884536432382de 0x148428883ab17c2 0x17b4298452198da 0x27b4024453592d2) (w 0x244e30d8b79120f 0x18a40ea818514cd 0x302c37c86ab0756 0x196a48bc5970dee))))) (q (q (q (w 0x125438f86f907de 0x1bda48dc5550896 0x1554493c20918ca 0x23946ea492d8d12) (w 0xa0c19a860101ee 0x15540cd8e9711f6 0x14342a8858c91cb 0x15465db87e08a1b)) (q (w 0x2ee46384450175 0x17be0c285ef187d 0x61404a824903f1 0x17e40c2859c8fc3) (w 0x1d4040800e830b 0x20639489d880eb 0xe8a499caa91bf9 0x116c60049359486))) (q (q (w 0x28542bb84c9077e 0x95460782850816 0x211c4278851077f 0xc04226493782d6) (w 0x165422d857a927b 0x3bc22682e90606 0x24dc42888470816 0x1a8c0b5868908de)) (w 0x22dc8490222 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,459396302003044371),(3,220453289377796),(6,2040039),(9,17593863946245),(14,139102516093015),(15,7674638256168252850309),(16,16174981321),(18,563017027187785773),(19,116561655931021),(20,9334975827192111579276),(24,4611947256345920872473),(26,38387453439304047609970692),(27,172883549241177710584463487584340795531288),(28,1764750396223819852622602906574866),(29,7674638256168252833927),(31,8523849757),(32,7969952820925855989812),(33,123703179010133),(34,1148557009912316124),(36,9408970011955728621740),(37,42207978933214619936874996261181513734),(38,633901773564531379452405776424),(40,18610956659194675678103867431114129412),(41,314473646348316744244521140240),(47,22541666271249),(49,544992184659943441),(52,69827377405997),(53,139102583955577),(54,66527433515093),(55,7969700589106730516625),(56,79723788034088),(58,84122438541352),(59,968384431541919879),(60,110510113611816),(62,72239811696543703319486504),(64,34154442039086787814539268),(66,110510717607976),(67,84122371432488),(69,110510650499112),(70,110511187370024),(71,74357129229057803178983462),(72,4169401059305471606813),(76,1013422626838913157),(78,131949516365897),(79,38388006841613064018853913),(82,698236568946338024480699547666),(83,62871743399174749788635270),(84,76775866424604137023193254),(85,309519165813135870675143671868),(87,10470228053),(88,77380661434348274265432217),(89,5192920853160710126721501322928281),(93,255044061059634071797563301913),(96,9298239987570229420072),(97,15089828494601804316697),(100,30829563980246830446460934),(101,12013756469),(103,37783101241483073398423556),(104,5111721881338268821715183635505292),(110,31133049917342937078095876),(122,3099287206958198734852),(124,213856689512452),(125,36574175444400188403425303),(135,26296350424622001954111492),(144,9076798001593970114713),(145,9445881522747994808535),(146,1144030862040801305),(149,563017030140862524),(151,68726725247027),(152,9076816011044274528403),(153,75566055071188231870718099),(154,1085494518890553545),(155,8486403079601895841820),(156,121508518387858),(158,68723637968928),(159,4161142813),(161,4169432591650964299855),(162,16979255381),(163,76473450493252542641373236),(165,39881383643390443131807643919503704200),(167,76170443977821177584386101),(168,4685981958111478079510),(169,2039910),(173,83569393541149),(174,5756073282013911629857),(175,572025878662987793),(181,1080990367828877417),(186,40878264097695863098152565067800059912),(189,38388006967750691788636218),(191,26297235827802944074645528),(192,309519165997400627436425879556),(193,95118829191208),(194,139103388934184),(195,72846562344937013605204020),(196,11074052136),(197,69827377405984),(198,11074052148),(199,75263749797780328735481897),(202,468400752277250055),(203,8486403077402872586264),(206,3099219652964190969862),(210,127005338427432),(211,127004801294376),(212,274744867983400983),(213,95668719894569),(215,16643432489),(216,69520614010084332227272737),(217,508960090515644445),(218,69826371182633),(223,68725852823612),(224,1139547611433017560),(225,11879637032),(226,16711360564),(227,792724804889280552),(228,85771570913305),(229,2535578525321350880366654837227545),(230,220455974060076),(233,631425893449107672498221686936),(238,572025878662783001),(240,508963388110790697),(243,69823509836049005923197063),(244,77078356160951922378768573),(245,62129319518244),(247,7583686688),(248,26105864236),(249,7933005284085014405160),(251,1121520016971981000),(258,69825900986415),(260,1148550411231813822),(261,4464621016579626623017),(262,1139542655241158743),(263,1148557008301686999),(264,126457259958377),(265,1842018978986401800),(270,9335025395928023670917),(272,16040190086),(275,8322211925),(280,9335047906772287815708),(281,4612194969170645196841),(282,68722496839697),(286,4169432557562143907857),(289,97318524297256),(290,132503634845736),(291,15052980062794308763721),(292,97318390079528),(293,132503030833192),(294,1153054009718055057),(295,132503030603816),(296,9445881507353758081184),(299,2068959300157453761885490351587334),(302,12550823988),(303,12013690932),(304,1148554810285105371),(305,633902378470289150823752196309),(306,53332622778385),(310,10133848102),(311,12013838388),(312,12684927028),(313,103366039732276),(314,222104637480998),(315,504453191883726920),(316,1144000077460652117),(317,257513593392073014422980935684),(322,436895898267099168),(323,631422266302691426389590605977),(324,8302016736648811298949),(325,16711360552),(326,10200981545),(327,34087008149526),(328,16644243509),(329,16644243497),(330,4612122915423555747869),(332,4094124054),(334,3579087231799477739545),(335,88520953921552),(337,1842018981737922585),(338,16980295801),(339,633901773564549400448321781800),(340,508960090381541455),(342,34087612162065),(343,118211795779737),(344,9445881518899099820187),(345,42540468488705584999568901700238418012),(350,68725651234869),(351,309519165370332922820564140036),(360,563012082002665501),(361,37478951172067865758367772),(362,102815344336948),(363,139100906020916),(364,257522661221307970810777108496),(365,103915459944500),(366,139100167708724),(367,139100905775156),(368,8744729581171271843976),(369,9663946777),(370,4464440855001540378631),(371,3800412117041284440089),(374,160531650773029),(381,2576175538527343797788370534998086),(382,68010121106633659432599604),(387,127007083233413),(394,38085000704551694606344217),(396,131954818097257),(398,97926828689894800309157892),(401,347129889829842311881454151331384308998184),(403,900782054391398432),(405,123709353992278),(406,8043753310768690602117),(407,119860593467525),(417,4169459613795531243565),(418,8523395679932774555780),(421,54168150451399864465723891528436350982),(423,127008023060646),(426,1013428127148482695),(427,508967238012223533),(430,2576175541247722066835967123488790),(432,8523726870),(434,9187564039927376830671),(435,1148555909863686345),(437,4686017986907825840153),(438,37478951145042969324994588),(439,37782363340203725060161580),(440,9445881522747726225598),(443,9408852906269715611783),(445,69827377405993),(449,140204444418172),(450,9335137992517187469517),(451,9335137995815453892814),(452,9408825884121792848022),(453,68727664713757),(455,1153058410315030729),(456,309510702373046261654355296300),(458,1148550411634614487),(463,309518863101984545312187187204),(465,224306412503116),(472,1002769818758124531896023425049),(473,33853944704252141176717328),(476,4612194978517903646793),(478,508963939007668229),(479,279805884750272097567910567968),(480,1153054009516753060),(482,8523364146484884848772),(485,77380661434359820882386996),(487,436896997912944672),(488,1139523419156750481),(490,468430991934496847),(494,1035937871296798745),(495,38388006931717495716503634),(497,572025879065714767),(498,468414498118631429),(500,4612122915425703239705),(502,631424986976031819071848169606),(504,126457260597391),(506,1153054009718054952),(507,1139537157682937943),(518,32988906004525),(519,508966138500685841),(521,508932048606666758),(522,1135023664799686749),(523,33853465129440271045066768),(524,1010196855121231822689615314988),(525,4464621033075992436809),(528,68010194893611054184792209),(530,5192918373956085552022920720220375),(531,5192928284428645743150858201800861),(537,4169450606599632183369),(539,118761551667357),(540,16979533911),(541,391853302507372569),(542,8855473066865884733464),(544,563001636575420442),(545,3136320334185749331972),(548,14757823148216879308818),(550,47284704755765),(551,3837359663229853835334),(554,563012082338471996),(555,9408875425917187055816),(557,2843689418449483800405442426716947024303267880),(559,563003285842657312),(560,21104030014091880470053096371689832492),(561,38387195238944507204976679),(564,4161118240),(565,68010268698602296885616785),(568,68723033874464),(569,121502545084448),(570,38388006891179600975142974),(573,47834259382294),(575,37783433377475084505653256),(576,21103725755664602350500046195415957548),(577,553996086185402441),(578,103915527053364),(581,999917878962077846),(583,77682560721752317327098006),(584,138554573168781),(600,14295834777),(603,1013432526134952140),(605,139100905914420),(608,572014334193311791),(613,4169369527510876028957),(615,6936714396142030561305),(616,1139542110049198132),(617,4169459613798350053421),(618,9445872513899069415476),(619,132506655056079),(620,118761551593619),(621,628947897159993720095716720790),(622,1148557009374912564),(623,1153058410315129033),(624,69827377815599),(625,9076816018191838306482),(626,1139543211976663092),(628,1085484618385784856),(630,9334737104521325355032),(632,27112497196),(633,309513120224685471118810726404),(638,4161183751),(641,77380661308242536896782496),(644,8301759996829528211484),(646,77380661308244186030014624),(647,9335065932723656401095),(652,123314270901802012977987588),(655,1139543211977056444),(656,633902378027459208862622097565),(657,1153060607123234868),(658,9408852905719624179910),(661,42540468506038256780661755525161254965),(662,140204444491991),(663,1008927826794635420),(664,129755525840936),(665,37782326451223025022205976),(666,72845824371577529225871400),(667,4132561606655657492524),(676,3542202753600629358668),(677,126451958226985),(678,12913288357382778961998),(680,609136020865056176677292982472),(686,9445872513350387900629),(687,77380661434346623185748020),(688,572019281593229374),(689,77077913330979720786182196),(691,563009333559468085),(694,1148554809278390473),(696,68010047270111171421732997),(700,1008885488952246289),(702,1148557009375273012),(703,860291444220592181),(704,9334737114967692730421),(706,74961333821370200239554613),(709,9076811512392852299977),(714,42374213577169033840686215347518963760),(716,1017930623573082164),(717,77380144799410672119767247),(720,129756533653668),(723,124256760733748),(724,76171182140351087295832117),(726,64080447601123426092523545),(728,4058752127208774164559),(729,983142),(731,495453140528209927),(732,74961370530206914444402741),(733,5172633488774476053746941877870742),(736,103365100068916),(738,68725181653069),(748,132506654711860),(750,69826572509225),(754,563003284903133229),(755,9298167940976811319452),(756,4575283464424686731308),(759,132506654711848),(760,9445881522747189420189),(763,76473708756672925874626748),(765,116556286443604),(776,2109551355556704868643623422541828),(777,77077507516136843392909465),(778,7969898751338826875026),(782,38388006891177951707627582),(786,218258896773124),(789,544997682218082321),(790,76775645023134608787054738),(792,40878588655868438485289975538365308936),(794,633893310382394418246206496801),(796,802222928558244474498472001585),(800,34156139369251540314693640),(803,32946733884750300218564654),(804,140204444491977),(805,309512213788597724866498904108),(806,4686036006805437251688),(807,4686036006805034557527),(809,2535528999559530187260511503294468),(811,77077876509571710413684926),(813,631418941572179510276503748808),(818,631424986090592554350415495209),(821,16710533160),(823,7969952822020266737724),(824,68010010372119423100321844),(831,2843685336058204587383467786130623462843416598),(833,1139537163924963430),(839,9408947487359112798260),(846,77380660763244850986950681),(847,9445881521099398504638),(848,3800421132488487018521),(850,10469679129),(851,8302025744948517314766),(854,38387564173826530413551648),(855,124809067012297),(857,468430990793318422),(863,8117414155484079988869),(864,9408839394920943370390),(865,224858516987950),(867,8523364150336397279385),(868,544992184458616854),(869,69827377807413),(870,172883549241177710584463456059143403937816),(871,77380661380300130934710448),(873,1819524076835168309),(877,1148557009912299708),(878,1144053407936053374),(880,9371900821843076718645),(884,224853684854790),(885,9408879927867479810249),(886,9408879932815282159817),(887,1148536116775346377),(888,314466089750377500405987090461),(890,9076816018191838232699),(892,1153061708313116862),(893,1148550411634614491),(902,123709488275657),(910,53332622876701),(911,9076811516241478590662),(912,216055242866692),(913,218254266122244),(914,68725986992181),(915,213858904293420),(916,222652312633348),(917,131954817900625),(918,18777455033915313796304622396339535881),(919,1139528367697166352),(920,4169459609948582707241),(921,76473745654658074508828724),(922,557140121105158536195325821085),(923,3350793),(925,123709756711113),(926,11073388584),(927,28412966872742469436637188),(928,3350805),(930,5172633493308243056726681073467526),(931,25994192743172843956649988),(932,3318039),(933,3350807),(934,1463717709329129476),(936,3318043),(937,9408979023553701355741),(938,53332153114692),(939,14295441480),(940,9408924962756657594407),(941,88520954478620),(943,544997683157966889),(944,3252517),(945,1153061708313092311),(946,53330340872217),(947,3350821),(948,544997684231725141),(949,3252519),(950,38387859353260756857847833),(951,7379269648765816676439),(952,900799096821628960),(953,9372026980363044241609),(954,217707194990636),(955,216060075294796),(956,222105241501740),(957,224854020571180),(958,972888033719287941),(959,4464440855001540362265),(960,18610672678221916912980718385530798089),(962,468430992672219143),(963,8191327264457341804697),(964,1819516374951919645),(965,3252549),(966,3318085),(968,139103322218702),(969,9076870067985173897241),(970,33854018585813373099032620),(971,3837138962656239099909),(972,3318087),(974,4685936918815998025753),(975,222657145061452),(976,217709342736460),(977,314473646348514927917832454188),(978,27381252195),(979,1017926229218082952),(980,8523726907),(981,4058752127208035762239),(982,3318097),(983,14942322109752514502662),(984,4611960760547263266820),(986,34156250045217882449068076),(987,3318109),(988,123709756711065),(989,3099332256699643035672),(991,1148541614467260563),(992,10470228001),(993,15033630753),(994,69825498161177),(995,283750968464809988),(996,1148557009374421024),(997,123155772538913),(998,10268082216),(999,30830781623002576042795014),(1000,15053106176229332672544),(1001,171520924371698959144977193805692927156242),(1003,15033565217),(1004,1324114371378741267),(1005,53803250067910460447424564),(1006,4612122919824219668512),(1008,8707709974639147098152),(1009,8892344071655152361618),(1010,436899747228983321),(1013,1148550411634614478),(1014,77380661434362018832048285),(1015,1157563659410702489),(1016,9076883578784056729640),(1017,1639371844329447468),(1018,1148557009912316090),(1019,103366038814757),(1022,120960776315013),(1023,16174981192),(1024,1139543212849635529),(1025,119989724879847384238202898),(1026,77077913344507014826090704),(1029,9445881515601102069975),(1030,563003285440167961),(1034,9408924968811891384480),(1035,77380661420850671200747726),(1046,1135044009590882505),(1047,77078319285472674971369662),(1049,1139528367697264668),(1057,124257967702056),(1058,1892472),(1068,7674552683927042113669),(1069,463922444504735785),(1070,105014568730665),(1071,7969930299079226761256),(1072,132505447014564),(1073,47833453936662),(1074,5608368711287790272536),(1075,138546988761141),(1076,572023680713547829),(1077,10773461521438949605416),(1078,77078356133924276428005582),(1079,118211795427461),(1080,127007888285736),(1081,4685981958661636341798),(1082,3136207726600731697158),(1083,8486511197329034125408),(1084,76775645023134608787054745),(1085,7933005261542140330129),(1086,534855082268683806469490794558),(1096,33551454891329966674599942),(1099,534855081420106551980709978150),(1107,1139528917520556189),(1111,9445746393866841956512),(1123,463922444504809545),(1124,463924093772251215),(1125,69827377741886),(1126,4612194978517299568665),(1127,563012081533165641),(1128,33853465129440271045009424),(1129,69827377807420),(1130,13825794191),(1131,1405117107468425925369971755242266612084359209),(1132,468430990793293846),(1133,463922444504735766),(1134,1148557009174143191),(1135,572024230469492798),(1136,9408924968253812711463),(1137,14647106647829904506884),(1138,633902377437118297628939370537),(1139,1153060609606951132),(1140,563012082338439197),(1141,1144046810798473288),(1142,8254898198),(1143,97926828689898649003040838),(1144,9445872500154771898583),(1145,4161183766),(1146,1148544913740849359),(1147,9408839395470833500310),(1148,633902378470167529435764686877),(1149,495453140528119849),(1150,1148557009912430812),(1151,1148557009375469783),(1152,1067469668241768532),(1153,977347095474798616),(1154,77380661434359819808784590),(1155,633902378396466156728017879217),(1156,10469777441),(1157,140204713058492),(1158,131956831363177),(1159,140204713124056),(1160,977365238222078024),(1161,77380661425349872177651920),(1162,1040449724912705683),(1163,633902378211953671196877766696),(1164,968384434159108228),(1165,5192928282312287594472423474921662),(1166,1783494178089844768),(1167,1148557008301646014),(1168,126451958292585),(1169,5132068656567198261872026636910624),(1170,9187591007089449050137),(1171,633902378211998708843492769982),(1172,2109610787862593415526467190202438),(1173,3320765255823988736044),(1174,77380661380305078737010878),(1175,120960709206169),(1176,76473708756679523212951740),(1177,2515276310491824589985288760639516),(1178,4169369527510876241969),(1180,1139529467276443805),(1181,121510330744989),(1182,387356301292118049),(1188,9297843613625530097688),(1189,572025878998401077),(1190,508967237542551593),(1192,9335052421375286984858),(1195,139103053660317),(1197,508960090515800137),(1198,140203907670151),(1199,118207768879236),(1200,84122774044758),(1202,563017030140600349),(1203,4132561602807366795308),(1204,119861063303365),(1206,9371959420870940672028),(1207,118761551708361),(1208,7933005263191407771793),(1209,62126568054816),(1210,69826572001312),(1211,40878446666603678975598469288791932976),(1212,562979093835259945),(1213,972891882211803145),(1214,9076798001594171539609),(1217,69827377725500),(1218,1135039062661013700),(1220,1135039063399170237),(1221,8523218976),(1222,1139529467276443853),(1224,8523235366),(1225,69827377725493),(1229,436900846203641888),(1230,4686036006255144190012),(1232,1080917243191697440),(1235,8523595814),(1236,572013784035156009),(1238,15053106167432971141196),(1240,3154378774),(1241,3320792278522472734724),(1242,1135039062660972740),(1244,279247368300470294),(1246,4026966052),(1248,123315045791160495952724012),(1250,139103389196489),(1251,139103389196452),(1252,9335160511064274591891),(1253,108308070047826),(1255,139100905914525),(1256,62128917037073),(1257,122610378350624),(1258,3320765255824928448516),(1259,40134322102279),(1261,69827377856604),(1262,8523259942),(1263,9335160511064878801074),(1265,1139534965170151630),(1269,508960090381426720),(1271,4464472393944773500953),(1272,563003285104205849),(1276,68723637919776),(1277,118761685950660),(1278,68723033899040),(1279,4612194978515151822873),(1280,83015275585544),(1281,508946892819054600),(1283,508963937396793361),(1284,4169401049959085973529),(1285,51682885550105),(1286,3557081110),(1288,4685981958111478079561),(1289,68727664943149),(1290,508960090515644448),(1292,4612240023311276949550),(1293,69827377897532),(1294,118761551708253),(1296,563012079989465129),(1298,5192928283521803164900275335512086),(1299,10201243701),(1300,572013783632502857),(1301,1017903684128571477),(1302,103912238432348),(1304,436871705521209361),(1305,47834259308569),(1308,572010484829126688),(1310,4132561614353581309996),(1315,1139533865389334624),(1316,68723033915428),(1317,4169432588350818664516),(1321,53332488560657),(1322,140202699579596),(1324,68725651431484),(1325,563000536661000252),(1327,1157562001888608368),(1328,900805697582309448),(1330,18135842874295424141901830),(1332,3837251556495415623705),(1336,1139532216055480524),(1337,53332421566486),(1338,77078356160951921304854741),(1340,1819524076029780000),(1342,563017031214342189),(1343,136905372737751),(1344,139103053717710),(1345,117112149426308),(1348,463918595274252313),(1350,4464440867097980248089),(1351,563017030140936269),(1352,33854018585804027250196524),(1354,8523849822),(1355,69827377766487),(1356,9076811516241478590614),(1357,4649007398023202455628),(1359,53330340814865),(1360,4058752127208035762198),(1361,9664471073),(1362,10469679157),(1363,4169432575156477370376),(1364,468425493705203782),(1365,2109610787862814789968349610188870),(1367,8523409190731657134287),(1371,222108932603936),(1375,77380661380305078804144288),(1377,8523368657784918974599),(1378,118761551593565),(1380,9298194951023394496617),(1381,1035937873579024425),(1382,32946770778245046251143196),(1384,572025879736934494),(1385,279247368904425476),(1386,68010268680581851062206621),(1387,130302598029444),(1388,9408852906269715513494),(1389,127008023036070),(1390,119860794826897),(1391,9372026932528314458153),(1392,463918595878494230),(1393,4058752127208035786790),(1394,1148557006959247517),(1397,387356301359226904),(1398,178125984563269),(1400,1139540462862303355),(1405,62128917020689),(1407,69827377872958),(1408,1134992877668343840),(1409,77380661402831873436532908),(1410,1135033560404377661),(1411,1135017067729715261),(1412,1080973869852729385),(1414,1035942826683719814),(1415,609133602644441523648273203334),(1417,2576175538829759720132764454305838),(1419,508960090381426713),(1420,7047444454062500708488),(1421,4169432588350818648072),(1423,218254736023556),(1424,69825498669118),(1425,1837530776884428881),(1426,1148541614467752086),(1427,31434395815928970195705864),(1428,130300651741276),(1430,62126433837088),(1431,4575283472122610548780),(1433,4160954387),(1434,53332421550148),(1435,572010485097168925),(1436,572010485097603104),(1437,62126433706001),(1438,1148540514956067020),(1439,47833453936665),(1440,123709488275613),(1444,9408812373322977894601),(1445,222653050986502),(1446,8523227183),(1448,222656809082886),(1449,508960090381459488),(1450,328785314934104086),(1451,67103352950395508716527657),(1453,4132561604457372418052),(1454,9408965508355497582782),(1457,68010268680586249578455185),(1458,1148557009375387855),(1459,9408979020803647135934),(1461,468430990793490473),(1464,68725651152941),(1465,8389361723),(1466,3837386691975785865248),(1469,10847144904494917246982),(1471,8523595835),(1472,130857387614409),(1473,1148550411634532553),(1474,120960709206212),(1475,12684083232),(1478,572024229395554336),(1479,69827377455136),(1480,3099287206958534279172),(1481,22542136057863),(1482,57177356419077),(1486,572024229395554366),(1488,9187469457737461080260),(1489,4169401060405856100425),(1491,1837521980522930254),(1495,222105241526313),(1496,69822209974304),(1501,9335115471767049961629),(1505,1153060609002537147),(1507,67625804152854),(1510,68727664812061),(1511,1824027674583752780),(1512,1783495277937418316),(1513,136903963369685),(1514,7969916788280344584325),(1516,563003286044188704),(1518,68725987065885),(1521,118211795820677),(1522,68727060406304),(1523,7969961828125110313095),(1526,224855832338438),(1527,468430989316923428),(1530,8523395679932774531204),(1531,8117490733720645378193),(1532,1148557009375371469),(1533,140204444623064),(1535,77078356138419077612617814),(1536,3837359659931050475552),(1537,391853301903335431),(1538,117106310848599),(1541,9445881510652762874046),(1543,6912622639),(1544,468430992672440327),(1546,4686036006805034360880),(1547,1148538315999994054),(1548,42374132388109497791028127430919815206),(1550,68727664902197),(1551,1076486768202145926),(1554,8523317280),(1555,9372080965826292457557),(1556,1148538315999994006),(1557,9371513496330056687701),(1558,4990042280206309504225031604084886),(1559,882795695307456572),(1560,132506654974148),(1563,14362312789),(1567,15839584420),(1568,15839584452),(1571,563003284903239712),(1573,8523382169133892935827),(1574,1842020078028251140),(1578,123709823819977),(1579,123709823836373),(1580,563003285842878496),(1581,4612194978516762697760),(1582,68725651120160),(1583,9187564039927510933664),(1585,1126035162276708530),(1588,626473225859204689792445423649),(1590,77380144799411771899830473),(1591,990910679573143685),(1592,77077913344508114605678737),(1594,1148544913740783817),(1595,9445881521099398504670),(1596,9445881510652964102334),(1601,9335178530960543547549),(1603,45943830283361617287807000),(1605,129756667912356),(1606,126456656355462),(1607,1035913686403563605),(1608,9076770979996205965462),(1609,139104932864213),(1610,118761551708365),(1611,1008922871206420505),(1612,631423777164660360175984369734),(1613,1148554810687758552),(1614,140204444491992),(1615,572014334193319983),(1617,69827176570983),(1618,123709555384525),(1619,9076798002144061571207),(1623,139104396001444),(1625,40133852315665),(1628,1139528917520195737),(1631,436896997912944662),(1632,1130525566757953671),(1633,34088887230489),(1634,123709353959581),(1636,118761551634579),(1637,572025879736934462),(1638,120960776315027),(1641,1139534415481462938),(1642,972865490710093833),(1643,8523317296),(1644,9408852908469007302810),(1648,1071983719337238694),(1649,8523235350),(1650,8523259926),(1651,69824827269145),(1653,9076798003793396162695),(1655,1076479072627450006),(1660,77380144799408472895103136),(1662,9445881516149381390512),(1664,10201260055),(1665,9076798003793396162710),(1668,127002116546585),(1669,140204713058524),(1671,8302025743848535490655),(1672,12483657775),(1674,1013422626637562001),(1675,3800254483357342154756),(1677,222105442828317),(1678,12818227222),(1679,8523332621290379026567),(1681,140203907670182),(1684,31131979916104222539661316),(1686,37783433377475084505653318),(1687,10201341985),(1689,563003285440069692),(1690,1080990362527146057),(1691,8389042212),(1692,9445881522749001416924),(1696,563000534983090213),(1697,131957436235919),(1698,563000534513369133),(1699,47834259144711),(1701,24741763350557),(1702,1139534415213011097),(1704,14430150857),(1705,1148557009375518910),(1706,9335178463333262827537),(1707,4686036001855420047430),(1708,508960089374457885),(1709,631423777755100336306609701014),(1710,572025879535558743),(1711,436901396831920160),(1712,123709286195287),(1714,831929559901807477600748306448),(1715,38085295888482371839295534),(1722,222105442885678),(1723,508960089911697440),(1724,9076811514592278274198),(1726,572024230469156911),(1727,9371959417022582866041),(1728,120411020501149),(1729,1013427027636789384),(1730,123709421158521),(1731,8301998720048258031644),(1732,77380144799410672321093833),(1734,8486515701484524347494),(1735,139103322169557),(1736,1013428677710069917),(1739,6241632285),(1740,1139547611097391305),(1741,1035944469373296665),(1742,9408979023553500029150),(1743,1139537163924217958),(1745,314474553005990655443782287404),(1746,9335174030109628235964),(1747,9335137995815655211208),(1749,463918595274121235),(1750,4094124070),(1751,57181517258799),(1752,4058752127208774099017),(1753,544757996422807953489852440646),(1755,9408924968811555397777),(1757,4649011904371877331020),(1758,1148538315932745878),(1759,309510702373046268248740380676),(1761,563017029335531597),(1763,1819524076835577909),(1765,4095636594410694066220),(1766,1747425245675167748),(1767,139652338819167),(1769,391841756762791940),(1771,77380144799411770892746909),(1772,307043285955930541509908742220),(1773,68727664771117),(1774,10256777048638680662034),(1775,29017651170518961356374044),(1777,1040455223679312073),(1780,3320765255823653019654),(1782,123709689569425),(1785,563003285440143392),(1786,1139547611097399511),(1787,9482747966750479745108),(1788,9076770979995400216723),(1790,37480131907821365579317276),(1792,1144037465621504206),(1793,7896165820435117293640),(1794,21761550277852453192908804),(1795,569519521424225367047592394886),(1796,1148557009912447198),(1797,4169459613798484222000),(1799,136905774579814),(1800,136903762026520),(1801,222105375678496),(1802,3837359664329499680836),(1805,495453140527947798),(1807,1139543211977023664),(1808,1153054009718202557),(1811,8191327264454791602311),(1813,4686022496006420889679),(1814,572004986935435337),(1815,7231862353554427674757),(1817,9076838540038265684103),(1819,1918587497651042828292),(1820,1783478785128718412),(1821,13503521126143398363185),(1822,572019282331631663),(1823,85772108308513),(1824,47832916992025),(1825,1080980469002928181),(1826,1108016365720846471),(1827,9335174030109628235837),(1828,463918595072925721),(1829,56629010014249),(1830,37783101318059662709833774),(1831,468430989316923400),(1833,9445881516150925058238),(1835,3837138962656239230993),(1838,6308945939),(1839,69825498636313),(1841,69825297104934),(1844,572014334193623081),(1845,224854221955118),(1846,4685936917166730846270),(1847,7933036810931807658129),(1848,53330475089945),(1849,572014334193483817),(1851,68726725238869),(1853,56629009915926),(1854,3837251556495415607321),(1855,1035941177416278183),(1856,1148550411634598095),(1857,252558206309889687446362308612),(1858,3837161484502868164616),(1859,69827377856572),(1860,1148554810352132297),(1861,69827377897575),(1863,4058752127208505663561),(1864,954873076997595161),(1865,255033179472752825838554259460),(1866,31131979916107522685370393),(1867,77380661294670157846200361),(1868,2140029502324100751364),(1869,1008922874964869173),(1871,4161232934),(1872,572024229798355023),(1873,1787969185918369801),(1874,68725584339012),(1875,9076798001594171441305),(1876,53332488618013),(1877,9408924972110023606472),(1878,62126568210473),(1880,68726725271643),(1884,68727060545581),(1886,508967238012370989),(1887,563003283896442905),(1889,47830433603591),(1890,30829748429675369062522886),(1891,4169432579003291901989),(1894,887266307572621385),(1896,222109872152620),(1897,4685981958661636407358),(1899,572019281995743291),(1900,1040401339421220926),(1904,9445881502405955821775),(1906,57181517570055),(1910,4169432579004164341805),(1911,53330475032593),(1912,508960090381426717),(1915,508963938873499696),(1916,2619671861042153185284),(1918,468412297619251205),(1919,1842023930479697924),(1920,9408979007059282010313),(1922,40878142403238241520247975905333608473),(1924,807168341448901064183173947460),(1925,572010484829167641),(1927,508966138500735024),(1931,572010485164662857),(1932,132504910110884),(1933,68725584339004),(1934,139104396042404),(1935,8265145769249046364316),(1936,1013431426824650909),(1937,123709890871453),(1941,69825498415129),(1942,69521204585161854402232454),(1943,8389492795),(1944,122602056712224),(1945,8389091360),(1946,8523395679932775022742),(1947,8523825262),(1949,572004437380735000),(1951,38388006882170751916015677),(1955,88255421988844984502124548),(1963,69825095983126),(1964,53332488618009),(1968,797199263834374224),(1969,76171182140351089174904989),(1970,37782363340203724858834988),(1972,508960090381033489),(1975,508966138500743209),(1976,57177826205701),(1979,123705863905296),(1980,140203907670214),(1986,1639378441399410732),(1988,9408979023553701331164),(1989,139105067212964),(1990,563000536124137532),(1991,1139543211977179300),(1993,123709890199580),(1996,16712130686),(1997,69825498259473),(2002,544992182982221832),(2006,1013422626637553797),(2007,117655865196629),(2008,1139528367697231896),(2010,16980295892),(2014,1085498917339480236),(2019,1139540462795194525),(2021,2250741493062791380996),(2023,1153060609606656157),(2024,69825901010985),(2033,1080990367828746281),(2035,1062973771504853198),(2037,1080980469271363637),(2038,4169459613796068098093),(2039,1139547059529613432),(2040,38085258954455229361668140),(2042,69825498415133),(2044,56628405936150),(2045,14227513369),(2047,53330475188249),(2049,3099179118368118587396),(2051,34088887197719),(2055,9408979023552627589277),(2056,68727664525357),(2058,1139531116745236676),(2059,9408924972110761762992),(2064,1564845),(2070,122601385541654),(2071,1139543212782469326),(2073,222104100536349),(2075,436891499951816733),(2076,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596662 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11322bdc1db1dd9 0x13dc299493785d2 0x24fe08888550a67 0x116c424894188de) (w 0x3b1c694445b909a 0x36c07b82eb0606 0x1cbc4de85b9089a 0x102c0ab8169127a)) (q (w 0x220442a83bf01de 0x1b4392889f1142 0xc3a1dfc16b0d1a 0x9942078a530c8e) (w 0x102c16c8169047e 0x22544478143181e 0x4441df887f1126 0x12f4426816b04aa))) (q (q (w 0x2e1a0b4c68d08b6 0x177c2f4893105d6 0x2a6c1f084d30c7a 0x7bc2bb84c909ce) (w 0x1b43468285142a 0xb7c41543bf8816 0x177c273840f9262 0xba418186450b2a)) (q (w 0x102c35186890d1a 0x5a43e6445b82c2 0x206599808082d3 0x5ac36c83bf10a9) (w 0x12f642881690f86 0xc0437b86930255 0x2334409412b85d2 0xa1462e841889a7)))) (q (q (q (w 0x59c1518bd9101a 0x12f427b84d31046 0x17a225ec84702d2 0x180431e8ebd0776) (w 0xba417582ef0dfa 0x2aa454d44d38a72 0x122c2ef83350866 0x26e415a80f70daa)) (q (w 0x1a242698fff08d2 0x139c20586d908de 0x59c50a84c90a72 0x104c49945958d46) (w 0x3b9419d81431362 0x22642ca888f01f6 0x3ee0b38a150992 0x18e435a878d156d))) (q (q (w 0x2a6c77b83db0866 0x1ac427d871b0d3a 0x59c50a84c901f6 0x206c4498895162e) (w 0x5ac36c84bd10fe 0x3ee3468169098a 0x19d46608c1f0911 0x50e34486f70df2)) (q (w 0x15ca07dc0fb1099 0x5a616284f70fba 0x1f243e684bd90aa 0x273c484459581f6) (w 0x17ac48581e90c46 0x3ec42586398d12 0x24fa2cac59500da 0x14c22cac59500da))))) (q (q (q (q (w 0x1f32298c5df0622 0xdc41d545958b2a 0x3f3c28b8caf05d2 0x26f409b817715d6) (w 0x1c040a286a301da 0x1f3448582b51a16 0x1c943e643718222 0x3ec2ca83711592)) (q (w 0x145e31c87c886e3 0x145c40e81670f91 0x145e1b8806d01f6 0x2d9422b83cb0755) (w 0x12f22cac7010d12 0x12f628b83710f86 0x2a6c75285311ced 0x15cc1eb8df300da))) (q (q (w 0x210a298c4f70aee 0x30045ba83110b26 0x39dc0728b5a8b27 0xad406846399d4a) (w 0x34618880271a66 0x1b6442a87c30a61 0x12f61b88517097a 0x388438e85391605)) (q (w 0x3f3c1e1813707ea 0x342c4858b650756 0x115c34486a30e02 0x145e2e788808787) (w 0x2b2411383c3113e 0x19f413943c38e4a 0x1dec4d880f7091a 0xf5c3ee89c1056a)))) (q (q (q (w 0x37cc62e85770a72 0x1f0c27b8b730ae6 0x18cc34485951592 0x1a3426283c30e7a) (w 0x51428b8d9e8a63 0x1f6c1ba83b28a2f 0x7f413e8253025e 0x1dec177830d0456)) (q (w 0x31742bb83d71382 0x13dc5b985731be6 0x145c56481b10457 0x12f41e1873d0a62) (w 0x18cc3468371098a 0x11c43e340fb81f6 0x641b8c9f90363 0x3ec42443759a6e))) (q (q (w 0xdc61b88d3681f7 0x403a07dc0fb1099 0xece35187030fda 0x140c17485091075) (w 0x1c0c436891f0766 0x3b442a84a10d12 0xf0e07d80431096 0x214453e86930cfd)) (q (w 0x3dc47982eb1a52 0x1a241b88157024e 0x128403a884f01b6 0x12f607785550f7e) (w 0x12f4284c0431095 0x194a1e1c3c301f6 0x80c0d083d309e6 0x3eb450688f30756)))))) (q (q (q (q (q (w 0x389c093800f01ee 0x44407789bd01b6 0x1d612a80750942 0x8c20d0c3c3144d) (w 0x222c2b2820f01da 0x194a107c0431102 0x34dc03a8c0f0a02 0x1efc309816f04aa)) (q (w 0x20c402188810aaa 0xb1444280ef01da 0x1d4073881880eb 0x1d607d81a1041e) (w 0x237428183ef0f0d 0x128442a870310da 0x87c47c41a18aaa 0x321c381891f11ba))) (q (q (w 0x15542b286d9104e 0x2dc00f8ad6841f 0x55c0e482230da2 0xfac18583090976) (w 0x13541748d43043e 0x1a8c436891f11ba 0x7e10788550e06 0x1554381873d0abd)) (q (w 0x68400f82b510aa 0x1d407d80431096 0x2de03a87cc803f 0x2e404b80a30755) (w 0x752051cded0076 0xec05c80950142 0xea440585510b06 0xee34480710146)))) (q (q (q (w 0x11441b18133161d 0x1a241d483a70d52 0x334247858c812b 0x3454216800f018e) (w 0x2661d583630132 0x19746078c11057d 0x1a050c0eb0cc2 0x45c3a78381062e)) (q (w 0xa8431d827f025a 0x3c6c34c8f2f04b2 0xce440140079666 0x752051cdaf0eea) (w 0xec12480c78486 0xee3fd873d05aa 0x190a066c1710ff5 0x3c6c3da839107fa))) (q (q (w 0x16bc14040eb919e 0x178c3308c990c7e 0xbac17480eb1426 0xff405140eb85de) (w 0x45e59d87fa8147 0x4b6187811301d5 0xf4c79180950131 0x1554427812d126a)) (q (w 0xbac4678f1b0d12 0x5ac59d80cd022e 0x204c59d80cd0076 0x1c31b85b68077) (w 0x28c1c840079e5e 0x3ae446780e1000e 0xc241168b330616 0x5ac409803b109e))))) (q (q (q (q (w 0x204c070882b10a2 0x275c5a884f0800f 0x275c43a403b8602 0xb9c141409983de) (w 0xaec01d80990226 0x21d201dc84f0592 0x2664eb830d1b5e 0x204c003803b10a1)) (q (w 0x7c03a80fb016e 0x212442380fb0a12 0x21543a98d38800f 0x1c34485550e12) (w 0x10c425801f81f6 0x1e4436b403b81f6 0x1d63848b650be6 0xeac0ea82ab19a5))) (q (q (w 0x2d9428f80750c46 0x3c8203ac91f11ba 0x128430982870166 0x2152051c5550e12) (w 0x50a05bc2b500ea 0x10c38484a1126e 0x24dc49641178aaa 0x20441b881571bae)) (q (w 0x1c2407780e7022e 0x3ec2aa8043000e 0x10c425803b01da 0xf1c421403b81f6) (w 0xeac33c842b100a 0x128430980b30cb6 0x155401d80070e12 0x2ce00f86b101f6)))) (q (q (q (w 0xeac2fa809b03f1 0x2c0c37b81830d52 0x1a242aa87090412 0x188c15882f88137) (w 0x1144288876319b2 0x45e34485550e12 0xf041d5841f19f9 0x26a096c7090e7a)) (q (w 0x2cc409413385b6 0xc24111812c8167 0x1c2458182e9022e 0x4ca0c1c6890aaa) (w 0x20ac0c1824b2042 0x3ec01d800701c2 0x188415941338166 0x93c63883ab09ce))) (q (q (w 0x55c1718dd7086a 0x26442741838e12 0x155417481170306 0x92c04d40998d12) (w 0x155438480991606 0xb2c15d882b0d12 0x2cc09982b50592 0x7c01d80fb000e)) (q (w 0x10c4258211108e 0x2d72003c84901f6 0x19d4244401f8c02 0x17c421383aa8077) (w 0x266351870116ca 0x15d204dcdf9001d 0x1fec2bc841109a6 0x1f2059c8550d46))))))) (q (q (q (q (q (q (w 0x2d741fc86011ec2 0x1f61a68487014e 0x305c1d5841d1cdd 0x234049802900fa) (w 0x42403b86a3094a 0xa43eb80b28053 0x3dc4b088f305d2 0x1a3429988550b0a)) (q (w 0x1c344811108de 0x2cc4e8402990a2 0x21440ab8169053e 0x4ec344802902da) (w 0x262014c84d154a 0x1f2203ec9410d12 0x3b4299883f1212 0x1f603e811108de))) (q (q (w 0xa64268029000e 0x1c014807d1219 0x2c2014ca27109a 0x304007407d8e06) (w 0x1efc03e808d06aa 0x217c2878322811b 0x10bc3848c6d0b1e 0xa424e8555011a)) (q (w 0x2d943c84029800e 0xa60148a26811b 0x127421783230b1d 0x15543848c6d011a) (w 0xa60148848811b 0x1d9417582371d25 0x38c0f782551ffe 0x1c94113409982ce)))) (q (q (q (w 0x22da058c8ab1142 0x22a4059c6830e4a 0x2c67d780b10b92 0x159c46483b713a9) (w 0x89c21f82770eaa 0xda407786331096 0x1c058884d0166 0xa601485090052)) (q (w 0x38ba058c5f90fc1 0x15a46a240b38652 0xa442440c188e2 0x5fc060873e8053) (w 0x30669b801904aa 0x85c10d8a5516b9 0x71c1e880b103aa 0x3ee04586a30e7a))) (q (q (w 0x171462e86391535 0x1f3208bcbd907ae 0x31c07d41338052 0x1cf416a82df0162) (w 0x2bc3518d550ff6 0x21540148133000e 0x2bb475240af909a 0x24741eb878b1256)) (q (w 0x35dc2b98be50aee 0x2c627b8b7303de 0x21343e683690f86 0x2be0148007015e) (w 0x31e42a857d10a1 0x203207dc7cd1025 0x1b6407d8167022e 0x31c27b806d06d2))))) (q (q (q (q (w 0xa400380af109a 0x1f40e940af9f5e 0x144439a407d800e 0x22c23581710732) (w 0xe2a063c49d0862 0x3ea050c5050142 0x192c32241178052 0x9ca0b4ce771e1e)) (q (w 0x177c0b8c59d0cf6 0xad415d81690307 0x1fec59d823f046a 0x1cf406382e303de) (w 0x45c42a80e11056 0x18cc03e80070aaa 0x204a03ec029015e 0x31e0038851011a))) (q (q (w 0x45e2aa87090a41 0x1f406388510d4a 0x1f67d780af000e 0x4cc21e40af9242) (w 0x1f0c11540c780fa 0x1f43e6881f0e7a 0x31c2be8855015e 0x2132063c029000e)) (q (w 0x4443e1873d0456 0x2bc486857d10aa 0x31c003802900fa 0x19c47108272815f) (w 0x1cf41fa8f191606 0x1554384842f0d12 0x1f4014890d011a 0x30ba003c0af000e)))) (q (q (q (w 0x2ba014ca5b0622 0x1e42480070a12 0x71a03ec2b50305 0x21c0a5817711aa) (w 0xefc6348aa3137a 0x20ac351840b12ae 0x3b43928855108e 0xd7c11040878db2)) (q (w 0x23646a85bf0b86 0x2a8c2ef82431775 0x102c4ab83bf0c8a 0x2154423882b030a) (w 0x21c11180ed0e4a 0x1c2cb88f50db2 0x213418c88511026 0x1c9461b408781ce))) (q (q (w 0x21e4268087015f 0x31e614832f0b3d 0x19fa091c7030245 0x16fc48b88550dce) (w 0x2834479819105d2 0x62406380f70246 0x155434384a1068a 0x31e003859711ea)) (q (w 0x211a099c4fd14c9 0x31e0438a27018e 0x75c099c7c70265 0x16a42d18027029e) (w 0xa406d816f09ce 0xb1440e817701de 0xecc42a80e71a6e 0x95402180070d0e)))))) (q (q (q (q (q (w 0x31c04380ed1b0e 0x36f4129826c804f 0x21e4e283ab13be 0xd4c0f983290789) (w 0x209a063c34f034e 0x21e40f8725010e 0x27240078189060d 0x6141d581d508a2)) (q (w 0x6940d38597138a 0x39c04340db869e 0xd3c63a8191018e 0x9c1a986870b2e) (w 0x2bc4264087800e 0x3a043c0870297 0x2b64144845303ce 0x12746f183530dda))) (q (q (w 0x21c0038509029f 0x369c6854027804e 0x2154392884c810f 0x2e0c0038027010e) (w 0x21e0a58007004e 0x9c04383950a11 0x31d406d4027800e 0x28aa043c6870b2e)) (q (w 0xeaa06dc5970e7a 0x2d9438083cb0ec6 0x60e01387cc8297 0x33ac681800b0219) (w 0x271c1d583330ab2 0x165c39e859f11ea 0x60c34684c50d0e 0x2e42a8007004e)))) (q (q (q (w 0x13e438e8d5f0995 0x2b418641839aee 0xe8c3cf821309e2 0x2b620481670802) (w 0x215400380870015 0x21e27b80da8017 0x7442ac82f91815 0xf242ff83ab039e)) (q (w 0x1cf42ce884311ea 0x1c6c01380070b2e 0x2e346800b0d62 0x1a1c30d814b10a9) (w 0x1c0058027010e 0x1c0438c37109a 0x2152005c84d004e 0x1c0c48240879f6a))) (q (q (w 0x3dc2dd40db8aaa 0x64413e828105d2 0x71c12986770cfa 0x7d4199802304e6) (w 0x167c1e485ff03da 0x1c2cb873d0b3a 0x1c2aa814f0246 0x2a0a7c00b004e)) (q (w 0x4b20a7c14f0a12 0x53c37d8d230386 0x21240058027000e 0x1eec0f887388017) (w 0x1dea013c01901e6 0x11c4116876710d6 0xb140b387650fa2 0x9e002802681e7))))) (q (q (q (q (w 0x4b63b587d90e45 0x2922060c2950181 0x26220a7c2550f8e 0x1a340d741898792) (w 0x2e20d7c00b0343 0x30a41c48dbd071a 0x21541dc88468387 0xcd433241c98a72)) (q (w 0x1a24246848b0cea 0x21b20e9c0f703a3 0x2fda0f3c7030a06 0x165c4e2416d82da) (w 0x7ce3af884a83db 0x5840f1836d1d59 0xefc0f08f6f08b6 0x211c0f5819b0816))) (q (q (w 0x2c2eb86d9109e 0x38120fac1af10aa 0x3dc019828104b6 0x7e60cd81d10cca) (w 0x1c741d583d11055 0x7e429c855b0ab2 0x1fec0f58fa5002a 0x8ec35185d7109e)) (q (w 0x4440fa84a506d2 0x1a8c00585d71aaa 0xa0a0fac84d10aa 0x64402e80571c6e) (w 0x48202bc5c70c62 0x156c1ac80570cf2 0xb7c5728fc70756 0x584484845b0bbe)))) (q (q (q (w 0x382c1df8f6f0c02 0x44434486d90816 0x15e42a85d70476 0x14e41e3871d081d) (w 0xb8421483450d8e 0x22460b83ab17aa 0x211c1a984a50dd6 0x355434687fb00ae)) (q (w 0x2c42a85d70d46 0x15e42681af03ea 0xa0c70d82e9003d 0x1a3c0ea401f8336) (w 0x7940f782d28243 0xa5c5ae86010c7e 0x1f0c596830d05d2 0x2c02b85d70476))) (q (q (w 0x17a20f2c6a3035e 0x1b54297862f03f6 0x2d74300863f0bbe 0xc3415a82b905d2) (w 0x5846ac8b2d1a96 0x175c11d81e50276 0x7920fac6a30016 0x15c0fa881f01c2)) (q (w 0x15cc27385f683cb 0x2cb415a868d03eb 0x14e452a87c3109a 0x2154005805703ca) (w 0xeac0f68a6083cb 0x255c2b98a9b098e 0x18fc2ef86d509ce 0x102c1ff86010c4e)))))))) (q (q (q (q (q (q (q (w 0xad417489230cae 0x1b645968d77061a 0x8ec0f2805708de 0x1f0c351800b0bae) (w 0xad40fa41e580ae 0x295434687c3165a 0x15c00581e50a72 0x2c202bc855109a)) (q (w 0x2c627b85770816 0xa0c00a80331c6d 0x7ac0cd8fa51d2e 0x59c2eb823b109e) (w 0x2c4344812b02c2 0x5a60c081688067 0x7ac7d28607002a 0x175c75c823b11f6))) (q (q (w 0x1a3438d803283cb 0x2c0d780570d62 0x22403b80a68067 0x1f5c48480970852) (w 0x156c52a81c90f86 0x1ac405881570066 0x2c402b403380ae 0x2260178e3680ef)) (q (w 0x3dc406781951c6d 0x1a2411d81610256 0x1c6c08884f70bae 0x1ac400581af0d1a) (w 0x272a053c07700ae 0x6ac0168d1f0886 0x2e040c88629172a 0x29c40940b1869e)))) (q (q (q (w 0x43401687ce8257 0xf6c244848b08a6 0xda450484c5066a 0xeaa0cac46f0d1a) (w 0x1cc02381c30f4e 0x23432181ab0446 0x2e0430086270c52 0x6544238353069e)) (q (w 0x2c2eb86890ff6 0x55c2b785970b4a 0xcc053805709ee 0x1ce095807702ca) (w 0xa040dd863b025d 0x39406a8dbf0332 0xffc20381130232 0x1dc09580730816))) (q (q (w 0x15c27b800b0bae 0x72405887fa80e7 0x15bc1fc83ff0822 0x1cc29c8a55075a) (w 0x2c2eb84f70066 0x5a2019c0570d62 0x2cb40f782c90576 0x79202bc23b0bae)) (q (w 0x7aa039cead0576 0xcc426407780ae 0x1aac1558b5c8067 0x53479181390c4e) (w 0x236049855502aa 0x19d43548aaf0755 0x18a458c8b5c814f 0x1ec049808d090a))))) (q (q (q (q (w 0x3eb405387bf0aaa 0x1bac1d5407b8942 0x48c0f3408d9bc6 0xcd433a85248127) (w 0x3dc2aa86c9003e 0xeaa053c55503a2 0x378c37580830ae2 0x2a9a058c34506a6)) (q (w 0x22144048335009e 0x744245806f024e 0x1dc18080ea81ab 0x211c2eb823b00e6) (w 0x1a2406a80f7109e 0x24c42a800b0bae 0x6bc713800f0022 0xcc3df85550942))) (q (q (w 0x1ec31587fa80e7 0x3c0058073108e 0x155425081af1c4e 0x1492039c0330f7e) (w 0xac19a84910b42 0x66c194818d11b2 0x234015c5d7109e 0x2b5430a808301ee)) (q (w 0x2c713800f00e6 0x128404987bf0aaa 0x213a039c1af0066 0x213a03bc55503a2) (w 0x1ee2eb882b0142 0x13c0de815d00ad 0x175c25087bf024e 0x8ec008800910aa)))) (q (q (q (w 0x33c06c827a80af 0x20ac423850505a2 0x21542eb805701ee 0x1ec1a2823b0022) (w 0x2c049885500e6 0x6bc01984a10aaa 0x257c08f802a80af 0x175c250807701ee)) (q (w 0x2c04980570162 0xcc2508555035e 0x2c04174891e8057 0x3ddc0b7875b055a) (w 0x1594015815702e6 0x2c149800b0066 0x974271402b8d1a 0xae01588508067))) (q (q (w 0x15e0c6807f0165 0x7e2e881d3003d 0x3a5c00f83350075 0x2d4200fc5d10d12) (w 0x44c141403b9726 0x29a413a803b0606 0x29a01dc5d10336 0x7ca039c5d1093a)) (q (w 0x1ec203bc00b0056 0x1e3a03dca691ee2 0xc6c29f847b1dfe 0x26d400d83ad13aa) (w 0x165c13b845d0622 0x17442ed84f71166 0x89c21f81451156 0x1dc450804300da)))))) (q (q (q (q (q (w 0xae424800b0056 0x36a03bc4fb16a5 0x1fe34488dd19de 0x3e408a875d1e8d) (w 0x190446b408d972a 0x2863cb81ba8127 0x2152053c065164d 0x354c44540b197fe)) (q (w 0x2c2ed802b1596 0x3565c1884e8167 0x55c3eb8971108d 0x1adc2ef818681b3) (w 0x36e30d882f0d26 0x345a075c54b0015 0x66c01781b702f2 0x9540778fa51ff2))) (q (q (w 0x3e66a98854805f 0xac005802f109e 0x354059411f85d2 0x2ce015800b0ba2) (w 0x2d9c5b283cb1679 0x215406ac6890e02 0xba401580b3023e 0x34cc4bc89668167)) (q (w 0x47e16282550ace 0x3502091c1f11b99 0x6dc00a81230592 0x1af2093cfa50336) (w 0x4ae27b8d330fe6 0x37cc2b984190aed 0x1dec3ea812b0602 0x13dc17782eb03e2)))) (q (q (q (w 0x644691884e8273 0xb2435e81e3036e 0x47c27b81270272 0x18cc17582ef0166) (w 0x211a093c00b0056 0x644427861b19c2 0x1d9407880bf0502 0xedc18d878f0e82)) (q (w 0x1af40b086610036 0xb2462e8ddb1a66 0x49c2e885db0272 0x18cc05984f7023e) (w 0xbbc175800b0056 0xbe2e8802e8167 0xc3c0b084dd1069 0x54017812303be))) (q (q (w 0x17447d2819b036e 0xac11380b110aa 0xbe059800b05d2 0x1d62058c0b31f5d) (w 0x3c405f828108f6 0x275418d878f0e82 0x198432f801b076e 0x34cc78d86bd02c2)) (q (w 0xb2462e8ddb0eca 0x2c42e885db0272 0x2cc01784f7023e 0xac31982eb05de) (w 0x2fc140402f8016 0xbc42640b184b6 0x2ce47081b6805f 0x186c34f8907202d))))) (q (q (q (q (w 0xa4a078c42f0e12 0x1adc27385870942 0xeb4319868d0a6e 0x1aa41d588550856) (w 0x247c2aa86f70d26 0xac10487090d12 0xbac177884b0016 0x47e017804305d2)) (q (w 0xe5437b83671595 0x1c2400586890aaa 0x2202093c02b0412 0x176c0938d8d01e2) (w 0x49e015800b0ba2 0x1c2434485551605 0x10c08f81d71096 0xbe01582e9005e))) (q (q (w 0x354c06a8e4b109d 0x2c017802b10aa 0x3dc40448fa481ab 0x22406d884e8113) (w 0x39c427b8f7115a6 0xb2c16286b10056 0xbc005830901aa 0xcd407b8d5a81b7)) (q (w 0x23ec5b582830c02 0x2ca08fc6890336 0x22a441786770fee 0xad401580db023e) (w 0xc2406a82c50d62 0x3772059c02f0016 0x1d2c09781930162 0xfec1d18a3d1256)))) (q (q (q (w 0x3dc09480d90882 0x15bc04b8ad3029a 0x1b427b89091ee2 0xc2415d82b502ae) (w 0xc343e181110fae 0x15641d5884d075a 0x35405985390ab6 0x2c017802b0c66)) (q (w 0x2c6485802a812f 0x2ce691895d10b9 0x5840158089109e 0x39c40588855058a) (w 0x2c1868309056a 0x25c7b88ad3005e 0x212c426802f0016 0x2c442a408980da))) (q (q (w 0xbc18482b50592 0x9544bc40898112 0xac05b8308812f 0x249a058c089005e) (w 0x2de2aa86890e12 0x2dc30d8dd71071 0x2de2aa87090df2 0x22144108b3300f5)) (q (w 0x1c2412888390146 0x2cc16582b500ea 0x239405882cb016e 0xc340ab802b0e12) (w 0xbc00580890612 0x2c2a580759f5e 0x4bc6e1853680f7 0x9f40fd86610cce))))))) (q (q (q (q (q (q (w 0x348c4ae81910356 0x36b427b82c90c66 0x348c485819110aa 0xac18482b501d6) (w 0x2c03a884d005e 0x49c059807a805f 0x2c03a802f0086 0x274c685402f8056)) (q (w 0xfec4e0407596ce 0xc146f985771aca 0x1dec3d687d50256 0x13dc5b987790e4e) (w 0x894117884d00f7 0x2c11c802b0c66 0x1d442a4089805e 0xac72582e90606))) (q (q (w 0x1d6427800b005e 0x242c0a586230975 0x2c642a80a38d12 0x21347d7802b00ea) (w 0x8e4112807a80eb 0x1d203dc4f716e2 0x3e203ac0eb0112 0xac03a800b0166)) (q (w 0x18cc005802f00f6 0xaa03ac84d0056 0x212c42a807511fe 0x2022044c0750086) (w 0x1c246db84a1003e 0x7e2aa800b0056 0xbfc19c8f651831 0x239474b82e905d6)))) (q (q (q (w 0x8bc11288210336 0x213a05bc5550d12 0xac38480b70076 0x2c11c801f0112) (w 0x206201dc075005e 0x211a044c82100e6 0x1cc41c40b78076 0x22407080b7022e)) (q (w 0x8e4015801f0076 0xe540058075005e 0x323a00fc0750056 0x20244428db7022e) (w 0x7c2e885db072a 0x2c11c80750056 0x212403a8509005e 0x7e11281ca8017))) (q (q (w 0x1a247538ca70e89 0x3472017c49b0896 0x1234017803b81ee 0x112c3448c9514aa) (w 0x1f34351800b0936 0x1232017c68d0e36 0x112c34481430076 0x10dc484403b8016)) (q (w 0x295429c8851142a 0x2134005849b0076 0x12c43e6802f108e 0x134c040402f8016) (w 0x102c50a8b1713ae 0x34bc4288813077a 0x5ac34486a30d62 0xadc74a403b909a))))) (q (q (q (q (w 0x206404c8c0f0582 0x9544438883110a 0x36b201dc02f0076 0x37f41698aa90b5e) (w 0x177c219863d0122 0xc3415a822d1262 0x1324269830b08d2 0x1a3450a857709ce)) (q (w 0x2c35186b108b2 0x20843e180738816 0x2dea03ac6891046 0x1dd4394876b163e) (w 0x1bf43008ebd09e2 0x22617482eb05de 0x1ca41168e830ef1 0x2ccc7ff8e7108d2))) (q (q (w 0x5d402a805b0112 0x112c344840b00e6 0x1ce0b386a30016 0xcd41b98a010d81) (w 0x24603087808113 0xec03a807310a1 0x5ac017868d0e36 0x1cac2ba403b908e)) (q (w 0xbc01d85390f86 0xc445c2403b909a 0xbc40940759802 0x13c40698728805f) (w 0xba437c86010686 0x285429c82550102 0x1d454d408182ce 0x139c2378855188e)))) (q (q (q (w 0xce447740758992 0xeec2788a9b0f1a 0x1be4300863d1d7a 0x14e426486d905d2) (w 0xaec1ce850a8133 0x1ef43ba87890a9a 0x3a8c394822d0f66 0x2ccc7ff8e7108d2)) (q (w 0x132400584590db2 0x16c02a8167142a 0xf6c3c688ee816f 0x311c5098a9b09e2) (w 0x26437b88b70d26 0x20403980b705d2 0x14e40ba805500b6 0x2c5c2058a150992))) (q (q (w 0x1a2423784590db2 0x5ac01d800b0896 0x346a017c02f02ce 0xbc428403b9b5e) (w 0x3c02017c84d108e 0x1e41c9405b892e 0x24ec2f38919001e 0x112c5f1846509b2)) (q (w 0x202c1d5831f092e 0xbc377805b0e36 0x29d2017c00b0d1a 0xbac495405b8d12) (w 0x117c42381ff188e 0xb144fe84710616 0x242442c8aa280e7 0x3c1e9885500e6)))))) (q (q (q (q (q (w 0xfc4586810906c6 0x126c753848d194e 0x1ce005844b0d12 0x209c03cc7c306e9) (w 0x2c017805b00e6 0x2f7427f87dc80e7 0x1cc07d40818596 0x7642784073909a)) (q (w 0x35d47ff830f137a 0x38c60780d30e52 0x22dc44589d704aa 0x38c0a7409982ce) (w 0x26405bcebf08e2 0x2c02d884d02ce 0x2a04cc073005e 0x356017885500b6))) (q (q (w 0x36673f80470925 0x1dc206dc73d038d 0x36c26380711536 0xb5443082450756) (w 0x173c36c873d0b26 0x25406c800b108e 0x1a2423783ab0a2a 0x1cf400588610896)) (q (w 0x11c01e80da80e3 0xf9201ec35b0926 0x46c0ba8b910112 0x2c225868908b2) (w 0x2e40a48272808f 0x108c0e78563016a 0x1fec0d68c8d0432 0x11c027806101b6)))) (q (q (q (w 0xb541228071007a 0x311c2e789d70e7a 0x112c34488471056 0x59c040800b0222) (w 0x1cc01780d5109e 0x19ba01ec84d0132 0x23cc1748b5d0d26 0x12542258047858a)) (q (w 0x1c7c1f78b2501ee 0x367442a800b0d12 0x1a24005871f07de 0x2c24a844b0cb6) (w 0x208c15a80aa80c3 0xcc400787bf0b82 0x119c27389fb0e7a 0x1c6225849506ee))) (q (q (w 0x3c1bc87bf1031 0x27ec188833100e2 0x2c225849506ee 0x18442a816b109e) (w 0x1c7c1f783351b3a 0x1a2401784950cb6 0x11a030c00b0896 0x367442a8b2501ee)) (q (w 0x196c344871f07de 0x2c01784950896 0x23640cf8412808f 0x28b2038c8b7107e) (w 0x1cf439682730d2e 0x1c408680bd04be 0xde41be840500aa 0x2d0407b811108b2))))) (q (q (q (q (w 0x119c27389fb0622 0x211c0b5844b092a 0xfbc6ce804710a2 0x196c1bb871f066a) (w 0x1a240178b25092a 0x3544030800b0896 0x584040402f8016 0x59c07181b0808f)) (q (w 0x278a030cd371d7e 0x2a0463180cb12a2 0xa42038c5970d46 0x23cc07b88f70936) (w 0xba4005844b0d1a 0x23d4038871b122e 0x112c344868d0b2e 0x2e12038c00b005e))) (q (q (w 0x126c1a2407392d2 0xeac625800e8103 0xddc557832b10e2 0x112c2378071092a) (w 0x2852038c00b005e 0x2c36c8b1700ea 0x1f0c426884710a2 0x3b3454d40758222)) (q (w 0x2560d38e328113 0x1aa4631825f001e 0x165c47a859f12d2 0xbc03888710e7a) (w 0xbe005844b0d12 0x2c01780210079 0x34dc0238026807b 0x1c6010800a804f)))) (q (q (q (w 0x2c017805b10a9 0x424438800e80b7 0x1a2424d8ac3091a 0x9a04cc00b0896) (w 0x2dc69b89fd03b2 0x169422c80990f86 0x213401e805b0016 0x17640d28120804f)) (q (w 0x9c02dcd230b2e 0xbc2258689007a 0x91436740278016 0x196c31086f30d56) (w 0x1a2424a870d0896 0xbc01383950e12 0x1a244be40278016 0x2d2a017c00b0896))) (q (q (w 0xbc149403d93ae 0x204a013c0270d1a 0x2a017c00b0936 0x2c2258855131a) (w 0x9c2ad85590756 0x1f0c4d0402f805e 0x155429c8111109a 0x2fe442a4099804e)) (q (w 0x156c2ac83ab0132 0xbe0058027005e 0x20ac2dc832d12bd 0x11c132829f0ff6) (w 0x15642ad85390d1a 0x2134005849b004e 0x1e401780270aaa 0x1e60138555005e))))))))) (q (q (q (q (q (q (q (q (w 0x266225849b1929 0x204c42885d500e9 0xbc35883690aaa 0x156c2ac83ab0132) (w 0xeac29a800b004e 0x1e4013855b0ab2 0x264409402f8016 0x15cc273807280eb)) (q (w 0xeac03a800a80e7 0x1d6013855b0ab2 0x2c03a816700e5 0x9c2ac855b0a72) (w 0x9e0138555109a 0x11bc79d407390ae 0x57c029407580e6 0x2fc3914079971e))) (q (q (w 0x3fec03a88488133 0x2ae178844c80eb 0x2d630582290e61 0x1bfc3518fcf14a9) (w 0xa2c40c40b7808a 0x2f614588128173 0x32e07380bf90a6 0x3562a1860d0dc9)) (q (w 0x26206cc2011521 0x32c42440038006 0x266273885317a6 0x32e41085cb1031) (w 0x23f40228559205d 0x17f42bf40eb96ca 0x1b6c37f8a550a56 0x1a1400688fd008a)))) (q (q (q (w 0x2f4c42440eb81d6 0x13dc07cc85309ce 0x139c05b88568213 0x210205bcfd110aa) (w 0x2dc20a80eb1fa2 0x139c07c845909f2 0x16cc42981090132 0x2de2538df48133)) (q (w 0x3ae34281c11099 0x3e63888d8903ed 0x161c7708425102d 0x42638382610aaa) (w 0x2132086c4a30d21 0x127c0e040998132 0x42208bc6850132 0x42642b849f001a))) (q (q (w 0x16440ab818b10ad 0x3e41d5842b100a 0x3e624f83650e22 0x344278e8b10a1) (w 0x26407c810901f2 0x214c273811710aa 0x23c42cd83aa8133 0x43207cc70f070a)) (q (w 0x13dc44a41098d0a 0x252440d410d917a 0x47e613889a822f 0x4862a785530d4d) (w 0x3e2093c28b10a5 0x3e624a851b0242 0x95406b80e90e8d 0x30b4229806e8243))))) (q (q (q (q (w 0x204c24c8ffa80df 0x2644f5412990a6 0x4ae409816710a2 0x4e622b86ff04c5) (w 0x3ac095c12b108d 0x2f4a075c8530252 0x1c5c4c980df12da 0x204c42a86850d22)) (q (w 0x52464e884c8293 0x264094812b01d6 0x3a2c092414990a6 0x49642a800d1b36) (w 0x4944108e8b1051 0x214c0758855001a 0x3ae0a48e430292 0x207a092cc9d192d))) (q (q (w 0x3ac34281251936 0x4ac09488530292 0x215a092c12701d7 0x4a60a981279fa2) (w 0x3fd2095c853024a 0x9b403741498586 0x3aa43fd829f1056 0x66c12a840b14a6)) (q (w 0x129c342884f109a 0x47403f406f801a 0x288442a407f83ce 0x1c1c0a182e900fe) (w 0x129c006806f0aaa 0x3ac04c812b10a2 0x1be423812510a6 0x1bc4098d511ff5)))) (q (q (q (w 0x3ae094828a80ff 0x4761628a9f0ff5 0x47443d80f71ff1 0x1bfc42787ef10aa) (w 0x1a14251869101d6 0x15b4426800d0516 0x214c037807f01d6 0x21544c9885680df)) (q (w 0x22da03fc4991bea 0x22e44c98c251c8e 0x3cac44d40eb801a 0xa8c123411d81ce) (w 0xbc47ac8b2101aa 0xb140b38899118a 0x3ac08e82b51b4a 0x1fc748807f02ce))) (q (q (w 0x204c53f807f1d36 0x1fe03788530132 0x1fc7fd849917f5 0x1fe409885300de) (w 0x1bc03f80211ff5 0xdec45b407f9026 0x2dc42b8fd10133 0x129c5fd828b001a)) (q (w 0x1be429806f00fe 0xdfc1d180550dd1 0xcec0b38c59197e 0x316429f8de880ff) (w 0x100c6f440eb82ce 0x150460185751452 0x2d5208ec167079e 0x2b3435c412582ce)))))) (q (q (q (q (q (w 0x2b4a094c6951306 0x174c727412b8c4a 0x54c3b788508287 0x1bc425884d10ae) (w 0x2844428414b90a6 0x11cc022414d82a6 0x214c2058f310816 0x1160ad88510296)) (q (w 0x1a8c37f86811449 0x20aa0a7c5cb0676 0xa2a022c847008a 0x5567048601129a) (w 0x52c0aa85390365 0x20ac4288853008a 0x212a022c84d108e 0x23a442a414b80de))) (q (q (w 0x211c4158851008a 0x12c42764045909a 0x214c006806f0d06 0x56e0a4885682ab) (w 0x214c0068155116d 0xda4481838282ab 0x56c06f8853044e 0x2cb20adc14b008a)) (q (w 0x19e47f3415d859e 0x11b41d283a7079a 0x1ac4192882d12de 0x594145881a82cb) (w 0x3b442983691206 0x12c47f5416581be 0x37c0b2815d1046 0x20ac0b0815b008a)))) (q (q (q (w 0x324c4244045909a 0x212c4298855044e 0x3a2c0a9415b80de 0xa2c64e882882bb) (w 0x21220aec4ab02ba 0x43a0aec15d01da 0x9544bc80d701d2 0x214c0ad815d0586)) (q (w 0x1bc06f884b008a 0x63a022c82b10a2 0x28e206bc4af043a 0x2132074c40b02ce) (w 0x215a0adc1530ede 0x54c0ad8101029e 0x211c429806f1096 0x4040a8414f90aa))) (q (q (w 0x2134257890f10ae 0x546429806f1096 0xe6c5d086791309 0x21520adc4af064a) (w 0x214c0a9814f02a2 0xad4596414f817e 0x59c07488b90db6 0x35c4424151801a)) (q (w 0x546294800d02a2 0x211a0aec33b1411 0x14a40a8815d01ae 0x214c037884b008a) (w 0x31bc0c740d7829e 0x213406b885482a3 0x14a40a8884681af 0x53c42980451206))))) (q (q (q (q (w 0x35c037884b044e 0x40c02e900282bb 0x3fe411d81050286 0x4ec2d9815d020b) (w 0x53c4258227008a 0x35e42a806f01ae 0x214406b806f010d 0x21c6498854810f)) (q (w 0x212c113884910a6 0xd4449d408780de 0x2140ad83971e5a 0x12bc00683251992) (w 0x1fc07f80ea810b 0x21c2e5840b18b6 0x52c2d9884702ce 0x1bc0428167064e))) (q (q (w 0x21c358804510a6 0x17943ba407f909a 0x38c069872301d6 0x9544eb8c0f1e66) (w 0x214206bc167058a 0x27fc043407f80fe 0x1fe428884d00fe 0x214a075c33b1251)) (q (w 0x3aa0a1c07f1c22 0x2e420582c508aa 0x54c42385cb08b2 0x1bc425884d10a6) (w 0x19a075c08700fe 0xdfc3c780170e6e 0x3c0168a4b11de 0x333420584590ffa)))) (q (q (q (w 0x172c27384fb15f6 0xb140a9895b0676 0x21c42588530172 0x3ac037807f109a) (w 0x11442980850286 0x5e03780870d62 0x212c0a9813b0209 0x1fc037801710a6)) (q (w 0xb6423804508b2 0x1ac40a885271059 0x214c00b802d095e 0x5e4288087008a) (w 0x3a2c016cc9d10ad 0x214c00b84ab02a6 0x3fec00bc851010e 0x226a022c853017a))) (q (q (w 0x25c08740678c92 0xb147fc80ef0206 0x1bc42585b31092 0x5e0438017008a) (w 0x3164022cc470745 0x52a03fc101197e 0x3e2c473408599ce 0x14a48168f88810f)) (q (w 0x40406f833b1056 0x215c42a80170296 0x243a04bc0850b66 0x2e644c889b097e) (w 0xda405c8f99012d 0x214c042811100de 0x2e64758016812f 0x3ae340838f108d))))))) (q (q (q (q (q (q (w 0x25c42488530172 0x35c5054097810a 0x35e45c88b10676 0x59c4eb86e900fd) (w 0x2e403fc84d0296 0x2124429807f01d6 0x29c203fc085012e 0x1a047048d390c42)) (q (w 0x339c42b409797f2 0x5c0a584ab17f6 0x39c03f884910a6 0x226c06b88ea80ff) (w 0x34073808514be 0x1fc38887050c66 0x1fe0a5801710a6 0x38c1e78c4d0089))) (q (q (w 0x1160b38c59024a 0x39b2042c2070b69 0x1bc425854105e2 0x2e6429815310ae) (w 0x2fea06bc07f1025 0x2e400b80d70966 0x13a205cc84910a6 0x214c00b807f0516)) (q (w 0x2212075c8490172 0x212c429800d02aa 0x23aa077c06f00fe 0x1bc42580b91352) (w 0x2e4077801701d6 0x3404c88b881df 0x3f44475409990a6 0x3bc35880170132)))) (q (q (q (w 0x5c5fd80eb0172 0x1fc05c890310a6 0x1fc05e40b99092 0x1c442ae407f90a6) (w 0x2134429801710aa 0x1ac40938098817b 0x2fec05c807f017a 0x2e442684ab002e)) (q (w 0x2ba03fc84910a6 0x266426807f00de 0x214c06b837b0515 0x1bc425807f044e) (w 0x26425c8bfb10ae 0x5e00b885301ae 0x3fb2037c4fd1d89 0x150c36f407f83b6))) (q (q (w 0xed478440998c12 0x29e435685430f32 0x102c58b80e9142a 0x5c04e885102ce) (w 0xeec356409d90ae 0x180c58b8a150836 0x215c4288167002e 0x276409884d013a)) (q (w 0x5c015802700d5 0x212a057c09d10aa 0x2740798017004e 0x22da05cc851015e) (w 0x2b1415e40bd9b3e 0x5c105803081af 0xc4405780d70816 0x9c261802b1636))))) (q (q (q (q (w 0xda4032868d013a 0x214400b80b90bb6 0x4044eb80c88063 0x11146dd409d84aa) (w 0x28cc23e83fd080a 0x2834101803906fe 0x40472080d30232 0x213201cc0170baa)) (q (w 0xff44f740318062 0xc440940af866e 0x2e62758ba28063 0x112c24a8d911055) (w 0x3fec42580df0193 0xcfc18e40d78062 0x2152075c72901d3 0x21a442b40ef8b02))) (q (q (w 0x1462082c0d7002e 0x238c1be410f822a 0x11fc092c9b30f42 0x49e00b85d500da) (w 0x24a01cc0390139 0x49434c84050bc2 0x1942ea806d024e 0xc72049c017015e)) (q (w 0x3014015409d8e9a 0xae00b80d7020a 0x2be1628b3b0ff1 0xc42b286d90071) (w 0x1e9201cc0d7020a 0x6fc23c8669189a 0x99c0498697088a 0x38c00b877f04d2)))) (q (q (q (w 0x1b6401c823b01a6 0xe601580d7020a 0x29643028d2d1bbd 0x2b845508bc7037e) (w 0xcec2ea806d11b6 0x45404e4093802e 0x1ba4071810e813b 0xb1406f809301fe)) (q (w 0x5c19d85d500da 0xac06b80310aca 0xae40988510072 0xc600b8075111d) (w 0x212c01cc073002d 0x35e039884a8127 0x41645c8027113d 0x2ccc27e81fd04ad))) (q (q (w 0x95417889dd1316 0xa9a087cce50226 0x3aaa08ac70f1b4e 0x1a8c3808c771d02) (w 0x2292092c857004e 0xda409288c5005e 0x9c452402f802e 0xbc0824125918a)) (q (w 0x3bc015810f002e 0xcd456d402f802e 0xc440dc8a8d0322 0x17ac78e8c4102ee) (w 0x212c00b80650bb6 0x2154017802b109e 0x2132017c01701de 0x43e01780ef83ba)))))) (q (q (q (q (q (w 0xb144c184e718ad 0xbc42580e71092 0x38b4094410f821e 0x9408986671eae) (w 0x37c1d88ed108e2 0xb144c183bb1296 0x3bc2b28695183a 0x43e017810f01ce)) (q (w 0x9c45841278126 0x1844264143913a 0x43c42b4061805e 0x1e4c1748e528297) (w 0x1c2430d86871c82 0xac030884f0296 0x7c7424061824e 0x147440a8eaa803f))) (q (q (w 0x55c42b800b1056 0x213c022884d003e 0x1842ed806501be 0xbc087812708de) (w 0x5c015863306d2 0x1ca475180e8803f 0x401a017c7750f1a 0xbc467184fd1f96)) (q (w 0x34c0718255193e 0x2443c680ea808b 0xc2c18782f31da2 0xbc3bc40618b9e) (w 0x13045d8402f8b9e 0xadc00b85cf005e 0x5c2e78044805f 0x182022c093003e)))) (q (q (q (w 0x2b82017c017005e 0x7641358667013a 0x36ac01782c1061e 0xcec2e7806d01c6) (w 0x151c468402f802e 0x46446d837d06fe 0x47401781630226 0xcec2e786331452)) (q (w 0x2143e9402f802e 0x2a84331844507c2 0xcec2e788db15c2 0x38c04e80171b56) (w 0xcec319802f00c3 0x11400b85cf00da 0x30a017c01f0056 0x15041d1841702c6))) (q (q (w 0xebc05d86331452 0x173c4f783d50d42 0x1b403080170676 0x173c01780450676) (w 0xac3198017003e 0x2f3c4cd879e803f 0x204a015d037166e 0x584015401f803e)) (q (w 0xb042068cd68057 0xe0018ddc805f 0x26f427e80ab0339 0xb141788ce5007e) (w 0x36c41f088c6807f 0x2aa432e865f09e6 0x40c6a2802502fa 0xcec12a8ee5137a))))) (q (q (q (q (w 0x11616680170b9e 0x100c27d8f8d06f1 0x1145e3802480c3 0xe1a012c33b04aa) (w 0x2cc63c404589ae 0x26f2042c7091d56 0x1bc4ee409185da 0x9c45f406f85e2)) (q (w 0x1c3444a40939142 0x229c415409d910e 0x211a055cffb01be 0x2a02055c0ab003e) (w 0x2ac42540bb9922 0x21fa055c0170872 0x1b72061c881044e 0x19742d840e98016))) (q (q (w 0xbc479b84810dca 0x40e386884881d7 0x276a055c0ab10a9 0x232c590817b08c2) (w 0x774055410f95fe 0x2204013888c8233 0x21040138834823b 0x5c08c80d6824f)) (q (w 0x52e005889a8233 0xbac06980f300a1 0x11c475f82c501c6 0x146055811902ce) (w 0x2142069c4fb1359 0x40c42540e38ffe 0x14400f8847109a 0x3fc1a440f381ce)))) (q (q (q (w 0x15142228f5708ee 0x39c28340ff8742 0x17843cc87b701fe 0x260c7438dc701be) (w 0x331441540e7858a 0x211c00b80430296 0x39e073884d01be 0x3fe00b85c90c9d)) (q (w 0x3314057808b1b05 0x52c42680df108e 0x5c073876901fe 0x260c2738c548117) (w 0x5c0218849058a 0x3c2057c0ef108e 0x215c4288e4105d2 0x22aa073c847109e))) (q (q (w 0x1c644188b100e2 0x22c00b80af01ce 0x2be00f80ab00a2 0x232c08984711da1) (w 0x4a41d885451eae 0x3a1c1dd83e301be 0x5c02182c51306 0x38c0a540df909a)) (q (w 0x37c03880170086 0x5c00f808b015e 0x7e07980ab00a2 0x5a028c00b10ad) (w 0xa3400f40719ac2 0x10fc1ef401f9026 0x2192045c22700da 0x114c2c540ab844e)))))))) (q (q (q (q (q (w 0x127434587730c5a 0x37e4898c76815f 0x2b0c0078ca50261 0x21c42f7844b03aa) (w 0x165c3f884d70942 0x10ac68740e78d16 0x3c8c30083ab0dca 0x20fc2df8d7902de)) (q (w 0x3394076819101ee 0x49444c82f113ba 0x165c26b80e7022a 0x7c250868b002e) (w 0x16fc30087a881cf 0x277427e81910096 0x24c025c2f1005e 0x5c013859701ce))) (q (q (w 0x44409040e78d16 0x3b617884fd003e 0x37e20f855701bd 0x7c06386cb01cd) (w 0x9c42788571096 0x4ca063c0171096 0x30fc2ff81d7000a 0x32944de81770032)) (q (w 0x7c25686b1058a 0x9c025400584aa 0x18cc2cb868b002e 0xe4427884b018e) (w 0x219a01cc84d1096 0x12e00b8039003a 0x31e38480df0fd5 0x2134025800510ae)))) (q (q (q (w 0xe400b801d10aa 0xe442680431092 0x302002c84f002e 0x215401cc01f0222) (w 0x742d2800508b2 0xe4002404b802e 0x5c02580d68183 0x4440ce826a8097)) (q (w 0x112c79a40df803e 0x14e46e780e78936 0xadc03782070dca 0xbc4c884fd01be) (w 0x7c47980f70292 0x95422c85a5000a 0x12e02582f10db2 0x6400f81110e7d))) (q (q (w 0x1b82037c25504d6 0x212c00b800b152e 0x3be02585a5000a 0xbc476c8f3b0061) (w 0x44407788550dba 0x1694002800b003e 0x12c03a80170096 0x116401c4031802e)) (q (w 0xc3c0ec80908073 0xe8c3b08e6b137a 0x303c2b584031c72 0x12e29d853f04aa) (w 0xde452983b51555 0x7c088804b05b2 0x100c6b3404b8676 0x111416c83d50816))))) (q (q (q (q (w 0x12c4638e8f04ca 0x2b2405e888b181e 0xc400f81110072 0x5c00e825508b2) (w 0x3746cb817e8073 0x947728d170ca6 0x116400f81110b9e 0x641628255181e)) (q (w 0x1442380171a6e 0xe400b801d10aa 0x30445b40059096 0x12c400240198062) (w 0x9654b8005803e 0x151c2a281411bbd 0x260c465830b0776 0x116417882c51d0e))) (q (q (w 0x7442a8005004a 0x1d440524005802e 0x1b4c7508da31e7e 0x1a472e806f16fe) (w 0x1a543718d5d0032 0x1442540198a82 0x140038856800b 0x62003c0170062)) (q (w 0x259454786cb0116 0x1a5435880170a82 0x35844264019800e 0x6600b80050032) (w 0xbc42a084631cc5 0x940388a46804b 0x6442a80bd002e 0x1c00280170062)))) (q (q (q (w 0x5c03980059096 0x66258888c800f 0x1c00f8111007d 0xa012c00508de) (w 0x8146ba87750e92 0xadc42a8cb91072 0xbc67284fd01be 0x116412a82f101da)) (q (w 0x1c018801f0222 0xe012800508de 0xc00b80750009 0xc0d080168007) (w 0x1604183c48007 0x2fd426d83f31701 0x1a2c25280090216 0xd4c3be400786a6))) (w 0x1c0028915001e 0x5894a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,53),(2,9371986444118107168921),(5,17114497145),(6,2040039),(9,17593863946245),(12,1144031413609152584),(14,139102516093015),(16,16174981321),(19,17114521721),(20,738659064540209212),(21,1824027674583572509),(22,136904298922110),(25,9076816018191838306356),(26,38387453439304047609970692),(27,172883549241177710584463487584340795531288),(29,14905437642547507109917),(30,1823997983407185945),(32,7969952820925855989812),(33,123703179010133),(34,9335137995815453909205),(35,8389402653),(36,9408970011955728621740),(38,633901773564531379452405776424),(40,14228111481),(41,314473646348316744244521140240),(43,905309846496124980),(45,77078097884011392869498920),(47,22541666271249),(48,37782769222615993248432188),(49,544992184659943441),(51,9187491975185237524564),(53,139102583955577),(54,66527433515093),(57,14429438073),(59,563012082338471968),(60,21104030036377219028752585192215216160),(61,4612190474917672001577),(62,90167268843572),(63,508967238012215341),(64,8523395679382884524164),(66,77077913371531361235042345),(67,1153060609002799268),(68,487786460479108347909240356937),(70,3837156977054748712983),(71,74357129229057803178983462),(73,1080933187922559062),(74,9076838540038265430056),(75,77380661434361470149968085),(76,572024230469443663),(77,74356907868122318575288452),(78,8855450583501760004168),(79,38388006841613064018853913),(80,468400752277372933),(81,1148557009375387700),(83,31434764818368287692029977),(84,76775866424604137023193254),(85,684615321202122776),(86,29319771922438526706327569),(87,9372026980363715403977),(88,1148550410560045108),(89,1148550411634335785),(90,4685981954811332255785),(91,1139547611097391257),(92,4612194978517702336585),(93,626472016970742495104131022998),(95,8053391384),(97,963886881912619080),(99,140203907670241),(100,123709488275484),(101,8486403077402335715352),(102,123705863938064),(103,37783101241483073398423556),(104,41875225651923098187364681901077700693),(105,1837537373954220110),(106,572013784035090494),(107,8456708182),(108,33854018585804027250221100),(109,792724803009544232),(113,14295105608),(115,8523395679382884524182),(116,1139528367697019001),(117,314470019275912677503720079404),(122,3099287206958198734852),(124,1139543211977138389),(125,3489988632),(130,1035897191648772182),(132,140754200223945),(134,9298239993615932465245),(135,314474553079782135336167489580),(139,9298113859840010592280),(142,900789202827526216),(143,9372081013107238641757),(145,283755366779756548),(146,1134976383652405334),(147,702630819223224348),(149,14647106641780778803204),(150,14647174209518815985668),(151,68726725247027),(154,1085494518890553545),(155,8486403079601895841820),(156,631425893781149060877191389384),(158,68723637968928),(159,4161142813),(161,1008875593884500054),(162,16979255381),(163,76473450493252542641373236),(166,9187559482443424260169),(169,2039910),(175,572025878662987793),(181,1080990367828877417),(182,8117490733720444018833),(184,129754989887540),(189,38388006967750691788636218),(192,309519165997400627436425879556),(193,4169401059305941368861),(194,139103388934184),(195,72846562344937013605204020),(196,1135039063399112893),(198,11074052148),(203,8486403077402872586264),(210,127005338427432),(212,274744867983400983),(213,95668719894569),(218,69826371182633),(226,16711360564),(227,792724804889280552),(230,220455974060076),(240,508963388110790697),(244,77078356160951922378768573),(245,62129319518244),(247,7583686688),(262,1139542655241158743),(265,1842018978986401800),(275,8322211925),(281,4612194969170645196841),(286,4169432557562143907857),(294,1153054009718055057),(302,12550823988),(303,12013690932),(311,12013838388),(312,12684927028),(313,103366039732276),(314,222104637480998),(316,1144000077460652117),(322,436895898267099168),(327,34087008149526),(329,16644243497),(332,4094124054),(334,3579087231799477739545),(335,88520953921552),(337,1842018981737922585),(338,16980295801),(340,508960090381541455),(343,118211795779737),(361,37478951172067865758367772),(362,102815344336948),(363,139100906020916),(366,139100167708724),(367,139100905775156),(370,4464440855001540378631),(381,2576175538527343797788370534998086),(382,68010121106633659432599604),(394,38085000704551694606344217),(396,131954818097257),(418,8523395679932774555780),(421,54168150451399864465723891528436350982),(427,508967238012223533),(430,2576175541247722066835967123488790),(432,8523726870),(437,4686017986907825840153),(439,37782363340203725060161580),(455,1153058410315030729),(463,309518863101984545312187187204),(465,224306412503116),(476,4612194978517903646793),(487,436896997912944672),(494,1035937871296798745),(500,4612122915425703239705),(502,631424986976031819071848169606),(507,1139537157682937943),(528,68010194893611054184792209),(541,391853302507372569),(542,8855473066865884733464),(548,14757823148216879308818),(551,3837359663229853835334),(564,4161118240),(570,38388006891179600975142974),(573,47834259382294),(577,553996086185402441),(581,999917878962077846),(600,14295834777),(603,1013432526134952140),(605,139100905914420),(613,4169369527510876028957),(615,6936714396142030561305),(616,1139542110049198132),(619,132506655056079),(623,1153058410315129033),(624,69827377815599),(626,1139543211976663092),(632,27112497196),(646,77380661308244186030014624),(657,1153060607123234868),(662,140204444491991),(663,1008927826794635420),(676,3542202753600629358668),(688,572019281593229374),(701,508963937866719277),(702,1148557009375273012),(716,1017930623573082164),(723,124256760733748),(726,64080447601123426092523545),(736,103365100068916),(748,132506654711860),(750,69826572509225),(759,132506654711848),(765,116556286443604),(776,2109551355556704868643623422541828),(782,38388006891177951707627582),(789,544997682218082321),(794,633893310382394418246206496801),(806,4686036006805437251688),(821,16710533160),(850,10469679129),(855,124809067012297),(857,468430990793318422),(863,8117414155484079988869),(865,224858516987950),(870,172883549241177710584463456059143403937816),(878,1144053407936053374),(888,314466089750377500405987090461),(890,9076816018191838232699),(912,216055242866692),(913,218254266122244),(915,213858904293420),(920,4169459609948582707241),(921,76473745654658074508828724),(925,123709756711113),(926,11073388584),(933,3350807),(939,14295441480),(943,544997683157966889),(949,3252519),(950,38387859353260756857847833),(955,216060075294796),(962,468430992672219143),(968,139103322218702),(970,33854018585813373099032620),(974,4685936918815998025753),(975,222657145061452),(976,217709342736460),(977,314473646348514927917832454188),(978,27381252195),(980,8523726907),(981,4058752127208035762239),(983,14942322109752514502662),(988,123709756711065),(992,10470228001),(994,69825498161177),(997,123155772538913),(998,10268082216),(1000,15053106176229332672544),(1001,171520924371698959144977193805692927156242),(1009,8892344071655152361618),(1010,436899747228983321),(1016,9076883578784056729640),(1018,1148557009912316090),(1019,103366038814757),(1023,16174981192),(1024,1139543212849635529),(1030,563003285440167961),(1049,1139528367697264668),(1057,124257967702056),(1058,1892472),(1069,463922444504735785),(1073,47833453936662),(1079,118211795427461),(1080,127007888285736),(1081,4685981958661636341798),(1083,8486511197329034125408),(1084,76775645023134608787054745),(1085,7933005261542140330129),(1086,534855082268683806469490794558),(1096,33551454891329966674599942),(1099,534855081420106551980709978150),(1111,9445746393866841956512),(1125,69827377741886),(1129,69827377807420),(1135,572024230469492798),(1142,8254898198),(1151,1148557009375469783),(1152,1067469668241768532),(1157,140204713058492),(1159,140204713124056),(1160,977365238222078024),(1165,5192928282312287594472423474921662),(1170,9187591007089449050137),(1173,3320765255823988736044),(1175,120960709206169),(1180,1139529467276443805),(1198,140203907670151),(1199,118207768879236),(1200,84122774044758),(1204,119861063303365),(1209,62126568054816),(1210,69826572001312),(1211,40878446666603678975598469288791932976),(1213,972891882211803145),(1217,69827377725500),(1218,1135039062661013700),(1221,8523218976),(1224,8523235366),(1230,4686036006255144190012),(1235,8523595814),(1241,3320792278522472734724),(1244,279247368300470294),(1248,123315045791160495952724012),(1251,139103389196452),(1261,69827377856604),(1272,563003285104205849),(1281,508946892819054600),(1283,508963937396793361),(1289,68727664943149),(1290,508960090515644448),(1292,4612240023311276949550),(1293,69827377897532),(1294,118761551708253),(1304,436871705521209361),(1321,53332488560657),(1332,3837251556495415623705),(1337,53332421566486),(1343,136905372737751),(1344,139103053717710),(1345,117112149426308),(1348,463918595274252313),(1352,33854018585804027250196524),(1354,8523849822),(1355,69827377766487),(1356,9076811516241478590614),(1357,4649007398023202455628),(1371,222108932603936),(1375,77380661380305078804144288),(1377,8523368657784918974599),(1381,1035937873579024425),(1384,572025879736934494),(1385,279247368904425476),(1386,68010268680581851062206621),(1390,119860794826897),(1391,9372026932528314458153),(1393,4058752127208035786790),(1400,1139540462862303355),(1407,69827377872958),(1409,77380661402831873436532908),(1410,1135033560404377661),(1411,1135017067729715261),(1412,1080973869852729385),(1417,2576175538829759720132764454305838),(1419,508960090381426713),(1421,4169432588350818648072),(1424,69825498669118),(1425,1837530776884428881),(1428,130300651741276),(1431,4575283472122610548780),(1433,4160954387),(1434,53332421550148),(1435,572010485097168925),(1436,572010485097603104),(1439,47833453936665),(1440,123709488275613),(1444,9408812373322977894601),(1446,8523227183),(1448,222656809082886),(1450,328785314934104086),(1451,67103352950395508716527657),(1457,68010268680586249578455185),(1461,468430990793490473),(1465,8389361723),(1471,8523595835),(1474,120960709206212),(1475,12684083232),(1478,572024229395554336),(1479,69827377455136),(1481,22542136057863),(1486,572024229395554366),(1491,1837521980522930254),(1495,222105241526313),(1505,1153060609002537147),(1507,67625804152854),(1510,68727664812061),(1511,1824027674583752780),(1512,1783495277937418316),(1513,136903963369685),(1516,563003286044188704),(1523,7969961828125110313095),(1526,224855832338438),(1527,468430989316923428),(1533,140204444623064),(1538,117106310848599),(1546,4686036006805034360880),(1557,9371513496330056687701),(1560,132506654974148),(1563,14362312789),(1567,15839584420),(1568,15839584452),(1571,563003284903239712),(1573,8523382169133892935827),(1580,563003285842878496),(1582,68725651120160),(1583,9187564039927510933664),(1585,1126035162276708530),(1601,9335178530960543547549),(1605,129756667912356),(1608,9076770979996205965462),(1609,139104932864213),(1617,69827176570983),(1618,123709555384525),(1623,139104396001444),(1625,40133852315665),(1628,1139528917520195737),(1631,436896997912944662),(1633,34088887230489),(1637,572025879736934462),(1642,972865490710093833),(1643,8523317296),(1649,8523235350),(1660,77380144799408472895103136),(1664,10201260055),(1668,127002116546585),(1669,140204713058524),(1672,12483657775),(1677,222105442828317),(1681,140203907670182),(1690,1080990362527146057),(1699,47834259144711),(1702,1139534415213011097),(1704,14430150857),(1707,4686036001855420047430),(1723,508960089911697440),(1726,572024230469156911),(1727,9371959417022582866041),(1728,120411020501149),(1730,123709421158521),(1735,139103322169557),(1740,1139547611097391305),(1746,9335174030109628235964),(1747,9335137995815655211208),(1749,463918595274121235),(1750,4094124070),(1751,57181517258799),(1753,544757996422807953489852440646),(1765,4095636594410694066220),(1769,391841756762791940),(1772,307043285955930541509908742220),(1773,68727664771117),(1782,123709689569425),(1785,563003285440143392),(1786,1139547611097399511),(1787,9482747966750479745108),(1792,1144037465621504206),(1793,7896165820435117293640),(1795,569519521424225367047592394886),(1799,136905774579814),(1801,222105375678496),(1802,3837359664329499680836),(1807,1139543211977023664),(1811,8191327264454791602311),(1813,4686022496006420889679),(1819,1918587497651042828292),(1821,13503521126143398363185),(1822,572019282331631663),(1823,85772108308513),(1826,1108016365720846471),(1828,463918595072925721),(1830,37783101318059662709833774),(1835,3837138962656239230993),(1839,69825498636313),(1844,572014334193623081),(1848,53330475089945),(1849,572014334193483817),(1851,68726725238869),(1853,56629009915926),(1854,3837251556495415607321),(1859,69827377856572),(1860,1148554810352132297),(1861,69827377897575),(1868,2140029502324100751364),(1871,4161232934),(1872,572024229798355023),(1877,9408924972110023606472),(1878,62126568210473),(1880,68726725271643),(1884,68727060545581),(1889,47830433603591),(1897,4685981958661636407358),(1899,572019281995743291),(1900,1040401339421220926),(1911,53330475032593),(1912,508960090381426717),(1916,2619671861042153185284),(1918,468412297619251205),(1922,40878142403238241520247975905333608473),(1925,572010484829167641),(1931,572010485164662857),(1934,139104396042404),(1935,8265145769249046364316),(1941,69825498415129),(1943,8389492795),(1945,8389091360),(1947,8523825262),(1969,76171182140351089174904989),(1972,508960090381033489),(1975,508966138500743209),(1976,57177826205701),(1979,123705863905296),(1980,140203907670214),(1986,1639378441399410732),(1991,1139543211977179300),(1993,123709890199580),(1997,69825498259473),(2002,544992182982221832),(2008,1139528367697231896),(2014,1085498917339480236),(2033,1080990367828746281),(2039,1139547059529613432),(2040,38085258954455229361668140),(2042,69825498415133),(2056,68727664525357),(2058,1139531116745236676),(2073,222104100536349),(2075,436891499951816733),(2076,69822142816288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596662 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x25a2003cc051095 0x14341d540179b02 0x7e3848abf19f2 0x1f32012c5db0ead) (w 0x14e45ab402f8006 0xbc40cd88968063 0x1bc201fc8390073 0x40e459b802b1a36)) (q (w 0x5843ab85770806 0x139c65c849b007e 0x21544978a8107a6 0xbc0138857007f) (w 0x21544978513008a 0x22c401c88a88097 0x353424d80450096 0x24bc01780270a26))) (q (q (w 0xd6404d404590aa 0x22fa025c68b1586 0xfc09380191de2 0x139c42a8cb908de) (w 0x22a200cc027125e 0x6445888ab0bba 0x12c0178d4d008a 0x21bc42a892f1502)) (q (w 0x66013849b0896 0x71201fc0b710a5 0x25d445d40458006 0x32e441e8161007e) (w 0x230c0178d4d115a 0x21bc4af8c910d12 0x126c225892f1502 0x6642a8019008a)))) (q (q (q (w 0x1d0c11780a10e41 0x9640628107006e 0x183c4c88283067e 0x6d4306819b1ce6) (w 0x1a01fc2f10bb6 0xb7c64140078032 0x11442940198006 0xca003c00700d3)) (q (w 0x1be0ea80338006 0x135c3f8884312d2 0xc34585970bb2 0x1db476b82d280e3) (w 0xc17887c51e56 0x36ac53987d280eb 0xcec59f82ef0f56 0x20e0808cbf0b9e))) (q (q (w 0x1a1c4388a8300b5 0x26e202dc00312ba 0xb1c4c58b4d0352 0x22e17881590616) (w 0xac7fa803b0619 0x6440882f10f96 0x207c0cb88210ce6 0x3e42f58071195e)) (q (w 0x206401388290e7a 0xc00e881d1aa2 0xd8407b887c8077 0x132a048c60305e2) (w 0x148c40887cb206e 0x207c38c85611642 0x20a417888230d1a 0xc00e881d004e))))) (q (q (q (q (w 0xec00e881d1b1e 0x7440e8d511032 0x318a01dc00710aa 0x26e12f85c10d8a) (w 0x9ca050cd51108d 0x1f2c18540a58006 0xad400c80f905e2 0x32bc339867b014a)) (q (w 0x35c001873d0bd6 0x1d441d4019803a 0x1c642348daf0a46 0x15940b3876d1ce2) (w 0x1d600182f10d1a 0xc38c8523106d 0x1a3404580750192 0xc04d4027804e))) (q (q (w 0x1d404a859880eb 0x34d43458597187e 0x1d6001844b0e7a 0x1d400e802701ad) (w 0x28442a80070032 0x131c2a440198076 0x64035401d880a 0x1c409401990aa)) (q (w 0x643468292804f 0xc3354019800e 0x64035c8530077 0x3544006813880eb) (w 0x6600c8852812b 0x196032819b1405 0x2d5407b80bb17a5 0x112c34281670142)))) (q (q (q (w 0x25d4455409b8932 0x26c6c788b10f96 0x126449c8df5012a 0x112c00380270032) (w 0x3e3a04ac07510aa 0x2a0204dc0030e7a 0x342c04b81e907e6 0x1bfc34085eb1216)) (q (w 0x28672f8882812f 0x2ee00182d71785 0x148c3e5843b0141 0xc64980210e16) (w 0x40451888088143 0xc94020901515ba 0x343ce8885095e 0x8f440340bd8006))) (q (q (w 0x10480a8add0336 0x22a42e684af064a 0x3405e88ab1106 0x213205ec0031926) (w 0x1d405080bd029a 0x2544258027000e 0x1e42a80191926 0x25c4468a891171)) (q (w 0x1d600680210076 0x2b7c40785cd1cad 0x40544878add117e 0xc25783250082) (w 0xec03a819b108e 0x383c37f838e80eb 0x3403a88851172 0xc544866a80eb)))))) (q (q (q (q (q (w 0x2154013800700ea 0x213c00c80951096 0x3ea003c019001a 0x12a417e40198006) (w 0x9e00183250e76 0x257c32880e71c0d 0x18042ef829f1c4e 0x2bfc4ed8eef0a72)) (q (w 0x12c434a8bcd1196 0x112c24d8a1d10de 0x22ca03ac2f1000e 0xaec0408b5702f6) (w 0x276c4c185390a7a 0x21bc17888cb15fe 0x1c225849b143a 0x2040258e00812b))) (q (q (w 0x25445d8ca3116a 0x126c497886f00ea 0x159434a86d90896 0x1c5400c884b000e) (w 0x1c35886d90aca 0x22a45a08b0480eb 0x232c4c1853916ae 0x25a2040c2f10d62)) (q (w 0x2b0c0078c4b0096 0x21bc157849b0896 0x12c04088528097 0x1c24d892f09ce) (w 0x12e03a80191096 0x1fda03aca97000d 0x64c4c881b704a6 0xad415d80d91522)))) (q (q (q (w 0x2bfc734899d2022 0x20600182f10d2a 0xeac1e98633004a 0x1c2568ca50f72) (w 0xaec7268644804b 0x8ec1868cd70c6a 0x20429c85450c16 0x1c4c58488cb15fe)) (q (w 0x12c436c86b1004a 0x32943dc83ab07a6 0x1c03a884d095a 0x64025885305e2) (w 0x6242cf40259026 0x1cf400386b1187e 0x48c74f404b8006 0x7847d280150302))) (q (q (w 0xc11d819b03d6 0x1af41778a18802b 0x1ddc361806080eb 0xbbc30b87df0fd2) (w 0x2b8c29f853b16d6 0x176c0cd885b0676 0x1adc36180d280c3 0x7ec32a85df0d72)) (q (w 0xfb40d586930092 0x1a1c30d83d307ce 0x3de4691895d0166 0x215c00185d91d56) (w 0x11bc2588061109e 0x126319800701ae 0x1e7c02e84f10255 0x18670a8b1b0f42))))) (q (q (q (q (w 0xaa419b84e71b65 0x18477e89b30a7e 0x2e41198f6f0bc2 0x1164428823b0816) (w 0x35c3ab85db0092 0x1260038025005e 0x18c7bb801f10ad 0x213a00fc41f095a)) (q (w 0x12c400f8857010a 0x12b465283ab08de 0x1d435d401f8f72 0x20ac27382cb1d5a) (w 0x1fec6f68b630b12 0x155c4288a071eee 0x32941d583d310ae 0x1c2ed87b9095a))) (q (q (w 0x1244268757003e 0x214c012802f01ae 0x4f4029401f9026 0x39c40b3901102be) (w 0x221a012c69505e2 0x1263ff88a11aa2 0x220c32680991625 0x177c32640538d2a)) (q (w 0xbd417b80531916 0x1c665860315a2 0x220a029c0030e7a 0x14c7018d510eda) (w 0x14e00180490e7a 0x17247018d510631 0x124319873d00a6 0x1a024c0d70006)))) (q (q (q (w 0x1a54750801f004a 0x7a012c84d000e 0x22aa029c0250eda 0x14c030c8a900e2) (w 0x1db444e4053804a 0x9600f802500a6 0x40445ce80791ce1 0x14e34a82f102ce)) (q (w 0x1862e78061000e 0x9403080531139 0x35c00f8049000e 0x1c745876c804b) (w 0x94024884d0baa 0x2245c24061803e 0x285462384e709d6 0x18e2ea8167162e))) (q (q (w 0x11b454d83d3002d 0x311c27384eb0986 0x59c58b8063142a 0x50c20589f1024e) (w 0x1241b4802500c2 0x5e003801f0222 0x960038a971099 0x4c02a812d0f41)) (q (w 0x59c62383cf0236 0x940808a730106 0x7c00b80e3000e 0x21dc18a88a88093) (w 0x22ac010888300b6 0x7c01280491162 0x1b0c55b4025802e 0x111c23d87d10f3e))))))) (q (q (q (q (q (q (w 0x46c0098ec301ea 0x59c02381ef00ee 0x1164001810114e6 0x9400f8017000e) (w 0x2c1c6614013909a 0x4745a082f11062 0x1c35880211102 0x5c04e88a0802f)) (q (w 0x2d04425401788b2 0x177c758861c804b 0x19b419a859d1aae 0x20d424a8a990916) (w 0x14e41ae80f7004a 0x1a541788a952022 0x1c00b85650e7a 0x94c13940258006))) (q (q (w 0x2a44103827d0093 0x944ce82b50576 0xf8417890110e7a 0x35c54a86951e6e) (w 0x2a42012c003000e 0x177c0ea8f2f03f6 0xb5444f8c3f0bde 0xc39e80071682)) (q (w 0x20d4038813680ab 0xf8401285cf00aa 0xbc454a8f372022 0x5c1b480d70d2a) (w 0xbc406b4017800e 0x1c00b82cb1986 0x5e00f801310a2 0x218c14185af1109)))) (q (q (q (w 0x1a541788f371a12 0x9c44340258202 0xcf444840558ffe 0x218c808828304b2) (w 0xdac1788f3719c6 0xc5202dc1010d2a 0x31c42740618b9e 0x15402d806110ae)) (q (w 0x5c4288565000e 0x19a200bc013003e 0x7343d284490092 0x35f415a82bb0d86) (w 0x2a545098ccb1666 0x116434a82f11436 0x12600180070e7a 0x35a01ec03d156d))) (q (q (w 0x16c01240498092 0x30fc0258f62804b 0x1cf400386b10b2e 0x1474066884f0006) (w 0x1840808cb31056 0x18cc0138025108e 0x962b28049000e 0x9416581590079)) (q (w 0x5c0038027108e 0x4e429801f0026 0x40e45c787a31529 0xa4c00940178d2a) (w 0xa0a009c01f0222 0x66c2e9801f811a 0x204a012c00305e2 0x9e0098003038a))))) (q (q (q (q (w 0x344238025109d 0x96009803b1aa2 0x4c24c8bfb10ad 0x194428403d804a) (w 0x59c7824049908e 0x12444288b31152 0x3434284990896 0x215c383891a8093)) (q (w 0x34428897305d2 0x4445a087c10d0a 0xec012803d0092 0x9c42580131aa2) (w 0xc3358012804b 0x1260808e7a807b 0x12e680833b0d65 0x9c0108a89108d))) (q (q (w 0x344278025007a 0x1b0c18740218026 0x1b0c591405581a6 0x393402a86bd0aee) (w 0x1abc4c2405585de 0x1c35883250082 0x2a2401088470006 0x10601e8025004e)) (q (w 0x3ccc4b98c5900a9 0x392411d81670682 0x12ac25788871106 0x4c0038a890082) (w 0x840128027007a 0x1e009800d109e 0xc2a009c00302e1 0x4c15a82df1c7e)))) (q (q (q (w 0x276a010c0030bd6 0x45c012c02900fa 0x20a4178802110aa 0x1f34412881b0016) (w 0x9e001873d000e 0x221c41881610305 0x237c2418dd88053 0xf620585610c06)) (q (w 0x432012c0030049 0x10635889831436 0x224c17880311195 0x9406b40319136) (w 0x16e2e88bee80ab 0x20e47cd887b1011 0x6344b0805b020a 0xc27b805502ee))) (q (q (w 0x1c023803100f6 0x159400284a50c66 0xfc449403190a6 0xda02ac89b10fe) (w 0x6d42708ddb1d42 0x13dc06b8b730d2a 0x1c319885500aa 0xbec77c8ad2806f)) (q (w 0x2a547b882c900b7 0x41444288d305e2 0x2b2c02a807b006e 0x1c42a80470c66) (w 0x15a459440378006 0x40443008017030e 0x1a541788a951e6e 0xc2d28633000e)))))) (q (q (q (q (q (w 0x9bc37a86b6802f 0x30c42cf85df0756 0x294c14f80d11882 0x226c08e811f024e) (w 0x165c34584d7002e 0x21540238565006e 0xc44298003000e 0x213a00bc01910aa)) (q (w 0x35c25280318072 0x3cda002c565000a 0x1d2c3cd403795e2 0x96c3c28347020e) (w 0x2644141860d0b56 0x66c0da803f1ce6 0xac819405585e2 0x154427402b82c2))) (q (q (w 0xda02ac6331596 0x51c78e860104e2 0x1c2f580551b4e 0x214c00280d70006) (w 0x214a002c019002e 0x212c00280070016 0x21e401840059026 0x35c003800b094a)) (q (w 0x212c00280191026 0x221c7b8805a802f 0xaec087889500f6 0x1a5454a80412022) (w 0x2c2442a804705e2 0x38da018c003000e 0x372c0c980cf05ca 0x3dbc11980151fe2)))) (q (q (q (w 0x102c1dc8f7107c2 0x47411d873116e6 0xc444d88bf023e 0x2c240058855008e) (w 0x212200ac003000e 0x6444bb4031800e 0x165c34583131b5a 0x15ec4278b2f05a6)) (q (w 0x8ec75685611ede 0x214420580b5007a 0xc1788b21108e 0xa647b88ef8806f) (w 0x15ec59782d3089e 0x1ac420580b51ede 0xda01ec0030476 0xc458486b10276))) (q (q (w 0x640028017002a 0x3ab42b0803c806f 0xa4015883b007b 0x2c8400a8031006e) (w 0x6400b8b0905e2 0xf2014c0d7000a 0x2284178802b1642 0xa407480c3111e)) (q (w 0x5c58480150d62 0x214c00280070032 0x5676c83f6800b 0x5200bc2f11cd2) (w 0x215417880170ba2 0x1ebc2784015952e 0xb246a388ed08f6 0x1af40978dd3178e))))) (q (q (q (q (w 0x31042ef801b0d6e 0x176c2e883111172 0x10fc036804708ba 0x3a444d8c2b10aa) (w 0x2c2378027002a 0x560018005000e 0x215410685d7002d 0x1d7c45f4017952e)) (q (w 0x5401780171136 0x56003800b000a 0x544148a970155 0x214c00280070016) (w 0x15dc1098ba6800b 0x196406d83f9009e 0x36b45c686010322 0x1c54169829b0f52))) (q (q (w 0x2d340ed80e100a6 0x262c18580210446 0x2c088856505e2 0xc439e863302ce) (w 0x4a00ac003000e 0xc39e85eb05be 0x2cd4151839e8027 0xf5c4e08a9b01ca)) (q (w 0x20345ec8df318ba 0x49c00988c5023e 0x2c018801501c2 0x143198167000e) (w 0x2c72f889a8027 0x1f94785811e802b 0x560058015028a 0x38ea00bc06f0755)))) (q (q (q (w 0xa6c3d4819b171a 0x262c1858baf04ea 0x6e3f3816705e2 0xc45c98b5101ae) (w 0x54009863302ce 0x902009c005000e 0x84c0d180590c06 0x2e9c3b587230f06)) (q (w 0x36b45c68bd1179e 0xb4c14d8b7f0f52 0xc0ed84f709ea 0x2c8c3c182408043) (w 0x15dc0568bed16a2 0x2d340ed80fd0042 0xa3c1858b3301c2 0x59c178898b1672))) (q (q (w 0x6a010c03101ae 0x6e0b3898b0476 0x77c1ec81eb0c31 0x39c4278807f0af6) (w 0x22fc0f785d70476 0x2d443f38e130036 0x2c01880211726 0x540098167000e)) (q (w 0x142002c007000a 0xa8c1d14013800e 0xb2404f40159672 0x214a00dc1671306) (w 0xa1400a4005800a 0x1200ac1671e2e 0x864098003038a 0x15f44258e5f0db9)))))))) (q (q (q (q (q (q (q (w 0x1c6fb88990212 0x366442a40278006 0x1401382271096 0xbc404740278042) (w 0x1fd4004889b06c6 0xf1c78f888f0666 0x2a2433686790a5e 0x32bc04385a30336)) (q (w 0x2ec39982df0cd6 0x37dc43f88991b4a 0x342b285fb1202 0x2600180070d1a) (w 0xb7c4468ff51061 0x222c6d280a3056a 0xc113884b000e 0x35414e80148053))) (q (q (w 0x369200ac2f1116e 0x341788015170e 0x560148167000e 0x23146d282df04f1) (w 0x2c40018111000e 0x24113884b002a 0x1401080270006 0x5627b801a8013)) (q (w 0xc401d801b90ae 0x9c744884a804f 0x24018803b07d2 0x7a013c021000a) (w 0x1fec1268b0305d2 0x2f6452983f90a72 0x213c0cd85d3101a 0x1c1400184f702ce)))) (q (q (q (w 0x5442389250036 0x2400680310076 0x21440028021004e 0x59c4ba88568013) (w 0x5437f8854802b 0x56001866b0212 0x6ea00dc00300ad 0x2d241d5832112f6)) (q (w 0x2f9c00d800f08a6 0xfe41ff8a9b098e 0x1fec4068bd91aee 0x3da411d846f02ce) (w 0x1ac438b86a509ee 0x66c2e68975002a 0x4240b386330aca 0xc018866b0946))) (q (q (w 0x12007c00d109e 0x212a00ac0030cd6 0x540188c3707d2 0x140048021001e) (w 0x59c0538972801f 0x547f188470476 0x243198005001a 0xa92002c021001e)) (q (w 0x2ec0ea861f028e 0x176400388550e1e 0x107c02640098006 0x207c387809b0f22) (w 0x3e0018005005e 0x97200ac00304bd 0xc25d401b8006 0x8600184ce803f))))) (q (q (q (q (w 0x1392013c00309a1 0xc2d340298006 0xde00182dc8057 0x176201ec003030d) (w 0xc42140418006 0x13e001873c808f 0x13201ac0030069 0xc051404d8006)) (q (w 0x3c01788228007 0xe4456400f90aa 0x5401b81d480a3 0x20043f180bb042a) (w 0x1294028870f1c3e 0xfc4414015816e 0xe44294037915a 0x2dc00a80370942))) (q (q (w 0x1401882271096 0x206200ac00f10aa 0x209401c849d007e 0x5440f8fb114fe) (w 0x89c42a8005000e 0x22ea00ac00f0062 0x128401c8037808a 0x5445588231142)) (q (w 0xc41138005001e 0xc06b88c2801f 0xe113884b016e 0x207c7d888ff1051) (w 0x215400280070006 0x208a001c00f0062 0x3c0018093006e 0x2132001c031044e)))) (q (q (q (w 0xe4039400f800a 0x5602288530942 0x18344c890110d99 0x1a5417881b50c1e) (w 0x66c00580431afe 0x3c00a800700d2 0x204c01880030032 0x560198d108007)) (q (w 0xf2004c009109d 0x6600380411f7a 0x29fc00c80091169 0x17ac387884b0176) (w 0x1e52004c855044e 0x232c57f82bb0592 0x4d44274019933a 0x6ec66a82828067))) (q (q (w 0x2c14112819302de 0x1ac4565899d0032 0x7ec0d5403785e2 0x18042df8e450032) (w 0xdc2cb868b15fe 0xbc25082f10066 0xc4001800f0012 0x3c018804301ae)) (q (w 0x3c01880431096 0x54495401980d2 0x39dc79783ab0a02 0x177c2f683e113b6) (w 0x180401e9011152a 0x165c00382f115fe 0x1a2c26b86950082 0x31c0218829103a)))))) (q (q (q (q (q (w 0x64410800d104a 0x3c00180310012 0x5b425b83448007 0x2621084a10d7e) (w 0x1872001c00310a1 0x5628084ef05e2 0x26c3c8841f0099 0x1c44c80198e1e)) (q (w 0x3c01488548063 0xcc045883e8067 0x2304001846f024a 0x660078a7f0032) (w 0x1c42484750049 0x64012c2f1000a 0x214a00cc46f009e 0x3c53f801900e6))) (q (q (w 0x44453f82928033 0x66001800f0032 0xbc4186822f013d 0x1aec1828a688067) (w 0x13c01240378d2a 0x215442480430526 0x1a340058d7f054a 0xc0078111000e)) (q (w 0x88c186400b8032 0x21fc0338e1f05e2 0x56401885fb1512 0x212c4198fef028a) (w 0x9600388550052 0x223a014c00b00d5 0xc617885fb0092 0x212a01cc00b10a5)))) (q (q (q (w 0x317a01ec2f10092 0x2a5441c8539019a 0x227c08080e100be 0xc401c800d007a) (w 0x640058025000e 0xc60148003001e 0xca01cc5ad111d 0x22042e98015006e)) (q (w 0xc01c819b000a 0xbc40018049000e 0xc4429800d109e 0x6400580250052) (w 0xb200ac003001e 0x22d2012c853096a 0x22244618a89010a 0xf7442540299146))) (q (q (w 0x94014800d005b 0x64005801500d6 0x3612001c00f0006 0xc428400b800e) (w 0x1c017881a8007 0x208421e8090802b 0xc319802f093a 0x24440484019801e)) (q (w 0x1172012c46f1032 0xc4c3ea863d1f0a 0x67c4958727080a 0x21cc32f869b0672) (w 0xbc41ab88df1da6 0x94014c6030f52 0xc319801902d6 0x664278005002a))))) (q (q (q (q (w 0x264400f82530149 0x18042df8191034a 0xc441998011006a 0x1a2c0578047138e) (w 0x18cc00380190b2e 0x215402786d90006 0x5605f8015001e 0x540178e8b1041)) (q (w 0x182c1b740198006 0x276c7438e2b03ae 0xf242ff85d50c9a 0x206c40c88250bbe) (w 0x2bc023802f0b3a 0x1ac434a80190b2e 0xc3198007002a 0x3c01d804f0db2))) (q (q (w 0x213c2e48090802b 0x1ac001800f093a 0x67c01480ea8033 0x3a2c43983571092) (w 0xc301800705e2 0xc319816b08de 0x66035884f0032 0x6e0ea801b0149)) (q (w 0xde41d5801d134d 0x16fc19a83590322 0x11bc30086090b7a 0x1ea474c401d8d16) (w 0x38f400e835706c2 0x1442385d505e2 0x4418885df002a 0x13c2ce83c90666)))) (q (q (q (w 0x3c36c80af000e 0x165c02380030c66 0x69400b40118032 0x1a2c2de85bf06b2) (w 0x9c0d2801a802b 0x2a410a81c6802f 0x23040c28015002e 0x8c345803b0022)) (q (w 0x13c2ce83c90666 0x3c36c80af000e 0x165c02380030c66 0x6444c840118032) (w 0x73c01580a904a6 0xf2400886b10bfe 0x165c345859d008e 0xc319804f0032))) (q (q (w 0x177442740118db2 0x211a00ac0110006 0x3c36c8017815e 0x2200cc0030c66) (w 0x4fc250882b1f26 0x3ddc3fd8ead056a 0xbc400780150c56 0x204c00880030476)) (q (w 0x3442980150032 0x18cc00b4009802a 0x5dc01040198006 0xc3415a80191cfa) (w 0x3c36c85d71d5a 0x24001823b05e2 0x544228011002a 0x22bc56a83aa8013))))))) (q (q (q (w 0x5c4428b05093a 0x14e400186330e26 0x17477e834a802f 0x96c00b86110002) (w 0x5ec26384cd0cd2 0x18d43cd87a51ede 0xc3415d86c302ae 0x182c29c8ead1d72)) (q (w 0x2bfc38988cb182a 0x1b64319868d0bae 0xbc4358800f08de 0x1a540088ca30476) (w 0x52000c0030012 0x3a000c001108a 0x214c004c0010016 0x17ea008c03b0017))) (q (q (w 0x2a003c0070bba 0x30dc34a8ca302a6 0x240018011000e 0x214c00980018002) (w 0x215a004c03b000f 0x3c29680018002 0x32c025400b800e 0x11426f8821108e)) (q (w 0x212c00087070d02 0x240018005109a 0xe0058007001a 0x137c001800b0059) (w 0x3c00087070d02 0x3800d0012 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h27 h28 h32 h44 h58 h59 h64 h79 h92 h114 h116 h122 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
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
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2596662 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3906,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1133 21),Z2020,Z2806⟩,⟨⟨Z181,Z4104,Z181,Z181⟩,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2201,(R u121 Z3026 121)⟩,⟨(R u27 Z522 27),(R u32 Z1609 32),Z2346,Z3292⟩,⟨(R (R Z908 u17 17) u50 50),(R (R Z1844 u44 44) u164 164),Z2477,Z3547⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3933,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1171 85),Z2046,Z2840⟩,⟨⟨Z332,Z4129,Z332,Z332⟩,(R Z1470 u157 157),Z2256,(R Z3129 u53 53)⟩,⟨(R u92 Z601 92),(R u114 Z1750 114),Z2370,Z3319⟩,⟨(R u27 Z956 27),(R u37 Z1879 37),(R (R u114 Z2592 114) u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3960,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1205,(R u57 Z2070 57),(R Z2882 u184 184)⟩,⟨⟨(R u10 (R u1 Z414 1) 10),Z4165,(R u10 (R u1 Z414 1) 10),(R u10 (R u1 Z414 1) 10)⟩,(R u32 Z1511 32),Z2273,Z3187⟩,⟨(R u10 Z684 10),Z1782,Z2388,Z3420⟩,⟨(R u92 Z1017 92),(R u101 Z1932 101),(R Z2643 u116 116),Z3755⟩⟩,⟨⟨⟨Z159,Z4025,Z159,Z159⟩,(R u121 Z1280 121),Z2148,(R u57 Z2925 57)⟩,⟨(R u10 Z472 10),Z1546,(R u101 Z2320 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z793 32),(R Z1813 u97 97),(R Z2432 u79 79),Z3491⟩,⟨(R u21 Z1082 21),(R u37 Z1972 37),Z2767,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3911,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1143 21),Z2026,Z2814⟩,⟨⟨Z185,Z4111,Z185,Z185⟩,(R u92 Z1436 92),Z2217,(R u121 Z3037 121)⟩,⟨Z542,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2353,Z3298⟩,⟨(R u114 Z925 114),Z1849,Z2483,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1189,Z2050,Z2850⟩,⟨⟨Z370,Z4134,Z370,Z370⟩,(R u85 Z1484 85),Z2260,(R u121 Z3143 121)⟩,⟨Z618,(R u114 Z1754 114),Z2374,Z3325⟩,⟨Z981,(R u101 Z1895 101),Z2604,Z3689⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3970 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1220,(R Z2086 u33 33),Z2889⟩,⟨(R u65 Z446 65),(R u32 Z1515 32),(R u37 Z2278 37),Z3199⟩,⟨Z711,(R Z1788 u33 33),(R Z2404 u15 15),Z3428⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),Z2652,Z3769⟩⟩,⟨⟨⟨Z163,Z4032,Z163,Z163⟩,(R u10 Z1305 10),(R (R Z2167 u74 74) u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u10 Z476 10),Z1553,Z2330,Z3240⟩,⟨(R u32 Z797 32),Z1818,Z2439,Z3500⟩,⟨(R u85 Z1104 85),(R u101 Z1986 101),(R (R Z2778 u50 50) u53 53),Z3825⟩⟩⟩,⟨⟨⟨⟨Z35,Z3918,Z35,Z35⟩,(R u85 Z1157 85),Z2031,Z2826⟩,⟨⟨Z247,Z4115,Z247,Z247⟩,(R (R u92 (R Z1443 u91 91) 92) u96 96),Z2221,(R (R Z3099 u116 116) u122 122)⟩,⟨Z565,Z1712,Z2359,Z3307⟩,⟨Z936,(R Z1865 u116 116),Z2487,Z3642⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3949,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1194,Z2055,(R Z2856 u117 117)⟩,⟨⟨Z400,Z4140,Z400,Z400⟩,(R u85 Z1493 85),Z2264,Z3158⟩,⟨Z650,(R u114 Z1758 114),Z2378,Z3351⟩,⟨Z990,(R u37 Z1907 37),(R (R Z2615 u59 59) u179 179),Z3742⟩⟩,⟨⟨⟨Z146,(R (R Z3977 u15 15) u79 79),Z146,Z146⟩,(R Z1230 u96 96),(R u121 Z2102 121),(R Z2906 u116 116)⟩,⟨(R u10 Z460 10),Z1520,(R Z2299 u173 173),(R Z3206 u122 122)⟩,⟨(R Z720 u74 74),Z1798,Z2411,Z3447⟩,⟨(R u85 Z1062 85),Z1957,Z2656,Z3795⟩⟩,⟨⟨⟨Z173,Z4040,Z173,Z173⟩,(R u92 Z1325 92),Z2181,(R u121 Z2938 121)⟩,⟨(R u10 Z480 10),(R u32 (R u27 Z1560 27) 32),Z2336,Z3252⟩,⟨Z818,Z1824,(R (R Z2457 u44 44) u176 176),Z3517⟩,⟨(R u85 Z1108 85),(R u101 Z1997 101),Z2793,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3928,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,(R u85 Z1167 85),Z2042,(R Z2832 u53 53)⟩,⟨⟨Z291,Z4122,Z291,Z291⟩,(R u21 Z1452 21),Z2252,(R u57 Z3112 57)⟩,⟨(R u10 Z576 10),Z1730,Z2366,(R Z3315 u96 96)⟩,⟨(R u27 Z944 27),(R Z1869 u116 116),(R u114 Z2586 114),Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3954,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1199 32),Z2060,Z2872⟩,⟨⟨Z404,Z4153,Z404,Z404⟩,(R u32 Z1503 32),Z2268,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R (R Z670 u69 69) u79 79),Z1771,Z2382,Z3412⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1912 37),Z2636,Z3749⟩⟩,⟨⟨⟨Z152,Z4017,Z152,Z152⟩,(R u57 (R u27 Z1248 27) 57),Z2117,(R Z2910 u116 116)⟩,⟨(R u10 Z466 10),Z1536,(R u101 Z2311 101),Z3211⟩,⟨(R u32 Z789 32),Z1808,Z2420,Z3472⟩,⟨(R u21 Z1077 21),(R u37 Z1961 37),Z2666,Z3813⟩⟩,⟨⟨⟨Z177,Z4047,Z177,Z177⟩,(R u27 Z1355 27),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2942 121)⟩,⟨(R u27 Z515 27),(R (R (R Z1600 u79 79) u91 91) u96 96),Z2342,Z3261⟩,⟨Z894,(R (R Z1839 u44 44) u164 164),Z2467,Z3524⟩,⟨Z1128,Z2011,(R u114 Z2797 114),Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1140 21),Z2022,Z2811⟩,⟨⟨Z182,Z4105,Z182,Z182⟩,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2205,(R u121 Z3027 121)⟩,⟨(R u27 Z528 27),(R u32 Z1614 32),Z2347,Z3293⟩,⟨Z920,Z1845,Z2478,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3936,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1182,Z2047,Z2841⟩,⟨⟨Z333,Z4130,Z333,Z333⟩,(R u85 Z1475 85),Z2257,(R u121 Z3132 121)⟩,⟨(R u92 Z610 92),Z1751,Z2371,Z3321⟩,⟨(R Z959 u17 17),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3963 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1214,(R u57 Z2074 57),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4166,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,(R u32 Z1512 32),Z2274,Z3192⟩,⟨(R u10 Z690 10),Z1783,Z2390,Z3424⟩,⟨(R u92 Z1020 92),(R u101 Z1933 101),(R Z2644 u116 116),Z3756⟩⟩,⟨⟨⟨Z160,Z4027,Z160,Z160⟩,(R (R Z1282 u81 81) u91 91),Z2154,(R u57 Z2926 57)⟩,⟨(R u10 Z473 10),(R Z1547 u96 96),(R u101 Z2322 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u32 Z794 32),(R Z1814 u97 97),(R Z2433 u79 79),Z3493⟩,⟨(R u21 Z1083 21),(R u37 Z1974 37),Z2768,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1144 21),Z2028,Z2815⟩,⟨⟨Z186,Z4112,Z186,Z186⟩,(R u92 Z1440 92),Z2218,(R u121 Z3039 121)⟩,⟨Z547,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2354,Z3301⟩,⟨(R u114 Z927 114),Z1851,Z2484,Z3635⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z3940 u15 15) u79 79),(R Z87 u74 74),(R Z87 u74 74)⟩,(R u32 Z1190 32),Z2051,Z2851⟩,⟨⟨Z371,Z4137,Z371,Z371⟩,(R u85 Z1487 85),Z2261,(R u121 Z3144 121)⟩,⟨(R (R Z639 u5 5) u15 15),(R u114 Z1755 114),Z2375,Z3326⟩,⟨(R (R Z983 u81 81) u91 91),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2606,Z3690⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3971 u15 15) u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1221,(R u121 Z2093 121),Z2893⟩,⟨(R u65 Z449 65),(R u32 Z1516 32),(R u37 Z2284 37),Z3200⟩,⟨Z712,(R Z1791 u33 33),(R Z2406 u15 15),Z3430⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),Z2653,Z3773⟩⟩,⟨⟨⟨Z164,Z4033,Z164,Z164⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2168 u74 74) u122 122),(R u121 Z2935 121)⟩,⟨(R u10 Z477 10),(R u32 (R u27 Z1554 27) 32),Z2332,Z3242⟩,⟨(R Z799 u15 15),Z1819,Z2444,Z3501⟩,⟨(R u85 Z1105 85),(R u101 Z1987 101),(R u114 Z2790 114),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R Z3919 u15 15) u79 79),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,(R u85 Z1158 85),Z2033,(R Z2827 u53 53)⟩,⟨⟨Z284,Z4117,Z284,Z284⟩,(R (R u92 (R Z1445 u91 91) 92) u96 96),Z2222,Z3105⟩,⟨(R u10 Z566 10),Z1723,Z2361,(R Z3312 u96 96)⟩,⟨(R u27 Z941 27),Z1866,Z2488,Z3644⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3950,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1195,Z2056,Z2859⟩,⟨⟨Z401,Z4150,Z401,Z401⟩,Z1496,Z2265,Z3168⟩,⟨Z651,(R Z1760 u97 97),Z2379,Z3352⟩,⟨Z992,(R u37 Z1908 37),(R (R Z2616 u59 59) u179 179),Z3745⟩⟩,⟨⟨⟨Z149,(R (R Z3978 u15 15) u79 79),Z149,Z149⟩,Z1235,(R u121 Z2106 121),(R Z2907 u116 116)⟩,⟨(R u10 Z462 10),Z1525,(R u101 Z2304 101),(R Z3207 u122 122)⟩,⟨(R Z722 u74 74),Z1799,Z2413,Z3469⟩,⟨(R u85 Z1066 85),Z1958,Z2657,Z3800⟩⟩,⟨⟨⟨Z174,Z4041,Z174,Z174⟩,(R (R Z1339 u74 74) u122 122),Z2185,(R u121 Z2939 121)⟩,⟨(R u10 Z481 10),(R u32 Z1562 32),Z2339,Z3258⟩,⟨Z821,Z1825,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3519⟩,⟨(R u85 Z1109 85),(R u101 Z1998 101),Z2794,Z3871⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3929,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,(R u85 Z1168 85),Z2043,Z2837⟩,⟨⟨Z293,Z4123,Z293,Z293⟩,(R u21 Z1456 21),Z2253,(R u57 Z3117 57)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u50 50),Z2367,(R Z3316 u96 96)⟩,⟨(R u27 Z945 27),(R Z1870 u116 116),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3957,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1200 32),Z2061,Z2875⟩,⟨⟨Z405,Z4162,Z405,Z405⟩,(R u32 Z1504 32),Z2269,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z671,Z1773,Z2383,Z3415⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1913 37),Z2639,Z3752⟩⟩,⟨⟨⟨Z156,Z4022,Z156,Z156⟩,(R u57 (R u27 Z1251 27) 57),(R u10 Z2135 10),(R Z2911 u116 116)⟩,⟨(R u10 Z469 10),Z1543,(R u101 Z2313 101),Z3227⟩,⟨Z790,Z1809,Z2425,Z3473⟩,⟨(R u21 Z1078 21),(R u37 Z1969 37),Z2667,Z3816⟩⟩,⟨⟨⟨Z178,Z4048,Z178,Z178⟩,(R u27 Z1358 27),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2943 121)⟩,⟨Z516,(R (R (R Z1602 u79 79) u91 91) u96 96),Z2343,Z3262⟩,⟨Z897,(R Z1841 u164 164),Z2472,Z3525⟩,⟨Z1129,Z2016,(R u114 Z2798 114),(R (R Z3897 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1141 21),Z2023,Z2812⟩,⟨⟨Z183,Z4107,Z183,Z183⟩,(R u92 Z1434 92),Z2211,(R u121 Z3028 121)⟩,⟨(R u27 Z532 27),(R u32 Z1620 32),Z2348,Z3295⟩,⟨(R u114 Z922 114),Z1846,Z2479,Z3602⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3937,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u32 Z1187 32),Z2048,Z2842⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z4131,(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u85 Z1481 85),Z2258,(R u121 Z3137 121)⟩,⟨(R u92 Z611 92),(R u114 Z1752 114),Z2372,Z3322⟩,⟨Z969,(R u101 Z1889 101),Z2594,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3964 u15 15) u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1215,(R u57 Z2076 57),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨(R u1 Z420 1),Z4167,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u32 Z1513 32),Z2275,Z3193⟩,⟨(R Z695 u142 142),Z1785,Z2394,Z3425⟩,⟨(R u92 Z1023 92),(R u101 Z1934 101),(R Z2645 u116 116),Z3757⟩⟩,⟨⟨⟨Z161,Z4030,Z161,Z161⟩,Z1288,(R Z2164 u122 122),(R u57 Z2927 57)⟩,⟨(R u10 Z474 10),(R Z1548 u96 96),Z2325,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z795,(R Z1815 u97 97),Z2435,Z3495⟩,⟨(R u21 Z1085 21),(R Z1983 u167 167),Z2773,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3916,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1154 u151 151),Z2029,Z2823⟩,⟨⟨Z187,Z4113,Z187,Z187⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),Z2219,Z3052⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2356,Z3302⟩,⟨(R u114 Z929 114),Z1853,Z2485,Z3639⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u32 Z1191 32),Z2052,(R Z2853 u117 117)⟩,⟨⟨Z372,Z4138,Z372,Z372⟩,(R u85 Z1488 85),Z2262,(R u121 Z3150 121)⟩,⟨(R (R Z640 u5 5) u15 15),Z1756,Z2376,Z3327⟩,⟨(R (R Z988 u81 81) u91 91),Z1905,Z2610,Z3694⟩⟩,⟨⟨⟨Z139,(R (R Z3972 u15 15) u79 79),Z139,Z139⟩,Z1224,(R u121 Z2096 121),Z2899⟩,⟨(R u65 Z450 65),Z1518,(R u37 Z2287 37),Z3204⟩,⟨(R Z718 u74 74),Z1796,(R Z2408 u15 15),Z3445⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1939 101),Z2654,Z3774⟩⟩,⟨⟨⟨Z165,Z4038,Z165,Z165⟩,(R u92 Z1315 92),(R (R Z2169 u74 74) u122 122),(R u121 Z2936 121)⟩,⟨(R u10 Z478 10),(R u32 Z1557 32),Z2333,Z3245⟩,⟨Z814,Z1821,Z2450,Z3505⟩,⟨(R u85 Z1106 85),(R u101 Z1995 101),(R u114 Z2791 114),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3922,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1159 85),Z2034,(R Z2829 u53 53)⟩,⟨⟨Z287,Z4120,Z287,Z287⟩,Z1447,Z2250,(R u57 Z3106 57)⟩,⟨(R u10 Z567 10),Z1725,Z2362,(R Z3313 u96 96)⟩,⟨Z942,(R Z1867 u116 116),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3645⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3951,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1196 32),Z2057,Z2862⟩,⟨⟨Z402,Z4151,Z402,Z402⟩,Z1500,Z2266,Z3178⟩,⟨Z654,Z1765,Z2380,Z3353⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1910 37),(R (R Z2618 u59 59) u179 179),Z3746⟩⟩,⟨⟨⟨Z150,(R (R Z3979 u15 15) u79 79),Z150,Z150⟩,(R u57 (R u27 Z1239 27) 57),(R u121 Z2109 121),(R Z2908 u116 116)⟩,⟨(R u10 Z463 10),Z1532,(R u101 Z2307 101),(R Z3209 u122 122)⟩,⟨(R Z723 u74 74),Z1800,Z2414,Z3470⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z1959 37),Z2664,Z3810⟩⟩,⟨⟨⟨Z175,Z4043,Z175,Z175⟩,(R u27 Z1352 27),Z2188,(R u121 Z2940 121)⟩,⟨(R u10 Z484 10),(R u27 Z1566 27),Z2340,Z3259⟩,⟨(R (R Z824 u79 79) u96 96),Z1830,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3521⟩,⟨(R u85 Z1111 85),(R u101 Z2000 101),Z2795,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3930,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1169 85),Z2044,Z2838⟩,⟨⟨(R Z296 u69 69),Z4124,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1461 21),Z2254,(R u57 Z3118 57)⟩,⟨(R u92 Z597 92),(R (R Z1737 u33 33) u50 50),Z2368,Z3317⟩,⟨Z946,(R u37 Z1873 37),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3958,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1201,Z2064,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z406,Z4163,Z406,Z406⟩,Z1507,Z2270,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u10 Z677 10),Z1774,Z2385,Z3417⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1914 37),(R Z2641 u116 116),Z3753⟩⟩,⟨⟨⟨Z157,Z4023,Z157,Z157⟩,(R u121 Z1268 121),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z2923 57)⟩,⟨(R u10 Z470 10),Z1544,(R u101 Z2316 101),Z3231⟩,⟨(R u32 Z791 32),Z1810,(R Z2430 u79 79),Z3488⟩,⟨(R u21 Z1080 21),(R u37 Z1970 37),(R Z2670 u50 50),Z3817⟩⟩,⟨⟨⟨Z179,Z4049,Z179,Z179⟩,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2944 121)⟩,⟨(R u27 Z520 27),(R (R (R Z1604 u79 79) u91 91) u96 96),Z2344,Z3263⟩,⟨Z900,(R (R Z1842 u44 44) u164 164),Z2474,Z3545⟩,⟨(R u21 Z1130 21),Z2017,Z2799,Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3909,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1142 21),Z2025,Z2813⟩,⟨⟨Z184,Z4110,Z184,Z184⟩,(R u92 Z1435 92),Z2214,(R u121 Z3036 121)⟩,⟨(R Z534 u15 15),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2351,Z3296⟩,⟨(R u114 Z924 114),Z1848,Z2482,Z3613⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3938,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1188,Z2049,Z2849⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4132,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u85 Z1482 85),Z2259,(R u121 Z3138 121)⟩,⟨(R Z613 u74 74),Z1753,Z2373,Z3323⟩,⟨Z972,(R u101 Z1891 101),Z2600,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z3969 u15 15) u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1218,(R u57 Z2080 57),Z2887⟩,⟨(R u65 Z443 65),(R u32 Z1514 32),Z2276,Z3198⟩,⟨Z700,(R Z1787 u33 33),Z2399,Z3427⟩,⟨(R Z1038 u116 116),(R u101 Z1936 101),Z2646,Z3767⟩⟩,⟨⟨⟨Z162,Z4031,Z162,Z162⟩,(R u10 Z1296 10),(R (R Z2166 u74 74) u122 122),(R u57 Z2928 57)⟩,⟨(R u10 Z475 10),(R Z1550 u96 96),Z2329,Z3239⟩,⟨(R u32 Z796 32),(R Z1817 u97 97),Z2437,Z3496⟩,⟨(R u85 Z1103 85),(R u101 Z1985 101),(R (R Z2776 u50 50) u53 53),Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3917,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1156 85),Z2030,Z2824⟩,⟨⟨Z191,Z4114,Z191,Z191⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2220,(R u92 Z3097 92)⟩,⟨(R (R Z564 u79 79) u91 91),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2358,Z3304⟩,⟨(R Z930 u81 81),Z1855,Z2486,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3944,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u32 Z1193 32),Z2054,(R Z2855 u117 117)⟩,⟨⟨(R Z376 u136 136),Z4139,(R Z376 u136 136),(R Z376 u136 136)⟩,(R u85 Z1490 85),Z2263,(R Z3155 u117 117)⟩,⟨(R (R Z644 u5 5) u15 15),(R u114 Z1757 114),Z2377,Z3328⟩,⟨Z989,(R u37 Z1906 37),Z2613,Z3703⟩⟩,⟨⟨⟨Z141,(R (R Z3974 u15 15) u79 79),Z141,Z141⟩,Z1227,(R u121 Z2100 121),Z2900⟩,⟨(R Z455 u74 74),Z1519,(R u37 Z2290 37),(R Z3205 u122 122)⟩,⟨(R Z719 u74 74),Z1797,Z2409,Z3446⟩,⟨(R u85 Z1060 85),(R u101 Z1941 101),Z2655,Z3794⟩⟩,⟨⟨⟨Z172,Z4039,Z172,Z172⟩,(R u92 Z1316 92),Z2170,(R u121 Z2937 121)⟩,⟨(R u10 Z479 10),(R u32 (R u27 Z1558 27) 32),Z2335,Z3246⟩,⟨Z816,Z1822,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3506⟩,⟨(R u85 Z1107 85),(R u101 Z1996 101),(R u114 Z2792 114),Z3867⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1166 85),Z2035,(R Z2830 u53 53)⟩,⟨⟨Z288,Z4121,Z288,Z288⟩,(R u21 Z1449 21),Z2251,(R u57 Z3111 57)⟩,⟨Z570,Z1727,Z2365,(R Z3314 u96 96)⟩,⟨Z943,(R Z1868 u116 116),(R u121 (R u114 Z2516 114) 121),Z3647⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3952,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1197 32),Z2058,Z2863⟩,⟨⟨Z403,Z4152,Z403,Z403⟩,(R u32 Z1501 32),Z2267,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R (R Z665 u69 69) u79 79),Z1770,Z2381,Z3359⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1911 37),(R (R Z2619 u59 59) u179 179),Z3747⟩⟩,⟨⟨⟨Z151,(R (R Z3980 u15 15) u79 79),Z151,Z151⟩,(R u57 Z1242 57),(R Z2112 u97 97),Z2909⟩,⟨(R u10 Z465 10),Z1533,(R u101 Z2310 101),(R Z3210 u122 122)⟩,⟨Z777,Z1801,Z2416,Z3471⟩,⟨Z1076,(R u37 Z1960 37),Z2665,Z3811⟩⟩,⟨⟨⟨Z176,Z4046,Z176,Z176⟩,(R u27 Z1353 27),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2941 121)⟩,⟨Z512,(R u27 Z1571 27),Z2341,Z3260⟩,⟨Z883,Z1831,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3522⟩,⟨(R u85 Z1112 85),Z2009,(R u114 Z2796 114),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3931,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1170 85),Z2045,Z2839⟩,⟨⟨(R Z298 u69 69),Z4126,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1462 21),Z2255,(R u57 Z3124 57)⟩,⟨(R u92 Z599 92),Z1749,Z2369,Z3318⟩,⟨(R u27 Z954 27),(R u37 Z1875 37),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3959,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1202 32),(R u57 Z2067 57),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z4164,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,Z1510,Z2271,Z3186⟩,⟨(R u10 Z683 10),Z1775,Z2387,Z3418⟩,⟨Z1016,(R Z1931 u166 166),(R Z2642 u116 116),Z3754⟩⟩,⟨⟨⟨Z158,Z4024,Z158,Z158⟩,(R u121 Z1271 121),Z2144,(R u57 Z2924 57)⟩,⟨(R u10 Z471 10),Z1545,(R u101 Z2317 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z792,Z1811,(R Z2431 u79 79),Z3489⟩,⟨(R u21 Z1081 21),(R u37 Z1971 37),Z2753,Z3820⟩⟩,⟨⟨⟨Z180,Z4103,Z180,Z180⟩,(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2198,(R (R u121 Z2945 121) u122 122)⟩,⟨Z521,(R u32 Z1608 32),Z2345,Z3291⟩,⟨(R (R Z906 u17 17) u50 50),(R (R Z1843 u44 44) u164 164),Z2475,Z3546⟩,⟨(R u21 Z1131 21),Z2019,(R Z2803 u117 117),Z3901⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
