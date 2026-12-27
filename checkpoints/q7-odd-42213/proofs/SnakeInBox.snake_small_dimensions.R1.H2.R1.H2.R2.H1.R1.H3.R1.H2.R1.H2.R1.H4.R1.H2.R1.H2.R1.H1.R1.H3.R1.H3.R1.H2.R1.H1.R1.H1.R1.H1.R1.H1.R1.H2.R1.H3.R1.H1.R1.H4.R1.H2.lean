import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
private def s2596219 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359079) (lf 57349) (lf 57349)) (lf 6912532487) (lf 14027432077) (lf 16980484269)) (node (node (lf 84122371432581) (lf 123155503644696) (lf 84122371432581) (lf 84122371432581)) (lf 91277957943850287122137102) (lf 1531274456545771540) (lf 2040041)) (node (node (lf 12147925139) (lf 138550545711156) (lf 12147925139) (lf 12147925139)) (lf 12953493673) (lf 68725718605909) (lf 3293443)) (node (node (lf 990895282450497676) (lf 16644833376) (lf 990895282450497676) (lf 990895282450497676)) (lf 680003) (lf 13060772241828601151522) (lf 3408183))) (node (node (node (lf 1089541) (lf 3408241) (lf 1089541) (lf 1089541)) (lf 10920940892388331913224) (lf 14027448519) (lf 132507192058031)) (node (node (lf 1216014783430647814) (lf 1597603) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 62125695639569) (lf 1540282755446358086) (lf 68727732019261)) (node (node (lf 5838675991) (lf 1597512) (lf 5838675991) (lf 5838675991)) (lf 4094124083) (lf 139103053717709) (lf 3227925)) (node (node (lf 158331889188880) (lf 139654083887216) (lf 158331889188880) (lf 158331889188880)) (lf 954875284410613892) (lf 13208337187768711561254) (lf 3211591))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 1433763) (lf 62127843418185) (lf 13577312605488510795824)) (node (node (lf 7674566190327676371080) (lf 2031651) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 434227) (lf 123709622509781) (lf 1720444884832075838)) (node (node (lf 1261025489527685140) (lf 17046683715) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 12953559227) (lf 123710025195735) (lf 3277089)) (node (lf 15100813457) (lf 963883583311200390) (lf 62129453998121) (lf 3359055))) (node (node (node (lf 13356032135) (lf 116557896908816) (lf 13356032135) (lf 13356032135)) (lf 12684992677) (lf 6107603027) (lf 2023651)) (node (node (lf 12013756563) (lf 131952670539816) (lf 12013756563) (lf 12013756563)) (lf 11363464594523139899412) (lf 6376104027) (lf 16980582625)) (node (node (lf 155037179789339) (lf 131955623329876) (lf 155037179789339) (lf 155037179789339)) (lf 12953575611) (lf 53332690051105) (lf 3195179)) (node (lf 10773132750418740527108) (lf 1695939) (lf 1941739) (lf 3178845)))) (node (node (node (node (lf 155655) (lf 3506535) (lf 155655) (lf 155655)) (lf 127005338427527) (lf 15906611405) (lf 1957999)) (node (node (lf 756688309946753158) (lf 131951596797976) (lf 756688309946753158) (lf 756688309946753158)) (lf 16040468655) (lf 121510330785989) (lf 8523849851)) (node (node (lf 14295441557) (lf 1572936) (lf 14295441557) (lf 14295441557)) (lf 16711590041) (lf 68725718556749) (lf 3449251)) (node (node (lf 10403111055) (lf 131956831289446) (lf 10403111055) (lf 10403111055)) (lf 1728707) (lf 15906414757) (lf 3522871))) (node (node (node (lf 2483200005) (lf 3506545) (lf 2483200005) (lf 2483200005)) (lf 11342749833) (lf 14966972615) (lf 140203773255855)) (node (node (lf 13892722831) (lf 14228414548) (lf 13892722831) (lf 13892722831)) (lf 106114751783057) (lf 119311441748167) (lf 1711436586065559612)) (node (node (lf 10268893331) (lf 14362894422) (lf 10268893331) (lf 10268893331)) (lf 12685107355) (lf 9298167940976811344076) (lf 3408153)) (node (lf 1581217) (lf 43435608825863) (lf 127008828350631) (lf 3408201))) (node (node (node (lf 4764803079) (lf 3539325) (lf 4764803079) (lf 4764803079)) (lf 1925307) (lf 62127843385361) (lf 132507192107185)) (node (node (lf 7674638256168252833928) (lf 17046683683) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 417811) (lf 123709622509721) (lf 17114816735)) (node (node (lf 10268893333) (lf 15033172040) (lf 10268893333) (lf 10268893333)) (lf 12953559221) (lf 15101321431) (lf 3227941)) (node (lf 303139) (lf 57729259986953) (lf 136905372803303) (lf 3424597))) (node (node (node (lf 40133852209159) (lf 138548129792016) (lf 40133852209159) (lf 40133852209159)) (lf 15906349229) (lf 14430150867) (lf 2056403)) (node (node (lf 29138736029715) (lf 12886376500) (lf 29138736029715) (lf 29138736029715)) (lf 12148170901) (lf 14967087323) (lf 16712081633)) (node (node (lf 12550627475) (lf 123159664394326) (lf 12550627475) (lf 12550627475)) (lf 17114325167) (lf 12986944728738600452128) (lf 3326251)) (node (lf 11342749829) (lf 1053962173398220994) (lf 1941613) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (lf 26940786663461) (lf 5436465223) (lf 69826572574799)) (node (node (lf 95117487743109) (lf 11274616867) (lf 95117487743109) (lf 95117487743109)) (lf 12819226767) (lf 990910679573217476) (lf 8523833403)) (node (node (lf 14295670933) (lf 15436611686) (lf 14295670933) (lf 14295670933)) (lf 16711491737) (lf 15101305051) (lf 3383707)) (node (node (lf 855771900466610318) (lf 16107044971) (lf 855771900466610318) (lf 855771900466610318)) (lf 42336097181701) (lf 129757540286628) (lf 3309885))) (node (node (node (lf 10000343173) (lf 3424627) (lf 10000343173) (lf 10000343173)) (lf 8560081976655523119240) (lf 16040714383) (lf 1974385)) (node (node (lf 927837190414786694) (lf 15033720928) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607917) (lf 118211661586583) (lf 16980484317)) (node (node (lf 118207768879239) (lf 15436636262) (lf 118207768879239) (lf 118207768879239)) (lf 16845856923) (lf 53332690001999) (lf 3522841)) (node (lf 15100813465) (lf 56630687948871) (lf 8781695141208057757862) (lf 3539273))) (node (node (node (lf 10134560903) (lf 3441023) (lf 10134560903) (lf 10134560903)) (lf 4094042157) (lf 123709085556881) (lf 1007715)) (node (node (lf 1812127763) (lf 11274838056) (lf 1812127763) (lf 1812127763)) (lf 837768498751226002) (lf 136903762026649) (lf 17114833145)) (node (node (lf 10268876937) (lf 2031688) (lf 10268876937) (lf 10268876937)) (lf 12685058221) (lf 17114587355) (lf 3309863)) (node (lf 1351843) (lf 12101532526851584983048) (lf 16175145129) (lf 3359063))) (node (node (node (lf 40133852209157) (lf 92369177608216) (lf 40133852209157) (lf 40133852209157)) (lf 3288719399) (lf 14430134419) (lf 1728691)) (node (node (lf 46730922074117) (lf 116560312827956) (lf 46730922074117) (lf 46730922074117)) (lf 4228276263) (lf 16846151899) (lf 1144052860462170336)) (node (node (lf 12684845197) (lf 131955757547606) (lf 12684845197) (lf 12684845197)) (lf 1581247) (lf 1585320401323032608) (lf 3309873)) (node (lf 6641602578041397330052) (lf 7315529805) (lf 68726792233005) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (lf 10920688686960707141640) (lf 5302181903) (lf 110620845065368920025317422)) (node (node (lf 13758472325) (lf 1572899) (lf 13758472325) (lf 13758472325)) (lf 1450033) (lf 990910679573102740) (lf 17114816699)) (node (node (lf 1677910035) (lf 2031808) (lf 1677910035) (lf 1677910035)) (lf 136351522816152) (lf 123709890928845) (lf 3490065)) (node (node (lf 999903581619536014) (lf 17046683755) (lf 999903581619536014) (lf 999903581619536014)) (lf 14295867589) (lf 61029808365607) (lf 3178821))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 1433773) (lf 62127843434569) (lf 62129722499121)) (node (node (lf 82209907429036952849055752) (lf 1335403) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 132503030800529) (lf 9076798002144061571222) (lf 69827243663423)) (node (node (lf 1253401) (lf 2031683) (lf 1253401) (lf 1253401)) (lf 68723570810925) (lf 69825364418639) (lf 3326235)) (node (lf 10805780625) (lf 127008023109831) (lf 1908841) (lf 3260747))) (node (node (node (lf 11208351879) (lf 83572547584016) (lf 11208351879) (lf 11208351879)) (lf 7315234853) (lf 1080987069898670224) (lf 811059)) (node (node (lf 10403094675) (lf 117659019165736) (lf 10403094675) (lf 10403094675)) (lf 33538661720085) (lf 1117012018962530456) (lf 17114800321)) (node (node (lf 7969714099905612644488) (lf 123159530176596) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1564735) (lf 17114587343) (lf 3457321)) (node (lf 1351717) (lf 1695949) (lf 893035) (lf 3490135))) (node (node (node (lf 40134926016521) (lf 13087473688) (lf 40134926016521) (lf 40134926016521)) (lf 3154436111) (lf 51132995624981) (lf 16712130775)) (node (node (lf 10182981044251920580612) (lf 12080472116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 170428463464470) (lf 9224371956933029675162) (lf 3195139)) (node (node (lf 846764701211852940) (lf 126458870415456) (lf 846764701211852940) (lf 846764701211852940)) (lf 1581217) (lf 15101304993) (lf 3473717)) (node (lf 2751782919) (lf 100344827939109294114897932) (lf 16175177933) (lf 3539297))))) (node (node (node (node (node (lf 155653) (lf 3408231) (lf 155653) (lf 155653)) (lf 88859811084653856798556166) (lf 14832738501) (lf 15906480301)) (node (node (lf 92918464454789) (lf 126454038577176) (lf 92918464454789) (lf 92918464454789)) (lf 11879702695) (lf 1531270608053633044) (lf 2040025)) (node (node (lf 14295408787) (lf 139650057355316) (lf 14295408787) (lf 14295408787)) (lf 12953493657) (lf 53332555767885) (lf 3326211)) (node (node (lf 990895282853150860) (lf 138553498501216) (lf 990895282853150860) (lf 990895282853150860)) (lf 811075) (lf 1892579) (lf 3424567))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (lf 11342766245) (lf 14966989007) (lf 140203773452495)) (node (node (lf 9731956871) (lf 589859) (lf 9731956871) (lf 9731956871)) (lf 11215841098488869093392) (lf 1540282755446358038) (lf 68726792364093)) (node (node (lf 5838659603) (lf 14227767363) (lf 5838659603) (lf 5838659603)) (lf 8254890043) (lf 14832804045) (lf 3277077)) (node (node (lf 158336117121040) (lf 16913465468) (lf 158336117121040) (lf 158336117121040)) (lf 1630279) (lf 13208364209916567142438) (lf 3227975))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1532079) (lf 62128917192781) (lf 13577312605488242360368)) (node (node (lf 7674638247921714299016) (lf 2031779) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3959857203) (lf 136903762043093) (lf 1720444884831944766)) (node (node (lf 1261021641035644936) (lf 17047249022) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12685107381) (lf 15101321435) (lf 3293473)) (node (lf 15101075617) (lf 1035941177349128326) (lf 16175145191) (lf 3457359))) (node (node (node (lf 7305658333200028598407) (lf 117657408552976) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11611185293) (lf 5704933395) (lf 2023635)) (node (node (lf 14161240211) (lf 16644374568) (lf 14161240211) (lf 14161240211)) (lf 1387141674136010772) (lf 6376087635) (lf 16980582593)) (node (node (lf 1269907) (lf 16644735060) (lf 1269907) (lf 1269907)) (lf 12953575599) (lf 53332689952801) (lf 3244331)) (node (lf 95119098552453) (lf 1794255) (lf 1958123) (lf 3244381)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539303) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 783718705347707014) (lf 15906480269) (lf 69826572574823)) (node (node (lf 756688309946753156) (lf 16644243480) (lf 756688309946753156) (lf 756688309946753156)) (lf 12819226791) (lf 117112149942421) (lf 8389615707)) (node (node (lf 117108257235077) (lf 14228652116) (lf 117108257235077) (lf 117108257235077)) (lf 12953395353) (lf 12839366271999406669900) (lf 3482023)) (node (node (lf 12819062927) (lf 16644882534) (lf 12819062927) (lf 12819062927)) (lf 1859779) (lf 129757943185604) (lf 3391803))) (node (node (node (lf 4630683653) (lf 3539313) (lf 4630683653) (lf 4630683653)) (lf 15637749925) (lf 16040714439) (lf 8855513644349823500462)) (node (node (lf 11745222791) (lf 14362001443) (lf 11745222791) (lf 11745222791)) (lf 132503030849681) (lf 122610110881991) (lf 1711436585126035516)) (node (node (lf 118207768879251) (lf 15033172035) (lf 118207768879251) (lf 118207768879251)) (lf 12819325107) (lf 1826911) (lf 3424537)) (node (lf 1843361) (lf 56630687899719) (lf 131407143297191) (lf 3424585))) (node (node (node (lf 2617434119) (lf 3359103) (lf 2617434119) (lf 2617434119)) (lf 1053944579064430754) (lf 62128917192721) (lf 16175177937)) (node (node (lf 1204243) (lf 17046986878) (lf 1204243) (lf 1204243)) (lf 12550840499) (lf 136903762043033) (lf 17114783983)) (node (node (lf 10805780631) (lf 15435874376) (lf 10805780631) (lf 10805780631)) (lf 139101174472885) (lf 15101321423) (lf 3309861)) (node (lf 319523) (lf 57729259970569) (lf 132506789404841) (lf 3473749))) (node (node (node (lf 40134925950983) (lf 139647641436176) (lf 40134925950983) (lf 40134925950983)) (lf 15906218125) (lf 14698586323) (lf 2056371)) (node (node (lf 46730922074131) (lf 12080144436) (lf 46730922074131) (lf 46730922074131)) (lf 12685058213) (lf 14832853203) (lf 16712081601)) (node (node (lf 14698111123) (lf 126458199326806) (lf 14698111123) (lf 14698111123)) (lf 1144019871287689390) (lf 1585320401457348640) (lf 3457327)) (node (lf 12148121765) (lf 1679437) (lf 68727060930637) (lf 3318163)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (lf 22542605918217) (lf 6376005711) (lf 69826572574767)) (node (node (lf 11611021453) (lf 11275624488) (lf 11611021453) (lf 11611021453)) (lf 16040583343) (lf 990910679573217428) (lf 16980599003)) (node (node (lf 117110136283269) (lf 1572971) (lf 117110136283269) (lf 117110136283269)) (lf 105565197238424) (lf 139103053766869) (lf 3211535)) (node (node (lf 999887088542466190) (lf 2031723) (lf 999887088542466190) (lf 999887088542466190)) (lf 46734143692805) (lf 129757942939812) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3506547) (lf 11074084997) (lf 11074084997)) (lf 483373) (lf 8781650092566125265038) (lf 62129856946225)) (node (node (lf 1187857) (lf 15435874339) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 122609976533143) (lf 16980484285)) (node (node (lf 14429642899) (lf 1597547) (lf 14429642899) (lf 14429642899)) (lf 9224227824150620029082) (lf 69825498701911) (lf 3162395)) (node (lf 12953329809) (lf 56630687883271) (lf 9076843046387410583718) (lf 3162443))) (node (node (node (lf 11208302727) (lf 3473791) (lf 11208302727) (lf 11208302727)) (lf 7315267629) (lf 132505178579089) (lf 1007699)) (node (node (lf 5570224147) (lf 13087604776) (lf 5570224147) (lf 5570224147)) (lf 1482805) (lf 136904298930329) (lf 17114833089)) (node (node (lf 14563877013) (lf 16912449608) (lf 14563877013) (lf 14563877013)) (lf 16980091061) (lf 140202699579599) (lf 3375401)) (node (lf 1368227) (lf 12101532530700077023240) (lf 16712016041) (lf 3408215))) (node (node (node (lf 40134925950981) (lf 98966247473176) (lf 40134925950981) (lf 40134925950981)) (lf 4228259887) (lf 14698569875) (lf 1126035161941164210)) (node (node (lf 46732801155093) (lf 117659824472116) (lf 46732801155093) (lf 46732801155093)) (lf 4228276247) (lf 14967070875) (lf 1144052859925168320)) (node (node (lf 14832328845) (lf 16644751446) (lf 14832328845) (lf 14832328845)) (lf 12953575601) (lf 123710025212121) (lf 3375413)) (node (lf 1368103) (lf 6241755205) (lf 13429734148749316948012) (lf 3473761)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (lf 10920940892388331929636) (lf 7449862223) (lf 110621361574202983892762670)) (node (node (lf 13758734477) (lf 1573027) (lf 13758734477) (lf 13758734477)) (lf 26941189333009) (lf 1761367) (lf 16846119099)) (node (node (lf 47830433718291) (lf 16913006716) (lf 47830433718291) (lf 47830433718291)) (lf 136352328122520) (lf 139103322218709) (lf 3358995)) (node (node (lf 999903581216882830) (lf 17047576702) (lf 999903581216882830) (lf 999903581216882830)) (lf 117111747289221) (lf 61029808136231) (lf 3227973))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 1417379) (lf 62128917192783) (lf 13577312605488510992464)) (node (node (lf 97316511015053) (lf 1925283) (lf 97316511015053) (lf 97316511015053)) (lf 132504104607889) (lf 9076770979996205891734) (lf 69827243532351)) (node (node (lf 18143619768341) (lf 2031811) (lf 18143619768341) (lf 18143619768341)) (lf 1423171021246464044) (lf 12913153249393756520526) (lf 3178785)) (node (lf 12953329817) (lf 118211393151111) (lf 62129454243913) (lf 3293515))) (node (node (node (lf 13355835527) (lf 92368640737296) (lf 13355835527) (lf 13355835527)) (lf 7315365933) (lf 1080987069898653840) (lf 679987)) (node (node (lf 12013707411) (lf 123156577386536) (lf 12013707411) (lf 12013707411)) (lf 1387141674136125476) (lf 1117015867454570648) (lf 17114734785)) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (lf 8523341883) (lf 9371954918371161194702) (lf 3506473)) (node (lf 29140078370853) (lf 1679555) (lf 909419) (lf 3539287))) (node (node (node (lf 40134926082057) (lf 10201137176) (lf 40134926082057) (lf 40134926082057)) (lf 7449468967) (lf 46734814781461) (lf 17114783975)) (node (node (lf 10182981059645083369476) (lf 15772057652) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 170427658059798) (lf 1810525) (lf 3227907)) (node (node (lf 990879889287708812) (lf 15033262176) (lf 990879889287708812) (lf 990879889287708812)) (lf 1597507) (lf 15101272273) (lf 3506485)) (node (lf 6912548903) (lf 14027432133) (lf 16175177901) (lf 3228003))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 127005338443943) (lf 15906480325) (lf 139104127393965)) (node (node (lf 756683911430455428) (lf 10201423896) (lf 756683911430455428) (lf 756683911430455428)) (lf 12819243183) (lf 1531274456545656852) (lf 16712016089)) (node (node (lf 117110136283283) (lf 1572931) (lf 117110136283283) (lf 117110136283283)) (lf 16711688373) (lf 68725987057749) (lf 3350935)) (node (node (lf 14966595739) (lf 139653010145376) (lf 14966595739) (lf 14966595739)) (lf 1614019) (lf 15906709669) (lf 3473719))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (lf 11879653543) (lf 16040730831) (lf 140203773452463)) (node (node (lf 113809185431687) (lf 1335368) (lf 113809185431687) (lf 113809185431687)) (lf 11216124826914795126800) (lf 1540278906820018198) (lf 1711436586065690716)) (node (node (lf 5838659591) (lf 14228676692) (lf 5838659591) (lf 5838659591)) (lf 94905178124558541550665754) (lf 16980353237) (lf 3277079)) (node (node (lf 1319065) (lf 17047683198) (lf 1319065) (lf 1319065)) (lf 47834058006599) (lf 131407277777095) (lf 3342663))) (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (lf 1925295) (lf 62128917192777) (lf 13577312604388730732592)) (node (node (lf 7674638256168252850316) (lf 16912449571) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3557187603) (lf 119311441764505) (lf 1720444884026638398)) (node (node (lf 1261025489527685128) (lf 14227767368) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 139100906021045) (lf 123710025162959) (lf 3326241)) (node (lf 123708011454617) (lf 44535120453701) (lf 16712016103) (lf 3375445))) (node (node (node (lf 1122313) (lf 123154966773776) (lf 1122313) (lf 1122313)) (lf 15906218149) (lf 6107619411) (lf 2023603)) (node (node (lf 7748434236364146507923) (lf 138549740404776) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12685058227) (lf 6376087579) (lf 16980517057)) (node (node (lf 1532059) (lf 138552693194836) (lf 1532059) (lf 1532059)) (lf 17114341567) (lf 53332555735073) (lf 3260715)) (node (lf 11611218085) (lf 1925327) (lf 1925347) (lf 3277149)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (lf 1035923583015338118) (lf 8707854109071898083468) (lf 62129856897103)) (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 11745419407) (lf 121510599237829) (lf 8389615675)) (node (node (lf 12147925125) (lf 14362869846) (lf 12147925125) (lf 12147925125)) (lf 16711688361) (lf 12839492372788973043788) (lf 3514795)) (node (node (lf 14966546575) (lf 138553901154406) (lf 14966546575) (lf 14966546575)) (lf 1613893) (lf 129757943185572) (lf 3178813))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (lf 128104447385737) (lf 13893165199) (lf 9372026984762365821102)) (node (node (lf 13892706439) (lf 14362632278) (lf 13892706439) (lf 13892706439)) (lf 97318390276241) (lf 119311441649815) (lf 16980599021)) (node (node (lf 10268893319) (lf 15033983072) (lf 10268893319) (lf 10268893319)) (lf 12819325083) (lf 53332690034775) (lf 3473689)) (node (lf 10805780625) (lf 47833655336967) (lf 9076870068535266394310) (lf 3457353))) (node (node (node (lf 4764917767) (lf 3383707) (lf 4764917767) (lf 4764917767)) (lf 1417261) (lf 123709085573265) (lf 16175145169)) (node (node (lf 1543675923) (lf 98967321215016) (lf 1543675923) (lf 1543675923)) (lf 12148170899) (lf 136904298930389) (lf 17114718431)) (node (node (lf 10268893321) (lf 876616) (lf 10268893321) (lf 10268893321)) (lf 12953559213) (lf 140202699612375) (lf 3211559)) (node (lf 417827) (lf 12101532530700077023300) (lf 136904835915945) (lf 3490133))) (node (node (node (lf 40133315338245) (lf 10200834072) (lf 40133315338245) (lf 40133315338245)) (lf 8707709976289488437388) (lf 14295916691) (lf 1859795)) (node (node (lf 46732801122323) (lf 13087703092) (lf 46732801122323) (lf 46732801122323)) (lf 12148056213) (lf 16846135515) (lf 16711950529)) (node (node (lf 10805797013) (lf 14362173526) (lf 10805797013) (lf 10805797013)) (lf 12953575613) (lf 12986944728738600452128) (lf 3178801)) (node (lf 11611185285) (lf 5436448837) (lf 68727060930605) (lf 3375457)))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1204359) (lf 1204359)) (lf 57727112241161) (lf 6375989319) (lf 69826438291535)) (node (node (lf 13758505101) (lf 12080021539) (lf 13758505101) (lf 13758505101)) (lf 16040452239) (lf 972894631594852500) (lf 16980598971)) (node (node (lf 7822230218758660702340) (lf 1925312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 136352328220840) (lf 14832853205) (lf 3440913)) (node (node (lf 999903581619568790) (lf 2031851) (lf 999903581619568790) (lf 999903581619568790)) (lf 11953832472922519257092) (lf 1892455) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 483375) (lf 1712209) (lf 62129856913489)) (node (node (lf 26939175854089) (lf 15436374118) (lf 26939175854089) (lf 26939175854089)) (lf 106114751733905) (lf 9076798002144061571270) (lf 1139548160517701820)) (node (node (lf 14429642887) (lf 16107044931) (lf 14429642887) (lf 14429642887)) (lf 1548349) (lf 69825498701903) (lf 3244315)) (node (lf 15100813457) (lf 98531217785703672605851654) (lf 9076870068535266164902) (lf 3195211))) (node (node (node (lf 13355786375) (lf 3506559) (lf 13355786375) (lf 13355786375)) (lf 4094009381) (lf 1080987069898670284) (lf 1007667)) (node (node (lf 82814444134824463330082835) (lf 11274879016) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 33538661834773) (lf 1117015867454570708) (lf 17114800369)) (node (node (lf 14563942553) (lf 17046683720) (lf 14563942553) (lf 14563942553)) (lf 16980091053) (lf 14967038159) (lf 3408169)) (node (lf 1466531) (lf 12101532530700077006856) (lf 136905372803241) (lf 3424599))) (node (node (node (lf 22541666230281) (lf 12886147096) (lf 22541666230281) (lf 22541666230281)) (lf 7449485359) (lf 8043744303020015894674) (lf 17114800375)) (node (node (lf 46732801122309) (lf 123157382692916) (lf 46732801122309) (lf 46732801122309)) (lf 4228177943) (lf 14698569883) (lf 3162371)) (node (node (lf 14832607387) (lf 138552827412566) (lf 14832607387) (lf 14832607387)) (lf 1581245) (lf 123710025179345) (lf 3391797)) (node (lf 3154452519) (lf 7315497029) (lf 13429788191944845393964) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (lf 10920940888539839889416) (lf 7449731087) (lf 140203907735783)) (node (node (lf 918828891648401540) (lf 548899) (lf 918828891648401540) (lf 918828891648401540)) (lf 62125695688745) (lf 47834326425623) (lf 9372081034554964132026)) (node (node (lf 1677910023) (lf 17047224446) (lf 1677910023) (lf 1677910023)) (lf 1531963) (lf 15101305045) (lf 3522835)) (node (node (lf 1318945) (lf 16644964464) (lf 1318945) (lf 1318945)) (lf 13758931077) (lf 13208364209916567371846) (lf 3342661))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 53331750412305) (lf 13577312605488510992432)) (node (node (lf 114910844559503) (lf 16107044899) (lf 114910844559503) (lf 114910844559503)) (lf 8855301943827497320616) (lf 9076798002144061472918) (lf 69826438225983)) (node (node (lf 13745439023113) (lf 16912449603) (lf 13745439023113) (lf 13745439023113)) (lf 1423205656064114732) (lf 12913288357932669026382) (lf 3211553)) (node (lf 15100813465) (lf 127007486173319) (lf 62129454243881) (lf 3342667))) (node (node (node (lf 11208417415) (lf 12886081552) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 1728595) (lf 1666398938913718322)) (node (node (lf 10403111059) (lf 126455112319016) (lf 10403111059) (lf 10403111059)) (lf 1387141674136125460) (lf 1117015867454554264) (lf 17114603713)) (node (node (lf 155035032051730) (lf 14227955796) (lf 155035032051730) (lf 155035032051730)) (lf 8523341871) (lf 1843297) (lf 3522857)) (node (lf 29139809902597) (lf 1794253) (lf 876643) (lf 3391835))) (node (node (node (lf 84122371432583) (lf 116558433779736) (lf 84122371432583) (lf 84122371432583)) (lf 4228243471) (lf 51132995510293) (lf 17114783959)) (node (node (lf 10268876947) (lf 131953475846196) (lf 10268876947) (lf 10268876947)) (lf 170428463366166) (lf 53332555817045) (lf 3252619)) (node (node (lf 990895282853200020) (lf 15772418144) (lf 990895282853200020) (lf 990895282853200020)) (lf 565315) (lf 8302034753247350751392) (lf 3522869)) (node (lf 56627600613383) (lf 14832771277) (lf 132507057627309) (lf 3309923))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (lf 127004935774343) (lf 13758931085) (lf 9298240007368015970476)) (node (node (lf 756688309476966532) (lf 15771828248) (lf 756688309476966532) (lf 756688309476966532)) (lf 11879702671) (lf 119311307530437) (lf 2056315)) (node (node (lf 10268876933) (lf 1597632) (lf 10268876933) (lf 10268876933)) (lf 16711590057) (lf 68725987057741) (lf 3416479)) (node (node (lf 10805764239) (lf 15435915366) (lf 10805764239) (lf 10805764239)) (lf 1630403) (lf 15637979301) (lf 3506487))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (lf 11879653541) (lf 14027448463) (lf 131407143362735)) (node (node (lf 11745239183) (lf 14227767331) (lf 11745239183) (lf 11745239183)) (lf 97318524493969) (lf 1540282755446259734) (lf 1711436586065690684)) (node (node (lf 10256777027746147745798) (lf 14362001475) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12819341499) (lf 16980353229) (lf 3375385)) (node (node (lf 1319057) (lf 139654889193596) (lf 1319057) (lf 1319057)) (lf 56630151028807) (lf 128108608413863) (lf 3375433))) (node (node (node (lf 2617319431) (lf 3506557) (lf 2617319431) (lf 2617319431)) (lf 1532067) (lf 53331750363153) (lf 16175194349)) (node (node (lf 7674638256168252850312) (lf 16912769148) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 483379) (lf 136904298930391) (lf 17114816751)) (node (node (lf 1261025489527668744) (lf 14362001480) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16980091067) (lf 140202833862871) (lf 3178789)) (node (lf 123708011454609) (lf 40136939708425) (lf 15638257833) (lf 3391829))) (node (node (node (lf 22541666164743) (lf 16644177936) (lf 22541666164743) (lf 22541666164743)) (lf 12684992653) (lf 5839151123) (lf 2056419)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 12148170917) (lf 104576584825608357357961242) (lf 16980385985)) (node (node (lf 1794203) (lf 139652204838996) (lf 1794203) (lf 1794203)) (lf 17114325179) (lf 1585320401457348688) (lf 3309867)) (node (lf 12148088997) (lf 1794243) (lf 2056427) (lf 3342685)))) (node (node (node (node (lf 1204357) (lf 3195245) (lf 1204357) (lf 1204357)) (lf 1384489) (lf 1695823) (lf 62129856897071)) (node (node (lf 9731940485) (lf 139648178307096) (lf 9731940485) (lf 9731940485)) (lf 16040452263) (lf 119311307415701) (lf 8523833435)) (node (node (lf 14295408773) (lf 15033958496) (lf 14295408773) (lf 14295408773)) (lf 16711688345) (lf 123709890978005) (lf 3547567)) (node (node (lf 12819030159) (lf 139653412798566) (lf 12819030159) (lf 12819030159)) (lf 46734412161093) (lf 127558517031076) (lf 3277117))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (lf 15637749897) (lf 16040845519) (lf 9372022478413690945710)) (node (node (lf 13892968591) (lf 15033172003) (lf 13892968591) (lf 13892968591)) (lf 106114751766673) (lf 122609976631495) (lf 16980599005)) (node (node (lf 14429659287) (lf 15435874371) (lf 14429659287) (lf 14429659287)) (lf 12550824091) (lf 69825498701915) (lf 3490073)) (node (lf 12953329817) (lf 56629748359175) (lf 9076870068535266394278) (lf 3490121))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (lf 3288703013) (lf 132505178595473) (lf 8892402629997261095088)) (node (node (lf 1812111379) (lf 12886278184) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 123709622493337) (lf 9408965512754617893054)) (node (node (lf 14563877015) (lf 16107044936) (lf 14563877015) (lf 14563877015)) (lf 16980123837) (lf 14967070935) (lf 3227943)) (node (lf 811043) (lf 12101424440460528091144) (lf 16712081641) (lf 3539285))) (node (node (node (lf 22541666164741) (lf 10939990040) (lf 22541666164741) (lf 22541666164741)) (lf 1433647) (lf 14698602707) (lf 1859763)) (node (node (lf 29138736029701) (lf 12080185396) (lf 29138736029701) (lf 29138736029701)) (lf 846776247694688404) (lf 14832853147) (lf 16175079617)) (node (node (lf 10403094669) (lf 15772336214) (lf 10403094669) (lf 10403094669)) (lf 12953575601) (lf 1585320401457250336) (lf 3211569)) (node (lf 12148056197) (lf 6241787981) (lf 62129722466349) (lf 3408225)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (lf 26940786647049) (lf 7449731143) (lf 69826438291503)) (node (node (lf 11610988677) (lf 12080930868) (lf 11610988677) (lf 11610988677)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 17114816731)) (node (node (lf 1237015) (lf 16107700336) (lf 1237015) (lf 1237015)) (lf 136352328220824) (lf 16980353243) (lf 3457297)) (node (node (lf 999903581619568782) (lf 16912449643) (lf 999903581619568782) (lf 999903581619568782)) (lf 11953868503918561476612) (lf 57731273252903) (lf 3547567))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 10994736881380318609442) (lf 53331750412361) (lf 62129856716849)) (node (node (lf 82209907429028706310520840) (lf 876579) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 132504104607913) (lf 8191327264458147414166) (lf 2089087)) (node (node (lf 963853893275631750) (lf 16107724912) (lf 963853893275631750) (lf 963853893275631750)) (lf 68723570860085) (lf 69825364451415) (lf 3293467)) (node (lf 15101075617) (lf 98531217821735768159698950) (lf 9076870067985174806694) (lf 3244363))) (node (node (node (lf 10134610055) (lf 3539327) (lf 10134610055) (lf 10134610055)) (lf 3020201997) (lf 1080978823360118928) (lf 811091)) (node (node (lf 10134659219) (lf 116559507521576) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 1008925627905638552) (lf 17114800353)) (node (node (lf 14563877001) (lf 117661971955796) (lf 14563877001) (lf 14563877001)) (lf 9298023808194401697964) (lf 17114587351) (lf 3424553)) (node (lf 1859747) (lf 12175328519692063703106) (lf 1117024664621465768) (lf 3473751))) (node (node (node (lf 40133852274697) (lf 10201096216) (lf 40133852274697) (lf 40133852274697)) (lf 4228243495) (lf 1744981) (lf 16712130791)) (node (node (lf 10182836929063844724740) (lf 126455917625396) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 170428463464486) (lf 16846119067) (lf 3187075)) (node (node (lf 14832607393) (lf 139652339056726) (lf 14832607393) (lf 14832607393)) (lf 1581233) (lf 123709890961617) (lf 3424565)) (node (lf 56628003282983) (lf 7315628109) (lf 16980517101) (lf 3514795)))) (node (node (node (node (lf 873787397950718084) (lf 3375473) (lf 873787397950718084) (lf 873787397950718084)) (lf 10920940892388331929608) (lf 100949364644900102929432590) (lf 132507192058063)) (node (node (lf 1215997189231337478) (lf 1335363) (lf 1215997189231337478) (lf 1215997189231337478)) (lf 62125695672361) (lf 52232641372183) (lf 2072701)) (node (node (lf 47830433718279) (lf 589891) (lf 47830433718279) (lf 47830433718279)) (lf 4228358203) (lf 15101305037) (lf 3178773)) (node (node (lf 53328528744465) (lf 138554572243056) (lf 53328528744465) (lf 53328528744465)) (lf 14295801989) (lf 13208364209916567371814) (lf 3162439))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 53331750395977) (lf 111225344864161882050265136)) (node (node (lf 6493974569610265067656) (lf 16107462768) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 9076798001593970114710) (lf 1720444884832075870)) (node (node (lf 18143619751945) (lf 16913031292) (lf 18143619751945) (lf 18143619751945)) (lf 1423205656064065580) (lf 12913288357382577635406) (lf 3244321)) (node (lf 12953329809) (lf 127008023044231) (lf 57731273269289) (lf 3457357))) (node (node (node (lf 13355901063) (lf 9664266256) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 5839167571) (lf 2056439)) (node (node (lf 12013723795) (lf 11275165736) (lf 12013723795) (lf 12013723795)) (lf 1387137825643986964) (lf 1794139) (lf 16980582641)) (node (node (lf 155037179535378) (lf 15772319828) (lf 155037179535378) (lf 155037179535378)) (lf 1432213954964701230) (lf 53332690051153) (lf 3162411)) (node (lf 10773096719422698307588) (lf 1925325) (lf 1007723) (lf 3440987))) (node (node (node (lf 92918464454791) (lf 117657945423896) (lf 92918464454791) (lf 92918464454791)) (lf 7449600047) (lf 1531274456545771588) (lf 16577781975)) (node (node (lf 117108257235091) (lf 16644472884) (lf 117108257235091) (lf 117108257235091)) (lf 1396149972701069334) (lf 68725987057755) (lf 3260675)) (node (node (lf 990895282853200012) (lf 131956428636256) (lf 990895282853200012) (lf 990895282853200012)) (lf 581699) (lf 1859683) (lf 3359031)) (node (lf 6912598055) (lf 15906513101) (lf 16980484301) (lf 3342691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ad24d4c3ab0941 0x20400f49ab8a4a 0x20dc3f849ad80fa 0x15ac4d8c72b135f) (w 0x3cc28281411367 0x26de34486c2936b 0x5e24dcc45f0945 0x11fa4ddc26104c6)) (q (w 0x1b0a4dec6a50ca6 0x101c04e49bf8ca6 0x270e07982dc9383 0x154c25a49c58582) (w 0x21343e849c78cfa 0x129c4e5c7a71393 0x168432c82fa939b 0x1c2c38688070f0e))) (q (q (w 0x7ec25387d70fb2 0x1dfa4e7c3ab0b7e 0x274e39389d1909a 0xb040a089d585f2) (w 0x20fa4ecc0f313af 0x27763f789db9082 0x27862b589df8d4a 0x278e20384030301)) (q (w 0x2796033806f0015 0x8dc1ae81f505ed 0x1bf43a3876303be 0x2c37a86fb0dee) (w 0x27a614a80b093cf 0x1b024f5c1210281 0x272439349ed8c16 0x1b0c32a82f893df)))) (q (q (q (w 0x1c34428878713e3 0x27ce3ea87d90e12 0x7a4fac65b0945 0x1244249803f0206) (w 0x27e6334849293ef 0x12024fdc2c105f1 0x19f425c49fd88be 0x213442549ff825e)) (q (w 0x7a501c83d1403 0x12f2502c129025a 0x208225bc4b70cc6 0x18ec35284bd93b6) (w 0x246418888ce940f 0x1b8c370890e9413 0x260c376891a9417 0x92a507ca0b141b))) (q (q (w 0x2512508c36106c6 0x284e43d895109a2 0x28563e8884d0f89 0x285e4c081b71231) (w 0x246a50cc30f1411 0x247250dc6d90da2 0x287650d89a70dc6 0x1c4c50fc83b0f69)) (q (w 0x1c00080a107ae 0x286418588e2800f 0x21343f640a19412 0x15bc504c84b0617) (w 0x1c44416865c9443 0x288e2f4863e905b 0x2462512c8370eed 0x268c4d28a278da6))))) (q (q (q (q (w 0x209c3eb4a29943a 0x27443b94a2b900e 0x28be42087c6945b 0x174c48c4a318fde) (w 0xc2c3e84a33919e 0x28de3fb87f4946b 0x28e6383877505bd 0x21c443a830d1115)) (q (w 0x20dc3e44a3b8142 0x28fe32986be947b 0x6940c84a418942 0x9f413c82f69487) (w 0x9f60d2819284f3 0x25da522c2c105bd 0x207a523c6750cf2 0x292e4008a49909a))) (q (q (w 0x15ba526c8411041 0x1fac3dd4a4f8fda 0x294611b83d70ece 0x2902529c105003d) (w 0x1da220cc419083a 0x124a20ec2370e0a 0x155c4ff476988d2 0x2906292849293ff)) (q (w 0x295628a852307d1 0x7a52bc8410ee9 0x1dea49dc8c31276 0xb7c52cc7cd0fee) (w 0x28c42b84a5b8906 0x1fdc3e64a5d890a 0x2986282888c94bf 0x298e0de81bb121d)))) (q (q (q (w 0x2002532c549096d 0x1a3c3614a67909a 0x29ae0f9806294d3 0x8da536c51707d1) (w 0x292442547678ece 0x13a420183e89097 0x11cc0b584f89493 0x29be4df84a288e7)) (q (w 0x4bc45689291409 0x82c12182d094e3 0x29ce0e9830d060a 0x210a53ac39f003d) (w 0x29544fb4a77944a 0x29e653b86a894ab 0x7a529c11314a5 0x163253dc10b01fe))) (q (q (w 0xe7c24a4a7d8bd2 0x1254524849294ff 0x1a7253dca7b1493 0x91412184f10d92) (w 0x7c0898a7e8d93 0x29fe23483870266 0x29ee2348a7b0971 0x155c4ff86690d9d)) (q (w 0x2a0e1ff858a9503 0x2a1e22a8a8587f6 0x124c16886af0ce5 0x11a453d81490256) (w 0x41c07e801e94f7 0x242c36c89669513 0x1dd442087549517 0x13ce279855a951b)))))) (q (q (q (q (q (w 0x2a3e0cc81910852 0x2a4633986af0925 0x2122549c69b0ce5 0x196c16e4a958e1e) (w 0x2a661078a3a952f 0x18641eb8a1f1029 0x11b409b81989537 0x76410d4a9d93ee)) (q (w 0x1a9435f8a7d0c66 0x1c3441f875b10aa 0x159c3f787f51082 0x21fc2998a9d09f6) (w 0x1a241c383b90852 0x2a7e2348a54953b 0x1840e983870782 0x11142e08a9c9543))) (q (q (w 0xdc4447888d1112 0x1b6437186eb06f2 0x1840f981d30626 0x10b42d3887b0b52) (w 0x2a7610788871542 0x2a8e3d3838d0799 0x1f5254eca9d1475 0x2a9e4288aa5906e)) (q (w 0xc1443a4aa98942 0x1eaa54eca9d1557 0x2abe3f88aad906e 0x2ace2b78ab187a6) (w 0x29f43c48a950d4d 0x214441b878294fb 0x1b0c54ac2f70f07 0x1c243d583d2956b)))) (q (q (q (w 0x2ade42c87f100f2 0x1bea55cc07910b1 0x2c3b18abb906a 0x17a41c6858a957b) (w 0x1bdc3cc8396957f 0x181a560c3d70f66 0x2b0e2c5858f04ca 0x19ca0b4c1690301)) (q (w 0x20dc3ab4ac58d3a 0x86c564c823158f 0x2c55d87b68437 0x277c2b34abb87ae) (w 0x2b2e0b1819a93bf 0x15c4566c9dd0d51 0x1c443bf82fa959f 0x2b4e1cf8ac295a3))) (q (q (w 0x1eda56ac2c105b5 0x1a0c54e4ad7906a 0x2b6629984a0953b 0x1a9256dc5e90b15) (w 0x20f456ec47f157e 0x12843e887110f8a 0x141422f85330d12 0x1f1c42087a895bf)) (q (w 0x223c36c887495c3 0x21f44468adf15c7 0x1b8c43a4adf8746 0x16a42d38adf15cb) (w 0x97c2c64adf953a 0x2ba60b384f895cf 0x2bae0b3851709f1 0x19ca576c5ff0b19))))) (q (q (q (q (w 0x7c12582cf0d2a 0x162c2c6839d03ca 0xb0417b4aef8bfe 0xd1c1aa824a95e3) (w 0x29b62938a6c868f 0x7c302803f0819 0x59406c83e90496 0xd1c0c1817f02ce)) (q (w 0x1a4c239460594da 0x25404783e9003e 0x9b2239ca6d0c0a 0x364125801f007a) (w 0x1ad40c1817f0d2a 0x11541ff8401017a 0xa34058834708e6 0xdaa05eca6d03a6))) (q (q (w 0xcb60cc8193065a 0x19ca1b5c7050e05 0x8f437982d10d2e 0x21d2239c607061a) (w 0x3c23946058dd6 0xfa4561846f0742 0x88c2c74473860e 0x15741c38473080a)) (q (w 0x88c2c6447383a6 0x221c302870388e6 0xee42d485a70cee 0x82a382ca9d10fe) (w 0x2bd60308af383a6 0x29cc33984f70d39 0x65c0cc80dd0962 0x28dc2b34af780c2)))) (q (q (q (w 0x2adc2b84af990aa 0x1b6457b819d0366 0x90c146828b10ea 0x221c2d486770746) (w 0x21f4446850510fe 0x22242e08445153a 0x2b9438288710c0a 0x1840e9820b15be)) (q (w 0x2ade56f8ae50e0a 0x1f6256fc9c91079 0x2bf63c38afb8fee 0x2bfe37b87990729) (w 0x4da580c3d70f66 0x2adc43d4b0381ba 0x223c34486a4956f 0x21d41c686d915b6))) (q (q (w 0x1c1443885c1079a 0x16a42d383a3111a 0x10a41c383c10936 0x1fbc383883f00c2) (w 0x159c3f887090f56 0x14ac3028889088a 0x181643d8ae5156e 0x25400f810d0305)) (q (w 0x153c0c883e902c6 0x1414572888c8e0b 0x181654e887d0c0a 0x1a9254ec6930ce5) (w 0xe342c74ab795b6 0x2aae555887295b7 0xb7a582c6890d51 0x1dd42c78b0783b2))))))) (q (q (q (q (q (q (w 0x6a40cc4b098e0e 0x2c364ee85709617 0x1a92587c3870781 0x12043e487091086) (w 0x2c4e22f84a09623 0x27f258ac4450ae1 0x2b342b54b1781e6 0x2c6e21483c09633)) (q (w 0x89614182250415 0x243258ec6990495 0x6745474b1f861a 0x2c8e57e82fa9643) (w 0x2c9609082c1094e 0x15745904b278a66 0x2ca63fb87ae9643 0x87c1e98b2b8eb6))) (q (q (w 0x2c944744b2d888a 0x2cc6186890a965f 0x15ba398c70f0e61 0xc344744b338896) (w 0x2cde51e8842966b 0x17a41c686a5090a 0x120259cc58d0b1e 0x1f3459dc6a90ca6)) (q (w 0x1dec384870d1086 0x1bec00547778eee 0x76459c47cd8dfa 0x1c243e48480967b) (w 0x1aa416e88430cb6 0x29cc33947c98eee 0x121457083ce94e7 0x120450a8ad8967f)))) (q (q (q (w 0x196c2404b4188be 0x2d0e3ba87c705be 0x15c24d9c9b3028d 0xc1448e4b45833e) (w 0x6525a4c903168f 0x1d40a24b4b82ca 0x23bc1828908969b 0x2a4e2378a92969f)) (q (w 0x1a925a8c04103e1 0x20342f94b5387ea 0x2d561eb87b30dee 0x1d5a5abc0e70909) (w 0x1c3c3ae4757935e 0x1e224d7c21f0ebb 0x2d6617b87898e1e 0x2d6e2b88aaf079d))) (q (q (w 0x1b025aec2050495 0x17041e94b5f86b2 0x2d8e03d8b61888a 0x29125b2c16502fd) (w 0x1c3c3be4a4581e6 0x1df62228b3e8e1f 0x159a55ecabd046d 0x2cfe384852b0fe2)) (q (w 0x162c56184090305 0x7c4020803d0072 0xde41058239048a 0x88c34f81d30dd6) (w 0x2ce419a82230626 0x2d9e34480f30f92 0xf4c3d58b3f15ed 0x170403d8243051a))))) (q (q (q (q (w 0x23f4466820b088a 0x1bac1bc8371061a 0x2d9c47788fb11d2 0x1840e986770746) (w 0x1a7c30285a90b4e 0x1a9257bc5050d6e 0x90c1054b3f8bd2 0xb341ee86730d3a)) (q (w 0x10400f83a108e2 0x74c1c3858b0b1a 0xa0c0614b6780c2 0xc14105885d051a) (w 0x10d422380350076 0xe3420283cf0742 0x1840e983a3070e 0x1ea403d820f08ee))) (q (q (w 0x17a4352883f0e0e 0x66a5b4c6890a0a 0x1b2434e84f70266 0x82c121828d0516) (w 0x19cc35b869f03a6 0x7bc00f8471059a 0x13de0e986770b1e 0x1bac4848b69119d)) (q (w 0x101410582390c0e 0xe1c2f0830709ee 0x16a42d3806103a6 0x13de57b869f0c0a) (w 0x79c1d083df16cd 0x13dc2c5858d0082 0x19dc1c386b715ee 0x1a7c23b85a90b4e)))) (q (q (q (w 0x2bde557857089ef 0x1ec222819f16b5 0x2424467891710ba 0x92c14682830186) (w 0x2d9c34c86d90daa 0xf7c1fd84070ce6 0xe840438471059a 0x1040f381eb003e)) (q (w 0xe1c2c5858d071a 0xf7e03081d30746 0x245c42e84451689 0xa3414180c31212) (w 0x181c125840b07fe 0x74c36c86d50d32 0x1bac48e4b458bc2 0x1ec5b08b5b9342))) (q (q (w 0x1fbc5a2895511ce 0x1a9441f87070f52 0x11c416686730d0e 0x7ac0f7801f010e) (w 0x1840e983a3070e 0x24725a2c5e90d3e 0x181c3758b678daa 0x163c202820b0472)) (q (w 0xf7c2f08307168a 0xf7e34f806103a6 0x1c1c2c781d91685 0x2d843be87a9071a) (w 0x3cc48e86eb1342 0x2554473890300f6 0x3cc5a1477d8a0a 0x12140ec8ada9687)))))) (q (q (q (q (q (w 0x2d1607987c71686 0x1c1c3d48b61122d 0x141403d88e9168a 0x19543bb82dc96d3) (w 0x233c5b4890896d7 0x1df63be86d90daa 0x11ce23b84730b19 0x11c434c82cf0ce5)) (q (w 0x7a40f2801f0496 0x15741c386f308e6 0x2d9c48a806103a6 0xcd40b444738d3e) (w 0x102c355824b003e 0x17a413281e90812 0x1a7c2c5858f1586 0xe8c239877c82d3))) (q (q (w 0xf7c3be8205061a 0x169c33b83a309ee 0xee423b86050b52 0x11141e643df8a0a) (w 0x13de3b1823688e7 0xf5a34cc65905ed 0xd0c12547638f6e 0x194c354477d86a2)) (q (w 0x1c1c3e3883f08fe 0x2096413882496d3 0x15445744b6d8fe6 0x21043944ae98d2e) (w 0x1d7410e4b6f8eea 0x1ec2e08b610f62 0x2dc648488cf122e 0x76437186df0446)))) (q (q (q (w 0x2dce30283a303e6 0xb7a5bac033010d 0x1b7c48b4b7781e6 0x14ac34184b896f3) (w 0x2de25bdc6710ade 0x2b6c1e74b7d861a 0xcb256dc909088a 0x67448a80bd817a)) (q (w 0x209c3d64b7f8aba 0x2b6c5c1c72d1703 0x69c05e4adb828e 0x38607082d0817b) (w 0x92a5c2c09304d9 0x180427c8673065e 0x16341f486b10d5a 0xe1c2c685e115de))) (q (q (w 0x1dc05e885c95df 0x245447480f315b6 0x2dfc2ae83a31212 0xe1c03086b70c62) (w 0x1840e98aef0962 0x8141dc85a90b4e 0x17842a783e8817b 0xc1c05e858d15da)) (q (w 0x2dcc1dc85a9070e 0x2df433b85a7061a 0x2f630283df143a 0xbba577c08f0305) (w 0x514073811716f6 0xafc1774adb95b6 0x45c00f82fb021a 0x6740cb819901ba))))) (q (q (q (q (w 0xe8c1c3835315b6 0x4741ad89e695b7 0x7740a182f70232 0x2b6c47480f30582) (w 0x1cb43ad821f053e 0x1c2c386877f0fe2 0x1eb43d787110e12 0x1ec5b087a70f56)) (q (w 0x244c4678b710b82 0x18c41d18899120a 0x82c146828b088a 0x1c2e0f9806103a6) (w 0x1c1256dc6010d69 0x21740ce831306a6 0x14ac25982a10ade 0xa2c385821f14da))) (q (q (w 0x74c1c3820b051a 0x2454222806103e6 0x1eac38487f10b82 0x2d843d7870d0eb6) (w 0x19dc1d188cf00f6 0x28741dc85a90b4e 0x2f45b9860507be 0x1ec03b885a817b)) (q (w 0x2f637180bc8e0b 0x1c2e0a389b10ae1 0x2422536c6010b19 0x2f605e8b738dc6) (w 0x279a5a2c8411689 0x1b8c5bc4b7b83ba 0x28bc39440bd817a 0x2dfe281847e96fb)))) (q (q (q (w 0x2a5c3c3070415 0x246a37bc6f70dea 0x2e2e4cf8b898dd6 0x2dea5c6c1630329) (w 0xd6c08c811d04aa 0xbdc17d89c5148a 0x1c44383877f0eea 0x2d8416087a70f52)) (q (w 0xc14472890100f6 0x254c0f983a3061a 0x2e2c49e88c5132e 0xf7c05e891b143a) (w 0xc1448d40bd8c0a 0x2e3e4e4877287bf 0x1cb43acc8270eb1 0x2c57f86f49723))) (q (q (w 0x27ac4f784a48deb 0x1f4a57fc45f0242 0x2bfc2528561168a 0x7cc1d18121164a) (w 0x25d422f85a90b4e 0xf7c48080f3017a 0x2c8c2524b458c0a 0x4845cac2c11727)) (q (w 0x2c762f38b1c972f 0x2b763e3883f15b9 0x2e662408b7d0281 0xbec1c68655156d) (w 0x1f1441e878708fe 0x1f443ec87110e1a 0x7cc22f8121094a 0xe8c28285a90b4e)))))))) (q (q (q (q (q (q (q (w 0x7240e68b769737 0x1c1c3c082fa973b 0x2cf45478b43022e 0x74c105828d0516) (w 0x1a24079806103e6 0x6a418689770582 0x169c2ae890d0db2 0x2f45cd85050b52)) (q (w 0xc144864b3d8c0a 0x2e6c59e8b4391e6 0x2cf630280bd168a 0x5125a2c1d3170d) (w 0x1845a24b87823a 0x18dc10f88ce968b 0x159c09f82050c6a 0x1d4c5a0856b168a))) (q (q (w 0x2cbc3e887110fda 0x48417d86550d7e 0x1f64386878703e6 0x1f5438488510a66) (w 0x18d61d1845f15b2 0x6745908b0302f9 0x27940a1814501ce 0x82c46786fb051a)) (q (w 0xd4c3db83070dfa 0x13ec28184fd07ae 0xb2435f86110c6a 0x27cc17d83590caa) (w 0x7cc0e98b2f0242 0x2264368860500c2 0x1b7c48b8913120a 0x1f4438887270a66)))) (q (q (q (w 0x1e1c3ea870910a2 0x117c56c87d90e1a 0x2f4486869f143a 0x2f61d18b3d0dc6) (w 0x89231ac8370e55 0x117c56c422583a6 0x1bf65b782de8df7 0x4741ad829f16f5)) (q (w 0xbdc10f821d0232 0x1c343bf875b05f6 0x2d843d387af0e22 0x1c26160807b0b82) (w 0x2364479894712ee 0x1c3649388ab12da 0x242a395c2c105f5 0x1f5605e87b78dc6))) (q (q (w 0x124a3ecc5331219 0x2c8607389e589f6 0x926168824907d1 0x124c20180df0a26) (w 0x19ca548c4951522 0x1abc29085130492 0x35c00f803f0922 0x130c23484b91522)) (q (w 0x74c33b83870772 0x1b8c3ec85a900c2 0x111447742498a56 0x27dc234890c8d5f) (w 0x1840e983870a4a 0x7cc1d18b2f0dc6 0x181437187d50492 0x23a4593890c8493))))) (q (q (q (q (w 0x7cc1d182490986 0x9263ea86e30c0a 0xee43ecc4c31541 0x1a7c1248a1c93ef) (w 0x12642368a748493 0x18452985250926 0x924341838703a6 0x196c17d42498faa)) (q (w 0xee454f47d5894a 0x5dc0ba819694eb 0x10a433486830926 0x5d603083870782) (w 0x7c0bbc39f0b1d 0x5d4339846d1523 0x169c33b82e505d6 0xa340e98a530b52))) (q (q (w 0x5d603083870516 0x1292172c2cd1521 0x1f443ea4a918cb6 0x130c54f47d58efe) (w 0x74c1c381750772 0x12e20bac24500c2 0x130c2348a4914fe 0x18452986770772)) (q (w 0x2926122838703a6 0x2dc2172c2e705c9 0x11b424a85890c9e 0xbbc0ec81ef003e) (w 0x7cc1d1868305ca 0x18142d485ab0b4e 0xa0c18381d314a6 0x29241e0842102ea)))) (q (q (q (w 0x82c1828061070e 0x5d603081d3060e 0x2f40ba83051215 0xb965938a8a82eb) (w 0xb92524c1a90305 0x23c430281f30746 0x2a2a172c0bd02ea 0x248c45383a30e12)) (q (w 0x242a384c94512ba 0x1c244b08a538dd6 0x5d4478860503e6 0x257c3814709817a) (w 0xee438488d714a6 0x169c33b82e512ae 0x2f612480bd0b52 0x2952172c91514a9))) (q (q (w 0xb94186820b048a 0x130c03081d3070e 0x14ac25c42e588d2 0x2f41dc82e48e07) (w 0x1c260308b0e85cb 0x1c324afc16302f9 0x24343758971061a 0xb9435b8175164e)) (q (w 0xb961d181f30c0a 0x1aa2386c0930189 0x20fc52ac2dd0caa 0x1cca383c7070eea) (w 0x1f6438447339072 0x1a42838aba8eeb 0x5040a2857101de 0x4fc583858c8fb3)))))) (q (q (q (q (q (w 0x1a941c685e9079e 0x11143ec8561156e 0x1e9c3f6883d1212 0x1f5438887270ee6) (w 0x14b432984670a62 0xe8c5cb8b250242 0x18142d485a703e6 0x244c48288990582)) (q (w 0x243253fc2491236 0x1b5448b8a7f13ee 0xb9405e891d122a 0x1f54185857093ef) (w 0x25dc4aa8121088a 0x7cc1d187750772 0xc2e4cd80bd0c0a 0x1c4439387ed0fb1))) (q (q (w 0x48422284670faa 0xee44bb8955172e 0xc2c27f8775081e 0x2f430281f30746) (w 0x266c4a088c91332 0xf3c09f82de8617 0x2b0c2c6838d03b2 0x1e9c41e86a50bd2)) (q (w 0x15843ea87110ee6 0x2c9409084450ca6 0xee44bb8955172e 0x2684185877507b2) (w 0x1b643758a1d1336 0xe8c17282c113ee 0x18142d485a703e6 0x15ba124c0bd0492)))) (q (q (q (w 0x14cc172c4a7146a 0x1c465c181448617 0x2b62159c2b30189 0xe7c24c47d9946a) (w 0x236429988e693ef 0x2a2e581819894ff 0x27cc0ce8359032e 0x14cc22284a70616)) (q (w 0x1b64375890311fa 0x23bc47488f30242 0x181403083a30492 0xee4216842902ea) (w 0x92447d87748617 0x2f605e830b02ea 0x5d6423877b14a9 0x2fc063809508a9))) (q (q (w 0xc2418788e88493 0xb92302c0bd0617 0x272c5b04775888a 0x243448489170df6) (w 0x1b7c4858a1d119e 0x1bec50e48fb8dc6 0xf343d688270fae 0x1eb623a86728df7)) (q (w 0x17fc5768b510b15 0x7c41d0858e94ab 0x1a4c33982d1001e 0xfa254fca5507d2) (w 0x295652a8a9f08de 0x1dfe3bf884d0ea5 0x90c1228a7b14a9 0xee4188820b0472))))) (q (q (q (q (w 0xe1c33b81d30996 0x2f42d485a700c2 0x7c2122c60505a6 0xe34061858f0072) (w 0x19403c86fb10ba 0xb4c0e988fb1216 0x1b8c484890d041e 0x23ee2368a408df7)) (q (w 0x6b40638151135a 0x26b62168421070e 0x217403c82a11659 0x170437d84d1135a) (w 0x1b8c4848917088a 0x10b421083a303e6 0xa0c11c83870782 0x1840e9820f0416))) (q (q (w 0x16a42d38a190dbe 0x9161228605017a 0x5f237dc30f1239 0xc3c48d49ad82ce) (w 0x91612280bd14ab 0x66217fc78905fd 0xa341458a7b834a 0x1840e983110416)) (q (w 0x19cc0708a42953f 0xa2c54f84af0d92 0xc441058243051a 0xb4c34f806103a6) (w 0x2a8458d8a9e9543 0x16a433b8061070e 0x82a54fc245017a 0xb445624aa18622)))) (q (q (q (w 0x126427d86a4956f 0x2814426839f107a 0x74c29984a70fa2 0x45c34483870746) (w 0x108432785e9121a 0x18411283870782 0xc3c3798a750292 0x1841c381d309a2)) (q (w 0x2f42ae85ab0b4e 0x281654f82450d3e 0xb440b3869d0f59 0xa2c0978129032e) (w 0x52c1058243051a 0xb4c34f81d30622 0xcc419786728297 0x19dc502814a8663))) (q (q (w 0x2f42d48061070e 0x2c6a0a5ca9f048a 0x12ce03083870966 0x52c1f2812f0781) (w 0x1841c38a9f0966 0xce4353414b817a 0x45c5c943e58bda 0x12ce1d18977151e)) (q (w 0x38425786c90ce5 0x90c09781910332 0x2adc1f183c0895f 0x2a3c259812908ba) (w 0xe1c0e981f3095e 0xb4c2ae85a900c2 0xa3412182c11336 0xc4410581a50516))))))) (q (q (q (q (q (q (w 0x2f4030867703a6 0x52e0a582450d3e 0x2e52257ca350acd 0x287c3f444b3822e) (w 0x14fe29f87ad87ae 0x662194c32906ad 0xa3405843578966 0x11fc1c681688967)) (q (w 0x210454488470f8e 0x15c43fa87ef0fee 0x5a648a845f0a0a 0x5a43e3c4451211) (w 0xe1c0e9828b0416 0x2f42d485a700c2 0x15c20b4c917048a 0x2b7442087ef0f8e))) (q (q (w 0x19dc0b486cf0d0e 0x14142d585a90b4e 0x5a648b845f048a 0x2a840f9828b06ad) (w 0x5a40ce83c1085a 0x1841c383a303a6 0x1b6405e890d08be 0x2c4a0b4c14b0daa)) (q (w 0x5a2122c84d0fa2 0x5a603083871636 0x1f5424a884d1545 0x19a453d81170292) (w 0x10a422285c10d9e 0xa3414583c11212 0x13441888a190416 0x7cc486890b122e)))) (q (q (q (w 0xe1c1d1867703a6 0x1b5405e85ab00c2 0x5a60b4814b0db2 0xc44105828b1501) (w 0x5a403084cb03a6 0x2f42d586770296 0x212c31e40bd8c0a 0x184c14e814b8d7e)) (q (w 0x82e51682dc82d3 0x2472188c2d30625 0x2f44c283578dda 0x169e202858c8783) (w 0x10842be45a98b1e 0x1f1e564821e8c0b 0x243a3e8c4690929 0xf0436b87d58db2))) (q (q (w 0x2cdc35443c1817a 0x28165c881468feb 0x87a26bc3b909ad 0x167250fc5c100f6) (w 0x29d62528a2d8cae 0x65a540c44907a5 0x1fd42404a89815e 0x2a7e30586be8feb)) (q (w 0x1afc550c84b0c85 0x2ade41b88509547 0x19dc2e285830b65 0x2b760498182958b) (w 0x12d2581cae107a9 0x150425a4b078a8a 0x28542404b1b88de 0x1d442f4b279372))))) (q (q (q (q (w 0x1fdc4044b2d80f6 0xd041a6824a965f 0x1ebe59787ae8683 0x60a597c42b0c59) (w 0x185c5284b3d84c6 0x195c2d04b418c2a 0x2d4641b8822968b 0xd6c1ae853714a1)) (q (w 0x1afc20983f10bda 0x2144321863d0d82 0x20144268837103e 0x1a240fd85a31002) (w 0x207c32148018c16 0x27f450a84a496e3 0x167250ac45f0756 0x2adc4024b7b8ca2))) (q (q (w 0x2a8e3448aa2956f 0x16da403c827100d 0x2e563048b838746 0x19143d5cb510f55) (w 0x2d4603c844907aa 0x2e6e0f983a30b65 0x253a199c1650665 0x16ca5cfc9710756)) (q (w 0x14ac0cc4ba180aa 0x2e9625e86449747 0xe341ea4ba78d4a 0x2eae22483d49753) (w 0x2e9a1b5c36b0015 0x151c25b4bad8d12 0x170c33f85b28a8f 0x1e41ea4baf8b06)))) (q (q (q (w 0x2684150886a9763 0x2ed605180c69767 0x182c32187ab07a5 0x182c31e4bb78892) (w 0x20fc526863c9773 0x293601c8182907f 0x216642c82a11111 0x25825ddc0a90865)) (q (w 0x1b125dec8610542 0x20dc4024bbf956e 0x2f062c185ac900b 0xf4a593c45f164d) (w 0xd424a4bc39396 0x21741508916978b 0x2f2634486c0978f 0x2b5e1eb8ad70f35))) (q (q (w 0x16425e5c5eb1601 0x10c44f44bcd8cce 0x270601d89c093d3 0xb42259c0590965) (w 0x179c34e42d183aa 0x18be2f1862e8bcf 0xf0a315c5e30c55 0xe2423a43c3870e)) (q (w 0xe861c283a088eb 0x18b2106c1d30419 0x1784303462d8bc6 0x7c60e881f08c0f) (w 0x2cba070c32f01c1 0x17642fa432f8bc6 0x17ce2ec85f28bc7 0xe5a101c1cb0405)))))) (q (q (q (q (q (w 0xdf41ca439786fa 0xede1bf83b6872b 0x186a1dac37f0769 0x176c30c45f58bb6) (w 0x16062ee85808c33 0x7820efc1c903bd 0x14e420c41e18392 0x186e1508b508833)) (q (w 0x2d0234ec5d91795 0x16ec5db4b2f8bb6 0x20062de88009683 0x2a4f3c1c913cd) (w 0x1be400547018e02 0x2e37f800a8df3 0x35237fc71b01a9 0x1d7c11b40d58e3a))) (q (q (w 0x1c763b082368e37 0xa0211bc765046d 0x1e2c19242818ed6 0x1d7e3d983d6864b) (w 0xf5a3b0c7b507ad 0x1eec1eb47658f72 0xf5e3de83d68ed7 0x107a1fcc7bf07f1)) (q (w 0x1f0c20f478b8f82 0x1ece3ee84e6883f 0x1602273c7df09cd 0x1ffc2c047b58ff6) (w 0x16063fe85808f73 0x19723ddc82f0cb9 0x20cc32e47bd9062 0x1bfe42686fe8cbb)))) (q (q (q (w 0xc923c5c84d0f15 0x21043d943259082 0x1eee42087ba8f67 0xa0238bc8270e2d) (w 0x209c1fc4281904e 0x107e413841e87f3 0x1c623dec8370f79 0x1fdc39747198fee)) (q (w 0x3563cb80d48e5f 0x1c6a3cbc8390f3d 0x20e43af471b9072 0x1e7e41d880e8ebf) (w 0x1c7237cc83b0df1 0x20ec3b0471d9076 0x1c8641a87208ec3 0x1d3a3a4c8350e91))) (q (q (w 0x20d43cd474f906a 0x1e8e41a87a28f37 0x2a3dac8350f69 0x206411b400b9032) (w 0x1d9640c8764846f 0x1d0a39bc7eb0e6d 0x1fac38047438fd6 0x1dae3f5876a8e03)) (q (w 0x1d1239cc7950e71 0xf8400f47458f2a 0xe261c4801e87c3 0x7a1c2c385003d) (w 0xdec00f47959266 0xe1e1c3801e86f7 0x7a1c5c38b003d 0xf9c00f43db87b6))))) (q (q (q (q (w 0x1efe469801e87cf 0x7a3e0c921003d 0x241c00f47c3924a 0x1f7e49f801e8fbb) (w 0x7a3f5c943003d 0x24a400f47f7926e 0x1ff6498801e8ff7 0x7a3ffc879003d)) (q (w 0x23b400f480f925a 0x7600e83e8803f 0xfa240cc8a107d1 0x641f440138026) (w 0xfa645d88188033 0x1e52070c1d501c1 0x227c1bd47959172 0xe2e0eb838a86f7))) (q (q (w 0x16023dcc1cf0f71 0x73c3da4581839e 0x1efe44987be8f6b 0x1f0a40cc8a50f81) (w 0x226c3ee47c39152 0x1f7e46387de8fbb 0x1fda3f5c8cb0fd5 0x22b43fd47f7917e)) (q (w 0x1ff645a87fc8ff7 0x203a3ffc86f0ffd 0x225c00f480f9162 0x186e2e0861a803f) (w 0x2af234ec37d0d39 0x24ea413c2c50586 0x26540098019003a 0x20c63c482f8905f)))) (q (q (q (w 0xeb43e6483390ae 0x20d625184a708ce 0x20de47e860b11ed 0x191241cc9f31371) (w 0x1d422582211592 0x1824360483b8542 0x210633386870b6e 0xa161428291017d)) (q (w 0x213623184611575 0x121243cc44507a9 0xf52450c14716fa 0x14ac25f48bb95ee) (w 0x1f265b587c891a7 0x23b60fb81fd1579 0x241e15782a90495 0x29a2490c1190f99))) (q (q (w 0x110c1eb49258a5e 0x3440af49298876 0x24b633484ba81a3 0x2baa199c2cb0665) (w 0x24c6349854f08de 0x396238813301c9 0x24ce0808163059a 0x230c4ca890710cd)) (q (w 0x1dac40885e2926f 0x250e16482f8927f 0x14bc2b54a698232 0x26fc2404abb89fa) (w 0x1fbc3f68a2f1402 0x28c0cc4abd8ad6 0x1c8e005872295d7 0x12d257bc1a710b9))))))))) (q (q (q (q (q (q (q (q (w 0x7ec2d04b518aae 0x2ede088849296d7 0x44c2494bcb8a4a 0x15542a7882e979f) (w 0x6400e87dc97a3 0x7e417d4bd38026 0x4c00c87ea97ab 0x4d45754bd79336)) (q (w 0x2f6e04980be97b3 0x110c2b84bdd8146 0x248608e892097bf 0x27c25f0c07b0289) (w 0x1fe43f687891402 0x2f8e282857093e3 0x1e4a5f2c78d0675 0x2f9e18f835f046e))) (q (q (w 0x12da5f4c5df0d49 0x1a343544beb8aaa 0x2fbe33e86ce97db 0x24ea5f8c523105d) (w 0x1b025f9c133026a 0x51a5fac27304ea 0x1c6c3b64bf781ce 0x9c417e42a5854a)) (q (w 0x17645f44bf984e6 0x72c0e4821c97d3 0x3ee39180fa97f7 0x1682391c5571239) (w 0x3c40a34bfd809a 0x12c5fe4bff80de 0x30061ac82f697fb 0x1432601c07b0439)))) (q (q (q (w 0x1d943e687e501d6 0x176c35f4c058ec6 0x1a443614c078bbe 0x302e23484969813) (w 0xf4a606c07b07a5 0x33407d4c0f886e 0x3046020838481f7 0x8725c3c067170d)) (q (w 0x34c2404c138052 0x84c17d40d381d6 0x305e3ac821e982b 0x30662348111092d) (w 0x12da608c1d11821 0x24545e94c1b8a56 0x45c1d18c1a97a7 0x205e40b86189837))) (q (q (w 0x1b0260ec5350d85 0x5cc0624c1f8d22 0x155422781931843 0x308e09a80a30032) (w 0x3096054844f0189 0x113c30f83b90865 0x1862613c5550152 0x643fd4c29903a)) (q (w 0x25be4b7801d0026 0x15bc615caaf07a9 0x30be33386ce985b 0x15c2618c469097d) (w 0x7f42d04ab19562 0x1cc45fb8c0a9867 0x30b45fbc7f9071a 0x118423f4c358ade))))) (q (q (q (q (w 0x149c28b882e986f 0x30ee34a86b49873 0x30f65f98bd1096d 0x30fe3968b8107a9) (w 0x20ba620c1fb0439 0xd743b34c4387d6 0x3240c380c2988b 0x45c1d184b6830f)) (q (w 0x312604780c4988f 0xf42625c3fd0189 0x13ec0bf4c4d871a 0x31463c4880a989f) (w 0x314e29a852f0ed5 0x315629a852f0ec5 0x266e4cd801d17ad 0x2f5e23484c30925))) (q (q (w 0x315e2a7855517a5 0x11525c8cb910289 0x26c42b74c598842 0x159a62ec14718b7) (w 0x59c0bc4c2b9856 0x16b41478af298bf 0x28c42424c618b66 0x31963ab821e98c7)) (q (w 0xe22633c4ed0bcd 0x282435f4c6988e2 0x1a2435f4c6b8ad6 0x31be04a818298db) (w 0xaac638c0a70189 0x31ce05180be8557 0x87263aca09136d 0x10943164c778efe)))) (q (q (q (w 0x31ee1d184b498f3 0x1c04490820105f5 0x1f7263ec76709ee 0x31c06480a3011e) (w 0xdf41e6891e98ff 0x153425a4c8186fe 0x16b41e085ae9907 0x321633a86b70783)) (q (w 0x16962d2842b0785 0x15ba643c4450acd 0x281a644c19f088e 0x2c2645c60b0d12) (w 0x32360ca81930522 0x52e30586890295 0x2d025d2cba50d4d 0x1541e14b418756))) (q (q (w 0x2e860298ba0991f 0x128a648c6530945 0x64251ac56b146a 0xe943b14c93814e) (w 0x12e421483c2992b 0x19e423884bb192f 0x18341d3859c9933 0x327630586c49937)) (q (w 0x327e3218b6d0ae1 0x163a586cb0d0d55 0x2c40cc4ca18cc2 0x2d165a289a88163) (w 0x328e2fd81eb0b19 0x32962d680bd0b5d 0x162a653c5830b19 0x32ae2e28ca98b06)))))) (q (q (q (q (q (w 0x2b12656c38d0bd2 0x11a425d4caf8746 0x32ce1d584a69963 0x19dc2e285831949) (w 0x46c08f836a996b 0x32de3b183d7106a 0x18441d284190f15 0x167220cca011392)) (q (w 0x28ac2d0478b9456 0x212e425863a9973 0x2d0265dc60b153e 0x13043b44cbd80ee) (w 0x32fe03b8baa8ed3 0x29d64e48a6714e9 0x28d2660c7a707a5 0x330e27f852d08ca))) (q (q (w 0x17ac58a89dd0d55 0x138c24049dd8a0e 0x4842524cc589c2 0x33262c18672998f) (w 0x124a665c2c105b9 0x32d2666c491007e 0x28f423f4ccf8c12 0x296652c82dc99a3)) (q (w 0x1812669c0af0331 0x109c0cc46058a8a 0x335e204859299ab 0x7c266cc67f0975) (w 0x152c6694cdb84ca 0x20c641887da99bb 0x56266fc5ff0d69 0xbe0838183005e)))) (q (q (q (w 0x338625c84290975 0x338e33c84c30971 0xb72672c19d0305 0x33a64168ce78ee6) (w 0x1252675c7550441 0x338a676c4930806 0xb043dd4cef8aa6 0x33ce57d865c99e3)) (q (w 0xe0c1c082c10cb9 0x1c3c16f4cf58d12 0x12d402f84b899ef 0x33ee1dd84b699f3) (w 0x130c67c4cfd826a 0x18b267fc67908d2 0x16cc2d68209085e 0x340e09a84be9a03))) (q (q (w 0x151c25b86e91a01 0xefc2d9805d098e 0x17dc2c645478cf2 0x341e30181f09a0b) (w 0x24d443b8b6311a1 0xdfc375830f061a 0x24f467a88ea90ef 0x331a67ac6e3060a)) (q (w 0x2412684c3d11396 0x1dc0a24d0b8dda 0x2cce0cf8b329a1b 0x29021ddc3bb097d) (w 0x343e23484c50212 0x33e2688c37902b1 0x5f2689c65f0cd2 0xb6a68ac1c30692))))) (q (q (q (q (w 0x11b42494d178ee6 0x33ee0988cfa9a33 0x163a68dc26b0c0d 0x14742494d1d8b06) (w 0x296652c84829a3f 0x147c690c1ab0af9 0x349613486069a47 0x33e2693c51109f1)) (q (w 0x19dc6644d2988de 0x20245948c809a57 0xe0c1bf85bb0b3a 0x342c49c4d2d8c16) (w 0x190641286409a17 0x26a42dd89cb1901 0x32061c0891f088a 0x24ac67a8b2910ed))) (q (q (w 0x241436c89411a16 0x34b448f4877923e 0x342e51086c499eb 0x322696c10917ad) (w 0x34c62298d2f812a 0x5f2699cb7d0285 0xf0c25a4d358352 0x21de43b89389a6f)) (q (w 0x34e6237854f0971 0x162a69dc46f0971 0x19b466dc58f19b6 0x34fe2f486449a7b) (w 0x28ea6a0c26303e1 0x3cc4f54d438242 0x35164fa82fa93d7 0x31a26a3c3670665)))) (q (q (q (w 0x19fc25b84b9077e 0x147c04a817a98d3 0x352e144862c9a93 0x2c3a6a6c67b0b59) (w 0x353e2d785b10cfe 0x35461fb84e107ad 0x354e1ad835d14a1 0x3556282868913c1)) (q (w 0x31aa6abc04103e1 0x326a6acc5050d12 0xd1c61d4c9b8b76 0x3d41b54c3b8496) (w 0x14145b44d5b81da 0x6400e87fe9abb 0xbe2443c8870026 0x27244e8812113ea))) (q (q (w 0xc9e193824a9abf 0x35426b0c7890f9d 0xb74353802906d6 0xb726a8c2db0d52) (w 0x11bc6414827904e 0xce43544c838cfa 0x359630185909ac7 0x1d240928bd503bd)) (q (w 0x359e3b384f70e02 0x18aa6b4c2590d55 0xb6a315c2950862 0x276c52b83391ad2) (w 0x35ae2998a6e9ad3 0x22626b6cb2b07a9 0x11145584d6f861e 0x7240e58c029ae3))))))) (q (q (q (q (q (q (w 0x28fe51f84a29807 0xe826b9c075028d 0x2c8c2514d7583de 0x35de2e088a29647) (w 0x190a5dfcbbf0b3d 0x1e0c3604ac99592 0x35ee18288989af3 0xe826bec5e9194d)) (q (w 0x19a425f4d7f880a 0x19a425c4d818d9e 0x3616533859e9b07 0x159c08b83a311a5) (w 0x28dc22e82fb16c6 0x1d6c3dd89d11652 0x1ec5fd87550ea6 0x73c0e681cb0b82))) (q (q (w 0x14ac54f41cf888a 0x2a7c66788b291a7 0x14cc35f48b38d7e 0x14144fe4bfb8d12) (w 0x35ee6bd88c09b0f 0x16bc6c4c42b161d 0x226418788c09b17 0x300c18688909b1b)) (q (w 0x1e143ac88c11146 0x7340e5812105f6 0x363e18688c08397 0x170446086eb1179) (w 0x72c4518d8f1122 0x72e6c6886d1132 0x363645187591805 0x2f7a6c7c61d1909)))) (q (q (q (w 0x35bc4364bdf8a06 0x35ec44a8b9d1adf 0x36463348496973b 0x32aa6c9c68f0f75) (w 0x17246c74d95871a 0x365e18688989b1f 0x300a6ccc6eb1131 0x1704222807b1ada)) (q (w 0x39c24a838d1146 0x73437688af05be 0x11a46cc88bd0392 0x22540e588ab0986) (w 0x1de20e4c8991af6 0x22f46bb81c91b1a 0x365c44841c99b32 0x1f220e4cd6f0392))) (q (q (w 0x1e6c62a41cd8a0a 0x121445981cf072a 0x17ac187886d01e6 0x22bc34485050d4a) (w 0x1b8c37688c9118a 0x22dc44e80050db2 0x22f40e588ab0cf2 0x22540e488a71b32)) (q (w 0x297c3b98a011af6 0x226438788490ef6 0x229a002cd971122 0x1600281c9173a) (w 0x19ca0e4c0410741 0x3840e5c1670bce 0x2b443b940e18662 0x1600288c0839f))))) (q (q (q (q (w 0x1ed22c0c3830b01 0xe0c3dc47b58706 0x21b62058d1a8f73 0x3292448c46919c5) (w 0x11a467748958cee 0x22760e08d489133 0x24fa451c0151931 0x197c42048a78bb2)) (q (w 0x22ae0d38c7e9083 0x308a20cc5390831 0x3404548af834e 0xf6422c40898112) (w 0x19842da408b88b6 0x10e420c44598b62 0x100c203817e8833 0x13f428183d688b7))) (q (q (w 0x2cb455c887a8b63 0x13dc59787b48b6b 0x1afc12d827f063e 0x21545f486a5136e) (w 0x2bec4ed87bb0f66 0x48c06789b90fa6 0x1422f88770592 0x9fc18f84f6819f)) (q (w 0x1a944db86bf04b6 0x2bec4ed885517d2 0xeb409284a50fa6 0x21dc38f87210dee) (w 0xc7c6224721800a 0x2fa435289b704b6 0x1f4c57d89db10aa 0x96c27b47b3800a)))) (q (q (q (w 0x213c41e8c070d4a 0xc7c1ae87bb105a 0x3da459c00505e6 0x1b0c42787bb05aa) (w 0x12841d587b91166 0x1f34380836b0f66 0x1c8443b81250242 0x57427340f7800a)) (q (w 0x20342f986110ed6 0x96c18f835d0e36 0x2fa435289b70d7e 0x1ecc4ed88550e6e) (w 0x26e43e98afb154a 0x117c43b80cf01ee 0x33e002838f0726 0xdac07bc7b91059))) (q (q (w 0xeb41d5812305e6 0x280425084a3136e 0x57600288771392 0x1f1435480cf0901) (w 0x117c1c9815d107a 0x197420e87b8819f 0xbcc18f835d04b6 0x301c35286a90756)) (q (w 0x211c25084a3136e 0x1f1452f89c91402 0x1422f80cf08fe 0x576581847e819f) (w 0x2c9a16ac0050de9 0x27246a244e78242 0x46c25246f593a2 0x26e2390c3ab08ce)))))) (q (q (q (q (q (w 0x28523d9c14113de 0xc8417b48b38242 0x1a642cf4321863e 0x9ce13a82730d33) (w 0x50a45bc3ab0b39 0x46c25148bd8242 0x1d843f4853c9183 0x1fa61d584a48a7b)) (q (w 0x231609182c905f5 0x28bc2848b5308fd 0x93c0f048c993b6 0x1b2c3638672927f) (w 0x1b2e31286ce8d8f 0x27be138827b0c85 0x190c55cc253114d 0x288454f4b2d8c76))) (q (q (w 0x2a261b48a88973b 0x5f41488267064d 0x99e0ca827d02f6 0xbe417b804b024d) (w 0x14402a84b6824f 0x15240998c6884fb 0x1b12148c01b001e 0x6d40c943279542)) (q (w 0x14dc29c8a509543 0xb0c4e14c03800a 0x114422680129847 0x31fe3368496988b) (w 0x32662b783ef0ad5 0x2cba400c0051001 0x144764b2f800a 0x1bde00286f691db)))) (q (q (q (w 0x1be2005c0050015 0x1442646f9800a 0xdae002836a909b 0x1c023e6c0050f99) (w 0x143b34701800a 0x1076002841c8ecf 0x1c6a27bc00509ed 0x1438e471b800a)) (q (w 0x8de00282368e3b 0x294241ac0051069 0x141524a51800a 0x30160028c04854b) (w 0x2f9a07dc00501f5 0x144904be7800a 0x31f60028c7c9243 0x354a652c005196d))) (q (q (w 0x144134cb7800a 0x338e0028d50904f 0x359a677c0051ab5 0x10dc5284005800a) (w 0x222c26289729a37 0x130c268887e9a93 0x41c49d4d499a92 0x1d441014d5181fa)) (q (w 0x1d943f247518e02 0x354e38087668fcb 0x190a6adc3af0b41 0x19dc4c74d67888a) (w 0x4843d94d6d8cea 0x4c00c880e8f67 0xf5a4bec97d003a 0x19642cf4d6f86d6))))) (q (q (q (q (w 0x1e246bbca6705f6 0x35e66bc8af09af7 0x36360ff861706ba 0x6160c081850305) (w 0x365e13582690305 0x5625aec1d316b9 0x142a6ccc13104fa 0x12da6cdc75f0fc2)) (q (w 0x1ee26cecc690786 0x367e1d583ad19de 0x19fc10383bf0b65 0x14c429687629b43) (w 0x10241ff857c9b47 0x369e1c78d6e9b4b 0xbe25c1c1f31705 0x16326d4c2c10242))) (q (q (w 0xcdc52841c98392 0x36b602a8b0e9b57 0x16b26d7c5c30b5d 0xed26d8c5af00c2) (w 0x1d8a1dac7630f46 0xefc68147a38f6a 0x36ce58785b69a07 0x36d63448533019d)) (q (w 0x164a6dbc1fb15e1 0x1a244f64db98742 0x36ee079814293db 0x34da6dec7310285) (w 0x34de33c8cff08d2 0xf326dfc5ed14a1 0x1740cc4dc18756 0x371609086f49b87)))) (q (q (q (w 0x87a6e3c121094d 0x1ec5d44dc980ea 0x373601f83a09b97 0x373e17d865b198d) (w 0x37462c68d570b15 0x8fe2f285e1047e 0x1eea2f0c4670f75 0x48c25145e58f6a)) (q (w 0x5fc01b817c9ba7 0x37563e68c54806f 0x2d123d2c36b0f49 0x1d2427b4b458756) (w 0x1a2c28086a49baf 0x376e0fd82f69bb3 0x5626eec07b0441 0x2d12647c4bb191e))) (q (q (w 0x60a5a2c9c914ce 0x29426efc19d09f6 0xc3411f4de18c1e 0x22da11fc915060a) (w 0x2e743f6865114ce 0x182c22285bb0ade 0x13fc59749158a66 0x26a432b88b6965f)) (q (w 0x2fec4288aa5100a 0x14cc2b34de38a66 0x8826f3c4451bcb 0x27d44194de983b2) (w 0x2aa454f483393e6 0x195c40288b69553 0x182c54f8aa910a2 0x3cc3e44aa98756)))))))) (q (q (q (q (q (q (q (w 0x8fe340823e9bd7 0x6646f6c05b0785 0x1c44904def896e 0x37ce49084f69be3) (w 0x5026e3c5331b8d 0xdd40c14df58232 0x37e616182da9bef 0x185629a86150d7d)) (q (w 0x30da6fdc3a31819 0x1c6c4064c378a02 0x37fe07581429bfb 0x68a700c7430345) (w 0xf52701c3d70e8a 0x7e43e64e0580f6 0x1a445284e0789ee 0x15bc27f89289c13))) (q (q (w 0x47c1b54e0b8ad6 0x136c249411b8236 0x1a3419b86a69c1b 0x13da708ca511c1f) (w 0x1a2454f4e138c26 0x385e2f68cb69c2b 0x386632182530c75 0xf3270dc71d0e99)) (q (w 0x80a70ec413082a 0x182c2d14e1b9c36 0x388600783a09c3f 0x60a711c10f13ed) (w 0x19442cf4e258076 0x38a63058a9f1c4f 0x38ae38d878d0679 0x190a5a2c1fb1689)))) (q (q (q (w 0x4943e64e2d84fe 0x9dc13f859e9c5f 0x49c00587249c63 0x49e12d86448017) (w 0x1f32392c671097d 0x8fc4ca4e3381ea 0x19c08f8142847f 0x106c2098642932b)) (q (w 0x38d603a82208837 0x1afa71bc0670285 0x264271cc6b50d0e 0x24fc10f4e3b8c76) (w 0xf1c580493f843a 0x12940a18415004e 0x38fe0b281909c7b 0xfcc4dc8cc51c79))) (q (q (w 0x38f622f84810906 0x35ba3c7c2370f1d 0x20b2720c393074a 0x8c60943238646) (w 0x28c03e80629827 0x177c2ee882c9c87 0x391e34783d69c8b 0x392636286c3082e)) (q (w 0x39046cf868f1059 0x367e076845f071e 0x279a604c35b1811 0x1ee24f3c2c103b6) (w 0x28c0314e4b86d6 0x1a4418f86c29c9b 0x18742c18d4c9c9f 0xeac3d14d4d8b86))))) (q (q (q (q (w 0xa7427b4e51874a 0xfdc2f14e53853e 0x142428087629cab 0x37e619b8df89caf) (w 0x120424183f305a9 0x396e32a86a49cb3 0x39761c783ad1c81 0x3da6a0c0391a81)) (q (w 0xbec17c81fb0d76 0x160c30e8dae81ef 0x7ec2d146bb8cf6 0x397e2e1858a9b5f) (w 0x7c24a1c1231285 0x160c72f4e618c02 0x92e11f824a9cbf 0x2b4a508c23f1421))) (q (q (w 0x8fc1a34ad3847e 0x1df611f877c868f 0xd02561c23f1585 0x8fc0094341847e) (w 0x241e11f89068027 0x7200cc23f0031 0x8fc457401d847e 0x30ee11f8c3a915f)) (q (w 0x99a622c23f1889 0x8fc5ae4267847e 0x2d7612782a4847f 0x20b2731c7491ca5) (w 0xb1c1914e65858e 0x399e12c81e08647 0x3992734c25b0be5 0x1ed44164e658d1a)))) (q (q (q (w 0x2f9638d8be49cd7 0x1f7a29eccb70a79 0x6a457b4e6d803a 0x4c00e87be95ef) (w 0x39c61b4824a9cdf 0x1ee2739c65505b5 0x171c68e4e75883a 0x4c00c8e6c9a3b)) (q (w 0x220407988f49cdb 0x39ce73986a89cef 0x23f273cc3ad0949 0x1b2a73dc88901e6) (w 0x39e2365c67b06d2 0x29c05f4e79824a 0x39fe0b2824a9cfb 0xd1c0c1817d0126))) (q (q (w 0x3a0e0168e589d03 0xb7a133c16304cd 0x39ba741c4831d06 0x183c3214e6f8032) (w 0x80e13b82029d0b 0xf424a1c8c51286 0x10441eb4e878726 0x15bc55d8c990236)) (q (w 0xdfc299813b01e2 0x99e09482668823 0xdaa6d3c3931b4d 0x1b02744c0eb01e2) (w 0x6c1334e8b8c26 0x364e3dc8d9284cf 0x18f212cc25905b5 0x3d46a94e8d8c26)))))) (q (q (q (q (q (w 0x9941254e8f81da 0x3a4e12a81de9d23 0x364a1f7c3ef0799 0x364e1c98da706d6) (w 0x17346c5cd8b0b65 0x3a5e19785ae9d2b 0x10a515ca2b0fd1 0x190a74cc59310da)) (q (w 0xac43c4e9b96da 0x26e420884a09d3b 0x104622f8afb146e 0x168a74fc25b17c9) (w 0x3a8630589ed156e 0x38a2751c62b032d 0x1f5c57d880710aa 0x3a9e66788f69d4b))) (q (q (w 0x29b2754ca9f0d7e 0x4b449d4a6d83ca 0x18842d74eab8252 0x3abe288882e9d5b) (w 0x3ac62268451105d 0x351e1258b1d1a8d 0x20ba65cccb9198d 0x15444174eb38a96)) (q (w 0x3ade0cf88669d6b 0x1cbc75ccafb1c79 0x3aee3c08787145e 0x33025eec07f17b9) (w 0x2dea75ec419074a 0x14146da4b7b8c16 0x3afe30485ae9b6b 0x3a323ecc7d91bcd)))) (q (q (q (w 0x36f43ed4e8d97ea 0x163401f8d7e9b7b 0xab45ee4d7f8b1e 0x2e662828b9897bb) (w 0x36fa760c6d9131d 0x147c00e4dbf8bd6 0xd3c4744ec38a22 0x120c0128d329d8b)) (q (w 0x9ee13d86c09a67 0x10a763c8470d49 0x11644c54ec9812e 0x3b362c18b389d97) (w 0x2462314c6290d9d 0x512767c301060e 0xe845614c3f987e 0x3b4e5c083d29da3))) (q (q (w 0x23fa76ac0691785 0x3b3e7678b35966a 0x92a757c51f1d5d 0x156475a4ed78596) (w 0x3b6603481429d6b 0x36a276dc60908b1 0x2c3a76ec1211d76 0x18ac3674edf8c46)) (q (w 0x2b9c118462b8332 0x58c49d4ae783ca 0x289651288229dc3 0x27243978a5f1c79) (w 0x271471ec7730ef6 0x181a772c0f31dc7 0x4847714ee79b2e 0x2b7c4dc4ee381e6))))) (q (q (q (q (w 0xbea56fc533160a 0x83c0504b0583e6 0xeac53a8cc09dd3 0x3408a4eeb8c16) (w 0x294208ac0d7026e 0x2602776c5090a02 0x34ca777c90f061a 0x1c6c3a381df005a)) (q (w 0x38f46d48a4506ba 0x3b9419b83391d76 0x3cc4d28d338242 0x24e448c888b0dba) (w 0x3b96767820f08be 0x21d448e80f31a65 0x3b9437686d7120a 0x34ce767820f08be))) (q (q (w 0x3bba772c30d121d 0x268a699cee91a66 0x34ce6998ee9941e 0x14cc59380f31475) (w 0x3bbe4d18505041e 0xbec778c27717cd 0x3bba77acda91de7 0x2f9a777c9a50242)) (q (w 0xbec2b1833913de 0xb046d489eb138a 0x2f9c2b189ee9def 0x36a44f58b2705f6) (w 0x1f2419c82c10242 0x3bbc35b86db133a 0x1f2c3c48731104a 0x2a6407984810f9e)))) (q (q (q (w 0x141448c8ecf08be 0x17ca4f5cd331346 0x3cc2734dfd9bfa 0x3b3c48e85331532) (w 0x139e699891b0a0a 0x12be22284af1351 0x20940908ef71371 0x1e24398870f1392)) (q (w 0x12043e787c50f96 0x1b5448b8a9901e6 0x246c28284e70d6e 0x27ac6998ecf08be) (w 0x1d9a273c9eb061a 0x32b431d49eb8e86 0x26a4328878a995b 0x14cc3c5caa90756))) (q (q (w 0x1b40d04d338c16 0x2e043f788790ade 0xdac24187cb145e 0x16c4720874519de) (w 0x21dc22f850309fa 0x15c2036c3a5088a 0x2d2a720c19f0896 0x28c42b34b4b86ce)) (q (w 0x59c0bd4a318902 0x3bde19c8ef09ddf 0x35ba74ac6771d29 0x3b6a6b7c3b30762) (w 0x11c1e94edb8746 0x295c5178e829df3 0xc2818b009d07 0x28bc74184830902))))))) (q (q (q (q (q (q (w 0x2e4c5c08ef88007 0x2c0673c83ad0fae 0x92a741c4fd1cb9 0x20c44dc4ef9814e) (w 0x1b9c29989809063 0x3bee34f89191452 0x213c3614efd89ce 0xcf41ae878e9dff)) (q (w 0x27cc5228e4f04aa 0x2bec38788551dc6 0x1a7c51489b90fb6 0x11144a8478f9272) (w 0x1e3e090878e9c9f 0x139c7678a991dfa 0x8041d98b929dfb 0x3c0e19a81829e03))) (q (q (w 0xc7c782c2551c55 0x3bf450584e69e0f 0x1a7c2998a1c9e13 0x3c2e7848efd09ce) (w 0x1f72786c16302fd 0x32d2094c129025a 0xe3468e4f0f865e 0x367e6cf87ec9a3b)) (q (w 0x1fbc589806d1bcd 0x1b63e28a2f1392 0x3472788c81f0c75 0x28bc522848303b2) (w 0x26e43ed87d30e1e 0x117c69989111a86 0x245c48480f3041e 0x2a6434f8a290dbe)))) (q (q (q (w 0x1b8c7678f091e16 0x1e2a273cefd09ce 0xe4c725478b8c16 0x15ba674ca5919d2) (w 0x279a5b6c63b16da 0x49478049e783ba 0x350e23e85669a3b 0x1a3c4e48e5d15b1)) (q (w 0xb7452c8ce90ee6 0x3a0c241468f88be 0x272452f8ad90902 0x296622f87730ef6) (w 0x1f143c4832313cd 0x2bec25043238f9e 0x13f43488e5d0cba 0xc8c2408483067a))) (q (q (w 0xdac37b87b90f1a 0x296416f825503ba 0x14cc09181250d1e 0xb7a191c45f0582) (w 0x1f6c38782dd1e0a 0x20c44dc835b06ba 0xc8e29982c10646 0x2e4a19eca110329)) (q (w 0x2c3a347c1f9075a 0x10c4196478d80b6 0x2b1252cc627085e 0xa3c1498295151e) (w 0x1e45d54ce98c5a 0x392e2238bb09757 0x33a2741c07916c1 0x36246304ce994b2))))) (q (q (q (q (w 0x32d4674812d1b13 0x2dcc3c589110b06 0x117c24d8681034a 0x1b7c48b8a1b0dc2) (w 0x14cc27386e310ea 0x3b3e34f8a1d1416 0x30b6616807910b9 0x19dc4888d331211)) (q (w 0x282c50e89171d9e 0x1a7c22f86df0dc6 0x2d360cf8b4c9d9f 0x3b726b9c19f1ae5) (w 0x84c0a14f0181e6 0x2c8c3ed8a450e62 0x48416089b91c7a 0x26e2784c0f308be))) (q (q (w 0x7cc5624dbd9b7a 0x21dc7844f0b8746 0x50c07b87269e13 0x29140ed8213083a) (w 0x38f41ad835d05f6 0x4841608f011d76 0x3de78480f308be 0x2f9a6d3c37d1b4d)) (q (w 0x3b8c52281f503b6 0x3aec71e82fb05f2 0x3cc09082c110ee 0xb0475d82fa9e13) (w 0x233c07b8f089e27 0x139c76786e3120a 0x1cce399816081ef 0x2a7c35f8ccf1221)))) (q (q (q (w 0x14cc4dc8afb10aa 0x19c21d8c049e13 0x28d42b78bdf1576 0x1cc4078845f028a) (w 0x26e44e487ed0fb6 0x365423f4a358a66 0x2f4a5efc4fb0d62 0x5940b3824b0c4e)) (q (w 0x60c0be80950126 0x282c44d8cb517be 0x24440fd8b2297bf 0x117c7848bdf0caa) (w 0x1f4c517819d06a6 0x67c42e85331372 0x28740738121146a 0x233c48286df122e))) (q (q (w 0x1e6251aca0b0d3e 0x195434880d50e66 0x13f47848e59072a 0x117c59384830a06) (w 0x1f6c36f8917120a 0x1f4c517806700de 0x233c6de807b1372 0x287429984e7146a)) (q (w 0x23a45058ecf0d3e 0x3b3c09086e301ee 0x3de187891281ab 0xe5618781211109) (w 0x1e040a18c151489 0x39143dd87270ee6 0x177c18688df0582 0x221422f80f30bba)))))) (q (q (q (q (q (w 0xe5418288f9061e 0x35606a83959226 0x2de2273c9e705bd 0x35451d89090b82) (w 0x16ec48447338dc6 0x4545ef4b799222 0x1f4c674885d145e 0x26e40ce819f066a)) (q (w 0x11dc09087b31dc6 0x4e4482855d0936 0x32d407982d30d6e 0x244436f845f0a66) (w 0x27a08ac7330dc6 0x95420f871d0e26 0x1f5c27e8a450006 0xc7c0ff85970fa6))) (q (q (w 0x2c9c71e819f0aca 0x347459188311372 0xb0409087b31dc6 0x2414079853308be) (w 0x245c30585bb0e66 0x1b8c06a81150dbe 0x3c2432a8b228007 0x233c51a8dbd042a)) (q (w 0x245c29980d508be 0x23a418381210dbe 0x287437187330006 0xe1ca8a0b0d3e) (w 0x254204fc0ab0495 0x1ae46b340d58006 0x1ee4729882519e2 0x1f341ad87d30fae)))) (q (q (q (w 0x2c0441c84a319de 0x3d429982c108be 0x11fa08ac44501da 0x16c43ec8de71b3e) (w 0x1b467780651d7a 0x45408b81251a22 0x111426a80e701da 0x3bec4ce80d50646)) (q (w 0x11dc2ae86e51452 0x238c43b869f08be 0x23fc160849b1dfa 0x1b6001888b0606) (w 0xc03686e71301 0x162c730858e80db 0x26742e08a3a822b 0x1b406a80030dca))) (q (q (w 0x85602e85b280db 0xc8e2e0830111c5 0x1b21cac6250b5d 0x38a2036c0031326) (w 0x2804714456590ae 0x16ec699459794ce 0x1b9c514899d1302 0xc34f845f0dca)) (q (w 0x16ca036c0d500da 0x1cc46b946b99d2e 0xcce1b083328e27 0x7400980191031) (w 0x291474989c48e67 0x23e2418c7470fb3 0x3bec3c7483999e2 0x1b4001899311fe))))) (q (q (q (q (w 0x1fb46a18e048f1f 0x36f43eb89c91702 0x170403d81211372 0x16ec4c54a35888a) (w 0x238c1918efc9603 0x3bec4ce8981146a 0xc4c986e50dce 0x1b63c780d500da)) (q (w 0xe5206ac69f1451 0xc8e33d824b047e 0xe001806d1231 0x1b630e861f1335) (w 0x60c0b3809b105d 0x340f8409b82fa 0x374412e858c872b 0x18760f98eda84bb))) (q (q (w 0x329a1b3c3671ce1 0x9ac0bc478f8b86 0x30414382bc84d7 0x10f42b742878192) (w 0x10f60338144857b 0x45251ac00d1b11 0x30560068bdf8742 0x2d820b0c4e502c1)) (q (w 0x18445b844e580d6 0x21e25b8c4390832 0x18346f04b2b9656 0x33a604a840c994f) (w 0x2bba688c1db05b5 0x13d423a4aef820e 0x1f449d40e381c6 0x1a3e092868e89eb)))) (q (q (q (w 0x2bc05582951b65 0x2be2ac8a888157 0xb52426c3811099 0x130c69b42d586fa) (w 0x34ce3be8d469513 0xed25d5c5c11755 0xdfc72e43b586fe 0xe0e1c18e509a6f)) (q (w 0x36fa52cc62314b1 0xdfc6b74d438bb2 0x329e2ed8ca69a8f 0x33a055c28d0155) (w 0x7fc13940cf8d12 0xa362dd8aa884e7 0x1e2a4a1c0091285 0x10e475e478b8b76))) (q (q (w 0x35be1bf8e489553 0x2f726c9c37d1b25 0x17741c14bdd834e 0x3f607e82668707) (w 0x22f2133cc071add 0x19645ac48bd80f6 0x182c64e8bbf10ae 0x2efe21085ac96b3)) (q (w 0x26226b7cd930905 0x3aca6c9c5c10b7e 0x96c31e4d958a86 0x168662885a09b3f) (w 0x652568cad10e4d 0x77416f4db382ce 0x32e432c8b929b7b 0x7ec70f4cb98242)))))))))) (q (q (q (q (q (w 0x2cac1104dbf8756 0x15641b486289bc3 0x387e04081588c53 0x160c2e286231909) (w 0x38f641287849c53 0x3132724c3fb0741 0x3a6c2b74c4d8746 0x23ee08188fa9ca3)) (q (w 0x126272cc9b10281 0x39761cf8177007a 0xe5a730c6230d9d 0x43c0c14e7187e6) (w 0x31140604e93811e 0x662622c1670312 0x3ace2a58e9b8152 0x2a40cc8423018d))) (q (q (w 0x35ae6b589a49d7b 0x1162767c4410c75 0x3b4c3964ee3961e 0x160c0f481769da7) (w 0x23c0d58c449df7 0x3bf62338750988b 0x1bd430ec61d147d 0x40c4af4f099b8e)) (q (w 0x3c56370891892bf 0xa9c2c18e971589 0xae42e686770462 0x257c3ee82070462) (w 0xb7c19a81d91d26 0xae629285cd05ba 0x1bd4251835d1df9 0x48443b89c91abe)))) (q (q (q (w 0x17c02d8a8e9d2f 0x3a5c3b982b89dfb 0x2464487885d0a66 0x1adc160820f0b2a) (w 0x5040ce814300ca 0x1c403b890b0242 0x484001814300d2 0x371c76d8a3e8573)) (q (w 0x246448785cd0a66 0x272450082fb03e6 0x3c5415c872713a2 0x1a7c51482c10242) (w 0x27245008f088573 0x242276dc5330242 0x215c36142b98572 0x39fc0cb4f098f12))) (q (q (w 0x11542128423052e 0x2fc06380950dca 0x81c5ee80a31422 0x3a4c4af82b51276) (w 0x67c433834f0a4a 0x50c0a08065033a 0xc4b188c30242 0x3b6a5eec6e71302)) (q (w 0x26045ee87270b8e 0x1b4c4d24bdd8dce 0xae41868bdd1cff 0x2cd618982b9966a) (w 0xd6c251846709cd 0xbec0fc88770a66 0xae418c44e78582 0xae43718b348573))))) (q (q (q (w 0x2cd62e28eda8573 0x21d25eec2b91115 0xae65ee86e30572 0xfa400c801d0709) (w 0x31fa5eec39f0732 0xe042504f17871a 0x105c40b437f86fe 0xe062538a3f106a)) (q (w 0x1d8c24b84411b95 0x128c41a845d08ca 0x372e3cc8396902f 0x26fa21ec11f0879) (w 0xe0451f84a304fe 0x3c660ed80048703 0x1bd474b804f1b8d 0x3a5e29981211392))) (q (q (w 0x27cc3c488571ad5 0x14cc09086b71b52 0x5147498eb69ad7 0x1d4402280471276) (w 0x2c8c22e8e0c808f 0xd740d4895f008e 0x126c74b87271ad6 0x14cc16088770242)) (w 0x165410786e71302 0xc4b18525069e 0x3bc18b80e70632 0x11e47f82b901d2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979255381),(2,421967749017640905964050751747907429482500),(3,32039854985043496312889349),(5,6287759922768338561930628631150596),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,810728206269186100),(23,66498889919009148279898245),(27,990895282853200005),(35,626472621802425019665935425561),(54,8892407130847169839230),(68,92369178460297),(69,131956429430928),(77,74961518311344329976971412),(79,837764099563708551),(80,1253416),(85,9076838540038198648975),(87,1148531716178313370),(88,549707644132965457773498335366),(94,1121523314164293729),(103,38388006882171852031696969),(104,155037179535383),(105,12544200348019135275027),(106,2072702),(112,76776087812551869449273499),(113,117661972979867),(114,968371786755506323),(123,16711360619),(125,25389877416324768745963524),(126,999920074293977235),(138,76473118397796776538341508),(141,15089828501747556081668),(147,111225344837124888237309997),(148,105563385159812),(165,314474553079800153585719427120),(174,257519336601526065335468851208),(176,155037515333659),(180,314473646385435442613234032681),(186,15790975927630359339028),(187,1044959372659425413),(194,1004423675800354956),(195,7674638251220450508936),(228,8707908162163501007045),(229,628949711360424914528851345563),(230,4612122914324513988628),(231,169877902245910),(239,1315075283132653572),(240,1315079681447600132),(248,810742502202318980),(257,10847144917140509089798),(261,1400652473018236948),(262,126455515504774),(266,74357498236005667501695111),(269,13614165527149926465572),(274,11879637126),(283,1806001728584532012),(287,1040433780048076967),(290,1860038328989687878),(292,594278926303732231058777817224),(293,102266259734690),(300,11363685274753373192237),(302,8707908162161353302184),(307,123324527485173324740878398),(309,8744603462786767601812),(313,13209264929842041069615),(316,170427658133519),(317,14093884496541143916583),(318,999917878961578119),(320,128452426897000134244352014),(322,7047444454062500708488),(323,4868293345967529398097962876371080),(326,38387896287281850478157897),(328,1040455223477985427),(338,33853833920188962826453008),(341,8892267488468502978700),(345,72845455256526777146785932),(348,9335092931777203462164),(350,12986944728737727643665),(360,102266662445202),(362,2804229396311381688324),(370,29319919505397767626555414),(383,1950092726867640342),(389,16711360564),(392,105564391800885),(400,170428396429350),(401,631419546256495266526410383522),(402,126035017979635242799349786),(403,314470926191642825358326612016),(404,9298023808193998979227),(406,76774980764684476340158606),(407,1144046262788087982),(408,1108009767241474203),(409,1126006022332702901),(414,67102504206532578171371670),(416,106115557081250),(419,139100905914530),(427,139654688678014),(435,140200551743650),(437,1842008532686258180),(445,80273342496835),(447,188022797295683),(448,520008283728157126389241886842652664709124),(449,3652860698394811244615),(450,887298196832829572),(451,896305396087570564),(452,950348591616016516),(453,124804368744580),(458,810742502202318983),(459,1459212463857246212),(464,116561924366468),(474,262474119257666047147497807878),(475,12027736550504854511622),(477,74357129229057803783684231),(480,75264709141079201391853694),(481,126457663250566),(491,15053020595190753755202),(493,923326993851793540),(495,138555176689788),(496,932334193106534532),(498,14020088513050473570349),(499,986377388634980484),(500,119860593524899),(503,99135754550044025355288644),(508,128452353245149422426816524),(520,8701468188776658409987367395074069),(524,15237582624165011775561),(525,13577312602189103489072),(526,1842030525603495980),(527,128452427041132916653998094),(542,10330568516987066195975),(556,1071984270166769830),(557,923346238124064922),(569,99136086640987943144570948),(570,981902380739747986),(599,279805582297442758076450619465),(601,113260906021007),(603,999917878962077846),(606,3121521),(619,69823731201487537983512728),(626,99136086609449551411879943),(627,3813849430261572487108835267719996109708509204),(633,9371954918370892693659),(634,9150274191577006022788),(635,1783483730447679532),(670,2150173131189928839054456693186604),(671,311992929939422362203222278210),(675,75264192600716641195188359),(690,1069688397489406025485616136230),(704,27112816739),(715,124826276857169123925016614),(720,11474343244840013709350),(722,131407277514886),(723,1044959372122824868),(724,127558517104804),(728,123314344747336099095494722),(730,83572547723273),(752,15385134050510213890067),(753,1639378441399271468),(754,15386372553602887204914),(755,1144052860663316666),(761,1639371844329504812),(762,13503584176538181550126),(770,68010194893611054185111712),(771,1135039063399170220),(778,14093884496543895789647),(780,13503521126143398363182),(781,4169450589554852831249),(782,63477573957288180182837350397078986774),(788,1148555360443424943),(789,5172633493308612027649046307143830),(790,1144046262788145326),(791,1144045712428351662),(794,3449113),(800,15680241429891399680048),(814,1927607717301207090),(839,3210102804130436554759),(844,108210298332288151586324518),(846,309519165997544756919897989124),(855,810710061843882036),(860,628947897750361596845895303334),(861,140203907670182),(867,1148549311787319474),(868,138555311251631),(869,1148555359436914863),(890,1860038328989302806),(891,1751936540138848260),(892,1769950938648330244),(893,139654688088190),(894,1265540635704983572),(895,124824616366432827151122451),(896,1823994134176776196),(897,9076770979996205498463),(898,756683907134595081),(899,15385147558008749203476),(900,117661570228391),(901,29319845686869884097691656),(902,7674638263316085088398),(903,3547445),(904,1481701871268839432),(905,15975317239537992892433),(907,3481873),(908,3514641),(909,1751958533056086060),(910,1769972931565568044),(912,12618036865012607426579),(913,122609976475774),(914,9076798001593164652694),(917,170427859386390),(919,3514649),(920,3547417),(921,119860593524808),(923,3318043),(924,3350811),(929,3318049),(930,3350817),(932,3252517),(935,3252519),(936,252559716987521837668862312452),(939,2892073),(940,3481897),(942,3547433),(943,14352044320389790793794),(944,14499618272979467206722),(945,14610298737421724516418),(946,14794766178158820032578),(947,1819512527466643500),(948,1013430876867567764),(949,14942340130748496445506),(954,279803768798001336046537932822),(955,11400650838089163833364),(958,103915996954786),(959,2548009),(961,3137847),(964,3547447),(965,38387564200847579160395849),(966,117661570228367),(967,132506990731428),(970,80273342496875),(971,3187015),(973,3252549),(975,3219821),(977,32040297801484556246286402),(978,1472713363241877508),(981,3023177),(982,12950091770787864870978),(983,2941257),(985,3468379745756368805908),(986,26643054691),(987,139104932757588),(988,27381252195),(989,1878068121400131634),(990,1896082519909613618),(991,756685010740740136),(992,729663412976517192),(993,954843394345042004),(995,13614165527149926465544),(996,4612100396326377136148),(998,1787965337157812228),(1000,972895731307806868),(1002,140204444483680),(1004,93098061391700600899706884),(1006,105562915258500),(1007,1134987379439861884),(1010,12876304794493026664514),(1012,12618036865013211799574),(1013,1143994578694602878),(1018,37783433282889047305846804),(1019,1080944183911415920),(1021,963850593599782998),(1022,1035908187637710950),(1023,684627416702812184),(1024,21104030014092485154287791127778426921),(1026,3449191),(1027,3481959),(1031,1008886589873487968),(1035,140707112114672246259267406235667388814710330004125382961317199876),(1036,80273342496840),(1042,3481969),(1043,51177427936563469212387987540404125700),(1046,1860053722890649650),(1047,136354073264332),(1048,117277168079803543099482116),(1049,14130777969297078075414),(1050,983027757818548728225922727940),(1051,8855473082259450224692),(1052,15385395272484083482706),(1053,279807093712985176152765308945),(1055,14056927951404959334448),(1056,115461677079162465094197310),(1061,14130714927699797540944),(1062,32039670540121858879045636),(1068,8855121781692070961176),(1078,138554573168781),(1083,67),(1084,99136086640987943144554504),(1091,981897982155882520),(1096,1121518367436087446),(1098,9187550532977523703905),(1100,9408960992110882447510),(1102,1013422626436186257),(1104,27808430103891370167140360),(1105,9187514495383337353363),(1107,37480722203628425615786028),(1109,7674710322558450933896),(1111,596753900130835802982527934599),(1113,31133234447846165530746900),(1115,108202919607636519910301769),(1117,257520848017045989605989679112),(1118,10330568534579856220180),(1120,12617996332616565071891),(1122,170430141087763),(1124,15385147574503101579341),(1129,14094316844858177626215),(1142,2150190453584585897409895756611588),(1149,139102718173331),(1155,869296994543485073),(1162,38387564200849228427763744),(1168,1787965337627713540),(1170,1720444883154198590),(1172,123314603042287727034376258),(1174,9261373529272213880982),(1176,16980336855),(1177,14429888659),(1179,1116998822943662096),(1181,136349240836228),(1183,732948758678933967724783665156),(1185,11438305440071300743187),(1199,990909028627644563),(1207,981902380337037398),(1214,1008926177124515936),(1226,10330568516986596392967),(1229,1144034165945630846),(1236,12618036868861838114889),(1237,1139548160517644476),(1238,990912327162527892),(1239,15975348768584749072392),(1240,2892057),(1241,29319919527889374464344072),(1242,309514329740841444447195701270),(1243,1720444885033271358),(1244,1540282755446382614),(1245,779213455983067284),(1246,114860497212369227316109380),(1247,1720444882952806462),(1248,108313439240333),(1249,11363577188362316300313),(1250,1387155418501259289),(1251,9408812373322977894598),(1252,3383639),(1253,2810185),(1254,1481735960290443286),(1255,3800452665382795550742),(1256,3383607),(1257,2547993),(1258,154485544861718),(1259,2287634973514098982932),(1260,3136225744846726570006),(1261,3416445),(1262,37783101264009320020279328),(1263,37783433354953239219109968),(1264,37783433354953239219109920),(1265,923346238124015764),(1266,972894631594459229),(1267,51510160965148391581751650419803832326),(1268,131401304367238),(1269,1301598570319036460),(1270,14093884498193834369086),(1271,13577312602188096593959),(1272,1589840493758890006),(1273,1544804497485185046),(1274,1540282755446104086),(1275,990910679572709509),(1276,1130524467246309524),(1277,170428463489046),(1278,1531274456680013844),(1279,1148536666665402521),(1280,3383679),(1281,3137917),(1282,1337586683192967176),(1283,309521886228302930912586989648),(1284,3137889),(1285,16980582496),(1286,138555176222816),(1287,16711123040),(1288,106115691282594),(1289,119302649348120),(1290,31133234447846165530722324),(1291,16644317280),(1292,16711360552),(1293,17114800252),(1294,16711139452),(1295,89464679944432381115809817),(1296,1724931989905735712),(1297,111229919670204060412805168),(1298,3023157),(1299,17114833144),(1300,1032316),(1301,13245226163519336554518),(1302,13208364209916567248966),(1303,3416405),(1304,29319919527918515348176916),(1305,15637938216),(1306,609138741206458775317888958597),(1307,3514721),(1308,1878030185027371028),(1309,327704),(1310,3449173),(1311,115465033918161135642271766),(1312,1139529467276443796),(1313,855768601864618126),(1314,1387155418031357977),(1315,136905774579798),(1316,990898033511268492),(1317,3023207),(1318,8117414159882596286597),(1319,1855536379099480096),(1320,262470492037476332793191841836),(1321,136905372631124),(1322,138555176460412),(1323,3416373),(1324,8818584112559427944598),(1325,25692699239112873404039188),(1326,29319845709414273399390228),(1327,3514709),(1328,9297843613625530097688),(1329,10805780576),(1330,1013428677844189334),(1331,3383655),(1332,170428463259667),(1333,7305586271207541497895),(1334,1139538264241578153),(1335,115465033918152339079282710),(1336,84122774044758),(1337,5071218969409758505846759375388806),(1338,124825649627337670324174870),(1339,3121461),(1340,1391681012522254396),(1341,999903581149773966),(1342,94002542782191303694172220),(1343,9371909852130196578344),(1344,99136086640974748803276808),(1345,1044959372391325892),(1346,127558517137613),(1347,8855482114753982767310),(1348,9187514498681872752846),(1349,549710061984541633888419692678),(1350,2531625),(1351,628941247698974383220416757902),(1352,1540278906014556182),(1353,9076816018191838306482),(1354,210560637878310),(1355,1387154318989631508),(1356,1384472),(1357,2271904730338006202848682145497134),(1358,9335160511064878760114),(1359,14093884496544566927454),(1360,8302034716959037333646),(1361,314474553079809160784370073648),(1362,3449175),(1363,3137879),(1364,38387564205347329960124424),(1365,136899398631448),(1366,3449161),(1367,2892105),(1368,257520848017045989606123896840),(1369,257520848090832965900962103304),(1370,4686022485557972975654),(1371,3137895),(1372,37480722203628425615786033),(1373,12987079838376621940768),(1374,314466089898014508338383159316),(1375,127558516318277),(1376,262470492258846274375257702404),(1377,9298240004618700030148),(1378,136904701427878),(1379,3449129),(1380,10957874947021486030896),(1381,999903580948422798),(1382,1589839396126556220),(1383,37783433305410893599178784),(1384,154484739457046),(1385,76171182117836391251017861),(1386,169328817643556),(1387,11990861078954968186946),(1388,12618144956902162448454),(1389,1139548159443697837),(1390,8117414164280642797713),(1391,314474552489432276285918773270),(1392,2793801),(1393,136899399237656),(1394,139104932266008),(1395,8560307158836116242568),(1396,140202498285778),(1397,8191210140627239051399),(1398,1139538264241840292),(1399,8117414157133347430533),(1400,170428463489062),(1401,95668787273862),(1402,109413085282471),(1403,1318928),(1404,1724931989905834064),(1405,3514711),(1406,2810167),(1407,3210116313278843133972),(1408,1117019159009239113),(1409,12581147876616525348872),(1410,170435509895190),(1411,74357239914028594649227462),(1412,126039077001996564177502228),(1413,999905232900243598),(1414,37782916796576829731733536),(1415,117661570228358),(1416,37783433354950489835978772),(1417,1540282755446382662),(1418,12987016787981905764384),(1419,12544200349122673680409),(1420,37783433305411993916112928),(1421,9076811514592278274246),(1422,1148555905367113890),(1423,136903560339542),(1424,972894631594008597),(1425,3468379744108309430294),(1426,3468379737511440990233),(1427,3468402264857574031380),(1428,3514697),(1429,89766911538974567040581640),(1430,61147003104704681136571173945312116802),(1431,21104030009139818081447655068085469228),(1432,136903426121812),(1433,12987016787982039588881),(1434,124830778394160509066338329),(1435,3121493),(1436,574472488588319747308102787092),(1437,114860497212360430753120276),(1438,8117414164280978440340),(1439,1711498158918287452),(1440,314470925933311835585707646984),(1441,136903559659572),(1442,124825428261900238379884585),(1443,139654688317566),(1444,139654687866932),(1445,1148539963320828054),(1446,10330613552982870114321),(1447,16710697012),(1448,9408947481861890392262),(1449,14020088513049064480837),(1450,277331515939624790701357154348),(1451,1531305793096949828),(1452,38387564205356127059689510),(1453,139654687866992),(1454,33853833920188962826395664),(1455,1720480069539807342),(1456,99136086609449551411879944),(1457,99136086609449551411879961),(1458,990895284665188492),(1459,136905372467326),(1460,15385147558010427047996),(1461,13208337187768711561257),(1462,279807698323500492044639010848),(1463,2531609),(1464,38387564205347329960124464),(1465,16980582472),(1466,756695457309204614),(1467,11363577184513824161817),(1468,126456723021929),(1469,108203546882508916916019270),(1470,2793753),(1471,12544222866021097775172),(1472,3481929),(1473,9076870067985173766183),(1474,8707709976289488437393),(1475,1261030437799796743),(1476,138555177181308),(1477,138555176222832),(1478,999903581619536019),(1479,2810165),(1480,1337586683192983560),(1481,3210102802481169088534),(1482,9076838540034976899143),(1483,3210102802481370415129),(1484,309514329408786528776199782420),(1485,9076843046387409543207),(1486,314473646385412920766806753312),(1487,1080981565830127687),(1488,9076843046387410083975),(1489,855771900198109279),(1490,309521886228293921512698118192),(1491,309521886228293921513503588400),(1492,12101951378660031799304),(1493,12101573059248096878609),(1494,314474553079800153584981114928),(1495,1085494518219325606),(1496,99135754491495030840434705),(1497,9372026932528314458153),(1498,7674638256168252801159),(1499,990910679573217461),(1500,111225861386506744800010288),(1501,8781650092566125265041),(1502,8855391997672062066729),(1503,74357719601440902302277839),(1504,1108016365787996358),(1505,12654934852911363571720),(1506,7969952822021810364549),(1507,1080969473349263401),(1508,1720444885033402430),(1509,1139529467276443829),(1510,138004548583588),(1511,8117540287063797440645),(1512,136354408882380),(1513,119860593524928),(1514,1396143375027191815),(1515,1121517267924459668),(1516,8191322747111268819079),(1517,6494033124651959435400),(1518,119861063303365),(1519,626467785914823264191076696196),(1520,10330505466592283009046),(1521,12987070831176964505632),(1522,3910984495093021786156),(1523,4649056922774018572332),(1524,208915598762076),(1525,972895730905170070),(1526,1711436584052031547),(1527,9408965508355497582782),(1528,1117014218254229710),(1529,136353871487108),(1530,1720444884831576111),(1531,874052166588616535034426499080),(1532,170427591024662),(1533,14093884498193632993367),(1534,13208337187768711176199),(1535,10330559509787811454981),(1536,170437120507942),(1537,2576128491667288936085707345477676),(1538,168797668150216573936684183442075429158916),(1539,210015244607582),(1540,210015244501051),(1541,990910129817288852),(1542,99135754491495030974652441),(1543,99135754568059523376398344),(1544,108312969494662),(1545,10920940888539839766533),(1546,626467785914823264191076696199),(1547,15680200863405396246536),(1548,990910129817288885),(1549,972895723387936791),(1550,14093884496543492988990),(1551,1720444884026376251),(1552,66800826171964430826479758),(1553,11363577188362718978073),(1554,8892262985418631422092),(1555,1085494518219399313),(1556,15053047628335000698926),(1557,257520848090887012944982867976),(1558,31904392823341754881065383751741415456),(1559,9408947493957323702462),(1560,9076798001594171441302),(1561,108202698242201285109817351),(1562,299484210213223333887750577621363996172296),(1563,1531292598890307652),(1564,139104865722574),(1565,9335115471767049961634),(1566,9150557956290641444996),(1567,257515709381282286892631638024),(1568,10920940922624901677064),(1569,136354073264205),(1570,8301732974134400450693),(1571,999917878961037335),(1572,7674638256168252850309),(1573,66800715491499987898056844),(1574,12101960436988187844616),(1575,846764701211787357),(1576,2941239),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,122609976574144),(1580,1080987069898653895),(1581,1265564827913945120),(1582,29319919473846178935898120),(1583,986391683225780364),(1584,74357498236005667501834374),(1585,1589821251701473300),(1586,13023869716791220813832),(1587,1144052860663341242),(1588,69823657410009289765077124),(1589,38387896273767753061204000),(1590,1720444885033402462),(1591,8117490733720645304465),(1592,7674638264415596716172),(1593,6493974569610130817159),(1594,1589840495839526974),(1595,11474343210751126437896),(1596,1144046262788169902),(1597,9076798002144061571143),(1598,421967749342159459622477478531062644752388),(1599,1022438075987951764),(1600,4169428084752600719427),(1601,1148538315999994054),(1602,9408961004756541432034),(1603,12987016787982040137801),(1604,12986944728737324933137),(1605,314474553079800153585719410768),(1606,67102983767830900373586054),(1607,40878426359450087458638480498427609236),(1608,1540298698834763798),(1609,7010550965915685666961),(1610,980480550969046753614878007362),(1611,609136020532996765652402487430),(1612,1585320401457225760),(1613,13208377720165357969481),(1614,14093884491596093440062),(1615,279807698175895011507852148768),(1616,135805256892580),(1617,1085495068713197741),(1618,465523892125557326400555437718122614956036),(1619,279808000370424893023302664236),(1620,129757943226564),(1621,136905037242564),(1622,911199133069215622283706105925),(1623,136904701165639),(1624,9076770979996407218326),(1625,12618036868861838041110),(1626,136905171460193),(1627,314468809833471633322033012780),(1628,31435871731117794965897241),(1629,314473646385435442613838397520),(1630,314470925933311835585707712529),(1631,99136086640974748669124625),(1632,15200585535083281694728),(1633,4612122917624860639254),(1634,1531276106215890964),(1635,1540278906820018201),(1636,1126035162276708530),(1637,169328817643540),(1638,990910679573217413),(1639,136904700715105),(1640,1896066026362781764),(1641,8191286718315256610966),(1642,8191295734861366821014),(1643,1044956623343747236),(1644,8523368657784919343254),(1645,8560307171481238175876),(1646,8301967182757513920662),(1647,1139548159443837116),(1648,9076770979996205965462),(1649,34714098371530974360876913147404806476809793323014),(1650,990895282047778849),(1651,1855516035382657044),(1652,8707854109071898083473),(1653,15348159470078624301064),(1654,972894631594926228),(1655,15089819494550180372486),(1656,1878068121400131637),(1657,1544801748974714930),(1658,572019281995890755),(1659,1950087779065298964),(1660,9076798002144061571207),(1661,8191327264457945718919),(1662,999917878962151559),(1663,1121518367436087431),(1664,5152341178370962201361577613508743),(1665,9076838537839242788999),(1666,1139543212446990500),(1667,8744680027829260558468),(1668,257517825333530544712202788872),(1669,38387453493361538668937248),(1670,10330505461644010897425),(1671,139102651064473),(1672,11363464594523139973161),(1673,1130525566757953671),(1674,8302025731202339782804),(1675,1855516035382657060),(1676,990910679572709523),(1677,17614238560735380151456110419145769004),(1678,463918595878305799),(1679,1013428677710069908),(1680,1013431976714764496),(1681,1013431976446263501),(1682,1135039063399170237),(1683,9224385468831423414426),(1684,9076798003793396162695),(1685,1126036811544150194),(1686,1121517267924459673),(1687,7674768869354546274440),(1688,8892253978219376681096),(1689,1148517422460141730),(1690,990898033511317652),(1691,262470492369558262365773406226),(1692,1108005919353659542),(1693,9076798003793396162710),(1694,8560239617486827618436),(1695,13577871053491303743536),(1696,98967322140813),(1697,309519165997544756919495245870),(1698,12618969113984703447062),(1699,262474421489161483201370275844),(1700,119311306506264),(1701,1144046262788145329),(1702,140203907670214),(1703,71939646596776409689276550),(1704,136349710721158),(1705,262463237744553761983627837444),(1706,38388006945224996063715360),(1707,887308094182588581),(1708,38388006954232195318456352),(1709,108202698242201285311119367),(1710,15385147560759206117436),(1711,1860038328989499417),(1712,2793783),(1713,14020088513049064284205),(1714,1017926228882333860),(1715,111225344864159682557190192),(1716,15385147558008279416877),(1718,136905774579814),(1719,38094177722501464247414740764490973295136909443078),(1720,279805884528888644087987830792),(1721,10330613552982870097937),(1722,954875284410507429),(1723,124833028351989302738337814),(1724,4686022494354066022438),(1725,130881457479341632779501590),(1726,127558852313197),(1727,1044959372592316565),(1728,631423777755100336306609701014),(1729,9261373532570816012438),(1730,15237506058024618049574),(1731,12544348973408069525524),(1732,609138741206458775317888958598),(1733,74357498236005668575559814),(1734,572024229797994543),(1735,1148554810352263394),(1736,1130524467044843668),(1737,1080990361453142057),(1738,136354543165644),(1739,1067474069577007252),(1740,67103352950413652806238343),(1741,262472305979671137239970709570),(1742,549710667369995814319500083332),(1743,111225344864159680141066285),(1744,8560329705974398263431),(1745,119687567288493311217205314),(1746,8744770122914773704864),(1747,262470492295739760873408970758),(1748,1396163717401845785),(1749,20771337592410081520240228794185924652),(1750,117661570228361),(1751,13208364209916567142441),(1752,9076870068535266394247),(1753,999919526551486614),(1754,4686035998007800537161),(1755,1396172513494868009),(1756,8707908154466382413956),(1757,10330559516384411435016),(1758,11363433067675876753413),(1759,886403455692537632954362961961),(1760,99135754595085519656919108),(1761,8191210144476200812679),(1762,1860038328989302809),(1763,12618144956902162350105),(1764,89464347790445215167488017),(1765,1747442840008957956),(1766,116561924366485),(1767,103374594950228147397926934),(1768,8707908162161353261224),(1769,1540282755446358035),(1770,2576128492272046993798198600974340),(1771,1319612968828518444),(1772,1711436585126027349),(1773,1396172513494843433),(1774,89464347903039054343864345),(1775,846758103202111521),(1776,2292169806059954773563903186337800),(1777,314474552969101674194794111049),(1778,12987079838376689066064),(1779,106390158108042179981795401),(1780,10921215642752396894216),(1781,4612100396326377136153),(1782,126457663250575),(1783,569519521424225365397653946518),(1784,14647043593583743655945),(1785,262463237744553761984097738756),(1786,1261025489527668755),(1787,990898031632220300),(1788,1387177408666705956),(1789,99139259480959275338375193),(1790,33853944816841031409844268),(1791,10330559500991047294984),(1792,222657547345936),(1793,262472305868936625203332784144),(1794,99135754491495030840434713),(1795,2150098843603384418182525842767876),(1796,2576170584953281332432423753203756),(1797,8276094665860639745236720700375072),(1799,1711436585125765173),(1800,517249969098023311461261407400700556984364),(1801,119688342123810798424244268),(1802,14093884498193834369118),(1803,21104030014093391959346481739516624959),(1804,13577312605488242360365),(1805,262474118076930293647676858374),(1806,12101532538946816909380),(1807,65287897906426778783719557),(1808,116561924366483),(1809,120960776315013),(1810,8117454704923626340485),(1811,13208422760010325221414),(1812,140204444541135),(1813,4575269945379467411500),(1814,111225344837124888371527727),(1815,14647106643978392584196),(1816,13208337187768711503919),(1817,119989023840511190087385094),(1818,89464347790445215033270289),(1819,10330361342607443001351),(1820,945862663279975253389777682526),(1821,111230030337156604477898832),(1822,3023159),(1823,855786744276238478),(1824,12987016787981905371153),(1825,7305658334849832984711),(1826,227056332455986),(1827,123315119627687931564097602),(1828,116562259910788),(1829,99135754568056224505733137),(1830,7305658333200229924999),(1831,136347025940561),(1832,279807698175895012607363776544),(1833,14610330271413866733609),(1834,1639378441399410732),(1835,119688268305299409180672066),(1836,1589788262325731348),(1837,1711436585126035507),(1838,8560307184677793996933),(1839,132506990731460),(1840,77078245480481981489340606),(1841,10810300992229699100713),(1842,1860055372158091323),(1843,1315111018065862660),(1844,1639371844329504829),(1845,15238798601013210791986),(1846,1135026966690889852),(1847,981897982156013608),(1848,1459217412196442116),(1849,114859316620739711664037924),(1850,3911169165218134999084),(1851,8264952076524132671509),(1852,1540278906820042759),(1853,8855247886883912065045),(1854,6494042131851214160008),(1855,139104865493118),(1856,76472675441733133845823633),(1857,99136086609449551411879953),(1858,111225344837137533896097839),(1859,99135754514013029111234565),(1860,15089819494548301324294),(1861,14093884496544566591535),(1862,945897415875457571913424764975),(1863,2150145887743171664255145149112326),(1864,1067455377946484898),(1865,8117526762517664243845),(1866,75264155684703894810968198),(1867,1022576859608069559575017365508),(1868,623994323909180582197724250245),(1869,8191286718314249896081),(1870,812122821762973230237036380165),(1871,4021867623168180912174),(1872,314474553079782138635239276582),(1873,72544367756494956485935258),(1874,103670075013913113367658534),(1875,9187289257670024634420),(1876,7748497017140850126479068299509812),(1877,136349710737540),(1878,74357830281905344559308966),(1879,136354543149262),(1880,1117016417277452433),(1881,8301967182756507205777),(1882,140204377366732),(1884,71286747986509816996559848368960094228),(1885,770030744179842629739735072788),(1886,62568921720526574835605640),(1887,9076843046387410321519),(1888,1121522764005490790),(1889,123709890871443),(1890,139100905963572),(1891,1927609368179474524),(1892,7231902889799566033029),(1893,9150657044827889516646),(1894,574473999745594265594571169812),(1895,111225344864161882050240585),(1896,76171182117836391183908996),(1897,10367538587771379171336),(1898,103669226315049890379669511),(1899,815249950523097250),(1900,10330505457795518857223),(1901,124830151204862002941583385),(1902,262469585601321000657611857940),(1903,9408915964910768808070),(1904,136349844816004),(1905,71939646596769812619509894),(1906,136904231428192),(1907,76171182140351090248646804),(1908,16912449632),(1909,2576145825548512370900123770863624),(1910,2535563671855448907461402672087084),(1911,990912325283381388),(1912,4649056922774018555943),(1913,767560909431247135197869998102),(1914,51510140682745134901314672666249207830),(1915,38085775481295445602770983),(1916,837764099563724943),(1917,1044962121438535813),(1918,76775054650753708889211015),(1919,1873567272162541630),(1920,32039744336098754963087385),(1921,990879888884990013),(1922,4575269945379467411493),(1923,4575269946479180365861),(1924,1400689311288639550),(1925,136904700387367),(1926,990895282853142668),(1927,76775977105068577468563553),(1928,15200626083974951534672),(1929,2150150845246021596846513356718100),(1930,16980385984),(1931,1022438075987558469),(1932,3456759799952514301658410600266530623431262212)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596219,get4 s2596219 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596219 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27242998ccf147d 0x282c02343179402 0x32be6578dc6999f 0xeb474a8f17079d) (w 0x1e2417d8751008a 0x9bc1028caf0fb6 0x4fc44d885d1d02 0x379c2b784fb033a)) (q (w 0x484073849b088a 0x32243d3830d10ee 0x16541078e970fda 0x3a407789170a66) (w 0xc34484830d0582 0x279c7298220995f 0x1f6c4f9878906b6 0x2aa41d688170f9a))) (q (q (w 0x1e9c03d85c116c6 0xc5c46785250ea6 0x3bc0738913122e 0x484299887701d2) (w 0x28041c04317995e 0x1b8c18b43819392 0xae40238ccf16e6 0x284215cc0470dbe)) (q (w 0xc5e0df836f0e1a 0xc15c87b7008d 0x205e2e08e048573 0xae402386e311d1) (w 0x21dc1608f18808f 0x289c02389a48573 0x32be186891c944f 0x11c513869f1439)))) (q (q (q (w 0x289e62d8144808f 0x128a62dc0471115 0x35ae29b8ccf88ca 0x21dc37b871f01f1) (w 0x190c2f78e1281f3 0x1d8c72984410c8a 0x1c7e2338dd28bdf 0x3e26e9c1a71d01)) (q (w 0x11c57240cd819a 0x7d457840f998b6 0x28c0604c5b86ba 0x384e35e871e9c1b) (w 0x3a061fd84250031 0x30a25eac12517a9 0x1e246db4c29883a 0x3ade37d888e9d2f))) (q (q (w 0x3c5e0a08b6f1995 0x6625e1cbc3094d 0x29c75e819109e6 0x3c660908b4c89e7) (w 0x3c6e433807712a1 0x2b6278ec46b0ce5 0x139c6af4ad98cb6 0x1c9c52b89d11392)) (q (w 0x3b4c0a344e78e52 0x1c4638883d29da7 0x2e4c17d86570b41 0x2c1658285b28b43) (w 0x48429984e71179 0x32e432d85a089cf 0x3c7e0fd8cb98242 0x3c860fd83ab1971))))) (q (q (q (q (w 0x189c10483bd0b6d 0x3c9633184969e47 0x163a105c20b1b51 0x1bf445e4f279bd2) (w 0x253c2de894a8dfb 0x16ec46e4d939b26 0x3ca66c988e111aa 0x50a5bccb79122d)) (q (w 0x16fc7904f2b81ce 0x3cb602d81989e43 0x1e2a1a9c3531d89 0x165a146c28d0ca6) (w 0x1f94286478b83f6 0x46e037811a8a1b 0x186635f827f0c31 0x16442c985830bad))) (q (q (w 0x8841c685e903b2 0xa8403c8bb10c8a 0x2ec60548a7a8fcb 0x38ea717c1231c5d) (w 0xe5a71dc5d90bb6 0x3b161e983cd004e 0x2c161d1849f1609 0x3cbe07780e906d5)) (q (w 0x34f2798c52b0519 0x11ac5744f338216 0x230623388c095d3 0x299c53a82f50b45) (w 0x38d61508e349e6b 0x1c262d687090b5d 0x16422c4c58905dd 0x246279bc1ef073e)))) (q (q (q (w 0x1db279cc6df0dca 0x13bc2944f3b8e36 0x5e41fe85771e7b 0x25322bbc0c90306) (w 0x3cfe4c88e3b088a 0x38ee4c884451c75 0x14142dd8445140d 0x1b4436a89971322)) (q (w 0x3d062ed85df0bb2 0x16b25e0c61f1781 0x389424c4f438b8a 0x3d1e5ee84909e8b) (w 0x244a7a4c45d097d 0x11145ce4f4b861a 0x2a5e54b8480973b 0x381a7a6c0f30281))) (q (q (w 0x143c2be4e0783ea 0x3ccc2484f4f8a86 0x33542be4f338932 0x17046b34cd58a96) (w 0x3d4e1fa85f29ea3 0x3bc703892105f5 0x16b27aac2c101d2 0x3ae257ac5af15ea)) (q (w 0x296a75cc72f14be 0x19ca7abc1dd0726 0x25127acc1d503ae 0x25ba7adc86100ee) (w 0x19b425a4f5d8bfe 0xf0a650c58f1942 0x24b27afc4210032 0x1844362492d8cbe)))))) (q (q (q (q (q (w 0x9c2424f618a6a 0x1fe439880f1028e 0x2ba2013c7ef145e 0x16ec6e04ae98a2a) (w 0x51401181409b83 0x8041d98cb88047 0x163c01a82308767 0x160c7a14f6383d2)) (q (w 0x18435d4f438cee 0xce468846bb9a9a 0x1da608887689a23 0x3d9633286710969) (w 0x3d9e1c383890969 0x178a3f2c4490fc9 0xa322f1c41d1026 0x17142c74f698a66))) (q (q (w 0x1a343458d429ed7 0x1dd61d587749edb 0x36aa7b7cca70c75 0x14dc4d44dab8672) (w 0xb041054f7188ca 0x3dce36a89a68417 0x3dd60e981d70b65 0xfa266dc5cf19b5)) (q (w 0x3c3c56243e98a22 0x1f72787c24103a6 0x3dde00b80110036 0x348a2fbc5f70f1d) (w 0x147c1f44d2388a2 0x74c00b8d8a87d3 0xfcc1f74d8b83ae 0x14ee3d6853a87df)))) (q (q (q (w 0x1eb60eb81d10b19 0x2a7bcc5ff0b21 0x2e16080ed01ea 0x19f421684311b01) (w 0x3b47194d818332 0x3dee23184809c67 0x195c2308e3114a1 0x24ea44fc8b9113e)) (q (w 0xc3c49d48b98996 0x159c29584b49c63 0x14ac63d4f7d8746 0x3dfe21083c298f7) (w 0x179c1f184f11511 0x4400d8e309f03 0x38c67bb886f002e 0x16a60eb81d10b51))) (q (q (w 0x24ea7c1c58d0c0e 0x3e1600b801b0022 0x5046f8cdf1028d 0x75436388949f0f) (w 0x3dd4197846903ae 0x19dc12081d7112a 0x9061d284a683ab 0x3c3c5628e29161d)) (q (w 0x224a7bac1d3002e 0xeac78f8f89861a 0x3dd43fe85bb1c62 0x5c008801b0c62) (w 0x3e0a7bac49b1136 0x8ee0eb81d10476 0x4400d8f751275 0x2ea46054f75802e))))) (q (q (q (q (w 0xa8a5d4c0e7027e 0x1b644654f3b9e76 0x17143fe8e151f07 0x6c31888c70476) (w 0x232a7c5c0170022 0x2b143fe878b0da2 0x4400d8b630746 0x3e2c7c481d3002e)) (q (w 0x1fb43f88a01155a 0x230c44d84450ace 0x1e9c5008f8a83a7 0x1ec248838d10f2) (w 0x1f0c3df84c308d2 0x231c11d85050ba6 0x1fec44d86310dc6 0x5c00d80111eea))) (q (q (w 0x74e0e984fb1186 0xe827c5c30f10dd 0x16a42c788b503aa 0x4431885b90b76) (w 0x74c0eac1d703a2 0x1fec461889b1f16 0x5c00d80111eea 0x22d6631856683a7)) (q (w 0x4400d86d91275 0x179a631c89b002e 0x19e45448f5907c6 0x6c49d8469048e) (w 0x24ea544c0170022 0x14cc3fd8a891e1e 0x6c3188c631196 0x74c29580170022)))) (q (q (q (w 0x226c37188c283a7 0x307a0e9c1d31513 0x67c52e4c1f86b6 0x3e2c03d8f8898c7) (w 0x3e261ae8d429e1f 0x26f27c6c9fb003d 0x3e127c7c38f0bd6 0x3e0a787c89b1e1e)) (q (w 0x1ff446385e91916 0x3e0e00b80110036 0x287c1288321113d 0x2da45338c9b05ee) (w 0x196c32b87890eba 0xfac3d887a90f4e 0xe341d0887902ba 0x1ff40fd8f830b22))) (q (q (w 0x14142e985c50f7e 0x75454488c70476 0x3dd43fd8f851f16 0x226c0e988a91e1e) (w 0x5c008801b0c62 0x229422281d703a2 0x7565c78cc683a7 0x12620ebc0e91aa5)) (q (w 0x1bb4458423b8a3a 0x1b5c19741d383a6 0x19dc2e28ac50b5e 0x6c0e987dc913f) (w 0x1da20e9c0170022 0x74c49d47698a3a 0x74e00b801b0022 0x17a44368f030d4d))))))) (q (q (q (q (q (q (w 0x19e426384b4914b 0x13240978a649153 0x2a2633c893a94cb 0x12fa5b4c5010d51) (w 0xe1c5a84a7194e2 0x3e3a5a8c67d0712 0xe1c5384b8f8a12 0x12ea538c49b0712)) (q (w 0x74c1c483871512 0x1c0245cc8b9025e 0x12426a9c0eb01e2 0x74c3e04f038a3a) (w 0x3c3e0fc893e8f83 0x18b27bac5c51275 0x3e0e2d985ad051e 0x3e0a7c2c4c30929))) (q (q (w 0xe1c1c586311eea 0x2a2435b81d307c2 0x2f4c182882e9eeb 0x74c1ed83e707c2) (w 0xf841828bd29f17 0x3e3e0e983e707b6 0x1efc3c5c5bd0f15 0x1ff45e9852b061a)) (q (w 0xf9c1f0882f1eea 0x1efa7c8c1d307b6 0x45c17d81fb061a 0xe1c4e88f91097e) (w 0x1ff45448bd30712 0xf9c1f0882f1eea 0x7c16081d307b6 0xc345e94f919f16)))) (q (q (q (w 0xf6c1f383e1105e 0x201c2b24f9383a6 0x1f0a2b2c7850f12 0x12ec4f384c316ee) (w 0xbec08b811d0232 0xdee160837b0f2a 0x1f0c6ddc07b1b75 0x3d9c08b84c31032)) (q (w 0x3e561c48387097e 0xdec7ca852b0ac9 0x3e4c3df85bd03f6 0xd6c7c887270ee6) (w 0x22e43ff8389070e 0x7c7ba87fd1512 0xf9c1f0882f1f16 0x22a21bdc1d307b6))) (q (q (w 0x74c1c483870a92 0x1a1c53985b69153 0x1b1436187fd0c12 0xe241c3838b193a) (w 0xc147c646c583a6 0x45c36288570f12 0x2f4c1c483870976 0xf6c1f0867906f6)) (q (w 0x3e0a362c1d307ce 0x32743fe88b98b8a 0x26fc7b08d6e94e7 0x1fb45178a01193a) (w 0x1b8c3ef4a898fde 0x47454485670a0a 0x1e543c489fb14d2 0x2a2607982c1088a))))) (q (q (q (q (w 0x7c544885714e5 0x1ffc40c87c31f1e 0x18c436284cb0986 0x1adc5e983870716) (w 0x22a44be867906f6 0x74c1f383db07c2 0x118c0348da68d8b 0x1cbc24084850286)) (q (w 0x1e043c38561145e 0x29ce07989fb13b2 0x1f0c5398f8f003d 0x45c26187ff1032) (w 0x14d425f8f6714e2 0x25f4362852b0a5e 0xe1c3ca86791152 0xf6c1f383e10712))) (q (q (w 0x12421bdc37b03a6 0xdec49d46c58982 0x1e56282856686f7 0xf9c1f086d917a5) (w 0x1fac454c1d307b6 0x31821bdc93b06f6 0x174c5614a718b8a 0x2a261c58a7094e7)) (q (w 0x221e443830f0fb9 0xf6c1bd896f0242 0x32760e983e707c2 0x365c2c882611679) (w 0x1cc46dd8886967b 0x1ff43df87e90fb6 0x18c456185c50ba6 0x7c22f83850716)))) (q (q (q (w 0x25bc00187c11f1e 0xf9c1ed83e106f6 0x3c0a3dfcc9d03a6 0x74c1c48385099a) (w 0x22e23dfc7bf0f86 0x1fac7b487fd0cee 0x25bc1c3838b0c62 0xf843df897d06f6)) (q (w 0x1f040e983e707b6 0x182c45b437b9152 0x8ee267823a87b7 0x33e21bdc37b1275) (w 0x194c25243e78a82 0x1f0634b8f1c8f7f 0x117c23f8ae11b81 0x1fa65418ac28f87))) (q (q (w 0x1be23f5c4651cc9 0x7544e2488781d2 0x276c35541d588be 0x195432d87f49153) (w 0x39ca170c77705c2 0x269a3bbca5713b6 0x22de00187f58a0a 0x15c245ccb910441)) (q (w 0x2a0e21f896f8a0e 0x2f02513c07b144d 0x2d244d24b918772 0x291c7908d6c993b) (w 0x35be29289a6948f 0x2d82395c1fb0e55 0x3c2c5b04e739efa 0x1ec3c087a905f6)))))) (q (q (q (q (q (w 0x3c844c781210582 0x381c63b82fa9e07 0xb7c19b80e901de 0x3c0c52b87771ad2) (w 0x269c37589a10b82 0x484790898f01f2 0xb4c0ec89411332 0x239c447895500f6)) (q (w 0x2cac10e4c778582 0x3bc24a8e07071a 0xb7c19b80e701d2 0x1ec52b87771ad2) (w 0x39ca3bbc5c10582 0x11143bb87a90fde 0x26646b7846900f6 0x1bac4d084fb1282))) (q (q (w 0x291c48e8c7712ee 0x239c0ec84fb12aa 0x26941ab8985111e 0x21e467b87b08eef) (w 0x2f5c24880e7071a 0x170403d81d908d2 0x1bf616086fc948f 0x30fc130826319c9)) (q (w 0x39c24c838d1aae 0x291c4bb81210dfa 0x1ddc16981d90582 0x26142e0844500f6) (w 0x223c47389a506ae 0x1dde4d2895516b6 0x32ac523cf21131d 0xf424781f104ca)))) (q (q (q (w 0x2554261897705a6 0x2fa595c8e7111e 0x6fc213c0c9084e 0x2b545b7814496b7) (w 0x1b45614c778242 0x291c65a85c50b06 0x149428a85231adf 0x25dc1ab8985091a)) (q (w 0x239c44789550986 0x125c2358d6e9ce7 0x25dc4aa888f11ce 0x98c5244d6f8986) (w 0x26146b78d5704c2 0x173c2fc858a9aaf 0x32415483409adf 0x20ec43581bf1d26))) (q (q (w 0x2a1c01980390bd2 0x7644658d3d0b16 0x239c4d085c1130a 0x31fc6b7868512aa) (w 0x355c1ec8399092e 0x2cac1ab82d3111e 0x291a1abce73123a 0x25544bb835701f2)) (q (w 0x269444787770986 0x16821abc8e705a6 0xd5a3bbc1fb0756 0x1a921abc9a50df6) (w 0x10dc17246fb8f7e 0x2b440a2483b8a62 0xd5a523c0690402 0x3e121abc9a5195e))))) (q (q (q (q (w 0x148c2484ad188d2 0xd5c64e4b2b97ba 0x10a45ee435792ce 0x11a463484bb09d2) (w 0x10bc25a44298cfe 0x12da274c67f0b5a 0x310264ec42b085e 0x12c0a24c4180f6)) (q (w 0x8546304d3d80d2 0x14545ad8012842b 0x14540094d578a46 0xee45834e738a46) (w 0xcdc7034b078cfe 0xed620a83b49e07 0x60a07ec1a501f9 0xbe2194c17b0652))) (q (q (w 0xfb41cb4f0b9de6 0x3c762a08d3a87db 0x2f727b0c5831ed5 0x14542494f6b8a9e) (w 0x8ee084823a9eeb 0x2a3c27982831c99 0x4142494f7d8146 0xd2c6924f8588da)) (q (w 0x94412782e29f17 0x160c6b683c09f1b 0x37145cd84a68783 0x3bb25cdc1211392) (w 0x15946a24d6d8c22 0x35160fd85bd1d4a 0x31a409a81331ecd 0x1c0e22e87029d4b)))) (q (q (q (w 0x1a663c488050d31 0x3e3e47486e31201 0x14ea6f6c42d1bd9 0x28047544f91882a) (w 0x14142b38f938fda 0x3e562228f8f0d12 0x3e3c3448f931bcd 0x3e3c3448f929f2f)) (q (w 0x3e667178da29f27 0x2d8c7cdc7af0b45 0x280454f4f9d8b7e 0x14cc5934f9f8fda) (w 0x3e865668566964f 0x20f27d1c6d911fd 0xcc26bdc8491af6 0xb1c70340e381c6))) (q (q (w 0x37261508dc89f4b 0x1a2457d88551d51 0x3292754c5331f1e 0x381445e8ea90056) (w 0x1c9c3d3850709fe 0x3e5c22285c11552 0x1bac34088fd1db6 0x14cc7c788f911d6)) (q (w 0x23dc03d8fa31206 0x233418788731e42 0x3aa647788ff061a 0x3e9e1ad835d17c9) (w 0x23f47c986af0acd 0x23fc7d189030dd6 0x3dae2aa8f6a8d5f 0x3334081801f19fe)))))))) (q (q (q (q (q (q (q (w 0x23c42348bd70922 0x7e7c784fb0a0a 0x281c11c85e91ba1 0x18b422285c11f27) (w 0x23bc63086090856 0x17142c18cb511fa 0x14ac752800d0dd6 0x7c35788970cf2)) (q (w 0xc344668ea911e6 0x3e3c7d189030d12 0x1a64428489791fe 0x18f234cc6c110ae) (w 0x211465b8825053e 0x350c64586a50886 0x16f434c835b06ba 0x7ec37588fd106e))) (q (q (w 0x14bc29a889711ee 0x3aa4479801f0d5e 0x23e4475830d119a 0x3e3c7d189030d12) (w 0x20cc4db401f91fe 0x20ce37588fe8d5f 0x1b0241bc167032d 0x3e3c34489ed1d4e)) (q (w 0xe4c7878da6912f 0x1d745568a691c0a 0x225c42b88510f12 0x17b462a8cb70e92) (w 0x23e447586a50bd6 0x1ec2e084450d12 0x14d42978f8f0a0a 0x350c5034ea79f2a)))) (q (q (q (w 0x225c1ad835d0d7a 0x14d4753883d1402 0x23ac2828f950a5e 0x17042228f8f0d12) (w 0xa7c3224897919a 0x32dc40f8d431d4f 0x1abc76d835b06ba 0x2aa428384ff11ee)) (q (w 0x14cc7cb8f690242 0x225c47884c311e6 0x23bc22285c100f6 0xc3c34288cd10e6) (w 0x240c47c88eb061a 0x7c47f8f8f1f46 0x3a9a00fc83311fa 0xe946e348338b82))) (q (q (w 0x14cc09086ae90e7 0x72e19881ca912f 0x233645e8b7d13f9 0x23fc00f86ed11e9) (w 0x23ae1c9893e803f 0x36c25c84f10ce5 0x37c33940db81ae 0x124c24a84ed0852)) (q (w 0x160c33f846901b6 0x10a633f8b9081b7 0x2f74276c5f91cbd 0x23be72c85708ce7) (w 0x23c66418d290785 0x23ce03880690f99 0x1aee6a686bb161d 0x1b3a47ac12f1a75))))) (q (q (q (q (w 0x28c0c948f79d46 0xebc1d38da691f3 0x19e426588f491fb 0x130c23484b491eb) (w 0x69c0cb48ff8cf2 0x108447f85289207 0x16725bec3fd07c6 0x117432b84b50746)) (q (w 0x34a604c840c9723 0x10a25bfc38f16fd 0x186436144298b86 0xf5402483b68c33) (w 0x10dc2b346c3879a 0x171c6d04d4d8a6a 0x213423f4da18b06 0x1b6c3174ea381e2))) (q (q (w 0xefc66c462f8c9e 0x2f160858bc499b3 0x12e41d1852b1565 0x35c1c34ab38976) (w 0x3a9e47f8cff1122 0x3bba0c4c189017d 0x67c6864ea98a2a 0xf4c1f683d09a1b)) (q (w 0x3bbe05180c487db 0xaa4483834116c9 0x3c3e03b871096cb 0x2f5a7c7c39f1815) (w 0x11a42618ccd1d4e 0xeee09a83ba9f2b 0x124a7cbc0790341 0xa4c3164fa39a92)))) (q (q (q (w 0x160c2e38a6c9f53 0xec20383a094db 0x221e07788869f57 0x69c48383611c7d) (w 0x38fe0f98ebe86c3 0x120c24083f305a9 0x163413482ee85ab 0x17dc45f4ebf83d6)) (q (w 0xe122fbc1d103a6 0x1fda7d6c58f02ee 0x3eb40f787f786f6 0x74e0e988be9f5b) (w 0x3de245fc46f1539 0x2a760f78013073a 0x3de60f7839d0b21 0x35927d7c75d1bb9))) (q (q (w 0x1f0400c4d6583d6 0x4343fb47c18c46 0x2f1c10f4fb18202 0x2f742c545b58b6a) (w 0x258c00189729f67 0x3ecc6838f609f6b 0x341e2e2858317ba 0x3ede20584071955)) (q (w 0x3ee619782430bcd 0xf0274fc31f1d3d 0x196c73c43c18b8a 0x15bc27f8d1a9cf3) (w 0xbea64ccc990ad6 0x1212101c2f90406 0x9fc6364d1b9d46 0x5940cb4ea3936e)))))) (q (q (q (q (q (w 0x3ef65b280c89f77 0xf0277dc5c71df5 0x153c47a43c18b2a 0x2bbe0dc8aee91eb) (w 0x2f02759c1b51d65 0x11bc1f34bc18b86 0x36062ac8d8087cf 0x13a22f1c5d90bc5)) (q (w 0x19fc75244e98772 0xf6e2dd83da9d4b 0x3a7a211c42316f9 0x176c6144b7d8bb2) (w 0x227e2c1889e9853 0x310241dc3a51075 0x6fc5b24c418b7e 0xdfe1bf883496cb))) (q (q (w 0x1dda41ac5bb1dd5 0x338464747778b7e 0x3a7e07a8f56991f 0x17ba523c11d148d) (w 0x21dc00545ef8b82 0x1f9610787e48017 0x20e62ef85dd1071 0x3bae44680f31201)) (q (w 0x350419482610305 0x21b46cb832884c3 0x16bc1418af49eaf 0x4c3fb42838c9e) (w 0x3efe0b381630c9f 0x1e8e72287a30f75 0x3f062808537019d 0x20741eb85370c31)))) (q (q (q (w 0x13843544e479c8e 0x4747444fc38d16 0x23cc7e2c147028a 0x3f1e29a8c5507ae) (w 0x1a41b58e891be9 0x25226facfc500e2 0x3d844b489791e42 0x7bc1cf811315a2)) (q (w 0x641de8bc09f8b 0x35be33b85831ade 0xd047e4c09302fd 0x34627e5c3631422) (w 0x39241414d198206 0x160c33f81ef03ce 0xa0e2e18e5f0f1e 0x36a425184150a79))) (q (q (w 0x4844e889c9198e 0x14040fd83b49c93 0xbec66384a30a12 0x27444e4848117aa) (w 0x117c3948727145e 0xed607982c10242 0x7ec1d18ac51295 0x272417d8cc703e6)) (q (w 0x484160845f13a2 0x84c75d88c49f9b 0x1dcc3e28a4505aa 0x26540a1806f1f9a) (w 0x247c4a680f3076a 0xc4a9812108be 0x2354186890885ab 0x1bc0788142876b))))) (q (q (q (q (w 0x26562f1863a918b 0x36ca7e6ccc50a75 0x3f3e2a88db3834a 0x27245cd8b05198d) (w 0x3f4e0ec8a449fa3 0x23947eac30d1235 0x3f662048caa9faf 0x1a627edc21514b1)) (q (w 0xbf27eec1fb0c16 0x283a7efca1f0efe 0x160c7e84fe18aba 0x36ec75d87270b8a) (w 0x24f44cb82c101e6 0x3f4622f81210cee 0x2ee27f1cb0f1f05 0x59c6934bb98b7a))) (q (q (w 0x19b43318a709a4f 0x3f967f089a294e3 0x3c4e09081fb1e25 0xa4c587805f151d) (w 0x3f9e197842b0156 0x31841ec800d1da1 0x3f9a7f4c5831f06 0x32d42c18fe9034a)) (q (w 0x19dc23b849b0b8a 0x3f944c186b71346 0x3fb67178e529fd7 0x3fae4c686311fd5) (w 0x1c3c0a182131489 0x26e459187db0e62 0x223477581211373 0x260c22f85331fd6)))) (q (q (q (w 0x240416088e51fca 0x48407989b89dd7 0x22324dcc2c108be 0x23944dc8feb94aa) (w 0x3eac0bc4fef9346 0x6947368ac302ce 0x39c67783d707d6 0x265c16d82df066a)) (q (w 0x1292736c477127a 0x297c5828b7f1f32 0x1dcc3bd89d11392 0x2c3c6304f9988be) (w 0x10141d0800d1fe3 0x39b40ec8f610b1a 0x1a3c74f888d1f32 0x17142c189531fa2))) (q (q (w 0x126c49e89971c52 0xb04472845f08ee 0x14b429889a30cee 0x269c7f78fe51306) (w 0x18c4480898d1dd6 0x254c7908fea927b 0x24f649e88e51346 0x3f944c185331ee5)) (q (w 0x29544d14e6d9346 0x267c73689b9111a 0xf7c4728901127a 0x14cc6a243df9346) (w 0x59c47b49018242 0x79419448f78d2e 0x3d5c655858d1f56 0x2c143d9493d8b06))))))) (q (q (q (q (q (q (w 0x268a3d9cebb15fe 0x376a4dcc3df1faa 0x118c6d34a558cb6 0x2bfe242848108c2) (w 0x30626a2c24f043d 0x1ec4d94c198a4a 0x50408d81469367 0xf5c494896e8237)) (q (w 0x25be70585310a5a 0x31b26edc5331d45 0x7dc2cf4e0b9806 0xe946074e6d8c1e) (w 0x272454882f8981f 0x7c4744a9193a2 0x2b146268f60803f 0x87c6ee81f303b2))) (q (q (w 0x23a603d8aad158e 0x384421845d19a1 0x349427d81790d4a 0xe347d5839d0bd2) (w 0x35fc7b0858d127a 0x1a7c0d58ea503d2 0x160c26385d30cf2 0x2b1e1ff8592927b)) (q (w 0x14a2626c4090a51 0x2daa668c3d907c6 0x1ddc32c865b1456 0x36b45d08c609457) (w 0x141422f847e9b5b 0x1aee71486ba9dd7 0x3762474c8e91045 0x3dce40983d70be6)))) (q (q (q (w 0x1d2a159c0930565 0x18247a84e019c02 0x3f460838e1e9f33 0x3f9613882750b45) (w 0x141c2b383f10d49 0x10fc1c78e0487e3 0x20ce2f688329fdf 0x36027a4c3a31e91)) (q (w 0xf526c0c12f06ca 0x47476c4ff380e2 0x1a9c128863c9db3 0x3fd614c8c488c7b) (w 0x18ec32182531e75 0xd2e1a5801e84a7 0x2eb25a9c3f316a5 0x1d7449f4bad8a0e))) (q (q (w 0x3fde3e685ee9e77 0x3fe62c185c31945 0x1a44163835b0649 0x39e673c8bd4864b) (w 0x3fee1a08b651cf9 0x65a4d6c5151359 0xd027fec3670ab2 0x5c60d381711926)) (q (w 0x3eea649c3630681 0x3ffe48382af1422 0x2a7a800c67317a5 0x4c466c4b7b96f6) (w 0x3e961648fa4a007 0x40164ba89b912c9 0x7a2cdc59b1b8d 0x14142405007860a))))) (q (q (q (q (w 0x43c08187f6a013 0x73607981cca017 0x2c9c17d8e451de1 0x332c0908da90672) (w 0x1e2422f85050582 0x361c3e287cf0e1e 0x192412e4d8781e6 0x3916375894e8c93)) (q (w 0x358e6888a771ac5 0x2e64394865b1471 0x349a51cc0f31e9a 0x9cc1404b998a86) (w 0xd7413c861703fe 0x9e619b8cca84e7 0xa0633e854d1a75 0x2cba2f0c2c50bc1))) (q (q (w 0x1b643164b2f8a0e 0xe643034d278dd6 0x17142c18f610b1a 0x1c32806c1f11e9b) (w 0x8e463c862d0862 0x1634134826a98f3 0xcbc7f442699376 0x17142c1867715ea)) (q (w 0x3362135c6d70dd2 0x7c24ddc3bf042a 0xb4445f500f8472 0x16340f78dd0917f) (w 0xf6456186070742 0x16b411c8209161e 0x40462c18af50b5e 0xb6a809c05f0331)))) (q (q (q (w 0x21443878aa515b2 0x121256ccbfb10ae 0xf646934ae195c2 0x374402082390742) (w 0x359469950158b16 0x17046568878a02f 0x160c44a8609088a 0xe7c7ec4cad8b8a)) (q (w 0x17142c18e5d15a6 0x3f663038dd095a7 0x32b280cc42508a9 0x214c5568cad904a) (w 0x2e04656501b90a2 0x18ec3d58b62995b 0x24241d184450b82 0x189c6e88f830bd2))) (q (q (w 0x18242c182390c4a 0x3f8a80ec8cf122e 0x9940f883d9001a 0x19dc6558f611586) (w 0x4a7f1c5c50b06 0x1b844b4501f873a 0x10147f1502181f2 0x408e11c8dd11fb2)) (q (w 0x13ae34d84eb1a55 0x1a6e749895f06f5 0x2942812c4012031 0x19b410a502782d2) (w 0xee42a28b07096e 0x40ae09a8cd8a053 0x1d8a816c84b17f5 0x3a409e88f31076)))))) (q (q (q (q (q (w 0x40c62928bd6a05f 0x45c5138c7b0e21 0x4a513c07b1566 0x60a559c51f0a22) (w 0x3e44a34c7b8efa 0x39cc666503392a6 0xc6c389b8a06b 0x3e0a81cc88f206f)) (q (w 0x278c6ba503b9fce 0x1df42c5858d01c6 0x328c31086470496 0xf02071c5830cee) (w 0x278e1c684ed00da 0x76c28485011c91 0x36ec37e88cd0e4e 0xc4dc845f10ee))) (q (q (w 0x25546bac0f30242 0x25dc4cc888f2072 0x32bc4738b47003e 0x9ac37490229c93) (w 0x5e2811c5c50b06 0x6ec0c18f3d9e7a 0x35fc48e8fab080a 0x76419a8f610b1a)) (q (w 0x1f3c38782df05ba 0x171481189852012 0x26e422f84770b06 0xb0465789770006) (w 0x39267248b47003e 0x40e61d08cdb1da1 0x20b4589868b1929 0x26e422f88771392)))) (q (q (q (w 0x278c7f14c958006 0x32543e2847f071a 0x1ee41f583dd1b46 0x1a3c7198cef0b2a) (w 0x255443b8e490582 0x239c5a3801f116e 0x25dc001845f195e 0x3481c48b79332)) (q (w 0xf0445b85c51b12 0xc23b86770b06 0x22de4bb8b47195e 0x2d1c45b90231309) (w 0x11dc4bb8003195e 0x51c6ef8484916f 0x1ec43d48731145e 0x3463083a307a2))) (q (q (w 0xe347d584052072 0x7647b0858d1afe 0x1ec4e28a45066a 0x255423b867701e6) (w 0x160c34f820f05a6 0x6740bc4b478b8a 0x92c28283311142 0x1b42fd898508de)) (q (w 0x3eac20286e90c42 0x16346bf89a1071a 0xcd40ec85c11ec2 0x1ec4e28a45168e) (w 0x232c33b8eb701e6 0x160c4aa88b708ee 0x3ada036c3c10b8a 0x3d841c6848501e6))))) (q (q (q (q (w 0xd0401e8178968f 0xe344f18cdb02ce 0x51c242891d033a 0x350475b80f300f6) (w 0x18844c28505168e 0xb4c4aa88cb0dd2 0x1cbc1e08583041e 0x232e036877b14be)) (q (w 0x2ecc43584490c7d 0x3d840f880330186 0x3edc2f4840507fe 0xa2414a8fd91ba2) (w 0x3fa419785c10472 0x1de441288cb1342 0x17141e0860900da 0x11dc33b869f0b06))) (q (q (w 0x1b610782d312aa 0x266c144c00f117d 0x189c6e885ff17be 0x18fe2c182390486) (w 0x18b463083d91829 0x1b7c435c583065e 0x19dc2e283c10c7e 0x1b44d388b708ee)) (q (w 0x3d82036c2d3041e 0x1fe41c6870f1fa6 0x32bc473463f94ba 0x1b65a4806d116f) (w 0xbba45fc307003d 0xe22082c2cd020a 0x232e0ac8fd100fa 0x205a4cdc52d199d)))) (q (q (q (w 0x3adc2f4863b0f56 0x17141e0858d0c12 0x170403683570b06 0x1bb44c28955088a) (w 0x22dc48e838d1342 0x12421e0c91d0dd6 0x3d823d5c4690986 0x1b603683570782)) (q (w 0x22545cd86091e21 0x90465243578cee 0x1142c18e948483 0x3d8411380c88783) (w 0x2a1c7d98bdd10da 0x2bdc03285831c52 0x1734686814310ba 0x242457481210aba))) (q (q (w 0x89e48d8d871216 0x35a44e88ef502e9 0x89c39487270e5e 0xb0448d89130242) (w 0x1b543688307003e 0x3bdc16e417580da 0x1e1c3bd8da905f6 0x902113c2c10242)) (q (w 0x5040a1856100e2 0x141c113872f15f6 0x48443b817509fe 0x7c48d89091226) (w 0x5d603686d1060e 0x3ecc5e985231ead 0x160c7148ae915ee 0x242c090872f1a1a))))))))) (q (q (q (q (q (q (q (q (w 0x1b4436a891b1b0e 0x1d4240bc01f01ce 0xbec0f982770782 0x3bc40b87871b52) (w 0xb04484817501d2 0x21dc2ca8307003e 0x48424d85cd041e 0x2a45ed417580da)) (q (w 0x205e39782268783 0x129a0bac30d02e9 0x3e824f1c125075a 0x3a925a3c4ff0d16) (w 0xf947084b498aae 0xbdc025800a9767 0x34aa005c2c105f2 0x1fda025c695059e))) (q (q (w 0x1bb444042cf8262 0x395c57f4c15861e 0x33c43dc87b519de 0x21d264ac877145e) (w 0x3e9417e4caf982a 0x2bd2667c87705f2 0x33c611c8cef8c5a 0x2b4c094900d19aa)) (q (w 0x134c33b85830b8a 0x147437482d30362 0xc248114ddf8616 0x407c6554ddf9bbe) (w 0xee43ee8bd31b4a 0x29941488549077e 0x6c45058ddf11ea 0xa461ac890f09a6)))) (q (q (q (w 0x243a6efcb811755 0x32bc1488e118dae 0x243a148ca99182a 0x1b5c0364e49982a) (w 0xb3e1678c689def 0x6f40f8803d04c1 0x3f6420284091ec2 0x11dc13582391ba2)) (q (w 0x17142c182d30d3e 0x18246bc426b8dd2 0x8e444f8af503e6 0x9ac4858ad3201a) (w 0x171437486d700da 0x134c14886770b06 0x392454c82d30d3e 0x3bda135cc15195e))) (q (q (w 0xc2c724826b0d12 0x30b2135ca0f195e 0x40ea148c19d035a 0xe34094829114b2) (w 0x11142e0800d022a 0x243429989091b12 0x2a64467855d0cee 0x32d42e28583122e)) (q (w 0x17fc6e8411584d6 0x32743168bd30472 0x45436888f5025e 0x32d436883091452) (w 0x2a6448d85830b8a 0x1adc379411584d6 0x45434f855d0253 0xce4781429184d6))))) (q (q (q (q (w 0x38a403644d390ee 0x5411e82d0941f 0x33247f88309201a 0x11ac2c185c515a6) (w 0x1a7c33b8bd30d2e 0x4541488a0f00da 0x2c1234bc3991532 0xc2c1e685670582)) (q (w 0x17143c48b810fde 0x1f3c3e58a2f0b06 0x242c282845f08fe 0x45433b838d0d2e) (w 0x2a6446785c1088a 0x24341358909122e 0xc2430183948d2f 0x32ac7b08ac31fe2))) (q (q (w 0x19dc2c185c51c52 0x45434f8a990d2e 0x98234bc29100da 0x28dc2828571033a) (w 0x3ccc414803d1216 0x180c204863b03e2 0x3d8456186090bd2 0x160c2e28cb51956)) (q (w 0x111408a869f0612 0x233c48485c104d6 0x2f4a08ac9171532 0x4ac63448f591ea) (w 0xe7447a42cf859e 0x32d471486cd059e 0xa44036826b1eee 0x97208ac1150d2e)))) (q (q (q (w 0xa1e14380c90c06 0x20ac1c6875d1e4d 0xa8403c864302ba 0xc240aa828710ba) (w 0x245c46789090b82 0x242c265890d08be 0x347688fb709a2 0x3fc454386091b5a)) (q (w 0x160c2e28cb51c52 0xf7c6da850500da 0x242448584450006 0x45426584d1121a) (w 0x157454c8677122e 0x544130411584d6 0x192436f81b90192 0x3edc2c684030612))) (q (q (w 0x160c65a85f909da 0x114c2e4826b1532 0xf648004155822a 0x39c45a428787ba) (w 0x132c75282610a56 0x14146da890d034a 0x1b422386df1236 0x24242c6838d0806)) (q (w 0x17e4276901f1b1e 0xf642e482d30b06 0x242c0aa885d07ba 0x3ddc54c8115050e) (w 0x1b20aac30b04d6 0xc48d8db50daa 0x32d430f8dac84c3 0x4240d281590b06)))))) (q (q (q (q (q (w 0x2a6433b86af022e 0x14cc36f891b0b92 0x242c26886d500da 0x9ac486890904c2) (w 0xb446644287822a 0x3744278846b047a 0x36243238bd3002a 0x19dc2c18cb50c3e)) (q (w 0xc242e4826b1532 0x243448482611216 0x98608a826b02aa 0x36245e9812d1b65) (w 0x9842c188950c3e 0x9ac33b828706b2 0x55408a85c91532 0x225430f88f4825b))) (q (q (w 0x17240aa812d0b06 0x2faa08ac26b022a 0xc3c08a412d825e 0x10bc2188dc2822b) (w 0xde411c862d0d72 0x40346c486d906e2 0x160c2e28cb515a6 0x19dc375830501f2)) (q (w 0x126c08a88751532 0x40645da415584d6 0x216465583990352 0x40b455185e90532) (w 0x182443a855d0a66 0x126c65a8d891742 0x18c433b85c50b06 0x45443885c1088a)))) (q (q (q (w 0x341a130c26b1532 0xb44143c7c107ba 0xc148068291847a 0x1a7c130806d1c52) (w 0x3400a811510ea 0x2a641358cb51b12 0x19dc2e285830936 0xc1407c42618c62)) (q (w 0x3841a08d348613 0x1884246848f090e 0x222418286bb19b6 0x34184888d04c2) (w 0x160c2e28cb51b12 0x21d44378a990cee 0x554135849b022a 0x1b20aac11510fa))) (q (q (w 0xc4468db50db2 0x45443a826b02aa 0xee42aa88fe82ab 0x38a4313886a84c3) (w 0x1632184c5c50cee 0x21e40ec82171446 0x1c3c5c0882505be 0x111424287cf0f96)) (q (w 0x454572439d8b82 0x121e11c900c87bf 0x8e423484e90c59 0x17a46be8dd1202a) (w 0x1b640368689140e 0x11140aa887f10ea 0x160c54c88710b82 0x13ec65a86090b8a))))) (q (q (q (q (w 0xf7c446826b1112 0xa5458544ed822a 0x12b4255832f1f52 0x2a6433b8fe909ae) (w 0x9ac65a85c50aba 0x13b4261887507be 0x1b6408a815510fe 0x21d4182811510ea)) (q (w 0x3e4c19743df822a 0x22347f486890a0a 0x21f444486090b06 0x21d454c86770dc6) (w 0x9ac65a85c5022a 0x26ec1c2432f80da 0x11a43d58e5d1a32 0x160c54c86771a92))) (q (q (w 0x1b6419744ed8b8a 0x21d4437830509da 0x1704222815510fe 0x45454c88711112) (w 0x134a0aac3df04d6 0x2bfa135c0ed01ea 0x1bac0aa432f83f2 0x45443d811510ea)) (q (w 0x5562358f74822b 0x1b1a12ec25f04b9 0x3d821efc6251dae 0x362464244ed8b4e) (w 0xda40cb44f18cee 0x24c69945a7814e 0xe1a324c5a702f2 0x31234bcab31d86)))) (q (q (q (w 0x21666a5862d052a 0x17242d786470f59 0xe2c3fb8387017a 0x27da1c3c677101e) (w 0x44e7c283870226 0x44c1838a71179d 0xc1c33b81131512 0x191c37941139f0a)) (q (w 0x1b1c695858d0d5a 0xc1424982e905da 0x2f746b742e98b06 0x122c2c443878c3e) (w 0xbb47b045898ce2 0x162435a486f8932 0x1f0412586f3068a 0x21bc24583991d7e))) (q (q (w 0x19a4338846b070e 0x3d0c562820905d2 0x19dc2e283050b06 0x21ba1a2c113002e) (w 0xd141de846b17ba 0xba42d743878226 0x1841c385830b8a 0x44e33b8113068a)) (q (w 0x8e424982ed1e99 0x1845ee889f08d6 0x3e142c18fad077a 0x1b8443786e903a6) (w 0x109469040618b8a 0x1847c18f431a02 0x160c2e28fad0dae 0x1ba40e98f850cee))))))) (q (q (q (q (q (q (w 0x1ca445e40618226 0x186030801e8227 0x2bd4695824318cd 0x19dc3fb8d89059a) (w 0x3f6a174c5c50b06 0x2c1c1748db1077a 0x2b4c561848917ba 0x1b5c2bc85830b8a)) (q (w 0x143c37483070cee 0x193a174c51b0a32 0xc1417443458032 0x92c17384ea85d3) (w 0x191c3d6878f1f66 0x3fe42c185c90c42 0x122629588fe870f 0xb342368c671a55))) (q (q (w 0x36c457a880f0486 0x236c7e2897d0c3e 0x160c2e481150cee 0x32d430f83868917) (w 0xba418386d50916 0x1bcc7148bdc870f 0xe1c2c185c51586 0xc1429285150a46)) (q (w 0x18600f806105d2 0x147c76185110689 0xd1600e834485d3 0x160c8088a351da1) (w 0x18941c69016870f 0x160c808838702ba 0x242c222850508be 0x40140e98677121e)))) (q (q (q (w 0x170408a807b0de6 0xc1c03085c5119e 0x242448b890d003e 0x2434001890a8917) (w 0x242a245c0610916 0xb9c69544eb80c2 0x3ee41c684751ec2 0x36241ee8d09002a)) (q (w 0x3fa480883870746 0x117c48b85c10b06 0x122c37086d70cee 0x1842e288cf00f6) (w 0x13ac08a801f060e 0x12da1c3c909121a 0x407c7b04475842a 0xa04634848b83de))) (q (q (w 0x186c42e42819c52 0xd40c388cf122e 0x17a4436825f071a 0xb342c68f611ece) (w 0x12c41ef86c703d6 0x1b3423a8281077e 0x1b5c7148c85150e 0x242418381d30cee)) (q (w 0x3ee457a41878b06 0xb342388d2b0d92 0x3c7424587f71b3a 0x19dc183902903a6) (w 0x2bd2140c5830a8e 0x34ac7dc85e70486 0x1fdc76882cd07ba 0xf7e33b8fe90b06))))) (q (q (q (q (w 0x16341ee8cf10c0d 0x12c41ef81ef0916 0x3fa481485470502 0x19dc2c181870de6) (w 0x7c2e28061060e 0x18446854187870e 0xee410a8c9c8503 0xb9c0b180e4842b)) (q (w 0xefc57687f705da 0x85454e8f8317a6 0x160c4878cb51262 0xe1c0c386e10da2) (w 0x7c18386770b8a 0x3a92072c01f060a 0x191c3c781d103de 0x1ba4487852b196a))) (q (q (w 0x1ba44874187860a 0x3562173c30503a3 0x3eac485891b19ca 0xbb417583a10806) (w 0x191c655878f03de 0x61c1738cb50c12 0x1b5403683050dbe 0x1e3c17680e2830f)) (q (w 0x19dc6c58cb50c8e 0x18400f81870b92 0xc14374890f01ca 0x13b2030c01f01ca) (w 0x182071c5c50b06 0x131c48640618d06 0x3f9c2d740e5921e 0x273460741878b66)))) (q (q (q (w 0x2422173c531074a 0x18446a142eb9c8a 0xe1e2618946860f 0x21543528f890d81) (w 0x307c3448877108e 0xf7e3e28a0114be 0x307c125862500d9 0x1b218ec609063a)) (q (w 0x18c417544758da2 0xa261448bde8917 0x90c6e885ff0e66 0x32d443583090472) (w 0xb4c33b85830b8a 0xe1c484830d00c2 0x45409c82d3008e 0x11d424586b700c2))) (q (q (w 0x1a7c81984c71292 0x18416981150272 0x160c0e48caa870f 0xe5457941c98b8a) (w 0x10ac3138ac50446 0x3fc21cac06105a6 0x11d62c1800d1df6 0x122e23586931991)) (q (w 0xb442458f5d1f65 0x12c6236804a8917 0xb4c02386e31219 0x13ae08a813900c2) (w 0x1ca452b8b771215 0x2b2c3fb44ed8582 0x2bfa287c4ad0956 0x149c1a24511945e)))))) (q (q (q (q (q (w 0x3d8c28745178a2e 0x352c7d48f83052a 0xc8c11f824b1a9e 0x160c33b8a6d1b42) (w 0x13ac36f85f70b8a 0xa261448344847f 0x8e4287c6d119dd 0x8fc14485ff1ba2)) (q (w 0x130c03082d30cee 0x1b7c2e2858309d6 0x160c33b850e847f 0x13e2144c2430b8a) (w 0xcc47c184ab0a2e 0x160c33b846f0da2 0x1b7c11f86950b8a 0x11c402544f989d6))) (q (q (w 0x38c65581e9070a 0x368427c83450bfe 0x17dc275823f0512 0x3584241404b8dbe) (w 0xd1c0b28180847f 0x18042fb828f0496 0x3eac6bf83d90392 0x11c43fb81e91ec2)) (q (w 0x16b41848ac51b42 0x45409c84c709ae 0x130c2e285830cee 0x12c03082d309d6) (w 0x111463141818dbe 0x242c48b885d01e6 0x13ec11280c30513 0x3eac01a890f0302)))) (q (q (q (w 0x1fdc0f48f61071a 0x10c42128ac508e2 0x16b41848da1061a 0x45409c84c709ae) (w 0xe1c2e285830cee 0x18416984c30dbe 0x3d6a061c4eb0096 0x5040a280f3034e)) (q (w 0x65c3c3819d0e5e 0x12fc195811705f6 0x1a5406183311a56 0xa3c21784310496) (w 0x2b142d6860103e6 0x12c1ec84d70392 0x19dc2c185c50bee 0x45403082c10272))) (q (q (w 0x12e27584c3098e 0x30e3c3872f0285 0x60628985210689 0x203c112c0db17b9) (w 0x6046d08efb0f56 0x160c2e284e90626 0x4e4370902108d2 0x74c03082d3022a)) (q (w 0xa3e371804b0dbe 0x2c3c12180150915 0x90e2c18f830c5a 0x92c10384b10ff5) (w 0x19dc12186270d72 0x4e403082d3008e 0x160c36f81d3022a 0x90e77d8a6d0b8a))))) (q (q (q (q (w 0x6043fb82250f55 0x90c23484e91b42 0x171465a83131df6 0xa3c37186d10b06) (w 0x18416981150272 0x1edc02586df03a6 0xbec1c6823e844b 0x117408b8f6103e6)) (q (w 0x13a464e8395158a 0x89407982c10772 0xc4c53685c50b06 0x12c03082d30dc6) (w 0x3f1a11fc1150272 0x121448989090ac2 0x13b45008a5f0d7e 0x194c23087730ef6))) (q (q (w 0x38c0ec8a5b148a 0x21dc1c68e2107d6 0x182407984770582 0x3d8c3fb80cb00da) (w 0x8fc7c180bd1a96 0x19dc3688225196a 0xc4c6d085830b8a 0x4e403082d30dc6)) (q (w 0x34e2065c6df022a 0x1ab41a28d2b01be 0x11c40658cab0bfe 0x352c05e8f630fee) (w 0x19dc6d0823f1f06 0x1b4465a85830dbe 0xb4c37183130b8a 0x45409c804b00c2)))) (q (q (q (w 0x386c13786b88097 0x2432065c59503e6 0xb4c02386e30096 0x12e08a80610272) (w 0x248417d89d31b75 0xb0443b84f71c0e 0x12e0258a0a81bf 0x1dcc4e88b051735)) (q (w 0x89616081d5138a 0x32da11fc361018d 0x36c7d942438c22 0x10a46d087df0c8e) (w 0x231c2c18efb196a 0xb4c37583130096 0x4e426185c900c2 0x98481a428f822a))) (q (q (w 0x121a130c4690986 0x286c379862d061a 0x171465a828f09d2 0x130c23482610b06) (w 0x1574025806105a6 0x349c80780e2851f 0x45409c83132072 0x160c025806105a6)) (q (w 0x13a47ea83098b8a 0x32d42e285830096 0x368410a83088657 0x19dc19584710712) (w 0x17142c1804b118e 0x1c4c3d84309996a 0xa546248b6310d2 0xde41d1899f150e)))))))) (q (q (q (q (q (q (w 0x31843758d2706ee 0x19dc4728313042a 0x157403082d30272 0x160c08a804b12a6) (w 0xcae0068cb50b8a 0x16ac6418623203d 0x191c3038ae70de6 0x3d84071858d006a)) (q (w 0xc24195830d03d2 0x15742c185c5196a 0x454025896501e6 0x3840ca430980c2) (w 0x12a425684ab1f52 0x1b642c18fe909ae 0x4e433b81a9061a 0x12c03082d3022a))) (q (q (w 0xc242ae86310b8a 0x267a070ccb5051e 0x246c02580e10dd6 0x22ac14440e18096) (w 0xe34007803504be 0x29cc76881c90c0e 0x24240258061022a 0x2d2a0e4c5c50b06)) (q (w 0x1fdc125819d0266 0x7640f481e51472 0x11dc6d081c901c6 0x32d4312889b0a0a) (w 0x17142c18e29150e 0x18408a87230aba 0x2c24394425f8d6e 0x3cc1ce8dbb071a)))) (q (q (q (w 0xa3e72c8be28513 0x3edc184ca8710b1 0x7a40f28ed1072a 0x217403686891672) (w 0xa3c0ce819f04be 0x12c1608289119e 0x141407984770aba 0x32d430485830b8a)) (q (w 0x45448484450c62 0x155c5a5425f80c2 0x3edc0f288590646 0x217444d81c901c6) (w 0x29645438115033e 0x17142c18cb5033a 0x3a4465541c98aba 0x155c1c68b4b1ec2))) (q (q (w 0x233c80e86f3073a 0xb4c33b819d0392 0x11dc2ae804b0582 0x242408a806101e6) (w 0x18242e285831136 0x2f8a0e4c631196a 0x97c08b81c90c7e 0x242428280f3088a)) (q (w 0x32da0e4c061022a 0x12146a684e3071e 0x28dc63686c12012 0x1dcc3bd8a0114be) (w 0x1a2459c81d905be 0x72448b8d8f00da 0x32d430481cd0672 0xb0443b85830b8a))))) (q (q (q (q (w 0x244c484850501e6 0x7260708061022a 0x36c68c852317a5 0x13a41898da10fba) (w 0x11a413085830b8a 0x4e4485889b0986 0x72403082d3022a 0x3464291801c8393)) (q (w 0x121c69340db81b6 0x171465a8ad3042a 0x18416986770b06 0x130c18686eb0096) (w 0x97e4d88e40842b 0x40542c642899ae6 0x17142c1806105a6 0x21b41dc83088647))) (q (q (w 0x12c33b86eb1fd2 0xc8c0d485c50b06 0x23a431d43098db2 0x4544b08bbd0b82) (w 0xc2443084470dd6 0x18242ae83230bd2 0xc2610a820f196a 0x1a940ec8cf71091)) (q (w 0xc8c34485e91672 0x17142c182c100da 0x18408a80f3196a 0xc2436c83238a0a) (w 0xc2610a80e1041e 0x1b64191c30d0645 0x235a195c21501c2 0x8541958331861a)))) (q (q (q (w 0xc8c4a243098612 0x72410a83090db2 0x1bb44a440e181c2 0x3efc6928c4e8393) (w 0x38c2c68b391f56 0x3cc23b804b1ec2 0x17142c18061022a 0x219414c80c881c7)) (q (w 0x1de43ac8e351bba 0x7646a08b7505be 0x170454381a901c6 0x25fc34483bf0772) (w 0x1b64375806d1fd2 0xb0416981390cee 0x3cc23b804b141a 0x17142c1811500c2))) (q (q (w 0x38e0e4830d11b6 0x38a0e4c1a918bd 0x36c40740e38dda 0x98418689bb09d2) (w 0x22c44ac84c308d2 0x19dc2c185c50dda 0x38e48780db81c6 0x85677d8d190fed)) (q (w 0x1ba40e985491279 0x4e403082d30626 0x1b5c0368689022a 0x147410a42619216) (w 0x1ba42a3831304c2 0x160c2e280e3098e 0x4e40708a0d01b6 0x12c03082d3022a)))))) (q (q (q (q (q (w 0x36c376890c81b7 0x36c36c890c81c3 0x7cc77e8ac481c7 0x27444fd82fb06b2) (w 0x23646c48be10e4e 0x45403082c10cee 0x32d42e28583128e 0x24340d480e112d2)) (q (w 0x2c7a10ac0e301b6 0x406c5af426181b6 0x2f0421789710332 0x1a2448681a90c12) (w 0x12c4ba80e300da 0x4544a388d900f6 0x16405e8215022e 0x32d42e282611b12))) (q (q (w 0x160c06d80e112d2 0x1bac31640bd8cee 0x38c4868209017a 0x32d42e282611b12) (w 0x160c06d80e112d2 0x1bac0c340bd8cee 0x19dc0d480e3017a 0x243407085c50b06)) (q (w 0x1bac48640bd81b6 0x3ffc63c418781b6 0x3f9c7f48d01201a 0x362400680a3030e) (w 0x67c43180e304c2 0xb4c08a8677033a 0x160c456804b00c2 0x3844b48cb50b8a)))) (q (q (q (w 0x2f605e80db121a 0x36e3538a771995 0xd74309884b1d15 0x38e479814481c3) (w 0x386a0c3cf4b11bd 0x1c9c4e882fb04ee 0x2407489d70282 0x1bb418940098582)) (q (w 0x18416981150272 0x1ae42158286842b 0x8f41688239158a 0xb4c025800d201a) (w 0x17146c4801500c2 0x19dc2c180bd0936 0x217c0df8bda84c3 0xbec3c3872f169a))) (q (q (w 0x242413081f300b2 0x345d0900d04ba 0x8544a48cb51b12 0x19dc10782d5128a) (w 0x12c03082c105a6 0x45405e81210936 0xed42e285830c62 0x3b6c2998a4e80b3)) (q (w 0x2f408a85cd02ea 0x2c54283902e84bb 0x1cbc51b81450282 0x9840f982fb0f0e) (w 0x97446f88d7196a 0x21dc2228cc31b0e 0x18c409080610582 0x97608a80bd00b2))))) (q (q (q (w 0x236a143c0f30f65 0x21dc14342d1842a 0x1c72143c1210582 0x2804665831d0672) (w 0x504394872714ae 0x80c573874d110e 0x3a542d780451742 0x36a417d81f304ee)) (q (w 0xb0443b86770b2a 0x2f4090849b00c2 0xc262c185cd022a 0x9bc186889f121d) (w 0xc743df83e509ee 0x2b142d78ae70746 0x276c33b85cd0b06 0x1e2442b8afb0f02))) (q (w 0x50407487cd00ca 0x8c43b814500d2 0xb4418487870e5e 0x18431881d304ba) (w 0x45405e80590242 0x47 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,421967749017640905964050751747907429482500),(3,32039854985043496312889349),(4,17614339893546772234066331958608314387),(5,93694924242954495826526229),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,1474612),(17,616563961155084166289116430368),(19,13023815693936053395461),(23,66498889919009148279898245),(27,990895282853200005),(35,9335092931777203462169),(37,16980582631),(44,136904700731464),(48,16711999540),(54,139654688727166),(68,92369178460297),(69,131956429430928),(77,74961518311344329976971412),(79,837764099563708551),(80,1253416),(85,9076838540038198648975),(87,1148531716178313370),(88,549707644132965457773498335366),(94,16711999574),(97,1400633229484130312),(101,2832529517943985306995213925517512490407485446),(102,3099161103420054618116),(103,38388006882171852031696969),(104,155037179535383),(105,12544200348019135275027),(106,2072702),(109,4612235516959581970452),(111,144293848102692641370713890090665956753412),(112,38387896287284599928258607),(113,983009018693486852242999001106),(114,1121515617112555606),(123,16711360619),(124,1139537711398584407),(125,25389877416324768745963524),(126,122060555886739),(130,959370086870974611),(137,15348082922628854259732),(138,16711999512),(141,1012719580152844817852717539348),(147,111225344837124888237309997),(148,1135039062526656639),(150,972895730905170073),(165,314474553079800153585719427120),(170,120411020501140),(174,257519336601526065335468851208),(176,155037515333659),(180,314473646385435442613234032681),(184,58337681410423267391578253),(186,75264155427950332706742297),(187,1044959372659425413),(192,1139542661952872654),(194,1004423675800354956),(195,16710983720),(196,53198639719288235845845128),(228,986394433883897996),(229,76776087812551869449257115),(230,4612122914324513988633),(231,169877902245910),(232,136905372467296),(233,1966243),(234,3210116313280722411545),(235,17613609726801040847736056702350442500),(239,1315075283132653572),(240,1315079681447600132),(248,810742502202318980),(257,93702598165043754723098630),(261,3210012724991264759828),(262,126455515504774),(266,136904701649064),(269,13614165527149926465572),(274,4990047236500343743664629418991641),(275,1059714759403766823952855539732),(283,1806001728584532012),(285,123709353918617),(287,515041392990980338511093285000),(288,465523892125557326400481637227177852452868),(289,2576145827664243249198766473338924),(290,1860038328989687878),(292,594278926303732231058777817224),(293,102266259734690),(297,61146779990770191806619566153929130000),(300,11363685274753373192237),(302,75264155229784802276474912),(303,10367579129515149041681),(304,75264487784653365540356262),(307,123324527485173324740878398),(308,8560307158835512164500),(309,309517049491786097645614063637),(313,1052357243690982083009507115055),(316,1387177408666705940),(317,14093884496541143916583),(318,999917878961578119),(320,314470925711982435748956061728),(321,72846562344937013605204149),(322,7047444454062500708488),(323,40878466961410816649085939944492630041),(324,34155733486817281222803473),(326,4685981958111276752969),(327,309514329408777521576945041428),(328,190836401132470654925423430469205556363698277566177412),(338,33853833920188962826453008),(341,8892267488468502978700),(345,8892267487368991350926),(348,51509734987502575367690101888523583492),(350,12986944728737727643665),(359,594281042514392541241344729220),(360,1121523312083337256),(362,75258842387325045889638425),(368,37782326446705681499455508),(370,29319919505397767626555414),(371,31435650370187261385031688),(372,131956496638158),(373,16711024712),(383,1950092726867640342),(387,2576175538829833561149505236582446),(388,6288163541093283762694162554880032),(389,16711360564),(392,105564391800885),(395,7674714834405489254542),(400,170428396429350),(402,1878070867628875802),(403,314470926191642825358326612016),(404,623988277804270929959900577932),(406,76774980764684476340158606),(407,6896281736338326593710251554693140),(408,1121512868400496680),(409,1126006022332702901),(414,67102504206532578171371670),(416,106115557081250),(418,131956026753228),(421,139101174472756),(425,16980090932),(427,2776758597639607694682255757178863926026829849),(432,7121240438656440869006),(435,140200551743650),(437,1842008532686258180),(445,80273342496881),(447,119998505593084561550655492),(448,68623971425745345577507974570825662468),(449,3652860698394811244615),(450,887298196832829572),(452,950348591616016516),(453,124804368744580),(459,1459212463857246212),(464,116561924366468),(473,468430991934038023),(474,16710697000),(475,12027736550504854511622),(477,9076798001593970188423),(480,7637744775168665985160),(481,126457663250566),(491,15053020595190753755202),(493,108203546837467422681391177),(495,844313494799597097622094692430),(496,932334193106534532),(498,14020088513050473570349),(499,9076811514592278274183),(500,123709890871459),(502,812186592599899355134134648836),(503,12101532537847171063878),(504,114860939934234693262360653),(508,128452353245149422426816524),(520,8701468188776658409987367395074069),(524,15237582624165011775561),(525,13577312602189103489072),(526,1842030525603495980),(527,128452427041132916653998094),(529,76171514123198172359172303),(531,7637744768020833730696),(532,132506655056079),(542,10330568516987066195975),(556,1071984270166769830),(557,923346238124064922),(569,99136086640987943144570948),(570,74357498235999071439011973),(580,1121514519011049567),(599,279805582297442758076450619465),(601,113260906021007),(603,999917878962077846),(606,3121521),(617,309517048606306346713332465668),(626,99136086609449551411879943),(627,2576128492271751832375075084115988),(632,631424684228144656839009960070),(633,42207532655818064223487422742362464392),(634,9150274191577006022788),(635,1783483730447679532),(646,307041169708493863709275947074),(648,1032474032692810695355735900166),(651,139104328851662),(669,262472306053458114634320543810),(670,2150173131189928839054456693186604),(671,311992929939422362203222278210),(690,93998668456996079970009126),(699,41875083675052245073449614340533616776),(704,27112816739),(708,8744716073670656098485),(715,124826276857169123925016614),(717,846789374361613980964590247961),(720,31435871731111196553953302),(722,131407277514886),(723,9408839372927153684625),(724,15570935971),(728,123314344747336099095494722),(730,732933045890356351110408904742),(752,15385134050510213914643),(753,4575283464424686731308),(754,15386372553602887204914),(759,539068416266718458408634578121970246172713),(761,1639371844329504812),(762,13503584176538181550126),(770,68010194893611054185111712),(771,1135039063399170220),(778,14093884496543895789647),(780,945896811412547764048678862926),(781,4169450589554852831249),(782,63477573957288180182837350397078986774),(788,1148555360443424943),(789,5172633493308612027649046307143830),(790,1144046262788145326),(791,4888645092304779248445423617441966),(794,3449113),(798,7708226811039982178460666365280301),(800,15680241429891399680048),(804,5172564151134810639861969258184849),(814,1927607717301207090),(825,8892371094902989766861),(839,3210102804130436554759),(843,8302030241950000758918),(844,38387896273771601955635238),(845,66498779238544705485586545),(846,309519165997544756919897989124),(855,4686035996358532907030),(860,628947897750361596845895303334),(861,1148554810352263382),(865,6653437518339196800118881595760708),(866,8302025743299115630788),(869,1148555359436914863),(890,1860038328989302806),(891,1751936540138848260),(892,1769950938648330244),(893,940937797626638517488289628182),(894,26296830039966268799524884),(895,124824616366432827151122451),(896,1823994134176776196),(897,9076770979992178516051),(898,756683907134595081),(899,15385147558008749203476),(900,74357719601440902302318798),(901,29319845686869884097691656),(902,7674638263316085088398),(903,3547445),(904,257515709381291294091886379016),(907,3481873),(908,3514641),(909,1751958533056086060),(910,1769972931565568044),(911,188022797295635),(912,12618036865012607426579),(913,122609976475774),(914,9076798001593164652694),(917,1396172512890789910),(919,3514649),(920,3547417),(923,3318043),(924,3350811),(929,3318049),(930,3350817),(932,3252517),(935,3252519),(936,252559716987521837668862312452),(939,2892073),(940,3481897),(942,3547433),(943,14352044320389790793794),(944,14499618272979467206722),(945,14610298737421724516418),(946,14794766178158820032578),(947,1819512527466643500),(948,123709488275637),(949,14942340130748496445506),(954,279805582297442755326731616278),(955,3800421132487279058966),(958,103915996954786),(959,2548009),(961,3137847),(964,3547447),(965,15237582624166085640233),(966,117661570228367),(967,132506990731428),(970,12987070831177568526416),(971,3187015),(973,3252549),(975,3219821),(977,69294386217543248529812264674453372978),(978,1472713363241877508),(981,1121517267924459716),(983,2941257),(986,26643054691),(987,139104932757588),(988,27381252195),(989,1878068121400131634),(990,1896082519909613618),(991,1540298698364862486),(993,279805582112943788293202976836),(995,13614165527149926465544),(996,4612100396326377136148),(998,1787965337157812228),(1000,972895731307806868),(1002,140204444483680),(1004,93098061391700600899706884),(1006,105562915258500),(1010,61151141169391593414181528538412556305),(1012,9298240004618700071108),(1013,15237573608719688327227),(1018,9372080965826292457557),(1019,131951194325124),(1021,963850593599782998),(1022,1035908187637710950),(1023,684627416702812184),(1024,21104030014092485154287791127778426921),(1026,3449191),(1027,3481959),(1031,1008886589873487968),(1035,695760387853865023132513017876),(1036,80273342496840),(1042,3481969),(1043,51177427936563469212387987540404125700),(1046,1860053722890649650),(1047,136354073264332),(1048,117277168079803543099482116),(1049,111225787599515054718165033),(1050,314470925933311839435676106760),(1051,999919526551486606),(1052,229260254863442),(1053,3579060206902842753046),(1055,14056927951404959334448),(1056,115461677079162465094197310),(1061,14130714927699797540944),(1062,32039670540121858879045636),(1078,138554573168781),(1081,103367843486942514576433177),(1083,67),(1084,99136086640987943144554504),(1091,14499438108649850052614),(1096,1121518367436087446),(1099,4686035998007800348697),(1100,9408960992110882447510),(1102,1013422626436186257),(1104,27808430103891370167140360),(1105,9187514495383337353363),(1106,7707939643711728517207082341998714),(1107,37480722203628425615786028),(1108,1878069771338743868),(1111,596753900130835802982527934599),(1113,31133234447846165530746900),(1115,139654687866920),(1116,257506036793989633953746829320),(1117,257520848017045989605989679112),(1118,10330568534579856220180),(1119,16711491636),(1120,1540282755445891091),(1122,10330559509787341668357),(1124,15385147574503101579341),(1125,4381522934052738583677898633396369),(1126,27808503967451399732797460),(1129,14094316844858177626215),(1141,49187358565163374123765973602665807880),(1142,2150190453584585897409895756611588),(1143,29319845686869884097708052),(1144,631423777459952433327488295118),(1145,14647043593583743614985),(1147,631423777828923345248166854816),(1148,8191075029339883053191),(1149,139102718173331),(1150,262474421489152474352848510994),(1151,1121518367436087494),(1152,38387564200849228427501593),(1153,999903581216841870),(1155,869296994543485073),(1162,38387564200849228427763744),(1168,1787965337627713540),(1170,1720444883154198590),(1172,123314603042287727034376258),(1174,1130522268155822230),(1176,16980336855),(1177,14429888659),(1179,1116998822943662096),(1181,136349240836228),(1183,732948758678933967724783665156),(1185,11438305440071300743187),(1199,990909028627644563),(1207,8276094665860639745236720230613024),(1214,1008926177124515936),(1226,61147003104704681136526135748672733228),(1229,1540284404982276118),(1236,12618036868861838114889),(1237,1139548160517644476),(1238,986405429000274068),(1239,15975348768584749072392),(1240,2892057),(1241,240188780772654411993527296020),(1242,309514329740841444447195701270),(1243,1720444885033271358),(1244,138546787311701),(1246,114860497212369227316109380),(1247,1720444882952806462),(1248,108313439240333),(1249,11363577188362316300313),(1250,1387155418501259289),(1251,9408812373322977894598),(1252,3383639),(1253,2810185),(1255,3800452665382795550742),(1256,3383607),(1258,154485544861718),(1259,2287634973514098982932),(1260,3136225744846726570006),(1261,3416445),(1262,37783101264009320020279328),(1263,37783433354953239219109968),(1264,37783433354953239219109920),(1265,1540282755446284295),(1266,972894631594459229),(1267,51510160965148391581751650419803832326),(1268,131401304367238),(1269,1301598570319036460),(1270,14093884498193834369086),(1271,13577312602188096593959),(1272,1589840493758890006),(1273,1544804497485185046),(1274,1540282755446104086),(1276,1130524467246309524),(1277,170428463489046),(1278,1531274456680013844),(1279,1148536666665402521),(1280,3383679),(1281,3137917),(1282,1337586683192967176),(1283,309521886228302930912586989648),(1284,3137889),(1285,16980582496),(1286,138555176222816),(1288,106115691282594),(1289,119302649348120),(1290,31133234447846165530722324),(1291,16644317280),(1292,16711360552),(1293,17114800252),(1294,16711139452),(1295,89464679944432381115809817),(1296,1724931989905735712),(1298,3023157),(1299,334873742567327671813788356026367459196953),(1300,1032316),(1301,31435871731112847163596822),(1302,13208364209916567248966),(1303,3416405),(1304,29319919527918515348176916),(1305,15637938216),(1307,3514721),(1308,309514329408655926586499080214),(1309,327704),(1310,3449173),(1311,115465033918161135642271766),(1312,1139529467276443796),(1313,855768601864618126),(1314,1387155418031357977),(1315,3800358069446904061959),(1316,990898033511268492),(1317,3023207),(1318,8117414159882596286597),(1320,262470492037476332793191841836),(1321,136905372631124),(1322,1396172514904227881),(1323,3416373),(1326,29319845709414273399390228),(1327,3514709),(1328,9297843613625530097688),(1329,10805780576),(1330,123709488152729),(1331,3383655),(1332,170428463259667),(1333,7305586271207541497895),(1335,115465033918152339079282710),(1338,124825649627337670324174870),(1340,1391681012522254396),(1341,999903581149773966),(1342,94002542782191303694172220),(1343,9371909852130196578344),(1344,99136086640974748803276808),(1345,12987070831176427577376),(1346,127558517137613),(1347,8855482114753982767310),(1349,549710061984541633888419692678),(1350,2531625),(1351,628941247698974383220416757902),(1352,1860034479557951510),(1353,9076816018191838306482),(1354,210560637878310),(1355,102770058275970783923052564),(1357,2271904730338006202848682145497134),(1359,14093884496544566927454),(1360,8302034716959037333646),(1361,314474553079809160784370073648),(1362,3449175),(1363,3137879),(1364,38387564205347329960124424),(1365,136899398631448),(1366,3449161),(1367,2892105),(1368,257520848017045989606123896840),(1370,4686022485557972975654),(1371,3137895),(1372,37480722203628425615786033),(1373,12987079838376621940768),(1374,314466089898014508338383159316),(1375,127558516318277),(1376,262470492258846274375257702404),(1377,9298240004618700030148),(1378,136904701427878),(1379,1044950026273980580),(1380,10957874947021486030896),(1382,1589839396126556220),(1383,37783433305410893599178784),(1384,1121514519011033236),(1386,169328817643556),(1387,11990861078954968186946),(1388,2576175537922622588514282166984740),(1389,1139548159443697837),(1390,8117414164280642797713),(1391,314474552489432276285918773270),(1392,1481734860644581396),(1393,136899399237656),(1394,139104932266008),(1396,17114554581),(1397,8191210140627239051399),(1398,1139538264241840292),(1399,990895282383364229),(1400,170428463489062),(1403,1318928),(1404,1724931989905834064),(1405,3514711),(1406,2810167),(1407,841831266642862133021270769670),(1408,1117019159009239113),(1409,12581147876616525348872),(1414,37782916796576829731733536),(1415,117661570228358),(1416,37783433354950489835978772),(1417,1540282755446382662),(1418,12987016787981905764384),(1419,12544200349122673680409),(1420,37783433305411993916112928),(1421,9076811514592278274246),(1422,1148555905367113890),(1424,972894631594008597),(1425,3468379744108309430294),(1426,3468379737511440990233),(1427,38386973855493776128262164),(1428,3514697),(1429,8043753310768959439053),(1430,61147003104704681136571173945312116802),(1431,2576175538225075449395465035399212),(1432,136903426121812),(1433,12987016787982039588881),(1434,124830778394160509066338329),(1435,3121493),(1437,114860497212360430753120276),(1438,8338919220998489505940),(1439,1711498158918287452),(1440,314470925933311835585707646984),(1441,136903559659572),(1442,124825428261900238379884585),(1443,4612122919274396909628),(1444,9408879927867479441540),(1445,1148539963320828054),(1446,10330613552982870114321),(1447,16710697012),(1448,77076990962235442539315332),(1449,1711436586065436741),(1450,277331515939624790701357154348),(1451,1531305793096949828),(1452,38387564205356127059689510),(1453,7637821338010592051336),(1454,33853833920188962826395664),(1456,99136086609449551411879944),(1457,99136086609449551411879961),(1458,8117436684477937098892),(1459,136905372467326),(1460,14020088513048997437500),(1461,13208337187768711561257),(1462,279807698323500492044639010848),(1463,2531609),(1464,38387564205347329960124464),(1465,16980582472),(1467,11363577184513824161817),(1468,131956831944809),(1469,945894393560867997995703713862),(1470,490926998093725742),(1471,12544222866021097775177),(1472,3481929),(1473,9076870067985173766183),(1474,8707709976289488437393),(1475,1261030437799796743),(1476,138555177181308),(1477,138555176222832),(1478,999903581619536019),(1479,114860497212371975625351241),(1480,7261711771709979369254528056352851),(1481,3210102802481169088534),(1482,9076838540034976899143),(1483,3210102802481370415129),(1484,137454054760658),(1485,1022612829947960112727198457881),(1486,314473646385412920766806695968),(1487,1080981565830127687),(1488,9076843046387410083975),(1489,855771900198109279),(1490,309521886228293921512698118192),(1491,309521886228293921513503588400),(1492,54502810489672950186440450513119158293),(1493,12101573059248096878609),(1494,2576175538829722858170914072797232),(1495,1085494518219325606),(1496,8191286718313780134033),(1497,4237311749177297981555786200275051154778791982),(1499,990910679573217461),(1500,111225861386506744732450857),(1501,8781650092566125265041),(1503,74357719601440902302277839),(1505,257519941138213837897147269128),(1506,7969952822022145908869),(1507,1080969473349263401),(1508,1720444885033402430),(1509,1139529467276443829),(1510,138004548583588),(1512,136354408882380),(1514,1396163716596441095),(1515,1121517267924459668),(1516,8191322747111268819079),(1517,6494033124651959435400),(1518,119861063303365),(1520,10330505466592283009046),(1521,12987070831176964505632),(1522,3910984495093021786156),(1523,4649056922774018572332),(1524,208915598762076),(1526,1711436584052031547),(1527,9408965508355497582782),(1528,1117014218254229710),(1529,136353871487108),(1530,1720444884831576111),(1531,874052166588616535034426499080),(1532,170427591024662),(1533,14093884498193632993367),(1534,13208337187768711176199),(1535,10330559509787811454981),(1536,170437120507942),(1537,2576128491667288936085707345477676),(1538,168797668150216573936684183442075429158916),(1539,210015244607582),(1540,210015244501051),(1541,990910129817288852),(1542,99135754491495030974652441),(1543,99135754568063921825587208),(1544,108312969494662),(1545,10920940888539839766533),(1547,15680200863405396246536),(1548,1139528917520515253),(1549,972895723387936791),(1550,14093884496543492988990),(1551,210015244632123),(1552,66800826171964430826479758),(1553,11363577188362718978073),(1554,8892262985418631422092),(1555,1085494518219399313),(1556,33854018585804027250196524),(1557,257520848090887012944982867976),(1559,9408947493957323702462),(1560,9076798001594171441302),(1561,108202698242201285109817351),(1562,299484210213223333887750577621363996172296),(1563,1531292598890307652),(1564,139104865722574),(1565,9335115471767049961634),(1566,9150557956290641444996),(1567,257515709381282286892631638024),(1568,10920936402532599889945),(1569,136354073264205),(1570,8301732974134400450693),(1571,999917878961037335),(1572,7674638256168252850309),(1573,66800715491499987898056844),(1574,9298226489421435977940),(1576,2941239),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,122609976574144),(1580,1080987069898653895),(1581,1396185707030372393),(1582,29319919473846178935898120),(1586,13023869716791220813832),(1588,69823657410009289765077124),(1589,38387896273767753061204000),(1590,1720444885033402462),(1591,8117490733720645304465),(1592,7674638264415596716172),(1593,6493974569610130817159),(1594,1589840495839526974),(1595,26296350424617603303677960),(1597,66497598583874693809471628),(1598,421967749342159459622477478531062644752388),(1599,1022438075987951764),(1600,4169428084752600719427),(1603,12987016787982040137801),(1604,12986944728737324933137),(1605,314474553079800153585719410768),(1606,67102983767830900373586054),(1607,4990042280206309504203040901742740),(1608,1540298698834763798),(1609,106115691421858),(1610,567611759686275942131999975524979404349446),(1611,609136020532996765652402487430),(1612,479138343962291102634094280808997119688736),(1613,13208377720165357969481),(1615,279807698175895011507852148768),(1616,70125888864912949475049636),(1617,1085495068713197741),(1618,465523892125557326400555437718122614956036),(1619,279808000370424893023302664236),(1620,129757943226564),(1622,1052324297547748966473299992584),(1623,136899398991896),(1624,9076770979996407218326),(1625,12618036868861838041110),(1626,136905171460193),(1627,314468809833471633322033012780),(1628,3837386685926659637273),(1629,314473646385435442613838397520),(1630,314470925933311835585707712529),(1631,99136086640974748669124625),(1632,15200585535083281694728),(1634,1531276106215890964),(1635,1540278906820018201),(1637,169328817643540),(1638,990910679573217413),(1639,93695662009124756369096708),(1640,1135030266232471759),(1641,8191286718315256610966),(1642,68010194893606654997430422),(1643,1044956623343747236),(1644,8523368657784918950023),(1646,8301967182757513920662),(1647,1139548159443837116),(1648,9076770979996205965462),(1649,34714098371530974360876913147404806476809793323014),(1651,1855516035382657044),(1652,8707854109071898083473),(1653,15348159470078624301064),(1654,972894631594926228),(1657,1544801748974714930),(1658,572019281995890755),(1660,9076798002144061571207),(1661,8191327264457945718919),(1662,999917878962151559),(1663,1121518367436087431),(1665,9076838537839242788999),(1666,1139543212446990500),(1668,257517825333530544712202788872),(1669,38387453493361538668937248),(1670,10330613570575056158737),(1671,139102651064473),(1672,11363757328498919055401),(1673,1130525566757953671),(1674,8302025731202339782804),(1675,1855516035382657060),(1676,120960776315027),(1677,6896281736338326593711902633959430),(1678,463918595878305799),(1679,1013428677710069908),(1681,1013431976446238865),(1684,8707854109071898083461),(1686,1121517267924459673),(1687,7674768869354546274440),(1688,8892253978219376681096),(1689,1148517422460141730),(1691,262470492369558262365773406226),(1692,1108005919353659542),(1693,9076798003793396162710),(1694,10330505465492771381255),(1695,13577871053491303743536),(1697,309519165997544756919495245870),(1698,89464347776934416285474824),(1699,262474421489161483201370275844),(1700,119311306506264),(1702,12987079838376689000521),(1703,71939646596776409689276550),(1704,136349710721158),(1705,14942245541958624911366),(1706,38388006945224996063715360),(1707,547233879785268486219259510917),(1709,108202698242201285311119367),(1710,15385147560759206117436),(1711,1860038328989499417),(1713,37783433282871452972195881),(1714,1017926228882399405),(1715,111225344864159682557190192),(1716,15385147558008279416877),(1717,1540300897656692758),(1718,172884213875458018691234231915361341915180),(1720,279805884528888644087987830792),(1721,10330613552982870097937),(1722,262472305758287684308327276569),(1723,124833028351989302738337814),(1725,14056914437307206254614),(1727,1044959372592316565),(1728,9408807865324162777241),(1729,9261373532570816012438),(1730,15237506058024618049574),(1731,4612122915425703338009),(1732,609138741206458775317888958598),(1734,572024229797994543),(1736,1130524467044843668),(1737,131956831232041),(1738,136354543165644),(1739,1067474069577007252),(1740,67103352950413652806238343),(1741,262472305979671137239970709570),(1743,111225344864159680141066285),(1745,119687567288493311217205314),(1746,8744770122914773704864),(1747,262470492295739760873408970758),(1748,1396163717401845785),(1749,2535563670948496279326199803977774),(1751,13208364209916567142441),(1752,9076870068535266394247),(1753,999919526551429270),(1754,4686035998007800537161),(1755,1396172513494868009),(1756,8707908154466382413956),(1757,84627943648308485461057558),(1758,11363433067675876753413),(1759,886403455692537632954362961961),(1760,99136086636478846428848196),(1762,1860038328989302809),(1763,12618144956902162350105),(1764,89464680084040121072164881),(1765,1747442840008957956),(1766,116561924366485),(1767,103374594950228147397926934),(1769,9335043388883439091857),(1770,2576128492272046993798198600974340),(1771,1319612968828518444),(1772,1711436585126027349),(1773,14093884498192760496175),(1774,89464347903039054343864345),(1775,15680241409547749892113),(1776,2292169806059954773563903186337800),(1777,314474552969101674194794111049),(1778,12987079838376689066064),(1779,106390158108042179981795401),(1780,10921215642752396894216),(1781,4612100396326377136153),(1782,15436669071),(1783,569519521424225365397653946518),(1784,983009018693486852242999009300),(1785,262463237744553761984097738756),(1786,123622995615123215392964633),(1787,990898031632220300),(1788,1387177408666705956),(1789,99139259480959275338375193),(1790,33853944816841031409844268),(1791,10330559500991047294984),(1792,161084896190480),(1793,262472305868936625203332784144),(1794,99135754491495030840434713),(1795,262463237744544753136515039236),(1796,2576170584953281332432423753203756),(1797,519972560685200637016364630313066043916332),(1798,7674566190327542120583),(1799,1711436585125765173),(1800,140204444221536),(1801,12618144964598743687187),(1802,14093884498193834369118),(1803,21104030014093391959346481739516624959),(1804,13577312605488242360365),(1805,262474118076930293647676858374),(1806,12101532538946816909380),(1807,65287897906426778783719557),(1809,120960776315013),(1810,8117454704923626340485),(1811,13208422760010325221414),(1812,140204444541135),(1813,4575269945379467411500),(1814,111225344837124888371527727),(1815,1787976885251268612),(1816,1335320),(1817,14647097636781151133702),(1818,89464680084040120937947153),(1819,10330361342607443001351),(1820,945862663279975253389777682526),(1821,13577884560991651110985),(1822,3023159),(1823,9076843046387409870887),(1824,12987016787981905371153),(1825,7305658334849832984711),(1826,136902150586440),(1827,67798375979969928268801065987965812802),(1829,99135754568056224505733137),(1830,7305658333200229924999),(1831,136347025940561),(1832,279807698175895012607363776544),(1833,14610330271413866733609),(1834,1639378441399410732),(1835,119688268305299409180672066),(1837,1711436585126035507),(1839,132506990731460),(1840,77078245480481981489340606),(1841,10810300992229699100713),(1842,1860055372158091323),(1843,1315111018065862660),(1844,1639371844329504829),(1845,15238798601013210791986),(1846,108203030288100962167283753),(1847,981897982156013608),(1848,1459217412196442116),(1849,121510330744965),(1850,3911169165218134999084),(1851,8264952076524132671509),(1852,12618969110135473250311),(1853,8855247886883912065045),(1854,6494042131851214160008),(1855,139104865493118),(1856,1076480171736342663),(1857,99136086609449551411879953),(1858,111225344837137533896097839),(1859,99135754514013029111234565),(1860,15089819494548301324294),(1861,14093884496544566591535),(1862,945897415875457571913424764975),(1863,2150145887743171664255145149112326),(1865,8117526762517664243845),(1866,75264155684703894810968198),(1867,1950115267661439017),(1868,623994323909180582197724250245),(1869,8191286718314249896081),(1870,812122821762973230237036380165),(1871,25692699261630871540932613),(1872,314474553079782138635239276582),(1873,1720444885033271343),(1874,8523395679932774629508),(1875,75263823593770421912248452),(1876,986405427121127564),(1877,136349710737540),(1878,74357830281905344559308966),(1879,136354543149262),(1880,1117016417277452433),(1881,1013423728363749521),(1882,140204377366732),(1883,139654687866904),(1884,1062184593451192374615928389652),(1885,770030744179842629739735072788),(1886,62568921720526574835605640),(1888,1121522764005490790),(1890,812186592599899358982828531782),(1891,1927609368179474524),(1892,7231902889799566033029),(1893,9150657044827889516646),(1894,574473999745594265594571169812),(1895,111225344864161882050240585),(1896,76171182117836391183908996),(1897,257515709381291294091886362632),(1898,103669226315049890379669511),(1900,1261048029516038151),(1901,124830151204862002941583385),(1902,262469585601321000657611857940),(1903,9408915964910768808070),(1904,136349844816004),(1905,71939646596769812619509894),(1906,136904231428192),(1907,76171182140351090248646804),(1908,16912449632),(1909,12544348973408069525572),(1910,2535563671855448907461402672087084),(1911,7674638256168252833927),(1912,4649056922774018555943),(1913,767560909431247135197869998102),(1914,51510140682745134901314672666249207830),(1915,136904701649022),(1916,837764099563724943),(1917,127007888580741),(1919,1873567272162541630),(1920,32039744336098754963087385),(1922,4575269945379467411493),(1923,4575269946479180365861),(1924,1400689311288639550),(1925,93696400077055434808459286),(1926,990895282853142668),(1927,257515709381291294091886379025),(1929,2150190459932442673652468245798932),(1930,16980385984),(1931,2213847997219260776468),(1932,10330613578272711319569),(1933,136349105725449),(1935,3837386685926659661849),(1936,463918595274252313),(1937,9076838540037728886919),(1938,1112510068535361684),(1940,131956831748201),(1941,1261089810957910024),(1942,8191250689517230932103),(1943,15089733919008555704326),(1944,8227819876156455968841),(1946,124825649627337670324174911),(1947,1062973771169046661),(1948,2072817),(1949,1072144329443128163047143702532),(1950,5111721884058794669231065699352716),(1951,1657456611449176161),(1952,77078207960923108731953225),(1954,66498890031614532596695173),(1955,8117549295912521187534),(1956,9076798001589942640711),(1958,76171514195261263820718244),(1959,8302021240249244057760),(1960,111225344864155832655675433),(1961,1639371844329447468),(1962,65969227100266819955268136196873854997),(1963,623994324093756124721187127444),(1964,137455463973027),(1967,1035947775090065607),(1970,999917878962077875),(1971,609133602681357510002217107588),(1972,4685981958111478079561),(1973,122609976647877),(1974,37783470270965980770877486),(1975,500914421643819640010504582637496452988972),(1976,12618144960200965808201),(1977,67798335410198960808242130852264820780),(1980,1062973770632175749),(1981,1531274456545263635),(1982,42207532655818064186526375102639046791),(1983,126457864577158),(1984,628949711544995949054439104698),(1985,628947897750361596845895565510),(1987,119996218102232281767944212),(1989,8855504620655411175605),(1990,1387137825576951828),(1991,990910129816895621),(1992,262472306053458114634186285122),(1994,9187478468785342161058),(1995,10625653371771702935561),(1996,111229993457173206344794153),(1997,12138453053641413148710),(1998,2292184663154700393794776561139737),(1999,13023973340269412933726),(2001,8117526774611486359576),(2003,4685950410921437724716),(2004,1144046262788145343),(2005,14228693133),(2006,594281344893407867997734977670),(2007,130870057224840103577550873),(2008,131953543258246),(2009,8707908162163903733966),(2010,139104865665236),(2013,999903583431557262),(2014,544756488549360165234882478216),(2015,1080977173958058118),(2016,4686035994709265653833),(2017,1711436584253612092),(2020,8117414164280642846865),(2021,66498041382293656504058001),(2022,56494339993990114379708428226505752596),(2023,1148538314254655638),(2024,7969714099905612619909),(2027,138555176222760),(2030,38387896287282400837746729),(2031,279796514062316369574277357590),(2032,16711950460),(2034,13208337187766832341039),(2037,138555176222744),(2038,2292174754797539066595951394349060),(2039,812120101421570639296444309529),(2040,609136625549358436973670629510),(2041,99135754491495030840303621),(2042,7674566190327676313649),(2043,33615953909756117758072579331456417519918586576900),(2044,132506654777517),(2045,544751954929962657785800917128),(2046,77076658727187332730142862),(2047,67102504229050576308150414),(2049,8523368657784918974599),(2050,138552828133500),(2051,16711688244),(2052,12544348973407935283220),(2053,131955690741894),(2054,5111783786803857598217099603673220),(2057,8191250689517230866567),(2063,119860593467525),(2066,1080995317242536077),(2067,95043827675928402801898306081223493289915441576509481),(2069,1040450275608510599),(2070,2576175538829796663165456852115536),(2072,1139547609352544404),(2075,436896998315434009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596219 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fda189c4cd1a3d 0x2cc477d831308da 0x39c01182071dca 0xc243c3872f0282) (w 0x74c0908677050e 0x173408a80bd0c62 0x160c030825d05a2 0x58437f4023830e)) (q (w 0x77415c837f08ce 0x1d9c7aa87370dfa 0x7d44e4887709ee 0xb0409089d105f6) (w 0x97610a897a82c3 0x1fac28542879c76 0xdac3f1858112de 0x17ac07487cd0e02))) (q (q (w 0x383c78b81dd0d52 0xcdc6fc868d1846 0x34445ea828702c2 0x276c4e888250ff2) (w 0x1c9c396873114ae 0x1ec2e081450e52 0x165402c8023041e 0x2f409082c110ee)) (q (w 0x8e0308631022a 0x119443c83a51b35 0x1e64732839707da 0x3a438086f70b02) (w 0x332c0ee86a90bd6 0x37e43468c231c1e 0x34445ea8161066e 0x295c4ed89d11702)))) (q (q (q (w 0x21dc39487270e5a 0x1662e0807b0582 0x2eac32283f5072d 0x11242e08b81104a) (w 0x17ac28542878542 0xa1c4228e0f0d52 0xa1e34683370346 0x1d8c28385eb140d)) (q (w 0xa1c22282e70bea 0x16043cc8e6508ca 0x1bdc39e88150fc6 0xd6c44387cd0e02) (w 0x21dc4e88da917aa 0x36ec2e0807b0582 0x22f407780e90242 0xa1e346823500b2))) (q (q (w 0xb9c27f8ac110f1 0x128c2c08cf28613 0xeb42328fc30e02 0x1e643f083ed0a16) (w 0x18e410f43138d52 0x1bdc1d681f9181a 0x1aa42f583090626 0x20f43a987a71c1e)) (q (w 0x21dc19b868d050e 0x36ec2e0807b0582 0x22f407780e90242 0xeb41f6428780b2) (w 0x87c729879b0f9a 0x58470387530f4e 0xc262e0807b10ee 0x76c6888a8d1bb9))))) (q (q (q (q (w 0xc22189c5c1053e 0x22f40778dbb01d2 0x4841898059050e 0x158450340598582) (w 0x2f408a844506ae 0x160c2e2825d0046 0x1642ec85df0bb6 0x4542ca820f0b82)) (q (w 0x1660118061017a 0x13fc5288aa510e5 0xfc41ad885107ca 0x2fec41e87ed0ace) (w 0x3b6c299889706ba 0x97622288770d12 0x28c543805d047d 0x233c42d82611742))) (q (q (w 0x5d42788e2911ae 0x32d4304825d00da 0x126c33b85830b8a 0x1640c3819d03a6) (w 0x1846c3855d0c62 0x454011819f017a 0x3cc75c8226847f 0xcdc1ae8e7484bb)) (q (w 0x89476e865d0672 0x1654079845f1d72 0x1a2409082c110ee 0xa4c5d18b24844b) (w 0x1ae41d1805f00b6 0x81c6d880cb158a 0x147468c87dd008a 0x45433b8339066e)))) (q (q (q (w 0x17142c180bd00c2 0x32e26688cf1df6 0x7cc1118a7d05f5 0x7645cd8d16850f) (w 0xa4c0cc8f4d0a56 0x3a5402f805b0472 0xa1c56286b90b5e 0x1a24112890b0196)) (q (w 0x243c4678ef70d6e 0x126c02582c10cee 0x45405e80610242 0xb4202dc5c50b06) (w 0x61c11f805b061a 0x8c0ce863100b2 0x40341b08bda80b3 0x345d080a300ba))) (q (q (w 0x242442f8d8904c2 0x8544a4819f196a 0xb544a285830b8a 0x1841698677041e) (w 0x2f424d804b022a 0x8c0ce863103a6 0x8e02c83b500b2 0x3fc480680150521)) (q (w 0x1e1200ace2908ea 0x9840f982fb195a 0x184160820f00f6 0x254c08a86310242) (w 0x32d405e849b200a 0x3f5c0258023141a 0x2e2a011c04b0046 0xdfa02cc0230096)))))) (q (q (q (q (q (w 0x21dc27b8f5515fa 0x264202dc0ef0242 0x391445e805b0dd6 0x45405e80610046) (w 0x244c02d88bc80bb 0x1dcc688805d1212 0x2f403082c10e4e 0x14cc59a8059022a)) (q (w 0x2f444b835d06b6 0x238202dc11500b2 0x17601185c90b9a 0x17e48b830d11c1) (w 0x1a41bf8afd0405 0x3b8a065c12100e2 0x7cc0c3c609081e 0x21545928bfb1c8e))) (q (q (w 0x1f3457d8045075a 0x165420e84f706fe 0xd6c090849b10ee 0x20f41f8889706ba) (w 0x3b6c3f685330d12 0x1a9a10ac0ef01d2 0x50a112c33904b2 0x4842ca82150196)) (q (w 0x1d3427b87270a66 0x20f43b982250e3a 0xd7416086891db6 0x2424065c89706b6) (w 0x237c06542159226 0x17410a8e45061a 0x2f408a806100b6 0x58202dc0590046)))) (q (q (q (w 0x242a02ec2c11a22 0x3b9446d40cb8662 0x1ba4375890e82c3 0x245a10ac06d00b6) (w 0x854011897f0dda 0x32d202dc06d00b6 0x19dc4b08583002a 0x8c24d804b05a6)) (q (w 0x1640308d870b8a 0x16c35b811502ea 0x16c24d86bb017a 0x126c35d4015817a) (w 0x25fa025c0bd00b6 0x8c00a804b0dae 0x147468c401580b6 0x11c409984b88047))) (q (q (w 0x4cc09a87dc8097 0x16e33c8b1a80b3 0x3852030c349003d 0x3cc57f406d95f2) (w 0x8d47f2833b075e 0x1aa46b38e410546 0x276c4028825146e 0x21444298855145e)) (q (w 0x17b4344860b109e 0x1b429a85bb1916 0x27b205ec4450a0a 0x1dc43c880bd196e) (w 0x1b429a852f18a6 0x141464585ed0bd6 0x130c26588d710e2 0x3da42dd844511b2))))) (q (q (q (q (w 0x237446f88d111aa 0x238437688db002a 0x1cc46fa40bd8dd6 0x23920bac82b022b) (w 0x2f605e82158dc6 0x1f6211ac5eb1d89 0x966380823f8e96 0x1fe401381190e1e)) (q (w 0x11145f18a47051e 0x98628282c101e6 0x2f605e86d911cd 0x118442289290c81) (w 0xa1e2828b110d4a 0x24a451784612011 0x314c70a806d109e 0x1dbc15182870bd6))) (q (q (w 0x363420e87670e3a 0x1b64473860b0d12 0x5446e88df11a2 0xcdc19c80f30a0a) (w 0x236c37588e1039a 0xd2419942878dda 0x67c14390068523 0xa1e51d86ed11b6)) (q (w 0xc1400f826111a9 0x237446882871476 0x238437688db002a 0x148c3d542618dd6) (w 0x65c7ff8c20850f 0x67c18788708527 0x39ba168c6ed11b6 0x148c28a870d0152)))) (q (q (q (w 0x108c6f288d8860b 0xb4442d8305086a 0x28dc29185151cde 0x28441b989ed10aa) (w 0x5446e889306b2 0x238437688db0d3e 0x239c13088d70dd6 0xc1627d819d0db2)) (q (w 0xc2646c8f6911a9 0x239c470801511ba 0x108c2aa82928627 0x39bc42d80a90626) (w 0x224c291851505a2 0x1a7c37688db0dd6 0x67436c826111ae 0x3dac7ca4293860a))) (q (q (w 0x23547b488d905a3 0x238400a88dd1126 0x236c36c88e70526 0x98446b86eb0dda) (w 0xc143d58308860b 0x1bb446d801511ba 0x98446b86eb11c2 0xa4e14986d911ce)) (q (w 0xdec64f8ff50e09 0x4cc2228ab110e2 0x235479481a9025e 0x11a467c83a31bda) (w 0x108c44888ff0cf2 0x31ac737852b14fe 0x1a7c27d85230a2a 0x5446e860b11b6))))))) (q (q (q (q (q (q (w 0x1b6414988e70d12 0x1bb405e826111ae 0x235205ec6eb11c2 0x5446e88d9122a) (w 0x1bb446d86eb11c2 0x2e7446a430591ce 0x224c1828f950a56 0x239c344801511ba)) (q (w 0x1b6414980bd11b6 0x235c37588e10dda 0x4646d340bd84c2 0x2f605e821484c3) (w 0x34ba10ac39f0fa1 0x2e32149c1bf0576 0x6a41b285570266 0xc260878f8e860b))) (q (q (w 0x38b2189c22514a1 0x156474d431d97f2 0xcae33484948647 0xcc603880ef0285) (w 0x272199ccb7136d 0x6a44d68ea9069a 0x1547bf433b87ba 0x37b4049870d017e)) (q (w 0xd1e7398f8e80ab 0x7a1a4c769003d 0x2f446743578222 0xdce0848cec817b) (w 0xdee29183990931 0x3a9a1c3cd1d1c65 0x5b40cc4395821e 0x6b470f416d8336)))) (q (q (q (w 0xe7633486288337 0xfd61f1854d11e1 0x3efa166c2cd003d 0x6540cc8d230146) (w 0x44463d44239d66 0x184c5fa86428223 0xc0e181801e8857 0xabc386818b1f95)) (q (w 0x11041ea418b9422 0x212459d42af96a6 0xd4400f442f8f9e 0xbbe177801e86a3) (w 0x7a086c10d003d 0xbb400f41018202 0xc06180801e85db 0x7a165c2cb003d))) (q (q (w 0x79c00f43438686 0x7ae0f5801e83cf 0xc620f7c1ef003d 0xb4c18a431985a6) (w 0x7c616981f0862b 0x7a218c77d003d 0x24cc00f44719796 0x122e68a801e890f)) (q (w 0x7a254c2d31ced 0xb4c73d44ab9a66 0x11e16980468963 0x3e226bcf37003d) (w 0xb4c19440f985a6 0x13a67c5801e8653 0x7a275cf79003d 0x359400f44ed9f5a))))) (q (q (q (q (w 0x13e6169883889e3 0x7a287cca3003d 0xb4c7ab45139f62 0xa0e141801e85a7) (w 0x7a28dcc19003d 0x3fe400f4105820a 0x1486324801e8a3f 0x7a2a3c589003d)) (q (w 0xa4400f4559976e 0x7e088801e8523 0x4464b1801512b5 0x38da2bcc1dd09a5) (w 0xea43804589823a 0x3db431c876707a6 0xea635486ab0d1a 0x16ae10f8b8307a5))) (q (q (w 0x25da2e2c1db05c5 0x148c1a245c98db2 0x1a142c745cd8a2a 0x39c24c8c7f03b2) (w 0x27144ab8ccb05b6 0x316c6f945df8582 0x167a2f3c2c105f6 0x251a2fac4810cae)) (q (w 0x17de3bc87591882 0x2362310c35b13cd 0x544b5830d0bee 0x17dc31085c88bef) (w 0x2bc417d8119023a 0x249c4b6877313a2 0x23640fd90070582 0x17de00a896b061a)))) (q (q (q (w 0xd6c16f80ef18f9 0xb045788c5b0c42 0x18a608e811903f6 0x177a31cc6eb12e1) (w 0xa741c683a909f6 0x310410f887905b2 0x1e144ed87591702 0x7ec493896d0f02)) (q (w 0x25ac2de82c11a22 0x3a4077807b002a 0x172631485c88753 0x13dc50f860f1591) (w 0xbea2efc5bd1ca6 0xea40a140c38186 0xb0417d87870e5e 0x1ec00a896b03f6))) (q (q (w 0x18a637689688c1f 0x1b8c4ba85f70c1e 0xc3446c90070c72 0x24842ef460f928e) (w 0x332c16f833703ba 0x11141608d1103f6 0x177c1d485c88bbf 0x544b5892712da)) (q (w 0x17dc18688d91a22 0x401c16086e312ea 0x251c314860f0c72 0x17260778dbc8753) (w 0x76c578835b0bcd 0x1d6462085df83ba 0x179e3b9877913a2 0x17de2188add0955)))))) (q (q (q (q (q (w 0xd0e165834305dd 0x183e26084691e8d 0x10c2314c67d1861 0x399a290c5210b4e) (w 0x1fb22d3c5ed1bae 0x187425346398f16 0x187650089c90dea 0x26e231fcd9b0d51)) (q (w 0x5448c40038006 0x1f3439f81a28c83 0x219c49b8bda8c8b 0x28bc54b423d847a) (w 0x4bc25f464794ae 0xea4187887e8c93 0x389a32ec90d0c9f 0x36dc3c28699100e))) (q (q (w 0x19744b9467783f6 0x8dc3c9835e8d0b 0x19647368826846f 0xb8c16e81db03ba) (w 0x1a4e14e8e8486bf 0x3ab2356c1211e2d 0x198461746bb8412 0x7cc0fd8eca8d8f)) (q (w 0x46c21e8f2e8d93 0x10f60d98fbc8237 0x1282366c11b12dd 0xec44e48a67145a) (w 0x23ba250c5310c1a 0x14cc51f46fd886a 0xbba37fca011392 0x11a44f2470583d6)))) (q (q (q (w 0x148c63747138212 0x1cde2a98bdc8e67 0xd4a05ec0bd11c5 0x38e432a83351386) (w 0x4340c146558d7e 0x11143ca473f811e 0xb3c1ba802e8e9b 0x18ea167c549025e)) (q (w 0x3cc00547698872 0x16c1f383c28017 0x389a02dc679098e 0x10fc1e643e793de) (w 0x9c47134771871e 0xafc177427197ea 0x541f1805a8efb 0x1e4e0228afe80b7))) (q (q (w 0x100e7d584031e79 0x118c02480f50f49 0x1dc424288790d86 0x1dc6222838f16fe) (w 0xbba3cace3315fd 0x234c5c847a596ae 0xa423d6c60b0ca6 0x32cc4b946958d2a)) (q (w 0x311c2d147b392a2 0x1f7e2ef8a448f83 0x2efa180c3010179 0x1eb42404425884a) (w 0x280413d8af08fc3 0xa13dc35d13a2 0x43c1a347e39b6a 0xf8c1ee8456868f))))) (q (q (q (q (w 0x1fae59086a887c7 0x356a40ac68b16d1 0xb140ee835f11da 0xb7417186590586) (w 0x47437b42c58b7e 0x1414088435f8232 0x4462ca80151346 0x209e2d78edf0b65)) (q (w 0x20c61af870f1061 0x21dc2b8828f0ff2 0x100c0c1428f81e6 0x28bc4ed89bc9073) (w 0x1ec5028c4090b3 0x79e0f380bc90b7 0x2daa360c84b0d81 0x4c449d484b98a2))) (q (q (w 0x3bac00141318256 0x24ec7558aea90bf 0x16e4654898a90c3 0x218e10c822103f6) (w 0x2f2432c9af0f9d 0x2adc6d74869861a 0x21ae30585bd1c2a 0x1bb4437c6d91309)) (q (w 0x5409588a290e3 0x1fac665412b8996 0x2f23f5ca5713b6 0x43417745d38ba6) (w 0xe8c0f98dce90e7 0x16b609085ad0b5e 0x16be2aa854f12f9 0x4a43fc0a31dc1)))) (q (q (q (w 0x2d6c06484ef07fa 0xdd41bb818302f2 0xac413644ef811e 0x17ac2838c8a8563) (w 0xa601480cc910f 0x5f2066cf0913f5 0xd12080c1630202 0x1ad2449c54d0aa6)) (q (w 0x173c49d4895979a 0xc3444d489f8fee 0x1ff42df80bd061b 0xe1440c88c3002a) (w 0xc3618683849137 0x1fdc18686eb0621 0xc361c28e310272 0x19e47ac86d51f01))) (q (q (w 0x91e00a824708d2 0x22fc65c81fb0179 0x1fec1d58e311136 0xe2c6088d05048e) (w 0x543fe87f70b9e 0xe8418683851032 0xe143fb85cf0b52 0x4e402342479276)) (q (w 0xc362aa8cfc808f 0x36021c2c5490b5d 0x6e47e843a1835e 0x19ce1ec86728b5f) (w 0x1a5a1fac67d07e9 0x114c14943e987d2 0x1a5e2de8e6c8527 0x1a4a3fdc5d91bf9)))))))) (q (q (q (q (q (q (q (w 0x33c00146938b7a 0x13b60e984ec819f 0x2a6a3fec5bf1689 0x17645aa489b8bb6) (w 0x1a6e0d3869a9147 0x3ffa455c08f1aad 0x324c0b848ad8352 0x9c613a827082e3)) (q (w 0x169a183c613060d 0x19ec41345a78bb2 0x10462998410904f 0x3fea45ac55111ed) (w 0x6e446548c78366 0x14860d385209197 0xae22fbc1a70bed 0x17046f042b983ba))) (q (q (w 0x229634f88a4919f 0x2f22eac5d50179 0x78c05e42ad855a 0xad615a80bc83c7) (w 0x2f215bc2b70179 0x171c05e45d18ba2 0x172e2e580bc8b8f 0x2f2153c2a70179)) (q (w 0x1fc05e40838106 0x8be11780bc80ff 0x2f2115c22b0179 0x81c05e4205840a) (w 0x7960f280bc840f 0x2f20f4c1e90179 0x8b405e42238446 0x8a611480bc845b)))) (q (q (q (w 0x2f245fc8bf0179 0x83c0f840bd8462 0x226107808883e3 0x175a118c20f0635) (w 0x83c042431b841e 0x21e1078086810b 0xc4218cc20f0631 0x83c18a4311841e)) (q (w 0x2608c8008841f 0x1f9218acc070665 0x79c2c743338c62 0x24ec43487dc8baf) (w 0x7c480387dc8fcb 0x162c2c782650fca 0x227c123838b1276 0x163c13281f08fbb))) (q (q (w 0x286449d42658b16 0x173c132830a8fcb 0x24ec1c582470fee 0xcc43a842478fca) (w 0xb7a1c5c04f0756 0x960778143004a 0x24415680830191 0x354c7bd87008fcb)) (q (w 0x23460538902913f 0x14d42af842b14a1 0x2442215c6890a0e 0x234e00a8883061e) (w 0x202642a880916f5 0x6643348ded0c91 0x4bc33e85570c56 0x11a43624649834a))))) (q (q (q (q (w 0x1d441d18b968d8b 0x1894022826f1f06 0x60c38487dd0682 0x198c22e846d0386) (w 0x39c07780e9092e 0x1b144b985a907b2 0x133c44589390a32 0x162c2ff886d0b2a)) (q (w 0x160c2c781e703d2 0x26742e085b90732 0x13344a883dd0ce6 0x3c6c15a80c88b53) (w 0x5040a1819d00ca 0x48416f877b0e5e 0x25cc2d487518582 0x133c44585190d8a))) (q (q (w 0x79c0ec886d150a 0x19cc4ce85c10b1e 0x162c2ff895107ba 0x13341cc85b90b06) (w 0x1bbc48c458b8c82 0x162c580899d0b53 0x2f222c5c4cd12a2 0x276c42983e5196e)) (q (w 0x14e429b8803100e 0x1a2414683db0c16 0x1b9c36e89a3134a 0x15fc4c589391326) (w 0x219c78d8a8087b7 0xf641ed8fb28c83 0x1b144b983dd07d6 0x26744a885190732)))) (q (q (q (w 0x2356266840b0dde 0x102c46a822b0b21 0x25cc1f583db0732 0x254428c83990d8a) (w 0x8ae26686ef133a 0x6521edc64112a1 0x1b7450889a51e62 0x125c06c80d71186)) (q (w 0x180c3ee899d08da 0x1034041807f0bf2 0x71c15a84510192 0x14641cc86c512e6) (w 0x2eca06bc4cd12a2 0x32f45548f7104e2 0x268c36e89a50d12 0x264c1f585e90bfe))) (q (q (w 0x48441a40d99272 0x15ec206440b9316 0x299c4e4898b01b2 0x1ea43d389db1402) (w 0x25444c583ab07b6 0xc0206ccf1b10ce 0xe6428c840d0456 0x100406c83008457)) (q (w 0x162c1ee822b1d62 0x1b144b984cf1116 0x1bbc4ce85190732 0x102c4d240d9899a) (w 0x219c78d84490dba 0x17fc43680d712a2 0x25cc377899d01b2 0x222c28c83990d8a)))))) (q (q (q (q (q (w 0x35e266898b099e 0x35a06ccb651ddd 0x2544267888b1e42 0xe6436289731316) (w 0x246206bc4cd0a32 0x1da206bc0d7099a 0xa9c638422b8c1a 0x269460f8c028817)) (q (w 0x1da61548c708c83 0x1da40e388c3003d 0x1b9c2c1859110da 0x219c2288919038e) (w 0x19cc4ce88250666 0x2e042c5875907ba 0x35c09081450e5a 0x14641cc86c512e6))) (q (q (w 0x133c445895100f6 0x1b74320401f899a 0x128c1d185b70c12 0x7cc331845d094a) (w 0x87424b829f053a 0x7c0ec82ed1172 0x24e44c9858b07d6 0xf74339899d0b06)) (q (w 0x1c9c50089c91232 0x4840a2872d0eb2 0xe64362897301ae 0x222c4a8807b0a32) (w 0x133c18c84cd099e 0x3c6c63b401f899a 0x70c0c180d9066a 0x39c24b846d0712)))) (q (q (q (w 0x21b40ec81e90ea2 0x2a142eb858f0bfe 0x246400f85c71f66 0x1b144b988c307b2) (w 0x133c44585190732 0x160c1ee8673099a 0xe5c684401f81ae 0xdac2d9879d0746)) (q (w 0x11b41c48045040e 0x3a424b866308ba 0x11dc073813f01de 0xdac3a8891886d7) (w 0x254449c89731186 0x17fc43681d903d2 0x3ecc54285d70b1e 0xe641f583d90b8e))) (q (q (w 0xdae2c183dd0ce6 0x226044810f0085 0x1d4c52b8df900b9 0xa840ec88630eaa) (w 0x3ac41ff88670b22 0x129603d899307ba 0x98c2ebc03903e1 0x3c92131c591081a)) (q (w 0x16140f88475007a 0xd045b28c7083e3 0x2240878e9305a6 0x133446184cf0a32) (w 0x2e92044c86d033a 0x269415084490d12 0xcd406c86dd10ce 0x125c0c1846d0712))))) (q (q (q (q (w 0x268c4ce88c305a6 0x172169c86d0bd2 0x1ca43938a5704f2 0x22416980e7117a) (w 0x1294131860303e2 0x264c1ec80471346 0x19cc4ce858312e6 0x7c1b5819d07ba)) (q (w 0xe64362858b01ae 0x133c44589510a32 0x18448c4047899a 0x21b4044c3570306) (w 0x6741ee86730bfe 0x133406b8047003e 0x1c6e541f18a32 0x32fc1378aa90ebe))) (q (q (w 0x92c4d28d6b016e 0x1b744e487191652 0x24643a9875b0522 0x219c15084491c6a) (w 0xfac1ab80951b22 0x24e4461899308ee 0x1ec1ee8673133a 0x25442c5801f06d6)) (q (w 0x222c023812109e2 0x13343628973099e 0x35c2c1859103b2 0x14640f8840d011a) (w 0x100404440078732 0x7c0ce8047000e 0x20b2003c4cd0a32 0x10546a182c109c6)))) (q (q (q (w 0x2a7c2cf859d04ee 0x2804533860b13da 0x21a00fc6a1066e 0x152419e40478062) (w 0x13dc22e8e6a8113 0x50a05bc3370926 0x25f2024c049009a 0xfd444c804d9656)) (q (w 0x13206bc469002a 0x2d42026c4690aa6 0xe543e88133073e 0x19d4458804d19f2) (w 0x35c234801507ea 0x30045f7404d9302 0x36bc5b586090cb2 0x35e0fd89d114ce))) (q (q (w 0x5da0f8cc971961 0xa462e3858303d2 0x299c3c58f911b5d 0x16f4305897b1256) (w 0x18ec209856485a7 0x2ddc77686a30bbe 0x1dcc40f83e5138a 0x142428082d3107a)) (q (w 0xb040fd897b1256 0x19dc1ad86891b1a 0x21aa169c5bd0c16 0x4d429584bb0746) (w 0xcf6234867919fe 0x299c50087ad1059 0xf761d1848886d7 0xe161c28399050d))))))) (q (q (q (q (q (q (w 0x662200c5551761 0x36da206c4b71bda 0x43c3ee44139096 0x7c2244d03111f6) (w 0x16ec75041f188d2 0x59404f87dc894b 0x27e0ca819902c6 0x12ee4c0830f121d)) (q (w 0x1a6a014c0291995 0x1fc63944cd8b9a 0x1466156809309c7 0x4c00c801d0fb9) (w 0x76373890a8027 0x129a2a9cf211319 0x32922c2c8c10716 0x26a432d84650b92))) (q (q (w 0x7942fd878e8b17 0x24c156826c8b3b 0x7942c6460383ca 0x49e12881268c83) (w 0x12dc315805506cd 0x74e2ab867d03a6 0x121419a80e71071 0x28bc1c68fab1aba)) (q (w 0x2941a2462b8a0a 0x29677780c7012a 0x294228844d0689 0xab4153824a8cb3) (w 0x1c6605480128d43 0x6c00880170fb9 0x5e1b286488023 0x13fc28386a31edd)))) (q (q (q (w 0x19f46c181d28037 0x3f3c191801283a7 0x18043014649835a 0xe3433787a48c07) (w 0x1aaa3a8c5930b1a 0x395c40a87630bd6 0x1da615a80bc8d57 0x109c13683ff08a9)) (q (w 0x22021ffc0930192 0xe3442c44bb8976 0x4d4726479d8bd2 0x1e961df820700fe) (w 0xa5a1e0c2ad0781 0x8141b480a7054e 0xebc27243698c4a 0x1eb6653899489cb))) (q (q (w 0x12dc33483a301ad 0x31ba06bc67d0972 0x49c5f344b98372 0x287c08c84d28fa3) (w 0x248472948159b76 0x205643b8dbb102a 0x20d60868a4d05dd 0x20e63fb84dd19f1)) (q (w 0x35e488812f01ad 0x1c12058c6cb0161 0xb2c549435186a2 0x7ac3008b848597) (w 0x10e4419470586a6 0x7b404083fe9097 0xd04483824b048e 0x28c0538b4b060a))))) (q (q (q (q (w 0x6bc09783650332 0x4f43a3893e848f 0x351a09ecc1306be 0x59c290485987e2) (w 0x2a417445218aa2 0x218e0358da68aa3 0x2fb244cc2c11a21 0x1fec35248b1866e)) (q (w 0x15de04985769173 0x1fda461c18d02f1 0x138a46ac07f0106 0xd1c00987dd012a) (w 0x6ce0d9824891af 0x14602b80510491 0xf0a02bc3090fed 0x1a6a1e1cded2026))) (q (q (w 0x228c70748d98f4a 0x42c10a42338466 0x237608484b891b7 0x39c46fcbdd1815) (w 0x6e60dc8d3091c3 0x31a471d00b11bd 0x1c660d38d310e32 0x14bc3af873b0341)) (q (w 0x35342b885670ee2 0x22523b8c4450b2a 0x199c7d58b3d0bae 0xf4a2ebc6b50306) (w 0x8721e6c3cd10c6 0x1e8a035c06b03fa 0x76c16b829b1c12 0x13c0d0821d043e)))) (q (q (q (w 0x1d7c6d383c70e76 0x11745bf847f0902 0x15c41e683a3097e 0x14bc2958d4d145e) (w 0x155453d404f888e 0x29c09784b9068a 0xa6e00889311ba6 0x4bc14d84010a2d)) (q (w 0x1fea16bc34f0537 0xa747a844019a22 0x3c1c16f44b98c26 0x33d4497475f85ba) (w 0xa0629a82808f47 0x23c0498367013d 0x38643d648638022 0x1c3c50086548f5b))) (q (q (w 0x1fe43f685e90cab 0x14d421d856f16da 0x111c61a48e58c16 0x239e4a888671e36) (w 0x20ba13ac2751851 0x4cc3ee46738ce6 0x220c2dd887a91d3 0x23d6580895091e3)) (q (w 0x11a407f90030fb9 0x3524084849291ef 0x11a424d888b11f7 0x4416887aa91ff) (w 0x240e7b587aa85a3 0x19ca168c4fb05a1 0x58c3ee46738852 0x180e1aa8602920f)))))) (q (q (q (q (q (w 0x23c2108e4d0fb9 0x23541428249018e 0x69c0c9819902c6 0xffa063c0a7054e) (w 0x58c46a87dd007a 0x69c6e9817f09c6 0x24c15683550472 0x10e46a141938022)) (q (w 0x52e305814b1546 0x155c5a586a103a5 0x5b20e9c011034e 0xca41258367014e) (w 0xa1600881a71696 0xca622684510025 0x109c32c808f0fb9 0x4a1aac8d50382))) (q (q (w 0x3ac41aa80c9012a 0x240a0e0c8d50382 0x246a1aaca5309f6 0x1bac228c90f0a0a) (w 0x242a1aac6df06aa 0x3ce437586a188a2 0x4427d83551f2a 0x179e0fd85e686ab)) (q (w 0x29442ef87830c29 0x7ec160827905be 0x177e44c86891b1a 0x16ec4048b2916c5) (w 0x20ac32a881e9013 0x17fc40483a7165a 0x182c482869f18ae 0x195629585bb088a)))) (q (q (q (w 0x2db472888e51571 0x16ec222860b0d3e 0x2fc11485929207 0x102c05382a707f6) (w 0x217430180951876 0x17fc481819d033e 0x14ac32a85d318ae 0x4400a8911120a)) (q (w 0x19dc1ae875e817f 0x1a7c1fdc2c10bce 0x16ec30589051226 0x5d45964655922e) (w 0x1a7c27d88e50b62 0x1114305850309fa 0xa2c06341758b76 0x12dc6f6832d0332))) (q (q (w 0x3dfc06040c7802a 0x1acc0c140c19bda 0x3284336803f0b1a 0x23c0f480c1096a) (w 0x23540638059026a 0x5d40ce819f10ba 0x2fc32a85d30096 0x2414489867909f6)) (q (w 0x1adc00a8911122e 0x243c079850309fa 0xfe484890b10ea 0x39f205fca251659) (w 0x1a0c01f40c7854e 0xfe1aa82d10dc6 0xa2e30583590ced 0x2ee2196c60b0d81))))) (q (q (q (q (w 0x32dc14f81db0436 0x182c2de81fb0cee 0x12d62b2872a8437 0x19564cf850512c1) (w 0x1ace4c6850512b5 0x141c6a1895d0435 0x19dc1ae835b0a0a 0x1d7a10dc60b0b7a)) (q (w 0x1b064b2899701e6 0x22642e4895d18f9 0x1cac08c86c10a0a 0xb043c585650ee6) (w 0x19dc1ae835b03f6 0x2fa2b2c60b0b7a 0x86c4b286c10a06 0x1594297855f0a6a))) (q (q (w 0x21dc160867706ba 0x5435985bd0c16 0x86e530887c817f 0x1fe41ae870f0ebd) (w 0x1596160856f1a16 0x20941398c1f0f59 0x1de44e88a671402 0x2942359c60b0ee6)) (q (w 0x1b0666582790672 0x209460f8e190855 0x1b043b987791402 0x182c2dd8a471e5e) (w 0x36342b0855f0582 0x14bc28383d70d12 0x2fc434442b8a6a 0x171205fc6550436)))) (q (q (q (w 0x126c169421b8672 0xf4a169c01512f2 0xe9c20f82a3016a 0x1c6c528876d0872) (w 0x2ab4429860b0296 0x2d62dd8e1510a2 0x17b41f28f8d107d 0x25fc16988688297)) (q (w 0x52c13c80b485a7 0x182c70a88570e1e 0x94a05ac5bb0d12 0xb4c506414b80ee) (w 0xb4405f888112b2 0xfe1aa803f0252 0x3e543d5854d0e6d 0x4427d891d0d42))) (q (q (w 0x1b643fa8966817f 0xfc06a80bf05a2 0x2fc437890e817f 0x2fe18c803f807e) (w 0x159206ac3bb0fb9 0x310c28641298c16 0x14ac29785350776 0x11a423b89391326)) (q (w 0x3c6c3d2898a85a3 0x11144c98c5d0252 0x3af446b412992a2 0xad446a82d39422) (w 0x4449881a90c06 0x302c7b58d0286ab 0x317447380e711ea 0x111423484fb05a2))))))))) (q (q (q (q (q (q (q (q (w 0x219c0cf8f1b12a2 0x28445e8809e85a3 0x197c35a8adb0bfe 0x3409a835505a2) (w 0x6a4498895f00ae 0x26741a7869f09f6 0x260479c89190022 0x23540c982d285a3)) (q (w 0xd3c4af8931056a 0x302a169c0110352 0xd5680587dd1c4a 0xb421ddc02d072d) (w 0x28a401f888b017e 0x2dbc3ec40bf8d3e 0x16c43a580211bea 0x14ac29a8c531d4a))) (q (q (w 0x16c2168c0110a06 0x15bc30887f9022a 0x5d44c582d10aca 0x3cc34f89391326) (w 0x395208ac99d088a 0xa8c65d876f0f3e 0x1d7c71583270d22 0x7fc5ac41758c16)) (q (w 0x291412a817506ba 0x262c58086b3138a 0xb0407989391326 0x20bc1148aec82eb) (w 0x29c14b86270366 0x180c50882b5040a 0x81600885830b8e 0x374c35c82231afd)))) (q (q (q (w 0x19fc2e38583040a 0x15840cf886702ea 0x254426e8445022a 0x140c27e869f09f6) (w 0x24c448c86b7133a 0x260405f89631116 0xfc18c8011007e 0xfc48c8e7f1e72)) (q (w 0x257c6498194817f 0x15c5f9811582c6 0x19fc68181a90522 0x262c0bac01108d2) (w 0x267448c84fb0856 0x258c4a889931272 0x26da102c52b0a0a 0x28041f28c6d0486))) (q (q (w 0x1a243f787ed13b6 0x1a246c680b48447 0x15542a788e2816b 0x2ea20bac1750f4a) (w 0x385405a8851155a 0x15bc0ba898b11ea 0x246427d8951088a 0x2ccc433850512c6)) (q (w 0x24e428384ff0446 0x268c102899d1326 0x6a4099811482eb 0xc640ba41158022) (w 0xfc4c0888b017e 0x340c14887dc82eb 0x3e1a102c4690cfe 0x3cbc360877b0e5e))))) (q (q (q (q (w 0x8144c58a471b1a 0x24e41eb868912a2 0x32da121c2c11326 0xa8e78b89d70672) (w 0x14d462a81150485 0x246427d852b0ac2 0x13fc28389391326 0x1852121c50512c6)) (q (w 0xa8a168c4371442 0x1b043bd872f1be2 0xb441eb87631e5e 0xb043448a471b1a) (w 0x107e5f9809e864f 0x19cc1488a110a9e 0x10ae00881a90b3a 0x9341ba8e93083d))) (q (q (w 0x30244db8a5106b2 0x440d489391326 0x276c1198312883f 0x107c42b884f0e1e) (w 0xb0434489391326 0x1f740b388f88467 0x103c1a388d717e6 0xadc31881150466)) (q (w 0x10ac4c58d8d0352 0x114c67442338d12 0x8cc5e88f6b0bf2 0x262c193819f10ce) (w 0x24e44c989510856 0x23c04188c68467 0xc4e00881a91d26 0x58c4af817102f5)))) (q (q (q (w 0x5c600881a90206 0x6fe1a681bf1f91 0x268c4c0823312c5 0x141c48c84fb0486) (w 0x26044d1850509fe 0x86c62d8a508467 0x1c9c52b89d104f2 0x11479781470e52)) (q (w 0xc244a887dd00f6 0x4544c9893907ae 0x13ec29585610a6a 0x258c27f85071232) (w 0x19fc68142438a0a 0x17241ad81d6864f 0x363455a88990bbe 0xb0434481fb0bce))) (q (q (w 0x19cc2a7832683af 0x25406c434788d2 0x36600881a908a6 0x1141a381d71315) (w 0x75e4a889391326 0x40c08a8f6b1815 0x90c18481d70fba 0x14144b181750466)) (q (w 0x2fc4d1850709fe 0x13ec4c089191116 0xc244b14103807e 0x260405f89a30a0a) (w 0x18a208ac4fb007e 0x6a45f987dd1e5a 0x5d62ab8365060a 0xe5c1dd80ef05bd)))))) (q (q (q (q (q (w 0x269408a817483af 0x268c28289630206 0xfc48c8981017e 0x1941498f1a807f) (w 0x15042a2860e817f 0x30f45cc8f5e8207 0xe6467c8d130cfe 0xc2424986c52016)) (q (w 0x4562be84c108d2 0x130448c81c309f6 0xf6a119c4fb0206 0x2344121c7791702) (w 0xcd41a08c93138a 0x1f62184c011006e 0x13dc38783478e92 0x18ec19b83391056))) (q (q (w 0xe5e079868901b6 0x34a44e28eb10485 0x407c1cb85e90d46 0xe9c18481671f7e) (w 0x363405a853b081e 0x264c2ae84fb0c16 0x70c4ce86891272 0x268c284850101e6)) (q (w 0x8400689190dce 0x68c03b80c28487 0x24843a281f30546 0xee472b83d70b66) (w 0x142428080f3081e 0xe5a03bc67f0582 0x38419b83391ada 0x407c2c985e901b6)))) (q (q (q (w 0x3e0c1d1830902ce 0x19fc2c185c700ee 0x840f482431316 0x264c2ae84fb0936) (w 0x268c4ce86891272 0x3cc48c81c30dce 0x36e4d2823312c6 0x208c1c98aad1c39)) (q (w 0x94a070c63b072e 0x209460f83db0166 0x1dcc3bc8a011702 0xe9c07086a3138a) (w 0x182c6c680b50a76 0x3cc34489391326 0x3b42121c5090a02 0x3232184c58307b2))) (q (q (w 0x1f740b18089037e 0x2261848f83077e 0x262c33f85830b8e 0x126c06d8bf30486) (w 0x1b9c4d1855d09f6 0x258c48c81c3133a 0x36e00889a50466 0x24840ca8021120d)) (q (w 0x262c15187a5022e 0x62c3a280b50346 0x219c72b83d70a76 0x36c21a84490872) (w 0x264c2ae84fb0936 0x3cc0e1899d1272 0x8cc4b185090a02 0x246437389a3134a))))) (q (q (q (q (w 0x353a06dc9510022 0x59c0e089e90966 0xdc41bb80370332 0x70c2be84ad06ea) (w 0x2b1a007c00d001e 0x6fe1f18457203e 0x20c0b388c702fd 0x70c0df8eb1011e)) (q (w 0x3e0c007801103d2 0x24e44c9855d00ee 0x269411989631346 0x2c042c1867f0b72) (w 0x13ec48c86e712a2 0x3e01080db133a 0x160c0078bf30111 0x13ec4a88b010cfe))) (q (q (w 0x24640e1899d0dce 0x222c06d85b90466 0xfc2a48011007e 0x1de1c98ff2801f) (w 0xfc48c86dd001d 0x8ac0b48eec801f 0x86c13c82c50d46 0x214c3878805104a)) (q (w 0x1a2454f885710a2 0x130408a40898b7a 0x3e18c800e81b7 0x4563ac8b810b55) (w 0xfa0b4c6131ad9 0x3e00789190dde 0x3f8400741bf90d2 0xdac3b94233807e)))) (q (q (q (w 0x1a8c54282dd0afe 0x103c21c80e10026 0x36340d5853b0afa 0x126c2e982c1016a) (w 0x244c26386790aba 0x54488860b120a 0x140436b891d0d12 0x3e5448580f30a12)) (q (w 0x24245bc801109f6 0x152400a891700b6 0x3c0df88750466 0x1bb4007405b807e) (w 0x1ba402d8311007e 0x284007c03f001e 0x269414583c2807f 0x6bc1868f6b187a))) (q (q (w 0x267447a898b0da6 0xe6424d81391a92 0x124407f88f70fba 0x11a46a48fa3199a) (w 0x4e427d849b12c6 0x16e4d18919001e 0x175c43385e90c35 0x1d7c073847d05ae)) (q (w 0x21dc4a884450d66 0x140c27e84771326 0xb0400781bb069e 0x16f433b835d06b2) (w 0x1b4c4d2899d0c16 0x13ec48c89a300b6 0x4a05ac981007e 0x18041258bd119a6))))))) (q (q (q (q (q (q (w 0x5f42eb81650bfe 0xd3c27d837102a6 0x24c409789190376 0x40aa070c011001e) (w 0x1ad46a880ff8cd2 0x3a945e885ff0bae 0x2d44c580e1005e 0xd3c23b84fb025e)) (q (w 0x246401f805b0376 0x3ce400889a3001e 0x11a447d405b9346 0x260402d850512c6) (w 0x3c09c84fb0936 0x16c264871280b7 0x33ec6f740b5801e 0x22433b852b06b2))) (q (q (w 0x1b744c589a50c16 0x268c0e2899310ee 0x2d44b184c90dce 0x41c0988d5101ce) (w 0x1bbc4ce89510b82 0xfc007891900b6 0x2241df8a648113 0x2260078d5100b6)) (q (w 0x29942be8d991efd 0x13240e284fb0a92 0x3c48c805b0112 0x71426482ce8113) (w 0x13ec05ac0110dde 0x2464007805b0112 0x1acc2af859680b7 0x20a432140898ee6)))) (q (q (q (w 0x21e44658b29178e 0x4ac4848c8f088a 0x245c2de8679002a 0x19409c88d3061e) (w 0x11f400884cb02b2 0x13ec696890b01ce 0x234c18789170c16 0x1d7a070c12f0272)) (q (w 0x19dc1ae80e10112 0x182c0d282c103f6 0x245c2de86d1123a 0x244c09c88d310ee) (w 0x242c28184fd0d3e 0x1b7c18784fb1a5a 0x243c01f8d2d0d42 0x3c02d830f09f6))) (q (q (w 0x299430283c2807f 0x182c33b83590a92 0x298c37489170b7a 0x157436b891d1432) (w 0x132c18788d3007e 0x3c09c805b002a 0xf9c528400f89f6 0x299c4128c9b194e)) (q (w 0x1944345868d0bda 0x2b3c58687ed0fe6 0x25442228b1513ba 0x22ea01fc9391326) (w 0x3c6c0cf8e4117ee 0xd5409a82d310ce 0x6a4727895f12a2 0xd3c4ce800f11ea))))) (q (q (q (q (w 0x4a202dc9810a4a 0x340c295855511c2 0x6a4498895f06aa 0x11a41a7869f133a) (w 0x19fc36989a50a4a 0x67c46c88668113 0xd3c4ce805b0112 0x98202dc9810a4a)) (q (w 0x2974477852f0a6a 0xb040798565148e 0x23c0418b5a8113 0x2a40cc8bf301c3) (w 0x622094c2b50352 0x60c0bf8bf30062 0x20bc1e18095096e 0xc615a81a90252))) (q (q (w 0x28c42b386531f3d 0x64c50880310a56 0x24c4044819f10ce 0x1a7c4c9800f0c16) (w 0x16c4b180f3069e 0x26744a884451316 0x137473f80111302 0x20c2044c88b00b6)) (q (w 0x15c447787f9004e 0x137461e413181e6 0x8f4386808318b2 0xad405481291422) (w 0x1554098819f10ce 0x24e400781a91c9e 0x260402d8963133a 0x2242938c391116)))) (q (q (q (w 0x59477c40898022 0x4a401b80830366 0x284415a81a91d4a 0x1d7c4df41898022) (w 0x1fb413d870f1402 0x28c42b386530ff2 0x64c0c441ab8582 0x1374098819f10ce)) (q (w 0x14ac044834f1272 0x3cc4ce8e4f0356 0x1a7c445805b12c6 0x64e00789931302) (w 0x67c43382b501c1 0x64c0988ea51872 0x393c0d5852b09ba 0x267449c8993001e))) (q (q (w 0x258c07989810d3e 0x44044888b00b6 0x280c458405b9cfe 0xa3a044ca5113da) (w 0x5c43ee40e1804e 0x1bc20c9c31317e6 0x6fe02d81b38d6e 0xf6c08b83a30c51)) (q (w 0x8ce4a880b31a1a 0x8cc43388d509dd 0x1fe43f88731155a 0x5d40878951162a) (w 0x26742ab83050352 0x4a42e64233801e 0x155c1b281750626 0x8cc121c19f10ce)))))) (q (q (q (q (q (w 0x2c52119c99d11ea 0x258c4a8844501c2 0x3c4ce823301c3 0xc41fe80c884c3) (w 0x2354417809509ba 0xc1445a82b50252 0x67c433855706ca 0x73419a8261033a)) (q (w 0x16c4d1823312c6 0x269433e888b1302 0xc141024031837e 0x267400780e10aae) (w 0x622070c9a51116 0x137422a83ff07fa 0x324277803d056a 0x4a43ee8341011e))) (q (q (w 0xad43d2836911aa 0x219c2ab8365060a 0x3840ce819f0486 0x222c0df89a50062) (w 0x444c0805b1346 0x118c23088fc8063 0x38679c803080b7 0x4a0c4ca791995)) (q (w 0x2a0a0dfc5230a2a 0x27646298921004e 0xce43b384f7157a 0x8163448189066e) (w 0x12dc041818f0479 0x28440d48bd1187a 0x1c2a0c7c01110ce 0x25444338f1b088e)))) (q (q (q (w 0x145405181928467 0x2f440948013106e 0x3640c942438352 0x12340c940d98a46) (w 0x17442fd81e50b26 0x24c08b84e3096e 0xd6450889d700aa 0x8cc06c8bd10486)) (q (w 0x440d482b7001e 0x4c28a819284c3 0x24c61284e30327 0x219c06c82431422) (w 0x6a415b8261033e 0x77c51c42618022 0x12dc61e81170042 0x6a45e881290786))) (q (q (w 0x22847a989e08517 0xa2c1f580bf18a6 0x24e4102823306b2 0x20343a487670c62) (w 0x9844b189510e36 0x262c6c6833909ee 0x3c3448189066e 0x81636d89a51326)) (q (w 0x32401e864d0179 0x20c0538179041a 0x20dc0b38135011e 0xf0c00984b7187a) (w 0x6a415b8bd10252 0x1f742048f0c817b 0x1fc041840b0c5e 0xa4c04a8453045e))))) (q (q (q (q (w 0x6a415b80bd07b2 0x18bc116826c80ff 0x63c14984530bfa 0x284402a8093184a) (w 0x67c433807f06c6 0xadc13084dd040a 0x1a240c483350352 0x260401886db134a)) (q (w 0x3844d1800f1116 0x9c49040558022 0x90a013c9b50ad6 0x1bf4064407f81b2) (w 0x34ec0478083022e 0x19fc5e880131d4a 0x9ec45c40bd8022 0x51c394872713b6))) (q (q (w 0x137405e83eb017e 0xcdc0d482b70c62 0x309c34481890672 0x268c36d89a50466) (w 0x3c445898101c2 0x64a05ec0550062 0x1e9405e80bf81b2 0x222c0078233184e)) (q (w 0x2f602a89810062 0x373401e864b0b25 0x23c04181790192 0x2f440098ea502ce) (w 0x2fc2e581a9056e 0xf60088c270f4a 0x116c0bf822919ad 0x3140418ea5031a)))) (q (q (q (w 0xf42298293012a 0x309c3d280bf09ba 0xadc05e819f10ce 0x1a240c483350352) (w 0x268c4c086db134a 0x172c007888b01c2 0xf6008803100aa 0x13dc3b38c53004d)) (q (w 0xcdc19c84f6804f 0x2b3c21f8c5480ab 0x291c3e680551632 0x20e34482c11b1a) (w 0x343405ec92100a9 0x1fe43f6873104f6 0x1a242238acf0ae2 0x309c3d280be8193))) (q (q (w 0x20c4c580c910ce 0x269449c8993001e 0x20ba041c9510db6 0x28444d68093184a) (w 0x219c06c807f1926 0x3a44b18083033e 0xf407380f301de 0xc415b89811116)) (q (w 0x440d480e11346 0x2d92018c3191232 0xd8405d80a90b9a 0x306c2b3403d8022) (w 0x1ea43f78dbb16c6 0x228a03fc4450e52 0x1fe410d86a51506 0x1ca43988a5713b6)))))))) (q (q (q (q (q (q (w 0x26cc0a3852f0a6a 0x87a041c68900f6 0x276c3ac88b1054a 0x36342df87810f0a) (w 0xb046b181fb0e56 0xe3c45140bb8d12 0x120424286a508c2 0x92a05fca2f13b6)) (q (w 0x5e401981650562 0x3bbc1558047010e 0xa4c22980950bf2 0x3612019c0110576) (w 0x40c06d40478cae 0x326018851d0386 0x121402a8393068d 0x1c9c52b8a2f04f6))) (q (q (w 0x1a2407981890e52 0xe4c570807681b3 0x50c08c825901b7 0x24e44338f1b0892) (w 0x25444b180f31db2 0x12141c9889e81c3 0x1dec13d8a5f0ece 0x1f62081c0f30ee6)) (q (w 0x3cc01281411c02 0x9ec4f541298582 0x12140a387c50346 0x46412c839300e2) (w 0x3cc76c81030252 0x16e47668b0080e3 0x157403880b301c2 0x3b640818a4503b2)))) (q (q (q (w 0x62419b833901b2 0x268c4a8868901e6 0x24e401889190dce 0x258c445800f1326) (w 0x1a9432b801e81c3 0x1c9c51789db0902 0x1cc421786890e52 0x267407089a4803f)) (q (w 0x246436e89190192 0x118c06f40c98062 0x28bc13d85c90902 0x3cc394872714ae) (w 0x1dfc40a40e18582 0x40c52285c913ce 0x3846dd8ed90232 0x1f2419c83370582))) (q (q (w 0x322070c68901e6 0x4412540c98632 0x5060088a108253 0x10c20bfc0111639) (w 0x441a0418d8022 0x64e0088388831f 0x31a2102c01107c1 0x44255420d8022)) (q (w 0x8a60088dd28437 0x3d9a116c011062d 0x44752422f8022 0x90e00883668467) (w 0xd82125c0110879 0x447ca42618022 0xa3e0088b488517 0x232a149c011118d))))) (q (q (q (q (w 0x4445642a38022 0xac60088ffc854b 0x62a15bc0111925 0x442fb418b8022) (w 0x27e008809e858b 0x91a167c0110729 0x4429042478022 0xb4e36d89a48023)) (q (w 0x246406486ef0061 0x7ec3e38f508063 0x3d1a064c5c10c16 0x11a46708d390302) (w 0xc1631c856685bb 0xc2662d8e3d0971 0xc2189c6390ad9 0xa8406443178142))) (q (q (w 0x54c14d434180f2 0x219c3788347869e 0x16ec33b83590682 0x269401889190c16) (w 0xc5c4a8899d1302 0xfac35943559316 0x1d7c18680190a5e 0x258c0738d510356)) (q (w 0x1a7c687893105ae 0x11144c98939001e 0x19dc1ac83090582 0xd04433860b0b76) (w 0x26744d289190062 0x314c0d083128033 0x358c38e87670e7a 0x644d18689110e)))) (q (q (q (w 0x19dc184834106b6 0x24e400783550582 0x16ec01881391326 0x182c4c08951088a) (w 0xc5c4c5899d134a 0x39c3c98d508033 0x5c48c43139326 0x353200bc0190062)) (q (w 0x1e5200cc6151412 0x1aa416c805500d6 0x28bc4ed80bf0eb2 0x1ae2df87810f0a) (w 0x392c0ae80470f4d 0x16fc35e8c53071e 0x277a023c44700f2 0x111c0238c2b1ea6))) (q (q (w 0x11e34485bf00f2 0xb665e88db3105d 0x219c15d81b91d7a 0x1d9c38d880d008e) (w 0x1ac6db835906b6 0x1a246b180191b1a 0x7ec16086e51346 0x264c49c800f02ae)) (q (w 0x13144b181bb0c62 0x25444c58031025e 0x2ec21aac3171232 0x2146f68f5f045a) (w 0x2f445e2812d061a 0x56428a8523105e 0x424234812f11fe 0x17ca042c1bb0272)))))) (q (q (q (w 0x14ac5e88d5507d6 0x203402381a1081a 0x1c743b3871b0e7a 0x1ac6db835906b6) (w 0x1a246b18d8d0032 0x3c09786e51346 0x18c409c89931272 0x2144b181fb0376)) (q (w 0xd5418b898b0582 0xb4c4a889190062 0x5e4c080171232 0x1032042c0950495) (w 0x19dc1ac812f0a92 0x1bbc4d2899d0c16 0x5c0de84c90dba 0x262c18b85bf0062))) (q (q (w 0x5e18b820f12a2 0x3544240845d19b1 0xcbc578412d81ce 0x1fbc3c48a2f0016) (w 0x111414085710ff2 0xc4c29a81aa837b 0x1b0a116c99301ce 0x1cec3b08797071e)) (w 0x353449281a10e7a 0x1fbc410884f0666 0x170422287550f52 0x497))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8322211925),(2,421967749017640905964050751747907429482500),(3,123709622493389),(4,2150187975286471219978800287916051),(5,11437368682001281228821),(7,14429167669),(8,1148538311436017716),(9,14631420108),(10,2040039),(11,136354878644277),(12,38387896242242555535286345),(13,4103507276490550193379988303330092996650025004),(14,139103322144852),(15,382498484449148924813524459263365134852116),(17,123709555384467),(18,93097618525725993520513029),(19,95044101629417819400659364005194358671533603442393113),(20,762596453855854156518502096902),(23,66498889919009148279898245),(24,136353871495221),(25,596749063505098519399546101801),(27,990895282853200005),(30,8855396528215966269585),(31,5030347100871427401012342979788832),(35,166625616127626838878929178409833922495746285761415702990916206609),(36,1261046930004410375),(37,1108007568621101203),(38,9408848402670088265824),(39,51852216190533063587883237672305483752684866859021193099556945053844896446608587129765905),(40,594278926303732231059180494983),(42,14610384314609596538926),(43,8855428065510401654918),(44,118210386124932),(45,32040334631918460255920197),(46,68627642574071256218776735125933989913),(47,136905304703016),(48,12953559092),(53,1906518000087153888260640454919097535933563884396825903145),(54,314474553079777631738687881296),(56,1716490049597393380820075564917979079788145571787341766672),(59,99135754514016877603397637),(63,566265752073325664485457096058300203868185),(65,1416267479901314601242658790228177182959804436),(66,8117504253867590819976),(67,684622468900487209),(68,95044101707482679588556204522687482638206581109801004),(69,131956429430928),(77,74961518311344329976971412),(79,8191210147224979947652),(80,1253416),(82,594277112988789785409853915271),(85,9076838540038198648975),(87,1148531716178313370),(88,42374213540040507500163466050382463110),(90,8523409192930680250521),(91,309063388279727133997981144820842550493978574587281452),(93,1416267479901497170169515175437945275844526088),(94,2535563663694314068746129669021700),(95,567611759686290794390156833034557498687508),(96,69520577152638178315796614),(97,1844845557902167146504),(99,6457081081462711713832),(100,314470925933356871581981548552),(101,136903425425448),(102,4686022485557973000214),(103,4685896383670572982345),(104,155037179535383),(105,12544200348019135275027),(106,74357129229057803783651460),(107,68626567866364734538842503734639788073),(108,46691709527481883548038676357786697753),(109,257519336601517054284701794309),(111,144293848102692641370713890090665956753412),(112,172884213875445635059305807513035022344217),(113,983009018693486852242999001106),(114,1121515617112555606),(123,16711360619),(124,1139537709519003701),(125,25389877416324768745963524),(126,122060555886739),(127,1130530514560278663),(128,990895282853142580),(129,28226666634348578496932426563349945930822896001030),(130,959370085729984564),(134,10000310324),(136,1135034113918247005),(137,15348082922628854259732),(138,578520902354251256326222122609544324784136),(141,1012719580152844824450391343129),(147,13577312602188096708653),(148,12483674284),(149,136903627317395),(150,56497220430434218289570900870530039893),(152,1967621538214065984222843453571097),(158,6003850754158260474279089695547413),(160,12953575596),(165,4103490942438518057204347318219401757769015305),(170,120411020501140),(174,257519336601526065335468851208),(176,136904230830120),(180,21104030014093996422269803700605632556),(182,999903580948439182),(184,8117526765265772241041),(186,9408956488511254962308),(187,1044959372659425413),(191,140204578291884),(192,1139542661952872654),(194,1004423675800354956),(195,70126220897272134661693519),(196,4612235508163488948244),(197,8117504247270386958481),(198,12685000756),(199,12953559214),(201,116008275722372),(205,7969682573058819367045),(213,21104009714349000537509043334938009620),(217,1135043461647171711),(220,8892253978218906919048),(222,1416251145350781399361655353549271047485071392),(223,14832804046),(224,614090803336742208755335307304),(228,986394433883897996),(229,76776087812551869449257115),(230,4612122914324513988633),(231,169877902245910),(232,136905372467296),(233,631421964071195987582508998696),(234,3210116313280722411545),(235,802278235844432060472678039577),(239,1315075283132653572),(240,1315079681447600132),(241,95118829854760),(242,11611185192),(243,11073388584),(244,11074052136),(245,11611185204),(247,11074052148),(248,74357424381469331945603206),(257,93702598165043754723098630),(258,113809252466820),(259,127004801294376),(261,3210012724991264759828),(262,8523395679932774531204),(263,136352327180329),(266,972895731307413637),(269,140199410892852),(273,58654761489548242540906641309271867445),(274,114859316620756203868667949),(275,1059714759403766823952855539732),(276,1139531663681945745),(277,111225344855152483705151561),(278,3791464269282699317908538200116643467163672629),(279,74357129233564148096352388),(280,136352327991337),(281,1040453574210543748),(282,54504919637412299927881258994663759942),(283,4649056922773817245740),(285,123709353918617),(286,74960522038530166714597392),(287,122112871358262059798306820),(288,465523892125557326400481637227177852452868),(289,17114325164),(290,1860038328989687878),(291,631421963849862080298644349073),(292,594278926303732231058777817224),(293,20891714905986418046989626382404675947679596729302842180116504),(297,61146779990770191806619566153929130000),(300,6247192627680624563893411040509956),(302,2555893127109676154584832801972246),(303,10367579129515149041681),(304,869292044929081486),(305,584376010969011970168548925481),(306,8560307171478016008233),(307,123324527485173324740878398),(308,8560307158835512164500),(309,309517049491786097645614063637),(312,115465624213968196416708655),(313,1052357243690982083009507115055),(314,33854018585804027250221100),(316,1387177408666705940),(317,1860056473280094255),(318,999917878961578119),(321,72846562344937013605204020),(322,42374254082576189116867757327059615797),(323,1121514519011107012),(324,34155733486817281222803473),(325,1121518367771648213),(326,4685981958111276752969),(327,1148544913069760644),(328,127007888285736),(329,8117436691073865973896),(333,626470203360535035838108696721),(337,65289779474322297157992593),(338,999905232027787406),(339,97318524297256),(341,8892267488468502978700),(342,97318390079528),(343,7708127775836839348035373819830280),(344,9408771817283475685518),(345,8892267487368991350926),(346,106114751537192),(347,12953575613),(348,6287809446716622969688733140688914),(350,12986944728737727643665),(354,9408830365177337749556),(357,9076816018191838306356),(358,12013690932),(359,1121518367436087445),(360,314473646016451016044577366048),(361,136355616661630),(362,75258842387325045889638425),(363,626470203360548547736502435985),(364,74961333843912390115270806),(366,76473634969692232654430358),(368,37782326446705681499455508),(370,29319919505397767626555414),(371,31435650370187261385031688),(372,131956496638158),(373,16711024712),(374,11074183220),(375,846774597487591476),(383,1950092726867640342),(384,12952436776),(385,12953264180),(386,314470925933356883129806749737),(387,314474553079813667132507963450),(388,38387564173814434242093097),(389,16711360564),(390,118761685901447),(392,105563317248041),(394,7748194943147316844747545991725100),(395,136353870684200),(396,136349642825769),(397,1117024664621465641),(398,911217564834492595091093708822),(400,170428396429350),(401,9408771827179080302737),(402,1878070867628875802),(403,1040453574143393927),(404,123709689569425),(405,1130522268021588116),(406,314473646385435442613838282814),(408,10330505473188882989061),(409,7464738912279246670979978561396753),(413,8080633277118218895492),(414,41376602901658492478743490348995895337),(416,38387564200849227487977489),(417,102815344263220),(418,131956026753228),(419,626470203434434604874893303953),(420,123709488275508),(421,139101174472756),(424,97868145918004),(425,16980090932),(427,14295408692),(431,1751936540608749572),(436,1148544910317723688),(441,972894631594926233),(445,118761551667348),(447,119998505593084561550655492),(448,68623971425745345577507974570825662468),(449,3652860698394811244615),(450,1121518917191901280),(451,8052371654595078839085860039049237),(453,3122222758188621402443607571442206877851762706),(462,1148553159071359151),(464,1148536116372578457),(468,1121513967912140825),(473,468430991934038023),(474,16710697000),(475,12027736550504854511622),(480,7637731257221951586344),(486,446468079780808867878734050117595882135570),(491,15053020595190753755202),(494,1121514519010205767),(495,844313494799597097622094692430),(497,131956093886608),(498,14020088513050473570349),(500,1013431426019287174),(502,812186592599899355134134648836),(503,12101532537847171063878),(504,114860939934234693262360653),(506,1148544363515281623),(508,128452353245149422426816524),(509,1416266118439722489948636978346817957231009812),(511,4868332958840008307124918316834952),(512,51177813416251232398275582572271878185),(513,623989487800145829798079627412),(518,69521425955105634350530710),(520,1062190941012775680964485652501),(521,31435871780650793260458025),(524,15237582624165011775561),(525,13577312602189103489072),(526,1842030525603495980),(529,594279229125663105553553080465),(530,9076843046387410673871),(531,7637744768020833730696),(532,132506655056079),(535,15938549880221713530900),(552,1135030264285339733),(556,1071984270166769830),(568,1139529467276443700),(569,99136086640987943144570948),(570,74357498235999071439011973),(579,14429610036),(580,9335174016365934321798),(581,8302025731200527794228),(592,124825760307802113252712527),(594,314474553079777618542937489446),(596,8264825944947502260245),(599,279805582297442758076450619465),(600,8855121764102300934165),(601,113260906021007),(602,2576145825548512402410475608129558),(603,999917878962077846),(605,15033171992),(606,3121521),(614,72543408417698037814575217),(617,309517048606306346713332465668),(619,1062973771168653364),(626,99136086636484343516962823),(627,2576128492271751832375075084115988),(628,8855504620655411175476),(629,1062973770631782452),(630,72544109484058575287402548),(631,7121163869765858558085),(632,1017926228882333748),(633,42207532655818064223487422742362464392),(634,9150274191577006022788),(635,1783483730447679532),(636,229255355711541),(646,307041169708493863709275947074),(647,1085495068713132084),(648,1032474032692810695355735900166),(649,131951395651636),(651,139104328851662),(652,779210706197209128),(653,1139528917520515124),(655,132506654711860),(670,2150173131189928839054456693186604),(671,311992929939422362203222278210),(675,8744716073670656098356),(680,1080987620459290767),(681,76170812696489731849265177),(684,990910679573217332),(699,41875083675052245073508167732960567432),(700,309517048606306346713332621330),(704,27112816739),(706,3813808560819881709149160973381030672651722774),(708,1261030437329993735),(709,31243031957005462884253126987209399862195376168985),(717,846789374361613980964590247961),(720,31435871731111196553953302),(722,131407277514886),(723,309519165997400627436425879556),(724,16644972769),(725,3657725147760045242221036917539506038908461064),(726,6937351681630947822201299698114585),(727,972861642219069573),(730,732933045890356351110408904742),(739,15638257704),(740,11363433067675876794373),(741,132506789404712),(742,131956228137166),(745,16712015912),(746,136905372803112),(752,15385134050510213914643),(753,4575283464424686731308),(754,15386372553602887204914),(755,6267579036338679225455442561146905),(759,539068416266718458408634578121970246172713),(761,1639371844329504812),(762,7261944470583309496451026114625556),(771,1135039063399170220),(780,945896811412547764048678862926),(781,4169450589554852831249),(782,124830151204862002740256790),(784,51510160965148391766219091156899348486),(789,8458388794210214603648135489921109),(790,1144046262788145326),(794,3449113),(798,7708226811039982178460666365280301),(799,517249969381977047726216280651070498684988),(800,1062977070576279592),(802,29016654789597514235428868),(803,15384998935372755279892),(804,9408758316379728429201),(807,136903560536150),(812,594279228977908992485100683399),(814,16711860310),(827,38387453524891682654822441),(834,1753174),(839,3210102804130436554759),(841,13577312601638340780073),(842,139101174456372),(843,13208377720165357707305),(844,38387896273771601955635238),(845,8117526762516657520753),(846,309519165997544756919897989124),(848,1135030265628328029),(853,8032775075259019681438149892390972),(854,3210003713942310035476),(855,4686035996358532907030),(857,420610109524011623117770735861828560633906),(861,74357830281905344559308935),(865,6653437518339196800118881595760708),(867,1148548762098712766),(868,9150657044827888492583),(869,1148555359436914863),(870,3925312291963820732886496538083335138504343577),(890,1860038328989302806),(891,1751936540138848260),(892,1769950938648330244),(893,940937797626638517488289628182),(895,15237582622516415488022),(896,1823994134176776196),(897,9076770979992178516051),(898,1139507474359001140),(899,15385147558008749203476),(900,74357719601440902302318798),(901,29319845686869884097691656),(903,3547445),(904,257515709381291294091886379016),(907,3481873),(908,8892312542607792283784),(910,1769972931565568044),(911,188022797295635),(912,12618036865012607426579),(913,122609976475774),(914,9076798001593164652694),(917,1396172512890789910),(919,3514649),(920,3547417),(921,7859236316688711581841),(924,3350811),(927,8117414157132810461236),(929,3318049),(932,3252517),(934,106390084321065885277790281),(935,3252519),(936,841870561897551867150017929268),(939,2892073),(940,3481897),(942,3547433),(943,762608544811195802385639653396),(944,14499618272979467206722),(945,14610298737421724516418),(946,14794766178158820032578),(947,1819512527466643500),(948,70124818728548651848761384),(949,14942340130748496445506),(952,144821476771793399420940886843135454618769282784072688287512461328),(954,279805582297442755326731616278),(955,3800421132487279058966),(958,846766899831668787),(961,3137847),(964,3547447),(966,117661570228367),(967,132506990731428),(970,65969835572562788519445135619644628998),(973,3252549),(974,15385652018895737552981),(977,1035897740867534915),(983,2941257),(985,12618689956779578343446),(986,26643054691),(987,139104932757588),(988,27381252195),(989,1878068121400131634),(990,1896082519909613618),(991,1540298698364862486),(992,7261652348774667575209982240800791),(993,279805582112943788293202976836),(995,13614165527149926465544),(996,4612100396326377136148),(998,1787965337157812228),(1000,7464238729189780214117109602951214),(1002,140204444483680),(1004,93098061391700600899706884),(1006,9798992004),(1007,51513832133292224438463236082606850073),(1008,34897343887490741308534833741171049772243174989844),(1009,572010484829167689),(1010,7674624745369370665000),(1012,9298240004618700071108),(1013,1032507282617525139290985037877),(1019,131951194325124),(1021,4132561606655657492524),(1022,15237474527328594370601),(1023,684627416702812184),(1024,21104030014092485154287791127778426921),(1026,3449191),(1027,3481959),(1028,2576145825246059586588930862293017),(1031,1008886589873487968),(1035,695760387853865023132513017876),(1036,80273342496840),(1042,3481969),(1043,77077581330138584218648710),(1046,1860053722890649650),(1047,136354073264332),(1049,111225787599515054718165033),(1050,8117414167029421744180),(1052,337600986614774311036076198192107031249028),(1053,3579060206902842753046),(1056,115461677079162465094197310),(1061,111225787599514504962351145),(1062,32039670540121858879045636),(1068,34714588987925342034605839717266166789459553697796),(1069,31132533264378840922398740),(1071,1531277205459083332),(1072,614085361879020636341609308292),(1073,9408839364680145313933),(1074,12581147859022191575048),(1076,16711688232),(1077,38388006967746292735328297),(1078,138554573168781),(1080,136902150701152),(1081,846774597487468596),(1083,67),(1084,99136086640987943144554504),(1087,1116977929470992516),(1091,314474553079782138637051363405),(1096,1121518367436087446),(1097,1148549861341847756),(1098,9335115471768526487716),(1099,4686035998007800348697),(1100,1387177408263987241),(1101,277332120254960645426268094510),(1102,1013422626436186257),(1103,1002834193910409017964586123268),(1104,27808430103891370167140360),(1105,33853944744784538091667500),(1106,940906974150813457501029113978),(1107,37480722203628425615786028),(1108,1878069771338743868),(1109,66801010715975157009154181),(1111,596753900130835802982527934599),(1112,1711436584052023349),(1113,31133234447846165530746900),(1115,139654687866920),(1116,7707625171273826089460332090474540),(1117,257520848017045989605989679112),(1118,10330568534579856220180),(1119,16710533160),(1120,1540282755445891091),(1121,8228094621575269179532),(1122,10330559509787341668357),(1124,15385147574503101579341),(1126,27808503967451399732797460),(1127,279803768023152502811975254024),(1128,999903582626201745),(1129,16710942744),(1130,1080944184649654312),(1133,972895731307454597),(1134,8117526771865392193681),(1135,8117549295362765340820),(1140,118207634522244),(1141,49187358565163374123765973602665807880),(1142,2150190453584585897409895756611588),(1144,1035911484763086872),(1145,14647043593583743614985),(1151,1117013668297089048),(1152,38387564200849228427501593),(1168,1787965337627713540),(1170,1720444883154198590),(1174,1130522268155822230),(1176,16980336855),(1179,1116998822943662096),(1181,136349240836228),(1183,732948758678933967724783665156),(1185,11438305440071300743187),(1199,990909028627644563),(1229,1540284404982276118),(1237,1139548160517644476),(1238,986405429000274068),(1239,15975348768584749072392),(1240,2892057),(1243,1720444885033271358),(1248,108313439240333),(1251,9408812373322977894598),(1252,3383639),(1253,2810185),(1255,3800452665382795550742),(1256,3383607),(1258,154485544861718),(1261,3416445),(1263,37783433354953239219109968),(1265,1540282755446284295),(1267,51510160965148391581751650419803832326),(1270,14093884498193834369086),(1271,13577312602188096593959),(1272,1589840493758890006),(1273,1544804497485185046),(1274,1540282755446104086),(1276,1130524467246309524),(1278,1531274456680013844),(1279,1148536666665402521),(1280,3383679),(1283,309521886228302930912586989648),(1284,3137889),(1285,16980582496),(1286,138555176222816),(1289,119302649348120),(1290,31133234447846165530722324),(1291,16644317280),(1292,16711360552),(1293,17114800252),(1294,16711139452),(1295,89464679944432381115809817),(1299,334873742567327671813788356026367459196953),(1300,1032316),(1301,31435871731112847163596822),(1303,3416405),(1305,15637938216),(1307,3514721),(1309,327704),(1310,3449173),(1312,1139529467276443796),(1313,855768601864618126),(1314,1387155418031357977),(1316,990898033511268492),(1317,3023207),(1320,262470492037476332793191841836),(1322,1396172514904227881),(1323,3416373),(1326,29319845709414273399390228),(1327,3514709),(1330,123709488152729),(1331,3383655),(1332,170428463259667),(1333,7305586271207541497895),(1335,115465033918152339079282710),(1338,124825649627337670324174870),(1345,12987070831176427577376),(1346,127558517137613),(1349,549710061984541633888419692678),(1351,628941247698974383220416757902),(1352,1860034479557951510),(1354,210560637878310),(1360,8302034716959037333646),(1361,314474553079809160784370073648),(1363,3137879),(1364,38387564205347329960124424),(1365,136899398631448),(1366,3449161),(1367,2892105),(1370,4686022485557972975654),(1373,12987079838376621940768),(1375,127558516318277),(1377,9298240004618700030148),(1382,1589839396126556220),(1383,37783433305410893599178784),(1384,1121514519011033236),(1386,169328817643556),(1387,11990861078954968186946),(1388,2576175537922622588514282166984740),(1390,8117414164280642797713),(1391,314474552489432276285918773270),(1393,136899399237656),(1394,139104932266008),(1396,17114554581),(1399,990895282383364229),(1400,170428463489062),(1403,1318928),(1405,3514711),(1407,841831266642862133021270769670),(1408,1117019159009239113),(1409,12581147876616525348872),(1415,117661570228358),(1416,37783433354950489835978772),(1417,1540282755446382662),(1418,12987016787981905764384),(1419,12544200349122673680409),(1425,3468379744108309430294),(1426,3468379737511440990233),(1427,38386973855493776128262164),(1428,3514697),(1430,61147003104704681136571173945312116802),(1431,2576175538225075449395465035399212),(1435,3121493),(1438,8338919220998489505940),(1439,1711498158918287452),(1440,314470925933311835585707646984),(1441,136903559659572),(1443,4612122919274396909628),(1445,1148539963320828054),(1446,10330613552982870114321),(1447,16710697012),(1449,1711436586065436741),(1452,38387564205356127059689510),(1453,7637821338010592051336),(1454,33853833920188962826395664),(1456,99136086609449551411879944),(1457,99136086609449551411879961),(1459,136905372467326),(1464,38387564205347329960124464),(1465,16980582472),(1467,11363577184513824161817),(1468,131956831944809),(1470,490926998093725742),(1472,3481929),(1473,9076870067985173766183),(1475,1261030437799796743),(1476,138555177181308),(1479,114860497212371975625351241),(1481,3210102802481169088534),(1482,9076838540034976899143),(1484,137454054760658),(1485,1022612829947960112727198457881),(1487,1080981565830127687),(1488,9076843046387410083975),(1491,309521886228293921513503588400),(1494,2576175538829722858170914072797232),(1495,1085494518219325606),(1496,8191286718313780134033),(1501,8781650092566125265041),(1505,257519941138213837897147269128),(1508,1720444885033402430),(1512,136354408882380),(1514,1396163716596441095),(1515,1121517267924459668),(1516,8191322747111268819079),(1518,119861063303365),(1520,10330505466592283009046),(1522,3910984495093021786156),(1523,4649056922774018572332),(1524,208915598762076),(1527,9408965508355497582782),(1528,1117014218254229710),(1529,136353871487108),(1534,13208337187768711176199),(1535,10330559509787811454981),(1537,2576128491667288936085707345477676),(1538,168797668150216573936684183442075429158916),(1540,210015244501051),(1542,99135754491495030974652441),(1543,99135754568063921825587208),(1547,15680200863405396246536),(1550,14093884496543492988990),(1551,210015244632123),(1554,8892262985418631422092),(1555,1085494518219399313),(1556,33854018585804027250196524),(1557,257520848090887012944982867976),(1561,108202698242201285109817351),(1563,1531292598890307652),(1564,139104865722574),(1567,257515709381282286892631638024),(1568,10920936402532599889945),(1570,8301732974134400450693),(1572,7674638256168252850309),(1573,66800715491499987898056844),(1574,9298226489421435977940),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1579,122609976574144),(1580,1080987069898653895),(1581,1396185707030372393),(1582,29319919473846178935898120),(1586,13023869716791220813832),(1589,38387896273767753061204000),(1590,1720444885033402462),(1594,1589840495839526974),(1598,421967749342159459622477478531062644752388),(1600,4169428084752600719427),(1603,12987016787982040137801),(1604,12986944728737324933137),(1605,314474553079800153585719410768),(1608,1540298698834763798),(1610,567611759686275942131999975524979404349446),(1612,479138343962291102634094280808997119688736),(1615,279807698175895011507852148768),(1618,465523892125557326400555437718122614956036),(1619,279808000370424893023302664236),(1623,136899398991896),(1624,9076770979996407218326),(1627,314468809833471633322033012780),(1628,3837386685926659637273),(1631,99136086640974748669124625),(1632,15200585535083281694728),(1634,1531276106215890964),(1635,1540278906820018201),(1637,169328817643540),(1639,93695662009124756369096708),(1640,1135030266232471759),(1642,68010194893606654997430422),(1646,8301967182757513920662),(1647,1139548159443837116),(1648,9076770979996205965462),(1649,34714098371530974360876913147404806476809793323014),(1651,1855516035382657044),(1653,15348159470078624301064),(1660,9076798002144061571207),(1663,1121518367436087431),(1665,9076838537839242788999),(1670,10330613570575056158737),(1676,120960776315027),(1677,6896281736338326593711902633959430),(1681,1013431976446238865),(1691,262470492369558262365773406226),(1692,1108005919353659542),(1694,10330505465492771381255),(1695,13577871053491303743536),(1697,309519165997544756919495245870),(1698,89464347776934416285474824),(1702,12987079838376689000521),(1704,136349710721158),(1705,14942245541958624911366),(1706,38388006945224996063715360),(1711,1860038328989499417),(1713,37783433282871452972195881),(1716,15385147558008279416877),(1717,1540300897656692758),(1720,279805884528888644087987830792),(1721,10330613552982870097937),(1722,262472305758287684308327276569),(1723,124833028351989302738337814),(1725,14056914437307206254614),(1727,1044959372592316565),(1734,572024229797994543),(1736,1130524467044843668),(1737,131956831232041),(1738,136354543165644),(1739,1067474069577007252),(1741,262472305979671137239970709570),(1743,111225344864159680141066285),(1745,119687567288493311217205314),(1746,8744770122914773704864),(1747,262470492295739760873408970758),(1748,1396163717401845785),(1749,2535563670948496279326199803977774),(1753,999919526551429270),(1755,1396172513494868009),(1756,8707908154466382413956),(1757,84627943648308485461057558),(1759,886403455692537632954362961961),(1760,99136086636478846428848196),(1762,1860038328989302809),(1763,12618144956902162350105),(1764,89464680084040121072164881),(1770,2576128492272046993798198600974340),(1772,1711436585126027349),(1773,14093884498192760496175),(1774,89464347903039054343864345),(1775,15680241409547749892113),(1777,314474552969101674194794111049),(1778,12987079838376689066064),(1779,106390158108042179981795401),(1780,10921215642752396894216),(1781,4612100396326377136153),(1786,123622995615123215392964633),(1787,990898031632220300),(1789,99139259480959275338375193),(1791,10330559500991047294984),(1793,262472305868936625203332784144),(1794,99135754491495030840434713),(1795,262463237744544753136515039236),(1797,519972560685200637016364630313066043916332),(1798,7674566190327542120583),(1800,140204444221536),(1801,12618144964598743687187),(1802,14093884498193834369118),(1803,21104030014093391959346481739516624959),(1804,13577312605488242360365),(1805,262474118076930293647676858374),(1806,12101532538946816909380),(1809,120960776315013),(1813,4575269945379467411500),(1815,1787976885251268612),(1817,14647097636781151133702),(1821,13577884560991651110985),(1822,3023159),(1823,9076843046387409870887),(1824,12987016787981905371153),(1825,7305658334849832984711),(1829,99135754568056224505733137),(1833,14610330271413866733609),(1835,119688268305299409180672066),(1837,1711436585126035507),(1839,132506990731460),(1840,77078245480481981489340606),(1841,10810300992229699100713),(1844,1639371844329504829),(1848,1459217412196442116),(1852,12618969110135473250311),(1856,1076480171736342663),(1857,99136086609449551411879953),(1859,99135754514013029111234565),(1860,15089819494548301324294),(1861,14093884496544566591535),(1862,945897415875457571913424764975),(1863,2150145887743171664255145149112326),(1867,1950115267661439017),(1868,623994323909180582197724250245),(1869,8191286718314249896081),(1870,812122821762973230237036380165),(1871,25692699261630871540932613),(1873,1720444885033271343),(1877,136349710737540),(1879,136354543149262),(1882,140204377366732),(1883,139654687866904),(1884,1062184593451192374615928389652),(1885,770030744179842629739735072788),(1888,1121522764005490790),(1891,1927609368179474524),(1892,7231902889799566033029),(1895,111225344864161882050240585),(1897,257515709381291294091886362632),(1898,103669226315049890379669511),(1900,1261048029516038151),(1907,76171182140351090248646804),(1908,16912449632),(1910,2535563671855448907461402672087084),(1912,4649056922774018555943),(1913,767560909431247135197869998102),(1914,51510140682745134901314672666249207830),(1919,1873567272162541630),(1920,32039744336098754963087385),(1922,4575269945379467411493),(1925,93696400077055434808459286),(1927,257515709381291294091886379025),(1929,2150190459932442673652468245798932),(1930,16980385984),(1931,2213847997219260776468),(1932,10330613578272711319569),(1933,136349105725449),(1935,3837386685926659661849),(1936,463918595274252313),(1937,9076838540037728886919),(1938,1112510068535361684),(1941,1261089810957910024),(1943,15089733919008555704326),(1946,124825649627337670324174911),(1948,2072817),(1949,1072144329443128163047143702532),(1951,1657456611449176161),(1952,77078207960923108731953225),(1954,66498890031614532596695173),(1956,9076798001589942640711),(1959,8302021240249244057760),(1960,111225344864155832655675433),(1970,999917878962077875),(1972,4685981958111478079561),(1973,122609976647877),(1977,67798335410198960808242130852264820780),(1982,42207532655818064186526375102639046791),(1985,628947897750361596845895565510),(1991,990910129816895621),(1995,10625653371771702935561),(1996,111229993457173206344794153),(1997,12138453053641413148710),(1998,2292184663154700393794776561139737),(2003,4685950410921437724716),(2004,1144046262788145343),(2005,14228693133),(2007,130870057224840103577550873),(2010,139104865665236),(2013,999903583431557262),(2015,1080977173958058118),(2016,4686035994709265653833),(2022,56494339993990114379708428226505752596),(2030,38387896287282400837746729),(2031,279796514062316369574277357590),(2032,16711950460),(2037,138555176222744),(2038,2292174754797539066595951394349060),(2039,812120101421570639296444309529),(2043,33615953909756117758072579331456417519918586576900),(2050,138552828133500),(2051,16711688244),(2052,12544348973407935283220),(2053,131955690741894),(2057,8191250689517230866567),(2063,119860593467525),(2066,1080995317242536077),(2067,95043827675928402801898306081223493289915441576509481),(2070,2576175538829796663165456852115536),(2075,436896998315434009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596219 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12fc2ff83b9105d 0x7641c6845d0b22 0xb7c24284810a56 0x19fc4c9800f0356) (w 0xb0401884c512c6 0xa0600b85830d3e 0x209451b83330ee1 0x1e143c387591702)) (q (w 0x28bc14083138016 0x4e449c824b14ae 0x170422280170b2a 0xc42628963037a) (w 0xa0624d800f1326 0x208c3ae8aad009d 0x1af47a8882b103e 0xa842e084450ace))) (q (q (w 0x2ab44128332809f 0x1fe43f887f30eba 0xa6c027c867009e 0x28bc3af822d01da) (w 0x264c49c800f14ae 0x5c33f85950272 0x13144b185c1088a 0x1a7c18482c10062)) (q (w 0xa041ac8919069e 0x8b64ce89a51262 0x2084199834710cd 0x170411687550f52) (w 0xa041ac89190062 0x8b64ce89a51262 0x2942140cc750e99 0x28bc4ed88b1171e)))) (q (q (q (w 0x14d4297824b0537 0xc2424d81bd0502 0xa0616086891ac6 0x118462982230e99) (w 0x28bc4ed87bb171e 0x314a197c6890582 0x35343a686c3071e 0x1ee419787a90fde)) (q (w 0x1c743b3841d0f42 0x1a246b1828106b6 0xb04184822d1346 0x264c49c800f0936) (w 0x111400b85950272 0x13144b1899d0b82 0x4bc4c089a50062 0x38f417b422d8062))) (q (q (w 0x118c29f8e070836 0xb7c2408cc503ba 0x381c60b42818582 0x2c07a80ed0f0a) (w 0x1d347038c6481eb 0x120414081dd08c6 0x295c2e080f505be 0x22c41608d69145e)) (q (w 0x2e547a840f593b6 0x1d74594882b1d06 0x16aa140c2a10eb6 0x11143d488211f32) (w 0x22c411b43478b82 0x76c1a389db01ea 0xa0410f822103ea 0x219c25980790542))))) (q (q (q (q (w 0x20bc1f58583048e 0xd944d18db30332 0x4bc36985570742 0x264c49c800f0936) (w 0x17044c080170cfe 0x258c48c81bb133a 0x8b435b8031098a 0x350a07ac951062e)) (q (w 0x33842e6422d866e 0x19fc09c812f11fe 0xc407a801708d2 0x6ac3818480848f) (w 0x3c24d8a2f0626 0x19fc09c89931272 0x4bc2e08445002e 0xc436989a50d3e))) (q (q (w 0x126c0de824b1232 0x4e44c98939001e 0x1b4c4d280170b2a 0x13a0dec9190062) (w 0x1d7c09680ed05ae 0x24e40078a57145e 0x19fc2ca81391326 0x4bc16085c1002e)) (q (w 0x1b4c4d283090d3e 0x6f41ac89190062 0xee428b404f933a 0x14ac11984b7005e) (w 0xd3c02787ef0ace 0x26742228017001e 0xc409789190376 0x10743dc832e805f)))) (q (q (q (w 0x2c2027c3090ece 0xd94334800d0336 0x27fc14785570742 0x4b4458804f134a) (w 0x3c51789db1ad2 0x6ec2ca89931272 0x5c018812f0582 0xe8c7418866809f)) (q (w 0x8cc25b81070336 0x1ea43f7874d0a56 0x5c01789a3009e 0xc40978919133a) (w 0x26044a8824712c6 0x2f22017c31701ea 0x1d6442b821904ea 0x2ad43c287890a6a))) (q (q (w 0x76416f826b0016 0x22c435285e90b26 0x295c4ed862b0d52 0x2e34482c11ac6) (w 0x213c5788e3f1791 0x170c2c1800b0f02 0xb62005c6310b2a 0x314c4ef404f825e)) (q (w 0x1d9c02783eb0ff6 0x2c1ac835d06b6 0x126c03c84470852 0x5c33f89931272) (w 0xbc318898112a2 0x358c4b18031034a 0x268c34483170582 0x35440e4400b801e)))))) (q (q (q (q (q (w 0xadc0a083270126 0x2f44417804f08de 0x13c0ab81b8809f 0x219a058cc270576) (w 0x1b94058800b8016 0x269400b8031098a 0x2fc2058c02f0db6 0x34e423488ff19c2)) (q (w 0x63c46140f58cfe 0x1f415580c51aa2 0x8340dc8453012a 0x309c15d85af009e) (w 0x3d4005812f034a 0x1b6c4d280b10dca 0x4bc01780170272 0x2e18b820f0062))) (q (q (w 0x299405a83b91d5d 0xc400580171232 0x314c359823e8017 0x94a00bc52f0582) (w 0x28044128273183e 0x1f143e5878914ce 0x5c1c784850f9e 0xb0409881ab033e)) (q (w 0x182c4898905002f 0x111406d80151222 0x182c00b402f81e6 0x5e079844501b6) (w 0x244448989050d3e 0x242c5bc8917002a 0x54434890910ea 0x22dc26381610986)))) (q (q (q (w 0x222018c00b001e 0x17b42978cb71b1a 0x221c645806d0032 0x25942dd84450d12) (w 0x248c4ae8961128a 0x21a4488404f92b6 0x265c00b4089802a 0x40a00bc0890b76)) (q (w 0x2c607987d91db2 0x1d2c0ef82e1066e 0x7c2ec85ed18a6 0x1a2403688871916) (w 0x2242dd80db002e 0x129200bc44501e6 0x32dc3ca83af0402 0x14bc62a85ed07be))) (q (q (w 0x1b44438c8b0032 0x23c4446860b0d12 0x1e8c00b88851106 0x54261804f088a) (w 0xce40134017876a 0x1a240c48d8d066e 0x3c00b805e804f 0x15200bc0310016)) (q (w 0x1a240588d8d0e92 0x5c0b04031866e 0x2c45b800b098e 0xa740fb87c6802f) (w 0x75c702404f8d26 0x2124421870f155a 0x13c6a188b10586 0x642978c550f36))))) (q (q (q (q (w 0x1a2403688871916 0x1ec22287b712ca 0x248c4ae8961128a 0x546c9887d12b6) (w 0x179c3af86768163 0x1b8c48840b58582 0x14bc45340f5802a 0x159c70c863b071e)) (q (w 0x1fbc4108e051a9a 0x167a096c4450f52 0x1cc45338dbb05ea 0x229c415881f065a) (w 0x2ddc00c8b2d03b6 0x196c329865708c2 0x28bc2428481071e 0x3d4305812d14ae))) (q (q (w 0x11143d18d930d3e 0x130c05880f3002a 0x261c070898c81eb 0x265c05a4131802a) (w 0x3cc098804f0c16 0x8b205ac07b088a 0x322c3e480190a5e 0x13c05a868900da)) (q (w 0x3cc03d80f50262 0x1e8c26180b11b26 0x2b9407ac015088a 0x13c7cb8c9e8337) (w 0x1f2419b8a51053a 0x1e8c3b0873d088a 0x64443860b110a 0x322c2f6852f0d12)))) (q (q (q (w 0x6e6441844500da 0xebc27281fd1f35 0x221c62a81b91c66 0x66c44681b980da) (w 0x3d444288830c16 0x546c984450f46 0x2dcc07ac4c30162 0x28bc34e8d1a8337)) (q (w 0x13c410806700de 0x14d42978a510d26 0x19e03688871916 0x3cc4a6891f004d) (w 0x1a5c52840279296 0x120432b846100df 0x213c4288a2f100a 0x110c01385631c2a))) (q (q (w 0xcdc19c80670876 0x3cc0cd8953039a 0x21ec48f894d1296 0x2c400a8d9301ea) (w 0x9c410f40f58986 0x1b8c48b419b83ee 0x118c1d78dd4837b 0x1fe42408c0d0ad2)) (q (w 0x1cb43988a2f1702 0x22840a3838f0e52 0x30ca0e4c0db00f6 0x299c2408aff0cae) (w 0x1ca43938437145e 0x22840a381c9078a 0x228c58841c980f6 0xe3c1d7852f109a))))))) (q (q (q (q (q (q (w 0x36c7028c0d0ace 0x2c420fbc6890032 0x31b4230827f0ff6 0x10fc2b18315136e) (w 0x1ea43f7884f03ee 0x6419b8339017e 0x6f44cf8689039a 0x26444a784b10392)) (q (w 0x3d44448989126a 0x546c984c30162 0x3d65818484817f 0x3cc4bd892b07f5) (w 0x130c4ac89790c16 0x546c988810d3e 0x2fc263897f1292 0x120402d8c0c83ef))) (q (q (w 0x1ca43968a2f1702 0xf3202dc07b01ea 0x11841d78bfd0f5e 0x12040698aff0cae) (w 0x1e240fd87de81a7 0x3844c141fd8e1e 0x25244ac897f03ee 0x2fc440892b12f6)) (q (w 0x73205fc4c70986 0x544c7804f017a 0x1b8c4d389991282 0x36c02d891d1b76) (w 0x259c079807b088a 0x26144cc89a112aa 0x364c05f888f131e 0x130c00a800f002e)))) (q (q (q (w 0x2dda00bc00b098e 0x49c32d874b03be 0x191c4128481113e 0x1a41e5870f145e) (w 0xe4c3fc87ef0fe6 0x297458a870b06fa 0x1b440054069888a 0x27a0efc017017f)) (q (w 0x7a40f280590486 0x329c2f48a0683cb 0xe3c32984610b26 0x7a62428481071a) (w 0x96408c8ef314d1 0x1e24398870f1db2 0xb040f281e90f9e 0x36c51983370672))) (q (q (w 0x246c3918b79039a 0x21a448289131222 0x1adc00a8069033a 0x2c26180170196) (w 0x17c22281df001e 0x3cc06541df8016 0x77e00584c303be 0x7de005886910e9)) (q (w 0x77e00583b503be 0x126c0ef886901c9 0x2f46dd41df8016 0x244c48d805b039a) (w 0x244406d804f120a 0x111403d890b01e6 0x1b6443a8201922e 0x546c984c30da2))))) (q (q (q (q (w 0x83436c8908841b 0x39435b8870841b 0x126c00b81df041a 0x2a00bc00b001e) (w 0x5448840e590d2 0x122409a82dc83bf 0x2c33c80cb041b 0xbc48e40cb802e)) (q (w 0x3940ef85bb0196 0x245c34f800f0016 0x3942ae86f301ca 0x32e33c820c805f) (w 0x2fc017c02f03ed 0x12c10a822e817f 0x19e439182cf19fe 0xbe2072c8690d6e))) (q (q (w 0x1e2478541df9de2 0xce408b81e90f9e 0xb040f281d3066e 0x1c8c48d885d039a) (w 0x3d04034819d033e 0x16ec072890b01e6 0x174c43488771222 0x5c01786b7001e)) (q (w 0x111405f800b002a 0x1a60878214805f 0xbe005802f00bd 0x33fc16782150ffd) (w 0x2fe33c85570096 0x159a017c02f1475 0x2e043fc8b6307ba 0x396222872d0e62)))) (q (q (q (w 0x812087c67905b9 0x3dac02581d3861a 0x85424a8bd70302 0x43c08b814301ce) (w 0x11a403d867901ca 0x24844ea8588821f 0xe3c3b1875f15fe 0x14d42978a57145e)) (q (w 0x6ac03f80db01ea 0x263c4ad83090582 0x21dc222807b130e 0x28bc57f89668303) (w 0x1ea42ed860b0c1a 0x12dc1d18b631f3a 0x7ec0618117023a 0x36da0d5c07b0582))) (q (q (w 0x209471d82c10ebe 0x1fe43f987890e1e 0x13c0d5852b0ace 0x54222807b0302) (w 0x2c44b341818d3e 0x2c407981808163 0x1b4400a8d93021e 0x2abc2b3410f837a)) (q (w 0x22441d1852b16c6 0x60622286791962 0x30ac2958cff11d1 0x39c10a8495071a) (w 0x3940c081170286 0x364c234844500f6 0x4c44c740e5802a 0xe9c7ce4131802a)))))) (q (q (q (q (q (w 0x9e414d88ed194e 0x118c23089db17d2 0x120432d82df03b6 0x6060798a57145e) (w 0x13c0c080b5134d 0x3d41be838f0262 0x2c403f80f301b6 0x43c03d80151b26)) (q (w 0x1b64100407f888a 0x43c00a8d9300fe 0x172405e407f81ca 0x179c6658d8d0176) (w 0x67c344807b0582 0x544c480830163 0x812041c991126a 0x3dac2e68cff0096))) (q (q (w 0x39c10a849517ae 0x20e23486790106 0x268405ac6d9122d 0x722041c99f0106) (w 0x3cc05a89a10162 0x26444cf808312c2 0x43c03f8989126a 0x2b9403fc0151b26)) (q (w 0x314c08b84b48107 0xd6c19e876703e2 0x19e40fd83090cee 0x221c305888510ee) (w 0x17b422280151106 0x220c6c9888f1916 0x22344448445002a 0x1fc05f807f0106)))) (q (q (q (w 0x21dc30581b88163 0x2b8c2228883110a 0x21f4041888d002a 0x364c03f88890162) (w 0x2c00a800f005e 0xed4005402f802e 0x5c065407f805e 0x215c3f040838016)) (q (w 0x3cc0fe87cf1016 0x19e40078083128a 0x253448f887b002e 0x364c017894f1296) (w 0x20e005801500fe 0x20c058c6d112a9 0x2062041c02f0016 0x7c48058133042a))) (q (q (w 0x544a58679067a 0x2d64aa8953129e 0x158c70a81fd10ad 0xce40338443004e) (w 0x2d44a281cd066e 0x252c4a6891f12aa 0x253c43d80151b26 0x20c48486d912a6)) (q (w 0x2c007802f00fe 0x2c5058027802e 0x152428e828a805f 0x1fe43486f300cf) (w 0xbc03f86d70099 0x1360058017004e 0xc4038844901b5 0x7c0c483370672))))) (q (q (q (q (w 0x1a24485891301e6 0x21dc488891d0b76 0x28ec5068869002a 0x2c013802f001e) (w 0x7e005805f009a 0x2c00f88691c21 0x7e00583b5004e 0x12c407900b0429)) (q (w 0x19c33c838519fe 0x5e0058027002e 0x7ec3e7880b0be9 0x182c254802f83fa) (w 0x25e44bf898512b2 0x546c9892b12f6 0x134370800a809b 0x3c013801f002e))) (q (q (w 0x244c07040678016 0x1bb448e88771216 0x172408c80de80e3 0x30c30b889904f2) (w 0xb040fd802f0bce 0x26844b080f300f6 0x1c44c489351322 0x3c0268067141a)) (q (w 0x5400f8d93004e 0x9c65780170016 0x1bb448440178016 0x2c01380171292) (w 0x9c3ea800a802f 0x2c00b86d7002e 0x5c50c800a802f 0x10342958304803f)))) (q (q (q (w 0xd6442e812f035a 0x364c26586770682 0x54488860b088a 0x243c187891d061e) (w 0x6c42064027861e 0xd64017c12f0a92 0x182c26589110cee 0x247418780151222)) (q (w 0x7c00a8d93061e 0x7c013800b002e 0x9e007800b002e 0x9c026c30f122d) (w 0x224a013c00b002e 0x236c3ee8cff06e6 0x3a3a033c4cb08d2 0x22c444c84e50d26))) (q (q (w 0x1e9c3e2881f2012 0x35c22e883d0ee6 0x19c485872313fe 0x4ac26586d11236) (w 0x244435b8d9310ee 0x243c2228913002a 0x9c02686d7061e 0x7c0058017001e)) (q (w 0x9e1878908803f 0x5e0058017003e 0x227a00fc277046d 0x17a46dc404d945e) (w 0x211c7b986a507d6 0x1e545228a5f03b2 0x3b6420e80210206 0xcdc19c80550062)))))))) (q (q (q (q (q (q (q (w 0x242c07981cd01b2 0x646c68913120a 0x2242018c9090d12 0x85456880591ed6) (w 0xa1c62b40598986 0xc402c82cf1ed6 0x175431886df1236 0x247400a88691222)) (q (w 0x21a443a890f10d2 0x2c00b800f0dd2 0xc600b800b0daa 0x16600586eb002d) (w 0xc602c83110061 0x11a4448837318ad 0x166097830f0996 0x11c2f981a11aa9))) (q (q (w 0x315c3a1881307d6 0x10343b3841d0a56 0x6946db835906b6 0x358c6c6801900d6) (w 0x7ec36f891b0d12 0x21dc26586310582 0x244450c89130272 0x164485812f002a)) (q (w 0xc3c48e830f1212 0x104c3288ab4808f 0x11c18781d080b3 0x2c00b80310daa) (w 0x3e4378400b801e 0x26742ae8f691316 0x2c4a88973134a 0x1e9c1f78d9a801f)))) (q (q (q (w 0xa3453a84e10a72 0x262c580860b0756 0x4844a889931272 0x2c3a00bc00b12e6) (w 0x3ea431682952026 0xc621287091f06 0x5040c788d11381 0x11e134817d02f6)) (q (w 0x189c0948d970c81 0x20bc1de80ad0866 0x58c0b281670fee 0x3654247857b008e) (w 0xa442e380071586 0x5c023c6e70b06 0x260427d84d908ee 0x222c4ce89a5001e))) (q (q (w 0x108422c40678016 0x2a141f184571d02 0x3caa035c5830fd2 0x365430e837b0e4e) (w 0x3c6c035857d0a56 0x388c01187f70242 0x2e6432f803080d7 0x7042a18f4f08d6)) (q (w 0x1fdc103806b056a 0x5c01185830b8e 0x1b9c27d84771c46 0x25cc4ce89a51302) (w 0x5a470540178016 0x211c42a877b044a 0x14241ae835b1d72 0x5c4b18f0101e6))))) (q (q (q (q (w 0x1a244ce89931272 0x26944c086e71346 0x2c4b981210582 0x3c4458a1700ce) (w 0x3da44c0400f9232 0x25cc07c86e71316 0xc6400740178016 0x13fc2839026801f)) (q (w 0x2f22011c6890a66 0x19e6d480318f06 0x268c48c801712a1 0x36a200bc9a5133a) (w 0x25cc4d2806b8d7a 0x171c55f40718016 0x11241998cbf0c76 0x210c55688490eba))) (q (q (w 0x1fe2c18845104a 0xfb2041c1a30235 0x250c01288f30716 0xb04090835d05f6) (w 0x1c45e4807f0106 0x26744d289731272 0x1e2400589511316 0x2804424870f0e62)) (q (w 0x1d3c4218aad107a 0x3bc66540718f36 0x11241e7407f994a 0xe2c4798d3d0346) (w 0xbec4a1820303ae 0xb040908da906ba 0x1e2403f80710b82 0x2724424870f0e62)))) (q (q (q (w 0x1d3c1eb8843155a 0x1d943a087630f36 0x20f420c89931272 0x25cc4ce89a512a2) (w 0x379c44584770016 0x1a243548847146e 0x267400789a5002e 0x1c6005897312a2)) (q (w 0x11042f5806b0c75 0x25cc4d28951133a 0x95c002406b8016 0x2b541ad80ef01d2) (w 0xb040c48da906ba 0x16e4561838d07f2 0x2c4b989931272 0x1c3c3c488450d3e))) (q (q (w 0x269434486a91092 0x267422085eb07d6 0x1872002c58312a2 0x26944b985c70242) (w 0x1c04604876680ff 0x20cc70283ad0722 0x1ac460807f181a 0x264c49c80051d1a)) (q (w 0x28044e488490f12 0x20944218aad107a 0x269434486a9108a 0x11042f5800b12e6) (w 0x262c0388951133a 0x1600780171116 0x28f40028b1712c5 0x2c4b986a91086)))))) (q (q (q (q (q (w 0x5c344800f1116 0xc41014005934a 0x114160812106ba 0x2c4b982910fee) (w 0x26744d286131316 0xd740fa8fde8063 0xc4035c29d0242 0x285c3a7851d12be)) (q (w 0x14cc60187631302 0x25cc4c989390a72 0x2c4a8899d134a 0x10e40a58aa88063) (w 0x1a9465b835d060e 0x20f440f8121019a 0x25cc4c9893900fe 0x25444d28689133a))) (q (q (w 0x111404140718016 0x215c55187310892 0x184c751829d0e82 0x2aa4528876507ae) (w 0x24e4018807100f6 0x26744d289731326 0xc600589511316 0x300c65b861300cd)) (q (w 0x19e19c83370a72 0x1541bf8aa718d9 0x32dc1ae83310c22 0x19c03f80cd0e4e) (w 0x24e401885c10242 0x1a244ce89731326 0x2c4a8898b134a 0x222c19c8337066a)))) (q (q (q (w 0xc60028017001e 0x2dc70d80452015 0x48413d82fb008e 0x2c4b989930582) (w 0xce419b89a50d12 0x1744c5851d0386 0x1e2441e83371326 0x379c4c088490e1e)) (q (w 0x17ac3528847146e 0x25444ce89a50d12 0x3c445800b12e6 0x1448c8031002e) (w 0xc1c20c83de8063 0x117c4fe8b110f8a 0xcdc018896301e6 0x222c49c8951000a))) (q (q (w 0x2674007800b12e6 0x164d280170d12 0x20f44e481211ad5 0x152018c00b12e6) (w 0x35ac1ae87d30bca 0x1a241608121019a 0xc435484650a6e 0x1a24007888b1326)) (q (w 0x25cc00289a5002e 0x48453a40058016 0x182c34486a9107a 0x25441d585951602) (w 0x322a018c00b12e6 0x36340338d430882 0xcdc29c85370d12 0x25441468b010062))))) (q (q (q (q (w 0x2c4b989931272 0x3c00285951116 0x164ce89a5002e 0x246400286d31345) (w 0x23cc1d68710801f 0x1ab41eb80e91e5e 0x11142b0883b1b46 0x11441340178242)) (q (w 0xf5c2dc8f2f0b06 0x158441d80170d5a 0x25444ce89931272 0xc600589730242) (w 0xc4023c6dd1301 0xb044c582fb03e6 0xc600589730242 0x1562b080e31b45))) (q (q (w 0x1cbc66580e9008e 0xc43c0878714ae 0x4844a889931272 0x11a018c00b12e6) (w 0xc601880718a0e 0x2094397831d0b09 0x1dec4e889c91b8a 0x332c10587730ef2)) (q (w 0x272c239407f8242 0xb9a041c3ad13c6 0x3cbc1eb883b027e 0x39c24c838d0106) (w 0x20e222812100fe 0x2e8443381d90ed1 0x1fdc6868ad5040e 0x2e6c68c87270ee6)))) (q (q (q (w 0x20c2dc85830522 0x264c49c855d09b6 0x1433d8951133a 0x25cc445812109f6) (w 0x3b5479740838016 0x10e43f384a700fe 0x24e46cd850b074a 0x2c4b981211326)) (q (w 0x70c1cc8ee680ff 0x39c0ec858f0b1a 0x2e6c3b98ccb15aa 0x260403f85b90b06) (w 0x25444ce89730106 0x1433d869f0016 0x1fe445847709f6 0x11479788171179))) (q (q (w 0xf5c68c8e230fee 0x4842ae82e709b6 0x2f0a041c5c100f6 0x20c6cd83a50872) (w 0x24e403f807b0b82 0x1435b899d1326 0x13ec00789511232 0x25cc445812108ee)) (q (w 0x1401880710016 0x222c4c5800f1232 0x4841608ef48063 0x15408d800880e3) (w 0xf5c03887870e5e 0x48428385610a62 0x2462004c339066e 0x264c49c8009008e))))))) (q (q (q (q (q (q (w 0x254400286b712e6 0x3c018800b1116 0x2bec01282408013 0x1e043c38a570e5e) (w 0xb04283807100ab 0x11c03fc3390242 0x264c49c80310012 0x246400286b712e6)) (q (w 0x3c445800b12a2 0x1e003837a8013 0x246400484ff008d 0x11a004c005001e) (w 0x1a7c48c80090222 0x26002898b001e 0xf244f7860904a5 0x1efc17d81430d9e))) (q (q (w 0x1f4c41086870d1a 0x6240cf87810e52 0x4841608f170e0e 0x101c4174031888a) (w 0x1b3c0c786230306 0x19ec24c89f90d96 0x20e0d48ae906ca 0x4fc2d685b907a9)) (q (w 0xe343c087a90fa6 0x1a1c19587eb159e 0x188c36786c70cd2 0x19ec07380830b9a) (w 0xd94295899d088a 0xc205ac00b12e6 0xd9405a87070226 0x26744b989930a56)))) (q (q (q (w 0xc6005867b1232 0x357c6e288b1003d 0x1fbc3f689db1ad2 0x136c22280310ace) (w 0x1adc4ce89931302 0x262c0078951000a 0x25cc44582c10012 0x246400286dd0016)) (q (w 0x7c6f58962803f 0x7e4458009001e 0x2d2c31180510999 0xffc0bf81290d9e) (w 0x76415a836900ca 0x19ec16f88bd0286 0x6a41b281210582 0xc6446a8b5a8063))) (q (q (w 0x65c15280dd02e6 0x20c2e683230152 0x3434433803101ce 0x1e043c38a570e5e) (w 0x136c03883650352 0x1adc4ce89931302 0x48400289511232 0xcd400589731116)) (q (w 0x1b74295800f0672 0x1c2018c919000a 0x14619c87f90f12 0xc40288c87008d) (w 0x1435b899d1326 0x244c589511232 0x7c00589731116 0x9744b14009801e))))) (q (q (q (q (w 0x264c49c81210012 0x2c00286b712e6 0x5a004c00f1116 0x14c429685071b56) (w 0x89c57d87be802f 0x1ea200fc1210312 0xf5c1e985eb1152 0xfc00f8f2f027e)) (q (w 0xecc1d589931272 0x11142dd800b12e6 0x2bec37d401f92a2 0x350c3c0878713b6) (w 0x7c19b833900e2 0x24e42968531002e 0x32e40ff81211326 0x16ec00589730756))) (q (q (w 0x11c002401792a2 0x3c00480171232 0x222c4ce80050d6e 0xf4c09f8226802f) (w 0x16ec1d584450eea 0x2e04023801f8242 0x5c3d987d715f6 0x246400286b71326)) (q (w 0x2c4b98121001e 0x25444ce80091116 0x2648c86e5000b 0x942cc85e118f9) (w 0xb0417d8c09044a 0x3e63689db0d12 0x1cc438788551bb6 0x1f6c3e98afb0f12)))) (q (q (q (w 0x264c49c85330f66 0x262c00489a31116 0x12004c00b12e6 0x2400bc9810dde) (w 0x12004c9a51232 0x2648c80090db6 0x9668689b11911 0xbec591846500a9)) (q (w 0xfc476c82251c36 0x20f439387730fda 0x165427385cb0c3a 0xd7429986890582) (w 0x61a018c89706b6 0x186463681f30b96 0x1e2442a8b2517aa 0x1f6c57d8045075a))) (q (q (w 0x10741bf87cd103a 0x20f43b9822509ee 0xc407780e90702 0x14cc44b835d06b6) (w 0xb042ca86310d12 0x144c9893905a6 0x3e44d1888b12a2 0x2464004800b12e6)) (q (w 0x25cc0908919002e 0x284002c88b0016 0xb6c23386208013 0x28044fa84a314de) (w 0x1fb43c4870f1392 0xb942b783ad0ff2 0x264c49c89a50a66 0x2544222800b12e6)))))) (q (q (q (q (q (w 0x268c48c80090da6 0x10b43c64017933a 0x30247034031951e 0x272450086f50e3e) (w 0xb040ed81dd19ce 0xfcc65b403f8a66 0x1cc1108879053e 0x30246f385ef06fe)) (q (w 0x209451b82f91ad6 0x272450087591702 0x1dcc3bc877b13a2 0x17041d2803f05c6) (w 0xb8a023c5330582 0x129c3ed870f007e 0x390a01fc533008e 0x1a6c1148eab0412))) (q (q (w 0x219c27d834f15de 0x1fb440f83331bce 0x39c2e087530f4e 0xdfc0398e9c808f) (w 0x1de45c088250bde 0x1c7c604862115aa 0x272450082f91ad6 0xe941d6804713a2)) (q (w 0x262c2e08fb50746 0xfc29982c10eee 0x2c4b989a3000a 0x1262038c9391326) (w 0xc41c684fb029e 0x11c1ac84731bce 0x27244f98b810fda 0x3ed403884a70fae)))) (q (q (q (w 0x1ddc4c585c1033a 0x39c29986b70582 0x25442ae8005007e 0x264c00589731346) (w 0x2464514899d1272 0x168200bc009002e 0x5a01fc2c103f6 0x2aa00bc9a31e72)) (q (w 0x11e33d86cb0cce 0x276c4e48c910d51 0x1c664387ef0fda 0x2ae1f284bd1065) (w 0x2aa45b8821715b1 0x2ac65b8611074a 0x1abc0388b470a0e 0x170422285330d12))) (q (q (w 0x25c05687f6816b 0x63c09481830136 0x53c5a58199008e 0xd940d780fd0106) (w 0x34fc2c840478212 0x209456a81d90422 0x128c3ed87d70e1e 0xe6424b845d1646)) (q (w 0x424023852b1d6a 0x170422284fb0222 0x1ddc4c58583133a 0x25cc4a880050582) (w 0x84c08a40838016 0x1c3c17d8ad50422 0x1aa442488450f12 0x19ec16086cf0d0e))))) (q (q (q (q (w 0x2ee2e68046816f 0x369c3558b3710bd 0x1f2434780ed1c66 0x188c05d896308be) (w 0x14ac2968531016e 0x111434f808300e2 0x1ddc4c585830b82 0x2d44d283650582)) (q (w 0x25cc4ce8951000a 0x20e49c89930016 0xfa05bc36d15b9 0x2c4b9898b0756) (w 0x2201fc99d0b82 0x20e48c80170106 0x2f62828adf1349 0x100205fc53305a5))) (q (q (w 0x1dcc3f686a707e2 0x141c6b140c3907a 0x129c20b889b1852 0x30c4e486ff1336) (w 0x1a24357835d06b6 0x18c449c82d30582 0x25441608777017e 0x24041800b12e6)) (q (w 0x186a00bc919002e 0x22543cc85e91ce2 0x8401c839f0dee 0x17fc300809c8073) (w 0xfdc19285e28107 0x21e430d824d0f52 0x26ac6c8838d1382 0x219c03c80390106)))) (q (q (q (w 0xc09281231272 0x254400483090b82 0x4240be815b0306 0x144b98017035e) (w 0x3ed42928919069e 0x8a205fc9a30016 0x279c11040cb89e6 0x1fbc3c4875d064a)) (q (w 0x1e41508de70ff2 0x264c49c8867017e 0x25442e081250246 0x4240be815b0012) (w 0x144b98017035e 0x3ed42928919069e 0x13ca05fc9a30016 0x2fc01e822906c6))) (q (q (w 0x45c2ae85250212 0x1448c8017035e 0x267400589a31f6a 0xe3461540cd934a) (w 0x35e249849509f6 0x2fc03e80810325 0x55c0a880d708da 0x269429980cd00ca)) (q (w 0x25cc4d18fb5000a 0x26742e084450016 0x2464369800912a2 0x7ec02c40bf9346) (w 0x16616083ab0b7e 0x246405f86e51345 0x344192884e817f 0x32dc5288739136e))))))))) (q (q (q (q (q (q (q (w 0x17ac5d640cd87ae 0x1e41508aa9019a 0x11142998b470b82 0x1be40398aa881a3) (w 0x684283873d019a 0x494091856f1bca 0x33629985c1088a 0x88c4ed85070d51)) (q (w 0x2ac06880cd0fde 0x14cc3448309168e 0x1a3415c40cd888a 0x87c1108ce303ea) (w 0x1e243ae870f13b6 0x127c74187b10f52 0x49409182c10a62 0x34615080790b82))) (q (q (w 0xeac3fe87a71d05 0x21b41ba818481af 0x11c75a839904c6 0x160c00281090016) (w 0x188c08a87f281b3 0x36427d85cd190e 0x35c4c5867b0b06 0x1e4150808b01a2)) (q (w 0x1a7c4c989390166 0x25442e084450aba 0x3460058973133a 0xdec04a81570525) (w 0x42432485cd0e66 0x45c06888670646 0x3460028365035e 0x2d1c3f68d370489)))) (q (q (q (w 0x5741c78da30e9a 0x39c719815900ca 0x135422f85050f92 0x3344d280d112c6) (w 0x24e44ce84450b82 0x2408b81391326 0x5c0d781250246 0x254405f80051232)) (q (w 0x3362ae800b12e6 0xeac2df87fd1981 0x1862068c44700f2 0x1dac3dd881b109e) (w 0x35e1d2849d0706 0x22643538c090ff5 0x1c3c4ed8a0104f6 0xf4c3d887a90f4e))) (q (q (w 0x1e434482c101ae 0x14cc0688447168e 0xd7444d8ad881bb 0x1b247178ab503ba) (w 0x24e4207861f0ec6 0x14cc31882c11326 0x262c344800b12e6 0xe7c792847481bf)) (q (w 0x99419d8bdc81c3 0xc2071c58301c2 0x35c07180df06e2 0x13ec28380dd0b72) (w 0xb0408b89931272 0x2cc3448631035e 0x258c0848447168e 0x14cc068898b0fc6))))) (q (q (q (q (w 0x144a8855d134a 0x3792059c00b12e6 0x254422380b3159a 0x2694344800b12e6) (w 0x35e16080d68167 0x2f7405181671485 0x37c07082650fba 0x4242ae81170062)) (q (w 0x14cc34480d7000a 0x258c49c89930c62 0x25cc4a889a50fc6 0x262c2e185830016) (w 0x2de05b814081af 0x1646c6835b0185 0x1a2429982c10ffa 0x5c405b80d68187))) (q (q (w 0x13ec27f85070212 0x1f8c4b181af022e 0x269406180b310ce 0x25cc00289510c62) (w 0x30244f340b38016 0x1e243878a0115aa 0x2cc3548849107a 0x24e44d285330d12)) (q (w 0x25cc09281231326 0x2406686db0016 0x5e05f8919002e 0x1d7438780290439) (w 0xeac0fd83d30f62 0x49c7154029824a 0x27cc059c82506b6 0x82411440bf8fae)))) (q (q (q (w 0x186c056806310ce 0x101c1fb87f7105e 0x14340ab838d0076 0xe8c1d28a41092e) (w 0x266c25184a708ba 0x26b44af8183017e 0x264c49c84fb0212 0x258c2998017066a)) (q (w 0xc242e08445035e 0x26747b4898b0142 0x1448c87e31346 0x2694005897312a2) (w 0x1fcc05989f080c7 0x3d1475540b38a66 0x13ec031814f0292 0xcd44c980b31bce))) (q (q (w 0x6bc3f18963002e 0x1704222800b12e6 0x2844d2899d0612 0x18e4a880051232) (w 0x1bc2011c6a30045 0x18e2ae80630d3e 0x24e4577803910cd 0x364201cc4fb12c6)) (q (w 0xa844d588cf071a 0x2ce433808300f2 0x4240c1803912a1 0x5c19a800512c6) (w 0x2b4535403989f6 0x2f740ab8031156a 0x36444fc8371063e 0x2cc4d58f050d0e)))))) (q (q (q (q (q (w 0x45c16085330106 0x1fdc0848183135a 0x48c09289a30072 0x2674184895f00c6) (w 0x28427d81af1326 0x258c00b83350aba 0x254400289190fc6 0xc64d2800b12e6)) (q (w 0xf405b807d0195 0x257c01c87f70062 0x5c19a84fb0212 0x15740d787e312c6) (w 0x254405089a5133a 0x18c0928123022e 0x2c4b980051232 0xbd413340319346))) (q (q (w 0x30ac10e8b610722 0x1d9c15c870100e6 0x20946048127083a 0x1e243ae8a01155a) (w 0x1fe43f687f10fe6 0x170422285331bce 0xe609281230612 0x1a8c01186112059)) (q (w 0xe401883370672 0x267422285c100c6 0x254400b89931272 0x2840058973134a) (w 0xe679c8031800a 0x20bc04c8eab013d 0x32dc207855b0136 0x26944c9893906b2)))) (q (q (q (w 0xac1e7403d8306 0x77416f83a5086e 0x1c3c5568a5100e6 0x215c42881f509a6) (w 0x1abc4db8ab50246 0x13ec27f8507007a 0xb0429989931272 0x26b419c83370d12)) (q (w 0x258c19a80050212 0x26942ae89510fc6 0x303a01ec00b12e6 0x187455686190b72) (w 0x37943f687f11402 0x14cc4e78079088e 0x20ec6148c6a80c7 0x20743a180630342))) (q (q (w 0x262c1ae841d0ece 0x25444c989cf0d5e 0x18e4d286890a66 0x3446f28a090c31) (w 0x4a2041c533088e 0x2dc049807d1efa 0x843ee808310ce 0x10743b3881d0e02)) (q (w 0x6bc2ae89931272 0x25443f189630212 0x316a03ec9a512e6 0x27a059cddb0f06) (w 0x156c04d80b78282 0x5f40b2807d081e 0x26b42ae895f0306 0x1f8c4b181af0212))))) (q (q (q (q (w 0x844d2897312a2 0x24e44c987670e02 0x5cc0a0819080fb 0xaec61280930152) (w 0x6fc207808310ce 0x2cc20e881d00fa 0x18c08b8123024a 0x1a2419b8339007a)) (q (w 0xc431880391346 0x2843f18963035e 0x246400281391326 0x26944a88017066a) (w 0x28a2018c00b12e6 0x44201cc0310d6e 0xbea01ec4fb008e 0x2e9c3c28d4303ea))) (q (q (w 0x170403c82a1022a 0x5344558eaa80c7 0x1a1c03188670646 0x188c36786c706ee) (w 0x254449c80470176 0x19ec1b2899d0376 0x1e540fa8864808f 0x5741c78da314a2)) (q (w 0x170422280790542 0x117c34785310a5a 0x2bbc43040638582 0x16bc43f407d81fa) (w 0x3aaa041c199032a 0x20c0a4814d09de 0x258c26a806310ce 0x24e401f803d008e)))) (q (q (q (w 0xcdc34f855d1326 0x5c01c81bb0672 0x244a8899d088a 0xc41b280050582) (w 0x14c4296852b1232 0x88201fc00b12e6 0x1ec43ae821f0af2 0x170403c82a11d06)) (q (w 0xc8c0df84d4808f 0x11c433807d0106 0xfc08b8123093e 0x254419a89930a56) (w 0x6ec2ae800b12e6 0x244ce80170072 0x24640188365000a 0x237404580d8807f))) (q (q (w 0x13ec01e81111d6a 0xc419a855d0016 0x2400b80390d3e 0x1bd201ec0051232) (w 0x1fe43f6878903be 0x273c4c5803d190e 0xc435b89511326 0x267400b80390672)) (q (w 0xb04005800912e6 0x207c00d4047807e 0x24e401e898b0ffa 0x5c01c8339066e) (w 0x1704222800b12e6 0xfc4ce89510012 0x87c0fa82b88037 0x170403c82a10442))))))) (q (q (q (q (q (q (w 0x18e2e688dc807b 0x381c1e38e53043d 0x3a7c589847f1c5e 0x1924031896308be) (w 0x272401e88670646 0x1fb43c4875d145e 0x6c64387f90fde 0xfc02381170246)) (q (w 0xcd44c9893906ca 0x6ec19c83370062 0x2c4b980170072 0x26744a880090b82) (w 0x1b6c00289190582 0x13d200bc9190062 0xe6c22a401b8102 0x2440f184270086))) (q (q (w 0x36fa018c2ad0fca 0xa8c4e040398b82 0x124c04d818312be 0x4241b8837519aa) (w 0x714267851d0476 0x32dc64a8efe807f 0x1e42248aa90156 0xa3422f86890b82)) (q (w 0x982023c0cf0a02 0x11c43386590146 0x14ac6ca854307d6 0x140e289931272) (w 0x1a3c4ce86e71346 0x5c4c082c108be 0x18e004800b12e6 0x325413687551bd1)))) (q (q (q (w 0x36945548b4106ee 0x20bc0b780790542 0x36cc0ca80ad10ce 0x1a242e0816d0846) (w 0xb0422f868f1326 0x18c05b834d02a6 0x268c08381511aa2 0x25cc4ce80090dce)) (q (w 0x260400281c50016 0x33aa031c371002e 0x2aa45a081d9192a 0x26403c82a10086) (w 0x29c80f8fbf10ce 0x6640b2812919ba 0x170405b8db3032a 0x1a3c3448005038a))) (q (q (w 0x2c4b982c108be 0x260437389a31326 0x10e004899d002e 0xfac023808510cd) (w 0x14ac6ca85750ae6 0x1b9c4d189931272 0x2604160845f0d1e 0x240058973002e)) (q (w 0x219c6ef87ca808f 0x407c27d8bb108fe 0x25c7648a49071a 0x58c1a6893b03da) (w 0x117c6d981950086 0x11c004800b12e6 0x260400281c502b2 0x26da021c99d002e))))) (q (q (q (q (w 0x213c66783d3093e 0x2d0464a87810f52 0x1e415084491552 0x3a7c34786890b82) (w 0x219a03ec2c108be 0xdbc126807d0aee 0x10c1ac836d0282 0x140e2899302b2)) (q (w 0x5c4c086e71346 0x2c4b9899d0012 0xf2021c96300c6 0x20841ad86431c26) (w 0x1f43c087550fa6 0x11245a080ab192a 0x117c34786890542 0xf62e08aa90582))) (q (q (w 0x3654550855101f9 0x219c00d8163113a 0x144c98065007a 0x267400480171302) (w 0x26a00dc00b12e6 0x1e401e407d85d2 0x1f4056823d007b 0x11c00680b7069a)) (q (w 0x18c00d81590086 0x25444c9803f12c6 0x1b9c4d18005038a 0x267400480171302) (w 0x2694107800b12e6 0x1b74107400d8012 0x5c4c08009001a 0x8ec01d8df6801b)))) (q (q (q (w 0x140e2810b0a3a 0x63a00dc0171302 0x5e46ca82b711a2 0x2040478c45113a) (w 0x258c01e8867020e 0x25cc4c98eab0036 0x140e2800b0012 0x5c4c086e71346)) (q (w 0x6e36e89a4800b 0x344a8899d000a 0x2410780171302 0x24377820e800b) (w 0x1600b8981000a 0x2422004c12111a5 0x3648b89111ed2 0x3dc4424017923a))) (q (q (w 0x21f4187890a807b 0x1cac45e894a807f 0x1dcc3bd89d10e5e 0x27b2021c1211996) (w 0x11e3058a011e6a 0x18e48b830f1111 0x7ec6658121039d 0x8ac52840798582)) (q (w 0xcdc19c81ff1052 0x3ae428485010d46 0x48445981d51726 0x16ec1d5845f0582) (w 0x21a400b890e80fb 0x1450d865d002a 0x1b8c4c640818016 0x2552041c005002a)))))) (q (q (q (q (q (w 0x1b4c79089491202 0x22e2a98952810b 0x204005865d010a 0x2060418005002a) (w 0x3fac7b486d31d6d 0x20c04084bb10f6 0x2c002865d061e 0x243c0068a1c8103)) (q (w 0x1432e80150102 0x3c8443440818016 0x253c041c91700c6 0x197400a80811312) (w 0xa5a040c00b000a 0xa9c06380a5204a 0x69c1218fbb0252 0x2160d385190146))) (q (q (w 0x126401d80310509 0x69c68c87dd026e 0x3c844bc4031a016 0x2464a480150077) (w 0x2060028fe10101 0x2c00288691219 0x2c3278004812f 0x5443480168133)) (q (w 0x2d4c56b409b8d6e 0x1a246e0863b046a 0x14dc2dd83ab0c16 0x1e9c41e828d0a72) (w 0x19c31f40a1903e 0x11c41e80a10882 0x14dc2dd83ab0d12 0x582033c28d0a72)))) (q (q (q (w 0x26e04b80050136 0xc2050c19f1e1d 0x2ba468c88d5010a 0x20434f800b0d06) (w 0xac2018c0050272 0x2141e082431516 0xd6454840858152 0xf4c0b187a7032e)) (q (w 0x2a4042806511aa 0x2142e68030810b 0x2840f9885d15ee 0x2ba41d584450b42) (w 0x21a400b8b791212 0x5400582c10242 0x14ac00280890272 0x21a40024031812e))) (q (q (w 0x209471d801e810b 0x129c3eb8afb1702 0x24242dd83ab0242 0x26c0448031010a) (w 0x5840028081012e 0x17c002401f800a 0x264486401f803e 0x14cc76040318016)) (q (w 0x2d202fc0151222 0x544c3892f0012 0x1fb4387805c812f 0xcdc0118de70ff2) (w 0x1a2455480ab012e 0x111400a8987125e 0x2f543e6402380f6 0x3bc07480550ec6))))) (q (q (q (w 0x2d1c03880430a0e 0x252c2228987125e 0x13fc03f40438582 0xb9c0218051190e) (w 0x364c02f80230012 0x252c03d8987125e 0x2600280150102 0x1efc2e4811f0f99)) (q (w 0x13dc6a186a51cb6 0x14b436685611162 0x141c2c5402390ee 0x20cc0118c81190e) (w 0x20a43f987211c76 0x1c3c4ed89c90942 0x1e9c5948b810e62 0x2d8c02787b10f52))) (w 0x364c1d5844500f6 0x23802a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,8322211925),(2,2031669),(3,123709353992340),(4,594245374774959333258681458713),(5,1761333),(6,8855473088856519876695),(7,20942753274434087012288508136563239574106859762314336046096406),(8,1148538311436017716),(9,14631420108),(10,2040039),(11,9372026979811744030807),(12,38387896242242555535286345),(13,136354542919806),(14,139103322144852),(15,8855446078798661222425),(17,338961116828709263124464437429687376224281),(18,3579091728798478155793),(19,16711360584),(20,1159778961115822204666942514377303169765138440),(23,8486515702584237867161),(24,704565),(25,596749063505098519399546101801),(27,990895282853200005),(28,108203546837467421943078953),(29,69521499201579597307387929),(30,16710983704),(31,136903425425432),(35,1022576860456691853909771870278),(36,1261046930004410375),(37,1108007568621101203),(38,1032564399897826882286254080004),(39,34155991790795351010910216),(43,8855428065510401654918),(44,314467903286721405686938771497),(45,382494994799704625304445704581106295316500),(48,12953559092),(49,136905304703000),(51,1416267480067650669643839102018999035009343513),(52,118761685950597),(53,38387564128778437565685785),(54,314474553079777631738687881296),(55,3991987215781190081523141863065974379204935721),(59,99135754514016877603397637),(60,31133049858790644162699284),(62,170159960956100153600834775175423833874452),(64,16107143221),(65,9187559474197489705033),(66,12952444968),(67,684622468900487209),(68,16710942760),(69,9298194909239468957721),(72,9187487407806284636185),(79,8191210147224979947652),(87,1148531716178313370),(88,139104932053064),(89,38388006895679899852726313),(91,8191223658023862059140),(94,628948497969912202083290284054),(96,69520577152638178315796614),(100,314470925933356871581981548552),(105,31058091874351789450603093204943544541641686835220),(106,74357129229057803783651460),(109,257519336601517054284701794309),(122,257519336601517054287587475464),(125,25389877416324768745963524),(127,1130530514560278663),(128,990895282853142580),(130,959370085729984564),(134,10000310324),(148,12483674284),(150,38000458836722414137413810232973058384695002472473),(158,6003850754158260474279089695547413),(160,12953575596),(170,120411020501140),(174,257519336601526065335468851208),(186,9408956488511254962308),(187,1044959372659425413),(194,1004423675800354956),(197,8117504247270386958481),(198,12685000756),(205,7748766923128263027132948168384520),(217,1135043461647171711),(223,14832804046),(228,11601851327384144453445919559189149838409380077588),(229,76776087812551869449257115),(233,972895730904744068),(240,1315079681447600132),(243,11073388584),(245,11611185204),(247,11074052148),(269,140199410892852),(280,136352327991337),(281,1040453574210543748),(289,17114325164),(292,594278926303732231058777817224),(303,10367579129515149041681),(304,869292044929081486),(318,999917878961578119),(321,72846562344937013605204020),(324,34155733486817281222803473),(327,1148544913069760644),(343,7708127775836839348035373819830280),(345,8892267487368991350926),(350,12986944728737727643665),(354,9408830365177337749556),(357,9076816018191838306356),(358,12013690932),(360,314473646016451016044577366048),(361,136355616661630),(362,75258842387325045889638425),(373,16711024712),(374,11074183220),(375,846774597487591476),(383,1950092726867640342),(384,12952436776),(385,12953264180),(386,314470925933356883129806749737),(387,314474553079813667132507963450),(389,16711360564),(390,118761685901447),(397,1117024664621465641),(400,170428396429350),(402,1878070867628875802),(403,1040453574143393927),(404,123709689569425),(405,1130522268021588116),(409,7464738912279246670979978561396753),(416,38387564200849227487977489),(417,102815344263220),(418,131956026753228),(420,123709488275508),(421,139101174472756),(424,97868145918004),(425,16980090932),(427,14295408692),(431,1751936540608749572),(445,118761551667348),(451,8052371654595078839085860039049237),(462,1148553159071359151),(468,1121513967912140825),(474,16710697000),(475,12027736550504854511622),(491,15053020595190753755202),(500,1013431426019287174),(504,114860939934234693262360653),(506,1148544363515281623),(513,623989487800145829798079627412),(518,69521425955105634350530710),(520,1062190941012775680964485652501),(532,132506655056079),(535,15938549880221713530900),(552,1135030264285339733),(556,1071984270166769830),(568,1139529467276443700),(579,14429610036),(581,8302025731200527794228),(594,314474553079777618542937489446),(599,279805582297442758076450619465),(603,999917878962077846),(605,15033171992),(619,1062973771168653364),(628,8855504620655411175476),(629,1062973770631782452),(630,72544109484058575287402548),(632,1017926228882333748),(635,1783483730447679532),(636,229255355711541),(647,1085495068713132084),(648,1032474032692810695355735900166),(649,131951395651636),(653,1139528917520515124),(655,132506654711860),(670,2150173131189928839054456693186604),(675,8744716073670656098356),(684,990910679573217332),(704,27112816739),(708,1261030437329993735),(717,846789374361613980964590247961),(722,131407277514886),(723,309519165997400627436425879556),(724,16644972769),(730,732933045890356351110408904742),(771,1135039063399170220),(780,945896811412547764048678862926),(781,4169450589554852831249),(794,3449113),(798,7708226811039982178460666365280301),(802,29016654789597514235428868),(814,16711860310),(834,1753174),(842,139101174456372),(844,38387896273771601955635238),(845,8117526762516657520753),(848,1135030265628328029),(853,8032775075259019681438149892390972),(855,4686035996358532907030),(861,74357830281905344559308935),(867,1148548762098712766),(890,1860038328989302806),(892,1769950938648330244),(895,15237582622516415488022),(896,1823994134176776196),(898,1139507474359001140),(907,3481873),(908,8892312542607792283784),(913,122609976475774),(914,9076798001593164652694),(917,1396172512890789910),(920,3547417),(921,7859236316688711581841),(927,8117414157132810461236),(932,3252517),(936,841870561897551867150017929268),(939,2892073),(940,3481897),(942,3547433),(947,1819512527466643500),(949,14942340130748496445506),(955,3800421132487279058966),(958,846766899831668787),(964,3547447),(967,132506990731428),(974,15385652018895737552981),(986,26643054691),(989,1878068121400131634),(990,1896082519909613618),(992,7261652348774667575209982240800791),(993,279805582112943788293202976836),(998,1787965337157812228),(1000,7464238729189780214117109602951214),(1006,9798992004),(1009,572010484829167689),(1022,15237474527328594370601),(1024,21104030014092485154287791127778426921),(1027,3481959),(1028,2576145825246059586588930862293017),(1042,3481969),(1046,1860053722890649650),(1050,8117414167029421744180),(1052,337600986614774311036076198192107031249028),(1056,115461677079162465094197310),(1061,111225787599514504962351145),(1062,32039670540121858879045636),(1068,34714588987925342034605839717266166789459553697796),(1069,31132533264378840922398740),(1073,9408839364680145313933),(1076,16711688232),(1077,38388006967746292735328297),(1078,138554573168781),(1081,846774597487468596),(1083,67),(1091,314474553079782138637051363405),(1098,9335115471768526487716),(1099,4686035998007800348697),(1100,1387177408263987241),(1105,33853944744784538091667500),(1106,940906974150813457501029113978),(1111,596753900130835802982527934599),(1116,7707625171273826089460332090474540),(1117,257520848017045989605989679112),(1119,16710533160),(1122,10330559509787341668357),(1124,15385147574503101579341),(1126,27808503967451399732797460),(1129,16710942744),(1135,8117549295362765340820),(1141,49187358565163374123765973602665807880),(1145,14647043593583743614985),(1152,38387564200849228427501593),(1168,1787965337627713540),(1170,1720444883154198590),(1174,1130522268155822230),(1176,16980336855),(1179,1116998822943662096),(1183,732948758678933967724783665156),(1237,1139548160517644476),(1238,986405429000274068),(1239,15975348768584749072392),(1243,1720444885033271358),(1251,9408812373322977894598),(1252,3383639),(1256,3383607),(1261,3416445),(1276,1130524467246309524),(1280,3383679),(1283,309521886228302930912586989648),(1289,119302649348120),(1290,31133234447846165530722324),(1291,16644317280),(1294,16711139452),(1295,89464679944432381115809817),(1299,334873742567327671813788356026367459196953),(1300,1032316),(1301,31435871731112847163596822),(1303,3416405),(1309,327704),(1310,3449173),(1312,1139529467276443796),(1316,990898033511268492),(1317,3023207),(1320,262470492037476332793191841836),(1322,1396172514904227881),(1331,3383655),(1332,170428463259667),(1345,12987070831176427577376),(1346,127558517137613),(1352,1860034479557951510),(1354,210560637878310),(1364,38387564205347329960124424),(1365,136899398631448),(1366,3449161),(1373,12987079838376621940768),(1393,136899399237656),(1403,1318928),(1405,3514711),(1407,841831266642862133021270769670),(1418,12987016787981905764384),(1425,3468379744108309430294),(1427,38386973855493776128262164),(1428,3514697),(1431,2576175538225075449395465035399212),(1438,8338919220998489505940),(1439,1711498158918287452),(1441,136903559659572),(1446,10330613552982870114321),(1447,16710697012),(1452,38387564205356127059689510),(1454,33853833920188962826395664),(1456,99136086609449551411879944),(1457,99136086609449551411879961),(1459,136905372467326),(1470,490926998093725742),(1472,3481929),(1473,9076870067985173766183),(1475,1261030437799796743),(1476,138555177181308),(1479,114860497212371975625351241),(1484,137454054760658),(1487,1080981565830127687),(1495,1085494518219325606),(1501,8781650092566125265041),(1508,1720444885033402430),(1512,136354408882380),(1516,8191322747111268819079),(1518,119861063303365),(1520,10330505466592283009046),(1522,3910984495093021786156),(1523,4649056922774018572332),(1527,9408965508355497582782),(1529,136353871487108),(1535,10330559509787811454981),(1538,168797668150216573936684183442075429158916),(1542,99135754491495030974652441),(1550,14093884496543492988990),(1551,210015244632123),(1557,257520848090887012944982867976),(1563,1531292598890307652),(1564,139104865722574),(1567,257515709381282286892631638024),(1568,10920936402532599889945),(1572,7674638256168252850309),(1573,66800715491499987898056844),(1574,9298226489421435977940),(1577,122408425186410819356295234),(1578,119688342092277903713206338),(1580,1080987069898653895),(1582,29319919473846178935898120),(1612,479138343962291102634094280808997119688736),(1627,314468809833471633322033012780),(1635,1540278906820018201),(1640,1135030266232471759),(1647,1139548159443837116),(1660,9076798002144061571207),(1665,9076838537839242788999),(1670,10330613570575056158737),(1681,1013431976446238865),(1691,262470492369558262365773406226),(1697,309519165997544756919495245870),(1698,89464347776934416285474824),(1702,12987079838376689000521),(1705,14942245541958624911366),(1717,1540300897656692758),(1720,279805884528888644087987830792),(1721,10330613552982870097937),(1722,262472305758287684308327276569),(1723,124833028351989302738337814),(1725,14056914437307206254614),(1727,1044959372592316565),(1734,572024229797994543),(1737,131956831232041),(1743,111225344864159680141066285),(1745,119687567288493311217205314),(1747,262470492295739760873408970758),(1762,1860038328989302809),(1763,12618144956902162350105),(1764,89464680084040121072164881),(1772,1711436585126027349),(1774,89464347903039054343864345),(1777,314474552969101674194794111049),(1786,123622995615123215392964633),(1789,99139259480959275338375193),(1791,10330559500991047294984),(1793,262472305868936625203332784144),(1794,99135754491495030840434713),(1795,262463237744544753136515039236),(1798,7674566190327542120583),(1803,21104030014093391959346481739516624959),(1806,12101532538946816909380),(1815,1787976885251268612),(1824,12987016787981905371153),(1829,99135754568056224505733137),(1833,14610330271413866733609),(1835,119688268305299409180672066),(1839,132506990731460),(1840,77078245480481981489340606),(1841,10810300992229699100713),(1844,1639371844329504829),(1852,12618969110135473250311),(1859,99135754514013029111234565),(1860,15089819494548301324294),(1861,14093884496544566591535),(1867,1950115267661439017),(1868,623994323909180582197724250245),(1869,8191286718314249896081),(1882,140204377366732),(1883,139654687866904),(1885,770030744179842629739735072788),(1891,1927609368179474524),(1895,111225344864161882050240585),(1897,257515709381291294091886362632),(1908,16912449632),(1910,2535563671855448907461402672087084),(1929,2150190459932442673652468245798932),(1930,16980385984),(1932,10330613578272711319569),(1935,3837386685926659661849),(1936,463918595274252313),(1937,9076838540037728886919),(1941,1261089810957910024),(1948,2072817),(1949,1072144329443128163047143702532),(1951,1657456611449176161),(1956,9076798001589942640711),(1970,999917878962077875),(1972,4685981958111478079561),(1973,122609976647877),(1991,990910129816895621),(1998,2292184663154700393794776561139737),(2003,4685950410921437724716),(2005,14228693133),(2007,130870057224840103577550873),(2010,139104865665236),(2015,1080977173958058118),(2016,4686035994709265653833),(2022,56494339993990114379708428226505752596),(2030,38387896287282400837746729),(2038,2292174754797539066595951394349060),(2039,812120101421570639296444309529),(2043,33615953909756117758072579331456417519918586576900),(2050,138552828133500),(2051,16711688244),(2063,119860593467525),(2075,436896998315434009)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2596219 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8c29986d912a9 0x2162021c0231212 0x20f43f6865308ca 0x1bd459180ef01d2) (w 0xb0409081fb00f2 0x546c98f1f129a 0x1ba028c0430046 0x195c232880707e2)) (q (w 0x1e1441e87ed0ca6 0x7ec3958dc51646 0x25341d882c10242 0xcdc0218023123e) (w 0x3c7a011c0510672 0x8c00a80439b26 0xc404080050012 0x2444b44009803e))) (q (q (w 0x7c002800b0012 0x5402189888013 0x1400a8989173e 0x7c004800b12e2) (w 0x21ea00fca3b0013 0x3da45714023804e 0x284c013c0151106 0x1a1423b800509a2)) (q (w 0x10e00580090976 0x12ec342802710f5 0x9e002800b0012 0xce45f38e970f61) (w 0x1940148b61009e 0xb043bb811702b2 0xeac222803d034a 0x424484800d11a6)))) (q (q (q (w 0x1a1423b8027061e 0x2c00484bb0102 0x5400f8d930086 0x240028063000a) (w 0x19c36b891c8013 0x243448889131212 0x20400a800b0dda 0x24002855d08ee)) (q (w 0x7e51d800d90ee 0x1400583a91219 0x350c40f8ece804f 0x299c14f835b0a7a) (w 0x200425285370a72 0x182c4358d8d0072 0xa61d581fb0d12 0x157401486d71d6d))) (q (q (w 0x8c469803d10ee 0x1a1400a8d930053 0x204005801f001a 0x2622004c009000a) (w 0x144a780150106 0x26005800912e2 0x21a448790371215 0x360188009000a)) (q (w 0xb0471783871429 0x3451d401f88be 0x25e481b895a801b 0x40dc4a24039802a) (w 0xc401c8f211292 0x360068009000a 0xe3c1c9801f1b45 0x117c28287c3095e))))) (q (q (q (q (w 0xfc01e88d3088a 0x21dc25d86850046 0x204002800b001a 0x40dc031400d8012) (w 0x25840058971000a 0x36006800912fe 0x251400a8f2112b5 0x255c01f890b010a)) (q (w 0x7e00480050016 0x21dc3e984f900f9 0x3cc1d5845f198e 0x7c01880050112) (w 0x141da8a3b0102 0x261c6ba894a8073 0xe201fc0150aba 0xc401f82d51e42))) (q (q (w 0x14006801f0072 0x7c0148684803f 0x1400a800b1b26 0x3601c800d0102) (w 0x264449a8f1310d1 0x245c07980151312 0x2c4b8800912c2 0x340318005001a)) (q (w 0x14d41684009800a 0x7e36f8b88801b 0x272437f859b0de9 0x7c00440298a66) (w 0x21540074031800a 0x2bec39387730f12 0x371c01487db0fa6 0x1a242998d8d0242)))) (q (q (q (w 0x244448989050756 0x9c48e8005002a 0x1b543758909121e 0x1ba40188009000a) (w 0x28ec007c0050012 0xd6c59788b8804f 0x226402c80b307e2 0x1fb401886891bc6)) (q (w 0x18c43fe883d0ee6 0x234c2df88770012 0x1a140028eb70a66 0x2e013800b001e) (w 0x2c00286d50011 0x1400780228017 0x1ba4004400b8016 0x2c002800f0976))) (q (q (w 0x261288d9e800b 0x1f72005c01d12c9 0x155474d400f864e 0xa8422580b8803b) (w 0x352011c075033e 0x11a45ee8f8f1ed6 0x26b43998012804f 0x141a989aa8053)) (q (w 0xc0c18589188063 0x141654039800a 0x10e0028300807f 0x146c1778665004d) (w 0x414498852506ae 0x3dac0074027800a 0x72007c469073e 0x121c02b8029026a)))))) (q (q (q (q (q (w 0x146002852506ae 0x22fa02ac13d17c1 0x401c4d14057800a 0x9a02cc91b000a) (w 0xd4c02c800503ce 0x8c2013c00500b2 0x11c202ec0270072 0x164234805d0986)) (q (w 0x74014405d800a 0xd0461f8867022e 0x146c1bc8371071a 0x170403d834b06ae) (w 0x143738981088a 0x254479c899d1316 0x9c02e80391116 0x504028405f80b2))) (q (q (w 0x67414c88670e0a 0x262c02f80c90682 0x26044a8807b0696 0x222c79c899d0dce) (w 0x16402e80270072 0x121c0074027800a 0x16401380050a36 0x1402e90071452)) (q (w 0xc42a38498801f 0x14941ab83531482 0x14941ab89f9000a 0x246437384db000a) (w 0x9e00780391346 0x22c32e403180ae 0x5401c888d001e 0x2aaa028c031004e)))) (q (q (q (w 0x9c01cc039000a 0x252c480894e80b3 0x1763708949002a 0x1400a9007002d) (w 0x1b7c02e803b0d6e 0x197402c80150062 0x14401386e1001e 0x1479088be802f)) (q (w 0x14402c80170162 0x3e013800f0cba 0x5c00786d1131d 0x3e013801500a2) (w 0x5e15f81d905dd 0x9e00280610051 0x1448c83031115 0xc61a882428053))) (q (q (w 0xee5488b8305f9 0x14600281ef02ed 0x1f72021c0431231 0xfc0b581290d76) (w 0x1840df88df02fa 0x170c028851f06ae 0x1433f84290b06 0x10cc3138128807f)) (q (w 0x2a40b283bd0126 0x1a6c0c1854b089a 0x18428e80270916 0x16600281c706ae) (w 0x9c457818b0039 0x219c21a82bb0e66 0x2ca43ee8e4b07aa 0x3ec3ad80210056))))) (q (q (q (q (w 0x1ec43b8477027a 0x16fc0fd83491302 0x6a41ab89ad090e 0x1408e811700c2) (w 0x32dc2978c988057 0x2a0c17b824f06b6 0x1fe415f819b043e 0x27445338a010eb2)) (q (w 0x1c9c396873105de 0x3442d814703b2 0x16fc0fd807b10ee 0x502006c0050d12) (w 0x2a4227801d0566 0x340cf8867004e 0xd5c4c981170056 0xd244c081a900c2))) (q (q (w 0x5c620400d800a 0x1cb44e8875905f6 0x5e00281fb0e4e 0x3124015cbf3016d) (w 0x2f44054844f0566 0x219c15d8733004e 0x6a400680171a1a 0x1841a4898106ae)) (q (w 0xfa006c2d3000a 0x2464006898b0352 0xa44a88043001e 0x5e34f81b2801b) (w 0x7bc0bb866f05dd 0xc6c00b89a502ea 0xd5c021800f0b2a 0x2464030800d0692)))) (q (q (q (w 0x5c0074027800a 0x360028349001a 0xbbc0df866b1cc1 0x5d42ab81ef1f1e) (w 0x19fc00689a506ca 0x246403080271316 0x364b9800506ae 0x21c02983bd08b1)) (q (w 0xaec2278718804f 0x14cc48c802510ce 0x1b6c11840258242 0x1440138025134a) (w 0x262c2c185c30c3e 0x4c4a880431e42 0x157426d837b02aa 0xa409c800d0936))) (q (q (w 0x5a012c00506ae 0x5e00780250aba 0x3c8c057816309d9 0xd44177821b0b0e) (w 0xd94367866b0656 0x3ad448c80610352 0x5c4d2867b0c46 0xdec0aa8013004a)) (q (w 0x126c09c855d09b6 0x34790898b0b06 0xd5c4a880430052 0x16a44c04017800a) (w 0x35ac65b4025802e 0x17ac3c489c905f2 0x381430d87b10f4e 0xd4459e82bf071a))))))) (q (q (q (q (q (q (w 0x219c04e8449049a 0x264c43b8aa900b2 0x26742e0812100f6 0x1840c1886d09ae) (w 0x1c48c81c30a3a 0x9400b898106ae 0x262c2c1800f0d3e 0x10c014800d1e42)) (q (w 0x246400d800512a2 0x6fa003c0171302 0x11a42ac848703a6 0x1c2618069000a) (w 0x1445f8006801b 0x1c0068b42801f 0x401c003400d800a 0x1d7402a4017800a))) (q (q (w 0x28aa00dc7f90e62 0x27446bb40258756 0x87401683d0804f 0xb63d3875300e6) (w 0x244201cc039000d 0x5c484403fa00e 0x3c00680391e42 0x3e0029006801b)) (q (w 0x5400680171221 0x19bc1a84007800e 0x13c2006c0050a1e 0x86c16285290806) (w 0x140088007031a 0x301462a82bc802f 0x2e1c5a68d731242 0x24b466f80128073)))) (q (q (q (w 0x1c140a084dd003a 0x24c409a83bf04c2 0x1cfc3ee80a3000e 0x141a581a90202) (w 0x1460028694803b 0x13f40cf8bff0071 0x37d41eb40398a06 0x2cfc3a840539576)) (q (w 0x1560028a2f13b6 0x258c2828f391345 0x39a43544059800e 0x1ca44ed805d8d4a) (w 0x2df42088ec680bf 0x225c05e8b2706ba 0x1a2435b89930242 0x204402f4063800a))) (q (q (w 0x15ac5418c5300a6 0x3512029cd4d0d12 0x32dc0fd8c410b7e 0x1d7450089b70c32) (w 0x206c02e8849107a 0x1ec344876b1022 0x9f439f808680bf 0x17c26f87190a52)) (q (w 0x1c2b38435087e 0x146a681390aba 0x196c09d82fe80bf 0x3fbc0ae80f50f62) (w 0x8ca032c38f00f6 0x10672f878f0082 0x262c0fd85bf00c9 0x17a42f88fa70082))))) (q (q (q (q (w 0x258c4c986a50d52 0x1060028689000e 0xbec4c581f3175d 0x196c09d85bf0746) (w 0x11fc2428e05079e 0x210c3c48a3d155a 0x258c1c780411092 0x2bfa020c07b000e)) (q (w 0x7bc3be40659d12 0x7e43ee8f2b05f6 0x28f40328045023a 0x212442187890e62) (w 0x314c1eb881100ba 0x17c29785630082 0x219c15d803317a2 0x1ec6a68053033e))) (q (q (w 0x25cc243895109ba 0x157434481a900c6 0x16402189930272 0x268c4ce891900c2) (w 0xb4c002800712c6 0x262a019c99d1232 0x228c14188c914aa 0x24945e48c1d0c12)) (q (w 0x25cc2f4825b1f4e 0x1a2403186a50d52 0x268c4ce80591326 0x1fe43c4800712c6) (w 0x1fb450087ef13b6 0x21dc01480430066 0x267448c82d3000a 0xce4ce89190dca)))) (q (q (q (w 0x19bc33688731071 0x1424380070cc2 0x18d43f980388083 0x23401187150e2e) (w 0x1632011c4fb1492 0xaa01cc58f0f3a 0x3c62015c1a90aae 0x8c4021405984be)) (q (w 0x2fca02ec0290272 0xe8c7b284b7106a 0x1462e8ed30a56 0xa7c1d38cb680bf) (w 0x7ec064880916b2 0x1584433801d1316 0x13f4281805f033e 0x264c4b1813909f6))) (q (q (w 0x26940d485c100f6 0x1c2ae834b0da6 0x1cfa02fc005088a 0x1045f985910d62) (w 0x2252031c0050332 0x18c5e885ff0a4e 0x4c04a818480c7 0x2fcc186809f1872)) (q (w 0x18c0f782ed0fba 0x1c140a08129014e 0x3d44338937071a 0x258c09c805f0512) (w 0x121c02885c100f6 0x15741a589310352 0x1422280070c62 0x5045e8840c80bf)))))) (q (q (q (q (q (w 0x24c04a801d17e6 0x8c0c18867011e 0x26940d4899309f6 0x17c073834b0da6) (w 0x268c4b1800312e6 0x157409c800709ba 0x3d9200ec00512a2 0x314295852718b2)) (q (w 0xe347d58c2b1492 0x50409480a700c6 0x67c43389370e0a 0xbbc3328671144e) (w 0x157409c800709ba 0x1441a5895100f6 0x262a011c0050352 0x17fc18286b501fe))) (q (q (w 0x27c61c80130a56 0x5043ee8bf3061a 0x7401181eb03de 0x6a4498805f01ce) (w 0x170409c84dd090e 0x268c1a586d3134a 0x258c00189730aba 0x254422280070c62)) (q (w 0x21dc021805d000a 0x6ca00ec0330052 0x8e34f86310aba 0x43439f80111899) (w 0x16442c7831b051e 0x155c00384dd0082 0x7bc0154011800a 0x2694008802b83d6)))) (q (q (q (w 0x3d4433838d0046 0x18c409c855d0512 0x170403d869f088a 0x141402181a900c2) (w 0x1c4b189511232 0xe43d44011800a 0x33e41d185a516c6 0x19ac3388f6517de)) (q (w 0x1374318804105de 0x14142ae8139000e 0xac00285570cfa 0x39c01189a506ca) (w 0x246403080430022 0x14003896312a2 0x181c62581828023 0x2bc124402390da))) (q (q (w 0x7bc3ee808702c6 0xa5c10480230b22 0x8e415480a70c4a 0xd941c68583002e) (w 0x5744c580e710ce 0x3c844668059134a 0x444b987e308be 0x4e42ae80610352)) (q (w 0x246434f84450c62 0x141402185c100f6 0x144a8800712c6 0x460148033003a) (w 0x4200bc0050616 0x4200ec005117e 0x5e00280171556 0x72200fc01f0021))))) (q (q (q (q (w 0x16fc0fd80530036 0x9545f2401b800a 0x213c1908c410336 0x1543c087551006) (w 0x16fc0fd807b066a 0x2bfa011c0050d12 0x210c3988a3d0b12 0x1442015c6a9085e)) (q (w 0x31043ee8755008a 0xac01181d903de 0x2d72015c0050d12 0xbec620821f058e) (w 0x212413787890eba 0x8c1a186a90252 0x1a242df81fb00f6 0x204c7344023800a))) (q (q (w 0x3a2435286a91fde 0x1d6c02289db1652 0x7bc62087dd0eaa 0x4ec006802303b2) (w 0x6c0cf802b01ce 0x244c3448019090e 0x242c34f855d0d42 0x3c8448685bf000e)) (q (w 0x244400e8b67000a 0x7c00a887705d6 0x4400b85cf001e 0x348038916801b) (w 0x3832006c0050022 0x218c009866d150a 0x155c09a830d19f2 0x271c1ce82c48027)))) (q (q (q (w 0x23c80f80c119a2 0x144c3ee81ef1d32 0xfd424380070026 0x23ac45d4013800a) (w 0x142b887f90eba 0x39043ab8dc88037 0x1c803890a803f 0x142434023800a)) (q (w 0x294434886988057 0xce27e8503196e 0x1cd419f815f0649 0x354c3e687910ece) (w 0x14bc57f80f101d6 0xcc0968305145e 0x3241d383af053e 0x111403d8f9d009e))) (q (q (w 0x182c0fd89131212 0x292c2cf4033800a 0xca01cc5dd1e7e 0x18c400a8d93200e) (w 0x385a019c0050046 0x1b44438a070a5e 0x1a2430584450032 0x14143448699169e)) (q (w 0x7ec30580390066 0x18c400a8d930046 0x1400a803f000a 0xce36884508033) (w 0xd7c3e787471e75 0x36c02d814301a6 0xe6002807b03f6 0x1fbc1d7804d0e95)))))))) (q (q (q (q (q (q (q (w 0x111458a8d710036 0xc4363401b80f6 0x7bc01a858f0cde 0x1a0c009827d010e) (w 0x183401c80e70d02 0x546c981390c12 0x4e00286750c62 0x20ac35587d105f9)) (q (w 0x1d4c3ae8d7b13a2 0x6c3e6893f0276 0x354c07880eb0e96 0x3e741d383af0072) (w 0x111403d804f03f6 0x217457b8013000a 0x1c8c50e869f003e 0x1114790890d0066))) (q (q (w 0x1574489891d1212 0x18c400a8d930046 0x1480381fb0032 0x5443b801d007e) (w 0x1400b800d0022 0x4600282ee801b 0x782009c0050599 0x140f54017800a)) (q (w 0x6e00281ee8033 0x24fa00ec00500c1 0x147d3401f800a 0xc600284e88047) (w 0x144a019c00509d5 0x142d34035800a 0x1600283028073 0x344c0800f121d)))) (q (q (q (w 0x1c044798e86807f 0x3bb43b384f7074e 0xfc37485a88083 0x19946bf8010809b) (w 0x2672027c0070cc2 0x1360268917001e 0x18f2028c2bf0021 0x10a029ceed1a86)) (q (w 0x1b9c78a404380ae 0x15601f800d1dd2 0x9a02bc1191bfd 0xcc7df40598f82) (w 0xd43ee8037114a 0x160c1df83b907d2 0xce0db801d0056 0xd6485800f12c5))) (q (q (w 0xde488800f1315 0x16e4a8800f1211 0x6600c801b013d 0xc4008804f0e49) (w 0x163c2c68d7f080a 0x45c2bf83a30032 0x299c013859f0b46 0x1342e08631000e)) (q (w 0x104242401983f6 0x5c000839301e2 0x287c14f8e530e92 0x1e9c3e280571882) (w 0x1ec00c87270ea6 0xc6c00285491116 0x21dc4c98919142e 0x1c01a8631001a))))) (q (q (q (q (w 0xd6c1ac860b03f6 0x170401b8fdd06ba 0xfc02a868900b6 0x162000c04d0086) (w 0x8400b401994ce 0x6d45ec87490fba 0x287c2da829f1ca6 0x21d400c87531882)) (q (w 0x244c2a4804b005e 0x433c84c7001e 0x182c7ee835906b6 0xfc318803703f6) (w 0x16c2e080550d12 0xca000c043009a 0x16dc02680178c62 0x19fc2c181f30c12))) (q (q (w 0x76400e80508033 0x37742c080e70f7a 0x18dc3808fcd109a 0xf441e98393071e) (w 0x210c3ae8a3d155a 0x170400688771092 0x222c03d8993009a 0xe8c0198027800a)) (q (w 0x26dc30486110b6e 0x126c3188a691792 0xfc01a804d0d12 0x165402d8055000e) (w 0x14445867f0b06 0x274400080151232 0x10c0fc81f31402 0x1343448016805f)))) (q (q (q (w 0x5401f891900aa 0x160c0f986090b6e 0x1ef200bc0010cfe 0xf446a9847b0b02) (w 0x210c3988aad0286 0x16dc1d180171092 0x15434488770c12 0x160c2ca804d0b82)) (q (w 0x1ec00380350cfe 0x5448c80051116 0x7e40f9805b0002 0xbc17882f50086) (w 0x10e420a8c0c802f 0x28bc5c08b8f1f9a 0x17040a187290e5a 0x11e4352403180f6))) (q (q (w 0x381c2c085ed105a 0xc407880eb1aa6 0xccc322403383f2 0x209402b88c5028a) (w 0x2114398875d155a 0x1afc01988491086 0xd6c17a82f1002e 0x3443b81f9005e)) (q (w 0x170402a86890936 0xd44c98595009a 0x14445807b000e 0x10c00080151232) (w 0x1da00bca0100b6 0x1d745c08a1f0c6e 0xe4c24187cf0f96 0x17b4352402f8b82)))))) (q (q (q (q (q (w 0x1c043e687671cae 0xbe078802e8067 0xcc3d083b7004d 0x196c163802f0df2) (w 0xbf417b8611023a 0x29a45e489b71d16 0x1a24021849b10ee 0x264c2ca8055009a)) (q (w 0x5448c80051116 0x1c01a805b0002 0x9e00b8a0113a2 0x340c0e580130fb9) (w 0x2fcc22e81950027 0x19fc00a8021005e 0x46408e8032805f 0x287c14f8eec806f))) (q (q (w 0x1cb451787590902 0x10603d81430e52 0xac008801b0fb9 0x11402080e7003a) (w 0xafc32d82c90066 0x13443b803705f6 0x46002888b1326 0x287c00dce63003d)) (q (w 0xbc00888490eba 0x1a2434f86b70c22 0x160c02685c100aa 0x1ec00380351326) (w 0x10c48c80051116 0x15240068a1700b6 0x274401f8001002a 0xd741ad8359002e)))) (q (q (q (w 0x394c4d7401d804e 0x20b424187b50f9e 0xac22e80128057 0x2fcc018819505e6) (w 0x21dc010839301e2 0x170434f849b0d6e 0x264c33f85830b2a 0x222c03d8007006a)) (q (w 0x16c0218919000a 0x542a4800d142e 0xd6400b803f0002 0x7435f802706b6) (w 0x13402a86891402 0x87401c863a8027 0x1ec4594875d1052 0x4421c841507a6))) (q (q (w 0x1c01a85c10026 0x2464002888b00f6 0x400a805b0086 0xd741ad801713a2) (w 0x280400e86bf004e 0x4602680550d12 0x1dc70e84411f99 0x1d2400f839301e2)) (q (w 0x28f45568a1f1ca6 0x4442488430eba 0x9c1ad801d0d7e 0x3443b8a01002e) (w 0x170402a86890936 0x1c01a8993009a 0x2464002888b00f6 0x16c0218001002a))))) (q (q (q (q (w 0x30dc21c80528023 0xe4c0788077090a 0x381c42580328027 0x7d40fc85c10026) (w 0xf447a48482802f 0x37ea00ec39301e2 0x117442684bf0872 0x7438085810f76)) (q (w 0x213c3c482f9022e 0x17043448bc910ae 0x5c163835b00f6 0x165443b81f90032) (w 0x1f142a489930cfe 0xabc3938057103e 0x1a24008883d0f4e 0x154003803f006a))) (q (q (w 0x2464002888b00f6 0x16c2e08001002a 0x12200bc043009a 0x38146068da708fa) (w 0x18cc31b8dd90d4a 0x662e086890c22 0x1ec2e080130035 0x307a009ca1f053a)) (q (w 0x4c163835b152a 0x15c00b8a1f0032 0x1d4c3d387c5103e 0x1ec008883d0e4e) (w 0x264c48c80051116 0xd402d8001002a 0x1c02180550d12 0x29a2000c04d10ee)))) (q (q (q (w 0x1609080eb1d76 0x380a008c00112e5 0x207c5c781450666 0x1c9c3a987a70f8a) (w 0x17040068877107a 0x2eea009c07b009a 0x348c5cc83450652 0x186c01d88670cc6)) (q (w 0xb1c30483071082 0x2f241d18d3703e6 0x280454882fd05f2 0x14ac29b801313a2) (w 0x18c443b80050d5e 0x2aa4090813909b2 0x160c802899300f6 0x3ed44b18f211316))) (q (q (w 0x10c2e080290022 0x1c01f805b009a 0x3ebc41540058002 0x8c14f800904aa) (w 0x23147fb40098b82 0x2114398882500ae 0x350c00486a71092 0x39e42518d6b0d7a)) (q (w 0x48403589d11392 0x170403d8aa90d12 0x4a004c35b08be 0x264c00280091f82) (w 0x3ed48028aa912c6 0xa403d80110242 0x17040008877000e 0x1602d804d0086))))))) (q (q (w 0x434280030015 0x3fb2001c007007e 0x2004023802d06b6 0x7ec1d580251fba) (w 0x170443b88d3007a 0x16c02180050d0a 0x13400186890002 0x3c8400789108007)) (q (w 0x1400a86850006 0x602d80010086 0x26044d286dd1231 0x2472001c00d0002) (w 0x60008003001e 0x400186d7007d 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h114 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2596219 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3784,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u27 Z956 27),(R u101 Z1935 101),(R u114 Z2797 114)⟩,⟨⟨Z178,Z3931,Z178,Z178⟩,Z1154,(R (R Z2140 u44 44) u58 58),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R u78 Z491 78),Z4048,(R u78 Z491 78),(R u78 Z491 78)⟩,(R u92 Z1431 92),Z2335,Z3325⟩,⟨⟨(R u78 Z722 78),(R Z4138 u60 60),(R u78 Z722 78),(R u78 Z722 78)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2511 u50 50),Z3574⟩⟩,⟨⟨⟨Z35,Z3827,Z35,Z35⟩,(R Z1015 u28 28),(R u101 Z1985 101),Z2839⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3992,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1201,(R (R Z2191 u44 44) u59 59),Z3167⟩,⟨⟨(R u27 Z522 27),(R Z4080 u100 100),(R u27 Z522 27),(R u27 Z522 27)⟩,(R u21 Z1452 21),Z2372,Z3415⟩,⟨⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z4164,(R (R (R Z798 u14 14) u15 15) u32 32),(R (R (R Z798 u14 14) u15 15) u32 32)⟩,(R Z1760 u100 100),(R Z2618 u59 59),Z3644⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1065 85),Z2023,(R Z2883 u64 64)⟩,⟨⟨Z401,(R Z4011 u60 60),Z401,Z401⟩,(R u57 (R u27 Z1239 27) 57),Z2250,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4101,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R u78 Z1529 78),Z2409,Z3472⟩,⟨(R u78 Z818 78),(R Z1813 u100 100),Z2666,Z3680⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3907,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1107 85),(R u57 Z2070 57),(R u121 Z2936 121)⟩,⟨⟨(R u65 Z449 65),Z4030,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1313 u58 58),(R u37 Z2278 37),(R u128 Z3302 128)⟩,⟨⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z4120,(R (R (R Z642 u5 5) u14 14) u15 15),(R (R (R Z642 u5 5) u14 14) u15 15)⟩,(R u79 Z1582 79),Z2439,Z3519⟩,⟨(R Z908 u50 50),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3791,(R u1 Z9 1),(R u1 Z9 1)⟩,Z981,(R u101 Z1939 101),Z2806⟩,⟨⟨(R Z192 u100 100),Z3936,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u85 Z1159 85),Z2148,(R u57 Z3106 57)⟩,⟨⟨(R u78 Z498 78),(R (R Z4067 u32 32) u100 100),(R u78 Z498 78),(R u78 Z498 78)⟩,(R u92 Z1436 92),Z2346,Z3333⟩,⟨⟨(R u79 Z761 79),Z4150,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u101 (R u65 Z1703 65) 101),(R u114 Z2586 114),Z3579⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3831,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u92 Z1029 92),(R u101 Z1995 101),Z2852⟩,⟨⟨(R u79 Z335 79),Z3996,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1216,Z2198,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u79 Z539 79),Z4084,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u85 Z1481 85),Z2376,Z3433⟩,⟨(R u79 (R u78 Z806 78) 79),Z1772,Z2636,Z3653⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1073 85),Z2030,Z2889⟩,⟨⟨Z405,Z4015,Z405,Z405⟩,(R u57 (R u27 Z1251 27) 57),Z2256,(R u128 Z3240 128)⟩,⟨⟨(R u92 Z594 92),(R Z4105 u100 100),(R u92 Z594 92),(R u92 Z594 92)⟩,(R u78 Z1538 78),(R u79 Z2415 79),Z3491⟩,⟨(R u21 (R u1 Z836 1) 21),Z1828,Z2678,Z3710⟩⟩,⟨⟨⟨Z150,Z3916,Z150,Z150⟩,(R u85 Z1111 85),(R u121 Z2093 121),(R u121 Z2940 121)⟩,⟨⟨Z462,(R Z4035 u32 32),Z462,Z462⟩,(R u92 Z1317 92),(R u101 Z2304 101),(R u128 Z3307 128)⟩,⟨⟨(R u78 Z650 78),Z4124,(R u78 Z650 78),(R u78 Z650 78)⟩,(R u79 Z1599 79),(R Z2457 u44 44),Z3525⟩,⟨(R u114 Z925 114),(R u101 (R Z1904 u69 69) 101),Z2753,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,Z990,(R u37 Z1959 37),Z2814⟩,⟨⟨Z285,Z3981,Z285,Z285⟩,(R u85 Z1169 85),(R Z2164 u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u78 Z504 78),(R Z4072 u32 32),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u92 Z1440 92),(R u78 Z2359 78),Z3341⟩,⟨⟨(R u79 Z771 79),Z4154,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1725,(R (R u114 Z2592 114) u122 122),Z3603⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3837,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1038,(R u101 Z2000 101),Z2859⟩,⟨⟨(R Z349 u69 69),Z4000,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1223,Z2211,(R u128 Z3198 128)⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,(R u85 Z1493 85),Z2387,Z3439⟩,⟨(R u79 Z810 79),Z1782,Z2643,Z3660⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3883,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1078 21),Z2052,(R u57 Z2923 57)⟩,⟨⟨(R u1 Z417 1),Z4020,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1282 u91 91),Z2265,(R u128 Z3291 128)⟩,⟨⟨(R u92 Z605 92),(R (R Z4111 u60 60) u100 100),(R u92 Z605 92),(R u92 Z605 92)⟩,(R u78 Z1543 78),(R u79 Z2424 79),Z3505⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1842 u44 44),(R u114 Z2686 114),Z3716⟩⟩,⟨⟨⟨Z156,Z3922,Z156,Z156⟩,(R u21 Z1130 21),(R u121 Z2106 121),(R u121 Z2944 121)⟩,⟨⟨Z474,Z4039,Z474,Z474⟩,(R u27 Z1352 27),(R u101 Z2316 101),(R u128 Z3311 128)⟩,⟨⟨(R u78 Z705 78),Z4129,(R u78 Z705 78),(R u78 Z705 78)⟩,(R u128 (R u92 Z1639 92) 128),(R (R Z2461 u44 44) u64 64),Z3550⟩,⟨Z930,(R u37 Z1908 37),Z2773,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1010 u28 28),(R u37 Z1971 37),Z2829⟩,⟨⟨(R u78 Z291 78),(R Z3987 u32 32),(R u78 Z291 78),(R u78 Z291 78)⟩,Z1182,(R Z2169 u122 122),(R u121 Z3144 121)⟩,⟨⟨(R u27 Z515 27),(R (R Z4076 u32 32) u60 60),(R u27 Z515 27),(R u27 Z515 27)⟩,(R u92 (R Z1444 u91 91) 92),Z2366,Z3397⟩,⟨⟨(R u79 Z775 79),Z4160,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u114 Z1755 114),Z2607,Z3632⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1060 85),Z2017,Z2875⟩,⟨⟨Z379,Z4007,Z379,Z379⟩,Z1227,Z2219,Z3226⟩,⟨⟨Z565,(R Z4097 u60 60),Z565,Z565⟩,Z1518,Z2399,Z3449⟩,⟨(R u78 Z814 78),Z1808,Z2647,Z3666⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3895,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1083 21),(R Z2062 u100 100),(R u57 Z2927 57)⟩,⟨⟨(R u65 Z437 65),Z4024,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1305,(R Z2273 u100 100),(R u128 Z3297 128)⟩,⟨⟨Z613,Z4115,Z613,Z613⟩,Z1553,(R u79 Z2428 79),Z3512⟩,⟨Z883,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3722⟩⟩,⟨⟨⟨Z160,Z3927,Z160,Z160⟩,(R u21 Z1141 21),Z2124,(R u121 Z3028 121)⟩,⟨⟨(R Z481 u14 14),Z4044,(R Z481 u14 14),(R Z481 u14 14)⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2325,Z3319⟩,⟨⟨(R u78 Z718 78),Z4134,(R u78 Z718 78),(R u78 Z718 78)⟩,(R u128 (R u92 Z1651 92) 128),(R u128 Z2477 128),Z3568⟩,⟨(R u27 Z944 27),Z1931,(R u114 Z2791 114),Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3786,(R u1 Z5 1),(R u1 Z5 1)⟩,Z959,(R u101 Z1936 101),(R u114 Z2798 114)⟩,⟨⟨Z179,Z3933,Z179,Z179⟩,(R u85 Z1156 85),(R (R Z2141 u44 44) u58 58),(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨(R u78 Z492 78),Z4049,(R u78 Z492 78),(R u78 Z492 78)⟩,(R u92 Z1432 92),Z2340,Z3327⟩,⟨⟨(R u78 Z723 78),Z4139,(R u78 Z723 78),(R u78 Z723 78)⟩,(R u37 (R u1 Z1678 1) 37),(R u121 (R u114 Z2516 114) 121),Z3575⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u92 Z1017 92),(R u101 Z1986 101),Z2849⟩,⟨⟨(R u79 Z331 79),(R Z3993 u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,(R Z1203 u32 32),(R (R Z2193 u44 44) u59 59),Z3178⟩,⟨⟨(R u27 Z528 27),Z4081,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u21 Z1456 21),(R u78 Z2373 78),Z3417⟩,⟨⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z4165 u60 60),(R (R (R Z801 u14 14) u15 15) u32 32),(R (R (R Z801 u14 14) u15 15) u32 32)⟩,Z1765,(R Z2619 u59 59),Z3645⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,(R u85 Z1066 85),Z2025,(R Z2884 u64 64)⟩,⟨⟨Z402,(R Z4012 u60 60),Z402,Z402⟩,(R u57 Z1242 57),Z2252,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4102,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R u78 Z1532 78),(R u79 Z2412 79),Z3473⟩,⟨(R u78 Z819 78),(R Z1814 u100 100),(R u114 Z2674 114),Z3684⟩⟩,⟨⟨⟨Z139,Z3908,Z139,Z139⟩,(R u85 Z1108 85),(R u57 Z2074 57),(R u121 Z2937 121)⟩,⟨⟨(R u65 Z450 65),(R Z4031 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2287 37),(R u128 Z3303 128)⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R Z4121 u60 60),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,(R u79 Z1587 79),Z2444,Z3521⟩,⟨Z921,(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3745⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3792,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z983 u91 91),(R u101 Z1941 101),Z2811⟩,⟨⟨(R Z193 u100 100),(R Z3937 u60 60),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u85 Z1166 85),Z2152,(R u57 Z3111 57)⟩,⟨⟨Z500,(R Z4068 u32 32),Z500,Z500⟩,(R u92 Z1437 92),(R Z2351 u14 14),Z3335⟩,⟨⟨(R u79 Z764 79),(R Z4151 u60 60),(R u79 Z764 79),(R u79 Z764 79)⟩,(R u101 (R u65 Z1704 65) 101),(R (R u114 Z2588 114) u122 122),Z3591⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3832,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u92 Z1030 92),(R u101 Z1996 101),Z2855⟩,⟨⟨(R u79 Z343 79),Z3997,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1218,Z2201,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z542,Z4085,Z542,Z542⟩,(R u85 Z1484 85),Z2382,Z3434⟩,⟨(R u79 (R u78 Z807 78) 79),Z1773,Z2639,Z3654⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3880,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 (R Z1075 u69 69) 85),Z2031,(R u128 Z2899 128)⟩,⟨⟨Z406,Z4016,Z406,Z406⟩,(R u121 Z1268 121),Z2259,(R u128 Z3242 128)⟩,⟨⟨(R u92 Z597 92),(R Z4107 u100 100),(R u92 Z597 92),(R u92 Z597 92)⟩,Z1539,(R u79 Z2417 79),Z3495⟩,⟨(R u21 (R u1 Z842 1) 21),Z1834,Z2680,Z3712⟩⟩,⟨⟨⟨Z151,Z3917,Z151,Z151⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R u121 Z2941 121)⟩,⟨⟨Z463,Z4036,Z463,Z463⟩,(R u92 Z1325 92),(R u101 Z2307 101),(R u128 Z3308 128)⟩,⟨⟨(R u78 Z651 78),Z4126,(R u78 Z651 78),(R u78 Z651 78)⟩,(R Z1601 u91 91),(R (R Z2458 u44 44) u64 64),Z3540⟩,⟨(R u114 Z927 114),Z1905,Z2767,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,Z992,(R u37 Z1960 37),Z2815⟩,⟨⟨(R u78 Z287 78),Z3982,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1170 85),(R Z2166 u122 122),(R u121 Z3137 121)⟩,⟨⟨Z505,(R Z4073 u32 32),Z505,Z505⟩,(R u92 (R Z1441 u91 91) 92),Z2361,Z3384⟩,⟨⟨(R u79 Z772 79),(R Z4156 u60 60),(R u79 Z772 79),(R u79 Z772 79)⟩,Z1727,(R (R u114 Z2593 114) u122 122),Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3840,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1046 21),Z2009,Z2863⟩,⟨⟨Z353,Z4003,Z353,Z353⟩,Z1224,Z2214,(R u128 Z3199 128)⟩,⟨⟨(R u79 Z551 79),Z4093,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1496,Z2388,Z3441⟩,⟨(R u79 Z811 79),Z1785,Z2644,Z3661⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3884,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1080 21),Z2053,(R u57 Z2924 57)⟩,⟨⟨(R u1 Z421 1),Z4021,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1288,Z2268,(R u128 Z3294 128)⟩,⟨⟨(R u92 Z607 92),(R Z4112 u100 100),(R u92 Z607 92),(R u92 Z607 92)⟩,(R u78 Z1545 78),Z2425,Z3508⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1843 u44 44),(R u114 Z2688 114),Z3718⟩⟩,⟨⟨⟨Z157,Z3923,Z157,Z157⟩,(R u21 Z1131 21),(R u121 Z2109 121),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z475,Z4040,Z475,Z475⟩,(R u27 Z1353 27),(R u101 Z2317 101),(R u128 Z3314 128)⟩,⟨⟨(R u78 Z706 78),(R Z4130 u60 60),(R u78 Z706 78),(R u78 Z706 78)⟩,(R u128 Z1641 128),Z2462,Z3563⟩,⟨Z936,(R u37 Z1910 37),(R Z2776 u50 50),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1011 u28 28),(R u37 Z1972 37),Z2832⟩,⟨⟨(R u78 Z293 78),(R Z3988 u32 32),(R u78 Z293 78),(R u78 Z293 78)⟩,Z1188,Z2170,(R u121 Z3150 121)⟩,⟨⟨Z516,(R Z4077 u32 32),Z516,Z516⟩,(R u92 (R Z1445 u91 91) 92),Z2367,Z3401⟩,⟨⟨(R u79 Z776 79),Z4161,(R u79 Z776 79),(R u79 Z776 79)⟩,Z1756,Z2613,Z3635⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1061 85),Z2019,(R Z2880 u64 64)⟩,⟨⟨Z382,Z4008,Z382,Z382⟩,Z1228,Z2220,Z3227⟩,⟨⟨Z566,(R Z4098 u60 60),Z566,Z566⟩,(R (R Z1521 u14 14) u32 32),(R Z2404 u15 15),Z3469⟩,⟨(R u78 Z815 78),Z1809,Z2653,Z3668⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3900,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1085 21),(R Z2063 u100 100),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z440 65),Z4025,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2274 u100 100),(R u128 Z3299 128)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,(R u27 Z1566 27),Z2429,Z3514⟩,⟨Z894,(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z3724⟩⟩,⟨⟨⟨Z161,(R Z3928 u100 100),Z161,Z161⟩,(R u21 Z1142 21),Z2126,(R u121 Z3036 121)⟩,⟨⟨(R Z484 u14 14),Z4045,(R Z484 u14 14),(R Z484 u14 14)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2329,Z3321⟩,⟨⟨(R u78 Z719 78),Z4135,(R u78 Z719 78),(R u78 Z719 78)⟩,Z1659,(R u128 Z2478 128),Z3569⟩,⟨(R u27 Z945 27),(R u101 Z1932 101),(R u114 Z2792 114),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,Z969,(R u101 Z1937 101),Z2799⟩,⟨⟨(R Z190 u100 100),Z3934,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u85 Z1157 85),(R (R Z2143 u44 44) u58 58),(R u92 Z3098 92)⟩,⟨⟨Z495,(R Z4065 u32 32),Z495,Z495⟩,(R u92 Z1433 92),Z2341,Z3328⟩,⟨⟨(R u79 Z754 79),Z4140,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u101 (R u65 Z1692 65) 101),(R u114 Z2580 114),Z3577⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u92 Z1020 92),(R u101 Z1987 101),Z2850⟩,⟨⟨Z333,(R Z3994 u100 100),Z333,Z333⟩,(R Z1206 u32 32),(R (R Z2194 u44 44) u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u27 Z532 27),Z4082,(R u27 Z532 27),(R u27 Z532 27)⟩,Z1470,(R u78 Z2374 78),Z3427⟩,⟨⟨(R u79 (R u78 Z804 78) 79),(R Z4166 u60 60),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,Z1770,Z2626,Z3651⟩⟩,⟨⟨⟨Z88,Z3877,Z88,Z88⟩,(R u85 Z1068 85),Z2028,(R Z2885 u64 64)⟩,⟨⟨Z403,Z4013,Z403,Z403⟩,(R u57 Z1245 57),Z2253,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4103 u100 100),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,Z1533,Z2413,Z3475⟩,⟨Z822,Z1819,(R u114 Z2675 114),Z3707⟩⟩,⟨⟨⟨Z141,Z3909,Z141,Z141⟩,(R u85 Z1109 85),(R u57 Z2076 57),(R u121 Z2938 121)⟩,⟨⟨Z455,Z4032,Z455,Z455⟩,(R u92 Z1315 92),(R u37 Z2291 37),(R u128 Z3305 128)⟩,⟨⟨(R u79 (R u78 Z647 78) 79),Z4122,(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,(R u79 Z1589 79),Z2450,Z3522⟩,⟨(R u114 Z922 114),(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101),Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z988 u91 91),Z1957,Z2812⟩,⟨⟨Z247,Z3938,Z247,Z247⟩,(R u85 Z1167 85),Z2154,(R u57 Z3112 57)⟩,⟨⟨(R u78 Z502 78),(R Z4069 u32 32),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u92 Z1438 92),(R Z2354 u14 14),Z3337⟩,⟨⟨(R u79 Z765 79),Z4152,(R u79 Z765 79),(R u79 Z765 79)⟩,Z1712,(R (R u114 Z2589 114) u122 122),Z3598⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1031,(R u101 Z1997 101),Z2856⟩,⟨⟨(R u79 Z344 79),Z3998,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1220,Z2205,(R u128 Z3186 128)⟩,⟨⟨(R u79 Z543 79),Z4086,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u85 Z1487 85),Z2383,Z3436⟩,⟨(R u79 Z808 79),Z1774,Z2641,Z3656⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3881,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1076,Z2046,(R u128 Z2902 128)⟩,⟨⟨(R u1 Z408 1),Z4017,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u121 Z1271 121),Z2261,(R u128 Z3245 128)⟩,⟨⟨(R u92 Z599 92),(R Z4108 u100 100),(R u92 Z599 92),(R u92 Z599 92)⟩,(R u78 Z1540 78),Z2420,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),(R Z1839 u44 44),Z2682,Z3713⟩⟩,⟨⟨⟨Z154,Z3920,Z154,Z154⟩,Z1128,(R u121 Z2100 121),(R u121 Z2942 121)⟩,⟨⟨Z469,Z4037,Z469,Z469⟩,(R u92 Z1328 92),(R u101 Z2310 101),(R u128 Z3309 128)⟩,⟨⟨(R u78 Z698 78),Z4127,(R u78 Z698 78),(R u78 Z698 78)⟩,(R u92 Z1633 92),(R Z2459 u64 64),Z3545⟩,⟨(R u114 Z928 114),(R u37 Z1906 37),Z2768,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R u65 Z25 65),(R u65 Z25 65)⟩,Z999,(R u37 Z1969 37),Z2823⟩,⟨⟨(R u78 Z288 78),Z3983,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1171 85),(R Z2167 u122 122),(R u121 Z3138 121)⟩,⟨⟨Z509,(R Z4074 u32 32),Z509,Z509⟩,(R u92 (R Z1442 u91 91) 92),(R u78 Z2362 78),Z3394⟩,⟨⟨(R u79 Z773 79),(R Z4157 u60 60),(R u79 Z773 79),(R u79 Z773 79)⟩,(R Z1735 u50 50),Z2594,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1050 21),Z2011,Z2865⟩,⟨⟨Z359,Z4004,Z359,Z359⟩,Z1225,Z2217,(R Z3209 u122 122)⟩,⟨⟨(R u79 Z556 79),Z4095,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1500,Z2390,Z3445⟩,⟨(R u79 Z812 79),Z1788,Z2645,Z3663⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3885,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1081 21),(R Z2058 u100 100),(R u57 Z2925 57)⟩,⟨⟨Z429,(R Z4022 u100 100),Z429,Z429⟩,Z1294,(R Z2270 u100 100),(R u128 Z3295 128)⟩,⟨⟨(R u92 Z610 92),(R Z4113 u100 100),(R u92 Z610 92),(R u92 Z610 92)⟩,(R u78 Z1546 78),(R u79 Z2426 79),Z3509⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1844 u44 44),Z2691,Z3719⟩⟩,⟨⟨⟨Z158,(R Z3925 u32 32),Z158,Z158⟩,(R u21 Z1133 21),Z2112,(R u121 Z3026 121)⟩,⟨⟨Z479,Z4041,Z479,Z479⟩,(R u27 Z1358 27),(R u101 Z2320 101),Z3317⟩,⟨⟨(R u78 Z707 78),Z4131,(R u78 Z707 78),(R u78 Z707 78)⟩,(R u128 (R u92 Z1645 92) 128),Z2466,Z3564⟩,⟨(R u27 Z941 27),(R u37 Z1911 37),(R Z2778 u50 50),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1013 u28 28),(R u37 Z1974 37),Z2837⟩,⟨⟨(R Z296 u69 69),Z3989,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1189,Z2185,Z3155⟩,⟨⟨(R u27 Z520 27),(R Z4078 u32 32),(R u27 Z520 27),(R u27 Z520 27)⟩,Z1447,(R u78 Z2368 78),Z3410⟩,⟨⟨Z777,(R Z4162 u60 60),Z777,Z777⟩,(R u114 Z1757 114),(R Z2615 u59 59),Z3641⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),Z2020,(R Z2881 u64 64)⟩,⟨⟨Z389,Z4009,Z389,Z389⟩,Z1230,Z2221,Z3231⟩,⟨⟨Z567,Z4099,Z567,Z567⟩,(R (R Z1524 u14 14) u32 32),(R Z2406 u15 15),Z3470⟩,⟨(R u78 Z816 78),Z1810,Z2654,Z3670⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3903 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),Z2064,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z443 65),Z4027,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1311 u28 28) u58 58),(R Z2275 u100 100),(R u128 Z3300 128)⟩,⟨⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z4118,(R (R (R Z639 u5 5) u14 14) u15 15),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,(R u27 Z1571 27),Z2435,Z3515⟩,⟨Z897,(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37),Z3735⟩⟩,⟨⟨⟨Z172,Z3929,Z172,Z172⟩,(R u21 Z1143 21),Z2135,(R u121 Z3037 121)⟩,⟨⟨(R u78 Z486 78),Z4046,(R u78 Z486 78),(R u78 Z486 78)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2330,Z3322⟩,⟨⟨(R u78 Z720 78),Z4136,(R u78 Z720 78),(R u78 Z720 78)⟩,(R u37 (R u1 Z1666 1) 37),Z2483,Z3570⟩,⟨Z946,(R u101 Z1933 101),Z2795,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,Z972,(R u101 Z1938 101),Z2803⟩,⟨⟨(R Z191 u100 100),Z3935,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1158 85),Z2145,Z3105⟩,⟨⟨(R u78 Z496 78),(R Z4066 u32 32),(R u78 Z496 78),(R u78 Z496 78)⟩,(R u92 Z1435 92),Z2343,Z3331⟩,⟨⟨(R u79 Z755 79),Z4148,(R u79 Z755 79),(R u79 Z755 79)⟩,(R u101 (R u65 Z1698 65) 101),(R u114 Z2583 114),Z3578⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u92 Z1026 92),(R u101 Z1988 101),Z2851⟩,⟨⟨(R u79 Z334 79),Z3995,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1214,(R (R Z2195 u44 44) u59 59),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R Z534 u15 15),Z4083,(R Z534 u15 15),(R Z534 u15 15)⟩,(R u85 Z1475 85),(R u78 Z2375 78),Z3432⟩,⟨⟨(R u79 (R u78 Z805 78) 79),Z4167,(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,Z1771,Z2630,Z3652⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1069 85),Z2029,(R u128 Z2887 128)⟩,⟨⟨Z404,Z4014,Z404,Z404⟩,(R u57 (R u27 Z1248 27) 57),Z2255,(R u128 Z3239 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4104 u100 100),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R u78 Z1536 78),Z2414,Z3488⟩,⟨Z823,Z1822,(R u114 Z2677 114),Z3708⟩⟩,⟨⟨⟨Z149,(R Z3915 u60 60),Z149,Z149⟩,(R u85 Z1110 85),(R u57 Z2080 57),(R u121 Z2939 121)⟩,⟨⟨Z459,Z4033,Z459,Z459⟩,(R u92 Z1316 92),Z2299,(R u128 Z3306 128)⟩,⟨⟨(R u79 (R u78 Z648 78) 79),Z4123,(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,(R u79 Z1595 79),(R (R Z2456 u44 44) u64 64),Z3524⟩,⟨(R u114 Z924 114),(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3811,(R u65 Z21 65),(R u65 Z21 65)⟩,Z989,Z1958,Z2813⟩,⟨⟨(R u78 Z284 78),Z3939,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1168 85),Z2158,(R u57 Z3117 57)⟩,⟨⟨(R u78 Z503 78),(R Z4070 u32 32),(R u78 Z503 78),(R u78 Z503 78)⟩,(R u92 Z1439 92),Z2356,Z3339⟩,⟨⟨(R u79 Z767 79),Z4153,(R u79 Z767 79),(R u79 Z767 79)⟩,Z1723,(R (R u114 Z2591 114) u122 122),Z3602⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u92 Z1035 92),(R u101 Z1998 101),Z2858⟩,⟨⟨(R u79 Z346 79),Z3999,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1222,Z2207,(R u128 Z3187 128)⟩,⟨⟨(R u79 Z545 79),Z4089,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u85 Z1490 85),Z2385,Z3437⟩,⟨(R u79 Z809 79),Z1775,Z2642,Z3658⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1077 21),Z2047,Z2908⟩,⟨⟨(R u1 Z411 1),(R Z4019 u32 32),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u121 Z1280 121),Z2262,Z3263⟩,⟨⟨(R u92 Z601 92),(R Z4110 u100 100),(R u92 Z601 92),(R u92 Z601 92)⟩,(R u78 Z1542 78),(R u79 Z2421 79),Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1840 u44 44),(R u114 Z2684 114),Z3715⟩⟩,⟨⟨⟨Z155,Z3921,Z155,Z155⟩,Z1129,(R u121 Z2102 121),(R u121 Z2943 121)⟩,⟨⟨Z473,(R Z4038 u100 100),Z473,Z473⟩,(R Z1339 u122 122),(R u101 Z2311 101),(R u128 Z3310 128)⟩,⟨⟨(R u78 Z702 78),Z4128,(R u78 Z702 78),(R u78 Z702 78)⟩,(R u92 Z1637 92),(R (R Z2460 u44 44) u64 64),Z3546⟩,⟨(R u114 Z929 114),(R u37 Z1907 37),Z2769,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1001,(R u37 Z1970 37),Z2824⟩,⟨⟨(R u78 Z290 78),Z3984,(R u78 Z290 78),(R u78 Z290 78)⟩,Z1180,(R Z2168 u122 122),(R u121 Z3143 121)⟩,⟨⟨Z512,(R Z4075 u32 32),Z512,Z512⟩,(R u92 (R Z1443 u91 91) 92),(R u78 Z2365 78),Z3395⟩,⟨⟨(R u79 Z774 79),Z4158,(R u79 Z774 79),(R u79 Z774 79)⟩,(R Z1737 u50 50),Z2604,Z3620⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 (R Z1059 u5 5) 21),Z2016,Z2869⟩,⟨⟨Z376,Z4005,Z376,Z376⟩,Z1226,Z2218,Z3211⟩,⟨⟨(R Z562 u91 91),Z4096,(R Z562 u91 91),(R Z562 u91 91)⟩,Z1507,Z2394,Z3447⟩,⟨(R u79 Z813 79),Z1791,Z2646,Z3665⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3886,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u21 Z1082 21),(R Z2060 u100 100),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z434 65),Z4023,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1296,(R Z2271 u100 100),(R u128 Z3296 128)⟩,⟨⟨(R u92 Z611 92),Z4114,(R u92 Z611 92),(R u92 Z611 92)⟩,Z1548,(R u79 Z2427 79),Z3510⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 (R Z1888 u5 5) 37),(R Z2698 u100 100),Z3721⟩⟩,⟨⟨⟨Z159,Z3926,Z159,Z159⟩,(R u21 Z1140 21),Z2117,(R u121 Z3027 121)⟩,⟨⟨(R Z480 u14 14),Z4043,(R Z480 u14 14),(R Z480 u14 14)⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u101 Z2322 101),Z3318⟩,⟨⟨(R u78 Z713 78),Z4132,(R u78 Z713 78),(R u78 Z713 78)⟩,(R u128 (R u92 Z1650 92) 128),Z2472,Z3566⟩,⟨Z943,(R u37 Z1913 37),(R u114 Z2790 114),Z3763⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3826,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1014 u28 28),Z1983,Z2838⟩,⟨⟨(R (R Z321 u5 5) u15 15),Z3991,(R (R Z321 u5 5) u15 15),(R (R Z321 u5 5) u15 15)⟩,Z1195,Z2188,Z3158⟩,⟨⟨Z521,(R Z4079 u100 100),Z521,Z521⟩,(R u21 Z1449 21),(R u78 Z2370 78),Z3412⟩,⟨⟨Z795,Z4163,Z795,Z795⟩,(R u114 Z1758 114),(R Z2616 u59 59),Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),Z2022,Z2882⟩,⟨⟨Z400,Z4010,Z400,Z400⟩,Z1235,Z2222,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z576,Z4100,Z576,Z576⟩,(R (R Z1526 u14 14) u32 32),(R Z2408 u15 15),Z3471⟩,⟨(R u78 Z817 78),Z1811,Z2657,Z3675⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3906 u100 100),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1106 85),(R u57 Z2067 57),(R u121 Z2935 121)⟩,⟨⟨(R u65 Z446 65),Z4028,(R u65 Z446 65),(R u65 Z446 65)⟩,(R (R Z1312 u28 28) u58 58),Z2276,(R u128 Z3301 128)⟩,⟨⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z4119,(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R Z640 u5 5) u14 14) u15 15)⟩,(R (R Z1577 u15 15) u32 32),Z2437,Z3517⟩,⟨(R Z906 u50 50),(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z3737⟩⟩,⟨⟨⟨Z173,Z3930,Z173,Z173⟩,(R u21 Z1144 21),(R (R Z2138 u44 44) u58 58),(R u121 Z3039 121)⟩,⟨⟨Z489,(R Z4047 u60 60),Z489,Z489⟩,(R (R u27 Z1367 27) u59 59),Z2332,Z3323⟩,⟨⟨(R u78 Z721 78),Z4137,(R u78 Z721 78),(R u78 Z721 78)⟩,(R u37 (R u1 Z1672 1) 37),Z2488,Z3572⟩,⟨(R u27 Z954 27),(R u101 Z1934 101),(R u114 Z2796 114),Z3774⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
