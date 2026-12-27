import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2613987 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 116558433779736) (lf 57349) (lf 57349)) (lf 15503515783) (lf 14295867589) (lf 13429788191944845393964)) (node (node (lf 10268844169) (lf 116560312827956) (lf 10268844169) (lf 10268844169)) (lf 12819226791) (lf 7449731087) (lf 141304224768237)) (node (node (lf 117110136316053) (lf 17046683755) (lf 117110136316053) (lf 117110136316053)) (lf 104465954128022) (lf 2040033) (lf 3424537)) (node (lf 10551960982613844475918) (lf 139101174472861) (lf 140202833862863) (lf 3490135))) (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (lf 6789194545579406164104) (lf 127007486173319) (lf 1076488969238724782)) (node (node (lf 113261375774854) (lf 15772155968) (lf 113261375774854) (lf 113261375774854)) (lf 4362477609) (lf 14027448465) (lf 141304358985919)) (node (lf 5838659603) (lf 136902151184565) (lf 53332555816989) (lf 3424553)) (node (lf 53328528744465) (lf 8523341871) (lf 17248821457) (lf 3506535))) (node (node (node (lf 1006706695) (lf 14227767331) (lf 1006706695) (lf 1006706695)) (lf 1053944579064430754) (lf 1679555) (lf 1007667)) (node (node (lf 10403111059) (lf 17046683715) (lf 10403111059) (lf 10403111059)) (lf 1482931) (lf 1531274456545771588) (lf 141304224555201)) (node (lf 1261025489527668744) (lf 16845856923) (lf 121510733455517) (lf 3178813)) (node (lf 1351843) (lf 1441187619047604256) (lf 131407277777063) (lf 3449251))) (node (node (node (lf 13745036271621) (lf 98967321215016) (lf 13745036271621) (lf 13745036271621)) (lf 15906218149) (lf 7315496973) (lf 8523833435)) (node (node (lf 46730922074117) (lf 139652339056726) (lf 46730922074117) (lf 46730922074117)) (lf 103916265447573) (lf 14967038151) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 68723570810909) (lf 69825498701915) (lf 3342663)) (node (lf 12148121765) (lf 9445602264933327044768) (lf 15638257833) (lf 9663963152)))) (node (node (node (node (lf 1106053) (lf 10201423896) (lf 1106053) (lf 1106053)) (lf 26940786647049) (lf 56630687948871) (lf 139104127393965)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 16040452239) (lf 14027448463) (lf 141304224653501)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (lf 12953526453) (lf 1117015867253227672) (lf 3244315)) (node (lf 6509830173) (lf 139100905906333) (lf 1144037465621479638) (lf 3318163))) (node (node (node (lf 2483200005) (lf 16644276252) (lf 2483200005) (lf 2483200005)) (lf 8560118009301034123400) (lf 13356277897) (lf 7449747505)) (node (node (lf 82209907429036952849055752) (lf 14227767363) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318524493969) (lf 5839167571) (lf 1153061709118554302)) (node (lf 14429659287) (lf 136902151184553) (lf 68725987057749) (lf 3162411)) (node (lf 106113677893785) (lf 17114341567) (lf 15906660517) (lf 3285391))) (node (node (node (lf 2617434119) (lf 15033172003) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 1794243) (lf 2056419)) (node (node (lf 7748434236364146507923) (lf 126458065109076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1466515) (lf 14295916741) (lf 1157564759124213952)) (node (lf 1946378259) (lf 35738222026781) (lf 139103322218701) (lf 3408193)) (node (lf 1351717) (lf 141300197744829) (lf 1071984270166999238) (lf 3416479))) (node (node (node (lf 9740061023700435124228) (lf 116559507521576) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1433647) (lf 15906480325) (lf 16980598971)) (node (node (lf 46732801187861) (lf 16644833376) (lf 46732801187861) (lf 46732801187861)) (lf 846777897163571348) (lf 1761493) (lf 3383707)) (node (lf 8117414157133615939732) (lf 95509714816837451367415836) (lf 6510338135) (lf 3293515)) (node (lf 1368103) (lf 680003) (lf 16712016041) (lf 123154966773776)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (lf 89464347790445215167578120) (lf 12027736546106338197510) (lf 7449927759)) (node (node (lf 112710479126669) (lf 139650057355316) (lf 112710479126669) (lf 112710479126669)) (lf 3288719401) (lf 16040845519) (lf 1153060609606779068)) (node (lf 7822230218758660702340) (lf 12953526441) (lf 6241869851) (lf 3359007)) (node (lf 4362346513) (lf 9298010295745849426076) (lf 53332555735073) (lf 3473761))) (node (node (node (lf 11074084997) (lf 11275624488) (lf 11074084997) (lf 11074084997)) (lf 10994736881380318609442) (lf 15637995657) (lf 7047094321)) (node (node (lf 7674638256168252850312) (lf 15033172035) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 5839151123) (lf 141304359002361)) (node (lf 1253401) (lf 4228358203) (lf 68725987057693) (lf 3326251)) (node (lf 123708011454617) (lf 1144019871287689390) (lf 127558517031076) (lf 3457393))) (node (node (node (lf 11208302727) (lf 1925155) (lf 11208302727) (lf 11208302727)) (lf 7315365933) (lf 5436448837) (lf 1859763)) (node (node (lf 46730922074131) (lf 138552693194836) (lf 46730922074131) (lf 46730922074131)) (lf 1387141674136125476) (lf 14295802005) (lf 3187075)) (node (lf 120409073885339) (lf 35738221977645) (lf 139103053717661) (lf 3522881)) (node (lf 10773096719422698307588) (lf 106115557105825) (lf 1071983720075411622) (lf 3359103))) (node (node (node (lf 10268778631) (lf 11275165736) (lf 10268778631) (lf 10268778631)) (lf 7449485359) (lf 8707854109071898083468) (lf 9372081034554964132026)) (node (node (lf 99516071190675) (lf 15772467302) (lf 99516071190675) (lf 99516071190675)) (lf 12416606375) (lf 15101255833) (lf 3326221)) (node (lf 4228128791) (lf 103916399665309) (lf 69825364451415) (lf 3391829)) (node (lf 11745435815) (lf 1728707) (lf 1007723) (lf 85772107743256)))) (node (node (node (node (lf 1597587) (lf 98966515908636) (lf 1597587) (lf 1597587)) (lf 128104447402149) (lf 15503909063) (lf 140203773452495)) (node (node (lf 3154255887) (lf 117660629778496) (lf 3154255887) (lf 3154255887)) (lf 26941055115281) (lf 6510223439) (lf 1720444884832075870)) (node (lf 47830433718291) (lf 16711622825) (lf 14698569883) (lf 3309861)) (node (lf 53328528777241) (lf 4362592303) (lf 12986944728738600452128) (lf 3228003))) (node (node (node (lf 13221666949) (lf 12886237248) (lf 13221666949) (lf 13221666949)) (lf 1925293) (lf 1908873) (lf 1657385142991847472)) (node (node (lf 5570224147) (lf 2031683) (lf 5570224147) (lf 5570224147)) (lf 1466419) (lf 14430134419) (lf 141304358969537)) (node (lf 10330320810210796666888) (lf 12685107355) (lf 105181121531399715726917660) (lf 3424565)) (node (lf 303139) (lf 11806208975238779502624) (lf 13208364209916567371846) (lf 3359091))) (node (node (node (lf 13356032135) (lf 16912449571) (lf 13356032135) (lf 13356032135)) (lf 11879686285) (lf 6241755205) (lf 2056315)) (node (node (lf 15944596496389) (lf 14362173526) (lf 15944596496389) (lf 15944596496389)) (lf 1387141674136010772) (lf 1540282755446358038) (lf 3293443)) (node (lf 33537050976269) (lf 68723839311917) (lf 9298167940976811344028) (lf 3293509)) (node (lf 11611218085) (lf 7121298999747529801888) (lf 1908967) (lf 3506559))) (node (node (node (lf 9731907717) (lf 139649252048936) (lf 9731907717) (lf 9731907717)) (lf 11879702695) (lf 5436465167) (lf 1711436586065690716)) (node (node (lf 86321931657349) (lf 2031723) (lf 86321931657349) (lf 86321931657349)) (lf 12819259543) (lf 1843413) (lf 3522835)) (node (lf 6375530511) (lf 106115557138589) (lf 8523604055) (lf 3359063)) (node (lf 15503532199) (lf 1679557) (lf 2056427) (lf 98966247473176))))) (node (node (node (node (node (lf 286725) (lf 117657945423896) (lf 286725) (lf 286725)) (lf 8486285992611741450374) (lf 13758931077) (lf 16980484301)) (node (node (lf 11342585993) (lf 117659824472116) (lf 11342585993) (lf 11342585993)) (lf 11745419407) (lf 100949364644900102929432590) (lf 141304224768221)) (node (node (lf 99516339626117) (lf 17047576702) (lf 99516339626117) (lf 99516339626117)) (lf 101167016493206) (lf 1843353) (lf 3473689)) (node (lf 1318945) (lf 103915996946589) (lf 140202699612375) (lf 3539287))) (node (node (node (lf 2483101701) (lf 123155772080156) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123428) (lf 127008023044231) (lf 1144045712696787118)) (node (node (lf 44531361898505) (lf 16644571200) (lf 44531361898505) (lf 44531361898505)) (lf 3288670225) (lf 15101206733) (lf 141304358887615)) (node (lf 5838659591) (lf 101716973658265) (lf 68725718605909) (lf 3457321)) (node (lf 53330676293657) (lf 12953575611) (lf 9445746397716005126304) (lf 3178861))) (node (node (node (lf 1543577607) (lf 14228414548) (lf 1543577607) (lf 1543577607)) (lf 1417261) (lf 1794253) (lf 811091)) (node (node (lf 12013723795) (lf 17047249022) (lf 12013723795) (lf 12013723795)) (lf 12550840499) (lf 1531274456545771540) (lf 141303956119745)) (node (lf 84122774184073) (lf 9224227824150620029082) (lf 139103053766813) (lf 3277117)) (node (lf 1368227) (lf 1441187618913386528) (lf 128108608413863) (lf 3187075))) (node (node (node (lf 22541666164741) (lf 105564391079976) (lf 22541666164741) (lf 22541666164741)) (lf 15906349229) (lf 14832771277) (lf 8523833403)) (node (node (lf 46732801155093) (lf 126458870415456) (lf 46732801155093) (lf 46732801155093)) (lf 101716973625493) (lf 14967038103) (lf 3482023)) (node (lf 85837127663781805736230924) (lf 68723570745373) (lf 6510338139) (lf 3162443)) (node (lf 11611185285) (lf 9445602263833815416992) (lf 2040041) (lf 98965710602256)))) (node (node (node (node (lf 1204357) (lf 15771828248) (lf 1204357) (lf 1204357)) (lf 57727112224777) (lf 56630151012359) (lf 1135037413930401964)) (node (node (lf 95117487743109) (lf 15772057652) (lf 95117487743109) (lf 95117487743109)) (lf 1450033) (lf 14966972615) (lf 139104127525053)) (node (lf 6641530511650192507012) (lf 12416622761) (lf 1794139) (lf 3326235)) (node (lf 2214797329) (lf 7084401006900703232156) (lf 1144037465621446862) (lf 3375457))) (node (node (node (lf 4630683653) (lf 138548935098396) (lf 4630683653) (lf 4630683653)) (lf 8560118009301034107016) (lf 1712327) (lf 7315726417)) (node (node (lf 6493974569610265067656) (lf 14228676692) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 106114751783057) (lf 6107603027) (lf 1153061709118423230)) (node (lf 14429642899) (lf 136902151184537) (lf 53332555767837) (lf 3244331)) (node (lf 106113677893777) (lf 140200686117039) (lf 15906709669) (lf 3375473))) (node (node (node (lf 4764917767) (lf 15033720928) (lf 4764917767) (lf 4764917767)) (lf 7315267629) (lf 1925339) (lf 2056403)) (node (node (lf 1220629) (lf 14227955796) (lf 1220629) (lf 1220629)) (lf 1482805) (lf 14295916693) (lf 1157564758855778496)) (node (lf 3959660571) (lf 68723839311931) (lf 139103322218653) (lf 3440961)) (node (lf 29140078370853) (lf 141300197744817) (lf 1071984270166999206) (lf 3441021))) (node (node (node (lf 92918464454791) (lf 117659019165736) (lf 92918464454791) (lf 92918464454791)) (lf 3288719399) (lf 15906611405) (lf 17114816731)) (node (node (lf 46732801122309) (lf 138553498501216) (lf 46732801122309) (lf 46732801122309)) (lf 828761849185206420) (lf 16711868629) (lf 3178761)) (node (lf 8117414157133615939724) (lf 106115557187765) (lf 69825498701903) (lf 3342667)) (node (lf 56628003282983) (lf 811075) (lf 893035) (lf 126453501706256)))) (node (node (node (node (lf 1335431) (lf 10469269532) (lf 1335431) (lf 1335431)) (lf 10920940888539839889416) (lf 14430101703) (lf 7449927727)) (node (node (lf 112711552966797) (lf 12885450816) (lf 112711552966797) (lf 112711552966797)) (lf 35737416622097) (lf 14966972559) (lf 1139548160517701820)) (node (lf 7822230220957885309060) (lf 12953526425) (lf 6376087635) (lf 3522847)) (node (lf 6509830161) (lf 1564735) (lf 1585320401457348688) (lf 3490145))) (node (node (node (lf 13221568645) (lf 12080021539) (lf 13221568645) (lf 13221568645)) (lf 1433773) (lf 1613961) (lf 1657385143260479568)) (node (node (lf 7674638256168252833928) (lf 15033983072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751733905) (lf 14698586323) (lf 141304359002337)) (node (lf 18143619768341) (lf 4094124059) (lf 68725718556749) (lf 3277107)) (node (lf 123708011454609) (lf 1581121) (lf 129757540286628) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 7315234829) (lf 6241787981) (lf 1728691)) (node (node (lf 29139004465171) (lf 139652204838996) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674136125460) (lf 990909030104334484) (lf 3227907)) (node (lf 119859250946194) (lf 35738221977629) (lf 139103053652125) (lf 3547567)) (node (lf 10773132750418740527108) (lf 141300197728433) (lf 1908841) (lf 3383707))) (node (node (node (lf 11342520455) (lf 15771959336) (lf 11342520455) (lf 11342520455)) (lf 4228243495) (lf 1695823) (lf 2072701)) (node (node (lf 99516339626131) (lf 16644882534) (lf 99516339626131) (lf 99516339626131)) (lf 12819308711) (lf 2040023) (lf 3326223)) (node (lf 4228079639) (lf 139100906021045) (lf 6376087639) (lf 3424597)) (node (lf 96218610196615) (lf 1859779) (lf 1941739) (lf 10200834072)))) (node (node (node (node (lf 873787397950718084) (lf 105563585773596) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824393) (lf 14430036103) (lf 140203773452463)) (node (node (lf 9961593105863934074886) (lf 123158187999296) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 3288703017) (lf 6510223437) (lf 1720444884832075838)) (node (lf 1677910023) (lf 16711622809) (lf 1810525) (lf 3309863)) (node (lf 53328528777233) (lf 69823350956079) (lf 1585320401457250336) (lf 3359079))) (node (node (node (lf 13221798021) (lf 548899) (lf 13221798021) (lf 13221798021)) (lf 1532079) (lf 1044949476048404616) (lf 1657384043480219696)) (node (node (lf 82814444134824463330082835) (lf 2031811) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 3959857203) (lf 14698569875) (lf 141304358772929)) (node (lf 1261025489527685140) (lf 16845873339) (lf 105181121517887267174711324) (lf 3473717)) (node (lf 319523) (lf 1441187619047702576) (lf 13208364209916567371814) (lf 3391859))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 15906250925) (lf 7315497029) (lf 8523849851)) (node (node (lf 29139004497941) (lf 15772336214) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740197) (lf 1540278906820018198) (lf 3326211)) (node (lf 51129237020685) (lf 68723839311901) (lf 9298167940976408625308) (lf 3342661)) (node (lf 99517145063557) (lf 9445602264933595545776) (lf 15638257833) (lf 3539327))) (node (node (node (lf 92919001325701) (lf 105565196386356) (lf 92919001325701) (lf 92919001325701)) (lf 12819243183) (lf 6375989319) (lf 1711436586065690684)) (node (node (lf 99516339658901) (lf 2031851) (lf 99516339658901) (lf 99516339658901)) (lf 12013854871) (lf 2040021) (lf 3277077)) (node (lf 6375858199) (lf 139101174472885) (lf 8523604047) (lf 3408215)) (node (lf 11745419399) (lf 13758931077) (lf 1941613) (lf 105563317338136))))) (node (node (node (node (node (lf 286727) (lf 123155503644696) (lf 286727) (lf 286727)) (lf 1384489) (lf 14295801989) (lf 16980484269)) (node (node (lf 11342651529) (lf 123157382692916) (lf 11342651529) (lf 11342651529)) (lf 16040452263) (lf 14966989007) (lf 141304224768189)) (node (node (lf 117108525670533) (lf 16913465468) (lf 117108525670533) (lf 117108525670533)) (lf 104465954029718) (lf 16711950489) (lf 3490073)) (node (lf 2214830105) (lf 139100905971885) (lf 140202699579599) (lf 3178845))) (node (node (node (lf 4630585349) (lf 126454307012636) (lf 4630585349) (lf 4630585349)) (lf 8560081976655523119240) (lf 8486466157489704943750) (lf 7449976913)) (node (node (lf 26939175837705) (lf 138551351017536) (lf 26939175837705) (lf 26939175837705)) (lf 4362477585) (lf 14027432081) (lf 140204578824383)) (node (lf 10268893331) (lf 136901614280873) (lf 51133398294557) (lf 3506473)) (node (lf 53330676293649) (lf 140200686117051) (lf 13060772241828601151522) (lf 3309933))) (node (node (node (lf 2617319431) (lf 14362001443) (lf 2617319431) (lf 2617319431)) (lf 3288703013) (lf 1695939) (lf 679987)) (node (node (lf 14161207443) (lf 117661971955796) (lf 14161207443) (lf 14161207443)) (lf 12148170899) (lf 1531270608053633044) (lf 1157564759124410592)) (node (lf 10268893333) (lf 1548349) (lf 139103322218709) (lf 3350935)) (node (lf 1466531) (lf 106115691421873) (lf 127008828350631) (lf 3375485))) (node (node (node (lf 22541666230281) (lf 11274838056) (lf 22541666230281) (lf 22541666230281)) (lf 15906218125) (lf 15906513101) (lf 17114833147)) (node (node (lf 29139004465157) (lf 15033262176) (lf 29139004465157) (lf 29139004465157)) (lf 103915996881045) (lf 14430036119) (lf 3514795)) (node (lf 88521223348365) (lf 95507501207548606221221916) (lf 53332690001999) (lf 3244363)) (node (lf 12148056197) (lf 565315) (lf 16712016041) (lf 116557896908816)))) (node (node (node (node (lf 1335429) (lf 16644243480) (lf 1335429) (lf 1335429)) (lf 10920688686960707141640) (lf 56630687883271) (lf 1957999)) (node (node (lf 112709673787525) (lf 16644472884) (lf 112709673787525) (lf 112709673787525)) (lf 35737416622121) (lf 16040714439) (lf 1153060609606910172)) (node (lf 7822122132367603810436) (lf 12416622745) (lf 6376104027) (lf 3490077)) (node (lf 4362346521) (lf 9298023808194401697964) (lf 1843297) (lf 3408225))) (node (node (node (lf 4630814725) (lf 139648446742556) (lf 4630814725) (lf 4630814725)) (lf 385069) (lf 1908935) (lf 7315726385)) (node (node (lf 7674566190327676371080) (lf 14362001475) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 5704933395) (lf 1153061708313116862)) (node (lf 14429642887) (lf 136901614182553) (lf 68725987057741) (lf 3260715)) (node (lf 123708011454621) (lf 17114325179) (lf 129757943185604) (lf 3408241))) (node (node (node (lf 4765048839) (lf 15435874339) (lf 4765048839) (lf 4765048839)) (lf 4094009381) (lf 1053962173398220994) (lf 2056371)) (node (node (lf 15944596496403) (lf 15772319828) (lf 15944596496403) (lf 15944596496403)) (lf 33538661834789) (lf 117112149942421) (lf 1157563659344150720)) (node (lf 10404369013426366930962) (lf 33539064504349) (lf 139103053717709) (lf 3473729)) (node (lf 29139809902597) (lf 141300197744801) (lf 1044962122311188646) (lf 3506557))) (node (node (node (lf 9731907719) (lf 123156577386536) (lf 9731907719) (lf 9731907719)) (lf 4228259887) (lf 14832738445) (lf 17114816699)) (node (node (lf 83418980840616371454885892) (lf 139653010145376) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 846776247694688404) (lf 1843415) (lf 3326217)) (node (lf 8117414155484147122316) (lf 106115557187741) (lf 6510338127) (lf 3359055)) (node (lf 56627600613383) (lf 1614019) (lf 909419) (lf 16644177936)))) (node (node (node (node (lf 1597575) (lf 10940022812) (lf 1597575) (lf 1597575)) (lf 10920940892388331929608) (lf 15503843527) (lf 8523735119)) (node (node (lf 918828891648401540) (lf 13087801408) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477615) (lf 16040714383) (lf 1153060608667254972)) (node (lf 1237015) (lf 16711688377) (lf 6376087579) (lf 3178789)) (node (lf 6510092321) (lf 4362592315) (lf 12986944728738600452128) (lf 3514795))) (node (node (node (lf 11074117765) (lf 12080930868) (lf 11074117765) (lf 11074117765)) (lf 1417379) (lf 1908945) (lf 1657385143260479536)) (node (node (lf 1204243) (lf 15435874371) (lf 1204243) (lf 1204243)) (lf 864788446912544936) (lf 14295916691) (lf 141304359002305)) (node (lf 13745439023113) (lf 4228341787) (lf 51132995575837) (lf 3375413)) (node (lf 1008894837687255184) (lf 35738356260913) (lf 129757942939812) (lf 3506545))) (node (node (node (lf 11208417415) (lf 2031651) (lf 11208417415) (lf 11208417415)) (lf 11879686309) (lf 7315529805) (lf 137454121795762)) (node (node (lf 46731190509587) (lf 123159664394326) (lf 46731190509587) (lf 46731190509587)) (lf 1387137825643986964) (lf 1761367) (lf 3252619)) (node (lf 1286173) (lf 68723839311925) (lf 9298167940976811344076) (lf 3178821)) (node (lf 99517413531813) (lf 141300197695665) (lf 7047274537) (lf 3408255))) (node (node (node (lf 84122371432581) (lf 16644374568) (lf 84122371432581) (lf 84122371432581)) (lf 7449600047) (lf 5436465223) (lf 68727732019261)) (node (node (lf 117108525670547) (lf 138553901154406) (lf 117108525670547) (lf 117108525670547)) (lf 12416508055) (lf 1761433) (lf 3457297)) (node (lf 6375858203) (lf 139100906021021) (lf 69825364418639) (lf 3490133)) (node (lf 127005338443943) (lf 1613893) (lf 1958123) (lf 10939990040)))) (node (node (node (node (lf 1089541) (lf 10469531676) (lf 1089541) (lf 1089541)) (lf 128104984289445) (lf 15503777927) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 126456722931776) (lf 113809185431687) (lf 113809185431687)) (lf 4362477613) (lf 6510223377) (lf 1720444884831944766)) (node (lf 5838675991) (lf 106115288703145) (lf 53332555817045) (lf 3375401)) (node (lf 53330676293661) (lf 8523358271) (lf 1585320401323032608) (lf 3408231))) (node (node (node (lf 7231862348606289805445) (lf 1597475) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925295) (lf 12175328519692063703106) (lf 1007715)) (node (node (lf 10134659219) (lf 16912449603) (lf 10134659219) (lf 10134659219)) (lf 3557187603) (lf 8043744303020015894674) (lf 141304224751841)) (node (lf 1261021641035644936) (lf 16845889723) (lf 139103322218715) (lf 3506485)) (node (lf 417827) (lf 1441187619047702560) (lf 13208337187768711561254) (lf 3506547))) (node (node (node (lf 13745036271623) (lf 17046683683) (lf 13745036271623) (lf 13745036271623)) (lf 12684992677) (lf 5167947789) (lf 8389615707)) (node (node (lf 46731190542357) (lf 16644751446) (lf 46731190542357) (lf 46731190542357)) (lf 103915996995733) (lf 1540282755446259734) (lf 3350935)) (node (lf 51131384569877) (lf 33538661785629) (lf 1826911) (lf 3227975)) (node (lf 12148088997) (lf 9445602264933595545760) (lf 16712016103) (lf 83572547584016))) (node (node (node (lf 10268778629) (lf 12080144436) (lf 10268778629) (lf 10268778629)) (lf 11879702671) (lf 7449731143) (lf 1711436586065559612)) (node (node (lf 117108525703317) (lf 16912449643) (lf 117108525703317) (lf 117108525703317)) (lf 12819161239) (lf 1745049) (lf 3375385)) (node (lf 10551960982613844508694) (lf 106115557073053) (lf 140202833862875) (lf 3424599)) (node (lf 15503581351) (lf 1745093) (lf 8389501005) (lf 10201096216))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 126454038577176) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 22542605918217) (lf 1630279) (lf 15906480301)) (node (node (lf 9887797121270329483268) (lf 126455917625396) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 16040583343) (lf 16040730831) (lf 141304224653533)) (node (node (lf 117110136348821) (lf 17047683198) (lf 117110136348821) (lf 117110136348821)) (lf 104465551376534) (lf 2039961) (lf 3522841)) (node (lf 4362346525) (lf 139100905971869) (lf 1008928926708973774) (lf 3277149))) (node (node (node (lf 2483134469) (lf 10469859356) (lf 2483134469) (lf 2483134469)) (lf 8560118005452542083208) (lf 1630405) (lf 7449944145)) (node (node (lf 82209907429036952849072136) (lf 139650862661696) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 106114751783081) (lf 1728595) (lf 1153061709118554334)) (node (lf 10268893319) (lf 106115288604825) (lf 53332555767885) (lf 3522857)) (node (lf 88521223381137) (lf 12953575599) (lf 1892579) (lf 3342701))) (node (node (node (lf 1543626759) (lf 14362632278) (lf 1543626759) (lf 1543626759)) (lf 4094042157) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 14161240211) (lf 123159530176596) (lf 14161240211) (lf 14161240211)) (lf 1532083) (lf 1531274456545656852) (lf 1157564759124410560)) (node (lf 6789122479188201341064) (lf 35738222026805) (lf 123709890928797) (lf 3375425)) (node (lf 1859747) (lf 106115691421857) (lf 131407143297191) (lf 3391869))) (node (node (node (lf 9739988966106397196292) (lf 13087604776) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 8707709976289488437388) (lf 14832738501) (lf 16980599003)) (node (node (lf 46731190509573) (lf 15772418144) (lf 46731190509573) (lf 46731190509573)) (lf 846777897163571364) (lf 999917328870719638) (lf 3547567)) (node (lf 8117288054694580748428) (lf 95509714830349899919622172) (lf 69825498701911) (lf 3260747)) (node (lf 6641602578041397330052) (lf 581699) (lf 1908905) (lf 117657408552976)))) (node (node (node (node (lf 1597573) (lf 138548666662936) (lf 1597573) (lf 1597573)) (lf 10920940892388331929636) (lf 12027664488512300269574) (lf 8523735143)) (node (node (lf 95118293082253) (lf 138550545711156) (lf 95118293082253) (lf 95118293082253)) (lf 26941189333009) (lf 13893165199) (lf 1153060609606910140)) (node (lf 7822230220957885309074) (lf 16711622837) (lf 6241869907) (lf 3522845)) (node (lf 6509830169) (lf 9298023808194401632412) (lf 53332690051153) (lf 3440993))) (node (node (node (lf 10000343173) (lf 11274616867) (lf 10000343173) (lf 10000343173)) (lf 876603) (lf 1630345) (lf 7315529777)) (node (node (lf 7674638247921714299016) (lf 14362894422) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 6107619411) (lf 1148555359906676926)) (node (lf 963853893275631750) (lf 9150449853405299277976) (lf 53332555702301) (lf 3309867)) (node (lf 106113677861009) (lf 17114325167) (lf 129757943185572) (lf 3441009))) (node (node (node (lf 10134560903) (lf 876579) (lf 10134560903) (lf 10134560903)) (lf 3020201997) (lf 1679437) (lf 1859795)) (node (node (lf 29138736029715) (lf 16644735060) (lf 29138736029715) (lf 29138736029715)) (lf 33538661720085) (lf 14832803989) (lf 3162371)) (node (lf 102814874558611) (lf 68723570860085) (lf 121510330736797) (lf 3506497)) (node (lf 29140078338053) (lf 106115557171361) (lf 1071984270166769830) (lf 3539325))) (node (node (node (lf 92919001325703) (lf 126455112319016) (lf 92919001325703) (lf 92919001325703)) (lf 3288719375) (lf 15906480269) (lf 16846119099)) (node (node (lf 86321931657363) (lf 15435915366) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163456660) (lf 16711950551) (lf 3178765)) (node (lf 8117414157133615890572) (lf 139101174472891) (lf 8523620447) (lf 3375445)) (node (lf 10847144907794593103878) (lf 1630403) (lf 876643) (lf 138548129792016)))) (node (node (node (node (lf 1335443) (lf 92369446043676) (lf 1335443) (lf 1335443)) (lf 10920940892388331913224) (lf 13893165191) (lf 8523735087)) (node (node (lf 918828892453707908) (lf 116561118134336) (lf 918828892453707908) (lf 918828892453707908)) (lf 35737416605737) (lf 1712209) (lf 2089087)) (node (lf 1677910035) (lf 12416524441) (lf 14967087323) (lf 3227941)) (node (lf 35736342732825) (lf 69823350956091) (lf 1585320401457348640) (lf 3539297))) (node (node (node (lf 11074183301) (lf 12885426211) (lf 11074183301) (lf 11074183301)) (lf 1532077) (lf 1712265) (lf 1657385143260282928)) (node (node (lf 1812127763) (lf 1925315) (lf 1812127763) (lf 1812127763)) (lf 797232803100295312) (lf 14698602707) (lf 141304358969569)) (node (lf 18143619751945) (lf 12819341499) (lf 68725718556701) (lf 3391797)) (node (lf 1335331) (lf 35738356260897) (lf 1892455) (lf 3539313))) (node (node (node (lf 13355901063) (lf 2031779) (lf 13355901063) (lf 13355901063)) (lf 12685025453) (lf 5436448781) (lf 140754200363192)) (node (node (lf 46732801122323) (lf 126458199326806) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 1540282755446358086) (lf 3260675)) (node (lf 51129237069845) (lf 35738221912093) (lf 8265136760400524181660) (lf 3227973)) (node (lf 95119098552453) (lf 141300197695649) (lf 16712016103) (lf 3441023))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (lf 7449468943) (lf 7449747535) (lf 68726792364093)) (node (node (lf 117110136283283) (lf 139653412798566) (lf 117110136283283) (lf 117110136283283)) (lf 12819259559) (lf 16711868569) (lf 3522833)) (node (lf 4228046863) (lf 106115557138605) (lf 6376054863) (lf 3539285)) (node (lf 11342766215) (lf 1459208065340948484) (lf 1925347) (lf 92369177608216)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (lf 101716168319113) (lf 127008023109831) (lf 1144045712696983758)) (node (node (lf 113811198713999) (lf 12885778496) (lf 113811198713999) (lf 113811198713999)) (lf 35737416572945) (lf 15101206735) (lf 1720444884026638398)) (node (lf 47830433718279) (lf 106115288703129) (lf 68725987057755) (lf 3408169)) (node (lf 35736342700049) (lf 8523341883) (lf 15101321437) (lf 3457383))) (node (node (node (lf 1105927) (lf 1597603) (lf 1105927) (lf 1105927)) (lf 1532067) (lf 1695949) (lf 1007699)) (node (node (lf 14161191059) (lf 16913031292) (lf 14161191059) (lf 14161191059)) (lf 11289668610479358230546) (lf 1744981) (lf 141304224751809)) (node (lf 1261025489527685128) (lf 12550824091) (lf 139103053766869) (lf 3522869)) (node (lf 811043) (lf 11806208975238779502624) (lf 13208364209916567142438) (lf 3252619))) (node (node (node (lf 22541666164743) (lf 17046986878) (lf 22541666164743) (lf 22541666164743)) (lf 11611185293) (lf 7315628109) (lf 8389615675)) (node (node (lf 29138736029701) (lf 138552827412566) (lf 29138736029701) (lf 29138736029701)) (lf 103916265447589) (lf 14430134471) (lf 3416479)) (node (lf 51131384569869) (lf 68723570810925) (lf 53332690034775) (lf 3293511)) (node (lf 11342749829) (lf 9445602264933595480224) (lf 136904835915945) (lf 85771570872336))) (node (node (node (lf 11342520453) (lf 13087703092) (lf 11342520453) (lf 11342520453)) (lf 16040468655) (lf 7449862223) (lf 1711436585126035516)) (node (node (lf 99516071190661) (lf 16913358972) (lf 99516071190661) (lf 99516071190661)) (lf 104465954128038) (lf 16711852185) (lf 3408153)) (node (lf 10551960982613844508686) (lf 139101174472877) (lf 140202833862871) (lf 3473751)) (node (lf 127005338427527) (lf 1613957) (lf 8389500973) (lf 13087473688))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x242e204856509ad 0x1c04486c7c10f1d 0x14a409d8597121f 0xb04180491181c6) (w 0x245632d869c9227 0x130248bc4a909b1 0x90248cc6790c7e 0x1a721d2c3a50756)) (q (w 0x1de426e491b8c7e 0x4fc48ec6fd0dd2 0x1372490c569123f 0x38c16949238ad2) (w 0xde418f82e8924b 0x249e3e98778863f 0x1e34494c7c90f8d 0x24b62cb86791257))) (q (q (w 0x24be02f8063000d 0x1a6a498c6510b95 0x77417649338c1e 0x5bc19c8152926b) (w 0x249c37e493782ce 0x136249dc4d91273 0x1994346493d8c8a 0x250625484c2927f)) (q (w 0x1f144a1c7d30fa1 0x196c2bc867d0d3a 0xbb410f82e8928b 0xd4c06d82d2843f) (w 0x47449149478c8a 0x228c19688629247 0x2526358893e865b 0x252e35f86bd1135)))) (q (q (q (w 0x252c47586c31149 0x223427d8880929b 0x228c27d8896929f 0x141c27e88ce92a3) (w 0x203427d880092a7 0x23a24abc95312ab 0x256e28389598a06 0x256c40685011009)) (q (w 0x199435a869092bb 0x1de43e9876e92bf 0x258e3e4874892c3 0x2292195c32b0659) (w 0x229a4b2c6b90d62 0x259e4b289090d7e 0xcb4195832710e9 0xcb633286908657))) (q (q (w 0x1f444b4c7d30f15 0x191a4b6c59b12d7 0x228a3dcc6e90f72 0x259c48289070d6a) (w 0x1e7c3d9877e92df 0x25ce3e4877092e3 0x178c40649758f1a 0x25a64b4877892ef)) (q (w 0x10642e6497989ae 0x25f63ca879292f7 0x258c39b497f8e9e 0x1b7c39b82d49303) (w 0x1fec194880c9307 0x1dca4c2c32b0fee 0x18fc34c49878f82 0x262e3e6867c9313))))) (q (q (q (q (w 0x1d1a4c6c6650d1d 0x1acc196498f8fa6 0x264e15682409323 0x21824cac5071119) (w 0x1eaa4cbc8690202 0x40446749998fa6 0x1b94386499b911a 0x1cbc3c487688e1b)) (q (w 0xba24cec231087a 0x268607b899f858a 0x1cc24d1c37b0d21 0x135a398c2310dba) (w 0x7dc18249a59236 0x26a61648300934f 0x9024d5c3870d21 0x25fc1e049ad8cd2))) (q (q (w 0x5de0bc81770b36 0x1cda0bcc2550481 0x22ec00d49af8f92 0x1e5439e48bb90ae) (w 0xb544d9c7751363 0x23724dbc4c5136b 0x26ee27a89b98a0e 0xba24dec9750b39)) (q (w 0x7c418249bf870e 0x270e1d682409383 0xf044e2c98f0fa1 0x27264c083c2938f) (w 0x1dd24e5c9bd098d 0x1ac432b49cd8f2a 0x2746294880e939f 0x89a4e9c3250cad)))) (q (q (q (w 0x1e6a4eac1c10386 0x198434e479b8fa6 0x2766329830293af 0x13124edc5430899) (w 0x1cbc11849dd8c8a 0x26664cc87d08e5f 0x24ca4efc54b1355 0x14c40b149e1938a)) (q (w 0x70c0e2830293c7 0x26fe16089be93cb 0x279e0d4838107c5 0x27a601c80370b61) (w 0x1fe24f5c0890155 0xf624f6c31b061e 0x234a4f7c28104f2 0x1f1a4f8c8970d72))) (q (q (w 0x1f043a549f392c6 0x11a430549f58e42 0x27e61fe85b093ef 0xf0a4fdc64505a5) (w 0x15a426b49fd8542 0x28060ca859693ff 0x1df2501c8110ace 0x281e3eb8a058f82)) (q (w 0xd4c1e14a0989ae 0x28361ce83c09417 0xbcc3564a0f832a 0x284e33286a69423) (w 0x1b4a50ac3150ff5 0x1c3958a178f7e 0x286e1fa85ac9433 0x16b42d882610c15)))))) (q (q (q (q (q (w 0x96c130822a943b 0xe141204a1f8c16 0x28863e08720870b 0xdcc1c247af8f5e) (w 0x1d92511c2e9070b 0x285e21e8007142e 0xb2432a86a10601 0x289e495867c944b)) (q (w 0x101450e4a298b3a 0x28b616082ea9457 0x16b2517c56709ad 0x25d42604a318bf6) (w 0x28d630185ac9467 0x90251bc1e105cd 0x276a1bac3750712 0x7742d749db8aa6))) (q (q (w 0xa0e14180a09473 0x166c51dc96b0d39 0x28f61ce81950ade 0x32236dc6dd0db5) (w 0x96c4fb40c9858a 0x7742d7822b0b62 0x3cc00d46dd864a 0xb04174810313ef)) (q (w 0xd6c3fc89ed0fe2 0x195251fc34506aa 0x25f42c94a41858e 0x286c2604a438fb2) (w 0x291649387c49437 0x164c33c86250d31 0x1b843c587c50fae 0x291e3bc877d0dd2)))) (q (q (q (w 0x159c32d852909ae 0x1ae435f8811101e 0x1e543c04a498952 0x28c451f867e9497) (w 0x1dbc3e284c107ea 0x28fe29484a907de 0x2936374877909ad 0x29243fd84a9147e)) (q (w 0x1d541fb4a3f880e 0x10f43b18a4f8da2 0x203c2b48a3e94a3 0x17142e180590386) (w 0x13ec40084191006 0x280e5018802947f 0x26fa4cfc0f3133d 0x31c0b44a5381e6))) (q (q (w 0xf0432c81830caa 0x16b252ac39d0d3a 0x131432a83f50d02 0xb2452a80cb017e) (w 0x1de4374876f0e8e 0x135c3be86e10fae 0xdd425486b11022 0x295615081c31016)) (q (w 0x11340b685190ca9 0x16b430180350d02 0xb1c1204a578b62 0x16b43028a5714b3) (w 0x202c1ba83ef13d2 0x295e08189be93d3 0x295400d842713d1 0x1fc40fc81fd0fee))))) (q (q (q (q (w 0x1e2c501851b0a56 0x159c26b87790dd2 0x1fec51f86b11022 0x1640e183ef1492) (w 0x12a420a85c50b86 0x13ec40084191006 0x7242d849e9880e 0x28fe33386549407)) (q (w 0x292629580e90985 0x19a422686090481 0xdd434a86910cce 0x70c0fe89db93b6) (w 0x28c433c4a559016 0x203c294865b14b7 0xfbc20a842714aa 0x1f144f485c50b86))) (q (q (w 0x1ba43b78a490fe2 0x101c2b384d70ef2 0x295627d88010952 0x170c52a89ed0cad) (w 0xfd42d84a5593d2 0x297e32d867c94bb 0x200a530c92b0b39 0x29564088a550832)) (q (w 0x284632b84e11421 0x1f12531c4a91006 0x1964401867d149a 0x1ab4354855d09c2) (w 0x1fec203835505e6 0x298c294831513da 0x171c27d880114aa 0x29364f485c30cae)))) (q (q (q (w 0x298e2cb897f0779 0x199432b82f30d51 0x2994526880e94cb 0x171c2e189e914aa) (w 0x25e64bc859693d3 0x19e2526c9750b2d 0x130c3b986e10f96 0xb4c4c083bc94ab)) (q (w 0x226407189409303 0x1dcc2cb81a310f6 0x1f2c36f86e10f1a 0x29962948a5b0f8e) (w 0x2992513ca270b2d 0x157432c84e1084e 0xc5418786ad0d52 0x25a42cb4a6585e6))) (q (q (w 0x29a60c7892314cf 0x171c2e18a650cad 0x2312532c9e90b8a 0x28465088a6b89f6) (w 0x1aa4245866b0b0d 0x135432b82f30d5a 0x171c2e1858d1422 0x19b41204a1194ca)) (q (w 0xf0c4f9867a94cb 0x1de44914a6d86aa 0x18942cd4a6f8dd2 0x1f1c3c986990cf6) (w 0x1ba436f86e50fa2 0x196c3a387490e9e 0x29c627d88688fa3 0xd543e883c30542))))))) (q (q (q (q (q (q (w 0x25442b381a3129e 0x63c08e89208fa3 0xc5418787d09243 0x13ec46947d194d6) (w 0x1f460fc87d114e7 0x1f42383c6e70e0d 0x1f4650889e90832 0x2c253ac49d0b35)) (q (w 0x170c32b4a778142 0x37440c47d18fa2 0x261e4c387ca94f3 0x17ec1fa8679098e) (w 0x130a53dc5af0b62 0x1dd453ec67d0c7e 0x1cf437086e50f96 0x1b4c0034a7f8e72))) (q (q (w 0x72453d4a818daa 0xb4c16c864114f7 0x2a0e294835514fe 0x191437087730985) (w 0x29fc33e82d30f96 0x2a1618a86568ee7 0x17142e18a83114e 0x1f444f480e31422)) (q (w 0x28bc54288989507 0x130c3b786e90ef2 0x2a1e29484070c8a 0xb52544c1c90b69) (w 0x1f2c370873914f6 0x196c2948a310cf2 0x1f2e4b08a2e8e73 0x1ce2545c4a90986)))) (q (q (q (w 0x1b943ba84c707ea 0x2a1c53d82d50e7a 0xd542e285c30832 0x1b96294865b0ee6) (w 0x1dd6140827907b5 0x1dc416a86450985 0x1b945414a7b8e6e 0x1b963e889e901c6)) (q (w 0x2242541c30f0cad 0x15bc2cb4a87861e 0x220c2b38a68951b 0x2a3e29484070832) (w 0x195a548c065027d 0x2a3a543c5c3150e 0x1b9432b8a87061e 0x27a42e18a110fa2))) (q (q (w 0x1f461d986c88dcb 0x284607183550ee5 0xc02543c45b0cf1 0x2a3e0e181fd14b2) (w 0x1c82549c2c105cd 0xcf432a4721921a 0x90454782c7121b 0x1c9a54ac1fd0386)) (q (w 0x7d412047278dce 0x1b9e373873e83eb 0x2a4a39fca190461 0xc3c5164a1983c2) (w 0x2a660718a7a952f 0x2a6426381c914b9 0xb4a52ec0e30ee2 0x2a6e3208a9994fe))))) (q (q (q (q (w 0x2846508835501c6 0x1aba395c72b0461 0x191452a4a9d8726 0x1d9421e4a9f8c82) (w 0x2a8e1b582409543 0xdc61c183710481 0x19fa552c8a11036 0x18fc33e4aa793e6)) (q (w 0x1dc43e384c11553 0x1ecc3d84aab8dbe 0x18ec556c7910f63 0x15743574aaf8b3a) (w 0x1f2437f4ab18726 0x2ad60a08ab38e6e 0x1cdc3b889dd05a9 0x2ae601b82e8956f))) (q (q (w 0x2a5255dc25d05d1 0x38c16a4abd83c2 0xb9c3428654957f 0x29e60718a788d0b) (w 0x2a4a560c08902dd 0x18143494ac3861e 0x2b1e0c7859a958b 0x16ba564c30f1225)) (q (w 0x1f2452e4acb8c0a 0x14ac1a983c30e92 0x2b3e1fa84c4959b 0x66440d4ad18b62) (w 0x190434e4ad38346 0x2b5e4b986fe95ab 0x1b4636886cf000d 0x2b6636f87710985)))) (q (q (q (w 0x2b0c174803713ed 0x27de160830f06e2 0x6c05f80bd1579 0x171456182e9006e) (w 0x16447f830f0582 0x195255ec3ef0386 0xcdc19d8ac9018a 0x7940f0801b0482)) (q (w 0xb042138abd0b62 0x1640e183ef03fa 0x2af647f85c50b86 0x1c0c56dc7b30e45) (w 0x24bc0a0820d15bb 0x10f43b286d50da6 0xa8420a844d089e 0x157c48486af0cd6))) (q (q (w 0x28bc08c855d0aca 0x101c1f784db09ae 0x23fc47e85c703d2 0x2b7e0d188bd10b2) (w 0x1c367ca4f0d9d 0x18c08c8527149f 0x4645274ae180be 0x504570813a95c7)) (q (w 0x1b7c37e8a7b156e 0x2b7c3bc877b0dd2 0xbcc43b88a50346 0x22f442c81f9062a) (w 0x1dba55bc0e30952 0x16c41fa84c514de 0x12a42e285c3080e 0x223c55b81c901c6)))))) (q (q (q (q (q (w 0x27a420c88df157a 0x18c08c8a16956f 0x50409d849900be 0x1e2c43b818f0b36) (w 0x1de437481f90dfa 0x2a2c51785270a3a 0x216447e89670ace 0x195c07184a9117a)) (q (w 0x17c0318ae295bf 0x1dbc0a0813b098a 0x68c07184a90dfa 0x101c4914ae18a4e) (w 0x1b7c5708a7a95c7 0x2b8c3bc877b0dd2 0x2b7c0fc88771406 0x223c0718ab7084e))) (q (q (w 0x17142e18407157a 0x216420c88df13d2 0x14ac2cb4a7b917a 0x2af608a84dc956f) (w 0x2892315c62b0b39 0xdc00d80bf017a 0xb041878ac305d2 0x29a62b48a68944b)) (q (w 0x4ea532c5f914c9 0x130a56fc4c315ae 0x6f455f4ad795ae 0x101c5344ae58372) (w 0x2a7c39c4ae78a52 0x17142e184271462 0x226435c88e101c6 0x1b9457385291422)))) (q (q (q (w 0x29da39cc9e90832 0xef2518c3cd0796 0xe4c518889906b6 0x4540328ac90fce) (w 0x1bfc3a4813b0282 0x130c31f8a5a9463 0x28c436f87710f8e 0x10bc0cc8415084e)) (q (w 0x27dc43588210856 0x70c1f781f903fa 0x14a42e285c300b2 0x2b9c39c888311b6) (w 0x27a420c8a7b0dca 0x70c0fe89f69463 0x37452dc82113ef 0x236c39c88831462))) (q (q (w 0x27a402c83ef15ce 0x248239cca7b0832 0x1d9436a86d3125e 0xaf434c8615087a) (w 0xfd45018abf0c82 0x27dc43d80e3098a 0x14ac293851d1036 0x17142e1805907de)) (q (w 0x228444f8893106e 0x1ba43b787350ace 0x1df437087d70ef2 0x218c20384a9145e) (w 0x38c545477d83f2 0x66440d89f710f6 0x1ba43c5877d0b2e 0x12a42b38a2f0ef2))))) (q (q (q (q (w 0xfbc44c89671142 0x10643398059080e 0x1df639c86bf13d2 0x4ec1e0817b0b2d) (w 0x1b7c37f87490f1a 0x7e443582a114ba 0x38c0d185c50b86 0x227e07184071516)) (q (w 0x101c44f8a6911c1 0x29bc570489f8d62 0x217446081f910f2 0x259e203889f0d62) (w 0x47c39a8ae5149d 0x149c1f2813b0232 0x68c37e8141004a 0x12a4071876f098a))) (q (q (w 0x259c51787790dd2 0x259e44f84070952 0xa84501c7471419 0x1f063e087009463) (w 0x29de09d8a5d8e96 0xe7408b8a7b8782 0x1c040bb813a953f 0x120c2cd878f0dc2)) (q (w 0x10f42b586150932 0x24bc36986d50eca 0x28c4374876d153e 0x22b442288d901c6) (w 0x5de20382a10346 0x2832241c2c70685 0x50438086e10e96 0x7e443582a102ee)))) (q (q (q (w 0x149c28e896711c2 0x68c35880e3113e 0x1ba4518886082ef 0x12a4517877903f2) (w 0x68c20388831122 0x294c52b801a8edb 0x454065813a913f 0xe4c1a28ac905d2)) (q (w 0x1bf43a383c10786 0xa8451787790dd2 0xc3c44f8817105a 0x101c1f781f90582) (w 0x1db40d180590386 0x1ce4358877d02ee 0x227e25489e90832 0x259e2b38a67145d))) (q (q (w 0x101c44f852b14d1 0x2b643a4489f93d2 0x21ac1c982a10782 0x1db40d181f91592) (w 0x227c358877d02ee 0x37429587390832 0x11c42264a3193d2 0x97c2158427082a)) (q (w 0x1a1433386810d06 0xb041878a950caa 0x17141f78a31094e 0x27a43be81770eda) (w 0x106444f86b111b6 0x72410646838e72 0x21ac34282a1125e 0x12b40fc82c1061e)))))))) (q (q (q (q (q (q (q (w 0x211445681e9094e 0x1d9436a86d30986 0x15ac2b0849b087a 0x1e3c39185970b3a) (w 0x1b7c37086e30ee2 0x4ec37f87010e06 0x68c2e28683022a 0x22b43be81770eda)) (q (w 0x227c35888e111b2 0x37429587390832 0x227c46d8a5b13d2 0x1ac43be81770eda) (w 0x106439c805907de 0x1994354417793d2 0x1a162548a2e8d07 0x276c1508acd1041))) (q (q (w 0x1b4e0d188db10d6 0xf0c36ac9630ee1 0x20b41a98a490dc3 0x240c43c89db0542) (w 0x1db436984a90d0a 0x170c0e1840707de 0xbcc34181a30b8a 0x171c0fc81fd061e)) (q (w 0x1ce40bb84150cae 0x1de44f484190b86 0x276c524882c8da7 0x238448188910952) (w 0x7f418782f30d06 0x259a371c6570386 0x236c34684a90a36 0x1a62380c5f30bf2)))) (q (q (q (w 0x149c36747238c82 0x464031892f098a 0x207440b84a912ce 0x1b3e53c88211026) (w 0x159c44189471491 0x504367852b0b2e 0x1c044ed8a790276 0x1b8c0fc81fd061e)) (q (w 0x171c0e1840707de 0x1ce40bb84150cae 0x27a40d184190b86 0x1e2c3b787350dfa) (w 0x2262367c6d30dd2 0xbcc34146d3862a 0x1b8e32b8a85114e 0x276c43d8a491035))) (q (q (w 0x70c45081fd061e 0x1d9608e813a8e03 0x1ba43b783150e01 0x1b4c25486850ef2) (w 0x171c371865707de 0x105436784070b86 0x5de20c873902ee 0x276c1508a0b103d)) (q (w 0x105427d88cd10d2 0xc3c1f78747129e 0x1b3e2e186570386 0x113421386090b59) (w 0x19a4120866707de 0x129c32a84150bf2 0x1b3c374877909ae 0x5dc2e284070ace))))) (q (q (q (q (w 0x170c32b81c305e2 0x5dc53989e90346 0x195c0fe82f30d06 0x5dc4a885c70b86) (w 0x1b8e4c787788d9f 0x29aa367c1f90d9d 0xc540bb86cf0832 0x280a367c5c30cae)) (q (w 0x231457187790dd2 0x7e443482a10832 0x225c0d186b111a6 0x27a40bb86cf0d7e) (w 0x15a447046cf89f6 0x70c1608a228e03 0x1db620285b08e73 0x29a23b8ca5d027d))) (q (q (w 0x1064462477d8a62 0x27a4203877d0f1f 0x1b3c0bb84fb11a2 0x1df44fb881e8efb) (w 0x13ec466805907de 0x109c2d6477d82ee 0x227e2e185c50bf6 0xe8c005812f151d)) (q (w 0x16c4130824103ce 0x1640e184270b5a 0xc540fc85c50b86 0x233433d8355112e) (w 0x220436788d109aa 0x227e44f81770efa 0x1de4203892313d1 0x1ba644f87c50dd2)))) (q (q (q (w 0xa841e18a6f0e8d 0x196c4f881a306aa 0x1b940fc88690dd2 0x220420386cf11a2) (w 0x1b3e4f481770efa 0x1b3a372c0df0281 0x5de0bb878f03fa 0x19f2367c5690b35)) (q (w 0x1f1c374c2d30c82 0xef236fc6df0e6e 0x26c416947378e92 0x25a42cd477d8e0a) (w 0x13ec0bb478f89ba 0x1f1e3c6859a82ef 0x227e25a82c90ca9 0x1ba63e6873d0dd1))) (q (q (w 0x5da497c115028d 0x1f4c38e41778a0e 0x1f4c3a38a0e92c7 0x26f4524498f8ef2) (w 0x2a624d8c4a90a56 0x1a124dec36101d2 0x276e294865b148e 0xcfe1a0833f0ca9)) (q (w 0x19ea1a0c56713b5 0xe324edc5ff06be 0xeb435743398672 0x1d3c1e149e98cda) (w 0x1e4e2ce87930f2a 0xe3a501c3771545 0x794175438f84ba 0x283e06284bc9417)))))) (q (q (q (q (q (w 0x16b2511c31b0cad 0x122c22684270c0e 0x1ab42fc866b14ca 0x70c0fe82f30d52) (w 0x171c2e285c307de 0x23b2518c5c30cae 0x5dc5188a478a02 0x16c423485ae9463)) (q (w 0x29a60bb8a4694b7 0x113430383f90b59 0x27a435782410cd6 0x17142e183ef0386) (w 0x29a435b88e70b8e 0x7f420a81771462 0x201408e88d48b87 0x28c453486b70a0e))) (q (q (w 0x13862e184e102ee 0x195408e84df11a9 0x171427086a105ee 0x29a435b8507100a) (w 0x231a17bc1771462 0x5dc07184df89f6 0x170e53b83c289c3 0x23ac1aa84e1031a)) (q (w 0x1ae444d82a10d62 0x29a435b8507100a 0x138617b81771462 0x170c27d80dd118d) (w 0x28944118345032e 0x70c270888513ee 0x239c2e2805907de 0x201435c889b0542)))) (q (q (q (w 0x28c453486b70a0e 0xf0a17bc2f702ee 0x26f2270c35b032e 0x7e443645c58a6e) (w 0x28c453486b705ee 0xe7434e42f782ee 0x261c33e46a18af2 0x280c50c8240937b)) (q (w 0x22dc507865493d3 0x22de2fc844b0bee 0x27de00b8013025d 0x374507c5371281) (w 0xf8c15883a4944b 0x26f42614a3187ba 0x196c534c537137b 0x29be307869894d7))) (q (q (w 0x18e2539c5370985 0x78412049999332 0xec411b82b4952b 0x8dc1d84a9984f6) (w 0x169c2e64a9f8466 0x240974aa38bae 0x95c15b4acd8016 0x2b861f083dd04fe)) (q (w 0x2ae61608ab91585 0x241a573c12b1175 0x258c3bc4ae98af2 0x245c4b084c28ef3) (w 0x16fc3ca87a092c3 0x175c32b47818f02 0xdb41be824092c7 0x2b5e56b813895d7))))) (q (q (q (q (w 0x2bb62df897109b5 0xbfc1d183a713d1 0x2a561d18a9493d3 0x2bbe02b80590605) (w 0x2a4c05e80371175 0x188a578c2c105d2 0x97c0b74af3891a 0x2bde2d385ca95eb)) (q (w 0xf841f183a715d5 0x183c3c084d695f3 0x2bee31e85b88f03 0x27923cfc7b30f3d) (w 0xcdc1c74afd8252 0xf821c7c2eb05d2 0x7f417f4aff84f2 0x2c0e1d182409603))) (q (q (w 0x1722582c3a905fd 0x183c4644b078c1a 0x5e613d81789613 0xf8c17482ef0586) (w 0x2c3601985b09617 0xbaa587c65105cd 0x9fc1f04b118ca2 0x2c5623780969627)) (q (w 0xbfa36dc6db000d 0xec257fc3a715fe 0xe744a24b17866e 0x270e1d789c2928b) (w 0x1aa458cc28505fd 0xc0a58dc665075e 0x2c7616089130502 0xefc58fc9c50d3d)))) (q (q (q (w 0x2c7458b4b218c1e 0x2aec1754b179226 0x15e41ce8b209577 0x7a41c983049643) (w 0x2c9630786349647 0xefa593c60d0d5d 0x14dc4a246d58daa 0x3fc505494586b6)) (q (w 0x1d463a987509653 0x244a595c39305fd 0xd40b74b2d9386 0x1a8450384d8965f) (w 0x2cc632d8a078af2 0xba2599c2550569 0x1f7258bc2c1162e 0xea44894b358546))) (q (q (w 0xb0458d8384966f 0x3742548a6a9673 0x44004810c9677 0x2cfe02a82fe967b) (w 0x2d061bf836f0481 0x29ca583c407160d 0x8ec1c84b4381d2 0x17544794b458466)) (q (w 0x2d0413f8682968f 0x2d2e32686a89693 0x1c4a4b0c4a912c1 0x196c35047138ea6) (w 0x2d3e2fe8a50969b 0x2d465a6839d138d 0x1a3a5a9c6490b65 0xba4585864d0be6))))))) (q (q (q (q (q (q (w 0x2452585c37b07ba 0x14c1414b558af2 0x19c62fc86708507 0x109230fc5f50c3d) (w 0x17d4310442587de 0x12f61f884bc8c43 0x188a101c1c30405 0x17cc30546238bea)) (q (w 0x79e0e081e68c17 0x5e259bc309166d 0x17d457941798382 0xc7e07d831e95e7) (w 0x7ba300c5eb0c01 0x6f415f41ef8376 0xfde1f283f6857f 0x1042207c3e7081d))) (q (q (w 0x17bc2d2441187ce 0x7460dc81d08b4b 0x2a920e9c1b903a5 0xc3c55c45ef9072) (w 0x287e2f98a1e954b 0x2d3a1e9c3d31691 0x1b640034ab98bd6 0x1e36b80068db3)) (q (w 0x8c205dc6f90175 0x1cb411846d78e52 0xafe39982be8463 0x10f237cc7630879) (w 0x1da421e47298ece 0x10f63b5843c8e5b 0x191a2d2c7990b49 0x1ef432347338f76)))) (q (q (q (w 0x1c463e987108c8f 0x1bd2399c7c90e65 0x1e5438246f58f66 0x1c3e3a9870e8e0b) (w 0x2ea37bc7530ded 0x1f0c36b40bb8ea6 0x1be63e186f88daf 0x1d5a38bc7bf0e2d)) (q (w 0x1efc3ae47538f7e 0x16963df85a48eaf 0x8c2003c7a9000d 0x1ea439442318f52) (w 0x1d663c487588e53 0x1b623aec7890ebd 0x1e2439646d98f12 0x1bce3a286f28e5b))) (q (q (w 0x1bb2385c7450e15 0x1d1437846ed8e8a 0x1116222801a8de3 0x6a1f8c3f10035) (w 0x20f400d43ed87da 0xfbe1f7801a8e8b 0x6a1f9c3f30035 0x112400d44418882)) (q (w 0x1d7e433801a8893 0x6a3b1c8ab0035 0x22fc00d4767912a 0x1dae461801a8ed3) (w 0x6a3c4c8af0035 0x22cc00d47958ffe 0x6e43f801a8f33 0x113200cc0190899))))) (q (q (q (q (w 0x3c22647a9907e 0x5600a844c801f 0x1d12226c8530f51 0x71c1f94745836e) (w 0x16960df85a487e7 0x1d8a3afc8310ebd 0x20e43b347639086 0x1da642d87688ecf)) (q (w 0x1e223b5c85f0ed5 0x1fd43ca4789908e 0x1e6642587988f2b 0xc1200dc8350035) (w 0xf141e947a9951e 0xf4e1f28ab8878b 0x1d9a36ec5e50db9 0x1cfa3d9c127024a))) (q (q (w 0x7343ddc2bd0576 0x22ea3dec2d905a6 0x23ec00780150032 0x49c09288ba8f7f) (w 0x1f260fc85cc8f87 0xbaa3e9c2630d21 0xc023ffc1dd058a 0x15cc396483d9386)) (q (w 0x183c443483f8aee 0x219e0ed82ea90a7 0xd6c40c487f8582 0x7dc1f8489586aa) (w 0x1ebc31d48ab93b2 0x19424e82170f5f 0xeac1f048af8546 0x2c0a1d5cb41078a)))) (q (q (q (w 0xf8c1ee82ab0562 0x22ce1d383e0878b 0x22fe1e28b410556 0xb9a1d5c3ab07b9) (w 0x12ac50b48c3806e 0x3744e54a8f895a 0x2c0e24d8aae9573 0x26bc4b989dd05a5)) (q (w 0x1a4412d89ac93bb 0x2a6c3b949ad8d2a 0x7ac0f6873e8ee7 0x2a6e33286aa8e7f) (w 0x2d2615882ab0481 0x10f24ebc56113ad 0x5025a7c4990936 0x158c2cb4b5781b2))) (q (q (w 0x17ac2f686348ac7 0x6ec0dc820e96b3 0x2d7638387b696b7 0x2d7e03c806d1175) (w 0x215c47d8b490fd9 0x1cb43d2860096c3 0x275c4b585968f4b 0x165a5b1c51d0ac2)) (q (w 0x2d9e28e8b658ac2 0x4ea5b4c51d0ac5 0x2a4a5b5c0d1022e 0x246c2614b6d8612) (w 0x1e343c589731286 0x160c3df4b6f8b2e 0x1a0c54d849116e3 0xda4118874296e7)))))) (q (q (q (q (q (w 0x1bee00386fa86d3 0x1a425b2c52116c9 0x33436c4b7588d6 0x3c00a876a96ef) (w 0x1e40594b799206 0x1ad454d4b7b8112 0x2dfe04780aa96fb 0x16725c0c3090601)) (q (w 0xe7c34e4b838936 0x17c08d813e873f 0xd963a08364970b 0xf8c1ec83a90d89) (w 0x2e1e09984c28e83 0x16725c4c5f10cf1 0x197c33e4b8b8c5e 0x2b9e0968ae6971b))) (q (q (w 0x9c613682710d35 0xba25c7c2c105d9 0xe125c8c2c10612 0x2e4e0e185f5050a) (w 0x19fa5c4c5eb1711 0xd2c5c64247848e 0x3b637d80ec972b 0x1bee03180e10281)) (q (w 0x20aa5cbc47f0b71 0x2e425ccc37b06f2 0x5340bf4b9b86f6 0xc241bd8a92973b) (w 0x344066853a973f 0x2a843948a810f0e 0x17c42f686989743 0xe5c331869c9747)))) (q (q (q (w 0x2e9e0a6817c974b 0x1a625d4c4190b91 0x2eae2b5859b08ee 0xfb25c0c2c11701) (w 0xe541de4bad8076 0x9bc5ce434b8696 0x34405c84c284df 0x91e12582468173)) (q (w 0x5045cecadd042d 0x2eb60e08bac975f 0xfba5d8c3990781 0x115448c4bb38032) (w 0x1d5c550445188a2 0x2ed6487813e9233 0x2ede14682970e5d 0x6400780150f11))) (q (q (w 0x1d441de4bb991b6 0x2e965d2899c9777 0x2ef63e0874b0779 0x1a7a52eca5d0281) (w 0x2c7c1e04bbf9286 0x154c2a187be963f 0xde40838b909783 0xd141c983da9787)) (q (w 0x2f1632d8a2716de 0xf025e3c56f1211 0x1bec5404a5d94ba 0x289a5c2cb8516d6) (w 0x2f2e2b78bc98cb6 0x15862b585610e59 0x2de6481801916f1 0x165a5dfcbbf0f15))))) (q (q (q (q (w 0x1ac44c64bcd92fe 0x2b7656e813e979f 0x32c4df4bd1842a 0x2f56294859697a7) (w 0xb9a5ebc5310b2d 0x166a5ecc1c50382 0x2f760a08bdb921e 0x205640a837917b1)) (q (w 0x106e209841b1765 0xfba5d9cb4f0b39 0x2a9c1e14bdf81ee 0x130a553c3590bfe) (w 0x2f8e2cb8be192ea 0x1882461c8c305d1 0x2dd45e74be5850e 0x196c4f083c096eb))) (q (q (w 0x165c4b5869893c3 0x2f9e32d869892d7 0x2fa62b7839d163d 0x2ec25f5c4870c45) (w 0x13420742938526 0x2fb62b6859a809b 0x172a5f7c1f105fd 0x1a5c17bc5c905ee)) (q (w 0x2fce1aa867a97e3 0x15625fac0c50979 0x2ada2acc55b0886 0x3ec174455b833a) (w 0xeae1d483aa97ef 0x13625fcc63f09b1 0x16fa5fdc59712d2 0x181434745bf8812)))) (q (q (q (w 0xd8431f8a2697fb 0x165c3c689731686 0x1ad41d54b438a52 0xa142e382028757) (w 0x1ad43414bff80b2 0x300e3788b4e9803 0x1a7a378c6f1010d 0xe742b78c058c1e)) (q (w 0x18e4556859c980f 0x289c31f8bfa9813 0x303658885b09817 0x19fa607c4970875) (w 0x23c0594a6194c2 0x185c331899c9823 0x135c34f869d08fa 0x1aaa609c9271286))) (q (q (w 0x5dc2e54c158aba 0x65436741778b92 0x305e49384d88d9f 0x30662eb85a70b59) (w 0x282a58cc2871631 0x3dc3af4c1b8212 0x8045514c1d8212 0xb0459f8ac8983f)) (q (w 0x1e2c31f8c16967f 0x2c1260bc59b147a 0x2d2e0fe861b1696 0x257a610c0550405) (w 0x165a611c3810aa2 0x169c0bb4a3b9476 0x185434c4c258bae 0x30a612d83da984f))))))))) (q (q (q (q (q (q (q (q (w 0x25c626e89710b71 0x195a615c6bf0cad 0x1c5c5504c2d8bc6 0x1aac58c8a64985f) (w 0x80a618c9c30d5a 0x40c50545c18b82 0x30d61bb8a369867 0x193458c85c11609)) (q (w 0x1ae432b86ab0d5a 0x2a4c1d181788b83 0x22fe0d988be82f3 0x286261bc5d71505) (w 0x12bc5fd4a198706 0xf0a61cc51f0abe 0x130a123c359048e 0x1952289c50d0a26))) (q (q (w 0x36c09d4c3b8b4e 0x156e2b3855a987b 0x29d24d1c6bf1345 0x6245fd4c3f8326) (w 0x10542e44c418ad2 0x7741774c438c32 0x311e2c086ac988b 0x79a624c0e905a5)) (q (w 0xe043484c4b84c2 0xdfc3474c4d8d6a 0x1a7a627c6050cca 0x1f641e0859b0c52) (w 0x249c52587510f16 0x314634285670f06 0xba24efc6bd13bd 0x1ac454d4c538642)))) (q (q (q (w 0x315e0c7859698ab 0x79a2d1c1ad0b45 0x38c2624c598c0e 0x1aaa62dc3e507d2) (w 0x29d25f2c6a717ca 0x6341de4c5d8342 0x3186132860a98bf 0x1ee2631c5a70b61)) (q (w 0x98c3054c658cb6 0x95612a8aca98cf 0x18da634c2a10c71 0x25b434f4c6b8f62) (w 0xc86190865692db 0x165a2dec5bd1169 0x312c2d64c6d8ad2 0x89a625c64f0b62))) (q (q (w 0xf9c4ff4c6f83f2 0xea418249ff87d2 0x31ce0fc830298e3 0x22e2614cc291319) (w 0x7745164c758a0e 0x13442d84c778616 0x31e603f822689a3 0x1d8a63dc3550779)) (q (w 0x233400a800f0032 0x77416182e698fb 0x3206204868498ff 0x29324c9c2a71325) (w 0x29362958a490312 0x1f2201dc03b03cd 0x12a444c4c838b4e 0x321645184f312a2))))) (q (q (q (q (w 0x14a4643c65b12d5 0x1a3c2d58ac29913 0x322e54186651672 0x323606b80eb0db5) (w 0x1e52647c5291555 0x202c00780150032 0x127c25180149923 0x32564e186829927)) (q (w 0x1a3413183370481 0x61461e4c978d22 0xdc0178220987b 0x1eee3dd82d29933) (w 0x320a64dc081028d 0x12543104c838bb6 0x193457f4c9d8512 0x327e23a841095ff))) (q (q (w 0x159c3238a4b122d 0x191e0df81bd0952 0xa841e089f516b5 0x12a42948bfa93eb) (w 0x4ac50587449943 0xc3c1608845025a 0x4ec5e988129947 0x1e0c38381a30ab6)) (q (w 0x159c48b89270f16 0x32c28d896097a7 0x2f4c41b8b9b1346 0x191c32c865b10b2) (w 0x289a323c30f0ace 0x1d124d1c53106b6 0x2f4e55282e9017a 0x2cfc17f81f1070a)))) (q (q (q (w 0xb0442881b71592 0x326443f4ca5861e 0x13c2f2822890ff 0x1d1405e87fe994f) (w 0x21fe187887f194e 0x49c0928b290e89 0x2bdc4264b298582 0x28845ad85d30baa)) (q (w 0x1fcc0c683c10e96 0x20bc18782a11652 0xa0413d883710fe 0xb041d38b1d1632) (w 0x2132140c393061e 0x2bbc60f8be90c1e 0x1fcc3a28849031a 0x2a9407d8a5313be))) (q (q (w 0x270c42e833d05d2 0x9041d188370542 0xb9c0ee882f03c2 0x6dc4288281070a) (w 0x43243fc30f0582 0x213427d8c3b017e 0x1d2c5108b5b0baa 0x301a4efc2a10782)) (q (w 0x165c426878b1286 0x21042b7852b0402 0x40442487450606 0x277c28280f11652) (w 0x20dc43f8813030e 0x20bc1d1833d10ba 0x7840ee82411386 0xe1455282e905ce)))))) (q (q (q (q (q (w 0x21440db83930502 0x170a080c30f0582 0x204c41b81970542 0x2a9452b834506f6) (w 0x2cfc06580bd0e8a 0x1fcc652882f022a 0xc3c0808ac91652 0x65c5908ca28503)) (q (w 0x7f440982a1109a 0x1ce44df8345106e 0x214414082e91736 0x329441782c105fe) (w 0x4045648b290fe6 0x1ac46454101861e 0x21440db810110ba 0x28644e14101861e))) (q (q (w 0x21142548b3110ba 0x21043a28b3f025a 0x21440db81070206 0x4540808859061e) (w 0x2ef409d4281817a 0xc3c10e8ca690ff 0x45443f421d80aa 0x204c1ad818d0196)) (q (w 0xe4c08088590502 0x29ca590c30f167e 0x1bfc4b989291552 0x2ca629b835b0276) (w 0x2c843a281091082 0x2f40c682811026 0x45408088590196 0x19fc3158b5a8503)))) (q (q (q (w 0x1d3c4948a2112fa 0xa841e187490e96 0x21042948c77105e 0x140442481a309f6) (w 0xb0414082e9068a 0xa060808859061e 0x2104424864710b9 0x195c27d85010d72)) (q (w 0xa0441b8115061e 0x25aa315cca30bc6 0x191e32d860f0ade 0x2f12590c6b910ba) (w 0x30c406e885d0ade 0x6dc27584e31082 0x138e298819910a2 0x17043b78c6510b9))) (q (q (w 0x2584254855d14e6 0x170629b81bf037a 0x13bc4248b2109c5 0x14dc2e08845030a) (w 0x2f43a281091082 0x9e4426862b0196 0x280c1bb881303fa 0xb0442881b706f2)) (q (w 0x4540808859061e 0xbf41028281106e 0xb0402a8bd300aa 0x21440db89e9061e) (w 0xa0441b830f0582 0x8740bc822889c7 0x1d1459f804f00aa 0x2a9417482e7017a))))) (q (q (q (q (w 0x5e618782c110a2 0x280c10ec3a717dd 0x20dc271882f02f2 0xb0442881b70502) (w 0x13cc4224179861e 0x2164594811d0503 0xe3c0658813032e 0x40456482c106e2)) (q (w 0x2c744288a03106e 0x138e0db830f02f2 0x138c277c4fb1081 0x20bc2e989f489c7) (w 0x28f442442198432 0x29722d0c4970b42 0x2ba14fc065053e 0x2ccc0b2c0b102ca))) (q (q (w 0x1d1402880530b42 0xa7c3f083b301e6 0x20bc0c682190cae 0x2a94173830303ba) (w 0xb0427182e90196 0x2cb442e865b0726 0x2c740db810110b2 0x5e45648851061e)) (q (w 0x784120833d13be 0x6340988851036e 0xb9c0ee882f0726 0xb0427182e9154a) (w 0x5e4564830f163a 0x40454a88368203 0x5e458e81b71592 0xb0427182e710a2)))) (q (q (q (w 0x141c3f94101861e 0x219a080c10102f3 0x40442a41b78212 0x76c01782268203) (w 0x7dc060812e8433 0xa7e1fe84d28183 0x2bda271c9431235 0x170658c85a183fa)) (q (w 0x502315c98909b1 0x194c175474580ca 0x204e2f286568fc3 0x2ea2422c1e11595) (w 0x192c27348518b4e 0x1adc32b48678d5e 0x196c2b38a6e9313 0x196c2b3869893bf))) (q (q (w 0xc8635c832093d3 0x31fa4a0c5291281 0x21521b5c31d06d6 0x31b2420c84109f6) (w 0x1ae432b49f5831e 0x2a5616382fe94bb 0x215257bc2b30451 0x14044244b218a0e)) (q (w 0x1cf44e684c30a52 0x20cc07184a915ca 0x210459087f30202 0x2140a3484190aa) (w 0x2ca62938b829643 0xc5432b85e310a9 0xc644094b3390aa 0x21240d187649027))))))) (q (q (q (q (q (q (w 0x1cf438280e30a02 0x1fcc080883315ca 0x20dc42a86570636 0x2b940bc47659666) (w 0x2d6c38f89af02f3 0x20bc3b285d30542 0x20cc59988371026 0x20ca38fc8550202)) (q (w 0x10ea0bcc10102f2 0x1fcc5f580e3159e 0x3094551850703fa 0x174c2ea805b109a) (w 0x1a145ad820d080e 0x1cf44938adb139a 0xa840bc87350e76 0x20cc25481b90376))) (q (q (w 0x2d3a0bcc85d0202 0x29d42cd80690dda 0x1c144be86610282 0xb5439a873d0f72) (w 0x6f43f980e30346 0x6fc0dc80050006 0x20cc254884f1076 0x5e442e85670202)) (q (w 0x1af442486bf106e 0x1c7c42088590d62 0xe42a850710aa 0x134a002c6bf1509) (w 0xc27741018c96 0x5e6229853a8007 0x2eac23a863f145d 0x6ee5718c828373)))) (q (q (q (w 0x3002001c00310a9 0xc6432b41bd8752 0xe0018280837f 0x2902140c5290ee5) (w 0x163436244ef8cd2 0xe00188548d0b 0x1692376cc750ff9 0x11bc63045a587d6)) (q (w 0x1d961878b3e8e3f 0x313a3f9cc5b0dd9 0x19945ba47fd8d6a 0x6460c88292905f) (w 0x2fa2149c5eb0f49 0x1b0445f47a5832a 0x20de14e8aa69067 0x44a41dc567182d))) (q (q (w 0x162a087c10f0016 0x20ba089c589088e 0xebc5a545898d62 0x114629984508b17) (w 0x20be43a80830fd9 0x210643a80731175 0x212628e85270879 0x213600180d916ed)) (q (w 0x213e0f6805f0425 0xb6242ac003149d 0xd1426188599366 0x2176346868f0a36) (w 0x22fe09d8939122d 0x88a49cc0ff0f65 0x261c53949b38bca 0x261e32086450cfa))))) (q (q (q (q (w 0x2fda527c6650ca9 0x46426c4aa78646 0x1bc0fb822695c7 0x4642048a1695cb) (w 0x285e001891709ae 0x134a599c10917bd 0x139a59fcb33084e 0x148c2604b4b896e)) (q (w 0xc36d8855087a 0x14cc54384c096b7 0xf25bac92912e6 0x15bc380403d8e3e) (w 0x2dde29888288e03 0x1f7e0c481930fbd 0x14a42c98969122d 0x2eae31f8c269753))) (q (q (w 0x2ef618881f91609 0x18cc31c824b0525 0x18ce16089348497 0x1a6249ac9990d3d) (w 0x18aa2b8c6610ae2 0x13624ccc11d0af2 0x10425e2c11d0ae6 0xaec49247618ec2)) (q (w 0x2f4e302868c924b 0x165a269c64f09a5 0x1ef25efc59b08a6 0xc39f47bd8006) (w 0x1b4600186d08e7f 0x2a3a003c003000d 0xc36d4a8f8006 0x2a060018a808db7)))) (q (q (q (w 0x1cba36cc0030db1 0xc398472f8006 0x1cae001872a8e63 0x8c236bc0030dad) (w 0xc5d242318006 0x2676001899c974b 0xda25dbc003176d 0xc5c243698006)) (q (w 0x2e860018ba0970b 0x304a076c00301d9 0xc3dd4be98006 0xe0018c8c8f77) (w 0x22ea5fbc39d18bd 0x7dc1144c1381de 0x1d4c1fb4c1780de 0x2b540ca89808ea7))) (q (q (w 0x1e1a613c39d0ade 0x316e0bc8c4f8e52 0x5f40bf80470db5 0x34e072815701a6) (w 0x5340be804702fd 0x34c0bc80d70006 0x10f437c870b0f0a 0x165c2cd8bdf08ee)) (q (w 0x25f43a387110bda 0x176442840478e9e 0xef445c804681a7 0x275c48a869f032a) (w 0xe742b7869d0cc6 0x1b6439740e5984e 0x5e609184d882af 0x1fcc45684eb1151)))))) (q (q (q (q (q (w 0x11c493897313fe 0x3941de87470e92 0x275c34e8663184e 0xe7434f8195122a) (w 0x24c418140478ade 0x1be6283880681cb 0x7e43c2c5db0b95 0x2eec3ed48518b4e)) (q (w 0x11e0ca839d008e 0x1a4375c6d10dd5 0x1cbc384826e80d3 0x2dba137c6d91502) (w 0x14745f149ff8ace 0x1b6c21e4bbb8abe 0x154c2a18c90984f 0x2f5e0ce8bd698bf))) (q (q (w 0x1a3c34a86670aad 0x8a4018822298c3 0x31b6326868c98cb 0x1e1263ac0db103d) (w 0x98c0b747858ca2 0x70c0fa4c8b84ca 0x32361868b1c83eb 0x1d45a4808b0155)) (q (w 0x329608e88be9947 0x8ec1c54ca7831a 0x46c5404ca98466 0x32b61858a929957) (w 0x32be2b2855f1541 0xc0452cc1f114b1 0x20f2658c319060a 0x282a52cc30514b2)))) (q (q (q (w 0x1aba659c0ff061a 0xd4c6244cb59386 0x32de2948a009893 0x13620dbc30b036d) (w 0x172265cc579023a 0x104265dc5cb00b2 0x24ca208caa10eae 0x62c09f4cbd8cb6)) (q (w 0x249c4a18998997f 0x3306383813c9333 0xc02607c407181d 0xbfa661c2ff1842) (w 0x30861608b811842 0x3316528802d05b1 0x2af23b0c6db0ec1 0x16b255ec307080e))) (q (q (w 0x8e401dc5af0076 0x51a11cc5f70be6 0x17cc51c4cc781f2 0x250c4d24a398bee) (w 0x1ac40df49a5924e 0x332e0718ca69993 0x22de16088b70605 0x33361a383510e61)) (q (w 0x1cfa667c60f0f49 0x2842668c2bb057a 0xd644ce4cd38a52 0x19e375806699ab) (w 0x19e2375c1a30781 0x2b266bc65d0a46 0x1cfc1074cd98112 0x14410d820299b7))))) (q (q (q (q (w 0x33761c983be8437 0xf0a66fc6131339 0x17cc2d74ce1859e 0xc6411c4ce38bee) (w 0x339632b8a830473 0x27a43ea89731435 0x23c430785f30952 0x240c2fb85f502ee)) (q (w 0x1b0c47385290d72 0x286e67286bf11fe 0x236c50d84ff1199 0x245a27fc80b09ee) (w 0x14a42548c89170e 0x25cc50284fb119a 0x159c4f487d50fae 0x23c430786bf11fe))) (q (q (w 0x17d436188e702ee 0x339435c89030bee 0x13cc46d44ff89fe 0x80a27fc4ff1437) (w 0x195425e80111472 0x8f42fc82c1116e 0x1af447381770896 0x80e2fb85f519ca)) (q (w 0x250c55f864114dd 0x13143bb876f0dce 0x16b467183f50392 0x12a4101888b01c6) (w 0x13542b384fb119a 0x17d40bb88f10be6 0x202c35889030bee 0x339435e88e70a0e)))) (q (q (q (w 0x8f614e899c8407 0x8e2101c2031435 0x11a101c203061e 0x2ac45ea423986aa) (w 0x25cc3a8878d0782 0x236c25484c10eee 0x13ec466852909e6 0x16b443983f50542)) (q (w 0x23fc2f985f91472 0x68c2fb85f50406 0x228467286b711ce 0x112e283880b09fe) (w 0x222c66984fb1199 0x23fc27f88a10896 0x239c283880b0406 0x1b22225cce50d6e))) (q (q (w 0x80c27f8ce50a02 0x2f341e142038896 0x13fe5048a6e8897 0x2a82101c5e30405) (w 0x147c5a745f3970a 0x1b6a2fac5970b36 0x19ea2fbc119023e 0x17e64ce865f069e)) (q (w 0x29ba33dc4991339 0x2d3c2cd480b8cb6 0x222e0d18c7a90e7 0x1cba450c0cb18ed) (w 0x24ca45bc39b072e 0x12a45ba48cd95f6 0x10c421485b491b7 0x10c631e85ba8853)))))))) (q (q (q (q (q (q (q (w 0x331a473c60f14de 0x126442448f180f6 0x9cc13a85ba91ff 0x28260c48ab69207) (w 0x286e62486451491 0x2a02101c20311f5 0x15a426c48fb81d6 0x17c08f813c9473)) (q (w 0x2ade3598a9a9563 0x2dd622885fd0c75 0x17c411782bf0f71 0x285c2048b96845f) (w 0x135c23e8be6857f 0xafc55045f18aea 0x12a40038a81045e 0x14e2003c79b124e))) (q (q (w 0x432117c7290f0e 0xafe5cd8b9f006e 0x215229cc065042d 0x1e1e08c872987ca) (w 0x215250bc3791721 0x945284b87804a 0x144c26d813d08f6 0x130c2628459122e)) (q (w 0x144e08e847b8952 0x8c61b382310e85 0x26fa1b3c3b715a9 0xc0a3a1c0fb061a) (w 0xc4c6384b97861a 0xc4c1d48300979b 0x31363328c4c98e3 0x2c8e4738b231809)))) (q (q (q (w 0x90263dc2010b99 0xc0c1d183a70386 0x85a671c2030602 0x2e5a014c0210052) (w 0x1d6c1fb4ce58582 0xa3e147872a8eb7 0xb62673c0cb1735 0xe7a674c1cb06a2)) (q (w 0xcc434e439f8cc6 0x116442a46638cc6 0x20e2675c4c3098a 0x80c3418c950752) (w 0x117e22f860099db 0x33be29985231541 0x336a147c299051d 0x84a14cc351068e))) (q (q (w 0x1cac147826b00ce 0x1caa033c6ed1502 0x83a109c3950732 0x19e376873f00ce) (w 0x19fa135c45b0c75 0x33bc5ad84c108b6 0x15a4475428f9502 0x33ce38088ec99e3)) (q (w 0x9ae5a7826b0879 0xbfa67ac3a916f9 0xb6267bc1c50386 0x1aaa67cc1cb06ba) (w 0x49c3b44cfb8752 0x33fe32485ac99fb 0x18ea680c60503cd 0x80c1d24d038542))))) (q (q (q (q (w 0x9061018240874b 0x1ea2515c2031455 0x80c36e47a98406 0xdd610183748dbb) (w 0x28721b8c20306e1 0x80c5014a1d8406 0x2bae1018aea9407 0x2be239cc2030e71)) (q (w 0x80c4e14af98406 0x2d061018b409387 0x2ce21c2c2030709 0x80c5964b398406) (w 0x20f6101883c965b 0xf12007c203001d 0x80c51843c58406 0x26b610189ac9463))) (q (q (w 0x525a4c2031691 0x80c00c40158406 0xeae10183aa8033 0x30c220dc2030835) (w 0x80c4194c318406 0x325e1018c969067 0x264a64ac2031929 0x80c64949938406)) (q (w 0x32c61018cb09927 0x328a65ac2031969 0x80c0fa4ca38406 0x80e1018a5883eb) (w 0x2966501830905dd 0x6a50bca171045 0x7ac1074d05801e 0xd9636b83649a0f)))) (q (q (q (w 0x2962684c0190ed1 0x52405d4a5983b6 0xf945948a508177 0x3412686c97d1a17) (w 0xe92682c019002a 0x343e1ee83e3055a 0x34460e281c105d5 0x1c02689c3a907b1)) (q (w 0x1ec431a4d1589aa 0x3c00c875e9a2f 0xe944c983e08ebf 0xf741d189929a33) (w 0x264c4594d1b87c6 0x22ce68d836f1682 0xbfa68ec6051319 0x90416383430182))) (q (q (w 0xd5433f40c18406 0x7742f38c0c9a3f 0xb4632082d0981b 0x318a690c0830875) (w 0x546844c638bb6 0xd443974d09801e 0xd6c40b4d23868e 0x201407188849a4b)) (q (w 0xb46168867c9a4f 0x89a399c2b90e65 0x3a43fc41f383e6 0x2672694ca790fe2) (w 0x7746564d2b86a2 0x34be4e18bee9a5b 0x20e416083830bde 0xe0c69783708bdf)))))) (q (q (q (q (q (w 0x27dc1814d2f8c66 0x7dc5cb4d318386 0xdb41be8d18972f 0x22121b6c6bb1a1e) (w 0xc441b6437d8ad2 0x1aac1d78c969a1f 0x269e09389a69a33 0x11642868577045d)) (q (w 0x30f608e8c3c9a67 0x343a69ac3991339 0xde46964d0f835a 0x6b41c08d1a9a6f) (w 0xe1c6224d398622 0x34ee08a8960988b 0xf6c15382ad0181 0x123435340c18752))) (q (q (w 0x161a353c4250916 0x161e54d86830922 0x33aa101c9c30405 0x69453a4d3d805a) (w 0x34fe08e87f8834b 0x1e526a0c4650875 0x350e3f880f30206 0x88205dc2bd0175)) (q (w 0xab41f04d45809e 0xb626a3c6bb0752 0x543af4d3d9a7a 0x35261d182408ebf) (w 0x20b26a5c52b1059 0x353606580dd137e 0x1f226a7c2c118e5 0x35462f08c730ca2)))) (q (q (q (w 0x2f7c2fb84750879 0x4cc070859b16ce 0x206a23ac3e70ace 0xbfa6a9c8a5137e) (w 0x2e7c42d4d558ca2 0x7a44734d578382 0x356e1a182409ab3 0x8aa69cc6c11a71)) (q (w 0x7741b585e71326 0x35261d38d4886d7 0x29426aecc05110d 0x185c34d4d5f87ca) (w 0xe1413d82209ac3 0x183442888529ac7 0x320c57988509acb 0x35a630b86349acf))) (q (q (w 0x2baa6b5c37502dd 0x35b668d8af9054e 0x2a5c42b4d6f8352 0x26ca6b8c1c1106a) (w 0x2bcc2e549b384ae 0x3744064d738b9a 0x1af44094d759052 0x241a6bcc88f1aef)) (q (w 0x2622697c2c11a5e 0x35f64468d7b8bca 0x31dc4468d7b1121 0xbfc1d78cf29aff) (w 0xb04174837103e2 0x360601e85b499e7 0xdf2556caad0c71 0x35c426a8d7f19e6))))) (q (q (q (q (w 0x88412b89c299e7 0x35f41be4d8385fe 0x15e4450889106fb 0x208c06e88049afb) (w 0x12a408a8b309b0b 0x362608f86d89b0f 0x362e45085011119 0x1c2c1ce839f174d)) (q (w 0x68c2cd8b67169e 0x1f6428387f901a2 0x249c52587130f16 0x21f408a89170f06) (w 0xa1c579470b82aa 0x31cc3c28305174f 0x135a3c2c1f91aa2 0x292c4be891708ea))) (q (q (w 0x1e8459144758952 0x1e1444384750fb2 0x221438589950ff2 0x223434b8d7d1b16) (w 0x141c694470b9142 0x2284446870b1aa3 0x362e3e18b2c8e17 0x204a6bfc0cb1afd)) (q (w 0x2dd442a4d8d8d62 0x2a0441b872b052a 0x13045ca8ca1023e 0x1e444b989290f62) (w 0x223c2948bd50f1a 0x68c2f481bf0d62 0x26543fc80d101c2 0x21f42548d7f110a)))) (q (q (q (w 0x1c2c450888d1122 0x1f6434e470b9afa 0xbfc48b83931496 0x2c5c0f8865b022a) (w 0x26fc1bc8371114a 0x2dd616082e90d2e 0xb0455d8ce3162d 0x6b43618d6c9943)) (q (w 0x9d412883649afb 0x2f9c33e86790662 0x94632d8529122a 0xd9644786bf1025) (w 0x11d43e687d904a2 0x141c3fc8d7d110a 0x354443d81550af2 0x32c6b888a1111a))) (q (q (w 0x1f0c0f88a589143 0x228c6ba8b37160a 0xb0406589071a5e 0xde42f788a694b3) (w 0x1ecc3fd45ef82aa 0x229c40d8b2d01ba 0x354610e8a028f67 0x2aec0ed85ef0f66)) (q (w 0xb0452c8a9705d2 0x1ae440947b38196 0x21ec6bfc89114b3 0x22843d9888d1b1f) (w 0x1c2e0658d710e16 0x8ba3d9c11d1661 0x1a7c240851108b2 0x1f640c0817d098a))))))) (q (q (q (q (q (q (w 0xe740c6871312e6 0x1e0c3bd8a4b1662 0x12a408a8961122e 0x1f6459148a19172) (w 0x36463bf8a4b0f3e 0x23cc6c9c11d122e 0x16342bc88a11a9e 0x3ec406850902aa)) (q (w 0x1c2c26a84bf18ee 0x156c2958be08a13 0xb946b148a18952 0x7dc4a289051a5a) (w 0x3c445d806f134e 0x29a24a2c85701fe 0x309a534c65b06b6 0x940a484810082))) (q (q (w 0x5f40c084c50d3e 0x1c4c4b987d90272 0x1e0c3bd8a4b0e0e 0x258448b85350a4a) (w 0x65c2bc839d023a 0x20a463b8945101a 0x22e438584a90a12 0xbfc50c89c28a13)) (q (w 0x3cc08188bb03ee 0x241c42b82c11a5e 0x2e5c45d45098a12 0x31dc07f80f10f86) (w 0x103400345258582 0x19fc0a48461003e 0x1f340b0816309b6 0x27342b9870f124e)))) (q (q (q (w 0x2b5c4b087770ede 0x1e254853714e6 0x118605e8acd0219 0x262a4a2c4d5097e) (w 0x29cc00389cd0c7a 0xd141c289050a6e 0x47442b88b90952 0x353c58e88f31a5a)) (q (w 0x20340cb8c77128a 0x1c2c28488290a4a 0x33f4598876a800f 0x4540928127075e) (w 0x76c0f88b1d05fe 0x2a9c6b88a9706e2 0x76e16080fb0e86 0x14260d1852913fd))) (q (q (w 0xbfc13d8d45025d 0x1496160837103e2 0x4c28485010f31 0x1fd467b839310b6) (w 0x13541c382e50a4a 0x26a284c10301e6 0x8bc379883b0146 0x12041f28459087a)) (q (w 0x131434f851104ee 0x1f6409c817d0302 0x292c383871312e6 0x258448b87830ef6) (w 0x26e2548579031a 0x1c2c63b85091a59 0x28e254800703b6 0xec445583f31219))))) (q (q (q (q (w 0x7dc65080f30206 0x2b2458e83030386 0xecc16086970146 0xb9429240a3800e) (w 0x8be26a8d2d01e6 0x2cb21d8c4d513ee 0xdc43b58ac303aa 0x2c7418181c303ee)) (q (w 0x31dc07981030762 0xb0425481db0146 0x141c08640a3800e 0x3fc56641db897e) (w 0x28c63b80bd03b6 0x76a1d8c4d5000e 0x49c08641db954a 0xe3a240c0bd0012))) (q (q (w 0x2a7a1c7c2e9070a 0x10cc11545098766 0x98c292c5e50b6a 0xb9419b824104ae) (w 0x2c7418181c3071e 0x34b416083b31592 0x1e00380a30762 0x228a051c1d51a91)) (q (w 0x15e45ba42e59a6e 0xb046b882e90bde 0x8be07d822e871f 0x1d9a1d8c8151071) (w 0xdc40fb8ac30146 0x8bc5648b1d0606 0xe3c07981030762 0x1c160815505ca)))) (q (q (q (w 0x196c58289068147 0xd14501867d03e2 0x18cc117c8570582 0x14dc53989cd0f9a) (w 0x34b2172cb9b120a 0x29cc4e687cd045e 0x3fc15f89050a6e 0x12fc05e84811176)) (q (w 0x12a4451882905ca 0x280c6a489c0845f 0x75467142e586ee 0x228c11782e5195a) (w 0x1182117c2c110ae 0x135425f8c771272 0x280c6a48bee85cb 0xe3e1608c531576))) (q (q (w 0x76c1d8c2c11aa1 0x8bc172838f017a 0x34440a2810c83b7 0x12fc0ed8017001a) (w 0x1fec4fa889a83b7 0x25cc3c685070a02 0xe14452853714e6 0x2c7440d8d2d0952)) (q (w 0xb0411783030386 0x338c0ea8ac285cb 0xc0c0e182e50762 0x1c051822f03b6) (w 0x602003c70b0582 0x1c1c38981390082 0x15e404d89170f06 0xecc1c68673031a)))))) (q (q (q (q (q (w 0x1422020c3370726 0x141c3fc40a38d2e 0x554051804103ab 0x9744d94041822a) (w 0x10444889c30147 0x1c41a888d05fa 0x25a453a40418e16 0x68c3f181db922e)) (q (w 0x319444282a90ace 0x8be44685e90a02 0x45401f839d0135 0x26c117801a8137) (w 0x90433985070ff2 0x223441a870b071a 0x4540aa83b3000e 0xbfc05182c70592))) (q (q (w 0xb960208007111a 0x7c41ba8b31111d 0x1c41a84a905ca 0x36341c642e5822a) (w 0x223417f82c70146 0xe3e6bd8884871b 0xdd444789610a52 0x33cc448838d03e2)) (q (w 0x20d4385804105ca 0x4541d98007111a 0x32640a181108083 0x270c12e82571b06) (w 0x20d425f838d05f2 0x3e40974111817a 0x224408881f70036 0x135402080bd05ca)))) (q (q (q (w 0x1a7a020c3b3000e 0x245c52587d91aca 0x44600383930af2 0x17a463c4143822a) (w 0x6c117824103ae 0x361c28387f90136 0x50c17f82c9058e 0x1c44688350e16)) (q (w 0xcb204dc11502aa 0x14a444781438d62 0x258428d8d7b110a 0xb966798891045f) (w 0x1c446870b0136 0x239a17cc041022a 0x1dfc525879f0fb2 0x22142b38917065b))) (q (q (w 0x223c0df86bd071b 0x223408a85e51b0e 0x7a40fc888705ca 0x1c446870b05f2) (w 0x8ba172c041022a 0x224408a888d06fa 0x104003870b0136 0x221c280838c8083)) (q (w 0x303c2ce409b911a 0x25cc493878d09b6 0x68c29484c30ede 0x26243588885111e) (w 0x1fe404d8891037e 0xbc01c80f90bca 0x7a40fb81f90036 0x45417280bd0082))))) (q (q (q (q (w 0x1c446870b0952 0x10408883048083 0x24c45d387c88137 0xc0c32883050bbe) (w 0x12a43d981d48223 0x1f8a172c007111a 0x166c53a84971a42 0x135c0d183f5080e)) (q (w 0x28144be87f9098a 0x1f642f4850712e6 0x159c60287d50fae 0x141469f42f98952) (w 0x26c1c982f9110a 0x1c2c34b8111110e 0x1041828007111a 0x28e051822e8137))) (q (q (w 0x22340518569071d 0x28c08e81d48147 0x22441018891111a 0x1c41a870b0136) (w 0x90c4ce409b8082 0xe6c1cb85271962 0xbe45fd8bbb0726 0x1fe444281a30ace)) (q (w 0x6fc4ca84090d7a 0x21f425485e515da 0x223c4298887106a 0x1c2c02081e905ca) (w 0x1c04d81f9111a 0x22dc00e86d88147 0x32c416482430036 0x47c17c83930602)))) (q (q (q (w 0x14043fc88850232 0x21f438580a30a0e 0x7dc020888d106a 0x1c04d81f9110e) (w 0x25cc3c689f48037 0x14a404dc4c30083 0x2214358888f0147 0x141c28081bf0ff2)) (q (w 0x12a400d88910bd2 0x6e003888d0e16 0x22845348d791109 0x240c1df422f8952) (w 0x94c4ce862f0c7a 0x2ca45ca867d0cfe 0x1f340b1890b0b3a 0x1c3c493879b0f1a))) (q (q (w 0x1dbc4b989cd0ea2 0x2eec26188950eee 0x1ac40cb852b111e 0x14040df87f9110a) (w 0x12a444385e90a0e 0x2064117889110fa 0x1c2c003801b111a 0x1e342b48bd684a7)) (q (w 0x22144478a7312e6 0x177c0df89890d62 0x2064117889104a6 0x223438584a90036) (w 0x1b800e 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(2,139104932921537),(3,455616644585834438787806699572),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,455613015484076825067641118772),(20,10920940892388331790341),(29,8707908162161353261224),(30,76171071275208273185276037),(32,1535780805422014489),(35,572010483352567861),(38,1468220762757849127),(51,3300654586388159879863221498903696558469988356),(52,19948751844240868136501252),(77,29319845718424222372667412),(81,37782510923167363691126804),(92,12544200348019135275027),(93,130869245478018421174206483),(96,42540468498600943404209442936702910616),(100,7748447747163028619411),(105,15973802199),(114,8781695141205238923414),(118,207993875794555023565875363844),(128,1130524467044843668),(135,954862087519273109),(136,76775977064510340285644950),(137,139653010940118),(161,1148557009912299708),(171,262463237744553761983627837444),(178,62870636581021727692275848),(187,9187550532977523703905),(188,1540282755446358023),(200,175926222905361),(210,1585320401457127441),(219,959366238378991749),(220,7748752081750438496603893685411872),(221,12618613370846498709529),(222,140204713033921),(223,140754200363177),(232,1315075283132653572),(233,1315079681447600132),(234,136901277679640),(237,29319919505400513855406097),(243,810742502202318980),(247,1324114368627269638),(249,70124486727690471777304711),(250,1040433780048076967),(257,9408668234492650209430),(265,1783483730917580844),(268,70124486754712069675851909),(269,1035925232752582793),(270,869295895099072681),(271,6936791021115222950025),(280,307041168638452088749129302044),(284,572025878662881333),(286,2150158270771006118245676664365102),(288,102266259734690),(291,114859759342597481028755488),(293,7464233776522854857858349510787138),(296,520014597561169292389696131424202132979740),(298,1139538264241610925),(309,67798091974239577311694488451628417072),(311,214020291254243630300654520572190951057104303491694596),(312,1720444884831576111),(320,4612122914324513988628),(321,13825794191),(327,4237604392511168453233986788262312308006502404),(329,37480722203628425615786028),(332,27038962371691805898150786875138827040799370395652),(335,120960574963860),(351,76472380379406792505098386),(360,114859316620739711664037924),(379,9187550532977523703934),(399,869294245831483545),(400,1148554809747972277),(405,101715093749800),(406,12655038448898946088998),(412,9298023808193998979227),(415,124258908332187),(416,4686035998007800537158),(421,1441220604597854240),(434,9187347842402828124212),(435,115457101669565911605338145),(436,307041168527758110209454997532),(437,7121271974300468134024),(438,631417429234169230792559165597),(440,851279847053607069),(442,1139514621251829917),(450,1139514621721690274),(463,210015244501051),(466,1148524020670759074),(469,9408978994412817498272),(472,7121294493948677791906),(482,77378373745326614956474513),(489,4612176960270029594628),(502,887298196832829572),(503,896305396087570564),(504,950348591616016516),(505,124804368744580),(507,178125984538628),(519,1468220762757849094),(520,262474119257666047147430658054),(525,8043748802220791185540),(530,1035945575865442438),(532,129755728085129),(536,13208422760010325221414),(542,15053020595190753755202),(544,923326993851793540),(546,932334193106534532),(548,986377388634980484),(549,29319919527907518755242016),(550,119860593524899),(552,14021056788617746849869),(559,1639378441399410732),(570,8701468188776658409987367395074069),(573,56831393532348856878730946588411346964),(577,1126004373065261210),(606,981902380739747986),(616,1044959372659425429),(617,1022438075987951764),(623,136904230830164),(624,11806479192864883712025),(625,1860056471401291838),(631,139103389237435),(639,38387896242240905932324934),(649,6937425968304303818204461253468180),(658,9187541499386298441892),(668,89464347790445215033270289),(684,1135030266232471708),(685,106390158035979087915786269),(688,122408425186410819356295234),(689,1585320401323122720),(696,1720444884026613847),(707,77380661434347724711051454),(708,1148557009912176828),(709,9445881510650816430255),(720,130857454854319),(721,77379554490089513994952861),(722,26643054691),(734,108207346826211459544408102),(735,108202919607636519172038694),(736,1044962119492452527),(737,19647258394216945212899348),(738,562996686222671901),(760,115465033918169381509677135),(761,46525130010744942251767831227258896409),(762,1010265462141159845005571407904),(763,15089828501747556081668),(764,517249969098023311461261407400700556984364),(768,1639378441399271468),(773,138554371571884),(783,139654017630414),(784,131407076245678),(785,139654017433774),(789,115465033918161135642271766),(793,103366241099924),(803,4686036001307006566432),(817,1720444882952626235),(824,1144052860663316666),(829,2150175605558518084890695901233196),(833,1153061709319880894),(834,1157564759124410465),(848,1720444884831887425),(851,77380661420840224095264902),(871,1585320400987488321),(872,1751936540138848260),(873,1121513967375269952),(874,12580972226334580670496),(875,1751958533056086060),(876,1823994134176776196),(877,1842008532686258180),(878,9298280533713791295624),(879,15385147558008749203476),(880,1535763211088166944),(881,2810177),(882,10330415389651463372805),(883,3547445),(884,15790975927630359339028),(885,11806353092076257017881),(886,548888),(888,15089778950056423038980),(890,3481873),(891,3547409),(892,136904633532440),(893,10330559509787811454981),(896,139652338819167),(898,3514649),(899,3547417),(901,455613015484076825067641012245),(902,3514653),(903,3547421),(904,3383583),(905,3547423),(907,3252517),(911,16913375373),(912,2892073),(913,1720444884026638387),(915,3547433),(916,342311506039324676),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(921,1878099459092267090),(923,1873533183275270176),(924,9334881263145949913236),(927,2150190453584585897409895756611588),(928,623996741465658408674394505376),(929,139100368904345),(930,10330361346455935025169),(936,3547457),(937,218258158952452),(939,3252551),(940,3318085),(941,224305472905220),(942,3318087),(943,981897982156013608),(944,30830486412040401280090116),(945,954843394345042004),(946,136901949825159),(948,1134987379439861884),(949,1143994578694602878),(950,1044959372659425413),(952,1445673074249875464),(953,4612100396326377136148),(954,9445602263833815408807),(956,2810153),(958,1265544484197122068),(960,314468205850249235566319681574),(962,1144041311294529686),(963,26296940792479508129169412),(964,963850593599782998),(967,29319919505397767626555414),(969,29319845686888028388589600),(970,684627416702812184),(972,1008886589873487968),(973,3383655),(975,3481959),(978,572017632325673008),(980,1040435979876663446),(983,1337628469936914480),(984,3481969),(985,4686035992509906690073),(988,1860053722890649650),(989,51177427936563469212387987540404125700),(990,51177427936563469212387987541813526534),(991,136354073264332),(992,3449113),(993,136349710737540),(995,1873550777608962080),(996,1044962122311188649),(997,12581251468754743345222),(1000,1157564759124213825),(1001,9445872513899875238061),(1007,85771571437601),(1008,950360688592978068),(1017,186922681524277),(1022,140204712665261),(1023,828761848581095571),(1029,1720444885033345118),(1033,17181909161),(1047,136348636086288),(1049,9335065917328412917905),(1051,563000535318634528),(1053,38386973832971928358617110),(1054,9408668237791386419350),(1055,14942340133497879494722),(1056,1116972981131706408),(1058,1139538264241643693),(1060,123314344747336099095494722),(1062,14942159953224739758086),(1063,89464348038143194538647559),(1064,15973802153),(1065,1035926878865449012),(1066,2804215883863232135172),(1068,1535760461839237140),(1070,5192923331761277002917761473871892),(1075,77077802650529023699435670),(1081,1010265461440143036158426234912),(1087,19647332235236435579551764),(1093,96718677692073663508422681),(1103,137454121820307),(1104,38386973832974677137661972),(1111,32644834489234025563234321),(1113,77380587377133458709299360),(1115,14905541226988472623148),(1117,136349240836228),(1119,28412966877236173258014740),(1121,846777897163571333),(1126,945894393560854487196821405758),(1133,15385147574503235821645),(1139,115465624213968196417077286),(1144,55616823422432118175875205),(1149,119989023840511190087385094),(1151,123314344747336099095519298),(1157,12618036870511105556559),(1159,2892057),(1160,309514329740841444447195701270),(1161,104465954152598),(1162,1720444885033271358),(1163,1540282755446382614),(1164,12064648055249806393410),(1165,1720444882952806462),(1166,1265563178176659478),(1167,28412966809682178847457288),(1168,436896997308571656),(1169,1540284404713701401),(1170,11363577188362718978073),(1171,3383639),(1172,3416445),(1173,3121505),(1174,37783433354953239219109920),(1175,6789122479188067024919),(1176,1071984270166614182),(1177,1720444884832018494),(1178,38387453524886736060530736),(1179,66498963579883003948712076),(1181,1265563178176757782),(1182,1540282755446104086),(1183,1153061709319864540),(1184,12544348973408069525524),(1185,3383679),(1187,11363568183911840456729),(1188,1148557009912430812),(1189,1157564209166024768),(1190,1157562001754161216),(1191,12080283700),(1192,12885590080),(1193,1253460),(1194,10201235480),(1195,688152),(1196,16644251744),(1197,1253472),(1198,786456),(1199,1148557007965921468),(1200,3468402264857574031380),(1201,140754200355000),(1202,1157565308677881920),(1203,38386973855493775927328800),(1205,38387896273767753061204000),(1206,38387453493361538668937248),(1207,141295700901952),(1208,272378244514564324466885181462),(1209,3416405),(1210,2892117),(1211,15637610520),(1212,29319919527919614859722784),(1213,1044962122311327910),(1214,3514721),(1215,2892097),(1216,19647332235247982129446932),(1217,1878030185027371028),(1218,101709120864280),(1219,37782326446705681365180436),(1222,1153061709319864508),(1223,1544804497686536240),(1224,1148557008301686972),(1225,869296994543542434),(1226,12080848948),(1227,6198795141428650868776),(1228,1860056472475066393),(1229,1116976830227316788),(1230,262470492037476332793191841836),(1231,846777897163399315),(1232,959370087072440467),(1233,37783433305411992103944221),(1234,15237582613719651237950),(1235,855785095612801159),(1236,104465953898643),(1237,9445872513898734067869),(1238,77380587498732848208527522),(1239,3416373),(1240,29319661241973535297241117),(1242,1535756613347213332),(1243,25692699239112873404039188),(1244,14362550358),(1245,1253462),(1246,37783433282889047305846804),(1247,1139511872942481556),(1248,855785096015585430),(1249,140200551743650),(1250,3137857),(1251,1724914395571945504),(1252,1391648023012311072),(1253,29319845709414273399390228),(1254,3514709),(1255,1148557009912398008),(1256,9297843613625530097688),(1257,1153058409375244457),(1258,1044936279962443912),(1259,1720444883154198590),(1260,116010826121366),(1261,1711436586065240109),(1262,15384967400829514850324),(1263,14093884498193163231319),(1264,38388006922689403593031712),(1265,703187724824897537175839735820),(1266,12349366422),(1267,77380587377133459179020441),(1268,14093884498193632993367),(1269,53198639728292136364343429),(1270,136901613223960),(1271,7121289990348647751840),(1272,9482747966750613733440),(1273,3121473),(1274,1585320401323089945),(1276,127558517170340),(1277,1387154318989631508),(1278,1441187618913329184),(1279,314466089824205014045408100372),(1280,1585320401457348673),(1281,869298644079460514),(1282,3449175),(1283,4686022481711024578582),(1284,1585320401457291293),(1285,828761849185075333),(1286,1441221704109391904),(1287,12544348967910376710164),(1288,4612100396326712680473),(1289,1153061709319880926),(1290,1121498022241894424),(1291,8265010639265696841756),(1292,101167217877149),(1293,102770058298488782395449373),(1294,1135034664614461636),(1295,76171071437359852419358856),(1296,3449129),(1297,140754200363161),(1298,12544348967910376710169),(1299,37783433305411993916112928),(1300,37783433305410893599178784),(1301,9298203972522273767557),(1302,101167217803412),(1303,12618144956902162448454),(1304,633902376256405123706014400657),(1305,1589821251701588036),(1306,1139538264241840324),(1307,846777897163571373),(1308,1540284404713799702),(1309,38387896215219308503482400),(1310,572024229395562561),(1311,1139534965237235890),(1312,137454121795771),(1313,1724931989905834064),(1314,3121495),(1315,139654687866976),(1316,12544222866021097578525),(1317,3514711),(1318,3579091735399373381661),(1319,1148557008368713906),(1320,32039854985043497856811012),(1321,1139511872942481555),(1322,37783433354950489835978772),(1323,1139511872942481541),(1324,140204444229801),(1325,127558517104804),(1326,1148554809747972280),(1327,1711437685778513980),(1328,37782916796576829731733536),(1329,29319919527907518889558048),(1330,1148555905367113890),(1331,1544788004811014176),(1333,38388006841633956014825492),(1334,37783433354935644281241632),(1335,1720444884832018526),(1336,136900472635432),(1337,12544348966810663755796),(1338,1585320401456857105),(1339,1445673074249875476),(1340,810733700538114069),(1341,19647332181193240051105812),(1342,114860497212360430753120276),(1343,11400650838089163833364),(1344,1787965337157812228),(1345,140754200363189),(1346,140754200363201),(1347,14020088513049064480837),(1348,129757942939685),(1349,38386973855493776128655380),(1350,1585336894333091872),(1351,262468981064678267941168398340),(1352,10330361346455935041553),(1353,103366442524836),(1354,104466155503782),(1356,1144019871287615656),(1357,1153061709319749822),(1358,1148555359906676799),(1360,14610298737421724516418),(1361,136904701427878),(1362,136901815607429),(1364,1711436584052219964),(1365,15385147558010427047996),(1366,1589831148581290032),(1367,32644834489262066062721056),(1368,10330568516986596392967),(1369,2531609),(1370,1391629878721413128),(1371,1148557008301703358),(1372,240188176051521727687804821529),(1373,828761849185280148),(1374,103370500236973927715029079),(1375,11363577184513824161817),(1376,66497856775238581375606917),(1377,136901815607460),(1378,1139548159443697837),(1379,1585320401457250329),(1380,136901949825174),(1381,1139538264241578148),(1382,117657945956485),(1383,1531332180906229780),(1384,102767254974397362526109716),(1385,864776896871931929),(1386,1720444882952634419),(1388,1878051627853299732),(1389,3481897),(1390,1337586683192983560),(1391,27808430166941764950343700),(1392,633897540553135672388972970128),(1393,12617996332616565071891),(1394,8560118005452407775367),(1395,136353871487108),(1396,139654620504151),(1397,869298643609600157),(1398,272378244514514778272773226518),(1399,109413756452999),(1400,9150431838457100951686),(1401,139654017376430),(1402,66497856833789775383339156),(1403,70124818809616195329859720),(1404,77378373727307818400481437),(1405,13208422760010325221446),(1406,118209849352345),(1407,9445863475360981967008),(1408,1040435979876712623),(1409,32644834489262065861394464),(1410,1148524020201046182),(1411,1044962122310475847),(1412,1035944471051493460),(1413,633901771793477300343650123924),(1414,1044959369370869893),(1415,1022420481855627428),(1416,1022418282630906004),(1417,77380070868302694383476896),(1418,1067447680156934276),(1419,9371810781740125044884),(1420,131403989008559),(1421,9445881522744840306863),(1422,101167217893526),(1423,38387453479834795660148768),(1424,6789163015433339715732),(1425,945894395663963468229256208478),(1426,13577375654783514107952),(1427,1148555358832672879),(1428,1585320400853245984),(1429,101167016493119),(1430,9408668239440653861014),(1431,66497856797758229383905413),(1433,7859209291242790887558),(1434,684626311486185496),(1435,140200686035094),(1436,77380661434328480975593634),(1437,38388006850642804537008153),(1438,954848893111279751),(1439,66498779337645340180627590),(1440,1139516821281816738),(1441,37782510954692559136620573),(1442,1135011022027219100),(1443,136354877743145),(1444,869296994543485073),(1445,999919528229519510),(1446,1720444885033214017),(1447,15053020599039849799746),(1448,4686035992508765700128),(1449,138004548583588),(1450,1720444885033214014),(1451,10330320812410021150725),(1452,202317321011248),(1453,462804790350056342200316504162916678811652),(1454,3023129),(1455,136349240926345),(1456,1116998822943662096),(1457,4685909893919564873760),(1458,12987079838376621506589),(1459,12987079838376621940768),(1460,1585320401255964704),(1461,1261054627055607827),(1462,106115490029732),(1463,314466089898014508338383159316),(1464,9408956492909435797708),(1465,77380661434360918649176254),(1467,1116978477884252253),(1468,1144034165945630846),(1469,7674638256169058181253),(1470,1148557008100139198),(1471,53199119357155448965939336),(1472,106115624247446),(1473,1585320401323008032),(1474,119996218156275477900427289),(1475,2804215883863232159750),(1476,208915598762076),(1477,12986998773583396085792),(1478,1711436584052031547),(1479,103366241058964),(1480,106115490029716),(1481,1139542110049312935),(1482,1711436584052072507),(1484,869298644079050780),(1485,139101174407316),(1486,10367538570177045364744),(1487,139101174407332),(1488,168797668150216573936684183442075429158916),(1489,210015244607582),(1490,519972560299795235629690440237428496515116),(1492,37782510954693660796125206),(1493,1720444882952806479),(1494,108312969494662),(1495,257506036793989633953746812936),(1496,1441187618108071968),(1497,1010265461440143035058914607136),(1498,1589788262325731336),(1499,14905446628855839596585),(1500,981902380337037398),(1501,29319808824936074953621524),(1502,1148544911525953705),(1503,1589840494832894014),(1504,1139547059999326365),(1505,117110941851805),(1506,1540281106178916377),(1507,1144052852139499615),(1508,38388006895683750760775712),(1509,4686035998008135876640),(1510,1148524018992881814),(1511,1148557009912430780),(1512,257506036793998641153001570312),(1513,1153060609606779053),(1514,12987070831177568526368),(1515,12987070831177568362525),(1516,103366442524835),(1517,1265564827913945120),(1518,29319919473846178935898120),(1519,1585320401457225760),(1521,29319919527918515347783700),(1522,9445881521098660233422),(1523,1720444885033402462),(1524,562167573797991605099480959979389916266540),(1525,139654017458350),(1526,1585320400517718048),(1528,9408961004756541432034),(1529,14020088513050138124341),(1530,981902380739747991),(1531,1441221704109490201),(1532,1540298698834763798),(1533,29319919527919614859411478),(1534,1153060609606516909),(1535,131404995559591),(1536,1148557009173881022),(1537,9924825746548594450498),(1538,1720444883556876350),(1539,1720444883556900929),(1540,33249297399069380650074144),(1541,309514329740872988338164072470),(1542,882806694182461588),(1544,62870636653085369849487496),(1545,9150292209824074612868),(1546,1153061709118160991),(1547,8560118009301034016903),(1548,136905037242564),(1549,959367887847833733),(1550,7859128219301800099880),(1551,136904701427847),(1552,69520355926838725850808488),(1553,1148557007496159389),(1554,136905171460193),(1555,262470492037476332790507159556),(1556,633902378470036933849577357485),(1557,1139547610493231288),(1558,17181909176),(1559,10810269458237556883522),(1560,77380661294714143345311906),(1561,828761849185149061),(1562,869295895300423853),(1563,140754200354997),(1564,4612122917624860639254),(1565,137454457340082),(1566,1261055727976554521),(1567,193520556818449),(1568,3579082729299630071830),(1569,1148545463832297679),(1570,9334881263145614286996),(1571,9445881514501254799550),(1572,11363577191111095369757),(1573,8560239617486827618436),(1574,1148557007965921437),(1575,12876304794493026664514),(1576,314466089639728557862922207264),(1578,1148557009912316094),(1579,1585320401457348633),(1580,8744680027829260558468),(1581,20605184100368234344513846969725632540),(1582,1585320401456799761),(1583,9335047910074916995096),(1584,633901773380077451713015414940),(1585,127006747730084),(1586,8560118009301034123397),(1587,138554371571901),(1588,13577299091389214629929),(1589,1914090322020401200),(1590,1153060608667254963),(1591,8560329682881567031432),(1592,1148524019798188182),(1593,1040432680939102358),(1594,7822122094977765023765),(1595,12148088980),(1597,1044962122311188615),(1598,981901280825409620),(1599,846779546632364201),(1600,103367843513969610435764303),(1601,15503769769),(1602,12885581888),(1603,38388006954232195318513696),(1604,38388006954232195318456352),(1605,8744747577974843482260),(1606,99517547618454),(1607,15385147560759206117436),(1608,981897982155882520),(1609,123709689569415),(1610,9445881522748464136354),(1611,77380587633858430155210914),(1613,6789122479188201341073),(1614,16040902799),(1615,1468229559052197894),(1617,3914965619491405717356738423931013),(1618,3468379745756368805908),(1619,3468379745758583398420),(1620,864795044384989340),(1621,14647012045846229434372),(1623,119687567288493311217205314),(1624,9187334327205899813014),(1625,99517748945029),(1626,9408965508355497230498),(1627,12987070831177568526401),(1628,1540300897388216345),(1629,1071984270166999175),(1630,1720444885033345086),(1631,1261021641035620360),(1632,1950072384023330824),(1633,8486358059002610696360),(1634,51177427995990032112928328846229807124),(1635,55616491367525793297137797),(1636,1148557009912397993),(1637,3468379745758583627801),(1638,15089914069593136472110),(1639,572013784034975792),(1640,2150190453584401461496005454520324),(1641,4612122914324849532953),(1642,20771337592410081520240230993746149422),(1643,1711436585126027349),(1644,62870046285209169761992837),(1645,3300654586388159899674493626128887334977028100),(1646,11806776430441095626784),(1647,2251609940426824538008949281472556),(1648,96716463884617087231197205),(1649,869295895099048086),(1650,99516943638678),(1651,139101174407189),(1652,11363487112520941248532),(1653,841824919413288674461464182788),(1654,9445881522748464136256),(1655,119688268305299409180672066),(1656,1135030259721953367),(1658,140204712902849),(1660,11363433064927097757716),(1661,1153061709118423233),(1663,138004548878532),(1664,9335119953376042066052),(1665,13577290084189959888937),(1666,981897982156111924),(1667,89464348038147043567673380),(1668,1135026966690889852),(1669,7139670653093488412284590183677956),(1670,8701416192574667034928528532701188),(1671,9408852893622244491421),(1672,101167217795220),(1673,9408708775686396313760),(1674,139644487065687),(1675,1914090322020597808),(1676,77380661434362018630697122),(1677,77378373745326615426252960),(1678,1153061709319471277),(1679,14020088505352482988085),(1681,14905446628856040955950),(1682,6198808639032118452264),(1683,8264952076524132671509),(1684,810733705034899477),(1685,17614096554156082120668584884350394414),(1686,12617949353),(1688,963871487273754776),(1689,2515281263158860604195441513873436),(1690,2150158270771006118245676999983148),(1692,9335065917327406284957),(1693,5571340099208631459860),(1694,462835196014521888904536679894824343715846),(1696,8744801638765108428936),(1697,6678405983748827086872),(1699,77077322904561673949225120),(1700,106115691282594),(1701,9371648620262064889941),(1702,628950011304280844876661334037),(1705,58035228558554230237429788),(1706,124807321944230),(1707,106115020120188),(1708,115465624394124825962799198),(1709,619027450555899340452879679642),(1710,115460902086188750801977396),(1711,3911115110478942609412),(1712,1720444884831682607),(1715,139653480300713),(1716,13577375654783513657391),(1717,626464157218677832465591206028),(1718,77378373727303970109784221),(1719,77378373727303970109759641),(1720,10939957300),(1721,9371990951566763212966),(1722,1116978479696093205),(1723,139104932864169),(1726,75263934175139729918673053),(1727,9187347842402828140596),(1728,76170886807767536089759877),(1730,8264843990133075779605),(1732,122406949266701350246432772),(1733,631424380225577112433927069828),(1735,9187289289557472182324),(1736,103672178109383346920153182),(1737,3732334787470925131543016362385433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613987,get4 s2613987 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613987 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27344a187cd04a1 0xd9429484c30ede 0x363c6be8579110a 0x21ec41a84a902aa) (w 0x9463618812845f 0x944442885313d1 0x12a4539876f1286 0x2582128c88d06ca)) (q (w 0x22142b382538a56 0x4440df81150d86 0x1a5c12885df03f2 0x20646bf887b111a) (w 0x223400d887b045e 0xc12003c70b000e 0x89c13d8841017a 0x8142f382190446))) (q (q (w 0xe140f881dd18ee 0x6e42b89051a5a 0x86618c830b1119 0x6545fd4007800e) (w 0x65c56f422f8ad2 0x94640688291aea 0x2bea172c18f17f5 0x181412042f98c1e)) (q (w 0x20a42958c4086cb 0x2c3c565824086fb 0x8ac13c838518fe 0x2142f3838d844e) (w 0x21040f9438f83ba 0xb1401c83ed0482 0x2c3c17385b11596 0x215c1028c7f05de)))) (q (q (q (w 0xf620f9c5e703ba 0x11a430544618356 0x1eda240c5b10b5e 0x27541c645058ea2) (w 0x33043c1438d83ba 0x17be35889d28a13 0x159424c84090f1d 0x1c2e2948ade8de7)) (q (w 0x1d9e44e86b911ed 0x344460687ff07d9 0xb962b482e4902b 0x11de31d84770c69) (w 0x35b240cc49d0fd9 0x145c2ab4839835a 0x22560658960910f 0x144a455c58d12b5))) (q (q (w 0x1cf44938705139a 0x4ea289c2d30e6a 0x1f3c3838903831a 0x2fcc3208512921b) (w 0x1c0718355121a 0x243614a8d688a27 0x44249cc40709ad 0x10244b8494583f2)) (q (w 0x17dc21e49698aea 0xecc34b86c692e3 0x77c1ff85b48d8f 0xe5469a49898bce) (w 0x634653887f0aee 0x22e428985ff1317 0x148c29980e306aa 0x26ce08a80071422))))) (q (q (q (q (w 0x90c45c811d1315 0x14cc29189b30406 0x22ac40680e31422 0xd5442b86c7120e) (w 0xb4a363c007120a 0x249c41f898b927a 0x1bf414e872f135e 0x170c1ca83990dfe)) (q (w 0x4740c6887f0276 0x38c4d9ca110a66 0x22e43638317101a 0x1b1e003890506aa) (w 0x77c1ff803d1311 0x1c144e6847a807b 0x11ee39a873d124e 0x8c4ee86ff0279))) (q (q (w 0x14043634989805a 0x274e3a88cdc8d8f 0x14a42548115045d 0x1b1c1d986cc93ef) (w 0x297c522891694d3 0x1a8c4984a458ace 0x297e0fc8c73060a 0x4ea500c5691401)) (q (w 0x2bbc1f74a979566 0x228607488a0953f 0x329a52fc5df14bd 0x26240e88719107e) (w 0x11ec29985ff05b2 0x349c4028a110a26 0xb2c102811512b6 0x1b1c458800706aa)))) (q (q (q (w 0x256c3d98804907f 0x14923d9c4a911da 0x144c2e185fb0516 0x349c402811d031a) (w 0x1ecc10181d912b6 0x1c1aa82cb107e 0x212c4588a690632 0x1ec50f45138d8e)) (q (w 0x16c42d783ed08d2 0x149657286510592 0xefc261802b04dd 0x1d443898973191e) (w 0x484091865d0cbe 0x2d0c51387970f1a 0x15a40ca8cb7045e 0x76429283010726))) (q (q (w 0x1f444f282030486 0xc641aa85e50952 0x29a44fb86ed0a52 0x1c2898cd30d8e) (w 0x130c015828e84df 0x10244b98929191e 0x25e43c681210246 0x6542b48cb7045e)) (q (w 0x9bc4088a5f100e 0xc641aa84a90472 0x27dc66986ed0a52 0xae0038a690a26) (w 0x329a11cc50714d1 0xa3e071826f8ad2 0x23ac0038239101e 0x2142015c6c70056)))))) (q (q (q (q (q (w 0x88211cc8f30c1a 0x176c637451383be 0x197e30a899c8a4b 0x2d5434c839f0742) (w 0x148c49487d913b6 0x25843bd8a4b0a66 0x196c0718579122e 0xf603f803c8d8f)) (q (w 0x26723d9c6c7120d 0x1b1a3e8c5330a46 0x1aec48386c7823a 0x1c45c88a3101a) (w 0x23b241fc02b0a02 0x226c40286b90d8e 0x256c41f88e91162 0x2412363c02b000e))) (q (q (w 0x1b1e01586c7129a 0x125c3f682b316f5 0x2ea441481830326 0x1f0c2b48c4117f6) (w 0x20fe08a85290952 0x12a441f82e51019 0x228c08a89050a52 0x22ea41fc6c70056)) (q (w 0x6a4478895b8592 0x20a41d48c71134e 0x20343428569149a 0x1c10284a9130a) (w 0x20fc01588a30d8e 0x26e071809a8d0b 0x14a400384a90d0a 0x1fea342c6c7120a)))) (q (q (q (w 0xac342883f8a0e 0x12a445285290136 0x26e363802b000e 0x196c4f486250cf1) (w 0x24a43ec85071022 0x245c5d4877b1496 0x14a426a81150e02 0x196c537880693ef)) (q (w 0x1f642838811128a 0xca42b489171496 0x189452a4a118d72 0x14a4254865b13d2) (w 0x29a62838684944f 0x130c06b80eb16b5 0x1f54025897311b6 0x201c53784ff0812))) (q (q (w 0x29a440889450cb6 0x12a44fb8a110ad2 0x26c35c8329000e 0x1b1c29486ed0d0a) (w 0x1e34513859293ef 0x130c3b789731286 0x203a508c5290952 0x1a144fb8a278a0e)) (q (w 0x28462b38a1093ef 0x684534c49d0b39 0x38c25480a2954f 0x9424c8a5095af) (w 0x63c528c1390b36 0x1c1c4b9878b098a 0x1dec49385270a3a 0x2b9648b89610f06))))) (q (q (q (q (w 0x22f407184a9022a 0x27dc56b896f0ace 0x2bee363802b000e 0x2bec4a28d9311e9) (w 0x2b5c4b785670652 0x1a1404d86b913ee 0xae003802b0d8e 0x26e4c983cb1529)) (q (w 0x1d6a342c9591019 0x347c07580030bfa 0x25cc4948c8f0986 0x32dc117878d0246) (w 0x14a41aa84a90ad2 0x241445188b90d0a 0x15dc49e4685800e 0x26bc493899d05a6))) (q (q (w 0x1bf41ca8399053a 0x4ec43f85c30dfe 0x26ca363c11d031a 0x38c48283551172) (w 0x1a1600388a30d0a 0x18823adcd6f1051 0x33ec3548bbd0b02 0x351c1c88a65058e)) (q (w 0x3a453589070752 0x346c4148b45068a 0x241442b82cb1072 0x25d42c943918362) (w 0xe4447445818986 0xecc10289850952 0x29343ad4391901a 0x261442b84a90ad2)))) (q (q (q (w 0xe4440683b3040a 0xe46342802b000e 0x20a429b818515bd 0x47445c87b28eb7) (w 0x1d6c42b8d0e8f67 0x1ecc08e80e30952 0x72463747b3920a 0xe443d986849073)) (q (w 0x28c4744685800e 0x12a41c880e30d0a 0x24f2051c905000e 0xac40943918aba) (w 0x6b41b6402b8146 0x1f2421782288147 0x1024613436d83f2 0x9dc5d24685881a))) (q (q (w 0x1f640c0869f08f2 0x114c3c18a4b0e26 0x12a441d822f122e 0xe740ca8b630ace) (w 0x11e624e86388303 0x23ca3d9c6970d95 0x77c29282271ab2 0x292c3cf87d90f86)) (q (w 0x21408a89170efe 0x140c47485670bce 0x1ece28187b292eb 0x269e4d383cb182d) (w 0x6a459088f11825 0x1e6c4a18b2291e3 0x23c44148a490ede 0x12a43c288f3134e))))))) (q (q (q (q (q (q (w 0x26ce47485670d2e 0x1eca4fbca4d1051 0x179c28189751366 0x2246b547b3800e) (w 0x1fb40d38b7b0552 0x1e2c3678497093a 0x8bc48b851b124e 0x3e42b488570952)) (q (w 0x1f0c2b48a4d1052 0x1c4bac1150952 0x28cc36749b38056 0x1fb4349849d0a36) (w 0x8ac1fa82af04ae 0x80c30281d90b6a 0x28ce33288570952 0x23a404289b30bce))) (q (q (w 0x1ecc4b789070d66 0x1ece406802b0ce6 0xb4c16a835103a1 0x203418b87b29367) (w 0xabc15482408f67 0x1cc45dd887294d7 0x2a562548351076e 0x25bc360856711d1)) (q (w 0x22da57dc6731146 0x1acc5744b318db2 0x2d162b4802b11d2 0x1b044518ccb000d) (w 0x1ecc5a2802b11d2 0x15c4537823896ab 0x22e457242398cc2 0x2e1a572c4a901c6)))) (q (q (q (w 0x2b925bac11f0232 0x1ecc5a28b55023a 0xd440c047b3800e 0x241c45c8181808e) (w 0x1d1c388817e95cb 0x1c2404c8191029a 0x2d8c36c8a810e5e 0xe740918351068e)) (q (w 0x60c0d387ed008e 0x241c45088291172 0x203204cc0eb01ae 0xe74602414d8a06) (w 0x1c262b4895c82ff 0x9045a782690e61 0x19643348605147a 0x215c45c86910d2a))) (q (q (w 0x32c04c8b208e23 0x2fec4ff8099822a 0xd441a387110a36 0x11c1ce8b63068a) (w 0x1c2548697032a 0x1c244ae87b30056 0x144a450c80d062e 0x7c43e1827f00f6)) (q (w 0xe241ba8203192a 0x270c2c3420390ae 0x263434886050a86 0x215c33282030a27) (w 0xc5c450890713ee 0xac00384a909aa 0x25742c6880d0f66 0x126c5f442038e12))))) (q (q (q (q (w 0x1652384c9d70b26 0x25cc2b4878d093a 0x6bc524852b0fda 0x35bc45988290306) (w 0x26142cac8570952 0x20344ae82031146 0x1ecc0158007040a 0x22862bc8ca68407)) (q (w 0xb4c2628d331279 0x26bc4b98927068a 0x241c37f86fd1322 0x634450813b15be) (w 0x12a40aa854b023a 0x80c07188b90ce6 0x275e474802b000e 0x2a844ee89890ea5))) (q (q (w 0x11ec29a86ff05b2 0x22e425482510276 0x65c1a980e30262 0x34f44ee447b9052) (w 0x1d243a9c9af12e6 0x33fc34649898786 0x24f24ffc60307f2 0x32a46248c97182a)) (q (w 0x19944c889af124e 0x241c28d86ff0dfa 0x47445082510276 0x23a44eb8829032e) (w 0x1ecc42b82cb0952 0x80c1d980e30262 0x80c147802b000e 0x33d44834251800e)))) (q (q (q (w 0x2152147c55d0af2 0x4e4262805d00c2 0x1dec38380bb12e6 0x258448b85350f06) (w 0x18608e80e30952 0x20a410188b9000e 0x60c41987ed1a72 0xc4414787b31166)) (q (w 0xac12888a310ae 0xcc412682308177 0x2ee05d88e88a6b 0x30618886650181) (w 0x60c0d581db0fd9 0x15a442b83111166 0x20cc12988289067 0x94e0718569023a))) (q (q (w 0x80c12888a30176 0x2ee01580070f66 0x141c69388a11009 0x19cc4a680070596) (w 0xac35e86b111da 0x1ac468a42038176 0x1ece01580bb0406 0x1c37681810405)) (q (w 0xac05d86bf107e 0x185c14a87a48303 0xd441a386d90e5e 0x2512419c0470246) (w 0x20cc10148558632 0x1c07580d70dda 0x2ec35f883f0302 0xa4c48641818056)))))) (q (q (q (q (q (w 0x166c5a784990e62 0x149c5f4878b0f56 0x2eec5b78351068e 0x12a40ca8047073a) (w 0x80c0158673000e 0x2ab40d2490d8f66 0x24324a2c49d054a 0x1afc41f81810dda)) (q (w 0x20420c0c02b0176 0x1ac40c0890d8a0e 0x32920c0c0bb0056 0x1ecc0c080e30346) (w 0x22724ebc0070406 0x245c08a88551646 0xc64493879b1286 0x21543c58ac690ab))) (q (q (w 0x60405d86bf0d62 0x275c4b787b30406 0x294251ec02b0ce6 0x1bf44498a3d0b22) (w 0x147429384c50f16 0x25bc42a876f0986 0x1ac43d989d70ce6 0x38c05d802b0d7e)) (q (w 0x80c00384a90302 0x2ea015c181023a 0x204a0c0c02b1026 0x474481402b8056) (w 0x2ca45b486848407 0xdd434847b389ae 0x224e4b188e290ab 0x288a481c9b50985)))) (q (q (q (w 0x45459149b58bba 0x249c3cd894309b2 0xc544bb865693af 0xe924bbc83f0a0e) (w 0x124454d4a238ffa 0x270c51ec6650d52 0x20fa563c60514a3 0x2a424bbc9770d7e)) (q (w 0x63c45f4a918342 0x2c8e0718b21823a 0x243c5a2c1a10e89 0x2c8253ac1a114ea) (w 0xc546164b558ace 0x245a5d3c6bf172f 0x2e7409e45098a12 0x4742bc8508973b))) (q (q (w 0x2ef60c288be9753 0x2c825f0c11d0af2 0xa141824bef8ad2 0x25dc0718bee981f) (w 0x305628b8d049827 0x2ef62ae811d1779 0x2e9c60985011135 0x21ec2f18a829827)) (q (w 0x2e8260bcba71826 0x2ca45b3805f0932 0x12a409f8bfb0b36 0x1e2c3c1870701c2) (w 0x2d9e2b38917124e 0x32c06e830f1aa5 0x21ec4bb8bef0ce6 0x305c4a58ba71826))))) (q (q (q (q (w 0x252e142862090f7 0x25de15c8b2b15a9 0x79a5d3c5070fed 0x145c3df4c1384ba) (w 0x2d044c6895f08d6 0x2a6c6008a3d0c36 0x1ff642b87fd074a 0x16b401a868702dd)) (q (w 0xc4c40646878b62 0x34ea613c87b182f 0x1ea40748c498a56 0xe046a48c539052) (w 0x9546a44c6f86fe 0x6a44f383dd04ab 0x31bc42b8a4d1052 0x309c42b880d0952))) (q (q (w 0x1ff448385670b4e 0x279e43d88f30bb2 0x2c2e0d480fb1615 0x31862d683f918c1) (w 0xb0465987c319c5 0xdec5858c610c0a 0x12fc2ec89e7111a 0x169c6138857101a)) (q (w 0x279e2c6887b11e6 0x9561ee825507c5 0x2d046a48b130b41 0x17642d3825506fe) (w 0x203447481b110ae 0x309c43d88f313ce 0x279e03e8cc684ab 0xc0410082c91176)))) (q (q (q (w 0x30fc3f64b0b860a 0x31860d489f69627 0xf241bf838118a5 0x1a1a1e4c6c111d2) (w 0x1c22343c3ff01f2 0x25cc384c9430f1a 0x314e25484c10ede 0x5ac33380ef02a5)) (q (w 0x314c28d869302de 0x2b2c2d6825f07ea 0x35241d182430c0a 0x1a1c3e18b0b0726) (w 0x169c2ec8a4d1052 0x1bb42548c610792 0x309c4798857101a 0x25bc36088e915f6))) (q (q (w 0x3be43d867304aa 0x31040a9c1151225 0x23a41e587431052 0x215c6a4416b8d82) (w 0xdec0b583d88793 0x60c0a98bfa82d7 0x23a425483c902d6 0x169c2ec88450d82)) (q (w 0x10740ff85cc82a7 0x1a1c16188bb0482 0x20a418f81a9133e 0x176442281530a56) (w 0x3bc446837b0b4e 0x309c4798857101a 0x95436088e915f6 0x34042d840ef90f6)))))))) (q (q (q (q (q (q (q (w 0x6c447441538b5a 0x9563fe890682d7 0x16c2161c0711175 0x8a21e4c3ff03ca) (w 0x30024cfc9d51326 0x27565118b410c36 0x318a565c61b0b95 0x164a585c3ff03be)) (q (w 0x23e40774c278f1a 0x11e43f640ef90f6 0xf8c1e287ab0516 0x215c2548c6113ae) (w 0x305c14789590c1e 0x9fc310428f901a 0xf6c51e8c0107c7 0x16dc14789070752))) (q (q (w 0x1dd415b428f982e 0xf6c1ee8305035e 0x3fc3e181e11a92 0x223442b8b9b173e) (w 0x23e405d8c17051e 0x16540b5428f901a 0x26141c7888d1166 0x3bc14785d510ea)) (q (w 0x5ae43d8857101a 0x1a1c0f483931aa9 0x1f643e188e7180a 0x1dfc5258d910f3e) (w 0x10ec0658ace851f 0x18e410d8497028e 0xf64182828b13de 0x1a4c3248152828f)))) (q (q (q (w 0x130c262851b07ea 0x352430280cb01f2 0x101c08a81471936 0x16dc1478a2f09b2) (w 0x183c36088e910ae 0x1eac3b788f90176 0x9aa0a3c4a913ae 0xa2c4b084c10006)) (q (w 0x5bc1ec89690a36 0x2240f683930c7a 0x30142b8869901f2 0x1e7c3ec87c311ce) (w 0x245c3bf8a4b1b22 0x23e405d88750c1e 0x292441487ab18c2 0xe25489d70ede))) (q (q (w 0xc1414581e90421 0x30446a4421187b2 0x734108821b8796 0x13146758527170e) (w 0x326c06584350986 0xc08a81230242 0x30fc3f68081028e 0x1dbc3c58a491052)) (q (w 0xb2c63089d70e3a 0x215c40686ed0952 0x2ec43a86c111d2 0x239a001cc1711f2) (w 0x2822090c79b1286 0x1d0c4eb88290f16 0x12a460b8003111a 0xe36088e9101a))))) (q (q (q (q (w 0xe4c1ec82b31625 0x292c3c587d9180a 0x12a44748c61124e 0x45447889f6828f) (w 0x22344d3814709b2 0x175443a8985071e 0x2bec47480030ba6 0x215c0b586c112de)) (q (w 0x21ec33984a9101a 0x29344ae400381de 0xc12077c4a90af2 0x6c414288e91892) (w 0x33d41d58ced0aba 0x305c0778907074a 0x215c5a0880d06fe 0x22341c0882901d2))) (q (q (w 0x3be43d800306f6 0x1b0457d8a4d11d1 0x12a4414888d01de 0xc1bd838110f6) (w 0x6b45f788e88007 0x51e13f85a081df 0x5ae5f7854b11d1 0x5ac0d8cbe11051)) (q (w 0x38c42b8147135a 0x3bc0d8416b8bb2 0xbcc6b941b181c6 0x5ac0d883df074e) (w 0x23cc00185d90b4e 0x23cc12a869710f6 0x1945d4416b90f6 0x215c0d883c50fda)))) (q (q (q (w 0xc0b5825501c6 0x1fb20b5c87b11e6 0x6cc2bc882900c2 0x22cc4748183035a) (w 0x215c45c831104a6 0x954030c00310f6 0x21ec479816b10ea 0x5ac184888c82d7)) (q (w 0x2f43d4421190f6 0xf740778b9b057e 0xc098887b097e 0x17642d388451a92) (w 0x844673887b10ae 0x21ec0b5888d11e6 0x5ae18e81f281df 0xe044148a7917c1))) (q (q (w 0x21ec07781f386f6 0x3bc4ea89070006 0x3be43d88f310ae 0x2bec0018b231119) (w 0x21ec108c6c111d2 0x9566738b2084a7 0x1b044748afb04a6 0x3be077887b0006)) (q (w 0x19a46a48b6107bd 0x146c34a86910c0a 0x215c284896100ca 0x6c408e888d01c6) (w 0x15e443d8003111a 0x258428d895e8363 0x9ae301898c84a7 0x33d42ae811d04a5)))))) (q (q (q (q (q (w 0x22340d8890701c6 0x32920d8c87b0006 0x7846a483dd0306 0xc6738b9f10ae) (w 0x6c42bc830910f6 0xea458d8c2084a7 0x23a2147c3090582 0x81414742bf8ad2)) (q (w 0x6c412989070b6e 0x5ac44641b190f6 0x21ec0d8887500c2 0x184060890680c3) (w 0x4c426a81b110ea 0x18643d88570006 0x95443d80ef0422 0x1b044748afb0006))) (q (q (w 0x18643d80ef00c2 0x21ec03081f30005 0x241c5de8cf481df 0x20a40018a7901de) (w 0x21ec030837b0702 0x1fcc15e8cea8007 0x3be55982d880c3 0x2b2a0b5c7071879)) (q (w 0x28d20d8c24103ea 0xc45141f387f2 0x1f4161400390f6 0x7d656a82d480fb) (w 0x84607181a317c5 0x94e33385430d25 0x1ef212ac54b1321 0xd9c5f1428f99d2)))) (q (q (q (w 0x130c3b789430ace 0x1b9c16c89030952 0xb0e25484c30eee 0xd9e64a861b06e9) (w 0x1c1c4b986fb19d5 0x1ef221ac7db0faa 0x1ddc0e5804b0dce 0x130c1618a8b12c2)) (q (w 0x173a161c5670952 0x186c64a447985e6 0xd9e1c483668b2b 0xad2341c6210d05) (w 0xad605980ad04fa 0x1a1e26a87011949 0x21723bac6170cbd 0x27fc30184671512))) (q (q (w 0x11cc134899c88cf 0x18145bc87bd8482 0x1a4434a86670cd2 0x26241a28351068e) (w 0x217642f88c11202 0xf0c1f289dd0e91 0x1a441a283e59312 0x47c08c885d0cca)) (q (w 0x27fc45f80030952 0x84428d85270bc6 0x12a400181a31776 0xd96334836490bb) (w 0xc150856910b9 0x26bc0bc828e90bb 0x9a43a38749124e 0x1fc41a283750786))))) (q (q (q (q (w 0x2f8c28d852b0d22 0x141c40487f5032a 0xa84254890d0cca 0x15a442e86ed0006) (w 0xb4c1c88c5482f3 0x1a445e983451386 0x2b7c4d789270a36 0x4740c686ff0dfa)) (q (w 0x1994280884b0406 0x257400184a9148e 0x4641f2417982f2 0xe4625485c3023e) (w 0x1a1a1f2c5f70275 0x1af435888ed0346 0x17ec31b46878006 0x1ac4343890c90bb))) (q (q (w 0x2b1c62f417982f2 0x1fd433286910d1e 0x2ca434284d68d0f 0x249c4be850b100e) (w 0x1d1c3a785870c36 0xe241e183af192a 0x1fd4343834506ea 0x6542838d291012)) (q (w 0x163437684a909aa 0x199428945878006 0x180c2a9868c8a27 0x3ac07185868d0f) (w 0x2434150856901ae 0x38c4ae80e30006 0x1ac4486458782f2 0x5e60bc80e30b0e)))) (q (q (q (w 0x149c34883450d8d 0x199443288710a36 0x12a40d18bbb0d62 0x8422c3c0e30006) (w 0x2e9c43685870ad2 0x12a40bc88790a02 0x1cb445b41798006 0x2e8c34c869d0c2a)) (q (w 0x161e32c81a3086a 0x12a41f387cb0fe5 0xd442c386908d1b 0x4641508391068a) (w 0x2eec28d8527023e 0x12a40d18211117e 0x161e34680030ace 0x19a430287bd1921))) (q (q (w 0x27fc34886950cce 0x202428d85270a3a 0xedc384469d8fea 0x130c5f1876f12e6) (w 0xd141a883470d3a 0x1a3400185670952 0x1a7600180471012 0x18343078c25100d)) (q (w 0x178c283869c8d8f 0x1ef43af45878b0e 0x1a5433386690c0a 0xd141a883470d22) (w 0x19ea34ec83110e2 0x1e341de859b072e 0x1d4c14a829d0e92 0x4644ff869d0722))))))) (q (q (q (q (q (q (w 0x2eec28d8527023e 0x12a40d18211117e 0x21c434680030ace 0x161e2f18587174e) (w 0xa841e086fb1661 0x142233dc7070ea2 0xa34ec11f00be 0x10343c047099142)) (q (w 0x25723afc5d503da 0x5e42c387818e12 0x28bc3bc820c8b0f 0x12602580490086) (w 0x1de628386c70f49 0x2e9c00182a101c6 0x38c4ae87bd81c6 0x10422c3c1790b0e))) (q (q (w 0x73424c8baf0baa 0x33ac517859b16ea 0x1ddc3c18797098a 0xd4421a8ba30cf6) (w 0x22fc1c885270232 0x68c108869d1776 0xa8434685670952 0x1e4422f8c6a886b)) (q (w 0x2eec5f187a3169e 0xedc36b8731152a 0x159c33984a90736 0xc1a383510d1a) (w 0x10d4150877888bf 0x164456c44358006 0x301449a8b1f0faa 0x19ee15085d50c1e)))) (q (q (q (w 0x1cc430a884917c5 0x13121dbc45f076e 0x1bf43b7814116ea 0x260234ec8bf0952) (w 0x250c5f48ad506a2 0xed432f845e8daf 0xe6c1cb868d06a2 0x1cc443943b58006)) (q (w 0x1d4c14e878d08bf 0xe5c1cd83b50722 0x47c08c869d0dae 0x8445dd88bf0a4e) (w 0x159c00184a90346 0x10d44388ba70d1a 0x12a41a883b68423 0xe6c1cb868d0ace))) (q (q (w 0x1c2440243918006 0x84635e82110a0e 0x1b6469186170f49 0x38c37680d701d6) (w 0xede3de8210876b 0x8441db85071a4d 0x5e60bc85870d7a 0x165c2cd85f711fd)) (q (w 0x1f044be813b0df6 0x1a42108c74b0e9e 0x315451e8589182a 0x1bac1e18393068a) (w 0x8421dbc1a30cca 0x1fe40d183b70ad2 0xa8443e8889132a 0xc0bc88611122))))) (q (q (q (q (w 0x10d628088848423 0x4fa108c1790422 0x2e842fb858780be 0x166c28e8499169e) (w 0x1f044be8b290b2e 0xedc070874b0e9e 0x19cc4ca87f90346 0xc150887d1112)) (q (w 0x5e444888610ad2 0x8460bc84350422 0xede38489950ff1 0x83410b85d503dd) (w 0xe6c38d88b7049a 0x4d41e083c30db2 0x2d9c3a78725023e 0x68c23a80d101c2))) (q (q (w 0x159c00182a10ce6 0x26d442987a48cbf 0x22241db865f0ff2 0x10d400182a110fa) (w 0x8460bc88610422 0x75435887091121 0xedc32f81d4876f 0x1af4442887d1112)) (q (w 0x218410886b11122 0x25f4367417982f2 0xe243028bce8423 0x1a441b28694876f) (w 0x18144e1436586ea 0x28f43414435979e 0x1a0e08c873e8cbf 0x2f4c1c5c3370715)))) (q (q (q (w 0x1e92346c6651322 0xa54691469d8542 0x654419883a8daf 0x1e8e30d85a08ef3) (w 0x1efc16381510685 0x181430182411386 0x67437047bd8d26 0xd92370ca4906a6)) (q (w 0x1ef23e5c8570f46 0x199442b87a306ea 0x6545f1851b0f7b 0x23cc2d38c430ad2) (w 0x1b8441485d30baa 0xc44688750542 0x2a523fac1790952 0x1ef2418c3c10732))) (q (q (w 0x169c2ec88339886 0x15a40ca8be30a36 0x21d415086e11052 0x5e42548003111a) (w 0x20ee3088cde8dc3 0x26bc4ee890b1989 0xf0c3a38749124e 0x11c2429c4a91776)) (q (w 0xfe42a984a50122 0x25f441848618c06 0x18d43db87b50ea2 0xd1c349883b0bf6) (w 0x149c429834506a2 0x6545f18bbb0a36 0x1fd437088f30ad2 0x223445c88f90952)))))) (q (q (q (q (q (w 0x5e443a80030542 0x1f2c34646e18cca 0x1efc2be853d1536 0x169c2ec84671886) (w 0x199400183b30952 0x241c37088e90d66 0x2b7a233c179111a 0x12a408e8ca71a66)) (q (w 0x5544ae80030ce6 0x2572346c8b911f2 0x183457647b5831a 0x32540f6840d0246) (w 0xd143bb86e7051e 0x1a445e984c504d2 0x12a42a5868d06ca 0x199442b88b911f2))) (q (q (w 0x23a435987b50baa 0x274c51e468d8006 0x152426187bf0eee 0x14f6359851b0a7a) (w 0x1a446548c970cbd 0x1a3441483530a7a 0x1acc23388f30f6a 0xecc25486e111d2)) (q (w 0xc150888d10ae 0x5e4483866510ea 0x310c5e087bc88cf 0x20a448385a70bb2) (w 0x14f60bc888d01d2 0x1526493897d0f65 0x15a4254871d0e4a 0xa6616782988d1b)))) (q (q (q (w 0xf0c3a385490e9d 0x15a40ca868d0532 0x12a429e88f30baa 0xc15088b911f2) (w 0x119c06b80eb10ea 0x38c4ae8179111a 0xa660bc888d08ce 0x159c6288b07163d)) (q (w 0x169c2ec8195073a 0x92a233c0030542 0x249c3d885911902 0x147439a873b10a6) (w 0xe44161828f0a4e 0x183c3af867b0736 0x159c23388f30baa 0x22e447c86730952))) (q (q (w 0x2b02125c0030542 0x22844ae40f981f2 0x21d400182990496 0x1362125c179111a) (w 0x12a41da8049131e 0xb3c2b382a111f2 0x21d412580470006 0x5e4001888d0532)) (q (w 0x223412580e312ba 0x146425e404982f2 0x2b54169424b818e 0x1d1c3a48943135e) (w 0x92c1a1428f8776 0x2d2a14cc2c71482 0xb040db42c38b06 0xd0e1608cb2836f))))) (q (q (q (q (w 0x2f121c8c3e9151d 0xf9c3b043b5895e 0x7160e28d308777 0xdaa1d8c31d0761) (w 0xc6452f436b863a 0xc8e191838e87d3 0x22ca1c7c6b9037d 0x15bc61f44678622)) (q (w 0x14f629b89868a33 0x10422a4c00d1945 0xc2c00d441187ce 0x26e1ea809a8037) (w 0x1a121b6c5e106d9 0x17b441d459187ce 0x19ee2578bba8bdb 0x2d6a060c6b50181))) (q (q (w 0x6bc2a446858722 0xb9608e82e48a93 0x307a370c5dd139d 0x175c4e7876b15de) (w 0xb041878a5714a6 0x90405f84ee8e3b 0x30942838b19021a 0x169c0f089cf148e)) (q (w 0x230c5498bd90bae 0xb0418784bf05d2 0x1b8442f410d8e3a 0xe142eb85c089df) (w 0xc3c27782c1021a 0x4742e1410d82f2 0x17061c986ea89df 0x9bc40846e18e9e)))) (q (q (q (w 0x140447685070e3b 0x5140e2473b8006 0x10d20e2cd7113ca 0x2c6c66181c51672) (w 0xb0418782cb0d62 0x5e426a873b038b 0x9bc001410d821a 0x1cee2548be2886b)) (q (w 0x19a452080bf0889 0x1ce45c98241154a 0x188c60f8aa30386 0x30944228b1915e6) (w 0xb0434b85d70b4e 0x5e40868781061e 0x27454c81648e73 0x350c648876500da))) (q (q (w 0xe1c4df886104a6 0x31a43f885fb092e 0x1eac3ee855b0c6a 0x1b1c4eb89450f16) (w 0xecc25485d50542 0xc3c00185670d2e 0x1e0421a86f90a0e 0x27608681790e72)) (q (w 0x43404e8709174d 0x43649c85c8813b 0x204c358871d11d9 0x2746bb85070006) (w 0x1a7c1638b2a82cb 0xabc15486270482 0x1e2c3ec82290b36 0x1f8c4938a4b0106))))))))) (q (q (q (q (q (q (q (q (w 0x1e1408a81db122e 0x159c41a869703f2 0x20e20edc889000e 0x25dc3ee82d50106) (w 0x1b9c3c587d9034a 0x245c3c189271496 0x1a5c0fc8785022a 0x18c410842538ace)) (q (w 0x183c60387a50fb2 0x20240c08253100e 0xc642f480030a0e 0x1c244ae81d50e12) (w 0x1a0b2c165013a 0x166c5d1869f0c4e 0x249c525878b0fb2 0xbfc08a8393122e))) (q (q (w 0xb2c16081f90f0a 0x10cc2da41d58ace 0xe340ee86890423 0x17a419281bf1a5a) (w 0x10ea04ec09d02ca 0x15e40bf4165882e 0x203421a88e882ff 0x22844834253813a)) (q (w 0x27440682a98006 0x17a63268306886b 0xd92154c09d0551 0x146c54d847b075e) (w 0x2b7c2ae85730aee 0x1acc3da811d194e 0xc42b84a90552 0x2034129858d11f2)))) (q (q (q (w 0x1c42129c09d111a 0xd1c1a8851b0d96 0x11c5b18b6f068a 0xecc47c88e9032a) (w 0xc483839d0af2 0x94c281809d111a 0x2144ba8a328553 0xc47c82510ba6)) (q (w 0x94c474831704a3 0xaa404e8049111a 0x2032129c2530a06 0x183c1dd42a9831a) (w 0x1764086447b8c2a 0x1d1c47989270b4e 0x2c7c1e0860d0c1e 0x19cc00d88750542))) (q (q (w 0x61c483839d0952 0x94c21a87431052 0x241c2bc8003013a 0xe1451b401b813a) (w 0x20341868c8d165a 0x27442b82c1023a 0x43608a801b04a6 0x20320c3c5a71065)) (q (w 0x9be001809d04de 0x12a4137874306f9 0x43604e810d04a6 0xc04e8ca71019) (w 0xb9c0f08b2c84df 0xc341a18b390f86 0xb0404e885704de 0x9be00d86b304a6))))) (q (q (q (q (w 0xebc4e183851a39 0x1acc137855d0d56 0x94c42b810d11d2 0x6e04e801b0cca) (w 0x7d204ec1970275 0x73416a410d935e 0x1d244a1810c83eb 0x2d9c40b410d8e8e)) (q (w 0x353406e881d104e 0x94e06589bf0ce6 0x1fc42b3852b17f5 0x26fc25482531022) (w 0x68c3f842538196 0x3614129826f833a 0xc3c4df8b17022a 0x5e400183b30196))) (q (q (w 0xda20bcc5070036 0xef414682970cc6 0x1f641ce81a30dd6 0x38c06e84750e9e) (w 0x23e400d8673101a 0x94e001856710ea 0xe741cf8bb7077d 0x1d444a1804b0db2)) (q (w 0x1e5c3c5896717f6 0x156c0ce852b068a 0x20a417480e701aa 0x12a418687430582) (w 0x22e447c801b0196 0x94c02480030ace 0x5e443a88e9120e 0x4fc02d843a81ab)))) (q (q (q (w 0x1ac461b81c481cf 0x3540bcc04909aa 0x9042ec87a2838b 0x94e4e185a70532) (w 0x1474293884f1741 0x474172868d0de6 0x175406880e10952 0x19cc26a825311e6)) (q (w 0x23e4332801b097e 0xe1c0d188571172 0x2e3c0e481e10006 0x32c4068d75070e) (w 0x21d406a80490036 0x2aec6c54253838a 0x215c18682c10686 0x6c065825306d3))) (q (q (w 0x7160e280d50092 0x169c2eb861917e1 0x7140bc88e884a7 0x5e628080d581aa) (w 0x281a0e2c617163d 0x95432c8907023a 0xc44683871356 0x20346ba80e30a96)) (q (w 0x5e406a801b0952 0x1f0c646838484ab 0xc34160834305d2 0x95442b801b0196) (w 0x245a12ac04902f2 0x15e41ce83c10dc6 0x241c406811d031a 0x1b0445182a10d66)))))) (q (q (q (q (q (w 0x5e406a825510ea 0xe7e218893286fb 0xc341a187c3162d 0x1acc00d80cb06fa) (w 0x5e406a82550d82 0xb1c53540498092 0x332206ac2ff0452 0x222402480070ba6)) (q (w 0x2c7a0bcc01b01c6 0x1de41ce86310c4e 0x174c18c89cf1022 0x1fe40c080d701d6) (w 0x65402486ed1012 0x6c69385690006 0x76c3ec8d5c84ab 0x224418c8475073a))) (q (q (w 0x15a4001819502f2 0x12400385d31a4e 0x6c12a80e31112 0x76e2e981be82f3) (w 0x1240718889000e 0x95600d81790d7a 0x95440481db0301 0x141c02481790d7a)) (q (w 0x6066a6881082f3 0x30140ea80830fd5 0x1f640ca8229034a 0x292c1c9827b0f16) (w 0x159c26c82ff124e 0xe146c2811503e2 0x18cc16089bf162e 0x32c1928d110952)))) (q (q (q (w 0x17bc00183b30036 0x6c0c0804902f2 0xfb20c0c5ef064a 0x1ffc1c683ff00e6) (w 0x6040bc41d5981a 0x60602485e50092 0x1241928d110645 0x6040bc801b0196)) (q (w 0xc5c02441798a02 0x6c44680e3101a 0x23e404c418182f2 0x241c2b380e3101a) (w 0x944474409991d2 0x12400d80e3101a 0x76e0bc888d02f2 0x6040ed809915c9))) (q (q (w 0x124001801b111a 0xe0bc88e911f2 0xc04cc30b0091 0x215c00d80cb03aa) (w 0x23e402480bb0ba6 0x1cc2001c00302f2 0x53205dc29d052a 0x223400d800301c6)) (q (w 0x26604c800382f2 0x12400d80cb1889 0x35d204cc0990006 0x6c00180990646) (w 0xe0bc88570092 0x183418383930d3d 0x4542e685cf0ca2 0x250c51784d9080e))))) (q (q (q (q (w 0x1a4200dc567124e 0xb1c0d840498c92 0x7e44e182ff0ca2 0x5361438d668133) (w 0x5e6101811d1275 0x186420a84791479 0x1624348854318fa 0x4ea0c0c6570cca)) (q (w 0x43437541b19276 0x46454b82d4821b 0x272467441d5857a 0x1b641cd88b71a46) (w 0x159c0d181d5021a 0x1cba086c06300be 0x6c20e2c8b7038a 0xa3a0d8c4b10232))) (q (q (w 0x1b6445b81c5068e 0x17c031810d0396 0x68c2b381b10542 0xd1c1a881c4821b) (w 0x76e48e813a838b 0x1cb464f850f09ad 0x1b5c0e242518eba 0x143c08f84d8838b)) (q (w 0x2692128c72d04a2 0x1bac58f874708f6 0x231a12ac5670346 0xc2e467828f8a02) (w 0xd141a98181103d 0x175c00184ef0d62 0x33a42b8845e8303 0x1c1c4d789430f2e)))) (q (q (q (w 0xe5c1cd86ff0dfa 0x159c0868b1f0282 0xa840c088d3021b 0xc27d88a91196) (w 0x606612860d0346 0x43615081a30219 0xc0c084fb0615 0x290425987be8303)) (q (w 0x90420a86690617 0x7cc42b85a10b92 0xff42d689f904c2 0x90218bc5d90b4e) (w 0x19943d18c430616 0xc5c306810d120e 0xff44fc85ad04c2 0x23e42d385d903e6))) (q (q (w 0xc46788571172 0xc8e27c88e88617 0x60400188cf0616 0x60453888748303) (w 0x2554001894f0006 0x1444b41818006 0xc2e556859a800b 0x1b9c4a1872305a9)) (q (w 0x28f21bec7970f16 0x243c09d44358752 0x47423ac59b08bf 0x1223cc18f0ad2) (w 0x60400185d709f6 0x13be4ea895e88f7 0x10ec056828915e5 0xd41be859b092e))))))) (q (q (q (q (q (q (w 0x54c30681c90062 0x17641fe831713f2 0x143e48385a7111a 0xf3c28d81010d21) (w 0xdf46a487a913ea 0x7241308037159a 0x143c0a985ad0c1a 0x17641fe831713f2)) (q (w 0x1ff44838a750fda 0x233c42b84d50b4e 0x203443a888d0006 0x406406818f0ad2) (w 0x16b41308acd0f51 0x27e41eb83cd02a6 0x169c28785d907fa 0x1ad400188cf09aa))) (q (q (w 0x21d457d8a750fda 0x20340c088a30202 0xdc597410188f6 0x17641fe89f902a6) (w 0x4020c0c5a70aa2 0x40623d880d031e 0xc5e00184f9119d 0x11ec080837d91d2)) (q (w 0xf3e48789f48203 0x11ee33287d3127d 0x166a287c6db169d 0x11f41dd41b98372) (w 0xef436b83c088fb 0x27e22adc8b70a97 0x2fe22f7c5a70bb2 0x348a319c6a10af2)))) (q (q (q (w 0x166c169861704a2 0x18ac5d5859717be 0x250c00d8797127a 0x1bf438389af124e) (w 0x159c08a813b0dfe 0x68c4e788d30f0a 0x231c44b85df0632 0x16dc45488cb119e)) (q (w 0x6fa30bc1f90006 0xfa4088468d8bbe 0x4ea088c1f90632 0x14445a743cf879e) (w 0x1bf449381ba87d3 0x228c0d1811d0276 0x6ee080861709f6 0x14fe29f854d0f7d))) (q (q (w 0x1536169864502f1 0x228a13dc27b0481 0x13ec474469f8406 0x253c08086170376) (w 0x183431541bb8006 0x1e2c2e789271286 0x159c3c7859b080e 0x1af635e868c8c2f)) (q (w 0x4ec37f89af0a99 0x196435089068a9b 0x233c2a286911322 0x15742a646a18006) (w 0x241c1c986650d56 0x1a841a28bf710fe 0x1bf438289430e9e 0x228c08e8203031a))))) (q (q (q (q (w 0x1bf22a6c6bd111a 0x15e4101817909c6 0x15343598907073a 0x4040dd86bd1146) (w 0x6ee35f868c82f3 0x12743f6882f15ed 0x135406089070c2e 0x215c0fc8311040a)) (q (w 0x20c4cf40c18376 0x3041c0836f036a 0x215c0fc831108ce 0x20ba060c1bb11d2) (w 0x26c30b8229093a 0x81433980c112de 0x215c0fc83110766 0x63c2ed81bb11d2))) (q (q (w 0x6ec04dc8e9023a 0x1f2458c8af28183 0x1a44024864d0b96 0x13c4ad404983f2) (w 0x267c4e082ff18ca 0xdbc5a083c707a2 0x13bc0fc83110092 0x215c36084670a8a)) (q (w 0x233c06085db0376 0x4040bc80030376 0x30614e88b68093 0x2af2080c51b13e9) (w 0xe4c30685cf1262 0x6c31f891b0d32 0x6e4a189270ace 0xf0a0a6c14d10a1)))) (q (q (q (w 0x348a060c3bd0182 0x3062ad80c1045a 0x176c00d41798db2 0xaec169422d83f2) (w 0xc024895686df 0xb6412283c28093 0x154442a43c786a2 0x5400c83ec87a3)) (q (w 0x119e2028401089a 0x37c09b805f02f1 0x1f6411c4137819e 0x126439682511496) (w 0x165c5ef859b0182 0x8b40d187470f16 0x16dc47c88b91146 0x4fa116c37d0ace))) (q (q (w 0x1bf409b80c11b12 0x8e606780df0e8e 0x249c4a1811d0c65 0x228c43a81a30472) (w 0x12411688f91172 0x4cc0bc422d86fa 0x5e606780df023e 0x1544348864b053d)) (q (w 0x129c14f42518702 0x233c128882889c7 0x12406d80cb0006 0x138c26c4251845a) (w 0x249c00188cf0aa2 0x2a437b879689c7 0x1fb40d581808a8b 0x47427186fd1522)))))) (q (q (q (q (q (w 0x23a41c0809b10ea 0x1b04467882915f6 0x36c11683b304a2 0x26e02480cb0006) (w 0x1374315805f08f9 0x47c2c34181827e 0x26e04d888c845b 0x4462ef8111037d)) (q (w 0x17020dfc4fb0135 0x1f9411480d50516 0x1e2c09f81a500b6 0x159c0d187470dfa) (w 0x444463801b022a 0x210c18c86bd03f2 0x177c00181bf112e 0x85a06ac09b0376))) (q (q (w 0x1c1456d874f19c2 0xa84088c13f0e06 0x604382874f026e 0x2e8c06780df0346) (w 0x159c26e83e71286 0xc1474137924e 0x18ac3138bda834b 0x33c06f81370302)) (q (w 0x250c49381a30ace 0x28840e5820c826f 0x1b6412a874b116e 0x4dc08f813502f2) (w 0x8e42ee801b03d2 0x16dc15081a50346 0x232c45480cf01be 0x1200dc00310d2)))) (q (q (q (w 0xc0df801b0bba 0x1606a80490136 0x2eda00dc003129d 0x26e1e183bd072e) (w 0xf42002c0050035 0x19942a8847b0b2a 0x35600289068037 0xa7a09ac0db1051)) (q (w 0x2b3418341378aa2 0x172c20e83ef0d46 0x194c32784b50f92 0x6c0fc85e1026e) (w 0x17c36c401b90ae 0xf0c09f83991a46 0x68c3a887070dd6 0x4442e9818682f3))) (q (q (w 0x1b3c24c83bb00be 0x5e43c187971246 0x6c43a82a1023a 0x37c06585b709aa) (w 0x22e447c8551019e 0x4d461188a30346 0x233c1be80d50092 0x35627d801b8006)) (q (w 0x144a088cbdb027d 0x1354147858d06ce 0x36c40f86b11086 0x6c00288d30092) (w 0x2234002c0d50006 0x14001888109f6 0x12625784d88037 0x6e00d800312ad))))) (q (q (q (q (w 0x28f206acd490f51 0x1df409d41359446 0x26bc493898a82f3 0x60609d86ff0dfa) (w 0x24f20c3c65305fd 0x5020d2c6fd124e 0x4740c040ef81de 0x7fc21085d08377)) (q (w 0x11341f841bf8c3a 0x8e6297859c83ff 0x9461cd828d0781 0x956537863f13ad) (w 0x8e2146c20105fd 0x313c29d42398936 0xd9e03185f6851f 0x1b921bec06316ad))) (q (q (w 0x249c0dc43bb80c6 0xa5c1e141b99286 0x12c208429786ae 0x2d3a1e8c4d709b2) (w 0xfc62cd85970a42 0x104606f80cf0db5 0x10ea12ac94304a9 0xe32226c5e707fa)) (q (w 0x179c4fc447b8bce 0x138e38084d888fb 0x6c2289c1151471 0x103426e452f819e) (w 0x12c4571453b823e 0x14e615185388a9b 0x247a1d1c3a30905 0x120e08f805f081a)))) (q (q (q (w 0xfc22adc39d120d 0x123431045878db6 0x139c14285c70b2b 0x1aac356864b0bd2) (w 0x23e427988d88b83 0x2b0c2d58bce8b8f 0x34b22e7ca831672 0x27ec26143b18762)) (q (w 0x1776071813a8ba3 0x1d4a282c5050c6d 0xc1a2efc645057a 0xc441405980b2) (w 0x140446e45e19102 0xc5e280831709da 0x233a2f4c57d19f5 0xea30bc4f90a02))) (q (q (w 0x32fa12fc5af04be 0xc63e462780ca 0x9426346339772 0x1e5c38380e10282) (w 0x172234cc78d12e6 0x4ea20fc619083e 0x2ada350c13f0042 0x199436546a38afe)) (q (w 0x2c234ac6950d26 0x941c841b38366 0x50426384c30086 0x1e9c30046bd8276) (w 0x175c2d846c18e62 0x1ea414380e48d8f 0x4ba36bc23303fa 0xcc50f412f817a)))))))) (q (q (q (q (q (q (w 0x14dc2548ade8067 0x70c0e385cc8dc7 0x1c46200860a8e13 0x1c76247849510cd) (w 0x296a391c0d711f5 0x16bc30581c70382 0x1d0e1898afc8e73 0x71c0e082350e71)) (q (w 0x103e48c840e846b 0x4c00b800d1175 0x8d62f182348e73 0x210c00184f30f11) (w 0xa845d7475393f2 0x5c3a9475d8346 0x71c0e08013001a 0x3639c82350bc6))) (q (q (w 0x4e152819f0785 0x19f20e0c19f0e89 0x13cc45d41c78a46 0xa965b48bb2846b) (w 0x17342e482850c45 0x1d162f18a1c8e73 0xfb422483f30f7e 0x40414f43f3888a)) (q (w 0x1d4e27d88ba8203 0xfca3afc11900d1 0x112411a87530c66 0xfce00684450882) (w 0x110624c855f12e1 0x322c2d9825d15e9 0x18ce0c68b508893 0x10ea3a9c63f09b5)))) (q (q (q (w 0x98423281e70062 0x2c123b0ca1d0b5a 0xb041848b3700aa 0x1dae00783f280ab) (w 0x128e2518c930032 0x27f20ddc0e30375 0x65c3bcc67f13e6 0x19144de477d86b6)) (q (w 0x1e0653f82d70c82 0xb464d7892905a1 0x1ea600185291211 0x16723d9cadd042d) (w 0xb443c647b58a5a 0x1ef61558aea85a3 0x249c3e787530cf1 0x9023a9c7350dce))) (q (q (w 0xb623e4cce3058e 0x19fa3e5c0db06c2 0x5ba1b1c3630bfe 0x1b1a0b3c1670672) (w 0x169c17b43398b4e 0x1b1e10983c085ef 0x3a3e9c5671791 0x1aa2209c41b0826)) (q (w 0x13cc2f0441b95c2 0x3922f0c88f09f6 0x39627286d715e6 0x2832272c5370ef9) (w 0x1b0c5cb47e3831a 0x16c423480328feb 0x1cea019c1df0b5e 0xf8c1ed473b8a52))))) (q (q (q (q (w 0xb943fc43db8d52 0x12a429482e487c7 0x2a4424e8bda8ff3 0x2bac1ef47fd8342) (w 0x1ffe39882a487bf 0x14a4254850707c5 0x201e25482e487c7 0xf1657c87bd0789)) (q (w 0x16723dec1930b39 0x77c23e445f88be 0x20ce485899c9063 0x20d6553897f0025) (w 0x183c3cd89431199 0x4d635a81349073 0xbee32982fb09cd 0x169c2ec82850b99))) (q (q (w 0x187e30f86230832 0x20ee164812b0605 0x3d625a80f5053d 0x5a2421c56f18ad) (w 0x19ac5f2416995d6 0xf0c1cc8cd4909f 0x21460d1834b0dd6 0x2922429c6651a31)) (q (w 0x1e5c37380e913f6 0x188a42ac78d12e6 0x13c3b1485f850e 0xbfa433c0bd005e) (w 0x6e2439c6af0c9a 0x95c13d41b98ace 0x21e6110827b866e 0x32aa43dc19d1345)))) (q (q (q (w 0x1164394487d822e 0x31ea440c4c50986 0x2b0c4824889883a 0x169c0f085af04c6) (w 0x217c2e548918bb2 0xa6417482f31386 0xbd406448a18582 0xc1a064c2c105d2)) (q (w 0xa1e0fe85a1050e 0xc1c24683371141 0x5c16085a70b9a 0x12e425a864b046e) (w 0xba217ac0c5017e 0xbce160833705e6 0x244c1b982df0901 0x192c11b85a70532))) (q (q (w 0xcde06284b9096a 0xcdc17982f50b95 0x35ca179c5a7017e 0xb04179865514ca) (w 0x8dc11d80170b4e 0x244c171848085eb 0xcf417a80c9017a 0x195419f86690676)) (q (w 0xb042d3823705e6 0x203427288748193 0x224446788291146 0x2b0c07880f301ee) (w 0x17ec13182ed16da 0x9040f088450b5e 0xb042d381f903fa 0x217a179c0c9002e)))))) (q (q (q (q (w 0x2fc18386550d4a 0x173424682c1017a 0x2f62d382f30b96 0x7842d7826305d9) (w 0x7cc333801885eb 0xcee2138a1c866f 0x195419b86710886 0x9043d18287018a)) (q (w 0x172c24680bd05ea 0x5c06482f30b9a 0x188a00bc2c10b4e 0x172c02b8421050e) (w 0x169c16082010b9a 0x1d8c0018788817b 0x169c1e48017017a 0x1da46a4828c817b))) (q (q (w 0xf2400b8d571122 0x3262d382c10612 0x804146c3c907dd 0x169c2e585c90386) (w 0xe146ad41c3802e 0x199430d89c30496 0x169c42280bd149e 0x2eb205ec1c30582)) (q (w 0x182c50e85af1112 0x299432a84bd0886 0x2f400b82c10b4e 0xe444483ec85e7) (w 0x169c0f082f50b62 0x173219bc0170582 0x70c2d3820115e6 0xfbc22287388387)))) (q (q (q (w 0xbcc00b85a70386 0x100c30541c3866e 0x70c0f285b10b5e 0x2f619b80bd0b4e) (w 0xa1c2e680570519 0xb042d380bd03fa 0xfb205ec00d002e 0x7940e1c5b10eda)) (q (w 0x172c2e4820107de 0x2f400680170b4e 0x70c0f283f2851b 0xbd426685b08387) (w 0x1a944e1865503c2 0x15c143830715e6 0x169c0e182010b9a 0x2f400680170582))) (w 0x108c63d40bd851a 0x16bc1b9860a850f 0xe45d6840305da 0x1cc5a707da))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,76473081297118850762317849),(3,6235476935654773530676),(6,163),(7,119860593524869),(9,1441187618913198097),(10,119860593524871),(11,127558852452499),(12,119860593524883),(13,1139537711398584407),(20,10920940892388331790341),(21,9187239715325478625365),(25,9298203972520327323781),(28,38552297602185903289108238772751974534),(29,8707908162161353261224),(30,138549807710341),(32,1535780805422014489),(35,572010483352567861),(36,1540282755714834454),(38,1468220762757849127),(42,140200686035079),(44,896320791397974151),(48,841824919413230144708872814596),(51,3300654586388159879863221498903696558469988356),(52,19948751844240868136501252),(62,136349710696585),(76,77077581330115491655917730),(77,1000352270494106844473351020576),(78,10330469431197724491796),(81,77077322904561673680732317),(92,12544200348019135275027),(93,1842030526073356337),(94,127558852722869),(96,122113314269300151913193504),(100,9298203975269710471292),(105,15973802199),(106,8523265057948509159574),(114,76775349875228878604533926),(115,693316547372087957579322564630),(118,207993875794555023565875363844),(119,18135842811238431282331656),(122,120960574529683),(124,66497856775238581711151237),(128,106393331384900059761664025),(134,172881721430954386683916996233185972133908),(135,954862087519273109),(136,29319919473846178935914504),(137,139653010940118),(144,15237582619218283315238),(151,963853893275656326),(154,1148557007093506210),(155,1139527817807241364),(161,1148557009912299708),(163,127558852419759),(166,139653480439977),(169,76473118397796776538341508),(171,262463237744553761983627837444),(178,8560226112736332939399),(179,5111711971772587458231506138464396),(180,544751954376560335575319789716),(181,1950106470964240409),(187,9187550532977523703905),(188,18135842874288826065534996),(191,1720444883556819009),(192,232759023736076107084845989908),(195,116011228922022),(200,175926222905361),(210,1265563178176503830),(216,3468379716618840866835),(217,68009752068149049088393352),(219,117110136447109),(220,124834577955048838641868832),(221,28412966877251568299933721),(222,140204713033921),(223,1040455772629491847),(224,10330469437794794242065),(225,70126036425336046155350150),(226,1000293939048493144324409040928),(227,14020088513048997437500),(232,1315075283132653572),(233,1315079681447600132),(234,26296092093637178211598355),(237,28412966809682178847457300),(243,810742502202318980),(247,1324114368627269638),(249,139103792021709),(250,11363433067675876753413),(255,65894242622850078675615876),(257,1261055728781828116),(264,129757942677641),(265,1783483730917580844),(268,12416524340),(269,5213094309532540199461927445995656),(270,869295895099072681),(271,6936791021115222950025),(278,10330568516987066195975),(279,3579082729299630366742),(280,307041168638452088749129302044),(282,118207298977924),(284,1585320400316006429),(286,2150158270771006118245676664365102),(288,102266259734690),(291,114859759342597481028755488),(293,117661972979867),(296,11806488200064071442464),(297,140204444541135),(298,124828379849043921597087831),(303,8707908162161353228429),(309,1153061709319610556),(311,702645111263600673),(312,1720444884831576111),(317,105016045478050),(320,4612122914324513988628),(321,13825794191),(323,1044962122311327879),(327,2515281262251981731506388558430236),(329,37480722203628425615786028),(331,11806208965891655467037),(332,75566202618122521378521275),(335,120960574963860),(338,1010265461440143035058579062816),(340,136349642924065),(346,515041091128496350622567727240),(351,136354475008087),(353,1148538315932745878),(360,13023964316573926596644),(370,436899747228958745),(379,1121527164670107774),(380,13208440781555660283974),(381,999917328065257639),(389,33249297399070480161701920),(395,2072801),(399,869294245831483545),(400,1148554809747972277),(401,16644743264),(405,101715093749800),(406,12655038448898946088998),(411,1044962119291084962),(412,136904701411492),(413,1135034664614461639),(415,124258908332187),(416,4686035998007800537158),(417,12147957893),(421,1441220604597854240),(433,1711436584051908637),(434,9445872497402972487837),(435,123615875086324775648419849),(436,1148554256569278612),(437,869294245227544712),(438,1040455771085996201),(439,1387141674538803220),(440,851279847053607069),(442,1139514621251829917),(446,10330361346456203501573),(450,1139514621721690274),(453,7084410015749225414812),(454,9335097437577800917128),(455,1148554809747972265),(456,32039670540121858879045636),(463,945894393560854487196821340198),(465,1126006022332702874),(466,1148524020670759074),(469,9408978994412817498272),(472,106115020169378),(474,188022595969049),(475,1148557009911914653),(477,10330415394599735599109),(482,77378373727300121684844689),(483,96725429056282854917668884),(484,127558516908165),(487,29319845718395081489301524),(488,6936846558568276579038940627583052),(489,4612176960270029594628),(493,5192928283521213328506563558080696),(495,633883637795466583818462560413),(497,75262273661880487138467892),(498,1012719580152844812904445411332),(500,123314344747336098826960923),(503,896305396087570564),(504,1010265461440143036156815343645),(505,9798992004),(507,178125984538628),(519,262470492332633250670230126598),(520,15089733919008555704326),(521,981902929958592674),(525,5192928283519848197382565734383760),(527,9408884439714182652111),(530,1035945575865442438),(532,129755728085129),(536,13208422760010325221414),(538,1153061709319626945),(542,15053020595190753755202),(544,17614238573116594117520286645661917188),(546,932334193106534532),(548,68312426258419626032734356),(549,29319919527907518755242016),(550,959381083128144008),(552,14021056788617746849869),(559,29319845686869884097708052),(560,58337681405931764137042065),(563,119861063303365),(570,29319919473846178935914516),(571,1657384043480211504),(572,436896997979660308),(573,1139511872942579848),(574,124259109511332),(577,31133308234798268361678855),(593,123709689569486),(606,981902380739747986),(616,1044959372659425429),(617,1022438075987951764),(623,136904230830164),(624,11806479192864883712025),(625,103372529486863891299975190),(631,9408979015305954599074),(639,38387896242240905932324934),(642,1445715960773869616),(644,28412966877232324765974536),(647,262472608100405034158728986628),(649,1540314092198879314),(652,193522570108945),(658,1040432680335081608),(663,3468379728164182761491),(666,307041168638461097597651427356),(668,10920940888539705581585),(669,12618036868861837647879),(670,4612068857384486019092),(671,1139547059999383758),(674,106690655276233193636855816),(676,58337533764408135539343493),(677,122113314174702019548717088),(678,1540282755445891091),(684,1135030266232471708),(685,139654620258367),(688,122408425186410819356295234),(689,1585320401323122720),(696,1720444884026613847),(704,29319919527918515348176916),(707,58488181990143065298071515038870454276),(708,1148557009912176828),(709,9445881510650816430255),(712,262474421489161483201370275844),(714,131407076188334),(720,130857454854319),(721,77379554490089513994952861),(722,26643054691),(734,108207346826211459544408102),(735,108202919607636519172038694),(736,9445881505704490549398),(737,19647258394216945212899348),(738,562996686222671901),(739,876630),(743,77380661434361466324426914),(744,102770058275970783923052564),(750,10330559516384881221654),(751,1032467684872914422983616004102),(752,136901278269492),(756,9445881521098324664513),(758,33551491928950896100589612),(759,15503892644),(760,115465033918169381509677135),(761,46525130010744942251767831227258896409),(762,1010265462141159845005571407904),(763,15089828501747556081668),(764,517249969098023311461261407400700556984364),(768,1639378441399271468),(773,138554371571884),(779,1843284),(783,139654017507534),(784,131407076245678),(785,139654017433774),(787,1261030437330010129),(789,115465033918161135642271766),(793,4686035992508765700121),(803,4686036001307006566432),(815,9445881522747927412910),(817,1720444882952626235),(824,1144052860663316666),(829,3579078225700204052500),(833,144296839149656700434263349706304727998468),(834,56494725384528361937416607972364173316),(835,1153060609606656157),(838,140754200354985),(842,76473708738658527365038268),(844,13023815693936053395461),(846,572017632325673001),(847,10331293679543891730452),(848,1261025489527685125),(849,1148557008301646014),(851,77380661420840224095264902),(862,56497869158019043824780075127055523860),(864,37480722275684918933962796),(867,119695462535472760259706912),(871,1585320400987488321),(872,1751936540138848260),(873,1121513967375269952),(874,12580972226334580670496),(875,1044962119492427926),(876,1823994134176776196),(877,1842008532686258180),(878,9298280533713791295624),(879,15385147558008749203476),(880,15791273167954880364569),(881,309511307094012310572627050516),(882,10330415389651463372805),(883,3547445),(884,15790975927630359339028),(885,11806353092076257017881),(886,548888),(888,15089778950056423038980),(889,3800466176182080241686),(890,3481873),(891,3547409),(892,136904633532440),(893,10330559509787811454981),(896,139652338819167),(898,3514649),(899,3547417),(900,127558852591779),(901,309514329408786528776199782420),(902,3514653),(903,3547421),(904,1135037412521058476),(905,3547423),(907,3252517),(910,77077212323189069018480783),(911,16913375373),(912,2892073),(913,14647097636781151133702),(915,3547433),(916,342311506039324676),(917,1783483730447679532),(918,14942340130748496445506),(919,1819512527466643500),(920,1842030525603495980),(921,1878099459092267090),(923,1873533183275270176),(924,9371990951566763475142),(925,37782510954693660795731988),(927,2150190453584585897409895756611588),(928,623996741465658408674394505376),(929,118210453332121),(930,1135044010463297732),(936,3547457),(937,93394131737687874263891990),(939,3252551),(940,3318085),(941,614065412204582456365148192788),(942,257520847020746148896355549192),(943,1764733055693061634021262897496068),(944,623991905836189448848448749733),(946,136901949825159),(947,9482747976646218530880),(948,1134987379439861884),(949,981897982155833478),(950,1044959372659425413),(952,1445673074249875464),(953,4612100396326377136148),(954,314470321581096005162735452204),(956,37782916774043986845573152),(958,37782916774043985570406425),(960,37782326446705681499455508),(962,1144041311294529686),(963,26296940792479508129169412),(967,29319919505397767626555414),(969,29319845686888028388589600),(970,684627416702812184),(972,1008886589873487968),(973,3383655),(975,3481959),(977,140203303690415),(978,572017632325673008),(980,9371513496330056687701),(983,1337628469936914480),(984,3481969),(985,257506036793989633953746829320),(986,12987070831176628936736),(988,1860053722890649650),(989,51177427936563469212387987540404125700),(990,1585320401323032593),(991,136354073264332),(992,3449113),(993,136349710737540),(995,1873550777608962080),(996,7121271970452378763414),(997,11363757328497979400217),(1000,2535563671855448907461402672087084),(1001,38388006895682650913603616),(1007,85771571437601),(1008,950360688592978068),(1009,1441221704109391897),(1017,186922681524277),(1018,16711950529),(1020,563003285574426649),(1022,3579091711206292111377),(1023,58488181990142461536291120857374621728),(1027,436899747228983321),(1029,1720444885033345118),(1033,17181909161),(1034,6789217063576334811268),(1036,136349106315345),(1047,136348636086288),(1048,124259109511301),(1049,3813571725788089097428966604677465285943738412),(1050,3579082717203525738513),(1051,563000535318634528),(1052,15237582619218283118654),(1053,118209849376915),(1054,9408668237791386419350),(1055,136902083084312),(1056,1116972981131706408),(1057,1585336894333091865),(1060,123314344747336099095494722),(1062,14942159953224739758086),(1063,9445881510103007060174),(1064,435582200996410978102041023924234304749593),(1065,9445881522747390787746),(1066,13023838211936069525533),(1068,1535760461839237140),(1070,1657454962382864432),(1072,139101979517073),(1075,954846144130785364),(1081,9408911456361728376998),(1084,472950223541155074972583215240),(1085,4612235510914549817373),(1086,1787965337627713540),(1087,19647332235236435579551764),(1088,102761830983042176242466820),(1091,8265145769249046364316),(1092,127558852821127),(1093,96718677692073663508422681),(1097,9445854485204156858464),(1098,5497553122913793253398),(1103,137454121820307),(1109,1843353),(1111,32644834489234025563234321),(1115,14905541226988472623148),(1117,136349240836228),(1121,846777897163571333),(1133,15385147574503235821645),(1157,12618036870511105556559),(1158,139654687866904),(1159,2892057),(1160,309514329740841444447195701270),(1161,104465954152598),(1162,1720444885033271358),(1163,1540282755446382614),(1167,28412966809682178847457288),(1168,436896997308571656),(1169,1540284404713701401),(1170,11363577188362718978073),(1171,3383639),(1172,3416445),(1173,3121505),(1174,37783433354953239219109920),(1175,6789122479188067024919),(1179,66498963579883003948712076),(1182,1540282755446104086),(1184,12544348973408069525524),(1185,3383679),(1187,11363568183911840456729),(1188,1148557009912430812),(1189,131407076245671),(1190,1157562001754161216),(1191,12080283700),(1192,12885590080),(1193,1253460),(1195,688152),(1198,786456),(1199,1148557007965921468),(1200,3468402264857574031380),(1201,140754200355000),(1202,1157565308677881920),(1203,38386973855493775927328800),(1205,38387896273767753061204000),(1206,38387453493361538668937248),(1207,141295700901952),(1208,2150158273491163044391430960373764),(1209,3416405),(1212,29319919527919614859722784),(1213,1044962122311327910),(1214,3514721),(1216,19647332235247982129446932),(1217,1878030185027371028),(1222,1153061709319864508),(1225,869296994543542434),(1227,6198795141428650868776),(1228,1860056472475066393),(1229,1116976830227316788),(1230,262470492037476332793191841836),(1231,70124818818631641123307656),(1232,959370087072440467),(1236,104465953898643),(1238,77380587498732848208527522),(1239,3416373),(1240,29319661241973535297241117),(1241,762659318182941565120581632004),(1243,25692699239112873404039188),(1244,14362550358),(1245,1253462),(1249,140200551743650),(1250,3137857),(1251,1724914395571945504),(1253,29319845709414273399390228),(1254,3514709),(1255,1148557009912398008),(1256,9297843613625530097688),(1258,9408979015304142626978),(1260,116010826121366),(1261,1711436586065240109),(1262,15384967400829514850324),(1263,14093884498193163231319),(1264,38388006922689403593031712),(1265,703187724824897537175839735820),(1266,12349366422),(1267,6789122481387425939589),(1268,14093884498193632993367),(1269,53198639728292136364343429),(1270,136901613223960),(1272,9482747966750613733440),(1274,1585320401323089945),(1276,127558517170340),(1278,1441187618913329184),(1280,1585320401323089985),(1281,869298644079460514),(1282,3449175),(1285,828761849185075333),(1287,12544348967910376710164),(1288,4686035998007800537108),(1289,1153061709319880926),(1290,1121498022241894424),(1291,8265010639265696841756),(1292,101167217877149),(1293,102770058298488782395449373),(1294,1135034664614461636),(1295,76171071437359852419358856),(1296,3449129),(1297,1148557006153965730),(1298,12544348967910376710169),(1299,138555176222744),(1300,37783433305410893599178784),(1301,9298203972522273767557),(1302,101167217803412),(1304,633902376256405123706014400657),(1309,38387896215219308503482400),(1310,1153061709319626942),(1311,1139534965237235890),(1312,137454121795771),(1313,1724931989905834064),(1314,314474552489432276285918773270),(1315,139654687866976),(1316,12544222866021097578525),(1317,3514711),(1318,3579091735399373381661),(1320,9445881522746383761570),(1322,37783433354950489835978772),(1324,140204444229801),(1326,1148554809747972280),(1328,37782916796576829731733536),(1329,29319919527907518889558048),(1330,1148555905367113890),(1331,1544788004811014176),(1332,1585320401322639377),(1334,37783433354935644281241632),(1335,1720444884832018526),(1336,136900472635432),(1337,12544348966810663755796),(1338,3579091711206292094993),(1339,1445673074249875476),(1340,810733700538114069),(1341,19647332181193240051105812),(1342,114860497212360430753120276),(1344,1787965337157812228),(1345,140754200363189),(1346,140754200363201),(1347,14020088513049064480837),(1350,1585336894333091872),(1353,103366442524836),(1358,1148555359906676799),(1359,7342632901535245418628),(1360,14610298737421724516418),(1361,136904701427878),(1363,1585320401322582033),(1364,1711436584052219964),(1365,15385147558010427047996),(1367,32644834489262066062721056),(1368,10330568516986596392967),(1370,1391629878721413128),(1372,240188176051521727687804821529),(1373,828761849185280148),(1375,11363577184513824161817),(1378,1139548159443697837),(1380,136901949825174),(1382,117657945956485),(1384,102767254974397362526109716),(1385,864776896871931929),(1387,4612122915425703338009),(1389,3481897),(1391,27808430166941764950343700),(1395,136353871487108),(1396,139654620504151),(1397,869298643609600157),(1400,9150431838457100951686),(1401,139654017376430),(1407,9445863475360981967008),(1408,1040435979876712623),(1409,32644834489262065861394464),(1410,1148524020201046182),(1412,1035944471051493460),(1413,15503532165),(1414,1044959369370869893),(1415,1022420481855627428),(1416,1022418282630906004),(1418,1067447680156934276),(1419,9371810781740125044884),(1420,131403989008559),(1422,101167217893526),(1423,38387453479834795660148768),(1426,13577375654783514107952),(1427,1148555358832672879),(1428,1585320400853245984),(1430,9408668239440653861014),(1433,7859209291242790887558),(1434,684626311486185496),(1435,140200686035094),(1437,38388006850642804537008153),(1438,954848893111279751),(1439,66498779337645340180627590),(1440,1139516821281816738),(1441,37782510954692559136620573),(1442,10330613552982870097937),(1443,136354877743145),(1444,869296994543485073),(1446,1720444885033214017),(1447,15053020599039849799746),(1448,4686035992508765700128),(1449,138004548583588),(1450,4685909891720541315092),(1452,202317321011248),(1454,3023129),(1455,136349240926345),(1456,1116998822943662096),(1457,4685909893919564873760),(1458,12987079838376621506589),(1460,1585320401255964704),(1461,1261054627055607827),(1462,106115490029732),(1463,314466089898014508338383159316),(1464,9408956492909435797708),(1465,77380661434360918649176254),(1467,1116978477884252253),(1469,7674638256169058181253),(1470,1148557008100139198),(1471,53199119357155448965939336),(1472,106115624247446),(1473,1585320401323008032),(1474,119996218156275477900427289),(1476,208915598762076),(1477,12986998773583396085792),(1478,1711436584052031547),(1479,103366241058964),(1480,106115490029716),(1482,1711436584052072507),(1484,869298644079050780),(1485,139101174407316),(1486,257506036793989630105254789128),(1487,139101174407332),(1490,519972560299795235629690440237428496515116),(1491,136900472274968),(1493,1720444882952806479),(1495,257506036793989633953746812936),(1496,1441187618108071968),(1498,1589788262325731336),(1503,1589840494832894014),(1504,1139547059999326365),(1505,117110941851805),(1507,1144052852139499615),(1509,4686035998008135876640),(1510,1148524018992881814),(1512,257506036793998641153001570312),(1514,12987070831177568526368),(1515,12987070831177568362525),(1518,29319919473846178935898120),(1519,1585320401457225760),(1521,29319919527918515347783700),(1522,9445881521098660233422),(1523,1720444885033402462),(1525,139654017458350),(1526,1585320400517718048),(1528,9408961004756541432034),(1529,14020088513050138124341),(1530,981902380739747991),(1531,1441221704109490201),(1533,29319919527919614859411478),(1534,1153060609606516909),(1535,131404995559591),(1537,9924825746548594450498),(1538,1720444883556876350),(1539,1720444883556900929),(1540,33249297399069380650074144),(1541,309514329740872988338164072470),(1543,1076464776895651990),(1545,851279296895164548),(1548,136905037242564),(1549,959367887847833733),(1550,7859128219301800099880),(1551,136904701427847),(1553,1148557007496159389),(1554,136905171460193),(1555,1873550777609060432),(1556,633902378470036933849577357485),(1557,1139547610493231288),(1558,17181909176),(1559,10810269458237556883522),(1560,77380661294714143345311906),(1561,828761849185149061),(1562,869295895300423853),(1564,4612122917624860639254),(1565,137454457340082),(1566,1261055727976554521),(1569,1148545463832297679),(1571,9445881514501254799550),(1573,8560239617486827618436),(1574,1148557007965921437),(1580,8744680027829260558468),(1581,20605184100368234344513846969725632540),(1582,1585320401456799761),(1585,127006747730084),(1587,138554371571901),(1588,13577299091389214629929),(1590,1153060608667254963),(1592,1148524019798188182),(1594,7822122094977765023765),(1595,12148088980),(1598,981901280825409620),(1601,15503769769),(1602,12885581888),(1603,38388006954232195318513696),(1604,38388006954232195318456352),(1606,99517547618454),(1607,15385147560759206117436),(1610,9445881522748464136354),(1613,6789122479188201341073),(1614,16040902799),(1618,3468379745756368805908),(1620,864795044384989340),(1623,119687567288493311217205314),(1624,9187334327205899813014),(1626,9408965508355497230498),(1627,12987070831177568526401),(1628,1540300897388216345),(1629,1071984270166999175),(1630,1720444885033345086),(1638,15089914069593136472110),(1639,572013784034975792),(1640,2150190453584401461496005454520324),(1641,4612122914324849532953),(1643,1711436585126027349),(1644,62870046285209169761992837),(1645,3300654586388159899674493626128887334977028100),(1649,869295895099048086),(1650,99516943638678),(1652,11363487112520941248532),(1655,119688268305299409180672066),(1656,1135030259721953367),(1658,140204712902849),(1660,11363433064927097757716),(1661,1153061709118423233),(1665,13577290084189959888937),(1667,89464348038147043567673380),(1668,1135026966690889852),(1669,7139670653093488412284590183677956),(1670,8701416192574667034928528532701188),(1672,101167217795220),(1673,9408708775686396313760),(1675,1914090322020597808),(1679,14020088505352482988085),(1681,14905446628856040955950),(1682,6198808639032118452264),(1683,8264952076524132671509),(1684,810733705034899477),(1685,17614096554156082120668584884350394414),(1686,12617949353),(1696,8744801638765108428936),(1700,106115691282594),(1701,9371648620262064889941),(1711,3911115110478942609412),(1712,1720444884831682607),(1715,139653480300713),(1720,10939957300),(1721,9371990951566763212966),(1722,1116978479696093205),(1728,76170886807767536089759877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613987 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe42d881e50469 0x1c240fe83370482 0xa1c00b82c10b9a 0x2f420c85a7017a) (w 0xe625b8a3e802f 0x188a05ec77113f9 0x2db211ac671088e 0xa366a48a0303c2)) (q (w 0x27f2179c579163d 0x20f458b42f5868a 0xfca19bc2c11576 0x200a19ec0f30206) (w 0x21aa1b9c8010006 0x5a1f6c8690006 0xc4c68940178bb2 0x1714074853c8843))) (q (q (w 0x120623385ac8847 0x237225bc5690895 0xfca266c8cf0006 0x316419c44e5883a) (w 0x175c2d384670902 0x2bcc11d867088cf 0xc14160832e8903 0x11544ce453d860e)) (q (w 0xf0c1de867f04da 0x2a02123c247172a 0xbda2e2c37d045a 0xb141f942f78bae) (w 0x199e17781e505d2 0x2f9a10ec3110439 0x1312352c91504ea 0x1ad421a470990b2)))) (q (q (q (w 0x152611b85488ec7 0x17a207cc1a701f1 0x124c38e41a78cd6 0xa361d3828c8927) (w 0x1b022e7c6b10b9d 0xd8421145e98bd6 0xcde68883368847 0x316a0eac0cf03a9)) (q (w 0x374371445388a6 0x91e5c4824681bb 0x2cc056827d0141 0x1b0658583f284fb) (w 0x1b8e3968d610e5d 0x1c7640780e3111d 0x22241f780c305fd 0x320c3c281f9029a))) (q (q (w 0x1b02061c00d0b4e 0x5441d143ef8592 0x270a0a8c66f15d6 0x1aec2d1466f801a) (w 0x1974286867c8b47 0x2d344e28bf68a1b 0x4cc50284d88d83 0x183c537896b0fae)) (q (w 0x188465a41338ace 0xbfa11dc2370476 0x16c23b8c3091a92 0x25ea3c2c5d907fe) (w 0x4f23c4c5a70bb2 0x16c2422c06301c2 0x10160ef840509a6 0x2b42179c39d05e5))))) (q (q (q (q (w 0x2ebc37f81c912e6 0x175459248598282 0x2c22184bc90bf 0x178c3278c4b0e8a) (w 0xe4c15984608e8b 0x31746028aeb0fde 0x14ac3c587d91056 0x245c4b089271496)) (q (w 0xc6442d821d023a 0x224628088eb0ace 0x1da40fb8073133d 0x194416482c70066) (w 0x203c38e88df1122 0x141c27983b111a2 0x242418c885b09f6 0xdb2019c5d3071e))) (q (q (w 0xc6432882c71326 0xdb410e8d6686db 0x216c1c7803311ea 0x1e5c0dc40338ba6) (w 0x24120dcc6fd0e0e 0x32c497421d8a02 0x8b437d8786871f 0x25cc3e084c50bba)) (q (w 0xec625487490e96 0x22045a789730f8d 0x8b437d81190bee 0x1bee33d84a90bba) (w 0xfd460c86071439 0x1bec37f8973098a 0x27f41a282990482 0x13545f185270762)))) (q (q (q (w 0x68c2d384a9097e 0x181c1fc8c188763 0x216c532866b1a12 0x25bc54246fb84a6) (w 0x1da64828697114a 0x17741d887050dc1 0xa8400b888f0e3a 0x203c08e818f0ed2)) (q (w 0x1bec42d88bd11fa 0x15a44828c250c36 0x21dc283821d11d6 0x33c21d8c9050ba6) (w 0x22940d18ca5043a 0xec42ea88f48dc3 0x175443b43b190ee 0x174c36486568df7))) (q (q (w 0x87448283b10766 0x203c38e810c8ed3 0x183444787690636 0x22f447e8c25002e) (w 0x1bec47a8877120a 0x87447583b11212 0x3262e980c8821b 0x8744758b551211)) (q (w 0x23d4064871d0762 0x2294283880f0df6 0x5a2064c905021a 0x10fc223861d0aaa) (w 0x106c57f82b6821b 0xea41f083dd04ae 0xc544b28c2c82d3 0xf8648283b1914a)))))) (q (q (q (q (q (w 0x1e2c0d58c5d0fdd 0x245c29589271056 0x12a40c1811d17f6 0xf844848567114a) (w 0x86a20dc21d11d6 0x2e4419e876500da 0x125c4158b99078a 0x216c5fd859b0a56)) (q (w 0x1e2c48283150952 0x8744758917124e 0x1e2c62e87ef031e 0x178408e8917124e) (w 0x8744758567120a 0x8740c788ea8437 0x106c10d80e3194a 0xf844848567114a))) (q (q (w 0x241210dc21d11d6 0x106e40783e18a0e 0x178c482421b8436 0x241400b85e08df7) (w 0x1e1e3838b848ed3 0x147429387831542 0x47417289170de6 0x68c3b488f50ad2)) (q (w 0x22f447e8507101e 0x87447589050952 0x2f423b4c21b10ee 0x7b408f87c780be) (w 0x13144858d0a911f 0x1c1c4b989270f2e 0x5040e686ff0dfa 0x68c33d84a90eba)))) (q (q (q (w 0x228659489709123 0x249c3c685dd1216 0x1ddc3b789730e0e 0x1bcc6af48b38952) (w 0x130c44085270232 0x224403188b3098a 0x1c740d1867b111e 0x23f447a83e1101e)) (q (w 0x23ac06484a9117a 0x1da416582a1043a 0x11e2440c8770436 0x38c10e88eb0932) (w 0x116c581488f8ed2 0x38c33d8d5f0a4e 0x1e3445085dc88b7 0x13143bb89730e0e))) (q (q (w 0x23f4031888f08b6 0xa8406484a9117a 0x68c071867b10ee 0x1da410e88eb0436) (w 0x116c2d3885888b7 0x23ac25481a301c6 0x1bec15080c9043a 0x220443b821b0ed2)) (q (w 0x2412064c905144e 0x1b84475421b8066 0xcc20d80e3043a 0x23f401580c9120a) (w 0x1a015c0c9120a 0x23f4064802b0436 0x20ac29582e48067 0x2c3c2838371101e))))) (q (q (q (q (w 0x23ac254885b0dba 0x8ac1138279043a 0x24142f081dd064a 0x32401580070ba6) (w 0xd1441a400791fa 0xb1441582e70a56 0x205419e880f0fde 0x1cc042808307e6)) (q (w 0x22940ee800700fe 0xc9410e88eb0066 0x2414064802b0bc2 0xfe46a085ac800f) (w 0xce65783f08057 0x3260768a810db6 0x30a210dc2c10605 0xd9c0a0421d86fe))) (q (q (w 0x2d3c3da42798276 0x17d42b2855f087a 0xd9e24e87bc85cf 0x1b1a05ec11d0179) (w 0x2e141094371970a 0x135c203873886ff 0x17d6390853888b7 0x1b1e21f84470aa9)) (q (w 0x6741ad85310f25 0x14a425484c08dbb 0x157c25789788983 0x22141f185e08dc3) (w 0x13cc441894f0a02 0x96c21443e3911a 0x2640ec82230a4a 0x2660fc8c830bb6)))) (q (q (q (w 0x29020d3c6bb034d 0x1672214c24114ca 0x91e298835b048e 0x4742a686a10b21) (w 0x14962b4818f1246 0x5a22f0c4b5053d 0x28e35d80a3078a 0x213a0b4c2651629)) (q (w 0x288c5be4265888e 0x1c8650183e28df7 0x2a1a3b4c37b07c5 0x19ac355445988b2) (w 0x2c3c26882ee8d57 0x134629588d085df 0x245434d847f0dc5 0x25cc3128c2688ff))) (q (q (w 0x189629484c314aa 0x532371c58516e1 0x2660fc82ff0132 0x29ba0a6c01707c5) (w 0x18fc51442f985f2 0x1e344b983611492 0x23423c9c5290b3a 0x9923dac8df000e)) (q (w 0x14a426142658b06 0xa0607182808f7b 0x1c2c37f86451305 0x1cea385c0e30bba) (w 0x12c0ab47ef8ace 0x28ec1af834f04ea 0x32245fd80d701d6 0x1fbc4b3865b0fa6))))))) (q (q (q (q (q (q (w 0x12e29484a90ace 0xfca0abc30907c5 0xfca184c12d0256 0x29e463a47d3824a) (w 0x13c18247ef87c6 0x2f0c1f1481580a2 0x14a4298881e909f 0x104e20984e690b3)) (q (w 0x280242dcbdf051d 0x1ae431148818f1a 0xce438885ae9107 0x1c460f385d70b4e) (w 0x1de4235818302cd 0xec2fd871f0c16 0xf0a0b3c3e306aa 0xd1c49245058a0a))) (q (q (w 0x944691809a910b 0x250c4f488c48137 0x223e2838800911b 0x19ac12984670031) (w 0x8cc2d3889f046a 0x119e00b8711046e 0x12ee33584bb1875 0x10a40f380c51961)) (q (w 0x306419c86071386 0x1e8c25d801907f2 0x5c2eb85a704a6 0x182c01d42538592) (w 0x347c49585968977 0x1c7c131816d10b2 0xb442cb47118bf6 0x9740b6885905a3)))) (q (q (q (w 0x1c442d7825f0392 0x155438081950976 0x31c3a280bf07f2 0x1ed41aa85d70b4e) (w 0x1634364868d09f6 0x97600b83e30766 0x8dc39c843f0975 0x97432a86710902)) (q (w 0x175c2d38177002e 0x1634364868d0592 0xcec39c425d8766 0x94c12e84470886) (w 0x175c2d3888907e6 0x234a12ec4f3001a 0x68c6698a6d0cb6 0x1fdc0b387f084bf))) (q (q (w 0xecc2948cd30846 0x1e8c214416787c6 0x200443482a104be 0x78c01b85fb02ce) (w 0x1e143a287b51832 0x13ec58584f307fe 0x169c006825d0a0e 0x59e00b83e30bae)) (q (w 0x12740e08b5d0c6d 0xdfc375425d8542 0xd443db87510e0e 0xa8445685050c6e) (w 0x22b43c3425f8346 0x2afc02f8ab48677 0x1ddc26286450722 0x12646af8aa10676))))) (q (q (q (q (w 0x3c285825f0936 0x68c456801d082a 0x97e30688c501c6 0x19a41d683450531) (w 0x128412086230a0a 0x173421d81fd092e 0x38c12e87e704be 0xdcc46282a10346)) (q (w 0xc42fd84f307da 0x1e1460c81c903c6 0x340bb860d07fe 0x59c2eb81f30036) (w 0x97600b83e30b4e 0x18341f6869d11c1 0x94c27980170036 0x340bb825d07e6))) (q (q (w 0x169c2eb888902ce 0x2c2c4e780c284a7 0x59c2eb82530632 0x94e5ff80e48187) (w 0x5c00d85c70185 0x30e27d850702ce 0x225a0b3c0e31281 0x6c45284fb15ae)) (q (w 0x20fc00b83e30262 0x97e279889884bb 0x1c2a12ec0c304ba 0x68646287e70342) (w 0xa662948753157d 0x21a43f285670ff9 0x2bc0d0829913e2 0xce43da842f0392)))) (q (q (q (w 0x119438f840701ca 0xae408a85fb08d2 0x1b5c01d84bb1546 0x51c0fe82891632) (w 0x258c35c86bf0466 0x13ec00b83e3062a 0x3962eb85a702ee 0x27c20d0c94313d1)) (q (w 0x165c5f1878b111a 0x2c43ef88590fde 0xf341e58701021a 0x31406380bf0602) (w 0x11141648655094e 0x5c3da83ff0866 0x1ae435f860d0b1a 0x5dc24a831512c6))) (q (q (w 0x8d427985d70b4e 0x307c25d8a1d046e 0x220c5798beb087e 0x5dc00b84fb01ca) (w 0x3406185d70b4e 0xc544b186b90d7e 0xdb404c40c384ba 0x12a062c315001a)) (q (w 0x202440888030fbe 0x10cc08680b112ae 0xc041e683cb0a0e 0x12f45fa824b017e) (w 0x8dc11a865509e6 0x111c24a84bb143a 0x2c644418beb087e 0x342c6801707c6)))))) (q (q (q (q (q (w 0x5dc06284fb0d72 0x1afc51386ed0b4e 0x2fe2eb831512c6 0xffc3c284070ec1) (w 0x204440187950682 0x5c2d385071112 0x31435c85d7144e 0xb2418a89630d7e)) (q (w 0x124417d40c7817e 0x31c12985cd0e72 0x13ec06180bf111e 0xc544b186b9018a) (w 0x175c2d3817704ba 0xcfc01b816c817f 0x1c7c303824103ce 0xce450e874508d6))) (q (q (w 0x172457584271832 0x5c2eb85a70b42 0xc544b186bf001a 0x35456681e6806f) (w 0x306419c8a1d0c0e 0x1afc00685d70b4e 0x30e00b831512c6 0xfd426289990edd)) (q (w 0x208c01b860d0186 0x231c07184230952 0x257409883b3129a 0x23b446a801707c6) (w 0xc544b186b90d86 0x2fca01bc4f309f6 0x16bc16985fb0c82 0x27340e486e70f9a)))) (q (q (q (w 0x12a426287090eee 0x18ca061c35501c6 0x21b444d88050542 0x31617b80370a02) (w 0x1fa2063c50111d5 0x60c0cf842f056a 0x17ec38f846514da 0x2bcc119803b0976)) (q (w 0xa841f185d70b4e 0x23b432d889b10da 0x132432a403b818e 0x8dc0618235118e) (w 0x10fc50e84bb07ea 0x173439c81fd05e2 0x201436488930076 0x16dc06285011136))) (q (q (w 0xdc06385d70b4e 0xfca01dc01707c6 0x231c2008a2b08ce 0x175c2d383f50186) (w 0xdc44d801707c6 0x1d8419c4037818e 0x175c2d38c1f006e 0x13ec25e4037802e)) (q (w 0x79c22184290016 0x306419c8a1d04c2 0x1e8c00680170b4e 0x201401b84270bae) (w 0x175c2d3803b17e2 0xee2be86aa806f 0x2fc2798501006d 0x30e28088d4806f))))) (q (q (q (q (w 0xde05f84f3006e 0xda062c9a907e5 0xc46a40378a0e 0x141c00d80c281cb) (w 0x2fc00b84f3006e 0xde1aa86c0802f 0x3404c888907dd 0x169c2eb80170632)) (q (w 0x26653b86ea802f 0x30205fca6709b9 0x1ebc29c40c18ac2 0x15342e2410d8546) (w 0x5de18d8a1482db 0x28a05ec18d0179 0x2f2c20d40a3835a 0x3b20cfc34506f6))) (q (q (w 0x4ec48b863f10f6 0x1e5c3838bfb0d42 0x165c3c589270a9a 0x1b6c17340ed8346) (w 0x92e13c82e6846b 0x68210ec3a90439 0x59c071876f0c4a 0x68632d85670952)) (q (w 0x31f2129c5310ef9 0x1a12ec5430aa6 0x2672144c0030ff2 0x2504003429988a2) (w 0x143412342b58006 0xb1407b82ec848f 0xbc619a899c8573 0x372024c55f0091)))) (q (q (q (w 0xc003881b15a6 0xc6e065847885ef 0x231a19ac9db0bf1 0x186462340e581ca) (w 0xcee35888528673 0x7fa06ec19701b9 0x349443b400f801e 0x543b5419790c6)) (q (w 0x161450940198032 0x5400741ff8c32 0x56279886a801f 0xcfe27d84f31189) (w 0x621a0cbbf0b2d 0x1ac42c486910a2e 0x154c00c436d8cca 0xd1c4c0437b8a86))) (q (q (w 0xe4666988c486ff 0xeb65a2890f154d 0x2842192c32507c5 0x196c29484a90266) (w 0xc50780068267 0x25b41f483408797 0x2fdc0be83330e62 0xa5414e87510e26)) (q (w 0x15bc60387a50fb6 0xcce0d1860f073a 0x202a1a0c37907c5 0x1fe45d343799486) (w 0x1fd4436800310ee 0x28c21e6c01514e2 0x18fc4b543e98d72 0xfbe1e6887487db)))))))) (q (q (q (q (q (q (q (w 0x100624c85650b25 0xf8a213c8c307c5 0x65c1aa8443820e 0x52233c8630ce6) (w 0xe4c3b2446989aa 0x1f041014481877a 0x21ac1e688630e96 0x30743fb826f0902)) (q (w 0x32c2338997020e 0xf8c25f83cd10c6 0xaec1368832820f 0x147c44583c30c8a) (w 0x249c3a782d3078e 0x1bf438289af0dbe 0x9be0d183550dfe 0x157c2b2824905e1))) (q (q (w 0x2f5c4f1816104da 0x1e3438683bd0786 0x14c436f86e90e92 0x45419b42f186aa) (w 0xef61e68863045e 0x218c15a89731101 0x12064358529079a 0x1dca25dc0fb07c5)) (q (w 0x91c5eb44bd86aa 0x3ec40b8197033a 0x1f3448584bd07c6 0x27343a889270f1a) (w 0xad43bb876f12e6 0x21dc43284a90a52 0xf34431801710de 0x115c0b140fb8196)))) (q (q (q (w 0x1ba43c6870d0b3a 0x14c40ce82f10dbe 0x265c23380fd102e 0x21c443280fb10d2) (w 0x32c1e6886310ee 0x3ec27b886a81f7 0x65e56483e281f7 0x15a443f81810726)) (q (w 0x21ac43181a3023a 0x32c240886908ce 0x14b436f419d879a 0x41c123c6ff04de) (w 0x5c437887110ca 0x21a4233886b10c6 0x41e1e680cb0902 0x41c09d81150339))) (q (q (w 0xf3443181a30196 0x21dc07d87f708d2 0x126c2fe8a6081f7 0x67616283e2820f) (w 0x112c16882450425 0x1c8c1aa819514c6 0x12f4254822f0246 0x27b41de422f8a52)) (q (w 0xf8c25485290ff2 0x2fc20680ec848b 0x29c2076c569032a 0x8bc5384245848a) (w 0x218c43288710ad2 0x19fa117c245079a 0x1c1c49487971716 0x9162e1813b0dfe))))) (q (q (q (q (w 0x3ec234822f10d5 0x1f3c53e40fb90ee 0x1c3c0b1422f8eee 0xf8a137c537045e) (w 0xbac1f142b58706 0xb4648983e2858b 0xf8a174c2e907c5 0xddc1f142eb861e)) (q (w 0xbb617683e285e3 0xf8a085c2cb0215 0x3cc1f141038206 0x3c607883e281e7) (w 0xf8a07bc0f707c5 0xb841f140ff81fe 0x42608483e285c3 0xf8a171c2e307c5))) (q (q (w 0x87c1f1430f863a 0xc3618683e2843f 0xf8a160c2c107c5 0xb741f142db85b6) (w 0x7760ee83e285bb 0xf8a0f0c1e107c5 0xb2c19741e583ca 0x79e16581e6863b)) (q (w 0xf8a16fc2df07c5 0x2a4c1f1432f870e 0xe0e54183e286ef 0xf8a1c3cb3707c5) (w 0xe141f143bd9576 0xf3657883e2870b 0xf8a233cb2d07c5 0x282c1f14469963a)))) (q (q (q (w 0x132658783e28903 0xf8a26ecb1107c5 0x2e6c1f145059702 0x150e5cf83e28a1b) (w 0xf8a2a9cb8f07c5 0x1d941f1455f9722 0x15f650c83e28ac3 0xf8a2c4cc3307c5)) (q (w 0x28b41f145a198ee 0x175e59f83e28b93 0xf8a2fccb3307c5 0xb2c08743218642) (w 0x6de0db83e2821f 0xf8a30ccc8d07c5 0xb2c65443438686 0x189667283e28c47))) (q (q (w 0xf8a320c2cb1a4d 0xdac1f1431f863e 0x19561658d2886d7 0xf8a334cd2d07c5) (w 0xe341f14671942e 0x54e1658152871b 0xf8a1b4c36907c5 0xb2c00243c98792)) (q (w 0xe2e165838a800b 0xf8a23dc47b07c5 0xb2c00d45cf8b9e 0x1a361658c128037) (w 0xf8a34ec9a107c5 0xa341f1405580aa 0xb2e165871c851b 0xf8a19bc33707c5)))))) (q (q (q (q (q (w 0xcf41f141c38386 0x199e33383e2867b 0xf8a355cc1b07c5 0x86c1f146c18ee2) (w 0x1b5e3f083e28437 0xf8a177c2ef07c5 0x67c1f142b98572 0xf8e61a83e2833f)) (q (w 0x1ba62628645157d 0x2322012c0250046 0x1e12384c8cf002e 0x169c2ec81530b4e) (w 0x72c16c415398c6 0x1ca431f84588e17 0x153c00c470d895a 0xecc36945418a82))) (q (q (w 0x7d606f81f48da7 0x235a388c7510181 0x128a38ec7090006 0x13742d8449f893e) (w 0x41e29681068947 0x1efa38fc7691145 0x19f228bc51708c6 0xc34168473986b6)) (q (w 0x249c3e0816c85a3 0x2e920b6c7470e96 0x250c3cb8b6517be 0xa5c37e87070372) (w 0x3340d841b984a2 0x9460a688f28363 0x17ec13a86350baa 0xd4c1a486930e62)))) (q (q (q (w 0x27f41f886eb068a 0xa5c2cb851b0542 0x241c5eb89050cca 0x1c1c0dc87b10f2e) (w 0x23e40b685c50e06 0x1a0b6c1b11172 0x6240cf40078006 0xc7c2af89071052)) (q (w 0x67e09882c106d2 0x2dfa0dcc1891519 0x8de11b87ed16c2 0x174210ec6b50439) (w 0x25213ac9af12e6 0x7742da4035806a 0x6bc1ec40958bce 0x66c53442ab8556))) (q (q (w 0xd8429886de8337 0xf664e186a8863f 0x3e25a84b3001d 0x596222807302c9) (w 0x10ec028804f060d 0x111402b8058888b 0x166039836a80af 0x16840db80f71175)) (q (w 0x11162b488dc836f 0x1e5c203870701cd 0x39e08e8597017e 0x168649389430c55) (w 0x13f4406818f0645 0x23a42b480e68ba3 0x151c21c843711ba 0xfcc07a84e90a36))))) (q (q (q (q (w 0x20341fe807900da 0x27d2073c5d109fa 0x13a446e811d176a 0x146c2e884fd101a) (w 0x10de02d854711d2 0xc8c2a3c49d08f1 0x23743f6862b8196 0x13f440680e709d2)) (q (w 0x112401a89f88dbf 0x1b7c26989370872 0x39c1fe843701ea 0xd0201ac447087e) (w 0x22ec0b780730d1a 0x27e42d6803108de 0xa7c2698439001e 0xd42a080f507fa))) (q (q (w 0x1fb427488dd0c56 0xd627e880d01ce 0x1cc028831d0605 0x2f440640e7809e) (w 0x20ba05ec8a306aa 0x24141aa80bd106a 0x228c02d851b0aa2 0x39c45d40bd901a)) (q (w 0x2f407a84d3020a 0x13a427c88dd11d2 0x2f632884fd07fa 0x3d42a785511439) (w 0x9840f382051082 0x10e44fc85ad0062 0x87a018c3fd017a 0x2f61fe809518ce)))) (q (q (q (w 0x39e2d48c670aa5 0x16d40e4811d0f65 0x21d415085d501ce 0x2f62d388f3017a) (w 0x6742a78551143a 0x13f440683fd01ea 0x2374451805b0ba2 0x10e4018844309d2)) (q (w 0x287432880bc81cf 0x20341fe854f0aa2 0x228c02d85d109fa 0xc422184e911ba) (w 0x175445740bd8872 0x21042e687ed11e6 0x1b402881c90bf6 0x70c4fc85ad0792))) (q (q (w 0x23a407380bd09a6 0x3427c8439085e 0x110c27e880d07fa 0x15a408840318062) (w 0x203427488dd023a 0x127402d85d109fa 0x6b447481ab0fda 0x1642018c031006a)) (q (w 0xed449e882f03ea 0x4742b489210a8e 0x42c05a805b11f2 0x1bf449389af005e) (w 0x23cc38387970472 0x1bfc18f8905000a 0x36c02d85d10282 0x13f440680311052))))))) (q (q (q (q (q (q (w 0xfcc28d85e0806b 0x20bc039807f154e 0x14627e880d07de 0x15742b386fb120d) (w 0x12d414f851b0b2e 0x18ea05ec5d1001a 0x14842b280e78526 0x12745538c5d0546)) (q (w 0x42c5af87ec8217 0x14467c85d5017a 0x1ec44d788b9006a 0x1c1c3cb82390e06) (w 0xc7c482800511e6 0x16c2e881410dfe 0x2034018882901b6 0x4c417403589fa))) (q (q (w 0xd4451835313fa 0x36c0a087050e9e 0xc4414805b0ba2 0x6da01ac4fd101a) (w 0x2a9a028c87500e6 0x704039c0a902b6 0x1d3c3e086f512fa 0x1274150874b0e9a)) (q (w 0x5642a28aa6817b 0x2a2085c49d02ba 0xeb4381815f0dea 0x2f4009810b0282) (w 0x322054c2a1093a 0x47c4be80bd8472 0x85c3d980d90e4a 0x53447985d50eba)))) (q (q (q (w 0x22e425f82b90392 0x228c150880d11f2 0x8b405e410b816a 0x1f044be837d0282) (w 0xd144fe874b0e9e 0x1b445d80b50216 0x14405487ed00f2 0x23e445c84bf1146)) (q (w 0xc4414805b0ba2 0x14601a84fd101a 0x13f440684b50201 0x127415180728153) (w 0x2a41f980790fda 0xfc11687030dea 0x22e425f82390192 0xd402d85d111f2))) (q (q (w 0x20a406c80cd0196 0x1ce27e880d0062 0x23cc054c9df120d 0x14340a68387120a) (w 0x1c1c4a1813f022a 0x32c03987970f16 0x13f4406805b0ba2 0x85a039c051006a)) (q (w 0x7242ce867f0c5e 0x23cc2e485310baa 0x14340a68157120a 0x22ec07b869d068a) (w 0xb040ab86ab102a 0x24a456d8797051a 0x50437f87030e0e 0x16c2e8800d00e6))))) (q (q (q (q (w 0x13f440680311052 0x128a018c051006a 0x77418788bb01ee 0xfbc2f3805900fe) (w 0x3401a80510062 0x13a446e403187fa 0xc12018c031006b 0xc8a028c28d02ae)) (q (w 0x14c460540318062 0xba42868345120a 0x1662b4811d0582 0x161a039c3090a09) (w 0x1bf43c5853b06fa 0x159c12a832d0362 0xc8c2ea88f91172 0x14441e81e9120e))) (q (q (w 0x23cc427882910ea 0x1cc46e814d07c6 0xdac14682c10d56 0x13f440685d10062) (w 0x95448340bd801a 0x4bc09d80550dfa 0x23a42b480590196 0x237405e811509f2)) (q (w 0x23cc35585d500e6 0x534160828d1052 0x174427e880d109e 0xc4006836b10ea) (w 0x2f606680c880b3 0x4400482c1153d 0x10b40e14011801a 0x17e42eb84d3096a)))) (q (q (q (w 0x461fe800d0022 0x340c1c281bf168d 0x125c50e80190bf6 0x3421d802b0b5a) (w 0x1d343d8803107fa 0x16445185d113fa 0x270c27140cd868a 0x7a44ec8187022a)) (q (w 0x288406685d3041e 0x27f43a3874b124e 0x22ec1a288750542 0xba41de81c903ba) (w 0x12cc26586d70d56 0x194c253864f096a 0x16445185d1001a 0x13e447484e911ba))) (q (q (w 0x17f422040cd8022 0x94c36e82450896 0x18c482853106b6 0x7242d5875d0d2a) (w 0x174c47488f91172 0x3661bb88a30542 0x9e4080c2390065 0x4643e0897d0b8a)) (q (w 0x27f42e1874b0e9e 0x21d415080d9068a 0x174447c88b90bce 0x13a446e80591146) (w 0x13f440684f911d2 0xa7c22188290196 0x170c08a846881b3 0x4460658345070a)))))) (q (q (q (q (q (w 0x4ec10783490d05 0x1c1c393829713fa 0x18ec03187b70ea2 0x1a540e485fb0eba) (w 0x1b74482811105de 0x23e445c82a10baa 0x20a406588e91146 0x119450f41118886)) (q (w 0x5661fe809508f6 0x56443a811104a1 0xa7c06c843b092e 0x20341fe800d019a) (w 0x16401885d109fa 0x4427488dd09f2 0x3361a284b68023 0x146c2e882c105d2))) (q (q (w 0x16445182a10022 0x4426784f911d2 0x11ac50f4059806a 0x21d42f3809508f6) (w 0xc41fe801100b2 0x16626782ec8023 0x16206cc46b18ce 0x194402cc0d90d16)) (q (w 0xff40ee809508fa 0x9dc38d81ee812b 0x1754426820d0c6e 0x1c9c37b87b1014e) (w 0x194151810d075a 0x16743f687970f22 0x105c21d84970942 0x42a053c8b9007e)))) (q (q (q (w 0x12843f6806502ae 0x25443a80110ba2 0x13e447484fd101a 0x17c031850e81b3) (w 0x55c145810b155e 0x175445787ed015e 0x105424786e111e6 0x2d406c843b080e)) (q (w 0x20a40b480a70386 0x13a429f855111ba 0x78416f85a90c16 0x3402c81c903ca) (w 0x13f440688b907fa 0x4401885d111f2 0x21d427c88e90a36 0x16623585fb012a))) (q (q (w 0x29e32882db13f1 0x12340ab8cb50d95 0x17d43f640b58916 0x10ec24b84a10b3a) (w 0x146c29f868f016a 0x2aa05ac8e90baa 0xf5c1ea86af193a 0x2ae36286cd074a)) (q (w 0x25c0558be50151 0x1fb425085410a2e 0x1e2c39389430a72 0x125c231859d0f2e) (w 0x23a447985d50a36 0x20e44834097920a 0x13841c989c30e8e 0x1504212882900ae))))) (q (q (q (q (w 0x241a054c40711e6 0x2a420b86a7199e 0x55c45186cd0542 0x2d448280970876) (w 0x23cc27485d511ba 0x7240f281e105be 0x16b42da86490b4e 0xff400680a700b2)) (q (w 0xc42e884fd101a 0x21d427c88e90022 0x183c6434059812a 0x55c64240978ace) (w 0x22e408e82e501da 0x23cc482851b11d2 0x237427c84fd101a 0x1642ec801109d2))) (q (q (w 0x1c9c683872a814f 0x112c3cb834906ae 0xa8415f859702da 0x154441481571146) (w 0x72427488dd014e 0x174447c84fd101a 0x13e4474851b0022 0x23cc2e9809510ea)) (q (w 0x154a02cc0590bb2 0x228c150851b019a 0x1640ab88e910ea 0x174400884f9012a) (w 0x17b202cc035099e 0x1a542fd8635076a 0x27f411c89050692 0x1d3c3cb84e1052e)))) (q (q (q (w 0x1c1438389270f62 0x163445c86fd0e06 0x25645182a10baa 0x27f40e9834919b5) (w 0x17543a78725052e 0x25f408040a78542 0x171436c8719014e 0xdf409d82790232)) (q (w 0x55c43a88a3012a 0x17bc01f88f30432 0xb8c17088291176 0x32c221810901ee) (w 0x442e888f91172 0x13a446e84fd101a 0x171401940a780b2 0x8e41be81190bee))) (q (q (w 0x2a405e809c8153 0x2a61be822d0472 0x340c45d849700ad 0xbb42fd81e50b56) (w 0x24141c983450d2a 0x1ec427083c113fa 0xff43cb87910ea2 0x16342e884fd101a)) (q (w 0x29c14f84b50ca6 0x55c45182a100b2 0x1d3c17a40ab8022 0x2ac0548705012a) (w 0x22e425f81571146 0x174447c84fd101a 0x16427488dd0022 0x25643a88f30baa))))))))) (q (q (q (q (q (q (q (q (w 0x83c0f485130a79 0xe4c1a282ed0392 0x228c15083c113fa 0x249c43a88f30baa) (w 0x1d3c3818adb0dfa 0x2142054c1570e0a 0x16ac34989051872 0x2f7c1c9849700ae)) (q (w 0x1d443c583c10b36 0x15a426c8783124e 0x23e445c83fd0de6 0x55c45182a10c96) (w 0x13a446e88f3094e 0x13f440685d10022 0xbb40f288bb10ea 0x29c14f84b50ca6))) (q (q (w 0x13a446e811d00b2 0x32202bc4fd101a 0x92c2c780290a9a 0x25f46818779089e) (w 0x319c4938a210f62 0x1d2c3a6874f0bf6 0x27f42d989050e8e 0x15c1a282df065e)) (q (w 0x8b40ab88a30542 0x175404a88290152 0x23e445c84bf11e6 0x13f440680110ba2) (w 0xff426984e911ba 0x29c14f84a70ca6 0x3a008c87500b2 0x32ec21d802b090e)))) (q (q (q (w 0x342ec81c3083a 0x11f2007c4b507fa 0x134c007801103ba 0xc41fe80a7053e) (w 0x302a007c32300b2 0x2034482811d0ad2 0x23742e8832309fa 0x1042008c51b09d2)) (q (w 0xb92014c279045a 0x22e4014843d095e 0x149202bc47311f2 0x169c4798059876a) (w 0x15c43a85e7143a 0x1c1c00788f907fa 0x27d43c589270f2e 0x174419184e911ba))) (q (q (w 0xb9202bc4fd101a 0x2562fe86790c7e 0x27d43c6892900ae 0x15042a784e911ba) (w 0x203400883611052 0x3c482832309fa 0x18fc4bc40118a36 0x101c4828569125a)) (q (w 0x1e3c02f850e80af 0x29e08e85691242 0x414202887503aa 0x20a407a83f3003a) (w 0x107402b85310a3e 0x72401585fb080e 0x17642f78a1d0b5a 0x23e445c83fd0b4e))))) (q (q (q (q (w 0x3c48280310ba2 0xc8c00884e911ba 0x8d2015c4fd101a 0x15e382897d0d42) (w 0x29c082803d10e9 0xfc000840d1176 0x30e447988f91172 0x20341918905023a)) (q (w 0x13a446e802b09fa 0x600880f50ba2 0x76c3c780210a1d 0x462b4811d1242) (w 0xb52010c52d0129 0x164406f86a1034a 0x15c3e680110042 0x22e43e588290002))) (q (q (w 0x30e42b488f311f2 0xc8c0ea802b023a 0x237448284fd101a 0xf62e8800f09d2) (w 0x249c01fc53b00ad 0x75401e87350e7a 0x24142e888f91172 0x47401588f3001e)) (q (w 0xc8c2b484fd101a 0xfa01ec4e911ba 0x2ddc05f403f9496 0x24142e8840d0002) (w 0x203408e802b11e6 0x2374191856909fa 0x125c226400189d2 0x37c0e6847910ea)))) (q (q (q (w 0x40088a81080e 0xfc3e680211542 0x3c01888f91172 0x4743798c390ad2) (w 0x13a446e89050ba2 0x23cc27e880d0646 0x1744297803d0056 0x15a427e880d001e)) (q (w 0x627488dd0646 0x15a45ef892b0041 0x8606f81da8023 0x101c226849708e9) (w 0x37c01885d10042 0x13f4406800f0646 0x8627e880d023a 0xae27e811d1019))) (q (q (w 0x8c46268663120d 0xa4414d88a31286 0x1b945d7875d0dfa 0x175403181cd01de) (w 0x5542a8802110ea 0x37c33985d111f2 0x3c00288f30646 0x8627e880d0002)) (q (w 0xa443cb873107e1 0x2ebc383835d069a 0x18c0e6837d01de 0x23e445c88750baa) (w 0x241a01ec80d01be 0x29bc451834512be 0x191431f894705a6 0x125c226840709ae)))))) (q (q (q (q (q (w 0x1e5c2cb859b0a36 0x1c1c4d789271286 0xc42e886ff0dfa 0x3c00288f30646) (w 0x30f427e880d0002 0x84414803d01be 0x2034000800511e6 0x13f42e8800f0646)) (q (w 0x8601a83230ad2 0x154441480db079d 0x427488dd0a36 0x20342e8800f0646) (w 0x15c4147403589fa 0x1e2c5258bdf0fb2 0x183c2d084d917f6 0x59201ec6f30ace))) (q (q (w 0xff400685e71062 0x18d41a88600812b 0xa44fe82a10f4e 0x6404a88750baa) (w 0x166c3f6849710c2 0x174445c8bdf18ba 0x1447983230ce6 0x400784e911ba)) (q (w 0x1bf43a384fd101a 0x5f2014c7ab0f16 0xa4389860d153a 0x142c28886650f06) (w 0x114c483805909a6 0xccc3798bdf0196 0x15a434f8a010d9e 0x5542a880f5023a)))) (q (q (q (w 0x23e445c83fd097e 0x23cc19186730ba2 0x13a446e8001000a 0x3c451878b0dfa) (w 0x1d7a014c4fd101a 0x5044fe8013023e 0x20a406d83530276 0x174445c88a30052)) (q (w 0x13f44068021001e 0x1bf43a384e911ba 0xa61f283f08027 0x36c67a89070ace) (w 0x3c2e888f91172 0x13f440680210002 0x1bf419184e911ba 0xf204ac0130f16))) (q (q (w 0x126422984af023a 0x241c2b385970b36 0x4c04a88291846 0x23e445c84bf0f16) (w 0x23cc19186730ba2 0x2034000800f000a 0x4e27488dd09fa 0x2562b3860f0b41)) (q (w 0xb6411c8c2f03a1 0xa8414e89af0f2e 0x2742e186ff0e0e 0xa7a053c0db06a6) (w 0x1644253849b0636 0x15a4491854d09b2 0x8447c80350092 0x400288f30646))))) (q (q (q (q (w 0x4c49384e911ba 0x47427e880d001e 0x13f440684e911ba 0x13a401588dc8027) (w 0x32c09b88288057 0x136409d80a7094e 0x1e5c383802b0de6 0x174447c8b4f0b36)) (q (w 0x22e4010854d0db6 0x400288f30a76 0x13a446e80130aba 0x203400788a30646) (w 0x237449383b509fa 0xae27e880d09d2 0x1e5a01ac58d0225 0x308c41483f102d6))) (q (q (w 0x153436d802b006a 0x23e445c89270a76 0x23cc19180210ba2 0x2034000800f000a) (w 0x157427488dd09fa 0x36c01440058026 0x23e445c8c231052 0x1bf40108001001e)) (q (w 0x13a446e80050f16 0x4c2ae84fd101a 0x2a02014c5d10646 0xd4434f8213019e) (w 0x8b415089fd0782 0xae45188f91172 0x2184147850b0031 0xd633984bf02aa)))) (q (q (q (w 0x36c04e85f707e1 0x113424580351052 0xa4451802b10ea 0x8401888f91172) (w 0x1bf43a38001001e 0x31743f68bdf0b2e 0x1e2c2cd8499092e 0x237427e880d000a)) (q (w 0x4c2ae85d109d2 0x13a400981130646 0xb52002c3230b1a 0x173a007c20719a2) (w 0x9b411e401385d6 0xa60f082ec8043 0x21b2015c4fb10e9 0x19cc43a80fb0a02))) (q (q (w 0x1c00a88748063 0x56018802b10d2 0x1ba2015c5370e71 0x16b42d783f50392) (w 0x4ac273403181c6 0xc9c00a40358972 0x197c31186908093 0x1b6404d409d8cca)) (q (w 0x21e417f40a78776 0x1e6c4a1839e8153 0x19a400a40ab8c1e 0x2f632e81c6816b) (w 0x5c48285290e11 0x134441540bf8b6e 0xc47040c990b2 0xc3f340cd91a6))))))) (q (q (q (q (q (q (w 0x18c07740d98fca 0xfdc4db40ed81be 0x2e425687590a4e 0x3b4053809b057a) (w 0x1d244e680ef00be 0x1cf4382813b135e 0x5204dc1a305b2 0x111c2ab40a783ba)) (q (w 0x178c4e740b9887e 0x1afc3698c2c81df 0xc2c38887b681eb 0x26a07bc2a118d2) (w 0x2c7c45b81c50396 0x3dc24c858f0e5a 0xa842ea85270a3a 0x26e071860f0346))) (q (q (w 0x1af207bc3ed17c5 0x1d243a589730f82 0x2382060c0f70182 0x5c46b80ef199e) (w 0x3d444c80150542 0x68c07180c081df 0x302424d8499067e 0xa842ea88ad11b2)) (q (w 0x26e440181a3002a 0x235c30780f51132 0x26c19f40c1802e 0x235c4dc8803002a) (w 0x30446c88ad002e 0xdea060c0f51132 0xe4c4108143147a 0x27f41e08a1b068a)))) (q (q (q (w 0x1eb43a886e712e6 0x68c00a82a10f6e 0x3d444c89b91006 0x9d43a440fb8d62) (w 0x25241a2851b13fa 0xf62080c6b1131a 0x17ec31a860d0c0a 0xcfc07180fb0202)) (q (w 0x30447086650d62 0x211c0d180ef05d6 0xa8400b88d70baa 0x26e440180f51132) (w 0x204c060c0c3002a 0x65a07dc6b101df 0x16c2080c561025e 0x7741c684c90866))) (q (q (w 0x41606083250bca 0xc9426e85e50b5d 0x2a4027812e8213 0xb7419281f108d2) (w 0x1a241c281dd0212 0x26e442380ef020a 0x38c0bc404f8182 0x140402388d48153)) (q (w 0x238402780f51132 0x33345a740c181f6 0x1e944b68b63052a 0x22b446c8701073a) (w 0x68c30780c111c2 0x226428088d5067e 0x3ec470804f01ea 0x5c46b89b91006))))) (q (q (q (q (w 0x3061158014809f 0xb12039c28d00e5 0x1412077c0f1033a 0x1d0c09480f5851a) (w 0x4a430c40fb9372 0x4262608006820b 0x231a085c3670fd5 0x14467410d8ad2)) (q (w 0x44e2bb84d88223 0x158409283430f31 0x212c6a488e9032e 0x67a09bc55f05e2) (w 0x1da41f0813710b2 0x1f4a09bc55f0682 0xd0c09b81970ac2 0x157c1788d711a92))) (q (q (w 0x56644788ce826f 0x4de45584fd026d 0x3fc078805507e5 0x284447440f1826e) (w 0x3c4483899b000e 0x3ec09b80cb0a0e 0x1bc00a40f18a06 0x3ee52c801480df)) (q (w 0x152405984890141 0x1d40d782330562 0x1b0c35c88ec80eb 0x3fe2f280148143) (w 0x119a09bc2270029 0x235a0adc129061a 0x6544ae415d802e 0x634402415f831a)))) (q (q (q (w 0x161400c4165832a 0x2d4c34941698b06 0x5b62a8825c82d7 0x1a0bcc0170ecd) (w 0x121428b417d944a 0x54611f8150832f 0x1a0b3c167000d 0x2f54003419d9676)) (q (w 0x69646d8006833f 0x1a0d7c1ab0789 0xb0436041b18e76 0x6860d08006836f) (w 0x1d20dfc9e50f91 0x8fc11d40098012 0x37606e800680eb 0x1a0e0c0e315bd))) (q (q (w 0x63c008404b8096 0x2660d180988023 0x52012c0e10049 0xabc00a41c3855a) (w 0x71e0eb8014838b 0x520e8c2a70029 0x176c00a41d58566 0x76e2f3801483af)) (q (w 0x520eec3190029 0xc4400a41ef8652 0x20e0418014842f 0x52042c0850029) (w 0x1dc00a407b80f6 0x1ae035801480ef 0x5210cc2190029 0x7e400a41f183e2)))))) (q (q (q (q (q (w 0x7660ec801483f3 0x520efc1df0029 0x7dc00a407f80fe 0x87e111801483ef) (w 0x52110c2210029 0x89400a42238452 0x79e10281e6802b 0xc72112c205056d)) (q (w 0xd541234205840a 0x8a62f5847e844f 0x158a01ec0070079 0x9840f3422b8a3e) (w 0x17320f3c5b10b5a 0x7c4575422d83f2 0x18632280608463 0x10c01183c70f75))) (q (q (w 0x38c2ee82d90282 0xdd419788a304d2 0x215c47c83450702 0x8e37387070ea2) (w 0x58c22b845d1571 0x228a11ac3450a4e 0x9a40528b410772 0x23e41a2872f010e)) (q (w 0x1c7a052c01f10ae 0x92412783b905b2 0x5cc0a58235014a 0x2dc36886d90dde) (w 0x14ac0b18161003e 0x35d40a0813b0086 0x1b9c38780231052 0xd1409887510e0e)))) (q (q (q (w 0x2dec01a83f2803f 0x187c24384911112 0x10642d380d30bb2 0x29600b86f88047) (w 0x2de3ec87a105f1 0x347a0a5c4d51375 0x17f41fb41638a52 0x77c1ff8d8082e7)) (q (w 0x317443087ec846b 0xecc30186948477 0x22e411d8797003e 0x23a40ca843f1782) (w 0x7e410b8b04803f 0x8f6203822c8477 0xbfa11fc9270769 0x53c1f9424583ee))) (q (q (w 0x7f60fe82010482 0xc120e3c1c70441 0x2f32100c1f7025a 0x1db2123c12703ee) (w 0x9260eb85a703be 0x902125c9c70d35 0x270c163830503e2 0xd6c36a4251907a)) (q (w 0x29c2e442538796 0x26045800884bb 0x71a045c2c918e1 0x10a41f981c300f6) (w 0x7e432886530592 0x126024823b048e 0x172a03dc34f06dd 0x7e430d865103ae))))) (q (q (q (q (w 0x22a024c0490476 0x141c474408b824a 0x170c2998020824b 0x15dc2b982bb10fe) (w 0x6ec05480e3097a 0x6da010c355023a 0x2a6178872103e2 0x8020dbc42b0585)) (q (w 0x2d4a0ddc3a9042e 0x71e30381e30806 0xee19c803b0031 0x2d20f1c1ad07bd) (w 0x714133426d8152 0x3020e2c1d9011e 0x86a12dc25b04c2 0x86e10c81f7025a))) (q (q (w 0x16e205dc0bb0879 0x17f42f642618816 0x1d8c1c083da84cf 0x9de1d486b50cca) (w 0x2fb2051c2170145 0x64439542798932 0x2dac08d887d00d2 0xf1c44287f3004a)) (q (w 0x18140e2406981c6 0x7160ed82348323 0x335c23b82990c75 0x2a842fe867e851f) (w 0x1ef2148ccef017a 0x14a44b989291552 0xbf413d82208533 0x74414282228537)))) (q (q (q (w 0x1994511865f0d52 0x203a14ec00d0d6a 0x27c00c429f831e 0x27e006866b14ca) (w 0x4d4132826b0031 0x98209ac00d0d6a 0xf4c31e87290c22 0x2f433f867d0bfa)) (q (w 0x9864948529191e 0x88a132c1d508c1 0x75404182650462 0x70c1284223842e) (w 0x77c11a80c1028a 0x75404180c0828b 0x8c6006826c8387 0x91c14e814507e5))) (q (q (w 0x76c00680850116 0x76c0e14145842e 0x63c5ef80588387 0x8d646388cb021a) (w 0x155a092c1251009 0x13bc135858306f6 0x7fc00689d50df6 0x194411641ff8d6a)) (q (w 0x874214422d8476 0x8ec2c581870ca2 0x1ad41d4821703f2 0x16041c78bfa830f) (w 0x15a4254849d0326 0x1260068048848f 0x8cc1d78c0f1969 0x1abc2ca82fa8467)))))))) (q (q (q (q (q (q (w 0x94611983050602 0x33a40b2c16506e1 0x9ae252827c84cb 0x6dc161842f0161) (w 0xc2403c89ea836f 0x1abc5a48c9d036e 0x6ac1d4866b00ea 0xa0c1ea887280eb)) (q (w 0xea405680b3193a 0xfcc21780348167 0x170201ac07900da 0x129413e80b3025a) (w 0xea403a80190122 0xf54671406d8356 0x2b40588653011e 0xea42e084930826))) (q (q (w 0x1284223843f0356 0x327404f8cb480eb 0x2245bd80ad0562 0x10fc25080750612) (w 0x1b60d5803500da 0x99203ac64d04a1 0xbec01c408f8542 0x7ca00cc0190b06)) (q (w 0x17ca01cc5a70bb2 0x27e594827916d2 0x25f404f40ad831e 0xa2059c7070163) (w 0xcf43334029856a 0x14b45c141b78682 0x4d60ff813483e7 0x2e32094c12905a1)))) (q (q (q (w 0x1dc1f941ff869e 0x1d4180406b80d6 0x77c0604075801a 0x214203bc07f03b6) (w 0x8ac15081f304f2 0x31618480c483e7 0x302115cd4b11a5 0x77c2da41d983b2)) (q (w 0xb4c29a82d484cb 0x9e615d837e84db 0x1ac4332868702d1 0x1a42ee42838676) (w 0x1d4438386e712e6 0x166c5ee87970f1a 0x50214ec1a301c6 0x26bc4b987c1004a))) (q (q (w 0x2643a4874b10fa 0x1cb455080bb0a96 0x9e607181a304f2 0xa9e2b684990539) (w 0x26bc2ef81cf05ad 0x170c3a4811b10fa 0x2ec4ce8ccd0786 0x38c24c8b4f1542)) (q (w 0x33342e141cf8346 0x15b40bd88490176 0x203205dc1cf053a 0xab6279829d89ea) (w 0x277416c802d1abd 0x21246668737135e 0x38c15385270a3a 0xb645c88f9055a))))) (q (q (q (q (w 0x149c28e83950175 0x23e401682ad01c6 0x45c368402d9172 0x22e403089b30e2a) (w 0x504012804301c6 0x1d2c4d789730f82 0x38c1e080990e92 0xb414a8399055a)) (q (w 0x341414025832a 0x4442798024805b 0x13a4467402589e6 0x274304838a8087) (w 0xcec0a186b102d2 0x26600680171292 0x14a404ec001119d 0x19cc04e40bb920a))) (q (q (w 0x6204ec52909e6 0x176401c8789083e 0x170a00cc4190b4e 0x9e41cc817b1a46) (w 0x38c0d1856d0e5a 0x45438385dc8073 0x6436541178f6e 0x34c3c4828506ca)) (q (w 0x14ac414858d0766 0x241400288cf11e6 0x66006851b013a 0xdd42e181150465) (w 0x5a60068665068a 0x183412881170c69 0x1a5465a89c30bf6 0x16341d98169158a)))) (q (q (q (w 0x3433280e30346 0x45c00f86e2822f 0xecc09882050b1a 0x146c2ea82a10b6e) (w 0x274482852b1052 0x64467809b120e 0x23e445c8025000a 0x22e447c82a10072)) (q (w 0x233c293851d004a 0x33a40734019800a 0x1d243a689af0f62 0x6414e401f8542) (w 0x1ec43088c688033 0x7e2ea874d003e 0x1e941a883470ee9 0x23dc45a88ef008e))) (q (q (w 0x14ac2938825005a 0xa8427487090a3a 0x27447a80250a36 0x234a023c019002e) (w 0x13a446840e7805a 0x39e27480e6822f 0x39c0b4c2a1199d 0x2342073c51b022e)) (q (w 0x13ac115411789d6 0x146c1d9809902d2 0x27401280e7022e 0xb2a073c0470032) (w 0xb448641178a0e 0x5a408b80e30a36 0x45c2838654822f 0xe641ca81ce822f)))))) (q (q (q (q (q (w 0x34aa0bdc49904f2 0x27f43098611072a 0x5ec00f830b0dd6 0x7e2ea82a10072) (w 0x203c0d188fd117a 0x45c293851d0a0e 0x171c0d1801e8073 0xb4408401f89aa)) (q (w 0xb601688c0839f 0x13dc016801f039d 0x149c28e851b0072 0x1fc200fc169022e) (w 0x20b404d802d8a0e 0x32440e88270132 0x39c25f852b003e 0x27401283b30a36))) (q (q (w 0x64200cc0470032 0x13b4474401f8712 0x5200cc4f30032 0xfcc0a381df161a) (w 0x75c2d382871ae6 0x14a4452401583f2 0x2322012c8971136 0x1f6201cc8f50a52)) (q (w 0x2002023c7db0166 0x1b9c136409993a2 0x2761af870a8137 0xc14326894b0d51) (w 0x13cc00240b38602 0x540fc883a81cf 0x5ac3d8885c802b 0xffc0ef87910516)))) (q (q (q (w 0x31424e851900ee 0xe0411182010fda 0x85c00a88f30c1e 0x1de00681db0d2e) (w 0x35244b6801f1031 0x63c30780770726 0x85c00a88f30ade 0x203400c88a30a36)) (q (w 0x39c467852b1052 0x3434b84f311d2 0x13cc2b788e8803f 0x18ec30a829280ef) (w 0x72c104820b0616 0x25cc3d88061157e 0x1e44031805f0dce 0x166c5ee87970f1a))) (q (q (w 0x134090406181c6 0x3362026c5d5016e 0x1a041d181fd006a 0xac44d68491092a) (w 0x187c30e80311692 0x169c3c485d90046 0x25cc02688f301a6 0x1bfc37e8705135e)) (q (w 0x12645508757170a 0x23e426a8061092e 0x1a5c1c086731172 0x38c53a87ed0356) (w 0x2034467818f001a 0x146c00f807711d2 0x149c28e80191146 0x39c467852b1052))))) (w 0xfc4f311d2 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16913465557),(1,16979255381),(2,2031829),(3,8322211925),(4,869289846107152517),(6,163),(7,419245490406791950403391823703690264518660),(8,563003285574361113),(9,1148557009911824436),(10,1144041313375027240),(11,2040039),(12,118203741642805),(13,1139537709519003701),(15,76472823200327808471244853),(16,2535563670042060123995713290108953),(18,9298167936027263213632),(20,801735851965055028),(21,14020088513048594620445),(22,136899666870296),(25,67798660490775583349769749641025552413),(27,4686035992508765741081),(28,9298194957618987671645),(29,9445881510652964077758),(30,172884047579961868590255391314848877084694),(31,4783680003882639405619235282971340653503627282),(32,1535780805422014489),(33,16644759636),(35,948294110205872270800473817113),(36,1148544911525748776),(37,314468810091766587698415312928),(39,139104932773974),(40,869285998420475956),(42,140200685658164),(43,583945312973940147264935068014817856077830),(44,846835615589746799793427546137),(51,3300654586388159879863221498903696558469988356),(52,31060478331787853088125494893329470864835519635465),(53,80274080735272),(54,631418941461494530136769536145),(55,84121834545192),(57,968380033629454388),(58,77077507502623843809689750),(61,1387177408666705940),(62,136349710696585),(63,9195003944),(65,9731907624),(66,10268778536),(69,140200685805715),(71,29233467442532104498559278613851850012034840338452),(74,15237582618668124790806),(75,38388006922706997792661536),(76,9298113859840010592280),(77,71946980553112057894194050500774821908),(78,11363757328498583478292),(79,7140101458947501073163603706904601),(80,1157562006384918624),(81,9408852893621774688296),(82,16710942744),(83,11073388584),(84,869298642803392552),(85,15237582619218283053094),(86,871594416375427377095166468121),(88,8701846998428679695807542055927833),(89,77380661330755035797586070),(90,12616892456),(92,1008927826794635420),(93,138555108892765),(94,1711436583985127484),(95,1135034113918247005),(96,8560118009300698333224),(97,136903559741526),(98,968378385838424196),(99,138555176222816),(100,1135023664799686749),(102,1144053407936053374),(106,8523265057948509159574),(108,1139528367697166352),(110,3210116310529862737942),(114,1139533865390080096),(115,1761493),(118,18135842833758628912242693),(119,828752501658509364),(120,12953264180),(121,86321663205428),(122,106113744945204),(123,314470019017617731374547206164),(124,8117414155484079988869),(125,140204444229672),(127,16712015912),(128,9187442423491420397620),(129,86321663090740),(130,118209245290548),(131,563003284903133216),(132,1531277205459083332),(133,12987543734977502650460),(134,1008922871139590228),(135,954848893111279669),(136,2031700),(137,1540278906820091926),(144,15237582619218283315238),(146,15033171992),(148,118210251923508),(151,963853893275656326),(153,38388006922706997457100825),(154,77078356061858435180273852),(155,8560118003803140194344),(161,1148557009912299708),(162,1148544361769934888),(165,1761433),(166,1892404),(168,986394433817002141),(169,1139537712472424501),(171,12953526324),(172,14227767320),(173,9408807846080628858932),(174,136903559790678),(175,532513),(177,114852565035850290759737397),(178,3568500385237318224431173835825506336647749657),(179,12544222867120810532889),(182,1139532215585316948),(185,1459235006060208132),(187,136901613322264),(188,1157562001888428096),(189,17614238560736589261756676584767922201),(190,1531271707766267929),(191,1720444883556819009),(192,232759023736076107084845989908),(195,9408979015304142405672),(203,136354408931537),(205,1585320401322614801),(206,4685864854623078293529),(207,12986944728738264948768),(208,4685909891720541544473),(210,1878068120661958733),(211,140202833830081),(215,9445602261633315610769),(216,3579091736499086163988),(217,68009752068149049088393352),(219,869295893689450548),(220,1585336894333091869),(221,1148536115432579112),(222,140204713033921),(223,869295894830612630),(224,27808430166953310292221974),(225,869295894159302696),(226,1134988479085715496),(227,138002468020357),(232,106114751782952),(233,1315079681447600132),(234,106114751537192),(235,15638257704),(236,8560118009301302313000),(237,1908776),(238,16711622696),(239,11074052136),(240,11611185204),(241,633893309312767016789217656989),(242,11074052148),(243,8560307171478016008233),(247,136902151184424),(248,11745419304),(249,58492522495126516876833653782596550681),(250,11363433067675876794373),(251,11208286248),(252,15503515688),(255,1711436584052023349),(257,1261055728781828116),(264,129757942677641),(265,1783483730917580844),(267,12953526312),(268,12415565864),(269,118206560108584),(270,1148557006153908397),(271,8560118009300832780328),(272,6789194543930004275240),(273,70124818836633944199405608),(274,797232803100098601),(275,382498151756759435198178190410558245904404),(276,519972560685230348484112524615078029770796),(278,9408884439712303423528),(279,15938549880221713530900),(280,12952436776),(282,7140255016105331658526279252738073),(283,614076596539639133972722679824),(284,1585320400316006429),(285,1148544911525953576),(286,1044962122310148136),(287,227055258755097),(288,102266259734690),(290,855785096216633384),(291,3732359554130909231241624115912721),(292,127007888285736),(293,38387896273750158727315488),(297,2535516627715366481951258386341908),(298,124828379849043921597087831),(301,8744801627218558124072),(302,101165002293288),(303,136902083264576),(304,69293270692443292866243940297690202116),(306,1062977068562685992),(307,309518561534693502997133475884),(309,62267243595879287782178950),(311,37782068079683264107937804),(312,1720444884831576111),(314,15384998935372755279892),(315,9408979014754386772125),(317,105016045478050),(318,62871743399174749788635270),(320,4612122914324513988633),(324,53332153114649),(326,106115691200564),(327,34714767686530264332668718887793937254802530877484),(328,980563363679048014214071861308),(331,11806208965891655467037),(332,15385147560759206051860),(333,472950223541132554774550478888),(335,1134990677303369761),(338,1010265461440143035058579062816),(340,136349642924065),(341,58337681405931764069900433),(352,1466420),(370,436899747228958745),(371,1010265462141159845005101645856),(372,846777896961998900),(373,16711622708),(374,846774597487591476),(377,4685968438514355142688),(378,1441255788969795616),(379,475416126771611206299850842134),(388,14429642884),(389,33249297399070480161701920),(390,12416393268),(395,2072801),(399,15385147560757058314260),(400,1148554809747972148),(405,101715093749800),(410,517249969381982002508687944186045084901422),(411,864792293592432692),(412,9445881510652964102334),(414,86321663098932),(415,16710811732),(416,106115556941876),(417,10268745780),(421,1441220604597854240),(433,1711436584051908637),(436,1148554254690189364),(438,9408979025201760682172),(441,1139528367697231896),(443,103366442385460),(444,38388006922706997926920272),(449,140754200363060),(450,1139514621251829812),(456,529902414494705247877689942041),(465,1126006022332702874),(469,9408978994412817498272),(470,3579082704007037354001),(472,1148556460155699264),(474,188022595969049),(475,1148557009911914653),(486,9150431838455087546420),(488,6936846558568276579038940627583052),(489,4612176960270029594628),(497,869295895099056180),(500,631424682789104941212454092945),(505,9798992004),(512,1585320401323089999),(519,262470492332633250670230126598),(520,15089733919008555704326),(525,16912449560),(528,9408708775685859311769),(529,68725181423645),(531,846777896961876020),(536,13208422760010325221414),(538,1153061709319626945),(542,15053020595190753755202),(546,136353803935839),(552,14021056788617746849869),(556,1711436586065436741),(557,6937213028115049209506926433067090),(559,29319845686869884097708052),(564,101166815035444),(576,828760197904244788),(577,31133308234798268361678855),(591,15101280465),(605,86321931657268),(612,1022420481855488052),(614,139104865665236),(623,136904230830164),(626,127006948868228),(639,38387896242240905932324934),(642,106115623993396),(644,28412966877232324765974536),(646,139101174136884),(673,139101174267956),(684,1135030266232471708),(685,139654620258367),(687,106115489759284),(688,136901949448244),(702,101166680875060),(704,29319919527918515348176916),(708,828760198508224564),(712,262474421489161483201370275844),(721,77077323035185856701276317),(722,26643054691),(734,108207346826211459544408102),(735,108202919607636519172038694),(737,19647258394216945212899348),(739,876630),(750,10330559516384881221654),(756,4575283464424686731308),(758,33551491928950896100589612),(760,115465033918169381509677135),(763,15089828501747556081668),(779,1843284),(784,131407076245678),(786,91269733990452),(787,1261030437330010129),(793,4686035992508765700121),(800,8264825944947502260245),(803,4686036001307006566432),(815,9445881522747927412910),(823,17114325164),(824,8265010621120264962076),(829,3579078225700204052500),(834,56494725384528361937416607972364173316),(844,13023815693936053395461),(849,1148557008301646014),(850,1720444885033271343),(867,1135030266232471759),(872,1751936540138848260),(873,1121513967912951894),(877,1842008532686258180),(881,1148554259388358860),(883,3547445),(886,548888),(888,15089778950056423038980),(889,3800466176182080241686),(896,139652338819167),(898,3514649),(899,3547417),(902,114852564932259801674596356),(903,3547421),(907,3252517),(910,1139537163924963430),(912,869298643609600052),(913,14647097636781151133702),(915,3547433),(916,342311506039324676),(917,1783483730447679532),(921,1878099459092267090),(927,2150190453584585897409895756611588),(928,623996741465658408674394505376),(936,3547457),(941,614065412204582456365148192788),(945,140204712779969),(948,139101174472756),(960,37782326446705681499455508),(969,37782510914157413711216669),(973,3383655),(975,3481959),(977,140203303690415),(978,572017632325673008),(980,9371513496330056687701),(984,3481969),(986,138552828133500),(988,1860053722890649650),(991,136354073264332),(992,3449113),(993,136349710737540),(995,257506036793998641153001570311),(1000,2535563671855448907461402672087084),(1009,1441221704109391897),(1020,563003285574426649),(1023,58488181990142461536291120857374621728),(1027,436899747228983321),(1029,1720444885033345118),(1034,104465953792135),(1047,136348636086288),(1051,563000535318634528),(1052,15237582619218283118654),(1055,136902083084312),(1057,1585336894333091865),(1058,10330559509787341668357),(1064,435582200996410978102041023924234304749593),(1066,13023838211936069525533),(1069,3925099952609621029030692009547774545323360284),(1071,13577375654783446548521),(1075,954846144130785364),(1091,8265145769249046364316),(1092,127558852821127),(1095,136903425425432),(1098,5497553122913793253398),(1117,136349240836228),(1158,139654687866904),(1159,2892057),(1160,309514329740841444447195701270),(1162,1720444885033271358),(1163,1540282755446382614),(1167,28412966809682178847457288),(1171,3383639),(1172,3416445),(1174,37783433354953239219109920),(1185,3383679),(1188,1148557009912430812),(1192,12885590080),(1193,1253460),(1195,688152),(1200,3468402264857574031380),(1202,1157565308677881920),(1205,38387896273767753061204000),(1207,141295700901952),(1209,3416405),(1214,3514721),(1230,262470492037476332793191841836),(1239,3416373),(1240,29319661241973535297241117),(1244,14362550358),(1253,29319845709414273399390228),(1254,3514709),(1255,1148557009912398008),(1264,38388006922689403593031712),(1267,6789122481387425939589),(1268,14093884498193632993367),(1272,9482747966750613733440),(1278,1441187618913329184),(1282,3449175),(1288,4686035998007800537108),(1314,314474552489432276285918773270),(1315,139654687866976),(1317,3514711),(1318,3579091735399373381661),(1320,9445881522746383761570),(1322,37783433354950489835978772),(1326,1148554809747972280),(1330,1148555905367113890),(1335,1720444884832018526),(1337,12544348966810663755796),(1341,19647332181193240051105812),(1344,1787965337157812228),(1360,14610298737421724516418),(1363,1585320401322582033),(1365,15385147558010427047996),(1368,10330568516986596392967),(1375,11363577184513824161817),(1387,4612122915425703338009),(1391,27808430166941764950343700),(1395,136353871487108),(1396,139654620504151),(1397,869298643609600157),(1408,1040435979876712623),(1410,1148524020201046182),(1412,1035944471051493460),(1414,1044959369370869893),(1423,38387453479834795660148768),(1427,1148555358832672879),(1428,1585320400853245984),(1434,684626311486185496),(1438,954848893111279751),(1441,37782510954692559136620573),(1444,869296994543485073),(1446,1720444885033214017),(1447,15053020599039849799746),(1448,4686035992508765700128),(1452,202317321011248),(1456,1116998822943662096),(1460,1585320401255964704),(1463,314466089898014508338383159316),(1465,77380661434360918649176254),(1474,119996218156275477900427289),(1482,1711436584052072507),(1486,257506036793989630105254789128),(1493,1720444882952806479),(1496,1441187618108071968),(1507,1144052852139499615),(1509,4686035998008135876640),(1510,1148524018992881814),(1512,257506036793998641153001570312),(1514,12987070831177568526368),(1521,29319919527918515347783700),(1523,1720444885033402462),(1533,29319919527919614859411478),(1534,1153060609606516909),(1537,9924825746548594450498),(1541,309514329740872988338164072470),(1557,1139547610493231288),(1560,77380661294714143345311906),(1564,4612122917624860639254),(1566,1261055727976554521),(1569,1148545463832297679),(1574,1148557007965921437),(1582,1585320401456799761),(1590,1153060608667254963),(1604,38388006954232195318456352),(1607,15385147560759206117436),(1610,9445881522748464136354),(1613,6789122479188201341073),(1614,16040902799),(1627,12987070831177568526401),(1628,1540300897388216345),(1630,1720444885033345086),(1641,4612122914324849532953),(1649,869295895099048086),(1658,140204712902849),(1661,1153061709118423233),(1670,8701416192574667034928528532701188),(1675,1914090322020597808),(1700,106115691282594),(1711,3911115110478942609412),(1721,9371990951566763212966),(1722,1116978479696093205)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2613987 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x241a011c1510f7d 0x14ac414801f189a 0x23a428d80e7119e 0x2ec27980191146) (w 0x31200cc4f311d2 0x7e10b81bb0752 0x28a00cc4ed0031 0x52c00c4031801a)) (q (w 0x85c0c380148033 0x52026c00d006b 0x882030c2170d2e 0x12740e4882f16c2) (w 0x92446787930f02 0x241c582801f058e 0x134482836100c2 0x66400c821703f2))) (q (q (w 0x203441480db11d2 0x183c2b780f6809b 0x23a406d81990032 0x2ba030c8cf101a) (w 0x234636806b08ca 0xa1413f82ff036a 0x2dcc32f800b193a 0x7c0de83a90756)) (q (w 0x13a4030890712de 0x20a41d98673042e 0x136006804d11e6 0x58404385151805) (w 0x126c24e824f004e 0x9bc5a187810e1e 0xd84021822f0f26 0x23e400c804d120a)))) (q (q (q (w 0x36c47481991172 0x2ba021c80d1052 0x9fc0da846d00d6 0x221c0058c9d0c42) (w 0x7c0de83ab032e 0x85c030890719ea 0x20a447984e90172 0x3401a800d0086)) (q (w 0x2c00285588017 0x29bc479400b8086 0x1e2c00a863f1286 0x1a5c2b7884317c6) (w 0x63c10b80e30032 0x241c0c38276806b 0x13a44678217006a 0x3400588e9101a))) (q (q (w 0x130c02e870c806b 0x1c1c4b989290272 0x2a9c4e587970f1a 0x1b408a87ed093a) (w 0x241c1d480e300ea 0x640c788f30c8e 0x76c1324043801a 0x18fc49486790bf6)) (q (w 0x2f545f183fb0f1a 0x74021855d0dc6 0x38c3238907003e 0x6447984e9119e) (w 0x4da021c18f042e 0x19440eb81df161a 0x85c00a801f0476 0xd4482804303f2))))) (q (q (q (q (w 0x2e474880d0016 0x2ca42ce8b6902f5 0x1a40a040158346 0x1c1c37389730bba) (w 0x543cb878d0ea2 0x6400288cf01c6 0x228c0d188b911f2 0x2e474880d0016)) (q (w 0x16ec2b58d0d0f41 0x183c2ea873f01ee 0x7d40e4815311e6 0x12b425583f5157e) (w 0x130c26386450c86 0x22e447c89af12e6 0x38c0cc8423120a 0x21541a6835d119e))) (q (q (w 0x233c00c81b90f1a 0x215437f80ac803f 0x27a01ac0e304ea 0x4d2021c6ff0f1a) (w 0x7c4838035068a 0x23e400c8423120a 0x7e46788e91172 0x1e5c1d086450135)) (q (w 0x15bc4218b6f17c6 0x6446780e311f2 0x228c002801f11d2 0x63c339880d0016) (w 0x1a1201ac80d11d2 0x12b408d804d92e6 0x1e3434c8bab0bfa 0x11c4968be31222)))) (q (q (q (w 0x196c0c7856f1086 0x23e44838035120a 0x6446780e31172 0x2034005800511d2) (w 0x11e1c08134806b 0x1ca424c811b08bd 0x7d433c845907a6 0x191431f84ad0956)) (q (w 0x25cc49484c3098e 0x10c0c780e3135e 0xd40238905031e 0x14467801f1052) (w 0x22e447c80191146 0x7e00588e9101a 0x1d4438386e7011d 0x233c07180150f2e))) (q (q (w 0x23e400c801f000a 0x2c474880d1172 0x1fc0e2400b89da 0x660068240802b) (w 0x1c8200fc00d14c9 0x345754035801a 0x11e00683848087 0x30c202ec00d1691)) (q (w 0x3464a4061801a 0x1ae0068d4880d3 0x4a036c00d01a9 0x340d74013801a) (w 0x1de006828c80eb 0xfa203fc00d04f5 0x340284087801a 0x23600680f480a3)))))) (q (q (q (q (q (w 0x56a047c00d14a1 0x34039409b801a 0x27e006822280e7 0xa6a051c00d03c5) (w 0x3405440ad801a 0x2e27a800a801b 0x17a2054c1db03b1 0x63c07b40af86a2)) (q (w 0x2a05bc60f0ade 0x334c47a400b89e6 0x1426640b99192 0x31600580bb920a) (w 0x34e0058ae911b9 0x202c3eb8a051971 0x233c25480d301ab 0x237448386730002))) (q (q (w 0x15e406a40e78016 0x10242ba84fe81ab 0x2c04399877a81eb 0x15e46b983d1074e) (w 0x2a842d2821703f2 0x241c32d88f91172 0x12a447985a703ae 0x23743398001119e)) (q (w 0x8f426b41178016 0x15d45f387d7140a 0x12a429981170c2a 0x237400085a7119e) (w 0x75c48386730016 0x31445180e711e6 0x148c0884117901a 0x35208bc0c5022e)))) (q (q (q (w 0x446780d58952 0x39e07388f28237 0x1ec04e86a50fa1 0x1e0c52586e70fb2) (w 0x23e445c80d307a2 0x12a407185b7120e 0x148c299800b11ba 0x34e3398001119e)) (q (w 0x2f9c3eb8a0508b5 0x34c23986150aea 0x17642d388cf0952 0x19cc00588dd0002) (w 0x31408b80e7120e 0x19cc00040d3901a 0x237401b890681cf 0x34c062880d0016))) (q (q (w 0x83403186da806f 0xb346b981f91562 0x169413987b9057a 0x10f4114826904e2) (w 0x7fc33e899d1542 0x1f342d385d90be2 0x1c1c39389271286 0x17fc3bb876f139a)) (q (w 0x38c2548a550986 0x23e445c80e7119e 0xdc00588dd101a 0x23cc48380c50cb6) (w 0x45e07380c481a7 0x233c07184a914a9 0x237406985fd022e 0x196c01b880d0016))))) (q (q (q (q (w 0x1dba069c907018a 0x233c07184c3047e 0x203406984af01ce 0x31401b800b11ba) (w 0x19cc08d880c806f 0x2c46e80c5006e 0x2c2224037920e 0x39e0eb822c81a7)) (q (w 0x2374479801b0001 0x1040b340018016 0x203400088cf017e 0x2c46e88f30036) (w 0x24c30384708083 0x22ec03c827c8127 0x8941d1814f0122 0x10c049801f0032))) (q (q (w 0x1e8c1fc88890146 0xec19c85a70bb2 0x69c24f83a90d76 0x20a4021c1ad0062) (w 0x6c482851b0a6e 0x23a4451803711e6 0x237400088cf0082 0x5427240798016)) (q (w 0x8ec073810f0592 0x71c0f340158062 0x167c021401f803e 0x7c67d8c3d1052) (w 0x169c2ec87a307f2 0x130c3bb8707002a 0x233c07184a900f2 0x23a435d803b0002)))) (q (q (q (w 0x23cc00d83a90082 0xdc406800b11ba 0x16fc6af40019146 0x274262800f0bda) (w 0x1e7c422813d00f6 0x1dfc38386e712e6 0x157448b87830ef6 0x127c2ea85a3023a)) (q (w 0x23a441481a70062 0x14a429b85330a46 0x45c46780e30952 0x23e445c851b0176) (w 0x237400088a3101a 0x2032007c0370016 0x237408b88cf0512 0x6140e040158016))) (q (q (w 0x23742548829023a 0x2d840d9401b8016 0x33ec356866d193a 0x4f43f6855d00b6) (w 0xc408e862712c2 0x1aec0d3849f0036 0x1ddc383801511d2 0x233c07184a90986)) (q (w 0x16dc1d4800f022e 0x2c46e88a30002 0x4ea000c037101a 0xaa4010400f844e) (w 0x400288cf000e 0x2c46e88f91172 0x68c0074001901a 0x66c0e187ec801f))))))) (q (q (q (q (q (q (w 0xa643c0878d0392 0x14467852901d2 0x91c03a87ec802b 0x2374467858d0d8a) (w 0x1240a2401b8352 0x14a400a88290036 0x2c0428005119e 0xcac06286731146)) (q (w 0xc4c00040158002 0x14a452289068037 0xc63cf8260803f 0x233c46e88951935) (w 0x1dfc06b8030806f 0x245c2ea89610ef6 0x14a400588dd11e6 0x6425280228063))) (q (q (w 0x176462187a304fa 0x22400480310b4e 0xdc3e18127003a 0x20a40c181930fda) (w 0x14a400f8a4d1816 0x400288cf0952 0x6c00588dd0ad2 0x6629489528013)) (q (w 0x1fb40c985691816 0x2c46e80090102 0x5406288a30002 0x1f3420082908013) (w 0x42464789cd0f1a 0x6c45140158a52 0x233c0b8804a8037 0x1f144a18915022e)))) (q (q (q (w 0x31432d80190cfa 0x23e445c89070ace 0x24000800b11ba 0x1d8c03680b2803f) (w 0x24144b783a9043a 0x8e34b81151146 0x7ec0df8247046d 0x279c1f9807100a6)) (q (w 0x34c52688290352 0x2f3400288cf0952 0x237401180190116 0x45445180010016) (w 0x2600f801b0012 0x196433a8b270c6d 0x146c07e816e8033 0x25f40cf8599119e))) (q (q (w 0x64c48a82590fb2 0x1fb41c9806b093a 0xc4c3a0807507ba 0xd142c689070d8a) (w 0x19cc069800b11ba 0x3141b088290352 0x6e00088a30012 0x237400082470fd9)) (q (w 0x155200fc5290016 0x3e404486c704d6 0x6fc0a887c3024e 0x7c15582b100ba) (w 0x108427e895300fa 0x6c189808b0752 0x19cc1b088290352 0x228c2c68001018a))))) (q (q (q (q (w 0x5ca004c009068a 0x2aac36881630eaa 0x35c07581231252 0x32dc0d88c0b0f1a) (w 0x1c1aa8529032a 0x34c00288cf0037 0x2c46e80091172 0x23a428180008013)) (q (w 0x4540c040018012 0xcfa004c0b3068a 0x237c4dc88030502 0xd84000800b009e) (w 0x4005804f11be 0x8e0e680ec803f 0x47409d80950df9 0xde28388088063))) (q (q (w 0x13ec44b8c2b11a1 0x232201dc0ff03ba 0x5c27d88d30062 0xc606d8001000e) (w 0x4642fb8a810065 0x255a019c239023e 0xdb2018c0070062 0xc5467a87630012)) (q (w 0xec42b489510752 0x4003801712ca 0x2342004c0db0062 0x3fc0ee84fb139e) (w 0xf9c1f585bc8083 0x81c1058b590066 0x1ec44be82d90282 0x1d3c3cd89af0f82)))) (q (q (q (w 0x1d1c3a4874b0e9a 0x36c15089fd0b86 0x5c00483530046 0x400380310082) (w 0x255a004c00712ae 0x7c00380090332 0x9c12786f08013 0x1e0424e849b169e)) (q (w 0x3a44d8867b04de 0x195a011c53106c2 0x77427d802793e2 0x1bfc61e403181fe) (w 0x255a019c0db063e 0xcc37680370046 0x624004801f0002 0x13ec144881e8013))) (q (q (w 0x2c4108001005a 0x1c26f40098012 0x7e000800b11aa 0x208c00f842309bd) (w 0x200a004c0010012 0x1404000401f9372 0x237a004c0090047 0x1c01d402d809e)) (q (w 0xce0058001005a 0x36201dc4fb0001 0x95403a878b18ba 0x175435f8567062a) (w 0x5b2021c0170e3a 0x10c0668c4d086a 0x231c44b888f0d7e 0x24019803b11a2)))))) (q (q (q (q (q (w 0x2c000802d000e 0x27f4057885e8067 0x1eac24d839b072e 0x2541858b1f0e8e) (w 0x68c150860f0ace 0x216c2cb40438baa 0x25401e878b095e 0x1bcc02080cd0ace)) (q (w 0x22a4465800902aa 0x1c46880170e3a 0x68c0058001005a 0xec4638033023a) (w 0x2c000802d000e 0x1d343068d16807b 0xe242fd89fd00d2 0xa840a18949068a))) (q (q (w 0xedc04740418d62 0x334358804102da 0x17540d180090086 0x5c38e88c7007a) (w 0x1c01d803311a2 0x4740058001005a 0xce0058001005a 0x2344019850706e5)) (q (w 0x401680070076 0x162019c0230016 0x1e5c3c58707124e 0xf61aa81a3020e) (w 0x238a020c39111a9 0x15a400d40438172 0x12629480b68037 0x3fc0248a5d11c1)))) (q (q (q (w 0x38c00b88d70066 0x2c369803b118a 0x2dc47040498002 0x1f9c1a281ab010e) (w 0x1b4c02483ad0502 0x231444c80e30a52 0x5c00588d511ae 0xec01980090002)) (q (w 0x1d43c6810a8093 0x59c0f7817912e6 0xe4464889d0342 0x2a40354039802e) (w 0x1f940ea8083013e 0x29bc3ec897d18ba 0x7bc018865b0ace 0x19cc01c80ff112e))) (q (q (w 0xec00480010512 0x8d2018c0490066 0x1f5c37e878b140a 0x183c2b389e904aa) (w 0x9a01cc8c90baa 0x225c18a80390bc6 0x40188ad7002e 0x9e024803b0066)) (q (w 0xc600b80d511c5 0x7bc01880a10cad 0x1f440e0403181fe 0x72c0f589af00f6) (w 0x2e745e886ff0aee 0x474313818b0a12 0x1d43f480650546 0x175418a80d50142))))) (q (q (q (q (w 0x226c32084a90062 0x238c45888e5118e 0x5c0988049004e 0xec01980090002) (w 0x126c206804c804f 0x3ac1bc84ff0faa 0x159c07a89e901ae 0x12a432d860f1422)) (q (w 0x3ec41f40318a52 0xdc0528031121a 0x2c00f803b111e 0xe600080330dda) (w 0xd3c167872700cd 0x1ca408480150eee 0x35c2ea85ff0bfa 0x1034376872301d6))) (q (q (w 0x249c3d884d70c76 0x16042c9878b0f22 0x2cd43ee849d0ad2 0x141c35c817700ea) (w 0x243429484a90012 0xec44780370062 0xcc376800b003e 0x20fc00080a50baa)) (q (w 0x401381250072 0x232c08e800e8013 0xcc01d8cd31152 0x2c0868040801f) (w 0xcc0048cd30076 0x18c42188334802b 0xf0c14a86290c5e 0x1d3c3e687a1008a)))) (q (q (q (w 0x104424c803f123e 0xf4173859b0bee 0x41c28f8591002a 0x33c06f83550346) (w 0x10c46588a9001e 0x2c02080170ce6 0xcc0048cd30076 0xf42cb400f8002)) (q (w 0x19cc021800f002a 0x1040d18001002e 0x2466988cb0016 0x82007c03b0066) (w 0x22c447288c7031a 0xec0058041001e 0x2007c0330012 0x7c00d803b111e))) (q (q (w 0x3c376800b024a 0x392000c0230012 0xb246714009862e 0x6345d8400b8256) (w 0x150c0f28072801f 0x1dc08040158002 0x16ba00bc0010a1a 0x1fc40a401b8992)) (q (w 0x7dc10c821f026e 0x13ec00240218002 0x95c12d801a800b 0x6e00080a70182) (w 0x8e0c787050161 0xb2013c60f01ed 0x243c0b24031800e 0x1634011874f03e6)))))))) (q (q (q (q (q (q (q (w 0x14a441b82a10262 0x417440338346 0xe60008156806f 0xb0201dc00105d9) (w 0x40e9403d8002 0x10600081e0807f 0x1da2021c00103c9 0x41bb40458002)) (q (w 0xd600080348093 0x11a025c0010705 0x41e640478002 0x13e0008468809b) (w 0x1412029c0010901 0x42a140598002 0x176000855e80b7 0x109a032c0010ac1))) (q (q (w 0x42be40678002 0x1ae000858880d3 0xd0a036c0010641 0x431240718002) (w 0x1e6000867080eb 0x4a03dc00106d1 0x402a40138002 0x1de000807680ab)) (q (w 0x53203ec001066d 0x407940818002 0x21600083e28107 0xbaa043c0010619) (w 0x425d40898002 0x23e00083408117 0x40a048c0010679 0x402840938002)))) (q (q (q (w 0x25600080a680a3 0x23204ec00101e1 0x4080408d8002 0x26e000809a813f) (w 0x412051c0010431 0x407740a78002 0x2be00082308153 0x972058c0010169)) (q (w 0x403940b38002 0x2d6000821a80e7 0x6da006c0010019 0x401440b78002) (w 0x600081288053 0x2e63da80310999 0xfca05fc15d11b9 0x28c04a80710152))) (q (q (w 0x3163fc88e88153 0xf4035808307e5 0x233a041c0a30166 0x33626a8005067e) (w 0xbfc573802f0159 0x241402381f1009e 0x2cc0588095007a 0x156c1df402f8146)) (q (w 0x30400d828b00c2 0x2f540cd855d105e 0xa643a4878d03b6 0x1b3447488290a56) (w 0x25401e802f0ce6 0x2cc06580b1068a 0x20c0af83b30146 0xaa017c0cd016a))))) (q (q (q (q (w 0x25cc4948a730c7e 0xbe279802e816b 0x13c17f88670159 0x25401e800503e2) (w 0x13e05180b30162 0x11a017c4ed005d 0x842027c0b1009e 0x28c04a801b04c6)) (q (w 0x19bc04f401b8162 0x12c00dc6c90036 0x2cc467850701fe 0x13c01783b30146) (w 0x2e2027c617000a 0x27e027802f000a 0x7dc122807f0441 0x25401e80a900de))) (q (q (w 0x13a037c0b10146 0x204479809f01aa 0x1bc406802f11ba 0x244337824480ff) (w 0x28c059803d00d2 0x10c203fc07f120e 0xe4c0f483bf0c5a 0x17b409783010606)) (q (w 0x19f433f83630bfa 0x1e743e680bd172a 0x14dc05a89cd0e92 0x1fc4148b3d02fa) (w 0x23cc46e806f101a 0x20401e80051172 0x2cc06580b1068a 0x27c017815f0146)))) (q (q (q (w 0x6c059404f809e 0x27c339802f0766 0x3fc01080a90096 0x13c05880a3012a) (w 0x228a00dc04f0a02 0x6c058800d09e6 0x8844338050805f 0x225c01a81d103e2)) (q (w 0x2cc0588095000a 0x228a01ac01b0146 0x226a027c01b015e 0x229c08e86b705ee) (w 0x20c3fd881b033a 0x3401088990152 0xd402780ff0096 0x2c41a2801b005e))) (q (q (w 0x104024400d812a 0x1e94474401b808e 0x23cc307800d0542 0x115420740218102) (w 0x1ec40f6885f0c72 0x19842bd80ab1072 0x92c58f87470e9a 0x1754150839d0fc6)) (q (w 0x84278880d0c1e 0x57c04088b911e6 0x8600684d50b8e 0x21c053801b0135) (w 0xa5c3cb87fe8037 0x4ec41487070a56 0x10c01d80cb0126 0x3c01e81150612)))))) (q (q (q (q (q (w 0xd1415083c10662 0x22e4011874f13fa 0x57c06684d50b8e 0x84483801b101a) (w 0x84a017c00d120a 0x18c126803f0e2e 0xc1c0f48215041e 0xf044fe8393005e)) (q (w 0xf4011874f0e4a 0x33426a85c702be 0x23cc2ea88b90542 0x6c406800d0102) (w 0x23a44828021120e 0x19bc0238bfc8037 0x6c35986a3075e 0x8448289070cca))) (q (q (w 0x32c0148d748037 0x99c2184023807a 0xac5ca80bd0cfe 0x1d1c3a4879b1252) (w 0x20a40f4835b077e 0x1a403a83930486 0x21c3e180010136 0x14a4019880d00e2)) (q (w 0x13542e3815f11d2 0x8448388b9019a 0x23cc2ea801b0542 0x13cc276800d0102) (w 0x56200dc0bb0003 0x2d343ec897d033e 0x7c2b4815f000a 0x1ea010c001024a)))) (q (q (q (w 0x20340d889070196 0x1400d8021119e 0x7c092856902be 0x454605401b8002) (w 0x32c01b807d068a 0x1c254852917c6 0x15a400d8089111e 0xecc01e8005024a)) (q (w 0x6e000801f02be 0x2d4417980071611 0x7c0af8081000a 0x8600682a10002) (w 0xc04414839304a5 0x21c3e180cb0116 0x2034003807b00e2 0xf400288cf120e))) (q (q (w 0xa84000801f02be 0x6c2808021001a 0x23cc4f080b88037 0x204002839d119e) (w 0x34150800102be 0x24a43d8828e8043 0xe5433b835912e6 0x170c37f87030732)) (q (w 0x4741018a7b15be 0x114400c40298952 0x16442ae8291034a 0x136426d8113170a) (w 0x24a43e087b1076a 0x1d2c3a6892712e6 0x12a408e87470e92 0x1cfc3e38a808033))))) (q (q (q (q (w 0x3c1a583590e56 0x8c337801913fa 0x175401480e101a2 0x241c45c88f311f2) (w 0x233c46e80b9023a 0x20400282a10042 0x6c098800102be 0x5fc462400f801a)) (q (w 0x404080051192 0xa843f187471286 0x2fa010c00d0036 0x8401889e10c66) (w 0x40af839d0542 0x86007800d0036 0x14b43c1875110a1 0x47461c8bfb09b2))) (q (q (w 0x15c3a788508047 0x120c01184b10022 0x231c08686f31872 0x232c00682a102be) (w 0x47404088c91152 0x43da801b118a 0x3c01088d30026 0x460078501000a)) (q (w 0x171c45680330185 0x44018800d0036 0x291a009c00f0002 0x4c00782890042) (w 0xbd2010c01b0022 0x34433780370032 0xa403480cb01c2 0x37447288b11046)))) (q (q (q (w 0xa84044815f007a 0xa2400685d5023a 0x4c00780010062 0x1404010801b0022) (w 0x14044714013801e 0x4c45a88ef0066 0x6c00780110062 0x6000800d0102)) (q (w 0x2034000809d1145 0x24140648bca801f 0x1340358345008a 0x63c02c812d15ce) (w 0x237447480770072 0x401e80051146 0x5d465e4011801e 0x1c3c4a1812102c2))) (q (q (w 0x175433e87cf0f8a 0x35d441481850a6e 0x196c026806b068a 0x24140968ae703d2) (w 0xe418b805905fe 0x228c47988dd00ee 0x20401e81110022 0x3c0988001001a)) (q (w 0x233c06280b88023 0x4426a800f000a 0x233c06a88f28027 0x4c2c680090f6a) (w 0x204002801109aa 0x52436d4009801e 0x4fc0b082a500be 0xa64383870f0f1a))))))) (q (q (q (q (q (w 0x23a4064818f045e 0x4542e3800f001a 0x10c02d806b003a 0x14c0658067068a) (w 0x2c046812d07e6 0xe401e88dd010a 0x1446780011146 0x1aec2bf8060801b)) (q (w 0x241c4148905001a 0x10c035805b1172 0x2c046812d07e6 0x23744518039010a) (w 0x2e0048001007a 0x1340478d750eb5 0x23401c8055023a 0x241c00384a91146))) (q (q (w 0x1400488cf0016 0x1e00781310002 0x20fa004c00104be 0xc44d802505ca) (w 0x2400288970952 0x1c2808001000e 0x32432388d08007 0x223c4638015031e)) (q (w 0x20400288c9118a 0x1dc0328089016e 0x106a004c0070006 0x542b781891912) (w 0x7c40287f10c1e 0x22405b809d014a 0x1c001807700ca 0x324013400b8012)))) (q (q (q (w 0xa7c5e388f50196 0x1cc00a8053018e 0x20401e8005005a 0x22405b8697013a) (w 0x1c001807700ca 0x13cc003400d8012 0x1c040c78c88801f 0x3c46b88d50c1e)) (q (w 0x2400586970102 0x260038501001a 0x3c47085e300d9 0x260048003000e) (w 0x4340c780c912d5 0x2044478b09118e 0x1400b87b50cb6 0x274097805d011e))) (q (q (w 0x1dc032800909aa 0x2e0018007011a 0x1fc404c8189012d 0x17404780a5100a) (w 0x23403b8065025e 0x1c04e80170f6a 0x1400484d50006 0x1e40998824801b)) (q (w 0x204005800d033a 0xd1400280170f6a 0x274097805d011e 0x1dc032800909aa) (w 0x14040018007011a 0x178c025400b800e 0x201c486400d800e 0x28435c89f10f52))))) (w 0xc0038001001a 0x580050012 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h56 h58 h59 h60 h64 h91 h100 h108 h114 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2613987 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3929,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z982 91),(R u114 Z1755 114),(R Z2778 u50 50)⟩,⟨⟨(R u100 Z185 100),Z4039,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u85 Z1166 85),(R u37 Z1974 37),Z3186⟩,⟨⟨Z501,Z4160,Z501,Z501⟩,(R (R u91 Z1390 91) u123 123),(R u108 (R u100 Z2266 100) 108),Z3434⟩,⟨(R u15 Z749 15),Z1542,Z2416,Z3722⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3951,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1036,Z1810,(R Z2855 u120 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4074,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u56 Z1200 56),(R u100 Z2044 100),Z3241⟩,⟨(R u15 Z525 15),Z1433,Z2333,Z3510⟩,⟨Z795,(R u15 Z1573 15),(R u108 Z2478 108),Z3791⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3995,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1890 101),(R u57 Z2925 57)⟩,⟨⟨(R u65 Z443 65),Z4101,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u121 (R u91 Z1265 91) 121),(R (R Z2138 u44 44) u58 58),Z3306⟩,⟨(R (R Z591 u28 28) u44 44),(R u85 Z1493 85),Z2362,Z3598⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R Z1631 u28 28) u64 64),Z2627,Z3861⟩⟩,⟨⟨⟨Z152,Z4017,Z152,Z152⟩,(R u85 Z1109 85),(R u37 Z1915 37),(R u57 Z3117 57)⟩,⟨⟨Z474,Z4132,Z474,Z474⟩,Z1326,(R u108 Z2201 108),Z3333⟩,⟨Z694,Z1519,Z2385,Z3651⟩,⟨(R u114 Z927 114),Z1657,(R u100 Z2683 100),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3934,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1001,Z1782,Z2799⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u85 Z1171 85),(R u101 Z1988 101),Z3199⟩,⟨⟨Z505,Z4167,Z505,Z505⟩,(R u91 Z1421 91),(R u108 Z2272 108),Z3445⟩,⟨(R u15 Z781 15),Z1546,(R Z2431 u79 79),Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3958 u60 60),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1040,(R u100 Z1848 100),(R u56 Z2869 56)⟩,⟨⟨Z379,Z4081,Z379,Z379⟩,Z1214,(R u57 Z2067 57),(R Z3259 u123 123)⟩,⟨(R u91 Z548 91),Z1438,Z2341,Z3517⟩,⟨Z815,(R u91 Z1586 91),(R u114 Z2574 114),Z3823⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3999,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1079 21),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z455,Z4117,Z455,Z455⟩,(R u121 (R u91 Z1277 91) 121),(R u108 Z2145 108),(R Z3314 u120 120)⟩,⟨(R u15 Z619 15),Z1503,Z2369,Z3615⟩,⟨Z883,Z1636,(R Z2641 u123 123),Z3875⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4023,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1129,(R u101 Z1937 101),(R u121 Z3138 121)⟩,⟨⟨Z478,(R Z4138 u60 60),Z478,Z478⟩,(R Z1337 u122 122),(R u108 (R u100 Z2251 100) 108),Z3341⟩,⟨Z720,Z1525,(R u15 Z2389 15),Z3668⟩,⟨Z936,(R u37 (R u1 Z1677 1) 37),(R u100 Z2693 100),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3939,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1012,(R Z1788 u36 36),(R u56 Z2812 56)⟩,⟨⟨Z288,Z4049,Z288,Z288⟩,(R u56 Z1189 56),(R u101 Z1998 101),(R Z3207 u122 122)⟩,⟨Z509,(R u91 Z1425 91),(R u37 Z2285 37),Z3460⟩,⟨(R u15 Z785 15),Z1551,Z2450,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3982,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u100 Z1854 100),(R u56 Z2878 56)⟩,⟨⟨Z404,Z4085,Z404,Z404⟩,Z1222,(R u57 Z2080 57),Z3291⟩,⟨Z565,(R u21 Z1449 21),Z2345,Z3525⟩,⟨Z822,(R Z1603 u79 79),(R (R u114 Z2591 114) u122 122),Z3829⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1085 21),(R u37 Z1906 37),(R u121 Z2943 121)⟩,⟨⟨Z463,Z4122,Z463,Z463⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2158 108),Z3318⟩,⟨Z654,Z1511,Z2374,Z3619⟩,⟨(R Z906 u50 50),Z1646,(R Z2646 u123 123),Z3880⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4028,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 Z1133 21),Z1957,Z3155⟩,⟨⟨Z488,Z4149,Z488,Z488⟩,(R u91 Z1369 91),(R u108 Z2256 108),Z3380⟩,⟨(R u15 Z730 15),Z1532,Z2394,Z3708⟩,⟨(R u91 Z967 91),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2720 21) 37),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3944,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R u100 Z1799 100),Z2849⟩,⟨⟨(R u15 Z308 15),Z4069,(R u15 Z308 15),(R u15 Z308 15)⟩,Z1194,(R u56 Z2019 56),(R (R Z3232 u59 59) u64 64)⟩,⟨Z516,(R u91 Z1429 91),(R u101 Z2320 101),Z3495⟩,⟨Z790,(R u15 Z1561 15),(R Z2459 u64 64),Z3769⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3988,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1064 85),(R u108 (R u100 Z1864 100) 108),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u1 Z421 1),(R Z4097 u60 60),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1235,(R u121 Z2106 121),Z3297⟩,⟨(R Z587 u44 44),(R u85 Z1481 85),Z2353,Z3566⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z1627 u28 28),(R Z2615 u59 59),Z3833⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4013,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1105 85),(R u37 Z1910 37),Z3105⟩,⟨⟨Z470,Z4127,Z470,Z470⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2193 u44 44) u59 59),Z3325⟩,⟨Z688,Z1515,Z2378,Z3639⟩,⟨(R u114 Z922 114),Z1653,(R u114 (R u100 Z2676 100) 114),Z3885⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4033,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1156 85),(R u37 Z1962 37),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z496,(R Z4156 u60 60),Z496,Z496⟩,(R u91 Z1379 91),(R u108 (R u100 Z2260 100) 108),Z3410⟩,⟨(R u15 Z742 15),Z1538,(R u15 Z2401 15),Z3716⟩,⟨(R u91 Z971 91),(R u114 (R u100 Z1750 100) 114),(R u101 (R u85 Z2746 85) 101),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3930,(R u1 Z6 1),(R u1 Z6 1)⟩,Z985,(R u114 Z1757 114),(R u114 Z2796 114)⟩,⟨⟨(R u100 Z186 100),Z4040,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u85 Z1167 85),Z1983,Z3187⟩,⟨⟨Z502,Z4161,Z502,Z502⟩,(R (R u91 Z1391 91) u123 123),(R u108 (R u100 Z2267 100) 108),Z3436⟩,⟨Z777,Z1543,Z2420,Z3724⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3952,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1037,Z1811,(R Z2856 u120 120)⟩,⟨⟨Z360,(R Z4076 u60 60),Z360,Z360⟩,(R u56 Z1201 56),(R u100 Z2048 100),Z3246⟩,⟨(R u15 Z530 15),Z1434,Z2335,Z3512⟩,⟨Z796,(R u91 Z1580 91),Z2485,Z3810⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3996,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1076,(R u101 Z1891 101),(R u57 Z2926 57)⟩,⟨⟨(R u65 Z446 65),Z4102,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 Z1268 121),(R (R Z2140 u44 44) u58 58),Z3309⟩,⟨Z593,Z1496,Z2365,Z3602⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R Z1632 u28 28) u64 64),Z2630,Z3866⟩⟩,⟨⟨⟨Z155,Z4019,Z155,Z155⟩,(R u85 Z1111 85),(R u101 Z1933 101),(R u57 Z3118 57)⟩,⟨⟨Z475,Z4134,Z475,Z475⟩,Z1328,(R u108 Z2203 108),Z3335⟩,⟨Z697,Z1520,(R u15 Z2386 15),Z3661⟩,⟨(R u114 Z928 114),Z1658,(R u114 (R u100 Z2687 100) 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3935,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1005,Z1784,(R Z2803 u120 120)⟩,⟨⟨Z285,Z4045,Z285,Z285⟩,Z1182,(R u101 Z1995 101),Z3204⟩,⟨Z506,(R u91 Z1422 91),Z2276,Z3449⟩,⟨(R u15 Z782 15),Z1547,(R Z2433 u79 79),Z3758⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3959,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1041,(R u108 (R u100 Z1849 100) 108),(R u56 Z2871 56)⟩,⟨⟨Z400,Z4082,Z400,Z400⟩,Z1216,(R u57 Z2070 57),(R Z3260 u123 123)⟩,⟨(R u91 Z554 91),Z1439,Z2342,Z3521⟩,⟨Z817,Z1588,(R u114 Z2580 114),Z3826⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4000,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1080 21),(R u101 Z1901 101),(R u121 Z2940 121)⟩,⟨⟨Z459,Z4118,Z459,Z459⟩,Z1288,(R u108 Z2147 108),(R Z3315 u120 120)⟩,⟨(R u15 Z621 15),Z1504,Z2371,Z3616⟩,⟨Z894,Z1641,(R Z2642 u123 123),Z3876⟩⟩,⟨⟨⟨Z173,Z4024,Z173,Z173⟩,(R u21 Z1130 21),(R u101 Z1939 101),(R u121 Z3143 121)⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,(R Z1338 u122 122),(R u108 Z2252 108),Z3351⟩,⟨Z721,Z1527,Z2390,Z3670⟩,⟨Z943,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2710 21) 37),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3941,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1013 u28 28),(R u100 Z1796 100),(R u56 Z2813 56)⟩,⟨⟨Z293,Z4065,Z293,Z293⟩,Z1190,(R u101 Z1999 101),(R Z3209 u122 122)⟩,⟨Z511,(R u91 Z1426 91),(R u37 Z2287 37),Z3467⟩,⟨(R u15 Z786 15),Z1553,(R (R Z2456 u44 44) u64 64),Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3983,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1060 85),(R u108 (R u100 Z1859 100) 108),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z405,Z4086,Z405,Z405⟩,Z1225,(R u121 Z2096 121),Z3293⟩,⟨Z566,(R u21 Z1455 21),Z2346,Z3559⟩,⟨Z823,Z1606,(R (R u114 Z2592 114) u122 122),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1086 21),(R u37 Z1907 37),(R u121 Z2944 121)⟩,⟨⟨Z465,Z4123,Z465,Z465⟩,(R (R Z1311 u28 28) u58 58),(R Z2168 u122 122),Z3321⟩,⟨(R (R Z670 u69 69) u79 79),Z1512,Z2375,Z3620⟩,⟨(R Z908 u50 50),Z1647,Z2647,Z3881⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4029,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u21 Z1140 21),Z1958,Z3158⟩,⟨⟨Z491,(R Z4151 u60 60),Z491,Z491⟩,(R u91 Z1372 91),(R u108 (R u100 Z2257 100) 108),Z3390⟩,⟨(R u15 Z736 15),Z1533,(R u15 Z2395 15),Z3710⟩,⟨Z968,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2736 85) 101),Z3920⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3946,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1021,(R u100 Z1800 100),Z2850⟩,⟨⟨(R Z323 u5 5),Z4070,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u56 Z1195 56),(R u56 Z2025 56),(R (R Z3233 u59 59) u64 64)⟩,⟨(R u15 Z517 15),(R u91 Z1430 91),Z2329,Z3505⟩,⟨Z792,Z1562,(R (R Z2460 u44 44) u64 64),Z3784⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3989,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1066 85),(R u100 Z1867 100),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z429,(R Z4098 u60 60),Z429,Z429⟩,(R u57 Z1242 57),(R u121 Z2109 121),Z3300⟩,⟨(R (R Z588 u28 28) u44 44),(R u85 Z1482 85),Z2354,Z3568⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z1628 u28 28) u64 64),(R Z2616 u59 59),Z3835⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,(R u85 Z1106 85),(R u37 Z1911 37),(R u57 Z3106 57)⟩,⟨⟨Z471,Z4128,Z471,Z471⟩,Z1316,(R (R Z2194 u44 44) u59 59),Z3327⟩,⟨Z689,Z1516,Z2381,Z3641⟩,⟨Z923,Z1654,(R u114 Z2677 114),Z3886⟩⟩,⟨⟨⟨Z181,Z4035,Z181,Z181⟩,(R u85 Z1157 85),(R u37 Z1969 37),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z497,(R Z4157 u60 60),Z497,Z497⟩,(R u91 Z1381 91),(R u108 (R u100 Z2263 100) 108),Z3417⟩,⟨(R u15 Z743 15),Z1539,(R u15 Z2402 15),Z3718⟩,⟨(R u91 Z979 91),(R u100 Z1751 100),Z2753,Z3925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3931,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,(R u114 Z1758 114),(R u114 Z2797 114)⟩,⟨⟨(R u100 Z187 100),Z4041,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u85 Z1168 85),(R u101 Z1986 101),Z3188⟩,⟨⟨Z503,(R Z4165 u60 60),Z503,Z503⟩,(R (R u91 Z1392 91) u123 123),(R u108 Z2268 108),Z3437⟩,⟨(R u15 Z778 15),Z1544,Z2425,Z3742⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3954,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1038,Z1817,(R u56 Z2862 56)⟩,⟨⟨Z365,Z4077,Z365,Z365⟩,(R u56 Z1202 56),(R u100 Z2050 100),Z3252⟩,⟨(R u91 Z541 91),Z1435,Z2336,Z3514⟩,⟨Z797,Z1583,(R Z2511 u50 50),Z3816⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3997,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1077 21),(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨(R u65 Z447 65),Z4114,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1271 121),(R (R Z2141 u44 44) u58 58),(R Z3311 u120 120)⟩,⟨(R u108 Z595 108),Z1500,Z2367,Z3613⟩,⟨(R u85 (R u65 Z873 65) 85),Z1634,Z2636,Z3873⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,(R u85 Z1112 85),(R u101 Z1934 101),(R u121 Z3132 121)⟩,⟨⟨Z476,Z4135,Z476,Z476⟩,Z1331,(R u108 Z2205 108),Z3337⟩,⟨Z708,Z1521,Z2387,Z3665⟩,⟨(R u114 Z929 114),(R u37 (R u1 Z1666 1) 37),(R u114 Z2688 114),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3937 u60 60),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1010 u28 28),Z1785,Z2806⟩,⟨⟨Z286,(R Z4047 u60 60),Z286,Z286⟩,Z1187,(R u101 Z1996 101),(R Z3205 u122 122)⟩,⟨Z507,(R u91 Z1423 91),(R u37 Z2278 37),Z3456⟩,⟨(R u15 Z783 15),Z1548,Z2435,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3960,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1044 21),(R u108 (R u100 Z1852 100) 108),(R u56 Z2872 56)⟩,⟨⟨Z401,Z4083,Z401,Z401⟩,Z1219,(R u57 Z2074 57),(R Z3262 u123 123)⟩,⟨(R u91 Z558 91),Z1440,Z2343,Z3522⟩,⟨Z819,(R u91 Z1592 91),(R (R u114 Z2588 114) u122 122),Z3827⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4003,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1081 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z2941 121)⟩,⟨⟨Z460,Z4119,Z460,Z460⟩,Z1293,Z2152,(R Z3316 u120 120)⟩,⟨(R Z643 u5 5),Z1506,Z2372,Z3617⟩,⟨Z897,Z1642,(R Z2644 u123 123),Z3878⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4025,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1131 21),(R u101 Z1940 101),(R u121 Z3144 121)⟩,⟨⟨Z484,Z4140,Z484,Z484⟩,(R Z1339 u122 122),(R u108 (R u100 Z2254 100) 108),Z3359⟩,⟨Z722,Z1529,(R u15 Z2391 15),Z3680⟩,⟨Z946,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3942,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1014 u28 28),(R u100 Z1797 100),(R u56 Z2814 56)⟩,⟨⟨(R Z296 u69 69),Z4066,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u56 Z1191 56),(R u101 Z2000 101),(R Z3210 u122 122)⟩,⟨Z512,(R u91 Z1427 91),(R u37 Z2291 37),Z3488⟩,⟨(R u15 Z787 15),(R u15 Z1556 15),(R Z2457 u44 44),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3984,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1061 85),(R u108 (R u100 Z1861 100) 108),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z406,Z4089,Z406,Z406⟩,(R Z1230 u120 120),(R u121 Z2100 121),Z3294⟩,⟨Z567,(R u21 Z1461 21),Z2347,Z3563⟩,⟨(R Z825 u79 79),Z1608,(R (R u114 Z2593 114) u122 122),Z3831⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4011 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1103 85),(R u37 Z1908 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z466,Z4124,Z466,Z466⟩,(R (R Z1312 u28 28) u58 58),Z2170,Z3322⟩,⟨Z671,Z1513,Z2376,Z3632⟩,⟨Z920,Z1650,(R u56 Z2654 56),Z3882⟩⟩,⟨⟨⟨Z178,(R Z4031 u60 60),Z178,Z178⟩,(R u21 Z1144 21),(R u37 Z1959 37),Z3167⟩,⟨⟨Z492,Z4152,Z492,Z492⟩,(R u91 Z1375 91),(R u108 (R u100 Z2258 100) 108),Z3395⟩,⟨(R u15 Z740 15),Z1536,Z2399,Z3713⟩,⟨Z969,Z1712,(R u101 (R u85 Z2742 85) 101),Z3921⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,Z1028,(R u100 Z1801 100),Z2851⟩,⟨⟨Z333,Z4072,Z333,Z333⟩,(R u56 Z1197 56),(R u56 Z2031 56),(R (R Z3234 u59 59) u64 64)⟩,⟨(R u15 Z519 15),Z1431,Z2330,Z3508⟩,⟨Z793,(R u15 Z1563 15),(R (R Z2461 u44 44) u64 64),Z3786⟩⟩,⟨⟨⟨Z87,Z3990,Z87,Z87⟩,(R u85 Z1068 85),(R u37 (R Z1888 u5 5) 37),(R u57 Z2923 57)⟩,⟨⟨(R u65 Z434 65),Z4099,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u57 Z1245 57),Z2112,Z3302⟩,⟨(R (R Z589 u28 28) u44 44),(R u85 Z1488 85),Z2358,Z3569⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R Z1629 u28 28) u64 64),(R Z2618 u59 59),Z3840⟩⟩,⟨⟨⟨Z146,Z4015,Z146,Z146⟩,(R u85 Z1107 85),(R u37 Z1912 37),(R u57 Z3111 57)⟩,⟨⟨Z472,(R Z4130 u60 60),Z472,Z472⟩,Z1320,(R (R Z2195 u44 44) u59 59),Z3328⟩,⟨Z690,Z1517,Z2382,Z3645⟩,⟨(R u114 Z924 114),Z1655,(R u100 Z2681 100),Z3895⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4036,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1158 85),(R u37 Z1970 37),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z498,Z4158,Z498,Z498⟩,(R u91 Z1384 91),(R u108 (R u100 Z2264 100) 108),Z3432⟩,⟨(R u15 Z747 15),Z1540,Z2411,Z3719⟩,⟨(R u91 Z980 91),(R u114 (R u100 Z1752 100) 114),(R u56 Z2767 56),Z3926⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3933,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z992,Z1765,(R u114 Z2798 114)⟩,⟨⟨(R Z270 u5 5),Z4043,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1170 85),(R u101 Z1987 101),Z3198⟩,⟨⟨Z504,(R Z4166 u60 60),Z504,Z504⟩,(R (R u91 Z1393 91) u123 123),(R u108 (R u100 Z2269 100) 108),Z3439⟩,⟨(R u15 Z780 15),Z1545,(R Z2430 u79 79),Z3746⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3955,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1039,(R u108 (R u100 Z1846 100) 108),(R u56 Z2865 56)⟩,⟨⟨Z378,Z4078,Z378,Z378⟩,Z1213,Z2064,(R Z3258 u123 123)⟩,⟨(R u91 Z546 91),Z1437,Z2340,Z3515⟩,⟨Z814,(R u91 Z1584 91),(R u121 (R u114 Z2516 114) 121),Z3817⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3998,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u21 Z1078 21),(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨(R u65 Z450 65),Z4115,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u121 (R u91 Z1274 91) 121),(R (R Z2143 u44 44) u58 58),(R Z3312 u120 120)⟩,⟨Z612,Z1501,Z2368,Z3614⟩,⟨(R u85 (R u65 Z875 65) 85),Z1635,Z2639,Z3874⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4021,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1128,(R u101 Z1936 101),(R u121 Z3137 121)⟩,⟨⟨Z477,Z4136,Z477,Z477⟩,(R Z1336 u122 122),(R Z2222 u123 123),Z3339⟩,⟨Z719,Z1524,Z2388,Z3666⟩,⟨Z930,(R u37 (R u1 Z1672 1) 37),(R u114 (R u100 Z2689 100) 114),Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3938,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1011 u28 28),(R Z1787 u36 36),(R u56 Z2811 56)⟩,⟨⟨Z287,Z4048,Z287,Z287⟩,Z1188,(R u101 Z1997 101),(R Z3206 u122 122)⟩,⟨Z508,(R u91 Z1424 91),(R u37 Z2281 37),Z3458⟩,⟨(R u15 Z784 15),Z1550,Z2437,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3981,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1057 21),(R u108 (R u100 Z1853 100) 108),(R u56 Z2875 56)⟩,⟨⟨Z402,Z4084,Z402,Z402⟩,Z1220,(R u57 Z2076 57),(R Z3263 u123 123)⟩,⟨(R Z560 u79 79),Z1446,Z2344,Z3524⟩,⟨Z820,(R u91 Z1597 91),(R (R u114 Z2589 114) u122 122),Z3828⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4005,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1082 21),Z1905,(R u121 Z2942 121)⟩,⟨⟨Z462,(R Z4121 u60 60),Z462,Z462⟩,Z1305,(R u108 Z2156 108),Z3317⟩,⟨Z650,Z1507,Z2373,Z3618⟩,⟨Z900,Z1644,(R Z2645 u123 123),Z3879⟩⟩,⟨⟨⟨Z175,Z4027,Z175,Z175⟩,(R u21 Z1132 21),(R u101 Z1941 101),(R u121 Z3150 121)⟩,⟨⟨Z486,Z4148,Z486,Z486⟩,(R Z1340 u122 122),(R u108 Z2255 108),Z3372⟩,⟨Z723,Z1530,(R u15 Z2392 15),Z3707⟩,⟨(R Z962 u27 27),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2719 21) 37),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3943,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1015 u28 28),(R u100 Z1798 100),(R u56 Z2815 56)⟩,⟨⟨(R Z298 u69 69),Z4068,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1193,Z2011,Z3211⟩,⟨(R u15 Z513 15),(R u91 Z1428 91),(R u101 Z2304 101),Z3491⟩,⟨Z789,Z1557,(R (R Z2458 u44 44) u64 64),Z3764⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3987,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1062 85),(R u108 (R u100 Z1862 100) 108),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4094,(R u1 Z417 1),(R u1 Z417 1)⟩,(R Z1231 u120 120),(R u121 Z2102 121),Z3296⟩,⟨Z576,(R u85 Z1475 85),Z2348,Z3564⟩,⟨Z830,Z1609,Z2594,Z3832⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4012 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1104 85),(R u37 Z1909 37),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,(R Z1313 u58 58),(R (R Z2191 u44 44) u59 59),Z3323⟩,⟨Z678,Z1514,Z2377,Z3635⟩,⟨Z921,Z1651,(R u114 Z2675 114),Z3883⟩⟩,⟨⟨⟨Z179,Z4032,Z179,Z179⟩,(R u21 Z1145 21),(R u37 Z1961 37),Z3178⟩,⟨⟨Z495,Z4153,Z495,Z495⟩,(R u91 Z1378 91),(R u108 Z2259 108),Z3399⟩,⟨(R u15 Z741 15),Z1537,(R u15 Z2400 15),Z3715⟩,⟨(R u91 Z970 91),(R (R Z1735 u36 36) u50 50),(R u101 (R u85 Z2745 85) 101),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3950,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1029,Z1808,(R Z2853 u120 120)⟩,⟨⟨Z336,Z4073,Z336,Z336⟩,Z1199,(R u100 Z2042 100),(R (R Z3236 u59 59) u64 64)⟩,⟨Z521,Z1432,Z2332,Z3509⟩,⟨Z794,(R u15 Z1569 15),(R u108 Z2462 108),Z3789⟩⟩,⟨⟨⟨Z88,Z3992,Z88,Z88⟩,(R u85 Z1069 85),(R u101 Z1889 101),(R u57 Z2924 57)⟩,⟨⟨(R u65 Z441 65),Z4100,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1256 u27 27),Z2117,Z3303⟩,⟨(R (R Z590 u28 28) u44 44),(R u85 Z1490 85),Z2361,Z3570⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1630 u64 64),(R Z2619 u59 59),Z3854⟩⟩,⟨⟨⟨Z149,Z4016,Z149,Z149⟩,(R u85 Z1108 85),(R u37 Z1913 37),(R u57 Z3112 57)⟩,⟨⟨Z473,Z4131,Z473,Z473⟩,Z1325,(R u108 Z2198 108),Z3331⟩,⟨Z691,Z1518,Z2383,Z3649⟩,⟨(R u114 Z925 114),Z1656,Z2682,Z3896⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4037,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1159 85),(R u37 Z1972 37),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z499,Z4159,Z499,Z499⟩,(R (R u91 Z1389 91) u123 123),(R u108 Z2265 108),Z3433⟩,⟨(R u15 Z748 15),Z1541,Z2414,Z3721⟩,⟨Z981,(R u114 (R u100 Z1754 100) 114),(R u56 Z2768 56),Z3927⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
