import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2711343 : Store4 := (node (node (node (node (node (lf 57349) (lf 3154436111) (lf 53331750363153) (lf 2039929)) (node (lf 7379382255801213173892) (lf 34088551858198) (lf 123709622509781) (lf 3293463)) (node (lf 47832446984199) (lf 12953575601) (lf 53332690051153) (lf 3162479)) (node (lf 55528894341157) (lf 468418346611146760) (lf 132507057823917) (lf 116561118134336))) (node (node (lf 11074084997) (lf 62126769446959) (lf 1728595) (lf 2089087)) (node (lf 7674638256168252850312) (lf 16845873339) (lf 136903761928345) (lf 3244331)) (node (lf 18143619751945) (lf 11953940561512800755716) (lf 59930162520101) (lf 125353990062096)) (node (lf 56628540203047) (lf 14631420108) (lf 132507192058031) (lf 117661971955796))) (node (node (lf 11208302727) (lf 16174686353) (lf 50583239802900) (lf 2089201)) (node (lf 29138736029715) (lf 106115557138605) (lf 53332555817045) (lf 3342661)) (node (lf 12483518610) (lf 56630151028807) (lf 57731273252903) (lf 1474612)) (node (lf 11812520100) (lf 1695823) (lf 16175194289) (lf 126459138850916))) (node (node (lf 9740205143287027277828) (lf 1482805) (lf 52232641372183) (lf 3252619)) (node (lf 117108257235091) (lf 106115691405495) (lf 69825498701915) (lf 3277139)) (node (lf 6509830169) (lf 127007083520135) (lf 66527500755045) (lf 123157382692916)) (node (lf 4094009381) (lf 13893165199) (lf 2056403) (lf 4094009381)))) (node (node (node (lf 1204357) (lf 4058562945784431820814) (lf 101553901283135817486237712) (lf 8523833403)) (node (lf 96216999387271) (lf 1107989974220161190) (lf 123709622509769) (lf 3195173)) (node (lf 100615582834835) (lf 12953559201) (lf 53332622934048) (lf 3309935)) (node (lf 12148121765) (lf 7969930299079227113608) (lf 1957999) (lf 126456722931776))) (node (node (lf 11074183301) (lf 62126769446929) (lf 6107619411) (lf 69826438225983)) (node (lf 3422740499) (lf 9224227824150620029082) (lf 9150593986187843141784) (lf 3178801)) (node (lf 17593863929864) (lf 125908377215173) (lf 486445941139456068) (lf 98966247473176)) (node (lf 1324114368627269638) (lf 7315529805) (lf 1144046262788341966) (lf 131955623329876))) (node (node (lf 11208417415) (lf 3959857203) (lf 121510599237781) (lf 2040049)) (node (lf 46732801122323) (lf 864795044787683500) (lf 6510321749) (lf 3293511)) (node (lf 4093911061) (lf 56629748359175) (lf 495453140528414758) (lf 1736788)) (node (lf 11812503688) (lf 6375989319) (lf 1007715) (lf 131956831289446))) (node (node (lf 10268778631) (lf 32988906012692) (lf 51682885550102) (lf 3326211)) (node (lf 117110136316053) (lf 140200551833775) (lf 69825364451415) (lf 3342685)) (node (lf 35736342700049) (lf 127008023044231) (lf 66527500755017) (lf 139650057355316)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 1728691) (lf 11879686309)))) (node (node (node (lf 1409359877) (lf 12819226791) (lf 114912858284177) (lf 17114816731)) (node (lf 26939175837705) (lf 9076653868811560468630) (lf 119311441666201) (lf 3162407)) (node (lf 118209782161559) (lf 55530505183301) (lf 15101272225) (lf 3219847)) (node (lf 15369412773) (lf 972891882211803272) (lf 69826572574799) (lf 116561655005256))) (node (node (lf 1543577607) (lf 11879702673) (lf 14430150867) (lf 69826371108926)) (node (lf 10403094675) (lf 4094124085) (lf 6376087635) (lf 3309875)) (node (lf 119307817394313) (lf 117111747289221) (lf 486445941139210276) (lf 116558433779736)) (node (lf 12282290311) (lf 7315628109) (lf 62129856716849) (lf 125358687682646))) (node (node (lf 1122313) (lf 11289668611578937106450) (lf 990910679573217428) (lf 1974465)) (node (lf 29138736029701) (lf 35738356211759) (lf 123709890978005) (lf 3244363)) (node (lf 4093812749) (lf 12027664488512367419398) (lf 131407143297191) (lf 1884262)) (node (lf 1433773) (lf 7449731087) (lf 811059) (lf 1433773))) (node (node (lf 9731907717) (lf 103366241173652) (lf 119311441649815) (lf 3293449)) (node (lf 954862087049461892) (lf 35738356260913) (lf 12913288357382577635406) (lf 3318163)) (node (lf 106113677861009) (lf 57729259987013) (lf 66528037642313) (lf 117659958689846)) (node (lf 11611185293) (lf 62128917192783) (lf 16712130775) (lf 11611185293)))) (node (node (node (lf 4630683653) (lf 16040583343) (lf 132506252353737) (lf 1941725)) (node (lf 6493974569610265067656) (lf 8254906427) (lf 136903762026697) (lf 3309863)) (node (lf 963853893275631750) (lf 55531042086981) (lf 194620404039779) (lf 105562780467216)) (node (lf 125906229436549) (lf 181425459019852) (lf 69826438094895) (lf 126457259802696))) (node (node (lf 4764917767) (lf 11879686289) (lf 14430134419) (lf 140204578824383)) (node (lf 12013756563) (lf 4094074925) (lf 14967070931) (lf 3350935)) (node (lf 972861642219094152) (lf 1026932878649892996) (lf 125909249589412) (lf 126454038577176)) (node (lf 127005338427527) (lf 14027432077) (lf 508967238281003056) (lf 125359358771296))) (node (node (lf 40133852209157) (lf 12550856883) (lf 1761367) (lf 3162371)) (node (lf 5704425477) (lf 69823216672815) (lf 14832804045) (lf 3178833)) (node (lf 414364152811913228) (lf 127007486189767) (lf 1108012517094375590) (lf 100067638165556)) (node (lf 1417261) (lf 16040730831) (lf 2023651) (lf 1417261))) (node (node (lf 10268844169) (lf 1499191) (lf 9076798002144061571222) (lf 3293455)) (node (lf 30238247673863) (lf 292768064666468384) (lf 140202699612375) (lf 3342691)) (node (lf 123156108083344) (lf 57729259970569) (lf 62129722466349) (lf 131953610063926)) (node (lf 3288719399) (lf 62127843418185) (lf 17114783927) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468967) (lf 62127843385361) (lf 16712122584)) (node (lf 9887797121270329483268) (lf 30239925518358) (lf 119311441764553) (lf 3326231)) (node (lf 10256632912558071889926) (lf 12953575585) (lf 53332690051105) (lf 3211631)) (node (lf 55528894275589) (lf 110514274869385) (lf 15906676941) (lf 117660629778496))) (node (node (lf 13221568645) (lf 62125695688721) (lf 5839167571) (lf 69827243663455)) (node (lf 7674638256168252833928) (lf 12819325083) (lf 9150593986187843240136) (lf 3260715)) (node (lf 17593863946260) (lf 11953940565911115702276) (lf 55531981545509) (lf 131951059927056)) (node (lf 56628540137479) (lf 1679437) (lf 140203773452495) (lf 123159530176596))) (node (node (lf 13355786375) (lf 8855301943827497320592) (lf 46734747664404) (lf 2089185)) (node (lf 46730922074131) (lf 12953559221) (lf 6510321755) (lf 3162439)) (node (lf 14631002258) (lf 43435608825863) (lf 56631493189671) (lf 1490998)) (node (lf 96768164659336) (lf 5436465223) (lf 16175177905) (lf 131956697071716))) (node (node (lf 84122371432583) (lf 33538661834789) (lf 51682885648454) (lf 3260675)) (node (lf 117110136283283) (lf 106115691372719) (lf 53332690001999) (lf 3293523)) (node (lf 4362346513) (lf 127008023109831) (lf 57731273498697) (lf 125356405981236)) (node (lf 3020201997) (lf 16040845519) (lf 2056371) (lf 3020201997)))) (node (node (node (lf 1204359) (lf 11879702695) (lf 101553901350691461298487312) (lf 2089211)) (node (lf 113809185431687) (lf 1107989974220161174) (lf 136904298930391) (lf 3227941)) (node (lf 118207768879251) (lf 869299194305052832) (lf 53332622835744) (lf 3342703)) (node (lf 11611185285) (lf 936859236700815496) (lf 69826572574823) (lf 131954281152576))) (node (node (lf 13221666949) (lf 11215908654132681342992) (lf 5839151123) (lf 69827176546398)) (node (lf 5570224147) (lf 1548349) (lf 6376104027) (lf 3211569)) (node (lf 88520954929301) (lf 117111478853765) (lf 486445941139456036) (lf 100065759117336)) (node (lf 12282355879) (lf 6241755205) (lf 1144046262788341934) (lf 136353669906516))) (node (node (lf 13355901063) (lf 3557187603) (lf 119311307415701) (lf 2040033)) (node (lf 1677893637) (lf 1564735) (lf 6510321741) (lf 3342663)) (node (lf 6241394709) (lf 56630687948871) (lf 468430992672604198) (lf 1753174)) (node (lf 385069) (lf 7449731143) (lf 1007699) (lf 136354877866086))) (node (node (lf 110511187370119) (lf 29140413874196) (lf 119311441748167) (lf 3350935)) (node (lf 117110136283269) (lf 1144019871287689390) (lf 69825364418639) (lf 3211615)) (node (lf 53328528744465) (lf 963883583378350214) (lf 66528037642341) (lf 105565330604086)) (node (lf 12685025453) (lf 1712209) (lf 1126035161941164210) (lf 12685025453)))) (node (node (node (lf 2483101701) (lf 11745419407) (lf 123709085556937) (lf 16846119099)) (node (lf 44531361882121) (lf 4228358203) (lf 136903762043033) (lf 3211559)) (node (lf 118209782145171) (lf 42336097181701) (lf 8302034753247350751392) (lf 83572547584016)) (node (lf 15369281669) (lf 647245) (lf 69826572574767) (lf 117661166649416))) (node (node (lf 2617319431) (lf 16174686383) (lf 14698586323) (lf 17114718431)) (node (lf 12013707411) (lf 35738221977645) (lf 8255168603) (lf 3211583)) (node (lf 720660063086346376) (lf 125907840311429) (lf 130307497435301) (lf 117657945423896)) (node (lf 15503646887) (lf 3984911095072614285324) (lf 62129722499121) (lf 126458199326806))) (node (node (lf 13745036271623) (lf 12282405043) (lf 972894631594852500) (lf 1843393)) (node (lf 46730922074117) (lf 69823350956087) (lf 14832853205) (lf 3260747)) (node (lf 6241624085) (lf 12027736546106405347334) (lf 1108016365720846534) (lf 1966192)) (node (lf 1532077) (lf 4058707078566841466894) (lf 679987) (lf 1532077))) (node (node (lf 10268778629) (lf 99517749035156) (lf 135804653068439) (lf 3326217)) (node (lf 1237015) (lf 35738356260897) (lf 123710025195735) (lf 3342687)) (node (lf 123705863905425) (lf 40136939708425) (lf 1941613) (lf 123157516910646)) (node (lf 15906218149) (lf 53331750412305) (lf 16712130743) (lf 15906218149)))) (node (node (node (lf 4630814725) (lf 8781505959783715618958) (lf 123709085524113) (lf 1941693)) (node (lf 7674566190327676371080) (lf 4501284810151336230938) (lf 119311307448473) (lf 3326247)) (node (lf 963870385950048390) (lf 46734412128261) (lf 15504023779) (lf 109960827043856)) (node (lf 1026919682631049348) (lf 1695949) (lf 13503521126143398363182) (lf 131954818023496))) (node (node (lf 4765048839) (lf 16174686381) (lf 1744981) (lf 140203773386943)) (node (lf 7748434236364146507923) (lf 106115557187765) (lf 16846151899) (lf 3178821)) (node (lf 972865490711134344) (lf 1026937276964839556) (lf 129757741613220) (lf 131951596797976)) (node (lf 127005875298439) (lf 14832738501) (lf 508967238012370992) (lf 126458870415456))) (node (node (lf 40133852274697) (lf 12282388627) (lf 52232641470535) (lf 3187075)) (node (lf 5704687637) (lf 11732417495893935570990) (lf 1008927827197329612) (lf 3211601)) (node (lf 1318945) (lf 113812943986823) (lf 1108016365720617126) (lf 105565196386356)) (node (lf 3288703013) (lf 14027448463) (lf 2023635) (lf 3288703013))) (node (node (lf 110511187435657) (lf 30239992635415) (lf 9076770979996205891734) (lf 3211543)) (node (lf 47830433718279) (lf 35738289045536) (lf 140202699579599) (lf 3178861)) (node (lf 123158188531864) (lf 468418346611163204) (lf 1639370194458083372) (lf 136351656640566)) (node (lf 4228259887) (lf 62128917192781) (lf 16577781975) (lf 4228259887))))) (node (node (node (node (lf 141838207991812) (lf 4228243471) (lf 62128917192721) (lf 2056315)) (node (lf 112161729912964) (lf 34088551759894) (lf 136903762043093) (lf 3277083)) (node (lf 10256777027746147745798) (lf 106115557105825) (lf 53332689952801) (lf 3244399)) (node (lf 1315079681447600132) (lf 119310502125705) (lf 15906676909) (lf 123158187999296))) (node (node (lf 10000375941) (lf 35737416605713) (lf 6107603027) (lf 69827243663423)) (node (lf 1543675923) (lf 16845889723) (lf 8265118743802991411352) (lf 3309867)) (node (lf 13745371906056) (lf 117111747322053) (lf 57731139018789) (lf 139647641436176)) (node (lf 1324087980348203014) (lf 5436448837) (lf 140203773452463) (lf 125358553464916))) (node (node (lf 10134610055) (lf 1466419) (lf 50583239688212) (lf 2089153)) (node (lf 3556941843) (lf 12953559213) (lf 6241869909) (lf 3211591)) (node (lf 2214813717) (lf 56630687899719) (lf 61029808136231) (lf 1572928)) (node (lf 11141415048) (lf 6376005711) (lf 16174948529) (lf 136354743648356))) (node (node (lf 9731907719) (lf 33538661720085) (lf 51682885648406) (lf 3293443)) (node (lf 99516071190661) (lf 140200686117047) (lf 69825498701911) (lf 3342675)) (node (lf 6509830161) (lf 118211393151111) (lf 66528037642343) (lf 126455917625396)) (node (lf 7315234853) (lf 14966972559) (lf 1859795) (lf 7315234853)))) (node (node (node (lf 9798992004) (lf 12819243183) (lf 123709085573321) (lf 2056411)) (node (lf 113261375783055) (lf 1107986125593821334) (lf 123709622509721) (lf 3309861)) (node (lf 100615582834823) (lf 1613893) (lf 53332488618016) (lf 3252619)) (node (lf 15369347237) (lf 972888033719779464) (lf 62129856897103) (lf 136352327729216))) (node (node (lf 13221798021) (lf 11216124826914795126800) (lf 6107586579) (lf 69827176546366)) (node (lf 3025491222364862709779) (lf 35738222026805) (lf 6241869907) (lf 3244337)) (node (lf 119307817394327) (lf 125907571875973) (lf 468429893160960036) (lf 105563317338136)) (node (lf 11745419399) (lf 7315497029) (lf 1144046262788145326) (lf 139652204838996))) (node (node (lf 13356032135) (lf 3959873587) (lf 121510330671253) (lf 2040001)) (node (lf 3556974613) (lf 35738356244535) (lf 6241820749) (lf 3162443)) (node (lf 4093911053) (lf 56630687883271) (lf 495453140528185382) (lf 1835104)) (node (lf 483373) (lf 5302181903) (lf 1007667) (lf 139653412798566))) (node (node (lf 13490004103) (lf 32988905898004) (lf 122610110881991) (lf 3178761)) (node (lf 810731505810817156) (lf 1144019321196298414) (lf 12913153249393756520526) (lf 3277151)) (node (lf 53330676293657) (lf 1035941177416278150) (lf 62129454227529) (lf 109963377180726)) (node (lf 15906250925) (lf 53331750412361) (lf 17114800375) (lf 15906250925)))) (node (node (node (lf 4630585349) (lf 16040452263) (lf 132505178579145) (lf 2056429)) (node (lf 26940249612297) (lf 4094124083) (lf 123709622493385) (lf 3227943)) (node (lf 118209782145159) (lf 55531042054213) (lf 1859683) (lf 1179664)) (node (lf 125906229502117) (lf 745549) (lf 69826438291535) (lf 123158724870216))) (node (node (lf 4764803079) (lf 106114751783057) (lf 14295916691) (lf 17114718399)) (node (lf 14161191059) (lf 4362575925) (lf 6376087579) (lf 3277119)) (node (lf 7969714099905612644488) (lf 125908377182341) (lf 129757741859012) (lf 123155503644696)) (node (lf 15503515783) (lf 14027432133) (lf 62129454063665) (lf 131955757547606))) (node (node (lf 40133852209159) (lf 12550840499) (lf 990909030104334484) (lf 16175079617)) (node (lf 46732801155093) (lf 69823350956079) (lf 123709890928845) (lf 3293515)) (node (lf 270233571573268492) (lf 12027736550504854511622) (lf 1108016365720846502) (lf 2031736)) (node (lf 1532079) (lf 14027448519) (lf 67076786634802) (lf 1532079))) (node (node (lf 110511187370117) (lf 846776247694688404) (lf 9076798002144061571270) (lf 3293453)) (node (lf 30238247673875) (lf 35738289143856) (lf 123710025162959) (lf 3162467)) (node (lf 123708011454617) (lf 57729796874311) (lf 62129722662989) (lf 125356540198966)) (node (lf 15906349229) (lf 62127843434513) (lf 17114783975) (lf 15906349229)))) (node (node (node (lf 9463472261) (lf 1450033) (lf 132505178546321) (lf 1810621)) (node (lf 7674638247921714299016) (lf 12819341499) (lf 136903762026649) (lf 3162411)) (node (lf 1253401) (lf 55531042021381) (lf 15436906723) (lf 117657408552976)) (node (lf 1368103) (lf 1794253) (lf 13503584176538181550126) (lf 136352864600136))) (node (node (lf 2582715319200744800263) (lf 12953460881) (lf 51132995510293) (lf 9408965512754617893054)) (node (lf 1220629) (lf 12953559227) (lf 9224371956933029675162) (lf 3227973)) (node (lf 972865490711117960) (lf 1630279) (lf 1892455) (lf 136349643374616)) (node (lf 1035927981531652230) (lf 15906480325) (lf 508966138500743216) (lf 131956428636256))) (node (node (lf 9739988966106397196292) (lf 12550824083) (lf 52232641470487) (lf 3195139)) (node (lf 46732801122309) (lf 11732696719620923932718) (lf 1826911) (lf 3342673)) (node (lf 2214797329) (lf 127008023060679) (lf 9076870067985174806694) (lf 109963242962996)) (node (lf 4094042157) (lf 14966972615) (lf 2023603) (lf 4094042157))) (node (node (lf 13490069641) (lf 34638307581975) (lf 9076798002144061472918) (lf 3227927)) (node (lf 47832447000599) (lf 35738154827808) (lf 1144037465621479630) (lf 3309933)) (node (lf 123158188531856) (lf 468414498119122952) (lf 16175177957) (lf 139650191573046)) (node (lf 7449485359) (lf 53331750395921) (lf 16577781943) (lf 7449485359))))) (node (node (node (node (lf 1106053) (lf 7449600047) (lf 101553310987325458780586000) (lf 8523833435)) (node (lf 1216014783430656015) (lf 855784546461073558) (lf 119311441764505) (lf 3178789)) (node (lf 10256777044238822162438) (lf 12953559217) (lf 53332622934096) (lf 3285391)) (node (lf 1315106069726666756) (lf 972891882211819716) (lf 1080994217999302828) (lf 125357211287616))) (node (node (lf 11074117765) (lf 62126769446957) (lf 5704933395) (lf 69827243532351)) (node (lf 1812127763) (lf 12550824091) (lf 9150593986187843240088) (lf 3326251)) (node (lf 17593863946248) (lf 125907840344261) (lf 59930162274341) (lf 1245208)) (node (lf 1324114369164197927) (lf 6241787981) (lf 131407143362735) (lf 126458065109076))) (node (node (lf 11208351879) (lf 3691421747) (lf 117112149942421) (lf 17114800353)) (node (lf 5704425491) (lf 12685058221) (lf 53332555767885) (lf 3227975)) (node (lf 6241624091) (lf 47833655336967) (lf 495453140528414790) (lf 1638472)) (node (lf 11812520072) (lf 7449747535) (lf 1085498367919390896) (lf 139653278580836))) (node (node (lf 110510650499207) (lf 32988906012708) (lf 47834259308566) (lf 3318163)) (node (lf 117108257235077) (lf 140200551866551) (lf 69825498701903) (lf 3277149)) (node (lf 6510092321) (lf 127007486173319) (lf 62129454243913) (lf 131953475846196)) (node (lf 7315365933) (lf 16040714383) (lf 1859763) (lf 7315365933)))) (node (node (node (lf 1089541) (lf 16040468655) (lf 132505178595529) (lf 2056379)) (node (lf 113261375774854) (lf 1107989974220062870) (lf 136903762043081) (lf 3326245)) (node (lf 118207768879239) (lf 46734412161093) (lf 15101321377) (lf 3187075)) (node (lf 12148056197) (lf 972891882211819656) (lf 62129856897071) (lf 139650862661696))) (node (node (lf 1105927) (lf 12953460911) (lf 12470404365078758055954) (lf 69827176415294)) (node (lf 10134659219) (lf 4362575931) (lf 8255152219) (lf 3326257)) (node (lf 119307280507017) (lf 125908377247941) (lf 486444291670442020) (lf 109961363914776)) (node (lf 15503581351) (lf 5167947789) (lf 1974385) (lf 123159664394326))) (node (node (lf 7305658333200028598407) (lf 3691405331) (lf 990910679573217476) (lf 1974497)) (node (lf 5704458261) (lf 69823350956091) (lf 12839366271999406669900) (lf 3195211)) (node (lf 6241624097) (lf 12027736550504854519879) (lf 127008828350631) (lf 1867876)) (node (lf 163831125229612) (lf 7449862223) (lf 811091) (lf 139654083887216))) (node (node (lf 84122371432581) (lf 103366241173668) (lf 122610110881943) (lf 3211529)) (node (lf 954846693886673028) (lf 1581121) (lf 12913288357932669026382) (lf 3293535)) (node (lf 53330676293649) (lf 1646665) (lf 66527500738633) (lf 116560447045686)) (node (lf 12684992677) (lf 62127843434569) (lf 16712130791) (lf 12684992677)))) (node (node (node (lf 2483200005) (lf 12819226767) (lf 114912724066449) (lf 16846266557)) (node (lf 44533509398537) (lf 8254890043) (lf 123709622493337) (lf 3260711)) (node (lf 819738705199775878) (lf 46734143692805) (lf 6913040483) (lf 100065222246416)) (node (lf 125905692565637) (lf 745551) (lf 69826438291503) (lf 125357748158536))) (node (node (lf 2617434119) (lf 12953460909) (lf 14698602707) (lf 17114587327)) (node (lf 14161207443) (lf 4362575917) (lf 4501428942933745877018) (lf 3326271)) (node (lf 972865490711134356) (lf 954875284611965060) (lf 129757741858980) (lf 125354526933016)) (node (lf 127005875364007) (lf 15906513101) (lf 508967238281003088) (lf 139652339056726))) (node (node (lf 13745036271621) (lf 12148170899) (lf 990910679573102740) (lf 1144050660901912768)) (node (lf 3556941829) (lf 69823216705591) (lf 15101305045) (lf 3342667)) (node (lf 414348759649124364) (lf 118211393167559) (lf 1071983720075411622) (lf 2080894)) (node (lf 12483674284) (lf 14966989007) (lf 2056439) (lf 12483674284))) (node (node (lf 13490004101) (lf 103366241058964) (lf 8191327264458147414166) (lf 3162383)) (node (lf 47830433718291) (lf 35738289143840) (lf 140202833862871) (lf 3195235)) (node (lf 105563922038928) (lf 44535120453641) (lf 62129722662957) (lf 126456051843126)) (node (lf 1433647) (lf 53331750395977) (lf 17114783959) (lf 1433647)))) (node (node (node (lf 10000343173) (lf 35737416622097) (lf 8855446076609906966672) (lf 137454792966332)) (node (lf 7674638256168252850316) (lf 12685107355) (lf 123709622395033) (lf 3195179)) (node (lf 18143619768341) (lf 11953868503918762827780) (lf 1876069) (lf 123154966773776)) (node (lf 30239724199943) (lf 1794255) (lf 132507192058063) (lf 139651399532616))) (node (node (lf 10134560903) (lf 16174817457) (lf 50583239802948) (lf 2089209)) (node (lf 1677893651) (lf 12685107381) (lf 1810525) (lf 3293509)) (node (lf 1270064576834265106) (lf 47834058006599) (lf 61029942616135) (lf 139648178307096)) (node (lf 96768164659336) (lf 13758931085) (lf 16175194349) (lf 139653010145376))) (node (node (lf 9740205138888510980100) (lf 837769598330101906) (lf 47834326425623) (lf 3227907)) (node (lf 99516071190675) (lf 11732696719070832541742) (lf 53332690034775) (lf 3162451)) (node (lf 4362346521) (lf 118210990497927) (lf 62129454243941) (lf 116560312827956)) (node (lf 7315267629) (lf 16040714439) (lf 2056419) (lf 7315267629))) (node (node (lf 13490135177) (lf 34088551858214) (lf 9076798001593970114710) (lf 3277079)) (node (lf 47832446984211) (lf 106115691323553) (lf 1843297) (lf 3342701)) (node (lf 1351717) (lf 468418346611163144) (lf 132507057823949) (lf 109964048269376)) (node (lf 4228243495) (lf 62128917192777) (lf 16577650871) (lf 4228243495))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1de23e8c34508c5 0xa3a3e9c7770aca 0xa2a143c2870bba 0x108c232428f84a6) (w 0x1f5e2e5862e8fab 0x91c3ecc0d504d1 0x17dc27d84748fb7 0x1f7e06a81228fbb)) (q (w 0x196432d8687030d 0x179c2aa47e1800a 0x3f409147e38bba 0x1f9e2c5862c8fcb) (w 0x9d40c881890b0d 0x1fa62f48447077a 0xe84042808b0139 0x1fae2e682808117))) (q (q (w 0xa023f6c5d308c9 0x108c22047ef848e 0x37c072800c8fe3 0x11dc2ed847c8fe7) (w 0x11f627a835708ef 0x1fd6075832b08a5 0xad43fbc0cd04d1 0x1c1c34b47f98ba6)) (q (w 0x1fee28b85468d2f 0x1e343bf84990f01 0x127425087908ffb 0x1e7424d87aa8fff) (w 0x1264398479d8ffe 0x1e763ce873d0e5e 0x1d7e3ae849b0ebd 0x1e3a3ffc0e908a1)))) (q (q (q (w 0x1b3a400c63f0c9a 0x5d43a648038e22 0x12443d748058276 0x127c3c948078f2a) (w 0x1e12403c807091a 0x5d43a24809900a 0x202609d88091017 0x14b2406c35f009d)) (q (w 0x126c3c0480f8b9e 0x6cc2ac48118efe 0x1dac409c35d0bf6 0x20563c1877f0f12) (w 0x11ea40bc35d0ab1 0x172c315481986ba 0x113a40ec4631037 0x108c221481f864a))) (q (q (w 0x1e7c24f87be9043 0x1d1c24f874c9047 0x209e169862e904b 0x75a414c5610f71) (w 0x8dc0eb482b8312 0x20be123826a905b 0x806102820104fd 0x81625f85730c3d)) (q (w 0x1734124862b05bd 0x1e44074875c85bf 0x20ce2f986029063 0x1eb2333c6670d01) (w 0x1ea2340c76901d2 0x1b5241ac76701d2 0x73c1cc86a50de2 0x20e60d8828c906f))))) (q (q (q (q (w 0x20ee071825704e1 0x207241ec0e30019 0x321e6c3cd07a2 0x19ac35343d186be) (w 0x10c422846a7839e 0x21062fc828a907f 0xa1a421c7d708c5 0x96c14548458362)) (q (w 0x19f6386867c908f 0x9c2424c58b0c61 0xed41c7484b84a6 0x19ac341484d871a) (w 0x213e0f481d68d07 0x214639d856b0e6d 0x156a429c25b0019 0xa1a42ac1b30bfa))) (q (q (w 0xb9c0eb48578356 0x2166303862e85cf 0x216e2ed85e90519 0xa3242ec60d0979) (w 0x174c221485f8bf2 0x1a9635281ce90c3 0xa32431c1b5038d 0x6cc2fe836110a6)) (q (w 0x21962c4863090a7 0x219e11b81890391 0x32434c7d708c9 0x17fc146486b8216) (w 0x21be084800c90db 0x13942854871821a 0x21d611f81c690e7 0x20f243bc8710ef9)))) (q (q (q (w 0x6cc3b8483d81d6 0x21ee028839090f3 0x9fa03dc07b0275 0xca429c487d85a6) (w 0x184e30985ea90ff 0x9a2440c4990c05 0x173441348838ba6 0x221e272887d110b)) (q (w 0x197a444c5ef0c05 0x7cc0e4488b8e1a 0x112c13b488d83da 0x64429b85390c36) (w 0xafc16381d68897 0x1444586d0911f 0x91c133488b8732 0x224e38686d09123))) (q (q (w 0x118a44ac25304e5 0x160c29a489789ca 0x226e16982fa9133 0x17aa44ec5830a6d) (w 0x97612e889f8c1e 0x63400688a183ae 0x160c29a85370666 0x22962e8827e9147)) (q (w 0x23a453c24704fd 0x19ac334408f8426 0x19a605e84448427 0x19ae21f85cf0a51) (w 0x118a454c25903ad 0xb4c45348ab8846 0x22be06d8440915b 0xc543bf48b18992)))))) (q (q (q (q (q (w 0x5b428448b38f0e 0x22de1ff850c916b 0x139445cc0fd08d1 0x22e645c876a9177) (w 0x10fa45ec4050a15 0x1a840e748bf862a 0x1432f86610d43 0x198432f80049183)) (q (w 0x1986202850c8cbf 0x230e13585d30881 0x184a462c4e50e95 0x1a9c3854613886e) (w 0x23260798122918f 0x232e3ba83150ed9 0x23360db88a90515 0x75a467c25304dd))) (q (q (w 0x35441748d1835e 0x235611e830a91a7 0x14e246bc3bd066d 0x9a246cc17f061a) (w 0x91c13448db8b9a 0x237e18a844491bb 0x14a2470c1b30ef9 0x1b441cc48e38b92)) (q (w 0x239615d81d68da3 0x15b41ff831506f5 0x23a60b6874491cf 0xdea475c16d116d) (w 0x1d5a476c3150ada 0x10e412e48ef8c7e 0x64c0c6800d03ae 0x23c6264844484bb)))) (q (q (q (w 0x75a0f7c1ef04e1 0x227e0c48257113e 0xb4c44f88a70ecd 0x6cc0ce878b0ef2) (w 0x22b43b148f3835e 0x23d60ce88ed0eea 0xffc47a88ed0f0d 0x1db4469875c91eb)) (q (w 0x97444f88f591ea 0x17bc19e800d11e6 0x5fc1ae854f009a 0x1d9a12ec1af0366) (w 0x64c47a877911a6 0x11ac0d9825d031e 0x5fc32686490c06 0x23bc1ae85ef067a))) (q (q (w 0x354135425d8e4e 0x22b43248778913f 0x23bc0d9819d0e8a 0x23cc324876691e7) (w 0x183c12a85ea91e7 0x724391823903ae 0x33c094805100b6 0x1e6c3c5846b02da)) (q (w 0x153c47986490c06 0x6bc12e872706ba 0x22da479c5ef0c9a 0x21f43b688f58992) (w 0x23e6067812891ef 0x1c8205cc0b904bd 0x23e212fc71b11ce 0x1c8611c81c900a2))))) (q (q (q (q (w 0x183c2f5824511ed 0x153c0ce872103ae 0x75a390c1af0366 0x161425e85eb054e) (w 0x14dc1d086190c2a 0x1c8412f46159146 0x13447487450c2a 0x97e19e854f035e)) (q (w 0x226c3b688ed0ee9 0x97c11484050c2a 0x11b423588e90e8a 0x153c026833d0c06) (w 0x6bc0d9836306ba 0x142a12fc5ef0c9a 0x101438d454f82da 0x97412f461587fe))) (q (q (w 0x97639388ef11e6 0x110a12fc5850a6d 0x17343174619861a 0x196c32c80048e43) (w 0x196e26484408cb3 0x1422451c0fd08cd 0x58428448e78992 0x23ce27288aa91d3)) (q (w 0x110247bc0f308d1 0x22e439348f9819e 0x9743c1880109ca 0x22e60d9833d0c9a) (w 0x33c3f2889711c1 0x22e40b6833d0846 0x196a470c7270c7e 0x21e247dc727019e)))) (q (q (q (w 0x67447d85d310fa 0x238431f87b71172 0x164094425d84ba 0x22e6123828290f3) (w 0xe8212ec25d0e91 0x11441dd88e189a6 0x136447048fb88a6 0x34015844f11c3)) (q (w 0x10c423c88fb015e 0x1342f78363090a 0x1ed2462c4dd118a 0x221c2a7879307fe) (w 0x22ec3c1454f8e86 0x121424c854f0ed6 0xcf446281b31112 0x19243268727033a))) (q (q (w 0xa0a12ec8ef04ba 0x14e22a7c4670ba6 0x3f42a748c5866a 0x23ee06881288a9f) (w 0xa2a47ec4850c05 0x6cc3b548ff848a 0x240e0b388f49203 0x241606d84c90fe1)) (q (w 0x180a483c06f0135 0x124c3014909893a 0x974485c5ef0927 0x6744438742921b) (w 0x221e48681b30e96 0x19343c188f30f01 0xcf42f788871212 0x976477890d04ba))))))) (q (q (q (q (q (q (w 0x9a2250c4a10c05 0x24243a4488781b6 0x2436218847891e7 0x200e1cc88030dd5) (w 0x1cc00644f189e2 0x244603f813c921f 0x1d1c489c3ff0ea5 0x245e1ff8506922b)) (q (w 0x239248cc4e50ead 0x15cc2dc42c18582 0x246e218845291cb 0x9743ab86470e99) (w 0xd8c1ac84a4923b 0x24862e78546923f 0x2bc077492388ce 0x249e2c5862a924b))) (q (q (w 0x24a60e881d305d5 0x24ae2f7851b0ab1 0x24b600480070231 0x11d2497c5a503ad) (w 0x13cc23a493189ea 0x10e423d4933886e 0x110a49ac5ff0226 0x3249bc315101e)) (q (w 0x22cc22149398226 0x24f628b85489277 0x24fe025804d0519 0x20da4a0c3df0b59) (w 0x152a4a1c5950b2e 0x146c2aa49458b9e 0x2526020813a928f 0x39409e802104e5)))) (q (q (q (w 0x25362e485469297 0xa324a7c33d0ab9 0x7c09b495181e6 0x251423349538276) (w 0x255e1a2846892ab 0xa224acc33d0a95 0x119a4adc5f905ca 0x834427495d868a)) (q (w 0x257e0218558909f 0x9ba4b0c0e908a5 0x179c13949638bce 0x2586218896092cb) (w 0x11da109c2130009 0x13dc23b496789e6 0xbae14e82ea92d3 0x9ca173c2e905cd))) (q (q (w 0x85414442e98332 0xa3c108828c92d7 0x183c0eb896d84a6 0x17f4147496f8bae) (w 0xa3c4b682ea92e3 0x25ce1b0838e85d7 0xa1a0f7c1ef04e5 0x16e24bac19d0596)) (q (w 0xb9c14749778b16 0xd1428b854a92f3 0x94c175827092f7 0x25e62fc897885d7) (w 0x11424bec0490511 0xaf40eb497f89ae 0x146c2a94981858a 0xe6444986bc9307))))) (q (q (q (q (w 0x11c04748938642 0x23e244847c808f 0x2e223ec5f3051d 0x17c447e40b9854e) (w 0x23f62438960854f 0x218a4b0c5dd04e1 0x158c4bd486380da 0x23362fe88cc92f7)) (q (w 0xb7a1e6c4eb0799 0x199400242df848e 0x197632e80048ccb 0x73a002c6630009) (w 0x1a7c0e746638d3a 0x73e35181ce8d3b 0xe62128c6b104a1 0x1b3c1cc469f8d9a))) (q (q (w 0x1ac636983988d47 0xe62366c6d50731 0x1b8c21743998dae 0x1b4e370842e8d9f) (w 0x10ba36ac6e5085d 0x1be428c442f8dbe 0x1b7e37b85188daf 0x19da28cc6f50a31)) (q (w 0x1c3c34846778e1e 0x1b0e38786c28d23 0x198a370c70f0e01 0x1c3c34f46638e1e) (w 0x10be387842e8d3f 0x1a2228cc70f0a31 0x1c4432e46898e22 0x1a76388869c8cbb)))) (q (q (q (w 0x1b7a351c7110d45 0x1c3434546df8e22 0x1a5638686948d17 0x1b1a35ec70d0d79) (w 0x1c1c00246c78e1a 0x73e38381ce800b 0x19c2358c7070d61 0x1bc433a46718de2)) (q (w 0x19e637886788ceb 0x1b2235fc6f10d7d 0x1bc437746c98de2 0x199637886648dc7) (w 0x1b3a366c6f10d99 0x1ae435b46cf8de2 0x1a3e35c868e8d6f 0x19ca34dc6b90d35))) (q (q (w 0x1ae435746738d72 0x1ae646682868d5f 0x9aa045c0070115 0xcac00646e58ba2) (w 0x135c2288457086a 0x92c12488c08ddf 0x106419683908de3 0x1bde2fe85588deb)) (q (w 0x83412146f98366 0x7140f4819a8e03 0x9ca383c1b510c6 0x2102386c19104ae) (w 0xad417e470f85ce 0x210606d84428e23 0x14b40ef83ad106d 0xd1c32f48cd8a56)))))) (q (q (q (q (q (w 0x261623284690856 0x261e3b3858b0ec9 0x26263e383150f3d 0x324c5c22905f5) (w 0x63c139498d821a 0x1d8a4c8c253131f 0x1f3a4c9c7670ad6 0x1de24cac7c70ad6)) (q (w 0x1f1a4cbc7750ad6 0x1d1a4ccc79f0ade 0x1e5a4cdc74f0ade 0x1db24cec56b0ae2) (w 0x1f224cfc7750ade 0x324d0c5610ad6 0x269642d89a38362 0xa024d3c1b30aa9))) (q (q (w 0x85c04c49a9848a 0xa413749ab841a 0x109c212888a935b 0x26c60678444935f) (w 0x26c24d9c3ff0701 0x7cc2c349b18992 0x26d6430826883e7 0x21624dbc0f50cbd)) (q (w 0xfec1cc485989c2 0x15d42db49b987e2 0x26f62f0847a9377 0x16f24dfc0cb0251) (w 0x19fa102c50d040a 0x270e08389c1800a 0x271636686fd0af5 0x3d44e3c24f0501)))) (q (q (q (w 0x272e260843e9393 0x13044e6c4e10a11 0x1d0c1728756939f 0x274627c83a085cb) (w 0x27324e9c5d30501 0xd6c1c449cd8986 0x275626c881e86b7 0x151a4ebc0bf0cc9)) (q (w 0x9fa4ecc5170b16 0xfec28649db8b9a 0x26de07c89b693bb 0x73e16e81cf0d69) (w 0x2f422842dd8526 0x277e24184508d6b 0x18b24f0c1151271 0x18c24f1c1fb03fa))) (q (q (w 0x278a4f2c1fb03fa 0x276e0fd81f913b6 0x1026204869f0db1 0x1b662fd835d08e9) (w 0x279e18f82130d81 0xe624f4c215111d 0x7e414249eb8d5e 0xe42a549ed83f6)) (q (w 0x7f40fc893c93df 0x27ce161884a93e3 0x1ab24f7c03713dd 0xfb436849f58cbe) (w 0x27e616188ce93ef 0x27ee3b586510ef1 0x27f61d583b10a61 0x27fe36880bf0cbd))))) (q (q (q (q (w 0x277a500c2db0c59 0x182431749df8862 0x19143c54a03859e 0x1f3a503c641140b) (w 0x281c3c78a098ca2 0x28361d885289417 0xbda507c35d0aa5 0xf1c3154a118556)) (q (w 0x1752509c4e70a16 0xb400645218a42 0x30c0558440942b 0x10c42418818942f) (w 0x286e2ff828e9433 0x11da50ec04d08fd 0x18b250fc33d09ba 0xfac1c74a218c12))) (q (q (w 0x16840db85549447 0xd7c08a847a944b 0x109421f4a278bfe 0x221644282809453) (w 0x1b6624184310db1 0xe3a515c33d08ed 0xeec19c4a2d86ba 0x38c517c45108a6)) (q (w 0x16842ad40098012 0x11d402581169463 0xc341be4a3388f2 0x139c27086cc946b) (w 0x139c27086d0946f 0x272e21289ca9473 0x28ee218848508a1 0x142251ec59d0b71)))) (q (q (q (w 0xcf423f4a3f897e 0x17942ac4a4181e6 0xd5c1d04a4388fe 0x291e1d28528948b) (w 0xe323fac4310fe9 0x292e4268a498676 0xe3a442c2d31109 0x107a526c067083a)) (q (w 0xe1a20fc38f109a 0xe1a527c38f0046 0x26b413843878676 0x29462c58750935b) (w 0x294e1af811508ed 0x16b252ac4390019 0xf242854a5787b2 0x49a52cc3ed06f6))) (q (q (w 0xef419c4a5b80aa 0x297e0bf81c294bb 0x70a1a8c03b06a1 0x68413f4a6180a2) (w 0x68c1414a6385a2 0x1a8433289b714cb 0xf0c2a34a678d4a 0x1c40064a69878e)) (q (w 0x89417e407180ca 0x29b60d5828894d7 0x612537c4f908e9 0x24742aa4a7183ca) (w 0x17b62f686210aa6 0xe8248ec3df06d9 0x19fc0814a7389a2 0x10042854005800a)))))))) (q (q (q (q (q (q (q (w 0x6a253bc16b14eb 0x740424a798202 0x239a00ec09f0142 0xb4c17b4a7b82ce) (w 0x674079828694fb 0x1d4072813c94ff 0x2a0e26b84569503 0xdb2542c31506f9)) (q (w 0x11e423d84f50086 0x257e020895e950f 0x2a2614680410271 0x142a545c11108f1) (w 0x216c23d4a8d87fe 0x1ac0064a8f8222 0x2a4e1ee836c9523 0x2a5e23d8a9588f2))) (q (q (w 0x4e254cc5f10872 0xfc09e4a9b81e6 0x259429c4a9d826e 0x196435d8320953f) (w 0x25164a287d09543 0x2a8e2c081950a6d 0x9762a9825d0aa9 0x14d2552c51b0a6d)) (q (w 0x8644b54aa78a36 0x2aa6218847a92d7 0x94c2f9897d08f9 0x17bc28d825c92fb) (w 0x2aae2c8862a84bb 0x2ab607b80fb0425 0x2abe3688399130a 0x164419f83cd07a5)))) (q (q (q (w 0xf4e218844e879b 0x14b2558c48f0c05 0xca42274ab3862a 0x157c2954ab5892a) (w 0x12c42204ab78a2e 0x146c2f54ab98956 0x113c01584509577 0x9c412b8a14957b)) (q (w 0x3340914a1584ee 0x48a560c161157f 0x139453d4ac382da 0x2b1e24b87fe958b) (w 0x17d42d183590aa5 0x2b2e0c882769593 0x2b3627a840d0a25 0x11ea567c5fb141d))) (q (q (w 0x1fc09c4ad18bf6 0x20662fd881895a7 0xe1a56ac32908a5 0x1a2c0c34387949e) (w 0x2b6628d887e95af 0x2b6e23c83dd08f5 0xeee22883bb08a5 0x1f7256ec21d0385)) (q (w 0x12c23c47dd86c6 0xef42c34adf88ea 0xd961b2847695c3 0x11ea571c57d0a6d) (w 0x16c0934ae58092 0x2ba603481c695cf 0x2752575c2b504d1 0x22f2576c4310906))))) (q (q (q (q (w 0x176443f4aef82d6 0x175c2f08ade95e3 0x2bd60af82f695e7 0x2ea57bc32908ad) (w 0x42c06f82570872 0xd9608783648177 0x2b5237ac0750de9 0x146c29c4af9886a)) (q (w 0x2bf616982f495f7 0xa0257fc07f071d 0x2c0e1238b0185a6 0x100c2dd4b0581fa) (w 0x17c455844038452 0x2c1e21c88189563 0xcdc30d802b04ed 0xa9c29c8537113a))) (q (q (w 0x91c3fb489d8322 0x2c260bf853a8fef 0xe22585c16705ed 0x6d40e24b0d87ae) (w 0x3a4243883e961f 0xf4e19483d2907f 0x1374588c43708f1 0x2c562f285349627)) (q (w 0x71258bc4190721 0x38457c4b198366 0x434035813a95f3 0x2a260868a889637) (w 0xe4258ec5ff0521 0x135c2274b1f80fe 0x2c8e0d9828c9643 0x4e2592c0e904e5)))) (q (q (q (w 0x2a3a593c0230056 0x2ca62ff80410086 0x2422595c39d09f9 0x17fc4864b2d8be6) (w 0x2cbe1228268921b 0x2cc60c880df04e5 0x2252599c07f0275 0x1fb414148958322)) (q (w 0x11e41b48a54966b 0x16b252ac5fb08ee 0x9541374b37841e 0x8bc4164b398322) (w 0x6bc11981c6905b 0x2cf62fe82889677 0x119a250c5ef0941 0x17d42a94b3f8846))) (q (q (w 0xec425583989683 0x28662fd8a189687 0x2d1616b82d9106d 0x151c2a582030349) (w 0x2d2628d86f8968f 0x1c9a5a5c16f0e29 0x3741094b4d82da 0x104c1d04b4f8192)) (q (w 0x15c43e44413881a 0x1bc41344b518ad2 0x17dc21b8a6e8de3 0x1fc24d813c94df) (w 0x92c00d800496a7 0x10f4134826d048e 0x444246847696ab 0x2d6626a881e96af)))))) (q (q (q (q (q (w 0x119a56bcad70d41 0x2d6e08082830076 0x21a25aec3c306a5 0x29b2434c2d309ca) (w 0x3ac4c74b5f85c6 0x20e608a883896c3 0x26423fac4830fe9 0x6dc4a34b6381ca)) (q (w 0x2d963638704928f 0x4ea40dc81b08c9 0x135c41f4b679652 0x2dae2f4827296d3) (w 0x2b525b6c19504bd 0x187a5b7c4310906 0x12fc2b98b718556 0x5bc28685bd05fa))) (q (q (w 0x283a5b9c229080a 0x17745924a0f8a36 0x6bc51849099212 0xaee15d8b389463) (w 0xdaa592c15d0251 0x4ca5bac55507be 0x2dd437c4b7780d2 0x2dee12c828896f3)) (q (w 0x128a488c49f1221 0x2df609b813300fe 0x225a4eec4c713b9 0x1fc09a4b7f867a) (w 0x2e0630385d4826b 0x225a45ac4e51169 0x284e50983c30b96 0x142a4a3c5fd128d)))) (q (q (q (w 0x2e1626e8b8387d6 0x204a5c3c0730279 0x42c58348138a36 0x2e260168336960f) (w 0x25fa40cc4911031 0xf4a5c5c4310902 0x126c57c43d38906 0x2c1e2488b0695f3)) (q (w 0x2b325c6c5611279 0x17bc55d4acd8912 0x1bd624f86f4971f 0x1bba41cc5ff1071) (w 0x157c4ec46ef892a 0x2a3e2ff8a8e93b3 0x1c1a54cc00b1531 0x13ac1e64707800e))) (q (q (w 0x155c2ec855a879b 0x156e12b8b308aaf 0x1c1a004c4350011 0xfbc1e6470780da) (w 0xe340158a4a879b 0x27e60c489f89663 0x2e4626084c70731 0x9aa4ebc0cb13ad)) (q (w 0x3dc2334b938306 0x8b25cac3450856 0xa5413f49f593ea 0x22942a442958526) (w 0x32452c1fd03f6 0xd142a34b9780d2 0x4925cdc5171733 0x17e42f54b9d81fa))))) (q (q (q (q (w 0xcc0d24b9f8c16 0x1a40d881c49743 0x2c00380f09747 0x2e9e1a5888a974b) (w 0x2ea635186eb09dd 0x173c18885750a51 0x42c06f81369757 0x63c1618276975b)) (q (w 0x24643a54baf81d2 0x1f0c2b7879a9763 0x2a343a94bb3933a 0x95c574800c976b) (w 0x2ba611780e904e2 0x9c412b81ad0019 0xb0c5d78ae901d2 0x624138825503ae))) (q (q (w 0x2ba607482c304ee 0x1e6a5d7c1650e29 0x141a5dbc4050802 0x16ea5dcc4ad0962) (w 0x2aaa5ddc1f90406 0x6cc4ad4aab8b96 0x16ec0ef89c492b7 0x12c43694bbd8b6e)) (q (w 0x29ae0b48a6a8da7 0xa0413f80370209 0x38c3868008820b 0x1240268476977f) (w 0x17ec1ae89329783 0x181c274862a9267 0x2f163f5862c9787 0x20da5e3c6cb06a5)))) (q (q (q (w 0x1f625e4c4e909d6 0xe9c2844bcb8492 0x6c40e34bcd8a16 0x19243d44bcf80d2) (w 0x2f4e079846497a3 0x2f5633286990351 0x2f5e3ba85610eed 0x20da373c6b10dcd)) (q (w 0x2f34112c409044a 0x1f8c1464bd98a16 0x269e28d89a697b7 0x19b602f86590cd9) (w 0x6925eec0790275 0x18c25efc6a10d2a 0x123c4194be189d6 0x2f961ff85ba97c7))) (q (q (w 0x345f3c0690275 0x44c23c4be990e2 0x325f5c4390bfe 0x840e0407780ee) (w 0x4441454021838e 0x24325f6c5e90bb6 0x5c3f0490d8222 0x14ea5f7c26704d2)) (q (w 0x9942984197832e 0x2fc618a856f0886 0x2fce275833f08c5 0x15625fac18104cd) (w 0x1b425fbc1b506d2 0x166a5fcc4e309be 0x6ac4544bfb83fa 0x18f25fec2870e1e))))))) (q (q (q (q (q (q (w 0xad44434bff85ce 0x300e187888a9803 0x115a591c5fd1645 0x301619580e70936) (w 0x301e2ef85e70551 0x302612380fd0501 0x14da605c1b30ab9 0x17f44d34b899712)) (q (w 0x303e021836a981b 0x1b1e36886c706a5 0x4f2608c1110519 0x492609c13b015e) (w 0x28ac2a64c1581aa 0x244607489109457 0x2f1a60bc33d0aad 0xcf447b4bc78426))) (q (q (w 0x174c45148f78522 0x3fc2324c198506 0x307625f850c9837 0x252260fc0e10019) (w 0x38409c49498092 0x44409d4c218216 0xac058800c9847 0x139407e88848163)) (q (w 0x309e1e2888a984b 0x228a614c72104fd 0x2af2615c0fd13a6 0x11e2616c4d70862) (w 0x94c1444c2f90b6 0x7840f3852a9863 0x30d608882869867 0xa4261bc7d70fa1)))) (q (q (q (w 0x251261cc2cb01e6 0x4044aa4945868a 0x5b417d4955869a 0x30f62ee826e9877) (w 0xdb2572c04d15c9 0x1394546436d809a 0x310606a89b4987f 0xce62f48b610671)) (q (w 0x310e2bb8575106d 0x110a622c0630275 0x3045334c47862a 0x312e4db86a09893) (w 0x14a25c6c19d1719 0x99a538c52d14e2 0x16543154c4d8492 0x92c4e1459589ce))) (q (q (w 0xe041d5850c989f 0x28342864c5187ee 0x270a506c3f70622 0x47c3f84c53942e) (w 0x12c1b54c558faa 0x316611382f498af 0x16ec62dc1df0b6d 0x317e186882098bb)) (q (w 0x3062630c4c70a19 0x306607e80350066 0x17a631c69d0d25 0xf241bd4c6594d6) (w 0x318c0d44c67878a 0xb5416786a498c7 0x25364a687e698d3 0x14ea635c3cb0731))))) (q (q (q (q (w 0x6741424c6d8706 0x31c60ed826698df 0x249c639c5c90a91 0x68c4aa4c758b16) (w 0x31de073813892ab 0x28d24e0c9c10209 0x12445694a3580a2 0x31ee0f385bc98f3)) (q (w 0x203a599c4911665 0x174c458480f862a 0x6744534c7d9802 0x320606e865e98ff) (w 0x16ea641c4c50d45 0x262a642c3cf078a 0xadc6344c8782d2 0x322e08082129913))) (q (q (w 0x17a646c4af0ba9 0x10642534c8f82d2 0x4a2253c38d0716 0x2d742314c9182be) (w 0xf0c26086d09927 0x142c2318bcd0a12 0x57402f4c958846 0x30641cc8673192f)) (q (w 0x2ae41d58315063a 0x110422187e5173a 0x1f5421188a30792 0xb4c3164c9981fa) (w 0x541b98aa09937 0x541b98892993b 0xdce23381250792 0xdca64fc0150251)))) (q (q (q (w 0x110c1d587d51572 0xa12650c4230882 0x9b2651cbc50a8a 0x19941284ca5829e) (w 0x2a8419f839884a3 0x329e07d80f7155a 0x32a6159818104d9 0x18bc31884af18d5)) (q (w 0x2ab4257c66518d2 0xeac06a831d1952 0x323a635c0fb01ee 0x119c0928123006a) (w 0x325a647c673155a 0x119c0928123006a 0x13ac1cc8673155a 0xc7455c84410756))) (q (q (w 0x108c06a8443062a 0x21964328556992f 0x32ae18b833f1115 0x1752257c213095d) (w 0xc0814297852e 0xeac5c888930d06 0xf2c3634b918982 0x31d44ba8848995b)) (q (w 0x32be0dd855892eb 0x32c617082e303ad 0x13344454cb38516 0x217a65ac0d9098a) (w 0x5cc38a485f84a6 0xf0c1e585b6996f 0x32ee18783989973 0x18bc1e586070731)))))) (q (q (q (q (q (w 0x164c3184cbd8c62 0x330606c8004997f 0x330e30482930c5d 0x14ea662c3b10af5) (w 0xeac5504cc78afa 0x10fa550c4410886 0x19043b34cbb9976 0xd1c6554cc98ed2)) (q (w 0x19443c24cab861e 0xeb42de4ccb8c9e 0x2712666c9b90732 0x194c3df4ccf875a) (w 0x1914321878499a3 0x334c668878e99a7 0x2dc65b8826899a7 0x119a056c0ff0159))) (q (q (w 0x1afc3464cd581fe 0x177c29a43218642 0x335e0638cb48d7f 0xe024e3c0ff138d) (w 0x52c17b4cd98022 0xe942864cdb82a6 0x6410981670732 0xa5e126829699bb)) (q (w 0x1a9266fc0a50009 0x25ac5ff4ce185a2 0x339666b844299c7 0x9c45ff896b111d) (w 0x94c2fc860b03de 0x23e25ffc7730f7e 0x110247cc7270846 0x2f43f84ce781aa)))) (q (q (q (w 0x33ae1238b5a99d3 0x2c5a676c0db0e81 0x64454f4cef80fe 0x33c60678726953f) (w 0x1cfa679c0cf0e69 0x160429b4cf5819e 0x36c3f84581831a 0x33e60c681c899ef)) (q (w 0x1d14322891919a5 0x1d6406a872a99a7 0x197c08089ec99f7 0x33f616889c705f6) (w 0x2d1a67fc84b0e85 0x127c09a4d0193de 0x2fbc0ed82f4826b 0x150c0d44d0384ce))) (q (q (w 0xab415986a49a0b 0x342603f838c9a0f 0x342e39a80d50ec1 0xaac0bf88cd05f9) (w 0x1744126827104e6 0x33f466e8b5b048a 0x6405e8167018e 0x2fe426f84e30fe2)) (q (w 0x108c669843f0632 0xd1c23348cd8e86 0x33741d281011126 0x33760b380c70a1a) (w 0x33741868a9f0ee9 0x2f421f8019119a 0x108c27184df0fe2 0x190c3a648cd99a6))))) (q (q (q (q (w 0x2094569874699a7 0x1d5a66ec46701e6 0x33ba466c8cd19a6 0x17e46714cef893e) (w 0x223c5d88ce38c16 0x1fc405e827103de 0x33f612984dd08b2 0x33a413c864317fd)) (q (w 0x26244118ad297ff 0x22543e3843f117e 0x2ffc43b8ce90846 0x233413c8cfd16c6) (w 0x1d9a411c4dd11f2 0x1cda466c73b01aa 0xe2a47cc76301aa 0x1d3a1acc41106b2))) (q (q (w 0x33b422049898632 0x1d12411c4231046 0x13244114ad38c8a 0x9040e3482399a6) (w 0x33a60c88afa97ff 0x29b2676c0f3167d 0x127c09c4a6d85ce 0x4344224cfd80fe)) (q (w 0x8cc11d81d6908b 0x326407e8ca09a1b 0x343e5a487889933 0x233a682cd050ba9) (w 0x208c3ab4d118322 0x103410b808c9047 0x12027c389009e 0x142400c803918aa)))) (q (q (q (w 0x1fc4052843f08c6 0x208c26484230faa 0x315606e8cde842f 0x1c9c689c0fd0fa9) (w 0x85e41182171a2b 0x2f4284815b16f9 0x180422c843b0fe2 0xb9c5fe4d1789fe)) (q (w 0x1f540798d1697fb 0x208c10b8d178992 0x208e0c488ce842f 0x315245ec16f1179) (w 0x1ee268cc4630072 0x337a68dc761112a 0x642318039019e 0x85e10b8cd299bf))) (q (q (w 0x339256ecadd0b79 0x1314211833f1956 0x339600d8aa099a7 0x34763dd8b490f71) (w 0xe462ac0d518a9 0x2d243a74d1f88c6 0x348e12d8b229a43 0x474692c2b516a9)) (q (w 0x85c3ab4d278072 0x34a61298b22842f 0x34ae168822105f5 0x34b659185e70df1) (w 0x6a2697c2290e21 0xf0c1cc4d3183fe 0x142c4e78bcd155a 0x273e272811f01a6))))))))) (q (q (q (q (q (q (q (q (w 0x225c27287d50e4e 0xe32699c423042e 0x34cc32d4d3580da 0x6cc59e4d338846) (w 0x34e6057800c9a6f 0x34cc69dc6530e99 0xb646824d338e8a 0x341614082830c4e)) (q (w 0x71a69ec19d18e9 0x84c65d4d3f9a1a 0x13943a64cbb99ae 0x32ea6a0c653042e) (w 0x1d1265dc0d9018e 0x6c443a4d419a82 0x194c68b874c90eb 0x6b403481be9a2f))) (q (q (w 0x350468b8d329a87 0x127c58d4d178e8a 0xd4c669843e893f 0x1a8c32e86c90636) (w 0xec0d486930d32 0x2f1414285450406 0xdf2669c42308ce 0x34ce18b84430022)) (q (w 0x3362601c3171805 0xd4c2cd844307f2 0x1974364870b0636 0x1a4c34c869b0d46) (w 0xf2c2a282030352 0x3fc3188c290c0e 0x118c01c82d3104e 0x209e10b87d50846)))) (q (q (q (w 0x108c21e831d191d 0xc546504cd986e6 0xeac66c83989a83 0x13ac27484430fe2) (w 0x110c6a08423042e 0x345c211872719e2 0x323c0af8c9e99b3 0x110c60183ab0732)) (q (w 0x22543a74c8f8fe2 0x3ec0678c8e993f 0x108c66c872701ee 0x85c27584e91a2e) (w 0x13ac2748cd2991f 0x334e10b82d3138e 0x34a266cc5930c59 0xdf2437c75110de))) (q (q (w 0xd1e1a384670062 0x3374017834d10dd 0xd1c3a1886f9322 0x1394211843d19ae) (w 0xd1e647821709d6 0x327e18a8c9f0e85 0x33762118347087e 0x21bc10989890731)) (q (w 0x33743a18423112a 0xd1c21f8019018e 0x13ac27484e50846 0x33f21a3cc8f042e) (w 0x26443a6874710e2 0x110c64f874310df 0x85c2728423068e 0x8340df4347991e))))) (q (q (q (q (w 0x1a442281b1111e 0x1d3c00681911a22 0x6924c4c0e501be 0x17242a687e705aa) (w 0x1ddc1a28b470b16 0x1a46638779161e 0x232c0068191005e 0x37c1b783151312)) (q (w 0x2f4221830d01ca 0xadc2bd49898846 0xcf417c897713b2 0x34a402782290ea2) (w 0x5cc65b87530596 0x21140d8810d02b6 0x3403f8b1b19de 0x13e3a68747104a))) (q (q (w 0x1a6437e89890e86 0x110c18683ab0d9a 0x2f406f80e50fe2 0x139468b8423068e) (w 0x323c10b84eb09d2 0x300c65d8442868f 0x85c16989c70846 0x1ee237ec1011a2e)) (q (w 0x2a7c587c79719fa 0x10fc1868319153f 0x364109839919ae 0x2d1e08080f30846) (w 0xe64109831d153d 0x1fc4221830d0756 0x271c2728423168e 0x1bf408080f305a6)))) (q (q (q (w 0x323c1a38d1719a6 0x2a7e10b84e909d6 0x1d4c0ad898b196d 0x33bc03f813b168f) (w 0xc343a68747104a 0x1bf454f80bd0886 0xd1c1698cd301e6 0x139427484eb191e)) (q (w 0xd1e10b8d170846 0x29423180391981 0xd1c08e84230faa 0x209668d87728dfb) (w 0x108c37e8c9f0885 0x26246418692953f 0x110c3f883ab17e6 0x2a7c10b8423017a))) (q (q (w 0x33f43b649899a2e 0x20965878825112a 0x21bc3b98cfd1195 0x209607988250a3e) (w 0x250c5ec8c3305f1 0xbe628b86310b2e 0xb5431281a51279 0x21bc42482f890df)) (q (w 0x2e4405485170baa 0x1b1c26083ab0206 0x32541e1867d0d2a 0x13045be815b0a16) (w 0x110c1d5882509fe 0x116421d86fd0fe2 0xe40798a030c02 0xd1c3ea842308c6)))))) (q (q (q (q (q (w 0x262408e82171a2e 0x1d441a5869e8153 0x1d0c694804f0df6 0x118c0798217098a) (w 0xeac18687d50846 0x3943f88443158a 0x262405480bd01be 0x85c68b8423068e)) (q (w 0x1cac6948738809f 0x10fc0528cb48153 0x118c3ea80390886 0xbe610b842317e6) (w 0x2ab412886d71701 0x3dc18b83151956 0x280c1a280a905f2 0x108c231803901e6))) (q (q (w 0x85c68b83470faa 0x33c422140a9809e 0x337a128c04f0846 0xd1c12887d50846) (w 0x1bf642b888e85f3 0x209600a8c910e4d 0x19bc15b8c651921 0xe432e84af000a)) (q (w 0x2092257c42308c6 0x1fc41d584af009e 0xd1c3ea80a905f2 0x2a612882171a2e) (w 0x1f5405480f70e4d 0xd1c4138347009e 0x269a027c7411a2e 0x2a62fe8b491282)))) (q (q (q (w 0x94602784231081 0xe1417cc2591a7d 0xd1e0d98d2d1646 0x18a41bf85b90815) (w 0x55417a803102c6 0x7940ed81e308ce 0x61c6018cab027e 0x3004136824b0492)) (q (w 0x13940278423056a 0x1a1435186db087a 0xeac1cc868f0d62 0xc5c10b84eb09d2) (w 0x2d243a8413f862a 0x78e329874482ab 0x278c17a413f827e 0x224c6548c691792))) (q (q (w 0x9b42e682490036 0x194c3a282b51802 0x10f41d586cd027e 0x85c27584e9009e) (w 0x1d340278cf704a2 0x16e209fc21709ca 0x329447d440b8b26 0x328455680150036)) (q (w 0xe6421e804f192e 0x85c27584e90756 0x12128c2510e4e 0x347c22140058072) (w 0x4fc02784230faa 0x108c6938462895f 0x4fc02787d503c6 0x329c6924685895e))))) (q (q (q (q (w 0xc5c01c83ab098a 0x1f542118463062a 0x9b218bc04f027e 0x2a84094801b05e6) (w 0x108c63580f7193a 0x1c8401c83ab087a 0xc5c01c8c011a4a 0x108c231804f042e)) (q (w 0x24ea18bc13f0faa 0xdbc1a286531a1e 0x108c231833d087a 0x4a40ae87188fe3) (w 0x1dfc253805100fa 0x116421d872d0f16 0x118c19e830d0c02 0xb6a253c6530846))) (q (q (w 0x1824412c69d0d66 0x18ac31889e503be 0xf0c1e58cb90b76 0x131425389750d8e) (w 0x118c01c83170fe2 0x85c21187d501e6 0x12bc1d5843d027e 0x214c69643178d0a)) (q (w 0xc5c264874c894f 0x34643ea43178e86 0x108c2208ce7027e 0x61a09fc04f062e) (w 0x2fc45fa431783c2 0x1a745a185d50dae 0x1a6c0ff862705ae 0x341414182810d26)))) (q (q (q (w 0x91c2118461068a 0xe9c1bd44af89d6 0x3fc1098c030732 0x33ac25784671a66) (w 0x13a4027813f0846 0xd4a1d3c21709d6 0x189c36485d50a86 0x341414182810d32)) (q (w 0x3002257c4eb08c2 0x6c4454543848e 0x36c221826b0756 0xe9c257846701fe) (w 0x33ac12384e909d6 0x4fc02782170846 0x1a8416c8cbc874f 0x6c0f082130cbe))) (q (q (w 0xeac5aa826b1986 0x1f5407f8841087a 0x91c08e83a71156 0x13c10b842319d6) (w 0x94468a40ff827e 0x108c457813f01fe 0x2dd42ac404f809e 0x4fe4a0855481ff)) (q (w 0x156210bc64b0ea9 0x13c3aa4251927e 0xa1c10c8940874f 0x34b421ecb230fc6) (w 0x273c23144678366 0xbaa257c4230faa 0x189e12981ef1966 0x3ba160cb5f0581))))))) (q (q (q (q (q (q (w 0x3be0578007021a 0x71a160c2530581 0x8ec1a38685981e 0x8644a083df03ae) (w 0xa1c3f186f90c06 0x17cc14682590bce 0x1fc60c6825e868f 0x1f52413c07d17fd)) (q (w 0x16842aa484189ca 0x214e11981c88b43 0x2ce44b1825f03ad 0x7140e4820b111e) (w 0x215e0c8807f04bf 0x2762437c15f0245 0x8c40e3488b868a 0x22be0398b969157))) (q (q (w 0x1d4a465c2d31091 0x24ee3a3834513b2 0x1f0a4c4c167116d 0x64412f49039206) (w 0x269e2ad88af04bf 0x273e028819d0389 0xa14451803b178d 0x2c3e0af87e4953f)) (q (w 0x14e429b802b11ad 0x17642ee827311af 0xe6c19d838a9673 0x155c1078b3714ae) (w 0x1b40da886306c2 0x2cec1c28a3096ab 0x9dc12a882a96bf 0x21043a6482b84e2)))) (q (q (q (w 0x3064093484181fa 0x2d565aa800c96eb 0x1daa257c4e5095d 0x80c3164b7d8c9a) (w 0x2f665dd8bd49703 0x2fc62de83c70b71 0x235a5fac51b15c5 0x1a12565cacb12c6)) (q (w 0x9643f183df1a1a 0x2ffe0d98b231a5a 0x492607c2210815 0x16242ab4c3380aa) (w 0x31ae2d1836a98cb 0x14e207fc1b301fd 0x18d43f14c838bb2 0x323e0d98b23050e))) (q (q (w 0x6f2648c93f0019 0x6f60e481c50416 0x82e14181ff05b9 0x2dee416830116f5) (w 0x3fa649cc930a0d 0x3f43a140ff8be6 0x325e34a8bf8992b 0x6cc37c8385038d)) (q (w 0x2e9e1a68ba6993b 0x110a632c33d18c9 0x327e1358aa10036 0xc064228301179d) (w 0x2cf412c892f0fc5 0x32960b7898a925f 0xc449c4c71125 0x329e64f84430882))))) (q (q (q (q (w 0x9a413582b3030d 0x224e00088929953 0xe82655c6890cdd 0xb346704cb587b2) (w 0x26d4672826c9977 0x32f6009826c936b 0xdea660c64b0e99 0x89c5ef4cc387f2)) (q (w 0x335e036807699a7 0x337623280f312e9 0x1d1266fc0af0519 0x14942214ce18c9a) (w 0xe9e67083a699cb 0x14e2673cce10ea9 0x2d52677c32d0332 0x2d3c3654b5581be))) (q (q (w 0x324e21184411926 0x71a67bc2591679 0x15ac3a74cfd905a 0x15ac3dc4d058ea6) (w 0x16942aa4d0f8f7a 0x345606f82708b4b 0x70268bc19117e9 0x6443f8882d11a2)) (q (w 0x1ae2416c51b0576 0x2bea68cccb10212 0x1ee257dc32d0326 0x346e3a9856b120a) (w 0xc061808d190019 0x327c13481470159 0x91c21180db0882 0x147c211824716b6)))) (q (q (q (w 0x24141808772815b 0x1fc43298afb015a 0x24143ca40ad8a36 0x194c3288d1b015a) (w 0x19143ab40ad8e82 0x26b45aa8270828f 0x234467e43019766 0x1fc433830104aa)) (q (w 0x1c9c056882d1766 0x19143288ce70876 0x241439440ad874e 0x24143ae43018e6a) (w 0x71c180807f0f2a 0xc1c15e82c311a2 0x194c3a880ad058a 0xaf63288752815b))) (q (q (w 0xe9c67380ad0ae2 0x13c2b282bc815b 0x251a056c0ad19ce 0x4fc2ac42c5841e) (w 0x27e46588b3c827f 0x187a180c2530366 0x172449343078b0e 0x1304656862a874f)) (q (w 0x11042e688970636 0x108c4108c9f1542 0x1f4c41689968637 0x234c18b87da8e53) (w 0x265441687cc862f 0x20bc292882090cf 0x34443a749f9809e 0x159443347298e52)))))) (q (q (q (q (q (w 0x196c3df48678f9e 0x13c2b587529543 0x344c2728d0a96ab 0xa225adc11d1932) (w 0xb8c1b0800d04b6 0x2a45a485fd0366 0xb8e2b2876515f6 0x233447c8cfb0eba)) (q (w 0x1dca466c11d01aa 0x18ac29f831b1a3a 0x3dc19e8c9f0b9a 0x108c3ea846301f6) (w 0x119c3dd431b809e 0x1ef41b9856501e6 0xc6c27284e90ee6 0x108c41084410756))) (q (q (w 0xb8c3b3431b809e 0xc6c3ae89930eb2 0x2d545ad804f119a 0x194c3288ce7015a) (w 0x344c4fd42e38c8a 0x26843de830109ca 0x339c02780ad0ad6 0xc6e17186530ca2)) (q (w 0xdce3e185650f81 0xb8c18d88410e51 0x1944673804f015a 0x3cc650431b8ca6) (w 0x35464c877d08ce 0x15ac43387cd0ed2 0x13c0568a0b0aca 0x119e322865119ce)))) (q (q (q (w 0x119c17182c30635 0xb142d3868485c7 0x1be40548c0d0366 0x2ecc5ad851b13f6) (w 0x339c027857116a2 0x2b422c86510ca6 0x2b631082e306de 0x19445d981911595)) (q (w 0x2b41618ce7009e 0x282c171836f0876 0x339c02782e30ae2 0x23442d240ad8e8a) (w 0x2262162c5f503ae 0x17f45ed42e3864e 0x119e0ce8c648637 0x341a2d2c0f71369))) (q (q (w 0x224c22146858cca 0x2712394cca70882 0xb7c133484187e2 0x224e1d489c490cf) (w 0x341a44cc249106d 0x5bc17e48cd8442 0x26d61b3855891f3 0x2d82499c4891265)) (q (w 0x17ec5074acb84a6 0x2436243890c941f 0x2eaa5adc4811859 0x121c6104b618ada) (w 0xd6603e83589757 0x25da512c5fd1449 0x17ec52149778aca 0x2f6e2ff8c2e9487))))) (q (q (q (q (w 0x2292610c1d119c5 0xb5c51048a58342 0x158e2b18b9a985b 0x11125cdc4c90a19) (w 0x224c2dd4c2f829e 0x327e56280ac9127 0x3286477864b0e9a 0x1d52653c19115c5)) (q (w 0xf7c62b4ca19942 0x2ffe6068b4917fe 0x187a62bc04b17f9 0x1afe25f830d0d7e) (w 0x32b62c8858b178d 0x166a671c1e70b71 0x223c4114b6596ca 0x1676463859c9047))) (q (q (w 0x17b628d85a30bd9 0x108c06980fd153d 0x18fc3cf48c7938e 0x339e067873a953f) (w 0x71a67dc0cf0e71 0xafc4478d0d0356 0x223c4154d0b9096 0x346e0798d289a33)) (q (w 0x108c41086bf0881 0x315417988da8d7f 0xf2c285862b0c62 0x119444b80390786) (w 0x1b1a46dc42309ca 0xe464984c70982 0x225c46d842308ca 0x18c2260c42309ca)))) (q (q (q (w 0x139444b8c2908ce 0x173462a87289927 0xe429f8bc30c56 0x139444b88db0faa) (w 0x9b229fc04f0846 0x36c15a882111b2 0x1f561698c928e53 0x17662ec85e70515)) (q (w 0x130621187d50981 0x86419e8ced0d71 0x17f40db89470ab2 0xd8400646b98a36) (w 0x231e27588c699db 0x2cfa68ec6410ead 0x15843e64b3f867a 0x15843b24d1f8f8e))) (q (q (w 0x15843a84d258ec6 0x20a43dd4d27809e 0xa4416586309053 0x15642ab85e70b12) (w 0x225c232833d01e6 0x1ee4699c4e50bfa 0x10fc5a1852e9a7f 0x9941cc85c90632)) (q (w 0x2f0c3188be10c5a 0x2f544ed820315fa 0x33ac4e380dd169e 0x1dcc16988ad13f2) (w 0x15bc29e84230982 0x1f543b04265809e 0x1f543ba452f8eb2 0x108c29782650f72)))))))) (q (q (q (q (q (q (q (w 0x14f4260874c84cb 0x1d0469f804f0ade 0x347421182650366 0x9963278ca1015a) (w 0x14fc44b85411159 0x108c3e087b90ad2 0x9946928d27009e 0x32840568d1d009e)) (q (w 0x1423242658c9e 0x1d3427287d5112e 0x208406480dd01aa 0x129c5ff40058846) (w 0x143a044c190e2 0x14d418680ad1a3a 0x193c132857d0a36 0xc41bc85a4800b))) (q (q (w 0x1afc09481230556 0x108c06a816d1042 0x3284056851f009e 0x3324482874c86f3) (w 0xdc45c8452f8b5e 0xe462a84410886 0xde444b88db08ca 0x147c027842309ca)) (q (w 0x331a1b8cca1015a 0xaac186826d02fe 0x15f421186bf0886 0x9e41b8874c86f3) (w 0x15041018bd48a7f 0xe416988ad0c62 0x139444b8371110a 0x3284056804f0846)))) (q (q (q (w 0x6843428d0286e3 0xb4c456824719d6 0x14fc1b887bb0ee6 0x108c1bc80c901ba) (w 0x14132857d0a3e 0x193c3a080ad0a5e 0x9e45b18876800b 0x1cfc67a812284cb)) (q (w 0x209c392816f04ca 0x190407987bf1332 0x347a132cd290366 0x99613283718c82) (w 0xde632084231541 0x49c2718c19178d 0x5b468980fd1146 0x30e21180c301a6))) (q (q (w 0x14be03f8b3b1a31 0x1df42b780c30e7e 0x9943e387bf1332 0x328402780ad000a) (w 0x19041bc80bd0a7a 0x1cdc2b087388187 0x13c061837084cb 0x108c69940c39942)) (q (w 0x5a409143718366 0x1cd45b1887086f3 0x1e54413871f06f2 0x13c1b887b90ade) (w 0x6cc65080ad0186 0xdc60028d2901e6 0x2f468c8b3f1461 0x34a42fe80f306e2))))) (q (q (q (q (w 0x17141c54371800a 0x37c006886306c2 0x1fc59d8d1901ca 0x20841868c990e6a) (w 0x1ee43b9856f0f2a 0x30c002804f158a 0xde61b88ca1015a 0x108c3ea84af0e55)) (q (w 0x1fc3ea899e895f 0x108c2578d191676 0x32840568005009e 0x231c68944af817a) (w 0x14fc29787348a7f 0x1dcc2b782d30f2a 0xde405e84af0f72 0x14027853d06e2))) (q (q (w 0xdc665080ad0186 0x32840278c9f1051 0x33ca061c3710186 0xc3468e8821158a) (w 0x30c4d38191198e 0x1e62002c005015a 0x1f02061c56f0ac2 0x30e06187970ad2)) (q (w 0xdca002c64f0009 0x2d543a743719342 0x24ba1b9cca1000a 0x2a21bcc1b305ce) (w 0x143a944af8432 0x14fc2b287508a7f 0x1d9c2b287648a7f 0x1ae41bc80a88a83)))) (q (q (q (w 0xdcc002851b0fe2 0x2a6650804f0a7e 0x7360e682ad17dd 0x2b41b9851b0e51) (w 0x15943a9453f8e82 0x15042a187d28b4b 0x2a4002804f0a7e 0x33a2054cca1015a)) (q (w 0x2b61b980a918be 0x34440c8861b0a75 0x1cec03f879a8a7f 0x108c30c853e8b8b) (w 0x1cea211c0a906e6 0x143cd8c9910ae 0x2b229fc0a906e6 0x2a41b989a719e2))) (q (q (w 0x326442b8738815b 0x1f4c29f85650f32 0x2d441b980a90846 0x3284002804f015a) (w 0x14fe0028ce70847 0x108c29f856519f5 0x108e65080ad009e 0x14fe3cd85650f31)) (q (w 0x2b45a8842310ae 0xdcc0028ca1009e 0x92c13540058152 0x2b607b81228153) (w 0x118a1b9c0fb0245 0x1b243668b5d095a 0x186663482f68847 0xddc5578429112d)))))) (q (q (q (q (q (w 0x23fa342c05907da 0x1ae617b82690596 0x206a35fca130a15 0x1ca62728469195a) (w 0x1f5632786410f7d 0x208617b88cd05f5 0x76c2de482998d2 0x323c1a3485783ca)) (q (w 0x12c37c43478366 0x2cdc0e140ff81fe 0x231e10681d690ef 0x23360d985fd16f1) (w 0xbda46dc0050e91 0x9140af886f1872 0x298247fc2b504d2 0x241617e8129043a))) (q (q (w 0x23fa497c22718d1 0x23124d0c5fd0366 0x1d024fcc51b0326 0x1f8c47b49a19342) (w 0x18ac16585890aae 0x139469985cb0fae 0xf7c43b48f78bfa 0x1f8c13586f902fe)) (q (w 0x21de0d982450bce 0x2332530cc0d0e9d 0x96c43b895f00ee 0x303203bc5fd0bce) (w 0x26843a244af895e 0xabc15b86a490ef 0xbdc49782fc9343 0xc441fc83b2925f)))) (q (q (q (w 0x181c25b43b38aea 0x1a9225bc4e90852 0x1b42550c2b10572 0x11944c2842916c2) (w 0x1dc4a88124930b 0x19145bd81c700a2 0x1de0d985fd0ca2 0x1dc3b088f70ed1)) (q (w 0x191432981b308b2 0x72c683407790ee 0x1d0a3b0c829125e 0x9a203bc72700ee) (w 0x179c59e48298492 0xcf42c482cb0aba 0x1194234881b0fae 0x253c23148778bfa))) (q (q (w 0x253e31887d70b12 0x2f142c48c171855 0x254607e8c6f01fa 0x30640f0829318c5) (w 0xa0c5ce88dd03fe 0x3f4123882f1812 0x2cd4233881a958b 0x2b143a044679176)) (q (w 0xbf203bc53d00ee 0x2cee159826d03b6 0x119e27280fd08cd 0x324a03bc0770e4d) (w 0x11a259fc4e50fae 0x2d0e08082830076 0x16da5a7c15b05ed 0xf7c1d04b558ae2))))) (q (q (q (q (w 0x234419785590aaa 0x1784307860d08aa 0x2bda22ac51b0bae 0x33403b4af7892a) (w 0xcf42c4881c80ef 0xe8240ecb49181a 0x6cc47b432f865e 0x2d760b682f691ef)) (q (w 0xc8a5b1c3a90b71 0x3ec52d46bb8d76 0x1de03b874094b7 0x2cfa4a8c2d312a1) (w 0x81c4724b7985a6 0x49c60c8bd491cb 0x2e7603b87269723 0x27da5f0c42b1835))) (q (q (w 0x27de5e6850b139a 0x18c40ce8c65112d 0xb4c272887d0fae 0xb3426588369813) (w 0x76c27184df03f6 0x2a3417e82f70a1a 0x91c15a816704ce 0x2cbc5914c1787fe)) (q (w 0x2f407382b510e2 0x243c09e4b2f973a 0x2a2416582f702b6 0xad42fe81b3167a) (w 0x125c22885e9086a 0x4246914c1b89ae 0x2e7460d874c9873 0x32597c1e3165e)))) (q (q (q (w 0x31560708c1b81ce 0x2cbe3a08b2f0e99 0x2372380c9290e01 0x18145b84c5f856a) (w 0x1d0a5b8c62f0e42 0x317c3bc4c6598be 0x1d4c6978cb698bf 0x2f46324c6f82b6)) (q (w 0x10d45938b9698cb 0x31944bf8a830272 0x2c9e5ce8497165e 0x125c006880b17cd) (w 0x2e7407380e1164e 0x202c24b81369927 0x1d045ce8b271926 0x10d422c811a9017))) (q (q (w 0x2e7424b8c6512fe 0xed61da8cb48237 0x119426e8c6f0a25 0x12c024855d076a) (w 0x10842f284330236 0x31944bf8a830bb6 0x2e7424b84d7165e 0x1d040f1880b01e6)) (q (w 0x1de208dc64f0e9a 0x384228480b96f2 0xca458a8ad4964f 0x35c5c94ad58afa) (w 0x134c219844e962b 0x1f9606687e4965f 0x319613c8c951581 0x1ad2649c0bd11b9))))))) (q (q (q (q (q (q (w 0x1fb423282690842 0x326616187408d6b 0x2b0a64fc18904dd 0x1a543824ca1819a) (w 0x3a419c8a828e0b 0xce626b8497158e 0x15724eac49b13a9 0x6e62d381b906ce)) (q (w 0x3b21b3cb510a7d 0x6ac4c0453f815e 0xfdc1f683988abb 0x5140a584b70a0e) (w 0x5c109865f13ee 0x2d0c5f088dd04ce 0x7dc4d044b7848e 0x2606265850c8b4f))) (q (q (w 0x268417e4cad87ee 0x102402b8212996b 0x4a405683730732 0x142c5e689cd019a) (w 0x2d941a9437389ca 0x225c2a282030796 0x1f5c318872104fe 0x139443482d30202)) (q (w 0x20dc15b8a6a86a7 0x2f344e68a130812 0x225e2728a030a16 0x24bc2d88bc30d99) (w 0x2c6c0064a1385fa 0x2be4602817114d7 0x1d1c38a87270936 0xa6416d4b658e86)))) (q (q (q (w 0x337265bc849124e 0x2f4a664c9270b96 0x172c3e84bd38842 0x126c2274ceb924e) (w 0x6e41d04cf18652 0x337422f881a8373 0x32ea22fc58b13b2 0x337617e82f7044e)) (q (w 0x59c17e8c891875 0x1a144df8aae9913 0x2684472861e8d0b 0x59c17e8c3b0556) (w 0x1b341fd820491cb 0x59c17e88e50556 0x23961fd8980840b 0x2d0a4dfcbe11915))) (q (q (w 0x2f8410989bf0fda 0xfec2658506937f 0x16341a587fa955f 0x33ce27286be9917) (w 0x32da67ac2b30d39 0x7fe63a884903fe 0x1f5c31582070b35 0xe43634cb78b96)) (q (w 0x32da363c46308ca 0x11a267dc6cd0e12 0xd142e78d139a02 0x130c2844d238fa2) (w 0x52c46e4d2589be 0xffc2838d27829e 0x130c4dc4d33951a 0x1d3a69fc50b0a12))))) (q (q (q (q (w 0x91c69f89bf162a 0x4ec07987289a83 0x1d3c03e849b162a 0x35040ad8baf0e8e) (w 0x2f841238b431a66 0x1d0432881470ea6 0x162c5e1472995d2 0x1d0c47b87509a83)) (q (w 0x118c01c81029a8b 0x174c12587ed0cfe 0x52c26182690d62 0x1d4233fcaaf029e) (w 0x1d0c3a788f708be 0x1ca432881470ea6 0x76c16688c0828f 0xbf417b801703f6))) (q (q (w 0xad412388dd04ce 0x1ca60b387448d63 0x10a467d47ed828e 0x6a4382859a955f) (w 0x40410187d117e6 0x221461486310fae 0x16bc0a3874505a6 0xd4c3a241019a3a)) (q (w 0x16bc0a38d1d0202 0x1a6433381028203 0x348c4ab80370856 0x1e3a081c9450fa2) (w 0x165436847058c82 0x348c2e584290d2a 0x40c6a249458fa2 0x40e080811d1a3a)))) (q (q (q (w 0x1c4417b81fb0449 0x1d1450189cd056a 0x2f3428586bf0b5e 0x30a60748d0a97e7) (w 0x1dfc3b5875b00fe 0xcf428b8d1299f7 0x1fc47b838f0eca 0x1d8c3ae875f0eb2)) (q (w 0x7dc1128cb48ebf 0x1a543af80e91a32 0x16bc4e686d10d9a 0x142c1f58bcd0d7e) (w 0x145f98cfb1406 0x34740a381010206 0x2c6c6098c1a844b 0x20443b5807f16a6))) (q (q (w 0x56c0b3875f8efe 0x140808103044a 0x40e5da8101828e 0x1ac2112c1470e89) (w 0x8945f082471686 0x34642d38cdc8d63 0x1d041f880e90d9a 0x34ac4d045a78ea6)) (q (w 0x169a3b1c6cd19ba 0x1ac45e6850b1a4a 0x14b2112c101044a 0xb9c186823914be) (w 0x6c4422844f0f1e 0x344d2845f0a2e 0x4e425380e10f12 0x301420288710e32)))))) (q (q (q (q (q (w 0x20443b5878b00fe 0x4e222fc7870efe 0x126c03f845117a6 0x169e4388138894f) (w 0x126c03f8a9b0d69 0x226413446b18e8e 0x7ec11386b1017a 0x1ac615a871105ee)) (q (w 0x1d02253c4a70e8d 0x1ac425386b581d2 0x117c692875307e2 0x2f3425f82250206) (w 0x51c002850b0a12 0x2a82080c7ed0202 0x12dc06b8b7105b2 0x26fc3288a0b0eb6))) (q (q (w 0x15f44d386cd0732 0x142c1f68a8d179a 0x40e28484c3097e 0x51e0808a8d0ea6) (w 0x1d0415a80d711b9 0x51c4d38399137e 0x14245e683ed0986 0x2d120a3c1010a16)) (q (w 0x12dc3188bc30572 0xfb42e38a0b0b12 0x349c28383eb07ee 0x194438c875b0482) (w 0x4042d7857d134e 0x8960a3816502ce 0x2ba43a08d330ea5 0x51c0b38745044a)))) (q (q (q (w 0x282c40e8788828f 0x2ffc3b2422593f6 0xb7c638445f8eb2 0xbdc0fd8bfb045a) (w 0x89422f82b50e22 0x1a6c35787031a46 0x19441cc86a30d6e 0x2f341f684010986)) (q (w 0xdbc22c850b0a12 0x1d12112c5af134e 0x129e0b3845f8ca2 0x8960a38101044a) (w 0x23343f88c570f9d 0x1f2428d881d1692 0x1de41cc869b1a46 0x2f3454683ed0986))) (q (q (w 0xdbc22c850b0a12 0x118c19f867e896f 0x53c0a582690ba6 0x1d0219fc3ff0a0e) (w 0x3a444a467f95d2 0xcfc33f876b0eb6 0x89425b81670ea6 0x51e0a38101023a)) (q (w 0x1dfc4088329163d 0x126c1c842258ca2 0x4742e2879b0652 0x12de0a38746867f) (w 0x1716194849b163d 0x40428583eb096e 0x19041a9879e896f 0x349c3a046af8b5e))))) (q (q (q (q (w 0xfac2e287468d63 0x2ba435887038a0e 0x51c08084b70e52 0x1435782248d63) (w 0x4745b246af8b8a 0x1c0a38cc0050ebe 0x56c0b28719097e 0x51c35884b702ce)) (q (w 0x2ba43c341018202 0x1d9c41a8894828f 0x2ba43bf44b78ef2 0x22543b646b18eba) (w 0x39c53587428e07 0x126c03f8b531826 0x19145d8471982b6 0x1d7e3a2810108b2))) (q (q (w 0x40422c86411761 0x1d7c60b87528fdb 0x3a468c481d8fda 0x268466e48358e82) (w 0x32b44d2c6cd1133 0x1fb43a9883503ee 0x138c26f875f103a 0x54191481d8202)) (q (w 0x2ec2191c37f06f6 0x2e824dfc45915a6 0x163c1bf8a0d192e 0xd142b1897b0a2e) (w 0x5fc6264a0b87fe 0x88411381bf106e 0x283638882b5043a 0x27f42ba817f15b9)))) (q (q (q (w 0x282c3a881b3141a 0x2dcc286871500f2 0x1d0c3a7875307fe 0x40432084df09c6) (w 0x1d7e305881d0ebe 0x1d0441a82531841 0x20743af8a0b8e86 0x11645d8810109ba)) (q (w 0x1af45fc475f8202 0xc8e1bd83ab0646 0xc8c19e834502a9 0x19043a983ff0a1a) (w 0x207408080050e86 0x40448c875f0a3e 0xc8e0b38ad282ab 0x10ac66a415582aa))) (q (q (w 0x5402e866f0cba 0xd144aa837b06fe 0x4040aa89188d7b 0xb8e2f282e282ab) (w 0xad426586cd19b9 0x138c28686410ea6 0x1d7e0808ad309be 0xfec36682b519b9)) (q (w 0x138c3af86410ea6 0x1d7e0808ad309be 0x20763668d0719b9 0x1d7e56981670ebd) (w 0x1d4c0fb88e51349 0x23943b14835906a 0x138c3208834934b 0x1d7c569810109be)))))))))) (q (q (q (q (q (w 0x40422c8bb10646 0x1d7e15a82f68647 0x2c640df8b8d0ea1 0x162400b817f030e) (w 0x92431e826904ce 0x2fe441b82cb0d16 0x874110822705ee 0x137438882b511ca)) (q (w 0x1d4c2fc84df09c6 0x1d1c3a1807f0fda 0x5541918ad30c16 0x1c643a347ed8202) (w 0x20d43f68a0a906b 0xc8c0aa810109ba 0x40622c81011762 0x11a20aac1610e4d))) (q (q (w 0x32b45fc850b06ee 0xf0c26189fe8647 0x142c2848bcd08d2 0x2fe41fe898086ef) (w 0x19bc191805f06ee 0x4405f865f0cba 0x48c0938c190647 0x1c9c0aa837781fa)) (q (w 0x40439341558202 0x2f1c0688ac487fb 0x151601d83cb0a8a 0x2f842a2881b0ead) (w 0x223a2a2c0fd08d2 0x17e412982c714da 0x1fb61738b3c8cdf 0x116e2e7845b0a8d)))) (q (q (q (w 0x49c21580d10cd9 0x11a41a684650246 0x10a406889fe8857 0x11965e684650246) (w 0x1a8a41ac45f0ea5 0x7fc2c586b31786 0x2f3441a83f10eae 0x7fe56981550a16)) (q (w 0x26060808b9d0ea2 0x1f424ffc1550e85 0xd423247d18ff2 0x10ac093846907e6) (w 0x15c5d343f38a16 0x33469281290812 0xd419144098696 0xc8e093812308d2))) (q (q (w 0x1f441f980f70811 0xfce1fe850b179a 0x2d7413486b705bd 0x33469f85b10442) (w 0xfcc2858711056a 0xb7e1fe87f908c6 0x225c36689e51911 0xfce6798bcd1a4a)) (q (w 0x1d444c082df0e81 0x166a16fc101173a 0x102642c8bc305aa 0x2ab400986e51a01) (w 0x334091812908c2 0x138c5fc83990d2a 0x1196472842b89be 0x10aa372c9bf05bd))))) (q (q (q (w 0xff416f81550996 0x25c00989f48857 0x2cec0fd824b01f6 0x9b413481230252) (w 0x1c4415a80cd16ba 0xff4372842b0a1a 0x5541fe82df08ca 0x4045ce87510e82)) (q (w 0xff464a8322812f 0x25b441189788203 0xc8c07981010bf2 0xfca080c3fd012e) (w 0x2f340aa877d128a 0xb7e1fe810103fe 0x2d74215c2cb0df9 0x268c0e344658556))) (q (q (w 0x187c02886570b86 0x38c0c4896f0252 0x119442588cf017a 0xbbc27f86011596) (w 0xbc4302820488cb 0x284c49388491786 0x1df416f8cf30b16 0xc8c25f80f308ca)) (w 0x7fc2858509179a 0x25c1fe81550202 0x203 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,712789),(4,8412688192242479177875),(14,62871669684270893737582734),(16,11812520069),(35,13825794191),(39,66527433515093),(56,9799082121),(59,1040430480170344473),(61,7969898751338826875025),(69,539804728798110070748749037703),(71,1013428127551529110),(75,64381941267338275018432544),(84,29139474219027),(86,391830761445163027),(88,108312298430598),(92,100067639189659),(93,968373436022988947),(97,1035953272043544681),(119,954863736451145863),(127,75264155684703896891482263),(128,527399030579002031065390571552),(129,40047638423658798844586029649555284000),(130,84023517582450822507331602),(141,8523409189080039948375),(154,8301940144665598804116),(159,76775866424604137023193254),(163,8412674663848256241728),(170,7858857968136295735351),(203,1062975419295572101),(220,74357461319995124302078087),(222,1035927980860309638),(230,30225543832836830037950470),(231,4648867771589467684908),(241,1843264),(247,99517749108884),(249,1080994217999302821),(256,30239925592079),(261,311980235037594166445973274646),(265,224851335888900),(267,1843320),(274,596756317797976038262669115456),(296,74357461319975881103687815),(302,1121527164602982497),(303,15369412744),(306,8486529178192438960152),(323,104465886920854),(327,1107989974220185750),(330,33539064520742),(331,441397847553171511),(339,16711868629),(349,125907034923189),(350,1581168),(352,1107991623890297013),(354,1148544913740611756),(366,4648867771589669011500),(369,125908243030217),(370,106115690905654),(371,140200551833772),(372,1031423832416747653),(373,76775866208404963610247316),(380,1085468127524077704),(384,127006546518197),(387,75566719190011379015188652),(395,88255274563518880117104644),(397,1071983717189468310),(400,10810242428942808555524),(401,3579091736495529336854),(407,1031444175731146949),(412,68917073712245916495683737),(415,72543998745044589564788808),(419,1121523315171057814),(424,12027664488512367419431),(425,38387527280333984679600183),(428,1040445326866546833),(429,65289669037080275546341511),(434,8191327264457945718919),(435,1080990367828877417),(438,1035941177416278183),(440,1080990369707925609),(441,2576143347552223279466818176286745),(443,436896996301996057),(444,140203236188332),(451,68916741666351189388239046),(460,224306412503116),(467,572019281996046430),(473,4169419074803425943564),(474,131406270963909),(477,972894631594926228),(486,572019280922140745),(488,968384434159108228),(489,1031445275377049801),(505,2576143347552481574416247561650201),(510,7858857968136295735320),(513,4169459613796873543697),(516,7423676385560176383654369461649473),(517,4685981960860726591535),(521,123709689569481),(527,594278926672802243065335120008),(529,67294236325151776657194310137004228614),(533,851280947034898495),(535,14351972260597132320786),(542,76775645023125260790448278),(549,1031448574046150837),(554,75868618608025309768155284),(557,4058752127208572772435),(559,1974336),(563,8522967772538641768473),(571,999917878962077846),(574,1121500773102297238),(585,136905708200089),(591,8301940157310452310151),(592,136904701452441),(595,16174030881),(599,9372026980363983642807),(603,72543998474775830733439028),(608,72846304058985436283084932),(632,4649007398023202455628),(652,213861857525859),(656,4501496501875354517541),(663,8892371085554993012884),(671,810731505945059460),(672,8855473082259047522356),(673,46733606707253),(674,628901952923791881673120210969),(679,391851654179504153),(683,130857387475110),(685,125906229338259),(686,106115557154983),(689,495452590638293065),(704,132506520928429),(714,572024229798355023),(718,38085258954455229361668140),(720,9076883578784056729766),(722,131949516365927),(723,7969817682696907849860),(738,1031441426616492185),(748,124807321936022),(758,1148554809681158351),(777,9076816018191838306482),(778,900799097895395409),(780,14905541204448148553760),(787,9372053975570247237780),(812,213856219611140),(813,53332018872340),(814,216055242866692),(815,218254266122244),(816,508960090381090833),(817,213858904293420),(818,222652312633348),(819,3318039),(820,81919790981188),(821,3984965149814021595204),(822,2656412220204165152772),(823,140200417616053),(824,3318025),(825,3350793),(826,3318029),(827,3186959),(828,3318031),(830,3252503),(831,117110941622324),(832,9371635122109512581172),(833,3350807),(834,172879561192054989791806948017150387027993),(836,3219749),(837,3252517),(839,3350821),(840,3186983),(842,3252519),(843,3285287),(845,3350823),(846,216057927548972),(847,213861052039244),(848,217707194990636),(849,216060075294796),(850,222105241501740),(851,224854020571180),(855,4888627755401019705454933226094647),(856,7859213779443214975028),(858,117108257234996),(859,3350847),(860,609121813218970453612662358036),(861,14315123807345938309124),(862,257522661221307970811783741456),(863,4685909895568966672416),(865,3187015),(867,252568181091784311385539313736),(868,3318087),(870,222657145061452),(871,14942268070955837972498),(872,217709342736460),(873,14757823148216879308818),(874,15052948535398095282194),(875,224307217989731),(876,1040453574143418569),(879,216060880781411),(880,3187055),(881,3318111),(883,191870819483724),(887,1013427027636813958),(888,18135842856281024290144260),(890,8892362091551219982469),(891,1040455772025577638),(892,127008761233591),(896,9372026958920956649616),(897,8449509605200183754806),(898,132504037081152),(899,1040456871738507399),(902,125906229297299),(903,1148518522240204950),(908,959377231816605729),(912,69825297104947),(916,12885696545),(943,35738289086496),(944,14905541230836763238432),(945,34155475169369098644021280),(974,977347095474798616),(1001,8855473083358559150134),(1002,16174268512),(1003,69825297276990),(1004,382838957232504857),(1005,382838957366747161),(1006,9408879927867479834831),(1007,382835107532316694),(1008,3689546993467687747588),(1009,130857387319462),(1010,391843407708028953),(1011,572024230469492798),(1012,72544293892951421138469045),(1013,67624126308374),(1014,9408879909723054637222),(1015,34088551882774),(1016,15369781421),(1017,99516071190662),(1018,968391031363379333),(1019,32989040255001),(1021,495453140528439366),(1022,8006751685094735937600),(1023,8117540287063797440665),(1024,16711139392),(1025,192970331111500),(1026,7969862718693315772512),(1027,977365238222078024),(1028,7969682573058013659200),(1029,594281041038252138348533178433),(1030,64987179143083960426365063),(1031,3837377677628765970468),(1032,8006751703236677795904),(1033,1040457422434017463),(1034,68311392817365298662866998),(1035,9076838540038265970854),(1036,8523364151435908554902),(1037,572017632124526614),(1038,2292135137996567806704209902288928),(1039,8117540287063797637321),(1040,14905478154053499658272),(1042,2361467000100808409132),(1043,132504641388689),(1044,32989308690452),(1045,103366241140884),(1046,127008962519221),(1047,30240126828564),(1048,7379386762146062336052),(1049,16711876791),(1050,917568),(1051,3320765255823988736044),(1052,118209782366343),(1053,117110606307475),(1054,117110136283270),(1055,990910129817165977),(1056,279807395796866154161437769772),(1057,572008835561603134),(1058,104465886814343),(1059,1107989974219931795),(1060,572019281996005438),(1061,103366375415956),(1062,972890232944377992),(1063,105015844151461),(1064,8855464059666629992472),(1065,132502896541832),(1066,130857387475127),(1067,508963937866588197),(1068,69825498669118),(1069,116010759012502),(1070,999920078253867162),(1071,1148518522441482390),(1072,46733808001044),(1073,127007083331719),(1074,8523287566048020906046),(1075,787363113913812902760973451300),(1076,4685909891719199383574),(1077,968358042658717828),(1078,968374537145335958),(1079,35735805804564),(1080,100615582834820),(1081,572010484829126688),(1082,1085473625350406279),(1083,69822218338743175975985174),(1084,328780366661976069),(1085,972891882211803145),(1086,571992890495352870),(1087,1031448573777617060),(1088,136905708183753),(1089,45633759518740),(1090,572008834085085206),(1091,46733271146546),(1092,16711999704),(1093,4685981958111746515017),(1094,15906218120),(1095,12685058222),(1096,32989040255012),(1097,2292184664968347499241939795312684),(1098,125906363785364),(1100,14905478154053029838880),(1101,571992890495336480),(1102,9187509997281268531381),(1103,382835108740366361),(1104,9076816013241284395155),(1105,391858252256043033),(1106,468430989786751023),(1107,34088551882790),(1108,100617327853740),(1109,96218408689800),(1110,571992890495377446),(1111,10268852361),(1112,53332018872373),(1113,8412616123095850721344),(1114,4685909894469454929945),(1115,508960090381426720),(1116,30240126844950),(1117,4685909891719534927897),(1118,508960090515578897),(1119,454914145604223049),(1120,2140029502323630850052),(1121,414377898519330836),(1122,1031448573777313925),(1123,105015844151468),(1124,83015275585556),(1125,4685981958111276572727),(1126,8523413693230766022790),(1127,103366375415972),(1128,127006076666023),(1129,382836208453320729),(1130,869299194304921745),(1131,8449626715836416032917),(1132,125909248548901),(1133,1736791),(1134,32989040254996),(1135,454914145604149268),(1136,14832804046),(1137,554002134774620228),(1138,62128917159968),(1139,53332622876704),(1140,53332622934041),(1141,4169401060404647960601),(1142,4169419070955336572998),(1143,2039934),(1144,53332018757652),(1145,136905707692116),(1146,508960089911664672),(1147,1040432127760146519),(1148,436884902009765905),(1149,238708374114467845),(1150,968391031027835033),(1151,74355690162263947768700948),(1152,1040437078246555702),(1153,72543961342588656793755713),(1154,50176472338830250758840340),(1155,62870046267194771252543621),(1156,1121513417351659673),(1157,136904701567129),(1158,999917329071923353),(1159,84122438541446),(1160,8301994210402994749593),(1161,131947905556553),(1162,131954817900625),(1163,508960090515800137),(1164,139644487065687),(1165,972895731307806868),(1166,1076486768202145926),(1167,69823731201487537983512728),(1168,495453140528291910),(1169,4058752127208035762198),(1170,954846694020915332),(1171,572024230469492830),(1172,139650863194285),(1173,1121523316177813670),(1174,117657945956485),(1175,14905541230836763295776),(1176,74357239914028594649227462),(1177,1040455223679312073),(1178,972895730301067411),(1179,3837377677628094578708),(1180,968374535333134468),(1181,8855337945131960279127),(1182,495453140528439334),(1183,1107994922022486151),(1184,1144046262788087982),(1185,38387490413869084560539692),(1187,1071983720276615343),(1188,972869339471618183),(1189,7969808689242353901701),(1190,38387564232378275183771710),(1191,609136323133165828765366542398),(1192,8522967767039607234585),(1193,972865490711134341),(1194,468430991934283783),(1195,463922444504735766),(1196,896273507364388902),(1197,1148544911525994674),(1198,463918595878494230),(1199,1108012517093875847),(1200,135802303979668),(1201,124807187701924),(1202,124806717800596),(1203,8302021240249378193558),(1204,9408852906269715513494),(1205,1108016912255041711),(1206,1107986125795221654),(1208,1040435979809628310),(1209,8523368653936024158343),(1210,55313890842610679671480414),(1211,4686017992406793510960),(1212,1148518522441531542),(1213,463926292795432998),(1214,1121500773102297223),(1215,1013428677710069908),(1217,1108016365720871110),(1218,279804977723820953424692953092),(1219,8855473082259450224692),(1220,508960090381426753),(1221,508942496181780497),(1222,824242854582960260),(1223,99517748904069),(1224,100617461858437),(1225,8855464075059792781364),(1226,9372026978707803414633),(1227,8855464076159304409142),(1228,9371972920119112179817),(1229,125357748330601),(1230,1026930674324349033),(1231,8412616117600708796470),(1232,222105711386670),(1233,100616522317956),(1234,34155733477830425617817632),(1235,15369412761),(1236,98410451886102),(1237,7047444454062500708488),(1238,103366241173637),(1239,3136320334185749331972),(1240,53332018757657),(1241,4169432588350818648072),(1242,9076838540037728813191),(1243,1787959290313760772),(1244,1837530776884428881),(1245,4169459613798752714829),(1246,9261373529272213880982),(1248,212944427136656475319624056836),(1249,3173083187703512612868),(1250,4021840617514677665836),(1251,47832917008403),(1252,34088551653395),(1253,53332421550148),(1254,69825498669088),(1255,11006173193),(1256,1148540514956067020),(1257,45633893752854),(1258,959382183109795993),(1259,222652782518278),(1260,572019281996062790),(1261,69822679752751),(1262,508960089911697440),(1263,990910129817329812),(1264,118209782145156),(1265,69827176046639),(1266,69825296998447),(1267,25390246441303524050518020),(1268,131404324577447),(1269,167681563672652),(1270,30239858483222),(1271,468430992672219143),(1272,468430992873758767),(1273,106115154485396),(1275,14610393316863263711264),(1276,127008962683013),(1277,100063074844726),(1278,468429892825489444),(1279,7859132697059884015703),(1280,787368252881775604444546121774),(1281,69825297129531),(1282,140203839586368),(1283,17113677888),(1284,139650929770608),(1287,1071983720276877513),(1288,103908211408928),(1290,887312492832915590),(1291,414377896640176147),(1292,1040449725718405270),(1293,968378385771700374),(1294,74357129229057801099329671),(1295,972895727079120967),(1296,69826370846779),(1297,972888033719287889),(1298,1085494518957400239),(1299,7969961829224622252167),(1300,50583642480708),(1301,549710667369743584149977751590),(1302,8523368657784785150088),(1303,68916741670855888258367620),(1304,1108018014988058799),(1305,609133602681357536392912240786),(1306,887284450118410310),(1307,1824027674583752780),(1308,1783495277937418316),(1309,1121517267924459668),(1310,7423673909982550660257605573017646),(1311,121502545199136),(1312,9076798001593969074199),(1313,8523395679381877997718),(1314,981902929958609095),(1315,3984965149814424215629),(1316,564565947730730927420475506820),(1317,68916741666347340694356100),(1318,8892303531561723240583),(1319,972891882211819653),(1320,126452360945775),(1321,8191327264457543311495),(1322,8523395679932774531204),(1323,1144046262788169902),(1324,3837359659931050475552),(1325,391853301903335431),(1326,1067478469435760772),(1328,130857387352164),(1329,463906499438460975),(1330,463901001544548359),(1331,2089231806845254059076751080964100),(1332,468430992672694351),(1335,1148538315999994054),(1336,88255422209552704338296836),(1337,1013431426489106636),(1338,436900845800652817),(1339,436900845800595473),(1340,88859811269309688327757847),(1341,53332622876737),(1342,571992890830938144),(1343,104465885880343),(1344,7969898762884168753285),(1345,1013428677709955220),(1346,3837377677628094857224),(1347,4990042282926429514369593045598345),(1348,74356907723996135383269511),(1349,74357129233564152391721113),(1350,508960090515644448),(1351,7969961822626344386713),(1352,905307647540011140),(1353,1035950523265114246),(1354,4990042280206309504225034221305990),(1355,609136020532996765652469596294),(1356,75264118746180302954217619),(1358,972865490711117959),(1359,136902620463176),(1360,222105442885678),(1361,1085493419445756077),(1362,129757876101284),(1363,129757876101316),(1364,9076770979996407218326),(1365,572019281391935567),(1367,314470623664994976677317165132),(1368,16711868617),(1369,3837377684775725768740),(1370,8449622216635707965641),(1371,508966138433806372),(1372,52232909922324),(1373,9224480049372071608498),(1374,990910679573217413),(1375,29139205824534),(1376,53329870921750),(1377,436884899660742676),(1378,3763527634444456501268),(1379,8302025742199402438809),(1380,1148544913740783817),(1381,117110270763141),(1382,8302025743298712903840),(1383,1071983720075550921),(1384,8523368657784919343254),(1386,8892362086604223357076),(1387,3689610048812018343940),(1388,1040457422299799716),(1389,9076770979996205965462),(1391,9076798002144061571207),(1392,1080994217999245484),(1393,132506520928420),(1394,9076770979996205637767),(1395,328780366661992465),(1396,117110941851801),(1397,35737685082132),(1398,118211795853513),(1399,508960090515251217),(1400,1112515016337727652),(1401,1130525566757953671),(1402,35738289143833),(1403,8449622216635707891860),(1404,1031441426146336915),(1405,127008962584709),(1406,571992890830938160),(1407,972891882211819673),(1408,571992890495352854),(1409,571992890495377430),(1410,4685864843627626668057),(1411,1040449724912705683),(1412,129757741613093),(1413,53330676531260),(1414,67405584369311056089612424),(1415,391848905400328212),(1416,9076798003793396162710),(1417,9076784491345178968159),(1418,55528894382085),(1419,8892344072204908527752),(1420,127005875273864),(1422,7932955736241568268438),(1424,1013428677710069956),(1425,127005875388566),(1426,13745237663752),(1427,8117540287063797211283),(1428,7969961814377993674887),(1429,1144037465621381325),(1430,136903493345433),(1431,120411020501188),(1432,68916741666347340694462600),(1433,968384431541919894),(1434,423386197419933718),(1435,1144046262788145329),(1436,9113723013288842141860),(1437,292763115857379348),(1438,1040435979809603750),(1439,8522967772538641825847),(1440,1148548762367180998),(1441,423386197420032007),(1442,38386715538020300621275180),(1443,8855450553817697361982),(1444,127008962560183),(1445,79171347292193),(1446,83569393803297),(1447,88515048620092),(1448,1080990362527146057),(1449,959377232287178900),(1450,4464621033075992297545),(1451,8302034750497363517593),(1452,8302007727800893153481),(1453,123709488275589),(1454,436884902144081945),(1455,9076883578783452962991),(1456,508962288800735305),(1457,4169459613797410512944),(1459,65289927183388373549236359),(1460,1013428127954018457),(1461,116010624778388),(1462,125909249466541),(1463,1031442526463664276),(1465,9223881000793783410705),(1466,3209981184398831304711),(1467,720660063086346375),(1468,8522967772538641850423),(1469,1107991623487594662),(1470,136901411995702),(1471,896286151345365074),(1472,572024227046481959),(1473,114905475432480),(1474,122609573044256),(1475,972865490711117957),(1476,71335072983978957992427717),(1477,123709488275604),(1479,9224493560170953719986),(1480,16949421652080503482157988586641833988),(1481,454892702778163205),(1482,463918595274121235),(1483,84122438541444),(1484,4058752127208774099017),(1485,53332018855968),(1486,127005673848919),(1487,1148542163887775922),(1488,1324087980348203017),(1489,100616321048711),(1490,116560313360519),(1492,4649011904371877331020),(1493,968391028141875336),(1494,7969961813278951940243),(1495,9664471073),(1496,139652338819167),(1497,1080989268317249641),(1498,1080917243191697440),(1499,1080973868241920017),(1500,53332421533776),(1501,508963937866604583),(1502,279807698175908521207222878284),(1503,972894630923640979),(1504,999917878961823879),(1505,69826371084375),(1506,572017629976780822),(1508,38386900045993434027507756),(1509,382838957635182617),(1510,53332622811168),(1511,100617126355079),(1512,136903425654868),(1514,3763342978061292322820),(1515,8486529194685113376822),(1516,279805884713302022934367354884),(1517,8191327264456335212694),(1518,972865490711134353),(1519,2140065532221906542598),(1521,136903627710647),(1522,4169459613798484222000),(1523,972865490711134343),(1524,7969817686545534173316),(1525,999917878961954963),(1526,968389931113570457),(1527,30225359338372845508116486),(1528,508966138500735024),(1530,132506655170724),(1531,1108012517094514823),(1534,140200014872726),(1536,46733606690866),(1537,27203967239142594794635270),(1538,990909029500002437),(1539,1022421581635739802),(1540,69820151992636554038665266),(1541,9076870067985174806711),(1542,130857387729079),(1543,4685981960860726730799),(1544,9076766458802244731033),(1546,382835107062530056),(1549,959350843269857414),(1550,121502545084448),(1551,959350843269759108),(1553,7969961814378463568008),(1554,4685909891719199383577),(1555,28715308994614063085436932),(1556,8892290010866095693960),(1557,391851654649405465),(1558,69826370822199),(1559,382843355815747604),(1560,1107989974220185766),(1561,328776518169952263),(1562,968378385771577497),(1563,4685936917166730846270),(1564,127005875183763),(1565,436884902143983641),(1566,135802303979684),(1567,4685981954812271992864),(1568,382843355748802585),(1569,34156176249234388490338350),(1570,7969714099905612619911),(1571,454910297112125460),(1572,17114986961677228093904426061900455940),(1573,17531453733450004876681220),(1575,25993897608793307228454916),(1576,3837359658831538552840),(1577,227806962269821385764635721732),(1578,117108257235078),(1580,508942496182009901),(1581,4169459613797343174701),(1582,508967238012370989),(1583,8855256872089779871764),(1584,436895898468458528),(1585,3763397025106856566790),(1586,436896996302168089),(1587,468426593351049284),(1588,1819524072808636460),(1589,77077839584549018143350918),(1590,8707894637619850805385),(1591,8855450553817697361973),(1593,554003234286264358),(1594,4685981958661636603942),(1595,7969952790685863182469),(1596,968384431072133268),(1597,4169432579004164341805),(1598,53332018733109),(1599,91813382119477),(1600,14647097629632178044934),(1601,135805055565988),(1602,508963938873499696),(1603,508942496181723153),(1605,4169432591651232735311),(1606,441403896880578610),(1607,140203236188310),(1608,9076694401208206639236),(1609,81917643251765),(1610,100061396803607),(1612,12953559092),(1613,572024230267854903),(1614,8523413694880100573360),(1615,103366241173677),(1616,436884901539815446),(1617,4685936904520669257750),(1618,508960088569397265),(1619,132506520928437),(1620,88255274473445787856699396),(1621,2400521),(1622,53331481927712),(1623,9076838540037124972679),(1624,106115691372716),(1625,9076667379610442629270),(1627,110621398472192531379150926),(1628,508966138500735047),(1629,1819489987813892140),(1630,270245116042616837),(1631,572019281391763503),(1632,2039904),(1633,4169432577355702386756),(1634,1639370194458222636),(1635,132506520682660),(1636,55313042229327946379411543),(1637,16174022720),(1638,1010193228048634083570570797104),(1639,4021840617514677608492),(1640,139650929770592),(1641,279794096063130213722599251974),(1643,13490077833),(1644,572024230469156911),(1645,51131653275669),(1646,14905478154053365456928),(1647,9076622340864584360083),(1648,2039872),(1649,4169459613796068098093),(1650,3874271165776117669908),(1651,1080947480969519125),(1652,127008962543797),(1653,4685981958111276752969),(1654,1040442028197036164),(1655,1031448572972146821),(1656,8449599694789079015577),(1657,572010484829118496),(1658,14499433609450484047918),(1659,1040435980078080166),(1660,125905893957768),(1662,106115355689096),(1663,103366240927798),(1665,247607655189311302961954177030),(1666,131956697145449),(1667,1819489987679658030),(1668,972888033719779481),(1669,1085468127658147976),(1670,16174760113),(1671,8855464099249048592480),(1672,125906699346101),(1674,846776247694598291),(1675,132506655170741),(1676,12148129940),(1677,127005875413015),(1679,9371981942711529709673),(1680,127006882062436),(1682,53332421566496),(1683,51130982113313),(1684,127005875413142),(1685,508942495712141344),(1686,127006882062486),(1687,508942495577800721),(1688,1324114369768120326),(1690,972888033719779463),(1691,127006345191602),(1692,83023128215684),(1693,1581152),(1694,6161784539901053427806),(1695,1837530776884461600),(1696,572019281995980887),(1697,792729752691744903)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711343,get4 s2711343 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711343 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f40c488c90e1d 0x94c337884b119e 0xff404b89ff03ff 0x40622c81011762) (w 0x33cc692868507e5 0x1e3a102cbcd0a16 0x6243f642df90ee 0x191446787891202)) (q (w 0x1d42178c2530cde 0x3cc16f43f38202 0xfcc69481b30602 0x25c080815505e2) (w 0x34a4079832282ab 0x8143e642df8f92 0x190419180f31a52 0x7fc32b420585be))) (q (q (w 0x55417782050b5e 0x4041fe84ff0c02 0x2ec2080c09713fe 0x11644ff810103fe) (w 0xff40b0809707fa 0x25c2b28a06812f 0x25c2b28a088203 0xdc45c1833e82ab)) (q (w 0x15a42b2853d0e76 0x105459783a083ff 0x1dfc1128329081e 0x194439688110f0e) (w 0x15a42b0800503fe 0x4040aa4205812e 0x404382878a8203 0x25c2b2820509ca)))) (q (q (q (w 0x5565ce87388203 0x2be41948ced0719 0x8164fc849b00fe 0x15c42b5874f0e8e) (w 0x8143b64225812e 0x8943a842df932e 0x8960808155057a 0x15c43c382050efd)) (q (w 0x40c3c342f18ad6 0x40e27280970ade 0x1c241c78cb716fd 0x20443bf842300fe) (w 0x14245e683eb0206 0x139435f8b430a16 0xbc43c586410f1e 0x1d6c3c4876b048e))) (q (q (w 0x140808155044a 0x151459a4101812e 0x40e07e80970ad2 0x89627286bf06e5) (w 0x15043e984e50205 0x25c2b286510f9e 0x1914080811d00ee 0x1d940668ac48207)) (q (w 0x47403b81030eee 0x1d3a080c7450202 0x19043a941038ac2 0xdce04b8565067f) (w 0x138c26f83a31039 0x2cbc1ea850b0742 0xca469583eb071a 0x1f2424d807f0b8a))))) (q (q (q (q (w 0x1ddc3b2837106ce 0x2c9a1d1c101012e 0xe3c1b0800d086a 0x15c43b643f3980a) (w 0x341404b43fd8ef2 0x11962b88746882b 0x10541028753012e 0x8142b8875c882b)) (q (w 0xe8a26fc9930ece 0xdcc0aa8641082a 0x347c1a98bd686e7 0x10562b485650a7a) (w 0xfac2e286af0ed9 0x324c56a45418a16 0x1df43cf849b056a 0x40420a854109ca))) (q (q (w 0x1da22a0c0970ad2 0x4042a0875906a6 0x150604b85690aca 0x151639583530e7d) (w 0x15043e784e503fd 0x25c2b285690a8a 0xd4a0ffc3730202 0x1ddc3e680c306de)) (q (w 0x91c60487568a83 0xfac25f83f28a8b 0x126c03f850b0a12 0x15143be899f09ca) (w 0x5541b980970a82 0x210a1f9c10103fe 0xd4c169850b06ea 0xd4e3bb87cd09ca)))) (q (q (q (w 0x150612382b504cd 0x2f341ba8aaf08c5 0x1db42728cf30a16 0x2a940bf85410efa) (w 0xfcc2be8353040a 0x5541b98101012e 0x1d921bac5af03fe 0xdd43ac876916f2)) (q (w 0xdd60ff83730202 0xb7a1f9c80b0f9d 0x25c1f985710a8a 0xdd41d183730202) (w 0xe8c26f81ff02aa 0x25c0ff815506ea 0x1f94112877c82ab 0x25c2b485af02aa))) (q (q (w 0x30943b441ff8c82 0x40432081ff0eb2 0x2e4414141ff82aa 0x1fbc06880c105a2) (w 0x1d9407e8247158a 0x3f465042258eee 0x15940ff87670ef2 0x55408e8077044a)) (q (w 0x1cda080c0970202 0xb0c4b14147828e 0x269c0c88ca70e5a 0xca46634147828e) (w 0x269c0c8872f02ab 0x25c2b485610e9e 0x896328878683ff 0xca416fc6510efd)))))) (q (q (q (q (q (w 0x15841128191198e 0x1e7a112c0970ad2 0x644663832910d2 0x25c2b480fd082a) (w 0x40432081ff044a 0x1db40c8815483ff 0x14f42b481ff17ae 0x1e220aac101012e)) (q (w 0x1cba0ffc73915d2 0x3a429742258d62 0x7fc112872706e7 0x98404b81470ade) (w 0x1e3a0a3c1550202 0x8963a884670ca2 0x51c11286510ed5 0xd4a0a3c1550c82))) (q (q (w 0x2de44cc42258b5e 0xdcc5bc873e86a7 0x89468b809706a6 0x55408080970c82) (w 0xdcc4cf4147828e 0x51c3958777134e 0x51e0aa8101012e 0x51e0a383770e85)) (q (w 0x1c2465b84090d8d 0x142c5e680fb0846 0x13942b788b50646 0x258c43f415599e6) (w 0x1e2c112c1910586 0x14f42b2837106ce 0xbc6178878a8587 0x20b4428432395d2)))) (q (q (q (w 0xb0c0ff83230e5a 0xdc4112836683ff 0x2812112c2c30f12 0x19143c342c38ad6) (w 0x119c4ca42c38586 0x25c0ff82250586 0xb0e416878a83ff 0xb0c2b8882d0efd)) (q (w 0x896112819115b2 0x25c11281ff132d 0x5f20ffc1470202 0x34640d781c70462) (w 0x8c6074807f16a6 0x2ecc118837710a1 0xbbc04b84ff06e2 0x1ce42b2873a8587))) (q (q (w 0x1d442d280968647 0x156c5cb825e86a7 0x1cba1bac73b06e7 0xdce1ba857106e6) (w 0xafc12a87e90bd5 0xdde30585f5058a 0xddc3cf43a38f9e 0xdcc23383a30ae2)) (q (w 0x27e456c8b6d0a6e 0x6441a98ce90a36 0x1db2161c0970586 0x265c67485710652) (w 0x7fc16187d30ef2 0x40604b8101028e 0x4020a3c6510e59 0xb8c4ea41ff894e))))) (q (q (q (q (w 0x2cbc1c683d50742 0xca424d807f0b8a 0xb0c0b083228587 0x40404b837106ce) (w 0x7fc68242e383fe 0x11943a943a3812e 0x2e74204c20507e7 0x25c17183a3044a)) (q (w 0xb0c191422583fe 0x3412171c37106ce 0x8940b682e30812 0xc8e04b81ff0202) (w 0x6444fc8ad906e5 0xb8c1918b9d10a2 0x4040ff822502da 0x13045ce4101812e))) (q (q (w 0x66a0ffc9f91a2e 0x345e78ba30476 0x12fc60285a701c2 0x190468f84e50a12) (w 0x30c38c807f0936 0x30a40808279012e 0x25c061810100fe 0x8ee06688fe844b)) (q (w 0x347c3a7856102a9 0x894132816d0c82 0x55622f85af012e 0x8963e685690f3d) (w 0x9963b285690eb9 0x171c0ed858910cd 0x8744f28c690d6e 0xbdc1cc86cd07d6)))) (q (q (q (w 0x33cc2858bcd05fa 0x13940b382b51a4a 0x1ce42b4872e8647 0x190419182248747) (w 0x15f422f809704ca 0xad4136422582aa 0x99639f8769019a 0x5fc13283230e81)) (q (w 0xca41618cc70c82 0x5542be845f044a 0x34340d581c0844b 0x64468882bf111e) (w 0x5560808155044a 0x2d4a112c8f71331 0x209c00680e702fa 0x2e7461c82250e0e))) (q (q (w 0x117c177809709fe 0x4040aa86410366 0x99661c898c844b 0xfc2ab85c1038d) (w 0x6cc694800d0096 0x2b2c2548bbf0647 0x28c41c184528813 0x38c6858d1916be)) (q (w 0x2b2c2fe8323086a 0x2b2c69482650812 0x13fc3008459044a 0x5540ff810102aa) (w 0x1f820aac10108b2 0x2cec136824b01f6 0xad406682690246 0x89665e812883ff))))))) (q (q (q (q (q (q (w 0x7fe15a80cd03fe 0x33da132c15506a5 0x1fc170ccfd05c2 0x2ecc0d9885105e2) (w 0x1e2c2b5878685e3 0x47403b83010647 0x25c132810105e2 0x23dc4ca42f182aa)) (q (w 0x2c64006818b06f2 0x30e4118807f0e0e 0x2ecc132810109fe 0xbc41778155012e) (w 0x704106888e8463 0x16d43a94301919e 0xde44ca887305f6 0x2cf416583010312))) (q (q (w 0x2e74428825302da 0x55404b82f10462 0x25e08082650366 0x2e72118c2e7095d) (w 0x81656c82050322 0x34a45ce82311089 0x1fc4102836b0096 0x30345a4851b07be)) (q (w 0x4040aa8265012e 0x321c203409788b2 0x1b343518c690db6 0x16e42dd85770aea) (w 0x556340873e8203 0x193c118c0970e99 0xbc60f1823084cb 0x30dc311845d0ba9)))) (q (q (q (w 0x2572180c5170ac6 0x9ec180435393a6 0x1af213dc97b06a6 0x2f121c1c2290b62) (w 0x2d845d4440988c2 0x9f44ab895d0852 0x1f3c3cf8c8b12f6 0xe0c17a441585a6)) (q (w 0x1f3c3cf8563056a 0x276423088488707 0xe0c180879b0847 0x91c04b84150502) (w 0x2f42118c5e8603 0xb4c58180f3026a 0x9e463783010eae 0x28d409c41358c9e))) (q (q (w 0xd141a98a8301e6 0x125c002879f02aa 0x276420488488603 0x9ec3cd858b06a7) (w 0x9ee04b84150602 0x1c92180c2d30ead 0x24440ad81731316 0xd4a1c1c7cf0ed2)) (q (w 0x24421a9c767130e 0xc041c18353168e 0x193c321813504f6 0x151a09ac23105e2) (w 0x1d3a13dc5c908c2 0x2e5a09ac727026a 0xc064a9813b01c2 0xd4e11886430ead))))) (q (q (q (q (w 0x127a1c1c1db12ed 0x3a4006874118de 0x1fc60285a701c2 0x135c24b87431276) (w 0x89c4bb44098e9e 0x2f0c1a68bdf1886 0x162c4ec8c8b127a 0x1c9a20ac2d5059e)) (q (w 0x4d413283530812 0xdc209ac23105e2 0x4d611881350c9e 0x3f41698ca31855) (w 0x21bc4eb88988813 0x10543a9442382be 0x27c466944158812 0x24f4510834d0202))) (q (q (w 0x322c4ec888b1786 0x25c20a87530b16 0x57c0ff41018812 0x3ec1a6892283ff) (w 0xd4c080874e869b 0xbc409a826506e2 0x18b42e48b988203 0xc4c33241358b16)) (q (w 0xfac6838bc906f6 0xd1461b84dd0a26 0x271c4aa824714c6 0x212220ac2b305a6) (w 0x1e6c2c587e704f6 0x31bc68181cd082a 0x2c0c1238955138e 0x89c2dd41cd85a6)))) (q (q (q (w 0xdc2898bdf07d6 0x33ac491854d09ba 0xb5416787790b16 0x29fc2a6427b868a) (w 0x9ec3a9858b1246 0x1d1c1658497068a 0x2574079813a84f7 0x1441868b210842)) (q (w 0x144c1f5837f06f6 0x135c1a28c3709ba 0x31bc13d8747092e 0xb0c24b84d7039a) (w 0x193c17883530a3e 0x25da0e6c1010462 0x1a4c11386a30af2 0xdc0d2c1a517be))) (q (q (w 0xd141e689230a9a 0xb54167858b1786 0x7360e6872684f7 0x193c3ca82c30e69) (w 0x2daa171c2e30ad2 0x5543b4897f0322 0x4d43a94415892e 0x2dac563445d85a6)) (q (w 0x117e3ae88310322 0x12dc09ac27b0269 0x190c20a845f08ba 0x73400282c305e2) (w 0x193c26b809705c6 0x21fa0e6c1010462 0x1c9a13dcab50bca 0x193c3a941cd839a)))))) (q (q (q (q (q (w 0x9ee0c8827a85c7 0x2e8220ac6430f9d 0xfe4376837f0d2e 0x10a42a58ba909de) (w 0xd144ab895d0b9e 0xc4c02c837c88bb 0x8844498c0e8627 0x147c0ff41cb8396)) (q (w 0xdf616a81a483ff 0x73417881ff0201 0x1bac189865c83ff 0x10a41e784ef1752) (w 0x2554451892308d2 0xc4e5ca834501fa 0x248c2c7858d08b9 0x10ac17b4429868a))) (q (q (w 0x57c64a8d110556 0x10543a0842901e6 0x8c432780970626 0x10560c887408627) (w 0x10a657b87030eb9 0xc4c3a0827b0e8d 0x21ba13dc23109ae 0x280c0d24313817a)) (q (w 0xd2c23081cb18ea 0xdf20d2c58b1786 0xe9c3f384eb059e 0x6942a685470b92) (w 0xd345e184290626 0x10243a9858b026a 0x135c28f81ff04f6 0xbc408082310c9e)))) (q (q (q (w 0x104c1c84135839a 0x2ad4597843519ae 0x4d41b384950652 0x40411884d70c9e) (w 0x5441d941018ea2 0x13a449786d102a6 0x1544c286650cbe 0x21bc0938011017e)) (q (w 0x2dd4211413582be 0xb3c15782f682a3 0x21f453c8280834b 0x40404b811a8397) (w 0x7cc13a40978462 0x6e4447411b8c3e 0x21e433241b98dde 0x6e408d41cd93ae))) (q (q (w 0x17a42f28433064a 0x25fc54185db0bc2 0x218a08dc49509ae 0xe3c321840d166e) (w 0xd840da806d0aae 0x46c07180eb001a 0x2d3a08dc4950c9e 0x341388a9d0556)) (q (w 0x2454185e90662 0x135c24b8ac70672 0x72e16981ca8373 0x25c11881b90e4d) (w 0x6e6178835305a6 0x6e40f9c0e90e4d 0x2a243a141b9812e 0x176c2f48331001a))))) (q (q (q (q (w 0x2b1c19c80091506 0x8c439384d7092e 0x25c0f981b9012e 0x3f40af81508373) (w 0x1c2c113859a82a3 0x1a4c34d8afd0d3a 0x80c13881a90556 0x13ac01d8245049a)) (q (w 0x30ac1428281178a 0x3f41a982d3110a 0xbc404b81010a7a 0x17f461841f38372) (w 0x7fc321877c83ff 0x9ee16382bf11a2 0x9ec167c2cb15e9 0x212c3be427b8556))) (q (q (w 0x73213dc27b0c86 0x24bc07d831381ee 0x1de41e6815f026a 0x7fa09ac76d0eea) (w 0xafc4688135059e 0x9ec67f82ab058e 0x25c118810103e6 0x7ce0dc82f104ca)) (q (w 0x190c4378d1b0ef9 0x7fe0d981fe84f7 0xb3e43783131341 0x3409a802f02be) (w 0xb2c16a81ff0eda 0x1db40e686a4826b 0x3dc15b82211a52 0xbdc17d80f301f6)))) (q (q (q (w 0x3de0af886f034a 0x2c3c13d81350ea6 0x7cc05e80e301d6 0x8c408082650372) (w 0x25c08d82f1012e 0x9d208dc2310202 0x26d209ac61f0a66 0x10cc006832f036a)) (q (w 0x25fc54185db086a 0x125c07489f90a36 0x69610781c281d3 0x23440eb895f0fc6) (w 0x177412b8255001a 0x25440a887ce8373 0x275a0a8c1f70e4e 0x57c482892f14b6))) (q (q (w 0x54439587790efa 0xaac15f888f11a2 0x5460c8851b0fe2 0x135c44a8455026a) (w 0x14dc1bb82f101d2 0x33a40dc82310c9e 0x27e43f880970322 0x4d6080811b0a36)) (q (w 0x185c0a885fd0bd5 0x1fc40c881b90a6e 0x1940e141518a36 0xbd40b1821d0e26) (w 0x330c5e4406585ee 0x6a4390828508c2 0xabc34e86930396 0xb4c6078065056e)))))))) (q (q (q (q (q (q (q (w 0x141b9837502aa 0x2c3c017819104c2 0x2f4674830d0a7a 0xb3c4824065836a) (w 0x1df40af80f705aa 0x3444032872b0ef2 0x3401781b502a2 0x4d405e80e3088e)) (q (w 0x1fc44fc864f06ee 0x64429b857319d2 0x8c404b80e90a36 0x1d1c17881010236) (w 0xbe080811b040a 0x1e243bf8ceb0f15 0xb5c317406589ca 0x44440c40978c12))) (q (q (w 0x13dc244847481d3 0x290c31d855681ef 0x46e1b682868203 0x18c209ac07518ed) (w 0xa1c5ed82cb09ba 0x55621c8a8682a3 0x320c8c59f1305 0x220c22041b9949e)) (q (w 0x7ce068865e8397 0x167c238893f06d5 0x7fe2aa8559051a 0xdfa102c0050e95) (w 0x313a118c1271482 0x9a40188059048e 0x1d22132c1230252 0x5a438a427b805e)))) (q (q (q (w 0x9ee002827a859f 0xe82178c35708e9 0x71a189c3d5076e 0xbc2198c0210102) (w 0x6e2178c4f50912 0x10341ab8a5317d6 0x61a19cc4f50912 0x259c1d0434d8572)) (q (w 0x3de2fb80f686a7 0x13f21b9c5d71379 0xdd623b847b0972 0xdde27385910c61) (w 0xdf62d183631681 0xe9e09380110245 0x195a046c3e50119 0xeea1dbc61f0c16))) (q (q (w 0x544d743cd8bd2 0x4a422284410062 0x27b417d43e58246 0x93401988c08813) (w 0xa0414283a7024e 0x11d2142c9c90812 0x1dba1d3c5dd0bd2 0x1e0a204c771000a)) (q (w 0x1bfc2bd440d809e 0xfec4dd44238d4e 0x10ae2728cea8853 0x243a22ac0af0231) (w 0x30e40d981c51746 0x1401787a288bb 0xb0464f8cb088bf 0x2742230ca1b04a6))))) (q (q (q (q (w 0x200c276446589f6 0x2434549847a88d3 0x121c21885ff0222 0x32406e89c0893f) (w 0x32464044a7848e 0x68c1a4854c8953 0x3242138440896f 0x1a74355822a8193)) (q (w 0x15241a885468973 0x1306019812486a3 0x137e2f8848b08e9 0x15642a982150b59) (w 0x13ae24c844e89d3 0x2b7a277c4f515bd 0x39c229452f89e6 0x300406d886081cf))) (q (q (w 0x1516407843e88a7 0x2620c8c3630321 0x14d21edc0a307b6 0x22a4659454b8afe) (w 0x7ce06081f28a9b 0x156e2fd83631261 0x49a230c5ff08c1 0x1fba2b0c05501f2)) (q (w 0xc0409b45638596 0x15e628d86f68603 0x6cc67e82591a6d 0x82e10582808aff) (w 0x39a2c7c4f31621 0x38c22840e78656 0x76c136459b886a 0x2cc00645a383ba)))) (q (q (q (w 0x11c421e40298052 0xa565ea8294887b 0xbea2d3c00701d9 0x17aa2d8c6310a06) (w 0x2bc05984790976 0x6462fd81908167 0x12ee02c80550cbd 0x16d6218848708e9)) (q (w 0xde22e1c5ff1515 0x5cc5ee45c783d2 0x188e2c5894c82e7 0x187a340c9ef14c9) (w 0x179456785e10b7e 0x178657d800c8b7f 0xd7428d82150ab1 0x8562d485ad0bf6))) (q (q (w 0x2f7a2d4c7eb1935 0x1d454846858076 0x1abe1cd8b2a80eb 0xbf2358c8e30c5d) (w 0xd41aa46b782da 0x2cca35ec37b0702 0xda456846bf821e 0x1b6e0b68a7c8d8f)) (q (w 0x17fc12d81130519 0x1bb626a83a08dcb 0x12f22d3c00b0b4d 0xbea058c44f0162) (w 0xa1436d86ef83ba 0x2b9a142c16d05a6 0x28e44fb46fd82d6 0x1c16042809c8e07)))))) (q (q (q (q (q (w 0x100a383c2190b59 0x146c3f844038ada 0xa740f588c68e13 0x20ba388c1bf0e17) (w 0x1c6647d80d10026 0x1cde2fe8361195d 0x6dc4a382190521 0xa7442547598bfa)) (q (w 0x1d6c05b89708eb7 0x2bc4b840b7816a 0x17ac15082a51096 0x94c28d85fd016e) (w 0x14dc0fa88ce816f 0x146c0db81d7032a 0x94c66f41b7816e 0x9d2150c5fd036e))) (q (q (w 0x7d60ca853703ea 0xa840fa896b03ad 0x17f405b81b70aaa 0xba205bc2530a36) (w 0x6de0cc8cef11ae 0x146c2fe81bb04a1 0x6dc05b800d04a6 0xe820dbc2530a36)) (q (w 0x17ac219832f0a96 0xdac0258291054a 0x2a8c0eb82530aa2 0x17f40db851b144a) (w 0x231400642518b3e 0x9461288b488543 0xa8600681990541 0x2dc28d85550376)))) (q (q (q (w 0x14e2152c5fd036e 0x17ac0ca81f5088e 0xa444a0863905ce 0x6ec37b804b0eb2) (w 0x2dc129851b0542 0x65615285fd036e 0x94439b8cef0019 0x2dc28d82a5032a)) (q (w 0x146c05b82a0832b 0x17f41b48cae836f 0x10dc30b85ea8377 0x235c19982750742) (w 0x340cc85390a6e 0x6dc05b82530bfa 0xd8c1ae851b0376 0x187a05bc1951692))) (q (q (w 0x1c3c175419589b2 0x14d20ccc25303de 0x96442741b7865e 0x126c09a41ef838e) (w 0x7d60668b24826b 0xa0a128c11f05ed 0x124a152c2811a62 0x12545ac42e98be2)) (q (w 0xcce21b852e85d7 0x2d9a21bc56f1509 0xc542a24447821a 0x2a606080a8892b) (w 0x7fa297c5fd1815 0x59c4d241ff8bfa 0xc9e19383908a8b 0x1d42081c1030ea1))))) (q (q (q (q (w 0x62c658454b8b4a 0x167e12d85e08aa3 0x20ba2d2ccb11a6d 0x143d245e181b6) (w 0xfde1fb8c608bd7 0x1e0a31cccb10511 0x3237bc781000a 0x146c40b4759821e)) (q (w 0x13dc56f475b8bf6 0xbc3d3475d8bee 0x17fc3bb4765800a 0x1da621185b68ecf) (w 0x75a3e8cab908d1 0x16062f382590b02 0x1d0222dc45b12b9 0x8a444d47d3931e))) (q (q (w 0x134455a47e182d2 0x32740ff44d18866 0x12bc2bf41ff8366 0x1f960c981c88aff) (w 0x32423f4c413149d 0x1fae12980e501be 0x110421284271805 0x94c43647ed888a)) (q (w 0x8b41bb85448ff3 0x275c354812900ae 0x276c4d086630cca 0x3e407a889b10b2) (w 0x1b6c14282af056e 0xb8202bc2d302da 0x5c403d422d8366 0xa16165884680f7)))) (q (q (q (w 0xade64784711691 0x146c2bf895f1199 0xda469642e18bfa 0x1b94010800d022a) (w 0x117208ac1b3047e 0x8c0cb4545831a 0x8e40f68c6d0102 0x6342a281c11632)) (q (w 0x6cc5a4804b06f2 0x4061ae8100831b 0x30ca0cbc3ed0a15 0x93c15241ed81f2) (w 0x16ec0ef84b8849f 0xf1c5a241df8b6e 0x23743eb862b0572 0x11142e58425074a))) (q (q (w 0x132428380db1162 0xf1e12b8d1486f3 0x26ac05083b90109 0x151a042c1d1046a) (w 0xaec3a040a18792 0xaee07a8a66846b 0xcce19984ef0741 0xa6a1dcc51b1545)) (q (w 0x936304824d05ae 0x2d1214dc02f0bd5 0x12ba1f6c7d71556 0x6cc59e8b23031a) (w 0x25fc5ad8c1e831b 0x43c36344af8862 0x13be066826c8973 0x165c0d088a50411))))))) (q (q (q (q (q (q (w 0x26da2a2c2d90402 0x276c104457f8e32 0x8042cb81a10413 0x143d4459785b2) (w 0x1afc00645eb805e 0x309a35fca81175a 0x109400a83a501f2 0x48c2868129084e)) (q (w 0x33c32d89b111ce 0x1afa213c1610992 0x285448d46bf8922 0xd5c27a83e88d8f) (w 0x200e066874087d3 0x202e3db80050f59 0xa1a407c30d1611 0xe82408c041007e))) (q (q (w 0x163c52248178b1e 0x17fc2448113126a 0x207603688749033 0x1eba3b2c7650f65) (w 0x41c092445f88be 0xa6e14d87b09047 0x209e24c848f0811 0x7fa416c2ad1795)) (q (w 0x146c51285c10b02 0x9a40608bee83ff 0x3fe07f83468b03 0x2d2407f82b70879) (w 0xade28d81b31066 0x1eba0ffc1ff1065 0x1cdc2cf443d973a 0x30340ff82b7031a)))) (q (q (q (w 0x2c620c6c51b0e86 0xf7c1c28b370b8e 0x17bc37c8555193a 0x24a469b41ff8366) (w 0xcec1ac42b78bce 0x2dec15b8243125a 0x18d42d6839b0366 0x90e2f3896b1a6e)) (q (w 0x24a215bcd190335 0x3405782b70c9a 0x90c01081c110c6 0x22040d9896b0c6a) (w 0x2f8c1a384a10bde 0x20cc0ff85e71a6e 0x7a410682b68487 0x3458c81c7015e))) (q (q (w 0x21541b08385125a 0x7fc2f38d370486 0x20cc2508be3068e 0x11c407f41ff8366) (w 0xa2407fc5e70df2 0x6cc2f78c8f0c6a 0x3fc143420d9066 0x20cc0d985ef0512)) (q (w 0x161c26d861e81ff 0x845bd870b1252 0x17bc24284df13c2 0xe7c1cd88330366) (w 0x17942ef870707c6 0x250437c85e71646 0x7fc10680ff0432 0x15b45f24243831a))))) (q (q (q (q (w 0x2e743d887b50f26 0x7a418342b7887a 0xadc68c826f0892 0x1c2c325821d094a) (w 0x1c1c1cd85891066 0x250437c85e70bbe 0x7fc10680ff0432 0x27a0f4c243031a)) (q (w 0x27e49481f10606 0x75c0cd829d1055 0x20400680af013e 0x840e081c7007e) (w 0xf9c52b81b303d2 0x1be42f38b230e0e 0x83407f82191282 0x241a010c18d03fe))) (q (q (w 0x71c0068701004e 0x4b4097810d045a 0x2c8c010845d1872 0x295c1f386f90bce) (w 0x83410c87071282 0x7fc07f88330366 0x26c3804021831a 0x324411681c7004e)) (q (w 0x117461c812d025e 0x30ec39940278366 0xb2c325843d173a 0x2060ff821d01fe) (w 0x212c0408b9d0f05 0x6cc5bd8119015e 0x7fc07f870b0bde 0xdac1ea83e1004e)))) (q (q (q (w 0x20cc07f804b08e2 0x5ea040c5ef03fe 0x27c2d2801d0a22 0x9c04081c10662) (w 0xe6c07f81b30bde 0x11c41b583e107aa 0x18fc02581ff1066 0x8442a831b0fc6)) (q (w 0x763a1818d0366 0x72010ca370ec1 0x6bc2d0401d8c92 0x95c0718274804f) (w 0x26e11488f88103 0xe342ab83b5071d 0x17bc4798726813f 0x46601b84a681ff))) (q (q (w 0xb4c58188ad04d6 0x81407f412d848e 0xa0408c827e81ff 0x6745214119848e) (w 0x4be58188ad01e6 0x1c9a0bdc19d1159 0x295207fc0ff1216 0x1b1c3a0418d8eb2)) (q (w 0x6340858a5483d3 0x7fe4af8972831b 0x27a106c2710e81 0x1d3204fc03f0092) (w 0x146c22542198916 0x8b64e4865e8453 0x1e0a121cbb70e45 0x12ec1c0427188ce)))))) (q (q (q (q (q (w 0x88415783110d42 0x226c5858763044e 0x21641bb89c90ada 0x1ed413fc2d307fe) (w 0x58413884670f62 0x132413f87a484e3 0x132446f427f91d6 0x9fc3e18bd119ce)) (q (w 0x9c42428161023a 0x330432686490eae 0x9fe444801d01fe 0x1e04140c8b31361) (w 0x74138848504fe 0xdbc660888901fe 0x9c63ab86490c9a 0x146c114889d0949))) (q (q (w 0x222407f811d04e2 0x1d041b78cc109fe 0x12643d442298c7e 0x222411486490f36) (w 0x1e6c24787b484e3 0x8a444480050c92 0x12143c9427184e2 0x123c3a3427f8932)) (q (w 0xabe1148746853b 0x9fc3c8848f0f41 0x222424782ae84ff 0xade0d788aa855f) (w 0x142418c84e707c9 0x223c41580bd088a 0x1f412f87b1056e 0x1d5c1698ca50e3a)))) (q (q (q (w 0x7413887930c7e 0x1d04326878302da 0x33041578229000a 0x19343fe427181fe) (w 0x9c413f88ef116a 0x330444480ff0c02 0x22143fe42718452 0xabe07e800509ca)) (q (w 0x9c466084c904fd 0x193415788890452 0x222407f801d0c02 0x8a647782291982) (w 0xa7403bc0770e95 0x8a413080ff023a 0x9fe15a87f684e3 0xa760fc820317c9))) (q (q (w 0x3fc08e826100ed 0x2e2455340778452 0x234449542af8a36 0x2174157846d0b0a) (w 0x1214138836f073a 0x98405c85e900ee 0xabe00e82790452 0x187c32687090591)) (q (w 0x178c15783a10b06 0x1d12157c22904c2 0x11ac5c786051936 0x18fc3ab84e90c9a) (w 0x162400e85ef055e 0xabe03b851b04ba 0x12fc3c58161116d 0x1f7c07c87ec856f))))) (q (q (q (q (w 0x23ac3d442c982da 0x5b428484e70592 0x1c241628757056e 0x146c138801d0c9a) (w 0x3fc1578803097e 0x1dc242822904c2 0x1dc24586490e9a 0xade13f8784855f)) (q (w 0x7431f85ad04ba 0x754245822901fe 0x1dc32482af0c9a 0x1d5c0bd892a83ab) (w 0x474245891f003a 0x8a403b848501fe 0x19343a281d50bda 0x1a4c1568cf482f7))) (q (q (w 0x2c0c07c81a905ee 0x5b416988ad053a 0x8a429e864d0f02 0x9c42b6801d01fe) (w 0x12143d1817b0f4a 0x12143d480770916 0x23ea0eac64900ee 0x97607c865f0976)) (q (w 0x18c2140c36f0501 0x28e436886a10b32 0x3d4169816d04ba 0x131c187844484bb) (w 0x216415682b304ba 0x5b416982690fbe 0x193414080d5048e 0x8a4138817b03aa)))) (q (q (q (w 0xada0bdc01d01fe 0x74114817b0c9a 0x23bc03b848b01fe 0x7dc09f401d9112) (w 0x1de29e819d18c6 0x1aea07fc0c10245 0x191c3ab417b8d3e 0x8a600e875083ab)) (q (w 0x6062bb8181156d 0x183426980b108a1 0x1754216865e84bb 0xa06197844e84e3) (w 0x16ea14ec9ad0e81 0x16a2157c59313ca 0x11f43a042b785a6 0x95e12b8740858b))) (q (q (w 0xb262c989e30b75 0x2cea183c1e512ed 0x286218dc15f019a 0x6243a04331821e) (w 0x9be13787408313 0x1d02139c2730e81 0x9d43a0428f851e 0x9de13b874084eb)) (q (w 0x3c2076c26101d9 0x37c3a040f184c2 0x38e071874081bf 0x1d02072c0e50e81) (w 0x63c3a040eb81d6 0x94e1298740831f 0x1d0212ac2550e81 0x9840cd42bf857e))))))))) (q (q (q (q (q (q (q (q (w 0xb1e16387408337 0x1d0219dc7ff0e81 0x98405c4347919e 0xd6647e87408173) (w 0x1d021b0c88f0e81 0x25b43a0438592f2 0xed64a58740873b 0x1d021eac9630e81)) (q (w 0x26443a043e192ca 0xf9e386874087cb 0x1d02216c9f30e81 0x27a43a040098012) (w 0x112641e8740887b 0x1d02225c97d0e81 0x2da43a040bb8176 0x119e3f9874088bb))) (q (q (w 0x1d02235c7f50e81 0x20fc3a04471912a 0x123e4b0874088fb 0x1d02250c9090e81) (w 0x9845d244a5975a 0x137e565874089b7 0x1d02274cc3d0e81 0x189c3a0451190be)) (q (w 0xb0616087408aaf 0x1d022b6cd290e81 0x2ce43a045859a22 0x167e33787408b33) (w 0x1d0212fc25f0e81 0x9845ce446188c2 0x14fe130853e8b43 0x1d022cdc59b0e81)))) (q (q (q (w 0x6643a045a59076 0xa8615087408333 0x1d02130c2610b4d 0x1fe43a040b7816e) (w 0x16a63f587408b4f 0x1d022e0c6bf0e81 0xf1c3a040818102 0xee61dc8740878f)) (q (w 0x226c4ed89a115e9 0x2e4a2e3c15f05a6 0x227a18ec31d10c2 0x4c2e9c4430ba6) (w 0x743d345e3802a 0x91c44345ed8f56 0x18161e784688bdf 0x21f2313c05b03e9))) (q (q (w 0x277451b46358342 0x191e3ec8d071196 0x2154606835d1335 0x1a7e10287488cdf) (w 0x1aee2f680050f65 0x28b22f4c5e90419 0x10c414046bf8912 0x139463a42818902)) (q (w 0x11d42f28ac88d8f 0x2b2383c35d0bf6 0x10c417540ad817e 0x289c55e800c8e13) (w 0x2062386c4890862 0x207a384c70d0e12 0x1d42386c4890862 0x156c3a8471d9266))))) (q (q (q (q (w 0xe82391c4310912 0x10c417587230e3a 0x23c05883a085d7 0x12242eb8abd0a7e) (w 0x2932058c70d0862 0x11ea38ec48906be 0xccc08b858f148a 0x23c1a941178912)) (q (w 0x5da199c35f0912 0x106428986550e3a 0x2b8430f43538912 0x5060a081d3053e) (w 0x83c045865302ed 0x2b341f485ab03a2 0x50425e83a10826 0x11cc01f804506a6))) (q (q (w 0x2af4227800d0666 0x122408b85d70bee 0x14f438483d30862 0x2c42045c70d05d6) (w 0x23c1d084f30162 0x1224005859b015e 0xcca005c08b0e1a 0x3014070800d021e)) (q (w 0x1224228800b0e1a 0x1e82005c4d70862 0x3264106408b91b6 0x2c632687aa815f) (w 0xb54070c1e30e99 0x50610a8a0e822f 0x9ca0bbc9e10ad9 0x105429d41d38bba)))) (q (q (q (w 0xa7e12d88ae841f 0x81e1018207114d 0xae615882b91895 0xca429a83130719) (w 0x1d421985e50936 0xe8203ac5c515f2 0x134426a841306b6 0x340358cf10652)) (q (w 0x126c03a80e715f2 0xbae208835a80eb 0x32189c4330741 0x11c426f833381c6) (w 0x19e03382ea86a7 0xbae5b7846b0665 0x16341a5892108c5 0x162c40d433389c6))) (q (q (w 0xd4109434b89ca 0xe36156882886b7 0x89c2dc81e705e9 0xb5616a8cbe83cf) (w 0x2d5217ac1db1121 0xfbc2db43e987fe 0xc340bf85d28867 0x118e06a85350a6e)) (q (w 0x7360af81cd0b8d 0x1af208cc0d50231 0x2eec63944738d8a 0xbda25ec58b0592) (w 0x1b141a844d18dde 0x2884316869d0b92 0x278c0fc8c7286a3 0xf1462d8c8489ab)))))) (q (q (q (q (q (w 0xb640cf88a68a27 0x229c01b87ee833f 0x12a625487ec8a6b 0x26822cdc2d31615) (w 0x87c61d45ab93b6 0x11ce3518472843f 0x10da06ec0dd0639 0x29c4000801306aa)) (q (w 0xe64351868f0d8a 0xc762e78ab3084a 0xd561c083c3086d 0x22e102802f0115) (w 0x1d2a10dc22f0435 0xbc3aa43c3805e 0x171612b80ae886f 0x7322e3c18f04ed))) (q (q (w 0x85a0e6c5611392 0x318a045c74b0116 0x14d45ea45d38a6a 0x162c22d8cea8baf) (w 0x15d44f3445b81fa 0x56296852b002a 0x14ae16c8b81114d 0xa740c489e10e1d)) (q (w 0x167e129859f068e 0xa222eec8391271 0x137c2ee46a38e22 0x1f9a26fc2530ada) (w 0x180a2eec58b18e6 0xd6a377c6010f3a 0xd6e1c0837b0022 0x172c2218cdb087d)))) (q (q (q (w 0x19621bdc2d31936 0xa921c0c0f501f2 0xe0445c8c150066 0xce18b86870d22) (w 0x1562152c4c90edd 0x3da18bc55518d6 0x91c01940f786ba 0x12340ba8b868067)) (q (w 0x1644db87028703 0x15660948123195a 0xb1622584550589 0x5b412386350c8d) (w 0x41c001805e8897 0x18d607285c688ab 0x1d2c07283810e99 0x5d4252800c8703))) (q (q (w 0x1d2c1c0874d091a 0x1c12f8a488703 0x2f9a035c06b06be 0x43c3a68175091a) (w 0x9ca12fc74b0702 0x90a1c0c0df04ae 0x37c2e242438c2a 0xbb40448084894b)) (q (w 0x2160b8800700c6 0x292a044c2430a19 0x12543a742ed87a2 0x2dda2e2c7470e92) (w 0x32642e3800d021e 0x13243a44615894a 0x31e232cc67f0c8f 0x11da2e3c5c70eb2))))) (q (q (q (q (w 0x341e8806b0d5e 0x17042e380e50256 0x129464c867f0922 0x56c0b8808880d7) (w 0x171e27f806b0cb2 0x1712044cbaf0111 0x9545d9826f02fe 0x8f41858085046a)) (q (w 0x3433f8c990112 0x43c23084a501ca 0x171c30a80e5001a 0x196427f84a500d6) (w 0x97c3a586450ca2 0x2162f8860280d7 0x1d2c03582e90ea9 0x226088839c80d7))) (q (q (w 0x311211ac91d0c79 0x17a423d425f82e2 0x9be08781390086 0x1aa230c22f1a85) (w 0x19fc05844a584f6 0x1ae0358005094a 0x1182252c42b0e8d 0x74603581d10336)) (q (w 0x712184c3090c3d 0xc261848a5d0a66 0xc22230c64d0ea9 0x43c09d8af31782) (w 0x29d438a4309889e 0x56c12f84dd0e8e 0x14ce184810f0276 0x14ca2e2c10f1009)))) (q (q (q (w 0x56c26e85c5147e 0xc22299c10f0276 0xc26299836511c2 0x19444068d3d0ea5) (w 0x97c3a881d1011a 0xf4423b84dd0586 0x17dc3ab810f1756 0x43c5d583d11552)) (q (w 0xc2423082c30206 0x2eac006808d8972 0x2c1c00641d18922 0xa4e1498a2084bf) (w 0x2912184c84d0741 0xd7c2188aed04ba 0xd9608b8cd884bb 0xbdc18d81fb0de1))) (q (q (w 0x4a409182fd0062 0x1a8a18dc0cd056a 0xa7400f83610356 0x7e0c7825307ca) (w 0x1c521f2c1890391 0x57c393446182c6 0x17165a6874c8a67 0x171e24b848d0d3d)) (q (w 0x340b1806f0e29 0x4dc54e813d0212 0x18c230406f82b6 0x1ad423380ef0276) (w 0x18e0ad85c700de 0x1d32037cb4b0e99 0x20e2031c06302ce 0x5b438f40ef84a6))))))) (q (q (q (q (q (q (w 0x5bc39a413b8e26 0x6241a3416f82d2 0x14ca2e3c36108c3 0x33c091406380c6) (w 0x3cc4f08b5b0e92 0x17742b68750819f 0x169c147819d0596 0x1d5c2ff8063019e)) (q (w 0x8543a740cf8c86 0xfcc19c87510cde 0x190c06785650ad6 0x33e2d7864b0eaa) (w 0x15ac3a880b70e9d 0x7c0bb40b78aca 0xb2c2ee41778bfe 0x27842d3828f033a))) (q (q (w 0x17fc2cf801f0eae 0x2de05b81770ea2 0x1d1c24288f50e91 0x345f189e11532) (w 0x1d5400e8839003e 0x17fc0318253016e 0x1d1a05bc0cf0e9a 0x1d5c3a68c3f1102)) (q (w 0x1d542f9863f0c96 0x2dc3a5869f04f6 0x1474450406380c6 0xd841a385850312) (w 0x44c21c839d0ada 0x17fc41c801f001a 0x19243aa827b0e96 0x7e12980630ea6)))) (q (q (q (w 0x18e3b8802f0811 0xf3c11083150ed1 0x13c41568c8514b2 0x142c59d82650042) (w 0x35402783ff02da 0x1ac39340b78ae2 0x44e3b286ba819f 0x1c1a09dc16f0275)) (q (w 0x126c073416f89f6 0x5de24b84ae81cf 0x1352059c0b50165 0x17d418b40b583fa) (w 0x9962b7835483fb 0x178a18bc5651991 0x35425340d381a6 0x3fe07a80fe8673))) (q (q (w 0x34221a3c4150a71 0xb0c3c043558922 0xa1a204c7870efe 0x4c13544978366) (w 0x3224dc0d1024a 0x712253c0730dca 0x106435f44af80fe 0x4ee09d81288833)) (q (w 0x13560e285511679 0xc6a299c5ff1821 0x89606682b5044a 0x19343c4431b82be) (w 0x16342194551803a 0x15b601787308867 0x11642d0802f0225 0xb2c2f3894e8227))))) (q (q (q (q (w 0x21dc0798287051a 0x61a2c6c5fd0366 0x64c0e045e3802e 0x2fb45728a968327) (w 0x17a608885ff050e 0x46a301c0690119 0x17fc2188aa915b6 0x18561598c588237)) (q (w 0x8541ec81ff0371 0xd742fd8a0f0a36 0xd401c81248373 0x5bc5378308806b) (w 0x46e088811a82df 0x4e409b807902f9 0x11c1df809c826f 0xe6c12081c70722))) (q (q (w 0x2a54554409d882e 0x13740ce8a2a83ff 0x5462c5897502a2 0x10c40038b290119) (w 0x1c2188602811b 0x75c12c84d4800f 0x71411b822f0336 0x216a0cdc1b3038e)) (q (w 0x3a608880e90366 0x188a10ac2f90a65 0xd6212cc849143e 0xf741b642f9866a) (w 0xcd620a84a08613 0x2aa20ffc43103fd 0x129a01fc03f0086 0xf9c00440438366)))) (q (q (q (w 0xa1c0f7828c8013 0x6c00c882e83df 0xd660f781c48033 0x702036c1b100da) (w 0x22021b6c2890e16 0xf940eb439b8be6 0x2faa020c1ad0082 0x340d6c9350612)) (q (w 0x1a40398131094e 0x1fc07381d08263 0x194c3c040e78862 0x11441dd8a7283a3) (w 0x1040e043098892 0x96c07683cc8083 0x187c15586b8877f 0x90c037850d097e))) (q (q (w 0x1c7c0378d2e879b 0x1de4152898880df 0xa963b9876b0eda 0x18dc0ce895908fd) (w 0x179428a85d90a66 0xf6608885f70bce 0xf7612d8439173d 0x4cc05e888d0799)) (q (w 0x182c2fb83dd115e 0xf363a2811117fa 0x7c41ed80470131 0x1e411c81c9038e) (w 0x1e1403787bc8133 0x4445fe8099079a 0x1d443a1836707b2 0x7bc0c589a280df)))))) (q (q (q (q (q (w 0x187c1218c1c8133 0x2640e481eb0472 0x22342fb860b07ba 0xd9c1ec811117fa) (w 0x62e18a84528133 0x1e8c3ca87850f72 0xd9c1ec87f10132 0x4c40ad811117fa)) (q (w 0x1a7c3a1806f0ea2 0xe742e3838480df 0x66204cc5f70222 0x2fa2084c10901be) (w 0x268a0f5c253076a 0x4240cc851101ca 0x1f4c00641ef8bf2 0x7ac0f7810d0256))) (q (q (w 0x2642fc84a30212 0x180403782a504a6 0x266332882080df 0x1d4c5468ab9016d) (w 0x1c9c3a380d507ee 0x1d343a28b4d0e92 0xb1c230406f80de 0xa7469c820c816f)) (q (w 0xa240d583610362 0x94c05b8bfd05ce 0x1be3a185f900de 0x1e02095c1670ebd) (w 0x77463d41eb881a 0xedc1668a1083df 0xc542db85730846 0x13c452c83cf0a26)))) (q (q (q (w 0x34ac28684ab097e 0x13c30083f7151a 0xd9c310816707fe 0x1bc3a487470ea6) (w 0x262037c74d0e8a 0xf243fd40999392 0x31741d88423106e 0xb4431e85890b6e)) (q (w 0x12ac26e82cb059a 0x1be320806e83e3 0x3232106cb3b0575 0x190c0374239895a) (w 0x109c3a6406f8c8a 0xf5446b82768487 0x4c008882e8513 0x1d2a008c0191366))) (q (q (w 0x15a43ca42a5809e 0xb1e2a187448577 0x1d12173c3211951 0xb9a1c2c74d18fa) (w 0x110422184c70036 0xe760b6822485cf 0xe121dac57f0245 0x31221c2c7490c86)) (q (w 0x1adc46e82cd044e 0x1c64695824716ba 0x167c3a1422782da 0xf21ecc385079b) (w 0x18419e80f30346 0x3641c481390cca 0x21c18680bd018e 0x19e41f589cb1572))))) (q (q (q (q (w 0x14341e284f10ce2 0xdbc2648a7b1132 0x124403f811d009e 0x17040ad89dd1a56) (w 0x182c310874d16e6 0xf641c2806f0ea2 0x1862138726809f 0xcfc3a683d9009e)) (q (w 0x13e32182a50e8a 0x1d2402786410a95 0x1be0b38d24809f 0x1360e2804d0379) (w 0x2392027c645009d 0x90c3a141a382c2 0x319c4e584f08487 0x1d1c3a78a8d062a))) (q (q (w 0xb1c3a1433f93ba 0x1e2c2b881ea858f 0x10c1ac41eb8efe 0x146c0dd81b30222) (w 0x11fc31d852e870b 0xf6663e874c8713 0x23b21c4c5f50711 0x179c3c38389067a)) (q (w 0x14cc1c2828710b6 0x1e1439683ff0222 0x17d41ec877f0f16 0xe2602782c70366) (w 0x17d41ecc1b30475 0xb1c1c48745009e 0x257c02583588713 0x17d428d857903fa)))) (q (q (q (w 0x2ecc152404b8366 0x13c16383890096 0xcb412f404b8c86 0x1d6c0da835d06aa) (w 0x1fc248816e836b 0x7f6393816f86ba 0x4ee028807d0275 0xbcc152c3b50d41)) (q (w 0x7140ce88a705a2 0x20bc0f0817f0276 0x35441687430fb6 0xa4209dc16f03fa) (w 0xb9a080c5f50202 0x232408041fd99ca 0x179c2e2872701aa 0xd7409d81b30df2))) (q (q (w 0x13c025874502de 0x27c0064101840a 0x3dc4b487e90872 0x814244893306ba) (w 0x19040258101009e 0x441ff8bd88097 0x12e322804a813f 0x1cba07bc237038d)) (q (w 0x9da080c73b0ae2 0x105429b88d70c36 0x12c1e6413b8a36 0x75c12a82728523) (w 0xee420a802711ae 0x240c3cb42c78a36 0x10fc52c831c85cf 0xc542648167195a)))))))) (q (q (q (q (q (q (q (w 0xd0c476432d8f36 0x33743b185b30cca 0x52c4fe84c505fa 0x14c406c80c702a6) (w 0x31e18a8937092a 0x1d8c18e814b188d 0x36626684c5062a 0x100c0c28cab00b9)) (q (w 0x32e41a183cb0aee 0x9941f7801311da 0x2d8418e4013862a 0x31c00980d9117e) (w 0x1ef43ca87b9062a 0x59c19f40138f0a 0x14f431082e7065a 0x5bc09d8bb308b2))) (q (q (w 0xc7202ec04f0096 0x22fc2838b6118ce 0x1e1c45983ff0992 0x14f402e878b0efe) (w 0x5bc09d8bb308b2 0x2ecc009804f0096 0x14f408e816f0276 0xa4422c804b009e)) (q (w 0x4c03082908027 0x4e10286410e9a 0x33a02ec25312b5 0x4c02e8743084e) (w 0x190c3a6804f0096 0x138c28540138e92 0x1bc472876307e2 0x203c222404b82ce)))) (q (q (q (w 0x7bc16e404f84d6 0x1be2e28a8c80bb 0x184a063cbf1080d 0x44414740d984aa) (w 0x187413781e88277 0x52e243847d0d6a 0x11e456f8abd10d5 0x2a3428684dd097e)) (q (w 0x1dac3b6816707fe 0x121c21887790ee6 0x16d456f823482df 0x61624384310bee) (w 0xef446e82ab0329 0x13641dd844f017a 0x6140798562832b 0x17dc0ca846508f2))) (q (q (w 0x182c00984870862 0x4c2fb816f0296 0x119412e85b48297 0x5be24385f715da) (w 0x52a0c2cbab07a1 0x2b0a0a5c01302de 0x5b41238a63041a 0x15cc21989a482df)) (q (w 0x7c417b82ab076e 0x2a3428684bf0956 0x7a61ff860b0c02 0x17dc39d87390b8a) (w 0x1a544db824e83e3 0x317465d86a10cca 0xb34168863d0b12 0xa54352420d8596))))) (q (q (q (q (w 0x30ec26886650442 0x16410689c916ba 0xffc0f4823100aa 0x182c00984310bee) (w 0x7c43a981e982da 0x1d1c1b3814b0e86 0x171448a850a83e3 0x1d340a581f109ba)) (q (w 0x22944d0414b8e8a 0x119412e847483e3 0x120c21885f715da 0x52e009814b0443) (w 0x4c11ac90d0e4d 0x46e243811a849f 0x1be39d806f0e5d 0xd62127c24f0295))) (q (q (w 0x44401f825d8362 0x17dc009849f090e 0x93c26e806f007f 0x52c01f87350296) (w 0x52c1ce859e807f 0xfe3a2874d007e 0x1fc09a818508f5 0x1be24184310222)) (q (w 0xfe0098221007d 0x1c6446e82ad02dd 0x190c01f413582da 0x238455e414b8c8a) (w 0x10c4243818d0fba 0x1584106809882df 0x1d1400883ff02da 0x182c29e85f70e86)))) (q (q (q (w 0x1d4c00986d90e8e 0x4c0b787270296 0x27a04cc74d0296 0x6164e488a70a6a) (w 0x21741d08583036d 0x182c4708abb0172 0x2ecc28d837d0a36 0x1b6421885f70132)) (q (w 0x26632280130296 0x26205cc4870319 0x4c11a80998c86 0x6cc2fb823a831b) (w 0x1d140a58099031a 0x5bc39340998c8a 0x1d0a0b7c0130296 0x1d343a3816f03d2))) (q (q (w 0x1d4c009814b0db2 0xc220b7c6450e8a 0x10c4240875d0ab6 0x95c5fb800c831b) (w 0x14e419786111576 0x27e420a851b06fa 0x137c0c6816f1766 0x17dc0a586d90132)) (q (w 0x22e204cc0130862 0x190404c414b936e 0x4c24387268133 0x4c305819482df) (w 0x4c2188743031b 0x26427d84f90742 0x2eac60d813c832b 0x5be0b78194836f)))))) (q (q (q (q (q (w 0x6563a685c51769 0x13dc26e8745023a 0x19140b786410132 0x44424b811a82df) (w 0x179c319852e8237 0x18dc236846f163a 0x27841df8b1c83d3 0xfc0d981e9157a)) (q (w 0x136432286370236 0x13dc00984310c82 0x26427d84f90742 0x65201fc16f06de) (w 0x26432084f709ba 0x191426c847d0e8a 0x26427d84f90742 0x6da01fc03f0026))) (q (q (w 0x121c0ad8baf00f2 0x121c35a83ba82df 0x2bb439741958862 0x1db431b811a836f) (w 0xe840098431031a 0xfc04c84fb09f2 0xe8400981b715da 0xfc04c84fb09f2)) (q (w 0xfc00987470906 0x46c0ca81b68237 0x13ec27c83a10026 0x1d1a08dc03f0132) (w 0x21ec094403f807e 0x12fc1f58457017a 0x46c26e85090a16 0x13e41d083250906)))) (q (q (q (w 0xfc009809909f6 0x13dc3a6811b02c2 0x28dc546403f8132 0x46e01f87568133) (w 0x6363c78c7d0f59 0x22ba0cac4c90f59 0x6de0d982150dca 0x72a099c1110265)) (q (w 0x36c46f88c3069a 0x2e6c28084a90002 0xfdc3668a390d1a 0x239c08d84e109ce) (w 0x18c20e5c7470e92 0x26ca0f4c2d9040e 0x77c5a28095061e 0xb5c16c8c5d0b76))) (q (q (w 0x111400c865c812b 0x14d408281190cf6 0x318a082c0c9048e 0x29c04f420d8c2a) (w 0x1824156824d0fce 0x2c04456803705a6 0x148c35e4037848e 0x175413586c90dae)) (q (w 0x2ac05286990d36 0x30b42c5809f0352 0x27e5dd82470c12 0x30b416b858b0309) (w 0x30d42ae830a814b 0x1e3c39282e5047a 0x5840b381650e7e 0x8560ad803f0efa))))) (q (q (q (q (w 0x1d3c5de838514a1 0x111446f8753061e 0x1c9c3a280db0ca2 0x1d0c27084e70bfe) (w 0x8540b385030a0a 0x1f5a110c7470396 0x9422080f1050a 0x1e409980a3017a)) (q (w 0x1cea012c5ff0222 0x1ca411e80250ca2 0x141c1f5815b175e 0x1d0c264850707fe) (w 0x1e60e582150442 0x59438d823d0049 0xfac03c872f0efe 0x8843a184c90a0e))) (q (q (w 0x72c0b3821502b6 0x72a012c1cb02c2 0xb2c46a407982ce 0x17bc08287250556) (w 0x11640ca818d02ca 0x92051c15b007e 0xaf2078c1cb1a4e 0x13842738505012a)) (q (w 0x1ca408287470c52 0x9403c80a301e2 0x28c1bc84590396 0x72c0b081cb004a) (w 0x17ec1c240258e92 0x15a43a1899b0ea2 0x1c9c01280798e8e 0x153411f8cf8812b)))) (q (q (q (w 0x6cc0d580c306ce 0x3cc028874506b2 0x28e06a81230252 0x3c62be851b08c5) (w 0x4ce3b6857113f5 0x4cc2ff81610145 0x2560128c7d012a 0x36c22288d9105d)) (q (w 0xd9c5d9851b0992 0x36c2be804e8147 0x1782027c0c30992 0x13c4cd8bf502fe) (w 0x9404a82470146 0x147405940258e92 0x2b6c57683d30742 0x14fc13080ed03fe))) (q (q (w 0x28ec55e82e90862 0x17c43238431090a 0x1d3425f8755003a 0x2562458084809f) (w 0x16ea027c755009e 0x1b9466b40a38446 0x30e0d980b38336 0x49e25d89b7024d)) (q (w 0x4ce27984f50501 0xd8c0068b370325 0x1be40dd86e50aaa 0x6362ff851b0366) (w 0xb641008bbb0411 0x199c50b81068327 0x34c62941958062 0x1f7c0ca87608337))))))) (q (q (q (q (q (w 0x65606a816d0252 0x205a01dc03b06fd 0x6fa047c489011e 0x1c041b481390052) (w 0x23424f41bb915e 0x31406b89c0811b 0xd5c57f40d7848e 0x1d220e5c491081e)) (q (w 0x1c9a0ffc755090a 0x112c0ca420191d6 0x1164100872f0f32 0x13c0ff8753003a) (w 0x6563aa82190eaa 0x1efc3e788eb0f3d 0x13c67081950e7e 0x1d52027c7550916))) (q (q (w 0x21402781958c7e 0x1bb4099404f8eaa 0xb4c095408589ea 0x17c4249804e8257) (w 0x43c56d404f8eaa 0x2ac402741ff801a 0x19243aa404f8eaa 0xeac294404f809e)) (q (w 0x1b9c26742018762 0x59c15a86188413 0x350410086cd0412 0x60628b8181000a) (w 0x6cc146829f06b1 0x12943a942018bfa 0x1d2c3a687570452 0x116a104c755009e)))) (q (q (q (w 0x18fc10442158ace 0x13c3a542098eaa 0x8865be87548433 0x13ac22b843501d9) (w 0x1dd432f8329001e 0x47419981810da2 0x143b7801d0eee 0xc4a007c4bf104e)) (q (w 0xe4427584170822 0x3c2af87750652 0x142425f84cb0986 0x2b407d871700fa) (w 0x88415a8ca10136 0x1df43bb876f104e 0x1d5400e800518ca 0x1f340958550801f))) (q (q (w 0x212204dc755003a 0x157c1a586c704fa 0x1934400872d0812 0x2b63aa800506de) (w 0x26c056812b0ead 0x246400787431232 0x3e3a982090432 0x1d54007864d0e51)) (q (w 0x19343c0400f832a 0xe6c34f409b8736 0x8240078755009e 0xe82007c2170e9a) (w 0x21ca027cb2f00ce 0x1dfa033c3ff02da 0x192400740ad8c9a 0xe6c395400f8eaa))))) (q (w 0x2cb43a140ed8e5e 0x33439340ed81da 0x2b5a07dc24704d2 0xec141418185b2) (w 0x1a844db84bb0cbe 0x2941ff818505b2 0x3b848e 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,712789),(3,7969961830873352577159),(4,7969952816524252307508),(5,123709488275657),(7,983093),(8,34155991763769905492959237),(9,17114497145),(10,18777455061154226196095022533789687814),(12,37936842579973),(14,2040039),(15,100609676443673),(16,314470925711986937148620578848),(18,7933054824775393484853),(19,1108018014988288175),(20,98417364869254),(23,14295179351),(25,30831298131823994318561284),(26,39034340671495),(27,2576145825548290946912597196595253),(29,1416251145018575824838914920720767910240468996),(31,17114521721),(32,837766298721116212),(33,8523364136589280223366),(35,13825794191),(37,508960090045816887),(38,1035937327917334664),(39,65289853491010213759819911),(43,572010483352526873),(46,311995045891603033039141576750),(48,83569393967159),(49,117659958976566),(50,594280739471172763566899650624),(51,38387564173822132165812249),(53,12953264180),(54,1107996021533884551),(55,9076766475296462790809),(56,9799082121),(58,1031448024021803161),(59,5152341178370925285263061067030534),(60,7933000755741341851702),(61,7969898769480768733329),(64,959370085729984564),(66,8449622218285310992597),(68,9076766458802043297844),(69,1843414),(70,569517707998593444808884674713),(71,9076811512392449597590),(74,16711950551),(75,69825297080375),(76,122408425217936015472795680),(77,1121506820415455296),(78,8892303533760947822728),(79,95043005480889075027917684167204754384991363801473030),(80,4058752127208774164559),(81,4169459613797343158289),(82,2576145825548290946909298393260057),(84,29139474259987),(86,136902620020800),(87,106114818670644),(88,116561185538132),(89,571997214854569002201716670517),(90,572014334193311791),(91,12282339380),(92,8523395679382884524164),(93,968358592548855860),(97,69823878766426880151576629),(99,55829868002678163399809617816247992336),(100,50583239565331),(103,12952436760),(105,382835107062423557),(107,25994192765706785414881286),(108,9076816018191838306356),(110,55531041890309),(111,84122639949876),(112,786496),(113,117107988783156),(114,84122639835188),(115,968391031363477657),(116,1040449724912951449),(117,117107988668468),(118,1121513410035892248),(119,118209782014004),(120,8892371100941712531481),(123,106114483273864),(125,83566910693429),(127,247727118711201811),(128,8855337958877063618584),(129,126459139006569),(130,27808467073957205939494936),(132,9076662876009137332276),(137,684613670659612725),(138,1085494518219284663),(139,69825431330863),(140,3173222820734921252885),(141,14429438073),(147,119988581069102280553414660),(149,572010483352526901),(150,314462765019847561098163421208),(151,571995401465826033167269027893),(152,69521167628613414246621321),(153,8449622218285445210325),(154,31133418816191216807518228),(155,8265114228104776302740),(157,9076766462650870865972),(159,76775866424604137023193254),(160,76775645023141755612676297),(163,132501352218648),(165,14646962521644497838084),(168,534855083486272505822936105063),(170,4990042282926429514364092131991689),(183,7933059302537370017825),(185,1013428673683046545),(187,1013428127953789062),(189,30226466282644251840389124),(192,314466995448527947859059056644),(194,2292169807571997514323423371108377),(196,11611185204),(197,454910296508080181),(198,9372026980363983839415),(199,11074052148),(200,1085494519158989007),(201,314470926191642817660067397679),(203,436900846203641888),(204,9076662876008936013876),(205,1866194634914376918285786051321862),(207,571987392802971655),(209,62128917159961),(210,1076456529350393992),(214,69521204589664903401627795),(218,1040457422434017433),(219,1085494518219202713),(220,628946084029577262529404018834),(221,190087290032199336372671585734834399396080757278654608),(222,1035927980860309638),(229,1085485721589457049),(230,38386088290167302222250009),(231,4648867771589467684908),(232,123709285892160),(233,135800693096500),(234,16711950462),(239,279807698175818434919547650064),(241,1843264),(243,4169459613796336648237),(244,572008833413980207),(245,72543445338214383221678144),(246,328793011045695495),(247,508963937866719277),(248,122105345167751378073215025),(249,1787958190802116614),(250,29138735996936),(254,17448085048883167358334246910855258132),(255,609131789255712106652380577924),(256,127005875183766),(258,1753173),(259,61026586763311),(261,38083524775852071021019158),(262,2292164844627985201722901422989318),(263,129757741613108),(265,224851335888900),(266,38387564200843729929953305),(269,8781519478279179124878),(271,3578961118363446878225),(274,35737684934681),(275,279805582297312136092923109401),(278,14646994047940528488452),(280,40878264097695863098152565067800059912),(284,53882311630898),(289,123157516820505),(294,571990141984759834),(296,2398355985746165424149),(297,12282388532),(298,12550823988),(299,12013690932),(300,534855082268683806469490794558),(302,1107986123714527367),(303,8523364146484884848772),(312,119990389043708725337047044),(313,97867541938228),(314,846774597487591476),(315,103365100077108),(317,991319),(319,35737819324441),(323,104465886920854),(324,8449563658843757772852),(329,69826370838587),(331,441397847553171511),(333,125358687854692),(334,103366039478324),(336,8449626716382547722292),(338,143617669242685874626925633556),(339,16711868629),(343,4685981958661032509487),(347,572017630178107414),(348,18438148129687273660932100),(349,8265042131474853978208),(350,1581168),(351,12685107252),(352,1107991623890296884),(353,125908377215129),(354,75263528333258758529654836),(355,74357830277400644480991284),(356,4686022496006152257583),(359,79169199546393),(362,572019281391788079),(366,4648867771589669011500),(367,132504573509696),(368,628946084029577261428885692599),(369,1843312),(373,8449577176790337634356),(374,564565947841447420656262119556),(376,9076811512392852299977),(378,270246217769164845),(380,8449577176787116400692),(384,972894628239057046),(387,38387859393793699971702821),(395,55313042265361691200700503),(397,4362510361),(400,10810242428942808555524),(401,8855464081656862548032),(403,8449581677641454919816),(407,1031444175731146949),(408,8523364153085175996551),(410,1121522215592075316),(412,25995041347460474903633926),(413,8117540287063797211188),(419,125909249589300),(421,4685981958111478079510),(424,21103725755664602350500046195415957548),(425,1031441424938221620),(426,968384434092408985),(428,1107986124788383880),(429,123616502338691271628070930),(432,12685000756),(434,572024230469435439),(435,1080990367828877417),(438,9076649365211933098148),(440,1080990369707925609),(441,1130522268155822230),(442,628947897159993720095716720790),(443,572019281593229374),(445,4685968437415044980791),(448,90170222338100),(449,38387859393796452441759781),(450,9076838541687533265049),(451,68916741666351189388239046),(454,35738087759892),(460,224306412503116),(461,136903493492919),(465,8486403077402872586264),(467,999917878962077875),(473,4169419074803425943564),(474,14646962521644095184916),(476,1085494519158644788),(481,14363041913),(483,103364361871412),(488,968384434159108228),(490,124807187562548),(492,9076838516388698431513),(496,124805576818740),(500,4464621033075992436809),(502,314470925601283958557255327788),(505,131954818097257),(510,8855337975369738035254),(517,4685981960860726591535),(521,123709689569481),(522,15369281588),(524,8892371098751414640776),(527,594278926672802243065335120008),(529,4021840609816753848364),(531,53332018651161),(532,4169459613798752854093),(533,4685981958111478079561),(534,106115154214964),(535,14351972260597132320786),(539,16644743255),(542,131404324462644),(547,7969961814378463568007),(548,117107988676660),(554,5639163528150468754710649362259974),(558,1013428127953788980),(559,123159664599136),(563,84122639843380),(564,3542202753600629358668),(565,968391031362986036),(568,125906363514932),(569,2109623165751792083307284272848964),(571,999917878962077846),(574,990910129816936500),(583,135802303709236),(589,238718269719232517),(591,69521167687169556727668870),(595,7932924201696649879686),(599,110512060006553),(603,4058752127207096115207),(604,8523368657784918974599),(605,1787969185918369801),(606,4685981958661636489263),(608,175654130839355399),(621,116558232870965),(628,135802303840308),(631,32988905898009),(652,213861857525859),(656,4501496501875354517541),(661,572024226576769071),(665,968374537145335961),(666,34088551882759),(672,35737819324452),(673,46733606707253),(674,4685941425712012869679),(677,131956831363177),(678,9076667379610174193814),(679,391851654179504153),(683,9372053975568166846516),(684,38386973769907787465433108),(688,328793011515498503),(694,684613669652955160),(704,30225359338372845508173830),(706,125906699345972),(710,1040432127760121943),(711,9076811514592278274198),(714,572024229798355023),(715,572013781216280623),(716,9113723013288842002484),(717,572010483352567863),(718,38085258954455229361668140),(720,127003794268213),(721,29140346839060),(722,117110606028852),(723,968374536339898420),(724,9076694401206528942132),(725,14905541204448215752753),(728,38387453493360987906490416),(735,72846304018453591272005820),(737,8191327264458147291289),(738,123155503390753),(745,252558508504491642501588156455),(747,252558508393802167011315433476),(750,4685981958661636341798),(753,1315106069726666773),(756,69521204589664903871520921),(757,131949516423255),(758,116556286443604),(759,46733271162933),(770,4095609582160590848076),(778,508942496181952557),(785,4685981958661636407358),(787,40135731388433),(794,103364361756724),(796,9076667379610442629286),(813,53332018872340),(814,216055242866692),(815,218254266122244),(816,508960090381090833),(817,213858904293420),(818,222652312633348),(819,3318039),(820,81919790981188),(821,3984965149814021595204),(822,2656412220204165152772),(825,3350793),(826,3318029),(827,3186959),(830,3252503),(832,3837386691972967055367),(833,3350807),(834,2619698896935045136423),(836,3219749),(837,3252517),(839,3350821),(840,3186983),(843,3285287),(846,216057927548972),(847,1753300),(848,217707194990636),(850,222105241501740),(851,224854020571180),(856,38387379737914290452594750),(858,117108257234996),(860,609121813218970453612662358036),(862,807168341448901064183173947460),(863,8523409190181431484552),(865,3187015),(868,3318087),(870,222657145061452),(871,14942268070955837972498),(873,14757823148216879308818),(874,15052948535398095282194),(875,224307217989731),(876,1040453574143418569),(877,4685909879624235933721),(879,216060880781411),(880,3187055),(881,3318111),(882,118209782268051),(887,1121531552783204376),(890,8892362091551219982469),(891,117661972824128),(892,127008761233591),(894,436889297707253777),(897,14610393316862055751712),(898,515044718053547153251739172996),(901,12819341489),(908,247727118711201797),(912,69825297104947),(916,12885696545),(941,1040457422434017446),(944,14905541230836763238432),(945,34155475169369098644021280),(946,126458199482470),(947,1112515566226948150),(1000,29017724939481407440912404),(1002,16174268512),(1003,69825297276990),(1005,382838957366747161),(1007,382835107532316694),(1008,4685981937217938071569),(1010,125905893654661),(1011,572024230469492798),(1012,8302016736648811298949),(1016,15369781421),(1019,32989040255001),(1021,495453140528439366),(1027,977365238222078024),(1028,7969682573058013659200),(1029,139652339761278),(1032,104465886683271),(1033,1040457422434017463),(1034,68311392817365298662866998),(1038,1085478024068391047),(1041,688320655740154108318809391110),(1042,2361467000100808409132),(1047,30240126828564),(1050,917568),(1051,3320765255823988736044),(1056,279807395796866154161437769772),(1060,572019281996005438),(1062,972890232944377992),(1065,132502896541832),(1067,508963937866588197),(1068,69825498669118),(1074,8523287566048020906046),(1080,100615582834820),(1086,571992890495352870),(1088,136905708183753),(1096,32989040255012),(1101,571992890495336480),(1103,382835108740366361),(1106,468430989786751023),(1107,34088551882790),(1110,571992890495377446),(1111,10268852361),(1112,53332018872373),(1115,508960090381426720),(1116,30240126844950),(1117,4685909891719534927897),(1118,508960090515578897),(1125,4685981958111276572727),(1129,382836208453320729),(1131,8449626715836416032917),(1134,32989040254996),(1136,14832804046),(1138,62128917159968),(1139,53332622876704),(1140,53332622934041),(1141,4169401060404647960601),(1144,53332018757652),(1161,131947905556553),(1163,508960090515800137),(1170,954846694020915332),(1171,572024230469492830),(1177,1040455223679312073),(1178,972895730301067411),(1182,495453140528439334),(1184,1144046262788087982),(1185,38387490413869084560539692),(1188,972869339471618183),(1227,8855464076159304409142),(1229,125357748330601),(1230,1026930674324349033),(1236,98410451886102),(1241,4169432588350818648072),(1244,1837530776884428881),(1249,3173083187703512612868),(1250,4021840617514677665836),(1251,47832917008403),(1252,34088551653395),(1253,53332421550148),(1254,69825498669088),(1255,11006173193),(1260,572019281996062790),(1261,69822679752751),(1263,990910129817329812),(1264,118209782145156),(1269,167681563672652),(1276,127008962683013),(1280,787368252881775604444546121774),(1287,1071983720276877513),(1292,1040449725718405270),(1294,74357129229057801099329671),(1297,972888033719287889),(1300,50583642480708),(1302,8523368657784785150088),(1303,68916741670855888258367620),(1305,609133602681357536392912240786),(1307,1824027674583752780),(1308,1783495277937418316),(1310,7423673909982550660257605573017646),(1314,981902929958609095),(1315,3984965149814424215629),(1317,68916741666347340694356100),(1318,8892303531561723240583),(1323,1144046262788169902),(1328,130857387352164),(1329,463906499438460975),(1331,2089231806845254059076751080964100),(1332,468430992672694351),(1339,436900845800595473),(1350,508960090515644448),(1351,7969961822626344386713),(1359,136902620463176),(1360,222105442885678),(1362,129757876101284),(1364,9076770979996407218326),(1368,16711868617),(1372,52232909922324),(1373,9224480049372071608498),(1375,29139205824534),(1376,53329870921750),(1378,3763527634444456501268),(1383,1071983720075550921),(1391,9076798002144061571207),(1393,132506520928420),(1397,35737685082132),(1398,118211795853513),(1399,508960090515251217),(1400,1112515016337727652),(1401,1130525566757953671),(1406,571992890830938160),(1408,571992890495352854),(1409,571992890495377430),(1410,4685864843627626668057),(1411,1040449724912705683),(1413,53330676531260),(1414,67405584369311056089612424),(1417,9076784491345178968159),(1418,55528894382085),(1419,8892344072204908527752),(1428,7969961814377993674887),(1430,136903493345433),(1432,68916741666347340694462600),(1435,1144046262788145329),(1439,8522967772538641825847),(1444,127008962560183),(1448,1080990362527146057),(1451,8302034750497363517593),(1457,4169459613797410512944),(1474,122609573044256),(1477,123709488275604),(1481,454892702778163205),(1495,9664471073),(1497,1080989268317249641),(1500,53332421533776),(1501,508963937866604583),(1509,382838957635182617),(1514,3763342978061292322820),(1519,2140065532221906542598),(1522,4169459613798484222000),(1525,999917878961954963),(1530,132506655170724),(1531,1108012517094514823),(1536,46733606690866),(1539,1022421581635739802),(1542,130857387729079),(1553,7969961814378463568008),(1554,4685909891719199383577),(1558,69826370822199),(1559,382843355815747604),(1568,382843355748802585),(1569,34156176249234388490338350),(1571,454910297112125460),(1576,3837359658831538552840),(1578,117108257235078),(1582,508967238012370989),(1585,3763397025106856566790),(1599,91813382119477),(1601,135805055565988),(1602,508963938873499696),(1612,12953559092),(1613,572024230267854903),(1622,53331481927712),(1625,9076667379610442629270),(1634,1639370194458222636),(1636,55313042229327946379411543),(1637,16174022720),(1638,1010193228048634083570570797104),(1639,4021840617514677608492),(1640,139650929770592),(1643,13490077833),(1644,572024230469156911),(1645,51131653275669),(1649,4169459613796068098093),(1653,4685981958111276752969),(1660,125905893957768),(1667,1819489987679658030),(1671,8855464099249048592480),(1680,127006882062436),(1683,51130982113313),(1685,508942495712141344),(1690,972888033719779463),(1693,1581152),(1695,1837530776884461600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711343 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x61400880a50301 0x5842ac41818ea6 0x7841f98180832b 0x3c123836f04d6) (w 0xffc0f7803a8303 0x15c401dc0c101a2 0x1d5c00781810ea6 0x318c0a541818e9a)) (q (w 0x65401d87528297 0xee00781810ade 0x17410381fb17c9 0xec3e783ff030a) (w 0xee00781810ade 0x11a202ec14b0d41 0x12cc642840b0aea 0x1741b281e913b6))) (q (q (w 0x2e4c0a5c1e10562 0x91c56281ed04d6 0x1efc066800f0ade 0xee0c0803b0f7a) (w 0x5260a981490a19 0x28da04cccad0131 0x53c0a689170766 0x81c0c9414d8132)) (q (w 0x5345504153848e 0x3ec01d8726829b 0xb342b0805c8077 0x224417b81db03f6) (w 0x174a07dc71905fa 0xb4c456889b13b6 0x34ac02e418182da 0xab40c087cf0ac2)))) (q (q (q (w 0x5b438c80fb0566 0x616128826881f7 0x32140c9c3f908d1 0x276c0f48bbb0966) (w 0x6141568c6306ca 0x2c1445685350c2a 0x1efc2b882d31602 0x3c12380fb0f7a)) (q (w 0x54c29a820c81f7 0xffc1698037115a 0x40439d87350e7e 0x3c1b7803b01f6) (w 0x162c31381de806f 0x15a42a283ff014a 0xee3a9800f048e 0x15a410388a517c9))) (q (q (w 0xec3ab40a5801e 0x89c36d87ce8077 0x3042b086651a0e 0x4d4531816d01a2) (w 0xe0a01dc2470076 0x5c0608a6703ca 0x3c123889104d2 0x145c303827081f7)) (q (w 0x16e421188371726 0x77c11583ef07f2 0x1aa435084b70c4e 0x91c2b485450cc6) (w 0x7cc007858b185a 0x12dc12385450d42 0x3c2c58c2d0ad2 0x76e0ee8ce2826b))))) (q (q (q (q (w 0x3ec0ed827f0269 0x1efc2c58545185a 0x15a4123803b0f7a 0x9a201dc00f006e) (w 0x61a062c247018a 0x44123826b029a 0x3140a486a10d16 0x197c61683ff18ba)) (q (w 0x317425b8c2d0d42 0xffc008858b014a 0xec39d87350e7e 0xde00780370ad2) (w 0x4941bf8035020d 0x92c39084bb09ca 0xd633e83ff04d2 0x26cc0b5822b1999))) (q (q (w 0xd406084bb18a2 0x1aa442c83770d9a 0x1a943538663104a 0x8ac2de40358d42) (w 0x1af44e185270dfa 0x197436286ab07fe 0x296089800e8077 0x99c00b803b0b01)) (q (w 0x10ba01dc2690182 0x1a1c28c85d51772 0x2ee44f540c5830e 0x148c2de85d50456) (w 0xe437e83110a4e 0xec02a89b306fe 0x9a400b80c1018a 0x18241248bcb04ce)))) (q (q (q (w 0x18aa01cc3ff006a 0xe201dc59109ce 0xd4304803b014a 0x160421483988073) (w 0x30413380170426 0x149c66740fb84d2 0x99c07d80551366 0xfa427084e70b9a)) (q (w 0xe42c982af0592 0x13ba01cc3ff001e 0xe61ff803910ae 0x26635281610131) (w 0x6e02c801b1365 0xe40f782b10131 0x1af202cc59307fe 0x61c1d686870d86))) (q (q (w 0x149c2394125938a 0x9ac00d81250852 0xb2427084e70b9a 0x7bc0528099055e) (w 0x3c14983e907fe 0x1d4c066803900b2 0x634170401b806e 0xd9c5d983fd0f16)) (q (w 0xdc00d836f0ae2 0xeac35e401b801e 0x1d8401084e70d92 0xffc4758067151a) (w 0x1374118403982da 0xe43a9405994ee 0xe42b887528073 0x6e3ab800f0036)))))) (q (q (q (q (q (w 0xe61a4805506fd 0x249c2ca84e101f5 0x12f401a86090492 0xffc01c858b18ba) (w 0x26201ac00f0ad2 0x12f462e80350526 0x3c2b483ff0b16 0xec401040358ea6)) (q (w 0x162c4758a8d07d2 0xd43a9816d001e 0x1d3401b801b0eae 0x30bc620401b8e4e) (w 0xd6c3654021819a 0xfc1e140358d7a 0x6e00d800f0026 0x6a01bc5fb0ecd))) (q (q (w 0x89400dc7450ca6 0xe40af801a8073 0xe632987828037 0x9b202ac3c90fa1) (w 0x19e00785a3060e 0x2662a386850a91 0x19e2c581db00cd 0x29601c8b8b03a1)) (q (w 0x1ea207dc5cb188d 0x49605e80d51716 0x64a00dc01b0e4d 0x54c0f48c850c0e) (w 0xbda09ac9db06ca 0xab412688dd028a 0x185429a813518c6 0x4d6123887d05a6)))) (q (q (q (w 0x17342e883650131 0x100402c40998b16 0x943d9405982d6 0x1e820a2c00f0f76) (w 0x52600787a3004a 0x1df20a6c11b001d 0x1d320b5c771007e 0x19043db418d804a)) (q (w 0x1f3401f87b28327 0x77607887b883b7 0x1d2a0f2c6550e89 0xfc3c141ed8236) (w 0x16c02c41ef8f1e 0x1ebc01f87be80b3 0x1d14328801a80b7 0xbc0e8401b8636))) (q (q (w 0x28dc0cb86cc83e7 0x1c9a0cbccad139a 0x784417401b8036 0x59c0cb420991ba) (w 0xacc17a8afc841b 0x22442f188dc8427 0x1dc45078774842f 0x23a210cc76d0eee)) (q (w 0x216441282470472 0x2bbc11585bd1372 0x1b5c3528423146e 0x88634e86ab0d4e) (w 0x882111ca610431 0x1b3c14b42218346 0x1a6428186df088a 0x1c6400c80d10d26))))) (q (q (q (q (w 0x229c29a8bd50352 0xb5c3fb84e11392 0x47c01e4225812e 0xd3c11c85090242) (w 0x26e40438a37034e 0x19dc34886c30a32 0x1a34347840507f6 0x3040c380c50d0e)) (q (w 0x99c1348581002e 0x182401d82491796 0x5e11082250562 0xee21180c70b79) (w 0x17543128b6303bd 0x229c01d83950daa 0x64115844518c6 0x57469380030002))) (q (q (w 0x33441783b5030e 0x1a9c36b86dd048e 0x1a84345869d0d56 0xf632987b88077) (w 0x86401e8c0d0ea1 0x20dc3038a00810f 0x16dc2dc822b07ea 0x1a7435986ab0846)) (q (w 0xb6c2768630818f 0x16240638393072a 0x1bcc359803b010e 0xee00b86a70d3a) (w 0x175427684250da5 0x1a6434b86df0dc6 0x229c29a81a90d26 0xb5c61683cf1392)))) (q (q (q (w 0x25e3048249012e 0x1ebc3dc88130ee5 0x2f405287510f2a 0x16241498bcb04d2) (w 0xec1248097010e 0xfec4e24017802e 0x54c30384e70b72 0x164c29581e913b6)) (q (w 0x250469087428077 0x16bc01d87510446 0xee00b81f70c42 0x16e464283a908d1) (w 0x25e2c989db02a6 0xc00081070935 0x1bcc3448683030e 0x33413584ed0dd6))) (q (q (w 0x25c04385ad0782 0x45c2e686070c62 0x7dc2c9803b06ca 0x5e31085af002e) (w 0x2b0458a82b911b9 0x229a01dc247019a 0xac413440878bae 0x28dc69f40978492)) (q (w 0x68c04b86a70d4a 0x22e2083c0cd02c2 0x23740a580f90982 0x91c0668b15105e) (w 0x174400a88228243 0x45c9818301ba 0x29c32f40018006 0x5740298abf02ae))))))) (q (q (q (q (q (q (w 0xe942de822b03ea 0x1ac406683ab075e 0x1bcc41b8c4309da 0x1a8434e86ab0d4e) (w 0x4a2001c0cd012e 0x33455f80158062 0x60e290826a8297 0x60c2e882630a59)) (q (w 0x8ac04185bd02b2 0x60c2de4083880e 0x197c04880930496 0x7d40ae805302ae) (w 0x12ac25a831f0106 0x181c3178ab90962 0x1a840008003072a 0x19d435386dd0d82))) (q (q (w 0x1a7435586a50cce 0x25c41280cd012e 0x540914001819a 0x562c880008007) (w 0x1eba041c0a50f29 0x48400a40398072 0x56083801b002e 0x197c26780a702ad)) (q (w 0x14c0488abf0886 0x16dc0fa815d0a4e 0xf1458a826b0456 0x18c42e685cb190a) (w 0x20941cb83930c5a 0x1a7435086e90d56 0x600080970d4e 0x2029c1d10f45)))) (q (q (q (w 0x41c0908015019a 0x28e200ac01b002e 0xb640cf8b93045a 0x28a048c24703d2) (w 0x2e4c02f4093880a 0x33641cc85cd0ce6 0x1a0c22a405f86ee 0x7ec2dd89b90ce6)) (q (w 0x2734094814b00be 0x24404981611582 0x33402fc5930852 0x1d4436c87468123) (w 0x16dc293844300a6 0x28e26e8039078a 0x2962ba8a470b6d 0x5c13580a308d1))) (q (q (w 0x14c36c87508147 0x28c05e80d50106 0x181c31884dd014a 0xe42e685c90b96) (w 0x164c0488365022e 0x5600d8017002a 0x1a9c2ce83cf1a7d 0x8aa00bc161012e)) (q (w 0x16dc2dc86ab080a 0x68c04b84230d3a 0x1e7c3ad87c68107 0x24632281b30f6e) (w 0x28f200bc0170105 0x1bfc356822b0af6 0x10141f883fb0dc2 0x314343868f0d16))))) (q (q (q (q (w 0xb7414c82171122 0x3440608087039e 0x5ac123801701aa 0x5e00781db0122) (w 0x6cc3db80b30f3d 0xec0b540838c8a 0x76c00b851f0106 0xfc6684017801e)) (q (w 0x1c64336403b8072 0x3e407a81610252 0x81c46e80930416 0x244049c16b048e) (w 0x3c01d801703b6 0x147c04180928123 0xec00b81db0122 0x6c00a80cd001e))) (q (q (w 0x174c45640158e8a 0x104c35f401785a6 0xe3415240839266 0xbcc2e988a68123) (w 0x2461c688dd0122 0x2b0200ac31b0029 0x5441a409381e6 0x1dfc32987948147)) (q (w 0x1e1408a8772814b 0x2f425f89de814f 0x3cc26e81230a12 0x11fa059ca190db2) (w 0xc342df838b170a 0x9a422184bf0556 0x270c12580ab0192 0xc02880d301e6)))) (q (q (q (w 0x1d2406a81290246 0xdc3a3835d0166 0x15c3a987510e96 0xb3c094403782da) (w 0x104c35f805100fa 0x1ed43de81251266 0x193c38f40c18f36 0x20bc0bf81c10482)) (q (w 0x276c17d8169023e 0x6140ce82ad002e 0x91c16988ad1606 0x346005874c818b) (w 0x122420c893519ad 0x1d1c1ae87430e9a 0x304062874b0182 0x5400d80370ea2))) (q (q (w 0xfc3e740378146 0x87c33640c18f6a 0x24400180ff05a2 0x2cc3d680d50252) (w 0xfc3cf816d0e32 0xf640b54091801e 0x3c0ed85fb0122 0xdc06087d50326)) (q (w 0x5400d800f0146 0x131c28183ec802b 0x1c644e58443088a 0xde06a80330032) (w 0x2460e182d918fd 0x92c05480ab03f9 0x28e01880d31386 0x1d22049c0931431)))))) (q (q (q (q (q (w 0x24c007856b006e 0xd745a48742806f 0xc8c0618996818b 0x16bc3a38037018a) (w 0x8fc0484037801e 0x1e040bf805100ba 0x20bc38c812901f2 0x58404b8ac1084e)) (q (w 0x3c43c04051819a 0xaf43c040918ca2 0xc4264819a8187 0x3340b08ac10252) (w 0x1d4c04980510186 0x5401b875305be 0x1fda01bc7510036 0x4a2028c181055a))) (q (q (w 0x5b406a87df0146 0x1443a380b30e92 0x6c00a803702da 0x30bc38c40378ea2) (w 0x3543ed80330032 0xc82019c0d100a6 0x3240c38443099a 0x34c4e180a90156)) (q (w 0x35409181290062 0xf601e83228063 0x2d2440a86530ee5 0x15ac019803d0a36) (w 0x1d1c1ae800f0b5e 0x77432987868067 0x48c07c805c807b 0x172c2958097029e)))) (q (q (q (w 0x3742928443088a 0x3543ed88d3007a 0xf606880530122 0x1d4c01e864f014d) (w 0x2192019c7470066 0x22b4097819d09ba 0xc6c019403d85a6 0x6c00a8751006e)) (q (w 0x44c3a5800f03da 0x6c3a34015801e 0x5406682088067 0x179c31c8744806f) (w 0x7643a181b30df2 0xc6c3a8835d0bf6 0x5601b80150066 0x543b285a10e95))) (q (q (w 0x21042054015801e 0x41c25e80b500be 0x58447289cd00ce 0x540078565019a) (w 0x3c0f688350036 0xce18d800f04f6 0xde3c980050f21 0x299a028c0d10149)) (q (w 0x840a780190192 0x1a843ed8247076a 0x8242cb80d5012e 0x14402980d5048e) (w 0x45c02a863080bb 0xc449e87fb17be 0x131426681e11286 0x92c05480c904d2))))) (q (q (q (q (w 0xc55f80971386 0xe06a812901a6 0x19c06383a503bd 0x2712018c0d50b16) (w 0x17243038a69074a 0x2d41b284bd0816 0xc606a80670062 0x429381f90815)) (q (w 0x26444f8031127a 0x57441a858b00ce 0x17422c80030042 0x14402980d5012e) (w 0x159466587528003 0x7ca000c001001e 0xe22f8039000a 0x7ba000c00f0002))) (q (q (w 0x116400080218076 0x282000c00f0006 0x326c1a886310b92 0xc6c000400385a6) (w 0x600a801b0066 0x1c9a00ac0130ead 0x142b640018002 0x6e421c82f08037)) (q (w 0xc624485fb0282 0x6dc3c9856f0f61 0xce000800f1766 0x1ed4438802d162d) (w 0x12bc40383590e9a 0xcc1b7807f01d2 0xce00085fd0366 0x21c408686f506d5)))) (q (q (q (w 0xf7c3a687b50402 0x17f46068b49070a 0x193c3e440398002 0xce019803b8f76) (w 0xce01980390075 0x26741b880e90f61 0x3c2b585af0002 0x4c59b81c68077)) (q (w 0x1d343c9807500fe 0x30345a4838507be 0x400785fd0366 0x23c209832680a3) (w 0x4442ff807f0b1e 0x1443dd87b306ce 0x16bc2b888070076 0xce000800f0066))) (q (q (w 0x1fc3a584190e99 0x1fa4525403b8002 0x1ef41ae89330016 0x1fc403803b0f6a) (w 0x3c4cd800106de 0x13cc042400b8ea2 0x30b201dc9f90172 0x67403b85550b12)) (q (w 0xb4c10988ad0a6a 0x1de4329878b00a3 0xfc28d864f0182 0x1502029c5fb001e) (w 0x19445fa878502fe 0x1d2c02987bd0ee6 0x2e3a8800b0066 0x1ec402ac07f0105)))))))) (q (q (q (q (q (q (q (w 0x16bc000899d1a1e 0xff202ec00f0ad6 0x1e5401d87910a86 0x15c400081b50b5e) (w 0x1d2c0da80a5001e 0x2c2b8803300ba 0x2e3a88001001e 0x5da019c07f0831)) (q (w 0x424684310972 0x1dd40c5876e8077 0x40db80330eda 0x47406b8aea8067) (w 0xb4c29a82470002 0x53401d803300bb 0x10c611403383ca 0xcc3a9403b888e))) (q (q (w 0xce3a687510e96 0x14cc54781bb050d 0x6cc08886e502e6 0x4246800f007e) (w 0x16bc177874300bf 0x19e3a587510066 0x19c00581350e8d 0x4019875100aa)) (q (w 0x5d401d400b8e96 0xce000848d00be 0x1d2c0a6800b03c5 0xe4029400b8e9a) (w 0xe63a8874b0016 0xfc02880330e85 0x1d1428d85fb001e 0x2c01c85af0e96)))) (q (q (q (w 0x1d2c0a687510ca6 0x3c017800b8e9a 0xce00580050e92 0x201cc02f001d) (w 0x3a43a1403b8602 0xd54195825e80a3 0x14e3a5835d0662 0x1d0c08880430271)) (q (w 0x121c21884b918aa 0x3c01780010e96 0x3c01c81ec8087 0x14f4095803280bf) (w 0x10e3a2805f0086 0x10a02fc0390e95 0x244c28640678ca2 0x1d63a38451097e))) (q (q (w 0x10c40038c5502de 0xcc033805f090e 0x14c00080430a7a 0x1ec201cc0390002) (w 0x5c5fa852b01f6 0xce4096838d02fe 0x84c59f85350292 0xdc37b880b05a6)) (q (w 0x13fc0098001023a 0x3c01c853d0066 0x4416a80868087 0x17ac27289c70ae2) (w 0x46169800f0066 0x27c2638153106d 0x4142b883ff06ee 0x216400881490f6a))))) (q (q (q (q (w 0x84c581887d0a6a 0x7ac01b880b05a6 0x4c000811d0086 0x14f401984ff048e) (w 0x16c2008c00f0072 0x70c00b821d0406 0x464082817f071a 0x2cfc0ce87a1025a)) (q (w 0x202c169821310fa 0x474008807f0dee 0x4c29e80330002 0x4600782470072) (w 0x1d1200bc00f0236 0x44012835d007a 0x3c29e80330072 0xe434f4011802e))) (q (q (w 0xe7c0a18c06802f 0x295c20f81d7159e 0xbfc11f8237060a 0x5c40e281c9035e) (w 0xd54525813d005a 0xd744268b31070e 0x12440da807f160e 0x40088017004a)) (q (w 0x4c29e803309fe 0x92008c00f0072 0xe4008801700a2 0x4007853d0066) (w 0x5e0b281968023 0x46c016c05f0d3d 0x1743a24033801e 0x1d0c01684590066)))) (q (q (q (w 0xb407380008067 0x1a0400c865e806f 0x3242e784450d42 0x22c406d82090562) (w 0xdc3a485ef0992 0x443a882470a8a 0x5bc32880748033 0x121c218800718aa)) (q (w 0xcc0168019004a 0x152a003c00f0002 0x1c00780110ca2 0x3c016811b0066) (w 0x66246874c800f 0x1d0c01980071a75 0x2745898a44800f 0x1d240be837511ce))) (q (q (w 0x444007803f0396 0x308c0ad85ff00de 0x1c000849100fe 0x1ea2019c4ff005a) (w 0x44400887a702a2 0x1c2ff806f0922 0x196a01bc001005a 0x239c26e85c30842)) (q (w 0x308c0ad8033006e 0x124403f8139017a 0x401680070222 0x202415a86b88067) (w 0x4e40ad80bd0066 0x17fc248807f1846 0xb400080070222 0x127c098825c8067)))))) (q (q (q (q (q (w 0x4401284870076 0x1c08885ff001e 0x22ba01bc02d0002 0x4442ff801102aa) (w 0xe60168001000e 0x4e40ad80bd0d71 0x1c08885ff1846 0x1d3201dc02d0002)) (q (w 0xea01ec033006e 0xf401c8809056a 0xb400080070222 0xdc00c8033006e) (w 0x6601680010066 0x22bc3d684870075 0x4122825b1802 0x3c016803f000e))) (q (q (w 0x12340b94033856a 0x2c2c0b1805b0e4a 0xcc14582cb05ee 0x116400c81ef056a) (w 0x4442ff800f007e 0x660168001000e 0x2743f28cf90e09 0x5f40818241083a)) (q (w 0x3c00881cb008e 0x44403f83591846 0x6401685ff0002 0xdc2a58033800e) (w 0xee00c8011001e 0x15943ca80330f79 0x3c01d800b0ad2 0xce00c802d08b2)))) (q (q (q (w 0xac006850f17d5 0x104c61181390722 0x4442c7807f00da 0xb400385ff0002) (w 0x9e4007803300f2 0x640168001000e 0x51401b82ba8067 0x3c24684870922)) (q (w 0xb422c80110002 0xa2a00cc0330032 0x8fc0e480290606 0x1fc09c8c230bfe) (w 0x132433040298222 0xa43a987490e2a 0x1ec09c8baf09b6 0x4442ff807f00de))) (q (q (w 0x6401680070002 0xcc04680248067 0x44000800f0067 0xde00c8007005a) (w 0x308a014c81d0051 0x1ef401485e90606 0x1c01680010022 0x6b4253403b8032)) (q (w 0xa401d8b29115e 0xdc00581510f7a 0x1c088801108b2 0x2e00c802d0002) (w 0x5d4611807f0071 0x64003802d0002 0x2c01987be806f 0xfc0088001006e))))) (q (q (q (q (w 0x64003800f005a 0x121c248818c8017 0xb4005848d001e 0x8dc67c400b8002) (w 0xd641b881ab0a9a 0x44248807f0052 0x1c08885ff001e 0x2c00c802d0002)) (q (w 0xce243808c8053 0xcc0a280250575 0x44000800f0052 0x64003802d08b2) (w 0x123401b40078016 0x6000802d000e 0x105400481d303fd 0x10c424382c30d6a))) (q (q (w 0x11f4470800105f2 0x4442ab40078002 0x1e00383c28013 0x1c3aa80010669) (w 0x75c00080d8800f 0x9c1a3832f0017 0x17ec28d83b90322 0x57c0e6400f8002)) (q (w 0xd7c69a401185a6 0x419482eb0906 0x166c0f882fa8033 0x51c16985c5041a) (w 0x3c39a83a30e72 0x1cbc01f873f0c9e 0x3e01787330032 0xb4c15b80f304b1)))) (q (q (q (w 0x32b43b140258b16 0x1cd41bb88590b8a 0x1cfc39682d30e76 0x9e0178733007e) (w 0x9456f85fb0e71 0x135c24084490266 0x10c439680271716 0xbc399803f0e7e)) (q (w 0x77a013c0010e76 0x30b462e86a5002e 0x5e1ff858b097a 0x112400b8bf70e71) (w 0x1cd413b83d509d2 0x9c17786531932 0x1054007873b0202 0x64397803f0e7e))) (q (q (w 0x4003802f0e66 0x9e0778352801f 0x1c399800f0e56 0x9d2007c001005e) (w 0x185c55d4029889a 0x1d1a016c2570102 0xa430f40198032 0x171417b40298002)) (q (w 0xaac327874505a6 0x177c2f380291932 0x10542be820f15c6 0xa601781ed0002) (w 0xa82016c0010059 0x146c552802d17ee 0x10c420a8b510bf6 0x440f6402d8002))))))) (q (q (q (q (q (q (w 0xce0078019005e 0x2fc273817b0069 0x5c4e68a8d0196 0xffc0b081a3032a) (w 0x5e017843b0f16 0x326413b80bd0329 0xb420a851f002e 0x1c01480e10002)) (q (w 0x5e019800f0032 0x13740798a1d037d 0x2a34091823d00e2 0x3ac0b08725001a) (w 0x13a413b8059017a 0x3040108c990102 0xb4019801703de 0xbc00380190052))) (q (q (w 0xfc218800f082a 0x4013400f8002 0x3e1e1800f0e86 0x5e00782a70ea9) (w 0xdfa007c00f0ea9 0x1cba00cc54f139e 0x1cec21586ef15e2 0x18fc3a6873f0c92)) (q (w 0x1ce421d84150c96 0x1d2c0038001003a 0x2202010c00f002e 0x420a83291906) (w 0xd84108836c804f 0x94c2c28471058a 0xa600084150be6 0x1e543b68c250159)))) (q (q (q (w 0xd1445d8778805b 0x1f22019c4e519d6 0x13940b08033151a 0x1eec10a87728067) (w 0xa401680330f7a 0x740038649004e 0x192c00b874b0042 0x9c54f402d801e)) (q (w 0x159c1ff8018804f 0x192420a863f0f9e 0x1df200cc001068a 0x1c00c863f0052) (w 0x1d2c010802d004e 0x1efa003c00f002e 0xb432580070c7e 0x18fc3e64007801e))) (q (q (w 0x3c00e802d000e 0x3e0328784800f 0x2200bc001019d 0x2600085ff0d6a) (w 0x7040e2870b1021 0xaac2cd40198362 0x9e11980408043 0x3406f88f10e61)) (q (w 0x2f401582330082 0xf841868361057e 0x15f4571820f07aa 0xa60008415000e) (w 0x6f4526817d1291 0x6d403f804d038a 0xae2488001082a 0xb600680730379))))) (q (q (q (q (w 0x13fc17780290cad 0x1c00987548053 0x1ac01540298052 0xae27f87270002) (w 0xd8415f80270059 0x2b8c39683d50702 0xac2cc82c70ca2 0x1d2c0008415000e)) (q (w 0x13fc0358656804f 0xa401380070026 0x1e32013c7270002 0xa4013873d00d6) (w 0x214c1b040278002 0x2b8c01683d500d2 0x420a838117ea 0x4c17784ff0cae))) (q (q (w 0x1d54013801b000e 0x1ac00287808027 0x9c3938001000e 0x1c3a440138026) (w 0x4c3a184270037 0x400382888027 0xc342648668804f 0x186c29b853b07c2)) (q (w 0x2ac40008415004e 0x4c00d80050e96 0x6e00082728027 0x9da013c00104e9) (w 0x406f40298002 0xb600080e28057 0x3aa019c00101c9 0x412940358002)))) (q (q (q (w 0xe60008254806f 0xcea01dc0011931 0x41b0403d8002 0x106000842c807f) (w 0xa72021c0010879 0x405d40478002 0x146000846a809b 0x123a029c00108f9)) (q (w 0x427440598002 0x176000855680b7 0x66202fc0010b49 0x42d340658002) (w 0x1a600085a880cf 0x1172036c00108cd 0x435a406f8002 0x1ce000834680e3))) (q (q (w 0x1aa03ac0010829 0x400f406b8002 0x1de00083c6803f 0x63a03cc001015d) (w 0x40c4407b8002 0x20e00080888103 0x11c2042c0010b09 0x431a40878002)) (q (w 0x23600081088113 0x3ba047c001016d 0x416040918002 0x6000813a8127) (w 0x18ba009c0130e99 0x4a04bc6070956 0x1c34f40998c9e 0x26604c8752813b)))))) (q (q (q (q (q (w 0x1bec2db8cc5087d 0x20dc33183f9061e 0x172c30383410342 0x79c3f386230bba) (w 0x27e2c58c2d05a6 0x12243a885650049 0x26400981e30143 0x4c04a87548147)) (q (w 0xa051c0a3012b 0x79c3a481a1013e 0x1c28f82d30bba 0x4a001c0990b16) (w 0x16bc1b3800303c6 0x1d4422c80a30132 0xe40134003812a 0x2c1d0402783ae))) (q (q (w 0x154c2aa8363035e 0x6bc013400b8bf6 0x69409f40278086 0x17ec3f8800b004e) (w 0xef419b802311ae 0xc400380750a6e 0x2642d780130c42 0x274001851b00e6)) (q (w 0xc00380148007 0x754009400b8eaa 0xe3a180030016 0x1c398801900d9) (w 0xc043808500ea 0x1d2c2ff836c800f 0xfc0d58007000a 0xc0428075006e)))) (q (q (q (w 0x1c00f8002800f 0x17fc0498744800f 0x2740038003010a 0x28bc30e80888007) (w 0x238403884310396 0x1c9c243800300a6 0x1e3a4874b0ea6 0x1d14005c0570e85)) (q (w 0xbea003c74d000e 0x59c1068b0b0b56 0x49c381401385a6 0x2fc0ca8cad0196) (w 0x243934019832a 0x11c00640098c42 0x7c004402380be 0x1ec00d40098e92))) (q (q (w 0xb4032401b806a 0x24400d89e1001a 0x1d2c00480068037 0x17fc01b801a8013) (w 0x243c087830037 0x1443a34007800e 0x4dc087810b001a 0x1ca445b848700e2)) (q (w 0x1c3938053097e 0x1d343a587490016 0x1d2c3a4801b0e8a 0x22403b82ec800f) (w 0x26001807f0922 0x8400480130e8d 0x1c3a187270876 0x1f5c3028c9a8013))))) (q (q (q (q (w 0x25c66d8c470b96 0x1d32005c2d3099a 0x1d1400382430012 0xa8c04081d6800f) (w 0x34015804d0052 0x4041803f0112 0x62ff80910e4e 0x1d2c3a28007003e)) (q (w 0x187c3288586800f 0x2382004c0030076 0x204004844d161a 0x11dc1b9805900b6) (w 0x17c1e88cd71552 0x86a009c0510076 0x2bcc27e81d707c6 0x26004860d0c1e))) (q (q (w 0x13c11781790615 0x164154844d03ae 0x1ac51983a715e6 0x12407b83d10862) (w 0x335c028800d0026 0xec02f84d30286 0x6c1eb838e8037 0x1141e8800911c2)) (q (w 0x34009804901ee 0xec02f8cd700a2 0x24404980228013 0x1e200dc0370bfe) (w 0x58409180bd1352 0x2407982cb0e86 0x18842418aed0026 0x58400c40098036)))) (q (q (q (w 0x6c00487430e8e 0x32ca004c007002e 0x1040478047124a 0xec03580370bfe) (w 0x1d3400487488027 0x1c03580608013 0x4c3a140178012 0x1c00480170876)) (q (w 0x15d433540078e9a 0x1c3a540098632 0x4e088805c800f 0x1d5200bc437000d) (w 0xf200cc00704f6 0x22042ed80590c3a 0x6432487528037 0x86031877a8033))) (q (q (w 0x1e02011cc25000d 0x1400c80170096 0xa6c3e24027800e 0x16343b240298006) (w 0x157c664402b862e 0x16343e5402d89ca 0x64272802f005a 0x116401380210052)) (q (w 0x11640154029800e 0x9c01080290f56 0x1c2728459000a 0x1c400d40218032) (w 0x7439c87990037 0xa603e8a22804f 0x6400384e51091 0x2a34013402b85a6))))))))) (q (q (q (q (w 0xac39c849d02ce 0x6400e800709ca 0x3c24e801a804f 0x16bc00380270e5a) (w 0x6e010801d0032 0x3f4011834b0f11 0x7400c80070036 0x10ac3cb401b8042)) (q (w 0x743ba87c10736 0x2cb43bb40238006 0x74076842b0e72 0x1c5c014850a804f) (w 0x7c3b640298736 0x10ac45e80290057 0x139401189d9067a 0x1dac04d800e8047))) (q (q (w 0x1dda007c01d000e 0xaa00ec01d003e 0x7421580230932 0x16bc0b0843b001e) (w 0x64010801b004e 0x1394465400f800e 0x180410285ed0f02 0x1c22c80190042)) (q (w 0x33243b7401b801e 0x1e942af84e50036 0x8430082050bda 0x3c00384590032) (w 0x193400b400f8006 0x9ec0584017801e 0x5c0078007000a 0x1e17180058e9a)))) (q (q (q (w 0x1f5a007c0550009 0x28a421f859108d2 0xc54005837b0012 0x943a8800f0e8e) (w 0x12342b582d30e92 0x1d543a1872700de 0x1427f874f0e96 0x2522001c003000e)) (q (w 0x1a40068b570a1e 0x4c04680670066 0x188424685ff0222 0xc177874b000a) (w 0x2400087328013 0x6002864b0006 0x28420d807d1459 0x1c5400380050912))) (q (q (w 0x1d1a001c0070fc2 0x1d0c00080030022 0x7c00040038eaa 0x192c00240018006) (w 0x140f1874b0002 0x116404580048003 0xbc0f680018002 0xe3aa8001002a)) (w 0xc31f80010ead 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h14 h15 h20 h28 h44 h58 h59 h62 h64 h79 h92 h116 h122 h128 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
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
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u84 := (R (R (R Z3963 u15 15) u20 20) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u53 := (R (R Z3975 u15 15) u79 79)
  have u117 := (R (R Z3976 u15 15) u79 79)
  have u126 := (R (R (R Z3979 u15 15) u62 62) u79 79)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2711343 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u21 Z1141 21),Z2029,Z3052⟩,⟨Z189,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2250,Z3428⟩,⟨Z532,(R u128 Z1641 128),Z2437,Z3818⟩,⟨Z901,(R (R Z1844 u44 44) u164 164),Z2792,Z4068⟩⟩,⟨⟨(R u65 Z64 65),Z1191,Z2064,Z3211⟩,⟨Z404,(R u85 Z1482 85),Z2269,Z3521⟩,⟨Z576,(R Z1735 u33 33),Z2548,Z3910⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2839,Z4114⟩⟩,⟨⟨(R u65 Z117 65),(R u84 Z1227 84),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u128 (R u126 Z3292 126) 128)⟩,⟨Z462,Z1537,Z2330,Z3641⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),Z1771,Z2604,(R (R Z3964 u15 15) u79 79)⟩,⟨(R (R (R u84 Z1037 84) u92 92) u116 116),Z1958,(R u128 Z2894 128),Z4141⟩⟩,⟨⟨(R Z167 u20 20),Z1288,Z2188,Z3322⟩,⟨Z489,Z1580,Z2385,Z3703⟩,⟨(R u14 Z790 14),Z1801,Z2649,Z4041⟩,⟨(R u21 Z1081 21),(R u101 Z1997 101),(R u121 Z2940 121),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1154 u151 151),Z2034,(R u57 Z3118 57)⟩,⟨Z332,(R Z1389 u92 92),Z2254,Z3489⟩,⟨Z541,(R u128 Z1648 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3824⟩,⟨(R u84 Z920 84),Z1866,Z2806,Z4072⟩⟩,⟨⟨(R u65 Z69 65),Z1202,(R u57 Z2076 57),Z3231⟩,⟨(R u1 Z420 1),Z1496,Z2274,Z3545⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1752,(R (R Z2562 u58 58) u178 178),Z3923⟩,⟨(R (R Z959 u17 17) u20 20),(R u37 Z1908 37),(R Z2853 u117 117),Z4120⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1242 57),Z2156,(R u128 (R u126 Z3301 126) 128)⟩,⟨Z469,(R Z1547 u78 78),(R u14 Z2342 14),Z3649⟩,⟨(R u14 Z683 14),Z1775,(R (R Z2616 u59 59) u179 179),(R (R Z3970 u15 15) u79 79)⟩,⟨(R (R (R u84 Z1041 84) u92 92) u116 116),(R u37 Z1969 37),(R u57 Z2923 57),Z4150⟩⟩,⟨⟨(R u84 Z175 84),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨Z501,Z1597,Z2394,Z3749⟩,⟨Z794,Z1811,Z2655,Z4049⟩,⟨(R u85 Z1103 85),Z2009,(R u121 Z2944 121),(R u85 Z1103 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1166 85),Z2044,(R u121 Z3143 121)⟩,⟨Z365,Z1393,Z2258,Z3498⟩,⟨Z548,Z1724,(R u128 Z2480 128),Z3868⟩,⟨(R u84 Z924 84),(R Z1870 u116 116),Z2814,Z4103⟩⟩,⟨⟨(R u1 Z90 1),(R u84 Z1214 84),(R u121 Z2093 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z437 65),(R u14 Z1506 14),(R u37 Z2287 37),Z3560⟩,⟨Z609,Z1756,(R (R Z2567 u58 58) u178 178),Z3929⟩,⟨(R u84 Z970 84),(R u37 Z1913 37),Z2869,Z4125⟩⟩,⟨⟨Z141,(R Z1256 u17 17),(R Z2166 u122 122),(R u128 (R u126 Z3305 126) 128)⟩,⟨Z473,Z1558,Z2356,Z3665⟩,⟨(R u14 Z688 14),(R Z1787 u33 33),Z2639,(R (R Z3974 u15 15) u79 79)⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),(R u57 Z2927 57),(R u85 Z1060 85)⟩⟩,⟨⟨(R u84 Z179 84),(R (R Z1337 u92 92) u122 122),Z2205,Z3357⟩,⟨(R Z510 u78 78),Z1608,(R Z2408 u15 15),Z3756⟩,⟨Z820,Z1821,Z2664,Z4055⟩,⟨(R u85 Z1108 85),Z2019,(R u121 Z3028 121),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1170 85),Z2054,(R u128 (R u126 Z3198 126) 128)⟩,⟨Z400,(R u21 Z1462 21),Z2263,Z3505⟩,⟨(R Z560 u79 79),Z1729,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3903⟩,⟨Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2826,Z4107⟩⟩,⟨⟨(R u1 Z103 1),(R u84 Z1220 84),(R u121 Z2106 121),Z3252⟩,⟨(R u65 Z449 65),(R u14 Z1517 14),(R u101 Z2313 101),Z3613⟩,⟨(R Z615 u92 92),(R Z1761 u97 97),(R (R Z2591 u116 116) u122 122),Z3933⟩,⟨Z981,(R u101 Z1935 101),(R (R Z2881 u64 64) u184 184),Z4133⟩⟩,⟨⟨Z156,(R u121 Z1274 121),Z2170,Z3317⟩,⟨(R u14 Z477 14),Z1571,(R u126 Z2372 126),Z3689⟩,⟨(R (R u14 Z696 14) u142 142),Z1797,(R Z2644 u116 116),Z4034⟩,⟨Z1076,(R u101 Z1987 101),(R u121 Z2936 121),Z1076⟩⟩,⟨⟨(R u84 Z184 84),Z1341,Z2219,Z3388⟩,⟨Z520,(R (R Z1630 u64 64) u160 160),Z2420,Z3774⟩,⟨(R (R Z825 u78 78) u79 79),Z1834,Z2769,Z4061⟩,⟨(R u21 Z1130 21),Z2023,(R u121 Z3038 121),(R u21 Z1130 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u21 Z1142 21),Z2030,(R (R (R Z3102 u92 92) u116 116) u122 122)⟩,⟨(R Z270 u5 5),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2251,Z3430⟩,⟨(R Z533 u15 15),(R u128 Z1642 128),Z2439,Z3820⟩,⟨Z903,Z1848,(R u126 Z2796 126),Z4069⟩⟩,⟨⟨(R u65 Z65 65),Z1192,(R u57 Z2067 57),Z3225⟩,⟨Z405,(R u85 Z1487 85),Z2270,Z3522⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1737 u33 33),Z2551,Z3914⟩,⟨Z956,Z1905,Z2849,Z4115⟩⟩,⟨⟨(R u65 Z118 65),Z1232,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u128 (R u126 Z3293 126) 128)⟩,⟨Z463,(R u126 Z1539 126),(R u14 Z2333 14),Z3642⟩,⟨(R (R (R Z666 u69 69) u78 78) u79 79),Z1772,Z2610,(R (R Z3965 u15 15) u79 79)⟩,⟨(R (R u84 Z1038 84) u116 116),(R u37 Z1959 37),(R u128 Z2900 128),Z4144⟩⟩,⟨⟨Z172,Z1293,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨Z495,Z1584,Z2387,Z3704⟩,⟨(R u14 Z791 14),Z1808,Z2650,Z4042⟩,⟨(R u21 Z1082 21),(R u101 Z1998 101),(R u121 Z2941 121),(R u21 Z1082 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1156 85),Z2035,(R u126 (R u121 Z3132 121) 126)⟩,⟨Z333,(R Z1390 u92 92),Z2255,Z3491⟩,⟨Z542,(R Z1653 u92 92),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3825⟩,⟨(R u84 Z921 84),(R Z1867 u116 116),Z2811,Z4075⟩⟩,⟨⟨(R u65 Z70 65),(R Z1203 u20 20),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u1 Z421 1),Z1500,(R u37 Z2278 37),Z3546⟩,⟨Z592,Z1753,(R (R Z2563 u58 58) u178 178),Z3924⟩,⟨(R u84 Z967 84),(R u37 Z1910 37),(R Z2854 u117 117),Z4121⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1245 57),Z2158,(R u128 (R u126 Z3302 126) 128)⟩,⟨(R u14 Z470 14),Z1553,(R u14 Z2344 14),Z3651⟩,⟨(R u14 Z684 14),Z1782,(R (R Z2618 u59 59) u179 179),(R (R Z3971 u15 15) u79 79)⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R u57 Z2924 57),Z4151⟩⟩,⟨⟨Z176,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2198,Z3328⟩,⟨Z505,(R Z1603 u79 79),Z2399,Z3752⟩,⟨Z795,(R Z1813 u97 97),Z2658,Z4050⟩,⟨(R u85 Z1104 85),Z2011,(R (R u121 Z2945 121) u122 122),(R u85 Z1104 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1167 85),Z2048,(R u121 Z3150 121)⟩,⟨Z366,(R u21 Z1449 21),Z2259,Z3500⟩,⟨Z554,Z1725,Z2483,Z3895⟩,⟨(R u84 Z925 84),(R u37 Z1873 37),Z2815,Z4104⟩⟩,⟨⟨(R u1 Z91 1),(R u84 Z1215 84),(R u121 Z2096 121),(R u128 Z3245 128)⟩,⟨(R u65 Z440 65),Z1511,(R u37 Z2290 37),Z3608⟩,⟨(R Z612 u92 92),Z1757,Z2586,Z3930⟩,⟨(R u84 Z971 84),(R Z1931 u166 166),Z2875,Z4126⟩⟩,⟨⟨Z146,(R u121 Z1265 121),(R Z2167 u122 122),(R u128 (R u126 Z3306 126) 128)⟩,⟨Z474,Z1560,(R u126 Z2361 126),Z3666⟩,⟨(R u14 Z690 14),(R Z1788 u33 33),(R Z2641 u116 116),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u85 Z1062 85),(R Z1983 u167 167),(R u57 Z2928 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1338 u92 92) u122 122),Z2215,Z3359⟩,⟨Z512,Z1609,Z2409,Z3757⟩,⟨Z821,Z1822,Z2753,Z4056⟩,⟨(R u85 Z1109 85),Z2020,(R u121 Z3029 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1180,Z2055,(R u128 (R u126 Z3199 126) 128)⟩,⟨Z401,(R Z1470 u157 157),Z2264,Z3506⟩,⟨(R Z564 u79 79),Z1730,(R u121 Z2516 121),Z3906⟩,⟨(R Z934 u81 81),(R u101 Z1889 101),(R Z2829 u53 53),Z4110⟩⟩,⟨⟨(R u1 Z104 1),(R u84 Z1221 84),Z2117,Z3257⟩,⟨Z455,Z1527,(R u101 Z2316 101),Z3632⟩,⟨(R Z616 u92 92),(R Z1763 u97 97),(R (R Z2593 u116 116) u122 122),Z3936⟩,⟨Z982,(R u101 Z1936 101),(R (R Z2884 u64 64) u184 184),Z4134⟩⟩,⟨⟨Z159,(R u121 Z1277 121),Z2181,Z3318⟩,⟨(R u14 Z478 14),(R Z1574 u15 15),(R Z2377 u78 78),Z3690⟩,⟨Z777,Z1798,(R Z2645 u116 116),Z4035⟩,⟨(R u21 Z1077 21),(R u101 Z1988 101),(R u121 Z2937 121),(R u21 Z1077 21)⟩⟩,⟨⟨Z185,Z1355,Z2220,Z3424⟩,⟨Z521,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2425,Z3810⟩,⟨(R (R Z826 u78 78) u79 79),(R (R Z1839 u44 44) u164 164),(R (R Z2778 u53 53) u62 62),Z4062⟩,⟨(R u21 Z1131 21),Z2025,(R u121 Z3039 121),(R u21 Z1131 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u21 Z1143 21),Z2031,Z3105⟩,⟨(R (R Z298 u69 69) u78 78),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2252,Z3446⟩,⟨(R Z534 u15 15),Z1646,Z2444,Z3821⟩,⟨(R (R Z904 u17 17) u20 20),Z1853,(R u126 Z2797 126),Z4070⟩⟩,⟨⟨(R u65 Z66 65),Z1196,(R u57 Z2070 57),Z3226⟩,⟨(R u1 Z408 1),(R u85 Z1488 85),Z2271,Z3524⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1749,Z2557,Z3917⟩,⟨(R (R Z957 u17 17) u20 20),(R u37 Z1906 37),Z2850,Z4116⟩⟩,⟨⟨(R u65 Z125 65),Z1235,(R (R (R Z2143 u44 44) u58 58) u170 170),(R u128 (R u126 Z3294 126) 128)⟩,⟨(R u14 Z465 14),(R u126 Z1541 126),(R u14 Z2336 14),Z3644⟩,⟨(R u14 Z672 14),Z1773,Z2613,(R (R Z3966 u15 15) u79 79)⟩,⟨(R (R (R u84 Z1039 84) u92 92) u116 116),(R u37 Z1960 37),(R u128 Z2905 128),Z4145⟩⟩,⟨⟨(R u84 Z173 84),Z1305,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨Z499,Z1586,Z2388,Z3706⟩,⟨(R u14 Z792 14),Z1809,Z2652,Z4043⟩,⟨(R u21 Z1083 21),(R u101 Z1999 101),(R u121 Z2942 121),(R u21 Z1083 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1157 85),Z2042,(R u126 (R u121 Z3137 121) 126)⟩,⟨(R (R Z350 u69 69) u79 79),(R Z1391 u92 92),Z2256,Z3495⟩,⟨Z546,Z1712,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3854⟩,⟨(R u84 Z922 84),(R Z1868 u116 116),Z2812,Z4076⟩⟩,⟨⟨(R u65 Z71 65),(R Z1205 u20 20),(R u57 Z2083 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z429 u137 137),Z1501,(R u37 Z2281 37),Z3547⟩,⟨Z598,Z1754,(R (R Z2565 u58 58) u178 178),Z3925⟩,⟨(R u84 Z968 84),(R u37 Z1911 37),(R Z2856 u117 117),Z4123⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1248 57),Z2161,(R u128 (R u126 Z3303 126) 128)⟩,⟨(R u14 Z471 14),Z1554,(R u14 Z2347 14),Z3661⟩,⟨(R u14 Z685 14),Z1785,(R (R Z2619 u59 59) u179 179),(R (R Z3972 u15 15) u79 79)⟩,⟨(R u21 Z1046 21),(R u37 Z1971 37),(R u57 Z2925 57),Z4153⟩⟩,⟨⟨(R u84 Z177 84),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2201,Z3351⟩,⟨(R Z506 u78 78),(R Z1605 u79 79),(R Z2404 u15 15),Z3754⟩,⟨Z796,(R Z1814 u97 97),Z2659,Z4053⟩,⟨(R u85 Z1106 85),Z2016,(R u121 Z3026 121),(R u85 Z1106 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1168 85),Z2049,(R u128 (R u126 Z3186 126) 128)⟩,⟨Z370,(R u21 Z1452 21),Z2260,Z3501⟩,⟨Z558,Z1726,Z2488,(R (R Z3897 u15 15) u79 79)⟩,⟨Z927,(R u37 Z1875 37),Z2823,Z4105⟩⟩,⟨⟨(R u1 Z92 1),Z1216,(R u121 Z2100 121),(R u128 Z3246 128)⟩,⟨(R u65 Z441 65),(R u14 Z1512 14),(R u37 Z2291 37),Z3610⟩,⟨Z613,Z1758,(R (R Z2588 u116 116) u122 122),Z3931⟩,⟨(R u84 Z972 84),(R u101 Z1932 101),Z2878,Z4129⟩⟩,⟨⟨Z150,(R u121 Z1268 121),(R Z2168 u122 122),(R u128 Z3310 128)⟩,⟨Z475,Z1562,Z2366,Z3668⟩,⟨(R (R u14 Z692 14) u142 142),(R Z1791 u33 33),(R Z2642 u116 116),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u85 Z1066 85)⟩⟩,⟨⟨Z182,(R Z1339 u122 122),Z2217,Z3378⟩,⟨Z515,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2413,Z3765⟩,⟨Z822,Z1824,Z2765,Z4057⟩,⟨(R u85 Z1111 85),Z2021,(R u121 Z3036 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1182,Z2056,(R u128 (R u126 Z3200 126) 128)⟩,⟨Z402,(R u85 Z1475 85),Z2265,Z3517⟩,⟨Z565,Z1732,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3908⟩,⟨Z936,(R u101 Z1891 101),(R Z2832 u53 53),Z4111⟩⟩,⟨⟨(R Z113 u131 131),(R u84 Z1225 84),Z2135,Z3263⟩,⟨Z459,(R u126 Z1530 126),Z2325,Z3635⟩,⟨(R Z617 u92 92),Z1765,Z2594,Z3937⟩,⟨(R Z988 u81 81),(R u101 Z1937 101),(R (R Z2885 u64 64) u184 184),Z4137⟩⟩,⟨⟨(R Z162 u20 20),(R u121 Z1280 121),Z2183,Z3319⟩,⟨Z479,(R Z1577 u15 15),Z2382,Z3696⟩,⟨(R u14 Z788 14),Z1799,Z2646,Z4038⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u121 Z2938 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u84 Z186 84),Z1358,Z2221,Z3425⟩,⟨Z522,(R (R (R Z1632 u28 28) u64 64) u160 160),(R Z2432 u79 79),Z3816⟩,⟨(R (R Z827 u78 78) u79 79),(R (R Z1842 u44 44) u164 164),(R u126 Z2790 126),Z4064⟩,⟨(R u21 Z1133 21),Z2026,(R u121 Z3040 121),(R u21 Z1133 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u21 Z1144 21),Z2033,(R u57 Z3117 57)⟩,⟨(R (R Z324 u5 5) u15 15),(R Z1388 u92 92),Z2253,Z3488⟩,⟨(R Z538 u15 15),(R u128 Z1647 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3823⟩,⟨(R (R Z906 u17 17) u20 20),(R Z1865 u116 116),(R Z2802 u117 117),Z4071⟩⟩,⟨⟨(R u65 Z67 65),Z1197,(R u57 Z2074 57),Z3227⟩,⟨(R u1 Z417 1),(R u85 Z1490 85),Z2272,Z3525⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1750,Z2560,(R (R Z3919 u15 15) u79 79)⟩,⟨(R (R Z958 u17 17) u20 20),(R u37 Z1907 37),Z2851,Z4117⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1239 57),Z2152,(R u128 Z3296 128)⟩,⟨(R u14 Z466 14),(R u126 Z1544 126),Z2340,Z3645⟩,⟨(R u14 Z681 14),Z1774,(R (R Z2615 u59 59) u179 179),(R (R Z3969 u15 15) u79 79)⟩,⟨(R (R (R u84 Z1040 84) u92 92) u116 116),(R u37 Z1961 37),(R Z2908 u116 116),Z4147⟩⟩,⟨⟨Z174,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326⟩,⟨Z500,Z1592,Z2390,Z3746⟩,⟨(R u14 Z793 14),Z1810,Z2653,Z4046⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z2943 121),(R u21 Z1085 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1159 85),Z2043,(R u126 (R u121 Z3138 121) 126)⟩,⟨(R (R Z352 u69 69) u79 79),(R Z1392 u92 92),Z2257,Z3496⟩,⟨Z547,Z1723,(R u128 Z2471 128),Z3866⟩,⟨(R u84 Z923 84),(R Z1869 u116 116),Z2813,Z4078⟩⟩,⟨⟨Z88,(R u84 Z1213 84),(R Z2086 u33 33),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u65 Z434 65),(R u14 Z1503 14),(R u37 Z2284 37),Z3551⟩,⟨Z600,Z1755,(R (R Z2566 u58 58) u178 178),Z3928⟩,⟨(R u84 Z969 84),(R u37 Z1912 37),Z2859,Z4124⟩⟩,⟨⟨Z139,(R u57 Z1251 57),(R Z2164 u122 122),(R u128 (R u126 Z3304 126) 128)⟩,⟨(R u14 Z472 14),Z1557,(R Z2350 u62 62),Z3663⟩,⟨(R u14 Z687 14),(R Z1786 u33 33),Z2636,(R (R Z3973 u15 15) u79 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1972 37),(R u57 Z2926 57),Z4164⟩⟩,⟨⟨Z178,(R (R Z1336 u92 92) u122 122),Z2203,Z3352⟩,⟨(R Z507 u78 78),Z1606,(R Z2406 u15 15),Z3755⟩,⟨Z797,Z1818,Z2661,Z4054⟩,⟨(R u85 Z1107 85),Z2017,(R u121 Z3027 121),(R u85 Z1107 85)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1169 85),Z2050,(R u126 Z3193 126)⟩,⟨Z372,(R u21 Z1456 21),Z2262,Z3503⟩,⟨(R Z559 u79 79),Z1727,(R u57 Z2490 57),Z3902⟩,⟨Z928,(R u37 Z1879 37),Z2824,Z4106⟩⟩,⟨⟨(R u1 Z102 1),(R u84 Z1219 84),(R u121 Z2102 121),(R u128 Z3247 128)⟩,⟨(R u65 Z447 65),(R u14 Z1514 14),(R Z2299 u173 173),Z3612⟩,⟨(R Z614 u92 92),(R Z1760 u97 97),(R (R Z2589 u116 116) u122 122),Z3932⟩,⟨Z980,(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),Z4132⟩⟩,⟨⟨Z152,(R u121 Z1271 121),(R Z2169 u122 122),(R u128 Z3315 128)⟩,⟨(R u14 Z476 14),Z1566,(R u126 Z2367 126),Z3670⟩,⟨(R (R u14 Z693 14) u142 142),Z1796,(R Z2643 u116 116),(R (R Z3980 u15 15) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1986 101),(R u121 Z2935 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z1340 u92 92) u122 122),Z2218,Z3382⟩,⟨Z516,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2414,Z3767⟩,⟨(R (R Z824 u78 78) u79 79),Z1825,Z2766,Z4058⟩,⟨Z1129,Z2022,(R u121 Z3037 121),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1190,Z2061,(R u126 (R Z3209 u122 122) 126)⟩,⟨Z403,(R u85 Z1481 85),Z2267,Z3519⟩,⟨Z566,(R Z1734 u33 33),Z2541,Z3909⟩,⟨Z953,(R u101 Z1895 101),Z2838,Z4113⟩⟩,⟨⟨(R u65 Z116 65),(R u84 Z1226 84),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u128 (R u126 Z3291 126) 128)⟩,⟨(R u14 Z460 14),(R u126 Z1533 126),Z2329,Z3639⟩,⟨(R (R Z644 u5 5) u15 15),Z1770,Z2600,Z3939⟩,⟨(R (R u84 Z1036 84) u92 92),(R u101 Z1938 101),(R u128 Z2887 128),Z4140⟩⟩,⟨⟨(R Z164 u20 20),(R Z1282 u81 81),Z2185,Z3321⟩,⟨Z488,(R Z1579 u15 15),Z2383,Z3697⟩,⟨(R u14 Z789 14),Z1800,Z2648,Z4039⟩,⟨(R u21 Z1080 21),(R u101 Z1996 101),(R u121 Z2939 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u84 Z187 84),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2222,Z3427⟩,⟨Z528,Z1640,Z2435,Z3817⟩,⟨Z883,(R (R Z1843 u44 44) u164 164),Z2791,Z4067⟩,⟨(R u21 Z1140 21),Z2028,(R u121 Z3041 121),(R u21 Z1140 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
