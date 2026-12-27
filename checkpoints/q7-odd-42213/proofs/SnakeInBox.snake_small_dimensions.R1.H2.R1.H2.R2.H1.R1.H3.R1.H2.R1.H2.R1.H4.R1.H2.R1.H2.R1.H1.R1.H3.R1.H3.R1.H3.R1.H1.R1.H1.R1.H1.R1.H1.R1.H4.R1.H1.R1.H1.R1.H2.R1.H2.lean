import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s2722677 : Store4 := (node (node (node (node (node (lf 57349) (lf 8855301943827497320592) (lf 15101304993) (lf 3391859)) (node (lf 1215997189231337478) (lf 69823216705591) (lf 62129856716849) (lf 14227767324)) (node (lf 720660063086346376) (lf 1925327) (lf 3457297) (lf 138550545711156)) (node (lf 56628540137479) (lf 52232641470535) (lf 3260741) (lf 15033221216))) (node (node (lf 4630585349) (lf 103915996881045) (lf 15839568068) (lf 3408255)) (node (lf 29138736029715) (lf 106115557105825) (lf 1666398938913718322) (lf 12885426211)) (node (lf 999887088542466190) (lf 15906480325) (lf 3490077) (lf 13087801408)) (node (lf 10994736881380318609442) (lf 68725718605853) (lf 3375445) (lf 1032294))) (node (node (lf 4764917767) (lf 94905178124558541550665754) (lf 893035) (lf 125353990062096)) (node (lf 83418980732527781374738436) (lf 14295867589) (lf 139104060407996) (lf 16107044899)) (node (lf 10805780625) (lf 53331750412305) (lf 3178801) (lf 15033983072)) (node (lf 7315365933) (lf 123709890978005) (lf 3342687) (lf 7315365933))) (node (node (lf 10268778631) (lf 68723570810925) (lf 139104127590605) (lf 116558433779736)) (node (lf 47830433718279) (lf 13356277897) (lf 3227907) (lf 1925288)) (node (lf 1368227) (lf 5704933395) (lf 3506487) (lf 125358553464916)) (node (lf 11879702695) (lf 12913288357932669026382) (lf 3359079) (lf 11879702695)))) (node (node (node (lf 1106053) (lf 3959873587) (lf 106993846205060452603936802) (lf 3449251)) (node (lf 82209907429036952849072140) (lf 12953575599) (lf 13577312605488242360368) (lf 835612)) (node (lf 87971199107208) (lf 5436448837) (lf 3277077) (lf 1597494)) (node (lf 95668720124038) (lf 1540282755446259734) (lf 3342663) (lf 138553498501216))) (node (node (lf 10000343173) (lf 12148048020) (lf 61029942616135) (lf 3539327)) (node (lf 46732801122323) (lf 869299194305052832) (lf 8523833435) (lf 14227767331)) (node (lf 1318945) (lf 6376005711) (lf 3178789) (lf 125357211287616)) (node (lf 1925293) (lf 68725987057741) (lf 3490133) (lf 16913358972))) (node (node (lf 13355786375) (lf 35738222026781) (lf 1941739) (lf 131951059927056)) (node (lf 117110136283283) (lf 15369543813) (lf 1720444884831944766) (lf 1032227)) (node (lf 15100813457) (lf 12396644407632502292496) (lf 3227955) (lf 1597542)) (node (lf 15906250925) (lf 139103053717709) (lf 3473761) (lf 15906250925))) (node (node (lf 92919001325701) (lf 95509714830349899919622172) (lf 62129856897071) (lf 10201382936)) (node (lf 10256777027746147745798) (lf 13289160840) (lf 3326211) (lf 12080037940)) (node (lf 10773132750418740527108) (lf 51132995625029) (lf 3277117) (lf 131955623329876)) (node (lf 35737416605713) (lf 53332690051105) (lf 3506535) (lf 35737416605713)))) (node (node (node (lf 1335431) (lf 33538661834789) (lf 59930430971973) (lf 3391869)) (node (lf 7674638256168252850312) (lf 35738356260897) (lf 16174948529) (lf 16912449564)) (node (lf 1270064576834265106) (lf 6241755205) (lf 3424537) (lf 15301640246)) (node (lf 792726454291169416) (lf 6376087635) (lf 3260747) (lf 15772450916))) (node (node (lf 13221666949) (lf 1396149973036711958) (lf 61029808136231) (lf 11275468816)) (node (lf 29138736029701) (lf 811075) (lf 68727732019293) (lf 15033172003)) (node (lf 35736342732817) (lf 7449862223) (lf 3309863) (lf 131954281152576)) (node (lf 1925307) (lf 51132995575837) (lf 3424599) (lf 16107159664))) (node (node (lf 13356032135) (lf 68723570860061) (lf 62129722662989) (lf 10200834072)) (node (lf 117110136283269) (lf 1630279) (lf 2072769) (lf 12886278208)) (node (lf 123708011454617) (lf 15101206733) (lf 3424565) (lf 16107044931)) (node (lf 1433647) (lf 1826911) (lf 3309923) (lf 1433647))) (node (node (lf 10268844169) (lf 139100905971885) (lf 69826438291535) (lf 138548666662936)) (node (lf 18143619768341) (lf 745549) (lf 3514795) (lf 116560312827956)) (node (lf 125906229469349) (lf 1531270608053633044) (lf 3408193) (lf 15301640278)) (node (lf 11216124826914795126800) (lf 1585320401457348640) (lf 3342703) (lf 11216124826914795126800)))) (node (node (node (lf 873787397950718084) (lf 1387141674136125460) (lf 13134568226422340206628) (lf 3506557)) (node (lf 10134659219) (lf 1441187619047702560) (lf 1007667) (lf 12080021539)) (node (lf 51131384602653) (lf 14027432133) (lf 3195163) (lf 16107044918)) (node (lf 96768365985928) (lf 68725987057755) (lf 3178833) (lf 876646))) (node (node (lf 1543577607) (lf 4228358203) (lf 13208364209916567142438) (lf 13087408144)) (node (lf 46731190509573) (lf 55531042086981) (lf 14020088513050138345532) (lf 835619)) (node (lf 53328528744465) (lf 14966972615) (lf 3244331) (lf 14228676692)) (node (lf 7315267629) (lf 105181121531399715726983196) (lf 3195229) (lf 7315267629))) (node (node (lf 1188959098322862084) (lf 35738221912093) (lf 68726792429645) (lf 10200989720)) (node (lf 1237015) (lf 12027664488512300269574) (lf 138554573062336) (lf 1376342)) (node (lf 319523) (lf 16174948497) (lf 3359031) (lf 1032259)) (node (lf 4228243495) (lf 69825498701911) (lf 3424613) (lf 4228243495))) (node (node (lf 24740957921293) (lf 69823350956091) (lf 62129856946281) (lf 12080021532)) (node (lf 1261021641035644936) (lf 1794253) (lf 3227913) (lf 12080431156)) (node (lf 8412490009117514285188) (lf 14765695172) (lf 3522881) (lf 16107044950)) (node (lf 132503030833321) (lf 15101321437) (lf 3457393) (lf 132503030833321))))) (node (node (node (node (lf 155653) (lf 3691421747) (lf 15101206689) (lf 3424627)) (node (lf 1216014783430647814) (lf 69823216672815) (lf 62129722695761) (lf 704540)) (node (lf 720660063086346376) (lf 1794243) (lf 3522833) (lf 12080627764)) (node (lf 10846928735012479320070) (lf 1540282755446358086) (lf 3211591) (lf 15033262176))) (node (node (lf 2483200005) (lf 103366241058964) (lf 15839568036) (lf 3441023)) (node (lf 46730922074131) (lf 12953559217) (lf 8523849851) (lf 12886237248)) (node (lf 999903581619568790) (lf 15906611405) (lf 3522845) (lf 116561118134336)) (node (lf 1433773) (lf 53332555767885) (lf 3391829) (lf 16107044971))) (node (node (lf 4765048839) (lf 12819325083) (lf 909419) (lf 9664512016)) (node (lf 83418980840616371454885892) (lf 15369609413) (lf 69827243532351) (lf 16107462768)) (node (lf 12953329817) (lf 62128917192781) (lf 3211569) (lf 15301640259)) (node (lf 11879686309) (lf 139103053766869) (lf 3375457) (lf 11879686309))) (node (node (lf 11342520455) (lf 68723570810909) (lf 9298240007368015970476) (lf 10201251864)) (node (lf 47832447000599) (lf 13960265924) (lf 3252619) (lf 16107503728)) (node (lf 1351717) (lf 6107619411) (lf 3522871) (lf 14227914836)) (node (lf 1450033) (lf 15101321435) (lf 3408231) (lf 1450033)))) (node (node (node (lf 1335429) (lf 3691405331) (lf 1876069) (lf 3187075)) (node (lf 82209907429036952849072136) (lf 105565935583406) (lf 13577312604388730732592) (lf 876572)) (node (lf 87971199090824) (lf 6241787981) (lf 3211543) (lf 14227767350)) (node (lf 97318121824421) (lf 12617996332616565440534) (lf 3162443) (lf 15033417824))) (node (node (lf 11074084997) (lf 34638307680295) (lf 61029942616103) (lf 83572547584016)) (node (lf 15944596496389) (lf 565315) (lf 8523833403) (lf 14228414548)) (node (lf 18143888220177) (lf 7449747535) (lf 3227941) (lf 12885737536)) (node (lf 1433763) (lf 53332555702301) (lf 3539285) (lf 1032299))) (node (node (lf 11208351879) (lf 68723839311931) (lf 1958123) (lf 138548129792016)) (node (lf 99516071190661) (lf 125908377247941) (lf 1720444884026638398) (lf 1335422)) (node (lf 15101075617) (lf 12396716465226540220432) (lf 3309875) (lf 1925187)) (node (lf 12684992677) (lf 1135030266232520916) (lf 3490145) (lf 12684992677))) (node (node (lf 10268778629) (lf 106115557187765) (lf 69826572574799) (lf 10201423896)) (node (lf 10268893331) (lf 13960265864) (lf 3350935) (lf 105565196386356)) (node (lf 10773348923200854310916) (lf 51132995510293) (lf 3277119) (lf 138552693194836)) (node (lf 62126769446957) (lf 53332689952801) (lf 3539303) (lf 62126769446957)))) (node (node (node (lf 1597575) (lf 33538661834773) (lf 57731139018789) (lf 3416479)) (node (lf 1204243) (lf 35738221944865) (lf 1085498367919390896) (lf 1032220)) (node (lf 119859250946194) (lf 7315497029) (lf 3490073) (lf 835638)) (node (lf 96768366002340) (lf 8255135771) (lf 3293515) (lf 131956697071716))) (node (node (lf 13221798021) (lf 1396146124410372118) (lf 13208364209916567371846) (lf 98965710602256)) (node (lf 46730922074117) (lf 1614019) (lf 1711436586065690716) (lf 15033720928)) (node (lf 53328528777233) (lf 6375989263) (lf 3326247) (lf 138551351017536)) (node (lf 1053944579064430754) (lf 68725718556701) (lf 3473751) (lf 16912466044))) (node (node (lf 7305658333200028598407) (lf 35738221977645) (lf 62129722662957) (lf 10939990040)) (node (lf 810731505810817156) (lf 56630687948871) (lf 1974497) (lf 1376323)) (node (lf 1008911880453030032) (lf 16174948557) (lf 3473717) (lf 16107724912)) (node (lf 3288719399) (lf 53332690034775) (lf 3342691) (lf 3288719399))) (node (node (lf 11342585993) (lf 1135012671898730668) (lf 69826438291503) (lf 10201579544)) (node (lf 10330320810210796666888) (lf 12175328519692063703106) (lf 3547567) (lf 12080300084)) (node (lf 125905424130181) (lf 12544200348022960848916) (lf 3440961) (lf 835670)) (node (lf 106114751783081) (lf 12986944728738600452128) (lf 3375473) (lf 106114751783081)))) (node (node (node (lf 1089541) (lf 1387137825643986964) (lf 13134550210374361710628) (lf 3539325)) (node (lf 10403094675) (lf 11806208975238779502624) (lf 811091) (lf 12080930868)) (node (lf 85837127537679366701088780) (lf 14832771277) (lf 3293467) (lf 16912449590)) (node (lf 385069) (lf 53332555816989) (lf 3211601) (lf 1925222))) (node (node (lf 2617319431) (lf 4094124083) (lf 13208364209366475784230) (lf 116557896908816)) (node (lf 46732801187861) (lf 55531042021381) (lf 1711436585126035516) (lf 1335398)) (node (lf 53330676293657) (lf 13893165199) (lf 3260715) (lf 704579)) (node (lf 4094009381) (lf 105181121531399715726917660) (lf 3277149) (lf 4094009381))) (node (node (lf 84122371432583) (lf 68723839311917) (lf 68726792429613) (lf 105563317338136)) (node (lf 30238247673875) (lf 12027736546106338197510) (lf 3162371) (lf 15033761888)) (node (lf 417827) (lf 8855446076609906966672) (lf 3408183) (lf 1597566)) (node (lf 7449468967) (lf 69825498701903) (lf 3457381) (lf 7449468967))) (node (node (lf 42333143965709) (lf 35738356211759) (lf 62129856946257) (lf 442396)) (node (lf 1261025489527685128) (lf 1925325) (lf 3211535) (lf 12080472116)) (node (lf 8412526040113556504708) (lf 14765695124) (lf 3547567) (lf 16912449622)) (node (lf 106114751733905) (lf 15101321425) (lf 3482023) (lf 106114751733905))))) (node (node (node (node (lf 155655) (lf 3959857203) (lf 1013431976714698912) (lf 3539315)) (node (lf 9731956871) (lf 11732696719620923932718) (lf 13577312605488510992464) (lf 15033171996)) (node (lf 87971199107220) (lf 1925339) (lf 3391763) (lf 12885426230)) (node (lf 10847144907794593103878) (lf 1540282755446358038) (lf 3227975) (lf 15772418144))) (node (node (lf 4630683653) (lf 12617949348) (lf 129757741613220) (lf 3473791)) (node (lf 29139004465171) (lf 12953559201) (lf 8389615707) (lf 1597475)) (node (lf 999903581619536014) (lf 1695823) (lf 3211553) (lf 12885606464)) (node (lf 1417379) (lf 68725987057749) (lf 3424597) (lf 16108052592))) (node (node (lf 10134560903) (lf 1548349) (lf 876643) (lf 9664552976)) (node (lf 99516071190675) (lf 15369674949) (lf 1720444884832075870) (lf 16912449571)) (node (lf 15100813465) (lf 53331750395921) (lf 3309873) (lf 15302418532)) (node (lf 12685025453) (lf 123709890928845) (lf 3408225) (lf 12685025453))) (node (node (lf 84122371432581) (lf 68723570745373) (lf 69826572574823) (lf 123155503644696)) (node (lf 47832446984211) (lf 114362498449544) (lf 3260675) (lf 16912810108)) (node (lf 55528894341157) (lf 5839151123) (lf 3391803) (lf 14227955796)) (node (lf 35737416622097) (lf 1843297) (lf 3424615) (lf 35737416622097)))) (node (node (node (lf 1597573) (lf 92484965266054652776169490) (lf 59930162520133) (lf 3219847)) (node (lf 82209907429036952849055752) (lf 1581121) (lf 16175177937) (lf 1925148)) (node (lf 1270064574820999186) (lf 7315529805) (lf 3375385) (lf 704566)) (node (lf 92919941079177) (lf 6376104027) (lf 3195211) (lf 15301656676))) (node (node (lf 13221568645) (lf 34638307581975) (lf 57731273252903) (lf 9663905808)) (node (lf 29139004497941) (lf 581699) (lf 8255135803) (lf 704547)) (node (lf 35736342732825) (lf 6375989319) (lf 3211559) (lf 12885778496)) (node (lf 1532079) (lf 68725987057693) (lf 3359063) (lf 1925246))) (node (node (lf 11208417415) (lf 33539064504349) (lf 1941613) (lf 9664708624)) (node (lf 117108257235077) (lf 125908377182341) (lf 2072817) (lf 12080971828)) (node (lf 106113677861009) (lf 15101206735) (lf 3375413) (lf 1597547)) (node (lf 15906218149) (lf 1135030266232520908) (lf 3514795) (lf 15906218149))) (node (node (lf 11342520453) (lf 139100906021045) (lf 69826572574767) (lf 15771828248)) (node (lf 10268893319) (lf 13960249480) (lf 3416479) (lf 12080144436)) (node (lf 99517413531813) (lf 1531274456545771588) (lf 3350935) (lf 14228111444)) (node (lf 62126769446929) (lf 53332555735073) (lf 3309933) (lf 62126769446929)))) (node (node (node (lf 1335443) (lf 29140480991253) (lf 59930162274341) (lf 3441021)) (node (lf 1543675923) (lf 11806208975238779502624) (lf 1007715) (lf 1376291)) (node (lf 33537319477269) (lf 5167947789) (lf 3522841) (lf 876598)) (node (lf 92919873962120) (lf 1810525) (lf 3342667) (lf 138553766936676))) (node (node (lf 7231862348606289805445) (lf 1396149973036613654) (lf 13208364209916567371814) (lf 9664118800)) (node (lf 46732801155093) (lf 1630403) (lf 1711436586065690684) (lf 15301640227)) (node (lf 53330676293661) (lf 100949364644900102929432590) (lf 3162411) (lf 12885934144)) (node (lf 3288703013) (lf 68725718491165) (lf 3490135) (lf 3288703013))) (node (node (lf 1122313) (lf 35738221977629) (lf 68727060930637) (lf 11275534360)) (node (lf 954846693886673028) (lf 47834057990151) (lf 1974465) (lf 1597608)) (node (lf 1335331) (lf 16175079633) (lf 3506485) (lf 16912449603)) (node (lf 4228259887) (lf 69825498701915) (lf 3375461) (lf 4228259887))) (node (node (lf 11342651529) (lf 1564735) (lf 110620845065368920025317422) (lf 286748)) (node (lf 10330320810210796666888) (lf 1695949) (lf 3383707) (lf 123157382692916)) (node (lf 125906229436549) (lf 1531274456545656852) (lf 3473729) (lf 876630)) (node (lf 132503030849705) (lf 1585320401457250336) (lf 3408241) (lf 132503030849705)))) (node (node (node (lf 1409359877) (lf 11363464594523139899412) (lf 13134568224772871192612) (lf 3359103)) (node (lf 1220629) (lf 1441187619047604256) (lf 811059) (lf 442403)) (node (lf 85837127663781805736280084) (lf 15906513101) (lf 3391773) (lf 1032246)) (node (lf 483375) (lf 68725718605909) (lf 3244369) (lf 16107044966))) (node (node (lf 4764803079) (lf 4228341811) (lf 62129454243941) (lf 9664380944)) (node (lf 46732801122309) (lf 11953868503918561476612) (lf 16980484285) (lf 1335403)) (node (lf 53330676293649) (lf 1712209) (lf 3309867) (lf 1597526)) (node (lf 3020201997) (lf 105181121517887267174711324) (lf 3211615) (lf 3020201997))) (node (node (lf 92918464454791) (lf 68723839311901) (lf 110016382146554406048989228) (lf 10201096216)) (node (lf 47830433718291) (lf 13893165191) (lf 3187075) (lf 15302197348)) (node (lf 811043) (lf 5839167571) (lf 3424567) (lf 14227783764)) (node (lf 4228243471) (lf 69825364451415) (lf 3506533) (lf 4228243471))) (node (node (lf 112161729937549) (lf 69823350956087) (lf 62129856946225) (lf 12885426204)) (node (lf 1261025489527668744) (lf 1695939) (lf 3293455) (lf 15772057652)) (node (lf 1368103) (lf 14295793812) (lf 3178821) (lf 1032278)) (node (lf 132504104607913) (lf 15101321377) (lf 3539313) (lf 132504104607913))))) (node (node (node (node (lf 9518817198302440767492) (lf 3557187603) (lf 6913040483) (lf 3252619)) (node (lf 44533509398537) (lf 12953575611) (lf 13577312605488510992432) (lf 15301640220)) (node (lf 84122707067016) (lf 1053962173398220994) (lf 3178773) (lf 548918)) (node (lf 96218610196615) (lf 1540278906820018198) (lf 3293511) (lf 131956428636256))) (node (node (lf 4630814725) (lf 12617949332) (lf 15369535652) (lf 3506559)) (node (lf 46731190509587) (lf 12953460897) (lf 8389615675) (lf 1597603)) (node (lf 999903581216882830) (lf 5436465223) (lf 3293473) (lf 123158187999296)) (node (lf 1532077) (lf 53332555767837) (lf 3473749) (lf 16912449643))) (node (node (lf 11208302727) (lf 35738222026805) (lf 1007723) (lf 15771762704)) (node (lf 117108257235091) (lf 14295801989) (lf 1720444884832075838) (lf 16912769148)) (node (lf 12953329809) (lf 62128917192721) (lf 3326257) (lf 835651)) (node (lf 11879686285) (lf 139103322218709) (lf 3440993) (lf 11879686285))) (node (node (lf 92918464454789) (lf 95507501207548606221221916) (lf 62129856897103) (lf 125354526933016)) (node (lf 47832446984199) (lf 114362498449544) (lf 3293443) (lf 1376382)) (node (lf 55528894275589) (lf 1744981) (lf 3178813) (lf 15772319828)) (node (lf 62126769446959) (lf 53332690051153) (lf 3457383) (lf 62126769446959)))) (node (node (node (lf 1204359) (lf 1482805) (lf 59930162520101) (lf 3375485)) (node (lf 7674566190327676371080) (lf 35738356260913) (lf 16175177905) (lf 16107044892)) (node (lf 1270064576834273307) (lf 5436448781) (lf 3408153) (lf 15033172022)) (node (lf 97318121808009) (lf 6241869907) (lf 3244363) (lf 15301697636))) (node (node (lf 11074183301) (lf 1396149973036711974) (lf 61029808365607) (lf 10939924496)) (node (lf 46731190542357) (lf 680003) (lf 2072701) (lf 1335382)) (node (lf 53328528777241) (lf 7449731143) (lf 3227943) (lf 15772155968)) (node (lf 1925295) (lf 68725718556749) (lf 3408215) (lf 138554572243056))) (node (node (lf 13355901063) (lf 68723570860085) (lf 68727060930661) (lf 10200776728)) (node (lf 117110136316053) (lf 8412670172895966150788) (lf 2072801) (lf 1376310)) (node (lf 123705863905425) (lf 16174948559) (lf 3391797) (lf 1925315)) (node (lf 15906349229) (lf 1135030266232471756) (lf 3539297) (lf 15906349229))) (node (node (lf 92919001391241) (lf 139101174472885) (lf 62129856700463) (lf 131951596797976)) (node (lf 1253401) (lf 647245) (lf 3449251) (lf 13087703092)) (node (lf 99517145063557) (lf 1531274456545771540) (lf 3375425) (lf 15033172054)) (node (lf 11215908654132681342992) (lf 1585320401457348688) (lf 3285391) (lf 11215908654132681342992)))) (node (node (node (lf 1597587) (lf 1387141674136125476) (lf 13134568226422340206660) (lf 3473789)) (node (lf 82814444134824463330082835) (lf 1441187619047702576) (lf 1007699) (lf 1376419)) (node (lf 51129505521685) (lf 7315628109) (lf 3162395) (lf 1925174)) (node (lf 96768366002312) (lf 53332555817045) (lf 3457359) (lf 15301853284))) (node (node (lf 1105927) (lf 11437260579116744491030) (lf 13208337187768711561254) (lf 105562780467216)) (node (lf 29139004465157) (lf 1613893) (lf 1711436586065559612) (lf 15302156388)) (node (lf 35736342700049) (lf 14027448519) (lf 3195179) (lf 14227767363)) (node (lf 4094042157) (lf 105181121531399715726983244) (lf 3539287) (lf 4094042157))) (node (node (lf 13745036271623) (lf 68723839311925) (lf 68727060930605) (lf 98966247473176)) (node (lf 954862087049461892) (lf 56630687883271) (lf 1843393) (lf 14228455508)) (node (lf 303139) (lf 15101206673) (lf 3522869) (lf 16913031292)) (node (lf 7449485359) (lf 53332690001999) (lf 3391845) (lf 7449485359))) (node (node (lf 15944059559941) (lf 35738356244535) (lf 1974385) (lf 1376284)) (node (lf 1261025489527685140) (lf 1679555) (lf 3211529) (lf 125356405981236)) (node (lf 6641602578041397330052) (lf 121510330671253) (lf 3506497) (lf 1925206)) (node (lf 106114751766697) (lf 1585320401323032608) (lf 3441009) (lf 106114751766697)))) (node (node (node (lf 2483101701) (lf 1387141674136010772) (lf 13134568226422339960868) (lf 3383707)) (node (lf 15944596496403) (lf 1441187618913386528) (lf 679987) (lf 1335350)) (node (lf 85837127663781805736230924) (lf 14832738501) (lf 3440925) (lf 12885450816)) (node (lf 876591) (lf 51133398294557) (lf 3342673) (lf 16912449638))) (node (node (lf 2617434119) (lf 8254873627) (lf 1925227) (lf 123154966773776)) (node (lf 83417800140907063963435012) (lf 11953940561512599404548) (lf 16980353213) (lf 1925283)) (node (lf 10625612834976674545680) (lf 62128917192783) (lf 3326251) (lf 15033172035)) (node (lf 7315234853) (lf 105181121531399715324264476) (lf 3318163) (lf 7315234853))) (node (node (lf 92919001325703) (lf 33538661785629) (lf 139104396091621) (lf 13087473688)) (node (lf 30238247673863) (lf 113263053914246) (lf 3195139) (lf 1376358)) (node (lf 1351843) (lf 6107603027) (lf 3473719) (lf 123159530176596)) (node (lf 7449600047) (lf 69825364418639) (lf 3539301) (lf 7449600047))) (node (node (lf 112161729912964) (lf 69823350956079) (lf 62129856913489) (lf 548892)) (node (lf 84122774184073) (lf 1794255) (lf 3326223) (lf 131953475846196)) (node (lf 56628540203047) (lf 120960574849172) (lf 3227973) (lf 125359358771296)) (node (lf 132503030800529) (lf 15101305041) (lf 3359091) (lf 132503030800529))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ed616983d70705 0x171e28886090b8d 0xe123dbc4a30991 0x125c26447b986ba) (w 0x175e30985d68f77 0x2d410c47bd8bea 0x187c2d647bf8406 0x156630f85588f83)) (q (w 0x3dc11887c38a1a 0x1f1e05a87c58406 0x17143e4c6130c21 0xfc43e6c4b30f97) (w 0x1f4622c83a90f9f 0x136c26e852902d5 0x38c07b47d3800e 0x1f5e23284c68fab))) (q (q (w 0x8c23ecc7c10a19 0x1f7626487db8932 0x13bc27886230ac2 0xe123efc5b10b6a) (w 0xd741b747e1893e 0x1f9630f861c8fc7 0x12dc26487e78c1e 0x3ac07680188fd3)) (q (w 0x1fb63e485f48fd7 0x8623f7c4850966 0x133c39347f1815a 0x135c39947f389a2) (w 0x4223fac7f30f12 0xa240d947f7828a 0x50c0844287850e 0x1fe620384328513)))) (q (q (q (w 0xdea28ec6130a39 0x133c38047fb819e 0x16823ffc6f50ffb 0x1282400c5ad0c3e) (w 0x16842ffc4f50bfe 0x201630985709007 0x201e3d984d10e69 0x1874404c61f0b85)) (q (w 0x1542406c3f51017 0x170c1fa480f8c12 0x13c42e583f49023 0xa2439348138aee) (w 0x16ca40ac109028a 0x153240bc5e70bf6 0x184c2d148198ab2 0x86a40ec5c51037))) (q (q (w 0x16b240fc4ed0a9e 0x17141fb48099012 0xe0a410c5a309da 0x17342e548239012) (w 0x2096402854e8b97 0x8fe1c9823f0221 0x12da1c9c4a30989 0x18242d248278c32)) (q (w 0x47c1b9851f1053 0x13c42aa821a8a3f 0x125c262482b8b52 0x20be30985c4905b) (w 0x662418c2c106f1 0x131a419c1f702da 0x204c14f48358946 0x5c43c881b2906f))))) (q (q (q (q (w 0x132241cc15f02da 0x20f6251883b84fa 0x146241fc61f0add 0x15bc14e45198c1a) (w 0x210e30e84f51083 0x183a422c2890cf9 0x15642b748478c3e 0x15cc407821e9093)) (q (w 0x33c3404295852a 0x142c074484b8cf2 0x142e0fb81b281d3 0x1302426c2030435) (w 0x17ca260c395089a 0x21462f0884f8c3e 0x214e37480cf0e15 0x41a42ac8490539))) (q (q (w 0x13c42904857819e 0x1c0c067876c8a43 0x216e3de848a90b3 0x217637f80cf0ed1) (w 0xbcc29e85bf0b25 0x324113485f8342 0x684275853e90c3 0x218e02881948a7f)) (q (w 0xbaa432c4650995 0x153a18cc2e90632 0x17342aa48678c26 0xdc2435c5a910d3) (w 0x169a415c2031056 0xdc4436c5db0bf6 0x20fc30e486f8836 0x210e42184ca907f)))) (q (q (q (w 0x16a2438c82106e9 0xe9433848738b9a 0x21de0fe819890eb 0x21e60af81610329) (w 0x178243dc0d90fed 0x12a4264487d8c3e 0x220624f837090ff 0x187229ec53d0341)) (q (w 0x213e263861d909e 0x156a441c7bb0709 0x22162a7823109da 0x1fae357873d0fd5) (w 0x1852424c8490531 0x12dc10c880f901e 0x221e05683ad04c6 0x12da444c6090c29))) (q (q (w 0xeb425b488b901e 0x1dec2688724911b 0x862447c26304aa 0x1c40814891904a) (w 0x224e09983f28207 0x183a44ac0710211 0x9f425b822f0ab2 0x9f411748978946)) (q (w 0x9f4424822e9133 0x201640286109093 0xc84231489b8532 0x227e1628426913b) (w 0x98c1d6888b042d 0x228e30485b09143 0x1572452c3830c46 0x8bc2aec6230c12)))))) (q (q (q (q (q (w 0x181c27048a78992 0x22ae00385391153 0x108421381cd08c5 0x7240e68198915b) (w 0x9c40d948af88c6 0x22a42c7426d84da 0x12d2138c2f3000e 0x1f341f748a9889a)) (q (w 0x13b430884b68f9b 0x22ce3e584b69163 0x80c10b48b587ee 0x22e6303858e916f) (w 0x66245dc3d90705 0x9f414e406780ce 0x22fe24e822e917b 0x1322460c203045d))) (q (q (w 0x90c14548c39016 0x13a2092c1250242 0x123c44e424389d6 0x108c0cc84270392) (w 0x172c1f741c982e2 0x13ae3e0860e89d3 0x158444ec5cd0b69 0x12dc14887b6918b)) (q (w 0x170c307862307e2 0x16b42d884f509de 0xe94251835d0706 0x231e13e88c08b63) (w 0x23261d380bb06dd 0x153a465c4a3096d 0x1f2c1fb482f905e 0x208e41183f08f97)))) (q (q (q (w 0x862466c81d07e1 0x113c38c482f905e 0x226c25b48cf8e22 0x234641282989137) (w 0x22cc1f848d38432 0x235e40483f091ab 0xa7c46cc8050969 0x231411948db84ae)) (q (w 0x237e22b84b491bb 0x1452470c47d0969 0xd1c1fa451589e6 0x2396057867891c7) (w 0xdd4473c8290c29 0x109c22682b70966 0x125c1b748e98846 0x18542d488eb896e))) (q (q (w 0x15442aa84ef09e2 0x138c270800689e3 0x13bc2d2836e89c3 0x12dc10c8615093e) (w 0x2d412b84e389e2 0x169618984b289df 0x21322b1c4f30ac5 0x13cc2ab45a9816a)) (q (w 0x22ae45581a0909b 0x862476c44d0965 0x23be24c84f189e2 0x13be2778257016a) (w 0xdba29cc5390341 0x23ce25988f191ce 0x183c1b784970965 0x125420b48f58b42))))) (q (q (q (q (w 0x163e2c782f291ef 0x12da47cc8050975 0x168c308836d092e 0x17ec2fc45a389da) (w 0x1ec247dc5c90bf3 0x21c247ec7b3099a 0x184c2874871874e 0x13cc2fe48ff8a9e)) (q (w 0x89a279c5790916 0x72c1134901805e 0x241605a821a9207 0x215613e88551131) (w 0x20ea472c0b511c9 0x15cc14e49078932 0x4ec097867c9213 0x243624c84c89217))) (q (q (w 0x1a487c81b0a1d 0x1a4226dc4dd09b6 0x1f042a644dd815e 0x1f543ec83869223) (w 0xfc2489c35d01c6 0x4bc1f84915874e 0x246646e8386922f 0x19ea2d8c3d90b61)) (q (w 0x97433d491b815e 0x247e48780f6923b 0x243c1b7492186de 0x108415b836c9247) (w 0x13d42d68386924b 0x1446304851089eb 0x24a607b89278ae6 0x235c45d492b853a)))) (q (q (q (w 0xd7449048d787b2 0x24be0718718925b 0x19f2498c35d1175 0xe541bd49339192) (w 0x13443684935813a 0x1f663ec80fa926f 0xfd249cc33d05d9 0x153c10c44818902)) (q (w 0x127c1c3493b89da 0xa7c49380fa927b 0x128c13e889a927f 0x86424c84b69283) (w 0x13b42a786111287 0x145e305851689db 0x153e28988690431 0x20241fa461181ee))) (q (q (w 0xf6437348698712 0x15544a149458db2 0xe9c46b49438c32 0xe9c41088c8928f) (w 0x2324348482186ba 0x16b62d6861f0b42 0x187e03881410211 0x1cd44a4c4d50f61)) (q (w 0x2ec278494b889e 0x26c09044f184c6 0x234646882168243 0x12d24a6c44f0965) (w 0x1a0a4a7c45704c2 0x1d40854951826a 0x4f409a862c92a7 0x255e0f6829a92ab))))))) (q (q (q (q (q (q (w 0x8dc462c8c5070d 0x256e12e867892b3 0x2576262861d090d 0x108a4afc8190431) (w 0x1a4a190c4270642 0x24a414f49618176 0x974096829e9253 0x13c61d984f092c7)) (q (w 0x15462a888890975 0x259613183b309c5 0x176410d849d0831 0x18542bd86090aae) (w 0x213c24345578c36 0x259e24d8432909f 0xecc3f14969870e 0x1194262496b815e))) (q (q (w 0x25be1d9836e92db 0x13144b8c61d0911 0x25d6304862292e7 0x892444c8890bb1) (w 0x20041b749019202 0x248c07a48018f72 0x12d442385e09247 0x1786203844f086a)) (q (w 0x211e1d988f1096d 0x205c1c348f18946 0x25e605788f092ef 0x25ee238847310bd) (w 0x17da4bec49b086d 0x10d42f284870c12 0x25fe02381088bef 0x178625184650bc1)))) (q (q (q (w 0x101c232844f0bed 0x26063de84868bef 0x12742e685e9086d 0x125421945b58b6a) (w 0xe1c2da89589307 0xdcc47384b88b6b 0x176225cc2b908b2 0x21b420b45d98c12)) (q (w 0x25664ba85e490db 0x179a4b9c4a312e5 0x113c25a45e78bf6 0x176e2fd85da92eb) (w 0x261608480290209 0xb924bec97d070d 0x11943b14987856e 0xd743b949898ed2))) (q (q (w 0x33c1be498b8ec6 0x90e1218006931b 0x12da4c7c0850121 0x6b413949918766) (w 0x264e41f84ca835b 0x8a24cac4070869 0x15ec2bc49039206 0x265e1aa82ea8af3)) (q (w 0x132a4ccc35d12f1 0x18242f2499b92b2 0x267605d896e8bcb 0xdf2400c35d1001) (w 0x334085899f805a 0x247648e871a9343 0x268e3cf825d0d11 0xafc17988b90afd))))) (q (q (q (q (w 0xb7e15a82de9173 0x622167c2b3059d 0x1124231418982c2 0x5e60af817888c7) (w 0x5ea0bbc15f02ed 0x110422e417b82be 0x60e0ac818288bb 0x8320c2c1590309)) (q (w 0xaac15f420d82b6 0xb6615682d8857f 0x5a216dc2ad05b5 0xaac15e416982ae) (w 0x11d62218474857b 0x5aa204c4450811 0x1124457416b82ae 0x259605d8964915f))) (q (q (w 0x17822fbc43d0bed 0xebc25c45e1887a 0x25ee221897a8973 0x1a3e9c1570fa5) (w 0x137c00344e789ce 0x1e272800689bf 0x68204bc505012d 0x14dc0d044e58a6a)) (q (w 0x68629d81a08a0b 0x83229ac5490419 0x1594120420d8a96 0x14de2c582f28483) (w 0xbca29dc58d05e5 0x164c17945498b22 0xbce2ca82f28a97 0x102219ac5970669)))) (q (q (q (w 0x174420445658ba6 0x162e30084a08813 0x12822c6c6030941 0x184c04b44a18c0a) (w 0x9063098240812f 0x14022c5c6130b15 0x17ec19a45018bf6 0x1636304858c866b)) (q (w 0x148a289c5cd0a25 0x15ec28145238af6 0x139630584e48a07 0x16e229bc60b0a6d) (w 0x183426f457b8c1a 0x1416306850489bf 0x13e229dc60d0a75 0x181c29544f98c0e))) (q (q (w 0x14be303852e8a57 0x16122bfc6070afd 0x181c29a45858c0e 0x16062f785808a6b) (w 0x682003c5ef000d 0x17bc2a441a18bde 0x13f62df84fc8a93 0x149a28dc5bf0a35)) (q (w 0x16fc2c345278b7e 0x139e2df84e68b0f 0x13fa2a5c5bf0a95 0x15b429944ff8ada) (w 0x151e2b685468a67 0x622b6c74f0031 0xacc00c42fd85fa 0x164635280188567)))))) (q (q (q (q (q (w 0x622c9c74d0031 0xbdc00c42b5856a 0xc0e181801885ef 0x622cac6d50031) (w 0x1ce400c45978e8a 0x16fe39080188b73 0x622e6c7570031 0x1d4c00c45d18eb6)) (q (w 0x17be39e80188ba7 0x622fdc7090031 0x197c00c46018e92 0x18163a080188c07) (w 0x62303c6ef0031 0x5c18340198c72 0x18263538306802f 0xc1a006c00d060d))) (q (q (w 0x1afc30440138026 0x15b635f856c860f 0x164a0aac1550b21 0x5742b245918d7a) (w 0x10260ae84088acb 0x165a2c9c6970b29 0x1aac2dc45958d6e 0x16e635185be8b2f)) (q (w 0x17422dfc6c70b99 0x1b0c2e945cd8d96 0x174e35785ee8ba3 0x18022f7c69f0bf5) (w 0x194c30145fb8d76 0x180e35986048c03 0x62302c69b0c0d 0x95c34840198c5e)))) (q (q (q (w 0x814455460784aa 0xac0bc4609840e 0x10620bcc2291206 0x13b42b8460b8bae) (w 0x2ec12a83b3053e 0x184e2b182308c1b 0x5c4114462f8c52 0x6540e1817a8c73)) (q (w 0x1a9613982268cbf 0x1a9e06380cd0b25 0x11040dc831310bd 0x1be235ec4190836) (w 0x8a235fc6ff08ca 0x95c4ad46d582de 0xaec03b851e8ddf 0x1c263ef87b88a3f))) (q (q (w 0xaf2390c5db0831 0x125425947398afa 0x1cf62eb87c90832 0x9c61b0835f04e1) (w 0x219c40d88810431 0x138e47784e286bf 0xaa23a0c0db09c1 0xf5443f474584ea)) (q (w 0xcfc1a182f28e93 0x1d3e22884848e9b 0x13061fb84c10915 0x1d243a9c80b07e1) (w 0x8c23abc39707aa 0x36e06d875b8416 0xe5c43fc3d507e1 0x1f943dd836e9103))))) (q (q (q (q (w 0xfc42e285c31036 0x1e00385088f77 0xb9243fc39b10fd 0xf2441848ef85ba) (w 0x27e04f84e68793 0x240e20384650865 0x17324adc499045d 0x26963d6800d0026)) (q (w 0x1d024d3c34307ed 0x1f943ee40df81be 0x1d062e785c30ac6 0x25d23eec3a507ed) (w 0x159c13349a98946 0x159e078836e84cf 0x8e414281a10ad5 0x15ae22384b2850b))) (q (q (w 0x9444d5c4a7096d 0x7540eb84c6935b 0xabc155836c935f 0x74c4ad89ae9363) (w 0x14dc2cc495b83aa 0x111420c45998696 0x8f429a85389367 0x7540e98234847b)) (q (w 0x15ae220856a8a6b 0x26aa4dac1b70975 0x1c06149ab8496 0x26de0208436800f) (w 0x26e60eb81d31329 0xdbc1ba82b904e1 0xcc421949b19362 0xfc4db49bb865a)))) (q (q (q (w 0x26f62038416936f 0x13124dfc26f0449 0x105a4e0c4470886 0xcac26249c3862e) (w 0x26ca4e2c3db07ea 0x103c2ff49b38882 0x23dc25a44b18962 0x26d60dc89b491ef)) (q (w 0x131a2cec59d0695 0xc7c1e649c78956 0x17b422e49c986fa 0x17c423a445d8a96) (w 0x17b619e82ea88eb 0x174a2f8c25b1155 0x1ddc00b800d0026 0x14442b982989157))) (q (q (w 0x46e187811a9397 0x8c2493c92701f9 0x241e2ac87e5120e 0x105a4e6c7e50991) (w 0x116418484b31112 0xbfe17f83cc939f 0x27461b684110965 0xfc23a9c7530f6d)) (q (w 0x128c46a49d38652 0x275e2b185ea93ab 0x97444d49d9845e 0x236414c489b875a) (w 0xf6c1ea854a91b3 0x3ec3e1823493b7 0xf6c1ea858e8f87 0xe9c05787ba87ab)))))))) (q (q (q (q (q (q (q (w 0x1eb400b89a493bb 0x277e28980f2934b 0xfda4f0c3a507e1 0xeb41f849e3868a) (w 0x279e0af822493cb 0x17424f4c3a50e35 0x27ae3d280170026 0x27b62b785590461)) (q (w 0x12ca4f7c0c90569 0x23e414f49f1894a 0xba24f9c25b08ae 0x241a4fac319059e) (w 0x1444484490784fa 0xbac18c835a9213 0xbac01682e28633 0x9f44838840805b))) (q (q (w 0x27de064837c9083 0xfc440ec81d06dd 0xfc440584c493f3 0x26e64dc829c93f7) (w 0xb624ddc9bb07e9 0x21cc1b642d98086 0x105c24b89fd8bba 0x27fe1848459139e)) (q (w 0x8ca4e9c9d307ed 0x139c06f8a018302 0x10ca501c53d0a72 0x26ec195c32b064e) (w 0x28160b182289377 0x65a503c1e9053d 0x2cc1ba4a0982fa 0x95c25a4a0b8576)))) (q (q (q (w 0xf3c17c83ca941b 0x4bc1d687ce85f3 0xf3e09a89148797 0x188248ac3b30ced) (w 0x128c4ae4a0f8b16 0x1f244ba495d88ca 0x128c4274a118c42 0x32c085484f889e)) (q (w 0x3b42c94a1380d6 0x189c2654a1581d6 0x227431384c6942f 0x170c3e083849433) (w 0x287624b83849437 0x188250dca1b07e1 0x1edc458c4a31162 0x42a50fc3ad04c6))) (q (q (w 0x1f043dc4a2180ca 0x3b403285929447 0x196082810b01d6 0x504512c0ed0211) (w 0x222425d405b80b6 0x414022810a9113 0x28a624b8a1a944f 0x15f626d857d057d)) (q (w 0x285a3e5c7cb0975 0x232a50bc465113a 0x230c1f84a2b84ba 0xe2440b84329187) (w 0x205e40b8436945b 0x25b430ec61d0909 0xb141bc4a2f88ca 0x1f0443e89689463))))) (q (q (q (q (w 0x288e511850c92d3 0x1fa2519c33d0911 0x1fa625183b304c6 0xdc251ac959098d) (w 0x10f420c4a3790da 0xd8c50d4a39880e 0xa7a1b1c39907a6 0xdba51dc25b136a)) (q (w 0xe1a1c8c38d0722 0x80c10c4a3d81c6 0x290613e8758947f 0x290e1bc803106f5) (w 0x3da522c0ad01ed 0x290438f4a478276 0x2bc4894a4189ae 0xf6413e87de9493))) (q (q (w 0xa5c47084c69497 0x15c4310860f11c3 0x80c12b858b0bfe 0x9f425182b1055e) (w 0xabc1568a3c949b 0xf3e1ec83ce949f 0x1012528c86b0431 0xac0854a5386ae)) (q (w 0x2956162837c8057 0x5da52bc0bb0431 0x50c0824a59839a 0x29760a1810a94b7) (w 0x16da52fc075020d 0x50408146138c26 0x17fc2a682188207 0x298e2c5855a94c3)))) (q (q (q (w 0xdea1b9c39506e5 0x27b414c49c99392 0x20f2533c25714cb 0x10ca534c4a3141e) (w 0xab423287d712b2 0x128c3a38a6b8562 0x1ef42424a6d8eaa 0xb142104417882e)) (q (w 0x29be1ec883c8f7b 0x9f43aa84d10e3d 0x11944b684cb0946 0x210c38f4a7187b2) (w 0x65c094814303c6 0x3640be822d0212 0x228c2f2838b0876 0xab42328a710c46))) (q (q (w 0x210e1ec82b1055e 0xaa2539c13911c5 0x80c2c54287850e 0x29d609682988553) (w 0xdfa53bc0ed0201 0x1d4175437f858a 0xb8c03082de94f3 0x10f43a182c305da)) (q (w 0x1d4417a8a6d0e8e 0x135c38f827d09a6 0x1c7a536c4cf0eb2 0x1d643aa8751149a) (w 0x29ee26784d309ae 0x1d1a46fc25b11bd 0xa642b787e50fae 0x128c33f825d025a)))))) (q (q (q (q (q (w 0x1d543a8871f04fa 0x133c26984d70eb2 0x29b63838a6d0cba 0x80c53ec27d0461) (w 0x118a540c0e314ff 0x108c11281cf839e 0x10f4369874302e2 0x1d54251875114d6)) (q (w 0x1bb413e87470e87 0x135c53d87590e3e 0x1c1c53684cf09a6 0x29043a186ec94d7) (w 0x1c1c26784d314f6 0x29ac1a887470eb2 0x197403a88428e87 0x188c45186d3149e))) (q (q (w 0x1cfc3ac874714e2 0x85a369c7070e86 0x48a3a3c16310ce 0x1b4c39d412384ea) (w 0x1b4e40684ca84eb 0xac415783d914d1 0x1c1c10187430e7e 0x5e2421c73b0eb2)) (q (w 0x41c52a817980ea 0xe2c32e80d9019e 0x1cdc31188a3149e 0x1d641ec85b1107a) (w 0xabc15688430dda 0x1c1c39d87430e7e 0x9d426687508cbb 0x1c7a32ec65d0eaa)))) (q (q (q (w 0x9d43a8865d09aa 0x19760be819284eb 0x1092383c2c505c5 0x4d414c474382c6) (w 0x290609a88d29087 0x2952527c35505d9 0x1d43fb4a69818e 0x29b603a82ec94d7)) (q (w 0x8a2538c0cf0451 0x42253dc171018a 0x5e40834a8380ea 0x2a1612b829882f3) (w 0x8ca543c0b50fa9 0x5c2cb4a898fc2 0x2a2e3b38013001a 0x2a3606280cb0b2d))) (q (q (w 0x212444b83e9114d 0x8921f4c27d0946 0x7cc285489782e2 0xc41bb82ce83e7) (w 0xc5c1c682f286ef 0xa04141885e8a17 0xe9425189fa951f 0x2a405e82429523)) (q (w 0x168e1d285a29527 0x3400980170c01 0x2640904a958cda 0xd341a880128243) (w 0x38c3f08230952f 0x27aa54cc7c10ab2 0x142a4f5c7a5001a 0x86425a80230486))))) (q (q (q (q (w 0x64254dc217096e 0x862014c02f0052 0x98c44641918c12 0xf1441846098946) (w 0x85c0df84ba9063 0x22363e4886704c2 0x220a54ec32705b5 0x1a5254fc27d07b2)) (q (w 0x114075815500d2 0x296c0a1810b008b 0x41c03a86949543 0x2a7c3644aa3813a) (w 0x227455086a1154b 0x8cc2b186290ac2 0x42a550c15b02b2 0x1ab455086b1028a))) (q (q (w 0x2a8c02280d90d3a 0x97446a4045813a 0x272c07b4aa1875a 0x25de4bb84369397) (w 0x66236ac0d10da9 0x32c0aa4aa380ea 0x20b41c24155818a 0x5140aa8104905b)) (q (w 0x55606c887b00be 0x8ca553c171113d 0x23741c24aa981c6 0x2aae0b8842291bb) (w 0x119426583d90d59 0x133436084cf0d62 0x22642b186290d72 0x1a7413e815902b6)))) (q (q (q (w 0x2ab626886a10d92 0x2a9e3548aa70d69 0x131a4cdc99b0869 0x2ac613e8aaf8aba) (w 0x1a52474c09d11d1 0x1b2413e823702aa 0x1a8434e815b02b2 0x2aa4328415589ae)) (q (w 0x1a740ad815902aa 0x119435c41558d5a 0x9f426384d30d82 0x158c31486c90946) (w 0x1a7426b86a102aa 0x162a0aacaad0d8a 0x2ace0ae815b06ba 0x2ad625183d912d9))) (q (q (w 0x1f9455bc6c90d72 0x113c20c85d51573 0x1b14356815d02ae 0x5760aa86b1155a) (w 0x2aee1b682b7084d 0x2aa60ad81591551 0xd7455d8ab90b41 0x2ab436286ad074a)) (q (w 0x1ad40b881550d62 0x227c3544ab982ba 0x57435a81711572 0x128c1ec84c482bb) (w 0x5760ae86948d6b 0x10f45598aa70d29 0x128c55b86b90c42 0x1ac43568aad0d8a))))))) (q (q (q (q (q (q (w 0x576364815d02aa 0x1aa403a80d910ad 0x158c5598695046e 0x9f441d86290c42) (w 0x56436484a307b2 0x1ac4356869d02b6 0x1a5655686c502aa 0x158c44e86291549)) (q (w 0x19440718aa90ac2 0x1ac4356869d0d2a 0x1354350415582aa 0x5560ae86c102aa) (w 0xa1a0aec3a50fc5 0x9ac44b42878286 0x1a6413186748d2b 0x85c34c467582aa))) (q (q (w 0x56c433815702aa 0x2adc36046758cea 0xbb2354c4d50d62 0x135c354431d863a) (w 0x1a7436488c70d42 0x56433a855b0c42 0x40233ac1550d32 0xe8c4d346a980ea)) (q (w 0xb4419e82e28d73 0x133c36246c1856e 0x134436247e38cea 0x18a454f46758cea) (w 0x2aa407185631496 0x1b2433a86a10d3a 0x156a358c7e30d62 0x56c0ac8899103e)))) (q (q (q (w 0x1a740aa869902ae 0x1b243588651008a 0xef2022c6750d42 0x125c45d41558616) (w 0xba20abc9c5064e 0xe94271415985a2 0x11602286ac82b7 0x2192328c0690215)) (q (w 0xc8c23146758c4a 0x1a764ac896c8d33 0x1592204c2b10811 0xc7c1bb42b18562) (w 0xdde0678a8c863f 0x240a285c4410a15 0x4d444d4565887a 0x1ab618589ce8d43))) (q (q (w 0xbfa28fc0b90a3d 0x7ac4f942ff85ea 0x1b161d789fe8d63 0x27d2364c12f13b9) (w 0xbca3f1c2e90062 0x27a40fc3970746 0x86a04fc0450156 0x1142be40ab82ce)) (q (w 0x15643e08a888afb 0x226e51180f690af 0x127c25b88e712dd 0x22fc21a49038932) (w 0x14ec2de83e0917f 0x256606889ee8b7b 0xdb2089c113024d 0x90c2be82f3073a))))) (q (q (q (q (w 0x82c1194127808a 0x16941b649a781ca 0x27163e4881b075e 0xdb425b80250be1) (w 0x1143e4881b06de 0x136c28380be8be3 0x32c51040bf808a 0x3b40758602939f)) (q (w 0x22264448a3893bb 0x63e150818f0215 0x63c150c075032d 0x63452e418f819e) (w 0x89a0c6ca71019e 0x6340c789ef819e 0x95c1f4418d94e2 0x5c00c418f8406))) (q (q (w 0xfa63238013001a 0xe941f788090f71 0x39407380be8c8f 0x76c244480981c6) (w 0x20344b649f383a6 0x281e09b8a0693ff 0x9f410189ed052d 0x25c64b884ca93db)) (q (w 0x1064189845310bd 0x1312189c0450836 0xb6a510c4a907ba 0xf7c42f4a238b12) (w 0xfc252ec04507ba 0x25ea546c3f50616 0x11435e497b808a 0x136e02284da8d7b)))) (q (q (q (w 0x9c226fc04509bd 0x1141214271808a 0x138602284e08487 0x14f2273c04509cd) (w 0x11429f453d808a 0x14e602285388a7f 0x1412272c04509c9 0x1140d04505808a)) (q (w 0x26c602289b08343 0x8f242fc04510bd 0x114003423d808a 0xa160228284800f) (w 0x280a06fc04501bd 0x1145474a03808a 0x6460228190951f 0x2a4a54dc0451535))) (q (q (w 0x13343b44045808a 0x14c40c24a938ed6 0x15242dd4a9f89ce 0x14f20aac155154b) (w 0x7a442f4aa789ce 0x15e414c4aa98b32 0x10f44cd4aad8c52 0x60a4cdc40708ca)) (q (w 0x27e2297c5390a5e 0x132a559c3d3072e 0x38c44d4ab787b2 0x3400986029573) (w 0x2fa55dc785002e 0x254020858b0426 0x1ee40128115081a 0xdb425b84b30706)))))) (q (q (q (q (q (w 0x206c3e488a306de 0x2a4435a86210c46 0xf641ae82750946 0x84e12182f2817f) (w 0xae404a8041064e 0xe0c3dc83ef004a 0x228c2e5836f06da 0x188431186271036)) (q (w 0x2792206c3d906ba 0x127421a49e5826a 0x2af62b1887d0466 0x11cc1418aaf1181) (w 0x2b43404aaf82fe 0x86401187d2957f 0xf4c2c747d3842e 0x95452b4ac187ae))) (q (q (w 0x80c071823094af 0x2b16027856c9587 0xb6a3dec4490f79 0x61216dc58f0b0a) (w 0x264085418583b6 0x25ec2634ac78212 0x2b2e25187d69593 0x217a566c465109d)) (q (w 0xb442b24acf88ae 0x2b4e26887a895a3 0x1faa56ac0cf12a5 0x42417683d90062) (w 0xd1c03a895312e6 0xfa426b8abb06b6 0x119417d83050602 0xc6256bc7ad0f4a)))) (q (q (q (w 0xc45638109158a 0x108426b807512a6 0x78c56b843d0f22 0x1e940fd84490602) (w 0xa9c56986e103fa 0xf6409c89fa8633 0x1d9c3bb8abb074a 0x10f43c887bd09ae)) (q (w 0x1194182830105f6 0xf644554ac58946 0x135c55d834712e6 0x1194182830105f6) (w 0x2a543d687a5158a 0x7f41f48ad30632 0xbec0f186e103f6 0xc063cd83050602))) (q (q (w 0xe2218cc0e310ad 0x90c51143e981c6 0x288e0b1842292e7 0x2a56119849f1479) (w 0xe1255dc3650b15 0x12c0894ac581ca 0x25fa089c00f009a 0xd5c100497f809a)) (q (w 0x944044ad385d6 0x38c336480986da 0x78c09481411082 0x210256bc3010e5e) (w 0x21061ec813b01c6 0x2b661ec8a4b0711 0x108a56dc1350d19 0x6c40d787911072))))) (q (q (q (q (w 0x97434648398892 0x2b7e12a868c95bb 0x1ea2570c04f05bd 0x8c0b44add95ba) (w 0x2b96412829695c7 0x2b32573c0ab1405 0x1e943d48acd887a 0x38c3bb4ae9899e)) (q (w 0x78c37e8adf13da 0x2bae180872f0e2e 0x1e14574c4d315d1 0x2bac41c87771082) (w 0x1cbc0f1871704fa 0x2bae18087ad0f36 0x1fec11384bf04e5 0xc040d881a9019e))) (q (q (w 0x20f41ef8a9a84e7 0x80c3a5843f0946 0x1e142328ab6887f 0x1ea426684cf0f4a) (w 0x1f9443387c9087e 0x15bc2b880e501ce 0x1bf456f829713da 0x1ddc38b827d04e6)) (q (w 0xc043cd872f03c6 0x2b1c017856c84e7 0xf6456b805b0216 0x1c5c0378777032a) (w 0x133426782010f0a 0xc043d681af0352 0x142a21fcaeb0cda 0x232c0c08471008a)))) (q (q (q (w 0x131c41d8219096a 0x1f9443387c91182 0xa5c2b785710ab2 0x95c251827d0406) (w 0x1d2c21f87a90adb 0x1d9c3cd872f03c6 0x19b438b87ad04e6 0x65221fc30115d6)) (q (w 0x200a54dc06902de 0x9744b783b31206 0x128c352809d0d1a 0x1cbc0d881a90f52) (w 0x25c2352c35d0602 0x10f403783d91272 0x1e94100878508ca 0xb3c35284cd099e))) (q (q (w 0x20e420584071536 0x9f43bb843f0dfa 0x19b413987670e2e 0xbec0d781a915d6) (w 0x1e6c180872f03c6 0xe9427741a98f5a 0x3a626f80e884e7 0xbee16b80e712f9)) (q (w 0xa720d4c1a90dc1 0x14416f443f8276 0x200e41c86e08d4b 0x24e60d481af0311) (w 0x9f43dd83d10225 0x6c40d787ad0516 0x1c5c180872f060a 0x44e0d4809d1272))))))))) (q (q (q (q (q (q (q (q (w 0x44e08983a70d19 0x1ddc33680e31251 0x78c089876714e2 0x1c5c0c583010e5e) (w 0x2b6c122809d0352 0x2ba2089c3010e5e 0x1cbc0f187ad04fa 0x1e6c38b88390602)) (q (w 0x1e1408982248363 0x8a40d4818b0362 0x1eb2089c1a90316 0x1cbc0f1829d04fa) (w 0x22643d641b18602 0x6a40be856f0ab2 0x1bf410183010e5e 0x4a44bf41138226))) (q (q (w 0x6bc0c481130362 0x19b2089c7170352 0x44e370811315d6 0x27220d4c4490845) (w 0x206c49241af819e 0x1ad405f86210f22 0x1e6c232844906ba 0xe943d684d50f4a)) (q (w 0x13443d484d70f0a 0x1bf4304868c8363 0x18843b387c9035e 0xc143bb86b50362) (w 0x1e6c23284d10f52 0x13543d284d70f0a 0x28e20d7c66d0f5a 0x64c3c88163089e)))) (q (q (q (w 0x8cc0be86e10f7a 0x1c5c08980e30fc2 0x18842eb86290ac6 0x119435a86231146) (w 0x1eb41ec84d10f52 0x13543d2879b035e 0x1ee20d8c4d70f0a 0xe941ae8a910ace)) (q (w 0x206c45181b10ece 0xf6435a86210c46 0x1e6c23284d10f52 0x13543d284d70f0a) (w 0x6be3bb81af0f5a 0x91456f89ef0df9 0x18a409a85790532 0x1c5c13e84cb0d1a))) (q (q (w 0x1e6c23281af0e5e 0x1ddc1ec84cd0f4a 0x6c626787850f5a 0x189c2e583cf0d19) (w 0x1d9c38b827d0996 0x1e6c23281af0e5e 0x1ddc1ec84cd0f4a 0x6c426787850f5a)) (q (w 0x1f8431784ca8363 0xf64071827d1496 0x1e6c23287170517 0x19b43d684cd0f4a) (w 0x1e140d7872f0362 0x13a20d8c777099e 0x20f41bd8627072a 0x1ea439780cf0e2e))))) (q (q (q (q (w 0x6c426c8493067a 0x112c08981af07ca 0x1eb43bb83d90892 0x1f9441e87168603) (w 0x1d9c1d283ef0b86 0xcf43d4872f0602 0xf940d884d90926 0x11242258113035e)) (q (w 0xc063d6877707b2 0x85c182c1630325 0x18a40be884d0dc2 0x44c41e8203031e) (w 0x1ddc1ec871704ae 0x6c43d481af0e5e 0xc0618086fd0f5a 0x86411880950fa5))) (q (q (w 0x237c4ba81810406 0x158c2518257118e 0x18843e48629109a 0x200a04ac27d1596) (w 0x6c456e444992ea 0x1bf422481af0e5e 0x2b2c31087c9012a 0x1d2c3cd871704fa)) (q (w 0x134c3d281af0e5e 0xc043c287ad0946 0x231a180c1b10f52 0x10c4453444982fa) (w 0xf645258ad90fc2 0x112e071827d0516 0x10f437083050831 0x175c0898407089e)))) (q (q (q (w 0x44e25187d70c42 0x1bf437081710351 0x5f408980950f22 0x1f5c3148563046a) (w 0x112c3c284d30f4a 0x1c5c3bb827d01c6 0x1d2c3d684a30f36 0x6c43d481af0e5e)) (q (w 0x131a089c3010cda 0x6a623284a31422 0x1f5a0d7c3d907dd 0x18944ba8487051e) (w 0x21f42f387c90be6 0x128c232844f0bc6 0x114c228885e8363 0x1f7c3f0862e8603))) (q (q (w 0x9f4071883d060b 0x13a6452896c8927 0xa5a2b3c1b10ac9 0xfa2317cacb107e) (w 0x11c426243e987b2 0xebc259466d87b6 0x1b86132885e8d1b 0x1bf6252838d0965)) (q (w 0x1c5e06e80e10485 0xa5a397c4a312d9 0xfd23a5c25b03d6 0x13e429c47678e9a) (w 0x4ec54244f980b2 0x1e161d689168eef 0x38c01e803b1529 0x1e6e185848a8f23)))))) (q (q (q (q (q (w 0x14f202cca0700b1 0x27123d2c27f04f2 0x125421a47a986ba 0x1eee232896d0f5b) (w 0x13823dec3a913c5 0x60417d47df81ce 0x7640ef843485f7 0x200e05e84e08fc3)) (q (w 0x122241cc1430d51 0x2642453c3310652 0x15f41b6491784ba 0x90c16b8386924b) (w 0x270c1b649398e2e 0x16ec1dd49718572 0x21416f45498a92 0x25f617380910676))) (q (q (w 0x12d24e1ca9d0705 0xae41b649c988b6 0x2846137867c93c7 0x12d254ac717103d) (w 0x9f42634a9b894e 0x2b5e188857c956f 0x3e419680211171 0xc443dc8391070e)) (q (w 0xe461ae836f06e2 0x9a613481a10ad1 0xbca106c4e70419 0xf741ef84a30f52) (w 0x94c0b2821e8ad3 0x272612d89c895b3 0x17fa54dc24b1535 0x121256dc447088a)))) (q (q (q (w 0xbca56ec327065e 0x132c264832f0952 0x14e0428052865f 0xeec2dd8581057d) (w 0xe742c740858622 0x12b42ff42bf875e 0x2b5c1b843bb8a72 0x77404144ad86de)) (q (w 0x152418b879a8107 0x17fa0eec8a7071a 0x130c2ff42118422 0x1606072875a8987) (w 0x6ca105c20b0986 0x44c0e441b38226 0x130e08988ac8393 0x32136c11304d9))) (q (q (w 0x44c009400d8226 0x5e08980168027 0x2a5a0f9c11303e5 0x44c14345bb8226) (w 0xa1e10485fe8227 0x16fa3adc22b0bfd 0x229e082879b81d6 0x1992143c4a7050d)) (q (w 0x14f20a5c1430296 0x139413348ad84f6 0x2a5e06285b884cf 0x269256bc0710fed) (w 0x60a4d2c351069a 0x139c1068531033a 0x101c3fc843505ae 0x676203887d0bfe))))) (q (q (q (q (w 0x193a106c0af0d25 0x5f44ca45318176 0x2ba605d867c95bf 0x2bae33280af0d09) (w 0x195a576c20d0ce5 0x1962298c8e50a62 0x2bc63748aef816a 0x85a579c2570975)) (q (w 0x246c32c4af58932 0x1f4c0da82969237 0x94c29e47d3842e 0x97433b4af7848e) (w 0x2bee03a82e895f3 0x2bf633280b50de9 0x18b257acaf5096d 0x57c1144aff826e))) (q (q (w 0x19bc05a86fe9603 0x2c160a286849607 0x65a583c1410c59 0x113c20f4b0983fe) (w 0xe941d785bc883f 0xa4c0ee4b0b871a 0xa4e03a884483bb 0x18da586c3a70d25)) (q (w 0xe943484b0f868e 0x4f44714b11874e 0x2c4e44e838291c7 0x85a58ac0270959) (w 0x84a58bc25302ca 0xc9c1794b198576 0xfd44408a8d0e2e 0xab41ec80f10166)))) (q (q (q (w 0x108c12288a89637 0x1a540f981989153 0x17c53b469582e2 0x2c7622d816894ef) (w 0x2c7e05180b30485 0x1aa2454c8a90445 0x6fc10b46a9960a 0x2c864d78296837f)) (q (w 0x1aa604e80bb0d51 0x25ca591c46d090d 0x7640c14b2595ba 0x23040c284ca8307) (w 0x2c9e26986fe830b 0xe0a594c8fb0911 0x22742e587b91636 0x7041334b1b86ba))) (q (q (w 0x12dc259823903be 0x128c1d287b70726 0xf3c1d3881c8383 0x974423481d86ba) (w 0x4a454148478946 0x1f9430c81c09657 0xe941b785a110e6 0x2cbe4b686f8965b)) (q (w 0x7023f6c7ed12e9 0x189c25b883d022a 0x286c2d7889d0f92 0xf641d288010f72) (w 0xf8208ac4a306ba 0x185c51e86fd065a 0x7062ea85db0f82 0xd741b8890f0fa9))))))) (q (q (q (q (q (q (w 0x7d60fa819887c3 0x25ba37ec8171479 0x261a40bc12d123e 0x79414d490f85a2) (w 0x261e15c8548923f 0x206c2eb8971065d 0x2e42e284950486 0xf6420688d70992)) (q (w 0x9f440e83cf0eae 0x2e609a83a706ba 0x10361ec8a4b0f71 0x206c289889d0721) (w 0x892598c55b0ac2 0x260a599c4b7048a 0x12f4211498388ca 0x7841368896966b))) (q (q (w 0x1d459bc1950332 0x4a450d4b3982e2 0x9f44e54b3b81b2 0x3ac2f74b3d825a) (w 0x17c07687f6967f 0x229a5a1c5bf1683 0x1732453c14514ee 0xbec1214b4580be)) (q (w 0x16fa5a3c7b505e6 0xbb25a4c06900be 0x1440c442cf859e 0x65411481e10fc6) (w 0xb3a5a5c0751546 0xb3e4fa82f5066e 0x1e043d083a511ad 0xbb415b886f080e)))) (q (q (q (w 0xd740a284d90922 0x1e5a17ac129054e 0xbd43438729108e 0xbb217ac2a706ba) (w 0x1e244378403056e 0x1ecc3cf881d080e 0xbd434887330f2a 0x5e408482a7013a)) (q (w 0xb7c028804f032e 0x5bc4fa82d1059e 0x1d40e48b4b02c6 0x17f217ac35d06ce) (w 0x27f420d4b4d8af2 0x5c443c8b3693fb 0x17cc51982ec966f 0x1194437887d056e))) (q (q (w 0x1e2c3c384070aca 0x15943444a338f02 0x16cc1d385e70d1e 0x2d3e1ae88bb11ae) (w 0x17e42e2833d0981 0xadc2d3881b05da 0x101c1d3886f06de 0x2d3c3d088fd0d26)) (q (w 0x133c257835d1466 0x251c34344c1899a 0x4a426087970efe 0x4240f1809d0442) (w 0x144027819702f2 0x27d416782d105be 0x2d2c267816302de 0xd9c17a8075166e))))) (q (q (q (q (w 0x159c38c42f586ba 0x130638d87130e0a 0x1e4c394827d1595 0x6522b3c4d309ae) (w 0x8d402a894782fa 0x19bc13e80e301f2 0x28ce28a85630e62 0x17fc21a822b098d)) (q (w 0x28e42ea887d0fca 0x25ca5a7c40708ca 0x8d451e8b518086 0x177c2ea85630f82) (w 0x156c1184b5381c6 0xdac24e873d16ab 0x2cc5a9841f0832 0x107e071835d0146))) (q (q (w 0xbcc15f82b913f9 0x28c0598b1f09c2 0x2bc09683e093fb 0x1564105824287c3) (w 0xf7c28682d705e6 0x1f544898921071a 0x38c1ae812d1572 0xb4c1cf85bc8417)) (q (w 0x4b455c89131242 0x121a1cfc0e306ba 0x15407c4913836a 0x78c0b1865c96a7) (w 0x213c5a784350cbb 0x101c22781b104fa 0x19bc32d84a308ca 0x199c33886730cd2)))) (q (q (q (w 0x281420f484f8cb2 0x1a2220fc44f013a 0x124c1ef841f108e 0x1e843ce872b04fa) (w 0xd74389879f0f1a 0x175451c441f84ea 0x2cc114819d02c6 0x6761ae809d0146)) (q (w 0x18c03680930bdd 0xadc15d82e909c2 0x6744798a37057e 0x119416882d705a6) (w 0x233c26084070946 0x1c6c388871d0e32 0xbd4427841f04ea 0x134c26b84cf06ba))) (q (q (w 0xb5c0c085b4833b 0xf7c1ee89fd0983 0x1ebc398827d0926 0x16d620380e306ba) (w 0x27f6251844f169d 0x12ac1048a0f138d 0x8c424c84c6940b 0x17542b18a0f8fca)) (q (w 0xf7c1ee83130bbe 0xd7413e8a050e12 0x27f43484b4f81c6 0x2bc11481630b6a) (w 0x1a3a2dac35d013a 0xd743d78731108e 0x5fc0f58a5c93fb 0x128c2f08acd0972)))))) (q (q (q (q (q (w 0x4b4348827d06ba 0x1c2411282451396 0x119413e8a0501c6 0x26525abc35d080e) (w 0x5fc11a8b5993ae 0x9f45ab8163169e 0x2d3e232840701c6 0x113c47983b30cf9)) (q (w 0x27f45a787330946 0x135c269835d0b6a 0x17040e045b5899e 0x17543e087b91272) (w 0x2cc11481631472 0x38c1ae809d0146 0xe7c34940a3889e 0x113c0518a370572))) (q (q (w 0x16d43d987b10e6a 0x134c1f2835d080e 0x24e2051c4cf09ae 0x228c06d83910166) (w 0x158c28a881b0ad2 0x18a431086230926 0x1ca43ca856704fa 0x67407180a30f2e)) (q (w 0x135c267884f083e 0xbd413a835d09a6 0x1f244d585f08147 0x2ce251883d0c42) (w 0x19bc05984d50cb5 0x39c334847308ca 0x4541ec80bf01ca 0x199c32c827506ba)))) (q (q (q (w 0xbd43328671074a 0x2ce17a86730146 0x4d405c80e71435 0xf641ae83a7014e) (w 0x207432740b98c9e 0x2e633380b9017f 0x19cc05c84d10cb5 0x9d432c86650166)) (q (w 0x1eda059c0a305ea 0x92c3f285f104fe 0x17142e180e101ba 0x4ec4f08a1b11aa) (w 0xf6425183a506ba 0x77c11e85fe8173 0x168406e845b1522 0x2004479812f0d92))) (q (q (w 0x101c48d8b2d06de 0x128c1ec80b90e26 0x1c6c388870f074a 0x2b220cec27506ba) (w 0x11643f28287151e 0x16841ef83dd08b6 0xecc4b7880111e6 0xd743c08685080e)) (q (w 0x1e243bf8aeb0946 0xe9c34841c181c6 0x13741cfc801047b 0x38c0e083d9022a) (w 0x28c17a8275033a 0x205c342419d8166 0x107e0ce871c8383 0x21a226ec79101f5))))) (q (q (q (q (w 0xf5c19f856785a6 0x17061d289208b6b 0x21bc51b801f1639 0xb9c2c782b70a56) (w 0xfdc02a833d0d8a 0x101c349812f1246 0xf4c1eb87970f42 0x206c2e280e31002)) (q (w 0x16843e08a3d05a2 0x1e2c10683a506de 0x2cc13a819d0146 0x6743d9835d083e) (w 0xb9e071840c833b 0x1f0a20fcaeb1236 0xec416d803d0086 0x38c342812d1492))) (q (q (w 0xae418b8a368763 0xf8415d820a8be3 0xec420385f10a92 0x1dfc13e84af06ba) (w 0xec609686848417 0xf7c1ee820b1242 0x1c3c071827d0e12 0x19ea105c27506ba)) (q (w 0xf6409d8ab9103a 0x82e20f820b0a93 0x4ec1068b0d1241 0x82c38e878b01c6) (w 0x2844113420b86ba 0x1c12106c09d015e 0x134433e441f89a2 0x38c40085f1874e)))) (q (q (q (w 0x201c1ec820d083e 0x674257820b0fe6 0x28e17a80a30166 0x2ce21182c3039d) (w 0x134c112819d884e 0x274454420b82e2 0x188440d87c906de 0x9f425183d90f6e)) (q (w 0x10d2106c3a506ba 0x2b3a234c46902fe 0x83433946c588aa 0x5c432c86710cca) (w 0x38c0e0420d8416 0x2741ae87890e1e 0x1c6c05c871c8383 0x82c31c81c104ea))) (q (q (w 0x1b26039864a8173 0x38c20685c10f65 0x8340e0813b0172 0x18e404e820b06ba) (w 0x128c30c8b328173 0xe941b7867310e6 0x82c0b886710cca 0x248a0e0c639013a)) (q (w 0x18fc34283b30256 0x38c34a805500e6 0x1e2438786b30e4e 0x2782106c09d06ba) (w 0x18d41ec85c50272 0xdbc039871d1036 0x1a7c38d87050d2a 0x834588809d06ba)))))))) (q (q (q (q (q (q (q (w 0x1b2234fc20b0c72 0x1ccc50d86950272 0xd7408a83d90d8e 0x4e432646c981c6) (w 0x1a5402a80731246 0x38c36486cb0e6a 0x7041068b110d3e 0x82c31c809d0172)) (q (w 0x2e605182f506ba 0x193c32d881d0cc9 0x89431c826f013a 0x1c9a0e0c1710ce6) (w 0x9141378685167a 0x38c31c8225013a 0x8360b8870f0f16 0x19ec071840d0d25))) (q (q (w 0x1ec03b857c8d3f 0x148c40d811f06ea 0x286c2e785c501c2 0x1c7431a83d9079e) (w 0xe9c09d827506ba 0x272c1e8812280ef 0x91403b80e31436 0x24c04d8099044a)) (q (w 0x1a7c1d380d502a6 0xd741b3828d0276 0x26fc3824077813a 0x4bc09c862c80f7) (w 0xf644df87348127 0x1ec07180931436 0x83431c80770be2 0x1b403984cf0382)))) (q (q (q (w 0x102c0b880b9166e 0x1de17a835d0146 0x19e203dc0eb0c09 0x5144a9809d108e) (w 0xd7426b87030dd6 0x1bac37788d48137 0x36408482890252 0xe941ec81150946)) (q (w 0x356436836c8173 0x1c0a091c65f032d 0x1d404d86f50172 0x26e03b87010dd2) (w 0x7b42458b4d0539 0xcf41ab8633026e 0x54e1f086788173 0x18cc51e81370fb1))) (q (q (w 0xb8c02a807305a2 0x2e40a982b705da 0x2e6071835d089e 0x15a44518b1f0721) (w 0x188431185151036 0x1be42608acb0c52 0x1bac13e84930172 0x134c26b87030dfe)) (q (w 0x38c380827506ba 0x1dc374809b0cae 0x38c08a87028173 0x2e437a87010dd2) (w 0x26e03b809b0cae 0xf3c33c40b9899e 0x9f443286270b96 0x1be426886ff0dd6))))) (q (q (q (q (w 0x1ba438183d9099a 0x1dc05c86f50136 0x26e3c880f880ef 0x21cc24a86190965) (w 0x116415c836d01aa 0x35602182348173 0x19e208ac1e70539 0x182c2874153825a)) (q (w 0xdc410a841a85eb 0x85640d85d70b16 0x142a1bac1671055 0x1ee410383df1272) (w 0x16bc2d081670962 0x8541b8886f146e 0x2d420384a306ba 0x87c20a8a0c842b))) (q (q (w 0x16dc2d7884d0f92 0xf416d44b184ae 0x3e43dc838707be 0x13061ae850f0b5e) (w 0x59c0c8827f1641 0x16ac426821f15b2 0xdc41af85710c42 0x21cc30c8af28a17)) (q (w 0x2c2a2f8c99d0766 0x17e41c387b915ba 0x8642a685530f82 0x2a405e8b248c17) (w 0x8641c384070086 0x1f042ff85f90466 0x183c30b8563109a 0x113c1ae89750c36)))) (q (q (q (w 0x2b742de45ff8406 0x1f042fc83870f72 0x16f61ae860f0c2e 0x16f450684990c15) (w 0xebc05a825706ba 0x182e03b84ef073a 0x79c179846f090d 0x59c0b281910e2e)) (q (w 0x185c2ab884d0bf2 0x1a3a237c0e10c36 0x2c144a9465f92ca 0xd7422785f107ca) (w 0x79c591469f80ee 0x217c16a83828d93 0x814364819114ba 0x59c34982d58432))) (q (q (w 0x12e42ab8ad9073a 0x17e434f809d09c6 0x183c30b884d0f82 0x113c4ba85f10c36) (w 0x1dc12b835d0cbe 0x17c4349465f84ea 0x197c25187b1089e 0x13022f8c07706ba)) (q (w 0x128c25c835f042a 0x2d4a10ac39d06ba 0xb442aa82e90a26 0x12c420a8387043e) (w 0x13bc1ae8215056e 0x1ec449782570946 0x85626980770ea2 0x186c0b18a330e31)))))) (q (q (q (q (q (w 0x128c10a84b50aae 0x83c58187b10cde 0x1dc12b84d3051a 0x9d42ff8658842b) (w 0x39c54f44b1816a 0x2bbc1018899012a 0x2f433986c90962 0x158c22780b50152)) (q (w 0x9d430b85f90c36 0x12c603b825712ea 0xb54339846f0b79 0xdc456c839d0576) (w 0x9d425888f30972 0x21343e088290bf2 0x186c30786150c2e 0x113c12b835d12ea))) (q (q (w 0x38c38e42d580ee 0x128c3ac86730c16 0x17c410a844f05aa 0x2b0a10ac4d307ca) (w 0x1c6413e87bf1032 0x229a16ac7b10cde 0x2a7a237c1450ca2 0xa5c01f81d30576)) (q (w 0x8c42c087d706e2 0x1f9443985711132 0x15342aa88670ab2 0x9f4237809d0432) (w 0x1d541ae871b0406 0x7ac55344b18f66 0xa5c01f81d30576 0x2264118858106e2)))) (q (q (q (w 0x219c2ac88730ae2 0x27410c854d0aaa 0x12ac38d827d08de 0x1dc1ae84b10932) (w 0x1e6a0e9c7b30eaa 0x181c0e944b181da 0xcdc16f41d380ee 0x168225cc2e905da)) (q (w 0x8461b8886f0422 0x13061ef82d31459 0x17e43df81dd06dd 0x157c09688671036) (w 0x2b0c3e387090ab6 0x2d438d827d01c6 0x1dc1ae81d30ce2 0x134c3d7875507ca))) (q (q (w 0x28320e9c2150f66 0x259434341dd88fa 0x8563cb84a300ee 0x9f40718b311585) (w 0x74c10a87948b7b 0x364442821883a7 0x80c2378a6b013a 0x13c2df42158e36)) (q (w 0x5cc164842488df 0x15e442687d2884b 0x102417d80448be3 0x179c44e854b0432) (w 0x219c2b4858b0f52 0x157c2b083df07ba 0x9f411887090ab6 0x80c12b835d0946))))) (q (q (q (q (w 0x144c43983908813 0xe462a685550f82 0x211c33d45698f7e 0x17fe0a28953013a) (w 0x11341b888e71419 0x58c2138423056e 0x19645788391043e 0x128c20485ff0c17)) (q (w 0x95c205820f06ba 0x17fe13a80d900ee 0x1c7410184f10d25 0x17fe03b85ff0cbf) (w 0x83c1ae84090c15 0x128c13a82570816 0x11415884a08c17 0x9f404a80e70be2))) (q (q (w 0xd740548af10406 0x128c13a8257041e 0x18a42b888e08563 0x8642f888670c36) (w 0x80c13e80e701ca 0x211c33d84a304ae 0x29ac16a860b0562 0x1dc12b840b06ba)) (q (w 0x38c2b442b184ea 0xac432f42d5816a 0x134c0e980770bfe 0x181c13e82148563) (w 0x1c6a10ac0770e36 0x85433880b50b7a 0x1dc15887550f66 0x109a0e9c1d30816)))) (q (q (q (w 0x2cfa10ac1730592 0x3ac2e642b181da 0x1054579456981da 0x219c3e485a3042e) (w 0x16f610183a504ae 0xfbc2cf813d0695 0x1ed41e9804507e2 0x2a41ae8b4705f6)) (q (w 0xcb45a842fb817a 0xd741c387b90466 0x232c27587b88697 0x156c3a3819889d7) (w 0x1a44f6823103c6 0x1e2c301820304fa 0xf64275459f8e1e 0x2a41a544eb874a))) (q (q (w 0x17142f184e305f6 0x6c101855b0b5e 0x173438e80b90b7a 0x95c1ae84eb0f2e) (w 0x3b4075859f074a 0x9d403b825708ee 0x13c4347401b81b2 0x136205cc7190406)) (q (w 0x6e0e9828d0036 0x162c10b840f0969 0xa8217dc8670f92 0xa5c44c81e302fa) (w 0x9f417d85710ab6 0x1dfc3c582030946 0xa8612b835d0e1e 0x1d4083809d09c5))))))) (q (q (q (q (q (q (w 0xbee1d2807704ae 0x6c0e980770542 0x13c45828a828037 0x28d44ca42a18406) (w 0x9f41968b0a8697 0x1f0456187b9147a 0x38c3df854d0ab2 0x1cfc33284ef0e1e)) (q (w 0x1dc12b81d306ba 0x29bc339440f8036 0x9cc32c85bd0c42 0x103c139866700ee) (w 0x207200dc0770036 0x21ac52b440f8176 0x1a442cfc2031192 0x1e2403b835d0e36))) (q (q (w 0x6e00d85bd83a6 0x102c06c84090f15 0x1c3c13a801b00ee 0xa8403b440983a6) (w 0x86407183908543 0x10241508afd0cca 0x74c107870f0406 0x1dc12b801b0816)) (q (w 0x7d40c442a184ea 0x17340348173032a 0xa3426c80ed01d6 0x7860f0818883eb) (w 0x7d2204c199032a 0x95c275801b03a6 0x19cc03b80d90542 0xa84139825709d6)))) (q (q (q (w 0x193a00dc0d900ee 0x6c17d86590b3e 0x1dc1ae82a104e6 0x203c579401b8b7a) (w 0x12220e9c3b314ae 0x217a0fac33d03c6 0x19f2150c3af073a 0xbee39a84a312ca)) (q (w 0x122600d807709ae 0x1e2c25189650d09 0x1fd403b848909d7 0x9143a244898036) (w 0xb2418e88ae8b7b 0x764142431d884a 0x27409489528be3 0xd742ffc8011436))) (q (q (w 0xa4a305c3d9074a 0xdbc43986190c12 0x196c1d2835d15d2 0x182c39a807701b2) (w 0x1c12149c7350cb6 0xa4c05a880101c6 0xe9403b873507b2 0xa4e244801b0e66)) (q (w 0x4a40a08b0f1041 0x182e03a8109108a 0x128c35a847b11e5 0x23d232fc3a506ba) (w 0x1f8c04e82d109ea 0xc743cb844f12a6 0x3b407585cd00d2 0xd741b383d90286))))) (q (q (q (q (w 0xd742ff80d9074a 0x14f218ec0d9074a 0xd1c446813f0a4e 0x191c14182810b5e) (w 0x13d638487b91436 0x19cc10183d909e2 0xd7406c831d0cb2 0x135405c83a50036)) (q (w 0xc7603b84890526 0x2492293c1431505 0x171422a844f1036 0xfba2ffc3ef0f9a) (w 0x206c3f285c50cbe 0xe941ae836f0b42 0x197e29382928c8f 0xf641d2835d09e9))) (q (q (w 0x2a7227ac20309e2 0x4fc46b8a9108ca 0xf641d2835d068e 0x137c2c485250bfe) (w 0x2f427a80e7008a 0xf6432384f10152 0x196433982030946 0xe9405c831d0cbe)) (q (w 0x122400d807706ba 0x11613a829309aa 0xd7406c85ad0f71 0x11440383d900ee) (w 0x19c429384890036 0x1a3a022c293008a 0x21cc30c87b10c12 0xd7405a83a506de)))) (q (q (q (w 0x4fe1ec86468173 0xc7609c834707ed 0x1c7456185bd0f7d 0xc7432681fb028e) (w 0x21342e280b9027e 0xdbc2d5881b0ac6 0x2e605a835d074a 0x23241d3812f1199)) (q (w 0x201c1ec8691028f 0x135402280b906ba 0x1dc00d84890526 0x232c3f38a6e8037) (w 0x2e64e183ee808b 0x64a149c0e31241 0x872244c15f02c2 0x9c1b844f582c6))) (q (q (w 0x219c40d821b095a 0x4f40f6829c8a4b 0xc1d188b88a4f 0x206c292837106de) (w 0x43c28b85288747 0x94c123816b072e 0xdbc00180e5012e 0x206c29282190436)) (q (w 0xd742cf820310ce 0xdc44c3836e8007 0x25e433881b14ae 0x212087c2b91631) (w 0x86c1b8836f004e 0x156c433881b14ae 0x216101835d0462 0x1ee21bac2bb06e9)))))) (q (q (q (q (q (w 0x204c29345178c26 0x5fc1dd4589827a 0x8bc58b80b9080e 0x158c42687c10b8a) (w 0x80c2d585a11036 0x8be1a385888173 0x24c426584310309 0x231c29687c10fca)) (q (w 0x16840b3856309be 0xd741b8882b0b56 0x103407280e704fa 0x2e605c836e830b) (w 0xa4429f8ab30ecd 0x142a129c35d04a6 0x43c24e84990422 0xaec54a410f840e))) (q (q (w 0x8461ae837106de 0xfc215dc1e70915 0x21342e280ab152a 0x2d410885ab1036) (w 0xaec29e42118276 0xdc42738247082a 0x2b640558219120a 0x1724426881b0bf2)) (q (w 0xcfc1fa85cf0b8a 0x4ec05a835d0422 0x2d52108c0e101ba 0xf7c1ee827d012e) (w 0x246204bc20306ba 0x22b215dc18105ae 0x9f404243bb84ee 0x247c29f408587ba)))) (q (q (q (w 0xcfc40684c4882b 0x84424c810f08d6 0x226c070835d1566 0x43e05a813b07b2) (w 0x206c1af8b15043d 0x21343df421190ce 0x1ee428b82910b6e 0x38c10180b51572)) (q (w 0x295c47f8a868523 0x9a21afc203025a 0x4bc49042698376 0x1cc0cc448b874e) (w 0x1dc05d86848a17 0x212296c01b099e 0x2cac4694085812e 0x36404bc68504aa))) (q (q (w 0x1cfc332852d010a 0x1c3c13e80770406 0x133c3c584af0fea 0x38c042452d8036) (w 0x1dc387852d016a 0x1e2c39f84af0fea 0x1992296c01b099e 0x25c03b82910d52)) (q (w 0x9f4384866501b2 0x14b438782030522 0x12bc03b87f50f16 0x1c7204bc01b099e) (w 0x162604b852d87b2 0x16242cfc59f0d25 0xd7403b84af100e 0x162600d809707b2))))) (q (q (q (w 0x16b600d84cd0d1d 0xd1c0f68b2911c5 0x1726207867a8b7b 0x1344382809700ee) (w 0x16e22ffc71d0036 0x24ca309c0eb01da 0x16bc2b1881b14fe 0x13441ae87b90b6e)) (q (w 0x17fc2c480970036 0x103c2d6464780ee 0x2a0a32fc077012e 0x197c117869f960e) (w 0x103c32380d90b12 0x17fc13e8077012e 0x25c207864e8cbf 0x65232fc65f00ee))) (q (q (w 0x16ac0b185630892 0x1cc2224c3711056 0x36432f865b0c16 0x133426880770c8e) (w 0x201a323c0970036 0xd742ff86470b3e 0x25c00d84af00ee 0xd740a385ac8bff)) (q (w 0x1dc2ff80970b12 0x1eec0c188648b5b 0x1d3419f853305b6 0x171449883f5151a) (w 0x206c3e0887d0fca 0x1838b42 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,567607605341681827318476759867974232473606),(3,207993875794555023565875363844),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,9297920179767735935061),(20,792726454291046533),(21,743181909715222661),(22,13960265861),(34,314474552489432276284576596023),(41,7305658333200229924999),(44,6491024725156535597150564115333124),(45,10268844167),(50,756692708597334161),(51,792726454156796037),(59,6235476935654773530676),(61,6641517000300547833908),(65,1216014784571498502),(66,11602052036812027049348190679017356138362270040084),(73,79171347030041),(74,314474553079777614694311190581),(75,6235476935655377526869),(77,6937351691901245574964989965533191),(79,14942159953224739758086),(81,564555368042947902978929631284),(85,11363649242107861958661),(89,9298240002967486308516),(92,162921322505978981997982500989601355084114123351497636960354336774),(95,376372158916588578246471385108),(106,11437301115362016935943),(109,1396149973036507155),(111,14647012062339038109700),(116,25994340200031293565616132),(129,84122707067025),(135,1416251145350923398515126242224045546854064153),(137,7121289985950399873177),(138,11806425149670294937632),(141,703177750596666467320108105748),(144,999887088206897294),(145,8412526038464355958916),(146,8191219155523746316430),(147,3791296842547965798877896812522907600360095748),(159,38388006967742993730805780),(163,29319919496391666742566937),(165,106113677393944),(169,810683670544523289),(170,20605184100368234344513846969725632540),(171,7748752081750438496603893685411872),(172,13154451527),(173,4612122914324513988628),(174,12544348973408069525524),(180,1315079681447600132),(181,1315106069726666756),(187,810742502202318980),(188,1026920231111671956),(189,1026919682631049348),(193,255178095794259717059417241162629510192167174099173382),(194,1416234810301726839448864548010531077642166292),(196,11678310534),(198,959372835650085017),(199,38388006895667805359087654),(200,51177427936563469212387987540404125700),(206,1135039062862176420),(208,1806001728584532012),(212,38388006967746293205024828),(214,1135012671898640556),(215,12987079838376689066064),(216,888879336213870784220666568769),(217,102266259734690),(223,11363685274753373192237),(224,5132016673968389702390380763979800),(228,1135033012326834312),(231,1135039063399170237),(233,37782916742518788984291357),(238,940872213290266487855325290545),(240,11879637126),(249,869296994543542434),(250,13577744987886713684072),(261,1135033015279722665),(262,626466879146531946088817680409),(264,69288037731723697135210547218877661190),(265,262470492037476332790507159556),(266,15369314437),(279,4169401061503622692881),(286,1134975282328608853),(287,155039394127890),(288,126035017979635242799349786),(289,1842008532686258180),(297,2157838287861430990707775815834360728180639118827907825684),(307,262462633392378466706752110620),(308,307041168638452088749129244700),(310,1139514621721690274),(312,262468981064678267941168398340),(313,4612122914324849532953),(314,67),(322,38085074315869460290191404),(323,15237573608719084118071),(324,106113140965512),(325,38387453493357689371549721),(328,28412966877254317213392921),(329,227807264501402406704774324244),(330,160950945671151468505186172948),(336,2535563671855448907461402672087084),(340,15385134050509878386741),(344,84122774044726),(345,887298196832829572),(346,896305396087570564),(349,31133049957870936080433159),(350,1459212463857246212),(351,119688268305299409180672066),(359,1026937277165666436),(362,2150183032292206961374668081504281),(364,1468220762757849127),(365,262474119257666047147430658054),(367,13826056326),(371,38386973832974677137874969),(377,15053020595190753755202),(378,10367556615365907464228),(379,923326993851793540),(380,138553499295956),(381,864759853636649013),(382,932334193106534532),(383,138553499295951),(384,2292182188181463838263381710028846),(385,986377388634980484),(386,115759333124481663594061846),(387,119860593524899),(393,3969686470582679748221268326546125840978395172),(396,15237433991081509568537),(398,12987016787981905371153),(399,125359158239381),(400,15369609380),(405,13208337187768711651407),(407,8276168942867201469388755357417534),(410,128452427041132916653998094),(421,314473646274736963223181312038),(431,26297272815874931079487513),(433,4612122917624860639254),(441,12544781312374891642900),(442,30528513261087326856183813),(443,815235655193903188),(447,125908847075476),(456,6267527041043050268294787979460628),(457,1720444885033402462),(463,623959260079331448552660582420),(465,38091568498561244912161653757231522440353801207814),(472,1008859097451470873),(477,14905446628856175190060),(484,16980287693),(485,37783433354953239218593817),(487,106390158035979087915786269),(490,119688342092277903713206338),(496,26297272829391227653955609),(500,103367843486942513972305945),(516,92919739515014),(518,38386973832974677137874966),(519,38386973832974677137858589),(522,67963271918039928197478668086364340241),(523,279807698323500494243930701892),(527,16979066934),(530,129757741392005),(543,11806353092076257017881),(548,28082700133124907119996290269784219668),(549,314473646016451012195346997273),(558,2271899778577775274351287710793772),(561,1135039063399170220),(564,108203030288100962167349295),(567,9298055312498387615868),(570,15053047628335000698926),(576,106389641590200916993515552),(580,11812544675),(581,29319587441458402151284756),(585,38388006882169101775986713),(592,1945622115810689074),(598,6896266878942124250284575321800708),(600,1134991228871409788),(604,13154451590),(608,314470019275912684101796749334),(609,1135039062862299332),(621,1751936540138848260),(622,6937351691901245574968838457573383),(623,1769950938648330244),(624,1787965337157812228),(625,4612100396326377136148),(626,1751958533056086060),(627,1823994134176776196),(628,314473646385412919117069566022),(629,1008875042450874421),(630,15385147558008749203476),(631,4612100396326712680473),(632,562996686222671901),(633,11843318661460032880688),(634,11363937476332505939988),(636,262460819450183652363227676676),(638,3318031),(639,3350799),(640,3481873),(641,3547409),(642,1769972931565568044),(645,96768365985937),(648,3449113),(649,3514649),(650,3547417),(651,28412966877252667945926678),(652,3219739),(653,3318043),(654,3416349),(655,2048751176628746425861783922286597),(656,3514653),(657,3547421),(658,69288037731723697135179020372218626054),(659,11806425167262682431505),(661,3252517),(662,53332690001974),(663,32038674285319895036256262),(664,98966247743509),(666,1396146124343336982),(667,14352044320389790793794),(668,1783483730447679532),(669,14499618272979467206722),(670,1819512527466643500),(671,1842030525603495980),(675,3350833),(676,38386973832974677137629204),(677,14942340130748496445506),(679,1265544484197122068),(680,1391681011582730300),(683,115154169283443240294711316),(684,3383607),(686,3137847),(689,3547447),(690,13208440776058035019846),(691,255044968012293734397450125334),(692,84122774044798),(693,208915598762076),(694,2576175535806559587752570792615984),(700,3547457),(701,3219805),(702,30225949706249592599789572),(703,3252549),(704,1396163717401862163),(706,3252551),(707,3318087),(708,6235476935655310418005),(709,1878068121400131634),(710,1896082519909613618),(711,14610298737421724516418),(712,80273342496875),(713,92368775725188),(714,1026900988382969956),(715,954843394345042004),(716,277330608654923736974124138512),(718,14610325754071686414352),(719,38084742369062171322015797),(721,15385147560759206117436),(722,14020088513049064480837),(724,11363577185613537116185),(726,6235503958353190248533),(728,38388006895679902000398401),(730,34155954870289456265691158),(732,864771401797632064),(733,123709689569415),(734,34156213156237184156049425),(735,1134987379439861884),(736,309514329408786528776199782420),(739,2892057),(740,38386973832974677137866805),(741,3514721),(742,80273342496894),(744,1080944183911415920),(745,80273342496854),(747,3416421),(748,3449189),(749,3481957),(752,38388006967746293205008422),(754,3449191),(755,3481959),(758,13288669265),(759,80273342496822),(760,38085074315869460290175015),(763,38388006967746293204910118),(764,3481969),(765,80273342496870),(767,6235476935654773530648),(768,684627416702812184),(769,1008886589873487968),(770,810728206269186100),(771,138542827675701),(772,14020097521897922011165),(773,31904900004915988990955986902053290037),(774,37782068102212808392048669),(776,18135842874288826065534996),(777,864775251229179968),(782,14130714927699797540944),(783,10268885137),(791,314474553079777614144354091056),(796,125906229469332),(808,761196308224704645),(814,92912021200933),(822,14093884496543895789647),(826,15643410993787695775806),(838,14020088513050138288205),(842,8449478080004202184840),(844,1135039063399309484),(846,13245334269153927553118),(847,761192459731697680),(848,4612235510912603635741),(850,13826056359),(851,959359089875525766),(854,37783433336941040001228877),(856,4612194975767178092576),(858,14093884498193632993367),(860,12987016787981436035104),(862,484579372508127609298420768501293839138852),(863,1080962875139153972),(864,5436399685),(866,2535581007852476998544656895000622),(873,38387453493361538668937248),(874,117110136447109),(880,20771337592410081520240228794521468957),(887,98964435640381),(894,2109625644049759195788039638269977),(899,125908377272518),(900,38386863152510234679238678),(912,15680218908594258329636),(919,14093884498193834369118),(924,1747442840008957956),(926,126035128867289459990429732),(928,13023973324872827199510),(929,129757741613093),(930,869298093987987519),(932,1720444883154198590),(933,11806479219254303899693),(934,123314603042287727034376258),(935,111225344864159682825683021),(937,38388006895683750760792096),(939,4685909893919564873760),(941,124826092322162295106363431),(955,96718677692073663508422681),(962,12987070831177568067609),(968,103374594950219900188172295),(978,14905541226988472623148),(980,15385147574503235821645),(982,13208422760010325221414),(986,12618036870511105556559),(987,1720444885033271358),(988,1540282755446382614),(989,945894393560867997995703713830),(990,12987070831176427241489),(991,11363577188362450542617),(992,3383639),(994,18740379584583234373206036),(996,3416445),(997,37782916796576829731733536),(999,37783433354953239219109920),(1000,37783433323428041827393568),(1002,10330568524683647590420),(1003,14093884496544566927422),(1005,1396183508611162134),(1006,12987070831176964505632),(1007,119989097627488584571437060),(1008,13208337187768711503919),(1009,1026937276561793160),(1010,3383679),(1011,3137917),(1012,38388006882168002063015965),(1013,84122774044758),(1014,13614260143428863828028),(1015,309521886228302930912586989648),(1016,11363464594523139842073),(1017,16979329088),(1018,8322285632),(1019,123705327009928),(1020,13208364209916567396422),(1021,120960574726297),(1022,123707138736180),(1023,98964368785460),(1024,3468402264857574031380),(1025,119989023840511190087385094),(1026,3121473),(1027,8456732736),(1028,462799306899207946952516221462738133770261),(1029,3137889),(1031,3121461),(1032,1855536379099480096),(1034,689133215487361088),(1037,3416405),(1038,38386973832974677137661972),(1039,123314344747336099095494722),(1040,29319661241973535297241117),(1041,29319919527919614859722784),(1042,2629941),(1043,1927609368179343420),(1044,3449173),(1046,115465033918161135642271766),(1047,1589803657367797780),(1048,15101239501),(1049,869294245496037512),(1050,1720444885033402430),(1051,29319919473864323226796064),(1052,869287647083937940),(1053,14093884496543291547703),(1054,14093884498192558989367),(1055,3137857),(1056,38386973832963681350451225),(1057,11806353092076257116189),(1059,38388006841633956350369812),(1060,38385793119740276106379296),(1061,689132662241525788),(1062,3547445),(1064,3023207),(1065,689132662241542196),(1066,38385793097219529056239648),(1067,15237433991081509568534),(1068,689132665060360244),(1069,13171484234767120597040),(1070,8855126288044705611828),(1071,262470492037476332793191841836),(1072,117110606307475),(1073,896309245586243719),(1074,14093884491596093440062),(1075,3416373),(1080,29319587432472643843104788),(1081,3514709),(1082,9297843613625530097688),(1083,1085473624411111560),(1084,11342733448),(1085,123705326895127),(1086,3383655),(1087,12987079838376621506589),(1088,12987079838376621940768),(1089,115465033918152339079282710),(1091,37783433305389451108917273),(1092,309519165960709828213360525348),(1093,1391681012522254396),(1094,15385147558008279416877),(1095,47283094069277),(1096,1445688469291941908),(1097,106389051217826614903808017),(1098,87971199107217),(1099,125906699329705),(1101,28412966877236173258014740),(1102,3514711),(1103,15369674916),(1104,37783433305389451108974621),(1105,3449175),(1106,1724930340168548422),(1109,119860593524822),(1111,9298240007366002417800),(1112,1724948484660625468),(1113,1589839396126556220),(1114,37783433305410893599178784),(1115,1387141674270367780),(1116,262473514794756239832709087236),(1117,12618144956902162448454),(1118,11806488200064608370720),(1119,886458763938104537795170590758),(1120,1396149973036736550),(1121,38387896215219308503482400),(1122,1400667318371532822),(1123,11437553318590417379366),(1124,12544222866021097578525),(1125,1711437685778513980),(1127,1080989263283986486),(1128,19647332235247982129479712),(1129,19647332235247982129446932),(1130,37783433305411993916112928),(1131,38386973855493775927328800),(1132,37783433354935644885319712),(1133,37783433354935644281241632),(1134,28412966863738020437475350),(1135,14020088513050473668653),(1137,12987016787982039916561),(1138,98961750958101),(1139,3121493),(1140,69217054376098769127833685),(1141,114860497212360430753120276),(1142,1711498158918287452),(1143,936862535100989575),(1144,38388006841633956014825492),(1145,37783433354950489835978772),(1146,15200680126069894455316),(1147,940942028867007175288410374204),(1148,1445724207111176252),(1149,3023201),(1150,8456732784),(1151,2531609),(1152,12617949317),(1153,37782326446705681365180436),(1155,15237582613718174720022),(1156,1265547233580154912),(1157,105559626096665),(1158,1720444882952634419),(1159,114358336675909),(1160,2810165),(1161,111225344864161882049978405),(1162,92367366103125),(1163,14020088513048594620445),(1164,26297162157928486757777430),(1165,83568588406805),(1166,138542827675702),(1171,1445673074249859080),(1172,19647258394216945212899348),(1173,19647332181193240051105812),(1174,27808503967428858670661652),(1176,12618144956902162473030),(1178,14294949909),(1179,16979918912),(1181,1878034033519509524),(1182,1540278906014556182),(1183,19647258394216945212899336),(1184,38388006873149807557795872),(1185,15790975927630359339028),(1186,11275083871),(1187,92919739514919),(1188,12953043056),(1189,567522279841112128),(1190,14020088513050473963612),(1191,14020088513050473570349),(1192,53332085841953),(1193,92919471218836),(1194,79171347292193),(1195,96718234826099057001496593),(1196,7859209291242790887558),(1197,14094708658021262041135),(1198,314474553079800153585719427120),(1199,1400652473018236948),(1200,69274937237525),(1201,11806479192864883712025),(1203,13208364209916567248966),(1204,124825649627337670324174870),(1205,12544348967910376710169),(1206,14093884496544566927454),(1208,881516070503235683983752314957),(1209,30830486412040401280090116),(1210,14020088513050473963580),(1211,257522661627167870579594543126),(1212,38388006841633956014825497),(1213,314470321470415540720478142508),(1214,7674728336957899939976),(1215,91819959591047),(1216,13171484235866900856880),(1217,108203546882508916916019270),(1218,87971199107205),(1220,1080980467325198420),(1221,14227914835),(1222,117111143178393),(1223,7674638256168252801159),(1224,14020088513048594579485),(1225,1445725306757038142),(1226,13208364209916567396390),(1227,132506252263560),(1228,38388006850642804537008153),(1229,38387564200851427920691238),(1230,12544348966810663952413),(1231,117107921592453),(1232,117108727029893),(1233,138545310736445),(1234,123709689569406),(1235,1396163716931960851),(1236,14020097521898996146236),(1237,1711436584052072507),(1238,1711436584052023325),(1239,1720444884831576111),(1240,6896281739058667973788143892611076),(1241,1603340298196131876),(1242,1711436584051941421),(1243,13208337187768711176199),(1244,7261894951168312449307894763348000),(1245,886471457437845056170932953120),(1246,13134568226422474448964),(1248,210015244607582),(1250,15385147574503101579341),(1251,1720444884026376251),(1252,14020088513049668362285),(1253,19647332235236435579551764),(1254,1860056473280430142),(1255,815239503753126021),(1256,7708157486397782161131526119137362),(1257,1585320401323024416),(1258,38388006895683750760775712),(1259,2941239),(1260,1616826354777866278),(1261,122408425186410819356295234),(1262,1008890439305035872),(1263,15827450544176243048456),(1265,12544240884268099321933),(1266,12987070831177568362525),(1267,12617949347),(1268,1134960438653132854),(1269,1080983771162443888),(1270,38385793119740276307787798),(1271,117110606307481),(1272,1711436585126035547),(1273,13577312602188096593959),(1274,1026937276561686660),(1275,117111143178387),(1276,29319919527918515347783700),(1277,38387896273767753061204000),(1279,314473646385412920766806753312),(1280,11437445226701466550279),(1281,3456759802610970293228846808983953707041439748),(1282,38387453497858540018556983),(1283,11806208974138261053457),(1284,96768365756455),(1285,12544240884268098854917),(1286,14020088513050138124341),(1287,124833028428553792187195414),(1289,99516540985477),(1290,92369245626500),(1291,12655038453846748414014),(1292,1544804499364626494),(1293,29319919527919614859411478),(1294,1540298698834763798),(1295,38388006895683748747452445),(1296,1720444884026613847),(1297,15839567909),(1298,87971198992519),(1299,87971199090823),(1300,37178048044889095121666070),(1301,14020097521897586565149),(1302,272378244514564324466885181462),(1303,314473646385435442613838397520),(1304,15369732309),(1308,13134590746619634556964),(1309,114859759342597481028755488),(1310,12617964804669589348377),(1311,1387141674270367764),(1312,240180014953599021312559521812),(1313,14765695109),(1314,10330415389651731947542),(1315,10330613566177009647636),(1316,26297272838392927807053849),(1317,103670074941846170930438166),(1318,38388006967726499579748405),(1319,132506252247176),(1320,1535760461839351828),(1321,1013431976714305681),(1322,15369674900),(1323,11363577191111095369757),(1324,1067452079008948356),(1325,106113140965524),(1326,2576128491667288936085707345477676),(1327,92919001432212),(1328,36875853429412795251048468),(1329,1400686560898859058),(1330,19647332235249081641074710),(1331,309504657153557798708773650454),(1332,125908376821907),(1333,123706400776342),(1334,114362364010649),(1335,115457101809195093984813111),(1336,117110136406169),(1337,12987016787982039588881),(1338,11806208975238779346969),(1339,761196308224704647),(1340,114362498228377),(1341,1031423831812808851),(1342,11437553318590417354774),(1343,11437553318590417379350),(1344,93696436884977388666396697),(1345,92919471218838),(1346,11806479192865823432736),(1348,103374594981762691779313686),(1349,981901280825409620),(1351,2576128490155799620174094440783916),(1352,38388006954232195318456352),(1353,116556554960980),(1355,58035117751989548841205824),(1356,15237433991081979469849),(1357,1711436585125814331),(1359,30830043577577798159613956),(1360,37783433305411992103944221),(1361,96768365985945),(1362,12876304794493026664514),(1363,262463237744553761983627837444),(1364,152464114477142015958780054190553332850734),(1365,129757741490345),(1366,1724914395572043808),(1367,4686022490505305563183),(1368,11474446838077608960055),(1369,29319808824936074953621524),(1370,115457101809203891151839319),(1371,14093884496544365289527),(1372,28412966877248818111520788),(1373,15385134050510213890067),(1374,1072180899670766655730818007062),(1375,954809304047886357),(1376,119687567288493311217205314),(1377,11437373172956055117849),(1378,12617996332616565317651),(1379,87971199082632),(1381,14093884498193834369086),(1382,38388006967746293205024816),(1384,13208765042928458195045),(1385,594279228240111296478551834760),(1386,959366237774938265),(1387,123705327009937),(1389,227056332455986),(1391,13208620918393929523301),(1392,13826056343),(1393,1315079681447600149),(1394,1391648023146627120),(1395,1900524953319499691610939065681275752275786290126536212498),(1397,1008889885857849365),(1398,83571340124181),(1401,14020088505352482988085),(1402,114859316620739711664037924),(1403,14905446628856040955950),(1404,92367365873725),(1405,108864805871769),(1407,648554082684076057),(1408,12148039828),(1410,88520954478620),(1411,88520953921552),(1412,1085460430070096008),(1417,1932095923027591238),(1419,11363649248705133297709),(1421,8701468188776658409987367395074069),(1427,123707138637876),(1428,13023910283276955811888),(1431,115459057173087852092440628),(1432,6308091860250353609142682482032660),(1434,139103590391972),(1435,1139536611954204808),(1436,9335083925128846000281),(1437,48664835593099931642683474),(1440,123706400776327),(1441,76170628431747266768830588),(1442,6235688627930359955582),(1444,9297920205609078169724),(1445,8412670160249703137433),(1452,11474370266987869544486)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2722677,get4 s2722677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2722677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x91c486827f04a5 0x84429287e50b9e 0x3f4287850d0a2a 0x60c1b884ad0042) (w 0xd745598291021e 0x226c06e80e10b5a 0x16242ff80b50276 0x1a4c13a8077012e)) (q (w 0x25c2c485ff028e 0x19f206ec35d00ee 0x16242ff835d028e 0x6c2688077012e) (w 0x2e4179401b81ba 0x138415c8583103e 0xdd40c284df0486 0x39c13e83d906ba))) (q (q (w 0x3da04bc40d01ca 0x7ac29740b98a1a 0xfd206ec27904fe 0xaea087c48511f6) (w 0x21cc464414781ce 0x4140308a968307 0x84650986130212 0x1cb2123c01b126d)) (q (w 0x91e123825389a2 0xcd428284fb0101 0xe5c2d483a30376 0x5fc21685af0b66) (w 0xe4409c83ed0472 0x237428b87b91002 0x38c55c82d5028e 0x2d41ec835d0406)))) (q (q (q (w 0x10f426687308103 0x1cc4309860a828f 0x85426687f30dd6 0x51c39486d11672) (w 0x1cac35182470cb6 0x51c12342bb89a2 0x23720a3c4d10e56 0xd7410180810856)) (q (w 0x3d2040c3d901c6 0x154039809d0126 0x1bac0b88b370452 0x1ee42db85150102) (w 0x1ca4267872707b2 0xaec07186d1028e 0x134439a872b0e0a 0x206129824704ea))) (q (q (w 0x20ca049c13313f1 0x5d421340f580ea 0x7cc0cb41478592 0x1d443c417590f2) (w 0xfba123c65303e7 0xb444fa42538b8a 0x21f43f287ba8577 0xcd60fe848885ab)) (q (w 0x1f043f2832f1175 0xdd410d82430a9a 0x1c24072820306ba 0x2432197c3d904fa) (w 0x212414c8371907e 0x260451c437584fa 0xe5e2ae88648723 0x295a1d1c4650e25))))) (q (q (q (q (w 0x1f944e043ed8406 0x13ee0f38af6895b 0x234a28bc13d106d 0x2b9410c437186e2) (w 0x9c2292c20304fa 0xaac2be4271855e 0x6c621e81b08a67 0x82a2bec2ad12e5)) (q (w 0xecc481420b899e 0xaae15588b88b13 0x1b12156c2ad05b5 0x110418042db8882) (w 0x11061408a048603 0xc4a1c8c43d0721 0x9c409343139366 0x156406a82ac824f))) (q (q (w 0xcb415c850d07ba 0x29241f087d51572 0x356071827d025a 0x9c63c0881d0d11) (w 0x10341f0c4d30db5 0x283a2d4c6cf01c6 0x4b43ea850d0ab2 0x38c36f867708ca)) (q (w 0x16a437186cf04fa 0x187c31845a98102 0xf64206822f01b2 0x133437184cf0db6) (w 0x16a432a86cf04fa 0x1e2a2d4c6e70102 0x1c7438184cf0b3e 0x24c22cfc08106ba)))) (q (q (q (w 0x16b616886231146 0x1c3c37485c90101 0x12822d9c59f099e 0x2142b18447088a) (w 0xd7410182911586 0x38c206827504fa 0x21426786f4810b 0x20425780e3081a)) (q (w 0x104c177832e810b 0xf6413a8097030a 0x19a204bc40d01ce 0x16bc46088bb085a) (w 0x6c04b80030ab6 0x9d413e835d0cd6 0x1a3a001c40d01ce 0x2a0c2668b07045e))) (q (q (w 0x103420780d90006 0xe040827d07b2 0xb7c04bc05b06b5 0xbb4210833708c2) (w 0x11243bf82b705d2 0x1e1c03a801b087a 0x133c3c186650f02 0x2041ae8003099a)) (q (w 0x16a42cf85b3010a 0x238c06c869e8007 0x228c2e58385079e 0x1afc26586230c4e) (w 0x1ffc26683d90dfe 0x9f404280030cae 0xd74257859f0b66 0x202001c5a90102)))))) (q (q (q (q (q (w 0x133c38e870f0a92 0x61621e8076810b 0x1c4c38887150e32 0x2fc26681f31672) (w 0x214387871d041e 0x16a40018081099e 0x1e2c2458692810b 0x2141ae80e3099e)) (q (w 0xbbe21e87968523 0x1e842668b390f62 0x1eac03b82910ce6 0x16a4001820f0d96) (w 0x10f406a86848523 0x83c3c180770efe 0x38c040840d0f0e 0x103426784cd041a))) (q (q (w 0x1a3a06ac0e30102 0x83604084cd103a 0x9c44fa85ad10c9 0x2fc03a8b4b02de) (w 0x2fe1ec83e506ce 0x2fc59b80750381 0x2fe04083e5041a 0x1dc59c843d0efd)) (q (w 0x1acc33287810f0e 0x2fc26684cf0f06 0x214148827d01aa 0x16a40408003041e) (w 0x21615b83728007 0x2fe23584650af9 0x3da06ac9d7086d 0xdc414c41c1825a)))) (q (q (q (w 0x4d409d864e841b 0xa4620686e684e3 0x38c37e849d1231 0x1b3c0718290865f) (w 0xa4636d86550102 0x8bc06c81030c61 0x1b3c13e86e3081a 0x133404e86e707b2)) (q (w 0xa4400186db0102 0x8be2ae82348207 0x42a081c4cf0205 0x144426e42918806) (w 0x15bc2b985590f82 0xdce298800286e3 0x167c33d840d1609 0x3644a980810176))) (q (q (w 0x2740818075020e 0xe121e7c3730006 0x1ba41ec827d142e 0x1bd437c87030dfe) (w 0x133408380d9079e 0xc04e835d00ea 0x133c040810306e6 0xf3e48d800286e7)) (q (w 0x1e1a207caed0005 0x19a2209c66f05ce 0xc575808105ce 0x199a224c3cf081e) (w 0x19aa230c77f05ce 0x28c22387830896 0x112431c8461087a 0x83c266840f0826))))) (q (q (q (q (w 0xdcc0408003013a 0x27d2040c3cf0206 0x2d2c0b782cf15c2 0x2c0403a8b39020e) (w 0xc04e810306ce 0xe267808106e6 0x2061ec89c11635 0xe0a051c27d0d9d)) (q (w 0xadc0ac41038852 0x1ee076807a82b3 0x2ce21b9c0750cdd 0x1e9410641f383e6) (w 0xf3e3d28298841b 0x3da207cb2907e9 0x4bc33b44138b8e 0x55e0ab83f48893))) (q (q (w 0x1e9414c84fb0539 0x122e12a867a88c3 0x1a4a250c1eb0f49 0x96429e44dd84aa) (w 0x128414f44fb8492 0x66c57b44a18532 0x14a0cdc4610942 0xd5c176405380ba)) (q (w 0xa0c1b28a9e80bb 0x1f0454c8857070a 0xe22230c0e304ea 0x5c15944a18086) (w 0xb3416583070026 0x215c25084608597 0x220a166c7c101c6 0x9f453f8a4b0aba)))) (q (q (q (w 0x141c060430787b2 0x2b12060c27509b6 0xeac42f436586ca 0x12860f6863088c3) (w 0x11d226dc2550d09 0x2dc05544758a7e 0xf0e1e183788a0f 0x14c607b88ff147d)) (q (w 0x1842123c2470d2d 0x80c071812f015a 0x122e24587048a93 0x291a05cc8570171) (w 0x80c12a80ad0a9e 0x8cc24d80d48afb 0x356197849f1232 0x352197c0e30a61))) (q (q (w 0x257c56140d581c6 0x167e1d583f68a63 0xeea2d4c9e70d35 0x16b614f829903d6) (w 0xef22cfc3430b3d 0xeac1f743bd954a 0xb4c3fc45b38686 0x1f040ab45c788ce)) (q (w 0x27043d541578fca 0xf4c1cd83f08b93 0xfc41cd874c8bff 0x1194510460b87ea) (w 0x142e0fd850a8c23 0x2a8a30fc0230181 0x9ec08a463982c6 0x4562a585ad09f6))))))) (q (q (q (q (q (q (w 0x1f7a323c2c514d9 0xec270465381ca 0x1a6e27d85ac8cbf 0x45234fc0ab09cd) (w 0x38c52246a98b3e 0x17fe2ff86a88d8b 0x126e24d83810865 0x636334818d0e55)) (q (w 0x1f0442b842d0711 0xb7c1e480128d53 0x191c1e182e9066e 0x227a1e1c2c500ea) (w 0x27c27d43c982be 0xbb402482e28c8f 0x139c3298a008093 0x1b2613b83bb0a72))) (q (q (w 0xe2237ec0c71689 0x1a6a070c0e105ae 0x27e09681c1013e 0x21f44b4822d0871) (w 0x95409a88d08713 0x7c427285408873 0x89c25f837a8a83 0x292c50e469b819e)) (q (w 0x112e1ec80e30896 0x1322051c0a30dcd 0x183a264c4ab0502 0x98c46a44ad895a) (w 0xe840604709875a 0x9d4270858f057e 0x1e2426987ae8183 0x186c0ee84c68e2f)))) (q (q (q (w 0x14942a6884d0fca 0x77625182030432 0xd2a292c0bb11a5 0x26721a5c28302fe) (w 0x1bca3a3c0bb14a2 0x1e6e37887678006 0x1b623ddc5d71379 0x2a2a3e1c6d70006)) (q (w 0xa123e3c8ab0006 0xc3c08f825d04ca 0x173c1f883f707b2 0x3dc28785150a3a) (w 0x132a142c12f0756 0x1522187c3db08d6 0x7407b47cd84c6 0xb5c06a401d81f6))) (q (q (w 0x92c52e40d58302 0x7412147d384b6 0x15cc2ac851101b6 0x21c1fa47d58ade) (w 0x2a6428685c301f6 0x197c07d408781c6 0x145406d8235003a 0xbcc3de85cf0ac6)) (q (w 0x14e429f808707ae 0xa7412d824b03ca 0x21e07183630532 0x3ec3de803b0425) (w 0x36c11a83d7003a 0x156454c85110b96 0x21c2b785730aee 0x26c2043c0e306c6))))) (q (q (q (q (w 0x282c07b80fd0072 0x3f603886328073 0x1c403580eb0031 0x1ae0858105144e) (w 0x1662109c39905e5 0x1c2a0f2c1e503ce 0x1d3a288c70d0006 0x27342b745738686)) (q (w 0x14c610185308cbf 0x10823a7c3b31259 0x164a3ecc42714b2 0x1f7e008800b002a) (w 0x200a3f9c6ef1195 0x95c2d447ff8152 0x57c19045a9848a 0x57c0d2842308c6))) (q (q (w 0x7be2a381ee8643 0x10ca231c281138d 0x27c216cc43505b2 0x1cc10044338732) (w 0x11dc34b81950912 0x6ac0b0815f034a 0x6ae24a8720834b 0x227c35580030ba5)) (q (w 0xc842278594892b 0x2c00a84770d8e 0x5424a45478022 0x12560af80110016) (w 0x12240f1895d0d75 0x1f7c2e986cb07b2 0x5426886c70a8e 0x6960d280110016)))) (q (q (q (w 0x1aea244c4950641 0x6942448595087a 0x44005801508ee 0x12264888a3c834b) (w 0x12560d284d70d65 0x119425187ed090d 0x1a5a2a3c44f087a 0x1b2c2a381e30326)) (q (w 0x16e40b0815f0b52 0x2c00a85fb092a 0x1ada0b0c6c70022 0x133c23b81610642) (w 0xa7a0b0c1a50d66 0x299a0d2c1ed026e 0x161416c43218406 0x169a2d4c58f092b))) (q (q (w 0x6ae1b788f30356 0xea41cc83d710bd 0xba4039835a8b4f 0x2bec069435b85c6) (w 0x83c15a82b306fa 0x249a34bc1610b26 0x2d412b81a5026e 0x135c30080190b72)) (q (w 0xd6c02a807500e6 0x165c3e385bf05d2 0xacc23b85930d2e 0xbdc17e8303056a) (w 0x10f400d469782c2 0x82c1bc85950b2e 0xb8c1ad83ff0bf6 0xad4159859108ee)))))) (q (q (q (q (q (w 0xbdc17e83031156 0x164c34b860502c2 0x15e428a809e86b7 0xffe066837c813f) (w 0x164606280cb0ba5 0x164e02f80690ba5 0x9d42c08ac3000d 0x101c3f089b8800f)) (q (w 0x27ac006835a8b2b 0xd442dd8017001b 0xd7424487be8b2f 0x108426a86988913) (w 0xdbc3b682c506f2 0x1f2457a4605892e 0x98c3a3469790ce 0x75413b85a68d33))) (q (q (w 0xa7c14c83f707ea 0xc1d287b28b4f 0x5bc2b48a5e8d57 0x1ace38188590dce) (w 0x4ec3da859510bd 0x134c26a878b0e6a 0x125c25284a70f62 0x12dc227845b08b2)) (q (w 0x1f0443e86170976 0x177c2ea85db0af2 0x101c3ac87ab0836 0x9ec22c8aa88837) (w 0x169c1eb84bb1356 0x185c51d8299053e 0x176c2bc86a90b96 0x10f42ef85d50bba)))) (q (q (q (w 0x8d40c087d48bbb 0x152c17983bb0532 0x38c2ac86a907ae 0xca455446b78276) (w 0x169c4d583f104f6 0x183c2e18299053e 0x116c22c86b70ade 0x4ec1b185dd083a)) (q (w 0x134c26a878b0e6a 0x1ecc20d843d0f62 0x38c1ca84bf056e 0x1c741bd837d048a) (w 0x1d643d5877d044e 0x106e3cb87a1080e 0xa143e489b50d6d 0x272c287850d03aa))) (q (q (w 0x70412e83631252 0x1e2c39a813b075a 0x1c7426984d501c6 0x10f43d888fd0efa) (w 0xa163d087590f56 0x175c2e789bb0d79 0x143c28a827b04ee 0x70412e89cb1252)) (q (w 0x1b822d3c12f080e 0x185c2cf84bb135a 0x106439e85db0b8a 0x1ec422784690b8e) (w 0xd8c2d3873509aa 0x1d643d5812f075a 0x1df438e80e3080e 0x113c17a81c08b4f))))) (q (q (q (q (w 0x134c26b87b10e6a 0xbd63be871d01c6 0x145439e8a471295 0xeb42d385eb0bc6) (w 0x38c20382f50f16 0x217a17ac77d0e3a 0x17fa2d3c3a1076a 0x144c28a85770b9e)) (q (w 0x4b43c585b50382 0x1ecc40388fd099e 0x1df438e80e305ea 0x169a17ac7590f56) (w 0xbd22d3c25104ca 0x1a4c14287a102c6 0x1e5c0b1841b013a 0x4bc349428582e2))) (q (q (w 0x1c0c142876c85eb 0xa1637386b30ce6 0x38c45b88ff01f5 0x16d612b88d08837) (w 0x15a408486fd0209 0x1774066802a8bbb 0xcc2b4402b828a 0xeea2eec10706fa)) (q (w 0x8fc08e45ff83d2 0x23f428d83ad1142 0x80c0f681e90776 0xa6414f85550a42) (w 0x95410f88670ae2 0x78c50489a6823b 0x19344aa829f023a 0x219c2ac857100b6)))) (q (q (q (w 0x1cd412a821f0a9a 0x17342b486930512 0x177404e80c7019a 0x58c3d5871d0efa) (w 0x1b9c015878b00ea 0x1540be81748057 0x1df4071841b0466 0x80c45b854d0ab2)) (q (w 0x12ec2278796823b 0x2134439861b0c0a 0x221c10c8943034e 0x98c0568203023a) (w 0x58c349871d075a 0x135c3c584d10ce6 0xbd439a84d50f62 0x1cd440384d70f16))) (q (q (w 0x476373802b0ce6 0x25d20bac12d0d25 0x213430b82170932 0x113c51c85df0bb6) (w 0x1b2427b8058834f 0x2843c88a9f09be 0x8cc07b80fb003a 0x1f042ac820301c6)) (q (w 0x7542aa85130a9a 0x219c2b88299053e 0x19cc3ac87ab116e 0x19cc0ba81630efa) (w 0xa1438e802b023a 0xa1408e84dd0eda 0xcb4156402b8eda 0x476017865080b3)))))))) (q (q (q (q (q (q (q (w 0x5d612e8131053d 0xffa10bc05105d5 0xd44457423f858e 0xa16164842505da) (w 0x234a156c0c906f5 0xbd6101812d015a 0x30441e8331098d 0x8c052803f0fca)) (q (w 0x234c53283b50ade 0x21244a082990b6a 0x9f417a84a30406 0x2d2437240c184ba) (w 0x5140848105018e 0x16fc0768351899e 0xffe26780cd018e 0x3ac0a28b490215))) (q (q (w 0x1b9426783ff06a2 0xf644ea4351899e 0x106e51489fa87ff 0xe541d6884b06f5) (w 0xb14261442586ce 0x1bbc31744dd9062 0x1d40be819703c6 0x133c380827d0d9a)) (q (w 0x1bfc38184d70dd6 0x2b1c06b44f789a6 0xb44175840312a6 0x119411b849d0876) (w 0x1794366807510f6 0x2b2c31485630c46 0x13dc37f870104fa 0x134c366821509ba)))) (q (q (q (w 0x133c26b86eb0e06 0x42a11bc6f90dd2 0x664319802f029e 0x10ee03481e303da) (w 0x65424ec1630721 0x5f436680690876 0x113c21e81b1132a 0x1c0c26986ff0d7e)) (q (w 0x135c37582370dee 0xf1c521443b8df2 0xf1e21d87010f36 0x236421dc49914c9) (w 0x11ae23582a089ef 0x1ea290c1b10ac9 0x12840ba43c7878e 0x2b5c53585790c66))) (q (q (w 0x19e437789750c36 0x133c38084a3078e 0x1bfc38184d70dd6 0x8de11b86f709a6) (w 0xf1e1be82c700f5 0x254c319814d09b1 0x128c51786cd068e 0x12bc227870307b2)) (q (w 0x11dc37982370dea 0x297a250c6f9087a 0x266a1e3c6cd078e 0x12a44b645db84fa) (w 0x160c2c2853b07aa 0x1ae44dd85a88a77 0x125624a85388b07 0x1c022d4c7670e01))))) (q (q (q (q (w 0x33409145dd899a 0x1bdc2ed83c702fa 0xa2c32b80750786 0x1bfc35f84d10dd6) (w 0x1ff437a83d90bba 0x1b3437486f30df2 0x1c0c38085a90de2 0xf1e00480d28247)) (q (w 0x22fa2d4c27d0dd1 0x5ea2eec5630bca 0x7ec03341f783ee 0x170c3f28b2e80cf) (w 0xeb41a383f30bbf 0x4a40a686790c66 0x24a302c1230946 0x1bc433c83a506ba))) (q (q (w 0x18404e835b018e 0x4244c2810501fa 0x48c25185de8127 0xfcc09986788bbf) (w 0x33403d43f3868e 0xf64400407b8de2 0x42c04e807b0ca3 0x3642ef83f301fa)) (q (w 0x1bcc1ec86050126 0x1ee09184d50dfe 0x212c1bf84a10ded 0xe541d283ad0de2) (w 0x48c26a86ff00f6 0x24e21e89bc80f7 0xd744fc40fd889e 0x22cc1f7437f874a)))) (q (q (q (w 0x2af430743f3874a 0x253409344a18c36 0x18a42ee86228bbf 0x10b454445dd898e) (w 0x38c2b188a307d2 0x1ad432b86290c46 0x1ba4379807b07b2 0x1c0c09186f90d7e)) (q (w 0x14ec16c460588ee 0x1ace43e87e50a77 0x26f41f4807302b1 0x195c2eb88a30c66) (w 0x1ec3108623068e 0x1ba41ec86b5145e 0x1afc22784a30de6 0x181437b86f908ee))) (q (q (w 0x1ee09187030d9a 0x1084261832306f1 0x1bcc03b86f1058a 0x1bec23b860500f6) (w 0x1ee3668123095e 0x1ee03d84d50dfd 0xf6407183050f6d 0x1ec26b86f482b3)) (q (w 0xc1620983f680f7 0x1fca043c13b010d 0x29bc3744323872a 0x224a209c1230e06) (w 0x26dc50044c3868e 0xaae01282aa8c0b 0x14ba319c7db156d 0x22042c146b78086)))))) (q (q (q (q (q (w 0x65c0fb81948b07 0x1ae6066899e83ef 0x121235dc7bb0be9 0x76c29e46bd90a2) (w 0x3e00783c683b7 0x23da1e3c4a30e11 0x121a35fc5d70f92 0x1aee232843d0d76)) (q (w 0xf7c3d283170a95 0xe4c26384b5096e 0x21343f2861b1442 0x55a364c4a30a9a) (w 0x2b4341415787b2 0x94442f46e18cc6 0x1bde09a8aa08de3 0xaf237ec06f1611))) (q (q (w 0xbc41dc40218042 0xd6c2e842bd877e 0x5860b086c285e3 0xee633080030cc5) (w 0xefe27880bb0b11 0x1a62165c2cb0841 0xd4c17644f186ba 0xc3442f45898582)) (q (w 0xa7c14c84bb03aa 0x12d2186ca3b1356 0x6e612d82970372 0x8d22e8c8051195) (w 0x1a661ae80e3118a 0x1da19ac33502c1 0x50c53b46c3841e 0x25652680948dff)))) (q (q (q (w 0x11d21dfc263077d 0x11c426044758886 0x2e607180b88983 0x7920aac30b02a9) (w 0x2bc3a7419f833e 0xa16036828483cb 0xc320cfc19f1551 0xefc33b430d8ad6)) (q (w 0x19c405a87008e13 0x1b3638486cc8e43 0x2bcc34b844d0e85 0x95c3e482b706d6) (w 0xdbc2b582aa86d7 0x40c1c942ab86da 0x1a5e12d8a068207 0x12da0d6c1a30359))) (q (q (w 0xe12384c4a5071a 0x27ec31180f11146 0x3c61ec846512da 0x2b1c4d080ed06b5) (w 0x13540a181090f3a 0x1c4c53787438e56 0x9f43a1474780ea 0x1e7c30486888e87)) (q (w 0x1cac0c684d10df2 0x1e7c4588746831b 0x1fec34d8245072a 0x1a2234dc77313de) (w 0x58c14a474f84aa 0x65c0ca809d03c6 0xdd406c817d14be 0x1be4101874f14ca))))) (q (q (q (q (w 0x1c4c3a183d90d36 0x1e0214ac77300ea 0xa560948295028a 0x2b1c4d080ed0bf5) (w 0xa5603a82951506 0x1e043a387e70319 0x1cac26884d70f3e 0x6363348773052a)) (q (w 0x1fc214ac4a31299 0x8e4118469b84c6 0x2ab455b42398476 0xe1211dc12d04fa) (w 0x1660718a3d00b2 0x10b42158a191479 0x1c142908710870b 0x155237cc71b0e3a))) (q (q (w 0x181c292474393be 0x4a40a887330d22 0x10f438b41518406 0x181e01884b88a4b) (w 0x2643f1804f0b7e 0xf94292409981fe 0x149653586e481ff 0x19c43a3c0e30e35)) (q (w 0x29fa3a7c77b0a4a 0x82c38087211662 0x6c38d843d0f2a 0x1ccc3cf87b30e2e) (w 0xf943aa87a709ae 0x1494390c6710dca 0x14963a7877b0ed6 0x179c2b186250c65)))) (q (q (q (w 0x64a319c27d0bd6 0xc4c243816303c6 0x157c2eb85f90eb3 0xc0424c82310ab6) (w 0x1d9e13e8463156e 0x1d543d3809f0d21 0x18a45108766813f 0x11a404fc17d013e)) (q (w 0x3542608633086a 0x1c6c3ca840701fe 0x119426b873309ba 0x19c43d7879f0f66) (w 0x1d54292835109a6 0x13063a7877b0dca 0x2d0a292c3010eb1 0xa143808151158e))) (q (q (w 0x1dac03a827d0416 0x54403b470186a2 0x1e5404c80ff12a6 0x1e9c1a8876b0e02) (w 0x27a04cc27d0f3e 0x171c234843501aa 0x13743ca840701fe 0x19c439086330ed6)) (q (w 0x1e7c38d84650132 0x1fd438b84d30f66 0x1d543bd84c101b2 0x22f204cc6e507ca) (w 0x28c204fc13703da 0x10c441640ff8782 0x14542e7815682a3 0x39c4bb41578a1a))))))) (q (q (q (q (q (q (w 0x2074348435185ae 0x2643c484c1813a 0x1e2441086908c67 0xc423747018132) (w 0x5044a98a83158e 0x192c03782eb05da 0x1e24380833d068e 0xc637286710132)) (q (w 0x1e2406c84c1020d 0x286a237c6710132 0x1354399846f047a 0x1ebc3d983d900ea) (w 0x2643c4835d0062 0x192a018c6710dca 0x4cc017873300ce 0x2b1c34880d7026a))) (q (q (w 0xc4094807512a6 0x1e24372820f0ce2 0xe7a018c3670132 0x1e241ec8031016a) (w 0x1ecc01887470132 0x1e7c21e87948063 0x1b1c03a80678d2a 0x192c0398066847b)) (q (w 0x1ee43e085c314e6 0x1ebc11e867101c6 0x1ecc38d83d909aa 0x48c04c87890d8e) (w 0x1e9c372803100ee 0xb9c03a86708063 0x1b943d980310e66 0x19e38d80990f12)))) (q (q (q (w 0xc439986330f65 0x286c06c8106847b 0x8f434883a7026a 0x19c38d82e70ce2) (w 0xc439987b307b2 0xc61ae80990f12 0x1dac52f86d50961 0x33c3bd86e50062)) (q (w 0x1dac018877a80cf 0xbaa033c067047b 0x58c444439f85ba 0x113c1138229048a) (w 0x5d60f6817488df 0x2252069c12101a5 0x14dc39c4121829a 0x12c609d87dc829b))) (q (q (w 0x130622784330e99 0x299229bc3d90925 0xdc2319c24b0412 0x1a64061437181c6) (w 0x3ec07b803b007a 0x6000800501c6 0x8d411880431279 0x428685590f82)) (q (w 0x79c12e81a10a12 0xdc43a5829d0532 0xa62000c0e30c66 0x1bac28985770dde) (w 0x13e2002c12300f6 0x177a01dc1ed03ce 0x138424c87a9057e 0x16041188007065a))))) (q (q (q (q (w 0x156454c881b0f92 0xec14e856f0ae2 0x3dc07d86330dda 0x1bec0008005003a) (w 0x96c12e86e901c6 0x1e091807b0dd6 0x15643e0893d0461 0x15bc01d829c807b)) (q (w 0x3ec3198007007a 0x1bec0008005003a 0x1bac12d86e901c6 0xbca002c12300f6) (w 0x1f2422a832d0e12 0x1f5446c8a99007a 0xa6424c856f0ae2 0x1bec000800514ca))) (q (q (w 0x1ec37581230dda 0x1bac0a986e901c6 0x611b865700f6 0x1ec37585a90e05) (w 0x18a455b40018002 0x8d434c85630852 0x9f4071835d070a 0x1bcc0008b26800b)) (q (w 0xb2403682ec8003 0x254c59d8106800f 0x172c1ec89e4803b 0x48c20986270e06) (w 0x437a807b0dd6 0x1012000c6790de6 0x9ec272403b8646 0x1ee01285328087)))) (q (q (q (w 0x1692061c26f0001 0x50431e40fb8622 0x1dbc06c85271506 0x1dec24c84cf0462) (w 0x157c3128acb0fae 0xbaa091c27d0aea 0x5f4168819703ea 0x179c2fc84350aca)) (q (w 0x119436c80750246 0x1daa091c407087a 0x38c1834153874e 0xcc423e845c8343) (w 0x1edc2638297141a 0x21343f285710c36 0x94a0fac54d10ce 0xdbc479881b08f6))) (q (q (w 0x4b44844237874a 0x260c4b642538382 0x58c076840884df 0x182430d884d043a) (w 0x1a3c38c820304c6 0xdcc4a98a83013a 0x135c3c380ef0dc6 0x50c4a484d10f5e)) (q (w 0x184512421d89aa 0xb2607582f0853b 0x135c3c34323853a 0x31419181048663) (w 0x4509829d05e2 0x8760a184d5043a 0x1e4a1b7c43107d1 0x113442f8aab0fa2)))))) (q (q (q (q (q (w 0x11c446a87cf04ca 0x230c4fd82830502 0x1e8c09783ad06c6 0x1a3c1ec80e30946) (w 0x1ec43ce87790dc6 0x1c6419884d10f5e 0x413a84d50cde 0xffc3bc4331843a)) (q (w 0x1a3c0978263075a 0x1e1c26887b10f5e 0xcc410e866f09ae 0x56e05a815a8663) (w 0x19441198adb0be1 0x28fc0718ac304c2 0x158c1ae83a50406 0x5742d085ab109a))) (q (q (w 0x155c2594371816a 0x15644268ae686e7 0x23cc47a861b06c2 0xd8605a82030966) (w 0xf52198c4d50661 0x25ec23a438581be 0x10d61ec837e8827 0x117634180030d01)) (q (w 0x93c0ef8041154d 0x2a405e88c304c2 0x128c1ff8a911436 0xd741ec843511ae) (w 0x125c46141df874a 0x9a221ac3d91436 0x8cc118823903b2 0x18407682888473)))) (q (q (q (w 0x11d616e82e284d3 0x5bc41c86ff0591 0x284c191447b8446 0xe64e9803888fb) (w 0x2aea270c0750d29 0x239455f4207840e 0x2040ae45098002 0x14ce03386708103)) (q (w 0x155e1d283ad0d01 0x1ad22afc0b502b9 0x126449d45a58fca 0x28322d4c8db0ae2) (w 0x2643c445df8932 0x195e001876e8be3 0x1ad233cc80f1419 0x96c29f46958c3a))) (q (q (w 0x125c33c82188d8f 0x86233cc257093e 0x213430c85df8bbe 0x1ba612b85ab10e6) (w 0x2fa2a7c54f01e5 0x24c435a87b90082 0x4cc1e3404187b2 0x168411b85a4817f)) (q (w 0xf641ae855f016a 0x1bdc33d42378946 0x169641f87b68abf 0x9cc1b846eb8eee) (w 0x162139c0030062 0x15643e085130136 0x15342aa83af073a 0x38c05a87bf09de))))) (q (q (q (q (w 0xc018825706ba 0xc0ae803080b3 0xdc613b86328137 0x145a164c2c90209) (w 0x94020451783da 0x1f94414836506da 0x9630786150f82 0x234c01180a501d1)) (q (w 0xe9401240238872 0x961ec813f06ba 0x772020c80b0d69 0x223c52040e984fa) (w 0x20240ae41dd8176 0x188412b881b081a 0xd7413a8a6f008a 0x195c3af415d874a))) (q (q (w 0xe940128294881b 0x195e11380008aab 0x50402d89cf0591 0x1bb609a88708593) (w 0x23ca240c7410901 0x2662379c3b3015e 0x4b40f246f584ba 0x1bee12e823a83cb)) (q (w 0x1c9237fcaf90dc9 0x1bee25186830df6 0x1a0a37fc6ff0da1 0x1fa380c72504ba) (w 0x1fe048808f038e 0x3600b80130019 0x5e39180030e49 0x127c24b8ab10461)))) (q (q (q (w 0xed452e408f84fa 0x25d42d382948123 0x1bcc34241c78946 0x14dc3ae4231889e) (w 0x4bc1d38038893f 0xe9e12a82f48073 0x169e392868304fa 0x1bbc22785510d35)) (q (w 0x1de439287710d06 0x29fa2a8c20f0ef6 0x2982381c4a31562 0x1641ae8447088a) (w 0x3a202cc203016a 0x186c0dc444584ae 0x219c42681f50ae2 0x9d43df83af073a))) (q (q (w 0x7d613e84a304ae 0x23642da844d1445 0x203c51f439d84ae 0xebe0568263096a) (w 0x6fe13081bf0969 0x164119842d0035 0x12242a6855915b6 0x38c10182570f7e)) (q (w 0x1661ae80030062 0x71a0a6c0270299 0x119421e85c70696 0x28c4385442d8946) (w 0x1f2425b83950766 0x1c74251896d0c42 0x1c4c38c867b0916 0x111e26b820b0002))))))))) (q (q (q (q (q (q (q (q (w 0x1c14388825d1351 0x694326444d8e3a 0xbb403a80730ce6 0x113c1fd8093056e) (w 0x1e8439a879704ba 0x694321448989ae 0x122e03a80730cd2 0x1764244872f0e25)) (q (w 0x183c30a85790fca 0x111c26b844d0c36 0x111e38c83d10132 0x113639787e71351) (w 0x1d8a223c4470cf5 0x1a243f482f5031a 0x404a827d0dde 0xecc26e87228913))) (q (q (w 0x1f244d484b70e52 0x19f439782630c42 0x135c00084890e56 0x71a244c0990946) (w 0x28bc3e485e50656 0x113c31086230696 0x1194397843d080e 0x1cac396867d0e52)) (q (w 0x2b822dac4a304ea 0x1fec53c8a83059e 0x1bbe10580751426 0x199c327842d0cc5) (w 0x62216c2750cd6 0x1cc031863b055a 0xe2c16882eb005a 0x1bec071808f0f72)))) (q (q (q (w 0x15e4232842d013e 0x228c31087c90c52 0x128c41d86230bca 0x268c4d4878c8033) (w 0x18843e486ef0032 0xfe41fe85b51076 0x128c244820b07f6 0x111c04c84d707a2)) (q (w 0x18c43182ea8033 0xac36a82ad06b6 0xfe43be86c30eda 0x692047c7ab07f6) (w 0x19cc326869b104a 0xe2e12e807500e6 0xce619c83e30019 0xb0617682eb0582))) (q (q (w 0xe2c16083e31349 0x410181d30eda 0x1e8421e844f011e 0x1db2047c4d70e6a) (w 0x3fc0f681310c1a 0x74e1ab89a50c9a 0xbb417582c30671 0x4101838b03a6)) (q (w 0x1a4c04787970416 0x26426b80190e6a 0x45c10c4019888e 0x97410180c11196) (w 0xfec377866e811f 0x41fc83fd14ea 0x15e442687c9011e 0x20f412e86290c42))))) (q (q (q (q (w 0x1cc43d8868f04fa 0x135c22380190f46 0x2b3200cc09907a2 0x113c2ed8a390cba) (w 0x1cbc31085d704fa 0x9f41cb8a80811f 0x662678018822f 0x620e9c4a311b5)) (q (w 0x6d43d2401989a6 0x2b2c51c84870b0e 0x1f942ec85f905b2 0x183c30a86170656) (w 0x6c420382950fde 0x128c21e844f08ca 0xb642c282be8583 0xadc20b42bf865a))) (q (q (w 0x1d453c82e9067a 0xf74220852485b3 0x5f4203808f0936 0x10f42e3834b132a) (w 0x17e431085d70362 0x128c2328ab70c4a 0x1964196c6630657 0x10f429082d105b2)) (q (w 0x119413a8407089e 0x1fec2008ad48673 0x1c4433380950002 0x12bc26e818d0672) (w 0x133c2f8418d88ee 0x6361f2818d0673 0x4105832d0ccd 0x19643348275012a)))) (q (q (q (w 0xb62196c4cf0132 0x113c21e852105a2 0x2a0a1c5c465080e 0x1c4414281450562) (w 0xac604c84770716 0xe2c3b089170d0d 0x4310820b0f92 0x11941588095156e)) (q (w 0x11f2158c0990946 0xe2e00087f7028a 0xc8c541439780ea 0x36453f871287f3) (w 0x186c2b181451506 0x95c34483b31196 0xcb41588763072e 0x11dc0c684cf0132))) (q (q (w 0x1ca456887e2831b 0x254c56380d7050a 0x12dc307887d028a 0x11dc33e83b304c6) (w 0x128c26780750e56 0xf943fa84d70e46 0x61439240d7841e 0x35c000820b0e52)) (q (w 0x135c396872b0e46 0x3ec0da8a5c81af 0x28e4243872f08c6 0x1f242f986250126) (w 0x178c43e85e70bae 0xd2c16c82d10aca 0x1ca4203844f087a 0x35c38284dd0e4a)))))) (q (q (q (q (q (w 0x119426787f50946 0x634395872d0cb6 0x9d426b83e508ee 0xc8c017840881af) (w 0x5144a98a831682 0x19ba07dc4d300ea 0x35e06b80fb09a6 0x6360a285691505)) (q (w 0x254c0c680090c0d 0x35c3398075028a 0x6361e0837881af 0x403b820b05dd) (w 0x35c3d587a100b2 0x1df4142c4d70e6a 0x1ec44d2818d0eda 0x1ec20c6ca4f05da))) (q (q (w 0xa163be828509a6 0x251c21b42b18eda 0x113c04985d510fa 0xb4419c843d080e) (w 0xac3d083e505d6 0x24a16cc7b106ce 0x133c04c844f10b6 0xcf41ab864d03da)) (q (w 0xb643d087b1087a 0xac4162879709a6 0x135c39a818d056e 0xac60648228831b) (w 0x2b42a780e30ef9 0x4101869304aa 0xa143b6802b0562 0x18c32685cd026e)))) (q (q (q (w 0x63402a806d00e6 0x1c7426b873501ae 0x101404282ec831b 0x122c321814906ae) (w 0x24c3608484810b 0x2142328521087a 0x19e437486150bb2 0x2d42278975034a)) (q (w 0x95c2b885f50946 0x10141ca84ee810b 0x22a0a4c3570292 0xca4199816b003e) (w 0x87c38482f30a56 0x140429f85390726 0x9fc3f288670f92 0x15d422b845504f2))) (q (q (w 0x74c317856f0ae2 0x18d409b81ed034a 0x25423287150292 0x22e13a8257016a) (w 0x2d404580e90e25 0x7d4445408b84ae 0x22c3d18719147e 0x22e12b84a3016a)) (q (w 0x35c38c80590ef1 0x25d43e4808480b3 0x35c00c808b00b2 0x134c12b818d0946) (w 0xe9c22e40598132 0x63402c851104fa 0x113c394405981ae 0x222c34d4085875e))))) (q (q (q (q (w 0x19f4045c3b304c6 0x26425187050406 0x35c02c84d7002e 0x6143984059831a) (w 0x1cac39687290e4a 0xcac38a86c281d3 0x1da0a4c275087a 0x1e3c3888005800a)) (q (w 0x1e8c002871882d7 0x128c000816b0292 0x1437a8688800b 0x10f40d882be800b) (w 0x101c16084650a42 0x1dd43b98779011e 0x3a4002870d0ee2 0x134c26782750132))) (q (q (w 0x135c02c80010416 0x262002c18d01ae 0x1d8438587690656 0x1cdc10584d3099e) (w 0x1663b184d70e46 0x142434082550a61 0x135c391870b04fa 0xc8202cc0590002)) (q (w 0x1643ae408f84fa 0x160c680d7000a 0x1be452a800701a5 0x1a0a003c7190e26) (w 0x1c13e8a81074e 0x3bc01d861b0ac6 0xb441a684d7095e 0xf141e0800d0676)))) (q (q (q (w 0x115454740078002 0xebc1ee853108ae 0x19f42448263015a 0x1cb439287050e62) (w 0x9d406b8001000e 0x63425184af0032 0xf04006832509ae 0x65a003c005078a)) (q (w 0x72c03f81890402 0x89c15882e1035a 0x1b544ac82fd06fa 0x58425784d7000e) (w 0x3419d82dd069a 0x1e00283c50782 0x1c1439880850cf9 0x1e20080068077))) (q (q (w 0x16638c81a50c69 0x1641018a810aa1 0x232c30d85790ac6 0x128c257803b04ae) (w 0x1fe0968afe8077 0x1c64389846f0e21 0x34e03f8940810b 0x1cac398846f0e51)) (q (w 0x2184122808501a6 0xc7c17e803b0002 0x1c1c016807300c6 0xe540b082eb05c6) (w 0xf04006834d000e 0x63406b84d7078a 0x9f44694007800a 0xb5c06e402d8406))))))) (q (q (q (q (q (q (w 0x17842a388d90077 0x12bc38888cf0df2 0x4b438a87190946 0x1c4c386867b123a) (w 0x2444a04085895e 0x1e4c07189c90c66 0x1f5c23987790d1e 0x110c3db85710f92)) (q (w 0xa642b787e5156e 0x1e32048c4a304fa 0x1f24048879d12ea 0x9f425182990ae2) (w 0x4a4529807e8123 0x1a3c195868680ff 0x2444d1825d0e02 0x12bc13a808500fe))) (q (q (w 0x118c292407f89ae 0x1f942ec85f902fa 0x183c30a86170942 0xf7c1ee834b038e) (w 0x38c2328407087a 0x1cc433e87290b6a 0x1cac39687250e0a 0x128c13a8a3100fe)) (q (w 0x63406b800709ae 0xce42698019000a 0x16ec1cf400587ca 0x1d432d4007801a) (w 0x12f40e781c909aa 0x109c21182250586 0x13541fc401982e2 0x1f24304868080ff)))) (q (q (q (w 0x1d743af86b50c42 0x22c34140859312 0x22e10184a3046e 0x120c23c804107dd) (w 0x942b584b30036 0x961d284a307b2 0x1a0c15386391141 0x22c012866300fe)) (q (w 0x9625182150406 0x2a440d87a9024d 0x188416b82d3017a 0xd7435a84e9027e) (w 0x1c5438683a30a5a 0x9d420580250e26 0x2012c4a30662 0x8f4042802509d6))) (q (q (w 0x400284d509a2 0x10617d8722804b 0x9402080170e65 0x38c32840258002) (w 0x1c8c3828725074a 0x27411e84d50e4e 0x108c11484bd039e 0x6421382250586)) (q (w 0x66002802502e2 0x963e087e50205 0x9430785a113a1 0xf6400d835d0946) (w 0xe94396872b0e4a 0x183c1a186b2804b 0x113c21e894d0fde 0x106251840708ca))))) (q (q (q (q (w 0x6439480250e65 0x9600287270e46 0x86410d80390471 0x1454426881b0b96) (w 0x17ac2f185e90ac6 0x29ca01cc0b50406 0x9203fc0df07aa 0x134411e4025802e)) (q (w 0xd842858644810b 0x984127834702c6 0x113c0ad87ef06e6 0x2d404284a3074a) (w 0x10f4234846504ea 0x6c3b74085880e 0x10f400280850f06 0x24a042c0250662))) (q (q (w 0x113c14a82a906d2 0x1f242eb84070946 0x192c2b9807e8117 0x22c2f887a70072) (w 0x2ac10d81630a16 0x21f442685cb0be6 0x2142f585e30bd2 0x13441988465087a)) (q (w 0x9d410180b5004a 0x58c28586428073 0x21342e5821b063a 0xe944a6861b0c32) (w 0xe43c0879f0946 0x134419880050406 0x10201cc0b5004a 0x1f94389807f8cda)))) (q (q (q (w 0x23cc47a8715055e 0x128c1d2844f046e 0x134438d80b50662 0x9400280390e1e) (w 0x1e0c0c2876e8073 0x1fc3b940858f02 0x1f9441480810eea 0x253430786150c32)) (q (w 0x9d42518085074a 0xcc40028039047a 0x14ea01cc02509a2 0x1041d483e70d7a) (w 0x10f4203872f0cda 0x532020c44f0946 0x1f240498a390866 0x18841a1833f0bae))) (q (q (w 0x113c3ae86b50d2a 0x26243af876b087a 0xe439b87630eca 0x134426a8331000a) (w 0x3c409f4039804a 0x1fe25183a506ba 0x13443ca878d0ee2 0x20619880050efe)) (q (w 0x18843e486090d0d 0xe40408760810b 0x7201cc0250032 0xd741ec813f013a) (w 0x1e541d280750ee2 0x10200ec66709a2 0x1dd43b9804188ca 0x12cc30787e504ea)))))) (q (q (q (q (q (w 0x2062518331089e 0x6bc4e0847f0035 0x172c04083d90d6a 0x12cc30786190fca) (w 0xcc4251844f074a 0xcc400c801d047a 0x6e01c802509a2 0x175c17682b70125)) (q (w 0x1cbc5178621067a 0x7622784a3087a 0x121c0b181e31545 0x18942eb85f91472) (w 0x17da040c43d0c42 0x2a8c0ca81e302fa 0x2b7c0cb408b80ea 0xe442ea81e310fa))) (q (q (w 0x1d404581631472 0x1994232843d089e 0x2463c087f50efe 0x1d43ae83d90039) (w 0x1d8c3b0876b0cc2 0x134401c80910036 0x1400c80250662 0x114c0b283908033)) (q (w 0x1264417401b83d6 0xc3c2b9853a804b 0x21f43f285f90073 0x11942a685530123) (w 0x231a049c43d080e 0x36c34f40a996b2 0x60409183b9016a 0x119413a82030152)))) (q (q (q (w 0x144413e8003087a 0x1f8c16786a48153 0x1cc1138901032e 0xa640f1863d048a) (w 0x9f409d843f013e 0xb3c35289f4816b 0x1d4551819702de 0x179c4ed8674817b)) (q (w 0xb441c8856508a2 0x89c11287e302c6 0x2f40f1829b048a 0xee403a845d026a) (w 0x102c0548001016a 0xc3ba846504ea 0x158c2bc851104fa 0x70c02d82008153))) (q (q (w 0x89c11281d10b22 0x4d414d824509f6 0xee405e845d03c6 0x11dc205828d016a) (w 0x2d6288827d0eea 0x66c091813b0771 0x15e405480b50002 0x2a600187750a22)) (q (w 0x17ac2fe86290071 0x1dd413e80930152 0x136413a80030a22 0x641468477000a) (w 0xe621e840708ca 0x24e1ae83a506d9 0x1b8a021c2770085 0xd5c1aa863102ea))))) (q (q (q (q (w 0x135c22486da8153 0x273c062835a816b 0x4cc31882c900b6 0x1b6c26a86e30cee) (w 0x1954366812909ae 0x25144fd40b5816a 0x1b9c23284a301a7 0xe9426a86e30dbe)) (q (w 0x2d605a84d70db6 0x18c402d86a700c9 0x19dc09781330caa 0x2d436b84d70db6) (w 0xeb406940658252 0x1b7c23286db0cee 0x135c03286e70946 0xa52032c4d50dc6))) (q (q (w 0x106a020c0410fce 0x2d61ec80e3025e 0x34e03284d10dc9 0x8d206ec9010001) (w 0x244c20c40df82fe 0x1c2418640e988a6 0x274122822681e3 0x95c27141038002)) (q (w 0xd0c22a87ca824f 0x12941cc88d48293 0x11641a287ca829b 0x41435c8a1482b7) (w 0x28c36841618216 0x1694421416b81a6 0x1b44373894502d6 0x18220b5c67701a6)))) (q (q (q (w 0x5aa0c2c72f0fce 0x5ae06986e50dfe 0x6362d5861b11d5 0xecc0c68523023d) (w 0x5b60b68000823f 0x20cdc2250001 0x9ac00041af8452 0x33e0678000838f)) (q (w 0x20e5c2230001 0x32400040c5818a 0x32e06580008193 0x2068c0d10001) (w 0x5c4000416f82de 0x5de107817682e3 0x20bdc20f02f5 0x1fec00041cf8442))) (q (q (w 0x7260e4800083a7 0x20fac98d0001 0x284c000420184da 0x8561bb80008417) (w 0x210fc6d50001 0x29ec000417982f2 0x88e53880008443 0x2112c9cf0001)) (q (w 0x7cc0004227912e 0x846108800083e7 0x1f620a3c1470001 0xab40004229841e) (w 0x8e64fb8000846f 0x7da127c8610001 0x83c00741f7841e 0x19e0338000801f)))))))) (q (q (q (q (q (q (w 0x2107c47b0001 0x3d4000426b8a66 0x9b6270800081eb 0x221a000c0bd0001) (w 0x1dec3b780bd8946 0x80c34184d109ae 0x79c42a42858efa 0xc3b942a782fe)) (q (w 0xd342cb42a98ec6 0x7b42d481a4855b 0xb520d2c257026e 0x92c36342af87b2) (w 0x9840b281a68563 0x5261d48148857f 0x177a160c4970ded 0x1cc2161c8670f92))) (q (q (w 0x1d448742c98662 0x176436b87f901fa 0x183c30a833d10fa 0x10f44c482950fde) (w 0xb663b4844f0946 0xa7419182150209 0x46415e42158416 0xc600180308233)) (q (w 0x26420a7c14f0449 0xfac08d422584c6 0x80c12a8a648237 0x299424c823a857b) (w 0x14540e042dd84fa 0x46c1fb41c1813a 0x217c28d83ab0222 0x14d406d83db09f6)))) (q (q (q (w 0x143428e8559120e 0x291c12c82490a1e 0x27439d87751396 0x70431487490b9e) (w 0x94c13e86830276 0x36e13e809d0d06 0x44613e82f50d05 0x29940c080230d05)) (q (w 0x80c3b9873b1092 0x1df4088895104fa 0xbc0e681768047 0xbe213842106fa) (w 0x72207dc0fb0db1 0x18f2088c2210b26 0xe740be813d0dfa 0x3ec3b78203031e))) (q (q (w 0x12bc08884a304fa 0x1c042e8829a8223 0x78c0ff863d027a 0xd9c000411b8e4a) (w 0x12bc26c81110236 0x3ec3b7872504fa 0x87c3f581788003 0x444000875d019e)) (q (w 0x1c9425780fb09b2 0x10941d2875c8003 0x607d876f0002 0x1dbc00082570045) (w 0x63be872501f6 0x1dc2011c09d035d 0x1dcc3be803903e6 0x1de41b380fb0ede))))) (q (q (q (q (w 0x7743414039899a 0x3ec3b7877d04fa 0x1dec39280390406 0x48c3b840398002) (w 0x13343bc877d0786 0x43bd80390eba 0x638687250ee6 0x3b42c9811d0811)) (q (w 0x50c54180eb0fd6 0x168a000c6d90002 0xe94093825706d6 0x3ee26a87248073) (w 0x32088c39b08c1 0x3fc1e285bb11de 0xbc40308a31058a 0x25a006c23f14d2))) (q (q (w 0x29a4178800d066e 0xba4518831b047e 0x8fc53482f100c2 0xbc403082ed058a) (w 0x3611f82c514d2 0xbb417180610569 0xba403a8228812f 0x7d453483c9056a)) (q (w 0x65a08dc23f058a 0x25c0fa802f0922 0x1441e48a69047e 0xb14006806105d2) (w 0x117c165400d8236 0x12342104061879a 0xb1417182c5012f 0xb14002802e8237)))) (q (q (q (w 0xbc26682fe805f 0x2952017c11b05be 0xde4006802f001e 0xd3c23a400f858a) (w 0xd5403040138026 0xbdc17e82e306f2 0x3c11c83c9056a 0xd4c024402f858a)) (q (w 0x51c162802f0026 0x25c0244013801e 0x8e40a380130606 0x3e16283c9001e) (w 0xb32009c3ad0d05 0x38c18c83e902a2 0xbe3f287c107b2 0x20b2024c0c9035d))) (q (q (w 0xe0a030c7c10fca 0xb4c3e0887d12ce 0x182a04bc3d708ce 0xf64416411b8a7e) (w 0x18208ec7e50f82 0x1b6a091c3d908ca 0x50410a414782d6 0x112c31882550caa)) (q (w 0x28c37385270532 0x4d436f83670d9e 0x54623b80d30da2 0x2134364861b129d) (w 0x8ec33b41778946 0x5820bcc6550d9e 0x5143678095019e 0x5e406986d10dbe)))))) (q (q (q (q (q (w 0x119425180d30da2 0x134c37141618dbe 0x34c37f816102f3 0x2620b0c6e7095e) (w 0x5860b0818f899e 0x2194314857902a1 0x251437386d90dbe 0x1b4405181610db6)) (q (w 0x1334371415181a6 0x58436d816b02a2 0x245446541518cee 0x1b5c39786210f92) (w 0x19425786ff02a2 0x19401886d880cb 0xf82032c1510dae 0x1b8c266816182d6))) (q (q (w 0x1bfc465406580ca 0x1b7c03286e68383 0x514054840480cb 0x15e4414896b0caa) (w 0xecc25b861b0c2a 0x1b9c25186770dfe 0x34c0b586d10db6 0xf4436c87c30062)) (q (w 0x1960a886d700ca 0x210a054c2550059 0x574018416b84fa 0x5443e182f882bb) (w 0x3c20e4c3e500ca 0x702078c32904ae 0xe544b686210f92 0x1b7c069800300ca)))) (q (q (q (w 0x1b5c01886e70946 0x1ea415541c182a2 0xc41ae881b0f92 0x188405187d6839b) (w 0x1941ca840b039a 0xc425180d30da2 0x7041ef83dd0dbe 0x5e40a886d70dce)) (q (w 0x19636c81c90db6 0xd74057812d0525 0x582051c0310766 0x2be0a886d70006) (w 0xb9416885210dcd 0x195415b807106ae 0x5d44b580fd0c62 0x18542bc88290bb2))) (q (q (w 0x51c37f84bb0c36 0x113c06986df0da2 0xc41d980af0dc6 0x1b5c03286dd0006) (w 0x19636c867702a2 0x12da038c69d0ac9 0xefc32740af926a 0x51e4f4870a81a7)) (q (w 0x5462ab81530d21 0x54e3b680030ef9 0x5861a3813307ed 0x1920bac0a30d09) (w 0x14032406f80de 0x706142870c82f3 0x1c320e4c61d098d 0x36c32b41cd84fa))))) (q (q (q (w 0x133c3b7870d0efa 0x134439280010cc6 0x17d42b9885e81b7 0xc4c1c885d703d6) (w 0x1d244e3830f0602 0x77621e840708ca 0xbc412785830eb9 0x5f4168802900a6)) (q (w 0x26542b281e30c7a 0x17942e588bd013e 0x18a431186270af2 0x4ec232873b0eea) (w 0xa63bc843d080e 0xa9c0ee81630335 0x1dd401484c70932 0x73409d84650e76))) (q (w 0x1de43b980010cc6 0x36411387710cae 0x1df4266870d01b6 0x1dbc268872500ca) (w 0x29899e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1253462),(1,16979255381),(2,1843369),(3,8855450585157201887367),(6,15369674905),(7,16175112405),(9,68725987057750),(11,139102449565760),(12,116559574982720),(13,34156213151735781605679149),(14,41108163902904196907442270),(16,1459212463857246217),(17,11006279701),(18,1589838292453859348),(20,139100838084660),(21,11073994836),(22,38385793119740276307656724),(23,124826276785102180816461828),(24,8322211925),(28,126038965866614135877804085),(29,172882219891467661308025227170367893020711),(30,15237402456538739040278),(32,21104030014092485154350856367713730626),(33,14352044306644888641580),(34,314474552489432276284576596023),(36,117108995416116),(44,96722920654879799057498137),(45,10268844167),(46,123708212650120),(48,15237582622516214161430),(50,168),(51,138548733771828),(53,87971199090704),(55,10268844169),(56,38387896287281850947977286),(59,6235476935654773530676),(61,3689691126248151072774),(63,314474553079777631738218061849),(64,948313152853692662448764280933),(65,1216014784571498502),(66,115763059515424233898123317),(67,20771337609743961784390301034488209425),(69,418473304882338445146926669925),(71,38388006751547119590703126),(72,318060482710469224948275920870053297158474257626841150),(73,12544348973408069525572),(74,38388006967746290789048373),(75,124825760307802113252712527),(76,16913277052),(77,1531277205459083284),(79,96718751551107551914565649),(81,3210116310531607601177),(84,38385793097221177249865748),(85,11363649242107861958661),(87,14020484831467553652757),(89,9298240002967486308516),(90,314470019017608721424500105241),(92,28412966742131483441569812),(94,38388006895661207953580057),(95,38388006895683748143276049),(96,314474552821352054828417941533),(97,139101174472756),(98,84122639949876),(100,117107988783156),(101,84122639835188),(103,117108257234996),(104,117107988668468),(105,684615868541739032),(106,3837386685925652897799),(107,15100878872),(110,12617556020),(111,11437445230550092996630),(112,12618036868861837647879),(116,911231467481445198121057140781),(120,63144820480370397701593152072028954656),(122,869289847180959796),(125,16173940800),(126,13134644792563942072388),(127,125909182669013),(129,4094066709),(135,279807698323500492044639010848),(136,2150175606465101724096830399414301),(137,7121289985950399873177),(138,435580207154399965940830382033066233430045),(139,2576145825245948874594892160344089),(140,105181121531399715324141601),(141,479136350120297425260026634645980542402589),(142,15237582622516415488022),(143,37782068079683264107937804),(144,106113140965521),(145,124826276857168573766492182),(146,8191219155523746316430),(147,4612100396326712680468),(159,38388006967742993730805780),(163,1135023660840230966),(164,4612194978516762591264),(165,106113677393944),(166,4612122919274396745760),(167,1013394038529761332),(168,138552692973661),(169,16980279422),(170,2515281262251981731508037960089628),(171,10367642179909597126688),(172,38388006895679900456771609),(173,309515538777373061912037949457),(174,38386973832974677137874972),(176,12987016787981905403921),(180,1315079681447600132),(181,96718751479049958212427805),(182,95119098552372),(183,92919806599220),(184,125905424130100),(186,67703388065141287205396505),(187,420610109544294034534921802653665629536309),(188,225),(189,1026915284114505781),(193,15827743311141397766173),(194,314474553079777631738687561757),(196,11678310534),(198,15938549880221713530900),(199,1843324),(200,51177427936563469212387987540404125700),(205,12617809972),(206,1135039062862176420),(207,18611342099260499994968268333807779889),(208,38386973832963681350492185),(210,309519165960538665034744758289),(211,37783101291044111051563044),(212,38388006967746293205024828),(213,2535568626940742411793932958859284),(214,138551351550127),(215,11007066164),(216,108505778346419773397311553),(217,102266259734690),(220,114859759342613973703311405),(223,114859316620756203868667949),(224,106108643876889),(227,106115557187636),(228,314473646385444452012183388222),(229,103365100077108),(231,103914923008052),(233,120960574496820),(237,14905469169393964777511),(238,4259615215139240487698862414906855150219280420),(239,2576175536713696768907899732140064),(240,11879637126),(242,37782141979267691572305942),(247,15089724909611687182352),(251,68915892922445920463781941),(256,1139514621251829812),(259,15385134050510213914643),(261,87971198967860),(262,67128589915629615827394634609185783828),(263,72542670466859851316363316),(264,864779099653537844),(265,1010196854899879905402200621122),(267,114360417583239),(270,12953264240),(273,117108995465268),(274,14020088513048594522141),(279,1724912745834659862),(280,4543569273104202437356101883805721),(283,120960574447668),(285,314473646274561299195126587417),(286,16913170556),(287,14295441541),(288,126035017979635242799349786),(289,1842008532686258180),(291,1335320),(295,117110606028852),(307,262462633392378466706752110620),(308,12953264263),(309,138546787024920),(310,8449478073406662582324),(311,945894393560867997995703713862),(312,83569393803297),(313,3579060210200169848857),(314,67),(323,15237573608719084118071),(324,106113140965512),(325,38387453493357689371549721),(328,1013424825392332936),(330,14020097521898996146268),(334,10738671751),(336,2535563671855448907461402672087084),(340,16980279398),(342,131956496613585),(343,1022576860013929463193937829926),(344,15089999660526313381934),(345,887298196832829572),(346,896305396087570564),(349,1026937272400904263),(350,19647332212729982784610326),(351,4612194981816908029997),(352,4612122919273859915805),(353,126035128867268016761905172),(356,16107044928),(359,1026937277165666436),(362,124826276857169123925016614),(364,4868303237699156539244770744827988),(365,309519165997544756919495245870),(366,2576138386119663353243921593606166),(367,13826056326),(371,38386973832974677137874969),(376,131951194325124),(377,15053020595190753755202),(386,29319845686869884097708052),(387,38386973832963681350492182),(401,1080951881768034436),(407,26296350433634148407255060),(408,1581168),(410,12953395363),(421,314473646274736963223181254703),(424,257522661627167870578587910151),(429,80273342496881),(431,26297272815874931079487513),(433,4612122917624860639254),(434,1540282755446136851),(439,6936898554770341732061924385153049),(440,4611978784842451255318),(442,38386863053417298511839264),(447,37782510954693660795731988),(450,21103644608692608973194863281422131204),(452,1022571721747150195295640870967),(453,1080987615895814196),(456,34156213174254881670037540),(457,1720444885033402462),(462,567014321425865445114835779616),(472,1008859097451470873),(477,14905446628856175190060),(478,2515281262251981731506388558430236),(483,38388006895683748143300637),(485,37783433354953239218593817),(487,1000352270494106844473351045152),(500,103367843486942513972305945),(502,11363577191111229612061),(505,37783433305411993446514748),(511,38388006895682650913603616),(518,139103255036000),(519,279807698175895012607363776544),(521,21103766337811040899765554716277588012),(522,67963271918039928197478668086364340241),(523,279807698323500494243930701892),(527,16979066934),(530,7859002094869243732020),(538,38386973855493774584840214),(540,29318849481636657039179805),(541,37176867309135595300978710),(543,11806353092076257017881),(544,4685968444562810036279),(546,38388006967725399397015572),(549,38387195238940657437827097),(550,38388006967746293205286972),(561,1720444884026351671),(564,108203030288100962167349295),(565,172884213875458018691234231915361341915180),(576,21103786620222760761853058180589027350),(585,38388006882169101775986713),(586,487302628465918862921509093492559708536876),(589,108202919607636519708975187),(590,49872359518719451366989872),(591,524924964663896914808619327513),(598,209465488793694),(600,106390084249001693230407705),(604,13154451590),(608,8276163990502839726534314276036674),(609,106389641527148872808505361),(612,1720444882952609847),(621,1008859097451700277),(623,1769950938648330244),(626,1751958533056086060),(627,1823994134176776196),(628,314473646385412919117069566022),(630,15385147558008749203476),(632,4612077878327770497053),(633,11843318661460032880688),(634,11363937476332505939988),(635,309517653216830649460676886550),(636,262460819450183652363227676676),(638,3318031),(639,3350799),(640,3481873),(641,3547409),(642,1769972931565568044),(643,11363649242107862032389),(648,16980279350),(649,3514649),(650,3547417),(651,34155733495845923638968337),(652,3219739),(655,2048751176628746425861783922286597),(656,38388006967746293205090369),(663,32038674285319895036256262),(664,26296424243129542303227924),(667,38388006895679900658098201),(670,1819512527466643500),(672,33853833920188962826453008),(675,38388006967746293205008432),(676,29319661129369800717606937),(677,14942340130748496445506),(682,314474553079768624538963320887),(684,3383607),(686,3137847),(687,4612235510914549817398),(689,3547447),(690,13208440776058035019846),(691,255044968012293734397450125334),(692,84122774044798),(694,2576175535806559587752570792615984),(700,3547457),(701,3219805),(702,29318849450111458238210070),(703,3252549),(704,1396163717401862163),(708,132505447014536),(709,1878068121400131634),(710,1896082519909613618),(711,14610298737421724516418),(714,886461786031288140784654999584),(716,277330608654923736974124138512),(718,14610325754071686414352),(719,12987016787980898795549),(721,15385147560759206117436),(723,7084121728739835289625),(726,1000352269977598010409483690016),(728,38388006895679902000398401),(729,12987016787982040014877),(732,864771401797632064),(734,34156213156237184156049425),(735,1134987379439861884),(736,309514329408786528776199782420),(740,25636462686),(741,3514721),(742,80273342496894),(745,80273342496854),(747,3416421),(748,3449189),(749,314470925933374897526504087590),(750,314473646274736963220564008998),(752,38388006967746293205008422),(754,3449191),(758,13288669265),(759,80273342496822),(760,16912449632),(764,3481969),(765,80273342496870),(767,122105418783589787157012497),(768,684627416702812184),(769,1008886589873487968),(770,886458763716739102561779728391),(772,14020097521897922011165),(776,14093884491596093415511),(777,864775251229179968),(783,25388807397082652290990086),(803,2150098845719558013830939430526982),(809,14647106643980540108804),(811,12617678900),(815,1445725307562344510),(838,14020088513050138288205),(843,11806479192864682352657),(844,26297272838396777641328665),(845,11363757328498918924313),(848,4612235510912603635741),(852,124825465155388385798840342),(853,567506885604466773),(854,37783433336941040001228877),(856,4612194975767178092576),(858,14093884498193632993367),(859,32039153918684608174850087),(861,38387564223370526038982704),(863,126035128867289459990233148),(866,84628017354219986402648089),(873,38387453493361538668937248),(880,83568655507477),(885,314474552489441271389002047513),(886,29319587432472646057697300),(888,20771337592410081520240228793716146205),(889,37783433354946641343520793),(890,38388006850642804872552473),(891,4612235510914549817373),(892,76170739215772507336917046),(896,105561505579069),(897,38388006954214600514904086),(919,14093884498193834369118),(926,126035128867289459990429732),(929,11400231966485950660616),(930,869298093987987519),(937,38388006895683750760792096),(939,4685909893919564873760),(941,124826092322162295106363431),(962,12987070831177568067609),(982,13208422760010325221414),(990,12987070831176427241489),(992,3383639),(994,18740379584583234373206036),(996,3416445),(997,37782916796576829731733536),(998,37782510923150869070585881),(1000,37783433323428041827393568),(1001,21104029996757999467943174895263260718),(1010,3383679),(1011,3137917),(1018,8322285632),(1023,14647097636781151133702),(1024,3468402264857574031380),(1027,8456732736),(1032,1855536379099480096),(1034,689133215487361088),(1037,3416405),(1041,29319919527919614859722784),(1043,1927609368179343420),(1044,3449173),(1048,15101239501),(1050,1720444885033402430),(1054,14093884498192558989367),(1055,3137857),(1056,38386973832963681350451225),(1059,38388006841633956350369812),(1062,3547445),(1065,689132662241542196),(1067,15237433991081509568534),(1070,8855126288044705611828),(1071,262470492037476332793191841836),(1074,14093884491596093440062),(1075,3416373),(1081,3514709),(1082,9297843613625530097688),(1083,1085473624411111560),(1086,3383655),(1087,12987079838376621506589),(1094,15385147558008279416877),(1096,1445688469291941908),(1102,3514711),(1103,15369674916),(1105,3449175),(1106,1724930340168548422),(1114,37783433305410893599178784),(1115,1387141674270367780),(1118,11806488200064608370720),(1124,12544222866021097578525),(1125,1711437685778513980),(1132,37783433354935644885319712),(1135,14020088513050473668653),(1139,3121493),(1140,69217054376098769127833685),(1142,1711498158918287452),(1144,38388006841633956014825492),(1148,1445724207111176252),(1150,8456732784),(1157,105559626096665),(1163,14020088513048594620445),(1166,138542827675702),(1173,19647332181193240051105812),(1183,19647258394216945212899336),(1184,38388006873149807557795872),(1185,15790975927630359339028),(1193,92919471218836),(1195,96718234826099057001496593),(1197,14094708658021262041135),(1198,314474553079800153585719427120),(1200,69274937237525),(1201,11806479192864883712025),(1205,12544348967910376710169),(1208,881516070503235683983752314957),(1212,38388006841633956014825497),(1213,314470321470415540720478142508),(1214,7674728336957899939976),(1215,91819959591047),(1220,1080980467325198420),(1221,14227914835),(1223,7674638256168252801159),(1225,1445725306757038142),(1226,13208364209916567396390),(1227,132506252263560),(1228,38388006850642804537008153),(1229,38387564200851427920691238),(1233,138545310736445),(1236,14020097521898996146236),(1239,1720444884831576111),(1250,15385147574503101579341),(1252,14020088513049668362285),(1260,1616826354777866278),(1262,1008890439305035872),(1265,12544240884268099321933),(1270,38385793119740276307787798),(1273,13577312602188096593959),(1274,1026937276561686660),(1277,38387896273767753061204000),(1279,314473646385412920766806753312),(1281,3456759802610970293228846808983953707041439748),(1293,29319919527919614859411478),(1295,38388006895683748747452445),(1301,14020097521897586565149),(1302,272378244514564324466885181462),(1303,314473646385435442613838397520),(1304,15369732309),(1311,1387141674270367764),(1322,15369674900),(1325,106113140965524),(1326,2576128491667288936085707345477676),(1329,1400686560898859058),(1337,12987016787982039588881),(1338,11806208975238779346969),(1342,11437553318590417354774),(1344,93696436884977388666396697),(1346,11806479192865823432736),(1351,2576128490155799620174094440783916),(1353,116556554960980),(1357,1711436585125814331),(1362,12876304794493026664514),(1367,4686022490505305563183),(1370,115457101809203891151839319),(1371,14093884496544365289527),(1376,119687567288493311217205314),(1379,87971199082632),(1381,14093884498193834369086),(1382,38388006967746293205024816),(1385,594279228240111296478551834760),(1393,1315079681447600149),(1398,83571340124181),(1401,14020088505352482988085),(1411,88520953921552),(1417,1932095923027591238),(1419,11363649248705133297709),(1421,8701468188776658409987367395074069),(1434,139103590391972)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2722677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9f453a883f03b9 0x58c0b887710e1a 0x1df43b9873b0eea 0x1dbc00086630e4a) (w 0x14e34181d1048a 0x29d42b780910ae9 0x10f4203846504fa 0x24421187708123)) (q (w 0x198c3b9873b0eea 0x80434180530002 0xa412284bd0d5e 0x134439284cf0ede) (w 0x13343bc80650efa 0x70433140298e1a 0x198a029c0290002 0xa402980010b4e))) (q (q (w 0x192014c70d0efa 0x664032405382de 0x36e0b680648123 0x1920b7c05f00c9) (w 0x3140d7417182e2 0x70606286568333 0x44a049c0930061 0x57c0b6820f03fa)) (q (w 0x1920afc0650396 0x57c152816d92a6 0x21dc0e7811282bf 0xa3416480f503fa) (w 0x91c032807502be 0x643d540f581de 0x33c000828d00ee 0x643cb407782be)))) (q (q (q (w 0x33c1468077087a 0x91c032826d02be 0x1db203bc0f501de 0x54407a847705b2) (w 0x9b43b084d70ebe 0x134403380ef048e 0x1940af80cf00ee 0x3d62e2816080ef)) (q (w 0x32c06282690bf5 0x13c203bc07702be 0x6403241138406 0x98c1ae88f082bf) (w 0x2ee03b867b0176 0x2ee05d81790f15 0x21cc30c86090e39 0x1dc33d80bb1192))) (q (q (w 0x1a4c03b811306ba 0xd9c14680188177 0x19205dc0650176 0x5863c080d781ae) (w 0x57a05dc0bb0001 0xa34403828d06ce 0xc8c14440bb8176 0x19403a823f0286)) (q (w 0x57e268823d09aa 0x6603280190ed9 0x1d1205dc0bb051a 0xf6456582450296) (w 0x7404085e10316 0x11940af80ef0116 0x8fc0fb817d0002 0x1dc05d800d00ea))))) (q (q (q (q (w 0x1dfc04286b4803b 0x57c03b801d0103 0x426b800d08ca 0x113c040401d8176) (w 0x3426b8001003a 0x119405d815f00ee 0x1f240578a3e803b 0x34388408190ce)) (q (w 0x7600e8064810b 0x1ac09080cd0645 0x1ae0a180bb0c86 0x1ac0b083ad0985) (w 0x98c4d486190b96 0x57c23b807701de 0x7405d800d0f1a 0x2035c01d0d12))) (q (q (w 0x1ac06b878107b2 0x7610e801d01de 0x42c14480cd0ad1 0x1ae0a1801d0176) (w 0x17342b480c714b5 0x194035805f00d2 0x19200ec01d0176 0x4bc45a405f832a)) (q (w 0xec4332406b875a 0xd74423408b84e2 0x1d7c206876f00ce 0x2be26982f080cf) (w 0xaca05dc2470565 0x112c35141218d96 0x180c1ad83310bde 0x17ec05d85d3015e)))) (q (q (q (w 0x180a057c1210566 0x17bc2e6844b000a 0x1a8c03285d30bf6 0x160328335048e) (w 0x2ee2df84cd05e1 0x12090c3550559 0x25ac0184005802a 0x50e2d88030802b)) (q (w 0xc20a5c9990061 0x1554018415f86fe 0x5e637a803082c3 0xd2a0c5c0770421) (w 0x6041a8419588e6 0x7360f280308303 0x2c6a0e7c2570585 0x77c01841d187b2))) (q (q (w 0x77e1a3851683bb 0x89430c835d0305 0x1920c1c0310946 0x7ec03241e583f2) (w 0x7d60ff806483e7 0x192039c07300c9 0x1a4032407580ea 0x18e031806480d3)) (q (w 0x1920c3c18700c9 0x1b4032417382e6 0x64e0c9806480db 0xba2032c19700c9) (w 0x34391419780ea 0x14dc2f741f78e52 0x135430185b90b9a 0xbc405d85d309a6)))))) (q (q (q (q (q (w 0x2bc15a81968177 0x2502057c0ef048e 0x1a5c1e7419784ae 0x40c1ff41f9826e) (w 0x2bc05d86008207 0x7ee4d785408177 0x2c407c801f0435 0x19a400e872a803f)) (q (w 0x189c2f4826e83fb 0x83e1d28af283ff 0xbaa108c8910b59 0x3ac05d421580ea) (w 0x1d408340eb81da 0x8760f180648437 0x2b1c4bf81730175 0x78c09480650122))) (q (q (w 0x128c101856d073a 0x123c211417384fa 0x5f4032421f8122 0x32c02981ca8443) (w 0xe8422d897a844b 0xb43c54227876a 0x74393868504aa 0x1c9c26d802c8453)) (q (w 0x19c3424239803a 0x78402f4067813a 0x79404841e18122 0x12e401981e083cb) (w 0x2603a80090067 0x1d44fa82290445 0x103426c4229813a 0xba42488229058a)))) (q (q (q (w 0x144083812905d6 0x1c3c0f0804d12fe 0x1d400e805f0122 0x1d7c0b980308453) (w 0x1cfc0b8800d0f16 0x1d400e87270f02 0x1e2a0b9c0090452 0x41c0e1817b00ce)) (q (w 0xb7c028804f00ca 0x7439389f5059e 0x41a027c22900ea 0x8e2033c0cf13ba) (w 0xa740838129013a 0x70c032818901da 0x1e2c033817b0346 0x1d43878173009e))) (q (q (w 0x5da004c0090452 0x104425d404f88ca 0x9fc239883480cf 0x2c008800482e7) (w 0x6cc06d8090800b 0x16e2005c187008e 0x64a008c2250382 0x243b7400b8016)) (q (w 0x129c1048240808f 0x150c28c8505021a 0x36c0f2410d83e2 0x17c02881e081b7) (w 0x7cc039809080a3 0x5ee023866482ef 0x62638280770cb1 0x64e39480770ccd))))) (q (q (q (q (w 0x1622057c0cd015d 0x2c1c08440cd80ea 0x1bac05883848213 0x95c13e802d011e) (w 0x204310402d8276 0x68e32f82988103 0x7220d9cac70175 0x21d433041c388ca)) (q (w 0xb5435b81fe8393 0x172c255845303aa 0x43c20786d30b86 0x10f423283f513fe) (w 0x756236846a821f 0x28fa0f2c4690929 0x8a613180ad0e86 0x2a100c0050401))) (q (q (w 0x9540b54005800a 0x176039805c8017 0x105a11cc961024d 0xef40aa83170622) (w 0xc44185841682ab 0xb4c1ef8070847f 0x2a941db42418946 0x8fe18b823e848f)) (q (w 0xc41c683d9048d 0x954056820c8493 0x5542a58247026a 0x15ec2cd4155847e) (w 0xa5c09b83490232 0x79c2ca89f3087e 0x8144ca852f04fe 0x15e42c585e50bf2)))) (q (q (q (w 0x1884311862505ae 0xe3c30880710c52 0x92408b81550952 0x101c11f801b0062) (w 0x125c589401b88ca 0xf7c08bc07103fe 0xcfc408411985a6 0x13cc14f4097812e)) (q (w 0x10bc1038a0282ab 0x8cc26481bf003e 0xe4c3e484a30406 0x9840ab885e803f) (w 0xcbc07b83630fa2 0xa0c1ec84a301c6 0x3820abc1590502 0x280c2738561113a))) (q (q (w 0x183c2a681bf0a7a 0x80c05880a1005e 0xa0414183d90946 0x6fc086402f82b2) (w 0x75c43387c90142 0x27b4381855b0a62 0x80c0718a8104fa 0x56a050c4a304ae)) (q (w 0x229426240b18752 0x139c0ed84ca81c3 0x29401f84ab0fca 0x68c2b7816702ca) (w 0x10e40548375057a 0x80c09a82550016 0x31c057403f84fa 0xaf458b83ba814b))))))) (q (q (q (q (q (q (w 0x152c2b8865310ce 0x80c09a81151582 0x208a057c3d707a6 0x31e09a83ad0582) (w 0x95c54285ff053d 0x152c05b8210821b 0xf4c12a8203015e 0x129c35040af87ae)) (q (w 0x2de2a5885f0776 0x141c1dd86530579 0x4342b88867111a 0x80c0ad8ac10a96) (w 0xf5c1e983ad04aa 0x16c052810a821b 0xc244148092814b 0x9dc078819f0c2a))) (q (q (w 0x1714542829f07ee 0xc412b83a50ae2 0x302078c3d707a6 0x1bc05241658262) (w 0x1df20cfc141014b 0x198c3868203017a 0x2f6014877b0002 0x173c2cf8115100d)) (q (w 0x1b1428985150aee 0x45638e87ab04ea 0x114404881e302a9 0x10f405780750686) (w 0x3439a879704aa 0xac08a8673003a 0x1eac3d8871d0eda 0xf4c1eb83d90f42)))) (q (q (q (w 0x46a057c2750062 0x7643f285cf0b92 0x2e43e2850d0a2a 0x38c362824d04be) (w 0x143205cc0ad0a92 0x27ea08ac0f70246 0x1c42012c3f1004a 0x25c00d811b9462)) (q (w 0x1c2c389871504ea 0x46a00dc3950062 0x941ca801b087a 0x1c2c232841f04aa) (w 0x2e438e87130e36 0x6e13a8031015a 0x7f4006803f0f19 0x1e6415486690f42))) (q (q (w 0x8b4432402584ea 0x25e3f28123055e 0xbac04e84f500a1 0xfd41ca833d06f6) (w 0x25c2a685c307e2 0x5c03a81f7087a 0xc426888070cb6 0x67c32640b98406)) (q (w 0x2a08dc76d0ce6 0x46c232827d1326 0x9401880b903be 0x19ac00e872c8017) (w 0x1cd400e86728173 0x2a3c0bf899a82ab 0x16cc1f8887f0222 0x10f408c80970b86))))) (q (q (q (q (w 0x554268865b03ee 0x954126825f0172 0xc413a80250016 0x19c400e84d88017) (w 0x18d2005c0af0016 0x1c1421e85bd033e 0x1964232801d010a 0x2c38e87130e16)) (q (w 0x2bc00d80af0062 0x29543c9400b817a 0x1da4054803f013a 0x1e8c16487b10e32) (w 0x9d401880af0016 0x29431b400b817a 0x134432d80170037 0x7439940258252))) (q (q (w 0x4d409980250ce2 0x1e52005c00b025e 0x1c72012c671001a 0xeb413187cd07fe) (w 0x5541ec8184810b 0xb24042809783fa 0x2be25784d88153 0x2f400580a9051a)) (q (w 0x4d404b82c88153 0x2c05e80a9025e 0x1a4401781148017 0x1a2407184d10d26) (w 0x19f433d868b0cfe 0x19ec2258692812f 0x25e34780970d12 0xc1c2de80d90211)))) (q (q (q (w 0x1d434983d908ca 0x1a1c21e801d0cfa 0x1a0c0188681001a 0x1a4a006c6890c9e) (w 0x7433e80a9812a 0x19ec327800d0d12 0x1a3c3418097001b 0x157439740978016)) (q (w 0x5f41ec86910466 0x5dc032802b09a2 0x9cc071807303e6 0x7432786890406) (w 0x193c09c862d0cf6 0x242c00640b9803a 0x1a0c34780970172 0x1a6c3fa400b8016))) (q (q (w 0x36101850f10ce 0x156411981f30441 0x18fc3fa869b0a9a 0x1b1407c812b00aa) (w 0x2b410180e3001a 0x1c3a006c70f0e4e 0x2b40068255065e 0x34045817b0ede)) (q (w 0x11c0bd876f0d0a 0x4331400b8016 0x1f941c48aca801b 0xf7c16d404788ca) (w 0x1cbc3088463096a 0x153442687e50c36 0x11941018aaf0432 0x63c00540978946)))))) (q (q (q (q (q (w 0x98c05680968173 0x1cac39a80d704ea 0x184c40a40978e0a 0x135c04b8724817b) (w 0x44c3b140978592 0x25c00541098e26 0x11143be40978172 0x600086e10e1a)) (q (w 0x1e6438980c10f41 0x3cc07180588223 0x13b402a85130ae2 0xe5402e82ed1286) (w 0x3fc51882c50242 0x1c4404a879680ab 0x1eac27c822880b3 0x25407182770c0a))) (q (q (w 0x64202ec12d0406 0x1c7437c804f05ae 0xa642ca805d0e2a 0x59c2b8855b0bc6) (w 0x69c15f81a5039e 0x164203843d089e 0x2b4096811100aa 0x9d41468263095e)) (q (w 0x2e4005800101ae 0x405c404f812e 0xd7c3b64001812e 0x52c3854055812a) (w 0x42413180550e3a 0x2c027800101ae 0x19ba000c0970172 0x1924094812d014a)))) (q (q (q (w 0x1e8c3d881650182 0x186c46587b0809f 0x1da41d983ed109a 0x98c0008719009e) (w 0x1a3a000c0970172 0x19ec33e86890152 0x400584d70172 0x2e014877a8003)) (q (w 0xa603680630175 0x23c1ee81370141 0x2027c0e30926 0xea40cb405581f6) (w 0x1cec386813b005a 0xb602a800b0eea 0x401684d30edd 0x1354399402d8efa))) (q (q (w 0xdbc42b4055899a 0x1661ec87c1023a 0x7a02ec0550001 0x14342a685630c4e) (w 0x1642db85af113a 0xf6455780e307d2 0x2ac27c401f8946 0x153409c81bf01f2)) (q (w 0x55c16b860f0a1a 0x7c55780590502 0x80c0718159005e 0x128c00787290e0a) (w 0x1c8c395872d0e6a 0x426a87270e3e 0x4269805d005a 0xbe26a8000803f))))) (q (q (q (q (w 0xb439382730e09 0x4269801f005e 0x1e2c2be8692803f 0x6842f8402f81c6) (w 0x38c04740598e36 0x1c3c042867a80bb 0x1334269805900ba 0x17600f802d0002)) (q (w 0x4b43c1804f0e1d 0x11dc02c805d0276 0x426984cd003e 0xbc38e404f805a) (w 0x4269801f009e 0x13342f8401f805a 0xbe0078796805b 0xf7c23882d301c1))) (q (q (w 0x1661e9814c809f 0xf1c05f81290035 0x135402a865b0cfa 0x7c00683d90002) (w 0x86430f88b68037 0x128c04040558406 0x55202ec83d04ae 0x1a4a00dc01f0036)) (q (w 0x1c7409e88fd021a 0xf6408d87ab005e 0x6c000827508ee 0x199a017c01f001a) (w 0x1334012400f801e 0x1b62668000804b 0x1ecc3d3803f0d21 0x9400d827500da)))) (q (q (q (w 0x1c6a012c001003e 0x4012806d899a 0x18a44268054804b 0xc1c41e80e501ce) (w 0x19ac339800f007e 0x7c00682750002 0x124410a400f84ae 0xac03a809100a2)) (q (w 0x6c000800f00ba 0x157a007c02f004a 0x3c38e803f8946 0x3e00d802f004a) (w 0x9f45498a1f0d01 0x1db4391870b07b2 0x423b8331001e 0x5ea007c01f001a))) (q (q (w 0x3c000801f09a6 0x3c0698030801f 0x83a00dc01f001a 0xae422c809311ce) (w 0x60c33e40258062 0x2423b833102aa 0x7c006801b0002 0xe4078402f801e)) (q (w 0x77450d87970e3a 0x42c083812901b2 0xd7413a847700ea 0x49c04e801b0002) (w 0x7c0068031074a 0x11438a4039801e 0x95c1d280390f56 0x7c006800f0062)))))))) (q (q (q (q (q (q (q (w 0x3400d8009005e 0x60c3444039803e 0x3c00d80090f42 0x1672022c01f001a) (w 0xfcc093813d0ffe 0xf6402781dd05ae 0x9d423b84a30286 0xc412b83a506ba)) (q (w 0x4004802f004a 0x3400780390036 0xe9411c4025803e 0x3c00d80090062) (w 0xe6017801f001a 0xf6446584ad0049 0x95c1d280450072 0xc400d8009005e))) (q (q (w 0x134c00f800d001e 0x135c39240018002 0x6e1d48212801f 0x227a00fc431156d) (w 0x66a012c00102e2 0x122017c0010186 0x71c00240398002 0x16000819b0546)) (q (w 0x11605d806903c1 0x9f40ae81350ea5 0x12601883a507b2 0x1563e488ed0845) (w 0x256c0fd83450825 0x188445e84b1156e 0x1542b8855b0b8a 0x96c3a9875707b6)))) (q (q (q (w 0x4ec4a0827d0496 0x15600084a302e2 0x17600088e90395 0x9400580031525) (w 0x87a034c00104d6 0x206000817100ea 0x21601286610ed2 0x196c33980490cb1)) (q (w 0x57a040c00d0102 0x1240c581290206 0x23e00083a507b2 0x136404283310101) (w 0x1a425783e50662 0x2c22581528103 0x943b187230ed6 0xc400540858662))) (q (q (w 0x1c6a042c085012b 0x20401280850a22 0x9424f876c810b 0x15204bc0250e46) (w 0x1561d282e70eea 0x2863be80a30d25 0x156198809700aa 0x200412281d1104d)) (q (w 0x128c1ec80e300ba 0xe940b887350e4a 0x25c02a80010e5a 0x91402e40558662) (w 0x1c3425183ff012f 0x12bc0a381710e3a 0x4ec00080250e16 0x9d419880550e0a))))) (q (q (q (q (w 0x250202ac0850102 0x172040c4a3012e 0x66a02ec00102e2 0x9ac0008171166a) (w 0xf9426c40858002 0x6404bc28d08ee 0x15404284af004a 0x64018800c8033)) (q (w 0x12bc04b8054810b 0x5c26c4085810a 0xf940008077004a 0x5e042805508ee) (w 0xb5c049836500f5 0x13a440d89c51146 0xf6409f86210c46 0xc41ae84a3156a))) (q (q (w 0x5c205800d0ce6 0x15400c808503fa 0x9428884d8802f 0xa3402a847707ca) (w 0x5e00080170312 0x943ae844b0ed9 0xe940404019802e 0x1de09d82e70016)) (q (w 0x38c1ae80230b81 0x940a9877d047a 0x1dc00081710276 0x400b81710032) (w 0x38c0e686888033 0x9400c87630ee6 0x1fc38e4019802e 0x1c4c02a870d012a)))) (q (q (q (w 0x5c01280190e16 0x1a040a880b48033 0x26240b8802f0eba 0x423b80250eda) (w 0x1aa011c0250e46 0x914341863d068e 0x128c392805d02ee 0x2541d2817100fe)) (q (w 0x206c07a402f8002 0x1a4c0bb80150c9a 0x5c400ac7350efa 0x640118095074a) (w 0x1ae0008055002e 0x262c12289790d11 0x1ac251802f00ba 0x8c0128095074a))) (q (q (w 0x8e00b80550032 0x1c4c02a802f0e39 0x8c00b80250e16 0x40cd40178032) (w 0x8e00081ae8033 0x312017c0010cad 0x406440558002 0x1de00080ca80d7)) (q (w 0x5a203dc00101a1 0x40e940818002 0x24e0008852810b 0x80204bc00110b9) (w 0x410540a58002 0x2ae00080dc8153 0x99a056c0010445 0x40c540b98002)))))) (q (q (q (q (q (w 0x3060008236817f 0x93a061c0010849 0x413540c58002 0x32e00080ce8193) (w 0x5c2067c001029d 0x40e040d18002 0x14e000805281a7 0x89206bc0010331)) (q (w 0x406d40dd8002 0x46000801081b7 0x2b8a070c0010715 0x40c940e58002) (w 0x1444cb817a8003 0x5c06b804502de 0x18c175404581a2 0x114269866481af))) (q (q (w 0x67400c4045802e 0x1a425780f181a2 0x1540824045808a 0xa7405480eb0176) (w 0x5c0ba875e80d3 0xcc439340a9804a 0x11400b876f0152 0x28c34740a989a6)) (q (w 0x1de416480250ed2 0x1c62022c0450152 0x5c022870f09a6 0x52c122805c808b) (w 0x1dbc3af86850766 0x103411e84a302f6 0x1eb200bc025002e 0x1762ee849913b2)))) (q (q (q (w 0x109c00c84cf0165 0x5c022847701a2 0x28e0988956802f 0x11dc012815301e1) (w 0xd200bc017008a 0x3ac03e8053058e 0x1a408380db0282 0x960658075019a)) (q (w 0xd606280ab0175 0x116035807b0175 0x23404480570105 0x2ec19e898e80af) (w 0x27402a80770dda 0x7d403781410202 0x1ae09480be80ab 0x1de1328079023d))) (q (q (w 0x186c2bc816b0e19 0x1a0c38083ad1196 0xcc43b787250016 0x2c009804080f3) (w 0x1dd43b887730e76 0x4e3b78079002e 0x10601784bf0109 0xe5421a80d90435)) (q (w 0x1a3c13e8135010a 0x1334398866f012e 0x1e600980950192 0x1ee399844b0f3d) (w 0x13343ce844b0e61 0x2a4c009807900f6 0x1b438c4079812a 0x30c327406d80f2))))) (q (q (q (q (w 0x28ac3274079875a 0x20f431087c9004a 0x9603c801307b2 0x914061806b07fd) (w 0x9432d80cb005e 0x1b425784d90026 0x9942388a8e804b 0xeb41ff80b5086a)) (q (w 0x242c33e83630fa2 0x38c13a84a307b2 0x5c29b87290e5a 0x94035c5370e56) (w 0x1982012c06d0026 0x12434040798092 0x12625183d90dee 0x12432d808f0e45))) (q (q (w 0x1ac00940498026 0x9603680250092 0x4c38283d9007d 0x96198806d004a) (w 0x38c42084810515 0x9400983d90276 0x32c020403f84fa 0x12600b86670083)) (q (w 0x1b4c035c0730bd9 0xb44020808b0c56 0x16f431185e50aca 0xf6421e846510ca) (w 0x1b613e80250026 0x1b603680410cd1 0x12403680410cb5 0xa417540498192)))) (q (q (q (w 0xb441fa80c1067a 0x2d451685c3072a 0x1194091890b0cfa 0x1ca43958407087a) (w 0xf6402480e3007e 0x12600b80250026 0x1962036c0170e21 0x45a020c0c90082)) (q (w 0x1ac087407b887a 0x10f42de87150c6a 0x1b403d82d108ca 0x242c382871307b2) (w 0x4c01280490082 0x1060128477015e 0x179402982bb0ac9 0x1d40be862300be))) (q (q (w 0xfc03c85db10ca 0x1d8439183d904fa 0x4c01280950ec6 0x25438580170082) (w 0x9423b80af0082 0x10626880c8807f 0xcf4348812f07e9 0x1ec03982d105d6)) (q (w 0x10453987950c96 0x170c268801707b2 0x10602080e30246 0x10602084d10f3d) (w 0x4c02084d10e35 0xd2020c03f004a 0x914168833d01ae 0x113421e8071145e))))))) (q (q (q (q (q (q (w 0xf6400081fd089e 0x1a1a024c0170946 0x1e3409185c30f0a 0x5c146804907b2) (w 0x13040db81ee80a7 0x28bc4ae860f068e 0x113421e81950246 0xf64345868900d7)) (q (w 0xf2c22782750946 0x128c1ec8053089e 0x14e146804901c6 0x1b422783cb0cf5) (w 0xa3402484a307b2 0x94009804100a6 0x2ad40fe4049807e 0x72414a860f0fca))) (q (q (w 0x12bc00e828d0002 0x1fc3c64053802e 0x1d8a036c0170ec2 0x9d40b0876500d6) (w 0x113c25183d901c6 0x1fc340406b80da 0x128c036844f0796 0x124020805307b2)) (q (w 0x1c4c0098025007e 0x124020805300d6 0x4c012803f051a 0x943c3802d004b) (w 0x24ac014821c805b 0x5fc1228647018a 0x17406a82dd02fa 0x1cfc0bd80e304fa)))) (q (q (q (w 0x1dfc21e84650f06 0x2404586850f02 0x5c0128013005a 0x943fa80250e1e) (w 0xf400f8234805b 0x5ec07185590fca 0x7e13e8013004a 0x3dc122809d005d)) (q (w 0x4c0bd80e30532 0x22c012872704fa 0x14342b780130012 0x943938781003e) (w 0x94387802d0946 0xe043ad40098662 0x11c03089951596 0xb4251887d0fca))) (q (q (w 0x1e0421e8465080e 0x5ec07180090efe 0xbe00b8013004a 0x8fc34283a10de1) (w 0x17cc14a89a901d2 0x654017860f0baa 0x90425187830e7e 0x1194203802d0026)) (q (w 0x943bf8781087a 0x9438780170012 0xa844f18a5c8013 0xd7401887830e7e) (w 0x1dfc004875f0026 0x29f2016c017004a 0xc4251835d14c6 0x5ec07180090ebe))))) (q (q (q (q (w 0x8ba017c013004a 0x824016817302fe 0x183c2d081b9005e 0x124c13e804f0ade) (w 0x101c1988727003e 0xd740bd80e30f02 0x1d7c01884a30efe 0x5c00980250012)) (q (w 0x128c11880250e1e 0x243af803106ba 0x4c012877f02f6 0x5140b64009802e) (w 0x22009c0cb0012 0x5c3c9801f89a6 0xb622c868c804b 0x5b2017c01f0ef1))) (q (q (w 0x1a201fc1450196 0x10c441a4041828a 0x15643f2803d046a 0x15140fc81f0807b) (w 0x25c43e9854b052e 0x183c2d085d51392 0x101c0ca803d0ade 0x128c13e80e3004a)) (q (w 0x124c1ee83df06ba 0x10a434c4047805e 0x158c06f40498856 0x2adc220862914ba) (w 0x183c4e4802d0092 0x9f40718407007a 0x124c1ae80250946 0x22016c047005e)))) (q (q (q (w 0x89c11d403d899e 0x9741b888d91282 0x128c3ce8751025a 0xbc071801f004a) (w 0x4c337868f04fa 0x7c004803d0132 0x7c164801f0e32 0x24020866e804b)) (q (w 0x1e8c3a8802d003e 0x943b480310f3a 0x7c38c802f003e 0x245a00fc01f0592) (w 0x1d8413e8acb0fce 0x7c38886870f1a 0x752012c0170946 0x20d446f82951536))) (q (q (w 0x15bc2b887e50f92 0xb600f844f0946 0x7ac125832703c9 0x6c456681a90386) (w 0x119421e84070a42 0x2c251844f0ee6 0x9f43ba8771003e 0x202005c70d002e)) (q (w 0x3a017c4e50a52 0xba005c0090016 0x258c343400f804e 0x5f4039806503c6) (w 0x38c04f82350c82 0x15e42b180130cce 0x133c04c8acb0c52 0x24388827d0f1a)))))) (q (q (q (q (q (w 0x4e00b800b003e 0x10642cd802709bd 0x175c1a4858101fa 0x18840f686ad0ac6) (w 0x2adc56681c30c52 0x128c00483e504fa 0x101c2328241089e 0x2c00f852105ae)) (q (w 0x1d41488214804f 0xb4401386590126 0xd9c13a801f0a42 0xf9401e85f10026) (w 0xfc334402f8012 0x10f401740318012 0xbe009801f0062 0x1a244d1812d09ed))) (q (q (w 0x9e21e80268063 0x2c13e80e30062 0x241f285f1089e 0xec0d44031803e) (w 0x1c4c2f085470a42 0xbc018891d0e2a 0x241f2803d0be2 0x4c13a800b003e)) (q (w 0xbe0c780088027 0x6ca013c027003d 0x51403780cf00b6 0xb405186430cd2) (w 0x1e643b186891346 0x7c004827d004e 0x1ada013c02f095e 0x178413f827903d6)))) (q (q (q (w 0x247429081a90a8e 0x9401387150e26 0x9d400f802f095e 0x5e433d40278026) (w 0x12bc01280310e16 0x9d40058027005e 0x3c1c840138026 0x3e00f84650d76)) (q (w 0x8ac43e849b0b19 0x11342f0860f0c2a 0x492012c9a90352 0x12c0c3800707c6) (w 0x18c0328831009a 0x1e004801f08ee 0x1c00c81e30939 0x1ca42278465006a))) (q (q (w 0x5c009802f003e 0x128c012800a800f 0x101c00f843d08ca 0x1942018216804b) (w 0x3c0f1800700c6 0x9141288265006a 0x10f433e8195004a 0x128c394872d089e)) (q (w 0x4c004801f005e 0x1e00484d7002e 0x4c00384d70e55 0x135c38240078012) (w 0x4c0048007001f 0x3740b780bc800f 0x241f2865b0022 0x7f40008025048a))))) (q (q (q (q (w 0x2426b8017005e 0x6dc0dd83908003 0x65422086f30172 0x101c012835d08ca) (w 0x1c8c395844f087a 0x128c00587290e5a 0x426b8017003e 0x1c007802f0012)) (q (w 0x31a000c0130012 0x1052003c3d705a6 0x16841dd8579050e 0x29c04d8077031a) (w 0x147c179854b0486 0x1641d2835d02b6 0x25f2004c13504ba 0x1540fa8359056e))) (q (q (w 0x168a005c0750282 0xe1c2d787c900ce 0x101c07382d70302 0x1cf2007c3a506ba) (w 0xd142e2830501ca 0x6c29484590f7a 0x96c158804310be 0x159a008c27b0276)) (q (w 0x1afa009c3d70682 0x15fc2b8893f0042 0x163c22d869703d2 0x4ec00880b110be) (w 0xc5420e401184f6 0x140c2eb80e500ae 0xd142e785c5060a 0x13f429484590f7a)))) (q (q (q (w 0xeec021885f0036 0x4ec12d828f0562 0x6f420e401f84f6 0x140401083e700ae) (w 0x15d449f86a90bae 0x7a42bf856f0ae2 0x163c27f845b0d2e 0x101c1d4801b10be)) (q (w 0x4ec009808704f6 0x23e434b401b81c6 0x6c0ad885f08b6 0x9ec0098011003e) (w 0x4ec0718407010e 0x97421d86a08023 0x166422d87ca8027 0x6e1d6825d016e))) (q (q (w 0xa7c20e81b50a81 0x186c30a85790bb2 0x11643e584bb0612 0x6e1d6825d0036) (w 0x6c0a486b1016d 0xdc4008801304f6 0x101c1d6800706c6 0x2b2008c25d01c6)) (q (w 0x4e00083670056 0x1c004800b0c99 0x2ec01b80078d26 0x1eac06e80d30ad2) (w 0x1e5c04a87a1080e 0x134c3c580130eda 0x1a004c0170002 0x91400784070f56))))))))) (q (q (q (q (w 0x1db43cb80950012 0x1e84269878b0026 0xca003c0170002 0x1d400380eb01da) (w 0x19cc38e8275001a 0x4c3b640078002 0x1362004c0010ce6 0xa34004800301c2)) (q (w 0x4003800d0ce6 0xe000867300ea 0x17c00c81870149 0x1ecc01c802903c2) (w 0x22c00840078002 0x9d4269878b0d26 0x1c743d087ab01de 0x1e5c01580070006))) (q (q (w 0x5c000876d0efa 0x7140d68ad28013 0x64028809109b2 0x12bc01c828d0052) (w 0x1db40158009000e 0x1c7400180a10002 0x439a80038002 0x8c0028044800f)) (q (w 0x4003876d0056 0x540b181aa800b 0x10f40aa801d15da 0x1aac1ae80030f42) (w 0x2543cb844f0efa 0x40038331000a 0x135c000878b002e 0xe)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h78 h79 h92 h100 h108 h116 h123 h124 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u124 (R u123 (R u121 Z3026 121) 123) 124)
  have u115 := (R u124 (R u123 (R u121 Z3027 121) 123) 124)
  have u107 := (R u124 (R u123 (R u121 Z3028 121) 123) 124)
  have u91 := (R u124 (R u123 (R u121 Z3029 121) 123) 124)
  have u128 := (R u124 (R (R (R (R Z3104 u92 92) u108 108) u116 116) u122 122) 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2722677 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1232,(R u128 Z2477 128),Z3835⟩,⟨(R (R Z321 u5 5) u15 15),Z1566,Z2869,(R Z3950 u78 78)⟩,⟨(R Z612 u92 92),(R u101 Z1896 101),Z3395,Z4048⟩,⟨Z956,Z2181,Z3637,(R Z4134 u115 115)⟩⟩,⟨⟨(R u1 Z39 1),Z1331,(R (R (R Z2588 u113 113) u116 116) u122 122),Z3882⟩,⟨Z462,Z1646,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3987⟩,⟨(R u79 Z772 79),(R u101 Z1937 101),Z3456,Z4066⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2339,Z3707,(R (R Z4153 u115 115) u127 127)⟩⟩,⟨⟨(R u1 Z103 1),Z1470,(R u37 (R u21 Z2710 21) 37),Z3910⟩,⟨Z481,(R u100 Z1749 100),(R (R Z3209 u122 122) u125 125),Z4009⟩,⟨(R u79 Z808 79),Z2020,Z3545,Z4086⟩,⟨(R u21 Z1085 21),Z2356,Z3757,(R u21 Z1085 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1518,Z2796,Z3929⟩,⟨Z521,(R u100 Z1848 100),Z3321,(R Z4029 u20 20)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u57 Z2074 57),Z3578,Z4116⟩,⟨(R u85 Z1156 85),(R Z2406 u15 15),Z3784,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u57 Z1248 57),Z2511,Z3861⟩,⟨Z377,(R u79 Z1587 79),(R Z2884 u64 64),(R (R Z3954 u78 78) u115 115)⟩,⟨(R (R Z616 u92 92) u108 108),(R u37 Z1906 37),Z3417,(R Z4052 u91 91)⟩,⟨(R (R Z988 u91 91) u115 115),(R (R Z2195 u44 44) u59 59),Z3651,Z4139⟩⟩,⟨⟨(R u65 Z63 65),(R (R (R Z1338 u89 89) u92 92) u122 122),Z2600,Z3886⟩,⟨Z469,(R Z1653 u92 92),(R u57 Z3117 57),Z3995⟩,⟨Z777,(R u37 Z1960 37),Z3488,Z4071⟩,⟨(R u85 Z1064 85),Z2343,Z3713,Z4159⟩⟩,⟨⟨(R u65 Z118 65),Z1503,(R u101 (R u85 Z2736 85) 101),Z3914⟩,⟨Z495,(R u100 Z1754 100),(R (R Z3234 u59 59) u64 64),(R Z4015 u127 127)⟩,⟨(R u79 Z812 79),(R Z2033 u36 36),Z3557,(R Z4090 u115 115)⟩,⟨(R u85 Z1106 85),Z2372,Z3761,(R u85 Z1106 85)⟩⟩,⟨⟨Z181,Z1524,Z2813,(R Z3933 u115 115)⟩,⟨(R Z534 u15 15),(R (R (R u100 Z1868 100) u108 108) u116 116),Z3327,(R Z4034 u91 91)⟩,⟨(R Z904 u20 20),Z2122,Z3602,Z4120⟩,⟨Z1196,Z2439,Z3791,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1293,Z2553,Z3874⟩,⟨Z404,Z1609,(R u128 Z2905 128),(R Z3959 u78 78)⟩,⟨(R (R Z644 u5 5) u15 15),(R u37 Z1910 37),Z3434,(R Z4057 u91 91)⟩,⟨(R Z1036 u92 92),(R u37 Z2287 37),Z3666,Z4143⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1364 u28 28) u59 59),Z2613,(R Z3900 u20 20)⟩,⟨Z473,(R u37 (R u1 Z1678 1) 37),Z3166,Z3999⟩,⟨Z791,(R u37 Z1972 37),Z3505,Z4075⟩,⟨(R u85 Z1073 85),Z2347,Z3719,(R Z4164 u127 127)⟩⟩,⟨⟨(R u65 Z130 65),Z1510,Z2765,Z3920⟩,⟨Z505,Z1765,(R u128 (R u124 Z3303 124) 128),(R Z4019 u20 20)⟩,⟨Z822,(R u100 Z2048 100),Z3566,Z4095⟩,⟨Z1129,Z2382,Z3773,Z1129⟩⟩,⟨⟨(R u100 Z185 100),Z1544,Z2823,Z3938⟩,⟨Z566,(R u37 Z1875 37),Z3337,Z4039⟩,⟨Z924,(R (R Z2141 u44 44) u58 58),Z3615,(R Z4125 u107 107)⟩,⟨(R Z1205 u20 20),(R (R Z2458 u44 44) u64 64),Z3825,(R Z1205 u20 20)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z1311 u28 28) u58 58),(R Z2563 u58 58),Z3878⟩,⟨(R u65 Z434 65),(R (R Z1629 u28 28) u64 64),(R u57 Z2925 57),Z3983⟩,⟨Z687,(R u101 Z1932 101),Z3443,(R Z4061 u91 91)⟩,⟨(R (R Z1041 u92 92) u116 116),Z2332,Z3689,(R Z4148 u115 115)⟩⟩,⟨⟨(R u1 Z90 1),(R u21 Z1449 21),(R Z2619 u59 59),Z3905⟩,⟨Z477,Z1729,(R Z3183 u58 58),(R Z4003 u115 115)⟩,⟨Z795,(R u101 Z1995 101),Z3521,Z4082⟩,⟨(R u21 Z1080 21),Z2352,Z3743,(R u21 Z1080 21)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1514,Z2770,(R Z3924 u91 91)⟩,⟨Z512,(R Z1787 u36 36),(R u128 (R Z3314 u127 127) 128),(R (R Z4024 u20 20) u107 107)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z2056 100),Z3572,(R Z4101 u127 127)⟩,⟨(R u21 Z1140 21),Z2388,Z3778,(R u21 Z1140 21)⟩⟩,⟨⟨Z261,Z1557,Z2860,(R Z3944 u78 78)⟩,⟨(R (R Z589 u28 28) u44 44),(R u101 Z1891 101),Z3353,(R Z4043 u115 115)⟩,⟨Z932,(R (R (R Z2164 u105 105) u108 108) u122 122),Z3619,(R Z4129 u107 107)⟩,⟨Z1221,(R u128 Z2464 128),Z3829,Z1221⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u57 Z1239 57),(R u128 Z2481 128),Z3837⟩,⟨(R (R Z326 u5 5) u15 15),Z1571,Z2871,(R (R Z3951 u78 78) u107 107)⟩,⟨(R Z613 u108 108),(R u101 Z1898 101),Z3399,(R Z4049 u127 127)⟩,⟨(R Z957 u20 20),(R (R Z2191 u44 44) u59 59),Z3644,Z4135⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1335 u89 89) u92 92),(R (R (R Z2589 u113 113) u116 116) u122 122),Z3883⟩,⟨Z463,(R u128 Z1647 128),(R u57 Z3106 57),Z3988⟩,⟨(R u79 Z773 79),(R u101 Z1939 101),Z3458,Z4068⟩,⟨(R u85 Z1060 85),Z2340,Z3708,Z4154⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1487 85),(R u37 (R u21 Z2716 21) 37),(R Z3911 u115 115)⟩,⟨Z484,(R u100 Z1750 100),Z3227,Z4010⟩,⟨(R u79 Z809 79),Z2025,Z3546,Z4087⟩,⟨(R u85 Z1103 85),Z2361,Z3758,(R u85 Z1103 85)⟩⟩,⟨⟨(R u100 Z177 100),Z1519,Z2803,(R Z3930 u107 107)⟩,⟨Z522,(R (R (R u100 Z1865 100) u108 108) u116 116),Z3322,(R Z4030 u20 20)⟩,⟨Z883,(R u57 Z2076 57),Z3579,(R Z4117 u115 115)⟩,⟨Z1182,(R u79 Z2412 79),Z3786,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u57 Z1251 57),Z2541,Z3866⟩,⟨Z378,(R (R Z1601 u91 91) u127 127),(R Z2885 u64 64),(R Z3955 u78 78)⟩,⟨(R (R Z617 u92 92) u108 108),(R u37 Z1907 37),Z3424,(R Z4054 u91 91)⟩,⟨Z1016,(R Z2196 u59 59),Z3661,(R Z4140 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),Z1352,Z2601,Z3895⟩,⟨Z470,(R u37 (R u1 Z1666 1) 37),(R u57 Z3118 57),Z3996⟩,⟨Z788,(R u37 Z1961 37),Z3491,(R Z4072 u115 115)⟩,⟨(R u85 Z1065 85),Z2344,Z3715,(R Z4160 u127 127)⟩⟩,⟨⟨(R u65 Z126 65),Z1504,(R u101 (R u85 Z2742 85) 101),Z3916⟩,⟨Z499,Z1755,(R (R Z3236 u59 59) u64 64),(R Z4016 u127 127)⟩,⟨(R u79 Z813 79),(R Z2034 u36 36),Z3560,Z4092⟩,⟨(R u85 Z1107 85),(R Z2378 u78 78),Z3762,(R u85 Z1107 85)⟩⟩,⟨⟨(R u100 Z182 100),Z1527,Z2814,Z3934⟩,⟨(R u79 Z539 79),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3328,Z4035⟩,⟨(R Z906 u20 20),Z2135,Z3610,Z4122⟩,⟨Z1197,Z2444,Z3792,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1294,Z2557,Z3875⟩,⟨Z406,Z1620,(R Z2908 u116 116),(R (R Z3960 u78 78) u127 127)⟩,⟨(R (R Z669 u69 69) u78 78),(R u37 Z1911 37),Z3437,(R (R Z4058 u91 91) u115 115)⟩,⟨(R (R Z1037 u92 92) u116 116),(R u37 Z2296 37),Z3668,Z4144⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1365 u28 28) u59 59),(R Z2615 u59 59),Z3901⟩,⟨Z474,(R u101 (R u65 Z1692 65) 101),(R (R Z3179 u58 58) u64 64),Z4000⟩,⟨Z792,(R u37 Z1973 37),Z3506,Z4077⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2348,Z3721,(R Z4167 u127 127)⟩⟩,⟨⟨Z139,Z1511,Z2766,Z3921⟩,⟨(R Z506 u78 78),Z1782,(R u128 (R u124 Z3307 124) 128),(R Z4020 u20 20)⟩,⟨(R Z829 u78 78),(R u100 Z2049 100),Z3568,Z4096⟩,⟨(R u21 Z1130 21),Z2383,Z3774,(R u21 Z1130 21)⟩⟩,⟨⟨(R u100 Z186 100),(R Z1550 u78 78),Z2824,(R Z3939 u127 127)⟩,⟨(R Z586 u28 28),(R u37 (R Z1888 u5 5) 37),Z3339,(R Z4040 u107 107)⟩,⟨Z925,(R Z2142 u58 58),Z3616,(R (R Z4126 u107 107) u115 115)⟩,⟨Z1213,(R Z2459 u64 64),Z3826,Z1213⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1312 u28 28) u58 58),(R Z2565 u58 58),Z3879⟩,⟨(R u65 Z437 65),(R Z1630 u64 64),(R u57 Z2926 57),Z3984⟩,⟨Z693,(R u101 Z1933 101),Z3447,(R Z4063 u91 91)⟩,⟨(R u21 Z1044 21),Z2333,Z3690,(R Z4149 u115 115)⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1452 21),(R Z2620 u59 59),Z3907⟩,⟨Z478,Z1732,(R (R Z3184 u58 58) u64 64),(R Z4004 u115 115)⟩,⟨Z796,(R u101 Z1997 101),Z3522,(R Z4083 u107 107)⟩,⟨(R u21 Z1081 21),Z2353,Z3746,(R u21 Z1081 21)⟩⟩,⟨⟨Z172,Z1515,Z2771,Z3925⟩,⟨Z515,(R Z1788 u36 36),Z3317,(R Z4025 u20 20)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2061,Z3574,(R Z4102 u127 127)⟩,⟨(R u21 Z1142 21),Z2390,Z3780,(R u21 Z1142 21)⟩⟩,⟨⟨Z262,Z1558,Z2862,(R (R Z3945 u78 78) u91 91)⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1892 101),Z3384,Z4044⟩,⟨Z934,(R (R (R Z2166 u105 105) u108 108) u122 122),Z3620,(R Z4131 u107 107)⟩,⟨Z1225,(R u128 Z2469 128),Z3830,Z1225⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z1242 57),(R Z2483 u108 108),Z3841⟩,⟨(R u79 Z331 79),(R Z1577 u15 15),(R Z2880 u64 64),(R Z3952 u78 78)⟩,⟨(R (R Z614 u92 92) u108 108),(R u101 Z1901 101),Z3403,(R Z4050 u91 91)⟩,⟨(R Z959 u20 20),(R (R Z2193 u44 44) u59 59),Z3645,Z4136⟩⟩,⟨⟨(R u1 Z44 1),(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R Z2590 u113 113) u116 116),Z3884⟩,⟨Z465,(R u128 Z1648 128),(R u57 Z3111 57),Z3990⟩,⟨(R u79 Z775 79),Z1958,Z3470,(R Z4069 u107 107)⟩,⟨(R u85 Z1061 85),Z2341,Z3710,Z4155⟩⟩,⟨⟨(R u65 Z116 65),Z1500,(R u37 (R u21 Z2719 21) 37),Z3912⟩,⟨Z488,(R u100 Z1752 100),(R (R Z3232 u59 59) u64 64),Z4013⟩,⟨(R u79 Z810 79),Z2026,Z3550,Z4088⟩,⟨(R u85 Z1104 85),Z2366,Z3759,(R u85 Z1104 85)⟩⟩,⟨⟨Z178,Z1520,Z2811,Z3931⟩,⟨Z528,(R (R u100 Z1866 100) u108 108),Z3323,(R Z4032 u20 20)⟩,⟨Z901,(R u57 Z2080 57),Z3591,Z4118⟩,⟨Z1190,Z2435,Z3787,Z1190⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1256,Z2547,Z3868⟩,⟨Z379,Z1606,(R u128 Z2899 128),(R Z3956 u78 78)⟩,⟨(R (R Z640 u5 5) u15 15),(R u37 Z1908 37),Z3432,(R (R Z4055 u91 91) u107 107)⟩,⟨Z1018,(R u37 Z2278 37),Z3663,(R Z4141 u115 115)⟩⟩,⟨⟨(R u65 Z65 65),Z1358,Z2604,(R Z3896 u78 78)⟩,⟨Z471,(R u37 (R u1 Z1672 1) 37),(R u57 Z3124 57),(R Z3997 u107 107)⟩,⟨Z789,(R u37 Z1969 37),Z3500,Z4073⟩,⟨(R u85 Z1066 85),Z2345,Z3716,(R Z4161 u127 127)⟩⟩,⟨⟨(R u65 Z128 65),Z1506,Z2753,(R Z3917 u127 127)⟩,⟨Z500,Z1758,(R u128 (R u124 Z3301 124) 128),(R Z4017 u20 20)⟩,⟨Z820,(R u100 Z2042 100),Z3563,Z4093⟩,⟨(R u85 Z1109 85),(R Z2379 u78 78),Z3763,(R u85 Z1109 85)⟩⟩,⟨⟨(R u100 Z183 100),Z1533,Z2815,Z3935⟩,⟨(R u79 Z543 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3331,Z4036⟩,⟨Z920,(R (R Z2138 u44 44) u58 58),Z3613,(R Z4123 u127 127)⟩,⟨Z1202,Z2450,Z3816,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1296,Z2560,Z3876⟩,⟨(R u1 Z408 1),(R Z1627 u28 28),(R u57 Z2923 57),(R Z3981 u20 20)⟩,⟨Z683,(R u37 Z1912 37),Z3439,(R Z4059 u91 91)⟩,⟨(R (R Z1039 u92 92) u116 116),Z2329,Z3670,Z4146⟩⟩,⟨⟨Z87,(R (R Z1366 u28 28) u59 59),(R Z2616 u59 59),(R Z3902 u91 91)⟩,⟨Z475,(R u101 (R u65 Z1698 65) 101),(R (R Z3180 u58 58) u64 64),Z4001⟩,⟨Z793,Z1983,Z3517,(R Z4078 u127 127)⟩,⟨(R u21 Z1077 21),Z2349,Z3722,(R u21 Z1077 21)⟩⟩,⟨⟨Z141,Z1512,Z2767,(R Z3922 u20 20)⟩,⟨(R Z507 u78 78),Z1783,(R u128 (R u124 Z3308 124) 128),(R Z4021 u20 20)⟩,⟨Z830,(R u100 Z2054 100),Z3569,Z4099⟩,⟨(R u21 Z1131 21),Z2385,Z3775,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z187 100),Z1553,Z2829,(R Z3941 u78 78)⟩,⟨(R Z587 u44 44),(R u101 Z1889 101),Z3341,Z4041⟩,⟨Z929,(R (R Z2143 u44 44) u58 58),Z3617,(R Z4127 u107 107)⟩,⟨Z1215,(R (R Z2460 u44 44) u64 64),Z3827,Z1215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1313 u58 58),(R Z2566 u58 58),Z3880⟩,⟨Z459,(R (R Z1631 u28 28) u64 64),(R u57 Z2927 57),(R Z3985 u91 91)⟩,⟨Z694,(R u101 Z1934 101),Z3452,(R (R Z4064 u91 91) u127 127)⟩,⟨(R u21 Z1050 21),Z2335,Z3691,(R Z4150 u115 115)⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1458 21),Z2648,(R Z3908 u107 107)⟩,⟨Z479,(R Z1734 u36 36),(R u128 Z3199 128),Z4007⟩,⟨Z797,Z2011,Z3524,(R Z4084 u107 107)⟩,⟨(R u21 Z1082 21),Z2354,Z3752,(R u21 Z1082 21)⟩⟩,⟨⟨Z173,Z1516,Z2776,Z3926⟩,⟨Z516,(R u100 Z1798 100),Z3318,(R Z4026 u20 20)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u57 Z2067 57),Z3575,(R Z4114 u107 107)⟩,⟨(R u21 Z1143 21),Z2394,Z3782,(R u21 Z1143 21)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z1560,Z2863,(R Z3946 u78 78)⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1894 101),Z3388,Z4045⟩,⟨Z936,(R (R (R Z2167 u105 105) u108 108) u122 122),Z3632,(R (R Z4132 u107 107) u127 127)⟩,⟨Z1226,(R u128 Z2471 128),Z3832,Z1226⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z1245 57),(R u57 Z2490 57),Z3854⟩,⟨Z372,(R u79 Z1582 79),(R Z2881 u64 64),(R Z3953 u78 78)⟩,⟨(R (R Z615 u92 92) u108 108),(R u101 (R Z1904 u69 69) 101),Z3412,(R Z4051 u91 91)⟩,⟨Z968,(R (R Z2194 u44 44) u59 59),Z3649,Z4137⟩⟩,⟨⟨(R u1 Z45 1),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z2591 u113 113) u116 116) u122 122),Z3885⟩,⟨Z466,(R u128 Z1652 128),(R u57 Z3112 57),Z3992⟩,⟨(R u79 Z776 79),(R u37 Z1959 37),Z3473,Z4070⟩,⟨(R u85 Z1062 85),Z2342,Z3712,Z4158⟩⟩,⟨⟨(R u65 Z117 65),Z1501,(R u37 (R u21 Z2720 21) 37),Z3913⟩,⟨Z489,(R u100 Z1753 100),(R (R Z3233 u59 59) u64 64),Z4014⟩,⟨(R u79 Z811 79),Z2031,Z3551,(R Z4089 u115 115)⟩,⟨(R u85 Z1105 85),Z2367,Z3760,(R u85 Z1105 85)⟩⟩,⟨⟨Z179,Z1521,Z2812,Z3932⟩,⟨Z532,(R (R u100 Z1867 100) u116 116),Z3325,(R (R Z4033 u20 20) u127 127)⟩,⟨Z903,Z2117,Z3598,Z4119⟩,⟨Z1191,Z2437,Z3789,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1288,Z2548,Z3873⟩,⟨Z401,Z1608,(R u128 Z2900 128),(R Z3957 u78 78)⟩,⟨(R (R Z642 u5 5) u15 15),(R u37 Z1909 37),Z3433,(R Z4056 u91 91)⟩,⟨Z1027,(R u37 Z2281 37),Z3665,Z4142⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1363 u28 28) u59 59),Z2607,Z3899⟩,⟨Z472,(R u37 (R u1 Z1677 1) 37),Z3158,(R Z3998 u107 107)⟩,⟨Z790,(R u37 Z1970 37),Z3501,Z4074⟩,⟨(R u85 Z1068 85),Z2346,Z3718,Z4163⟩⟩,⟨⟨(R u65 Z129 65),Z1507,Z2764,(R Z3918 u78 78)⟩,⟨Z501,Z1763,(R u128 (R u124 Z3302 124) 128),(R (R Z4018 u20 20) u91 91)⟩,⟨Z821,(R u100 Z2043 100),Z3564,Z4094⟩,⟨(R u85 Z1111 85),(R Z2381 u78 78),Z3764,(R u85 Z1111 85)⟩⟩,⟨⟨Z184,Z1539,Z2816,Z3936⟩,⟨Z565,(R u37 Z1873 37),Z3333,Z4037⟩,⟨Z923,(R (R Z2140 u44 44) u58 58),Z3614,(R Z4124 u107 107)⟩,⟨(R Z1203 u20 20),(R (R Z2456 u44 44) u64 64),Z3823,(R Z1203 u20 20)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1310 u28 28) u58 58),(R Z2562 u58 58),Z3877⟩,⟨Z429,(R (R Z1628 u28 28) u64 64),(R u57 Z2924 57),(R Z3982 u20 20)⟩,⟨Z684,(R u37 Z1913 37),Z3441,(R Z4060 u91 91)⟩,⟨(R (R Z1040 u92 92) u116 116),Z2330,Z3684,(R Z4147 u127 127)⟩⟩,⟨⟨Z88,(R Z1367 u59 59),(R Z2618 u59 59),Z3903⟩,⟨Z476,Z1712,(R (R Z3181 u58 58) u64 64),Z4002⟩,⟨Z794,(R u101 Z1985 101),Z3519,Z4081⟩,⟨(R u21 Z1078 21),Z2350,Z3724,(R u21 Z1078 21)⟩⟩,⟨⟨Z146,Z1513,Z2768,Z3923⟩,⟨(R Z510 u78 78),Z1785,(R u128 (R u124 Z3309 124) 128),(R Z4023 u20 20)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z2055 100),Z3570,Z4100⟩,⟨(R u21 Z1133 21),Z2387,Z3776,(R u21 Z1133 21)⟩⟩,⟨⟨Z258,Z1554,Z2859,(R (R Z3943 u20 20) u78 78)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1890 101),Z3352,Z4042⟩,⟨Z930,Z2161,Z3618,(R Z4128 u107 107)⟩,⟨Z1219,(R (R Z2461 u44 44) u64 64),Z3828,Z1219⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1314 u28 28) u58 58),(R Z2567 u58 58),Z3881⟩,⟨Z460,(R (R Z1632 u28 28) u64 64),(R u57 Z2928 57),(R Z3986 u91 91)⟩,⟨Z697,(R u101 Z1936 101),Z3454,Z4065⟩,⟨(R u21 Z1052 21),Z2336,Z3696,(R Z4152 u115 115)⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1467 21),Z2700,Z3909⟩,⟨Z480,(R Z1735 u36 36),(R u128 Z3200 128),Z4008⟩,⟨(R Z798 u15 15),Z2019,Z3525,Z4085⟩,⟨(R u21 Z1083 21),Z2355,Z3756,(R u21 Z1083 21)⟩⟩,⟨⟨Z175,Z1517,Z2790,Z3927⟩,⟨Z520,(R (R Z1817 u107 107) u115 115),Z3319,(R (R Z4027 u20 20) u115 115)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u57 Z2070 57),Z3577,Z4115⟩,⟨(R u21 Z1144 21),Z2399,Z3783,(R u21 Z1144 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1562,Z2865,(R Z3947 u78 78)⟩,⟨Z593,(R u101 Z1895 101),Z3390,Z4046⟩,⟨Z954,(R (R Z2169 u108 108) u122 122),Z3635,Z4133⟩,⟨Z1227,(R u128 Z2475 128),Z3833,Z1227⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
