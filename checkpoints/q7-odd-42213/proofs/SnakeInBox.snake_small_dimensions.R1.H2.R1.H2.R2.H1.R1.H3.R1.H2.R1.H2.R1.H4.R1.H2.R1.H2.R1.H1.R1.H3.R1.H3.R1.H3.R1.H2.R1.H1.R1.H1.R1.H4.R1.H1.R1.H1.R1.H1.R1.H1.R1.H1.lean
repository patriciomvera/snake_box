import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2363801 : Store4 := (node (node (node (node (node (lf 141838207991812) (lf 140200686117039) (lf 3277079) (lf 141838207991812)) (node (lf 47830433718291) (lf 14698586323) (lf 3506553) (lf 47830433718291)) (node (lf 12282290311) (lf 194620404039779) (lf 1867876) (lf 12282290311)) (node (lf 103915996881045) (lf 2056419) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 1543577607) (lf 12953567408) (lf 3359031) (lf 1543577607)) (node (lf 7896026205551422750854) (lf 1540278906820018198) (lf 105563317338136) (lf 7896026205551422750854)) (node (lf 1532079) (lf 9076870068535266394310) (lf 1532079) (lf 1532079)) (node (lf 4228358203) (lf 25233924200) (lf 4228358203) (lf 4228358203))) (node (node (lf 918828891648401540) (lf 745549) (lf 3293515) (lf 918828891648401540)) (node (lf 981886983952621714) (lf 6376087635) (lf 136349911810076) (lf 981886983952621714)) (node (lf 12819226767) (lf 15906676909) (lf 12819226767) (lf 12819226767)) (node (lf 68723570810909) (lf 16980590828) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 46732801155093) (lf 14966989007) (lf 3211615) (lf 46732801155093)) (node (lf 35736342732825) (lf 14967070935) (lf 139650057355316) (lf 35736342732825)) (node (lf 12953460881) (lf 16040960209) (lf 12953460881) (lf 12953460881)) (node (lf 7084401006900703232156) (lf 8389599297) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 9798992004) (lf 140200551833775) (lf 3522841) (lf 9798992004)) (node (lf 47832447000599) (lf 51132995625029) (lf 3309947) (lf 47832447000599)) (node (lf 11879620745) (lf 13134568226422340206660) (lf 2080894) (lf 11879620745)) (node (lf 103366241058964) (lf 1859763) (lf 103366241058964) (lf 103366241058964))) (node (node (lf 10134560903) (lf 55531042021381) (lf 3277117) (lf 10134560903)) (node (lf 1261025489527685128) (lf 9076798002144061571222) (lf 125354526933016) (lf 1261025489527685128)) (node (lf 11879686309) (lf 1908841) (lf 11879686309) (lf 11879686309)) (node (lf 8254906427) (lf 8523849851) (lf 8254906427) (lf 8254906427))) (node (node (lf 783713206245908614) (lf 14631420108) (lf 3391829) (lf 783713206245908614)) (node (lf 103364630364300) (lf 51133398294557) (lf 105563719991326) (lf 103364630364300)) (node (lf 35737416605713) (lf 139104127590573) (lf 35737416605713) (lf 35737416605713)) (node (lf 139101174472891) (lf 2089087) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 99516071190675) (lf 16040845519) (lf 3162467) (lf 99516071190675)) (node (lf 1315106069726666756) (lf 17114587351) (lf 117659958689846) (lf 1315106069726666756)) (node (lf 3959873587) (lf 130857723297968) (lf 3959873587) (lf 3959873587)) (node (lf 35738356211743) (lf 3227907) (lf 35738356211743) (lf 35738356211743)))) (node (node (node (lf 4630683653) (lf 9371806279240076607646) (lf 3211559) (lf 4630683653)) (node (lf 47832447049751) (lf 1531270608053633044) (lf 3383707) (lf 47832447049751)) (node (lf 127555161342116) (lf 1062977070778040484) (lf 136353804124246) (lf 127555161342116)) (node (lf 1396146124410372118) (lf 16712130775) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 13356032135) (lf 125358017388676) (lf 3178821) (lf 13356032135)) (node (lf 118757524684948) (lf 16711885015) (lf 139648178307096) (lf 118757524684948)) (node (lf 15906218125) (lf 16712016103) (lf 15906218125) (lf 15906218125)) (node (lf 1548349) (lf 16980598971) (lf 1548349) (lf 1548349))) (node (node (lf 936845489248256136) (lf 14027432133) (lf 3539285) (lf 936845489248256136)) (node (lf 86440483642843358226989070) (lf 12839492372788972978204) (lf 126454441230366) (lf 86440483642843358226989070)) (node (lf 12953460911) (lf 16040911055) (lf 12953460911) (lf 12953460911)) (node (lf 106115557138589) (lf 1148555360443678910) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 99516071190661) (lf 1712335) (lf 3285391) (lf 99516071190661)) (node (lf 15369281669) (lf 17114587295) (lf 138550679928886) (lf 15369281669)) (node (lf 12550856883) (lf 811091) (lf 12550856883) (lf 12550856883)) (node (lf 69823216672799) (lf 3326211) (lf 69823216672799) (lf 69823216672799)))) (node (node (node (lf 13221568645) (lf 106115624304816) (lf 3375413) (lf 13221568645)) (node (lf 100615985504407) (lf 117112082825364) (lf 85772107743256) (lf 100615985504407)) (node (lf 483375) (lf 56631493189671) (lf 138555109113976) (lf 483375)) (node (lf 1107989974220161174) (lf 17114783927) (lf 1107989974220161174) (lf 1107989974220161174))) (node (node (lf 10268778631) (lf 117661570228358) (lf 3227975) (lf 10268778631)) (node (lf 10404369013426501156891) (lf 16711884953) (lf 1277980) (lf 10404369013426501156891)) (node (lf 16040468655) (lf 2040041) (lf 16040468655) (lf 16040468655)) (node (lf 35738221977629) (lf 68727731888189) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 29138736029715) (lf 1695823) (lf 3539287) (lf 29138736029715)) (node (lf 18144022470681) (lf 69825364418639) (lf 100067638165556) (lf 18144022470681)) (node (lf 12953460909) (lf 16040714415) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472861) (lf 9408965512754617893054) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 7822122132367603810436) (lf 5839167571) (lf 3252619) (lf 7822122132367603810436)) (node (lf 1324114368627269638) (lf 14899937488) (lf 138551351017536) (lf 1324114368627269638)) (node (lf 1387141674136125476) (lf 2056439) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 106115691372719) (lf 3383707) (lf 106115691372719) (lf 106115691372719))))) (node (node (node (node (lf 1106053) (lf 140200686117023) (lf 3375385) (lf 1106053)) (node (lf 30238650343447) (lf 14295916691) (lf 3539321) (lf 30238650343447)) (node (lf 15503646887) (lf 15504023779) (lf 1884262) (lf 15503646887)) (node (lf 103366241173668) (lf 2056403) (lf 103366241173668) (lf 103366241173668))) (node (node (lf 4764803079) (lf 12953551024) (lf 3408183) (lf 4764803079)) (node (lf 1253401) (lf 122609976533143) (lf 1245208) (lf 1253401)) (node (lf 12483674284) (lf 9076870068535266394278) (lf 12483674284) (lf 12483674284)) (node (lf 4094124083) (lf 16712122600) (lf 4094124083) (lf 4094124083))) (node (node (lf 25840603766799) (lf 745551) (lf 3342667) (lf 25840603766799)) (node (lf 1286173) (lf 8255168603) (lf 138548935098396) (lf 1286173)) (node (lf 16040583343) (lf 16980484301) (lf 16040583343) (lf 16040583343)) (node (lf 95509714830349899919622172) (lf 139105000063164) (lf 95509714830349899919622172) (lf 95509714830349899919622172))) (node (node (lf 46732801187861) (lf 16040730831) (lf 3318163) (lf 46732801187861)) (node (lf 35736342700049) (lf 17114587355) (lf 105565330604086) (lf 35736342700049)) (node (lf 1466419) (lf 16040960177) (lf 1466419) (lf 1466419)) (node (lf 9298023808194401697964) (lf 3162371) (lf 9298023808194401697964) (lf 9298023808194401697964)))) (node (node (node (lf 2483101701) (lf 140200551833759) (lf 3326235) (lf 2483101701)) (node (lf 47830836371475) (lf 51132995510293) (lf 3342715) (lf 47830836371475)) (node (lf 15637717129) (lf 13134550210374361710628) (lf 117661971955796) (lf 15637717129)) (node (lf 1499191) (lf 1126035161941164210) (lf 1499191) (lf 1499191))) (node (node (lf 13355786375) (lf 1459221259950268420) (lf 3350935) (lf 13355786375)) (node (lf 1261025489527668744) (lf 9076770979996205891734) (lf 126454038577176) (lf 1261025489527668744)) (node (lf 15906250925) (lf 66527500755045) (lf 15906250925) (lf 15906250925)) (node (lf 12819341499) (lf 13946306041455445753914) (lf 12819341499) (lf 12819341499))) (node (node (lf 927837190414786694) (lf 6241755205) (lf 3424597) (lf 927837190414786694)) (node (lf 846763051944411276) (lf 68725718556749) (lf 1294366) (lf 846763051944411276)) (node (lf 12953460911) (lf 1135037413527748780) (lf 12953460911) (lf 12953460911)) (node (lf 139100906021045) (lf 69827243532351) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 117110136283283) (lf 16040714383) (lf 3391845) (lf 117110136283283)) (node (lf 12148121765) (lf 14967038111) (lf 125356540198966) (lf 12148121765)) (node (lf 3691405331) (lf 130857723101360) (lf 3691405331) (lf 3691405331)) (node (lf 69823350956087) (lf 3252619) (lf 69823350956087) (lf 69823350956087)))) (node (node (node (lf 4630814725) (lf 1581121) (lf 3309863) (lf 4630814725)) (node (lf 47832446984199) (lf 1531274456545656852) (lf 3506559) (lf 47832446984199)) (node (lf 1044931881714614408) (lf 1044961022799544484) (lf 139652339056726) (lf 1044931881714614408)) (node (lf 1396149973036613654) (lf 16712130743) (lf 1396149973036613654) (lf 1396149973036613654))) (node (node (lf 1122313) (lf 56630687948871) (lf 3227973) (lf 1122313)) (node (lf 118757524684936) (lf 14564384921) (lf 98966515908636) (lf 118757524684936)) (node (lf 4228243495) (lf 1908967) (lf 4228243495) (lf 4228243495)) (node (lf 33539064504349) (lf 17114816731) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 82814444134824463330082835) (lf 15906513101) (lf 3359063) (lf 82814444134824463330082835)) (node (lf 86441664369572614550798358) (lf 1826911) (lf 136350046027806) (lf 86441664369572614550798358)) (node (lf 12953460909) (lf 16040911023) (lf 12953460909) (lf 12953460909)) (node (lf 139101174472885) (lf 1148555360443547838) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 117110136316053) (lf 14027448465) (lf 3482023) (lf 117110136316053)) (node (lf 1026919682631049348) (lf 140202699579599) (lf 139650191573046) (lf 1026919682631049348)) (node (lf 12282388627) (lf 811059) (lf 12282388627) (lf 12282388627)) (node (lf 106115691405495) (lf 3350935) (lf 106115691405495) (lf 106115691405495)))) (node (node (node (lf 13221601413) (lf 106115624304816) (lf 3391797) (lf 13221601413)) (node (lf 100615582834823) (lf 1761367) (lf 86871619387416) (lf 100615582834823)) (node (lf 163831125229612) (lf 13208364209916567371846) (lf 139654620758136) (lf 163831125229612)) (node (lf 1107986125593821334) (lf 16577781943) (lf 1107986125593821334) (lf 1107986125593821334))) (node (node (lf 10268778629) (lf 126457663250566) (lf 3195211) (lf 10268778629)) (node (lf 102815008792731) (lf 1117012018962530456) (lf 116558702215196) (lf 102815008792731)) (node (lf 12819226791) (lf 1941613) (lf 12819226791) (lf 12819226791)) (node (lf 68723839311925) (lf 8389500989) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 46732801122323) (lf 6375989319) (lf 3244381) (lf 46732801122323)) (node (lf 35736342749213) (lf 52232641437727) (lf 1474612) (lf 35736342749213)) (node (lf 12953460881) (lf 140203773452463) (lf 12953460881) (lf 12953460881)) (node (lf 139100905971885) (lf 8523849849) (lf 139100905971885) (lf 139100905971885))) (node (node (lf 7822230220957683957892) (lf 6107603027) (lf 3375481) (lf 7822230220957683957892)) (node (lf 12282355879) (lf 1769680) (lf 139650862661696) (lf 12282355879)) (node (lf 1387141674136125460) (lf 2023651) (lf 1387141674136125460) (lf 1387141674136125460)) (node (lf 106115691372703) (lf 3227913) (lf 106115691372703) (lf 106115691372703))))) (node (node (node (node (lf 1204357) (lf 140200551866551) (lf 3408153) (lf 1204357)) (node (lf 47830836387863) (lf 14698569875) (lf 3187075) (lf 47830836387863)) (node (lf 1035927981531652230) (lf 1876069) (lf 2031736) (lf 1035927981531652230)) (node (lf 103366241173652) (lf 2056371) (lf 103366241173652) (lf 103366241173652))) (node (node (lf 4764917767) (lf 1613893) (lf 3506487) (lf 4764917767)) (node (lf 1261025489527685140) (lf 9076798002144061571270) (lf 116558433779736) (lf 1261025489527685140)) (node (lf 1417261) (lf 8781695141208057757862) (lf 1417261) (lf 1417261)) (node (lf 8254890043) (lf 16712122584) (lf 8254890043) (lf 8254890043))) (node (node (lf 96217938927759) (lf 181425459019852) (lf 3539277) (lf 96217938927759)) (node (lf 51131384569883) (lf 1126021967331868826) (lf 98966650126366) (lf 51131384569883)) (node (lf 16040452239) (lf 16980484269) (lf 16040452239) (lf 16040452239)) (node (lf 106115557187765) (lf 16980590780) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 46732801122309) (lf 14966972615) (lf 3342687) (lf 46732801122309)) (node (lf 1351717) (lf 14967070879) (lf 1490998) (lf 1351717)) (node (lf 3691421747) (lf 15906513073) (lf 3691421747) (lf 3691421747)) (node (lf 9298010295745849426076) (lf 3187075) (lf 9298010295745849426076) (lf 9298010295745849426076)))) (node (node (node (lf 4630585349) (lf 140200551768223) (lf 3490079) (lf 4630585349)) (node (lf 47832446984211) (lf 1531274456545771588) (lf 3416479) (lf 47832446984211)) (node (lf 15637815433) (lf 130307766132933) (lf 136353669906516) (lf 15637815433)) (node (lf 1396149973036711974) (lf 17114800375) (lf 1396149973036711974) (lf 1396149973036711974))) (node (node (lf 11208351879) (lf 125908377247941) (lf 3522881) (lf 11208351879)) (node (lf 84122774184073) (lf 9076798002144061472918) (lf 136349643374616) (lf 84122774184073)) (node (lf 15906218149) (lf 15638257893) (lf 15906218149) (lf 15906218149)) (node (lf 12685107355) (lf 17114833147) (lf 12685107355) (lf 12685107355))) (node (node (lf 927837191354310790) (lf 7315628109) (lf 3473749) (lf 927837191354310790)) (node (lf 103364630315148) (lf 51132995575837) (lf 116558836432926) (lf 103364630315148)) (node (lf 1450159) (lf 1957999) (lf 1450159) (lf 1450159)) (node (lf 139100906021021) (lf 14093884496544365527102) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 86321931657349) (lf 8781650092566125265038) (lf 3457381) (lf 86321931657349)) (node (lf 15369347237) (lf 17114587343) (lf 126456051843126) (lf 15369347237)) (node (lf 12282405043) (lf 130857454665904) (lf 12282405043) (lf 12282405043)) (node (lf 34638576148511) (lf 3260675) (lf 34638576148511) (lf 34638576148511)))) (node (node (node (lf 10000343173) (lf 35738356260897) (lf 3260715) (lf 10000343173)) (node (lf 84022336846697872777953286) (lf 118761551708356) (lf 1179664) (lf 84022336846697872777953286)) (node (lf 127555161342088) (lf 1062977070777794724) (lf 139653278580836) (lf 127555161342088)) (node (lf 855784546461073558) (lf 17114783975) (lf 855784546461073558) (lf 855784546461073558))) (node (node (lf 13745036271623) (lf 56630687883271) (lf 3260741) (lf 13745036271623)) (node (lf 118757524668552) (lf 16711885013) (lf 100066027552796) (lf 118757524668552)) (node (lf 11879702695) (lf 1908965) (lf 11879702695) (lf 11879702695)) (node (lf 68723570860085) (lf 17114816699) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10134659219) (lf 15906480325) (lf 3408215) (lf 10134659219)) (node (lf 999903581552459926) (lf 69825364451415) (lf 138549069316126) (lf 999903581552459926)) (node (lf 1450157) (lf 17114718415) (lf 1450157) (lf 1450157)) (node (lf 106115557073053) (lf 1148555359906676926) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 117110136348821) (lf 1712333) (lf 3359091) (lf 117110136348821)) (node (lf 1368103) (lf 1818840) (lf 1572928) (lf 1368103)) (node (lf 837769598330101906) (lf 679987) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 106115691405471) (lf 3416479) (lf 106115691405471) (lf 106115691405471)))) (node (node (node (lf 11074183301) (lf 12953567420) (lf 3506485) (lf 11074183301)) (node (lf 118207768879239) (lf 1540282755446358086) (lf 98966247473176) (lf 118207768879239)) (node (lf 1433773) (lf 13208364209916567371814) (lf 139654889193596) (lf 1433773)) (node (lf 1107989974220062870) (lf 9372063017957162926262) (lf 1107989974220062870) (lf 1107989974220062870))) (node (node (lf 10268844169) (lf 126458200121478) (lf 3244363) (lf 10268844169)) (node (lf 120407060603027) (lf 6376104027) (lf 117658213859356) (lf 120407060603027)) (node (lf 11745419407) (lf 16980484325) (lf 11745419407) (lf 11745419407)) (node (lf 35738221912093) (lf 8389369917) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 29139004497941) (lf 7449862223) (lf 3277149) (lf 29139004497941)) (node (lf 18144022437905) (lf 69825364418591) (lf 136351522422836) (lf 18144022437905)) (node (lf 1581233) (lf 1144045712428351662) (lf 1581233) (lf 1581233)) (node (lf 139100905971869) (lf 8523849793) (lf 139100905971869) (lf 139100905971869))) (node (node (lf 1237015) (lf 5704933395) (lf 3408249) (lf 1237015)) (node (lf 11745419399) (lf 1859683) (lf 1736788) (lf 11745419399)) (node (lf 1387137825643986964) (lf 2023635) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 140200686117047) (lf 3326217) (lf 140200686117047) (lf 140200686117047))))) (node (node (node (node (lf 1204359) (lf 140200551866527) (lf 3490073) (lf 1204359)) (node (lf 30238247673863) (lf 1744981) (lf 3219847) (lf 30238247673863)) (node (lf 11879637157) (lf 55531981545509) (lf 2064508) (lf 11879637157)) (node (lf 99517749035156) (lf 1859795) (lf 99517749035156) (lf 99517749035156))) (node (node (lf 4765048839) (lf 55531042086981) (lf 3522871) (lf 4765048839)) (node (lf 1261021641035644936) (lf 8191327264458147414166) (lf 117657945423896) (lf 1261021641035644936)) (node (lf 4094009381) (lf 9076870068535266164902) (lf 4094009381) (lf 4094009381)) (node (lf 4228341787) (lf 16712007896) (lf 4228341787) (lf 4228341787))) (node (node (lf 113811198828687) (lf 1794253) (lf 3375445) (lf 113811198828687)) (node (lf 103364630364308) (lf 68725718605909) (lf 100066161770526) (lf 103364630364308)) (node (lf 8781505959783715618958) (lf 15906480301) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 106115557187741) (lf 16980476092) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 86321931657363) (lf 16040714439) (lf 3514795) (lf 86321931657363)) (node (lf 55528894275589) (lf 14967038159) (lf 116560447045686) (lf 55528894275589)) (node (lf 3557187603) (lf 130857723298000) (lf 3557187603) (lf 3557187603)) (node (lf 1564735) (lf 3195139) (lf 1564735) (lf 1564735)))) (node (node (node (lf 2483200005) (lf 7084410014100092207262) (lf 3178789) (lf 2483200005)) (node (lf 47830836371463) (lf 1531274456545771540) (lf 3441021) (lf 47830836371463)) (node (lf 96768164659336) (lf 1062977070778040516) (lf 139652204838996) (lf 96768164659336)) (node (lf 1396149973036711958) (lf 16712130791) (lf 1396149973036711958) (lf 1396149973036711958))) (node (node (lf 13355901063) (lf 116561924366468) (lf 3547567) (lf 13355901063)) (node (lf 84122707067016) (lf 14564384981) (lf 138548666662936) (lf 84122707067016)) (node (lf 15906349229) (lf 15638257893) (lf 15906349229) (lf 15906349229)) (node (lf 12819325083) (lf 16980599003) (lf 12819325083) (lf 12819325083))) (node (node (lf 9346855575561) (lf 100344827939109294114897932) (lf 3490133) (lf 9346855575561)) (node (lf 1302559) (lf 68725718556701) (lf 125354929586206) (lf 1302559)) (node (lf 106114751783057) (lf 17114718439) (lf 106114751783057) (lf 106114751783057)) (node (lf 106115557138605) (lf 1148555360443678942) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 99516339658901) (lf 1712209) (lf 3359079) (lf 99516339658901)) (node (lf 15369412773) (lf 14966972575) (lf 136351656640566) (lf 15369412773)) (node (lf 12550840499) (lf 129757943038128) (lf 12550840499) (lf 12550840499)) (node (lf 34638307647519) (lf 3293443) (lf 34638307647519) (lf 34638307647519)))) (node (node (node (lf 11074084997) (lf 11806208975238779502624) (lf 3309867) (lf 11074084997)) (node (lf 118207768879251) (lf 118761551708308) (lf 136349106503696) (lf 118207768879251)) (node (lf 127555161325704) (lf 61029942616163) (lf 136354877866086) (lf 127555161325704)) (node (lf 1107989974220161190) (lf 17114783959) (lf 1107989974220161190) (lf 1107989974220161190))) (node (node (lf 1188959098322862084) (lf 1468229558850871302) (lf 3342661) (lf 1188959098322862084)) (node (lf 1269787) (lf 14564368537) (lf 105563585773596) (lf 1269787)) (node (lf 12819243183) (lf 16712016101) (lf 12819243183) (lf 12819243183)) (node (lf 35738221977645) (lf 2072701) (lf 35738221977645) (lf 35738221977645))) (node (node (lf 1220629) (lf 13758931085) (lf 3490135) (lf 1220629)) (node (lf 999903581552427150) (lf 52232909938719) (lf 139648580960286) (lf 999903581552427150)) (node (lf 106114751766673) (lf 17114718383) (lf 106114751766673) (lf 106114751766673)) (node (lf 139101174472877) (lf 1148553160883421374) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 6641530511650192507012) (lf 1712273) (lf 3391859) (lf 6641530511650192507012)) (node (lf 56628540203047) (lf 1818832) (lf 136352327729216) (lf 56628540203047)) (node (lf 1482805) (lf 1666398938913718322) (lf 1482805) (lf 1482805)) (node (lf 140200686117051) (lf 3547567) (lf 140200686117051) (lf 140200686117051)))) (node (node (node (lf 13221666949) (lf 106115624304816) (lf 3522869) (lf 13221666949)) (node (lf 7895918115861830975622) (lf 1540282755446358038) (lf 100065759117336) (lf 7895918115861830975622)) (node (lf 1532077) (lf 131407277777095) (lf 1532077) (lf 1532077)) (node (lf 9076653868811560468630) (lf 2039929) (lf 9076653868811560468630) (lf 9076653868811560468630))) (node (node (lf 684626317392527492) (lf 647245) (lf 3260747) (lf 684626317392527492)) (node (lf 837756402579759250) (lf 8255152219) (lf 125354795368476) (lf 837756402579759250)) (node (lf 16040452263) (lf 15906676941) (lf 16040452263) (lf 16040452263)) (node (lf 33538661785629) (lf 14020088513050138345532) (lf 33538661785629) (lf 33538661785629))) (node (node (lf 46731190542357) (lf 14027448519) (lf 3342685) (lf 46731190542357)) (node (lf 18143888220177) (lf 12913288357382577569822) (lf 138550545711156) (lf 18143888220177)) (node (lf 1450129) (lf 16040960233) (lf 1450129) (lf 1450129)) (node (lf 139100905906333) (lf 8523817025) (lf 139100905906333) (lf 139100905906333))) (node (node (lf 30238247673875) (lf 14430150867) (lf 3449251) (lf 30238247673875)) (node (lf 15503581351) (lf 6913040483) (lf 1753174) (lf 15503581351)) (node (lf 1387141674136010772) (lf 2023603) (lf 1387141674136010772) (lf 1387141674136010772)) (node (lf 106115691307167) (lf 3490067) (lf 106115691307167) (lf 106115691307167))))))
set_option maxRecDepth 65536 in
private def p2363801 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6560ca837f0339 0x48a0cec279053d 0x11aa0fbc1f70402 0x1840bd446b891a) (w 0xbcc152451f82ca 0x12442294521872e 0x108624884208a47 0x594052818f0806)) (q (w 0x103c074452580c2 0x149e00083e307ca 0xc8a025c1450095 0x292294c37f0712) (w 0xe0c1e7452b8112 0x7c118452d86fa 0xf0414a8297067a 0x100a297c281075e))) (q (q (w 0xdd414f45318a46 0x14ce0b2818e853f 0xeb41e045358122 0xa9c1be82ac8a6f) (w 0x7d40ff8122854f 0xab617f831a83eb 0x14e625182b90a09 0x111a29dc3ad0789)) (q (w 0x14da223c4530922 0x74c29d4453867a 0xfe423a83768a7b 0xeb40ed83c487f3) (w 0x14fe210841888eb 0x15061cc820b0331 0x138a224c48d0891 0x112a2a1c4fb0a82)))) (q (q (q (w 0x54c091444b88fe 0x15160ae822288ff 0x14322a3c16502f9 0x11022a4c4dd00e6) (w 0x46c122841708c6 0x15361c883a48a97 0x11f22a7c1d30789 0x6622a8c41b091a)) (q (w 0x4040ca45538732 0x155e0ee83c48aab 0x106a2acc1290245 0xd0c1e3455b891a) (w 0x113c233841c8abb 0x11b4239844c8abf 0x652185c30b0522 0x814091444d81f6))) (q (q (w 0x113e233844e88db 0x11f2239c38d0745 0x158e14885618892 0x66a237c49108dd) (w 0x105c08d44918732 0x15961c683a4882f 0x2f614280bd0589 0x108a142c15d0441)) (q (w 0x59420d818f07ea 0x76411143f58a8e 0x15a61d683ce8acf 0x48a2b5c47907d1) (w 0x10f22b6c1cb03b6 0x15ae12280010ad6 0x48a2b7c4790879 0xfc20e6c1cd03be))))) (q (q (q (q (w 0x119c22b43f187e6 0x5c60b8812287e7 0x92222bc1f30439 0xdb41b4825f068e) (w 0xdb40958366868f 0x15c61da81228257 0x7d2204c3f70811 0x15ce111822103aa)) (q (w 0x123a259c05f0965 0xfa4000444b8896 0x94c1a543e987d6 0x109a1a5c36906da) (w 0x3fc09143eb87ee 0xfde1fb841e884f 0x48a20fc43d0489 0x1234202443d838a))) (q (q (w 0x1840be441b8836 0x20c0f88524891f 0x12ce03084b28a4b 0x10122bac3490621) (w 0xf8c00044058892 0x14c415043e387ca 0xf9613c80890a56 0x14c614784050149)) (q (w 0xf422bbc1e90325 0x15c1474579875a 0x15f60e084b68af7 0xe9a21ec1cf0879) (w 0x14fc0bd457f8572 0xdb412983688a7f 0x13609e804c8b03 0x88410e814f0879)))) (q (q (q (w 0x88c0ab81f6827b 0xac42a64583843a 0x1616167828e8a9b 0xe8a2c3c2b50749) (w 0x27a198c38f0662 0x62204fc0050006 0xa3a094c2230252 0x48a1c7c19d088e)) (q (w 0x13220e3c1c703aa 0x111e03e80850a86 0x71a2a1c1510441 0x1626110822303f2) (w 0x54409181c708ad 0xefa22bc58902b2 0x5640fa43bf8896 0xbe2225c21d0446))) (q (q (w 0xb9c17c458984e2 0x4d4110458b84e2 0x73c21e81f50b1b 0x88c0ab81f48b1f) (w 0x1140a34591843a 0x10f42c781f5029e 0x612022c591039e 0x7e423f458f870a)) (q (w 0x11fe10e822303e6 0x48a2c9c58d032d 0x5c0c4459583e6 0x15841474597802a) (w 0x156609b85588ac3 0x88c0c2818902de 0xe261c481868b33 0x7dc110813907a1)))))) (q (q (q (q (q (w 0xfc61f880008b37 0x872153c2e1054d 0x54421e459d83ce 0x164e0fc85928b3f) (w 0x88c11081f90879 0x11b6104846c8b43 0x8241e8813f032d 0xdb20cbc399075a)) (q (w 0x10bc21645a384e2 0x4d609a8194885b 0x65e0b681970ad9 0x882217c57107a1) (w 0xc03c45a583ea 0x7240914079800e 0x18c2c245a783ae 0x47409081e48b0b))) (q (q (w 0x7e409a82208b53 0xe3e13c838e826b 0xf5c1e983570ae1 0x9142b784328b57) (w 0x24427844338456 0x167c23f456f89aa 0x56411145a18b42 0x81c1e945ad839e)) (q (w 0x8722d7c5710246 0xf5a2ccc1d30b32 0x12a1eac3d506f2 0xb4026404b84d6) (w 0x9ae1c983a2809b 0x111a1ebc0910aed 0xfbc00044478112 0xf9e1f3800087df)))) (q (q (q (w 0x14a000c3ed0001 0x105408d405387fe 0xfb621d82448237 0x9121ffc43f0489) (w 0x110c12244158882 0x93e222824e848b 0xdda180c4690601 0x122c1d5437788ee)) (q (w 0xeae24483aa8877 0x101a1bbc48d06ed 0x119c206440788ce 0x14e2338052881b) (w 0xf9a180c4850601 0x121c1f643e7890e 0xfee23c83fa87db 0x10d221cc4790871))) (q (q (w 0x11c4000443588e2 0x46e238811a8003 0xfba1ffc47107fd 0x118c20a43ef88c6) (w 0x102e215840a882b 0x14ba1fec42b07f9 0x6ec261442b848e 0x2440c7443f8372)) (q (w 0xfac0c7444183d2 0xcfc13a83668887 0x118e0f88534888b 0x154a233c55102f5) (w 0x158c1d0446988da 0x50c107447180c6 0x83e1d6856907a6 0x105616d82d70829))))) (q (q (q (q (w 0x1622080c1010011 0x14fc29a447785da 0x165223cc1e902ca 0x88c10e814f02ae) (w 0x12160fc822082af 0x53e0ab85a7029e 0x55e13e827b0ad5 0xfa213dc3ad07a5)) (q (w 0xe0c155427d80fe 0x121e0b5818e8557 0xe5c13d448980fe 0x13cc10184c68917) (w 0x7ec0fe84d6891b 0xec41e2448d891a 0x9f6043827c8a5f 0x32229fc083031d))) (q (q (w 0x5b40c240c18182 0x15de105827a8ac7 0xa3c149822702ad 0xa4e204848282af) (w 0xc222c4c34f06d9 0xd542b4424d849a 0x11d423683d28b2b 0x7dc21745b1875a)) (q (w 0xa5a217c15902a2 0x50c21e45b380d6 0x1644022813d0b6b 0x5640a88122808b) (w 0x132c022849482b3 0x16de1a18536808b 0x16e61ab820d07a1 0x8ea2ddc1050225)))) (q (q (q (w 0x8e2133c31f04ce 0x99601782650546 0x4a60fb81cf0251 0xf02151c3990af1) (w 0x564242431f867a 0x121623f81c90b4e 0x10be1ca834f085d 0x71a2bcc2b90ac9)) (q (w 0x8722cdc1d50b36 0x6722dec5ad03ee 0xa405a45bf8122 0xe2418945c18162) (w 0xf8c218822a8713 0xe1402583d88b87 0x100c291819c8097 0xaf4160828e87b3))) (q (q (w 0x171604482a08583 0x88c10e81af0ab1 0xa5400f82968b8f 0x172e02e80a48b93) (w 0xf522afc55f02f5 0x51406b45cd86ae 0x11ec1d0414587aa 0xbda2e8c5230b9f)) (q (w 0x3bc0c445d384ee 0xe541a783ce8bab 0x171e2e381888baf 0xf1a2ecc06302f5) (w 0x5742b345db83b2 0xeb40eb83c28bbb 0xeb42ab43498692 0x110e22184588787))))))) (q (q (q (q (q (q (w 0xf922efc27505f5 0x59429f45e180be 0xf601e80ae8a7f 0xe9a2f1c1f10a7d) (w 0xbc15445e5856a 0xe441d1402f854a 0xe4611783128553 0x179e19e83430461)) (q (w 0x2ba2f4c16502f5 0xacc17a40af8072 0xdde0b283768bd7 0x8822f6c1d30a89) (w 0x17be0a681110276 0xb122f8c55f0521 0xf02162c2e30766 0x94412982950706))) (q (q (w 0x94e19c83a684a3 0xda21c1c3390745 0x8ec15245f386b2 0x31e03780c6854b) (w 0x5ea0cdc1030335 0xbb42ca45f582c6 0x17de030852a8b2b 0x17e6077816f0305)) (q (w 0x17ee07f814d0229 0xfc2190c3950641 0xa8a2fec05b00ca 0xa7c0c742a388da) (w 0x4bc0d58122853f 0x172a2ffc3c50782 0x5408745cb81b2 0xe142c94015803a)))) (q (q (q (w 0x7f410e81c70b36 0x9c150401d8732 0x11ec1f585230322 0x672049c0930906) (w 0xe821c2c42507e6 0xe0a2c9c0a50526 0xa4c055459b8726 0x173e21085ce8527)) (q (w 0x150a300c255045d 0x16f42d6843d03ee 0x16f60fe82848a87 0x15fa057c09b015d) (w 0x98417d46038672 0xec05a426185ea 0xdbc131835c8077 0xd141e3435d86d2))) (q (q (w 0xd0c13a836e8c0b 0x182623e83a08c0f 0xf4a2aec1d90ab9 0xccc2fd460b871a) (w 0x31e0e880c68bf7 0xc9a2d8c3990b61 0x16ca192c32506f6 0x163c2ab42838506)) (q (w 0x1d603a81dd83ba 0x5f2193c4670741 0xce42f2446781ce 0xaee15d82f48b1f) (w 0x2922bbc3990aed 0x76c1e343d987b2 0xc03d41db868a 0x8cc2b5407b800e))))) (q (q (q (q (w 0x15ae0ce829d0102 0xfb61f6846105bd 0x118604b80690161 0xa622d9c5d10339) (w 0x9d417b45e58462 0x183e15782948c1b 0x13ca197c32f0645 0x184613583a3071a)) (q (w 0x88a1ecc08907b1 0x14d424d4613838e 0x79c0fe8203093e 0x45400b81108c2b) (w 0x18402e84ba802f 0x186615982fa8c2f 0x186e098812f0199 0x149a30ec4270649))) (q (q (w 0x3e0bc817b001e 0x65423480fb02e1 0x6560dc85d882e3 0x63a0cdc39b0335) (w 0x8e2234c1650112 0x10e411b402b8056 0x1840534237883e 0x172e20385ca8873)) (q (w 0x176616482cd083d 0x1722307c27f0c1d 0x79c234461f84fe 0x188e01383f08c43) (w 0x88205cc1a70171 0xbc42bb41a783f6 0x89c126828c83f7 0x38e0718036849b)))) (q (q (q (w 0xffe1ff845d05a1 0x10ca121c24305a1 0xa84053825b001a 0xa44125819d0582) (w 0xaea312c279051e 0x189e14d8287073e 0x131426f81fb09c1 0x46c21444df89b2)) (q (w 0xcf42ed411b8386 0x38e01180e28387 0x139426581fb0a11 0x7cc0fc81228853) (w 0xeb42ab84b483e7 0x14740b6849083f3 0xc0c190449189e2 0x8aa196c32d069e))) (q (q (w 0x92c168845d086a 0x10c4119830085a3 0xee41fc822b0866 0x107a180c24b05a2) (w 0x90a218c2cb058e 0x92c2e14243847e 0x10ea219c28f0522 0xfe20d2c2bf034a)) (q (w 0xf1a0c6c18d0352 0xbdc1ab8361039a 0x12fc0d4c3990ad2 0x15dc272443589d6) (w 0x114c21a445d8996 0xe640fe827a886b 0x13c400e84c289c3 0x14a00ec51d09f2)))))) (q (q (q (q (q (w 0xd3c1974053811a 0xf4a181c3950606 0xa82197c39903fa 0x100412d82db012a) (w 0x9e42fe8001048a 0xc3a000c05b00ca 0xf2c1fc40958702 0xe541ad85688797)) (q (w 0x121e04684868803 0x8720b5c16b0796 0x5a40c643cb8252 0x88409c843c831b) (w 0x4a609483d50796 0x15b209cc1d10439 0xbdc1b083d5041a 0xf2e1d683c10a76))) (q (q (w 0xf2c2688395041d 0x4e20e5c53b0396 0x5740d341398406 0x14760e8854489d7) (w 0xe822bbc2d30c4d 0x52c0e345618ac2 0x182622486088b87 0x17f4049c1650125)) (q (w 0x5742d685a48c4f 0x4a4224857a8c53 0x4a613c83a108fa 0x7da2bdc1cf03ed) (w 0x756110822303aa 0x18c25c462b82ba 0x8040ae861309b6 0x9e42b0815d0442)))) (q (q (q (w 0xed40a981e48c5b 0xb4c094862c8c5f 0xe22094c4f50a12 0x7da1c4c0ef066a) (w 0x54e10e822302a6 0xcd407683410629 0x120c1f585348c5b 0xe6423685aa8c63)) (q (w 0xf402580d68c67 0x2bc04c820b0a82 0x90416f403d8732 0x56410c404b847e) (w 0x56206bc1f5015f 0x56411042198392 0x54c0eb81c903ee 0x8fe2dc85ae82a7))) (q (q (w 0x6142b6820d0b99 0xeb423a823f06fe 0x65e0cb8562847f 0x83e1bf816f041d) (w 0x90626c8061093d 0xa8226cc2790c4d 0x2441eb84870c46 0x158e1f6824503d2)) (q (w 0x4a42d7c3e10a0d 0xc6618c80f88b73 0x81e10682070245 0x12e2311c0570ac1) (w 0x1422313c3ad0aae 0x97416d82ad0396 0x11ec237821304b6 0x132a0e5c2d30742))))) (q (q (q (q (w 0x158c16b8509047e 0x11ec1f585230396 0x15c27283a10906 0x16e409482d304f2) (w 0x9e42b082270452 0x72c304828c8397 0x83413d41cb84f2 0x61c2b6837f041e)) (q (w 0x512107c0ef0baa 0x83c2804145841a 0x8341c48514841b 0xa3c1468057044a) (w 0x72c1d0847d0892 0x4a410982d304f2 0x16c428441cb8b72 0x72e2dc82d30396))) (q (q (w 0x12cc24c80630939 0x97415680f8841f 0xfb408c818d04b6 0x11bc1fc82c30756) (w 0x6c429d40f98826 0x3e418381790233 0x11ec1fb85b9076e 0xfbc26c84650096)) (q (w 0x16c14680110126 0x9e423e8449051e 0xfac27281650882 0x8ac09483a10906) (w 0x10dc23284410096 0xfac26d84d902ca 0xa3c14680110906 0x72c1d0847d0892)))) (q (q (q (w 0x142427282790252 0x11b40e686048023 0x11f4224828f041e 0x9e413d82090742) (w 0x8d4000404b8732 0x140c21a8227055a 0x18c22e82d7069e 0x148c237828f051a)) (q (w 0xe8423e847b0892 0x9e42b4834d09b6 0x12c05183990316 0xb4c2dc81cb0022) (w 0x460e6853a8003 0x141a000c0010a11 0x4e4265404b8c4e 0x7442e340a389ea))) (q (q (w 0x12da037c06f018e 0x12c1f080a30a86 0x15b40a284ca8097 0xa8403e85070a76) (w 0x148c169827904b6 0xb341f683a108f6 0x415e804b059e 0x28e1f084b68097)) (q (w 0x15dc1f0806f09e9 0x31c2a180a2818f 0x13e2051c001059e 0x12da037c06f0786) (w 0x1be03784c30a7a 0x15c126820d0a0d 0x11ac220829106e6 0x120c23e83eb0892)))))))) (q (q (q (q (q (q (q (w 0x92c03782130742 0x13d2037c27907fe 0x174c24a40c78a86 0x152c0de82170292) (w 0x9c0b4823701ee 0x148c1eb84410542 0x120c23d842d07d6 0x31c0f480db0742)) (q (w 0x1394048806f059a 0x15dc02582db0146 0x415e82d304f2 0x1be1f084c88097) (w 0x12c05185b10a0d 0x17fa025c4db05a6 0x28e1d683d30412 0x3741148023006d))) (q (q (w 0x29431282a1014e 0x10c41f683fb010a 0x9e414882cb057a 0xde04d85548047) (w 0x26e0a681550245 0xfa424380b900a5 0x13640be82910026 0x120413c809302ca)) (q (w 0x112424183f707d6 0x135205cc40b08fa 0x1b400440db807a 0x150406d803702e6) (w 0xde26a80990416 0x92c23285fd0521 0x1b615e83ed05be 0x90c22f80b908b5)))) (q (q (q (w 0x9e404982bd00da 0x1282036c47d0892 0x138a05cc4990c56 0x13d206dc4b50c56) (w 0x18bc11040f78c56 0x3e60fe847f065e 0x5dc1db80f7096e 0x4a606d82d30096)) (q (w 0x7427081a9096d 0x7616980db0252 0x6a4283412987c2 0x4a616984e50252) (w 0xf42a080570be9 0x28c261403d8132 0x4a425a839907c2 0x13c200ec2d3003a))) (q (q (w 0x13e204cc4e302a6 0x2641cc80a301f2 0x12c061817705a6 0x28e000801d059e) (w 0xc6c03e819b09a1 0xfb412d825d0542 0x15a41a785028187 0x23c1508507046a)) (q (w 0x30c16d841f07d2 0x4c2728399007a 0x5fc0b1837302ce 0xfdc291846f032a) (w 0x11c41d0848308f6 0xb3c16680a30372 0x9e42bb801d00c6 0x12c00082bd05a6))))) (q (q (q (q (w 0xf607b84b8803b 0xc641fc408f87c2 0x13641f3843b0822 0x92c148806500b6) (w 0x64415081ef03da 0xb6c048853507fe 0x415e808f00da 0xfac0b282790126)) (q (w 0x148c23e84490906 0x12c00e83a108f6 0xfe418380e880b7 0xfc41f1843b081e) (w 0x6cc06281bf00a6 0x151c0bd82910026 0x112402d8063059e 0x11f423d848107ee))) (q (q (w 0xe8404981650906 0xaf413c804b003a 0x69a000c5090002 0x2ec057401d8432) (w 0x14e04485b28097 0x5c202dc5bd0131 0xd1429b406588da 0xc1c0d283f880db)) (q (w 0x5f40bd846707e2 0xb8c124408f8522 0x3f40a6810e8147 0x2ee06384da815f) (w 0x21426382f1047d 0x12ba061c49f09e2 0x65c062c4d5010a 0x1f4061816d0a82)))) (q (q (q (w 0x9e41f085b30c46 0xaea061c0010176 0x127c04284c705e2 0x15ac27640c78536) (w 0x2ac2b6800d0802 0x3841e282f10522 0x131c16682c900be 0x13c404283ad03f2)) (q (w 0x9e414e8025093e 0x150423a80c48157 0x148c055816d00ca 0x11ec03e84090892) (w 0xe842d9848308fa 0x2ec00080c307c2 0x2141f084de8157 0x4055849d0b66))) (q (q (w 0xf2c25740ab8176 0x126c178849d07c2 0x14c05d85b30122 0x141a055c0010156) (w 0x2ec1f084e5032e 0x13c408084908187 0x2401c80ae818b 0x31429d81810ada)) (q (w 0x1f4061806900e2 0x2ec05583e10b66 0xbc41e540698002 0x24428384cb0157) (w 0x2ec1f080690b66 0x10ca034c4db0002 0xa3c0be808f0026 0x54c25740af8522)))))) (q (q (q (q (q (w 0x18403180b88177 0xee418383f88187 0x154a062c32702fa 0x21403e8447091a) (w 0x314009830081d3 0x36a062c32702fa 0x2e4062816301d2 0x120c1fb8585058e)) (q (w 0x1124148828f08f6 0x42d983a108fa 0x2e603480c304f2 0x2040748163015d) (w 0x1282062c279004a 0x30c04c80c50176 0x11ec1fb84490172 0x16cc1d0848308fa))) (q (q (w 0xa7204cc0690002 0x413c80990ba2 0x12e0e3804a8133 0x12641078585015d) (w 0xbc406a81450096 0xfdc224849b0c2a 0x1f4048808d07d6 0x16cc241847d08f6)) (q (w 0x5941d080930942 0x413c809900a6 0x922025c06902ee 0xbb417180998686) (w 0x14dc036846d04f6 0x18412084af0732 0x1a402583e102ee 0x40c18e84aa8173)))) (q (q (q (w 0xa8c0cf834d01ea 0xdcc0b1839908da 0x4640bd40bb80da 0x127c25780bb095e) (w 0x11bc24183f700fa 0x42d9847b07c2 0x1a402583a10172 0xa1c1cf80c68177)) (q (w 0x58c2a040c38b66 0x31613c84d5015e 0x3d4081831d09a1 0x11b4151819f069a) (w 0xd141b981630732 0x7ec29b846f015e 0x120c1fb807d018a 0x148c14e83e1004a))) (q (q (w 0x11f4224827908f6 0x16cc04080850742 0x12c05c80bb0186 0x12a040c00100d2) (w 0x514008408587c2 0x1f404284af0023 0x5940ca849905e2 0x126c1d0848307ee)) (q (w 0x1a402585b30122 0x12e000808100a6 0x14e03480630079 0x9e401e86090b09) (w 0x16c27a403d80d2 0x49c047852680b7 0x5ec14782910026 0x2341fb84490a8e))))) (q (q (q (q (w 0x16cc241847d08f6 0x16c0b283a10126 0x413c8053007a 0x186c29b403d80d2) (w 0x19428384b900a7 0x15c1f0807d09ca 0xbc4008405b80c6 0x1f41f085070996)) (q (w 0xf42d9805b0122 0x18c25c80690002 0xbc426a401180d2 0xde21484f1006e) (w 0x4c417180670181 0x14dc0d4805303be 0x2bc0b18199040a 0xe6401b80cf0116))) (q (q (w 0x9e428384e500ca 0xde01284b900fa 0x1394119819b0a05 0x5fc00983e9083e) (w 0x6e4164816302ce 0xfdc03e8037032a 0xa741f080250906 0x42d9847b0a46)) (q (w 0xa44147824b0096 0x11f422482790022 0xde034803d0742 0x23c00981b70a4d) (w 0x594046854702f6 0x441478291006e 0x148c14e802507c2 0x11f423d83f70892)))) (q (q (q (w 0xf41d085b30906 0x1424000827900d2 0x11fc09a85a68003 0x961ed80008023) (w 0x169200ec01d08fd 0x75c0e4803782b2 0x74c283403d8896 0x12e27a80250a8a)) (q (w 0x43c08a833501e5 0xf7c02584da80a7 0x1214264404b8002 0xf4271405b89aa) (w 0x19e27584f480cb 0x19a034c27105ed 0x16a033c00107be 0xb74033802507be))) (q (q (w 0xf7c032405b8002 0x16c263802509e2 0x1f42d9800105ba 0x141c00884f480b7) (w 0x41ef802500b6 0xcf404a401189ca 0x141a012c31f066a 0x118c26584f5007a)) (q (w 0xfac00083db07be 0x12c00883a10906 0xb3c0e083be8003 0x42c05a40118b0a) (w 0x16e12583fe8097 0xc2a032c0ed0ae9 0x60c0c280e500ae 0xa44202852a80cf))))))) (q (q (q (q (q (q (w 0x89c1ff407d84f2 0x21617780688103 0x22e1e383af0131 0x112420383f30c49) (w 0xc42046c423084a 0x1842047c33d066a 0x108c0c740938672 0x29c07185c4812b)) (q (w 0x22420383f3014a 0x17c070807c8133 0x17c0ee84b880fb 0x74c27a40a580ae) (w 0x19e13c806700fa 0x914210816b07e1 0xaf416c8403046a 0xf6429583e50a62))) (q (q (w 0x29e044827901c2 0x29c057c5ed09e9 0x12e403382270452 0xde41bf85090aae) (w 0xbfc19c838308e6 0x19e05283310a06 0xc4c188801f0c01 0xdec1bf8187003f)) (q (w 0x2642128488814f 0x10940c940b987e2 0x178404c80b9004e 0x9141ff83fd01c2) (w 0x9e411382290516 0x428240278112 0x139405cc59b0133 0x3bc05383a28177)))) (q (q (q (w 0x166c27240a7866e 0x30e1ee85068183 0x3161d1838d0a11 0x262063c0c30672) (w 0x19c25140d58c06 0xb5401340678a02 0x19c077808e804f 0x31c06a838306f6)) (q (w 0x14c2033c0bb0132 0xe3c16e804501be 0x147425c82cf00be 0x128c27a85070112) (w 0xce430180c504f2 0x2bc03380990176 0xe341c1404580ce 0x11602284da80bf))) (q (q (w 0x148c203844f0c49 0x147c033c419083a 0xdec189408f8112 0x8e12d8022815f) (w 0x92205dc3070521 0x177c12440c784e2 0x36e1ee84f481ab 0xfb2071c3dd0941)) (q (w 0x17140ce825b0582 0x19c1138523089e 0x147c2f88419083a 0x1840dd81650112) (w 0x36c25884fb09e6 0x11413c80cf0172 0xe12033c0990c06 0x2240f8853505ba))))) (q (q (q (q (w 0x38c1ee84e30992 0x1840dd8478819f 0x12c427d84f309ae 0x11403380b9019e) (w 0x128a033c0990c06 0xa3a05cc0990c06 0x113c2e2819d0046 0x106420e8523080e)) (q (w 0x6ec27280890a3e 0x1842cd83c904f2 0x2e427a8099008a 0x23a011c50700ce) (w 0x50c1a5406780c2 0x23e3098221023a 0x147c067c26b09c9 0x16140e0845107ee))) (q (q (w 0x57413c808f0972 0xc1404c80230672 0x11a2047c0450172 0x19c04681b10b3a) (w 0x8c2cd84e50112 0x2e4030808f0132 0xa3a011c507008a 0x11240ca82910102)) (q (w 0x4c16840678ab6 0x6540be8291051e 0x63c211855b0892 0x672009c16504f2) (w 0x19c04a40818886 0x9e416c82d503d6 0xd14091406782ca 0xb540f58012811b)))) (q (q (q (w 0x23e13a82488027 0x96c02d409584e2 0x11641fb851e81b7 0xf640ce8081042a) (w 0x38e044816500c2 0x3840ca841b0bed 0x49c08d40e982ca 0x224033801281ef)) (q (w 0x11403080b88027 0x4e00980e280cf 0xedc02280b90182 0x19e011809900ce) (w 0x24e03380930131 0xe9205cc6030961 0x405c838d0a72 0x171205cc09900ce))) (q (q (w 0xa4414782c101b6 0x108c212844907e6 0xe3413d81e708d2 0x38c07482d30a12) (w 0x19c04980b900c2 0x8c1db804504f2 0x54c28440238132 0x24e1a481f680cf)) (q (w 0xeb41e8826904f5 0xb740f880808173 0x30629c83a68103 0x17b426d40db873e) (w 0x594048808081c7 0x3a61ad83228103 0x139207cc1d309b5 0x132c04080fd890a)))))) (q (q (q (q (q (w 0x74c26d8067007a 0xa401f41018a8a 0x42e1ab82a28053 0x3a2080c10109e9) (w 0x3a61ca8123084e 0x42e0e681df0215 0x8c208ac2af0c3d 0x9541d3830d0b92)) (q (w 0xf0415a837d052a 0x8a08cc58706f2 0x40406280238652 0xf1c1d8808c818b) (w 0x46e0e6808d878a 0x33e0808023019d 0x4041db801309b5 0x40401180c08027))) (q (q (w 0x4e06280cf0026 0xf64298825b004d 0x12e4070807d0bc2 0x29c28083790aae) (w 0xa1c1db80890746 0x4040f5802304f2 0x4c06780c50182 0x1252009c1010046)) (q (w 0x4c282402784e6 0x1f602080c88027 0x128c009806109b5 0x29406d40c18c06) (w 0x30408080130046 0xd1c07440138a0a 0xd0c1b340238136 0xe542ca80a304ea)))) (q (q (q (w 0x14241d6834f0bae 0x28e00980010652 0x4052c32b0a05 0x28e05185010026) (w 0x28a060c0a50a01 0x28e009810107be 0xf7c05184530a11 0x48a051c0130202)) (q (w 0x1872062c56d0a5e 0x4841a985fb0056 0x46c0a8821e8057 0x4b407940c983b2) (w 0x48a00bc111002e 0x8b412440cf826e 0x79c06484b881b7 0x38624183eb08d2))) (q (q (w 0x23a05ec0bd0491 0xadc17d82610856 0xec41a280d6811f 0xe8206bc3c5078e) (w 0xcf400b40e98c62 0x3ce199842706d2 0x24423485cb0849 0xfac291829e8203)) (q (w 0x4461d0848308f6 0x46e08e811f0421 0x47e04880890935 0x36a094c1f10201) (w 0x9618f8025075e 0x44206dc2e30bad 0x44604882dd03e2 0x232042c0850935))))) (q (q (q (q (w 0x17cc091408d8b4e 0xe041d880650136 0x153a032c335067a 0xc92045c1d30116) (w 0xe2c1ce833301fe 0xc17e81750472 0x8941188309000a 0x6c40bd80570532)) (q (w 0xa041e083c50676 0x26e0908247075e 0x9241a1827506d5 0x5a04dc15d0136) (w 0x5e1d783c106be 0x5ec251805d01c1 0x9241a183c70362 0x11ac04d813f002e))) (q (q (w 0xe84241847d07ee 0x23c0ae829b02ca 0x5e0c583c9011a 0x26e088803d0989) (w 0x12fc0d8805d0bd1 0xfdc0ff80c901ae 0x5c24184a9099e 0x23c04d81110742)) (q (w 0xa40294017811a 0x7cc07d844d013e 0x4740ae801d029e 0x7400b84e4803b) (w 0x5e14d808f011a 0xca408e802b0181 0x19c04680170536 0x11c26540178116)))) (q (q (q (w 0x6440f380f5028e 0x120c04483eb08d2 0x4441d08165010a 0xdb4194808f0136) (w 0x2341ac815d04e2 0x19c14d801d09ca 0x5c2f6808f011a 0x761b082f6802f)) (q (w 0x128a00bc0170a09 0xfac3104029811e 0xe841ab848307aa 0x175c0d680c10246) (w 0x92414082e3058a 0x16dc29d806d09b6 0x1392023c509075a 0xb140d681e10216))) (q (q (w 0x924036853b0502 0xa402385090b6e 0x1403585e48053 0x92414082c5017e) (w 0x48403a85b70156 0xa428481db018a 0xa61ef84f4800b 0xbb40344005800a)) (q (w 0x141400280290a12 0x1940124005802e 0x1da002c005063e 0x464002401780aa) (w 0x164a002c0a309fa 0xa4c1d0402580ba 0x11e16e85be8053 0x3bc18b837709b9))))))))) (q (q (q (q (q (q (q (w 0xac2f7834b0a2e 0xdb4108812f04e2 0x88c19481ab06d2 0xd340ae80990442) (w 0xfcc27b8493079a 0xb7402383dd08aa 0xa6c13c84d303e2 0x146427783a90792)) (q (w 0x157c2c240138026 0x4ec2c6402b80c6 0x1560418592808f 0x13fa02ec0050a15) (w 0x13f4032c005055e 0x1427f406785ea 0x15a40a185fe80d7 0x1d60eb860480db))) (q (q (w 0x922034c2e700d1 0x1ec056823b054e 0xacc047805301e6 0x11c090811d0bda) (w 0x52c11081430ace 0x14c13a861880a7 0x170404b800880a7 0x14e15980530162)) (q (w 0x11c02980150075 0xbd200ac2b30296 0x54046404785c2 0xaaa00ac2b30b16) (w 0x44a029c3c106f2 0x1ee07883130032 0x21619680310605 0x88a044c2e500cd)))) (q (q (q (w 0x1592045c21d0ab2 0x8c190408f856a 0xccc1c083b3076a 0xaa011c5d7069e) (w 0xcd41b7402b8382 0xc03b4097867e 0x15cc2e1844a80ef 0xcb404282388133)) (q (w 0x97c2968520810b 0x24c05c409b84c6 0x1c03b4093872e 0xeb403683d280ef) (w 0x27e0d780ce80db 0x6e00d8257045d 0x14a41928265033d 0x2ae1cd83330206))) (q (q (w 0x129a056c3db0a1d 0x13e205cc4a50146 0x3160bc843f0afa 0x32628680a30a21) (w 0x36a04dc2f30135 0x25409540cf8766 0x256194834f019e 0x9d41178019022d)) (q (w 0xd0431680ed06de 0xca404a80c102aa 0x2ae1a780aa812b 0x57406bc3e109e9) (w 0x141c1248275012e 0xb8c05580c101b7 0x28c319846d05da 0x2ae1438001012a))))) (q (q (q (q (w 0x406080a301b5 0xd2c21780d681b7 0x36c1a780850a0e 0x28c14d82ed05c6) (w 0xa1c00080950652 0x35e138826c810b 0xdb419f81070721 0xb1412440db86ce)) (q (w 0xdec06b80db04ea 0xc401681af079e 0x41409185710006 0xf5429682870276) (w 0xc602b80cc805b 0xfd42b7809100dd 0x6bc0f180bf0062 0x39407784db058a))) (q (q (w 0x1041d983cf015e 0x9d413b8249045e 0x30419480a304e2 0x14b4055802309ca) (w 0xf5410381f703ce 0xa1c0008095010a 0x15ba003c003000e 0x10840c7853500de)) (q (w 0xbda018c0c50832 0x122003c085000e 0x9b41b6814102be 0x28c018404184e2) (w 0x136c00480bd02ca 0x30407280ef01e2 0xb12018c00109ca 0xc4c117807b013e)))) (q (q (q (w 0xecc1e7837b0062 0x8f422280410492 0x7dc103802d000e 0xa6c1ea852d03ce) (w 0x21401180c10652 0x40558287012a 0xf8423c84d4800f 0xb603180a3087e)) (q (w 0x12e4016802b09f1 0xb60b282790146 0x7c189801b0195 0x6ac0d782c5070e) (w 0xb42fc84da8037 0x139406083290036 0x8c1aa82490156 0x6ac10381f7010a))) (q (q (w 0x25400383570246 0x1f200dc001050e 0x3c426d802d0ba6 0x6bc0d5801b01de) (w 0x139406081f7040e 0x1c1ab81230156 0xa1c04a80850046 0x74187401b8002)) (q (w 0x30419480f1045e 0x16ac1bd8023000e 0x21414380950036 0xc2dd401d8002) (w 0xc44117801906c6 0x16ac1bd801d015e 0x30405583290036 0xa1c04a80850046)))))) (q (q (q (q (q (w 0x183400383570002 0xf6c2844001810a 0x405180038a0e 0x1e1ed85068003) (w 0x660d181a1031d 0x6e1cb82e9005d 0xac00ec54309b5 0x141c13c862b0972)) (q (w 0xb9417a401f8146 0xb604d82f88047 0x882017c2e90bd5 0xbd2018c21d0b3e) (w 0x10f426d404185c6 0x15e17180668093 0xd2a031c2af008d 0xce405385450b6a))) (q (q (w 0x153427f80a302ba 0xad401885ad09fa 0x13fa018c4db04a6 0x94c28482b1003e) (w 0x142200fc16509fa 0x7e018801f011e 0x7c28485bd09c9 0x132c04c84b8803f)) (q (w 0x9e404085070056 0xac427e84ff0146 0xc41298165056a 0xcc41ae402b803e) (w 0x4419d815d0672 0x94c15884ff04f2 0x12e42d484fd0752 0x115c23f85870a0e)))) (q (q (q (w 0xac2728393090a 0xc40bb801f0792 0x6409980f68023 0x143a00cc191031e) (w 0xf6c00fc5130002 0xc62d084da8057 0x3a028c16100a1 0x12f2007c17b00b2)) (q (w 0x4f202cc4bb0146 0x136a033c5830af6 0x28c061406f830a 0x13f412982b109fe) (w 0x4428484f50b1e 0x19c26d401180be 0xdc405d848e80bf 0x112424183f706e6))) (q (q (w 0x136a033c06108fa 0x61c26d407b81d6 0x2060e284da80fb 0x136a042c1cf09b5) (w 0x62426d407380e6 0x1c603884da811f 0x136a048c17703c9 0x16b426d409982de)) (q (w 0x27e2cb84da8137 0x136a053c46109b5 0x5dc10740ab8506 0x2ee2cc84da815f) (w 0x5a05ec62909b5 0x5dc03b401782ee 0xa441ba848e80ef 0x146a005c00d0016))))) (q (q (q (q (w 0x183a006c5110026 0x4e1e381150bce 0xb203ec37f00f9 0x1f41d2402d85d2) (w 0x2fe140824880fb 0x1b6174839700d9 0x30e1d085510a8d 0x120c06c83eb0031)) (q (w 0xe840618055064e 0x13fa02ac1650106 0x19413040c58146 0x32e00a806a80cb) (w 0x19406580690171 0x33601e84d28173 0x1a603280690191 0x326051854d09fd))) (q (q (w 0x79c1d682ed0c15 0x19409481010a1e 0x177428580590172 0x1a403280c90a9a) (w 0x16401e84cc80b3 0x16603280690192 0x3040ae83510b45 0xafc1bb40698652)) (q (w 0x55c184828900b6 0xcec280806701ce 0x642ed81c3010e 0x59419382590972) (w 0x112424183eb0186 0x1641d0847d08d6 0x2e403284fd00c2 0x125200cc3b70426)))) (q (q (q (w 0xc9c0d880df0b22 0x18402a84cb02ca 0x13f41db82130172 0x16e00c805900ca) (w 0x9f429385d902ad 0x94010800b00fe 0x112400c805b0052 0x120c23e812707ee)) (q (w 0x5941d083270186 0x13f4030805904b2 0xbda005c0b900ca 0x132c29280dd004e) (w 0x1a40498509007a 0x13f406282e70016 0x2e03280b900b2 0x44c13b804d00a1))) (q (q (w 0x39421c803302b6 0x10941fa8495080e 0x14942f181f101ba 0x132c04180610652) (w 0x122c04a81f68033 0x2c00c850905d2 0x6605184ff050e 0x62010c3290551)) (q (w 0x13fc0108505007a 0x57430340198146 0x13fc15780470492 0x128a010c329000a) (w 0x28c27f80150032 0x66005802109fa 0x15742e982e10491 0x36406e84c1092e))))))) (q (q (q (q (q (w 0x12b4286800b0a4a 0x122a010c06b002a 0x332012c2e903ee 0x1d4012851b0042) (w 0x99c029402180d6 0x9441a1860706d6 0x5441248077002e 0x234023829703b2)) (q (w 0x45413f82af0026 0x1ac00a800b0042 0x1292009c06b0a9a 0x6c42f48617015e) (w 0xfdc1a1855d078e 0x4c00c83a10906 0x13342f1850e802f 0x924252808900ae))) (q (q (w 0xedc02a84ca8043 0x4c00c80610426 0xbdc1b28222804b 0x6c401282eb078e) (w 0xe8424183f70a3e 0x31425180130032 0x120c1f580170042 0x4c00c800b0742)) (q (w 0x18c06a40138196 0x4c00284ff055e 0x1cc02e400b8016 0x2c00a80c50176) (w 0x2e00580e28027 0x56273800109d1 0x13fc03882b30075 0xacc0538008802f)))) (q (q (q (w 0x2ca004c4ff002e 0x2404e82b30072 0xa6c015400989fe 0x5c006850c802f) (w 0x26403740178536 0x3200cc08f0116 0x1432006c29b0002 0xdc0064021815a)) (q (w 0x960048081010a 0x15fc15c804b00f9 0x2840558020804f 0x21414d81090b4a) (w 0xa62f780488043 0xa6c05080ab002d 0x7d407c85070012 0x84014810d0442))) (q (q (w 0x242e080b50162 0x9407c8507010a 0x5a010c019004e 0x8415b81590b4a) (w 0x141c04080850012 0x74013801901f2 0x4c00340178062 0x24000803109ce)) (q (w 0x7a003c01700e6 0x1cc14d8007003a 0x143a003c009002e 0x4e03985490af2) (w 0x242bf83290089 0x1c009801d0a36 0xc40064013802e 0x243018549017a))))) (q (q (q (q (w 0x4c1e48007002e 0x260ae8096800f 0x46a006c5cf0a7d 0x4e15b80410046) (w 0x13fa004c2750011 0x1422002c00500da 0x1627a800507be 0x16002800b01f9)) (q (w 0xcd41a0815506dd 0x13d400285ae8017 0xba400d82a4802f 0x9fc157802d072e) (w 0x6e14280168033 0x5400080e90999 0x34251401589fe 0x5427284cb005e))) (q (q (w 0x79c0fb8203012a 0x86a006c0170036 0xfa00ac5cd0092 0x1e4082810f013e) (w 0x21402f8613011e 0x1c0fb820100f6 0x54006801702ba 0xba400b800d02ba)) (q (w 0x13fc00084fc801b 0x3600c8001801a 0x24400984770491 0x88c11085df0356) (w 0x57415b800703aa 0x185423484e4800f 0x13fc1d0848307d6 0x4e00b81e7001a)))) (q (q (q (w 0x34420a8043082d 0xef406e824f01a6 0x132c24a81b50776 0xd402784a3001e) (w 0x125406e80a901a2 0xb1405b84a30996 0x8942ad8407081a 0x10941f58249017e)) (q (w 0x9c413b83150846 0x2c1a0853304de 0x59408f800901da 0x139428380c1014a) (w 0x80c09280130652 0x1c00d81e703ee 0x13fc00280170002 0x26c0fb4001801a))) (q (w 0x600b80010036 0x5742c48581018d 0x41a780cf0666 0x600b85bd002e) (w 0x600080050005 0x80110a09 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2363801 : (runProg 5 (evenMask 217) (s2363801,get4 s2363801 0) p2363801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h36 h44 h58 h59 h64 h80 h81 h92 h100 h110 h112 h120 h122
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u84 := (R (R (R Z4022 u20 20) u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have good : Claims4 f s2363801 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1588,Z3427,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z516,(R u121 Z2096 121),Z3863,Z516⟩,⟨(R u84 Z970 84),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z4106 u36 36) u100 100),(R u84 Z970 84)⟩,⟨Z1331,(R u121 Z2939 121),Z1331,Z1331⟩⟩,⟨⟨(R u1 Z90 1),(R (R (R Z1657 u80 80) u92 92) u128 128),Z3572,(R u1 Z90 1)⟩,⟨Z564,(R (R Z2194 u44 44) u59 59),Z3925,Z564⟩,⟨(R u85 Z1066 85),Z2641,(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R u21 Z1449 21),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u21 Z1449 21),(R u21 Z1449 21)⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1875 37),Z3668,(R Z296 u69 69)⟩,⟨(R Z670 u69 69),(R u37 Z2287 37),Z3958,(R Z670 u69 69)⟩,⟨(R u85 Z1169 85),(R u120 Z2792 120),(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1519,(R (R (R Z3205 u110 110) u122 122) u128 128),Z1519,Z1519⟩⟩,⟨⟨Z475,(R u101 Z1986 101),Z3752,Z475⟩,⟨Z789,(R u112 Z2409 112),Z4049,Z789⟩,⟨(R u120 Z1228 120),(R u120 Z2888 120),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z1547,(R u64 Z3277 64),Z1547,Z1547⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1597,Z3439,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z522,Z2122,Z3871,Z522⟩,⟨(R u84 Z1027 84),(R Z2562 u58 58),(R (R Z4113 u36 36) u100 100),(R u84 Z1027 84)⟩,⟨(R (R Z1340 u92 92) u122 122),(R u121 Z2943 121),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z116 65),Z1732,Z3602,(R u65 Z116 65)⟩,⟨(R (R Z590 u28 28) u44 44),Z2219,Z3932,(R (R Z590 u28 28) u44 44)⟩,⟨(R u85 Z1103 85),Z2647,(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u21 Z1462 21),(R u57 Z3106 57),(R u21 Z1462 21),(R u21 Z1462 21)⟩⟩,⟨⟨(R Z347 u69 69),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3708,(R Z347 u69 69)⟩,⟨(R (R Z721 u80 80) u110 110),Z2336,Z3966,(R (R Z721 u80 80) u110 110)⟩,⟨Z1196,Z2797,Z1196,Z1196⟩,⟨Z1530,Z3211,Z1530,Z1530⟩⟩,⟨⟨Z488,(R u101 Z1998 101),Z3765,Z488⟩,⟨(R (R Z906 u17 17) u20 20),(R u112 Z2414 112),Z4055,(R (R Z906 u17 17) u20 20)⟩,⟨(R u57 Z1248 57),(R (R u120 Z2907 120) u128 128),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1559,Z3321,Z1559,Z1559⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1605,Z3500,(R u1 Z44 1)⟩,⟨Z531,(R (R Z2141 u44 44) u58 58),Z3881,Z531⟩,⟨(R (R u84 Z1037 84) u92 92),(R Z2589 u122 122),Z4130,(R (R u84 Z1037 84) u92 92)⟩,⟨(R (R Z1365 u28 28) u59 59),(R u121 Z3028 121),(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1761 u97 97) u100 100),Z3632,(R u65 Z130 65)⟩,⟨(R (R Z614 u80 80) u92 92),(R u112 Z2255 112),Z3939,(R (R Z614 u80 80) u92 92)⟩,⟨(R u85 Z1112 85),(R u120 Z2678 120),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1500,(R u121 Z3138 121),Z1500,Z1500⟩⟩,⟨⟨(R Z404 u80 80),(R u101 Z1932 101),Z3715,(R Z404 u80 80)⟩,⟨Z745,(R Z2353 u48 48),Z3974,Z745⟩,⟨(R u120 Z1217 120),(R u120 Z2838 120),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1538,(R Z3259 u128 128),Z1538,Z1538⟩⟩,⟨⟨Z499,(R u120 (R u112 Z2045 112) 120),Z3823,Z499⟩,⟨(R u84 Z925 84),(R u112 Z2418 112),Z4063,(R u84 Z925 84)⟩,⟨(R u121 Z1274 121),(R u57 Z2926 57),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1572,Z3327,Z1572,Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1653 u80 80) u92 92),Z3563,(R u65 Z65 65)⟩,⟨Z544,(R (R Z2168 u110 110) u122 122),Z3918,Z544⟩,⟨(R u21 Z1050 21),Z2610,Z4165,(R u21 Z1050 21)⟩,⟨(R Z1390 u92 92),(R u121 Z3038 121),(R Z1390 u92 92),(R Z1390 u92 92)⟩⟩,⟨⟨(R u84 Z175 84),(R (R Z1813 u97 97) u100 100),Z3645,(R u84 Z175 84)⟩,⟨(R Z642 u5 5),(R u112 Z2268 112),(R (R Z3949 u36 36) u100 100),(R Z642 u5 5)⟩,⟨(R u85 Z1159 85),(R u120 (R u84 Z2691 84) 120),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1512,Z3168,Z1512,Z1512⟩⟩,⟨⟨Z462,Z1958,Z3724,Z462⟩,⟨Z778,Z2399,Z4034,Z778⟩,⟨(R u120 Z1223 120),(R u120 Z2842 120),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z1542,Z3263,Z1542,Z1542⟩⟩,⟨⟨Z507,(R u57 Z2067 57),Z3854,Z507⟩,⟨(R (R Z959 u17 17) u20 20),(R (R u112 (R Z2486 u80 80) 112) u128 128),Z4077,(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1310 u28 28) u58 58),(R u121 Z2935 121),(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩,⟨Z1584,Z3341,Z1584,Z1584⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1589,Z3432,(R u65 Z19 65)⟩,⟨Z518,(R u121 Z2100 121),Z3864,Z518⟩,⟨(R u84 Z971 84),(R u121 Z2516 121),(R (R Z4107 u36 36) u100 100),(R u84 Z971 84)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u121 Z2940 121),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z92 1),(R (R (R Z1658 u80 80) u92 92) u128 128),Z3574,(R u1 Z92 1)⟩,⟨Z565,Z2214,(R (R Z3928 u36 36) u100 100),Z565⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2642,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R u21 Z1452 21),(R (R (R Z3100 u92 92) u122 122) u128 128),(R u21 Z1452 21),(R u21 Z1452 21)⟩⟩,⟨⟨Z308,(R u37 Z1879 37),Z3670,Z308⟩,⟨Z671,(R u37 Z2290 37),Z3959,Z671⟩,⟨(R u85 Z1170 85),(R u120 Z2793 120),(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1524,(R (R Z3206 u122 122) u128 128),Z1524,Z1524⟩⟩,⟨⟨Z478,(R u101 Z1987 101),Z3756,Z478⟩,⟨Z794,(R u112 Z2411 112),Z4050,Z794⟩,⟨Z1235,(R u120 Z2889 120),Z1235,Z1235⟩,⟨Z1548,Z3317,Z1548,Z1548⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1598,Z3449,(R u1 Z38 1)⟩,⟨Z525,Z2135,Z3872,Z525⟩,⟨(R u84 Z1031 84),(R Z2565 u58 58),Z4114,(R u84 Z1031 84)⟩,⟨Z1341,(R (R u121 Z2945 121) u122 122),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1735 u33 33) u36 36),Z3613,(R u65 Z118 65)⟩,⟨(R (R Z591 u28 28) u44 44),Z2220,Z3933,(R (R Z591 u28 28) u44 44)⟩,⟨(R u85 Z1106 85),Z2649,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨(R u85 Z1475 85),(R Z3129 u53 53),(R u85 Z1475 85),(R u85 Z1475 85)⟩⟩,⟨⟨(R Z349 u69 69),(R u37 Z1910 37),Z3710,(R Z349 u69 69)⟩,⟨(R Z722 u110 110),Z2346,(R (R Z3969 u36 36) u100 100),(R Z722 u110 110)⟩,⟨(R u84 Z1213 84),(R Z2804 u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1533,Z3227,Z1533,Z1533⟩⟩,⟨⟨Z495,(R u101 Z2000 101),Z3776,Z495⟩,⟨(R u84 Z920 84),(R u112 Z2415 112),Z4057,(R u84 Z920 84)⟩,⟨(R u57 Z1251 57),(R (R u120 Z2909 120) u128 128),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1560,Z3322,Z1560,Z1560⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1606,Z3505,(R u1 Z45 1)⟩,⟨Z532,(R (R Z2143 u44 44) u58 58),Z3885,Z532⟩,⟨(R u84 Z1038 84),(R Z2591 u122 122),Z4132,(R u84 Z1038 84)⟩,⟨(R (R Z1366 u28 28) u59 59),(R u121 Z3029 121),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩⟩,⟨⟨Z141,Z1782,Z3635,Z141⟩,⟨(R (R Z616 u80 80) u92 92),(R u112 Z2256 112),Z3944,(R (R Z616 u80 80) u92 92)⟩,⟨(R u21 Z1140 21),(R u120 (R u84 Z2680 84) 120),(R u21 Z1140 21),(R u21 Z1140 21)⟩,⟨Z1506,(R u121 Z3143 121),Z1506,Z1506⟩⟩,⟨⟨Z429,(R u101 Z1934 101),Z3716,Z429⟩,⟨Z747,Z2382,Z3978,Z747⟩,⟨(R u84 Z1219 84),(R u120 Z2839 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1539,(R Z3260 u128 128),Z1539,Z1539⟩⟩,⟨⟨Z501,(R u112 Z2046 112),Z3830,Z501⟩,⟨(R Z934 u81 81),Z2425,Z4064,(R Z934 u81 81)⟩,⟨(R u121 Z1277 121),(R u57 Z2927 57),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z1580,Z3328,Z1580,Z1580⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z1654 u92 92) u128 128),Z3564,(R u65 Z68 65)⟩,⟨Z546,Z2170,Z3919,Z546⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2615 u59 59),Z4166,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1391 u92 92),(R u121 Z3040 121),(R Z1391 u92 92),(R Z1391 u92 92)⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z1814 u97 97) u100 100),Z3663,(R u84 Z181 84)⟩,⟨Z647,(R Z2273 u100 100),Z3950,Z647⟩,⟨(R u85 Z1166 85),Z2753,(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1513,(R u64 Z3173 64),Z1513,Z1513⟩⟩,⟨⟨Z469,(R u37 Z1969 37),Z3745,Z469⟩,⟨Z780,Z2400,(R (R Z4038 u36 36) u100 100),Z780⟩,⟨(R u84 Z1225 84),Z2850,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1544,(R u64 Z3265 64),Z1544,Z1544⟩⟩,⟨⟨Z510,(R u57 Z2070 57),Z3858,Z510⟩,⟨(R u84 Z967 84),(R (R u112 (R (R Z2487 u80 80) u110 110) 112) u128 128),Z4078,(R u84 Z967 84)⟩,⟨(R (R Z1311 u28 28) u58 58),(R u121 Z2936 121),(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩,⟨Z1585,Z3353,Z1585,Z1585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1592,Z3433,(R u65 Z21 65)⟩,⟨Z519,(R u121 Z2109 121),Z3866,Z519⟩,⟨(R Z988 u81 81),Z2541,(R (R Z4111 u36 36) u100 100),(R Z988 u81 81)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u121 Z2941 121),(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z103 1),Z1712,Z3578,(R u1 Z103 1)⟩,⟨(R (R Z588 u28 28) u44 44),Z2217,Z3929,(R (R Z588 u28 28) u44 44)⟩,⟨Z1076,Z2643,Z1076,Z1076⟩,⟨(R u21 Z1456 21),(R (R (R Z3101 u92 92) u122 122) u128 128),(R u21 Z1456 21),(R u21 Z1456 21)⟩⟩,⟨⟨Z334,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3679,Z334⟩,⟨Z681,(R Z2325 u110 110),Z3964,Z681⟩,⟨(R u85 Z1171 85),(R u120 Z2794 120),(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1527,(R (R (R Z3207 u110 110) u122 122) u128 128),Z1527,Z1527⟩⟩,⟨⟨Z479,(R u101 Z1995 101),Z3757,Z479⟩,⟨Z883,(R u112 Z2412 112),(R (R Z4053 u36 36) u100 100),Z883⟩,⟨(R u57 Z1239 57),(R u120 Z2901 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1551,Z3318,Z1551,Z1551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1599,Z3465,(R u1 Z39 1)⟩,⟨Z528,(R (R Z2138 u44 44) u58 58),Z3875,Z528⟩,⟨(R u84 Z1034 84),Z2579,Z4121,(R u84 Z1034 84)⟩,⟨(R (R Z1363 u28 28) u59 59),(R u121 Z3026 121),(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z126 65),Z1755,Z3619,(R u65 Z126 65)⟩,⟨Z593,Z2221,Z3937,Z593⟩,⟨(R u85 Z1109 85),(R u120 Z2674 120),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨(R u85 Z1481 85),(R u121 Z3132 121),(R u85 Z1481 85),(R u85 Z1481 85)⟩⟩,⟨⟨(R Z352 u69 69),(R u37 Z1913 37),Z3712,(R Z352 u69 69)⟩,⟨(R (R Z723 u80 80) u110 110),Z2347,Z3970,(R (R Z723 u80 80) u110 110)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z2806,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨Z1536,(R Z3237 u59 59),Z1536,Z1536⟩⟩,⟨⟨Z496,Z2009,Z3780,Z496⟩,⟨(R u84 Z922 84),(R u112 Z2416 112),Z4058,(R u84 Z922 84)⟩,⟨(R u121 Z1265 121),(R (R u120 Z2910 120) u128 128),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1565,Z3323,Z1565,Z1565⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1609,Z3522,(R u65 Z63 65)⟩,⟨Z533,(R (R Z2164 u110 110) u122 122),(R (R Z3906 u36 36) u100 100),Z533⟩,⟨(R (R u84 Z1040 84) u92 92),(R Z2593 u122 122),Z4147,(R (R u84 Z1040 84) u92 92)⟩,⟨(R Z1388 u92 92),(R u121 Z3036 121),(R Z1388 u92 92),(R Z1388 u92 92)⟩⟩,⟨⟨Z146,Z1785,Z3637,Z146⟩,⟨(R (R Z617 u80 80) u92 92),(R u112 Z2261 112),Z3945,(R (R Z617 u80 80) u92 92)⟩,⟨(R u85 Z1156 85),(R u120 (R u84 Z2686 84) 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1507,(R u121 Z3144 121),Z1507,Z1507⟩⟩,⟨⟨(R u65 Z434 65),(R u101 Z1937 101),Z3718,(R u65 Z434 65)⟩,⟨(R Z773 u80 80),Z2394,Z3979,(R Z773 u80 80)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R u120 Z2840 120),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z1540,(R Z3261 u128 128),Z1540,Z1540⟩⟩,⟨⟨Z504,(R u120 (R u112 Z2051 112) 120),Z3833,Z504⟩,⟨Z936,(R (R u112 (R (R Z2484 u80 80) u110 110) 112) u128 128),(R (R Z4067 u36 36) u100 100),Z936⟩,⟨(R Z1282 u81 81),(R u57 Z2928 57),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z1582,Z3331,Z1582,Z1582⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z1655 u80 80) u92 92) u128 128),Z3569,(R u65 Z69 65)⟩,⟨Z547,(R (R Z2191 u44 44) u59 59),Z3923,Z547⟩,⟨(R u85 Z1060 85),(R Z2616 u59 59),Z4167,(R u85 Z1060 85)⟩,⟨(R Z1392 u92 92),Z3050,(R Z1392 u92 92),(R Z1392 u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z1815 u97 97) u100 100),Z3665,(R u84 Z184 84)⟩,⟨Z651,(R u37 Z2278 37),Z3951,Z651⟩,⟨(R u85 Z1167 85),(R u120 Z2790 120),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1514,(R u64 Z3174 64),Z1514,Z1514⟩⟩,⟨⟨Z471,(R u37 Z1972 37),Z3746,Z471⟩,⟨Z782,Z2401,Z4047,Z782⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z2858 u117 117),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z1545,(R u64 Z3268 64),Z1545,Z1545⟩⟩,⟨⟨Z512,(R u57 Z2074 57),Z3859,Z512⟩,⟨(R u84 Z968 84),Z2488,(R (R Z4103 u36 36) u100 100),(R u84 Z968 84)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u121 Z2937 121),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z1586,Z3359,Z1586,Z1586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1595,Z3437,(R u65 Z25 65)⟩,⟨Z520,Z2117,Z3868,Z520⟩,⟨(R u84 Z1016 84),Z2551,(R (R Z4112 u36 36) u100 100),(R u84 Z1016 84)⟩,⟨(R (R Z1338 u92 92) u122 122),(R u121 Z2942 121),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩,⟨⟨(R u1 Z104 1),Z1729,Z3579,(R u1 Z104 1)⟩,⟨(R (R Z589 u28 28) u44 44),Z2218,Z3930,(R (R Z589 u28 28) u44 44)⟩,⟨(R u21 Z1081 21),Z2645,(R u21 Z1081 21),(R u21 Z1081 21)⟩,⟨(R u21 Z1461 21),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u21 Z1461 21),(R u21 Z1461 21)⟩⟩,⟨⟨Z346,(R u101 Z1891 101),Z3707,Z346⟩,⟨(R (R Z720 u80 80) u110 110),Z2335,Z3965,(R (R Z720 u80 80) u110 110)⟩,⟨Z1180,(R u120 Z2795 120),Z1180,Z1180⟩,⟨Z1529,(R (R (R Z3210 u110 110) u122 122) u128 128),Z1529,Z1529⟩⟩,⟨⟨Z486,(R u101 Z1996 101),Z3763,Z486⟩,⟨Z903,(R u112 Z2413 112),Z4054,Z903⟩,⟨(R u57 Z1245 57),(R (R u120 Z2906 120) u128 128),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z1553,Z3319,Z1553,Z1553⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1600,Z3488,(R u1 Z43 1)⟩,⟨Z530,(R (R Z2140 u44 44) u58 58),Z3876,Z530⟩,⟨(R (R u84 Z1036 84) u92 92),(R Z2588 u122 122),Z4123,(R (R u84 Z1036 84) u92 92)⟩,⟨(R (R Z1364 u28 28) u59 59),(R u121 Z3027 121),(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1760 u97 97) u100 100),Z3620,(R u65 Z129 65)⟩,⟨(R (R Z612 u80 80) u92 92),(R u112 Z2250 112),Z3938,(R (R Z612 u80 80) u92 92)⟩,⟨(R u85 Z1111 85),(R u84 Z2677 84),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨(R u85 Z1487 85),(R u121 Z3137 121),(R u85 Z1487 85),(R u85 Z1487 85)⟩⟩,⟨⟨Z354,Z1931,Z3713,Z354⟩,⟨Z724,Z2348,Z3973,Z724⟩,⟨Z1216,(R u120 Z2837 120),Z1216,Z1216⟩,⟨Z1537,(R Z3258 u128 128),Z1537,Z1537⟩⟩,⟨⟨Z497,Z2011,Z3784,Z497⟩,⟨(R u84 Z924 84),(R u112 Z2417 112),Z4062,(R u84 Z924 84)⟩,⟨(R u121 Z1268 121),(R (R u120 Z2911 120) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1570,Z3325,Z1570,Z1570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1627 u28 28),Z3524,(R u65 Z64 65)⟩,⟨Z542,(R (R Z2166 u110 110) u122 122),Z3915,Z542⟩,⟨(R (R u84 Z1041 84) u92 92),Z2595,Z4151,(R (R u84 Z1041 84) u92 92)⟩,⟨(R Z1389 u92 92),(R u121 Z3037 121),(R Z1389 u92 92),(R Z1389 u92 92)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z1788 u33 33) u36 36),Z3641,(R (R Z164 u20 20) u36 36)⟩,⟨Z618,(R u112 Z2262 112),Z3946,Z618⟩,⟨(R u85 Z1157 85),(R u84 Z2688 84),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1511,Z3158,Z1511,Z1511⟩⟩,⟨⟨Z459,(R u101 Z1938 101),Z3722,Z459⟩,⟨(R Z775 u80 80),Z2395,Z3980,(R Z775 u80 80)⟩,⟨Z1222,(R u120 Z2841 120),Z1222,Z1222⟩,⟨Z1541,(R Z3262 u128 128),Z1541,Z1541⟩⟩,⟨⟨Z506,(R u120 (R u112 Z2057 112) 120),Z3835,Z506⟩,⟨Z954,(R (R u112 (R (R Z2485 u80 80) u110 110) 112) u128 128),Z4076,Z954⟩,⟨Z1288,(R (R (R u57 Z2929 57) u58 58) u59 59),Z1288,Z1288⟩,⟨Z1583,Z3339,Z1583,Z1583⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z1656 u80 80) u128 128),Z3570,(R u65 Z70 65)⟩,⟨Z560,(R (R Z2193 u44 44) u59 59),Z3924,Z560⟩,⟨(R u85 Z1062 85),Z2626,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨Z1393,Z3052,Z1393,Z1393⟩⟩,⟨⟨(R Z189 u100 100),(R u37 Z1873 37),Z3666,(R Z189 u100 100)⟩,⟨(R Z665 u69 69),(R u37 Z2284 37),Z3953,(R Z665 u69 69)⟩,⟨(R u85 Z1168 85),(R u120 Z2791 120),(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1517,(R Z3183 u58 58),Z1517,Z1517⟩⟩,⟨⟨Z472,(R u101 Z1985 101),Z3749,Z472⟩,⟨Z788,(R Z2406 u48 48),Z4048,Z788⟩,⟨(R u120 (R u84 Z1227 84) 120),(R u120 Z2886 120),(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨Z1546,(R u64 Z3271 64),Z1546,Z1546⟩⟩,⟨⟨Z515,(R u121 Z2093 121),Z3861,Z515⟩,⟨(R u84 Z969 84),(R u57 Z2490 57),(R (R Z4104 u36 36) u100 100),(R u84 Z969 84)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u121 Z2938 121),(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩,⟨Z1587,Z3408,Z1587,Z1587⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2363801 ok2363801)
