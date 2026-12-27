import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2743052 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3162411) (lf 155653) (lf 155653)) (node (lf 1859747) (lf 17047289982) (lf 1859747) (lf 1859747)) (lf 12819341473) (lf 1153045214564843680)) (node (node (lf 110511187370119) (lf 3490145) (lf 110511187370119) (lf 110511187370119)) (lf 128104984289417) (lf 647245) (lf 2056427)) (node (node (lf 10268876947) (lf 16644177936) (lf 10268876947) (lf 10268876947)) (lf 62125695639569) (lf 132505178579145) (lf 9445818464107209818288)) (node (node (lf 981886983818403986) (lf 117659019165736) (lf 981886983818403986) (lf 981886983818403986)) (lf 4228358203) (lf 53332555702301) (lf 141304358969585))) (node (node (node (lf 2483101701) (lf 3522869) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 138553498501216) (lf 125906229469349) (lf 125906229469349)) (lf 680003) (lf 1062977070778040484)) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (lf 1532079) (lf 6241787981) (lf 132507057627309)) (node (node (lf 30238247673875) (lf 131951596797976) (lf 30238247673875) (lf 30238247673875)) (lf 16174686377) (lf 1761491) (lf 137454121795762)) (node (node (lf 6936696433977169445004) (lf 126455917625396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1548349) (lf 16980353229) (lf 9482770506747171700960))) (node (node (node (lf 13221798021) (lf 3227973) (lf 13221798021) (lf 13221798021)) (node (lf 56627600613383) (lf 16108052592) (lf 56627600613383) (lf 56627600613383)) (lf 15369543813) (lf 1071983720075411622)) (node (node (lf 13892706439) (lf 3473779) (lf 13892706439) (lf 13892706439)) (lf 15906250925) (lf 8707854109071898083468) (lf 110620845065368920025317422)) (node (node (lf 12282159251) (lf 16644276252) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 52232641372183) (lf 17114816731)) (node (node (lf 999903581619568790) (lf 131953610063926) (lf 999903581619568790) (lf 999903581619568790)) (lf 12685058205) (lf 140202833862875) (lf 3211529))) (node (node (node (lf 11208417415) (lf 3408215) (lf 11208417415) (lf 11208417415)) (lf 8486322024707362447522) (lf 7896134315035445444742) (lf 136905372803273)) (node (node (lf 10403094675) (lf 3441023) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14966972559) (lf 62129856946257)) (node (node (lf 1261025489527685128) (lf 15436374118) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 846776247694688404) (lf 6376087579) (lf 1139548160517701820)) (node (node (lf 1319057) (lf 16107724912) (lf 1319057) (lf 1319057)) (lf 1564859) (lf 1843297) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3309867) (lf 1204357) (lf 1204357)) (node (lf 29139809902597) (lf 14362173526) (lf 29139809902597) (lf 29139809902597)) (lf 12685025441) (lf 106993846205060452603936802)) (node (node (lf 110510650499205) (lf 3375461) (lf 110510650499205) (lf 110510650499205)) (lf 1044928033423917192) (lf 1695949) (lf 62129722662957)) (node (node (lf 86321931657349) (lf 10939990040) (lf 86321931657349) (lf 86321931657349)) (lf 97318524493969) (lf 132505178579089) (lf 1007699)) (node (node (lf 85835946946058649289785356) (lf 15771959336) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 4228341787) (lf 12839492372788972978204) (lf 17249067249))) (node (node (node (lf 2483200005) (lf 3473719) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 15772450916) (lf 125905692565637) (lf 125905692565637)) (lf 1728707) (lf 1892455)) (node (node (lf 112711552966797) (lf 3285391) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 7315628109) (lf 9298240007368016167084)) (node (node (lf 47832447000599) (lf 10940022812) (lf 47832447000599) (lf 47832447000599)) (lf 1466419) (lf 14430134419) (lf 2040040)) (node (node (lf 8117414155484147122316) (lf 16644472884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 33538661785629) (lf 9298167940976811278492) (lf 3227907))) (node (node (node (lf 2617319431) (lf 3227975) (lf 2617319431) (lf 2617319431)) (node (lf 88859811120685952352403462) (lf 16913358972) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 56630687883271) (lf 128108608659625)) (node (node (lf 82209907429036952849072136) (lf 3187075) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 7449747535) (lf 132507192058031)) (node (node (lf 14429642887) (lf 12080930868) (lf 14429642887) (lf 14429642887)) (lf 33538661720085) (lf 1540282755446259734) (lf 68726792364093)) (node (node (lf 1318945) (lf 1638467) (lf 1318945) (lf 1318945)) (lf 16980091037) (lf 15101321431) (lf 3457297))) (node (node (node (lf 1122313) (lf 3539287) (lf 1122313) (lf 1122313)) (lf 26940786663461) (lf 128107132035271) (lf 9150666052579048063144)) (node (node (lf 12013723795) (lf 83572547584016) (lf 12013723795) (lf 12013723795)) (lf 16040468655) (lf 62128917192783) (lf 1657386792662171728)) (node (node (lf 84122707067016) (lf 16107462768) (lf 84122707067016) (lf 84122707067016)) (lf 34638307581975) (lf 14832853203) (lf 1720444884832075838)) (node (node (lf 10805813401) (lf 16913031292) (lf 10805813401) (lf 10805813401)) (lf 17114325175) (lf 53332555735073) (lf 3178789)))) (node (node (node (node (lf 1335431) (lf 3211569) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 138552827412566) (lf 55528894341157) (lf 55528894341157)) (lf 140750240579760) (lf 1603340847750594628)) (node (node (lf 110511187435657) (lf 3506533) (lf 110511187435657) (lf 110511187435657)) (lf 483373) (lf 1695939) (lf 68726792429613)) (node (node (lf 10268876933) (lf 13087473688) (lf 10268876933) (lf 10268876933)) (lf 132503030849681) (lf 132506252353681) (lf 679987)) (node (node (lf 88521223397525) (lf 139649252048936) (lf 88521223397525) (lf 88521223397525)) (lf 12685107379) (lf 16980353243) (lf 17249050873))) (node (node (node (lf 10000343173) (lf 3277117) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 139653278580836) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13758963909) (lf 1612345298024710182)) (node (node (lf 1171471) (lf 3441009) (lf 1171471) (lf 1171471)) (lf 4094009381) (lf 15906513101) (lf 1957999)) (node (node (lf 100615582834835) (lf 13423050780) (lf 100615582834835) (lf 100615582834835)) (lf 3959873587) (lf 14832672917) (lf 8389615707)) (node (node (lf 14966595735) (lf 13087719478) (lf 14966595735) (lf 14966595735)) (lf 11658617006051033448476) (lf 53332690001999) (lf 3326211))) (node (node (node (lf 4765048839) (lf 3195211) (lf 4765048839) (lf 4765048839)) (node (lf 100616656707719) (lf 138554572243056) (lf 100616656707719) (lf 100616656707719)) (lf 127007486189767) (lf 136904835915977)) (node (node (lf 7674566190327676371080) (lf 3416479) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1433647) (lf 14027448519) (lf 140203773452463)) (node (node (lf 1253401) (lf 1638435) (lf 1253401) (lf 1253401)) (lf 11363464594523139899412) (lf 122060220809366) (lf 14020088513050138345532)) (node (node (lf 53328528744465) (lf 15033172035) (lf 53328528744465) (lf 53328528744465)) (lf 139100905906333) (lf 140202699612375) (lf 3408153))) (node (node (node (lf 22541666164741) (lf 3277149) (lf 22541666164741) (lf 22541666164741)) (lf 1333091880732508196) (lf 128106595131529) (lf 9150666052578913616040)) (node (node (lf 15944596496403) (lf 98965710602256) (lf 15944596496403) (lf 15944596496403)) (lf 16040583343) (lf 12396716465226540220432) (lf 1657386792527724592)) (node (node (lf 1270046982634954770) (lf 16912769148) (lf 1270046982634954770) (lf 1270046982634954770)) (lf 1396149973036613654) (lf 16846151899) (lf 1153061709118554334)) (node (node (lf 15100813465) (lf 15034024032) (lf 15100813465) (lf 15100813465)) (lf 12819325111) (lf 1585320401457250336) (lf 3211559)))) (node (node (node (node (lf 873787397950718084) (lf 3391797) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517413531813) (lf 15033262176) (lf 99517413531813) (lf 99517413531813)) (lf 140750106263712) (lf 125909316706469)) (node (node (lf 7379454313395251101828) (lf 3424615) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417379) (lf 1925339) (lf 132507057823949)) (node (node (lf 12147990677) (lf 125354526933016) (lf 12147990677) (lf 12147990677)) (lf 11879686289) (lf 1728595) (lf 2056371)) (node (node (lf 121506572230797) (lf 13423247412) (lf 121506572230797) (lf 121506572230797)) (lf 16845889723) (lf 16980386013) (lf 141303956250849))) (node (node (node (lf 11074117765) (lf 3309887) (lf 11074117765) (lf 11074117765)) (node (lf 30239724216359) (lf 16644882534) (lf 30239724216359) (lf 30239724216359)) (lf 13490495621) (lf 1071984270166999238)) (node (node (lf 11745239183) (lf 3539313) (lf 11745239183) (lf 11745239183)) (lf 7315234829) (lf 13758931085) (lf 69826572574799)) (node (node (lf 14429659287) (lf 126454307012636) (lf 14429659287) (lf 14429659287)) (lf 12550840499) (lf 120960373522580) (lf 8255135803)) (node (node (lf 14966513807) (lf 125356540198966) (lf 14966513807) (lf 14966513807)) (lf 16980091067) (lf 69825364418639) (lf 3514795))) (node (node (node (lf 13355786375) (lf 3342667) (lf 13355786375) (lf 13355786375)) (node (lf 127005875364007) (lf 139654889193596) (lf 127005875364007) (lf 127005875364007)) (lf 127007083520135) (lf 132506789388489)) (node (node (lf 7674638256168252833928) (lf 3539325) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4228243495) (lf 14966972615) (lf 8855513644349823500462)) (node (node (lf 10330320810210796666888) (lf 15033720928) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103915996881045) (lf 1794139) (lf 139104127525053)) (node (node (lf 15100813469) (lf 15435874371) (lf 15100813469) (lf 15100813469)) (lf 69823216672815) (lf 14967038159) (lf 3522841))) (node (node (node (lf 84122371432583) (lf 3375457) (lf 84122371432583) (lf 84122371432583)) (lf 92919941079177) (lf 8560226109437932765320) (lf 1007723)) (node (node (lf 29138736029701) (lf 125353990062096) (lf 29138736029701) (lf 29138736029701)) (lf 26941189333009) (lf 132506252353743) (lf 141303419347153)) (node (node (lf 14698127515) (lf 100066832859176) (lf 14698127515) (lf 14698127515)) (lf 100617260679318) (lf 68725987057755) (lf 1148555359906676926)) (node (node (lf 811043) (lf 1925320) (lf 811043) (lf 811043)) (lf 140200551833775) (lf 141302345474209) (lf 3408169))))) (node (node (node (node (node (lf 155655) (lf 3195179) (lf 155655) (lf 155655)) (node (lf 1351717) (lf 123159664394326) (lf 1351717) (lf 1351717)) (lf 17248542909) (lf 1153045214430625952)) (node (node (lf 110512261111943) (lf 3514795) (lf 110512261111943) (lf 110512261111943)) (lf 792726454291169416) (lf 745549) (lf 1941613)) (node (node (lf 99516339626131) (lf 138548129792016) (lf 99516339626131) (lf 99516339626131)) (lf 11215841098488869093392) (lf 114912724066449) (lf 9445818464106941382832)) (node (node (lf 1286173) (lf 123156577386536) (lf 1286173) (lf 1286173)) (lf 4094124083) (lf 68725987057693) (lf 141304358969569))) (node (node (node (lf 4630585349) (lf 3359031) (lf 4630585349) (lf 4630585349)) (node (lf 125905424130181) (lf 139653010145376) (lf 125905424130181) (lf 125905424130181)) (lf 811075) (lf 1044961022799544484)) (node (node (lf 112710479126669) (lf 3309933) (lf 112710479126669) (lf 112710479126669)) (lf 1925295) (lf 7315529805) (lf 139104127590605)) (node (node (lf 47830433718291) (lf 16644243480) (lf 47830433718291) (lf 47830433718291)) (lf 132503030800529) (lf 1794259) (lf 17181909224)) (node (node (lf 8117288054694580748428) (lf 12080472116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 33539064504349) (lf 14832738461) (lf 3162371))) (node (node (node (lf 7231862348606289805445) (lf 3293509) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540203047) (lf 2031723) (lf 56628540203047) (lf 56628540203047)) (lf 8412634141899923931268) (lf 132506789404901)) (node (node (lf 13892968591) (lf 3539315) (lf 13892968591) (lf 13892968591)) (lf 12684992677) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 14429642899) (lf 138548935098396) (lf 14429642899) (lf 14429642899)) (lf 6863008549520194945170) (lf 1540282755446358086) (lf 17114816699)) (node (node (lf 999903581619568782) (lf 16644489270) (lf 999903581619568782) (lf 999903581619568782)) (lf 16980091061) (lf 15101321435) (lf 3227913))) (node (node (node (lf 13355901063) (lf 3424599) (lf 13355901063) (lf 13355901063)) (lf 8486285992611741450374) (lf 8486430125394151096454) (lf 136905372803241)) (node (node (lf 12013707411) (lf 3473791) (lf 12013707411) (lf 12013707411)) (lf 91277957943850287122137102) (lf 16040714383) (lf 62129856946225)) (node (node (lf 1261025489527668744) (lf 1335403) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 103366241058964) (lf 8255135771) (lf 1153060608667254972)) (node (node (lf 15100813457) (lf 2031683) (lf 15100813457) (lf 15100813457)) (lf 17114325179) (lf 53332690051153) (lf 3391773)))) (node (node (node (node (lf 1335429) (lf 3326251) (lf 1335429) (lf 1335429)) (node (lf 55528894308389) (lf 15772336214) (lf 55528894308389) (lf 55528894308389)) (lf 17248526513) (lf 15504023779)) (node (node (lf 92919001325701) (lf 3391845) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915957384) (lf 1679555) (lf 68727060930637)) (node (node (lf 99516339658901) (lf 92369177608216) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849705) (lf 132506252353737) (lf 1007667)) (node (node (lf 85837127537679366701088780) (lf 131952670539816) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 8254906427) (lf 15101305051) (lf 17249067233))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 125906229436549) (lf 131956697071716) (lf 125906229436549) (lf 125906229436549)) (lf 1859779) (lf 61029808136231)) (node (node (lf 774704907479523460) (lf 3342703) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288703013) (lf 7315496973) (lf 8855504637150434525356)) (node (node (lf 47832446984211) (lf 92369446043676) (lf 47832446984211) (lf 47832446984211)) (lf 3691421747) (lf 14698569875) (lf 17181909224)) (node (node (lf 8117414157133615890572) (lf 138550545711156) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 68723570810925) (lf 1826911) (lf 3252619))) (node (node (node (lf 4764803079) (lf 3293511) (lf 4764803079) (lf 4764803079)) (node (lf 100617059377319) (lf 17046683755) (lf 100617059377319) (lf 100617059377319)) (lf 12027664488512300269574) (lf 136905372803303)) (node (node (lf 82209907429036952849055752) (lf 3219847) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 15906349229) (lf 6375989319) (lf 140203907735759)) (node (node (lf 14429905047) (lf 12215148598) (lf 14429905047) (lf 14429905047)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 1711436586065690716)) (node (node (lf 18143888220177) (lf 1638595) (lf 18143888220177) (lf 18143888220177)) (lf 103915996946589) (lf 140202833862863) (lf 3522833))) (node (node (node (lf 13745036271623) (lf 3359067) (lf 13745036271623) (lf 13745036271623)) (lf 22542605918217) (lf 114912455614601) (lf 8855486620552901755048)) (node (node (lf 14161207443) (lf 85771570872336) (lf 14161207443) (lf 14161207443)) (lf 12819226791) (lf 62128917192781) (lf 1657386792662171696)) (node (node (lf 87971199107208) (lf 2031651) (lf 87971199107208) (lf 87971199107208)) (lf 1396149973036711974) (lf 16846135515) (lf 1720444884831944766)) (node (node (lf 10805813393) (lf 17046683715) (lf 10805813393) (lf 10805813393)) (lf 1564847) (lf 1585320401457348688) (lf 3195173)))) (node (node (node (node (lf 1597575) (lf 3309873) (lf 1597575) (lf 1597575)) (node (lf 55528894275589) (lf 139652339056726) (lf 55528894275589) (lf 55528894275589)) (lf 140750240579744) (lf 1603340847750594596)) (node (node (lf 110512261177481) (lf 3539301) (lf 110512261177481) (lf 110512261177481)) (lf 483375) (lf 1794255) (lf 110016824881924623630434348)) (node (node (lf 12147957909) (lf 13423018008) (lf 12147957909) (lf 12147957909)) (lf 11879686313) (lf 8855446076609906966728) (lf 1666398938913718322)) (node (node (lf 86322065875085) (lf 100067638165556) (lf 86322065875085) (lf 86322065875085)) (lf 12685107355) (lf 14832853149) (lf 141304224686305))) (node (node (node (lf 11074084997) (lf 3211583) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 15435915366) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 125907840344261) (lf 1612349146650951718)) (node (node (lf 9731956871) (lf 3457393) (lf 9731956871) (lf 9731956871)) (lf 3020201997) (lf 14027432077) (lf 69826572574823)) (node (node (lf 118207768879251) (lf 117658213859356) (lf 118207768879251) (lf 118207768879251)) (lf 3691405331) (lf 14765670596) (lf 8389615675)) (node (node (lf 14966841505) (lf 13423263798) (lf 14966841505) (lf 14966841505)) (lf 11658900734477227884572) (lf 69825498701911) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3244363) (lf 9597689991) (lf 9597689991)) (node (lf 127005875314855) (lf 139654083887216) (lf 127005875314855) (lf 127005875314855)) (lf 113812943986823) (lf 136904835915945)) (node (node (lf 7674638247921714299016) (lf 3441021) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3288719399) (lf 14966989007) (lf 131407143362735)) (node (node (lf 18143619768341) (lf 1638563) (lf 18143619768341) (lf 18143619768341)) (lf 1387141674136010772) (lf 118211594469526) (lf 1711436585126035516)) (node (node (lf 10805813401) (lf 15033983072) (lf 10805813401) (lf 10805813401)) (lf 9298010295745849426076) (lf 14967070935) (lf 3424537))) (node (node (node (lf 22541666230281) (lf 3342685) (lf 22541666230281) (lf 22541666230281)) (lf 1333088032240467976) (lf 128107132035209) (lf 893035)) (node (node (lf 29138736029715) (lf 13087408144) (lf 29138736029715) (lf 29138736029715)) (lf 16040452239) (lf 123709085573321) (lf 141303419363565)) (node (node (lf 1270064576834265106) (lf 17046683683) (lf 1270064576834265106) (lf 1270064576834265106)) (lf 105015642742935) (lf 14967070875) (lf 1153061709118554302)) (node (node (lf 15100813457) (lf 15302459492) (lf 15100813457) (lf 15100813457)) (lf 140200551866551) (lf 1585320401323032608) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3424565) (lf 1089541) (lf 1089541)) (node (lf 95119098552453) (lf 15772418144) (lf 95119098552453) (lf 95119098552453)) (lf 1597507) (lf 130307766132933)) (node (node (lf 1155085) (lf 3457383) (lf 1155085) (lf 1155085)) (lf 1532077) (lf 1053962173398220994) (lf 132507057823917)) (node (node (lf 12147925125) (lf 126454038577176) (lf 12147925125) (lf 12147925125)) (lf 16174686381) (lf 6107619411) (lf 1859795)) (node (node (lf 103914386137229) (lf 117659824472116) (lf 103914386137229) (lf 103914386137229)) (lf 12550824091) (lf 15101304989) (lf 17249018097))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 56628003282983) (lf 138553901154406) (lf 56628003282983) (lf 56628003282983)) (lf 125907571875973) (lf 1071984270166999206)) (node (node (lf 13892722831) (lf 3359091) (lf 13892722831) (lf 13892722831)) (lf 11879686309) (lf 15906611405) (lf 69826572574767)) (node (node (lf 100615582834823) (lf 10469859356) (lf 100615582834823) (lf 100615582834823)) (lf 12148170899) (lf 14765555860) (lf 17114833147)) (node (node (lf 14966841495) (lf 126456051843126) (lf 14966841495) (lf 14966841495)) (lf 103916399665309) (lf 12913288357932669026382) (lf 3547567))) (node (node (node (lf 10134610055) (lf 3178833) (lf 10134610055) (lf 10134610055)) (lf 127005338427527) (lf 127008023109831) (lf 136904835899593)) (node (node (lf 1204243) (lf 3359103) (lf 1204243) (lf 1204243)) (lf 3154436111) (lf 16040714439) (lf 9372026984762365821102)) (node (node (lf 10330320810210796666888) (lf 15301640227) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 103366241173668) (lf 6376104027) (lf 1153060609606910172)) (node (node (lf 10805780625) (lf 15436636262) (lf 10805780625) (lf 10805780625)) (lf 1432179320012849198) (lf 17114587351) (lf 3195163))) (node (node (node (lf 92918464454791) (lf 3408225) (lf 92918464454791) (lf 92918464454791)) (lf 97318121808009) (lf 1044945627757707400) (lf 1941739)) (node (node (lf 29139004465157) (lf 126453501706256) (lf 29139004465157) (lf 29139004465157)) (lf 62125695688745) (lf 123709085573265) (lf 9445818464107210014928)) (node (node (lf 120407060603027) (lf 11274838056) (lf 120407060603027) (lf 120407060603027)) (lf 104465886920854) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 1351843) (lf 16107765872) (lf 1351843) (lf 1351843)) (lf 17114325175) (lf 1153045214564942032) (lf 3424553))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3244331) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (lf 17248542897) (lf 1859683)) (node (node (lf 84122371432581) (lf 3539297) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957412) (lf 745551) (lf 68727060930661)) (node (node (lf 10537312403) (lf 139647641436176) (lf 10537312403) (lf 10537312403)) (lf 11216124826914795126800) (lf 132506252353741) (lf 9445818463007429755056)) (node (node (lf 51129237020685) (lf 125355600674856) (lf 51129237020685) (lf 51129237020685)) (lf 4094124059) (lf 68725718491165) (lf 17249067257))) (node (node (node (lf 1409392645) (lf 3408183) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499013) (lf 126459138850916) (lf 99517413499013) (lf 99517413499013)) (lf 1614019) (lf 1062975421309026468)) (node (node (lf 112711552868493) (lf 3342701) (lf 112711552868493) (lf 112711552868493)) (lf 1532067) (lf 6241755205) (lf 139104127590573)) (node (node (lf 30238247673863) (lf 138548666662936) (lf 30238247673863) (lf 30238247673863)) (lf 16174686353) (lf 1728659) (lf 17181909224)) (node (node (lf 8117414157133615939732) (lf 15772057652) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570860085) (lf 16980353181) (lf 3187075))) (node (node (node (lf 1105927) (lf 3342661) (lf 1105927) (lf 1105927)) (node (lf 56628540137479) (lf 2031851) (lf 56628540137479) (lf 56628540137479)) (lf 1630279) (lf 136904835916005)) (node (node (lf 927837190414786694) (lf 3252619) (lf 927837190414786694) (lf 927837190414786694)) (lf 11611185293) (lf 5436465223) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 139648446742556) (lf 118209782145171) (lf 118209782145171)) (lf 1482805) (lf 1540282755446358038) (lf 9372081034554964132026)) (node (node (lf 999903581619536014) (lf 138550679928886) (lf 999903581619536014) (lf 999903581619536014)) (lf 12684992669) (lf 123710025162959) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3473751) (lf 13356032135) (lf 13356032135)) (lf 8486322024707295297670) (lf 8486466157489704943750) (lf 132506789159081)) (node (node (lf 14161191059) (lf 3506559) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 8781650092566125265038) (lf 62129856716849)) (node (node (lf 720660063086346376) (lf 1925283) (lf 720660063086346376) (lf 720660063086346376)) (lf 1499191) (lf 104576584825608357357961242) (lf 2089087)) (node (node (lf 1843361) (lf 2031811) (lf 1843361) (lf 1843361)) (lf 12819292335) (lf 53332690051105) (lf 3490077)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 55528088969221) (lf 131955757547606) (lf 55528088969221) (lf 55528088969221)) (lf 17248526497) (lf 8634112179769926238370)) (node (node (lf 110511187370117) (lf 3424613) (lf 110511187370117) (lf 110511187370117)) (lf 1044931881915941000) (lf 1794253) (lf 68727060930605)) (node (node (lf 10537345173) (lf 98966247473176) (lf 10537345173) (lf 10537345173)) (lf 11879702673) (lf 123709085524113) (lf 811091)) (node (node (lf 85837127663781805736280084) (lf 16644374568) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 8254873627) (lf 139103322218715) (lf 141304224751857))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 16644866148) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 1612349146651181126)) (node (node (lf 918828891648401540) (lf 3375473) (lf 918828891648401540) (lf 918828891648401540)) (lf 4094042157) (lf 14027432133) (lf 9298240007368015970476)) (node (node (lf 47832446984199) (lf 98966515908636) (lf 47832446984199) (lf 47832446984199)) (lf 3959857203) (lf 14832787605) (lf 2056315)) (node (node (lf 14966595739) (lf 139650057355316) (lf 14966595739) (lf 14966595739)) (lf 68723570810909) (lf 53332690034775) (lf 3260675))) (node (node (node (lf 2617434119) (lf 3342663) (lf 2617434119) (lf 2617434119)) (node (lf 96218610196615) (lf 17047576702) (lf 96218610196615) (lf 96218610196615)) (lf 12027736546106338197510) (lf 132506789404873)) (node (node (lf 97316511015053) (lf 3375485) (lf 97316511015053) (lf 97316511015053)) (lf 15906218125) (lf 7449731143) (lf 140203907735727)) (node (node (lf 118209782145159) (lf 1335363) (lf 118209782145159) (lf 118209782145159)) (lf 1387141674136125460) (lf 122609976533143) (lf 1711436586065690684)) (node (node (lf 53328528777241) (lf 14362001475) (lf 53328528777241) (lf 53328528777241)) (lf 139100905971885) (lf 15101321423) (lf 3277077))) (node (node (node (lf 22541666164743) (lf 3391835) (lf 22541666164743) (lf 22541666164743)) (lf 26940786663433) (lf 128106595147913) (lf 9150634525732254580904)) (node (node (lf 7748434236364146507923) (lf 10939924496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11745419407) (lf 53331750395921) (lf 13577312605488510795824)) (node (node (lf 87971199090824) (lf 2031779) (lf 87971199090824) (lf 87971199090824)) (lf 1396149973036711958) (lf 14832853147) (lf 1720444884026638398)) (node (node (lf 15100813469) (lf 17047249022) (lf 15100813469) (lf 15100813469)) (lf 17114325167) (lf 1585320401457348640) (lf 3227941)))) (node (node (node (node (lf 1335443) (lf 3326257) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 125359358771296) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1153025970829394080) (lf 1603336999258325028)) (node (node (lf 110512261243017) (lf 3359079) (lf 110512261243017) (lf 110512261243017)) (lf 10994736881380318609442) (lf 1925327) (lf 110016824868412175078228012)) (node (node (lf 99516339626117) (lf 117657945423896) (lf 99516339626117) (lf 99516339626117)) (lf 97318390276241) (lf 8855378520966094717072) (lf 2056419)) (node (node (lf 121506572230805) (lf 12080144436) (lf 121506572230805) (lf 121506572230805)) (lf 16845873339) (lf 139103053766813) (lf 17249050865))) (node (node (node (lf 13221568645) (lf 3244351) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 15772467302) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 112713432342661) (lf 128108608413863)) (node (node (lf 96216999387271) (lf 3482023) (lf 96216999387271) (lf 96216999387271)) (lf 7315234853) (lf 14832738501) (lf 62129856897103)) (node (node (lf 10268893319) (lf 123155772080156) (lf 10268893319) (lf 10268893319)) (lf 3959840787) (lf 14765670548) (lf 8523833435)) (node (node (lf 10403111055) (lf 117659958689846) (lf 10403111055) (lf 10403111055)) (lf 12685107381) (lf 69825498701903) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3260747) (lf 10134560903) (lf 10134560903)) (node (lf 127004935774343) (lf 16913465468) (lf 127004935774343) (lf 127004935774343)) (lf 127008023060679) (lf 128108608430249)) (node (node (lf 7674638256168252850316) (lf 3473789) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 4228259887) (lf 16040730831) (lf 140203773255855)) (node (node (lf 13745439023113) (lf 14362001443) (lf 13745439023113) (lf 13745439023113)) (lf 103915996995749) (lf 122060220711062) (lf 141304224768221)) (node (node (lf 10805813393) (lf 15301640259) (lf 10805813393) (lf 10805813393)) (lf 1564735) (lf 17114587355) (lf 3473689))) (node (node (node (lf 9739988966106397196292) (lf 3211615) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1333091880732508168) (lf 1044949476249747652) (lf 909419)) (node (node (lf 15944596496389) (lf 13422952464) (lf 15944596496389) (lf 15944596496389)) (lf 8781505959783715618958) (lf 132505178595529) (lf 132507192107217)) (node (node (lf 10537361555) (lf 17046986878) (lf 10537361555) (lf 10537361555)) (lf 104465887019174) (lf 9224371956933029675162) (lf 1153061709118423230)) (node (node (lf 303139) (lf 15436677222) (lf 303139) (lf 303139)) (lf 17114325179) (lf 141302345490653) (lf 3309863)))) (node (node (node (node (lf 872488965) (lf 3473717) (lf 872488965) (lf 872488965)) (node (lf 125905692598437) (lf 131956428636256) (lf 125905692598437) (lf 125905692598437)) (lf 565315) (lf 128108474179749)) (node (node (lf 9887797121270329483268) (lf 3506535) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1925293) (lf 1679437) (lf 139104396091597)) (node (node (lf 6641530511650192507012) (lf 10201423896) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 132503030833297) (lf 5839151123) (lf 1859763)) (node (node (lf 121506572181645) (lf 123157382692916) (lf 121506572181645) (lf 121506572181645)) (lf 16845856923) (lf 139103322218701) (lf 17249018081))) (node (node (node (lf 11074183301) (lf 3547567) (lf 11074183301) (lf 11074183301)) (node (lf 30239321546759) (lf 139653412798566) (lf 30239321546759) (lf 30239321546759)) (lf 15369609413) (lf 1044962122311188646)) (node (node (lf 113811198713999) (lf 3391859) (lf 113811198713999) (lf 113811198713999)) (lf 12685025453) (lf 14832738445) (lf 69826438291535)) (node (node (lf 118207768879239) (lf 15771861020) (lf 118207768879239) (lf 118207768879239)) (lf 12550856883) (lf 1761367) (lf 16980599003)) (node (node (lf 855771900466610318) (lf 12214689846) (lf 855771900466610318) (lf 855771900466610318)) (lf 139100906021021) (lf 12913288357382577635406) (lf 3383707))) (node (node (node (lf 11208351879) (lf 3293521) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 118211393151111) (lf 136904835899561)) (node (node (lf 1543675923) (lf 3383707) (lf 1543675923) (lf 1543675923)) (lf 7449468967) (lf 13893165199) (lf 9372022478413690945710)) (node (node (lf 1261025489527685140) (lf 15302156388) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 103366241173652) (lf 6241869907) (lf 1153060609606910140)) (node (node (lf 1319065) (lf 1597547) (lf 1319065) (lf 1319065)) (lf 1432213954964701230) (lf 17114587343) (lf 3244315))) (node (node (node (lf 110510650499207) (lf 3440993) (lf 110510650499207) (lf 110510650499207)) (lf 128104984289445) (lf 1044949476249747592) (lf 1958123)) (node (node (lf 10182836931262867980292) (lf 15771762704) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 62125695688721) (lf 132505178595473) (lf 9445818464107210014896)) (node (node (lf 12550627475) (lf 13087604776) (lf 12550627475) (lf 12550627475)) (lf 855784546461073558) (lf 68725718605853) (lf 141304359002353)) (node (node (lf 1368227) (lf 2031816) (lf 1368227) (lf 1368227)) (lf 17114325167) (lf 1013431976714698912) (lf 3457321))))) (node (node (node (node (node (lf 1106053) (lf 3260715) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 17248542881) (lf 6913040483)) (node (node (lf 92918464454789) (lf 3228003) (lf 92918464454789) (lf 92918464454789)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 62129722662989)) (node (node (lf 12147925139) (lf 85772107743256) (lf 12147925139) (lf 12147925139)) (lf 11879702697) (lf 123709085556881) (lf 1007715)) (node (node (lf 51131384569869) (lf 126455112319016) (lf 51131384569869) (lf 51131384569869)) (lf 8254890043) (lf 12839366271999406604316) (lf 141304358904033))) (node (node (node (lf 2483134469) (lf 3424567) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 15301697636) (lf 125906229502117) (lf 125906229502117)) (lf 1630403) (lf 1062977070777794724)) (node (node (lf 112711552835717) (lf 3211631) (lf 112711552835717) (lf 112711552835717)) (lf 1053944579064430754) (lf 7315497029) (lf 130307497500845)) (node (node (lf 47830433718279) (lf 139648178307096) (lf 47830433718279) (lf 47830433718279)) (lf 8855234388183685070992) (lf 14698602707) (lf 2097401)) (node (node (lf 8117414157133615939724) (lf 131953475846196) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 68723570860061) (lf 139103053652125) (lf 3195139))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1543577607) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 16912449643) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 56630687948871) (lf 128108608659657)) (node (node (lf 1187857) (lf 3449251) (lf 1187857) (lf 1187857)) (lf 15906218149) (lf 6376005711) (lf 132507192058063)) (node (node (lf 12282159239) (lf 11275624488) (lf 12282159239) (lf 12282159239)) (lf 33538661834789) (lf 1540278906820018198) (lf 2072701)) (node (node (lf 999903581216882830) (lf 139650191573046) (lf 999903581216882830) (lf 999903581216882830)) (lf 16980091053) (lf 140202833862871) (lf 3326221))) (node (node (node (lf 7305658333200028598407) (lf 3490135) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1384489) (lf 128106595147973) (lf 136904835670185)) (node (node (lf 10403111059) (lf 3539327) (lf 10403111059) (lf 10403111059)) (lf 12819243183) (lf 1712209) (lf 62129722499121)) (node (node (lf 87971199107220) (lf 16107044899) (lf 87971199107220) (lf 87971199107220)) (lf 34638307680295) (lf 14967087323) (lf 1720444884832075870)) (node (node (lf 88521223381137) (lf 16912449603) (lf 88521223381137) (lf 88521223381137)) (lf 1564855) (lf 53332689952801) (lf 3522845)))) (node (node (node (node (lf 1204359) (lf 3178801) (lf 1204359) (lf 1204359)) (node (lf 29140078338053) (lf 16644751446) (lf 29140078338053) (lf 29140078338053)) (lf 104466222547104) (lf 1876069)) (node (node (lf 110512261111941) (lf 3457381) (lf 110512261111941) (lf 110512261111941)) (lf 385069) (lf 1925325) (lf 68726792429645)) (node (node (lf 99516071190661) (lf 10201096216) (lf 99516071190661) (lf 99516071190661)) (lf 16174686383) (lf 132505178546321) (lf 811059)) (node (node (lf 85837127663781805736230924) (lf 138549740404776) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 12819341499) (lf 123709890977949) (lf 141304224751841))) (node (node (node (lf 9463472261) (lf 3178813) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 138553766936676) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1459208065340948484) (lf 1612349146651181094)) (node (node (lf 918828892453707908) (lf 3408241) (lf 918828892453707908) (lf 918828892453707908)) (lf 7315267629) (lf 14832771277) (lf 9298226494919463764140)) (node (node (lf 10268893331) (lf 13087506460) (lf 10268893331) (lf 10268893331)) (lf 3557187603) (lf 14161584277) (lf 8523849851)) (node (node (lf 10805764239) (lf 12214362166) (lf 10805764239) (lf 10805764239)) (lf 68723570745373) (lf 69825498701915) (lf 3293443))) (node (node (node (lf 4764917767) (lf 3162443) (lf 4764917767) (lf 4764917767)) (node (lf 127005338443943) (lf 16644964464) (lf 127005338443943) (lf 127005338443943)) (lf 118211393167559) (lf 132506789404841)) (node (node (lf 6493974569610265067656) (lf 3391869) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8707709976289488437388) (lf 7449862223) (lf 140203773452495)) (node (node (lf 7896026202252887867526) (lf 1597603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 1387137825643986964) (lf 122060220809414) (lf 1711436586065559612)) (node (node (lf 53328528777233) (lf 14362894422) (lf 53328528777233) (lf 53328528777233)) (lf 139100905971869) (lf 17114603743) (lf 3375385))) (node (node (node (lf 13745036271621) (lf 3178845) (lf 13745036271621) (lf 13745036271621)) (lf 26940786647049) (lf 128107132035269) (lf 9150666052579047833768)) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (lf 16040452263) (lf 62128917192721) (lf 1657386792661942320)) (node (node (lf 1269787) (lf 16912449571) (lf 1269787) (lf 1269787)) (lf 1396146124410372118) (lf 14967070931) (lf 140204578824383)) (node (node (lf 10805780625) (lf 14362935382) (lf 10805780625) (lf 10805780625)) (lf 2089151) (lf 12986944728738600452128) (lf 3326245)))) (node (node (node (node (lf 1597587) (lf 3375413) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 126458870415456) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 140750240481440) (lf 1603340847750348836)) (node (node (lf 6198790635083801870468) (lf 3408231) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1433773) (lf 1794243) (lf 139104396091621)) (node (node (lf 10537312389) (lf 123155503644696) (lf 10537312389) (lf 10537312389)) (lf 132503030833321) (lf 8855446076609906966672) (lf 2056403)) (node (node (lf 103914386186381) (lf 13087703092) (lf 103914386186381) (lf 103914386186381)) (lf 12819325083) (lf 15101305037) (lf 17249050849))) (node (node (node (lf 10000375941) (lf 3277119) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 15369576645) (lf 131407143297191)) (node (node (lf 113809185431687) (lf 3506545) (lf 113809185431687) (lf 113809185431687)) (lf 7315365933) (lf 15906480325) (lf 62129856897071)) (node (node (lf 12282175639) (lf 125354795368476) (lf 12282175639) (lf 12282175639)) (lf 12282405043) (lf 14094467220) (lf 8523833403)) (node (node (lf 14966546583) (lf 123157516910646) (lf 14966546583) (lf 14966546583)) (lf 12685107357) (lf 69825364451415) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3293515) (lf 11208302727) (lf 11208302727)) (node (lf 100617059360903) (lf 17047683198) (lf 100617059360903) (lf 100617059360903)) (lf 118210990497927) (lf 136905372803301)) (node (node (lf 7674638256168252850312) (lf 3506557) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7449485359) (lf 14027448463) (lf 9372026984762366017710)) (node (node (lf 18143619751945) (lf 14362632278) (lf 18143619751945) (lf 18143619751945)) (lf 99517816152213) (lf 999917328870719638) (lf 141304224522429)) (node (node (lf 1319069) (lf 15302418532) (lf 1319069) (lf 1319069)) (lf 69823216705591) (lf 140202699579599) (lf 3490073))) (node (node (node (lf 9740061023700435124228) (lf 3318163) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1333091880732491784) (lf 936859236700815496) (lf 876643)) (node (node (lf 29139004497941) (lf 117657408552976) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 114912858284177) (lf 141303419363505)) (node (node (lf 12550643867) (lf 98967321215016) (lf 12550643867) (lf 12550643867)) (lf 104465887019158) (lf 1810525) (lf 1153061708313116862)) (node (node (lf 319523) (lf 1638507) (lf 319523) (lf 319523)) (lf 12819292335) (lf 141302345474257) (lf 3375401)))) (node (node (node (node (lf 1409359877) (lf 3506485) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 16644833376) (lf 99517145063557) (lf 99517145063557)) (lf 581699) (lf 1062977070778040516)) (node (node (lf 86321394720901) (lf 3539303) (lf 86321394720901) (lf 86321394720901)) (lf 1433763) (lf 5436448837) (lf 139104396091565)) (node (node (lf 1237015) (lf 15771828248) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 6107586579) (lf 1728691)) (node (node (lf 121508719730829) (lf 125356405981236) (lf 121508719730829) (lf 121508719730829)) (lf 9224227824150620029082) (lf 139103322218653) (lf 17248952545))) (node (node (node (lf 13221666949) (lf 3178821) (lf 13221666949) (lf 13221666949)) (node (lf 56628540153895) (lf 16107044971) (lf 56628540153895) (lf 56628540153895)) (lf 13758931077) (lf 1071984270166769830)) (node (node (lf 11745222791) (lf 3424627) (lf 11745222791) (lf 11745222791)) (lf 11879686285) (lf 15906480269) (lf 69826438291503)) (node (node (lf 118209782161559) (lf 131951865233436) (lf 118209782161559) (lf 118209782161559)) (lf 12282388627) (lf 52232641470535) (lf 16980598971)) (node (node (lf 999887088542466190) (lf 15772074038) (lf 999887088542466190) (lf 999887088542466190)) (lf 12685058221) (lf 123710025195735) (lf 3178761))) (node (node (node (lf 13355835527) (lf 3359063) (lf 13355835527) (lf 13355835527)) (lf 6715398561535624495238) (lf 127008023044231) (lf 128108474212521)) (node (node (lf 10134659219) (lf 3408255) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 16040845519) (lf 1974385)) (node (node (lf 1261021641035644936) (lf 15435874339) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 99517749035156) (lf 6241869851) (lf 1153060609606779068)) (node (node (lf 15100813465) (lf 16107044931) (lf 15100813465) (lf 15100813465)) (lf 12819325111) (lf 9371954918371161194702) (lf 3277083))) (node (node (node (lf 92919001325703) (lf 3473761) (lf 92919001325703) (lf 92919001325703)) (lf 128104447385737) (lf 1044949476249731208) (lf 1925347)) (node (node (lf 99516071190675) (lf 131951059927056) (lf 99516071190675) (lf 99516071190675)) (lf 62125695672361) (lf 123709085556937) (lf 8892402629997261095088)) (node (node (lf 14698111123) (lf 13423149096) (lf 14698111123) (lf 14698111123)) (lf 1531963) (lf 68725987057741) (lf 17249067261)) (node (node (lf 1466531) (lf 16913072252) (lf 1466531) (lf 1466531)) (lf 12819341489) (lf 1153045214564941984) (lf 3522857))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x296e22385b10a85 0x1f4e3e988c710f9 0xd8a43ec33706ed 0x1daa52ec115043e) (w 0xfb41534a5f8e5e 0x1c243b543e387c6 0x298e3c5860294c3 0x22bc445c8d11115)) (q (w 0x1ef442f854894cb 0x29a60b08a678f9e 0x153a535c3c106b9 0x237442f4a6d8bae) (w 0x29c646e882294df 0x5741b68a738f9e 0x23444674a758656 0x1d2c53cc87b14ef))) (q (q (w 0x15fc53ec5ed14f7 0x1c40024a7f8d1e 0x8e41b54a8180da 0x201410b829507b2) (w 0x1ea43d287ab0fd2 0x18ea541c0050f46 0x1acc3b44a858e3a 0x2bc05b80d2950f)) (q (w 0x1c5c3b84a898936 0x1a5c01f84429517 0x1cf43ad85330a6a 0x29bc3e74a8d8a46) (w 0xdb2548c545151f 0x2384415876b0e16 0x218c43387b70f72 0x2a4e38885448f6f)))) (q (q (q (w 0x1d6c54ac7170a69 0x2a66195836c952f 0x154254dc73b0eb5 0x237446d4a9d8272) (w 0x1552550c8cd153f 0x14da551c5c5089e 0x2a9e08d8aa58872 0x1d2c554ca77115d)) (q (w 0x3dc1a64aab8dd2 0x1e443ce8a20955b 0xf841f582a6955f 0x2ace0ee816a9563) (w 0x1f8a55ac6070c59 0x2ade43d87e391a2 0x2ae639d877f0ebd 0x287a55dc1130a69))) (q (q (w 0x1e4452c4abd83ca 0x232c4284abf8f0a 0x2b0e1e18ab89583 0x236c562c8dd10f1) (w 0x1c4a564c5f1158f 0x17fa45dc7bd1176 0x1dec3914acb8f16 0x206e463881a959b)) (q (w 0x2b3e29085db0aa1 0x2b462ed83ef0ee9 0x2afc52a877f14ad 0x226c45a886495a7) (w 0x2b5e538881695ab 0x1caa56cc3fb06f5 0xfec1bb4adb8cce 0x246432d892295bb))))) (q (q (q (q (w 0x197c30f4adf9226 0x2b16562885e95c3 0x220c4404ae38a86 0x283c5678a569103) (w 0x158c1c6817295cb 0x1ed440c834e871b 0x2b9e22a85528ac7 0x1d9a574c5c90aa1)) (q (w 0x10c42994aeb8e12 0x2bbe39d875c95db 0x176c578c4570aa9 0x1f6e46587da95e7) (w 0x1caa57ac8dd1199 0x44c4964af78cc2 0x2bee18982a695f3 0xb6e16f82db06d5))) (q (q (w 0xdaa16fc4310a75 0x142c3014afd9046 0x2c06089899895ff 0x2254581c8dd1159) (w 0x2c1e3338728960b 0x1f92584c7190eb9 0x44c4d647b98f72 0x2c2e46888ae8fcb)) (q (w 0x215a586c8790be1 0xa54243880910ee 0x2c4619d835c961f 0x41c00c4b13820e) (w 0x2c5e22b8018962b 0xdda58cc21906c5 0xf0c3af4b1b87aa 0x7741f78416963b)))) (q (q (q (w 0xa543d9880a963f 0x2c8629085349017 0x2c8e1f3825106f5 0x2c9652b83ef0389) (w 0x1852593c33f06ed 0x1cfc1534b298e1e 0x2a762ed8a9c9657 0x14d257cc10d15f1)) (q (w 0x12b423e4b2d8b4a 0xaec1534b2f88f6 0x2cce46888189663 0x27964b689e50031) (w 0x154a59ac883103d 0x41429d4b3788ae 0x2cee21885a31673 0xa9a59ec24b06f5))) (q (q (w 0x1c7c29c43f387e6 0x2c5e2138b16967f 0x2d060fd81fd0511 0x22525a1c6830ec5) (w 0x2d1e4448b4591ba 0xde25a4c7350ed5 0x202414a4b4b8e3e 0x2c0e58188da9013)) (q (w 0x2d3e3b68b4d8dde 0x15d25a8cb030ed1 0x15120bdc52b02f6 0x217c46d8b5394c2) (w 0x160c0c7485f8f7a 0x7fc1bc894a91b7 0xc841454b5583fa 0x208c1b74b578cca)))))) (q (q (q (q (q (w 0x206c46948238f7a 0xeb43a7834d1037 0x234a5acc0f70b06 0x206c3a74b5b918e) (w 0x2c5608d8b1496bb 0x1c825afc5830e9d 0x168c16f4b618ad6 0x2d960e785ee96c7)) (q (w 0x15425b3c09102d5 0x1d543904b698a42 0x206446887f88eab 0x426084816c96d7) (w 0xd2a5b6c4370c45 0x2dbe1d6858316ba 0x14ca5b8c7910e45 0x231c4314b738aee))) (q (q (w 0x2dd62a188e110c7 0x209a5bbc73b0ee1 0xdac413c8e1118e 0x23143d44b798ed6) (w 0x1ab25bdc005100a 0x2df630f8623058e 0x1ab416082c70519 0x22c446387fa96ff)) (q (w 0x29ee53d85ea8ff7 0x1de25c0c68b0afe 0x233c3a74b838e32 0x29e43a74b858f6a) (w 0x2df25c4c5f3170f 0xcac1a54b8b8882 0x2e3e19b835e971b 0x187a5c8c5b30a85)))) (q (q (q (w 0xcac1b54b938d46 0xef41e882a6972b 0xf461058614877b 0x3b23d8c7b30f61) (w 0xb0c15347b38676 0x21f41af835d07e2 0xcf43904b97866e 0x2e6e44085ea9733)) (q (w 0x220c4334b9d91ca 0x2c425cfc82b10cf 0x1cb43b54b118206 0x82c1384ba187aa) (w 0x2e9619e82a69747 0x17ca5d3c203069d 0x2b8c2f64a7994f2 0x26e434289c095c7))) (q (q (w 0x1344350849a9753 0x2eae21387030dfa 0x17b25d6cb870bd9 0x1d0c1534baf958a) (w 0x2e7e5cf836e9763 0x2ece094832b0a92 0x1f625daca770fa1 0x2ede0b187d98f76)) (q (w 0x106420b83c51561 0x13bc2f84bb983ae 0x1eac3d480049777 0x1ef63de8afc977b) (w 0x2bf617582e50821 0x1bf438184b10d5d 0x27cc34289fa977f 0x2f0e03981609783))))) (q (q (q (q (w 0xdda5e2c4a70e95 0x2e960fe8259174a 0x1ffa5e3c33706b5 0x1eec41647ff8f76) (w 0x2f2612782a6905b 0x267c342879b134d 0x2f360bb81a69797 0xa523ddc7bb1041)) (q (w 0x201414a4b7b96f6 0x2f3e387836a900b 0x121a5e8c7070c21 0xed4153485390a6) (w 0xf2c1dd82a697a7 0x22ce45a88b28797 0x17cc3788bd590fe 0x2f660bc857497af))) (q (q (w 0x1f425edc7410baa 0xd725eec81911a2 0xb0c1ae4bdf807a 0x2f8e27788f497c3) (w 0x2a025f2c7d30be5 0x1daa3d4c7ab0f52 0x29cc0b047ab8e16 0x1e943d180049503)) (q (w 0x1e960ba81c08f47 0x1ff25f3c3e7081d 0x2fa63ea87fd916a 0x151a5f5c1cd0bd9) (w 0x1a045d84bed973e 0x2fbe09281609763 0xe7a5f8c1e1081d 0x1cec3b94bf3867a)))) (q (q (q (w 0x2fde385876697eb 0x2fe60b18bdd069d 0x14d25fdc32b06dd 0x17b25fec0ef0aee) (w 0x11043114bff90f2 0x7342c18bfe9803 0x1ed4467874a97ff 0xfec3bc4c038d0a)) (q (w 0x301e07c8162980b 0x352604c1750349 0x1c2c3a74c0b8142 0x233c607c34d181b) (w 0xd323dac7b51032 0x17c240cc7d7166a 0x14ea59ac549158a 0x47c0e24c118882))) (q (q (w 0x16cc4c84c1382c2 0xcfc3904c159302 0x5d40764c178a4a 0x2edc4424c19820a) (w 0x306e31a8728976f 0x303e46b881f181d 0x1fda60ec08501a1 0x14945964c1f91ba)) (q (w 0x308e0bc81a49843 0x1d2a612c0e1037d 0x15dc3a54c278d0a 0xe741cd87209853) (w 0x1a341d5874c8737 0x121c5608874873b 0xbb406245bd8b7a 0x2b0604a816c818b))))))) (q (q (q (q (q (q (w 0x1baa5e9c3bf17a5 0xbec615c7671606 0x2b5c1a64c2d8d76 0x30be2e485fc95af) (w 0x1882618c5c916d1 0x14ea619c623096e 0x1fec13a4c35885a 0x30e63ff8270986f)) (q (w 0xdda61dc5210a6d 0x1c3c3094c3d826e 0x2234620c34f187f 0x234c41e88c71042) (w 0x12c437e482191b2 0x2d443754c438e06 0x3116386862c96a3 0xc345e94c478a8e))) (q (q (w 0xd6a624c4170826 0xb043ae87190576 0x313605c80d69897 0x1d9a627c6b30ecd) (w 0x231c4704b4d969a 0x314e3ce872698a3 0x3156322860b0c79 0x1d345adcb5b1119)) (q (w 0x31662e2854e98af 0x2f7e19b8bdf178d 0x316e29385bf0a9d 0x31760a285290aa5) (w 0x279262fc5210aa5 0x318e0308c61828a 0xa9a632c07311e9 0x1dd2633c3b7078a)))) (q (q (q (w 0x2bd444a4c698b9e 0x1a14317874d15eb 0x196c3944c6b8c0e 0xce4118835a98db) (w 0x1e743954c6f8536 0x18c032837898e3 0x37c01e89e498e7 0x31d619b835d178e)) (q (w 0x2c5263bc4db0db5 0x2c143164b15884e 0x182c31d4c798dd6 0x31f6328872898f7) (w 0x226437588c71161 0xf642db8b0e9163 0x131c251868d07ae 0x1bbc37587690ece))) (q (q (w 0x237446388ad11c2 0x8fc31988951132 0x18ba63fc6b30e5e 0x320634288b19162) (w 0x31ae39786b318d5 0x320630386b31901 0x43c0b6803306bd 0x321653286ea9907)) (q (w 0x319a643c30f082d 0x322620b841907ca 0xd7a645c7070c59 0x13fc3014c8d8226) (w 0x22322cec59d191f 0x314444c488d918e 0x2d363978b4c98a3 0x104c20c831b1561))))) (q (q (q (q (w 0x226e45a889a9923 0x1802649c5c90c01 0x225227cc4f90b8a 0x2340844895983e) (w 0x3256342874c983f 0x1d4264bc4450c81 0x223a64cc61716b6 0xc40b3488f916a)) (q (w 0xd429b4c9b82d6 0x327e01a853a993b 0x1caa650c6450e51 0x44c1ae4ca38c96) (w 0x329e1728416994b 0x32a61df8bd31562 0x104c20c83191561 0xc3405c82f49957))) (q (q (w 0xefc5e98ca91562 0x9641ba4ca99956 0x32be1ef82a6995b 0x1d8a658c177073d) (w 0xfa41ba4cb38b32 0x32de0bb81a4996b 0xbac1b9806104bd 0x2cc61738b3086e7)) (q (w 0x2cc265cc0590c79 0x10641ae83630672 0x32f608985369977 0x32fe3a58aa90de1) (w 0x3132660c0350c45 0x1c741af4cc38816 0x331e1748772998b 0x15523d8c7b10009)))) (q (q (q (w 0x1cbc65f4cc98b7e 0xe841ea84129997 0xf946538374999b 0x294c1808904994f) (w 0x334605980d6999f 0xd7a1f9c3f907e5 0xbbc1ba43f98456 0x21f4175837899a7)) (q (w 0x181c3174cd5866e 0x2f865f0835e99af 0x8dc66cc3d506f5 0x337635986ea99b7) (w 0x233e4678b0b0dd5 0xdea585c3d506e9 0xe40d54cdf85ca 0x2e5e66a8b9699c3))) (q (q (w 0x338e47483011241 0x1392672c3e910f9 0x2ec43b94ce78176 0x14dc21b823099d3) (w 0xc045284ceb86be 0xc0447a4ced9206 0x2ac420b4cef93f6 0x1841ba4cf183ca)) (q (w 0x33d6628876c99e7 0x323244cc8c71131 0x14d267bc1fb03fe 0xba45d84cf98b32) (w 0xf1c1dc82a699f7 0xa5c15083d299fb 0x3406305863899ff 0x337e1f28cdf082d)))))) (q (q (q (q (q (w 0x59a681c3e706f5 0x1cbc3b44d05826e 0x342622284769a0f 0x1ddc3ba86cd1761) (w 0xefc18d84189a17 0xa9c1fa87749a1b 0x19ec3ae4d0f9762 0x104c1ae8cbb0e32)) (q (w 0xb141184cbb8786 0x1740624d118072 0xdce0fe8372818b 0x982688c1fb1a21) (w 0x7fc1a1426183fa 0x1d1634087448687 0x119236ec67d0db9 0x19f436c4465884e))) (q (q (w 0x1b5e33e86d68db3 0x1832231c42708c5 0x109c230460d8856 0x110e212844288c3) (w 0x99212fc1fd04bd 0x7f4131426583fa 0x1b6e33e86da84c7 0x1ab2355c67b0d55)) (q (w 0x19ec35446ad8cf6 0x1abe33d86ae8d53 0x8b2118c1fb0461 0x7ec119422d83f6) (w 0x8d60fd82348467 0x2cc2117c1fb045d 0x19f463b4b3183f6 0x344e3cc8af698ef)))) (q (q (q (w 0x1a52085c10b14d5 0x19cc34946958ce6 0x9260fb82488d27 0x112a123c1f7048d) (w 0x107c226444b883e 0x8560fa8214889b 0x1b0a217c41d085d 0x19d436046c38cea)) (q (w 0x182633b86088d83 0x2c8a10bc1f5042d 0x5245794b23828e 0x34563c7872695e7) (w 0x2eaa625c3cd1895 0x19ec5bf429d853a 0x2eae1528c6e96ff 0x2a32637c1e11955))) (q (q (w 0x7846544a8d892e 0x2a260098a889953 0x12541c1f51505 0x1e9c00247af8f5e) (w 0x163d680048f4f 0xa523d6c8010529 0x201c14a48019006 0xb8e40682e2852b)) (q (w 0x121a401c84f090d 0x2154243480790a2 0x213e42b8486901b 0x1592243c859090d) (w 0x21b42b2485190d6 0x182644386088acb 0x1c4a42ac8bd0e25 0x230c3894857917e))))) (q (q (q (q (w 0x1c4e460871290b3 0x1592428c8dd10a1 0x234442a456591a2 0x1f2645a87c890ab) (w 0x215a171c8b505c5 0x220c3eb4857918e 0x1f9e41e87e68faf 0x1eb23e5c83d0f95)) (q (w 0x232440147ad9192 0x1fae46587ea9007 0x20023d3c8cb0f4d 0x232c40348019196) (w 0x1f0e46287c2900f 0x1fca3f6c8c50fd9 0x231442047f3918a 0x21064628848907b))) (q (q (w 0x12304c8c50c11 0x22a414a40059152 0x2036454880c852b 0x212a421c8771085) (w 0x21dc42e484990ee 0x1ebe43b87ae9097 0x1fba427c877109d 0x20ec3f047ef9076)) (q (w 0x1f1e41d87c68fc3 0x6240ac83b1029 0x10a400c44918922 0x109621280188853) (w 0x6241dc9dd0031 0x109c00c441b8836 0x10ae2158018884f 0x62245c48b0031)))) (q (q (q (w 0x25f400c4497892e 0x21ae4eb801890bb 0x62436c9cb0031 0x27b400c487793d2) (w 0x221e4f080189107 0x62454c9cf0031 0x276c00c48b59362 0x22fe4888018917b)) (q (w 0x62460c9d30031 0x23cc00c48c3932e 0x664978018918b 0x126a00bc0170935) (w 0x3424d48c7929e 0x4e009849a801b 0x183224dc965118d 0x258c41d460d8402))) (q (q (w 0x106e4a6841a9077 0x1822215c2010855 0x251c42e460983f2 0x21ae4ae886a90bb) (w 0x21da436c95310d9 0x25d4441487792e2 0x221e4b488869107 0x22d2454c9571151)) (q (w 0x258445e48b59296 0x22fe48488be917b 0x230a460c9591181 0x23b446248c39292) (w 0x664948018918b 0x2a32463cba506f5 0x1c54448c9891a 0x23461058c409197)))))))) (q (q (q (q (q (q (q (w 0x185a46ec6830c49 0x2ca41a548ed8416 0x10e421448f38416 0x166429a853b0a4a) (w 0xcbc1968b7a9223 0xd4c1a68209125f 0x196421b847e929f 0xcc11849638a16)) (q (w 0x23ca4b2c35f17c2 0x2792479cb331116 0x29140068013002e 0x265e445861292fb) (w 0x26c609d81310849 0x1eec4468c3f0695 0x1a143a688d911a6 0x20b41b649cb8416))) (q (q (w 0xb2c3af49cf91ce 0x12dc38b89d38d56 0x166454b85350a76 0x88419d835e93af) (w 0x27761f9837693b7 0x21724f0c42d0a6d 0x26824f4c1010222 0x1d6a4f6c9a70d66)) (q (w 0x149421249d393a6 0x1bc2544c53b1576 0x1cc27782770ff6 0xaf615e8cfa8ff7) (w 0x105c20987750eee 0x1fea546c5db07de 0x223c30947fb8602 0xd2c3838a97903a)))) (q (q (q (w 0x2ca6342820b1396 0x104c1868319195d 0xf9420b4ba58832 0x2e9467e830d1883) (w 0x272c3858b289957 0x2ca608f85529397 0xce4657c03d06b5 0xb9c1538bab9756)) (q (w 0x32ec20c84131896 0x184c383874a9897 0x1aaa67dc88b14ee 0xb045954d17858e) (w 0x2dea595c7630ebe 0x1dd268cc23b0482 0xf0c6254d1b8e76 0xf416382309897))) (q (q (w 0x1d7c38c835b06ba 0x2eac1ae4d1d8ec6 0xc341534bab8672 0x1a406c4d1f8632) (w 0x99c1018d1104ee 0x348e0908bbc9a43 0x181c359823f0c5d 0x2d262d78b489a4b)) (q (w 0x349e27484eb090d 0x1ba2694c7350ecd 0x16bc6944d2b8d0e 0x202a694c6e51a4e) (w 0x1b9469387690e6e 0x3d40b146e59692 0x34b611f8cd69693 0x9d2697c3391961))))) (q (q (q (q (w 0x22e2698c16106d2 0x50c0764d338fb2 0x5d419d8d358a52 0x1f44f24d378206) (w 0x240269dc0891a73 0x34f64b68a451a3e 0x34c63ff87d91a61 0x1a5269fcbab1a3d)) (q (w 0x1ec234ac84f1146 0x1b43d848a3824a 0x2b1c2f64d4180e2 0xcc4090836c9a87) (w 0x8f411c880b0f62 0x9dc13a820d040e 0x484199836c9a8b 0x351c6a08d449a8f))) (q (q (w 0x35161f383769a83 0x352619b8d478296 0x16bc2f64d4b9386 0xf9c1f789c69a9b) (w 0x354625d86aa9a9f 0x17444be4d538eba 0x3bc10183609aab 0x356605d80d49aaf)) (q (w 0x1dfc2ed83ef1a35 0x1f3600287cc9ab7 0x10926a6c57b1a99 0x357619d85510292) (w 0x110a6afc4b9015d 0x46429a4d618082 0x153a6b2c5a51ac7 0x3c40ae4d678bb6)))) (q (q (q (w 0x1ea44024d698242 0x8fc31847a99a62 0x35ae1f787769a63 0x25f26b6c45308ed) (w 0xf5c3d44d6f896a 0x35c625d875e8f53 0x25f26b9c44f14d9 0x2bbc3af84bb0b22)) (q (w 0x16845764d758e76 0x38408d8b169aef 0x17442ba85350a9e 0x35cc6bb897d0b22) (w 0x35e639d852112da 0x25f26bdc11b0a69 0x15446bec5d90ba6 0x35fe2908d770296))) (q (q (w 0x35ea6c0c0f10f5d 0x50c4be84270b22 0x153c2a88457089e 0x14846bb8d7d12da) (w 0x3616359862c9b07 0x115451c8d878c0e 0x8f41b74d89888a 0x3400988829b17)) (q (w 0x22406c4d8d949a 0x1dfc68d4d8f813e 0x334603e8cd09b23 0x3626c9c3ef0829) (w 0x27c044800d09ee 0x365e05080ce9b2b 0x13ac2f94d998166 0x367613781629b37)))))) (q (q (q (q (q (w 0x348a688cd1101b1 0xf5c4054d23824a 0x2bc2372cd290dca 0x41c4f28d298292) (w 0x148429985350872 0x58407a88a29b3f 0x27f2451c1631ad2 0x17c42bb85ab1b3e)) (q (w 0x228a6d0ca0f0be6 0xcc41eb836b04da 0x239c405882d0fb2 0xbfc17d86e51a4e) (w 0x290c4b58d4d1b42 0x360c4fe426d93c6 0x1a1430848a3941e 0x108c4ea89e71a9b))) (q (q (w 0x1cbc64a4da1883a 0xec641783b09b47 0x349a6d2c3870f5a 0x17cc39883871016) (w 0x20da6d3c7530e96 0x36a61c083dd052a 0x1d4c3a586791b49 0x36ae1ea84149b4b)) (q (w 0x14e425c803b0885 0x1d2a6d6c1190356 0x369e6d38daf8cf2 0x17ca6b1c5211ac5) (w 0x2cda6d3cda70dce 0x17642aa4b378292 0x52422b80131b63 0x36d6399874e9b67)))) (q (q (q (w 0x7346d24db7874e 0x33444f24da79b4e 0x164c4be4db99b1e 0x367c27b85031b77) (w 0x36f64fe8d371b72 0xbdc2f58dbf8b56 0x283c0e483011202 0x369446b88811282)) (q (w 0x1a1417f82fb12d6 0x228c52a8a2d039a 0x36e44fe4dc1868a 0x15dc6e04dc389ce) (w 0x250469b8dc31ac6 0xbdc50781c9039a 0x17b26e0c3011202 0x7ac46b88811b7e))) (q (q (w 0x25ac1a289411b4a 0xbec17b8a2d0d0a 0x3696180890105fe 0x57421880ef0a6d) (w 0x35cc2ac811f12fa 0x9b452b85bd15ca 0x14844f18a431a96 0x13ac3ec89fd141e)) (q (w 0x17b42f988d909d2 0x278c4b583451b4e 0x9b617f82fb0d0a 0x2ef467281251385) (w 0x58452b80f1023e 0x834397880502c6 0x33ec3a58db704de 0x221443d87d914ee))))) (q (q (q (q (w 0x290c4b58da504da 0x28b43428a0f13c6 0xbfc17d88a314aa 0x358c4a0426d9b82) (w 0x153a2dec5770b06 0x50c4f24d899b12 0x295c572cae515e6 0x283c2908aa71b12)) (q (w 0x41c4f086109b13 0x115c51c89e50c0e 0x27862908aa708aa 0x16a26d2c5ab1b11) (w 0x16f41364da78ace 0x9b64518a55141e 0x295c2ed8d3f1b79 0x25b4133874b0e5e))) (q (q (w 0xf045168685148a 0x168c6be4dbd9282 0x283c2908d890a6a 0x23345a289fd0232) (w 0x7444a089011b7a 0x295450781c9039a 0x25f26c4c8a3145a 0x35cc2c98dbd8b46)) (q (w 0x36fe08c85210a6a 0x2b9652b8ae5141d 0x1c1c35b823b1161 0x22046d285ee9163) (w 0x1bc445688b7168a 0x11dc0838d389b4b 0x17444be84310a6e 0x22c451c84550a9e)))) (q (q (q (w 0x13bc69389011016 0x278c521896b09ce 0x36942908d73154e 0x295c6df8941075e) (w 0x1d2c398872f070e 0xe1e3428a0f0ea6 0x22c60a1814913c9 0x154a630c14d18c1)) (q (w 0x234c44689e11162 0x36244fe8aa7070e 0x28b43428a0f0a42 0x16f413688a314aa) (w 0x9b64518a0f14aa 0xe1e16a82d70ed9 0x364a451c6b10e01 0x52c2a94d8983ae))) (q (q (w 0x364e3c48d929b4b 0xc1618287ad101d 0x203e278880310b5 0x1a4a42dc4550a9d) (w 0x1ec44224693855e 0x10740158dbf885e 0x370e19b835c9b83 0x346a6e2c77d16ed)) (q (w 0x52c5b44dc787f6 0x372e08f8b689b93 0xfa420883bf1a15 0x51443b4dcd8f12) (w 0xb4c1b84dcf829a 0x19cc6d74dd185aa 0x374e42584f09b5f 0x3f26c9c1e11b25))))))) (q (q (q (q (q (q (w 0x13c31840fd8f9a 0xb5c1698cd68f9b 0x132c267862c9bab 0x375e1e18dc2899f) (w 0x10ba3e6c04d0f99 0x128c3494dd9893e 0x377630386109bb7 0x2f1a6efc3c315dd)) (q (w 0x120c2784de18786 0xfa42084483890a 0x12942548616890b 0x378e34f8ab089e3) (w 0x19cc349880b1149 0x19e433a87668d27 0x37963628776914b 0x16d42f884c90ecd))) (q (q (w 0x1a44156874c9bcf 0x37ae5e8874c9bd3 0x2fba6f6c0410849 0xa41394bef80da) (w 0x5c009886a8053 0x1c413b4def801a 0x14845734df1841a 0x37d62ed8dc89be7)) (q (w 0x21da135c26b06dd 0x1ff413a4df78236 0x2fa413b4df98faa 0x1b1431f4dfb82c6) (w 0x37fe3838de69bfb 0x380629081190a71 0x1da26f6c1fb1bd9 0x12d42d44e038e6e)))) (q (q (q (w 0x1a7c5774e058a6e 0x66406a4e07879a 0x176427e81bf1c13 0x382e0a480b30026) (w 0x383605d84fd01a9 0x382c436809f001a 0x2cdc2124e0f93f2 0x14dc690836103fe)) (q (w 0xc94707850f154e 0x168c2c981190a42 0x36cc4624e0f9a6e 0x383c47e88f5154e) (w 0x14842c985a31a6e 0x12d46d38d5c9b67 0x3576290853706c2 0x6422b807d08ed))) (q (q (w 0x34846ae81070a62 0x23ac69f850f154e 0x36cc49e89291262 0x348629082670f42) (w 0x1b0269fc017084d 0x1f4c0b046c19156 0x154c2d5811f0bda 0x1c12455c5210a9e)) (q (w 0x18ea6aec4151bc6 0x381a6d3c6c904b2 0xc6c6854db38efa 0x37363c483e91b9a) (w 0x5c00680131151 0xf9c2084de39416 0x383e0ea8db89c0f 0x37245074e119a6e))))) (q (q (q (q (w 0x1c6c31c4e138b56 0x193422a86c50aae 0x385e34784869c2b 0xdcc70cc7150ef1) (w 0x1b146fe8e150c72 0x31842a8437388aa 0x41c5f08cea9bfb 0x154a675caa70676)) (q (w 0x35ba70ac457029a 0x14d429b8573089e 0x51408380ed18ba 0xcdc6fe8e1513ca) (w 0x11da6b7c521154e 0x1544be85010862 0x35cc2a785530ba2 0x155a70dc4570a42))) (q (q (w 0x387e2228e1d8a42 0x270a710c73f0ec1 0x35f42aa4d6f9ade 0xf8c6854e239162) (w 0x168c6d64e258f12 0x1d42713c3c103d6 0xab43a8c6130e0e 0x29dc44582af0556)) (q (w 0xc3c1f18ce89c53 0x202a674c7890636 0x350434883d707b2 0x29dc53887fd0e96) (w 0x1cbc3e887cf0faa 0xf0408c8dc29a83 0x38b62d0897c9c57 0x228a1b9c64d06e5)))) (q (q (q (w 0x2402451cd2d0d06 0xc6c1df80731b26 0x25b452285ab1c4a 0x29c5724e2f949e) (w 0x1ffc1398203059e 0x34b44be889f0d42 0x1dd435886cb0e82 0xefc3c483ef0eee)) (q (w 0x25b45228e250636 0x295c1b98a39047e 0x283c6a582670b56 0xb3e5408370814f) (w 0x293c52b8e2f014d 0x1d2c3d88e16814f 0x21ec3ec8a771ad2 0x1c3c1354a81910a))) (q (q (w 0x20b444686110c2e 0x127c3a588d911a6 0x2a042f9880f0946 0x25ac39785bd1b96) (w 0x1b403889e31486 0x1cf44be426b80e6 0x2ac434f80a50eba 0x25b452a8795082a)) (q (w 0x2960f08325148a 0x127c3a58b5b0c21 0x2f4c13580a495cb 0x35c4a080b90176) (w 0x143c0f08e1101b2 0x1a40398901064a 0x293c5168a4512da 0x2fbc07a8a80814b)))))) (q (q (q (q (q (w 0x9ae44287d902c6 0x234c44689e11155 0x17cc40784a30e96 0x143c708894104d6) (w 0x278c521896b018e 0x582135c5bd149e 0x203e44287d91b96 0x20241eb833106d9)) (q (w 0x35045388e291ba2 0x372c0b087d10f9e 0x290c4b58487109e 0xc9413548ab93c6) (w 0x17cc45584ed1202 0x16f43978a4f101e 0x203e3478ae484d7 0x1052135c26b141d))) (q (q (w 0x2952455c32503c2 0x16d42d5826b1b06 0x29c5078d4b0b5e 0x143c0f08d5c84d7) (w 0x9aa4f0c795064a 0x29c2da85af014a 0x283c51685ab1a96 0x2592052c9fd04da)) (q (w 0x10d428084770062 0x175c2a68c6312fa 0x37346728cb50ba2 0x18c2053c96d066e) (w 0x8fc3038d2d099a 0x58c6ab827284d7 0x34b444f87d90ffe 0x2404358871900e6)))) (q (q (q (w 0xfbc6c987770eea 0x28e41df831b047e 0x25b413383731c4a 0xdce5278789148a) (w 0x33a432686c51885 0xdca21ac7890d8a 0x295c05389c30bb6 0x293c5078a2d04ce)) (q (w 0x1ea2053c9fd04da 0x367c1828d211ad2 0x1a441eb83d903c2 0x29dc54f874b0ed6) (w 0x21ec43c87d90ffe 0x2eb42f683a1110a 0x1e5452a872f0b7a 0x278c521896b0bc2))) (q (q (w 0x35bc3b28a4f145a 0x148442d43739202 0x2d14451874a8a9b 0x17b443d887914ee) (w 0x27923d4c72f0b7a 0x1a7c083873d1196 0x29143b185350ebe 0x113c2a7485b9aca)) (q (w 0x216c2c888a392fa 0x1ea452a83c31aee 0x2a9c1b9854d1472 0x1a46b78a2d0a42) (w 0x1cc480850f064a 0x1ac43b34373949e 0x21e43268a9f0e06 0x16f43d485ed1472))))) (q (q (q (q (w 0x2941b947a98e5e 0x27f413680a7141e 0x3640d780d286e7 0x18c408f8e1e835f) (w 0x21e43ec8b4502c2 0x16f452a485b910a 0x17b2465c7950bda 0x1cf44514a818b7a)) (q (w 0x25f42278e229147 0x35dc451875f0b22 0x232c5408a550786 0x28e4303823f10b6) (w 0x216e2908aa70a9a 0x283a451c6c712f9 0x35bc1b98a4f10b6 0x27f41368a0f145a))) (q (q (w 0x115423e4373814a 0x2124404485b8c9a 0x1a4435f844b07ae 0x34b413586310ed6) (w 0x29dc5a28a9f0e96 0x21ec43c872f0b7a 0x25ac3ca88cb14aa 0x8fc3038a0f1486)) (q (w 0x29546bb8d7c8b7b 0x216c51c85bd0f52 0x143c1928a0f0a42 0x2941b98d6f145a) (w 0x1b403480a7141e 0x9b452780731202 0x14044be40a793fa 0x2edc54045bd89ea)))) (q (q (q (w 0x35dc29b8a5501de 0x29c6be85210862 0x283c4fe80a506e6 0x36b47138dba814b) (w 0x352053c3c10a42 0x2ec27e8491013e 0x29c71385931c16 0x29144b685211b5a)) (q (w 0x29e1928d370782 0xc94053850f1b71 0x7444a089011a6e 0x293c05281c9039a) (w 0x1ca2052c26d141e 0xe545d540a78c96 0x14dc25a844284db 0x2408383738a6a))) (q (q (w 0x1ea639f875c89fb 0x9ca465cd4314bd 0x1cbc5d64a8197d2 0x2ede006844295cb) (w 0x318e29a8537096a 0x342a690c82d113d 0x16bc4274d0b87fa 0x16bc4294d418b6a)) (q (w 0x1ef43fb4d438b6a 0x293400b8d8c8f7b 0x355e2228b289a97 0x5626aec7810e45) (w 0x1dec5774d698fae 0x2fa65f481609adf 0x1a143784d8384ea 0x31241788bd29b1b))))))))) (q (q (q (q (q (q (q (q (w 0x32a60f08c6f1952 0x367e18d830f054d 0x36e60ff81fb06b5 0x1c9a6ddc71906bd) (w 0x382e0528dd18f36 0x384639387851401 0x13bc6654e17814a 0x102c06c88f519de)) (q (w 0x15dc1b18513081a 0x37b421f803b006a 0x2f0408d85371642 0x17844fd89ff10da) (w 0x389629084fd0f22 0x153c335845f08b6 0x389e13385210e52 0x58c714c7d30be1))) (q (q (w 0x292718c0ef1c5f 0x1c9c70b8e0b1c4e 0x117c2a94e17814a 0x3894719c1491c4f) (w 0x1ca433585210bb2 0x385c3938e1104ce 0x62708c0a51c16 0x52470bc1190236)) (q (w 0x38d61e083629c4b 0x254c4fc8ca911e9 0x24a41e08db89c6f 0x113c22b8d3e9c73) (w 0x5c00988869a7f 0x2f542f74e3b9482 0x38fe2908aa69c7b 0x153a720c7310e95)))) (q (q (q (w 0x34fa721c44f0bb2 0x2da42a985730862 0x41c0a180ed0a6e 0x15ce71f85210676) (w 0x38fc2b98b371169 0x252e4a589bf0a42 0x1092722c07d08f9 0x389429b84310936)) (q (w 0x153c2a985d30286 0x38962908e431c7e 0x126a70bc1071c2d 0x391e00c84270b26) (w 0x5469b893d0ae5 0x2c842188e468ae7 0x38fc7128e170a6e 0x15ce2b985211c86))) (q (q (w 0x18f431c82ef04bd 0x183633f860c9a6f 0x389623e803508e9 0xd72723c1070a6d) (w 0x391c2134caf995e 0x38fc290845708ce 0x392e17886d89c93 0x1d2a6b8cd711add)) (q (w 0x2cdc4434af595ea 0x393e2b587449c9b 0x119c7248533054a 0x9a437544678a42) (w 0x22cc728c61319ae 0x252e6a4894a9ca7 0x1d9a72ac5290851 0x3842563c5ed158e))))) (q (q (q (q (w 0x524441494b9296 0x25d47248ceb0aa6 0x395e71f852104ce 0x99c4b48ceb1c99) (w 0x1d9a726ce3f0a42 0x7fc3904e598e5e 0x119e2908e4908ce 0x1cbc342858315e9)) (q (w 0x21ac45e88771a4a 0x15cc23385530286 0x38fc72b8e4d166e 0x1e143c8879b0a42) (w 0x1ca4328860d0e4e 0x15ce37286e888cf 0x29470884671295 0x1b9605181aa88cf))) (q (q (w 0x2a6a4a5c6cd0ee5 0x1c8a34ec69d0b42 0x38ac4994af58f1a 0x1acc7284e118b06) (w 0x27bc3288a070c0e 0x23545a2888d1166 0x1ca43a588cd11a6 0x1a143c28a130e5e)) (q (w 0x38445028e0b141a 0x29439380a508ce 0x39263c887269c23 0x2947088e4d9422) (w 0x119c4f74e1188ce 0x22b447185729ca3 0x2d1444d82fb05fe 0x8fc3598d251902)))) (q (q (q (w 0x31f472845738d0a 0x26d42b98a07014a 0x28147058a0d1c22 0x119c4aa89cd1412) (w 0x255626a86da8ae7 0x2943c285731425 0x3934052872708ce 0x110a052c0a508ce)) (q (w 0x133c2f84467896e 0x112e028844a899f 0x348c2b9c24506dd 0x382e40488050f5e) (w 0x133c26484c50c59 0x35c01780d48993 0x38462e8854e899f 0x18ea728c14310d5))) (q (q (w 0x118a72bc6391836 0x342134e5b89b6 0x14dc2cb858b01be 0x29f272ec0630a66) (w 0x1caa72fc1cd0b06 0x398e3308e618f36 0x35406b802f015d 0x39962798600805f)) (q (w 0x399e359872f1555 0x30ae359872f1855 0x1c9a734c09102d9 0x4040b34e6b8f06) (w 0x12f40ce80ae9cdb 0x34406b82bf006e 0x67626c8464806f 0x2d46342872f16a1)))))) (q (q (q (q (q (w 0x39be046810f02d9 0x39c6097813510b9 0x1d6a739c5990a75 0x1c7c65e4e758d2e) (w 0x39e664180351cef 0x118a674c6c519d1 0x4e45744e7b80b2 0x32e602b8cb895d3)) (q (w 0x1c9a73ec03510b9 0x1c242a24e7f8f0a 0x17b456285449d03 0x1940d9837a958b) (w 0x6ce29085530aa2 0x237a741c6830c21 0xeb452f872f170a 0x1dfc5fa4b858b06))) (q (q (w 0x3a1e042816c9d0b 0x154a744c0b90379 0x2172745c13f1696 0x13bc3784e8d80b2) (w 0x3a4604084289d1f 0x154c2a884d908c5 0x217274ac5291d27 0x5b40978135010a)) (q (w 0x4d40b54e9782ce 0x3a6e03c81db1d33 0x104a74ec6b30ed9 0x8c274fcd0d07c6) (w 0x1d4a750c0410c3a 0x1540b64ea396b6 0x1c245624ea582ce 0x1d4a754cbad1d4f)))) (q (q (q (w 0x2f841184a7994f2 0x1882756c35f1d57 0x187a34dc69b044e 0x334a757c6450c16) (w 0x33cc43e4cd385e2 0x1841314cf3866e 0xedc68f8bb89d63 0xf242d28ab89d67)) (q (w 0x19143058e569d6b 0x3ae632287249d6f 0x18b275dc6b90ecd 0x353275ec54915aa) (w 0x2b543184d4d8c0e 0x47c11b854915ab 0x1ba275fc37706ea 0x1acc6278b039606))) (q (q (w 0x3b0e29085329d83 0x319a759ceb318dd 0xfbc209877705d2 0x2ec2762cbb903ae) (w 0xfcc3bb877519a6 0x78468f840e99a7 0x3b2601c80ce9d8f 0x14ca765c7850ee9)) (q (w 0x2d146234ecd886e 0xf7c5984c4794de 0x31443b44b31978e 0x32ae0f98caa9d9f) (w 0x184a768c14d18bd 0x6dc0d14ed38c0e 0x146c56241b78362 0x3b5e2bc85ad1dab))))) (q (q (q (q (w 0x1c8276cc1290a8d 0x1e742ff4edb8c16 0x14cc01f85349dbb 0x42604581089dbf) (w 0x37b2770c1cd0be5 0x3b8e1b1835d0676 0x3ada772c0f702b9 0x1b343bb4ee78d62)) (q (w 0x45c21c853a9dd3 0x1b3c22886389dd7 0x2a762908a9c9ddb 0x602777c5cb0eed) (w 0xf421c9c3930782 0x8b2778c423083a 0xf243b14ef3858e 0x3bde0ee81669deb))) (q (q (w 0x34c277cc1dd02d9 0x1d7a77dc423083e 0x10dc29b4efd8792 0x3c062e787769dff) (w 0x3c0e36585dd0eed 0x1d72782c5a50ec1 0x1a9439d8f07878e 0x3c2e32889d89e13)) (q (w 0x224a61ccc391125 0x196c3914f0d8f76 0x154426c85529e1f 0x3c4e3308d5c9e23) (w 0x1c8a78ac5a51641 0x1fe413b4f178ca2 0x14d425a85369e33 0x381670285349e37)))) (q (q (q (w 0x3c7640e888f0c29 0x17fa78fc6b10c59 0x14845744f218b36 0x3c8e628862c95d3) (w 0x108c20f86b3189e 0x165c29d4f258e5e 0x3ca63c187229e4f 0x3bee6d08b471df5)) (q (w 0x1542795c5210a9d 0x1552796c54f00c6 0x3cb222ec14908ba 0x137c36d4f2f8a42) (w 0x96e31e863904b6 0x155426985270025 0x18423e8b2f0aa6 0x5242ab4f3180ae))) (q (q (w 0x3cd603085529e67 0x3cde3088a650dd1 0x1c8a79cc6a70459 0x314c4e84f3b8f0a) (w 0x3cfe33187229e7b 0x392e3b88e4b0ee9 0x199c4ef8efb12f5 0x2aca77dc65b0cc2)) (q (w 0x3d0e0408f41826a 0x279a7a2c12902c1 0xcac1a64f478f22 0x3d2e077834c9e93) (w 0xd727a6c07f0515 0x32f429d871f0eae 0x35da7a8c1131e9f 0x7445dd4f538a42))))))) (q (q (q (q (q (q (w 0x3d5e1d6834c9eab 0x11ea7acc4f508fd 0x1c5c7964f5b88b2 0x3d7e2e48d289ebb) (w 0x14ea7b0c59b0a69 0x3d960898f63886e 0x105a7b3c5250a69 0x1ea27b4c28505d6)) (q (w 0xb3435647a98d2e 0x3db62928efe9ed7 0x2c727b7c5cd0bf9 0x13543bb4f718f2e) (w 0x148462c4f7389a6 0x3dde38b875a9eeb 0x3de625684b10a66 0x18027bdc1df0c05))) (q (q (w 0xb2c3564f7d83ca 0x3e062938f2c9eff 0x3c2a7c1c1010835 0x1e6479f4efb9df6) (w 0x3cfe32987289e17 0x1ca27bcc4af1ef1 0x1d1c4d789c91df6 0x3bee2948ae6935f)) (q (w 0x115469b8f310c79 0x26bc7a34f318ca2 0x2b243b649af8e4e 0x3e0e0888f829e8f) (w 0x3627c2c10d1641 0x1c0a284c5090146 0x26bc4f14f8789ea 0x3e2621b8474935f)))) (q (q (q (w 0x3e2e22784f50cb2 0x2047c6c4d308ed 0x153a7c7c13d0aaa 0x10dc7614f9188c6) (w 0x3e5629385509f27 0x2da27cbc11102d1 0x1c6c30f4f99827e 0x188c779861e9f37)) (q (w 0x2e9a7cec71b1de7 0x4047b64ba781de 0x4ec040816a9f3f 0x3e8e39489e29f43) (w 0x3b4402c81b302d5 0x196c4e441b38276 0xdf27d1c9e31f46 0x1e1463b4fa587f6))) (q (q (w 0x3d4477889949f4f 0x2c1c4f3888b12f6 0x361c4e48f25112e 0x16cc39389d5083e) (w 0x25ee7d18e7f13d6 0x25ec4ec86511391 0x1c9a4bdc9e30e52 0xca475f47818f02)) (q (w 0x297c39783d510aa 0x2394393878d13ce 0x16cc5c8886110ce 0x108420f878113d6) (w 0x27623c0c9af0846 0x277c4f18781014e 0x6cc7c1478192f6 0x27344d785210a6e))))) (q (q (q (q (w 0x14ca3c0cf3d0f02 0x1e044f1497b8b32 0xd401f81688f03 0x15c02c8e8a9d7f) (w 0x1e0421b89c89de3 0x3e0c2928f1a9e7b 0x194412e84430836 0x107c11b863113b2)) (q (w 0x106e3c089af0846 0x22ec39783fb13d5 0x106c1bd83790652 0x1ca46d08889168a) (w 0x108c2108ebf13c6 0x3cf43a38781135e 0x277c6e889e28837 0x195c394441b8836))) (q (q (w 0x106c72489e68843 0x10e44e4441b93c6 0x26bc4a6841b1362 0x192c57a441b8f02) (w 0x253604a816a8f03 0x26c6211841f1b09 0xe7a57ac2c50459 0x47c6814d8582fa)) (q (w 0x1ac45c18fa49b43 0x2e0e318862d046e 0xdba75fc08908ed 0xfd46974f3d9526) (w 0x154422f8e549a5f 0xba436d4e558aaa 0x88419c835a9ea3 0x2bee1838afa9f07)))) (q (q (q (w 0x11fc26d805908c9 0xf645874fa388ea 0x1041164fa987ae 0x339e27b8ce69f57) (w 0x2a327d6c72f158d 0x3882546c78b03ca 0x1eca710c2a7077a 0x30923d9c525020e)) (q (w 0xe5c0c04c2581be 0x13cc27f8012872f 0x4a4549836c9f5f 0xa9a7d8ca6f14e2) (w 0x1d7c3ad82cb071e 0x29040068e3a871f 0x3ece2d185931c77 0x3ed601e80310505))) (q (q (w 0x3842497c92f0699 0x1e4465d45278a4e 0x1cbc1d68b5e9977 0x38461d5874e96bf) (w 0x2bea7dbc6a70c49 0x1c540eb84151962 0x165c5764fb98e3a 0x85a7dec71b1f77)) (q (w 0x1ebc3f6812d1b16 0x1b6210bc809100a 0x11327dfc2f309c6 0x16cc5a94fc1898a) (w 0x3f0e342861296a7 0xdd27e2c8950c5d 0xf9c43e4fc787ce 0x3f2e1fb837a9f93)))))) (q (q (q (q (q (w 0x151263dc25918f5 0x1cc0b14aeb95d6 0x3bc6778816a9f9b 0x1acc4a8866112cd) (w 0x7de0fc81f70c5e 0x1caa7e7c71f06bd 0x148477f4fd18cba 0x3f563628bf49fa7)) (q (w 0x25aa7ebc72712d5 0x18ba7ebcfd70f22 0x209c3b44cf599ea 0x3f6e32e87289fb3) (w 0x25ca7eec7170aa1 0x22245a281f71cfe 0x259c4ad86850c26 0x1944330865b12be))) (q (q (w 0x3f5c4b781f903ea 0x7de4cb87f883eb 0x313a0fac1f512a1 0x1ca20fcc72f0b66) (w 0x16cc3b341f583ea 0x7d44b549518e5e 0x256e2928cea83eb 0x321a4afc3b51f05)) (q (w 0x3a7c6868bd307c6 0x25ae26d846092cf 0x1ac4374496f8c76 0x265e0a9854892e7) (w 0x3e1a643c4370a71 0x146429a4ceb8d96 0x2d0e1d08b429d3f 0x3e0e25f82cd0d55)))) (q (q (q (w 0x14e27c3c78f0e45 0x3bc61a4fd78e2e 0x3f7e3dd889e986b 0x180a7f0c1dd02c9) (w 0x12842c44fe389a6 0x13143848b909fcb 0xcf46584de79bce 0x3fa61f48e849fcf)) (q (w 0x5b27f5c8d90e9d 0x4cc77d4fed8116 0x3fbe2908aa49df7 0x313a288c5110c01) (w 0x106c4874ff198a2 0x108e21186088837 0x376a304c4bf1ed5 0x1dfc784490f8dce))) (q (q (w 0x3c263be8fd49bb7 0x23226c9c3251b25 0x544ad48c98b22 0x3a560078e9492b7) (w 0x2a226b8c73b1ae1 0x19cc34a4a898226 0x203e250880e8d2b 0x3da24b3c78912cd)) (q (w 0x1e5c6554f69860e 0x3dae1008fb89957 0x35c227ec52509f9 0x123c21a4d718ef6) (w 0x3dae33f8f6a886b 0x3ee64c680931201 0x3f564c6808313c9 0xf427f9c2191bc1))))) (q (q (q (q (w 0x3d46c043d18c0e 0x31944894d8183ea 0x3fde7c181aa9feb 0x1f345bd4ff98ec6) (w 0xd2c16a838101ba 0x2e541b78271069e 0xcac41687ff0f76 0xd2a5bdc1f5047e)) (q (w 0x1eec5bd8271055a 0x2dee11f832b0ffe 0x375417087bd04e1 0x1eba3decd2d047e) (w 0xdbc01587cd01ba 0x222c538834f0c2a 0xcac3fc87f71666 0x82c3038365135e))) (q (q (w 0xd3a6eac1f5047e 0xcac3dd8b7b003e 0x10ba5bdc365135e 0x18543098023094e) (w 0x37541398b7b1126 0x181c11f88091086 0x19d4105832b0f7a 0x21623dec1f51a5a)) (q (w 0x10ba28fc7390a3e 0x129c39cc853107a 0x216428f8dbe90b3 0x184c25382af0f7a) (w 0x26bc5bd88930c2a 0x34b433a826b06ca 0x18c4139804b04e2 0x9ae0fa8607047e)))) (q (q (q (w 0x9ca253c213069d 0x1d8a28fc24100da 0x29bc79e4859896e 0x3c741a74b7b94e2) (w 0xe041c1836a9b7f 0xe0e5e7862e86d7 0x110a5e7c2d705aa 0x10a26eac0410c3a)) (q (w 0x1c7c019896500fe 0xba44aa4f1d83f6 0x37be5148dee9ff7 0x58c0b080dd1b81) (w 0x48c2a240dd83ea 0x201c43a85ba9ffb 0x21d6690836e8b77 0x60258acb150a69))) (q (q (w 0x74e0e281c703a6 0xcce095833306dd 0x3a1a361c2dd0d85 0x3aac646410f821e) (w 0x7c40b64e878226 0x44c0458ef89d57 0x17742ea897c9fff 0x10942d48538a003)) (q (w 0x3c74801c48b092e 0x240a78ec1fb0226 0x1de2802c8eb0b06 0x93414150078da2) (w 0x3a8e7518ed2a013 0x3c72805c27f1df1 0xf0c7ff828b1e9a 0x5b278ec2210782)))))))) (q (q (q (q (q (q (q (w 0x13f2204c40904f6 0x8841458f1d012a 0xa9a204c1130812 0x126403f8afb2012) (w 0x1c7c19d8e052006 0xf0c1da83c103fe 0x44c1b1835f077e 0x9e477c4f1d9ffe)) (q (w 0x399a7a6cf1d0226 0x77475250038d0a 0xcec29b84252013 0x3ffc089835d0e3e) (w 0x10227ffcf1d03f6 0x3c747a68fff2016 0x13bc4fd44098226 0x3d367f185fe9e3b))) (q (q (w 0x3aea7f1c77b16ed 0xfbc6344ebb8e12 0x3ffe44588d098d3 0x13f2564cac9189d) (w 0x15524edc10713b6 0x316a805c05500b2 0x10e475f4c5b88aa 0x1cd42db87669d7f)) (q (w 0x403e426844ca01b 0x7d42db85b9161d 0x141c27d800ca023 0x274c352875aa027) (w 0x405e38d8538a02b 0x40662f884a10bd9 0x253a63fc1f518fd 0x7d468c494f83ea)))) (q (q (q (w 0x1e8e0fa87a29a33 0x1e9a002c1f50009 0x7d43d847a783ea 0x2ef60fa8bbc8f63) (w 0x20223d7c1f50f5d 0x7d4405480983ea 0x20160fa88049017 0x20023d6c1f50f59)) (q (w 0x7d414a480183ea 0x2c3e0fa8b0e852b 0x3702182c1f50609 0x7d407e4dc183ea) (w 0x1a4e0fa869281fb 0x348a6d4c1f51b51 0x7d47054d2383ea 0x3ea60fa8fa89c17))) (q (q (w 0x85a497c1f5125d 0x1af451b41f583ea 0x1fd412342178d72 0x2034438501b8f5e) (w 0x20227f2cfe510e3 0x82c4c0501d8f5e 0xaec37f501f940a 0x1acc67a5021858e)) (q (w 0x1e8c3df4cf58c0e 0x1db2811c0770f7f 0x4c46050258b66 0x409e50d8017001a) (w 0x2e52814c7b1090d 0x90c35f83d91fb2 0x14a40a285509fb3 0x6a40d681aa8a53))))) (q (q (q (q (w 0x6b625a88588353 0x2f2225ac20b069d 0x21bc2c3485983fa 0x131c374486f9006) (w 0x16c42d68852898f 0x10e4088853a9793 0x40b60188476a057 0xe7a817c4390a76)) (q (w 0xdb21cfc7150e3a 0x1c9a818c32b0252 0x1a043ae5033880a 0x82c13b50358cf6) (w 0x40ce8198a44a06f 0x3a941ae8ee31ced 0x21042264e778226 0x117c7994ee390a6))) (q (q (w 0x40e609f83789e67 0x2a1a81dc23f1729 0x1acc5a84a878e5e 0x40fe32d8620a07b) (w 0x8dc11f8375137d 0x410e21b89f8a083 0x187c4fc865b1489 0x28a433f867b2086)) (q (w 0x3cbc2908f908cf7 0x387e70f86329f23 0x22da821c68d161d 0x1e143b948b79736) (w 0x19f48198a451737 0xcdc82046818d02 0xf5c15b87bca083 0x2ccc195903b0696)))) (q (q (q (w 0x184c3fb8b4514e2 0x181c10587f91116 0x40d63c89034a08b 0x29243428dd11481) (w 0xdda81ac3a1206a 0xca4758c3751d62 0x41144df90350696 0x1fe4599888b0c26)) (q (w 0x181c31490330546 0x82c5228681149a 0xdea151c67b1312 0x8fc4df90358296) (w 0x82c1518271046e 0x262433d903305ee 0x123c24a84991bc6 0x8fc82089be8547))) (q (q (w 0x30e661c8612937f 0x1e445208c811491 0x26fe4df87270f36 0xbdc4df82a31349) (w 0x293433d89892066 0x30aa151ca450d02 0x290481386850b66 0x1254247879b0f3a)) (q (w 0x1c9c524848f8932 0x293417b8a451c92 0xa8e33d82a30d02 0x27e224ad04504e1) (w 0xa8e1518a45160e 0x19f44fc86511cad 0xa8c51a84998cfe 0x19ee0948b7a8547)))))) (q (q (q (q (q (w 0x403a33ec1290a91 0x1a14375467f8f62 0xa8e1518a448d03 0x26fe3108fab0c3d) (w 0x2152807c51d10a9 0x110431244238846 0x4ae0958544a067 0x109a820c59b0bf9)) (q (w 0x25ea01fc03f01c2 0x148476f50478a42 0x1542825c5992093 0xadc3094b4b9696) (w 0xb84587504d8562 0x8fc1058494a09f 0x1d63df8074892b 0x1efe10a87ed1009))) (q (q (w 0x3cd23f6c13f06f5 0x1942314f3580ca 0x414e35b8b0ea0a3 0x22565d1889519ad) (w 0x82c7698b470f79 0x1a144e583ab074a 0x415638f8534968f 0x9a4317505786ba)) (q (w 0x9a644588991da6 0x199c46f88e11312 0x1ca424789f912a2 0x290435986850c0e) (w 0x123e3c28a4d0f36 0x23545a2888d1ca5 0x394e30388cd11a6 0x15dc2c18f851279)))) (q (q (q (w 0x199c4c48e530e96 0x1ca42478a0b13f2 0x290435986850e5e 0x28d43c28a4d0f36) (w 0x103c1ea8a869417 0x222447e81eb153e 0xe8476987fb127a 0x269464a820b16be)) (q (w 0x199c4c480a51ca6 0x282c48f848f13f2 0x290439786850d66 0x1c9c3c2879b149a) (w 0x1ca41518499146a 0xa8e7248a490c1e 0xa8e1518c531435 0x8fc3198d5706dd))) (q (q (w 0x28a432d89f8891f 0x2de2151c7290546 0x103c40483d51a82 0x17aa24cc3a1074a) (w 0x4340b348fd8b66 0x1a243438b0e923f 0x1edc54989ce927b 0x2696729874a9313)) (q (w 0xd2a4e7cb75189d 0x15dc66549f98416 0x286e02f84629417 0x28a6303820b1f85) (w 0x19f251acd231009 0xcb41a5467d8b66 0x16d435e87669483 0x293607c842e9493))))) (q (q (q (q (w 0x30625bac59b185d 0x2de6292833f0282 0x2ef260cc50d0bf9 0x1d2a6abc805047a) (w 0x349a7e1c7310ab6 0x41662f685f10af2 0x1ec282dc3ef0821 0xdc282ec123024e)) (q (w 0xe943a6505f847e 0x418e58790618e66 0x15e4832c4e9161d 0x30c60a58c30a0cf) (w 0x2faa834c72f189d 0x26c06c506b8b06 0xa8e1518a44a0db 0x167e3cb859f1de9))) (q (q (w 0x3c02522c1171821 0x1c1c3174c1187de 0x41be3598c4f1e03 0x41c616c82e10c5d) (w 0x103a48fc1e9123d 0x49c0af507383ba 0x14413a507580da 0x151a83bc44d0096)) (q (w 0x41e682e87b10892 0x16e42a184cd1cb1 0x13740598464a0f7 0x9da83ec47901ae) (w 0x144139507f80e6 0x420e41983dca103 0x34761e187971a39 0x1d9a842c3ef1b21)))) (q (q (q (w 0x6f2843c7610e5a 0xa54418508982ee 0x142c23a508b8766 0x8ec587508d8c9a) (w 0x336c74e508f888e 0x97431e4cdba0de 0x1d7c5d08412a123 0xf940fe82a69743)) (q (w 0xa8c1bb837907be 0xa600f8028a127 0x131626284cd0dd1 0x2a0e19582051505) (w 0x2a0a84ac6a50c49 0x2cc0334a838416 0x1cdc1c0876aa12f 0xbfc17d8804a133))) (q (q (w 0x1a5c32c8626a137 0x29061d28a40a13b 0x1d2a84fc3c90829 0x138c3bc50a18e16) (w 0x12c84050a3838a 0x1340238272a14b 0x2bd2023d0a50a8e 0x2bd6312804d8072)) (q (w 0xdd26c8c3e91b21 0xd4a852c1ff03fa 0x18ca853c2050752 0x4ec43b50a9847e) (w 0x42b6321861ea157 0x42b2857c6a50459 0xa8c1f150ad8c16 0xa9e15182a687c7))))))) (q (q (q (q (q (q (w 0x2e2a558c2a31561 0xa8c4634b8b8546 0x2e5e1518b96918f 0x2efa5dcc2a31771) (w 0xa8c1de4bbf8546 0xf2e15183ca877b 0x2f4a5bec2a316f9 0xa8c6334bd38546)) (q (w 0x32261518c8898cf 0xfca648c2a31921 0xa8c63743f38546 0x33c61518cf098df) (w 0x343a67ec2a319f9 0xa8c6244d0f8546 0x277615189dc9893 0x312a006c2a30019))) (q (q (w 0xa8c5d24c4b8546 0x2cae1518b2a974b 0x4a68fc2a31a3d 0xa8c00b40138546) (w 0x278615189e0802f 0x3652631c2a318c5 0xa8c5db4d958546 0x32a61518ca8976f)) (q (w 0x39726cfc2a31b3d 0xa8c4b34e5d8546 0x33a61518ce892cf 0x334a69fc2a31a7d) (w 0xa8c7634cd38546 0x3ace1518eb29d8f 0x32aa762c2a31d89 0xa8c5984cab8546)))) (q (q (q (w 0xe3e151838e9663 0x2bea798c2a31e61 0xa8c7d74afb8546 0x38861518e209f5f) (w 0x2162809c2a32025 0xcc484d42a38546 0x22ee1b388ba90b3 0x21da15bc2b71f51)) (q (w 0x79448b50b1825e 0x7c449a50b383ba 0xbdc20750b583d2 0x42e609b8d44a16f) (w 0x51c1bd50bb866e 0xec63d683b0a17b 0x22f22ddcfa90b75 0x42fe00680170026))) (q (q (w 0x23aa860c1d7127d 0x1c0a475c1e103ae 0x7cc28850c38d62 0x2b7438c87748a23) (w 0x2bec20750c587f6 0x5c42e50c79562 0xf7c57d50c9801a 0x3102865c4190826)) (q (w 0x432c1dc8cfd15f6 0x43361fe8ee89883 0x1d3c867c70b0695 0x7fc0fd835ea1a3) (w 0x43563038614a1a7 0x1d8405080a30d55 0xff480350d78356 0x185e3428616a00f))))) (q (q (q (q (w 0x33a86cc11f15b9 0x1ac0b050db8172 0x43760bb82a680d7 0xef40d581a50142) (w 0xfdc1f882a6a1bf 0x438e5378a5aa1c3 0x3400b80130031 0x439e2588478a1cb)) (q (w 0x1c0a2b2c7310ac9 0x2712874c50b0cca 0x4c86450aba156 0x43ae35b86eea193) (w 0x702123c2d9048d 0x5dc863405b80b6 0x43b638e8374a18f 0x2b2877d0c70349))) (q (q (w 0x68420784bd063e 0x431e8638ab121de 0x43a2877c1e5136d 0x3e8e19086651f46) (w 0x43a60fd8de112e1 0x43c63cb81e51881 0x257c32f8afb0519 0xad41a5495f8442)) (q (w 0x42de1ea90b6a1e7 0x319a87acd9f0829 0x432e8658c89060e 0x43de0a3814113c9) (w 0x18ea4b7c96f0c79 0x182402150f998ee 0x43f65ea86eea1f7 0x70a87fcc510c65)))) (q (q (q (w 0x239483751019f7e 0x440e43288671136 0x2682882c6530e49 0x3b9e62787671dce) (w 0x53a883caa91929 0x4d44f2510980aa 0x431a886c12f2217 0x29761e08a5d1632)) (q (w 0x2c661538bb11a5d 0x57256acad51db1 0x17344be4d2f8252 0x443e0e88900a18f) (w 0x3662888c0d71201 0x1acc6454d9980f6 0x445635282a6a227 0x309a88bc12f1169))) (q (q (w 0x4bc4354bd197a2 0x188425b86aca233 0x44765de8bc8a237 0x35be6b886ab1add) (w 0x36626b8c2ab0dd5 0x111c59a4d99862a 0x18ba88fc5b109d2 0x410a890c6b70486)) (q (w 0x4bc46150438d16 0x3b2e1f78ecaa247 0x2402892c2dd0ed1 0x1b543bc512789de) (w 0x342e6858d0e8dab 0x189a865c1ed2195 0x25f2894c6990866 0x2efa895c5c10b96)))))) (q (q (q (q (q (w 0x44b663383c50d9a 0x1192858c1352161 0x44be23d847f09a2 0x121a898c6b10c7d) (w 0x3efc3bc5133a0ba 0x10ec3135135838a 0x43ec89bc65f0446 0x2df287dc2230876)) (q (w 0x4d488b51398e36 0x4d40978882a22f 0x44f65ee815ca277 0x109a767cecf19ad) (w 0xb941324c7398e6 0x21da132c28d0512 0x36a289fc141028e 0x450e1b7914185b2))) (q (q (w 0x349c2f55145a062 0x74427785f2a28f 0xfde1fb837ca293 0x1c128a5c5050c05) (w 0x1d04634514d8a02 0x18042578f7312fa 0xfbc2e781e50bfe 0x4c409d886c9ee7)) (q (w 0x45460bc81a2a29f 0xa128a0c3ab2281 0x40a28a9c1fb03fa 0x1902814c449088e) (w 0x111489851558e3a 0x455e27786eea263 0xa9a8acc0bb01ad 0x287a184c3150612)))) (q (q (q (w 0x1d1c56987970b66 0x1f063f587c0a2b7 0x1fae122844917d9 0x1f728aec3071655) (w 0x371c52b47dd977a 0x422a6e3c5ab0b66 0xa32158c3810562 0x1f3c0ae515f8126)) (q (w 0x1ba45ea85f0a2c3 0x458e5a2826a97ab 0x1512541c2091505 0x4b43f54b9f973e) (w 0xb9e1738b2a8fd7 0x246a8b2c8670a85 0x6828b3c9131e2e 0x47c66d51698072))) (q (q (w 0x29bc5a28a9f0a8a 0x26cc32d89b8a2d7 0x22243ff9162a2db 0x181c10586131126) (w 0x376c1f151638656 0x45c61e48ab8a2df 0x346a8b9c59d0d55 0x45d639d877309be)) (q (w 0x2f0a4b5c96b1a6d 0x354c5954bc383a2 0x347c18683190e7e 0x7447e64b2b882a) (w 0x7445dd87d31aa7 0xc9428790c29f9b 0x45de1d08352a187 0x2e9420b83b91a3d))))) (q (q (q (q (w 0x253a8bcc3e703c2 0x2d0c468517ba14e 0x2a0c1a7517d86a6 0x460634f83e2a2ff) (w 0x8b28c1cbdd02bd 0x1b1c38151858586 0x1cfc4be85bd1b3e 0x3eac783896d0e7a)) (q (w 0x1a5c30f86210866 0x25f2783c6470c16 0x2bbc55c84bb0ace 0x3a148ba86d119fa) (w 0x376c1f18aef9a36 0x8f45cf4d1b92da 0x42bc3114ddb825a 0x460437e4fab8c3e))) (q (q (w 0x3c2667486c51e12 0x42be21d822b0c45 0x3a128c0c0610c79 0x2545a04e858da2) (w 0x41ba8c3c90912a6 0x31ea8c4cb45153e 0x43e431e518b85d2 0x3c263268f08a1f3)) (q (w 0x33f41e383e31d09 0x25f427b8e0e9d0b 0x6ac0bc81750146 0x3fcc870518d834a) (w 0x43d655890f49fe7 0x5c006801310d9 0x45768ae8414a31f 0xd4a852c3e72149)))) (q (q (q (w 0x1ea46cf519197ba 0x2e4e2198b928f53 0xa9a8c9c5950ebd 0x369c3b191958d3e) (w 0x465e3af87150e7e 0x27f21fac3f5054d 0x31328ccc64b0c9a 0x2a44be4c4d8622)) (q (w 0x2a60d281ab02f2 0x18827f3cfe7054d 0xdf24dfc9bf0576 0x16543b0519b826e) (w 0x8dc89845958e7a 0x46762228a68a263 0x3b4a5fac6d917e9 0x43844634c85990a))) (q (q (w 0x468609b816aa33f 0x11e3fc8861008d 0x3f9a88ac73f2229 0x3f9e3b086a521c2) (w 0x468e35185a70eb5 0x469681d88271d39 0x274a8d3c06d02c1 0x44543b151a98962)) (q (w 0x2fd288ac3bd0ebe 0x46a43ad4bf5a2ea 0xfde12c83f6a353 0x18ec31c825d08c1) (w 0x1b4463d51ab8db6 0x414e35a90528da3 0x169c28180a30981 0xd2a2d3c6a30866)))))))))) (q (q (q (q (q (q (q (w 0xec6af51ad840a 0x357e09b91168077 0x370288bc6592251 0x1e2c6345129894a) (w 0x2dd60ec8b7498d3 0x2cc2349c2af0d25 0x106c03a43ff87fe 0x19fe20f867e80eb)) (q (w 0x43ea58cc3cb1631 0x434c5cb4b31811e 0x3b8e20f8ee2972f 0x24f2821c6732085) (w 0x107c814493d8ce6 0x3dce3c58f72a053 0x2f3a829c67520a5 0x82c1354bcf8486))) (q (q (w 0x107e20f908e84d7 0x4632847c7892259 0x169482b50d383aa 0x366282bc3cf0232) (w 0x75c52e4d9983aa 0x423e1e4908e94bb 0x3c5a1dec3bd1fcd 0x1cfc8ca4fe78f1e)) (q (w 0x28c287dc75f0ec6 0x9aa896ca010cb6 0xdf28c6cb450ffa 0x170c86351958e32) (w 0x1ae4359867ea18f 0x34866908630a35f 0x46c62ee86cf19cd 0x425a0e9c3fd03a5)))) (q (q (q (w 0x208c3e751b388b2 0x46d6104834e9047 0x4a456a870f17d9 0x17741fe86d495ab) (w 0x3f045e48ae28dab 0x21365de87b1109a 0x352e6a586d31cad 0x3f062c685c30bfd)) (q (w 0xdda7b7c4f31edd 0x116421351b78e3a 0x25d4362863aa373 0x10aa8ddc1fd0402) (w 0x46f60098017001a 0x448a8dfc7150ebd 0x2544fd5123826a 0x1c8c4fe51c19242))) (q (q (w 0x2fe61058bf8a387 0x82c599888b22f9 0x2a46548815ca2fb 0xcbc091913d069d) (w 0x14740918a90a27b 0x299e533815c9523 0x3ffa8e2c55d0a85 0x14748d74fff9666)) (q (w 0x15248e3c54515d6 0x3de47e08deea393 0x43228e5c6031e9a 0x180c7a68f791f82) (w 0x9260248248a39b 0x25fa8e7c73d13a5 0x47464c689831fce 0x1cfc5cc852312f9))))) (q (q (q (q (w 0x31ec31c82a708a2 0x2db41638b9312da 0x191c30584370c3e 0x3eac01e8e729733) (w 0x182c323843716da 0x13ee27d85fca3a7 0xd3a87ed0fd0be1 0x21e43dd8a9f17ee)) (q (w 0x41461051d5910a 0x51c03e90969843 0x2dc28ebc25d08b2 0xfa48ba51d98ca2) (w 0x47768bc88f4a3b7 0x476c50085b31f9a 0x254c2c885a1231e 0x1f446a991dca3bf))) (q (q (w 0x27cc4a991df22fa 0x26644fd89b30f22 0x47668ec8b710c96 0x2abc78b8d1513e1) (w 0x5728ecc74723b2 0x477e2f891dd8fa6 0x4786392865112fd 0x26fc6ac51e38f22)) (q (w 0x1a9405091ab12aa 0x2dc24aac60b052e 0x35668f191d90c8a 0x2ae277ac5a51de9) (w 0x1e448b34e859d0a 0x24026acc6291ab2 0x17c403991d52186 0x1c0a861c20b1c5e)))) (q (q (q (w 0x27841928cfd0d92 0xe842bb91968e07 0x2ccc44283530bda 0x24028b3c7d10fb2) (w 0x139c8b38d530e06 0x46647848a572186 0x82c6e3896d13fa 0x10f44514703949e)) (q (w 0x187c4df86fd1192 0x182c78386430d2e 0xf9c192909e8dfb 0x7440e689011282) (w 0x1bf451687030392 0x263449189a9149e 0x7848bb8b2a8dfb 0x1cc44289010f76))) (q (q (w 0x82c4b68e2f0be2 0x45e44804703945a 0x25b41f3870309de 0x31da381cdc70dbe) (w 0x139c23c80d105e6 0xcc01c91d50be2 0x2db47d586b10406 0x26a432384371732)) (q (w 0xe60f08a570c16 0x346c7e6890113fa 0x248c4c689a90e06 0xbce37e86df1b8e) (w 0x105437ec73f1a79 0xf9c2d283c90ebe 0x7240e881cd1282 0x2e8a179c92305e6)))))) (q (q (q (q (q (w 0x1b8c35d87f10492 0x47543d387ff1ffe 0x1b4038888510f6 0x9261058e2f0be2) (w 0x239434490990765 0x21844338fff11e6 0x146c42685430af6 0x20bc41f8d271bb2)) (q (w 0x1c43d187b10cfe 0x13ac548874700da 0x1b9c7ff467f89d2 0x19fc0b18dfb0fa2) (w 0x290c516820b0492 0x27f401c8a9113c6 0x24043bf89a90c52 0x456c3a38ad31f9a))) (q (q (w 0xbcc3ca8a4f131a 0xe66ac89231386 0x43dc4f2825d2365 0x434a124c117020a) (w 0xf2448090d70dfa 0x41469c82488cff 0x1694480867f022e 0x19fe4e189fd0493)) (q (w 0x2db47d5803d19c1 0x182c2d28647086e 0x1bf601e853a8dc7 0x18ea381c4411802) (w 0x2794463825d12aa 0x182c2d2870321ee 0x14ca3f8cc210dc6 0xdf43b0871f0c36)))) (q (q (q (w 0x43dc4f2825d232a 0x19fc61087f1148a 0x25041f385a50792 0x240401c81c9039a) (w 0x456c3bf8a4f1f9a 0x248c29e82f30f2a 0xe66ac89c3131a 0x2af42ce90c70bfd)) (q (w 0x28b2179ca1f0f2e 0x474c4fe467fa2fa 0xbca33fc7d10cfe 0x27f43f8ca1f0b32) (w 0xde201ccd590072 0x17c2417c1ff03fa 0x1334827484d9bce 0x228e28d8b0e899b))) (q (q (w 0x3062463c259054d 0x20bc8cf495583b2 0x27c08b81aa9657 0x306605d81c49733) (w 0x191c5b64d1b8b9a 0x134c06b4d398c16 0x10626acc0bb038a 0x295a173c41305ce)) (q (w 0x16447164b5396a6 0x2a7c3588aea9bcf 0x111443c863f14de 0x2cd62d98b350be2) (w 0x1c5c39e8d7712f9 0x3c1e3c891049c5b 0x14dc01a8ded0505 0x1c7c19e8afb1f6a))))) (q (q (q (q (w 0x340c1ba814121ee 0x25b41298b2307ce 0x270a681cf0715f7 0xe601c8d031e0e) (w 0x340e2c885a121c9 0x3c2630582231801 0x3eae1d183a91011 0x18527dac4ad0885)) (q (w 0xcb41a64fcd8046 0xf548768640a09f 0x2bac53084450d62 0x29bc54f85450a92) (w 0x1ac464b8542a13f 0x406a530c76d14c2 0x44c45754c978a3a 0x434e33e8b7b2187))) (q (q (w 0x302286bc3ef22e9 0x4144f24c09820a 0x15141ec8c96a1cb 0x26bc5378fb116f6) (w 0x434a64bc12906ca 0x16cc0948a6f153e 0x20b4473876aa1a7 0x166417989fca1db)) (q (w 0x44c62f08797220a 0x134c17a90dd0385 0x22b44b950dd89aa 0x116434190d30c7e) (w 0x4c28985950caa 0x139c3ca8a4f21ba 0x33c06b915d0146 0x9546cc80b31562)))) (q (q (q (w 0x2e64604831f13ca 0x250448083c90b4a 0x1a40e481cd03a2 0x25b4094815f02ba) (w 0x325a289d131143e 0x19240288a2d094e 0x29bc8698b7b0cfa 0x144c3e887cf1666)) (q (w 0x4a43148a1f0b66 0x144e898832b04ce 0xf540ae8a732061 0x379c50f9175039a) (w 0x3ad474289410b32 0x25b42898ad314ae 0xe409487471e0e 0x144c78389a88a27))) (q (q (w 0x474c25a8a2c8a27 0xcac4128b3313fa 0x19fc0af4973931a 0x105c1dc8d3d00e6) (w 0x40c41ea8abd05ce 0x17844c6812912e6 0x19fe4b685990f2e 0xf5c2a2851d22fd)) (q (w 0x8f41b289af0b66 0x295a4b9c32b06de 0xf544b98ad315de 0x2ccc5388a6f2062) (w 0x4a43a387d10f9e 0x19f2539c96d1486 0x205c5378a9f238e 0x28b4527820b069e))))))) (q (q (q (w 0x1b8c52b879522b6 0x25041e48eb51d66 0x7240e689fd1202 0x57483a8bc300e2) (w 0x19fc50f8a7302be 0x144c094896d131a 0x473233fc0390656 0x29ce3c8859903ca)) (q (w 0x3ae48be81e52395 0x19fc53987910b32 0x4722539c5130fa2 0x28042d5886111be) (w 0x27ec7428edd22fa 0x1914325859913e6 0x254c8e1907500e2 0x57c0ae81c923a2))) (w 0x144c01c812914e6 0x19fc7f385e10f22 0x14e7 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1805979735667294212),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(20,1333088032240345093),(23,515044718053547161499015979150),(27,66800826099900788803485832),(28,76473081297118850762326036),(29,108313439338637),(31,7342691439533838475398),(35,15348082927576656674823),(38,98967322140813),(45,8191210140627507470471),(53,10330320810210796642311),(58,885524789128048197636),(82,8412530502476195242009),(83,16712081639),(84,614084758006532751171349880980),(98,113260906021007),(110,84627611588889214233673734),(126,19949194611137382822494212),(132,761196308493181061),(133,99517748977817),(135,815239503753126021),(149,12617996332616565317651),(189,9224371956933029240979),(206,1035950524204638342),(212,8228238752157111845004),(214,1153060606586691772),(215,7674638251220450508936),(217,118209782161543),(219,8228238735114278961292),(233,5172564160201938812955371760664718),(250,28317776298909169624835092882556359134184931999748),(251,1337628469735735332),(252,115457101809203891151839319),(266,10773132750418941878276),(267,1080990362929848399),(278,810742502202318980),(279,1026919682631073957),(280,1026915284316102788),(281,1026919682362613892),(282,1026919682631049348),(291,10847144917140509089798),(292,42041865998560712830533935738813390864),(301,628946084066479763374172848263),(303,819750800968704134),(304,1035927981531660455),(305,1035923583082487942),(306,70126183859670450447646854),(308,8539926918379562255679575762018345),(309,7261835529744121302002566739337220),(310,1130528863346401448),(330,1806001728584532012),(334,633898146676441616215547707565),(337,1040433780048076967),(339,102266259734690),(344,37480611401557445557133340),(347,21103705478202829551900480125868154935),(350,9408970012502665863330),(359,18740379517029239962648584),(365,1396146124410445839),(367,120960038019220),(369,128452426897000134244352014),(371,9445872497403912011936),(377,1139547059932176480),(386,33853833920188962826453008),(388,837766848812695697),(409,1396163716931960851),(417,837769598330101906),(437,1396149423549374502),(441,1026936177184374916),(449,108210298332287599078989862),(451,1720444882952527919),(454,155039394127890),(455,77380587633858430155210914),(457,981888634763567250),(459,981889732597473426),(461,124258908332187),(462,14020088513050473570349),(463,1022421581635739802),(472,32038784983802034472189980),(478,626473226191728011716364353693),(485,851279847053607069),(488,13134545706772720951337),(497,140200551743650),(505,1148522920622260386),(506,1148522920018280610),(507,1040432131183337622),(508,1031423832416747653),(511,105015642857649),(516,123157450399897),(525,548888),(527,17614360255194815450199064448174727207),(528,16712081637),(529,126045163959114853190877234),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,178125984538628),(538,9408924972109419585698),(545,1026932878649892996),(549,1468220762757849127),(550,1468229558850871302),(558,122060220784775),(560,963883583378350214),(561,1035941177416278150),(562,1035945575865442438),(563,1067478469435760772),(577,1513271053555212304),(578,1153061704957354160),(579,15053020595190753755202),(581,923326993851793540),(583,7261870225919165879793417120530473),(584,932334193106534532),(586,38387195256937462955900969),(587,986377388634980484),(588,8839140135614702492186172834672204352741920665909457108434982),(589,119860593524899),(595,11363649242107861958661),(602,11363649242107862130708),(610,1657386792527716423),(611,13577312605488510918735),(612,108211847827261846859669536),(614,2251609936497299083896645445173292),(615,7674638256168252850309),(632,1603336998922854436),(636,9445818456958974943392),(637,8302034753246746378385),(638,125357748822163),(644,72845344589573134576918664),(648,1153054010859307153),(649,626467481986074222374982721556),(655,10920936384940078211079),(659,140202431144134),(660,122060220588179),(678,127008492937417),(689,1878030185027371028),(690,126035128804232467466305562),(697,11437445226701466550279),(714,1139540462795194525),(718,9445872500153832251552),(719,139104060448925),(723,9335083938325132976273),(733,17614218290707897049534109230584750124),(734,1117025213370474697),(772,138554573168781),(774,15436906723),(779,13134644792563807584292),(829,15237433991081509568537),(830,103367843486942513972305945),(831,5132063717805465761081350491938836),(832,13577366650333441073200),(841,37480832969660160073408558),(842,307042076661112988414421516332),(845,8892375604550803300525),(846,1153061709319905485),(852,1135039063399366828),(853,1080994217999302828),(854,1135039063399170220),(855,1135037413527748780),(864,15053047628335000698926),(865,13503584176538181550119),(872,9408884439714383716527),(874,140204511453359),(875,1144046262788341934),(876,1080995317645164718),(877,1144046262788145326),(878,1144045712428351662),(881,5132021627240442073776506730184861),(882,66498484090639526938181777),(894,120959433744517),(897,1044961022799741061),(905,1909593318791725106),(924,32039854985043497856811012),(930,1144052860663316666),(936,940942028867007173638538887204),(938,9482765988852080984242),(960,139104932995303),(977,1751936540138848260),(978,8191210140627708854419),(979,1769950938648330244),(980,77380587593330981109899426),(981,1720444882952634419),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(985,99516138307731),(986,15385147558008749203476),(987,12655038443398636167190),(988,3514653),(989,3547445),(990,886396201694690895436865437737),(991,262460819671553603842240454660),(992,2400521),(993,3252489),(995,3350797),(996,3481873),(997,3547409),(998,1612345298024325127),(1001,2892057),(1003,3514649),(1004,3547417),(1005,3219739),(1006,1274554979637575684),(1008,3350811),(1009,3416349),(1010,1143998427991883828),(1011,3547421),(1013,3800421137435417001991),(1014,968378385771577497),(1015,3350821),(1016,139104865558624),(1017,3252519),(1021,34156139337704901708029969),(1022,3481897),(1023,3547433),(1024,1769972931565568044),(1025,14352044320389790793794),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1030,14794766178158820032578),(1031,4612235513113841639501),(1034,3350833),(1036,1265544484197122068),(1037,3121461),(1040,14056905428455328612372),(1041,1265541735216627734),(1043,3137847),(1046,3547447),(1047,12282257558),(1053,80273342496875),(1054,3252549),(1056,3252551),(1057,3318085),(1060,3318087),(1061,3318097),(1062,7748752081750438496607742378762272),(1063,14942340130748496445506),(1064,124826092304153396034289690),(1065,14610298737421724516418),(1066,1878068121400131634),(1067,1896082519909613618),(1068,119687825583420747148566569),(1069,8892371093253386739848),(1070,756685010740740136),(1071,15237582613719651172374),(1073,3449175),(1075,3514711),(1077,1026900988382969956),(1078,109960961769604),(1079,262472305979671133941301526556),(1080,12876304794493026664514),(1082,1616822506151526422),(1083,1134987379439861884),(1086,104465887043734),(1088,3514721),(1089,1143994578694602878),(1091,1080944183911415920),(1093,3416421),(1094,3449189),(1095,3481957),(1098,33249260523574189116170278),(1100,3449191),(1101,3481959),(1105,2150150844642001512495154605703212),(1106,210015244607582),(1108,963850593599782998),(1109,1153054008510218385),(1112,136353871487108),(1113,3481969),(1114,819735405523927094),(1115,1661881595122647120),(1117,124826092322162295106363431),(1118,1035908187637710950),(1119,684627416702812184),(1120,1008886589873487968),(1121,810728206269186100),(1122,657604719426961424),(1123,8523233532201361793186),(1124,1153060609002791112),(1125,38388006895683750760792096),(1127,1715933587817988144),(1128,107605761626495690282967060),(1133,703187724824897537175839735820),(1134,1031448572636463213),(1141,10804756496),(1142,13134568224770857803817),(1145,15385039458423552778281),(1150,12987079838376689066064),(1159,1639378441399312433),(1160,9335065921724982919302),(1167,10537345174),(1175,51177427936563469212387987540404125700),(1182,279807395833728110513388732462),(1189,9445881521099398168751),(1190,905316444572688534),(1191,51177427936563469212387987541813526534),(1192,14093884498193632993367),(1194,8302034753246343700625),(1197,110513066672275),(1199,8449514108801221148808),(1201,1085493419378811016),(1202,8412530547011919970441),(1203,1148550408278655136),(1205,4848070369274782622717381442863238),(1207,70126220951341722898841734),(1209,31243054532702801814395578513162217144529706991636),(1213,139103322128580),(1214,136354073264332),(1220,115759333124481663594061846),(1227,103366625956788304536084501),(1234,2535603291982257610035363467460649),(1239,1491011),(1240,1612358493171146819),(1247,71335183677961894102442152),(1253,4612194980714644938793),(1255,314473646385412919117069566022),(1257,77380587633869427754893516),(1259,9445872508401713160340),(1261,109963310866579),(1262,9408663734191759048854),(1264,76473450466214450390384785),(1266,136349240836228),(1268,756688860038086696),(1270,8855473082259450224692),(1276,11363649245956354228265),(1285,66797837569715067205320752),(1293,1035941177416278159),(1300,107599010140683813456879657),(1306,2150098843603716468584700197396484),(1312,1387177408666705956),(1314,125908846616709),(1316,14093884496543895789647),(1318,11953832471272177737749),(1325,12618036870511105556559),(1326,815244452159529108),(1327,1720444885033271358),(1328,7748727289405614060789395989651518),(1329,1148541614803255456),(1330,3023205),(1331,28412966809682178847457300),(1332,28412966809682178847457288),(1333,99517748977812),(1334,1148536116574019782),(1335,3383639),(1336,3383607),(1337,5132021626030741328730060159655956),(1338,18740379584583234373206036),(1339,3416445),(1340,37782916796576829731733536),(1341,37783433354953239219109968),(1342,37783433354953239219109920),(1343,37783433323428041827393568),(1344,1265534037829910536),(1345,421971238626495623837783361260723659489286),(1346,1071984270166614182),(1347,14093884498193834369086),(1348,8117382633035467374724),(1349,1153061708313116883),(1350,140202833797282),(1351,2810137),(1352,3468379716618840866835),(1353,1540282755446104086),(1354,16846127252),(1355,1391671665264181284),(1356,1396149973036736534),(1357,1153061709319864540),(1358,17114521753),(1359,3383679),(1360,3137917),(1361,1013428127551529110),(1362,115462211010693),(1363,115462211281029),(1364,3121521),(1365,37783433377478385121067088),(1366,11363464594523139842073),(1367,141303955292256),(1368,12819202210),(1369,10268885128),(1370,1612349146651205702),(1371,2892061),(1372,140204712886460),(1373,120960373399705),(1374,16644317280),(1375,141303955308668),(1376,905316444572688532),(1377,140204712886453),(1378,29319919527919614859411478),(1379,38387896273767753061204000),(1380,314473646385412920766806753312),(1381,1148541614937571488),(1382,140204713124072),(1383,17114521750),(1384,140754603163863),(1385,17248010364),(1386,31133049957879182753316889),(1387,1400652473018236948),(1388,140200014823574),(1389,140754200109225),(1390,140200014921878),(1391,128103306002456),(1392,8707894651363880632489),(1393,29319919527919614859722784),(1394,38388006895683750760775712),(1395,1040449725517078678),(1396,15101255833),(1397,115465033918161135642271766),(1398,120960373596361),(1400,999917328266346631),(1401,140202162593927),(1402,71335072983970160288530573),(1403,140754200436937),(1404,84122639171612),(1405,136354945491113),(1406,140750106255527),(1407,9445818456959310438560),(1408,109961431654452),(1409,1724940787072729168),(1410,3023207),(1411,16711753897),(1412,1153060608666992819),(1413,100617260679231),(1414,1855536379099480096),(1415,262470492037476332793191841836),(1416,103366241001619),(1417,12617949331),(1418,8117513257767505510534),(1419,7933005284632488460420),(1420,9408654724793481052317),(1421,100617260548159),(1422,1153060609606779061),(1423,140754602557593),(1424,14765711508),(1425,12282306695),(1426,9150584947648211566718),(1427,104465886789779),(1428,118211594469399),(1429,127005875339414),(1430,139102315061396),(1431,1044947826982305928),(1432,76171182104311845520310405),(1433,3416373),(1434,4706091006520444807941596649881622),(1435,118211594494087),(1436,120959433678995),(1437,112713432014995),(1438,855784546259771542),(1439,120959433859220),(1440,127554691555464),(1441,1153060607592603709),(1442,3383655),(1443,37783101291044110716018729),(1444,10330320812410021150725),(1445,999917327058518166),(1446,38388006967750141026107440),(1447,38387564232372776082063408),(1448,38388006967750141495722032),(1449,945889562543670516301561315350),(1450,10939973686),(1451,1085478022457639048),(1452,37783433305389451108917273),(1453,3121509),(1454,1391681012522254396),(1455,14020097521897922011165),(1456,1017935026519163058),(1457,112713432014996),(1458,106389051217826614903808017),(1459,905311496300576913),(1460,14899929238),(1461,2531625),(1462,1044961022799585444),(1463,37783433305389451108974621),(1464,16980582632),(1465,14094467165),(1466,123709488234653),(1467,1153061709319880926),(1468,12282208403),(1469,15237433991081509568534),(1470,76171182117838041390874820),(1471,76171182140357687318487176),(1472,37783433377471237355864141),(1473,7261734054629727131314445433454662),(1474,38388006895683748747452445),(1475,1589839396126556220),(1476,37783433305410893599178784),(1477,76171182117838041390874757),(1478,1387141674270367780),(1479,100617461989524),(1480,12618144956902162448454),(1481,9335097462319832735945),(1482,1396149973036736550),(1483,100617461874836),(1484,8117414157133615865989),(1485,1148555360645005502),(1486,1724931989905834064),(1487,28412966863738020437475350),(1488,945863570601529262869998198878),(1489,10920927384338698674214),(1490,9445579743085422968977),(1491,1387199404939059250),(1492,8855464076159572877366),(1493,1026924081684324520),(1494,37783433305411993916112928),(1495,1544788004811014176),(1496,1148555905367113890),(1497,28412966809694825110355993),(1498,3121433),(1499,8412697195593711812805),(1500,140749300842653),(1501,12987016787982039646225),(1502,1787965337157812228),(1503,633901471333153050184327233708),(1504,1080989268317282413),(1505,10330613552982870114321),(1506,14020088513049064480837),(1507,103366375415972),(1508,119687567288493311217205314),(1509,77682671415708311308050484),(1510,8117414171977224265868),(1511,13209264929289064030255),(1512,940942028867029695485570678852),(1513,103915996954786),(1514,34156213174251582665654304),(1515,34156139337732942207516704),(1516,9224371956933029675165),(1517,1148538865957093533),(1518,2531609),(1519,103366375415941),(1520,99517749108884),(1521,900799097895395409),(1522,1265564827779727392),(1523,103366375375008),(1524,1337586683192983560),(1525,12986944728738600034329),(1526,26297162157928486757777430),(1527,10330424401798990340103),(1528,104466222547089),(1529,9224227824150620070042),(1530,77380661434356521609183406),(1531,1720444884026638387),(1532,250079908047615781915729231880),(1533,1396146124611698710),(1534,14093623317),(1535,15200680120022714261529),(1536,1044961022799282309),(1537,15385147574504980783196),(1538,1148555359906676919),(1539,10330415389651463372805),(1540,990895282853224595),(1541,62870636653085369849487502),(1542,1711436584052031539),(1543,15790975927630359339028),(1544,140754603065569),(1545,693313524393284967880187912200),(1546,9371909852130196578344),(1547,137454121574547),(1548,8191286718314249896081),(1549,136904701436071),(1550,62870046267194771252543621),(1551,905311496569036933),(1552,16979828883),(1553,8117553784115428565140),(1554,999887088206897294),(1555,14020088513050473963612),(1556,1711489362825265260),(1557,38388006967749042118574128),(1558,38387896287284599256899625),(1559,1013430876867526816),(1560,15101255863),(1561,1044961022799618212),(1562,14764515349),(1563,1661854653530554376),(1564,32644723813277031559643172),(1565,14430011540),(1566,104465887019161),(1567,1603340847750209572),(1568,9445872477061671829664),(1569,9445818464106941358256),(1570,1612349146651058246),(1571,15237506057473788264470),(1572,9445588749185166082193),(1573,77380587534757796332716192),(1574,8892267488468502978696),(1575,14093884496544566927454),(1576,3137895),(1577,2040033),(1578,1121523316177813670),(1579,1607853794636169276),(1580,1013428127752904902),(1581,1040455223679312073),(1582,118210789040275),(1583,14430027926),(1584,1117010917370028164),(1585,8412697197792869286036),(1586,900799093062967305),(1587,103915527094429),(1588,17114808545),(1589,38388006967746293205008422),(1590,16711983305),(1591,140750106149009),(1592,16712007905),(1593,7342628397935618048132),(1594,9150431837907345137798),(1595,1144046262788087982),(1596,34156213174254881468891184),(1597,8781695141208258961583),(1598,16711999689),(1599,172884213875445638383925584918761343156265),(1600,38388006967746293204910118),(1601,815249399827603589),(1602,34156213174254881670037540),(1603,1031445275041407124),(1604,9445557221238995419293),(1605,1612356293946564678),(1606,99517749035161),(1607,9445746396615486808224),(1608,1153054008375787680),(1609,1153045214095081632),(1610,14020088513050473963580),(1611,68623971400984126681762589449790734340),(1612,309521886043794948980335935524),(1613,87971199107205),(1614,115458654150789),(1615,120956212289669),(1616,16711999717),(1617,140754200436967),(1618,103366241173657),(1619,1153022121867600032),(1620,140749636386961),(1621,1139534413065109649),(1622,1040435979809603759),(1623,103366241173637),(1624,9224227824150620029085),(1625,1153060608667295932),(1626,140200014921894),(1627,8117414171977224265876),(1628,1044962122310688903),(1629,9335173997120923631764),(1630,115461875736729),(1631,37783433377477284535599152),(1632,8560320698771720708229),(1633,77681158607051135227404424),(1634,124806717800596),(1635,9445881521095975510191),(1636,1013430327111630998),(1637,38388006967749041380261936),(1638,140748226289725),(1639,9372026932528314458153),(1640,7674750854956036792455),(1641,77380661294713593589498018),(1642,100617462079638),(1643,1612349146651205670),(1644,100616455241791),(1645,945894395627069980082441085022),(1646,13577375657532561612848),(1647,1153022121666150550),(1648,66497856797758229383905413),(1649,8855121781692070961176),(1650,140200014946454),(1651,8781650092015966797969),(1652,1148550411634221218),(1653,77380661380308926490812592),(1654,9298239956233342033961),(1655,1080973871395774505),(1656,1153045211477541026),(1657,104465887043719),(1658,38387564200851427920691238),(1659,12148039833),(1660,139103322128532),(1661,15385147566807594008612),(1662,139100905914530),(1663,1135011022027219100),(1664,1071984270167023814),(1665,1139532215585308700),(1666,100616052613268),(1667,1720444885033402430),(1668,936859236566106183),(1669,9445881516150320627874),(1670,1153054007906115744),(1671,9445881505701738938530),(1672,564563528550763975474693677192),(1673,136905372737737),(1674,16980582625),(1675,1080994217999302821),(1676,2150190453584585897409895756611588),(1677,8301967182756507205777),(1678,9335079445721897148584),(1679,102266460979345),(1680,1400676115538296870),(1681,14647012062339038109700),(1682,108203546837467422882455593),(1683,123314603042287727034376258),(1684,122060220735623),(1685,13577312605488041033805),(1686,13208364209366676987945),(1687,10330568524683647590420),(1688,13208332681418425950249),(1689,3023129),(1690,968371786755506323),(1691,70126220951332925597876358),(1692,127008962584740),(1693,1117003218305556617),(1694,136351925542928),(1695,65894390187793823386845316),(1696,122408425186410819356295234),(1697,119688342092277903713206338),(1698,12282380438),(1699,14429905074),(1700,14429905077),(1701,5152348603593309358403423781118078),(1702,13134644792563942072388),(1703,12818825270),(1704,1080994217999442092),(1705,10330613552982870097937),(1706,9408956492909435797708),(1707,17613609726801645310645872814238875652),(1708,62568921720526574835605640),(1709,17114833111),(1710,140204444623080),(1711,84122774044726),(1712,1026932878649893029),(1713,120960708944029),(1714,139102315258013),(1715,140202162667718),(1716,15827450544176243048456),(1717,140754603065566),(1718,7674777890300112208007),(1719,77078356174462170833584300),(1720,13577312605488510509093),(1721,1148536116574019785),(1722,9445881522749135503548),(1723,139102315454665),(1724,9408979024651467956405),(1725,120960373399685),(1726,136354408882380),(1727,1139547059596632247),(1728,14942159953224739758086),(1729,14508622639543973983731720),(1730,9224227824150620029075),(1731,13208440776058035019846),(1732,1153061704957296797),(1733,11437229051169969717255),(1734,13577366650332836921392),(1735,62871559003799854209179781),(1736,140204712902839),(1737,140203907317905),(1738,539803519761609985081052635269),(1739,53199119357155448965939336),(1741,12987016787981905797152),(1742,84626615338611193600483348),(1743,132503634845858),(1744,12282282007),(1745,14020097521898996146236),(1746,118211594469559),(1747,8892375605650314944687),(1748,4649056922774018572332),(1749,1153024870512328767),(1750,564567156582745544208336289949),(1751,208915598762076),(1752,118211393142934),(1753,1148557009375109293),(1754,1711436584052031547),(1755,1711436584052023325),(1756,12617949347),(1757,138000857333908),(1758,1117014218254172317),(1759,30528992813381748808515604),(1760,342311506240749574),(1761,103366375415956),(1762,1148557009375576286),(1763,77380587624830883626475607),(1764,14899929271),(1765,14899929111),(1766,9408924967160140701858),(1767,9298127387684947132540),(1768,2040049),(1769,14942367147398458343440),(1770,1049450876786745509),(1771,139100503318676),(1772,178126320082948),(1773,28412966863738020437499911),(1774,1603340847884836932),(1775,1153061709319864501),(1776,139100503318692),(1777,981902380337037398),(1778,9445881516150925017278),(1779,139104865722574),(1780,14020088513049668231213),(1781,114861087508179586625601596),(1782,108312969494662),(1783,1026940575633997924),(1784,10920927381589449711621),(1785,127008023060630),(1786,17114521783),(1787,9297974246605583335548),(1788,1265537886321950728),(1789,14508622630536774728974344),(1790,9150584977888808198276),(1791,115465402853036562720612384),(1792,990910128676315293),(1793,1720444884026376251),(1794,9298167939327006572692),(1795,140750106321072),(1796,547232368000732618430704918670),(1797,3456759802610970293228846808983953707041439748),(1798,8892262985418631422092),(1799,74961075566961964667256977),(1800,14020088513049064284205),(1801,136351723544662),(1802,968389382095954055),(1803,99515802632220),(1804,1148548762098712766),(1805,9408956502805040406663),(1806,122060220711062),(1807,108207052178234428816678950),(1808,76473265944715673285705885),(1809,1117010918779699332),(1810,1044949476249747589),(1811,1040449725516660871),(1812,1265564827913945120),(1813,12282405021),(1814,1139548711078707401),(1815,29319919473846178935898120),(1816,45036065872377583996444680),(1817,127008023134343),(1818,99516809453716),(1819,140750911610896),(1820,12148039708),(1821,1080983771162443888),(1822,13614134027244725207072),(1823,118210990350469),(1824,1711436585126035547),(1825,118211594543305),(1826,8560226109437932347527),(1827,115461875736723),(1828,2072825),(1829,77380661420845722727334094),(1830,136903559970902),(1831,1144052860663341242),(1832,8412683654553561759844),(1833,115154353777909426801123369),(1834,8523395679379461947524),(1835,1121527164670107874),(1836,1720444885033402462),(1837,1076486768202145926),(1838,68009825913684786888851607),(1839,37783433354953239218593817),(1840,16712081640),(1841,16712081609),(1842,9445746397715132653728),(1843,38388006967749042118557776),(1844,905311496300560529),(1845,17114800353),(1846,87971199107219),(1847,905323041642455173),(1848,756688860172288040),(1849,139103322013844),(1850,9445872513900143747292),(1851,103366241026201),(1852,815239503753060485),(1853,1035941177416278153),(1854,7268773850052505419816),(1855,2089209),(1856,1540298698834763798),(1857,1603411766250586180),(1858,1148557008704340130),(1859,8412530547011920011396),(1860,7010550965915685666961),(1861,968382783818088601),(1862,7342560826347343609896),(1863,13577312604388260708369),(1864,63778253305456582278062212),(1865,8486470663288422318214),(1866,1035946125218201747),(1867,6198826668829361446952),(1868,87971198992519),(1869,10268844167),(1870,14093884491596093440062),(1871,14765162579),(1872,1049447026616762533),(1873,37782916823603376103587876),(1874,87971199090823),(1875,37178048044889095121666070),(1876,309514329740872988338164072470),(1877,123705326993544),(1878,8412530547011919970436),(1879,1121526065091354820),(1880,8486358058452854882472),(1881,140748361277585),(1882,17114833053),(1883,136905171460325),(1884,140754200355045),(1885,14093884491595489370191),(1886,33249260510085932839911446),(1887,936859236700397701),(1888,38387896287284599861264464),(1889,14765711556),(1890,1153061707238883485),(1891,855787295776981137),(1892,53198824209243672341971077),(1893,140204511797470),(1894,125908847050953),(1895,38387896273771052065603622),(1896,118210789040263),(1897,1603340847884836900),(1898,29319919527921814218211350),(1899,4612122917624860639254),(1900,12617964804669589348377),(1901,1126026915805282482),(1903,14765670533),(1904,12986944727638283100185),(1905,32040297760945562395926534),(1906,10330415389651731947542),(1907,7748497031952146794153035915051060),(1908,9445881516150320775343),(1909,120959769223301),(1910,9408884439714182586569),(1911,9445881514501254799550),(1912,7932924198398115102855),(1913,70126147164355531113824388),(1914,140754468831389),(1915,10268885140),(1916,10268868744),(1917,1040449724912705683),(1918,1153060609606779037),(1919,125908175888532),(1920,1612356293946564646),(1921,1153061708514320574),(1922,1139548160517439645),(1924,1044962122512277637),(1925,136905372737705),(1926,2924853),(1927,140754200338633),(1928,118211594543254),(1929,140204444623049),(1930,139102650605716),(1931,140754200355017),(1932,1873523836016951304),(1933,14094540948),(1934,1080973868241920017),(1935,1612420065151172678),(1936,1153045214564450461),(1937,1724939137335443526),(1938,4686036006804967374915),(1939,123708817047700),(1940,140204444549345),(1941,14899929286),(1942,122060220809351),(1943,14899929223),(1944,75264155684704446714396840),(1945,1040453574143393927),(1946,118211594215559),(1947,34156213174253781957345348),(1948,71637304344289428509073540),(1949,17114800360),(1950,103374594981762691779313686),(1951,16711999657),(1952,10268770439),(1953,13490135175),(1954,10330568524683647590408),(1955,38387453493361538668937248),(1956,1387141674270367764),(1957,1387190602873348146),(1958,1153045214430617760),(1959,9482765972356721746068),(1960,1144046262788145329),(1961,139102650998985),(1962,12987016787982039588881),(1963,11363757328498918924308),(1964,8892375592454497796232),(1965,8560329692229227577479),(1966,138003609215111),(1967,123709488177287),(1968,123709152272532),(1969,125908846977172),(1970,1031445274437263513),(1971,14765162643),(1972,9445777897071450554528),(1973,9445755387320926019741),(1974,125907571474579),(1975,1013430876330598560),(1976,1139548159779504309),(1977,17114792161),(1978,123709488226502),(1979,1153060608667254995),(1980,140754468610253),(1981,1153045214430625945),(1982,140752589668560),(1983,1135039063399170237),(1984,122060489285767),(1985,131957302001805),(1986,120960708747417),(1987,139104932921569),(1988,1044961021591625926),(1989,1085493418707771593),(1990,8228180212511533465736),(1991,64987400661665223802036359),(1992,1035949974515990728),(1993,125908847091913),(1994,122060489285782),(1995,84122706968709),(1996,122060220588185),(1997,1062977070777917636),(1998,70126147096801536703266948),(1999,125907571515539),(2000,905324141154082951),(2001,5192893615155299808382027507990697),(2002,1148518522240155798),(2003,9482747982151360766126),(2004,2576128490155799620174094440783916),(2005,14905446626656480772125),(2006,38388006954232195318513696),(2007,1013429776953188487),(2008,15237433991081979469849),(2009,1080985420429500528),(2010,1026935627428962436),(2011,8449626711987856973988),(2012,1117003217700716560),(2013,123709152665801),(2014,124809670926537),(2015,131957436235919),(2016,1153060607929049248),(2017,1711436585126060123),(2018,1337629569381580838),(2019,12282380454),(2020,12282405014),(2021,100617059352726),(2022,13134536697922050924549),(2023,116010624778388),(2024,140754200338601),(2025,125908511432852),(2026,9150490364358582894632),(2027,138003474841748),(2028,4686022490505305563183),(2029,16711983273),(2030,138003609215126),(2031,2941237),(2032,84122707067016),(2033,1148557009912447198),(2034,2515281262251981717995589676318748),(2036,140204713033911),(2037,1945623766688825404),(2038,761196308224704645),(2039,118210990080133),(2040,13245334269153927553118),(2041,9334912789443322912930),(2042,900803498021822473),(2043,594282856124500891624589729940),(2044,5192923328738667914020240177209492),(2045,1144046262788169905),(2046,12617996332616565071891),(2047,15385071001762416369684),(2048,140204377366732),(2049,38388006967746293205270608),(2050,9297861653862831333392),(2051,1148555359436914863),(2052,10268868743),(2053,122060220211335),(2054,1720444884026613847),(2055,15385134050510213890067),(2056,2576128491667288936085707345477676),(2057,1013429776952729733),(2058,77380587633869427217891501),(2059,124809335308436),(2060,1585320401457225760),(2061,252559716987521837668862312452),(2062,262463237744553761983627837444),(2063,8412679160296561352741),(2064,8892402627796626940069),(2065,19948751844240868136501252),(2066,14093884489946423287870),(2067,1008926177124515936),(2068,262474421489161483201370275844),(2069,120959769190533),(2070,7674750867053080649861),(2071,990906280721301637),(2072,11437373172956055117849),(2073,1062975421308764293),(2074,118210252169382),(2075,10920927384338698674184),(2076,968374537145335961),(2077,11437445230550093045801),(2078,38388006967746293205024816),(2079,9187541524128665772196),(2080,1013431975908999325),(2081,309519165997544756919495245870),(2082,89767428043307229095829545),(2083,139103322169540),(2084,14765711493),(2085,139103322169477),(2086,1603336999258267693),(2087,1387141674538803220),(2088,1035941177416278183),(2089,279808000370424893023302664236),(2090,14765416596),(2091,16980025501),(2092,8276094665860639745236720700375072),(2093,140754602655920),(2094,15089828501747556081668),(2095,11437445230550092947478),(2096,1711436585125765173),(2097,517249969098023311461261407400700556984364),(2098,18777495616067495222851165422361100332),(2099,170159960956085300133604519592278347857964),(2100,14093884498193834369118),(2101,12987070831177568067609),(2102,7674638256168252801037),(2103,115465624213973144219402278),(2104,1612345298024652847),(2105,104466222547097),(2107,98538375230493961503506473),(2108,8296352310013454361379438493581316),(2109,115465033918169381509677135),(2110,38552277361872608571644550915801882760),(2111,10920688686960572833809),(2112,10920792269752002215943),(2113,1765480327390117934),(2114,17114833118),(2115,945862663279975253389777682526),(2116,7010605009111415439502),(2117,37480611392548597035008028),(2118,8892371098750475092164),(2119,631422266376491896438263136413),(2120,8560329705973257527431),(2121,100617260728470),(2122,9335083949869669654692),(2123,7305658333200229924999),(2124,1720444882952626235),(2125,14610330271413866733609),(2126,9335137994714801275044),(2127,1022608294668062850242652594198),(2128,1711436585126035507),(2129,77078245372382394145046678),(2130,1499299),(2131,11363433064927097757716),(2132,13208364209364596613161),(2133,76167972019532010070442038),(2134,1085497268072390852),(2135,8560320698774204096645),(2136,1134991228871409788),(2137,10805313560),(2138,88520954478620),(2139,103364830945329),(2140,12282380441),(2141,12282405017),(2142,104465886920839),(2143,1035947774888738918),(2144,131952200777756),(2145,63477573957288180182837350397078986774),(2146,1153061707239055510),(2147,136354543165644),(2148,981897982156013608),(2149,9445746376272105455773),(2150,1153061708514443439),(2151,1387176309222187044),(2152,114859316620739711664037924),(2153,1022608598670229528097451335705),(2154,1603338098971279396),(2155,140754603188431),(2156,140200014921751),(2157,6494042131851214160008),(2158,34730280319139297086324912641604296846),(2159,626464157218677832465591206033),(2160,105015642783906),(2161,15237474528977861886031),(2162,1116979029250982020),(2163,71637415024765417651994760),(2164,100617461981308),(2165,13577312601638340788271),(2166,1400689311288639550),(2167,100066363441206),(2168,1139534413065167010),(2169,11363685274753373192237),(2170,77380144632758791256162464),(2171,136351724003460),(2172,76775645027646455489609894),(2173,77380587593326033307549858),(2174,34156213124710336557350944),(2175,1724939137335214118),(2176,72544367756494956485935258),(2177,12655038453846748413990),(2178,140754200354985),(2179,13614260143428863828028),(2180,7896026202252887867529),(2181,1116976830362042500),(2182,136349710737540),(2183,1116971878934913049),(2184,74961075454363176883257360),(2185,13208440781556264263750),(2186,77380587539282836839481501),(2187,1085493418036633764),(2188,8412404431376664789092),(2189,623994323909329235073576566948),(2190,2150175607069896720337864199553028),(2191,34155954870289456265691158),(2192,13208377720165357772847),(2193,810732055700734004),(2194,14093884496541143916583),(2195,1116971880009179217),(2196,418872699906048006),(2197,1148554259522642124),(2198,1144051210187161700),(2199,70126184003803232857030790),(2201,2150158273491163044391430960373764),(2202,631424986754742959875395158166),(2203,1062975419631083653),(2204,76171182117838040384241860),(2205,1143998428126150782),(2206,26296092093637178211598355),(2207,1135007721545826428),(2208,38085775481295445602770983),(2209,6287858970060776531543700206354454),(2210,421971072473048145111643598972307040837654),(2211,8276094662233603991441755194736706),(2212,12987016787981905371153),(2213,9445818456959310471328),(2214,77380144848956864352297136),(2215,900820541056934020),(2216,8117553768722064375948),(2217,127555161366691),(2218,1071983718196207782),(2219,13577312605487772336145),(2220,7674777876553801015432),(2221,1157564209098907735),(2223,8560194570494699405457),(2224,1855500640340590612),(2225,32644797613767974375989252),(2226,1932095923027591238),(2228,56825601668094157741260933),(2229,1022593785491953434462696169554),(2230,1121524412534521910),(2231,1148557008569884834),(2232,140204712886429),(2233,5192923328738999991462707684802720),(2234,1153061709319626942),(2237,51177427936563469212387985891740778502),(2238,1032519373351505834276999733268),(2240,8560329705973257265287),(2241,1391626030229389320),(2242,851279296895164548),(2243,127554691555352),(2244,15237582624166085640230),(2245,8560329707621518287023),(2246,8621046651157975999391358970568708),(2247,119860593524936),(2248,1265544484197007380),(2249,9445872513898667016349),(2252,16175145191),(2253,855784546461073561),(2254,60147527905544420282515464),(2255,1040432130780577942),(2256,100616052613256),(2257,9445872513899338244253),(2258,314470925933343354736255344681),(2259,10330361346455935041543),(2260,77380587633869427754893521),(2262,11363464594523139973161),(2263,38387564236863727164506116),(2264,9408879922918737887377),(2266,11363433067675876753413),(2267,124807321936022),(2268,8523301094991194112132),(2269,1085495069048594558),(2270,124809201172684),(2271,1153060608063275196),(2272,1080956828496298008),(2273,17181769928),(2274,12617996335915704442950),(2279,77380587588826833874542796),(2283,1040442027123286151),(2285,1153061709319626935),(2286,1589788262325731348),(2287,29319919473846178935914516),(2288,1153058409308028968)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743052,get4 s2743052 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743052 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ce2d988a512e5 0x24c2577cf1713e1 0x3c5c4a98c651d66 0x57c0ae81cd0f22) (w 0x3ec26ccc12918cb 0x29c45378a9f12e6 0x36643e887cf1666 0x463a4b9c1290b66)) (q (w 0x3a148ba85910b42 0x1e4478b89531402 0x1f3c538903107aa 0x4784577897318ca) (w 0x1e4401c85130252 0x266201cca730cfe 0x19fe3c885139e2e 0x12d201cc0391352))) (q (q (w 0x1442a449738f76 0x319601c892294e7 0x36663c88f171225 0x118201cc03918ca) (w 0x18f431d84db0026 0x1cf429c82a3087a 0x192430587170e7e 0xa8e2cc87171d9a)) (q (w 0x1092632c0f71281 0x10f424d8013002e 0x1a941514edd8882 0x167c0f6875f1ff2) (w 0x167e0f682e68547 0x16943af87171659 0x3bc783c9410792 0x2cb27f3c03901ee)))) (q (q (q (w 0x41d653785450a32 0x13bc06587cb1109 0x1b8c1248bbb0602 0x75c0d5809b13fa) (w 0xe4077815502a6 0x2bec4c68a1f0b4a 0xbd204dca4f0792 0x964369830d017a)) (q (w 0x3fdc2ca8e2112fa 0x28487089fd0dc6 0x24040f581ab0146 0x26c83a87cf1786) (w 0xf242d28afb131a 0x25b44a0915b143e 0x3f9c3cb87951386 0x26e01c80ef01ee))) (q (q (w 0x26a20a9c127234d 0x148c5ec409b8136 0x7d2124c5a50e7a 0xa8a0fac20b040a) (w 0xa8e2d283c90f2e 0x2dec64b80510cf9 0x16562d9812914de 0x1edc41688e716a5)) (q (w 0x16cc09487652062 0x5845cc910e8dc7 0x406c022804913ca 0x12474f8b9e8093) (w 0x1b8c1ec81d71812 0x26bc09485950f9e 0x287c2d9832b06ca 0x18a429e82670546))))) (q (q (q (q (w 0x167a024c5a50792 0x437a151c3c90f2e 0x75c480840f061a 0x4a437183d51786) (w 0x16941518a1f0792 0x16cc83a87cf12da 0x1244c682a3143e 0x3bc4b689410b4a)) (q (w 0x3e407b809b0252 0x3c1a024c03901e6 0x3bc07b80490f2a 0x29cc64b40498072) (w 0x26e537812916f6 0x1512024c0491351 0x3ae44eb45959d3e 0x1e44577459f8f1e))) (q (q (w 0x75c5d0459f8b3e 0x1e4449883c90b4a 0x16cc3c88f17153e 0x1b8e07780f70b3e) (w 0x7ac0e48bbb11e9 0x24c41e485a505ce 0x1b8c43c895313f6 0x3dc077859f0b66)) (q (w 0x1243c087911e2e 0x19fc024459f8072 0xcac0fa40498b3e 0x295a0fac365135e) (w 0x3ad4632459f8092 0x44522cfc59f0072 0x1cf425f86451a96 0x1d7c8df81ab1ff2)))) (q (q (q (w 0x2afc1e481d71dea 0x167c2d289750e8e 0xe407b894501de 0x19fe2cf87810092) (w 0x1b8e36785dd1fc5 0x3dc4948d031d09 0xe433f86e31d6a 0x167e4d480398b3e)) (q (w 0x167c4d6877b0a25 0x1512024c0490072 0x167e2db85138a36 0x248a095c51d0255) (w 0x1260248d990092 0x19fe1ec82391729 0x1b8e08081111181 0x270a3c0c0b301a1))) (q (q (w 0x2d4067478f9e92 0x404088910a8f6f 0x12b426a801293af 0x4b60968d8a895b) (w 0x126c214842512f5 0x4c539c00d002e 0x3d34464850515df 0x1e4c2cc8aff0c06)) (q (w 0xd4a0efc1df0a0b 0x1b023c9c8f3186a 0x1a7c87a46c19016 0x23ce3af87630e7e) (w 0x3bfa57dc68322c5 0x1a5c21b86591f36 0x2e8686b8d7496a7 0x2eee2c885230a65)))))) (q (q (q (q (q (w 0x9aa61ac101110d 0x1ff444d84b501f6 0xcac41288291666 0x5745ee8f4881f7) (w 0x325e2168ddc98cb 0x572681c3210821 0x73407b88199032 0x270c6a5c32b0252)) (q (w 0x16940eb88f29b17 0x36660948bc291e7 0x1c82710c21906b5 0x196c79d4e858a46) (w 0x10a408e85389d3f 0x126c00b800d0026 0xd0a783c6a31dba 0x3e6e390853901c6))) (q (q (w 0x1ffc3dd80290969 0x82c8b18ed31126 0x2e427f1c23f0656 0x46440b14fe78e22) (w 0x3bf62d28efc9fef 0x34827fccb7b22c1 0x1c445f6836f0e1a 0x10b44764ad595aa)) (q (w 0x34862ee90cc97db 0x43ea80dc0c309c9 0xf24479507599fa 0x43361f78f0291e7) (w 0x2b5286bc12918c9 0x437e11f8ad58252 0x1eda87ac4250a65 0x7c47a647b780f2)))) (q (q (q (w 0x442e06f811ca1f7 0xf0c71086ab1965 0x38862cc89d30e32 0x40c2887c4ff0bf5) (w 0x1edc2124ad795ae 0x33f401d8101061a 0x405477e85351dbe 0x1cf42918bbb0ebe)) (q (w 0x180c7bc851512fa 0x25b42cc81f121f6 0x186c38b897a8077 0x186e2cc8cb30ebe) (w 0x3b747838f7712f5 0x126c21447b78b32 0x1c5c8d180131eef 0x1edc4bd8c21148a))) (q (q (w 0x3e1a3dbc5991dba 0x1cc78c461b8c36 0x17c0e24f198602 0x40561878cfc9f0f) (w 0xfd67818d2107e9 0x24a2690c5810be5 0xba781c909039a 0xa9a164c0d50592)) (q (w 0x78406a43118622 0x34be0e68d2ea1f7 0x445648381cf11d1 0x2412898c0ef190d) (w 0x333e5298ccf1d1e 0x3a74627838b07b5 0x313c384916a8717 0x36ae17b8daa9d1f))))) (q (q (q (q (w 0x25228adc23f2311 0x8dc8c44db99b72 0x34862758d20a2bb 0x7546c78cd110b9) (w 0x16264388588a2c3 0x2d22438c07120b9 0x1c46034b4980e2 0x2a7c537884ca2c7)) (q (w 0x15140278ee2909b 0x1c413a404f8a86 0x459e086853a84eb 0x43228b5c3391d8d) (w 0xd328bac50309ee 0x1c6c31251779f56 0x45fe042886ca2f3 0xd5e3908357190d))) (q (q (w 0x17c42f6857b1a4d 0x4656359900ca323 0x11fa61ac1111869 0x465e21b80950cbe) (w 0x2e4a6b5c77f1ad5 0x4a477251a38e36 0x3e407987b09dcb 0x456627b9158a34f)) (q (w 0x1fd252ec11914b9 0x10dc23c47f59092 0xd1c76951ab8cbe 0x1c3429f862c868f) (w 0x3a3e54f8e8ea367 0x3f3660382131f99 0xf0c7f987951a05 0x3fce32f8b6c9a07)))) (q (q (q (w 0x11ea8dfc2211bc1 0x2547cf84372372 0x3c2669c81fb1e12 0x119400991a31aed) (w 0x465c5dd847b09a2 0x10a26bbc437012a 0x44c41a751a3801a 0x3e72898c3290e3e)) (q (w 0x43429a51b98222 0x2f6e2918bdaa38f 0x472623f805908e9 0x2a428e5c14706f9) (w 0x140400651cd81e6 0x11242a451d189ea 0x14747fe51d3824e 0x26c64d889de8a3b))) (q (q (w 0x2d1462383690c65 0x3ff6180907e988f 0x190427184df0385 0xdb40c0823707aa) (w 0x1c7419d833906de 0xf7c5f9507f8652 0x1d8468b836087bf 0x345e12e91ca97e7)) (q (w 0x27f2819c22b2065 0x8dc6d051cb8f22 0x470e8e591c29b43 0x19b68e18e490cd9) (w 0x470e8e5872713f9 0x358268ec5991a39 0xd7438f8cbd1e36 0x32326b0c11306c6))))))) (q (q (q (q (q (q (w 0x2aec29d871f1d42 0x44c6b083cd0eae 0x3c1425b8bf2a397 0x359429d87170e3e) (w 0xf3e2d28119079e 0x1ca225bc7b12321 0x3a9473e4bf3a396 0xf5c3b54d6582da)) (q (w 0xa741534e7d8e6e 0x1d043a18da70c72 0x1b1467487730e2a 0x3e4a14ec3e90f12) (w 0x192c6ae4ce98aee 0x472e73f8a4a9abb 0x290a8eac11b07f1 0x41441bd51cba396))) (q (q (w 0x3e5e0468f96a0a3 0x2d2c1ea85ab0ed9 0x1b1c680476d86f6 0xf540a583769697) (w 0x340633a86790ed2 0x22926e4c5ab1b91 0x1c7c76f4f239e46 0x238c3a58d010aee)) (q (w 0x19cc44b889b14ee 0x39245238ab50cf2 0x11146368a270cea 0x3c8a55ac4551466) (w 0x2ad441d85290b56 0x111422a84571466 0x3b7a55ac6770cea 0x229446f8a771852)))) (q (q (q (w 0x38542a7883b0b56 0x2ad462e86790ce6 0x134c81646798a42 0x10e45dd800d0a6e) (w 0x38542a7883b1ea6 0x317433c8a470a42 0x472c52189f7156a 0x2eb233cc9bd1412)) (q (w 0x73441dc583075a 0x2ad611c8d56937b 0x30a62e1858b0bf9 0x317629d91b90a65) (w 0x27227dc5cd09f5 0x17642314d018956 0x90c7674d578aa6 0xed46cf4ecf87b2))) (q (q (w 0x34346488cf11e47 0x124c4648514a05b 0x3b348d451b9891a 0x163439e91b90a16) (w 0x17fc0f185fb0a46 0xf1c3b1458d8b1a 0x7947e045fb8d3e 0x77c01d4fc18f2e)) (q (w 0x312a01dc7971246 0xf1c8b941df9882 0x19b43af875b15fe 0x77c02487970b32) (w 0x104a57fc7971882 0x37841e1822721c2 0x1d6c7a68f069897 0x2bfc62585991dfa))))) (q (q (q (q (w 0x33f23adc7971f82 0x2bfe3cb8719194e 0x3b3457f861b13f9 0x1d6c3cb87170b32) (w 0x34547a68e2c8c37 0x77c02485990cda 0x1e5c620875b0c36 0x186e68a896c83bf)) (q (w 0x77c2f08d151579 0x2bf41ba41df8c36 0x10443d483270c37 0xf0c3cb822721c2) (w 0x43a46558de1066e 0x119a193cd1d0e8e 0x98c8238cb31be6 0x424c1bc8297078e))) (q (q (w 0x3c0048797028a 0x3f2c83a4467867e 0x9cc08f8a0d046e 0x1f443fc81591ffa) (w 0x19b607b81cb22fa 0x166403982a31266 0x260447b8a05203e 0x1e5c233899b122a)) (q (w 0x119e655832703be 0x1484825811d19f1 0x407c039866c8eb7 0x260447b8a051266) (w 0xa8c3ad899b122a 0x1e5c65584670b32 0x126a151c32703be 0xf240f681ad1e9a)))) (q (q (q (w 0x255c823875b0b32 0xa8c233c797002a 0xa8e7e081df064e 0x412c6fe85c50f6d) (w 0x3454336ca0f0a42 0xc9c15187971f82 0x46fc33642a383be 0xa8c0ef8fc10f2e)) (q (w 0x255c87843279a2a 0x3882336c1df0546 0x43a41e18d03035a 0x5a3dbc7970e8e) (w 0xddc2e28401035a 0x1d6c19f81450a52 0x1edc23390cb1882 0x1e5c193866d208e))) (q (q (w 0x77e15181df1f82 0x33f2151c88b1bb9 0x12d2193c401167a 0x7f44634401952e) (w 0x3992233c60b0c82 0x34fc84645298b8a 0x3471d90bf084a 0x29ca336c013002e)) (q (w 0x3e842ce85991e9a 0x77c0f88fc10f2e 0x34540a8803a8eb7 0x411a01dc75b03be) (w 0x4c00b849b084a 0x14520efc5072026 0x16fc0ef85051ef2 0x16647bd85ff1e9a)))))) (q (q (q (q (q (w 0x16320efc1f10f2e 0x167457745058b7e 0x7c40ef85290a0a 0x164c5ed41df8f2e) (w 0x10dc32f86268a0b 0x14561d68d4a8a0f 0x14a60a681450849 0x16360b0801f02b9)) (q (w 0x1676122844915a9 0x23823adc1f301ad 0x1acc61588df04d2 0x9a6342860720d2) (w 0x14ec29b85690b51 0x23c404889988ad3 0x23409788c48f6f 0x4bc8bf40918122))) (q (q (w 0x59c752809111ea 0xf1c558409182da 0x1cfc1dc8d84878f 0x231e1d591ac8773) (w 0x29ce21384290a9d 0x623ccc7991945 0x2a5e2bb85831c02 0x188a56ac4eb1a55)) (q (w 0x319c0d54aef8c8a 0x1ccc398904295fb 0x2cf682986e895ff 0x2b5a5edcc670825) (w 0x80431e4ad78656 0x31064ab845503fa 0x454a32bc6571de5 0x444b74c4b8642)))) (q (q (q (w 0x18824b7c20103fa 0x3e62651c20103f6 0x329e290813f1aae 0x2db2221cf1b0885) (w 0x32ae10081fb0cb2 0x3bc0868f570031 0x32ce008800b002a 0x32cc67cc81b16bd)) (q (w 0x340c72489709a07 0x6473f89750656 0x2c00a8011123e 0x217200cc90902ce) (w 0xf541408a712076 0x32cc2098419102e 0x1e74638897107a6 0x5ac00c89591a2a))) (q (q (w 0xa644b6891f02ce 0xa94008800b002a 0x24240ee832b068a 0xa9662989588033) (w 0x217411f88751a49 0x254c32d866710d6 0xcac008800b002a 0x21b21e9ce7f12ea)) (q (w 0x541e988870cc2 0x544f280110016 0x6408f80110016 0x254c5b6895c8033) (w 0x25a44b8885d168e 0x1cac3cd8791230e 0x2c00a801912da 0x6610081fb0022))))) (q (q (q (q (w 0x323a1e9c4d108c5 0x196c5b648758b2e 0x357c1bd4c8f92ba 0x5400c88b507ce) (w 0x24240fe80110016 0x32ce67b89488033 0x33de4a483c31b71 0x7fc00c8c8d1291)) (q (w 0x180200cc90903f6 0x30ca484c78b0b8e 0x1884356820103f6 0x5400589e49867) (w 0x429445a4d038022 0x7ec14c8c329a3b 0xeb44e54c338402 0x1e441e481ac9a57))) (q (q (w 0x355e73f8744835b 0x380a40ac8150605 0x3e9c3954d5f87ae 0x2584328863d0c76) (w 0xa7c10081fd0032 0x18bc225862c9b0b 0x36e6422842e8897 0x32a700c5791c81)) (q (w 0x1f643e58163004a 0x13bc0e886f11172 0x1a404982f7118a 0x54333828922a6) (w 0x7f40fd80110016 0x24a2012cd0312a6 0x3e407a894914d6 0x1d4a462c1ff01de)))) (q (q (q (w 0x38e41ad85830742 0x30ca535c1fb03fe 0x3cc44544c338cb6 0x22d43de812912c2) (w 0xe940af811f1a8a 0x272c3e888970756 0x21ac10081ff1ffe 0x254c68187471866)) (q (w 0x44005885d0dbe 0x1f645a447bd802a 0x29ac71c88d9039a 0x1c446287bd1292) (w 0x2c00a802510ba 0x7ec64747bd8022 0x2d044a348c58402 0x129a4a4c06900e2))) (q (q (w 0x84c599888b187e 0x252433389469683 0x349445e494980e2 0x22a40128f3110ba) (w 0x35bc45a89750252 0x3c0c08f83c91a8a 0x225c4a48c0702be 0x1b7c3078b410fa2)) (q (w 0x2c0ff80150532 0x340c4a982010022 0x3e43de897102a2 0x254c10081fb191e) (w 0x2c1c4a340259a06 0x9467b4299814a 0x33da012c7bd12e2 0x7ec81f47bd868a)))))))) (q (q (q (q (q (q (q (w 0x1a144b848a98402 0x54454886b0f7a 0x340c4a980110016 0x21aa4a4c0250d06) (w 0x1b7c4b88c330d0a 0x254c008800b002a 0x1e4456d4c3f9a06 0x129c5b58272991f)) (q (w 0x429445a832b047e 0x1c45b88651117a 0x21ac1098c8f10ba 0x230c07c8c3f1152) (w 0x5401286831292 0x340c4a980110016 0x205c8c6881c804b 0x3bd449448a98656))) (q (q (w 0x24a6195834f01ee 0x252632880491881 0x2bec10588a91251 0x22f4647885d118a) (w 0x1ef43c888c31292 0x544008800b002a 0x3f8c78b8960918b 0x3bc5da8d2e9253)) (q (w 0xa641af8e3914d6 0x251a0ffc1fb03fe 0x34da14cc92915b6 0x25843288e5718ee) (w 0x2c00a885d1fc6 0xd9414f82010022 0x230c14c8785160e 0x30cc61f886b03fe)))) (q (q (q (w 0x5436f88c512e2 0x340c4a980110016 0x2c00a8d1d004a 0x254c6818d850022) (w 0x1e7456d40258dbe 0x9601282a483ff 0x153c1e981e51925 0xa6625785fe8403)) (q (w 0x1acc39791070dd5 0x162c2ff429f8d0a 0x2c01289e4854b 0x802012c011002a) (w 0x29ca100c78b0b8e 0x359a1e9c5c9004a 0x21b2462c429084e 0x109c6d249298cce))) (q (q (w 0x29ca4a4c0250852 0x19144f24a6b8b56 0x18e417786da95f7 0x3cc443642ef8c7a) (w 0x93c4f28b6b8856 0x194c4f24bb584b2 0x12443b282ef04be 0x1b7c2158025084e)) (q (w 0x52c6f94bb5976a 0x1d941778afb0ce2 0x10ac01284270922 0x19c65da82530dbe) (w 0x2bee19b8bd306b9 0x21b25dace4910ed 0x1d9417786710ca2 0x10ac01284270922))))) (q (q (q (q (w 0xf5481a46718dbe 0x194c5b546718ce2 0x109c177867113ca 0x9424887650856) (w 0x1c9c4f246718dbe 0x2eac636918e96d7 0x1ca40d8840f04fa 0xd6c1da854f0aa6)) (q (w 0x25f43c88745076a 0x10a4213842b0e42 0x122c24883d50eca 0x30ce5b58025092e) (w 0x2264494848f10b9 0x313c47388e1105a 0x109c2a787290b56 0x22f435980250852))) (q (q (w 0x1e4443b872f0ce2 0xca46a488b516d6 0x463a494c9e51866 0x125c248897d160e) (w 0x41ba5b5c0250916 0x20a4416889b11ce 0xcac594836e9867 0x29cc2d58c329653)) (q (w 0x2dac42e823f1652 0x22f42148427116a 0x9449488c30ce2 0x297c5da46719292) (w 0x22f482f885c9253 0x309c6f78ca10cba 0x2a644618a970e52 0x29dc72488770e5e)))) (q (q (q (w 0x24a447388df105a 0x109c2128553023e 0x252445a86710852 0x122c24883d3204e) (w 0x945358025092e 0x231444143d393ca 0x104a1e9c02507a6 0x19763bb8417057a)) (q (w 0x682338c6511a6d 0x19c445e41a18142 0x231632d8b7c8ce3 0x24a627783010de1) (w 0x309c85087070801 0x21ac342820b1042 0x10ac36f8747118a 0x15dc29b80ef0916))) (q (q (w 0x9421284290a66 0x125c8c789e5176a 0x1006012848b0922 0xe741d58211219d) (w 0x9421490f49293 0x11ec049851694d7 0x199c4f24a9788ea 0x109436f8a971653)) (q (w 0x124424b918f084e 0x100442e80250916 0x254594847a952f 0x14dc54b859b023a) (w 0x463c2148427084a 0x29ac200885d068a 0x9424b848b0922 0x125c73f897c8803)))))) (q (q (q (q (q (w 0x29ae012848b0922 0x23345a28d250ce1 0x29ac441872f184e 0x2dac42e842706ca) (w 0x1d1c4be88c510d6 0x122c2488497231e 0x1b7c2158025084a 0x23141368d568ce3)) (q (w 0x1c845b586df084a 0x463c20088c3066e 0x10a42458491092e 0x19c445a842b004a) (w 0x122c248849712fa 0x10945b98747004a 0x1c9a136c0250852 0x392a338c3370eaa))) (q (q (w 0x11d439d877b0ca2 0x16ac2d984e71106 0x1f6444285ed0be6 0x73433888b51a5e) (w 0x385c2bb88bf204e 0x14cc65e897b01de 0x9b443b897d0a6e 0x109c212842b0dbe)) (q (w 0x463c1e98de30852 0x942458491092e 0x3ac2136c4011186 0x2b2a1e9c2a10732) (w 0x1c242a3440183e2 0xfe619b83f88a8f 0xe6e3d985250735 0x11e2338c7411d09)))) (q (q (q (w 0xb1c258822d0066 0x39623aacb7d0c3e 0x44429b48778d72 0x33940308cb4916b) (w 0x3cc3d348bf866e 0x8543e0807694d7 0x1e02001c0030002 0x7bc734478180fa)) (q (w 0x14da3e0ce63199e 0xd8c54bcf1b1baa 0x29dc60689f89597 0x29dc8684b299666) (w 0x82c89e4b6b9666 0x44ec0b44b7381e6 0x295c394827f176b 0x11c45da4c0d843e))) (q (q (w 0x3d3c020861d17e6 0x2ed660687270e52 0x1a1430b8a650f81 0x18745298a231462) (w 0x2b2c33085f9085a 0x1c7c3948abb197a 0x29641018e77194a 0x17e63938991176a)) (q (w 0x1c9c756840d1905 0x3a92330c5f906aa 0x1f062928883081a 0x32f4532cea10e51) (w 0x1c9c330822b0f82 0x32f22fcc5f90586 0x103439344438886 0x199c13f8d6102da))))) (q (q (q (q (w 0x1f942fc82210e52 0x199c500427f935a 0x53a2fcca570e52 0x70417680bf06ea) (w 0x15a424485df0386 0x100c20683c10726 0x1494291875717a6 0x25d429b853b0a42)) (q (w 0xd641aa8c5314ca 0x295c3938a570586 0xd665408d2e8587 0x17ca1c9cbe904ed) (w 0x116c5a545698afe 0x1d5e6e88a528cc3 0xccc1388bbd10b1 0x29c43fe807106de))) (q (q (w 0x25143e787d506b2 0x292c077811902ba 0x167411f812913d6 0x2b4c445861686b3) (w 0xdbc29b8825085a 0x1ca4194871f225a 0x8fc1ac835d0e4e 0x295c4d687570252)) (q (w 0x1f0663e8a0086b3 0x264452b8359147a 0x1ca4307912c86b3 0x353c67947e5814a) (w 0xd644e38bdf1106 0x264449382030fca 0x9fc2fc82c31626 0x34421acca57135a)))) (q (q (q (w 0x3bfc68f846f08e2 0x1c7c19c8acb0a6e 0x241408c835d0e52 0x7240e681d1128a) (w 0xb0c493897506b2 0x295c4d6827f0bf2 0x8fc3038c3884ff 0x9fc6298a228587)) (q (w 0x104119427f94ae 0x3b321acc53b1ec6 0x8cc32d84371f3a 0x1ca21acc359007a) (w 0x1d4c5298685225a 0x1eec46c87270f36 0x11c607b83ad06a6 0xaec48281eb1b29))) (q (q (w 0x1a1411782330ff6 0x2644101912d0cb6 0xd14394879b14a6 0x1c9c6298a23124e) (w 0x11c44a285930b46 0x8be2bb89270406 0x8be1178abf0e4d 0x2802238c23f17f5)) (q (w 0x1bf2117ca57045e 0x10dc7ce46fd8082 0x8bc1ac8a008fcb 0x33a117ca57068a) (w 0xd660f580d909ae 0x58242ccb6b10f5 0x24160948b8d17ba 0x319a4bac6990c3d))))))) (q (q (q (q (q (q (w 0x3a2c5094a65861a 0x8dc11f841f138e 0x414c316862f088a 0x36dc38387310d16) (w 0x1eec46c874f0ea6 0xeb45b58353112e 0x8b44a282a90b06 0x292c0778111021a)) (q (w 0x26441a2820313d6 0x3bfc54b87288553 0x149480488829503 0xcc77c4a819502) (w 0x294c1548a81152f 0x328451e87270f36 0x288c1198e4914b2 0x2a5a119c34518a6))) (q (q (w 0x3bfa119c2330222 0x174c7ca42a98fca 0x295c119822e8fcb 0x44489d8ab2845f) (w 0x8be2fc822e8467 0x23642fcc5470e95 0x2a0640b87bb14de 0x58254bc6071b7d)) (q (w 0x1c2c64a48239046 0x223c3dd88d50696 0x2d2e3428ed31126 0x1484020803d0a6d) (w 0x8be117827e976b 0x9fe849833d054d 0x3b725eecf8d0aa9 0x39542a9856709b2)))) (q (q (q (w 0x137c2aa4be98a42 0x460469b4bf389b6 0x164c1ac800c97f7 0x164c0064c0d8b46) (w 0x116c62c4c398b46 0x31062cb914a987f 0x316607b83ad06a5 0x2ad2647c5251c8d)) (q (w 0x1f423c4ca5874a 0x1a343a9447988b2 0xcd43d14ccf875e 0xcd6217883f0f5a) (w 0x42648f81092275 0x2a5a681d14306d9 0x16fc7ca4a978416 0x2bbe3058aee9a23))) (q (q (w 0x22d268ec5d31db9 0x164c29a48b58872 0x149408385349a6f 0x355e1e18f7e9a93) (w 0x358615682ab06a5 0x35be01e80e3084d 0x17846c2caaf0e4d 0x36966a088089b2b)) (q (w 0x16a26eac6a12299 0x3e226f1c4890926 0x38864cf8e178cb6 0x2b1a572c5b315c9) (w 0x113c0064e2d9d4e 0x10f47934d3f9a7e 0xa7c666903c9c73 0x1d345508a86999b))))) (q (q (q (q (w 0x106420b83a107aa 0x1cbc3428ccd05ee 0x39063288998999b 0x42841b74e478e52) (w 0x2b040f788f09caf 0x3b044bb84ef1332 0x26b42d9872f04d2 0x314c4ce86851cfe)) (q (w 0x399672389a11336 0x201c6a18735189d 0x3cf26a1c8471082 0x39a611f91031866) (w 0x29ca4d5ce491355 0x29ce72a81490286 0xe0a72ac0070239 0x33321c1c82d1132))) (q (q (w 0x3b9c4cf4e8583ca 0x21e453b8a9f184e 0x4041364e8b90f6 0x2acc64d81670102) (w 0x269c4cc81dd1d43 0x3ac609c89991cc6 0x160c2778e8b0bdd 0x7a40f7892d11e2)) (q (w 0x23c64d5872f0392 0x3a2a750cea11331 0x448a745c9ab0e5e 0x17bc0e7892d183e) (w 0x4448914ee789de 0x3a2c77387b702da 0x266c2d988f11d42 0x266473189a71d62)))) (q (q (q (w 0x3d8c732899e8f6f 0x1edc2bb858315f2 0x266473189a71d62 0x309c71047b79356) (w 0x1cbc74585eb09ce 0x394c4bb48f19356 0x1ca44d089ed0cce 0x267c4d3868518fa)) (q (w 0x17aa710c9ab18da 0x39fc4d44b87970e 0x2f0c2778e289ccb 0x7dc6f84e2983a2) (w 0x196c4cc41f7841a 0x1314771420d933e 0x23c462a857f1796 0x146c222812d046e))) (q (q (w 0x151433e8a931e7a 0x26ac73489a11346 0xec2478c1290b66 0x42a21d8c3d707b2) (w 0x2cdc4cc49a3888a 0x3b7c08288c30a42 0x160c49685211642 0x2382461c9ab0aee)) (q (w 0xe0e3b488e70706 0x410c3a58e211331 0xf5c4ca85af0b6a 0x26ac397838307b2) (w 0x1484247492d934e 0x238444c862f0e1e 0x26ac4968e591866 0x123e46189a7047e)))))) (q (q (q (q (q (w 0x196c48688f10e55 0x1edc46688ad133e 0x456c1348c331332 0x123c4cd85b32206) (w 0x26b44d489ab134e 0x26a46e8823f1cca 0x123c6e889ec891f 0x39944d689a90c52)) (q (w 0x123c72389a0891f 0x10b461d448f9352 0x27b487f90688f6f 0x154c22286351342) (w 0xdec38f82370e52 0x37240a583e71a8a 0x264c73289ad1356 0x123e36f89a9091e))) (q (q (w 0x26ac4d082690419 0x26a43948e410b66 0x39944d6848f1336 0x8346e889a6841b) (w 0x350c225420d9352 0x230e5a28a9f091f 0x2662478c7291351 0x25dc4d488f10cce)) (q (w 0xe84572420d841a 0x24364c48a5e91e3 0x319a496c1790385 0x2ee40eb8c91061e) (w 0x16cc094890c92ef 0x264e3588e589313 0x26566448a651749 0x26a41068c531339)))) (q (q (q (w 0xc3c67e87a8841b 0x15c62b887208f53 0x266606f80e30aa2 0x15ac5f480e90e41) (w 0x14844cc85350a6e 0x1a64856499b8c16 0x17ca4cfcedd133b 0x244cd49a1a3ba)) (q (w 0x149c7c084628013 0x155e0a585569337 0x6fa4d3d1010ef1 0x2a2c53649a98166) (w 0x26b626a84d11357 0x3bfc21b871b1189 0x27b62688f2a918b 0x2d92532c0ef1875))) (q (q (w 0x1f342b94a8b89de 0x1ea63ca87a88ae7 0xc340f080b90591 0x1f360468e908593) (w 0x1b2e36585d71b89 0x1a72330c6430cc1 0x1e2436e469d8efa 0xde236ec6ff0e0a)) (q (w 0x46aa382c33f028a 0x2ce25b2c08308a6 0x44464e4b39886e 0x2f2e0888c9e974b) (w 0x1ba2151c2a3115d 0x37c2134b05960a 0x2fa67958f2f16d2 0xf6a0bec17d1a69))))) (q (q (q (q (w 0x1dac72c82e12132 0x322642788390e5e 0x310264ec7d702c5 0x164c5ec4c418f3e) (w 0x327e0078e5497b3 0xfe299803f0ae9 0x35269ac59322a1 0x319c5e640d58166)) (q (w 0x392a5e6c30d1a3e 0x1e246f24d438e82 0xe3c1788b769b8b 0x2c821c7c73b0eea) (w 0x2fa62908edf17d2 0x20ea1c7c77d071d 0xa8c375483b8e5e 0x37ca6e4c6b30547))) (q (q (w 0x29aa6f2c4390a52 0x4e45594a6b81f2 0x21362d9884c9be3 0x3c442a9846d1cf5) (w 0x1e0628187809c43 0x75468f83e12111 0xdf406281bc9c83 0x1302062c33d02ee)) (q (w 0x3dc4994af595ea 0xe9c5874e47922a 0x3956011842e9c97 0x2d82732c4592121) (w 0xbc41be452b8a56 0x31ee12c8c7b16c3 0x1c841ca81071b85 0x3a2e19b860b0a4a)))) (q (q (q (w 0xb2c748c10706c1 0x96415382270c42 0x3a2c00a83370c16 0xcdc06f83789d43) (w 0xb2c1b04eb19d42 0x5a165c2270c42 0x2c52773cb930e7a 0x11843908ee71c9e)) (q (w 0x1b4463d814501d6 0x136c75882cb054e 0x3a2c750863d0c76 0xcdc305800f002a) (w 0x25a4655896e81d7 0x25d400946d1804a 0xe6439085231dba 0x18dc230806306fa))) (q (q (w 0x369c34d82a7066e 0xe6636386d10c16 0x118612e822b13c9 0x18de3118c010849) (w 0x18dc379872508c1 0x3ac1cc863d04ba 0x37b430f86d10c16 0xe6431e825d0c6e)) (q (w 0xe6636880eb0c16 0x974213822b0c6d 0x3ac305863b0c72 0x9b444344618da2) (w 0x221e31b822b0d37 0x89c165852f0c45 0x31dc3b783f30e42 0x18f40318c7b06fa))))))))) (q (q (q (q (q (q (q (q (w 0xcdc305888704ba 0xb2e23086d101d6 0x14be379872513c9 0x399485784370c3e) (w 0x182c23082cb0732 0x14bc31c42cb81d6 0x8ac6f684270c3e 0x182c0758637110e)) (q (w 0x1bcc392896c81d7 0x944b48ca30c76 0x3ae30580eb03fa 0x3ac0fec45f2121) (w 0x25a2075c60b0596 0xcdc7e34025804a 0x2d82165c0eb0c6a 0xcdc153846704b2))) (q (q (w 0xb2c0758643004a 0x41c19b839b17c2 0x1d821ccc1410c16 0x89c7db439b8b42) (w 0x2f4c1138bc688c3 0x941788467a1c2 0x182c12e86410c86 0xcdc68b80eb0596)) (q (w 0x1b3c33880128597 0x1a6c08d83f88a5f 0xe6407586430596 0xb2e113909481d7) (w 0x2b621cccedd0c3d 0xfe634d825d00c6 0x12fc25c84b315e9 0x164c64f44b3897a)))) (q (q (q (w 0x12f629185370a66 0x3b741cc8f3915dd 0x124231ac6450c16 0x11fa31bc1010222) (w 0x91a31dc4310a02 0x177a31ec44d0fea 0x2ef22efc489091a 0x1de2321cb4902a6)) (q (w 0x19c639687071e3e 0x1b4652f82e11cb1 0x1bce2c5859712f9 0x3623b7c1770385) (w 0x46ec01247f5979a 0x25be655802492d3 0x43324bac77f23b5 0xae46804b158f12))) (q (q (w 0x2d8662580248573 0x5f2625c1fb1add 0x1ef465d417d8682 0x78e0f18d1a8f7b) (w 0x3c2263bc597221d 0x7c44844c7b8cbe 0xee61f083b89213 0x26b2651c7852189)) (q (w 0x148c5ec49ad8bae 0x119e1f2846697b3 0x23ca655c1dd2341 0x4ec77848f38f2a) (w 0xf4e19e83d29977 0x27b24d5c5d71355 0x14431e49ed89a6 0x19d633a86c08c7b))))) (q (q (q (q (w 0x35da135c32b04d5 0x1e7c81646c198f6 0x126e24d866c98f7 0x2f32221c1130885) (w 0x3cc89e466d83d6 0x34060948ff8979b 0x437268dc4a11fc9 0x107419a4d6f89ae)) (q (w 0x35de249907e866b 0x2672644c8a51911 0x3434d499d8866 0xaae15586129b4f) (w 0x309a6f6d0e106e9 0xeb45564e658e5e 0x1e060518780955b 0x22a4011801f1b7d))) (q (q (w 0x8fc8228b8d04e6 0x7e10586070656 0x3d9a454c5c71e59 0xa646494e8b820a) (w 0x405c31142998b92 0x457a649c2230882 0x170c1524ea1863e 0x35a66b4881e854b)) (q (w 0x70a6e5c5ab1b95 0x1acc1c14eb181ce 0x3e41354ee7847e 0x1ff44128b33096a) (w 0xdbc135c8291136 0x351608f8d449de3 0x2e3c4b2804108ed 0x2596712865b066e)))) (q (q (q (w 0x15d2779c59b1dd5 0x3b322bac1790b1e 0x40a22c7c5230b16 0x18ac5754ef581e6) (w 0x30f619f8c3c9dfb 0x1f3c3ec88851099 0x9c41808074909b 0x16cc734407584e6)) (q (w 0x5e44d342718252 0x81c16149a78e82 0x1d042ea8774840f 0x39a610487b08587) (w 0x59c0b68e792161 0x10cc873861e9cf3 0x1ec45e491909e07 0x3a1a07ec0fd177a))) (q (q (w 0x31f465084430e3e 0x148c2c58aba8887 0x39e60898e789577 0x44c5d280331f9d) (w 0x39e60ee8e78974b 0xd7c1d082031d45 0x58a743c68506ba 0x15a2438c15d10e2)) (q (w 0x16c42d684871a4e 0x12fc3574569a0b2 0x16cc36846af859a 0x2d9e0f78b669d47) (w 0x37443888451ca9 0x376206ec1531b82 0x18ba784c8091086 0x349a317c6b70476)))))) (q (q (q (q (q (w 0x14ea78bc6851c02 0x95c153443f887e 0x51c870837d018a 0xc4618e83109e3f) (w 0x2db218ec0311875 0x3c9e38d8f9d0066 0x3cc62d6851b15c5 0x2df2770c5831dc1)) (q (w 0x1d2a79cc61f0976 0x128e2bf85eb0946 0x334279ec525190d 0x350a668c3250a1e) (w 0x137450d4d438926 0x330e6618bd29437 0x1e6c2098f23082d 0x1ea45d58d9e9e47))) (q (q (w 0x2dba3d4c3210786 0x2f4c1064bab8e5e 0x3d3e2858fa29e9b 0x2f121e1c3c30419) (w 0x7847644bc5894a 0x41c6fb4ec9a27e 0x3d5e35990fc9bef 0x398c5288ced09de)) (q (w 0x28840e685b313fe 0x250c73c89251b2a 0x105a7b3c9031c56 0x29645698cd30362) (w 0xcc7648f6712e2 0x28ec6fb835f227e 0x335412b82ed05ca 0x263c14b83e5195a)))) (q (q (q (w 0x2942172ca55066e 0x28bc4ff8e6319ea 0xf542338a3b0b66 0x22fc679825d14b2) (w 0x8dc1728afb1bee 0x29546ca8a2112e2 0xb964e283371f8e 0x37dc1af80411875)) (q (w 0x284419b814d1b9e 0x2e5c79a8df685db 0x284429082ed06f2 0xb964e2833705ca) (w 0x1052015c02b0e71 0x1dd2176c3bf0632 0x9c452c49718e82 0x398c73f8a3b14a2))) (q (q (w 0x24944c789ff18fa 0x29546ca8a211cf2 0x31b44ff42e585ca 0x288417280a515f7) (w 0x263c4928a551b2a 0x19b486d42e59cf2 0x4d488c4cd398ce 0x148c1c880ec99ab)) (q (w 0x2cc6f782a710d6 0x25740de80bb0172 0x2f641ca82a68723 0x2ec0dc80b91bde) (w 0x6e605180a112ba 0xe565bc814710d5 0x347c17a82370cf5 0x2f664ae8c67076e))))) (q (q (q (q (w 0x128c28d82b5161d 0x1cbc5cf8e7d0e9a 0x28bc11b832b0696 0x347c16882f5041a) (w 0x319c1e083c9076e 0xe844ea895d144e 0x2f6443c8817119a 0xede4318594856b)) (q (w 0x165628285dd1bdd 0x37bc26184df0569 0xedc47085350a46 0x335448c811f033e) (w 0x28c42d583951372 0xe440dc81c30b2a 0x754050809f0336 0x37ba0cfc0a3032e))) (q (q (w 0x394215ac5c30b9a 0x28540cf8a050292 0xe440dc81c3056a 0x27c05180a103aa) (w 0x37ba0cfc1970336 0x67a0dcc5d90ba6 0x67e050895d1562 0x28921c8c5931845)) (q (w 0x261412f82710c82 0x26e4192831f1456 0xa845028a15081e 0x261212fc919073e) (w 0xc7c5128a2b04e2 0x18406b8641064a 0x24644dc825f00aa 0xe7c0de8cd5072a)))) (q (q (q (w 0x281450a81d502ee 0x13ac4518b9e84bf 0x834515832b1c22 0x17ac516835d0f36) (w 0x2434466887907ae 0x28bc48c872f0cf6 0x169408f8cd501d2 0x30244dc81bd0aee)) (q (w 0x15c4358b7902ea 0x105406b82f5046e 0x97c1538d1f05a2 0x13645188a15140a) (w 0xad40dc84df09a6 0x275451385ab0b2a 0x37bc05d84c3013e 0x28c0ea819f0722))) (q (q (w 0x3a64ae80a11562 0x1540308d6f01ad 0x71468f817510d6 0x2ac4074876f0386) (w 0x25741c88def0176 0x27c05180a103aa 0x67c20740e9833e 0x194412d425f83aa)) (q (w 0x9c451689f3144a 0xc7c1cf8a2b130a 0x26e412f8d1f064a 0x18c5188a15140a) (w 0x165415a81b9072a 0x7544ae81c3037a 0x24640c9819f0146 0x41443580b3021a))))))) (q (q (q (q (q (q (w 0x2574558809f01d2 0x3a2463340e98142 0x319a0c9c1d5032e 0x2ac43b7419f87d6) (w 0x35520dccd1f0632 0x389c34d425b8bae 0xad68898c4e84bf 0x13a1cac13d1c4d)) (q (w 0x27ea027c5b320f6 0x3ec5ca43b79ba2 0x10440f483d5127e 0x12541d082f70832) (w 0x262c51b823f003e 0x3c3c56d86511456 0x126207dce630e56 0x3f6417b82af0d1e))) (q (q (w 0x125411f8fe3003e 0x28da20cc72f0656 0x24fc0f4841918fa 0x54420d820b16de) (w 0x1e7450e832b147e 0x3ec3c88a510e5e 0x99224cce631382 0x1eec1a88203026a)) (q (w 0xcac1d68b5f11b2 0x43449f41359382 0x2b044a680ef026a 0x262c33391c118fa) (w 0x1e7450e81510932 0x1d5c07d879114a2 0x398c4e081dd1cfe 0x20474c40fb876e)))) (q (q (q (w 0xcac7a58166826b 0x12666368a2a84cb 0x3ee1db8e6301f6 0x4d4097c12f0d35) (w 0x4d609a83b68b2b 0x1a6c07f859502cd 0x3ec1068e6f026a 0x3ee0ee83b71cc6)) (q (w 0x3fe23b8de308c9 0x326c34d833f2171 0xedc0ee8fa11cc6 0x30d40b6413581f6) (w 0x4d4098869b011a 0xedc0ee8fa11cc6 0x51c34d40fb81f6 0x1ce209ac1070236))) (q (q (w 0x259427385ef0b5e 0x3b4c86a84450d1e 0x223444086311492 0x234c46b8b45153e) (w 0x7342c1874f119a 0xf046f6893f046e 0x2f84101801b0742 0x4d45c78ead1b86)) (q (w 0x28ac51b86071f92 0x196c32886670e5e 0x28fc4ef8921143a 0x294c528802513f6) (w 0x39246e88c530e52 0x4d619b80fb1cfe 0x1e6c6868ab11e45 0xedc7318952876f))))) (q (q (q (q (w 0x31b4052898a876f 0xd722f7c53d160e 0x24fc08c83c122d6 0x21e46cc88ff20d6) (w 0x9411f867b0f9e 0x1a3e315867c8ca3 0x2b1c43c8a6f0cf6 0x24fc0e6858320d6)) (q (w 0xf54328898b14ba 0x4a43978025121a 0x28dc2f78a0d0b66 0x294473f8a5318fa) (w 0x314c50e45ef9c92 0x24844e085ef0ca3 0x83409a83b713f6 0x3f7476543b781f6))) (q (q (w 0x9ac1b7811f0bb6 0xc123abc32b047e 0x302434d430580e6 0x390c59b8fb31dbe) (w 0x23645af893f0a42 0x374c404476f8f76 0x2a7c7518e1111fa 0x1cbc2d984a3102e)) (q (w 0x1eec46c881f1102 0x31b434880e890d7 0x2c3c1d5866d0e9a 0x85c43585770af2) (w 0x103c68f837f18fa 0x25443b584a307aa 0x1dbc50685b31d46 0x1cbc4ef8a3f004a)))) (q (q (q (w 0x24fc4408817153e 0x294c3dd88d916be 0x1c9c3c88a510f0a 0x262c6a988ff13f6) (w 0x3ec4908c53143a 0x3a640f87d7076e 0x38ec29a856f0385 0x140c27b819b032e)) (q (w 0x1f405a80d7019e 0x15dc7758e8b0d36 0x319c20584030e9e 0x1cbc01280e90742) (w 0x1eec46c8b5f127e 0x1e44528878514a6 0x354c47f89fb0e4e 0x24846298a1d1316))) (q (q (w 0x207c3eb83b701f6 0x147c5e28dc0816b 0x2314515820b07a2 0x3cc63e8b63146e) (w 0x3a652889fb01de 0x65e08b81050d35 0x2d7c49f80e90169 0x1eec3fe888f11b2)) (q (w 0x1e14529872f103a 0x1c9c4c5879114a2 0x3ec4908c53143a 0x3a2c24b40b5876e) (w 0xf4c72787451dd6 0x1a6c08b8fee8337 0x148470a819b182e 0x31f4636860d004a)))))) (q (q (q (q (q (w 0x85e08b8aa48337 0x20240e8884b0905 0x17b42518e11161e 0x220446a8ea311fa) (w 0x2224448888f153e 0x3ecc21684c307a2 0x28fc29a85370aee 0x120e2d9872f13be)) (q (w 0x14cc445842d07a1 0xf4c5498e4f10c2 0x12d419487211a8a 0x183451b848301de) (w 0x28ac1058a4118fa 0x2484528898b18da 0x66c50685b301f6 0xcd21e9ca5313f6))) (q (q (w 0x3a8c348815f00e2 0xf4430980e90946 0x215443c88e50a3e 0x1f643ff888b14ee) (w 0x21a44308a6f10ce 0x1c7c28c8d450a8a 0x66c50685b307a6 0x31b4515820b0c0e)) (q (w 0x262c528872f147e 0x31f451b80fb1242 0x1262074ca5313f6 0x28fc07489c10832) (w 0x262c5288a5313be 0x28dc3c28791016a 0x314c50e872718fa 0x2832074c9fb076e)))) (q (q (q (w 0x2b9419489c11a8e 0xeb42c18b591e92 0xcd639780f7039a 0x2d419a80e9127d) (w 0x1e145298a1d1242 0x314c393879114a2 0x27ec58383b701f6 0x3a611f8ef0816b)) (q (w 0xabc33f836b0609 0x9ac00f82730ce6 0x82c7f18495208a 0x1d2a135c23f0656) (w 0x374405a43059042 0x231c40d8e10816b 0xdae2f78920866b 0x2d41b581e51439))) (q (q (w 0xdae07d8dd113f6 0x37441b581351381 0x16cc41d90c0826b 0x392473f8a5114a6) (w 0x8346e880b50392 0x2d66e88651026a 0x24fc1b5ccf918b1 0x287473f819b14a6)) (q (w 0x29444c5820b18a6 0x2c1c6368a2b1c92 0x24844fd80b5141a 0x4d410680fb1ba2) (w 0x3a619580e88337 0x28dc3ab826b14a5 0x28346368a2b18fa 0x2704583898b016a))))) (q (q (q (q (w 0x248409a820d0336 0x2d607d8dd113f6 0x15d209ac15504e5 0x50c5b4419b8b86) (w 0xedc10b869a876f 0xb8a1dbc5211a52 0xb6c35f8243179e 0x5ec58b42db87b2)) (q (w 0x3c820bdc7410ba2 0x2d452742e383da 0x1d245f6853a87a7 0x165c16f44838aee) (w 0x12660a18aa285bf 0x44722b7c45308e9 0x174c0e2457581e2 0x28427b8ab10026))) (q (q (w 0x1e0472080cf01ae 0x33e0a4807d0166 0x170e0e084e10379 0x11da2f7c32f201d) (w 0x1a6a032c06500ae 0x1a6a390c14d028a 0x113c7ba47458262 0xc6e18d8dd48eaf)) (q (w 0x1dbe02b805506f5 0x832425cdcd0419 0x313467e486b9c56 0x231e41983da9147) (w 0xc3c6cf8c67196d 0x1bf4214430f83ae 0x24924a6c5351a92 0xc424849539cf2)))) (q (q (q (w 0x231e40088c692bb 0x1b6e3cd87850db5 0x1914305911b15dd 0x18c0e24965845a) (w 0x218c7f3834a93bf 0x254447388e10f76 0x110425d8eae947f 0x191430587031716)) (q (w 0x216642c85ec94a7 0x288252eca9f12a1 0x17044b84a219b2a 0x2a4e5d7854892e3) (w 0x2a965cc8c0904d9 0x120a56dc7852209 0x222c67d8fff01de 0x30b458744838416))) (q (q (w 0x3bac745826c95df 0x2ebe45786809717 0x26ae367845b1355 0x2f1639885ad14f9) (w 0x25425e7cc7d1365 0x2ccc3c94bd99606 0x15dc59447938416 0xf9465647938f26)) (q (w 0x97e390825e9653 0x2f863d888810ad1 0x15a25f6c7b10ad1 0x306c2a94c2390e2) (w 0x351c1f3837b0e3e 0x83260dcbcf0296 0x2ca45e94c35814a 0x27ca5e9c33717be)))))))) (q (q (q (q (q (q (q (w 0x39c8cf4bdf9942 0x6945cc80a104da 0x185a073c1eb0356 0x29ec4698dd9111a) (w 0x1140738577184e 0x3bc07c80f3177a 0x297a073c83d0d0a 0x20dc7ff88df07b6)) (q (w 0x1a143978c2d052a 0x272c1d583a50b66 0x1cbc616880501ce 0x26543c28a010b66) (w 0xeb447a893103d6 0x1fec1d083ab074a 0xe44ff86851396 0x82c4fb89c913de))) (q (q (w 0x2f3c012815117be 0x39e1a28c1b07a6 0x2f2c5f18cef1415 0x7a48a7816d010a) (w 0x7bc60e4295923e 0x14dc38f90b89417 0xeb42c18c99085a 0x1a1410582951262)) (q (w 0x27fc73f8a010e5e 0x97466c42959c92 0x453c498826d170a 0xa54088810d0202) (w 0x39fc4ff8a010b66 0x27cc4f789131c92 0x4c4042826c852b 0x79c0b3816d1d4a)))) (q (q (q (w 0xf9c85e41e7821a 0x306c0738294970b 0x39e1e98ca1179e 0x39a14ac1cf1075) (w 0x359429d40e798fa 0x39c63e897e97bf 0x9745c240e79e7e 0x3ab4083826d1837)) (q (w 0x83419b802517a6 0x2f3c79f8ca101ce 0x31f44f840e787a6 0x39e05380e718a6) (w 0x19d25e7cc391dbd 0x1e74882467585c2 0x307619d8e9097a7 0x3266195820b1b7d))) (q (q (w 0x144a656c0731b05 0x3c3430b45138b5a 0x32de195820b096a 0x335622d85d91e55) (w 0x1a144458a7717a1 0x1a141d6875097a3 0x83408c8e348ea3 0xdbc8a0834c99b3)) (q (w 0x4a4415881f2062 0x30e421f4cf58656 0x2b6c3e0443f801a 0x4be097816695b7) (w 0x33e62bc8731170d 0x11ec31f84ad08f9 0x308408b826c895b 0x176c5394d0d9e2a))))) (q (q (q (q (w 0x35561ce90629a8b 0x1a41b690b7206d 0x43448f816d023e 0x24d485a88250ff2) (w 0x272c1d083ad0906 0xdb634289830656 0x110c0898ba51df1 0x245c50a836d041a)) (q (w 0x192c322865118a6 0x361479f80e70e52 0x192e3678eee86db 0xd944d783ab1949) (w 0x4e46d8434b8696 0x27fa367c45b0ca3 0x35967248ca598fa 0x24c408689290121))) (q (q (w 0x272c2418bab115e 0x35be4bf832b0416 0x2c042218ba502d9 0x39c0ee8d6f041a) (w 0x2f044f980b506da 0x1f0465080a71e7e 0xdb66b28c7d1cfe 0x4641ae871f1595)) (q (w 0x123431a44438782 0x1974765452f8a5e 0x197614b89648c6b 0xdb61b68c7d1225) (w 0x46c2580c5231a6d 0xb044df4d3788a2 0x1ece3d9820c937f 0x76c74d810f025d)))) (q (q (q (w 0x44e089820c821f 0x70a0edca531a89 0x6821fec0b907fa 0x5d41fe8b190796) (w 0x3ebc8d141038206 0x3dda0d0c4ff09e6 0x18425643cb801a 0x1bf47e743fd80aa)) (q (w 0x24c2256cd7b0236 0x1bf62d98bc11cbe 0x2f061b9871f1d59 0x35c06882bf015d) (w 0xafe0098da6815f 0x27c41b6872f0df9 0x32847248f3f05ca 0x110c73f87c1014e))) (q (q (w 0x314c4f842e58e52 0x110c052897e8887 0x3cfc1b68ca105ca 0x29663e820d18a6) (w 0x1c4a15fc017057d 0x2fca172c611111e 0x2c3a22dc45b17f6 0x3c7447f46118afa)) (q (w 0x1c4e08c820c8dfb 0x3b521e5c0130795 0x410a47fc5ad0af6 0x159c15f4bf38d72) (w 0x35168c184b49943 0x35962c885a1057d 0x368a6b7c8211cc9 0x13fc15f4d7b94ee)))))) (q (q (q (q (q (w 0x3e40388d4489ff 0x23b424f86f09a8b 0x1eec1a5836e893f 0x2d621a5c32b105a) (w 0x7400287df071a 0x236c0c68121024a 0x1f5c3dc816302ba 0x2ab41d68583103e)) (q (w 0x39c1958365135e 0xdb40e680a501ee 0x165c76e8bb68243 0x2da45f48e5d0b16) (w 0x1e640128c7d1e56 0x4962e48521187e 0x15f45dbc6b91f51 0x1dac3b3839d0d16))) (q (q (w 0x1f04397874d0e9e 0xd944d785ab0b9e 0x4945068a09153e 0x2ab440b87bb11b2) (w 0xeb41b680e70656 0x3ae23b5c799014a 0x368c5028da78f3a 0x1eec46c8125141a)) (q (w 0xdb4073832b155a 0x36c63cc80a5075a 0x15dc47b81f30bfd 0x407c50287511ffa) (w 0x1e0c32986451302 0x1dac6d887c11e52 0x1ff43cc8125141a 0x1eec46c881d111e)))) (q (q (q (w 0x39c052832b155a 0x15dc761412586da 0x1a143a98deb085a 0x236440e888f075a) (w 0x39245108aad0f76 0xdb407380a50656 0x194c0ed8a148ca7 0x25647248d5d143a)) (q (w 0x29cc2e9839883b7 0x182c3228a530d06 0x1b7c3298a150e9a 0x25643dd88d9075a) (w 0x76c3e08cd50e5e 0xcac7248a21155a 0x76e1b680a501ce 0x280c0ed80a71439))) (q (q (w 0x4967248a21024a 0x49472481211949 0x148466a8bce824b 0x1a6c082893083b7) (w 0x148463e83731c66 0x194c0ed89308ca7 0x1b6a0edc0a718fa 0x3ae4529845b0cba)) (q (w 0xd9430586451d6e 0x3924052834501ce 0x29e0ed8f3f014e 0x354c0edc7d32291) (w 0x29e09280a688b7 0x3d22092cfff1e31 0x27ba329c74d1036 0x2022053cc7d014e))))) (q (q (q (q (w 0x418437486f105ae 0x2ccc53b88b31292 0xb5e34288251052 0x33ec3eb857f01b9) (w 0x224c412882b11da 0x2dcc55a834b06de 0xcac1b289af1a8a 0x40c206ec20b0252)) (q (w 0x209445786f11b56 0x1e74301848309ce 0x3744f881e50b36 0xeb41d583a51262) (w 0x3cfc4bf89cb0742 0x39c052868513ee 0x3760538c7d06da 0x315487c84db0a5d))) (q (q (w 0x259414d8343052e 0x2941a28e49000e 0x31f4322896b001e 0xd9430580a70a7a) (w 0x7ac6cb429781ce 0x20ac3eb8bc311ea 0xa5c11b805d06de 0x1c65c8965137e)) (q (w 0x48475b893112d6 0xd941338da713e2 0x3924052832b068a 0xdb405381290a7a) (w 0x191430586df01ce 0x48606e8c7d13e6 0x40642f8839d20c9 0xf641eb88cd10f2)))) (q (q (q (w 0x1cbc86985b31312 0x2f4c4f88ed715b6 0x27cc322812112fe 0x2941b289af13ee) (w 0xdb4053812918fa 0x194a06ec0dd01ce 0x2ad2090c0f7075a 0x21842d5836f0256)) (q (w 0x1e7424182e3104a 0xe941d58365135e 0xcac05381291a8a 0xd0e1b680a501ce) (w 0x2ad46d485b30255 0x2184818836f0472 0xcac1b289af104a 0x1c346ed42398252))) (q (q (w 0x184c07985e52252 0x222c7ff8cfb11da 0x35141a189f10472 0x29c4fb81290656) (w 0xeac10580e706da 0x2941d68931074a 0x37434289cb18fa 0x39046cb4239814a)) (q (w 0x32e4059806112ca 0x23d44b58297000e 0x7340e88eb71262 0x182c3228da713e2) (w 0xd94133823913e6 0xdb407380a5068a 0x29c29e8c7d1c92 0x3740e486df004a))))))) (q (q (q (w 0x29479f897e814b 0x31f472489ff18fa 0x43cc3a640a5816a 0xf5456b40a78756) (w 0x39e5508da281bb 0x84c7844239a0d2 0x3b3c7608ddd20c2 0x222c35986851da6)) (q (w 0x237c53b872f073a 0x3a144f94297a0d2 0x27ec6ca879d1fa2 0x280405289f51e16) (w 0x3a2a0ffc1ff1cd6 0x1a2c7d443438b36 0x233427588c28697 0x1acc3428c271556))) (q (q (w 0x123a1b6c72f0c0e 0xdb42bf85e3160a 0x1cbc30390691492 0x11fa1b6c6b30d0a) (w 0x237c273888b192e 0x1a1439790691d82 0x164401f8534891f 0xc44267403f8e7a)) (q (w 0x14be1e0820c8623 0x180e106832b16b1 0x14ca322ce49131d 0x12348e7465d9dba) (w 0x2942e08d428db7 0x1dae5ce90688ea3 0x1ba437886b70605 0xf33)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15717659148632993046855689),(2,1805979735667294212),(4,8523427206779433664659),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,10939588632),(15,38387195256940211869229097),(18,1966243),(20,1333088032240345093),(21,32039854985043497856811029),(23,515044718053547161499015979150),(27,66800826099900788803485832),(28,76473081297118850762317849),(29,16980385975),(31,76472749431397802812129414),(35,15348082927576656674823),(36,1139537711398584407),(38,98967322140813),(39,520008283728189314039484319294952101789772),(45,8191210140627507470471),(50,936859236566360199),(53,10330320810210796642311),(58,6003873029522664707172846482276356),(72,87971199090704),(77,8376949633909195151582347344945156),(82,2040039),(83,114859316620756203868667949),(84,614084758006532751171349880980),(87,515044717463179285298995593348),(90,2039920),(98,510088727061914898414886371472),(103,64987179125075060481728647),(106,7674638256168252833927),(110,57729417890313586323169300),(115,14130777986341253455932),(116,31133566345106709893292054),(117,127008962437301),(125,16711360624),(126,32154296157679423409373186054131757113508085415940),(127,343042845704991772902972002038506849370246),(129,631416522096983577911708770449),(132,9371707185752945401982),(133,99517748977817),(135,1080963426640101521),(137,10268876852),(144,37783433354930146722947097),(146,2292179710788456884853995089330193),(149,1540282755446136851),(150,11437373169107428777991),(151,8855157815443536789636),(154,89462023455653181838778389),(169,10330568516987066195975),(189,5172559208745083154613084496306308),(190,118210050556051),(201,57430950030624209373372557),(203,131951932645510),(205,1126023616599310493),(206,1035950524204638342),(207,105016045355165),(208,68010121084113462272213138),(212,8228238752157111845004),(214,1139547608681324701),(215,7674638251220450508936),(217,118209782161543),(219,8228238735114278961292),(220,67101913865685123478986894),(233,5172564160201938812955371760664718),(237,10367579129515149041681),(239,139103322169497),(241,1013423728363749521),(243,824245053740425329),(250,421967749017621098016838501415330152333316),(251,32644723813277031559536645),(252,115457101809203891151839319),(254,8560329705974398378119),(255,16711950505),(256,77077507516134644034109574),(259,32644797613767974040477737),(262,1474612),(266,10773132750418941878276),(267,115462211084421),(278,810742502202318980),(279,17047003262),(280,1026915284316102788),(281,1143998427991965822),(282,1026919682631049348),(284,38388006967746293205286972),(291,10847144917140509089798),(292,139103120875677),(301,1148554259388358860),(303,72544072541029185182908548),(304,1035927981531660455),(305,1035923583082487942),(306,93093191757563243895644213),(308,38388006967746293205286953),(309,314470623701919972427928248345),(310,80273342496881),(312,314470925933356879279032705049),(314,10920688686960707051525),(319,824254400864469142),(330,38388006895683748143276049),(331,2576175538829649066693219569819701),(332,1153045214095057056),(334,9408924972660920082594),(335,38388006967746293205008432),(337,34156213174254881670201392),(338,140752589643936),(339,102266259734690),(340,70126147051756743531069572),(341,13134568224772871036973),(344,37480611401557445557133340),(346,115465624213973144219402310),(347,21103705478202829551900480125868154935),(348,1207024624592855044),(350,9408970012502665863330),(351,131956026753228),(353,140754602909886),(356,7674764372902751207569),(357,9335083949869669720237),(359,18740379517029239962648584),(363,1000349550337257283003001471029),(365,1052357243690982082456530075695),(367,123708817088660),(369,140752589668509),(370,36876222449883555029352498),(371,9445872497403912011936),(374,9445588749185904279697),(375,76775645027646455489872070),(377,1139547059932176480),(386,309521886043794948979329105940),(388,837766848812695697),(391,8892321532763677368468),(392,596749969941091719748711989381),(397,9445818460806594502829),(398,118210654445701),(403,76471531784136808924979350),(409,1396163716931960851),(410,37783433282871452972195881),(417,15100780691),(419,107598382906348208862437427),(421,172884213875453066930966378404622432133164),(427,619039238984782303666764161189),(428,7637744766371566289032),(437,38388006895661207014055961),(438,63473212974268562580223480348157853762),(441,1026936177184374916),(449,38387896273771049448300582),(451,1720444882952527919),(453,945882304302671851153596530734),(454,155039394127890),(455,9408979020803647176866),(456,986391683225854100),(457,14508622630536774728990728),(458,1040449725516685447),(459,981889732597473426),(460,8707908163813708087502),(461,1139548160517578940),(462,14020088513050473570349),(463,1022421581635739802),(472,314468808837270880602240155676),(475,1080985970789654685),(476,139100771729555),(478,626473226191728011716364353693),(481,16980090932),(483,139101040255138),(485,981900731069595794),(487,1139542662422372509),(488,13134545706772720951337),(489,1966192),(495,1126003273486491802),(497,140200551743650),(505,1148522920622260386),(506,9445881516149313994914),(507,1040432131183337622),(508,77077876478028918083960964),(510,70126220915305778919956615),(511,105015642857649),(512,1148541614937571481),(516,123157450399897),(524,217801818859397377034395934570140639076393),(525,548888),(527,17614360255194815450199064448174727207),(528,16712081637),(529,126045163959114853190877234),(530,887298196832829572),(531,896305396087570564),(532,950348591616016516),(533,124804368744580),(535,178125984538628),(538,9408924972109419585698),(543,981897979001733253),(545,16711745632),(549,108210888628097960200814670),(550,1468229558850871302),(557,34155733486817281222803473),(558,122060220784775),(560,8449626711987857039533),(561,1035941177416278150),(562,1035945575865442438),(563,1031429330310701218),(568,11437445226701668032534),(572,70126220870269782511984775),(577,126035128867287808038314025),(578,1153061704957354160),(579,15053020595190753755202),(581,923326993851793540),(583,4706016721051144164130468653736030),(584,932334193106534532),(586,38387195256937462955900969),(587,986377388634980484),(588,1013428127551529107),(589,557138912068617926376648736870),(591,7464808181607925262507409217552425),(593,114860939934234693262360653),(595,11363649242107861958661),(598,14765432965),(601,8449626711986783191181),(602,11363649242107862130708),(603,479136350120297425260026517543042636890116),(606,986396082614501511),(610,1657386792527716423),(611,13577312605488510918735),(612,108211847827261846859669536),(614,2251609936497299083896645445173292),(615,7674638256168252850309),(632,1603336998922854436),(636,9445818456958974943392),(637,1013430876330262673),(638,125357748822163),(639,8855450585157538005193),(642,17114554525),(643,1062975419631083684),(644,72845344589573134576918664),(648,1153054010859307153),(649,1540284404982276118),(650,37782510923150869070585881),(654,1540282755445891091),(655,10920936384940078211079),(659,140202431144134),(660,7932987261437885997188),(661,1017935026518900883),(663,12684861492),(675,1540298698364862486),(678,127008492937417),(683,999917328870719671),(689,1878030185027371028),(690,126035128804232467466305562),(692,8276094665860639745236720230613024),(695,8560226112736668975239),(696,1017936126030790834),(697,108210298300759652438523911),(698,144295842390971137499199812168315419279364),(708,307041169708493860410606764060),(710,1261025489527685125),(711,125909182669001),(714,8855342466876885360772),(718,463918594066161671),(719,1540300897656692758),(723,9335083938325132976273),(733,17614218290707897049534109230584750124),(734,1117025213370474697),(737,932349587209011350),(751,1144037465621446861),(759,15385134050510213914643),(764,940937797626638517488289628182),(765,1153060609002799277),(769,54406274118169224794054681),(772,138554573168781),(774,15436906723),(776,20771337599837721755952508793843449885),(779,13134644792563807584292),(781,9445588753034866213039),(791,13208377720165357707305),(794,77380661416332224810467488),(795,932334193576419462),(797,1085495067304075400),(798,3763487110844574400551),(801,8052809885368284702762095335383058),(802,136900472963112),(805,9445881510652964102334),(808,118211393142937),(809,37783433354932895636430868),(811,616566985794377865346520776836),(814,1031445275578351822),(816,1085494519158989007),(822,8117364618637226418316),(824,108208269694890482143649862),(826,33854018585804027585839148),(828,7181353014),(829,15237433991081509568537),(830,103367843486942513972305945),(831,11437553313092724973609),(832,13577366650333441073200),(839,6936898554770341732061924385153049),(841,37480832969660160073408558),(842,307042076661112988414421516332),(845,131951194325124),(846,140204713058509),(852,1135039063399366828),(853,1080994217999302828),(854,1135039063399170220),(855,138554371768461),(864,76473118411317472434397337),(865,13503584176538181550119),(869,1148557009375387855),(871,127008023109785),(872,1720444885033271343),(874,140204511453359),(875,1144046262788341934),(876,1080995317645164718),(877,9445872508401713119451),(878,596758434119235748101247860910),(881,1008890439170834528),(882,66498484090639526938181777),(889,136354543149262),(894,8855337954478413062225),(897,1044961022799741061),(898,118209782268051),(905,10537312308),(912,1080982120351064196),(924,32039854985043497856811012),(930,8855261398235167637636),(936,9445881520549575532763),(938,343044507402265591544174252189366915236005),(939,123709488226505),(941,8301971678658546483336),(949,314474553079777631738687881296),(950,115460348697398782632910958),(951,104465886683271),(960,7564070381717485133959),(967,11364311342172256772116),(969,15385147562956551528489),(972,7464679435843839591967667626770448),(977,1751936540138848260),(978,8191210140627708854419),(979,1769950938648330244),(980,1139543209024037026),(981,1720444882952634419),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(985,84672462872628),(986,15385147558008749203476),(987,14429618245),(988,3514653),(989,3547445),(990,1139547607070408852),(991,262460819671553603842240454660),(993,3252489),(995,3350797),(996,3481873),(997,3547409),(998,7785431311701242953865),(1001,2892057),(1003,3514649),(1004,3547417),(1005,3219739),(1006,1274554979637575684),(1008,3350811),(1009,3416349),(1010,14698602646),(1011,3547421),(1013,3800421137435417001991),(1014,968378385771577497),(1015,3350821),(1016,139104865558624),(1017,3252519),(1018,544756487405653023816368095368),(1021,34156139337704901708029969),(1022,3481897),(1023,3547433),(1024,1769972931565568044),(1025,14352044320389790793794),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1030,14794766178158820032578),(1031,4612235513113841639501),(1034,15089657353967874932752),(1036,18135842874288826065534996),(1037,3121461),(1040,14056905428455328612372),(1041,16624574865262901811396616),(1043,3137847),(1046,3547447),(1047,12282257558),(1053,38388006895683748143300637),(1054,3252549),(1056,3252551),(1057,3318085),(1060,3318087),(1061,9408924967160140546100),(1062,10367642179909597126688),(1063,14942340130748496445506),(1064,124826092304153396034289690),(1065,14610298737421724516418),(1066,1878068121400131634),(1067,1896082519909613618),(1068,309514329740872973494287368224),(1069,8892371093253386739848),(1070,756685010740740136),(1071,15237582613719651172374),(1073,3449175),(1075,3514711),(1077,12282208308),(1078,109960961769604),(1079,262472305979671133941301526556),(1080,1012719580152844817852717539348),(1082,1153045213423935648),(1083,14093884498193834295375),(1086,104465887043734),(1088,3514721),(1089,1143994578694602878),(1091,594281345004146879235148103814),(1093,3416421),(1094,3449189),(1095,3481957),(1098,33249260523574189116170278),(1100,3449191),(1101,3481959),(1105,626470505333731004570659856520),(1106,210015244607582),(1108,1148541614467727495),(1109,1153054008510218385),(1112,136353871487108),(1113,3481969),(1114,115462211051653),(1115,1661881595122647120),(1117,124826092322162295106363431),(1118,1035908187637710950),(1119,140200014946439),(1120,1008886589873487968),(1122,76171514195260163705348244),(1123,3910993502292410744876),(1124,1153060609002791112),(1125,38388006895683750760792096),(1127,1715933587817988144),(1128,107605761626495690282967060),(1133,703187724824897537175839735820),(1134,1031448572636463213),(1141,10804756496),(1142,13134568224770857803817),(1144,57126431012789236640964640),(1145,139104395477149),(1150,12987079838376689066064),(1151,3579078225696647258134),(1154,215419702752330945951726510088),(1156,1148541614467711129),(1158,38388006882169101574660118),(1159,1639378441399312433),(1160,9335065921724982919302),(1167,10537345174),(1172,13577312604388260651025),(1174,8191340761509778399374),(1175,51177427936563469212387987540404125700),(1182,279807395833728110513388732462),(1188,114859316620751259287593005),(1189,9445881521099398168751),(1190,8117382634685338910854),(1191,51177427936563469212387987541813526534),(1192,14093884498193632993367),(1193,138550612819992),(1194,8302034753246343700625),(1197,110513066672275),(1198,7637681711578803675270),(1199,8449514108801221148808),(1201,1085493419378811016),(1203,1148550408278655136),(1204,127558852305022),(1207,15369576611),(1208,1153061707440677054),(1209,15975335260535250034708),(1210,140204712779959),(1211,140753662918813),(1213,139103322128580),(1214,136354073264332),(1220,38388006895679900456771609),(1225,1720506457818898526),(1226,9445557213542279782545),(1227,103366625956788304536084501),(1228,8338914727846705537171),(1229,77077507502626044510847176),(1230,1085494519158907081),(1231,8892371100950639263949),(1232,29319845686869884097708052),(1233,13208765033581937877033),(1234,2535603291982257610035363467460649),(1235,631421964071223011381980954781),(1236,8191075029339883053191),(1237,1153061707843297487),(1238,1153061706769506511),(1239,1491011),(1240,1612420616517640259),(1246,37783433305411991298613273),(1253,4612194980714644938793),(1255,314473646385412919117069566022),(1257,77380587633869427754893516),(1259,136349710737557),(1261,109963310866579),(1262,9408663734191759048854),(1263,8191250689517230866567),(1264,76473450466214450390384785),(1266,136349240836228),(1268,756688860038086696),(1270,14430118095),(1276,11363649245956354228265),(1285,7674534665130284777605),(1293,126457260597391),(1296,138555176222816),(1300,107599010140683813456879657),(1306,2150098843603716468584700197396484),(1311,2576175537922622588514282166984740),(1312,1387177408666705956),(1314,125908846616709),(1316,14093884496543895789647),(1318,11953832471272177737749),(1325,12618036870511105556559),(1326,15237582630763625193559),(1327,1720444885033271358),(1328,7748727289405614060789395989651518),(1329,1148541614803255456),(1330,14430011413),(1331,28412966809682178847457300),(1332,28412966809682178847457288),(1333,14499438108649850052614),(1334,1148536116574019782),(1335,3383639),(1336,3383607),(1338,18740379584583234373206036),(1339,3416445),(1340,37782916796576829731733536),(1341,37783433354953239219109968),(1342,37783433354953239219109920),(1343,37783433323428041827393568),(1344,93394131737687874263891990),(1345,421971238626495623837783361260723659489286),(1346,1071984270166614182),(1347,14093884498193834369086),(1348,8117382633035467374724),(1349,106389641527148872808505361),(1350,140202833797282),(1351,2810137),(1352,3468379716618840866835),(1353,29319919527919614054105110),(1354,16846127252),(1355,31133566403653505653219348),(1356,1396149973036736534),(1357,1153061709319864540),(1358,17114521753),(1359,3383679),(1360,3137917),(1361,1013428127551529110),(1362,66497856775238581174190193),(1363,115462211281029),(1364,3121521),(1366,11363757328498918924313),(1367,141303955292256),(1368,12819202210),(1369,10268885128),(1371,2892061),(1372,140204712886460),(1373,123709756448921),(1374,16644317280),(1375,141303955308668),(1376,905316444572688532),(1377,140204712886453),(1378,29319919527919614859411478),(1379,38387896273767753061204000),(1380,314473646385412920766806753312),(1381,8597128604234179584148),(1382,140204713124072),(1383,17114521750),(1384,140754603163863),(1385,17248010364),(1386,13577312605488041173069),(1387,26296424243129542303227924),(1388,140200014823574),(1390,140200014921878),(1391,128103306002456),(1392,8707894651363880632489),(1393,29319919527919614859722784),(1394,38388006895682650913603616),(1395,1040449725517078678),(1396,15101255833),(1397,115465033918161135642271766),(1398,120960373596361),(1399,11602029745596728857628841806401344117648094756905),(1400,999917328266346631),(1401,140202162593927),(1402,4787215711312213236697871265726632),(1403,140754200436937),(1404,84122639171612),(1405,138555177083004),(1406,66497340275413366634348684),(1407,37783470270965980770877486),(1408,14698127508),(1409,1724940787072729168),(1411,16711753897),(1412,1153060608666992819),(1413,100617260679231),(1414,1855536379099480096),(1415,262470492037476332793191841836),(1416,103366241001619),(1417,12617949331),(1418,17114734799),(1419,7933005284632488460420),(1420,9408654724793481052317),(1421,100617260548159),(1422,1153060609606779061),(1423,140754602557593),(1424,14765711508),(1425,12282306695),(1426,9150584947648211566718),(1427,104465886789779),(1428,127005875388591),(1429,127005875339414),(1430,139102315061396),(1431,1044947826982305928),(1432,76171182104311845520310405),(1433,3416373),(1434,4706091006520444807941596649881622),(1435,118211594494087),(1436,1031445274437066899),(1437,112713432014995),(1438,61146779985817524438604509915531132972),(1439,120959433859220),(1440,15385071001762416197637),(1441,1153060607592603709),(1442,3383655),(1443,37783101291044110716018729),(1444,10330361346456203501573),(1445,37783101291044111051563044),(1446,38388006967750141026107440),(1447,38387564232372776082063408),(1448,38388006967750141495722032),(1449,1139543212245459092),(1450,10939973686),(1451,1085478022457639048),(1452,37783433305389451108917273),(1453,3121509),(1454,1391681012522254396),(1455,14020097521897922011165),(1456,15570641059),(1457,112713432014996),(1458,8449545648294411444359),(1459,110511187476625),(1460,14899929238),(1461,15385147558008749203492),(1462,1044961022799585444),(1463,37783433305389451108974621),(1464,16980582632),(1466,123709488234653),(1467,1153061709319880926),(1468,12282208403),(1469,15237433991081509568534),(1470,76171182117838041390874820),(1471,76171182140357687318487176),(1472,37783433377471237355864141),(1473,7261734054629727131314445433454662),(1474,12282282119),(1475,37783433305411993916276796),(1476,37783433305410893599178784),(1477,990902429477290097),(1478,1387141674270367780),(1479,100617461989524),(1480,12618144956902162448454),(1481,9335097462319832735945),(1482,1396149973036736550),(1483,100617461874836),(1484,8117414157133615865989),(1485,1148555360645005502),(1487,28412966863738020437475350),(1488,1153061709319962812),(1489,10920927384338698674214),(1490,99516071092357),(1491,1387199404939059250),(1492,8855464076159572877366),(1493,38388006895661207953637405),(1494,37783433305411993916112928),(1495,15348254081409558028336),(1496,1148555905367113890),(1497,28412966809694825110355993),(1498,14429757573),(1499,21103786620225480697436294949592555564),(1500,140749300842653),(1501,16980336836),(1502,1787965337157812228),(1503,633901471333153050184327233708),(1504,8412616117054107451524),(1505,10330613552982870114321),(1506,37782916796576830470152224),(1507,103366375415972),(1508,119687567288493311217205314),(1509,120956547833989),(1510,3209972179399069605907),(1512,15385147569556373078084),(1514,34156213174251582665654304),(1515,34156139337732942207516704),(1516,314474553079809162983594713168),(1517,9445588745336875384989),(1518,64987400661665223802011784),(1519,66497118905473433970294824),(1520,583945313115939300434293363241300890009604),(1521,900799097895395409),(1522,1265564827779727392),(1523,103366375375008),(1524,122060556394658),(1525,12986944728738600034329),(1526,479138344104290253687573984152316280881156),(1527,10330424401798990340103),(1528,104466222547089),(1529,2576175538829833561149505236582446),(1530,77380661434356521609183406),(1531,1720444884026638387),(1532,250079908047615781915729231880),(1533,70126220951332925597876375),(1534,14093623317),(1535,15200680120022714261529),(1536,1044961022799282309),(1537,15385147574504980783196),(1538,1148555359906676919),(1539,10330415389651463372805),(1540,990895282853224595),(1541,62870636653085369849487502),(1542,66799645494767073151221893),(1543,15790975927630359339028),(1544,140754603065569),(1545,693313524393284967880187912200),(1546,9371909852130196578344),(1547,137454121574547),(1548,8191286718314249896081),(1549,15503646855),(1550,103366241058963),(1551,905311496569036933),(1552,16979828883),(1553,3925312291963820732886496538083328540830539796),(1554,999887088206897294),(1555,14020088513050473963612),(1556,123709756670112),(1557,38388006967749042118574128),(1558,38387896287284599256899625),(1559,1013430876867526816),(1560,15101255863),(1561,11474446833129337110566),(1562,8412152194057900466201),(1563,1661854653530554376),(1564,121509860581509),(1565,14430011540),(1566,104465886814355),(1567,1040455223410835663),(1568,132506252320928),(1569,9445818464106941358256),(1570,1612349146651058246),(1571,124825649622825273462874167),(1572,9445588749185166082193),(1573,896314743211597958),(1574,8892267488468502978696),(1575,14093884496544566927454),(1576,3137895),(1577,2040033),(1579,1607853794636169276),(1580,11363757328497979400217),(1581,1040455223679312073),(1582,70126147137333933349601433),(1583,14430027926),(1584,1117010917370028164),(1585,8412697197792869286036),(1586,18135916674775919785852948),(1587,103915527094429),(1588,17114808545),(1589,38388006967746293205008422),(1590,16711983305),(1591,140750106149009),(1592,16712007905),(1593,7342628397935618048132),(1594,9150431837907345137798),(1595,1153045214564819145),(1596,34156213174254881468891184),(1597,1085491217402445984),(1599,172884213875445638383925584918761343156265),(1600,38388006967746293204910118),(1601,815249399827603589),(1602,34156213174254881670037540),(1603,1031445275041407124),(1604,63473212974262819592171896764212158518),(1605,1612356293946564678),(1606,99517749035161),(1607,13154820243),(1608,1153054008375787680),(1609,8560320695473521459333),(1610,14020088513050473963580),(1612,30528992813382848521510932),(1613,87971199107205),(1614,1932061834005872648),(1615,810733705035423879),(1616,1080986520948162764),(1617,1148554809076801686),(1619,8486470657789723353222),(1620,140749636386961),(1621,12282175624),(1622,14508622639543973983731729),(1623,103366241173637),(1624,9224227824150620029085),(1625,10939998260),(1626,140200014921894),(1627,309519165702297759903083995156),(1628,1044962122310688903),(1629,968374535937269895),(1630,115461875736729),(1631,37783433377477284535599152),(1632,8560320698771720708229),(1633,636364051308989922481179598984),(1634,124806717800596),(1635,9445881521095975510191),(1636,1013430327111630998),(1637,38388006967749041380261936),(1638,77377155985465733974646885),(1639,14020088508101261893661),(1640,1085478021853487239),(1641,544750745008009854327788241032),(1643,1612349146651205670),(1644,11007139892),(1645,945894395627069980082441085022),(1646,13577375657532561612848),(1647,1153022121666150550),(1648,66497856797758229383905413),(1649,8855121781692070961176),(1650,140200014946454),(1651,8781650092015966797969),(1652,125908511432797),(1653,77380661380308926490812592),(1654,9298239956233342033961),(1655,1080973871395774505),(1656,1153045211477541026),(1657,104465887043719),(1658,8681183309035657821822893972201492),(1659,16979877940),(1660,4612122919274396909628),(1661,15385147566807594008612),(1662,139100905914530),(1663,1135011022027219100),(1664,28412966742131483441569812),(1665,767560909431238124700080373782),(1666,100616052613268),(1667,1720444885033402430),(1668,936859236566106183),(1669,9445881516150320627874),(1670,1139528913761910897),(1671,9445881505701738938530),(1672,123709756727446),(1673,136905372737737),(1674,16980582625),(1675,1040435979809603719),(1676,2150190453584585897409895756611588),(1677,307041169708493862060008423452),(1678,1031446924644434117),(1679,102266460979345),(1680,12987016787980898795549),(1681,14647012062339038109700),(1682,108203546837467422882455593),(1683,123314603042287727034376258),(1684,122060220735623),(1685,4612194980714175078429),(1686,13208364209366676987945),(1687,84628386433217747979804692),(1688,13208332681418425950249),(1689,3023129),(1690,986376289861664908),(1691,1148544912465666193),(1692,127008962584740),(1693,1117003218305556617),(1694,136351925542928),(1695,8043748802220925706402),(1696,122408425186410819356295234),(1699,14429905074),(1700,14765432979),(1701,29319661129369800717606937),(1702,13134644792563942072388),(1703,12818825270),(1704,1080994217999442092),(1705,10330613552982870097937),(1706,4237311749177297981555786200275051154778791982),(1707,1080994216388567221),(1708,62568921720526574835605640),(1709,17114833111),(1711,1720444884026351671),(1712,1387137825576951828),(1713,120960708944029),(1714,139104328851662),(1715,140202162667718),(1716,11400231966485950660616),(1717,140204713033950),(1718,7674777890300112208007),(1719,2576175538829722844657364599341076),(1720,13577312605488510509093),(1721,1148536116574019785),(1722,9445881522749135503548),(1723,51512270585850958381636400340852465686),(1724,9408979024651467956405),(1725,15385156583353502965820),(1726,136354408882380),(1727,1139547059596632247),(1728,14942159953224739758086),(1729,14508622639543973983731720),(1730,16711123040),(1731,13208440776058035019846),(1732,1153061704957296797),(1733,614073269189401278433554833433),(1734,13577366650332836921392),(1735,62871559003799854209179781),(1736,140204712902839),(1737,140203907317905),(1738,16711950460),(1740,84628386433217748785111057),(1741,12987016787981905797152),(1742,84626615338611193600483348),(1743,132503634845858),(1744,12281241623),(1745,14020097521898996146236),(1746,2576128492272046993798201285656620),(1750,564567156582745544208336289949),(1751,208915598762076),(1753,1148557009375109293),(1754,1711436584052031547),(1755,1711436584052023325),(1756,224305472905220),(1757,138000857333908),(1758,1117014218254172317),(1759,30528992813381748808515604),(1760,342311506240749574),(1762,1148550411634589886),(1763,77380587624830883626475607),(1764,38387564223370526038982704),(1765,14429184023),(1768,2040049),(1771,139100503318676),(1772,178126320082948),(1774,1603340847884836932),(1775,1153061709319864501),(1776,139100503318692),(1777,1135030266232430748),(1778,8523364146487838040226),(1779,139104865722574),(1780,14020088513049668231213),(1782,824256599887757474),(1784,14429659272),(1785,127008023060630),(1786,17114521783),(1788,1265537886321950728),(1789,14508622630536774728974344),(1790,9150584977888808198276),(1791,115465402853036562720612384),(1792,1711436585126076507),(1793,1720444884026376251),(1794,9298167939327006572692),(1795,140750106321072),(1796,547232368000732618430704918670),(1797,3456759802610970293228846808983953707041439748),(1798,8892262985418631422092),(1799,74961075566961964667256977),(1801,136351723544662),(1802,968389382095954055),(1803,1121522215256924358),(1804,1148548762098712766),(1805,9408956502805040406663),(1806,122060220711062),(1807,108207052178234428816678950),(1808,8597218684474540343433),(1809,1117010918779699332),(1810,1044949476249747589),(1812,34155733495824480477560849),(1814,314470019017617731374681423894),(1815,29319919473846178935898120),(1816,45036065872377583996444680),(1819,140750911610896),(1820,125909182554260),(1822,13614134027244725207072),(1823,118210990350469),(1824,6530877071554545590414),(1825,118211594543305),(1826,8560226109437932347527),(1827,7895909108658213396501),(1828,2072825),(1829,20771337592410081520240228793716146205),(1830,136903559970902),(1833,115154353777909426801123369),(1834,178125984538633),(1835,940928126220081600452744232982),(1836,1720444885033402462),(1837,1076486768202145926),(1839,37783433354953239218593817),(1840,16712081640),(1842,14020097521898996146268),(1843,38388006967749042118557776),(1844,123615100264526885496700934),(1846,87971199107219),(1847,905323041642455173),(1848,756688860172288040),(1849,139103322013844),(1850,9445872513900143747292),(1851,103366241026201),(1852,138550613057660),(1853,1035941177416278153),(1854,1720444882952609847),(1855,2089209),(1856,1540298698834763798),(1857,1603411766250586180),(1858,77379554062195316216356965),(1859,448188096881079768412525994076),(1861,14765236371),(1862,7342560826347343609896),(1863,124828342955560721980309591),(1865,8486470663288422318214),(1866,1035946125218201747),(1867,6198826668829361446952),(1869,10268844167),(1870,14093884491596093440062),(1871,140204444524745),(1872,1044945625811288209),(1873,14093884498192760496175),(1874,87971199090823),(1875,37178048044889095121666070),(1876,309514329740872988338164072470),(1877,123705326993544),(1878,8412530547011919970436),(1880,8191210140627306176654),(1881,140748361277585),(1882,17114833053),(1885,14093884491595489370191),(1886,33249260510085932839911446),(1887,936859236700397701),(1888,38387896287284599861264464),(1889,14765711556),(1890,1153061707238883485),(1891,855787295776981137),(1893,140204511797470),(1894,125908847050953),(1895,38387896273771052065546287),(1896,118210789040263),(1897,1603340847884836900),(1899,4612122917624860639254),(1900,12617964804669589348377),(1901,1126026915805282482),(1902,125908712800453),(1903,14765670533),(1904,12987070831176628543513),(1905,32040297760945562395926534),(1906,84628017354219986402648089),(1907,38387896287281848330412073),(1908,9445881516150320775343),(1909,120959769223301),(1910,9408884439714182586569),(1913,123708548292741),(1914,17614360255194815450199061698120425476),(1915,10268885140),(1917,1040449724912705683),(1918,7748727257969004527485739950465046),(1919,125908175888532),(1920,1612356293946564646),(1921,70126147164360480325681288),(1922,1139548160517439645),(1923,5132036482521614609736889760186520),(1927,140754200338633),(1928,118211594543254),(1929,140204444623049),(1930,139102650605716),(1931,8276163990502839726534314276036674),(1933,14094540948),(1935,4178629518210167938997212306079879),(1938,4686036006804967374915),(1939,574473397017020715468198314121),(1941,14899929286),(1942,122060220809351),(1943,14899929223),(1944,3579082731498989207584),(1945,1040453574143393927),(1946,118211594215559),(1947,34156213174253781957345348),(1948,76171182117838041391014084),(1949,17114800360),(1950,1031445274436993171),(1952,10268770439),(1953,13490135175),(1954,10330568524683647590408),(1955,38387453493361538668937248),(1956,1387141674270367764),(1958,103915527094324),(1959,633898146381262183639914414249),(1960,1144046262788145329),(1961,139102650998985),(1962,12987016787982039588881),(1963,314470925933356883129001181216),(1964,8892375592454497796232),(1965,8560329692229227577479),(1966,138003609215111),(1967,123709488177287),(1968,123709152272532),(1969,125908846977172),(1970,1031445274437263513),(1972,9445777897071450554528),(1973,9445755387320926019741),(1974,125907571474579),(1975,1013430876330598560),(1976,1139548159779504309),(1977,17114792161),(1982,140752589668560),(1983,1135039063399170237),(1985,131957302001805),(1986,120960708747417),(1987,8191250689517230932103),(1989,1085493418707771593),(1991,64987400661665223802036359),(1992,1035949974515990728),(1993,125908847091913),(1995,110511187476613),(1996,122060220588185),(1997,619038332069011620116506788020),(1998,70126147096801536703266948),(1999,125907571515539),(2000,905324141154082951),(2002,1148518522240155798),(2004,2576128490155799620174094440783916),(2005,14905446626656480772125),(2006,38388006954232195318513696),(2007,1013429776953188487),(2008,15237433991081979469849),(2010,1026935627428962436),(2012,1117003217700716560),(2013,123709152665801),(2014,124809670926537),(2015,131957436235919),(2017,1711436585126060123),(2018,1337629569381580838),(2019,12282380454),(2022,881497936505247464562423439365),(2023,116010624778388),(2025,125908511432852),(2026,9150490364358582894632),(2027,138003474841748),(2028,4686022490505305563183),(2029,16711983273),(2031,2941237),(2032,84122707067016),(2033,3984960646211910934569),(2036,140204713033911),(2037,1945623766688825404),(2038,761196308224704645),(2040,13245334269153927553118),(2041,1031448572972048548),(2042,900803498021822473),(2043,18135842811238431282331656),(2045,1144046262788169905),(2046,10920981420936351916049),(2047,15385071001762416369684),(2048,140204377366732),(2049,38388006967746293205270608),(2050,9297861653862831333392),(2051,1148555359436914863),(2053,122060220211335),(2054,1720444884026613847),(2056,2576128491667288936085707345477676),(2058,1139543209560907938),(2059,124809335308436),(2060,1585320401457225760),(2061,8781650092566125265071),(2062,262463237744553761983627837444),(2064,8892402627796626940069),(2065,19948751844240868136501252),(2066,14093884489946423287870),(2068,262474421489161483201370275844),(2069,120959769190533),(2071,990906280721301637),(2072,11437373172956055117849),(2073,1062975421308903557),(2076,968374537145335961),(2077,11437445230550093045801),(2080,1013431975908999325),(2081,309519165997544756919495245870),(2082,89767428043307229095829545),(2084,14765711493),(2086,1603336999258267693),(2087,1387141674538803220),(2088,69520835587228885514117270),(2089,279808000370424893023302664236),(2090,14765416596),(2091,16980025501),(2093,140754602655920),(2094,15089828501747556081668),(2096,1711436585125765173),(2099,170159960956085300133604519592278347857964),(2100,14093884498193834369118),(2101,12987070831177568067609),(2102,7674638256168252801037),(2104,1612345298024652847),(2105,104466222547097),(2107,98538375230493961503506473),(2108,8296352310013454361379438493581316),(2110,38552277361872608571644550915801882760),(2112,10920792269752002215943),(2113,1765480327390117934),(2114,17114833118),(2115,945862663279975253389777682526),(2117,37480611392548597035008028),(2119,631422266376491896438263136413),(2123,7305658333200229924999),(2124,1720444882952626235),(2125,14610330271413866733609),(2126,9335137994714801275044),(2127,1022608294668062850242652594198),(2128,1711436585126035507),(2129,77078245372382394145046678),(2131,11363433064927097757716),(2132,13208364209364596613161),(2133,76167972019532010070442038),(2135,8560320698774204096645),(2137,10805313560),(2141,12282405017),(2142,104465886920839),(2145,63477573957288180182837350397078986774),(2147,136354543165644),(2148,981897982156013608),(2153,1022608598670229528097451335705),(2154,1603338098971279396),(2155,26296350433634148407255060),(2156,140200014921751),(2159,3800421130838347161625),(2160,105015642783906),(2161,15237474528977861886031),(2162,1116979029250982020),(2165,13577312601638340788271),(2166,1400689311288639550),(2167,100066363441206),(2171,136351724003460),(2172,76775645027646455489609894),(2173,936845489248256140),(2176,72544367756494956485935258),(2177,12655038453846748413990),(2180,7896026202252887867529),(2181,6641530511650326749316),(2182,136349710737540),(2184,74961075454363176883257360),(2186,5756068777312087449624),(2187,1085493418036633764),(2191,34155954870289456265691158),(2192,13208377720165357772847),(2194,14093884496541143916583),(2195,1116971880009179217),(2196,418872699906048006),(2197,1148554259522642124),(2198,1144051210187161700),(2199,70126184003803232857030790),(2200,93095737710014636380037156),(2201,2150158273491163044391430960373764),(2202,631424986754742959875395158166),(2203,1062975419631083653),(2204,76171182117838040384241860),(2205,1143998428126150782),(2210,421971072473048145111643598972307040837654),(2211,8276094662233603991441755194736706),(2212,12987016787981905371153),(2214,77380144848956864352297136),(2218,1071983718196207782),(2219,13577312605487772336145),(2220,7637857366808617689224),(2221,124826276857168573564903465),(2222,15237762775848433016926),(2224,515043811359164434478686937128),(2225,10330415394599735599109),(2226,1932095923027591238),(2227,120959433679001),(2228,56825601668094157741260933),(2230,1121524412534521910),(2231,1148557008569884834),(2232,140204712886429),(2234,8043721778971679006760),(2235,1000348642941646050462498267156),(2236,1062975420302393508),(2237,51177427936563469212387985891740778502),(2242,851279296895164548),(2244,15237582624166085640230),(2245,8560329707621518287023),(2248,8276094662233603991441753449431069),(2249,9445872513898667016349),(2250,14093884491596093415511),(2251,1031438677367398553),(2252,16175145191),(2253,855784546461073561),(2254,60147527905544420282515464),(2256,100616052613256),(2258,314470925933343354736255344681),(2259,15089733919008555704326),(2260,77380587633869427754893521),(2261,8449545644995675234440),(2263,38387564236863727164506116),(2265,13208364209366274596947),(2266,11363433067675876753413),(2267,124807321936022),(2270,124809201172684),(2273,2072776),(2274,12617996335915704442950),(2275,120960373203097),(2276,1044949476249731207),(2278,3468379728164182761491),(2280,1085487370991116421),(2281,12618036868861837647879),(2282,125906229543045),(2283,1040442027123286151),(2287,29319919473846178935914516)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743052 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0611383bf06b5 0xf0419c83e11961 0xf8688480d68783 0x230e0e181b91c11) (w 0x164c60580bb2191 0x39dc10648f78b46 0x7345af890b12cb 0x4e448f496b8392)) (q (w 0x7443b5890b182a 0x262c052898709de 0x264462989831ba2 0x23f44c0498f9cfe) (w 0x23bc47b84e713da 0x168c2c990c9131e 0x29dc440896b1256 0x101454388df11ca))) (q (q (w 0x251c1ea84031562 0x314c4c180a5130e 0x39fc4c88dd11316 0x101639385770392) (w 0x41408b8e8d006d 0x309c4c288c51c2e 0x25fc46f84e714ee 0x260460a89510ed6)) (q (w 0x2944c386b30e8e 0x15dc4c8872f1316 0x176446148f78b46 0x23bc05d88f713da) (w 0x168c2c9898f2192 0x314c4c18dd1128e 0x10142bb81c91cfe 0x3a6c4f48e96880b)))) (q (q (q (w 0x7340e7890b11de 0x314c4c184051256 0x4345ef44058392 0x35344c248c39216) (w 0x237c5b188c51116 0x2604216895112fe 0x1acc3a38b210a76 0x23de4c580a5130e)) (q (w 0xa8c23782f722c1 0x30544c2848f0d0a 0x251c067843700fa 0x26443598c531306) (w 0x262c05289871cfe 0x23bc4bf842d1ba2 0x21740e488c303a2 0x101447b8e8b022e))) (q (q (w 0x314c4c18e7f1322 0x45d423b40cf9ba2 0x273c4bf844500fa 0x14cc4c08c150a32) (w 0x21740678ec3097a 0x23bc47b81170232 0x3a2c461815103a2 0x314c4c180a5130e)) (q (w 0x26443978dd11316 0x33e20281c91cfe 0x59c0b68bcb1ce1 0x242c4778e9b13d2) (w 0x33c49581cd039e 0x314c4c181c9080a 0x9b471f8602819f 0x50c4bc8f911216))))) (q (q (q (q (w 0x3cb40a58de30272 0x30545b4852117d2 0x24ac2c18ac70b56 0x1acc4c18747128e) (w 0x264439780a5130e 0x3cac69f897e8233 0x164c56385ab182a 0x260c4a385770b46)) (q (w 0x1cbc05289870d66 0x39fc06781191322 0x9b66e8898b18a6 0x5744c08a5d0f9d) (w 0x4582151c11f0292 0x13bc47780b31c82 0x3054564897f09ce 0x262c0528987128e))) (q (q (w 0x264462989831ba2 0x148459b897e880b 0x261c35982a3080a 0x242c077872f014a) (w 0x23dc08b885d021a 0x9b474589831322 0x314c73f80cf0232 0x3992067cdd11316)) (q (w 0x36fa08cc36d1542 0x164436d426d8426 0xdb676e8ec28547 0x33c32244059aca) (w 0x4a40e68e2c819f 0x136c5bb446f8b66 0x3bda247c5d714da 0x50c3d246038272)))) (q (q (q (w 0x19160eb83ef0bb6 0x428a36dccaf0419 0x177460c47a58bba 0x33e067898c90bb) (w 0x104a328c44f0ca1 0x3222461c417202a 0x2b2477ca5f1f52 0x75c1c88d35078a)) (q (w 0x9748aa40ad891a 0x155212ec4591a2e 0x113c7c7448d8286 0x1a246b8861291ef) (w 0x242e21b8c5c8d13 0x832495c5db1a15 0x15e479849479d0e 0x2f2400e8bbc92d7))) (q (q (w 0x41ac46d81270246 0x21ec3dc815d02c6 0x3dc3da8c0f0fa2 0x6440e249798b06) (w 0x1a2c53c4191838e 0x17444cd497f89d6 0xcec10649838926 0x1ca430e8eac8677)) (q (w 0x1c7c29d84ad1f9e 0x15e45d6461d8a6a 0x2a845af49858e62 0x1e542fd4987a0d2) (w 0x24243c589ac8bf7 0x896112820c9317 0x83210cc2190419 0xd6c106410b8216)))))) (q (q (q (q (q (w 0xd7e1af820c86b7 0x8321aec35d0419 0xefc10643b5876a 0xd861b0820c877f) (w 0x4721b1c3630419 0x454106411d868a 0x41e083820c822b 0x83208dc11b0419)) (q (w 0xcdc106421f843e 0xd561aa820c866f 0x83219cc3390419 0x88410643bb8776) (w 0x89e113820c8443 0x8b2115c22b0419 0xd1411a422d868a 0xf361e6820c846b))) (q (q (w 0x8324c7cbc70419 0x2e3c1064991972e 0x26b6672820c9337 0x8324dfccbd0419) (w 0x320c10649cf98ea 0x294e624820c93d3 0x33fa52eccc50419 0x2a241064a6d868a)) (q (w 0x2a266bc820c94e7 0x83243ec87d0419 0x37841064aab9bae 0x2b6e6d9820c956b) (w 0x832582cdad0419 0x256c10644fd89fa 0x2a9e553820c92b7 0x832561cac30419)))) (q (q (q (w 0x33cc1064b739952 0x2e5e71b820c971f 0x8325cece6f0419 0x358c106496792ce) (w 0x2f1e7b2820c975b 0x83258ecb1d0419 0xffc1064bcb9ee2 0x1ef63de820c87ff)) (q (w 0x3e725e7cc8d0419 0x38fc1064bd3868a 0x1026204820c97bf 0x8324edc9db0419) (w 0x257c1064c15a176 0x2c6658c820c92bf 0x832588cb110419 0x42bc1064c19a0ae))) (q (q (w 0xe61a280389893 0x3c1a62ac3451f35 0xd5c1064c5d868a 0x31d66bb820c86af) (w 0x83263ed0330419 0xd1432b4c7b98f6 0x1261a280488caf 0x832641c3452215)) (q (w 0x352410643cf879e 0x1d561a28754991b 0x832565cacb0419 0xd148c24c979aae) (w 0x32a6756820c994b 0x832647cc8f0419 0xd140264b139626 0x22fe45f820c809b))))) (q (q (q (q (w 0x832075c0eb0419 0x221c106446788ce 0x12ce1a284b2910f 0x2bd2230c4610419) (w 0xd1425e4af5868a 0x327e1a28c9e897b 0x832657d1d50419 0x2aec10642cb8596)) (q (w 0x32c673c820c9577 0x3c9a65ecdbb0419 0x2e941064cc5868a 0x254e4a9820c974b) (w 0x832661ccc30419 0x307410642ed85da 0x25364a6820c983b 0x8323d4c7a90419))) (q (q (w 0xd141544cd59bbe 0x43e087820c8553 0x832081c1030419 0x12b41064bc19782) (w 0x1f063e0820c895b 0x242a1e0c3c10419 0x18741064345868a 0x181c359844a841b)) (q (w 0x242e66f8bda8c3b 0x2f6e2c985a3057d 0x28d266fd0170c49 0x28d6195836f0cfe) (w 0x33963598fc504e5 0x382a541c3d71505 0x2e9c77f4cf381f2 0x3e48da4ba796da)))) (q (q (q (w 0x2e541eb8a3499ff 0x2d6251ac209040a 0x357c6d24b598e5e 0x2792685c6b320d2) (w 0x3df268bc07d1d7e 0x1d4415f85cb09e6 0x1d467b982df0f06 0x49227fc4f309fd)) (q (w 0x5d424541258416 0x7140e0897d0166 0xfec87b89a710ba 0xeec1b04783804a) (w 0x116444343bb8672 0x323c305864708ea 0x18263049178910f 0x8ac08d80430a6e))) (q (q (w 0x3d324d3cc8f13ca 0x297431142c98592 0x14e425d86249a6b 0x14e621e871f06aa) (w 0x350e27384ef2221 0x2a40e880731c61 0x5dc3c082a71202 0x319c4c685dd2002)) (q (w 0x95c12881c5037a 0x295c4fe89c31a9e 0x8dc4b691890cf6 0x35160eb806100ba) (w 0x13bc6a18e411201 0x295a6a4c1d712da 0x16cc5924d5787de 0x75c6a48d450b56))))))) (q (q (q (q (q (q (w 0x17602b806100ba 0x3802592c5b32311 0x3cdc447905311aa 0x20244218e551bba) (w 0x2d2a421c6070d0a 0x408a6a2c3ab0422 0x15cc6ee91292292 0x20b45a2888d1102)) (q (w 0x233446988d701e6 0x3254329821311b2 0x181c3428b471696 0x15ce39983a50656) (w 0x214c5a5c57f12fd 0x3b5c2ce911f177a 0x55c0aa8fd3141e 0x290c07780f901e6))) (q (q (w 0x204c181415593c6 0x111c315884f0dde 0x17a42f2823f0a92 0x4a4632836f03a2) (w 0x15dc2bc8f93141e 0x29bc45988d90e9e 0x20743dd868b14e2 0x5547a48653102e)) (q (w 0x28b419589e31486 0xa4c1d287330ae6 0x5564fe89e30522 0x202c2528f171085) (w 0x1a146a28ddd0ea6 0x18b426585ea82af 0x1c1c57f84e90d6a 0x28b4674874f0ea6)))) (q (q (q (w 0x278c521815502ae 0xdbc121815f13fa 0x223c3eb888111b2 0x207c3dd8a71168a) (w 0xcac7a48817103a 0x148478d8d7c82ab 0x176c52b4157941e 0x2ab43dd88d916be)) (q (w 0x317a148ca0f0656 0x115c23b829380aa 0xa440838bdf13ca 0x27f47a984af14aa) (w 0x283c6be8531141e 0x55e4a081570523 0x132e2b384af12f9 0x14ca2b9ceeb21c9))) (q (q (w 0x11ec22785210996 0x18ae0f88b9c8bd7 0x35ca316c60b17f5 0x329431248138a42) (w 0x14cc29d871b0222 0x2fee0788a909087 0x325677581050915 0x126e24d86df057d)) (q (w 0x316c2df896117d1 0x37c7af88bc92c3 0x30fc227902f0a6a 0x22f62908aa309e6) (w 0x3eec45e89610935 0x14847dd449b8a42 0x258676f8c82917b 0x30fe34d8d1313c9))))) (q (q (q (q (w 0x115c5518cc90025 0x2a8c688801698b7 0x30fa551c8bd01be 0x47261fcf5f17be) (w 0x14845518c3f1dbe 0x109409e8c5a9547 0x40ac08080190a66 0x22f424d852102a2)) (q (w 0x1a6c2858b748033 0x2a8c0828eeb1ebe 0x6629085350032 0x165c2c58499002d) (w 0x402c4ae44258032 0x1a6a24cc53108ee 0x126429b84391ebe 0xafc27f8d3f0b8a))) (q (q (w 0x165c2c58521004a 0x1bca212c4250032 0x642128d130eae 0x2dec86185488033) (w 0x34c2212ca9f14de 0xabc15544998e1e 0x165408981668557 0x1efa157c1dd173a)) (q (w 0x33ec5e88db7005a 0x1de224dc68514ee 0x1dc2298c771080e 0x10023a0c7410ba2) (w 0x10062e38909095e 0x10cc34c86590c3d 0x281c0528a0e8867 0x19648e8847e8d33)))) (q (q (q (w 0x283c63689ee8eaf 0x230c1e38c908f7f 0x39c54343c78f2a 0x22f66298a0e81cf) (w 0x20a41c1889b1e01 0x283c58389ee9187 0x25763938a0e9213 0x1acc2778301169d)) (q (w 0x2d3e0868d049547 0x15dc2c18af90419 0x283c48488bd1406 0x77408987bc841b) (w 0x7744b247bd941e 0x13ac17f8d0a92cb 0x357c8218e670dd6 0x29242d78c15136a))) (q (q (w 0x235454f88b320d2 0x2734504874f119a 0x1cbc10688bd1406 0x284c35987bd1422) (w 0x29450389091302 0x1e143cd8a0d141e 0xe847a682d112ba 0x836507895712ca)) (q (w 0x28a43dec7bf1409 0x24244c080a5140e 0x37445064957941e 0x2d7c469888d12ae) (w 0x284c10688bd1406 0x40ea4abca0f1cfe 0x3932461c23f1186 0x1ef24abca0f12ae)))))) (q (q (q (q (q (w 0x1e445098a110832 0x2734504895d0f0a 0x26040ee88bd1406 0x283c0528a071212) (w 0x255c5a789328833 0x106410647bd83ba 0x1ab2106c7bd136a 0x79463d44198eb2)) (q (w 0x1ef60868efe8eb3 0x8a431282cd0085 0x8a61f787788087 0x240452a830118fd) (w 0x290c5078a391386 0x1341178a0b059b 0x54420d86ad0c4a 0x22f6290871b0086))) (q (q (w 0xccc09681f500e9 0x30cc1ec83d70fee 0xcac2d988c3164a 0x295c50f86b3047e) (w 0x290c5078a391386 0x33c1e988bd1222 0x8a400d844502a2 0x18dc21387170a42)) (q (w 0x136c26c84dd08a6 0x1964323848908ee 0x1f348cb847f0cb6 0x32ac4b784371f3e) (w 0x4b67cf896f0f9a 0x8ac63e841906c1 0x109c7b18043025a 0x1c7c24484530c6e)))) (q (q (q (w 0x11fc32c84770e36 0x10dc7cf896f0f9a 0x18c08981688087 0x191c290804308ca) (w 0x1f3421b847708fe 0x3f82096cf9f12de 0x148423280630a5a 0x10dc23b847f0c8e)) (q (w 0x3e7c021896f0f9a 0x5ae0f8816a82d3 0x23643dd83790f1d 0x5ac50f85830ea6) (w 0x1a8c4a08a55075a 0x2bd48b380ef0d06 0x18c09681691ec6 0x10c1e5846500ca))) (q (q (w 0x11fc23b865b0c8e 0x1c6c38f8437232e 0x25bc3e685210a46 0xbfc4a740439f3e) (w 0x22cc37486f10d6e 0x1d4c46c88d50f76 0x4b652181510836 0x2dbc44b87071a61)) (q (w 0xeb44e1832b0f6a 0x18941018cab0b06 0xeb42c1812d0d06 0x287c4a08a39149e) (w 0x1964022898d14aa 0x4445e984290cb6 0x1f3438d843701de 0x25bc02181a109ce))))) (q (q (q (q (w 0x16a20b4cf9f0a46 0x448457f416b895e 0x1ed45b788970e0e 0x160c1d689c30656) (w 0x111c31282031956 0x28e409681690d06 0x293c1d685830c8e 0x263452a8a1f1282)) (q (w 0x10dc1a2865b0cb2 0x1f3438d81510836 0x3bc290820d09ce 0x40ac21480451ec6) (w 0x148c02181a102d6 0x1ab2096c96f1f3e 0x2b8410e85bd0962 0x1c6c21b8ff3160e))) (q (q (w 0x5b20b4c0430a46 0x1f34096810d03d2 0x4b60b48f9f12de 0x24ba0b4c4d10019) (w 0x814104870f0c5e 0x43aa0fac353069a 0x160c3da421d85f6 0x13441e5422b875a)) (q (w 0x197c570847b0962 0x1f34291871b086e 0xd160218f9f12de 0x11ec5e98b9302d1) (w 0x210c1cd41698e36 0x1c5c1e58d650962 0x210c3b0439b8a46 0x16cc71e86ee8833)))) (q (q (q (w 0x8a452b44dd8d66 0x25040e7830109ba 0x287c5278a391202 0x15dc290820d131a) (w 0x8a638b84190b4a 0x25040e7830109b9 0x287c5278a391202 0x270a20cc20d131a)) (q (w 0x8dc11f83d52336 0x1c7c3598b25204a 0x2b4c5bb44dd953e 0x1bc445684dd14ae) (w 0x293c51c89010602 0x1a0c106898d143e 0x135427b84d30452 0x196c32c86470736))) (q (q (w 0x10dc096874702d2 0x68427387cd0a42 0x3e7c291896f0086 0xf8c3bc412d868a) (w 0xb2c2d2841914ae 0x42c0b541698aee 0x11ec32384e702d2 0x135427b84d109a6)) (q (w 0x12bc63683cb09ea 0x6841a2812d178e 0x148c29087cd0086 0x25bc38b871f0e36) (w 0xafa021cf9f086e 0x163c2cb8faf1ada 0x1a6c0408ecd086e 0x42e02188b51f3e)))))))) (q (q (q (q (q (q (q (w 0xda096c4f71ad9 0x3d6a0b4c47700be 0x159c0b541a18c8e 0x23dc2aa84771aca) (w 0x8a6040813d08ae 0x12bc0318b670a2d 0x1b048cb847b1bc6 0x42c11480810cbe)) (q (w 0x3b3445a8f9f0d36 0xb2e21b80430f7a 0x42c2688e9b0a2d 0x12bc45a8f9f0d36) (w 0x26a21a2c0431d9a 0x132c2b6910d03de 0x7be2578517057e 0x301413082a103a5))) (q (q (w 0x295c39d910d00ce 0x378c26a84d70832 0x7bc24984f709a6 0x139c1a2847b0cb6) (w 0x8a404081a10aee 0x22d47cf869b0216 0x10dc02187bd1d9a 0x73c2f940678596)) (q (w 0x240443d81a189de 0x3bc0ee81690456 0x359452a80810aee 0x114c50f8a4f1282) (w 0x19c23f84770cb6 0x3e7c34d80810216 0x22d43de8437137e 0x19e0218ecd1dfe)))) (q (q (q (w 0x10ac23d80950cad 0x3e7c4b7842713ca 0x10c45a8437137e 0x2aca021c0670cb2) (w 0x10c040847b00c6 0x10e03384370cb2 0x16a48de86970731 0x24042d9829480cf)) (q (w 0x2bdc52b8a551282 0x143c37a86f90ee2 0x7341d689048103 0x248c52a89411386) (w 0x80c13c8c6d06f2 0x1a402180810a0e 0x42e3948a0e8103 0x42c0408dd1143d))) (q (q (w 0x38c2aa850b0cb2 0xc408e80971906 0x159c2c8856b1dfe 0x143c27a80670a46) (w 0x11ec23a84af0a16 0x20632c8043086e 0x10dc7a98bbb00cd 0x3d3a0b4cf8b0cb2)) (q (w 0xc404b41d38f3e 0x180466281f31dfe 0x10c21b819d03a6 0x1e7c4b1850b0cb2) (w 0xc46628efe83a7 0x8b20f7c437011e 0x52c4e1422984f6 0x250452b872f0242))))) (q (q (q (q (w 0x1c8c3a0892314aa 0x2da434186f50df2 0xf43ab847f0c4e 0x196402184370062) (w 0x320c2a842619fa6 0x14847e9804304c2 0x445c101836a84c3 0xa542ed822e852b)) (q (w 0x5a42b385a9222e 0x196439442958032 0x250414a8a1e8597 0x984165892314aa) (w 0x5a6021801902d2 0x986244899d08c9 0x74e23281d31bc5 0x3b6a14ac1690102))) (q (q (w 0x148c2b58eff1896 0xa5422886f300ce 0x5a404082610cb2 0x408411486fe84c3) (w 0x16f401e84db225e 0x2d4c34b8de70072 0x196421b82611776 0x283c02189230102)) (q (w 0x42740e9403d82d2 0x20421b803d1a72 0x1e3437d403d82d2 0x136c6898de30d2e) (w 0x294897846508d6 0x10dc0408169007a 0x258c2d4403d8cb2 0xaa438d80830866)))) (q (q (q (w 0x327c25e8eff16a6 0x10c21b803d000e 0x1c0c08e403d8cb2 0x14cc29d871b0a4a) (w 0x19640218437007a 0x20c7ac8012807b 0x148c5e984290866 0x14cc5228e8b0e36)) (q (w 0xf432c843712de 0x10a427a8b648103 0x25bc29283cb17a6 0x15ba0b4c659086e) (w 0x27920e9c01309ea 0x11d430f86f915ee 0x3bfc08284270856 0x164c0e9896f02d2))) (q (q (w 0x196401e80810b46 0x7bc3ab4169886e 0xf4040859302d2 0x124201ec659086e) (w 0x1c6c1e581d31892 0x1c4c5b18eff1602 0xf4647865912de 0x142c0334081886e)) (q (w 0x124421484750a66 0x19644b784270916 0x20421b803d191e 0x74c28091c880cf) (w 0x312438d8aa682d3 0x10dc0b4806683a7 0x19e32c803d03a6 0x7342f987d31a5d)))))) (q (q (q (q (q (w 0x25044918a1f1386 0x20463980430216 0x15dc77f80ef0b1e 0x3cb438e91c909ce) (w 0x25bc32c81d3092e 0xf42998567191e 0x1ca40338523086e 0x16cc717410b8cb2)) (q (w 0x7be0e481be82d3 0x7bc114cbe51aa5 0x3f544918a1f1202 0x42c23d805500a6) (w 0x3bc2c780430e52 0x15b42b385771dfe 0x143c27385230a66 0x74c03384972392))) (q (q (w 0x196401e8c8f12de 0x8a4491410b886e 0x287c480898d039a 0x1be457b89411246) (w 0x42c5b6861f0442 0x15dc8e484e70a1e 0x125c77f853301de 0x74c033858f0a46)) (q (w 0x25bc01e8c8f0102 0xf632c8043086e 0x19e29285230795 0x19ec33e8efd0135) (w 0x2a7c53785b30252 0x42e3c4894a8103 0x29f20e9c08312bd 0x41720f7c72f0b66)))) (q (q (q (w 0x1e0400942298042 0x1baa096c07d025a 0x3ff4180820311ba 0x1ffc459812d1202) (w 0x1acc62788e711c6 0x197c3978a39131a 0x472438d8a570c8e 0x16ac4f2853314c6)) (q (w 0x4104779859b0686 0x13fc0e48a4f086e 0x295401e8a1f0b1e 0x4b602189230fe2) (w 0x270c17b844518fd 0x26346f6875b08ee 0x194059807d1472 0x279444381d308c2))) (q (q (w 0x10c21b896f023a 0x13fc52189e3149e 0x295c00c8a0f0b1e 0x1192130c03d1ee6) (w 0x1c381902f0c8e 0x1c6c29290c704c2 0x14ec2fe84fb0e3e 0x640e484370a66)) (q (w 0xf450f858f09fe 0x72c48087f114aa 0x10c491812d1282 0x3bfc026860884c3) (w 0x269c01b80d1063e 0x10dc0038089099e 0x163c27f87f10392 0x98437980bb007a))))) (q (q (q (q (w 0x25040e58901143e 0xde0218923025a 0x1f434d8c251ed9 0x431c05d8037015e) (w 0x240413085970de6 0x13fc09689410396 0x248c01e8a1f0b1e 0x3db201bc1c90086)) (q (w 0x345c23b404d820a 0x2ec70781b909b2 0x1e0403340af89ee 0x2bc5ed85331716) (w 0x293c21b896f009a 0x74448081c9007a 0x248c01b81cd1282 0x2a7c57540378086))) (q (q (w 0x13434d40af94de 0x4b601e808900fa 0x6fc5e981950a65 0x1c4c21b84d308e6) (w 0xfbc36b4195822e 0x646272819105e2 0x173450f84ef1c5d 0x11d432381910b56)) (q (w 0x248c01e8a4f086e 0x30407780370086 0x41408b89e508a6 0x99c0608055032a) (w 0x41408b8fd513ca 0x646096890100d2 0x13bc52b85b31e8d 0x287c35883d507de)))) (q (q (q (w 0x293c82084e5038a 0x9867ab8a38832b 0x36644e183e704ba 0x13bc2f888850fb2) (w 0x400426f8a1f14ae 0xc040ca85ab0b9a 0x30422980551faa 0x1224527800f000e)) (q (w 0x34e41808260832b 0xdc0478033131a 0x97601e8a4f09de 0x27945bc8f451385) (w 0x17c444287d904ba 0x287c52b825d89de 0x293c2d585cd2002 0xdc0218923007a))) (q (q (w 0x283c244890100d2 0x16cc12e42619fa6 0xdc01e8a4f14ae 0x3f4c507890100d2) (w 0x386212ec0431246 0x197c0e18b7d09c6 0x10dc4f2809702ea 0xa56244803d0086)) (q (w 0x1f2c06480b11825 0x337a058c9230fb2 0x452437885770d06 0xc0405888851172) (w 0xa540478033131a 0x13bc12e83ef1d6a 0x6541309041143e 0x248c01e8a4f086e))))))) (q (q (q (q (q (q (w 0x240403480370086 0x6447e98a0f025a 0x3bfc2d291388163 0x64405884730a76) (w 0x2c601e84370912 0xf40588bdb1ec5 0x2e4c3aa8b6c8193 0x354a0c8c03d086e)) (q (w 0xc0427786f11a66 0x16ac6158a56832b 0x65450f904114c6 0x2bd434186a314aa) (w 0x64432384731472 0x1640778923086e 0x293c18089e50106 0x45c7ea812d1202))) (q (q (w 0xf40588bdb1672 0x16602180c90e26 0x10dc02c84bd057d 0x45c4f287130086) (w 0x2c45ed8b390192 0x1c6c7664059807a 0xf40588bdb00b2 0x355c0e0405983ae)) (q (w 0x3eaa058c5ab0b66 0x37ec1a980c985f6 0x15ec3d8884f0412 0x17b48c891d309d2) (w 0x25c0f080b11c5e 0x2ccc52189e304ce 0x221469087cf14de 0x295401c8a390fb2)))) (q (q (q (w 0x1a40b187d10456 0x71a04bc92301ee 0x295c6b5916f1f7e 0x13bc7aa81690b56) (w 0x36c07080971f72 0xc464f811d1906 0xe43ec888512de 0x58c3e8822b14aa)) (q (w 0x250407b8069006e 0x248c01e8a4f00b2 0x15dc79e40978086 0x20c04791490d36) (w 0x10c49180cf1f72 0x1bc2058c03d149e 0xc042bd85b10d2a 0x36e27791491eaa))) (q (q (w 0x3db406d8d3b1201 0x183c04b80b1214e 0x1f544598b3313c6 0x8ac3ec88851a42) (w 0x1a401b81630fa2 0x293c02c894101ee 0x25e0218923007a 0x2c606581852291)) (q (w 0x36e04b8437191d 0x240427783010161 0x1f2406d869b0112 0x3f402281530faa) (w 0xdc52189e31a42 0x25c01e8a4f00d2 0x1644a080f501e2 0x295a058c0431246))))) (q (q (q (q (w 0x26b452a8a3903f2 0x4a44e18aab01d6 0x1f6454f8161023e 0x3bc058888510f2) (w 0x1a401b803d149e 0x2c604b80431246 0x17cc3a986e704ed 0x29544cd85830406)) (q (w 0xbfc40540db9556 0x360c24382d50662 0x8fc88f82cf06de 0x323c4f240e18252) (w 0x182c3238c491972 0x4a447f80e11472 0x290c4f184371386 0x34843e78a71012e))) (q (q (w 0x2c40b187d9110a 0x2504021892300d2 0xf4527803700b2 0x2c4c1d080da81c3) (w 0x32bc3b789e5020e 0x22140708467066e 0x1f543ec8a770ffa 0x25bc05881630fa2)) (q (w 0x1644a08069006e 0xf452780431246 0x41c69a40b1812e 0x74c047822113ca) (w 0x25c05880cf0cbe 0x328204bc43712de 0x141c25d8b691e22 0x2c62908f93007a)))) (q (q (q (w 0x283c29082910aa1 0x36c38289c281b7 0x3f5406f80b104f2 0x25040218923131a) (w 0x3f4c0188f9300b2 0x3e92058c097141e 0x41a41398a57046e 0x189c3fc88df0406)) (q (w 0x25f452a84bb0456 0x3c442d585671bce 0x28e44e18dfd1c42 0x37c0718ae701b6) (w 0xf45278437191e 0x250403480431246 0x3bc2908f9300b2 0x25c5078fd30062))) (q (q (w 0x55c4e140b18162 0x2c434d8e152016 0x3f4c7c985210062 0x248c01e8097141e) (w 0x56204bc0590086 0x2c6094823f1bf2 0x270c06dc46706f5 0x28e448083010162)) (q (w 0x221c03e805500ae 0xc408e8fd50d36 0x293c21b896f01de 0x1a401b80431246) (w 0xf42c784ff00b2 0x25c50f8019141e 0x3dc1d681f48063 0x238423387bb1132)))))) (q (q (q (q (q (w 0xdf41ea8a8711ce 0x278c022805500ae 0xeb43da40579486 0x33741b088af01ee) (w 0x37e31286831efe 0x1d2c543900d0695 0x29dc54f89c3199e 0x1a6c3fc87f700ae)) (q (w 0x37c10180331ffa 0x345c35989010602 0x197c2368a39131a 0x130c3978b7d0c8e) (w 0x295c2bb871f0e36 0x3d8c77f82bf14aa 0xc471c8e730ea2 0x278c527843712de))) (q (q (w 0x250452180431246 0xf42c784ff00b2 0x25c50f8019141e 0xdc64e8c0e8063) (w 0x10c49180f700d2 0x29541d685330aee 0x1644a0852512f6 0x287c21b8031191e)) (q (w 0x1c8443e4031812e 0x474c5a484b680af 0x440c5fd87cf10f2 0x290c4f185b31d1e) (w 0x19401d89a680b3 0x16450f858f09fe 0x36c4ee823714ae 0x21ac4a0898d086e)))) (q (q (q (w 0x283c07587c11472 0x119c19b8caf00ae 0x248c01b803112be 0x25bc01e8a4f0086) (w 0xee19b8caf21ee 0x191c59a84e708f1 0x9c47148a391202 0x191c31640578b66)) (q (w 0x348407880fc80b3 0x1f3c43c8d2f1692 0xbfc03880b0812f 0x20e440087a71b02) (w 0xcc483883dd1066 0xdc41b783330e1e 0x8fc04b8a71168a 0xd5c36a8bda8163))) (q (q (w 0x1c6438e871f1632 0x14bc1b1835d044e 0x2c44a080db8e26 0x15c52b80591472) (w 0x278c01e8a4f086e 0x270c01b8a431246 0x257c4c680430076 0x11408f803112de)) (q (w 0x283a02bc06100c6 0x1a6a02bc0570292 0xf47e98bdf020e 0x167413880b080b3) (w 0x182c3238f3880c3 0x250403080639472 0x41c643852f0786 0x283c0a785251626))))) (q (q (q (q (w 0x10dc08f805700b2 0x248c4f1803d149e 0xec4e180371486 0x25bc4af898d0086) (w 0x12ec64b40578062 0x14945898107190e 0x3bb46f340b1807a 0x434c04b40df9586)) (q (w 0x37c60c8a571282 0x11422c8f0316fa 0x312430f80b113ca 0x278c21b860b0c8e) (w 0x270c01b8a431246 0x257c4c680430076 0xf4527803112de 0x9c406d8a56812f))) (q (q (w 0x257c4c680971472 0xec4e1803112de 0xf452780431246 0x2c403089408163) (w 0x293c09480971472 0x290c49189e3007a 0x10c01d89c3006e 0xc44b7895f131a)) (q (w 0x1c4c0ab8af080c3 0x283c7e98f9300b2 0x10c491805700c2 0x269a02bc03b1386) (w 0x11dc2cc86f308a6 0x10dc01e858f09fe 0xb3452b40618062 0x31dc2fe878b03e6)))) (q (q (q (w 0xdba04bc01913c6 0x2194416889b0932 0x25c2d5854b10d2 0x10a45e584530026) (w 0x3b3425687170a32 0x111451c823f00c2 0x283c23b88870252 0x163c00c84ff191e)) (q (w 0xec4e18057143e 0x10dc4b7895f131a 0x10c491803d149e 0x1acc7d6403b8062) (w 0x3c7c16640578b66 0x7b453180d114ae 0x1a9c2328c9f00be 0x122457a84b30d46))) (q (q (w 0x263422289e3149e 0x136455e85fc80bf 0x1c7c38d805f00ce 0x10c4b78ecd1ec6) (w 0x191c23b80190076 0x163c27f847f0cbe 0x10dc018803d143e 0x90411d917a80bf)) (q (w 0x225c46c86330f76 0x1acc39787b50e9e 0x2b5c4e14061875a 0x1e2c3bb83d507d2) (w 0x3dc1d6806114ae 0x250452a84d909b6 0x15dc2cd85990de6 0x111451c898d00be))))))))) (q (q (q (q (q (q (q (q (w 0x11dc50786470cbe 0x163c00c84ff08fe 0xf45278437143e 0x290c021892313c6) (w 0x3faa02fc03b0062 0x7d41f487bb0ce2 0x5640aa806d1386 0x290c4f18b69023e)) (q (w 0x1d3c3708c8a812f 0x176c04b40b18ea6 0x1f446118a0f112e 0x290c07b822b10f6) (w 0x5aa04bc98d13c6 0x28e206dc4770a4e 0x36c2228455012e 0x278c4c68c23141e))) (q (q (w 0x60c2bb85e11486 0x3dc115887b0fa2 0x88c750409794aa 0x12bc5b485171906) (w 0x10dc7e9847f0bd6 0xec018803d0086 0x197c02f85e11bc6 0x37e4bf897881b7)) (q (w 0x25c06f80db141d 0x278c01e8a4f086e 0xdc52180431246 0x295402f803b0062) (w 0x43da04bc1830aee 0xfa48db8b7f226e 0x5d488040db8cbe 0x75c1f789e51c32)))) (q (q (q (w 0x16ac5988bbd008a 0x3bc07c80f310a6 0x4a486b8ed71d52 0x290c4f180db1386) (w 0x182c5278a5512fe 0xc421b865f16fa 0xf401d80431246 0x41da06dc03700be)) (q (w 0x1d3c384854720f2 0x1f5453b8a6f0ffa 0x41740a987d10f9e 0x210407c80f3177a) (w 0x303c3eb887081c3 0xc048ac890081c7 0x75c07180e105ee 0x130c2d68bc9090e))) (q (q (w 0x3864f18a4312fe 0x824243905d1d51 0x26340708859130a 0x204c507897f01b6) (w 0x25045ed85a30986 0x10c49189e3012e 0x293c01880371486 0xec52a805f007a)) (q (w 0x54c8d340978aee 0x6e46a140db90e2 0x16ac48081d70176 0x3862f691490be6) (w 0x47c05d8bc31201 0xfbc80081c10386 0x21440b780e383ae 0x121c28d87310b5a))))) (q (q (q (q (w 0x130c52189e301b6 0x136c26a91aa81d7 0xfbc80080fd9c32 0x3ac4c6865f16fa) (w 0x22143ec803b086e 0x204c50780e110f2 0xdc018805f14aa 0xf452780431246)) (q (w 0x3f45be40eb92de 0x3f601e84370cbe 0xbdc18083591201 0x2634071819917ae) (w 0x1a2c1f7900101fa 0x22143ec80eb09d6 0x25045ed85a301c2 0x248c4b78097075a))) (q (q (w 0x293c01880370086 0xec52a805f007a 0x113c23d40978aee 0x182c51c8057141e) (w 0xdc527843716fa 0x15dc52a805f0062 0xf45ed809714ae 0x35f41db40e18b46)) (q (w 0x191c51c8057141e 0xf452785a301c2 0x15dc52a805f006e 0x41a2070c09714ae) (w 0x270c03180571c26 0x23343dd8a9f1e92 0x3dc1d68b5f11b2 0x25c52b80e11282)))) (q (q (q (w 0xf452784370aee 0xec01b80431246 0x2b8a031ca5500be 0xfe204bca7d0e12) (w 0x41744e1801b182e 0x182c4f185471db2 0x386384872d088a 0x24044758aa51281)) (q (w 0x45241d083ad01c7 0x29bc53b88790ea6 0x293c52a80e110c2 0x25041d680de81c3) (w 0x248c4f181e10fea 0x22048a489011486 0x121c070874b11ae 0x7bc52b80970b62))) (q (q (w 0x293c52189e3178a 0x25e222892314aa 0x37e80381d715f9 0xfdc03989051385) (w 0x75c6698c671202 0x37c0d481b70742 0x15a206fc98d1246 0x1f6443c80e181b6)) (q (w 0x295c5c8886914de 0x1c5c38f851901be 0x45c6498c87131a 0x160c4a08b390d36) (w 0x1a0c2228459012e 0x127478184bf0962 0x34e45be861f0406 0x10dc4b7860b0c8e)))))) (q (q (q (q (q (w 0xc401b8a4313c6 0xec52a803d149e 0x17c0318f93141e 0x41e204bc0431246) (w 0x21e206fc0db151e 0x37c2b4848721c6 0x250408b8c870a32 0x278c2c1857f0af2)) (q (w 0x293c52a80371486 0x18c7c98a0f007a 0x25c51c892300be 0x6c01d8043131a) (w 0xeac10e901c81bf 0x2dac45981531482 0x21ec43f87d90f76 0x2f342b48d27110a))) (q (q (w 0x1f543fe851e81d7 0x38a07ec0db0f62 0x2dac4de8ffd0742 0x21ec39885ad0ffe) (w 0x3f42b480eb110a 0x278c003801b01be 0xf4527898d1486 0x17c5e680971472)) (q (w 0x283c52a80431246 0xdc01d80631f26 0x1748988fa481bf 0x270c59c87bb0d36) (w 0x295c4a0888510f2 0x26f42f6811f0252 0x1cc42d68ed700ae 0x17c52a80370af2)))) (q (q (q (w 0x18c7c98a0f1246 0xf4527803b0086 0x17606f80971472 0x38e06d916301d5) (w 0x383c3fa80cd0371 0x23ac27385ab1672 0x17cc2f689411202 0x1ff44428c591ffa)) (q (w 0x1f443ea87d91666 0x290c4f1896f01c6 0x283c52a8031006e 0x248c02f80631f26) (w 0x293c4c6803b0086 0x17404b8a39007a 0xeac17d880a81c7 0x1ff41a982771482))) (q (q (w 0x1f5407c80711666 0x2f3406d87b10fa2 0x2d14622854281d7 0x16c435a844714de) (w 0x15a4243887901fb 0x2ce434d804501d6 0x38c2c1857f1282 0x290c4f180df00ba)) (q (w 0x248c02f8a55006e 0x10c0318f93141e 0xf4527898d0076 0x367202ec0971472) (w 0x1a2c3a98bd70692 0x37e69384870afe 0x14741c287dd02e1 0x16b42b2874f137a))))) (q (q (q (q (w 0x37c28d85790e62 0x29bc0a980db01fa 0x21ec43c87d914ee 0x1e0a06fc209110a) (w 0x23ac4a089c31732 0xe841d6834919ea 0x38e4808a571486 0x38c0588ef50f69)) (q (w 0x17b48a484eb0b56 0x3b5c51c80570be6 0x278c521856920ba 0x337a058ca77149e) (w 0x41841a6868301de 0x178c2a240e3865a 0x3ae317821d0e1a 0x3ac40583a501c5))) (q (q (w 0x29bc5a288b30162 0x1f543eb8b3314ee 0x36c82e87d10f9e 0x81410480df0ad2) (w 0x10dc4c6805d0406 0xec01b8a4313c6 0x17c01e8a4f14aa 0x25c51c80431246)) (q (w 0x1760318f93141e 0x3dac67a87650f41 0x5741d083d50fae 0x270c09490d714ea) (w 0x2ce408b869b1646 0xdc521822b1282 0xec52a803d0bc2 0x283c021892300be)))) (q (q (q (w 0x405c077805d1f26 0x15a2058c063086e 0x21ec0b1815d0452 0x290c4f180b10fa2) (w 0xf45278a55006e 0x248c02f8f93141e 0x3fcc80b80ef0086 0x18c21b805d0406)) (q (w 0x12c423291aa8163 0x197c01e8b7f0912 0x44dc87b91b681bf 0x10dc1f380df15c2) (w 0x25c0318f930062 0x17602e8b2300ba 0x435c40f80f917c1 0x2fb206fcbcd171a))) (q (q (w 0x38e3eb88810b1a 0xdbc1a782d919e5 0x38c415881f1532 0x2f3406f83a50756) (w 0x158a06fc1290656 0xdbc643882501de 0x37c3f582450a32 0x1744e1832b0252)) (q (w 0x278c01e8a4f0162 0xec52a80371486 0x28e4021892300be 0x18c7c98a0f012e) (w 0x18e07c8a6680bb 0x11148d584e723bd 0x3e4018803700c6 0x10c491803b00be))))))) (q (q (q (q (q (q (w 0x4a459189c280c7 0x2794021892300c6 0x6c02e85a51672 0x45c484c8a5680c7) (w 0xbec17f8a9f2116 0x3fdc6038dfb0f9e 0x18c4c680710412 0xdc52181830b4a)) (q (w 0xf452780f90e8e 0x10c491805d0076 0x2214405919080c7 0x1f641d483a305f6) (w 0x8245a48ff71bf6 0x290c4f1898d00e2 0x295a04bc92301f2 0xd3462783a11572))) (q (q (w 0x11142a187110e12 0x17c42bb84e72356 0x29bc54f88850bda 0x1f443e787d91666) (w 0x293c02f8031006e 0xec01c8a39007a 0x2c6021892300ba 0xe8418f83e717e1)) (q (w 0x41f4193848481bf 0x313c1848a5715a6 0x139c0b9838d06fe 0x46442f8855f0fc2) (w 0x1ee44408189031e 0xd4c40b881f153e 0x74037890101be 0x58c08f89c30042)))) (q (q (q (w 0x25bc058815d1dca 0xc452189e3086e 0x14f407c80010e8e 0x18c4a080970cbe) (w 0x248c02e80391472 0x293c01b803b00be 0x63200ec043007a 0x295a031c5ed156e)) (q (w 0x16cc2d5806fa10a 0x7602e805f003a 0x16942278c8317b9 0x283c7e98f931bce) (w 0x10c21b801b003a 0x7602e803b0062 0x47c3778d3302b1 0x155435980730602))) (q (q (w 0x134c51c898d1202 0x191c32f84e709ee 0x113c52b847b08ee 0x3e4c0778de71026) (w 0xf452784371fa6 0xc401b80431246 0x35ac52b409780ba 0x111426d8a930b66)) (q (w 0x63c06486ea8163 0x1f1c673809d0d62 0x3484243884f0d2a 0x2ccc4598885214e) (w 0x1f443ea87d90fc6 0x263422d815d1202 0x290c4f1860f2356 0x3dc00e87470062))))) (q (q (q (q (w 0x16944a088ff0162 0x28e488f85771bce 0x17404b8a0f0072 0x248c01b803b00be) (w 0x2c601e8a4f0086 0x3262d986b315d5 0x3dc05884e71341 0xdc2bb85a51282)) (q (w 0x248c02e803b00be 0x16cc57540b18086 0x17206fca9f14de 0x29bc54f80c900de) (w 0x17c01b815d0f9e 0xe451c803d149e 0x17401d8097141e 0x1be08f80431246))) (q (q (w 0x4064472900d0b11 0x1514562887910ce 0x447c2d986b3015e 0x32475a8a568193) (w 0x3dc64389410a32 0x47c058806f01de 0x1d1c01b8a4313c6 0x28e401e8a4f00be)) (q (w 0x248c02e803b0072 0x1be04b8a0f0086 0x38e8c8905d02b9 0x270c6c88a570b66) (w 0x290c4f180f71dca 0x7402e803b006e 0x25c50780431246 0x1f3c01e8a4f00be)))) (q (q (q (w 0x2dc6a440eb90f2 0x156415f8b990d36 0x13a468d85a703d6 0x17b47aa85f11202) (w 0x3ad41e48a570b66 0x3ac4a085a51672 0xdc52189e310f2 0x293c02f87470062)) (q (w 0x10c491805d007a 0x3ae0378097141e 0x270c15f80c30779 0x1a8c12481d7038a) (w 0x421c39683d50252 0x1acc6279025015e 0x3ad41e48a570b66 0x30e54f8a4f0b4a))) (q (q (w 0x1bb42c084ab0315 0x296c3f388b310a6 0xe34442887f070e 0x46441c58d270e12) (w 0x16cc359900d189e 0x20e43ef8d9114ae 0x1ebc0028bbd1386 0x49c091812920ba)) (q (w 0x2ba096ca4313c6 0x362a0a7c5b30d66 0x295c55c8d910742 0x3dc09680b1029e) (w 0xdc4b780c31282 0xf4527805f003a 0x17401d80391472 0x25c50780431246)))))) (q (q (q (q (q (w 0x3ac54f8a6f00de 0x359462e8a9a80df 0x3ad43bf89750baa 0x4a483883da8163) (w 0x409405787070e6e 0x283c52b86b3189e 0x2a7c5a285ab149e 0x3b9405889c28187)) (q (w 0x25048c888850fb2 0x2ef441a80c31d6a 0x29bc8e9851d0f62 0x7401b8a4313c6) (w 0x28e401e8a4f00be 0x248c02e803b0072 0x16ac04b8a0f0086 0x3dc07140b180de))) (q (q (w 0x290c4f18eb51282 0x1f3c00e805d0076 0xf452780b110f2 0x10c4918097141e) (w 0xdc02f806f0b56 0x16242ac82be803b 0x1d1c01e81830b4e 0x19c08e8c868187)) (q (w 0x136400780070186 0x38e2bb8043033a 0x32405d811f1a91 0x349c4a0851b0186) (w 0x46ac4c680db2322 0x7452b85df01c6 0x17c448084e709d2 0x21e42f690191eaa)))) (q (q (q (w 0x1bc2d580b10f9e 0x25c50780391472 0x17c2f0805d0e8e 0x290c01b80310076) (w 0x10c52789e31246 0x168c372401d807a 0xde24784048063 0x1d8201cc73f0781)) (q (w 0xee39687071d06 0xbca02fc7c50571 0x16643cb87270bc2 0x2f4153406fa386) (w 0x36e2017c489005e 0x184c01186870f62 0x3fc46c340238c2a 0x1d746a8875e812f))) (q (q (w 0x5dc7c181a68163 0x2f639f85a51e0a 0x29c454f91251729 0xc7423b40c387b2) (w 0x419a064c4d30872 0x1d2c8308c2d09d6 0x161a071c72f1d82 0x1d3a075c80b10e6)) (q (w 0x338c8ab412d97fa 0x3fda0aac92111d2 0x1da2038c0f900e2 0x44c30141579606) (w 0xa340674159841a 0x5a65f186fc82c7 0x326c0b7c07f0d35 0x4cc09e89e4830b))))) (q (q (q (q (w 0x177c88681c48267 0x56429e82c90622 0x3d3405c83b50a5e 0x7744b68a530f42) (w 0x160c478413d8786 0x14bc0ac8941039e 0x62652b83c314aa 0x240409e84e7170d)) (q (w 0x2ac439785830312 0x14bc1df8a551282 0x17844b683a10786 0x4f652b81590b66) (w 0x10420acc71906b9 0x6261f182a7198e 0x1d620c5cfdb019d 0x256c34d41919966))) (q (q (w 0x2b04752862b0322 0x6ec20b419183e2 0x59c0878511064a 0x3a9404c416783e2) (w 0x6560f88eab174a 0x6520b3c19102ce 0xbc15f41958322 0x2f045398e390bee)) (q (w 0x3aac55d808500f2 0x102c3cf8025032a 0xed41df852f02ce 0xbe0c881f112ca) (w 0x3aac4ed8ba502dd 0x1e601781910f3e 0xefc0fd827b19e1 0x2d847b48f4c810b)))) (q (q (q (w 0x105c6598ab082cf 0x5b404281670502 0xbc03c81f1077e 0x367c58f402f92ca) (w 0x1e66598965076a 0x1a14516804313f9 0x2a2c43d8a770ea6 0x25044808a4f0b06)) (q (w 0x14bc1d08727143e 0x1e401783c31962 0x1ddc2d583b51a3e 0xf8c7a68b1f05d2) (w 0x1e64b283bf1966 0x287a042c7270279 0x1e401780850e4e 0x4f450f407992ca))) (q (q (w 0x4f600e8a2c810b 0x2620b3c02f0811 0x43c752816d174a 0x1e6c4b2840d055e) (w 0x1864654409980f2 0x26fc52e871d0082 0x27f2020c1670e36 0x27a4118410f803a)) (q (w 0x2420b7c355021e 0x1d4c46b88810342 0x160c1d08a2d0d0a 0x10343c48a4f1282) (w 0x14bc1e18cb100f2 0x6464b2802f010a 0x400431090070cdd 0x64400e8539192e)))))))) (q (q (q (q (w 0x1040b78cbd179e 0x3d340b3840d077e 0xbc04287891966 0x59c04c807912ca) (w 0xbc20480988083 0xbe0178041143e 0xba020c07f019d 0x1e1431a402f8226)) (q (w 0x41a462890a880f3 0x1e1451140858d66 0x3a540c240998f3a 0x2940ee81391be2) (w 0x4e47108df08227 0x14840b3c729014a 0xbdc1d0907282df 0x469424a801f07aa))) (q (q (w 0x16cc583802f019e 0x29444ff8043145e 0x29451d820d0f36 0x5bc73f8a591442) (w 0x22b48ae837a830b 0x13bc55186ef07aa 0x1acc5b3890319da 0x5ac07f419194a2)) (q (w 0x2340b6852303d2 0x44481588b50872 0x644098813b2156 0x6144e28b07019e) (w 0x29451d879b13fe 0x39fc52c85b31b2a 0x1c9c510816f041a 0xa41a740ff9c92)))) (q (q (q (w 0x11241998a8300ea 0x21461987f7102e 0xcac20d85b3164a 0x1acc11f872f0706) (w 0x3f6c4f94029819e 0x3fc3428b0700eb 0x44e089820c8263 0x14ec2168d4d00e9)) (q (w 0x434498407581fe 0x1d2c1d6857700ea 0x3fc46688890e9a 0x1fc7a04075805e) (w 0x43608081110d36 0x42cc7f68ea5025d 0x16cc089412f82a2 0x41a436f810d025e))) (w 0x2c1c0988075153e 0x3ac0ff0e5e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,15717659148632993046855689),(2,1805979735667294212),(4,8523427206779433664659),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,15101255881),(14,16644874441),(15,38387195256940211869229097),(17,7220817623877865971232550217129990),(18,1966243),(20,228690854600884739932542069030617400909848),(21,32039854985043497856811029),(23,1253428),(24,7564011834922329342097),(27,633902378470248624474554032338),(28,139100771557428),(29,107603732989098573951705156),(30,16175112393),(31,76472749431397802812129414),(32,84121834545192),(33,15369576601),(35,15348082927576656674823),(36,1139537709519003701),(38,125907571548307),(39,520008283728189314039484319294952101789772),(43,314474553079777631738553622560),(44,1031442525657808948),(45,8191210140627507470471),(46,138555109974217),(47,1783485376896278532),(48,1416267480067650669642629548929010109623017492),(49,240188780772595860250367836180),(50,936859236566360199),(51,14161658060),(53,10330320810210796642311),(55,2072801),(56,18135842833758628912242693),(58,9187239741165545594983),(60,9408960995957629272224),(64,1022576859423557065249462099972),(66,314474553079777630087809523753),(72,87971199090704),(75,38387896287281850947977286),(76,141303955308640),(77,8376949633909195151582347344945156),(82,2040039),(83,114859316620756203868667949),(84,614084758006532751171349880980),(86,986374639990210692),(87,15237582622516214161430),(88,77380587633869427754631340),(90,2039920),(94,76473413554704757569093789),(97,15237582629110666403887),(98,510088727061914898414886371472),(100,8228216244607288656005),(103,1376296),(106,7674638256168252833927),(109,1012719580152844824450391343129),(110,57729417890313586323169300),(111,15237582622516415488022),(112,3925312291963820732886496538083335138504343577),(113,34712080154089011998579407579641958084629661843497),(115,38388006967746293205024828),(116,31133566345106709893292054),(117,2150173130585465920230045904109596),(125,16711360624),(126,15237519568273341603919),(127,16711360636),(129,631416521395998294261552521268),(131,10000425012),(132,9371707185752945401982),(133,1148555360107741359),(135,2031845),(138,86321663090740),(140,21104030014092485154350856367713730626),(141,10000310324),(142,5756068780064155664437),(144,37783433354930146722947097),(146,279807093602106553326165458961),(149,1540282755446136851),(150,14020471320668671541269),(153,1117010915356762244),(154,89462023455653181838778389),(158,16644644964),(167,124826276857168573766492182),(169,10330568516987066195975),(170,911196410071675537309932265496),(171,38387896287285699708321854),(172,138001326964788),(177,1044931881580167208),(179,136903627784345),(180,1080973871396167761),(181,9298167940976811319452),(183,16711868569),(189,5172559208745083154613084496306308),(190,118210050556051),(196,77380661420817132471812258),(197,16711983144),(201,57430950030624209373372557),(203,131951932645510),(205,1126023616599310493),(207,105016045355165),(208,12987016787981905403921),(214,1139547608681324701),(215,7674638251220450508936),(217,118209782161543),(220,67101913865685123478986894),(237,10367579129515149041681),(239,139103322169497),(241,1013423728363749521),(243,824245053740425329),(251,32644723813277031559536645),(254,8560329705974398378119),(255,16711950505),(256,77077507516134644034109574),(259,32644797613767974040477737),(262,14362550358),(266,10773132750418941878276),(267,115462211084421),(268,95119098552372),(270,13577312601638340780073),(271,92919806599220),(274,95118829854772),(275,125905692565556),(277,15385147560757058314260),(278,774711505958502453),(279,17047003262),(280,1026915284316102788),(281,1143998427991965822),(282,1026915284114505781),(284,38388006967746293205286972),(291,10847144917140509089798),(301,1148554259388358860),(303,72544072541029185182908548),(305,1035923583082487942),(306,93093191757563243895644213),(308,38388006967746293205286953),(309,314470623701919972427928248345),(310,30528992813381748808384517),(312,314470925933356879279032705049),(314,10920688686960707051525),(319,824254400864469142),(329,118210788663431),(331,2576175538829649066693219569819701),(332,1153045214095057056),(334,9408924972660920082594),(335,38388006967746293205008432),(337,1153060608935755995),(338,140752589643936),(339,102266259734690),(341,1603336999258169389),(344,37480611401557445557133340),(346,115465624213973144219402310),(347,21103705478202829551900480125868154935),(350,9408970012502665863330),(351,131956026753228),(353,140754602909886),(363,1000349550337257283003001471029),(365,1052357243690982082456530075695),(367,123708817088660),(369,140752589668509),(370,36876222449883555029352498),(371,9445872497403912011936),(374,9445588744786985230388),(375,76775645027646455489872070),(386,309521886043794948979329105940),(391,8892321532763677368468),(397,9445818460806594502829),(398,118210654445701),(410,37783433282871452972195881),(411,12282388532),(412,12550823988),(413,12013690932),(419,107598382906348208862437427),(429,103366039732276),(430,103366039601204),(431,97867541938228),(432,846774597487591476),(433,103365100077108),(437,38388006895661207014055961),(438,1031445275578392782),(441,1026936177184374916),(455,9408979020803647176866),(456,986391683225854100),(457,14508622630536774728990728),(458,1040449725516685447),(459,981889732597473426),(462,14020088513050473570349),(463,1022421581635739802),(472,314468808837270880602240155676),(475,1080985970789654685),(476,139100771729555),(477,842263300809064500),(479,12684992564),(481,16980090932),(483,139104395477152),(486,139100905906228),(487,1139542662422175796),(488,13134545706772720951337),(489,1966192),(495,1126003273486491802),(496,35561068079107432087209217391078809742),(505,1148522920622260386),(506,9445881516149313994914),(510,70126220915305778919956615),(511,105015642824756),(512,1148541614467686553),(525,548888),(527,17614360255194815450199064448174727207),(528,16712081637),(529,126045163959114853190877234),(530,1022608598670229526448183894038),(531,896305396087570564),(533,124804368744580),(535,178125984538628),(538,9408924972109419585698),(543,981897979001733253),(545,16711745632),(549,108210888628097960200814670),(550,1468229558850871302),(558,122060220784775),(561,1035941177416278150),(563,1031429330310545460),(567,314470019017608721424500105241),(568,11437445226701668032534),(577,126035128867287808038314025),(579,15053020595190753755202),(582,122060220711059),(586,38387195256937462955900969),(589,567611759503734255397161606097245829398557),(591,7464808181607925262507409217552425),(593,114860939934234693262360653),(595,11363649242107861958661),(602,11363649242107862130708),(603,479136350120297425260026517543042636890116),(610,1657386792527716423),(611,13577312605488510918735),(612,108211847827261846859669536),(614,2251609936497299083896645445173292),(632,1603336998922854436),(636,9445818456958974943392),(638,125357748543540),(639,1080987620258488521),(642,17114554525),(644,72845344589573134576918664),(649,1540284404982276118),(650,37782510923150869070585881),(654,1540282755445891091),(655,10920936384940078211079),(659,140202431144134),(660,7932987261437885997188),(661,1017935026518900883),(663,12684861492),(664,1148555359906676897),(678,127008492937417),(683,999917328870719671),(692,8276094665860639745236720230613024),(696,1017936126030790834),(697,9150575962989415014534),(698,144295842390971137499199812168315419279364),(708,307041169708493860410606764060),(710,1261025489527685125),(714,8855342466876885360772),(718,463918594066161671),(719,1540300897656692758),(733,17614218290707897049534109230584750124),(734,1117025213370474697),(737,932349587209011350),(759,15385134050510213914643),(764,940937797626638517488289628182),(765,139104395952301),(769,14429659284),(774,15436906723),(776,20771337599837721755952508793843449885),(779,13134644792563807584292),(781,9445588753034866213039),(782,886463600268612827217258004558),(791,13208377720165357707305),(797,1085495067304075400),(798,3763487110844574400551),(801,8052809885368284702762095335383058),(802,140202162233491),(805,9445881510652964102334),(808,118211393167513),(809,37783433354932895636430868),(814,1031445275578351822),(816,1085494519158989007),(822,8117364618637226418316),(826,33854018585804027585839148),(828,7181353014),(829,15237433991081509568537),(830,103367843486942513972305945),(831,11437553313092724973609),(832,13577366650333441073200),(836,111234309995293603084910637),(839,6936898554770341732061924385153049),(841,37480832969660160073408558),(844,14362132566),(845,131951194325124),(846,140204713058509),(852,1135039063399366828),(853,1080994217999302828),(855,138554371768461),(865,13503584176538181550119),(869,1148557009375387855),(871,127008023109785),(872,1720444885033271343),(876,1080995317645164718),(877,103366039478324),(878,596758434119235748101247860910),(881,1008890439170834528),(889,136354543149262),(898,118209782268051),(905,10537312308),(912,1080982120351064196),(924,32039854985043497856811012),(930,8855261398235167637636),(936,1148549861475950740),(940,132506251968564),(941,8301971678658546483336),(949,314474553079777631738687881296),(950,115460348697398782632910958),(951,104465886683271),(960,7564070381717485133959),(961,42374172997506639345862977524197367940),(969,15385147562956551528489),(972,7464679435843839591967667626770448),(977,1751936540138848260),(978,9408965491310919418006),(979,1769950938648330244),(980,1139543208755478580),(981,1720444882952634419),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(985,84672462872628),(986,15385147558008749203476),(987,14429618245),(988,3514653),(989,3547445),(991,15369683030),(993,3252489),(995,3350797),(997,3547409),(998,7785431311701242953865),(1003,3514649),(1004,3547417),(1005,3219739),(1008,3350811),(1010,14698602646),(1011,3547421),(1014,968378385771577497),(1015,3350821),(1017,3252519),(1018,544756487405653023816368095368),(1021,34156139337704901708029969),(1022,3481897),(1023,3547433),(1024,1769972931565568044),(1025,14352044320389790793794),(1026,1783483730447679532),(1027,14499618272979467206722),(1028,1819512527466643500),(1029,1842030525603495980),(1030,14794766178158820032578),(1031,4612235513113841639501),(1033,140202162643145),(1034,15089657353967874932752),(1036,18135842874288826065534996),(1037,3121461),(1040,14056905428455328612372),(1041,16624574865262901811396616),(1043,3137847),(1046,3547447),(1047,12282257558),(1053,38388006895683748143300637),(1054,3252549),(1060,3318087),(1061,9408924967160140546100),(1062,10367642179909597126688),(1063,14942340130748496445506),(1064,124826092304153396034289690),(1065,14610298737421724516418),(1066,1878068121400131634),(1067,1896082519909613618),(1069,8892371093253386739848),(1070,9408771827179080302737),(1071,15237582613719651172374),(1073,3449175),(1075,3514711),(1077,12282208308),(1078,109960961769604),(1079,262472305979671133941301526556),(1082,1153045213423935648),(1083,14093884498193834295375),(1086,104465886789684),(1088,3514721),(1089,1143994578694602878),(1093,3416421),(1094,3449189),(1095,3481957),(1098,33249260523574189116170278),(1100,3449191),(1101,3481959),(1105,626470505333731004570659856520),(1106,210015244607582),(1108,1148541614467727495),(1109,1153054008510218385),(1112,136353871487108),(1113,3481969),(1114,115462211051653),(1115,1661881595122647120),(1117,124826092322162295106363431),(1119,140200014569524),(1120,1008886589873487968),(1121,38387453520365542569320489),(1122,76171514195260163705348244),(1123,3910993502292410744876),(1124,1153060609002791112),(1125,38388006895683750760792096),(1127,1715933587817988144),(1128,107605761626495690282967060),(1133,703187724824897537175839735820),(1141,10804756496),(1142,13134568224770857803817),(1143,519972560685190729869383577904118933987372),(1144,57126431012789236640964640),(1145,139104395477149),(1150,12987079838376689066064),(1151,3579078225696647258134),(1157,77378263042332079800164502),(1158,38388006882169101574660118),(1159,1639378441399312433),(1167,10537345174),(1172,13577312604388260651025),(1173,9445881516149850865826),(1174,8191340761509778399374),(1182,279807395833728110513388732462),(1187,440751388853116100960460701748),(1188,114859316620751259287593005),(1190,8117310575441093902388),(1191,51177427936563469212387987541813526534),(1192,14093884498193632993367),(1193,138546787024920),(1194,8302034753246343700625),(1200,66498668413960677508685877),(1203,1148550407003570228),(1204,127558852305022),(1205,4612122917624860950560),(1208,1153061707440677054),(1209,15975335260535250034708),(1210,140204712779959),(1211,140753662918813),(1214,136354073264332),(1217,1148544363515273416),(1218,4612122919274396745760),(1219,314474553079777631738687561757),(1220,38388006895679900456771609),(1221,1148541614467702937),(1223,103366375276596),(1224,100615381483572),(1225,1720506457818898526),(1226,9445557213542279782545),(1227,103366625956788304536084501),(1228,8338914727846705537171),(1229,100616321007668),(1231,8892371100950639263949),(1232,29319845686869884097708052),(1233,13208765033581937877033),(1234,2535603291982257610035363467460649),(1237,1153061707843297487),(1238,140200014692404),(1239,1491011),(1240,1612420616517640259),(1246,37783433305411991298613273),(1253,4612194980714644938793),(1255,9150431837905331732532),(1257,77380587633869427754893516),(1259,136349710737557),(1262,9408663734191759048854),(1263,8191250689517230866567),(1264,76473450466214450390384785),(1266,136349240836228),(1270,14430118095),(1276,11363649245956354228265),(1293,126457260597391),(1296,138555176222816),(1300,107599010140683813456879657),(1306,51510160965148391471071185977613787161),(1311,2576175537922622588514282166984740),(1312,1387177408666705956),(1318,11953832471272177737749),(1325,12618036870511105556559),(1327,1720444885033271358),(1328,7748727289405614060789395989651518),(1330,14430011413),(1332,28412966809682178847457288),(1333,14499438108649850052614),(1334,1135011021691519029),(1335,3383639),(1336,3383607),(1339,3416445),(1340,37782916796576829731733536),(1341,37783433354953239219109968),(1342,37783433354953239219109920),(1343,37783433323428041827393568),(1344,93394131737687874263891990),(1346,1071984270166614182),(1347,14093884498193834369086),(1348,9408979024651467956276),(1349,106389641527148872808505361),(1350,140202833797282),(1352,3468379716618840866835),(1353,29319919527919614054105110),(1354,16846127252),(1355,31133566403653505653219348),(1356,1396149973036736534),(1357,1153061709319864540),(1358,17114521753),(1359,3383679),(1360,3137917),(1362,66497856775238581174190193),(1364,3121521),(1366,11363757328498918924313),(1367,141303955292256),(1368,12819202210),(1369,10268885128),(1370,139100503179316),(1374,16644317280),(1375,141303955308668),(1377,140204712886324),(1379,38387896273767753061204000),(1380,314473646385412920766806753312),(1381,8597128604234179313716),(1382,140204713124072),(1383,17114521750),(1384,140754603163863),(1385,17248010364),(1386,13577312605488041173069),(1388,140200014823574),(1389,1148557009375043636),(1390,140200014921878),(1391,128103306002456),(1394,38388006895682650913603616),(1395,1040449725517078678),(1396,15101255833),(1398,120960373596361),(1399,11602029745596728857628841806401344117648094756905),(1401,140202162593927),(1405,138555177083004),(1410,564567156582745544206926979124),(1412,1153060608666992819),(1413,100617260679231),(1414,1855536379099480096),(1415,262470492037476332793191841836),(1416,103364630306868),(1417,12617670708),(1418,17114734799),(1419,7933005284632488460420),(1420,9408623198495906701364),(1421,100617260548159),(1422,1153060609606778932),(1424,14765711508),(1427,104465886789779),(1428,127005875388591),(1429,127005875339414),(1430,139102315061396),(1431,1044947826982305928),(1433,3416373),(1435,118211594494087),(1437,112713432014995),(1438,61146779985817524438604509915531132972),(1439,120959433859220),(1440,15385071001762416197637),(1441,1153060607592603709),(1442,3383655),(1443,37783101291044110716018729),(1444,10330361346456203501573),(1445,4612194978516762591264),(1446,38388006967750141026107440),(1448,38388006967750141495722032),(1450,10939973686),(1451,1085478022457639048),(1452,38388006895661207953580057),(1453,3121509),(1454,1391681012522254396),(1455,14020097521897922011165),(1457,112713432014996),(1459,110511187476625),(1464,16980582632),(1465,140748361179188),(1468,12282208403),(1469,15237433991081509568534),(1472,37783433377471237355864141),(1473,7261734054629727131314445433454662),(1474,12282282119),(1476,37783433305410893599178784),(1477,990902429477290097),(1478,1387141674270367780),(1479,104465886666804),(1483,140750910554128),(1484,8117414157133615865989),(1485,1148555360645005502),(1487,28412966863738020437475350),(1488,1153061709319962812),(1489,10920927384338698674214),(1491,762641190346958612566964084786),(1492,8855464076159572877366),(1493,38388006895661207953637405),(1494,120960708747316),(1495,15348254081409558028336),(1496,1148555905367113890),(1497,28412966809694825110355993),(1498,14429757573),(1499,21103786620225480697436294949592555564),(1500,140749300842653),(1502,1787965337157812228),(1503,633901471333153050184327233708),(1505,10330613552982870114321),(1506,37782916796576830470152224),(1508,119687567288493311217205314),(1510,3209972179399069605907),(1512,15385147569556373078084),(1514,34156213174251582665654304),(1515,34156139337732942207516704),(1516,314474553079809162983594713168),(1517,131956228079773),(1519,118210989957172),(1523,103366375375008),(1524,122060556394658),(1525,12986944728738600034329),(1527,10330424401798990340103),(1529,2576175538829833561149505236582446),(1530,77380661434356521609183406),(1531,1720444884026638387),(1532,250079908047615781915729231880),(1533,3468379716619109343251),(1535,15200680120022714261529),(1536,1044961022799282309),(1537,15385147574504980783196),(1539,10330415389651463372805),(1540,990895282853224595),(1541,62870636653085369849487502),(1542,66799645494767073151221893),(1544,140754603065569),(1548,16979828788),(1549,15503646855),(1550,103365100068916),(1551,905311496569036933),(1552,16979828883),(1553,3925312291963820732886496538083328540830539796),(1555,14020088513050473963612),(1556,123709756670112),(1557,38388006967749042118574128),(1558,38387896287284599256899625),(1559,1013430876867526816),(1560,15101255863),(1561,11474446833129337110566),(1562,8412152194057900466201),(1563,1661854653530554376),(1564,121509860581509),(1565,14430011540),(1566,104465886814355),(1568,132506252320928),(1569,9445818464106941358256),(1571,124825649622825273462874167),(1574,8892267488468502978696),(1575,14093884496544566927454),(1577,2040033),(1578,619038332069011620116506787893),(1579,1607853794636169276),(1580,11363757328497979400217),(1583,14430027926),(1584,1117010917370028164),(1585,8412697197792869286036),(1586,18135916674775919785852948),(1587,103915527094429),(1588,17114808545),(1589,38388006967746293205008422),(1590,16711983305),(1591,140750106149009),(1592,16712007905),(1593,7342628397935618048132),(1594,51512270585850958307763853447292944406),(1595,1153045214564819145),(1596,34156213174254881468891184),(1599,172884213875445638383925584918761343156265),(1600,38388006967746293204910118),(1601,5756068781163868618805),(1602,34156213174254881670037540),(1604,63473212974262819592171896764212158518),(1606,14765154356),(1610,66498484149187421605634182),(1612,30528992813382848521510932),(1613,87971199107205),(1615,702645114753835061),(1617,1148554809076801686),(1619,8486470657789723353222),(1622,14508622639543973983731729),(1623,125906027847732),(1626,140200014921894),(1627,309519165702297759903083995156),(1629,968374535937269895),(1631,37783433377477284535599152),(1632,8560320698771720708229),(1633,636364051308904352987741225012),(1637,38388006967749041380261936),(1638,77377155985465733974646885),(1639,14020088508101261893661),(1640,1085478021853487239),(1641,544750745008009854327788241032),(1642,1153061709319864372),(1643,1612349146651205670),(1644,11007139892),(1645,945894395627069980082441085022),(1648,66497856797758229383905413),(1650,314470925933361357588751745032),(1653,77380661380308926490812592),(1655,1080973871395774505),(1656,1153045211477541026),(1658,8681183309035657821822893972201492),(1659,16979877940),(1660,4612122919274396909628),(1661,15385147566807594008612),(1662,139100905914530),(1663,11363433067675876794373),(1664,28412966742131483441569812),(1665,767560909431238124700080373782),(1666,100616052613268),(1667,1720444885033402430),(1668,936859236566106183),(1670,1139528913761910897),(1671,9445881505701738938530),(1674,16980582625),(1676,2150190453584585897409895756611588),(1677,307041169708493862060008423452),(1678,1031446924644434117),(1679,102266460979345),(1680,12987016787980898795549),(1681,14647012062339038109700),(1682,108203546837467422882455593),(1683,123314603042287727034376258),(1684,122060220735623),(1685,4612194980714175078429),(1686,13208364209366676987945),(1687,84628386433217747979804692),(1689,3023129),(1691,1148544912465666193),(1694,136351925542928),(1695,8043748802220925706402),(1696,122408425186410819356295234),(1697,614071458125209349542170599505),(1698,4612194981816908029997),(1699,14429905074),(1701,29319661129369800717606937),(1702,13134644792563942072388),(1703,12818825270),(1705,10330613552982870097937),(1706,4237311749177297981555786200275051154778791982),(1708,62568921720526574835605640),(1709,17114833111),(1711,1720444884026351671),(1712,1387137825576951828),(1714,139104328851662),(1715,140202162667718),(1716,11400231966485950660616),(1719,2576175538829722844657364599341076),(1721,1148536116574019785),(1722,9445881522749135503548),(1725,15385156583353502965820),(1726,136354408882380),(1727,1139547059596632247),(1730,16711123040),(1731,13208440776058035019846),(1732,1153061704957296797),(1734,13577366650332836921392),(1735,62871559003799854209179781),(1736,140204712902839),(1737,140203907317905),(1738,16711950460),(1740,84628386433217748785111057),(1741,12987016787981905797152),(1743,132503634845858),(1744,12281241623),(1745,14020097521898996146236),(1751,208915598762076),(1754,1711436584052031547),(1755,1711436584052023325),(1758,1117014218254172317),(1760,342311506240749574),(1762,1148550411634589886),(1763,77380587624830883626475607),(1764,38387564223370526038982704),(1765,14429184023),(1768,2040049),(1772,178126320082948),(1774,1603340847884836932),(1777,1135030266232430748),(1778,8523364146487838040226),(1779,139104865722574),(1780,14020088513049668231213),(1782,824256599887757474),(1784,14429659272),(1785,127008023060630),(1786,17114521783),(1789,14508622630536774728974344),(1790,9150584977888808198276),(1791,115465402853036562720612384),(1793,1720444884026376251),(1794,9298167939327006572692),(1795,140750106321072),(1797,3456759802610970293228846808983953707041439748),(1798,8892262985418631422092),(1799,74961075566961964667256977),(1802,968389382095954055),(1805,9408956502805040406663),(1806,122060220711062),(1807,108207052178234428816678950),(1809,1117010918779699332),(1810,1044949476249747589),(1812,34155733495824480477560849),(1815,29319919473846178935898120),(1824,6530877071554545590414),(1825,118211594543305),(1826,8560226109437932347527),(1827,7895909108658213396501),(1828,2072825),(1829,20771337592410081520240228793716146205),(1830,136903559970902),(1833,115154353777909426801123369),(1834,178125984538633),(1835,940928126220081600452744232982),(1836,1720444885033402462),(1837,1076486768202145926),(1839,37783433354953239218593817),(1840,16712081640),(1842,14020097521898996146268),(1843,38388006967749042118557776),(1844,123615100264526885496700934),(1846,87971199107219),(1850,9445872513900143747292),(1853,1035941177416278153),(1854,1720444882952609847),(1855,2089209),(1856,1540298698834763798),(1858,77379554062195316216356965),(1861,14765236371),(1863,124828342955560721980309591),(1865,8486470663288422318214),(1870,14093884491596093440062),(1871,140204444524745),(1873,14093884498192760496175),(1875,37178048044889095121666070),(1876,309514329740872988338164072470),(1880,8191210140627306176654),(1881,140748361277585),(1882,17114833053),(1885,14093884491595489370191),(1886,33249260510085932839911446),(1888,38387896287284599861264464),(1889,14765711556),(1890,1153061707238883485),(1891,855787295776981137),(1893,140204511797470),(1895,38387896273771052065546287),(1896,118210789040263),(1897,1603340847884836900),(1899,4612122917624860639254),(1902,125908712800453),(1903,14765670533),(1904,12987070831176628543513),(1905,32040297760945562395926534),(1906,84628017354219986402648089),(1907,38387896287281848330412073),(1908,9445881516150320775343),(1909,120959769223301),(1913,123708548292741),(1915,10268885140),(1917,1040449724912705683),(1927,140754200338633),(1928,118211594543254),(1929,140204444623049),(1930,139102650605716),(1931,8276163990502839726534314276036674),(1933,14094540948),(1938,4686036006804967374915),(1941,14899929286),(1942,122060220809351),(1943,14899929223),(1945,1040453574143393927),(1946,118211594215559),(1947,34156213174253781957345348),(1949,17114800360),(1953,13490135175),(1956,1387141674270367764),(1958,103915527094324),(1960,1144046262788145329),(1961,139102650998985),(1962,12987016787982039588881),(1966,138003609215111),(1968,123709152272532),(1975,1013430876330598560),(1985,131957302001805),(1986,120960708747417),(1987,8191250689517230932103),(1992,1035949974515990728),(1993,125908847091913),(1995,110511187476613),(1996,122060220588185),(2000,905324141154082951),(2004,2576128490155799620174094440783916),(2008,15237433991081979469849),(2010,1026935627428962436),(2012,1117003217700716560),(2014,124809670926537),(2015,131957436235919),(2017,1711436585126060123),(2019,12282380454),(2022,881497936505247464562423439365),(2025,125908511432852),(2026,9150490364358582894632),(2027,138003474841748),(2028,4686022490505305563183),(2029,16711983273),(2031,2941237),(2033,3984960646211910934569),(2036,140204713033911),(2042,900803498021822473),(2043,18135842811238431282331656),(2045,1144046262788169905),(2046,10920981420936351916049),(2047,15385071001762416369684),(2048,140204377366732),(2049,38388006967746293205270608),(2050,9297861653862831333392),(2056,2576128491667288936085707345477676),(2060,1585320401457225760),(2061,8781650092566125265071),(2065,19948751844240868136501252),(2068,262474421489161483201370275844),(2071,990906280721301637),(2072,11437373172956055117849),(2076,968374537145335961),(2077,11437445230550093045801),(2080,1013431975908999325),(2081,309519165997544756919495245870),(2082,89767428043307229095829545),(2084,14765711493),(2086,1603336999258267693),(2087,1387141674538803220),(2088,69520835587228885514117270),(2089,279808000370424893023302664236),(2090,14765416596),(2093,140754602655920),(2094,15089828501747556081668),(2096,1711436585125765173),(2100,14093884498193834369118),(2101,12987070831177568067609),(2102,7674638256168252801037),(2104,1612345298024652847),(2112,10920792269752002215943),(2113,1765480327390117934),(2117,37480611392548597035008028),(2119,631422266376491896438263136413),(2123,7305658333200229924999),(2125,14610330271413866733609),(2127,1022608294668062850242652594198),(2128,1711436585126035507),(2131,11363433064927097757716),(2132,13208364209364596613161),(2137,10805313560),(2142,104465886920839),(2147,136354543165644),(2153,1022608598670229528097451335705),(2154,1603338098971279396),(2155,26296350433634148407255060),(2156,140200014921751),(2159,3800421130838347161625),(2160,105015642783906),(2166,1400689311288639550),(2167,100066363441206),(2171,136351724003460),(2172,76775645027646455489609894),(2173,936845489248256140),(2177,12655038453846748413990),(2182,136349710737540),(2186,5756068777312087449624),(2191,34155954870289456265691158),(2195,1116971880009179217),(2196,418872699906048006),(2197,1148554259522642124),(2198,1144051210187161700),(2201,2150158273491163044391430960373764),(2202,631424986754742959875395158166),(2205,1143998428126150782),(2210,421971072473048145111643598972307040837654),(2211,8276094662233603991441755194736706),(2212,12987016787981905371153),(2214,77380144848956864352297136),(2220,7637857366808617689224),(2221,124826276857168573564903465),(2226,1932095923027591238),(2228,56825601668094157741260933),(2230,1121524412534521910),(2235,1000348642941646050462498267156),(2244,15237582624166085640230),(2245,8560329707621518287023),(2249,9445872513898667016349),(2250,14093884491596093415511),(2252,16175145191),(2254,60147527905544420282515464),(2256,100616052613256),(2259,15089733919008555704326),(2260,77380587633869427754893521),(2263,38387564236863727164506116),(2265,13208364209366274596947),(2274,12617996335915704442950),(2275,120960373203097),(2276,1044949476249731207),(2278,3468379728164182761491),(2281,12618036868861837647879),(2283,1040442027123286151)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2743052 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34148d0876f0dc5 0x314c4db83e7136e 0x27c2086c1512166 0x3d22089ca150086) (w 0x4b65998a77025a 0xdbc854854120d1 0x1acc412889711be 0x314c089412f847e)) (q (w 0x3fc017810d168e 0x30aa086c075019e 0x44e2d980290ce6 0xbdc08981670419) (w 0x54409683a1081e 0x1acc46183d50e5e 0x3fc03a80cf03ba 0xa2089c02f021a))) (q (q (w 0x148442a820d0cee 0x1cbc0a881130a32 0xcac086807501fe 0x111462f4029805e) (w 0xdbc854820d023e 0xa44128897025e 0x3fc017832b047e 0xa603a80cf0d66)) (q (w 0x44e4dc80431365 0x247c60f8fa10e89 0x4b6021893703d2 0x79c0b48cef1699) (w 0x2d7c089812d1262 0x16cc46f826914ee 0xa40b7820d12a2 0x1acc03a80cf021a)))) (q (q (q (w 0xa636f80ff005e 0x2445b381110b29 0x1d605281dd11f6 0x33a048c5831515) (w 0x285c086c1ff1396 0x235c44080750122 0x1b7c01783ad1b46 0xa40218a2501fe)) (q (w 0x307c2ca4075814a 0x24e4048c1e9123e 0x29401486df00ea 0x24636f809080eb) (w 0x285c2d9816f0419 0x24449c83ad021a 0xbc0218a2500ea 0x27d401480ff014a))) (q (q (w 0x329a014c029014a 0xa407d40759976 0x7741d682648053 0xdbc08f891f128a) (w 0x3fc017832b047e 0x39fc0528029147a 0x246067881d1052 0x30f464d876f1105)) (q (w 0x353c0ee81372342 0x4360148e7f138e 0x44e0868fdb0121 0x4b61d685830ea5) (w 0x4b44a281e90211 0x235401787270132 0xa40898a310d0a 0x26607f80fb1cfe))))) (q (q (q (q (w 0x24604c80910219 0x28a451880431401 0xbc07f80a5147a 0xa407d8091111e) (w 0x5b2048c0cf1cfe 0x7740148e7f0466 0x44ec0808ef68133 0x26403f808b1106)) (q (w 0xa60148e7f0122 0x33a03fc289019d 0xe04701409196ae 0x3d4c01f8d3e8133) (w 0x399a01fc4570a42 0x2a6207dc68b0afe 0x9a451640ffa1da 0x295c5278a551472))) (q (q (w 0x17442eb82be8213 0x44e6e8869a821b 0x13fa097c665019d 0xd041dc41318a16) (w 0x4ee3bf8cd4826f 0x3e420b3c5d908b9 0x784668416f814a 0x6460ea8780830b)) (q (w 0x1ea20cac117087d 0x12244cf419999ee 0x69e2cd8954833b 0x2652085c3ed0215) (w 0xf446241a983d6 0x6ee19b8dec836f 0x9fa0e1c1fb1299 0x1afc76741c7905e)))) (q (q (q (w 0x3960728998839f 0xaa0e9c41d0e71 0x754552402b883a 0x7a604f8c0c83cf) (w 0x64a0dcc1d70371 0x540814193833e 0x7be35d8bf28207 0x3120fac1e10fe9)) (q (w 0x15e45e240c587e2 0x7ee2068cc283f3 0x127a0ffc1e119a5 0x120c3c942058d0e) (w 0x8a633180ce8443 0x33a119c313019d 0xc5c0674241862a 0x86e10d80ce848b))) (q (q (w 0x33a10cc219019d 0xc7c0674249860e 0x98619080ce84bb 0x33a132c667019d) (w 0x193c06742798c92 0x9fe32a80ce84f7 0x33a140c323019d 0x9f406742898616)) (q (w 0x24e04980ce84fb 0x33a04ac095019d 0x21c067408b8116 0x1ee03d80ce810f) (w 0x33a041c083019d 0x92c067421f843e 0x93612680ce8497 0x33a127c24f019d)))))) (q (q (q (q (q (w 0x94c067425584aa 0x88e11180ce84a7 0x33a047c08f019d 0xa14067425184a2) (w 0xa0e14180ce850b 0x33a145c28b019d 0x99c13140cf850e 0x8c6133823084c7)) (q (w 0x19aa116c2670459 0x99c334428784ce 0xa3645288ee84cf 0x8b2148c46710f9) (w 0x8b630f8623058e 0x18e214ac2610515 0x1a6c3628969084e 0x3982154c8830856))) (q (q (w 0x94c1bd42298452 0x103c1258c66855f 0x52c1f38b5506f6 0x9ec15442b986ca) (w 0x44c4f242a98d36 0x6429082008593 0xb2e13084168403 0xd3a166d0192051)) (q (w 0x8607c815f0042 0x1fc1ba821b21c1 0xb5612882c8859f 0xbc639e83c92325) (w 0xbce05280291235 0x9161228289054d 0xa26472889d0569 0x16945968e150ae5)))) (q (q (q (w 0x94c65a42b58a42 0x4c00682c8860f 0x1c74530400d802e 0x47c1bd837907aa) (w 0x2a7c5378253213e 0x8863428220802f 0xdea184c0411be1 0x41420a6c251029a)) (q (w 0xc2e2908c5f1e22 0xd3a188c1010591 0x34fa189c0f3065e 0x317c306833f0ae2) (w 0x14a46f285511182 0x38544ac84390862 0x30e477543158a42 0x149c2c9817a862f))) (q (q (w 0xb220bdc813062e 0x994394431f8286 0xc8e7898a1c8643 0x18fa01bc521006d) (w 0x3002193c45904aa 0xcce13c860b0446 0x212149c4570525 0x5242d58553088a)) (q (w 0x30ea042c5211e5e 0xa1c39443418882 0x16ac11b8e1e8687 0x2d1454f8cdb0eda) (w 0xcf416743458d66 0x8cc1248235054e 0x9fc129828b00fe 0xa2c19e824480ff))))) (q (q (q (q (w 0x3b441644235a072 0x2ed44cd424598e6 0x3f7c6c342cf8236 0x11dc1328445096a) (w 0x1c6c116434b88fe 0x308408b82c8845b 0x148474943559e2a 0xd601a831c86af)) (q (w 0x1c141bb82eb04c5 0xa9a0a2c33f028a 0xfcc19e837b0496 0xcfc16a42eb93ba) (w 0xa9a16acadd15b2 0xa450f431d8492 0x94c13d828a86b3 0x1a0416e8ba286ef))) (q (q (w 0x200484142dd85f6 0x1a144a4906106fb 0xe0e5ed81e686ff 0x121a1c2c3a5209d) (w 0x410c3458a411cd2 0xe2e18b82c8870f 0x196c21b822d0a65 0x1a441088612845b)) (q (w 0xe361d5869118ae 0x6ea1ccc5b323a5 0xe6e1df8f4d0496 0xa521dac3e90299) (w 0xee6041812f04a2 0x42c3b986c504c5 0x1fb409f8add0e32 0x2546f8410b87d2)))) (q (q (q (w 0xef6097914c812b 0xafa055c0ab0981 0x31a21e0c64b12e2 0x321e5c3070e32) (w 0xf8e200898b1306 0x5400580110591 0xa9427c800c8017 0x173400640118532)) (q (w 0x162c0984015854a 0x3214cc6010bfe 0x21d414c85cb0b82 0x310400a8600854b) (w 0x10404582c887e3 0xf3410c898e8083 0x3d7472d854e8117 0xf363ba87770e2e))) (q (q (w 0x35c05180b7057d 0x2ec00640a381aa 0x8cc1248b18816f 0xfce1f781d7081e) (w 0xf361f785db0799 0x10543a182330639 0x2c546431d8eea 0x15fc3a48b3c87ef)) (q (w 0x8dc14143f98af2 0x6c0e944018406 0x101612e80ce8037 0x34821f9c52f07e5) (w 0x17540064409839a 0xfb43668ee91886 0xfb63c48ceb1e9a 0xaa21acc359122d))))))) (q (q (q (q (q (q (w 0x362154c083011e 0x2860ea80a10482 0x95403d8149212d 0x33841b0424188be) (w 0x15fc6cd4115822a 0x319c3a183de881b 0x3441868d1f036a 0xdf2068c1d7035e)) (q (w 0x6d61b8836f0662 0x36d2198c02f1231 0xfc79543df874a 0x960128f53021a) (w 0x1ee03d80870d35 0x3220cc8b307f1 0x277c231441d8b22 0x130c00644279436))) (q (q (w 0x2c5c59d8d3e8853 0x2c409831702f6 0x10ce3c582e28857 0x10fe3908b270591) (w 0x12bc29a8c951905 0x11ec23a83fd011e 0x10c429084551be6 0xf9c0a644418016)) (q (w 0x8d43828040829b 0x35a11ac27b04a6 0xa040ea8509016e 0x2c0ee83c6816f) (w 0x7561258cfc81af 0x231a13dc1451105 0xac41a7428185c2 0x2c11a42b1869a)))) (q (q (q (w 0x239c6ff84c8846b 0x2402170c885113e 0x2de2de8fb9016e 0x2c1c7869d04b5) (w 0x35f401f8e2284b7 0xb221e3cf531dbe 0x113e2908101072a 0x396006860d01c9)) (q (w 0xd5c7888f531f26 0x14846418c9f023a 0x15cc5b1897c88a7 0x148470d8d7302f6) (w 0x471c491445b8016 0x6744be445d8a42 0x174c006419d8cc2 0x11862ec8d1c88bf))) (q (q (w 0x28c44e3832b152d 0x2fa42308ec288c7 0x2c8476f845288cb 0x512235c0a50a42) (w 0x392236c0a5001e 0xd5c7888f930862 0x3b7c64f8c83023a 0x2942908ec31642)) (q (w 0x47661889c281cb 0x462c1118cc1019d 0x182c0fe90f90592 0x14d2067c25304f2) (w 0x2a7452b41fd92c2 0xbc42ec800c8447 0x3b0c2358791035a 0x6b6005857717d2))))) (q (q (q (q (w 0x7a13cc3e50c35 0x230a178cfe31686 0x55a1f2c6b307aa 0x9e415341578d66) (w 0x1d8c38c873f0d4a 0x9e600587910ebe 0x11ae4e282691371 0x65c239cf351709)) (q (w 0x11d629085771642 0x28dc515826b1381 0x2a5c0428a2e88f3 0x26ea241c46b0656) (w 0x120c51d8a25196e 0x29423a846108f2 0x3b0c2168be90b56 0x394590819701de))) (q (q (w 0x244a23ac00b0aee 0x248413489191f26 0x29423a891b124a 0x2fa42d58dd1035a) (w 0x27ca23ac00b0aee 0x27fc4fb89b3052e 0x53405283d313ea 0x65c23a83210316)) (q (w 0x2fa459080e50b56 0x2c6e881ad0aee 0x52c0eb890a835b 0x2c3a23ac00b07ce) (w 0x358446744798756 0x28f2241c68d073a 0x2c232446388c6 0x1c8c218828688cb)))) (q (q (q (w 0x11942318785021a 0x3bc08984731ba2 0x3b7c0728e8b085a 0x14845f48ec31642) (w 0x43600580a50aee 0x118e73f83211401 0x5741d284190fa9 0x994395441998ca)) (q (w 0x6b4086846288e7 0x6b600588f2821b 0x14cc76f8de508a5 0x114e00585211642) (w 0x33e06782530e09 0x4de05c8137054d 0xf1e0058521078d 0x4342bb846393fa))) (q (q (w 0x94c8c48a38890b 0x28409b448b846e 0x3ee412e8e0f1a86 0x139c27789fd1202) (w 0x3f52050c00b03ae 0x94c03f8705011e 0x67c0e041378016 0x27f20e0c1751812)) (q (w 0x160c4a0848f876e 0x11d44e144918b56 0x39645db8a5e88eb 0x21e453b8a9f073a) (w 0x35f224bc72f10f6 0x27f41db8e0f1676 0x2a7c4c943b789ce 0x2e412788cd05ea)))))) (q (q (q (q (q (w 0xe84633819f1b46 0x2c12e824103ce 0x2e414b8a388173 0x3d54480810f145a) (w 0x278c5218577092e 0x160c4a085790afe 0x25042488475149e 0x70205cca550b06)) (q (w 0x67e00581d70286 0x29520e0c5ab091d 0x43450f84850922 0x3d5475989008483) (w 0x248c4f18a43092e 0x2cc72042978016 0xe84480841503ce 0x1a1410589cb0ff6))) (q (q (w 0xf9c0a5810f145a 0x160c4a0857703ae 0xa5c4e1800b149e 0x25042bc857f0482) (w 0x2e45278a550b06 0x248c24287650f42 0xb2205cc10d143e 0x2c4bb42419a52)) (q (w 0x67c58b8554852f 0x18ea23ac00b1dd6 0x11d46be8b3b1faa 0x11d6775812f1162) (w 0x2e6404f808703fd 0x68a043c00b03ae 0x4140ba8c090326 0x27f20c9c00b03ae)))) (q (q (q (w 0x75c15c41ff88ea 0x25042bb81fe8573 0x7fe50f8a550b06 0x27f2248cf870aad) (w 0xf9c24844999dd6 0x3ccc51c826b1386 0x148424c88b10592 0x43c51681d70dbe)) (q (w 0x12462bb85831282 0x12446be8aed13f9 0x295405c81ff0a42 0x15dc50f8923090a) (w 0x12e462a40b9821a 0x68c38c871d1afa 0x5d40be80ed033e 0x2e4082814316f2))) (q (q (w 0x160c4a0857703ae 0x287c2428a550a42 0x12644a040b9821a 0x287c2428a550b06) (w 0x3872076c577021a 0x75c45882c91f0e 0x4162ed83ef0c8a 0x5d61da83e9087d)) (q (w 0x2e452b80ed0209 0x121452a85831282 0x359a05cc10d143e 0x17141b640ed8856) (w 0x3cb40cb41058b7e 0x37f2086c5210a6a 0x2fa20bec5211dbe 0x17240cfc00b0aee))))) (q (q (q (q (w 0x2c5f440b98172 0x1a0c3028c788347 0x111401986270c46 0xce21d8e2508fe) (w 0x14d476f83090621 0x2e40ffc5770a42 0x295c1f284268613 0x7740b384611c46)) (q (w 0x270c5278a391ab6 0x28b421e80430366 0x6cc4e1832b152e 0x113c21682c91472) (w 0x3b7c29980ef0202 0x2e42bb85210a6a 0x3c42188c30914aa 0x3b7c2998edd0266))) (q (q (w 0x15dc73a87170e7a 0x32644e1436d8f2a 0x10b451c81b30c0e 0x3bc080844f0592) (w 0x148429a8edf0a66 0xdb451680b90aee 0x2e452a831103fe 0x160c7c2894083ff)) (q (w 0x2e42bb8a1f03fe 0x293c0f790a883ff 0x1e7c22283d70e9a 0x23642ff85552076) (w 0x1eec0828a71168a 0x7c7a48a2d102e 0x1d452b89c30e5e 0x113c09983e31472)))) (q (q (q (w 0x106c2bb80ef0222 0xeb418481f102a2 0x77c52a80190afa 0x4203ac1ff0172) (w 0x1d429a41df8f3e 0x3e1203ac5770a42 0x2e403a89410aee 0x27f203ac0b90052)) (q (w 0x2e629081fd15ce 0x1a140ffcf931459 0x1eec46c812d13fa 0x4de09b89fc8613) (w 0x4da067c765019e 0x23c0b141378666 0x3dc1848f4882c7 0x4640ff4309875a))) (q (q (w 0x290c03a853d13fa 0x37d452b41ff93c6 0xc244e18a3903fe 0x2e42318a55149e) (w 0x2e64918941143e 0x35942908e4313f9 0x37d44e140b98172 0x4b446c87bb1e92)) (q (w 0x28b408c868514ae 0x14f451c89fd003a 0x3dc4f18a4300ea 0x1a1409e41ff875a) (w 0x1eec46c812d13fa 0x4f61d680f71e92 0x33c52b813702e9 0x29540ff813d1386)))))))) (q (q (q (q (q (q (q (w 0x287c49189410172 0x169423140b9949e 0x8cc12481c6819f 0x2e209bc2b90296) (w 0x70456340cf819e 0x293c359872f00ea 0x2a1c55083de82eb 0x16bc2da8fa9161e)) (q (w 0x3ec733876b0d1a 0x744480825d076e 0x278c521807502ea 0x28e43978a4f1fb2) (w 0x35f42e9844081f7 0x3ec4fe854d04fe 0x287c0678a550172 0x176c24740cf9246))) (q (q (w 0x33e0678a570172 0x2e406781371385 0x2d1416d91768173 0x1f3c3ea8b3314e2) (w 0x388a067c32b0fa2 0xfc07dc5bd1c4a 0x4bc1e38d7d0b22 0xfe00589fd1ea6)) (q (w 0x25f435083bd13f9 0xfbc58a892b0586 0x29545ac8a570f12 0xcac4a08261007e) (w 0x754208403f8016 0x58a09bc00b06f6 0xa9c10d89fd025e 0xcfc19e824b0592)))) (q (q (q (w 0x5341f38d4706f6 0x270c00582610296 0x2e44918a1f007e 0x58e5ae8f48807f) (w 0x5d62d185930019 0x168c2c98d3f01f5 0x27f4005812f08ea 0x201201fc03f0172)) (q (w 0x3205cc3a50756 0x116c409817b0b46 0x379c12d40fb8016 0x35f42a6417b8d96) (w 0x205c5a28d251472 0x74516832b096a 0x153c0648c608383 0x16446b28d3f1e22))) (q (q (w 0x295c0e089c308a6 0x34ac52a80251ea6 0x3dc4fe801d145a 0x293c01f89231282) (w 0x19b2064c00b0a42 0x390406680bb17b6 0x3bc0e040cd8016 0x3d4c59689c314ae)) (q (w 0x148452782b5004a 0x15345b18d7c8383 0x4644108a3901de 0x290c03a853d1cca) (w 0x74516868513c6 0x71c0768a56838f 0x28b410581c114aa 0x148406489fd003a))))) (q (q (q (q (w 0x326527803f143e 0x270c2a6826b1471 0x745168d7f1afa 0x248c36f803f1ea6) (w 0x3240bd8a5713fa 0x1cb43c48ad081db 0x295c3dd88d90e9e 0x29541d6836b18b2)) (q (w 0x74516820b01da 0x248c03a894113fa 0x3b6064803f143e 0xe2a0bdc00b18dd) (w 0x14845bc8e151c86 0x390c18b88b08383 0x270c1358a391be6 0x7451685210382))) (q (q (w 0x248c4fe80fb14ae 0x3b406486df007e 0x5ec0f088a2807f 0x58c08e40c98016) (w 0x1d452b872f01db 0x29541d6892301ee 0x80207dc03f00de 0x22a40fe86f31356)) (q (w 0x250407d878b159e 0x3d2207dc03f0a42 0x4761d680f71ad2 0x91a082c1050219) (w 0x2a641b78e67008a 0x1fcc69184e7032e 0x129c05c8c2f0a6a 0x290c19581630186)))) (q (q (q (w 0x1a14397852113c6 0x23643dd882d119a 0x248c0828a2d1cca 0x1d4527803f0b36) (w 0x1c1412f8a38821b 0x16fc2459069032a 0x29540be85ab0b8a 0x166c2908a4f00de)) (q (w 0x41247da417b953e 0x4340778c2f0a76 0x3994466817b1386 0x295403a8105145a) (w 0x166c0f68a4f00de 0x10ca086c0fb007e 0xfc0868a570b8e 0xeb407640fb81f6))) (q (q (w 0x3b6397803f00ea 0x28b410586851add 0x3b44a0859b020a 0xfc0378a5500ea) (w 0x3d844a040ed949e 0x248c07680ef01ee 0x295a076c03f0a42 0x3ec01f80ed07ee)) (q (w 0x3ee00582a681db 0x2ee2082c00b1561 0x2c5d8410d8016 0x5f60058f4c82f7) (w 0x33c20cac00b18cd 0x2c67e41c18016 0x7560058d0e838f 0x27820fec00b1a3d)))))) (q (q (q (q (q (w 0x2c21a41ff8016 0x86e005884a8403 0x259a123c00b1b3d 0x2c69f425b8016) (w 0x9ae0058ec684bf 0x3b12153c00b1d65 0x2c87042b58016 0xb6e005908e8573)) (q (w 0xa72173c00b05cd 0x2c294429d8016 0x6a600581a88613 0x119a004c00b0011) (w 0x2c0fa43118016 0xc5e00587cc83eb 0x6ea199c00b071d 0x2c15e41bb8016))) (q (q (w 0x7ee00581fa857b 0x6e2187c00b061d 0x2c5b941b98016 0xdb6005875886d7) (w 0x2c5a1bdc00b1215 0x2c148438b8016 0x1e600580788523 0xfd20c4c00b0311)) (q (w 0x2c1f9438f8016 0xc76005831c876b 0xfb2122c00b0489 0x2c03f43b78016) (w 0xe6e005839a80ff 0x342175c00b05d5 0x64076400b8016 0x2af400840d1807e)))) (q (q (q (w 0xfc068879f0bc2 0xfe1948d468023 0x1972068c19b0019 0x148478887e51aca) (w 0x2600482c881db 0xef66318edf089d 0x2acc30181010081 0x40600880418272)) (q (w 0xd021e3ca9d0021 0xf1c52b41118222 0xf8e7ef84b487bf 0x1bbc4e183451159) (w 0x2d9c4808301092a 0x2d9c89386b30022 0x295c0998ae71472 0x7401288b5145a))) (q (q (w 0x4040088a4f0a42 0x42012ca1f13fa 0x10c5164133812a 0x444a081331a56) (w 0x27f40128a55149e 0x945748010804b 0x10e00880d7004b 0x5947118de31cf5)) (q (w 0x3bc0888f1b0a6a 0x10400f8f49145a 0x23643dd813903ba 0x10c52a83ad16be) (w 0x287c4a080110a42 0x1061ef8a391386 0x1b3c2908de70779 0x9400888c9033a))))) (q (q (q (q (w 0x22021c0250f2a 0x14841ca819d0222 0x82c5d582228013 0x25040088009145a) (w 0x29541958a1f004a 0x270c02081010086 0x440d98ca68083 0x35e6f385fa8087)) (q (w 0x4061948b1b0f55 0x4041a880ef0c05 0x236446687bb153e 0x4fc50f8a5716be) (w 0xeb40088f990b56 0x4043c4810a8203 0x28b410580d714aa 0x14840d980091e22))) (q (q (w 0x2cac01282351282 0x104008813f0086 0x240f881de8013 0x254004c0250022) (w 0x19446f340418022 0x4401e8a2d05e2 0x1e544e18009004a 0x10451c8a57004a)) (q (w 0x7c01e8a2c8087 0x270c0218a55075a 0x28e400480251282 0x279200fca570082) (w 0x4fc0d98f97028a 0x1040088009003e 0xc5c42d401f878e 0x4e43f28ae70b7a)))) (q (q (q (w 0x94004801f1df6 0x41420940098022 0xe2c5978e22803f 0x11747888dbc804b) (w 0x240a887e50a42 0x7a004c0110272 0x4608681d70466 0x87417d823b186d)) (q (w 0x1063178b0e803f 0x10e1f3814b0615 0x2561aa814901d9 0x2dc201bc77b006d) (w 0x1e141e640d7850e 0x52c0764101814a 0x10e05280428217 0x27ca088ce490011))) (q (q (w 0x4444ff81190316 0x272403a853d1402 0x2405289f513ee 0x4460048e7f13f6) (w 0x176444d89a31e55 0x3942388d651052 0x4440768095023e 0x2405289f50d66)) (q (w 0x42c4d9409593f6 0x44405280d7012a 0xdc14340958012 0x2545008983159a) (w 0xde0888009014a 0x65c0a1834110d9 0x2d64042893106ae 0x27ec05289f50656))))))) (q (q (q (q (q (q (w 0x10c4d9409593fe 0x27cc4898a01012a 0x272429e8a010232 0x27ec05289f513ee) (w 0x44401b810113fe 0x2201bc00900ea 0x2401480370886 0x10e08c8918806f)) (q (w 0x19e44d781191371 0x34346b280e4812b 0x35e2908b371c86 0x3960048321006d) (w 0x3b6556881b0259 0x34b2080c78508e5 0x35c1e9410b87c6 0x42e195810a8223))) (q (q (w 0x226c2da86050895 0x11c44148c33174e 0x4ce11f86b30656 0x21240998cff1a45) (w 0xcac8538809100a 0xf641eb8365135e 0x11c2099c6b31186 0x4e6538915b1b96)) (q (w 0x3f4c09981971285 0x14f40858a2f0cb6 0x148459b86b3148e 0x29451d8139102e) (w 0x2c845ed89428267 0x390c09980ef01ee 0xf4c0888a590a42 0x4cc06b89248267)))) (q (q (q (w 0x39401b83d30012 0x3a409a810a81af 0x8fc359820b208a 0x245c50b8a23142a) (w 0x28845578f0f00de 0xf4c00480a501ae 0x2e2a06bc0e5006e 0x24e47218b3717b6)) (q (w 0x14841958a3d16b2 0x28d46a08c328217 0x1d2c1a788090d16 0x233440b83d71b5e) (w 0x4e446183351fb2 0x26bc19586b30e5e 0x4722099c23f06ca 0x25145ed819713da))) (q (q (w 0x10dc313868301da 0x28c411784651fa6 0x42c5a38133225a 0x4ce1e9832b014a) (w 0x2d1c49b8e4317b5 0x14847e98b210216 0x4cc07780f7014a 0xdc1e9800900ea)) (q (w 0x241a085c0d701ca 0x214466819716be 0x2d1c48c8fd30272 0x42c49380a51236) (w 0x39401b83d30012 0x65c49a410b81ae 0x205c7e98085155a 0x288c5a38139142a))))) (q (q (q (q (w 0xcac0528019142e 0x4d63ce8f0e8267 0x2462099c13307a5 0x246c48b8b47026a) (w 0x29406b810b0266 0xdc1e980e50012 0x3bc3db861681af 0x1a144698305111a)) (q (w 0x1cbc512820b1cca 0x28f47248a3b18da 0x3924517410b814a 0x11a42b38f2a8267) (w 0xfc1a5413982d6 0xd410b84390272 0x1ca423681131dbe 0xf4c08889c51c2a))) (q (q (w 0x31b409985210bc2 0x18742b38428807f 0x29ac22288471e56 0x2d1428f8d871362) (w 0xf4444988890ffe 0x30ec5908f1b085a 0x4cc105803f01de 0xf4c29e852118da)) (q (w 0x296201fc3d30216 0xfe01f81119c92 0x1864ea8061126d 0x4fe10586850609) (w 0x10e409c8d0900c1 0x44c76f8035042e 0x1d1c09f872908da 0xd62908e150e5e)))) (q (q (q (w 0x317c19f852b04bd 0x3c6c21c83090d36 0xd40778c3b1642 0x31b430680951c2a) (w 0x178429e8679014a 0x18629083d30216 0x28c410b8d2b1289 0x271c70a8c6d04f6)) (q (w 0xf4c052852100c2 0x31b4021403f807e 0x106c4938e49124a 0x42c01f853d0cf2) (w 0x10e6c2803f87a6 0x1860528019142d 0x4d45d489a51371 0xc545324095936e))) (q (q (w 0x2546368019006a 0x19e41e980610d66 0x288a01ac72f0a7a 0xfc02180350032) (w 0xdc004807501ae 0xa40048e7f01ca 0x374400440358012 0x3e404d4009806a)) (q (w 0xe846d18653119a 0x1cbc48683d5082a 0x368a01ac6850252 0xde1d68aad1036) (w 0x2bba01fc1cb02b5 0x1cbc2d985790afe 0x3dc0678ee48087 0x5747e6905c80c3)))))) (q (q (q (q (q (w 0x270c74787cf1112 0x15ec427848700c2 0x278c0e680f70b02 0x2450785b31486) (w 0x129479b40618c0e 0x1d62c48d1b0952 0x167c66b8da11385 0x215443188990656)) (q (w 0x15748ca88df11c2 0x283c52b86b30e6a 0x1d204ac6070012 0x287c52189e300c2) (w 0x181c3598a5500de 0x1c244338a5a80c3 0x16cc22380970512 0x26c04a80608137))) (q (q (w 0x295c52a806f143e 0x745168009141e 0x2a7c5fb84b480c3 0x190c3e887cf1666) (w 0x3dc2c08a9110a6 0x1d62d98075039a 0x295402480611471 0x1860048a0f1246)) (q (w 0x222c2f78fcd0f61 0x11242f48d270fb2 0x181c76088e711be 0x278c51c8c4f012e) (w 0x15e42d9872f1486 0x1a140048a0f14ae 0x21e47aa8fb8812b 0x742d9801700fe)))) (q (q (q (w 0x5e0048a0f14ae 0x75c480825d0069 0x5c4e184971eaa 0x7451680950c52) (w 0x15fc2c187a11282 0x278c2f085b30af2 0x1d1c0048a0f1486 0x2c3a00bca4f14ae)) (q (w 0x23643dd83850906 0x1d1c02e40359aaa 0x31ac169829e812b 0x21bc07b83ad006a) (w 0xd634286b30e5e 0x33e25284a11e6d 0x33c52189e30069 0x295c35986850c0e))) (q (q (w 0x111c2dc8096806b 0xd1c42a40d78e5e 0x465411c88df1116 0x35c01a85b70aba) (w 0x25451686850c0e 0x295c3978009141e 0x3ee408f803e806b 0x1f6403f837900d2)) (q (w 0xca44e188d904a6 0xeb401b81211b46 0x28b4342872f01ee 0x1c5422c82ee806f) (w 0x148c056819b0ae6 0x41040d3813109e6 0xfe77981ed0b56 0x5e4496805b0ae5))))) (q (q (q (q (w 0x431c4be81a7015a 0x4a407f83d51ede 0x7b43978009141e 0x20c5c5405b9de6) (w 0xfc02d89c300fe 0x290c4f1886f093a 0x287c5278a570aee 0x341a056c94104fe)) (q (w 0x3f1a072d031104e 0x1fc0478fd5067e 0x2524075410b84a6 0xf641eb87bb14ee) (w 0x396407f88e711be 0x2b424086b90b72 0xdc08589c30252 0x283c5218095145a))) (q (q (w 0x28e452b872f0012 0x27f40308017006a 0x15ca056c923149e 0x16c21882df2392) (w 0x250400e810b1386 0x15642be85b70262 0xd451c827f015a 0x245078017143e)) (q (w 0x27f403085771246 0x355200bca4f14ae 0x394c0678c8505f6 0x181c06b820b0ab6) (w 0x25451681090d0a 0x290c4f18a390d66 0x293c3a38009141e 0x420201aca570e5e)))) (q (q (q (w 0xf6a036c44d00da 0x278c427849d00b6 0x25042bb8a571486 0x16ac52f806d238a) (w 0x20240d38833108e 0x3ff416e89011002 0x1fe443088af11be 0x34ac4a0820b0442)) (q (w 0xe941d58043143e 0x283c52b86851396 0x1b64f18a430012 0x222c7ff8a4d11d9) (w 0x39643d688df107e 0x120435c85b9185a 0x272c1d283ab00da 0x18a404a8a2d0d0a))) (q (q (w 0x1843978017006a 0x293c4918a4313fa 0x5e0048a0f14ae 0x459201ac4a9019d) (w 0x18604b82890e12 0x53c8d388170561 0x4a42ce8d4b07b2 0xe648d3834c80db)) (q (w 0xb647479103102e 0x1cdc03689c307b6 0x278c6278e9d0e16 0x1bc50f85b31486) (w 0x1b60048a0f14aa 0x469c5de821306a5 0x1eec43183990a3a 0x1b42d988e711c2))))))))) (q (q (q (q (q (q (q (q (w 0x29540378a1f13c6 0x4132036c009141e 0x4a47d4814f1112 0x21e45f540958c0e) (w 0xf6c1478e8f0766 0x3a7404c80951386 0x20dc41885b30d66 0x26c52189e3101a)) (q (w 0x25652a806f143e 0x17b405081cd1281 0x254472888111fa 0x29540378a1f0b66) (w 0xbec16c8894812b 0x1acc74e809907b6 0x9da04cc2710b66 0x3b4c47e8023121e))) (q (q (w 0x222c440851f0626 0x237c47287ff0f76 0x254105809911ce 0x121c41b88a100da) (w 0x278c429880d1006 0x28b404d86071486 0x1bc50f89fd003a 0x1b60048a0f14aa)) (q (w 0x25627588b715a9 0x139c60481fd1c1d 0x23f41e485a5017a 0x74444089411202) (w 0x2b1c47281c9039a 0x293c3598735232a 0x740378a1f0b66 0x74516809500da)))) (q (q (q (w 0x1bc50f89fd0b66 0x28e435980171246 0x245078a550092 0x392036ca57149e) (w 0x16e48088fa90d76 0x16a04ac3ab074a 0x84416f859b2022 0x2e340778a1f07ae)) (q (w 0x58c06190d32062 0x245078a4313c6 0x1d1c02e8a2d0e5e 0x26408589c28133) (w 0x233449180371282 0x309c46c87bb105a 0x1cbc3a3805d145a 0x28b44e5827f14ae))) (q (q (w 0xa3204cc74700ba 0x2561d5809510ee 0x3e4217883d0171 0x42c46888ed05ba) (w 0x22cc04c80951386 0x1ffc3dd8a9f111a 0x236446688d311aa 0x1745168685184e)) (q (w 0x283c4918a4313c6 0x295c39787470012 0x28e40368a4f002e 0x166c01f805a812b) (w 0x42c4e190d3143e 0x2450780371282 0x1745278a571246 0xde13f806d0e8e))))) (q (q (q (q (w 0x1a2c3a588cd093a 0x5c52b872f149e 0x28b452789cb00da 0xfe036874700ba) (w 0x3e438680471779 0x234430983132136 0xe9401b820b040a 0x278c02e8a2d007e)) (q (w 0x2450789231486 0x29dc24e8a390e8e 0x223446688d90f76 0x1d2c46a88b311a6) (w 0x293c4fe80950d16 0x5c0368a570e5e 0x5c41078c58806f 0x231c41987db0f4e))) (q (q (w 0xe24094812707b6 0x167c28e8a5f0da2 0x1eec5378a9f10a2 0x290c4f188d9119a) (w 0x283c28d85b70e5e 0x108c05c403f8012 0x3fc2cf83d910c2 0x16dc397832b0252)) (q (w 0x1b4446340478a36 0x16e2db8a9f14be 0x174516803f184d 0xdc4fe872f0e8e) (w 0x295c03680171246 0xb40e94037949e 0x400c6a68ed3101e 0x17451686850c0e)))) (q (q (q (w 0x16e439787471486 0x234c54f888d20d2 0xfe0048a0f119a 0x256732805d1459) (w 0xdc4fe8747007e 0x293c52b801700da 0x237c53b8094807f 0xdc4fe803f232a)) (q (w 0x1d1c00b8009141e 0x5e5278a5700da 0xde094832b2289 0x1ed40b188611d01) (w 0x219c2fc403f8252 0x1b6412882b14ee 0x3b8c16b805106dd 0xcac2bf85e3109e))) (q (q (w 0xdbc31e9030812b 0x1d4c4e588d9105a 0x26634281290656 0x74c3bc86b115a9) (w 0x22cc3a5802d0e5a 0x20a453b8bd119f6 0x2641d58037104a 0x1a140948765012a)) (q (w 0x2562d885ad0b56 0xf743748aa920c1 0xdbc81882d90d86 0x213c41b88a705ae) (w 0x15fc2f1880d100e 0x16b434281290656 0x3ee420240998b62 0xdbc8a482371202)))))) (q (q (q (q (q (w 0x9fc101882d1102 0x272c5c688d911ae 0x270c094832b0ea6 0x2863428009141e) (w 0x2841d5806d006d 0x278c04a80991502 0x4a451c87651486 0x283c1f786851386)) (q (w 0x144411406d8012 0x79a025cee30096 0x34dc5ed897d0322 0x20ac44091491202) (w 0x290c1d083ab006e 0x270c2828a4f0eca 0x293a04ac009141e 0xb5c1b7406d80da))) (q (q (w 0x3b8c02580510bd2 0x15fc2bc832b109e 0x14616c837e8097 0x1eec53b867b1f62) (w 0x26645c88af115a 0x278c34284c50095 0x1d944e180990252 0x12e5218009141e)) (q (w 0x1eec53b80512061 0x15244348861105a 0x1d94521804b1766 0x2450789c30252) (w 0x1d4c40d80a08097 0x1b402580950d0a 0x28b434280ed1282 0x295451c8a4f00ba)))) (q (q (q (w 0x372025c9c30656 0x3bc4a083c1075a 0x248c3a882e318ee 0x283c0248a5513fa) (w 0x14600b878b0012 0x1a4039827f08fd 0x7cc4a08901023a 0xa9421881c903da)) (q (w 0x1e2c0048a0f0252 0x1442e0912b0262 0x248c4e1804b143e 0x12452a89fd002e) (w 0x12e0048a0f1472 0x78412e809320d9 0x1f9c48080db11b6 0x139c2778d270fb2))) (q (q (w 0x7340968a7911b2 0x290c4f180f7075a 0xe0a028c009141e 0x1b64808d3723ae) (w 0xc1c19f82a900fd 0x1b44a0407f8eca 0x272c1d08d2b0ff6 0x28b4342807f0416)) (q (w 0x27f400b892300ba 0x12c51c804914aa 0x1b65278009141e 0x3bc48086850249) (w 0x1d441e581f3145a 0x293c49182a500ba 0x28e40248a5513fa 0x1e2c0258009141e))))) (q (q (q (q (w 0x12e00b806d143e 0x1f3c1d48a71006d 0x3dc0e68d2f1032 0x3ad40378941143e) (w 0xcac3b28a4314aa 0x1b60048a0f0252 0x178c24391a70831 0x15e409485b10bca)) (q (w 0x414a03fc59d0afe 0x1c243748653074a 0x219c0ae85450bd2 0x4a404c8cf50fae) (w 0x1fc2bf85790d0a 0x1ad479b407f9a8a 0x469c8948d27090e 0x15fc2ce807f01e6))) (q (q (w 0x1fe30386850af2 0x1e2c049cabd0549 0x1fc050ca1f012b 0x290c4f1805d145a) (w 0x1b43a38765149e 0x27f40048a0f0096 0x9b203fc923002e 0x1f0c41e80771caa)) (q (w 0x45644be40779792 0x240412e8077093a 0x22040af914900d2 0x290c4f18cf50fae) (w 0x2450781290656 0x7441818cbe80ef 0x90c1be8a790e66 0xb5c1b79031006e)))) (q (q (q (w 0x29ac3d78d271022 0x1dc07c80f3234e 0xcac52189e30b5a 0x4a407486070d0a) (w 0x245078d450b3a 0x75c3a3805d145a 0x408a03bc13d1282 0x4ac7aa88251682)) (q (w 0x219c440803702be 0x4a467a803f0fae 0x3a9c53d40378d0a 0x29f201fc4ef03a2) (w 0x146c17240ad9d4e 0x1e646938dd90e62 0x29ac4228811007e 0x26401b80f9234e))) (q (q (w 0x290c4f1850500ee 0x181c342832b0eca 0x35142ce812901d2 0x25043a3805d145a) (w 0x24507806d027a 0x435c1d68940806f 0x1d440e481ed01de 0xdc50f878b054a)) (q (w 0x283c025806d149e 0x248c00b89fd0012 0x43ec480403780fe 0x12fc0e68bd509de) (w 0x1ac47df82e90d06 0x46a44a08a1f0b56 0x2fd454d801d13a6 0x3ad40378d911fd2))))))) (q (q (q (q (q (q (w 0x293c52a8ad30e76 0x353203bc3e90eca 0x1f444458b4103a6 0x355203fc68502ba) (w 0x1adc82988d50e66 0x1a146ee8f37111e 0x1f4460340998c0e 0xac0e98e551682)) (q (w 0x20f43428d450132 0x16c42f285e31792 0x1745168a4313c6 0x15e45278a0f0e8e) (w 0x270c2bb80770afe 0x27f40258629006e 0x2e60048923002e 0xb5205ed11f00fd))) (q (q (w 0xfe2061c08721ee 0x272c7ff83a5115e 0x7442f489010186 0x15dc52189e3017a) (w 0x25042bf85790d0a 0x245078d450b06 0x414c53b9060817b 0x40a42a48ebd10c2)) (q (w 0x278c05e80f901e6 0x15e430386851486 0x245078d450afe 0x10e408b8b3e817b) (w 0x37608f82d521b2 0x3963fc88af05b9 0xe9407e8b0f1116 0x37451489cb1112)))) (q (q (q (w 0x290c4f18d45017a 0x1d1c02e8a2d0aee 0x15fc2bc8009141e 0x293c05c85831282) (w 0xdc4e1857700ee 0x5c4fe804b0c52 0x5c4fe80a11246 0x1dc4ba8de680bb)) (q (w 0x6c3c1407794aa 0x7442f389010132 0x18a452189e300fe 0x35142d885ad0b56) (w 0x6e5278009141e 0x13dc044809f03e9 0x26840e889010f06 0x6c24e84eb12fa))) (q (q (w 0x25040eb85ab0c52 0x293c2d6868500a2 0x240200dc009141e 0x179c34d8153010e) (w 0x26402287d109de 0x2f240158bbd17a2 0x16c42d68a4313c6 0x293c0048a0f1a8a)) (q (w 0x33ea03fc0f301f2 0x103453c887b0692 0x2a05cc4eb0d0a 0x13dc42e8089013e) (w 0x744480800b8f06 0x1fc24e897d0172 0x16ac31483e90036 0x25042828b7903ae))))) (q (q (q (q (w 0x74516868500a2 0x245078a4f0b5a 0x75c1f4800a8037 0x2e401580988017) (w 0x240427781d11342 0x278c00d8bdb0016 0x16c42d586291486 0x16b434280511282)) (q (w 0x28b40048a0f1a8a 0x300a005ca4f003a 0x2e0c89a88970e5a 0x181c314811f0a82) (w 0x25040eb800b0b56 0x1741f485ad00a2 0xdc4e180770d0a 0x28b400b804b0c52))) (q (q (w 0x283c49189fd003a 0x451a005ca4f0012 0x2204072880b0a26 0x224444583a514de) (w 0x351451489cb1112 0x2f6c87b8d588037 0x3ee4061825d03d2 0x7240e689410036)) (q (w 0x278c01f80ad1202 0x28b434283e91486 0x293c0048a0f003a 0x7344c280508037) (w 0x644009403f875a 0xe8448081e710ba 0x37410589cb0ff6 0x74516868507d2)))) (q (q (q (w 0x4e28281d7023e 0x240439684ef14f5 0x4c5ed885d0f4a 0x47c01f894103ae) (w 0x1dc34283e90036 0x293c00e8a2d0c52 0xdc4e1805d0016 0x27f449180170096)) (q (w 0x2e00b89fd0142 0x4e07e84e91619 0x4da00bc789052d 0x103a00dc2610f2a) (w 0x31200ec1d7032a 0xc9412381770b86 0x20201bc1d707ce 0x1f3c52b8b33094e))) (q (q (w 0x1454697806d0fa2 0x283c4e1832b01ee 0x29c705403f8012 0x205c41685ef0042) (w 0x239c46f88cd0f9e 0x26241eb895101be 0x2efc52b86b10e5e 0x6541e282db05a2)) (q (w 0x2c52189e3082a 0x248c4e181290656 0x28b43038009141e 0x29fc23c404b94aa) (w 0x2dc0e890d71dae 0x290c4f184930986 0x248c4e181290016 0x2c3a028c009141e)))))) (q (q (q (q (q (w 0x3b5c53f83ab109a 0x1cbc09490d702ba 0x26241eb83d90b66 0x143c0c98e0e80bb) (w 0x5d402e81d11202 0x98452189e300a2 0x16cc397803d145a 0x295c4c483d707b2)) (q (w 0x2c0d68a550f12 0x270c4918009141e 0x20ac43391d280db 0x29c4048e0b0f5e) (w 0x3cc04088cd102e 0x16cc397832b01f2 0x1de4c483d707b2 0x6bc62686af0db9))) (q (q (w 0x7444808fb90a1e 0x1dc028805d00da 0x26242d983d907ae 0x278c3c48a570e5e) (w 0x270c0048a0f1486 0x9840978a391246 0x29540eb803d145a 0x295a036c00b035a)) (q (w 0x12c1ea83ef1312 0x6b40eb8a5500da 0xf4516803f1282 0x248c4e18009141e) (w 0x9844fe812f1472 0x3a4516403f8016 0x27f4005803d007e 0x283c49189c30252)))) (q (q (q (w 0xfc201fca390012 0x2c025c79f0a16 0x27f401f8a1f157a 0x1b62878e0e807f) (w 0x7440ba89011812 0x3d2402e80510742 0x14544a08a4313c6 0x1cbc005803d145a)) (q (w 0x26241eb83d90b66 0x270c4918009141e 0x1760e8806a80a3 0x143c1c88c4d0329) (w 0x17448080b71f72 0x14407780f30f5e 0x205c01080a71012 0xf5c86988cd0f9e))) (q (q (w 0x295c397898907b2 0x278c13082970f12 0x4664094832b1486 0x14544a081d70016) (w 0x248c0248a551386 0x103a028c009141e 0x27e448083a1064a 0xf543e788171786)) (q (w 0x1e2452b898921a6 0x75c5168051052e 0xcac28a8941007a 0x466449189c30252) (w 0x283c0248a550016 0x2af402540518012 0xfc028804b943e 0xa5201fc9fd0016))))) (q (q (q (q (w 0x43dc028c24b011e 0x4bc1f3801b038e 0xbac0d881d48037 0x2c54161897d0636) (w 0x29b42c18ae514ae 0x10441d0801b14aa 0xf9c0048a0f0596 0x6e4a08261025e)) (q (w 0x295c52a85b31075 0x73400d87890f2a 0xfc4fe800b1282 0x6e0048a0f1246) (w 0x2de400e80510591 0x98409783e70036 0xfc4fe800b0772 0xe8c3498ffe8037))) (q (q (w 0x3fdc3e884ed05f2 0x1cc6a98e2f1bf6 0x760e680f70416 0x3241d080691fed) (w 0x72028c50f1156 0x295402889011b8e 0x283c1f3800b0dbe 0x73407b820b0012)) (q (w 0x17c46d401d9246 0x1ee40398ed30c86 0x3fdc038888f0fae 0x31641d6881d103e) (w 0x82c0e68bcd01ee 0x29543ca801c80a3 0x2450789e300a2 0xfc4fe800b1246)))) (q (q (q (w 0x1c0200ec01b1472 0x1ac434189010a1e 0x1f5c4a88ed31aa6 0x207440f8a9f111e) (w 0x248c0058353102e 0x1761058009141e 0x28fc82e86bd090d 0x29fc4c2902914d2)) (q (w 0x1cbc10581d100e6 0x1b4480405f8b66 0x3e4079805f00d7 0x278c20a83a100ba) (w 0x75c00589231486 0xe4a02ec009141e 0x7440398037023e 0x1b617b83251202))) (q (q (w 0x3bc0e880731fed 0x10c47078fd71202 0x40043b981750b7a 0x3ba43668b150586) (w 0x1741d0819514ae 0x248c1f3806d082a 0x75c01e8a2d0416 0x2c0d68a5516f2)) (q (w 0xbe402d8b0e80bb 0x37ec3e7884d074a 0x1cc0e88d531fee 0x16c1708c8880db) (w 0x9cc3fb87ff153e 0x3e402f83a51a32 0x1cc5e68a7f00da 0xe342d9820b03a2)))))))) (q (q (q (q (q (w 0x383a02fc6070e5e 0x17c480850f064a 0x295402e878914ae 0x744a081ad16f2) (w 0x290c4f1803d145a 0xd944fe800b1246 0x245078a39007e 0x23c87b401b8036)) (q (w 0xf9c13082af06ee 0x2a7c02d804e803b 0xe941d5871114de 0x354c7fb8bf90f9e) (w 0x74453f80730416 0x3ea027c5b30e5e 0x1bfc36386c90152 0x6ac2de81770d5e))) (q (q (w 0xf48cc8391034a 0x9645428b2880bb 0x19d202fc1950d92 0x2b1c26183a50756) (w 0x15dc0ba8ae51196 0x74402780ef00ba 0x18a41b286df1486 0xf4516801d03ae)) (q (w 0x16cc4de894100be 0x295414e8a570e5e 0x2450789230092 0xfc00d89fd2332) (w 0x25045bc806b0016 0x295c39785b3137a 0xfc4fe9199053a 0x6c0248a550016)))) (q (q (q (w 0xf60048a0f1246 0x47c0e880732339 0x24040bb839f0c72 0xc9412386f7006e) (w 0xf9c14b805f007a 0x1cbc2d989bd1282 0x29548cc829d14ae 0x2450789230092)) (q (w 0x27f401f801b003a 0x2c4fe804b0016 0x2acc4eb816c8017 0x9240ca401b83ba) (w 0x3ea00ec10d0022 0x40046e240378466 0x279201ec3ef0402 0x3d0c046910d1cda))) (q (q (w 0x27f400581dd0036 0x6e3a480428017 0xfe75188270cfd 0x10e23e8ffb0515) (w 0x28e2024c06f14a9 0x278c222845118fe 0x160c5c4404b9486 0x4a44dd404f875a)) (q (w 0x280202fc0a505e6 0x2a035c9311076 0x1ac4ff406d9c92 0x280400489ef0b66) (w 0x734489406b80da 0x1ae4f8893100d6 0x1ac037c0290015 0x1de014892080d7))))) (q (q (q (q (w 0x1fe2d5811f1945 0xa44f785151225 0x27fc498800b0012 0x5a4027408180da) (w 0x3b2c03c872d03c2 0x13e0e685ab07f6 0xd440c780270009 0x5cc3dd87e70fbe)) (q (w 0x1c2c3998123024e 0x26f47548063110a 0x734027906b130a 0x2724005891301ee) (w 0x160c1d6800913de 0x24c404089b300de 0x27c4036806b13fe 0x9e6368a04800b))) (q (q (w 0xcbc04e82b306a1 0x1f843e381730002 0x3b840d08d211a4e 0x15842c183ad039a) (w 0x6348348a870712 0x1f9c54f888111b6 0x236446688d70f76 0x27345068a1316be)) (q (w 0x7340528a071412 0x160c1d6820d122a 0x2c0048e491422 0x241068e471cfe) (w 0xa449340018016 0x18e1048070809f 0x2472035c3210015 0xa4492406f8052)))) (q (q (q (w 0x206014891880e3 0x2b1c442870b12e5 0x15ec03a408d8bda 0x1acc07b8607011a) (w 0x4ca03ac5b30026 0x28ec523807518da 0xc847248a5913ce 0x1d600580a507a6)) (q (w 0x1d4038ce4900e1 0x39fc00540758016 0x734038407580ea 0x4002800b00ea) (w 0x145457289c680eb 0x261a046c583075a 0xbcc02780998b66 0x45b479d408d811a))) (q (q (w 0x23428a81011a56 0x272c040409d87a6 0x27419080a19d3e 0xeb400583d3011a) (w 0x2360008075000a 0x13c03580a10015 0x73417983d30132 0x4002800b011a)) (w 0x35c075075a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8855139770254540316701),(1,15717659148632993046855689),(2,1080987069294280757),(4,1761333),(5,2031669),(6,14631420108),(8,140750106107944),(9,34155954870293305093644320),(10,1153045214631919776),(11,17114734749),(12,15101255881),(13,11602063196714194164020444661372512812633290014761),(14,17181155368),(15,4169428075403597389832),(16,93097618525725993520513029),(17,7220817623877865971232550217129990),(18,74961961073741640665989252),(19,1121513968449126486),(20,2039961),(21,3911115110478942609429),(23,1253428),(24,7564011834922329342097),(25,4706086067456739052640894651785264),(26,4169459612149284053069),(27,102266461077544),(28,139100771557428),(29,107603732989098573951705156),(30,1148554260596449481),(31,314474552489409740693448286249),(32,3991987215781190081523141863065974379204935721),(33,5152326322788259186771235720724520),(35,172884213733458866731502894708994072813593),(36,16644841596),(37,337594505837218959311507300880300204490793),(38,125907571548307),(39,139654687866904),(40,20771276772421694232978857711550832665),(43,314474553079777631738553622560),(44,1031442525657808948),(45,8376949640860961354256226032468012),(46,343045836812808012839680556864115559342228),(47,1121496369619197975),(48,38387564200851427920896070),(49,2213848002167532888069),(50,936859236566360199),(51,14161658060),(53,72543814137963672959885341),(54,2072629),(55,16710983704),(56,16711122968),(58,72543814020852490462208029),(59,136905304703000),(60,1148554809076859040),(61,1080944184649654312),(63,1148554806458834967),(64,136904499298328),(65,110510113611816),(66,532355022825161518746236805161),(67,990878239416164392),(69,1139511322648936488),(71,110510113595432),(72,1085478022256066600),(73,9445881519998812889184),(74,1148554259522461792),(75,38387896287281850947977286),(76,314474553079777631738217799709),(77,38387564200851428122222671),(81,4868318109604165922084120947654791),(82,2040039),(85,4787193422950786455203540353810564),(87,15237582622516214161430),(88,77380587633869427754631340),(90,2039920),(102,1080961227885297809),(103,34156213174253781957451853),(104,9224385462233481183389),(106,7674638256168252833927),(107,38388006967746293205229647),(109,1012719580152844824450391343129),(111,15237582622516415488022),(112,3925312291963820732886496538083335138504343577),(113,34712080154089011998579407579641958084629661843497),(114,125732897434902148344569897),(115,38388006967746293205024828),(125,12483674284),(127,38387896201690914952224790),(129,77077212075463598836686900),(130,1564844),(131,10000425012),(135,2031845),(136,139654687867004),(138,66497856856305024539598900),(140,21104030014092485154350856367713730626),(141,10000310324),(150,14020088505352818434077),(151,132506789158952),(157,140204713017396),(166,118209782013992),(167,124826276857168573766492182),(169,10330568516987066195975),(170,911196410071675537309932265496),(171,38387896287284599861149758),(172,138001326964788),(179,14430101639),(180,1080973871396167761),(183,1121518367436030152),(186,14832746653),(189,140204578291884),(190,12685000756),(194,132504641216647),(196,9445881521095841366188),(197,16711983144),(203,131951932645510),(204,139104395599924),(207,14899929181),(208,12987016787981905403921),(209,14899970263),(212,140749770563729),(214,16980517021),(218,767560909431211098154111123478),(219,9298280535364602503316),(220,999896434592587918),(221,100616858026036),(224,140752589291692),(225,990882637664010292),(227,16980091054),(231,4686022490508392587311),(237,10367579129515149041681),(241,1013423728363749521),(244,8154253600435433701509),(247,314474553079813667132507963450),(251,32644723813277031559536645),(252,4612172460519565484064),(253,9482563306522783318068),(254,12483698833),(255,9335137996364068651153),(259,32644797613767974040477737),(262,14362550358),(266,10773132750418941878276),(268,95118829191208),(269,1148550411030290484),(270,13577312601638340780073),(271,90718635196456),(272,15385147569556372758569),(274,95118829854772),(275,125905692565556),(276,16712081448),(277,15385147560757058314260),(278,75264081870698852899004457),(279,17047003262),(280,1026915284114505769),(281,11879686184),(284,38388006967746293205286972),(288,999917328266313860),(290,968374537145172100),(292,11879702568),(293,100617059360808),(294,96218475716648),(295,127005338427432),(296,100616522227752),(298,127004801294376),(301,140203907088436),(302,11879456808),(303,981902929958609095),(304,16174686248),(305,1035923583015108649),(306,136904835670056),(307,9150666052579048063017),(308,38388006967746293205286953),(309,104466222629009),(312,314470925933356879279032705049),(314,10920688686960707051525),(316,9335174023513095241911),(318,128104984256552),(319,128108608430120),(320,4095654600562530762796),(321,792724804889280552),(322,1044931881714614312),(323,8855486620552901754921),(325,1044931881714384936),(328,125906363531316),(329,118210989990023),(332,1153045214564786336),(337,1153060608935755995),(339,17181155473),(341,1603336999258169389),(346,140754602934429),(347,21103705478202829551900480125868154935),(348,12819292332),(350,1148555909729329329),(351,131956026753228),(356,9798992004),(358,479135186984953884648568406876631385391108),(359,118209781997620),(367,123708817088660),(371,1153060607593250976),(374,9445588744786985230388),(377,16710942744),(391,1085488468354900116),(392,125906900672564),(393,1387137824704372755),(398,77380661294717442551185448),(399,118207634522244),(400,16711753768),(401,9408960997057878687840),(403,8781695141206379520040),(408,125351036878872),(409,1148557009375445212),(411,12282388532),(412,12550823988),(413,12013690932),(416,125908510998661),(417,9187559539077065277481),(428,15033171992),(429,103366039732276),(430,103366039601204),(431,97867541938228),(432,846774597487591476),(433,103365100077108),(437,17181057076),(438,16175079476),(441,1026936177184374916),(445,9445588750284543467670),(451,28135300469020532069232304747031250388287192449030),(455,1153061708514320556),(456,986391683225854100),(459,981889732597473426),(461,103916130172968),(462,14020088513050473570349),(472,314468808837270880602240155676),(474,140198269059112),(475,77077913376021765044961332),(476,1085478023396909096),(477,842263300809064500),(479,12684992564),(481,16980090932),(487,1139542662422175796),(488,13134545706772720951337),(489,1966192),(496,35561068079107432087209217391078809742),(508,500916415587222887709215670744273933254700),(510,70126220915305778919956615),(511,105015642824756),(512,792708303892570149),(516,12987016787980898770969),(526,139103053660364),(527,17614360255194815450199064448174727207),(528,16712081637),(530,1022608598670229526448183894038),(545,16711745632),(550,1468229558850871302),(559,122609976590540),(565,5111731775788945854663800050335785),(566,1121514516997365801),(567,314470019017608721424500105241),(568,11437445226701668032534),(579,15053020595190753755202),(582,122060220711059),(587,480499806122379202895107205605555138125877),(589,567611759503734255397161606097245829398557),(593,114860939934234693262360653),(602,11363649242107862130708),(603,479136350120297425260026517543042636890116),(611,13577312605488510918735),(614,2251609936497299083896645445173292),(632,1603336998922854436),(638,125357748543540),(642,17114554525),(649,1540284404982276118),(654,1540282755445891091),(655,10920936384940078211079),(659,140202431144134),(661,1017935026518900883),(663,12684861492),(664,1148555359906676897),(692,8276094665860639745236720230613024),(698,144295842390971137499199812168315419279364),(710,1261025489527685125),(733,17614218290707897049534109230584750124),(734,1117025213370474697),(774,15436906723),(776,20771337599837721755952508793843449885),(829,15237433991081509568537),(830,103367843486942513972305945),(836,111234309995293603084910637),(839,6936898554770341732061924385153049),(844,14362132566),(846,140204713058509),(852,1135039063399366828),(853,1080994217999302828),(876,1080995317645164718),(877,103366039478324),(889,136354543149262),(905,10537312308),(941,8301971678658546483336),(949,314474553079777631738687881296),(977,1751936540138848260),(982,1751958533056086060),(983,1823994134176776196),(984,1842008532686258180),(985,84672462872628),(989,3547445),(991,15369683030),(997,3547409),(1003,3514649),(1004,3547417),(1015,3350821),(1022,3481897),(1023,3547433),(1028,1819512527466643500),(1029,1842030525603495980),(1031,4612235513113841639501),(1033,140202162643145),(1034,15089657353967874932752),(1046,3547447),(1054,3252549),(1060,3318087),(1065,14610298737421724516418),(1067,1896082519909613618),(1070,9408771827179080302737),(1071,15237582613719651172374),(1073,3449175),(1077,12282208308),(1079,262472305979671133941301526556),(1082,1153045213423935648),(1088,3514721),(1093,3416421),(1095,3481957),(1100,3449191),(1101,3481959),(1112,136353871487108),(1113,3481969),(1117,124826092322162295106363431),(1119,140200014569524),(1125,38388006895683750760792096),(1141,10804756496),(1144,57126431012789236640964640),(1150,12987079838376689066064),(1151,3579078225696647258134),(1158,38388006882169101574660118),(1172,13577312604388260651025),(1182,279807395833728110513388732462),(1187,440751388853116100960460701748),(1191,51177427936563469212387987541813526534),(1192,14093884498193632993367),(1193,138546787024920),(1205,4612122917624860950560),(1218,4612122919274396745760),(1220,38388006895679900456771609),(1223,103366375276596),(1224,100615381483572),(1227,103366625956788304536084501),(1232,29319845686869884097708052),(1238,140200014692404),(1239,1491011),(1253,4612194980714644938793),(1255,9150431837905331732532),(1296,138555176222816),(1300,107599010140683813456879657),(1335,3383639),(1336,3383607),(1339,3416445),(1342,37783433354953239219109920),(1343,37783433323428041827393568),(1347,14093884498193834369086),(1348,9408979024651467956276),(1352,3468379716618840866835),(1353,29319919527919614054105110),(1354,16846127252),(1359,3383679),(1370,139100503179316),(1374,16644317280),(1375,141303955308668),(1377,140204712886324),(1379,38387896273767753061204000),(1380,314473646385412920766806753312),(1381,8597128604234179313716),(1385,17248010364),(1386,13577312605488041173069),(1389,1148557009375043636),(1391,128103306002456),(1394,38388006895682650913603616),(1395,1040449725517078678),(1401,140202162593927),(1405,138555177083004),(1410,564567156582745544206926979124),(1412,1153060608666992819),(1413,100617260679231),(1415,262470492037476332793191841836),(1416,103364630306868),(1417,12617670708),(1422,1153060609606778932),(1424,14765711508),(1428,127005875388591),(1442,3383655),(1444,10330361346456203501573),(1445,4612194978516762591264),(1448,38388006967750141495722032),(1453,3121509),(1468,12282208403),(1469,15237433991081509568534),(1472,37783433377471237355864141),(1474,12282282119),(1479,104465886666804),(1483,140750910554128),(1485,1148555360645005502),(1487,28412966863738020437475350),(1488,1153061709319962812),(1492,8855464076159572877366),(1494,120960708747316),(1495,15348254081409558028336),(1512,15385147569556373078084),(1515,34156139337732942207516704),(1516,314474553079809162983594713168),(1519,118210989957172),(1523,103366375375008),(1527,10330424401798990340103),(1533,3468379716619109343251),(1535,15200680120022714261529),(1540,990895282853224595),(1541,62870636653085369849487502),(1544,140754603065569),(1548,16979828788),(1549,15503646855),(1550,103365100068916),(1553,3925312291963820732886496538083328540830539796),(1555,14020088513050473963612),(1556,123709756670112),(1557,38388006967749042118574128),(1562,8412152194057900466201),(1571,124825649622825273462874167),(1574,8892267488468502978696),(1575,14093884496544566927454),(1577,2040033),(1583,14430027926),(1588,17114808545),(1589,38388006967746293205008422),(1590,16711983305),(1592,16712007905),(1594,51512270585850958307763853447292944406),(1600,38388006967746293204910118),(1602,34156213174254881670037540),(1606,14765154356),(1622,14508622639543973983731729),(1623,125906027847732),(1637,38388006967749041380261936),(1638,77377155985465733974646885),(1639,14020088508101261893661),(1643,1612349146651205670),(1644,11007139892),(1650,314470925933361357588751745032),(1660,4612122919274396909628),(1661,15385147566807594008612),(1663,11363433067675876794373),(1664,28412966742131483441569812),(1665,767560909431238124700080373782),(1674,16980582625),(1682,108203546837467422882455593),(1683,123314603042287727034376258),(1685,4612194980714175078429),(1689,3023129),(1694,136351925542928),(1696,122408425186410819356295234),(1698,4612194981816908029997),(1703,12818825270),(1711,1720444884026351671),(1722,9445881522749135503548),(1725,15385156583353502965820),(1730,16711123040),(1732,1153061704957296797),(1734,13577366650332836921392),(1735,62871559003799854209179781),(1737,140203907317905),(1738,16711950460),(1740,84628386433217748785111057),(1745,14020097521898996146236),(1755,1711436584052023325),(1760,342311506240749574),(1764,38387564223370526038982704),(1768,2040049),(1777,1135030266232430748),(1780,14020088513049668231213),(1794,9298167939327006572692),(1795,140750106321072),(1798,8892262985418631422092),(1812,34155733495824480477560849),(1826,8560226109437932347527),(1828,2072825),(1829,20771337592410081520240228793716146205),(1830,136903559970902),(1833,115154353777909426801123369),(1834,178125984538633),(1835,940928126220081600452744232982),(1839,37783433354953239218593817),(1842,14020097521898996146268),(1854,1720444882952609847),(1855,2089209),(1858,77379554062195316216356965),(1863,124828342955560721980309591),(1865,8486470663288422318214),(1876,309514329740872988338164072470),(1880,8191210140627306176654),(1882,17114833053),(1885,14093884491595489370191),(1888,38387896287284599861264464),(1897,1603340847884836900),(1899,4612122917624860639254),(1904,12987070831176628543513),(1907,38387896287281848330412073),(1909,120959769223301),(1929,140204444623049),(1931,8276163990502839726534314276036674),(1938,4686036006804967374915),(1949,17114800360),(1960,1144046262788145329),(1961,139102650998985),(1962,12987016787982039588881),(1975,1013430876330598560),(1985,131957302001805),(2004,2576128490155799620174094440783916),(2012,1117003217700716560),(2014,124809670926537),(2017,1711436585126060123),(2026,9150490364358582894632),(2042,900803498021822473),(2046,10920981420936351916049),(2050,9297861653862831333392),(2056,2576128491667288936085707345477676),(2061,8781650092566125265071),(2068,262474421489161483201370275844),(2071,990906280721301637),(2090,14765416596),(2093,140754602655920),(2100,14093884498193834369118),(2101,12987070831177568067609),(2104,1612345298024652847),(2117,37480611392548597035008028),(2128,1711436585126035507),(2142,104465886920839),(2147,136354543165644),(2154,1603338098971279396),(2159,3800421130838347161625),(2167,100066363441206),(2171,136351724003460),(2186,5756068777312087449624),(2198,1144051210187161700),(2201,2150158273491163044391430960373764),(2212,12987016787981905371153),(2220,7637857366808617689224),(2228,56825601668094157741260933),(2230,1121524412534521910),(2259,15089733919008555704326),(2263,38387564236863727164506116),(2265,13208364209366274596947),(2276,1044949476249731207),(2278,3468379728164182761491),(2281,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2743052 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xc8439480512259 0x2b940528a3d13d6 0x17b2028c3ad0b06 0x1f4443d815d00fe) (w 0x160c07b80510456 0x28a45ad812c80a3 0xc8463680810d0a 0x2c02883d305e6)) (q (w 0x1ac03a8001000a 0x1b640bd8b9a80a3 0x105c2ee8319061a 0x1e141f48079222a) (w 0xbcc04c804f0052 0x1440e481cd07a6 0x294000807500d6 0x39244a140018016))) (q (q (w 0x1ae2d9826880a3 0x39fc6368945126e 0xc8402880a51272 0x1d644080e080a3) (w 0x140058051127d 0x600080091266 0xc846368d2b1429 0x450e89351b0a)) (q (w 0x2a000c00b000a 0x16005879d0e4e 0x2028cd151441 0x43bc6664001800a) (w 0x1e61068914800b 0x1acc54f8c47150d 0x28ec3c8801c80ff 0x75c1734081814a)))) (q (q (q (w 0x1cb40b48ac8811b 0xb9c3af81c903d6 0x16cc1e485a50f22 0x26672689f113fe) (w 0x20404c8abf0039 0xc84004800b0002 0x1e4404640818016 0x29451d83c90b4a)) (q (w 0x26ca046c00b0002 0x2664f88a0104e2 0x26413c82870e49 0xf242d287911d6a) (w 0x393400089ff014a 0x23400580810012 0x23600580291226 0x2c0528e491475))) (q (q (w 0xcb411d908a8133 0x8c25a835319ca 0x1a24189851f1b82 0x181c10583d115aa) (w 0x205c44488ad145e 0x27147478c6d0fee 0x296435982710b66 0x39fc5108a4713ce)) (q (w 0x264000818300da 0x2c7268081011a 0xf4c00580710012 0x1b627b800c8047) (w 0x65c4d084e72391 0x20621b81b701de 0x8a046ceeb0459 0x72011c00b1b2a))))) (q (q (q (q (w 0x244f740998f0a 0x2860058321013b 0x2de416482511709 0x21c03d81e8814f) (w 0x2944fa407b84ba 0x144c81440878016 0xcac094867d0042 0x29a010c5b30a3a)) (q (w 0x844d98b7900f6 0x22042518f5511ea 0x1f643dd8a7710c6 0x239c46f88e111ca) (w 0x1cbc2d9895113ee 0x404389f10d66 0x2c19080230142 0x8404c8a008043))) (q (q (w 0xb22010c00b0002 0x8203dc08f0106 0x861e9800b0642 0xfe2047c7850569) (w 0x35141d288af0bc6 0x28144e582210232 0x28244e6802318da 0x39fc50980a5140e)) (q (w 0x9a04cc0090016 0x39fc509809904d2 0x240528a070046 0x23a013c09d0016) (w 0x23e2d98a010b56 0xe1c4a78447132d 0x3842bc85e9043a 0x1d343a7851d23a6)))) (q (q (q (w 0x218c4598881073a 0x23943ec87bb14ee 0x239c46f88e111c6 0x40a204cc72f20d2) (w 0x18c5a58985239a 0x74415388f4813b 0x2645008785013a 0x44ca04ec9f71392)) (q (w 0x33e400980631696 0x23d40b481d11c52 0x27486f89b30352 0x27dc04c8a010f0a) (w 0x15a031c08f1392 0x9d4814401b8036 0xbec3ea8a910ffa 0x2c3c20f80db234e))) (q (q (w 0x15e2238449090e 0x1a2c5eb82f71b11 0xdea04ec57f09d6 0x4a44d98d4f03ae) (w 0x27402b8ed7023e 0x27dc00d8a010f0a 0xeac1d283a11392 0x51c1314057888e)) (q (w 0xa8419e80cd06ea 0x2941f3826b081e 0x226c25180408143 0x21e4384870d0a36) (w 0x19ec5cf8829119a 0xcac094823f08e2 0x74447a80a11366 0x27dc22380570392)))))) (q (q (q (q (q (w 0xe941d0808f1392 0x7a020c0630756 0x6a45878ff502d2 0x6c5008785013a) (w 0x27dc0a8896b0026 0x437c4d983a11392 0x74405088f48027 0x437c4d980130392)) (q (w 0xe841d283ab0082 0x2c043808f00c6 0x8401380230002 0x29473f8a3c8027) (w 0x289200fc5b30037 0x10605289cb18da 0x15e3e8887b01c1 0x21e40f7812900b5))) (q (q (w 0x29f42f68ac70102 0x23432d85770b46 0x7c51989d90e8e 0x29402083ab074a) (w 0x3cec51e405b8e5e 0x884512865b00b6 0x29451989d900ae 0x1ae43a48bd880b7)) (q (w 0x2e0424b8fa911fa 0x18e39783ab1a4e 0x11c289822110c1 0x202c39780ff00c6) (w 0x26ec1d583a5007e 0x6c47d80a100be 0xe8402d81c903a2 0x29451989d90082)))) (q (q (q (w 0x31b4518401b803e 0x8842d9801f9cfe 0x1f5c03a403f80ae 0x11e73f89ea8083) (w 0x7a01fc5b3007e 0x10411088e520d2 0x10601f801b00ae 0xfc0208f25008d)) (q (w 0x33fc3d7403f8036 0x147c40483132142 0x1fe407287bb11aa 0x3514449888f074a) (w 0x82c51489cb0442 0x179400f80418d0a 0x9c01f801b0b66 0x11e00580010046))) (q (q (w 0x10dc02691c90591 0x1acc8b6846b0066 0x31b405088f88067 0x1dac27386e70066) (w 0xeac53b80e30e92 0x9a404c88df0742 0x6c3a3827120d2 0xce01f81d10392)) (q (w 0xe9445785e907f1 0x272c1108d450082 0x6c0238033003e 0x840138013007e) (w 0x7e00580010046 0x31b44f5806b13a9 0x31b451340339cfe 0x39fc52585b304d2))))) (q (q (q (q (w 0x4c00d8033003e 0x40118021004e 0x33c43740138016 0x285430386850082) (w 0x1acc2db85b918da 0x285c50c89d10306 0x288a00dc9f1014a 0x6e00d801f9cfe)) (q (w 0x285c1348c6d1429 0x7c00d89f1014a 0x400480131406 0xf4c010800b0046) (w 0x4e01489128003 0x2c19080010016 0x8673f804e8037 0x9a456f40278b66))) (q (q (w 0xbcc73f804f0e52 0x1e400d80270052 0x8c000800906b2 0x2c00080770016) (w 0x2dea000c00b18a6 0x16cc53780df0d1e 0x6e02889b68013 0x60058dd10001)) (q (w 0x3042005c249006d 0x168420e40238f16 0xa6281806c804f 0x52019cd8f0591) (w 0xca00ac29910ea 0xce0f08325030a 0x363c164807d0145 0x117a01bc02903fa)))) (q (q (q (w 0x143c019403f8bb2 0x1060f280148067 0x3dbc54a806701a1 0x11e0ec859b05be) (w 0x17640b3848d0591 0x1644013843904be 0x3d4c2908b210a6e 0x13e3e580ca809b)) (q (w 0xc61c880310019 0x11ea028c001005d 0x16422b865b0526 0xd0202bc001086e) (w 0x460c40598236 0x17e724810e80b7 0x43a031c18b021d 0xf4a02fc05f15f6))) (q (q (w 0xc04656406784e2 0x1b6000836c80d7 0xc2017c02f1245 0xba018c0010a5e) (w 0x40c1f0402f8002 0x177405d885d0372 0x7ac28280310052 0xc600083ef0e26)) (q (w 0x16203ac00119b1 0x15d461140598002 0x41ac2048b4902a6 0xc7c7494077839a) (w 0x10840874079810a 0x39fc03c8a008103 0x148405289f507a6 0x17c087805700b2))))))) (q (q (q (q (q (q (w 0x15c4d980630102 0xce40c44057821e 0x14bc113835d02b2 0x43c3c2871319b2) (w 0x15c3df40598002 0x43c636801280af 0x17e636810e8027 0x24c40e6806b172d)) (q (w 0x17c500878500b2 0x43c11f83d300ce 0x20402b80130252 0x27d2009c00100c6) (w 0x43c052801300be 0x43c02f84428027 0x17c4d940138026 0x2e3c16440138026))) (q (q (w 0x32bc18882910282 0x4e0008013066e 0x2b2a02bc2371615 0x16600087130a5e) (w 0x366201cc0010071 0x224164405f83b6 0x4112406380fa 0x1ae000835a80cf)) (q (w 0xd7203cc00106bd 0x41df40818002 0x21e0008360810b 0x1c4a044c00106c5) (w 0x4083408d8002 0x266000811a811f 0x85204ec0010675 0x419b40a18002)))) (q (q (q (w 0x29e00083388147 0x263a054c0010785 0x44c840ad8002 0x2e6000817c816f) (w 0x273a05ec0011359 0x454440c38002 0x3260008ab4818b 0x2c12065c00115b5)) (q (w 0x427e40cd8002 0x346000821a819f 0x30d206dc0011585 0x45c740dd8002) (w 0x38e0008b9681c3 0x1b6a072c00104b5 0x45d640e98002 0x3b60008b1c81d7))) (q (q (w 0x1eca079c00107fd 0x45ef40f78002 0x3f60008b1081f3 0xf3a07fc00118e9) (w 0x464641018002 0x41e00083b08207 0x22fa084c0011625 0x4001410b8002)) (q (w 0x43600081ba8007 0x254a087c001128d 0x40fd41138002 0x46e00082ec822f) (w 0x70a08ec0011839 0x40cc411f8002 0x48e000813a8243 0xdaa092c00110d5))))) (q (q (q (q (w 0x429741278002 0x4b6000849a8257 0x87a098c0010775 0x410c41338002) (w 0x4de00083b4826b 0x22a09cc001076d 0x41cd408b8002 0x4f600082ce8277)) (q (w 0x45209fc0010661 0x20c23e40018002 0x2060958080822b 0x50617f82fb1011) (w 0x50e1d082030159 0x23c01f80f90481 0xb2201fc04d1ea6 0xb22026c10901d2))) (q (q (w 0x1e20a2c08f0132 0x103a0a3c0990266 0x52e09581d7020a 0x56605380fb0492) (w 0x3b43b087950d55 0xa0a076c0130152 0x10420afc233026a 0x58e05482610f2a)) (q (w 0xb240b2c1330111 0x20c126809082cf 0x53409d804c8123 0x5fc702414d8146) (w 0x1e84130814a82d3 0x592008c011026a 0x59a04cc2c90132 0x4ac008414b832e)))) (q (q (q (w 0x4240b3401180ea 0x206046808082cb 0x1aa04cc1090131 0x41409a869f1612) (w 0x58e054879502c6 0x4d4053809101f5 0x1d4095808102ca 0x3f540124091811a)) (q (w 0x5a407b402581f2 0x964588025011e 0x92047c7650021 0x27f429080f9025e) (w 0x4522012ca4f011e 0x309c48088d71102 0x744a08583024e 0x1d9401286df0f42))) (q (q (w 0x1cbc0288923145a 0x3740098a1f14aa 0x1444918a0f143e 0xfc4fe401d8026) (w 0x51200ec01d141e 0x9605b837904a2 0xfe0d18de302dd 0x1114318836902b9)) (q (w 0x1f645a2814918be 0x221443c80ef028a 0x174c83588cb1c0a 0x160c0e6803f0b56) (w 0x1ca44e08059127e 0x29441908521029a 0x181c50e80511242 0x2941148a371456)))))) (q (q (q (q (q (w 0x2341b9403f8026 0x52c00380130a42 0x8a4190812b01fa 0x160c08c4059803a) (w 0x27dc4ff89f51262 0x5344d7801313e6 0x7401f8321014a 0x7419089f100b2)) (q (w 0x27ba01fc01d1c92 0xfe00e803f0642 0x91202cc0b50039 0x8c2047c0a3027a) (w 0x11b404740b78576 0x32046a08140811f 0x49c3c8811304d2 0x238c56a81551abe))) (q (q (w 0x8fc5a2889b115a 0xbcc0378d250d66 0xd9406e89af027e 0x1be00980510dbe) (w 0xfc037808f1371 0x3de0098059003a 0x16ac729819f0e95 0x271439782691752)) (q (w 0x23c00986b30dbe 0x164724806f01ee 0x26ea07bc01d007e 0x29403780f7011e) (w 0x1be02c803f003a 0x3b9c64082ff020d 0x394c6d1872f047e 0x3992047c6b30d0a)))) (q (q (q (w 0x1a142d58e53033e 0x1acc7248a2104d2 0x1640378a15142e 0x4c01f801d014a) (w 0x83406e8914803b 0x4c00e8a03007e 0xfe0098a2c803b 0x26202cc2512179)) (q (w 0x1be1258251038e 0xb3207bc16314a9 0x2fec47f8d0101ea 0x437c43c81cd0252) (w 0x250451c823f0012 0x16cc52a81ad1486 0x3d602889230252 0x295405481ff1201))) (q (q (w 0x193421287cf1b32 0x248c2d9812901ea 0x48470340f580a2 0x270c52a80a90f2a) (w 0x741e980f701ea 0xebc26640f593fa 0x232c5638a930702 0x160c47f8ea914fe)) (q (w 0x3de39785b3039a 0x204099871f06e5 0x1d4046809101f7 0x28b407b8a4f1282) (w 0x26bc01781291486 0x4c07a801d06ca 0x160c478809881fb 0x270c4a083b9039a))))) (q (q (q (q (w 0x24601783d30122 0x4c03a808d01f5 0xb241ea805881f7 0x7342c181471196) (w 0x3ec4e189410146 0x3f40178091019e 0x4c07a801d0b66 0x2b9415b8a7c80b3)) (q (w 0x1cbc2d98a7f1dae 0x1f3a048c365135e 0x240451c8d990012 0x3024187803300ba) (w 0x23409581d70252 0x302c04f82308013 0xcc05d8e0d023a 0x2440e88901064a))) (q (q (w 0x242bb81750986 0x16cc48687470b7a 0x23409581d70722 0x290c51680f71282) (w 0x4c1b289af0252 0x740178a4f13fa 0xa02004c05901ea 0x2b1c4658381075e)) (q (w 0x25040e6858315ca 0xbc52189c3024a 0x16cc07a872f0012 0x432004c0b5003a) (w 0x27ca019c06f0116 0x435202cc0130642 0x238444c8cd70802 0x1acc2d9803b189e)))) (q (q (q (w 0x56a01dc14f1112 0x97401d802b1caa 0x3d544298901107a 0x21e404185770b02) (w 0x53c4fe846f0f9e 0x2642d986b30136 0x23fc52189e30152 0x16c4a081cd0252)) (q (w 0x1cfc2bb80ec8057 0x3d44005846f0912 0xc9c145815f0d62 0x9543b2827f0106) (w 0x1b7c0158a3913fa 0x16c4a080a90132 0x270c0378b848057 0x295405480990056))) (q (q (w 0x2400e8923007e 0xc844ff402b80a2 0x1e4419080e28077 0x53c43c8f550076) (w 0x16e03881290b66 0x29402d832113e9 0xc8401989b280b7 0x74015805b0076)) (q (w 0x5040fb402b8012 0x46bc386893d1092 0x3aec1ec823d089a 0x19ec33e85451cfa) (w 0x29bc54f885f01be 0x26bc09482710b66 0x163425b403386ca 0xcc3e7887917de)))))))) (q (q (q (q (q (q (q (w 0x4a42d98bfb11fe 0xce0e68365135e 0xe46048391006d 0xcc4a0808d0b4a) (w 0x78452180a90dbe 0x16cc0948e291202 0xac0048a5513fa 0x740288923007e)) (q (w 0x24042738e44806f 0x111443c8f550be2 0x18a40308e8f04ce 0x27f400986df0b66) (w 0x25040e68c1b1472 0x49452a80a9009a 0xfc01b89c30146 0x144004801d1246))) (q (q (w 0xcc49c40378056 0x289451d8a330202 0x29401586df04e2 0x74004803700e2) (w 0xb1406a40338026 0x100c15c8407015a 0x40c16480e101e6 0x40142738577205e)) (q (w 0x7347aa85f10bda 0xa1c222894310f2 0x1840928e8f0e4e 0x28bc51d89c50e52) (w 0x1c405286df0b66 0xdc0198e490026 0xae004801d0056 0x28b407b80111281)))) (q (q (q (w 0x4a43a387651486 0x26bc00e802b005e 0x8c2008c01306ca 0x7f4098817722d2) (w 0x2504095808d082a 0x240407b88eb0236 0x38a41ea803f1486 0x4a44d780111312)) (q (w 0x1d943d085b306ca 0xac01786df0e8e 0x46009801d0012 0x270c0928e5f1281) (w 0xbc008803f0d0a 0x1cbc004801d0b66 0x45404c40118056 0xe8422284e704ca))) (q (q (w 0x8e404b8ec11226 0x4fc179868504d2 0xce009872f0b66 0x13bc78b82ad1029) (w 0x53c7608c2b119a 0x24ec49c8239039e 0xd944d7872f0b66 0x4d40ac40378d0a)) (q (w 0x397c01b80750102 0x1cbc2d980590d0a 0x1440198129014a 0x204053826a806f) (w 0xf5447d89390256 0x28cc4c48e2901ee 0x4a401b8271144a 0x2942d98365135e))))) (q (q (q (q (w 0xde00980510066 0xe609283211365 0x397c01c83211261 0x1cbc2d980590d0a) (w 0xe601b80510066 0x4947478bff126d 0x4c2d989b9144a 0x26ec09289388077)) (q (w 0xec34282691cbe 0x29401980370072 0x16cc015872f0022 0x260288009003a) (w 0x460048d85143d 0x287a012c0a30049 0x22ea015c0b50012 0x2bc66b8a870a7e))) (q (q (w 0x1cbc5a28a9f00fe 0x285c35986070022 0xac50a8a1f014a 0x7400483590252) (w 0x15f472540338026 0xd41018075126a 0x39946d18ed30d12 0xcc4668889115a)) (q (w 0x1cbc50c89d1039e 0x4400e80d70d0a 0x29450b86b30c0e 0xac0048a15143e) (w 0x15c543401d8026 0x445a28a9f19ae 0x28540528a170d66 0x744db80a30056)))) (q (q (q (w 0xce0098009143e 0x22246d181431da5 0x744db8033119a 0x1a1450f80a5142e) (w 0x2450a80110056 0x4603680098026 0x76074823100d5 0x8c2015c71f0199)) (q (w 0x6ac0008087058a 0x202000c013011a 0x4c095859b0056 0x460088a4e8057) (w 0x44019cc530011 0x1eb43f480a08023 0xde0248008806b 0x27f201cc0091b2a))) (q (q (w 0x2462980090032 0x161426385ba8033 0x2d147328de9115a 0x23c7298c811f86) (w 0x3b9c11f82691a4a 0x1cbc00485e10d66 0x3a1201dc0110d0a 0x4450280390f3a)) (q (w 0x640048a0f0d32 0xb401a40198026 0x234023802a807f 0x7b482a80008057) (w 0x2dc5f34001811a 0x4c05180e900d6 0xae0f6802a808f 0x95422c8043064d)))))) (q (q (q (q (q (w 0x4436f876504fe 0xfc64240438106 0xfe00886b31b92 0x237c40786110259) (w 0x103c1ea8a8702ae 0xebc55e803f05ee 0x242f083a1074e 0x35c3428a43135e)) (q (w 0x28b40e786070032 0x270c01c872f0022 0x46cc42b403f8026 0x23344698367168a) (w 0x368c073823918d6 0x443598607007e 0x28b44e1872f0032 0x27f201fc0130072))) (q (q (w 0x12612a815f00f6 0x1d9a02bc32713f9 0x4b454f84f12022 0xf6445788ad1116) (w 0x15c3588b510dd6 0x29c035820304fa 0x41420782f70016 0x64521872f0092)) (q (w 0x4c0088a2d0d0a 0x10e02189fc8017 0x2640848abd0015 0x17841d083a7075e) (w 0x28e44e18039135e 0x240158941007e 0x103c02481048017 0xa12024c0990212)))) (q (q (q (w 0x15e0a2827f023e 0x1bcc2d584e70bf9 0x1ac436987670dd2 0x1cbc00480bf05ea) (w 0x4c0088a2d0d0a 0x1144369901a80b3 0x15c86385f70de6 0x514127800905be)) (q (w 0xfac0e0805913fa 0x12405c8085049e 0x10c04c40498012 0x2af402482490172) (w 0x233446a8a9f1166 0xfc51c800b1b46 0x242f0802b1282 0x4c51680390022))) (q (q (w 0x166c000400b8066 0x1f43ad40018256 0x18a015c50d0166 0x45640f180bb1d62) (w 0x51416f90c7057e 0x1b7c2868c290056 0x13a01fc0090022 0x1bc466588b9030e)) (q (w 0x1ac45d740438022 0x3042bb84e517a2 0x10c486382bf0bfa 0x4451686df085a) (w 0x12600980091852 0x17d414d86a90155 0x6f40e28181218e 0x12423b805300aa))))) (q (q (q (q (w 0x543a386df1852 0x4448083010012 0x1e0098007001e 0x1bc40218d7b115d) (w 0x1a021c0110d0a 0x19c164400788b2 0x100c08280890212 0xae015803f028a)) (q (w 0x4417b83011202 0x190201fc009002a 0x1ac40df90c71f7a 0x1945a8805300aa) (w 0xe5c02483d508ee 0x28b40078459000e 0x4c0048c290022 0x3ff41018078800f))) (q (q (w 0x236441687ff01fe 0x17f402585771cca 0x51416f90c7057e 0x10c2738c29000e) (w 0x1b7c48081cb00e6 0x250400c81290022 0x1e0098009145a 0x3e004802b0029)) (q (w 0x34f420580a70039 0x1c063800f0632 0x2af44fe8015007e 0xec51c85e10002) (w 0x28b4004800b1486 0x4c0178039135e 0x31c402082868003 0x29400580110dbe)))) (q (q (q (w 0x4c00480010f3a 0x26ec002801a8003 0x270c4dc80a50f3a 0x4400485e10002) (w 0x4ec04c40018026 0x51c87b8024800b 0x11a003c0010146 0x394c6d183a1157a)) (q (w 0x400485e10d66 0x1c51680370d0a 0x11a005c0130022 0x178455e8b290172) (w 0x1c00080a30012 0x6019800b1472 0x9c00685d50665 0x1a743be80cb071e))) (q (q (w 0x260ba80ea800f 0x14d4702809d0a55 0x2e57981450592 0x295a004c8130011) (w 0x4284681400d8002 0x416a007cccf0ea6 0x9843c4812f0272 0x4600683d313fa)) (q (w 0x149c70283fd0289 0x148413f8ae708aa 0x183400540158012 0x31400480f9002a) (w 0x4c2f0800d0a42 0x29540548ba08013 0x2e000800d15a6 0x56a00ac1370019))))))) (q (q (q (q (q (w 0x1e8c3ec82fd0006 0x114077888517ae 0x26404485691a4e 0xd41d087e90fde) (w 0x1d4c01682030142 0x2f4467d8db7199e 0x7340fc858314ee 0x45c20740038d0a)) (q (w 0x9740f0812707de 0x68427389011f72 0x160c017800d1dc2 0x64001887a8033) (w 0x4a400580151282 0x270c4fe8009141e 0x445218a2d005e 0xc72001c013135e))) (q (q (w 0x8c6348417057a 0x1e2c55e85cf07de 0xe001800d143e 0x34001810b0009) (w 0x450083210007 0x1473f8002800b 0xdc483881b48007 0x160018001047e)) (q (w 0x295a004c0b5005d 0x2e2005c001016a 0x366c981e1189a 0x46001801301b9) (w 0x2404034850f0019 0x7340948d9902c2 0x2c78980171282 0x81a006c0030012)))) (q (q (q (w 0x181c00282ab0d22 0x1c52a803d1472 0x1f3c4458a71168a 0x44094800d0fa2) (w 0x3c4c5168a430012 0x270c00980030016 0x161e9800b1e26 0x2c0028323143d)) (q (w 0x3440d880e4800b 0x2c00283d3017a 0x1e05a89fc800b 0x3c4c0494005800a) (w 0x178400583d30f0e 0x2e12002c007000a 0x1e405c814504ae 0x249a003c0a3015a))) (q (q (w 0x287a004c00100a2 0x2e001801301ba 0x4c00180a50685 0x13842718530801b) (w 0xa403180d301b2 0x15dc08e805f1202 0x2c47c182c70582 0x48c06d873b1aea)) (q (w 0x2b4c52a82a30152 0x270c52b8a1f13fa 0xbc00286df0016 0x4600080030026) (w 0x2a4117810b0099 0x440518a550192 0x34cc49440118002 0x250200ac0031b32))))) (q (q (q (q (w 0x27f452b853d0062 0x1a1400a890102a2 0x1401789c3145a 0x363200ac0010026) (w 0x33ec4598d2704de 0x3c443d887f0f62 0x54c2c6815d00ee 0x7340fc858302c2)) (q (w 0x3a00bc0030d0a 0x1f443e78a7714e2 0x4a400a8583002e 0x290c51689c30d0a) (w 0x144d7800b143e 0x4c0008011005e 0x43c5948a388017 0x30c0a285830172))) (q (q (w 0x49405e810b1282 0x28c52b8a1f145a 0x4c00280110016 0x178404a400b8002) (w 0x27f4000800b14ae 0x3e00080210017 0x3c00580dd003d 0x314c00080130006)) (q (w 0x29c472b400f8016 0x5c3e887cf14ee 0x2a008c6850b06 0x4a400880010222) (w 0x292c00289c7047e 0x245118a3113d6 0x251400780a5147a 0xc005822f00ea)))) (q (w 0x8bc00380130002 0x39fc00540018002 0x343ce80408007 0x400286df0016) (w 0x6 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h36 h44 h52 h58 h59 h64 h79 h92 h96 h106 h108 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2743052 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3517,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z4113 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u96 Z1635 96),(R Z2486 u108 108)⟩,⟨⟨Z176,Z3762,Z176,Z176⟩,Z1034,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u106 Z489 106),(R Z3915 u60 60),(R u106 Z489 106),(R u106 Z489 106)⟩,Z1201,Z2049,Z2909⟩,⟨⟨(R Z669 u69 69),Z4024,(R Z669 u69 69),(R Z669 u69 69)⟩,(R u21 Z1449 21),Z2344,Z3295⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3570,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z4139,Z924,Z924⟩,(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122)⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,(R u85 Z1066 85),(R u37 Z1907 37),Z2795⟩,⟨⟨Z515,Z3936,Z515,Z515⟩,(R u96 Z1226 96),(R u121 (R u106 Z2093 106) 121),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z718,Z4043,Z718,Z718⟩,Z1500,(R u106 Z2372 106),Z3311⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z946,Z4155,Z946,Z946⟩,(R u106 Z1758 106),(R Z2646 u123 123)⟩,⟨⟨(R u79 Z344 79),Z3839,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u85 Z1106 85),Z1957,Z2829⟩,⟨⟨(R u79 Z550 79),(R Z3958 u60 60),(R u79 Z550 79),(R u79 Z550 79)⟩,(R u121 Z1280 121),Z2188,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z773 79),Z4061,(R u79 Z773 79),(R u79 Z773 79)⟩,(R u96 Z1538 96),Z2411,Z3352⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3718,(R u65 Z128 65),(R u65 Z128 65)⟩,Z984,Z1813,Z2690⟩,⟨⟨(R u65 Z437 65),Z3883,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1144 21),(R u101 Z1999 101),Z2862⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4004,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R Z1339 u122 122),(R u37 Z2291 37),(R Z3209 u122 122)⟩,⟨⟨(R u96 (R u79 Z811 79) 96),Z4096,(R u96 (R u79 Z811 79) 96),(R u96 (R u79 Z811 79) 96)⟩,(R u96 (R u79 Z1582 79) 96),Z2435,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3524,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,Z4127,Z897,Z897⟩,(R u96 Z1646 96),Z2511⟩,⟨⟨Z180,Z3775,Z180,Z180⟩,(R Z1039 u92 92),(R u101 Z1889 101),Z2766⟩,⟨⟨Z496,Z3921,Z496,Z496⟩,Z1214,Z2053,(R u57 Z2924 57)⟩,⟨⟨Z692,Z4029,Z692,Z692⟩,(R u21 Z1461 21),(R Z2354 u42 42),(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3577,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z928,Z4143,Z928,Z928⟩,(R u101 (R u65 Z1703 65) 101),Z2594⟩,⟨⟨Z293,Z3823,Z293,Z293⟩,Z1076,(R u37 Z1913 37),Z2801⟩,⟨⟨Z522,Z3942,Z522,Z522⟩,Z1235,(R u121 Z2106 121),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z722,(R Z4047 u60 60),Z722,Z722⟩,Z1517,Z2379,Z3321⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z962,Z4159,Z962,Z962⟩,Z1785,Z2677⟩,⟨⟨Z378,Z3866,Z378,Z378⟩,(R u85 Z1110 85),(R u37 Z1961 37),Z2839⟩,⟨⟨(R u79 Z556 79),Z3984,(R u79 Z556 79),(R u79 Z556 79)⟩,Z1305,(R (R Z2195 u44 44) u59 59),Z3178⟩,⟨⟨Z777,(R Z4079 u36 36),Z777,Z777⟩,(R u96 Z1542 96),(R u79 Z2415 79),Z3395⟩⟩,⟨⟨⟨Z141,Z3724,Z141,Z141⟩,Z990,Z1850,Z2695⟩,⟨⟨(R u65 Z446 65),Z3895,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u85 Z1159 85),Z2019,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4010,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,Z1358,(R u101 Z2307 101),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u96 Z815 96),Z4100,(R u96 Z815 96),(R u96 Z815 96)⟩,(R u96 Z1586 96),Z2450,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3546,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z4131,Z901,Z901⟩,(R u96 (R Z1654 u92 92) 96),(R (R Z2562 u52 52) u58 58)⟩,⟨⟨Z185,Z3782,Z185,Z185⟩,(R u21 Z1046 21),(R u101 Z1894 101),Z2771⟩,⟨⟨(R u106 Z500 106),Z3927,(R u106 Z500 106),(R u106 Z500 106)⟩,Z1218,Z2057,(R u57 Z2928 57)⟩,⟨⟨Z698,Z4033,Z698,Z698⟩,(R u85 Z1478 85),(R u106 Z2361 106),(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3602,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,Z4147,Z932,Z932⟩,(R u106 Z1749 106),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z300,Z3828,Z300,Z300⟩,(R u21 Z1081 21),(R u101 Z1934 101),Z2806⟩,⟨⟨Z541,(R Z3949 u36 36),Z541,Z541⟩,(R u57 Z1248 57),(R u106 Z2161 106),(R u57 Z3111 57)⟩,⟨⟨(R u79 Z757 79),Z4052,(R u79 Z757 79),(R u79 Z757 79)⟩,(R Z1521 u32 32),Z2387,Z3327⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3663,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z970,Z4163,Z970,Z970⟩,Z1797,Z2681⟩,⟨⟨Z401,Z3875,Z401,Z401⟩,Z1129,(R u101 Z1985 101),Z2850⟩,⟨⟨Z565,(R Z3993 u36 36),Z565,Z565⟩,(R Z1313 u58 58),(R (R Z2219 u108 108) u123 123),(R Z3183 u58 58)⟩,⟨⟨Z795,Z4085,Z795,Z795⟩,Z1546,Z2420,Z3433⟩⟩,⟨⟨⟨Z155,Z3746,Z155,Z155⟩,(R (R Z1011 u28 28) u52 52),Z1860,Z2699⟩,⟨⟨Z460,Z3901,Z460,Z460⟩,(R u85 Z1170 85),(R Z2034 u36 36),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R (R Z639 u5 5) u15 15),Z4014,(R (R Z639 u5 5) u15 15),(R (R Z639 u5 5) u15 15)⟩,(R (R Z1366 u28 28) u59 59),(R u101 Z2316 101),(R Z3258 u123 123)⟩,⟨⟨(R u96 Z822 96),(R Z4105 u36 36),(R u96 Z822 96),(R u96 Z822 96)⟩,(R u79 Z1591 79),(R (R Z2460 u44 44) u64 64),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3564,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z920,Z4135,Z920,Z920⟩,(R u96 (R Z1658 u92 92) 96),Z2577⟩,⟨⟨Z190,Z3787,Z190,Z190⟩,(R u85 Z1061 85),(R u101 Z1901 101),Z2791⟩,⟨⟨(R u106 Z504 106),Z3932,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u96 Z1222 96),Z2064,(R u121 Z2941 121)⟩,⟨⟨Z706,(R Z4038 u36 36),Z706,Z706⟩,(R u85 Z1488 85),(R u106 Z2367 106),Z3307⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3611,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z941,(R Z4151 u60 60),Z941,Z941⟩,(R u106 Z1753 106),(R Z2641 u123 123)⟩,⟨⟨(R u79 Z334 79),Z3832,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u21 Z1086 21),(R u101 Z1938 101),Z2814⟩,⟨⟨(R u79 Z545 79),Z3954,(R u79 Z545 79),(R u79 Z545 79)⟩,(R u121 Z1268 121),(R (R u106 Z2168 106) u122 122),(R u57 Z3124 57)⟩,⟨⟨(R u79 Z768 79),Z4057,(R u79 Z768 79),(R u79 Z768 79)⟩,(R u96 Z1530 96),Z2399,Z3337⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3670,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z980,Z4167,Z980,Z980⟩,Z1801,Z2685⟩,⟨⟨Z405,Z3879,Z405,Z405⟩,(R u21 Z1140 21),(R u101 Z1995 101),Z2855⟩,⟨⟨(R Z586 u28 28),Z4000,(R Z586 u28 28),(R Z586 u28 28)⟩,Z1331,Z2276,Z3204⟩,⟨⟨(R u79 Z807 79),Z4089,(R u79 Z807 79),(R u79 Z807 79)⟩,Z1571,(R u79 Z2426 79),Z3439⟩⟩,⟨⟨⟨Z172,Z3758,Z172,Z172⟩,Z1018,Z1867,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z473,Z3910,Z473,Z473⟩,Z1188,Z2045,Z2899⟩,⟨⟨(R u79 Z648 79),Z4018,(R u79 Z648 79),(R u79 Z648 79)⟩,(R (R Z1391 u92 92) u123 123),Z2332,(R Z3263 u123 123)⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4109 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1597,Z2477,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3519,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z883,Z4124,Z883,Z883⟩,(R u96 Z1636 96),(R Z2487 u108 108)⟩,⟨⟨Z177,Z3763,Z177,Z177⟩,(R Z1036 u92 92),(R u37 Z1875 37),Z2753⟩,⟨⟨Z491,Z3916,Z491,Z491⟩,(R Z1203 u32 32),Z2050,Z2910⟩,⟨⟨Z671,Z4025,Z671,Z671⟩,(R u21 Z1452 21),Z2345,Z3296⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z925,Z4140,Z925,Z925⟩,(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122)⟩,⟨⟨Z288,Z3816,Z288,Z288⟩,(R u85 Z1068 85),(R u37 Z1908 37),Z2796⟩,⟨⟨Z516,(R Z3937 u60 60),Z516,Z516⟩,Z1227,(R u121 (R u106 Z2096 106) 121),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z719,Z4044,Z719,Z719⟩,Z1506,(R u106 Z2373 106),Z3317⟩⟩,⟨⟨⟨Z87,Z3639,Z87,Z87⟩,⟨Z954,(R Z4156 u60 60),Z954,Z954⟩,Z1761,Z2674⟩,⟨⟨(R u79 Z346 79),Z3841,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u85 Z1107 85),Z1958,Z2832⟩,⟨⟨(R u79 Z551 79),Z3959,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1282,(R (R Z2191 u44 44) u59 59),(R u121 Z3144 121)⟩,⟨⟨(R u79 Z774 79),(R Z4062 u60 60),(R u79 Z774 79),(R u79 Z774 79)⟩,(R u96 Z1539 96),(R u79 Z2412 79),Z3353⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3719,(R u65 Z129 65),(R u65 Z129 65)⟩,Z985,Z1814,Z2691⟩,⟨⟨(R u65 Z440 65),Z3884,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1154,(R u101 Z2000 101),Z2863⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4007,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1340 u92 92) u122 122),(R u37 Z2296 37),(R Z3210 u122 122)⟩,⟨⟨(R u79 Z812 79),(R Z4097 u60 60),(R u79 Z812 79),(R u79 Z812 79)⟩,(R u96 Z1583 96),Z2437,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3525,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z898,Z4128,Z898,Z898⟩,(R u96 Z1647 96),(R u121 Z2516 121)⟩,⟨⟨Z181,Z3776,Z181,Z181⟩,(R Z1040 u92 92),(R u101 Z1890 101),Z2767⟩,⟨⟨Z497,Z3922,Z497,Z497⟩,Z1215,Z2054,(R u57 Z2925 57)⟩,⟨⟨Z693,Z4030,Z693,Z693⟩,(R u21 Z1462 21),(R u106 Z2356 106),(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z929,Z4144,Z929,Z929⟩,(R u101 (R u65 Z1704 65) 101),Z2613⟩,⟨⟨(R Z294 u69 69),Z3825,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u21 Z1077 21),(R u37 Z1915 37),Z2802⟩,⟨⟨Z528,Z3943,Z528,Z528⟩,(R u57 Z1239 57),(R u121 Z2109 121),(R (R (R Z3104 u92 92) u108 108) u122 122)⟩,⟨⟨Z723,Z4048,Z723,Z723⟩,Z1518,Z2382,Z3322⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3649,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z967,Z4160,Z967,Z967⟩,(R Z1787 u36 36),Z2678⟩,⟨⟨Z379,Z3868,Z379,Z379⟩,(R u85 Z1111 85),(R u37 Z1969 37),Z2840⟩,⟨⟨(R u79 Z557 79),Z3986,(R u79 Z557 79),(R u79 Z557 79)⟩,(R (R Z1310 u28 28) u58 58),(R Z2196 u59 59),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z788,(R Z4080 u36 36),Z788,Z788⟩,Z1543,Z2416,Z3399⟩⟩,⟨⟨⟨Z146,Z3733,Z146,Z146⟩,Z992,Z1851,Z2696⟩,⟨⟨(R u65 Z447 65),Z3896,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1166 85),Z2025,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4011 u60 60),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2310 101),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u96 Z817 96),Z4101,(R u96 Z817 96),(R u96 Z817 96)⟩,(R u96 (R u79 Z1587 79) 96),(R (R Z2456 u44 44) u64 64),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3550,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z903,Z4132,Z903,Z903⟩,(R u96 (R Z1655 u92 92) 96),(R (R Z2563 u52 52) u58 58)⟩,⟨⟨Z186,Z3783,Z186,Z186⟩,(R u21 Z1050 21),(R u101 Z1895 101),Z2777⟩,⟨⟨(R u106 Z501 106),(R Z3928 u36 36),(R u106 Z501 106),(R u106 Z501 106)⟩,(R u96 Z1219 96),Z2058,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z702,Z4034,Z702,Z702⟩,(R u85 Z1481 85),(R u106 Z2362 106),Z3304⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3608,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z4148,Z933,Z933⟩,Z1750,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u79 Z331 79),Z3829,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u21 Z1082 21),(R u101 Z1935 101),Z2811⟩,⟨⟨Z542,Z3951,Z542,Z542⟩,(R u57 Z1251 57),(R (R (R u106 Z2164 106) u108 108) u122 122),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z760 79),(R Z4053 u36 36),(R u79 Z760 79),(R u79 Z760 79)⟩,(R Z1524 u32 32),Z2388,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3665,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z971,Z4164,Z971,Z971⟩,Z1798,Z2682⟩,⟨⟨Z402,Z3876,Z402,Z402⟩,(R u21 Z1130 21),(R u101 Z1986 101),Z2851⟩,⟨⟨Z566,(R Z3994 u36 36),Z566,Z566⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2220 u108 108) u123 123),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u79 Z804 79),Z4086,(R u79 Z804 79),(R u79 Z804 79)⟩,Z1551,(R u79 Z2421 79),Z3434⟩⟩,⟨⟨⟨Z158,Z3749,Z158,Z158⟩,(R (R Z1013 u28 28) u52 52),Z1863,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z462,Z3905,Z462,Z462⟩,(R u85 Z1171 85),Z2042,Z2887⟩,⟨⟨(R (R Z644 u5 5) u15 15),Z4015,(R (R Z644 u5 5) u15 15),(R (R Z644 u5 5) u15 15)⟩,Z1384,(R u101 Z2317 101),(R Z3259 u123 123)⟩,⟨⟨(R u96 Z823 96),(R Z4106 u36 36),(R u96 Z823 96),(R u96 Z823 96)⟩,Z1592,(R (R Z2461 u44 44) u64 64),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3566,Z35,Z35⟩,⟨Z921,Z4136,Z921,Z921⟩,Z1659,Z2579⟩,⟨⟨Z247,Z3789,Z247,Z247⟩,(R u85 Z1062 85),(R u101 (R Z1904 u69 69) 101),Z2792⟩,⟨⟨(R u106 Z505 106),Z3933,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u96 Z1223 96),(R u57 Z2076 57),(R u121 Z2942 121)⟩,⟨⟨Z714,Z4040,Z714,Z714⟩,(R u85 Z1490 85),(R u106 Z2368 106),(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z943,Z4152,Z943,Z943⟩,Z1754,(R Z2642 u123 123)⟩,⟨⟨(R u79 Z335 79),Z3833,(R u79 Z335 79),(R u79 Z335 79)⟩,(R u85 Z1103 85),(R u101 Z1939 101),Z2815⟩,⟨⟨Z546,Z3955,Z546,Z546⟩,(R u121 Z1271 121),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z769 79),Z4058,(R u79 Z769 79),(R u79 Z769 79)⟩,Z1532,(R Z2406 u15 15),Z3339⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3689,(R u65 Z125 65),(R u65 Z125 65)⟩,Z981,Z1808,Z2687⟩,⟨⟨Z406,Z3880,Z406,Z406⟩,(R u21 Z1141 21),(R u101 Z1996 101),Z2856⟩,⟨⟨(R Z587 u44 44),Z4001,(R Z587 u44 44),(R Z587 u44 44)⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),(R Z3205 u122 122)⟩,⟨⟨(R u79 Z808 79),Z4090,(R u79 Z808 79),(R u79 Z808 79)⟩,(R (R Z1574 u15 15) u32 32),(R u79 Z2427 79),Z3443⟩⟩,⟨⟨⟨Z173,Z3759,Z173,Z173⟩,Z1027,(R Z1868 u108 108),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z476,Z3911,Z476,Z476⟩,Z1189,Z2046,Z2906⟩,⟨⟨Z651,Z4020,Z651,Z651⟩,(R (R Z1392 u92 92) u123 123),Z2333,Z3291⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z4110 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,(R u79 Z1598 79),(R Z2482 u108 108),Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3521,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z894,Z4125,Z894,Z894⟩,(R u96 Z1641 96),Z2488⟩,⟨⟨Z178,Z3764,Z178,Z178⟩,(R Z1037 u92 92),(R u37 Z1879 37),Z2764⟩,⟨⟨(R u106 Z492 106),Z3917,(R u106 Z492 106),(R u106 Z492 106)⟩,(R Z1206 u32 32),Z2051,Z2911⟩,⟨⟨Z689,Z4026,Z689,Z689⟩,(R u21 Z1455 21),Z2349,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3574,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z926,Z4141,Z926,Z926⟩,(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122)⟩,⟨⟨Z289,Z3817,Z289,Z289⟩,(R u85 Z1069 85),(R u37 Z1910 37),Z2797⟩,⟨⟨Z520,Z3938,Z520,Z520⟩,(R u96 Z1228 96),(R u121 (R u106 Z2100 106) 121),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z720,Z4045,Z720,Z720⟩,Z1507,(R u106 Z2374 106),Z3318⟩⟩,⟨⟨⟨Z88,Z3641,Z88,Z88⟩,⟨Z956,(R Z4157 u60 60),Z956,Z956⟩,Z1765,Z2675⟩,⟨⟨(R Z349 u69 69),Z3854,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1108 85),(R u37 Z1959 37),Z2837⟩,⟨⟨Z554,Z3960,Z554,Z554⟩,Z1288,(R (R Z2193 u44 44) u59 59),Z3155⟩,⟨⟨(R u79 Z775 79),Z4063,(R u79 Z775 79),(R u79 Z775 79)⟩,(R u96 Z1540 96),Z2413,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3721,(R u65 Z130 65),(R u65 Z130 65)⟩,Z988,Z1817,Z2692⟩,⟨⟨(R u65 Z441 65),Z3885,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1156 85),Z2009,Z2869⟩,⟨⟨(R Z613 u108 108),Z4008,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1341,Z2299,Z3211⟩,⟨⟨(R u96 (R u79 Z813 79) 96),(R Z4098 u60 60),(R u96 (R u79 Z813 79) 96),(R u96 (R u79 Z813 79) 96)⟩,(R u96 Z1584 96),Z2439,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z899,Z4129,Z899,Z899⟩,(R u96 Z1648 96),Z2537⟩,⟨⟨Z182,Z3778,Z182,Z182⟩,(R Z1041 u92 92),(R u101 Z1891 101),Z2768⟩,⟨⟨(R u106 Z498 106),Z3923,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u96 Z1216 96),Z2055,(R u57 Z2926 57)⟩,⟨⟨Z694,(R Z4031 u60 60),Z694,Z694⟩,(R u21 Z1467 21),Z2358,Z3301⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z4145 u60 60),Z930,Z930⟩,Z1712,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R Z296 u69 69),Z3826,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1078 21),(R u101 Z1932 101),Z2803⟩,⟨⟨Z532,Z3944,Z532,Z532⟩,(R u57 Z1242 57),(R u106 Z2150 106),Z3105⟩,⟨⟨(R u79 Z754 79),Z4049,(R u79 Z754 79),(R u79 Z754 79)⟩,Z1519,Z2383,Z3323⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3651,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z968,Z4161,Z968,Z968⟩,(R Z1788 u36 36),Z2679⟩,⟨⟨Z382,Z3873,Z382,Z382⟩,(R u85 Z1112 85),(R u37 Z1970 37),Z2841⟩,⟨⟨Z558,Z3991,Z558,Z558⟩,(R (R Z1311 u28 28) u58 58),Z2214,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z790,Z4083,Z790,Z790⟩,Z1544,(R u79 Z2417 79),Z3417⟩⟩,⟨⟨⟨Z149,Z3735,Z149,Z149⟩,Z995,Z1854,Z2697⟩,⟨⟨Z455,Z3899,Z455,Z455⟩,(R u85 Z1167 85),Z2026,(R Z2883 u64 64)⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4012 u60 60),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2311 101),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u96 Z819 96),Z4102,(R u96 Z819 96),(R u96 Z819 96)⟩,(R u96 Z1588 96),(R (R Z2458 u44 44) u64 64),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3551,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z4133,Z904,Z904⟩,(R u96 Z1656 96),(R (R Z2565 u52 52) u58 58)⟩,⟨⟨Z187,Z3784,Z187,Z187⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1896 101),Z2778⟩,⟨⟨Z502,Z3930,Z502,Z502⟩,Z1220,Z2060,(R u121 Z2939 121)⟩,⟨⟨Z704,Z4036,Z704,Z704⟩,(R u85 Z1482 85),Z2365,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3609,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,Z4149,Z934,Z934⟩,Z1751,Z2630⟩,⟨⟨Z332,Z3830,Z332,Z332⟩,(R u21 Z1083 21),(R u101 Z1936 101),Z2812⟩,⟨⟨(R u79 Z543 79),Z3952,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u57 Z1254 57),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨⟨(R u79 Z761 79),Z4055,(R u79 Z761 79),(R u79 Z761 79)⟩,(R u96 Z1527 96),Z2390,Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z972,(R Z4165 u60 60),Z972,Z972⟩,Z1799,Z2683⟩,⟨⟨Z403,Z3877,Z403,Z403⟩,(R u21 Z1131 21),(R u101 Z1987 101),Z2852⟩,⟨⟨Z567,Z3997,Z567,Z567⟩,Z1319,(R (R Z2221 u108 108) u123 123),Z3187⟩,⟨⟨(R u79 Z805 79),Z4087,(R u79 Z805 79),(R u79 Z805 79)⟩,Z1553,(R u79 Z2424 79),Z3436⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3752,(R Z163 u36 36),(R Z163 u36 36)⟩,(R (R Z1014 u28 28) u52 52),(R Z1865 u108 108),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z470,(R Z3906 u36 36),Z470,Z470⟩,Z1180,Z2043,Z2888⟩,⟨⟨(R u79 Z645 79),Z4016,(R u79 Z645 79),(R u79 Z645 79)⟩,(R (R Z1389 u92 92) u123 123),Z2325,(R Z3260 u123 123)⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4107 u36 36),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R u79 Z1595 79),Z2464,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3568,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z922,Z4137,Z922,Z922⟩,(R u37 (R u1 Z1666 1) 37),Z2583⟩,⟨⟨(R Z270 u5 5),Z3791,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1064 85),Z1905,Z2793⟩,⟨⟨Z506,Z3934,Z506,Z506⟩,Z1224,(R u57 Z2080 57),(R u121 Z2943 121)⟩,⟨⟨Z715,Z4041,Z715,Z715⟩,(R u85 Z1493 85),Z2369,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3620,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z944,Z4153,Z944,Z944⟩,(R u106 Z1755 106),(R Z2644 u123 123)⟩,⟨⟨Z336,Z3835,Z336,Z336⟩,(R u85 Z1104 85),(R u101 Z1940 101),Z2823⟩,⟨⟨Z547,Z3956,Z547,Z547⟩,(R u121 Z1274 121),Z2170,(R u121 Z3137 121)⟩,⟨⟨(R u79 Z771 79),Z4059,(R u79 Z771 79),(R u79 Z771 79)⟩,Z1536,(R Z2408 u15 15),Z3341⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3694,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,Z1809,Z2688⟩,⟨⟨(R u1 Z408 1),Z3881,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1142 21),(R u101 Z1997 101),Z2858⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4002,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2281 37),(R Z3206 u122 122)⟩,⟨⟨(R u96 (R u79 Z809 79) 96),Z4093,(R u96 (R u79 Z809 79) 96),(R u96 (R u79 Z809 79) 96)⟩,(R (R Z1577 u15 15) u32 32),(R u79 Z2428 79),Z3445⟩⟩,⟨⟨⟨Z174,Z3760,Z174,Z174⟩,Z1028,(R Z1869 u108 108),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z484 u42 42),Z3913,(R Z484 u42 42),(R Z484 u42 42)⟩,Z1192,Z2047,Z2907⟩,⟨⟨(R u79 Z656 79),Z4021,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z1393 u123 123),Z2339,Z3292⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R Z4111 u36 36) u60 60),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u79 Z1599 79),(R Z2483 u108 108),Z3512⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3522,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z896,Z4126,Z896,Z896⟩,(R u96 Z1642 96),(R u57 Z2490 57)⟩,⟨⟨Z179,Z3769,Z179,Z179⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z2765⟩,⟨⟨(R u106 Z495 106),Z3918,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u96 Z1213 96),Z2052,(R u57 Z2923 57)⟩,⟨⟨Z691,Z4027,Z691,Z691⟩,(R u21 Z1456 21),(R Z2351 u42 42),Z3298⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3575,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z927,Z4142,Z927,Z927⟩,(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122)⟩,⟨⟨Z292,Z3820,Z292,Z292⟩,(R u85 (R Z1075 u69 69) 85),(R u37 Z1911 37),Z2798⟩,⟨⟨Z521,Z3939,Z521,Z521⟩,Z1231,(R u121 Z2102 121),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123)⟩,⟨⟨Z721,Z4046,Z721,Z721⟩,Z1510,Z2375,Z3319⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z959,Z4158,Z959,Z959⟩,Z1782,Z2676⟩,⟨⟨Z353,Z3861,Z353,Z353⟩,(R u85 Z1109 85),(R u37 Z1960 37),Z2838⟩,⟨⟨(R u79 Z555 79),Z3982,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1293,(R (R Z2194 u44 44) u59 59),Z3158⟩,⟨⟨(R u79 Z776 79),Z4064,(R u79 Z776 79),(R u79 Z776 79)⟩,(R u96 Z1541 96),Z2414,Z3380⟩⟩,⟨⟨⟨Z139,Z3722,Z139,Z139⟩,Z989,Z1847,Z2693⟩,⟨⟨(R u65 Z443 65),Z3886,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1157 85),Z2011,Z2875⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4009,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,Z1352,(R u101 Z2304 101),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z814,Z4099,Z814,Z814⟩,(R u96 (R u79 Z1585 79) 96),Z2444,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3545,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z900,(R Z4130 u60 60),Z900,Z900⟩,(R u96 (R Z1653 u92 92) 96),Z2541⟩,⟨⟨Z183,Z3780,Z183,Z183⟩,(R u21 Z1044 21),(R u101 Z1892 101),Z2770⟩,⟨⟨Z499,Z3926,Z499,Z499⟩,(R u96 Z1217 96),Z2056,(R u57 Z2927 57)⟩,⟨⟨Z697,Z4032,Z697,Z697⟩,(R u85 Z1475 85),Z2359,Z3302⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3598,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,Z4146,Z931,Z931⟩,(R (R Z1734 u36 36) u42 42),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R Z298 u69 69),Z3827,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1080 21),(R u101 Z1933 101),Z2804⟩,⟨⟨(R u79 Z539 79),Z3948,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u57 Z1245 57),(R u106 Z2152 106),(R u57 Z3106 57)⟩,⟨⟨(R u79 Z755 79),Z4051,(R u79 Z755 79),(R u79 Z755 79)⟩,Z1520,Z2385,Z3325⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3661,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z969,(R Z4162 u60 60),Z969,Z969⟩,Z1796,Z2680⟩,⟨⟨Z400,Z3874,Z400,Z400⟩,Z1128,(R u37 Z1972 37),Z2849⟩,⟨⟨Z562,Z3992,Z562,Z562⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2217 u108 108) u123 123),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z792,Z4084,Z792,Z792⟩,Z1545,(R u79 Z2418 79),Z3432⟩⟩,⟨⟨⟨Z152,Z3742,Z152,Z152⟩,Z1001,Z1856,Z2698⟩,⟨⟨Z459,Z3900,Z459,Z459⟩,(R u85 Z1168 85),Z2031,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z618,Z4013,Z618,Z618⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2313 101),Z3252⟩,⟨⟨(R u96 Z820 96),(R Z4104 u36 36),(R u96 Z820 96),(R u96 Z820 96)⟩,(R u96 (R u79 Z1589 79) 96),(R Z2459 u64 64),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z906,Z4134,Z906,Z906⟩,(R u96 (R Z1657 u92 92) 96),(R (R Z2567 u52 52) u58 58)⟩,⟨⟨Z188,Z3786,Z188,Z188⟩,(R u85 Z1060 85),(R u101 Z1898 101),Z2790⟩,⟨⟨(R u106 Z503 106),Z3931,(R u106 Z503 106),(R u106 Z503 106)⟩,Z1221,Z2061,(R u121 Z2940 121)⟩,⟨⟨Z705,Z4037,Z705,Z705⟩,(R u85 Z1487 85),(R u106 Z2366 106),(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3610,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z936,Z4150,Z936,Z936⟩,(R u106 Z1752 106),Z2639⟩,⟨⟨Z333,Z3831,Z333,Z333⟩,(R u21 Z1085 21),(R u101 Z1937 101),Z2813⟩,⟨⟨(R u79 Z544 79),Z3953,(R u79 Z544 79),(R u79 Z544 79)⟩,(R u121 Z1265 121),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z763 79),Z4056,(R u79 Z763 79),(R u79 Z763 79)⟩,(R u96 Z1529 96),Z2394,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z979,(R Z4166 u60 60),Z979,Z979⟩,Z1800,Z2684⟩,⟨⟨Z404,Z3878,Z404,Z404⟩,(R u21 Z1133 21),(R u101 Z1988 101),Z2854⟩,⟨⟨Z576,Z3998,Z576,Z576⟩,Z1322,(R Z2222 u123 123),Z3200⟩,⟨⟨(R u96 (R u79 Z806 79) 96),Z4088,(R u96 (R u79 Z806 79) 96),(R u96 (R u79 Z806 79) 96)⟩,Z1566,Z2425,Z3437⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3756,(R Z164 u36 36),(R Z164 u36 36)⟩,(R (R Z1015 u28 28) u52 52),(R Z1866 u108 108),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z471,Z3908,Z471,Z471⟩,Z1182,Z2044,Z2894⟩,⟨⟨(R u79 Z647 79),Z4017,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z1390 u92 92) u123 123),Z2329,(R Z3262 u123 123)⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4108 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u79 Z1596 79),Z2475,Z3508⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3569,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,(R Z4138 u60 60),Z923,Z923⟩,(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122)⟩,⟨⟨Z284,Z3792,Z284,Z284⟩,(R u85 Z1065 85),(R u37 Z1906 37),Z2794⟩,⟨⟨Z512,Z3935,Z512,Z512⟩,(R u96 Z1225 96),(R u57 Z2083 57),(R u121 Z2944 121)⟩,⟨⟨Z717,Z4042,Z717,Z717⟩,Z1496,Z2371,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z945,Z4154,Z945,Z945⟩,(R u106 Z1756 106),(R Z2645 u123 123)⟩,⟨⟨(R u79 Z343 79),Z3837,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u85 Z1105 85),(R u101 Z1941 101),Z2824⟩,⟨⟨Z548,Z3957,Z548,Z548⟩,(R u121 Z1277 121),Z2181,(R u121 Z3138 121)⟩,⟨⟨(R u79 Z772 79),Z4060,(R u79 Z772 79),(R u79 Z772 79)⟩,(R u96 Z1537 96),Z2409,Z3351⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3716,(R u65 Z127 65),(R u65 Z127 65)⟩,Z983,Z1811,Z2689⟩,⟨⟨(R u65 Z434 65),Z3882,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),(R u101 Z1998 101),Z2859⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4003,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2285 37),(R Z3207 u122 122)⟩,⟨⟨(R u79 Z810 79),Z4095,(R u79 Z810 79),(R u79 Z810 79)⟩,(R u96 Z1580 96),Z2429,Z3446⟩⟩,⟨⟨⟨Z175,Z3761,Z175,Z175⟩,Z1031,(R Z1870 u108 108),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z488,Z3914,Z488,Z488⟩,Z1195,Z2048,Z2908⟩,⟨⟨(R u79 Z657 79),(R Z4022 u36 36),(R u79 Z657 79),(R u79 Z657 79)⟩,Z1447,Z2343,(R u96 Z3294 96)⟩,⟨⟨(R u85 (R u65 Z873 65) 85),(R Z4112 u36 36),(R u85 (R u65 Z873 65) 85),(R u85 (R u65 Z873 65) 85)⟩,(R u96 Z1634 96),(R Z2484 u108 108),Z3515⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
