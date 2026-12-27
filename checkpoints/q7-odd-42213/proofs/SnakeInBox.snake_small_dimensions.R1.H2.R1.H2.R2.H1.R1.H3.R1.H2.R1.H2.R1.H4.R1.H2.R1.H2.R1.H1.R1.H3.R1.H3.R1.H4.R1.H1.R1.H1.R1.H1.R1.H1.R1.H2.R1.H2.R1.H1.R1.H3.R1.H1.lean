import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2739531 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879686309) (lf 8855446076609772716176) (lf 16712130775)) (node (lf 110512261111941) (lf 103915996995733) (lf 1826911) (lf 141304358969569)) (node (lf 14429642899) (lf 55530505183301) (lf 1062977070777794724) (lf 3244363)) (node (lf 55528088969221) (lf 14027432133) (lf 1135037413527748780) (lf 139650057355316))) (node (node (lf 10000343173) (lf 7449600047) (lf 14765555860) (lf 8523833435)) (node (lf 44533509398537) (lf 136351858458776) (lf 15101321431) (lf 3293443)) (node (lf 720660063086346376) (lf 56630151028807) (lf 136904835916005) (lf 3244399)) (node (lf 56628003282983) (lf 7449862223) (lf 140203907735727) (lf 138551887888456))) (node (node (lf 9597689991) (lf 3288702993) (lf 1794139) (lf 139105067180221)) (node (lf 14161191059) (lf 8389107771) (lf 53332622934048) (lf 3227941)) (node (lf 414364153214615564) (lf 127008023044231) (lf 136905372803241) (lf 136349106503696)) (node (lf 26391030841380) (lf 62127843434569) (lf 62129655382064) (lf 136354743648356))) (node (node (lf 40134925950981) (lf 3959857203) (lf 68725987057755) (lf 141304358985967)) (node (lf 12147925139) (lf 1564735) (lf 15436906723) (lf 3326257)) (node (lf 270353) (lf 1044945627757707400) (lf 68726792429613) (lf 1376296)) (node (lf 8560118009301034123400) (lf 114912858284177) (lf 811059) (lf 8560118009301034123400)))) (node (node (node (lf 1204357) (lf 12684992677) (lf 6107586579) (lf 1144050661371723990)) (node (lf 110512261243017) (lf 103915996881045) (lf 69825498701911) (lf 141304224686305)) (node (lf 18143619751945) (lf 1459221259950268420) (lf 56631426072614) (lf 3178833)) (node (lf 10773348923201055662084) (lf 15906480325) (lf 62129856897071) (lf 1867876))) (node (node (lf 13221601413) (lf 12819226791) (lf 51682885648454) (lf 16980598971)) (node (lf 7674638247921714299016) (lf 4228341811) (lf 140202699612375) (lf 3211529)) (node (lf 828750302635262088) (lf 56630687883271) (lf 132506789404873) (lf 3342703)) (node (lf 96218610196615) (lf 14966989007) (lf 131407143362735) (lf 131955757547606))) (node (node (lf 13355835527) (lf 62125695639569) (lf 8255168603) (lf 139104127525053)) (node (lf 7748434236364146507923) (lf 499765) (lf 141302345490653) (lf 3227943)) (node (lf 12819112087) (lf 1646665) (lf 9150666052579048063144) (lf 98966247473176)) (node (lf 101716168335525) (lf 62127843418185) (lf 141303419347121) (lf 136354877866086))) (node (node (lf 40134926082057) (lf 12148170899) (lf 6510321741) (lf 141304358887615)) (node (lf 12147925125) (lf 17114325179) (lf 59930162274341) (lf 3326271)) (node (lf 53328528744465) (lf 1695949) (lf 139104396091621) (lf 125355600674856)) (node (lf 163831125229612) (lf 123709085556937) (lf 2023651) (lf 163831125229612)))) (node (node (node (lf 872488965) (lf 15906349229) (lf 14698602707) (lf 1153058410315186360)) (node (lf 9731956871) (lf 846776247694688404) (lf 12913153249393756520526) (lf 1157564758855909600)) (node (lf 17593863946248) (lf 13490495621) (lf 131407143297191) (lf 3211615)) (node (lf 125906229469349) (lf 15906480269) (lf 69826438291503) (lf 2064508))) (node (node (lf 7231862348606289805445) (lf 16040452239) (lf 122609976631495) (lf 1144052860663316666)) (node (lf 1204243) (lf 12685107355) (lf 14967038159) (lf 3326229)) (node (lf 119859250946194) (lf 127007486189767) (lf 128108608430249) (lf 83572547584016)) (node (lf 95668787273862) (lf 16040714439) (lf 1974385) (lf 125359358771296))) (node (node (lf 7305658333200028598407) (lf 132503030849705) (lf 14832853147) (lf 1139548160517701820)) (node (lf 3556941843) (lf 1024061) (lf 1013431976714698912) (lf 3162411)) (node (lf 999887088542466190) (lf 43985364631560) (lf 1941613) (lf 123155503644696)) (node (lf 97318121808009) (lf 53331750363153) (lf 8892402629997261095088) (lf 138554572243056))) (node (node (lf 92918464454791) (lf 33538661834789) (lf 15101305051) (lf 9445881521099733975230)) (node (lf 47830433718279) (lf 4228358177) (lf 59380406452260) (lf 3227973)) (node (lf 15100813465) (lf 5436448837) (lf 139104396091565) (lf 138549740404776)) (node (lf 12483674284) (lf 132506252353737) (lf 2056403) (lf 12483674284)))) (node (node (node (lf 2483200005) (lf 4228259887) (lf 14765670596) (lf 2056315)) (node (lf 13892706439) (lf 136901614280857) (lf 140202833862875) (lf 3195139)) (node (lf 101715094462601) (lf 15369543813) (lf 9076843046387410583718) (lf 3195245)) (node (lf 125906229436549) (lf 7449747535) (lf 140203907735783) (lf 125357748158536))) (node (node (lf 4764803079) (lf 62125695688745) (lf 1108007568553951382) (lf 68727664771132)) (node (lf 3422740499) (lf 9224227824150620029082) (lf 1843297) (lf 3326231)) (node (lf 6241624085) (lf 127007083520135) (lf 136904835899593) (lf 117657408552976)) (node (lf 26940786663461) (lf 16040714383) (lf 62129722499121) (lf 138553498501216))) (node (node (lf 40133852209159) (lf 132503030833297) (lf 14698569883) (lf 69827176546398)) (node (lf 3556941829) (lf 139100906021045) (lf 1153045214430625952) (lf 3309867)) (node (lf 1318945) (lf 128106595131529) (lf 68727060930637) (lf 136349643374616)) (node (lf 6789194545579406164104) (lf 101553901283135817486237712) (lf 1007715) (lf 139654889193596))) (node (node (lf 84122371432581) (lf 29140413874196) (lf 16980386013) (lf 141304359002361)) (node (lf 118207768879251) (lf 4161241120) (lf 1062977070778040516) (lf 3293511)) (node (lf 29140078370853) (lf 6241755205) (lf 130307497500845) (lf 125356405981236)) (node (lf 7315267629) (lf 8855446076609906966728) (lf 1728691) (lf 7315267629))))) (node (node (node (node (lf 155655) (lf 12685025453) (lf 1728595) (lf 17114783975)) (node (lf 92919001391241) (lf 103916265447589) (lf 53332690034775) (lf 141304358904033)) (node (lf 14429642887) (lf 55530236715013) (lf 1892455) (lf 3260747)) (node (lf 55528894341157) (lf 14832771277) (lf 1957999) (lf 1638472))) (node (node (lf 11074084997) (lf 11879702695) (lf 1761367) (lf 8523833403)) (node (lf 114910844690577) (lf 136351858360472) (lf 140202833862863) (lf 3326211)) (node (lf 828750302635278484) (lf 56630687899719) (lf 128108608659657) (lf 3260783)) (node (lf 56627600613383) (lf 7449731087) (lf 132507191861423) (lf 139651399532616))) (node (node (lf 10134560903) (lf 7583703085) (lf 6376104027) (lf 141304224653533)) (node (lf 12013723795) (lf 68723570860085) (lf 436900847076114464) (lf 3309861)) (node (lf 414364152811913228) (lf 963883583378350214) (lf 132506789159081) (lf 138548129792016)) (node (lf 22542538801160) (lf 62128917192783) (lf 141303419363565) (lf 138553766936676))) (node (node (lf 22541666230281) (lf 3557187603) (lf 6510321755) (lf 141304358985951)) (node (lf 99516071190661) (lf 8523341883) (lf 1876069) (lf 3227955)) (node (lf 6509830161) (lf 1044949476249747592) (lf 13429734148748914294828) (lf 109962437656616)) (node (lf 8560118009301034107016) (lf 132506252353743) (lf 679987) (lf 8560118009301034107016)))) (node (node (node (lf 1204359) (lf 11611185293) (lf 1761491) (lf 2039929)) (node (lf 9887797121270329483268) (lf 846777897163571364) (lf 69825498701903) (lf 141303956250849)) (node (lf 144128933447761928) (lf 13758963909) (lf 60480052314150) (lf 3211601)) (node (lf 99517413531813) (lf 13758931085) (lf 69826572574799) (lf 1884262))) (node (node (lf 11074183301) (lf 11745419407) (lf 51682885648406) (lf 17114816731)) (node (lf 7674638256168252850316) (lf 4228341787) (lf 14967070935) (lf 3326217)) (node (lf 1270064576834265106) (lf 12027664488512367419398) (lf 132506789404841) (lf 3252619)) (node (lf 127005338443943) (lf 16040730831) (lf 1080995317645164718) (lf 136353804124246))) (node (node (lf 11208417415) (lf 7583703057) (lf 6376087579) (lf 1153060609606910172)) (node (lf 1220629) (lf 8389107765) (lf 141302345490593) (lf 3260711)) (node (lf 12819112079) (lf 44535120453641) (lf 8855486620552901755048) (lf 1245208)) (node (lf 101716705222823) (lf 62128917192781) (lf 132507057660081) (lf 138553901154406))) (node (node (lf 79791760533807327459983364) (lf 12550824083) (lf 8389402717) (lf 141304358756543)) (node (lf 810731505810817156) (lf 17114325167) (lf 59380406698052) (lf 3350935)) (node (lf 6509830169) (lf 1794253) (lf 132507057823949) (lf 126455112319016)) (node (lf 1433773) (lf 132505178579145) (lf 2023635) (lf 1433773)))) (node (node (node (lf 1409359877) (lf 15906218125) (lf 14430134419) (lf 140754200477880)) (node (lf 11745239183) (lf 846777897163456660) (lf 12913288357932669026382) (lf 1157563659344281824)) (node (lf 17593863929864) (lf 125907571875973) (lf 9076870068535266394310) (lf 3277151)) (node (lf 125905424130181) (lf 1695823) (lf 13503521126143398363182) (lf 2080894))) (node (node (lf 1105927) (lf 8781505959783715618958) (lf 135804653068487) (lf 2072701)) (node (lf 1543675923) (lf 12819325083) (lf 17114587351) (lf 3162391)) (node (lf 4093911061) (lf 113812943986823) (lf 136905372803301) (lf 92368640737296)) (node (lf 126455515512999) (lf 13893165199) (lf 62129856946257) (lf 126458870415456))) (node (node (lf 1122313) (lf 132503030849681) (lf 14967070931) (lf 1153060608667254972)) (node (lf 1677893637) (lf 68723570810925) (lf 1153045214564941984) (lf 3195179)) (node (lf 999903581619568790) (lf 43985364615176) (lf 68727060930661) (lf 125354526933016)) (node (lf 101716168319113) (lf 62127843385361) (lf 9445818464107209818288) (lf 139654083887216))) (node (node (lf 92919001325703) (lf 33538661720085) (lf 139103322218715) (lf 9445881521099197104318)) (node (lf 1252013892092182534) (lf 4228259873) (lf 130307766132933) (lf 3342661)) (node (lf 15100813457) (lf 6241787981) (lf 132507057627309) (lf 139649252048936)) (node (lf 1417261) (lf 123709085524113) (lf 2056371) (lf 1417261)))) (node (node (node (lf 4630683653) (lf 7449485359) (lf 14765670548) (lf 8523849851)) (node (lf 113811198697607) (lf 136901614182553) (lf 15101321435) (lf 3227907)) (node (lf 101715631349909) (lf 1026932878649892996) (lf 9076870068535266164902) (lf 3309933)) (node (lf 810742502202318980) (lf 6375989319) (lf 132507192058063) (lf 126457259802696))) (node (node (lf 2617434119) (lf 3288719377) (lf 1108003719927611542) (lf 68726725247036)) (node (lf 10134659219) (lf 1548349) (lf 53332690051153) (lf 3277083)) (node (lf 270233571573268492) (lf 127008023109831) (lf 136904835899561) (lf 123154966773776)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 62129789829200) (lf 139653010145376))) (node (node (lf 13745036271621) (lf 132503030800529) (lf 16846119067) (lf 69827176546366)) (node (lf 10182836929063844724740) (lf 139100905971885) (lf 1859683) (lf 3326251)) (node (lf 2214797329) (lf 1044949476249747652) (lf 68727060930605) (lf 138548666662936)) (node (lf 8560118009301034123428) (lf 101553901350691461298487312) (lf 1007699) (lf 8560118009301034123428))) (node (node (lf 92918464454789) (lf 32988905898004) (lf 139103322218701) (lf 141304359002353)) (node (lf 10268893319) (lf 4161142816) (lf 1062977070778040484) (lf 3342663)) (node (lf 55528357437477) (lf 7315497029) (lf 139104127393965) (lf 126455917625396)) (node (lf 7315234853) (lf 8855378520966094717072) (lf 1126035161941164210) (lf 7315234853))))) (node (node (node (node (lf 141838207991812) (lf 11879686285) (lf 6107619411) (lf 17114783959)) (node (lf 110511187435657) (lf 103916265447573) (lf 69825498701915) (lf 141304224751857)) (node (lf 1253401) (lf 55530505150469) (lf 60480052543558) (lf 3293515)) (node (lf 55528894275589) (lf 15906513101) (lf 69826572574823) (lf 1753174))) (node (node (lf 13221568645) (lf 12819243183) (lf 52232641470535) (lf 17114833147)) (node (lf 6493974569610265067656) (lf 1531963) (lf 15101321423) (lf 3350935)) (node (lf 828746454143238280) (lf 47833655336967) (lf 128108608659625) (lf 3285391)) (node (lf 1324083581899038726) (lf 4058707078566841466894) (lf 140203773452495) (lf 123159664394326))) (node (node (lf 11208302727) (lf 3288670225) (lf 6241869907) (lf 141304224653501)) (node (lf 12013756563) (lf 8389107771) (lf 53332622835744) (lf 3162407)) (node (lf 10805797007) (lf 1035941177416278150) (lf 136904835670185) (lf 139647641436176)) (node (lf 26391030841352) (lf 53331750412305) (lf 132507192107217) (lf 139653278580836))) (node (node (lf 40133852274697) (lf 1378133375302656018) (lf 8389369947) (lf 141304358953199)) (node (lf 10268876933) (lf 8523341871) (lf 59930162520101) (lf 3211583)) (node (lf 794657) (lf 1044949476249731208) (lf 13429788193594314162220) (lf 117659019165736)) (node (lf 385069) (lf 123709085573265) (lf 67076786634802) (lf 385069)))) (node (node (node (lf 9798992004) (lf 15906218149) (lf 1794259) (lf 141303956185273)) (node (lf 95117487743109) (lf 846777897163571348) (lf 69825364451415) (lf 1157564759124410608)) (node (lf 17593863946260) (lf 125907840344261) (lf 128108608413863) (lf 3342673)) (node (lf 125905692598437) (lf 15906611405) (lf 69826572574767) (lf 1966192))) (node (node (lf 13221666949) (lf 16040452263) (lf 47834259308566) (lf 17114816699)) (node (lf 7674638256168252850312) (lf 8254906427) (lf 17114587355) (lf 3178765)) (node (lf 12550627475) (lf 12027736546106405347334) (lf 136904835915977) (lf 3187075)) (node (lf 127004935774343) (lf 14027448463) (lf 1144046262788145326) (lf 138552827412566))) (node (node (lf 13355901063) (lf 91882494582086001678942224) (lf 14967087323) (lf 1153060609606910140)) (node (lf 1677893651) (lf 499757) (lf 141302345474209) (lf 3309863)) (node (lf 12819030159) (lf 43985364631620) (lf 9150634525732254580904) (lf 109961363914776)) (node (lf 101716168335497) (lf 53331750395921) (lf 9445818464107210014928) (lf 139653412798566))) (node (node (lf 79791760605864921497911300) (lf 102266662445202) (lf 8389369933) (lf 9445881521099734106334)) (node (lf 1237015) (lf 139650796044462) (lf 59380406698020) (lf 3178821)) (node (lf 6509830161) (lf 1794255) (lf 132507057823917) (lf 131952670539816)) (node (lf 1532077) (lf 132506252353741) (lf 2023603) (lf 1532077)))) (node (node (node (lf 2483101701) (lf 1433647) (lf 14161584277) (lf 136905708339384)) (node (lf 13892722831) (lf 101716973658265) (lf 12913288357382577635406) (lf 3162371)) (node (lf 101715094462613) (lf 15369609413) (lf 9076870068535266394278) (lf 3318163)) (node (lf 125906229502117) (lf 5436465223) (lf 13503584177088541343790) (lf 117661166649416))) (node (node (lf 1543577607) (lf 1450033) (lf 1108007568553951430) (lf 68727664902236)) (node (lf 3422724115) (lf 12550824091) (lf 17114587343) (lf 3211543)) (node (lf 6241394709) (lf 127008023060679) (lf 132506789388489) (lf 1179664)) (node (lf 126455515504774) (lf 16040845519) (lf 62129856946225) (lf 131956428636256))) (node (node (lf 13745036271623) (lf 97318390276241) (lf 16846151899) (lf 2089087)) (node (lf 3556974613) (lf 8389107765) (lf 9445746397716005126304) (lf 3244331)) (node (lf 999903581619536014) (lf 114912455614661) (lf 62129722662989) (lf 126454038577176)) (node (lf 128104447385737) (lf 62128917192721) (lf 9445818464106941382832) (lf 138555109113976))) (node (node (lf 110511187370119) (lf 32988906012708) (lf 16980353243) (lf 9445881518900173848766)) (node (lf 1252047976952643590) (lf 34088887386144) (lf 128108474179749) (lf 3211591)) (node (lf 123705863905425) (lf 7315529805) (lf 139104127590605) (lf 1474612)) (node (lf 3288703013) (lf 132505178546321) (lf 1859795) (lf 3288703013)))) (node (node (node (lf 4630814725) (lf 4228243495) (lf 14094467220) (lf 8389615707)) (node (lf 13892968591) (lf 101716906541208) (lf 123710025162959) (lf 3252619)) (node (lf 101715094446217) (lf 1630279) (lf 9076870067985174806694) (lf 3342701)) (node (lf 1026915284316102788) (lf 7449731143) (lf 132507192058031) (lf 131954818023496))) (node (node (lf 4764917767) (lf 7583703087) (lf 1108007568553853078) (lf 141304224768237)) (node (lf 10403094675) (lf 4094124085) (lf 53332689952801) (lf 3326235)) (node (lf 414348759649124364) (lf 118211393151111) (lf 128108474212521) (lf 125353990062096)) (node (lf 26940786663433) (lf 1712209) (lf 62129789829168) (lf 126459138850916))) (node (node (lf 22541666164741) (lf 797232803100295312) (lf 9224371956933029675162) (lf 69827176415294)) (node (lf 99516071190675) (lf 103916332548268) (lf 6913040483) (lf 3178801)) (node (lf 270361) (lf 936859236700815496) (lf 62129722466349) (lf 139648178307096)) (node (lf 8560081976655523119240) (lf 123709085573321) (lf 1007667) (lf 8560081976655523119240))) (node (node (lf 92919001325701) (lf 103916265447603) (lf 16980353229) (lf 141304359002337)) (node (lf 14429659287) (lf 4026925088) (lf 1044961022799544484) (lf 3162443)) (node (lf 29139809902597) (lf 7315628109) (lf 1080994217999302828) (lf 131953475846196)) (node (lf 7315365933) (lf 8855446076609906966672) (lf 17114800375) (lf 7315365933))))) (node (node (node (node (lf 1106053) (lf 15906250925) (lf 5839151123) (lf 16577781975)) (node (lf 110512261177481) (lf 101716973625493) (lf 53332690001999) (lf 141304224751841)) (node (lf 13745439023113) (lf 1459208065542299652) (lf 60480052543526) (lf 3342667)) (node (lf 10773132750418941878276) (lf 14832738501) (lf 62129856897103) (lf 1835104))) (node (node (lf 10000375941) (lf 16040468655) (lf 52232641372183) (lf 16980599003)) (node (lf 7674566190327676371080) (lf 4228358203) (lf 17114603743) (lf 3178761)) (node (lf 828750302635278472) (lf 56630687948871) (lf 136905372803303) (lf 3309935)) (node (lf 1324114368627269638) (lf 14027448519) (lf 140203773452463) (lf 126458199326806))) (node (node (lf 13355786375) (lf 7583703081) (lf 6376087635) (lf 141304224522429)) (node (lf 14161240211) (lf 4094074925) (lf 53332488618016) (lf 3211559)) (node (lf 12819112091) (lf 1035945575865442438) (lf 9150666052579048063176) (lf 92369177608216)) (node (lf 26391030824968) (lf 53331750395977) (lf 141303419347153) (lf 131956831289446))) (node (node (lf 40134926016521) (lf 12550840499) (lf 68725987057741) (lf 141304358887647)) (node (lf 12147957909) (lf 1432213954964701230) (lf 55531981545509) (lf 3277119)) (node (lf 2214797329) (lf 181425459019852) (lf 13429788191944442740780) (lf 123156577386536)) (node (lf 483373) (lf 132505178595473) (lf 2056439) (lf 483373)))) (node (node (node (lf 1089541) (lf 12684992653) (lf 1728659) (lf 140754200477928)) (node (lf 112161729912964) (lf 828761849185206420) (lf 69825364418639) (lf 1157564759124345056)) (node (lf 13745371906056) (lf 15369576645) (lf 127008828350631) (lf 3277149)) (node (lf 99517145063557) (lf 14832738445) (lf 69826438291535) (lf 2031736))) (node (node (lf 13221798021) (lf 16040583343) (lf 51682885550102) (lf 16846119099)) (node (lf 7674638256168252833928) (lf 12819341499) (lf 140202699579599) (lf 3326221)) (node (lf 14698373275) (lf 118211393167559) (lf 136904835915945) (lf 3219847)) (node (lf 127005338427527) (lf 14966972615) (lf 1144045712428351662) (lf 139652339056726))) (node (node (lf 13356032135) (lf 97318524493969) (lf 16846135515) (lf 1153060609606779068)) (node (lf 29138736029715) (lf 8389107757) (lf 1153045214564942032) (lf 3326247)) (node (lf 855771900466610318) (lf 40136872591368) (lf 9150666052579047833768) (lf 117657945423896)) (node (lf 128105521160359) (lf 62128917192777) (lf 9445818464107210014896) (lf 136355548954736))) (node (node (lf 84122371432583) (lf 1482805) (lf 12839492374438441861196) (lf 9445881521099734106302)) (node (lf 47830433718291) (lf 4228358193) (lf 55531914428452) (lf 3195205)) (node (lf 10805780625) (lf 14631420108) (lf 139104396091597) (lf 136350717116456)) (node (lf 1532079) (lf 123709085556881) (lf 2056419) (lf 1532079)))) (node (node (node (lf 4630585349) (lf 3288719399) (lf 14832672917) (lf 140754200363192)) (node (lf 11745222791) (lf 136901614280873) (lf 123710025195735) (lf 3187075)) (node (lf 88520954929289) (lf 13758931077) (lf 8781695141208057757862) (lf 3178861)) (node (lf 125905692565637) (lf 6376005711) (lf 13503584176538181550126) (lf 123158724870216))) (node (node (lf 2617319431) (lf 3288719401) (lf 999917328870719638) (lf 68727664902204)) (node (lf 1812127763) (lf 16845856923) (lf 9371954918371161194702) (lf 3277079)) (node (lf 4093812749) (lf 118210990497927) (lf 132506789388457) (lf 109960827043856)) (node (lf 1384489) (lf 14966972559) (lf 62129856716849) (lf 136354475212896))) (node (node (lf 22541666164743) (lf 132503030833321) (lf 14967070875) (lf 69826438225983)) (node (lf 29138736029701) (lf 8389107757) (lf 1153045214564843680) (lf 3260715)) (node (lf 999903581216882830) (lf 114912455614601) (lf 62129722662957) (lf 131951596797976)) (node (lf 101716705222793) (lf 101553310987325458780586000) (lf 9445818463007429755056) (lf 139654620758136))) (node (node (lf 110512261111943) (lf 32988906012692) (lf 15101305037) (lf 9408965512754617893054)) (node (lf 10268893331) (lf 4161241136) (lf 130307497435301) (lf 3227975)) (node (lf 1351717) (lf 5436448781) (lf 139104127590573) (lf 109963242962996)) (node (lf 4094042157) (lf 132506252353681) (lf 1859763) (lf 4094042157)))) (node (node (node (lf 9463472261) (lf 7449468967) (lf 120960373522580) (lf 8389615675)) (node (lf 44532435656713) (lf 136351858458792) (lf 140202833862871) (lf 3260675)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 132506789404901) (lf 3211631)) (node (lf 1368103) (lf 5302181903) (lf 140203907735759) (lf 136352864600136))) (node (node (lf 4765048839) (lf 3288703017) (lf 9076798001593970114710) (lf 141304224768221)) (node (lf 12013707411) (lf 499771) (lf 53332555735073) (lf 3178789)) (node (lf 414364153214615572) (lf 127007486173319) (lf 136905372803273) (lf 131951059927056)) (node (lf 26940786647049) (lf 53331750412361) (lf 62129789599792) (lf 131956697071716))) (node (node (lf 40133852209157) (lf 1466419) (lf 1810525) (lf 69826371108926)) (node (lf 10268876947) (lf 138551150198956) (lf 15504023779) (lf 3244337)) (node (lf 6509830169) (lf 8560226109437932765320) (lf 68726792429645) (lf 98967321215016)) (node (lf 8560118005452542083208) (lf 132505178595529) (lf 811091) (lf 8560118005452542083208))) (node (node (lf 110511187370117) (lf 101716973740181) (lf 1135030266232520908) (lf 141304358969585)) (node (lf 118207768879239) (lf 1613893) (lf 1062975421309026468) (lf 3195211)) (node (lf 55528894308389) (lf 3984911095072614285324) (lf 1135039063399170220) (lf 136351522422836)) (node (lf 7315234829) (lf 8855446076609906933904) (lf 16712130791) (lf 7315234829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19723edc3230851 0x176c32e47dd8c36 0x1d403f800c8fbf 0x181425784348fc3) (w 0x1f96191842e8fc7 0x14523f3c4670981 0x196a3f4c5ed0bee 0x62c2be47eb8b0a)) (q (w 0x10541c482910322 0x17c433647ed8bf2 0xb418d47ef8bd6 0x192c20c841b0ad2) (w 0xdba3f8c40d0c4e 0x1fd625287f38936 0x106a3fbc5e30855 0x192a3fcc64b0be2))) (q (q (w 0x181421c47fb8c4a 0x323ffc0fd0ffb 0x200e07b880181f6 0x10de21b85eb0879) (w 0x107221ec49d065e 0x9da402c0e90622 0x201e2f182c901aa 0x1fea365c7250d95)) (q (w 0x179c32548098cf2 0x20360b881269017 0x106a407c4dd0a09 0x15a43fd481181ce) (w 0x1db43b987710ed2 0x205639786fe9027 0x48240bc6250c9d 0xb6c327481982e2)))) (q (q (q (w 0x7c240dc67d0c4a 0x19e4307481d85d6 0x102c25987fc903f 0x208e2a286169043) (w 0x2096187856909f1 0x10ea413c53d09f1 0x128421c4829866a 0x20b62ed86589057)) (q (w 0xc2c20c482f8852 0x20ce312864c9063 0x208a41ac337086d 0x19f440b4823852e) (w 0x1ad635a80f2906f 0xa3241cc53f0c2d 0xc2c210483b8bda 0x20fe1f884d8907b))) (q (q (w 0x210622f85510ca1 0x1774130865905cd 0x211607387769087 0x194a423c0e70ee9) (w 0x39c3c048498ad2 0x2136073877c9097 0xd9c36c87150e09 0x1804309484f83d2)) (q (w 0x384134828c90a3 0x2156070800c90a7 0xe7e1cf83a3105d 0xe8e0f486a50db5) (w 0x13ba36dc40b0835 0x12cc3ff482f8bc2 0x1dd414a87608fff 0x1ae635286b890af))))) (q (q (q (q (w 0x194a42cc29b0f1d 0xcdc21d485b8ade 0x217e24484c490bb 0x218614885f9083d) (w 0x218e2fe86790c21 0x194a432c2970c21 0x128421b48678aa2 0x21ae310865c90d3)) (q (w 0x7a2436c47b099d 0x17f430946d98db2 0x21c623c883690df 0x5c4439c4a709ad) (w 0x21de2c2865e90eb 0x21e629881ad03c1 0xdba43dc3890b99 0x21fe226887d870e))) (q (q (w 0x220607f80f90019 0x18e2441c2c904ed 0x9ea442c46b05aa 0x3a442a488782fe) (w 0x22262a9863a90ab 0xb7c1b280230521 0xc2c210847d0706 0x1034207836f001a)) (q (w 0x113c2fd488b8bf2 0xc2c006836f04d2 0x222c20e841b0622 0x6c40f581ef10aa) (w 0xe0c210488b852e 0xdbc3f0830b06ca 0x1a3a446c40d081e 0x113c33b85810ba2)))) (q (q (q (w 0xd541b7844d08ea 0x107420d830b061e 0x37c0064355911a 0xd54447c0e5111b) (w 0x2246042812086ab 0xd92449c15905f9 0x11fa44ac3bd00a6 0x107420d8317089e)) (q (w 0x220413685fb112f 0x226e20584389133 0x226608a80f91131 0x21fe20e887f0835) (w 0x198c318489d911e 0x18e2331c1ef08aa 0x227421c489f8c36 0x225c44048a18816))) (q (q (w 0x1dd244bc40b022a 0x22963a588a38532 0x106c136863f0bf5 0x102c450811501f2) (w 0x9d208ac1b103de 0x115c25b463f82fe 0x229e0aa814f075e 0x1434027833106a9)) (q (w 0xc3c27e43558a22 0x22ae31785fa9153 0x18e2456c0cb04f5 0x222c30a48af8bba) (w 0x22c624484289117 0x1224459c3cf0989 0x22de3ab88b582ca 0x1c7a45cc0bb0019)))))) (q (q (q (q (q (w 0x164c45dc367102a 0x22fe17f834c917b 0xbf2460c4031161 0xb2417e48c385a2) (w 0x231e0b684c4918b 0x1a6a464c6250cd9 0x232e00286d50e56 0x13e427e820d0afd)) (q (w 0x233e31885fa919b 0x702468c2db03e1 0xb6446848d382fe 0x2356165863691a3) (w 0x1c0246bc13102ad 0x176427648d98e56 0x237612385c091b7 0x13ba46fc57509f1))) (q (q (w 0xacc17648e182fe 0x1a8a176c15502a2 0x9a406446a38d4a 0x116622c85fa8d4b) (w 0x238e3c485530f19 0xdba472c3cf098d 0x17542e783a70ae6 0x175410385cc8ae7)) (q (w 0x23a616582f891cf 0x23ae2ff850d0c1d 0x23b62e688e70b01 0x6c2474c16b11d1) (w 0x7c20e5c2230396 0xb2c17e48ef8c5a 0x23ce12381c491e3 0xf3c1a848f580d2)))) (q (q (q (w 0xd4247cc06911ef 0x8d417e48fb80d2 0x44a47fc5d511fb 0x17fc307490181aa) (w 0x23c612388f09207 0x1312482c0ed0221 0xef4263490787aa 0x1a7434d80049213)) (q (w 0x1a7620888aa8d37 0xd3a455c02f0335 0xe8c394490b80d2 0x243e11a82fa921b) (w 0x7c2488c2690019 0x232c0f449138356 0x24561e7834c9197 0x13aa36ac6d503d1))) (q (q (w 0x56408949178bb2 0x1c0638083669233 0xa4c146818f1221 0x19e433f87d09223) (w 0x1f6434287d29237 0x91c46947d99236 0x2476104828c91a7 0x1312062c0c504d9)) (q (w 0x15dc27d491f82d6 0x248e2ee865c9243 0x1a5634b86950009 0x19ba34bc0cb0219) (w 0xb8c48649258c4a 0x196432e82210b26 0x249e06b8112921b 0x1e12494c05f0225))))) (q (q (q (q (w 0x11d41b7492b8912 0x107420d8387125b 0x24c623e892c925f 0x2ec006802d0832) (w 0xcec2058439125e 0x1204495804f0bfe 0x1d9447a87949257 0x5ac45949338f52)) (q (w 0x1dd440388b0926b 0x24de19a8785063a 0x1e0c49cc8b30f19 0x1a14495816b1277) (w 0x24ae3a588eb126e 0x23ac49586790f25 0xa5c46889109257 0xcc444549118356))) (q (q (w 0x1dcc47a87a31117 0x67c2ff87d91222 0x19e4319850f0a1a 0x222a47ac04f10aa) (w 0x143c286804f0bfe 0xd0c205892e9117 0x24be0b584c09223 0x6dc499848908be)) (q (w 0x24dc460841a926f 0x6dc499804f10aa 0x244419d831d033e 0x13c42a86851116) (w 0x1d2c475892b11ea 0xcec42f89329183 0x222c3b18911079e 0x21540cf876d02d6)))) (q (q (q (w 0xa5c30a4911809e 0x23d446089111267 0x17fc47586851256 0x24ca460c74b0a1a) (w 0x10ba47ac50d0bfe 0x17fc30a49118912 0x23d43b0492b8a1a 0x24de18c84fc9267)) (q (w 0x7bc0f588c105bd 0x3b40b58110927b 0x21fc3c1843900d2 0x1d2c2ff833b0816) (w 0x222c499804f10aa 0x24ce017800c90ff 0x10842fc840f0522 0x24f402788550836))) (q (q (w 0xda425c88c108fe 0x222c43f834306da 0x1a4088487f809e 0x23d443f81b09117) (w 0xbfc48a487f809e 0x24f617082f891eb 0x1cd449fc24b05f9 0x250e45782769283)) (q (w 0x251606a82cb04ed 0xb2c2358947915e 0x23043a587911293 0x252e22f84c69183) (w 0x22124a6c0d50219 0x122426048858c36 0x25461e884c4929f 0x1082463c3d1118d))))))) (q (q (q (q (q (q (w 0x91c17e49538632 0x255e034811292ab 0x1dca4acc47f0835 0x22c24adc7650912) (w 0x11ac4a7495d880a 0x2586174867692bf 0x21fe43f88c10ee9 0x1852460c5dd04ed)) (q (w 0x41428685ff114a 0x1e4053496390fe 0x259e03388f292cb 0x1854307829b0229) (w 0x143402785ff0676 0x258c137887f0a1e 0x258e14d8614822b 0x25a643f850d0bfe))) (q (q (w 0x19c39a816f0159 0x1e343c188f300a6 0x17524b5c3b3074e 0x88c4b5896d8d0a) (w 0x67c4b481b10ec2 0xe9c43f85110a1a 0x45602781150686 0x6c40f5822906a9)) (q (w 0x1854307829b0396 0x143402785ff022a 0x17ea08ac87f0972 0x1e424b4c131018e) (w 0x154c31a4115822a 0x18c6318896892d7 0x314318845b08b1 0x7bc115822902ae)))) (q (q (q (w 0x13c30a829b0362 0x114c44e415784de 0x12e402788a1096e 0x14342ff8157075e) (w 0x454319887f0a1e 0x114e19d88a082af 0x244222cc26d119d 0x116e3c280ed063a)) (q (w 0x7bc22d840b1131 0x17fc30a829b0362 0x12e4287850d009e 0x9bc08a863310fe) (w 0xad42fd415782ae 0x91417e42b5856e 0xb2c0b78745056f 0x229c076842c88b7))) (q (q (w 0x17ea25bc31d0f5e 0x55406284310cc6 0x3160f780fd029e 0xd5422c836d0685) (w 0x229c25b80f70806 0x12e4287804f018a 0x8ac0f781eb04de 0x56422d40c58452)) (q (w 0x72c0d88773018a 0x21fc02785ff0536 0x18540ab81150c66 0x1c42062c50d0bfe) (w 0x12540abc367102a 0x116631689608863 0x116e14d80890251 0x256225bc24b0e69))))) (q (q (q (q (w 0x1cd402980ad0236 0xda41d3896711e6 0x17c431583430f06 0x8ac114867706aa) (w 0x1e340d8876103d6 0x67c495829b0396 0x12e4288804f0bfe 0x19fc08a863310fe)) (q (w 0x7ac1aa419f818a 0x17fc14d81cb0362 0xd0c062866b0972 0x21fc027819f075e) (w 0x67e28685ff0c2a 0x114c44e88970ced 0x102c14d81b10452 0x143402785ff0c2a))) (q (q (w 0x45431984b90a22 0x3140cf833b10fe 0x45614c8614818b 0x185406288a310fd) (w 0x17fc307850d0bfe 0x128426840c58a1a 0x72e03481c4833f 0x10821aac5790335)) (q (w 0x15442de445385fe 0x143e0ae82fc8a1b 0x143a288c40b0839 0x1a043c3463185a2) (w 0x198e06288eb0f26 0x13b2335c15905f1 0x21fe13c88158bc2 0x225e2ea83850b9d)))) (q (q (q (w 0x10b444cc5df0a09 0x22862c28658913b 0x17fc29084df0a31 0x233e24e8434914f) (w 0x4c2475c40b0875 0x137428348f3881a 0x1bbe39786ee9223 0x14e430a492b8e16)) (q (w 0x163c2c8884e92b3 0x259e2ef850892c3 0x24424b4c52d0c29 0x8c147496f8b0a) (w 0x142a4b8c0e30252 0x176428249738b06 0x25de073828e92eb 0x19624bcc3e909b1))) (q (q (w 0xa2427f497b8c36 0x25fe1f184d692fb 0x135a4c0c4a109ad 0x18da4c1c3e3093a) (w 0x8409149858aa6 0x9420e4987824e 0x18524c4c0e50252 0xa324c5c5ff0a42)) (q (w 0xf4c1a9498d81ce 0x194a4c8c067131f 0xbfc277499388f2 0x265e2b4864c932b) (w 0x10724ccc0470a31 0x16144bd499b81ce 0x267e2f7866e933b 0x14624d0c5f70515)))))) (q (q (q (q (q (w 0x17dc14749a38c06 0x269e205899a934b 0x10da351c6a30009 0x186c31a49a9892e) (w 0x26b603383529357 0x16fa4d7c1ef05bd 0x247414749b18b0a 0x26ce24f87fc923b)) (q (w 0x1cfa4dac5850b79 0x4a24dbc247048a 0x137428449b9899a 0xeea4dec3231377) (w 0xc3c0ce49bf812a 0xfc429483629383 0x271623c841a9387 0x26224e3c4df0a25))) (q (q (w 0x186c32d49898bd6 0x272e16887909393 0x19d433885a111dd 0x273e16887a0939b) (w 0x23661b388d90de1 0x166422c881d1399 0x17bc27f49cd8c06 0xba433849d18c96)) (q (w 0x19d24e9c8ef03e2 0x183a339c6730bce 0x180430a46758c02 0x275e345883893ab) (w 0x25a243cc07710f1 0x123c1cf49698bfe 0x1a863508004873f 0x1234cc6990009)))) (q (q (q (w 0x1b440f440058d3e 0x1b4636981e88d3f 0x9920f4c6d703d1 0x1bf41b342658dc6) (w 0x1b5e37f83668da7 0xd9a371c70306cd 0x1c1c1b346fd8e0a 0x1ace39686b286cf)) (q (w 0x1a7a362c72d0d89 0x1cb4369469f8e5a 0x1bfe39787188da7 0x1b4234cc72f0d31) (w 0x1cbc36b46d18e5e 0x1b0639586c08daf 0x1bc2364c72b0d91 0x1cac37b46f18e56))) (q (q (w 0x99639582648def 0x12381c7250e45 0x1c940f440058e4a 0x1b8e39286e283d3) (w 0x1a8237cc7150df1 0x1c5437e46a18e2a 0x1ba637586e88dfb 0x1b3a35ec6eb0d79)) (q (w 0x1bac35546cf8dd6 0x1ac637586b08d57 0x1b82357c6eb0d5d 0xdac3f846e18dd6) (w 0x1c162f082788dd7 0x13fa383c17f10fd 0x117c2fa863b0aa2 0x13c238ac421083a))))) (q (q (q (q (w 0x20bc13a471982fe 0x128c1b7472382fe 0x103c188800c8e4b 0x1cae23c841b0842) (w 0x1cb613182611195 0x1cbe13d827702fa 0xfc429a830f06c9 0x2474011819c8fe3)) (q (w 0x205413a487f851e 0x18a412b82dc93b3 0x15a4329864b0bae 0xfb42e649db8a6e) (w 0x126439249dd8ad6 0x277e108864e8e4b 0xe242f889e18afa 0x11e43fc841b0842))) (q (q (w 0x247416f828c93c7 0xd8a4f2c5f30c5a 0x213a4f3c3f10a86 0x13b427781f906f6) (w 0x101c192869a93d3 0x1dea192c42b085e 0xbea4f5c77d0b0a 0x63c14749ed8496)) (q (w 0x27864f0864a93df 0x128c4f8c3e3099d 0x2044207800c93e7 0x10641c489e093eb) (w 0x27de23c87fb0c4a 0x107a4fcc2ff09d5 0x177431f49fb85fe 0x5ac47249fd930a)))) (q (q (q (w 0x280615d82fc93ff 0x1b4c0c086ed060d 0xd4a501c4ed09d6 0x8342be4a05879e) (w 0x6840d188ca940f 0x282e31286709413 0xa34015820d0339 0x194c32785f30516)) (q (w 0x283e2d6851c941b 0xd9a435c48510d5 0xd9a508c3c30796 0x34c0894a138aaa) (w 0x131c42085c0942b 0x104c08080c89083 0x1ade00286b6942f 0x286e01d8a1981ea))) (q (q (w 0x287637e871b0acd 0x219a50fc4850981 0x288626385c108be 0xdba273c4e70bc9) (w 0x160c2df4a238952 0x289e314864e944b 0x32514c0910019 0x287a515c1030202)) (q (w 0x34c50d4a1f88c6 0x44c08881c5019a 0x13b40c083069437 0x28be2ec8a2d89d6) (w 0x4ec15382e50745 0xbf2518c6af0116 0x43405b8a31059a 0x17402b86a3019a)))))))) (q (q (q (q (q (q (q (w 0x28441e583d51436 0xbc18d4a31943e 0x1e4c51882fa9467 0x16c425c86911442) (w 0xcbc1b74a2182d6 0x181420584351463 0x11f423a87830966 0x160c2de85510ca2)) (q (w 0x12cc17d82e10cee 0x18943028841079e 0xd72510c16b1442 0x28843c24a358666) (w 0x28de1c6864e9443 0x20c251cc32f0fc5 0x12ac1b74a3b88fa 0x1a8251fc4b1147b))) (q (q (w 0x16142824a41819a 0x1702522c4dd1487 0xd4c523c1c709d2 0x2802524c069079e) (w 0x22a510ca2102d6 0x4fe09f814101a6 0x20d2510c2471441 0x154c27548358206)) (q (w 0x293630d89849497 0xd9c2df83a10989 0x18745014a4f9422 0x32c20d4a038bb2) (w 0x2176081885c94a3 0x71c278805d060d 0xe8c15387dc94a7 0x88417d4a558b2e)))) (q (q (q (w 0x1374529817b14aa 0x1b5c376871f145a 0x12fc25d8a4f0da6 0x280c4c2863508c2) (w 0x17042de83c30796 0x10da25fc5531492 0x187c31c4a038962 0x293e16886389493)) (q (w 0x1e2252ac6050ced 0x28841238791097e 0x16240d08506897f 0x86410d865a9443) (w 0x86410d865e94af 0x296e065811294b3 0x70a52ec2a30525 0x297e02b81110076))) (q (q (w 0x298636987170ac9 0x2982531c05d0385 0x1b4c3844a6183f2 0x10d2532c3d90e13) (w 0x1592533c607066a 0x11d45184a6983f2 0x102c51d841b086e 0x29b635186f294d7)) (q (w 0x29aa537c01b060e 0x44c08880cb01da 0xdd427881bf14d7 0x29c61a48a6506e2) (w 0x1214538806314d5 0x2322535c3970902 0x181c2cc8a718cf6 0x29ce3c6878b0f26))))) (q (q (q (q (w 0x29a45168a7589ba 0xf6438586ef0dfe 0x29de1a483970902 0xdc41ba8a7509d5) (w 0x44a53ac48114ee 0x91453a4a778036 0x130426384bf14d6 0x1ae41b34a6b82d6)) (q (w 0xe8a53aca5f01ea 0x8dc17c836705c6 0x5dc0fa8a5d0576 0x44406580b314ea) (w 0x1e0c03483c70226 0x12141cb81b7020a 0xf4274890a94eb 0x1c5c35980f514be))) (q (q (w 0x44c05981f90aca 0x1ada359c0690222 0x297c27880f50606 0x1a408881130166) (w 0xaa413286d481eb 0xaa611688d084cb 0x286401e84e71215 0x297415d82f904ca)) (q (w 0x112407a81770302 0x8dc11f8431088e 0x44406580b30d66 0x1e0c03483c70226) (w 0x12fc0db826f020a 0x13045358a75072e 0x196a132c16b098e 0x9943c844498b26)))) (q (q (q (w 0x139e0fb863a84cb 0xb0452446b38ac2 0xdc448b86348d6f 0x18745274a498abe) (w 0x131c5248397109e 0x24ac1ec4a4f8d6e 0x1acc11b8a4e9257 0x2972132c26502d6)) (q (w 0x99449746b382ee 0x293e539879084cb 0x2442535c03d0a11 0x13b2539c21b042e) (w 0xe842824a7589ba 0x17453b4a798736 0x44405986a294ef 0x29ee0df81810226))) (q (q (w 0x1b7a535c03b14d5 0xdc418346df8d36 0x29fe2cc85d494fb 0x298a540c4dd09d5) (w 0x1c5c38e869514f6 0x29ee1df870094c7 0x2a0e1bc837d09e1 0x2a1638080cd0d35)) (q (w 0x213a543c37d14c1 0xbe41718a8988d2 0x44c0658a5d0576 0x6dc0828177037e) (w 0x110c11f823702d6 0x1c7c2244a8b8916 0x176442786d705c6 0x2a2c54184ed14ea)))))) (q (q (q (q (q (w 0x12fc221848b150e 0x112611f823704ca 0x29a4545c3a30e39 0x28b42ec8658951b) (w 0x118c42783bf0732 0xb8c54683a30de6 0x32c52e82bb05f2 0x4140bb81bf0226)) (q (w 0xdcc11f8237036e 0x21aa516c16b098a 0x21ae5468a8705c6 0x13b453a85d91219) (w 0x2a34276486b90d6 0x197c32c82e30bb2 0x28b41b9886b0732 0x99425f8449098a))) (q (q (w 0x112611f823702d6 0x21ae17186230cb9 0x13aa516c4430861 0x3345374a8786fa) (w 0x32c22f86da94df 0x2a4626e8a6a951f 0x6fc0898a8f04c9 0x102c20f4a8f82d6)) (q (w 0x1e4c2598a4e9527 0x28b65418a2c952b 0x1bfc1838a6909e1 0x13141ec870b0dde) (w 0x298a183ca83145a 0x29bc2788a69019a 0x4440868069037a 0x69a377ca8314be)))) (q (q (q (w 0x1b1c53486ff94ea 0x2cc35186990e3a 0xd7a516c1c30226 0x1d14294833507ea) (w 0x298e3e987a30f9a 0x1abc04582bf0275 0x29be5348a8d0e3a 0x12041cd89bb149d)) (q (w 0xbfc2598a62952f 0x2a0c5278a6f09e2 0xe544dd8a19016e 0x41c1838a97098a) (w 0x28b40298069037a 0x1bbc5418a5f047e 0x6f60b58245046e 0x137438b86c5034d))) (q (q (w 0x70c27884ef14d2 0x2a0c0de805d14ee 0x99425f8a8f14be 0x6f611b816b0892) (w 0x1962183c5510c95 0x112624584c50732 0x1b162b081f70c6d 0x18da377c2e305f1)) (q (w 0x11ac0de4a2d922e 0xf441a941bd84ca 0x158446d86c484cb 0x6f60de87888d8b) (w 0x1a4a273c1f909cd 0x293e33886770b32 0x7f40e08a5f0dfd 0x1b9c36886cb02f6))))) (q (q (q (q (w 0x28bc22446e58dca 0x286c37e856500d2 0x1bb438b846308d2 0x1b94173869f0db2) (w 0x1b9617d82fd054e 0x294c0d386cf0de5 0x2a0c52f80f514ea 0x1b940bd81fd0382)) (q (w 0x1740e340f585fa 0xbfc20c46e58302 0x8744888a948dff 0x3d417d822105ca) (w 0x3d60de84bf08d6 0x1c5e52e8177038d 0x44c0e380cb0d65 0x3d60b580f48d67))) (q (q (w 0x1aca50dc0691435 0x13c2359c1b7020a 0xdc44954a2f82ee 0x1b240d3492b94fa) (w 0x13bc10e86d509ba 0x1c32529c2fb0382 0xddc04583d90d5e 0x4ac00286ba86ef)) (q (w 0xddc09e80b70896 0x5dc52e80cb021a 0x18c49582cd14a6 0xaec15386b300ae) (w 0x6dc08282fd05f6 0x131c26083970dca 0x286c07a81bd097e 0x188c32d4005837a)))) (q (q (q (w 0x10741c3847e81eb 0xb6c2b88832837b 0x160b5800486ef 0x1e221ecc67b102d) (w 0xef41b14005800a 0x12fe16086ee8897 0x188e11b823f0db1 0x1e12359c2e505f5)) (q (w 0x19ec1bb4005800a 0x1aee37382e686ef 0x213a373c2bf05f1 0x17c420c46ef90d6) (w 0x24ae181834e8e1b 0x299a50dc30106cd 0xcd41b14a538816 0xfac1b74a5f8a52))) (q (q (w 0x149c4ea4a6387be 0x10741c3831a94cf 0x240708a6f8836 0x29de1b6847e8013) (w 0x1e0a541c6290c99 0x15c43264a8f80d2 0x10e254ac1f111a2 0x2a3c300840b120a)) (q (w 0x11ac2604905800a 0x107254bc791151f 0x216a43ec41b10fa 0x21f4142836f08fa) (w 0x12c454b868510a2 0x2414240840b0956 0x17bc28a485b800a 0x149c33f85990cda))))))) (q (q (q (q (q (q (w 0x19b42f78512952f 0x2a5c2cc80c51533 0x1bf254bc67f0a4e 0x1c0254dc48b090a) (w 0x131254ec48b090a 0x110c24a4a9f877e 0x2a8633f8674892b 0x24ea551c6791065)) (q (w 0x216e42d89050902 0x19da482c4810989 0xf34263493b8762 0x3b418e843e954b) (w 0x216e0b5885a954f 0x2012554c2d105f1 0xb3c17e4aab8816 0xcbc2588434955b))) (q (q (w 0x115c1858a30955f 0x32420e889b0876 0x102c13480e10202 0x32442e800c8193) (w 0x6c2064c40b1556 0x8b628c8513045a 0x1442d86010191 0x326070841c800b)) (q (w 0x2a8a22bc22f0b55 0x6e42de485b946e 0x3251bc4ed1222 0xf4448f4ab18826) (w 0x2ad62cf88ec9567 0x2ade2b7847d0ff5 0x2ae62d082eb0cdd 0x1e1255dc6850c25)))) (q (q (q (w 0x19fc3074005800a 0x105c1484abd8bfa 0x207e2fe881e957f 0x28de26e8585146d) (w 0x992560c3ab0b59 0x164088426580ca 0xc042af84ea9587 0x2b161c4831a8abf)) (q (w 0xd32563c39b0699 0x29e42624ac98642 0x2b2e01f832a94f3 0x1412566c05303b9) (w 0x29e4567c399072a 0x2b4638f859494f3 0x10d2569c24105f9 0x198c28a4ad58952))) (q (q (w 0x198e2fe86550a26 0x2a3a56bc3b10689 0x7c0474ad982be 0x4a200fc0ab015a) (w 0x135a03fc07f01ca 0x184a56dc4a507ba 0x1a044374add8d0e 0x2b7e06f812290df)) (q (w 0x814013838f011d 0xd1a013c0a7015a 0x154c2de408f875e 0xe3e2668420840b) (w 0x1082570c6890c95 0x15a43254ae388f2 0x2b9e27989e095cb 0x25c401285f91335))))) (q (q (q (q (w 0x2ba62a98a2c92e3 0x2662415c0fd1055 0xb2c4444999808a 0x2bb603c812895d7) (w 0x32577c67f0c2d 0xebc1a24af180ea 0x104c579c43b0872 0x3ec0934af58c02)) (q (w 0x2be6037816f15ef 0xc862c383210a09 0x67257dc0ff024d 0x4a257ec02f09ea) (w 0x270257fc1230086 0x15dc32849c18622 0x259e4b387da9603 0x2c0e2b6819509f5))) (q (q (w 0x1842582c5531355 0x31428a4b078a4e 0x137c27d4b098a26 0x27064e084209617) (w 0x17fc29084df1611 0x2c3e2c58658961b 0x2c4607780f10d45 0x2c4e3808367064a)) (q (w 0xc7c1cfc39f0749 0x137452543a58b16 0x2c5619a835a9497 0x282a58bc40b0831) (w 0x247457e4b198bfa 0x2c7618784189637 0xa3a58fc065131d 0xfc42eb4b219382)))) (q (q (q (w 0x118424184c09647 0xb3c27382fc964b 0x2c9e26f85fa89cf 0x106a594c2cb13f9) (w 0x131a595c419005a 0x9a44994b2d82be 0x2532499c293051a 0x5ac0864b2f82be)) (q (w 0x2cce2d086729663 0x2cd634483f709a9 0x169459bc3310a25 0x36c09e4b398c06) (w 0x180c2cc866c81b7 0x1ffe20587fe827b 0x19ca59dc3bd09a1 0x2cfe2cf8b3d8946))) (q (q (w 0x227a5a0c68310e9 0xeb40aa4b4385a2 0x2d1e303843a968b 0x20a25a4c20d0335) (w 0xc3c20e48298c0e 0x2d3625386729697 0x2d3e2cf84b50ce5 0x10ea5a8c6251571)) (q (w 0x10e25a9c439075e 0x5bc4484b558c02 0x2d5e14c828c9123 0x1b6a5acc53f1579) (w 0x20c08f4b5b88fa 0x19e458c411f82de 0x2d7629689029633 0x2d7e20d83870839)))))) (q (q (q (q (q (w 0x1f8a0dec1bd0835 0x91417d4b618676 0x20ae205882a96c7 0x2d962ff85270c1d) (w 0x10825b3c5211205 0x17f43074b6988ee 0x5cc26b4b6b8d02 0x2dbe205843496db)) (q (w 0x2dc621a804d0871 0x10da5b9c3890af9 0x2dc25bac103067a 0x10fa5bbc6010816) (w 0x1a2c3074b798206 0x13ea5bec60116f7 0x12042674b7f8ad2 0x12942674b81877a))) (q (q (w 0x17ac279860e9707 0x19c25c2c7f915c6 0x28ea22bc66d08ae 0xcf421f4b878816) (w 0x2e2e2f8864e9713 0x268a5c6c33906c1 0x268e19c84df035a 0x2e3e2f385f116e1)) (q (w 0xb445c8c15d05f1 0x2e5625088349727 0x39c5cbc30f0841 0x2e6e24f84ce9733) (w 0xbf25cec40b1051 0x15a45414b9f82c2 0x2e862078b4a9507 0x13425d1c4df09f9)))) (q (q (q (w 0x18ac22e4ba5894a 0xeac3394ba78932 0x17c43254ba98752 0x2eae1c083850832) (w 0x230a5d6c17109b1 0x129c5b648c3848e 0x92c1e985be96db 0x2ec6108857e975f)) (q (w 0x18525d9c41116e1 0xe0c5d54bb58a5e 0x2ede14c88509757 0x20a25dcc2470b7d) (w 0x22443f48298826 0x2eee1ef85d490ff 0x131a5a8c67b16a1 0xd6a44ac113112a))) (q (q (w 0xf7c29a8bbd861e 0x168c2e74bbf865e 0x2f060b288c48b9f 0xd725e1c16505f1) (w 0x3fc21b80750752 0x2f1e2cf85d4978b 0x10d25e4c0fd0241 0x2ea42e94bcb868a)) (q (w 0xa3c2fc8810979b 0x39c36d4bcf852a 0x2f4e1878b1697a3 0x13e25eac4110871) (w 0x2d2427c4bd78bea 0xd925a4c5f509fa 0x37c5d04bd987e2 0x2f760b088c497b7))))) (q (q (q (q (w 0x21225efc2e105ed 0x19ec3254be18d12 0x16525f1c6250ad2 0x19e43094be5843e) (w 0x1846342861097cf 0x10625f4c5270c29 0x19f43fd4beb88f2 0x5c40914bed88f2)) (q (w 0x94016812497df 0x2fce24084d097e3 0x2fd60c880dd051d 0x209243fc87f0249) (w 0xf8c55a482589be 0x2ac255ac68306d2 0x181c21b84390682 0x2fde11385ac9563))) (q (q (w 0x2fe60c882670515 0x2fee0d5825103c1 0xd941d88047068d 0x180c2894bfd86b6) (w 0x13e410488aa97ff 0x142410f81a49803 0xde41a64c038a0a 0x18d62ac83c90c6a)) (q (w 0x1a924dfc3e1137d 0x4c2352c40f01c2 0xfa41b742b38566 0x25f43284c0587ba) (w 0x7c24bec5f50be2 0x193c3258211055e 0x2fc13f826c980f 0x1cb6396827684ff)))) (q (q (q (w 0x2b56302841115a9 0x20c2159c2b302a1 0xe54196483188ee 0x302e22f889e9813) (w 0x2a3a4f7c0e913dd 0x236453e4c0d82ca 0x26564ca841e91b3 0x10aa607c55109d9)) (q (w 0xfcc1b2482d905a 0x304e03181129823 0xa3a60ac47917a1 0x102c5a54c178bf2) (w 0x166430189249833 0x307615d86509837 0x170417e845f0aa2 0xf540b68c1f898e))) (q (q (w 0xdec1a64c218496 0x309614c86129847 0x309e30a85ed12ed 0x30a630d84890cb1) (w 0x44a08fc295023d 0x167c5dd415b82b6 0x6b419c85189777 0x2fa62ff8be89857)) (q (w 0x219a616c6e906cd 0xc8c47c48678576 0x30c62f8841e985f 0x2712229c0cb08a5) (w 0x13625c5c4791716 0x12244974c338752 0xe542ed88b0925f 0x19fc5834c358892))))))))) (q (q (q (q (q (q (q (q (w 0x30de0b582fc960f 0x175a414c0f91051 0x135a61cc56f07da 0x27121fbc17507ee) (w 0x23d45494c3b8816 0x2a4e2058b5491eb 0x2f9a5aac67b1835 0x180c5834be78bfa)) (q (w 0x27ce34189f2960f 0x2c2254bc603152d 0x14ac5fd4b098bfe 0x2fd614a8bf497f7) (w 0x1baa60dc299184d 0x18944f246eb88ea 0x2bd60058af493cb 0x27da42dc62510b5))) (q (q (w 0x7d436249f78cfa 0x29de1b48a768d8b 0x293a1d2c48f0749 0x24745904a4f8c06) (w 0x10041b483fe9643 0x145c2f4851a87ff 0x145e1348bf48803 0x216a004c40f0011)) (q (w 0xdcc524451b8cf2 0xe961e083a490b7 0x2902470c4dd11c1 0xe442be4a4181a6) (w 0x29260c282788723 0x2fd60d180570385 0x194a613c67d1191 0x2c6c4bb4c3d8712)))) (q (q (q (w 0x184c2f585ed1336 0x10b258dc29901ce 0x30fe191840701de 0xc6a36fc6df0499) (w 0x141227ac02f09ea 0x310e26e8c418646 0x31162b882db0ca5 0xfda623c3f1099d)) (q (w 0xdc0d243f7893e 0x1b5c38884929893 0x312e191842c8e23 0x177c180855509d5) (w 0x2bb60718aec989b 0xf44627c163098d 0x11ac31d4c5188d6 0x199433085fa98a7))) (q (q (w 0x31562d386768ccb 0x236e2a988db1309 0x13bc27581fb0ac9 0x30cc26945658bbe) (w 0x315e33c88c89867 0x85e10b821f0b7d 0x2872587c5db161d 0x31662dd85bf03f2)) (q (w 0x10da569c16715a5 0x213a62dc043008e 0x13bc276837b0aae 0x1884246865898bb) (w 0x31860b9815098bf 0x213a37dc6fb0659 0xdba631c48d091e 0x13021f7c3ef07ca))))) (q (q (q (q (w 0x183a632c4c506e6 0x175a633c6010d0a 0x213a634c235077a 0x180455d4c6b877e) (w 0x31be2ff878a98db 0x692638c6e30e1d 0x2cc53586a10d9a 0x2994120884e98e7)) (q (w 0x83410085d098eb 0x1b434a86a68403 0x62435086c28d2b 0x1b5436481a48313) (w 0x315e2fe8c568d4f 0x16fa63bc48f0cbd 0x1a8c1b34c79879e 0xe1e1c38c3c98f7))) (q (q (w 0x23ca61ec9130801 0x640c440c7818e 0x16ea479c27504ee 0x31f62c58659072e) (w 0xb7235ac6990d69 0x1aea63fc1eb03de 0x60c13a41e983d2 0x6b41a085188d77)) (q (w 0x120c3804c818c0e 0x86c2c94c83890e 0xe341c284d0990b 0xc440728420990f) (w 0x322e074841e9913 0xd0a646c61b0fd5 0x147c28a4c8f808e 0x1c0437b832c9923)))) (q (q (q (w 0x2de61a08b789927 0x2562102c5850409 0x102c5e54c958c02 0x213a64bc60116ee) (w 0x3e40914c998ab6 0xc745224c9b81be 0x2c6e58d8616993b 0x1bea64fc6030cdd)) (q (w 0x22ac27c46fb8d46 0xc6427f48ab89f6 0x100c52882769943 0x13402482ec94a3) (w 0xb405e800c85db 0x243e170890e805b 0x2caa651c40b17d5 0x1aea652c4790816))) (q (q (w 0xb2c17b46bb858e 0x32a63ef87da994f 0x259a655c16b05f5 0xb845a649678646) (w 0xa2e2f6828a969b 0x1792656ca090381 0x5fc53a4caf884a 0x32ce30d86369963)) (q (w 0x300c65ac6a10d99 0x32e62308960996f 0x291265dc17704f5 0x97c13a4cbd8646) (w 0xb84655425f8bf6 0x155c2aa884e997f 0x330e02483449983 0x66a662c24705ed)))))) (q (q (q (q (q (w 0x3b42154cc78056 0x122c2c786589993 0x1a8c37983088917 0x101424684289997) (w 0x98c50c4ccd8646 0x5ec11f81c6999f 0xf6e38483da82f7 0x1c260d183291375)) (q (w 0xf1c1808a87098d 0x334617180f4950f 0x2c3e1ca8b0f0851 0x1a82669c06307ad) (w 0x1a6a66ac11300ba 0x7e42dd4cd7880e 0xe5c5634cd98b7e 0xb9417186d8958f))) (q (q (w 0x3376012812899b7 0x231266fc1f504e9 0x17642834ce1848a 0x33962c288a119c7) (w 0x2a92673c165098d 0x8842834aa588ce 0x5b45b14ce9843a 0x33ae024815096c7)) (q (w 0x33b602b80f1021d 0xcb401c803f0389 0x27b60b389ec865b 0x10b2677c2cd19b5) (w 0x33c658886a30652 0x33ce1b3848d10d5 0x136267ac39d12f5 0x158431b4cf782e6)))) (q (q (q (w 0x33ee01f81c299f3 0x33f632886190cb1 0x170267fc61f0c6d 0xb2413d4d018496) (w 0x9ea682c17f1a07 0x33e2683c2c70306 0x20dc3d14cf9859e 0x342e0dc89109a13)) (q (w 0x213a67fc2c119fd 0x71a686c3270342 0x9ea687c0130032 0x13fa688c179058e) (w 0x2440284d138aee 0x166426f8bfe9a2b 0x14d42804d178a3e 0xaf46564d198ad2))) (q (q (w 0x2b943c64cad858e 0x32ec4e84d1b8c4a 0x32ee2b488490576 0x33ea68ec62706dd) (w 0xd40e14cfb8072 0x70e67d842d0076 0x327a60ecc1d04ed 0x16646484c9f8b32)) (q (w 0x307a648c60309be 0x17bc27c4c1f848e 0x180c2d38c2699f7 0x348628f84f89a3f) (w 0x348e09c813505f1 0x1702690c4df1a41 0x8e62dd85970472 0x1e3207bc0f70019))))) (q (q (q (q (w 0x13ea692c735166a 0x349e29b818d0ada 0x274a694c03506a1 0xbac5994d2b9572) (w 0x552697c8d11a5b 0xace07d80990566 0x9d2698ca6b1805 0x16644764d338bba)) (q (w 0x2e8e2928ba29a6b 0x34de15e82c70db1 0x315269ccd330c71 0x2c8a62ac60305d6) (w 0x34bc1ec4d3b8a86 0x6445d143d98cf6 0x15602a81109747 0x34be128825703e1))) (q (q (w 0x34f60d4809700a1 0xd4a69fc5a71249 0x150c2ea4353877a 0x8f417d4d4187e2) (w 0x35162c6865a9a87 0xbda6a3c1fb04e9 0x13526a4c65b190a 0xbda6a5c68907c6)) (q (w 0x16342de4d4d94ae 0x14dc2b48cfa9a9f 0x1b243804cfb95ca 0xdcc1a64d51834a) (w 0x354e07886a086e7 0x248240bc679102d 0x167428a4d55831a 0x3566252836e9aaf)))) (q (q (q (w 0x13526adc4a51a95 0x129c4f0864b070a 0xdba6aec6250cfa 0x1a245724d5f895a) (w 0x358e2c289749ac3 0x2fe44d0892103e1 0x77c0f1822311a2 0x1cc07d880c83bf)) (q (w 0x150434586169243 0x245e48b896a9343 0x324b5c4810fb5 0x15fa5fcc07d00e6) (w 0x2eb26b2c4fb0712 0x359e4f0864b070a 0x146e28d857d1545 0x353a0efc19103bd))) (q (q (w 0x17fc5da4aa394ae 0x35a60ae810c976b 0x21962fe867910c9 0xa4c133818b03e1) (w 0x156464c4d6b851a 0x33ae0268cea9933 0x145c29b8bf903bd 0x15ac186850083bf)) (q (w 0x2fe625a8d5e8a2f 0x355a6b6c2e91a5d 0x35326b7c1f11226 0x8f46a74d4d85ca) (w 0xd941d383469a9f 0x17a427e4d7186c2 0x35d601b85089ae7 0x158a6bbc53b0c29))))))) (q (q (q (q (q (q (w 0x12243ed4a8b9516 0x35ee0b3893e9af3 0x26826bec3ed09b1 0x2c1c3c94d7f8536) (w 0x1b246414b078f16 0x31ea6c1cd311b03 0x268a6c2c329064e 0x1a8466d49a38a7a)) (q (w 0x11cc23d836e9b0f 0x362e1a1851c9b13 0x180c2d382eb1249 0x363e1f6836e9b1b) (w 0x276c3138d9187c6 0x5413d49db9ac2 0x241e0b689069b27 0x365607883291139))) (q (q (w 0xb946cbc2430d4d 0x14b43074d9985c6 0x26b61e889ac9b37 0x367629385330f79) (w 0x367e3c485330f19 0x36863c185390f11 0x189433783b51415 0x3696688872e9b47)) (q (w 0x1c1e13d88670e0d 0x1002433c5390c1d 0x82c0554da78b36 0x36a6104819a8417) (w 0xc4e189819909f9 0x14526d5c04b0a31 0x18c0ad4dad8b4e 0x36be2ec88a080c7)))) (q (q (q (w 0x36b26d3c3311b4d 0x36b630181f11226 0x7c246fc30d11bd 0x166c59b4db185d2) (w 0x36ce2d185cc966f 0x2c2a40ec2e91039 0x16ac4924b0b8a3e 0x24961ee8b828b57)) (q (w 0x1cba6dac6a11a6d 0xdd450e4db785ca 0x36ee02b81109b73 0x213a6dec0ef0d41) (w 0xe144f04dbf84c2 0x16ae6d185aa9b83 0x192a6e1c2af05b9 0x195c2df4dc19b82))) (q (q (w 0x371e11e8d369b8b 0x1462139c2731959 0x8c46c54cad867e 0x2b7204bc09d012e) (w 0x14d428b409d8c02 0x145e2948da68463 0x30e21fbc68307ed 0x14a459b4add8d12)) (q (w 0x2a360fc8a8c966f 0xaca0efc29503bd 0x8ac04b42b38016 0x8ae1cb8b0e812f) (w 0x15f2139cd0f04e5 0xc6c32782111072 0xe2430b84f31656 0x11e432585eb0832))))) (q (q (q (q (w 0x15f634386130bce 0x255a159c36d0565 0x1a1c5ae4b0f82ba 0x282c68f8c0696bb) (w 0x343e5fc8d2a9873 0x133a68fc2e91529 0x185a3f9c9250fe6 0x11cc2674d2b8532)) (q (w 0x5c456d4d8b8936 0x31ee0308c7a95b7 0x1d2a6d3cdb90b7d 0x1940894db98536) (w 0x11cc6b34dc982ce 0x35b43394dcb8c4e 0x16b25ddc59f1776 0x34f41b18401075a))) (q (q (w 0x16b619c81ad00a2 0xf626b6c07506c5 0x347c5aa4dcd894e 0x373e33d86251b1a) (w 0x374625a85a5137d 0xd7a46bc2eb11ad 0x198a6e9c11100a6 0x375626f85210b4a)) (q (w 0x11ec6c487f512fd 0x134c1f687f488f7 0x2d9223dc47b09b2 0x23446b54dd78d0a) (w 0x11cc24d84d29ad7 0x2e961ee8ba49bb3 0x2c2e26f8c011615 0x36b2600c3390019)))) (q (q (q (w 0x2ffc2568d2f0ae6 0x2d542cc813d05d2 0x7c26edc6250cf6 0x30f2513c8d1144e) (w 0x7bc2ce8bfb191e 0x30f62f7864e97f7 0x79e0f382bd11e5 0x1c1a479c16b0225)) (q (w 0x98c13c470782fe 0x1774224890c9bbb 0x3786077810c9bbf 0x341c13d81850e59) (w 0x379617c82e51bc7 0x1bf460484450851 0x3c42154c098df2 0x111637e8c09088a))) (q (q (w 0x183a6f3ccdb05f1 0x2eac1b74de98d0e 0x37666ec84d91866 0x69a6f5c47902b2) (w 0x87436886c7006e 0x221c17d82bd058e 0x189c4f04037848e 0x37b612388c4834f)) (q (w 0x28921f2c3e509a1 0x28965868247079e 0x1752586c1630e61 0xac2104def8b3a) (w 0x37ce18c89371be3 0xb2417e81bf04f5 0x18944ef87fa837f 0xd2c4ae8b1293bf)))))) (q (q (q (q (q (w 0x13124aec05f077e 0x6fc3b04df5986a 0x1bea0dfc1130eea 0x16cc67e439d873a) (w 0xfcc67b4cfd8aa2 0x1eec3d1874508f2 0xbe46e382fa99ef 0xb946a24dc799b6)) (q (w 0x6fe0ae81be9bef 0x37e626f85231151 0x37ee2ba831509fd 0x7c20dfc1bf0e95) (w 0xefc5894225844a 0x37fe2d2836e9bfb 0x2b32700c23d1bc5 0x2b3617e8113046a))) (q (q (w 0x24da701c24319b5 0x13ba702c4df0326 0x381e00a80170e0a 0x318a704c5ef180d) (w 0x351427784ed06f6 0x17742f082711246 0x31dc62f8a1286f7 0x1a6c36a858d1a9e)) (q (w 0xaf41bd8a491622 0xdee07880ef1a0e 0x3c41bd8e0105ed 0xd341808c8286f7) (w 0x2c4450d834c9427 0x286e2138443090e 0x378a63bcd371bc5 0x354a705c2e505e2)))) (q (q (q (w 0x2924178810d01de 0xb3436c4d5384ee 0x380c17e4e0d857e 0xf241bf4e0385f2) (w 0x20ba1bfc5550602 0x20be0c28a490606 0xc942028c4d0e01 0x361c1bd4c4d8856)) (q (w 0x1e4c6b480ef01e2 0x1e3423c81731aba 0x1e24683882f0a56 0x1e0c6e487350a4a) (w 0x286c4594d878a62 0x5ac4ff83cf021a 0x14ac3c68d870f0e 0x1e0c2928789105e))) (q (q (w 0x11f45fc4a1b8a62 0x98c6a28db49b0f 0x9ec13c82f10bba 0x126c56e836e84f3) (w 0x1e346928d5b04b6 0x1a840b98cdb06f6 0x11e46e4882f0e6a 0xbc668380f101de)) (q (w 0x1784138801709dd 0x378c6a986a10226 0xdec1728cdb1c16 0x341c07880ef0f1a) (w 0x17c457042718f12 0x1fcc1bdc56f1476 0x9c43448d2587e2 0x1e2423c82f10f06))))) (q (q (q (q (w 0x19f42538c3884e3 0x34da178c6250c06 0x30e66e38e0303ca 0x44c02f8d458d42) (w 0x1e4c07880ef02ba 0x1e346b4847905e2 0x344cc85ac9aa7 0x1e0c58e85eb081e)) (q (w 0x381426f80ed1aa6 0x11e4178879304e2 0x276a6a9ca1b1ad2 0x1e4c1388d530d12) (w 0x286c23c8d6905e2 0xf0c60442718eea 0x32aa4edc4891872 0x31dc66d806d0476))) (q (q (w 0x341c34c86a10d52 0x8ec6ef8a488477 0x1e2211dc16b1a0e 0x276c3c6823b104a) (w 0x1314632895d0f06 0x44c281892f0912 0x5ac08680f101de 0x1a6c2138a128477)) (q (w 0x209641783cf1166 0x30844128e070d29 0xd9a412c78d0f12 0x121c588834d06f2) (w 0x22cc02f8443084e 0x20be0b589ff079e 0x103c096847508b9 0x2ce40068bf906de)))) (q (q (q (w 0x20bc3c189a311be 0x137c6aa8e051b5a 0x5ac0db878d104a 0x209631280f101de) (w 0x2ae409e8d871c11 0x209433d8ddb16aa 0x8ec3c986250c06 0x1e1c0b5810d0226)) (q (w 0x1dd450d81b704e2 0x1c468a41bf837e 0x9c613082768477 0xbc20dfc1bf0e95) (w 0x7d417e42f188f2 0x1d8a412c2c704f6 0x301a417c5ff1b36 0x315c17585a51262))) (q (q (w 0x19e431284811632 0x276e2f889949347 0x146428a83b106dd 0x189c20f8913062a) (w 0x137c2f385f10c52 0x5cc59a45198a4a 0x27660bf89d89427 0x351250dc31506dd)) (q (w 0x33c06b810900ae 0x29260b582f88213 0x20b403480570739 0x36ea1cec111085e) (w 0x3c4561482d81e2 0x1a1c5b389e29573 0x23fe15d88fe9587 0x242a561cdd71585)))))))) (q (q (q (q (q (q (q (w 0xb8c3114b3585fe 0x302617e82f91673 0x143261cc40d1435 0xbac119450d8442) (w 0x6fa63bc24f0126 0x12d462b41bf81aa 0x1dd2683c5a518af 0xac416e4d15837e)) (q (w 0xa401280a69a8b 0x73c2894d538636 0x287c53d4d5b8a3a 0x9d253dcc65098a) (w 0x91c5e04d878bc6 0x345668a874a9b37 0x268c6dac1650989 0xef446e49a3879e))) (q (q (w 0x36ee32584d90aa2 0x36de6888db705ed 0xdbc4b283b709a1 0x108418b802907de) (w 0x1cca1dbc41b081a 0x1db2399c2470496 0x5d44628733136e 0xee4028496582b2)) (q (w 0x8ea6e3c33f0a3a 0xe041a683fb063a 0xd2415984d1077a 0x244053423b85fe) (w 0x248c30c8c1c9bb7 0xb246f14c1d8cba 0xe2460e82e50f12 0x129424d836f1436)))) (q (q (q (w 0xcc23c823b0902 0x31fc1768a0e8477 0x283a176cc870ca2 0x1204214831d1a7a) (w 0x10346e3836f05da 0x17ac2f884030bea 0x345423c823b0832 0x14c42d6423b835a)) (q (w 0x343c9823b0f06 0x37c072811d0236 0x8ee14f8d150196 0x2062176c07d1031) (w 0x103c176800d00e6 0xa7c11d8d15138a 0x1ccc5ee87348477 0x3457c880d00e6))) (q (q (w 0x2fbc06f80e50f1a 0x8ee3ba8d150476 0xbb606f80e51001 0x4a41d58d5b053d) (w 0xe04006802506de 0x10b4240831d09a2 0x3b423c81710856 0x17d420185eb15c6)) (q (w 0xbb44e2840d081e 0x8ec68a80fb1a2a 0x1a2423d423b8f0e 0x8ec23dc17105db) (w 0x205431f423b9a2a 0x1c8c06589fa8b5b 0x114c13d48018e0e 0x1e1a229c17f0e46))))) (q (q (q (q (w 0xc6c5f548198476 0x359c5d585f113f7 0x39408d852109b2 0x37a423c868716ba) (w 0x375c2ff8ac30afa 0x345440c8787141f 0x14d45eb8b4a9033 0x10625ebc569061e)) (q (w 0x2c2a5eec475081a 0x10aa585c5690a3e 0x10a23fbc7f714a2 0x3c46d24a518bbe) (w 0xf9c2e94bef81aa 0x2fbc0864c1d8e8a 0x177c4ca4bef81aa 0x2afc27f49958806))) (q (q (w 0xba61748b4e957f 0x321e2b882030ba5 0x357a28dcdc30a35 0x18946038b19169e) (w 0x2c662fe8b51156e 0x2d461b7859f18ad 0x2c6655b8b1908ea 0x301a62bc57506dd)) (q (w 0x184a69ec62505d6 0x2b1420c4d5b8536 0x183a6b3c64b1656 0x17ac6b34dc78a7e) (w 0x189c50d4d678bce 0x2c6a67dcae519f6 0x14cc55e4b1b8532 0x17f43128d0e9bbf)))) (q (q (q (w 0x1082687cab706ee 0x18943fd89e10712 0x32c665887b29bc7 0x154420f82ff0e31) (w 0x303c57047198be2 0x200431f85f10bc2 0x193a607c17f08f2 0x303c15d89930e32)) (q (w 0x1c6623c87070196 0x303e20f80cb1975 0x34b265dc4990279 0x11e46e644b5896a) (w 0x28cc1474e078f26 0x2b8c2fc856f1642 0x382623c89c50ff2 0x355469785cf03e1))) (q (q (w 0x14dc2b485ef0c52 0x382e2b7836e8b9f 0x7c2707c6eb0ff2 0x12645d382b11a5a) (w 0x11ec3a542b1881a 0x277c15888369c23 0xac655b836f08f2 0x15c424d8d4508b9)) (q (w 0x189c2068ae10c9e 0x310c3e64e1388f2 0x2b742e9852b0b06 0xfb457086291a5e) (w 0x1e8c709836f0ade 0xac623c82b10f8a 0x2b7623c80e71c1d 0x19ca6c5cd8b06dd)))))) (q (q (q (q (q (w 0x167c2518e139a7a 0x370c3394e158eba 0x20dc2cf89df0946 0x3546e44e1788f2) (w 0x12946a581730e8a 0x11e470b87a30f02 0x352e23c847b1c2a 0x2b8c2fc89ef0635)) (q (w 0x11e440880e7052a 0x33c422383249c2b 0x1ca439086d71622 0xc0c18085950e3e) (w 0xc8c2758c3f101e 0x1e8c3ae87cd09ba 0x15442958dcd0f8a 0x9442d185d30baa))) (q (q (w 0xe4c2d88a27042a 0x352c70a8c4507c6 0x11e4492836908f2 0x11e459589fa864b) (w 0x173e2e78cfa888f 0x27ee23c80e71bc5 0x10345d388111a89 0x278267dc479106e)) (q (w 0x20446e14d459a3a 0x133c1d58ba90fde 0xcfc28e4ba98946 0x21d20d7c5a9035e) (w 0xcfe23c86251b82 0x3aa28ec3dd099d 0xfa426748758176 0x36366c68a269a97)))) (q (q (q (w 0x24024a6c15d1299 0x341c2a5490182ba 0x356e2fe8d5b0c1e 0x2faa6e6c5f1088d) (w 0x193c5628e178be2 0x2b1614280e91326 0x38662be81050539 0x100c1f1896b099d)) (q (w 0x25ae23c89c51c1e 0x383c5c1c3e31705 0x11e45624e0f88f2 0x1a452d896a958b) (w 0x11ec3a9896b9bd6 0x11e46b3860f1b3a 0x373252dc7690f32 0x367623c8dc11756))) (q (q (w 0x27126f5c5e71bd1 0x385a5c2c479170a 0x11e44c9864f09e6 0x13ce23c864f1bd6) (w 0x277c6e18c7f0b55 0x289a6f5c479106e 0x2641dd4a27988a 0x2d3c25a8db08133)) (q (w 0x188c0e186a09b63 0x178c13082630036 0x5fc31f872304f6 0x19cc6968d1e8387) (w 0x2a54174836e9c2f 0x2fe41ec8d2d08ea 0xba655b86250ef6 0x2a563128bf91c2d))))) (q (q (q (q (w 0x385e2c18c430f05 0x70c4624e1b952a 0x1d520e1c1650592 0x11a42634e1d82be) (w 0xbea710c3c71c3f 0x33bc17e4e23846e 0x287c37e862305f6 0x3194677c4c5186a)) (q (w 0x389e43581651c4b 0xbf2373c2e30dcd 0x103c5784e299c1a 0x16b2715c41b0242) (w 0x193c3fd82bb0aa2 0x38aa2d6c62502fe 0x32c6184e2b9912 0x38aa618c7070c96))) (q (q (w 0x1d82715cc891006 0x12d468f4e2d8386 0x2a5268fc625169e 0x29d40dc89110b06) (w 0xbf41708b5505d2 0xaec3fd855105f2 0x2adc312864f0eea 0x347c1b741b982ca)) (q (w 0x2adc0dc84750eea 0xbf46748e0c8373 0x1bf4532824516c6 0x6e43c942e982ca) (w 0x13020dcce2d0ec2 0xb345694a9582ca 0x2d8e61a8a65109e 0x1d84244886b1c49)))) (q (q (q (w 0x6e60dc81651c4b 0x347e68f8d5f07b1 0x13146328a1f16c5 0x1e225b1c48910d6) (w 0x33520dcc7870372 0x38a266aca411bc2 0x3c41ce4d5f8c46 0x335400180010e12)) (q (w 0x27a2000c86b1abe 0xbe417186571a16 0x26ea1cec4dd05fa 0x44c53a84270376) (w 0x194c5208551021a 0x1c241ce82bb1c1a 0xe76000848d091e 0x43266ac2e51c45))) (q (q (w 0x1c244078a41084e 0x2ac107801e9a17 0x1f6c0dd8d86803f 0x8d405640ab92ce) (w 0x12f417e816f012a 0x14c034875d0156 0xd341a78745077a 0x1f343d18323135a)) (q (w 0xef411a85d28157 0x552056c4c505fa 0xea41f387311006 0x321c16e41bb875a) (w 0x5640b5816d0376 0x19641708583015a 0x1d8405584890cba 0xbfc18783191436))))))) (q (q (q (q (q (q (w 0x2f8c1378b0b181e 0x18a430c85f10ad2 0x212415d8ae50c4e 0x2744144841e8377) (w 0x8d41228c1c841f 0x83c50d85a305fa 0x204c3c08a2702ca 0x15a427185b10c66)) (q (w 0x2b9431385f117c6 0x2b2144c8490576 0x15a432c858302ca 0x212415d8ae50c32) (w 0x2b60dd82890912 0x24c40b2893d169d 0x5bc3ae41bb8ee6 0xee43a2801f17de))) (q (q (w 0xef42e9836f0b3e 0x131c11a8237048a 0x6ec0b282bb05fa 0x11f423a85690576) (w 0x13fa00fc0ad08be 0x1d7417f816f0416 0x14d40f88bef0156 0x175c04a859b0b46)) (q (w 0x9141de87450ba6 0xbf42638235046e 0x1dcc1b781650592 0x265c54188330bde) (w 0x11f423a8569003e 0x2a5200fc0ad08be 0x117c00f80958912 0xb845e6401f815a)))) (q (q (q (w 0x167c17e82f9046a 0xaec2b4878106de 0x6ee2d188d08157 0xbf411a89090ba5) (w 0x2ac1b781bb0417 0x11f423a845f0ad2 0x2ae056801f0576 0x17341e385350f45)) (q (w 0x131c24183bd109e 0x82c16682bf0982 0x6540f882150b46 0xdbc3c08abf0726) (w 0x2a0c41985ef0be6 0x15a40b280ab132e 0x2b423e847508be 0x2b422f8095003e))) (q (q (w 0x7c200fc7870372 0x91c3c6409584a6 0x2b63b082fd0157 0x1f4a0dcc01f0576) (w 0x6ee3df877d0b5a 0x1bf20dcc1650371 0xbf470185b718be 0x118c37e8e0c8417)) (q (w 0x194c2a885bd0442 0x1314632845f0786 0x91c17d82fd0982 0x88437e8d5e84a7) (w 0x154446e85bd0796 0x1e4a144c2470ca6 0x8842de85511066 0x120c1e58247109e))))) (q (q (q (q (w 0x8842de43b9890e 0xa9c16683b887cf 0x120c144845f098e 0xbec1538253090e) (w 0x1d843c6824705fa 0x6e40b28e2502ca 0x1864183401f803e 0x94e2018cc88373)) (q (w 0xa2645085db0fb5 0xdba1dcc70d0c9d 0xccc1b7441f835e 0x1e1a2f9c35d097b) (w 0x6e44da401f803e 0x68c35141b99142 0x34440e080d101b2 0xdd41b38a1d02f2))) (q (q (w 0x16144da8c5f0b7e 0x18cc0dc848f01a3 0x27642f8830681b3 0x317c62e41799002) (w 0xc1e2c284dd0342 0x336c0c188150d75 0x231417c8219151a 0x285458946bb8592)) (q (w 0x2964655470d92ba 0x1c34400cb6305ca 0x287c63284c5186a 0x19ec3b9895b0e1b) (w 0x204e0b284230b62 0xaec706850d0ca1 0x59417e8cab102b 0x44c008813a9067)))) (q (q (q (w 0xf2c420401181a6 0xbf441982bb0dfa 0x2654216484982ca 0x4440658a850072) (w 0x4458881871ad2 0xd9c42786c10556 0x121c0b284691906 0xaac09f46c18906)) (q (w 0x24261e58e1e827f 0x2c4249ec5831885 0x15c542495d80ba 0x26b6588810d0222) (w 0x249a4e8c05d1429 0xc9c407405d80ba 0x21ac67749278b0e 0x285633d879293b3))) (q (q (w 0x389c52cc4b9003e 0x213a546c78d0ec2 0xbec31286510a1a 0x1a4415d82cd057e) (w 0x16c44aa82470786 0x131422f8463151a 0x182c0b28c650982 0x14363b084b9003e)) (q (w 0x2966286848914b1 0x18940b28c1f0f19 0xc09580da951b 0x7140c0806b0116) (w 0xafc706821d0382 0x1aac35886af059a 0x255417d86fd0d7a 0xf3c1ea83cb1422)))))) (q (q (q (q (q (w 0x2a3425d878d048e 0x5940e18a590d22 0x1d8425c801f0c16 0x14342418487020a) (w 0x36e4d6836680d7 0x1bcc38e8a7d0ac9 0xefc214842f1622 0x70e4e880db072a)) (q (w 0x1304262875d08c6 0x14360b28e2718ca 0x14342b2c4890f25 0x7c31985b10cf6) (w 0x143603587610972 0x70e63281c30ead 0x255417d86fd1029 0x118c0e182470786))) (q (q (w 0x319426084c508be 0x36a0e1c1650c66 0x10b206dc75713a2 0x15c58886a3080e) (w 0x24440c0832d0e96 0x87411081c1038a 0x320c1b3884f0dee 0xb3417d8483090e)) (q (w 0xaec42083cf057e 0x18940b2824712aa 0x120c243816501b6 0x1e3206dc6250386) (w 0x143434880db1212 0x12e400f860b02ca 0x2762035c06b0ec2 0x37d206dc1650912)))) (q (q (q (w 0x8fc17e41818912 0x118c42441c1859a 0x1ac3c441c388be 0x1964110859280d7) (w 0x324a196c5db0fbe 0x1436214842b007a 0x23dc1a680610611 0x79450e4593879e)) (q (w 0x164c19182390b2e 0x1b4c36b86ed0e3e 0x1bea11cc3cf18b2 0x444066805719e2) (w 0x2744588842d021a 0xd3a2c9c367085b 0x1f6c19184030dfe 0x1aae0d085948cb3))) (q (q (w 0x22cc0358be30f19 0x177c698842e8d63 0x1e4a376c7db0646 0x3884358876101b6) (w 0x1d8411c878c8d63 0x1ac271863317c6 0x120c24384891c42 0x1ac424487930d62)) (q (w 0x1ac633d878c8473 0x13041e784890f26 0x7c11c845f098e 0x118c26042398972) (w 0xf9a37fc4830df7 0xafc1d183e7943a 0x28441e182fb059a 0x3194262824712aa))))) (q (q (q (q (w 0x36c33d87a28fbf 0x18cc63287df0f3a 0x8e43c148158dfe 0xc74578835c8473) (w 0x322458e84030852 0x1304262845f077a 0x1cba47bcbdb061e 0xb244628825046e)) (q (w 0x343be80cb0066 0xc3c6448b990842 0x1ac400f49ad97b6 0x340c42546b18972) (w 0x34645eb81770196 0x38324ecc30f0d22 0x1bf417d82cd07ce 0xf9e3b0824712aa))) (q (q (w 0x121c4ec86b11212 0x1bfc11c88f70912 0x12e400f860b0c66 0x2c4a11cc06b09c6) (w 0x1db43ab83bf13a2 0x204c3a346b18f3a 0x27446fe88149027 0x19ec40980db0eba)) (q (w 0x319426286ff0d62 0x1f3453c82e88d63 0x13e406d84db09be 0x19ec2b485351026) (w 0x1ac41a4830f0f1a 0x12e400f84c518ca 0x1bfc11c806b09c6 0xd9c588811081b7)))) (q (q (q (w 0xba6710806913a2 0x19ec40987a30eba 0x1ac624384890dfe 0x1e743b682e90ead) (w 0xba624386ff0d62 0x121c2c98cd71905 0x1ca4355459393a2 0x109435185050a12)) (q (w 0x109c6e94425880e 0x1aac28446b1863a 0x10b439486b10a0a 0x11a426383bd084a) (w 0x137c3e68bf50b26 0x13e40bb89d109b6 0x14d468c88130eba 0x122437f867b0ad2))) (q (q (w 0x1e341748349090e 0x8e4174806b061e 0x36e06d84b9003e 0x44421780391509) (w 0xaac0088b111ad2 0x90c706884f1492 0x284437e8833047a 0x117c48486ff0e8e)) (q (w 0x1f7c26283c30982 0x2922174c6ff0c66 0x90c706884f027e 0x1b4c35686fd047a) (w 0x121c1f3413f9212 0x2424348862505d2 0x18cc37f80db0b62 0x138c25c801f0c16)))))))))) (q (q (q (q (q (w 0xbf200fc23900d6 0x59400f406b936e 0x13042318a10803f 0x161462f40db898a) (w 0xba65fc83d88473 0x13ac3bc43e78eee 0x10a420185df1022 0xd941b182ff063a)) (q (w 0x15441f380890a86 0xb9a1f3cab70ff6 0x193c16e82a5185a 0x8643c9862513be) (w 0x1bfc16488c505f2 0x13141df8c6504de 0x59450a84c108be 0x2adc68f8774854b))) (q (q (w 0x130450a845f0f26 0x1e22152c2a502ca 0x16c450f86fd0d76 0xb766328df510d6) (w 0x1014364848b0e01 0xb9e3ed86ed0bb6 0x47a16ec16505b9 0x3b43ba8735108e)) (q (w 0x1b5c38f832d0856 0x31946fa85b1143e 0x131463283d105ce 0xa9416e8165036e) (w 0x1e2a08fc01f0c66 0x2362152c79316aa 0x298453a84eb030a 0xa942d884dd14f2)))) (q (q (q (w 0x231417c82e10f12 0x47c31986ff0592 0x6160b28c65098a 0x16842ea85430f05) (w 0x35ac3c982510cf6 0x19ec1f342a581ce 0xef422f82a50f02 0x6dc42b84c50982)) (q (w 0x47c00f818502ca 0xbe410c8c74830b 0x21ac50f82c9118a 0x31942628df50b62) (w 0x85463a8e28854b 0x1bf43ba80e71ad6 0x31946fa85b1143e 0x21ac0db8857098a))) (q (q (w 0x61400f811f054a 0x61649c811f82ca 0x22420d82530249 0x4840b7873484a7) (w 0x1e0c04487f701da 0x32c6df8276854b 0xbe410c8243054a 0x1e0a152c2c9118a)) (q (w 0xa9442b884704a6 0x1bfc3c683c307aa 0x1304632845f030a 0x47c00f81b7098a) (w 0x210c66f411f82ca 0xbe410c8c85049a 0x1bb43ba82c9118a 0x1ba436786e10e3e))))) (q (q (q (q (w 0xf4423183670dae 0x13142608c65077e 0x5942d881df036e 0x24e20c2c11f003e) (w 0xd920c2c18502ca 0x77e18780890a7a 0x61426283bd0f06 0x47e0b2801f023e)) (q (w 0x26f436b821f15a1 0x31a417e41859886 0x265c22f82bb098e 0x15a43128be30cf6) (w 0xd3400b8308843f 0x38840c2425386a2 0x19ec09e87890f16 0x3122152c6250b62))) (q (q (w 0x16241a88a871b02 0xc8c62189bd09ba 0x32bc1a642dd879e 0x98413a84e909ca) (w 0x165c42785bb055a 0xb2411e824305f2 0x388436b871f118a 0x122400f81b705ba)) (q (w 0xf3c08f8483090e 0x1204152878d0f12 0x47c24184870912 0x1dd44238d6a854b) (w 0x6dc42b867b1a5a 0x315416e878a855b 0x1dd40738d6b0f12 0x1e340db88570c4a)))) (q (q (q (w 0x47c24082a5055a 0x47c2448793003e 0x87e29b821e854b 0xde412986f11905) (w 0x388462c42ad869a 0x149430185130b06 0x138c319878b09be 0xab418e8323079e)) (q (w 0x138c2418487098e 0x47c10f878d079e 0x47c2b2801f054a 0x17d446f42a582ca) (w 0xcb6152878285bb 0x117409789df03e1 0x2eec1b78475081a 0x19ec55b85431a5a))) (w 0x3e78c4a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,314467298823811583527534985241),(2,8412530502476195242009),(4,125357748822163),(8,270233571573309445),(15,1139503072822435927),(19,66800826099900788803485832),(22,108312298430598),(27,2292164855507985460292346037043209),(42,144128933447737351),(46,238713322386694149),(49,22541666254865),(53,1080943079432986656),(63,905324690909896837),(71,1035950524204638342),(74,1085469776657350801),(75,74357461319992925010387087),(76,8781650092566125265031),(78,1139547610023649464),(85,16106528809),(86,131952670113824),(98,1121523314164293729),(99,14161494171),(100,115461875736723),(104,21104009731681974697572196163562897449),(108,348491185024852268280277044566885078007849),(109,1837530776884461600),(122,69826370846779),(123,84122774061188),(132,38387563975638456572485641),(138,1121531562716209305),(143,9334741618566984613975),(158,9445881521099398504670),(159,2292152473388874738056819680419856),(171,192970331111500),(173,13745237663752),(188,77380587498685011599990825),(189,55528357437448),(192,572010484829118496),(194,2555860939762476901350322098241609),(196,30224768984008543076139012),(207,1013430876867526816),(211,77380587588826833874542796),(215,9076838540037728886919),(220,633901772789344737757850484784),(221,5192923328738667914015839848628265),(222,1135030266031128724),(223,76473081297118850762317849),(224,3020234784),(225,626473221911529394377115172889),(229,328789163828887577),(239,1031438677367398553),(243,30225322444884697820577798),(244,567488191557648428),(256,8892402627796626940069),(258,4686036006804967432240),(261,314470925342989006379896242208),(263,5192923327529778987905855465693365),(267,62127776063527),(271,77078356138427322540498976),(274,105015844151468),(277,572019280922157135),(278,74357498236005667501834374),(280,1085493418036633764),(284,572019281995980887),(285,628950013665689320725053964375),(297,11953940563712092479558),(303,75566940541927557052145700),(306,436889300592959505),(312,32989308690452),(313,31132090596570865095319570),(316,314470924088407722641644896260),(319,102266997989525),(324,4685981958111276752969),(325,1112492474403037348),(338,9334741618566984556617),(340,1139542110049312935),(342,247617327813501966341596848198),(344,348491185451032967698621199185205850521687),(345,999912927468396679),(346,1108009767241474203),(347,32988100558865),(366,9335097462318826102985),(371,314467903397433403024108757032),(372,9408979020803512828085),(374,139104395993248),(376,140204712976609),(387,21103786600416928800924230622212579364),(393,8560320698774204096645),(400,508963389319012425),(402,5192923329040899391452341571928151),(406,9334953305343267709015),(415,77380661434356521475252377),(425,114903864606728),(426,71637304344289428509073540),(435,224306412503116),(441,418877101442646084),(443,1148557009375109293),(445,9335137992517053161673),(447,4169419074803425943564),(451,1153060606586691772),(455,1157548812446998676),(456,1080994217999040653),(462,348491185024852265257888649984681353412633),(463,38387453479846891496267846),(465,224854020571180),(466,572019280922140745),(475,68010194641375386232037509),(476,1153060607593316540),(492,9408979020803647176885),(493,33853465129440271045066768),(498,8302034753246746378385),(499,9408979020803647021225),(503,123709689569425),(507,9408924968811555397777),(511,1080987069898621072),(512,1071984270166769830),(527,74357461319995124302078087),(536,4649007398023202455628),(539,122060220711062),(542,1013428127551529110),(546,67294236325151776657194310137004228633),(547,9335079445721226248392),(548,572024229395554336),(549,1044945627757215825),(553,990847447385677865),(555,633902378359595187678180262094),(556,1148553160883421371),(557,9187383865151929393300),(573,139104395993241),(581,572024229798355023),(586,12913288357382778961998),(602,1153061708514320559),(603,9664602161),(606,981896882443313287),(607,69827377455136),(627,68725651120160),(633,9445872513349582594236),(634,1049450876786745509),(646,252568181091784311385539313736),(647,4026925081),(648,14430011540),(651,1085494517682479270),(652,626473528497010444405973524628),(653,631425893781194103468923977900),(654,9445746397716005118153),(687,563005485335814217),(690,139644487065687),(697,633898146676441616215547707565),(702,139104932864184),(725,633902378470275652120437309614),(726,77380661434345517834739753),(743,77380587638373577205186729),(761,65894131933376791251583111),(776,9335174032860353724600),(785,222105241526313),(792,8389001241),(794,4612235519709502054470),(799,454896551270432809),(812,8117031314876707446792),(817,9408961004756541432034),(818,9482775003198496850098),(821,10805035068),(825,1153061708313116862),(826,140754200363223),(842,21762140573662811898560516),(843,81915763957782),(844,216055242866692),(845,218254266122244),(846,9076816018191838306482),(847,213858904293420),(848,222652312633348),(849,224851335888900),(850,99516138307731),(851,2140029502325107515398),(855,3350797),(857,69822209974304),(858,108099036648620036),(859,8389361723),(860,3350807),(862,3350811),(864,20096773832977785756022897452638248681545828466713),(866,68726255132717),(868,3252519),(869,3285287),(871,3350823),(872,216057927548972),(873,213861052039244),(874,217707194990636),(875,216060075294796),(876,222105241501740),(877,14765711508),(879,2271751207637107473949635981131780),(881,220458121805900),(882,454889953395154949),(883,8523309088),(884,3350847),(885,1153060609002791112),(887,38386863166017186210103340),(891,3252551),(892,3318087),(893,53332622925856),(894,222657145061452),(895,53332421566496),(896,217709342736460),(897,3285359),(898,54429382639636),(899,77380587498685011130130452),(900,463926292795170823),(902,38387527280337833976659993),(904,4649011904371877331020),(906,8449491581455825870908),(907,5030503101870477696321527396769800),(908,77380587593328776247156777),(913,454900949786730537),(914,140202833862860),(917,1139534414272954502),(918,18135842856281024290144260),(919,18135842856281025699545094),(921,92368641335345),(1004,1157562001888608368),(1005,463922444504809545),(1006,69827377741886),(1008,110511187443849),(1009,1148536116574019782),(1010,463922444504735766),(1011,563003286044123168),(1012,1071984270166614182),(1013,572024230469492798),(1014,72544293883936524698296489),(1015,1153061708313116883),(1016,1085493419378811016),(1017,9445746396615688159433),(1018,15101321420),(1020,1153060608667254932),(1021,1153061709319864540),(1022,1148539965200285846),(1023,17114521753),(1024,314470623480527535939483074585),(1025,10268893316),(1026,115462211281029),(1027,5570469913),(1028,1148557009912430812),(1029,1153060609405583580),(1030,1013411081497002120),(1031,60480052568134),(1032,120960373399705),(1035,1148557009912299708),(1036,9372085527155850346583),(1037,9408979012007419617453),(1038,17114325164),(1039,140204713124072),(1040,17114521750),(1041,1153058407294869673),(1042,29140078297108),(1043,8707894651363880632489),(1044,1040449724912705683),(1045,135255031472281),(1046,391835709717291015),(1047,9445854489051373568040),(1048,123709152665801),(1050,122060220735623),(1051,1148557008301686972),(1052,1153058409979388088),(1053,1112492474403037332),(1054,120960038019220),(1055,9445818456959310438560),(1056,626473224678613065226743316512),(1057,96113661366432238636785710),(1058,900804048113434676),(1059,10268876852),(1060,5132068666238604787260014218051609),(1061,1143998427991883828),(1062,1080948033208582196),(1063,3320765255823988736044),(1064,140754200223928),(1065,103366442524819),(1066,12147925126),(1067,101715093651496),(1068,101716168220792),(1069,68726255394893),(1070,1108003719927636103),(1071,572010484829126688),(1072,8117450201325408387220),(1073,1148557009912398008),(1074,9408979025202364457129),(1075,1153058410315161801),(1076,123709488152726),(1077,8523595835),(1078,9445872500154973159629),(1079,140204444491960),(1080,140204712927420),(1081,1153061707440586912),(1082,810731505945059460),(1083,572019281996005438),(1084,8523301086745796616327),(1085,77380144857964063808397509),(1086,119860861976724),(1087,564561413225786108994502443156),(1088,118207768879236),(1089,3557179412),(1090,69827377766453),(1091,454896551270359060),(1092,563012082607030332),(1093,328785314934104086),(1094,84122639843460),(1095,10268876934),(1096,905307647808536721),(1097,10805018672),(1098,574464933982412659306904363028),(1099,9445818464106941358256),(1100,60480052420678),(1101,135254830145686),(1102,495452589698629654),(1103,69827377725500),(1104,572024230469492830),(1105,136901614051380),(1106,136901613223960),(1107,1121523316177813670),(1108,1044961022799585444),(1109,71335183677961894102401192),(1110,81917643235364),(1111,68725651243059),(1112,572010484829143110),(1113,508960090515644448),(1114,572019281593294921),(1115,72541157559086643015131160),(1116,83023128215684),(1117,201766424133708),(1118,33854018585810625662386222),(1119,108307264643142),(1120,67623992074260),(1121,68727060373536),(1122,3557163040),(1123,53332622778385),(1124,9445881522749001547998),(1125,2140029502323630850052),(1126,76171182117838041390874820),(1127,9076811512392852299974),(1128,139100905971886),(1129,508962286787174438),(1130,68727664902197),(1131,631416523462150734003139920014),(1133,563012082606768164),(1134,62129655382057),(1135,9335097462319832735945),(1136,463926291520200745),(1137,131956697178221),(1138,508960090381426720),(1139,9445818464106941382829),(1140,563003283896442905),(1141,135254360244374),(1142,633901471333153050184327495884),(1143,140204578291884),(1144,563012079385387040),(1145,53327991832584),(1146,66498852845351173483995206),(1148,4169401049959085973529),(1149,360328107062009881),(1150,11878760480),(1151,77380144857964063808266272),(1152,3556974600),(1153,140754200363239),(1154,122602056712224),(1155,62128917299217),(1156,62128917159968),(1157,328801260268757017),(1158,38387896282777701094899756),(1159,12819243040),(1160,60480052568102),(1161,1040433780048076967),(1162,508960089106333764),(1163,4612194984565687418948),(1164,88512363921416),(1165,1157565308677881968),(1166,828761849185280148),(1167,53332622835737),(1168,1013411082570768519),(1169,69825297104947),(1170,1153045214430617801),(1171,508963389520404559),(1172,328780366661976069),(1173,454903699236519941),(1174,139103053660364),(1175,572010485164728345),(1176,16980353230),(1177,7268863942938726662278),(1178,508960090515644441),(1179,1044961022799282309),(1180,1080917243191697440),(1181,77078245480477032680317118),(1182,1076416942569087049),(1183,62126433763345),(1184,79172420993056),(1185,563000534983155732),(1186,68723033915417),(1187,563000534983155737),(1188,68725986730009),(1189,121502545084448),(1190,3556974614),(1191,572010485164728352),(1192,436900845800652817),(1193,125908846542981),(1194,62126433837088),(1195,328785314934104084),(1196,1121531562515046584),(1197,9371909852130196578344),(1198,15089828488003660734473),(1199,572025878663061536),(1200,38387490413869084560539692),(1201,1121531562716111001),(1202,8855450557666525650997),(1203,463922444504735782),(1204,136904701452472),(1205,42540427911502140197607248055096385561),(1206,76473745654672370307825840),(1207,572019281996062758),(1208,6789217058628868055173),(1209,131398552305702),(1210,67627347927110),(1211,828761849185206425),(1212,9445746396615486808224),(1213,69827377872990),(1214,626468994951359375908892221589),(1215,9445818456959444705440),(1216,1153045214095081632),(1217,9445818456958974943392),(1218,563017031214735420),(1219,828750302635278469),(1220,1112490273768939653),(1221,136904701681848),(1222,846777897163571353),(1223,508946894630821896),(1224,508946894631018513),(1225,1153060608667295932),(1226,990873288660639780),(1227,9445872513900143747260),(1228,9076843046387410083975),(1229,115461875736729),(1230,572025879736934494),(1231,9445881518900173889726),(1232,1121528813467402409),(1233,77078356174457215312994377),(1234,1022418282630906004),(1235,118210654806169),(1236,1013430327111630998),(1237,69827377856604),(1238,594280437977628169549291790368),(1239,138551150108844),(1240,572019281995890736),(1241,1148541614467727510),(1242,572019282331623472),(1243,131951059410985),(1244,77681785940469776760602760),(1245,56631627399206),(1246,463926292795432998),(1247,8781650092015966797969),(1248,8117472710526579810452),(1249,8892371098750475092104),(1250,139103322128532),(1251,9076870068535266418886),(1252,69827377872958),(1253,2064445),(1254,9445881516150925017260),(1255,138551887462461),(1256,22542136057861),(1257,9445881518899099713708),(1258,136904768676024),(1259,1121528813467541688),(1261,9261256398290855673892),(1262,77380144857964065217847501),(1263,1153061709319733421),(1264,77380587633869427754893516),(1265,9445872508401713160340),(1266,1148555906038276244),(1267,8892344063958369771656),(1268,250093509938992619872183500836),(1269,8855473082259450224692),(1270,62126567923729),(1271,828761849185247365),(1272,9445818456959444811983),(1273,1148550411231920335),(1274,990891434092576900),(1275,9408979020254294057170),(1276,108309143920738),(1277,633902378470248623925267701913),(1278,4612194980714644938793),(1279,508960090381426713),(1280,12683968544),(1281,118211393142934),(1282,508960089106317320),(1283,1080994217999302821),(1284,31131979875570177766735876),(1285,9445881522749001416894),(1286,633901773084911518939671339176),(1287,1139547610426384537),(1289,9335137992517187502225),(1291,968371786755506323),(1292,387322213545590788),(1293,125908712800453),(1294,37480722248671019093557292),(1295,69825498669088),(1296,508963389318750249),(1297,1148540514956067020),(1298,75264155698159163523276841),(1299,9445872508950931742894),(1300,80274080784516),(1301,14429642884),(1302,563009333827764284),(1303,90716957876292),(1304,981902929958609095),(1305,1026932878649893029),(1306,7674777890300112208007),(1307,4685981960860659916841),(1308,1148536116574019785),(1309,139102315454665),(1310,122609976590540),(1311,14967038156),(1312,222652782518278),(1313,572019281996038214),(1314,572019281996062790),(1315,34155881006742070077235208),(1316,53330475188249),(1317,563012082741321796),(1318,572025879736918076),(1319,631425591586668718407550746814),(1320,54432134520902),(1321,127008492937417),(1322,9408965508355497582782),(1323,69827176046639),(1325,42540427931314017563018960381238083671),(1326,74960337607122626161082516),(1327,8892371093253386739848),(1328,37480832969667857997201457),(1329,132505782591689),(1330,33853243727977340482420752),(1331,1121528813870309560),(1332,13429788193594314162225),(1333,56631425687559),(1334,178671847522308),(1335,1026936177184374916),(1336,9408979023553701462238),(1337,56631627227183),(1338,59380540940324),(1339,138553499295951),(1341,14610393316863263711264),(1343,77380661380308928101482672),(1344,59380540940356),(1345,9445872508951535780027),(1346,27203708975691972105781252),(1347,3726683708984293662752),(1348,29319882625419318772744236),(1349,33853944789819433645621292),(1351,68725987065888),(1352,56631627014151),(1353,136904097587350),(1355,9408961006405741690977),(1356,633902378211985201893505482950),(1357,1824027674583752780),(1358,1783495277937418316),(1359,436900846203641888),(1360,1148554810352271575),(1361,572024230469533743),(1362,563003284902903825),(1363,9076798001593969074199),(1364,8389115936),(1365,118210990350469),(1366,68722698330144),(1367,1108003719927685321),(1368,1040453574142902404),(1369,436900845800595473),(1370,77078319244940828349309135),(1371,1153061709319905485),(1372,391853301903335431),(1373,1139547611433148600),(1374,140204444623080),(1376,1144046262788169902),(1377,1139547610426384532),(1378,633901773084934043534945067157),(1379,52232104517700),(1380,463914747386470468),(1381,12027664488512367419431),(1382,574455261469352821433781395476),(1383,56631426162767),(1385,32988368936977),(1386,140202431144134),(1387,1076486768202145926),(1388,68725987065881),(1389,1153045213558153369),(1390,633901773564549392750934925465),(1391,828750302635278483),(1392,9335178533710866424028),(1393,139103322013844),(1394,9445872513900143747292),(1395,5192923331761425261500518847054021),(1396,563012082606833724),(1397,563012082607030325),(1398,6789217058628868120709),(1399,1148554810352271544),(1400,905307647540011140),(1401,74357424376962982666748038),(1402,9187514494832574906515),(1403,828750302635163783),(1404,101165338599559),(1405,7932928701997742358663),(1406,1049447026616762533),(1407,828750302635262087),(1408,9335178527112722612397),(1409,8892375604550803300525),(1410,572025879736918108),(1411,1121528810715463782),(1412,9187550532977523703905),(1414,684626314707345432),(1415,40134926082068),(1416,1842020078028251140),(1418,8560329699926614810820),(1419,14765711556),(1420,1153061709319971057),(1421,1153058405952585881),(1422,125908847050953),(1423,508946894630887441),(1424,66498336498684085033828500),(1425,77380144848956865694474416),(1426,563003285842878496),(1427,9224480049372071608498),(1428,563012082606710825),(1429,14765670533),(1430,53332488618009),(1431,53329870921750),(1432,53327991848980),(1433,9445881516150320775343),(1434,887249263464357913),(1435,9076883578784056991945),(1436,1819524072674304041),(1437,1013431976714305617),(1438,9445881514501254799550),(1439,9445881516150522241214),(1440,1148550411231821977),(1441,8523849820),(1442,8191295734861366821014),(1443,1040449725517054102),(1444,70126147096801536703266948),(1445,125908175888532),(1446,1153061708313141311),(1448,9408979025202968740044),(1449,1108003719927685270),(1451,9187325324955051303060),(1452,140204444623049),(1453,139102650998932),(1454,1139547610426384585),(1455,14094540948),(1456,1148544913002610895),(1458,140754200436967),(1459,140754200355045),(1460,123708817047700),(1461,140204444549345),(1462,1153061707440586897),(1463,135254830145734),(1464,1108007568553951367),(1465,1080994217999245484),(1466,122060220784775),(1467,136904097587335),(1468,9076838537839242788999),(1469,1121531563320606945),(1470,1121528813937500375),(1471,9335137996365948010660),(1472,1153045214429700177),(1473,1153054010859290831),(1474,9445872513349582594196),(1475,139102650998985),(1476,74357129229057803783684231),(1477,1153060607928795284),(1478,8560329692229227577479),(1479,138003609215111),(1480,4161241113),(1481,8389115929),(1482,123709488177287),(1483,125908846977172),(1484,1031445274437263513),(1485,9445881507354093740240),(1486,127008023060630),(1487,4026925073),(1488,125907571474579),(1489,1040457421158785193),(1490,1013430876330598560),(1491,9408852908469007302810),(1492,633902377437140872257697317017),(1493,140754468610253),(1494,1153045214430625945),(1495,62129789542417),(1496,1135039063399170237),(1497,1108007568822427783),(1498,136904701313193),(1499,1153058408234393753),(1500,62129789599785),(1502,1044961021591625926),(1503,1085493418707771593),(1504,6509994032),(1505,6510067772),(1506,64987400661665223802036359),(1507,77380661380308926557970608),(1508,968361891083747464),(1509,609136020754357694537387278470),(1511,8117382636884496425108),(1512,120960708944025),(1513,125908847091913),(1514,1108007568822427798),(1515,1139543212245459092),(1516,8892375602350102446216),(1517,125907571515539),(1518,16980336836),(1519,12818284592),(1520,9335137994716412084412),(1521,1148557009375502556),(1522,13503584177088541343783),(1523,140204713124024),(1524,136905372786872),(1525,139103322128580),(1526,140204713017569),(1528,887310291930628229),(1529,1013430876397371487),(1530,463893304023654407),(1531,1144046262788145329),(1532,17114587340),(1533,40047699464041621140919992578110488745),(1534,72241878047169870420320452),(1535,9408911461862038323398),(1536,1040442028197036164),(1537,10847149439983603220486),(1538,123709689569481),(1539,9445872513898734149806),(1540,1819524072472911904),(1541,121504558719036),(1542,8389402718),(1543,633901773564567414846697013301),(1544,8560302670631463428232),(1545,184665178586120209),(1546,1139534415212748953),(1547,950360688592978068),(1548,125908511432852),(1549,1121523862712123545),(1552,1139548152262303761),(1553,490936345016475718),(1554,1153058410314768537),(1555,9408979023553500029150),(1556,572025879535558743),(1557,74357498236005667703169159),(1559,34155954870289455863111705),(1560,633901773380059428511499591721),(1561,1153045214430617760),(1563,53330340872217),(1564,125908243038405),(1565,139103322169492),(1566,1153060608063275196),(1567,463918595274121235),(1568,495452590436966473),(1569,495452590638293065),(1570,9445872508950931742893),(1571,9445818456959444811977),(1572,1324083581899038729),(1573,463918595878494230),(1574,279804977723820953424692953092),(1575,53332488618001),(1576,68725986893841),(1577,68726725287996),(1578,1148555359436914863),(1579,1139541013222342862),(1580,307043285955912527111399260236),(1581,122060220211335),(1582,279804977871408416812245041188),(1583,69826371084375),(1584,8302034716959037333646),(1585,38386900045993434027507756),(1586,53332622811168),(1587,1139547611097530583),(1589,240187571441019956135555612716),(1590,1139547611097391288),(1591,16712130662),(1592,191870819483724),(1593,255045268472649515252393877508),(1595,9408911430521795690641),(1596,508967237542551600),(1597,222852783929084819268595425286),(1598,572024230469533775),(1599,12685050031),(1600,8560329705974398263431),(1601,1783478785128718412),(1603,77380587593335930254500013),(1604,120959769190533),(1605,990907379897245829),(1606,572025879736934462),(1607,963883583378350217),(1608,1148550411634647206),(1610,1121522215726686392),(1611,9187514498681872695496),(1612,37783101318059662709833774),(1613,968375085693083795),(1614,896286152419237989),(1615,9445881521099398504638),(1616,1062975421308764293),(1617,139103322169540),(1618,139103322169477),(1619,68723637919792),(1620,4685936917166730846270),(1621,53330475089945),(1622,74357498236005668105797767),(1624,69521499255630490960830505),(1625,69827377856572),(1626,162179173105668),(1627,31133455732189113677299716),(1628,2576175538225075449395465706487852),(1629,77380661420846272550281435),(1630,4685981958111746515017),(1631,105009870405657),(1632,34156176249234388490338350),(1633,1035941177416278159),(1634,62126568210473),(1635,810742502202318997),(1637,3689691126247949647876),(1638,572013783632502857),(1639,3173078699497383575556),(1640,8523726907),(1641,6815127335798129937043953392230409),(1642,69822142816288),(1644,62129789599789),(1645,222109872152620),(1646,7268845915344198598789),(1648,29139809861649),(1649,67627347927078),(1650,572019281996005414),(1651,6510313552),(1652,56631426015279),(1653,999908529421893767),(1654,391835709247488007),(1656,123616465476733266517180420),(1657,15053115169133661093947),(1658,572025878461669447),(1659,77380624540805693033742352),(1660,68727664844845),(1661,9408979012007352434841),(1662,626464157735029014700755763281),(1663,8389492795),(1664,62129655382033),(1666,55528894308372),(1667,1148557009912389839),(1668,76472860116360346400178248),(1669,8214648267421135830628501264007193),(1670,2089311044680134223620899460161575),(1671,9445881522749202899125),(1672,29140078370836),(1673,9335083949869669654692),(1674,1139537711398584407),(1675,1148550411634647238),(1676,9335137994714801275044),(1677,9445881522747860549744),(1678,139105066926284),(1680,1085497268072390852),(1681,6241632277),(1682,9445872508951267606729),(1683,1085493419445690537),(1684,360328107061862407),(1685,1153058409375244441),(1686,1153061708514443439),(1687,132503634845865),(1688,10847149439983603220503),(1689,67623992074276),(1690,5192928284126082183797983338430668),(1691,222105442885678),(1692,563000534983155748),(1693,77380144848953015792959657),(1694,1153061709319733439),(1695,77380661434359820211175599),(1696,77380144857960215047700649),(1697,62126568103968),(1698,77380587588826833874436300),(1699,490925348289396781),(1700,906210496653181138926179958844),(1701,9445746397716005101769),(1702,69827176136751),(1703,69826572550191),(1704,27203708975703518253211654),(1705,564563529583925776382690467982),(1706,9335097462319832473769),(1707,74357830281905344559308966),(1708,123710025187532),(1709,5192928284428608822633966327103641),(1710,77078356133923176916418720),(1711,1819486138382229536),(1712,9335178533710396661980),(1713,572024780225306694),(1714,623994323909329235073576566948),(1715,9445872512250003816648),(1716,1677901844),(1718,8560226109437932413063),(1719,609139345669368582630597296297),(1720,70126184003803232857030790),(1721,1112516666678870180),(1722,463924642386616327),(1723,1121531562514907305),(1724,4685936918815998361673),(1725,62126433706001),(1726,9445818456959310471328),(1727,1121528813467279513),(1729,2089330854743778387084163133276183),(1730,31133160660864922755940356),(1732,139103322218702),(1733,9445872500154033619148),(1734,77380661434351573135696044),(1735,1085491219885859022),(1736,132506252427473),(1737,270245116042616837),(1738,495452589698260999),(1739,34154294447127497686704134),(1740,38387564020678851899482118),(1741,62128916963369),(1742,77380587588826834210005192),(1743,136904834941028),(1744,136904834842696),(1745,9445881522749001294014),(1746,2213848004916915896326),(1747,2515298598551167508531403343396908),(1748,851279296895164548),(1749,74357498236005667501695111),(1750,77077581330138582339649705),(1751,572019281996046430),(1752,1153061708514320556),(1753,77380144848956864553672879),(1754,6510329936),(1755,38385608620770492724445190),(1756,136901614182424),(1757,633901773896590793771603337257),(1758,14942254526617756942340),(1760,77380587633869427754893521),(1761,105016045502636),(1762,4685981953712290521136),(1763,1153058410315260105),(1764,40133852299281),(1765,77380587588826834210087065),(1766,9335183030162929844424),(1767,1148557009375518901),(1768,9408879922918737887377),(1770,1148554809681158351),(1771,139104932995303),(1772,1153060607929057440),(1773,7674566190327542120583),(1774,29139474219027),(1775,140204444623077),(1776,391830761445163027),(1777,77380661434356521475211412),(1778,38387121285312482474360838),(1779,1819524072472936480),(1780,1139547611433074913),(1781,633902378470275652120437596340),(1782,62125964075040),(1783,77380144830941916288123055),(1784,120959433744517),(1785,1044961022799741061),(1787,69827176570927),(1788,127008962584740),(1789,1139536614974398628),(1791,1148549312122929356),(1792,34155880916661281503739910),(1793,1819524076029837344),(1794,1044962122512277637),(1795,1139543211976859774),(1796,5192923329040899391439697993859220),(1797,1139543212782469326),(1798,27112480814),(1799,9445872508951267442836),(1800,139104395993112),(1801,9445881522748464546012),(1802,626466576952074130418507784345),(1803,1076470269017366615),(1804,9335174021311387467801),(1805,42540468506036744295086534496468377687),(1806,1035911484024823841),(1807,53331683287072),(1808,53331481927712),(1813,990902429678772372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739531,get4 s2739531 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739531 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38ac045845f0281 0x9dc13a80cb0032 0x5bc35782610556 0x90c39a8367109e) (w 0x8643c68c211212 0x189446282c905f2 0x120c243832d07ce 0x6600f811f0902)) (q (w 0x1dd44cd85f913dd 0x211c09288030622 0x6442b87830112 0xa9400f81b702ca) (w 0x6608f84890f26 0x47e06b80cf0d45 0x320c262834b085d 0x118c54241419c42))) (q (q (w 0x1304632842f072a 0xf3470f42a5898a 0x50403682a51906 0x33434d86990d52) (w 0xc3c1af406d8026 0x87417d41418a7a 0x1d2a152c1a5047a 0x35c34a432d8032)) (q (w 0x10ac0868111080e 0x2a121a5c42f0652 0x10ac086840501ae 0x385c339435f98ca) (w 0x2fe43c48d3d07ce 0x1e3433d8ab717c6 0x1f6a1e6c45f003e 0xe41af4425900e)))) (q (q (q (w 0xd2c088842f078a 0x16c6c2435f898a 0x35437f811314ca 0xf3426043c5864e) (w 0xb2406a8e00879b 0x10ae0788789118a 0x50418e88070851 0x1e0c39a80870856)) (q (w 0x131461083bd003e 0xf34610834b065a 0xcb400f81b7084a 0xe4036434b8c4a) (w 0xe6088810d085e 0x8f436781a51221 0x13040e180db0b6e 0x1dd21e6c4c50786))) (q (q (w 0x3bc1e2434b8696 0x7c0db842506be 0xd7e19684c518ca 0x292413b86e91085) (w 0x35406d85b7047a 0xd7c26288c50592 0xd7e19688070852 0x3194173c2e71001)) (q (w 0xbbc0dc43c5836e 0x16c410588770d22 0xd7c3c08181078a 0x7c25c860b0696) (w 0x130422f8c65098a 0x6468a878b065a 0x543828d308697 0x43408984271622))))) (q (q (q (q (w 0x320c1b386c901aa 0x24241afc483090e 0x6dc234835e878b 0xd7e196834b003e) (w 0x3c405080150dbd 0x44c412821904c6 0x292413d8277021a 0x131c46282c901aa)) (q (w 0xcb400f81b706be 0x6dc196834b078a 0x1b0452440a1803e 0x1bf462c834b9c1a) (w 0x117c4848243047a 0x120c24384c70b7e 0x1e2c050877486bf 0xba200cc0191a2a))) (q (q (w 0x1e3400c867b156e 0x142a050c4c108be 0x8f40a081a5063a 0x70c36787890b6e) (w 0x13040db80db079a 0x21c26283c3077a 0x22cc3c18c210e6a 0xe407880a10c4a)) (q (w 0x286196801f036e 0x28463282e70f25 0x506196801f036e 0x317c17786191091) (w 0x161410588a110ee 0x117c3c981410302 0x28426284c118ca 0x386c3c440a1865a)))) (q (q (q (w 0x19ec55b821f07ce 0x50600f80190902 0x4fc121845f0d81 0x234452482fd042a) (w 0x9bc00f81b70576 0xcb424184870032 0x5dc17f88608387 0x19442a88a7509d6)) (q (w 0x36146ba421f89ba 0x131c1e580cd00da 0x32c009821f08be 0x120c0db810d0222) (w 0xcb461081c309ba 0x1b6050801f0032 0x1b5c18285551501 0x3bc69886c70d32))) (q (q (w 0x1374036842701e2 0x2842418487036e 0x13ea036c32d003e 0x17b4322828f039e) (w 0x19cc11980cb0bd2 0x22c2c1813b0cee 0xaac356835f0022 0x4fc42786d30976)) (q (w 0xbac04982431212 0x292417e8215049e 0x6dc31982bb11a2 0x120c243848104de) (w 0x6441968c210e6a 0x5043c6806d0f12 0x7c00c86250142 0x24e29e88a88117)))))) (q (q (q (q (q (w 0xf3c19182ad13fd 0x109c4848d828277 0x136c14880cb021a 0x4ec3c180930bee) (w 0x1b43c481910116 0x2840db81410f1a 0x1894196801f0032 0x1b605084890f26)) (q (w 0x234448985a718ed 0x13aa045c2db05b2 0x2c442ef8995003a 0x319437f80db0a1a) (w 0x154426283c31166 0x308439a808b0ca2 0x6dc01c8dcf0f1a 0x7c00c806d0f16))) (q (q (w 0xcb4260845f0c4a 0x5400b84f08143 0x28406581130d2a 0x154445980ef01e2) (w 0x308439a808b0ca2 0x6dc01c8dcf0f1a 0x7c00c806d0f16 0xcb4260845f0c4a)) (q (w 0x1e240c88df8802b 0x22cc3c180150073 0x6400f8dcf0f1a 0x1e4a00ac06d0f16) (w 0x22e19680150e1a 0xaec67e8d4f1c19 0x22c1e7820b088a 0x13142608c6508be)))) (q (q (q (w 0xcb400a87930302 0x242445d401580da 0x19442a885bb0b2e 0x27fc420845f047a) (w 0x1e342418487079e 0x120462a88d11b9e 0x1e2c00c87930c4a 0xcb400a848900da)) (q (w 0x90c11e834a8117 0x6dc263884108be 0x3154468826f003e 0x242437e86250902) (w 0x1e4c00c8dcf0f1a 0xcb4244806d0f16 0x28600a8483090e 0x11d423e8dff0ced))) (q (q (w 0x4fc655884905c2 0x121c24080a10976 0x1e3461086030906 0x1e4c31280191b9e) (w 0x54244806d0f16 0x22c3c18039065a 0x1b400c801f0f16 0xd8200ac32d02d6)) (q (w 0x2245ed830f1802 0x1fb42fd40199c0a 0x180c6d682d904ce 0xb7451d401f8c4a) (w 0x2f741b083a706de 0xe6187808903be 0x1b651382511bdd 0x9ec13180f10311))))) (q (q (q (q (w 0x35413b810d104a 0x364c089408b8592 0xb2406a808b0143 0x640c88d148117) (w 0x1c643a940199bf2 0x1c643c4413b8e8e 0x1e1c34487750ec2 0x543c3413f802a)) (q (w 0x2e2c0ac88fe8283 0x39c17683e30b46 0x1e220c0c68915ba 0x1d843c5815d073a) (w 0x11e40c0874b1c0e 0x85409f81410d12 0x50423c8689144e 0x5c441f4181827e))) (q (q (w 0x17ea0c4c4790d12 0x16845fe8609082a 0x1a2459185d50c82 0xaec14088fd07e2) (w 0x6241518a0d1c12 0x1a2441f8a2702b2 0x60409f814108f2 0x606270860b0846)) (q (w 0x1e243a580011c0d 0x289c10a81710ec2 0x311c240883f02b2 0x6042a6813f08f2) (w 0x4fe0a086890c16 0x11ec6078b350e95 0x1e2c3c187750646 0x17c458e86890ec2)))) (q (q (q (w 0x11e409f856915c2 0xc8c48541818282 0x1e2c3c1874b0313 0x204410782ff0ec2) (w 0x2b842f88b1d0302 0x50423c86891326 0x1ad209fc13f0ad2 0x2ce20c0c27502fa)) (q (w 0x44c17c82fd1482 0x378435041c382ba 0xbf417186231482 0x276a0e7c15d05f2) (w 0x182c52e821f02ee 0x1a84706420b89ba 0x28243518cf2841f 0x26f40bd8303159e))) (q (q (w 0x8561b884dd0e12 0x44418480f114d9 0xdc410a815d13a2 0x1a461f818911f6) (w 0x11e41bd421f8646 0x33a43508d5e8467 0x101c5358061054e 0x196417e82fb0bbe)) (q (w 0x12044db87db0fca 0x1364267815902ea 0x1d72030c4791b3a 0x1d5c3a48cbd0b5a) (w 0x18623c80610ea6 0x249c15e83070f45 0x234c0bf81790b5a 0x1843ce87770f32))))))) (q (q (q (q (q (q (w 0x8540dd406188f2 0x5fc3ba41bb8f7e 0x7435186f30612 0x91c0e281c70346) (w 0x62447d83710376 0x6ee1918069187e 0x1c1c0bc80cf04e5 0x1e743bb8799048e)) (q (w 0x4fc3b080610376 0x278a030c14108f2 0x91c2ca417981ce 0x1a8415f872705fa) (w 0xc0c56781a11412 0x1c2462189bd02f6 0x23ec3c4815d09ba 0x87c0348c3f0312))) (q (q (w 0xe7468441bb8646 0xbec17e8ce90576 0x1e6412384dd02ba 0x5e43a581bb0f3a) (w 0x11e409f80610ec2 0x33ec1b740618282 0x277c2ba81bb9752 0x71623c8bed106e)) (q (w 0x85623c81711bb1 0x20dc6dd82bb1125 0x347210fc2470c4a 0x30cc26c8dbb1756) (w 0x8543a5424f88f2 0x68c0be8cca842b 0x91c0e581c70eea 0x62447d83710f1a)))) (q (q (q (w 0xc8c61f876100d2 0x504030821509c6 0x1cca0bec783027e 0x26c24080ed18c2) (w 0x312c0988a1b136a 0x154418c800d0fb6 0x10343b982d911a2 0x1fe45718403081e)) (q (w 0x39c40881c51716 0x26e23c876d0e8e 0x2e2c15d8893049d 0x2d32098c24701ce) (w 0xaec2de82f70b06 0x1d745f688370aa2 0x4c612384790262 0x287426a81fd1125))) (q (q (w 0x317c2408375077a 0xe9414489b51772 0x1e3412381310b0a 0x138c23c86330136) (w 0xc2458886f28137 0xdc40ae89d10222 0x1d84034818911f6 0x26e27183230136)) (q (w 0x103450d81711865 0x11e4073881115c6 0x15444da87a2838b 0xbf415d8993106e) (w 0x91c0e2874d02ba 0x5f404d87630f3a 0x50423c813f00c2 0x18433e879280c3))))) (q (q (q (q (w 0x32f43c4409b8282 0x26e09f878d0136 0x317c0beccd11a19 0x155c2aa8a450a0e) (w 0x1e8c26e8585146e 0x26c3b1879d0f32 0x504030867d027e 0x16fc1ba86d68137)) (q (w 0x69412186c7136a 0x1fac17182e50d4e 0x142c62f85d90076 0xe942c28c41113a) (w 0x716191876d0ee6 0xef40ba8bf30fb5 0x31045dc87450bbe 0x17d45f54215975e))) (q (q (w 0xd342a882ff09f2 0x29ac63d427391ba 0x19642ef8405080e 0x134424087db0fca) (w 0xf241e9874502ea 0x8542c38273077a 0x332a10ac32308f2 0x71c1e481a3003a)) (q (w 0x1a40c488fb0396 0x1d72139c323187e 0x1f4c1238273042a 0x3945a4421589c6) (w 0x2cc05b81428503 0x7f40ff80f308de 0x1b8c50e86b90e1e 0x2ee41ba81a306ce)))) (q (q (q (w 0x9cc44e850b18be 0x91c1d28585136a 0xc8c0e282150f1a 0x138c33e80150c66) (w 0xbf404f81c68167 0x1c2c0fe81fb07ae 0xdd411586d7143a 0x91c62f89b51772)) (q (w 0x1e743d1809f8b0a 0x26c27180b30ec6 0x5431980610cfa 0x504305813f0a9e) (w 0xbf40ae813080c3 0x20dc2d682bb0ef6 0x91c23c87cd0cfa 0xde13c80368137))) (q (q (w 0x37aa030c0610f15 0x19f44fb89fb0bd6 0x1c2c4f683d68167 0x155437e86d719b6) (w 0x2de2de85bf0aae 0x16fc2478daf159d 0x33a2068c58501a2 0xbdc6d280f38bc2)) (q (w 0x50e12382c904ee 0x7ec3858cd3038d 0xdd41158a1d0dae 0x161462f89b50b7e) (w 0x7fe0ae88c4838b 0x1efc3ab87071099 0x30146b642158196 0x372c522800d063a)))))) (q (q (q (q (q (w 0x11e4644884b01be 0x2e045dc422b93c6 0x8ac3ae85850372 0x91c0658707043e) (w 0x8ae23c89e3042a 0x2cc3bc80d90f89 0x91c115875302f2 0x152423c89e3042a)) (q (w 0x1843b081410c16 0x30141b240d9827e 0xbfc0298bdd02f3 0x8560bf88e1038e) (w 0x317c2ab855502f9 0x5f64da8a451222 0x8ae123878113d6 0xaec17e81591c55))) (q (q (w 0xbfc54085510ca2 0x39c4088ae30be2 0x5f2139c24708f2 0x8ac139875d0b0a) (w 0x19f409f8061042a 0x5f63b082470282 0x35b2068c24701a1 0x1034602830b097a)) (q (w 0x20444fa8ae304e7 0x3224068877901ce 0x1e340be87530f8a 0x1d8431980d90cfa) (w 0x1524030814108f2 0x16fa068c60b027e 0x3662c281b91702 0x5f61b2804706b5)))) (q (q (q (w 0x3a41f4830b001a 0x24943be8d4501c2 0x32c23c87bf0e0e 0x56460941b993c6) (w 0x87c06c824f19ee 0x278c06581b9048e 0x36623c8349002a 0xbec70686571a15)) (q (w 0x5740e78cd50002 0x6e63df87090dca 0x1344240815d0001 0x26dc11b83f302e6) (w 0x11e43df87d30372 0x152406880d90cfa 0x4fc03087610c16 0xaec28740018282))) (q (q (w 0xb3467488ca8373 0xbf417d80ef057e 0x82c065815d1ad2 0x8ac26e81050372) (w 0x11e438486e5042a 0x152406880d90cfa 0x50409f80610c16 0x82e3b08001048e)) (q (w 0x4105809f0f89 0x152406880d90cfa 0xd2400a860b0c66 0x5043b0813f00c2) (w 0x346492836e8003 0xc3c5ee864b0aea 0x423c8b1d0be2 0x248a06cc0610282))))) (q (q (q (q (w 0x26b413b8db705e6 0xb244b284d10902 0x32240068033180a 0x103c3ab884d0fa6) (w 0x82e5cb80cb163a 0xbdc13b80f30e5d 0x322400682c90066 0x331a10acd110eba)) (q (w 0x154427f86510412 0xc3c1378215136a 0x1d7210ac2470196 0x36a4328421f9096) (w 0xccc1b785751bf6 0x3403a8c0506ba 0xc3c5ee8c891732 0x2c7420785f50be2))) (q (q (w 0x27c10f422b88f2 0x54319820b042a 0x2f745cb84e30692 0x103c2fa85f1061e) (w 0x73a04fc479163a 0x274466a80ef041e 0x1f4c0ae820b9ad2 0x129404c420f99da)) (q (w 0xdbc04cc5830666 0x15442ba800d0b7a 0x7fc3c0897d01d2 0x83c12381c5180a) (w 0x32c06c867d013e 0x2c745cb8bdd081e 0x11e400084e3061e 0x5431987610282)))) (q (q (q (w 0x60308349027e 0x271457182730e55 0x3414073877a813f 0xda04fc09f0196) (w 0x234c0e380570212 0xde12386e502fe 0x27142fc82a31641 0x36f4706405788f2)) (q (w 0x5740e78d6919aa 0x1dec02b80cb19da 0x27c3aa86e5006e 0x15243de82470136) (w 0x1f1c3b580610c16 0x5400087b3027e 0x8ac0ff8754806f 0x1f1c0308037048e))) (q (q (w 0x4fc00a87b30ed6 0x301404c40578002 0x15d400685bd06de 0x1dec4be80e90aa2) (w 0x2f74207824700ae 0xdc1878b1d172e 0x1ecc3b587c708f2 0x5409f80610002)) (q (w 0x310c32b87e48003 0x85c2aa8d50806f 0xb8433540578b76 0xc8c698803680c3) (w 0x11e4692409989ba 0x38440a0409b8d12 0x5040598792813f 0x26d206cc74b013e)))))))) (q (q (q (q (q (q (q (w 0x330462e86a703ea 0x249c4888c5f0652 0x13743c68585148a 0x4260db82e305ca) (w 0xca42408b3b00ad 0x249c0b8891118be 0x1e342c28a4510ee 0x1e2423c81b70212)) (q (w 0x404f80d90e96 0xfc46c540578282 0xc9413782b10466 0x50470387750d12) (w 0x31cc088409f8002 0x3660b380651b92 0xdc04c8a911969 0x17c4954037987e))) (q (q (w 0xde19180370133 0x1e0a09fc7f5188d 0xde0db80370136 0x372406c801b069d) (w 0x1204509873500ca 0x310c65489bd0b22 0x137423c87830646 0x50404f81b7006e)) (q (w 0x350206cc00100ae 0x197c17d8583046a 0x311c41f848102b2 0x1a2423c803701b2) (w 0x15c04f80010282 0x30fc65b40378f12 0x5cc25b409f8646 0xaec0ae8d5d05fa)))) (q (q (q (w 0x1e4c23c88370f1a 0x36602b80370282 0xca405b8a731b2d 0x32f462f891101ea) (w 0x1e342c28927148a 0x2de0db80150212 0x1e22045c15d0115 0x15c01b80d9016e)) (q (w 0x173c6b040378002 0x14f401c405788f2 0x20dc33e81ba816f 0x2fb42bb857508f2) (w 0x5043c9874b01b3 0x176462040f5806e 0x15a084c5850cb6 0xef466c40578d12))) (q (q (w 0x120401d84d10d4e 0x1614144889d0a16 0xc8c17282e30f1a 0x220a0b3c783036e) (w 0x312c01a86b50172 0x10845f580cb0806 0xd441a682ff002e 0x32a424084d1077a)) (q (w 0x59c3c184790646 0x3d405b847902e2 0x401b814100ae 0x1b5c2ae89b4802f) (w 0x69435386c70486 0x2274285803b02cf 0x161462f8323074a 0x3aa01dc2e505c6))))) (q (q (q (q (w 0x2e5c2fa840f1be6 0x69623c853d163a 0x31042ec803b0fd5 0x1d5c2c281a50e9a) (w 0x6dc0a08057002e 0x3d413780370002 0x64414a8c16802f 0x3d610f8781138a)) (q (w 0x1ddc4228191179d 0xee01d8108834b 0x36407a81a50f1a 0x11e400b81b7016e) (w 0x401b814100ae 0x2c742fa8092802f 0x5e00b874a8127 0x22e27181b70115))) (q (q (w 0x346a049c1910125 0x2de23c87d30cfa 0x312207ac26103cd 0xf2438983510d96) (w 0x101428487110926 0xc8c3f28c4b0bbe 0x6960e983648213 0x90c1638d471369)) (q (w 0x8f46d38d4e8377 0xb940b341c583ca 0x4045803683cb 0x161c084408b802e) (w 0x426191889d0b12 0x1b3434c8a411251 0x79e0ae82a50d8e 0x19f425389731c25)))) (q (q (q (w 0x424078879303ce 0x541918c3f016e 0x50402b8479036e 0x4265cb8782816f) (w 0x2dc3ba80930f05 0x35a2049c14108f2 0x21ac0b340b78196 0xc9c21381c519ca)) (q (w 0x7920b3c58518be 0x36bc3f5848f05c6 0x59c28585050bb2 0x365462f8109016e) (w 0x24c3c685850076 0x138c0db86330116 0xdc0a0805708f2 0xcfa000c0170002))) (q (q (w 0x43c540178cfa 0x4e409b837e8003 0x1a6c2468e030e02 0x33402c8c4d0d42) (w 0x5746b481110026 0xbfc51782908027 0x204421085510bf2 0x8ea01bc0e70ca2)) (q (w 0x54305847b002e 0x5e0a080011a2a 0x17d42f585311855 0x22e23d81408077) (w 0xedc1708803029d 0x5c417b80c7012e 0xaec16c88d10e6a 0x1e0c12380371322)))))) (q (q (q (q (q (w 0x22c3c687610f12 0x17c42f580010846 0xbfc23c88110bea 0x50400b80e715c6) (w 0x19445038290806f 0x1cac20f88d08117 0xc2c23d80938116 0x17e42fa840d006e)) (q (w 0x204457185eb0be2 0x5c23c800101ce 0x381c0a040378282 0x70c0788110812f) (w 0x1a40ae82bb016f 0xa8c3b08783141a 0x2da063c60b0e96 0x31c04b40b782ba))) (q (q (w 0x50423c80370d12 0xbc43b94097802e 0x1d7433e8130818f 0x91c5008a0c8213) (w 0x4c63c682a302ba 0x91c03481b90e2d 0x290449486a0826f 0x38341728d428273)) (q (w 0x3c407781391c06 0x1db41d2815d0026 0x25520a7c7690ec6 0x2da0b3c79d02ba) (w 0x59e15d816700d2 0x4263a381090ead 0x31c0dccb0f0f05 0x1942084c0010212)))) (q (q (q (w 0x1d2a045c08b0712 0x4dc3b941c3806e 0x278c33e87d30f46 0x4dc0658108826f) (w 0x50401b80170c16 0x59c0454109812e 0x2b8c0a785f10bf2 0x42400b8479138a)) (q (w 0x22e0a080970386 0x22c06581b90ec1 0x26c0a0408b8386 0xc2c04940978116) (w 0x17c42fc85f5081a 0x11e44e28ae30bd6 0x1e4c33e81308127 0x11e4000860b018e))) (q (q (w 0x33b4105409b8282 0x26c3b0815d0196 0x404b874b0126 0x5040458037002e) (w 0x340b88afe806f 0x38540048ae3062e 0x24e0f78a268117 0x14c434483f100d9)) (q (w 0x323c14181dc812f 0x16741f1840117f6 0x14ac513806d1a5e 0x1a2462280931226) (w 0x30f42f3851480db 0x289c036859d0c9e 0x1a2462280931226 0x11e400084230a56))))) (q (q (q (q (w 0x1b601b80170282 0x5043a582950115 0x1d2a045c037002e 0x22e00b808b01ce) (w 0x1e4c301867d1a7d 0xb845c8409391a2 0x1e4a049c2bb0126 0x4e2049c093106e)) (q (w 0x380c078809b81de 0x1e341d2815d0026 0x350a063c7830f12 0x3bc09c8e0d19b6) (w 0xb340ae801301e2 0x1e243c683a5018e 0x11e400080930f06 0x22c03680170282))) (q (q (w 0x35a404d8e0c8027 0x1e0c09c86d880db 0x3c407782cd047a 0x35a437382f905f6) (w 0xec395408b82ba 0xa1c0ee4093938a 0xf744fb8bf710f2 0x1dc01d83630802)) (q (w 0x3404b8339035a 0x11e404980e101d2 0x5c01b80130a62 0xa42009c1410002) (w 0x206200bc65109ee 0x400a8d1501b2 0x6bc46840158026 0xc6450d8017001a)))) (q (q (q (w 0x17c42fc840f081a 0x39c4088ae30bd6 0x290201bc47909be 0xdc3a5403b9572) (w 0x40098141002a 0xbc405b87928127 0x24c03482bb0002 0x328204bc1410ec2)) (q (w 0x2ac0e3409b8332 0x5dc3b0874b00d2 0x182c04b8be114ba 0x50400a803708f2) (w 0x1d8201bc0010026 0xdc0658093161e 0x540a040378f06 0x286c0d68cac802b))) (q (q (w 0x17ac207840d001a 0x381426f89c515c6 0x772049c0e70a4a 0x7c44cc87e9044e) (w 0xec70140979226 0x1e343c9815d159a 0xaec16c89130e96 0x64426f85251aaa)) (q (w 0x99c04b800c8077 0x5a04bc5ed04d2 0x24c23c85190076 0x50402b84fb003e) (w 0x540c88ba3012e 0xdc2928e051aaa 0x5e000801309be 0x22c172806d1599))))))) (q (q (q (q (q (q (w 0x1d2c3c6879302ba 0x3840068033035a 0x15c00f80170196 0x13ec5d18d551c0a) (w 0x24c29284df0322 0x4c0a08037002a 0xd6a00bc7830002 0x3840068c050672)) (q (w 0x50423c89c117ba 0x642bb80150332 0x37e4187852309f2 0x400984df002e) (w 0x2552009c78f0003 0xb944f4401582ca 0xbe420282fd05c6 0xdbc6bc81650726))) (q (q (w 0x1544618847d0592 0x29d434286eb05fe 0x1224144878d09de 0x1e243c984dd02fe) (w 0x1e2c3ba87610f06 0x5e009881f0f0e 0x298200cc6851631 0x35e41c982fd080a)) (q (w 0x11f4164836f02ca 0xbfc18085511862 0x643c988e114ea 0x1dd43b0878302fe) (w 0x18cc6cf87870f16 0x152c34286eb0b62 0xa2200bc0170a9a 0x1e343c980198912)))) (q (q (q (w 0xde0348900803f 0xee126869f0db9 0x34c58886fb06cd 0x11ec09d40578226) (w 0x36745d6406d8d12 0x32f43e7408b88f2 0x25e3e080938fae 0x4059808b0d0e)) (q (w 0x2ae6b3860e8117 0x152c04587590d0e 0x5c23c800100da 0x470c876e80db) (w 0x438c87c08117 0x1c6452d40b38d12 0x5c04580b30d12 0x2ac009406d80da))) (q (q (w 0x19f404b408b88f2 0x1b42a5808b0d0e 0x1b63c580170002 0x152c23d8e190e99) (w 0x1e7c3438d671bd2 0x5c23c800100da 0x152c4b588a480db 0x1a1c2be8d671bd2)) (q (w 0x1dfc3bd87770ebe 0x400b847900da 0x1dbc58d8746802f 0x22e58d874a80db) (w 0x1e4a04bc0170026 0x15c08840b39a1e 0x122426283c7077e 0x2cc02bc06902d6))))) (q (q (q (q (w 0x25c3b08787002e 0x22c00b40978026 0x1e1c47c878c8117 0x25c009808b0ec2) (w 0x1a143c7408b8646 0x106a04bc0010116 0x4542f5883b0c8e 0x1eea059c0e70532)) (q (w 0x7c3d887b5197a 0x22c04b80130cf2 0x278a00fc7830f16 0x4c2be8ac51c1e) (w 0x1f2200bc01f002e 0x19f43cf87c10126 0x7c00b86870d12 0xf3c6da40178002))) (q (q (w 0x180c4828a0a803f 0x1a145b280168117 0x291c50240938026 0x1f4c04bc3cf048e) (w 0x25c3c440b78f8a 0x1d72063c0690f1a 0x31e06387571346 0x3632069cd071261)) (q (w 0x1dcc06980d993be 0x368a063cd15018e 0x11f41b780d3997e 0x1e7412380d908ea) (w 0x31c3b1874d0f46 0x345404980130bfe 0x24c2063c787002e 0xf3c04540d99ab6)))) (q (q (q (w 0x1dda035c06b0eda 0x1ac3cc8763110e 0x3428d8ddb02ca 0x37c072811b023a) (w 0x378c1c882bb0196 0x1fec4ef8dc10c9e 0x17fc3098b1b0126 0x1e1c31280170026)) (q (w 0x1ae009809301b2 0x1dcc045cd9b0fa5 0x2c6c03587bb0f02 0x1ae0498013018e) (w 0x1e346cd88b50eed 0x20bc00f876c818f 0x5c0098093018e 0x1b2063c06b0912))) (q (q (w 0x1224417876d126a 0x36645b874c80db 0x1e72084c8b50f05 0x15e06c810900ae) (w 0x40638b1b00da 0x5c009809300d6 0x2d7c519406b8f0e 0xa4c5ab85f91336)) (q (w 0x2bf44bb406d81ce 0x191c40884210bf2 0x1b6073806d05b6 0x1d740348057016d) (w 0x19e43b080570f46 0xa6403680b280af 0x5946f6878080db 0x1e407b40b38fb2)))))) (q (q (q (q (q (w 0x2be444781290246 0x2cc45a878c816f 0x36d2059c6790c66 0x1db41e7842312b6) (w 0x15c03686790166 0x4c03580930f0e 0x1ddc6cd879c8167 0x15c03680b30ec6)) (q (w 0x4c049806b0f0e 0x2b145078d1480af 0x5c343857d1586 0x271a009c01300ae) (w 0x16bc10040178b36 0x15e0f5836907d6 0x1342035c55111a9 0x2a4a036c49b08e2))) (q (q (w 0x1062049c0fd0942 0xf92059c4210502 0x2d1426840c7894a 0x2f451440d9894a) (w 0x54c0aa841b07f6 0x286c24d840d09a2 0xc6418a830f01b2 0x1d841238bde8213)) (q (w 0x5c408480b2823b 0x42418c88028213 0x1e241648c0b0166 0x1d843c8878d1652) (w 0x1a2c3c9878d023a 0x183414d87870d02 0x42645182c90532 0x1ee43e187f10f41)))) (q (q (q (w 0x2b3c1cb8a50823b 0x4de23588888263 0xfea09dc61b11a9 0x5061b5836d0dd6) (w 0x5041f88b1d1b81 0x133c20684730c4e 0x50623984d302e6 0x53e0888aa706a1)) (q (w 0x9dc01a805f199d 0x33820a9c10d0226 0xe9c1b7415582c2 0x6b624b814082cf) (w 0x6be2d2833b17fd 0x6e60b5823f1559 0x194c32886250d21 0x345c0278c908387))) (q (q (w 0xe8c38e8566838b 0x79629084fc838f 0x5dc2ee806b0a01 0x79e165827b04ee) (w 0x2d0a0ffc67f1071 0xde41b9420b88be 0x55e0ab8490841f 0x108410ac45f0c75)) (q (w 0x2b2210fc2ff09d2 0x19ec4cb422b959e 0x11dc4bc42338c4a 0x25e03480968477) (w 0x9362838acb0a09 0x134a127c2e111d1 0xb2c52642618706 0x9e607589e284e7))))) (q (q (q (q (w 0x20aa140c47109a5 0x3f443442838c0e 0xa963818712852b 0x251a153c5391199) (w 0xab622f82ab85aa 0xb1416b8aa3109d 0xac64c2846d08ca 0xace25281710565)) (q (w 0x2dc2162c49d16e1 0xb5c31b42dd892e 0x107216bc3a31932 0x31f415842e781ca) (w 0xac62a9861b1356 0x13746748a7305e9 0x2d7c27a841c85d3 0xbbe457863e85db))) (q (q (w 0x378215bc16d056d 0x2e144f142f1819a 0xe24573860e85e7 0x10843fc85eb0be2) (w 0x11b442742f58836 0x16404f430188ca 0x119c263409f80be 0xcec00b4305878e)) (q (w 0x35416a827a802f 0xc960178df0860f 0xcb65a5830f1691 0xada19cc4ab17a9) (w 0x26e4192433f8592 0xce2192c0e50046 0xac20e434b8202 0x286a017c40b005e)))) (q (q (q (w 0x2ac421d844d075e 0x10d21afc6070816 0xdce3038513076a 0x8b21bdc069029d) (w 0xcec467437f9b56 0x11dc6be43918c0e 0x7f40fc82fc873b 0x32620780c883fb)) (q (w 0xc221dbc2cb05dd 0xb445cf430986e2 0x1a2c299861686e3 0x14bc57a8278877f) (w 0xa7434386750a82 0x79213ccca50542 0x12ac50d41e589be 0xb9e18882e68543))) (q (q (w 0xf0e20780e10835 0x33721e2c53f18cd 0xf2e595841d099a 0xd6406182ed12ed) (w 0x48c57f8129001a 0xd6620d899b099a 0x25dc57f8afd071d 0x17e4207800d123a)) (q (w 0x305c1e5435986b2 0x29fa192c359064a 0x11ac67343598d06 0xf2e29c8bbc871f) (w 0xa9a1e6c31516d1 0x17ac2f48831061e 0xf763008b6e87af 0xf9608288a50c25))))))))) (q (q (q (q (q (q (q (q (w 0x22821f3c22f03e1 0x1bdc36b8a9d0c42 0x1a146e343e98dea 0x1006342883887f7) (w 0x3aa20aca2b1561 0x3f414e441f800e 0x9e443a82f2884b 0x27604e8687194a)) (q (w 0xf9a13cc53316d5 0xabc2eb85d50422 0x26d40fa8a748423 0x267c58443e78aae) (w 0xfa412644278bfa 0x10e422a85fa849b 0x17ea1f4c0bb017e 0x1074227835f0186))) (q (q (w 0x181c20583e90836 0x181c00b40c389be 0xd7e2b58d20802f 0xd1656a8bb30689) (w 0x10ae02f80590d35 0x10b668b81c50685 0x542222c0fd17a9 0x1fbc3f140918122)) (q (w 0x1112227c3ab074e 0x17d415344458c02 0x325a153cb4b061e 0xd6a22ac36d092e) (w 0x11ce5c3830f1462 0x29c21f9c3f316d9 0x12362cf84af0c0a 0x2ada00bc51f002d)))) (q (q (q (w 0xd045a344918cf6 0x2ddc45c8a928927 0x4b60968a16896f 0x117220fc00b083d) (w 0xbea016c419005a 0x10ac53d41f783ee 0x12f631584568977 0x19c4603822f1191)) (q (w 0x12dc36d422f8c4a 0x8ba268c40b1656 0x40c5c444d58cf6 0x1dc414d875a8207) (w 0x4c61ca813089cb 0x89615782030449 0x1f42157c0d50e9d 0xebc49d4395823a))) (q (q (w 0x35468244e98686 0x13c6070829089df 0x3227ac9370019 0x194227ac4f50332) (w 0x91c318450988fa 0x143e0ca8d128a1b 0x15e4289ca1b09f1 0x103420f841c8a33)) (q (w 0x144c1aa81e48a37 0xd5629084df1436 0x16d41d084431179 0xbdc32e865b0436) (w 0x227c30d88d506fa 0x11dc1b7421b8596 0xdc22a6c47105ef 0x5c40364245848a))))) (q (q (q (q (w 0xc2c1f5836480db 0x8641ba884e8a9f 0x1adc17e82f90c76 0x3540ad44e789ce) (w 0x2744416869a82b7 0x35241be88ba8aab 0x110c30d889f0c6e 0x1f741d0861b0c72)) (q (w 0x18b46d6455d9392 0x2f9440745678bde 0x118463545779376 0x15e663284c1098a) (w 0xe642b183030699 0x308a2b1c6fd074a 0x164e10789ab06ea 0x158c1cc8d290d35))) (q (q (w 0x10a42028407109e 0x318c38e897b085e 0x10be36c83a30daa 0x4522b1c5251c09) (w 0x12ac222459d8c02 0x4b6135812c888b 0x2e12135c4771a95 0x1a1c27945a18d0e)) (q (w 0xb7620882dc89e7 0x113a179c68705e5 0xcec1b94411895e 0x846112821086e7) (w 0x27a112c0cf1bb9 0xfc41ac409f80d2 0xd7e186835e889f 0x168e341862b1975)))) (q (q (q (w 0x23b22d6c2cf15a5 0x88c28a45b790f6 0x88e30185ef11de 0xb5a2dec3e30775) (w 0x26ba16bc3670c36 0x110c31c45cf83d6 0x2b041ad45db8c3a 0x14b458483310b52)) (q (w 0x177e0fa84ec8b53 0x2dc2304c0ff0019 0x2602306c605093e 0x1e22130c4a104c2) (w 0x33d2311c793148a 0x4d444f439b8736 0xe5c4bd41338266 0x43b841358732))) (q (q (w 0x874110850a8733 0xd44184834e843b 0xa0624d82808443 0xed42c081eb0b5d) (w 0xf2c0eb88ed1a76 0x20c41f88b6513ce 0xc262a0860f0bd6 0x135a1dac7ff0eb5)) (q (w 0x37cc1aa43cb8822 0x2382208c52109be 0xc64288450b85fe 0x10342388b1c8c7f) (w 0x19fc2cc84268c83 0x10342388810884f 0x3e420989b28c8b 0x4344ae81128c97)))))) (q (q (q (q (q (w 0x19661f88b408caf 0xdc232dc683188d 0x14b458a43718496 0x2e405a810e8cbb) (w 0x25612c8094816b 0x17d45a480231151 0x4de16881368173 0x2a7a116c4e90459)) (q (w 0x7f465944e9890e 0x19ae2358b2c8cbf 0x131a34ac6250d25 0x139e23582d109ce) (w 0x1140da469982ca 0x18bc6938d6e808b 0xdb425e41b589be 0x18be1d98cc2897b))) (q (q (w 0xb1616e82c506dd 0xb7626f851f1605 0xa7a354c68910d9 0x1aae09081230106) (w 0x1e52223c40b088d 0x12bc51146ad8002 0x1ac66b188a08d5f 0x102c4e28ca51119)) (q (w 0x1ae607f84928d6b 0x25c235dc9e50ee9 0x1d457b4117822e 0x1b2625484bc8d83) (w 0x20f2177c45f05dd 0x10f2073c0e708ee 0xccc1ad46cb8202 0x1b3e49985108d9b)))) (q (q (q (w 0x4ea369c0010fa1 0x7ec13d46d58aa2 0x1b5e1698cb303f7 0x1e9a36ec0210019) (w 0x43d246df8002 0x1b8e2338cb88dc3 0x13ec2a8813b0f25 0x137c6aa8791031a)) (q (w 0x262c14b87750a42 0x9fc10a841a8dcf 0x19841b7840d164e 0xb2c3738dd50cc6) (w 0x13ec3c885510712 0x7b40c68d5503ca 0x2d9c29084df0bfe 0x8564c582970eea))) (q (q (w 0x148426f8d6503c9 0x134420f834283cb 0xe141c683650842 0x117213fc4f70afe) (w 0x1e0c15a88e508be 0x13e4289830f081a 0x7240e988a704fe 0x199c3c3816b03ca)) (q (w 0x37542b38dad0cc6 0x137c2ff8b6b103e 0x36e414d8b670a42 0x1e3410a898b052e) (w 0x1034456841a83a7 0x2d9c347817708e2 0x262c14b87750596 0x144a13fc1d30f22))))) (q (q (q (q (w 0x1e4430d827f00d6 0x74c3c982970eea 0x72428a88a70762 0x137c2ff85211316) (w 0x30c62b851280d7 0x34543c28c81001a 0x229c28a83b100d6 0x148426f85ff0392)) (q (w 0x158c4c582970536 0x3405f85fa80d7 0x1e14640840b0db6 0x79431e86431a2a) (w 0x17fc2b1806b09f6 0xa6c5b3852109be 0x1ae10a898b052e 0x5dc0da840d04bd))) (q (q (w 0x170c2cd84fb0a26 0x1e443c382cb1612 0x1dd403586850d16 0x148426f85ff052e) (w 0x1042035c98b16ce 0x15fc1b4836b071a 0x30a43c940bf9156 0x72628c836e836b)) (q (w 0xc3c136800b0459 0xdac20688cd0cca 0x198426f81ed0392 0x1a3c6ea80bf0cd2) (w 0x2c240358b670bfe 0x2fe3c3852109be 0x160c05f867f0369 0x148426f87871612)))) (q (q (q (w 0x2fe3c8878516ce 0x2fc25c81090539 0x2fe035898b16ce 0x22920dacba506dd) (w 0x262c123826f0c62 0x1e443c6806b0ec2 0x103428941c9817e 0x13ec22f82870836)) (q (w 0x5ac2e1859b0982 0x1e4c3c384891612 0x22940e4867f0d16 0x137c3c280bf04de) (w 0x2fe5b3898b0a42 0x7261a0837f0925 0xdbc50d80c906a9 0x7241b9800d0186))) (q (q (w 0x137c290806b0816 0xbc49b40c38bfe 0x2fc29084df0186 0x30e5ee836e817f) (w 0x137c18788df0b52 0x1e1c290881f0d0a 0x7265b380bf0d0e 0x1e1c0e48a250f05)) (q (w 0x2fc34286870f1a 0x1ae5b3806b0ec2 0x314a05fc85f0f25 0x253c3c941c98596) (w 0x335469b8c0883a7 0x177446a41e58d42 0x1ac09b878883db 0x8563c687870f22))))))) (q (q (q (q (q (q (w 0x2fa116c9630e95 0xf3c2978d1510ca 0x2fe3a5816b0f1a 0x1d2c0b5890509a1) (w 0xf3c2ff852f12c6 0x117c4ff425f8f0e 0x85405f878504be 0x14bc4b1874b0f1a)) (q (w 0x28f205fc7870bfe 0x42c02983630752 0x2e1c52980ed01aa 0x34543c28b9d066a) (w 0x14bc4b1874b02d6 0xa5c3ba87870bfe 0x2fe05f8783176a 0x2fc3c885530391))) (q (q (w 0x1e1c5da82970eea 0x2fe3c6806b0f12 0x1e4c3ba82730f21 0x240c5b582970d0e) (w 0x1ac3c4852f176a 0x1d8205fc0bf0f1a 0x42e3c680bf0a1a 0x36a0e4c9cb12a9)) (q (w 0xafc1668cd50746 0x5ac0028489186e 0x1e1c3c9829d048e 0x1d842968b5d103e) (w 0x414035878d017e 0xe1a06dc10b0f22 0xbcc2238ca3050a 0x1e1400287870d0e)))) (q (q (q (w 0x1d8406d8013053a 0x1e44082806b017e 0x2f043c340db8216 0x1e44123801316ba) (w 0x2fc3b0878d1652 0xdba10ac06b0f12 0x10942228b5b16a6 0xa642ff88870196)) (q (w 0x2ca43c882c90816 0x1e1403587890ec2 0x36c3a588a5042a 0x29ba06dc0bf0f1a) (w 0x144210ac40b111a 0x124c10a8bf101ca 0x3f4205896900d6 0x4dc3c8421581b6))) (q (q (w 0x1e2410a87850026 0x1e343c380bf00d6 0x1e22009c0db12d2 0x1d2c3c18761012e) (w 0x36c4b487870026 0x4e03580bf0f1a 0x4c2be810b0f21 0x211c192409781b6)) (q (w 0x2ca43ba80970e96 0x15f430986150f22 0x1e343b080db0026 0x2fc03585ff0f12) (w 0x25e16783a28027 0x114a05fc1ed04ed 0x42e16580db85de 0xe3a0f6c0050ee9))))) (q (q (q (q (w 0x2dec3c34215879e 0x97e00985270bfe 0x1e142ce80050e95 0x1ac0858788800b) (w 0x9ce002877484db 0x1f9c23084490ddd 0x12244978cd519f2 0x2a3a13fc16b0c36)) (q (w 0x9fc3c98a970902 0x1e2458d874b02d6 0x1dd40358273036e 0x97c009852704da) (w 0x9fc4528be88533 0x9cc14c867f0f26 0x97c009852704da 0x3032136c06b0f12))) (q (q (w 0x17fc11642738902 0x9b43b080130a4e 0x9fe1658de4845b 0x33c3508cdb11d1) (w 0x5ac55c827f01ae 0x299c00940d799f2 0xa662448c0c84ff 0x2c1c13f82cf8f0a)) (q (w 0x9fe12f80130a06 0x93e3c9824f084d 0x1e24009852701ae 0x1dd412f822d00d6) (w 0x9b43b0827f052e 0x35c30d824e81af 0x97c11680130a4e 0x1d8413f82970eea)))) (q (q (q (w 0x9cc20a40d784da 0x96c03d81dc849f 0xf441ee8735018a 0x117c26084c70902) (w 0x102c1278b2b005e 0x8b40b580d70f0a 0x4c293826d0ec2 0x1414e402f84be)) (q (w 0xdbc28b81cd0ec2 0x197452f830b0232 0x185412f806b14c6 0x2e742ff80130a4e) (w 0x294c25587850f06 0x1601787830f0a 0x1454b82990f25 0x97a002c01304be))) (q (q (w 0x160028481181a 0x4c0028dd70f21 0x243418f842e800b 0xbe2ed84e68027) (w 0x23f2035c26909e1 0x154c48b40c58596 0x3de07b812281af 0x2cf20e6caeb0ea5)) (q (w 0x1824558422d8b4a 0x97e3678774849f 0x93e12780f91561 0x3742136c0fd1405) (w 0x59446142738662 0x28b410f88da84ff 0x1a943ba421f8aa6 0x2be457680f685df)))))) (q (q (q (q (q (w 0x366c3e840f782de 0xc9633c822e863f 0x1e421a0c2d10ee1 0x18840ab4343960a) (w 0xd8e076849286ab 0xdce5b585450f05 0x1e4a14bc2970ee9 0x143c5878d133a)) (q (w 0xe26158878886ff 0xdcc240837f0f21 0x2c7451d89e086ff 0x179c2f58479071f) (w 0x1e0c2a283a38c1e 0x16ba1bfc37f0d0e 0x279c0eb8d41094a 0x193c20f8c7f011e))) (q (q (w 0x179c2f584790836 0x35fc0028c670c1e 0x1a2c41189d70a82 0x7ac2c08b228823) (w 0x75c5ec41eb844e 0x75e1f885d50b6e 0x1fc40eb81eb0b5d 0x23c1d7883100ee)) (q (w 0x183c33a83090bd6 0xdcc00289d70822 0x1e0c1bf868b0a82 0x2244fc836083af) (w 0x154c522831d0e96 0x1e2c3c4854509ba 0x25620f5c783000a 0x18cc0f583d71b72)))) (q (q (q (w 0xdba0f5c5b10f06 0x11e40a0826b0a3a 0x7ac0a0c7910d0e 0x116a0f5c78303ae) (w 0xa6c4908171111e 0x36e44d042278f06 0x1e4c0f582270eae 0x11c451841eb86e6)) (q (w 0xdcc3c9422789a2 0x104c080843884d7 0xf7441882268613 0xb2c44f42278816) (w 0x117c5a1826a86ff 0x1e346bd87348823 0x1cd412582048827 0x2c743c4878d0f16))) (q (q (w 0x21c03b800d081e 0xca46cc44258102 0x25bc10282f90653 0x109e3c687890c46) (w 0x5e6187864102f1 0x1e144e5815d084d 0x6dc00286330f16 0x89c002842502f2)) (q (w 0x7ac1b984110a8a 0x89e0eb878304d6 0x89c345820b188d 0x5040eb878304d6) (w 0x8c20a0c78303ae 0x6961f5830d034a 0x122c58284670499 0x75e2c2861b09ba))))) (q (q (q (q (w 0x60e2ab818314e9 0x4546b880070659 0x1420e85eb0fc2 0x4565ed830f0a72) (w 0x106a105c3111ae1 0x89e3138475005a 0xd1a126cb2b0019 0xdac0d3426b99d6)) (q (w 0x17f424c84bc834f 0x11d40d34373800a 0x109650d8b168823 0xec446444279262) (w 0x10be30284af0fc6 0x134a223c5f10839 0xf8c2a6836f0932 0x9b2229c39d10e6))) (q (q (w 0x40421b426d865e 0xcbe1978bc488b7 0x288a233c65f19b5 0x181424684d50922) (w 0x126606585108927 0x113a059c30f0165 0x1a04612444f8a52 0x114e0b884528957)) (q (w 0x250a257c3ed0d51 0x11ac4a144bd88be 0x12a41a244e78596 0x9a43ba434586da) (w 0x118623084c084d3 0x13c62c68a570b7d 0x209227bcdc505f5 0x34ca28ac15d01aa)))) (q (q (q (w 0x7f417e88d503ea 0x3fc5ce41f5858e 0x77414381e0858f 0x62e0c58774850f) (w 0x1dd2147c28f0ee9 0xa443ba428d851a 0xa4e14987748523 0x1dd2075c26f01d5)) (q (w 0x3843ba40dd81ba 0x38e071877481c3 0x1dd2142c2850ee9 0x63c3ba40e981d2) (w 0x9f613e8774831f 0x1dd2133c2670ee9 0x6443ba42d985b2 0x6560ca87748323))) (q (q (w 0xa720ccc1990ee9 0x9bc14f429d84de 0x66e137819a853f 0x1dd216dc2db0ee9) (w 0x206c3ba45179022 0x14764cd87748a33 0x1dd2290c9a70ee9 0x26943ba452791a2)) (q (w 0x14be4fa87748a5b 0x1dd21bbc3770ee9 0x20143ba40098012 0xaa615487748aaf) (w 0x1dd22b1cb990ee9 0x30543ba4567976e 0x163643f87748b03 0x1dd22cdcaab0ee9)))))))) (q (q (q (q (q (q (w 0x306c3ba45a997a2 0x16fe42a87748b6f 0x1dd22e1cc8b0ee9 0x9bc63f428b8516) (w 0xf661ec87748bb7 0x1dd22ffc83b0ee9 0xc4c3ba46099a56 0x6fe13781be8627)) (q (w 0x1dd2313c26f1b85 0x9bc43a409b8136 0x16762ce87748c7b 0x1dd2321c98d0ee9) (w 0x9bc6d443c38786 0x32606487748cbb 0x27232fc8530ee9 0x13d43ba409d84de))) (q (q (w 0x146e137851a89eb 0x1dd220fc26f083d 0x19143ba450f8a1e 0x2e613780b88c8b) (w 0x1aaa330cc170ee9 0x1ac3ba466384de 0x45e08b877480d7 0x1dd2196c26f0659)) (q (w 0xb743ba40e781ce 0x3de07b877485bb 0x1dd2059c26f0165 0xa1c3ba426f8956) (w 0x4d41cd8350850f 0x175c1c085008737 0x1a5433943818ad6 0x1d5a255c6030cee)))) (q (q (q (w 0x87a332c75315d2 0x99c2fd466785a2 0x17d45a5462d8c5a 0xd9402385bf09ea) (w 0x3227ac0c906b6 0x32944e280bb16e2 0x208424f86050816 0x25e16080968cd3)) (q (w 0x13fa160c40b1471 0x10842fa80e50cba 0x3944a9465d8832 0x2f0c0e08cda8d2b) (w 0x1552352c1650dfa 0x107c36e46a985e2 0x2c740bc8b97081e 0x1aae205883082f3))) (q (q (w 0x18f421e802d06dd 0x1aac20585e71656 0x10f44d4836e8d9f 0x1b3c5ea46e7866e) (w 0x2ec21e836f092e 0x2e355800b0786 0x2c5ca840b0499 0x3407f86e68017)) (q (w 0x2c3558c8901be 0x250a005c40b0836 0x1b2c1b7424d85aa 0xf0e005847708e2) (w 0x105c1ae8c5b0db9 0xc445ca800c887b 0x28c424e843d083a 0x11c4205836f180a))))) (q (q (q (q (w 0x2e1e1800b08ee 0x19b20fcc1f90bbd 0xf0e302862b0952 0xa3a21ec68b0acd) (w 0x127c1e545df8bda 0x15ac29a84f88797 0x8340cd430d861a 0x35cc27c841d0056)) (q (w 0x15e2355c5e90bd6 0x64428045799536 0x298c1b246cb8a7a 0x177c1f246cf8a6a) (w 0x17ac17646dd9146 0x103c53742ed8dba 0xf3c2c28bb88dbb 0x1ba6299881e8dcf))) (q (q (w 0x492376c6490afd 0xa7c09446ef853e 0xc2377c6ef0292 0xc60cb84ff0426) (w 0x1a320cbc6ef0ced 0xe62109c69115c6 0xe663b2877306fe 0xe543e585e11485)) (q (w 0x13fc0bb8d3904ea 0x138c00088b10afe 0xdd40dd81c684eb 0x33442f089b505ca) (w 0x91c662889f1772 0x1e9c3d485850a0a 0x117c16484e304ea 0x6ee22f83990f26)))) (q (q (q (w 0x71e1b48adb08fd 0x71c3958d9b0f6d 0x84c0dd876f0f9e 0x14d420684030692) (w 0x65c5cb8369063a 0x223c00685f50062 0x148c1d88333075e 0xc3c1ae83650a72)) (q (w 0x102c5ed87e103be 0xa420cbc5eb0be2 0x65c0cc809b0dda 0x223c0068b970062) (w 0x17d42fc83690666 0x1f841b2853506ba 0xba018c30f17b6 0x1d9c1a084c1090e))) (q (q (w 0x7243c6402f8eca 0x4843c88159005e 0x211c073845f08fa 0xdbc29a81df0ac6) (w 0xc41a3804d081a 0xd741b285230816 0xbe5ed87e1061e 0xa7c09381590159)) (q (w 0x26e1a3804d0592 0x9dc3c885dd0c6d 0x65e16a8790815b 0x148c018809b005d) (w 0xd941ae85390a6a 0x1f84205830f03be 0xe0c23f402f97b6 0x5616a80148063)))))) (q (q (q (q (q (w 0x10340178c050061 0x1cbc2f08a208137 0x1ed416a8d1104ee 0x139c0ddc7670f66) (w 0x7262318a88838f 0x1f443b881430f95 0x14d42918033038e 0x2e5c059800d0196)) (q (w 0xbc602809b1912 0x59a04dcbdb081a 0x14f44138361070a 0x1f8420685f5061e) (w 0x59a059c02f17b6 0x59e2fa836111be 0x24c41c2865d0a11 0x71e20685f106de))) (q (q (w 0x1ce40b182491189 0x437087650f52 0x1edc19f874082c7 0x58e20581630ede) (w 0x1f243a082491361 0x58a109c76f0f9e 0x14e429a81c707c2 0x1f84187809b02ce)) (q (w 0x2f6c206802f180a 0x207433b409b8166 0xc428782130fae 0x40184163877a) (w 0xd8429181630f0a 0xeac1f083a70752 0xe0c08a836f07be 0x2cc04d8563108e)))) (q (q (q (w 0x102c3f0802f180a 0x17ac2f885f5081a 0x1ea2017cbdb061e 0x436f87650286) (w 0x26e1c183fd14ee 0x1f443a183d5189d 0x6ec3dc40b389ce 0xd7419989310166)) (q (w 0x26e019845f0136 0x190423b8c050be5 0x3403a8b1d061e 0x2ce01782e717b6) (w 0x9a08ac3e11469 0x242013c35d0092 0xc4226845101f6 0x454498816f004e))) (q (q (w 0x9e03a80cb0136 0xc2048c5231719 0x10dc1ae8931089a 0x1d407f8337065e) (w 0x28c0f04027804e 0x46c0a8409b824e 0x1134228809b0147 0x134027804907fa)) (q (w 0xd8453b83830062 0x9c29e803903be 0x1d40488b4b0a3a 0xb9c5ed800d0166) (w 0x9e187802f163a 0x13c1fe88590135 0xd8453b8383009a 0x1d429e803903be))))) (q (q (q (w 0xb9c5ed800d0166 0x9c187802f163a 0x11440518af88073 0x1241fe836f089a) (w 0x2cc5a583a7009a 0xe0c1738bdb001a 0x1f52024c02f163a 0x1f3c3db8931002a)) (q (w 0x7bc46b40158ede 0x1f5c40180510366 0xf841d483ad0426 0xd8429c801506da) (w 0x24428e83bd0092 0x34059802700ea 0xbc58e82e717b6 0x139a00ac039061e))) (q (q (w 0x24c43ea80398196 0xd7429c83330f6e 0x2cc013801506ca 0x14745ed800d00ea) (w 0x2c745a582e7061e 0x2bc41b24015805e 0x131c0ac826a804f 0x124126811c8093)) (q (w 0x11342288475066e 0x1d41b7809106c2 0x2d2c065834909c6 0x2c741c183bd08be) (w 0xb9c29a802707be 0xbc28e801517b6 0xbc173800d061e 0x1597b6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979533911),(2,2040039),(4,125357748543540),(5,15101255881),(8,270233571573309445),(9,11602063208965356537582268313438129229308526706732),(10,15369576601),(11,1085494519158989007),(12,4685981958111478079561),(15,62128917299273),(22,75566055071195379098886278),(24,1135030266232520913),(27,40135731519513),(28,81922005671989),(29,33852062992223840661471248),(34,126455515504777),(36,4665503918902459210591946941366352),(42,144128933447737351),(43,628946386297930151885490462885),(46,238713322386694149),(48,12819111996),(49,22541666254865),(53,103365100068916),(54,123709756670105),(63,905324690909896837),(69,9372026922630763683881),(71,1035950524204638342),(73,136904298913945),(74,132503634845841),(75,224858516987950),(76,454903699236659205),(78,5132066196407398642239043458498613),(79,3800470679781304901641),(80,2213847997219260760069),(85,77380587629361430081011912),(86,1134966483752230932),(89,125909182521497),(90,28039224385544),(91,101165808427153),(92,574473397017020715467392753717),(95,563009331076177940),(97,139102047011012),(98,97315168100384),(99,1013430876330262673),(100,13154541620),(104,9445746396616359248073),(105,633902378470275633969568808985),(107,563012082607030340),(108,8302025738899525206166),(109,563005482785480745),(110,84122639949876),(112,10000425012),(113,84122639835188),(115,1013422629590343732),(116,10000310324),(117,684629066775560245),(121,56629077106735),(122,3689614556259667820550),(123,828746454008995892),(129,9076798001593970188423),(132,9482761497894420947040),(133,68726255165481),(139,6789090952890425581620),(143,1842001386330562566),(150,118210050556051),(152,56630687965263),(153,69827377242133),(154,69827377635407),(155,68727060865121),(156,14942191480071398768646),(157,69827377856565),(158,9445881521099398504670),(159,9445818456959310463177),(160,136904298537032),(167,4990022472863264430258459691393032),(169,25994598616594405698773012),(170,3557105681),(171,3542202753600629358668),(173,29138735996936),(188,70126147159865127035142197),(189,55528357437448),(190,1044949476249731207),(192,148568824826214594975820300294),(193,508963389520125997),(194,2555860939762476901350322098241609),(196,3800421132488487018521),(197,95119098552372),(199,92919806599220),(200,125905424130100),(202,125905692565556),(203,16911933493),(204,125905155432500),(205,774711505958502453),(207,1013430876867526816),(210,72846340952468637108084905),(211,9445872508401713119451),(214,1153060607929049303),(215,9408884439714182652111),(218,8302025744947779018912),(220,563003282755493913),(222,1135030266031128724),(223,9335092916379678318617),(224,3020234784),(225,76473708756679523212951740),(226,1148550411634647175),(228,3579087227949844643884),(229,328789163828887577),(230,68914380091244352664674328),(231,38386604776471821067272196),(233,1143967637840781344),(235,314474553079777633937912414280),(242,38385350312301467625635844),(243,8560320682276428357652),(244,567488191557648428),(245,1121520013615366168),(246,8412152194057900466201),(250,68723033874464),(251,34088954470432),(252,55531914272813),(253,490925348289355796),(254,7315234848),(255,1148554810352017592),(256,8892402627796626940069),(258,4686036006804967432240),(261,70126184003803228830482565),(263,51132458672198),(264,9445818460806795747517),(266,68727060832329),(267,62127776063527),(269,572025878998401077),(270,56629546967087),(271,666601471911698492),(272,11953940559863398596612),(273,77078282337941882249027756),(274,29139474259987),(275,1139532766213980294),(277,463924642991120452),(278,9445881510652964102334),(279,9445881522749001416924),(280,1085493418036633764),(281,1148557009375502524),(284,572019281995980887),(285,1153045213423935648),(290,8388943889),(294,68725651185684),(295,1040453574142926980),(297,11953940563712092479558),(303,7932946729590055813172),(304,1153045214095057056),(306,436889300592959505),(307,12550823988),(308,12013690932),(310,118211393167513),(311,9408961009154117541940),(312,32989308690452),(313,1148544912465666193),(316,1148554810352247009),(318,103916265431092),(319,68727060832297),(320,140752589643936),(321,127008694263961),(322,103916265185332),(323,70124191552762044386181172),(324,4685981958111276752969),(325,1112492474402897972),(326,846777896961998900),(327,828760198978109492),(328,846774597487591476),(329,846777896022474804),(330,123709488152729),(331,136901614182452),(332,69827377766487),(334,101716101103669),(335,136351858360373),(336,1031446924644434117),(338,3006815),(339,76171514195260163705348244),(340,1139542110049198132),(341,68725651185689),(342,121504423911449),(343,963853888912793621),(344,69827377897573),(345,123708950913159),(346,1108009767241474203),(347,53330340814865),(352,140202162643145),(354,9076811512392852275335),(355,1040449724912705671),(359,117656268021857),(363,314474553079719074496963362862),(364,139100906020916),(365,139100905906228),(366,1085494519158644788),(371,115462211051653),(372,463926290983280672),(374,633900564860126732501604532276),(375,84672462872628),(376,47830903496723),(377,1139547611030364308),(378,9445872513350320750740),(379,123709890969806),(384,4612104896077579534380),(386,563003284903239712),(387,68723033800729),(388,135254830145683),(390,1085493419445952713),(393,8560320698774203703348),(399,9298239945236413849641),(400,508963389319012425),(402,9408979025203304317148),(404,2576145825245690548119166274306087),(406,70126147051750145118994485),(412,135254628819094),(415,53329871052817),(417,1134976932669857884),(418,9408947489558740263112),(421,135254628819091),(425,114903864606728),(426,38387933104204405648506956),(428,77077913376038260135559344),(431,1085494519158907081),(433,1040449725516537879),(435,224306412503116),(440,8389533713),(441,9445881520549575532763),(443,1148557009375043636),(445,4990022472863264430258460295430169),(447,69827377725493),(448,77380144830940816575168676),(451,1153060606586691772),(452,125352849416305),(455,77380587633869427217940681),(456,1040455223410835663),(461,572025877454987272),(462,1153054010859167904),(463,38387453479846891496267846),(465,77380587629365828395999433),(466,572019280922140745),(474,1148556457873997848),(475,563005484932964393),(476,1153060607593316540),(479,1121528813736173752),(481,1153061708313092311),(482,1139547611097391305),(485,9445881507353758130336),(486,125909182554260),(491,76171514226791410088812745),(492,9408979020803647176756),(493,33853465129440271045066768),(494,136904097587398),(498,1153058410314539060),(499,572019281996062765),(500,74357276821027540949966995),(503,123709689569425),(505,1153061707440529553),(507,9408924968811555397777),(509,1139547611433148617),(511,1080987069898621072),(512,1139547611097276600),(520,1153060608935755995),(521,131951059501081),(522,127008492937348),(527,83572884037685),(530,1031445275578392782),(531,1139536614437609678),(533,1787969185918369801),(534,77077913371533560258347208),(535,9445881522746920943823),(536,4649007398023202455628),(539,122060220711062),(542,9187564039927040778292),(546,136903896260761),(547,16845930644),(548,572024229395554336),(549,1044945627757215825),(551,9408924972110761762992),(553,1153061708514467993),(554,9187514500331408646344),(555,633902378359595187678180262094),(556,1148553160883421371),(557,122060220711059),(560,563003286044237856),(563,14905541237433698844704),(569,76473118411319672397496521),(573,139104395993241),(581,572024229798355023),(582,1148557009375387855),(584,140204713058509),(585,1148557009375428823),(586,12913288357382778961998),(588,14430011413),(597,631424382291869186307911303358),(599,1139543211977195725),(602,1153061708514320559),(603,1121518367435563140),(605,314466089897928910805921841161),(606,995364241152581652),(607,69827377455136),(616,136904097628375),(618,9408979023553701331164),(626,9298280511169976664088),(627,68725986730004),(628,436896997912944672),(631,55528894308377),(632,572024230469304367),(633,1139547610292166844),(634,8560320688878599569460),(635,4685981953712290398240),(645,887265758219247657),(646,68727060373529),(648,14430011540),(649,8707908163813708087502),(650,3557138457),(651,120960373170228),(652,9408979012007419551796),(653,986396080735313973),(654,115461875507252),(656,118210654576692),(659,139100905914420),(662,1022418281489924148),(663,990876039654703156),(678,15101305038),(679,1085495067304075400),(682,14647106630235101274130),(683,115462210887732),(686,4686036006255144190012),(687,563005485335814217),(690,139644487065687),(691,1153058408234164276),(697,633898146676441616215547707565),(699,110621361578704934185582662),(700,67294743462145358904603691075447914528),(702,139104932864184),(704,1139534415212519476),(710,564561413225772584451523641396),(713,572025877320769606),(717,118210989957172),(718,1121523864993734708),(720,1139547610292166804),(721,1148550411634614491),(724,120960708714548),(725,633902378470275652120437309614),(726,68722496839697),(731,1121523861571182644),(734,72846562295392469364818062),(735,10000318516),(737,990907379896852532),(743,16912982191),(749,12685008949),(751,1112490274037334068),(767,1112492474402766900),(772,1153058409375014964),(774,1148541614467727495),(776,9335174032860353724600),(785,1144039657261817926),(787,105016045436981),(790,9408947487359112798260),(791,126457260597391),(792,8389001241),(794,4612235519709502054470),(798,684630166488514613),(799,125908510998661),(800,125909182669001),(801,846777896962039860),(802,123709756219444),(805,1148541614467260563),(811,15089828488004130512916),(812,1148550411231764633),(813,9408924968812025708745),(815,103366442246196),(816,950360687451996212),(817,74959304463343812181368885),(818,72543961576791229438853144),(819,81372249989221),(820,140204712927447),(821,68725986951193),(825,1153061708313116862),(826,140754200363223),(842,125908846583941),(843,81915763957782),(844,68725987033166),(845,218254266122244),(846,9076816018191838306482),(847,213858904293420),(848,222652312633348),(849,224851335888900),(850,38386973846481628467527721),(851,2140029502325107515398),(852,1787976883573620761),(853,9113736533433304547381),(854,1139528366891671624),(855,140202699579596),(856,572019281996005446),(857,69822209974304),(858,1139534415212519558),(859,8389361723),(860,1040449725516685447),(861,1148555906038005812),(862,3350811),(864,905324690909896839),(866,68726255132717),(868,77380661402831324217827543),(869,8707894637619649519668),(870,8560226112736668975239),(871,8892362087702929637512),(872,216057927548972),(873,1080932088410931287),(874,130300651741237),(875,572025875709927444),(876,222105241501740),(877,14765711508),(878,1026930676136566916),(880,1139533865389334624),(881,314474553005990655443782287404),(882,454889953395154949),(883,4685981958111477964841),(884,1148557009912471781),(885,1153060609002791112),(892,3318087),(894,222657145061452),(896,217709342736460),(906,8449491581455825870908),(913,454900949786730537),(914,140202833862860),(917,1139534414272954502),(918,18135842856281024290144260),(1010,463922444504735766),(1015,1153061708313116883),(1016,1085493419378811016),(1017,9445746396615688159433),(1020,1153060608667254932),(1022,1148539965200285846),(1023,17114521753),(1025,10268893316),(1028,1148557009912430812),(1029,1153060609405583580),(1030,1013411081497002120),(1035,1148557009912299708),(1038,17114325164),(1039,140204713124072),(1040,17114521750),(1042,29140078297108),(1044,1040449724912705683),(1046,391835709717291015),(1048,123709152665801),(1050,122060220735623),(1052,1153058409979388088),(1059,10268876852),(1063,3320765255823988736044),(1064,140754200223928),(1067,101715093651496),(1069,68726255394893),(1070,1108003719927636103),(1073,1148557009912398008),(1075,1153058410315161801),(1077,8523595835),(1079,140204444491960),(1080,140204712927420),(1083,572019281996005438),(1086,119860861976724),(1088,118207768879236),(1090,69827377766453),(1093,328785314934104086),(1095,10268876934),(1096,905307647808536721),(1098,574464933982412659306904363028),(1099,9445818464106941358256),(1100,60480052420678),(1101,135254830145686),(1103,69827377725500),(1105,136901614051380),(1106,136901613223960),(1108,1044961022799585444),(1112,572010484829143110),(1113,508960090515644448),(1119,108307264643142),(1120,67623992074260),(1123,53332622778385),(1126,76171182117838041390874820),(1130,68727664902197),(1133,563012082606768164),(1136,463926291520200745),(1137,131956697178221),(1138,508960090381426720),(1139,9445818464106941382829),(1140,563003283896442905),(1141,135254360244374),(1144,563012079385387040),(1145,53327991832584),(1146,66498852845351173483995206),(1154,122602056712224),(1155,62128917299217),(1157,328801260268757017),(1159,12819243040),(1162,508960089106333764),(1164,88512363921416),(1165,1157565308677881968),(1167,53332622835737),(1174,139103053660364),(1176,16980353230),(1179,1044961022799282309),(1180,1080917243191697440),(1182,1076416942569087049),(1183,62126433763345),(1184,79172420993056),(1185,563000534983155732),(1186,68723033915417),(1188,68725986730009),(1189,121502545084448),(1190,3556974614),(1192,436900845800652817),(1194,62126433837088),(1195,328785314934104084),(1199,572025878663061536),(1200,38387490413869084560539692),(1203,463922444504735782),(1206,76473745654672370307825840),(1207,572019281996062758),(1210,67627347927110),(1215,9445818456959444705440),(1217,9445818456958974943392),(1218,563017031214735420),(1219,828750302635278469),(1220,1112490273768939653),(1223,508946894630821896),(1230,572025879736934494),(1237,69827377856604),(1240,572019281995890736),(1244,77681785940469776760602760),(1246,463926292795432998),(1247,8781650092015966797969),(1249,8892371098750475092104),(1250,139103322128532),(1252,69827377872958),(1253,2064445),(1254,9445881516150925017260),(1255,138551887462461),(1256,22542136057861),(1257,9445881518899099713708),(1258,136904768676024),(1259,1121528813467541688),(1262,77380144857964065217847501),(1265,9445872508401713160340),(1272,9445818456959444811983),(1273,1148550411231920335),(1278,4612194980714644938793),(1279,508960090381426713),(1284,31131979875570177766735876),(1292,387322213545590788),(1293,125908712800453),(1295,69825498669088),(1302,563009333827764284),(1304,981902929958609095),(1307,4685981960860659916841),(1309,139102315454665),(1311,14967038156),(1312,222652782518278),(1314,572019281996062790),(1316,53330475188249),(1317,563012082741321796),(1319,631425591586668718407550746814),(1321,127008492937417),(1322,9408965508355497582782),(1323,69827176046639),(1329,132505782591689),(1332,13429788193594314162225),(1335,1026936177184374916),(1338,59380540940324),(1339,138553499295951),(1341,14610393316863263711264),(1345,9445872508951535780027),(1347,3726683708984293662752),(1349,33853944789819433645621292),(1353,136904097587350),(1356,633902378211985201893505482950),(1357,1824027674583752780),(1359,436900846203641888),(1360,1148554810352271575),(1362,563003284902903825),(1364,8389115936),(1367,1108003719927685321),(1369,436900845800595473),(1370,77078319244940828349309135),(1372,391853301903335431),(1373,1139547611433148600),(1374,140204444623080),(1379,52232104517700),(1387,1076486768202145926),(1388,68725987065881),(1389,1153045213558153369),(1391,828750302635278483),(1393,139103322013844),(1394,9445872513900143747292),(1399,1148554810352271544),(1401,74357424376962982666748038),(1402,9187514494832574906515),(1404,101165338599559),(1405,7932928701997742358663),(1407,828750302635262087),(1408,9335178527112722612397),(1414,684626314707345432),(1416,1842020078028251140),(1419,14765711556),(1420,1153061709319971057),(1423,508946894630887441),(1426,563003285842878496),(1427,9224480049372071608498),(1428,563012082606710825),(1429,14765670533),(1430,53332488618009),(1431,53329870921750),(1432,53327991848980),(1433,9445881516150320775343),(1435,9076883578784056991945),(1439,9445881516150522241214),(1445,125908175888532),(1446,1153061708313141311),(1448,9408979025202968740044),(1449,1108003719927685270),(1452,140204444623049),(1455,14094540948),(1456,1148544913002610895),(1461,140204444549345),(1462,1153061707440586897),(1463,135254830145734),(1464,1108007568553951367),(1465,1080994217999245484),(1466,122060220784775),(1467,136904097587335),(1468,9076838537839242788999),(1470,1121528813937500375),(1471,9335137996365948010660),(1473,1153054010859290831),(1475,139102650998985),(1479,138003609215111),(1481,8389115929),(1485,9445881507354093740240),(1487,4026925073),(1488,125907571474579),(1491,9408852908469007302810),(1493,140754468610253),(1496,1135039063399170237),(1500,62129789599785),(1503,1085493418707771593),(1505,6510067772),(1507,77380661380308926557970608),(1508,968361891083747464),(1509,609136020754357694537387278470),(1513,125908847091913),(1515,1139543212245459092),(1518,16980336836),(1521,1148557009375502556),(1523,140204713124024),(1526,140204713017569),(1528,887310291930628229),(1530,463893304023654407),(1537,10847149439983603220486),(1538,123709689569481),(1541,121504558719036),(1542,8389402718),(1544,8560302670631463428232),(1548,125908511432852),(1552,1139548152262303761),(1555,9408979023553500029150),(1556,572025879535558743),(1559,34155954870289455863111705),(1561,1153045214430617760),(1563,53330340872217),(1564,125908243038405),(1565,139103322169492),(1567,463918595274121235),(1569,495452590638293065),(1576,68725986893841),(1585,38386900045993434027507756),(1587,1139547611097530583),(1590,1139547611097391288),(1591,16712130662),(1592,191870819483724),(1596,508967237542551600),(1601,1783478785128718412),(1603,77380587593335930254500013),(1606,572025879736934462),(1608,1148550411634647206),(1610,1121522215726686392),(1611,9187514498681872695496),(1613,968375085693083795),(1614,896286152419237989),(1615,9445881521099398504638),(1617,139103322169540),(1618,139103322169477),(1619,68723637919792),(1621,53330475089945),(1624,69521499255630490960830505),(1625,69827377856572),(1632,34156176249234388490338350),(1638,572013783632502857),(1640,8523726907),(1642,69822142816288),(1645,222109872152620),(1649,67627347927078),(1656,123616465476733266517180420),(1660,68727664844845),(1663,8389492795),(1664,62129655382033),(1676,9335137994714801275044),(1680,1085497268072390852),(1681,6241632277),(1686,1153061708514443439),(1690,5192928284126082183797983338430668),(1702,69827176136751),(1705,564563529583925776382690467982),(1707,74357830281905344559308966),(1708,123710025187532),(1716,1677901844),(1720,70126184003803232857030790),(1721,1112516666678870180),(1723,1121531562514907305),(1725,62126433706001),(1732,139103322218702),(1735,1085491219885859022),(1736,132506252427473),(1741,62128916963369),(1743,136904834941028),(1744,136904834842696),(1752,1153061708514320556),(1753,77380144848956864553672879),(1760,77380587633869427754893521),(1763,1153058410315260105),(1764,40133852299281),(1766,9335183030162929844424),(1772,1153060607929057440),(1775,140204444623077),(1778,38387121285312482474360838),(1779,1819524072472936480),(1780,1139547611433074913),(1785,1044961022799741061),(1787,69827176570927),(1788,127008962584740),(1793,1819524076029837344),(1797,1139543212782469326),(1798,27112480814),(1806,1035911484024823841),(1808,53331481927712),(1813,990902429678772372)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2739531 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9e3a1815b0eb5 0xbe39d815b0ea1 0x2524026cb0d098d 0x14c00a8027002a) (w 0xf7c1b78475005e 0xef41c183f107ea 0xc3c1b0835b00a6 0x9e22f8535002a)) (q (w 0x2d2c06584e70f21 0xd1c1af847f081a 0x9c211800114ee 0x2e1c061402f8972) (w 0x2252028cbbf061e 0x1443ad807582be 0xc3c60c80cb0072 0xe622f8535002a))) (q (q (w 0xe415780750e9d 0x14d400a830f005e 0x11e4370402f88be 0x1d60bb83068073) (w 0x1d4453b83471bf2 0xe401380150f72 0x13340a84091805e 0xecc1d885d50137)) (q (w 0x2f41b781d1075e 0x834075863d0336 0x35cc27c8b4b0046 0x5418785e90bd6) (w 0x11dc32083f10a6a 0x2cdc1b740a38fe2 0x246426b40c389be 0x32c02983f10136)))) (q (q (q (w 0x345d080bd0176 0x30c1a383b3011e 0x1fc432084770146 0x2d2a051c0270122) (w 0xc3c04080210172 0x1d6c06581e68103 0x20400680a31742 0xc3c01c80910fe2)) (q (w 0xe60178535002a 0x17a43dd86d509f1 0x102c187889b0ffa 0x7440cd40918016) (w 0x11fc03a82308147 0x18f40488075889a 0x1ee460c85350102 0x2c00a875100a2))) (q (q (w 0x24205cc02f0072 0x1eea048cc190176 0x17142e383c30276 0x3401585010aa2) (w 0xd94018844d0122 0x2c02887b90172 0xc3c01780391832 0x4ec3eb402f8a6a)) (q (w 0x171c33a83c30faa 0xd9428085510b8a 0xc3c010802b0d9e 0x1f5a010cc190a6a) (w 0x1ff43ea87b7110a 0x54010863d096e 0x86205800b1832 0xe6005805100e9))))) (q (q (q (q (w 0x185402b81a50335 0x15e118853516b2 0x15c3ac80390fa9 0xc411883650046) (w 0x84226843308fe 0xc3c005833500a2 0xbc0138535002a 0x5418387588043)) (q (w 0x8e01787d502ee 0x1742018c603164d 0xec46b882010146 0x24c40df8a630056) (w 0x8c5ee8bd70ad2 0x1d640138535061e 0x8401787ab002a 0x26c06285d48047))) (q (q (w 0x3431e80bd02ba 0xecc53b83b11696 0x1f542fa83570102 0x22a46b8808f068e) (w 0x1d640118df91a32 0x9c29a8015061e 0x371a011c021005e 0xd240a0868b0d56)) (q (w 0x1732015c535061e 0xac53b85690d0a 0x35c41a383570762 0x9c0108023000a) (w 0x11fa010c535061e 0x17d403b830d0fe2 0x146c5a58bd7065a 0xc3c0108007083e)))) (q (q (q (w 0x3aa010c535002a 0x10842fa840f1be6 0x5418780210832 0xf7c36640218a6a) (w 0x324006402386de 0x5f2013c30f0042 0x155a011c02307d6 0x9a015c3130bea)) (q (w 0x84015830f0046 0x1343a840278a6a 0x1cec0318766805f 0xef401780490073) (w 0x32c320836d002a 0xfd4228845f1696 0x17a45b884df02fa 0x32429a802b001a))) (q (q (w 0xc3c0108419089a 0xa1a024c027081a 0x13c02486cb0b96 0xac006817d008e) (w 0x9c2068b4b0192 0x12618785350042 0xbc089815902a1 0x14c0218041077a)) (q (w 0x190400a804906c2 0x113422f8b4b0196 0xfd4206841908a2 0xac013800d02fa) (w 0xc3c29a80210192 0xbc59680388083 0xfd402088a90322 0x32c22f817d077a)))))) (q (q (q (q (q (w 0x10340068b4b0832 0x32401580270c82 0x14d400a830f0042 0x9e206836e8043) (w 0xae2b681950a01 0xbe3238db30a4d 0x3201cc2cb017d 0x10660c859b01c2)) (q (w 0x1262aa80cd0cad 0x18ec31c85b312e9 0xc9c44c8428809b 0xbe2027c4870b0e) (w 0x1a0c229405188ce 0x1d63418b3e80af 0x118203bc0270835 0xe5c6064081890a))) (q (q (w 0x18e430e84c70d32 0x12040a7408f88d6 0x123449840919566 0x57c0a9409b8926) (w 0x109a051c2c901aa 0x17f419240b9885e 0xfe01f86a68177 0x16ea05ec2bd04e1)) (q (w 0x85c67140c38782 0xbe2062c58509e2 0x1422a40cd83ee 0x4562c889c881f7) (w 0x2daa08eccdb1785 0xe1c6e6413b8a72 0x50623c83b90c9e 0x18942d585db0c9d)))) (q (q (q (w 0x17602e81e48287 0x4d42c7848f073d 0xf601e8a18826b 0x340202ecbf500b9) (w 0x295c359415187a6 0x1bf41b38051012e 0x186c0b68aa50102 0x2060f1876080a3)) (q (w 0xa320a9c1910ec1 0x9a4147415b8bf2 0x56c21d40dd81ba 0x56e07f8125008e) (w 0x1d820b1cd770ec1 0x3e457a407380e6 0x643c540f9800a 0x1e2400a878282cf))) (q (q (w 0x7ac4fe876082db 0x11d420b80228323 0x656414800c8047 0x66e337890f112d) (w 0x102c5c382271461 0x272c20941a5866e 0x86439641b38e96 0xbf401a82f90a2a)) (q (w 0x3541648113021a 0x6fe18c87148377 0x71e0b2815d0ea1 0x7463dd800b0f45) (w 0xd9a0efc0010f09 0x2e6a024cc830092 0x150c3b041e38d06 0x79e340837283cb))))) (q (q (q (q (w 0x325a0f5c4b116e9 0x181436441ef800a 0x45e08c811683ef 0x31a08cc6050689) (w 0x841eb40c782e6 0x83601082a68403 0xfa2109c005149d 0x1425540c18182)) (q (w 0x89e30d8d4c842f 0x4d2017c649005d 0x2c04e4135864e 0xb6206802c813b) (w 0x185c118c29b0ec1 0x9ae2a087608493 0x1d8212ac2550ec1 0x62c3b0425784ae))) (q (q (w 0x9d629d87608317 0x1d82143c5450ec1 0x14943b0428d8a6e 0xa9e29e87608537) (w 0x1d82157c52b0ec1 0x96c3b042bd8a62 0x946128876084b7 0x1d82041c0830ec1)) (q (w 0x2243b04087810e 0x1f603e87608113 0x1d8203dc07b0ec1 0x63c3b0407180e2) (w 0x6a60d48760831f 0x1d820d5c1ab0ec1 0x64c3b0418d831a 0x7560ea87608327)))) (q (q (q (w 0x1d8214bc2970ec1 0x7643b041db83b6 0x7860f0876083b3 0x6c20eec1dd0ec1) (w 0x6dc0ce41b1836e 0x9760db825c833b 0x152a151c1b70545 0x6dc2a44307836e)) (q (w 0xa760db829c861b 0x1aa20dbc1b7053d 0x54c27e429f82d6 0xc9611886148627) (w 0x2241b043278c02 0x6c611481b0865b 0xea114c28d0625 0x33c4394403b94ae))) (q (q (w 0xc8c0c28577080a 0x1ec0574185987e 0x6ea057c08d04aa 0x28606a82c90142) (w 0x169c10b41bb82ba 0x9440f842eb85d6 0x1c105431384ae 0x15ac18a8500800f)) (q (w 0x88637982208417 0x94a061c5870185 0x1a8c38086f30782 0x94e02f80590856) (w 0x1e143c587e50f05 0xd06000875a865f 0xdba1a2c0730019 0x9d4193434788e2))))))) (q (q (q (q (q (q (w 0x154c0028cb0864f 0xd6e143861486af 0x102c05c435d8462 0x32c46088468173) (w 0x24da1afc21f130a 0xd9614d84df0326 0x10e19b804311d5 0x185a1b6c3190a41)) (q (w 0x228c1f2884705da 0xdce0a985b685db 0x38e071818f0525 0x23aa1b9c27506e5) (w 0x9aa1bac601193a 0x319c6368383853a 0xe1e2058af2870b 0x102c579804711d5))) (q (q (w 0xa3a1cac601000a 0x215c004826902a6 0x9c616182708013 0x1f40ea80dd0019) (w 0x9ac30841d580e6 0xe661358aee8587 0x1cb208ac2e50229 0x355a001c003019e)) (q (w 0x27c2067c2af0356 0x9742e941ab893a 0x175a12ec5af190e 0x95e146856d04ae) (w 0xe7e14681530a01 0x181424f860d1795 0xd4409881848757 0xc8c04f855f0132)))) (q (q (q (w 0x147c4ee409989ba 0x4c64738222813f 0xeaa0c2c59906b2 0x102c5b786730762) (w 0x2d7c1a34223893e 0xd662df841b068f 0x984140898306dd 0xeb61408d5884c3)) (q (w 0x135c26984711809 0x3211dc23b0e4a 0x151a1d7c07300fa 0x7860ec81e102a6) (w 0x17c45c78ad70869 0xece30286710ce6 0x2f1a1e1c16b0e95 0x54c1c0836f07c6))) (q (q (w 0x8ba1c0c683051a 0x2a2c01c422f9b12 0x3cc0f443d384e2 0x1362079c27104ee) (w 0x6bc6c743d7980a 0x127c09e85ef030a 0x2a620d7c5a30d06 0x19f411743e18c06)) (q (w 0xc4c2b9422f893e 0x129c22c89cd07c2 0x168c15785990c06 0xa9424a43138d06) (w 0x1a72152c3a10b2e 0x14a409843a184ce 0x1a0c2cc8c9f089e 0x7140d8413187e2))))) (q (q (q (q (w 0x18ac1b741b19922 0x181434180750ce2 0xfdc3a541c5893e 0xfcc39843e18e6a) (w 0x168c04f836e87d3 0x97a04fc5990d06 0x16a4423864702b6 0x1abc0d28b6e82b7)) (q (w 0x28212fc605170e 0x1e1c050c74b02d6 0x9f42fd43eb8ffe 0xaa419081e109b6) (w 0x15441be81c30862 0x160c63c85bb046a 0x110c22f83cf0c16 0x30c543843083c3))) (q (q (w 0x70c3c4855109ba 0x295440e82db1602 0x12040a7805303c2 0x27fc459845f0886) (w 0x1e0c3a583cf0786 0x182c3c687870f16 0x102c30284230caa 0x30e1f586250ffe)) (q (w 0x1e420f0c7ff0e95 0x27fc061827d88d6 0x1e1c3c1878d03c2 0x3b434b84468187) (w 0xc2c302889b08ae 0x12cc16081f706de 0x1a4c3a5878702d6 0x1ffc061860b04be)))) (q (q (q (w 0x7de2a982528187 0x1244246892d09a9 0xb4404742a98c0a 0x54c14681dc811f) (w 0x3431f878883bb 0x1d2c1af864b111e 0xb2c205860d0f1a 0x2dbc1d88c27076a)) (q (w 0xb0620583ab0c0a 0x1e0c4e5804d0699 0x13216dc78d0f16 0x1d5c3aa834d05a2) (w 0x117c3c887ff0e9a 0x16fc28882ff0836 0x309c160840b0c1a 0xeac5b783b1063a))) (q (q (w 0x13620586050186 0xb2c20982ad018d 0x2dbc1d88c270f22 0x30c20583ab0c0a) (w 0x5cc6a940c7809a 0x40400683190e7a 0x2c7c3c880d7055b 0x106c22f851105fe)) (q (w 0xdc415640d78816 0x35c3cd87a11496 0x16fc3c6851105fe 0xe9c1d88c27018e) (w 0x18345b783690c5e 0x181406188210756 0x23d2026c04d0816 0x30a063c31d0b7e)))))) (q (q (q (q (q (w 0x2caa026c04d0016 0x102c1278b611262 0x2863c3804d0142 0x3d2047c165011d) (w 0x18640f48003130a 0x84c11e805900be 0xb8461b81f5029e 0xf3c47482cb02d6)) (q (w 0x19543c687830f22 0x134529874b0816 0x1e1c05087ff0c0a 0x166302822e8007) (w 0x98c107846503ed 0x25140878943015a 0x1d2c3c8819701aa 0x3b4529878d0f06))) (q (q (w 0x18145b7831d1042 0x134205839100b2 0xa92001c7ff0006 0xf3c2e085bb047a) (w 0x1660b589ff1166 0x4b4035818b03e1 0x514054405f81c2 0x16439b406b815e)) (q (w 0x54439d40a19842 0x1e72050c0a10f2e 0x28439f87b504ca 0xfe4103845d00d6) (w 0x9417f8b7306de 0xd942e183170052 0x70c2a8805f001a 0x182c1758b790a4e)))) (q (q (q (w 0x102c30286550846 0xc0268a530a06 0xa6498862503c2 0x40417f85c30019) (w 0x31c218843f158e 0x16422f844306fa 0x195421189ff1166 0x102c5bc80030a06)) (q (w 0x1660b5804d0c0a 0x294c02c808f0f41 0x1660f08787009a 0x1643da808f0fa1) (w 0x95405240298052 0x341ff807b011a 0x53440e81010776 0x10fc2d281030292))) (q (q (w 0x169410b86050676 0x134529840b0052 0x18341c883588053 0x13400180290816) (w 0xa615487908007 0xaa4026c08f0f21 0x88a02cc7870006 0xabc0d7405f8292)) (q (w 0x2c410826100be 0x181400180590d06 0xf3c0b5837a8007 0x18143c687830e96) (w 0x18ac43e40598816 0xbfc48a878c80bf 0x18145b78521063a 0xa400183eb00b2))))) (q (q (q (q (w 0x6943c840298f06 0x102c3028029086a 0x1d2a014c787011e 0x102c30687910d6a) (w 0x65c06d40598052 0x34072863f0f12 0x102c306874b0c96 0xc01480590c66)) (q (w 0xbfc24c810e80b3 0xc02c890b00d2 0x2dbc18e882101da 0xf8416d40598c0a) (w 0x2c1a780670f22 0x144417f890b08be 0xdbc1c88c3b063a 0x16fc20d847116be))) (q (q (w 0x18145b7860d00b2 0x1e0c00180290816 0xe25980290016 0xa6205884716bd) (w 0x1660f280890a9d 0x19e342826b0ce9 0x202405d84a91c15 0x15ec313406b891a)) (q (w 0x205c33c86af0286 0x180400288090176 0x1384060406b80d6 0x2e1c5e9807b86de) (w 0x107c075838716a6 0x1d12046c40b0c7a 0x1e22050c7d3127e 0x2843c6878b06ea)))) (q (q (q (w 0x49c57c81590592 0x37c1d7800d01fe 0x19c04683270462 0x102c36d8b2b00d6) (w 0x117c3c780050c02 0x29614d84fa8143 0x9f2054c4e506b5 0x12c415040a18142)) (q (w 0x2be45987ce815b 0xb2439180ad0f79 0x142688b1705fe 0x3063c780a108be) (w 0x134452280ad0f11 0x3fc475831d162e 0x1b6c06f800d0c02 0x30e22f840b1656))) (q (q (w 0x30c47080ad0f7d 0x1b6c59582ff011a 0x1420584d1162e 0x117c035808b0c02) (w 0x1e3c23580a1063e 0x142c58b406b8182 0x13440568b168117 0x14cc633408d8f86)) (q (w 0x16c46cf8c668187 0x28422f808b011a 0x1ac060878f08d6 0x238405687b080d7) (w 0xc2c03d408b8f66 0x3ac1c38b5317a6 0x1b6c595841f0c7a 0x1804002840b162e)))))))) (q (q (q (q (q (q (q (w 0x22a046c45f00f7 0x1eca045c2ff000a 0xc9c3d8800506ea 0x8c430a826b0f6a) (w 0x1ffc3dd40a18c02 0x2cac440808b0142 0x24c20584d1162e 0x132c1d78afa8117)) (q (w 0x2cac30980df001a 0x180420584d10db6 0x22c04640a18462 0xdba035c06b08be) (w 0x1a2425781ad0356 0x1ae035878e8117 0xfb41b785a30231 0x2360f189f307e2))) (q (q (w 0x1092056c60716f1 0xdba060c497093a 0x30404540c78672 0x108c05140d788f2) (w 0x19e405c40a38e96 0x1e0a06fc1190173 0x2e418340a38146 0x1e1a05cc119103e)) (q (w 0x39630082751bd2 0x1e3c072809d0f0d 0xdfc3c940e58146 0x12cc0f740f58f22) (w 0x4063c7807b14ee 0xf2c1d982cb00c1 0x4041d5849f0d02 0x3d42058791000a)))) (q (q (q (w 0x1863c7806b01ca 0x329423c80c1096d 0x102c3c389c501cb 0x127417b80c08207) (w 0x40c1558790821f 0x4663c780a300d6 0xc1c096c29d0c29 0x1403086010232)) (q (w 0xdfc3c841198f1e 0x43c26884790287 0x2741a141458ea2 0x1d7407d81450ea6) (w 0x1ac08c87570ea2 0x2e204ec78f0146 0x18404e8101000a 0xa7442840a38f1e))) (q (q (w 0x18404e80a30d02 0x56426140618f1e 0x3f45498481024e 0xebc035878d079e) (w 0x1e3c030823101f2 0x223c094409d8f0e 0x13242668b770147 0x8c430086130142)) (q (w 0x1e3c04e80f9075e 0x2d4a04ec78300c2 0x1e2a050c00d01fe 0x1e1c00287930dce) (w 0x1e3c030809d0126 0x1e0c03087ff0f1a 0xa1c347867480c3 0x2760eb87888127))))) (q (q (q (q (w 0x11cc51883a907b9 0xc3c5e98bdd1262 0x1ea05cc40b1476 0x102c3008aaf1262) (w 0x24c3c7806100f7 0x3042049c78f00c2 0x40617f80ff810e 0x24e030800b0125)) (q (w 0x2524143881f0f21 0x1d2c1438b6b0f0e 0x24e3c780610126 0x1e4208cc00b0f75) (w 0x1a3a03dc37f00f6 0x180443385390172 0x1ac03d40b98972 0x1f1203dc78f00c2))) (q (q (w 0x1ec3ae80b909de 0x2e63c780610126 0x18405c807b0231 0x2e612f875a80f7) (w 0x1e4408cc8f10f19 0x5160b5829d17ce 0x2c3da83570f61 0xb2c0e38954829b)) (q (w 0x4ec33c87b50f22 0x4ee0a2860110ce 0x51412f814d0f21 0xa7464a413b8276) (w 0x1d4c59480b8828b 0x1ec09d8757028a 0x1ee3c780610126 0x1ea049c60106b9)))) (q (q (q (w 0x1e2a05cc061002a 0x2e1c3c8413b800a 0x108c1a48793013a 0x4ec136844506de) (w 0x2740058786813b 0x1e3c030807b0172 0x97c3c8409d8f1a 0x51604987891652)) (q (w 0x24c12f83b70fa1 0x2e404e81450f7e 0x1e3c035806100f6 0x76c022808080c3) (w 0x1ee1bf87a0808b 0x3d2040c1430f75 0x2df4040409380ce 0x182033c26b00ce))) (q (q (w 0x1ea040c78f070a 0x1840498081006e 0x1e8a03dc06b0f1e 0x184049807b006e) (w 0x1ee3a5806b0f1e 0x19fc550838310a1 0x1ee3c7806100f6 0x20612683c50f21)) (q (w 0xc4423f834b0019 0x32c28886db16be 0xf14300885d0102 0x19e033840b0972) (w 0x19c300853f0259 0x1e3c030807b00d6 0x1e3c03d853f1542 0x9ac30a406780c2)))))) (q (q (q (q (q (w 0x97203dc6010462 0x194c1c585db014e 0x15bc5d5811b0832 0x143428abb1262) (w 0x250c3c8408196be 0x2d7c06580810592 0xe545a9862f06de 0x1804002840b11d6)) (q (w 0x1ffc22280fd00f6 0x1ec1e280f480f7 0x19c03d853f1542 0x186035878f00c2) (w 0x19e1be837909d5 0x379a035cc7108dd 0x1bf403581650592 0x13740c1823900ce))) (q (q (w 0x1ae26f80a480cf 0xd9c215811f11e5 0x5ac59284871906 0x2062a9803880f7) (w 0x5ac24484bb0225 0x24e4a680ef01aa 0x255a03dc30500f5 0x33341e38367023e)) (q (w 0x13a42448ab9098a 0xb246f2409d82d6 0x16e02d86a0814b 0x68c2f184070301) (w 0x2e60b288e4814f 0x28a07ac12f03e1 0x140b340a395f2 0x1e3403087850f1e)))) (q (q (q (w 0x47e3c387830f26 0x24141e7894b0175 0x47c3c7878d079e 0x2ee3c3878302ca) (w 0x20e04182310145 0x2ec3c682150f21 0x20e0b780828147 0x28e3c380a30f05)) (q (w 0xe3a05dc0610f09 0x47e30785e70bd6 0x1064210840f01d5 0x1e2434d830f001e) (w 0x41402780670e02 0x118c22f80050f16 0xbc407884c108d2 0x3e3c78793165e))) (q (q (w 0x19e3ae80830e89 0x366c48380830e69 0x3c3c785650e96 0x1e3405180bb0aca) (w 0xa74143400f82ca 0x1e4433c860f17ce 0x20e082878f0bfa 0x17f4143881f0151)) (q (w 0x2a46cd878c8153 0x28c007878f0106 0x20e23581d2801f 0xdac1c685f50a25) (w 0x8345a5842106d2 0x18cc18784e70196 0xd6c11881cd050e 0x2a63c785fd08d6))))) (q (q (q (q (w 0xa1c05483250ead 0x4644a4878f0bfa 0x2ec00780a30106 0xeb2007c78702ca) (w 0x2db2051c4d908ee 0x1a040f380a987de 0xb2409c8e0281d7 0x253407880ef02ba)) (q (w 0x46407587928233 0x1e3c1648d7b0e6a 0x1e3400780bb0f06 0x15f4118874a81d7) (w 0xa7408d8dd88233 0x1a1c23c857d05e6 0x4663c787910232 0x20340918073111d))) (q (q (w 0x18540b889891006 0x188c3a582750462 0x4be09d83230caa 0x79c1b880a90e61) (w 0x2e7a054c75d0d02 0x8c443780670496 0x19e09782c90152 0xa041f780a309ad)) (q (w 0x1e440140a382e2 0x42405b40a98252 0x25540b087350146 0xb2425c874b02e2) (w 0x91439a40a38c66 0x4640518066816f 0x3ac3c2800f0f1e 0x19e3c6878300c2)))) (q (q (q (w 0x1e3c34382870745 0x46c20883d68147 0xbcc08f829d0a72 0x28c34384790afa) (w 0x19c3c7800f0f22 0x41425e81788147 0x3ac040878881d7 0x1d2a040c2d501aa)) (q (w 0x2040c887890166 0xa1c16a800f0692 0x1e3405180670f1e 0x2cc100812c8103) (w 0x2ca43c440b38a72 0x3c3c780b30f1a 0x204051863300ce 0x5fc112805c801f))) (q (q (w 0x3bc078807a80bb 0x1ee0b6874a80cf 0x20605d80930f0d 0x35459780f10149) (w 0x2043c180210f12 0x1e1c0b580bb001e 0x20458c87928103 0x2063c7800f0f22)) (q (w 0x24e0b5895f0175 0x3540b580671661 0x17f46e387830176 0x3c3c780930f26) (w 0x19e3c38081181a 0x20630784791015 0x2b942b7813f0155 0x183c2f384790102))))))) (q (q (q (q (q (q (w 0x206007878f04d6 0x13640b98dc90e69 0x126c016409381aa 0x24c20f83ed06de) (w 0xdfc22f841b1706 0x12f43f9402d820a 0xb43c183f11062 0x2043c882cb01aa)) (q (w 0x179c2f58abd0f26 0x3c3c7826b0c1e 0x20c3c3406780ce 0x1a1434587910cfe) (w 0x1e3c05d800f00ce 0x2040b587868103 0x1e3c00780670d16 0xeb44bf836e80cf))) (q (q (w 0x564040c39d0502 0x24e04e878a8107 0x1e4204ec13b0f1d 0xb2051c7870afa) (w 0x1a2c30985e70bd6 0x24c051800f0f0e 0x414033829d000a 0x1e22016c78f0176)) (q (w 0x5ac3c1802100ba 0x19c016809d001e 0x1e1c4eb878280bb 0x19c14e802d00ba) (w 0xb63c7800f020a 0x1e0a01bc03700cd 0xa74016879303fe 0x19c3c7800f006e)))) (q (q (q (w 0x2c44110402d820a 0x176124874a806f 0x1e3c007806784d6 0x1a143c84093805a) (w 0xb3a051c00f0f1e 0x24c051879300c2 0x28e016874a8127 0x259c19780a71161)) (q (w 0xd243c780050592 0xb43c284890646 0x1e4c049809d00c2 0xef445f850080c3) (w 0xc8c12b818d0ada 0x3c33f8066813b 0x19e030802d0f1e 0x2d42053c6dd0019))) (q (q (w 0x2ae33f84910dd6 0x1843c78ddf0f11 0x2ac3c840b3801e 0x3c1a480b30216) (w 0x186033878f00c2 0x1e3c1358abd0125 0xa7430b4067801e 0x1d343ad853f0d0a)) (q (w 0x24e3c7800f005a 0x32c44780330149 0xcfc40187351122 0xfec2f582e702ca) (w 0x24c3c9878300f6 0x1e3c007806100ce 0x1ea049c791005a 0x18404982cb01b6))))) (q (q (q (q (w 0x1e0a016c067005a 0x1e3c007802d16b2 0x5c4040402d80c2 0x1e3c00780a30d16) (w 0x1e2a007c02d0f0e 0xd5443b402d8c0e 0xb946fb83c10792 0xfc2834061818a)) (q (w 0x94c1a8403f8a0a 0x8f42da803e80cf 0x156c2f080f3194e 0x1ac3c4409384ee) (w 0x154c0bb806b8f16 0xb2c01c827b0aa2 0xde08380368147 0x2584427821d1391))) (q (q (w 0x4d466685930dae 0xfa052c2710646 0x6ec3a5406180c2 0x5a41e880908157) (w 0x2ce00187928123 0xf41a740bb8f0a 0x1584659403d8222 0x19404840c585a6)) (q (w 0x128423c808a8123 0x3560ef87908117 0x2fe16981fb017d 0x287c54d8a9f0df9) (w 0xb1400640db9c42 0x36e0b280da81d7 0x4a079c2c9023a 0x348a009c61b18c6)))) (q (q (q (w 0x227c05286fd19b6 0xc8c09a8593199a 0x4cc05241078596 0xb8c1be8012814b) (w 0x1574659889f044e 0x10b40d8822c8027 0xd408941098d06 0x2c3ce4035821a)) (q (w 0x4665a989308217 0xfc601858f0655 0x1b4436386d90df2 0xd4077805a807f) (w 0x74201ac10d0226 0x2c3c2405b8006 0xe405e8092821b 0x2ad42a640938596))) (q (q (w 0x2f60f280210cb6 0x3205fc0bf07a5 0x28c425881eb08b6 0x107423a89310622) (w 0xe208dc40b0db6 0xb2c2a9821f0196 0x4765c3811a8073 0x47e3c3847b0f59)) (q (w 0x2aa096c1850279 0x1e1c3c2878b0506 0xf8c251812c825f 0xcc4036836e825b) (w 0x2241f889c300b2 0x31400940898156 0xb2c04487890f06 0x43c8812f0f0e)))))) (q (q (q (q (q (w 0x2263c6800f025e 0x16c416588e31965 0x3c09780010f22 0x5640cd40898112) (w 0xdbc1f6839d030a 0x1a0c3018599156a 0x1e3415787930b46 0x4bc3c380890002)) (q (w 0xe43c44089801e 0xe6007842301aa 0x1da044c12f0112 0x2fc06c83150196) (w 0xdf40b888031a42 0xb8417288d50aa2 0xb2c44f821b08be 0x138c21180d50c36))) (q (q (w 0x1e1c2d8800f0156 0x1de0448365025e 0x5c41408c330a25 0x227c659845f0aa2) (w 0x2ac21180d50596 0x3c30580010d1a 0x137c14d80770caa 0x1de09787870112)) (q (w 0x27e341812d013d 0x250205fc29b0f26 0x366055815902ea 0x198c029898f0e69) (w 0x2ac007860b0242 0x233417f80d91006 0xb2c05180cb079a 0x138c06a816d0f1a)))) (q (q (q (w 0xd9400084df0536 0x1e1c03b80bf001e 0x2ac09784230112 0xc440ca40778f16) (w 0xaf419a82c7065a 0x198a044c0ab0f0a 0x231c051c73502de 0x1e0c07e84390902)) (q (w 0x181c20586b9111e 0x3c055860b0f0a 0x22628180770112 0x1dc05fc08f01a9) (w 0x224211800f0a06 0x2fe21180be8113 0x31e07e826d018d 0x1da06cc193037d))) (q (q (w 0x15c3c6412d811e 0xb2c1af80ab0f26 0x364401412f8156 0x24c39a80cb0cc6) (w 0x182c02b878d06e2 0x1e4c05582cb001e 0x4bc055878902e2 0x354096808f0f0e)) (q (w 0x3664428093801e 0x32cc08380a503f9 0x36403b82cb0f06 0x1de00780d50126) (w 0x21ac06286e3113d 0x30a43c5816d0596 0x29604480ab0912 0x117c0b8806d0369))))) (q (q (q (q (w 0x1e3444f805907e2 0x2943c380390596 0x1dc00a83490126 0x35400740398156) (w 0x2cc01cc7850072 0x32c0514059801e 0x182c05588250482 0xcc01f406d801e)) (q (w 0x28ec08d84dd111e 0x1b4079878302da 0x2f0c17e82e505c6 0x1e4407e82c902ca) (w 0x224211808f0f16 0x16401c840b0156 0xef445f8b168067 0xa540b8819f063a))) (q (q (w 0x43422f803f8f06 0x2ac1658787113e 0xfa036c0390846 0x1e443c38479021a) (w 0x108c055803300da 0x5b2019c0590072 0x2ac164827b02fe 0x49406583490066)) (q (w 0xcc007860b036e 0xe605580fd0156 0xcc16482b70e69 0x1e1c0558039010a) (w 0x5940e080f28073 0x2ec01c80330f06 0xe63c3800f0846 0x223a01fc1550065)))) (q (q (q (w 0x6dc4068123008e 0x5c407e82950c16 0x3c01980ab0072 0xe6047800f01aa) (w 0x2be444780a90cc5 0x1e1c01f873502ea 0x182c05581b70072 0x1f12007c00f0066)) (q (w 0x2712019c7a3002a 0x26f201ccae31872 0x1a0c69a403f8342 0x215c2968b7e808f) (w 0x1660078153051a 0x36c036ce0d0d49 0x131c1e38cd5143e 0xe4c22f816502da))) (q (q (w 0x3c3c885a91262 0x164001879300ef 0x3c3c8884709c6 0x242ef80a080b3) (w 0x54423815310ae 0x26007836d0816 0x1e442c080590f0d 0x2e43e94059801e)) (q (w 0x16a422f80770066 0x1643c3800f0006 0x24c4004858109c6 0x2600787910b52) (w 0x159c451860102b5 0x1e44004878f001e 0x149c25a89308013 0xce33d823317c6))))))))) (q (q (q (q (q (q (q (q (w 0x1a5429782b30071 0x16600480d48073 0x1de3c7800f06e5 0x226007868505d9) (w 0x1f3a049c0150f1e 0x122400a879f003e 0x59c3c6401f8126 0x24c00f800502da)) (q (w 0xcc3eb401f89c6 0x3c00f80150112 0xb3415f81c88067 0x16240b282fd098e) (w 0xf3c1238c790b0e 0x1f3c00a879f00ee 0x169401340778066 0x20740f882170c5a))) (q (q (w 0x149c0e18b010aea 0x12e4057848105d6 0x3c30184df0c4a 0x1dc3e481651296) (w 0x1e7c3e787d7079e 0x1e14019801f002a 0x228c5f38792802b 0x3c3c2801f002a)) (q (w 0x1e1c23c8038802b 0x1640078847002a 0xe82004c7910012 0x8a450d81f1001e) (w 0x137c16e8017019e 0x35200ac00f0c0e 0x6c01b40178846 0x6244ab83230222)))) (q (q (q (w 0x35cc42e401b80d2 0x102c1878041054e 0x1d2a00fc00f02a6 0x105c14840338012) (w 0x77201bc00f0ca2 0x3c12881a900e2 0x4ac008803c8073 0xd9c38086bd0856)) (q (w 0x29241718e21143e 0xe400680b1038e 0x1e1c04887350456 0x149c3c1878b0176) (w 0xbfc18c80370576 0x17a42f785f709b6 0xa3400a8b7f073e 0x54c00080d70ad2))) (q (q (w 0x46007801f0816 0x8f406d8e0d1c05 0xf3c1e184c509ee 0x11040ab40378f1a) (w 0xd3450d8ac70792 0xb418e833d0d62 0x3407682c5086e 0x30417f83151ad2)) (q (w 0x11e465180cb01c2 0xdc3c38c3b194a 0x1e3400080bb0816 0x443c18039801e) (w 0xcc3c88009003e 0x7ac498401181aa 0x1e0c0078bd30082 0x336c524401f8f22))))) (q (q (q (q (w 0x335406d81c11c1a 0x4400f803302d6 0x1e1a008c0030f26 0x463c8801101ae) (w 0x7c01980090071 0x4606a80110f22 0x7e007829702c5 0xcdc29c804306c1)) (q (w 0x3c300830f0082 0xf6300801e8073 0x1e3a020c0e90c7d 0x37a021c011007a) (w 0x1d5202cc039000a 0x30ea038c0050dce 0x1d74038875101ca 0x1d34061875700b2))) (q (q (w 0x4400487590072 0x1e3a02cc0430f22 0xe43c140118022 0x3b408c86da80e3) (w 0x1a4089888b0196 0x102c300816b00e2 0x1e4402c80110206 0xa7c53d40438086)) (q (w 0xa1427940598912 0x1c600785a10afa 0x1de24482890f19 0x24600782d91505) (w 0x1cd41de80950bad 0x1e1c2448951098a 0x14cc0e387830122 0x1c42b480210d0a)))) (q (q (q (w 0x13d41de891e8123 0x12240078783061e 0x1c43c384e31b42 0xf3c70e84c48127) (w 0x1424480770f8e 0x2404880930f0e 0x1c402187850066 0x1e4a004c7910022)) (q (w 0x207c3c940778dd2 0x1e4a048c7830a72 0x3c14b827510c6 0x24c617878c8127) (w 0xcc004809100ee 0x4402187850f22 0x443c880710f0e 0x2600880050f16))) (q (q (w 0x1cc0ec804b0249 0xb7c18c8203001a 0xa3c06e851d04ce 0x211c42b82930cc2) (w 0x3c0a980090c66 0x190460284f48023 0xce007830f054e 0x102021c10b0f51)) (q (w 0x11b44d54041801e 0x443a5404b8ab2 0x1c64e58c0a8023 0x18cc3a580bb0a2e) (w 0x102c0048073801e 0x23c3c340778f0a 0x1e2a049c0090123 0x18641a783230062)))))) (q (q (q (q (q (w 0x227c31c82ff0f26 0x117c20782690192 0x1bc03c852f001a 0xc6007800900a6) (w 0x4844018199037d 0x91439a81750062 0x1ec42380931396 0x2431984e30e96)) (q (w 0x4600780770022 0x32cc23681fd1515 0x272c018c4bf113e 0x543c5811502ba) (w 0x1e1431984e30f1a 0x134a00ac0bb0012 0x227c22f84a102e6 0x18cc0d9868d1396))) (q (q (w 0x16c4029c655020a 0x440498785002a 0xc200ac0bb0012 0x18c40ae89cb14ae) (w 0x138c2d8861b0c66 0x119416b40318012 0x272c11e84bf113e 0x12c319863102ba)) (q (w 0x24018878d074a 0x11c407a8ba68097 0x36c41c08b33004e 0x2e4c11a82e1094e) (w 0x54c10580090c62 0xa3404f878b013a 0x1e0c02587930d06 0x19a037c00f0066)))) (q (q (q (w 0x33fc31a84650b72 0x30fc0f4861f0d6e 0x8f41218b930646 0x33fc0f440678c62) (w 0x8f4033806b0aa2 0x1e343188b930486 0x54c271804b00de 0x3c01987830012)) (q (w 0x560498011002a 0x227c659846d1515 0x272c11f8237097e 0x16c4319863102ba) (w 0x14c05d800909c6 0x4400480bb0f0a 0x1e32019c0150126 0x1e0c010804b8a1a))) (q (q (w 0x57400d40538012 0xc43c981090f16 0x14c1a4842309c6 0x4400a80930096) (w 0x463c780090066 0x5600788a513a9 0x3c3ae868f07c9 0x343578b768037)) (q (w 0xc600780f90052 0x5600885330029 0x3e401480eb0d1d 0x195400a874b07ca) (w 0x102c02080090c66 0x3c00880390c02 0x377c2ce875c802b 0x1d5a019c00f0a66))))) (q (q (q (q (w 0x6c018875104fe 0x180402080090c66 0x54019803d0072 0xc2400640158022) (w 0x6e07d810f16ee 0x1043008039002a 0x6f200ac0110f0a 0x44c07680cb0672)) (q (w 0x1e1c1e180691116 0x102c08286330f06 0x4401e80390c02 0xe4300801b0012) (w 0x11200dc0110082 0xc542e78bb10b92 0x185c2f48d7309f6 0xa5c13a801f0516))) (q (q (w 0x14004863302a6 0x1e1200fc00f0022 0x175a00ac0150036 0xac12c82ff06a6) (w 0x1e4a00dc00f0ada 0x1e1a015c0111bbe 0x2401583bf0532 0xae0078011114a)) (q (w 0x138c03d82150011 0xae00a802b0f1a 0x48c09481171005 0x211c015878702e2) (w 0x3c008874b114a 0xbe40dc8cda8057 0x164437e8367012e 0x30a42458b25060a)))) (q (q (q (w 0x2da018c61b02d6 0x1a2c019c08102e6 0x143c580310f0e 0x34b400d89d28063) (w 0x303412284810e6a 0x17f413c867f0f0e 0x1e0c03480310f26 0x5400480210a66)) (q (w 0x12c0158011003e 0x26004801f0056 0x388450f8cd500d9 0xa42008c16501b6) (w 0x3c1494015801e 0x7e00780e08037 0x3a2010c00f0509 0x3c0c3402b801e))) (q (q (w 0xe600782668063 0x211a01ec00f0a2d 0x3c28c4041801e 0x12e00788a4808b) (w 0x149a029c00f0a41 0x3c35d4067801e 0x1b6007837680d7 0x7b2037c00f0aad)) (q (w 0x3c2b34077801e 0x1ee007858c80f3 0x166a049c00f05dd 0x3c2d44095801e) (w 0x27600785b6812f 0x17fa04fc00f07b1 0x3c30440a1801e 0x296007859c8147))))))) (q (q (q (q (q (q (w 0x197a054c00f0c85 0x3c08b40ab801e 0x2c600780e6815f 0x1912059c00f0b01) (w 0x3c1f240b7801e 0x306007826e8173 0x3da061c00f1145 0x3c21e40c5801e)) (q (w 0xbe007802e8193 0x215a06bc00f052d 0x3c0c740d9801e 0x37e00781d481bb) (w 0xa2070c00f01c5 0x17f4060400f801e 0x200c56f800c8053 0x213a03fc6c100fe))) (q (q (w 0x19603285ad0736 0x3061e0858b1771 0x25604a88350019 0x29bc06385ed00f5) (w 0x14c00780fd17e2 0x1ee004840b0082 0x24c43c183930021 0x36404b8041023a)) (q (w 0x1cc3c8401180f6 0x102c3a58011018f 0x252008c7850f1e 0x4745c3801f147e) (w 0x336a071c04d012b 0xec17d82e50af2 0x12fc67c844900a2 0xc2028c61b060a)))) (q (q (q (w 0x176427584ed0606 0x3345348e0d14ae 0x5ac7108cab05f2 0xae2066c71b0d86) (w 0x7c401c8629056a 0x1e2c01680cf00ce 0x30dc0fc84db09ba 0xb9466d8e0d03e6)) (q (w 0x1e4406d80cd05c2 0x1e34071878300a2 0x102c0b580770f12 0x1e1c3c280110012) (w 0x7c015800c8023 0x1e0c04a80c6803f 0x5645e4402d8816 0xf3c18d84c7004a))) (q (q (w 0x3c22f802d0692 0x1d2c020809700a6 0x1e0a007c0090022 0x3c082803701c6) (w 0x1e143c780110b62 0x37400d400f8f0e 0x46055800d0056 0x3c13580d713a9)) (q (w 0x35c42840258f0a 0x1954012868f0f0a 0x243c44025801e 0x18041ad87828057) (w 0x42016c0d70f0a 0x21445bb84d10c8e 0x24e4016401181ae 0x35c30082c302ca))))) (q (q (q (q (w 0x3c3c280110902 0x1ea008c787004a 0x1dc3a5800f0186 0x1e143c380090022) (w 0x36199800c801f 0x3c008c0170f1d 0xf2012c00f0532 0x28c2f580a10c8e)) (q (w 0x172016c35b050e 0x1e343c8826b0d0a 0x96c49e896c806f 0x131455983bd0e6a) (w 0x31bc41c87890f06 0x1e44161868502d6 0x3c06b848904d6 0x9401b878d0012))) (q (q (w 0xe614c800e806f 0x15c40ce4037806e 0x1460e484c0807b 0x193a029c16b0381) (w 0x1d32011c0210046 0x1e3202ec79d0112 0x19e3a580c30802 0x19c3a580890f19)) (q (w 0x52033c0250f22 0xf7c017864d007a 0x24037841b1262 0x54011801e802b) (w 0x10042f385eb0bda 0x14fc3c8868507f6 0x1643c140158f1a 0x3c033801502d6)))) (q (q (q (w 0x185200ac025006e 0x672011c0c30142 0x8c2f5820900de 0x1040618615013a) (w 0xe400a40238012 0x8e29f8022802b 0x1e3a017c3410eb1 0x1b4c3e7403781aa)) (q (w 0xf62fc8a6e8073 0xb602080d70059 0x1e0a02cc0870895 0x140b3874b005a) (w 0xf540628734805b 0x1043c582471362 0xb4025874b000a 0x164262402d8f22))) (q (q (w 0x241c3c182870e6a 0xac522831d0032 0xb40b5813b0912 0x660078015004a) (w 0xb8c244805300a1 0x13c12382fb05ca 0xb4002878b02d6 0x9400a800f0032)) (q (w 0x12244ce878a8033 0x540128019000a 0x2c007c787001e 0x4a403e8802802b) (w 0x9ac30b40198246 0x2cc3ab402581ae 0x47c3a7402d8f52 0x146059874a809f)))))) (q (q (q (q (q (w 0x12e43c8802d009e 0x1e142058072805b 0xb6007802d009f 0x326c09389870689) (w 0x3c06c817101fa 0x3c064878e80a7 0x294005830680b3 0x3c02c87cf000a)) (q (w 0x1e143a5800900a6 0x22c3c8402d805a 0x11940324053801e 0x89c25f803b08da) (w 0x272c0ae8631113e 0x186c67c86330f06 0xb402980150056 0x89c25f830080b3))) (q (q (w 0xe6c4e5815d113e 0x33e4319878300d2 0x54016802b0c36 0x1caa00ac05300b2) (w 0x543c2402d803e 0xd1c59540158f1a 0x2b420a8391003e 0x92029c40b0942)) (q (w 0x26e404b40258d16 0x1d2a02cc0df0082 0x10400c406581b2 0x194007801982e2) (w 0x3c402a40658e96 0x336c01d80351482 0x2e4c0ae863105c6 0xac00a861b19f2)))) (q (q (q (w 0xd60328015002e 0x1e3a01dc0170029 0x1c47154035806a 0x3c0b880410c66) (w 0x10841ed88be80ab 0x11b42328323026a 0x91444f801308be 0x10402a87831396)) (q (w 0x18cc00784b90546 0xac00a861b19f2 0x29a009c0350076 0x2bfc03f8123015e) (w 0x2402081710252 0x4c032c74b00ab 0x27440e74013801e 0x540ae882d05a2))) (q (q (w 0x1e3c01a803b0026 0x5600780250027 0x271423c80210c9d 0x272c60587f2804b) (w 0x17ac41880250f22 0x275c1f88dc70bce 0x9600780130d16 0x106c2b784a5004d)) (q (w 0x364401084cf0ff2 0x15f423c86eb0282 0x1e42013c0090d16 0x1a2c01280270066) (w 0x1e3400a800f0026 0x5606180548027 0x1e12012c10d001d 0x9e007879100a2))))) (q (q (q (q (w 0x9e013804f0f1d 0x294012830700b1 0x4c2d880c300f2 0x3c0138785000a) (w 0x182013c74b0012 0x161426e83e719a2 0xce009800f0972 0x32c00f83631ad1)) (q (w 0x1e2c0078c3b0816 0x1e4401287830066 0xbea00fc0270056 0x1792019c24702ba) (w 0x33042048621016a 0x4c26e8a371412 0xd4029878a806b 0x5ec01982e505c6))) (q (q (w 0x1e0c03480c10396 0x91c3c486e5004a 0x9c009800f003e 0xe24009401f8012) (w 0x1e1400f8009004b 0x1a7c35f8030803f 0x5c00f401d803a 0x1e3a00bc009004a)) (q (w 0x1e3a012c01701ae 0x3c01280278afa 0x5c3c74025802e 0x29141948c8c8063) (w 0x143c5896f040a 0x4c01287910062 0x19200fc02b003e 0x9600780310096)))) (q (q (q (w 0xc61dc830b01a1 0x1a1c01084110282 0x4c2d882a305e6 0x9c004800f08f2) (w 0x41400f800f002e 0xac43c8400f804a 0x3e009802b001e 0x4e3a780030eb9)) (q (w 0x1e143e7809b0fad 0x3c0094017801e 0x7e00780ba8027 0x36405480e10079) (w 0x12b404f40258012 0x1b46d8893106de 0x7a013c4910cf6 0x1e3a019c78f0022))) (q (q (w 0x643c34035803e 0x1d2c00cc0d9011e 0x2643c1403b8066 0x129c4c288e3017a) (w 0x7e40f4861f19fe 0x5743188b9305d2 0x1e4c04787871396 0xcc31984dd0076)) (q (w 0x2400780350056 0xee0078792806b 0xdc417f80ff0e61 0x1e1c18987570cca) (w 0xd43aa82bd011e 0x24000879105a2 0x7c00087910032 0x96c2e840198076)))))))) (q (q (q (q (q (q (w 0xef42a882af0b32 0x131c31d87350f1a 0x11ac0b28c51026e 0xf6004878905a2) (w 0xabc6c88211193d 0x9410f878d0d06 0x1ac01e8787016e 0x1d2c3c180d90082)) (q (w 0x6416887890f16 0xd400f80010f22 0x28b200cc0090076 0x404516401d803a) (w 0xb8409888e30366 0x57404782f90f0e 0x1e2c01b82bd1396 0xc08280350f12))) (q (q (w 0x6401d801f0002 0x225c02340258012 0x166434185a31b22 0x72023c009055e) (w 0x1e3447188db19fe 0x8d43628219008e 0x18c41688aa90f0e 0xdc3c1815d007a)) (q (w 0x401287890f16 0xec0018019003e 0x663c78009006a 0x35c01d8be70f21) (w 0x4dc3c6401d8032 0x35c01d83990f12 0x76004801d0032 0xec00e886f0f0d)))) (q (q (q (w 0x6a00cc01901ae 0x87c53a82bb02ee 0x2543d7401b8aa6 0x6401187d70002) (w 0x1e8c3e9804d001e 0x76007875d0f76 0x5e2118003002d 0xe2011c0270f51)) (q (w 0x1e4400b8023004e 0x2e43ab4017803a 0x17f448d805d07f6 0x24400e80170f22) (w 0x5c32c8042802f 0x200c1868006803b 0x1cfc042889104e6 0x43c88659048a))) (q (q (w 0x104058836f003a 0xc3058017016e 0x1e00480190076 0x5c00380570f39) (w 0x19643e740078076 0x5c00387830052 0x9141f440078076 0xbc341801d8032)) (q (w 0x1d5c5ac800b0e9e 0x5c01d80070e9a 0xe5c2418048800f 0x57c3358ad910b6) (w 0x182c03b8789006e 0x6401d8003000e 0x1e3a003c7870012 0x1c3c6803b16b2))))) (q (q (q (q (w 0x1bc00640078f06 0x51c3f785bd0126 0x1d42cf81490296 0x8ec253865b0a9a) (w 0x1e34003803b0d06 0x9c02640078f06 0x363c6803b0f0e 0x98423b81490389)) (q (w 0x1d2a00bc821011a 0x8e006803b00ae 0x1e2c2cc8b4d1725 0x1e143c480d50132) (w 0x2400786830006 0x1e143418016804b 0x1fbc1c9805e802f 0xfc2c185950cda))) (q (q (w 0x1c8400c800f1886 0x129c03185550196 0x2040b987350032 0x20c3c5811101de) (w 0x1e243c780050bfa 0x1a0c0348025002e 0x8c00380090032 0x183a003c00d0076)) (q (w 0x142fe8681060e 0x1e32006c0190012 0x2fc00f4007800e 0x6c3c840178f0e) (w 0x1040028be70f16 0x1e243a5878f0096 0xec00380170012 0xdbc3468ada802f)))) (q (q (q (w 0x1ebc05b80b10002 0x1c2d887a30eba 0x5c25c805b0c16 0x2dcc0be401b801e) (w 0xb431280451b82 0x2433e847917da 0x1e244e5821e803f 0x140c186801f0082)) (q (w 0x6400485b10c16 0xc3400f87910e96 0x6430585b10a06 0x273c10f401f8012) (w 0x1d3435680410f22 0x16c00380238f32 0x3c00480170972 0x5c003801b003e))) (q (q (w 0x278c0208012803f 0x6004867d0002 0x16941b889bf0e79 0x4e00487bd0662) (w 0x4c012c9cb06bd 0x2dc058836f0946 0x16c400087910e96 0x6c00f8017000e)) (q (w 0x12e4003805b0046 0x6004800f002e 0x3c3ae80150fad 0x842be802e8027) (w 0x19f443889e30082 0x1f0200ac0090f22 0x2402080290cce 0x1d64340801c8037)))))) (q (q (q (w 0x1e1400980150036 0x5c00087830016 0x1ee2000c0070b62 0x1dc3cb87a504be) (w 0x34a009c0190012 0x6433c85fd048e 0x205c01082f4802b 0x19e45f380151262)) (q (w 0x4c3c88423006e 0x1c2d880010076 0x143400040138f0e 0x4e00c80070026) (w 0xc2005c00b006d 0x1a1c17981a70042 0x2c3c884790afa 0x1c3c180090b62))) (q (q (w 0x1434003400b8026 0x600580010032 0x14183881f0075 0x1c2d887910066) (w 0x6400480010692 0x143400c40058122 0x1e4402880368013 0x18cc012874a8017)) (q (w 0x14003802b0016 0xe00180d48017 0xc3ea86690f55 0x2c00480110076) (w 0x1e4a001c005000e 0x14001800f001a 0x1c2d880010692 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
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
  intro h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h122 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u14 := (R (R (R Z3945 u27 27) u78 78) u91 91)
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739531 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1103 85),Z2063,(R u121 Z3028 121)⟩,⟨Z183,Z1320,Z2382,Z3296⟩,⟨(R u79 Z551 79),Z1724,(R Z2593 u122 122),Z3665⟩,⟨Z899,(R u101 Z1932 101),(R Z2804 u117 117),Z4049⟩⟩,⟨⟨(R u65 Z63 65),(R u21 Z1144 21),(R (R (R u106 Z2169 106) u108 108) u122 122),(R u57 Z3117 57)⟩,⟨Z372,(R (R Z1443 u91 91) u96 96),(R u79 Z2415 79),Z3325⟩,⟨(R Z613 u108 108),Z1771,Z2675,Z3821⟩,⟨Z943,(R u37 Z1972 37),Z2841,Z4112⟩⟩,⟨⟨(R u65 Z115 65),(R u32 Z1196 32),Z2276,Z3193⟩,⟨(R u65 Z441 65),(R u32 Z1504 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3491⟩,⟨(R (R u14 Z695 14) u142 142),Z1811,Z2691,Z3915⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2017,(R (R (R Z2885 u52 52) u64 64) u184 184),Z4145⟩⟩,⟨⟨Z157,(R u57 Z1242 57),Z2332,Z3239⟩,⟨(R u106 Z495 106),Z1553,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3551⟩,⟨(R u32 (R u14 Z791 14) 32),(R Z1868 u108 108),Z2771,(R (R Z4018 u27 27) u91 91)⟩,⟨Z1040,Z2044,(R u57 Z2927 57),Z1040⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u85 Z1107 85),(R u57 Z2083 57),(R Z3050 u91 91)⟩,⟨Z187,Z1331,Z2388,Z3304⟩,⟨Z576,(R (R Z1737 u33 33) u42 42),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3689⟩,⟨(R Z906 u17 17),(R u101 Z1937 101),Z2813,(R (R Z4057 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z68 65),(R u85 Z1166 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z3138 121)⟩,⟨Z402,(R u21 Z1458 21),Z2420,Z3352⟩,⟨(R Z617 u108 108),Z1785,Z2679,Z3825⟩,⟨Z968,(R u101 Z1986 101),Z2851,Z4129⟩⟩,⟨⟨(R u65 Z127 65),Z1201,(R u37 Z2290 37),Z3204⟩,⟨Z455,(R u32 (R u14 Z1512 14) 32),Z2464,Z3501⟩,⟨(R u79 Z756 79),Z1818,Z2695,Z3923⟩,⟨Z1017,Z2023,Z2900,Z4151⟩⟩,⟨⟨Z161,(R u121 Z1271 121),(R u14 Z2344 14),Z3246⟩,⟨(R u106 Z505 106),(R u79 Z1595 79),Z2560,Z3612⟩,⟨Z795,(R u101 Z1889 101),Z2790,Z4026⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2048,(R u121 Z2936 121),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u85 Z1111 85),(R u121 Z2102 121),(R Z3100 u122 122)⟩,⟨(R u79 Z331 79),(R Z1339 u122 122),(R Z2404 u15 15),(R Z3315 u96 96)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u106 Z1753 106),Z2639,Z3752⟩,⟨Z924,(R u101 Z1941 101),Z2824,(R (R Z4063 u27 27) u91 91)⟩⟩,⟨⟨Z87,(R u85 Z1171 85),Z2207,(R Z3155 u117 117)⟩,⟨Z406,(R u85 Z1481 85),(R u79 Z2426 79),Z3420⟩,⟨(R (R Z669 u69 69) u78 78),Z1797,Z2683,Z3895⟩,⟨(R (R Z983 u81 81) u91 91),(R u101 Z1996 101),Z2859,Z4133⟩⟩,⟨⟨Z139,Z1215,(R u101 Z2311 101),(R Z3209 u122 122)⟩,⟨(R u14 Z465 14),(R u32 (R u14 Z1516 14) 32),(R Z2483 u108 108),Z3517⟩,⟨(R u79 Z772 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2753,Z3931⟩,⟨Z1027,Z2029,Z2908,Z4163⟩⟩,⟨⟨Z173,Z1293,(R u106 Z2356 106),Z3260⟩,⟨Z521,(R u32 Z1609 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3635⟩,⟨(R u79 Z810 79),(R u37 Z1906 37),Z2794,Z4032⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2054,(R u121 Z2940 121),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1131 21),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3105⟩,⟨(R u79 Z344 79),Z1436,Z2411,Z3319⟩,⟨Z599,(R u106 Z1758 106),Z2644,Z3811⟩,⟨Z929,(R u37 Z1961 37),Z2837,Z4106⟩⟩,⟨⟨(R u1 Z92 1),Z1189,(R Z2219 u108 108),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z420 1),Z1496,Z2435,Z3430⟩,⟨(R u14 Z690 14),Z1801,Z2687,Z3908⟩,⟨Z990,(R u101 Z2000 101),Z2875,Z4139⟩⟩,⟨⟨Z150,Z1224,(R u101 Z2320 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z476 14),Z1533,(R Z2487 u108 108),Z3524⟩,⟨Z777,Z1860,Z2767,Z3937⟩,⟨Z1036,Z2034,(R u57 Z2923 57),Z4167⟩⟩,⟨⟨Z178,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2367 106),Z3291⟩,⟨Z542,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R Z2588 u122 122),Z3649⟩,⟨Z894,(R u37 Z1910 37),Z2798,Z4042⟩,⟨(R u21 Z1080 21),Z2058,(R u121 Z2944 121),(R u21 Z1080 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1104 85),Z2064,(R u121 Z3036 121)⟩,⟨Z184,Z1325,Z2383,Z3298⟩,⟨(R u79 Z556 79),Z1728,Z2594,Z3666⟩,⟨Z901,(R u101 Z1933 101),Z2806,(R (R Z4053 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1156 85),Z2170,(R u57 Z3118 57)⟩,⟨Z399,(R (R Z1445 u91 91) u96 96),Z2416,Z3327⟩,⟨(R Z614 u108 108),Z1773,Z2676,Z3822⟩,⟨Z946,(R u37 Z1974 37),Z2842,Z4113⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1197 32),(R u37 Z2278 37),Z3198⟩,⟨(R u65 Z446 65),Z1507,(R (R Z2459 u64 64) u176 176),Z3495⟩,⟨(R (R u14 Z696 14) u142 142),(R Z1813 u97 97),Z2692,Z3916⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2019,Z2887,Z4146⟩⟩,⟨⟨Z158,(R u57 Z1245 57),(R u14 Z2333 14),Z3240⟩,⟨Z499,(R u32 Z1557 32),Z2541,Z3557⟩,⟨(R u14 Z792 14),(R Z1869 u108 108),(R Z2776 u53 53),Z4022⟩,⟨Z1041,Z2045,(R u57 Z2928 57),Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1108 85),(R u121 (R u106 Z2093 106) 121),Z3052⟩,⟨(R Z270 u5 5),(R Z1336 u122 122),Z2390,Z3307⟩,⟨(R (R Z586 u28 28) u140 140),(R u106 Z1749 106),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3690⟩,⟨Z920,(R u101 Z1938 101),Z2814,(R (R Z4058 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1167 85),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z3143 121)⟩,⟨Z403,(R u21 Z1461 21),(R u79 Z2421 79),Z3359⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1787 u33 33),Z2680,Z3854⟩,⟨Z969,(R u101 Z1987 101),(R Z2855 u117 117),Z4130⟩⟩,⟨⟨(R u65 Z128 65),(R u32 Z1202 32),(R u37 Z2291 37),(R Z3205 u122 122)⟩,⟨Z459,(R u32 Z1513 32),Z2471,Z3503⟩,⟨(R u79 Z758 79),Z1825,Z2696,(R (R Z3924 u27 27) u91 91)⟩,⟨Z1020,Z2025,Z2901,Z4152⟩⟩,⟨⟨Z163,(R u121 Z1280 121),(R u14 Z2345 14),Z3247⟩,⟨(R Z506 u78 78),(R u79 Z1599 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3613⟩,⟨(R u32 Z796 32),(R u101 Z1891 101),Z2791,Z4027⟩,⟨(R u85 Z1060 85),Z2049,(R u121 Z2937 121),(R u85 Z1060 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1112 85),(R u121 Z2106 121),(R (R Z3101 u108 108) u122 122)⟩,⟨(R u79 Z334 79),(R Z1340 u122 122),(R Z2406 u15 15),(R Z3316 u96 96)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1754,Z2641,Z3754⟩,⟨Z925,Z1958,(R Z2829 u53 53),(R (R Z4064 u27 27) u91 91)⟩⟩,⟨⟨Z88,Z1180,Z2213,Z3158⟩,⟨(R u1 Z408 1),(R u85 Z1487 85),(R u79 Z2427 79),Z3422⟩,⟨(R u14 Z683 14),Z1798,Z2684,Z3900⟩,⟨(R (R Z984 u81 81) u91 91),(R u101 Z1997 101),Z2862,Z4134⟩⟩,⟨⟨Z141,Z1218,(R u101 Z2313 101),(R Z3210 u122 122)⟩,⟨(R u14 Z470 14),Z1518,(R Z2484 u108 108),Z3519⟩,⟨(R u79 Z773 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2764,Z3932⟩,⟨Z1029,Z2030,Z2909,Z4164⟩⟩,⟨⟨Z175,Z1305,Z2358,Z3261⟩,⟨(R (R Z533 u15 15) u27 27),(R u32 Z1614 32),Z2579,Z3641⟩,⟨(R u79 Z812 79),(R u37 Z1907 37),Z2795,Z4033⟩,⟨Z1076,Z2055,(R u121 Z2941 121),Z1076⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1133 21),(R (R (R u106 Z2166 106) u108 108) u122 122),(R u57 Z3106 57)⟩,⟨Z345,Z1440,(R u79 Z2412 79),Z3321⟩,⟨Z603,(R Z1761 u97 97),Z2645,Z3816⟩,⟨(R Z930 u81 81),(R u37 Z1969 37),Z2838,Z4107⟩⟩,⟨⟨(R u1 Z102 1),(R u32 Z1190 32),(R Z2220 u108 108),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u65 Z434 65),Z1500,Z2437,Z3446⟩,⟨(R (R u14 Z692 14) u142 142),Z1808,Z2688,Z3909⟩,⟨Z992,Z2009,(R (R (R Z2880 u52 52) u64 64) u184 184),Z4140⟩⟩,⟨⟨Z152,Z1227,(R u101 Z2322 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z483 u42 42),Z1544,Z2488,Z3525⟩,⟨(R u14 Z788 14),(R Z1865 u108 108),Z2768,Z3938⟩,⟨Z1037,Z2035,(R u57 Z2924 57),Z1037⟩⟩,⟨⟨Z179,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2369,Z3292⟩,⟨(R u79 Z543 79),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R Z2589 u122 122),Z3651⟩,⟨Z896,(R u37 Z1911 37),Z2799,Z4043⟩,⟨(R u21 Z1083 21),Z2060,(R (R u121 Z2945 121) u122 122),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1105 85),(R u57 Z2076 57),(R u121 Z3037 121)⟩,⟨Z185,Z1326,Z2385,Z3301⟩,⟨Z565,Z1731,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3668⟩,⟨Z903,(R u101 Z1934 101),Z2811,(R (R Z4055 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1157 85),Z2181,(R u121 Z3132 121)⟩,⟨Z400,Z1447,(R u79 Z2417 79),Z3328⟩,⟨(R Z615 u108 108),Z1774,Z2677,Z3823⟩,⟨(R (R Z957 u17 17) u27 27),(R Z1983 u167 167),Z2849,Z4124⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1199 32),(R u37 Z2281 37),Z3199⟩,⟨(R u65 Z449 65),(R u14 Z1510 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3498⟩,⟨(R u79 Z752 79),(R Z1814 u97 97),Z2693,Z3917⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2020,Z2888,Z4147⟩⟩,⟨⟨Z159,(R (R Z1256 u17 17) u27 27),(R u14 Z2339 14),Z3242⟩,⟨(R u106 Z500 106),(R u32 Z1562 32),Z2548,Z3608⟩,⟨(R u32 (R u14 Z793 14) 32),(R Z1870 u108 108),(R Z2777 u53 53),Z4024⟩,⟨(R u21 Z1044 21),Z2046,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u21 Z1044 21)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1109 85),(R u121 (R u106 Z2096 106) 121),Z3096⟩,⟨Z285,(R Z1337 u122 122),Z2394,(R Z3312 u96 96)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1750,Z2630,Z3696⟩,⟨Z922,(R u101 Z1939 101),Z2815,(R (R Z4061 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1168 85),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z3144 121)⟩,⟨Z404,(R u21 Z1462 21),(R u79 Z2424 79),Z3372⟩,⟨(R u79 Z656 79),(R Z1788 u33 33),Z2681,Z3866⟩,⟨Z972,(R u101 Z1988 101),(R Z2856 u117 117),Z4131⟩⟩,⟨⟨(R u65 Z129 65),Z1205,(R u101 Z2304 101),(R Z3206 u122 122)⟩,⟨(R u14 Z460 14),(R u32 (R u14 Z1514 14) 32),Z2477,Z3505⟩,⟨(R u79 Z767 79),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2697,Z3928⟩,⟨Z1023,Z2026,Z2906,Z4153⟩⟩,⟨⟨Z164,(R (R Z1282 u81 81) u91 91),(R u14 Z2349 14),Z3258⟩,⟨Z512,(R (R Z1601 u91 91) u96 96),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3632⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),Z2792,Z4030⟩,⟨(R u85 Z1062 85),Z2051,(R u121 Z2938 121),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1129,(R u106 Z2152 106),(R (R Z3102 u108 108) u122 122)⟩,⟨(R u79 Z335 79),Z1434,(R Z2408 u15 15),Z3317⟩,⟨Z594,(R u106 Z1755 106),Z2642,Z3756⟩,⟨Z927,(R u37 Z1959 37),(R Z2830 u53 53),Z4104⟩⟩,⟨⟨(R u1 Z90 1),Z1182,(R Z2217 u108 108),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z414 1),(R u85 Z1490 85),(R u79 Z2428 79),Z3424⟩,⟨(R u14 Z684 14),Z1799,Z2685,(R (R Z3902 u27 27) u91 91)⟩,⟨(R (R Z988 u81 81) u91 91),(R u101 Z1998 101),Z2863,Z4137⟩⟩,⟨⟨Z146,Z1220,(R u101 Z2316 101),Z3211⟩,⟨(R u14 Z471 14),(R u14 Z1519 14),Z2485,Z3521⟩,⟨(R u79 Z775 79),Z1845,Z2765,Z3933⟩,⟨Z1031,Z2031,Z2910,Z4165⟩⟩,⟨⟨Z176,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u106 Z2361 106),Z3262⟩,⟨(R (R Z538 u15 15) u27 27),(R (R u32 (R Z1627 u28 28) 32) u160 160),Z2583,Z3644⟩,⟨Z821,(R u37 Z1908 37),Z2796,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u21 Z1077 21),Z2056,(R u121 Z2942 121),(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1140 21),(R (R (R u106 Z2167 106) u108 108) u122 122),(R u57 Z3111 57)⟩,⟨(R u79 Z346 79),(R (R Z1441 u91 91) u96 96),Z2413,Z3322⟩,⟨Z605,Z1765,Z2646,Z3817⟩,⟨(R Z932 u81 81),(R u37 Z1970 37),Z2839,Z4110⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1191 32),(R Z2221 u108 108),Z3186⟩,⟨(R u65 Z437 65),(R u32 Z1501 32),Z2444,Z3449⟩,⟨(R (R u14 Z693 14) u142 142),Z1809,Z2689,Z3910⟩,⟨Z995,Z2011,(R (R (R Z2881 u52 52) u64 64) u184 184),Z4141⟩⟩,⟨⟨Z155,(R Z1229 u96 96),Z2325,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z488,(R (R Z1547 u78 78) u96 96),(R u57 Z2490 57),Z3545⟩,⟨(R u32 (R u14 Z789 14) 32),(R Z1866 u108 108),Z2769,Z3939⟩,⟨Z1038,Z2042,(R u57 Z2925 57),Z1038⟩⟩,⟨⟨Z181,Z1315,(R u106 Z2372 106),Z3293⟩,⟨(R u79 Z545 79),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R Z2591 u122 122),Z3661⟩,⟨Z897,(R u37 Z1913 37),(R Z2802 u117 117),Z4046⟩,⟨(R u21 Z1085 21),Z2061,(R u121 Z3026 121),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1106 85),(R u57 Z2080 57),(R u121 Z3039 121)⟩,⟨Z186,Z1328,Z2387,Z3302⟩,⟨Z567,(R (R Z1734 u33 33) u42 42),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3670⟩,⟨(R Z904 u17 17),(R u101 Z1936 101),Z2812,(R (R Z4056 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 Z1159 85),Z2188,(R u121 Z3137 121)⟩,⟨Z401,(R u21 Z1449 21),(R u79 Z2418 79),Z3351⟩,⟨(R Z616 u108 108),Z1782,Z2678,Z3824⟩,⟨(R (R Z962 u17 17) u27 27),(R u101 Z1985 101),Z2850,Z4126⟩⟩,⟨⟨(R u65 Z118 65),(R u32 Z1200 32),(R u37 Z2287 37),Z3200⟩,⟨(R u65 Z450 65),(R u32 Z1511 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3500⟩,⟨(R u79 Z753 79),(R Z1817 u97 97),Z2694,Z3922⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2022,Z2899,Z4150⟩⟩,⟨⟨Z160,(R u121 Z1268 121),Z2343,Z3245⟩,⟨(R u106 Z501 106),(R (R Z1579 u15 15) u27 27),Z2551,Z3610⟩,⟨(R u32 Z794 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2778 u53 53),Z4025⟩,⟨(R u21 Z1046 21),Z2047,(R u121 Z2935 121),(R u21 Z1046 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1110 85),(R u121 (R u106 Z2100 106) 121),(R (R Z3099 u108 108) u122 122)⟩,⟨(R (R Z298 u69 69) u78 78),(R Z1338 u122 122),Z2399,(R Z3314 u96 96)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u106 Z1752 106),Z2636,Z3746⟩,⟨Z923,(R u101 Z1940 101),Z2823,(R (R Z4062 u27 27) u91 91)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1170 85),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z3150 121)⟩,⟨Z405,(R u85 Z1475 85),Z2425,Z3380⟩,⟨(R u79 Z660 79),Z1796,Z2682,Z3868⟩,⟨Z981,(R u101 Z1995 101),(R Z2858 u117 117),Z4132⟩⟩,⟨⟨(R u65 Z130 65),Z1214,(R u101 Z2310 101),(R Z3207 u122 122)⟩,⟨Z462,(R u32 Z1515 32),(R Z2482 u108 108),Z3506⟩,⟨(R u79 Z771 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2698,Z3930⟩,⟨Z1024,Z2028,Z2907,Z4162⟩⟩,⟨⟨Z172,Z1288,(R Z2350 u42 42),Z3259⟩,⟨Z516,(R u32 Z1608 32),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3633⟩,⟨(R u79 Z808 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2793,Z4031⟩,⟨(R u85 Z1066 85),Z2052,(R u121 Z2939 121),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u21 Z1130 21),(R u106 Z2161 106),(R (R Z3104 u108 108) u122 122)⟩,⟨(R u79 Z343 79),Z1435,Z2409,Z3318⟩,⟨Z596,(R u106 Z1756 106),Z2643,Z3810⟩,⟨Z928,(R u37 Z1960 37),(R Z2832 u53 53),Z4105⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1187 32),(R Z2218 u108 108),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u1 Z417 1),(R u85 Z1493 85),Z2429,Z3427⟩,⟨(R u14 Z688 14),Z1800,Z2686,Z3906⟩,⟨Z989,(R u101 Z1999 101),Z2869,Z4138⟩⟩,⟨⟨Z149,Z1221,(R u101 Z2317 101),Z3231⟩,⟨Z473,(R u14 Z1520 14),(R Z2486 u108 108),Z3522⟩,⟨(R u79 Z776 79),Z1851,Z2766,Z3936⟩,⟨Z1032,Z2033,Z2911,Z4166⟩⟩,⟨⟨Z177,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u106 Z2366 106),Z3263⟩,⟨(R u79 Z539 79),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2586,Z3645⟩,⟨Z883,(R u37 Z1909 37),Z2797,Z4038⟩,⟨(R u21 Z1078 21),Z2057,(R u121 Z2943 121),(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1142 21),(R (R u106 Z2168 106) u122 122),(R u57 Z3112 57)⟩,⟨Z371,(R (R Z1442 u91 91) u96 96),Z2414,Z3323⟩,⟨Z612,Z1770,Z2674,Z3820⟩,⟨Z936,(R u37 Z1971 37),Z2840,Z4111⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1193 32),Z2222,Z3187⟩,⟨(R u65 Z440 65),(R u32 (R u14 Z1503 14) 32),Z2450,Z3488⟩,⟨(R (R u14 Z694 14) u142 142),Z1810,Z2690,Z3914⟩,⟨Z1001,Z2016,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4144⟩⟩,⟨⟨Z156,Z1235,Z2329,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z489 106),(R (R Z1550 u78 78) u96 96),(R u121 Z2516 121),Z3547⟩,⟨(R u14 Z790 14),Z1867,Z2770,Z4017⟩,⟨Z1039,Z2043,(R u57 Z2926 57),Z1039⟩⟩,⟨⟨Z182,Z1317,(R Z2379 u78 78),Z3295⟩,⟨Z547,Z1712,(R Z2592 u122 122),Z3663⟩,⟨Z898,(R Z1931 u166 166),(R Z2803 u117 117),Z4047⟩,⟨(R u21 Z1086 21),Z2062,(R u121 Z3027 121),(R u21 Z1086 21)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
