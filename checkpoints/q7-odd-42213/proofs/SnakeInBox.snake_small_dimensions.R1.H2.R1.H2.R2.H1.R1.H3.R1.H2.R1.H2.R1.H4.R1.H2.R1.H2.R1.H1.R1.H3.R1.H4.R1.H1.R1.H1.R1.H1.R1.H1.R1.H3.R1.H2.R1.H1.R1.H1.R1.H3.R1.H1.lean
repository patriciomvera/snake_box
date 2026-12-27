import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 57349) (lf 57349)) (node (lf 55528894275589) (lf 15435874400) (lf 55528894275589) (lf 55528894275589)) (lf 8486466157489704943750) (lf 16712016103)) (node (node (lf 110512261111941) (lf 3187075) (lf 110512261111941) (lf 110512261111941)) (lf 7315234853) (lf 6375989319) (lf 811059)) (node (node (lf 99516071190675) (lf 138548935098396) (lf 99516071190675) (lf 99516071190675)) (lf 1387141674136125460) (lf 119311441764553) (lf 3326211)) (node (node (lf 1286173) (lf 13422362678) (lf 1286173) (lf 1286173)) (lf 11806208975238779502624) (lf 12913148743045081579550) (lf 3522863))) (node (node (node (lf 2483134469) (lf 3277151) (lf 2483134469) (lf 2483134469)) (node (lf 30239724216359) (lf 16912449643) (lf 30239724216359) (lf 30239724216359)) (lf 7969930299079227113608) (lf 876643)) (node (node (lf 918828891648401540) (lf 9663963152) (lf 918828891648401540) (lf 918828891648401540)) (lf 7449468967) (lf 53331750412305) (lf 16712007896)) (node (node (lf 7822122132367603810436) (lf 136350046027806) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 8254890043) (lf 8255152219) (lf 3326223)) (node (node (lf 6375612447) (lf 125357211287616) (lf 6375612447) (lf 6375612447)) (lf 1859779) (lf 6510223393) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3506533) (lf 4764803079) (lf 4764803079)) (lf 26940786663433) (lf 1679555) (lf 15906480301)) (node (node (lf 6493974569610265067656) (lf 92369177608216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 26941055115281) (lf 5704933395) (lf 8389501021)) (node (node (lf 5838921735) (lf 98967321215016) (lf 5838921735) (lf 5838921735)) (lf 68723839311925) (lf 51133398294557) (lf 3244315)) (node (node (lf 35736342732825) (lf 15435874371) (lf 35736342732825) (lf 35736342732825)) (lf 125908377215173) (lf 1062977070778040516) (lf 3547567))) (node (node (node (lf 40134925950981) (lf 3244399) (lf 40134925950981) (lf 40134925950981)) (lf 876589) (lf 7315628109) (lf 16040960209)) (node (node (lf 46731190509587) (lf 86871887822876) (lf 46731190509587) (lf 46731190509587)) (lf 1466419) (lf 12544200348022960848916) (lf 137454927200446)) (node (node (lf 118757524668552) (lf 105565196386356) (lf 118757524668552) (lf 118757524668552)) (lf 11732417495893935505438) (lf 121510330736797) (lf 3227943)) (node (node (lf 106113677910161) (lf 138551887888456) (lf 106113677910161) (lf 106113677910161)) (lf 56630687883271) (lf 1071984270166769830) (lf 3162443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3539287) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 95119098552453) (lf 16912449632) (lf 95119098552453) (lf 95119098552453)) (lf 44535120453641) (lf 15638241481)) (node (node (lf 6198790635083801870468) (lf 3342715) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879686309) (lf 6375989263) (lf 2056403)) (node (node (lf 117110136283283) (lf 10603642910) (lf 117110136283283) (lf 117110136283283)) (lf 99517816152213) (lf 119311441666201) (lf 3457285)) (node (node (lf 51131384602653) (lf 15301640246) (lf 51131384602653) (lf 51131384602653)) (lf 12953567392) (lf 14967038159) (lf 3260721))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (lf 56627600613383) (lf 8560262142083443753096) (lf 1925347)) (node (node (lf 96216999387271) (lf 13087408144) (lf 96216999387271) (lf 96216999387271)) (lf 91277957943850287122137102) (lf 12396644407632502292552) (lf 8255135803)) (node (node (lf 2080579591) (lf 442403) (lf 2080579591) (lf 2080579591)) (lf 8254873627) (lf 6376087579) (lf 3293461)) (node (node (lf 86441664369572614550798350) (lf 136352327729216) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 55531042054213) (lf 106993846205060452603936802) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3424615) (lf 11208302727) (lf 11208302727)) (lf 10920940892388331929608) (lf 1794255) (lf 9298226494919463764140)) (node (node (lf 7674638256168252833928) (lf 10201096216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 106114751783081) (lf 102157552558725185994768402) (lf 14020088513050138345532)) (node (node (lf 10256777044239291924486) (lf 13087604776) (lf 10256777044239291924486) (lf 10256777044239291924486)) (lf 68723570810909) (lf 53332555767837) (lf 3522845)) (node (node (lf 53330676293661) (lf 1925315) (lf 53330676293661) (lf 53330676293661)) (lf 125908377182341) (lf 1062977070777794724) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 3482023) (lf 40134926082057) (lf 40134926082057)) (lf 876603) (lf 14832771277) (lf 16040730801)) (node (node (lf 46731190542357) (lf 105563585773596) (lf 46731190542357) (lf 46731190542357)) (lf 3959873587) (lf 972894631594852500) (lf 8120967233)) (node (node (lf 32437673631771) (lf 116560312827956) (lf 32437673631771) (lf 32437673631771)) (lf 106115691307167) (lf 1135028616763703452) (lf 3408169)) (node (node (lf 725166411895472272) (lf 126458065109076) (lf 725166411895472272) (lf 725166411895472272)) (lf 118211393167559) (lf 57731273498697) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3178845) (lf 1204359) (lf 1204359)) (node (lf 125905424130181) (lf 136354743648356) (lf 125905424130181) (lf 125905424130181)) (lf 12101532530700077023240) (lf 128108474212521)) (node (node (lf 42333143965709) (lf 3473789) (lf 42333143965709) (lf 42333143965709)) (lf 15906218125) (lf 14966972615) (lf 1728691)) (node (node (lf 99516071190661) (lf 109961766567966) (lf 99516071190661) (lf 99516071190661)) (lf 99517749035156) (lf 136903762026649) (lf 3178761)) (node (node (lf 85837127537679366701088780) (lf 16643981366) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 1597507) (lf 1004422578034032798) (lf 3375413))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (lf 127005338443943) (lf 876621) (lf 68726792429613)) (node (node (lf 927837191354318991) (lf 9664462864) (lf 927837191354318991) (lf 927837191354318991)) (lf 12819226791) (lf 14027448465) (lf 16980598971)) (node (node (lf 5838675975) (lf 14227767331) (lf 5838675975) (lf 5838675975)) (lf 1126004372998078618) (lf 16846135515) (lf 3277079)) (node (node (lf 999903581619609742) (lf 14227767363) (lf 999903581619609742) (lf 999903581619609742)) (lf 55530505150469) (lf 59930162520133) (lf 3326269))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (lf 792726454291169416) (lf 1053962173398220994) (lf 1958119)) (node (node (lf 679955) (lf 117657945423896) (lf 679955) (lf 679955)) (lf 11879702673) (lf 14698602707) (lf 139105000063196)) (node (node (lf 2214797321) (lf 11275075624) (lf 2214797321) (lf 2214797321)) (lf 95509714830349899516968988) (lf 51132995575837) (lf 3244321)) (node (node (lf 87045020344130017658339344) (lf 16913031292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 8412670172895966150788) (lf 13208364209916567371814) (lf 3211591))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (lf 128655344124076) (lf 15906480325) (lf 130857723297968)) (node (node (lf 29139004465157) (lf 116558702215196) (lf 29139004465157) (lf 29139004465157)) (lf 12550840499) (lf 6376054855) (lf 3187075)) (node (node (lf 10404369013426366930962) (lf 126455917625396) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 12819226783) (lf 53332690034775) (lf 3522857)) (node (node (lf 811043) (lf 138552693194836) (lf 811043) (lf 811043)) (lf 118210990497927) (lf 57731273269289) (lf 3342673)))) (node (node (node (node (lf 1089541) (lf 3342685) (lf 1089541) (lf 1089541)) (node (lf 810742502202318980) (lf 136354877866086) (lf 810742502202318980) (lf 810742502202318980)) (lf 119311039013061) (lf 136904835670185)) (node (node (lf 86321394720901) (lf 3342721) (lf 86321394720901) (lf 86321394720901)) (lf 3288719375) (lf 14966972559) (lf 16712007896)) (node (node (lf 117108525670533) (lf 125354929586206) (lf 117108525670533) (lf 117108525670533)) (lf 4228309031) (lf 1117012018962530456) (lf 3326221)) (node (node (lf 121506840682645) (lf 109964048269376) (lf 121506840682645) (lf 121506840682645)) (lf 811075) (lf 6510338129) (lf 3522869))) (node (node (node (lf 13221666949) (lf 3375461) (lf 13221666949) (lf 13221666949)) (lf 126455515504774) (lf 745539) (lf 15906676941)) (node (node (lf 82208726765350394861289480) (lf 138548129792016) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1450033) (lf 941365585509941392) (lf 8389615725)) (node (node (lf 5838921747) (lf 15435874339) (lf 5838921747) (lf 5838921747)) (lf 68723570860085) (lf 1810525) (lf 3473689)) (node (node (lf 53328528793629) (lf 786499) (lf 53328528793629) (lf 53328528793629)) (lf 97926681115943859833552900) (lf 13134568226422340206628) (lf 3350935))) (node (node (node (lf 22541666164743) (lf 3309933) (lf 22541666164743) (lf 22541666164743)) (lf 1044931881915957384) (lf 7315529805) (lf 1958063)) (node (node (lf 1220629) (lf 10201423896) (lf 1220629) (lf 1220629)) (lf 12953460909) (lf 51132995510293) (lf 16779165918)) (node (node (lf 119307817394313) (lf 15771959336) (lf 119307817394313) (lf 119307817394313)) (lf 35738356211743) (lf 139103053766869) (lf 3309861)) (node (node (lf 88521357631633) (lf 125357748158536) (lf 88521357631633) (lf 88521357631633)) (lf 56630687899719) (lf 128108608413863) (lf 3408201))) (node (node (node (lf 92918464454789) (lf 3449251) (lf 92918464454789) (lf 92918464454789)) (lf 3288702989) (lf 1695823) (lf 1007715)) (node (node (lf 83417800140907063963435012) (lf 126454307012636) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 1482805) (lf 122060287959250) (lf 3260675)) (node (node (lf 102814874558611) (lf 138550545711156) (lf 102814874558611) (lf 102814874558611)) (lf 4362592305) (lf 53332689936415) (lf 3260715)) (node (node (lf 29139809902597) (lf 15772336214) (lf 29139809902597) (lf 29139809902597)) (lf 127007486173319) (lf 66527500509225) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3408215) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 876640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1646665) (lf 15638257865)) (node (node (lf 110511187435657) (lf 3219847) (lf 110511187435657) (lf 110511187435657)) (lf 4094009357) (lf 7449731143) (lf 679987)) (node (node (lf 117108257235091) (lf 10603487262) (lf 117108257235091) (lf 117108257235091)) (lf 1387137825643986964) (lf 136903762043093) (lf 3350935)) (node (node (lf 33537051025429) (lf 14227767350) (lf 33537051025429) (lf 33537051025429)) (lf 106115691323553) (lf 14967070935) (lf 3178801))) (node (node (node (lf 4630618117) (lf 3318163) (lf 4630618117) (lf 4630618117)) (node (lf 56628003282983) (lf 16913358972) (lf 56628003282983) (lf 56628003282983)) (lf 8560226109437932765320) (lf 1007723)) (node (node (lf 918828892453707908) (lf 98965710602256) (lf 918828892453707908) (lf 918828892453707908)) (lf 4228243471) (lf 53331750395977) (lf 2056315)) (node (node (lf 2080579603) (lf 138549069316126) (lf 2080579603) (lf 2080579603)) (lf 4228341787) (lf 6241869851) (lf 3522833)) (node (node (lf 4228112411) (lf 126456722931776) (lf 4228112411) (lf 4228112411)) (lf 1613893) (lf 12986944728738600452128) (lf 3522871))) (node (node (node (lf 319495) (lf 3539301) (lf 319495) (lf 319495)) (lf 26940786647049) (lf 1794253) (lf 139104127590573)) (node (node (lf 7674638247921714299016) (lf 98966247473176) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416572945) (lf 6107619411) (lf 8389500989)) (node (node (lf 10256632915856673882118) (lf 11274731560) (lf 10256632915856673882118) (lf 10256632915856673882118)) (lf 35738221912093) (lf 68725718605853) (lf 3277083)) (node (node (lf 53328528777241) (lf 15436636262) (lf 53328528777241) (lf 53328528777241)) (lf 117111478853765) (lf 1062977070778040484) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 3260783) (lf 22541666230281) (lf 22541666230281)) (lf 385059) (lf 7315496973) (lf 16040960177)) (node (node (lf 46732801122323) (lf 92369446043676) (lf 46732801122323) (lf 46732801122323)) (lf 3691421747) (lf 1531274456545656852) (lf 8389599329)) (node (node (lf 118757994471560) (lf 12080144436) (lf 118757994471560) (lf 118757994471560)) (lf 11732412989545260630046) (lf 139103053717661) (lf 3309863)) (node (node (lf 106113677893785) (lf 117661971955796) (lf 106113677893785) (lf 106113677893785)) (lf 98530627489893313900199942) (lf 1071983720075411622) (lf 3195211)))) (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 126459138850916) (lf 125905692598437) (lf 125905692598437)) (lf 12101532530700077023300) (lf 15638241449)) (node (node (lf 7379454313395251101828) (lf 3391869) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 15906250925) (lf 14027448519) (lf 2056371)) (node (node (lf 86321931657349) (lf 105563719991326) (lf 86321931657349) (lf 86321931657349)) (lf 12148162724) (lf 136903762043033) (lf 3514795)) (node (node (lf 33537050976269) (lf 15435874358) (lf 33537050976269) (lf 33537050976269)) (lf 106115624206496) (lf 122609976598687) (lf 3326257))) (node (node (node (lf 78582687194285503361908741) (lf 3473761) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 56628540203047) (lf 647245) (lf 2056427)) (node (node (lf 113809185431687) (lf 109960827043856) (lf 113809185431687) (lf 113809185431687)) (lf 11879702695) (lf 12396576851988690042896) (lf 13946297033705294348346)) (node (node (lf 3691241497) (lf 12885426211) (lf 3691241497) (lf 3691241497)) (lf 94905178124558541550665754) (lf 8255135771) (lf 3162391)) (node (node (lf 122608365592719) (lf 138551351017536) (lf 122608365592719) (lf 122608365592719)) (lf 46734143692805) (lf 15504023779) (lf 3244349))) (node (node (node (lf 13355786375) (lf 3457383) (lf 13355786375) (lf 13355786375)) (lf 10920940892388331913224) (lf 1925327) (lf 1957999)) (node (node (lf 172051) (lf 13087473688) (lf 172051) (lf 172051)) (lf 11879702697) (lf 14430150867) (lf 139105000063196)) (node (node (lf 1253401) (lf 109962437656616) (lf 1253401) (lf 1253401)) (lf 68723570745373) (lf 53332555702301) (lf 3522847)) (node (node (lf 35736342700049) (lf 16643981379) (lf 35736342700049) (lf 35736342700049)) (lf 7822338331541218279556) (lf 1892455) (lf 3293509))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994736881380318609442) (lf 15906513101) (lf 15906709681)) (node (node (lf 29138736029701) (lf 10469531676) (lf 29138736029701) (lf 29138736029701)) (lf 3691405331) (lf 990909030104334484) (lf 211114555015232)) (node (node (lf 50029859676187) (lf 117659824472116) (lf 50029859676187) (lf 50029859676187)) (lf 12953575599) (lf 1135028616763637916) (lf 3424553)) (node (node (lf 303139) (lf 14227955796) (lf 303139) (lf 303139)) (lf 127007486189767) (lf 57731273498665) (lf 3490125)))) (node (node (node (node (lf 1597575) (lf 3244381) (lf 1597575) (lf 1597575)) (node (lf 99517413499013) (lf 138553766936676) (lf 99517413499013) (lf 99517413499013)) (lf 12101532530700077006856) (lf 16712016073)) (node (node (lf 9887797121270329483268) (lf 3539325) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1062946280693858444) (lf 16040714439) (lf 137454121795762)) (node (node (lf 117108257235077) (lf 116558836432926) (lf 117108257235077) (lf 117108257235077)) (lf 12148048020) (lf 136903761928345) (lf 3178765)) (node (node (lf 85837127663781805736280084) (lf 16912449590) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 565315) (lf 53332690051153) (lf 3391797))) (node (node (node (lf 11074117765) (lf 3162467) (lf 11074117765) (lf 11074117765)) (lf 127004935774343) (lf 647235) (lf 13429720636300764741676)) (node (node (lf 1187857) (lf 125353990062096) (lf 1187857) (lf 1187857)) (lf 12819226767) (lf 14027432137) (lf 2056411)) (node (node (lf 5838921753) (lf 14362001443) (lf 5838921753) (lf 5838921753)) (lf 35738222026805) (lf 14832853147) (lf 3293463)) (node (node (lf 999903581552459918) (lf 14228676692) (lf 999903581552459918) (lf 999903581552459918)) (lf 55531042021381) (lf 55531981545509) (lf 3211583))) (node (node (node (lf 891803995215036551) (lf 3195245) (lf 891803995215036551) (lf 891803995215036551)) (lf 1044931881915957412) (lf 1679437) (lf 16040911055)) (node (node (lf 12013707411) (lf 10201333784) (lf 12013707411) (lf 12013707411)) (lf 106114751766697) (lf 14430134419) (lf 16980476124)) (node (node (lf 1261025489527668744) (lf 125355600674856) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1564735) (lf 68725718556701) (lf 3178789)) (node (node (lf 87046201075363972919820312) (lf 116561655005256) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (lf 1630279) (lf 108202919607636519910162470) (lf 3227975))) (node (node (node (lf 92919001325703) (lf 3375481) (lf 92919001325703) (lf 92919001325703)) (lf 1417261) (lf 13758931085) (lf 130857723101360)) (node (node (lf 46731190509573) (lf 117658213859356) (lf 46731190509573) (lf 46731190509573)) (lf 12148170899) (lf 1540282755446358086) (lf 3195139)) (node (node (lf 10404369013426501148690) (lf 12080472116) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 864796144299262110) (lf 53332690034719) (lf 3162411)) (node (node (lf 1351717) (lf 14362083414) (lf 1351717) (lf 1351717)) (lf 127007083520135) (lf 66527500738633) (lf 3342675)))) (node (node (node (node (lf 1409359877) (lf 3162463) (lf 1409359877) (lf 1409359877)) (node (lf 1026915284316102788) (lf 138553901154406) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 128107132035269) (lf 9150634525732254580904)) (node (node (lf 95118293082253) (lf 83572547584016) (lf 95118293082253) (lf 95118293082253)) (lf 7449485359) (lf 16040714383) (lf 2040040)) (node (node (lf 117110136348821) (lf 126454441230366) (lf 117110136348821) (lf 117110136348821)) (lf 1396149973036711974) (lf 1117012018828214424) (lf 3211535)) (node (node (lf 720662262378037388) (lf 116561118134336) (lf 720662262378037388) (lf 720662262378037388)) (lf 1614019) (lf 6510338081) (lf 3359031))) (node (node (node (lf 13221798021) (lf 3391845) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 876635) (lf 15906676909)) (node (node (lf 82209907356971112272592904) (lf 85772107743256) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 35737416622121) (lf 1728595) (lf 8389615709)) (node (node (lf 3691241479) (lf 1925155) (lf 3691241479) (lf 3691241479)) (lf 68723570860061) (lf 53332555817045) (lf 3490073)) (node (node (lf 53328528793625) (lf 1597536) (lf 53328528793625) (lf 53328528793625)) (lf 117111747322053) (lf 13134550210374361710628) (lf 3408193))) (node (node (node (lf 40134925950983) (lf 3342701) (lf 40134925950983) (lf 40134925950983)) (lf 1044931881915941000) (lf 6241755205) (lf 16040911055)) (node (node (lf 29138736029715) (lf 15771828248) (lf 29138736029715) (lf 29138736029715)) (lf 11879686289) (lf 1531274456545771588) (lf 16779165886)) (node (node (lf 87971199090824) (lf 136350717116456) (lf 87971199090824) (lf 87971199090824)) (lf 34638576148511) (lf 121510733455517) (lf 3326245)) (node (node (lf 106113677910173) (lf 126457259802696) (lf 106113677910173) (lf 106113677910173)) (lf 47833655336967) (lf 1071984270166999238) (lf 3457353))) (node (node (node (lf 110510650499205) (lf 3473785) (lf 110510650499205) (lf 110510650499205)) (lf 7315267629) (lf 5436465223) (lf 1007699)) (node (node (lf 83418980732527781374738436) (lf 10469859356) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 29140480991253) (lf 118761685926086) (lf 3285391)) (node (node (lf 837756402579759250) (lf 12885426230) (lf 837756402579759250) (lf 837756402579759250)) (lf 35738221944865) (lf 52232909938719) (lf 3309867)) (node (node (lf 55528894308389) (lf 136353804124246) (lf 55528894308389) (lf 55528894308389)) (lf 127008023044231) (lf 15638257893) (lf 3473749))))) (node (node (node (node (node (lf 548869) (lf 3473751) (lf 548869) (lf 548869)) (node (lf 88255274414894044026257412) (lf 1925216) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 44535120453701) (lf 15638257833)) (node (node (lf 110512261177481) (lf 3277179) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 5302181903) (lf 1666398938913718322)) (node (node (lf 99516339626131) (lf 92369580261406) (lf 99516339626131) (lf 99516339626131)) (lf 11363464594523139899412) (lf 119311441764505) (lf 3416479)) (node (node (lf 33537319477269) (lf 14362001462) (lf 33537319477269) (lf 33537319477269)) (lf 106115624206496) (lf 122610245099679) (lf 3211569))) (node (node (node (lf 2483200005) (lf 3342687) (lf 2483200005) (lf 2483200005)) (node (lf 30239321546759) (lf 138555109113976) (lf 30239321546759) (lf 30239321546759)) (lf 8560262138234951729288) (lf 1941739)) (node (node (lf 9961593105864873598982) (lf 9664118800) (lf 9961593105864873598982) (lf 9961593105864873598982)) (lf 7449600047) (lf 53331750395921) (lf 8389615707)) (node (node (lf 3691192339) (lf 11274616867) (lf 3691192339) (lf 3691192339)) (lf 8254906427) (lf 6376087635) (lf 3178773)) (node (node (lf 6375596047) (lf 12885778496) (lf 6375596047) (lf 6375596047)) (lf 46734412161093) (lf 1859683) (lf 3359035))) (node (node (node (lf 581639) (lf 3359079) (lf 581639) (lf 581639)) (lf 10920940892388331929636) (lf 1925325) (lf 130307497500845)) (node (node (lf 7674638256168252850316) (lf 10200989720) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11215841098488869093392) (lf 5839151123) (lf 8389369917)) (node (node (lf 10256777031044749737990) (lf 105564391079976) (lf 10256777031044749737990) (lf 10256777031044749737990)) (lf 33538661785629) (lf 53332555767885) (lf 3440925)) (node (node (lf 35736342732817) (lf 1925187) (lf 35736342732817) (lf 35736342732817)) (lf 125907571875973) (lf 1044961022799544484) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 3285391) (lf 40133852274697) (lf 40133852274697)) (lf 483375) (lf 100344827939109294114897932) (lf 16040927441)) (node (node (lf 15944596496389) (lf 98966515908636) (lf 15944596496389) (lf 15944596496389)) (lf 3959857203) (lf 990910679573217476) (lf 8389599297)) (node (node (lf 1269787) (lf 13087703092) (lf 1269787) (lf 1269787)) (lf 106115691405471) (lf 139103053652125) (lf 3326247)) (node (node (lf 106113677893777) (lf 14227865684) (lf 106113677893777) (lf 106113677893777)) (lf 98531217785703672605851654) (lf 1908841) (lf 3244363)))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 1204357) (lf 1204357)) (node (lf 99517145063557) (lf 15301697636) (lf 99517145063557) (lf 99517145063557)) (lf 12101424440460528091144) (lf 136904835899593)) (node (node (lf 15944059559941) (lf 3416479) (lf 15944059559941) (lf 15944059559941)) (lf 11611185293) (lf 14966989007) (lf 1859795)) (node (node (lf 99516339658901) (lf 10603749406) (lf 99516339658901) (lf 99516339658901)) (lf 12148162708) (lf 136903762026697) (lf 3547567)) (node (node (lf 51129237020685) (lf 876598) (lf 51129237020685) (lf 51129237020685)) (lf 106115624206496) (lf 14967038111) (lf 3277107))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (lf 56628540137479) (lf 630851) (lf 1941613)) (node (node (lf 113810124972175) (lf 116557896908816) (lf 113810124972175) (lf 113810124972175)) (lf 12819243183) (lf 12396644407632502292496) (lf 2072827)) (node (node (lf 5838725145) (lf 1597475) (lf 5838725145) (lf 5838725145)) (lf 12819325107) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 855771900802187406) (lf 13422362691) (lf 855771900802187406) (lf 855771900802187406)) (lf 55530236715013) (lf 1053968771944571074) (lf 3277117))) (node (node (node (lf 11208351879) (lf 3506535) (lf 11208351879) (lf 11208351879)) (lf 97318121808009) (lf 1794243) (lf 1648378493627318350)) (node (node (lf 221203) (lf 109961363914776) (lf 221203) (lf 221203)) (lf 106114751783057) (lf 14698586323) (lf 16980590828)) (node (node (lf 2214797333) (lf 116559507521576) (lf 2214797333) (lf 2214797333)) (lf 95509714830349899919622172) (lf 68725987057693) (lf 3178785)) (node (node (lf 53328528744465) (lf 16644595832) (lf 53328528744465) (lf 53328528744465)) (lf 8412634141899923931268) (lf 56631493189671) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 3391859) (lf 84122371432583) (lf 84122371432583)) (lf 1532077) (lf 14027432077) (lf 15906513073)) (node (node (lf 46730922074117) (lf 13087506460) (lf 46730922074117) (lf 46730922074117)) (lf 3959840787) (lf 990910679573102740) (lf 211114554818624)) (node (node (lf 50029725442067) (lf 12080382004) (lf 50029725442067) (lf 50029725442067)) (lf 12953575583) (lf 1135028616360984732) (lf 3457321)) (node (node (lf 319523) (lf 15772319828) (lf 319523) (lf 319523)) (lf 113812943986823) (lf 66527500755017) (lf 3178833)))) (node (node (node (node (lf 1597587) (lf 3277149) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 15435915366) (lf 125906229502117) (lf 125906229502117)) (lf 114912455614661) (lf 16712016041)) (node (node (lf 9887797121271134814221) (lf 3383707) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 3288719399) (lf 13893165199) (lf 2039929)) (node (node (lf 117110136316053) (lf 117658348077086) (lf 117110136316053) (lf 117110136316053)) (lf 4228309043) (lf 1117012018962530504) (lf 3195149)) (node (node (lf 85837127663781805736280076) (lf 12885450816) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 581699) (lf 6510338141) (lf 3473717))) (node (node (node (lf 13221601413) (lf 3309923) (lf 13221601413) (lf 13221601413)) (lf 95668787273862) (lf 745551) (lf 13429788191944845393964)) (node (node (lf 44531361898505) (lf 15771762704) (lf 44531361898505) (lf 44531361898505)) (lf 16040583343) (lf 14027432081) (lf 2056379)) (node (node (lf 3691241491) (lf 786467) (lf 3691241491) (lf 3691241491)) (lf 35738222026781) (lf 16846151899) (lf 3408153)) (node (node (lf 1318945) (lf 14362001475) (lf 1318945) (lf 1318945)) (lf 97926090784102505085681668) (lf 59930162274341) (lf 3244351))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (lf 8560081976655523119240) (lf 5436448837) (lf 16040911023)) (node (node (lf 14161191059) (lf 125354526933016) (lf 14161191059) (lf 14161191059)) (lf 11879686313) (lf 1744981) (lf 16846151871)) (node (node (lf 88520954912905) (lf 126455112319016) (lf 88520954912905) (lf 88520954912905)) (lf 35738356244535) (lf 105181121531399715726917660) (lf 3195173)) (node (node (lf 87046201075363972919820304) (lf 117661166649416) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 47834058006599) (lf 13208337187768711561254) (lf 3342663))) (node (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (lf 3288703013) (lf 15906611405) (lf 130857454665904)) (node (node (lf 46732801187861) (lf 10469769244) (lf 46732801187861) (lf 46732801187861)) (lf 12550824083) (lf 122610110882003) (lf 3227907)) (node (node (lf 87421711769747) (lf 15772057652) (lf 87421711769747) (lf 87421711769747)) (lf 1581121) (lf 53332690001999) (lf 3195179)) (node (node (lf 29140078370853) (lf 125358687682646) (lf 29140078370853) (lf 29140078370853)) (lf 127008023109831) (lf 66527500738601) (lf 3375445)))) (node (node (node (node (lf 4630585349) (lf 3211615) (lf 4630585349) (lf 4630585349)) (node (lf 1026919682631049348) (lf 16643981419) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 114912455598217) (lf 893035)) (node (node (lf 112710479126669) (lf 85771570872336) (lf 112710479126669) (lf 112710479126669)) (lf 4228243495) (lf 1712209) (lf 2040024)) (node (node (lf 117110136283269) (lf 10604077086) (lf 117110136283269) (lf 117110136283269)) (lf 4228358203) (lf 1794139) (lf 3244303)) (node (node (lf 990879889489084564) (lf 117660629778496) (lf 990879889489084564) (lf 990879889489084564)) (lf 1630403) (lf 6510321745) (lf 3408183))) (node (node (node (lf 1105927) (lf 3424613) (lf 1105927) (lf 1105927)) (lf 26940786663461) (lf 12175328519692063703106) (lf 16980484301)) (node (node (lf 82209907429028706310520840) (lf 86871619387416) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 26941189333009) (lf 5839167571) (lf 8389615677)) (node (node (lf 5838725127) (lf 16643981347) (lf 5838725127) (lf 5838725127)) (lf 35738221977645) (lf 53332555816989) (lf 3522841)) (node (node (lf 53328528793617) (lf 15301640259) (lf 53328528793617) (lf 53328528793617)) (lf 125907840344261) (lf 13134568226422339960868) (lf 3440961))) (node (node (node (lf 22541666164741) (lf 3162479) (lf 22541666164741) (lf 22541666164741)) (lf 385069) (lf 7315497029) (lf 16040911023)) (node (node (lf 46730922074131) (lf 136349643374616) (lf 46730922074131) (lf 46730922074131)) (lf 12953460905) (lf 1531274456545771540) (lf 16779034814)) (node (node (lf 972865490711117960) (lf 138549740404776) (lf 972865490711117960) (lf 972865490711117960)) (lf 34638307647519) (lf 139103053766813) (lf 3162407)) (node (node (lf 88521357598865) (lf 15772221512) (lf 88521357598865) (lf 88521357598865)) (lf 56629748359175) (lf 1071984270166999206) (lf 3490121))) (node (node (node (lf 92919001325701) (lf 3506553) (lf 92919001325701) (lf 92919001325701)) (lf 4094009381) (lf 6376005711) (lf 1007667)) (node (node (lf 83418980840616371454885892) (lf 15771861020) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 33538661720085) (lf 122060287959238) (lf 3293443)) (node (node (lf 981871590655615122) (lf 548918) (lf 981871590655615122) (lf 981871590655615122)) (lf 4362575921) (lf 52232641437727) (lf 3326251)) (node (node (lf 55528088969221) (lf 138552827412566) (lf 55528088969221) (lf 55528088969221)) (lf 7896134315035445444742) (lf 136904835916005) (lf 3490133))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 155655) (lf 155655)) (node (lf 99517413531813) (lf 16643981408) (lf 99517413531813) (lf 99517413531813)) (lf 40136939708425) (lf 16712016101)) (node (node (lf 110512261243017) (lf 3309947) (lf 110512261243017) (lf 110512261243017)) (lf 7315234829) (lf 7449862223) (lf 2056419)) (node (node (lf 117108525670547) (lf 98966650126366) (lf 117108525670547) (lf 117108525670547)) (lf 1387141674136010772) (lf 136903762043081) (lf 3449251)) (node (node (lf 51129505521685) (lf 786486) (lf 51129505521685) (lf 51129505521685)) (lf 12953567408) (lf 14967070879) (lf 3244337))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (lf 56628540153895) (lf 8560262142083443769480) (lf 1958123)) (node (node (lf 87420906365063) (lf 105562780467216) (lf 87420906365063) (lf 87420906365063)) (lf 7449468943) (lf 53331750363153) (lf 8389615675)) (node (node (lf 5838675987) (lf 12080021539) (lf 5838675987) (lf 5838675987)) (lf 3959840795) (lf 8255168603) (lf 3277077)) (node (node (lf 6375858207) (lf 15772155968) (lf 6375858207) (lf 6375858207)) (lf 55530505183301) (lf 6913040483) (lf 3440955))) (node (node (node (lf 4765048839) (lf 3408231) (lf 4765048839) (lf 4765048839)) (lf 10920940888539839889416) (lf 1695939) (lf 139104127393965)) (node (node (lf 7674638256168252850312) (lf 105563317338136) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11215908654132681342992) (lf 6107586579) (lf 68726792364093)) (node (node (lf 10256777044238889271302) (lf 11274838056) (lf 10256777044238889271302) (lf 10256777044238889271302)) (lf 68723570810925) (lf 68725987057749) (lf 3490077)) (node (node (lf 53328528777233) (lf 1597547) (lf 53328528777233) (lf 53328528777233)) (lf 125908377247941) (lf 1062975421309026468) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 3342703) (lf 40134926016521) (lf 40134926016521)) (lf 876591) (lf 14027432133) (lf 16040927409)) (node (node (lf 29139004497941) (lf 10469425180) (lf 29139004497941) (lf 29139004497941)) (lf 3557187603) (lf 990910679573217428) (lf 8389402689)) (node (node (lf 17044376608787) (lf 109963242962996) (lf 17044376608787) (lf 17044376608787)) (lf 12953575611) (lf 995415378645057692) (lf 3375401)) (node (node (lf 106113677861009) (lf 125358553464916) (lf 106113677861009) (lf 106113677861009)) (lf 98531217821735768159698950) (lf 66527500755045) (lf 3293515)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 125906229469349) (lf 15772450916) (lf 125906229469349) (lf 125906229469349)) (lf 12101532526851584983048) (lf 136904835899561)) (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (lf 15906218149) (lf 16040730831) (lf 1859763)) (node (node (lf 117108525703317) (lf 13087522846) (lf 117108525703317) (lf 117108525703317)) (lf 99517749035156) (lf 119311307448473) (lf 3383707)) (node (node (lf 51131384569877) (lf 1925174) (lf 51131384569877) (lf 51131384569877)) (lf 12953452704) (lf 14966972575) (lf 3309875))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (lf 88859811120685952352403462) (lf 745549) (lf 68726792429645)) (node (node (lf 927837190414786694) (lf 117657408552976) (lf 927837190414786694) (lf 927837190414786694)) (lf 16040468655) (lf 14027448521) (lf 16980599003)) (node (node (lf 3691192327) (lf 13422362659) (lf 3691192327) (lf 3691192327)) (lf 12819325083) (lf 14967087323) (lf 3227927)) (node (node (lf 999903581619609754) (lf 13423370312) (lf 999903581619609754) (lf 999903581619609754)) (lf 55531042086981) (lf 1876069) (lf 3309885))) (node (node (node (lf 13355835527) (lf 3539303) (lf 13355835527) (lf 13355835527)) (lf 128104447385737) (lf 1925339) (lf 1648378493627121710)) (node (node (lf 417811) (lf 116558433779736) (lf 417811) (lf 417811)) (lf 12953460911) (lf 14295916691) (lf 16980590812)) (node (node (lf 1677893641) (lf 117659019165736) (lf 1677893641) (lf 1677893641)) (lf 95509714816837451367415836) (lf 68725718556749) (lf 3211553)) (node (node (lf 53330676293657) (lf 16912449603) (lf 53330676293657) (lf 53330676293657)) (lf 8412670170696942895236) (lf 13208364209916567371846) (lf 3162439))) (node (node (node (lf 92918464454791) (lf 3539315) (lf 92918464454791) (lf 92918464454791)) (lf 1925293) (lf 14832738501) (lf 130857723298000)) (node (node (lf 46732801155093) (lf 109961632350236) (lf 46732801155093) (lf 46732801155093)) (lf 92484965266054652776169490) (lf 1761367) (lf 3162371)) (node (node (lf 10404368998033204142098) (lf 125356405981236) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12819325087) (lf 1826911) (lf 3506473)) (node (node (lf 417827) (lf 136353669906516) (lf 417827) (lf 417827)) (lf 127008023060679) (lf 66527500754985) (lf 3211601)))) (node (node (node (node (lf 106662426886276) (lf 3293533) (lf 106662426886276) (lf 106662426886276)) (node (lf 125906229436549) (lf 15772467302) (lf 125906229436549) (lf 125906229436549)) (lf 128106595147913) (lf 15638012073)) (node (node (lf 9887797121271134789636) (lf 3244417) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 4228259887) (lf 16040845519) (lf 25233924200)) (node (node (lf 99516339626117) (lf 10603986974) (lf 99516339626117) (lf 99516339626117)) (lf 3691405351) (lf 977398781112287384) (lf 3244301)) (node (node (lf 85837127663781805736230924) (lf 13087801408) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 680003) (lf 53332690051105) (lf 3506485))) (node (node (node (lf 11074183301) (lf 3342691) (lf 11074183301) (lf 11074183301)) (lf 126455515512999) (lf 876623) (lf 16980484325)) (node (node (lf 26940249612297) (lf 136349106503696) (lf 26940249612297) (lf 26940249612297)) (lf 16040452239) (lf 14027399313) (lf 2072701)) (node (node (lf 5838725139) (lf 15301640227) (lf 5838725139) (lf 5838725139)) (lf 33539064504349) (lf 9224371956933029675162) (lf 3424537)) (node (node (lf 18144022470673) (lf 14362894422) (lf 18144022470673) (lf 18144022470673)) (lf 97926681079912863791333380) (lf 13134568226422340206660) (lf 3277119))) (node (node (node (lf 22541129293831) (lf 3260781) (lf 22541129293831) (lf 22541129293831)) (lf 1044928033423917192) (lf 6241787981) (lf 1958095)) (node (node (lf 945853788618653843) (lf 126454038577176) (lf 945853788618653843) (lf 945853788618653843)) (lf 106114751766673) (lf 51132995624981) (lf 16040845503)) (node (node (lf 119307817394325) (lf 11275165736) (lf 119307817394325) (lf 119307817394325)) (lf 35738356211759) (lf 105181121517887267174711324) (lf 3260709)) (node (node (lf 88521357631641) (lf 13422559304) (lf 88521357631641) (lf 88521357631641)) (lf 56630151028807) (lf 13208364209916567142438) (lf 3375433))) (node (node (node (lf 110512261111943) (lf 3424633) (lf 110512261111943) (lf 110512261111943)) (lf 4094042157) (lf 8707854109071898083468) (lf 129757943038128)) (node (node (lf 46732801122309) (lf 125354795368476) (lf 46732801122309) (lf 46732801122309)) (lf 102266662445202) (lf 999917878962176198) (lf 3252619)) (node (node (lf 102815008792731) (lf 136351522422836) (lf 102815008792731) (lf 102815008792731)) (lf 4362592317) (lf 53332690001951) (lf 3244331)) (node (node (lf 55528357437477) (lf 126458199326806) (lf 55528357437477) (lf 55528357437477)) (lf 118211393151111) (lf 57731139051561) (lf 3391829)))) (node (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (node (lf 1368103) (lf 16644923512) (lf 1368103) (lf 1368103)) (lf 8560262142083443769540) (lf 909419)) (node (node (lf 112711552868493) (lf 86871082516496) (lf 112711552868493) (lf 112711552868493)) (lf 3154436111) (lf 53331750412361) (lf 16712007896)) (node (node (lf 6641530511650192507012) (lf 15771877406) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 4094124083) (lf 6376104027) (lf 3260687)) (node (node (lf 990879889489035404) (lf 12885688384) (lf 990879889489035404) (lf 990879889489035404)) (lf 1728707) (lf 6510321697) (lf 3473719))) (node (node (node (lf 73735) (lf 3457381) (lf 73735) (lf 73735)) (lf 22542605918217) (lf 1695949) (lf 16980484269)) (node (node (lf 82209907429036952849072140) (lf 10200834072) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416605737) (lf 6107603027) (lf 68727731888189)) (node (node (lf 5838921759) (lf 16912449571) (lf 5838921759) (lf 5838921759)) (lf 35738221977629) (lf 68725718605909) (lf 3162395)) (node (node (lf 18143888220177) (lf 15302418532) (lf 18143888220177) (lf 18143888220177)) (lf 112713432342661) (lf 130307497435301) (lf 3522881))) (node (node (node (lf 40133852209157) (lf 3211631) (lf 40133852209157) (lf 40133852209157)) (lf 483373) (lf 5167947789) (lf 16040960233)) (node (node (lf 29139004465171) (lf 138548666662936) (lf 29139004465171) (lf 29139004465171)) (lf 12953460881) (lf 1531270608053633044) (lf 15973728446)) (node (node (lf 118757994471572) (lf 12080037940) (lf 118757994471572) (lf 118757994471572)) (lf 11732417495893935570990) (lf 139103053717709) (lf 3211559)) (node (node (lf 106113677910169) (lf 136352864600136) (lf 106113677910169) (lf 106113677910169)) (lf 56630687948871) (lf 1044962122311188646) (lf 3539273))) (node (node (node (lf 110511187370117) (lf 3539321) (lf 110511187370117) (lf 110511187370117)) (lf 3020201997) (lf 7449747535) (lf 811091)) (node (node (lf 86321931657363) (lf 136349911810076) (lf 86321931657363) (lf 86321931657363)) (lf 1387141674136125476) (lf 122060220809414) (lf 3318163)) (node (node (lf 981886983818403986) (lf 1597494) (lf 981886983818403986) (lf 981886983818403986)) (lf 4362477601) (lf 12913153249393756454942) (lf 3440943)) (node (node (lf 55528894341157) (lf 15301640288) (lf 55528894341157) (lf 55528894341157)) (lf 8486430125394151096454) (lf 128108608659657) (lf 3539285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13ca355c6230d55 0x15d42794a2787b2 0xdac1384a2987be 0x223441d4a2b86ce) (w 0x28be0778300945b 0x2002518c58909ed 0x22543cd4a33912a 0x222e446888a946b)) (q (w 0x114405180ab0185 0x2ae34486d88147 0x139c31b80390799 0x133435786cb09ca) (w 0x28e635686ca946f 0x13a251dc4bd09b9 0xc0251ec11d0786 0xda41384a3f81ce))) (q (q (w 0x77c0b1436586ca 0x29062d385ce86d3 0x290e288851313a5 0x290c4ef850f13dd) (w 0x233428688ce9487 0x1b3a521ca4311ba 0x22543fa4a458d5a 0x18dc51c48019002)) (q (w 0x292644187e2948f 0x215e40a886510ad 0x6b2525c1df122d 0x200426f4a4d86da) (w 0x1c3c4358684949f 0x29461b8827090d7 0x27ca529c58d09f1 0x14a52ac9d70a12)))) (q (q (q (w 0xdb436e4a5787e2 0x201252dc58d14b3 0x1b6a52ec84b10d2 0x18643504a5f8ca2) (w 0x298633f85ba8c33 0x209c531c88d0fed 0x235430688dc94cb 0x18dc2e04a67919a)) (q (w 0x29ae30885c094d3 0x5ca416c82f1059 0x13ea295c52b0652 0x21e43fc4a6d87de) (w 0x29360ef8a4c94df 0x29962718a650b45 0x1b32538c3bb09c9 0xfc427e4a738d5a))) (q (q (w 0x1c7a53bc58d14eb 0x179c4ff46fb8df6 0x29e60f188e08e3f 0x6b253dc72d0285) (w 0x184c35041ad83ae 0x29fe169827094fb 0xc6a540c63d1471 0x13b2151c2a3053e)) (q (w 0xb741c74a838776 0x1e6e3cd831a950b 0x27ba543c2e30605 0x1cca544c977022a) (w 0x1c2c3a346ff8dfe 0x1dec41187e68e17 0x9c2399c26b087a 0x277a3a3c6270cb2))))) (q (q (q (q (w 0xbcc1864a8b8d3a 0xb741c34a8d8212 0x2a461f88016951f 0x1d1438387f909c5) (w 0xe320c8c5490322 0x1d160ef870786da 0x1df613587030ef9 0x1fe60f1810d12c1)) (q (w 0x139a549c3f109f5 0x29144804a958996 0xe1a3fcc7f9152f 0x16ea54cc2071456) (w 0x1ac41384a9b8d02 0x1cbe438872e953b 0x109a54fc56309cd 0x9c2550c42508ce))) (q (q (w 0x22343c94aa38512 0x27364e68016954b 0x1e5a540c5651501 0xc0c553c7fd105e) (w 0xb8c555c4df1553 0x142428989fa955b 0x277c28589d4955f 0x21a43fd4aaf955e)) (q (w 0x16ec26f8ab1907e 0x2ad62b18a449567 0x2ade182868309c1 0x237a55cc82f0ff9) (w 0xe745484abb8a8e 0x2af616e825a9523 0x245a55fc1e3133d 0x18b43694ac183ae)))) (q (q (q (w 0x21de43c88769587 0x2112562ca6310e9 0x2b2641c8ac7912a 0x14e43674acb8baa) (w 0x2b3e34184de959b 0x5a3bdc77b04d5 0x15340cb490f921e 0x185c16e825895a3)) (q (w 0x2b560f1838e95a7 0x2a0a56bc879111d 0x22343b44a838ac2 0x1ef256cc2450f26) (w 0x17123b5c76b10f2 0x12cc21447bd8782 0x2b76286869e95b7 0x1b6256fc6830601))) (q (q (w 0x4fc45e4ae18d5a 0x2b96033889a95c7 0x1ddc573c8710de9 0x2b9c3f24ae98012) (w 0x91a573c43d0012 0xb8c17f4aeb8052 0x2bbe43887e495db 0x1f622ecc5d90d35)) (q (w 0xc6a578c7f7111a 0x7ec2dd4af385c6 0x1c06381870095eb 0x10f438988810fc1) (w 0x136c33f85b68e07 0x1c1638287f71076 0x20bc403483b8fb2 0x2bde0fd8244900f)))))) (q (q (q (q (q (w 0x137257cc6af0d25 0x16ea57dc54901ea 0x266257ec1fb0bee 0x170257fc9a10752) (w 0x12f42794b018c72 0x122c32084509607 0x2c161ce86750ce2 0x9c2583c5030d31)) (q (w 0x122c33a4b098d6a 0x1f7641787dc9617 0x1c3439e4b0d8ede 0x2c3e0ed838e8e7b) (w 0x2392588c3a909b5 0x29bc4474b1381d2 0x29be0ed8388911f 0x1bd637b86f50011))) (q (q (w 0x103237bc70f0f35 0x19ba206c4e315e2 0x1a0c26e470f8972 0x103a58ac3030f37) (w 0x11ac3244b1795e2 0x103a324c6710cea 0x25ba58cc0690bee 0x260258dc9670752)) (q (w 0xf3a58ec9890752 0x1c343b843cf8076 0x2c7e3ef82490ee3 0x9c23d1c70d0f45) (w 0x3bc5434b218462 0x1c3638687989647 0x9aa3cccae904d5 0x1a0418d47778eee)))) (q (q (q (w 0x1f963f2843c95d3 0x1cd2592c6370b85 0x19ba3c9c793111a 0x28b43b44b2788d2) (w 0x2cae07783029653 0x2c4a3edc8690fb5 0x27c1494b1381de 0x2cbe1708310965b)) (q (w 0x23a2598c6430b85 0x1cd2599c1cf0386 0x1bbc0044b3594c6 0xb7c58746ef8de2) (w 0x24042a484dc8de3 0x1db6434876c966f 0x15bc36f4b398e72 0x2cf63868b2a9677))) (q (q (w 0x2caa584c62b1611 0x1cda59fc1eb03de 0x1ab436d473790f2 0x2d0e2a488e69683) (w 0x17125a2c12d1211 0x3ac0a94b478792 0x7ec2fb82469693 0x2d3604d80c49697)) (q (w 0x244239fc8810e7d 0xf242764b4f825a 0x2444034890496a3 0x2d561b786e096a7) (w 0x2d5e41788410b79 0x1a625acc8950ecd 0xd645794b5b8a16 0x2d7e26584f896bb))))) (q (q (q (q (w 0x20725b0c05502b5 0x29262c0843d1492 0x103a5aac6b516a9 0x1a41d48249161a) (w 0x2d8e3b88244961b 0x16e25b2c4cb09d1 0x19c25b3c3030d02 0x54a5b4c67508d6)) (q (w 0x1a41244b399672 0x2db6144821a96d7 0x28ea5b7c0e911cd 0x181c34d4b718aa6) (w 0xe243218a2a96e7 0x28aa5bac6ad0d9a 0x2dde1c4838f05ae 0x1b3434582890615))) (q (q (w 0x154c26e4b798516 0x2df6300869a96f7 0x104a5bfc65d04e1 0x2b5c41e4af195e2) (w 0x1a403188aa907b 0x2e0616c838e95af 0x1a7a3e2c8830f89 0x86c1854b838c1a)) (q (w 0x211a5c2c26d05e2 0x19fc2ea4b87911a 0xd242a98ab69713 0x223c3644ab781ea) (w 0x184c4ee488f89c2 0x2e3641788409717 0x1b325c7cab10b6d 0x181c4c44b918c5a)))) (q (q (q (w 0x212e434884a9727 0x21123fbcb870fed 0x184c4e9484596b2 0x2e1e1e985e296b3) (w 0x2ada5abcb570ff9 0x20fa55bc7fb0f2a 0x4341894b9590d2 0x2e66345830c972f)) (q (w 0x137c29c80d90d9e 0x2e442de4b9b89b6 0xc4c18681f30d16 0x1a043cb8304973b) (w 0x20fc3fe8afd105e 0x154c07a886909b6 0x1ff60fd83a9156e 0xc4a41fc1770661))) (q (q (w 0x276a5cfc02d005e 0x1b325d0c5f90bde 0x3641894ba38c6e 0x2a8e1568aa2974b) (w 0x3640868b7b11fd 0xc4c1788aa2974f 0x13a25d4c38f061a 0x1a1c36d4bab822a)) (q (w 0x1a3c1854bad8bc6 0x16ac32885e2975f 0x2ece32886d89763 0x1b6a5dac4cb1755) (w 0x1c0400442af855e 0x2ede03384128e03 0x17425dcc0a7018d 0x1f043df4bbb8b4e))))))) (q (q (q (q (q (q (w 0x2ef62d385d48f7f 0x2c2436d4bbf87b2 0x2e365c6873a9783 0x486008800b0241) (w 0x2dea424c8791091 0x16ac2ed487981ea 0x1d2e3e0874a9787 0x2c225abcb5709b5)) (q (w 0x2f1636f86dd0cb2 0x1f1a5e3c3530db9 0x2bbe1db843d15de 0x19445aa8a511789) (w 0x2f2609f899294a3 0x1a1c2e34bcb9246 0x1b725e7c6cb179b 0x2f46584827106de))) (q (q (w 0x2ea434586250d99 0x262a5d4c389061a 0x284a5e9c91b027e 0x86a5eac9e10752) (w 0x1002019c033051a 0xe741ff4401873a 0x16b61d085ac87ff 0xf421fec39d07f9)) (q (w 0xe6c1e543d18736 0xf361cd83cc8797 0x2ed21e7c39b079d 0x187431a4bb58a0a) (w 0x18ce30e86328c6b 0xbba117c1ed045d 0xe5c26442ef83de 0xee61c983b88993)))) (q (q (q (w 0xf8a1dbc393076d 0xe541f343e3872a 0xf961ca83e487cf 0xed2327c61f0c9d) (w 0x187c32643b58726 0x16a631085a88c9b 0x812101c1eb0405 0x17a45df420583d6)) (q (w 0x9be1378b04977f 0x28da582c13312f5 0x17dc5864a37889a 0x28e00980a2961b) (w 0x2237ec6fd0011 0x1be400446f38de6 0xae384802a8013 0x9aa37cc77304d5))) (q (q (w 0x1de413547098eea 0x1dce3bf82a884d7 0xbba154c7810551 0x1e3c17747758f1a) (w 0x1de63d2832a85df 0x10f2195c7a70655 0x1f8c21e477f8fc2 0x1e363f3843c8f03)) (q (w 0x119221ec7e90879 0x1fcc26444658fd6 0x1e3e405852c8993 0x14b23d2c80d0a59) (w 0x20dc2d4452d901e 0x1f8641a85a88f4f 0x1a122d4c8330b51 0x21bc34247e390da))))) (q (q (q (q (w 0x1f9e44286aa8d0b 0x1aaa3f4c8890d55 0x22543bc46ab910e 0x1e3e44a878e8ef3) (w 0x1f8a3d2c88d0f49 0x21a401547e3911a 0x1cee417873a8057 0x14b2232c82f08c9)) (q (w 0x1f043a4452d905e 0x1c8e3e087228e93 0x1caa154c7c10551 0x22043ae472b9102) (w 0x1f0644087ce8ebb 0x21723e7c8811035 0x220437c47eb9102 0x1dfe440877e8df3))) (q (q (w 0x1c522d4c8810b51 0x220c3aa47159106 0x1fce44188528eab 0x1c22379c8830de5) (w 0x220c3c047099106 0x1d8643887608f03 0x1f4a3e3c8710f8d 0x21943ab47d390e2)) (q (w 0x202e43288628eaf 0x1e223e4c8650f91 0x2194004478990ca 0x9ae432826a8013) (w 0x1f2a394c8230e51 0x208c40b47cb9046 0x1bf641186fc901b 0x1c823c6c8230f19)))) (q (q (q (w 0x1ee43ad47218f72 0x1d963dc87648eb7 0x1c623d8c7b90f61 0x1ee43c547198f72) (w 0x1ee64e480168f17 0x5a223c447002d 0xe6c00b439f873e 0x203e49680168737)) (q (w 0x5a40bc9c7002d 0xe7400b43918722 0xe861d08016873b 0x5a220c441002d) (w 0x252400b444d889a 0x208e4df80169037 0x5a417c9af002d 0x265c00b48339366))) (q (q (w 0x20de4e88016906b 0x5a429c9b7002d 0x270c00b485d92fe 0x2196465801690c7) (w 0x5a434c9bb002d 0x22a400b486d92ca 0x5e476801690df 0x114200ac01508a1)) (q (w 0x4c228400f801e 0x11460f887a68027 0x16a23d3c1f10fc1 0x110c51b45a983e2) (w 0x1ff61a487fc8fc3 0x2d9a051c00b0145 0x7ec2de487183f6 0x7ec54d82fe9103)))))) (q (q (q (q (q (w 0xb9c17287989107 0x18241e08428910b 0x2a945168882910f 0x4c00a89cc9107) (w 0xc3a444ca1f001e 0x1cca446c20f05e6 0x16ec30e827b08ba 0x194433848958b72)) (q (w 0xad41b948a98c0a 0xdce3568ae10dba 0x232e50985f313c1 0xc2a476c36d0711) (w 0x24b65c282f1006e 0xe245bc82ad04e2 0xed24a4cba9071e 0xcc0cf49658f86))) (q (q (w 0x12fc573497f8626 0x3a427149978982 0x54c59a84e2935f 0x26de2a480e91367) (w 0x19fc18981f30b75 0x28b427184db01b2 0x2b3c18049bb94c6 0x2a724dfcaa514c6)) (q (w 0xa2e36986cf0516 0x1e624e1c5030d39 0x1b724e3c2230452 0xa3c10d49c98d5a) (w 0x1a2c185830d006e 0xc324e8c6d30d9e 0x9c2496c2f1125a 0x322166c2d7059a)))) (q (q (q (w 0x7cc019824b00aa 0x49437a42d78476 0x2a6e066816e946f 0x54a54ec68909f5) (w 0x89c5dd4acf81ca 0x20fe178883e966b 0x2b9a5b3c3190491 0x15bc36c4b79824a)) (q (w 0xba43cc4b858c96 0x2f5e123831b03fa 0x2f660f681eb0489 0x5d417984d301ad) (w 0x263c1664175820a 0x1dc45b342cd914a 0x24640f088b296cf 0x524004873097b7))) (q (q (w 0x22940f288e697bb 0x374097870097bf 0x1c025f0c15301da 0x4945f0805d00b2) (w 0x2f9629d84da97c7 0x2b0a5f3c58d1391 0x18b45394be98a72 0x24225f6c5b717d7)) (q (w 0x160c4444bef86da 0x2d044e4849717e3 0x2fd60f9831097e7 0x29c1cd4bf781b2) (w 0x2fee1b689c897f3 0x243934bfd8b1a 0x16e40fe83b497ff 0xec1e64c018b6e))))) (q (q (q (q (w 0x1a2c28084710622 0x1b3c36984e709d6 0x300e26585630236 0x1b3a602c2270ba9) (w 0x29cc5f98c0788ea 0xfa45184bf38d5a 0x11d42ac88889813 0x302e3568a730d9e)) (q (w 0x20d2538c55f14e1 0x30360078013002a 0x7b40f58151048d 0xea420941518ee2) (w 0x1ec0644c0f80d2 0x1c45dc40998132 0x3b41d9802a9823 0x24da015c1fd00ba))) (q (q (w 0x304e0f581f10b72 0x8ba51bc12f146d 0x290450d4c158b4e 0xf3260bc3d307de) (w 0x67c2758473006a 0x140427340358236 0x266460cc11b08e7 0x13f260dc4cb11d2)) (q (w 0xe4c26d458b8b16 0x304441b4c1d872e 0x22e40ba84b70132 0x29ca608c9011246) (w 0x30865158c1f8c7e 0x99e1308267058d 0x2722611c12915cd 0x29cc31f8c259456)))) (q (q (q (w 0x30a606c8152984f 0x1dc402c8043048d 0x30b631f8a2a9857 0x70c0dd81cd1821) (w 0x1fcc3c24c11836a 0x9ec22c82c70c6a 0x1dfc4288634985f 0x30ce02e82469863)) (q (w 0x1f2c16383b5052a 0x18d442d88590f16 0x216613d85b508ba 0x244a618c61d1861) (w 0xd941c54c039806 0x300c61bc63f186b 0x9ec6184c398c4a 0x30f60f982469877))) (q (q (w 0x30fe16386f90f05 0x1fb2620c0270b79 0xe6460047ed8efe 0x12ac3f787c50f02) (w 0x1a0411e831a9887 0x21fc3d185b70b7a 0x18d2622c875145a 0x4ac4894c4784f6)) (q (w 0xed438087cc9893 0x3002625c393004e 0x1fcc6238c430c42 0x1f1625587ef0f8a) (w 0x310e265850109f1 0x262c626c65115c1 0x31460138152989f 0x1bcc0fe805d0b7a)))))))) (q (q (q (q (q (q (q (w 0x304c629c125025e 0x1fbc21c87f3188e 0x21fc39e84ab0f8a 0xb1a3e2c875145a) (w 0x309a62ac6ef0f06 0xe4c58c4c57931e 0x1e241334c59872a 0x99e2c08a491042)) (q (w 0x16e262dc1f3165d 0x2cd44d14c5d8c42 0x317e570864b0ca2 0x1c1a630c6810ba9) (w 0x4ac491870783c2 0x310c4f084a71172 0x2922631c2b91326 0x2fbc1c24a499846))) (q (q (w 0x308e14b831a870b 0x31960f681eb048d 0x319e31783af0e09 0x16ea5ffcbff01f9) (w 0x242a60ac247182a 0x313c4c94c698b1a 0x31b602285d498d7 0x8f40a980dd17ba)) (q (w 0x2b1c01585b90486 0x21d4439887b145a 0x25463586970b4e 0x130402c81488057) (w 0xac07484dd02a6 0x1c5439d8ab9183a 0x1fcc62387830e56 0x10bc2c0402b8f0a)))) (q (q (q (w 0x1e0c3e7802b0856 0xae2b7869710fa 0x25614d82951775 0x21cc563802b058e) (w 0xae2b78c6b0d2e 0xb1c3c2812f0de5 0x1b7c3288a1a8e2b 0x31be1b6872b9392)) (q (w 0x54a62fcc5f1355 0xc42638c05d01da 0x137406c814f187a 0xa5418d82e10d06) (w 0x30746388715052e 0x1cf43b88a63024a 0x1a5c43f88750f46 0x2e5443d402b8056))) (q (q (w 0x169c34b85b9187b 0x248c48f8c2498e7 0x21cc5638c5f18de 0x9d46398c6b0d2e) (w 0x240a637c27304f6 0xac49f892b17f6 0x265a015c56f18de 0x307426e84e3075e)) (q (w 0xebc4dd887497f7 0x2fec06e8701087a 0x21d45318c1d18e2 0x1a5c43f873d0252) (w 0x24aa63ac12b131a 0x31de49d893f184e 0x2eec623823d18e5 0x2542c0864f085e))))) (q (q (q (q (w 0x31e634b8873158e 0x120463dc4870b9d 0x1f3c3f58c7d98f2 0xb1c3c287830fe6) (w 0x1a5c4398ac7012a 0xec42dd47cf8b4e 0x207c13386f503fa 0x311c62242678b02)) (q (w 0x99c1c9842d0fd7 0x49418d812f0d02 0x1e241638297052a 0x160440e88210fe6) (w 0x21d4516887f0f46 0x1fcc6238c5284cf 0x10e439e82c70f0a 0x10446004789885e))) (q (q (w 0x1f5442d83e7188e 0x90c0fe87010f9a 0x91c03488589803 0x300442cc5b90b76) (w 0x49418d812f0d02 0x1dc43d18297052a 0x1f7443a8a2d10fe 0x10bc3c4869710fa)) (q (w 0x21fc3e782670872 0x99e34b8875145a 0x16f40a984111895 0x49437981fd00ba) (w 0x1e143f98c47025e 0x1faa21cc73d058e 0x10443808c4b10b6 0x1cf412181fd02a6)))) (q (q (q (w 0x21fc092887d0fba 0xc6c097868110b2 0x120421c8297052a 0x1f74133842b0866) (w 0x21f43d18771145a 0x31ac34b887f10ea 0x99e2b78c770f9e 0x54c21cc0690769)) (q (w 0x1e263808bff0f9a 0x1e223e7c05d18a1 0x1f3c2178529032a 0x65421587888fd7) (w 0x1d043f581730b02 0x1f3c38086f5104a 0x16e42de8399024a 0x1cf43a48c2b145a))) (q (q (w 0x31ac34b887f10ea 0x9e413a827718e6 0xac133825f04f6 0xae2b78c7705f2) (w 0x7f40a980cb0e01 0x1f3c21c42678486 0xa5413385bd048e 0x10f43e3878b058e)) (q (w 0x54a21ccc310fca 0x1e260f98243174a 0x1d7402e83b11829 0xb1c3c287830de6) (w 0xec404a8c6a8763 0x4a421c87890246 0x1cf43b88a2d158e 0x1a5c43f887510e6)))))) (q (q (q (q (q (w 0x31aa1d8c98d18ee 0xec413d827518e6 0x15e463a812b12fa 0x16642cd802b0ae6) (w 0x1ba4371856f18ee 0xec60218c6c8057 0x1fcc405881f18f9 0x52439687310e5e)) (q (w 0x2b1c0a980cb0762 0x1a5c43f88730e7a 0x5262b78c6b0b4e 0x10bc21cc0970175) (w 0x10e2397c581014a 0x1c74397842b0912 0x2f8c37a88250e2e 0x54c6388c1d01d2))) (q (q (w 0x10e60318125025e 0x1bec00f80a50175 0x1bee40e88210de6 0xcac395c3530e55) (w 0x31e417480bb0316 0x21544308777014a 0x15bc37a8bff0e3a 0x14a421d88770582)) (q (w 0x1c8c37d85810a4e 0x14a615e869710fe 0x18d4052872110b5 0x9c00f85bd0176) (w 0x1604217852903fa 0x1c8c15e82c10df6 0x1a5c43a8a2d10fe 0xe645f689ce8a53)))) (q (q (q (w 0x1cac62245818726 0x7c37a8855188e 0x104459a80bb1896 0x10ac24084870912) (w 0x49421c85810a52 0x2b1c3ee8153025e 0x1cf43918a63145a 0x21fc43a887310fa)) (q (w 0x31dc17c81490d2e 0xaf416080630ade 0x10e643a86968293 0x1c8c05d84630e0a) (w 0x21fc34b4529875e 0x6940918a490a52 0x1a5a294c06318e2 0x14a437dc73b10fa))) (q (q (w 0x2ffc0488a488a53 0x69409180bb003e 0x1cf4391812902a6 0x25f4294869710fe) (w 0x15bc63b82f9131a 0x15e4095814900c6 0x166401581490ae6 0x7e37186e90b36)) (q (w 0x16e2015c1b50709 0x2542d18c2f0f12 0x1cf45168ac7105a 0x21fc43a887310fa) (w 0xac63585a70d2e 0x2422048c2b912f6 0x24604881498b1a 0x2f740fe80270b75))))) (q (q (q (q (w 0x2b1c0a983b10196 0x21d4439873d145a 0x25f42d3869710fe 0x18c0a48c7718d6) (w 0xae44bd802b0122 0x3b406e8c548057 0x300c470409198de 0x5261c5836d1246)) (q (w 0x26ac5998ab51335 0x5260e181b50292 0x9d411e8c23058d 0x1e1c42a8c470b72) (w 0x19fc1d983af0dea 0x49426e84e30d06 0x52460e814d025e 0x1e8c15c81cd02a2))) (q (q (w 0x115462385b88293 0x137427182430cfe 0x316c123415182a6 0x14a614b82950636) (w 0x21fc3b887a30122 0x1a5c43a8a63183a 0x19445a0409181b2 0x247c48d8a2b0b33)) (q (w 0x31cc2c689230b37 0x30bc163827304ea 0x1634491471d98d2 0x244294871c8e43) (w 0x1e140a880d9029e 0x30745f186f310b6 0x1dc439e87a318e2 0x28b4092812f14c6)))) (q (q (q (w 0x24634b887f10ea 0x311a0a8c4550769 0x5442de852988b2 0x1bd438088550f9a) (w 0x10cc21687c48e3b 0x1a402e82430e3a 0x1c7634b8875145a 0x1cae3718c6313e1)) (q (w 0xb1c14b8b2f0635 0x8f40fe86f50f0e 0x9c2397c1f304ea 0xdb41b3836b123e) (w 0x1f3c38a82731392 0x91c14a8c2f0b7a 0x1e8c62f872b0e5e 0x4bc4398ac70ee2))) (q (q (w 0x24443a8a2d024a 0x54c06c86e90dc6 0x1e2634b887f0e7a 0x1c54139858d0b35) (w 0x89c61785bd0f9e 0x1c843978247052a 0x1dc43d1878918d2 0x21d45168125025e)) (q (w 0x54c06c86e90dc6 0x166e34b887f0e7a 0x10cc2168c590f89 0x1f74048871d0b36) (w 0x524092812f10fa 0x21fc43a8a2d14c6 0x24637486e30d2e 0x2441318c2f1825))))))) (q (q (q (q (q (q (w 0x21d451686e30dd2 0xd4c18d40918d2e 0x248c587890084c7 0x10ce3128c2c885b) (w 0x1c764e4859b94e6 0x10b615c8c5f085a 0x180c397c6510ce9 0x10b42c689111236)) (q (w 0x3a4433864f166a 0x298c15c8c1d17c6 0x16da216c15318ca 0x1c7439547898b4e) (w 0x2b1c37186e918be 0x1e92395c69710e6 0x1bd421e87770646 0x99c33c867f0c42))) (q (q (w 0x16f462285b703fa 0x1cac390858117d6 0x4bc092842d1896 0x1284252815318ca) (w 0x18c16082bd094e 0x5242d1849d0122 0x298c5168ac7105a 0x21cc43e873d0ee2)) (q (w 0xac34b887f10ea 0x3102015c6e30dd2 0x99c619409183fa 0x526428885b0dde) (w 0x3c009801510b9 0x14bc23a858904cf 0x263c5228a7318ae 0x1a5a216c99312f6)))) (q (q (q (w 0x91c250c76d10f6 0xac095842c894b 0x7e37486e3003e 0xae22d84610b79) (w 0x1bca239c4cb08e5 0x2de22c0c12f024a 0x16e42de86210f9e 0x30ac0158c3b1826)) (q (w 0x63404b472b8e7a 0x1e2e61b86d2831b 0x1e96188868b0d9d 0x216a3e2cac30b6d) (w 0x1df630e8c470efa 0x3f629d853d01f9 0x6323e7ca451441 0x1c5437a80bb0e2e))) (q (q (w 0x54c0658723025e 0x1364625418d8e7a 0xb1c2c087848fd7 0x1fce2cf801e8b03) (w 0x26aa405cc1b1335 0x11842db481f948a 0x15142a58bfe9043 0x2439380fd087a)) (q (w 0x54c092812f0e02 0x3f634b887f0e7a 0x1c8442cc6510dbd 0x31a462f4a499436) (w 0x1b7c3258b34965f 0x248c390836d1492 0x36459787a516f3 0x1cf456381530256))))) (q (q (q (q (w 0x10b434b887f10e6 0x2f8e29c81f30486 0x11ce4f0847313e1 0x216c19587b106a1) (w 0x148413d8c470efa 0x1cac04880e50a46 0x54c015887701fa 0xc5c18c82950e7a)) (q (w 0x21d45168771048e 0x292207ec69710fe 0x9cc5228a231456 0x127c2088485031a) (w 0x215462385bd0fd6 0xac61585390dea 0x1cf40a9812b024a 0x1dc41238227052a))) (q (q (w 0x311c42b8556831b 0x634638809101ca 0xbe40a980fd086a 0x1f7439e85390f9e) (w 0x4ac597802b10fa 0x2b1c43f8875145a 0x1c52072c69710e6 0xc6c14b836104be)) (q (w 0x1edc62385b90d02 0x18c12080090292 0x49409580e500ba 0x1dc46158a2d0056) (w 0x21fc43a87a30e7a 0x1fcc5f1842d0d2e 0x291449f40e5803e 0x39452289ce81fb)))) (q (q (q (w 0x7e00f853901fa 0x194430183ef0bb5 0x52626584ea81cb 0x1b2a0c6cc470b79) (w 0x1ba400f432b8c5a 0xd860348410803f 0x3062291c61d18b9 0x23ac4d685578996)) (q (w 0x104238acc591362 0x32c5ff472b893e 0x1fae01d839a8f6f 0x23823f9c6c70b79) (w 0x155e48889130aae 0x104a42bc06902a5 0x1b8c00f4877894e 0x23ae5fb8152803f))) (q (q (w 0x1372524c025048d 0x2cbe06e80d181a2 0x3c00a80131045 0x272424b858317c7) (w 0x18f431f8a2b1682 0x283c3718a1314e6 0x7c37489a117d7 0x1b8632886e0803f)) (q (w 0x92a5f6c3a30291 0x108a5fbc1fd00ba 0x286c60b84b70c06 0x1eda5ffc9e11172) (w 0x2f6412481530086 0x300608e88368f6f 0x1f7443e4c0393e2 0x305e29c881e982b)))))) (q (q (q (q (q (w 0x306637486e30859 0x140445581e50069 0x178260dc4cb09ce 0x29c4194c2b8ca2) (w 0x46c60d4c2d82ea 0xb7c61c86d29837 0x76c60d88ad13e2 0xe6a617c12b0aae)) (q (w 0x18fc35781090146 0x28f453884e709ca 0xb7c26586d30d9e 0x23c44808501096e) (w 0x30bc47e88ef113a 0x15403480631016 0x2fdc17c87150f6e 0x13f42c2890a8147))) (q (q (w 0xe6c1f880130256 0x29c427384e50212 0x132c4d38501147a 0x104c06c8bec8e2b) (w 0x2664034849f02a6 0x1bd43f284790e2a 0x26ac4ca89a51336 0x29142394715825e)) (q (w 0x1ede52289e088e7 0x12dc16f81e11771 0x291445c8c031246 0x4ac23981090f6e) (w 0xe643e289ce91fb 0x29144f84bb98726 0x1a403188fc97db 0x1f7438a8bed00aa)))) (q (q (q (w 0x1a5c43e887f0e7a 0x103c24f83e68e2b 0x52423983a30826 0x54c12480d9044e) (w 0x1bcc3e88bed0e2a 0x14f42a581251772 0x2f645fb86e30146 0x1dc451687dd025e)) (q (w 0x21fc43a887d0e7a 0x14e400f8c190d2e 0xacc13840a38dd2 0x1ac431f80c70716) (w 0x1b3c36984b705be 0x264c4c088a517be 0x1540348063131e 0x152e250824a8a7b))) (q (q (w 0x1c5606c831303e6 0x28c2a386e90859 0x9c4054883691fb 0x2a651182f105e6) (w 0x20dc09580a71245 0x26c0548311020a 0x26416b80c70192 0x22e40f284b705be)) (q (w 0x2a603180551202 0x2a2082c2cf04e1 0x1dc4054c7b7148a 0xb5e034869710fe) (w 0x19e431087790eed 0x5bc1a886350b6e 0x13640fb8221062e 0x54c12582490256))))) (q (q (q (q (w 0x1eb442a82d716ce 0x2ee400486f50e86 0x31c40928bd9182e 0x1cf43b88a2d025e) (w 0x1a5c43f887510e6 0x15142a4853b11fa 0xbe437480a30a8e 0x31a051c539003e)) (q (w 0x12dc16f8099185a 0x26660d88ad13a6 0x1394063810917f1 0xb7c2658a3d09ce) (w 0x22744788501096e 0x20ca04cc09911de 0x22b44e9807100f6 0x5a0b7cc1b02ea))) (q (q (w 0x1c426584e70212 0x2274478850100f6 0x155c04c816f11de 0x31c155828a80f7) (w 0x29c03884b714ae 0x5d44bf8117106a 0x242c45389ab1332 0x73c0da8b33134e)) (q (w 0x1e2a038c1cd0376 0x2774455891105be 0xb7c608409993c2 0x28a08bc1cd1172) (w 0x1b8c40f40a38b3e 0x5d64d38c0c82df 0x20da0b7c6e902dd 0x1edc2808a451526)))) (q (q (q (w 0x11cc084811d0996 0x1bec0a9428b8dc6 0xa2c3718bec85af 0x248c3458a588517) (w 0x7cc3d283110e42 0x364216854b0256 0x1bec1ba847382a6 0x5bc14580690dc6)) (q (w 0x1164382428b803e 0x4ac4bd455788aa 0x1ba437189aa8f17 0x2a6054853c8f6f) (w 0x2f7459a871d17fd 0xe8c5978579090e 0x2a407484e317f6 0x1dc45318ac7183a))) (q (q (w 0x3f443f887510e6 0x16402a8c710f9e 0x14f634b856f00c6 0xe8c2e78a4517fd) (w 0x138c33f847f08f6 0x168c07484dd17f6 0x298c563882d0152 0x21d4439887d0ee2)) (q (w 0x31c43e780fd10fe 0x1a5c031805900aa 0x1bec1ba84730a7a 0x248c3908a588153) (w 0x7c37180a881fb 0x2a60b7828b0146 0x3640b7c1f30625 0xea438a89b288e7))))))))) (q (q (q (q (q (q (q (q (w 0x7c14580a900d2 0x128412440a98146 0x1ee03d880a8517 0x27c448084cb0069) (w 0x1ec20186e3148a 0x6ec0e781c3036a 0x1c201ac0a9039a 0x2b9a038c23b0dc6)) (q (w 0x13042ab849f008e 0x136c607840f097e 0x1dc453187dd0492 0x1a443f887510fa) (w 0x7f434b807b8752 0x269403880690a96 0x1c60e789951256 0x1b8c04c8a45022d))) (q (q (w 0x1c40e681bb036a 0x307430e807a80e3 0xea443a8a630e0a 0x152c0f581fd0d2e) (w 0x2a401a807100d2 0x16da00fc0a3003e 0x5d201ac61d0c42 0x1c62ac8ae10cae)) (q (w 0x1ee274846f0ad5 0x2b8204cc6031855 0x2a62c480a38cae 0x1a5c08bc84b10f5) (w 0x25ec6348c5f0a7b 0x155e23a8a728a97 0x1ba4371878b0a95 0x15e61478a728a97)))) (q (q (q (w 0x243a30ec3750859 0x11d40078013002a 0x14bc2c4858d0c4a 0x2b1c5bc871d14e6) (w 0x1874095869710e6 0x7e00f854b0dc6 0x3122a5c92d04e1 0xe72062c0ad0962)) (q (w 0x1ba44d0461d802a 0x208a38ac01f0df7 0x2fac38a478b801e 0x17d437d401f803e) (w 0x7c2fa8beb003e 0xaec15f877a803f 0x7c374899c8df7 0x3c00988528e2b))) (q (q (w 0x2f12405c9f9002a 0x27e4613487b9456 0x22b632b86da914f 0x11d4453852f1016) (w 0x1ab460f8a731456 0x27e437189fd148a 0x176a00fc01f0e2a 0xfbc32884ff0d1a)) (q (w 0x1b9c4d447158c06 0x13ea47ec01f114f 0x2de61f88a938996 0x136a5dcc4cb09fd) (w 0x13f425d83d3162e 0x27bc28d83a909f2 0x30a40a44b1793be 0x60c3c741498e7a))))) (q (q (q (q (w 0x2f7625f84da97b3 0x18f433984690d95 0x160c2c482ad1112 0x152c32c8ae10db6) (w 0x289450f86ad183e 0x15942ae8888855b 0x27ec47e82ac8a97 0x522156c01f0476)) (q (w 0x19dc427846708d2 0x186c4448641166a 0x195c32886b31432 0x1b7c36e8bc50c96) (w 0x17dc095892106da 0x26444ef80691422 0x52615c856f0476 0x5244f78547162d))) (q (q (w 0x1a450885f70296 0x9220a4c56f13be 0x28641138b35108a 0x248247ec64b0ca2) (w 0x1b7c1b68b178256 0x28442fb814911fa 0x15bc4c889df00d2 0x52600f82ad13f6)) (q (w 0x21ec0a48c1f1449 0x7c1568a1f0ade 0x23fc5878b168293 0x20b42d14beb8a9a) (w 0x22dc59a84a7109a 0x19441c58a1903c2 0x16341b686df0c96 0xae45f5812b1242)))) (q (q (q (w 0x26444ef8a110bee 0xb3c5158bc097d7 0xdb436f4bc185b2 0x23f409589210b1a) (w 0x1a450885f717d6 0x2fca47ec99113be 0x23f45128c1f1456 0x7c4fd8a1f0292)) (q (w 0xeb42074149855a 0x16ec594824691fb 0x91a5f5c5a7044e 0x23ac1234bf3844e) (w 0x2cd4427873d0ee2 0x2fe605584f691d7 0x17ac59a84830ba9 0x23aa5fdc2270b4e))) (q (q (w 0x22dc325868b00c6 0xdb438386df0dba 0x17ac113812b1242 0x1c5443d8a1905b2) (w 0x19445b448eb943e 0x9ec2dc4bff8c06 0x19445e08bfe9807 0x23ac2c68b16981b)) (q (w 0x7c4fd8a111322 0x168a0a4c149055a 0xfbc21342ad893a 0x12cc44448eb8c06) (w 0x1bc445b4c11895e 0x73447f89a91242 0x5240e181cf0376 0x11bc1e6401f803e)))))) (q (q (q (q (q (w 0x3408484e709d2 0xf3635886cc8293 0x260411d812b16a5 0xad45e846f180d2) (w 0x2d4e60f89c915c2 0x1bc460bc6e713c2 0x1bc260cc06913ba 0x1a44cc8c190b1a)) (q (w 0x306637389e08de3 0x26ca60dc6e713e1 0x2e340a94c2781b2 0x9c431f86cc971b) (w 0x30b626984fe9853 0x30be265850309f1 0xe7a619c6e71325 0x1a4c0078013002a))) (q (q (w 0xbc432b855d0aca 0x1ab45708a450b5a 0x31ac4c985cb06e6 0x26dc473898f0dce) (w 0x48c63886f4986f 0x2c7461b41238252 0x7c3788c2f1306 0x263c5a98c328253)) (q (w 0x1a4a094c97b0252 0x4c3f54c338daa 0x29142b28266986f 0x264c4c785830b12) (w 0x2c744db88e70dce 0x4a44bd89c31306 0x1772094c6f1003e 0x180432886d90d0e)))) (q (q (q (w 0x1b6434385da84cf 0x180413386510bb2 0xc6c3d1884e84cf 0x192c1708bbb1873) (w 0x2f1261dc6d90d26 0x2d4c60d4bc586e2 0x30bc095891313da 0x30bc4cd4c1b803e)) (q (w 0x306e094801f1836 0x27740958c171221 0x310625f8be4982f 0x1bec24f84a30f1a) (w 0x1db43ed8249181e 0x17dc39a873914c6 0x127c6074c458752 0x2d9c5f587df07ce))) (q (q (w 0x1ddc1bc81f7161a 0x31c45f08a370faa 0x17dc622cc45025e 0x31461ab83550752) (w 0xd4421837916cd 0x2fac133893896cf 0x192c2e94c5383d6 0x99c36f8ac71382)) (q (w 0xe541cc8c590fae 0xd4c5b38c5318a2 0x246a2e9c3a90bee 0x2d9e50d8a1716a6) (w 0x1f6c2db8529181d 0xc6c3ce879f145a 0x28dc42a877705d2 0x17dc2d38beb03fa))))) (q (q (q (q (w 0x99c5b345298752 0x1bde37b876696cf 0x14a43bb824905d2 0x2fac0fe8a3703ee) (w 0xe02294c3a90bee 0xaec1a782490ed6 0x28dc3d5852904ca 0x17dc5f581fd03ee)) (q (w 0x1b9c5b3834f8752 0x4ac1d489b705f2 0x1e944e745298ba6 0x3640f985390a8e) (w 0x298c0a98247183a 0x1f7c3ec873d0ee2 0xf9a2e9c5f718b2 0x2f8420787d51776))) (q (q (w 0x210439e8ac70fba 0x187c01a88431072 0xea42fb8529086e 0x16ea294c5d3025e) (w 0x7ac0f88c651652 0x1b9c0958b668ba7 0xea42e98529044e 0x2462294cc170bee)) (q (w 0x284c5a9876b8256 0x1e2a3d5ca0f0dce 0x1eaa3c5ca0f0026 0xc42294c01f0a52) (w 0x26ac3458547184e 0x30ea3d5c9c90dba 0x364188868b0d22 0x225c37585471366)))) (q (q (q (w 0x7f43d58353146e 0x268c2d68beb03e6 0x2654495869504ce 0x26842fb89a1134e) (w 0x89c13389a28f57 0x14a44cc8aff0f56 0x4a4378801f1836 0x1eae2c689128a53)) (q (w 0x139a594c12b1386 0x24425b3c4cb0a06 0x2ca400f4c178b1a 0x4ac2c689189653) (w 0x14a459481289837 0x14ec41d8b189653 0x216c21e83e7188e 0x20ee2fb83a90faa))) (q (q (w 0x2432613c58d1239 0xd5c622490d8b1a 0xea42fb85d306aa 0x92415f8bd69877) (w 0x303c3ef87a30ee2 0xea42fb85d3093e 0x128c41585a297af 0x2c6441d87db0a8a)) (q (w 0x1f541d483e7161a 0x303c15d8b1e9077 0x17dc41d849f17ae 0x91a41dc12f024a) (w 0x1c0439c81fd0eda 0x494097883b17c2 0x26dc3738c3b069e 0xd3e1d485f70ba6))))))) (q (q (q (q (q (q (w 0x1e920c6c23d0319 0x14e40c6824b03e6 0x1dc4516882b0b46 0x303c3ef87d90fb6) (w 0xea4373842b093e 0x128c2d1418d8bee 0x265c5f247a58a8a 0x298c41587a5087a)) (q (w 0xf9c58c87d90fb6 0x3643ea885b031a 0x174c0a98c7117c2 0x89411383a90bee) (w 0x265a0c6c2f9069e 0x127c4d984db01da 0x20a420987a50b3a 0x1ce439b8a630fb6))) (q (q (w 0xd3c112818d0e6a 0x1c841d485f70ba6 0xbe460b8c27121a 0x306c09586e70ade) (w 0x6340958c68831b 0x1bc409485291652 0x18b429c87048253 0x6363568a730d9e)) (q (w 0xe1c1b6812b1221 0x26044ee887b05b2 0x199c1c3434f8252 0x129c60745298dbe) (w 0x2e04378c7d917be 0x10b413885471376 0x14a41b58367131e 0x17941ba83a9136e)))) (q (q (q (w 0xd9e4c1898900d2 0xd9a082c2d90209 0x31221b3c69b1386 0x21ec16c838706da) (w 0x18ac36c452993da 0x7cc5d289b28e6f 0x246c4918beb0a8e 0x21ec60f87a58256)) (q (w 0xdb434d86010bca 0x270c2948105070e 0x1cde31387369053 0x1cdc11d892d1051) (w 0x270c03485290752 0xe1c1b6876a8a53 0x1cdc294887b05b2 0x7c094834f06ce))) (q (q (w 0x305c0958980869f 0xe3c4dd86f086cf 0x263c21681050a8e 0x26dc1ba823b125a) (w 0x260c4c480690752 0x14a634d85e51386 0x1e92378c12b0f55 0x4141c3836d1842)) (q (w 0x1b342c687a48ed7 0x24b43b5862b0c4a 0x1a2c187476b8476 0x1a41d4876a8f4b) (w 0xd9c29486f11836 0x1a6c30085e51386 0x4a61a7801f0252 0x13fa1a7c105070d))))) (q (q (q (q (w 0x151c4c9436787a6 0x1bc641385a28a53 0x92459a829b0b01 0x1f7c3eb8771158e) (w 0x7f40fb85a1181e 0x7340e78beb044e 0x25ec03483a90bee 0x24ac63482671346)) (q (w 0x266c0dd81cf132a 0x270c0e789a11332 0x247c5bb889e8b03 0xb7c1c745a191da) (w 0x6ec0da85a08ed7 0x7c0948581039a 0xfa41f8861c8253 0x1686084839c8b03))) (q (q (w 0x10921dfc3bf0851 0x16b230ecaa107a2 0xc420f45ad8c52 0x42427447ab884e) (w 0x20a66038a728fbf 0x4a441dc50714f9 0x134c1cf4129803e 0x2a8632c86da913f)) (q (w 0x28e2586c6e713f9 0x7a58fc63d0abe 0xdc436d401f8d36 0x2c344ce4b298cb2) (w 0x197c36d4b778252 0x2ca4614836f14e6 0x1ab44c2812b122a 0x4a400f89f916ee)))) (q (q (q (w 0x2dde08d830c803f 0x2b725ebc6e71339 0x29c0604add8c26 0xdb40958914814f) (w 0xd3e496834e97bf 0x26145ef89f90476 0x145a00fc129003e 0x19443b41298c26)) (q (w 0xe9c31785b690ef 0xd5c115831a97bf 0x11fc23d85ce97c3 0x2f9642f864e88ff) (w 0xe541c9840b1359 0x305e2c184f6980f 0x306e32886030bb5 0x309e1d980ed09c5))) (q (q (w 0x17662ed85d90bb9 0x15a261dc50b0d39 0x21f22b4c56d0886 0x18dc365456d905a) (w 0x19e433f888e988b 0x314633d86c8911f 0x2104270cab909c1 0x223c36485b70cf6)) (q (w 0x314e3288bc0911f 0x31561ec83a9081d 0x19da62bc04b07fd 0x1c341824c598c72) (w 0x198c5394c5d83e6 0x1b4a62fcb41070e 0x1d41cf4c638c7e 0x31ae24883fe98cb)))))) (q (q (q (q (q (w 0x18dc5394c6d89f2 0x2e04515838898df 0x252c2f689549703 0x289c5c285ce98eb) (w 0x19442ed4b8587b2 0x1bbc3e183b698ef 0x13ae26684ea98f3 0x170a5c4cb89144d)) (q (w 0x2d5a63ec63b042a 0x197c36c4b578752 0x289c4008b1098ff 0x32062d585c29003) (w 0x26ba62fcc2118bd 0x16ac2ec49af8752 0xa0461845fd8bfa 0x49c09887009907))) (q (q (w 0x184c34d4c85887a 0x322626584e4990f 0x183630685070d3d 0x2aca34fc1db11d9) (w 0x169c2f48c8b8752 0x323e1678386991b 0x137a648c7d70821 0xea42714c93971e)) (q (w 0x147c29284dc992b 0x7b40f7831a8a4b 0xe241978aa2992f 0x16ac349432f871e) (w 0x326617183009547 0x326e272803909cd 0x30724dbc1c3136d 0x145c34e4c1d8a8e)))) (q (q (q (w 0xc3417987ea993b 0x144c53e47eb8626 0x27046028946993f 0xe542f286010c2a) (w 0xc02650c84b0732 0x196436f4ca3954e 0x329e4398696994b 0x32a64e586e91371)) (q (w 0x32ae32d83eb0bb5 0x294a656c20f0625 0xc4a657c4cb0a0a 0x3d4180432f865e) (w 0x32ce284815c9963 0x32d60f181df02f9 0x10e260acc150d2d 0xa3c10c4cb7945a))) (q (q (w 0x32ee16e8ad49973 0x58265ec2dd0e89 0xe546024cbf810e 0x141454a4cc18732) (w 0x330e1e084e8952b 0x331632b858f0dbd 0x29ca663cc6f139d 0x1ab45944cc98c86)) (q (w 0x333629c8a449997 0x13ea667c70d1085 0x13a2668c4f90922 0x139a669c4e708de) (w 0x144434e407b80f6 0x335e2f88cc099ab 0x1a6a66cc6570dbd 0x99c4e04cdb8bca))))) (q (q (q (q (w 0x21343ee8b1884cf 0x330430089c099bb 0x330620787d7158e 0x137a63bc5ab18ed) (w 0x337e1c9839701de 0x17f2670c6510bb1 0x185434d45fd8ca2 0x3396039825899c7)) (q (w 0x29c6265850114e1 0x132c282810f153d 0x339e1a48300953f 0x23b2674c4af0851) (w 0x198c1c54ceb83be 0x33b61b686df14e6 0x1a5a672c2dd19c9 0xfcc2124cef8bf2))) (q (q (w 0x339e1718ce699e3 0x33ce08a83c109d9 0x139a67ac5f50d2d 0x18dc1e64cf7899e) (w 0x33e6515838c879b 0x1a5a67dc4cf1985 0xfbc2f04ac5958a 0x26b466b89c099fb)) (q (w 0x13e267fc6130c02 0x134c5364d0189a2 0x1f742c98c0694db 0x20144268a271622) (w 0x33fc4e089bd0ff6 0x179430086071942 0x26b44dc83970d36 0x26d428889b1190e)))) (q (q (q (w 0x164e4be869d0a16 0x164c603cce3128d 0x2324099897c8b27 0x2740644ca18b26) (w 0x17f44e0409d896a 0x30743fa8ac719ae 0x328400f8c6f139e 0x164c46489b912fa)) (q (w 0x99a2fecc87135a 0x4ac563890d19ae 0x17f44b18cdf0fea 0x32844da8b071362) (w 0x164c4648c87135a 0x1794660426792fa 0xe4c1ca806904ce 0x26b42c988c912fa))) (q (q (w 0x317a133cc07190e 0x26e437189cf138a 0x32a22c9c2671396 0x164c4ca426784ce) (w 0x195c5a0426784ce 0x17f625786748b27 0x12bc30483c1083d 0x4340ce48c987d2)) (q (w 0x143c679490d83c6 0x26d61b58aa092fb 0x32224e0c1151529 0x1a342e049c58782) (w 0x171465c85c0952b 0x33ea603c68d1543 0x1d40b14c898206 0x32a631d85c89943)))))))) (q (q (q (q (q (q (q (w 0xcae2db85390655 0x32e61078101061d 0x107c3d5847107a1 0x3c00a88329983) (w 0x20fa66bc9ed0026 0x9c441fcb0906de 0x227a168c2db05a2 0x227e27e84f907f6)) (q (w 0x2f841aa80cb0f31 0x181c5ad4cdf8636 0x83c178830a99e7 0xb261648a7e99f7) (w 0x10a4249804b0801 0x8fc2074493883e 0x86253fcbbf07b2 0x3dc3804cff8076))) (q (q (w 0x544324d0381c6 0x341646d800f0026 0x305a442c8850601 0x20c28a4c1789a2) (w 0x171a041c15b02be 0x50437e46458c8a 0x11ec1f24d078ef6 0x3640ee815a9a13)) (q (w 0x2ae409f84df1206 0x15403388411142 0x24dc1d485d30b76 0x7c40f585e50c0e) (w 0x24cc498869b097a 0x17522e9c50b0a22 0x22860f881ed07b2 0x24f4685c6e31269)))) (q (q (q (w 0x343e1d485ba9a1b 0x24aa0f8c1f103d6 0x342c49f4d118dd2 0x345656284dc9a27) (w 0x24d268bc06302a5 0x29ca68cc93d0dd2 0x28d46534d1b8c7a 0x3476348830e994f)) (q (w 0x3c0098015101d 0x2cc610a8b30901f 0x24ba68fc1331251 0x174e34e86130ba6) (w 0x2492690c1df0711 0x24a434d8ce30ba6 0x7a2e9cd1f117e 0x24d461d88bf0c0e))) (q (q (w 0x24cc34d8ce3124a 0x14046614d238ba6 0xd4c5f34d258996 0x2e8c16e834e97cf) (w 0x24ec610893b070e 0x24f449a8d110d5a 0x192c59d434f9a46 0x344623883ca9677)) (q (w 0x344a51dc5471475 0xd3e691893d069e 0x30d2324c6510c91 0x6fc0a94c3583be) (w 0x1b0c3038c12837f 0x7ac17f869b0bca 0xd3c4938a2d154a 0x17f20f5cd0d03de))))) (q (q (q (q (w 0x2df449c41ef8cae 0x211c56e892f1142 0x24c4685893d03d6 0x342c34d893c83d7) (w 0x7c20f5c1eb0bca 0x24dc49c8bbf1592 0x184c3038601125e 0x7ac34d85e503da)) (q (w 0x21c28a41eb9a1a 0x2c420f6c15f02b6 0x77c1c645fd9562 0x10e655284389143) (w 0x24e2609c5d31a31 0x348449549398b32 0x240c64b83531826 0x24e2481c8bf027e))) (q (q (w 0x24dc31f85e71456 0x1a5c4958c6f14e6 0x28d443989350dd2 0x7ac49f893b1206) (w 0x347c49485d3127a 0x174e55384dc83d7 0x7c2481c60119c1 0x30ec45f41f18bee)) (q (w 0x24a64e18930917f 0x22fc1a78b3f124d 0x24bc0f888430e1a 0x1a6c3038613126e) (w 0x338c49281eb1266 0x7c60f589331252 0x160c68d893b101d 0x24cc5a089c90cae)))) (q (q (q (w 0x1ba44958c2103d6 0x24d40f8893d1276 0xd3e01d83ca83d7 0x34320f5c1eb127d) (w 0x1e9a0f5c1eb03e2 0xe6422841f18732 0x16a61cc85a888a3 0x32223d3c5011389)) (q (w 0x1424536480f8a1e 0x24962f38bbc917f 0x1c1a493c5e71775 0x1404464470785be) (w 0x1f862ac87e09193 0x303a494c5e718e5 0x14045bc492b8bee 0x24c62f58bea925f))) (q (q (w 0x2cd2499c2f31971 0x133c0a449358bd6 0x24de2228c0c8293 0x187249cc54f18cd) (w 0x282a49dc4250072 0x10f249ec5ef0bea 0x2bd249fc53b0a8a 0x5461b49c58b4e)) (q (w 0x2a9e5d08c7494db 0x2b5e56b8ae51199 0x2b962f38cb71389 0x2c4457acbe91101) (w 0x1a5c43a8a63145a 0xec43cc4b358be6 0xbfc14b831d0196 0x1c3457982450606)))))) (q (q (q (q (q (w 0x89c17187a30ee2 0x9dc17f479983d6 0x1dc43868799048a 0x9123ccc22705c6) (w 0x17ac04a82a50dee 0x1bf237bc935044e 0x16ec01383b10196 0x1da45528a2d0606)) (q (w 0x7ec2d3826705c6 0xc0a59fc1eb0bd6 0xb8c38687990036 0x1304342479984ce) (w 0x311c37e83b50d4a 0x225400e840708ba 0x1e6442185bb0b72 0x2cfc12382450082))) (q (q (w 0x1dec37c87cb10a2 0x17ac2ea8bfb04ce 0xb8c37b85a7044e 0x7ac49a861f03f6) (w 0x1aa426386848def 0xed44cb8684898f 0x1f9461887c70d4e 0x25923e3c1eb08ba)) (q (w 0x131c34286ef097e 0x9ec37b87c70d52 0x16ec2dc840708ba 0x2fec13387991086) (w 0x10412289350c3e 0x89c2f585d5048e 0xc0a263c1eb0b4e 0x2bc426d46858402)))) (q (q (q (w 0x225625e83a90f8f 0x25961148059048d 0x274259fc1eb18f1 0x231a5bcca4719c6) (w 0x2efc4ce8c3b003e 0x26844a2897b044e 0x266457f89bb108e 0x181c30989a31342)) (q (w 0x1a6c2f286150c02 0x2e8c34385c29743 0x267c5d0899a977b 0x2de65bc85390ac6) (w 0x16ea3fbc7f7177d 0x2b1c3ed8b9514fe 0x12f458887f50ff6 0x24c0c84a7f8b4e))) (q (q (w 0x5b44cf8b3310ee 0x214442d86ef0e32 0x7f40fb8c310c6a 0x16dc22c847b07ba) (w 0x2e544958b190b76 0x26bc07487fb0fb6 0x29fc4ce8c3b118e 0x23a435b89950a72)) (q (w 0x18544a285e516f2 0x18044d185a71332 0x26844cd861315fe 0x1f120b6c1eb0c0e) (w 0x231c4d787fb172a 0x169c53f899d1876 0x6442a4899e8323 0x23a44cd8aff02da))))) (q (q (q (q (w 0x18544a285e516f2 0x181c4d086011346 0x1b4a0b6c6131332 0x270c4ce419188e2) (w 0x3354463816d160a 0x11bc1a7416d82da 0x5b60b6869a869f 0x2c4426f8d03127d)) (q (w 0x333c2dd445983d6 0xc7c18d47198606 0x2ba42e8431d863a 0x173a14dc29b052e) (w 0x24d44a8431f87b2 0xc7a3e2c9871402 0x1ab437049958b4e 0x2ba65078be28dc3))) (q (q (w 0x7ac0a980cb1895 0x49c1ef8ae69667 0x15fa573c1eb09e6 0x16825bcc781103a) (w 0x134427f45a1823a 0x10f429f84da9743 0x7ac3808b3f17c7 0x1bbc39280f897d3)) (q (w 0x11f42084beb83d6 0x812606c3d51606 0x4040af4c0f84ea 0x30de16e82509827) (w 0x2e02633c6e3143d 0x189c5bf4c739446 0x21ba63ac5e316ff 0x22d4009800f002a)))) (q (q (q (w 0x4e40a08bea90df 0x28b443848b58266 0x1a5c43f88750e1a 0x22340a44c7981de) (w 0x14427e41098212 0x223602584fc8293 0x28ba644c7d507c9 0x7ac4e34a2f85ca)) (q (w 0x1bbe0f586ee938f 0x1bca004c1eb0011 0x7ac4cb46f383d6 0x1c060f58700932f) (w 0x1bf237ac1eb0de9 0x7ac3bd46fd83d6 0x1dde0f587768ef7 0x1c2237cc1eb0df1))) (q (q (w 0x7ac135470983d6 0x1cce0f5873284d7 0x30fa37dc1eb0df5 0x7ac0914c3f83d6) (w 0x312e0f58c4a8247 0x28da3bec1eb0ef9 0x7ac6424a3783d6 0x325e0f58cde990b)) (q (w 0x340a442c1eb1109 0x7ac6834cb783d6 0x32e624e867683d7 0x337e46e850513f5) (w 0x337c281851111a1 0x278c28588ce99bf 0x3fc08589cc99c3 0x340e37e877a81ff))))))) (q (q (q (q (q (q (w 0x338634a8cdf19c1 0x341e4f084a71171 0x18d2685ccb70879 0x169c4e285b908ba) (w 0x1bbc3884d0d83f6 0x80c37e87588e23 0x322e2d38c8a8407 0x54007801310d1)) (q (w 0x12cc3374d13940a 0x1c0421e4d198c7a 0x127c1ea840a9a3f 0x14bc24b8d049a47) (w 0x291423a887b1682 0x307c46d8c2114e6 0x349e23781909843 0x67a694c1fb0605))) (q (q (w 0x223452b419f8522 0x32dc22842918292 0x29ea695c3d907b6 0xfec2ef4a7b8de6) (w 0x32c5f545df8466 0x15d42b887e49a5b 0x32c619f8cb09a5f 0x384698c3a51a3d)) (q (w 0x12f45b884db01e6 0x1762699c3db07aa 0x18a631486270c02 0x256269ac68115f9) (w 0x12f468a4d3785ba 0x1c345318b149a73 0x1a5c58ac87f10ea 0x189431586cc9a77)))) (q (q (q (w 0x34f610f85e28d9b 0x34fe36686e31445 0x14e42a386d31445 0x34fc6894d418c4a) (w 0x287c227844b088a 0x1b8c6894d3f8c52 0x287c227844b088a 0x35162fd85dc9a87)) (q (w 0x2eaa6a3c1fb0495 0x329c18d4d498d22 0x1f943e983e49a97 0x33d45b1887e8fa7) (w 0x2e7c088815a96c7 0x142c6338d129a9b 0x288c227844b088a 0xdb42c84c678d9a))) (q (q (w 0x1cde227844b0e6e 0x353e34e8c6798ce 0x256455382270515 0x15403a8073131e) (w 0x287c60987b902c6 0xae46a68c671a9e 0x1ee669f8a170706 0x17bc17182271a95)) (q (w 0x288a609c353131e 0x304c69b46cd8d9a 0x1ee44ba8d3f142e 0x304c34e8a1e9827) (w 0x319e1138af29827 0x1c3a69bc4ef0e6d 0x112c222862705be 0x34dc40585090c4a))))) (q (q (q (q (w 0x304c227844b088a 0x1e8c633898e8e1f 0x285c1a9869710fe 0x225269bc9590bca) (w 0x19c5748d41094e 0x181c4f68d1313f2 0x287c288850b1716 0xb7443789591a6e)) (q (w 0x113c225844505be 0x304c3dc89751a7e 0x263a387c70f0bca 0x34141b6891f0256) (w 0x1114225844f0e1e 0x189c31586da888b 0x89c1244445888a 0x113e52e8a268897))) (q (q (w 0xf2a387c7011911 0x33fc2e047b98072 0x40c0b048958b86 0x15042a887e4923f) (w 0x138a50fc6f517d6 0x13c44924a5d85fa 0x9f414285b89827 0xf8c38087d49913)) (q (w 0x34de1d489c499ff 0x2e2269fc1f90495 0x1c440354b8987b2 0x1b9c5398a2280d7) (w 0x111622289a70c4a 0x2b1c388cc610635 0x1a5c43f88730f46 0x11145024a23844e)))) (q (q (q (w 0x25d407789b2888b 0xea40e7801f00d2 0x1a41254c61941e 0x13ec62b815c9a97) (w 0x353e02884fa9a9b 0x2e265198ac71711 0x19c253fc5f114fd 0x354622286250c4e)) (q (w 0x1fd45198ac71709 0x27746a084bd1622 0x335428989f913da 0x35442f2862b1876) (w 0x1b6a5c2c69d0b4e 0x13bc313862b0e6e 0x25d45168d368e6f 0x1274495801f0fb2))) (q (q (w 0x27b430a867312b2 0x27e441d850313ba 0x1a745c288db0e6e 0x179422286250c4e) (w 0x18a450b85af1aa2 0x181c5074445940a 0x136a222cd51088a 0x18544ac4625897a)) (q (w 0x1a0c51346299aa2 0x21343d188070636 0x263c1138bbf109e 0x1b6c36c83530ade) (w 0x2e2c31486270c56 0x285c4fc8607141e 0x236a313cd510c02 0x2e2c6a08c611876)))))) (q (q (q (q (q (w 0x11144d3862909de 0x181c31389c313da 0x57a222ca051aa2 0x1b40b14627821e) (w 0x18a60fd82fe80db 0x137a315c04f07fd 0x11146a147378752 0xb9417f44458d9a)) (q (w 0x236e174831a8d9b 0x24ae07783a9137d 0x92a4acc6fd0df5 0x12b24bac1f7057e) (w 0xecc2dd47ed8fda 0xf84492498f83fa 0x89437a42298452 0x4c438043e18eee))) (q (q (w 0xe9c20549a7824e 0x46608c8b50874f 0x1bd24dfc6790ba1 0xa942e849dd8282) (w 0x8f417f49ed853a 0x142465f49f995e6 0x876305821c940b 0x7ec2d38799048d)) (q (w 0x189e0f186268f33 0x2c44507c3a914c1 0x298607b86f4942f 0x12f427980451a59) (w 0x99c34b88731466 0x6c0fe824a96a3 0x2e2e59f84da970b 0x10f41db851f17b9)))) (q (q (q (w 0xc9c3c74bdd8f9a 0xebc41084da864f 0x9a43ba886a9043 0x120c32742698c46) (w 0x24a411e8bbb124a 0x25442d8867188e 0x1f341db8be298c3 0x32fe290886a97c7)) (q (w 0x10f457383df18f5 0x12f44d3800904d2 0x1092573cac71466 0x10d42aa4c7b8a32) (w 0x350e37489869a83 0x9a262ac06918a9 0xebc26d4d518c42 0x4e430f8d1e9aa7))) (q (q (w 0x4cc6a14d55926a 0x28242d789d09a87 0x137429c853b0a7e 0x12f434b887514c6) (w 0x16ec62d886a93a3 0x28b443984d90a42 0xbba62dc0d910ea 0x3302193c67d064e)) (q (w 0x29cc24e838b0cd6 0x24244c085a303b6 0x14644bd8bef130e 0x135434a8c5b11ce) (w 0x21f441685af09de 0x28cc25e84f307a6 0x21aa62dc69710e6 0x264c29f86a5064e))))) (q (q (q (q (w 0x2744074814d18b6 0x263c41086fd15ce 0x52c25e85a718aa 0x298c4398d4305f2) (w 0x21f43ee8875145a 0x4b409881270d2e 0x298c66684dc93a3 0x315634b84bd10ea)) (q (w 0x26ac62dc547133d 0x264c2a389869983 0x21d453184dd18aa 0x8ba62ac697097a) (w 0x350e123824b052a 0x3b4379875f08e6 0x274462a814f024e 0x1a5c43f87710262))) (q (q (w 0x315638388a493a3 0xbe4292812715cd 0x21cc563822913a2 0x28b42d38821131e) (w 0x12f434b887514c6 0x2b9c2b889869aaf 0x263c4108d5701ba 0xbe425e85a70452)) (q (w 0x2b1c43a8a2d14c6 0x2b9e4e8869710e6 0x13742ba89a7127d 0x1a5c43a8a63097a) (w 0xecc4c689871aaf 0x21d453184bd09be 0x53c6a14d598d2e 0x1dc409886f30ebe)))) (q (w 0x356e06e80ed10fe 0x356a6aec7b7133d 0x27445738d5908e6 0x11cc2dd49d18d2e) (w 0x298c1c9839909be 0x4cc4e84399945a 0x12f434b88750732 0x4739286))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,702641815212294172),(15,8412530502476195242009),(21,13134550210374026240036),(25,125355601207437),(26,1603340298196131908),(53,178283313818643190094904737796),(54,972865490711093383),(56,76472749440406651670102080),(61,76170370389032406965518484),(65,74961296977421648721510545),(72,107598382910851807147368453),(74,13208337187768912715823),(76,127007083511974),(78,7563957791726800871560),(81,16980361423),(83,53198639737299335484866695),(84,16980304079),(85,15973728467),(98,7637744768021773295756),(104,1531274456545263635),(114,127008761372873),(126,9298285031266909650974),(127,9150292209824074612856),(130,128655813984433),(132,7969952816526467080339),(139,3088743),(140,8449599696438547423365),(144,954848893111279751),(145,983009019136208714960300400665),(148,9187528006731908677784),(164,999917878961823879),(168,11953868506667541897220),(182,1139547607808778304),(183,12147916837),(186,981897982156210240),(198,15385724025360874119236),(200,139102986543301),(207,8744747577974843482260),(214,7010478906672380321934),(223,10330307299411780313096),(245,2150150839503328814783444000325636),(246,74961296977426596993638548),(247,127557242003632),(248,222108194734179),(257,247607956756593339174915981316),(258,10773348927599370608644),(270,8596993480850920480900),(276,108203325431501441642864647),(279,10847144912193109417990),(305,1396220891536703526),(307,67),(308,1022659368979730199605074624530),(309,1806001728584532012),(311,8781695134059420057773),(325,4464580466589988864008),(328,8191327264457542975623),(333,886458763716739078921877053478),(337,1396146124410445839),(340,130870278536229392593764366),(342,12987449133546267705376),(343,137451705606319),(356,1053948428160475305),(358,869296994542600208),(360,8633891475346074869905),(363,4464580457792821952520),(375,14905230450026009223186),(398,1396149423549374502),(399,108202919607636519910301769),(403,68629589608636693250689688603432738834),(405,881489781753121847771413585988),(407,8633945520740693663892),(423,995412079304810661),(432,99135754491495030974652441),(434,1053948428495978655),(435,122060220809287),(436,972883633055670408),(441,1139532764401844382),(450,869291495843610654),(456,80273342496835),(460,126037194884609666609463363),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,99135754586074471910154310),(472,1612345848116297735),(474,11953868503918762827780),(475,11953940561512800755716),(476,11953940565911115702276),(479,70125667467949770584162437),(485,954875284611965060),(486,16980418747),(487,1026937276696404133),(488,1026937276964839556),(496,17613609726801645310645872814238875652),(497,12027664488512367419398),(498,12027736546106405347334),(499,12027736550504854511622),(510,963883583378350214),(511,1035941177416278150),(512,1035945575865442438),(518,227806659853984634505198206984),(534,118205822009398),(537,139104127295679),(540,20737630312),(542,15053020595190753755202),(544,112709740839044),(546,235),(547,113809252466820),(549,89464348038150891925479432),(550,120406322233476),(551,13245226167367962869833),(552,224307217989731),(556,3791270980257251462960290220463081835398078470),(562,129661279064764051601522700),(569,3671532122687995655528079535030297),(575,13208337187768711651407),(585,591805464962424588981524570308),(592,19932323944),(594,4464580462741496823816),(611,59488956659663841706005026728650768388),(612,15052948535398095282194),(624,15827720793143261036564),(629,990912328840544404),(657,1603340298196131876),(658,1531276106215890964),(660,1134960438653132854),(661,1270082716897075218),(662,129661795582611912733114394),(670,24093073512),(677,9335169515514481582200),(683,16980353229),(692,138553297895580),(694,3088737),(700,16979959973),(704,70730204196258027646017668),(709,972895730905170079),(713,16980238526),(716,16980435134),(717,16980123839),(720,959376134184804486),(724,213861857525859),(726,15436906723),(745,1391662868097286164),(748,1121527164670107874),(751,8560329705974398263431),(766,13171430182774224076873),(774,136904567349449),(780,136903694819497),(782,574473094970082794893887996036),(786,1531274456680013892),(787,972894630453682329),(788,11363649245956354228265),(789,1035941177416278159),(793,1639370194458083372),(794,1639378441399271468),(802,8449626711987856973988),(804,76170960756910256521871532),(806,201218077802574),(807,201218077605934),(834,11363649242107861958661),(847,12953313437),(853,1819522427433730106),(870,1387141674538803236),(880,139103724880062),(887,1751936540138848260),(888,15348127970173423058976),(889,1769950938648330244),(890,1787965337157812228),(891,886396201694690895436865437737),(892,1751958533056086060),(893,14905446628855839596585),(894,1823994134176776196),(895,3318039),(896,1842008532686258180),(897,9924825742699498405954),(898,126034501659974905484714052),(899,12953313425),(900,1769972931565568044),(901,3514653),(902,3547445),(903,252563344724350999821138575364),(904,886458763716739087169086742566),(906,127008492937417),(908,257522057164172478927826354196),(910,16980361409),(911,1026887242541228128),(912,1135029716073283614),(913,3547409),(916,3318037),(917,99135754568059523376398344),(919,127558852673712),(921,262470492037476332793191841836),(923,12544240880419607224340),(925,3514649),(926,3547417),(927,3186971),(930,106114684543129),(931,16040542380),(932,3547421),(933,3547423),(938,3219749),(939,3285285),(941,3350821),(942,3186983),(944,3252519),(946,3350823),(949,12953321617),(950,3481897),(952,3547433),(953,126941269622481847775969294),(954,14757656497436332810258),(955,1783483730447679532),(956,124826092160020613624643610),(957,1819512527466643500),(958,37480722140567033904218156),(959,14352044320389790793794),(960,14499618272979467206722),(964,13134568226422474448964),(965,8412697195593711370340),(966,14942340130748496445506),(967,124826092304153396034289690),(969,2531609),(972,589428548463732511108972005697780283940902),(973,1531274456545517588),(977,3547447),(978,138000857333908),(979,1031445275377049801),(981,8560262142083443769477),(984,3350845),(987,138551350992993),(988,954875284611965077),(990,8560320698775009566884),(991,3547457),(992,3187015),(994,13208904677056693706848),(995,257519336601526065335468851208),(996,3285317),(997,3318085),(999,14764965995),(1001,2150187984958800258232302042628102),(1005,3481929),(1006,3514697),(1007,7969952822025031950483),(1008,1139531116745236680),(1009,1878068121400131634),(1010,14610298737421724516418),(1011,1801508028924248122),(1012,1837536825943212090),(1013,108314043252870),(1014,262472305868950137102397882384),(1017,881451090740431394915691765796),(1019,12581143384562709635110),(1020,544742282195181600853513895964),(1022,309515538334606165947242061853),(1024,255046176938135870873455444041),(1027,3514711),(1029,981902380337037398),(1030,3318109),(1031,1031441426146336915),(1035,80273342496875),(1037,756685010740740136),(1039,120959164973120),(1040,881516070503235683983752314957),(1041,1026900988382969956),(1044,16980590797),(1046,3514721),(1047,900800198816596040),(1049,954843394345042004),(1050,864771401797632064),(1051,1134987379439861884),(1053,16711868617),(1054,3121509),(1055,6899897530768982007965),(1058,2941225),(1060,3449191),(1061,3481959),(1065,963850593599782998),(1067,10330505466592283009044),(1068,15503966398),(1070,80273342496822),(1073,1035908187637710950),(1074,684627416702812184),(1076,80273342496864),(1077,1860053722890649650),(1078,810728206269186100),(1079,981897982155816976),(1080,881506399244266231986032812052),(1083,99135754568056224505602065),(1084,12544348966810663952413),(1085,128657760198828),(1088,107598382910851808959569961),(1089,126034354072493372836585513),(1090,51177427936563469212387987540404125700),(1091,8449581680390435315848),(1092,1117012568181407864),(1093,3416445),(1094,999917878961578119),(1095,63140865368410444705342629295335899156),(1098,71335183677961894102401192),(1103,1040453574210543748),(1104,869299193499607193),(1107,1116998269093740641),(1108,129757875667113),(1110,16778911934),(1114,26296571794562482897592324),(1119,1040449724912705683),(1124,1031442526463713481),(1125,9298185943824139755625),(1133,1396149973305188390),(1141,8523368657784785150088),(1142,12953321631),(1150,99135754586070623149162501),(1153,16711999714),(1158,8117436686676624883865),(1159,711649014467035166),(1167,972894627769245832),(1170,13208413748962578186278),(1171,13208413752811003355174),(1172,544994935452770340),(1173,126034243319974085320417305),(1174,125356876406952),(1175,118211795820679),(1176,31133566403654604560826376),(1177,1031423831812808851),(1178,13208364209366676987945),(1179,127007351972033),(1180,15385147564608570695757),(1181,574473094970082794893888102536),(1182,1035953266741813289),(1183,123314344747336099095494722),(1188,76473192193778621430956192),(1196,2150098845719447346883892655210500),(1202,89464348038143194538647559),(1210,89464348029149190027550728),(1214,8449599694788474871961),(1215,68916889100670197430460564),(1223,107598235323386772274356229),(1226,108202919607636520111628361),(1227,262468981064678267941168398340),(1235,1842020080779730948),(1239,102762421323924269040902169),(1241,27808430103891370167140360),(1242,16778797231),(1243,3579051193653321211912),(1245,126037194884609667079249988),(1247,13208422760010325221414),(1248,990910129817165977),(1249,16711868629),(1250,107598235332395619655786537),(1251,2150190453584585897409895756611588),(1252,16980361406),(1254,1116972980930379896),(1262,14647106643980540067844),(1270,13208337187768711503919),(1276,6288309566936781686715703032684585),(1282,968384432145899668),(1287,107598235323379625314820132),(1291,881516070503235680685217357860),(1295,144295177574126863061208438789530416365572),(1297,36573843430019112808931369),(1299,12618036868861838114889),(1300,12618036870511105556559),(1301,128655814025388),(1302,3416421),(1303,11363577188362718978073),(1304,972895731106570438),(1305,3383639),(1306,3383607),(1307,1787965339640995844),(1308,16980476124),(1309,12544348973408069525524),(1310,7969952822025367494789),(1311,11363464594523139842073),(1312,13208364209916567396422),(1313,977347095474798616),(1314,2072796),(1315,16980418780),(1316,89464347758918367367462917),(1317,869283249036984350),(1318,869282149592932494),(1319,1544781406935744532),(1320,1053969321297281183),(1321,118761685926047),(1322,977365238222078024),(1323,7933005266489204342919),(1324,137453853221023),(1325,137453383458975),(1326,102762089250996398223433765),(1327,16779108542),(1328,119989023840511190087385094),(1329,3416405),(1330,240188780772708476631948460052),(1331,8596867351469420511256),(1332,1139538264443338948),(1333,8707894651363880632489),(1334,8634058124478226407589),(1335,106115624067229),(1336,1139528917520589001),(1337,2072812),(1338,999917878962102407),(1339,972895730502197383),(1340,7121168378863580069916),(1341,19949268407122526182883332),(1342,16711876809),(1343,255046176864326375480163336233),(1344,16980222109),(1345,7969952819276588228756),(1346,12953395360),(1347,1387138925356941332),(1348,9150274193224595308596),(1349,118760678555720),(1350,14295670931),(1351,12953567401),(1352,968384434159108228),(1353,118761685950662),(1354,1062977070777917636),(1355,120956749053980),(1356,8633945520741767520421),(1357,1270064574955225115),(1358,138003206561990),(1359,1139528917520195737),(1360,70126147164355531113824388),(1361,1126026915805282482),(1362,3416373),(1363,1035937876733272169),(1364,1535756613347213332),(1365,25692699239112873404039188),(1366,25692699239113973116993556),(1367,977365239832690760),(1368,2924885),(1369,257522057164249056065618214932),(1370,16980287645),(1371,128150748948012475185659933),(1372,3514709),(1373,9297843613625530097688),(1374,1044941227764777096),(1375,725165861937872960),(1376,725165861937872926),(1377,16980344941),(1378,22885113960),(1379,3383655),(1380,2941285),(1381,13171443699621292458022),(1382,16980590685),(1383,10330320812410021150725),(1384,703187724824897537175839735820),(1385,905329639316308104),(1386,106114684526745),(1387,900803498021822473),(1388,11400556238304780271652),(1389,8560262140434176311432),(1390,16711852233),(1391,1387154318989631508),(1392,16980492510),(1393,711652309847171096),(1394,4464575992129231691817),(1396,1026940575633997924),(1397,89464347885020807342129157),(1398,1387141674270367780),(1399,2150183033198643116711202311913476),(1400,12581147876616525348872),(1401,1396149973036736550),(1402,881489776366659063049282297897),(1403,89464348029142593159110694),(1404,1139534965237235890),(1405,12544222866021097578525),(1406,107598124629397786098835497),(1407,8412616123095850721344),(1408,1044961022799618244),(1409,1540282755446382662),(1410,105558955261977),(1411,136904768676053),(1412,16845750444),(1413,1071984268556165296),(1414,1135024760351801409),(1415,106114684543133),(1416,12544240884268099321929),(1417,810733700538114069),(1418,13909259409475521249300),(1419,1116979577059991577),(1420,99135643779503741924089881),(1421,8412616116498780954676),(1422,1026930671908069430),(1423,16980287693),(1424,8634116660276118233255),(1425,11363577185613537116185),(1426,1139538264443338916),(1427,1071986469257322701),(1428,16778649759),(1429,11363577184513824161817),(1430,8707786537483153735825),(1431,1531274456545304595),(1432,9335097462319832539309),(1433,5679282685921314877181950060199942),(1434,5131749241741892940382403631161385),(1435,841875394796636959252603879444),(1436,1337586683192967176),(1437,12751593567),(1438,15975263202941212065817),(1439,247610980104290664207699984388),(1440,16980492478),(1441,702614874425565238),(1442,86867257507865),(1443,8560320698775009263749),(1444,10330415389651463372805),(1445,89464237222577360865640456),(1446,62870636653085369849487502),(1447,900806792731754521),(1448,20106683039604657009802977272479784964),(1449,139103926206623),(1450,130856783405215),(1451,267426484283608800526548410404),(1452,1121524414547656776),(1453,136904768675993),(1454,11437274089915827929119),(1455,122060287959253),(1456,87971199090697),(1457,36573843420999817516859428),(1458,972895731307806868),(1459,1121517267924459668),(1460,130857454641328),(1461,89464347903039054343880729),(1462,1026918033095172228),(1463,702608274738061333),(1464,12544348967910376710164),(1465,2040037),(1466,1139539363954696352),(1467,117110136520861),(1468,262472306053458110236139733022),(1469,12544348966810663755796),(1470,2040039),(1471,131407143190700),(1472,15705055392),(1473,136904567357641),(1474,89464348029139843910115333),(1475,1071983720075149383),(1476,124825428261900238379884582),(1477,462800636228615779887016488839898437042180),(1478,1607802660835196936),(1479,12581165904211053658180),(1480,16980590701),(1481,136904834842678),(1482,3481957),(1483,99516809453721),(1484,16845807764),(1485,12544925480339727073348),(1486,107603732813436196976631876),(1487,12147826821),(1488,122060489285830),(1489,16980590821),(1490,12148047893),(1491,6896633338210592205112012689809490),(1492,1139516820744831124),(1493,7969952822025031950489),(1494,1071983718196297894),(1495,15235195044),(1496,127008962560166),(1497,16779108574),(1498,968391031027835033),(1499,99135754491495030840434705),(1500,122060220833990),(1501,13208364209916567396390),(1502,1139540463667945636),(1503,13208332683068834390054),(1504,130857588760753),(1505,1071984270167023814),(1506,122057536143519),(1507,16779034687),(1508,138546787311647),(1509,138549069316183),(1510,1130533264211607716),(1511,9335115476717939490980),(1512,1053964370273730719),(1513,126454441230423),(1514,9298185943824139460677),(1515,963875881762955350),(1516,8376937252090876889603288491859989),(1517,8412584580857035210768),(1518,555397317154975466006884425784626829082628),(1519,107599010100150317097787465),(1520,11437445232199360462895),(1521,4549814825290597214354594864633513172867235844),(1522,215511728767022),(1523,139102650622015),(1524,31058303734152935824407730688187686110136752979972),(1525,163423802254450952530827460612),(1526,120960507150420),(1527,106115690315806),(1528,9150589481488167305336),(1529,89464348038150891455676424),(1530,99517748903973),(1531,89464348029139843910148101),(1532,1071978771602137286),(1533,13208332683068297371689),(1534,139102650900639),(1535,127007351972016),(1536,76170185763930494244798588),(1537,107598235323386769858469924),(1538,108202698242201285109932073),(1539,70126147096801536703266948),(1540,972895731106570441),(1541,1139547059462455416),(1542,846850122625723134857041223688),(1543,10773348927599706152964),(1544,1117012568382709880),(1545,108203325431501442180112422),(1546,22079807592),(1547,120411020517574),(1548,1135017063770292289),(1549,127008761258182),(1550,1531292599292960835),(1551,2072749),(1552,139101174169624),(1553,11437229051170506792998),(1554,1139539363484934316),(1555,12544240884268098854917),(1556,1139548160383205550),(1557,127558852591782),(1558,122060220711059),(1559,136904097587413),(1560,37480722203628425615786028),(1561,1017936125426655410),(1562,8633945517992719933593),(1563,869287647956467848),(1564,1616826354777866278),(1565,16711868569),(1566,3088741),(1567,32038895664264827462058000),(1568,1531277205727518788),(1569,122060220833993),(1570,139105000005852),(1571,1639378441399271473),(1572,954849988058734617),(1573,25390246441303524251942918),(1574,16980435166),(1575,139103119917110),(1576,14020088505352483135548),(1577,128658364178609),(1578,106113542832144),(1579,1035941177416278153),(1580,1044961021591658672),(1581,864759854173691968),(1582,15975623494759893843988),(1583,16980459713),(1584,67797889194714520402310277521419411497),(1585,16980345005),(1586,7785431306752970793092),(1587,11437445230550093045801),(1588,1004420927289032734),(1589,1035950523265114246),(1590,69521204589670402100879494),(1591,2072805),(1592,10330559509787811454981),(1593,138551418421372),(1594,8523413684433733386406),(1595,127558852845766),(1596,299614134341569299140057571353),(1597,5030612050569196355788775116439688),(1598,1044961022799421613),(1599,137454860181726),(1600,1062977070912282788),(1601,37480722203628425615786021),(1602,262470492369526738817313349636),(1603,2040009),(1604,13134550210374361653293),(1605,257522661737839327822798422036),(1606,31133566480230643780583444),(1607,12953567407),(1608,15200585535083281694728),(1609,267426484283635822124312592404),(1610,12544240884268099248148),(1611,3456759802610970310560007358970267057571020804),(1612,1387141674270367764),(1613,990910679573217413),(1614,1121513969188143256),(1615,16711753881),(1616,972888031169290375),(1617,1535760461839351828),(1618,14899724463),(1619,20871848040),(1620,1044961020786090148),(1621,1044962122311262409),(1622,125906229469332),(1623,118211795476633),(1624,11363577191111095369757),(1625,7933005263191407755400),(1626,8043649699386536173714),(1627,15089819494550180372486),(1628,129757942775889),(1629,106114214764697),(1630,106114214781081),(1631,15237452008780970213426),(1632,1135012665455452224),(1633,8449581680390569533588),(1634,13893091487),(1635,15368945731),(1636,16980418733),(1637,16979976351),(1638,2072669),(1639,2924853),(1640,118761685926095),(1641,972894631594926228),(1642,16711852185),(1643,981901280825409620),(1644,14899863742),(1645,2039913),(1646,108504818881517118028062745),(1647,977398225181523992),(1648,1121515609998917656),(1649,2039977),(1650,8560158537849188327559),(1651,11363757329598631878676),(1652,8560262141533687939208),(1653,12953313433),(1654,1139532764468740255),(1655,206716306792489),(1656,70126220906298579530875015),(1657,136904567349401),(1658,206716307021865),(1659,990910679572709523),(1660,1053948427489345696),(1661,125906632220841),(1662,8781695141207319584934),(1663,212949263467218831024366600196),(1664,122060489294039),(1665,262463237744553761983627837444),(1666,981897982155882520),(1667,9298059812248247607377),(1668,12027736547755672788998),(1669,2150158272886700134584118252052486),(1670,7383678546517717019819654160678953),(1671,107598235323386772274618404),(1672,1067469673342738564),(1673,119860593524832),(1674,4464580490782197825556),(1675,10330361346455935025169),(1676,1139541563179376841),(1677,2072781),(1678,116010624778388),(1679,262470492037476332790507159556),(1680,106115624067225),(1681,99135754568063921825587268),(1682,1031442526463664276),(1683,16980222149),(1684,11363649242107862130708),(1685,2028486098790218399601680219283477),(1686,19949194611139032291262468),(1687,119687567288493311217205314),(1688,17614096571487847391846150224063021060),(1689,462804790350073675779050220645598882185245),(1690,107598124516805045628854313),(1691,881444743842984925567394422825),(1692,4464580490782332067860),(1693,36573843380487762640928788),(1694,1071983720075411495),(1695,89464347812967061796225029),(1696,105181121531399714988720156),(1697,6004321182859828938078344638955526),(1698,1071983720276967590),(1699,89464348029142593159110664),(1700,7969952814327443906713),(1701,89464347903039054343864345),(1702,4665489063924366846435385509355668),(1703,972895731106242695),(1704,124836348752399673659392018),(1705,12544240884268099321933),(1706,3991973603655482048055875720232058106662666244),(1707,164714279970289154314182705462891342102532),(1710,138551350992960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11ca370c36d0dc1 0x97c17744738266 0x350c43582ef840a 0x32143af87590a42) (w 0x1bf4228806907aa 0x4cc4d38b3f0de6 0x13cc1ca8131024e 0x26224e8c45b1466)) (q (w 0xdfc1254ae798de 0x356600e802918e2 0x356e1ca83d9167e 0x4cc0048d5113a1) (w 0x13cc1ca8131024e 0x116c6ad49d19466 0x356c6ac89d09ab7 0xbe426e84df160a))) (q (q (w 0x298c43f87710e7a 0x28cc25e84f310ea 0x4c4093869710e6 0x356e29c8a469ab3) (w 0x357e22a85a3133d 0xf646ad84db167e 0x1dc418981f31a86 0x20b443a8a6310fe)) (q (w 0xe54379875f10fa 0x1a5c4398a3309e6 0x136a6b0c9a1097a 0xf7c5f4854f1abe) (w 0x20b443a8a6307b2 0x12f4279839510fa 0x8ba5f4c8731466 0x303c102824904ba)))) (q (q (q (w 0x2fa44d54d5f9a86 0x357c0048d511ac2 0x1bcc3af86fd0eb2 0x28cc25e84f3072a) (w 0x1a5c43f877110e6 0xd8c1c04be985f2 0x81412f825d04fa 0x1b944c94363981e)) (q (w 0x5340a78be915ce 0x11cc6ac80d901da 0x2fa609881270266 0x6d46acc2b9071d) (w 0x740148c710496 0x1cf41ec8b3f1ac3 0x4c4093887f0ee2 0x21cc51984f3072a))) (q (q (w 0x12f426e84df08b6 0x358e34b887514c6 0xbe46b18d6113a1 0x21cc43f87710e7a) (w 0x298c25e84dd09be 0x2cfa6b0c69710ea 0x4c409389d107b2 0x116c51984f3072a)) (q (w 0x6d415c838493a3 0xb341c54d638496 0xbc405283650172 0x9fc188827304ba) (w 0xbe40f98c0f040a 0x24240ed887f0e46 0x356412540b9888a 0x242447381db0172))))) (q (q (q (q (w 0x1d646af83df0e36 0xe54379875f0dfa 0x13cc17c887f0ee2 0x1a5c4398a33097a) (w 0x3a4076814d029e 0x4b45f48d6101b2 0x11cc09981270262 0xd8423e843c8173)) (q (w 0x269c0048b3f1aa2 0x13c409381330726 0x4cc1bf897a859b 0x1dc4014824b18e2) (w 0x137422d82cd003a 0x149443f873d0262 0x21cc43e87dd0172 0x12f426f82f908e6))) (q (q (w 0x2fa634b887514c6 0x1a5c43f87711ac5 0x740148c7117d2 0xbe4099812d059a) (w 0x21f43ee887308e6 0x1cf409880b90a4a 0x137426f845b10fe 0x1a5c43a8a63097a)) (q (w 0x3566372897a97d3 0x1bd40748d2f0aaa 0x246a886ef1022 0x3b406e84bd10e6) (w 0x147c17c81330262 0x15142bf4d618d2e 0x2e428f8d610856 0x374379881d025a)))) (q (q (q (w 0x35860988be901da 0xd8c12582c30959 0x2cfc21a8361133e 0x13c409682cd1a5e) (w 0x35443f787b30dea 0x1bcc37e87590012 0xb3617c81330262 0x1bcc40e812d0afd)) (q (w 0x1ba44bd43638262 0xb34215842f06c6 0x11cc25e8d6109b6 0x21fc3b887bf10e6) (w 0x21f43ee887514c6 0x37407680b90d2e 0x2fa40a7814d0266 0xd8e0ed8916859b))) (q (q (w 0xe1415c816f0495 0x4cc69788e706c6 0x10ac2bf416f825a 0x2b9c4c94385885e) (w 0x5bc1c286e3095b 0x1bd440e8d51059a 0xbe425e86f30012 0x21fc3b8887308e6)) (q (w 0x3a406c80b90d2e 0x4c409980dd01da 0x2e65f4814f025a 0x26f44dc8c1d198d) (w 0x21d453184730172 0x1b944d240b98d2e 0x53e355886a81bb 0x1bf43af87591abd)))))) (q (q (q (q (q (w 0x303c123416f8de6 0x1c3c3ac82270896 0x29144c942cd8dfa 0x91c60782488f67) (w 0x26f6501843c8fdf 0x246450981db19d9 0x2e44a84be991ee 0x742038b3e983b)) (q (w 0x165c00e8152998f 0x137443f873d1aae 0x21d453184bd09be 0x1b8c4ae45978d2e) (w 0x2e44a98c1d18de 0x32241a640b988e6 0x25840fd830705ca 0xc1c19e8d0c88e7))) (q (q (w 0x21ac239895f03f6 0x10d4290870f0b4e 0xe5437e87af0aaa 0x3076363830688e7) (w 0x25b4676cc7903f6 0x1c341d484731aaf 0x116c0988133145a 0x21d453184dd09be)) (q (w 0xe544d3885b1032 0x21cc51984bd09e6 0x60434b887f024e 0x264c31b8bce9ac3) (w 0x7cc1d185391312 0x1d7c59f83d91a86 0x4c40938cc70de6 0x116c51984f3072a)))) (q (q (q (w 0x298c26f84dd0266 0x21cc43f877110ea 0x32125e7c4bd0d2e 0xf545e7853f01ba) (w 0x4c40938d61167e 0x21cc51984f3072a 0x12f426e84df08b6 0x37634b887514c6)) (q (w 0x25b40fd833f060d 0x28b43868473133e 0x4c426e845b0266 0xe544d3885b1032) (w 0x49c4398a3309e6 0x12f426f83a910fe 0x11ce34b887514c6 0x11cc5b88ced11c9))) (q (q (w 0x12f426e887f0e1a 0x37434b887514c6 0x7044d28c8488e7 0x13cc1ea83950a82) (w 0x2cfc0a988f5097a 0x1cf406e8473198e 0xe54098812710fe 0x116c4398a3309e6)) (q (w 0x298c25e84dd09be 0x1eb206ec69710ea 0xb9413b834d04d6 0x26944b08b2b060e) (w 0x9ac0c4830684d7 0x21fc386837f12c2 0x21d453184bd09ba 0xc1a135c2950d2e))))) (q (q (q (q (w 0x1b164b084738d8a 0x1b141bd830712d9 0x31c4123824b04d6 0x137c06e801d0052) (w 0x1dc439e84bd09ba 0x21d4531887f0e1a 0x3bc4b640dd8d2e 0x37605c80dd04d7)) (q (w 0xc1c1bdc2850c69 0x25b463c81fb0d8b 0x269c42d887f0e1a 0x21cc51984f3072a) (w 0x12f426e84df08b6 0x1eb634b887514c6 0xaf4124829f0179 0x148443582e50ef6))) (q (q (w 0x155404b81d50876 0x2f3e5018c8483ab 0x350c0fa81d50a82 0xf6420283d503e2) (w 0x27446638b3f02a6 0x1c8c3b8873d0f5a 0xdd4096813310fe 0x1d3c4d388190dfa)) (q (w 0x1bbc38986f30ebe 0x28cc2798395024e 0x137c22d813110e6 0x21d453184bd09ba) (w 0xf545e741d58d2e 0x75429f8d57167e 0x1c3426e84df08b6 0x49c43a8a6310fe)))) (q (q (q (w 0x12f427983950262 0x9ac34b88731466 0x203421d855483ab 0xd343d487af0df2) (w 0xc1c172818904ee 0x6261ba896d1656 0xa540c4847312d9 0x116c01482470496)) (q (w 0x17463884dd09be 0x12f406e81d501da 0x21fc38687710e7a 0x2e434b887514c6) (w 0xd8423e89bc81bb 0x49c27889a7167e 0x116c29283930262 0x62625e84dd09be))) (q (q (w 0x269c0eac85b0c69 0x7ec2d883071912 0x28b4386896d18f2 0x137426f845b0726) (w 0x21f43ee8189097a 0x1a5c43f887514c6 0x12f426e81891aae 0x21d4531887f0e1a)) (q (w 0x2e434b887d0fba 0x62605c826b01ba 0x350a1b0c0b912d9 0x1c24243875f0b9e) (w 0x91c12582950e66 0x1a041728277131a 0x92c1b08b2b060e 0x4cc22d802909e2))))))) (q (q (q (q (q (q (w 0x17426e84df0a4a 0x624002800101da 0x1c343b884bd01ba 0x2b1c43a8a6310fe) (w 0x257a002c69710e6 0x1ba41a640dd8266 0xc1c3d782e51912 0x7ec37e85b11656)) (q (w 0x21fc38683b318f2 0xe540988127145a 0x2bec4398a3309e6 0x3bc26e854709be) (w 0x1a5c43a8a63097a 0x331c2cf81528313 0x137426f85450312 0x4c41ca80dd01de))) (q (q (w 0x1cf425e84f3024e 0x28cc43a8a6310fe 0x25e20c4c69710e6 0x1a7c4b043618dc6) (w 0x241c2cb8b130dd2 0x6242bb896312e6 0x26321cac0050172 0x99c07785970266)) (q (w 0x2e40028189072a 0xcf40ff8306800b 0x6263018c7a8173 0xe5600281331285) (w 0x14e4239ca451411 0x234a3d6c53f0f53 0x1ea426e47af872a 0x12f434b887514c6)))) (q (q (q (w 0x33c35d886a901b 0x169c1ef843d0e02 0x1a3c18649bd808a 0x280430186510bb6) (w 0x275c47a810d137a 0x1ebc4068b7112da 0x137422d82670f5a 0x21cc51984f307a6)) (q (w 0x298c26f83a90766 0x1eb625e869710ea 0x25fa3d7c075106d 0x23d455f880d821a) (w 0x1c3a4dec37512ff 0x33c00482691aaa 0x10dc21d862110d6 0xecc1d487ad0c46))) (q (q (w 0x137c22d8ac704ce 0x11443a8a6309ba 0x1a5c4398a3309e6 0x1d846af4269897a) (w 0x1eb63bf87e50ea6 0x274643583170fdd 0x11443a987651abd 0x4e44c34bcf8b52)) (q (w 0x11422d8267167e 0x21ac29087ac98f3 0x1eb60b780cf179e 0x11443ac852113a1) (w 0x1c0437e843d13a3 0x101c1ec87ad0272 0x99c25e8c7907aa 0x25ba5e7c04508b6))))) (q (q (q (q (w 0x30aa63cc979148e 0x275c5008c7b8bfe 0x89c6abc9ff19db 0xa4123821f095a) (w 0x1dc45e783ab003a 0x28cc27983d310fe 0x2f3e25e869710e6 0xf641138aeb167d)) (q (w 0xf5468f4aeb998e 0x87c6ab4d5f8756 0x357c59f8029048e 0x356409c8cc715d6) (w 0x1dc41338bcf0a7e 0x137426f845b10fe 0x1141e9887514c6 0x1a5c4398a3309e6))) (q (q (w 0x27425e7c269097a 0xeac6af87010dfa 0x4e45758cc7097a 0x24324e8c45b008a) (w 0x239c55f810d065e 0x24364b6844506ea 0x13cc1e98ced1379 0x91c10f896d097a)) (q (w 0x27445758b3f0052 0x1dc4133890d0272 0x11422d853910fe 0x1a5c4398a3309e6) (w 0x4e448649bd897a 0x1ea45b889bd198e 0xe5413388d3179e 0x137426f845b0a72)))) (q (q (q (w 0x13cc022887514c6 0x12f434b88731466 0x1cca134ca0304d2 0x21aa486c3df0446) (w 0x1ba440f49bd8642 0x1eb25e7c5470a72 0xeac1ea840713a2 0x116c51984bd144e)) (q (w 0x31ec50d47ad808a 0x308446f49d193c2 0x20360f1880c98f7 0x198c5a04ced9202) (w 0x20364068a968cc7 0x31ec4068a4512f1 0x151c29c83950b5e 0x227254bcbcf0a92))) (q (q (w 0xe3c05d81e303ce 0x121412582b90b3e 0x1f4c014802308f6 0x4e45758cc7167e) (w 0x1c8c3b882670f66 0x11422d853910fe 0x1a5c4398a3309e6 0x15242a3853b097a)) (q (w 0x2f3c54b87ad18f6 0x21fc3b8839504ce 0x1a5c4398a3309e6 0x91a011c547097a) (w 0xc5c0f98523198e 0xb84067898d0622 0x25cc47d886b021a 0x8c311862111b2)))))) (q (q (q (q (q (w 0x116c02282690a92 0x28cc26e84df09e6 0x21cc3b88a63145a 0x12f434b887f10ea) (w 0x31ea011c39504ce 0x1eb64bd8269901a 0x3cc2a085511a3d 0x1f4e00d8a488f67)) (q (w 0x203600d80250495 0x1fb61ea87ed0825 0x1886311862110d5 0x280444ec09913ad) (w 0x153c29f86210fda 0xc5c1138a451412 0x203412382c3043e 0x99c5a8801b004a))) (q (q (w 0x21fc3b884d90a72 0x13cc1e9887d0fba 0x21cc5198987097a 0xf7c22847ed8d2e) (w 0x21ac3d9877703ee 0xc643558621048a 0xe041aa8357062a 0x15040c78187097a)) (q (w 0x1bf437a87010aa6 0x61e02280cb01e6 0x267c3f685530f51 0x31d20c7c023072a) (w 0x67c4d081770b56 0x18b40eb8091033a 0x89c368890b1346 0x25ec47486ad027e)))) (q (q (q (w 0xf4c06c88c71356 0x67e10f84bd09e6 0x21a215ec2bd0eed 0x56c109851500ea) (w 0x245c0ef8c3502be 0x111418682f30626 0x7d419e83068a83 0x7d413b83068d57)) (q (w 0x9c1d4816e8da3 0x7ec36288708fdb 0x21c657a84da8d8b 0x92c474c0bf00d5) (w 0x99c13b82831493 0x2a5e1d48b348507 0x1ddc48687611a85 0x289c577490d848e))) (q (q (w 0x17ec63b4aeb9452 0x2cd652389fe95eb 0x1dfc3e483d5076d 0x116c2aa8811102a) (w 0xf643c681f08f93 0xf7c2d4481587aa 0x20541db8aef0f86 0x116c3e486bf10d6)) (q (w 0x20543c6814e8f93 0x2ec450d414f87aa 0xdee1bd88829763 0x2f8c43583df03e1) (w 0x1bb425e854f0d76 0x153c29f87e48d77 0xaf25e7c6ed0a7f 0x18242e442bd8582))))) (q (q (q (q (w 0x1a9437642c18c6e 0x34ac1d287e510d6 0x2f8e17d84bd07aa 0xaf414a806b048d) (w 0x31d613386f50eee 0x350a366c3390d99 0x101c3f64c7780d6 0x226437647ed87b2)) (q (w 0xcec3644d578e02 0x10ac6a0433b8d4e 0xa7414f81a89a83 0xa6414b81a8853b) (w 0x1d2c3b8829d048a 0x2ee05d82c68533 0x23a4124429d8952 0x271c63a8244853f))) (q (q (w 0x99c14f48e984ce 0xa9c0db81a8853f 0x9245dd806b054a 0x10d40b5870f138e) (w 0x6de13386f50eee 0xf6421e8765045d 0x7c465f42a787aa 0x137c0fd845b1abe)) (q (w 0xb8c3108a8709ba 0x104a3b2c3d9097a 0xd5422b8af3047e 0x21ac29087e90aaa) (w 0xb8c25e81fb1a56 0x1dda22bc4d91032 0xccc5ddc2450442 0xb8c17f837d067a)))) (q (q (q (w 0x88415182a8997f 0x1aa40f586fb06ae 0x136c43583a51abe 0x19343b284571a56) (w 0x298c3d183d507b2 0x188443e87dd10ea 0x219c37e84bd10e6 0x21fc3868cb10e02)) (q (w 0x7d40fd82e30d2e 0x137c22d8b3e88af 0x89c64b464d89ba 0x10ac6a08b8a9ab3) (w 0x19346ac870f1717 0x32fc0fd81f508ae 0x1dc43d186e51962 0x21d4531887f0e1a))) (q (q (w 0x1a5c43982e30c42 0x1c0440c86f5097a 0x32fe19087e888af 0x99c5e745218a42) (w 0x1a5c43982e30c42 0x2f3e1ea8899097a 0x88413b83210eed 0x91c12582ff10d6)) (q (w 0x2c442038be303e2 0xf643b28bcf09b6 0x298c43f870d0ee2 0x21cc171862110ea) (w 0x1bf437a84bd0d2e 0x99c22b87011132 0x2a1c0fd864c979f 0xb8c31086ba97c7)))))))) (q (q (q (q (q (q (q (w 0x1c0444c86fd10e6 0x21d45318bcf08ae 0x7ec25e82670d2e 0x35861338d568d77) (w 0x1a9c2e882a503d5 0x319c6b086c90cf2 0x10ac22e870f044e 0xbf435d84db167e)) (q (w 0x222c3d181fb03ea 0x21cc1718621158e 0x298c5e78be308ae 0x1a5c43f870d10ea) (w 0x12f413381390282 0x21ac47481f08d77 0x355c35e8339068e 0x99c37e82e30c42))) (q (q (w 0xce463a8bba8d7b 0x342424282830dda 0xbfc35e84c70e1e 0x2f8c07a81d30d76) (w 0x22643a88457179e 0x99c38086f50faa 0x50409f8139072a 0x21fc391870d0ee2)) (q (w 0x1884563887514c6 0x12f434b887305c6 0x3dc0fc8a8688af 0xccc37d8bba8d77) (w 0x1af617182ff067a 0x23a638088191715 0x31d214ec0970539 0x292213bc277063a)))) (q (q (q (w 0x90405d4a4984ce 0x1aec22b40bb9492 0x115e34b887f0e1a 0x2e2e1e98ba31761) (w 0xc5c43586a313fe 0x136c2038249043e 0x81460782610f66 0x21fc3b88873097a)) (q (w 0x1d6434b887514c6 0x4e437e81f107aa 0x1eca130c3d90282 0x101c18b84db0c42) (w 0x21aa5d8c24b048a 0x24c18b81950a56 0x136c20383a5048e 0xdf4161837f031e))) (q (q (w 0x1c5c3a4813f06ea 0x1bf40f886f50e82 0xf541308bb107b2 0x13cc22b802316a2) (w 0x1dc443a8a631466 0x21cc09c814110fe 0xe5413389870d2e 0x1c0444c86ed097a)) (q (w 0x99c4c381390282 0xdf415f86ec86fb 0x21fc3b882611762 0x8c5a8887514c6) (w 0x504380889908ae 0xf5409c839504ce 0x1a5c4398a3309e6 0x34ca130c4bd130e))))) (q (q (q (q (w 0xc5c310886b0d4a 0x154c26d84070fde 0x21fc3b881f104c2 0x8c5a8887514c6) (w 0x4e437e875908ae 0xf640a0839504ce 0x1a5c4398a3309e6 0x1eca130c4bd130e)) (q (w 0x9841d48b11006a 0x50409c826707aa 0x2d4443a8a2d14c6 0x13cc22b8023072a) (w 0x12f434b88731466 0x61c3764035930e 0x1c3c2158b3f09b6 0x12f41028245044e))) (q (q (w 0x1bf43ac87011132 0x652130c1410272 0xb340b9806b038a 0x136c59f842b085e) (w 0x4fc43984bd030e 0x21fc3a487710f7e 0x1d0434b887514c6 0x99c0a081390dea)) (q (w 0x226413e827f0dda 0x97c09c81410e02 0x28cc2798b5104c2 0x1dc443a8a63097a) (w 0x1a5c439887f0f7e 0x1fa4435417384ce 0xc5c38781f1086a 0x97c0b98245044e)))) (q (q (q (w 0x21fc3b887bf04c2 0x28cc279887514c6 0x2d4425e869710e6 0x99c09c86fd0e02) (w 0xb0c37641738282 0x63e1ba818e84c3 0x10ac59f87a909b5 0x5cc130806b059a)) (q (w 0x21d4531887f0ee2 0x28cc27984570046 0x226425e869710e6 0xe5413381390e02) (w 0x5ce01a89870282 0x974364864f137d 0xaf4122820504fa 0xb3419d822700d6))) (q (q (w 0x10ac218845d0e1e 0x5cc2a984db167e 0x222c531887f0ee2 0x8c5a88ac710ea) (w 0x21cc51984f308ae 0x219c37a84bd0d2e 0x4e437e87590e02 0x261c0a0839504ce)) (q (w 0x60c1c04173806a 0x71433e83150f1e 0x1ecc21e86ed1ab2 0x187c410806b03ee) (w 0x24d42d3844b16c6 0x2264563870f044e 0x1dda0c1c2670e02 0xba418a83170552)))))) (q (q (q (q (q (w 0x87c44e87c484c3 0x1fa4192827f8636 0x99c0a0870107a6 0x13cc24184350272) (w 0xcd41c04315897a 0x88418c81c50eee 0x16cc125824500d6 0x2b1c130831510d6)) (q (w 0x121424184370dea 0x28b401a81730306 0x136c09c81410f46 0x21fc3df8771030e) (w 0x13cc22b802316a2 0xe5413388731466 0x261c34b887514c6 0x7141c04183897a))) (q (q (w 0x25d4122806b0632 0x99c0c181f70686 0x1dc43df81410272 0x8c1ca8b5110fe) (w 0x21cc51984f308ae 0xd44c384bd0d2e 0x1c0444c86ed02e6 0x261c09c82670282)) (q (w 0x1c3c32789348307 0x9fa0c3c70110ce 0x10dc24186fb05d2 0x1e8c1bc82bb030e) (w 0x13cc1e98ac710fe 0x12f434b88731466 0x60c0b980350dfa 0x261c09c82670282)))) (q (q (q (w 0xc6c192886a8307 0xba411e85b3038b 0x267c2a0896c84c3 0x60c376427f91a6) (w 0x99c0a087011132 0x1b220c1c9870272 0x2d8c35285b517b2 0x2b1c38782271aaa)) (q (w 0x1dda15dca3309e6 0x7dc2da82210676 0x56a18ac24b0492 0x62446b43359496) (w 0xc5402a8335119a 0xaec21b83df133e 0x4fc27784d50d2a 0xf4c445887f0ee2))) (q (q (w 0x3644398a3309e6 0x99c0a081390dea 0x154c26d83a31272 0x1a5c43a8a6316a2) (w 0x292c1c74189897a 0xaee15c899f11a6 0x5cc0c186e50312 0x115c011813f006a)) (q (w 0x1a5c4398a3309e6 0xd61ca8987097a 0xd4013818f09b5 0x28cc27984570046) (w 0x1a5c43a8a6310e6 0x1a5413f84bd130e 0x4fc1ca84ef09aa 0x1dc440682b901b2))))) (q (q (q (q (w 0x115c011803510fe 0x1a5c4398a3309e6 0x53a01ac4bd130e 0x357c15382e704ca) (w 0x99c4c683a5097a 0x4e43108d5e82e7 0x99c25e817305c6 0x23520b9c3a5008a)) (q (w 0x1a8c0af88df1746 0xbec0da818390d6 0x13742d180d91a56 0x92412581730a76) (w 0x1dc41338407080a 0x298c43e882d10fe 0x21cc51984f310ea 0x100c28a84bd0d2e))) (q (q (w 0x5ce26a869509de 0x14e465b87cf127d 0x99c0b984db09be 0xf54022887514c6) (w 0x1a5c4398a3309e6 0x26f41804173897a 0x20546af82e7029e 0xb8c4c6414f897a)) (q (w 0x53c26f41898c42 0x14ec2a2893f196e 0x60a0a7c3d5097a 0x1d7c06c8d4305f6) (w 0x6d413380cb0de6 0x74435482bc8307 0x60c171813f10d6 0x1bcc37a85a30e9e)))) (q (q (q (w 0x101c20283a51abe 0x136c06580f71a56 0x1ba40c4814f09ba 0x1c343b8826702e6) (w 0x2bec43e882d10fe 0x13cc022887514c6 0x1a5c4398a33144e 0x13bc2018515097a)) (q (w 0x53e37184d50d2a 0x5ce59f8cc71a7d 0x18844358aeb03e1 0x7d43d8834d0642) (w 0xc0418187cd0f96 0x28cc00182e7076e 0xa544c6890c8307 0x1b44181824705ca))) (q (q (w 0x331c0b981f90d76 0x13643748183167e 0x21fc386877104ce 0x11443a8a6315f6) (w 0x1a5c4398a3309e6 0x151429d814f097a 0x91414c822e82e7 0x1dc417282fb02e2)) (q (w 0xca419281a882e3 0x1d2c0b8886b0fd2 0x1bd43a08a7b0b3e 0x99c06586f30ebe) (w 0x276404c8a0a82e3 0x60c62289d08307 0x1fa41928af3043e 0x5c4171886b0d46))))))) (q (q (q (q (q (q (w 0x1e8c514848503e2 0x32c37e853907a6 0x99c51984f3008a 0xbec15e8c7682e3) (w 0x1bcc3af86f505ca 0x6f4163418384ce 0xc9412f82650352 0x60c43587e90652)) (q (w 0x7c437a878714f6 0x60e13380cb0dfa 0x1fa4290832513f1 0x7c40c182e310d6) (w 0x24fc514848502e2 0x32dc37e86e90f9e 0x5cc26f80cb01ee 0x1e8c13385390a76))) (q (q (w 0x21fc386874b0ee2 0x11443a8a6315f6 0x1a5c4398a3309e6 0x26620b8c14f097a) (w 0x2e8c4c441738582 0x237c04188b88307 0x60c041c4ef0d2a 0x173417d886b0d46)) (q (w 0x6f403582490496 0x21cc13384d514f6 0x12f434b887f0ee2 0x3dc06580d9008a) (w 0x163c3c54183836a 0x6740d782f50aba 0xe2c08281770662 0x23dc48c89a10d5a)))) (q (q (q (w 0x63e6378189888a 0x3c00a8013106d 0x198425786df0b0e 0x284c30485c90846) (w 0x7cc0c78bcb13c2 0x319c02a824506a6 0x60c09f844b044e 0x2bec43f87710f46)) (q (w 0x114c1d180d907a6 0x6d4374842b0e1e 0x3dc59f84550b46 0x21cc51984f3008a) (w 0x99c26e80cb029e 0x12f443a8a6309b6 0x5c434b887d105a 0x60e2228395006a))) (q (q (w 0x29ec0de8ae70105 0x6760da826709aa 0x278450986090b89 0x91c2d281f3031e) (w 0xd4c32780b70ba2 0x89c633829b03a2 0x6d40c1819d027e 0x115438785a30dd2)) (q (w 0x219c3a8842b08a6 0x32dc1d186f5167e 0x136c06c80cb01ee 0x1e8c133817109ba) (w 0x20b4563887f0ee2 0x21d45318afb10fa 0x21cc51984f3008a 0xd40a784bd0d2e))))) (q (q (q (q (w 0x2de01a86e3072a 0x24020a7c6e90069 0x31ec1c78b9b03c6 0x298c25e8c79033e) (w 0x21cc5198875145a 0x9412582b9048e 0x6c34b887f0ee2 0x8c26c839516a2)) (q (w 0x151c29c814f016e 0x168a0a7c0350a92 0x29ec59f81b908aa 0x9c06582670fda) (w 0x2e2c4d04171808a 0x60c0af8c7a8307 0x6d443586a301b2 0x1fbc2d1821f062e))) (q (q (w 0x101c202851508a2 0x135434a8403144e 0x1d6438086e909de 0x11413380cb0dfa) (w 0x13cc0138b5102e2 0x298c26d88731466 0x21f441684bd10ea 0x53c34b887f0ee2)) (q (w 0xe5401a80b70046 0x168c0e3806a8307 0x2cfc2158455059a 0x1b8c0c1418f84ce) (w 0x1145a88171031e 0x20b426d84f3004e 0x32c3b88a631466 0x21fc43a887310fa)))) (q (q (q (w 0xd41ca84bd0d2e 0x2de0a780b70046 0xb9c380885b0d89 0x15142a3814f8766) (w 0x99c26e84df0606 0xdec440417183f6 0x32dc42d854509b2 0x13cc022817104ce)) (q (w 0x1c3453188731466 0x21d451684bd10fe 0x31846a141838d2e 0x28ac456418f8496) (w 0x66c54080a1001e 0x1ab446288e703c6 0x6a40b28993088a 0x97c12e835f12f6))) (q (q (w 0x10f4686851d04e6 0x168c23d8d09016a 0x63c03580b3037a 0x148c3a5877114f6) (w 0x1ed442d87d503f6 0x114379875f0dea 0x2ca411a40b584ce 0x56c3018c2b00ea)) (q (w 0x2bfc48589a30d5a 0x2820c7c8c71356 0x6b40cd80af0016 0xb64167827102ee) (w 0x23e41b68b0f1502 0x28622280991236 0x24440cec36d0b31 0xc7415e419f93b6)))))) (q (q (q (q (q (w 0x26446b41a996c6 0x286a050c19f0142 0x87c0508bd50132 0x744059818f0352) (w 0x342423c85a3036a 0x4fc26382ff0e1e 0x1e8c2d780b505c6 0x2bec43e882d158e)) (q (w 0x32dc3ea80d907a6 0x1ba413386f50ea2 0x1140b880f701c6 0x1c344398a3309e6) (w 0x28b4291887f0ee2 0x136c1d78b1103f6 0x298c1ca80350306 0x2dc25e869710ea))) (q (q (w 0xd42050c0350dc6 0xc6454d87790dd2 0x1d743d8822f027e 0x1df4428885b0e7e) (w 0x9ec14a8045188e 0x91c34086790b4e 0x945c2898f0122 0x15142a48b510036)) (q (w 0x2dc01a83950a76 0x21fc3b880a10046 0x28cc2798875145a 0x24625e869710e6) (w 0x6dc0478c890329 0xc9c0b5886b0d52 0x10f425585a718c2 0x6e42d1847b1a12)))) (q (q (q (w 0x1bf45638a7b1aa2 0x1c043f887d50012 0x258205ac267008a 0x67448341718622) (w 0x20c188818392e2 0x20e09f82e102e2 0x63e57f80991345 0x27820c1c3130305)) (q (w 0x63c0c18a1b0132 0x1fa41308249043e 0x7cc2d9808310d6 0x21cc2d784bd09aa) (w 0x1a5c43f87710f46 0x111467c4083827e 0x87c163818f04e6 0x92c12382b9052a))) (q (q (w 0x6d40e3806b0106 0xf9468484350b46 0x1f541e980d90b5e 0x11437a87870e02) (w 0x2d4405a86e904ce 0x2c4426d83b3075e 0x28cc279809114c6 0x21d4516887d105a)) (q (w 0x21fc3b8874b0e92 0x1a5c43980230196 0xe5401a80b70142 0xdb45a04083897a) (w 0x5c41898979120e 0x2d8c18d81f305c2 0x89c0c3864b054a 0x20c5148c61126a))))) (q (q (q (q (w 0x1e8c06c80b5027e 0x21fc3a4874b0ee2 0x21f44168ac7145a 0xebc01a86e91622) (w 0x136c1d9870116a2 0x2dc43a8a630122 0x21cc51984f3008a 0xe5413384bd0d2e)) (q (w 0x1b8c05080230196 0x14e459a4023806a 0x12f426e8a09006b 0x20e34b887514c6) (w 0x21c2048c6e91411 0x313a050ca2d14c6 0xebc69786f50452 0x2b1c2b784bd0142))) (q (q (w 0x28b40fd852310e6 0x99c4c3869710ea 0x91a050c0e301ee 0x2844c940b5807e) (w 0x2d602180b48143 0x137c181802b029d 0x2d405081fb09ba 0x8c3b884ad03f6)) (q (w 0x1c3443a8a63145a 0x12f4133869710fe 0x204409c86ee8143 0x7c205bc45b0aaa) (w 0x88443584870bae 0x7ac3f38765087a 0x2437e864d0e02 0x1aec56383370272)))) (q (q (q (w 0x14940a088730c42 0x137c22d82e30602 0x21d453184bd09ba 0x21fc3868a8703ea) (w 0x4e437a414f8d2e 0x53c05b8d2f02e3 0x137426f852508b6 0x1c3435d887514c6)) (q (w 0x504439862110fe 0x2de25e869705c6 0x319c2eb82a50c9d 0x34ac0f8814f844e) (w 0x10bc2938bdd10d6 0xb8c3108ac7086a 0x1fa20c1c867097a 0x175c228886b064a))) (q (q (w 0x61e1718ac715e6 0x114417f8cbf10d5 0x10440c38227047e 0x120423e848711d2) (w 0x60c41282e30afe 0x38c37e8cb701ea 0x1e8c13384bd027e 0x21f43ee887514c6)) (q (w 0x1aec01180b710e6 0x1a5c0a0887f0e1a 0x26820c3c2670142 0xdb40c4417382e6) (w 0x5cc5d1891917b6 0x286c1b68a5e82e7 0x2f40b989ab1796 0x2bcc0f9823f047a))))))))) (q (q (q (q (q (q (q (q (w 0xc8419280a505fe 0x21ac35187e904ca 0x13c40a782e308a2 0xe9422a845f0dd2) (w 0x24fc22984db0746 0x15dc2ba85711a5e 0x1bd4433871b030e 0x3d40718cb70de6)) (q (w 0x8c13380b701b2 0x21d453187230f46 0x21fc38686bb158e 0xb8c0a088730c42) (w 0x2de05084bd0d2e 0x25c52482410539 0x1e0c38984a90506 0x88405282670dde))) (q (q (w 0xebc379871b03f6 0x1bbc3a681d30752 0x9dc57b40a584ce 0x1fc405240bd83f6) (w 0xb8c31083a9017a 0x25c05d40a5897a 0x29423e84890506 0x4fc0e980bd0442)) (q (w 0xb8c31083a9075e 0x32dc07a81fb097a 0x1bbc3c1874d0e26 0x1552052c26701c6) (w 0x136a015c02b0a3e 0x7ec25e802b014a 0x99c65b881901ea 0x34bc49f8d528057)))) (q (q (q (w 0x1bd435e802b0aea 0xbfc0718cb70dfa 0x50405b81fb150e 0x28417186bb0c42) (w 0x8c1ca8267097a 0x1c343b887a310e6 0x28b4531887f0e46 0x15fa015c69710ea)) (q (w 0x1e04380881d026e 0x8fc20840a1887a 0x1f3422883b70bae 0x21f43ee8873158e) (w 0x16ac3288d44814b 0x2ee3718986816f 0x16c20740bd8056 0x1c04052413787b6))) (q (q (w 0x28409c847d090e 0x153c35f87c910d6 0x2a1c29283010a8e 0x298c43c84dd09be) (w 0x21fc38686bb10ea 0xb8c0a088730c42 0x175a050c4bd0d2e 0xa5c14f40a5844e)) (q (w 0x25c0f5822115e6 0x99c377871303ea 0x25c35f82fe812f 0x294228886b0d4e) (w 0x15f420586e503a6 0x120423e8489090e 0x151c26c854f0a7e 0x2b1c39187710f46))))) (q (q (q (q (w 0x298c43c887d0fba 0x32dc439862110ea 0x38c377874d0dea 0x12f417181410142) (w 0x21fc38686bb04ce 0x1e8c0c140978d2e 0x1aec07186fd14c6 0x28465b887f0e1a)) (q (w 0x1a5c43a88730282 0x2094371857e829f 0x7ac5e382a882e7 0xbfc0fa8243047e) (w 0xb8c386856f04ce 0x9120c1c4870912 0x1dec1108af3052e 0x1a9c0c182fd068e))) (q (q (w 0x294228886b0d46 0x11f424383b70822 0x53c0b9842b0902 0x1f3404b84db027e) (w 0x2840718cb70dfa 0x1e8c011839504ce 0x21f43ee8ac70ee2 0x1aec43a8a630056)) (q (w 0x21cc310887f0e1a 0x12f434b82e30282 0xa5c5794097817a 0x1bf43bd822115ee) (w 0xbfc0718339068e 0x50404b81fb150e 0x2f417186bb0c42 0x1e8c3b8870d0056)))) (q (q (q (w 0x12f434b887f10e6 0x1d64177402b84ce 0xedc3e58758812f 0xfc02184110fde) (w 0x286000848108fa 0x1d6402d80430fdd 0x4050878d15de 0x15ec2be8d1f017b)) (q (w 0x29ea0a7c0270196 0x5ce065802704ce 0x2bbc13383a5017a 0x170205ec02704ce) (w 0x7412341838bf6 0x61e09c87010052 0x63e4b780b712e1 0x27fc4cf8cc91849))) (q (q (w 0x1043f7419d888a 0x504379419f844a 0x6b632182188353 0xf920dbc02b12d9) (w 0x67c0c387c1044e 0x2f741db875b0f86 0x1b7a0cfc42f0876 0x1754325868104c6)) (q (w 0x9120e8c227014a 0xc5c37d81d397ea 0x114443582e105d2 0x1c0406c8ac703a2) (w 0x9c13380cb0dfa 0x1dc43d180230ade 0x1a5c439814110fe 0x10ec29384f1097a)))))) (q (q (q (q (q (w 0x4e40d441d18046 0x99c0e8857f103a 0x5720e8c0270046 0x245c28a88b103ba) (w 0x15403381f191a6 0x8be59f8403181a 0x74421580a10196 0x13bc26a8695004e)) (q (w 0x28cc43f877104ce 0x1a5c43e87dd10e6 0x12b409f808301b2 0x6dc1ca80230056) (w 0x298c01a84da836f 0x6dc25e869710ea 0x15bc0ce40359412 0x60e2d58182833b))) (q (q (w 0x9c20dbc4451455 0x11141b241d1888a 0x9062228a98847b 0x294212ec44516e9) (w 0x11145e84261888a 0x3e222800e84c7 0x4a132c4451291 0x111400a4013888a)) (q (w 0x9c62228b52802b 0x30a213bc4451781 0x111443d427f888a 0xa562228c5e8507) (w 0x2e02082c4450209 0x11146294299888a 0xa9e2228580853b 0xb22154c445065d)))) (q (q (q (w 0x111416842c9888a 0xb462228c34859b 0x1922177c44514d9 0x111459042fd888a) (w 0x1adc01a819c8603 0x21aa0cec23b0046 0xc5c0e9431185d2 0xba40e241d385c2)) (q (w 0xaf40e9886a838b 0x1fbc03581c50fd2 0x1d4c37a87010d6e 0x92a0e9c2670dde) (w 0x6540e3806b058e 0x14ac12f8321040a 0x88418b886b0fd2 0x1d0c38086b703a6))) (q (q (w 0x99c37787530012 0x114421e83a508be 0x1d243d18beb0e02 0x6742b885750aee) (w 0x1e1426c80d90046 0x1dc443980270352 0x1adc256869710fe 0x8ec00282670056)) (q (w 0x1adc2568141097a 0x26940ef825c832b 0x65446c8a0d123a 0x8c0ce8577000a) (w 0x1b844b841958476 0x6520e9c90712c2 0x15bc01581d30272 0x6742bb86b7095a))))) (q (q (q (q (w 0xc6a0cac23b0046 0x17543278681054a 0x13c4102c227014a 0x219c011819d0aea) (w 0x21cc5638141030e 0x1dc411382670f46 0x1adc256869710fe 0x2fa20cac1950476)) (q (w 0x152435b881f148e 0x65426d824b8a72 0x21d4531856f097a 0x8c0ce85770d2e) (w 0x92c26e41958476 0x298c2b784bd032a 0x6742bb869710ea 0x28520cac23b0046))) (q (q (w 0x1ba40ca424b989a 0x4e43804195833a 0x33ac491419d804e 0x1b8c46f89ab04bb) (w 0x8c2bb8195000a 0xcec3ba425f8476 0x216c43580f90c66 0x1d5c13a85a90e52)) (q (w 0x9243a987590eb6 0x1c02d80430fde 0x25c43542c7816a 0xedc3e187cb0b52) (w 0x2d40038027058e 0x188c29380bc812f 0x1425e80a1012e 0x8ec256802b0046)))) (q (q (q (w 0x21d4445887f0ee2 0x1a5c43e87dd10e6 0x140b9409789b2 0x29ea04bc0970476) (w 0x1fba05ec2670196 0x2f401fc043007e 0x10bc2bf881d0eaa 0x8c00280970856)) (q (w 0x21fc3b8823b0056 0x2fa04bc0270d2e 0x1bd419d806b057a 0x6840d28d2d02de) (w 0x117c09e82670196 0x53c22a83a508ba 0x1364013898d012e 0x1dc4256802304ce))) (q (q (w 0x21d4445887f0e46 0x97c34b887d0fba 0x1ae11d80050056 0x3e43938757007d) (w 0x50a000c0070002 0x946a187630dfe 0x405e80030036 0x1e1338d2c8007)) (q (w 0x1c00d80251a85 0x15f44c6853f0ec2 0x136c2a980010006 0x21d43b88a6300d6) (w 0x12f4256869710fe 0x8c00282670056 0x13bc0f840018476 0x2162001c69509aa))))))) (q (q (q (q (q (q (w 0x19c001400786da 0x1418b87ef00aa 0x1a5c43f87710056 0x149c435823b0806) (w 0x2cfc228843d0ea6 0x8c0a087010dde 0x8ec133869710e6 0x2841174003897a)) (q (w 0x13bc26a80e10006 0x14133802b0d2a 0x97c06c823b0046 0x21cc519887f0ee2) (w 0x434b887d0fba 0x99c01588b5004e 0x280c01380010476 0xfc0ce400384be))) (q (q (w 0x15fc40e88250eaa 0xc215842f004e 0x8ec133802b0046 0x1a5c43f877104be) (w 0x2dc50040038002 0x4fc001403f93fe 0x87c01f40038002 0xac2a988b50fa6)) (q (w 0x21fc3b8825f04ce 0xc43a8a6309b6 0x12f400086970476 0x612f81951412) (w 0x912001c6a70621 0x234a01fc1f30572 0x97c4c3406b9496 0x2860f188f4812f)))) (q (q (q (w 0x2f605284870409 0x12041ec819f0afd 0x217c40e825f017a 0x154c26d80230352) (w 0x99c3b887d317d6 0x50411d802b000a 0x89c09c8873158e 0x25c43f87a30002)) (q (w 0x12f434b887514c6 0x97c5048097027e 0x316c26e4001832a 0x12f434b887514c6) (w 0x25e0ca89ab0002 0x25c37180a10531 0x1a5c43a8a6316e2 0x8ec00288d30002))) (q (q (w 0x3c43640bd8dc6 0x20c2bb825c817f 0x1401180bd11be 0x25c00081950476) (w 0x20e1ab877a8003 0xd204bc6e50001 0xdd411d80970f6e 0x25b2000c1950002)) (q (w 0x66a01ac8d312fe 0x43418980330552 0x22d2019c5af03c6 0x12f426e84db0766) (w 0x298c11d82670056 0x405d8cf510ea 0x151c29c8034812f 0x8ec002802b0b5e))))) (q (q (q (q (w 0x2d8a01ac001012e 0x25e63a87770442 0x21cc2d886310006 0x1bd467a887f0ee2) (w 0x1dc404b40bd84ce 0x99c37a8cf510fe 0x19e41a586c8812f 0x2f419d85b9012e)) (q (w 0x28b443f8771016a 0x25e67a88751116 0x2f64698335133d 0x2f402a82bb0491) (w 0x21fc3b887e50af6 0x8c49c8d2f01b2 0x99c37a87770442 0x7dc43985b30006))) (q (q (w 0x2dec07080f3012e 0x21d45318b1109b6 0x1401a855319ea 0x2ec00084bd0476) (w 0xc5402a80bc81f3 0x1b2433e831b052e 0xa7a05ec2210aa6 0x2f40c2818b0576)) (q (w 0x3e423e84890afa 0x1bd469787770442 0x1dc43d1802304ce 0x36449c887f0e46) (w 0x21cc2d9800303ee 0x38407980970b6a 0x8ec0028b1116f6 0x154c25e8a6309b6)))) (q (q (q (w 0x33d443a888b006a 0x2ec0a080010176 0x23ec5d28b7a8007 0x269429181f30066) (w 0x12f400188d912e6 0x298c11d802b000a 0x467a8875145a 0x27244c940038dca)) (q (w 0x15bc2bb897b17de 0xc11d8023130e 0xd609c89dc8067 0x74c4bc40979a5e) (w 0x2b1c1138c128177 0x9944768922817b 0x2f44cf80bb00d6 0x21cc2d7856f0476))) (q (q (w 0x15ec3f240e199ea 0xebc13380e10afa 0xecc04b813913ba 0x298c26d83af04ce) (w 0x467a84bd10ea 0x8c01580030066 0x257a019c23b000a 0x1ea429c85490f5a)) (q (w 0x42d780030066 0x25e11d80050056 0x2f405d8269103d 0x1401585770a92) (w 0x14e400185af0ade 0x21cc11d80230066 0x11cc000809719ea 0xce00180330a72)))))) (q (q (q (q (q (w 0x8a4410898f1aa9 0x99c25e85a717f6 0x2b1c43a8a2d14c6 0x25e0008cf510e6) (w 0x2822019c6e90065 0x217205dc0330006 0x261a05ec00f002a 0x4fc5bc40e18066)) (q (w 0x4f600a883681f3 0x50e0e885790625 0x53e48b8c1f04c1 0x15bc04b8a01027e) (w 0x8ec05d80e10046 0x4e45f5416f8066 0x2b820b9c2670452 0x344c0b98a010cb6))) (q (q (w 0x5ce47a8a450aca 0x60452285570acd 0x13540b7851d02e6 0x8c2b780050056) (w 0x3840198873158e 0x136c1d984dd0176 0x8ec34b887514c6 0x218a002c001097a)) (q (w 0xae00780150026 0x3820a7c56f029d 0x53c500416f827e 0x147c04b816f0066) (w 0x8c07080bb000a 0x24d44c640058476 0x1a5c4398ac70496 0x187c00080230ade)))) (q (q (q (w 0xc0028a210476 0x41ca88c08003 0x1637188de8007 0x309c26d83af1909) (w 0x1a5c43a8a630732 0x8e2b88575097a 0x12019c6e31245 0x1ac47640238046)) (q (w 0xe2204bc8c7117a 0x239c4bd8bef06c6 0x21d453184dd01d2 0x8c04b84bd0d2e) (w 0x2ec09980968177 0x4b446940238046 0x165a011c0230aee 0xd8204bc6e3139e))) (q (q (w 0x8c002809701de 0x2c4c34f8906812f 0x231468a80ef0177 0x4cc46940e1897a) (w 0x25c01180e1029f 0x231c0778d14812f 0x9ac68a40e192c2 0x38404b857711a6)) (q (w 0x2412011c4bd0046 0x386000809799d6 0x3843718cbd1245 0x1ac14c40e18046) (w 0x8c070816f8296 0x120423e840a8047 0x8e0118d5c81c3 0x25420b9c141196d))))) (q (q (q (q (w 0x6dc1c341858002 0x66e09f8986832b 0x284a011c0230aee 0xc06c86e3195a) (w 0x273c2cb88de833b 0x676011819d0dc6 0x27fa0cfc36311e9 0xc06c81a1995a)) (q (w 0x12f468a819d0046 0x69616e8b0e833b 0x230c45e80f51176 0x69448341a98006) (w 0x15dc0d48b1301de 0x67446981a58006 0x5400980be8353 0x69413581a8817f))) (q (q (w 0x67625e8d15033a 0x40c28577012d 0x24142bb8950812f 0x250407a88e30d3e) (w 0x25e04b819c834b 0xce3a285770065 0x6a606c82dd0342 0x74e4b680f50141)) (q (w 0xe3a0f8c0730471 0x6a416e803303a6 0x8e011819d012e 0xce305820b1951) (w 0x357425e80231a29 0x2fbc53789088047 0x31ec074813311ce 0x12f42bb8d150d6e)))) (q (q (q (w 0x2ea405d40978046 0x4b407480d9033e 0x234a05dc6b718f6 0x34e405d819d81de) (w 0xb2204bc023012e 0xc4c186824105e2 0x67e2cd8a8e8177 0x6a600780151035)) (q (w 0x36405d81d31509 0x6920c2c1851a2a 0x298c26e80d91752 0x241434b81df10ea) (w 0x6962bb8001097a 0x6920e9c1df14f1 0x6140118097033e 0x98a04bc097097a))) (q (q (w 0xdc465241859652 0x8162d385b8834b 0x15bc2bb82711215 0xdca011c0970046) (w 0x8c4cf422985e2 0x25e3748023812e 0x4f600780130279 0x25c01186e51411)) (q (w 0xccc19e877a8047 0x9061b781d0845f 0x61448b424b86e2 0x261a12ecc1f0d5a) (w 0x15bc12e425f8266 0x15ec12e42618afa 0x15bc4c3826101f2 0xebc04b82670046)))))))) (q (q (q (w 0x9862d385ba81f3 0x12f407c8ac509b5 0x9961b886de81f3 0x3640d08c6f12a5) (w 0x1a5c43a8a6309ba 0x425e809701f2 0x3d446140f98046 0x261a0d0cb131176)) (q (w 0x31345004269812e 0x12042438a4104d7 0x169c13542978ade 0xa5c5bc85270fc6) (w 0x2b1c011813f0ade 0x5cc412838510e6 0x21d453184dd04ce 0x9a4171813f097a))) (w 0x25b44ff80970d2e 0x4bc09701f2 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,544992735355641897),(1,6198790622437203173461),(2,1134990677102043160),(3,127008492757151),(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(15,8412530502476195242009),(17,623958353717053171302341992533),(21,1035947774888738918),(25,125907236135081),(26,1787976885251530756),(31,10921269719486788083750),(53,869283245211238424),(54,972865490711093383),(56,76472749440406651670102080),(61,76170370389032406965518484),(65,122105418783589787358388268),(72,138546787590209),(74,13208337187768912715823),(75,564537231831354918107184029781),(76,127007083511974),(78,7563957791726800871560),(80,869283249036984348),(81,16980361423),(82,108202919607636518030991401),(83,53198639737299335484866695),(84,16980304079),(85,15973728467),(90,1333122667058069511),(91,15504023718),(92,11363649248705133256724),(93,106115020169364),(94,981897982155735094),(95,981897982156111924),(98,7637744768021773295756),(104,1531274456545263635),(110,98961885397017),(112,12101532538946816909380),(114,127008761372873),(126,9298285031266909650974),(127,9150292209824074612856),(130,12953534641),(132,7969952816526467080339),(139,3088743),(140,8449599696438547423365),(144,954848893111279751),(145,983009019136208714960300400665),(148,9187528006731908677784),(155,99135754523020228232028167),(158,1135026966690889852),(161,1139512972454248596),(164,999917878961823879),(167,83569326874679),(168,11953868506667541897220),(182,1139547607808778304),(183,106113140523038),(184,14647106643980539969540),(185,123615875171906914477318165),(186,981897982156210240),(193,129757876101316),(194,137453853048991),(195,67962785135264329750536289693427089414),(196,42041460261224562969931096611084288028),(198,15385724025360874119236),(199,810739199237718068),(200,139102986543301),(202,12953452716),(205,6443163679),(206,684599925623136277),(207,16980123817),(208,810733705034899477),(210,14899601567),(212,8043708269822064246824),(214,76473302878739515617616004),(219,12953575596),(223,10330307299411780313096),(226,124833028297934009629335590),(232,12483674284),(233,869283249036443676),(234,1837536825003573292),(245,2150150839503328814783444000325636),(246,74961296977426596993638548),(247,127557242003632),(248,8486285993161497190537),(257,247607956756593339174915981316),(258,13134568226422474448932),(270,8596993480850920480900),(276,9335052405979573805214),(279,14905446628856040955950),(286,106115691282591),(288,105015038804127),(293,12819202207),(302,139103119867934),(303,6443163673),(304,13134550211474074664996),(305,122057469034655),(306,130856783306911),(307,67),(311,8781695134059420057773),(312,16980361375),(315,15973490865),(319,139104999653550),(321,14899749036),(325,4464580466589988864008),(328,8191327264457542975623),(330,2072769),(332,1581216),(333,886458763716739078921877053478),(334,15503728817),(337,1396146124410445839),(339,8043748802220925706372),(342,12987449133546267705376),(343,137451705606319),(352,1139536613296603300),(356,106115355779241),(358,815248850004713617),(360,869291496649777305),(363,4464580457792821952520),(375,981897982156251301),(382,9298203975272059240620),(384,1040433780048076967),(399,108202919607636519910301769),(405,881489781753121847771413585988),(423,995412079304810661),(432,1135006070264832052),(433,869283249305419806),(435,122060220809287),(436,972883633055670408),(441,1139532764401844382),(456,80273342496835),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,99135754586074471910154310),(472,1612345848116297735),(474,11953868503918762827780),(476,11953940565911115702276),(479,70125667467949770584162437),(485,954875284611965060),(486,16980418747),(487,1026937276696404133),(488,1026937276964839556),(496,17613609726801645310645872814238875652),(497,12027664488512367419398),(499,12027736550504854511622),(510,963883583378350214),(511,1035941177416278150),(512,1035945575865442438),(518,227806659853984634505198206984),(534,118205822009398),(537,139104127295679),(540,20737630312),(542,15053020595190753755202),(544,112709740839044),(547,113809252466820),(549,89464348038150891925479432),(550,120406322233476),(551,13245226167367962869833),(556,3791270980257251462960290220463081835398078470),(562,129661279064764051601522700),(569,14764965984),(575,13208337187768711651407),(585,591805464962424588981524570308),(592,19932323944),(594,4464580462741496823816),(611,59488956659663841706005026728650768388),(612,15052948535398095282194),(624,15827720793143261036564),(629,990912328840544404),(658,1531276106215890964),(660,1134960438653132854),(662,129661795582611912733114394),(670,24093073512),(671,119688268305299409180672066),(677,9335169515514481582200),(692,138553297895580),(694,3088737),(709,972895730905170079),(713,16980238526),(716,16980435134),(717,16980123839),(720,959376134184804486),(726,15436906723),(745,1391662868097286164),(748,1121527164670107874),(751,8560329705974398263431),(766,13171430182774224076873),(774,136904567349449),(780,136903694819497),(782,574473094970082794893887996036),(786,1531274456680013892),(787,972894630453682329),(788,11363649245956354228265),(789,1035941177416278159),(794,1639378441399271468),(802,8449626711987856973988),(807,201218077605934),(817,139104127271089),(834,11363649242107861958661),(847,12953313437),(853,11363487112520941248532),(870,1387177408666705956),(887,1751936540138848260),(888,15348127970173423058976),(889,1769950938648330244),(890,1787965337157812228),(891,886396201694690895436865437737),(892,1751958533056086060),(893,14905446628855839596585),(894,1823994134176776196),(896,1842008532686258180),(897,9924825742699498405954),(898,126034501659974905484714052),(899,12953313425),(900,1769972931565568044),(901,3514653),(902,3547445),(904,886458763716739087169086742566),(906,127008492937417),(908,257522057164172478927826354196),(910,16980361409),(911,1026887242541228128),(912,1135029716073283614),(917,99135754568059523376398344),(919,127558852673712),(921,262470492037476332793191841836),(923,12544240880419607224340),(925,3514649),(926,3547417),(930,106114684543129),(931,16040542380),(932,3547421),(941,3350821),(949,12953321617),(950,3481897),(952,3547433),(953,126941269622481847775969294),(955,1783483730447679532),(957,1819512527466643500),(959,14352044320389790793794),(960,14499618272979467206722),(964,13134568226422474448964),(966,14942340130748496445506),(969,2531609),(972,589428548463732511108972005697780283940902),(973,1531274456545517588),(977,3547447),(978,138000857333908),(979,1031445275377049801),(981,8560262142083443769477),(983,76169742915970285777748092),(987,138551350992993),(988,954875284611965077),(990,8560320698775009566884),(995,257519336601526065335468851208),(1001,10920940888539839766533),(1005,3481929),(1006,3514697),(1007,7969952822025031950483),(1008,1139531116745236680),(1009,1878068121400131634),(1010,14610298737421724516418),(1013,108314043252870),(1015,6004316231099598000573751083728900),(1017,881451090740431394915691765796),(1019,12581143384562709635110),(1020,544742282195181600853513895964),(1022,309515538334606165947242061853),(1024,255046176938135870873455444041),(1027,3514711),(1029,981902380337037398),(1031,1031441426146336915),(1035,80273342496875),(1040,881516070503235683983752314957),(1041,1026900988382969956),(1044,16980590797),(1046,3514721),(1047,900800198816596040),(1049,954843394345042004),(1050,864771401797632064),(1051,1134987379439861884),(1053,16711868617),(1054,3121509),(1055,6899897530768982007965),(1058,2941225),(1060,3449191),(1061,3481959),(1065,963850593599782998),(1067,10330505466592283009044),(1068,15503966398),(1070,80273342496822),(1073,1035908187637710950),(1074,684627416702812184),(1076,80273342496864),(1077,1860053722890649650),(1079,981897982155816976),(1083,99135754568056224505602065),(1084,12544348966810663952413),(1088,107598382910851808959569961),(1089,126034354072493372836585513),(1090,51177427936563469212387987540404125700),(1091,8449581680390435315848),(1092,1117012568181407864),(1094,999917878961578119),(1095,63140865368410444705342629295335899156),(1098,71335183677961894102401192),(1103,1040453574210543748),(1104,869299193499607193),(1107,1116998269093740641),(1108,129757875667113),(1114,26296571794562482897592324),(1119,1040449724912705683),(1124,1031442526463713481),(1125,9298185943824139755625),(1133,1396149973305188390),(1141,8523368657784785150088),(1142,12953321631),(1150,99135754586070623149162501),(1153,16711999714),(1159,711649014467035166),(1167,972894627769245832),(1170,13208413748962578186278),(1171,13208413752811003355174),(1172,544994935452770340),(1173,126034243319974085320417305),(1174,125356876406952),(1175,118211795820679),(1176,31133566403654604560826376),(1177,1031423831812808851),(1178,13208364209366676987945),(1179,127007351972033),(1180,15385147564608570695757),(1181,574473094970082794893888102536),(1182,1035953266741813289),(1183,123314344747336099095494722),(1196,2150098845719447346883892655210500),(1202,89464348038143194538647559),(1214,8449599694788474871961),(1223,107598235323386772274356229),(1226,108202919607636520111628361),(1227,262468981064678267941168398340),(1235,1842020080779730948),(1239,102762421323924269040902169),(1241,27808430103891370167140360),(1242,16778797231),(1243,3579051193653321211912),(1245,126037194884609667079249988),(1248,990910129817165977),(1249,16711868629),(1250,107598235332395619655786537),(1251,2150190453584585897409895756611588),(1252,16980361406),(1254,1116972980930379896),(1270,13208337187768711503919),(1282,968384432145899668),(1287,107598235323379625314820132),(1291,881516070503235680685217357860),(1295,144295177574126863061208438789530416365572),(1297,36573843430019112808931369),(1299,12618036868861838114889),(1300,12618036870511105556559),(1302,3416421),(1303,11363577188362718978073),(1304,972895731106570438),(1305,3383639),(1306,3383607),(1307,1787965339640995844),(1308,16980476124),(1309,12544348973408069525524),(1310,7969952822025367494789),(1311,11363464594523139842073),(1313,977347095474798616),(1314,2072796),(1315,16980418780),(1317,869283249036984350),(1318,869282149592932494),(1319,1544781406935744532),(1321,118761685926047),(1322,977365238222078024),(1323,7933005266489204342919),(1324,137453853221023),(1325,137453383458975),(1326,102762089250996398223433765),(1328,119989023840511190087385094),(1329,3416405),(1330,240188780772708476631948460052),(1331,8596867351469420511256),(1332,1139538264443338948),(1333,8707894651363880632489),(1336,1139528917520589001),(1337,2072812),(1338,999917878962102407),(1339,972895730502197383),(1342,16711876809),(1343,255046176864326375480163336233),(1344,16980222109),(1345,7969952819276588228756),(1346,12953395360),(1347,1387138925356941332),(1348,9150274193224595308596),(1349,118760678555720),(1350,14295670931),(1351,12953567401),(1352,968384434159108228),(1353,118761685950662),(1354,1062977070777917636),(1355,626434233611070915574023757865),(1358,138003206561990),(1359,1139528917520195737),(1360,70126147164355531113824388),(1361,1126026915805282482),(1362,3416373),(1363,1035937876733272169),(1364,1535756613347213332),(1365,25692699239112873404039188),(1366,25692699239113973116993556),(1367,977365239832690760),(1368,2924885),(1369,257522057164249056065618214932),(1370,16980287645),(1371,128150748948012475185659933),(1372,3514709),(1373,9297843613625530097688),(1374,1044941227764777096),(1375,725165861937872960),(1376,725165861937872926),(1377,16980344941),(1379,3383655),(1380,2941285),(1381,13171443699621292458022),(1382,16980590685),(1383,10330320812410021150725),(1384,703187724824897537175839735820),(1385,905329639316308104),(1386,106114684526745),(1387,900803498021822473),(1388,11400556238304780271652),(1389,8560262140434176311432),(1390,16711852233),(1391,1387154318989631508),(1392,16980492510),(1393,711652309847171096),(1394,4464575992129231691817),(1396,1026940575633997924),(1398,1387141674270367780),(1400,12581147876616525348872),(1401,1396149973036736550),(1402,15504023750),(1403,89464348029142593159110694),(1404,1139534965237235890),(1405,12544222866021097578525),(1406,107598124629397786098835497),(1407,8412616123095850721344),(1408,1044961022799618244),(1409,1540282755446382662),(1410,105558955261977),(1411,136904768676053),(1412,16845750444),(1413,1071984268556165296),(1414,1135024760351801409),(1415,106114684543133),(1416,12544240884268099321929),(1418,13909259409475521249300),(1419,1116979577059991577),(1420,99135643779503741924089881),(1421,8412616116498780954676),(1422,1026930671908069430),(1423,16980287693),(1425,11363577185613537116185),(1426,1139538264443338916),(1427,1071986469257322701),(1428,16778649759),(1429,11363577184513824161817),(1430,8707786537483153735825),(1431,1531274456545304595),(1432,9335097462319832539309),(1433,5679282685921314877181950060199942),(1435,841875394796636959252603879444),(1436,1337586683192967176),(1437,12751593567),(1438,15975263202941212065817),(1439,247610980104290664207699984388),(1440,16980492478),(1441,702614874425565238),(1442,86867257507865),(1443,8560320698775009263749),(1444,10330415389651463372805),(1445,89464237222577360865640456),(1446,62870636653085369849487502),(1447,900806792731754521),(1450,130856783405215),(1451,267426484283608800526548410404),(1452,1121524414547656776),(1453,136904768675993),(1454,11437274089915827929119),(1455,122060287959253),(1456,87971199090697),(1458,972895731307806868),(1459,1121517267924459668),(1460,130857454641328),(1461,89464347903039054343880729),(1462,1026918033095172228),(1463,702608274738061333),(1465,2040037),(1467,117110136520861),(1468,262472306053458110236139733022),(1469,12544348966810663755796),(1470,2040039),(1471,131407143190700),(1473,136904567357641),(1475,1071983720075149383),(1476,124825428261900238379884582),(1478,1607802660835196936),(1479,12581165904211053658180),(1480,16980590701),(1481,136904834842678),(1482,3481957),(1483,99516809453721),(1484,16845807764),(1485,12544925480339727073348),(1486,107603732813436196976631876),(1487,12147826821),(1488,122060489285830),(1489,16980590821),(1491,6896633338210592205112012689809490),(1492,1139516820744831124),(1493,7969952822025031950489),(1494,1071983718196297894),(1495,15235195044),(1497,16779108574),(1498,968391031027835033),(1499,99135754491495030840434705),(1500,122060220833990),(1502,1139540463667945636),(1503,13208332683068834390054),(1505,1071984270167023814),(1506,122057536143519),(1508,138546787311647),(1509,138549069316183),(1510,1130533264211607716),(1513,126454441230423),(1514,9298185943824139460677),(1515,963875881762955350),(1519,107599010100150317097787465),(1520,11437445232199360462895),(1522,215511728767022),(1523,139102650622015),(1525,163423802254450952530827460612),(1526,120960507150420),(1527,106115690315806),(1528,9150589481488167305336),(1529,89464348038150891455676424),(1531,89464348029139843910148101),(1532,1071978771602137286),(1533,13208332683068297371689),(1534,139102650900639),(1535,127007351972016),(1536,76170185763930494244798588),(1537,107598235323386769858469924),(1538,108202698242201285109932073),(1539,70126147096801536703266948),(1540,972895731106570441),(1541,1139547059462455416),(1544,1117012568382709880),(1546,22079807592),(1547,120411020517574),(1548,1135017063770292289),(1549,127008761258182),(1550,93091900287288364071419924),(1551,2072749),(1552,139101174169624),(1553,11437229051170506792998),(1557,127558852591782),(1558,122060220711059),(1559,136904097587413),(1560,37480722203628425615786028),(1561,1017936125426655410),(1563,869287647956467848),(1564,1616826354777866278),(1565,16711868569),(1566,3088741),(1567,32038895664264827462058000),(1568,1531277205727518788),(1569,122060220833993),(1570,139105000005852),(1571,1639378441399271473),(1572,954849988058734617),(1573,25390246441303524251942918),(1576,14020088505352483135548),(1578,106113542832144),(1579,1035941177416278153),(1580,1044961021591658672),(1582,15975623494759893843988),(1585,16980345005),(1586,7785431306752970793092),(1587,11437445230550093045801),(1588,1004420927289032734),(1589,1035950523265114246),(1590,69521204589670402100879494),(1591,2072805),(1592,10330559509787811454981),(1593,138551418421372),(1596,990890882390327348),(1597,106113073643544),(1598,1044961022799421613),(1599,137454860181726),(1600,1062977070912282788),(1601,37480722203628425615786021),(1602,262470492369526738817313349636),(1603,2040009),(1604,13134550210374361653293),(1605,257522661737839327822798422036),(1606,31133566480230643780583444),(1607,12953567407),(1608,15200585535083281694728),(1609,267426484283635822124312592404),(1610,12544240884268099248148),(1611,3456759802610970310560007358970267057571020804),(1612,1387141674270367764),(1613,990910679573217413),(1614,1121513969188143256),(1615,16711753881),(1616,972888031169290375),(1617,1535760461839351828),(1618,14899724463),(1619,20871848040),(1620,1044961020786090148),(1621,1044962122311262409),(1622,125906229469332),(1623,118211795476633),(1624,11363577191111095369757),(1625,7933005263191407755400),(1626,8043649699386536173714),(1627,15089819494550180372486),(1628,129757942775889),(1629,106114214764697),(1630,106114214781081),(1632,1135012665455452224),(1633,8449581680390569533588),(1634,13893091487),(1636,16980418733),(1637,16979976351),(1638,2072669),(1639,2924853),(1640,118761685926095),(1641,972894631594926228),(1642,16711852185),(1643,981901280825409620),(1644,14899863742),(1645,2039913),(1646,108504818881517118028062745),(1647,977398225181523992),(1648,1121515609998917656),(1649,2039977),(1650,8560158537849188327559),(1651,11363757329598631878676),(1652,8560262141533687939208),(1653,12953313433),(1654,5111731787276176417501019619950620),(1655,206716306792489),(1656,70126220906298579530875015),(1657,136904567349401),(1658,206716307021865),(1659,990910679572709523),(1661,125906632220841),(1662,8781695141207319584934),(1663,212949263467218831024366600196),(1664,122060489294039),(1665,262463237744553761983627837444),(1666,981897982155882520),(1667,9298059812248247607377),(1669,2150158272886700134584118252052486),(1671,107598235323386772274618404),(1672,1067469673342738564),(1673,119860593524832),(1674,4464580490782197825556),(1675,10330361346455935025169),(1676,1139541563179376841),(1677,2072781),(1678,116010624778388),(1680,106115624067225),(1681,99135754568063921825587268),(1682,1031442526463664276),(1683,16980222149),(1684,11363649242107862130708),(1687,119687567288493311217205314),(1688,17614096571487847391846150224063021060),(1690,107598124516805045628854313),(1691,881444743842984925567394422825),(1693,36573843380487762640928788),(1694,1071983720075411495),(1696,12839492374438441771036),(1699,89464348029142593159110664),(1700,7969952814327443906713),(1701,89464347903039054343864345),(1702,4665489063924366846435385509355668),(1703,972895731106242695),(1709,16980418653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23d207cc64b0dbd 0x2e8c04b42699582 0x1654011c0230d5a 0x9ae0a78986812f) (w 0x7b44a84297812e 0x1a5427784d5021a 0x25c13488f50002 0x154c23941ed852e)) (q (w 0x25c011853903da 0x9a6372899e83db 0x66e0f680970335 0x66e0cd809712d9) (w 0x7b6011854704d5 0x254214fc6e5157d 0x7b414f8001150a 0x8c2a3855311ea))) (q (q (w 0x7b6011854704d2 0xa7e16582d503a1 0xc0c26f802902e1 0x12f40a082e302e6) (w 0x21d4531887f0e1a 0x5ce04b898682e3 0x116c4128cb709bd 0xaa628f8b790afe)) (q (w 0x350440c81711025 0x298c25e81410552 0x5c6133813f10ea 0x292c37a857d0fc9) (w 0x267c0148a850272 0x15446588a8709be 0x1c34531817101ea 0x504171887f10ea)))) (q (q (q (w 0x25c4a881730d2e 0x12f40f6829704ce 0x66c011851f0002 0x25e542897a8047) (w 0x231a0b8c0bb12f5 0x67c4bd417398f6 0x1ba437180031326 0x66e30b84248007)) (q (w 0x1ba409986e302e5 0x250a001c00303db 0x32ec47242978002 0x257a0b8c97b02e2) (w 0xa5c06c897b0176 0x2a1205dc4bd1a2a 0x15244bd81710ff2 0xa5c05d85390a8e))) (q (q (w 0x239c0f180968177 0xaa6371899282e3 0x11c401d85bf07a1 0x185c211825b0cee) (w 0xb742538981010e 0x79c2d1849d114a 0x13cc1e98097036a 0x1fd45318a33104e)) (q (w 0x12f426a817115f6 0x2d0424b8590812f 0x15740ba42bb9392 0x25c4bd42bd9502) (w 0x5c44a14097852e 0x25c2a4897b0002 0x4c05740978176 0x29340d7851d0932))))) (q (q (q (q (w 0x4141d781770fca 0xe2c5d18189059e 0x28a44718a810e0e 0x16644a0895515f6) (w 0x1b8c4ae86ad1752 0x136c06c80270dea 0x28cc13384bd09ba 0x251448281df06da)) (q (w 0x1b4c331838a815f 0x2bc29c854712ba 0x298c482836d03be 0x21cc09f81390282) (w 0x44a2869710ea 0x2be0118003012e 0x1b8c05dccbd1795 0x2be0578003033e))) (q (q (w 0x5c62c3858f02e9 0x4fc3db890b04e2 0xc0578023012e 0xe05787b71a36) (w 0x3c00a8013002d 0xe3748002802f 0x261a011cb6f1189 0x25e001814f0006)) (q (w 0x261c09f816f133d 0x344a04bc003012e 0x346c057c5870b1e 0x261c09f891704ba) (w 0xc04b86e51412 0xcf40ff82fe8007 0x53e32d8174812f 0x2f20b7c0130351)))) (q (q (q (w 0xb2412d40bd8026 0x5de1078cfb0c22 0x626128821d04b1 0x20820d4c3ab1a61) (w 0x8765168a630b4e 0x97600186e31405 0xa5e00186e91405 0x288414b819f1349)) (q (w 0xc000895704ba 0x23fc07488dc8003 0x23d407488d28007 0xa5e32a85dc84bb) (w 0x2732163c83f03a1 0x161c44442c980e6 0x18dc30585c28597 0xc5609c81a88623))) (q (q (w 0x28a421e81410e01 0x1f40398836862f 0xc7637a8d2e8633 0x28a420585710629) (w 0x12f40a083d9144e 0x2e745588b9a862b 0x38400d8a1e8643 0x2ae4581840f1622)) (q (w 0x20e44208a330fba 0x322c2dd81390282 0xea425e85a707b2 0x170c01c8d108037) (w 0x28cc18b40398b8a 0xc5e5c784da81c3 0x98a192c32b09b5 0x2ae45884263978a)))))) (q (q (q (q (q (w 0x18e41de85c8864f 0xcae09f89208653 0xb2a190c10d0641 0x248413882cb8b1e) (w 0x14bc2b3432f827e 0xcee1d48316866b 0x241a1a1cce312ed 0xd2e2b78577030a)) (q (w 0x1f8c26f82fb0b75 0x2ab217dca63145a 0x12f4400434d8402 0xea45278a2686a3) (w 0xaac11c435f897a 0x28cc3ed83148557 0x289218ac7f50ff6 0x4fc4c843658dce))) (q (q (w 0xdee259867686f3 0x240a1bec36d070d 0x1b9c469437f8b4a 0xe563168cb8870b) (w 0xd321cccb7313fd 0xde4490434d8766 0x194468c82ca86f3 0x20a1dbc6ad1766)) (q (w 0xdc45a0408386aa 0x4cc4c843d18cba 0xf7e0f98b2a87b7 0x28b417d86a30649) (w 0x163c05e42fb94c6 0x192c57040bd8b0e 0x211c58189950ade 0x169c1d482fb1006)))) (q (q (q (w 0x131a17dc3d9097a 0xea45554325958e 0x2aa426e43e583f6 0x1b4c3168880880b) (w 0x2eda217c53909b2 0x1dc41924431894e 0x7ec2dc88431072 0xaea192c2e30b4e)) (q (w 0x321c46642bb836e 0x10d42018c9c886b 0x9da21bc4ef09aa 0x17f4440443b8cce) (w 0x11463358ad4888b 0x29142b3852f18fd 0x11443568a731a36 0x114626a869b14e6))) (q (q (w 0x28d40e24437886e 0x268457f8444838b 0x18b429c8b731332 0x327c3568a730d9e) (w 0x111625e8ce3128a 0x115e4bd813f1215 0x10de21b8445118d 0x111635b845102e5)) (q (w 0x192c2b7844f0149 0xf6435686db1392 0x11140b68960889f 0x73468b416d886e) (w 0x1a74094869a886f 0x52c094c4ef09aa 0x1a04559416d82da 0x7ec1d483e5088b))))) (q (q (q (q (w 0x6a61c981a887cb 0x324a228c70d060d 0x336c0b6445f8752 0x2304289894a82db) (w 0x11f62cd859888e7 0x1a12240c6530ce9 0xf2a242c0f70ba6 0x170c01d83cb9a4e)) (q (w 0x18dc2fd84878b82 0xa7456a44898b56 0x12a62a488fe892f 0x3dc1d984450909) (w 0x17040d685c4890b 0x16642198670835b 0x1712219c29d0ca2 0x19c21e2c3c5042e))) (q (q (w 0x12bc33b44ab8c96 0x1abc08283bd05de 0x27fa177c5c30b82 0xbba256c9510bea) (w 0x18dc5d183cd0d0e 0x25bc2fa894085df 0x8441e585c089b3 0x8462d583110c6e)) (q (w 0x1db4425898f098d 0x169c3ce879f145a 0xe1a188c2e303f6 0x31bc50843cb8b36) (w 0x14762f680008a2b 0xbba28fc707116d 0x4c41742ef8c12 0x21fa290c015001e)))) (q (q (q (w 0x1e4c183445188a2 0xf962fb83e48a47 0x2e8c33886af029d 0x22542e082891a4e) (w 0x268c31b85ab0b86 0x8ec2fa85ef1342 0x8444d1414f8bca 0x100c2f985ed1342)) (q (w 0x53e0a789450bca 0x3464108c17108ad 0x1ab42f28bb30ca2 0x26a4000814f1332) (w 0x53e14a84d502da 0x268c2f38ba31341 0x26a400086ad029e 0x12020a7c29502da))) (q (q (w 0x18f433b4481895e 0xa7c24081750966 0x2eca14fc6af0d62 0x268c14f88290422) (w 0x17cc2f389451332 0x26a400085e50bea 0x19ba108c16d052a 0x7440ba8655095e)) (q (w 0x18dc5d183cd0d5e 0x16ac59885c1077a 0x17e42f789991346 0x2ef214fc6370bca) (w 0x18dc14f8945041e 0x42f282111342 0x53c0b682951352 0x1a6c1db8378829f))))))) (q (q (q (q (q (q (w 0x1ac45bf85d882db 0x902108c63f0d0e 0x29cc2cc83d10c7e 0x5b434d89de853f) (w 0x180430189de82db 0xc944c0416d82da 0x1b3c3168539090a 0x276c0fd86ad14e6)) (q (w 0x1a6c2f2861313b2 0x259a1dbc16d097a 0x8121dbc3b7190e 0x14ec07042058bd6) (w 0xc0c20283af0f22 0xb8c25e834d155a 0xafc56c809681c3 0x281c07080f7192e))) (q (q (w 0x89c18881410272 0x7ec2f5899105c6 0x272c4bb8a111432 0x53c0b683b7143a) (w 0x4e41aa81ea81c3 0x31bc070416d97c2 0x256c643894a81c3 0x7ec5ab40e181c2)) (q (w 0x4fc48c41eb8bee 0x7aa188c989053e 0x29cc3168211159a 0x7aa108c4bd0622) (w 0x2462188c4bd199a 0x4fc2f8844f0496 0x18fc18889891416 0x92e53984bd0c5a)))) (q (q (q (w 0x180412542118422 0xdfc4b842118422 0x14e41a58a27062e 0x1b3c316863f1006) (w 0x12f43568a73031a 0x17dc2018b1b12de 0x846070821112de 0x1b3c316853903d5)) (q (w 0x38425e86ad14e6 0x8444b6821113fe 0x2e8c343848683d7 0x7aa108c6070c6e) (w 0xa7c48241eb96e6 0xbea125c943027e 0x92c4aa429f8bd2 0x254a125c941053e))) (q (q (w 0x7ac125829f96e6 0x4dc22c41eb81c2 0x12f43ee8ab91a46 0x102a09bc3a90bee) (w 0x2bdc251821f170e 0x1bf442d86fb0c6a 0x1f6c32980b5196e 0x2c442ae87fb1112)) (q (w 0x1adc540842f0da6 0x3d447f80e301ee 0x16943b784bd07ca 0x16f43168d371432) (w 0xbfc19980970bee 0xea44208afd0d02 0x28744e581370f2e 0x1454503814f03f6))))) (q (q (q (q (w 0x3840f5897712b6 0x2d62fd8c80812f 0x3862c3858f0a41 0x32c209bc6430da5) (w 0x7d417f41eb85c6 0x88e11182488497 0x2e8217dc05b0491 0x14145af43118b06)) (q (w 0xca63048328862f 0xa421a5c5eb1389 0x141448f42918a12 0xdfe1cb8996869b) (w 0x2faa138c58d04e1 0xe4c59f439784ce 0xede2f7844a875f 0xa6a1e8c5f71a6d))) (q (q (w 0x17ac192429b8456 0xf960fd84c6864b 0x29fa202c5e91329 0x2f40c2442f8752) (w 0x1ab460f8829017b 0x3412225c12d1212 0x2b842c785871a36 0x4fc49a88bd0c96)) (q (w 0x12f426e87f5158e 0x231222cc6ad159a 0x1164533444b8896 0x1a6c225813311ae) (w 0x250c09988c08897 0x9fa225cb7d0896 0x2ca45a0836f86de 0x4fc49a89110c96)))) (q (q (q (w 0x137435687f5158e 0x2dcc4ed84bd13b2 0x144c2398981159a 0x1ab4225814b0d3a) (w 0x10bc5c9444b96fa 0x1ab44c5869b159a 0x2ca4496827e88b3 0x1ab409f891b08e7)) (q (w 0xdc41b7448196e6 0x1cda1b7c6ad1232 0xdba1b8c4bd0fee 0x12f4227813f16e6) (w 0x120411383710be2 0x128c618436f88b2 0x117c14085750ae2 0x169c646835f062a))) (q (q (w 0x179414f84bd0e6e 0x25544a1869b12a2 0x99c225836f12ae 0x338c04b86b716fa) (w 0x72c03281528503 0x2b1c3b683e48397 0x4fc1408990853f 0x182453443159242)) (q (w 0x307c165818486bf 0xa0418a86ad1052 0xc566ad84dc8503 0xcbe68d832f1321) (w 0x2d0a1b7c1f90605 0x2c742f8842f0642 0x12f44c0898b1312 0xdc62778c9c8643)))))) (q (q (q (q (q (w 0x2e5c10d80191169 0x307c13382f90302 0x22d4012801a8033 0x23ec47b88ef11f2) (w 0x346c070401b84ce 0x307c3568911030a 0x24642a4842e804b 0x4fc00d8bd3004a)) (q (w 0x6413f8ccb05f2 0x52c3568b7d0642 0x1a74289869b0bca 0xa040948b73125a) (w 0x332c4824019812e 0x24b44a18143027e 0xa0406c801916e6 0xb2c1324019812e))) (q (q (w 0x152c32b832b058e 0x264460f8a81148a 0x248200dc019012e 0x159c297813f030a) (w 0x13545228a7308ea 0x264400d8c1f0d5a 0x4fc48b40198032 0x24b413f8ccb0037)) (q (w 0x25c00c89870d5a 0x6600c8a0716e6 0x20143d1884b0e21 0x338c00c40259012) (w 0x179c4aa4019865e 0x245a04bc93d12a6 0x261c68c813f015e 0x1ab43288bb313ae)))) (q (q (q (w 0x42f289ff0be6 0x38600c814f0dd2 0x1ba4094c71f1401 0x38400c814f0002) (w 0x6c4c3401998de 0x17cc2f389da81c3 0x27642f68a0a8287 0x3c1d041438286)) (q (w 0x22120a7c013002a 0x2e605c83070402 0x6062ac855f02dd 0xf245a3803709d9) (w 0x16ac2ff87bc830b 0x15642af88888437 0x15642af801684cb 0xa0623884e4802f))) (q (q (w 0x1dea05cc22f0171 0x335a117c337068a 0x541cd42c78a5e 0xc861e483c70026) (w 0x2b82197c1331689 0x110c2c8444b8b1e 0x157c05f4443887e 0x1c9407d444f8ab2)) (q (w 0xbfa22cc2670dde 0x126c029445f8d06 0xb221fcc3f90bc6 0x3c437e42c980fa) (w 0x18a2117c22f01be 0x2a54661447585c6 0x120631b83c10c12 0x312a242c0f10d09))))) (q (q (q (q (w 0x1392243c30705ce 0xf9224dc559099a 0x1db44258d2901e2 0xb8c3ce879f154a) (w 0x131e1ed88dc81e3 0x2912293c32f15c5 0x6061b68cc50302 0x29145d1855915d1)) (q (w 0xaea295cb1f0d5a 0x291453985590c7e 0x7ec49442bb89de 0x21c56945418c5a) (w 0x15561138b888aa3 0x1b3a1d3c4a3074d 0x992038c17100e2 0x2c7c1658a450146))) (q (q (w 0x1ba415d845682e3 0x5442b785a28577 0x61c32587cd0dbe 0x16dc0a08935177e) (w 0x1dc45168ac7105a 0x21d4439887d03fa 0x89c67a892910fe 0x21742d385e704ce)) (q (w 0x3c0e3819f0302 0x21bc009802b002a 0x14e42ac80170c5a 0x291453987070a56) (w 0x6458f847d198a 0xc2a00bc36d156a 0x5c15d402b840e 0x1ab458f8070802f)))) (q (q (q (w 0x5e37482bb002e 0x1c645b806513bd 0x5c20a8c01706f1 0x112a00bc151002e) (w 0x1f4c69441518cae 0x81442187710e1a 0xb8c2f581fb064a 0x6065c88171844e)) (q (w 0x1c3463383770c51 0x2d2a0c3c2e30f46 0x54a0cfcbbf108a 0xcfc07381c78a46) (w 0x5442ac8d048577 0x4fc58f88bd148a 0xb2e66a88c519aa 0x2f45a243258266))) (q (q (w 0x2c7c1928c1f0d5a 0x6a00bc0170596 0x329c57940bd8b1e 0xc961138bbe8597) (w 0x195c4c380bd15c1 0x2c7c52285591a26 0x4541864017802e 0xdde2c781a4817b)) (q (w 0x17dc0fe83ad0b75 0x115e1b68cc48897 0x148e2ac855f1a25 0xaee0e081fb0575) (w 0x260c192811719e9 0x644a6847d13d2 0x4fc489447d802e 0x192c5a0836d0a57)))))))) (q (q (q (q (q (q (q (w 0x1a5c4398ac7080a 0x155e2f980170032 0x155c4f486050865 0x1ba44cd847d1306) (w 0xb1a219c019002e 0x27242c98a451a36 0xb1e00c80170b36 0x61c489847312d1)) (q (w 0x2534192884f027e 0x6400b89e70d5a 0x266c4e989e91306 0x2df400b8019058e) (w 0x279c4f2843313de 0x61e00c801713a6 0x10cc239cce313dd 0x5c4e989e713ca))) (q (q (w 0x61e63781870032 0x10ce3b882270f31 0x27bc23ecb590d35 0x100c163899b0dd2) (w 0x5c00c89e5030e 0x33141bb8240802f 0x2f42878d48830f 0xf0428784e4817b)) (q (w 0xb1e2878cc28483 0x7ec31484871105 0x121e02e89a686ef 0x2d222abc05d159d) (w 0x2f8405c457980ba 0x101450a40b98dfa 0xa845f2457b8c3e 0x15ec2028bbf0f02)))) (q (q (q (w 0x18441e084228af7 0xc7e325831e8afb 0x15fe4d185e71341 0x107a2c0c113180d) (w 0x3a2c7c4290096 0x2aca2c8c4af0966 0x17dc1d487190d06 0x14f42e7459383f6)) (q (w 0x16563298bc28a7b 0x13722cbc7ab0735 0xcc4082459995be 0x8841f0459b870e) (w 0x14fc2a1845887c3 0x116613386f50fca 0x150e276858109c9 0x1a5a231c4630125))) (q (q (w 0x28da228c33f08a2 0x328c43c458181d6 0xeac555459f81ea 0x644b545a983f2) (w 0xea43c445b192d2 0x16d603282d68b67 0x16de405801919ad 0x16fe245801307fd)) (q (w 0x170e32d83f50bb5 0x32625b82db0191 0x6ae0d584990161 0xb6e57a8051016d) (w 0x20d2125c3470495 0x2df44f443478dd2 0x173600f894e8933 0x173e2c9867f0e6d))))) (q (q (q (q (w 0x174e2c48583017d 0x353c2cb45d98e2a 0xfbc45f8509083e 0x17f600b896a8b2f) (w 0x1c22300c6071541 0xf8c1bf87d1038a 0x81413d8244838b 0x28b443f877103ee)) (q (w 0xec40e2427b90ea 0x33fa0e2c8730002 0xedc18d8041019e 0x1e8c113829b13da) (w 0x343a067c1c50ee2 0x18dc05a41c5999e 0xc5c63584fa816b 0x102a30fc5050996))) (q (q (w 0x11fe23f862187ae 0x175a311c0e314c1 0x1a5a319c22d07ba 0xffc27f46438bde) (w 0x1b7436f86890cae 0x193624583fe8c93 0xed22e7c0ef0b9d 0xa7c3ca46558f9a)) (q (w 0x186214fc2e30f22 0x19e419d46198a0e 0x44c274433b8cf6 0x174442487728cbb) (w 0x167e1a4859e8cc7 0x298c5168a0f09b5 0x16561fa85948ccf 0x2c0233dc607160d)))) (q (q (q (w 0x1614680467d8c0e 0x1a8e2c884288b0b 0xc8221cc439150d 0x227c27d852f0922) (w 0x1a45f946a58996 0x1aa603482d68d4f 0x1c62357c4670ce5 0xd2418346b18b4e)) (q (w 0x133c3ef46bb81ce 0x1be417686ee8d7b 0x352a176c3b50f86 0x11541dc46bf8bf2) (w 0x11560fd86b08773 0x1972358c2dd04a5 0x156c27343c38786 0xd2c1138aca8cbb))) (q (q (w 0xa7a362c5eb0b4e 0xb8c31486c5075a 0xdc069839c8c53 0x1b46320837a8d8b) (w 0x1b8631c860b0ced 0x1bb621f84490ad5 0xa9e15383e9001d 0x14bc2468469017d)) (q (w 0x25bc21789708dff 0x42e085815c8e1f 0x270c4b5801712f1 0x1c4e03489b68e23) (w 0x15742e980a3017d 0x30ec46140a38aca 0x2c6c47287158e26 0x1b3c41d80a312ce)))))) (q (q (q (q (q (w 0x1c442d889690d5a 0x25044b68b7312f2 0x2c08f40a399c6 0x1b3e0f2876a8b63) (w 0x169c2f88cdd0ba9 0x1c6e09589068e23 0xf74207471f86da 0x1c9e03383b68e47)) (q (w 0xb7c394c1e7071d 0x78c21d838e8e7f 0x2c3c09689068e83 0x1a6c3a088c30876) (w 0x259a3a1c96b12ee 0x1a7c38d474b9076 0x1d04350474d92be 0x25dc3a688c30a16))) (q (q (w 0x2c6c38a47418e86 0x25043a088e516e6 0x270c4b484030686 0x25dc3a5897712da) (w 0x2dcc5be870e8687 0x154c4b38ce31282 0x1d0447289770146 0x321c1a1896b12d2)) (q (w 0x374461470f92ee 0x25ac4bb870f19aa 0x18b425540dd8686 0x12ae371896c8687) (w 0x1c3e1b586b30db5 0x2ffc3288235017e 0x63c14e82db1956 0x17bc4b389710b56)))) (q (q (q (w 0x17942fa84d90bf2 0x63e11d80dd0002 0x136614e8bff0bb1 0x18f4255c4ab12f1) (w 0x176625980dd0cee 0x263c2ea8bfb019d 0x21cc13d8a2d158e 0x169c34b887f10ea)) (q (w 0x114c2ec860912de 0x89c201897312c6 0x13644b885ef12be 0x33e06e818f12d6) (w 0x249432583d317f1 0xd8213dc227126a 0x2b1c13d896f1992 0x17bc4af869710e6))) (q (q (w 0xa0c06e84d912e2 0x9ee0c7896b0ba6 0x7cc493832912dd 0xae413b82450c96) (w 0x1dc4563827b019e 0x25b434b887f10e6 0x13644b882270bde 0x257c0c7896b0a12)) (q (w 0x1c9c45140cf81ba 0xae414e82df12e2 0x1b8c63c427b81ba 0x12d445184310752) (w 0x176606e85f908d2 0xc8c29680cb0a49 0x1be43bf86ef127e 0x1d4c3ad829b04ea))))) (q (q (q (q (w 0x101c3f783b7048e 0x21f44b989630756 0x298c43f87710f46 0x1a5c4398ac710ea) (w 0x9d61eb82270bf2 0x1f943e980cb0de9 0xc6c13a8c4109be 0x1a0433c867f07ae)) (q (w 0x89c2e885d70c66 0x19cc325865112e2 0x25cc4b1896f0c72 0x298c43f87710f46) (w 0x1a5c4398ac710ea 0x228a065c4530bf2 0x32c1d484310e7e 0x21f43ee896d0bb2))) (q (q (w 0x1a5c43f877104f6 0x33c4b380dd0bf2 0xd0c2d940cb92be 0x8ec4b8861b126a) (w 0xd8213ac5af12ce 0x9d4328829b95c2 0x9d64b385f90d2a 0xc8e32885fb0ce1)) (q (w 0x19cc35985bf09fd 0xc421a1c6d90156 0x195c2eb80bf07a6 0x25c411383430c96) (w 0x259c2fc863b0646 0x9d44b640bf8ba6 0x174c14180bf12de 0x28b4563827b0196)))) (q (q (q (w 0x21fc43a88730ee2 0x33c4b385f90d2e 0x63c4b580dd12be 0x257c38f8386817f) (w 0x257a065c0bf1186 0xb7c4518063076e 0x21fc3b880cb0572 0x2fc46189710c86)) (q (w 0x2a041b040cb81ba 0x17ec58d871311ca 0x230c2e9896d16d2 0x194414e80dd017e) (w 0x25ac06584d912ce 0x1c6c4af40cf831e 0x194406786df06da 0x2fe05f88c30196))) (q (q (w 0x35a065c4b318b1 0x14d434940cf85ea 0x13a2069c0d309f2 0x132c06984e70d4a) (w 0x18e40c140d78b56 0x35a13ac321031f 0x123c14d40d7801a 0x154213dc96d0dfe)) (q (w 0x12e405882910472 0x2fc4a0838f03ce 0x19a432c865117fa 0x1bfc374829b12c2) (w 0x113c4b484690bfa 0x1c6a13dc27b12da 0x1ba44af896117fa 0x25b413d88c30bfa))))))) (q (q (q (q (q (q (w 0xa4628484f884f7 0xa6e57a82db07f9 0x28c213dc27b0955 0xbd6247848b0156) (w 0xc8e05186e712d9 0x13f21a1c63b0305 0x1fc63243b7854e 0x101e2c48ae087fb)) (q (w 0x343c2d9821d1905 0x17ec2ca421d945a 0x12ae36b8672891f 0x2fc4a08a8f05ba) (w 0x174c31e86e912c2 0x28c4bb827b0bfa 0x1c744b040bf8d6e 0x113c4b480bf0dd2))) (q (q (w 0x28c4bb896d148a 0x1041f340a38d6e 0xd82020c40b0826 0x28a05fc4ef0bfa) (w 0xdfc26d40a38152 0xfec27d40ed81da 0x1dc1f6857c84f7 0x9f613e85bc86c3)) (q (w 0x139a1f3c0110b61 0x105c62b444f99be 0x23ca20bccd109f6 0x15ea26cc8d101ce) (w 0x741da45258b96 0x137422d83ae876b 0x19fc38c445b89be 0x14b637389f289bf)))) (q (q (q (w 0x2be229ac6e910d1 0x854322457b89a2 0x233c00c88d08afb 0x253400c894e8b2b) (w 0x16fe19085c08b63 0x27ea2cfc4bd0b3d 0xf9a2e9c9ef0032 0x133427484e50ab6)) (q (w 0x17f63738a068bb3 0x6fa1a1c3c10685 0x4c437a41bf81ce 0xd3c05a45578aae) (w 0x32b205ac6370306 0x18142d5820f0072 0x139e2b084e6869f 0x6aa076c0ed09c5))) (q (q (w 0xa1c23141ab8566 0x32e30480ca850f 0xf9217ac58905e9 0x17c435343e585c6) (w 0x186e1d4866688c7 0x353222ac5eb08a9 0x17ac219463399a2 0x16a607b85a88867)) (q (w 0xdda176c39305d9 0x17b450d4377954a 0x179c509439393c2 0x3bc4bc46459436) (w 0xc04358466791be 0x16ac63e820f19f6 0x63e1de818e8603 0x19e650985f512b9))))) (q (q (q (q (w 0x1a964f085f912b9 0x1a9e1ce839f09f5 0x28fa358cc230489 0x44418946ff8692) (w 0x18dc5e68ba28e2b 0x1c7e0838cf68e37 0x103a393c6e313ad 0x4f21dcc4110772)) (q (w 0x1cda3a0c6b3031e 0x17dc6a34743897a 0xf640128a268e97 0x9625e82270be2) (w 0x42a270c67f09c1 0x3ac1f2410b80fe 0x1db43ce8aa51a52 0x2cf23a6c79f1096))) (q (q (w 0x173c2c987ff0d02 0x2aaa2e7c0ef03f6 0x73445c4445888a 0x1d4609989928e9f) (w 0x282437480bb1355 0x2ee3a888df144a 0x20da3a9c2dd0f6d 0x4f23aac1110202)) (q (w 0x194449b82350e1e 0xb6c05b8cab0f6e 0x1a942f78a1b0b56 0x179405d895d0cf2) (w 0x2ee5048a250002 0x2dcc509470f96fa 0x1c3c50d85eb0eaf 0x237a3acc95d0176)))) (q (q (q (w 0xecc14f475b993e 0x91c00e845a8ebb 0x1e5c3b68ab90272 0x89c55583030f2a) (w 0x116e25e82e30282 0x257405d81fb0ead 0x75c0ad475792f2 0x36448080551796)) (q (w 0xc0c57d824711be 0x2a94531876d1646 0x89c3ac879d0f3e 0x28244bc82e312ba) (w 0x20a0adc757097a 0x288447689ab067a 0x1db45b082468ebf 0x75c3af8aed0f2a))) (q (q (w 0x3d407b89010dfa 0x2e220ebc9cf01b2 0xc761d583a5063a 0x91c22d801d07c9) (w 0x1e54563876d063a 0x75c55583030f22 0x319c0998bcb11be 0x1d644e78a2102b6)) (q (w 0xb8c0a0895d044e 0x1d5c25e8a0912f2 0x1c3c50d401d8272 0x33b200ec01d02b7) (w 0x300a0ebc5390a92 0x22844d5431d83ee 0x288415c831d0106 0x144c4f0431d86a6)))))) (q (q (q (q (q (w 0x26ac0eb8369085e 0x91402a81f70106 0x2824510831d0492 0x237c4ae82270eb2) (w 0x169c00e80bb0266 0x20e43b3815b1426 0x3640868b3683af 0x1fe03f87ae8493)) (q (w 0xc76186816105e6 0x75c01289e10a26 0x273c09c8bcb0dfa 0x257441c898f0176) (w 0x9240ad85a70eb2 0x4cc46f8a130fea 0x9625e8a09003a 0x20dc03a86131275))) (q (q (w 0x144c26a81110202 0x27841e98513063a 0x945198b891606 0x7405d813311be) (w 0x56c4ae82270282 0x2dcc05d401d8eb2 0x4cc3ad401d803a 0x87442340258176)) (q (w 0x2dcc50985a7177e 0x12f44e7802513c2 0x25740ad82270eb2 0x742b885750176) (w 0x278200ec9931412 0x161c36e4025990e 0x338c05d415b8d66 0x77c5e5401d803a)))) (q (q (q (w 0x335451240bb98e6 0x2bb41178a8683af 0x14c41798aa2843b 0xf142d084eb106e) (w 0x8be26683c10b56 0x330a22dc0e513f9 0x4f441b84cd006e 0x10a421284af07e6)) (q (w 0x86c287880f00fe 0xbda275c18f0782 0x248c006858716aa 0x133409682191546) (w 0x19443a0813d045e 0x16ac65582db15ea 0x237c0c783430436 0x286c00e89f109d6))) (q (q (w 0x19e4352895d0bde 0x286c2d5845b0bca 0x257433c86a50bde 0x57e08a815e801b) (w 0x4540b08a8d00fd 0x22c297888c80ff 0x2ed4265803100f6 0x78c05d89fd1382)) (q (w 0x4540b0815f03ce 0x28243db81d68063 0x582018c07f0062 0xc408a81090632) (w 0x244512403180fe 0x26aa03fc0310a22 0x14144fe807f0176 0xd3c1c940318062))))) (q (q (q (q (w 0x24ea03fc0311196 0xfc4043820f0c2e 0x27f42848101106e 0x44401889f1003a) (w 0x7450289fc8117 0x96a048c03113e2 0x21c30b8a090ea6 0x744fe8619144a)) (q (w 0x244045803113e2 0x24663987b68117 0x1edc05dc1b7151d 0x4265048313040e) (w 0x284c2b7861b0de1 0x7cc103820f0506 0x75e30a8b5a82bf 0x744fe8109144a))) (q (q (w 0x27f2084c03113e2 0xc44f8801d03ae 0x2f542b78a6483af 0x96c128860b0292) (w 0x79c16e8d0702be 0x744fe85490f6e 0xc64086890101b2 0x55c0888101106e)) (q (w 0x75c512807f0212 0x27c404589e1036a 0x6a203fca090062 0x2892045c4bf0982) (w 0x58c2858a090122 0x424080831900fe 0xc44f8801d13fa 0x138c04584dc80ff)))) (q (q (q (w 0x4262848ca08117 0x2822086c02f106d 0x30ec51240918122 0x744fe80910293) (w 0x3472048c03113e2 0x13e444684d3021a 0x740a489fc821b 0x1edc0a4c03113e2)) (q (w 0xc74683415f9412 0x584086856f0b46 0x24042a481e7036a 0x20b400e89fd03c6) (w 0x1fc006869710fa 0x27c4048815f1412 0x168a086c1490062 0x13ec2b783f11a0e))) (q (q (w 0x1d5412484bb09f2 0x24042a481e7036a 0x298c00e89fd03c6 0x1a5c43e882d10ea) (w 0x57c504807f001a 0x52401889f10122 0x1a44186410d821a 0x168c1e9856f09fe)) (q (w 0x21f43ee882d0822 0x278468380670d2e 0x27f4086850902ae 0x340da895d003a) (w 0x5240f388b900fe 0x27c40f189010a92 0x2440af8a090062 0x2461e3857c8063))))))))) (q (q (q (q (q (q (q (q (w 0xa0c27c813d0a36 0x115c0ad86870d12 0x43649180fd0e42 0x54a0a4c6e70039) (w 0x1f341da415f890e 0x4c46258b3302be 0x6a61ea872a82bf 0x7f42d28d3d048d)) (q (w 0x25820ebc5f70896 0x37634a80dd0646 0x1a34603802f0f79 0x9262a38624845f) (w 0x75a18cc06111f9 0x75e18c806107a6 0x25da18cc58d1885 0x2fe4b680dd017e))) (q (q (w 0x25dc37180a312f1 0x2fc4b5896d01ba 0xb74302872e8147 0x3760248238817f) (w 0x27ea18ec4950c55 0x1dc4358432399c6 0x3262110c2210f46 0x3d4673434381ea)) (q (w 0xca401f80ca878f 0xf5631c85c6807f 0x1b8c4ce829513f9 0x16ca225c9f30dd2) (w 0x27c222dc697187a 0x237a243c0170dc6 0x1fe00b807f0266 0x264a24aca8d1801)))) (q (q (q (w 0x282203fc01700fe 0x70c35444bf803e 0x140450489e109d7 0x240406c803111be) (w 0x4cc4fe45878236 0xc446f85870b43 0x12fe10a84be8b0f 0xc446f823d0616)) (q (w 0x189609589228c33 0xc446f81330c32 0x18ae09588de8c33 0x18664ae86191325) (w 0x28240098091003d 0x3344491823d0b0a 0xc446f85870256 0x12fc189409189de))) (q (q (w 0x12fe01888df047a 0x244095892309de 0x237c2d0803111be 0x12fc49140918062) (w 0xc446f812b0266 0x1a3c3488091092a 0x264c006895d0c32 0x1256234856a8123)) (q (w 0x16ec2dc845d02bd 0x1c84621810c82bf 0x7c09586950062 0xc446f84ef1412) (w 0x1684048899312ba 0x2464c9803111be 0x4362d585fb18f9 0xa4a25fc54913e1))))) (q (q (q (q (w 0x16245f8458583e6 0x16865cc80a28b0f 0x77c09f8c9f1221 0x260414c8695155e) (w 0x252a289c69d0a26 0x13bc6718b73003e 0x16ee46689d70a2e 0x18664fe801d13e1)) (q (w 0xb8c694875d08a9 0x1a962a384dc8cf3 0x1aa6171874d18cd 0x6fa352c6830d49) (w 0x27ca0dfc6ff0f26 0x7ec35d46b18266 0xac411c46f19296 0x76e0ed8b4e8563))) (q (q (w 0x1e5c5ca873b02bd 0x76c47786f10f2a 0x17942d381fb024e 0x276c5b9869b13b2) (w 0x13544e18b7d13aa 0x338c4a589ad036a 0xd2c33c8b1c82bf 0x1e545be8b9513b6)) (q (w 0x252c5b989d90de2 0x57c4e980ef19c6 0x298c3528d2883b7 0x2dcc39a89d9154a) (w 0x7944eb88ab086e 0x274c07781db11de 0xa64671894b02be 0x57c14a89e082bf)))) (q (q (q (w 0x5c46f415f990e 0x144c0af843483b7 0x10d4099898082bf 0x16ea0f2c513190e) (w 0x1a544ea8a8b1386 0x57c05181e5190e 0x160c680415f8a26 0xfb61f6841e83cb)) (q (w 0x7440db8b090661 0x5de04381768663 0x2c5221ac2d90da1 0x1fc04845bb81de) (w 0x237a03fc9fd0c32 0x84c38a40918062 0x151c2a688f08427 0x1bc615384fe8d4b))) (q (q (w 0x312a387c01713e5 0xccc517472b88ba 0x278c2e789d48e83 0x16562d889f50b2a) (w 0x26844cd85cf1331 0x3a40e089b28b63 0xc9c3cb41c18aa6 0x2e542a38a16864f)) (q (w 0x1d363cb8ab90f2a 0x28a3a9c5cf1425 0x19fc222401f803e 0x16c446345938b26) (w 0x24442e788bc8b63 0x138457e47559232 0x2adc1838b950f2e 0x154c0fd834901ea)))))) (q (q (q (q (q (w 0x17dc0fd859289c3 0x159466b45938752 0xfd42f045658aba 0x28ec00e46538ca6) (w 0x8843bb47578032 0x1d3436687ff0496 0xb8c2fb81fb1622 0x52600c81488eb3)) (q (w 0x1c623adc40302bd 0x13923aec2e303f6 0x32623afc4cb0a06 0xcb44e447618682) (w 0x1d623b1c5830af6 0x99c2c981410c46 0x1f623acc547097a 0x19723b2c4310c36))) (q (q (w 0xc34051465d899a 0x252c1d4894c861b 0x1dbe007839e8ed7 0x101a2e6c5cd13e5) (w 0x1b9c4ae44078cb6 0x1dbe009876e8cb7 0x1dce30c850713c1 0x1dce3b9850d13c1)) (q (w 0x17c5a487930d09 0x80426f8aaa80bf 0x17e075805e89bf 0x1da4552814d1a51) (w 0x53603482e31696 0x13e2342c15f1331 0x10ec1c3477589a6 0x4cc4a747798d36)))) (q (q (q (w 0x2f7c292477d9286 0x2b1c5ca85750ae2 0x151c3fa87fb06a2 0x17a43b589510492) (w 0x25744a689530b4e 0x230414a8cd516e6 0x25544a3894f0efa 0x9260af840316fa)) (q (w 0x24143b5c36d0ef1 0x30ec46089430256 0x85418542498492 0xecc10087188ef3) (w 0x1b8c14a895c8e33 0x22a3bec24912b6 0x3bc16b408b9a16 0x1df63be895085af))) (q (q (w 0x33f21f4c3e90b15 0x12c326458b8c06 0xc7404d8b4d0182 0x143c1e085428183) (w 0x46e08d80a28a87 0x2544374877d1289 0x16b43b181d08c9b 0x30bc15a8211183e)) (q (w 0x5bc2c189c915c2 0x256c41d80a916fa 0x346c00b894f0c9a 0x256c12489450cb6) (w 0x98a0b7c9510c9a 0xbcc05142118b1a 0x81e10380a28493 0x28a131c2f905ed))))) (q (q (q (q (w 0xc3c05142b58616 0x45608a80a285e7 0x47a17bc3130145 0x404051411f85f2) (w 0x44608880a28203 0x28a08ec11d0145 0xc24051420d841a 0xbc617880a28613)) (q (w 0x28a107c20f0145 0x85c0514215842a 0x86617c8218842f 0x28a185cb9f0145) (w 0x2ed4051430f9756 0x19365d380a28627 0x28a32dcbaf0145 0x2a3405147639376))) (q (q (w 0x1dfe51e80a28efb 0x28a3c0cb770145 0x1fac051478392fa 0x1e2e17c8c068f0f) (w 0x28a3c7c9330145 0x8a405142cd859a 0x68617c81a08453 0x6b20c4c2f90311)) (q (w 0x24b405141ad85f2 0xf161e280a28f27 0x28a015c02b0145 0xbe430040bd817a) (w 0x1af635e80a28c03 0x28a333c2f90ccd 0x15f405143018602 0x176617c85d88afb)))) (q (q (q (w 0x28a1f3c2f907cd 0x1e9405140318062 0x8be17c822e8f33 0x28a38ac7150145) (w 0x1fc05140918122 0x84e10980a280ff 0x28a0bbc1770145 0x1734051410d821a)) (q (w 0x1de63bc80a28b9b 0x28a17cc2f90a85 0x12644f740a3869e 0xd6c1ae877a869f) (w 0x2437e8731028a 0x19dc23385c88013 0x3ac1b741458c72 0x34a45b989f486bb))) (q (q (w 0x4ac48a869f09b2 0x53a1b7c2e30296 0x24d224cc5dd16d2 0x1a4a26cc2271872) (w 0x277a2a1c6b505e2 0xbec37e45dd90ae 0x11a444442fb87c2 0x20f444747318a5e)) (q (w 0x140460447a58f12 0x5c1b247a98996 0xc6c3408c048f57 0x21fc43987a3158e) (w 0x18761f8861c8d03 0x1eb635985830db1 0x260c0998ceb119d 0x278c4c1852b13c6))))))) (q (q (q (q (q (q (w 0x4ac61d88ce8a57 0x1ec65b989e68f5f 0xbca3d9c69f1225 0x1c6c237868b0f72) (w 0x11be5238ba305de 0x2200ec0190039 0x1a0c260831b0762 0x1a0611386808983)) (q (w 0x2b1c1a980f90149 0x7207cc8730d02 0x154c4d946818dc6 0x1ee62fb861a8f6b) (w 0x16665528a630b31 0x1c5a0d1c1a315e5 0x94a049c0930dea 0x13720f8c25b03e2))) (q (q (w 0x1c3455c889318a2 0x1fcc30d47bd8f2e 0x17023dfc3a9145a 0x1f061de86390c12) (w 0x7423e2c0751965 0x1a8a3e4c1b7191e 0xea427046a38c12 0x1f2e5ca826089c3)) (q (w 0x29f23e7cb7313f5 0x1f7e4fd89d5155e 0xc323f1c69d13f5 0x210c3d1831b05c2) (w 0x604539862d0b66 0x1ab44c2822706b2 0x2df44fb894f0be2 0x55c5b989f5133a)))) (q (q (q (w 0x1f7c0a587e319c2 0xa544fd832313fa 0xf443b147e393fa 0xea45db87d9145a) (w 0x57c4fa85f1094e 0x1a945be89f716e6 0x79c66a88af13c6 0xc8c4a789f303c6)) (q (w 0x1f9e4f98bd713f6 0x6343ec47e38fc6 0x27d467083a90862 0x2dcc3ef869d0bca) (w 0x27cc4fd814b0d36 0x7744578323129e 0x1f9c4fe87e3122a 0xd2c01383e4831b))) (q (q (w 0x2612013c2e31a52 0x1ab43e789f50302 0x253c4fd8b7d13ee 0x6064f98b0d0646) (w 0x1cdc2a487d3072d 0x1a0c175813b1622 0x1e8c3b88ab90636 0x18b42d988431082)) (q (w 0x2d0448a835314e6 0x261432c8b29044e 0x27d43c986ad04fe 0x278c4ea8b730be2) (w 0x52c4fe8cd5193e 0x253c4f98b7d13ee 0x1b9c4fd81810646 0x63414c418193e6))))) (q (q (q (q (w 0x112c0c0c181133a 0xa8415282ca831b 0xa86124830c83bb 0x2a1c13080db0e55) (w 0x169c2f38b2b0b72 0x17c14f42a585c6 0x89c171836f029a 0x338c4a789850b9a)) (q (w 0x57c5b989f713ea 0x234422589fb16fa 0xb1a0a6c99d031a 0xd244c9429f821e) (w 0x143c44342c791ce 0xbe2175c80f07fa 0x12bc3b742f98c12 0x1334175832388d2))) (q (q (w 0x1dba17cc2f9101e 0x29ac212846b0916 0x1a3428783c10c22 0xbac40783fd099a) (w 0xc8c3c142f985f2 0x203c26682eb05f2 0xbe62ff8cf085d7 0x10a420f80750739)) (q (w 0x109404386008647 0x203c1ce89cd0742 0xbac1e183c1061e 0x1a621b7c6090a1e) (w 0x229a1cbc6090a1e 0x604503837906d2 0x15641f88397144a 0xdbc03a8013084a)))) (q (q (q (w 0xc8c257824108d2 0x143c17583c30c12 0x28221b7c3c1101e 0x15642a887b704d2) (w 0xc8c25784690026 0xbac120880f0786 0x1d4304842500a2 0xe5e1b783c10a1e)) (q (w 0x3432180f91325 0xf4c0b786e31436 0x267c52680e0801b 0x344f98a090dca) (w 0x15641f8804f072e 0xbe4212852f0a66 0x90423480750026 0xf0c3048323095e))) (q (q (w 0x143c175836f101e 0x21c0d6400d8782 0x11341d084250ad6 0xc8c234800d073a) (w 0xa7c12083c30c12 0x203c28782eb061e 0x18dc2df400d8782 0x131a070c56b029e)) (q (w 0x27ea0d6c00d1706 0x18240d682418d32 0x6fc1718986835b 0x282447a88b111a6) (w 0xcc14187b6837f 0x13f40d681bf0782 0x1564661802d0112 0x12bc07084cd0a5e)))))) (q (q (q (q (q (w 0x107c02a8469096e 0x182400683c1084a 0x330c3628aa28067 0x15ac044c4cd0a62) (w 0x1bb4200821b031e 0xcc2778017035b 0x29c424d80e0837f 0xa7e46486090782)) (q (w 0x10d401b82dd0431 0xde30483290196 0x1edc01b81e50ad5 0x6fc2258d25053e) (w 0x1c3c0d68032837f 0x8bc66141ad837e 0xb61e08081005a 0x32c144824d0431))) (q (q (w 0x2d7c297856b0652 0x6b414f8609005a 0x12542978b5e837f 0x6b414f81bf0852) (w 0x229a0d6c6090782 0x15ac6928a7d006e 0x2894503829f0a5e 0x6b414f8b5f1706)) (q (w 0x10fc0c78400806f 0x6fe3768400831f 0x382117c0370066 0x182411783eb0112) (w 0x5c01b8033031e 0x22601b81ad13f6 0x22410d82c1037d 0x2b7401b80330782)))) (q (q (q (w 0x1a343e0856a8067 0xf9c2ec8cc30902 0xce00683c10066 0x1a342678185023d) (w 0xf0401984e509da 0x4a019c609001a 0xe7c3e0807719d2 0x1c7c34684cd0f16)) (q (w 0x18241e084e50232 0x12bc1b040378066 0x133c3b7878b073e 0xfb2044c6090782) (w 0x273208cc013095e 0x19b456e838f0f6e 0xe84434841f0b82 0x330c0838199073a))) (q (q (w 0x156c08c85630112 0x182401980370ac2 0xb435140898782 0xcc01b855b0112) (w 0x111a016c6090782 0x1a343b78119078a 0x46c5418cc30cba 0xf0401686bd0c12)) (q (w 0xe7c07084e48067 0x1af43048441088e 0xce01983c1005a 0xde08c84b30b1d) (w 0x2261e2868d0efd 0x2241e080370065 0x902016c609005a 0xaa2019c00d098e))))) (q (q (q (q (w 0x234a01bc25f0266 0xcc2258037000a 0x182427c849b001a 0x13341e084e50a5e) (w 0x163048699005a 0x245a016c74f11bd 0xde0578033825a 0x1b940f78277133d)) (q (w 0x3413540898cae 0x386002850113e6 0x112c070800d03d9 0xaa2083c0050a02) (w 0x38608380e118de 0x27ea083c4570025 0x5c4fd41198266 0x100c1ed8a42830b))) (q (q (w 0x38428089fb09aa 0x2a9a002c0050a1a 0x72a04bc09701c2 0x30742dd40e181de) (w 0x63e43f870d01de 0x6661d284a30815 0x3d465886830629 0x10e0218af2835b)) (q (w 0x186a0dfc28504f9 0x21520e5ca6314ba 0x138a0f6c6350c46 0x1c5c143421b8d8e) (w 0x90610682f6845f 0x93613382fb0ef5 0x195213ec35706aa 0x1f2c3fd42858e02)))) (q (q (q (w 0xa7e64a83a90bd2 0x13bc4ef8aaf14e9 0x17dc2ef816e8553 0x17a42d942c18bca) (w 0xbe6294898285d7 0xbee35284bf1201 0x165415d8ab511e5 0x8ec30989d500d2)) (q (w 0x181c4fa89f3003e 0xc3e34a818111a2 0x176075805d038d 0x118a075c30f0d35) (w 0x5ba187c0691672 0x534075831599c6 0x11e023840e81d7 0xc4a191c59910e9))) (q (q (w 0x2a4a189c1150f0e 0x4540b083558096 0x634189c3130a0a 0xd86088816086af) (w 0xd821b7c25b02dd 0x21d467a43618616 0xa6405085530c36 0x85c0b789ff095a)) (q (w 0xc417b824103e6 0xa542858a070222 0x6344f2836114aa 0xc04411436186ae) (w 0x17e42f9886302de 0xa82180c5e50bda 0xd8443482a18202 0x11c4235842086c3)))))))) (q (q (q (q (q (q (q (w 0x27fc67a816e872f 0x166c0db87790056 0x36426e8a6310ea 0x346c0188553061a) (w 0x162434884bb0ede 0x28427e8a9d09f6 0x281c00881e5196a 0xcc2015c9e51876)) (q (w 0xad41448331991e 0xbc408242898d16 0xe1c144859b056b 0xf062f68a228513) (w 0xf040b7820704a1 0xa241a981b70706 0x12c02889d71402 0xac1e983f107f6))) (q (q (w 0x440f28987196a 0x6341b08c3b140e 0x81c0db402b86ae 0x89c252428985ee) (w 0xa241c1c16f00ce 0xbdc0f981e71162 0x2c434683f88513 0x14c0d582b309fe)) (q (w 0x19c25241ab87f6 0xace10f823302de 0x77c1448a010356 0xbdc0f981e71162) (w 0x27fa0d5cc3b140e 0x17cc500816f0146 0x261a051c5ed0bf2 0x30ec50380a30356)))) (q (q (q (w 0x634284836106ae 0xac0ac815714aa 0x33d4547816e8357 0xea41308a2d10ea) (w 0xa2617b81f30bda 0xa244ff820f0705 0x28042f682f703e6 0x281c4c381e71162)) (q (w 0x1a3c18642899876 0x178c15b80b08707 0xe0c159805307f2 0x22c40ef82f703e6) (w 0xa241fd80a303ce 0x29540ab81590356 0x30ec503802b0a12 0x6341b0835713ca))) (q (q (w 0x14e16e816e8057 0xe3a051c20f02dd 0xac14c41ab96da 0xa26348830c8057) (w 0xaa159c1e30531 0x55c14c42b78dc6 0x85e10b871486af 0xadc1b0c2950061)) (q (w 0xf063718030856f 0x83c30582c904b5 0x2a4427d425b8f1e 0x1d92164c9df155e) (w 0x5bc1e1c5f70752 0x85c12083c59422 0x286210bc2f703e6 0x90630d85e90582))))) (q (q (q (q (w 0x284410a85430f91 0x209c15089cd0482 0x6d42b784f50b46 0xbdc0f984a70706) (w 0xa540188547042e 0xa640ab873f116e 0x85e61d831313de 0xa0c10382150789)) (q (w 0x151c17b81f3042e 0x1cfc0188157116e 0xc4c4f782950532 0xac15b8aaf1876) (w 0x29140184157831a 0x1b210bc5390a8e 0x298c326406d83ce 0xa844e64241904e))) (q (q (w 0xc2c0b042a19876 0x4044e642a18542 0xa8661d82a10222 0x166c1cb843b0955) (w 0x30443448587084e 0x277c16482a91522 0xaa60f2800b0022 0x15bc25d82410b45)) (q (w 0xcc2120c4fd09f6 0xa7c5088215036e 0x129c12083fb1432 0xd840f983090552) (w 0x5f439f88b7036a 0xa8400882b303ca 0xc4c4f7821702ae 0x55406c81df0056)))) (q (q (q (w 0xadc0c68c3b0532 0xea41ea8a108583 0x5bc033840d0746 0xfdc0288889186e) (w 0x364253824107a6 0xb2434882a88483 0x554160865b0482 0x1cfc45b81b506c2)) (q (w 0xacc0f2817d0016 0x85c0ab82a10022 0x77c015831313de 0xadc0c68c3b0532) (w 0x12c14484fa8057 0x55c150802b02c2 0x2b82015c18d056e 0x77c0d541558b0e))) (q (q (w 0xb74168415785ee 0xb420bec2f7040e 0x55c10a830d056a 0x34820abc17d05ee) (w 0x55e0ab8213047a 0x425682070175 0x5f601583c113ca 0x6dc0e882af070d)) (q (w 0xac0ab8378831b 0x6ae24684b882af 0x84e36c86730886 0x2ba443782fb0785) (w 0x199429b84771a26 0x5ec10986d70cae 0x15a4147828d02de 0x1d1456a83870a56)))))) (q (q (q (q (q (w 0x2dcc14a873f079e 0x10ec288818d19c6 0x1a6c34e815f0c26 0x1a44178824902ae) (w 0x168401584ef061a 0x28020abc2f703e6 0x27fa0bdc98709b2 0xa541e042178dc6)) (q (w 0x192c328817b02ae 0x4141c3835305c2 0x854103816f042e 0xc42d082f1031a) (w 0xbdc0ab830d052a 0x84c20d80bc82f7 0x5f40bd86710ce6 0x77c0c68215051e))) (q (q (w 0xa5414c873f020a 0xbdc2d0802b09de 0x2f60ab830d05e2 0x24820abc7450655) (w 0x77e09f817b99d6 0x100c28982159322 0x17bc00042178056 0x8f60b7802b042e)) (q (w 0x906544848713c9 0x4540158513047a 0xaa11ec403017a 0x2f428981150482) (w 0x5f410b42498806 0x185c55e82490032 0x21c05e81150056 0x90200cc23d02ee)))) (q (q (q (w 0x5de01580bd022a 0x5dc0bec3570d39 0x5f405e4177817a 0x1cc1078abc842f) (w 0x42f28143154e 0x44401589df105e 0x642e580bd0202 0x96a00cc21702ee)) (q (w 0x17a40b78a1105ba 0x6410b85f10bda 0x8f4000817a847b 0x1fd45198a270aee) (w 0x12f405e80d90eae 0x6410b802b02ee 0x5ec28e8a0682f7 0xac0bb82170032))) (q (q (w 0x83c1198a0a8033 0x6416e8abd04b2 0x17e4180816f00e6 0x2f408081110be6) (w 0x1b8c500417b8bca 0x83e015801d0032 0x12b210bc2330aa1 0xfcc10b868115ea)) (q (w 0x5ba107c20f0056 0x83c393407380e6 0x5ee015817b003a 0x5ec107c6e310d1) (w 0x7405e81010222 0x55c4c841018056 0x640808a19053a 0x410a40198056))))) (q (q (q (q (w 0x5f40bb802b0032 0x1d145e94019817a 0x282c3fe816f05ba 0x6425e8b7d16e6) (w 0x40630a816e817b 0x2dcc50587591315 0x23e465d816f1402 0x2df450a8019017a)) (q (w 0x33ac48440bd8a26 0x185462e81f08223 0x5bc3ff834901ea 0x2b542178b1111c2) (w 0xdb45b982d91232 0x12f45be836b036e 0xb8c2a38513017a 0xb8c2cf41578032))) (q (q (w 0x74c1c441778032 0x55e09f815702ee 0x10bc0b78cbb11cd 0x4420bbcb731312) (w 0x1fd45198a270aee 0x55c0bb80f516f6 0x2f425e80190a8e 0xd0c4c340bd8a26)) (q (w 0x3d45bd87ff0e1a 0x2f425e80190692 0x23d434f801a8223 0x2f44c380bd0222) (w 0x1c2c0d18192817b 0x55e0fd83c28223 0x2f40bbcc3b0301 0x2b1c21940bd8d2a)))) (q (q (q (w 0x2f400e817682f7 0x335430c40bd8d2a 0x5c0c0417d9876 0x5f60be86951876) (w 0x74e34a80bd08e5 0x1dc41108c3f0499 0x4e403080670672 0xc940cf8629109e)) (q (w 0x89c2f482e307b2 0x7c60b8863103f6 0x5ba0bbc69502ed 0x641ba81d303e2) (w 0x1a541a789eb02fa 0x2f40bb85131306 0x27fa05ec0bd0f62 0x2f20bbc9870c52))) (q (q (w 0x2c7c4c940bd99aa 0x4c4c889870dc6 0x1a9c05e81e519a2 0x30dc0b7417d869a) (w 0x284c21c81f303f6 0x13220e9c0190dc6 0x64c435870102d6 0xeb436086b9026a)) (q (w 0x9440f982610b72 0x2e54385816f05ba 0x1e443ca879702ee 0x27fc67383490b4e) (w 0x28044eb806b0142 0x99c0a181d31412 0x6d400c82e30296 0x98c6198a8e82ef))))))) (q (q (q (q (w 0x5bc16e818904da 0x642d68a110c52 0x62605e89df1432 0x4420f8c2dd0dc1) (w 0x32643c88797146a 0x1cc40f8816f044e 0x161c0c4832109ca 0x641a4854d03ca)) (q (w 0x58406c81b5069a 0xda4490862711fe 0x281c0be827b1432 0x12441e980bd02c6) (w 0x644009411180a2 0x289413284e50fc2 0x2a4c05e84910222 0x62612b816e8223))) (q (q (w 0x25a088c11109f1 0x74a04bc5e519ca 0x4c19084711472 0x5f404b81e50b12) (w 0x4440b080d904f6 0x6466a784f909ca 0x5de26a832102ed 0x234047822b1a05)) (q (w 0x65c0b481670346 0x5dc27285390326 0x2a4c51a870b07a6 0x16243c887971a9e) (w 0x28241a48ce703ca 0x6d401e84ef04ce 0x1ac00c816101b2 0x1b445880a10296)))) (q (q (q (w 0x9ec0b18a011406 0x148c1408a3880d7 0x1ac0f285891a26 0x1a5c2b685a280d7) (w 0x25c2af86e31a0e 0x14bc2c48d4f0026 0x15bc03581910a72 0x58c0da806d04f6)) (q (w 0x4a035c17d0222 0x13e2036c55f0ab2 0x2a44549406b80d6 0x66a035c34d00d6) (w 0x280204bc39b073a 0x27fc1e983d915ea 0x3e450040a183f6 0x8fc165835310b2))) (q (q (w 0x4e437787c30772 0x7ec05084f30ade 0x28cc2fc826703f2 0x50443e87dd10e6) (w 0x1f4c01a411199de 0x2c2a0b0c267044e 0x2bd4328829b053a 0x2c3c00d41638bf6)) (q (w 0x23d40b08a01053a 0x1b344cf821d0eee 0x99c3728a870442 0x5043b885f91406) (w 0x33bc43f870d0496 0x16185c6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,9150287705672744869909),(2,15369674953),(3,127008492757151),(4,17614015394803177156301049395513704452),(6,125908377215129),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,2072663),(12,12953264180),(13,86867861758007),(14,8322211925),(15,8412152194057900466201),(17,702645110458204181),(18,138555176222792),(19,7261984144513478249273217291558953),(21,106113140441140),(22,9297843639466133823521),(24,138548733771828),(25,86867861757977),(26,1787976885251530756),(27,1004414873532817433),(28,70126147164364328548991125),(31,89468960183616749412098086),(32,6653437518339196800118881595760708),(33,1396149973036736519),(35,99135754459967082723344391),(41,12953460776),(46,18135842833758628912242693),(47,30528070408622418444886021),(53,4381532852988701921359624315920516),(54,1139532216055480455),(56,9150485859658302169097),(57,84121834545192),(61,76170370389032406965518484),(63,9298122889581065871412),(65,14905446628856175190060),(68,8560221605833405833312),(69,462801633149624998881082190203459379568646),(72,138546787024920),(73,188186834870795995242748231684),(74,13208337187768912715823),(75,65289410611496217176227972),(76,127007083511974),(78,7563957791726800871560),(80,29017429733021734672867365),(81,125905154768936),(82,108202919607636518030991401),(83,53198639737299335484866695),(84,16980304079),(85,15973728467),(87,122609238007904),(90,9335092958719869878472),(91,15504023718),(92,231997674965759239698600977497331906474287371810553860),(93,12953419945),(94,16711688345),(95,127007553233065),(96,569512871704852527901645709457),(98,7637744768021773295756),(100,7416370328337436999816),(101,125907840344240),(103,945858736420978835),(104,1531274456545263635),(105,68312389455026564260602003),(107,69823915677937673894011027),(110,126455515504777),(112,84627943648315083336130577),(114,127008761372873),(117,139104932773974),(118,6896281736338326593711902633959430),(120,93997782959210404992327709),(124,113949449321478517550407721),(126,9298285031266909650974),(127,9150292209824074612856),(128,16712015912),(130,12953534641),(131,981896881906114695),(132,968384431541919879),(133,7969898751339095335045),(134,127008962355252),(136,20106520762995760441493676869271494693),(138,117108257234996),(139,3088743),(140,1117010363385569305),(141,117108525670452),(142,117107988668468),(143,5756068780064155664437),(144,954848893111279751),(145,983009019136208714960300400665),(148,1035953266741813344),(155,139103590645933),(158,1135026966690889852),(161,1035953272043544681),(162,1044961021390094500),(164,53332153114689),(166,14362001472),(167,124809201172684),(168,16980238495),(170,9335169524860934783096),(171,250093207781356225953725227025),(173,14698397855),(175,16711688264),(176,2535600810963395598032870578659364),(177,1040457422366900417),(182,421967749342211455522532582621320701116420),(183,1376296),(184,3984960646211910934569),(185,83571205734424),(186,981897982156210240),(189,1072180899523188198442002718761),(192,117658012811350),(193,129757876101316),(194,139104865665144),(195,13892944031),(196,1044926384022028328),(198,137451907006636),(199,113945870675636319288590361),(202,12953452716),(204,99135754568062822179741766),(206,684599925623136277),(207,255046176679795866753950859272),(208,702645110458195989),(209,11437229052819035906075),(210,14899601567),(212,99135754568063921825587208),(213,1004417629560570000),(214,841892323337252785723164499997),(219,12953575596),(223,13134550210372348387373),(224,37782068115730203068801032),(226,93393356942914879471820836),(227,18135842811238431282331656),(229,8458022326779689454908237087744053),(232,12483674284),(234,1837536825003573292),(235,59157299175711196958194854002369568773),(237,83571205922840),(238,4464612022574645682223),(239,9150454339408713408567),(242,14698610903),(245,11363577191111229612061),(246,2515288687473849214646176400449542),(247,127557242003632),(257,247607956756593339174915981316),(258,13134568225872583925796),(259,95119098552372),(262,92919806599220),(263,657599221734547577),(264,14429814943),(265,619041959436784290959598010512),(268,774711505958502453),(269,102763306844201000429395988),(270,6247244621162348395399592877989894),(272,130870057143776410199203876),(273,89464348038147043567673352),(276,9335052405979439415348),(279,1783485376896278532),(293,11363757328498919055401),(302,702645111196655637),(303,6443163673),(307,67),(308,105561505865824),(309,10201333847),(311,8781695134059420057773),(312,16980304031),(314,8523427206229543993549),(315,15973490865),(317,1040450275608510599),(318,3300654586387551424912015412992359734154772484),(319,139104999653550),(321,14899749036),(322,207996898847158495410928009220),(323,1207024624592855044),(325,4464580466589988864008),(328,999917328870744217),(330,2072769),(331,1044962122311000230),(332,1581216),(334,15503728817),(335,31133566511757490439618580),(337,1396146124410445839),(338,484613268227680699450930671332025167978502),(339,981902929958609095),(341,126455716831366),(342,12987449133546267705376),(344,126456656355462),(349,30527775260712291088408584),(350,9335047910077265846336),(355,1134992872098414645),(357,4464580474287509905446),(358,797224555756265524),(363,36573843348944971653914632),(365,15504023687),(373,13134568225872584286281),(374,17613974854745491238302311272268480516),(375,139103590490305),(376,12550823988),(377,97867541938228),(378,118761685917903),(379,11007066164),(380,1135023660840230966),(381,1135023664799686749),(382,9298203975272059240620),(391,255037713018322819097787834388),(392,14698602694),(394,2039848),(395,122060220833945),(396,118211795820703),(398,126457260597391),(399,108207678867607536974618697),(400,1031444175731146949),(401,13909259409475991150612),(402,108202661339699891323461673),(403,11400542751698107121737),(404,125907840344228),(407,10603913241),(410,1004424227167240348),(413,37178453918299661143810121),(417,11363577188362450542621),(419,7084207323526202335329),(421,13134545706772720951337),(422,968391028141875336),(423,116556286443604),(424,31133566520768538924982345),(426,972895731307323527),(430,11363433067675876794373),(431,1139536614974365892),(433,869283249305419806),(434,1135043453593067585),(435,122060220809287),(439,1044931881580167208),(440,1121512868870815831),(441,1139532764401844382),(443,69288118900976797830923147639467089926),(445,1062977069167222960),(446,12953452703),(447,32039670540121858879045636),(450,83571272851480),(456,80273342496835),(457,9298194951023394496617),(458,127555160875089),(460,16710926432),(461,108311694327940),(462,109411205955716),(463,116008275722372),(464,124804368744580),(467,99135754586083817758990406),(471,30225949719762040749342724),(472,1612345848116297735),(474,11953868503918762827785),(475,8191336272207493562569),(476,6653432566578965862610439078215684),(479,70125667467949770584162437),(481,250093207781356225952919879697),(483,11363757346091440709661),(485,16980123824),(486,16980418747),(488,107598198429891477224464425),(493,136347495620633),(495,11363937490076401287193),(496,2150098843603716459575852614696964),(497,12027664488512367419398),(499,702645114753835061),(500,972895730905194655),(510,950370032562618505),(511,1035941177416278150),(514,13208364209366677250121),(515,139103724822735),(523,8597218685024632193161),(534,118205822009398),(535,31133566511758590756855849),(536,99135754568056224505733137),(537,1072164276793168497290850508841),(538,1044947826982265005),(539,10330613552982870097937),(540,4464580470439084851220),(541,15637946545),(542,15053020595190753755202),(544,112709740839044),(546,257522056684620191652699734036),(547,113809252466820),(549,14362288214),(550,120406322233476),(551,66498779337617298539855896),(552,36573843258872979374972948),(554,31133566403653505653219348),(555,13893116063),(556,20771337599837721755763337266649415684),(557,36573991008493446672064585),(559,1387154318989631524),(562,129661279064764051601522700),(567,9335083942172886859828),(570,11363649245956488470569),(574,136903425425480),(575,886464203882927368394676707396),(578,11363649242107862032389),(580,1139537714687410376),(583,127008962699471),(585,591805464962424588981524570308),(586,1135028616763678876),(587,127006546305177),(588,71939646596772011642847398),(592,19932323944),(596,9150287688079015387221),(608,2194765593743438132360505616111376328200022880628750090244),(611,136349643374679),(623,257522056684557133011377881093),(624,37782658488106155097006109),(627,7969952822025635733652),(629,299612925157369142498516213780),(650,139104864895076),(655,1116998821131255824),(656,981897982156275784),(657,1139532216055480416),(658,7261357684284088551168453196193858),(659,86871619854391),(662,117656133484609),(666,657599221734514753),(670,4464607518978239905862),(671,119688268305299409180672066),(672,8744301683124866555945),(673,124258908332084),(677,9335169515514481582200),(682,1022569908321486752808014635049),(683,8052809885368284702762095335383058),(690,9335047913376740253780),(700,10330415394599735599109),(701,1139534965237276850),(702,8449626711987856973876),(703,8486529200182671515712),(704,14647012062340917174293),(706,1062946280693661733),(707,1117015317564457080),(709,1071983719337238694),(712,119860794826885),(713,3726625148993387438100),(715,574474001627545014367587459225),(716,15384998935372755279892),(720,16845537332),(724,25692699261630871540932613),(726,15436906723),(728,564564738362135384879714967593),(730,36573843294890230783574033),(731,9335034403677772824780),(737,1044962122311327951),(743,3726625148993387438105),(745,1139547059529613432),(750,693321382779867144933582512148),(766,136347831435329),(768,75264081897717704300724277),(774,136904567349449),(780,138552828133500),(781,126034354072506568654004260),(782,4706083593995028985776417889378436),(783,8486470664937689784454),(784,99135754595081671299113028),(785,14647097636781151133702),(786,1134993975837909017),(788,255046176163273525740431646761),(789,1134990677303025695),(793,569517707998579934007787724948),(801,206716307038249),(802,9298194966416557285481),(804,8486502191234593308806),(807,201218077605934),(809,1044962121573064870),(817,2231322579063310801896093310566414),(819,9297843628468399939605),(828,31133566480215799031472148),(829,136904567349461),(830,1121522216464916676),(834,136902620020800),(847,12953313437),(851,972895726811005060),(852,31133566376633007601950745),(853,11363487112520941248532),(855,1071986467445186736),(856,117654187073561),(861,11363757328497979400217),(863,89464975092337560468619289),(870,1387177408666705956),(871,12953297041),(872,1044947826982125741),(887,1751936540138848260),(888,8191336271657402204361),(889,1769950938648330244),(890,1787965337157812228),(891,886396201694690895436865437737),(892,1751958533056086060),(893,14905446628855839596585),(894,1823994134176776196),(895,11363757328498918924313),(896,1842008532686258180),(897,9924825742699498405954),(898,126034501659974905484714052),(899,12953313425),(900,1769972931565568044),(901,3514653),(902,3547445),(903,16980295776),(904,255046176163273530137538510873),(905,29319587400947447055491097),(908,257522057164249040121491521541),(909,139103590449316),(910,16980361409),(912,1135029716073283614),(913,99135754595077822269685767),(916,106114684493969),(919,127558852673712),(921,262470492037476332793191841836),(925,3514649),(926,3547417),(928,11363577191111498047513),(929,12544240881519320178708),(930,106114684543129),(931,16040542380),(932,3547421),(933,89464237222577361335427080),(934,765084727047605651275338293284),(936,138546787311641),(937,623990693146725068796143673369),(938,564561110034969857981115867166),(941,16711753921),(942,257522057164172480027539349524),(943,1121517267924459716),(944,11363757335096324431892),(945,126034354072506568653963316),(949,16711688351),(950,3481897),(952,3547433),(953,1135044009858662472),(954,122060287959187),(955,1783483730447679532),(958,14295392308),(960,117109935022132),(964,13134568226422474448964),(966,14942340130748496445506),(972,137999716352052),(973,1531274456545517588),(977,3547447),(978,20771378191899166632398626289141383188),(979,1031445275377049801),(980,118211795869897),(981,1116958684795822145),(982,15973703895),(983,9187446939181111500831),(985,954869234411405342),(986,309510702003913204751914926088),(987,138551350992993),(988,126034243351505880654094372),(990,93394131737687874129592340),(991,1032479775533247784055673954340),(994,7933005263191407755399),(995,257519336601526065335468851208),(1001,10920940888539839766533),(1005,3481929),(1006,3514697),(1010,14610298737421724516418),(1027,3514711),(1035,80273342496875),(1041,1026900988382969956),(1046,3514721),(1047,900800198816596040),(1049,954843394345042004),(1050,864771401797632064),(1051,1134987379439861884),(1053,16711868617),(1065,963850593599782998),(1068,15503966398),(1070,80273342496822),(1073,1035908187637710950),(1074,684627416702812184),(1076,80273342496864),(1083,99135754568056224505602065),(1088,107598382910851808959569961),(1089,126034354072493372836585513),(1092,1117012568181407864),(1108,129757875667113),(1114,26296571794562482897592324),(1125,9298185943824139755625),(1133,1396149973305188390),(1141,8523368657784785150088),(1159,711649014467035166),(1170,13208413748962578186278),(1171,13208413752811003355174),(1172,544994935452770340),(1173,126034243319974085320417305),(1175,118211795820679),(1176,31133566403654604560826376),(1178,13208364209366676987945),(1179,127007351972033),(1180,15385147564608570695757),(1182,1035953266741813289),(1183,123314344747336099095494722),(1196,2150098845719447346883892655210500),(1202,89464348038143194538647559),(1223,107598235323386772274356229),(1239,102762421323924269040902169),(1242,16778797231),(1249,16711868629),(1251,2150190453584585897409895756611588),(1252,16980361406),(1254,1116972980930379896),(1270,13208337187768711503919),(1299,12618036868861838114889),(1302,3416421),(1306,3383607),(1307,1787965339640995844),(1313,977347095474798616),(1314,2072796),(1315,16980418780),(1321,118761685926047),(1323,7933005266489204342919),(1324,137453853221023),(1325,137453383458975),(1329,3416405),(1332,1139538264443338948),(1337,2072812),(1339,972895730502197383),(1344,16980222109),(1352,968384434159108228),(1353,118761685950662),(1355,626434233611070915574023757865),(1359,1139528917520195737),(1362,3416373),(1365,25692699239112873404039188),(1367,977365239832690760),(1372,3514709),(1373,9297843613625530097688),(1377,16980344941),(1379,3383655),(1380,2941285),(1384,703187724824897537175839735820),(1386,106114684526745),(1387,900803498021822473),(1389,8560262140434176311432),(1390,16711852233),(1394,4464575992129231691817),(1400,12581147876616525348872),(1403,89464348029142593159110694),(1405,12544222866021097578525),(1410,105558955261977),(1411,136904768676053),(1415,106114684543133),(1416,12544240884268099321929),(1418,13909259409475521249300),(1419,1116979577059991577),(1420,99135643779503741924089881),(1422,1026930671908069430),(1423,16980287693),(1426,1139538264443338916),(1427,1071986469257322701),(1430,8707786537483153735825),(1431,1531274456545304595),(1437,12751593567),(1440,16980492478),(1445,89464237222577360865640456),(1454,11437274089915827929119),(1458,972895731307806868),(1459,1121517267924459668),(1460,130857454641328),(1461,89464347903039054343880729),(1465,2040037),(1469,12544348966810663755796),(1470,2040039),(1478,1607802660835196936),(1482,3481957),(1494,1071983718196297894),(1497,16779108574),(1500,122060220833990),(1503,13208332683068834390054),(1508,138546787311647),(1509,138549069316183),(1514,9298185943824139460677),(1519,107599010100150317097787465),(1520,11437445232199360462895),(1523,139102650622015),(1526,120960507150420),(1527,106115690315806),(1531,89464348029139843910148101),(1534,139102650900639),(1538,108202698242201285109932073),(1541,1139547059462455416),(1544,1117012568382709880),(1546,22079807592),(1547,120411020517574),(1548,1135017063770292289),(1549,127008761258182),(1551,2072749),(1552,139101174169624),(1557,127558852591782),(1558,122060220711059),(1559,136904097587413),(1565,16711868569),(1567,32038895664264827462058000),(1569,122060220833993),(1570,139105000005852),(1571,1639378441399271473),(1572,954849988058734617),(1573,25390246441303524251942918),(1578,106113542832144),(1580,1044961021591658672),(1585,16980345005),(1587,11437445230550093045801),(1588,1004420927289032734),(1590,69521204589670402100879494),(1591,2072805),(1592,10330559509787811454981),(1597,106113073643544),(1602,262470492369526738817313349636),(1603,2040009),(1604,13134550210374361653293),(1607,12953567407),(1608,15200585535083281694728),(1610,12544240884268099248148),(1612,1387141674270367764),(1613,990910679573217413),(1614,1121513969188143256),(1615,16711753881),(1618,14899724463),(1620,1044961020786090148),(1623,118211795476633),(1624,11363577191111095369757),(1627,15089819494550180372486),(1629,106114214764697),(1632,1135012665455452224),(1638,2072669),(1640,118761685926095),(1641,972894631594926228),(1642,16711852185),(1644,14899863742),(1647,977398225181523992),(1648,1121515609998917656),(1649,2039977),(1655,206716306792489),(1657,136904567349401),(1658,206716307021865),(1664,122060489294039),(1666,981897982155882520),(1671,107598235323386772274618404),(1673,119860593524832),(1677,2072781),(1684,11363649242107862130708),(1687,119687567288493311217205314),(1690,107598124516805045628854313),(1693,36573843380487762640928788),(1703,972895731106242695),(1709,16980418653)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb2c13e8163133d 0xee4500823f0486 0x1bbc05087c3180a 0x4444ff867f098a) (w 0x92c0b081f903f6 0x1c3456387dd0282 0x21fc439887d0ee2 0x99c277800119de)) (q (w 0x17e420182e31406 0x17ec5b48d128143 0x4d448b4111891e 0x1c942c08b0f01f6) (w 0xd2437c877711ea 0x26e450186cd0f7e 0x11d41718d2903f6 0x318c234867281f7))) (q (q (w 0x2a40db8d130c8e 0x19443d6829d1682 0x88412580fa82c3 0x1c3451687dd03ae) (w 0x21fc43a887d0ee2 0x281c2fc82e319de 0x2eca07dc1fb16fa 0x58e2c485c30d0e)) (q (w 0x2fc302846b1a26 0x19443d6829d1152 0xfd405584fe817f 0x234a055c6510b12) (w 0xae07d802b0256 0x21641b68987122e 0x584504816f09de 0x275c14e811113fe)))) (q (q (q (w 0x2fc0558d13126e 0x261a07dc6510f5a 0x2824277816f0056 0xa7408889ff02c2) (w 0x2ac689893713ae 0x245c32887ad017e 0x6a015c0fb0b1a 0x261c01589f306da)) (q (w 0x6c14e83868037 0x135c0e588828037 0x2a5c1d4859310ea 0xae0b785f50d2e) (w 0x3fa055c63d1a25 0x2fe05e81e30212 0x29a207dc5630ac9 0x142404b40ff8c16))) (q (q (w 0xac4174097810e 0x208c00b88530a12 0xae00b88530d4e 0xac41985050d4d) (w 0x20d2015c01710a6 0x273401580190a6a 0x3bc62541099076 0x10e4092812f08ba)) (q (w 0x7c0fd817115ca 0x5c42941118bea 0x5de14a883682c3 0x27320bec01f02dd) (w 0x21a461d81918dd2 0x20dc0b08177106a 0x66e00b883682c3 0x13a42728563023d))))) (q (q (q (q (w 0x140c303861502fa 0x5844328191160e 0x5dc41a8869073e 0x66c42988370736) (w 0x16dc04b810882c3 0x111c220844d02c2 0xe841cd883706be 0x42630b816e812f)) (q (w 0x2ff4487812b10b9 0x219443486e9106a 0x148441d89cd012e 0x111c220844d0b6e) (w 0x16da04bc161106e 0x110441b844d0d4e 0x5840a5851b088e 0x5de34a80970806))) (q (q (w 0x32ec05d856718c5 0x1ba441a8c6f0056 0x11340b081771a0a 0x21a42238441106e) (w 0x2ee07f86008057 0x30ec43285cf0629 0xac44480bb1046 0x20cc1cd83a1012e)) (q (w 0x20dc22681610b6e 0x21a2015c4470882 0x20cc00e8097803e 0x338c0b78c3b10ca) (w 0x110422681610b6e 0x2ee41b802b088e 0x308207fc01701d5 0x6463d41778032)))) (q (q (q (w 0x64628483e882fb 0x323a0cdc43f04e9 0x35406941cb86d6 0x3562f8855481a7) (w 0x220e9c0f70e31 0xb4c0b7400984ce 0x7c616a816e83af 0x5ba104c20902dd)) (q (w 0x183c0b74207840e 0x85e305816e842b 0x5ba11ec60502dd 0x21c0b74085810a) (w 0x1f603e816e810f 0x5ba03cc07902dd 0x1dc0b7406f80de 0x836106816e80ef))) (q (q (w 0x5ba118c23102dd 0x82c0b742338466 0x206040816e8417 0x5ba11fc24f02dd) (w 0x9440b7424184a6 0x92612c816e8487 0x8da0b7c25502dd 0x8ec11a42378476)) (q (w 0x86611d8218846b 0x150c13f89b5068d 0xe7c01583a10d5a 0x21a405d89cd106e) (w 0x6428d84fa8177 0x11342db839f073a 0xd7c2208161088e 0xe6c31b85c10c0e)))))) (q (q (q (q (q (w 0xae01588370742 0xc6c09a82e912b1 0x9c4487423b86b2 0x91c030805b0476) (w 0xe4440b8227048a 0x1104223844d0b6e 0x171c0f9835f105e 0x1a5c43f87710f46)) (q (w 0x218c10b802b106a 0x181c4e681610306 0xe6c31b85c10bca 0x217405d88370742) (w 0x344c05dc6e30057 0x586223844d0882 0x17042e2828f0431 0x8ee5b989cc8307))) (q (q (w 0x32a2126c02b0dc6 0x934434424f8416 0x2efc5648d0e849b 0x14c56a42518b4e) (w 0x95602d895884a7 0x21a212bc1990a49 0x20d401582598dce 0x96e0b089cd017a)) (q (w 0xac0af82591069 0x96434b89cc84b3 0x24a212ccaa510ea 0x57c4e68697031e) (w 0x9641838341106a 0xac2f581fb0b9e 0x63e12d886501de 0x63c12cc24d1045)))) (q (q (q (w 0x173c072882e831f 0x21940c788630742 0x24aa0c7c25904b6 0x3bc1d482eb0436) (w 0x104a10dca2d14c6 0x2e5402a82eb072a 0x1f640f987fb06de 0xea410d829f192a)) (q (w 0x20d4029815f0bd2 0x3bc01586e70a8e 0x218c080825b10ca 0x934411886916fa) (w 0x5860b089cd031e 0x5860b089c31065 0x21a40b080bb1399 0x86433585c68177))) (q (q (w 0x60e02982d90306 0x96c432813310b9 0x2ee05d8853031f 0x2732126c1010d41) (w 0x25c4324259862a 0x9640c780bb04b6 0x216432440978476 0x83c04b40bb86da)) (q (w 0x45c493402b8056 0x8f208bca130d2e 0x1a1c2ed85e3046a 0x174a0c7cbb30ca2) (w 0x83e49084d504e2 0x2df446b80bd1345 0x2d2c12a8af68477 0xf844c842558bee))))) (q (q (q (q (w 0xccc19e876904aa 0x164c07b8a1d01c6 0x16c023824684ab 0xbfa023c7d90ed2) (w 0xb941bf893f064e 0x103c37d84a308f6 0x7ec1d4874b0826 0x3dc37e8cb70bee)) (q (w 0x2b0a12cc59301c6 0x2e5451288810a96 0x7ec1d487950e9a 0x11d40a3425b8bee) (w 0x3d447f847904b6 0x17dc02386f30e5a 0x3dc12a83a903f6 0x52c133859301c6))) (q (q (w 0x1e5422f8b10828f 0x1041a58b950ff6 0x1f542048147127e 0x11c12c8593196e) (w 0x9541d481fb0bee 0x99c50e87690fb2 0x2e5469a82fe8083 0x136c3ff87fb0e1a)) (q (w 0x66424f837f127e 0x11c65b80410816 0x287413387d904aa 0x3dc2fb81fb0752) (w 0x2abc1db40418b26 0x112421f84ef13be 0x46e08d82f6828f 0xaa0ccc07300d5)))) (q (q (q (w 0x2fdc14242558206 0xc0a12cc5f50d7e 0x267a06dc0db05ce 0x33a12dc6e50036) (w 0x1a7450340cf82f2 0x344c2c484fc82f3 0x1b4a130c1e5054e 0x8cc2f0426388d2)) (q (w 0x10d4130426587e6 0x14c0848387036e 0x9f66368a9284eb 0x66213fc3c916c9) (w 0x2b6a0ccc00b0996 0x9f2140c3bd0c12 0x144eb427d8996 0xdbc1558188850b))) (q (q (w 0x85610a869a8313 0xbfc2d385e90389 0x82c1a082e313fe 0x11620e2c1f3040e) (w 0x11c56387dd08fe 0x153c41c8841145a 0xf441d480f701c6 0x27942c9801d085e)) (q (w 0x52c50181fb19aa 0xc5464f89d70be2 0xa265be8a010b4e 0x1d0c4c785531169) (w 0x169c2f8801d085e 0xc944238a2d14c6 0xa3466a89e4851b 0x28044dc8289130e))))))) (q (q (q (q (q (q (w 0x327c4eb831516fa 0x2844eb42898732 0x261c01389ff001a 0x1dc42f7800113ca) (w 0x21d4516887f0e1a 0x643218873158e 0x1c3c504801b1402 0x61448a0709de)) (q (w 0x4fc48b80530e89 0x236a000c001130e 0x3615f86fb0106 0x1c3c504800104d1) (w 0x62778289140e 0xa12013c06f014d 0x20e50081290bda 0x19ba050c5231489))) (q (q (w 0x160c689863d04c6 0x101c3568bb30ca2 0x96c504870f014f 0x106427b42638bca) (w 0x18ec2e48677082a 0x13442c182830416 0x14c0658d1304d3 0x28243728089133e)) (q (w 0x17bc09485e518de 0x98c50085ed13ae 0xb8c0ce8aaa8113 0x10741b781f30146) (w 0xa1600084bd0746 0x261c142824f0505 0x18ec141424f80a6 0x27941278677050b)))) (q (q (q (w 0xdc127c05313e6 0x234c12d81290106 0x13bc00b80011412 0x112a01bc4710bca) (w 0x19dc4cf80370112 0x22438740378bca 0xdc12dc6e51412 0xde12d899f00a6)) (q (w 0x17bc144c2631401 0x124c0008518851b 0x98c044808313e6 0xa3402980370cea) (w 0x96c4cf85e50d2a 0x2bc01988d2806f 0x20c4f9824f0002 0x179413180890252))) (q (q (w 0xdc259825b133e 0x17b41444033851a 0x245a019c03313ae 0x2a405040378256) (w 0x91c02b8c3e8107 0x87406f83e115ee 0x34a41108345066e 0x12143b8847503f6)) (q (w 0x9f202bc2e30e1a 0x245a044c2750332 0x23d4050c12b0d3e 0x21fc38682e30dfe) (w 0x1f4c21c40af8d2e 0x319c125800903f2 0x1dc43d182e3044e 0x4ec34b887f0e1a))))) (q (q (q (q (w 0x245c12980df826a 0x6c5008a030d3e 0x222094c8d309de 0x1414657891701be) (w 0x4a447a83c713ca 0x13bc00d8a011406 0x234c34b887f0e1a 0xdb401b4089815e)) (q (w 0x644698053070e 0x3e43448366815f 0x245c2c6836d0dba 0x234c34b80af0256) (w 0x6c50080890032 0x9aa00dca09130e 0xcc00d89f30002 0xf342d6401b852a))) (q (q (w 0x8a41b9857b0113 0x346c68985831766 0x1c3c05486ad04e2 0x319c4c340af9412) (w 0x2804321887f0f46 0x160c4e48bb306a6 0x27fa06fc6ad0e1e 0x7ec3868a63035a)) (q (w 0x190c228887f10ea 0x164c4eb412981ea 0x29c2fd860313fe 0x279407a81291402) (w 0x2a406f8d13163e 0x2a0447a41298e1e 0x2bc06f8d130252 0x282438780a9133e)))) (q (q (q (w 0x29e11e80a6815f 0x344a06fc55d1489 0x2a447a80df1502 0x1b2a094ca090e1e) (w 0x166429c857b0156 0xcfc65880f505c2 0x2a435685ad0252 0x21fc386808313ca)) (q (w 0x2bc053869710ea 0x31bc4cf8a090e1e 0x22434940839412 0x13442c1822906e6) (w 0x20c1388d1b1a26 0x1ab405480af014e 0x267c3728a090e1e 0x190a00dc0330036))) (q (q (w 0xffc18840338646 0xc441e9853c8107 0x5d2044c7ad0c96 0x169c04480a79a36) (w 0x2a463789a10bce 0x5d431e8b268157 0x268c328823d0f5a 0x2ae52280a90156)) (q (w 0x2be07a85491a75 0x2ecc4d185a70111 0x26842fa86ad0b06 0x17d4057408998de) (w 0x22405340af83f6 0x1c72044c0a90156 0x346c00a80a78b06 0x226054802b0112)))))) (q (q (q (q (q (w 0x160c055cd1b001d 0x5ba0bac0a90253 0x20414181ad8412 0x24f40a1857f00a6) (w 0x14c0d641438bca 0x6b604081090506 0x231c15281f30311 0x10c0d689a11346)) (q (w 0x21d43d1870d145a 0x424040869710fe 0x13f2021c1430806 0x2061ff8bb90a36) (w 0x282c38680ef1a51 0x89c43f89e911ae 0x310c02182cb0d2e 0xd4c15881430102))) (q (q (w 0x2a434a81751392 0x2aa021c2e318de 0x2a5a040c0a91a02 0x27a44ed8a0b0976) (w 0xb2c1ff822709fe 0x2a404085050a12 0x2aa040c9c906a6 0x5d605483ff0622)) (q (w 0x34040078591077d 0x1f40ba85090212 0x272415881430102 0x4d4004407d8152) (w 0x294122804503ea 0x19bc33b864b0572 0x89c4398ac70ee2 0x1a5c43f87a318ce)))) (q (q (q (w 0x10c094807c808b 0x112c0448c6f0152 0x10e00d86e9002e 0x25ec68d80a7001d) (w 0x112c04480a90086 0x10e00d86e9002e 0x160c26882910105 0x15ec141822880fb)) (q (w 0x307c68d800f0b06 0x2a42d6804304e2 0x5c225808918de 0x2aa021c01b0dd2) (w 0x22402186510f5a 0x1ba400b844b0152 0x346c00940438036 0x20605486510f5a))) (q (q (w 0x2a468d80a70025 0x20e00b844b0086 0x22643f817b10e5 0x15ec4e4832d06e5) (w 0x8440098335014f 0x2ae054863f0c7a 0x25411589ed0cc5 0x1bd43bb82a303ba)) (q (w 0x166456380d1066e 0x21cc0ff87a314c6 0x10e40e9887f10ea 0x3d42d382e30d2e) (w 0x2a40368a448253 0x29cc15e80aa80db 0x16b4041806d148a 0x2a463780430102))))) (q (q (q (q (w 0x6c37480170896 0x1b609589928087 0x1d611b807514ad 0x1a7c491806d11bd) (w 0x1b8c3db8ad50103 0x4a041c01b0086 0x2c54880ab8622 0x44403b41438022)) (q (w 0x11c431c84231426 0x7432f86610286 0x18640058a910806 0x4220a1c01109aa) (w 0x18e45b48a130222 0x740a187ad0026 0x44620184d50c32 0x194449b87ad0025))) (q (q (w 0xa2c11389928287 0x5d650d85ef00ce 0x5d44f080750101 0xb7c32b88b90162) (w 0x14c167829d04ee 0x186434f80830572 0x6c37187b709aa 0x150433940758086)) (q (w 0x12cc0848a1b1426 0x4c5b481430196 0x1abc2e340818f5a 0x4ac07e40838c72) (w 0x24401881210b42 0x80a018c4d50c32 0x138c06883450756 0x10e443a8a630b32)))) (q (q (q (w 0xc407a81290d2e 0x28844e78a1b0726 0x278448082fb007a 0x1262018c4d51326) (w 0x8f411987ad0ca6 0x186402980310ca2 0x7c048403189aa 0x2be00e8a13015e)) (q (w 0x2c62fc80e909d5 0x264c33f83e10981 0x2b1c0fc8afb01a2 0xd1419b87a314c6) (w 0x21fc43a8873162a 0x5f407a8cef0066 0x2bc16d8a1b0162 0x273c4f080310bf2))) (q (q (w 0x135417d801d1442 0x10ac1f140319202 0x271c1d787d10baa 0x138c06886f30cfe) (w 0x298c56381f915f6 0xcdc43a8873162a 0x3d40198643068a 0xfc08340338bde)) (q (w 0x4ac11383111246 0xcc04889930942 0x16bc16d8a1b0bde 0xf451089cf015e) (w 0x2c5488403003a 0xce00884d50c32 0x87c3258645022d 0xdbc12486710146)))))))) (q (q (q (q (q (q (q (w 0x264c03b80910222 0x14c0f781431436 0x2be26a86190212 0x284c055c0cb0155) (w 0xf451089cf0252 0x135430c800b1522 0x2c608481ef0022 0x2bc05880ab0c89)) (q (w 0x7bc4c981431436 0x2a4401980530212 0x1d417d89010062 0x1edc37184d50c32) (w 0x2c008801b0086 0x53401a88608063 0x77424180810c9e 0x87c08b89250c96))) (q (q (w 0x1c3456384850492 0xb8c34b887f10e6 0x4240f78077139e 0xce50985e700a6) (w 0x2b5446f8b0f0c49 0x264c02980331202 0x42432882648067 0x2a442808a9280eb)) (q (w 0x1d450d803300fe 0xce0058011000a 0x6ca03ac12b0e41 0x1ad45dc817f009e) (w 0x1c841b6869f02b6 0x13e008892301fa 0x4ac46f85050331 0x53203bc9f11326)))) (q (q (q (w 0x1de03b80819792 0x78407385b51171 0xe3446f8901036a 0xdb43a2869f00fe) (w 0x17b403b8923009e 0x27c401989e100a6 0xce37186e90f6e 0x30ac147804b02dd)) (q (w 0x8f411982fd0ce2 0xcc50d865105b6 0xce3db86e300a6 0x18aa025c13f0299) (w 0x353c4c980778a0a 0x1dc272407f8996 0x1904339846908ce 0x2ecc4c98589029e))) (q (q (w 0x178c5d68687036e 0x132c1fd87ad00fe 0x1de14e86510102 0x4cc03fc74503b5) (w 0x248c027814d1326 0x1de4f8829d00ee 0x33d404481330121 0x352055c9931442)) (q (w 0x1a5c43980f90ade 0x144f083d91326 0x534057c0ab1426 0x27c43db86e9009e) (w 0x13e01985ef0dc6 0x43c24a81830ce5 0x334c27285a50c96 0xf4c60280a50c72))))) (q (q (q (q (w 0x2b1c4c980130642 0x21cc0f28cd109f6 0x5f446f8cef0a0a 0x278404084cb00da) (w 0x27c40058a13000a 0x20603b8a1b0bde 0x5f44c980890c85 0x311a058ca21014b)) (q (w 0x36c380825910b6 0x1dc4386845d0af2 0x7ec43f89290e7a 0x7c0dd8ae50c86) (w 0xf44e784ef0162 0x2ac0a6403d8b5e 0x286c0278081007a 0x1ba4018803300ee))) (q (q (w 0x6c02187b70dc6 0xce2f780ae8063 0x286c14e807f1795 0x5343a889f10066) (w 0x1b8c02187b70dd2 0x1eb409e40338036 0xbb201ec651126e 0x15e46448d29012a)) (q (w 0x6ec1bb8c4b04b2 0x2b1c491896501b6 0x1cf43b8870d145a 0x21d4439845d0632) (w 0x190c572892910fe 0x28844e7801f03f6 0x17d44f084ef13e2 0x286c0528a130b4e)))) (q (q (q (w 0x143d48a13007a 0x13e4f88a2113c2 0x1de201861f11bd 0x1fe49187210175) (w 0x264c03b84030256 0x248c390800680ef 0x240406c84e6800f 0x66c50980571a52)) (q (w 0x21fc668870d027a 0x237c34b82e30a0a 0x132c51089cf02fa 0x1eb44c980070256) (w 0x13c2fc80770ca2 0x1b8c374803313e2 0xc400d80430f6e 0x6fc09d81ec8067))) (q (q (w 0x7ec2c985bd1106 0x21d45098bd5145a 0x2da42fc8cef0bf6 0x39409e89e108a6) (w 0x1b6c42c86870b12 0x19443d6829d139e 0x752027c4d50c32 0x1ee438085bd08c2)) (q (w 0x3dc0718225145a 0x33d42c982cb10ea 0x2f5446589e103f6 0x8d405b858b1426) (w 0xd4c0db836b04e6 0x273c3288007009e 0x135430c899302fa 0x91c03388b8800f)))))) (q (q (q (q (q (w 0x278433981f3096a 0x4f406586390106 0x1b6c36f86870b12 0x112027c2770f5a) (w 0x278421d86690b52 0xfc31c89230716 0x240409e869f03c6 0x19fc1e98afb0622)) (q (w 0x192c32b85d10bae 0x2b1c5098353009e 0x224165877114c6 0x89c43f887510e6) (w 0x1c50d85ef0c86 0x5f446f899305c6 0x135430c801d1442 0x1bc43048434800f))) (q (q (w 0x1fc108815b0d12 0x4ac49180fd0e42 0x286c2f78227022e 0x1b7a01fc64b0ca2) (w 0x135430c803f00ea 0xfc1b68624807f 0x1b8c01980071326 0xc400d80430f6e)) (q (w 0x7bc28d82f4800f 0x1cbc3d68b69027a 0x18640298651047a 0x195c17a86748067) (w 0x18e422d8a12807f 0x902022c9e10c5a 0xe1c11c81b7040e 0xb403282d700a6)))) (q (q (q (w 0x11433b84b51172 0xfc09e8b690cb2 0x27841c9851b03ca 0xcc50d861900a6) (w 0xb634a814b09aa 0x844019c06d1245 0x3f201fc0530da2 0x135430c86b300da)) (q (w 0x11401f813c808b 0x14c0f784d50c32 0x1c1c019402d805a 0x278460a88771172) (w 0x179410b810917aa 0x310c03f402d805a 0x4cc095844b0e42 0x27c44c987b70dc6))) (q (q (w 0x1edc0188007005a 0xb600d86e30086 0x42411f834d0425 0x1d1436a86d70ce2) (w 0x14c1c781e7070e 0x12c28284f88067 0x82401584cf0066 0x6dc3a28923051e)) (q (w 0xce02983871326 0x1d145e583170895 0xfe3db86e300a6 0x1904149846d0ce5) (w 0x19d404381aa808b 0x9f4225404b86de 0xac41218159027e 0x114025823d0212))))) (q (q (q (q (w 0x264c019803f0dae 0xe3c1c381e7036e 0x1d1449180310dd2 0x1c029802d11be) (w 0x10c00d86e30f6e 0xfe02981948067 0xf4368807d0279 0xf6029810903de)) (q (w 0x298c10b8c951425 0x1a5c0f988750482 0xe4c4c982390872 0xf44f0890101ea) (w 0xf60298ad50396 0x9bc09e8589031d 0x194411e8b690f5a 0x186417d803f007a))) (q (q (w 0x2b540e5803313e2 0x14c016817d11be 0x10c3db8031000e 0x2d2003c01b0dc6) (w 0xa5a00dca4705de 0xdea016c23d0462 0xec10c40318212 0x8438182868067)) (q (w 0x860c9819702d6 0xee4f8875311bd 0x54009800f0055 0x130c1ae8c84801f) (w 0x27ca009ca270d06 0x2b400740158002 0x37c540800e807b 0x794007403f8152)))) (q (q (q (w 0x3a021c5090322 0x9a400740458b06 0x42402981ef0196 0x56c368800e8097) (w 0x13e0f7836d0422 0x3a02bc01511a5 0x19632887ad02c6 0x346c036c7ad001d)) (q (w 0xbc417940758152 0x28c016803903a2 0xb611e85ab021a 0x194411e8b6900c9) (w 0x15cc045403980a6 0x31a40dd88c680ef 0x25ec00c88c480fb 0x20634f88e680ff))) (q (q (w 0x27240548d1b0089 0x20e171824a808b 0x2264d0801911a9 0x4e03481a90025) (w 0x6c2045c559001d 0x440bf4095863a 0x4618e83ff0366 0x132c282811519a5)) (q (w 0x1f60e7807c814b 0x31a055c21718b1 0xf60ec809d007a 0x27401e84b1001d) (w 0x226c2e788b2807b 0x2b60fd861a813b 0x25a057c3b309bd 0x2c6265810304f6))))))) (q (q (q (q (q (q (w 0x2d600785ad01a5 0x1f9205bcccd06c9 0x141c12640bb87ae 0x34618a80b6818f) (w 0x34e247819b1111 0xfe373803f1449 0x36e3288a8102a9 0x1b9c29c8a451435)) (q (w 0x2fb206fc0b716fa 0x1702071c5391386 0x31143438b250066 0x1b9c07180b68067) (w 0x181c31b803281c7 0x1ccc37d82228067 0x167420883d70f1a 0x1db43ed87410d56))) (q (q (w 0x54c39a8739154a 0x1a643b985f100d2 0x284c46f8607039e 0x33344e78a210cce) (w 0x1112072c5450a76 0x17ac0fd84550d06 0x333401d802481d3 0x9626a80e50b5e)) (q (w 0x188c05d40e599e6 0x1f74023859d0816 0xd2c0748841145a 0x28841338bd513c2) (w 0x151450985eb03f6 0x33340728c9f0a76 0x2dc06f80e3004a 0x2792012c0d10dce)))) (q (q (q (w 0x2de01280479386 0xce01985cf13fd 0x141c4eb85cf0731 0x58205dc8d30d3a) (w 0x7140b78079185a 0x2df450089d70182 0x1e404280c880f3 0x76404d80270472)) (q (w 0x261c0f8810116fa 0x141c3688260804f 0x9c45880e113ae 0x261c3b087970e76) (w 0x163410881a503e2 0x9e08088d3033a 0x1e648b812b130d 0x234c50480bb004e))) (q (q (w 0x30ec01280b7199a 0x1e9c1dd80b4804f 0xf9c08f827d19a2 0x1d7c2818b671936) (w 0x2164f28b7d0996 0xcc2e7813713fd 0x282418a883b13ae 0x14e447a88d30aa6)) (q (w 0x9c0128539010a 0x181c2c989fe8067 0x142c41d869913ae 0x142c47a824d01ea) (w 0x940138033008e 0x260a012c025140e 0x33841a789e70d52 0xce660899a804f))))) (q (q (q (q (w 0x2e32023cabb119d 0x266418a834b00d2 0xc8400789a10776 0x160c2c483a301b2) (w 0x30bc3af8b6700fa 0x2df429c89a30066 0x1f63d787b28067 0x1a7c03e85470c49)) (q (w 0xcc4e182fb05f2 0xcc4e180468067 0x5e2019c025199a 0x25427f407d8a06) (w 0x296c2c6836d0d12 0x1834095891706c6 0x28044c3867913fe 0x21646980ef16fa))) (q (q (w 0x211c23f8a370a7d 0xb8c057821b0fb2 0x169c2f483a9130e 0x85406389ff13ae) (w 0x3bc2a988f5010a 0x2914504807d13ca 0x280c4dc88d31402 0x14e45be8033133e)) (q (w 0x161c1414033804a 0x23fc03ecc631502 0x4ac4c840858a92 0x25646e869f1242) (w 0x3334512854d11fe 0xcc01289a9140e 0x19414e8b688067 0x66412a40658ca2)))) (q (q (q (w 0x132c66f844f1936 0x12a40a584ef13de 0x2642057c53904a6 0x28642d385eb0eba) (w 0x139406c80b10746 0x132c66f844f1936 0x52c29c84ef13de 0x356c50880850066)) (q (w 0xcc29c8a25015e 0x9650380251352 0x23fc265810f089d 0x942a3854d13de) (w 0x52c29c84ef140e 0x960198c3b0066 0x1c2019cbfd162d 0x6bc32081e10062))) (q (q (w 0x8440ad81651112 0x64c2c6836d08ae 0x1cec385892102a6 0xd2437f87970256) (w 0x14c0128033144a 0xb8c47f80e70386 0x1a7c46e8a071322 0xc64c888dd162e)) (q (w 0x2894019c0a91815 0x2164d480718dce 0x2894057c12b041d 0x26a404289ef0dce) (w 0x281c018899111ba 0x27bc05789908063 0x2163738a250066 0x2a94531879b1a51)))))) (q (q (q (q (q (w 0x1a0c1ef871a815f 0x1c4c26e8a110746 0x9401989ef0b9e 0x54c39a8a63154a) (w 0x2c607381c300d2 0x28941a48c991321 0x54c39a8aa50162 0x39c0e189df00d2)) (q (w 0x48c44b86ea8163 0x10dc45b87071242 0xbbc50880af0e6a 0x9435b803313de) (w 0x2c407381c31396 0x281c01888ff1352 0x114c1da40af91ba 0x28642c387cd0696))) (q (q (w 0x3344758c430e02 0x1c2c45b8193096e 0x1540318059172a 0x71c02e87950f2e) (w 0x140450881fb0d76 0x272c01284d5000a 0x2d61a4840301ce 0x32c33b85870509)) (q (w 0x2cbc04940b78c12 0x2ae4318862f032e 0x1aec3cb87bd0e16 0xb7c05b8a1103f6) (w 0x54c45b8059096e 0x166439a8c71086e 0x28941a480b513de 0x944d480b1015e)))) (q (q (q (w 0x281c0e180311396 0x21446e88ff01ce 0x254018c8dd140e 0x2162c48cd880b3) (w 0xc401f80591351 0x35c04b4031940e 0x52c66f827c80b3 0x44c13f409389de)) (q (w 0x25e2c48146812b 0xec42ea83d706fd 0x2bec1d583a50cfe 0x211c3cb8ab909c6) (w 0x2be07a85990686 0x337c4d481990125 0x2c601884ef0296 0x254049835500d5))) (q (q (w 0x13bc0a58cdf0996 0xf4c549406b8062 0x2c40358a110c52 0x337c0198a250692) (w 0x23fc018814b09de 0x264450c89a913be 0x24e02983ca80d7 0x9041b780730471)) (q (w 0x20b415680aa80e7 0xa0c3cb856f0b0e 0x1cc0f9820b060a 0xb8c0188025042e) (w 0x1c02039c0531322 0x5ac0b3843d0276 0x1f6c317819308fe 0x1fec3d28749158e))))) (q (q (q (q (w 0x17a410087ff0fea 0xa7c2d38c950752 0x72c1a480731422 0x24840dc8093144a) (w 0x287401280530e8a 0x264450c80311396 0x1ce47f80f51352 0xd24055cc6f1449)) (q (w 0x89c2f88a11015e 0x27bc07a80730cf2 0x28740128a1900d6 0x264450389df11fe) (w 0x1ce01c89a880d7 0x2842057c03313dd 0x135407a801b0b26 0x26a44ef88ff015e))) (q (q (w 0x34c04a8058815f 0x13bc0a58cdf04f6 0x2341f040598996 0x23e0338b4b011e) (w 0x5a40478729116d 0x2874568819302ce 0x1c2c3ca876d1396 0x6e41a484750f2e)) (q (w 0x23c06c807a811f 0xa7465787ad1242 0x337c02c8a110ca2 0x52c01284ef0996) (w 0x289450388ff0062 0x28442fd806480b3 0x289402c89ef09c2 0x26440358073015e)))) (q (q (q (w 0x1664d489df11fe 0x1e5c55c8c950a29 0x3d401289df03d6 0x23fc02c807113de) (w 0x166503805906ca 0x2642032c49f0c41 0x24bc30e405980b2 0x12c0e582390016)) (q (w 0x42402980870492 0x26a401880590a12 0xd6c42386f68017 0x18c4633813b06ee) (w 0x3c42f583490c5e 0x28444908a2502e2 0x13540028caf0066 0x16420188ff0062))) (q (q (w 0xa040178218800b 0x79444484350652 0x28d46338353010a 0xbbc51283c70f22) (w 0x3d433c8a110c12 0x2c4c8800513de 0x16428488ff1352 0xb12002ca190062)) (q (w 0x1ddc3c286f5011a 0x8b41c082790e12 0x68c1ac816902ce 0x2e1718be1067e) (w 0x1dd425983bf1399 0x14242c68a770086 0x65a017c0870212 0x1c2c3dd81930016))))))))) (q (q (q (q (q (q (q (w 0x1e443cb8aa5146a 0x1c44f780f503d6 0xcfc50e89cb004a 0x24844c888ff0392) (w 0x28640188059005e 0xa02005ca07000a 0x294c021877507fa 0x28d45ae89210b1a)) (q (w 0x7ac33c87911422 0x89c03889ef01ea 0xc402c850911fe 0x2864002800b1322) (w 0x30442cb4005940e 0x306c04c8c170d1a 0x1430183ef0017 0x1601880590a12))) (q (q (w 0x26a400282530061 0x2a42a5807c805f 0xf741eb80768087 0x10c420885a3074a) (w 0x1e8453187db105a 0x19c2f8879d0f3e 0x22025c1bd094e 0x1c34123808303f2)) (q (w 0x4d42d188310ee2 0x12c633813b034e 0x17c403384a7037a 0xb7c56a4009844e) (w 0x264f78009116e 0x272c01284ef0a0a 0x1a7c490814b143a 0x10c51280311322)))) (q (q (q (w 0x132c319404b800a 0x12c00481e3021e 0x24844c88043144a 0x13bc4d4802f0d3e) (w 0x52c50e89cb004a 0x277c50c80050062 0xfe01f80048013 0x12004ca070012)) (q (w 0x1d1a021c031017e 0x105c0828b69086a 0x5744e684d3019e 0x42c44480430f8a) (w 0x1424201809703ca 0x144d4803103c6 0xfc50340098012 0x36c1b240098012))) (q (q (w 0x24503802f000a 0x17dc0568040805f 0xbc018802509de 0x22017ca0713be) (w 0x26a40188005092e 0xc454f8364807f 0x1601f8a07000a 0x284437384891449)) (q (w 0x2400289ef005e 0x2a002c03f140e 0x1430183ef0a12 0x138a002c0310012) (w 0x1ebc489400995e2 0x90406e836e8017 0xc618a8004805f 0x279201fc9c30009))))) (q (q (q (q (w 0x2622020c9ff0b9e 0x270c2d840438b9e 0x1acc00884fe8097 0x296c1b6826d0d12) (w 0x1a7c108858d08ae 0x1d54005401196fa 0x260a005c12b0022 0x2dcc00580118086)) (q (w 0x1b3c0d0400b82be 0x7ec0ab829f013a 0x235c4678b7311aa 0x2df4012803f0016) (w 0x2e002815f0062 0x2dcc46989c30081 0xc4002815f0016 0x2c5b9804a8017))) (q (q (w 0x246a005c0050062 0xc64c5812b04e2 0x2e201fcc491305 0x1ffc09287a30e1a) (w 0x24740978c9500be 0xb8c09589111232 0xfa021c0ef039e 0x14277802717ce)) (q (w 0x10c0088980804f 0x1a74018802704e2 0xc544e18b7d04ce 0x14012800b16e6) (w 0x3064373803a804f 0x270c18a8b73004e 0x275a005c0050016 0x2c5b983150082)))) (q (q (q (w 0x237a005c0051386 0x10cc46240278dce 0xf440568843108e 0xc542f88b7311aa) (w 0x23345be88d711b2 0x9400589c3119e 0x30ec002883b000a 0x131c4fd4005800a)) (q (w 0x8bc568400b800a 0x1c2c03182050aae 0x71c02e8b950e76 0x1aec1a487950f2e) (w 0x7ec0e1812701ce 0x17c406a8c90804b 0xc6253806707b2 0x144fd81df0015))) (q (q (w 0x27ec3d589a91322 0x262a005ca07000a 0xee5be823b0266 0x269201fc1f900b9) (w 0x2682020c8d9017a 0x266a021c8d5017a 0x2342025c8cf017a 0x3ac4fe40598302)) (q (w 0x17e05e8c9c80bb 0x18e46680bd1331 0x4fc29380bd1215 0x14b4002814c80cf) (w 0x1ae005800500ba 0x3fa038c3150015 0x2912039c00b000a 0x2a03bc15101f6)))))) (q (q (q (q (q (w 0x17a01dc06b0076 0x17e2018751163e 0x1a7c37a82c7007d 0xfe4c682671a5e) (w 0x1c343ee88070025 0x4e2f8884f109a 0x1a1c2d2831f0db5 0x3c190867c80f7)) (q (w 0x2624012808080fb 0xfc009807b00fa 0x17c413381270262 0x17c35b8453131a) (w 0x115c5f7815b001e 0x1c4099812d1212 0x4e002800b00d6 0x3272012c1cd18a9))) (q (q (w 0x25ec48480250026 0x1401d8133025a 0x100c035814b0016 0x1d42009c06b04be) (w 0x239c03b80258dce 0x444c484d50576 0x4cc096890916e6 0x4c034806b0016)) (q (w 0x46035825f00e2 0x1ac0998c871301 0x3a008c00b0022 0x1b9c30c4013896a) (w 0x1f40cf80428077 0x296401a868700c2 0x164133856f1a5e 0x8ec1138041000a)))) (q (q (q (w 0x56c00784530022 0xfe22b800b06da 0xfc01887071135 0x164005823b00ce) (w 0xc600888c7000a 0x20ac2028b3b0b45 0x10443eb87db158e 0x2b5c44d854d094e)) (q (w 0x100c34f81e11176 0xfe0da83d90be2 0x335400880311189 0x1c400580110096) (w 0x4403980268063 0x9e005803119aa 0xc401380ff0075 0x2a013c0050016))) (q (q (w 0x440138a430d3a 0x9e002801100ae 0x15d456387db04ad 0xd443fa87fb0ae2) (w 0x10c1ec85e91622 0x151c25e82670476 0x2c5b986e7003a 0x140088059003a)) (q (w 0x140088057004e 0xee37380568063 0xc40af8149118d 0x4402c80270016) (w 0x140088057000a 0xc464f80628083 0x1b9c020800b0022 0x164013801d0002))))) (q (q (q (q (w 0x1c02080050022 0x162af808a8003 0x2e69784f1074d 0x2892008c05b0e45) (w 0x61463780070cf6 0x9e5b98007144a 0x26a2018c00711b9 0x161c27c4041800e)) (q (w 0x16466f84cb014a 0x1b9c00a40438002 0x644d4802709de 0xc400380430002) (w 0x10e000811a802b 0x15f2025c69f162d 0x56c00783210d0e 0xdb422b8a5b0422))) (q (q (w 0x1b9c4d48b170002 0x27ec0038015004e 0x4cc0038a07000e 0x1c2fe4015802a) (w 0x15e0038990804f 0xa42074015802a 0x1f5c3b38061048e 0x565b980148053)) (q (w 0x463786e70121 0x237400c89a880b7 0x16e000805b000e 0x1c02fc6e70155) (w 0x18402589a880c3 0x12e003899100b6 0x7cc051830f1431 0x400a846f0036)))) (q (q (q (w 0x84416c804e8037 0x161c4fd404f9242 0xbc1588133194a 0xdbc1208049005a) (w 0x28c10b8053028a 0xb600080151322 0x464304812b009d 0x16c4c8805f1352)) (q (w 0x294c4904049800e 0x298c5bd84bb0256 0x1774099873513f6 0x146c00d8a25005a) (w 0x17c4d4804913be 0x12c47f80030386 0x544f7805b0296 0x565b980071322))) (q (q (w 0x27ba00dc01d00b9 0x417b402d800e 0x12e000811c8093 0x7a027c0010ec5) (w 0x43c0401f8002 0x17600082cc80b7 0x5da02fc0011169 0x40be40618002)) (q (w 0x19e000877c80c7 0x242035c0010f31 0x42a140718002 0x66000801880e7) (w 0x81a03bc0010419 0x4044407b8002 0x6000807e80fb 0x281a03fc007140d))))))) (q (q (q (q (q (q (w 0x5600a800716e6 0x4e06184b10025 0x2064cd8019119d 0x90a041c0190061) (w 0x122042c1d700f6 0x19c015804b00ee 0x12637380708057 0xbac29c8ac3008d)) (q (w 0x10c43ec8a2d009e 0x1b3c2f583a91136 0x2df446788d511ae 0x12e00a801902be) (w 0x2842033ccd51199 0x24e40764077800e 0x64485408794c6 0x644d24089917a))) (q (q (w 0x17c3a1408b91b2 0x211c2a981fd14c6 0x17e192842f04a2 0x2364d4801911b9) (w 0x16203bc01500ed 0x5c00380338066 0x29c007408f80e2 0x1140548d1b0dae)) (q (w 0x16b41ba804580ea 0x1452240918b96 0x2892002cc1f030e 0x9c400a89fb0122) (w 0x24600389fb144a 0x242022c2710089 0x1b9c0038a25002e 0x1d41b2409180fe)))) (q (q (q (w 0x24450c865100fe 0x1c3d5800713f6 0x24618a8007140e 0x10c345807b0319) (w 0x14c1be404380b6 0x4c04f858680b7 0x14402683111772 0x72c03781d1010a)) (q (w 0x16b403980530056 0x132c04889a90072 0x10c02d81e9002a 0x132c01c85ad00e6) (w 0x26a414c808d0296 0x264408c80150122 0xb40488007011a 0xbc03d81b68027))) (q (q (w 0xe408481cb070e 0x24400389a900a6 0x22dc3ec88768057 0xea450386cf009e) (w 0x82017c0151422 0x11fc3c48bdf0d86 0x1d2456387db172a 0x2cc3ff87f50ff6)) (q (w 0x23fc0f48c95053e 0x169c2f4802f0006 0x6d450c89210a8e 0xa6401c805b144a) (w 0x52c4e58a1d0126 0x2440468a071352 0x4c0038a110752 0x1c01589df002a))))) (q (q (q (q (w 0x2644048808d0232 0x1aa001c315000e 0x2b74033401383e6 0x327c4e94021811e) (w 0x102015c02d119e 0x20c0158021004e 0x1a54521869c8043 0x5400f40218042)) (q (w 0xbe099802b8006 0x1c56e89910042 0xe456e8a068073 0x5c00f4039800e) (w 0xf200bc0150006 0x306201ec1d900ba 0x275c0108685002e 0x8601c800713be))) (q (q (w 0x86010847d0059 0x1fc3d580330091 0x114024403399aa 0x2df42d6813f00b2) (w 0x234c46288bd11ba 0xce00a83750066 0x140388cd5004d 0xe62c68c2e804f)) (q (w 0x1403880270709 0x7a013c0070066 0x960018015004a 0x5c03c403380f2) (w 0x1ac200bc0270066 0x944c38a070072 0x9c0038017000a 0x2241b6803e800b)))) (q (q (q (w 0xa6434e8ce1027e 0x8ec4698173118e 0x1f4003808d19aa 0xc00280210002) (w 0xf6c0154017802a 0x943b58b04804b 0x96003802b065e 0x1a7428181330299)) (q (w 0x1c0128987140e 0xc6a002c005002e 0x91434181f702da 0x1bf4005800d144e) (w 0x1f744038029006a 0x213456387a30ee2 0xf6409c8141109e 0xb434e8ce1064a))) (q (q (w 0x279c2f489b113d6 0xc003834f044e 0x260c0178081002a 0x16010800513ca) (w 0xc00a801f00fd 0x266400c88cc8017 0x5e26a8004801b 0x11403a86510b59)) (q (w 0x27ec00586e700e2 0x540038a071352 0x1c50389a90f56 0x275c00f88cc8043) (w 0x24c2012c0150006 0x3c02a86410b0a 0x17404d80c5007a 0x304188800303b2)))))) (q (q (q (q (q (w 0x9e10881d900ba 0x21a014c04911a5 0x2dac51b87690a7e 0xf7401388b10586) (w 0xdc47a81fd07ae 0x89c0e089310e22 0x261c50483a90bee 0x1a44ff8a031402)) (q (w 0x99c5be8029003e 0x13bc41d8c3b004a 0x11400a8003000a 0x540108b7d0b5a) (w 0x7c61d88c6804b 0x944cf802109de 0x82012c003002a 0xec00d4027990e))) (q (q (w 0xa60028021004a 0x94014814b1939 0x9e00b80270042 0x33042178c871331) (w 0x268c4d0801b0d6e 0x944ce802116fa 0x540018005004e 0x89c133805e8037)) (q (w 0x8600180050bd6 0x6a012c3750035 0x2c01840198032 0x6400d840302be) (w 0x100c0af80310266 0x1b2013c0190036 0xa625a84b10cca 0x192c49a804f108d)))) (q (q (q (w 0x1192015c003000a 0x3cc0c5837f0946 0x445888c950d92 0x1f6455c889100ca) (w 0xcec3828841172a 0x142fb83a905d6 0x36400940118006 0x7a400483c314b6)) (q (w 0x12740148ad71136 0xac008862d0ce6 0x534025843b1176 0xea42fb80210532) (w 0x34023869b0476 0x18c030803111a6 0x6c013807d0116 0x5c00c8003000a))) (q (q (w 0xcba006c015004a 0x151c3e384a70a3e 0x17dc034801d097a 0x277c503800b0752) (w 0x1c006802700ee 0x1e00180050036 0x145c277801f0141 0x3401380070d3a)) (q (w 0x5c00180150036 0x9743da400b8032 0x28241d4800b11ea 0x6d400f806913fe) (w 0xa6414a84ef02be 0x34003869d0a2e 0x5400c8005004e 0x1e00b801b0006))))) (q (q (q (w 0x15a000c0250002 0x365be800b800e 0xbe4218804f0fb1 0x22944c38989163a) (w 0x1a6c2f284030d9e 0x5c0018005052a 0x2c00d8015000e 0x3c59681b68027)) (q (w 0x195c1e98311070e 0x1f6c33988a51632 0x18b40f9849d094e 0x4414f80090ff6) (w 0xbe44738023135e 0x261c4c4842d163a 0x10ec14a80131316 0x100c034869b0bca))) (q (w 0x6c4c6815f029a 0x1400380030002 0x9400a80170032 0x641b8800b001a) (w 0x2c3ad80170016 0x36 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h11 h28 h44 h58 h59 h64 h81 h91 h92 h94 h112 h120 h122 h123 h127
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z903,(R Z4134 u112 112),Z903,Z903⟩,Z1817,(R u120 Z2678 120)⟩,⟨⟨Z183,Z3866,Z183,Z183⟩,(R u21 Z1083 21),(R u37 Z1969 37),(R u57 Z2927 57)⟩,⟨⟨Z488,Z3959,Z488,Z488⟩,(R (R Z1311 u28 28) u58 58),Z2251,Z3327⟩,⟨⟨Z671,(R Z4053 u91 91),Z671,Z671⟩,(R Z1627 u28 28),(R Z2408 u63 63),Z3543⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3754,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z941,Z4158,Z941,Z941⟩,Z1866,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3898,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1142 21),Z2020,(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z507,Z3978,Z507,Z507⟩,(R u21 Z1456 21),(R u37 Z2284 37),Z3390⟩,⟨⟨(R u11 Z731 11),Z4071,(R u11 Z731 11),(R u11 Z731 11)⟩,(R u101 (R u65 Z1704 65) 101),(R u64 Z2455 64),Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3782,(R u1 Z92 1),(R u1 Z92 1)⟩,Z995,(R u101 Z1890 101),(R u120 Z2795 120)⟩,⟨⟨Z400,Z3922,Z400,Z400⟩,Z1194,(R u57 Z2074 57),(R u64 Z3172 64)⟩,⟨⟨(R u11 Z532 11),Z4017,(R u11 Z532 11),(R u11 Z532 11)⟩,Z1513,Z2336,Z3445⟩,⟨⟨Z789,Z4089,Z789,Z789⟩,Z1752,(R Z2588 u122 122),Z3620⟩⟩,⟨⟨⟨Z157,Z3821,Z157,Z157⟩,(R u21 Z1048 21),(R u37 Z1913 37),(R u120 Z2888 120)⟩,⟨⟨Z466,Z3940,Z466,Z466⟩,Z1235,(R Z2142 u58 58),(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R (R Z615 u75 75) u92 92),Z4035,(R (R Z615 u75 75) u92 92),(R (R Z615 u75 75) u92 92)⟩,(R Z1577 u63 63),Z2373,Z3501⟩,⟨⟨Z811,Z4112,Z811,Z811⟩,Z1785,(R Z2645 u123 123),Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3724,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z921,(R Z4139 u112 112),Z921,Z921⟩,Z1825,(R u120 Z2685 120)⟩,⟨⟨Z188,Z3872,Z188,Z188⟩,(R u85 Z1103 85),(R u37 Z1973 37),(R u121 Z2940 121)⟩,⟨⟨Z495,(R Z3965 u91 91),Z495,Z495⟩,Z1322,Z2258,Z3334⟩,⟨⟨Z687,(R Z4057 u91 91),Z687,Z687⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u127 Z2425 127),Z3548⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,Z946,Z1870,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z332,Z3905,Z332,Z332⟩,Z1154,(R Z2032 u56 56),(R u57 Z3124 57)⟩,⟨⟨(R u11 Z517 11),(R Z3985 u91 91),(R u11 Z517 11),(R u11 Z517 11)⟩,(R u21 Z1467 21),(R u37 Z2291 37),Z3418⟩,⟨⟨Z748,Z4076,Z748,Z748⟩,Z1726,Z2511,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3787,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1014 u28 28),(R u101 Z1895 101),Z2804⟩,⟨⟨Z405,Z3926,Z405,Z405⟩,Z1213,Z2086,(R Z3183 u58 58)⟩,⟨⟨(R u11 Z538 11),Z4021,(R u11 Z538 11),(R u11 Z538 11)⟩,Z1519,Z2342,Z3458⟩,⟨⟨Z793,Z4094,Z793,Z793⟩,Z1758,(R Z2593 u122 122),Z3637⟩⟩,⟨⟨⟨Z161,Z3830,Z161,Z161⟩,(R u21 Z1057 21),(R u101 Z1933 101),(R u120 Z2895 120)⟩,⟨⟨Z472,Z3946,Z472,Z472⟩,(R u57 Z1248 57),(R Z2167 u122 122),(R u64 Z3283 64)⟩,⟨⟨Z621,Z4039,Z621,Z621⟩,Z1587,(R Z2378 u112 112),Z3509⟩,⟨⟨(R Z825 u112 112),Z4117,(R Z825 u112 112),(R Z825 u112 112)⟩,Z1796,Z2650,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3742,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z925,Z4145,Z925,Z925⟩,(R Z1843 u44 44),Z2689⟩,⟨⟨Z262,Z3877,Z262,Z262⟩,(R u85 Z1112 85),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨⟨Z499,Z3969,Z499,Z499⟩,(R (R Z1339 u94 94) u122 122),Z2265,Z3351⟩,⟨⟨Z693,(R Z4062 u91 91),Z693,Z693⟩,Z1659,(R Z2430 u112 112),Z3563⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,Z969,(R u37 Z1876 37),Z2771⟩,⟨⟨(R Z350 u69 69),(R Z3909 u112 112),(R Z350 u69 69),(R Z350 u69 69)⟩,(R u85 Z1166 85),(R u120 Z2047 120),(R u121 Z3138 121)⟩,⟨⟨(R u11 Z521 11),Z3995,(R u11 Z521 11),(R u11 Z521 11)⟩,(R Z1496 u94 94),(R u101 Z2310 101),Z3427⟩,⟨⟨(R Z775 u75 75),Z4081,(R Z775 u75 75),(R Z775 u75 75)⟩,Z1731,Z2547,Z3604⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1036 u92 92),(R u101 (R Z1904 u69 69) 101),(R u127 (R u120 Z2837 120) 127)⟩,⟨⟨(R u11 (R u1 Z421 1) 11),Z3930,(R u11 (R u1 Z421 1) 11),(R u11 (R u1 Z421 1) 11)⟩,(R u120 Z1218 120),(R u121 Z2102 121),(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u11 Z570 11),(R Z4025 u112 112),(R u11 Z570 11),(R u11 Z570 11)⟩,Z1526,Z2347,Z3471⟩,⟨⟨Z798,Z4100,Z798,Z798⟩,Z1763,(R Z2616 u59 59),Z3644⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1937 101),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨Z476,Z3950,Z476,Z476⟩,(R u121 Z1268 121),(R u11 Z2188 11),Z3318⟩,⟨⟨(R Z643 u5 5),Z4043,(R Z643 u5 5),(R Z643 u5 5)⟩,(R u127 Z1599 127),Z2383,Z3515⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4122,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1800,Z2657,Z3696⟩⟩⟩,⟨⟨⟨⟨Z35,Z3749,Z35,Z35⟩,⟨(R Z930 u81 81),Z4151,(R Z930 u81 81),(R Z930 u81 81)⟩,Z1855,Z2693⟩,⟨⟨Z284,Z3892,Z284,Z284⟩,(R u21 Z1132 21),(R u101 Z1999 101),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z503,Z3973,Z503,Z503⟩,(R u11 Z1358 11),(R Z2272 u112 112),Z3380⟩,⟨⟨Z710,Z4067,Z710,Z710⟩,(R u37 (R u1 Z1678 1) 37),(R u64 Z2443 64),Z3570⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z988 u81 81) u91 91),(R u37 Z1882 37),(R u120 Z2791 120)⟩,⟨⟨Z374,Z3916,Z374,Z374⟩,Z1182,(R Z2059 u112 112),(R u64 Z3160 64)⟩,⟨⟨(R u11 Z528 11),Z4003,(R u11 Z528 11),(R u11 Z528 11)⟩,Z1507,Z2329,Z3436⟩,⟨⟨Z781,(R Z4085 u112 112),Z781,Z781⟩,Z1737,(R Z2563 u58 58),Z3613⟩⟩,⟨⟨⟨Z149,Z3816,Z149,Z149⟩,(R Z1040 u92 92),(R u37 Z1908 37),(R u127 (R u120 Z2841 120) 127)⟩,⟨⟨Z459,Z3934,Z459,Z459⟩,(R u120 Z1223 120),Z2135,(R (R u127 (R Z3258 u123 123) 127) u128 128)⟩,⟨⟨Z609,Z4029,Z609,Z609⟩,Z1559,Z2361,Z3495⟩,⟨⟨Z805,Z4106,Z805,Z805⟩,Z1773,Z2630,Z3653⟩⟩,⟨⟨⟨Z179,Z3861,Z179,Z179⟩,(R u21 Z1079 21),Z1958,(R u57 Z2923 57)⟩,⟨⟨Z480,Z3954,Z480,Z480⟩,Z1288,(R (R Z2219 u75 75) u123 123),Z3323⟩,⟨⟨Z650,Z4048,Z650,Z650⟩,(R u64 Z1615 64),Z2391,Z3522⟩,⟨⟨Z897,Z4128,Z897,Z897⟩,Z1810,Z2667,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3718,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R Z4135 u112 112),Z906,Z906⟩,Z1818,(R u120 Z2679 120)⟩,⟨⟨Z185,Z3868,Z185,Z185⟩,(R u21 Z1084 21),(R u37 Z1970 37),(R u57 Z2928 57)⟩,⟨⟨Z489,Z3961,Z489,Z489⟩,(R (R Z1312 u28 28) u58 58),Z2252,Z3328⟩,⟨⟨Z677,(R Z4054 u91 91),Z677,Z677⟩,Z1640,(R u127 Z2420 127),Z3545⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3756,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z4159,Z943,Z943⟩,Z1867,(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3901,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u21 Z1143 21),Z2022,Z3105⟩,⟨⟨(R u11 Z513 11),Z3979,(R u11 Z513 11),(R u11 Z513 11)⟩,(R u21 Z1461 21),(R u37 Z2285 37),Z3399⟩,⟨⟨(R u11 Z736 11),Z4072,(R u11 Z736 11),(R u11 Z736 11)⟩,Z1712,(R Z2457 u44 44),Z3579⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z3783,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1001,(R u101 Z1891 101),Z2797⟩,⟨⟨Z402,Z3923,Z402,Z402⟩,Z1199,(R u57 Z2076 57),(R u64 Z3173 64)⟩,⟨⟨(R u11 Z533 11),(R Z4018 u91 91),(R u11 Z533 11),(R u11 Z533 11)⟩,Z1514,Z2339,Z3446⟩,⟨⟨Z790,Z4090,Z790,Z790⟩,Z1753,(R Z2589 u122 122),Z3632⟩⟩,⟨⟨⟨Z158,Z3822,Z158,Z158⟩,(R u21 Z1049 21),(R u37 Z1915 37),(R u120 Z2889 120)⟩,⟨⟨Z469,Z3943,Z469,Z469⟩,(R u57 Z1239 57),(R (R Z2143 u44 44) u58 58),(R u64 Z3276 64)⟩,⟨⟨(R (R Z616 u75 75) u92 92),Z4036,(R (R Z616 u75 75) u92 92),(R (R Z616 u75 75) u92 92)⟩,(R Z1579 u63 63),Z2374,Z3505⟩,⟨⟨Z815,Z4114,Z815,Z815⟩,Z1787,(R Z2646 u123 123),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,Z4141,Z922,Z922⟩,(R Z1839 u44 44),(R u120 Z2686 120)⟩,⟨⟨Z190,Z3874,Z190,Z190⟩,(R u85 Z1106 85),(R u101 Z1985 101),(R u121 Z2941 121)⟩,⟨⟨Z496,Z3966,Z496,Z496⟩,(R (R (R Z1336 u92 92) u94 94) u122 122),Z2259,Z3337⟩,⟨⟨Z688,(R Z4058 u91 91),Z688,Z688⟩,(R (R Z1656 u94 94) u128 128),Z2426,Z3551⟩⟩,⟨⟨⟨Z61,Z3761,Z61,Z61⟩,Z954,(R u37 Z1873 37),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z333,Z3906,Z333,Z333⟩,(R u85 Z1156 85),(R Z2034 u56 56),(R Z3129 u63 63)⟩,⟨⟨(R u11 Z518 11),Z3987,(R u11 Z518 11),(R u11 Z518 11)⟩,Z1470,(R u37 Z2296 37),Z3422⟩,⟨⟨Z770,Z4077,Z770,Z770⟩,Z1727,(R u121 Z2516 121),Z3601⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3789,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1015 u28 28),(R u101 Z1896 101),Z2806⟩,⟨⟨(R u11 (R u1 Z408 1) 11),Z3927,(R u11 (R u1 Z408 1) 11),(R u11 (R u1 Z408 1) 11)⟩,(R u120 Z1215 120),(R u121 Z2093 121),(R (R Z3205 u122 122) u128 128)⟩,⟨⟨Z565,Z4022,Z565,Z565⟩,Z1520,Z2344,Z3467⟩,⟨⟨Z794,Z4097,Z794,Z794⟩,Z1760,Z2594,Z3639⟩⟩,⟨⟨⟨Z163,Z3833,Z163,Z163⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1934 101),(R u120 Z2898 120)⟩,⟨⟨Z473,Z3947,Z473,Z473⟩,(R u57 Z1251 57),(R Z2168 u122 122),(R u64 (R (R Z3286 u56 56) u63 63) 64)⟩,⟨⟨Z622,Z4040,Z622,Z622⟩,(R u127 Z1588 127),(R Z2379 u112 112),Z3510⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4118,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1797,Z2651,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3745,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z926,Z4146,Z926,Z926⟩,(R Z1844 u44 44),(R u120 Z2690 120)⟩,⟨⟨(R Z270 u5 5),Z3879,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1128 u94 94),(R u101 Z1996 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z500,Z3970,Z500,Z500⟩,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2269,Z3372⟩,⟨⟨Z694,(R Z4063 u91 91),Z694,Z694⟩,(R u37 (R u1 Z1666 1) 37),Z2437,Z3564⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3765,(R u65 Z67 65),(R u65 Z67 65)⟩,Z972,(R u37 Z1878 37),(R Z2776 u56 56)⟩,⟨⟨Z353,Z3910,Z353,Z353⟩,(R u85 Z1169 85),(R u120 Z2049 120),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨(R u11 Z522 11),Z3997,(R u11 Z522 11),(R u11 Z522 11)⟩,Z1501,(R u101 Z2311 101),Z3428⟩,⟨⟨(R Z776 u75 75),Z4082,(R Z776 u75 75),(R Z776 u75 75)⟩,Z1732,Z2551,Z3608⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3811,(R Z139 u75 75),(R Z139 u75 75)⟩,(R Z1037 u92 92),Z1905,(R u120 Z2838 120)⟩,⟨⟨(R u65 Z440 65),(R Z3931 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1219,(R u121 Z2106 121),(R (R (R Z3210 u94 94) u122 122) u128 128)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4026,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,Z1553,Z2348,Z3488⟩,⟨⟨Z800,Z4103,Z800,Z800⟩,Z1765,Z2617,Z3645⟩⟩,⟨⟨⟨Z175,Z3858,Z175,Z175⟩,Z1076,(R u101 Z1938 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨Z477,Z3951,Z477,Z477⟩,(R u121 Z1271 121),(R (R Z2191 u44 44) u59 59),Z3319⟩,⟨⟨(R Z644 u5 5),Z4044,(R Z644 u5 5),(R Z644 u5 5)⟩,(R Z1600 u91 91),Z2386,Z3517⟩,⟨⟨Z883,(R Z4124 u112 112),Z883,Z883⟩,Z1801,Z2661,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3750,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z932 u81 81),Z4152,(R Z932 u81 81),(R Z932 u81 81)⟩,Z1856,Z2697⟩,⟨⟨Z287,Z3895,Z287,Z287⟩,(R u21 Z1133 21),(R u101 Z2000 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z504,Z3974,Z504,Z504⟩,(R (R Z1363 u28 28) u59 59),(R Z2275 u112 112),Z3384⟩,⟨⟨(R Z718 u94 94),Z4068,(R Z718 u94 94),(R Z718 u94 94)⟩,(R u101 (R u65 Z1692 65) 101),(R u64 Z2445 64),Z3572⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u37 Z1885 37),(R u120 Z2792 120)⟩,⟨⟨Z375,Z3918,Z375,Z375⟩,Z1187,Z2064,(R u64 Z3161 64)⟩,⟨⟨(R u11 Z529 11),Z4006,(R u11 Z529 11),(R u11 Z529 11)⟩,Z1510,Z2330,Z3437⟩,⟨⟨Z784,(R Z4086 u112 112),Z784,Z784⟩,Z1749,(R Z2565 u58 58),Z3615⟩⟩,⟨⟨⟨Z151,Z3817,Z151,Z151⟩,(R Z1041 u92 92),(R u37 Z1910 37),(R u127 Z2849 127)⟩,⟨⟨Z462,Z3935,Z462,Z462⟩,(R u120 Z1224 120),(R (R Z2138 u44 44) u58 58),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨(R (R Z612 u75 75) u92 92),Z4031,(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,Z1565,Z2362,Z3496⟩,⟨⟨Z806,Z4107,Z806,Z806⟩,Z1774,(R Z2641 u123 123),Z3656⟩⟩,⟨⟨⟨Z180,Z3862,Z180,Z180⟩,(R u21 Z1080 21),(R u37 Z1959 37),(R u57 Z2924 57)⟩,⟨⟨Z481,Z3955,Z481,Z481⟩,Z1296,(R (R Z2220 u75 75) u123 123),Z3324⟩,⟨⟨(R Z665 u69 69),(R Z4050 u91 91),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1620,Z2395,Z3524⟩,⟨⟨Z898,Z4130,Z898,Z898⟩,Z1811,(R u120 Z2674 120),Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3721,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z908,(R Z4136 u112 112),Z908,Z908⟩,Z1819,(R u120 Z2680 120)⟩,⟨⟨Z186,Z3870,Z186,Z186⟩,(R u21 Z1085 21),(R u37 Z1971 37),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z491,Z3963,Z491,Z491⟩,(R Z1313 u58 58),Z2253,Z3331⟩,⟨⟨Z683,(R Z4055 u91 91),Z683,Z683⟩,(R (R Z1653 u92 92) u94 94),Z2421,Z3546⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3757,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z944,Z4165,Z944,Z944⟩,Z1868,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R Z326 u5 5),(R Z3902 u91 91),(R Z326 u5 5),(R Z326 u5 5)⟩,(R u21 Z1144 21),Z2026,(R u57 Z3111 57)⟩,⟨⟨(R u11 Z515 11),Z3981,(R u11 Z515 11),(R u11 Z515 11)⟩,(R u21 Z1462 21),(R u37 Z2287 37),Z3412⟩,⟨⟨(R u11 Z742 11),Z4073,(R u11 Z742 11),(R u11 Z742 11)⟩,Z1723,Z2488,Z3589⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z3784,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R Z1011 u28 28),(R u101 Z1892 101),Z2798⟩,⟨⟨Z403,(R Z3924 u91 91),Z403,Z403⟩,(R Z1205 u56 56),(R u57 Z2080 57),(R u64 Z3174 64)⟩,⟨⟨(R u11 Z534 11),Z4019,(R u11 Z534 11),(R u11 Z534 11)⟩,Z1517,Z2340,Z3454⟩,⟨⟨Z791,Z4092,Z791,Z791⟩,Z1754,(R Z2591 u122 122),Z3633⟩⟩,⟨⟨⟨Z159,Z3823,Z159,Z159⟩,(R u21 Z1050 21),Z1931,(R u120 Z2891 120)⟩,⟨⟨Z470,Z3944,Z470,Z470⟩,(R u57 Z1242 57),(R Z2164 u122 122),(R u64 Z3277 64)⟩,⟨⟨Z618,Z4037,Z618,Z618⟩,Z1582,Z2375,Z3506⟩,⟨⟨Z817,(R Z4115 u112 112),Z817,Z817⟩,Z1788,Z2647,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z923,Z4142,Z923,Z923⟩,(R Z1840 u44 44),Z2687⟩,⟨⟨Z258,Z3875,Z258,Z258⟩,(R u85 Z1108 85),(R u101 Z1986 101),(R u121 Z2942 121)⟩,⟨⟨Z497,Z3967,Z497,Z497⟩,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2263,Z3339⟩,⟨⟨Z689,(R Z4059 u91 91),Z689,Z689⟩,(R (R Z1657 u92 92) u128 128),(R u127 Z2427 127),Z3559⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,Z956,(R u37 Z1874 37),Z2753⟩,⟨⟨Z335,Z3907,Z335,Z335⟩,(R u85 Z1157 85),(R Z2035 u56 56),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R u11 Z519 11),Z3990,(R u11 Z519 11),(R u11 Z519 11)⟩,(R u85 Z1484 85),Z2299,Z3424⟩,⟨⟨(R Z771 u75 75),Z4079,(R Z771 u75 75),(R Z771 u75 75)⟩,Z1728,(R Z2537 u81 81),Z3602⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3791,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1027,(R u101 Z1898 101),(R (R Z2827 u56 56) u63 63)⟩,⟨⟨(R u11 (R u1 Z417 1) 11),Z3928,(R u11 (R u1 Z417 1) 11),(R u11 (R u1 Z417 1) 11)⟩,Z1216,(R u121 Z2096 121),(R (R (R Z3206 u94 94) u122 122) u128 128)⟩,⟨⟨(R u11 Z566 11),Z4023,(R u11 Z566 11),(R u11 Z566 11)⟩,Z1524,Z2345,Z3469⟩,⟨⟨Z795,Z4098,Z795,Z795⟩,Z1761,Z2610,Z3641⟩⟩,⟨⟨⟨Z172,Z3835,Z172,Z172⟩,(R u85 Z1062 85),(R u101 Z1935 101),(R u120 Z2901 120)⟩,⟨⟨Z474,Z3948,Z474,Z474⟩,(R u57 Z1254 57),(R Z2169 u122 122),(R u64 (R (R Z3288 u56 56) u63 63) 64)⟩,⟨⟨Z625,(R Z4041 u112 112),Z625,Z625⟩,(R u127 Z1589 127),(R Z2381 u112 112),Z3512⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4119,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,Z1798,Z2655,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3746,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z927,Z4148,Z927,Z927⟩,Z1845,(R u120 Z2691 120)⟩,⟨⟨(R Z271 u5 5),Z3881,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u21 Z1130 21),(R u101 Z1997 101),Z3052⟩,⟨⟨Z501,Z3971,Z501,Z501⟩,(R u11 Z1353 11),(R Z2270 u112 112),Z3373⟩,⟨⟨Z695,Z4065,Z695,Z695⟩,(R u37 (R u1 Z1672 1) 37),(R u64 Z2438 64),Z3568⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3773,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z983 u81 81) u91 91),(R u37 Z1879 37),(R Z2777 u56 56)⟩,⟨⟨Z360,Z3913,Z360,Z360⟩,(R u85 Z1170 85),(R u120 Z2053 120),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u11 Z524 11),(R Z3999 u112 112),(R u11 Z524 11),(R u11 Z524 11)⟩,Z1503,(R u101 Z2316 101),Z3433⟩,⟨⟨Z777,Z4083,Z777,Z777⟩,Z1734,Z2560,Z3609⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,Z1038,(R u37 Z1906 37),(R u120 Z2839 120)⟩,⟨⟨(R u65 Z441 65),Z3932,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u120 Z1221 120),Z2117,(R u127 Z3253 127)⟩,⟨⟨Z602,Z4027,Z602,Z602⟩,Z1554,Z2353,Z3489⟩,⟨⟨Z801,Z4104,Z801,Z801⟩,Z1770,(R Z2618 u59 59),Z3651⟩⟩,⟨⟨⟨Z176,Z3859,Z176,Z176⟩,(R u21 Z1077 21),(R u101 Z1939 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z478,(R Z3952 u112 112),Z478,Z478⟩,(R u121 Z1280 121),Z2197,Z3321⟩,⟨⟨Z645,Z4045,Z645,Z645⟩,Z1606,Z2387,Z3519⟩,⟨⟨Z894,Z4125,Z894,Z894⟩,Z1808,Z2662,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3752,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z934 u81 81),Z4156,(R Z934 u81 81),(R Z934 u81 81)⟩,Z1857,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨Z288,Z3896,Z288,Z288⟩,(R u21 Z1140 21),Z2011,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128)⟩,⟨⟨Z505,Z3975,Z505,Z505⟩,(R u21 Z1449 21),Z2276,Z3385⟩,⟨⟨(R Z720 u94 94),Z4069,(R Z720 u94 94),(R Z720 u94 94)⟩,(R u101 (R u65 Z1698 65) 101),(R u64 Z2449 64),Z3574⟩⟩,⟨⟨⟨Z88,Z3778,Z88,Z88⟩,Z990,(R u37 (R Z1888 u5 5) 37),(R u120 Z2793 120)⟩,⟨⟨Z376,Z3919,Z376,Z376⟩,Z1188,(R u57 Z2067 57),(R u64 Z3162 64)⟩,⟨⟨(R u11 Z530 11),Z4011,(R u11 Z530 11),(R u11 Z530 11)⟩,Z1511,Z2333,Z3439⟩,⟨⟨Z786,Z4087,Z786,Z786⟩,Z1750,(R Z2567 u58 58),Z3616⟩⟩,⟨⟨⟨Z155,Z3818,Z155,Z155⟩,(R u21 Z1044 21),(R u37 Z1911 37),(R u127 Z2850 127)⟩,⟨⟨Z463,Z3937,Z463,Z463⟩,(R u120 Z1226 120),(R (R Z2140 u44 44) u58 58),(R (R u127 (R Z3260 u123 123) 127) u128 128)⟩,⟨⟨(R Z613 u75 75),Z4032,(R Z613 u75 75),(R Z613 u75 75)⟩,Z1570,Z2365,Z3498⟩,⟨⟨Z808,Z4109,Z808,Z808⟩,Z1775,(R Z2642 u123 123),Z3658⟩⟩,⟨⟨⟨Z181,Z3863,Z181,Z181⟩,(R u21 Z1081 21),(R u37 Z1960 37),(R u57 Z2925 57)⟩,⟨⟨Z484,Z3956,Z484,Z484⟩,Z1305,(R (R Z2221 u75 75) u123 123),Z3325⟩,⟨⟨(R Z666 u69 69),(R Z4051 u91 91),(R Z666 u69 69),(R Z666 u69 69)⟩,(R u64 Z1621 64),Z2400,Z3525⟩,⟨⟨Z899,Z4131,Z899,Z899⟩,Z1813,Z2675,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z920,(R Z4138 u112 112),Z920,Z920⟩,Z1822,(R u120 Z2684 120)⟩,⟨⟨Z187,Z3871,Z187,Z187⟩,(R u21 Z1086 21),(R u37 Z1972 37),(R u121 Z2939 121)⟩,⟨⟨Z492,Z3964,Z492,Z492⟩,(R (R Z1314 u28 28) u58 58),Z2257,Z3333⟩,⟨⟨Z684,(R (R Z4056 u91 91) u112 112),Z684,Z684⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u127 Z2424 127),Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,Z945,Z1869,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z331,Z3903,Z331,Z331⟩,(R u21 Z1145 21),Z2029,(R u57 Z3112 57)⟩,⟨⟨(R u11 Z516 11),Z3983,(R u11 Z516 11),(R u11 Z516 11)⟩,(R u21 Z1464 21),(R u37 Z2290 37),Z3417⟩,⟨⟨(R u11 Z743 11),Z4074,(R u11 Z743 11),(R u11 Z743 11)⟩,Z1724,(R u57 Z2490 57),Z3593⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3786,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1013 u28 28),(R u101 Z1894 101),Z2799⟩,⟨⟨Z404,Z3925,Z404,Z404⟩,(R Z1206 u56 56),(R u57 Z2083 57),Z3178⟩,⟨⟨(R u11 Z536 11),Z4020,(R u11 Z536 11),(R u11 Z536 11)⟩,Z1518,Z2341,Z3456⟩,⟨⟨Z792,Z4093,Z792,Z792⟩,Z1755,(R Z2592 u122 122),Z3635⟩⟩,⟨⟨⟨Z160,Z3825,Z160,Z160⟩,(R u21 Z1052 21),(R u101 Z1932 101),(R u120 Z2892 120)⟩,⟨⟨Z471,(R Z3945 u91 91),Z471,Z471⟩,(R u57 Z1245 57),(R Z2166 u122 122),(R u64 Z3280 64)⟩,⟨⟨Z619,Z4038,Z619,Z619⟩,(R u127 Z1583 127),(R Z2377 u112 112),Z3508⟩,⟨⟨Z820,Z4116,Z820,Z820⟩,Z1791,Z2649,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z924,Z4143,Z924,Z924⟩,(R Z1842 u44 44),Z2688⟩,⟨⟨Z261,Z3876,Z261,Z261⟩,(R u85 Z1109 85),(R u101 Z1987 101),(R u121 Z2943 121)⟩,⟨⟨Z498,Z3968,Z498,Z498⟩,(R (R Z1338 u92 92) u122 122),Z2264,Z3341⟩,⟨⟨Z690,(R Z4060 u91 91),Z690,Z690⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u127 Z2428 127),Z3560⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,Z962,(R u37 Z1875 37),Z2770⟩,⟨⟨(R Z349 u69 69),Z3908,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1159 85),(R u120 Z2043 120),(R u121 Z3137 121)⟩,⟨⟨(R u11 Z520 11),Z3993,(R u11 Z520 11),(R u11 Z520 11)⟩,(R u85 Z1487 85),(R u101 Z2304 101),Z3425⟩,⟨⟨(R Z773 u75 75),Z4080,(R Z773 u75 75),(R Z773 u75 75)⟩,Z1729,Z2541,Z3603⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3792,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1031,(R u101 Z1901 101),(R (R Z2830 u56 56) u63 63)⟩,⟨⟨(R u11 (R u1 Z420 1) 11),Z3929,(R u11 (R u1 Z420 1) 11),(R u11 (R u1 Z420 1) 11)⟩,(R u120 Z1217 120),(R u121 Z2100 121),(R (R (R Z3207 u94 94) u122 122) u128 128)⟩,⟨⟨(R u11 Z567 11),Z4024,(R u11 Z567 11),(R u11 Z567 11)⟩,Z1525,Z2346,Z3470⟩,⟨⟨Z796,Z4099,Z796,Z796⟩,Z1762,(R Z2615 u59 59),Z3642⟩⟩,⟨⟨⟨Z173,Z3841,Z173,Z173⟩,(R u85 Z1064 85),(R u101 Z1936 101),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨Z475,Z3949,Z475,Z475⟩,Z1256,Z2170,Z3317⟩,⟨⟨(R Z640 u5 5),Z4042,(R Z640 u5 5),(R Z640 u5 5)⟩,(R u127 Z1595 127),Z2382,Z3514⟩,⟨⟨(R u21 (R u1 Z847 1) 21),Z4121,(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,Z1799,Z2656,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3747,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z929,Z4149,Z929,Z929⟩,Z1854,(R u120 Z2692 120)⟩,⟨⟨(R Z272 u5 5),Z3889,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1131 21),(R u101 Z1998 101),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨Z502,(R Z3972 u112 112),Z502,Z502⟩,(R u11 Z1355 11),(R Z2271 u112 112),Z3375⟩,⟨⟨Z697,Z4066,Z697,Z697⟩,(R u37 (R u1 Z1677 1) 37),Z2439,Z3569⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3774,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z984 u81 81) u91 91),(R u37 Z1880 37),(R u120 Z2790 120)⟩,⟨⟨Z370,Z3915,Z370,Z370⟩,(R u85 Z1171 85),(R u120 Z2056 120),Z3158⟩,⟨⟨(R u11 Z525 11),Z4001,(R u11 Z525 11),(R u11 Z525 11)⟩,Z1506,Z2325,Z3434⟩,⟨⟨Z779,Z4084,Z779,Z779⟩,Z1735,(R Z2562 u58 58),Z3610⟩⟩,⟨⟨⟨Z147,Z3814,Z147,Z147⟩,(R Z1039 u92 92),(R u37 Z1907 37),(R u127 (R u120 Z2840 120) 127)⟩,⟨⟨(R Z455 u75 75),Z3933,(R Z455 u75 75),(R Z455 u75 75)⟩,Z1222,Z2124,(R u127 Z3257 127)⟩,⟨⟨Z604,Z4028,Z604,Z604⟩,Z1558,Z2354,Z3493⟩,⟨⟨Z804,(R Z4105 u112 112),Z804,Z804⟩,Z1771,(R Z2619 u59 59),Z3652⟩⟩,⟨⟨⟨Z177,Z3860,Z177,Z177⟩,(R u21 Z1078 21),Z1957,(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z479,Z3953,Z479,Z479⟩,(R (R Z1282 u81 81) u91 91),(R Z2217 u123 123),Z3322⟩,⟨⟨Z647,Z4047,Z647,Z647⟩,(R u64 Z1610 64),Z2389,Z3521⟩,⟨⟨Z896,Z4126,Z896,Z896⟩,Z1809,Z2663,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z936,Z4157,Z936,Z936⟩,Z1865,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z289,Z3897,Z289,Z289⟩,(R u21 Z1141 21),Z2016,(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z506,Z3976,Z506,Z506⟩,(R u21 Z1452 21),(R u37 Z2278 37),Z3386⟩,⟨⟨(R Z723 u94 94),(R Z4070 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,(R u101 (R u65 Z1703 65) 101),(R u64 Z2451 64),Z3577⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),Z3780,(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,Z992,(R u101 Z1889 101),(R u120 Z2794 120)⟩,⟨⟨Z377,Z3920,Z377,Z377⟩,Z1193,(R u57 Z2070 57),Z3168⟩,⟨⟨(R u11 Z531 11),Z4013,(R u11 Z531 11),(R u11 Z531 11)⟩,Z1512,Z2335,Z3441⟩,⟨⟨Z788,Z4088,Z788,Z788⟩,Z1751,Z2586,Z3619⟩⟩,⟨⟨⟨Z156,Z3820,Z156,Z156⟩,(R u21 Z1046 21),(R u37 Z1912 37),(R u120 Z2886 120)⟩,⟨⟨Z465,Z3938,Z465,Z465⟩,(R u120 Z1228 120),(R (R Z2141 u44 44) u58 58),(R (R u127 (R Z3262 u123 123) 127) u128 128)⟩,⟨⟨(R (R Z614 u75 75) u92 92),(R Z4034 u91 91),(R (R Z614 u75 75) u92 92),(R (R Z614 u75 75) u92 92)⟩,(R Z1575 u63 63),Z2372,Z3500⟩,⟨⟨Z809,Z4111,Z809,Z809⟩,Z1782,(R Z2644 u123 123),Z3660⟩⟩,⟨⟨⟨Z182,Z3864,Z182,Z182⟩,(R u21 Z1082 21),(R u37 Z1961 37),(R u57 Z2926 57)⟩,⟨⟨Z486,Z3958,Z486,Z486⟩,(R (R Z1310 u28 28) u58 58),(R (R Z2222 u75 75) u123 123),Z3326⟩,⟨⟨(R Z669 u69 69),(R Z4052 u91 91),(R Z669 u69 69),(R Z669 u69 69)⟩,(R u64 Z1626 64),(R Z2406 u63 63),Z3539⟩,⟨⟨Z901,(R Z4133 u112 112),Z901,Z901⟩,Z1814,Z2676,Z3715⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
