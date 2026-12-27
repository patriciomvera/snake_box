import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2755182 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871082516496) (lf 57349) (lf 57349)) (lf 55528894341157) (lf 106115624206496) (lf 16040927409)) (node (node (lf 9731940485) (lf 11275165736) (lf 9731940485) (lf 9731940485)) (lf 1433773) (lf 5436448837) (lf 1139548161054703804)) (node (node (lf 30238247673875) (lf 136354743648356) (lf 30238247673875) (lf 30238247673875)) (lf 1466419) (lf 14564384981) (lf 3408169)) (node (lf 14698373275) (lf 11658630518499585720364) (lf 1071984270166999206) (lf 3490133))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (lf 1026919682631049348) (lf 55531042086981) (lf 2007219)) (node (node (lf 927837191354310790) (lf 13087719478) (lf 927837191354310790) (lf 927837191354310790)) (lf 12684992677) (lf 6375989319) (lf 3252619)) (node (lf 87421443301523) (lf 33538661720085) (lf 6376087579) (lf 3309875)) (node (lf 52229017165847) (lf 12685058221) (lf 136904835916005) (lf 3318163))) (node (node (node (lf 4765048839) (lf 100066161770526) (lf 4765048839) (lf 4765048839)) (lf 127005338443943) (lf 56630687948871) (lf 16443547829)) (node (node (lf 14161191059) (lf 136352327729216) (lf 14161191059) (lf 14161191059)) (lf 91277957943850287122137102) (lf 14027432081) (lf 3195157)) (node (lf 6715326495144419672198) (lf 1396149973036711958) (lf 1704096) (lf 3326269)) (node (lf 35736342700049) (lf 11732412989545260630046) (lf 1925347) (lf 3506535))) (node (node (node (lf 22541666164741) (lf 14227767331) (lf 22541666164741) (lf 22541666164741)) (lf 10920940892388331913224) (lf 630851) (lf 16980598971)) (node (node (lf 99516071190675) (lf 117661971955796) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605713) (lf 972894631594852500) (lf 3359007)) (node (lf 119307280507017) (lf 94905178124558541550665754) (lf 9003074085041039229092) (lf 3457353)) (node (lf 1319057) (lf 12819226783) (lf 1957999) (lf 3408249)))) (node (node (node (node (lf 9518817198302440767492) (lf 100065222246416) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 88255274414894044026257412) (lf 581699) (lf 130857723298000)) (node (node (lf 13758472325) (lf 105565196386356) (lf 13758472325) (lf 13758472325)) (lf 128655344124076) (lf 7315497029) (lf 2048238)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 3959873587) (lf 14564384921) (lf 3522857)) (node (lf 12684845205) (lf 106115557187765) (lf 1908841) (lf 3473751))) (node (node (node (lf 13221568645) (lf 13087473688) (lf 13221568645) (lf 13221568645)) (lf 56628003282983) (lf 125907840311429) (lf 1859795)) (node (node (lf 6493974569610265067656) (lf 126456051843126) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 15906349229) (lf 6375989263) (lf 3326211)) (node (lf 100615985504407) (lf 1387141674136010772) (lf 137453652033690) (lf 3506485)) (node (lf 86440483642843358226989070) (lf 9298023808194401697964) (lf 136904835915945) (lf 3228003))) (node (node (node (lf 13355786375) (lf 116558836432926) (lf 13355786375) (lf 13355786375)) (lf 127005875364007) (lf 118211393151111) (lf 136905574121688)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819226791) (lf 14295916691) (lf 3211543)) (node (lf 7896026205551422750854) (lf 105015642742935) (lf 6913040483) (lf 3350935)) (node (lf 12953329823) (lf 106115691372719) (lf 68726792429613) (lf 3309933))) (node (node (node (lf 1677860873) (lf 1925155) (lf 1677860873) (lf 1677860873)) (lf 128104447385737) (lf 745551) (lf 2072701)) (node (node (lf 10268876933) (lf 15772319828) (lf 10268876933) (lf 10268876933)) (lf 97318524493969) (lf 1098997070629994644) (lf 3195173)) (node (lf 972865490711134356) (lf 12819325083) (lf 9003074085041038983332) (lf 3195211)) (node (lf 12953329817) (lf 4362592317) (lf 1958119) (lf 3506553)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (lf 125906229469349) (lf 1728707) (lf 129757943038128)) (node (node (lf 43432789811215) (lf 117659824472116) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 15906480325) (lf 16779165886)) (node (node (lf 30238650327059) (lf 16913358972) (lf 30238650327059) (lf 30238650327059)) (lf 12550840499) (lf 136903762026649) (lf 3260715)) (node (lf 87971266199692) (lf 139100906021045) (lf 8121032807) (lf 3178845))) (node (node (node (lf 13221666949) (lf 126454038577176) (lf 13221666949) (lf 13221666949)) (lf 56628540203047) (lf 1026932878448541828) (lf 16980582645)) (node (node (lf 1543675923) (lf 12885450816) (lf 1543675923) (lf 1543675923)) (lf 3288719399) (lf 1071971074416623758) (lf 3383707)) (node (lf 118209782161559) (lf 1098981675319574676) (lf 12839492372788973043788) (lf 3473719)) (node (lf 7010483411371519295630) (lf 35738356211759) (lf 16712016041) (lf 3391845))) (node (node (node (lf 13355901063) (lf 10604077086) (lf 13355901063) (lf 13355901063)) (lf 1035927981531652230) (lf 1035945575395639430) (lf 16712007896)) (node (node (lf 46732801122323) (lf 15435874371) (lf 46732801122323) (lf 46732801122323)) (lf 16040583343) (lf 8043744303020015894674) (lf 3408153)) (node (lf 18143619751945) (lf 104465886920854) (lf 1876069) (lf 3506497)) (node (lf 10805829785) (lf 12953575599) (lf 15906676941) (lf 3285391))) (node (node (node (lf 92919001325703) (lf 100066832859176) (lf 92919001325703) (lf 92919001325703)) (lf 1044928033423917192) (lf 1695949) (lf 68727731888189)) (node (node (lf 117108257235077) (lf 126458199326806) (lf 117108257235077) (lf 117108257235077)) (lf 106114751766697) (lf 188022797295638) (lf 3326245)) (node (lf 1269787) (lf 1548349) (lf 13208364209916567371814) (lf 3342667)) (node (lf 417827) (lf 4362575921) (lf 1958063) (lf 3277179)))) (node (node (node (node (lf 1409359877) (lf 138548129792016) (lf 1409359877) (lf 1409359877)) (lf 125905692565637) (lf 6778626117) (lf 203417839222834)) (node (node (lf 96216999387271) (lf 136351522422836) (lf 96216999387271) (lf 96216999387271)) (lf 11879686309) (lf 1695823) (lf 3162371)) (node (lf 47830836371463) (lf 1482805) (lf 6376104027) (lf 3522863)) (node (lf 103364831641740) (lf 139101174472885) (lf 66527500738601) (lf 3342685))) (node (node (node (lf 2617319431) (lf 138548666662936) (lf 2617319431) (lf 2617319431)) (lf 88859811120682653817520134) (lf 6912860231) (lf 16980549861)) (node (node (lf 3422740499) (lf 125357211287616) (lf 3422740499) (lf 3422740499)) (lf 3154436111) (lf 1513254010252525584) (lf 3358995)) (node (lf 100615985488007) (lf 1499191) (lf 14564335777) (lf 3522875)) (node (lf 1318945) (lf 34638307647519) (lf 876643) (lf 3359079))) (node (node (node (lf 1140924423) (lf 12080021539) (lf 1140924423) (lf 1140924423)) (lf 26940786647049) (lf 1477237857080344584) (lf 8255135803)) (node (node (lf 46732801122309) (lf 16643981379) (lf 46732801122309) (lf 46732801122309)) (lf 35737416622121) (lf 186923151433748) (lf 3244315)) (node (lf 1261025489527668744) (lf 8254890043) (lf 13134568226422340206628) (lf 3342663)) (node (lf 10805780625) (lf 12819325087) (lf 15906480301) (lf 3391859))) (node (node (node (lf 684626317392527492) (lf 116559507521576) (lf 684626317392527492) (lf 684626317392527492)) (lf 483373) (lf 1794255) (lf 68726792364093)) (node (node (lf 117110136283269) (lf 138552827412566) (lf 117110136283269) (lf 117110136283269)) (lf 11879686289) (lf 118761685926038) (lf 3260711)) (node (lf 10671579283) (lf 35738221977645) (lf 131407277777095) (lf 3342673)) (node (lf 55528357437477) (lf 869299194305052832) (lf 16040960233) (lf 3416479))))) (node (node (node (node (node (lf 155653) (lf 9663963152) (lf 155653) (lf 155653)) (lf 55528894275589) (lf 106115489988768) (lf 16040730801)) (node (node (lf 11611021453) (lf 136350717116456) (lf 11611021453) (lf 11611021453)) (lf 1532077) (lf 6241787981) (lf 139105000128700)) (node (node (lf 47830433718291) (lf 138553766936676) (lf 47830433718291) (lf 47830433718291)) (lf 3691421747) (lf 136903762043093) (lf 3424553)) (node (lf 981886983952621714) (lf 11658900736126696767532) (lf 1044962122311188646) (lf 3539285))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 55531042021381) (lf 2056419)) (node (node (lf 82209907356971112272592904) (lf 116560447045686) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 11611185293) (lf 7449731143) (lf 3260675)) (node (lf 100615582834835) (lf 1387141674136125476) (lf 12765696389844770185242) (lf 3375413)) (node (lf 52231030448159) (lf 139100905971885) (lf 128108608659625) (lf 3342687))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (lf 100616656707719) (lf 56630687883271) (lf 16443416757)) (node (node (lf 10403111059) (lf 138551351017536) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 1712273) (lf 3227925)) (node (lf 7895918115861830975622) (lf 1396146124410372118) (lf 14497218720) (lf 3211583)) (node (lf 1297071879269629968) (lf 106115691405495) (lf 2056427) (lf 3539303))) (node (node (node (lf 1677795333) (lf 14362001443) (lf 1677795333) (lf 1677795333)) (lf 92919941079177) (lf 745549) (lf 2056411)) (node (node (lf 117108257235091) (lf 125358553464916) (lf 117108257235091) (lf 117108257235091)) (lf 35737416572945) (lf 1098997070630109332) (lf 3522847)) (node (lf 119307817394325) (lf 12819341499) (lf 8707908163813707907236) (lf 3490121)) (node (lf 1581217) (lf 7084410014100092207262) (lf 61029808201775) (lf 3424633)))) (node (node (node (node (lf 1106053) (lf 105562780467216) (lf 1106053) (lf 1106053)) (lf 99517413531813) (lf 811075) (lf 130857723297968)) (node (node (lf 13758734477) (lf 12080144436) (lf 13758734477) (lf 13758734477)) (lf 1417261) (lf 7315628109) (lf 16779165886)) (node (node (lf 30238247673863) (lf 16643981419) (lf 30238247673863) (lf 30238247673863)) (lf 3691405331) (lf 136903762043033) (lf 3162411)) (node (lf 12684845197) (lf 12953559227) (lf 66527500755045) (lf 3490135))) (node (node (node (lf 11074117765) (lf 116558433779736) (lf 11074117765) (lf 11074117765)) (lf 30239321546759) (lf 125908377182341) (lf 1859763)) (node (node (lf 7674638256168252850316) (lf 12214689846) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906218125) (lf 14027448519) (lf 3350935)) (node (lf 118208171548823) (lf 103915996881045) (lf 68725718605909) (lf 3522869)) (node (lf 88521357615255) (lf 1564735) (lf 16712016101) (lf 3309923))) (node (node (node (lf 11208351879) (lf 117658348077086) (lf 11208351879) (lf 11208351879)) (lf 127005875298439) (lf 127008023044231) (lf 16712106216)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 11745419407) (lf 14698602707) (lf 3277079)) (node (lf 1253401) (lf 104465887019174) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 1319071) (lf 106115691372703) (lf 13429720636300764741676) (lf 3342701))) (node (node (node (lf 2751602697) (lf 16643981347) (lf 2751602697) (lf 2751602697)) (lf 792726454291169416) (lf 745539) (lf 8389615709)) (node (node (lf 12147957909) (lf 136353669906516) (lf 12147957909) (lf 12147957909)) (lf 11879702697) (lf 1761367) (lf 3227941)) (node (lf 972861642219094152) (lf 16845889723) (lf 1892455) (lf 3244363)) (node (lf 12953329809) (lf 35738356162593) (lf 16040911055) (lf 3539321)))) (node (node (node (node (lf 1597575) (lf 117657408552976) (lf 1597575) (lf 1597575)) (lf 125905424130181) (lf 1859779) (lf 1007715)) (node (node (lf 43433863667727) (lf 125356405981236) (lf 43433863667727) (lf 43433863667727)) (lf 4094009381) (lf 13758931085) (lf 8389599297)) (node (node (lf 47830836371475) (lf 138555109113976) (lf 47830836371475) (lf 47830836371475)) (lf 12148170899) (lf 16711884953) (lf 3309867)) (node (lf 103364831690900) (lf 16980091067) (lf 66527500754985) (lf 3244381))) (node (node (node (lf 13221798021) (lf 10201423896) (lf 13221798021) (lf 13221798021)) (lf 56628540137479) (lf 1026937276495052932) (lf 16712114405)) (node (node (lf 1812111379) (lf 13087801408) (lf 1812111379) (lf 1812111379)) (lf 4228259887) (lf 1712209) (lf 3178765)) (node (lf 100615985488019) (lf 1098977826827436180) (lf 52232909938719) (lf 3506487)) (node (lf 720663361889681550) (lf 35738356211743) (lf 1117020816129425576) (lf 3457381))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 1384489) (lf 4765294601) (lf 2056315)) (node (node (lf 29138736029701) (lf 15436636262) (lf 29138736029701) (lf 29138736029701)) (lf 16040452239) (lf 1744981) (lf 3473689)) (node (lf 1261025489527685140) (lf 855784546461073558) (lf 55531981545509) (lf 3522881)) (node (lf 106113677910161) (lf 12953575583) (lf 15906676909) (lf 3342703))) (node (node (node (lf 84122371432581) (lf 105564391079976) (lf 84122371432581) (lf 84122371432581)) (lf 1044931881915957384) (lf 1679555) (lf 8389501021)) (node (node (lf 117110136316053) (lf 14362173526) (lf 117110136316053) (lf 117110136316053)) (lf 97318390276241) (lf 188022327394326) (lf 3162407)) (node (lf 1270064574955216914) (lf 35738222026805) (lf 13208337187768711561254) (lf 3178833)) (node (lf 811043) (lf 4362477601) (lf 16040714415) (lf 3309947)))) (node (node (node (node (lf 4630585349) (lf 86871619387416) (lf 4630585349) (lf 4630585349)) (lf 125906229436549) (lf 6778691653) (lf 2056437)) (node (node (lf 96217938927759) (lf 138550545711156) (lf 96217938927759) (lf 96217938927759)) (lf 12685025453) (lf 5436465223) (lf 3187075)) (node (lf 47832447049751) (lf 33538661834789) (lf 8255152219) (lf 3211569)) (node (lf 1302559) (lf 12953559213) (lf 7047258153) (lf 3211615))) (node (node (node (lf 4764803079) (lf 10603487262) (lf 4764803079) (lf 4764803079)) (lf 88859811120685952352403462) (lf 6912925767) (lf 16980549845)) (node (node (lf 10109040946669330530323) (lf 126456722931776) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 7449468967) (lf 1712335) (lf 3391763)) (node (lf 118208171532423) (lf 30239992635415) (lf 1769680) (lf 3178813)) (node (lf 18144022437905) (lf 11732417495893935570974) (lf 1007723) (lf 3408231))) (node (node (node (lf 22541666164743) (lf 12214255651) (lf 22541666164743) (lf 22541666164743)) (lf 10920940892388331929636) (lf 1477237857751449608) (lf 13946297033705294348346)) (node (node (lf 10182836929063844724740) (lf 16644595832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (lf 26941189333009) (lf 186922681532436) (lf 3277083)) (node (lf 88520954929301) (lf 4228341787) (lf 13134550210374361710628) (lf 3375433)) (node (lf 12953329817) (lf 105015642808479) (lf 139104127590573) (lf 3539315))) (node (node (node (lf 756683911430455428) (lf 117659019165736) (lf 756683911430455428) (lf 756683911430455428)) (lf 483375) (lf 1925327) (lf 14020088513050138345532)) (node (node (lf 7822230218758660702340) (lf 126459138850916) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12953460905) (lf 972895731106496662) (lf 3309863)) (node (lf 12550660251) (lf 68723839311925) (lf 128108608413863) (lf 3375445)) (node (lf 29139809902597) (lf 106115624304816) (lf 16040960209) (lf 3383707))))) (node (node (node (node (node (lf 548869) (lf 92368640737296) (lf 548869) (lf 548869)) (lf 88253503491431971867082756) (lf 1597507) (lf 15906709713)) (node (node (lf 13758505101) (lf 138549740404776) (lf 13758505101) (lf 13758505101)) (lf 1925293) (lf 7315529805) (lf 139105000063164)) (node (node (lf 17044108140551) (lf 15435915366) (lf 17044108140551) (lf 17044108140551)) (lf 3959857203) (lf 119311441764505) (lf 3457321)) (node (lf 12684894363) (lf 11658900734477227950124) (lf 1071984270166769830) (lf 3359063))) (node (node (node (lf 10000343173) (lf 105563317338136) (lf 10000343173) (lf 10000343173)) (lf 30239724216359) (lf 97926681115943859833552900) (lf 2056403)) (node (node (lf 82209907429028706310520840) (lf 117659958689846) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 15906218149) (lf 5302181903) (lf 3293443)) (node (lf 118207768879251) (lf 1387141674136125460) (lf 14698569883) (lf 3391797)) (node (lf 52231030431771) (lf 16980091061) (lf 16712016103) (lf 3514795))) (node (node (node (lf 10134560903) (lf 10603749406) (lf 10134560903) (lf 10134560903)) (lf 127005875314855) (lf 98531217821735768159698950) (lf 2039929)) (node (node (lf 14161207443) (lf 14227767363) (lf 14161207443) (lf 14161207443)) (lf 12819243183) (lf 14430150867) (lf 3277077)) (node (lf 7896026205551489900690) (lf 1396149973036613654) (lf 14497218720) (lf 3277119)) (node (lf 1297071879269580816) (lf 106115691405471) (lf 1941613) (lf 3178861))) (node (node (node (lf 2751537157) (lf 15301640227) (lf 2751537157) (lf 2751537157)) (lf 128104447402149) (lf 876621) (lf 2056379)) (node (node (lf 12147925139) (lf 126458065109076) (lf 12147925139) (lf 12147925139)) (lf 11215841098488869093392) (lf 9002984002601856041108) (lf 3326241)) (node (lf 720660063086346376) (lf 12685107355) (lf 9003056068993060733092) (lf 3539273)) (node (lf 106113677861009) (lf 1581121) (lf 1648378493627318350) (lf 3449251)))) (node (node (node (node (lf 1204357) (lf 9664225296) (lf 1204357) (lf 1204357)) (lf 125905692598437) (lf 1614019) (lf 130857723101360)) (node (node (lf 918828891648401540) (lf 13087703092) (lf 918828891648401540) (lf 918828891648401540)) (lf 3288703013) (lf 14027432133) (lf 2048190)) (node (node (lf 47830433718279) (lf 16644923512) (lf 47830433718279) (lf 47830433718279)) (lf 92484965266054652776169490) (lf 16711885013) (lf 3195179)) (node (lf 12684796045) (lf 139101174472891) (lf 7047274597) (lf 3539287))) (node (node (node (lf 13221601413) (lf 117657945423896) (lf 13221601413) (lf 13221601413)) (lf 56628540153895) (lf 1026937276964839618) (lf 1728691)) (node (node (lf 7674638256168252850312) (lf 136351656640566) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8707709976289488437388) (lf 16040714439) (lf 3416479)) (node (lf 100615582834823) (lf 846776247694688404) (lf 68725718556749) (lf 3359031)) (node (lf 105014032031895) (lf 35738356244535) (lf 15638241449) (lf 3342691))) (node (node (node (lf 13355835527) (lf 125354929586206) (lf 13355835527) (lf 13355835527)) (lf 819750800968704134) (lf 963883583311200390) (lf 16712106200)) (node (node (lf 29138736029715) (lf 15301640259) (lf 29138736029715) (lf 29138736029715)) (lf 16040452263) (lf 14430134419) (lf 3293463)) (node (lf 18143619768341) (lf 104465887019158) (lf 15504023779) (lf 3408193)) (node (lf 88521357598865) (lf 12953575607) (lf 13429788191944845393964) (lf 3211631))) (node (node (node (lf 2751668233) (lf 16912449571) (lf 2751668233) (lf 2751668233)) (lf 1044931881915957412) (lf 876635) (lf 8389615677)) (node (node (lf 14295441557) (lf 138552693194836) (lf 14295441557) (lf 14295441557)) (lf 12953460911) (lf 52232641372183) (lf 3260709)) (node (lf 972865490711134344) (lf 16845856923) (lf 56631493189671) (lf 3260747)) (node (lf 303139) (lf 4362592289) (lf 16040911023) (lf 3187075)))) (node (node (node (node (lf 1597587) (lf 126453501706256) (lf 1597587) (lf 1597587)) (lf 99517413499013) (lf 1613893) (lf 1007667)) (node (node (lf 9961593105863934074886) (lf 126455917625396) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 7315234853) (lf 15906480269) (lf 25770819704)) (node (lf 47832446984211) (lf 12550856883) (lf 1117012018962530456) (lf 3326251)) (node (lf 103364831690892) (lf 106115557138605) (lf 7047274537) (lf 3277149))) (node (node (node (lf 7231862348606289805445) (lf 15771828248) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88858040197222780681601030) (lf 1630279) (lf 16712114389)) (node (node (lf 3422724115) (lf 116561118134336) (lf 3422724115) (lf 3422724115)) (lf 7449485359) (lf 5436465169) (lf 3326223)) (node (lf 118208171532435) (lf 9002857884217955877012) (lf 52232641437727) (lf 3522871)) (node (lf 855771900802187414) (lf 35738356146207) (lf 893035) (lf 3506533))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 22542605918217) (lf 1477237857751449668) (lf 8389615707)) (node (node (lf 46730922074117) (lf 1925187) (lf 46730922074117) (lf 46730922074117)) (lf 8781505959783715618958) (lf 51132995510293) (lf 3490073)) (node (lf 1261021641035644936) (lf 4228358203) (lf 59930162274341) (lf 3547567)) (node (lf 10805829777) (lf 105015911309471) (lf 16980484301) (lf 3482023))) (node (node (node (lf 92919001325701) (lf 11274838056) (lf 92919001325701) (lf 92919001325701)) (lf 1044931881915941000) (lf 1794253) (lf 8389500989)) (node (node (lf 12147925125) (lf 15772336214) (lf 12147925125) (lf 12147925125)) (lf 11879686313) (lf 119311441649815) (lf 3211559)) (node (lf 1270064576834289691) (lf 68723839311931) (lf 13208364209916567142438) (lf 3211601)) (node (lf 1351717) (lf 11806208975238779502624) (lf 16040911055) (lf 3342715)))) (node (node (node (node (lf 4630618117) (lf 10200834072) (lf 4630618117) (lf 4630618117)) (lf 810742502202318980) (lf 5704818693) (lf 2007267)) (node (node (lf 783713206245908614) (lf 105565330604086) (lf 783713206245908614) (lf 783713206245908614)) (lf 11879686285) (lf 6376005711) (lf 3195139)) (node (lf 47832446984199) (lf 33538661834773) (lf 6241869851) (lf 3162419)) (node (lf 18144022454295) (lf 139101174472877) (lf 8121032745) (lf 3277151))) (node (node (node (lf 2617434119) (lf 92369580261406) (lf 2617434119) (lf 2617434119)) (lf 100617059377319) (lf 5839052807) (lf 16980549813)) (node (node (lf 10134659219) (lf 12885778496) (lf 10134659219) (lf 10134659219)) (lf 4228243471) (lf 1712333) (lf 3490067)) (node (lf 118209782210711) (lf 34638307581975) (lf 14497218720) (lf 3244349)) (node (lf 35736342749209) (lf 11732417495893935505438) (lf 1941739) (lf 3424615))) (node (node (node (lf 1677795335) (lf 12885426211) (lf 1677795335) (lf 1677795335)) (lf 10920940888539839889416) (lf 1477237857751433224) (lf 2072827)) (node (node (lf 10182981044251920580612) (lf 16912449603) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 35737416605737) (lf 1531274456545656852) (lf 3293467)) (node (lf 119307280507029) (lf 8254906427) (lf 13134568226422339960868) (lf 3408201)) (node (lf 1319065) (lf 12819292335) (lf 130307497500845) (lf 3252619))) (node (node (node (lf 756688309476966532) (lf 125355600674856) (lf 756688309476966532) (lf 756688309476966532)) (lf 876603) (lf 1794243) (lf 139105067180221)) (node (node (lf 1237015) (lf 15301697636) (lf 1237015) (lf 1237015)) (lf 11879653521) (lf 118761685827734) (lf 3326247)) (node (lf 14698143899) (lf 68723839311917) (lf 131407143297191) (lf 3391829)) (node (lf 55528894308389) (lf 106115624304800) (lf 16040960177) (lf 3342721))))) (node (node (node (node (node (lf 155655) (lf 98965710602256) (lf 155655) (lf 155655)) (lf 88255274378863047984037892) (lf 565315) (lf 15906709681)) (node (node (lf 11610988677) (lf 100067638165556) (lf 11610988677) (lf 11610988677)) (lf 1532079) (lf 6241755205) (lf 139104597409980)) (node (node (lf 30238650343447) (lf 136354877866086) (lf 30238650343447) (lf 30238650343447)) (lf 3557187603) (lf 16711885015) (lf 3506473)) (node (lf 10403094669) (lf 11658900736126696718380) (lf 1071983720075411622) (lf 3408215))) (node (node (node (lf 11074084997) (lf 10201096216) (lf 11074084997) (lf 11074084997)) (lf 25841275035655) (lf 125908377247941) (lf 2056371)) (node (node (lf 82209907429036952849072136) (lf 125356540198966) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12684992653) (lf 7449862223) (lf 3318163)) (node (lf 87421443301511) (lf 1387137825643986964) (lf 16846119067) (lf 3473717)) (node (lf 52231030431767) (lf 16980091053) (lf 15638257833) (lf 3162467))) (node (node (node (lf 11208302727) (lf 13087522846) (lf 11208302727) (lf 11208302727)) (lf 127004935774343) (lf 127008023109831) (lf 25233924200)) (node (node (lf 14161240211) (lf 14228676692) (lf 14161240211) (lf 14161240211)) (lf 16040468655) (lf 14698586323) (lf 3293461)) (node (lf 7896026205551489900678) (lf 11437260579116744491030) (lf 1859683) (lf 3326271)) (node (lf 10805829785) (lf 12953575611) (lf 68726792429645) (lf 3244397))) (node (node (node (lf 22541666230281) (lf 15435874339) (lf 22541666230281) (lf 22541666230281)) (lf 128104447402121) (lf 647235) (lf 16846119099)) (node (node (lf 117110136283283) (lf 14227955796) (lf 117110136283283) (lf 117110136283283)) (lf 106114751783081) (lf 1098995421161226388) (lf 3178789)) (node (lf 7969714099905612644488) (lf 16845873339) (lf 9003074083391570215076) (lf 3162443)) (node (lf 10805780625) (lf 35738356260897) (lf 1648378493627121710) (lf 3473785)))) (node (node (node (node (lf 1597573) (lf 13087408144) (lf 1597573) (lf 1597573)) (lf 99517145063557) (lf 1630403) (lf 130857454665904)) (node (node (lf 1171471) (lf 116560312827956) (lf 1171471) (lf 1171471)) (lf 4094042157) (lf 15906513101) (lf 1949886)) (node (node (lf 47832447000599) (lf 16912449643) (lf 47832447000599) (lf 47832447000599)) (lf 12282405043) (lf 14564368537) (lf 3244331)) (node (lf 846764701211852940) (lf 12685107381) (lf 57731273498665) (lf 3359067))) (node (node (node (lf 11074183301) (lf 125354526933016) (lf 11074183301) (lf 11074183301)) (lf 56627600613383) (lf 954875284410613892) (lf 1126034062429536434)) (node (node (lf 7674638256168252833928) (lf 138550679928886) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1433647) (lf 16040714383) (lf 3547567)) (node (lf 118207768879239) (lf 1098981675319574692) (lf 1567320846287716428) (lf 3408183)) (node (lf 105014031999119) (lf 35738356244511) (lf 136904835899561) (lf 3375461))) (node (node (node (lf 11208417415) (lf 126454441230366) (lf 11208417415) (lf 11208417415)) (lf 1035923583082487942) (lf 1035941177349128326) (lf 136905574121688)) (node (node (lf 46730922074131) (lf 15302418532) (lf 46730922074131) (lf 46730922074131)) (lf 12819226767) (lf 14698569875) (lf 3375385)) (node (lf 13745439023113) (lf 100617260679318) (lf 1053968771944571074) (lf 3440961)) (node (lf 106113677910169) (lf 106115691307167) (lf 16980484325) (lf 3244399))) (node (node (node (lf 84122371432583) (lf 98967321215016) (lf 84122371432583) (lf 84122371432583)) (lf 8560081976655523119240) (lf 12175328519692063703106) (lf 68727732019293)) (node (node (lf 99516071190661) (lf 125358687682646) (lf 99516071190661) (lf 99516071190661)) (lf 11879702673) (lf 188022797295686) (lf 3309861)) (node (lf 972865490711117960) (lf 9224227824150620029082) (lf 13208364209916567371846) (lf 3293515)) (node (lf 319523) (lf 35738221944865) (lf 1958095) (lf 3219847)))) (node (node (node (node (lf 106662426886276) (lf 136349106503696) (lf 106662426886276) (lf 106662426886276)) (lf 125906229502117) (lf 5704884293) (lf 811059)) (node (node (lf 87420906365063) (lf 12080472116) (lf 87420906365063) (lf 87420906365063)) (lf 7315365933) (lf 1062963875027648652) (lf 25770819648)) (node (lf 30238650327047) (lf 12282388627) (lf 1794139) (lf 3440943)) (node (lf 103364428988556) (lf 12953559221) (lf 8121032805) (lf 3293533))) (node (node (node (lf 1543577607) (lf 136349643374616) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 5839118407) (lf 16712114357)) (node (node (lf 1812127763) (lf 117660629778496) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 5436448785) (lf 3522833)) (node (lf 118209782145171) (lf 1098981675319459988) (lf 1576312102422429726) (lf 3359035)) (node (lf 855771900802154638) (lf 34638576148511) (lf 909419) (lf 3539301))) (node (node (node (lf 13745036271623) (lf 11274616867) (lf 13745036271623) (lf 13745036271623)) (lf 57727112241189) (lf 1477224662940811272) (lf 8389615675)) (node (node (lf 46732801155093) (lf 1597547) (lf 46732801155093) (lf 46732801155093)) (lf 1450033) (lf 186923151433796) (lf 3522841)) (node (lf 1261025489527685128) (lf 4094124083) (lf 13134568226422340206660) (lf 3342661)) (node (lf 12953329823) (lf 12819325111) (lf 16980484269) (lf 3359091))) (node (node (node (lf 92919001391241) (lf 13087604776) (lf 92919001391241) (lf 92919001391241)) (lf 385069) (lf 1695939) (lf 8389369917)) (node (node (lf 14295670933) (lf 136353804124246) (lf 14295670933) (lf 14295670933)) (lf 12953460909) (lf 118761685926086) (lf 3227943)) (node (lf 1270064576834265106) (lf 68723570860085) (lf 13208364209366475784230) (lf 3293521)) (node (lf 29140078370853) (lf 106115691421857) (lf 16040911023) (lf 3391869)))) (node (node (node (node (lf 2483200005) (lf 92369177608216) (lf 2483200005) (lf 2483200005)) (lf 1026915284316102788) (lf 6778560517) (lf 2007251)) (node (node (lf 927837190414786694) (lf 12214362166) (lf 927837190414786694) (lf 927837190414786694)) (lf 15906250925) (lf 7449747535) (lf 3227907)) (node (lf 84022336846697872777953286) (lf 29140480991253) (lf 8255168603) (lf 3277107)) (node (lf 34636831121435) (lf 16980123837) (lf 15638257893) (lf 3293535))) (node (node (node (lf 4764917767) (lf 98966650126366) (lf 4764917767) (lf 4764917767)) (lf 96218610196615) (lf 6912794631) (lf 16443547861)) (node (node (lf 10403094675) (lf 15772155968) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 14027432081) (lf 3178773)) (node (lf 118209782145159) (lf 1396149973036711974) (lf 1769632) (lf 3277117)) (node (lf 35736342749201) (lf 11732417495893667069982) (lf 1958123) (lf 3457383))) (node (node (node (lf 2751537159) (lf 1597475) (lf 2751537159) (lf 2751537159)) (lf 10920940892388331929608) (lf 647245) (lf 16980599003)) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (lf 26941055115281) (lf 1098997070630109380) (lf 3326235)) (node (lf 88520954929289) (lf 3959840795) (lf 9003074085041039229124) (lf 3424585)) (node (lf 12953329809) (lf 12819292319) (lf 9298226494919463764140) (lf 3375481))) (node (node (node (lf 1207006484530044932) (lf 126455112319016) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 139105000128748)) (node (node (lf 17044108140563) (lf 15772450916) (lf 17044108140563) (lf 17044108140563)) (lf 12953460881) (lf 118211594469526) (lf 3375401)) (node (lf 14698111123) (lf 68723570810925) (lf 1071984270166999238) (lf 3473749)) (node (lf 55528088969221) (lf 869299194305052832) (lf 16040927441) (lf 83572547584016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13ba32dc5bb0cb5 0x188419b49158876 0x8541d0832d865a 0xc3c1a6491781ea) (w 0x3d4107832c9233 0xa84151818e9237 0xf1c1e88288923b 0x1ec63fc87b0923f)) (q (w 0x1a16343861b0d09 0xc0c343c0d70649 0x248e1cb83309243 0x1d6c492c7fb0f09) (w 0x24a63fd872c924f 0x54c1a0892b8d9e 0x1fda496c0d70606 0xb341a947f78ff2))) (q (q (w 0xe9c14483dd0d16 0x15a2497c6850726 0x27a2b1c5630c3a 0x18ac2c0456985a6) (w 0x24ce08781529263 0x10c249ac6250d11 0x137c27185cf0062 0x131c31d865f0cfe)) (q (w 0x6641b28182926f 0x249436749398322 0x55c49ec4f11277 0x187c270493f80d2) (w 0x189427144e189d2 0xd02274c63b0cfe 0x250e08d89418606 0x18ec4a2c65d0cfd)))) (q (q (q (w 0x252608d84f2928f 0x224a37cc7d10df1 0x244a4a5c89b0b9e 0x21524a6c6370c7a) (w 0x5b24a7c8c303ae 0xf3c144495183a2 0x15242b743c5878a 0x254e32e8682879f)) (q (w 0x1dea4aac0f309c5 0x1da24abc7850ff6 0x143c43c49598fde 0x257631e895292b7) (w 0x255c26d495f8732 0x1ac43eb861892c3 0x19741d186828faf 0x25961f0828892c7))) (q (q (w 0x1a324b3c4c509f1 0x1f543c4496987a6 0x24a4391496b8f7e 0xd424b7c33f12db) (w 0xf7c1a6497187be 0x25d62c4857092e7 0x157a4bbc7f90ef9 0x25cc44e49798b9e)) (q (w 0x25f6318864c92f7 0x25524bfc65d0d01 0x1b2408f49558c86 0x260610582888d93) (w 0xcfa4c1c2f10511 0x100a15cc2bd0572 0x71c0d942bd85f6 0x261e396833e930b))))) (q (q (q (q (w 0x226a4c4c303064d 0x1a124c5c6370c62 0x1a9c366498d8b9e 0x1c4c3d0876e8d4f) (w 0x2262366c27f08de 0xd3a4c7c63d0c62 0x82c19649918486 0x26562f8860a9327)) (q (w 0x73e0e783d30801 0x1c5613f86ab0e29 0x1f824b7c96f1311 0x25ba4cbc7250ff2) (w 0x90c1a8496f8606 0x266e1e981b69333 0x1a0a4cec6170ab5 0x223a4cfc3a50c7a))) (q (q (w 0xa224d0c0eb01da 0x1fe439249a38532 0x236e46d8016934b 0x1ca24d3c5d50d09) (w 0xc9c4d4c7810f4a 0x1f543bf49ab89b6 0x156c26d89ad8f66 0x26c632e899e935f)) (q (w 0xa224d9c3a50661 0x1e943c049b587ae 0x26de0f488888f03 0x1a124dcc1e9116d) (w 0x1f943f149bb8b8a 0x26f64bb87e08fc7 0x74429f49bf89b6 0x270e14f82889383)))) (q (q (q (w 0x1ebc4e2c7fb0f71 0x272632f8528938f 0x9fa4e5c0bf0361 0x5f40d947138e26) (w 0x273e310867e939b 0x5fc294492f925e 0x1ee42b749d1899e 0xbec20049d38d62)) (q (w 0x266e0eb899a93ab 0x5a4ebc61b0d19 0x18f44d94847908e 0xe7c20149b3861e) (w 0x1fe438049d983b6 0x3a40b749db8e4a 0x1c0c3f2874e93bb 0x199e333862e8e07))) (q (q (w 0x256623789590f99 0x1a223afc7e50ebd 0x1ac3ff49df8cba 0x278e3ee869e93c3) (w 0xa224f2c0090e1e 0x1daa4f3c3910746 0x278e237800913c6 0xc8a4c0c9810665)) (q (w 0xc3c19949e98606 0x27b631a864a93d7 0x27be3be87f90eb9 0x5f429449f188aa) (w 0x27d61b8833093e7 0xa224fbc303067d 0x156a4fcc393074e 0x1aac35449fb83fa)))))) (q (q (q (q (q (w 0x1ab43be84d68d53 0xf5415082888d57 0xc3c48c83330662 0x27fe3d2878a93fb) (w 0x3944d94a018e66 0x28160fe825a9407 0x26ca503c3150511 0x197c3174a0981ea)) (q (w 0x28361e183fc9417 0x22e2507c6310c95 0xdc41ff4a118836 0x12ac2ec847e9427) (w 0x2856207860f0c16 0x285e307829f0c11 0x192c50cc61b0d11 0x182450b85de9437))) (q (q (w 0x287e3328288943b 0x183a510ca010685 0xb5c3074a238956 0x1d8e3d28762944b) (w 0x1c1e12f845b0e0e 0x135a36bc6af0dad 0x18dc3254a278836 0x1a8434f80089453)) (q (w 0x1a8635889868d3f 0x192a4c3c6330abd 0xb0c1fd4a2b8c66 0x12cc3044a2d8592) (w 0x183c24785de945f 0x166c22c4a318c16 0x28d60bd81b49467 0x28ca333c4cb0ccd)))) (q (q (q (w 0x106c4494a3380da 0x28e620d88a6946f 0x1c2251dc30f065d 0x1abc39a47098d5e) (w 0x28f612082888e6b 0x1caa51fc0d71311 0x1e0c51f86af8d5e 0x27964f2827e8e57)) (q (w 0x9fa520c2171475 0x185c19f470f8e1e 0x291603684589487 0xa223b5c76b08dd) (w 0xe3c1444a478712 0x292e45f8a498742 0x170c31383671301 0x293633189f29303))) (q (q (w 0x1b42527c5cf0ac1 0x1d72392c7250ff2 0x1ec43804a518f62 0x2956017833094a7) (w 0xc9a52bc2a10661 0x1f543b04a5981ae 0x136a52dc6d30ec3 0xc0419a4a5d93de)) (q (w 0x1b4034880494bf 0x298e2ed856094c3 0x1b42495c92b02ad 0x1a640044a6592ee) (w 0x7f448146998d36 0x136234dc6331316 0x1c8a356c6ad0efa 0x1f543824a67924a))))) (q (q (q (q (w 0x13ca534c6d30e0b 0x43c4998a6b9276 0x288651084f294db 0x2962537c10f0606) (w 0x170c50f4a718d5e 0x13645328152943f 0x29d653284d894e7 0x29de0f681f114b1)) (q (w 0x55a53cc0671025 0x32c0a94a7b8216 0x29fe1d9834494fb 0x2102540c65d0d15) (w 0x1c941934a838212 0x2a1e2158564950b 0x972544c0d302b1 0xd0a545c1fd0b36))) (q (q (w 0x55a358c6b10e5a 0xf64348472d94b6 0x2a363fd875a94b7 0x1362547c7fb0dfd) (w 0xb2c0544a918196 0x2a563328a5a9527 0x13ca54bc2cb013d 0x193a1a3c3471402)) (q (w 0xe54523464f8c6e 0x2a662898650948f 0x286a54dc96d0649 0x13822bdc57d0af6) (w 0x1314272457d882a 0x2a763fd87ae9437 0x2a7e19386170ab1 0x2a86307848f0c15)))) (q (q (q (w 0x97a551c2cb0141 0x14343264aa580da 0x2aa62d5864a954f 0xcba555c5070c99) (w 0xa7c34086270532 0x2abe1768400955b 0x192a558c635154d 0x2c0a14ab38b4a)) (q (w 0x1d7422e4ab5801a 0x27be4f7845c956f 0x28ea55cc6371555 0x13da52ac30f14aa) (w 0x4dc46d4abb8996 0x100c14c832c957b 0x2b061e6868c957f 0x2b0e278895709b1))) (q (q (w 0x24461cc8911148d 0xe2e1c5839b0511 0x662562c2f70511 0x78c2018ac7853a) (w 0x2b2e17b84029593 0x210a566ca1109b5 0x25ac279497b92f6 0x3f4084897a959f)) (q (w 0xc4410f832e92f7 0x78c2014ad18506 0x2b563fc87ba95a7 0x2b5e0288053069d) (w 0x194256cca5108b1 0x249c22c4adb8b4a 0x2b7e2a6858095bb 0x5b2570c2c9049d))))))) (q (q (q (q (q (q (w 0x2b5c5704ae3808e 0x4c427d834f069a 0x13644ab84f289f7 0x9c1994ae18876) (w 0x15ca572c0ef02de 0x1e2c30b87a50f82 0x100c1e4838a8f17 0xe2c5064ae78802)) (q (w 0x2b9c17b82ed0512 0x2b9e1768a46941b 0xd1e279878b068d 0x155a3c5c3951595) (w 0x17143404acb935a 0x1efe3ea87be95d3 0x136a3becad50ef9 0x12ec2a14ad5946e))) (q (q (w 0x2a3e54787b895d7 0xd34161812d049d 0x10d42c34aed8696 0x2bc62f0868895df) (w 0x2bce11180fd069d 0x135c57ac6730ab9 0x1eca57bc77b0f5e 0x144c56d47b38faa)) (q (w 0x2be616184008fab 0xcc257dc09b05a9 0x32c57ec6830c4e 0x2ba42ae4aff89b6) (w 0xcdc19881f50c4e 0xf0c1e48ac495d3 0x160a562c3fd0806 0xd2a580c223086a)))) (q (q (q (w 0x24943ef4b038492 0x2c1e0bd836e960b 0x259a584c3cd0695 0x9c19649678a02) (w 0x5ec0c94b0b804a 0xd24027824c961b 0x173c3404b0f8592 0x2c4e284816c9623)) (q (w 0x13cc2ad8a9d0f09 0x1e162a4843b0836 0x160a4d1c2c51345 0xc444d14a9d8092) (w 0xcde2018331066e 0x2aba58ac0290ac9 0x18ac1974aaf923e 0x17a42c34b178c3a))) (q (q (w 0x17a43444b198a9a 0x187431583329637 0x123e2478544963b 0x159a354c6a90011) (w 0x1ac22e4b1f853e 0x10041e48a469643 0x10ec1a34b238806 0x2c9e21d8574964b)) (q (w 0x93a594c09b036d 0x1a2c1a585f10bd2 0x26d61ee89b49657 0x2cb6320821b0665) (w 0xd2a597c5e10d15 0xf743458b31859a 0xb241a74b338cba 0xa2459ac30f1232))))) (q (q (q (q (w 0x15242b84b378cc2 0x295e52b83329673 0x1d4a59dc3670c5d 0x26d448c47538eaa) (w 0x2cfe0158198967b 0x10ec5a0c5490ae5 0x2d161e689189687 0x2d1e1878b3313cd)) (q (w 0x19325a4ca1f0d15 0x12c0544b4b8c6e 0x3043174b4d808e 0x51c0088144969f) (w 0x75c1e28400828b 0x1ee45468458828f 0x2a36027834a8f73 0x287a3dec7e50f79))) (q (q (w 0xe3414447e5858e 0x15342bf4b51873a 0x2d561768b5096a7 0xd42272c02909c9) (w 0x1d543714b578796 0x1a342f88a1e8dc7 0xeac3464b598d1e 0x1854329834116b7)) (q (w 0xc3c094897296bb 0x25964b28b5896bf 0x22ba5b0c5e9152a 0x2b125b1c8550236) (w 0x159a562cb2315ce 0x2c8e33f8ae78c46 0x287c14483d90d19 0x189c2de868096cb)))) (q (q (q (w 0xe641fe8331066e 0x2d9e20d8902866f 0x2da601582a3043d 0x2a8a2b4c4af0ad1) (w 0x12c54b4aa38096 0x113e207844e952f 0x11322a7c4130a9d 0x1034216444d881e)) (q (w 0x134620884d0885b 0x10c2217c40d085d 0x10342194431881a 0x114620784508867) (w 0x28ea2efc5bd0bbd 0x18c434d4b6b8c6e 0x27ae31b89ea8d37 0x1732491c0eb1245))) (q (q (w 0x16d42e545cd8b6a 0x8e60f782388b97 0x8ea11ac1ef0469 0x7bc11b423b83de) (w 0xc360f8830c846f 0x1112212c4070849 0x7b410244458812 0x179e2db85e6840b)) (q (w 0x152a2f2c5b70bc9 0x7b4103454b8b72 0x8260f68208840f 0x298a4b1c63d12c5) (w 0x18fc5434a638c72 0x2d0e2c68b42950f 0x2c8a5b6c11b14fd 0xe8c5564b238c72)))))) (q (q (q (q (q (w 0xa161428a14955b 0x25ea4c0c61b1301 0x11f449b497b821e 0x27f659a89fc926f) (w 0x2bfa497c65d125d 0x18f45744a158c7a 0x1a96352800895d3 0x2234ec69d0011)) (q (w 0x1ae405d40098d46 0x1ae635d80ba8d47 0x9fa05dc6bd0175 0x1c3413f46bb8e16) (w 0x9fe388827e8d7b 0xb02385c7170581 0x1c7c18642c18e32 0x1c46390830c8e1b))) (q (q (w 0xd82186c71d0619 0x1ce41b047178e6e 0x1c663b3846e86c3 0x11ba38ec76908dd) (w 0x1dbc237471f8eda 0x11be3b8846e8e43 0x152a291c78f0a45 0x1eb42a547378f52)) (q (w 0x1d9e3d5854a8e73 0x18622a5c7a70a95 0x1f6c30c47698fb2 0x1db63f8865a8c33) (w 0x196a3b7c7f50cb5 0x1fec370465b8fe6 0x1a8e3fd86a28dc3 0x148a38bc7fb0e2d)))) (q (q (q (w 0x1fe435c45238ff6 0x1da63fc87688d73 0x2ea36ac7a50da9 0x1d5435b40bb8f4a) (w 0xb063aa82c08d6f 0x1bca1b0c75506c1 0x1fb435d46f38fda 0xc363f6830c8d77)) (q (w 0x152a38cc7ed0e31 0x1fbc360454b8fda 0x1ba63f786e88d83 0x1af234ec7ef0d39) (w 0x1fbc38e46bd8fde 0x1b0e3ee86c28e3b 0x1bda375c7dd0dd5 0x1f7439b46f78fba))) (q (q (w 0x1bb63e886ec8e6f 0x9fa004c7d10011 0x1f4438f427f8fa2 0x1b1e3d086c68e3f) (w 0x1dda36ec7a10db9 0x1e843cb47558f42 0x1dde3d0879e8ee3 0x1c82352c7a10d49)) (q (w 0x1d243a347218f42 0x1ad63a486b48e8f 0x1b7a378c7490de1 0x1d2437e46df8e92) (w 0x1d063a487408dfb 0x5a372c7490dc9 0x104400b447788ee 0x103620680168823))))) (q (q (q (q (w 0x5a3a4c85f002d 0x101400b478f91ae 0x103e2078016880b 0x5a209c413002d) (w 0x11f400b447388e6 0x1e5e43b801688fb 0x5a3cfc8cf002d 0x22cc00b47a1918e)) (q (w 0x1e9e46f80168f4b 0x5a3d4c8cb002d 0x234c00b47ab9142 0x1f4641480168f5b) (w 0x5a3ecc88d002d 0x5423f4017901e 0x3e007847e802b 0x2952009c01308fd))) (q (q (w 0x7cc39c447f8c6e 0x1d9e0f987668e73 0x1cda2a5c1f30a95 0x18f4556473783e6) (w 0x1f7623a89368fb7 0x1e123f6c39b1591 0x185c19347858b1a 0x1fc60fe8a9e8fdf)) (q (w 0x17bc009800f0821 0x1e923f9c4c9126a 0x15723fac12d0246 0x267419147f983fa) (w 0x17543f947fb83fa 0x138c27484c70b7a 0xc144f247f38c76 0xc940fd880f860e)))) (q (q (q (w 0x1ec43fd48298652 0x5446d47fb934a 0x217e486800f0026 0x103243bc7b10ab1) (w 0x236a446c12d0246 0xd02450c12d0246 0x160a459c3b30236 0x1cd41a048c7848a)) (q (w 0x174425e86089197 0x233e15486828c13 0xcca469c9970649 0xd3246bc2110626) (w 0x26fc32348df936a 0xa4424486cc921b 0x24de2ac855b0b6a 0x182a4cbc43b1129))) (q (q (w 0xf8a4cec5a70bd2 0x19744ef868d05a2 0x14d42998720937f 0xc3c107833294ab) (w 0x2ab62cb88e2953f 0x1032564c4bb0a75 0x165c4494aff8992 0x2dc62cb890296df)) (q (w 0x9c41a583d71345 0x17a42d3893104e6 0x2a6c4a14b73848a 0x1f625bac3b30606) (w 0x287a5bbc12d0246 0x1a2c2c085d30482 0x16b42a685e9133a 0x17a4122858096f3)))))))) (q (q (q (q (q (q (q (w 0x2df62d6854d16f7 0x1a34347829b0fc9 0x1f961e9840107fa 0x2d445aa83d10801) (w 0x2dfe20a84e696ab 0xcba5aacb5507f9 0x2b465688311005e 0xff43ed82c50512)) (q (w 0x66219bc3370806 0x13723edc32d16d2 0x136a26ec15914ca 0x140c3264b8192ee) (w 0x8bc4f24b838c6a 0x19743464b858452 0xe6431e8336970f 0xbc152821e866f))) (q (q (w 0x1a0c313832f0662 0x2b44198402f8d0a 0x40434f43998622 0x2de05b817295a3) (w 0x2c1a0b9c22d1671 0x7b412d4b898622 0x132c4f94b8b83de 0x20225c7c65f171b)) (q (w 0xc2c1a04b9183be 0xd32080c1011727 0x32c26d4b958796 0x9ec1df4b9792ee) (w 0xf4c42043bb8776 0x3fc0a943bf879a 0x41c5394b99819e 0x2e7611685729737)))) (q (q (q (w 0x2e7e07380f90809 0x3c00980150f49 0x1b420d845c9743 0x2e9611583429747) (w 0xfe25d3c3d307fd 0x15644324ba98796 0x2b425d5c1ed03e6 0x41c1a04ad18216)) (q (w 0xe0639d8380975b 0xd541de827f0e89 0x124c01684308e77 0x190c07b819909ce) (w 0x4d409d88da8e8b 0x2af609f8abc826b 0x2e1a5d7c5d7123d 0x7245d34bb187be))) (q (q (w 0x1c643e285cc9767 0x16d41488485176b 0x2ed62da8bb4890b 0x1dca5dbc0210ab9) (w 0xa442e64bb98e32 0x2ef618783309777 0x277a57dc3db15f5 0x101c5194bbf8bd2)) (q (w 0x7d452f4bc18812 0x2f0e2dc855894bf 0xf341fd839516b1 0x2f1e30b8572978b) (w 0x2f261df839707f1 0x2f2e0f781ed04b9 0x2e9a5e6c4210d55 0xfc2b94ba783a6))))) (q (q (q (q (w 0x2f465d88842979f 0x2f4e15a82b11671 0x2f5603080d502b1 0x15645ebc7b30fcd) (w 0x15ba5ecc5490c8e 0xf45e74bdb894e 0x2f763f08646979f 0x2f7e36a87e90c8d)) (q (w 0x191c0ab86d70fd5 0x2f8e2f48a8097c3 0x2eba5f2c3ab067d 0x17a430745bd8b7a) (w 0x2f9e2a48556975f 0x2eda5f4c06d04b9 0x1f8c3234bb783fe 0x2fae187834e8fc7))) (q (q (w 0x2fb6243848b0ab9 0x1a7c3ca80cf0a61 0x1a0a298c76b0e3e 0x1f2a5f7c3350c4e) (w 0x2fc62da8bbb0e2a 0x2fce487895f1179 0x155a5fac3970659 0x18f45f74bf78916)) (q (w 0x2fe62f4868e97df 0x2f3a5fdc3bf0699 0x171433f4bfd8a92 0x3006036845a97ff) (w 0x2f0a601c5c90ab9 0x1b40ac4bc38b6a 0x29ee02d8a7a980b 0x1e7a603c01f04b9)))) (q (q (q (w 0x302600780150026 0x302e0ff806104c1 0x982606c6d502a5 0x1fa2607c15914d2) (w 0x17a42c24c118ec6 0x30564d888c29827 0x2e8260bc2ed0511 0x2f7c0ac48bf917e)) (q (w 0x306624086aa9743 0x306e2da85b90aad 0x277a60ec1070685 0x1efc3f34c1f8bde) (w 0x88c1a94c218c8e 0xb6416e87129847 0x17b4124858085b3 0x2f1417b8b58984b))) (q (q (w 0x4c3d44bc5879a 0x23d647a8015001e 0x1a32613c91f16b1 0x30a632e8963136a) (w 0x97a615c22304b9 0x1d8422e4c2d951e 0x247c5a44c2f8da6 0x1162176c2f705da)) (q (w 0x294c12e4b49883e 0x1524116855b1863 0xe5c07b8bbc9867 0x8b412e4c358c86) (w 0x24ae4958344986f 0x15ca61cc65f10bd 0x15242c781730946 0xb445b24c3b845a)))))) (q (q (q (q (q (w 0x30f64b18b8713be 0x30fe4ef85bf1851 0x502620c5ed0b09 0x310e27c84f700a2) (w 0x15fa218c00f0861 0x1f0a622c6890c46 0xf845ac4c478e6a 0x312e1d08a491893)) (q (w 0xfd2350c6a10dfd 0x294c2ad47038e06 0x294e0f681f31796 0x138a626c1071255) (w 0x3132627c4c50a06 0x30b42b94c4d8766 0x30b62c78549045a 0x314612f8a6902ad))) (q (q (w 0x1a2260bc2f7182d 0xcca2dfc5bf0b86 0x17dc34745c38c4e 0xe54523891f18a7) (w 0x315e21a84fe98ab 0x1ec42ab4c5981fa 0x317617f840298b7 0x153a62fc0e7081d)) (q (w 0x3f41a2454f8b82 0x287c52d82888b83 0x287252dc2f905de 0x17c43454a1d8bde) (w 0x318e2ea894698c3 0x31962f883e10d15 0xcc2581c3db1605 0x183a633c0f71492)))) (q (q (q (w 0x41c4254a5b94b6 0x11163ac844498d3 0x106620c85c70aad 0x171e08383b30681) (w 0x9ba3acc5e70add 0x8c419f4c6b84a2 0x8cc1a14c6d8762 0x127c24d856e98df)) (q (w 0x31ce1ee834a98e3 0x31d6204840708a9 0x81263bc23d0695 0x169c5bd4c79852a) (w 0x29fe0838a7e96f7 0x160263dc5e10ae1 0x113a2bdc57f0af6 0x15e62bc8c7d895a))) (q (q (w 0x193263fc0c30305 0x1b2c08f4c818a16 0xb3c04f4c838012 0x11e4642c1b50366) (w 0x247c1ca8abe990f 0x3226289897c957f 0x18e4645c5cf0cfd 0x2d561e68b54991b)) (q (w 0x1132647c5130c99 0x174c48f4c918956 0xbb2649c60b0802 0x106c22c4c958bd2) (w 0x2a7264cc43b192f 0x17a46494a9d808e 0x326e319864c9927 0x3c3cb4c9d8a26))))) (q (q (q (q (w 0x328609884f8993f 0x2d441fd85fd12fd 0x1a122feca810be2 0x1cc0b74ca38bae) (w 0x329e26684f8994b 0x32a63c5891f07f9 0x21fa655c11b09e1 0x1140b74cad8b22)) (q (w 0x2bc42b74caf82d2 0x17a42bf4af18876 0x32ce58e85649963 0x87a65ac5690d21) (w 0x32d265bc33314ae 0x85c2b04cb58c4e 0x15342b04cb98ba6 0x2cc61688b309977))) (q (q (w 0x2d0a65ec0e50f2d 0x246265fc34b0446 0x93a546c30f151a 0x18cc5544cc1809e) (w 0x33161cf89529987 0x13c4081810d0d51 0x25ac2b94cc788de 0x1a345988a1e9993)) (q (w 0x26ba665c9b50d1e 0x15242c68ccd8836 0x334649284f2999f 0x334e51d83c31345) (w 0x136a66ac75b08b5 0xe845204cd79596 0x336607a8b2c9483 0x136265ec0f51979)))) (q (q (q (w 0x7c419f4cdb8a32 0x43c2794cdd83de 0x3386034880c99bf 0x102425984c308ae) (w 0x33840ab4ce3880e 0x268a670c1b903c2 0x339620183fd06d2 0x138a673c9290fbd)) (q (w 0xc0c1924ce98c6a 0xc94606872899d7 0x33b60f4853e981b 0x14fa677c3690d19) (w 0x15e43444cf183ba 0x149c28384f70ca2 0x1d44ee4cf38a4a 0x14345cf84e293bb))) (q (q (w 0x12cc22b4b9f8c6e 0x101c2048cf58a82 0x33dc0a884da99ef 0x1e1c4bb84070372) (w 0x102466f87890ec2 0xc042e388b082a3 0x83c48d8333072e 0x5f40bf8845080a)) (q (w 0x33de31b806d10ea 0x116467cc5890c95 0x29b267dc4070812 0x54467d8cf70196) (w 0x149431b8b9f118a 0x1e243b0878d0e6a 0x33a20a8c40919be 0x32c06b88c50a1a))))))) (q (q (q (q (q (q (w 0x143426d88c4973f 0x2e7c0a981b90a7e 0x1b5c4bb81511116 0x102466f878d0f0e) (w 0x23240878525080e 0x544289882682a3 0x209c678889f19e6 0x546679889f02a2)) (q (w 0xc925cfc40919bd 0x17c43474ce99352 0x1a3c16981b699e7 0x1a3c261856899ef) (w 0x3f4422899b07a6 0x102449284f31292 0x5fc0a481648ad3 0x136c02a80cb02fa))) (q (q (w 0x15a43ad877b08ae 0x232446285410966 0x102429f85090a1e 0x52644f81e9080e) (w 0x3d40cc8087184d 0x5fc1cb81e3080a 0x2d743b4408791aa 0x337c3c687870e6a)) (q (w 0xc0c2058409021e 0x75c061814088af 0x1494280853f09f2 0x33ee3ef86468ad3) (w 0x115c4644cfd924a 0x209c043888b0ad2 0x248222bc89f0292 0x1dec35787d70cda)))) (q (q (q (w 0x231406b84db0f06 0xc0c205840708ae 0x52441380871116 0x165c4664457913e) (w 0xdc42b4c6830c72 0x1abc3f089210c8e 0x35c26d878312ee 0x337c4644cff880e)) (q (w 0xe7c3414d018a02 0x237467f88c50c76 0x21c445852708ae 0x236444f8149104e) (w 0x41c422408782a2 0x115e2f886888293 0x13e2681c4c30a81 0x6044df4d058a12))) (q (q (w 0x21c46e8d0782fa 0x342e20489489a13 0x21c45886931a11 0xcd2043c15111b2) (w 0x84419641518436 0x343634988dc9a13 0x33c2044c0891271 0x12ec00749398a12)) (q (w 0x343e46a8541097a 0x52688c08703ba 0x23542a084bd0976 0x21c0ee8d11080a) (w 0x1fce3f988dc9a23 0x150a689c5ef0d1d 0x3c2024d1583ba 0xff268bc4bb002a))))) (q (q (q (q (w 0x18e45884d1986d2 0x3396672832c9623 0x116268ac4bb1a29 0x346e20384090b3a) (w 0x234268ec2a50439 0x347e2f085e90ade 0x1ac40681e50a81 0x167422a84590966)) (q (w 0x1fa43b184070812 0x59402a8cf49a43 0x232427981e901fa 0x1f7c49284070812) (w 0x32c28487e90ec6 0x25dc20388c509b6 0xbec0e74cf58fc2 0x14144648d0b108a))) (q (q (w 0x2494690887519ea 0x10245ce41cf8fbe 0x143c29f4cf58816 0x345a691c1e91a43) (w 0xe5c6724d17897a 0x33f466f4d2591aa 0x34960f18d249a4f 0x349405f80f50809)) (q (w 0x23242cb8d269a4b 0x78c29f8d298a02 0x34a2695c8cd0812 0x34ac4134d298812) (w 0x191a695c89f1a22 0x25dc696c7e10b2e 0x34ac46280d709b6 0x34444138407119a)))) (q (q (q (w 0x1a02695cd251116 0x1a0631c865d073a 0x31c697c44f09fd 0x17bc2f4818318fe) (w 0x34c6346868907a6 0xffc08383ab0681 0x209c5d981e3108a 0xe6c44f888b0606)) (q (w 0x34c432987690e5e 0x2354613828305ee 0x227c1818d110816 0x34c60438d251116) (w 0x2342340c5db0d01 0xbec5bc8d338b22 0x19b4191825710ea 0x34d631c8cc484af))) (q (q (w 0x191c1d5825711ba 0x1abc3b487df0682 0x1e343c389250e6a 0x23245378cdf021e) (w 0x209c20584091a62 0x222c44f83031a22 0x22c212bcd2b1a4a 0x1e32537c2571a1a)) (q (w 0x26c453748cb9196 0x18ec68084e29a4b 0x24b439988c513fe 0xecc0de81070b8e) (w 0x2fc2048179108a 0x34944458303018e 0x22c444f8d11104e 0x233205fca6f04ae)))))) (q (q (q (q (q (w 0x31e31d8d291916 0x343a12bcb970fc1 0x2e1c1b481830396 0x2fc2028a6f010e) (w 0x102c20389fa810f 0x29be32e8c64817f 0xc9c5cbc6af0f6d 0x340649d81529917)) (q (w 0xff420182c51385 0x102427949c391aa 0x349668084f29a1f 0x34a63eb87230649) (w 0x592695c7351285 0x19320e6c1cd00ee 0x34de2888d318c6a 0x33d269cccf510e9))) (q (q (w 0x23544b24d3b8b2a 0x34e62d88d3892cb 0x345a1b6c36d19dd 0x1d8422c4cef91aa) (w 0x1f043b18a329a2f 0x34fe0f185409a7b 0x30c34681ad0281 0x25845cf41ad89f2)) (q (w 0x231406b81ad1192 0x192430d861f0c6a 0x3444413889f080e 0x25820d6c08711b2) (w 0x23244628b9f01ae 0x350620385070a1a 0x194c1d58d1f0d15 0x1cd43b487bf0682)))) (q (q (q (w 0x10243c687870f12 0x43c66f85890816 0x18d46274d1f8812 0x313e06580d7118a) (w 0x322e05f81fd1915 0x322c6a1c5b110e9 0x232462785ab119a 0x35040d685891a3e)) (q (w 0x209c44f888b0606 0x6b604388d91a22 0x313e3e089ff19bd 0x34e44684c8b8812) (w 0x2ae44648c8b0b4a 0x209c0d68a290b12 0x227c04388d91a22 0x21140ea8542810f))) (q (q (w 0x1cd44068a7f0986 0x8b461687c305c6 0x23342c4840919ea 0x6b42d288d0835b) (w 0x6b6283806d0b56 0x132c34683d30305 0x310a645c36d0c4a 0x22c464584f90276)) (q (w 0x21c008889f035a 0x13e20d6c5070296 0x350a621c4f700a2 0x7740b641ad835a) (w 0x142c09784fd0092 0x6b604381ad104e 0x248267ac50712f9 0x141c3284d1186f6))))) (q (q (q (q (w 0x34e628386489a3f 0x32c20d6c1ad1a3d 0x72c29f4d418a9a 0x101c06b84da9a8b) (w 0x35262f4857a9a8f 0x352e2d2864b0c3a 0x18dc6a6c5b10c95 0x1efc69d88751a9f)) (q (w 0x25dc6a3888b0f12 0x14344628b9f0f0e 0x55a6a8c513104e 0x338c29d4d5380d2) (w 0x209c66f87890ec2 0x3544204853f03ba 0x6b46a588c911a2 0xe9c34241ad913e))) (q (q (w 0x15040c189650bf6 0x186c683836d0d12 0xf940ee80870022 0x254c22b89f892cb) (w 0x23544b2865d1a0f 0x1a1468c89c292cb 0x7744b288b1073e 0x2314063853a92cb)) (q (w 0x338c4cf888b1a8e 0x1d843c389770cba 0x31e2048cdf0f12 0x209a4e1c6250d05) (w 0x6b446c8965018e 0x33fc4454965913e 0x231468cc65d133e 0x259446488270a02)))) (q (q (q (w 0x355644f81ad11b2 0x23126abc6251885 0x222c3418cff0c76 0x355c29f899f030a) (w 0x259446488271aaa 0x227c04381ad11b2 0x34344b288c91272 0x346a4b2c1ad11b2)) (q (w 0x30462ce86471822 0x33fe02a807110ea 0x3f40978d0f1191 0x343c0e7816c9a1f) (w 0x167432387df124a 0xf4c5bc4d5583d2 0x164417d88cd11a2 0x25dc3f086470b2e))) (q (q (w 0x342c422840709b6 0x101c26d877b124a 0x232467f8d5510ea 0x342e28788c50a12) (w 0xff420082e70715 0x342c06587ed123e 0x355443a81e911aa 0x3b446247ed99fe)) (q (w 0x32c3c3897709b6 0x1fb40b6816f1a1e 0x1fb60f4840719fe 0x22c467fc1e30a7d) (w 0x16444e94d0b92ca 0x17a467188d10eb6 0x149c34485410bc2 0x102c204836d0306))))))))) (q (q (q (q (q (q (q (q (w 0x149e0f188d9104e 0x1f7c2f48d330c8d 0x337c49283d30d1e 0x274e20485011192) (w 0x266c645804d09fd 0x209c4e985150276 0x4446c87ed0a4e 0x6b44b288b11a16)) (q (w 0x64a026c89f010e 0x2372043c1e3072e 0x3382063c693018e 0x232209dc1cb0292) (w 0x2372063c501018e 0x31c46286931a32 0x21c44540c7913e 0x101c26d8d470196))) (q (q (w 0xbec5d74087918a 0x16742c8887511a2 0x52667186470b12 0x1e2449287610fbe) (w 0x102428088c919be 0x1d843f08148835b 0x6b4043877f12ee 0x31c458889f009a)) (q (w 0xbec46a8c92810f 0x1644466887511a2 0x7a42c485970b3a 0x1502063c1cf0c8e) (w 0x31d442284b303a2 0x1fa449287631292 0x232420486470fbe 0x227c04388270a12)))) (q (q (q (w 0x18e42e789448293 0x23340e7cd0d035b 0x31c45881490b2e 0x21e44f8087104e) (w 0x7a4063c6931161 0x20340358c108293 0x3042293c87503ce 0x78c06347ed80da)) (q (w 0x8442b085cf11ba 0x77441387ed10ea 0x4c67740c78c82 0x21c063853e8fdb) (w 0xccc12b8646818f 0x164429f85270422 0x21c2038955118a 0x2344314862b0c82))) (q (q (w 0x4ea12bc0c70a9a 0x164432387eb0dae 0x14fc063854d11a2 0x227c0438257104e) (w 0x20340f38544818f 0x1b403584b3104e 0x1d8c09dcd1b18ea 0x234443a8d3b0f82)) (q (w 0x31c2c4859f0b5a 0x942063c087113e 0x95e13a827105d6 0x209a293c5990c8d) (w 0x12e42e680690292 0x1bbc37887550f96 0x8120a4c46108ce 0x12cc2a281490276))))) (q (q (q (q (w 0x155c63a8459052a 0x1fa43d887630ab6 0x23342cb86470fc2 0x101c0028409018e) (w 0x1618c80870816 0x31e25d88d50fd9 0x191a09dc91f0801 0x15a446e4149937a)) (q (w 0x194c32383710cda 0x1abc3eb87e1064a 0x136c3c1877b12ee 0xc0c20584070196) (w 0x64a230c8c51116 0x1bc606b882703ba 0x1f84323865d0ad1 0x101c37884db12ee))) (q (q (w 0x1184462888b009a 0x136a230c89f000a 0x1bc6203856999d2 0x1bc406b8cf1104d) (w 0xc0c043846106e2 0x2314002888b113e 0x35c676882688c3 0x1dec33687d68fdb)) (q (w 0x22c43f684db0de2 0x101c23088dd0d26 0x227c18180870816 0x118646280051116) (w 0x54c34980cb0fe5 0x171c08387330daa 0x72c41388b1108a 0x14fc0dc81dd03c6)))) (q (q (q (w 0x222c44f8303010e 0x14a2002c461000a 0x299c19240878cc6 0x1bc625e853a88c3) (w 0x310a3f6c5b10ca1 0x193446c47f38996 0x187c294480d800a 0x134063880d0c36)) (q (w 0x1d7c3a7404d8a76 0x14ec25e804c818f 0x354455988d0809b 0x25dc6a3888b0c6e) (w 0x23242048cdf0f0e 0x144c413889f0a0e 0x2364026850d118a 0xdec1914005800a))) (q (q (w 0x21604280ae809b 0x182a3afc3a51319 0x94c2d945f38be6 0x227e2f7860e901b) (w 0x31824a2c44f09ed 0x88c12f495587a2 0x26f626584f892cb 0xd3a4e9c65d1581)) (q (w 0x9141384c11862e 0xbec18a8aec98c3 0xf342008c95182e 0x13ca46ac00511aa) (w 0x158a645c40919fa 0x18e44bc4c938ba6 0x23560f488d492f3 0x73e46a81cf1161)))))) (q (q (q (q (q (w 0x1a3246ac2bb0bcd 0xf7c4b98ce18c4e 0x73c66188d899c7 0x2ffe5ff8556839f) (w 0x136a674c31f0ed1 0x2fc6a14cef880e 0x5a205fc589119a 0x33bc0658d0b83ba)) (q (w 0x15422c4cef8a26 0x10240ee816f1a1b 0x48c20280e9080e 0x1d8c3c08cef025a) (w 0x144c2c480bf0f6a 0x18dc44581cf000a 0x19446478635118a 0x18ec26f40bf8a26))) (q (q (w 0x12cc0ee854099df 0x165c3f4876318ea 0x73c46680bf11b2 0x2fc46c85970c8e) (w 0xd3a05fc1cf119a 0x190419941cf848a 0x38419948cd861e 0x87263ac6410422)) (q (w 0x5fc0644d0f8546 0xf7c1a940c9899e 0x133e10888cc82ff 0x287623884bb1439) (w 0x4c00780150f41 0xf645c448e991d2 0xa2450f8a491713 0x1e8268cc2f905de)))) (q (q (q (w 0x279268dc0df01d2 0x31b41a183ad0162 0xc441974c6d867e 0xb9c4c14d338422) (w 0x17b4175860a9307 0x9ca69dc68513f2 0x11626a1c24105d6 0x35465a1843b04aa)) (q (w 0x122e245851908dd 0x8d26aac0330439 0x8d62b785730576 0x1f9215dc54d118d) (w 0x3643544d5983ae 0x543e84d5b81a2 0x357641a800f0026 0x2a024e4c4cb1391))) (q (q (w 0x43c2784d5f936a 0xd8c1444d61924a 0x1a0c33f82a91ac7 0x203e40783249acb) (w 0xc0c18380231905 0x320e26a83250652 0x359e098850909f9 0x81a15dc5a30575)) (q (w 0x1a94375811d174a 0x13ca5d2c7130e1e 0x1cd449283430082 0x35a608e87eb0fbe) (w 0x1326b5c3130e91 0x13c2026c1ed03e2 0x250c08d873313fe 0x1d446b87489adb))))) (q (q (q (q (w 0x2f7c0a94d6f80e2 0x35c60778b2c97bf 0x1d242a7836b169d 0x82c12182450512) (w 0x2d3e31b830f10d2 0x2194036841b14a5 0x16242d485a110ae 0x2b3e56785729ae7)) (q (w 0x21846b988670876 0x2aac558858910c6 0x18dc0f981ef1452 0x29a45e54d7381fa) (w 0x2922534c06d02b2 0x35d66b98b3510d2 0x35de2c480cb14d1 0x268c3a482a31699))) (q (q (w 0x200c1ea80e50512 0x6e40de81c11076 0x35dc42b4b4d90d2 0x8445a7426584ca) (w 0x2d34132864a969f 0xcc423f832f069e 0x2cd431b830f1aea 0x29a2132cd731232)) (q (w 0x28a420185890372 0x215c132885d19a6 0xcc419780cb169e 0x2cd41a78d7508fe) (w 0xc3c4348d731232 0x18dc64742658c6e 0x996132881d08ff 0x7cc0f7843b0ae5)))) (q (q (q (w 0x7b40f78be894d3 0x2d3e52b8b3c969b 0x7b45f4c41b0ab5 0x1a4c4354cd383e6) (w 0x38407787489ae7 0x83c01282709aeb 0x90c06181429aef 0x2b7e1248ade9af3)) (q (w 0x1562639c24918e5 0x79c0564d7b8b8a 0x52426c4d7d8986 0x360603381589aff) (w 0x21a43498c2910d9 0x2172132c26510d6 0x13f2132c265178a 0x32044354d838092))) (q (q (w 0x361e2ce88569b0b 0x219c10885cf1975 0x18f42cb859110ca 0xe444df4d898b12) (w 0x36366c48d869b17 0x33746c7c3ab170d 0x364e4948cfa9b23 0x99442d8d8d1b22)) (q (w 0x1cc43df85709b1b 0x18f46c68d849b2b 0x365e31683329b0b 0x3f408d89511075) (w 0x191c673834292a3 0x2f2a6ccc1f103de 0x1fac4a8870900aa 0x218c42b86471b32))))))) (q (q (q (q (q (q (w 0x21ac132885b1b0a 0x35d40b44d9b92fa 0x254441d807103a2 0x99442d80fd0236) (w 0x9946cc885a92a3 0x366c4a8897d10d6 0x21aa4a8cd8510c6 0x361c4a8897d1b12)) (q (w 0x25464be886b12a2 0x3c00980150e91 0x33743298b5a9b0b 0x1fac3f087350ed2) (w 0x25c6be4d878c8e 0xb5c0b288031aea 0x2f2c5c5805500d6 0x1fac41d870903a2))) (q (q (w 0x366432380fd0236 0x366e132885b0b3a 0x36240f981f11b0d 0x99442d8d9b10ae) (w 0x1424431851310d6 0x43c431495192a2 0x18f467c4d878686 0x192a67ccd8d10d6)) (q (w 0x36266c6886b0c7a 0x361a6cdc10f0685 0x97437f89291556 0x7b40f881ef00da) (w 0x207431e826510b6 0x33e46c6886b12a2 0x2d0c21d8c4e99f3 0x21944338863189f)))) (q (q (q (w 0x215c2d785a91556 0x36344358d8919f2 0x216c0f78951103a 0x36624a8c63d04ca) (w 0x18dc6404cf9821e 0x3626248842e9b0f 0x36360f981f10ed1 0x207243bc8770e01)) (q (w 0x334c08788611a6e 0x1eec39a87b10686 0x16944338a690f86 0x7c40f785ab10ca) (w 0x218c2c4826510b6 0x7bc6cd4d9d9572 0x36745144d9b83e2 0x189462b85769b3b))) (q (q (w 0x31ec34745778bc2 0x1a3c2bb868c98af 0x35ca2bbc1f303de 0x25464a8886d1b3a) (w 0x1ac0b281e51005 0xd0c5e580fd00aa 0x7c40f787350e12 0x99442d895110ba)) (q (w 0x31540f48ca883cb 0x31564a8885d10d2 0xa2263dcd751add 0x174c6b7ca471a66) (w 0x84413685610482 0x215c17d86410a9a 0x16242cb859d10ca 0x21746ce886b10d2))))) (q (q (q (q (w 0x9046b74d7592a2 0x21a417d85d304da 0x8442b0895110ba 0x215c2d1854d0c82) (w 0x191c3f58709169a 0x21ac6ba8c55103a 0x2c2c6b54d6f9b3a 0x91c1208a47065e)) (q (w 0x2174434826d04ea 0xfec42e4b0b92a2 0x26c03c4d6b92a2 0x350c2c282d50092) (w 0x35ac52382410bda 0xbec2d38b0b041e 0x219466988610c86 0x2d341d588571ade))) (q (q (w 0x1c243d8883b19ba 0x1fac3f081070e6a 0x21a46ba86471b32 0x315440e895110ba) (w 0x99442d8d9d10d6 0xb561208c408137 0x21ac1328cf910b5 0xe246994b0b9b3a)) (q (w 0x1c463d43898c82 0x6e44e54b4d8c82 0x32c01281590e92 0x2c543a449cb80aa) (w 0x11c32088d7163a 0x260c2d6826d04ea 0x254442e88690712 0x1b5c4e548d78422)))) (q (q (q (w 0x191c08387eb1076 0x2f4132885b1b32 0x367443580250e92 0xb2416588d70b22) (w 0x11c5a68251103a 0x260c2d6827504da 0x99443482110712 0x254442e8d9d10d6)) (q (w 0x200a3a4c09b10ce 0xb5c03383f903a6 0x20ec3848b8b1796 0x366432381070fd6) (w 0x99442d895110ba 0x21ac04d88670b26 0x74c59448d79b3a 0x1c245e580671006))) (q (q (w 0x41c3f58a471076 0x366432388d701fa 0x216c4a8885d10d2 0x26c433859304ca) (w 0x1d2442b8d9d10d6 0x219c2c981e483a7 0x3ac6ce886b0136 0x215c2c986470fd6)) (q (w 0x21ac04d88670e92 0x364c66e41e59b3a 0x79440e81d30756 0x215c2c9826510b6) (w 0x21ac04d88670e92 0x3f42bb41d39b3a 0x271466e83430756 0x7bc3f587df0e6a)))))) (q (q (q (q (q (w 0x162c585886303e2 0x21ac04d886710ca 0x74c132885b1b3a 0x74c432858b0c8e) (w 0x3674435809b10ce 0x1e2c5578a468137 0x21a40f481d39952 0x254442e809b103a)) (q (w 0x7964ac85e68137 0x1132132c3cd13a9 0x5922bbc581095a 0x21623a4c12d00e2) (w 0xc8a026c09b009a 0x7b40f8866d8cda 0x26946c6809b10b2 0x235e123844c9007))) (q (q (w 0x183c2bf85810976 0x1a4c42e85e9192a 0x219c42b88650a9a 0x21a42c8859d0b2e) (w 0x191c4a8c58909d6 0x219a4acc8030fc2 0x200c3dd8a691566 0x21844ac886b0c6a)) (q (w 0x21ac4f688609007 0x200e401858912b2 0x219c5a189c719a5 0x7bc2d585a510ca) (w 0x200c54c89598b12 0x3634329868c9397 0xeac4a886470fc2 0x25464e5886b19ba)))) (q (q (q (w 0x1cbc4d2866d1b19 0x21640f681f112a2 0x283442e466d8136 0x216c434869303ba) (w 0x272c435466d8cda 0x19ac26c466d8cda 0x1c8c39487d70f02 0x19b440e80d714ee)) (q (w 0x21640f981f11006 0x2694696466b8136 0x19b604d885914ee 0x21b4401cc8d10c9) (w 0x1f5c335866d0ca6 0x200a336c1f303e2 0x276442e48038b32 0x2e2c19182d707e2))) (q (q (w 0x191c3f587090d5e 0x19ac43681ed1006 0x7cc0f887d70ca6 0x19b440e809b10b2) (w 0x2c444dd8baa8cdb 0x1abc3d8832306e2 0x7c432387eb0fc2 0x2164335886d03da)) (q (w 0x173c69d48038136 0x16442cb886710ca 0x19b442b88030b12 0x194c335886d10d2) (w 0x19b60f981f10fae 0x21aa401c3711375 0x165c432466d8cda 0x191c1b8865d1622))))) (q (q (q (q (w 0x19b439187df0646 0x19ac43681ed03e2 0x19b6435809b10b2 0x21924a8c37107f5) (w 0xb5c4a849bb99a6 0x33745c583230756 0x7c439a87090d5e 0x254604d885903da)) (q (w 0x18c432589590cd9 0x19b6335886d0cda 0x15f24acc62509cd 0x26945ee457d8196) (w 0x218428789c09397 0xd0c08d883b0cda 0x20ee40e81f103de 0x18ec28789c309c5))) (q (q (w 0x262419180cb06e2 0x7c441d872f134a 0x21b4336886103da 0x207404d88590cd6) (w 0xaa44da8b869077 0x18ec4348953128e 0x2184335886d1383 0x20ee41d885b0cda)) (q (w 0x24a46cd89c110b5 0x254c1b883230e46 0x218431d81ed03e2 0x2164335886d0cda) (w 0x3522335c83b0136 0x347c431466d8b4a 0x2e5c026483b8cd6 0x18d4430858919a6)))) (q (q (q (w 0x18c4436863310ca 0x166c669404d9076 0x19ac28388629077 0x16242d589ba9383) (w 0x1c9c3d989c10c92 0x320440e49bb809a 0x19ac43189bb14ee 0x13604d8859009a)) (q (w 0x1344ddcb8310c1 0x347a026c66b10c6 0x19ac43189c18b62 0x166c0368a529387) (w 0x142c432881d0836 0x218c32586510c66 0x294e4e188570cd6 0x29a604d8a7710b1))) (q (q (w 0x320430f862109f5 0x216c534881d0a16 0x20ec3db86af12a2 0x16242d585a510ca) (w 0x2174335886314a6 0x26ec4e18857009a 0x3612026c66b10c6 0x165c66944fb90d2)) (q (w 0x218a41dc04d10d6 0x10ba42bc66b1272 0x18ec34140338066 0xc8c53b837110c2) (w 0x26c42c81ed03e2 0x175c2f48d5e83e3 0x26d44fc8ca290d7 0x25464348b8707ba)))))))) (q (q (q (q (q (q (q (w 0x19746c8896d03e1 0x215c40e895110b6 0x175425e861083e3 0x25b6261854292a3) (w 0x35ca0f8c1f110d9 0x113a026c1f1009a 0x2aec3f986890bd2 0x2bac25e84fb0cc6)) (q (w 0x7c633588630a86 0x1a3442d83ab12dd 0x21640f681ef1582 0x25d443344fb8136) (w 0xa842f085e90ac2 0x7cc0f783ff0d1e 0x21a461385d305ee 0x216a0f9c04d10ba))) (q (q (w 0x7cc1d583cd12de 0x219427d861b0c46 0x1c9c4e287b31076 0x218406b8a770e46) (w 0x7b40f781f10a02 0x13442e866b10c6 0x26c42c8857103a 0x136026885d03c6)) (q (w 0x1d9a04dc0bf104d 0x102c39b40bf8816 0x7be205873883db 0x25fa0f8c40b0a95) (w 0x2e7c04d41f38c62 0x152e6a3809a89f7 0x2ff2335c58b1681 0x2f0404d47378b16)))) (q (q (q (w 0x1d9e17f8ba68e73 0x350a40ec6411481 0x16d424548278b4e 0x20ee3208d328917) (w 0x2f6216ac5a705a9 0x11ec50e48578b16 0x21662cd8ba288f7 0xba42dc64318cd)) (q (w 0x76c506402f8c7a 0x21862c78c3290bb 0x31d2431c5a71a75 0x163c0b948658626) (w 0x219e2968bcc82e7 0x23ea434c4831831 0x27ea436c5930b32 0x1674656496f8a92))) (q (q (w 0x26ee03689e092eb 0x2bc24e1cce909b5 0x1a224f0c7bb0c36 0x191a4fdc61b0bea) (w 0x2f3c4f248d391a6 0xc8c15983550162 0x27dc1a1825b064e 0xc0c39a87090d5e)) (q (w 0xc8a4f2c04d045a 0x1abc4f2825b051e 0x279611683030e12 0x2f4c15f86a104b5) (w 0x1a860b9822d0b1e 0x845e780b10d49 0x24a4193855b0686 0x1c0437f89a50f62))))) (q (q (q (q (w 0x152419c80050606 0x134116858f03fa 0x279400c8326943b 0xce400283030d5e) (w 0x2eec32a861893cb 0x156c2ac89370912 0x97412d89e50f6e 0x1c4c35d87c5143a)) (q (w 0x163c61d8339000a 0xc0c3508549045a 0x1340b985b703fa 0x1f1632c86188d43) (w 0x12245da86570c31 0x156414886a10f8a 0x144f287b70ab6 0x5cc2db8c3b0672))) (q (q (w 0x8b42c7825d04b6 0x80c19346198a92 0x1a864f784d68407 0x66400681cb0305) (w 0x60e5b4821f032e 0x283a3e2c65f133d 0x1df45a149378b62 0x1ecc6a8855a8efb)) (q (w 0x1dec3bf89c50ec2 0x1a123d9c549144e 0x12cc22d49e58922 0x287608184f293df) (w 0x145429f4a418876 0x24f649e815294a7 0x15c2534c10f15c1 0xad41598a439486)))) (q (q (q (w 0x29de21d856e856b 0x43c0aa4aaf8a92 0x2bc647f8c0895c3 0x23fe32e88ff1a0d) (w 0x20e44578b5f10a9 0x11044f14b0b9136 0x13427884ef0206 0x2c563cd853693c7)) (q (w 0x10ec2794b298e3a 0x2d3607c8c5e9683 0xd0a5c5c52b09ad 0x36a5cbc1150616) (w 0x2e7e02686990d7e 0x10dc277849d08b5 0x2e9e14682089747 0x329216fc2df0971))) (q (q (w 0x33f42784bab81de 0x2f2e2fb86909783 0x43c08a811d173d 0x2f6625e8540979b) (w 0x1fc25eec50119dd 0xa9c6b14bfd8f62 0x26140c88193059e 0x1146c14985836a)) (q (w 0x1a1e18286869813 0x306630e862909cd 0x424619c1bd02ad 0x20a6026882898ab) (w 0x1a625c2c04d1709 0x1340044699809a 0x1a76026869c8013 0x1a7a354c04d0d51)))))) (q (q (q (q (q (w 0x134352469f809a 0x1c4e02687128d4b 0x1c3a38ac04d0e29 0x13435d470f809a) (w 0x1af602686bc8d77 0x1b3213fc04d04fd 0x13416c46cd809a 0x14c6026853085b3)) (q (w 0x1cea5f8c04d17e1 0x134568473b809a 0x317e0268cc695a3 0x320a633c04d18d9) (w 0x1344074c6d809a 0x31d60268d5a901f 0x1842026c04d1749 0x23da5d2c2d70966))) (q (q (w 0x20b2282c8370a0a 0x140e28285030a22 0x1416038824304e5 0x144606f80e911b5) (w 0x24c403a88a1069d 0x1c4a630c24518c2 0x169c2c04c7b8d4a 0x3296498834e9907)) (q (w 0x32a647781fd10f5 0x1bba656cc7508dd 0x3532663c2070d4a 0x15246664cd38c66) (w 0x33be087893c99bb 0x115267cc6a908dd 0xe2c5694cfd886e 0x258c41a8c2695a7)))) (q (q (q (w 0x208c4a1881a906b 0x341e1d583cd07a6 0x9b2696c1fd064d 0x273a699c273004e) (w 0x14242a249cf8c4e 0xaa40cc454583d2 0x28f42c24d3b8556 0x2b6656c85569a87)) (q (w 0x30260978c0902cd 0xc8c192801f198d 0x10f463a81ee9a8f 0x1a743644d498876) (w 0x6f4084893c8d93 0x35460588b9e927b 0xd441a6823d140d 0x1a464da8690940f))) (q (q (w 0xdba6adc41719f1 0x2bba6b1c6230c56 0x43c1a04d6b8446 0x1ab43f04d6f8606) (w 0x35d6024844c9ae7 0x16026c1cd931285 0x7f41304d858b3e 0x36466c9833e9b1b)) (q (w 0x36426ccc11b068d 0x36462c98303045a 0x366e0b680bd02dd 0xd126cec22d13ed) (w 0x55a6cfc22d020e 0x35c0aa4da18376 0x3696116825e9b47 0x33061a58cc10699))))) (q (q (q (q (w 0x369e5a1896b1229 0x1b326d4c0f102dd 0x10ec22a4dab8a32 0x36be018842e9b5b) (w 0x35562b08d550abd 0x2b8a6d8c0e902c9 0x249466f4ae3809e 0x2f726dac7df1b67)) (q (w 0xc1c5c24bdd898a 0x106c4b74db7860a 0x36e61ef868c92df 0x27145e3cbc7067d) (w 0x2c142774dbb8e6a 0x1b41304b058c8e 0x36fe2ca87b29b7b 0x1bea6e0c9251681))) (q (q (w 0xca211ac2350d4a 0x35c5c04dc383ea 0x155c52884549b8b 0x371e0fe832294a3) (w 0x35c6e4c41b09b5 0x37361d58d6e9b97 0x31e62ad8c790aad 0x2e026e7c3050645)) (q (w 0x374e06b8dd18836 0x2e2a6eac6ef0409 0x2e142b94dd78836 0x7e416e82609bb3) (w 0x2ee65dc84b89bb7 0x37760ff84230ab5 0x377e11784430cd5 0x1172486c0d71219)))) (q (q (q (w 0x8ac34f4de180da 0x4343544de38e1e 0xeac3474de58206 0x37a601d8cde9bcf) (w 0x5d26f5c0410d51 0x18841a6435b86b6 0x37be035845a9bdb 0x1c3a6d8c0751b61)) (q (w 0x7d41354df1875a 0xac43664df38446 0x37de06c869e9beb 0x37e602d810d02a9) (w 0x35426fdc04104bd 0x24945e084ef007e 0x37f604d86470fbe 0x37fe0de810917bd))) (q (q (w 0x13ca700c4a109e5 0x380e6f286a90886 0x6dc02582cb049d 0xb2e0e5817f07be) (w 0x135a1afc35f0a45 0x1f5a291c42117ee 0x1c362dd827d0e1a 0x1f5a5fbc3a512a5)) (q (w 0x11045ed4e058a36 0x72c52949e393c6 0x381e0ea8d0297b7 0x1a7c38689e30ed5) (w 0x278e4e289250012 0x1e5638f87950a5d 0x379466d87990a5d 0x1f7c49284f309de))))))) (q (q (q (q (q (q (w 0x136426d8487080e 0x14ba704c7e112ee 0x37443f04e0b88d2 0x1a4c2974e0d8c8e) (w 0x1a4c4424e0f8f22 0x16fc61488849c23 0x1d8c0368c989853 0x37ea64cc6470fd2)) (q (w 0x379435484f300b6 0xadc1c283f49bf7 0x376c12f823b04f6 0x5fa13dc14d029e) (w 0x42412f88450446 0x322c18780fd029e 0x191c3f58709000a 0x146413d84f0870b))) (q (q (w 0x11bc39e86f50a56 0x10f421b869f0d3a 0x289c4348c1b1466 0xe146fd88590836) (w 0x1fac38487530632 0x24943f087b112ee 0x191c3f487630fbe 0x1a3a13dc0cf01aa)) (q (w 0x322e2f4838587be 0x1c326fdc8af10aa 0x1de425c470d8b72 0x28cc21e84370d52) (w 0x1f8442c841b10d2 0x35432387e90ec6 0x1ce413d82e3019e 0x9ee32387e90ec6)))) (q (q (q (w 0x21a460d85190a61 0x216420d8a27087a 0x1d8c3f087b112ee 0x14c625080d50fd2) (w 0x9ee7068c9904f5 0x1aa439ccdd708dd 0x38564d88e109c27 0x16dc67c427b84f6)) (q (w 0x385e1168173172e 0x14c44348c1b1c25 0x1ec44bb88590836 0x12843f487630fc2) (w 0x97a60dc0cf01aa 0x8ac02d834507d6 0x383460d83eb94f6 0x1fac38486d70e6a))) (q (q (w 0x43c2788cdf09f6 0x13ee32387df124a 0x259213dc27b1c2a 0x2ea41e5835105ae) (w 0x22bc4618855072e 0x29ee0fa832e92cb 0x29ec42b4e1584c2 0x1f2c1d28e151776)) (q (w 0x6e44b2863d0602 0xe94017485782b2 0xbfc5d44a7b8aa2 0x230c40c8855072e) (w 0x19c53d88af129e 0x146c29587d710ae 0x1c2436b827b09b2 0x2f0408480fd0fd6))))) (q (q (q (q (w 0x1ec42a485230fbe 0x215e32387e112ee 0x146c2ad8a5f0fad 0x1f843d887df09aa) (w 0xd7c3884a5f8196 0x194c4cf435f8c2a 0xe9452f835f0fae 0x191c3ef83190c7a)) (q (w 0x21540e4896494bf 0xd7c3eb49659186 0x297c4b2852b0caa 0x1a944f18857029e) (w 0x15246ee85231bca 0x1c243ef827b0632 0x1f843d889770fd6 0x43408180fd0c8e))) (q (q (w 0x22721afcbc10212 0xf2c48c485797a2 0x22bc461885512cb 0x984158823a93c7) (w 0xe941964a5f84ba 0x297c0fa80cb14f7 0x40c06a869d0dea 0x4341af8e0d029e)) (q (w 0x191c3f587091782 0x924524832c9777 0x210c45d830f02fe 0x20225e8c5bf113a) (w 0xe5c5a288410ece 0x126c25280a317a2 0x278c4338e1300fe 0x297c0fa81f91776)))) (q (q (q (w 0x2437a86b30e1a 0x5340a7869d0d32 0xd7c70680cb01aa 0x3f4081810d0212) (w 0x9ec18c8bc109de 0x25dc3f586b70e12 0x191c3ef89250fc2 0x17bc5ec800e80ff)) (q (w 0x4cc09c868f0f4a 0x210c0e582cb07be 0x28e2df8517113a 0x1e441afc4a10e31) (w 0x121c66d852f1c12 0x1f844bb84d909b6 0x1aa402d8154894b 0x10412e46b39bca))) (q (q (w 0x43402d84f313c7 0x1bd40a78a5e9777 0x2eec60d869d09e6 0x1f7c49287eb0e12) (w 0xe025ddc0cf01aa 0x19ec3eb8357061a 0x147c26b85550aa6 0x1fdc4bb87df0a32)) (q (w 0x10f4279430d8fc2 0x11bc6f286a906af 0x22f406a87df124a 0x7e418687e110ce) (w 0x191c70680cf1776 0x1274600430d8632 0x1fa43b1830d0942 0x32c53d88c30c8e)))))) (q (q (q (q (q (w 0x9ec7068bbb03ea 0xc36323807f1932 0x2fd21c0cbc51155 0x2eec53dc0cb03ea) (w 0x326418686471c1a 0x29ec2ad407f80fe 0x101c20588b109b6 0x306a186c7b112ee)) (q (w 0x13c466f8e0d087a 0x191c3ef8925021e 0x191c3f0830d00fe 0x259441e407f84f6) (w 0x78c672818e861b 0x15441cb832d16d2 0x78c529440b8b7e 0x134c0a584eb12cb))) (q (q (w 0x21cc5ddc64514f7 0x1c4203fc27b00fe 0x1f5c13dc20904f2 0x1bd4377851b14be) (w 0x7bc036843718be 0x43c6f2869d0d4a 0x13bc204810d0206 0x10745e8c487124a)) (q (w 0x1c2418c843b117a 0x24942778bc10fd6 0x25dc26c84db0fbe 0x9825fac6470fc2) (w 0x6c0118bd507e6 0x243868bd09837 0x10240868103021e 0x5fa5e8c92509de)))) (q (q (q (w 0x22bc42a8c99861e 0x10ec60d8bd099cb 0xc6426c84db17ea 0x25dc3f587090dae) (w 0x1f7c49284ef0fc2 0xb2a5facbc10c8e 0x9dc11d4c1b8ad6 0x297c5d3820904be)) (q (w 0x210c1878c1a8477 0x8ec5e080fd113a 0x1a7437a86a50dde 0x1f7c49284ef0812) (w 0xc6432387eb0e12 0xa4c1e083f49837 0x2e9c104827904ee 0x26c43498ce48413))) (q (q (w 0x306c104825d0446 0x1a7435287430dde 0x2fd406a814d029e 0x1c243a9807f0632) (w 0x40c08780fd0fd6 0x10245e08109021a 0x191c3ef892509de 0x13bc21d8bd08783)) (q (w 0xb5c5e44bd1924a 0x2f545fac2610372 0x136c5e8801b0046 0x1c2436b831909b2) (w 0x43c3f089770fd6 0x191c3ef8bc10212 0x33960fa832c9837 0x1bd4377843b0475))))) (q (q (q (q (w 0x3540a7869d0d4a 0x43420483c11836 0x2f04277810f0206 0x1fac384807f0632) (w 0xf0632387df124a 0x1c34600849d08dd 0x43c2038de50012 0xb2a386c4ed0206)) (q (w 0x306e44e8843061e 0x210a704c0b70e2d 0x3f41f9889d1932 0x88c5ea8109021e) (w 0x1c24011826104ba 0x1364243870d0036 0x336c3f586d71bf2 0x1f7c3f487630782))) (q (q (w 0x1f844bb84db0632 0x1c245fa4c998c8e 0x2f5464c86470fd6 0x424386801b0046) (w 0x1d8c3ef8319021e 0x37e41e08cdb0fd2 0x136c24387eb0dae 0x191c3f0897709b2)) (q (w 0x2fd4036815497eb 0x2fd632387eb0dae 0x1fa43b184d508b1 0x3266276814f0c8e) (w 0xf026fcc45f0a6d 0x12e264ccbf51932 0x306c104826105c6 0x3f438684691802)))) (q (q (q (w 0x1dd43a184ed0212 0x1a94377823b0ad6 0x43c086869d0dea 0x42429b42098632) (w 0x118c086869d0f36 0x326426b820908be 0x1c243a987df00fe 0x1d8c3f089770fd6)) (q (w 0x3541e086470fd2 0x2fd40a7814d019e 0xb5c67282608413 0x43c1cb81e31792) (w 0x118c6fc470d8212 0x1c2438682088e87 0x53c06586470fd6 0x1be411d420997ea))) (q (q (w 0x1e6c3ce856b0dd2 0x119c18c85370596 0x14187884508d6 0x434084814f0412) (w 0x1c2403f80fd021e 0x3541e086470fd6 0x1e8c29b420997ea 0x119e34988bc8783)) (q (w 0x11ae45c875f1185 0x11ba386c65b0fad 0x1b462a48458a5a 0x1bd4377823a9793) (w 0x11ba5fac69d0d4a 0x257c4574c1b882e 0x12cc0dc853c9933 0x9745d3825e8a7b)))))))))) (q (q (q (q (w 0x33960dc853e974f 0x1914036851502ae 0x1b5c0a584eb09a6 0x82610486470fd6) (w 0x32f452481510f2d 0x6d4125824902f2 0x72c1ef817f0596 0x20f403f887d0c82)) (q (w 0x21c418780fd1bfe 0x16fc1048bc1021e 0x5f40bc8c9e82a3 0x20140da824b097e) (w 0x1a41ef817f0596 0x127428a845b0a86 0x19146f2846f0932 0x21d40a584eb09a6))) (q (q (w 0x121c3f487631102 0x25dc66d84d909b6 0x20f40e586470fc2 0x54427680fd1bfe) (w 0x8240878871061e 0x25dc26d841d0b7e 0x5520a8c6470fc2 0x5440bfc4f308a6)) (q (w 0x1f7c49287eb0dae 0x191c3f0897709b6 0xa240bd81b082a3 0x207465e82c30096) (w 0x2ef41e58ba906a2 0x43c0848871107a 0x16fc1cb864101fa 0x5fe0bf84da8363)))) (q (q (q (w 0x42441e81c90361 0x42418688708363 0x21cc0bf80fd021e 0x25dc3f586d702a2) (w 0x191c3ef89250fc2 0x2ec470841518412 0x6c4439883d10e2 0x1fc43e810f0212)) (q (w 0xe9470841b18412 0x147c3eb83010662 0x1a9435480bf08de 0x220443a843b087a) (w 0x21cc250887d0c82 0x249427984f1082e 0x33c06a80cb00fe 0x191c3ef81b102a2))) (w 0x1518412 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1491011),(4,1805979735667294212),(7,1053962173398220933),(9,1053962173398220935),(10,1053962173398220947),(11,657604719426961424),(23,1139536062668251304),(25,116561924366501),(38,28317776298909169624835092882556359134184931999748),(63,448185073570311969668955021337),(66,7674768869354546274440),(67,14698561690),(68,65894021054730322668830853),(77,548888),(81,569510453078413973664056131614),(91,1270064574955216919),(93,15827531609519291531283),(95,222108194734179),(99,2695489),(100,986386184996552851),(128,1396149973036507155),(154,9150553421901131186296),(157,1053948427489345696),(162,963870386419859607),(163,1053948427489345695),(164,22885113960),(168,3894670828974691033359844486193177),(185,13208364209366676987945),(191,846853755896435892686703214612),(193,564566551308115938458780082324),(214,2072805),(216,448185073570311961972238917655),(230,6235715653377287422097),(231,1040432131183288470),(233,128655813943456),(242,33551602609416438540681262),(246,218259904036963),(247,224307217989731),(248,213861857525859),(249,139104932954300),(257,11363649242107861958661),(258,10773132750418941878276),(259,10773348923201055662084),(260,448185073570311961972239048729),(282,487301631484059930168359232224634370834436),(283,10847144907794660253702),(284,10847144912192706764806),(285,3300910509964962717898521519793856967237222404),(299,70126183859670450447646854),(306,106115154387104),(317,8194816467083355486296141260275716),(319,1806001728584532012),(322,8781695134059420057773),(346,886458763716739078921877053478),(348,1396146124410445839),(349,1040457421293019305),(350,106115489931424),(352,130870278536229392593764366),(357,8486326530506013008022),(362,127006881996969),(364,14905446628855839596585),(367,101552757571491347288137769),(374,130857588760753),(406,103366241058964),(411,76473192193778621430956192),(419,257522661221262928768196198422),(427,188022327001095),(429,1270064577169834011),(431,117571947095157761389420610),(432,130870721258093759498174490),(438,1532059),(448,106115019661366),(450,15973408927),(452,1031430430090764457),(453,128655814009006),(460,9003038032051945513128),(477,1432179870104207390),(479,106115690315806),(480,1837520880809918494),(482,1053948428495978655),(487,13208364209916567396422),(501,51513589123186027438915396377709297671),(514,80273342496835),(517,869294245160321125),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(524,13134644787616005505101),(530,11953940565911115702276),(534,125358554316997),(535,116561924366468),(536,8634103167071704154309),(537,125358554259588),(546,15053002578593220976646),(550,117661570228358),(551,126457663250566),(552,126458200121478),(555,2048175),(560,1544767661094092820),(563,105561505865835),(565,864790642579767360),(567,15053020595190753755202),(569,112709740839044),(571,113809252466820),(573,138554036224207),(574,120406322233476),(575,16711590041),(578,37480722203630075017445425),(581,15053034108739421585474),(583,130306625085600),(594,62642384582627016844557253975734386692),(615,1031424932129874068),(616,981902380739747986),(622,27808430103891370167140360),(624,118761551593620),(626,73752444949314401467441285),(628,1139540462594072724),(637,2454429084098610541974714692476953),(641,977398225181523992),(642,8560113505701406646407),(648,1116976830227726456),(657,107606942200102012205047885),(659,206716307021865),(664,4203859267259027951466140631726967563120484373),(670,14496178209),(674,118211460210841),(677,186922681524277),(679,15436906723),(689,1062977070777794724),(692,3136252770294190981140),(699,70126220951341722831732870),(700,131407277514886),(701,1121527164670107874),(702,118761550553109),(734,139104127295679),(735,235),(736,1396198901773951014),(737,1130537659036631188),(739,11437274089915626545177),(741,1639370194458083372),(742,1639378441399271468),(751,1135037413527748780),(754,201218077802574),(755,201218077605934),(761,1062977069301235887),(766,1139544861848379582),(772,130857454837965),(780,7261835529744121302002566739337252),(807,136904768684213),(813,1819522427433730106),(819,9003029041897000100018),(821,13208413748962578186278),(822,16711999714),(832,139103590424749),(834,16980476092),(835,11363577188362718978073),(840,1126030764431302828),(844,1751936540138848260),(845,1121531005711491109),(846,1769950938648330244),(847,1787965337157812228),(848,3837337145231918268424),(849,15237235799160585879571),(850,1823994134176776196),(851,3318039),(852,1842008532686258180),(853,229254349103172),(854,229254349103124),(855,3547445),(856,1860016886029533206),(857,8296198800612104747845613456080900),(858,3350799),(859,3547409),(860,15384809751750262292499),(861,1751958533056086060),(862,1769972931565568044),(864,3219733),(865,3252501),(867,3318037),(868,163424406791147737239764647940),(870,262470492037476332793191841836),(874,3514649),(875,3547417),(878,3318043),(879,3350811),(880,3383583),(881,3547423),(882,3350817),(884,3219749),(885,3252517),(886,3285285),(888,1769677),(889,3186983),(891,3252519),(892,3285287),(894,3350823),(897,10957658747848140128288),(898,3481897),(899,31435023104310517017395208),(900,3547433),(901,126941269622481847775969294),(902,124836496402922255510093874),(903,1783483730447679532),(904,14905230450026009223186),(905,1819512527466643500),(906,1842030525603495980),(907,124826092160020613624643610),(908,14352044320389790793794),(910,14499618272979467206722),(911,14794766178158820032578),(912,14942340130748496445506),(914,2531609),(917,12581062294478367522841),(918,1481701871268839432),(922,3547447),(923,13208413748962577801223),(924,8276064955299438619168494907392066),(925,32038895686789422668677150),(928,3350845),(929,192420910833694),(930,8412674679793524318368),(931,3350847),(932,6752269527285920596103),(937,3547457),(938,3318097),(940,906280311455140562511805857838),(943,16980418741),(944,3481929),(945,3514697),(947,106115489849489),(948,229256362475570),(949,14610298737421724516418),(950,1801508028924248122),(951,1837536825943212090),(952,3318109),(955,3318111),(958,1535784104560877606),(960,3514709),(962,3800484190580992409622),(965,106115020202144),(967,80273342496875),(970,37480611536681379444654146),(971,756685010740740136),(975,1026900988382969956),(976,954843394345042004),(978,864771401797632064),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(984,3416421),(985,257522661737870855769774653481),(988,1616849445528829960),(990,3449191),(991,3481959),(994,16980336821),(1000,684627416702812184),(1002,16711999641),(1003,227057339220018),(1004,810728206269186100),(1005,8412562073858579103892),(1006,139102919524565),(1009,28253823080),(1010,12953321631),(1014,16711876777),(1015,1387163114612752404),(1016,881506399244266231986032812052),(1017,120411020517511),(1018,7084373967159050666048),(1019,3416445),(1020,107598382910851808959569961),(1021,126034354072493372836585513),(1025,16979435581),(1030,1117020816129425449),(1031,51177427936563469212387987540404125700),(1038,125906363785389),(1043,127005338443912),(1044,51177427936563469212387987541813526534),(1050,1139516820744765464),(1053,1031427681311695017),(1058,1010196854899861889354893475906),(1059,711649014467035166),(1067,1139516263136411678),(1068,12101519022650443505689),(1069,1053959422941216942),(1070,128655813959833),(1071,1117012568181407864),(1072,31133566403654604560826376),(1073,1139540463802179753),(1074,1031423831812808851),(1075,1878069770868924493),(1076,229253879308365),(1077,1139541013557993655),(1078,1035953266741813289),(1083,10957852425724613115940),(1094,887309742174822532),(1103,127557309161648),(1104,9150409303414520447096),(1113,11437373174605322534943),(1119,981897982156210240),(1123,8560329705973257527465),(1125,1544768760739938326),(1126,1031424932129833108),(1127,1139548161054711981),(1129,4464580473187864035348),(1130,201218077605927),(1131,8523359645637123842215),(1133,1116972980930379896),(1135,1053942930065424534),(1140,981901280825409620),(1146,981902380337037398),(1151,139104597344356),(1158,4464580486932766040089),(1160,869298644079460476),(1162,188023401332823),(1163,12148121733),(1164,104465887043734),(1165,103366241099909),(1166,779213455983067284),(1167,128655814025388),(1168,11363577188362450542617),(1169,1098984424098644121),(1170,3383639),(1171,2810185),(1172,3383607),(1173,18740379517029239962648584),(1174,25691961310803128658108438),(1175,1139540463801786518),(1176,1071984270166614182),(1177,10330568524683647590420),(1178,1949907),(1179,16980582569),(1180,1761433),(1181,2810137),(1182,3468379734761185419284),(1183,3468379716618840883217),(1184,1396149973036736534),(1185,11437373172956055117855),(1186,8486475169637500305542),(1187,16980476117),(1188,1540278906014588959),(1189,1067452076055625780),(1190,134702322122872),(1191,1134995625105424414),(1192,139103791849648),(1193,16980541628),(1194,16778797231),(1195,2810197),(1196,1130537661184376980),(1197,977373488384475176),(1198,16980082869),(1199,16980123829),(1200,188571948974100),(1201,16980025517),(1202,1117010369560715416),(1203,14430150806),(1204,16778797215),(1205,2941271),(1206,14496825489),(1207,107598235332395620796637225),(1208,100616455315606),(1209,100617260621974),(1210,126455112474729),(1211,3416405),(1212,1139538264443338948),(1213,7084351412871190749207),(1214,16980582616),(1215,139104597409980),(1216,9261116804849248575636),(1217,1053948428160475305),(1218,70728064121716407192961172),(1219,9187541525778134745284),(1220,1387138925356941332),(1221,136905640345652),(1222,16980418748),(1223,139104663568436),(1224,824256599686299783),(1225,846776247359185044),(1226,129757942775983),(1227,1035926876180766772),(1228,855784545856962695),(1229,106113543618702),(1230,129757875667113),(1231,16980590773),(1232,84122639433780),(1233,1053947328648847525),(1234,3416373),(1235,16980222140),(1236,2793781),(1237,3136252766445698842644),(1238,2924885),(1239,31435797993682745161973780),(1240,2072757),(1241,139100503318676),(1242,128655679742124),(1243,810736453880905780),(1244,963858841211682880),(1245,83572547723273),(1246,120411020517526),(1247,1139516271324741790),(1248,16711868585),(1249,1032544755960121346228140548133),(1250,3383655),(1251,2941285),(1252,139102919516314),(1253,20737630312),(1254,986376289995899022),(1255,16980476083),(1256,16779010195),(1257,16980123831),(1258,106115624149152),(1259,2007230),(1260,139101174366361),(1261,2531625),(1262,972870438983245957),(1263,2072814),(1264,15348794508416570376279),(1265,89464347894028006462652423),(1266,139101979844796),(1267,1139539361270243502),(1268,1387141674270367780),(1269,1121496924677243028),(1270,16712007893),(1271,1477295583722520584),(1272,1535784652907266116),(1273,137453652033695),(1274,1098977826827305021),(1275,1396149973036736550),(1276,139103925936302),(1277,16443564239),(1278,73753108896977124009885844),(1279,3514711),(1280,2810167),(1281,139100503318675),(1282,89464348029142593159110694),(1283,8633932011042128601238),(1284,139100503318661),(1285,9335151503865624019122),(1286,128655813959840),(1287,16980582632),(1288,1026926273861558336),(1289,869299193499615293),(1290,12544925484194460246084),(1291,130857454665901),(1292,2007278),(1293,9002984003701568995476),(1294,1540278906014343187),(1295,16845750444),(1296,3210048751039303434262),(1297,1071984268556165296),(1298,130857454665777),(1299,186923755470933),(1300,16712007861),(1301,16712007909),(1302,106115489980583),(1303,130857723297873),(1304,76171108339870595208839340),(1305,12101519014403300991001),(1306,855786744276312214),(1307,1026919676791791668),(1308,1026920776303419446),(1309,1098981675453816996),(1310,8634116660276118233255),(1311,11363577185613537116185),(1312,1540287703248216083),(1313,886458763938104537795170590758),(1314,12101532525202183102489),(1315,1053948428361834670),(1316,128655545508014),(1317,864795044452089920),(1318,14698561695),(1319,9335151507164830122148),(1320,32644834507279763107266628),(1321,1117010369560445080),(1322,122407650373614628820762655),(1323,1098977826827509908),(1324,11363577184513824161817),(1325,8781704148955860033681),(1326,180875367579668),(1327,6004321182859828938078344638955526),(1328,92368640614409),(1329,9335097462319832473764),(1330,2793753),(1331,2810165),(1332,31133234447846164322787348),(1333,154487222747158),(1334,3210048751038095368212),(1335,16979976351),(1336,15975263202941212065817),(1337,3394583733124747935764),(1338,154487558414356),(1339,13208364209916567371863),(1340,7895855029175781105673),(1341,1116998816299130905),(1342,1261089811427696662),(1343,11437274089914821238809),(1344,16980492478),(1345,6715326459403781218327),(1346,1265540635704983572),(1347,8560320698775009263749),(1348,10330415389651463372805),(1349,10920927384338228887560),(1350,104465887043719),(1351,2941225),(1352,186926976696405),(1353,53199193175658590463164552),(1354,15973441695),(1355,113260906021007),(1356,16712007833),(1357,1400652473018236948),(1358,1044962122310688903),(1359,9002835366219214913669),(1360,130857454641328),(1361,113260906135695),(1362,10920940892388331929625),(1363,16712106197),(1364,16712106213),(1365,16712106199),(1366,1026937271394050132),(1367,13208364209916567396439),(1368,2040021),(1369,16712106215),(1370,963857191877664901),(1371,1873554624960036872),(1372,16711868597),(1373,120411020517574),(1374,9150553435095270719608),(1375,8633945526239661129876),(1376,16778797239),(1377,3468402264857574031380),(1378,1053948427959181472),(1379,846774048335855764),(1380,1769679),(1381,12581165904211053658180),(1382,12544812896396356616212),(1383,31435871780660139646042134),(1384,14647012062339038109700),(1385,128655813902510),(1386,12544812889799286751252),(1387,109413689344135),(1388,32644834507279762436161544),(1389,16711999704),(1390,1544791851490902024),(1391,8781695141208258961583),(1392,10330568524683177787400),(1393,972869339471618183),(1394,73752444805181622010978437),(1395,9261364533069014925476),(1396,881489779466072385641662685252),(1397,14497210528),(1398,69520245214845787398537369),(1399,1071983720075149383),(1400,1026940575633997924),(1401,100617259638807),(1402,107599010100150316762169380),(1403,124523971574755124671184932),(1404,869299193432563872),(1405,71937838568131166416920721),(1406,1139544858761273492),(1407,959382732328190084),(1408,1044962122310148135),(1409,1040432131183337631),(1410,544992735825420358),(1411,9224227824150620029087),(1412,106115154460838),(1413,9297717489193711812632),(1414,846779545021571220),(1415,105014636109975),(1416,139105000005820),(1417,968361891083763848),(1418,1765463286771990558),(1419,124807187701924),(1420,127008962560166),(1421,2048231),(1422,124806717800596),(1423,73752924623199418436657316),(1424,12101532530699741241361),(1425,1139540463466348708),(1426,31435871731106798842986518),(1427,13208364209916567281702),(1428,32040039506528530462162974),(1429,9224227821401236897926),(1430,1031423832416747653),(1431,16778772591),(1432,131403921899695),(1433,139100503294127),(1434,100617462079638),(1435,76473819410093227761827990),(1436,13208364209916567396390),(1437,9003029036947452944562),(1438,1053942930266751126),(1439,846767450393575557),(1440,188023401275414),(1441,1612345298226176038),(1442,106115154485398),(1443,1139539361270259893),(1444,12101532542244747280389),(1445,16711876789),(1446,959376134184804486),(1447,73753108896977125284954260),(1448,1139539361538744494),(1449,1071984270167023814),(1450,1139539361538695328),(1451,869295344537821334),(1452,1556652),(1453,2048063),(1454,170432557146134),(1455,100617461948569),(1456,128658364006559),(1457,9297978755151536250903),(1458,128654538801311),(1459,1135032458745126981),(1460,125355601207437),(1461,1121499673590669476),(1462,11437373174605322436639),(1463,1026919679208005684),(1464,1135032458745421929),(1465,1053969318680010888),(1466,26296534923593984560586772),(1467,6752319063033396625460),(1468,1040457420756091049),(1469,127008761110697),(1470,127008962437289),(1471,1098995421160833093),(1472,229253879201812),(1473,16711868629),(1474,2150190453584585897409895756611588),(1475,2072766),(1476,1126003273486475423),(1477,1531292598890307652),(1478,137453652074655),(1479,139102919516319),(1480,869294794445602832),(1481,1396149973036482579),(1482,869295345343127702),(1483,1396163716931960851),(1484,10330559504839942021139),(1485,27808430045344575414018068),(1486,108202698242201285109932073),(1487,19949194593122984313012228),(1488,4464580457792821952520),(1489,12619050184275554590728),(1490,129757941997617),(1491,6004316231099598000573751083728900),(1493,7969808679346279424133),(1494,11437260579116744433689),(1495,127558852673712),(1496,16980041887),(1497,106115489988767),(1498,37480722203628425615786028),(1499,107598382910851807147368453),(1500,32039854998555396720312336),(1501,869261254375153689),(1502,1098981675453816980),(1503,2072807),(1504,544992735825420310),(1505,1603340298196131876),(1506,12953510069),(1507,886458763716739087169086742566),(1508,10330568530181809758233),(1509,137454457176239),(1510,26296571794562482562048004),(1511,13208337187768711176199),(1512,37728311665467396004192060167215103774492339658756),(1513,13208337187768912715823),(1514,10330559509787811454981),(1515,3088741),(1516,1679520),(1517,1117010369560436888),(1518,139102651064516),(1519,4464580457792821968916),(1520,4464580457792821968904),(1521,16980435134),(1522,1396220891536703526),(1523,13134568226422474448964),(1524,13134550210374361849892),(1525,100617462005910),(1526,13134550210374026240036),(1527,1139514071965794452),(1528,37480722140567033904218156),(1529,99514124689472),(1530,3300651863796856685990537217635618789364121604),(1531,16980541621),(1532,1892542),(1533,7121267469050297368606),(1534,1032535084037082625523725967380),(1535,881489781753752353368714264644),(1536,12101532530699875459097),(1537,107599010100150315084259364),(1538,1261030437799796756),(1539,89464347758918367367462917),(1540,7969961801733610045575),(1541,89464348029139843910148101),(1542,18135842874288826065534996),(1543,257506036793989633953746812936),(1544,100616455241875),(1545,127558852591782),(1546,105565263986752),(1547,128655813984433),(1548,124808865546388),(1549,123314344715806503187554370),(1550,11437229051169768464409),(1551,2072783),(1552,24093073512),(1553,855784546460942375),(1554,1044962122311065775),(1555,15705055404),(1556,824258248886419496),(1557,10921224649951181832200),(1558,31133566412661804285370376),(1559,1265568675265019912),(1560,13171443665532405186568),(1561,10330469432297236119560),(1562,117110941868213),(1563,89464348038150891455676424),(1564,9335183041156771053688),(1565,13208332683068297371689),(1566,139103925870751),(1567,16980041909),(1568,1044962120431952038),(1569,118761685926023),(1570,130857454854342),(1571,2941239),(1572,11745460383),(1573,128655545507999),(1574,19647073881740212246355976),(1575,3800484190578979160089),(1576,257506036793998641153001570312),(1577,15503704239),(1578,10330568530181138620424),(1579,13208724497886757011494),(1580,118211593429015),(1581,15385071003414905503812),(1582,106115489857681),(1583,56826646987983072070380302455355416580),(1584,5030626911290534863811967796322424),(1585,16980287693),(1586,16778649759),(1587,3456759802610970310560007358970267057571020804),(1588,7895918079571503816727),(1589,4706088535477877643381044008779910),(1590,419243330046222858619203263263967698673670),(1591,11437445226701466550279),(1592,13208337187768711651407),(1593,127005875388591),(1594,15089819494550180372486),(1595,855784546461147305),(1596,7221260807318735326679160785797124),(1597,262463237744553761983627837444),(1598,131407076188294),(1599,981886983952621719),(1600,136905573982361),(1601,1071983720075174054),(1602,62265583384414002768642182),(1603,66194592298161547586437254),(1604,16980582553),(1605,15503646879),(1606,16980590821),(1607,16712106137),(1608,117661771554950),(1609,1044961020786090148),(1610,128658364178609),(1611,12101532542245754421256),(1612,869294795788353590),(1613,16711983320),(1614,16711983257),(1616,972895731106373785),(1617,16980082861),(1618,8781695141205171814550),(1619,118761685434515),(1620,8412679160296561352741),(1621,1540282755446136863),(1622,2150158272886700134584118252052486),(1623,972865490711117959),(1624,127558852821190),(1625,73753035317174659844440212),(1626,855782345155928198),(1627,73752887527039391577047172),(1628,9003056068993060610221),(1629,9003074085041173471396),(1631,108205871442513916022530135),(1632,8486358058452854882472),(1633,2040037),(1634,16980541633),(1635,247607956756593339174915981316),(1636,12654934865557425012774),(1637,128655142830252),(1638,3837377684775725465620),(1639,463926292660912148),(1640,227054990180374),(1641,16711983273),(1642,1855540226450571272),(1643,32644834507279763442794516),(1644,125906229543045),(1645,1531276106215890964),(1646,3837386693624247648276),(1647,1540278906014588953),(1648,1556659),(1649,12282224790),(1650,1769505),(1651,3088695),(1652,15385134050507932082197),(1653,1387141674270367764),(1654,14497095833),(1655,3468379729263694389268),(1656,1769625),(1657,1556655),(1658,16980582615),(1659,855780147206545558),(1660,262470492037476332790507159556),(1661,27649843304),(1662,12101532534548837556292),(1663,1769665),(1664,1544752266052026388),(1665,1310865),(1666,118211594100886),(1667,93698872323617310477033496),(1668,1031427680908943508),(1669,118757524684948),(1670,1477256001303920708),(1671,810740302977540228),(1672,93091900179186579986096153),(1673,1695934),(1674,14497210521),(1675,1914087020935282696),(1676,1053941830486581393),(1677,954847243642388564),(1678,1067452079008948356),(1679,16712007895),(1680,14295498905),(1681,14295769241),(1682,3210048738393241862164),(1683,4464580488032411901977),(1684,4501446939737518915604),(1685,15975272215088604815391),(1686,11363649242107862130708),(1687,8486470663288824971398),(1688,16711876821),(1689,1044931881915957381),(1690,16980418753),(1691,16711852185),(1692,136905574121687),(1693,130303739035796),(1694,13245217146973293191193),(1695,1704129),(1696,127558852845766),(1697,589330189420618157237992784041),(1698,1769631),(1699,51177306242105847302383458256748167174),(1700,247617931981227830882779701269),(1701,2040039),(1702,16712106153),(1703,16711590057),(1704,19949194593124084025966596),(1705,1261025489527685137),(1706,604186074354943536044875022504),(1707,138003206561927),(1708,1581215),(1709,2150158272886700103058918511525892),(1710,981897982155882520),(1711,1139541563313414316),(1712,1860038328989442073),(1713,1022421581635739802),(1714,9335178535359999369390),(1715,118210789040281),(1716,1697904891965882375),(1717,1071983720074371111),(1718,3468379733113528819743),(1719,11437373172956055117849),(1720,1031423832416788613),(1721,207264116547604),(1722,117661570228361),(1723,8560104494653659848837),(1724,529893651406141811864989008023),(1725,13135149190774271000612),(1726,792717656788680840),(1727,544992735691186196),(1728,10330361346455935025169),(1729,36573843357957120254713887),(1730,1071983720276967590),(1731,136903627546777),(1732,130306356584580),(1733,9334917296341552373918),(1734,89464348029142593159110664),(1735,2072639),(1736,4464575970687882534953),(1737,20871848040),(1738,11474370266987869519910),(1739,1098994319703179412),(1740,257522661221262928768196198431),(1741,972865490711109768),(1742,11437445230550093045801),(1743,93695551328666361425813529),(1744,10330316306611169271816),(1745,10330559516384411435016),(1746,89464348038150891925479432),(1747,463926293265309734),(1748,7969952794534355206277),(1749,2150170654704944627616125928456236),(1750,12101532543345400348740),(1751,116561924366485),(1752,761196308224721029),(1753,1860034479557894169),(1754,1697904892972556313),(1755,2150190453584401461496005454520324),(1756,16778715295),(1757,1072180899449401205105204060198),(1758,10920940892388331913241),(1759,31133566511758590756814889),(1760,227056064061462),(1761,1387199398966370324),(1762,1878047778421514265),(1763,11363649245956354228265),(1764,186923755413524),(1765,1531279404347858969),(1766,11437841561061196996633),(1767,1387141674538803236),(1768,229254953082900),(1769,1878056575655387161),(1770,14905203422929881440260),(1771,1531292599561445461),(1772,3991977687542609296293890848450006720660520964),(1773,89464348029149190027550728),(1774,107598235323386772274356229),(1775,108203325431501441642864647),(1776,12101532530699741241369),(1777,17613609726801645310645872814238875652),(1778,15089828501747556081668),(1779,1949759),(1780,12617964789823162097671),(1781,15089756444154457636868),(1782,134702926586006),(1783,12101532530699875459089),(1784,119687567144360528807575596),(1785,792726452276879397),(1786,2150158270771006118241827769647143),(1787,119989023840511190087385094),(1789,1135034108012314654),(1790,299612925046751734498020466692),(1791,36573843357958767911313428),(1792,1540283305202147350),(1793,1012738319093439244299231444996),(1794,1860040528415645746),(1795,1302673),(1796,68627115223989084413959222400227983383),(1797,1567320846287626316),(1798,544992736295165972),(1799,14315218387886854996033),(1803,32704555890997843541900107150508521062232009785348)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755182,get4 s2755182 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755182 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220443a87191c1d 0x21cc49284f30942 0x2fdc442430d8a32 0x54426b830d0a5a) (w 0x25dc03f887d0c82 0x24940d884f10fc2 0x1fe10486470fbe 0x13ac269864512c9)) (q (w 0x1fe5dd807e82a3 0xca20d8c973107d 0x27e44c642098cf2 0x16fc15788b91186) (w 0x2ea62e78b22861b 0x88c1a788a7115e 0x1c4c18682d9154a 0x146c3eb8301060a))) (q (q (w 0x105407e852f08da 0x2fc36b86b30f32 0x297c0fb81f50d4a 0x114c34e86f50876) (w 0x13bc204810d0206 0x2f440878487124a 0x1f844bb84db09b2 0x191c3ef87eb0e12)) (q (w 0x119c62f430d9782 0x383421b830d0a56 0x1f7c49284ef0812 0x25dc26c84db090e) (w 0x226a186c6470fc2 0x119e443883f1762 0x1ace1c1827f0e7d 0x29641948305051e)))) (q (q (q (w 0x1abc1f988bd1112 0xfce15886470fd6 0x1cfe44486770651 0xca45e8cd03100d) (w 0xfcc39f81c107de 0x2f5412e82610372 0x136c186801b0046 0x1abc38486d709b2)) (q (w 0x191c3f089770fd6 0x6c43138db8861b 0xc3406b8887107e 0x2f04084810f01fa) (w 0xa5c2e6430d80fe 0x294a1f9c329052f 0x136c22981590372 0x52c27584d30c8a))) (q (q (w 0x1f844bb87eb0dae 0x191c3ef892509de 0x64c0bd8c168e7f 0x78c44d839f07fe) (w 0x16fc41f88870796 0x2fde21b846e97ab 0x317e44b84090a56 0x219c62f8a3709ad)) (q (w 0x2d5a62fc9770aa2 0x2f5462f8ba70446 0x35c0a78887107e 0x1a94377873f0196) (w 0x1fac38487e11bca 0x434081810f01fa 0x13bc2048bc10212 0x40e32387df124a))))) (q (q (q (q (w 0x136a0a7c46d0a5d 0xc3408180d5083a 0x1fc32387e112ee 0x145429e81588207) (w 0x13ac276806d1802 0x2494269817f0296 0x11b60848466861b 0x25dc3f487630619)) (q (w 0x1f7c3f586d70fc2 0x1732186c6450c8e 0xc34081453d8f96 0x13ec06b846c861b) (w 0x11b429884f288db 0x222c32387df124a 0x1a94388446d81ae 0x11b6349846c89f7))) (q (q (w 0x191423689651111 0x35c0a584eb09a6 0x19744a5867e88db 0x14c6449889b0c72) (w 0x222434980d708da 0xc3403f80d70206 0x15bc52f41039776 0x1b3435e84a70dea)) (q (w 0xc3612e82610562 0x2214180837b11a5 0x3832236cbb112e6 0x11b443846bd81ae) (w 0x20f40bf80fd021e 0x1fac36b88731bfe 0x21bc06b87df124a 0x191c3f089770206)))) (q (q (q (w 0x75c529446d80fe 0x11b40bf8109107a 0x1fac36b84eb09a6 0x21bc06b87df124a) (w 0x191c3f089770206 0x1fe322814b00fe 0x11b641089b11071 0x1c464118bb11035)) (q (w 0x206a39fc1150226 0x16fc59e494b97b6 0x2eee1d087da96af 0x1f6a5eac3090e25) (w 0x8ea3edc0eb072e 0x1c643b586e70dee 0x327e0f08d0298bf 0x3ac4d94cbd8ffe))) (q (q (w 0x1f5c19d8ba69bf3 0x1b9c37e823a9c1f 0x317a0f8c1f103de 0x2e40f887d70a36) (w 0x146c7074c5f97ea 0x1a9423781ef0dde 0x10ec62f81150d52 0x121c04d843708a6)) (q (w 0x1c245e0841d007e 0x1f7c49284ef0fd6 0xc3c5a74c5f8c8e 0x22e444e864101d6) (w 0x33e25a7c5bf1112 0x136a707c41d086e 0x1f844bb84d918be 0x317e03f8e0d0c8e)))))) (q (q (q (q (q (w 0x38460d68693121d 0xc0470889231179 0x225c47e87d70c82 0x317c2dd85b91066) (w 0x191c3ef807f1c1a 0x230c6fc889c98bf 0x110411486cc9bf3 0x38361ac87d68883)) (q (w 0x20d641088351071 0xd320edc1db0fb5 0x37e441247db879a 0x384e0ed88349bf3) (w 0x16fc59b4df99bf2 0x38561258582966f 0x982603c019180d 0x30aa70cc019003e))) (q (q (w 0x37f41a78019003e 0x2f0407e889d061e 0x30ae32387eb0e12 0x386e2a084b308b9) (w 0x210c0e88dfd0032 0x13544128c2b1956 0x1f7c49287e90ec6 0x2fac4574c2b8c8e)) (q (w 0x117270fc6931c3b 0x387a5dcc4371772 0x7c12e82231362 0x2f0407e8dfd0032) (w 0x387e32387eb0e12 0x215440c81d11a05 0x16ec2dc87d69c43 0x14b42958bb91c47)))) (q (q (q (w 0xcec4d88cbd1c42 0x7c70c825d05c6 0x135404d8dfd0032 0x1d8c3f587091782) (w 0x387c65584ef0fd2 0x30ac32387df124a 0xca25dccc5f00fe 0xca2655c1f706f2)) (q (w 0x2fd270fc1f7051e 0x1fc25fac0210836 0x5921f9c1fd07e6 0x200c3fd4e2583d2) (w 0x2d544534e278ff2 0x10ec52f4b558b7e 0x1bdc52f4e2988a6 0x110612e870f0882))) (q (q (w 0x24ba715c1ad1471 0x21ae2df88fb10d6 0x2ea620a8e2b1752 0x2424716c59f1a81) (w 0x14ac5d48e2f9206 0x7d40fe843b1c1e 0x1bd47148435090e 0x1c2407e809b0d3a)) (q (w 0x25dc26c84db0fd6 0x2494277803f0fc2 0x38c65e086470fbe 0x38ce4538bb11099) (w 0x4c04f4e35931a 0x6dc25d84c3097a 0x17c40e885bf0a82 0xf7c346868f0cc6))))) (q (q (q (q (w 0x38d4457883910aa 0xc940fe83710cee 0x3f41838113064e 0xac41f886b2813f) (w 0x98418286771c3e 0x6c193832904ba 0x136c04f8e3103f6 0x1abc3f0897709b2)) (q (w 0x2f0432387eb0e12 0x1f6c70888bc813f 0x388c3f8830111fa 0x1f7c04f85b51156) (w 0x1fac3578bc101fa 0x27e32387e10f62 0x14bc3c884370e31 0x1c8405f46b3890e))) (q (q (w 0x1f5c3edc4370876 0x384624386b30ce2 0x10dc3ed87210e19 0x1fc04f8c5e8e1b) (w 0x21ae43588a6813f 0x1f5c3298e2f191a 0x1a4c21a843b1a92 0x3f43ef81fd063e)) (q (w 0x21aa70fc09b0c8e 0x2c64484486b835a 0x88c4358e2f9206 0x1a4c18282d904b6) (w 0xdcc28d876e90d7 0x352443583230fae 0x1abc38487df0876 0x31d421a86470fd6)))) (q (q (q (w 0x1a4c06880d90d4a 0xa5c3fd486b8136 0x387c4358bed0aba 0x191c3f087b101fa) (w 0x26c01f8c750f96 0x53a14bc69309aa 0x1e64349829708ca 0x53e04d803f18ea)) (q (w 0x357a14bc39f1139 0x16fc4da44658b7e 0x14b4295876a90d7 0x10dc6afc697136b) (w 0x36463a87fd0d3e 0x22f270fc09b01a2 0x16fc41988ab10ba 0xfc0a78e1f1c63))) (q (q (w 0x2ea43498e2e829f 0x196416c825f0446 0x352420b876b0fae 0x1f7c21b843b08a6) (w 0x10d432387eb0e12 0x1a7c07e831f03ea 0xfc06c80d10d4a 0x25dc0a784d70136)) (q (w 0x1c2471486470fc2 0xfc34e86f50fd6 0x135c04d80d101b2 0x191c3f08977029e) (w 0x23f40d6890e9753 0x135c20d86931752 0x1f7c49284ef029e 0x191c3f089771782))))))) (q (q (q (q (q (q (w 0x1f5c32a86969753 0x10dc6a484170ed6 0x34434f8697863e 0xfc63a87fd01b2) (w 0x13bc0a784d70136 0x25dc5e087df124a 0x2ea471886470fc2 0x20bc42e88b89753)) (q (w 0x38a270fc5bf114e 0x1fac384869d0dea 0x1f7c49284ef007e 0x1f844bb84d71782) (w 0x3645d4809b0c8e 0x2494277814f01a2 0x2ea63238bc10fbe 0x2ea26e7c3771b9d))) (q (q (w 0x13bc0a784d70836 0x27c5e087df124a 0x191c3f0897700fe 0x2ea65dc8530829f) (w 0x2ea426b80211aa1 0xf940a7807f0136 0x1f844bb809f0d26 0x1f7c49284ef007e)) (q (w 0x1c3a717cbc10c8e 0x35421d7c3af076a 0x1fc6a8c09b003e 0x13bc01f809f029e) (w 0x2f0432387df124a 0xb8c6be88069c6b 0x97412d805505ae 0x17a42c382231546)))) (q (q (q (w 0x151c2a48c1f112a 0x221c44d855b1762 0x1fc5dc84d51042 0x1a4c1f2814f013e) (w 0x1f843d887eb0e12 0x1f7c49284ef086a 0x289c71a8e2f0c8e 0x191c3f089771c5e)) (q (w 0x10ec2298bf49773 0x13bc01f8d5097eb 0x2f0432387df124a 0x1bdc3fe8d5e9aa3) (w 0x10dc21d8a5f0dfa 0x30ae61588888dfb 0x37f471880190df9 0xfc3f587090136))) (q (q (w 0x191c3ef892509de 0x135a37ecd511782 0x2c404d86fd17ea 0x1f844bb87eb0e12) (w 0x1f7c49284ef007e 0x27c03f8bc10c8e 0x382a04fcbb9029e 0x2fc702414f88be)) (q (w 0x136c0fe84871c1e 0xc0c711898909b2 0x95422e46fd8876 0xeb42418bb993ee) (w 0x1f5c28d876f0a5e 0x1e6418181fd1a92 0x8943874d5189aa 0xde41b98e0584b6))))) (q (q (q (q (w 0xfc6181832307e2 0xec411282b90581 0x383c32c804d05b2 0x352426b87d7082e) (w 0x10ec2f286fd1aa2 0x1f844bb8735086e 0x1f7c71187e90ec6 0x1abc35487d30d4a)) (q (w 0x7f418186470fd6 0x8b463342b983ee 0x1a4c15c83f08bcb 0x388c3f586af0e12) (w 0x1a7c32387df0606 0xfc61ac876e8573 0x26c6af4c678a36 0x1f7c1818e2300fe))) (q (q (w 0x354621b87fd0c8e 0x89414783590e1d 0x97413083230fae 0x289c2298697017e) (w 0x10ec37e8d5109ae 0x25dc3f586af0e12 0x1f7c1818e230fc2 0x1ff4352869f0c8e)) (q (w 0x1fc04d82b90d52 0x262215cc11d022a 0x381234bc0d903f6 0xc8c1bc837305b2) (w 0x9544fb46fd8606 0x120c1ae8bb89aa3 0x135428d852f0ede 0xacc12f4bb98f32)))) (q (q (q (w 0x1964026822513ee 0x135c229841708de 0x10dc18181f71772 0xa3c22982608cb3) (w 0xd64633838309ae 0xd6618186590646 0x26d432a8c1b09ad 0x388c6a487d706b2)) (q (w 0xd6621b873d0606 0x1fac35786970571 0x2d8442642b98c8e 0x37f232cc5bf11f6) (w 0x13bc15c8c5f00fe 0x2f0432387df124a 0xf945d4473d813e 0x2ee65f988969753))) (q (q (w 0x1cf40108ba909ad 0x249427782b918be 0x1f844bb8bc10fbe 0x15025d4c09f0c8e) (w 0x11b45d48c2b03d2 0x1cf401084d700fe 0x249427782b918be 0x1f844bb8bc10fbe)) (q (w 0x1c525d4c09f0c8e 0x1f5c3ba865705be 0x14ac0f6846f0e3a 0x12cc2418ba9136a) (w 0x1fc04d843708ba 0x135c70c87e90ec6 0x8943f089770042 0x97419d8e23045a)))))) (q (q (q (q (q (w 0x7c3f587090032 0x13bc15c8c5f0e7a 0x191c3ef8bc1124a 0xb8c1c34ba9813e) (w 0x1d043aa87170972 0x12143e587c90a3a 0xe1e14885cd17e2 0x19e436686df1c11)) (q (w 0x11741c38dd70e72 0x184c14884d7086e 0x2ea46ee8bb717da 0x89419e833b1c46) (w 0x7c70c825d09ae 0x317c39e80190042 0x24943b184ef0572 0x46c38489770f62))) (q (q (w 0x1fac3f087df0fd2 0x26c04f86471782 0x3834192409f80fe 0x1f6c70783070e1a) (w 0xcf65aa88b88573 0xc1c35487cb07e5 0x16fc09d43878846 0x38cc29a87948277)) (q (w 0x37ba1f9c1ad11fa 0x340c2a088190966 0xfcc41c81dd090b 0x1e521f9c09b09da) (w 0xae2309c1ad11fa 0x184c48782b9887a 0x26c1f984f30942 0x1f7c49287eb0d5e)))) (q (q (q (w 0x121c66d87e90ec6 0x1f844bb84db09b2 0x6b471943f38c8e 0xd4c025824e8c27) (w 0x1a3c31385f10bd2 0x370c591404b8d1a 0x19e62e7898d06e2 0x17c42fd89f90d09)) (q (w 0x20bc0ee89df0a82 0x10f4707470d8b7e 0x6b43864717882e 0x13cc08c8c748e1b) (w 0x34420b871708de 0x1d5629a85330e7b 0x4a41ef804b036d 0x20642598b208097))) (q (q (w 0x21543aa8d030a82 0x22bc48781dd0096 0x26c386804b9072 0x1d8c3ef89250f97) (w 0x27c1f986470fd2 0x1dc40a743f380fe 0x2fb42e68bb50f92 0x13643f88cdb1956)) (q (w 0xec4f145cd83fa 0x31d408c84f30ee3 0x1f2629a853308de 0x1f8420d87b11c4d) (w 0xdc12e47db8c8e 0x12e3ed804a93c7 0x1fa43b187df124a 0x1f844bb87b10b9a))))) (q (q (q (q (w 0x27c32387eb0d5e 0x278a2e6c07f0136 0x1dc63b884f3007a 0x22e21f9c5cd07e5) (w 0x19e4417833d03d2 0x7a415c8484867b 0xcf448788c31072 0x336c24384150136)) (q (w 0x24943e584d909b6 0xc9c5f683868573 0x12c0fe84d909b6 0xae449281fd0ee2) (w 0x1c243f4876307e6 0x25dc3d8809f0fbe 0x191c3f586af0fc2 0x343a025c07f0136))) (q (q (w 0x13ca15cc5670056 0xc6c3eb433d8232 0x20e442e88ae8637 0x116a1c3c5bf1186) (w 0xc1c35443f380be 0x1fc419384230916 0x122e0fe84d909b6 0x173629a86c909e5)) (q (w 0x122c21183070942 0x7f404d84db064e 0x13cc08a86988847 0x121c29786b30f22) (w 0x2ee08a80ba8917 0x136426d8cdb0915 0x1a5c49287e112ee 0x1f7c71187eb0d5e)))) (q (q (q (w 0x122e32383031ad2 0x12741d68d5108b5 0x1e8c29b876f0942 0x17940f787d70a3e) (w 0x1cd445986fd03ee 0x388c3f487630e12 0x1a7c3528c750fbe 0xc0c6b4848b01a2)) (q (w 0x1fac35786970136 0xafc2f345e58c8e 0x2fc1168d9d0aea 0x11a428f87d71a92) (w 0x19e63e98303138a 0x7bc3eb835d0edd 0xc0c4e289f70aea 0xc8c1f887d68dfb))) (q (q (w 0x1bf4116825503de 0x128424e84a708b6 0xfc63d183030a6e 0x3443528c750cf2) (w 0x24941818e230eaa 0xd6427946fd8136 0x31d449283f10236 0x135c28c80d10d3e)) (q (w 0x1c2439a85e50dfa 0x1fa43b187e112ee 0x1a5c04f848b0fbe 0xc0c6b487eb0d5e) (w 0x1fc04d804b0c8e 0x2fb428c852e86b3 0x31d43cc81fd144e 0xd640fe89890136)))))))) (q (q (q (q (q (q (q (w 0x1fc02583031ad2 0x25dc3f586af013e 0x12e32387e10f62 0x38c470785cd08dd) (w 0xd6604d83070d52 0x1aa43cd81130a6d 0x116a1f8c46f0e3a 0x27140f7857504aa)) (q (w 0x122e3f487630fbe 0x116c12c82550581 0x122c3a387150776 0x127425484a70a6a) (w 0x38443eb84f307e2 0xc940fb83770ce2 0x1d8c1ac8e23064e 0x136429686930fd2))) (q (q (w 0x24944bb84db19b6 0x1fac35787e10fbe 0x12e21acc09b0c8e 0x89c22d825f05b6) (w 0x1b3421e805f0eea 0xdc22d42278e3a 0x128401bc49d09e6 0xc1471882270777)) (q (w 0x17363b881f70136 0xddc7088037044d 0x7dc2e68e23064a 0x1fa43b183590ee2) (w 0x336c26c852d0d26 0x1f7c492897709b6 0x1fac38486af0fc2 0xc3201bc09b0c8e)))) (q (q (q (w 0xdfc1588e310882 0x9741308617060a 0x7ec00d83270652 0x14b434980370002) (w 0x26c26c84db19b6 0x27143f586af0e12 0x191c3f089770fbe 0x1b2471484f2806f)) (q (w 0x19ec2da84890f92 0x1bd418e861509aa 0x36418f87710d3a 0x3802113c09b01a2) (w 0x1a7c3e489b50d92 0x26c06880d90ee2 0x1a4c71842b18a5a 0xc7c11384d70562))) (q (q (w 0x24943fb87eb0e12 0x191c3f089770fbe 0x147c3eb4227806e 0x1b2427987171a92) (w 0x364492809b0eaa 0x3612186ce2301a2 0xc3218ec54d0bd2 0xdc32387df044e)) (q (w 0x1a341df80a2861b 0x158c30d86210b3e 0x19ec2a385c50ace 0x28e299851f0fae) (w 0xeec38e87551629 0x105c4928e230136 0x1d8c3fb8e1f0146 0x7d420a87e10fd2))))) (q (q (q (q (w 0x24943b883210d26 0x135418687eb0e12 0xdc32387df044e 0x28e03f809f0096) (w 0x14d4186c11f09e5 0x2423786cb0942 0x34406c809b18ea 0x10f402f84588013)) (q (w 0x1464296800906b3 0x89c71180a309ae 0x249404f807f006e 0x12c3f487630fbe) (w 0x2632387e112ee 0x1dc421182b1144d 0x1fc00481fd1786 0x1fac3578709013e))) (q (q (w 0x24943f087b112ee 0x2602586470fbe 0x127425386a90915 0x1f5c27983f1022a) (w 0xc9429686711c22 0x136426d898919b6 0x1a5c3f08977124a 0x1f7c71187eb0d5e)) (q (w 0xde32383031ad2 0x1152051c22d0ae9 0x26d4113c4a1093a 0x388c3f4876309aa) (w 0xdc068869f0fbe 0x1a5c04d83031ad2 0xac632387eb0d5e 0x34435287350cf1)))) (q (q (q (w 0x31d43f586af0d2e 0x1f7c1818d69006e 0x2d6c16043bf8c8e 0x7dc12c8255009a) (w 0x1abc39a809b0646 0x96625384a90606 0x8944fb82b304b5 0x964190837f0e26)) (q (w 0x7bc3eb86530cae 0x1274253845b0146 0x1d541df83c10942 0x31d435282b109ae) (w 0x1fc04d803701a2 0x24943848735013e 0x12c3f48763138a 0x1abc34b87e112ee))) (q (q (w 0x35a43ef8e230fd6 0xde00486470606 0x89450282b313ed 0xddc1bf86a50e26) (w 0x7f44c4832301a2 0x1a5c7118d69006e 0x1abc02580090606 0x1fac3ef87350e12)) (q (w 0x2603f809b0c8e 0x13cc5a084530475 0x336c04d8794806f 0x25dc26c84db090e) (w 0x297a025c6470fc2 0x1b2c011801b0df2 0x15bc05c811f0d92 0x1284253853509e6)))))) (q (q (q (q (q (w 0x249430b809b0096 0x136c3f58709138a 0x12e32387e112ee 0xfca05cc6ef04f5) (w 0x2e439084a1093a 0x12c00380010ee2 0x136426d8cdb090e 0x1fa438489770ec6)) (q (w 0x26c32387eb0fc2 0x2404f807f124a 0x2e661f88aa8097 0x47e0048897121e) (w 0x12e08f804b19f5 0x2c2a08fc4870f29 0x26c08f85350c26 0x1f7c711800900fe))) (q (q (w 0x136c04f8cdb0096 0x191c3f0897709b2 0x10f419e85368097 0x13ca12cc71d0f36) (w 0x9ee02f8ba7007a 0xeec39086ef087a 0x274c44442b18002 0x4b43d342b3910e)) (q (w 0x2cb452b8b3d0246 0x240c4578641061e 0xc862df889b1072 0x14cc29a82b119f1) (w 0x1bbc37d8036867b 0x295415880378162 0x105c2998021067a 0x32c3868320877f)))) (q (q (q (w 0x1b245fa84f28783 0xdc1f8c0210136 0x8420b82b10e42 0x7d43b840378136) (w 0x23f405a84fb119a 0x32c04d827d1c46 0x188c2af427d924a 0x2403f83c087e7)) (q (w 0xc2c707404b8096 0xf0608d88b309e6 0xf04482831d11f9 0x2db4111822b045a) (w 0x1f7c49287eb0e6a 0x136426d848719b6 0xf0632387e112ee 0x14d41e08bb90f29))) (q (q (w 0x136426d848719b6 0xf0632387e112ee 0x279c211c5f713bd 0xaa464686588883) (w 0x18f432e86830cfe 0x122e2cf855e8913 0x128425380a30911 0x2ca40d688fc8913)) (q (w 0x4545c944898912 0x1f7c4e2848889f7 0x254c22088ba8913 0x11062df863d12be) (w 0x1aa4011801b04b9 0x122429845cd972e 0x136426d848719b6 0xf0432387e112ee))))) (q (q (q (q (w 0x128424244898136 0x243c3f487631652 0x20e4242c85503a2 0x336c24383c10912) (w 0x25dc04d84d909b6 0x22521e0c6470fc2 0x8b44d88893063a 0x1fac39a8b6d0446)) (q (w 0x34d444444898c8e 0x2afc1fe45e59126 0x11aa309c5bf03d2 0x1224235c5e512be) (w 0x8b418e89088913 0x184a2f2cb6d0446 0x17944618659872e 0x122444d88391206))) (q (q (w 0x32c32387eb0e6a 0xec5d344898782 0x1a7408e822b09e6 0x2429845e58dd2) (w 0x185c5f2868e8cf3 0x8b405185730bc2 0x19e64d886788d97 0x2e9c374c2230639)) (q (w 0x10f422986990dce 0x240c32387eb0e12 0x1bf43748b968dfb 0x240c32387eb0e6a) (w 0x1ba45a089088dd3 0x191c3ef892509da 0x7d42cf85648dd3 0xc2419d82d904b6)))) (q (q (q (w 0x24240f7854d0fae 0x226c4818641121e 0x14dc28f86cb04b7 0x179435486a50f36) (w 0x1ba427980b1023a 0x1fac38487350136 0x191c3ef89c5124a 0x8420a86790912)) (q (w 0x27c004804b0782 0x194c344433b80fe 0x1aa435285e904b6 0x13cc05180b11212) (w 0xcec25084a70776 0x1c2404d84150042 0x1f7c4e289250fd6 0xf0432387e90ec6))) (q (q (w 0x27c004804b0cf2 0x2c84710425b80fe 0x135c28c84850906 0x26c33c883904b6) (w 0x1fa43b187e112ee 0x2402584890c8e 0x122a12dc07f013e 0x16fc48f433b8a9a)) (q (w 0xa262df82888777 0xf12245c5bf125d 0x16fc4fe43c58b7e 0x1b2e2df8a308cf3) (w 0x2922374c5bf13f1 0x16fc52346fd8b7e 0xe2e2df838a8e1b 0x2b1238ac5bf16c1))))))) (q (q (q (q (q (q (w 0x16fc4d147218b7e 0x51e2df81468ee3 0x279a3e4c5bf16a1 0x16fc5b247cb8b7e) (w 0x247e2df8b468fb7 0x2dca46fc5bf11bd 0x16fc007492f8b7e 0xcde2df8336801f)) (q (w 0x52009c5bf0025 0x16fc61e40158b7e 0xbb62df82ec92bf 0x312a4d1c5bf184d) (w 0x16fc21849e38b7e 0x216e2df885a8863 0x17f24f3c5bf157d 0x16fc60b45fd8b7e))) (q (q (w 0x27f62df8a5a93f3 0x32520e9c5bf03a5 0x16fc5064a058b7e 0x28c62df8cca941b) (w 0x359242ec5bf10b9 0x16fc4c14a478b7e 0x218e2df88629307 0x2612524c5bf1a31)) (q (w 0x16fc50349858b7e 0x296e2df8ad2940f 0x350a348c5bf0d21 0x16fc51e4abf8b7e) (w 0x19a412d846a8b7f 0x1f5a235c2530012 0xafc19f4a3d8612 0x28c2b985e70c2e)))) (q (q (q (w 0x301c06d42bf845a 0x2efc482433f972e 0x1bbc36380da8bcf 0x17c279803d174e) (w 0x844928007087a 0x1c2412980090206 0x1b1e32387df0fd6 0x13cc3eb845303e1)) (q (w 0x40c1f880b1016a 0x1fac38482530012 0x8432387df124a 0x2404f80370a3e) (w 0x1fac38482530206 0x1fa43b187df124a 0x1b2201bc6c70c8e 0x22aa0f8c09b0162))) (q (q (w 0x380213ec89704fa 0x27c363803703e2 0x1c24010827d124a 0x2432387df0fd6) (w 0xcb201bc2530206 0xefc01b43f18e1a 0x27c04d802104fa 0x1f7c49287eb0e12)) (q (w 0x2432387e90ec6 0x9ea01bc2530206 0x1b1438c86ed0942 0x406d827d0d7e) (w 0x9ee492809b000e 0x7c427984a11651 0xc320f8c9250136 0x1bec38e86a70942))))) (q (q (q (q (w 0x6400f8a5f0dea 0x249404d81f10006 0x4a433c400384f6 0x23f445588510c82) (w 0x32c0018833112e 0x2d3c66c87f48007 0x7c644e8825061e 0x7c45e28b9103a5)) (q (w 0x26dc5e8427d9c3e 0x1ac13e830d9042 0x7c52f423b8476 0x1bac37b823b0032) (w 0xc29a8e31136a 0x135c28c852d04f6 0x1f7c3848977006e 0x12c32387eb0fc2))) (q (q (w 0x27c081809b0012 0x4741ab400384a6 0x191c3ef8925006f 0x167c26189fc8477) (w 0x210c45d880b0bd2 0x75c4b6427b9172 0x389440d87ff0a2a 0x2e8c02a806b04f6)) (q (w 0xd542e5867a84f7 0x1d1c3e383bd04f2 0x147c3eb81ef03da 0x2e5c27d82251652) (w 0x128411d8b9f016a 0x2404f8bcd09e6 0x1cd412981030136 0x24943f087f70fd6)))) (q (q (q (w 0x135400186470fbe 0xdc430941ef8042 0x20cc44b88bd0cf6 0x40c0f785b50b76) (w 0x1fdc06582530012 0x7be26a86470fc2 0x1a3c1fe85f71221 0x242442a894f07a6)) (q (w 0x7bc11dc89b1186 0x105c23582530012 0x9e618e88ba83df 0x184c20082c70e19) (w 0xe5c1fe427d83d2 0x2d45ae87d6858f 0x295419e80bf06ab 0x1fac38487350136))) (q (q (w 0x2401087e90ec6 0x46c1298103013e 0x191c3ef892503de 0x19044fa43bd8006) (w 0x388c47e867b0602 0x1f7c2da85bb112e 0xef21dfc7e10fee 0x27c24483bf082e)) (q (w 0x191c0f780cb09aa 0x94c08180090006 0x2ca4296823a83df 0x27c08185190136) (w 0x135c23582530012 0x191c3f0897703de 0x12740f784548477 0x8ec25087e90ec6)))))) (q (q (q (q (q (w 0x8ee3238253013e 0x11721dec6571479 0xb7e00c8e1905be 0x1c4c16f835501b5) (w 0x1dcc19f8225077a 0x295438c86c303da 0x14d4244852d136a 0x26c004823b0236)) (q (w 0x1fac38487350206 0x14643f487630fbe 0x1f844bb81ef09ae 0x94c04f80030c8e) (w 0xc0432089228007 0x225c71188fd117a 0x191c3ef80031066 0xe12980090206))) (q (q (w 0x206a0f6c1f11171 0x2ef20f7c1e903ae 0x9f434741f1872e 0x7c4411423b93ce) (w 0x387c0f686410cb2 0x10043138aec83e3 0x26dc1e6827d9582 0x7c441088871112)) (q (w 0x32c12980090206 0x2d0216fc0030ad6 0xafa19fc16501fa 0x1f3421d80a3094e) (w 0x1c24603809f0bca 0x94c00481030136 0x2e5c3ef8925138a 0x1fac39a8003045a)))) (q (q (q (w 0x7b2001c64705be 0x94c00488890206 0x13ac269827a83db 0x3ac3f487630c8a) (w 0x28c41280091112 0x13cc07e89c5094e 0x336c45e8b290942 0x1f844bb84d90a5a)) (q (w 0x26c23588c30006 0x2494129809f0206 0x28e0f686470fbe 0x1734111822d04f1) (w 0x22e4051853508de 0x136429682b10e6a 0x136c45e846b1186 0x25dc66d87e90ec6))) (q (q (w 0x1f7c49280030fc2 0x7b432387eb0e12 0x40c04d809f0012 0x207451840a384a6) (w 0x7c40758823061e 0x217444341ed9c3e 0x2408181ed1042 0x74a0f6c0a304a6)) (q (w 0x13ea0f8c0a303d2 0x9e618580bb034a 0x13ac26981f112c9 0x1f620f8c0a30c8a) (w 0x5f40bc827b801e 0x266c0da84bf012e 0x13cc03580fd100e 0x12642508ba307a6))))) (q (q (q (q (w 0x40c04d8b29107e 0x1d8c3ef8925013e 0x2444b86470fd2 0x9e419e409784a6) (w 0x26dc2a0841d012e 0x14b40f88821112e 0x1d8c26c84db19b6 0x1cd43848977124a)) (q (w 0x1fac3f087df0fd2 0x26c00481ed0c8e 0xc129809f0206 0xf0402540978146) (w 0x40c004809f012e 0x1c4a001c00304a6 0x1a4c001404b8762 0xe001825304b6))) (q (q (w 0x191c3f08977144d 0x6a2051c003012f 0xcb204ac1c5012a 0x2520e2c3f11496) (w 0x71415785f11bce 0x77428a4095861a 0x12cc0e2c53b0a82 0x1ad437280951642)) (q (w 0x13cc25087391652 0x134c00380b10166 0x146404d864509d6 0x1fac371852d013e) (w 0x1d8c3ef892512ee 0x15740fa80cb0fd2 0x1f843d884d50ce6 0x2400180a30c8e)))) (q (q (q (w 0x2e7a04ac2530206 0x19cc5db809506b2 0x1f843d8809b09aa 0x28c32387e90ec6) (w 0x94c08180090006 0x191c3f089771b92 0x15440ed40958006 0x225c1c088bc8163)) (q (w 0x2561298009012a 0x252059cb310d21 0xedc59440958d26 0x7e460141db8d9a) (w 0x894250841b03b6 0x4545cb84fb09e6 0x1fac39a81030136 0x24943f088670f62))) (q (q (w 0xc04a85270fbe 0x76e129809f0a32 0x2bd20f6c41b0005 0x1f840f680a30f62) (w 0x1afa0f8c0030a4e 0x2f3406d84f306be 0x7b426d81f1003e 0x27c051851903b6)) (q (w 0x94c081809b0012 0x24943f0886712ee 0xc04a85270fbe 0x76e58d88ba812b) (w 0x20cc44b80b11179 0x94c0048103012a 0x226a04ac6930006 0x154404a8df90566))))))))) (q (q (q (q (q (q (q (q (w 0x94c08180090006 0xc2a88e128163 0x94c00480950206 0x28dc590830c83db) (w 0x7a40f685410966 0x1d8c2a88103106a 0x25400185270fd2 0x385a0f6c2530012)) (q (w 0x30ec6ef85231bba 0x94c081809b0a92 0x1ec44bb87eb0e6a 0x149c3ef89c50fc2) (w 0x110446141f18006 0x25400481ed1112 0x28c28c80b103e2 0x1eaa058c253013e))) (q (q (w 0x28c20f6c00f002a 0x1a3212dc30f14ae 0x30fc411427990d6 0x2062158c8211072) (w 0x77459082b39a06 0x26c26a879510d2 0x1fa43b187e10206 0x14d404a85190c8e)) (q (w 0x136a15fc253013e 0x154458582bf16ce 0x191c3f089770006 0x2404a80a30562) (w 0x2d5a15fc2530206 0xafa16fc0fd12c6 0x17a444a42bf9362 0x1ec44bb85230a92)))) (q (q (q (w 0x119c29a89df0f2a 0x26c00482bf1136 0x1f8404a80030206 0x27c05185190c8e) (w 0x340c40442bf84a6 0xcf600a87a6861b 0xec41d6827f0f39 0x2f3445983410a6e)) (q (w 0x7fc0fc84db0c2e 0x1e545f684210a46 0xc081809b0012 0x25dc3f58735012a) (w 0x2c432387e10f62 0x94c04f8519057e 0x117c29a848486ab 0x20e4051851906aa))) (q (q (w 0x254081809b013e 0x1eb21afc2530c8e 0xe0600780150026 0x27c051853506a9) (w 0xf843ed435584a6 0x20844af881a877b 0x1a3c1f087ca877f 0x254c0e885410bf6)) (q (w 0x26fc32e863d0cfe 0xf9431e89530722 0xd7c1aa83bf0672 0x40c00480b1057e) (w 0x2efc44a40b184a6 0x28c28c81f10162 0x94c04f800906be 0x5cc05c409f857e))))) (q (q (q (q (w 0x191c3ef89c50bce 0x2444b85b70006 0x25404f890f04a6 0xc03f881e8007) (w 0x1fe38683fc8013 0x72c04ac3d3058d 0x28e4618855013f 0x82c1ca861b1475)) (q (w 0x2c61878a311582 0x2e61cb81e30579 0x304a081c1eb12d9 0xafe12281f18b4e) (w 0x222441280d71afd 0xd7e0f1826486ab 0xefe0a581ef03a5 0x22ea1e0c3031ad1))) (q (q (w 0xfc62f085e9155e 0x82c19689810d11 0x1a3c1f083d90512 0x289c3bd89c507e2) (w 0x31d2229c00310e6 0x25dc548445f8782 0x191c0f487e10476 0x100c1ca83ba88d7)) (q (w 0xeec1fe44858802 0x121417382f10e1a 0xeea178c1e905cf 0x121620084030736) (w 0x255c5a0448985f6 0x16b43208cb2897f 0x17c41c5451f8422 0x16d62e983ba8a4f)))) (q (q (q (w 0x9ee00a801304f5 0x26c6ac87551079 0x135c235886f0296 0x1f7c4bb892509b2) (w 0x54400186470fc2 0x12160f4848488d7 0x11ae0a8846b05f6 0x16ee2d6820d1925)) (q (w 0x2d7419a83710cf5 0x15942b1862b0b8a 0x105432082110b5a 0x1cd44bb87f709ae) (w 0x43c32387eb0fc2 0x230c06584cf113a 0xd540018873104a 0x35fc04b846b1172))) (q (q (w 0x63c1b183a88b9b 0x1e940468179036a 0x1d403b807101fa 0x1c5445d833f1682) (w 0x1d5442181c717b2 0x32c458851f1112 0x249426b84150b76 0x21cc3f087df12ee)) (q (w 0x25c2e688b90006 0x189c22b433f88d6 0x190468483330dfa 0x21ac5ac44578422) (w 0x10bc03a827488d7 0xcfe19f86468b9b 0x25cc0e68cb5036d 0x6de3a4812907be)))))) (q (q (q (q (q (w 0x287c41d83630d19 0x9d411f82f50512 0x3bc3d2807104e2 0x16b4432821108ae) (w 0xcfe19f8d7e839b 0x1e5a1fcc98307f1 0x100222bc00f002a 0xe741c683bb1306)) (q (w 0x179e0f485e5857a 0x179c0018d3510f9 0x5460a8833f012e 0x54432e899f06a9) (w 0x31943ed4355867e 0x19661f08cf28c27 0xc444df46798f96 0x1f2c53789be8d4f))) (q (q (w 0x17ec4ef46b58722 0x26fa361c5410d0a 0xe9c3748a6f04f2 0x19740ee86c30726) (w 0x5460a8833f06aa 0x9e644380d71045 0xdbc1a581ab1af1 0x6ae5038289062a)) (q (w 0xcfe40d80d7107d 0x6da01ac0810069 0xec2794355838e 0x33c0848c550d52) (w 0x13ec6f584f28727 0x11bc1d9811b16da 0x4c19e46c59652 0x147c5b3433d801e)))) (q (q (q (w 0x136426b80cb082a 0x221432387e112ee 0x1b1e0a880030d26 0xec42b6c56d046d) (w 0x1b2627683410686 0x64c0da83d90751 0x13cc19e80fd02fa 0xf943628e0f0932)) (q (w 0x226c18188b310aa 0x17bc1de868e8753 0xea428b833d0933 0x1d0c5ec8b670b76) (w 0x1e8c45981dd10aa 0x117c1e083031072 0x22bc44d80d701a2 0x10540108693110a))) (q (q (w 0x249426c84d70196 0x1f843ef873512ee 0x1436386470fd6 0x11ba1d4c1510006) (w 0x5421c9cb290726 0x1bf448d46eb8d26 0x4cc376c23d0f4e 0xf7c4b9834b0272)) (q (w 0xafc48446f7861e 0x215215fc4350876 0x20e40ee81b70eaa 0x136426b80cb01ae) (w 0x1f843ef8977124a 0x237436386471136 0xc1d486eb110a 0xf3c46a866a8753))))) (q (q (q (q (w 0x1b1e1d28afc8cd7 0x1da2375c9b10751 0x13cc36483ad0cb6 0x2f3400380b509f6) (w 0x1b12003c09b01b6 0x310205ac5350a66 0x15242ad40db8b7e 0x1ad635a8ae88cb7)) (q (w 0xccc3e58a6f0d4d 0x1b16108863d1a12 0x23ea364c3e119ed 0x2f6c19f46fb9682) (w 0x13ac2698421016a 0x20ba010c0210c8a 0x6b4449842181ae 0x1fac39a80050042))) (q (q (w 0x9e426b87df124a 0x191c3f0897709b2 0x861d481510dd6 0x135a39cc3e11795) (w 0x191c3f089771c56 0x3f437d47438752 0x1b0c37486c90e72 0x22cc0ee8097109a)) (q (w 0x1fac39a8a370606 0x25dc26b87df124a 0x54437586470fc2 0x1d0c1d4865d0042) (w 0x1a12010c3a9035a 0x5462eb80978dd2 0x1bae5c383dd10d6 0x1b0a010c3a90042)))) (q (q (q (w 0xf740ee83a98dd2 0x1bdc42a46c3970e 0x210404f889c8df7 0x1ce666f894a813f) (w 0x19143a1cbdb1081 0x191c3ef89250e72 0x13ac2698b290942 0x14b400285190c8a)) (q (w 0x24941c947398042 0x1fac3ef80d50dae 0x8428c86471bfe 0x22721c9c535000a) (w 0x2441183930172 0x3546f486a88727 0x46c49981571732 0x1a7c06a817e8e8f))) (q (q (w 0x68c27d83450082 0x1b5c4bb89250e8e 0x1fac3f087df0e6a 0x1d1e08d8d270c8e) (w 0x78c3aac6931049 0x134c1c9874714a6 0x11bc3b5864509d6 0x146429680050a6a)) (q (w 0x20621c9c7390042 0x7840ab873980d2 0x1fac36b810f0372 0x22bc41c8a530c8e) (w 0x191427584d30726 0x1a4c04f43939362 0xe4c0a589b11616 0x28e4d880a2813f))))))) (q (q (q (q (q (q (w 0x1c3cbc01908b9 0x25dc492876309b6 0x1f843ef87e90e6a 0x1be405186470fd6) (w 0x1e6c3ce87770d82 0x14dc2968483090e 0x8428c80031652 0xe4c04f814b000a)) (q (w 0x28e11d8872800f 0x1574360c1cd1171 0x2f3433983bf003e 0x1d6c3d8892509e6) (w 0x28c26a84550eba 0x157600181dd01d6 0x2b3211dc0eb0475 0x8ec0e68a1113e2))) (q (q (w 0x77407580a30aba 0x127425086930006 0x22144af883c8abb 0x1a6420e84548df3) (w 0x1d8c279811d022a 0x191c3ef87e9124a 0x12742ae814f0f22 0x1401080070942)) (q (w 0x254a003c09f0726 0x28a04fc63d1b16 0xc07581dd0d26 0x10ec2a48a508147) (w 0x22fc3318b1b1176 0x2f6425d88b91422 0x15042598673039a 0x77405186930476)))) (q (q (q (w 0x27a051c0210726 0x1c0cd88af1932 0x8ec60a409f8146 0x1043cb8b9e839b) (w 0x2db427d84db09e6 0x1cd44bb89250ec6 0x1fac3f087df0fd2 0x121c0e683b30c8e)) (q (w 0x52c00287950906 0x28c04f81dd0236 0x14641c980070a6a 0x20745dd40078042) (w 0x3ac0ee8a31013f 0x210a051c30f0012 0x294c0f181cb0d26 0x73632284eb09a6))) (q (q (w 0x82c43580b30355 0xc3c5de832d0c36 0x6ae4358c768167 0xe4e18783a11496) (w 0x157610582f504d5 0x1dde1a5804510d6 0x3943d28243069e 0x13ac1c9891b0166)) (q (w 0x6ac37e4797861e 0xc3c05981ab8742 0x1c3cb80a28167 0x90c3bb479783c6) (w 0x90c1a7830f0286 0x3d43cb8dff0fa2 0x28c05980cb01ca 0x1c18781cd0336))))) (q (q (q (q (w 0x90c3d2477789d6 0x2d5c43580c30696 0x6640c9832d0546 0x294a3cbc91b061e) (w 0x134c27586450eee 0x21ac37e89928eef 0x30c0c9479b87ba 0x90c11e81430dfa)) (q (w 0xc3c3cd89190696 0xe4e1c987968f3b 0x3ac0ee823b0d26 0x28e00380a30eee) (w 0x1e7211dc0031851 0x230c6ff80cb0166 0x26c437b86fb0162 0x8ec19c82b109d6))) (q (q (w 0x1c05181dd0163 0xd2c09186ec8167 0x3ac3cd87491232 0x2c461f80b3061e) (w 0x1e00380a30476 0x26d423787471651 0x128401085190a5a 0x148c29840a39a4e)) (q (w 0x20fc44485c70c2e 0x14643ca81cb03c6 0x1fac39a8d270942 0x191c3f087b112ee) (w 0x8444588210146 0x191427584d314a6 0x1a4c44440b1800e 0xc43784890167)))) (q (q (q (w 0x8ee00380b103ba 0x249458d899709e5 0x20fc08d86470fbe 0x1b2441f42b183a2) (w 0x265c5a0894901fa 0x24941d48423112a 0x197415886470fbe 0x1c058823b1136)) (q (w 0x1b5c02b81568163 0x35406787eb0d52 0x4246ff864708de 0x20fc40388890a6a) (w 0x6e40e581e103c6 0x134c4108a531116 0x14b428c864509d6 0x24ba02bc0070042))) (q (q (w 0x115422e899700aa 0x8ee43785410966 0x13cc21a82bb132d 0x107412c86a90226) (w 0xc437823b146e 0x1d8c3ef892503ba 0x221c02b86470fd2 0x1464594846f0162)) (q (w 0x1c44580210a5a 0x83458f826a8477 0x21ac310862b146e 0x90c0388351069e) (w 0x136c5bb87d9082a 0x96606580df01d2 0x6dc11d8535107d 0x191c3f0897704b2)))))) (q (q (q (q (q (w 0xc437805703ba 0x15e00380b1110e 0xea211dc97713c1 0x96632e868d07ba) (w 0x221c02b86eb1135 0x2662003c0070162 0xbd41444057825a 0xd6c05d40b185d6)) (q (w 0x136c011869f09f6 0xf04181845f064e 0x1fac35787350fd2 0x2ee36f87e112ee) (w 0x6de44281b710a9 0x15c18b80e90f4d 0x71c1ef8973036e 0x6de44288550252))) (q (q (w 0x121c3d18c7509b5 0xac628c8b290a6e 0x53c3cc80bb0f25 0x25dc1e085190562) (w 0x78c42140bb8fc2 0x1b9c103435b8396 0x294147838289f7 0x1d0437281c3060a)) (q (w 0x1e640ac83270652 0x53c00d8023003a 0xac426d849d0952 0x1b5c35786b712ee) (w 0x12943f587e10002 0x1c01080d70c8e 0x2963888838803b 0x1bcc35d82390581)))) (q (q (q (w 0x15bc1f783e706f2 0x12a42538791060a 0xc9c3f783290942 0x43ca852f02b2) (w 0x1294243801b0046 0x27142a584db003a 0x1f7c36b86af12ee 0x35c32387eb0fc2)) (q (w 0x146400181cd014a 0x2092000c0070042 0x5fa00dc82306be 0x1f7c36b8977124a) (w 0x191c08487eb0fc2 0x6a00ec00701ae 0x24000801d0d26 0x2943758838814b))) (q (q (w 0x6000801d1046 0x2b0400ec1d71081 0x294c4a7865d10ae 0x21c4244889c814b) (w 0x73642e88728387 0x15c06f80e90f49 0x99442183df06aa 0x15e0ee81c3039a)) (q (w 0x12e211cc1dd0385 0x1d8422a845900b2 0x46421e84f30f12 0x52c04d84d518ea) (w 0x16ec50840598a5a 0x22ea147c41508d6 0x1dfc58d87611b5a 0xa3c45f84db0cc6))))) (q (q (q (q (w 0x150425984bd0976 0x7740018239039a 0x15c1328059051f 0x7740018239039a) (w 0x14b423787190ee6 0x26c00380210a32 0xc02b85350296 0x9641c340578002)) (q (w 0x8e40ee805700b3 0x1a4c000814b0006 0x115401d82b080af 0x1f844bb822708ba) (w 0x22ba160c7e90ec6 0x108c45443559c56 0xd5422a843b0752 0x15c45785410966))) (q (q (w 0x77432387e90ec6 0x4641ab43558002 0x6de36181b68233 0xafa1abc2591109) (w 0x121c1ab845504b2 0x6dc29a87950906 0x1464001835500ae 0x1fa43b1814b0136)) (q (w 0x8400081dd0c8e 0x21c45d8883c8003 0xdfc27d4057910a 0x107463689890d32) (w 0x1abc16084d50836 0x2ca424e86470fd6 0x14b428c8339000a 0x2ca425084f3022a)))) (q (q (q (w 0x24941e085190006 0x28c29686470fbe 0x1c0008339000a 0x117c19240a38042) (w 0x146429a846f0cee 0x1abc19c80050606 0x28c29686470fd6 0x28e00380010042)) (q (w 0x1dbc37a856d0fad 0x364068845f0d3a 0xee41db848709b6 0x250c3ca834309e6) (w 0x28c05d85350236 0xf0401085190006 0x1cd419c80050606 0x24943f089770fd6))) (q (q (w 0x1c00086470fbe 0x19041088a3a8003 0xf6c1ea8288800f 0x28e0bd83f88043) (w 0x2f0205dcb4512f5 0x3f45a241b7821e 0x21bc43888731782 0x21ac50342598006)) (q (w 0xd562eb848a8583 0xd5e2fd85f1012d 0x1aa42a98c670fad 0x136c19383250406) (w 0xd7e1058a3a8407 0xa2459c83151845 0x2f8c2f085f110fe 0xd5443e886b08ca)))))))) (q (q (q (q (q (w 0x78c0e14383835a 0x45e041c3913a 0x3f418780ba870f 0xb9c084801c8177) (w 0x76411889d110e 0x3f45a280bb1049 0xf3467081b08177 0x2ec41088890212)) (q (w 0x241c380fd003a 0x208405c8824803b 0x4004801d036e 0x22741788886803b) (w 0xe1e51388b88363 0x6c44db82651111 0x3ac1c943d584b2 0xf540d882f103ba))) (q (q (w 0x1b2403f41b184b2 0x3f408d883d07a6 0x21cc4378bc103d2 0x147c508407f8006) (w 0x147c1c34259882a 0x25dc17884d7082a 0x13c456187870196 0x219422988b8870f)) (q (w 0x59403a80710f4a 0x15743ed439383a2 0x13bc21d88bb048e 0x1e943bd8071124a) (w 0x32c07080ef09b2 0x210c0e886c90726 0xe1c07e811b077e 0x1bf41208c82848f)))) (q (q (q (w 0x151c2a4832d1176 0xfc457b855703ea 0x96633982590d82 0x11021c3c6c51421) (w 0x19fc2e285570a92 0x22e21c9c65d0c7a 0x230c1c383930d8a 0x1ec449282f104b2)) (q (w 0x13c43c487bf0f0e 0x8fc175826a84b3 0xce40758258847f 0x2612123c001048e) (w 0x1c43d2817982f2 0x9660e8816500ea 0xe1e31e87cb0d05 0x3ac12c43938cba))) (q (q (w 0x91c07e811b1086 0x740d8807f05e2 0x122444442478002 0x6c403f8247136e) (w 0x20e200ec001003a 0x1d0a03fc8550212 0x6c627588230212 0x1fa123c9b1115d)) (q (w 0xc3c160897312c6 0x1a4c5e080fd048e 0x1fe004801d0002 0x2f04084869308cd) (w 0x74000807f1042 0x1a4c4af883880ff 0x2f0408d881b1042 0x403f81b7003a))))) (q (q (q (w 0x91e187899080ff 0x3f40b280551c35 0x105428f8a3884b3 0x133c4d98b6685e3) (w 0x168c2b242f185e2 0x10ec58d88a8877f 0x24221eac8af0cba 0x84421d8b1d077e)) (q (w 0xefe20a8b670c82 0x21c444282df1781 0x90c3d342df8006 0x1f044ff84ee87b7) (w 0x9146d3890887df 0x22bc1908e1d0446 0x1ec435a43218296 0x13bc6468787114e))) (q (q (w 0x26cc32e82f107aa 0xb7c1f2832105be 0x743498bc101fa 0x3872178c07f0002) (w 0x8fa190c8af07b6 0xcac3e587ab00e2 0xc8431e8953123e 0x3f417880e101de)) (w 0x1fc34982df1782 0x11fc001003a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4464589504579193462869),(1,544992735355641897),(2,1491011),(3,1031427681043259561),(4,6198790622437203173461),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(13,761191904204734488),(14,36573917221508354666922036),(16,105015642783903),(23,1139536062668251304),(25,116561924366501),(26,7231862348606625349765),(27,188022327271431),(37,122105418783589787358388268),(38,28317776298909169624835092882556359134184931999748),(43,756672910743371806),(44,6752228975092091502616),(63,45943645734860487295410228),(66,7674768869354546274440),(67,14698561690),(68,65894021054730322668830853),(74,106115020095647),(75,16980476078),(77,548888),(79,6752323577629281353876),(81,58337681405923516726108315),(82,614082944839002101581038927902),(88,12483698857),(89,864790092891234356),(90,465557787682851136399453551671585873846276),(91,1270064574955216919),(92,12953493673),(93,6752323566078972657687),(95,222108194734179),(99,2695489),(100,986386184996552851),(109,70126220825225538492006569),(128,1396149973036507155),(129,14497095825),(140,188022327074823),(143,37480611536681379444596802),(154,9150553421901131186296),(157,106114684649632),(162,963870386419859607),(163,106114684649631),(164,22885113960),(167,191323345494095),(168,16979968173),(185,13208364209366676987945),(188,5903674260050515493011),(191,846853755896435892686703214612),(193,564566551308115938458780082324),(213,851280947035127977),(214,2072805),(216,74961223055332962585722903),(219,4464580491881843449881),(225,100059853537320),(226,136353804878032),(230,824251101053714472),(231,1040432131183288470),(233,12953493664),(237,137451839209536),(242,33551602609416438540681262),(246,8043708269823003770934),(247,106113676853272),(248,127006881947814),(249,139104932954300),(257,37728802559536162911351181507737600328370181259270),(258,10773132750418941878276),(259,10773348923201055662084),(260,93091900287288364071419924),(275,1477237858758156356),(282,487301631484059930168359232224634370834436),(283,10847144907794660253702),(284,819739249116364840),(285,12581782897360137633879),(287,448170868138529167868149809204),(291,824258248953741447),(299,70126183859670450447646854),(300,99137820855635293210443799),(301,134152700993684),(306,106115154387104),(316,6715425574331791884309),(317,981897982156111924),(318,69520355926838175222464665),(319,1806001728584532012),(322,8781695134059420057773),(324,12483674284),(327,3894601490126985405731756621348884),(331,1139514621787897910),(344,56494339991513629801302840418695888902),(345,138549203533840),(346,886458763716739078921877053478),(348,604186074244249544311061151885),(349,1040457421293019305),(350,106115489931424),(351,9297983264798477574215),(352,100616858050710),(355,106115624247456),(357,8486326530506013008022),(362,127006881996969),(364,14905446628855839596585),(371,106115020169376),(374,15973490865),(390,100066295988240),(397,15237560097918792671269),(398,15504023718),(406,103366241058964),(411,9335079428127093751968),(413,1099008066954502340),(414,1135026966690889852),(415,6641539518845151330325),(419,257522661221262928768196198422),(426,139100503253142),(427,16980500689),(428,12101532534548031938567),(429,10805051422),(431,9002857885317668905129),(432,130870721258093759498174490),(438,1532059),(448,1035947774888738918),(449,108208195732261709022036008),(450,15973408927),(451,139104999612590),(452,1031430430090764457),(453,12953559214),(457,16980025518),(460,9003038032051945513128),(468,16979968160),(471,14610298723676822274079),(477,12953575596),(478,12819202207),(479,5111615405497018927952309720244293),(480,1697904891965906951),(482,106115691282591),(487,13208364209916567396422),(501,51513589123186027438915396377709297671),(503,197368646131782),(505,9261364533069216522436),(514,80273342496835),(517,869294245160321125),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(524,13134644787616005505101),(528,8412399899736201928725),(529,16980435119),(530,11953940565911115702276),(534,125358554316997),(535,116561924366468),(536,1026940575633998021),(537,125358554259588),(546,15053002578593220976646),(550,117661570228358),(551,126457663250566),(552,126458200121478),(555,8043708269822064246824),(560,1544767661094092820),(562,139104194322604),(563,810716106271916062),(565,1499308),(566,83571205636120),(567,15053020595190753755202),(569,112709740839044),(571,113809252466820),(573,138554036224207),(574,120406322233476),(575,16711590041),(578,12953452697),(580,12953395360),(581,139104060104854),(583,130306625085600),(588,13892944031),(607,187473645461526),(616,981902380739747986),(622,27808430103891370167140360),(624,118761551593620),(626,73752444949314401467441285),(628,1139540462594072724),(641,977398225181523992),(642,8560113505701406646407),(648,1116976830227726456),(655,1031432078955454612),(657,107606942200102012205047885),(659,16040599741),(664,98964368818228),(670,1837536825003573292),(674,118211460210841),(677,186922681524277),(679,15436906723),(689,1062977070777794724),(692,3136252770294190981140),(699,70126220951341722831732870),(700,131407277514886),(701,1121527164670107874),(702,118761550553109),(730,130307497402559),(733,125907236135081),(734,139104127295679),(735,1040433780048076967),(736,1396198901773951014),(737,1130537659036631188),(739,11437274089915626545177),(741,1639370194458083372),(742,574468258824014910867908100249),(751,1135037413527748780),(754,139101174309024),(755,139101174309017),(761,1062977069301235887),(766,139104597057726),(772,130857454837965),(777,16778625183),(780,7261835529744121302002566739337252),(807,136904768684213),(812,1433759),(813,13134550211474074664996),(819,9003029041897000100018),(821,906280312082334367367880622150),(822,16711999714),(828,139100905971871),(832,139103590424749),(834,16980476092),(835,11363577188362718978073),(840,137454926880940),(843,11363577185613537157125),(844,1751936540138848260),(845,1121531005711491109),(846,1769950938648330244),(847,1787965337157812228),(848,3837337145231918268424),(849,15237235799160585879571),(850,1823994134176776196),(851,9334917292493194551454),(852,1842008532686258180),(853,229254349103172),(854,229254349103124),(855,3547445),(856,1860016886029533206),(857,307041169708493865358073569346),(859,3547409),(860,15384809751750262292499),(861,1751958533056086060),(862,4464580495729999912985),(865,16980041881),(867,139104596959380),(868,96218006151318),(869,9298230997419579277484),(870,262470492037476332793191841836),(874,3514649),(875,3547417),(878,3318043),(880,3383583),(881,3547423),(884,16980091054),(885,2072759),(888,1769677),(892,815243899852619806),(894,12685058222),(897,10957658747848140128288),(898,3481897),(899,31435023104310517017395208),(900,3547433),(901,126941269622481847775969294),(902,106115557138606),(903,1783483730447679532),(905,1819512527466643500),(906,15503556767),(907,262470492369558261266127536146),(910,14499618272979467206722),(911,14794766178158820032578),(912,106115154485408),(914,2531609),(917,12581062294478367522841),(918,1481701871268839432),(922,3547447),(923,13208413748962577801223),(924,1134986279256268809),(925,32038895686789422668677150),(926,465523892044420259741250102404323073056789),(927,9334737096270760042515),(930,8412674679793524318368),(937,3547457),(938,864774699728445464),(940,906280311455140562511805857838),(943,16980418741),(944,3481929),(945,3514697),(947,106115489849489),(948,229256362475570),(949,14610298737421724516418),(950,1801508028924248122),(952,105015844151461),(958,1535784104560877606),(960,3514709),(962,3800484190580992409622),(965,106115020202144),(967,80273342496875),(970,37480611536681379444654146),(973,860288146289795220),(975,1026900988382969956),(976,954843394345042004),(978,864771401797632064),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(984,3416421),(985,257522661737870855769774653481),(988,1616849445528829960),(990,3449191),(991,3481959),(994,16980336821),(996,139101174472878),(997,139100905971886),(1000,684627416702812184),(1002,16711999641),(1003,227057339220018),(1005,11678351519),(1006,139102919524565),(1009,28253823080),(1010,12953321631),(1014,16711876777),(1016,881506399244266231986032812052),(1017,120411020517511),(1019,3416445),(1020,107598382910851808959569961),(1021,126034354072493372836585513),(1025,16979435581),(1030,1117020816129425449),(1031,51177427936563469212387987540404125700),(1038,125906363785389),(1043,127005338443912),(1044,51177427936563469212387987541813526534),(1053,1031427681311695017),(1058,1010196854899861889354893475906),(1059,711649014467035166),(1068,12101519022650443505689),(1069,117110136520878),(1070,12953510041),(1071,1117012568181407864),(1072,31133566403654604560826376),(1073,139104060498089),(1074,1031423831812808851),(1075,1878069770868924493),(1076,229253879308365),(1077,12819292332),(1078,1035953266741813289),(1083,10957852425724613115940),(1094,887309742174822532),(1103,127557309161648),(1104,9150409303414520447096),(1113,11437373174605322534943),(1119,981897982156210240),(1123,8560329705973257527465),(1125,1544768760739938326),(1126,1031424932129833108),(1127,1139548161054711981),(1129,4464580473187864035348),(1131,8523359645637123842215),(1133,1116972980930379896),(1135,100617260728470),(1140,981901280825409620),(1146,981902380337037398),(1151,139104597344356),(1158,4464580486932766040089),(1162,188023401332823),(1163,12148121733),(1164,104465887043734),(1165,103366241099909),(1166,779213455983067284),(1168,11363577188362450542617),(1170,3383639),(1171,2810185),(1172,3383607),(1173,18740379517029239962648584),(1174,25691961310803128658108438),(1175,127005875314824),(1176,1071984270166614182),(1177,10330568524683647590420),(1178,1949907),(1179,16980582569),(1180,1761433),(1181,2810137),(1182,3468379734761185419284),(1183,3468379716618840883217),(1184,1396149973036736534),(1185,11437373172956055117855),(1186,8486475169637500305542),(1187,16980476117),(1188,1540278906014588959),(1190,134702322122872),(1191,1134995625105424414),(1192,139103791849648),(1193,16980541628),(1194,16778797231),(1196,1130537661184376980),(1197,977373488384475176),(1198,16980082869),(1199,16980025503),(1200,188571948974100),(1201,16980025517),(1203,14430150806),(1204,16778797215),(1205,2941271),(1206,14496825489),(1207,107598235332395620796637225),(1208,100616455315606),(1209,100617260621974),(1210,126455112474729),(1211,3416405),(1212,1139538264443338948),(1213,7084351412871190749207),(1214,16980582616),(1215,139104597409980),(1218,5903674260600472649876),(1219,9187541525778134745284),(1220,1387138925356941332),(1221,136905640345652),(1222,16980418748),(1223,139104663568436),(1226,129757942775983),(1227,1035926876180766772),(1230,129757875667113),(1231,16980590773),(1232,84122639433780),(1233,1581228),(1234,3416373),(1235,16980222140),(1236,2793781),(1237,3136252766445698842644),(1238,2924885),(1239,31435797993682745161973780),(1240,2072757),(1242,119688268305299409180672066),(1243,810736453880905780),(1244,963858841211682880),(1245,83572547723273),(1246,120411020517526),(1248,16711868585),(1249,1032544755960121346228140548133),(1250,3383655),(1251,2941285),(1252,139102919516314),(1253,20737630312),(1254,986376289995899022),(1255,16980476083),(1256,16779010195),(1257,16980123831),(1258,106115624149152),(1259,2007230),(1260,139101174366361),(1261,2531625),(1262,972870438983245957),(1263,2072814),(1264,15348794508416570376279),(1265,12685058207),(1266,139101979844796),(1268,1387141674270367780),(1269,1121496924677243028),(1270,16712007893),(1271,1477295583722520584),(1273,137453652033695),(1275,1396149973036736550),(1276,12953534641),(1277,16443564239),(1279,3514711),(1280,2810167),(1281,139100503318675),(1282,15503728817),(1284,139100503318661),(1285,9335151503865624019122),(1286,12953510048),(1287,16980582632),(1288,1026926273861558336),(1289,869299193499615293),(1290,12544925484194460246084),(1291,130857454665901),(1292,2007278),(1293,9002984003701568995476),(1294,1540278906014343187),(1295,16845750444),(1296,3210048751039303434262),(1297,1071984268556165296),(1298,130857454665777),(1299,186923755470933),(1300,16712007861),(1301,16712007909),(1302,106115489980583),(1303,130857723297873),(1305,12101519014403300991001),(1306,855786744276312214),(1307,1026919676791791668),(1308,1026920776303419446),(1309,1098981675453816996),(1311,11363577185613537116185),(1312,1540287703248216083),(1313,886458763938104537795170590758),(1314,12101532525202183102489),(1315,1139548161054335150),(1316,99517681885329),(1317,864795044452089920),(1318,14698561695),(1319,9335151507164830122148),(1320,32644834507279763107266628),(1321,1117010369560445080),(1322,122407650373614628820762655),(1323,1098977826827509908),(1324,11363577184513824161817),(1325,12953452718),(1326,180875367579668),(1328,92368640614409),(1329,9335097462319832473764),(1330,2793753),(1331,2810165),(1332,31133234447846164322787348),(1333,154487222747158),(1334,3210048751038095368212),(1336,15975263202941212065817),(1337,3394583733124747935764),(1338,154487558414356),(1339,13208364209916567371863),(1340,7895855029175781105673),(1341,1116998816299130905),(1342,1261089811427696662),(1343,11437274089914821238809),(1344,16980492478),(1345,6715326459403781218327),(1346,1265540635704983572),(1347,8560320698775009263749),(1348,10330415389651463372805),(1349,10920927384338228887560),(1350,104465887043719),(1351,2941225),(1353,53199193175658590463164552),(1354,15973441695),(1355,113260906021007),(1356,16712007833),(1357,1400652473018236948),(1358,1044962122310688903),(1359,9002835366219214913669),(1360,130857454641328),(1361,113260906135695),(1362,10920940892388331929625),(1363,16712106197),(1364,16712106213),(1365,16712106199),(1366,1026937271394050132),(1367,13208364209916567396439),(1368,2040021),(1369,16712106215),(1370,963857191877664901),(1371,1873554624960036872),(1372,16711868597),(1373,120411020517574),(1374,9150553435095270719608),(1375,71939646596761015184359593),(1376,16778797239),(1377,3468402264857574031380),(1379,846774048335855764),(1380,1769679),(1381,12581165904211053658180),(1382,12544812896396356616212),(1383,31435871780660139646042134),(1384,14647012062339038109700),(1386,12544812889799286751252),(1387,109413689344135),(1388,32644834507279762436161544),(1389,16711999704),(1390,1544791851490902024),(1391,8781695141208258961583),(1392,10330568524683177787400),(1393,972869339471618183),(1394,73752444805181622010978437),(1395,9261364533069014925476),(1396,881489779466072385641662685252),(1397,14497210528),(1399,1071983720075149383),(1400,1026940575633997924),(1401,100617259638807),(1404,869299193432563872),(1405,71937838568131166416920721),(1407,959382732328190084),(1408,1044962122310148135),(1409,1040432131183337631),(1410,544992735825420358),(1411,9224227824150620029087),(1412,106115154460838),(1414,846779545021571220),(1415,105014636109975),(1416,139105000005820),(1417,968361891083763848),(1419,124807187701924),(1420,127008962560166),(1421,2048231),(1422,124806717800596),(1426,31435871731106798842986518),(1427,13208364209916567281702),(1428,32040039506528530462162974),(1429,9224227821401236897926),(1430,1031423832416747653),(1431,16778772591),(1432,131403921899695),(1433,139100503294127),(1434,100617462079638),(1435,9335183005420965167254),(1437,9003029036947452944562),(1439,846767450393575557),(1440,188023401275414),(1441,1612345298226176038),(1444,12101532542244747280389),(1445,16711876789),(1446,959376134184804486),(1449,1071984270167023814),(1451,100617462055062),(1452,1556652),(1454,170432557146134),(1455,100617461948569),(1457,9297978755151536250903),(1459,1135032458745126981),(1460,125355601207437),(1461,1121499673590669476),(1462,11437373174605322436639),(1463,1026919679208005684),(1464,1135032458745421929),(1466,26296534923593984560586772),(1468,1040457420756091049),(1469,127008761110697),(1470,127008962437289),(1471,1098995421160833093),(1472,229253879201812),(1473,16711868629),(1474,2150190453584585897409895756611588),(1475,2072766),(1476,1126003273486475423),(1477,1531292598890307652),(1478,137453652074655),(1479,139102919516319),(1482,869295345343127702),(1484,10330559504839942021139),(1485,27808430045344575414018068),(1486,108202698242201285109932073),(1487,19949194593122984313012228),(1488,4464580457792821952520),(1490,129757941997617),(1493,7969808679346279424133),(1494,11437260579116744433689),(1495,127558852673712),(1496,16980041887),(1497,106115489988767),(1502,1098981675453816980),(1503,2072807),(1504,544992735825420310),(1506,12953510069),(1507,886458763716739087169086742566),(1508,10330568530181809758233),(1510,26296571794562482562048004),(1511,13208337187768711176199),(1512,98966784344080),(1513,13208337187768912715823),(1514,14905446623357811671084),(1515,3088741),(1516,1679520),(1517,1117010369560436888),(1518,139102651064516),(1519,4464580457792821968916),(1520,4464580457792821968904),(1521,16980435134),(1523,13134568226422474448964),(1524,13134550210374361849892),(1525,100617462005910),(1527,1139514071965794452),(1531,123314344715807602564980802),(1532,1892542),(1533,7121267469050297368606),(1534,1032535084037082625523725967380),(1535,881489781753752353368714264644),(1536,12101532530699875459097),(1538,1261030437799796756),(1540,7969961801733610045575),(1541,89464348029139843910148101),(1542,18135842874288826065534996),(1543,257506036793989633953746812936),(1544,100616455241875),(1545,127558852591782),(1548,124808865546388),(1550,11437229051169768464409),(1551,2072783),(1552,24093073512),(1554,1044962122311065775),(1558,31133566412661804285370376),(1559,1265568675265019912),(1560,13171443665532405186568),(1561,10330469432297236119560),(1562,117110941868213),(1563,89464348038150891455676424),(1564,9335183041156771053688),(1565,13208332683068297371689),(1567,16980041909),(1569,118761685926023),(1570,130857454854342),(1571,2941239),(1572,11745460383),(1574,19647073881740212246355976),(1575,3800484190578979160089),(1576,257506036793998641153001570312),(1577,15503704239),(1578,10330568530181138620424),(1579,13208724497886757011494),(1580,118211593429015),(1581,15385071003414905503812),(1582,106115489857681),(1584,5030626911290534863811967796322424),(1585,16980287693),(1586,16778649759),(1588,7895918079571503816727),(1589,4706088535477877643381044008779910),(1590,419243330046222858619203263263967698673670),(1591,11437445226701466550279),(1592,13208337187768711651407),(1593,127005875388591),(1594,15089819494550180372486),(1596,7221260807318735326679160785797124),(1597,262463237744553761983627837444),(1598,131407076188294),(1599,981886983952621719),(1600,136905573982361),(1602,62265583384414002768642182),(1603,66194592298161547586437254),(1604,16980582553),(1605,15503646879),(1606,16980590821),(1607,16712106137),(1608,117661771554950),(1609,1044961020786090148),(1611,12101532542245754421256),(1613,16711983320),(1614,16711983257),(1615,145),(1616,972895731106373785),(1617,16980082861),(1618,8781695141205171814550),(1619,118761685434515),(1620,8412679160296561352741),(1621,11363487112520941248532),(1622,2150158272886700134584118252052486),(1623,972865490711117959),(1624,127558852821190),(1627,73752887527039391577047172),(1628,9003056068993060610221),(1629,9003074085041173471396),(1630,10200743952),(1631,108205871442513916022530135),(1632,8486358058452854882472),(1633,2040037),(1634,16980541633),(1635,247607956756593339174915981316),(1636,12654934865557425012774),(1638,3837377684775725465620),(1639,463926292660912148),(1640,227054990180374),(1641,16711983273),(1642,1855540226450571272),(1643,32644834507279763442794516),(1644,125906229543045),(1646,3837386693624247648276),(1647,1540278906014588953),(1649,12282224790),(1650,1769505),(1651,3088695),(1652,15385134050507932082197),(1653,1387141674270367764),(1654,14497095833),(1655,3468379729263694389268),(1656,1769625),(1658,16980582615),(1662,12101532534548837556292),(1663,1769665),(1664,1544752266052026388),(1665,1310865),(1666,118211594100886),(1667,93698872323617310477033496),(1669,118757524684948),(1670,1477256001303920708),(1672,93091900179186579986096153),(1673,1695934),(1674,14497210521),(1675,1914087020935282696),(1677,954847243642388564),(1678,1067452079008948356),(1679,16712007895),(1680,14295498905),(1681,14295769241),(1682,3210048738393241862164),(1684,4501446939737518915604),(1685,15975272215088604815391),(1686,11363649242107862130708),(1687,8486470663288824971398),(1688,16711876821),(1689,1044931881915957381),(1690,16980418753),(1691,16711852185),(1692,136905574121687),(1693,130303739035796),(1694,13245217146973293191193),(1695,1704129),(1696,127558852845766),(1698,1769631),(1699,51177306242105847302383458256748167174),(1700,247617931981227830882779701269),(1701,2040039),(1702,16712106153),(1703,16711590057),(1705,1261025489527685137),(1706,604186074354943536044875022504),(1707,138003206561927),(1708,1581215),(1709,2150158272886700103058918511525892),(1710,981897982155882520),(1712,1860038328989442073),(1713,1022421581635739802),(1715,118210789040281),(1717,1071983720074371111),(1718,3468379733113528819743),(1719,11437373172956055117849),(1720,1031423832416788613),(1721,207264116547604),(1722,117661570228361),(1723,8560104494653659848837),(1725,13135149190774271000612),(1726,792717656788680840),(1728,10330361346455935025169),(1729,36573843357957120254713887),(1731,136903627546777),(1732,130306356584580),(1734,89464348029142593159110664),(1735,2072639),(1736,4464575970687882534953),(1737,20871848040),(1738,11474370266987869519910),(1739,1098994319703179412),(1740,257522661221262928768196198431),(1741,972865490711109768),(1742,11437445230550093045801),(1743,93695551328666361425813529),(1744,10330316306611169271816),(1745,10330559516384411435016),(1746,89464348038150891925479432),(1748,7969952794534355206277),(1749,2150170654704944627616125928456236),(1751,116561924366485),(1752,761196308224721029),(1753,1860034479557894169),(1754,1697904892972556313),(1755,2150190453584401461496005454520324),(1756,16778715295),(1757,1072180899449401205105204060198),(1758,10920940892388331913241),(1759,31133566511758590756814889),(1760,227056064061462),(1762,1878047778421514265),(1763,11363649245956354228265),(1764,186923755413524),(1765,1531279404347858969),(1766,11437841561061196996633),(1767,1387177408666705956),(1768,229254953082900),(1769,1878056575655387161),(1770,14905203422929881440260),(1771,1531292599561445461),(1772,3991977687542609296293890848450006720660520964),(1773,89464348029149190027550728),(1776,12101532530699741241369),(1777,17613609726801645310645872814238875652),(1778,15089828501747556081668),(1782,134702926586006),(1784,119687567144360528807575596),(1785,792726452276879397),(1786,2150158270771006118241827769647143),(1787,119989023840511190087385094),(1789,1135034108012314654),(1793,1012738319093439244299231444996),(1795,1302673),(1800,562164084452805736193325944638179182616626),(1802,8560329705973257527431),(1807,1026875694917271576),(1809,27716837426),(1814,15504023750),(1817,1139536056761630750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755182 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc37c83bf04b1 0x26c40758b6303a2 0x46c492876309de 0x191c5e087df0fd2) (w 0x1fc349823f0672 0x2d0a11fc001003a 0x88c44a899707de 0x14c44e7899d069e)) (q (w 0x221c16085d705ea 0x3f444d800310de 0x74349823f1782 0x1b241d442598002) (w 0x46c41f81d105bf 0x226c5e080fd04b2 0x7403f8693047e 0x154c708401d8002))) (q (q (w 0x13bc338852b0fae 0x262419284d909b6 0xde4100832280ff 0x96606b801a847f) (w 0xc9c33885530fad 0x2fec4bd42f191a6 0x3842190c10901fa 0xbc620488d305e2)) (q (w 0xbc418083210385 0x1abc001852b0036 0x136c26c87df0fd6 0x2f0432387e112ee) (w 0x7400482590002 0x6c08480a48387 0x191426981c309d6 0x2c1400480011782)))) (q (q (q (w 0xe2c051401b8002 0x7bc68381b50d92 0x3f408d87351036 0x191c4128bc10fd6) (w 0x74000801b036e 0x21ac5c3401b8012 0x9e441c83550147 0x1a4c07e831901ae)) (q (w 0x7400d80011782 0x9142b88830814b 0x11941a985e10446 0xd5430b830110d6) (w 0xdc44c6882e8387 0x13642a583250406 0x20e439f81c31072 0x1abc07e80091046))) (q (q (w 0x1a4c01f89c50fd6 0x2f043ef892509de 0x1f844bb80a50002 0x70e00e801b0c8e) (w 0x2f0426986450361 0x2d9c15d89088363 0x136c21a843b03df 0x213c15d8e3284b3)) (q (w 0x9645d8843b0836 0x13bc34984350012 0x25dc26d87df124a 0x2f0408486470fc2) (w 0x6c05281c30362 0x1a4c00d40098002 0x6c16f88388037 0x46c40d81cb01fa))))) (q (q (q (q (w 0x400481b71782 0xaec42e88ba8013 0x1a7c4da8a271c3e 0x10d421d8437087a) (w 0x734582814b0136 0x34400080030472 0x6e004801d01b2 0x5ec1ff8ac70511)) (q (w 0xf4c36481b50716 0x1da2052c873107a 0x289c38b8d490caa 0x13bc21b89b509ae) (w 0x1f843ef869f124a 0x6c18186470782 0x3440a5809b0002 0x524004801d01b2))) (q (q (w 0x52c02c82388037 0x108c1d4405983ba 0x122446188bb0293 0x294277843b03ba) (w 0x1f7c07e811b124a 0x6c02c86471782 0x400180cb03ba 0x994147401b8012)) (q (w 0xc11c81cd03ba 0x1fa052c01b0012 0x1f7c3578977124a 0xc0c32387eb0fc2) (w 0x26c00e8001014a 0x1fe00d80090296 0x162052c5f5117d 0x80c66340598006)))) (q (q (q (w 0x136426d80230526 0x1abc4bb8989064a 0x1fac3f087df022a 0xc0c32383c11782) (w 0xc00d807f00b2 0x52c04d801d0002 0xe0c442401b8012 0x904374405990e2)) (q (w 0x168c2a689530b06 0x120c25c407f8c72 0x15fc30e8a4682f7 0x2f8c2d385e905aa) (w 0x22bc32e843b1152 0x34ec24541b1886a 0x6c416082bf036f 0x3f4001805903ba))) (q (q (w 0x1a4c32387df138a 0xb7c41e40598196 0xbd430541b1910a 0x34ec0e1c5a70bd2) (w 0x10ec48486c90fb6 0x73607e833916c6 0xa240c9836917c5 0xeb44fb42398dd2)) (q (w 0x8e211bc2370e26 0x8dc15786e91946 0x213c03f884d047e 0x73421d830305be) (w 0x10d43f586af0e6a 0x36434e86f50d4a 0x3440a5809b007e 0x3f400186930362)))))) (q (q (q (q (q (w 0x16408d81dd0196 0x191c3ef892509de 0x74000801b1782 0x4c22b40598012) (w 0x271407e8382839b 0x1f7c3498003110a 0x6c0008bc10c8e 0x7b211bc00310e2)) (q (w 0x7bc45741ed8026 0x38cc1b8898c83df 0x22a211cc09b18da 0x23ea03fca3900fe) (w 0x2ccc0e78a470c72 0xc0403f865d069a 0x44c35280bf0fae 0x1e5428d81ef0472))) (q (q (w 0x10ec21b841b083a 0x10d407e814b0136 0x136c26c8487007e 0x1a4c3f586af046e) (w 0x2f043ef892509de 0x25dc02c80090002 0x7400d86470fc2 0x8c1bc8cc680ff)) (q (w 0x26241928203017f 0x136c03f8303022a 0xfc349805909b2 0x1abc4bb892509de) (w 0x2f043f587e10fbe 0x52c04d801b0c8e 0x4001801d0012 0x261e182888003)))) (q (q (q (w 0x73c31585a7118d 0x7618781ce8037 0x1663748b0d0511 0x1fe038812702c9) (w 0x220bcc12102f1 0x10746ad40098792 0x33c06a86a883df 0x25dc2a485228407)) (q (w 0x12ec2a042378f62 0x36434f89b48473 0x8fe26d84d701a2 0x96606880d918f5) (w 0x9e621d8add09dd 0x16b42e7863907e5 0xa4c103428f991a 0xaee4fc83fe8527))) (q (q (w 0x88c12285711209 0x22f215fc5b90b6e 0xc44086930172 0x241216ac001112e) (w 0x1f7c58d89c514ee 0x16e42db864705e3 0x416a890f0cba 0xc860f18a0c85ab)) (q (w 0xc0c3238e230fbd 0x243c32e82f0864f 0x16e42db86930c8e 0x308415f42f18002) (w 0xc9c45588bd1612 0xbc445e8ac10c4e 0xc9c45580031102 0xb02000c00105aa))))) (q (q (q (q (w 0x7440b44003836e 0x25ac5a141b78252 0x15dc2c142bf9682 0x1d7422c42d58b52) (w 0xa24061836e85e3 0x246c30d820b11b6 0x90c37e8bbd065a 0x1e6c48c834b047a)) (q (w 0x6ac1984327861e 0x418783270c6e 0x77428981688357 0x9ac14d886a8657) (w 0x8ec51343558696 0xdbe4508b568477 0xd7a1c1cd4b1129 0x35d4139435f8dfa))) (q (q (w 0x12b414482f5077f 0x16a449888c705a2 0xd3c18a862b06a2 0x224c3be8ad48783) (w 0xf262d4864a8787 0x236a1eac20d14c5 0x1602090c121024e 0x1d8468643db8bda)) (q (w 0x7d4111878904d6 0x10ec3c282bf1682 0xbac36585a7120e 0x106c2a880010be2) (w 0x17c417586ca87df 0xa2450f8b8887e3 0x136c06a80b487e7 0x25dc4338929124a)))) (q (q (q (w 0x24fc62a86d10d9e 0x6f4087841b00d2 0xfe60f0853e816b 0x108e26d8a651265) (w 0x337a220ca17143d 0x37cc15f44539992 0xbac41389070f0a 0x2afc648860e88af)) (q (w 0x9a43c289070bda 0xc4c070833303ea 0x115c03a807111b6 0x13ac3e5839105d6) (w 0xe4611c885e84d3 0x173222fc4bf144d 0x1bf42b0849105d6 0x3ac1968b1d0a3e))) (q (q (w 0x120e2d682110c82 0x9b416682c90d1d 0x236a243c6fd05d6 0x9d4136848b808e) (w 0xcb448d80b101ca 0x8442d684871076 0x12464ff817e890f 0x1cbc39989770daa)) (q (w 0x59403a88da894b 0x16b42b044a780fe 0x176c14444a98b9e 0x2c5c5318288899f) (w 0x9d416187cb1076 0x144c3f644fb84e2 0x1d403887a68a37 0x3ac37e832c8a3f))))))) (q (q (q (q (q (q (w 0x2ba44d68a148a47 0x116400c8b9e8a5f 0x45408e87b50ec6 0x10ec66e87850ab6) (w 0x13ea00cc41b0a92 0x178451744fb8422 0x14c621d8aaf08aa 0xd0229bc20308dd)) (q (w 0xc46c4454b8e5e 0xd1a2aec5650ac2 0xa221a3c4430466 0xcc419683110416) (w 0xa84201456d8dfa 0x8822b7c1d7028e 0x15de14c82d50016 0x22544cb8add1681))) (q (q (w 0x9c42bb82728b47 0x2b2c26b45778c3a 0x16e66a288528b6f 0x14541fc8817016a) (w 0x441b84eb09a6 0x17360be885e816b 0x176e01b843d15b9 0x55a35acadd19bd)) (q (w 0xb4452346c1985e 0x1f6a362cb8713be 0x3ac19346df9892 0x152411d43278002) (w 0x22b419388368477 0x335a193cd4f0002 0x2dec48385490836 0x32c30e86411202)))) (q (q (q (w 0xf741af886a8dcb 0x90c372835f8696 0x6ac07280f511b6 0x1b9618780010ce6) (w 0x3f4084897310a5 0x240422f89068ddb 0x1bb430e864116f6 0xd7a379c001061e)) (q (w 0x39407a88db0486 0x1bcc000830f0356 0x11422b41ab8dca 0x2cdc480828901fa) (w 0x267c3af88db0cc2 0xd7e4b18a091406 0x244a22bcdc10d9d 0x22b40d5800106be))) (q (q (w 0x6ae1938d4f0002 0x2784193c67318b5 0x8ee20d85490476 0x27ec2bf88d70b01) (w 0x8ec48385e90b4e 0xd7e30e800109d6 0x2402372cb1b120d 0xd7e000864106be)) (q (w 0x189c08d8c6510a5 0x148c199828107de 0x7d41f7c00101d6 0x169c48089070032) (w 0x19a419c80050b5a 0x52c0d5835f0002 0x15b410583f08de7 0x448080eb07de))))) (q (q (q (q (w 0x14c42e285b687df 0x1dec4e2841b0a92 0xfc6513877f0ec2 0x1bcc241866907dd) (w 0xd7e0d5835f09a6 0xd7c05a84871201 0x40d58339000a 0xfbe034881686bf)) (q (w 0x41af80b91181 0x9a61d182688173 0x12a403a80710825 0x84443285ad09f6) (w 0x2404134895c86bf 0x257c429426986be 0x244c4a682690236 0x6e421142698002))) (q (q (w 0xe9429780cb0a7e 0x188c64643a38836 0xe8c48082110952 0x134c13488370a2a) (w 0x4489894d09d6 0x241a05cc1ab0172 0x2d0411184351826 0xecc492892b19be)) (q (w 0x72c0ab88530d9e 0x205c29f81c100d2 0x145448083f90b5a 0x1427584d3016a) (w 0x441b810f0672 0x6ae3398556816b 0x2e2134c3270f0d 0x334c47d40b99a9e)))) (q (q (q (w 0x353411d8894864f 0x226466988931a96 0x17c4365423b8002 0x226a1cdc38b0736) (w 0x2d0211dc0b90476 0x9a62a4845f04d2 0x12cc403806908b5 0x201a1d1c5411a06)) (q (w 0x7840ab848380d2 0x153433644878372 0x449b88988953 0xa242df83da89f7) (w 0x2e427d823a8a5f 0x1e1c4bb89c28173 0x152420d8b410f0a 0x136c18f855a8477))) (q (q (w 0xc7e4bb87b10ed2 0x11bc0fa8c7519b9 0x154638822304e2 0x116422a8b43179e) (w 0x10ec18f875d0f76 0x106c05c85490476 0x12b405883be89f7 0x73c00d83151262)) (q (w 0x9141e0401b848a 0x26bc18d877a877f 0x5e4253431b89b6 0x13c421b8b288783) (w 0x1e040bf44a789e6 0x1c8c39489250daa 0xb5612282d482ff 0x88c1228b43120d)))))) (q (q (q (q (q (w 0x16de56b840e8adb 0x10f42ed80391441 0x1b2e16182508bb7 0x35b2379c2230685) (w 0x1cd46b746f58766 0x14b429586cc8def 0x154e2a984da8df3 0x35bc1a182b70e75)) (q (w 0x1bee3378556856f 0x152420d823b08be 0x8ee5a087870f62 0xbd42ba8a1f165d) (w 0x9d4111823d0692 0x24042d6821304e2 0x2d043c487bf0476 0x449789070876))) (q (q (w 0x228403a80b901fa 0x441b89130002 0x7d466e890088bf 0x90c282826b0b5a) (w 0x59406580df11b6 0x24bc48381dd1b62 0x141600082c105ea 0x420d87b90ad9)) (q (w 0x184425e842e8aeb 0x15d448085d30b76 0xd3c48382670876 0x1c446d8317039e) (w 0xbd4282805500ea 0x117c00082c109a6 0x15fa0e7c001106e 0x17a423d8623089a)))) (q (q (q (w 0x8ec48385a71636 0x448984eb0aa2 0x9d417a871488bf 0x24042d6821304ae) (w 0x484093807508be 0x8fa12bc0fd0002 0x25dc4ff873d0232 0x1cbc39985350a66)) (q (w 0x2dd41d989431ada 0x95c429423f86f6 0x244c46c80b9047e 0x73c00088ad1182) (w 0x28d212bc001106e 0x32c1e043d987b2 0x16ec480841b0ad2 0x214c2698db1085e))) (q (q (w 0xf0600081dd17b2 0x15040be84bb10bd 0x7745ec898508bf 0xf641e082888a0b) (w 0x442981dd0d92 0xc0c1bd88d9047e 0x244c46081cf115a 0x95c00088370172)) (q (w 0x2d045be8906839f 0x1b3c6e989251202 0x205c0e081530da2 0x13ac28a80d707f2) (w 0x1bb211fc4d30296 0x214c1ef868d0c4e 0x22b411f82578212 0x405c814b016a))))) (q (q (q (q (w 0x446081cf1226 0x73e0f18488816b 0x68c69540b5816a 0x13645618a730f06) (w 0x275a0d1c10901ae 0x64211fcd4d07be 0x184c0658193054e 0x106c331817d0ad2)) (q (w 0x2f6423d882f1aba 0x1d8467e846e8323 0x176c259878918ea 0x14ac26a8541094e) (w 0x3502153c3030a5a 0x13cc41883c1886a 0xa5402644899682 0xc8c33d83ad0762))) (q (q (w 0x1abc3fb834116ba 0x12243c687870e6a 0x15441bd8303054e 0x31aa153c0d901a2) (w 0x10bc0e1800b0052 0x2c42dd820d0ba6 0x129e36483d90fb6 0x3f424482a708c1)) (q (w 0x16c42698191094e 0xdec18180050336 0x2e411f882317b2 0x146c41280b50a36) (w 0x70c38a4191816a 0x335c2e285311152 0x15a43ae87bb0c2e 0x35c4538a391ba6)))) (q (q (q (w 0x13cc1e088a8854f 0x70418643c19682 0xf043c686d702a6 0x151c3dd8a7688c3) (w 0x158445485e11b8a 0x174c0e1860b082a 0x1f6c17a85bb041a 0x35c23080fd0d92)) (q (w 0x16c41538633054e 0x5fc49041c3847e 0x2d40e1810f054f 0x2e41bd80b901ae) (w 0x43c06b82a68387 0xdfc25282b6854f 0x2274181810f054e 0x8fc0c880d70386))) (q (q (w 0x64605a80b90336 0x278427d87b10df5 0xfc42a4852d0a56 0x352c41788310836) (w 0x146c2d88d4d0c66 0x54a0e1c09b016a 0x1b4442782b7837a 0xfc606b8dd30476)) (q (w 0xc9c0de8d011681 0xc9e06b83f1109a 0x88c6e987bb1685 0xd3c426884f07e3) (w 0x2e419380fd0212 0x22e411d88ba864f 0x352c193897b08c3 0x2e46a686210c66)))))))) (q (q (q (q (q (q (q (w 0x12260e18191016a 0x371449283c11471 0x6f40a986d10d9e 0x35c15388410212) (w 0x19b2253c37b0783 0x8ec18d88bb0a8e 0x9e211dc8b91422 0x22ec1038063083a)) (q (w 0x1c4c18e86e714aa 0xd0c1dc82230d76 0x5fc2528a3f1ade 0xdfc338823b0aa2) (w 0x35c12982a706ee 0x68c296810f0606 0x129c44e88430172 0x6440e18489000a))) (q (q (w 0x5fe05a85b10172 0x18843198d4b064d 0xdec1e080b51a9a 0x64605a85b10172) (w 0x35343198d4b08c1 0x72c0c888430212 0x2d405c817f0386 0x6460e082b282ff)) (q (w 0xec420b84371b55 0x108c5368cef14e6 0xde41b98191125a 0x43c06b88dd054e) (w 0x20e411f88af0396 0x18cc5b341918a36 0xc0c45941a39a9a 0x25dc0d184da8387)))) (q (q (q (w 0x4240de81530da2 0x20e406b819110aa 0x2e428d817f1186 0x16a432840b5816a) (w 0x252450088b282ff 0xb5454e85768323 0x16a41e4861d048a 0xd0c5808cde8347)) (q (w 0x334c0d14207924a 0x1e0c1f386f68347 0x106c15384db0846 0xecc496423b81ae) (w 0xf5c3b8423f837a 0xa9e0dc840284f3 0x116a05ac1cf0169 0x31d419242b38072))) (q (q (w 0x1db41d68373068e 0x8dc3b4846f0e3e 0xc0c05a8669134a 0xc0c2a585490172) (w 0x1d8415942378172 0xdc21e87891442 0x136435984f2806f 0x1ccc4bb89ff09b6)) (q (w 0xace18183410e5e 0xbce17982e90511 0x6d218dc8cb09e1 0x2fc52c43278b9a) (w 0x8da05fc0d7064a 0x14640a782b10766 0x2d433480b9144e 0x2d40a48907097e))))) (q (q (q (q (w 0x24ba11bc00111b2 0x169c00d88a100ea 0x1dec4928b41120e 0x20dc275841b09b6) (w 0x363c1a042b18002 0x106c26d87830e6a 0x1e6411b43478606 0x12cc181803718ea)) (q (w 0x7743618541115a 0x20dc46c80b50172 0x8de15880378002 0x8dc158c3471159) (w 0x405a80b9006e 0x8de2f388c0806f 0x14144294347906e 0x1b0c45683738236))) (q (q (w 0xde607e80010196 0xec622a84b30a81 0x106c26d877f0ec2 0xdc276837903ba) (w 0x441b80b5068e 0x8cc2218a20806f 0x1a7c1008df0868f 0xc0c2ed87850636)) (q (w 0x52445682af120e 0x236420d86c30752 0x2d406c80d1006e 0x441b80b903ba) (w 0x20dc36180b4806f 0x2e401b82b10002 0x2d411b8001016a 0x22b201bc001106e)))) (q (q (q (w 0xb7c429811b0006 0x2d406581dd01fa 0xe01b8001106e 0xd441a78621148d) (w 0x136c3bd89c50ada 0xa0432e80030836 0x2d401b80fd0582 0x175c14440038002)) (q (w 0xb7a11bc6850403 0x46c42981d101fa 0x20dc05a8003115a 0x12a001c0370002) (w 0xf845404037875a 0x6b4480404b8bee 0x405a80030563 0x14cc1d982b28007))) (q (q (w 0xb7e37489528567 0x8e464684bd1871 0x184433080b08637 0x16b42e7831b191a) (w 0x13ac2698bda8637 0xeb600183798296 0x24f42998535023d 0x29cc368897709b6)) (q (w 0x214c08481bd02a6 0x236405a8669075a 0x405c800301ae 0xeb66e986d0823f) (w 0x1a321e0c3db0511 0xde442943c9948e 0xa1bcc10f047e 0x408f88c114f6)))))) (q (q (q (q (q (w 0xf8628985428007 0x1ec418f865317fd 0xade08482b6863f 0x2d605a89370005) (w 0x15921f3c5e113bd 0x106c18f442383ea 0x2c217431f8a92 0x11864e286188887)) (q (w 0x26aa1a3c11d068d 0x2882244c1fd0836 0x1182253c22b087a 0x15643db87af0e12) (w 0x1186181854903fa 0x2e1a25fc6810775 0x180417644fb8776 0x14c605e834e8a0b))) (q (q (w 0x12242a5c617135d 0x7ba244c1fd0836 0x8b462741ef880e 0x33022b4c895110e) (w 0x11922b6c34b145a 0xe9e37483a70be2 0x15d619488030fe1 0x15de32e86310d89)) (q (w 0x27e22e6c1d71079 0x214a2edc3ff160e 0xda44fc445f88be 0xe7c4ec83fd0326) (w 0xcdc44c84890196 0x220c41b855103d2 0xcde2bb80010006 0x419b8d351201)))) (q (q (q (w 0x16f430543378aee 0x180650285e917c6 0x241c19b86138b12 0x180441846538aee) (w 0x293a338c3370b12 0x27e44ca46818c72 0x173c588838d0f92 0xe3632e858910da)) (q (w 0x184c1c685e710fd 0xcde32983370ce2 0xe36449859910dd 0x42c486011209) (w 0xcde19b85771216 0x1cc438287bf0c31 0x27822f3c30303fa 0x15244b789530f62))) (q (q (w 0x12fc48046018b2a 0xff60f4860107fa 0x7a41fe82bd1105 0xaf62bb8837066e) (w 0xbe1298551005d 0xbe017898d1201 0x2e42c6835f1201 0x263c44c802f1106)) (q (w 0x20dc4858337057a 0x2017c39f0aee 0xbe19b802f0b22 0xa4e51f82931241) (w 0x1c9419442bd8dce 0xd7e2cd8488866f 0x29ea1fec4b30a85 0x292017c02f0aee))))) (q (q (q (q (w 0x2794588860b0cbe 0x35542af82a10532 0x18e42e7854d0ac2 0x16642c988b91176) (w 0x218a052c58904a6 0x164445c88bb0b9e 0x405288730b2e 0x29601785771182)) (q (w 0x432e858b03b5 0x76e01785771182 0x15842a685911175 0x173c2ce88730422) (w 0x42c481db1172 0x18f42bb802f1182 0x309411b402f814a 0x29634186230cc2))) (q (q (w 0x76e2eb829b0c15 0x187c30d81810a51 0xa862f38d9c846f 0x12fe2eb85f908c9) (w 0x185c18383051bb1 0x192c25f81f28bf3 0x10d452841f38c62 0x304c300c4b30b8a)) (q (w 0xb14164860f0c16 0x151c0ed83630512 0x169433685e917c6 0x184e4dd845883b7) (w 0xa22329cc891061 0x1ac0bd4671984a 0x1ecc22c8455029e 0x283c2d286530876)))) (q (q (q (w 0xd6463a87790f32 0x1fec06b875d0136 0x19a42cd84890836 0x18c40f988ff06e2) (w 0x5ee3188952829f 0x31d43fe86690d29 0xdc43fd875d06b2 0x53c002841b02f6)) (q (w 0x23fa0a7c59b0912 0x254a0a7c14f0c62 0x119c08485a303b6 0x208403686310cd2) (w 0x166c51b83391912 0x2f3415f417b9126 0x6411681ff0786 0x221c55988950ad2))) (q (q (w 0x222c449859b02f6 0x18c45548631029e 0x1b5c15b80568033 0xce4334802f0f06) (w 0x207c20d80d709b6 0x12cc1f040579912 0x1d7441e845503a2 0x163421d831f0322)) (q (w 0x8ec40f8ab310fe 0x106c02b88710606 0x15e4378631005e 0x6402b8cc310f9) (w 0xa240c083908033 0x64c2eb861d184a 0xe9c4d38685014a 0xe9c25f868480af))))))) (q (q (q (q (q (q (w 0x20dc0ee80cb00ae 0x214a02bc35f01ae 0x1fec39788b30096 0x106c2cd83710dd2) (w 0x117a025c303005e 0x1fe43db87351166 0x269c34281930b8a 0x15c45683030096)) (q (w 0x774065841b0b36 0xbc1af80d7106e 0x1ed43b183b08097 0x12c483843b12de) (w 0xd7c06b883703ba 0x220c158859b0836 0x32ea00cc0191132 0x704607404b8b3e))) (q (q (w 0xabc366405780ce 0x53e33084ce814b 0x1a1202dc05b02ad 0x53e3748683029e) (w 0x2b7a0bdc52102e9 0x7dc19141818bee 0x7ce08e84a683b7 0x35c211dc0ed1a35)) (q (w 0x164c6d2431f861e 0xec62cd896e8723 0x53a1e1c6fd07e5 0x102438b414f8c72) (w 0xfce18786a687c3 0x261211fc107047d 0x8c415a4409838e 0x117e2c78460856b)))) (q (q (q (w 0x186200dc5a70035 0x1634557446183fa 0x122620d8dbe88cf 0xe6a06fc0df02f1) (w 0x1b45704179873e 0x129e3be8dc88737 0x6225fc3b31b31 0x14643ca44cf9362)) (q (w 0x148649b84ce8a33 0x5622b4c42f0ac5 0x18422d1c1c100d2 0x1c14230461985d6) (w 0x14841bc4461938a 0x60416f4379805e 0x37245a08901120e 0x1b443678977124a))) (q (q (w 0x2ec44298109056e 0xbc00c811f0b12 0x20dc1bc88ad1216 0x241a0c0c5211132) (w 0x18e4480858d16f6 0xde445681810c3a 0x20dc0178019023e 0x60629088991216)) (q (w 0x47c32e858d0dc9 0x1484485802f0032 0xde418d890086f3 0x148400c818103a2) (w 0x34cc13c8c6086f3 0x9142f48be31142 0x24042c689070036 0x22b400dc589035a))))) (q (q (q (q (w 0x46c15986f484f3 0xde408f885304f2 0x13ac44c80190302 0x148446c890b0cd2) (w 0x36ec3bd4019805e 0x19e458841818f06 0x129c25f890110a6 0x241c21d8595045a)) (q (w 0x22b432e802f1636 0x662908019187e 0x2c6c483858d0561 0x242c00c8883023e) (w 0x6632e802f0a42 0x6d208fc6b10d9d 0x185c51041b582fa 0xc7213cc10f08a6))) (q (q (w 0x295c1b742b18592 0x15ea159c30f063e 0xdbe2a685a10bea 0x2fbc33082a50305) (w 0x267c1d287c50d0a 0xde60e585408307 0xe9611685951649 0x2f1a229c0cb0305)) (q (w 0x1e343c487350f7e 0x16414380da894f 0x163448388630bae 0x8e403f8901089a) (w 0x1660ee85890636 0x64421d865d0dc9 0x22b4181805910a6 0xc01784eb0036)))) (q (q (q (w 0x20dc06584cf1216 0x2264290801901ae 0x32c36340038a42 0xe001863d0032) (w 0x21b443e858b10fd 0x16742cb887c8033 0x2c4142852e8037 0xc2cb8000805f)) (q (w 0x1fe2c888fa80b3 0xc0008bbf00b2 0x164444a4003835a 0x1fe2cb807e80b3) (w 0x7f44d287b10ae9 0xa1e4d28bfc81b7 0x18ec32e88cf128d 0xa1e2cc82868637))) (q (q (w 0x16a416a8051118d 0x34cc152822085ab 0xb14144422184da 0xc161828324858b) (w 0x9821e4c63b0791 0x7f46de44bf85c6 0x4c00a840c899f 0x139a290c42b084e)) (q (w 0x10c400a852f8822 0x16a218c013001e 0x131c4f9405b821a 0x7dc026410d8cbe) (w 0x7046a9404d83fa 0x14181804c8aeb 0x274400a404d8672 0x175e0878a828af7)))))) (q (q (q (q (q (w 0x26c34c86bf01b9 0x26604c80a881bb 0x1fec054c0cb16fd 0xca2329c63b01b6) (w 0xca22bec7fb0afa 0x1c94675467993b6 0x16f41fd469582a6 0xfdc2fe45bd92fe)) (q (w 0x18ec17d85e50b7a 0x16f632e83c887ef 0x179608d810f1035 0x1abc6ce83e91b8d) (w 0x2a2a1f4c3030e6a 0x5622fecb43151e 0x1cb422d4337866e 0xa3c32f85208d4f))) (q (q (w 0x1bcc2c1428f991a 0x1ac662381728b07 0x1fe2359c63b1989 0x18942e284e7082a) (w 0x185c6bd867e8d7f 0x18ec3298dc70c4a 0x1a0a329c1fd0f62 0x194c1b886850d7e)) (q (w 0x1ec431d80db0196 0x191c3f587e10d5e 0x27da2ccc59901b7 0xecc6c146539b26) (w 0x6140a281b110e2 0x1f7428783a7021a 0x13ac3348873010e 0x36c47f410d898e)))) (q (q (q (w 0x6206dc63b021a 0x6633e80db1636 0x307c57885990399 0x1acc4a385d50032) (w 0x20846da88868033 0x265c28783a70c8e 0x307c13d8b1b0fba 0x641c6865d18c6)) (q (w 0x117c1d388ac8033 0x251c2e28b1b120e 0x240444c88830cba 0x6b431d89530032) (w 0x36e1168b428033 0x156a00cc9b10031 0x166c086c1ff083e 0x6c61e98d12828b))) (q (q (w 0xa221c6c3f70031 0x19841ea80b10be6 0xf562d685cf0c46 0x18ec27485d50861) (w 0x77469043f78fba 0x22cc32c881a883f 0x1fac1b287350512 0x357432384c7010e)) (q (w 0x318c4a9831b0b2e 0x18ec20f8825105e 0x107c41044e98606 0xb040f644e989d2) (w 0xfdc0ad8c630636 0x56e2878d210fba 0x56c411831b0145 0x1cd46e640a389d2))))) (q (q (q (q (w 0x191c2f887eb0d1e 0x2c6c1b2807f0512 0x234a0adc4c7010e 0x10c457880cb0b2e) (w 0x56e1b8830302b6 0x1d8c4cb81850745 0x131c04387e91636 0x56c5b7827b0c8e)) (q (w 0x197463189530636 0x1a462a415b8c76 0x210414b830d0dae 0x19641d381850fd6) (w 0xd9403f82890c8e 0x197426380871636 0xa5e18d863b12a6 0x254c14b83a703d9))) (q (q (w 0x56c051863b18c6 0x28e60f89b10146 0x61411086050a81 0x17c434782c91362) (w 0x131c04385bd05d6 0x318c4a3895310be 0xe3400c80a30c76 0xf5414740a3983e)) (q (w 0x6600c80a3191a 0x28e116843b04f1 0x31520adca9b1add 0x36a0f6cd610d9e) (w 0xe6a110c3e90f86 0x2ac400c4279950a 0xa3e58d88e48033 0x271414783e708cd)))) (q (q (q (w 0xc32e86470fbe 0x238c47585970032 0x1b1200cc0030032 0x15dc00c428f8cba) (w 0x28e2ca80a28033 0x6214bccc311d5 0x285c4354019835a 0xc3603584be8583)) (q (w 0xb5c306431b83ea 0xbbc144438d8966 0xe8e0308de485df 0x160a1d3c0611511) (w 0x36d21eac43509da 0x33435443e78876 0x10ec52243e981a6 0x10c62e6887287ef))) (q (q (w 0x36d225fc4c71499 0x18c5a444e9932e 0x10ec520823489db 0x1604029844c846b) (w 0x271411a455b8afe 0x2a4c1354235924a 0x204107852305d2 0xa220ecc07703b2)) (q (w 0x1994612857f050a 0x281434586230cc6 0x3332174c3cd0bd2 0x2cb22c1c1fd0b36) (w 0x310c2bc459981f2 0x186c30f868909ee 0x15e6283864d0ca2 0x16f6262850109ed))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a2e6c6311901 0x187c27b45eb8bd6 0x18c61128de28be7 0x26c34f89b501b9) (w 0x127624e84ee81bb 0x34c3188ad10685 0x932330c303019a 0x19f62c0857f00a6)) (q (w 0x106c513859b0355 0x1b543c084908357 0x7ec20e89aa8923 0x1afe1648af88d67) (w 0x113a361c10717bd 0xd5c4ef46c59886 0x2382372c53b06af 0x316422d46ed8032))) (q (q (w 0x1fa436b876302ae 0x41435446f38fd6 0x55c544846f01fe 0x1a437984b5096e) (w 0x6ec46288e70a2a 0x191c3f586d71056 0x223c37285170c8a 0x1494408865f133e)) (q (w 0x11bc4e486ec88df 0x294a237c849193e 0x191423781cb171e 0x11bc6468aac88df) (w 0x26423e446f8cbe 0x21ec215881305e6 0x3784477805500d2 0x1ec43b18be708ba)))) (q (q (q (w 0x164432387e10fd2 0x12cc20a814911e2 0x62c2e2854109ce 0xf241b281850312) (w 0x20b4341867f0a52 0x6431d84c70a02 0x1b9432f89d108de 0x143c28486ec8133)) (q (w 0x200204cc6e50132 0x328a0a4c1c1037a 0xc4484185873a 0x1a44084189911e) (w 0xbce20d8be68317 0x36821cec0691741 0xc474446f80ce 0x12f413d44b591ea))) (q (q (w 0x139e2848cec896f 0x1496207841109ed 0x18ee2fa84470afd 0xc72341c1eb0159) (w 0x137a376ce2d00a6 0xdfc0ed46f78a42 0x86c58e8a8683b7 0xe401d85728df7)) (q (w 0x13da01cc73702ae 0xeac381403b8c5a 0x18840fe8b2b04c2 0x330c32688e30c36) (w 0x165440881bf05c6 0x5bc43c805500e6 0x21246a588e513ba 0x8ec09187a10252))))) (q (q (q (q (w 0x25f4476837b025a 0x77423f888f0a26 0x1ac38182608253 0xc544fc423b85c6) (w 0x4a442e88b48e07 0x93c0ee8ae28253 0x18841a6834f0592 0xd36289851b0c9a)) (q (w 0x36da094cd4b0252 0x1ebc6ed8dc7021a 0x16342a486ff0e46 0x11ec5518272821b) (w 0x130c0f085b1015a 0x1b40c5887905fa 0x36e44248c5500aa 0x15dc21d8cd10d9e))) (q (q (w 0x4320c5c1291056 0x21e403685fd19a2 0xdec0c5861b1a9a 0x4a441588e7118a) (w 0x238c2bb88ed0876 0x43419088b4821b 0x62e22b8156821b 0xf7c2bbc6591981)) (q (w 0x22d40c581bd1092 0x353443c806d178a 0x434447830f0c6e 0x4362b581291056) (w 0x3f40848ce31091 0x436094882b021a 0x68e2d48a290345 0x4342d4cd4b11c9)))) (q (q (q (w 0x56e181815a821b 0x18cc2b28d1d130d 0x1a4c3d247118b56 0x31c421c84548e2f) (w 0x1c7e0688df68e33 0x34ba392c5930c8d 0x1a3434786250bde 0x1cf6255844e8e5b)) (q (w 0xc0c39184610e4d 0x1c9e5338cde88c3 0x1cae0fe872b1b95 0x1a3a39fc1c11b01) (w 0x141c27b4741879a 0x142409584fc8e87 0x33c06a86a48e8f 0x1d7e0368da28e93))) (q (q (w 0x372226fc50109bd 0x13823b6c39b14ca 0xbc2bf476f8a1e 0x169c31186630cca) (w 0x244a017cb1b0bd2 0x4b412347738032 0x48c09687a8848f 0x143c20d88e08eef)) (q (w 0x1cc03787a88efb 0x1a76066869c8f23 0x8d2393c7271241 0x17aa11ac06300ba) (w 0xc0c13c45eb888e 0x8b421d8a2084f3 0x8cc08f81568f27 0x14343f6411f80ba)))))) (q (q (q (q (q (w 0x1e5e4e589888f2b 0x30da256c4ad09f9 0x1b45f0479980da 0x1e8e22384f68f3b) (w 0x18c23d9c06d1741 0x71c06f47b986ee 0x1096240842481bf 0x9b2240c50b0c9d)) (q (w 0x11846e3450b85f6 0x3b43b7464f8606 0x138c0148afe81db 0x7740768caf02de) (w 0x22623a80888edf 0x1a22169c2d30141 0x17fc13d87c98cc6 0x1944564853b097a))) (q (q (w 0x6444d47cd8a26 0x13f449485c08faf 0x22422e0c4350dfe 0xa223ebcb830fae) (w 0x33d40c447d985a2 0x31720c4c89b0fae 0x34f42b947d783be 0x12da3eec5490b2a)) (q (w 0x16ac32444b78976 0x1fbe2838c9a8fdb 0x184430782a90fb1 0x186c4aa47d986c6) (w 0xf1c4fc8a5a8fe3 0x1fc63f8861b0d1a 0x192c0f185050805 0x141420047f59132)))) (q (q (q (w 0xf4444c864b03c6 0x1fc63f887f50716 0x10ca3fac38b07fd 0xc2431840318062) (w 0x7fc43b8c0a8ff7 0xfee38183fa8ffb 0x1002381c50715b5 0x174419d480383c6)) (q (w 0x1fcc227433b8a42 0x4f427f48279576 0xb4e25782d2906b 0x176031805d0d3d) (w 0x12be71686ed0899 0x226a02cc05916de 0xbc437483b8d26 0x215e49a84f69083))) (q (q (w 0x43c41f83df110d 0x2f3c637485d8212 0x1a1411b820090c7 0x1ba44d3827b05be) (w 0xb7e2cf85ea8403 0x30b2078c0f109c9 0x175404b44e585c6 0x277c168809911d2)) (q (w 0x1a4c4768b87183e 0xb4249842e812f 0x266069869c805b 0x183c34486650161) (w 0x124e24d849c8163 0x127609681230f41 0xb161b1829b0589 0x174431f82b9092d))))) (q (q (q (q (w 0x17ae53081548573 0x88c2558a2504bd 0x1bb418e85e9089a 0x1a7a34ec59f1c5a) (w 0xcc207fc0ff020a 0x2462082c30f06c6 0x19040608105018a 0x2ef405e89188183)) (q (w 0x304317836706d6 0x306320830f0a9a 0x15341248cb90511 0x14c2062c0c10c82) (w 0xcd2082c0c5061e 0x190410b85610552 0x31408283c10493 0x306187854d0182))) (q (q (w 0xcd414484d11675 0x11342ae85d308f2 0x1904005821b0ac2 0x15fc56f824b081e) (w 0x304187854d0b02 0x157412440c58bd2 0x1904187854d042e 0x9263208cb8820b)) (q (w 0xdae2b28a870819 0x15fc125840f0436 0x304320854d0b02 0x32c2062c5e9018a) (w 0xdac10d824b881e 0xdae320854d0182 0x19c21e0c44b1c29 0x1594214800f0cce)))) (q (q (q (w 0xc3c082840f0436 0xf041b580c10c82 0x3146a084470a9a 0x3162658a0a8183) (w 0x190410d84290acd 0x3062cf80c0820b 0x86e1878a5711bd 0xdae41580031059)) (q (w 0xf0643c800310f5 0x112e31f85210abd 0x1346475800311ed 0x21ca298c3150ee1) (w 0x4c43bb4671805e 0x1bee07c86fa8dd3 0x1df23bbc6631581 0x165c64b477d8a12))) (q (q (w 0x226006808890cb 0x1f621fbc59507ed 0x190415947d9858a 0x1e662ca87988567) (w 0x1aca02bc2e300ad 0x42c08f46b381b2 0x8d60368234823f 0xe205fc407017d)) (q (w 0x164448440398b16 0x20e406b889a90cf 0x21de33b84d890db 0x8441c485bf0a15) (w 0xcfa1c4c54d0492 0x103c716433f8396 0x54009800f0a17 0x222e3318b1a8b7f))))))) (q (q (q (q (q (q (w 0x1602064c3170191 0xb0e3118a1f0586 0x12f42df859715e1 0x17a44458a170976) (w 0xa413a45818b12 0x83430884bd085e 0x1fc17a85d30b76 0xa62c4858112ea)) (q (w 0x1a3c00d82b1143d 0xac62f4802f1636 0x4a2c0c4bb0961 0x2c425d84bd0f92) (w 0xa415889750b12 0xe02058c4d30002 0xbf404e45bb8b22 0x12ec258860f059e))) (q (q (w 0x84c2bd847c813b 0x42dd807f12ea 0x2743e485ba859f 0xef405884510c12) (w 0x25d42c484eb0d1e 0x134c01482b100fe 0xb40cb409d8002 0x21c314855d0aca)) (q (w 0x16241b18369046e 0xac42f785bb00fe 0xa404e85f10512 0x3ea058c00109a6) (w 0x2340ca819703ba 0x84c1678011193e 0xda41b180b10422 0x287c144807f12ea)))) (q (q (q (w 0xac404e85ef0be2 0x2d6400084d30052 0x600084d30052 0x12f427586450389) (w 0x2212000c4d30002 0x176424b40118b3a 0xd2a04ec08b011b 0x445b40b18012)) (q (w 0xcb207dc8c1116a 0x14346a2419581de 0x7163ea834c832f 0x23c211bc5ab1a71) (w 0x141c29d42b18032 0xd3667a82b0859f 0xda625e82390701 0x168a1dec2b1171e))) (q (q (w 0x323406b88fb075a 0xda432f87c5112a 0x239428488310a82 0x205437282b10a02) (w 0x263403f4369993e 0xe7c454810717c2 0x6ec1b488bb13a6 0x1a42a083bd109e)) (q (w 0x1b9415885091062 0x327c40a834d120e 0x53c2e7861886d3 0x53e2c4807f12ea) (w 0x35c44a863d0d8d 0x53c0dc839d0196 0x239428488310a72 0x1b9464f88150a02))))) (q (q (q (q (w 0xda41a689070562 0x6d60e381b4829f 0x1424476800111f1 0x144c29f41c78a1e) (w 0x262c32641d183a2 0xd3625e833c8563 0x7f434d82371205 0xda64b08b40846f)) (q (w 0x19144a68a9910d9 0x22142d8863511da 0xda44e088f8873b 0x18d4476863316ce) (w 0xef636285f2873f 0x2212228c51b1071 0x5fa1cfc39d073e 0xf5466f417f8a0e))) (q (q (w 0x1cd41eac9251ac2 0x372418187830ef6 0x5fc47c82d5115e 0x18cc481898b0c3a) (w 0x11442d8863511da 0x22141ce839f1212 0xb564e0888482ff 0x1dea1cec58d0169)) (q (w 0x12446e48733040e 0x187454c883910da 0x18cc4818645129a 0xc0c31a88ed0b62) (w 0xefc45788f91316 0x5fc16a839f1212 0xe74484417f910a 0x20e408788af077e)))) (q (q (q (w 0x3f44e088f90a36 0x18d448188ed02fe 0x5fe442890f0c66 0x5fe0bf8d4d1109) (w 0x36320f6c06d03d9 0x146451342078b36 0xb5646e890f1206 0x7e438087b117d1)) (q (w 0x185c18486311bb6 0x7e62cd8341068a 0x13c421b886905a9 0x43c03686b510b2) (w 0x25dc20d859b0aa2 0x27fc39887610e5e 0x144c67842d58e66 0x5fc16a8839073b))) (q (q (w 0x70c0e8885485ab 0x74616a85130562 0x1a3c14585f7143d 0x1a941d580370d1a) (w 0x33c48481f9087a 0x1b43b686b501aa 0x74441c810f0146 0x243c2cd841b05aa)) (q (w 0x12ba0e8c17f11ba 0x5fc051890906de 0xb560e8890309d6 0xb5441c85130fd9) (w 0x7460e889030c66 0xb562c186171355 0x23e456d80a31211 0xe7441c817f0af2)))))) (q (q (q (q (q (w 0x240a1cfc50d06df 0xefe319898b0e56 0x23b40e8857911f1 0x253c29f41d1873e) (w 0x8dc3cc439f820e 0xe7c1a187310e0a 0x141c55c889b0606 0xe7441c80a311f2)) (q (w 0x8de0bf822d03a2 0x1b3c2d0854d07a9 0x35c3af8903094a 0xe7e08783030e56) (w 0x100c1cc87710659 0x32c1cb81e3058e 0x62425489030eda 0x23e447683bf073e))) (q (q (w 0x24241b785070a1a 0x94c0e888c3046e 0x7461ce883902fe 0x50c3c28b031211) (w 0x2c37e821b01fa 0x32dc19881f5001a 0x262c47c80cb13d6 0x8de4818189061e)) (q (w 0x1d841fb8ab31211 0x2d9c11b8dc90efe 0x20e40bf82531206 0x23b428388f9073a) (w 0x744457898b0a1a 0x215440e8020846f 0x20e407e81091232 0x206457d8854858f)))) (q (q (q (w 0xb5c171822318aa 0x98412e88c31662 0xcc40fa83970dfa 0x1bfc0aa80cb13d6) (w 0xb1c5a089250d9e 0x8dc06089090b2a 0x22bc0c4898b061e 0x20e40bf806d03a2)) (q (w 0x62628388f9073a 0x7465a0893b0ebd 0xb2a11bca5d07ed 0xb52130cdb90c4e) (w 0x330c4818b6703fa 0x1434476818901ae 0x6261ce883902fe 0x160c3c1861714e1))) (q (q (w 0xb1e06b81fd1b96 0xe7441c817f0562 0x23b20bfc9030312 0x326c0c4817f1a62) (w 0x152c4d5417f8312 0x4041ae87688313 0x1b9c35d86990612 0x2f9c00f829518f2)) (q (w 0x7e3d885490cb6 0x3bc158c1dd02dd 0x448941c7838e 0x3843d342cb82fe) (w 0x16d45bc42d581de 0x1a321aec2fb133a 0x18b4572436f8cc6 0x1bc3d340f181e2))))) (q (q (q (q (w 0x4943d3406f80e6 0x3cc3b74073825e 0x16da1cfc50f0c86 0xefe18780ef01c2) (w 0x365a1eac61b0b85 0x71c3d344518c3e 0x49427c41c78a3e 0x23b416588f9038e)) (q (w 0x23e42848451073e 0x71e1cf88ed0596 0x1cc3d384cd1a09 0xb2c47c81c7041e) (w 0x5aa0e3c39f11da 0x71c09780710a12 0xe7c47682cb11f2 0x244c2d8848082d7))) (q (q (w 0x23b416588f902d6 0x1bc419e416b873e 0x1cc27e89bd0892 0x3843d382cb11f2) (w 0x23b40b5816301de 0x1cc28f8b13073e 0x23e40b580ef01c2 0x1ce1cf88ed0596)) (q (w 0x23b41658b1311f1 0x4946534163873e 0x222c1a6416b8a12 0x8b4484854315d6) (w 0x221446183b3068a 0x74c16588f90a12 0x22bc32387eb0e6a 0x3f4095813110aa)))) (q (q (q (w 0xb2c47c80730022 0x1a22008c39f11da 0x4427c8625095a 0x23b416588f90a12) (w 0x41448141c7873e 0x154037807b10ca 0x5ac03981671812 0x13f421a84f90c52)) (q (w 0x26f40e3833d091e 0xb2c47c85090022 0x58a037c39f11da 0x1d8c03782d50092) (w 0x142400884fd0fd2 0xe7c47682cb11f2 0x1c9458d89088093 0x4427c86250092))) (q (q (w 0x23b416588f90a12 0x460398885073e 0x23e40088d871225 0x7741cf88ed0596) (w 0x97c1c6845c8023 0x7d41ea86888093 0x1be20d806d10c2 0x1ce3da87811b91)) (q (w 0x1dfc38487610091 0xbcc2e28dc90f06 0x224403780cb00e6 0x144c416872b00da) (w 0x330c477822d0836 0x25dc0658dc88093 0x5cc37e87bb065a 0x165402485e10be2)))))))) (q (q (q (q (q (q (w 0x16cc0fe889103ea 0x12612985510ad6 0x3941ee8a8d0f51 0x27ac5b586fd01ea) (w 0x22440fa8049114a 0x15442b585b303fa 0x27e4201404984a6 0x15440f183970732)) (q (w 0x196c024864a80df 0xb1c44886370b36 0x106c269814b0a2a 0x18dc55988f100e6) (w 0x52c28a82c71122 0x94c205404989a6 0x22dc06b88910196 0x88c618865a80e7))) (q (q (w 0x84581834b11e2 0x295c0fa86fd156a 0x27ac10d8331196e 0x18dc2a88253061e) (w 0xb643188aa48043 0x41625c86a080f7 0x33c036814d03f1 0x14ac082414d81aa)) (q (w 0x41c05b846908c6 0x106c171814d02ae 0x80c3bc86d70e6a 0x354067869f0db2) (w 0x1b43848ddb006e 0x2eba05bc7490b36 0x212c2d28a490986 0x6f447888f71026)))) (q (q (q (w 0xfd411686930382 0xc241b080b7154a 0x23cc01b807b0cae 0x376c3a982c71122) (w 0x33c2cd806d0e12 0x2de464874901aa 0x2294010869311ed 0x106c2cd80b7020b)) (q (w 0xb1c448806d0296 0x1ec08240b78196 0x23243a480b706ea 0x22440a5841b11e6) (w 0x1b43848ddb058e 0x35406780cb0b36 0x229408583ea80f7 0x1ec34988f70042))) (q (q (w 0x52c20d859b0196 0x1cd4163889100da 0x204a010c7090dae 0x56439f81b912da) (w 0x1b4010807b8092 0x1b403d40218dae 0x8447c84530dae 0x1544163889104a6)) (q (w 0x35c0c188908043 0x1ee2a882530196 0x25f447b8ce51741 0x1ec024806d0b36) (w 0x1e0c6e4407b91f2 0xff442c40b78042 0x23dc31b806e820b 0x4143b187e90c8e))))) (q (q (q (q (w 0x22442cd825303c6 0x2dc45b8049058e 0x1a7c4da8a268093 0x2164519849b007e) (w 0x1cc01087650f06 0x23cc46480cf01aa 0x14da01fc07b0836 0x1be2a4843f0832)) (q (w 0x289a05bc2030889 0xb8c62841058a5a 0x1c743ba84b90382 0x1bc05b8041020a) (w 0x21645198dd70936 0x843b287830f6e 0x1ec0248073007e 0x166c47988c900da))) (q (q (w 0xe8c0ac40218836 0x12542ef403f82a6 0x113c55d40418556 0x6ec41f404984f6) (w 0x12dc160868a80df 0x19b42f4888b0c46 0x352c051889480e7 0x2de5988cc080f7)) (q (w 0x2f42085c43b0705 0x1fc444484870aea 0x1e3436b810f0c8a 0x1f34410810b19be) (w 0x163444a410b910e 0x42c66988930346 0x225c3ca888f0172 0xbe417740b989d6)))) (q (q (q (w 0x1ce2d280728217 0xcfc41f808f1399 0x1cfc62a80a701fa 0xb8c36b86b70d4e) (w 0x300440387650382 0x1b425984c3096e 0x22542ca89971042 0x29c1bc883e814f)) (q (w 0x21bc32287f11112 0x31520a6c7cd0172 0x5340b1c10914d6 0x1fc444489ed111e) (w 0x1f34410806d0c8a 0x1cc4cb80b910de 0x8dc19f8540829b 0x22240538a3702c6))) (q (q (w 0x208403686450fe2 0x265c05c886f0f9a 0x5342d58073112a 0x1a3c2ff853a814f) (w 0x6e40c5885d02cf 0x29c447850d0a7e 0x1b40398895029a 0x2e443787cd1042)) (q (w 0x1cc03d888680e7 0x2e443787cd1042 0x1cc167889080e7 0x1fcc381804880f7) (w 0x1cc448850704f6 0x1ce30f83bc8093 0x1ec25e84bb0091 0x1ee3a487128093)))))) (q (q (q (q (q (w 0xba2053c59d1801 0x17c410040b98b3e 0x1a4c44d89df183e 0xab20a6c0491132) (w 0x78c444416b805a 0x4245f04183829a 0x12dc0c185408347 0x5360a688890eee)) (q (w 0x444885090a7d 0x12444c8d21111e 0x12405988988307 0x17c4100889a8167) (w 0x11c12841c78bde 0x834136827503f3 0x71a100c2f50b5a 0x277c41d40b38166))) (q (q (w 0x12444c88890166 0x53427488868167 0x18e031845c838f 0x1a4379896900dd) (w 0x12dc40384cb0cc6 0x1be05984b30986 0x2f82155c50119fd 0x6e40f585890906)) (q (w 0x17bc2a082ed0c1e 0x12444c80b30976 0x71c0368840859f 0xaac448810f17c2) (w 0x53444386470166 0x4ea16ac0491132 0x12dc13d860d0bb2 0x71c502888b0bd2)))) (q (q (q (w 0xb3c32382d50372 0x224408780491132 0x53444380b30556 0x12402c8898838f) (w 0x224408782cf038e 0x2cc155814d110e 0x2cc01489a280b3 0x34fa0a6c0491132)) (q (w 0x22440a6864700de 0x2cc02c888f0002 0x60a024c0491132 0x208405983e5136e) (w 0x6ec5f040498092 0x2eb4425405980d2 0x1502037c3ab07a6 0x74c02440b386ae))) (q (q (w 0xffc2ff8178829b 0x5e6181806f0d1e 0x2f9c4708673144d 0x5e4416877d0a1e) (w 0x1f8439a89770f62 0xbec02486470fd6 0x1ddc452853f05ce 0x2cc47c8693116e)) (q (w 0x23bc44588f10b16 0x2f6411c88f50a82 0x30ec5e981e482f3 0x271412f841902e6) (w 0x1f843ef87090f62 0x1c94116806b0fd6 0x15242c5817910f6 0x340c47888a51026))))) (q (q (q (q (w 0x23d428b888b0eee 0x23244798bd90472 0x2cc47c8693116e 0x1bc1ff417391de) (w 0x234c3f583710e6a 0x164406b83030c8e 0xb9c17d88f10092 0x367c425406f86ba)) (q (w 0xb5c20083ab07a6 0x1c2434e88f10722 0x1b432387eb0e6a 0x1be037887b0b3a) (w 0x6c40da8bd911e9 0x1c3c34b869e82f3 0xedc1dc8111022e 0x76c07e81791096))) (q (q (w 0x1cd43578d9d0686 0x23cc392822d0fd6 0x74c02483031192 0x5e45fc88f082f3) (w 0x19f2037c06f105a 0x5e62f4854d0b3e 0xf440bc8d9111e1 0xce4129806f0756)) (q (w 0xeea037c1d30092 0xd744ea83d10402 0x1be19c806f10f6 0x25a45d081bb1095) (w 0x27e4409866500ce 0x128c052406785fe 0x14ac2b885730716 0x7ec26c8db70a5a)))) (q (w 0xca4343861703ee 0x19c1ff837111a6 0x271413e882d01ae 0x1f843ef86af12ee) (w 0x23c439285930fd6 0x99405c804910f6 0x1bc4528721079a 0x37c8c911e6)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8120885333),(1,16979255381),(2,1491011),(3,1031427681043259561),(4,106115691372716),(7,119860593524869),(8,138550613057660),(9,119860593524871),(10,119860593524883),(11,657604719426961424),(12,2072663),(13,125355600846953),(14,1040432131384615062),(15,2556434541387787902933573609886845588766185488550363045894),(16,7895661374394757095449),(20,116559843369065),(22,14228693133),(23,1892521),(24,125358554259605),(25,116561924366501),(26,7231862348606625349765),(27,14905446628856175190060),(28,7261795921103104352266216754323463),(29,118761685827763),(31,1012719580152844817852717539348),(32,138554371768461),(36,1474612),(37,1099008066954502308),(38,421967749017621098016838501415330152333316),(43,31434469571377318393446417),(44,4464580457243066155025),(45,10330568516987066195975),(46,1787965337627672585),(49,12101532530699741110277),(51,4340913553536053725945644527591444),(55,567041222645217405684509491285),(57,1103508367040241870),(61,2150145887743171632728846970822662),(63,126459139006569),(66,7674768869354546274440),(67,14698561690),(68,923325895145586821),(70,936861435589664908),(74,106115020095647),(75,116556353404993),(76,14499438108649850052614),(77,548888),(78,114362968211629),(79,6752323577629281353876),(81,463918594066292761),(83,12101609091893540757529),(84,1098995421160185877),(88,869295345343234214),(89,2072736),(90,761166618121920597),(91,8818579599613347905704),(92,127008962519223),(93,6752323566078972657687),(95,419244493120719170118102331269154959671302),(96,127008962437301),(98,9335151503865624060082),(99,2695489),(100,986388933775622291),(109,13208332683068834242601),(110,2535563671855190409825249164050436),(111,10671562899),(118,14295793817),(120,604180029024652979030228803717),(125,1117010369560707136),(127,14647012049144898576388),(128,1396149973036507155),(129,14497095825),(130,1531292599561396301),(133,12483698833),(134,9187505485982911357012),(140,188022327074823),(143,3800277004653611393031),(144,9150301217023463555192),(148,1121512867729973332),(154,9150553421901131186296),(157,106114684649632),(162,1603336999258103813),(163,106114684649631),(164,711647910324084761),(166,12953321524),(167,16980426854),(168,16979968173),(173,26296424243129542303227924),(177,3210048756535586398216),(179,15638134974),(181,71334445664062866655125668),(185,1026938373523054678),(188,1040457420219203752),(189,1270067325613359131),(191,16913473660),(192,103064763508823717417771046),(194,16980123821),(196,31435797935126603150688276),(197,3800421109945612812296),(200,3210048756537197215775),(202,846776246755074181),(203,16711852191),(209,36573843357940625969455112),(213,107606942294677604379828265),(214,2072805),(216,13893116063),(219,972878135497531540),(225,11437373174605322559519),(226,136901479833750),(230,981897982156013608),(231,1581225),(232,31133049971380634846961686),(233,12953493664),(236,815244451555451013),(237,11363757328498919055401),(246,28412966787176826168139801),(247,32039855016569794759639046),(248,127006881947814),(249,391843407506776071),(252,1035927981531652233),(257,15089819494548301324294),(258,10773132750418941878276),(259,10920927384338698674184),(260,93091900287288364071419924),(269,1098978926540275860),(272,31133566489228495978668073),(275,1477237858758156356),(282,8376892688969767052951997208797193),(283,31133049971388881184170004),(284,1695904),(285,257511175503594338563137994769),(287,3136239256746529644569),(291,824258248953766023),(292,1044961022799421613),(293,8560329705969767465092),(299,9150409285268282744855),(300,2150145887743171664255145149112326),(301,134152700993684),(304,1035928530884747414),(308,309516445693139239664316088342),(316,26296165957179615255666708),(318,69520355926838175222464665),(319,1806001728584532012),(322,8781695134059420057773),(323,126034981293335217824931860),(324,12483674284),(327,2072820),(329,6247705145133938837241673724141572),(331,125908309442644),(336,3800484176835083935785),(339,106115489988641),(341,14430150849),(344,118757524668552),(345,74961850249151015686406264),(346,108210298305266000844955695),(347,10330568530181138620436),(348,567044850160762229288028504232),(349,869299194305134752),(350,7870337527507329603326250598998020),(351,463926292795146262),(352,1071984268623208631),(353,9261337509272361509036),(354,12819341489),(355,454910295165706265),(357,138546787311701),(361,131402243891334),(364,14905446628855839596585),(367,127008962699471),(372,127558852550839),(376,1873554624288948232),(377,13134568226422474448981),(386,1387141674538803220),(390,10920940901734180749329),(397,10921215642753537744913),(398,15504023718),(399,1031424932129742981),(400,1581239),(403,614080526692386123726762197112),(405,136899466543252),(406,103366241058964),(411,18135842811238431282331656),(413,73752998423698609201070285),(414,1135026966690889852),(415,6641553029644033441813),(419,463918594066366471),(422,1135026966892232828),(426,57128497286855859746668680),(428,12101532534548031938567),(429,10805051422),(430,127008962519209),(431,454910295165706260),(436,3800421139085556629524),(437,1139528367697231896),(438,1532059),(439,1794238),(441,614064506432838696750151032855),(444,1704095),(448,1035947774888738918),(450,15973408927),(451,139104999612590),(452,8560329707622189408425),(456,89464975227449398050234376),(457,16980025518),(461,10330568524684251570196),(462,2039961),(466,3800421126440300650518),(467,10330415394599735599109),(468,16979968160),(470,1265567026332999705),(471,14610298723676822274079),(472,13134545706773861802025),(477,12953575596),(479,896316943308628117),(480,1139528367697362984),(481,99517480665247),(482,106115691282591),(484,139104999874734),(487,13208364209916567396422),(492,102815075917974),(493,1044962122311000230),(496,32039855025580842439712786),(499,1697913690206429209),(500,15089733919008555704326),(503,1116971880478351369),(504,50476453453101349036531737),(505,1139516270989172894),(507,12101528030948404568089),(508,1769617),(509,869299194305110195),(514,80273342496835),(516,716157013416132756),(518,108311694327940),(519,109411205955716),(520,116008275722372),(521,124804368744580),(527,1745049),(528,8412399899736201928725),(529,9003056068993060732965),(530,11953940565911451246596),(534,125358554316997),(535,116561924366468),(536,756693252379574302),(537,125358554259588),(544,1130534363924660398),(545,116561924366471),(549,71335183677961896652873934),(550,117661570228358),(555,154488296628246),(559,3984960646211910934569),(560,11400551763843150684201),(562,139104194322604),(563,1612349146651205719),(565,1499308),(566,83571205636120),(567,10330361345906179227665),(569,112709740839044),(571,113809252466820),(573,138554036224207),(574,120406322233476),(575,16711590041),(578,12953452697),(580,3800484193329906098217),(581,9150337241971252297848),(584,15827698275141298602004),(585,188022327484495),(588,13892944031),(590,7822243730107432730708),(595,103669226418631032005124134),(599,127008962691278),(602,9335034403677772824780),(607,14698586271),(615,89464348029142593159110681),(616,1139547059529613432),(622,27808430103891370167140360),(623,1098996520874295492),(624,118761551593620),(626,255046176052570540550318596104),(627,14429986969),(630,12101532542244747419653),(637,16980123820),(641,977398225181523992),(642,15637946545),(645,1040457417802956932),(648,1116976830227726456),(653,16711491737),(656,1031444175731146949),(657,99517480599705),(658,972895726811005060),(659,16040599741),(663,73752334192254680550129796),(664,860288146155643045),(667,2150158272886700134584116373004294),(670,1837536825003573292),(674,118211460210841),(679,15436906723),(681,12544240888116389650452),(685,8781695141208057888974),(686,73753035317191154599231637),(689,1062977070777794724),(692,71335183677954199131553924),(694,69520355926840925008314536),(695,106114684592287),(698,1261043631469543441),(699,8486358058452854833311),(700,2040023),(702,69292256797301140698157940413340917796),(704,130855776862350),(716,1031441424804364421),(721,1261043631469527057),(724,136903425572948),(731,896316943107244164),(732,136353938341918),(734,14430150854),(736,89770712068139015456874534),(739,11437274089915626545177),(741,1639370194458083372),(742,139104932782233),(747,819741999438700567),(749,75564985024914070546153631),(751,1135037413527748780),(754,711652309847171095),(755,11474338740137988890665),(757,10330933365181262250004),(764,487301963811353665401371977905545115148292),(766,31133566489221897969254408),(768,71636566447463096424087620),(772,130857454837965),(777,99137525667173525673771049),(797,1044962122311327951),(807,3800484175735572308009),(809,4464580474287509905446),(812,1433759),(816,540419908405385789073630399235132445892629),(819,9003029041897000100018),(821,906280312082334367367880622150),(824,127006478434344),(828,1337602078234935316),(832,1139538264443338916),(833,7674714826158011170952),(834,16980476092),(840,137454926880940),(842,18135916674775919785852948),(847,1787965337157812228),(849,15237235799160585879571),(850,1823994134176776196),(852,1842008532686258180),(853,229254349103172),(854,229254349103124),(855,3547445),(856,11474370266437979136041),(857,382835108740407301),(858,31435281358738545006813192),(860,15384809751750262292499),(861,1751958533056086060),(862,4464580495729999912985),(863,106114617499808),(864,31435023095294520595759112),(865,36573843213825437893599252),(868,96218006151318),(869,1035927981732978822),(870,262470492037476332793191841836),(874,3514649),(875,3547417),(878,3318043),(879,1409183),(880,3383583),(881,3547423),(882,2072792),(884,824242854582845526),(885,2072759),(886,15504023687),(888,1769677),(889,933471777132081942893951131656),(890,3468379734762796261407),(891,73752924587181618950193358),(892,2535563671855448907461402672087084),(893,1044961021927006341),(894,12685058222),(898,3481897),(899,31435023104310517017395208),(900,3547433),(901,126941269622481847775969294),(902,106115557138606),(903,1783483730447679532),(904,75264081897717705106325636),(905,1819512527466643500),(906,15503556767),(907,7084207323526202368121),(908,108210962388052657274740804),(911,14647097636781151133702),(912,106115154485408),(914,206716307038249),(915,26297272838395678129823769),(918,1035946124547113094),(922,3547447),(923,13208413748962577801223),(924,1134986279256268809),(925,32038895686789422668677150),(926,126457864577158),(928,15973490871),(929,136903627784390),(930,8412674679793524318368),(931,118210788843673),(932,14942245541958624911366),(937,3547457),(938,864774699728445464),(940,906280311455140562511805857838),(943,10330559516385485201430),(944,3481929),(945,3514697),(947,106115489849489),(949,14610298737421724516418),(950,30528587061574419771236372),(952,105015844151461),(953,136347764326487),(955,14698422455),(962,3800484190580992409622),(965,106115020202144),(967,80273342496875),(968,7895895594564756512854),(969,3800421122591674408982),(971,4464580470439084851220),(972,10920936392636995239961),(973,860288146289795220),(974,4464580462741094080534),(975,1026900988382969956),(976,954843394345042004),(977,1040450275608510671),(978,864771401797632064),(979,1134987379439861884),(980,963850593599782998),(981,819735405523927094),(982,1035908187637710950),(984,3416421),(985,4464580462741094080532),(988,170158797070203461017491916287379673071620),(990,3449191),(991,3481959),(996,1949915),(997,139100905971886),(1000,684627416702812184),(1003,12953550993),(1004,127557309030589),(1005,11678351519),(1006,31133566412668950641164313),(1009,28253823080),(1010,12953321631),(1015,16711983319),(1017,120411020517511),(1018,869299193499730080),(1019,3416445),(1020,107598382910851808959569961),(1021,2150098842696874520912291057254404),(1022,267426484283635801780595662853),(1025,12953567408),(1030,1117020816129425449),(1031,51177427936563469212387987540404125700),(1043,1035948325315731662),(1044,51177427936563469212387987541813526534),(1050,968389381894627487),(1058,1010196854899861889354893475906),(1059,711649014467035166),(1067,130856380981446),(1068,12101519022650443505689),(1069,117110136520878),(1071,1117012568181407864),(1072,31133566403654604560826376),(1073,886458763716739102561779728391),(1075,1135033558257049705),(1076,229253879308365),(1077,12819292332),(1078,9297969744653746610197),(1083,1531292598487457812),(1093,1892571),(1094,887309742174822532),(1103,127557309161648),(1104,9150409303414520447096),(1113,11437373174605322534943),(1119,981897982156210240),(1126,1031424932129833108),(1129,4464580473187864035348),(1133,1116972980930379896),(1135,100617260728470),(1140,981901280825409620),(1146,981902380337037398),(1158,4464580486932766040089),(1162,188023401332823),(1163,12148121733),(1164,104465887043734),(1166,779213455983067284),(1168,11363577188362450542617),(1170,3383639),(1171,2810185),(1172,3383607),(1173,18740379517029239962648584),(1174,25691961310803128658108438),(1176,1071984270166614182),(1178,1949907),(1179,16980582569),(1180,1761433),(1184,1396149973036736534),(1185,11437373172956055117855),(1186,8486475169637500305542),(1187,16980476117),(1190,134702322122872),(1192,139103791849648),(1196,1130537661184376980),(1197,977373488384475176),(1198,16980082869),(1199,16980025503),(1201,16980025517),(1203,14430150806),(1204,16778797215),(1208,100616455315606),(1209,100617260621974),(1210,126455112474729),(1211,3416405),(1212,1139538264443338948),(1214,16980582616),(1219,9187541525778134745284),(1222,16980418748),(1232,84122639433780),(1233,1581228),(1234,3416373),(1236,2793781),(1242,119688268305299409180672066),(1244,963858841211682880),(1245,83572547723273),(1250,3383655),(1251,2941285),(1258,106115624149152),(1263,2072814),(1265,12685058207),(1268,1387141674270367780),(1269,1121496924677243028),(1270,16712007893),(1271,1477295583722520584),(1275,1396149973036736550),(1276,12953534641),(1282,15503728817),(1286,12953510048),(1288,1026926273861558336),(1289,869299193499615293),(1291,130857454665901),(1292,2007278),(1293,9002984003701568995476),(1294,1540278906014343187),(1295,16845750444),(1296,3210048751039303434262),(1297,1071984268556165296),(1299,186923755470933),(1300,16712007861),(1301,16712007909),(1305,12101519014403300991001),(1308,1026920776303419446),(1309,1098981675453816996),(1312,1540287703248216083),(1313,886458763938104537795170590758),(1317,864795044452089920),(1318,14698561695),(1323,1098977826827509908),(1324,11363577184513824161817),(1325,12953452718),(1328,92368640614409),(1332,31133234447846164322787348),(1333,154487222747158),(1334,3210048751038095368212),(1338,154487558414356),(1340,7895855029175781105673),(1342,1261089811427696662),(1343,11437274089914821238809),(1354,15973441695),(1355,113260906021007),(1356,16712007833),(1359,9002835366219214913669),(1360,130857454641328),(1361,113260906135695),(1362,10920940892388331929625),(1363,16712106197),(1365,16712106199),(1368,2040021),(1371,1873554624960036872),(1373,120411020517574),(1374,9150553435095270719608),(1380,1769679),(1382,12544812896396356616212),(1383,31435871780660139646042134),(1388,32644834507279762436161544),(1393,972869339471618183),(1395,9261364533069014925476),(1397,14497210528),(1399,1071983720075149383),(1401,100617259638807),(1415,105014636109975),(1419,124807187701924),(1420,127008962560166),(1421,2048231),(1427,13208364209916567281702),(1429,9224227821401236897926),(1430,1031423832416747653),(1434,100617462079638),(1439,846767450393575557),(1440,188023401275414),(1441,1612345298226176038),(1445,16711876789),(1446,959376134184804486),(1451,100617462055062),(1452,1556652),(1455,100617461948569),(1459,1135032458745126981),(1460,125355601207437),(1462,11437373174605322436639),(1464,1135032458745421929),(1466,26296534923593984560586772),(1469,127008761110697),(1472,229253879201812),(1473,16711868629),(1474,2150190453584585897409895756611588),(1475,2072766),(1477,1531292598890307652),(1478,137453652074655),(1482,869295345343127702),(1484,10330559504839942021139),(1485,27808430045344575414018068),(1486,108202698242201285109932073),(1488,4464580457792821952520),(1490,129757941997617),(1493,7969808679346279424133),(1495,127558852673712),(1496,16980041887),(1497,106115489988767),(1503,2072807),(1506,12953510069),(1508,10330568530181809758233),(1510,26296571794562482562048004),(1514,14905446623357811671084),(1515,3088741),(1516,1679520),(1518,139102651064516),(1519,4464580457792821968916),(1520,4464580457792821968904),(1523,13134568226422474448964),(1524,13134550210374361849892),(1525,100617462005910),(1531,123314344715807602564980802),(1532,1892542),(1536,12101532530699875459097),(1538,1261030437799796756),(1542,18135842874288826065534996),(1544,100616455241875),(1545,127558852591782),(1548,124808865546388),(1550,11437229051169768464409),(1551,2072783),(1558,31133566412661804285370376),(1561,10330469432297236119560),(1562,117110941868213),(1569,118761685926023),(1570,130857454854342),(1571,2941239),(1574,19647073881740212246355976),(1576,257506036793998641153001570312),(1577,15503704239),(1578,10330568530181138620424),(1579,13208724497886757011494),(1588,7895918079571503816727),(1592,13208337187768711651407),(1593,127005875388591),(1598,131407076188294),(1599,981886983952621719),(1602,62265583384414002768642182),(1603,66194592298161547586437254),(1604,16980582553),(1605,15503646879),(1606,16980590821),(1607,16712106137),(1609,1044961020786090148),(1613,16711983320),(1614,16711983257),(1615,145),(1616,972895731106373785),(1618,8781695141205171814550),(1620,8412679160296561352741),(1621,11363487112520941248532),(1622,2150158272886700134584118252052486),(1630,10200743952),(1631,108205871442513916022530135),(1633,2040037),(1636,12654934865557425012774),(1639,463926292660912148),(1640,227054990180374),(1642,1855540226450571272),(1644,125906229543045),(1647,1540278906014588953),(1651,3088695),(1652,15385134050507932082197),(1653,1387141674270367764),(1663,1769665),(1665,1310865),(1669,118757524684948),(1672,93091900179186579986096153),(1673,1695934),(1674,14497210521),(1675,1914087020935282696),(1679,16712007895),(1680,14295498905),(1681,14295769241),(1682,3210048738393241862164),(1684,4501446939737518915604),(1686,11363649242107862130708),(1691,16711852185),(1692,136905574121687),(1695,1704129),(1699,51177306242105847302383458256748167174),(1701,2040039),(1707,138003206561927),(1708,1581215),(1713,1022421581635739802),(1715,118210789040281),(1717,1071983720074371111),(1719,11437373172956055117849),(1721,207264116547604),(1723,8560104494653659848837),(1726,792717656788680840),(1737,20871848040),(1738,11474370266987869519910),(1741,972865490711109768),(1743,93695551328666361425813529),(1748,7969952794534355206277),(1751,116561924366485),(1753,1860034479557894169),(1755,2150190453584401461496005454520324),(1756,16778715295),(1758,10920940892388331913241),(1762,1878047778421514265),(1764,186923755413524),(1767,1387177408666705956),(1768,229254953082900),(1769,1878056575655387161),(1770,14905203422929881440260),(1771,1531292599561445461),(1773,89464348029149190027550728),(1782,134702926586006),(1786,2150158270771006118241827769647143),(1789,1135034108012314654),(1793,1012738319093439244299231444996),(1795,1302673),(1814,15504023750)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755182 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7dc0fd8db718ad 0x23cc46983290c2e 0xae2052c5931192 0x148447a8c19097a) (w 0x2920c1c0cb0472 0x27140c180671426 0x20b43f587df0d5e 0x23c413e87250b26)) (q (w 0x1c8405c87770092 0x3564425406790f6 0x20b44528303183a 0xbfc53c8390814b) (w 0x348c47040b985ae 0x1a4c45b817300de 0x1220c1c0b311f2 0x2e405283ff0e1a))) (q (q (w 0x1fac11687350e12 0x21ec0338725114a 0x23c4416806f11c2 0xbec3fa406797f2) (w 0x19e34785f100ce 0x23c46cf8ce70e49 0x1be452887b02f2 0x130c2c880591025)) (q (w 0xd742d688f10c22 0x27e42e9810700de 0xf1c1dd88a51096 0xeac1e883cd07a6) (w 0x5cc0c1882d00ce 0x2cc47c8693116e 0x162037c1e300cf 0x29640981070b22)))) (q (q (q (w 0xdc41fa87e30e9d 0x23c42c881b912ba 0x212c1d98067177e 0x22dc34988f912be) (w 0x2f5c17940b380de 0x197433f85c50c8e 0x23c42c881ad11de 0x1a4c47c863d177e)) (q (w 0x1a9205cc06f116e 0xc241a088630222 0x81437386ef0d76 0x15642ab828d0046) (w 0x1f7c39a87b1138a 0x191c2a487eb0fc2 0x251c1c985c5055e 0x23cc12980b911c2))) (q (q (w 0x16440d688ef1192 0x212c1d98bbf11e2 0x22dc34988f912be 0x2e602480b300de) (w 0x79c4168d9314fd 0x21ec171822d1026 0x23c42c880b30172 0x257c4258067177e)) (q (w 0x22dc34988f90092 0x11ac45240b380de 0x23e402489630166 0x2ce03788b70d26) (w 0x1a4c47c815108d5 0x212a05cc06f116e 0x7740e5882d047e 0x2cc033806f116e))))) (q (q (q (q (w 0x2cc1e488e08167 0x23e432e80b9114a 0x2ce03788b70d26 0x78441680a51095) (w 0x119445281dd0396 0x23c405982810be2 0x22dc34988f9177e 0x2382033c06700de)) (q (w 0x167c124406f8042 0x140429f40a58a9a 0x2e630f821a8167 0x3c2088c3670511) (w 0x3c6321816102be 0x23b20a8c30b0ff5 0x34b20afc8f90596 0x176a0b9c30308c2))) (q (q (w 0x20ba0c1c6210c36 0x352c47841b59986 0x79600c8838838f 0x35ca0f3c3fb0ad9) (w 0x4474420181ae 0x1c84024420591ea 0x11c022835084cb 0x23c400088e4808b)) (q (w 0x9f65e2804884f7 0x1502157c2ff0d05 0x30d402442b983ae 0x460088838859f) (w 0xb562fa844710ad 0x23bc1b582c711c1 0xb1c45a42e78782 0x26942be42ed9172)))) (q (q (q (w 0x80c5fb42ef83fa 0x12217cc3591466 0xbb4412430b9452 0x43608688e085db) (w 0xcd2154c2a90bbd 0x210a1abc31301ce 0xdec675435d949a 0x14d421e8cac86c3)) (q (w 0x1bd40c88b750a66 0xe0e1818339000a 0x22fa1c5cb4b0091 0x17d4347438d897a) (w 0x14b420b86aa8733 0xe0e0e183830e5e 0xce4002837f0f71 0x106c43c439f8646))) (q (q (w 0xeee0878c688747 0x23ba1dec00f0821 0x41c619406f80de 0xf260de892a878f) (w 0x21ea1dec0130779 0xd0a1eac8790e4e 0xc0c39a86af073e 0xa9e1b882a6873f)) (q (w 0x13c435181a502f5 0x1b7413c81fb009a 0x1438787130cc2 0x8946b789250672) (w 0xc0c08789290686 0x1a52026c30303b6 0x43c1bd815b07da 0x56e00182cb01ae)))))) (q (q (q (q (q (w 0x3f408482611079 0xfe42f5417b9a96 0x5ec279878d0dae 0x35c6a5887f0876) (w 0x20f40de8872834b 0x54c0f08e07141a 0x13cc3c686d70bd6 0x352c43f843b02f6)) (q (w 0x12431b825a82f7 0x207c0bd80cb01ae 0x79c293874082f7 0x1220edcd4b079a) (w 0x1aec15e41e7872e 0x8c41d1841d0e52 0xdfc51083690922 0xf5416580d706ee))) (q (q (w 0xc0c44088790782 0x96e43d843b021e 0x78c0e980491562 0x21c20e9cd4b10fe) (w 0x207a0e9c1d303b6 0x74e2bc81d3073a 0x76e1f284310a7d 0x98635286ef0525)) (q (w 0x2160ef82ff0109 0x77e2c482e912e9 0x27ba13cc10900b1 0x2fe443f85410876) (w 0x9e441e843107a6 0xf9432387e90ec6 0x74c441850110f6 0x256c40f8a61100a)))) (q (q (q (w 0xb245fc429389a6 0x6c0ef831d02f2 0x186c4ac401b92ea 0x130c0f5854082f3) (w 0x220c00d829303bf 0x41c02c429383a6 0x222c4388975057b 0x40c40281db0eee)) (q (w 0xa4c29f81e9103e 0x9e2174c1d31106 0x20140ed887b0036 0x14fc0f4881f0206) (w 0x6e0e988830526 0x16244ba85e90509 0x268c07e82f700b2 0x6c4b384c509ee))) (q (q (w 0x14fc0f4881f05d2 0xa4c0ed8103100a 0x2e8200dc1d31106 0x21c45e2804901ae) (w 0xa403481bb057a 0x74c44188791346 0x8cc03d40298036 0x77c402407b8462)) (q (w 0x10c43f240298052 0xa61f28029107a 0x222c3f9873d1575 0x151457584bd039a) (w 0xa440f850903d2 0x6c43c800110f6 0x296200dc1d31106 0x1fac35786170aa6))))) (q (q (q (q (w 0xa606b87e112ee 0x21c207bc0f70091 0x18dc02481a504b6 0x352c43f88790c9a) (w 0x2982081c81f10f6 0x43c0d2c18b03c2 0x7366a5887f0372 0x6920b3c3df02cd)) (q (w 0x21c40b3883d0212 0x27b429f81b9039a 0x352c43f881f0206 0x6a2081c39d10f6) (w 0x19ec047852b02ee 0xfd416b8291015a 0x17403d86d906fa 0x2e6430a830900aa))) (q (q (w 0xecc0b18b6d056e 0x1d4c08781bd0322 0x1e3437186d70e6a 0x10ec66f87870fee) (w 0x1741bc883c80bb 0x15d440284c303c2 0x43c66f878d0dae 0x74c439888110ea)) (q (w 0x21e46a5887f0876 0x5ec438405d90f6 0x144c43c881f00ba 0x6444281030a1a) (w 0x221202ec57910f6 0x17444186930dca 0x6e00d887280f7 0xe8c6e2407b80f6)))) (q (q (q (w 0x6b41c3887d0092 0x191c3f0865d10f2 0x2e1c16885e912ea 0x1404284881f13be) (w 0x1ee02e888300f6 0x21ea00dc6930035 0x6c442801900f6 0x12200dc05d1106)) (q (w 0x2464024405d81d6 0x23e23c882680f7 0x2b9a056c3130091 0x18fc19d40eb8c36) (w 0x58e1ef836e8207 0x1220b3c3a10091 0x82c0244177842a 0x646197804882f7))) (q (q (w 0x1220d2c3330091 0xcc402441cd922e 0x76e1ca804883a7 0x122079c0f30091) (w 0xcb402441df866a 0x3d607a804883c3 0x122072c0e50091 0x39c02440e181c2)) (q (w 0x3be077804881cf 0x12207cc0f90091 0x18f4024420b8c6e 0x96e3218048842b) (w 0x12213cc6410091 0xc3c024420f841e 0xa4e18880488523 0x122174c38f0091))))))) (q (q (q (q (q (q (w 0x85c02442118422 0x87618c821c842f 0x12217fc94d0091 0x292c024430f9476) (w 0xc4e37e80488623 0x122196c9eb0091 0x2d7c024432f8f16 0xcce52b80488663)) (q (w 0x12219ac7cb0091 0x2cd4024433b96ae 0xdf6596804886f3 0x1221c3cb170091) (w 0x1d14024438f92be 0xe5e4f18048872b 0x1221d0c85b0091 0x35dc02443a399b2))) (q (q (w 0xf5646680488783 0x1221f5cbab0091 0xc7c02443ed969a 0xfe65f58048863f) (w 0x1221f9c3f30091 0x7402440bb8176 0xf0e1e18048803b 0x122003c0070091)) (q (w 0x1e6c024409f813e 0xff6291804887f7 0x122159c2b30091 0x76402443938726) (w 0x100637d804883b3 0x1c4204ac0950091 0x11fc02444038632 0x91e12380488817)))) (q (q (q (w 0x21b2060c0c10091 0xe2402444198632 0x86e10d80488713 0xcfa124c2490091) (w 0x166402443198632 0x6560ca8048867f 0x122218ca9f0091 0x4402443bf877e)) (q (w 0x2e605c80488023 0x1221abc3570091 0x29402440f181e2 0x29603388f68093) (w 0x23a21fc5a911d5 0x3a401a44458a12 0x11260fb8328806b 0x1744308848d0ac5))) (q (q (w 0xf944dc8a0c889f 0x10fc00188f088a3 0x1994149862e88a7 0xa4c17481de88c3) (w 0x118e15b88c085d3 0xb2a232c1cb17b1 0x1bc445f42cb8006 0x188c2c384f5088e)) (q (w 0xbc58d868f161e 0x2e2017c5e91116 0xd0205ccca10262 0xd0a0cec19d033e) (w 0xac208bc22b022e 0x1a1447c419f8a26 0x67a158c37106f6 0x188459540e981d2))))) (q (q (q (q (w 0x8ec64783ab0c36 0x212c654837b037e 0x6dc19688b711f2 0x2c28984511912) (w 0x1e444098027004a 0x21ec2ca8c9d001a 0x352c47880e900ea 0x32a420d8860801b)) (q (w 0x229469b838b11c2 0x144c6a588f1001a 0x23bc03a887b00aa 0x193a006c0e9193a) (w 0x9e22f85c50562 0x9c45286e90389 0x346a588f110f6 0x102c47b851b11de))) (q (q (w 0xee412c400d91ee 0x45c0b985c9076e 0x21ec22f85e70542 0x23844b4884b0a36) (w 0x2ac430d88f90606 0x2294326897d0716 0x23bc00688b708a2 0x352c47888c911e6)) (q (w 0x23dc64e88f70a26 0x5ba013c067001b 0x2ac403740e980ba 0x330c0e7887b022f) (w 0x9c416806711ee 0x75c04a4173916e 0x175c1dd88a4812b 0x6de00c8066833f)))) (q (q (q (w 0xef20e2c35d117d 0x158a0e7c4c9098e 0x69211dc5d3042e 0xc7448340e781ce) (w 0xfa212cc223045a 0x77a01fc03f00b6 0x77a02dc16702ee 0x35c2d14177842e)) (q (w 0x20407a81988543 0xac614689e88103 0x1abc06b82090401 0x85c23542098fd6) (w 0x27dc01e8940865b 0xd0e38f84d8807b 0x37521aec0cb03bd 0x168c39b80d50e92))) (q (q (w 0x85414743b98aea 0xfa628086e4877b 0xe0642f8d4b0701 0x13ea205cd2109a1) (w 0x640524185830a 0x2ac447b4451926e 0x28c229445f8032 0x13441b5806f1a96)) (q (w 0xdae228801b08be 0x6dc1b580190019 0xdae1db8942836f 0x1d52003c0070035) (w 0x163417943b7879a 0x27b466182e685e7 0x24dc322800d0616 0xb9c2d5811685cf)))))) (q (q (q (q (q (w 0x3441689370036 0x18419b41178c8a 0x24dc00d406181a6 0x114606b8c0c85cf) (w 0x1e7a13ac2750035 0x165c3d6801b0712 0xe262c485910b3a 0x6a0a6c1e90299)) (q (w 0x84400d41e985f6 0x38405681a48423 0xbee6238b9c834b 0x236a229c3eb102d) (w 0x74a092c125025e 0x6a097c61b0c4e 0x16c400d407180e2 0x12142828a9883a7))) (q (q (w 0x11a628d801a88bf 0x81a23cc22d0e0d 0x6a23fc1fd0cf2 0x275400d427184e2) (w 0x12bc5028a228903 0x120e2cf8e2d0bd2 0x212a243c2f70559 0xc4a246c1bd1b72)) (q (w 0x123e148834b047a 0x12564188331109d 0x2da24dc693106d 0x192c3478589016a) (w 0xa4400088370416 0x2a9a05ac3df1066 0x2d4415849b04b6 0x2ec4008813d105a)))) (q (q (q (w 0x32f205ac3df00f6 0x2d605a881b037e 0x2de0b380830331 0x4f6140817b07f9) (w 0x11dc17e8aa31af9 0xd2c09181d900ee 0xa4409e886b0676 0x1de05a82470662)) (q (w 0x5941aa8349091d 0x3bc1078075032a 0x211a09ec1b90522 0x1ea0cac017037e) (w 0x65409180e107f6 0x1dc1238331027a 0x44294077816a 0x143c289884b1092))) (q (q (w 0x93c0298ae31ace 0x14e198837907f2 0x21ac1a58223057d 0x211c18f81cd109a) (w 0x4c409681231096 0xa4424a805301fa 0x114c46d40538662 0x2234076849c80f7)) (q (w 0xfac078881081c3 0x3c64d0816f01c2 0x440983eb0f51 0x4c41c5807b01e2) (w 0x9a03dc123025a 0x32fa078c0b50262 0x7344e288e310d6 0x1c9407087df063e))))) (q (q (q (q (w 0x143c148827b0002 0x7d401a40e18262 0x24040448785085a 0x205c47589070566) (w 0x144c07880e111b6 0x1ec287815d02c2 0x14c0df801b0662 0x4b407e81b900ee)) (q (w 0x59201ac0b50246 0xfe4127804700ba 0x2d403b803506f2 0x327c0a440358372) (w 0x1a3430d830e80a7 0xd2c11e83c302f6 0x1de1ef8291091e 0x1dc1ef82910aed))) (q (q (w 0x322c01ac03500a6 0x31fc141869080a7 0xc4c5b4818f025e 0xa4402e8c7307fa) (w 0x12f404640778182 0x188c344407b8116 0x50c02780510b0e 0x6e42f4888b00ee)) (q (w 0x10c2027c053006a 0x169c30e85b70782 0x9141488b7b03e2 0x782027c035009e) (w 0xf744358313123a 0x1de629831280a3 0x2f406180510326 0x13e01a81b9009e)))) (q (q (q (w 0xedc028c0770101 0x20dc3e8846d0ffe 0x352c0dc81bd037e 0x4c409f8137006a) (w 0x21ac0284077809e 0x211c0a480f5016e 0x4dc09f80771036 0x6e4029804f0262)) (q (w 0x340c0a4404f806a 0x1460dc80351916 0x20dc23683b717f1 0x14601a8d4b00a2) (w 0xcec00e805d013d 0x6e401a804f00a2 0x214c0de8836803b 0x13e2d68978806b))) (q (q (w 0x2f72028c0190f4d 0x1443d487a7081a 0x6c027879e80a3 0x1034209859d0b2e) (w 0x1de09584fe80a7 0x35c5ef81b90751 0x3f42f885090fa2 0x103c27f89df0a4a)) (q (w 0x11cc23e84b50822 0x14c02887a108ee 0x13c20140538f4e 0x1f4416382e6809f) (w 0x217c027879f0b9a 0x1e84206841300a6 0x1e9c23e8051096a 0x45a027c47708e6)))))))) (q (q (q (q (q (q (q (w 0x96c1ab40518032 0x20626182ae80a7 0x212044c4710205 0xa4405840858982) (w 0x27e2c5866a811b 0x1bda058c1c90305 0xe0c16540b58c7e 0xe62a48038816f)) (q (w 0x186c1998111025d 0x19bc67440bd8c4e 0x163413440c385e6 0x6a070c41b0596) (w 0x5ec00d40f185ea 0x4462d7801a8207 0x6a095c5ad0035 0xbf400d412f8b4e))) (q (q (w 0x4f6175801a8263 0x6a03ac0750035 0x99c00d4143841e 0x57611e801a8293) (w 0x6a0b0c2410035 0x83400d416f848a 0x60e109801a82f7 0x6a0c7c2630035)) (q (w 0x9b400d41938486 0x726135801a832b 0x6a0ecc2730035 0x94c126401b84de) (w 0x836129821e83e3 0x1f2107c2530439 0x13c1de407d84a6 0x9943d2404f8f4e)))) (q (q (q (w 0x1d7c5f0801d0372 0x3f437487d100da 0x1e8432387eb0dae 0x104420784ff11b6) (w 0x162409585ab09d6 0x103c0a084fe8427 0x149410985090822 0x876349804e8427)) (q (w 0x8f62d5821f91b6 0x84c11e8d590f49 0x8f631f84de8427 0x84e10985010a49) (w 0x3444490873b0ca5 0x159431f82790f42 0xe440fa828d056a 0x104c3c7822d0f32))) (q (q (w 0x1c2439a806d081a 0x1f7c4e287eb0d5e 0x1eaa120c04f0c8e 0x103c3e88241106a) (w 0x1dc42382130822 0x1eb44238411081e 0x8442b240778a16 0xf14058424184f2)) (q (w 0x1e942b285630ba6 0x1e5c1b8837b03ea 0x1e8418180d711a6 0x20d43e8823d0f56) (w 0x104c03b82410e8e 0x1044207804f081a 0x1eb203bc8470426 0x103c2c880b19c5a))))) (q (q (q (q (w 0x28ac46d407780ee 0x1de1098077047b 0x13fc27b85090281 0x1a4c46d424388d6) (w 0x9e40278d39048b 0x2343d542478426 0x88c58c87ad0f32 0x7d4124840f04ba)) (q (w 0x103420982790aca 0x5343e8806d0426 0x236a046c2470f4a 0x38b418587ad0e4a) (w 0x103c04687050fce 0xa94107408d8426 0x18cc4c38565048f 0x10442078242849b))) (q (q (w 0x10e46fa424f8336 0x974100852d0a56 0x1e846008dcf1b7a 0x158c22584b303ea) (w 0xa2c17b85d30c22 0x11dc23e84050f1e 0x1fac357870900da 0x236c39287e90ec6)) (q (w 0x13c209840d049a 0x84c0468077049e 0x93e28485248403 0x157a100c2010fa2) (w 0x1c5a123c565048e 0x93446d804f0402 0x104c2068213011a 0x324a046c40f0162)))) (q (q (q (w 0x103c206824302f6 0x1dc0cd82130822 0x1dc2ce808c80ef 0x1dc109823c80ef) (w 0x2ac3b380a080ef 0x10415485f103d6 0x1a4c308860f0f4a 0x11dc239804f0cd2)) (q (w 0x271c5f4408d8986 0x3b2050c5491686 0x7ec2fc40ab881a 0x3b616481f08163) (w 0x8120cdc12b0481 0x11cc23e8477049e 0x11a446d40ab8156 0x144c46d41f18156))) (q (q (w 0x194446d42018156 0xe2a102c2010156 0x80605588db0402 0x62407e80cb0655) (w 0x34dc3d0841b01c2 0x7f42c48d4b0f5a 0x16ac3cf81f10402 0x62605588db040a)) (q (w 0x103c0c487430019 0x2ae05588db0822 0x62605582c70fa1 0x1e7a0f8c5ab0499) (w 0x1e7a0c4c18900ee 0x1dc32382018b2e 0x84e209824a840b 0x82610485551219)))))) (q (q (q (q (q (w 0x1ec4104841b0aad 0x80410287e10052 0x1e7c05587d1009e 0x74c68f402980ee) (w 0xa601488db0312 0x1de0148b830f41 0x87a0c4c12f0425 0xaac3d0407780ee)) (q (w 0xa603b87a50052 0x34a203bc969108d 0x13b46db8b850cae 0x15243ae8787143a) (w 0x11fc16e843b0bfa 0x74c3cf806d05de 0x1eb432485890b56 0x1e3c2028d4b0c6a))) (q (q (w 0x13c1bd80290f52 0x2ac3e88cff0f4a 0x91420684e10196 0x8060278cff0f4a) (w 0x1eac0fe83cb0901 0x1eaa102cceb0652 0x1f441d583cb1ade 0x82601487a90156)) (q (w 0xffc16b84cf03d1 0x1f442cb820506e2 0x82435787090156 0x181c2b342058e6a) (w 0x7a417b8247041e 0x159c30282b88427 0xdc419481f50aca 0x1e7c31f821307fe)))) (q (q (q (w 0x1cd43578209040a 0x1e940eb8413081a 0x80428688db043a 0xf4c5fc87ac83af) (w 0x75c3f586470b22 0x143446d821d0f4a 0x120c3cf41d78402 0x191c2c885970f5a)) (q (w 0x4ac2ef42058052 0xb4c041860f0c1a 0x7a42618081015e 0x1540368017010a) (w 0x54c0aa81b90376 0x42410287eb0dae 0x8743d281d7108e 0xa43d4804f0cd2))) (q (q (w 0x1f44100850d11b6 0x327c00b40818156 0x2ac3e8810900b2 0x1dc2cb80290f52) (w 0x103406581790f3e 0x80428688db0102 0x16431f852e80b3 0x1c5c04080cb081a)) (q (w 0x80428688db009e 0x4245ca884680b3 0x1e7c31080e101fa 0x2ac3e88cc30c96) (w 0x1643d080290f52 0x1c9a03bcd4b0f5a 0x1dc3d58a6d054e 0xa43d481e90876))))) (q (q (q (q (w 0x1f4402c87a101ae 0x352c3d681d30156 0x1eb421d872680ef 0xdec01487a91a96) (w 0x2ac3e880590f42 0x8d41784081809e 0x106c6e9843b0ef6 0x1e7c2c68dc90a92)) (q (w 0x1dc3d280811986 0x35c2028d4b0f5a 0xa43d480590f42 0x1ea203bc0ab0fa2) (w 0x1643d080290002 0x7c4163879e8053 0x1e8401488db00ee 0x1f44209840d00b2))) (q (q (w 0x2bcc3ee40298156 0x330c3cf841b01c2 0xa405187ab0522 0x1eb421d80ab0fa2) (w 0x74c18540599a96 0x192a02cc02900b2 0x2ac43d0407783a6 0x9f43d2405980b2)) (q (w 0x16602c88da8103 0xa41058aab0f51 0x1e9202cc8db00b2 0x1f445f086930712) (w 0x16402780290156 0x1a3c2f4872c8107 0xeac04180fd010b 0x55610e80588107)))) (q (q (q (w 0x5543d283d30109 0x24ac07e8107108e 0x20e04180ab0fa2 0x259c00f841b0f41) (w 0x1fac3f080fd0e6a 0x191c5d08be10f3e 0x8c411985910336 0x10343c78405045a)) (q (w 0xa405587d10826 0x161a00fc08300b2 0x7c3d685e9081e 0x7e04182230826) (w 0xa402786930101 0x20e3d5808180b2 0xcbc09d401f803e 0x1a40f4801703d6))) (q (q (w 0x7c34987a500da 0xa405587d1009e 0x79c3eb401f80b2 0x2ac3e881bb002e) (w 0x25442340858052 0x1c5c014801f010a 0x16200fc04f00b2 0x21600f87a90002)) (q (w 0x16742c581890f59 0x10ec6d9409580b2 0x27c70187d28277 0x2494520843b138a) (w 0x8d422d8c71013f 0x101421d84ed0276 0x15243f48763138a 0x191c3ef81890f5a))))))) (q (q (q (q (q (q (w 0x1ea405587d1012a 0x183209dc059003e 0x203405785e90082 0x1914055866900fa) (w 0x1a4c3d281eb0986 0x27e40468059009e 0x1e8412d841108c2 0x1e940148413010a)) (q (w 0x13c3cf813b0d26 0x76c5ac404180b2 0x11bc42383d31766 0x11844fc8041002e) (w 0x1e8412d84130822 0x1fac36b8029010a 0x1e7c09d80950c8e 0x7c3d48083021e))) (q (q (w 0x1a4c3d280ab0fa2 0x1eb200bc059009e 0x2043d580a30a16 0x7c3d480170336) (w 0x104c05587d10052 0x5ec00d4017881a 0x96c0ef401f81e2 0x13e0b381de8083)) (q (w 0x189c30d80f500b5 0x242c6a5890480b7 0x20c422f88ba80fb 0x4f414440819a96) (w 0x304400b408381e2 0x21603a80710292 0x158a046c5070a7d 0x137a04ac5d1084e)))) (q (q (q (w 0x11d404440ab898a 0x205c09886108113 0xca439486d50b46 0x12f441b88c106f6) (w 0x4ac30840af8196 0x4ee25e85d103d2 0x526015820f059d 0x6340c38d630575)) (q (w 0x5242b38c1903c6 0x125c045863f0012 0x4ec05188ad097a 0x23dc483850f106e) (w 0x1434213863f0156 0x22c23540098ba2 0x22b425e85d1092e 0x241c28788370146))) (q (q (w 0x109c31f80ab11ee 0x2bc489408b8a1a 0x30640fa82110cfe 0x4ac22585630c46) (w 0x143c23a84710ba2 0x2428684270c7e 0x83a004c0890116 0x159c24b82a30056)) (q (w 0x5a015c4bd0ba2 0x2266cd816d025a 0x286a045c6030f91 0x36a404440ab8856) (w 0x3bc0a181e08113 0x9d43658270815f 0x18cc088864a81df 0xd3c29881d88223))))) (q (q (q (q (w 0x574144412d86a2 0x237c435831506a2 0xc5c0c980588277 0x37202cc97312e2) (w 0x5264e287630e32 0x16541178cc90231 0x8441ea41558876 0x5e60c1827082db)) (q (w 0x61e0b7812f03b1 0x13c20c4c3770609 0x9c20c6c4f30942 0x175433f412d825a) (w 0x1f220ebc2150cba 0x41c49641d98be2 0x7c61f3864683d7 0x806097816107b5))) (q (q (w 0x1fac39a822d1485 0x3712102c7df138a 0x2fa104c8231472 0x108441784db0202) (w 0x3f427f8435079e 0x8241818941007a 0x1cd43578977138a 0x191c3f587e10fbe)) (q (w 0x23ec35e8830807b 0x1fc00c8067007a 0x17845c383ab0dd6 0x17c41c9861f035a) (w 0xa3c039850913be 0x19c60f865d1636 0x814104403d8032 0x1fc0a787250fc2)))) (q (q (q (w 0x142404b803d0dd6 0x6b4147839300e6 0xeac58d85e10be2 0x2e1c32e89df183e) (w 0xca01ec01900ce 0x20c2af868112a2 0x263464683670c46 0xce09586390b9e)) (q (w 0x2fe03582e30721 0x183a05cc3bf0171 0x16142a3860b0c02 0x5842f68201027a) (w 0x61445a413d825e 0x2094508890c829f 0x197458d81ad00fe 0xe4c0398509030a))) (q (q (w 0xb4460f8b1b051e 0x19c5c3865d13be 0xfa401e814f0032 0xd3201ec01900ce) (w 0x1424222853b1592 0x1fe64f881880e7 0x1fac36b84190b46 0x1a4c01e88390c8e)) (q (w 0x174c0788610829f 0xc041ae41618256 0x21543ec85c70d86 0x11ac36f8b59115e) (w 0x1a4c2a081b902c2 0x84401e812b04f2 0x1a40e086f2840b 0x130c19e88190996)))))) (q (q (q (q (q (w 0x13a104c4b3097a 0x22bc0fa846b0522 0x327c40c80bf061a 0x9e410287b30196) (w 0x1fac38487350d26 0xf42a081b90c8e 0x23741dc807e817f 0x1fac36b803d0d26)) (q (w 0xbcc14a87df138a 0x1f843d8854917d2 0x21a429e407f8c8e 0x1fc3d988590406) (w 0xbcc5f48039052a 0x6e405f89030a92 0xf434988dd0a82 0x1f843d887eb0dae))) (q (q (w 0x1fa43b187df138a 0x12ec10440398c8e 0x20e40a786470072 0x25c484886700e6) (w 0xe3201cc03d0d26 0x1424222853b1592 0x2274083884280e7 0x1ecc0b0846b0dbe)) (q (w 0x1fe2a081b902a6 0x12ec45f84cb0389 0x202c03481590376 0x22e403f84bd0986) (w 0x1fac3f086d71ba6 0x25e2c880d70c8e 0x11ac148832d009d 0x327c40582bd113a)))) (q (q (q (w 0x1b5c03f80cb06b6 0x150413c86470fd6 0x2f9c33984d6809f 0x1f8403fc9770f62) (w 0x13c50888b90c8e 0x25c2c8803d1186 0xc44156404f904a 0x2fe10b823b005a)) (q (w 0x22e422e807f0eb9 0xdb414480bf1422 0x21c2f885ff0bf6 0x132c3e4808b00d2) (w 0x12f426188bf1016 0x25c02784b30976 0x22ec2c88073104a 0xf401c88b51186))) (q (q (w 0x13e62189448073 0xe40af869301f5 0x13a01cc03d0c8a 0x131428080739592) (w 0xe2045c03900ff 0x1d5c2124097883e 0x29c1fb803f074e 0x10ec2a081610372)) (q (w 0x1ce422d403f8aa2 0x11ac01f84b30986 0xf9c36b8763115e 0x134c32387eb0fd2) (w 0x19c21d88dd0072 0xf434989090116 0x22c0f88066814f 0x2fe01e86931212))))) (q (q (q (q (w 0x36e40758d130a41 0x20620a7c16307be 0x1b403481610986 0x53c00e88550346) (w 0xe423582170ba6 0xf4349808b00ce 0xe1442a40a7814e 0x8d42338c550bc2)) (q (w 0x1fac3ef86d7138a 0x29c48186470a92 0x242446e808b00ce 0x1a4c01e80bf115e) (w 0xf4349886703ca 0x29e0458067012e 0x130c22d80691015 0x2274235803f0966))) (q (q (w 0x1fa41f386d70ec6 0xe426986470fd6 0x10ec04b88251162 0x22ec2c8808b00ce) (w 0x7c444e403f814e 0x6e43ce40bf8b22 0x33520b1c54102c2 0x130c405806919a2)) (q (w 0x210c08481630966 0xe401f8217029e 0x11ac2e985910876 0x25c45d8825017e) (w 0xe6053808b00ce 0x13b422d8493013d 0x1fa449282350ec6 0x15242c8843b0fbe)))) (q (q (q (w 0x22c401c88b90c8e 0x209405f83390b22 0x19c04b80a71176 0x182419e40398116) (w 0x287a01fc59f05be 0x4f4041857f050a 0x199431185e9025e 0xcf40ee8bd88117)) (q (w 0x23b420c85091a2a 0x25e476835f02be 0x2f84083846510a9 0x27e036803d0d26) (w 0xa6c24b803103bd 0x18343b88031853a 0x27c457846b0bb2 0x286434785410372))) (q (q (w 0x25c00886650c4e 0x2c6c5b38b710116 0x57c2f4803f1206 0x1a4c01c888b11da) (w 0xf8a045c03d097a 0x13fc1648349035e 0xcf422385870b02 0x1a3c31186650116)) (q (w 0x222c0af8b1b126a 0x1a4c01e80390bd2 0x12ac16484408117 0x38b418e803f089a) (w 0x2c6c445859f0dda 0x37ea01fc5e90d1e 0x1b45f0810f0212 0x20e4033855b025e))))))))) (q (q (q (q (q (q (q (q (w 0x150428785010372 0x222c19e84bd0a76 0x2c6c311808b0bd2 0x25e01e80390d26) (w 0xa1a04fc50105a9 0x18342e287f90152 0x7f418688190216 0x19942f48a19126a)) (q (w 0x1c2425d89031636 0x191c3f087b10fd6 0x25c01f847b025e 0x1a4c01e80390116) (w 0xe6c0658332814f 0x21546458499115e 0x29c008806d18aa 0x19c32387eb0dae))) (q (q (w 0x25c23d812f013e 0x189c2f48a190116 0xe4349803f1636 0xf401f8b71007a) (w 0x182201ec6930072 0x41c1ad403f8b3e 0x1b40dc859d17c2 0x183414c80308117)) (q (w 0x22c44e846b0bb2 0x1504284882505da 0x189c50c86710a76 0x12f401e80fb1636) (w 0x191401c85e9007e 0xe401e888b117e 0x111c01784fe8063 0x17a407d89350062)))) (q (q (q (w 0xbe01e80390c8a 0x42444e8c8b1085 0xc60368be1021e 0x14040dc882500ce) (w 0x12f429d85410a1e 0x1674017888b117e 0x22e01e80390ce2 0x143c0dc80311049)) (q (w 0xc62ce8ac90472 0x17a45d78a170585 0x27c0188066812f 0xf401c86710116) (w 0x19cc179402f805e 0x86421480ea8063 0x78c5ec40398bba 0xa0417b8a5a807b))) (q (q (w 0xbe01780679346 0x7a4045c3d114b5 0x29e0f187f4813f 0x132054c1e91005) (w 0x3c00b404d86d6 0x12ec007c0150026 0x7a45d78aa10027 0x562f4888b025e)) (q (w 0x188c30d84270055 0x1c403a80288057 0xa7c15282748053 0x42e18b8028817f) (w 0x4f60c9813f07f1 0x13da0b1c10307f9 0x1a3c3128d5718fa 0xdbc00741a38d1a))))) (q (q (q (q (w 0x12ec44f41af9a26 0x4ac108844f001e 0x7963318b8c838b 0x15a20b1c1630785) (w 0x2e46b341f18ba6 0x3a60ee80e88173 0xf5c0148083030d 0x24c4652834b0246)) (q (w 0x61e2f4812f02de 0x25c31d84bd001d 0x80e4458b1b0c46 0x307c0eb87c9001d) (w 0x15741748288840b 0x12410882790402 0xa12104c12f0a9a 0x2a5438a8c450106))) (q (q (w 0x83e445812f0bd2 0x77a109c71f101d 0x3a10cc0f5167e 0x87631286630f46) (w 0x5de13c816702ed 0x2e210fc2930ccd 0x84c1d740b98a12 0x17c0f74213876a)) (q (w 0xc7437680ec80bf 0x8142f8833481db 0xfc0074205931a 0x80a01fc5e91116) (w 0x14042628073025e 0x2ae31f80aa80e7 0x17e22a805f08b5 0x174c0bd816b0ac5)))) (q (q (q (w 0x87458d416b81e2 0x2b2429d804f097a 0x23ac101c501098a 0x327c40b421d8af2) (w 0x3a11ec2a10467 0x9060e5823908ca 0x1ec0d741e583ca 0x22b420a83ab08d6)) (q (w 0xdec6888dc507ea 0xb8c48081ad1226 0x1d4436889a5058e 0x327c40b82a10daa) (w 0x10540958c928487 0xcdc6e2890103ea 0x11ac489837b1ba6 0x90c11f88ad0dd6))) (q (q (w 0x205c1f782a10da2 0xd441b80d7193e 0x15e410e81e510a6 0x222c047421d9272) (w 0x14ec56484bd001e 0x5661d68158811f 0x4ea121c37f0891 0x10740314245957a)) (q (w 0x16346e98ab680c7 0x6ec0f542478836 0x205c45688530756 0x327c1908d59014e) (w 0x268c039828111d6 0x1ce46081e9106e 0x3fc62840a7843a 0x26d4366822905b6)))))) (q (q (q (q (q (w 0x624031845b0872 0x1b4c4d287610486 0x214c0dd8c050da2 0x327c25988171ab2) (w 0x1b446c890b1a7e 0x14b4295883701ae 0x244c0f180b311d6 0x23040538595030a)) (q (w 0xfa031c907043a 0x23ac163890105be 0x18c41b81e30166 0x15e410e88c1014e) (w 0x29e03a812480c7 0x18c10e84e71181 0x29d43af40638af2 0x20dc06b88ad020e))) (q (q (w 0x3fe6db825e8167 0x214a092c2ab1181 0x49447580b31ab2 0xc8403988c100c6) (w 0x1b4411e40739182 0x80c47580d70d5a 0x24e441b807300c6 0x1ce09488a280c7)) (q (w 0x9d2059cd591099 0x2392092c19503f2 0x229a094c8fb058e 0x18a0c2c8a3058e) (w 0x2442f40638af2 0x1dcc47b4009816a 0x115c23140b580c6 0x18c47b810907ca)))) (q (q (q (w 0x7e66ac88c083d7 0x13201ec03d064d 0xfbc0c5404d9252 0x18c47b8109193e) (w 0x87641b81f910a6 0x205c2618d3f1181 0x214c41b821d0376 0x230400a890703f2)) (q (w 0x2fe4502808a802b 0x23dc45680a3120e 0x54460883700c6 0x22e19088c0802b) (w 0x12fc1204015802a 0x43c22888eb0377 0x18c47b88ad0606 0x5405a837b106e))) (q (q (w 0xf7c23281ae83f3 0x205a0fcc1f9043b 0x20dc0fc81c11c0e 0xa1460941f9802a) (w 0x4bc0b785e91116 0x11ac078818b120e 0x1b3c49481c3115a 0x5441b810918aa)) (q (w 0xfba0e1c06311ee 0x214c01a81c3193e 0x70e00a883703f2 0x167c2e98a190ac1) (w 0x241c48085e90a9a 0xcdc0f581f503fa 0x134456846b00da 0x2f2436786d1134a))))) (q (q (q (q (w 0x20dc429890b0386 0x541bd81f9006a 0x13605a806311ee 0x1a34015866310bd) (w 0x81c1d589011a26 0x327c40b82e307ea 0x1d4402680d711d6 0x2f2436986d50e0a)) (q (w 0x1b40fc8853006a 0x20dc03188f70386 0x5600a80b506f6 0x1a9435c851d02e9) (w 0xae13f87130db6 0x5bc1a7810b0259 0x7a4242404d825e 0x5205ac0151182))) (q (q (w 0x110c2b1410b883e 0x7c0bd85d304a2 0x26a46e4401f8256 0x10220b7c2cb06c2) (w 0x5bc065824102fa 0xf64144801f1202 0x119432c820f03ba 0x242c05b8853002a)) (q (w 0xb2c45680b506f6 0x18c47b810b11d6 0x24040958178803f 0x48409380e104a2) (w 0x83c483801f01fa 0x2dc42980150cb2 0x23dc165837b1216 0x23ac45680b500c6)))) (q (q (q (w 0x37c014401f8216 0x2dc4298015003e 0x2d4165837b1216 0x23dc08588eb115a) (w 0x774044401f80c6 0x22600a801f0a1e 0xa407181231a15 0x5400f850f0112)) (q (w 0x7d466789008113 0x64c09681c90256 0x7740b280cb0a22 0x134483813b01e2) (w 0x2244758015003e 0x9d4078846a809b 0x384480812b0306 0x3f44508187120e))) (q (q (w 0x23ac00a801f009a 0x13603188f70112 0x217a05ac44f03e1 0x2d4219847b00f6) (w 0x3c40c785110192 0xc5c09d8085069e 0xa403880750246 0x18c04484d1009a)) (q (w 0x11e200fc015003e 0x6c401e40298876 0x4143b5403d87a6 0x1e0c3c68dd7031a) (w 0xd7c068871f073e 0x241c241890103fa 0xb2c48588d90f26 0x22b418181f30d66))))))) (q (q (q (q (q (q (w 0x18c47b810b11d6 0xf4429404d803e 0x77402680fd0236 0x5403188f7115a) (w 0x241c2ca8028807b 0x222c259806b05c6 0x381c1208541102e 0xdec05b802990a6)) (q (w 0xb2c0ee803d1182 0x242c456810b11d6 0x7c00a806311ee 0x116c06383f4807b) (w 0x1a3421d85950756 0x217c4458663120e 0x8e42a08bd90966 0x23dc03582e3037e))) (q (q (w 0x102c489837b003e 0x214c19088c100c6 0x540ee803d043a 0x7ec03040158466) (w 0x20cc22f88bc803f 0x20bc22f88b8807b 0x20ac22f88b4809b 0x36006882c80c3)) (q (w 0x52035c11711f1 0x4cc00b407b8c9a 0x16602c813900b2 0x2a2039c0731055) (w 0x18c0b94085813e 0x18d4286807a8113 0x1ee031801511c2 0x15bc0a382810249)))) (q (q (q (w 0xa847038812813f 0x8fc394884b0daa 0x1ec03580891a22 0x1842054c01500c6) (w 0x130c098813b017e 0x1a40a9881301fa 0x374c0ac86d100aa 0x330c30d88ef091a)) (q (w 0x35c05488a500ee 0x18c03d808903a6 0x3fc1924055802a 0x1b4c0fb89a50e0a) (w 0xa8402b801f0da2 0x165406b81c105c6 0x330c037401f80da 0x5403d84d300aa))) (q (q (w 0x330c086405580c6 0x2144f688b480af 0xaa037c01503a6 0x10741bb837f0462) (w 0xda43938a210f0e 0xb2c21d8a691682 0xc0c1a3810f01ae 0x546a588bb1162)) (q (w 0xae02a889d117a 0x10740ce86b904c1 0x29b43c387330e52 0x2d0424880e106d2) (w 0xd1c08780d70876 0x15444e802b0606 0x546a588bb1162 0x345a015c06f010a))))) (q (q (q (q (w 0x1dec3bf843b046a 0x284456685490b1a 0xac19c81111172 0x352c04288b11176) (w 0x15403780d7002a 0x323431186808057 0x2d0c11882e480df 0x1efc1fa85751a8e)) (q (w 0x1cc43a586cf0e46 0x43c01b8d6f19a2 0x1ee181811f0876 0x18c0db89ed0065) (w 0x27b2019c01503a6 0xfd2044c01503a6 0x33443a587230562 0x2a41d58b588153))) (q (q (w 0x1a9438d807b0516 0x1a5406980cd0132 0xdec0878303023e 0x204203dc43b11ce) (w 0x239403d81c1193e 0xac019817f0112 0x15400a8d4b000a 0xcc04488a28067)) (q (w 0x44431a810c8067 0x74c03180330c96 0x7d405a4033802a 0x91c19b800b114e) (w 0x5f42598069190a 0x90411c85411012 0x72c06b84d31c0e 0xdec32c87db01e2)))) (q (q (q (w 0x349407e819f0596 0x35c0e980630876 0xcc6a5815b1152 0x1a600a80550056) (w 0x1a40e08c9f1011 0xcc015805502b6 0x23ec1d682b680d3 0x213203dc0d7109e)) (q (w 0x3f4084834f07e2 0x1ec21d8d250113 0xcc06b8d4b1b72 0x186c088802b00aa) (w 0x1a40e9864b0c42 0x3844264099802a 0x352c6dc807b0112 0x186c3108099037a))) (q (q (w 0xcc034864b0222 0xac00a81d300aa 0xce286853e8057 0x352c6618ab10251) (w 0x612034c02b002a 0x1a40518cc31562 0x1ee0158055002a 0x546a58cc30251)) (q (w 0x330c05940898056 0x2a655880148133 0x1ec0318ab100ad 0x8744214057802a) (w 0x2240e881090132 0x1ec015801506be 0x15c06b805509a6 0x1ee10e807a8113)))))) (q (q (q (q (q (w 0x26668985ef0581 0x214400f8c9f1001 0x8dc084840700f6 0x35c1bd806903a2) (w 0xac02a80570596 0x8840da401f8112 0x18c00f800d002a 0x88464d88e28057)) (q (w 0x352c472807300c2 0x11a42898063001a 0x2a400a801f1056 0x15e661801480ab) (w 0x18619c809f0bc9 0x208c1e68ded0c95 0x20bc07080fd00c2 0x3441281e900ae))) (q (q (w 0x11a441881d300aa 0x7c00a8d4b00c6 0x1a6088801480c3 0x247454b80430035) (w 0x5f464f81b3190e 0xf6400787db0106 0xc6423d8bd90cb2 0x5bc05b85e50196)) (q (w 0xdec41981d30006 0x38407e82cb00c2 0x20c40068069105e 0x546a5806308d2) (w 0x289a001c055003e 0x25dc3d88b810186 0x88c0508b430f76 0x208c3258621069e)))) (q (q (q (w 0x3842c680fd0006 0x1a4417841b0a92 0x352c23481d31062 0x7c00680550596) (w 0x522001c01500c6 0x2843d787b5045e 0xec42a480d101b2 0x12241af841b03fa)) (q (w 0x2042ca8057009a 0x1541658015007a 0x18c00f8003001a 0x352c01588308037) (w 0x6c1ce801f002a 0x1c2a015c0150006 0x1ef42f182d90126 0x7bc35288290426))) (q (q (w 0xc1c6db81550ae6 0x32ac0c4841d0c2e 0x26c4d28b81064a 0x154165801b06f6) (w 0x18c006843b1066 0x546a588310b2a 0x184a01ec003003e 0x14d40898c9f03de)) (q (w 0x1e1c48a8b410232 0x10e2ca843b0eba 0x165408c892706b1 0x2c9c12a8322809b) (w 0x116438c849f0c2e 0x1e243b087bf08aa 0x13406e8535122a 0xf406880d909aa))))) (q (q (q (q (w 0x87440d8043134a 0xb2c00d837b0a56 0xac411883300aa 0x1654031800d0876) (w 0x7c00a8d4b1062 0x32ac058403d8006 0x1eec35783250652 0x26c26c86ad0f06)) (q (w 0x154165801b06f6 0x18c006843b1066 0x546a588310b2a 0x1d62026c003003e) (w 0x157c13b87bf0a8e 0x24542e285cb0f12 0x1f3c32a85330cf6 0x26c1a181ef0f8e))) (q (q (w 0x20cc165801b06f6 0x352c41885950876 0x20bc31985ab0006 0x87440d80d1002a) (w 0x1fdc0158823009a 0x25dc26b8417082a 0x7c01e8063001a 0x108c191405780aa)) (q (w 0x26ea030c6170a8e 0x1efc638845b193e 0x14d448a87890ec2 0x1054030815500ae) (w 0xdec4d2897709ae 0x3421d82cb0036 0xc6a588310b2a 0x5441786330b56)))) (q (q (q (w 0x15401e821d1036 0x7c031802b1046 0xfd42e98ba480af 0x69c0d0846b00be) (w 0x24545a085350a66 0x15c3a6875d0f0e 0x134068821d1036 0xdec41785ab007a)) (q (w 0x20cc02a82cb0036 0x3421d802b1046 0x352c418859500c6 0x6e001801f002a) (w 0x20c400d803d0911 0x3402a80151a96 0xe740018063003e 0x5741a54003802a))) (q (q (w 0xe0178002802b 0x3b2009c4bd0025 0x167c25d83990132 0x7a4307401b895e) (w 0xae04b8b1a803f 0x87a01ec03f0976 0x1484144803f8006 0x12416f82010336)) (q (w 0x13600182790a9a 0x1ba02ac0f90155 0x15e00182110256 0x20da013c0271059) (w 0xbc460405f805e 0x33446b5834480c3 0x1a600d890680c7 0x2f52037c41f00bd)))))))) (q (q (q (q (q (q (w 0x1ce1a28341044a 0x15203dc0ad01cd 0x1f6402940558006 0x310c2de88db0e7a) (w 0x4ac04a804d035e 0x140402a84c50422 0x136001802f11ee 0x652029c00300f5)) (q (w 0x7a420082750916 0x9e410880530256 0x10203dc8c10006 0xa4c1b281b914fa) (w 0xa240e78d03010e 0x183c2f885ef038a 0x205c09884c302c2 0x10ec66886cf0aea))) (q (q (w 0x254037804d021e 0xc017812b0422 0x13401e8906809b 0xbc03d802f0256) (w 0x1e640fa8052809b 0xeac1a287310e0a 0x4d40a0822d1a26 0x259c621804f01fa)) (q (w 0x52c19c82790ad6 0x154262804d00de 0xc01788f70a02 0x1fcc1f68aba809f) (w 0x241c3d1800909c6 0x23dc2628501009e 0x26001802f04f2 0x28c48384eb0035)))) (q (q (q (w 0xbc026806f0012 0x9c416280448013 0x4ac00dc193032a 0x4dc09f8016808b) (w 0x136280896700aa 0x2445680f30565 0xbc41b8003005e 0xcfc02288da809f)) (q (w 0x9e4108800700a6 0xbc00488ad0522 0x13447b40458006 0x1360178009115a) (w 0x10ec0848a6b1791 0x14c0a7885280a7 0x11423582170ba6 0x304483804d009e))) (q (q (w 0xc0178009115a 0x11416788c0808b 0xc0178009115a 0x1e4c30b8ace8013) (w 0x1162022c43b045a 0x1bfc032825d0046 0x16ac18540238eb6 0x3ba004c0030012)) (q (w 0x5da026c01700ea 0x13e00182490c56 0x79c0f083870ab9 0x4ac108800904f2) (w 0x81448940558006 0xb2c03540658006 0x2464e882a80d7 0x1d601788ea80df))))) (q (q (q (q (w 0x59a037c00900de 0xc0c8407b8006 0x21e00181cc8103 0x77a044c00303b5) (w 0xc0f040938006 0x25e00180f6812b 0x85204cc0030415 0xc12d409b8006)) (q (w 0x2a60018278813f 0xa4a055c0030521 0xc10b40ad8006 0x2ce00182fe8163) (w 0xcca05ac0030625 0xc1be40b78006 0x30e0018386817f 0xe52063c003071d))) (q (q (w 0xc1cb40c98006 0x34600183a0819b 0x2f32069c0030745 0xc1fc40d78006) (w 0x37600183f281b3 0xff205dc0030175 0xc15940df8006 0x39e001821a81c7)) (q (w 0x302076c0030491 0xc00840c18006 0x12600180488023 0x172072c00301c9) (w 0xc079405d8006 0x3c600181e681df 0xba2079c00301e9 0xc11d40f58006)))) (q (q (q (w 0x3e6001821081ef 0x2f207fc0030299 0xc0a140bd8006 0x76001801c820b) (w 0x40a085c0030675 0xc0d241038006 0x45e00181d68227 0x1a08cc0030389)) (q (w 0xc0b640078006 0x2be00180ae823f 0x58a074c00301d1 0xc02041218006) (w 0x48e001813c8083 0x82202dc00300b5 0xc0bb41278006 0x4b600182188253))) (q (q (w 0x17a001c0030171 0x6b400840b98fde 0xd8c1b3868c8023 0x9d404180ad0102) (w 0x2a4089804d00e2 0x13609580f90ad6 0x4ac0548d3900bd 0x44441b4071809a)) (q (w 0x134038882d0002 0x46c2dc404d80de 0x1c664d8595008a 0x165402280fd06e5) (w 0x3402e80710a26 0x1c60268939005e 0x89c42240818172 0x13bc5c584d70d52)))))) (q (q (q (q (q (w 0x129c0c087630046 0x2e741d587c1138a 0x105431185470d1a 0x19643ed80f701da) (w 0x47421d85ab045a 0x17942ca8045022a 0x441b8595008a 0x1c44198081105a)) (q (w 0x440378005009a 0x241c2cf803c8023 0x8e0178c9d0022 0x8c4188d4b00bd) (w 0xbc48940118022 0x6a2011c7ef00ae 0x198c294809102e2 0xb8408c86f90996))) (q (q (w 0xc2433b83f505ae 0x1b8449487510b8e 0x313436786d50462 0x7944298107078e) (w 0x327c1f788170382 0x1fbc00488eb1216 0x1b7c066816a807b 0x462022c12b0012)) (q (w 0x3d4041828903b2 0x4ac07c80a9009e 0x32c01e8b9a809b 0x214c01a804d0766) (w 0x24475814b008a 0x44002802f0fde 0xfc1c040238046 0x80402582890ba2)))) (q (q (q (w 0x241c2a6804905be 0xbc01ec0f90152 0x5a011c7ef0046 0xbc032403f81e6) (w 0x10bc0618566808b 0x119405885d3010e 0x2405486df019a 0x214c01a8c4c8097)) (q (w 0x964036804b0296 0x443f78023005e 0x57c02884d08047 0x28c470404b8012) (w 0x1462ba8232809b 0x241c5a0878d0dae 0x44447b810f024e 0x28c03440578012))) (q (q (w 0xf24425406591ee 0x36bc02740698776 0x2423286df01ee 0x212c1d98068809f) (w 0x23c4036822d009e 0x14da034c5ab1a96 0xf8426b84db0a5a 0x24a4668822b0202)) (q (w 0x24ac29a853312ee 0x6f40f686d10d9e 0x13c4278bc90766 0x28c03e843f00da) (w 0x352c2d58069021e 0xbc025805700ca 0x4400280090046 0x49416681948047))))) (w 0xfc1e9003e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8120885333),(1,14429905049),(2,1491011),(3,125906699345960),(4,1876181),(6,117655797940248),(7,14631420108),(8,125906295644184),(9,1786065),(10,855784546461147176),(11,9798992004),(12,2072663),(13,8560140531147125874728),(14,12281454625),(15,70126183976777236107001896),(16,7895661374394757095449),(17,125906295726135),(19,14362001432),(20,614066620945943628112646709278),(21,15571149008),(22,14228693133),(23,121),(24,13134644787066249650261),(25,16711852192),(26,9150296712871999447073),(27,14905446628856175190060),(28,1130529414310109317),(29,118761685827763),(30,9150616503080159330344),(31,10000416902),(32,959370086669648020),(33,8437858760931372306404284089835551),(34,16644874364),(36,15504023725),(38,64685353232786858495516697),(40,10331293639959996735510),(41,3800421128088628486169),(42,15369510952),(44,824246151842562088),(45,16845742213),(46,1253525),(47,16644243480),(48,16644571200),(49,8377402761072106501554490648748054),(50,74961850388729062452699161),(51,193),(53,136903559970901),(57,1000349247404596392922376904726),(58,16644735060),(59,16712106024),(61,1548461),(62,8053940326),(63,15436800213),(66,1581096),(67,1417349),(68,12953559213),(69,136351723749440),(70,16711868576),(71,1769687),(73,1098981675118133396),(74,12617810068),(75,1745045),(76,2040053),(77,2072821),(78,114362968211629),(79,2007253),(80,31435871794170939534786596),(81,463918594066292761),(82,16644751446),(83,74961333605192469249458216),(84,2007269),(85,1499315),(87,103364361756712),(88,15369347237),(89,16442687608),(90,1548462),(91,134152365383828),(93,824242300531507223),(94,16845750420),(95,125906027970693),(96,15504023735),(98,9335151503865624060082),(99,2072735),(100,1026937827123232928),(104,14295646382),(105,15369388165),(107,3210030736638981873668),(108,12282282134),(109,13208332683068834242601),(110,139101107282078),(111,11678285977),(112,463926292795531286),(113,9150616485490188255352),(114,1220755),(115,134152700739732),(116,14496768136),(117,1130533264211607716),(119,14295441557),(120,1581245),(124,15369281576),(125,1117010369560707136),(127,1581209),(129,11611185192),(130,11074052136),(133,12282331286),(134,9187505487084369928276),(136,16711983144),(139,2072781),(143,125906363514920),(144,95668183179304),(145,118209782013992),(146,70126183859674299409661992),(148,125906028175508),(149,15638241320),(150,1098981675118100613),(151,15638257704),(162,1603336999258103813),(168,262463237633895815541051154436),(175,138552828133500),(185,14362001472),(197,3800421109945612812296),(202,1044931881714614312),(203,16711852191),(209,126458334470334),(213,107606942294677604379828265),(215,1671358),(221,1745055),(227,136903559790678),(242,1761439),(244,12953460776),(257,1761493),(262,1026915284114505769),(270,1499295),(281,16643981328),(290,74961333740312002607120424),(299,9150409285268282744855),(300,9150616450848994435111),(314,1044931881580167208),(327,2072820),(331,125908309442644),(380,29961965646353279914391517415375372036078223695893),(381,93997819861729392307134505),(397,10921215642753537744913),(400,1581239),(462,2039961),(466,3800421126440300650518),(483,10330469445491778330632),(527,1745049),(537,125358554259588),(543,116556286443604),(565,1499308),(579,8707732500884695056524),(580,3800484193329906098217),(616,1139547059529613432),(622,27808430103891370167140360),(626,255046176052570540550318596104),(641,977398225181523992),(679,15436906723),(698,1261043631469543441),(700,2040023),(736,89770712068139015456874534),(812,1433759),(847,1787965337157812228),(850,1823994134176776196),(853,229254349103172),(856,11474370266437979136041),(858,31435281358738545006813192),(863,106114617499808),(864,31435023095294520595759112),(868,96218006151318),(874,3514649),(898,3481897),(922,3547447),(926,126457864577158),(944,3481929),(950,30528587061574419771236372),(984,3416421),(1015,16711983319),(1022,267426484283635801780595662853),(1076,229253879308365),(1077,12819292332),(1083,1531292598487457812),(1093,1892571),(1104,9150409303414520447096),(1113,11437373174605322534943),(1172,3383607),(1178,1949907),(1180,1761433),(1209,100617260621974),(1211,3416405),(1233,1581228),(1242,119688268305299409180672066),(1245,83572547723273),(1305,12101519014403300991001),(1343,11437274089914821238809),(1362,10920940892388331929625),(1368,2040021),(1374,9150553435095270719608),(1388,32644834507279762436161544),(1399,1071983720075149383),(1421,2048231),(1462,11437373174605322436639),(1474,2150190453584585897409895756611588),(1497,106115489988767),(1508,10330568530181809758233),(1532,1892542),(1538,1261030437799796756),(1551,2072783),(1558,31133566412661804285370376),(1574,19647073881740212246355976),(1578,10330568530181138620424),(1605,15503646879),(1615,145),(1633,2040037),(1640,227054990180374),(1701,2040039),(1738,11474370266987869519910),(1743,93695551328666361425813529),(1764,186923755413524),(1768,229254953082900),(1771,1531292599561445461),(1773,89464348029149190027550728)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755182 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x14e401d8025017d 0x1afc261873d00f2 0x9d4092801f008e 0xf40f4856b032a) (w 0x3e4095802f1182 0x1fbc01180110296 0x17846ca8d9e803f 0x151c34686890756)) (q (w 0x214c2b380eb0b2a 0x121c4838bb3005a 0x12417b85d30112 0x230412c89a30162) (w 0x2a43f7801f005e 0x7e01180110012 0x3ea012c0a311ed 0x442016c8bb1a96))) (q (q (w 0x5cc00480fb0146 0xec05180548077 0x7c01181730022 0x15466180648077) (w 0x7c017803b005a 0x4600880090046 0x440178cc31159 0x7e2bc88ea8023)) (q (w 0x8e0af806b09a1 0x5a2016c1c711ed 0x1740ee80e9014e 0x39400b403b8a12) (w 0x4408f80ab01a6 0x1c07c812b0036 0xbc14b40078022 0xb8c11940178012)))) (q (q (q (w 0x4a200dc007005e 0xf600880ab0196 0x25dc3a8887707e9 0x6c60286d10daa) (w 0x20dc0038045003a 0x44001846b007a 0xd4a00bc017005e 0x2a9401c8223157a)) (q (w 0xeac38281af0d1a 0x301400b85950da6 0x11ac41b803d0036 0x7400380ab0006) (w 0xbc00880c1120e 0x2403a40179986 0x20dc02e80e28013 0x5c01380090002))) (q (q (w 0x241a000ccc30022 0x304052802f00a6 0x1c00080170022 0x87442940019986) (w 0x330c0008011005e 0x22d407f882a8003 0x18407f805e800f 0x18419080108013)) (q (w 0xfa000ccc30002 0xbec1a2401181ca 0x13e427b80fd086a 0xbc4804017845a) (w 0x2a942e08c2c8037 0x1b40ea881105c6 0x10fc283808d045a 0x376c0a8402791d6))))) (q (q (q (q (w 0x104151820c8073 0x25c04f8199025a 0x3c4064862d0002 0x372201ec00103c6) (w 0x1eec0ff897701ae 0xfe06d80e10142 0x6a020c67315b1 0x374062401b8002)) (q (w 0x26c60f8117001e 0x244c2b5854f07ca 0x244c063800111ee 0xbc4898019005e) (w 0x20dc01d88f68033 0x15ac03f403b805e 0x1aaa022c02f11ee 0x15d436887b10062))) (q (q (w 0x6c11981070836 0x1d401d8019115a 0x214a00cc02f008a 0x23dc00c803183ca) (w 0x1b240904019805e 0x38407e811b10a6 0x6c20f81dd00ea 0xbc41b88ad0032)) (q (w 0x334436780508037 0x6400d843b021e 0x5200cc02f115a 0x34200ac0ab07ba) (w 0x91200dc0150156 0x25201dc103020a 0xec008c011016a 0x6400a80a50246)))) (q (q (q (w 0x40c06f403b805e 0x11600a88a10216 0x20dc02280b5015d 0x11600c802f002a) (w 0x164429810901c1 0x6c03a80451202 0x401d8019005e 0x2c08280108037)) (q (w 0x2e00c80150036 0x4bc44580130055 0x2e017800b120e 0x2c008c09900ed) (w 0x2c04288c08017 0x23a005c011005e 0x46017800d0a06 0x5603a839d1055))) (q (q (w 0x7543ff89bb09c9 0x1cd45b6881b0066 0x8b406d843b0f86 0x208c41b8d4b1062) (w 0x44017841f105e 0x46000800b002a 0x2ac07780b708d5 0x54558805f013e)) (q (w 0xeac03140118022 0x17a458d868f0c46 0x1c5588008802b 0x6f462640078022) (w 0x26005822d00da 0xb400481971095 0x2610188f7114a 0x55c36789290029)))))) (q (q (q (q (q (w 0x1b40a58907006a 0x4600580a3021e 0x185c0a285890071 0x1ec449487051166) (w 0x315436886cf0da6 0x213c47d81bd189a 0x446a5850d0c92 0x28c03e809f00da)) (q (w 0x560dd80010016 0x2400a8ab11159 0x1ac2004c005005e 0x212449a8a7f0bc2) (w 0x68c1d58027002e 0x16342a4822d0a0e 0x238c451804d1a96 0x2403a802f087e))) (q (q (w 0x26000800b000e 0x1b448382570315 0x205a00ac00b1562 0x1ec64f80930636) (w 0x24042cd809f012e 0x2ac405580010016 0x1b4c3828bf910d6 0x54645885318aa)) (q (w 0x2ac4017820311ee 0x2400e800700da 0x15e408640158016 0x2400a801780ea) (w 0x9448340098002 0x560058ab1115a 0x546a5803d1181 0x560058203005e)))) (q (q (q (w 0x10fc451801f0099 0x240038015005e 0xbc04540078016 0x2400380171562) (w 0x2626980078002 0xbc48980b3051d 0x16c219809c802b 0x240d7868d097a)) (q (w 0x88c05040178002 0x2c6c0fa80d9120e 0x21c05e80df1142 0x24042cd846b0502) (w 0x4003805d005e 0x188c57740198016 0x1d842f48b1b1466 0x88c11686d3120e))) (q (q (w 0x106c0de8c4d078e 0x2c036802f1202 0x20dc0188001000e 0xbc46088ad1272) (w 0x1c045c28aa48037 0x137435587fd019e 0x106c33b83750cea 0x2c2a4806d0b36)) (q (w 0x1ec40d5401f800e 0x7c1fa874d12ee 0x327c2a4881705c6 0xa2c46c890b120e) (w 0x1c00a802f1202 0x3a00ac0010016 0x2af427f8447013a 0x4c49a805b0866))))) (q (q (q (q (w 0x5444585e91636 0x11ac41b80170756 0x230400d801d0006 0xe0008009005e) (w 0x241c44580130a81 0xbc1d9811b074a 0x77401780290016 0x2f458d400f8016)) (q (w 0x4448380cb0cb2 0x3c41b80a30eda 0x29448088c1115a 0x1c005802f0006) (w 0x64052400f8002 0x37246eb82f88023 0x1b4c43489770ec2 0x4245e486c10da2))) (q (q (w 0x1b410e88530027 0x106c2cd8011106e 0x294011800f003a 0x242c48088d90006) (w 0x24000802f1182 0x15e4001c0070016 0x3401088ee8013 0x2c00180090c8a)) (q (w 0x20ba006c001000e 0x352c47d839d0146 0x2c000800d0006 0x461ce8002801f) (w 0x8b419c8005007d 0x5600580070b1e 0x1ca00bc00d001e 0x1cbc3808ddb006e)))) (q (q (q (w 0x1a9434f89b50d56 0x33c06a8437087a 0x166c036876d0d6a 0x14004806b0836) (w 0x191403e800f0672 0x5c1ce8831021e 0x2c00680031a96 0x14c4264005800e)) (q (w 0x229c1ce882f043a 0x2c002800d0006 0x3744021400f8002 0x25cc073881b0196) (w 0x122405580fd0a56 0x264411883301c2 0x44001800900d6 0x1c006800f000a))) (q (q (w 0x1b402040118016 0x1ac244843b0836 0x15242c780030012 0x2c0068011001e) (w 0x4c427400f800e 0x162420d806d043a 0xe7400e88310c96 0x234403e88fb1152)) (q (w 0x352c0068005001e 0x2403580990c8a 0x400580070006 0x22ec00a88b8800b) (w 0x1445b80031a96 0x382005c0010012 0xe74005889d0176 0x1445c88bb116e))))))) (q (w 0x1c0018d4b0012 0x670002 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h36 h41 h44 h58 h59 h64 h78 h81 h92 h110 h111 h112 h120 h123 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2755182 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3897,(R u1 Z3 1),(R u1 Z3 1)⟩,Z901,(R (R Z1657 u92 92) u128 128),(R u120 Z2892 120)⟩,⟨⟨(R u78 Z284 78),Z4028,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1060 85),(R u37 Z1906 37),(R Z3206 u128 128)⟩,⟨⟨Z515,Z4145,Z515,Z515⟩,Z1235,(R u112 Z2250 112),Z3509⟩,⟨(R u78 Z654 78),(R Z1521 u14 14),(R Z2642 u123 123),Z3713⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3923,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z934 u81 81),Z1729,(R u121 Z2934 121)⟩,⟨⟨(R Z352 u69 69),Z4052,(R Z352 u69 69),(R Z352 u69 69)⟩,(R u85 Z1107 85),(R u37 Z1969 37),Z3322⟩,⟨Z539,Z1305,(R u37 Z2291 37),Z3560⟩,⟨Z731,(R u78 Z1543 78),Z2675,Z3756⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3965,(R u1 Z104 1),(R u1 Z104 1)⟩,Z969,Z1782,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z441 65),Z4076,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1154,(R u120 Z2053 120),Z3413⟩,⟨Z559,(R (R Z1364 u28 28) u59 59),(R (R u112 (R (R Z2485 u110 110) u111 111) 112) u128 128),Z3604⟩,⟨Z794,(R Z1579 u63 63),(R u101 (R u85 Z2745 85) 101),Z3791⟩⟩,⟨⟨⟨Z155,Z3995,Z155,Z155⟩,(R Z1015 u28 28),(R u37 Z1874 37),(R u121 Z3138 121)⟩,⟨⟨Z488,Z4114,Z488,Z488⟩,Z1196,(R Z2165 u110 110),Z3460⟩,⟨Z600,Z1470,Z2589,Z3656⟩,⟨(R u112 (R u78 Z818 78) 112),(R u127 Z1599 127),Z2806,Z3859⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3902,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z908,(R u37 (R u1 Z1672 1) 37),(R (R u120 Z2906 120) u128 128)⟩,⟨⟨(R u78 Z291 78),Z4035,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1911 37),(R (R u127 (R (R Z3258 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R u57 Z1248 57),(R u112 Z2256 112),Z3515⟩,⟨(R u78 Z703 78),Z1527,Z2647,Z3721⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3927,(R u65 Z65 65),(R u65 Z65 65)⟩,Z943,Z1757,(R u121 Z2942 121)⟩,⟨⟨Z400,Z4058,Z400,Z400⟩,(R u85 Z1111 85),(R u37 Z1973 37),Z3327⟩,⟨Z544,(R (R Z1314 u28 28) u58 58),(R (R Z2325 u110 110) u111 111),Z3569⟩,⟨Z745,Z1548,Z2682,Z3769⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3970,(R u65 Z118 65),(R u65 Z118 65)⟩,Z980,Z1809,(R (R Z3099 u123 123) u128 128)⟩,⟨⟨Z455,Z4083,Z455,Z455⟩,(R u85 Z1166 85),(R u121 Z2100 121),Z3424⟩,⟨Z564,Z1384,(R u57 Z2490 57),Z3613⟩,⟨(R u78 Z806 78),Z1584,Z2771,Z3816⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4006,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1031,(R u37 Z1879 37),Z3158⟩,⟨⟨(R u78 Z496 78),Z4119,(R u78 Z496 78),(R u78 Z496 78)⟩,Z1214,(R Z2169 u110 110),Z3489⟩,⟨(R Z614 u92 92),(R u85 Z1487 85),Z2593,Z3663⟩,⟨(R u112 Z822 112),(R u64 Z1610 64),(R u127 (R u120 Z2837 120) 127),Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3907,(R u65 Z25 65),(R u65 Z25 65)⟩,Z924,(R u101 (R u65 Z1703 65) 101),(R (R u120 Z2911 120) u128 128)⟩,⟨⟨Z309,Z4040,Z309,Z309⟩,(R u21 Z1080 21),(R u101 Z1937 101),(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨⟨Z524,Z4159,Z524,Z524⟩,(R u121 Z1268 121),Z2265,Z3522⟩,⟨(R (R u78 Z719 78) u110 110),Z1533,(R u36 Z2655 36),Z3742⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3933,(R u65 Z70 65),(R u65 Z70 65)⟩,Z954,(R Z1761 u100 100),(R u121 Z2973 121)⟩,⟨⟨(R u1 Z408 1),Z4065,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1130 21),(R Z2009 u111 111),Z3341⟩,⟨Z548,(R Z1337 u92 92),(R Z2354 u14 14),Z3577⟩,⟨Z771,Z1558,(R u120 Z2691 120),Z3776⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3975,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z988 u81 81),(R Z1815 u100 100),(R (R (R Z3103 u92 92) u123 123) u128 128)⟩,⟨⟨Z469,Z4089,Z469,Z469⟩,(R u85 Z1170 85),Z2112,Z3433⟩,⟨Z576,(R (R Z1392 u92 92) u123 123),Z2541,Z3618⟩,⟨(R u112 Z810 112),(R u127 Z1588 127),(R u120 Z2791 120),Z3823⟩⟩,⟨⟨⟨Z175,Z4018,Z175,Z175⟩,(R Z1039 u92 92),(R u101 Z1889 101),Z3168⟩,⟨⟨Z500,Z4126,Z500,Z500⟩,Z1219,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3496⟩,⟨Z618,Z1500,(R Z2616 u59 59),Z3670⟩,⟨(R u21 (R u1 Z847 1) 21),(R u64 Z1621 64),(R u127 (R u120 Z2841 120) 127),Z3870⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3916,(R u1 Z37 1),(R u1 Z37 1)⟩,Z928,(R u36 Z1724 36),(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59)⟩,⟨⟨Z332,Z4047,Z332,Z332⟩,(R u85 Z1103 85),Z1958,Z3317⟩,⟨Z530,Z1288,(R u37 Z2278 37),Z3543⟩,⟨(R (R u78 Z723 78) u110 110),Z1539,Z2662,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3938,(R u1 Z91 1),(R u1 Z91 1)⟩,Z960,(R u36 Z1771 36),(R u121 Z2977 121)⟩,⟨⟨(R u1 Z420 1),Z4071,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u21 Z1141 21),(R (R Z2035 u48 48) u56 56),Z3401⟩,⟨Z555,Z1341,(R u112 Z2479 112),Z3596⟩,⟨Z777,Z1570,(R u37 (R u21 Z2719 21) 37),Z3784⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3983,(R u36 Z148 36),(R u36 Z148 36)⟩,Z1001,(R (R u36 Z1842 36) u44 44),(R u57 Z3124 57)⟩,⟨⟨Z479,Z4097,Z479,Z479⟩,Z1187,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3445⟩,⟨(R (R Z591 u28 28) u44 44),(R u21 Z1456 21),(R Z2563 u58 58),Z3651⟩,⟨(R u78 Z814 78),(R u127 Z1595 127),(R u120 Z2795 120),Z3835⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4023,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u21 Z1046 21),(R u101 Z1895 101),Z3178⟩,⟨⟨Z505,Z4131,Z505,Z505⟩,(R u120 Z1224 120),(R (R Z2219 u111 111) u123 123),Z3503⟩,⟨(R u78 Z645 78),Z1511,Z2626,Z3696⟩,⟨Z896,(R Z1653 u92 92),(R u120 Z2886 120),Z3875⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3898,(R u1 Z5 1),(R u1 Z5 1)⟩,Z903,(R (R Z1658 u92 92) u128 128),(R u120 Z2895 120)⟩,⟨⟨(R u78 Z287 78),Z4031,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1062 85),(R u37 Z1907 37),(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z516,Z4146,Z516,Z516⟩,(R u57 Z1239 57),Z2252,Z3510⟩,⟨(R Z670 u69 69),(R Z1524 u14 14),(R Z2644 u123 123),Z3715⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3924,(R u1 Z45 1),(R u1 Z45 1)⟩,Z936,Z1732,(R u121 Z2939 121)⟩,⟨⟨Z375,Z4054,Z375,Z375⟩,(R u85 Z1108 85),(R u37 Z1970 37),Z3323⟩,⟨Z541,(R (R Z1310 u28 28) u58 58),(R Z2299 u41 41),Z3563⟩,⟨Z734,Z1544,Z2677,Z3757⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3966,(R u65 Z115 65),(R u65 Z115 65)⟩,Z970,Z1785,(R u121 Z2982 121)⟩,⟨⟨(R u65 Z443 65),Z4077,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1156 85),(R u120 (R u112 Z2057 112) 120),Z3415⟩,⟨Z560,(R (R Z1365 u28 28) u59 59),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3608⟩,⟨(R (R Z801 u14 14) u48 48),Z1580,(R u101 (R u85 Z2746 85) 101),Z3792⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3997,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1018,(R u37 Z1875 37),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,Z1199,(R Z2166 u110 110),Z3467⟩,⟨Z604,(R u85 Z1475 85),Z2590,Z3658⟩,⟨(R u112 (R u78 Z819 78) 112),Z1600,Z2825,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3903,(R u65 Z19 65),(R u65 Z19 65)⟩,Z920,(R u37 (R u1 Z1678 1) 37),(R (R u120 Z2907 120) u128 128)⟩,⟨⟨(R u78 Z293 78),Z4036,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1076,(R u37 Z1913 37),(R (R u127 (R Z3259 u123 123) 127) u128 128)⟩,⟨⟨Z520,Z4156,Z520,Z520⟩,(R u57 Z1251 57),Z2259,Z3517⟩,⟨(R u78 Z705 78),(R u78 Z1529 78),Z2649,Z3722⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3929,(R u65 Z67 65),(R u65 Z67 65)⟩,Z944,Z1758,(R u121 Z2943 121)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R u85 Z1112 85),(R u101 Z1985 101),Z3328⟩,⟨Z545,Z1331,Z2335,Z3570⟩,⟨Z751,Z1553,(R u120 Z2684 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3971,(R u65 Z126 65),(R u65 Z126 65)⟩,Z982,Z1811,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨Z459,Z4084,Z459,Z459⟩,(R u85 Z1167 85),(R u121 Z2102 121),Z3427⟩,⟨Z565,(R (R Z1389 u92 92) u123 123),Z2511,Z3614⟩,⟨(R u112 (R u78 Z807 78) 112),Z1585,(R Z2776 u56 56),Z3817⟩⟩,⟨⟨⟨(R u36 Z160 36),Z4011,(R u36 Z160 36),(R u36 Z160 36)⟩,(R Z1036 u92 92),(R u37 Z1882 37),(R u64 Z3161 64)⟩,⟨⟨(R u78 Z497 78),Z4121,(R u78 Z497 78),(R u78 Z497 78)⟩,(R u120 Z1215 120),Z2170,Z3491⟩,⟨(R Z615 u92 92),(R u85 Z1488 85),Z2594,Z3665⟩,⟨(R u112 Z823 112),Z1614,(R u120 Z2838 120),Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3908,(R u65 Z27 65),(R u65 Z27 65)⟩,Z925,(R u101 (R u65 Z1704 65) 101),(R u57 Z2923 57)⟩,⟨⟨Z320,Z4042,Z320,Z320⟩,(R u21 Z1081 21),(R u101 Z1938 101),(R u64 Z3277 64)⟩,⟨⟨Z525,Z4165,Z525,Z525⟩,(R u121 Z1271 121),(R u112 Z2268 112),Z3524⟩,⟨(R (R u78 Z720 78) u110 110),(R u78 Z1536 78),Z2656,Z3745⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3934,(R u65 Z71 65),(R u65 Z71 65)⟩,Z956,(R Z1762 u100 100),(R u121 Z2974 121)⟩,⟨⟨(R u1 Z411 1),Z4066,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u21 Z1131 21),Z2011,Z3372⟩,⟨Z550,(R Z1338 u92 92),Z2395,Z3578⟩,⟨(R Z772 u111 111),Z1559,(R Z2697 u100 100),Z3780⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3978,(R u65 Z130 65),(R u65 Z130 65)⟩,Z989,(R u36 Z1822 36),Z3105⟩,⟨⟨Z473,Z4090,Z473,Z473⟩,(R u85 Z1171 85),Z2117,Z3436⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1393 u123 123),Z2551,Z3619⟩,⟨Z811,(R u127 Z1589 127),(R u120 Z2792 120),Z3825⟩⟩,⟨⟨⟨Z178,Z4019,Z178,Z178⟩,(R Z1040 u92 92),(R u101 Z1890 101),(R u64 Z3172 64)⟩,⟨⟨Z501,Z4127,Z501,Z501⟩,Z1220,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3498⟩,⟨(R (R Z640 u5 5) u14 14),Z1501,(R Z2618 u59 59),Z3689⟩,⟨(R u21 (R u1 Z849 1) 21),(R u64 Z1626 64),(R u120 Z2842 120),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3919,(R u1 Z39 1),(R u1 Z39 1)⟩,Z929,(R u36 Z1726 36),(R u121 Z2931 121)⟩,⟨⟨Z334,Z4048,Z334,Z334⟩,(R u85 Z1104 85),(R u37 Z1959 37),Z3318⟩,⟨Z531,Z1293,(R u37 Z2284 37),Z3546⟩,⟨Z724,(R u78 Z1540 78),(R u36 Z2663 36),Z3752⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3961,(R u1 Z92 1),(R u1 Z92 1)⟩,Z962,(R u36 Z1773 36),(R u121 Z2978 121)⟩,⟨⟨(R Z429 u41 41),Z4072,(R Z429 u41 41),(R Z429 u41 41)⟩,(R u21 Z1142 21),(R u120 (R u112 Z2045 112) 120),Z3403⟩,⟨Z556,Z1355,(R (R u112 (R (R Z2482 u110 110) u111 111) 112) u128 128),Z3598⟩,⟨Z782,(R Z1576 u63 63),(R u37 (R u21 Z2720 21) 37),Z3786⟩⟩,⟨⟨⟨Z149,Z3985,Z149,Z149⟩,(R Z1011 u28 28),(R (R u36 Z1843 36) u44 44),(R Z3129 u63 63)⟩,⟨⟨(R Z480 u14 14),Z4098,(R Z480 u14 14),(R Z480 u14 14)⟩,Z1188,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3446⟩,⟨Z592,(R u21 Z1461 21),(R Z2565 u58 58),Z3652⟩,⟨(R u78 Z815 78),Z1596,Z2797,Z3841⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4024,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1050 21),(R u101 Z1896 101),(R Z3183 u58 58)⟩,⟨⟨Z509,Z4141,Z509,Z509⟩,(R u120 Z1226 120),(R Z2220 u123 123),Z3505⟩,⟨(R u78 Z647 78),Z1513,Z2630,Z3707⟩,⟨Z897,(R (R Z1654 u92 92) u128 128),(R u120 Z2888 120),Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3900,(R u1 Z7 1),(R u1 Z7 1)⟩,Z904,Z1659,(R u120 Z2897 120)⟩,⟨⟨(R u78 Z288 78),Z4032,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1064 85),(R u37 Z1908 37),(R (R Z3208 u110 110) u128 128)⟩,⟨⟨Z517,Z4148,Z517,Z517⟩,(R u57 Z1242 57),Z2253,Z3512⟩,⟨(R u78 Z700 78),(R Z1525 u14 14),(R Z2645 u123 123),Z3716⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3925,(R u65 Z63 65),(R u65 Z63 65)⟩,Z941,Z1737,(R u121 Z2940 121)⟩,⟨⟨Z376,Z4055,Z376,Z376⟩,(R u85 Z1109 85),(R u37 Z1971 37),Z3325⟩,⟨Z542,(R (R Z1311 u28 28) u58 58),(R u101 Z2320 101),Z3564⟩,⟨Z740,(R u78 Z1545 78),(R u120 Z2678 120),Z3763⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3967,(R u65 Z116 65),(R u65 Z116 65)⟩,Z971,Z1791,Z3052⟩,⟨⟨(R u65 Z447 65),Z4081,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1157 85),(R u121 Z2093 121),Z3417⟩,⟨Z561,(R (R Z1366 u28 28) u59 59),(R (R u112 (R Z2487 u110 110) 112) u128 128),Z3610⟩,⟨(R (R Z803 u14 14) u48 48),Z1582,Z2753,Z3810⟩⟩,⟨⟨⟨(R u36 Z157 36),Z4001,(R u36 Z157 36),(R u36 Z157 36)⟩,Z1019,(R u37 Z1876 37),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R u78 Z491 78),Z4117,(R u78 Z491 78),(R u78 Z491 78)⟩,(R Z1205 u56 56),Z2167,Z3475⟩,⟨(R Z612 u92 92),(R u85 Z1481 85),Z2591,Z3660⟩,⟨Z820,Z1606,(R (R Z2827 u56 56) u63 63),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3904,(R u65 Z21 65),(R u65 Z21 65)⟩,Z922,(R u101 (R u65 Z1692 65) 101),(R (R u120 Z2909 120) u128 128)⟩,⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u21 Z1077 21),(R u101 Z1932 101),(R (R u127 (R (R Z3260 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z521,Z4157,Z521,Z521⟩,Z1256,(R u112 Z2261 112),Z3519⟩,⟨(R u78 Z714 78),Z1530,(R u36 Z2650 36),Z3724⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3930,(R u65 Z68 65),(R u65 Z68 65)⟩,Z945,(R Z1759 u100 100),(R u121 Z2944 121)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,Z1128,(R u101 Z1996 101),Z3331⟩,⟨Z546,(R Z1335 u92 92),Z2346,Z3572⟩,⟨Z762,Z1554,(R u120 Z2686 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3973,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z983 u81 81),(R Z1813 u100 100),(R (R (R Z3101 u92 92) u123 123) u128 128)⟩,⟨⟨Z462,Z4087,Z462,Z462⟩,(R u85 Z1168 85),(R u121 Z2106 121),Z3428⟩,⟨Z566,(R (R Z1390 u92 92) u123 123),(R u121 Z2516 121),Z3615⟩,⟨Z808,(R u127 Z1586 127),(R Z2777 u56 56),Z3820⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4013,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1037 u92 92),(R u37 Z1885 37),(R u64 Z3162 64)⟩,⟨⟨(R u78 Z498 78),Z4122,(R u78 Z498 78),(R u78 Z498 78)⟩,(R u120 Z1217 120),Z2188,Z3493⟩,⟨(R Z616 u92 92),(R u85 Z1493 85),Z2610,Z3666⟩,⟨(R u21 (R u1 Z836 1) 21),(R u64 Z1616 64),(R u120 Z2839 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3911,(R u65 Z32 65),(R u65 Z32 65)⟩,Z926,Z1712,(R u57 Z2925 57)⟩,⟨⟨(R Z323 u5 5),Z4043,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u21 Z1083 21),(R u101 Z1941 101),(R u64 (R (R (R Z3285 u48 48) u56 56) u63 63) 64)⟩,⟨Z528,(R u121 Z1274 121),(R Z2273 u100 100),Z3525⟩,⟨(R (R u78 Z721 78) u110 110),Z1537,(R u36 Z2657 36),Z3746⟩⟩,⟨⟨⟨Z87,Z3935,Z87,Z87⟩,Z957,Z1765,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z414 1),Z4068,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u21 Z1133 21),(R u36 Z2018 36),Z3390⟩,⟨Z551,Z1339,Z2400,Z3579⟩,⟨(R Z773 u111 111),Z1561,(R u37 (R u21 Z2710 21) 37),Z3782⟩⟩,⟨⟨⟨Z141,Z3979,Z141,Z141⟩,Z992,(R (R u36 Z1839 36) u44 44),(R u57 Z3111 57)⟩,⟨⟨Z474,Z4092,Z474,Z474⟩,Z1180,Z2135,Z3437⟩,⟨(R (R Z589 u28 28) u44 44),(R u21 Z1449 21),Z2560,Z3620⟩,⟨(R u112 Z812 112),Z1591,(R u120 Z2793 120),Z3830⟩⟩,⟨⟨⟨Z181,Z4020,Z181,Z181⟩,(R Z1041 u92 92),(R u101 Z1891 101),(R u64 Z3173 64)⟩,⟨⟨(R u78 Z502 78),Z4128,(R u78 Z502 78),(R u78 Z502 78)⟩,(R u120 Z1221 120),Z2205,Z3500⟩,⟨(R (R Z642 u5 5) u14 14),Z1504,(R Z2619 u59 59),Z3690⟩,⟨Z883,(R Z1627 u28 28),(R u127 Z2849 127),Z3872⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3920,(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z930 u81 81),(R u36 Z1727 36),(R u121 Z2932 121)⟩,⟨⟨(R Z347 u69 69),Z4050,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u85 Z1105 85),(R u37 Z1960 37),Z3319⟩,⟨Z532,Z1294,(R u37 Z2285 37),Z3553⟩,⟨Z725,Z1541,(R u36 Z2667 36),Z3754⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3963,(R u1 Z102 1),(R u1 Z102 1)⟩,Z967,(R u36 Z1774 36),(R u121 Z2979 121)⟩,⟨⟨(R u65 Z434 65),Z4073,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u21 Z1143 21),(R u120 (R u112 Z2051 112) 120),Z3408⟩,⟨Z557,Z1358,(R u112 (R (R Z2483 u110 110) u111 111) 112),Z3601⟩,⟨Z783,(R Z1577 u63 63),(R u101 (R u85 Z2736 85) 101),Z3787⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3987,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1013 u28 28),(R (R u36 Z1844 36) u44 44),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨(R Z481 u14 14),Z4099,(R Z481 u14 14),(R Z481 u14 14)⟩,Z1193,(R (R Z2143 u44 44) u58 58),Z3447⟩,⟨Z595,(R u21 Z1462 21),(R Z2567 u58 58),Z3653⟩,⟨(R u112 (R u78 Z816 78) 112),(R u127 Z1597 127),Z2798,Z3854⟩⟩,⟨⟨⟨(R Z191 u100 100),Z4026,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1057 21),(R u101 Z1898 101),Z3193⟩,⟨⟨Z512,Z4142,Z512,Z512⟩,(R u120 Z1227 120),(R (R Z2221 u111 111) u123 123),Z3506⟩,⟨(R u78 Z648 78),Z1515,Z2639,Z3708⟩,⟨Z898,(R (R Z1655 u92 92) u128 128),(R u120 Z2889 120),Z3892⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3901,(R u1 Z9 1),(R u1 Z9 1)⟩,Z906,(R u37 (R u1 Z1666 1) 37),(R u120 Z2898 120)⟩,⟨⟨(R u78 Z290 78),Z4034,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1066 85),(R u37 Z1910 37),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨Z518,Z4151,Z518,Z518⟩,(R u57 Z1245 57),(R u112 Z2255 112),Z3514⟩,⟨(R u78 Z702 78),(R Z1526 u14 14),(R Z2646 u123 123),Z3718⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3926,(R u65 Z64 65),(R u65 Z64 65)⟩,Z942,Z1755,(R u121 Z2941 121)⟩,⟨⟨Z378,Z4057,Z378,Z378⟩,(R u85 Z1110 85),(R u37 Z1972 37),Z3326⟩,⟨Z543,(R (R Z1312 u28 28) u58 58),(R u101 Z2322 101),Z3568⟩,⟨Z743,(R u78 Z1546 78),(R u120 Z2680 120),Z3765⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3968,(R u65 Z117 65),(R u65 Z117 65)⟩,Z972,Z1808,(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59)⟩,⟨⟨(R u65 Z450 65),Z4082,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1159 85),(R u121 Z2096 121),Z3418⟩,⟨Z563,(R Z1367 u59 59),Z2488,Z3612⟩,⟨(R u78 Z804 78),(R u127 Z1583 127),Z2770,Z3813⟩⟩,⟨⟨⟨Z158,Z4003,Z158,Z158⟩,Z1025,(R u37 Z1878 37),(R u121 Z3150 121)⟩,⟨⟨Z495,Z4118,Z495,Z495⟩,Z1213,(R Z2168 u110 110),Z3488⟩,⟨Z613,(R u85 Z1482 85),Z2592,Z3661⟩,⟨(R u112 Z821 112),Z1609,(R (R Z2830 u56 56) u63 63),Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3905,(R u65 Z23 65),(R u65 Z23 65)⟩,Z923,(R u101 (R u65 Z1698 65) 101),(R (R u120 Z2910 120) u128 128)⟩,⟨⟨Z300,Z4039,Z300,Z300⟩,(R u21 Z1078 21),(R u101 Z1934 101),(R (R u127 (R (R Z3262 u111 111) u123 123) 127) u128 128)⟩,⟨⟨Z522,Z4158,Z522,Z522⟩,(R u121 Z1265 121),(R u112 Z2262 112),Z3521⟩,⟨(R u78 Z718 78),(R u78 Z1532 78),Z2651,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3932,(R u65 Z69 65),(R u65 Z69 65)⟩,Z946,(R Z1760 u100 100),(R (R u121 Z2945 121) u123 123)⟩,⟨⟨Z405,Z4063,Z405,Z405⟩,Z1129,(R u101 Z2000 101),Z3339⟩,⟨Z547,(R Z1336 u92 92),(R (R Z2353 u14 14) u48 48),Z3574⟩,⟨Z767,Z1556,Z2688,Z3775⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3974,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z985 u81 81),(R Z1814 u100 100),(R (R Z3102 u92 92) u123 123)⟩,⟨⟨Z463,Z4088,Z463,Z463⟩,(R u85 Z1169 85),(R u121 Z2109 121),Z3432⟩,⟨Z567,(R (R Z1391 u92 92) u123 123),(R Z2537 u81 81),Z3616⟩,⟨Z809,Z1587,(R u120 Z2790 120),Z3821⟩⟩,⟨⟨⟨Z172,Z4017,Z172,Z172⟩,Z1038,(R u37 (R Z1888 u5 5) 37),Z3166⟩,⟨⟨Z499,Z4125,Z499,Z499⟩,(R u120 Z1218 120),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3495⟩,⟨(R Z617 u92 92),Z1496,(R Z2615 u59 59),Z3668⟩,⟨(R u21 (R u1 Z842 1) 21),Z1620,(R u127 (R u120 Z2840 120) 127),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3915,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z927,(R u36 Z1723 36),(R u57 Z2927 57)⟩,⟨⟨Z331,Z4044,Z331,Z331⟩,(R u21 Z1085 21),(R Z1957 u110 110),(R u64 (R (R (R Z3288 u48 48) u56 56) u63 63) 64)⟩,⟨Z529,(R u121 Z1277 121),Z2276,Z3539⟩,⟨(R (R u78 Z722 78) u110 110),(R u78 Z1538 78),(R u36 Z2661 36),Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3937,(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,(R u36 Z1770 36),(R u121 Z2976 121)⟩,⟨⟨(R u1 Z417 1),Z4069,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1140 21),(R u36 Z2024 36),Z3399⟩,⟨Z554,(R Z1340 u92 92),(R (R Z2406 u48 48) u63 63),Z3589⟩,⟨(R Z775 u111 111),Z1565,(R u37 (R u21 Z2716 21) 37),Z3783⟩⟩,⟨⟨⟨Z146,Z3981,Z146,Z146⟩,Z993,(R (R u36 Z1840 36) u44 44),(R u57 Z3112 57)⟩,⟨⟨Z475,Z4093,Z475,Z475⟩,Z1182,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3439⟩,⟨(R (R Z590 u28 28) u44 44),(R u21 Z1452 21),(R Z2562 u58 58),Z3641⟩,⟨(R u112 Z813 112),(R u127 Z1592 127),(R u120 Z2794 120),Z3833⟩⟩,⟨⟨⟨Z184,Z4021,Z184,Z184⟩,(R u21 Z1044 21),(R u101 Z1894 101),(R u64 Z3174 64)⟩,⟨⟨(R u78 Z504 78),Z4130,(R u78 Z504 78),(R u78 Z504 78)⟩,(R u120 Z1223 120),(R (R Z2217 u111 111) u123 123),Z3501⟩,⟨(R (R Z643 u5 5) u14 14),Z1507,(R Z2620 u59 59),Z3694⟩,⟨Z894,Z1635,(R u127 Z2850 127),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3922,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z932 u81 81),(R u36 Z1728 36),(R u121 Z2933 121)⟩,⟨⟨(R Z349 u69 69),Z4051,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u85 Z1106 85),(R u37 Z1961 37),Z3321⟩,⟨Z533,Z1296,(R u37 Z2290 37),Z3559⟩,⟨Z727,(R u78 Z1542 78),(R u120 Z2674 120),Z3755⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3964,(R u1 Z103 1),(R u1 Z103 1)⟩,Z968,(R u36 Z1775 36),(R u121 Z2980 121)⟩,⟨⟨(R u65 Z437 65),Z4074,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u21 Z1144 21),(R u112 Z2052 112),Z3412⟩,⟨Z558,(R (R Z1363 u28 28) u59 59),(R (R u112 (R (R Z2484 u110 110) u111 111) 112) u128 128),Z3602⟩,⟨Z785,(R Z1578 u63 63),(R u101 (R u85 Z2742 85) 101),Z3789⟩⟩,⟨⟨⟨(R u36 Z151 36),Z3990,(R u36 Z151 36),(R u36 Z151 36)⟩,(R Z1014 u28 28),(R u37 Z1873 37),(R u121 Z3137 121)⟩,⟨⟨(R u78 Z486 78),Z4100,(R u78 Z486 78),(R u78 Z486 78)⟩,Z1194,(R Z2164 u110 110),Z3449⟩,⟨Z596,(R u21 Z1464 21),Z2588,Z3654⟩,⟨(R u78 Z817 78),(R u127 Z1598 127),Z2804,Z3858⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4027,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z513,Z4143,Z513,Z513⟩,(R u120 Z1228 120),(R (R Z2222 u111 111) u123 123),Z3508⟩,⟨(R u78 Z651 78),Z1518,(R Z2641 u123 123),Z3712⟩,⟨Z899,(R Z1656 u128 128),(R u120 Z2891 120),Z3895⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
