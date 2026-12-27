import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s2693899 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105562780467216) (lf 57349) (lf 57349)) (lf 62126769446959) (lf 1531274456545656852) (lf 2039929)) (node (node (lf 113811198828687) (lf 138552827412566) (lf 113811198828687) (lf 113811198828687)) (lf 8254890043) (lf 139103322218715) (lf 3195139)) (node (lf 120407194820755) (lf 1613893) (lf 130307766132933) (lf 3178801)) (node (lf 26940786647049) (lf 14832738501) (lf 132507057627309) (lf 3440993))) (node (node (node (lf 10000343173) (lf 138549069316126) (lf 10000343173) (lf 10000343173)) (lf 106114751783057) (lf 135804653068439) (lf 8389615675)) (node (lf 12013707411) (lf 68723839311925) (lf 6510338079) (lf 3326217)) (node (lf 10551960982613777399830) (lf 56630687883271) (lf 13208364209366475784230) (lf 3375425)) (node (lf 8560118009301034123400) (lf 100949364644900102929432590) (lf 132507192058031) (lf 3424615))) (node (node (node (lf 10134560903) (lf 131953475846196) (lf 10134560903) (lf 10134560903)) (lf 3557187603) (lf 16711950553) (lf 141304224768237)) (node (lf 5704687637) (lf 864795044787683500) (lf 1004422578034032798) (lf 3490073)) (node (lf 29139809902597) (lf 15638077639) (lf 132506789404841) (lf 3162443)) (node (lf 7315365933) (lf 62128917192721) (lf 141303419363565) (lf 3482023))) (node (node (node (lf 11342520455) (lf 126456722931776) (lf 11342520455) (lf 11342520455)) (lf 103916265447573) (lf 6510321755) (lf 210014103650366)) (node (lf 118208171532435) (lf 1441187619047702576) (lf 9445746397715736690848) (lf 3309863)) (node (lf 56628003282983) (lf 1695949) (lf 68727060930661) (lf 3473749)) (node (lf 4228243495) (lf 6107603027) (lf 1666398938913718322) (lf 3391869)))) (node (node (node (node (lf 1106053) (lf 125353990062096) (lf 1106053) (lf 1106053)) (lf 62125695672361) (lf 990910679573217428) (lf 3080313)) (node (node (lf 10035389090457605750792) (lf 136354475212896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 12819341499) (lf 139103322218701) (lf 3293443)) (node (lf 119859250946194) (lf 1459221259950268420) (lf 1062977070778040484) (lf 3391797)) (node (lf 1333091880732491784) (lf 15906480269) (lf 1135039063399170220) (lf 3539297))) (node (node (node (lf 13221601413) (lf 116559507521576) (lf 13221601413) (lf 13221601413)) (lf 132503030833321) (lf 9076770979996205891734) (lf 16980598971)) (node (lf 7748434236364146507923) (lf 4094074925) (lf 6376054863) (lf 3326221)) (node (lf 8191075032088930599054) (lf 15503843527) (lf 9076870068535266394310) (lf 3506497)) (node (lf 483375) (lf 14027448463) (lf 131957436235950) (lf 3178861))) (node (node (node (lf 11208417415) (lf 1736788) (lf 11208417415) (lf 11208417415)) (lf 12550824083) (lf 6241869907) (lf 141304224522429)) (node (lf 117110136283283) (lf 4362592315) (lf 193520556818524) (lf 3440925)) (node (lf 55528894275589) (lf 15637979273) (lf 136905372803301) (lf 3293515)) (node (lf 11879686285) (lf 16174948559) (lf 9445818464107210014928) (lf 3424627))) (node (node (node (lf 1140957189) (lf 117661971955796) (lf 1140957189) (lf 1140957189)) (lf 846777897163571348) (lf 53332555767885) (lf 141304224686305)) (node (lf 117658348609670) (lf 175926223028272) (lf 194620404039779) (lf 3424553)) (node (lf 1324114368627269638) (lf 1679437) (lf 68727060930605) (lf 3408215)) (node (lf 91277957943850287122137102) (lf 12470404365078758055954) (lf 2023603) (lf 3506557)))) (node (node (node (node (lf 1089541) (lf 92369580261406) (lf 1089541) (lf 1089541)) (lf 62126769446953) (lf 1761367) (lf 1153058410315186392)) (node (node (lf 7674638256168252833928) (lf 136354743648356) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35738222026805) (lf 53332690034775) (lf 3416479)) (node (lf 1279072873453092876) (lf 15369674949) (lf 1892455) (lf 3522869)) (node (lf 97318121808009) (lf 6376005711) (lf 62129856897103) (lf 3375461))) (node (node (node (lf 1105927) (lf 131952670539816) (lf 1105927) (lf 1105927)) (lf 106114751733905) (lf 14564384981) (lf 68727732019293)) (node (lf 5704425491) (lf 95509714830349899919687724) (lf 123710025195735) (lf 3227927)) (node (lf 123705863954577) (lf 15503777927) (lf 9076870068535266164902) (lf 3195205)) (node (lf 1532079) (lf 16040845519) (lf 62129856946257) (lf 3211631))) (node (node (node (lf 1122313) (lf 1884262) (lf 1122313) (lf 1122313)) (lf 33538661720085) (lf 14967087323) (lf 1153060609606779068)) (node (lf 1237015) (lf 4228341791) (lf 141302345490653) (lf 3178789)) (node (lf 99517145063557) (lf 1044949476048404616) (lf 136904835899561) (lf 3211601)) (node (lf 15906218149) (lf 16174948557) (lf 9445818464106941382832) (lf 3424633))) (node (node (node (lf 112161729912964) (lf 131955623329876) (lf 112161729912964) (lf 112161729912964)) (lf 106115288703145) (lf 6510321741) (lf 141303956250817)) (node (lf 18790662164) (lf 106115288670369) (lf 59930162520133) (lf 3162411)) (node (lf 127005338427527) (lf 5436448781) (lf 13429734148748914294828) (lf 3539287)) (node (lf 12819226791) (lf 14698602707) (lf 1859795) (lf 3408255)))) (node (node (node (node (lf 4630585349) (lf 125354929586206) (lf 4630585349) (lf 4630585349)) (lf 91882494582086001678942224) (lf 1540282755446358038) (lf 1153058409375531192)) (node (node (lf 3422740499) (lf 138555109113976) (lf 3422740499) (lf 3422740499)) (lf 68723570860085) (lf 6510338135) (lf 3383707)) (node (lf 1279072875734794252) (lf 125908377182341) (lf 1612349146651181126) (lf 3277119)) (node (lf 6789194545579406164104) (lf 5302181903) (lf 7449927759) (lf 3506533))) (node (node (node (lf 1543626759) (lf 116560312827956) (lf 1543626759) (lf 1543626759)) (lf 7084346957107568115856) (lf 16711885015) (lf 1711436586065559612)) (node (lf 434197) (lf 106115557138605) (lf 123710025097375) (lf 3375385)) (node (lf 123156108132496) (lf 1035945575865442438) (lf 15638257893) (lf 3211591)) (node (lf 4094042157) (lf 62128917192783) (lf 1657386792662171728) (lf 3375473))) (node (node (node (lf 2751537157) (lf 116561118134336) (lf 2751537157) (lf 2751537157)) (lf 1387137825643986964) (lf 9224371956933029675162) (lf 7449862207)) (node (lf 5838725143) (lf 106115691307167) (lf 9445746397716005191888) (lf 3326245)) (node (lf 810742502202318980) (lf 647245) (lf 16175145129) (lf 3162451)) (node (lf 1433647) (lf 15101206673) (lf 1007667) (lf 3539321))) (node (node (node (lf 96217938927759) (lf 125358687682646) (lf 96217938927759) (lf 96217938927759)) (lf 105565532881064) (lf 8389369941) (lf 1157563658807279808)) (node (lf 1269787) (lf 9445602264933595545760) (lf 1603340847750594628) (lf 3309867)) (node (lf 1384489) (lf 7315628109) (lf 132507057823949) (lf 3318163)) (node (lf 1450033) (lf 1531274456545771588) (lf 16712130791) (lf 3539327))))) (node (node (node (node (node (lf 155653) (lf 116557896908816) (lf 155653) (lf 155653)) (lf 62125695688721) (lf 121510330785989) (lf 3080313)) (node (node (lf 26939175837705) (lf 125359358771296) (lf 26939175837705) (lf 26939175837705)) (lf 4228341811) (lf 139103053766869) (lf 3227907)) (node (lf 120409073901723) (lf 55531042086981) (lf 130307766132901) (lf 3211569)) (node (lf 1333091880732508196) (lf 15906480325) (lf 139104127590605) (lf 3473761))) (node (node (node (lf 11074084997) (lf 98967321215016) (lf 11074084997) (lf 11074084997)) (lf 132504104607919) (lf 9076798002144061571270) (lf 1007707)) (node (lf 14161191059) (lf 4362575917) (lf 6376087639) (lf 3178765)) (node (lf 10551960982613777399822) (lf 1468220762757849094) (lf 128108608413863) (lf 3408193)) (node (lf 8560118009301034107016) (lf 14027448519) (lf 132507191861423) (lf 3457383))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (lf 1378133375302656018) (lf 1117015867454570708) (lf 141304224768221)) (node (lf 3556941829) (lf 1135012671898730668) (lf 1843297) (lf 3522841)) (node (lf 55528894308389) (lf 14027382921) (lf 16712016103) (lf 3195211)) (node (lf 90673421238059478307602444) (lf 12396644407632502292496) (lf 141303419347153) (lf 3539313))) (node (node (node (lf 11342520453) (lf 131954281152576) (lf 11342520453) (lf 11342520453)) (lf 101716973625493) (lf 68725718605909) (lf 141304224751857)) (node (lf 118208171532423) (lf 1441187619047702576) (lf 9445746396616225063072) (lf 3326247)) (node (lf 56627600613383) (lf 1794253) (lf 62129722662989) (lf 3490133)) (node (lf 7449468967) (lf 5704933395) (lf 2056439) (lf 3416479)))) (node (node (node (node (lf 1204357) (lf 126453501706256) (lf 1204357) (lf 1204357)) (lf 35737416605713) (lf 972894631594852500) (lf 3080313)) (node (node (lf 7674566190327676371080) (lf 138553498501216) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12685107355) (lf 139103053717709) (lf 3318163)) (node (lf 6241345557) (lf 14295867589) (lf 1044961022799544484) (lf 3424565)) (node (lf 101716168335525) (lf 8707854109071898083468) (lf 1135037413527748780) (lf 3162467))) (node (node (node (lf 11074183301) (lf 123156577386536) (lf 11074183301) (lf 11074183301)) (lf 106114751766673) (lf 9076798002144061472918) (lf 16846119099)) (node (lf 1220629) (lf 68723570810925) (lf 6376054815) (lf 3326223)) (node (lf 8191210140627843104910) (lf 13893165191) (lf 9076870068535266394278) (lf 3522881)) (node (lf 163831125229612) (lf 14966972615) (lf 131957436039342) (lf 3244397))) (node (node (node (lf 13355901063) (lf 1753174) (lf 13355901063) (lf 13355901063)) (lf 102266662445202) (lf 8255152219) (lf 139104127525053)) (node (lf 117110136283269) (lf 35738356146207) (lf 1585320401457348688) (lf 3522845)) (node (lf 10773348923201055662084) (lf 14564335753) (lf 16175145189) (lf 3342667)) (node (lf 15906250925) (lf 14027448465) (lf 9445818464107210014896) (lf 3252619))) (node (node (node (lf 5167521805) (lf 123159530176596) (lf 5167521805) (lf 5167521805)) (lf 828761849185206420) (lf 68725987057749) (lf 141304224686273)) (node (lf 1543675913) (lf 175926223011888) (lf 15504023779) (lf 3457321)) (node (lf 96218610196615) (lf 5436448837) (lf 62129722466349) (lf 3424599)) (node (lf 11879702695) (lf 14430150867) (lf 2056419) (lf 3539325)))) (node (node (node (node (lf 872488965) (lf 1294366) (lf 872488965) (lf 872488965)) (lf 62125695639569) (lf 52232641470535) (lf 1153058410315186360)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 4362575931) (lf 6510338139) (lf 3449251)) (node (lf 1279072875734843412) (lf 14295801989) (lf 61029808365639) (lf 3440955)) (node (lf 128104984289445) (lf 7449747535) (lf 62129856897071) (lf 3391845))) (node (node (node (lf 1543577607) (lf 136350717116456) (lf 1543577607) (lf 1543577607)) (lf 132504104607913) (lf 136903762043093) (lf 68726792364093)) (node (lf 3556941843) (lf 106115557187765) (lf 123710025195679) (lf 3277079)) (node (lf 123708011454623) (lf 127008023109831) (lf 9076870067985174806694) (lf 3227973)) (node (lf 12483674284) (lf 14966972559) (lf 62129856946225) (lf 3244399))) (node (node (node (lf 1140924423) (lf 1966192) (lf 1140924423) (lf 1140924423)) (lf 11363464594523139899412) (lf 16846135515) (lf 1139548160517701820)) (node (lf 2080563219) (lf 4228243487) (lf 123710025212065) (lf 3195173)) (node (lf 125906229469349) (lf 1044953874094915720) (lf 15638241449) (lf 3244369)) (node (lf 12684992653) (lf 14027432081) (lf 9445818463007429755056) (lf 3449251))) (node (node (node (lf 9961593105863934074886) (lf 136353669906516) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 136902151184565) (lf 8389402717) (lf 141303956119745)) (node (lf 153933104447496) (lf 141300197695649) (lf 59930162520101) (lf 3195179)) (node (lf 95668787273862) (lf 6241755205) (lf 13429788193594314162220) (lf 3277149)) (node (lf 16040452263) (lf 14430134419) (lf 1859763) (lf 3441023)))) (node (node (node (node (lf 2483200005) (lf 126454441230366) (lf 2483200005) (lf 2483200005)) (lf 91882494649641645491191824) (lf 1540278906820018198) (lf 2056315)) (node (lf 5570224147) (lf 8389107771) (lf 53332690001951) (lf 3211529)) (node (lf 1302559) (lf 1026937276964839556) (lf 1612349146651181094) (lf 3309887)) (node (lf 8560118009301034123428) (lf 7449862223) (lf 7449927727) (lf 3539301))) (node (node (node (lf 2617434119) (lf 123157382692916) (lf 2617434119) (lf 2617434119)) (lf 8855301943827497320592) (lf 15101272277) (lf 14020088513050138345532)) (node (lf 696341) (lf 139101174472885) (lf 122610245099679) (lf 3408153)) (node (lf 1351717) (lf 14027382981) (lf 128108608659625) (lf 3227975)) (node (lf 7315267629) (lf 53331750412305) (lf 1657386792662171696) (lf 3408241))) (node (node (node (lf 2751602697) (lf 117660629778496) (lf 2751602697) (lf 2751602697)) (lf 1387141674136010772) (lf 1810525) (lf 210014909087838)) (node (lf 5838659591) (lf 105015844126878) (lf 8302034753247350751392) (lf 3211559)) (node (lf 1026915284316102788) (lf 745549) (lf 16712016041) (lf 3375445)) (node (lf 3288719399) (lf 16174948497) (lf 811091) (lf 3187075))) (node (node (node (lf 113810124972175) (lf 126458199326806) (lf 113810124972175) (lf 113810124972175)) (lf 136351858458792) (lf 8389369933) (lf 1157561459784024256)) (node (lf 2080595987) (lf 9445602264933595480224) (lf 1603340847750594596) (lf 3326251)) (node (lf 26940786663461) (lf 14027432133) (lf 132507057823917) (lf 3342687)) (node (lf 35737416622121) (lf 1531274456545771540) (lf 16712130775) (lf 92368640737296))))) (node (node (node (node (node (lf 155655) (lf 117657408552976) (lf 155655) (lf 155655)) (lf 35737416605737) (lf 121510330671253) (lf 3080313)) (node (node (lf 44531361882121) (lf 126458870415456) (lf 44531361882121) (lf 44531361882121)) (lf 4228341787) (lf 123709890928845) (lf 3252619)) (node (lf 102265185853586) (lf 55531042021381) (lf 130307497435301) (lf 3309875)) (node (lf 1333088032240467976) (lf 13758931085) (lf 139104127590573) (lf 3490145))) (node (node (node (lf 13221568645) (lf 1376296) (lf 13221568645) (lf 13221568645)) (lf 132503030849681) (lf 8191327264458147414166) (lf 1007675)) (node (lf 10403111059) (lf 68723839311917) (lf 52232909938719) (lf 3195149)) (node (lf 10551960982613777367054) (lf 1468229558850871302) (lf 127008828350631) (lf 3440961)) (node (lf 385069) (lf 14966989007) (lf 131407143362735) (lf 3506535))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (lf 12550840499) (lf 1794139) (lf 141304224768189)) (node (lf 5704687637) (lf 1564735) (lf 53332690051153) (lf 3277083)) (node (lf 55528088969221) (lf 14564335813) (lf 136904835915945) (lf 3244363)) (node (lf 11879686309) (lf 12396716465226540220432) (lf 141303419347121) (lf 3359091))) (node (node (node (lf 11342585993) (lf 136352327729216) (lf 11342585993) (lf 11342585993)) (lf 103915996881045) (lf 6241869909) (lf 141304224751841)) (node (lf 86871553228934) (lf 175926223028284) (lf 1859683) (lf 3375401)) (node (lf 1324083581899038726) (lf 1794255) (lf 62129722662957) (lf 3539285)) (node (lf 7449600047) (lf 6107619411) (lf 2023651) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 131951059927056) (lf 1204359) (lf 1204359)) (lf 62126769446957) (lf 990909030104334484) (lf 3080313)) (node (node (lf 7674638247921714299016) (lf 126459138850916) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 9224227824150620029082) (lf 1135030266232520908) (lf 3326211)) (node (lf 6241624085) (lf 15369609413) (lf 1062975421309026468) (lf 3473717)) (node (lf 101716168335497) (lf 1695823) (lf 1957999) (lf 3309923))) (node (node (node (lf 13221666949) (lf 125355600674856) (lf 13221666949) (lf 13221666949)) (lf 132504104607917) (lf 9076798001593970114710) (lf 138555311210682)) (node (lf 172051) (lf 8389107765) (lf 6375989279) (lf 3457297)) (node (lf 8191210140627843072142) (lf 15503909063) (lf 8781695141208057757862) (lf 3547567)) (node (lf 1433773) (lf 16040714439) (lf 131407076245678) (lf 3309933))) (node (node (node (lf 13356032135) (lf 1835104) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 6376087635) (lf 1153060609606910172)) (node (lf 98966046916740) (lf 4362592303) (lf 193520556818512) (lf 3359007)) (node (lf 99517413531813) (lf 1044953874766020804) (lf 132506789388457) (lf 3359055)) (node (lf 12684992677) (lf 132506252353743) (lf 8892402629997261095088) (lf 3375481))) (node (node (node (lf 3020005381) (lf 125358553464916) (lf 3020005381) (lf 3020005381)) (lf 846776247694688404) (lf 6510321749) (lf 141304224555201)) (node (lf 153933104447496) (lf 106115557171361) (lf 15436906723) (lf 3506473)) (node (lf 127005338443943) (lf 6241787981) (lf 68726792429645) (lf 3473751)) (node (lf 12819243183) (lf 14698586323) (lf 2056403) (lf 3359103)))) (node (node (node (node (lf 1409359877) (lf 105563719991326) (lf 1409359877) (lf 1409359877)) (lf 62126769446929) (lf 52232641372183) (lf 1153058410315055288)) (node (node (lf 1543675923) (lf 136354877866086) (lf 1543675923) (lf 1543675923)) (lf 68723839311931) (lf 53332690034719) (lf 3514795)) (node (lf 1279072875734843404) (lf 15369543813) (lf 56631493189671) (lf 3326269)) (node (lf 101716168319113) (lf 6375989319) (lf 7584211023) (lf 3424613))) (node (node (node (lf 2617319431) (lf 1474612) (lf 2617319431) (lf 2617319431)) (lf 132503030800529) (lf 15101272279) (lf 1711436586065690716)) (node (lf 46732801122323) (lf 139101174472891) (lf 123710025162959) (lf 3293463)) (node (lf 123708011454609) (lf 127007486173319) (lf 132506789404901) (lf 3293509)) (node (lf 1417261) (lf 8781650092566125265038) (lf 62129856716849) (lf 3285391))) (node (node (node (lf 2751537159) (lf 2031736) (lf 2751537159) (lf 2751537159)) (lf 1387141674136125476) (lf 16846151899) (lf 1153060608667254972)) (node (lf 5838659603) (lf 11732417495893935505438) (lf 123709890961569) (lf 3227941)) (node (lf 125905424130181) (lf 1044953874766020744) (lf 16712081641) (lf 3293521)) (node (lf 15906349229) (lf 132506252353741) (lf 1007715) (lf 3473785))) (node (node (node (lf 87420906365063) (lf 138552693194836) (lf 87420906365063) (lf 87420906365063)) (lf 136901614280873) (lf 68725718556749) (lf 141303419248833)) (node (lf 18790662152) (lf 7121298999747529801888) (lf 55531981545509) (lf 3244331)) (node (lf 126455515512999) (lf 7315497029) (lf 13429788191944442740780) (lf 3342685)) (node (lf 16040583343) (lf 1744981) (lf 1728691) (lf 3473791)))) (node (node (node (node (lf 4630683653) (lf 131951999451166) (lf 4630683653) (lf 4630683653)) (lf 106114751783081) (lf 1540282755446259734) (lf 1024123)) (node (lf 10134659219) (lf 35738221977645) (lf 6510338127) (lf 3227913)) (node (lf 34636696870935) (lf 1630279) (lf 1612345298024710182) (lf 3326271)) (node (lf 8560081976655523119240) (lf 6375989263) (lf 13503521126143398363182) (lf 3359079))) (node (node (node (lf 4764917767) (lf 125356405981236) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 136904298930389) (lf 14020088513050138345532)) (node (lf 3556941829) (lf 139101174472877) (lf 122609976598687) (lf 3424537)) (node (lf 29140078370853) (lf 15637995717) (lf 136905372803303) (lf 3293511)) (node (lf 4094009381) (lf 62127843434513) (lf 1657386792661942320) (lf 3441009))) (node (node (node (lf 9740061023700435124228) (lf 123158187999296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716973740181) (lf 53332555817045) (lf 210014909087806)) (node (lf 47830836371475) (lf 1581121) (lf 9445746397716005191840) (lf 3227943)) (node (lf 1368103) (lf 745551) (lf 9150666052579048063144) (lf 3391829)) (node (lf 4228259887) (lf 1728595) (lf 811059) (lf 3219847))) (node (node (node (lf 96217938911367) (lf 131955757547606) (lf 96217938911367) (lf 96217938911367)) (lf 136352328261800) (lf 105181121531399715726983244) (lf 3162371)) (node (lf 3959676955) (lf 9445602264933327044768) (lf 1603336999258325028) (lf 3440941)) (node (lf 22542605918217) (lf 14832771277) (lf 139104396091597) (lf 3375457)) (node (lf 62125695688745) (lf 1531270608053633044) (lf 16577781975) (lf 98965710602256))))) (node (node (node (node (node (lf 141838207991812) (lf 123154966773776) (lf 141838207991812) (lf 141838207991812)) (lf 26941055115281) (lf 990910679573217476) (lf 3080313)) (node (node (lf 44533509398537) (lf 131956428636256) (lf 44533509398537) (lf 44533509398537)) (lf 94905178124558541550665754) (lf 139103322218709) (lf 3260675)) (node (lf 119857371898002) (lf 1459212463857246212) (lf 1062977070778040516) (lf 3375413)) (node (lf 1333091880732508168) (lf 15906611405) (lf 1080994217999302828) (lf 3514795))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 9076798002144061571222) (lf 16980599003)) (node (lf 12013723795) (lf 8389140541) (lf 6376087583) (lf 3293453)) (node (lf 88521357615255) (lf 14430101703) (lf 131407143297191) (lf 3473729)) (node (lf 483373) (lf 16040730831) (lf 131957436235982) (lf 3539303))) (node (node (node (lf 10134610055) (lf 1572928) (lf 10134610055) (lf 10134610055)) (lf 12148170899) (lf 6376104027) (lf 141304224653533)) (node (lf 46732801122309) (lf 35738356244511) (lf 1585320401457348688) (lf 3391773)) (node (lf 55528894341157) (lf 14564237449) (lf 15638257833) (lf 3260747)) (node (lf 12685025453) (lf 15101206735) (lf 141303419314353) (lf 3391859))) (node (node (node (lf 756683911430455428) (lf 138551351017536) (lf 756683911430455428) (lf 756683911430455428)) (lf 846777897163571364) (lf 8389369947) (lf 141304224751809)) (node (lf 117658348609682) (lf 1441187619047702576) (lf 6913040483) (lf 3408169)) (node (lf 1324114368224616454) (lf 14631420108) (lf 68727060930637) (lf 3359063)) (node (lf 7449468943) (lf 5839151123) (lf 2023635) (lf 3473789)))) (node (node (node (node (lf 9798992004) (lf 136349106503696) (lf 9798992004) (lf 9798992004)) (lf 35737416572945) (lf 990910679573102740) (lf 141303956185273)) (node (node (lf 7674638256168252850312) (lf 131956697071716) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1548349) (lf 1826911) (lf 3350935)) (node (lf 1279055281267048460) (lf 13758931077) (lf 1062977070777794724) (lf 3506485)) (node (lf 101716705222821) (lf 5436465223) (lf 7584211047) (lf 3342691))) (node (node (node (lf 13221798021) (lf 126455112319016) (lf 13221798021) (lf 13221798021)) (lf 132503030833297) (lf 123709622509781) (lf 2072701)) (node (lf 3556941843) (lf 8389107757) (lf 105784551419033653416149022) (lf 3162391)) (node (lf 106113677910161) (lf 14430036103) (lf 9076843046387410583718) (lf 3178821)) (node (lf 1532077) (lf 13893165199) (lf 1974385) (lf 3342701))) (node (node (node (lf 7305658333200028598407) (lf 1867876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834789) (lf 6376087579) (lf 1153060609606910140)) (node (lf 116558232961156) (lf 4362592287) (lf 193520556802128) (lf 3522847)) (node (lf 125905692598437) (lf 972891882010476680) (lf 16712016101) (lf 3178833)) (node (lf 11611185293) (lf 15101206733) (lf 9445818464107209818288) (lf 3408249))) (node (node (node (lf 9887797121270329483268) (lf 126458065109076) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 846777897163456660) (lf 68725987057741) (lf 141303956250849)) (node (lf 153933104447496) (lf 141300197728417) (lf 1876069) (lf 3522857)) (node (lf 127004935774343) (lf 7315529805) (lf 68726792429613) (lf 3490135)) (node (lf 16040468655) (lf 14295916691) (lf 2056371) (lf 3383707)))) (node (node (node (node (lf 2483101701) (lf 116558836432926) (lf 2483101701) (lf 2483101701)) (lf 91880723694654925561987088) (lf 1540282755446358086) (lf 1121531562716496056)) (node (node (lf 1812127763) (lf 138553901154406) (lf 1812127763) (lf 1812127763)) (lf 4094124085) (lf 53332690001999) (lf 3547567)) (node (lf 10478164998019837231116) (lf 125908377247941) (lf 61029808136231) (lf 3211583)) (node (lf 101716705222793) (lf 7449731143) (lf 7584210991) (lf 3457381))) (node (node (node (lf 4764803079) (lf 105565196386356) (lf 4764803079) (lf 4764803079)) (lf 132504104607889) (lf 136904298930391) (lf 1711436586065690684)) (node (lf 172037) (lf 139100906021045) (lf 123710025162911) (lf 3326231)) (node (lf 105563922088080) (lf 127008023044231) (lf 136904835916005) (lf 3342661)) (node (lf 3288703013) (lf 1712209) (lf 62129722499121) (lf 3342703))) (node (node (node (lf 1140924421) (lf 2064508) (lf 1140924421) (lf 1140924421)) (lf 1387141674136125460) (lf 14967070875) (lf 8255299679)) (node (lf 2080563207) (lf 106115691405471) (lf 141302345474209) (lf 3309861)) (node (lf 125906229436549) (lf 1044953874766004360) (lf 136905372803241) (lf 3342673)) (node (lf 15906218125) (lf 16175079633) (lf 1007699) (lf 3506553))) (node (node (node (lf 113809185431687) (lf 123159664394326) (lf 113809185431687) (lf 113809185431687)) (lf 136902151184553) (lf 6241820749) (lf 1157563659344281792)) (node (lf 18790645768) (lf 9445602264933595545776) (lf 59930162274341) (lf 3260715)) (node (lf 126455515504774) (lf 5167947789) (lf 139104396091621) (lf 3211615)) (node (lf 8781505959783715618958) (lf 51132995510293) (lf 1126035161941164210) (lf 3506559)))) (node (node (node (node (lf 4630814725) (lf 136350046027806) (lf 4630814725) (lf 4630814725)) (lf 132503030849705) (lf 135804653068487) (lf 8389615707)) (node (lf 10403094675) (lf 4362575925) (lf 53332689936415) (lf 3293449)) (node (lf 52231030431767) (lf 56630687948871) (lf 1612349146650951718) (lf 3350935)) (node (lf 8560118005452542083208) (lf 7449731087) (lf 132507192058063) (lf 3408231))) (node (node (node (lf 4765048839) (lf 126455917625396) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 16711885013) (lf 1711436585126035516)) (node (lf 5704425477) (lf 139100905971885) (lf 1008928926708908190) (lf 3473689)) (node (lf 55528357437477) (lf 13356277897) (lf 16175145191) (lf 3342663)) (node (lf 7315234853) (lf 62128917192781) (lf 1657386792527724592) (lf 3457393))) (node (node (node (lf 9731907719) (lf 125357211287616) (lf 9731907719) (lf 9731907719)) (lf 103916265447589) (lf 68725987057755) (lf 210014908956734)) (node (lf 10256777031044682629126) (lf 35738356260913) (lf 9445746397716005126304) (lf 3260711)) (node (lf 25841275035655) (lf 181425459019852) (lf 1941613) (lf 3424597)) (node (lf 7449485359) (lf 5839167571) (lf 679987) (lf 3375485))) (node (node (node (lf 113810124955783) (lf 136353804124246) (lf 113810124955783) (lf 113810124955783)) (lf 4228358203) (lf 123709890978005) (lf 3187075)) (node (lf 10404369013426501148690) (lf 9445602263833815416992) (lf 1603340847750348836) (lf 3522863)) (node (lf 26940786663433) (lf 15906513101) (lf 139104396091565) (lf 3408225)) (node (lf 35737416622097) (lf 12544200348022960848916) (lf 136356019618006) (lf 1179664))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x226e18f8497082d 0x227635e87d30f01 0x106244fc61d0cbd 0x175c1fc48a187be) (w 0x175c32f48a38c6a 0x229e3f18792914b 0x1d9c20e48a98f76 0x3d4455c6b90d32)) (q (w 0x22be24d841c915b 0x1d9a458c0c104ad 0x1f8c3f048b38fde 0x18d445bc77f116b) (w 0x15b423788b98992 0x22f62c7865c9177 0xd9c03880770119 0x22fe45986b880ef))) (q (q (w 0x12cc1b348c18832 0x1062462c4b91187 0x17b420448c78bbe 0xf7c1fd48c98c9a) (w 0x23363f787ec9197 0x179c21548cf8fbe 0x12d41938425884a 0x234605d80ec8857)) (q (w 0x32c469c3130815 0x235e45a87ba91ab 0x95a46cc5b90c6a 0x177c14f88db8172) (w 0x22be06c88ae91bb 0x198236fc7b50dbd 0x217246fc6990fda 0x219a470c6670cca)))) (q (q (q (w 0x2386470888b0ce6 0x6ca471c5e30c99 0x146216bc2d705b2 0x1f8c36342d989ce) (w 0x1fb43f787cc8d8f 0x1f4430448e58c0e 0x1e063c088e78d26 0x23a63b387ef0eb5)) (q (w 0x46438587d30d91 0x1f8c391425384a6 0x23b63ee874291d7 0x23be3f687ef0ef9) (w 0x1f142f048f1899a 0x1fb432f47c58d32 0x1c2a479c7210d32 0x1df426648f58fa6))) (q (q (w 0x1e8c3e0876c91ef 0x23e62ad86188edb 0x1fb432d48fb90aa 0x23ec41248fd8d32) (w 0x23fe3f1875c91f7 0x15dc28349018efe 0x154c28349038622 0x237e46f877c920b)) (q (w 0x1ca43c2c7870f09 0x24264758708920f 0x196a485c32d0851 0x1f4c3af490d8c3a) (w 0x4641ff86c9121f 0x1a5438782589223 0x175c32d49138ec6 0x133a48bc417122b))))) (q (q (q (q (w 0x24663ae86910efe 0x101a48dc7e30efd 0x1f3c304491d8616 0xff43ae891f8d22) (w 0x1c8c175492187be 0x249619784249247 0x1c82493c27511f1 0x239c39249298fde)) (q (w 0xba2495c2e911cf 0x24b63f686990e42 0x96a497c7ef0fbd 0x24c6170872511ea) (w 0x9a2499c5550c31 0x89c0d949358bd2 0x247e48f8708926f 0x133249cc23305fd))) (q (q (w 0x157c329493b8efe 0x176432d493d88b6 0x25063f787b8927f 0x15dc32a49438f3a) (w 0x1a2e34586b4928b 0x1d2235ac5ef0c9d 0x6ac1af86f90ef2 0x25262fd8614928f)) (q (w 0x252e064824704d1 0x245a4a6c0c9001d 0x185a1cfc399073e 0xcbc00749178ab6) (w 0x254615d8650929f 0x1bee0d5868f0df5 0x254e38487e30f9d 0x6ca4aac5dd09f9)))) (q (q (q (w 0x1f2c35849578c52 0x25662c786608d63 0x256e1a9837b06a9 0x1c2235bc68f0d6d) (w 0x15f432a495d8fc6 0x1d8c3c3870e92bf 0x258e48983fc92c3 0x25963cb87c10ec1)) (q (w 0x10a24b3c4fd07fa 0x24a43f64969865e 0x25ae49686609253 0x10024b6c90905d5) (w 0x1e1c3b149199232 0x25c613a861292df 0x19524b9c2330345 0x1f4c3e849758abe))) (q (q (w 0x1f3a4bcc72512ef 0x1fbc3ce497b91fe 0x25fe311865e92fb 0x197a4c0c5770b91) (w 0x189c22c49838bb2 0x261e24484d8930b 0x6aa4c4c5df07f9 0x25043f646f98df2)) (q (w 0x19724c5c5bd1283 0xeb42d6498d9282 0x26461c185c8931f 0xeac228838106cd) (w 0x9624c9c4e109c6 0x1fb4384865f0bb2 0x1c8c4cac6990d22 0x14624cbc2e90e42)))))) (q (q (q (q (q (w 0x174a4ccc6990f3a 0x22f24cdc57f0452 0x8cc0d0492d925a 0x23d43f2499d8ab2) (w 0xab431c8257133f 0x18744d0c0b908e6 0x26963e987e49347 0x269e12d899f0c71)) (q (w 0x96a4a6c0cb1299 0x26a60a1821112da 0xd9a4d5c4730c71 0x8c13649ad870e) (w 0x122c1be82c306ae 0xd9c007830b081e 0x26be2fa83ed07de 0xd9c12384530bed))) (q (q (w 0x1024189830b001e 0x6c44a689af0816 0x9cc13a8173035a 0x26c630e8638935f) (w 0xd5a4d9c1f905d5 0x18da4dac3b700a2 0x115431649b78c3a 0x23ac3f049b98362)) (q (w 0x1b9a4ddc2e511d7 0x26fe38489bd8fc6 0x270637487d30e49 0x142a4e1c3830b11) (w 0xfb41b349c58622 0x272624c8416938f 0x185a4e5c6990ece 0x95a4d7c43f135e)))) (q (q (q (w 0x1f4c3b549cd8bbe 0x273e20b87f30ed7 0x1a0a4e8c2cf05d1 0x1c37a89d38f96) (w 0x142c0e8858893ab 0xafc0d949d78a0e 0x1ba63e986e893b3 0x1d124ecc2b713b1)) (q (w 0x274e1af800713a6 0x133c45bc8b70c71 0x27763e5874493b7 0x1d6a4efc5d509f5) (w 0x160c28349cb9396 0x278e0a184fc93c3 0x270a346c68f0d19 0x68c28581cb0b8a))) (q (q (w 0x171613a81530a12 0x1e4c1fc85db09f1 0x1dba347c6910eba 0x126426447938f0e) (w 0x27960a181829387 0x1d9c34c877d0991 0x27a630e863493cf 0x11b44f5c0c507f5)) (q (w 0x246e48d870893db 0xb924f7c14309fd 0x13224f8c4c9120e 0x246c12b49f39202) (w 0x213c2b088529237 0x27de4dd863893eb 0x242612b890905c9 0x172245bc8b70991))))) (q (q (q (q (w 0x18424fcc5d10396 0x27e42c549fb8866 0x23ac31b49f98b92 0x27fe15082eb13fb) (w 0x18da500c43f1091 0x11cc2644a038ad2 0x281e5008610940b 0x27fa361c6970d85)) (q (w 0x2792504c2110ac2 0xf042664a0b83f2 0x283e1568636941b 0x212a508c5f90c25) (w 0x243c3f24a13865a 0xc0431a8401142b 0x285e284850b0abe 0x1d8c31c85d707f5))) (q (q (w 0x1c3c34986950fca 0x1a0c00346958e16 0x1d7c1fd46838d0a 0x95c3f285df0d26) (w 0xfea342c6950c72 0x1d72349c3df1396 0x7ac17b470b937a 0x177c1fd475f83e2)) (q (w 0x162a4dec2590ec7 0x272e2e585d106fe 0x1a1250cc05b01e9 0x1eda50dc0c10542) (w 0x157c2e64a1d8df6 0x3440784a1f876e 0x288e1ba86349443 0x20d2512c2a705c9)))) (q (q (q (w 0x2ac2004a278182 0x1bbe34b86ee9453 0x1c420b6c16d0365 0x27540d546978d2e) (w 0x28ae05d80f693ab 0x95a516c55f0c69 0x30434ac5d90d2a 0x6aa50dca1b0542)) (q (w 0x28541fd46f58dea 0x175427c4a2f8c6a 0x1d163a2835e9463 0x18fa519c2b30365) (w 0x175c31c4a3591d6 0x1d743f083f9146f 0x1f043df4a398d22 0x16fc51dc7830f7f))) (q (q (w 0x14407b4a3d899e 0x1c243f186ba947f 0x290e10889e49483 0xfea522c98904b1) (w 0x1d763f1875d0176 0x962523c1cd04d1 0x19142fb4a498182 0x8f4136464584ce)) (q (w 0x3dc44e84ce9497 0x293e2c28508949b 0x1322528c29f1351 0x23fc35d4a5388da) (w 0x19fc33e800694ab 0x19fe23684008cfb 0x1a4a52bc46d07f5 0x1a4e05d846d063a))))))) (q (q (q (q (q (q (w 0x1afc375c7c10dd5 0xfec52a80f094b3 0x1a443f089b094ab 0x1f4c35e4a5b8e46) (w 0x297607887250d7b 0x2ac0784a5f85d2 0xcb4349884a94c3 0x298e06c88128d27)) (q (w 0x17e430886931401 0xb2450e4a658a46 0x196c32f81e50b3a 0x299e05c80f6943b) (w 0x2122534c43f0c21 0x12645094a6b8d26 0x190c48e83669427 0x271e4e385f70c4e))) (q (q (w 0x1dfc17585b50999 0x196c38486910e46 0x1fb44e485d711ba 0xd5a46ec29f0ece) (w 0x8f41db89c70616 0x1c1c3be8257099a 0xa7c05c88dd0d32 0xc74423883510a6)) (q (w 0x17e419683291096 0x284c33185250a46 0x17e430b818d0cce 0x17e430b82790a46) (w 0x29943338a6b0a46 0x26ba46eca6b087e 0x148c02685f90652 0x29ac46e89af8a4a)))) (q (q (q (w 0x271e21f861691bb 0x2122509c3190a15 0x18d2349c693135e 0x26be2b086910fc2) (w 0x2682532c4730c69 0x3da4d0c9c90bbe 0x7e450f4a6d817a 0x1f7c17584cd0c6e)) (q (w 0x283a50fc7210efa 0x1f7c18885070abe 0x149653585250a46 0xc743b3c7671341) (w 0x283a4d0c84b0c3a 0x1a643ef852513ea 0x215c30e85af1342 0x1d9a292c32d11ba))) (q (q (w 0x211c1508a1f0d32 0x126429288530ce2 0xcb442b861d1096 0x23742938523063a) (w 0x149e2ec86388a4b 0x1a4438487e104ae 0x1a4c29288348d23 0x29ac29185f914d2)) (q (w 0x149630e863a8a47 0x4a231dc6630ba1 0xab445b4693813e 0x1c2630e869988e6) (w 0x109a3b3c5610c69 0xaac31b47e187d6 0x23b43bb48dd8ad2 0x83c17548ed86be))))) (q (q (q (q (w 0x283e15c8a329343 0xb0e0d681b10585 0x250632d89410b75 0x136a50fc59703fa) (w 0xc042074a33896e 0x29be377818294d7 0x102a52eca5d05d5 0xa9c1754a7187d6)) (q (w 0x29d63f7879094e7 0x29de25582cf0cbd 0x29e615684790d09 0x96453dc5dd09f5) (w 0x1f4c388879514fb 0x1c463f587e50e5a 0x232c53fca150c71 0x2a0615680c508f2))) (q (q (w 0x14624c6c98d0b75 0x2a1620d8a838bb6 0xbf417c8221141d 0x2ec23c88ca950f) (w 0x193c28182669513 0x186430a85e30bd2 0x252621b89488a07 0x193c2f781c504cd)) (q (w 0x22fc0774a8b8396 0x11e453f83fa951b 0x196a547c61d14ff 0x11e41fd4a918b1e) (w 0x1fb653a87ec9527 0x1fca4c5c98b0cb5 0x10f430a4a758fa6 0x14dc275852e952b)))) (q (q (q (w 0x19cc4a44a978bf2 0x2a6e4d287949533 0x12d42114a9d8c6e 0xfc42588422953f) (w 0x2a8e1f984289543 0x18d2077c0d101dd 0x2a9e27c8aa58baa 0xfea554c0bb151d)) (q (w 0x1e92474c8a111d2 0x1dbe3b7851f0f0e 0x146c31b892f0f39 0x1cc23cec4e70ac2) (w 0x185a398c7510fba 0x56c133492f8a9e 0x16aa555c1af048a 0x166c4a34aad875a))) (q (q (w 0x250c28c4aaf8b32 0x150c30b4ab18b76 0x1ef255ac4411567 0x146c3d085bb0fa6) (w 0x163c3ce47bd8ac2 0x163c3de479d8c3a 0x22a42dd47bd89ce 0x2ae62c78518956f)) (q (w 0x105a55dc58f0b75 0x14623b7c58f0ede 0xf3c2714abd8baa 0x18f2560c489157f) (w 0x1f4c3ca4a15942a 0x18f454d84fa8f2b 0x13e231ec56f027e 0x157c327496592ca)))))) (q (q (q (q (q (w 0x29d653a87a09587 0x14324c5c61d1315 0x8b416b426584ca 0x1e8a562c2f905fe) (w 0xf3427047a38f82 0x2b2625b84e0958f 0x18da31ec2af0c79 0x1f043cb4acb8ac2)) (q (w 0x17e429b86168f2f 0xb5c0f582fc959b 0xb5a567c2b9141e 0x8ae17c82ff0456) (w 0xb5c110807903ed 0x8ac15c8a0f159e 0x8864d287d080f3 0x1f4630e86030c72))) (q (q (w 0x1f424d2c8b30f99 0x269420c4acf88f2 0x2b4e1ef8ad18c06 0x1f8256ac8e5113d) (w 0xc0427e47e1885e 0x84011826e95af 0x180c4bd83fa95b3 0x15dc327497b87be)) (q (w 0x2b76022852e95b7 0x99a4d2c9a50c05 0x17cc1354adf8be6 0x2b8e1bf84e295c3) (w 0x1092346c68d000d 0xb1417c4ae58962 0x139c28d4ae7851e 0x2bae3e6860295d3)))) (q (q (q (w 0x9aa576c33106a9 0x83c4064a47948e 0x15844fe480d8422 0x1cae396872a95df) (w 0x1472173c7f905ce 0xf7c5474af189ce 0x84c4044a8f8176 0x340734809911e)) (q (w 0xb5c17e40e781d2 0x29d433040e98266 0x1e863e987a095e7 0x6ca57ac4870811) (w 0x2a4a57bc2bd056a 0x13ac2944af9818a 0x23a61ef88e895f7 0x1b3a540c61d1501))) (q (q (w 0x110449946cf8e5a 0x2bfe30e8a7695fb 0x215a580c2cf1255 0x27743994b03854e) (w 0xbfa4eec30906be 0x1432582c2b9045a 0x227a583c64d0bd6 0x73c0ad4b098956)) (q (w 0x10d42154b0b804e 0x27ee2fd89fa8857 0x2ad257ec66f15f9 0xafc5454ab58bf2) (w 0x29e60628a789517 0xe7a115c12f0455 0x4bc03c439f8952 0x1a26344800680f3))))) (q (q (q (q (w 0x1a340c681000d 0x1bc40d540078d0e 0x1bc637981aa8d0f 0x70a0d5c6f70355) (w 0x1bfc0f441c38dfa 0x90e382824283d3 0xd7a143c713050d 0x1d0c1af46f38e82)) (q (w 0x1bf63a3835e8def 0xd7a37fc74906bd 0x1d341d0435f8e96 0xfa63ac83e88743) (w 0x13a2382c78f09d1 0x1e2c27447138f1a 0x1d063e385e089d3 0x1b322f0c7c90bc1))) (q (q (w 0x1fbc1d046cd8fde 0x1d063f187408743 0x1782356c7c10d59 0x1e1c36045e18fa6) (w 0x1b2e39686ca8d83 0x1aba0f4c72d03d1 0x1f6c34346af8fb6 0x1bce3ed86f28d0f)) (q (w 0x13a21f4c7db07d1 0x1f7435244e98fb6 0x1b4e3ee86d28d4b 0x1bc2340c7dd0d01) (w 0x1f7437b46f18fba 0x1a763e5869c8def 0x1b7236ac7cb0da9 0x1f2c39946dd8f96)))) (q (q (q (w 0x1cce3e5873a8e5b 0x6aa003c7b5000d 0x1ed437e41ab8f6a 0x1a7e3bc869e8dfb) (w 0x1cd2353c7790d4d 0x1de439e47358ef2 0x1cf63bc87548e77 0x1bfa344c7790d11)) (q (w 0x1c7c38e46ff8ef2 0x1aae38f86aa8e3b 0x1b8a36cc71f0db1 0x1c7c35046e38e3e) (w 0x1c5638f87148d43 0x1712354c71f0d51 0x2403b45c58aa2 0x1c7e0a18a7c80ef))) (q (q (w 0x9523a1c8e705d5 0x3a3a3c14312aa 0x102420783ef0626 0x8fc4ea4749890e) (w 0x95c0a0874b8482 0xc441ab474d84b6 0x1d1a3aac3d70a96 0x13ea3a3c95d114e)) (q (w 0xbac2ea8723114e 0x1d660a185611412 0xbac3bcc6910e45 0x1e1e062829f08f2) (w 0x1a5c3ca8a7b04a9 0x158431b87eb0fca 0x8a4160478b8286 0x195432685d30c52)))))))) (q (q (q (q (q (q (q (w 0x19423c6c54d0aee 0x17b43c7c58703aa 0x2324204840f0706 0x254c12b47b5890e) (w 0x91c13547c18c0a 0xb923e4c1530f8f 0x1d0a3e5c60712f2 0x15641aa47d3853e)) (q (w 0xdd44a347db87ae 0x1f7627d84fd0376 0x1f8e420858f107d 0x9aa3f7c2151255) (w 0x1e3c326415182a2 0x239e1e684d88f1f 0x254e386879709f5 0x50c3c582550baa))) (q (q (w 0x116c26449558ac2 0x2826180840c92f3 0x1d6610882a10eb1 0x1e2e3c585d912a9) (w 0x99a4aac58d0cb9 0x2aac1228a7d8056 0x51439783069557 0x2c3627d84f90de6)) (q (w 0x187c235846f0772 0x2b2c31f85bf0baa 0x1c9c45388b50f7e 0x8442b082eb0e46) (w 0x22d455284fa961f 0xf844e94aa5914e 0x2ec48c4b1187c6 0xefc51e491988da)))) (q (q (q (w 0x9fc4a34b138ac6 0xba41f0813f03c2 0xfec0c4818705d6 0x1af447f86eb0e4a) (w 0x2c5607b86bb0d7e 0x2c4258bc1d10b0d 0xe1c58b4b1980aa 0x17a4327865104ce)) (q (w 0x262412b4b1b8bc6 0x255a58ec95d11fe 0x255e32a86510396 0x2752342c6950d09) (w 0x56a34ac16102c6 0x99c134802b03a2 0x2c7e32a86510bde 0x2aae1228aab04d1))) (q (q (w 0x2c2c0c480510121 0x14ca590c1790276 0x124c4bf4b23865a 0xee41df835e92ff) (w 0x2c9e2b1835e964b 0x16e2594c6230cb5 0x17b42144b2b8ac6 0x2c942498b28965b)) (q (w 0x189437d4b298b6a 0x25fc2da8b250cba 0x2cc605b80f6965f 0x24f6267893d0b7d) (w 0x2c8a24ac4950991 0x5740bd84fb09ca 0x1332591c58d0b66 0xbaa599c5bd0cb2))))) (q (q (q (q (w 0x3840544b358422 0x1f0c5994b3787e6 0x1c3594b398f12 0x2cee01d86b381be) (w 0x3d40c380bf0162 0x2cf637786c301ee 0xfec58cc0591631 0x2cfe23680bb01ee)) (q (w 0x1f643e788ff0d86 0x1efc59983bf0772 0x18343eb87850faa 0x15d2599c84910aa) (w 0xd7a5a0c6ff0f5a 0x133c2668469093a 0x23bc2644b43964a 0x1174249897f168b))) (q (q (w 0x2d2606b868c968f 0x3d459e80bf0162 0x2cfa5a5c6c301ee 0x1d025a6c3b9077e) (w 0x16fc2de865709e2 0x26c1fe884f099a 0x2c40788099169a 0x2d2c02c80550d1a)) (q (w 0x23fc3c287bf1686 0x1f5c3ea8b470d86 0x215430687d90f9e 0x132204cc8491666) (w 0x195e22e860d8926 0x16fc599c45b12e9 0x117424a4b47899e 0x2c406980f09697)))) (q (q (q (w 0x233445283fa969b 0x13243bf877d11fe 0x13c627887c4969f 0x2d46055813b04d9) (w 0x19425a9c5650b75 0x195c5a14b558c52 0x2c4e2348b129687 0x2c94306c4610c19)) (q (w 0x2d66071800e96af 0x2d6e2f48247084e 0x9b459081c502b5 0xc4c264848f16b6) (w 0x5e4204840b08b6 0x1e143ec86ef07d6 0x1c2590c4310fae 0xc1c27f4b5b870a))) (q (q (w 0x2b405b8b3a96bb 0x1b0c07b80f5030e 0x17f42ae4b3b8dde 0x344197842906aa) (w 0x32c02880f1001e 0x2c8459d80ab0192 0xfac2d781790236 0x2c8621887d90d86)) (q (w 0x4fc203830109fd 0x132437d845b0aca 0x2c9425082d305a2 0x1e143e788a70c1a) (w 0x2c844098b5f8fae 0xfac42787ff0862 0x1ffa5b0c3c1076e 0x5141834b219642)))))) (q (q (q (q (q (w 0x213c5b1c4f909f6 0x198432f85b10baa 0x229c1df88130942 0x182c3e688cd0f9e) (w 0xee430687450e5a 0x182c3eb8785077e 0xfd43058b611642 0x2c8604c83b70782)) (q (w 0xcb45b0c4310845 0x123c1f5858f10a2 0x24f426685bd0bc6 0x1f5c3ea87850f7e) (w 0x2d9609787fe927b 0x16c45b3c5d516c5 0x2d7c39686610cbe 0x183425084310e8a))) (q (q (w 0x2c845b2884f1026 0x24f41e083b9077e 0x23343e788a707ea 0xfac3eb87850f9a) (w 0x44249ec0990c16 0xb3437d4b21815a 0x1bc087827f0562 0xbaa158c6a90e2a)) (q (w 0x69c0d282d50546 0x2b407880970562 0x2cec02c80550d1a 0x1c7436586c30e56) (w 0x217c2188b5e8563 0xfac3ec82b1059e 0x183459283bf0782 0xac630587d70f0a)))) (q (q (q (w 0x93415882e9108d 0x2d1c3ec872b0c5e 0x1f5c3c287d50f7e 0x16bc261867b0c16) (w 0x266425893d0132 0x2472158c32b069d 0x12ec1b347158916 0x26442a493d897a)) (q (w 0x2cee05686888133 0x133a5a3c4e71571 0x2c4c2368b3f0772 0x1cac1758846967f) (w 0xaec147860b0fb2 0xb5204cc8550132 0x2d1c4284b5f8c4a 0x2c625b4c31d065a))) (q (q (w 0x3dc1fd83b9077e 0x1b0c23680bb099e 0x23fc3eb87850fb2 0x133a58cc60b0f9e) (w 0x2db62368b6b877e 0x3d25b7c2d10cbd 0x21225b8c05501ae 0x6045ae4b199632)) (q (w 0x25f45b44b5d80b2 0x194c2f18b610f9a 0x133c22d83eb0abe 0x1f5c3c284cd091e) (w 0x4ec525828696c3 0x614055810d0216 0x17f45918b5d01ee 0x16e42c7865910a2))))) (q (q (q (q (w 0x1cb437d862516c2 0x213c238874506be 0x1b0c4bb820903fa 0x1f3c45387d90dde) (w 0x111c1fa87d50f7e 0x1e14266849d099e 0x2dc037410d8fae 0x196c2628113022a)) (q (w 0x2cbc312827f050a 0x16d459486a90df6 0x7f4109810d077e 0x23343ec86cb0412) (w 0x109a086c60b0f9a 0x211a08ac3eb0862 0x43442542878422 0xa1a086cb190132))) (q (q (w 0x26604c810d0576 0x2152086c0e31249 0x11ac4f440998132 0xa1e424885713ea) (w 0xa1a396c56109f1 0x182c3e788b50b5e 0x292e30e8aca924b 0x187c14086fb1649)) (q (w 0xa0631f8635099e 0x2c32492c0991249 0xefc53285d50c3e 0x29962b085bf0772) (w 0x133a586c4310811 0x215c23982810b6e 0x1e1445a81fd0412 0x26430587cf0fae)))) (q (q (q (w 0x25a607189688503 0x62427f8059060d 0x22d44538a649633 0x182c3ea87bf0f9e) (w 0x2c8e310863894cb 0x29944274b298536 0x24941fa828110ae 0x22d44f440998132)) (q (w 0x2152492c77f0503 0x15844f440998132 0x2cbe0708b5894cb 0x2d660ee81df0cb9) (w 0x2d760ee81df0cc1 0x19f24aac61b12a9 0x13dc07a81850076 0xfe402d80bf0162))) (q (q (w 0x1cf41f083c507f6 0x15cc3d487ad0de6 0x133c264836f0722 0x1f6437786c30376) (w 0x1f5c3c287cf11fe 0x16342e743e18c16 0x2dce05580f696c3 0x9ba5bac6f70ea1)) (q (w 0xec0c24b7784fa 0x1bbc361805501ea 0x1e1432b8b7496f3 0x16c5154b7b8fae) (w 0x1f643618b7b078a 0x2dd41e24b7b8722 0x133c5bd84c896fb 0x1a3c18187d70f0a))))))) (q (q (q (q (q (q (w 0x182c3e7809907c2 0x1bcc3d4857287c3 0x2dfe0dd836f16f7 0x2e062bf82d705f5) (w 0x196a5bdc1bb16f5 0x1f742ea84e70b3a 0x1ec410d81a7036e 0x1c020d3c6f70e06)) (q (w 0x86e10d87018d0e 0x173a3eec01d09fd 0xb5c2bf864f12aa 0x214c33582fb058a) (w 0x17f4196842292ab 0x2e160dd85729707 0x120c5c3c32706cd 0x10c438a8409084a))) (q (q (w 0x1cda5c4c84907d6 0x745c5c3070d1a 0x2ac0688b88971b 0x16c5c4c0f701ea) (w 0x13fc0c08b88971f 0x1b0c5be836b06de 0x182c3e788a70fb2 0x1f643618493171e)) (q (w 0x2641c8848f0c16 0x1e1426484cf07c2 0x25521f0c60b0fae 0x255615d881316ca) (w 0x215a5c4c59d0cb9 0xa6c4a343e187c2 0x1f5c3c284cf0722 0x1f344668b590926)))) (q (q (q (w 0x18d42b687d10372 0x182c3e788b50c3a 0x2e460dc863e971f 0x2122591c2951645) (w 0x1bc5904b93822a 0xf143a886a50d02 0x2a9a352c05900aa 0xf12553c56d06d6)) (q (w 0x2e3c1f047318e62 0x2c8609d8b7687c3 0x1f5c3c283e10991 0xf428e43e18c16) (w 0x77c0ed8ae8971f 0x16405f80f6972b 0x2e663cb87d4972f 0x2e6e273860909f6))) (q (q (w 0xfec20083031621 0x2e7e1cd8518973b 0xec5c74ba1872a 0x2e8e36187d8971f) (w 0xc1a5d2c60901ea 0xdbc5c24ba786d6 0x1cdc5d384ff1753 0x2eae341868d0f56)) (q (w 0x1f725d6c4e709f1 0x19ac42947dd828a 0x13fa5d7c857108e 0x1a0a5d8c37306f2) (w 0x19725d9c745015a 0xfac5864bb585aa 0x2ede04c8bae961b 0x2d8e5b183f709f1))))) (q (q (q (q (w 0xaec5b28b810ca9 0x215c42388531026 0x2e06250845b03f2 0x9b4359813b16f1) (w 0x2542af85ef0fba 0x3dc32a86510156 0x211c02d82bb01ea 0x116c2508b8110ae)) (q (w 0x1f3c45387d90d86 0x11840d34b818c16 0x194430d865b0726 0x116c42b88470576) (w 0x23345ae87cf114e 0x1e14266836d0f9a 0x19420d3c60b0fae 0xaec5dcc26d0bde))) (q (q (w 0x3dc0558857108e 0xfdc5d54bbb80b6 0x37a3eec7dd09fe 0x25fc357868705a2) (w 0x1f745d48b7f0f52 0x116c5dd813b16f2 0x3dc04a83bb040e 0x69c361805b01ea)) (q (w 0x2645c08b5d099a 0x1f3c45387d907c2 0x1f5c3c287cd119a 0x2dea0d3cbb70c16) (w 0x11c44a3420786f2 0xa3c17282c90777 0x60407b80ab16ee 0x7ec16e81790276)))) (q (q (q (w 0x1abe24e8447040a 0x1bdc16487b11711 0x13ec5cd85d5128e 0x23343e788a71762) (w 0x81c357860b0f9a 0xf8404c8447093a 0x182c3ec86c30e56 0x1abe0d3820503f6)) (q (w 0x2e143d8c6fb0f5d 0x2dee2ea865a8fbb 0x11844a3839316c6 0xb243ee86fb0e6e) (w 0x2ac5bb828f05ca 0x5e409d818101ee 0x229c3ec86c30e56 0x8140fd82dd0f9e))) (q (q (w 0x1f5c3c284cd06da 0x2d8e30587cd119a 0x1f7410382c912fd 0x2e6c2ea8a1c840f) (w 0x1f3c453820709f6 0x81e30587cd119a 0xb242ea87dd09f5 0x81c1c986610cb6)) (q (w 0x1f3446687cf114e 0x13345b1836d0c16 0x1e141f080990d5e 0x8140fd860b0fae) (w 0x189432f41a7834e 0xde427c42078592 0x2d8e5d1860a8d5f 0x2e3a5bfc32d0a51)))))) (q (q (q (q (q (w 0x157c3264b8189ce 0x13341c9865a970b 0xb241724b89893a 0x2eae017800e9753) (w 0xb925dbcb0d1091 0x69a163c295058e 0x56a0d3c3e108e6 0x2d4407b43e18afe)) (q (w 0x2d46361805516f2 0xfea0d3c1a7109d 0x13225ddc0b10136 0x1f5c3c28bbd8942) (w 0x6ec5c84bbf8c16 0x15cc5b38b889723 0x1ea423084710dfe 0x229c34386f90e5e))) (q (q (w 0x1e143e688cd0f9e 0xba4175827f0fae 0x1a1e30587d90e56 0x2c640b486e30e6d) (w 0x60c5d88b791736 0x229c343813f0382 0x1bbc39582eb0f9e 0x622343c60b0fb2)) (q (w 0x242a3d4c14500b2 0xba258cc3eb0862 0x182c3ec872b059a 0x11b4239868716cf) (w 0x3c2343c1a70132 0x189c03b4b798d82 0x1954328800f0afe 0xaec06580c90e2a)))) (q (q (q (w 0x8dc1ed83eb0862 0x1ffc4248857176e 0x2ec64238853175e 0x2ac5b1cb6301e1) (w 0x14402d8bb0976f 0x1ea45c48bb29763 0x2d44466878501ee 0x1f343eb86c30dde)) (q (w 0x182c2f7861b0fb2 0x2ebc42b82bb0ca2 0x11842388bb1108e 0x6225a8c47308b6) (w 0x2d425d8c0f714b2 0x1a1e34381a70132 0x2c825a8c5d51711 0x2c8607b81890156))) (q (q (w 0x1092343c46d0d0d 0x3c426480d1091e 0x1f643eb86c30f0a 0x324007832f0c16) (w 0x10c446a84090156 0x2c825e0c84907d6 0x2c860bc86c30dde 0x13fa5e0c6871781)) (q (w 0xa3c3e84bc38276 0xdbc3474bc59642 0x1d4c1e2468f86d6 0xf8c02a805b0d06) (w 0x1a3c05d83fb01ee 0x2e5c26784c90722 0x1f5c36188ff0f0a 0x26430587d90f9e))))) (q (q (q (q (w 0x2f065e087538d0e 0x2f1e42982370ffd 0x1bdc157844f0d49 0x1d443ec86cb0fa2) (w 0x22d4553805b078a 0x13241c887cf114e 0x182c3eb8785099e 0x2a9e04c86870d4b)) (q (w 0x2a9c3058bc50fb1 0x1cc2553c687034e 0x5a2398cba706d6 0x78437a84e70dba) (w 0xba4377818309fa 0x1aa43ab4ba78e56 0x1aa61b8806f078a 0x113c07f80070d89))) (q (q (w 0x3c43548111012e 0x2e9c09d8b770156 0x15402d87310546 0xba4147827f1642) (w 0x1b0c39581790e86 0x1ea43e788a70d96 0x13241c887d90dde 0x182c3eb8785099e)) (q (w 0xc9c5978424800f 0x120c218836711aa 0x205443383eb0916 0x1324247800710b2) (w 0x128430587d70f0a 0x13245e081a70132 0x1a1c30587d70f0a 0x18343794007954e)))) (q (q (q (w 0x1aca07fc3c50e9e 0x3dc0c3803b012a 0x1ea436186a501ea 0x128430587d90dde) (w 0x182c3eb87850992 0x1ffc11b8954878b 0x1f34466885710a6 0x8de305805b076e)) (q (w 0x1972352c2bb10ad 0x17a45c946a98c4a 0x2ac07a80d104da 0x62409d86c301ee) (w 0x1a9430587d90dde 0xf14250848f046e 0x1f5c3c284cf0992 0x69c04c80070c16))) (q (q (w 0xe0424640078d0e 0x1e8c3ea40998816 0x1d4c00341a78c12 0xdbc4514007909e) (w 0x2d344e9423786d6 0xf165cb8b4b16e2 0x1a1e37f87ad0ae1 0xd52352c7b70b39)) (q (w 0x2d344ea46c5876e 0xb1c379cb9716e2 0x8140fd872b0d86 0x8dc1c889468e63) (w 0x133c2648b4b1646 0x1cc43b287890fd6 0x8de235820503f6 0x2752398c55f0ba5))))))))) (q (q (q (q (q (q (q (q (w 0x2dc45a682cb054a 0xba417582c7172e 0x13243c4872b0d86 0x227407a42c788d6) (w 0x10a424780d10992 0xa545d442cb8846 0x7ec10286f88e9f 0x1e003884a8ea7)) (q (w 0x1eb617489c1030d 0x22da451c28f1361 0x1c42a4955854e 0x2706185834e800f) (w 0xb92553c72b05c9 0x23ce312829311e6 0xb92590c207128d 0x4425a5c6bd0e4a))) (q (q (w 0x1b0c5154b7786e2 0xb3c1f186b29457 0x1b0c5a783fb01e2 0x13243bf88ff0f12) (w 0x2cbc49e84249727 0x2d862af8b60974f 0x2e0e21883eb1705 0x1ca5d4c58d0cb5)) (q (w 0x7cc0d940738d56 0x17ac314852f0a52 0x1aae32a86510afe 0x14fc5e0c32d06a9) (w 0xf241e88366978b 0x128411b82c69793 0xb1e1b2848c846f 0x193a4ddc9bb1361)))) (q (q (q (w 0x2d1444f4bcb8c52 0x2f362508820968b 0x109c211804b01c9 0x2d345cb8682979f) (w 0x187445b4b7196e2 0x11cc15389f697a3 0x27f64fe82e493ef 0x2f4e24e84930dfd)) (q (w 0x1d125eac61d13ed 0x10225ebc49d0926 0x13225ecc3eb0866 0x1e1459f4bdb920e) (w 0x1af43c283c4967f 0xba42ca87250e52 0x296407a43c592d6 0x7d45074a59830e))) (q (q (w 0x4bc1158079150e 0x283e23584c880f3 0x8b611682230365 0x215a543c0cf04d5) (w 0x8de4238849046e 0xb3c1088b130789 0x211c424884f10a6 0xb3c5ea43c58942)) (q (w 0x13e25eac84710ae 0x198c5ea4bdd86d6 0x15409f89d497ab 0x1eb40c180fd01f6) (w 0x14c4068815d0242 0x1ba419687a90852 0x1c8439288510d9a 0xba42c6858f0b2e))))) (q (q (q (q (w 0xb3c250821112d6 0x2f54423884f10a6 0x183c21c85fb07d6 0x198c11b40fb9026) (w 0x1c40980fb078a 0x3f61f588d481f7 0xbaa0c1ca3505d5 0x12f4211423791d6)) (q (w 0xc2c5c347ad864e 0x102c08a842908ae 0x91c06480e10152 0x25a400740a987d6) (w 0x2a61f580fd0152 0x456197805f06a9 0x2e5c07b80551739 0x1f9424e86c3121e))) (q (q (w 0x18744d888b70fd6 0x2ec23688571606 0xedc180891888af 0x2cfa48cc35506a6) (w 0x1e7c3d286c311fe 0x1e242674a358f4e 0x2c4c58a8b3d0772 0x2da448c4b158422)) (q (w 0x84451a8b1500a2 0x2ec22b866310a6 0x213c054884908da 0x183c21c85fb108e) (w 0x3ee07d811b000e 0x14bc29481f302e5 0x17c1ed835482e7 0x183e1d2835488af)))) (q (q (q (w 0x961aa80250699 0x2a248cc31b0699 0x25aa51ac4390bf6 0x163c58ac2cf0942) (w 0x21444098211167f 0x150c2aa884710a6 0x10e42fd80fb0c2e 0x28d60038a35000e)) (q (w 0x29725b4c0c90815 0x24041fd4bd58176 0x2ec5efc4c91203 0x29f653e826897c3) (w 0x214a1e2c3c51025 0x17ec07d86170aaa 0x2e1a5f1c0070872 0x2c2c19e83410716))) (q (q (w 0x10a432186270c82 0x91c07085f70c8a 0x9a2321c969001e 0x56c5434645819e) (w 0x17d41f98645057e 0xdf432946438c86 0x29f41a785ef06fe 0x2f52322c30f15b2)) (q (w 0x3441b38645051e 0x1eb421184290976 0xb342b286fa8c8b 0xba45a185bb0592) (w 0x25f439587850f72 0x1d72543c7a70f4a 0xa3c175872308da 0x19142fa83dd14fa)))))) (q (q (q (q (q (w 0x190c5438519063a 0x2124428858f09ce 0x19e42a1817909da 0x155451a83c50986) (w 0x10e42fd80fb0c2e 0x213c5f18211000e 0xfd418340fb908e 0x13e4143863506e6)) (q (w 0x1bbc45388b50f52 0x1be43e187bb0e6a 0xa9414a85bb02c2 0x139c4fa861d0f7a) (w 0x215c58782110b1e 0x211c427885310a2 0xf1630e892c850f 0x18442a18555050d))) (q (q (w 0x1c21c85fb01f6 0x2f5c3998322850f 0x2d4c34a4643893a 0x2e4c3c180b10f7e) (w 0x3c008846d0992 0x108c21283f301c6 0x2ba40b18b47063a 0x163c4b582c9150e)) (q (w 0xf4c3ff40e38422 0xb2c028805b069e 0x3c1b3830f08da 0x12ec4b4842901c2) (w 0xa3c56142cb897a 0x229c175817d09f6 0x1e243bf872b167a 0xb2c2f6846d0992)))) (q (q (q (w 0xc740b1864301c6 0x2a1c5898b4715d2 0x2c5440980a91092 0x2144108858f09ce) (w 0x1554423884f10a6 0x17ec07d86110a86 0x38e14380070872 0x13ec574817b0b75)) (q (w 0x1e84143c7bf01f7 0x1fc43f987f5114e 0x187440984a10cb6 0x2a42b0858f09ce) (w 0x214c427885110ae 0xb2e1f9800e8153 0xc3e26488ef0cb5 0x58c32146458b1e))) (q (q (w 0x1f7c4be8b4715d2 0x236445c8635077e 0x163c4fa846b0c3a 0x214c42888571092) (w 0x199c33880a9109e 0x9cc30b85430c2a 0x1c21c85fb01c6 0x2a6477889e800f)) (q (w 0x193c53e83e104cd 0x3ea071c5e30bd2 0x16aa07dc4e70b1e 0x1c42543e1874e) (w 0x190e05d8a92800f 0x13323aecb9505d1 0xfc19147839742 0xe4c1c785188f7b))))) (q (q (q (q (w 0x82c17547838f06 0x127e24f84cc91df 0x24b618280bf0801 0x18da51ac7810991) (w 0x1e143eb4a7d8542 0x2a4e188815a950f 0x186256cc4731171 0x24ca585c5550ce2)) (q (w 0xf1c2704933887e 0x250258ac4b91627 0x185259ec58f0c3a 0xeac19c4b438cca) (w 0x158430e898c96a7 0x2e4e334864c931b 0x19325d0c487081d 0x10c56e4bd58aee))) (q (q (w 0x1df4459841895bb 0x11cc51a4be38992 0x2f9e333861497cb 0x2fa62de8a3b099d) (w 0x270a5f5c48f0219 0x2fb61fd88ff0efe 0x2c6a5f7c78114a5 0x2a6c31f40e381c6)) (q (w 0x22dc2eb8be297e3 0x2a4e1898a9297e7 0xc225facae10a15 0x56a397c67d0e5e) (w 0x14aa5fbc26b148e 0x141a5fcc5290a46 0x10a25fdc53709d6 0x2a4c2074bfd87d6)))) (q (q (q (w 0x2fe25ffc43f1527 0x30062fc853709d6 0xe82601c5950cb5 0x1db428c439f873e) (w 0x139c39643a1883a 0x10e4196834c8e5b 0x30161f584068edb 0x301e2a784390c2d)) (q (w 0x44a559c4391565 0xc4420340f981f2 0x2a4a605c43b1813 0x30361358a938876) (w 0x2a16459897d1509 0x174a607c4870ca9 0x25941fe4c1187ae 0x305627384fa9827))) (q (q (w 0x124460bc3e517c5 0x2e441754c1988be 0x239432e4b91854a 0xbcc26d4c1b8c3a) (w 0x307625a83c709b2 0xfea60fc3d709c1 0x24e2610c447089a 0x13ac2fb493984e2)) (q (w 0x2de65bc870e9847 0x3096203802d0811 0x9bc13482471755 0x309e05c80f09757) (w 0x294a33fc0bb0cfd 0x258412b4c298932 0xf5c21a84d89857 0x18145cc84f8985b))))))) (q (q (q (q (q (q (w 0x30c615389b0985f 0x30ce25a83c709b5 0x5625cccb9909f9 0x17f44854c3583a2) (w 0x30de188840a9217 0x246261cc32d06a5 0x10d42be8919804a 0x146261dcc1107ae)) (q (w 0x29bc3cd41a7834e 0x30f634b879a94df 0x30fe21383ab0851 0x31062fd8433084d) (w 0x310e3e2870704ad 0x1842622c27304d1 0x31262a18c478bf2 0x622625c45b07fd))) (q (q (w 0x10f457a4c4d8dce 0x10241c0840a989f 0x26604c840898a3 0x314e09d81f90339) (w 0x2a2262ac4410c21 0x14f43084a8991fe 0x14dc6234c578bf2 0x316e242840e98b3)) (q (w 0x12e211804b084d 0x12a62ec3830b0d 0x317e2fd83eb0866 0xd9a630c4390c21) (w 0x10a421283a507e2 0x17ec21c835512b6 0x1842021c0430092 0x256e2fd84370cde)))) (q (q (q (w 0x14ba631c5770a11 0x22a42dc40438086 0x97c28444f989f2 0xedc24784d89153) (w 0x2400680cc98cb 0x179c280861098cf 0x1c52464c8c91742 0x432634c3eb0862)) (q (w 0x17b40254c6b897a 0x2b8c32a4c6d8bc6 0x1f643958a2495c7 0x12dc0864a258c0e) (w 0x31c62c78c1a98df 0x2f2a639c311081d 0x75c2c44bcb8aee 0x31d61f78c3683af))) (q (q (w 0x136a63bc4eb0a15 0x12c44c24c798972 0x31ee3368950930b 0x1932615cc2b07f9) (w 0xa945014c7d8bda 0x296e52d82ea9407 0x2aa263fc1d50b11 0x151430b4c81854e)) (q (w 0x29e630e8a789907 0x18562fd84390c29 0x3182642c2110b79 0x10c0b94c878bf6) (w 0x10e2a1832d0bf6 0xd4a644c8f10cc1 0x13ac0214c8b832a 0x323613986128087))))) (q (q (q (q (w 0x152c647c3110699 0x172a648c3270792 0xe941a74c938b46 0x30161888c04992b) (w 0x1f4264bc3f1084d 0x17c42834c99855a 0x32760f785ac9937 0x30d62858c350a0d)) (q (w 0xf5c1ab4c9f8be2 0x328e14f863e9943 0x101a652c451097d 0x2ec4904ca7890e) (w 0x240e27589029243 0xc6a654c2a105c9 0x32ae1a680250706 0x109421383370595))) (q (q (w 0x91413342cb8bfa 0x87449b4cad82a6 0xeb40228338926f 0xc6a657c34d06ae) (w 0x27b2658c02d080a 0x2c624f9c46d13e6 0x10f43084b198bfa 0xbe01781589967)) (q (w 0x32d62848507039a 0x15dc4a2864d0bd6 0x78c0b249458cc6 0x28e265bc5190a3a) (w 0x2743494a3988d6 0x12041f889848d27 0xf1c1e78366930b 0x17b413286529973)))) (q (q (q (w 0x97412542658be2 0x1d2c12b425d8142 0x187415689aa8e97 0xf7c06c8ad09357) (w 0x2476242891c9977 0x229265ec38f0649 0xb3c4d2841911ca 0x1fcc32f49a58956)) (q (w 0x11cc4aa45e18bc2 0x2d2e5a580f092ab 0x54265fc56109f5 0x10c407e41518196) (w 0x330605d8b6281fb 0x181c5d1cba301ed 0x269606c89a49987 0x13ea56bcad70819))) (q (q (w 0x12845a74cc58abe 0x245648a8418998f 0x193a664c05b01ed 0x1862665c4890b0e) (w 0x10c461b4ccd8882 0x13ac5bf4ccf87d6 0x2bce579851a96ff 0x2a42668c0ab142d)) (q (w 0x126432d4cd3891e 0x232a66bc61d19ab 0xacc65648cb88d6 0x1445b94cd984e2) (w 0x2dce30487d90d86 0x14ba66dc58d19ad 0x141a66ec16f0662 0xa3c4ba4cdf86fe)))))) (q (q (q (q (q (w 0xc741db834c92eb 0x2ac5354ce18602 0x338e21f8be694d7 0x138a672c2cf05c9) (w 0x2722673c3d70876 0x33a65c4838f0bae 0x96a4d9c9b31821 0x11ac3424ceb853e)) (q (w 0x15f41ea85d28d0b 0x2b8e2448ae299db 0x75a677ca751521 0xe0465841d78712) (w 0x31061f58c408713 0x3012637c43518dd 0x10ec3aa4c058862 0x2fe62fc8bf88eab))) (q (q (w 0x30ca559c5f91565 0x10c46484c33886a 0x1d2621d87489923 0xb1a60ec4351839) (w 0x291c60642c786c2 0x30363348c3a948f 0x14b629685e50a61 0x2512298c36d0d1d)) (q (w 0x274551468f8a92 0x1174234835e928b 0x278e27389e288d3 0x1f3a551c0b71675) (w 0x96259dc609163a 0x1540c24c3b8292 0x258412d4cb182c6 0x193c22d828f07f6)))) (q (q (q (w 0xe0c32a49618c9a 0x33ce1ec84e299e3 0x33d61f380d50835 0x30f612c8c3d09f9) (w 0x228267bc3d709bd 0x195245fc0f1117e 0x136215fc57f057e 0x2e3267cc3d70876)) (q (w 0x33ee07b80f5012a 0x133a67ec0d50831 0x274a543c603150e 0x105c06a8cff863e) (w 0x2bbc1754d019142 0x277e4ef8aca95df 0x131a5f8cbf11829 0x16f2681c449089a))) (q (q (w 0x300a682c1db03c6 0x229c38f4c038bae 0x1f643e786971a0f 0x342e0608d098c12) (w 0x16e42de81bb1681 0x23c64788a909a1b 0x343e02080450849 0x13ec1ba8565128d)) (q (w 0xcb45504d1189fa 0x128c32d4d138bfa 0x4c40944d158c46 0x36425589149a2f) (w 0x36425284189a33 0x346e39f8324894b 0x347625184a9128d 0x193268fc23f1161))))) (q (q (q (q (w 0x1322690c78f0b0a 0x1842691c4cd06da 0x2142692c5fb0cc6 0x34a630b8d278bf2) (w 0xb3c25089831211 0x1bf637e87729a57 0x48409180390d19 0xd7c061810b0166)) (q (w 0x13242668d230726 0x1ca43c287210d9a 0x10a41d58ca48073 0x42e29c8b7e8167) (w 0x25fc330803905c9 0xe669582cf0942 0x4865be820b128d 0x1fe2091c5ad0b99))) (q (q (w 0xe61678039154e 0x278c27d83750ae5 0x1732105c14309ce 0x2bca366c1d1038a) (w 0x1b5a3b9c4e70b1e 0x5c553c14b0d12 0x1bd436e816495e7 0x3296254866096ff)) (q (w 0x2f7a695c4371685 0x1722696c49108ba 0x33c2697c57d07a2 0x50c12c4cf18702) (w 0x95c00d8aa69a63 0xe442dc4aa784aa 0x1f3446685950cb6 0x22fa699c7d50f7e)))) (q (q (q (w 0x6c41604d3581b2 0xcdc2974d37835a 0x1d1269cc5fd02de 0x22c269dc4970922) (w 0x36420c48b1853e 0x150c30c4d3d8956 0x1a5c47f89bc9a7f 0x309a4dec7d90f9e)) (q (w 0x1ccc1924d4181a2 0x23fc4f54d438e8a 0x27ae30483df0f9e 0x23346a2c61d1179) (w 0x352627b8aba9a8f 0xf0a4c6c58f1319 0x17ec6034b7596ea 0x352e2b48946980f))) (q (q (w 0x13ea666c54f1999 0x16c0c34a6f94de 0x4ac05281089a9b 0x4ae3468d1a8213) (w 0xbe284802f0a0d 0x3a68dc3e70e81 0x1d0a016c02d013e 0x110430b4d4f851e)) (q (w 0x6f40e084fa9aa3 0x35560f289469aa7 0x1a526abc4791435 0x286a6acc23f0482) (w 0x17a41334d5b88d6 0x357e21d87da9abb 0x2fb26b0c593128d 0x1ae40784d638182)))))))) (q (q (q (q (q (q (q (w 0x4ec12d4d65950a 0x1e2e156878a9acf 0x1e8460a817b0a35 0x1e541434d69914e) (w 0x1f7c3f287e712fa 0xb7c45e428789ce 0x1ee43fa8acb0b76 0x1e7c4be87a3116a)) (q (w 0x1e8e30e858f0ac2 0x251a3facbdb05d5 0x18d25edc5650ac6 0x273c5484d6b850e) (w 0x35b63d18b46939f 0x35126b7c14304a9 0x50c65f42e785ce 0xac0ac4cbf89ce))) (q (q (w 0x1f3c45a89aa9ae3 0x8fc12a4d738c06 0x12742cc865a9aeb 0x35e602c8a6c9aef) (w 0x32da6bdc4a3082d 0x35f62738b81082a 0x35fe0a2830509f9 0x36060b1832115e1)) (q (w 0xd7a6c1c4a90e89 0x361e6108d858952 0x28ae3058a2b0fb1 0x1aa259dc0c11675) (w 0x14c42df4d898592 0x10d45194d8b8ac6 0xe3c60184169467 0x363e5dd86b29b1b)))) (q (q (q (w 0xf0a085c5fd0215 0x16542de4d9180b6 0x1c5c16a4d938722 0x3dc02c86889b2b) (w 0x36660f081869b2f 0x366e30f84470c69 0x1324266845f1649 0x35406d868c9b3b)) (q (w 0x36860dc89469b3f 0x13326d1c61d1521 0xf6426f4da5964a 0x182c54487ce89bf) (w 0x643418d829513 0x1726c1c0d501b6 0xdb42dc4da791de 0x1f3c45a85670c6a))) (q (q (w 0x1be26d4c7d50f7e 0x1d326d5c2cd0592 0xd7a6d6c25b027a 0x1b8c0b24daf872e) (w 0x36c62ea851a8dc7 0x251a6d9c58f1522 0x2d5c2664db58726 0x7840f2851a9b6f)) (q (w 0x36ee1db834e9b73 0xc946dec3970b79 0x36c3408739197a 0xf7c450841701aa) (w 0x15406d80f29b7f 0xdc01f81869b83 0x119437b4187864a 0xf7c20b81870e72))))) (q (q (q (q (w 0x367c0c3841a9b87 0x61e37b835f0e72 0x105c6e1838f1b79 0xa8c6d54dbd87be) (w 0x2d8a6e2c7431b87 0x364c6df4dc781b2 0xd7c34d805d042a 0x119423b868d0d02)) (q (w 0xff406a80db0032 0x2ec5b180f707f6 0x23fc3ec86c307be 0x1efc3e688b30f9e) (w 0x36aa6e4c6090faa 0x36c1518dcb8d12 0x2d8c495874301aa 0x364c25181869b9b))) (q (q (w 0x8443d48dbf1b16 0x1bbc1ef8825109e 0x1f3445987cf0fb2 0x144430487d50f7e) (w 0x6f437c418790a6 0x1a34190841a9b17 0x1abc1fc4dcf9b3e 0x112c3e246af8606)) (q (w 0x340418f8b9e9ba3 0x2d8c6cf835f173f 0x22cc2738d8108ca 0xfec1b987cd12fa) (w 0x23fc1ef83fd060a 0x24326e9c6090f9e 0x12a420b8dd5872e 0x374e6e988509baf)))) (q (q (q (w 0x340434086db1af9 0x11945b18b8101aa 0x25f44598dd3105e 0xc141fd83730f9a) (w 0x1f3c47f83df07fa 0x2e7c3a24d7d8c12 0x25f445983df0d06 0xebc03a8338973f)) (q (w 0x110a03ac351011e 0x374e1a9835107ae 0x37526e2cdc51255 0xc146e64dd9872a) (w 0x1f3c47f83df07fa 0x28fc6e94dcd8c12 0x43a6e9c411063a 0x1be414987cb050a))) (q (q (w 0x1a2433e86a300de 0x374c20d80d501b6 0x1b2c36183f50c02 0xc043e688b30fb2) (w 0xff418283fb06e6 0x18243e788ff07be 0x14fc0fd8205041e 0x13bc6be8dcd030e)) (q (w 0x133465e8416821f 0x23fc1ef8a56830f 0x2e7a142c6090f9e 0x11945b180d501b6) (w 0xfec1fe83730f9a 0x18243e788ff07be 0xff4182867d89ce 0x18243e788ff07be)))))) (q (q (q (q (q (w 0x105c6cf8d868d47 0xc041fa8dd30836 0xf7c1fd83fd06e6 0x36126bec82f0a7e) (w 0x18046be4d859b3e 0x1f3445987d90d86 0x35f630487cf11fe 0x106c07980370649)) (q (w 0xd7c3a28d9f0e66 0x20c46df8c211b26 0x1f6436186a31afa 0x1f543df87cd1166) (w 0xff418283fb06e6 0x18243e788ff07be 0x19f46be46a3821e 0x23fc1ef83fd060a))) (q (q (w 0x35f608786090f9e 0x14442ae8a3f00e9 0x1b0c27784110c02 0xf640fc83010fb2) (w 0x1f3c47f83df07fa 0x8543fd81310c12 0x37246e388111062 0x20ac3518d7d1062)) (q (w 0x226c0c34075821e 0x1a0c39f835f1a76 0x2d8c06a80db1b3e 0xdcc182807508ba) (w 0x23fc1ef83fb07fa 0x1e143e688b30f9e 0x1d1203ac6090fae 0x348c264838f08ba)))) (q (q (q (w 0x43e1ef84cd082e 0x18da03ac0bb00e9 0xa0c4c141878ade 0xfec22587c50486) (w 0x2b4c06a88cd049a 0x1f3c47f84e70f9a 0x2e7c05d83df0c12 0x139c6bf86af0d12)) (q (w 0x229c47f87cd07be 0x36c06a86090f9e 0xa0c121445d95a6 0x194433488628d47) (w 0x7645ae89d91b7e 0x233442e866105aa 0x1f3445987d50f7e 0x226c63d884c9137))) (q (q (w 0x11b447e861b0c4a 0xfec22d80d900ea 0x4ac1cb86810e2e 0x1f3c47f83fd060a) (w 0x117456980d501b6 0x1f3445983df082e 0x243442b40758c12 0xc14095839700ea)) (q (w 0x23343e788ff07fa 0x1f3445983df082e 0x2b4c06d80d50c12 0x76c0b4407588ba) (w 0x1d222ec1850312 0x3545b140758176 0x1d46108b9f1137 0x35fc3e6897d1b02))))) (q (q (q (q (w 0x23fc45384e70d5e 0x28fe1ef86090f9e 0x2e7a69dc05b0311 0x1abc51f80b10946) (w 0xf7c2738d811afe 0x25f43e788a711fe 0x28fe03a86090f9a 0x3ca234cd9f08d1)) (q (w 0x35f66cf868d00aa 0x1ce420d80050649 0xd7c37b8d9f1afa 0x1f6436184a91afb) (w 0xdcc61087cd1166 0x23fc1ef83fb07fa 0xff418286090f9e 0x18243e788ff07be))) (q (q (w 0x36fe01f81849b0f 0x372606d80550836 0x1d451f80bb1b0d 0x3543974075904a) (w 0x361e30d865a947f 0x188431b4dcd8ca6 0x376e0de81888c43 0x377607b80190e5d)) (q (w 0x1d456980d501b6 0xff41b987d90d86 0x1f3c47f83df07f6 0x644ee4ddf8c12) (w 0x378620d80f3072a 0x3da6f1c01901ed 0x377c6108de11b06 0x22cc3ec86c300ea)))) (q (q (q (w 0xfec1fe83730f9a 0x18243e788ff07be 0x22846108de080eb 0xf7c1fd83fd06e6) (w 0x1d605d80749b07 0x37126eacdd506bd 0x377e1038dc58ea6 0x211a6f2c14319d5)) (q (w 0x36c34488cd1bbe 0x182456980d50f9a 0x18243ec86c3172e 0x196c5ae8b5e9bbf) (w 0x14fc42085bd0cc2 0x16c3fe83d906a2 0x20fc1cb80f700a2 0x1194680835f197a))) (q (q (w 0x23343ec86c31076 0xc7406c87d50f7e 0x1c5c6cf873f05ba 0x2b4c06a80db0d02) (w 0xc043e688b3082e 0xf7c1fe83fb06e6 0xd4630487cf11fe 0x11940fe8d011b79)) (q (w 0x70411f85730df2 0x342c0a18a4904b6 0x1f6434b86ef06a2 0x367c3d787d50f7e) (w 0x1f3445980d50d12 0xff41b98ad301b6 0x1f3c47f83df07f6 0x1f643618ddd0c12))))))) (q (q (q (q (q (q (w 0xdcc56980db01aa 0x23fc1ef83fb07fa 0x37521a8c6090f9e 0xff41a8846306e6) (w 0x23343e788ff07f6 0xf7c20b8ad31b3e 0xd4630487cd1166 0xd423fec1e505a9)) (q (w 0x1b0c6ef8b970176 0x1d603a86090fb2 0x1b0c254867d1af9 0x30843e688b30fb2) (w 0xf7c1fe83fb06e6 0xd4630487cf11fe 0x37044598a3f1bc1 0x1f6436187cd06a2))) (q (q (w 0xfec1fe83731842 0x18243e788ff07be 0x1a24121407580ea 0x2e5c05d80748487) (w 0x1d630487d90d86 0xa1405f8683021d 0x1f5c3c280d501b6 0x2b4c30487cd1166)) (q (w 0x1d603a810f8932 0xa1614e814704b5 0x197c330844b1b5d 0x367c1a8c6891b56) (w 0xdcc0608305050a 0x209233ec0db01aa 0x367c5b14a3f80ea 0x61e15281869a17)))) (q (q (q (w 0x35f629f83d70699 0x345419285130f89 0x112e466835d0896 0x36be2bb854b0ba5) (w 0x36f615d866d05fd 0x251a1a8c68d06a1 0x2f0a6eac31f02c2 0x2ee632a8bb90abe)) (q (w 0x2f0e1c783970b71 0x377e09e829d04b5 0x15ca5b7c62516dd 0x50c38f825b0382) (w 0x1a8c1cb86fe9bc3 0x1a8e2ec89830cb6 0x379e312827f0cbd 0x1bd26f4c38f0999))) (q (q (w 0x1d126f5c20903fa 0x143a6f6c47508c6 0x35d26f7c5770a96 0xdcc3974d758532) (w 0x359a6f8c3fb07fa 0xdc6df4df3851e 0x19a4335885c9b7f 0x37d634a851a90bb)) (q (w 0x96a6fbc24f0f89 0x1b5a6fcc13d0552 0x141a184c3090e6a 0x16140ac47358bd6) (w 0x78c0f08c1a9bf7 0x13c631884f083c7 0x59203ac17900e9 0x1a2412186e10352))))) (q (q (q (q (w 0x139c16c851b0642 0x6a6273897d0f8a 0x15340a7857b0a11 0x15ee3df85ba8487) (w 0x255c66c86291995 0x24e410e8a8b126e 0x952318c2bb1b7a 0x154c5fa4ccb8bb2)) (q (w 0x31de29d8c7697eb 0x37f6148829d0df1 0x18e26ffc0c11075 0x30441e4ccb9996) (w 0x380e2ac8c109c03 0x8d611a85590341 0x3d227fc56109fd 0x8a40d94e0580a6))) (q (q (w 0x3646134e07843e 0x382e09988129c13 0x383641a8271108d 0x3dc26680511b75) (w 0x174c0f789d89b77 0x15f41e88d2f0c9e 0x5ac03e804e9a5f 0x5ae09d84fa80fb)) (q (w 0x17425fac15317e9 0x37c2707c3d70ab2 0xc144e94e11803e 0x367c1c7835e93a7) (w 0x2fc26686571a46 0x382c4264e138932 0x18c633686309c17 0x8cc2ac8caf1c1d)))) (q (q (q (w 0x213431888569c2b 0x12ac54486319c16 0x20d44238a3f021e 0x1c4a706ca3f1c1a) (w 0xa0c27887c50a26 0x233432d8de70c42 0x144c6a144f18c3a 0xb5406e86a30f8a)) (q (w 0x1bfc38d81e5007a 0x105c466865b072e 0x1bfc27883df1166 0xff420b865b072e) (w 0x23fc45a88b3119a 0x1f3c3e6847508c6 0x2b54301897b15a6 0x18c206ec3df0c3a))) (q (q (w 0x37451f8271021e 0x383465d8e0d0176 0x1a3206ec835108e 0x342a087c0b1017e) (w 0xff41b9835f1bc6 0x1b0c1ef80bb12f6 0x180c3e788ff0fb2 0x1972278c4a90946)) (q (w 0x139c35745138b2e 0x2e8a318c8a711fe 0xd4434d82a31b4e 0x23343ec872b0d02) (w 0x22cc1ef8417007a 0x645d143518f9a 0x2ec4bd837306a2 0x37430184f115a6)))))) (q (q (q (q (q (w 0x2b4c06a892100ea 0x12e41b340dd89e2 0x19d4334886686a3 0x1c4e5ac82e28d47) (w 0x1cd24bdc5970b75 0x2e8e5ea854d0aee 0xfdc33e80d51bb9 0x1b0c06e803d06e6)) (q (w 0x105c46687d90d2e 0xf7c30187cd1166 0x96233ec4f115a6 0x7843714cbb8296) (w 0x33dc67688c48dc7 0x4cc33682330ab2 0x195414787c099ef 0x2f0c32d855f0bb2))) (q (q (w 0x1efc3e688cd072e 0x36ca3e0c6090faa 0x350c1af89590dc6 0x33dc42984650f82) (w 0x1d433e88470cda 0x24841b983f708b6 0x23344be8a8910ae 0x2b4c06c881301b6)) (q (w 0x18243e688b3082e 0x1d627883df01ba 0x1d442684431b75 0x22cc3c28417063a) (w 0x1f643e687d70d86 0x248418083f70c12 0x18041ef841107ea 0x28fc06e89eb09e2)))) (q (q (q (w 0x95c0de814a80eb 0x7c27a872e81bb 0xfde1fe825906e6 0x2852221c22d05f5) (w 0x13c657c8479055a 0x14aa27ac55b1aa1 0x110447c467d955a 0x1f0651d85bc8dc7)) (q (w 0x105a490c0db0d11 0x1e4c3c288a11c26 0x11b448049eb87be 0x28561ef89019852) (w 0x28fe30e82a714fd 0x11dc181806b1221 0x28fe1ef8a3e94ff 0x2842544c46d11d1))) (q (q (w 0x53c5274ad38a8a 0x235e46b8aca95f3 0x320211ac0650469 0x16842954bc387be) (w 0x33de24d8be29903 0x2f52685c0bb14a9 0x163c55e4d518cd2 0x15dc2a68508957b)) (q (w 0x293e52781b29b4f 0x293a6ddc07510a9 0x7ac4ec8cad15be 0x18620cfc19f0346) (w 0x1f7a0f5c5570cde 0x54c0cf4a4f9a8e 0x211c6b68852833f 0x25ea656c85710a2))))) (q (q (q (q (w 0x17e46414ddd96b2 0x4ec3c88c149907 0x2c405f826b0352 0x3a0d4c3df0156) (w 0x1a0c03080630126 0x37b4180830506a6 0xc7c0d48a2f1826 0x18742c7831d0642)) (q (w 0x214c4fa8cad09ce 0x21440bc8857109e 0x19cc33283df0ab6 0x110427a85e90dc6) (w 0x6a66dd8ab515fa 0x28be51789eb0fd1 0x304e18183791825 0x6a405d8a151099))) (q (q (w 0x14241868c7e8353 0x17946ae850b18ff 0x54c2ad84f515fa 0x2b841a385c489eb) (w 0x25c430b815317ea 0x159c6a543478ab6 0x9ac2f483468b8b 0x1dfc507434782a6)) (q (w 0x215c1fd88ff0932 0x213423680ab07be 0x6a46dd84f5068e 0x2b8633286e2868f) (w 0x1cba3e4c7c9001d 0x464200806b00d2 0x1dfc06d86cb11fe 0x12646148be30f12)))) (q (q (q (w 0xa3c23683df0ffe 0x33c049824704ce 0x21343e480ab07ea 0x184031806515c2) (w 0x13bc0a98347033e 0x1a66dd855b0352 0x20d2049c96507f1 0x1fa431a406980d2)) (q (w 0x1a413a8854833f 0x11e4685406980ea 0x1a441a41a987be 0x15e4186850e80d3) (w 0x6cc0b68c80868f 0x1204244836687f3 0xbe42c282d68f93 0x2a0403449658c9e))) (q (q (w 0x1c4e16687129503 0x96c14281490e96 0x1c8c3f887650d2e 0x25ea5fac3fd163a) (w 0xe8c19c4c298402 0x1d6a1d1c35306ae 0x32061fe89671bee 0x215a656cd9f06bd)) (q (w 0x25bc6c14a819502 0x1c1c38788b30d82 0x360e4ae88b09a97 0xbaa6f1c5e50a15) (w 0x2852483c4cf120e 0x118c4a34ded818a 0x154430b446388ea 0x15c63d8857088eb)))))))))) (q (q (q (q (w 0x368a3d8c3c1099d 0x30451f47ed8fda 0x37de1ea84e2947f 0x2952278c61d09e1) (w 0x110460f4e0d87be 0x384e6558c10983f 0x251a70bcd5b1099 0x15144494e19828e)) (q (w 0x1b8c4264e1b8aae 0x27ce1ef89f29c3b 0x1a267fc32119fd 0x37b44444e1f818a) (w 0x37c400f83fc9c43 0x388e4ae88ff04b2 0x3c24e9c30313a5 0x38960608d830d76))) (q (q (w 0x17742ec8c8117e9 0x320612089d317eb 0xd7c37a85631851 0x1a5c61d868d0d06) (w 0x30ac3b2829d0522 0x3544e9c9d307fa 0x32046c18e250f76 0x389603480c107be)) (q (w 0xff41fd830508d1 0x30445f446987be 0x274a714c0691c4f 0x274e6408d830f76) (w 0x36ac391820d05d5 0xa7c458890912ba 0xf7c1fe83050d12 0x320606d80d50182)))) (q (q (w 0x363465282df0b79 0x22cc46687bf04ae 0x1d943ad87610d2e 0x36c4e985951902) (w 0x1a40608e2901aa 0x8040f44c8187be 0x1be46d5839902ce 0x1b6c14284171a02)) (q (w 0x1a0434486970ed6 0x196c18287f90fe6 0x32042ec823f17ea 0xf7c4e983590b2a) (w 0x35403480c102f2 0xb3ce2901b6 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1026920227353051177),(18,1044953874766020741),(22,108312298430598),(23,71335183677961894102401192),(28,436884902009806879),(33,1121523316177952936),(37,9076798002144061571207),(52,92914571714612),(57,15089787958355189424134),(58,8120885333),(59,539804728798110070748749037703),(60,9445602261634590695569),(62,59848285192545700758487175),(73,32644723813301223768604740),(76,76170591758970140204089492),(84,194072191680574),(89,4990027427041679651946065841864854),(110,6247705145132758223095811149037572),(113,633901773785923822537653264552),(115,14362591383),(116,77379554359465331444252831),(119,153941761490952),(124,1279107512498880532),(125,911232080909486138256526188585),(126,118211795656837),(127,106389604633653577624682512),(132,549711270910478344857154936974),(133,130857387729111),(134,999917878961758343),(135,224855832305670),(138,8560262145932203794567),(144,2271852729299684337512623165022254),(145,596758434119235748101247860910),(149,3763487110841554223108),(168,7859141737249454235781),(179,418457889159528336928254107713),(181,1603372184301772898),(182,1040433780048076967),(185,74357498236005667501834374),(193,4612172457769041362992),(195,14020088513049668362285),(207,1927609368179474524),(211,544996034964373574),(212,68725315903510),(213,220455974060076),(225,126941195826498353548787724),(235,138554573168781),(241,68727597293607),(245,9187564039927108141225),(259,210013029670971),(261,7383678546518012167724833513504809),(269,33852284393686771224117264),(272,3121529),(277,9445602263833815277713),(278,132504104681649),(282,1085468676608802961),(283,209461327659056),(289,1085493419445690537),(297,27807507699143586621849612),(302,102266997989525),(306,626468994951359375908892221589),(320,229256563884124),(322,11363649248705133256724),(323,115154353777909426801123369),(344,7969930302377627287687),(351,9445872508950931742893),(353,138551351550127),(355,138553499295951),(357,8523395679932774531204),(363,106115691282591),(364,1612349146651205702),(371,37783101291024319976538160),(388,1319609671501783044),(391,549499634189058140),(419,1085495068914720932),(424,1013432526336262303),(431,224306412503116),(452,125359158239381),(463,8377581055865370199753447348756550),(464,33249260510085932839911446),(465,70126184012817578937352326),(477,29319882625419318772744236),(482,4612194981814492184624),(496,131957436063918),(500,14351972260597132320786),(507,462835196298502862872817886938162387894278),(508,609139345669368582630597296297),(530,999917878962077846),(533,123709488226454),(545,77380144655278989490208928),(549,8377442331324636958349244783542278),(555,8892375597402098376839),(558,89471357796387604540751878),(561,37782363340203724858834988),(564,841829755670064066519778910228),(570,9187586560124268249257),(586,1585320401323122719),(591,1585320400517718047),(594,1540281106178916383),(623,9445746397716004733073),(628,213861857525859),(632,563009332754137141),(634,76171514145718367438676137),(636,34156213174253781957345348),(639,13134644792563807584292),(641,633901773859715317825550090421),(649,1720442135448633391),(657,1121523314164293729),(658,1711436585126035516),(659,1711436584052031539),(662,1071984270166769830),(664,1878056575655616589),(696,33853944789819433645621292),(701,1914091971422289968),(738,37783101318059662709833774),(752,4501446958431162843186),(774,23623114843),(775,8560293671679284527240),(778,140754200223928),(784,1711436585125773371),(792,15385048483766427336781),(797,76473745654672370307825840),(798,37783433323428591448727593),(801,186925366026322),(802,4501514517374382620764),(811,193520556793941),(830,609139043437913678974176051366),(831,186923486978116),(832,216055242866692),(833,218254266122244),(834,4612122914324513988628),(835,33853944789827131569438764),(836,222652312633348),(837,3318039),(838,224851335888900),(839,76473745654667421699965096),(840,15385147558008749203476),(841,8191075032088595030158),(842,31131979875570177766735876),(843,3547445),(844,563017030140936245),(846,3252489),(847,3318025),(848,3350793),(849,1157557610485874752),(850,15053047628335000698926),(851,3318029),(852,210014103388219),(853,5192923330552536312854939442921660),(854,3481873),(855,107606942186589563183054925),(856,3252503),(857,3172975101312455720964),(858,1153060608666992819),(859,3350807),(862,3449113),(864,3514649),(865,3547417),(866,1044953874094424145),(867,3416349),(869,3547421),(870,8892402627796626940069),(871,3547423),(873,3219749),(874,3252517),(876,3350821),(878,3252519),(879,3285287),(881,1153058408905506985),(884,3449129),(885,3481897),(887,3547433),(888,216057927548972),(889,84627943580750642961260575),(890,217707194990636),(891,216060075294796),(892,222105241501740),(893,224854020571180),(894,191870819483724),(895,222657145061452),(896,167679415926828),(898,224307217989731),(900,68725987065909),(901,2793769),(904,14056905428455328612372),(905,14094753691269427855407),(906,1139529467276443853),(910,3350847),(911,107605761626495690282967060),(917,3547457),(918,13134644792563942072388),(919,3689691126247949647876),(920,9445818460806795624557),(921,3252551),(922,1130533264413204676),(925,3318087),(926,3318097),(928,1878068121400131634),(929,66524816048176),(930,217709342736460),(931,15385039458423552778281),(932,1139534415078260870),(933,762589200042650530362150666244),(934,762589200042650530363560067078),(935,175930249584699),(937,1819489987478298665),(938,1085493419378909320),(940,4612194980714980483113),(942,108210667235642776568184879),(943,9445602263833815408807),(945,1531274456545517588),(947,14020088513050473963612),(950,9187523510828929777860),(951,34155954856778657585217574),(953,4169428086951623770150),(956,11843372695856515293204),(960,2891897),(961,13209454080476299665487),(962,3514721),(963,562996687028002864),(965,563012082606710825),(966,5192923329040936262423042153939113),(967,77380587633869427754893516),(969,3514711),(970,3449189),(971,3481957),(974,4612194981816908087334),(976,3449191),(977,13245325257006199382081),(980,1333121018260430853),(982,9076770979996205965471),(984,1585329197751697425),(986,633901773527669425848832401556),(990,1468220762757849127),(991,3481969),(992,1589832798251384880),(994,1860053722890649650),(995,828761848245551251),(996,139103322218702),(997,66524816064572),(1000,68727597662268),(1001,66524815990832),(1005,8892344072204706979976),(1006,307042983687456031321362907180),(1008,9076811516241478590614),(1009,1080990366486618164),(1014,1607853794032148574),(1015,544997681681383441),(1018,3579091739246523285552),(1022,11732629165626513375262),(1028,8855464055267173736489),(1030,1080943079768596521),(1070,1157564208629153856),(1101,66526292115475),(1102,2892057),(1103,210015110283326),(1104,1540282755446382614),(1105,208919893876828),(1106,210013029818430),(1107,3416421),(1108,71335183677961894706487477),(1109,1265563178176659478),(1110,423386198426435592),(1111,1540284404713701407),(1112,1387155418836803634),(1113,3383639),(1114,3416445),(1115,4612235510914550038588),(1116,4612235516962065334364),(1117,4612235513113774637133),(1118,1720442135448969278),(1119,423386199433068564),(1120,1265563178176757782),(1121,1013432525530955935),(1122,123710025072799),(1123,1540282755446104086),(1124,42540427931310390674857142852433633428),(1125,12544348973408069525524),(1126,3383679),(1127,3137917),(1128,153937332322312),(1129,972894631594459269),(1130,972894631594729605),(1131,13614260143428863828028),(1132,37783433377478385121067088),(1133,169328817643570),(1134,14020088513050473570349),(1135,194071185047614),(1136,1157562001754161216),(1137,1153060609405583580),(1138,3137657),(1139,77380144799411771899838671),(1140,3468402264857574031380),(1141,3121473),(1142,192970331111500),(1143,1441187618913361937),(1144,4501514517374382620752),(1145,51681409089595),(1146,3449141),(1147,226505905651792),(1148,1153058408301527209),(1149,1153040264211660840),(1150,227057339318366),(1151,3416405),(1152,436896998315671572),(1153,9335137996366082253013),(1154,1062975421309026473),(1155,3579082725450198777904),(1156,2398355985748044693524),(1157,1040450275608510614),(1158,210015110414430),(1159,3449173),(1160,27808430166961558508437516),(1161,1535756613347213332),(1162,14094852763866106617878),(1163,1121531561642492073),(1164,70126110225840185393381574),(1165,1589803657367797780),(1166,1013428677710069965),(1167,2531449),(1168,1824005679384510468),(1169,228702781145136),(1170,194072191795292),(1171,1153058408301502633),(1172,3137857),(1173,66524816064560),(1174,1531279404817883141),(1175,1121531562515169464),(1176,19647332235247981995261972),(1177,1153058409979486392),(1178,1112492474403037332),(1179,106115355779241),(1180,77380144655277889508679840),(1181,228704928907344),(1182,122609976574111),(1183,210014103650355),(1184,4501514521223411515440),(1185,3023207),(1186,9076770979995400183955),(1187,3320765255823988736044),(1188,1153058408905760952),(1189,959370087072440467),(1190,117110136283270),(1191,118210855846020),(1192,9445872513898734166197),(1193,1391671665264181284),(1194,563017030140936257),(1195,9445872497403912134830),(1196,1720437186975481918),(1197,1121528813937500375),(1198,3416373),(1199,9445872508950931939516),(1200,5192923331761277002917761473871892),(1201,25692699239112873404039188),(1202,5192923331761019234947772204712095),(1203,30528992889958886600376340),(1204,9076770979996205572231),(1205,495447640419844144),(1206,169878909059120),(1207,3514709),(1208,9445854497302006636713),(1209,72846340790327503502999688),(1210,1153060607592603709),(1211,3449209),(1212,193528878342238),(1213,1657386792527462447),(1214,3383655),(1215,210013231210558),(1216,77380587593335931865440464),(1217,210013029646387),(1218,1139534415481462938),(1219,77380587521269540660576461),(1220,1531270607113969684),(1221,4612194985664729186352),(1222,4612194981816908103728),(1223,131407076188334),(1224,77380144857964063808397509),(1225,77379554463061318557016224),(1226,126045754128802428943106068),(1227,28412155116925685023932436),(1228,1860047126156558406),(1229,77380587593332631719485609),(1230,8892199939422498898056),(1231,3121461),(1232,1441187618913329169),(1233,68725986730034),(1234,66526292484127),(1235,37783433282875301464145940),(1236,34155880939183128199897108),(1237,208915598680117),(1238,130306960736462),(1239,15385147574504980783196),(1240,208915598639164),(1241,792359005287492332801132863548),(1242,1044953873959755785),(1243,208915598770236),(1244,138555311251631),(1245,563000535318773820),(1246,13909259409475521249300),(1247,2531625),(1248,7969952820926124441736),(1249,193520556802135),(1250,1044961022799683748),(1251,1121531562716471480),(1252,1540284404713799750),(1253,633901471333153050184327233708),(1254,1387154318989631508),(1255,36876406926329292692013126),(1256,175926222913567),(1258,2140029502323630850052),(1259,76171182117838041390874820),(1260,139100905971886),(1261,4612235510914415722556),(1262,3689754181594427990020),(1263,940942028867029695485570416676),(1264,9335097462319832735940),(1265,13134545706772720951337),(1266,10920927384338698674214),(1267,188572754493532),(1268,208915598770268),(1269,15827743316089535897621),(1270,1531277205324841013),(1271,13134568224770857803817),(1272,3579091739246523301948),(1273,436900846740611125),(1274,131956697178221),(1275,563017030140698686),(1276,633901471333153050184327495884),(1277,1153058409375523029),(1278,4612235516959917588540),(1279,4612235516959917514800),(1280,16711884884),(1281,14020088513050473668653),(1282,193522435891294),(1283,1153058410315186260),(1284,990909030103941189),(1285,10921269684298993442854),(1286,1585329197751713809),(1287,1585335794821480533),(1288,1153058409375654072),(1289,8560320698775009263749),(1290,53332153114644),(1291,4706086072895540145821421006397460),(1292,153934379532305),(1293,563000536660975669),(1294,945823066384058867567972327468),(1295,4501514520122959978537),(1296,18791718932),(1297,14020088513049064480837),(1298,68727597441086),(1299,12080291861),(1300,1531305793096949828),(1301,8120868872),(1302,1711498158918287452),(1303,63307018902547089067700925963365425234),(1304,1603349094557589572),(1305,8302025743298779676831),(1306,66526963810396),(1307,1711436584052219964),(1308,15385147560759206117436),(1309,3023201),(1310,4169450602750603296816),(1311,562997787881906229),(1312,2531609),(1313,89464680070542517336350758),(1314,102770058244436240212721684),(1315,557139516457641665558668968084),(1316,1387155418031472676),(1317,1711436585461653564),(1318,436899746758688776),(1319,1715940185089040446),(1320,4169419059958408093716),(1321,193520556818517),(1322,414377900465373204),(1323,1531277205324840980),(1324,216195324652470280),(1325,563000535318757424),(1326,292766964349321236),(1327,292768063860949012),(1328,18791702550),(1329,10603913239),(1330,1711436585461653596),(1331,18790916104),(1332,1153058410315186389),(1333,990910679572062229),(1334,153935184723973),(1335,32644723813277031559643172),(1336,972895731307806868),(1337,175930249584688),(1338,3137895),(1339,1720442133703827487),(1340,8389304373),(1341,1603340847750209572),(1342,14020088513050138124341),(1343,30528513261099421953851409),(1344,138549807210581),(1345,1612349146651058246),(1346,15237506057473788264470),(1347,66526963794000),(1348,3579091736499086082068),(1349,9445872477612233072813),(1350,188567720722440),(1351,68725315903548),(1352,1720442135448969310),(1353,68010194880076613185478804),(1354,9445854497301537136824),(1355,1121523316177813670),(1356,1121520016703365304),(1357,3121509),(1358,1607853794636169276),(1359,74357239914028594649227462),(1360,9076811514592278274246),(1361,27179261958),(1362,15385147566807594008612),(1363,6247229764068414440926157362839558),(1364,68725181661244),(1365,8412562077158187901096),(1366,131957435981998),(1367,4095641104608263618604),(1368,34156213174254881468891184),(1369,136904701567160),(1370,136904701649080),(1371,1607847196761096240),(1372,1612350795918622790),(1373,1657386792527913008),(1374,1612356294147891270),(1375,9445746396616225038496),(1376,9445872500154570481824),(1377,1153060609606516845),(1378,77380144655277889709932703),(1379,77380144799411771631329440),(1380,77379554463065167451390111),(1381,14020088513050473963580),(1382,1121523316177961144),(1383,68727597604924),(1384,544987237797478422),(1385,1153058409308160169),(1386,68727597678654),(1387,881479806750528373025441333284),(1388,563017030879158366),(1389,9445872513900143747260),(1390,9076843046387410083975),(1391,1022420481855627428),(1392,1139547610023395497),(1393,77380587521266241387331744),(1394,8302021240249378193558),(1395,9445602261633180622909),(1396,1612349146651205670),(1397,3375225),(1398,8560329700476370092167),(1399,37783433377473434432798768),(1400,1612345298226036774),(1401,30224768984008543076163590),(1402,9335065929974743187604),(1403,139101174472878),(1404,9335097462319832473769),(1405,9076870068535266418886),(1406,136905372737720),(1407,1720443782971269151),(1408,66524815949855),(1409,16911966269),(1410,77380144655275690485457056),(1411,77380587570812985120686244),(1412,1720443782971244575),(1413,1121528812863496376),(1414,120960709206164),(1415,37783101282034713109168169),(1416,3136320334185749331972),(1417,9445746397715736682656),(1418,9445746394416597434527),(1419,1080994217999302821),(1420,127008023158934),(1421,633901773785977887723682726069),(1422,15384967400829514850324),(1423,633901773084911518939671339176),(1424,945814603091556729632995000364),(1425,1711436584052072507),(1426,1837530776884428881),(1427,15053052130835049431118),(1428,208915598639163),(1429,13577312605488041033805),(1430,9261373529272213880982),(1431,118208171532420),(1432,18790547461),(1433,1153060605445120093),(1434,1441214007528095785),(1435,7932901679850289528979),(1436,15938495839774628634672),(1437,544982288719904821),(1438,4612194984565821653040),(1439,4169428084750654242847),(1440,37480722248671019093557292),(1441,9335174032859279851704),(1442,563003286044246078),(1443,1612350795918647366),(1444,1841989291568414724),(1445,292768064666255380),(1446,153937332396051),(1447,3579091739247865479188),(1448,1720568578346590287),(1449,1035950524204638342),(1450,1153060607593251003),(1451,1837662169597747281),(1452,210014908588079),(1453,108313439215748),(1454,210013029539887),(1455,11732683208822041722910),(1456,9445818447610508075117),(1457,8120352788),(1458,106113677910032),(1459,66524815949871),(1460,7969952822025031950483),(1461,1585329197751697485),(1462,1585329197751640141),(1463,210013029621791),(1464,1788082989398564895),(1465,10000343161),(1466,3542180230654153293840),(1467,10478165009568131923988),(1468,20736819220),(1469,210014103691358),(1470,4132476041012858945552),(1471,2140029502325107515398),(1472,1612345298225651719),(1473,127008492937429),(1474,1153060609606778989),(1475,119861197504711),(1476,1720568579890094159),(1477,3099395315889243996164),(1478,3099395315889445421062),(1479,1612345298024325127),(1480,14020966716625669070893),(1481,9335178533710866424028),(1482,1612345298225864751),(1483,153937332477957),(1484,1697912591433105444),(1485,544994935452770340),(1486,841829755485587614731245502468),(1487,68623484613248909801704885666952822788),(1488,9335065929974743072916),(1489,77380587593330983257538729),(1490,8120352776),(1491,7969961825925885845636),(1492,210022760923230),(1493,7268863942938726662278),(1494,1603340847884836932),(1495,141295566585920),(1496,216195324518236168),(1497,3320765255821505380356),(1498,945882304118190878174726176798),(1499,10000211990),(1500,7221171720672784290419942993207364),(1501,1531274456545288211),(1502,193520556802079),(1503,66526963793951),(1504,8560329700476840444040),(1505,68725315903553),(1506,8892371093803612373128),(1507,106114751266832),(1508,16175022289),(1509,9445872508951535780027),(1510,1134993975838253151),(1511,74357129233564152391516306),(1512,563003286044246076),(1513,222657614962764),(1514,9445872513900143747292),(1515,217709812637772),(1516,1121517267924459668),(1517,34156176249234388490338350),(1518,13134568224772871299149),(1519,3579091739247865643028),(1520,436900847076155474),(1521,3579091739247999860758),(1522,68727597703262),(1523,9335174032858675683512),(1524,4169459609949858037808),(1525,972895727683428447),(1526,3579082729299831832596),(1527,66526963810389),(1528,37782916823603376103587876),(1529,37782510954696409709248534),(1530,2048733844560985579522444071436294),(1531,68915560935102388437680260),(1532,9187550532977523703905),(1533,1121526065091354820),(1534,9076770979996407218326),(1535,75263749797764388233715860),(1536,1121527164602982497),(1537,1720437186371412047),(1538,125908847091925),(1539,136904567349432),(1540,1031445275444158674),(1541,1031448024491663570),(1542,5132046386948918436925387528782000),(1543,9445872506202488479932),(1544,9445818463007429894320),(1545,30528992925989333826641940),(1546,1603340847884836900),(1547,3579091739248268337174),(1548,563003285842878486),(1549,68727597809726),(1550,8302025743298712838329),(1551,9445854494552758141088),(1552,1531276106215890964),(1553,9224480049372071608498),(1554,990910679573217413),(1555,18790916118),(1556,1657386792527601711),(1557,25692699239116721896177684),(1558,9445818456959444811991),(1559,544994935318528068),(1560,208915598639169),(1561,1013430876867518624),(1562,70126147164355531113824388),(1563,1031443076219551892),(1564,8560329700476840345736),(1565,11363649242107861958661),(1566,30528992813381748808515604),(1567,9076770979996205965462),(1568,1121518367436087446),(1569,36875853429412795251048468),(1570,9187347846801680384148),(1571,1153058409375654104),(1572,140754200355032),(1573,12544781312374891642900),(1574,1873523836016951304),(1575,9335174021313602404500),(1576,972894631594926228),(1577,8560050449806849876005),(1578,1153058410315186401),(1579,1153058409979633880),(1580,1153058409308528856),(1581,8302007727800557535380),(1582,1080994217999245484),(1583,1121518367436087431),(1584,1153058410315186391),(1585,9335137996365948010660),(1586,9445746396616224137297),(1587,12080816263),(1588,139102651064525),(1589,972895730904850567),(1590,1130525566757953671),(1591,123709487833223),(1592,563016481458937918),(1593,1031445275444158612),(1594,1031443076219043987),(1595,1040457421158686884),(1596,68010194893607205894095007),(1597,9335178524913699397813),(1598,1153060608667254995),(1599,623994323909329235073576706212),(1601,1121523315305283753),(1602,13577312605486631624745),(1603,140754200363223),(1604,495449291633590334),(1605,70125667422908825434661029),(1606,9445854497302006735029),(1607,8560320693277451485382),(1608,1085493418707820751),(1609,77380144848956864486310063),(1610,8228220748206714683528),(1611,9076798003793396162710),(1612,68727597662261),(1613,1062977070777917636),(1614,131407076245681),(1615,70126147096801536703266948),(1616,8892375602351109079176),(1617,14020088505352482988085),(1618,1720435536634175550),(1619,9335065929974743187652),(1620,1441220604597878837),(1621,71637415128356456358346950),(1622,3320805789321354469380),(1623,72241878047170970334658756),(1624,1333122117302255623),(1625,9445854497302006997205),(1626,71335183677961894706446504),(1627,108209708004949294739423238),(1628,15101280465),(1629,6247705145132758223098010373619716),(1630,1468229559052197894),(1631,107599010140683813456879657),(1632,8120868886),(1633,8120336392),(1634,1603411766250586148),(1635,3579082728198776283156),(1636,153934379515921),(1637,114859316620739711664037924),(1638,1153058409174278328),(1639,125908511531156),(1640,4706086072895540253909463344054357),(1641,1720497661390233703),(1642,1720442135247593559),(1643,1720443784515035223),(1644,1031430430090764457),(1645,1720506457684451415),(1646,9076843046387410346119),(1647,8560320698774741164228),(1648,1044953866242154565),(1649,9335174032858474356920),(1650,175926223011871),(1651,9445818456959310536864),(1652,115465403821309382422569039),(1653,1387144422915080212),(1654,77380587593332632860598448),(1655,1616859344019447902),(1656,1153060606586691772),(1657,9445746396616224669841),(1658,188022327394323),(1659,3579082729299630088214),(1660,9445818456959444811989),(1661,10330555025432120459270),(1662,1540282755446358035),(1663,31133160660864922755940356),(1664,56826586140754261115400559110198968324),(1665,1585320401255948368),(1666,1657386790648406055),(1667,126041880375618785197236244),(1668,4464598510126361813012),(1669,50583239802902),(1670,7464233777429770628539699872514124),(1671,999917878961578119),(1672,7220817623877866079342033702862884),(1673,1040455223679320279),(1674,210014103625815),(1675,68010268423848631332905102),(1676,1720563081526566943),(1677,15385134050510213890067),(1678,3505273228957730586668),(1679,1387155418501308469),(1680,77380587633869427217891501),(1681,193520556818509),(1682,9335174030110970544343),(1683,16712130662),(1684,1121523865061097574),(1685,9335174032859279843512),(1686,3579078225700204462100),(1687,77380587633869977779019957),(1688,11363649242107862130708),(1689,1697924137312157775),(1690,423386199433142292),(1691,105565801316527),(1692,8560329705974398263431),(1693,1333091880732491793),(1694,188022327492639),(1695,1153058409308422328),(1696,18791718965),(1697,3763541157889266212870),(1698,1720443784716410942),(1699,1860055373164896318),(1700,111225344832632834018902053),(1701,11400538245349700190228),(1702,1333091880732508177),(1703,103911969529904),(1704,9335178533710396661980),(1705,1603336999258267693),(1706,33551012259561783922475052),(1707,68725181521973),(1708,31131795439656287464644612),(1709,563003285440045109),(1710,1112492474403037348),(1711,8892344070555439538312),(1712,279808000370424894123485380652),(1713,3579082729299831832629),(1714,4058747614811174125588),(1715,1387199398966370324),(1716,8539926918379562255679575762018345),(1717,2535603291982257610035363467460649),(1718,4612194981816908169281),(1719,11363649245956354228265),(1720,810742502202318997),(1721,68727597703221),(1722,1387177408666705956),(1723,1720442134777831503),(1724,153935184994309),(1725,1540281106178916422),(1726,8892371098751481725124),(1727,13134536697925339521029),(1728,13208332683068834127879),(1730,3505286745805134422020),(1731,210023566131294),(1732,210014103412795),(1733,1819487788455018533),(1734,115465033855101944296251471),(1735,841827035181132526543010054148),(1736,101553310987325458780332041),(1737,1657386791655301168),(1738,14462535618802949144606),(1739,14943123730141731241990),(1740,10920756244804012417032),(1741,1711436585126060123),(1742,15054128499942889365598),(1743,224855966539780),(1744,27203708975711765798461486),(1745,1720443784716410974),(1746,15054128493344745832538),(1747,9335137994716478775460),(1748,13909408048608216727629),(1749,222105711403052),(1750,93089501958331363368271878),(1751,9445872508951535943856),(1752,1612356293946564646),(1753,14094924823110016024614),(1754,33551012273072582468943916),(1755,1837662169597747294),(1756,1612345298024652847),(1757,16643711061),(1758,76472859994754359898800288),(1759,1333104525116211207),(1760,1261055727171174407),(1761,222105711403069),(1762,1819520774273712169),(1763,66526292205588),(1764,103374078441400680801665031),(1765,2398360480549229871108),(1766,115461750888668854173417566),(1767,123625283092460846325055492),(1768,15237452008780970213426),(1769,5679688780128294143224068314816532),(1770,2089311044680134223620899460161575),(1771,14094852772111974023247),(1772,210015110160455),(1773,10920747237604623458312),(1774,14094969864054763257903),(1775,11363487112520941248532),(1776,60487095108641117244522027164792856596),(1777,1112516666678870180),(1778,11363649248705133223956),(1779,210013029638203),(1780,1585320401457242183),(1781,1783487578738401321),(1782,53332153114677),(1783,1139543212245418148),(1784,841829452995864751357164568580),(1785,1387212600152334356),(1786,7261375016049396473581712483434500),(1787,77380144799410672119685280),(1788,1387137825308483604),(1789,76473302878739515617616004),(1790,1819489987679658030),(1791,1008905279020638229),(1792,1026919677798555669),(1793,9445818463006959730857),(1794,153933104422919),(1795,132503634845865),(1796,153937466794015),(1797,106113677393950),(1798,414379000178327572),(1799,9445818464106471358633),(1800,6896266878942124263804720187064326),(1801,42540184500304883287636205883685912752),(1802,42540184495352216104079571086353113257),(1803,1008875041712513077),(1804,250091091644622525645818544165),(1805,1121524411662205030),(1806,1153058406153920608),(1807,92914571714581),(1808,9150593932853005426741),(1809,8458012418423302814398211323740166),(1810,3428007027994708548651769110470662),(1811,423386199433322518),(1812,761160019911286806)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2693899,get4 s2693899 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2693899 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa141fb8dab0bc1 0xff4182868907f6 0x22cc225841683d3 0x367c39f81e90e0e) (w 0xf7c1fe83fb060a 0x188c06d80d50182 0x30ec6e5865e83d3 0x1d6c34b88cd050a)) (q (w 0x35406081e90eca 0x25aa0f4c62301b6 0x36ac10083998b2e 0x15944a943f78df2) (w 0x1a241fb8285028e 0x177411f8bf5060a 0x35406d816703d2 0x1a406083df1c52))) (q (q (w 0x7a6167895882cf 0xb821fbc4ab1a69 0x347c6d586fb03fe 0x1b044ae8729050a) (w 0x112e14f80c10d76 0x3c407b80571b3d 0x29fc1af86ff0896 0x12a414f80c107be)) (q (w 0x3e468b444b8946 0x3443b2807b0d96 0x122468583fb06ce 0x4c426f845b0902) (w 0xf7c247844b101e 0xd9a03dc29f0182 0x1e3431383cd07aa 0x384412d40f99aa2)))) (q (q (q (w 0x137e4ae88ff163a 0x19322f0c2eb0e46 0x1cd62c1830d0e6a 0x34723b5c0d91511) (w 0x1e36166820d08ee 0x2a046dd86651099 0x283253fc49913a7 0x2a261e082150f82)) (q (w 0x1a44e98a7f13e5 0x369c676831a93a7 0x941a68195032e 0x21324f9c3d70fb6) (w 0x21442fc8a7f98aa 0x369a640ce1b17eb 0x1d9442786971ace 0x1ffc14f83fb0896))) (q (q (w 0x307c26c813108b6 0xfdc40983df091e 0x110430885e507ae 0x65c31d444b8aae) (w 0xff41808357195e 0x112c20b876911fe 0x18442f289f3063a 0x38742ab83d70882)) (q (w 0x32042888853109a 0x1a41ef841107ea 0x2a046dd8e1f13a6 0x2fd2225c0691bda) (w 0xc846b2463b8ab6 0x347c3c64a8181b6 0x352c5a58a5d14aa 0x2dfa3c6c29f07be))))) (q (q (q (q (w 0xb241668b4b841a 0xb94175851f17eb 0x105426f87230f3e 0x2a04712878d01aa) (w 0xf7c25484a3053e 0x163c0348e1f02f2 0x112c6dd89d30c76 0x32066458de28f1b)) (q (w 0x17645bf829d1855 0x256454882c9059a 0x1d6c4be88cd1b66 0x388c3b44c2b87fa) (w 0xc744e784170bb2 0x36c61583011902 0x213c3088e2701aa 0x38740b384410ab6))) (q (q (w 0xf7c31d878d109a 0x274c6dd806902f2 0x1a46f6844b1c3e 0x112e06c80f082cf) (w 0x18ee2dc8a3b0999 0x274c0348ded1c39 0x1e3413b88468f1b 0x28ee0f689568f1b)) (q (w 0xfea615c793082d 0x32060a189139226 0x322e32a855f13dd 0x213a685ca1110a1) (w 0x345467f4d178a9e 0x2a2c16b4d4b9392 0x19426b2cdbd05f2 0x1e4c22d87f71b0e)))) (q (q (q (w 0x20d23c9c8a111d2 0x199c2a18c8d1bda 0x360e1ed85d29acf 0x361e506889d1991) (w 0x369e41a85551919 0x139c6bf86af1a95 0x229c45988cd0b1e 0x21444298d1711fe)) (q (w 0x132406a877f0efa 0x153c58f845b17c6 0x20d413982bb191a 0x199c24c8da707be) (w 0x1e346b38ded104a 0x2c7e2ee89668d5f 0x22825f1c4411099 0x199c53f4a8d951a))) (q (q (w 0x150c62a4a7f8a86 0xd3c1ec87fe9a97 0xe84028805b063a 0x230c27043a1951a) (w 0x2c5402d87ff07b2 0x292411f8dea951b 0x359e37786970312 0x1dc4680844506cd)) (q (w 0x2b0458a8a8d1ace 0x3643418e0b1026 0xc141d080db01aa 0x163c4b383010606) (w 0x345c429814309ce 0x30433383df10a2 0xe862aa884d0882 0x137458a848106cd)))))) (q (q (q (q (q (w 0x2a3670588131582 0x18441d0848f0956 0x29fc42686670882 0x9cc41a43a1904a) (w 0x21342208be714ff 0xe863c686af0742 0x204c6c380790ffd 0x2ac56d876b10a6)) (q (w 0x9cc15d8c4501c6 0x17a42f18667106a 0x37b41d0878d0932 0x204a03cc78d104a) (w 0x2a32357ce0b162a 0x1abe40986af1186 0x382c220876b9582 0x1e4333884d07ee))) (q (q (w 0xaec0714a8d8182 0x204a071c66704e6 0xfdc28184d512ca 0xaec4a880e30176) (w 0x1e3441a884d04e6 0x1e41d085e30cce 0x1e5c38f4079951a 0x38e3b287610d2e)) (q (w 0x1a5c12d43a187f6 0x96c4ba871e89ab 0x1e362a78c548a07 0x2eca03cc079108d) (w 0x2db432b80550772 0x1b0c05f80f5099a 0x2284459877d0ee2 0x167c29648a18932)))) (q (q (q (w 0xbdc2bf82d692cb 0x4cc40849758c9e 0x141c6fd850a951b 0xc540ab850a97cf) (w 0x3406024852e98ab 0x2be449b816d0335 0x5b62758cd902a6 0x66e18a815518ed)) (q (w 0x24de4be88cd1b65 0x229c1fd8b330e3d 0x332238fc95d11fe 0x1e46dd4b338d86) (w 0x175428a89ce80f3 0x33661eb8dae8a2b 0x110a6b3c2411be1 0x364705444385ae))) (q (q (w 0x369e26a87d89b0f 0x36b26d7ca4104b5 0x2f2c1164dbd83b2 0x259619489649bd7) (w 0x28424f0c30d13c1 0x16840d94a1184f2 0x15fc2f5862917f2 0x194422d8be09bf7)) (q (w 0xc3a5f0c3df1bf6 0x17ac30d8bf90b1a 0x2f8432a864f08b6 0x1a5c6754be18932) (w 0x116c675c3fb0eca 0x189c19483669bf7 0x15f46fd86510d56 0x1aac6fd86548d57))))) (q (q (q (q (w 0x2f8441d8dff0286 0x1e41ef85f91a96 0x15fc0d946ab90aa 0x352c5f088829bf7) (w 0x14fc35588910bf2 0x27246f484688d57 0x1c3c459896f0f0a 0x30412d88bf0e0e)) (q (w 0x11a624c83df0286 0x14fc03c82dd1421 0x374c03d84169423 0x207c18084691112) (w 0x1b044b7844b07fa 0x96c383870f1166 0x14fc1ef83f50182 0x2844421814300f2))) (q (q (w 0x2854441407b851e 0x22442fc8d4b1c02 0x210a03dc6ab00f6 0x1ec33186691c42) (w 0x373c3d78de080f7 0x1d8412086970f2e 0xc141fd89130eca 0x50c27389670606)) (q (w 0xe82234c0c107be 0x19442af845b018a 0x184a1d0c6630c9e 0xe84427461384f2) (w 0xf7c2aa86130bc6 0x20d4331807905ba 0x1aae3cb8c148743 0x96c4b0870d0abe)))) (q (q (q (w 0x168c2e447618286 0x82c0da82c09227 0x1e5c1208dcf0f5e 0x1c341828c431166) (w 0x259c30d86290e0e 0x50c273876104b6 0xa3c16e862f07be 0x1d820dac0c100f2)) (q (w 0x213c1ef8851018a 0xb742aa86130bc6 0xa3c331807b00f2 0x24a44c1407b8742) (w 0x1ee03d88348417 0x1a2434a875314dd 0x377c52482910482 0x30543cd869704b6))) (q (q (w 0x11a422d86550abe 0x139c4b383050c5e 0x1b9c0a187691b92 0xe861ef80790e3e) (w 0x174a03dc07b10a9 0xbc2848345038a 0x179465a8ada805f 0x152433185770bc6)) (q (w 0x15240178506838b 0x7ec16682e0805f 0x17ac56d828f0e9a 0x7143088577005e) (w 0x37046ef85490cc6 0x1d9439586c30d2e 0x1a3c22d83df07f6 0xb8605d807b00f2))))))) (q (q (q (q (q (q (w 0x20ec22d83df17d9 0x714170878d0176 0x215403d86630d1e 0x7166f6882280f7) (w 0x1e416e827915f9 0xb840e2882a85c3 0x220a03dc07b1066 0x16ea0e2c3df1ac6)) (q (w 0x186c4a042e18f76 0xd1632a86510abe 0x221a234c3df19d5 0x11a4236829f1352) (w 0x712234c0790286 0x1ec234888308da 0xe82234c0c5038b 0x352a0dac893036a))) (q (q (w 0x29440da43a18bf2 0x35426f41b580f2 0xbac52e8a810e46 0x8442c7829f07be) (w 0xe840da888f111a 0x6d6234807900f6 0x6d2234cab71829 0x12e426c41b5818a)) (q (w 0x6d441244df878e 0x1ea438583fc836b 0x19940e24613860a 0x20aa0e2c0c5036a) (w 0x6d433281c51bda 0x36c06a85e0836b 0x2d020e2c3df14ba 0x2e5c6e545e18772)))) (q (q (q (w 0x1b0c395821105d2 0x1a5614f80788d1f 0x712385c2791999 0x1e410884ef0d2a) (w 0x1dba34ac853038b 0x6d20b1c1630642 0x20aa34ac07b0d2a 0xb746f686950e16)) (q (w 0x1a5606281b500f2 0x2d0238fc6fb1b49 0x714415476186de 0x7163328ded110e) (w 0x16342c78c0110a1 0x1a5406281c48edf 0x3d2062c07b036a 0x376c6d541b580aa))) (q (q (w 0x3ac17482eb0d12 0x228439486ed01b6 0x8444f580b1017e 0x28540e2c49900f2) (w 0xa8c34746959082 0x35422d83fb0eca 0xf7c1478793068a 0x15ea1a2c0790422)) (q (w 0xbac6d587270aca 0x2b0446246ed92d6 0x354344479389ba 0xd1452e86ed110f) (w 0xb74385883d0c26 0x20fc03c81630422 0x58e1ef88230742 0x105434787a70a31))))) (q (q (q (q (w 0x157c4bd434581aa 0x1afc32a8d1d0f7e 0x2954078845b1826 0xa3c1518293068a) (w 0x1e4540821107be 0x18c46c2434589ce 0xd1452e82eb0e46 0xf7c385883d0c26)) (q (w 0x20fc03c821105ba 0x58c25188230742 0xe843f180bb1076 0x1ec42086951076) (w 0x20ea0b1c0c51046 0x21040e28665142a 0x208c0b186651076 0x1e3a03dc07b018a))) (q (q (w 0x37f2062c64d06fe 0x16446b041638402 0xdfe09e8254838b 0x95a105c20b1211) (w 0x1c8c466895d1306 0x2d6a347c2e30e42 0x10d468946958052 0x1f8e2fd8d2a8e17)) (q (w 0x25921a3c54b068d 0x19a4676483b8a7e 0x23163378c1e9143 0x1f724a0c66919b1) (w 0xf9425247dd8376 0x13d657084f4894b 0x30320b6c53b02d9 0xf9469649619282)))) (q (q (q (w 0x259e05c8dc692cb 0x1aba4f5c3911b19 0x19a44f946af8986 0x754499858693e7) (w 0xe0c30c85010ca2 0x193421e85e7080e 0x199454a85e3090e 0x13d613a84f49423)) (q (w 0x5b254ac0bb07ed 0x19b4357416d84e2 0x27ce2ac89f28d5f 0xd3255bc6650741) (w 0x24044264b5b863a 0x2e7a480c3df156e 0xc1418188b31af6 0xc7406a80db0eb6))) (q (q (w 0x32ac52a83fb0126 0x1944327845b0abe 0x24e27383df07ea 0x2f8626f88c309b1) (w 0x1204325891306cd 0x34bc04989d917c2 0x15541eb86110bc6 0x213c33283f71026)) (q (w 0x1be415186ec8127 0x35416482cd0d12 0x2e7a376c8bf12d6 0x1c8439180d50c62) (w 0x128c1a282eb14ba 0x163c3098a810dda 0x139c04988530422 0x1e433283df109e)))))) (q (q (q (q (q (w 0x15dc4548ada8127 0x184e66487fe868b 0x2c543e181310d86 0x12242af83670b76) (w 0x18c6328864f0902 0x1424393855f0af5 0x18c4147825f05d6 0xd1442982110b1e)) (q (w 0x1e3466685e30bca 0xfdc40980930a9e 0x21345f1866500f2 0x24e4808851142a) (w 0x97e259848109b1 0x1ee412809300f5 0x37ea049c7610b79 0xd1632886550c52))) (q (q (w 0xfde1e485a30ba1 0x1e603d816700f1 0x7a203dc6ab0e19 0xc0462541678956) (w 0x1e603c8dba8af7 0xd5429683a90b55 0xcc40b7804f00fa 0xea60e085ba80fb)) (q (w 0x1b922d1c6891b15 0x18c60a186e7132a 0x1e2105c20b05c9 0x198c62b40798176) (w 0x1b961e38c788d57 0x1cba373c07500f1 0x2d540d946ed86d6 0x12a4095472f93b2)))) (q (q (q (w 0x257445385028ec3 0x230407845038286 0x3545bc82588f87 0x2e2450e48a98482) (w 0x377c12c88bf8bb2 0x1b0c4ae88cd0f12 0x23060a186bb0d72 0xa743a98dab132d)) (q (w 0x248a480c1430522 0x96c164895d0ea6 0x16434489010416 0x126446080f71b82) (w 0x230652881431152 0x36ac6fe896d1bbd 0x22a44cb8689059a 0x240602c80550932))) (q (q (w 0xe666d583990df1 0x1f0e1f380d50f85 0x36ac1cc82910d1d 0x164480813d0d12) (w 0x12643e1821100aa 0xa4414e83989203 0xdc45580f09247 0x5243a548ab81b6)) (q (w 0x105a4b6c28504b6 0x1cec37f8cbd0892 0x248e0b18922932b 0x265422480db0831) (w 0x36ac10549978dfe 0x28764ae8d06942b 0xb82528c3b9132d 0x2adc43542e1943a))))) (q (q (q (q (w 0x19946594a5d90e6 0x1b6c01a81689503 0xa4414e81e10de2 0x2de610889a905d2) (w 0x21325cfc6270f1d 0x212413c8a111182 0x2154412884f106a 0x230616e85110dce)) (q (w 0x1aac3318577005d 0xac5ff402f89d6 0x141c5f381d10c8e 0x2fb618889c514d2) (w 0x1e246ef8d150e3d 0x1ae4361895d119a 0x3dc16482cd0d76 0x84424c890112d6))) (q (q (w 0x1b9c0178bed10e2 0x163429b85f909d6 0x2fb452e402f9802 0xbc29b85f909d6) (w 0xbe42a88c10dce 0x122e241848b06cd 0x1c7e2fc853717d9 0x1b9c01788331052)) (q (w 0x20e2017c8c109d6 0x1b9c01788430e3e 0x1332017c8c109d6 0xc2c1b3471f8f82) (w 0xd541ab84450652 0x1a3438f83b7164a 0x2ec4028805500b2 0x233449f82588f83)))) (q (q (q (w 0x20a63c4877d0d2e 0x265c32d86250df1 0x16dc50e87690fe2 0x13342648d230772) (w 0x1f040fe82091052 0x50c45484990a22 0x18c42d88b388b6f 0x5a44f28a6f0dde)) (q (w 0x15402c86890dc2 0x5a62cb81431762 0x16cc2da8a1d1275 0x16345fc84e502d2) (w 0x150c28888a90b6e 0x218c0a18499087e 0x212453486670cc6 0x20dc2fc85430dce))) (q (q (w 0x2124534866710be 0x17e401786e70a86 0x150c5348a5c82d3 0x18bc0b488e10bf2) (w 0x2122017c02f0dce 0xbc275853717da 0xbe2fc86e7104a 0x21520b4c5a10ba1)) (q (w 0xac207402f805e 0x96a18cc3191426 0x1f6434b87430302 0x2d9c6fe45b38c0e) (w 0x35434482910ea6 0x3dc07880590b66 0x181c3ec86c31b82 0x16de0178825106a)))))))) (q (q (q (q (q (q (q (w 0x2c92318c5d91751 0x4ac4e483e50d1a 0x1f0624c84cd0772 0x20a61478dbd15ed) (w 0x33246e087ff0456 0x181c3ec86c30d2e 0x211c412883504f6 0x18042db8dc71026)) (q (w 0x33a4266422b805e 0x1ff63fe865a8b6f 0x20d4412829f0b65 0x16cc3e08bae8b67) (w 0x3dc078805901aa 0x1b0c45987851b82 0x181c3ec87cd0fae 0xbc288862f104a))) (q (q (w 0xe5c095422b8456 0x9fc00b85a29073 0x210e1cb8d548b47 0x16c62af85b11b99) (w 0x36ac172816305d1 0x3dc2d9884682c7 0xbc30387d90d86 0x11760a0845c8b67)) (q (w 0x2712460c43b19e5 0xbfa480c4eb0a72 0x3c249dc2f91476 0x19b4414893b1b0e) (w 0x9ec4268dc1090e 0x16cc41288351092 0x181c3ec86c30d2e 0x8ac01786010dce)))) (q (q (q (w 0x7b60f681b2805f 0x15142fc86e7140d 0x9ee100896c8457 0x1cac34b829f05d6) (w 0xedc42784cd0f12 0x6340c583551202 0x17e44e3843f0a46 0x1b40e145238a8a)) (q (w 0x36ac47a8bdb041a 0x82c12d82cd0592 0x1bfc34689230292 0xd9c427844506be) (w 0xd5c19483110616 0xee43ff806506aa 0x348c2668a0d076e 0x314c12d406d90a6))) (q (q (w 0x3dc028829f05d6 0x1e2439586c30d2e 0x36c21f852300da 0x214c2a286e71092) (w 0xe62036c4990f86 0x265c12b827f037a 0xe5c45282590b6a 0x107469184cd0992)) (q (w 0x1e2448a8419118e 0x1b0c4ae88b3119a 0x1b407886bb0d72 0x8ac33188530932) (w 0x215441a884d108e 0x82a036c02f0a22 0x151454041c3859e 0x1b442a88490bf2))))) (q (q (q (q (w 0x2b4a036c02f0dce 0x1b442a82770cce 0x116c51a406d805e 0x11161068daa8457) (w 0x148e27581551425 0x13f427d83751a39 0x177412789830a26 0x345459345b38bb2)) (q (w 0x1bd42cb8c29194a 0x16cc61d8d9f0d06 0x36c06a82850522 0x16cc13d82e28b67) (w 0x1f6434b872b01b6 0x1f3446687cf114e 0x9ee30387d50f7e 0x25b2171c1cd0365))) (q (q (w 0x35449045b39bfa 0x1be2414cc3b01e2 0xbaa490c2930546 0x13f2222c2e5088a) (w 0x177412789238032 0x25b4414868901ee 0x214c13d82cd1b56 0x3543e788a70d86)) (q (w 0x1a5c427828501b6 0x2e4a13dc6070fb2 0x20a62be87150bda 0x9ec33483d717c2) (w 0x1b0c22588130876 0x212424386070fb2 0x6946fe427b8dce 0x1a240b1c163088a)))) (q (q (q (w 0x3c56e807c9277 0x10ec60585e707de 0x9ec29184eb01a2 0x1b0c2258813090e) (w 0x211c5b186070fb2 0x24fe2a386e71092 0x9ec49f866901f1 0x1b9c424848716c6)) (q (w 0x265207cc835108e 0x9ee24c81630772 0x36ac02e81ff05d1 0x1a04344869b0b66) (w 0x22fc61d45b3850a 0x213a2d9c2850b66 0x9ec42985b31206 0x270c24c84cd1a46))) (q (q (w 0x1cac37388490a22 0x1f3446688b30d2e 0x35407b87d70f0a 0x1f6436180f101b6) (w 0x211c07c884d0c0e 0x1b441a854702f2 0x10ec3b540f9805e 0x361c06c866d0986)) (q (w 0x1b9c42484c316c6 0x9640f285a284f7 0xf9c452803704ae 0x106420e88c7122a) (w 0x1ff22d1c0f30932 0x379c2ec89830e36 0xee412d8259132a 0x13342648d23002e)))))) (q (q (q (q (q (w 0x1f6434b84990f82 0x1e143e688cd1166 0x2d522d9c6070fae 0x266c2d081b315ee) (w 0x214c5d782330ba2 0x13241db845b0b66 0x36c24c80f7099a 0x21342d180d901aa)) (q (w 0x151c07c82dd04f6 0x1a5c45988cd0f0a 0x1f643e687d70d86 0x18bc03688350c0e) (w 0x95a017c02f0a22 0xf641ab406d847e 0x9ee33e8a9681f3 0xa7412d81b705d5))) (q (q (w 0x168e2a189c6853b 0x16ce2fc854314d1 0x1d0a33ec43b18e5 0xc5c1b3469b842a) (w 0x2f402a893a8e37 0x29440b1476b815e 0x1f3445987d90e56 0x1f5c3c284991a46)) (q (w 0x1f5c3c284c9099a 0xdbc2dd47c18932 0x22961ee84188ffb 0x20e2017c0b9005d) (w 0x3d420e891500aa 0x6d606d81b49073 0x24541cb83e516f9 0x126420e8a190832)))) (q (q (q (w 0xbe0178834917f 0xbac17282c90ea5 0x128c1f284189207 0x24ee1dc86fe87cb) (w 0x1fee10882150ff5 0x1d1a03ec54700f9 0x2ac504493f851e 0x96a4cac5030e8e)) (q (w 0x1a924cdc74714d6 0x15fc22146a58df6 0x110e32886550c52 0x26fe0c489bf04b5) (w 0xc442a58c9b186d 0x30c61d49c38aee 0x96c1208b8c8187 0x120c1f68406940f))) (q (q (w 0x157c1808bac9477 0x22cc463825694a3 0x309c35d86b912ba 0x364535c0b914bb) (w 0x2e406d8dac94df 0x1f6434b80b916c6 0x176c56b4ad38c12 0x1eac2b94ad787ba)) (q (w 0x8cc13882f68ae7 0x9c40a682668f57 0x1eac4ba82d70bde 0x17be15d823304e2) (w 0xb6e0d681af05b5 0x1eae2bf81c70b9d 0xd9a4bac29f108d 0x29046984b278b06))))) (q (q (q (q (w 0x29a2520c0b9184e 0x17ac56d4b398aaa 0x2d566d780f695b7 0x2f545d186270e35) (w 0x2e8e21f88f896cf 0x10344f7c30113dd 0x2e4a5f6c5ed0abe 0x35bc2f685dd198a)) (q (w 0x50c4538487132a 0x303c5f68650932b 0x140c0558995051e 0x101a4cac8a7090e) (w 0x12ac5374bed8bda 0x14346b8840c94df 0x26564ae8994881b 0x2ede21d8bb715e9))) (q (q (w 0x17b415d8a091771 0x110c4094a0992a2 0x28240558dc71c16 0xaec30487cf114e) (w 0x2bdc1a24443890e 0x381c64981b2868b 0x15dc2f5862915f2 0x2843a44bb98a9a)) (q (w 0xfb42fb824b001a 0x2972125c5ff0c4e 0x205414780ab01b2 0xfb412f86510812) (w 0x2d9a12fc4870c4e 0x76456945ff9772 0x31ec1478af71082 0x20c424386270ca2)))) (q (q (q (w 0x17ac2f6840c95a7 0x303c32682bd0576 0x2b4c1b3871b0b06 0x424096440d890e) (w 0x4cc25c82d70102 0x2bdc4208a6f103a 0xa3c15e82bb056a 0x1b0c533408186ca)) (q (w 0x302a084c6090fb2 0x121c328812d8bda 0x5c419a8532856b 0x20415a41718b4a) (w 0xad61e384d88103 0x27406643658876 0x10ec1e784d88a67 0x31417684e29083))) (q (q (w 0x17b46534ad38ca2 0x2a062f18a8096cf 0x10f424388c9189d 0x19442808b669193) (w 0x329a5b3c487181e 0x121c38d8b2718fa 0x19445b38a809773 0x3132540c43d090e)) (q (w 0x140c0a1821300b6 0xafc3974b678ffe 0x1fe03f83b4857f 0x743a98dc90d11) (w 0x96c2ef823f0482 0x760a18d6f0e8e 0x1f4a397c24d005d 0x1bbc3e7829f003a))))))) (q (q (q (q (q (q (w 0x1f3445987d90d2e 0x2dc078401d8c0e 0x300623884ce97ff 0x3712606c1fb05d1) (w 0x367a609c60d0dfe 0x33a460940b7816e 0x1d0a609cd23099a 0x15c3464c1f9242)) (q (w 0x1f0c455835f16fa 0x348c30680b901ee 0x322a455c499099a 0x348c2648b8d08b6) (w 0x2e3449f4c438dce 0x2b446e480951886 0x116c28180ab15ae 0x1bbc3738d230992))) (q (q (w 0x22cc3e788a70fb2 0x180c3eb87850f9a 0x332204ac4990286 0x2df41af80b7816e) (w 0x20fc273860d0f06 0x1b0c2d7802f117e 0x2334459897d0fb2 0x12642668d230f9a)) (q (w 0x24fe30187d70f0a 0x2ac5c48cc901fd 0x24fc4a88a090c36 0x348c26684c908b6) (w 0x229c3ec86c30b5e 0x23343eb87850f9e 0x25424c86030f9a 0x21344278847104a)))) (q (q (q (w 0x2e6c3c18e18812b 0x1e143e6897d09ce 0xbc41786070fae 0xb943a182cd0fba) (w 0x1cac317829f0c1a 0x1f34466824d040e 0x126469185af0fb2 0x7430387d70f0a)) (q (w 0x251c15188ee803b 0x76407fcce916fa 0x1324691845b057e 0x16bc411860d099a) (w 0x304a3eec499040e 0x1f7424c88ef840e 0x23343eb8785003a 0x1f6439587cd1166))) (q (q (w 0x2df200ec0950c0e 0xa7c3068743041e 0x33a430387d70f0a 0x23343c284cd1a46) (w 0x181c3e687d71166 0x83e24c882d0b5e 0x1334691860d01fd 0x1f643eb872b0f0a)) (q (w 0x126446682071166 0x2bac0ec860b01ff 0x83c41e85af057e 0x25400e84990456) (w 0x2a8c3e18d96803b 0x83e3a98c1e812b 0x46c080db1071 0x81c1078095000a))))) (q (q (q (q (w 0x25f445987d90d86 0x25630387cd119a 0x303200ec01d1099 0x10545b1420f859a) (w 0x1f766c082d91546 0x13341db854b0b91 0x2f5430d865b0b1a 0x1f3446684990aee)) (q (w 0x25e430587d70f0a 0x126430587d70f0a 0x6ca00ec84d003a 0x229c07d4839844a) (w 0x1efc3e6897d0f9e 0x345437f40fb8faa 0x111617584450b6a 0x16d64ac8b5f1521))) (q (q (w 0x22aa41ec61b1709 0x23343c284cd19d2 0x1f343eb86c31166 0x194249fc6070fb2) (w 0x5c41b3497997da 0x1f5c3c288ee82e3 0x182c3e688cd1166 0x6ac38c48ef8932)) (q (w 0x2a4441e8aba8357 0x1f543df87cd119a 0x59436f8718907b 0x346419081e10b6a) (w 0x163c5a38ae912b2 0x1d0c6e182e88dbf 0x28261df8c008e33 0xd7c45f80b716f9)))) (q (q (q (w 0x183469184cd19d2 0x281c3a340b78932 0x367a3a3c1431ade 0x11c426348bf80b2) (w 0xaec41a4a07877e 0x3d402a8bb295a3 0x2cc256bcd9f16c6 0x2c9456b8aeb80b2)) (q (w 0x132426684610772 0x22cc46680b7140e 0x1e143ec86c30f9a 0x2de24c860b0fae) (w 0x281e2c8831f05b1 0x16de46688b30b6d 0x2b5e3eb87850f9a 0x181a05bc0b71049))) (q (q (w 0xbaa598c49915ae 0x16d25afc2a3040a 0x233449b895903c2 0x196c0f2859c8b6b) (w 0x106401e8d42970b 0x11842644b9b882e 0x16841a24bb38922 0x13241db845b0ba2)) (q (w 0x34522d0c66b099a 0xb4c3304bed8b1e 0x1e1450687fe9803 0x104c3e24c0d8fae) (w 0x2f4057868c8827 0x17be33585ee8f8b 0x163c38b8d150ded 0xee4609c8cd0b6a)))))) (q (q (q (q (q (w 0x13346918967127e 0x18243e687d70f0a 0x24fe0178851106a 0x248e53681491245) (w 0x3fc37f8b5d0e31 0x23343ec872b1766 0x1f5c3c28d230f9a 0x20f207fcb310c16)) (q (w 0x11144ac867b05be 0x180459880ff0b5e 0x1f6439582dd0986 0x348c26687cd119a) (w 0x1f5c3c284c908b6 0x19ee49f82df8c16 0x20fc59887c11155 0x1f5c36187850cf6))) (q (q (w 0xbc49f860b0fb2 0x1d7c11a467b8932 0x8ac15d8271068a 0xaec2f789390272) (w 0x18bc4238853175e 0x8ae33d80b70986 0x22cc4668d190b69 0x36dc38e86030f9a)) (q (w 0xb7c11587810b1e 0x15042d0422b8932 0x5ac0d142358466 0x151c03282310bb6) (w 0x214c2d88c0d1736 0x348c306845b046a 0x23343c284cd0992 0x1f5c56b88a71166)))) (q (q (q (w 0x213c30187cf0f9a 0x2dc15d827102da 0x2de11588510cf6 0x3fe05b80ff108d) (w 0xa3c2d88c291241 0x116c07f8445132e 0x1efc26684c91a46 0x1cac45988cd0f0a)) (q (w 0x1f643e687d70faa 0x2dc4238b310c16 0x5a205bc4990456 0xba07fc2bf043e) (w 0x2eda0b4c90102a6 0x121c67c848f114a 0x5ae30287cd1166 0x339c0b58d87108d))) (q (q (w 0x2dc42e801d090e 0x189c1fb84c0803b 0x5b64a882230266 0x209442789951069) (w 0x18143e7884d0cd2 0x2dc426422b816e 0x213c2218846846b 0x213a16fc669016e)) (q (w 0xafc0ec8825012a 0x8ac2438cf9091e 0x7611a8669003a 0x742bb812d1725) (w 0x3c2096c235090e 0x1d4c551868901aa 0x1cac3e582eb0592 0x8ae30587d90d86))))) (q (q (q (q (w 0x209a1fbc6891241 0x121c4144443951a 0x20420644458876 0x189410481aa8103) (w 0x2a4441e85b502c2 0x6ae3e688cd126e 0x10364188b471059 0x27ac5a081c105d5)) (q (w 0x345455d8c8506de 0x1cac45988cd0f7e 0x182c3ec87cd0faa 0x5622d0c58f0422) (w 0x2a8c4904027804e 0x123c22184dc8b63 0x20b436f858f1a32 0x25f445984871062))) (q (q (w 0x19b430587cd119a 0x110e05b882b104e 0x34645dc84df1021 0x110c1888a3b0b1e) (w 0x121c41888270cda 0x22cc05b882b0876 0x110e30587cd119a 0x36ac3a887ef0785)) (q (w 0x15942b186ff0dee 0x230a2dac5bb0b7a 0xd3426d86e50616 0x16d43fd83d90262) (w 0x59c18e8d151022 0x20b4503840d0b1e 0x121c41886010aba 0x25f405b882b0876)))) (q (q (q (w 0x1f543df87cd119a 0x59e09684430c16 0x14343298df31045 0x2ac2f885ed04ca) (w 0x1fec09886e4881b 0x157c2c18abb06ce 0x2ac2258811081a 0xc44605867d1476)) (q (w 0x1a5c3df844302ce 0x182c3ec87d50d86 0x20ac41884870876 0x104a0b3c12d016e) (w 0x304c31286a90506 0x34542b285631baa 0x346407d8b4715d2 0x139c46688b30b1e))) (q (q (w 0x182c3e6897d140e 0x1d446c8818881f7 0x27ac5a086f7037e 0x1bbc55d85bd06de) (w 0x1f543df88b30fb2 0x1f34466858f1a2a 0x31942de42838c16 0x163c3ea87bf107a)) (q (w 0x3cc20a81aa881b 0x2d1c574840d02fe 0x121c0b3858f1a32 0x25f445987d90d86) (w 0x2ac30587cd119a 0x8d4429843b0f6a 0x4cc460417f825a 0x346414188191012))))))))) (q (q (q (q (q (q (q (q (w 0x214c0bf885f0b1e 0x121c0b380b70c5e 0x182c3e688cd1166 0x217a0bfc12d046a) (w 0x5fc336886301f6 0x3ee11a8167025a 0x5fe1ab80450699 0xba449086590fb9)) (q (w 0x1ea4115820f012a 0x36043ec86ef0e56 0x182c3e6897d111e 0x136c24780948827) (w 0x20340fd83d90262 0x223c4d2881d0826 0x59c07d843b090e 0x16d204ac235025a))) (q (q (w 0x2dc503858f1a2a 0x1efc3e688cd12fa 0x254108860b0faa 0x2542d0816701f6) (w 0x2560b3862f01f6 0x44a07dc40d0c15 0x18946ea811d06da 0x256420b84190356)) (q (w 0x13642478db31522 0x1efc68a85b9076e 0x1b2c459897d119a 0x182c3ec87cd0faa) (w 0x3ee07d82090b1e 0x157c07d808110c5 0x10ec4bc864d051e 0x302c1ee85ed0622)))) (q (q (q (w 0x206243867d0156 0x105c1b4831f1825 0x136c372848f06ce 0x84c40083d90262) (w 0x163c68c8283102a 0x2334040866d10c6 0x18bc30587cd1166 0xc4451d84ef016e)) (q (w 0x121c60583dd0876 0x3541fb822a8103 0x1cac0788aeb041e 0x1f6436180fb9b82) (w 0x12e403f411d8c16 0x20203fc58d0656 0x25433e80ab023a 0x4b40b38235090e))) (q (q (w 0xd9c26f881a8103 0x25e467886271b8e 0x140c41f82bb18f6 0x20bc33687b50156) (w 0x18143e7843b090e 0x204442812d111a 0x1dac5bc4095816e 0x8440a18a430312)) (q (w 0x17d413e8a46823b 0x59e21d848715ea 0x3c410788871241 0x59c0558dc10456) (w 0x8443d4811d107e 0x1b0c377809510c2 0x223430287d90e56 0x4b4449882f0c02))))) (q (q (q (q (w 0x25605b8081110a 0xd9c26f8a6f1035 0x193441f828f0b06 0x28ec3368c7b12f2) (w 0x302c2f6843b0622 0x2044428487012a 0x8443e9411d816e 0x474430882f1126)) (q (w 0x1fa0b3c081025a 0x3c2dd83671972 0x994065855f0b06 0x112c40d8167107e) (w 0x1f643ea86c30f7e 0x47443082110c16 0x19f451d83ef0156 0x10ec04a83111816))) (q (q (w 0x22144178893090e 0x1fe05b812d0102 0xd140d8824b0981 0x121c27686010822) (w 0xafa040c3b10266 0x339c707808102da 0x1044119855919f2 0x121c05b885d00fe)) (q (w 0x137c40a4081846a 0x5ac12f80d906ce 0x123c22283d70876 0x2dc42e848719f2) (w 0x174c5288cae812b 0x20dc15f821f1c1e 0x156421d83d7012a 0x217c30187cf114e)))) (q (q (q (w 0x217411a84870102 0x20603f80b70822 0x180c3ec86c3184d 0x1b7c20a8b46812b) (w 0x22cc0bc885316c6 0x180c3e688cd12fa 0x19b421d87b50156 0x20640998792823b)) (q (w 0x474447858f1a32 0x180c3e688b3119a 0x8d4243866d0876 0x206423808100fe) (w 0x34445bf81b71575 0x2ba468a832117b6 0x214c2c78b47140e 0x25f43e788a709ce))) (q (q (w 0x1f543df87cd119a 0xf5c5f08a62823b 0x121c21d816b088a 0x1072096c2350cd2) (w 0x33f20b3c0db0642 0xb3408e416b87ce 0x47630581790592 0xc842da8b951695)) (q (w 0x2d1c68a8ae90d52 0x474429858f140e 0x1efc4668179016e 0x182c3e6897d0faa) (w 0x36c1908a84816f 0x4b405b884e823b 0x3542040c07f0102 0x2de33484870bfe)))))) (q (q (q (q (q (w 0x83437b856b1575 0x4b60b28b7f0db6 0x10ec2a987350d5d 0x3464423866d090e) (w 0x22cc46688530b1e 0x8d405b86090f9a 0xd5a0b6c07f0102 0x24c6144189832a)) (q (w 0x4b2049c1a50402 0x81c09641a5859a 0xc7c20a8093126e 0x24e466858f1a2a) (w 0x22f425482c90349 0x14642ea85db0a2a 0x19f453080930a3e 0x214c2c7811d1a2a))) (q (q (w 0x1b0c4be88cd0f7e 0x182c3ec87cd0faa 0x121c27781790c5e 0x1fc0408235016e) (w 0x106203fc85102da 0xc41ee841b0ec2 0x54056874915ea 0x10ec07880f50156)) (q (w 0x2061098d3a802b 0x3372049c02f00fd 0x2de2f885e70a8e 0x4b63298b1704d9) (w 0x5b63a4817113b1 0x5c611a82df0125 0xfb4185816d0259 0x179c2f685f50be2)))) (q (q (q (w 0x10ec2438af51742 0x33c422586ae825b 0x121c33682bb12f2 0x4b405588470876) (w 0x182c3ec86c302e2 0x5b611a809300fe 0x1f6436180ab01f5 0x7409688250c16)) (q (w 0x5b411a809300fe 0x3ee0d882be803b 0x151c33483d701fd 0x2bd405b874881ff) (w 0x121c07f412d8876 0x184068807c81ff 0x1444409800f002a 0x4b4055844b0876))) (q (q (w 0x32406580ff00fe 0x1f3436188b3025a 0x24c00e860b0fb2 0xd3200ac23500fe) (w 0x3240078cb90662 0x121c21d8a931476 0x16140498157046a 0xc4429c850702d2)) (q (w 0x1fc00a84eb1202 0x763808218802b 0x36c02a83211159 0xcb42a3852e80fb) (w 0x24e15089fc80ff 0x2bea077c0ef0859 0x233c53e40ff8b3e 0x24e1678092825b))))) (q (q (q (q (w 0x3c20b4c9cd07f5 0x150c294416d8182 0x69624c870882e3 0xd841e885ad0d99) (w 0xa7c01c41ab835a 0x12cc23f84da8413 0x92e6d38608846b 0x3a412fc2b30459)) (q (w 0x412074cb05158a 0x194409380a50516 0x31462a800e814b 0x9961eb8c6f0682) (w 0x189c1eb8c0b0189 0x99416042838902 0x10942f286511a42 0x2940808103192e))) (q (q (w 0x4cc3138363130a 0x120426c83d709ba 0xace1f6828284cb 0x99443f42df90e6) (w 0x120426c82df0dce 0xb7e2fd884a84cb 0xcc61eb80c50f1a 0x21221a2c6270902)) (q (w 0x3143c685e70506 0x9941a2807907ae 0x1e624084d90c4e 0x21c410a8d4f0ca1) (w 0x5442c880307ae 0x99624086270dce 0x3a141c69b10f9 0x325c6f1815782ae)))) (q (q (q (w 0x31bc212833b0682 0x216c1418804868b 0x9941eb80c5068a 0xa3c26c813100f2) (w 0x40c16081270202 0x19340ea84dd0266 0x40e31384810ca2 0x216c40283d70505)) (q (w 0x19441478103130a 0x4cc03c82650c4e 0x120426c84dd0262 0x40e1ec813680f3) (w 0x20d2093c6e71095 0x142c147813b0496 0xcec1a08651018a 0x109c21280bb0bca))) (q (q (w 0x137409b80a512a2 0x261426c83d907ae 0x1e4313812707e2 0x1cac67240798902) (w 0x189c1988854814b 0x1e4373848109b2 0x1e4159884880f3 0x2d2203cc48109b2)) (q (w 0x252062c35f01a6 0x16c661412781a2 0x99619384228497 0x195458382bd004d) (w 0xf3c18685830716 0x12d415a40278cda 0xace4538bac8507 0x197215ac5830ca9))))))) (q (q (q (q (q (q (w 0x254c69842bd9b62 0x12d421a82648583 0xcc6012800e84cb 0x2c4a013c489004d) (w 0x108a19dc435096a 0xd062858de30be2 0x20d21a2c4b100f1 0x121c42a88491676)) (q (w 0xda632782bb051e 0xd54180831b0a02 0x31b468785fb069e 0xa0c25a8265090e) (w 0x2e1c0078cb906ce 0xe2e3368435068a 0xc6c280854f06d1 0x343c1a783550602))) (q (q (w 0x32e41b38283096a 0xe2c2f683eb001e 0x19b421a8345170e 0x2124660885486d3) (w 0xd3c67882ed0fc6 0xf3c63480d10082 0xcbc21a866d1582 0x10a42f68ad28717)) (q (w 0x21542fd89490aaa 0x10d43368489004e 0x9c2ad8854804f 0x178c5964027865e) (w 0xfdc63d802687ef 0x9e2448435065e 0x2122206c3f70c99 0x160c65580271456)))) (q (q (q (w 0xe0c1a7805118d2 0x10d43368489081a 0x3c1c5832f079e 0x9dc47d402786d2) (w 0x10aa1b4c82510aa 0xd141b3438b9442 0x3921e7c4350cda 0x104e013840d8012)) (q (w 0x1982216c4871091 0x143a221c49d0b2a 0x3472222c3110aa6 0x2e72225c2a5052a) (w 0x24b407880f70066 0x1fc46b487f28a03 0x139c6d1858f167a 0xaac1bf450d8ac2))) (q (q (w 0xcc00c8b1086ff 0x3c407b840107f6 0xd401b851c8a2b 0x2df201acb8101ea) (w 0x108a0ffc1ff0402 0x212228ec5e90bea 0x15d22aec84b0dce 0x2caa2b5c6fb0f5e)) (q (w 0x14dc2854575877e 0x161615080388b07 0x48e1b0837b0245 0x21aa1bdc4791c19) (w 0x25ca2d0c6e7002a 0x152461a45b58aae 0xc8c39986f48bdb 0x9ee29b827a8bdf))))) (q (q (q (q (w 0x17fe26d845b1861 0x26da326c8ed095d 0x196630187cf116a 0xfea33dc395128d) (w 0x2d605a83e387c6 0x2afa34dc99f1355 0xe545bd46af890a 0x351c39046db8a36)) (q (w 0x1b9638082168dbf 0x1c0628d87bd0a31 0xa0630582810f9d 0x25744538a7b1875) (w 0x9dc37147098292 0x4cc56446e38ce6 0x9ee2fc827a8e33 0x163c30e88d70b75))) (q (q (w 0x11fc26e471d8ac2 0x1d2610a82ea8e6b 0x28ca03fc5fd00fd 0x2fc344475387b2) (w 0x7cc2d540b18162 0x102a294c52f0a52 0x9cc54c475f8866 0x18744d787ce8ec3)) (q (w 0x1d1439987008ed7 0x1e4e21c89168f03 0x34223d7c54f13ad 0x93406647bd8ac2) (w 0x1f4e21f84068f83 0xa6c1578ddd128d 0x1f76565847b08ce 0x12a3fdc4b50095)))) (q (q (q (w 0x337c4eb404b8962 0x171415786369007 0x34cc3ee48058df6 0x22d42b0861d13d2) (w 0x1efc3e688cd0f9e 0x2bc34047dd8faa 0x139c6dc875c9013 0x20364758b348ebb)) (q (w 0x2462292c2a70a4a 0x35ba408c5430652 0x149e4ae88b50a4e 0x20564ae88b51995) (w 0x1ed621e88c90f69 0x133a2d1c5f90b45 0xccc07f482388de 0x30dc1888c9e904f))) (q (q (w 0x20b625d8c969053 0x1f9c12a85d91595 0x30543cd87970d2e 0xfac3af482f8ac2) (w 0x20c6070882c8ebf 0x10a422883ab0e35 0x20de2fe83eb0596 0x2a7a0b9cd0102e5)) (q (w 0x2e62199c5fd0666 0x139c61e483d89ce 0x21762428df6907f 0x7060e081bb0e85) (w 0x218e05c82ad04b5 0x862443c3ef16d1 0x1a2438180db1c0a 0xb940ee86f90de2)))))) (q (q (q (q (q (w 0x73c34a421985d6 0x1a560a1883e839f 0x136241fc4b1192d 0x160a452c3cd0cde) (w 0xcb46be458389d6 0xfbc06484089157 0x10e42aa8d24915b 0x6e40db825a917b)) (q (w 0x3641ef8cf69183 0x235e2a78c8e9187 0x2042476c49917a1 0x5c42948361074e) (w 0x14a618b8c5a82e3 0x23ee38e8ae71319 0xa3c1628a4f0c6d 0x23ec0fc82ff05fa))) (q (q (w 0x1eba47dc61d0ac2 0x179c2f2891d0622 0x7d60fa81b2922f 0x2a423ccc7850f31) (w 0x1ccc37b8bd70c46 0x1e0c3c047338e72 0x5845ed478196da 0x1efc57486a90b76)) (q (w 0x129c256897d119a 0xba44b587210e4e 0x2ce249cc211059e 0x19943c6493f8cc6) (w 0x25ce331893292a7 0xb2a4c2c0e1001d 0x2fc5d842cb965e 0x11e42924145828a)))) (q (q (q (w 0x7540fa498d8ac2 0x7d614485d30ba2 0x26562e482230b59 0x30524cbc0bb0495) (w 0x26962b28abb036e 0x26ae23583df17bd 0x35324d7c43911f1 0x26542e949eb8426)) (q (w 0x230e23588c2932b 0x2334399c7330e01 0x110469f4a0792fa 0x47c4864a218ce6) (w 0x2bdc6f5411f9836 0x11542fb42238446 0x115604e80a1084e 0x114c41b80a70bed))) (q (q (w 0xfac22a84090816 0x209a053c4eb0bfa 0x2a426544538bfa 0x108a054c4a1059e) (w 0x209e2fd843307d6 0x30dc18885f10f5d 0x127428047af887e 0x1982280c46d14a6)) (q (w 0x88a41bc4a1059e 0x2e1c1a642238cd6 0x28ae2188c690622 0x176c211831d0a31) (w 0x7cc2974a3387ba 0x17f419684eb0a72 0x1e020f9c5a70b56 0x28c432f45a78cae))))) (q (q (q (q (w 0x28c60298ba48f03 0x197a229c53508a5 0x74c0384a43970a 0xace15987ba83a7) (w 0x27da4a1c9430b71 0x27400749f7859e 0x2f92523cc5f1882 0x19d442e4a4f891e)) (q (w 0x101c016845894a3 0x1f763ee8604805b 0x2f62529c1b905d1 0xfac2198c25148e) (w 0x27364e689ec94c3 0xace2c782b30b75 0x139c5ca803513a9 0x7a453a8b4693ab))) (q (q (w 0x14bc19f858293db 0x13ac2a7818d032a 0xde437f452f8bf2 0x18dc31c84a91b56) (w 0x1fac68a890d0cba 0x18743838697119a 0x202605e88088c6f 0x7b22dbc4990b6d)) (q (w 0xc1a0e3c289038e 0x35c34141ed8032 0x1d44354a6f81a6 0x55c509800e94eb) (w 0x1c6e38d850682af 0x284e1f68c670815 0x29ee23f848506cd 0x18fc0ee836f128d)))) (q (q (q (w 0x2e4459182eb05ca 0xaec3368d648c7f 0x6d43414a858266 0x7944864a8d95d6) (w 0x14ec2914a93913e 0x210624288408a47 0x2a02464c6651191 0x10ec48e4a818cca)) (q (w 0xa0e21a8282923b 0x3fa2dac2770b69 0xfc402540ff8a6a 0x14d609887528097) (w 0x235a3a9c6650f69 0x10d445547b5887e 0x71e0e381f49157 0x3a20fac4eb04f5))) (q (q (w 0xe0c09140e98cea 0x9ee1b088108247 0x22a2408c43f122d 0x1640a248a9815e) (w 0x1d1e4ae8746828b 0x5c2090c1ff0241 0x144c37c41718bf2 0x30442241ff8dfe)) (q (w 0x162c0d685ac908b 0x245e4c889f891af 0x20124c8c3cd0769 0xd9a402c35f0c3a) (w 0x22ac229870b061a 0x17ec13a879288a7 0x187c22386388f27 0x2bfc4948ce49157)))))))) (q (q (q (q (q (q (w 0x191624c86449533 0xca42d283e10699 0x236a1f0c54317f2 0xc5428545a5855a) (w 0xcd407f4a9f8a72 0xfb4007836713ae 0x103c2058887070e 0x15244ad40ff89d6)) (q (w 0x211c6b6884e866b 0x5443749d790ae 0xe444864abf8dce 0x79428f43938726) (w 0x12cc39a4ac583c2 0x380c1d888d68967 0x357c3da819713f2 0x24741eb843d18ae))) (q (q (w 0x1cd62ab8cb30bce 0x246246bc55512b5 0x258a569c34d0702 0x11fc6054963963e) (w 0x1e242db4ad787da 0x34d2573c6b90d86 0x17d446a4af58182 0x40404c415182a2)) (q (w 0x40625b82ca8133 0x30ba2fac46d10e9 0x4ec5f84afb89ce 0x1584134826b051e) (w 0x3c445f80f684d7 0xa942b78182917f 0x2c944114183840a 0x125c248835f1047)))) (q (q (q (w 0x354c4db4b079b3a 0x2c4645a88a70ade 0x332589c4991525 0x57c52c40cd8d26) (w 0x150e2a1876c82bf 0x33ec45f873703d9 0x18220f6c1b5171a 0x58428d476b8ed6)) (q (w 0x65c70145938b26 0x17242c68d888edb 0x27f4390855f119a 0xb2414a861d05ca) (w 0x8be117883894b3 0xe041c3876d1941 0x20e603183568edb 0x8c4e24b17862a))) (q (q (w 0x61a58fc5f1193e 0x8de1528205046e 0x1c8439487850b6d 0xa9c2398906854b) (w 0x187424c8954920f 0x2cb65b887449657 0x133a2ffc43b0bfd 0x2ffc67f463f8c7e)) (q (w 0x2cc65b78946965f 0x11bc263836f0c69 0x3640b58b2e898f 0x1072457c49b115e) (w 0x12b45964b2f81b2 0x90c1fc4b2d894e 0x1b92315c4eb0c56 0x1b962dc85bd0376))))) (q (q (q (q (w 0x19c417c825f05f9 0x88c555822c84bf 0x2602111c2330576 0x6e46da422d8cd2) (w 0x25fc5b78d23099a 0x1e14672883716ba 0x1f343eb872b119a 0xbe6167892b0fb2)) (q (w 0x288a495c3d71c29 0xdd40f6498186e6 0xd9a0f6c4fd09f6 0x33d2025c04b0ff6) (w 0x17d2002c0051a86 0x1d443645f588e6 0x261e33489868ff7 0xbfa511cabd1521))) (q (q (w 0x2122111c2bb0446 0x2134409884b1186 0x215c582825f05ae 0x10fc13986710446) (w 0x9cc58584410872 0xe82111c83510a6 0x153c308425f8ce6 0xe8613b89ae8577)) (q (w 0xb8a461c46b07f5 0xd2c4ce85b503e2 0xbf417f8289038e 0x19c413b823311f2) (w 0x157442b41c78aaa 0xa26060868483e3 0x2f1c1ed8cdb0ba1 0x23344128cc90ffe)))) (q (q (q (w 0x232c3b2875b0d86 0x1554338884b0182 0xb8e42481f1038e 0x30dc4e2802b0bd9) (w 0xbf621f85550622 0x2ce42f285e7109e 0x360a17fc24d0ce2 0x30543ff8bc70abe)) (q (w 0x1da436188a71432 0x126452088c70ee2 0x139c0f6434b8286 0x16c460821a83db) (w 0x166c0c289e501d6 0x23344e48cd50a2e 0x1a5c0f687911166 0x50c16e86c30dde))) (q (q (w 0x8fc2ef85d901aa 0x172c3758a0a81d7 0x157c35f858d0a2e 0x272460a81ed19aa) (w 0x3ac3b8879b0ff2 0x3540a185d90bbe 0x1e5c36081ec81d7 0x34c20c2c70d0e1e)) (q (w 0x35407581850172 0xbfc0a183f50696 0x71c17185550ce2 0x2ce4693822310a6) (w 0x88c42982e30ce2 0x212c42981c7104a 0x15543388c6081d7 0x3ae42980eb0bf6)))))) (q (q (q (q (q (w 0x32820c2c3871329 0xf5c4c98b53008a 0x105c1c08b5a838f 0x1d6c58a88b306ce) (w 0xf7c47483fb14c6 0xd9a0f6c4e308b6 0x19c419d825f030a 0x231422883d70aaa)) (q (w 0x212405d81ec830b 0x27e20f6c4e3090a 0x2bd4424842d0f6a 0x2c541d883ab1026) (w 0x61442581ed06ce 0x2314271848f08a2 0x19c44268be307ae 0x88c42980eb0aaa))) (q (q (w 0x30543cc84c881d7 0x213442588510932 0x16cc17f88bd0286 0x116c24388250ce2) (w 0x178c32786510abe 0x15744998b3905da 0x2d920c2c8bd0ce2 0x29543618a631992)) (q (w 0x11ac46583df0eca 0x2ce40f6c8490182 0x19c43c6884d0ce2 0x10e442b88251096) (w 0x88e2aa86710c22 0x21246c380c106f5 0x209416f81ed83da 0x17942f382fd10ae)))) (q (q (q (w 0x3aa111c24d0446 0x88a0f6c84b03da 0x215a111c0eb030a 0x7b6075818503da) (w 0x30442af807b10c5 0x321c0f6407b8286 0x7b641285550ce2 0x1ec12fc1a51099)) (q (w 0xbc442788511096 0x19c449989fb0b66 0x7b442b88250aaa 0x1ee07581850446) (w 0x21dc6c381a910d5 0x11cc476884a830b 0x26aa0c2c2ad030a 0x1b8c0c241ed8932))) (q (q (w 0x19c413b83a11746 0x2e8c1d0855c830b 0x61442b82770ce2 0x311203dc07b01d6) (w 0x7b447680ab051e 0x16344e5418588d6 0x6146c381a883db 0x215c2aa8c8d0bd2)) (q (w 0x19c449988490ce2 0x19c4499855d04e6 0x1ec208883504e6 0x185442540eb81d6) (w 0x1ec41a827301d6 0x1a6c431407b8ce2 0x61603d885281d7 0x116c31989ef081d))))) (q (q (q (q (w 0x88e195834c8353 0x1f5c3c284991409 0x12845f742df8c0e 0xdc457812a85c7) (w 0x5ac2668d23071e 0x22cc3c28bff083a 0x1f643e687d70d86 0xde3038c19174a)) (q (w 0x218a095c2411a35 0xe1c2c542f1923e 0x14fc196802485fb 0xc9c25a83b485ff) (w 0xdee34b88628697 0x138a178c13b05e1 0x26f21c0c4e108a2 0x6fc12d43878182))) (q (q (w 0xda1c7c2ab136e 0xb4c4a3403781b2 0x8400743a185a2 0x10b655f887a876b) (w 0x3ca28bc5a110ed 0x1bc46ca453f81be 0x4c41ec80908b43 0x1fac39587490ffe)) (q (w 0x7d453e8813031a 0x316433c861d0126 0x90c0eb8853035a 0x53c28481cb0abe) (w 0x13ac57c88570542 0x211c13a88350a6e 0x16220a7cacd04ee 0x13ac2c18509062e)))) (q (q (q (w 0x18dc42541cb8a6e 0x26e43f58a611406 0x97412d8c230d2e 0x11fc1f684090156) (w 0x6c42c6813b10a6 0x17e429b852b155a 0x19e40c58a9709d6 0x9d441a82a118b2)) (q (w 0x18745668277108e 0x267c12d41b190ae 0x14a42af80ab14fa 0x18740d883670e36) (w 0x316442b86790542 0x9dc4238275106a 0x14ac54b83ad0276 0x17e429b8acd0316))) (q (q (w 0x2c9c38d41b189d6 0x212c69c800f014e 0x14ac1d681b1005e 0x13ac2fc818b152e) (w 0x148c56682750a6e 0x3c05085f6814f 0x212c69c83eb17b2 0x72c3208647005e)) (w 0x17e429180a70a12 0x9d462c853709d6 0x50c14f159a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,103366921118213631640174611),(3,1026920227353051177),(10,139102516093015),(14,33852062992223840661471248),(18,1044953874766020741),(19,9335065929423644672132),(22,5071152112789361040432389019574406),(23,139103724535895),(26,13209129821303330324487),(27,4612231007314922627103),(28,436884902009806879),(33,1121523316177952936),(37,74357239914028594649202823),(52,92914571714612),(54,1387141674538803220),(57,15089787958355189424134),(58,8120885333),(59,539804728798110070748749037703),(60,9445872500154973249752),(61,136905372475504),(62,463922444504473607),(63,1040455773166313638),(64,1333127614860394513),(73,4612235516959917514783),(74,8120606742),(76,5111721882547674315206581160149139),(80,75264487748623469211459753),(82,238048629981215),(84,4612122918174146961439),(88,222656809050118),(89,4990027427041679651946065841864854),(90,1531274456545533971),(91,127007754363015),(97,1387164214124494853),(98,3320765255822176608260),(102,67102024537141816188846212),(110,6247705145132758223095811149037572),(113,12581165902558564524052),(115,14362591383),(116,72846082535910472374550687),(117,68725986730020),(119,693320779129042011746688204808),(124,8560302678877800636552),(125,9445872508950931792053),(126,118211795656837),(127,2810228772246994185435245508252485183868141700),(128,8523409190731656716420),(129,1013424828009685150),(132,8120606728),(133,130857387729111),(134,999917878961758343),(135,224855832305670),(138,8560262145932203794567),(142,1860047126156468231),(143,14093875488795354456087),(144,277325772619590373231521382449),(145,72846340956972236466946222),(147,10134429749),(149,15385134050510213914643),(150,14130768977492395434037),(162,454910294830161925),(167,9187519006129857601705),(168,7969952807730374058117),(171,70126147164364877029589126),(175,1771099122800068198407),(177,1819630178901958709),(179,1540287703718486023),(180,102770058275970783923052564),(181,188022797295635),(182,153937332576278),(184,5050914272654343878450337447313606),(185,74357498236005667501834391),(191,1044953874766004359),(193,4612140932571649646633),(194,16711688304),(195,14020088513049668362285),(196,70125667467944821708365989),(205,127008962322565),(207,1927609368179474524),(210,68725987008565),(211,544996034964373574),(212,59155027340310336708069658296381251625),(213,8892375605099149762725),(218,153937466695687),(224,66527768879149),(225,3468280652822080643092),(226,34156250045217882449068076),(227,42540184500305487750577540595090776224),(231,13221798029),(233,112162870763652),(241,68727597293607),(244,14093821435703147896863),(245,9187564039927108141225),(246,633901471333126026384050061423),(248,14363033724),(249,1080995317578129614),(255,7748182560119998904104023820288044),(259,210013029670971),(260,53330676457503),(261,3468280653922062213140),(263,175926222905385),(268,435607954910499002111752313669237277343748),(269,33852284393686771224117264),(272,3121529),(273,8560262142083846406279),(277,36573216069578321876271108),(278,76473450493253093336817872),(279,132503634845841),(282,68010158000121807321170079),(283,4612235513111626752041),(293,66523205107729),(297,27807507699143586621849612),(303,123153691631669),(306,1108009217821393103),(309,3732411555168788437774706762621020),(317,75264155693712196463362255),(320,68727597793372),(321,1153045214430683343),(322,11363649248705133256724),(323,115154353777909426801123369),(324,563003285440004149),(334,11807303351597028188180),(338,176478126530639),(344,7969930302377627287687),(345,4169450606049742061616),(346,9445872502353862172860),(349,1153058410315161816),(350,14094924821460748320806),(351,9445872508950931742894),(352,267425577478387965482737369108),(353,138551351550127),(355,138553499295951),(357,8523395679932774604932),(363,106115691282591),(364,1612349146651205702),(365,12819210398),(367,68727597703255),(368,279807698323486957053413761044),(369,66526963736607),(371,37783101291024319976538160),(376,90718098890805),(380,13909390020464536461343),(382,1135037413527888044),(383,8892371093803612373125),(388,1319609671501783044),(391,549499634189058140),(396,70126147164368727669645445),(408,8560262142083242016902),(409,8523409190731657134287),(410,1121528813736173783),(413,1153045214095073440),(416,574473397422916649530787659940),(418,9445872500154771898583),(419,132506520756388),(421,8781663607213365256334),(424,1013432526336262303),(431,224306412503116),(434,9445746397716005167311),(436,1153040264815640616),(445,238052656455716),(447,11363757328498919055401),(448,9445746396066469249184),(451,1697907642758242340),(452,125359158239381),(453,1261131605151965204),(455,14020912673427523215380),(457,210015110176847),(460,122105677168612307997425708),(463,8377581055865370199753447348756550),(464,3320765255824324263967),(465,70126184012817578937352326),(468,13577312605485356417069),(474,81923415285894),(477,29319882625419318772744236),(482,4612194981814492184624),(487,9335065929424517562561),(496,616566683636709948980993753185),(497,1531274456545263635),(498,188022595969046),(500,14351972260597132320786),(507,1130522268155822230),(508,609139345669368582630597296297),(518,86871553228933),(521,76472860093838497959567506),(530,999917878962077846),(533,123709488226454),(534,1139537163924217958),(545,1720437186572705854),(546,1062975420436390052),(549,37782437136186119910039598),(553,1085494519159070935),(554,609134811717862121814629720211),(555,8892375597402098376839),(558,732949363068061302342146899973),(561,37782363340203724858834988),(564,34156213174254881670037540),(570,9187586560124268249257),(581,139103053717710),(586,1585320401323122719),(591,1585320400517718047),(594,188022595969055),(601,77379554476576516424859807),(611,114860939934234693262360653),(618,1950091627557322772),(623,9445746396616225054879),(628,213861857525859),(632,563009332754137141),(634,1121522216397611177),(636,34156213174253781957345348),(639,13134644792563807584292),(640,106398017173120917380440084),(641,1032519373351505834276999733268),(646,4612194981816908365865),(649,1720442135448633391),(650,102769025258302657396310036),(651,1139533865389334624),(654,999917878962077875),(657,1040457422299537541),(658,4612194984565083217961),(659,126035128835757662777286697),(662,1071984270166769830),(663,9187519006127777194121),(664,1878056575655616589),(665,98966181159044),(666,1013430876867125393),(671,693330445517251270334339940358),(673,1121523315238371524),(686,16980295892),(693,37480722248663321169739820),(696,33853944789819433645621292),(697,14610379814311725465644),(698,13577312605488041173069),(701,12544781373947744239636),(705,1121523316177797284),(706,563003284097769503),(713,13208377720165357707305),(720,2361467000100271521822),(721,136904701550776),(722,169333179719730),(723,7261974182051168071220779429838933),(728,292767513970909190),(729,140754200355029),(731,1860180166660776015),(738,37783101318059662709833774),(752,2515298598248603998723620597235756),(759,25994783133577488414113798),(762,138552692973661),(767,940902440125556081622030196801),(774,23623114843),(775,8560293671679284527240),(777,153941291900948),(778,140754200223928),(784,1711436585125773371),(789,621520257551542803344121356457),(792,210022760693811),(795,93394131746692323263086636),(797,4169459615997507649616),(798,37783433323428591448727593),(799,63145470000283397004509128841547489340),(801,186925366026322),(802,4501514517374382604375),(806,29017724957496355706208286),(811,193520556793941),(812,68727597793340),(829,28715308972093318854197292),(830,1031448024491663508),(831,186923486978116),(832,216055242866692),(833,218254266122244),(835,33853944789827131569438764),(836,222652312633348),(837,3318039),(838,224851335888900),(839,28412155116929533650272276),(840,15385147558008749203476),(841,8191075032088595030158),(842,31133566403653505653219348),(843,3547445),(844,563017030140936245),(846,3252489),(847,3318025),(848,3350793),(849,1157557610485874752),(850,33854018585804027250196524),(851,3318029),(852,210014103388219),(853,1139547611097522392),(854,3481873),(855,9445746394417000456352),(856,3252503),(857,3172975101312455720964),(858,1153060608666992819),(859,3350807),(862,3449113),(864,3514649),(865,3547417),(866,1044953874094424145),(867,3416349),(869,3547421),(870,8892402627796626940069),(871,3547423),(873,3219749),(874,3252517),(876,3350821),(877,115465624137406451385163814),(878,3252519),(879,1445724207446810686),(881,136904298733737),(882,7464206541841105018671076584259600),(883,16979255381),(884,3449129),(885,3481897),(886,3689713644246086500356),(887,3547433),(888,216057927548972),(889,84627943580750642961260575),(890,217707194990636),(891,216060075294796),(892,222105241501740),(893,224854020571180),(894,191870819483724),(895,222657145061452),(896,108210888628097960200814670),(898,224307217989731),(900,15385071001762416197637),(901,127008694296791),(904,14056905428455328612372),(905,14094753691269427855407),(906,1139529467276443853),(908,77379554463065167451660447),(909,71335183677961896652873934),(910,4612194981816908087344),(911,4169459609949992255536),(917,3547457),(918,13134644792563942072388),(919,139103723774005),(920,9445818460806795624557),(921,63477898181175538368174589953589231692),(922,42540407648904413800659071941314289833),(925,3318087),(926,3318097),(928,1878068121400131634),(929,66524816048176),(930,217709342736460),(931,1032472521240347729596321701894),(932,1441214007528095761),(933,762589200042650530362150666244),(934,762589200042650530363560067078),(935,175930249584699),(937,9335174029560744943764),(938,1085493419378909320),(940,4612194980714980483113),(942,13209309965288424874031),(943,1121514519011033236),(944,1121520016703365301),(945,1531274456545517588),(947,14020088513050473963612),(949,563016481458921564),(950,5192893615759762749718937801793705),(951,1121522208880844897),(953,4169428086951623770150),(956,11843372695856515293204),(960,115465550341421858787196990),(961,13209454080476299665487),(962,3514721),(963,562996687028002864),(965,563012082606710825),(966,1153058410315161825),(967,77380587633869427754893516),(969,136903627546793),(970,3449189),(971,3481957),(974,4612194981816908087334),(976,3449191),(977,13245325257006199382081),(980,1333121018260430853),(981,77380587593335930254500013),(982,9076770979996205965471),(983,76171514195260164309352596),(984,1585329197751697425),(986,1121522215592526022),(990,37783396483985286208233492),(991,3481969),(992,81923415244853),(993,51682885140499),(994,224853684822022),(995,828761848245551251),(996,139103322218702),(997,66524816064572),(1000,68727597662268),(1001,1121517267790217412),(1005,8892344072204706979976),(1006,68727597834341),(1008,9076811516241478590614),(1009,1139547610023649464),(1014,1607853794032148574),(1015,544997681681383441),(1018,3579091739246523285552),(1021,1026937271394009175),(1022,13577312605486698831920),(1025,76171182117838041390915780),(1026,940872212958121493595920220206),(1028,216057591799814),(1030,1715933584797696041),(1032,76171514226791410088812757),(1034,15385147558008749203492),(1041,123323420671532149682946125),(1043,1121518367436087494),(1044,574473397201542190603923783812),(1046,9076784491345179041942),(1047,37783101291044111051563044),(1048,9076784491345179041939),(1051,1720435537305149471),(1052,8560262142083107987589),(1053,132506654990502),(1054,1697913691146059812),(1055,9076811514592278274198),(1056,1153045214564884685),(1057,33551012250551835888664620),(1058,1135006070466060309),(1070,77380144799408472895103136),(1073,169333179719716),(1091,972894630655205523),(1101,66526292115475),(1102,2892057),(1103,210015110283326),(1104,9335137996365679403184),(1105,208919893876828),(1106,75264524615086170844102863),(1107,3416421),(1108,47832312872979),(1109,1711436584253612092),(1110,990910679572979859),(1112,1387155418836803634),(1113,3383639),(1114,3416445),(1115,4612235510914550038588),(1116,4612235516962065334364),(1117,4612235513113774637133),(1118,139104932995287),(1119,1842126185061228564),(1120,1387137825576951828),(1121,12544348973407935283220),(1122,1121528813467713696),(1123,1540282755446104086),(1124,9335174023513430990996),(1126,3383679),(1127,3137917),(1128,153937332322312),(1129,972894631594459269),(1130,972894631594729605),(1131,136905372737751),(1132,37783433377478385121067088),(1133,169328817643570),(1134,14020088513050473570349),(1135,194071185047614),(1136,1157562001754161216),(1137,1153060609405583580),(1138,3137657),(1139,77380144799411771899838671),(1141,3121473),(1142,563003285909987388),(1143,544988887064780841),(1144,4501514517374382620752),(1145,51681409089595),(1146,3449141),(1147,226505905651792),(1149,633883637574033570398586331237),(1150,227057339318366),(1151,3416405),(1152,127008962683044),(1153,1819630175680692265),(1154,1062975421309026473),(1155,563003285104500784),(1156,2398355985748044693524),(1157,1040450275608510614),(1158,210015110414430),(1159,3449173),(1160,27808430166961558508437516),(1161,77380144848956864553672879),(1162,14094852763866106617878),(1163,633901471333153050184327495877),(1164,70126110225840185393381574),(1165,1589803657367797780),(1166,123709354033357),(1168,222105711386670),(1169,13135342843908778795013),(1170,194072191795292),(1171,1153058408301502633),(1172,3137857),(1173,5192893615155299817392524962046121),(1174,1531279404817883141),(1175,1121531562515169464),(1176,19647332235247981995261972),(1177,1153058409979486392),(1178,1112492474403037332),(1179,1860048775423967270),(1180,34156213151735781605580831),(1181,14942371659794984083532),(1182,122609976574111),(1183,1139547611433148629),(1184,1139543212245655728),(1185,1616854396015837264),(1186,9076770979995400183955),(1187,3320765255823988736044),(1188,1153058408905760952),(1189,959370087072440467),(1190,117110136283270),(1191,118210855846020),(1192,9445872513898734166197),(1193,1139547611433050337),(1194,563017030140936257),(1195,9445872497403912134830),(1196,1720437186975481918),(1197,1121528813937500375),(1198,3416373),(1199,9445872508950931939516),(1200,626470506219336878835851903152),(1201,30528513261094473681895444),(1202,436899197473169428),(1203,66526292385823),(1204,9076770979996205572231),(1205,495447640419844144),(1206,762601591975086493424551100422),(1207,3514709),(1208,9445854497302006636713),(1209,1139547611097374904),(1210,12885401653),(1211,3449209),(1212,77380587498748243787415740),(1213,1657386792527462447),(1214,3383655),(1215,210013231210558),(1216,1711436586065436741),(1217,210013029646387),(1218,968361341193601156),(1219,76473450434700799750308045),(1220,1531270607113969684),(1221,4612194985664729186352),(1222,4612194980716322758697),(1223,131407076188334),(1224,72846562295392469364818062),(1226,633898146602654646518383493313),(1227,66526158069777),(1228,1860047126156558406),(1229,69292256807205571728195901653097193508),(1230,8892199939422498898056),(1231,3121461),(1232,1441187618913329169),(1233,68725986730034),(1234,13578406981846893895725),(1235,37783433282875301464145940),(1236,34155880939183128199897108),(1238,130306960736462),(1240,208915598639164),(1241,792359005287492332801132863548),(1242,1044953873959755785),(1243,208915598770236),(1244,138555311251631),(1245,563000535318773820),(1246,13909259409475521249300),(1247,18135842865286575351300104),(1248,7969952820926124441736),(1249,9335137994715808047252),(1250,1044961022799683748),(1251,1121531562716471480),(1254,102770058298488782059905044),(1255,36876406926329292692013126),(1256,175926222913567),(1257,141298586280021),(1258,7261795915662864183342369423376388),(1259,9298185939425354899526),(1260,139100905971886),(1261,4612235510914415722556),(1262,3689754181594427990020),(1263,940942028867029695485570416676),(1264,1139538264443338957),(1265,13134545706772720951337),(1266,10920927384338698674214),(1267,188572754493532),(1268,208915598770268),(1269,1333127614860410897),(1270,34155954888307702462160927),(1272,3579091739246523301948),(1273,5132046385135418986504954656006313),(1274,131956697178221),(1275,563017030140698655),(1276,633901471333153050184327495884),(1277,1153058409375523029),(1278,4612235516959917588540),(1279,4612235516959917514800),(1280,16711884884),(1281,14020088513050473668653),(1282,193522435891294),(1283,8376914974006278891119924023509068),(1284,193521630584909),(1286,1585329197751713809),(1287,1585335794821480533),(1288,1139547610023633080),(1289,8080646798915438805127),(1290,122104976061730368726073364),(1291,4706086072895540145821421006397460),(1293,563000536660975669),(1294,15385071001762416369684),(1295,4501514520122959978537),(1296,1121523315909337272),(1297,14094924823110016024646),(1298,68727597441086),(1299,12080291861),(1300,1531305793096949828),(1301,76473118411319672397537488),(1302,1711498158918287452),(1303,63307018902547089067700925963365425234),(1304,66521930014727),(1305,886439425257565840973453123667),(1306,66526963810396),(1307,1711436584052219964),(1308,15385147560759206117436),(1309,1139531116745236676),(1310,4169450602750603296816),(1311,562997787881906229),(1313,115465919339359775612452942),(1314,102770058244436240212721684),(1315,9187478466036428349572),(1316,1387155418031472676),(1317,1711436585461653564),(1318,436899746758688776),(1319,122603936096353),(1320,72846082639509208333557920),(1321,1441187619047710765),(1322,414377900465373204),(1323,1531277205324840980),(1324,77380144830929266333458491),(1325,563000535318757424),(1326,3468379732013882720276),(1327,292768063860949012),(1328,1121518367771648213),(1329,10603913239),(1330,1711436585461653596),(1331,18790916104),(1332,1153058410315186389),(1333,423386197755600918),(1334,153935184723973),(1335,218255138676740),(1336,972895731307806868),(1337,175930249584688),(1338,1008922872884494423),(1339,1720442133703827487),(1340,8389304373),(1341,123709890928846),(1342,14020088513050138124341),(1343,136902151184436),(1344,9335174023513430991036),(1345,1612349146651058246),(1346,9335065917328413073567),(1347,66526963794000),(1348,4169459609949992132625),(1349,9445872477612233072813),(1350,1788082989532782610),(1351,68725315903548),(1352,1720442135448969310),(1353,210015110283311),(1354,5839167519),(1355,1121523316177813670),(1356,562997786539687967),(1357,3121509),(1358,1607853794636169276),(1359,1040457423171911813),(1360,9076811514592278274246),(1361,27179261958),(1362,15385147566807594008612),(1363,6247229764068414440926157362839558),(1364,68725181661244),(1367,4095641104608263618604),(1368,34156213174254881468891184),(1369,136904701567160),(1370,136904701649080),(1371,139104932913377),(1372,1612350795918622790),(1373,1657386792527913008),(1376,9445872500154570481824),(1377,1153060609606516845),(1378,1612345296145604655),(1379,77380144799411771631329440),(1380,77379554463065167451390111),(1381,14020088513050473963580),(1382,1121523316177961144),(1383,68727597604924),(1384,139101174472756),(1385,70126110248360382821957830),(1386,68727597678654),(1387,125909182669013),(1388,563017030879158366),(1389,9445872508951536099516),(1390,9076843046387410083975),(1391,1022420481855627428),(1392,1139547610023395497),(1393,77380587521266241387331744),(1394,8302021240249378193558),(1395,154487893975119),(1396,1612349146651205670),(1397,18790817797),(1398,8560329700476370092167),(1399,37783433377473434432798768),(1400,1612345298226036774),(1401,30224768984008543076163590),(1403,139101174472878),(1405,544994935452770372),(1406,136905372737720),(1407,1720443782971269151),(1408,66524815949855),(1409,16911966269),(1411,15054128499942889365591),(1412,1720443782971244575),(1414,120960709206164),(1415,37783101282034713109168169),(1416,1878069770869030957),(1417,1720443783642538031),(1419,8560320693277115621509),(1420,127008023158934),(1421,633901773785977887723682726069),(1422,15384967400829514850324),(1423,574473397090852727759310225545),(1424,945814603091556729632995000364),(1425,1711436584052072507),(1426,1837530776884428881),(1428,208915598639163),(1429,68725987008577),(1430,10330604569976293892127),(1431,1540282755446259743),(1432,945814603091556729631719915551),(1433,238047019040785),(1434,1441214007528095785),(1435,7932901679850289528979),(1436,1153058410315260117),(1439,4169428084750654242847),(1440,37480722248671019093557292),(1441,9335174032859279851704),(1442,563003286044246078),(1443,1612350795918647366),(1446,153937332396051),(1447,3579091739247865479188),(1448,1720568578346590287),(1449,1035950524204638342),(1450,270245117116448776),(1451,1837662169597747281),(1452,210014908588079),(1455,175926222889001),(1456,9445818447610508075117),(1457,8120352788),(1459,5192923322690939281009715032956948),(1461,1585329197751697485),(1462,1585329197751640141),(1463,210013029621791),(1464,1788082989398564895),(1465,10000343161),(1466,3542180230654153293840),(1467,10478165009568131923988),(1470,4132476041012858945552),(1471,2140029502325107515398),(1473,127008492937429),(1475,119861197504711),(1476,1720568579890094159),(1477,3099395315889243996164),(1478,3099395315889445421062),(1479,1612345298024325127),(1481,9335178533710866424028),(1483,153937332477957),(1486,841829755485587614731245502468),(1487,77380587588826833874542796),(1489,1153058408100200617),(1491,7969961825925885845636),(1492,210022760923230),(1493,7268863942938726662278),(1494,1603340847884836932),(1498,945882304118190878174726176798),(1501,1531274456545288211),(1502,193520556802079),(1503,66526963793951),(1504,8560329700476840444040),(1505,68725315903553),(1506,8892371093803612373128),(1507,106114751266832),(1508,16175022289),(1509,9445872508951535780027),(1510,1134993975838253151),(1511,74357129233564152391516306),(1513,222657614962764),(1514,9445872513900143747292),(1516,1121517267924459668),(1517,34156176249234388490338350),(1518,13134568224772871299149),(1519,3579091739247865643028),(1520,77379554481080115717046431),(1521,16711884896),(1522,68727597703262),(1523,626467786025566774630070681732),(1524,4169459609949858037808),(1525,972895727683428447),(1526,1720437186975457367),(1527,66526963810389),(1529,37782510954696409709248534),(1530,34154552764596573671055366),(1531,68915560935102388437680260),(1532,9187550532977523703905),(1533,1121526065091354820),(1534,9076770979996407218326),(1536,1720435537103675423),(1537,1720437186371412047),(1538,125908847091925),(1539,136904567349432),(1540,1031445275444158674),(1541,1031448024491663570),(1543,9445872506202488479932),(1544,9445818463007429894320),(1546,1603340847884836900),(1547,3579091739248268337174),(1549,68727597809726),(1550,8302025743298712838329),(1552,1531276106215890964),(1554,990910679573217413),(1555,18790916118),(1557,1932095923027591238),(1558,9445818456959444811991),(1561,1013430876867518624),(1563,1031443076219551892),(1564,8560329700476840345736),(1565,11363649242107861958661),(1567,9076770979996205965462),(1568,1121518367436087446),(1571,1153058409375654104),(1572,140754200355032),(1575,9335174021313602404500),(1576,972894631594926228),(1578,1044961022799421573),(1579,1153058409979633880),(1580,1153058409308528856),(1582,1080994217999245484),(1585,9335137996365948010660),(1587,12080816263),(1588,139102651064525),(1589,972895730904850567),(1590,1130525566757953671),(1591,123709487833223),(1592,563016481458937918),(1594,1031443076219043987),(1595,1040457421158686884),(1599,623994323909329235073576706212),(1600,250091696365813768841123405844),(1601,1121523315305283753),(1602,13577312605486631624745),(1604,495449291633590334),(1608,1085493418707820751),(1610,8228220748206714683528),(1611,9076798003793396162710),(1612,68727597662261),(1614,131407076245681),(1616,8892375602351109079176),(1617,14020088505352482988085),(1620,1441220604597878837),(1622,3320805789321354469380),(1624,1333122117302255623),(1625,9445854497302006997205),(1627,108209708004949294739423238),(1628,15101280465),(1629,6247705145132758223098010373619716),(1631,107599010140683813456879657),(1632,8120868886),(1633,8120336392),(1635,3579082728198776283156),(1636,153934379515921),(1638,1153058409174278328),(1639,125908511531156),(1640,4706086072895540253909463344054357),(1641,1720497661390233703),(1643,1720443784515035223),(1648,1044953866242154565),(1649,9335174032858474356920),(1650,175926223011871),(1651,9445818456959310536864),(1655,1616859344019447902),(1658,188022327394323),(1660,9445818456959444811989),(1663,31133160660864922755940356),(1665,1585320401255948368),(1666,1657386790648406055),(1669,1153058409375268966),(1670,7464233777429770628539699872514124),(1671,999917878961578119),(1675,16712015972),(1676,1720563081526566943),(1678,3505273228957730586668),(1679,1387155418501308469),(1681,193520556818509),(1682,9335174030110970544343),(1683,16712130662),(1684,1121523865061097574),(1688,11363649242107862130708),(1689,1697924137312157775),(1691,105565801316527),(1692,8560329705974398263431),(1694,188022327492639),(1696,18791718965),(1698,1720443784716410942),(1700,111225344832632834018902053),(1705,1603336999258267693),(1707,68725181521973),(1708,31131795439656287464644612),(1709,563003285440045109),(1710,1112492474403037348),(1711,8892344070555439538312),(1715,6896266878942124191754822730432516),(1717,2535603291982257610035363467460649),(1718,4612194981816908169281),(1721,68727597703221),(1722,1387177408666705956),(1723,1720442134777831503),(1724,153935184994309),(1727,13134536697925339521029),(1732,210014103412795),(1735,841827035181132526543010054148),(1737,1657386791655301168),(1740,10920756244804012417032),(1741,1711436585126060123),(1743,224855966539780),(1744,27203708975711765798461486),(1745,1720443784716410974),(1748,13909408048608216727629),(1749,222105711403052),(1752,1612356293946564646),(1755,1837662169597747294),(1756,1612345298024652847),(1759,1333104525116211207),(1760,1261055727171174407),(1768,15237452008780970213426),(1771,14094852772111974023247),(1772,210015110160455),(1775,11363487112520941248532),(1777,1112516666678870180),(1778,11363649248705133223956),(1783,1139543212245418148),(1784,841829452995864751357164568580),(1786,7261375016049396473581712483434500),(1788,1387137825308483604),(1790,1819489987679658030),(1793,9445818463006959730857),(1796,153937466794015),(1797,106113677393950),(1799,9445818464106471358633),(1801,42540184500304883287636205883685912752),(1803,1008875041712513077)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2693899 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7cc1f9860f0845 0x17e4007852f065a 0x14dc2758d39159a 0x15744268bf90336) (w 0x14241c185890cca 0x316429b84eb0b06 0x1572053c0a1029e 0x29c0c580a100fe)) (q (w 0x212a0cdc4eb159a 0x280c40986370202 0x1a5c39187eb19ca 0xa8430e825b12ba) (w 0x16340cd88570cf2 0x4ec0aa818b0a56 0x2844248a27014e 0x14dc27585f910a6))) (q (q (w 0x211c13a883518b2 0x212a050cacd04ee 0x1c1c19b88cd19ae 0x8f41248255001e) (w 0x18ac1f68a970bee 0x1c6c291813b0316 0x17042cf88490a12 0xa845fc8d5b0b1a)) (q (w 0x19bc1fc8857109a 0x211c0a780a10cc6 0x17e413a8277106a 0x2b3462c853709d6) (w 0x215c0d288348143 0x9e2053c84b109a 0x2b3462c80a70ce6 0x2c0c55440a78142)))) (q (q (q (w 0xf7c139884710ae 0x212c56680a71092 0x98c07f8bfa8203 0x17e4480831118aa) (w 0x404566853709d6 0x29e0508043014e 0x2841fa80430ab9 0x28ec1b34043814e)) (q (w 0xc444f083e10143 0x213429b866309d6 0x212462c80a70cca 0x10e42ae40438086) (w 0x3fe02180a7887e 0x20d2080cbe30085 0x10e4021414f9ab6 0x163424c830e8087))) (q (q (w 0x14dc275810117f2 0x215c30e80431096 0x3fc42b847301fe 0x37f448140438202) (w 0x2bc55340ff841e 0x20543bf410184ae 0x18744ff41558992 0x66e21c8c388317)) (q (w 0x6c633284370689 0x29f20e5c5d914f9 0x237c26441d7933e 0x90e4f3841c83eb) (w 0x1e4c42589d31401 0x9262a285f912e2 0x187412486991069 0x926426849910ae))))) (q (q (q (q (w 0x29c12484391095 0x9dc69442498882 0x97612485450a22 0x215c6418275029d) (w 0x97442688470492 0x195c49d84cc829f 0x1ca43c4816316da 0x123c07886c10d86)) (q (w 0x17c4485842301a2 0xcb4513883502e2 0x17e40a7855d0f26 0x92442985450086) (w 0xfd412e884d108e 0xd5403287fe829f 0x20da0b8c3b70782 0x25a429688130b1a))) (q (q (w 0x30944a2800f02de 0x1e24265845b161a 0xfac35c86c3119a 0xcb40b88b83091e) (w 0x120c2998b0c82df 0xd5418983a506ce 0x5bc07680510336 0x31a45c180d10172)) (q (w 0xbc4258b19065a 0x21342fc854510a6 0x9d441a825d108e 0x9240a788491906) (w 0x9242a28c470cf2 0xfbc18d402f84ba 0x2440148385001e 0x2dc03283d906ae)))) (q (q (q (w 0x1ffc09889ff03f2 0x29f43f5872b0e92 0x187404988130542 0x215c41a884f0ac2) (w 0x320c62382750cca 0x92442980430a8a 0xa6017825d108e 0x212448e823506cd)) (q (w 0xca4196884b151e 0x4c403283d906aa 0x204c39587490ffe 0x187452580930fd6) (w 0x158401482490a8a 0xa844298043109e 0x9744238275106a 0x34a40178ab710ae))) (q (q (w 0xa612485450a22 0x2bba017c37b0f35 0x2ac0d440919606 0x50c4538aa5143a) (w 0x213c3c588248127 0x29fc33c40b78086 0x214c3178029016e 0x24205bc4c30b66)) (q (w 0x19cc42382110c3a 0x18bc2d980b7109a 0x20944298043109e 0x1454640918052) (w 0x11c445986bd0e8a 0x1c8439282a508c2 0x1624c82eb0fea 0x5ac3d481b50d11)))))) (q (q (q (q (q (w 0x1c9445986e90d7a 0x5ac54640b78e42 0x1df436188b3029f 0x1bd437d8db70f12) (w 0xa8c1cc80b7041e 0x1c24c80050526 0x199c42382790422 0x144455b85b3109a)) (q (w 0x213c4298029104a 0x1604888570086 0x211c048c98d10ad 0x10c4278673156e) (w 0x2de21c8c49104a 0x11ac30e87110ecd 0x50c33388570ac2 0x1c41a8279144e))) (q (q (w 0x10e462480b7109a 0x214c01488251096 0x144248043109e 0x29544b28cac816f) (w 0x1b9c42b846b07be 0x187c24888b882df 0x43c02a815e82e3 0x5c459289471b3e)) (q (w 0xa541df83b902de 0x60c5878145147a 0x5162b084f0821f 0x29fc42386e70121) (w 0x1b9c42b83df028a 0x213c0028849016e 0xa441288530086 0x212c235810e800b)))) (q (q (q (w 0x158455a8ab3109a 0x2461088043109e 0x215c05bcab30ab9 0xfd441288470122) (w 0x2de1fa80b68123 0x18745328499145d 0x11ac559884b07be 0x215c2b08a21109a)) (q (w 0x214c0148091016e 0xa60028043109e 0x1401485a31091 0x175c0eb8256800b) (w 0x95a014c2a10bbe 0x1a5c3f480918396 0x2de150876512de 0x266a087c45b1435))) (q (q (w 0x149a0a2c14312ba 0x20d20a2c14508b6 0x22d44ef415f800e 0x26a20b7c561114e) (w 0x315a0b8c29f0172 0x2134002866f17c6 0x29f42af89b28307 0x257434b87230fd6)) (q (w 0x9e20cdc2a10c3a 0x20ec0c68825000e 0x150c5e2830b06ce 0x6140c180431792) (w 0x14f44e384390b5e 0x1e42585f9000a 0x1c25d89f71025 0x61442381831706))))) (q (q (q (q (w 0x14425861d0b5e 0x204c1db80a8800f 0xcb41b184bb1232 0x2612054c84908d6) (w 0x2b7400741a98082 0x6a421485f107e6 0x2f1417f827b097e 0x10c2fc80a91792)) (q (w 0x211c0c184c30a7a 0x10e419685af030a 0x1e00380051096 0x1fc5e4818d1789) (w 0x185c2f883f102e6 0xcb400384250846 0x14f42fc884b0872 0x25544234007800a))) (q (q (w 0x126430e85af030a 0x1e0028183000e 0x1c42b80a70d55 0x161440b4005800a) (w 0xe5c35240079ab6 0x32a4494889e8087 0x2a60ea858a80ff 0x5ce12380c904d9)) (q (w 0x60e1f58433080d 0x2bb20c6ca9b14c9 0x32e401241a995ba 0x22c0e480708397) (w 0x2f0c42b4071811e 0x118460b408b8dce 0x16542e2408f8922 0x75614889088393)))) (q (q (q (w 0x75e664889d0f61 0x241211ac2751069 0x21241888c0b0be2 0x18e42af845b08f2) (w 0x2a443f888b514fa 0x214c4ba88470c3a 0x1427a883510a2 0xa9c52542498dc6)) (q (w 0x202a12ec847109e 0x2142139c0650e92 0x9743ef88cd1b46 0x123c42b82490dc6) (w 0x292a124c853000a 0x12dc43c425d919e 0xdb40e2427b9032 0x1e3a0e2c5bb0b7e))) (q (q (w 0x21242438c0b0e2a 0x179c2fd884b0dce 0x156c22086110bc6 0x16b2124c2490cca) (w 0x65c09b8e0f0972 0x34dc5a98d5f00ca 0x10243288ce718ce 0x15f418d4295890e)) (q (w 0x1845c98bd51942 0x71c19c84d30012 0x179c14a89f30756 0x349430885e30bca) (w 0x249c57e8557000a 0x211a0e3c66f0882 0x14140ce81f90316 0x20d40e388570abe))))))) (q (q (q (q (q (q (w 0x1342ab8ca1124e 0x110433780610fb6 0x13612485af030a 0x1342e9818f0a11) (w 0x17941eb8afd0636 0x3284004866f0c22 0x9242ab844100c2 0x174c0f7898e809b)) (q (w 0x1341868383122e 0x140308ca10fb6 0xf5c220866f0aae 0x9242d78185038e) (w 0x1874096865a809b 0x215c4938835091e 0x19bc2d78185038e 0x157c42384410492))) (q (q (w 0x65c7078c110b1a 0x140268b530fb6 0x256c57e85af030a 0x110412485570cde) (w 0x6b42c58c10809b 0x27e44c7812d83de 0x32820c7c3d71232 0xf5c2e88917032e)) (q (w 0x65c09685ac832f 0xeac48e80610eaa 0x27ec39a85e716a6 0x2bf40e3804d14d2) (w 0x19bc2ab80050882 0x13612485af030a 0x1e2034c06910b5 0x11fc5c340798cca)))) (q (q (q (w 0x3243e3412d94c2 0x15ec1ab419784ea 0x202c09883d909b6 0x16e20e3c2731036) (w 0x163c6b68bad19c2 0x2dc3f28795038e 0x158456587490052 0x33943dd861d0182)) (q (w 0x1362014c2a10e46 0x7ac1eb818f0eda 0x11042ad80050cde 0xb3c36f8ce4816f) (w 0xfcc0708426838f 0x4c408784da83d7 0x222087c44107b2 0xe441ce814b002e))) (q (q (w 0x96c455835f0daa 0x1ab437d86f5121a 0xb34466895d116a 0x1c9c2b485670592) (w 0x62c17387210e46 0x43c3ff82150e92 0x5e42c781c71026 0x1442882a10182)) (q (w 0x22d4014408990a6 0x1404488531596 0x1874220855b009a 0x4ec50b40298542) (w 0x136412d85e508b6 0xf5c0cd80b70f1a 0x187415080290cde 0x11042ad804d10ae))))) (q (q (q (q (w 0x17ec2ae40298182 0x156c01486650c22 0x1b8c42340298882 0x2f0c42540298052) (w 0x1e4c570885700d2 0x1b8c014883504ea 0x1a633286108053 0x4b2014c0291091)) (q (w 0x2261f58827123a 0x204c3d78b170199 0x14429885113ae 0x1fac3958ce50ab6) (w 0x18bc22082a10bfe 0xebc18e83c70dc6 0x20d4242847f06ce 0xa4371804d108e))) (q (q (w 0x5dc11d81a0816f 0xcfc16181cd00e2 0x3c2058bab032e 0x2dc13a8151129a) (w 0x1104371855b000a 0xebc19583c70c5e 0xa4242847f06ce 0x349c4eb885280e3)) (q (w 0x1c426b8cb31022 0x1b8c317855b063a 0x1d243ff40718052 0x1fac39580b790a6) (w 0x33642382a11362 0x214c428826b109d 0x33441a8275048e 0x1940308389001e)))) (q (q (q (w 0xd541a687b5004a 0x33622d855b000a 0xfbc2018839001d 0xf1c066832b00e2) (w 0x1b8c242847f06ce 0x1c62ad80290882 0x21443ff82150e39 0x211c150884f10a6)) (q (w 0x22b41f788351816 0x18c0328061001e 0x43e1908bf4819b 0x275c3ce871d13fa) (w 0x1874317884f13ea 0x32e41ab412d90a6 0x4b20a8c31115ae 0x18bc428884b1606))) (q (q (w 0x211c3718179000a 0x110400280cd02a2 0x1c4371855b0112 0x18c2038c04d0052) (w 0x7e40358e0f1a3a 0x29cc0db81190ffe 0x233443180b90262 0x212c409872b0d96)) (q (w 0xb3c2d287eb0fbe 0x29640cd8639059a 0xf5c30e82a71376 0x249c22d8847106a) (w 0x1c433788c519f2 0xa404484410dc6 0xd9a035c04d0ab6 0x121c03c884106ca)))))) (q (q (q (q (q (w 0xa403588570cca 0x13e2014c441009a 0x213c4fa858f09ce 0xd1a026c85310a2) (w 0x1ae1e8830d0312 0x23643ef83bf140d 0x139c2c785610ece 0x250c39940718c3a)) (q (w 0x35dc038846f098a 0x158430e84e71b46 0x1874235864480e3 0x1c62c7807080f3) (w 0x8342b2814708d1 0x3362ec891a8113 0x2a82096c623061d 0xb420441778bf6))) (q (q (w 0x1ea0c4c6270906 0xfac132407b8b5e 0xd8c5cf41978bf6 0x1c44678a648343) (w 0x68624181a080e3 0xc3a0dbcc090f1d 0x261421241c78bae 0x10ec65c84da839b)) (q (w 0x29bc613421595ae 0xbe2124c7450477 0xda135c60b0942 0x12d445240378936) (w 0x9d61ea898684e7 0x22da123c2471069 0x16f214ac61f08be 0x402161c59716b2)))) (q (q (q (w 0x237414c823f1496 0x6fc55d41018c3a 0xa7605c829c837f 0x20d20a6c14d1069) (w 0x9a441a426784ce 0xae615c883484d3 0x20d2136c26d1069 0x32441a426f84de)) (q (w 0x98613088348193 0x20d2065c0cb1069 0x9c441a426384c6 0x916122883484e3) (w 0x20d215bc2b71069 0x93413c415382a6 0x566126815884f3 0x20d2173ca8b1069))) (q (q (w 0x2b7c41a42f993b2 0xc5e58d883485ff 0x20d218dc8d51069 0x254441a432b929a) (w 0x3f607e8834866f 0x34da19fcd5d1069 0x24d441a4363849a 0xdee1268be686cb)) (q (w 0x20d21c2cc551069 0xafc41a40fb81f6 0x3a60748834857f 0x20d21cbc24d0a65) (w 0x1d8441a4399915a 0xeae5fb8834873b 0x20d21ecc8871069 0x2a1441a43e19296))))) (q (q (q (q (w 0xfe6126884487e3 0x284a0abc1571069 0x9346334403849a 0x108e1268b1e883b) (w 0x20a20b9c1731069 0x262461d424d849a 0x5c5224427860a 0x13ac54f44698032)) (q (w 0x31dc275853906f6 0x139c2c7870086f7 0x12b425383a08923 0x126e610864c8743) (w 0x368225cc5db0a35 0x16ec6cd827f16b2 0x1f3c45a86591a66 0x243460d87d50f7e))) (q (q (w 0x18146d487cd119a 0x1de459a44c58c3a 0x134e21a8bc08997 0xcac0ab85f1186d) (w 0xf641a68357008a 0x55e24c8936808b 0xcae1558147105d 0x1c9445986bd029d)) (q (w 0x1d14481814f8e42 0x11c423084990dfe 0x1a0c55187c289e3 0xb246d586f5036a) (w 0xb945af820f15d6 0x126427882a515ce 0x18346918b2089e3 0x1b0c57388cd0f12)))) (q (q (q (w 0x13d61078b5f0d72 0x2a32056c0ad0f85 0x53e056814f09ea 0x2464ae88b50121) (w 0x19f41f7841d0769 0x24720a8cc0b02a2 0x1c2c42844f587d6 0x10d419988508a0b)) (q (w 0x14141b3452387d6 0x14161f5891d0a46 0x149e3f08c25072d 0xe5c215802d06cd) (w 0xfac21a85e3184a 0x10d4293802d89ea 0x149e637848f07d6 0x149c07e8399001d))) (q (q (w 0x99a293c43518de 0x171c04681d3039e 0x1f6c22b804704fa 0xcbc68785e9084a) (w 0x19d41eb84350096 0x19d409b800f011b 0xf5c46b8cf909b6 0x3f4293848f09ea)) (q (w 0x10d41cc83eb080e 0x25f439c8490839f 0x18142b187cd0dee 0x204c25684a715f6) (w 0x298442a884f10a6 0x10442038301039e 0x141460283eb086a 0x3920e7c527091e)))))))) (q (q (q (q (q (q (q (w 0x107401687e1013a 0x73e2478527039e 0x39441f8b870851 0xd9a025c4350096) (w 0xcbc21a842b15ca 0x19d4046813683a7 0x13d41eb8cf909b6 0x10d41f58407184a)) (q (w 0x136408184dc811b 0x13442b41038cee 0x13618083b70a22 0x224444c87ed09fd) (w 0x23946d188568853 0x10a6133813b0852 0x13426c84db05e6 0x3174329810310a6))) (q (q (w 0xc0408281af0516 0x30741778428809b 0x1dc09b802710a6 0xd2c2d481ad03de) (w 0xd9c65c82831866 0x11c046804d08b2 0x3c0e984210082 0x309420387c10602)) (q (w 0x12c2f185e90bf6 0x144460283eb086a 0x9e0e784f50a0a 0xd9c258802d192d) (w 0x341cc809d0856 0x3a006c4f5086a 0x31bc1f58435184a 0x10d4204800d004e)))) (q (q (q (w 0x326442b400d87d6 0x65c42a402790aa 0x34242847f06ce 0x19d41198e02805b) (w 0x4ec41e86048097 0xeaa026c30102e6 0x19d427082ed0096 0x1fac05288468097)) (q (w 0xa3c05486390096 0x204c42b861d009a 0x116c013802d109e 0xf1c0cb800b090e) (w 0x102c66780e10a3a 0x27421a8b87096a 0x121423f83670856 0xccc42883eb001a))) (q (q (w 0x121423f8367086a 0x224a013c3eb001a 0x225c44a888d0ed6 0x215c0c6872c805b) (w 0xc04025c84f10a6 0x333c2058027005a 0x65c2158333013a 0x116c1f5843506ce)) (q (w 0x34242847f090e 0xd3c68783b4804f 0xfac1888c37009b 0x136202804c80ef) (w 0x102c18080770095 0x1dc026802d07d6 0x2e1c0cb84b50666 0xfac21a83671972))))) (q (q (q (q (w 0x121423f848708b6 0x69a016c027001a 0x18f416882d30bde 0x2094273861d1836) (w 0x2154427881310ae 0x39401880410fb6 0x34243845b0822 0x32441c688d7004e)) (q (w 0x10d4193842b005a 0x234c007404b8a46 0x13619383eb009a 0x3421a804b18de) (w 0x12d401683d7004e 0x2644023804c8097 0x9c006804b0b1a 0x10d425a842b07ae))) (q (q (w 0x3453d802d064e 0x12042448b86801b 0xf5c33a8718804f 0xfcc209402d886a) (w 0x13600a855c8097 0x3442540778822 0x2134052c849011b 0x1de03b88568153)) (q (w 0x1b9c42b40a98152 0x122419d836681c3 0x2bdc17d89570902 0xfd42ae866d1c16) (w 0x211c0548857109a 0xb140ec82cd05a6 0x3960f9810a8153 0x40e4ae88ff02d1)))) (q (q (q (w 0xc342bc854b0a0d 0x4de5bb84ce820b 0x102c01581d102b1 0x17942f38de30a0e) (w 0x5ce5c4894682d3 0x1c7a0c6c25d1a89 0x4cc07441978426 0x69e156885681d3)) (q (w 0x1a420e7c37d0919 0xeea0e8c2ad08e6 0xf2c15841d388c2 0x21fc15688ec84bb) (w 0x2e8c08488991112 0x24144e285c3032a 0xc441eb80510a96 0x2ce40d288988507))) (q (q (w 0x24bc42a428b8b86 0x21341458445032a 0x179408483d71096 0x19c1cb84250506) (w 0x11442418c370042 0xf6c1e4836707da 0xd4c1a6805106fa 0x42622d854b0622)) (q (w 0x1b0c54389b501ed 0x2820cac6070fb2 0x286648831118d2 0x152c18880b90329) (w 0x121c28b419588b6 0xce417889008507 0xa0c084888b058e 0x19d44954283832a)))))) (q (q (q (q (q (w 0x30dc01080668517 0xa2c2708423026a 0xf5c2a5831116a6 0x31d2033c6750eaa) (w 0xa0c3aa800f16e6 0x842118c368517 0xa2c158c31100c6 0xa0e2a582830eaa)) (q (w 0x562145c00d1099 0xa2c14142ef8322 0x27ec42a4195832a 0xac1ab850f0b86) (w 0x333c2a583110042 0xa0c52388548507 0x4ec0754283999e 0x284228848d068e))) (q (q (w 0x1ac0ac42f1801a 0xd1c2a586170356 0x2264178888880d7 0xd1c1ab802300d6) (w 0x114420f848d039e 0x3419680a10506 0x654084854b0622 0x1fac2af8ca280d7)) (q (w 0x218c0c886970b9a 0x19c366886502b2 0xd0c15882c7075a 0x152c18883a30672) (w 0x4ec035810908b6 0x2222050c1951132 0x2841948a7b11da 0x42422d8899055a)))) (q (q (q (w 0x286035819510fe 0xe8c36682ef0b99 0x1cbc5e4802b075a 0x28ec4e185770916) (w 0x4242a583110142 0xae035819510fe 0x2862af81f90315 0x4a43f88a77103d)) (q (w 0x116c26b86910c3a 0x1742094c2ad0172 0x27c43281290142 0x30dc0078067072e) (w 0xac41d782c7075a 0xce444c85f10686 0x271428783a316a6 0x21fc01589011bde))) (q (q (w 0x654084854b0622 0x5a459c402b80d6 0x152c18880290cde 0x15dc33185c88053) (w 0xd0c1d68029058e 0xac00283a30672 0x152c188810900d6 0x4143aa848c8053)) (q (w 0x270c12685f100c2 0x2420e8403186e 0x262a583110052 0x17c41f783190f81) (w 0xc440048407081e 0xf2411140098a96 0xf64007402986ce 0x5fa015c3110012))))) (q (q (q (q (w 0xc6a014c02907a2 0xaa033c3850be2 0x2403383110052 0x2a1c426402b8a96) (w 0xedc22d8ad710aa 0x152c033800f02fe 0xc44004840707b2 0x20aa035c02b07da)) (q (w 0x143a04fc8070496 0x184430b85c304c6 0x3c0bf85e500d6 0xfb461b83d900ce) (w 0xc442a580090056 0x20cc02d8a4c80d7 0x133a050c889101e 0x28404f8857124a))) (q (q (w 0x98c2af85c31266 0x1ac4e2850702a6 0x116c0bf83b707b6 0x3c61b84070156) (w 0xac56b83ed1476 0xc4400483d900ce 0x10ec42640098a96 0xb7c42b402b8012)) (q (w 0x24218884b002a 0x10fc42a402b8056 0xbe2004c0090056 0xbaa015c6491226) (w 0x17c12e40678242 0x3f4064800e80bf 0x6d43e2406b999e 0x105a04fcb07117e)))) (q (q (q (w 0xc7c459897d1506 0x2452050c4970b22 0x22cc46684990b1e 0x962082c0f10d72) (w 0x5ca084c17d1ab2 0x11bc22f81bb0e9e 0x26c453e87130e86 0x1f64395861d0542)) (q (w 0x1f5c3c287cd119a 0x1fac46e41218c0e 0x4a630e86970c6e 0x2dfa0acccb909b1) (w 0x17ec4a94169807e 0x62e124864c82e7 0x163c1618d051b61 0x1efc3e688cd12fa))) (q (q (w 0x294c3e541918faa 0x175439c8700832b 0x6ae354865d0de2 0x6ee5ac81db1b61) (w 0x14520e7c6691859 0x9b2111c40106d6 0x334c51942499452 0x169a126c58f0bae)) (q (w 0x1f343eb897d0f0a 0x31c213425d8b1e 0x98e244895e818f 0x2e2a005c00b0819) (w 0x13f427d80190ac6 0xac66778b468507 0x3fe6bc868901fd 0x36a46c482cd1a39))))))) (q (q (q (q (q (q (w 0x23342c78d451b46 0x1f3c45a8a030f9a 0x12a41cf42c78c3a 0x233445983930b32) (w 0xbc6100816885df 0x212a179c46d1091 0x2d5217cc84900ea 0x3fa17dc0bd00b2)) (q (w 0x1cac36186ef1962 0x71e0e38bde81ff 0xc3606f800300b9 0x22d43ec872b0c7d) (w 0xc663eb87850f9e 0x9a20d1c1a31049 0x54c412426995a2 0xc9e23a882482a7))) (q (q (w 0xa624183890051 0x1aa2194c99d1049 0x6245c3433384fe 0x62619783eb18d2) (w 0xd0e4238b03016d 0x144a1a3c39b0d49 0x7743a5434b8152 0x1cac34b82e5053a)) (q (w 0x2d8c3a187d90066 0x2e414f86071986 0xb9623989da853b 0x8b61eb854b0459) (w 0x212a131c66904c5 0x2e3c079404d809a 0xe4e3e0840a86fb 0x5da1ccc5591049)))) (q (q (q (w 0x10ec3574177886e 0xe7e54780e08737 0x20421d1ca0f01c1 0x243d743ab8012) (w 0xed60068960875b 0x6ea051c0a308a9 0x165c0e441bb83be 0x24615080908393)) (q (w 0xaa0efc61d0e25 0xc7c177402b8c96 0x2fe05f846885df 0xd20a8c43b02a1) (w 0x163c49c403589ce 0x24e04981448777 0x20921e3c5571049 0x8a44124227844e))) (q (q (w 0x5360a688248453 0x209210ec21d1049 0x8cc41242318462 0xf662a888248467) (w 0x20921edc55b1049 0x14ec41243ed8a9a 0x101e2a988248807 0x2092206c5411049)) (q (w 0x9dc41244138a8e 0x9c6138882484ef 0x209210fc21f1049 0x19441241938326) (w 0x186030882480cb 0x2092031c0631049 0x6644124235846a 0x6760ce88248333))))) (q (q (q (q (w 0x56a0bac17902e9 0x5e411c415b82f2 0x9f60bc827c8473 0x14020bcc17904f1) (w 0x117c24a42798176 0x18240a287ce882f 0x181c1108120883b 0x8861c785a08243)) (q (w 0xc6200ecb590039 0xe443e788b51156 0xc663eb8785099e 0x96220fca8d0e89) (w 0x3ce05e80f3002e 0x1352210c5df1acd 0xa7466187d9002e 0xa7605c829f0c0e))) (q (q (w 0xf8e05883e30d11 0x1aec07b80330d65 0x108e04b80c10206 0x4c12985df1221) (w 0x2732009c0170032 0x44c364890f11ea 0x1aec07b80130846 0xbda009c0c10206)) (q (w 0x176c160401984e2 0x50c07183fb0bbe 0x8a410f81b281c7 0x1fdc3d28a228227) (w 0x8a62358ca2843f 0x27a2129c43704e5 0x1584049427388f6 0xe9c0d483308583)))) (q (q (q (w 0x42c29c84eb03e6 0x2e2a0d4c32d0bfa 0x90412c41f38f52 0xa8420e42f7815e) (w 0xcbc0208bfc8663 0x187c09f81c48083 0x2b2c0b785250c42 0x1c8c45a82110ac2)) (q (w 0xa9c59a87270f7e 0xf6c11a8616827f 0x1142f2880282df 0x716188854f125e) (w 0xe9e1ed82770c2d 0x60c523809d0165 0x2762fd83eb14e2 0x1b2059c58f0251))) (q (q (w 0xe5420c406d8532 0xf6c4e341298836 0x1640a089be87f7 0x24346dc867a8833) (w 0x139c557865d05b2 0x51c27d441b8c3a 0xaac2b78a9d0ade 0x59e24c8166883b)) (q (w 0x173a211c4b511cd 0x8e62d687ab0472 0x173a213cadb18c5 0xd42214c3d50b02) (w 0x11fc65c43518966 0x111621d84e109ba 0xcec1c089ad09c5 0xec42604455886a)))))) (q (q (q (q (q (w 0x13841c089f906a2 0x11246e8438194a2 0x11661dc849e88af 0x139c01a8323196d) (w 0x11d61538ace88d3 0x142418085f30491 0x116c29a42498a1e 0x22d451b88c288ff)) (q (w 0x672240c46b11fe 0x14e44f0415d82ba 0x208c3a2419d89d6 0x15405786830d1a) (w 0x1b0c6bc80f516c6 0x1e1420b84590fb2 0x2daa02ac60b0fae 0x31402a446f88de))) (q (q (w 0x1b0c6bc8459082e 0x1f5c3c2846f0fb2 0xdd42b840558c16 0x11ac1148a391646) (w 0xc62062c2a1116a 0x1e141538a0508e6 0xe341b342298fae 0x7960f285a0854f)) (q (w 0x1e0a0eac23f03a9 0x1e243d387f916a2 0x24f40c48ba68633 0x207c2188c69184a) (w 0x11b443983eb0412 0xf1c692418988b6 0xd9c27680a28413 0x30fc6348c050147)))) (q (q (q (w 0x30941f583970f82 0x105e1f5843317b2 0x62400285fb05e6 0x100c284418988b6) (w 0x62423988568807 0x17ec00284168313 0x177c4b1441788b6 0xaea22cc1430d2a)) (q (w 0xc2c051446f8872 0xe5c3e08c3f180a 0x60c2198bd9184a 0x28e2fd800507d6) (w 0x8bc21441839092 0x8e431481b30b5a 0xf541318b9306c6 0x1412983670afa))) (q (q (w 0x562117c1b10cca 0x6c43328437096e 0x2dc42b98c148473 0x1c3435d82050f2e) (w 0x50c6f285031262 0xa7c1678173111e 0x14449881d08ee 0x8e411786650176)) (q (w 0x9ea129c45b05ba 0x25ac167817102e6 0x10442c78159091e 0x10dc0d8866508b6) (w 0x23340ff41718422 0x1c84256813d0bb2 0x1a3c49881d51212 0x27442328477053e))))) (q (q (q (q (w 0x140b8881b059e 0x8e405d82530422 0x11e4426885708b6 0x215c1ed806882e3) (w 0x7fe21b85fb03ab 0x60c23c8171109a 0x215a0b8c18908b6 0x5c442a418388f2)) (q (w 0xd14211836682e3 0x18620c4c66904ea 0x60c435423984ee 0x105c17941838bea) (w 0x9d62fd846e84a7 0x28a129c2531099 0x5a410f427b88b6 0x80c2de4363926e))) (q (q (w 0x94c13d81828407 0x7741b1418390aa 0x1df43c286250aca 0x23c431d871f1912) (w 0x2522129c58f099a 0x60c42a867304ee 0x216423c81d484ef 0x116c21b85fb0146)) (q (w 0x60c42a817104ee 0x345c09a8b6683ab 0x1a442980b91582 0x56425a83670bf6) (w 0x56621b86730362 0x215c05184791091 0x215422d81d502b2 0x5e43f142778306)))) (q (q (q (w 0x11e442c427b90ae 0x2ac21b1c45b0146 0x143c285855f09ca 0x941ab831d0046) (w 0xc744cc4023862a 0x16f40bb84e50f72 0x8c1db8cb91006 0x9621b854f062a)) (q (w 0x75413b836304f5 0x5de0c1885502e2 0x82203dc85500f6 0x215a0eac437045e) (w 0x5dc03d81d506c6 0x5c422d818310aa 0xa6415586f480f7 0x2db45e984c882e3))) (q (q (w 0x1b0c394878902c6 0x1dfc3d841778d82 0xc5dd805d11fe 0xcc34f868b01be) (w 0x23fc05f8d8e8307 0x60c0b1872312ba 0x5dc07b816d0066 0xb3c66341638182)) (q (w 0x5b20b1c0c102c6 0x30408180130d76 0x23fc3b18d308027 0x1274343410392ba) (w 0x283c267865706d6 0x22d43c484010c6a 0x187435d86c311fe 0x5de1678b4e82db))))))))) (q (q (q (q (q (q (q (q (w 0x10d4215883f06cd 0x22845c383b48307 0x75621a8669068a 0x4a013c02715a5) (w 0x20344d84013853e 0x164c2b542098542 0x32142dd83710bba 0x362408c88b11bbe)) (q (w 0x2334363895d0f7e 0x1c84391872712fa 0x3042c7829f166a 0xe9c33c41198422) (w 0xf6c21c85fb13f6 0x1c6038884e845f 0x10e42fd83a7108d 0x2e1c1d2882684ef))) (q (q (w 0x301451d848b1456 0x10e41f587150622 0x1eb424580a284f7 0x28e1f584390bf6) (w 0x27b43b9829105e1 0x12841678039167e 0x28c42788130112 0x21442c783db04f6)) (q (w 0x58c4244039800a 0x1ec426803902c7 0x213201cc41110aa 0x104401c822f02c6) (w 0xe603d885504ee 0x1ffc07cc06501f1 0x95c2ef83ff0602 0x1a5c39587490182)))) (q (q (q (w 0x26c43f2890f0fd6 0xf6c03488570542 0x9dc01c800d1092 0x215421c85fb00f6) (w 0x199c0bc403990a6 0x5e2034c6170c22 0x17ec60382bb0ce6 0x1442841638872)) (q (w 0x153c13d8856845f 0xfac04e839284ef 0x176447e8790813b 0x274180869513c6) (w 0x6841b38c3f0016 0x211c40986670942 0x28c1f584c30bf6 0x214c2c784390e2a))) (q (q (w 0x9dc427885707d6 0x124422882a68017 0x202418e8739104e 0x1bbc4be8cb1168e) (w 0xc044f1879b0f22 0x2ac3af8bd918a2 0x9dc42781430016 0x214c21c841107d6)) (q (w 0x17ec21c80688017 0x3202034c8570a9e 0xc14574824d1ab2 0x11643cf87f10aca) (w 0x163c424810301c6 0x213c11785fb013b 0x30442440e38872 0x2c03480e3049b))))) (q (q (q (q (w 0x37d2005c853045e 0x90409e81410f3e 0x3ac0e885dd047e 0x1c466780ab1346) (w 0x214c11784110b1e 0x21240d3828880d3 0x2e00580690c5e 0x60c13287190095)) (q (w 0xd1424487c91972 0x17ec423884d02b2 0x2c47088570872 0x27d46b5884e8097) (w 0x8bc2c7884d02c6 0x2c025861d10a6 0x2e01c885500f6 0x12e5a1875910ad))) (q (q (w 0x28c42480c10139 0x215c59f884f1026 0x5e41048211180e 0x17ec002885310a2) (w 0xe403d82dd0872 0x21aa034c00b10aa 0x199413d88850232 0xaec27780050c5e)) (q (w 0x1c62a785fb0872 0x1c442b82a114b5 0x12c42740718422 0x1c416e8179109a) (w 0xe421c85fb00f6 0x214c005806910aa 0xe659f88128017 0x12e4248e1710ad)))) (q (q (q (w 0x1a61e3895b1099 0x1c64378d5b112d 0x16bc04ec185108d 0x38e42a800b0147) (w 0x1f4a075c8bd10ad 0xf440d785cd05fa 0x2e1c316858d0246 0x2ff441685211372)) (q (w 0x34401e803b1882 0x8f402985f701da 0x1a5c00e82570e96 0x1fac2738149028e) (w 0x26c43a7884f134e 0xbac0ee81f90c3a 0x1aec3cf87f11952 0x15542d786910e46))) (q (q (w 0x22f4428800909da 0x10e407582a1000a 0x3a01dc5fb07d6 0x3144189848d1062) (w 0xec055875f17b2 0x10e445e85fb12d2 0x204a01dc3eb0986 0xee01d80eb0b0a)) (q (w 0xfe45e681771041 0x12a003c00710ea 0x1a445e84c30076 0x15540bc89c68077) (w 0xf62d781850bf6 0x4c43a404b8076 0x46c02588bd0822 0x6042ee837c8027)))))) (q (q (q (q (q (w 0x2e44d382570e9a 0x1a5c4be82eb040a 0x1f7c166872b0d86 0x26c430e89bb0fd6) (w 0x1c401d80130542 0x1c02588bd000a 0x21aa003c8bd0096 0x215c01e88d71436)) (q (w 0x1ec071803b000e 0x1e42a800b117a 0x2e18f84a9139d 0x4e1b9836d09f1) (w 0x11f201dcdbf0649 0xde4009403d8dfa 0x111c24c803c8027 0x2e450a403d81c2))) (q (q (w 0x12e00986ff053e 0x8fc574875d16fd 0xc8439587410f42 0xac43fc87f10fe6) (w 0x12c311844917da 0x139c0098089007a 0x175c61540138b1e 0x168201ec2b1043e)) (q (w 0x2334252889f1526 0x100a025c4a31166 0xa7c535406989d6 0x2841dc88f680e3) (w 0x2421d838080f7 0x19a044c67507ae 0x133469185b70c1a 0x1c3c4ae87850e46)))) (q (q (q (w 0xb34164896d0e0e 0x1a22033c29f0416 0x50c06240a180ae 0x5543bf81dd040a) (w 0x11ac1d189f10fea 0x214a062c0e10542 0x1c42540e38ede 0x3b60a082fa81d7)) (q (w 0x55c07b817d04b5 0x1e243be86c30d2e 0x29740768d9f1b6e 0x157c50f40ed8172) (w 0x74c32886550c36 0x7840ab411988b6 0x13240fa877d0b42 0xaa408280d90232))) (q (q (w 0x1ec076828f052e 0x2e4423866706d2 0x215400288510b1e 0x46638a81b6820b) (w 0x33626480cd061d 0x29a42f185e70231 0x103c1f787c08233 0x1a0c18880110fa6)) (q (w 0x1ec0098745109e 0x384424800510a2 0x118422d8857014e 0x2b406d80cd08e2) (w 0x41414f807101da 0x214442b80a70b1e 0x126442a80050172 0x3ac0d2885301d6))))) (q (q (q (q (w 0x4e1ed82388023 0x23ea008c0111099 0x2122066c4ab1c16 0x12a42e240ed873e) (w 0x157c10982e0820b 0x345c60787ff0b1e 0x5e4176813510a2 0x138c5088665000a)) (q (w 0x153c1ed81a11972 0x121c3a981190156 0x1b9c22088531092 0x215c33280071096) (w 0x4a091c01110aa 0x4e42384410ce6 0xeac15d413d90aa 0xeac65941418882))) (q (q (w 0x32fa0aacd17109e 0x19cc0aa8143005e 0xbe317822f108e 0xbc076c2ad01d9) (w 0x215409e80eb10a6 0x2da017c1230022 0x116c07c86910e46 0x1d2a07cc1510622)) (q (w 0x1d744eb80b30642 0x2440a487230f3e 0x213c2b0882f0656 0x18bc05c885101f2) (w 0x1407582dd055a 0x21541ed80110882 0x3aa048c02f0246 0x214c091809101da)))) (q (q (q (w 0x2ce6ab88708123 0x3b6003878710d1 0x153c265845b02a1 0x1c05c887901f3) (w 0x4f63ac82ad10aa 0x1444680b901f1 0x2ae207cc759055a 0x16942ee824119fe)) (q (w 0x119c23d897d12ba 0x106426587210e46 0x84415680b914e6 0x215409e80f902af) (w 0x244091802f0022 0x146ab886e81f3 0x84407c80ed02ae 0x2154048802f0246))) (q (q (w 0x8434987c081db 0xd5c1d68367075e 0x134426b84850f6a 0xc440a081511972) (w 0x86220854f15ae 0x11ec391874f155d 0x269c0a2863708ce 0x223c0a18de5046e)) (q (w 0x187454c881d0042 0x224c156862f0882 0x21f405980b9000a 0x48c017809101da) (w 0x1e0088855000e 0x4651d805f06cd 0x3a010c3cb06cd 0x2aea017c06300c2))))))) (q (q (q (q (q (q (w 0x1efc6d18bed020a 0x17e3ef87e7119a 0x18e42a80a3000d 0x2465ea85eb18c5) (w 0x2e403880db00cd 0x16bc24c8009109e 0x18c42680eb000e 0x121c47140679092)) (q (w 0x70c40940719966 0xf5c67c8be1091e 0x19442be80ab051e 0x18c2438071189e) (w 0x10f465985e70bc6 0x1c60038855078e 0x1a4439186bb0431 0x1b422d82410292))) (q (q (w 0x2f842d2825b050a 0xf5c0aa891d0336 0x2a6440980b90b5e 0x3ac03888570542) (w 0xf1c65985e700c6 0x21240038855087a 0x28fc070406780ce 0x19e033806301d6)) (q (w 0x198c337825f10ad 0x2154075800700ce 0xd44563836680cf 0x1c621e885d0966) (w 0x38442b8a111091 0x8bc42a40a3909a 0xa541668b208167 0x22ec20e87f90632)))) (q (q (q (w 0x3fc150861d00fe 0x50c27388571152 0x24499884f0cc6 0x16bc24c80c51092) (w 0x2cc42a80eb000e 0x19c03182dd02f2 0x1fc57e884c80ff 0x19c03182dd02f2)) (q (w 0x1d32003c855000e 0x5fc19c406383be 0x6e41d44067869a 0x1d0468183e880ff) (w 0x2ce0a586d109d2 0x1a062cd73000d 0x366428940eb853a 0x10b444b40ed83fa))) (q (q (w 0x3fe2fe885081f3 0x96a082c3950935 0x146a091c8c1037e 0x48a09ec51902d2) (w 0x1a0a03fc58f00fe 0x1682091c6dd08ba 0x1b4638838f158a 0x1a44274141800e)) (q (w 0xd1c60d406990a2 0x26da0a2c5a115aa 0x227a0a8c2ab0ade 0x1b42d08c1b068e) (w 0x22d43ec8697071e 0x181c3e688cd0f9e 0xfb42134155800e 0x10bc243818882af))))) (q (q (q (q (w 0x166c1698c1a82b3 0x5a6026885682c7 0x1bbc5ac81e313c9 0x18143e688cd0fb2) (w 0x213a0bbc61d000e 0x42e428884b0216 0x16fa0bcc4570991 0x2f4c506821716ae)) (q (w 0x1efc3eb87850ad6 0x1be4003860b0faa 0x282437887030df6 0x1c30587d70f0a) (w 0x2c945e9817882fb 0x1b5c36c83bf09d2 0x2bc0a580b30da2 0x347c12a82570036))) (q (q (w 0xa5c312823f0d2e 0x1f343e787d902fa 0x1c30587d70f0a 0x2be3fe86e48037) (w 0x251c53786231769 0x21c1de8a6d01ea 0x15ac2dc85bb042e 0x1f3446687d90d86)) (q (w 0x1c30587d50f7e 0x1bc438b87030dea 0xb542578660810f 0x15c10b80ae8167) (w 0x2cc6138cc314de 0x1634043835906b6 0x1c0c38b80b90216 0x1bec37886f50ef6)))) (q (q (q (w 0x1f3446687d90d86 0x1c30587d50f7e 0xccc46d401b8036 0x6c11f810b0b1a) (w 0x1f3446687d90d2e 0xc3200dc0070c16 0x343434e86b10782 0x42c2d5838d0e8a)) (q (w 0x300202bc0330b5e 0x15c66140878942 0x2e404a8a090c1a 0x1f543df87d70f0a) (w 0x233404380070c16 0x764003860b0f9a 0x3ca02bc01b0b2e 0x52c001800101be))) (q (q (w 0x1ddc3bd86d30d6e 0x2bcc66140af895e 0x2bc61380d301ae 0x1a5c36180b904b2) (w 0xe34003860b0fb2 0x188c330810b0b56 0x15c1a580a90bb2 0x16bc00d81d90b2e)) (q (w 0x1c30587cd119a 0x15e27987408037 0x2be11f829704ad 0x1bec37c8bd31b6d) (w 0x2ce05c8a09015e 0x1f6434b87d70f0a 0x14fa069c0070c16 0x260c5ed8283094e)))))) (q (q (q (q (q (w 0x1c240a480c70bba 0x1b0c00180011876 0x229c47f87d90d2e 0x182c3e688cd0f9e) (w 0x25c3414001800e 0x299c02980950222 0xddc1b585bf042e 0x1f6436586c306e6)) (q (w 0x1c30587d50f7e 0x2f6c25787810172 0x23343e788a7128e 0x1c0c37d877b0f9a) (w 0x2bc37a823b0de2 0x1f6436186970172 0x330a001c0070c16 0x1c04a80c78066))) (q (q (w 0x15c12c40d78172 0x15e3ec86970f9e 0x15c2ee824f09f9 0x85c03785bf022e) (w 0x229c3ec86cb0786 0x1be3ea87bf0f9e 0x21412080570b7d 0x14c08886830106)) (q (w 0x113c183806f14ce 0x197c610844d088e 0x4001835b0c46 0x1f3c47f86cb0d86) (w 0x1f543df87cd119a 0x1bec3ab87370dea 0x1c0c37c868b0d4e 0x1a5c05c80af0de2)))) (q (q (q (w 0x6003860b0fb2 0x8ec49185dd1875 0x2bc37a80010b42 0x1f6434b86c30172) (w 0x1c30587cf114e 0x1b0c06380f08003 0x2001c60b0fb2 0x15e069801b0b2a)) (q (w 0x1a0c23e80970221 0x14c041809507fa 0x85c2dc8a6709ee 0x364c1c880c304b2) (w 0x197433085d90bae 0x1f6436586970d86 0x1f3446687cf11fe 0x1c30587d50f7e))) (q (q (w 0x248a037c35d06b2 0xe8411d865b0baa 0x1dd4381806f0b42 0xd6437d86f10dea) (w 0x1a5c3618001015e 0x23343e788a70fb2 0x2e4003860b0f9a 0x600d80d300ae)) (q (w 0x17202bc3c10405 0xd7c2ec86a11876 0x1f6434b84430a26 0xc3202ec7cd119a) (w 0x16f459286a10d6e 0x330c06b805d03ba 0x1f5c3c280950c1a 0x15c3e688cd010e))))) (q (q (q (q (w 0x1f543df85970aea 0x2e402bc0070c16 0x21245c1885080bb 0xe442dc84f707fa) (w 0x16e2037c48f1096 0x1f3c453856317ba 0x62a041c7d50f7e 0x1b0c61d825900de)) (q (w 0x1f3c47f87d90d2e 0x1c30587d50f7e 0x198404180b90036 0x17642ea85d70c46) (w 0x165c02e834b0152 0x1f34466801b0002 0x134a000c0070c16 0x6e209870b1972))) (q (q (w 0x2c62000c0eb0001 0x2144003884b024e 0x7c376405d9092 0x35c4de8a87016a) (w 0x1b0c13c846d0cfe 0x1e143e788ff0fb2 0x304003860b0fae 0x384a02ec05d003f)) (q (w 0x211c22982330d46 0x213421a800d07ae 0x212c428840d065a 0x3ac000885300ba) (w 0x2ef405a86b28003 0x3dc019846d017e 0x1a5c36180b9184e 0x1e143e788ff0fb2)))) (q (q (q (w 0x17600386070fae 0x52c1fe84770611 0x1acc17b809b016a 0x3c407b8033017e) (w 0x1dc003406f8182 0x1a000c0010107 0x2e458c80d116c6 0xc041bd884e810b)) (q (w 0x4ec0a38849163a 0x1a5c3e782a904b6 0x214400386070fb2 0x44288085049a) (w 0x1cbc425400190ae 0x216003800101f2 0x404280831101 0x20e6a08b188003))) (q (q (w 0xee41208d311681 0x25ec04385bd0d66 0x18346bc81fd0b2e 0x309c0598a0901ae) (w 0x23343ec86970d86 0x1efc3eb87850f9a 0x21600386070faa 0x104402ec05d1091)) (q (w 0x861e98020810f 0x213c09d830106f5 0x23fc08183870802 0x213a061c0c10f9e) (w 0xe2c1e7819d0a06 0x2134061866d08b6 0x1f6436187cf108e 0x20c04388490182)))))))) (q (q (q (q (q (q (w 0x1c30387d90d86 0x21e10786f28107 0x442880eb0105 0x6003816910ae) (w 0x6ec02b85e112f5 0x183403f80b30322 0x1f6434b80b91412 0x1e143e688cd12fa)) (q (w 0x181c3ea87bf0fae 0x251a02bc001000e 0xbdc0a381d3026e 0x1e0c49186b3012e) (w 0x1b2c08d884f09ce 0x1f344be87cf114e 0x1a5c05787d70f0a 0x309c05c80f70066))) (q (q (w 0x1c30387d90d86 0x8ec238874480ff 0x2ba2041c60d177a 0x211c2cd823302ba) (w 0x204c17b807f0276 0x1e0c49180830d66 0x183407b80510066 0x1a5c36180b9184e)) (q (w 0x25f43e788a70fb2 0x181c3eb87850f9a 0x2442784e70732 0x402b800710a6) (w 0x15e003807700ba 0x1a5c05c8df90109 0x5402b86070fb2 0x8fc10d405d800e)))) (q (q (q (w 0x354c6648d310376 0xdd43a38b8d03e6 0x139c65882f7182a 0x24427814313c6) (w 0x1bbc361805d10a6 0x1f3c45387d90d2e 0x181c3e688cd12fa 0x1c000805707ea)) (q (w 0x15c00f884880af 0x414330401f81d6 0x2ba416c8b7f0152 0x11dc0de8aaf00de) (w 0xbdc05a825708ca 0x23344be86b30482 0xc04a80af0f9a 0x1b0c06080f7017e))) (q (q (w 0x1f3c47f87d90d2e 0x292202bc0070c0e 0x176060842101ba 0x2ba433080a902c9) (w 0x1742348599095a 0x1a0436b86e10e72 0x2fc02b8b4d0d12 0x1b0c06080f70006)) (q (w 0x1f3c47f87d90d2e 0x181c3e688cd12fa 0xa2c4248411000e 0x147a02bc007009a) (w 0x11dc55789dd0db6 0x26c05a83fd08ca 0x1be42cd851a80bb 0x1746f886890bb6))))) (q (q (q (q (w 0x3dc0018d790212 0x1f3c47f86c3012a 0x37e43e688cd12fa 0x1f6434b80c1015e) (w 0xa2c42480070c0a 0x1760038057009a 0xbdc6ac89d513c9 0x50c2738d7f1a62)) (q (w 0x1b0c6fc80af00ba 0x229c3ec86970dde 0x18143e6897d0f9e 0x13414588490182) (w 0xaf2026c00700ae 0x15e2cd81610152 0x6000801f0099 0x3dc00180d50141))) (q (q (w 0x442b401f81e2 0x11141cd83508003 0x314000404d8876 0x1be036822080bb) (w 0xd7c0b8845f0fa1 0x1bc05e87c50d06 0xdc0b5889f098e 0x35dc58984990242)) (q (w 0x1f6434b861d02ce 0x233445987cf116a 0x181c3eb87850f9a 0x1a5c1c74037800e) (w 0x1fe3e788b50fb2 0x132041c8c701e5 0x72c165404d8266 0x90400b86b2810b)))) (q (q (q (w 0x330c01985a510c6 0x181c3ec869716c6 0x5e05c80070002 0x292c2af813b00d1) (w 0x22d41568863136e 0x181c3ec86970f9e 0x382c2224033800e 0x1d442386751092)) (q (w 0x554549848f109a 0x1c30387cd119a 0x222019c03310a6 0x2e401940699c16) (w 0xce00b805d0002 0x10542ee80f31975 0x1f1437d81411b72 0x1d141af81010daa))) (q (q (w 0x13146d4811d0ac2 0x2fb42c78da311ba 0x1f6434b86c31a8a 0x23344be87cf116a) (w 0x181c3e682ef0c3a 0x11ec64c4089800e 0x21ac00488830836 0x23344be8075000e)) (q (w 0x1b4025808910a6 0x1fc3e687d90d2e 0x217a03ac0070c0e 0x18bc00480690836) (w 0x15b45d6409590a6 0x25442f80979302 0xe6417c800900d2 0x1fc036804b00ea)))))) (q (q (q (w 0x1f6434b84110c5e 0x25f43e788b5114e 0x1c30387cd119a 0x2e404488530c3a) (w 0x17400080170066 0xce0068848802f 0x44268a790149 0x259c003405d80ba)) (q (w 0x5e075801700ba 0x514025856d0835 0x5dc0a880931aea 0x1f6434b81430662) (w 0x23344be87cf116a 0x1a600386070f9a 0x213a031c2a100c5 0x10ec03488530012))) (q (w 0x1a2402c812280d3 0x1bd46a287050256 0x1bbc03786f90df6 0x1b0c6e0806300da) (w 0x18743e788b511ba 0x1cac34b87cd119a 0x16600386070fb2 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1015861),(1,8120336391),(2,2040039),(3,983093),(4,16175112405),(5,4501514517373711433807),(6,15101255893),(8,76472528043444021796937863),(9,136904297676840),(10,139102516093015),(11,434216),(12,77378373754336014173110312),(13,1040455223410229288),(14,945823066383860684443074494480),(15,14943123774126692663313),(16,14631444625),(17,4706086069874848946287184934920240),(18,343046002946020126102029393514684104892464),(19,5132024102819174781987519360303312),(20,5132046386948918418911538841821319),(21,626470506219318860588716105780),(22,1085491219684401311),(23,9799016488),(25,15101255764),(26,1612442605139566599),(27,563006584780415029),(28,5829680090681470099504),(29,98538375230493961503449124),(30,4169428086951623974982),(32,9076770979996406718599),(33,33854018585800178959499308),(34,70126147119328882568233012),(37,124826202971104288818282540),(38,1153045213960741023),(42,37783396483983087184977951),(43,945894393450223561800239407145),(44,2535581005131692761486160212246548),(46,704565),(47,943348093036750805887468568622),(48,9195020328),(49,63477127932411746995665101302867853318),(50,9731907624),(51,70126184012817579743232196),(52,557137397590506072126125318174),(53,1031442526463115316),(54,1387177408666705940),(56,77380440019376194087813279),(57,15089787958355189424134),(59,8322490455),(60,4612194981816639873109),(61,4169428084752600719439),(62,463922444504473607),(63,1697925782552551444),(64,1333127614860394513),(65,846844084489910501952087834629),(66,4706091024355606073637864264482975),(67,792366253086255658372862124063),(69,5839167553),(70,15101239382),(71,53332421566486),(72,77380587593332633129156772),(75,114861087508187283341484109),(76,5111721882547674315206581160149139),(78,16711024704),(79,871594417076475716088646508585),(81,1121497470607294551),(82,15100198996),(83,16980582617),(86,6308945939),(88,222656809050118),(91,1441283831818100796),(100,117107988783156),(101,117107988668468),(102,42539210825770530263624633024814768215),(112,8322211925),(113,1121528263979425889),(114,1080990919531618510),(115,14362591383),(116,8892344059559383654452),(118,115463336795190002339618824),(119,693320779129042011746688204808),(125,9445872508950931791924),(126,118211795263540),(127,16577650790),(134,999917878961758343),(135,2292167327157487853287933605117991),(137,132503634845736),(138,8560262145932203794567),(140,633901773859764866219691933909),(143,14093875488795354456087),(148,1540278906820091926),(150,495449291633688667),(158,886398317388842342966651879464),(159,4612194981816908128297),(162,2535600815799652238282850715402270),(166,95118829191208),(167,14647151695372124430377),(169,125905154768936),(170,309518863507718328894718459924),(171,77380587593330981109792808),(172,9335137992517187461333),(173,1026915284114505769),(175,1026874047126208553),(177,563016480787390495),(180,14362312825),(182,5699666617489553469122008288952340),(183,1121531561641410600),(185,1139547610292166871),(186,126455515504681),(187,563005482315669545),(194,16711688304),(195,14020088513049668362285),(198,4612194981816908103740),(199,42540407629094653273488819960795529420),(201,128104984256552),(202,1441218405574623277),(203,34156213124710336557293585),(204,6789194543930004275240),(207,1927609368179474524),(208,9445872508401713111253),(209,8560118009300698333224),(212,8855477612803086016658),(213,7748766866912326890258617304727596),(216,1139547610023682263),(218,153937466695687),(224,66527768879149),(226,623997044287571267672088182836),(227,4058720597063177510932),(228,4612194986215491715130),(230,67103352950434543929704580),(231,9335137992517187502295),(233,3579087227949844643884),(234,9335137996365679485104),(235,4169401060402500108305),(242,4095465449378181120030),(244,14093821435703147896863),(245,9076798002144061153427),(246,633901471333126026384050061423),(248,14363033724),(255,1121520016702799912),(259,210013029670971),(263,175926222905385),(266,8449622217735689380000),(270,106114751782952),(273,102769025258302657597653012),(275,106114751766568),(276,207266331238465),(277,36573216069578321876271108),(278,1139543212849668321),(280,106114751537192),(281,132504104607784),(282,136901613223976),(289,3579091739247999762454),(290,12550823988),(291,12013690932),(292,6896603643066257636832965005320244),(293,66523205107729),(297,34155954888309353340338216),(302,113945427926764102273908821),(304,103916265185332),(305,1139543211977056444),(306,1108009217821393103),(307,846777896962129972),(308,9334921797192131969076),(309,66526963572767),(310,846774597487591476),(311,846777896022474804),(312,106115287646248),(313,208915598770253),(314,140754200338647),(316,12988039205703236984917),(318,136352328261673),(320,68727597793372),(323,115154353777909426801123369),(338,176478126530639),(345,4169450606049742061616),(346,9445872502353862172860),(347,139100906020916),(348,106115557072948),(351,9445872508950931685428),(352,1032507282617142326724179435561),(353,14094969864054763028527),(355,13909408043659743125569),(363,106115691282591),(365,12819210398),(367,68727597703255),(369,66526963736607),(370,563017030140821564),(371,9445872477611964604468),(375,1860055372493676623),(377,14227873885),(380,14363033721),(383,1022420481855488052),(391,549499634189058140),(395,633901773785977887723682725940),(397,972894631594336308),(403,9187586560124268249128),(404,8892199939422297325608),(409,210014103380027),(410,1121528813736173783),(411,9445872513898734166068),(413,1153045214095073440),(415,1112492474402897972),(416,574473397422916649530787659940),(417,1441290435331358864),(418,9445872500154771898583),(421,115456991115233048730009647),(434,1112492474402766900),(447,11363757328498919055401),(450,1044961022799028276),(452,125359158239381),(453,1261131605151965204),(460,16175145000),(462,1121520016703365172),(477,4169428086949677441055),(482,4612194981814492184624),(487,9335065929424517562561),(492,136904835899432),(493,16712015912),(496,959370087072161844),(497,14943393974161281957892),(498,188022595969046),(502,132506789388328),(504,9335065917328412893236),(507,1130522268155822230),(509,1121531561441165352),(515,15638241320),(518,132506789404712),(521,15638257704),(525,7748766871445798781374069129822252),(527,84628128178813363584049170),(530,999917878962077846),(533,123709488226454),(545,1720437186572705854),(549,37782437136186119910039598),(553,1085494519159070935),(554,9445800442560465469600),(561,37782363340203724858834988),(570,68727597604929),(575,1013428124329844829),(576,15385147560759206051860),(581,139103053717710),(594,188022595969055),(604,1612349146651058214),(610,563016481458995308),(617,8560329705424642769032),(623,9445746396616225054879),(632,3579087232898116845609),(646,4612194981816908365865),(654,999917878962077875),(664,1878056575655616589),(666,1013430876867125393),(686,16980295892),(693,37480722248663321169739820),(696,33853944789819433645621292),(713,13208377720165357707305),(720,2361467000100271521822),(728,292767513970909190),(738,37783101318059662709833774),(762,138552692973661),(777,153941291900948),(778,140754200223928),(801,186925366026322),(812,68727597793340),(836,222652312633348),(838,224851335888900),(843,3547445),(849,1157557610485874752),(852,210014103388219),(858,1153060608666992819),(862,3449113),(865,3547417),(866,1044953874094424145),(871,3547423),(885,3481897),(887,3547433),(890,217707194990636),(891,216060075294796),(892,222105241501740),(893,224854020571180),(901,127008694296791),(910,4612194981816908087344),(911,4169459609949992255536),(917,3547457),(920,9445818460806795624557),(925,3318087),(926,3318097),(930,217709342736460),(935,175930249584699),(937,9335174029560744943764),(951,1121522208880844897),(962,3514721),(974,4612194981816908087334),(977,13245325257006199382081),(980,1333121018260430853),(984,1585329197751697425),(990,37783396483985286208233492),(991,3481969),(996,139103322218702),(997,66524816064572),(1000,68727597662268),(1006,68727597834341),(1009,1139547610023649464),(1015,544997681681383441),(1018,3579091739246523285552),(1021,1026937271394009175),(1025,76171182117838041390915780),(1026,940872212958121493595920220206),(1057,33551012250551835888664620),(1101,66526292115475),(1105,208919893876828),(1107,3416421),(1113,3383639),(1114,3416445),(1117,4612235513113774637133),(1118,139104932995287),(1123,1540282755446104086),(1124,9335174023513430990996),(1126,3383679),(1128,153937332322312),(1131,136905372737751),(1134,14020088513050473570349),(1141,3121473),(1142,563003285909987388),(1143,544988887064780841),(1145,51681409089595),(1151,3416405),(1155,563003285104500784),(1163,633901471333153050184327495877),(1166,123709354033357),(1168,222105711386670),(1174,1531279404817883141),(1182,122609976574111),(1183,1139547611433148629),(1184,1139543212245655728),(1187,3320765255823988736044),(1191,118210855846020),(1194,563017030140936257),(1196,1720437186975481918),(1205,495447640419844144),(1207,3514709),(1209,1139547611097374904),(1211,3449209),(1212,77380587498748243787415740),(1214,3383655),(1215,210013231210558),(1216,1711436586065436741),(1221,4612194985664729186352),(1226,633898146602654646518383493313),(1227,66526158069777),(1232,1441187618913329169),(1234,13578406981846893895725),(1240,208915598639164),(1243,208915598770236),(1248,7969952820926124441736),(1256,175926222913567),(1258,7261795915662864183342369423376388),(1269,1333127614860410897),(1281,14020088513050473668653),(1286,1585329197751713809),(1288,1139547610023633080),(1294,15385071001762416369684),(1298,68727597441086),(1302,1711498158918287452),(1304,66521930014727),(1306,66526963810396),(1309,1139531116745236676),(1313,115465919339359775612452942),(1319,122603936096353),(1323,1531277205324840980),(1327,292768063860949012),(1329,10603913239),(1337,175930249584688),(1338,1008922872884494423),(1343,136902151184436),(1344,9335174023513430991036),(1347,66526963794000),(1348,4169459609949992132625),(1352,1720442135448969310),(1353,210015110283311),(1354,5839167519),(1356,562997786539687967),(1361,27179261958),(1373,1657386792527913008),(1377,1153060609606516845),(1380,77379554463065167451390111),(1383,68727597604924),(1384,139101174472756),(1387,125909182669013),(1388,563017030879158366),(1393,77380587521266241387331744),(1396,1612349146651205670),(1397,18790817797),(1400,1612345298226036774),(1406,136905372737720),(1407,1720443782971269151),(1408,66524815949855),(1409,16911966269),(1412,1720443782971244575),(1414,120960709206164),(1416,1878069770869030957),(1417,1720443783642538031),(1428,208915598639163),(1429,68725987008577),(1430,10330604569976293892127),(1431,1540282755446259743),(1432,945814603091556729631719915551),(1433,238047019040785),(1435,7932901679850289528979),(1436,1153058410315260117),(1442,563003286044246078),(1443,1612350795918647366),(1446,153937332396051),(1455,175926222889001),(1456,9445818447610508075117),(1463,210013029621791),(1464,1788082989398564895),(1466,3542180230654153293840),(1470,4132476041012858945552),(1471,2140029502325107515398),(1475,119861197504711),(1481,9335178533710866424028),(1483,153937332477957),(1486,841829755485587614731245502468),(1492,210022760923230),(1503,66526963793951),(1505,68725315903553),(1507,106114751266832),(1509,9445872508951535780027),(1511,74357129233564152391516306),(1520,77379554481080115717046431),(1522,68727597703262),(1524,4169459609949858037808),(1525,972895727683428447),(1526,1720437186975457367),(1527,66526963810389),(1529,37782510954696409709248534),(1534,9076770979996407218326),(1537,1720437186371412047),(1538,125908847091925),(1539,136904567349432),(1543,9445872506202488479932),(1544,9445818463007429894320),(1558,9445818456959444811991),(1575,9335174021313602404500),(1582,1080994217999245484),(1588,139102651064525),(1589,972895730904850567),(1590,1130525566757953671),(1591,123709487833223),(1599,623994323909329235073576706212),(1602,13577312605486631624745),(1610,8228220748206714683528),(1614,131407076245681),(1628,15101280465),(1632,8120868886),(1633,8120336392),(1636,153934379515921),(1638,1153058409174278328),(1639,125908511531156),(1640,4706086072895540253909463344054357),(1649,9335174032858474356920),(1650,175926223011871),(1658,188022327394323),(1669,1153058409375268966),(1675,16712015972),(1676,1720563081526566943),(1678,3505273228957730586668),(1681,193520556818509),(1683,16712130662),(1694,188022327492639),(1698,1720443784716410942),(1700,111225344832632834018902053),(1718,4612194981816908169281),(1732,210014103412795),(1745,1720443784716410974),(1748,13909408048608216727629),(1749,222105711403052),(1755,1837662169597747294),(1760,1261055727171174407),(1771,14094852772111974023247),(1772,210015110160455),(1777,1112516666678870180),(1796,153937466794015),(1797,106113677393950)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2693899 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x12a402d8da916e9 0x2a4c07685970586 0x1b4031804b00b2 0x1bbc361872b1b82) (w 0x1f3446687d90d2e 0x22d446e87d50f7e 0x187400386070f9e 0x1a416080b900b3)) (q (w 0x130c00386070f9e 0x9444db40698876 0x370452181c90076 0x1cec34487b70642) (w 0xdfc37c86fb1bb2 0xf9c16882d3165e 0x129468c8083118e 0x36469e8b090956))) (q (q (w 0x1bbc361861d00d2 0x1f3c45a87d90d2e 0x181c3e688cd1166 0x1fc031403b800e) (w 0x1a5c361872b1b82 0x181c3e688cd0fb2 0xbe40034063800e 0x1ef402c40698822)) (q (w 0x300c6eb4059800e 0x2e402c406f8952 0x401d806880b3 0x51201dc05d002e) (w 0x5dc50e856d0836 0x1f34466897d0f9e 0x1f6434b806d00fe 0x29d2034c0070c0e)))) (q (q (q (w 0x1d600388830012 0x1d4589803702a9 0x18c025885300d2 0x1f6434b807f00da) (w 0x1c30387cd119a 0x1f643618e090172 0x16401bc0070c0e 0x1e143ec86c3013e)) (q (w 0x1c30380370fae 0x12c02a884c8097 0x17401d8007006e 0x732000c0170002) (w 0xc4c5c384bd18d6 0x2c3420584830916 0x212003c3eb0862 0x10d4209870b065a))) (q (q (w 0xfcc1324017896e 0x10d42fe80e50352 0x1e6348006806f 0x10ec29c88030089) (w 0xee00084eb0622 0x101c197806106a5 0x4188806b0862 0x92c403404b82d2)) (q (w 0x1ac21880ab0022 0x346678c690622 0x75c3ff40558002 0x116c008805510a6) (w 0xc4403584310156 0x246678c69180a 0x5a402588570002 0x411a83268097))))) (q (q (q (q (w 0x153c020835280ab 0x10cc188806b065e 0x2152020c0010bf6 0x106020804b8096) (w 0x54c33483ed0121 0x98454040598002 0x17600088c91422 0x54c1888de307f5)) (q (w 0x18600083d9046a 0xadc5e540638096 0x65c3ff40698002 0x11451d83b70042) (w 0x38c429843f0622 0x21342a784990002 0x212c031800900ba 0x8642b804b0082))) (q (q (w 0x2b5c21d8cb90089 0x1060008311080e 0x204a025c56704e5 0x116c5df8a3517d6) (w 0x212c602806b0862 0x8202ec84d0002 0x176426805d05be 0x116c25b813109b9)) (q (w 0x2c0c67287d11026 0x18bc42383430cee 0x18e30387d90e56 0x15c2020c04100b9) (w 0x1d3c3e8865908f6 0x29cc581820503f6 0x23402e406b8c5e 0x7844f583c280db)))) (q (q (q (w 0x116c59488050586 0x1bdc7058751042a 0x2fb468c8847091e 0x35142c782c71522) (w 0x130c30e804b00de 0x1f3c45a87d90dde 0x1efc3e688cd1166 0x214442986070faa)) (q (w 0x8431780090076 0x2154020806d00ba 0x32e2020c0610077 0xc442a7804515ae) (w 0x241a025c0010076 0x345c1888045076e 0x84401d802109de 0x4020800910a6))) (q (q (w 0x12a020c03b087e 0xec020884d087a 0x18bc21f81c48083 0x24000803b0042) (w 0xec020884714fe 0x8617980098002 0x133c24e80bb0445 0x23fc3c280210992)) (q (w 0x1f643e787d70d86 0x8600488490c0e 0x23fc45a8a2d0491 0xbfc668403b8002) (w 0x67a020c00104de 0x88c5be896f06de 0xabc24040459992 0x12e23686bb02da)))))) (q (q (q (q (q (w 0x1572010c02110a9 0x840048857117a 0x106147804080bb 0x301c425861d11da) (w 0x842a48153046a 0x24424862f0bea 0x124c02240618002 0x255402582e5093a)) (q (w 0x13bc30e80bb1606 0x2124030862f0bea 0x61402e88470012 0x212a022c8530042) (w 0x212c03c804b81c2 0x11411a8c0700bb 0x24424800510a2 0x3a030c0010042))) (q (q (w 0x8c08a806d83d6 0x71c1db87ff091e 0xbcc05d8be903ae 0x29c2fd80390ede) (w 0x2442488570096 0x11403082110a9e 0x8e010800510a2 0x19e403c82751095)) (q (w 0xb7402285af0986 0x1442880091092 0x8e011862f0042 0x301c002805d10a1) (w 0x211c53f80091092 0x401080450046 0x8e00082668043 0xae201cc00114fd)))) (q (q (q (w 0x413640458002 0x186000826e80bb 0x982037c0010191 0x406540758002) (w 0x20e000824680ff 0x2b42042c0010489 0x417340898002 0x24600082fe811b)) (q (w 0xc6a049c001062d 0x40af40958002 0x27e00083368137 0xcfa050c00101f9) (w 0x41b240a78002 0x2ae00083848153 0xafa057c00101f5 0x41ce40b38002))) (q (q (w 0x2e600083e0816b 0x3a205ec00107e1 0x401540bf8002 0x30600082348057) (w 0x9c2061c00102a5 0x413440c58002 0x326000814c818f 0x5ba00cc0010031)) (q (w 0x31fc6f140018002 0x10431c40cb814e 0xf34015404188f2 0x19a402c81570f92) (w 0xea02cc3ed0186 0xee30e88b51146 0x250404681ef0365 0x1a63348069045a))))) (q (q (q (q (w 0x152046c0c115f9 0xea069c5fb086e 0xfb402c885708f2 0x212430387cf0186) (w 0x214c19a88550012 0x214a01dc021109a 0x166010884d00d2 0x1f6439584ef00d5)) (q (w 0x9f402c88570c0e 0xcd442a82dd0076 0x166010884d10a6 0x19d419d84551329) (w 0x2ec309406987ae 0x114c2a58069026a 0x181c3ec86c3108e 0x16401d80091092))) (q (q (w 0x2134429833510aa 0x2a54409403b8042 0x2f0c4238039017e 0x212c17c885710aa) (w 0x24424803b0aba 0xee010884d10a6 0x2420380ab019d 0x24403080230106)) (q (w 0x25f425c864280b3 0x1a63e787cd11fe 0xd02035c0c10fc5 0x14641fe831d0602) (w 0x32a048c5d50bae 0x30c06080550bca 0x6aa02ac441080e 0xb3c256820d0402)))) (q (q (q (w 0x2ae2c781e91602 0x19744ac848f0121 0x163c20384350186 0x25f43e788ff10a2) (w 0xdc30187cd119a 0x34c42a803b0b5e 0x244248021109a 0x10630e80408123)) (q (w 0x10442b808900b1 0x30c0048849018a 0xa8c5bf4041880e 0xc7429a851f016e) (w 0xb3421584250f92 0x244001885701a2 0x12dc05d806301e2 0x211c6c480ab1026))) (q (q (w 0x22d44be88cd0082 0x1f3c3e6872b0d86 0x21442c786030fb2 0xec2d78435006e) (w 0x213406988550822 0x10600488490042 0x215c304817310a9 0xb3c39283c512ee)) (q (w 0x844010884d13a2 0x215a02cc0410076 0x18e300843500c6 0x18bc02b81c10ad5) (w 0x2aec642836f00c6 0x25f446687bf1b12 0x16bc30387cd0faa 0x84416e858f109a))))))) (q (q (q (q (q (q (w 0x5cc012806c80af 0x31bc02b88550bf6 0x84402c8813096e 0x163c020843509de) (w 0x84426803710a2 0x2cb2012c03b0b5e 0x163c30e8da31b52 0x1f3446687d90d86)) (q (w 0xf3c3e482b480af 0x22433680bb0716 0x181c3ec86c310ae 0x2d442a80091092) (w 0x844268025108e 0x58419985a080b3 0x15a402b8069159e 0x233402c8d45098a))) (q (q (w 0x2d442a86070f9a 0x21442c78025108e 0x212401d85af006e 0x8442680410012) (w 0xde10889d0804b 0x213401d85af00a9 0x9417c88550aba 0x2cca020c0210012)) (q (w 0x2fb403e87f90162 0x18d42b385c51a3a 0x17c5018dab08c6 0x8441e282cd0592) (w 0x1561ef861d0016 0x262a02bc2110789 0x18d42b38d1d0786 0x280c6d584630e7a)))) (q (q (q (w 0x15c16682c900be 0x163c30e800b00aa 0x14428804b07be 0xbe442a88491096) (w 0x8440108009004a 0x3332005c0410076 0x2c42386730072 0x213401282f910aa)) (q (w 0x1aa2004c0090042 0x9ac409400b85a2 0x86426884710aa 0x284218810d001d) (w 0x31a4037893d004b 0x8a442b4007800e 0x8442a8607000e 0x2134423884b1092))) (q (q (w 0x1bc03f800e8043 0x1b0c13c884e8077 0x1e143e788ff0fb2 0x213400486070fae) (w 0x21a010c8550042 0x1b0c39582cf032a 0x2bc2020c6070fb2 0x1a340bd873f0646)) (q (w 0xc0c273803509fa 0x1ecc3a2800b0b3a 0x2dc402084ad094e 0x229c01b89d1169a) (w 0x1f34466897d0f9e 0x1cac10786c3172e 0x161a01ac6070fb2 0x22404f86530cd6))))) (q (q (q (q (w 0x325424540378012 0x29c0648037080a 0x2ff421283f70152 0x22405c894f005e) (w 0xca202ac0a1018a 0x8740fb4057818a 0x31b425f81b30762 0xde01b86270c52)) (q (w 0x31411380c90331 0x87409c82f480b3 0xa3420281b30022 0x2f3c28e8c6d0152) (w 0x12402c894f07d6 0xbc050800f00aa 0x22405c8483020e 0x6ca008c007018a))) (q (q (w 0x184042819303ee 0xd541a78389018e 0x122c00883a50762 0x11c4a78007006e) (w 0x3c02a804900b2 0x22405c802f0142 0x62008c009018a 0xde04482330cd6)) (q (w 0x28346db81e700e5 0x1e1409286610886 0x1f343eb86cf119a 0x204c30584a10fb2) (w 0x124162805710a6 0x154008803101a2 0x10c4634802f001e 0x31404480b90142)))) (q (q (q (w 0xedc4e0401190ae 0x12f425d84cd06ce 0xbc4a78025091e 0x2cda012c4310142) (w 0xbe041806f0132 0x181c3eb8785004a 0x441f58431000e 0x2f92003c8490042)) (q (w 0x432008c8130942 0xbc0074025949e 0x18bc0508431004a 0x1c424801107d6) (w 0x2134004809b109a 0x15fc35a8022800f 0x19ac01b82d70192 0x204a007c089018a))) (q (q (w 0x14c077401185c6 0x3fc5ce83dd065a 0x106c4968a5710a2 0x1b0c47f897d119a) (w 0xabc14d853116fa 0x1f342478493093a 0x2b3c54387d90f9e 0x24427860317de)) (q (w 0x1f7442940238b5e 0x215c2fa80bb0046 0x8e004884f07ea 0xb5c20980c90345) (w 0x19412e82f510a2 0x1ffc2ed812f0462 0xbcc05d87b114ae 0x1f3c3eb88ff0f0a)))))) (q (q (q (q (q (w 0x22400788530c16 0x1c1fa80110046 0x1e4268021018a 0x1c42680090135) (w 0x2003c8551096 0x212c000c5fb0872 0x158456c4007800e 0x2404d8006801f)) (q (w 0x199c30a4007909a 0x1dc42a40118072 0xb7c0034021800e 0x255443240238042) (w 0x84012c61d0046 0x215a017c0070932 0xbc42980c112e6 0x1c208804b1092))) (q (q (w 0x1c59588468063 0x2cac00340318062 0x11e2bf815a806f 0x1fd2024cd23083d) (w 0x126410282a309e2 0xb3416486f48097 0x1e144bf804880a7 0x1ca415288cd0d7a)) (q (w 0x1bd410787210e4a 0x12c24c80ad11e6 0x12640a7804b00a6 0x544334049800e) (w 0xc4003804910ca 0x21cc4778858802b 0x1c01880e1002a 0x1c24c8024802b)))) (q (q (q (w 0xa43284015802a 0x11c02e402580ea 0x122c1e4802b0c9e 0xa600480950812) (w 0x17a401480250075 0x24fc4b985e30bce 0x10fc2aa88570cc6 0x5401888530012)) (q (w 0x7c200ac847006e 0x5459580258822 0x210a00ac847000e 0xc3c121827f055e) (w 0x23c5f988bb168a 0xa630e849908e6 0x36413f82af03c9 0xa4476830f168a))) (q (q (w 0x1874011889108e6 0x5416e84990042 0x540c28009000e 0x243fd8890802b) (w 0xa603286c48047 0x94a015c009109d 0x2a241ed87ff0052 0xac01e831d0b1e)) (q (w 0x349c1fd40298932 0x10fc01440318182 0x5401788470062 0x4b44a34029800e) (w 0xb2424c804b03a6 0x1c7c4b583bf059a 0x1ec42384990422 0x1442884990b1e))))) (q (q (q (q (w 0xbc00a80070052 0xc601280068053 0x1e4424403d8052 0x1c06083db1a16) (w 0x18bc33c8029005e 0xa600a85af007a 0xdc42f850d10c1 0xbc002803d0052)) (q (w 0x2400a80070932 0x199c0498ce28053 0x8401c88570112 0x2401480150b5e) (w 0x1874007802a8043 0x5400384990042 0x8a014c0310043 0xa430e8499001e))) (q (q (w 0x8e00380150042 0x2443680791119 0x18740118005001e 0x126400a80210052) (w 0xc92003c84d000e 0x3541f38cf50252 0x9c616400f836a 0x19a421a83d70732)) (q (w 0x2ba00ac00902b2 0x44c010c4b50f92 0x102011c1d5002a 0xb6c00c4027840e) (w 0xcc0034019808a 0xe640ea88568053 0x19a40108014805f 0x1c017811310ae)))) (q (q (q (w 0x233401a8026802b 0xe2a010c6050f9a 0x9e0e787c90176 0x215c01384b71025) (w 0x1c01480150042 0xac30287d90d86 0x863348022802b 0x11d4011c0a5000d)) (q (w 0x1cc41404015802a 0x1c33a84790466 0x1c1eb8399108e 0x841198866804f) (w 0x2ea2010c399005e 0x2e4c2e7861b091e 0x73c059857d044a 0xe2c40087c906ce))) (q (q (w 0xf5c1a280bb132e 0x1b0c4338007086a 0x18143e688cd0fb2 0x8600380210d46) (w 0x2ec131838b079d 0x1f6436188570112 0x8c01080070c0a 0x544234021802a)) (q (w 0x8400a80268053 0x2d8408f40158046 0x265c6608281178e 0xf5c016881308f2) (w 0x19d430287cd119a 0x840148015000e 0x56429884b0046 0x8600388d710a9)))))))) (q (q (q (q (q (q (w 0x8e42380b510a9 0x214c42580150041 0x204c57f8168802b 0x181c3e688cd0822) (w 0x28c2010c847002a 0x7400f8aa301b6 0x289453982c91b56 0x23343ec86c30e56)) (q (w 0x22d430e81870f9a 0xac00a86070f9e 0x76423801500ee 0x1dc00a401f818a) (w 0x12ac0b18b30804f 0x25c1778b111026 0x1f3c45a88a709ce 0x22cc1f2861d119a))) (q (q (w 0x5401586070f9a 0x346420681ec8053 0x22cc014881310a2 0x18bc30387cd119a) (w 0x19d400c801514c6 0x240108233000e 0x2dbc54980428033 0x542558d19165e)) (q (w 0x842ed8b108043 0x2fc00e40219a7a 0x7c03b80070032 0x275200cc855002a) (w 0x2bac14985b11136 0x1cac3e5819505d2 0x1b0c0da87cd12fa 0x226a00ec6050fb2)))) (q (q (q (w 0x2bac6d586891546 0x1b0c0da801d16be 0x18143ec872b041e 0x1a2200ec0150056) (w 0x8ac490873b001e 0x1f34459801d15d6 0x1cac10786c3036a 0x6400a86050fb2)) (q (w 0x6633a804c801f 0x298c01480211025 0x1f3446688b30f9e 0x7600a802b0c0a) (w 0x1c00e8019108d 0x1044007802705f2 0x234007c855002a 0x1d43284019800e))) (q (q (w 0x268200ecc4f090e 0x116c3ff89b111d6 0x204c0388be10262 0x7442b8b031532) (w 0x2ce42f185e7123a 0x19bc00a8afd07ae 0x1c007843d0032 0x6401280148033)) (q (w 0x245c64e8c10803b 0x63c1b080670706 0xf5c2aa801d0c5e 0x1400a84110882) (w 0x64003800f0cde 0x214c007809d0012 0x2ec0688a5e801f 0x12dc2128201059a))))) (q (q (q (q (w 0x3624409831d027a 0x139c0558b47134a 0x25f43e788a70b1e 0x1f543df87cd119a) (w 0x29421a800f0c0a 0x1fbc3ff4015800e 0x204c26982cf00ca 0x1c2c00b84131972)) (q (w 0x3c003801510a2 0x11fc1f140158056 0xc1748dab0ffe 0x29405d8b5f132e) (w 0x1cac5808813000e 0x1bbc3d487cf11fe 0x84442786050fb2 0x215400a8009001e))) (q (q (w 0x3c1dd88508007 0x352404040158056 0x23fc37587bf07fe 0x34446886bb0d7e) (w 0x994215805b07ba 0x4c422d87c90ffe 0x12dc56484d90176 0x5442488511026)) (q (w 0x844015800d1972 0x215c332806b0362 0x10dc2fd8005001e 0x4001400d800e) (w 0xac09f88508003 0x34002800f0002 0x2aea000c84b0006 0xd2c0ed861b1586)))) (q (q (q (w 0x2f4409800b16fe 0x215c06280890cda 0x2d1c574803f108e 0x25f446687bf134a) (w 0x1f3c3e687d5114e 0xac2c784c30c0a 0xe00780070002 0x2ec66180510035)) (q (w 0x212c0018851014a 0x212c0ff800710aa 0x2b8c1e74003800e 0x2ec3ff838b026a) (w 0x19b40448435132e 0x215c0528847000e 0x212c30287d90d86 0xe00380010006))) (q (q (w 0x215c42a8011108d 0xe000884b0006 0x2e01587dd001d 0x8c00340038006) (w 0x642580010006 0x2152001c00b00ee 0x2152005c0030182 0x2c508800d8006)) (q (w 0x43c0c6400b800e 0x21443ce871d1ada 0x215c00680051606 0xac000800f0016) (w 0x5d4073804e8017 0xd240d683b309be 0x317426c8367067a 0x25e465c830b0232)))))) (q (q (q (w 0x1d401d81a1181e 0x1421e87530cca 0x104400785af04fa 0x2400384870002) (w 0x4450888548023 0x2c00382dd0006 0x164c4c0844a8023 0xacc286871d050e)) (q (w 0x21442c784e70f46 0xac2b0861d000a 0x3c108801110ae 0xc42a800b0002) (w 0x404588488017 0x4c003400b8016 0x1432006c00d0016 0x19cc42880a3019a))) (q (w 0x211c42780050072 0x130c005800d10aa 0xc000800f000e 0x12) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h16 h27 h28 h36 h44 h52 h58 h59 h63 h64 h91 h100 h122
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3985 u27 27) u91 91)
  have u81 := (R (R Z3986 u27 27) u91 91)
  have u33 := (R (R Z4051 u27 27) u91 91)
  have u97 := (R (R Z4052 u27 27) u91 91)
  have u53 := (R (R Z4059 u27 27) u91 91)
  have u117 := (R (R Z4060 u27 27) u91 91)
  have good : Claims4 f s2693899 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3903,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1191,(R (R Z2143 u44 44) u58 58),Z3052⟩,⟨⟨Z346,Z4131,Z346,Z346⟩,(R u21 Z1456 21),Z2358,Z3319⟩,⟨Z657,Z1712,Z2579,Z3545⟩,⟨Z1001,(R u101 Z1936 101),Z2795,Z3760⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3979,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1216,Z2215,(R u57 Z3112 57)⟩,⟨(R u65 Z440 65),Z1513,(R u63 Z2392 63),Z3359⟩,⟨(R Z747 u16 16),Z1785,(R Z2620 u59 59),Z3614⟩,⟨Z1040,Z1983,Z2839,Z3787⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4046,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1245 57),(R u100 Z2266 100),Z3186⟩,⟨(R u12 Z475 12),(R Z1547 u78 78),(R Z2434 u127 127),Z3437⟩,⟨Z897,(R u100 Z1850 100),Z2680,Z3661⟩,⟨(R u21 Z1085 21),Z2031,Z2887,Z3830⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4072,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1326,(R u14 Z2333 14),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z551,(R (R Z1627 u16 16) u28 28),Z2486,Z3505⟩,⟨Z943,(R u101 Z1889 101),Z2764,Z3712⟩,⟨(R u21 Z1140 21),(R u57 Z2070 57),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3910,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1195,(R Z2166 u122 122),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z378 u16 16),Z4138,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u85 Z1475 85),Z2369,Z3325⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1735 u33 33) u36 36),(R Z2589 u122 122),Z3564⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1941 101),(R Z2803 u117 117),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4023,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1221,Z2220,(R u121 Z3138 121)⟩,⟨Z455,(R u14 Z1517 14),(R u63 Z2399 63),Z3380⟩,⟨Z772,(R u100 Z1797 100),Z2641,Z3618⟩,⟨(R u21 Z1050 21),(R u101 Z1988 101),(R (R Z2854 u117 117) u127 127),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4054 u27 27) u91 91),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 Z1280 121),(R u37 Z2281 37),Z3200⟩,⟨Z495,(R u63 Z1557 63),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3454⟩,⟨Z903,(R u100 Z1860 100),Z2684,Z3668⟩,⟨(R u85 Z1105 85),(R u100 Z2043 100),Z2906,Z3837⟩⟩,⟨⟨⟨(R u14 Z258 14),Z4114,(R u14 Z258 14),(R u14 Z258 14)⟩,(R Z1337 u122 122),Z2340,Z3304⟩,⟨(R (R Z563 u76 76) u91 91),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3510⟩,⟨(R (R Z962 u17 17) u27 27),Z1905,Z2768,Z3718⟩,⟨Z1154,(R Z2086 u33 33),(R u121 Z2938 121),Z3878⟩⟩⟩,⟨⟨⟨⟨Z35,Z3963,Z35,Z35⟩,Z1200,Z2170,(R Z3099 u122 122)⟩,⟨⟨Z405,Z4145,Z405,Z405⟩,Z1501,Z2383,Z3331⟩,⟨(R (R u14 Z693 14) u16 16),(R u100 Z1752 100),Z2594,Z3570⟩,⟨Z1027,(R u37 Z1960 37),Z2812,Z3775⟩⟩,⟨⟨⟨Z88,Z4030,Z88,Z88⟩,Z1225,(R u100 Z2251 100),Z3166⟩,⟨(R u12 Z463 12),Z1522,Z2409,Z3425⟩,⟨Z812,(R u100 Z1801 100),Z2645,Z3633⟩,⟨(R u85 Z1066 85),(R u101 Z1998 101),Z2862,Z3820⟩⟩,⟨⟨⟨Z141,(R (R Z4058 u27 27) u91 91),Z141,Z141⟩,Z1305,(R u101 Z2304 101),(R Z3207 u122 122)⟩,⟨Z512,(R u63 Z1569 63),Z2464,Z3488⟩,⟨Z923,(R u100 Z1867 100),Z2688,Z3690⟩,⟨(R u85 Z1109 85),(R u100 Z2049 100),Z2910,Z3860⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4120,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1431,(R u14 Z2344 14),Z3308⟩,⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z1649,Z2547,Z3517⟩,⟨Z981,(R u37 Z1909 37),(R Z2776 u53 53),Z3724⟩,⟨(R u85 Z1166 85),(R u121 Z2102 121),(R u121 Z2942 121),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3973,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1205,(R (R Z2193 u44 44) u59 59),(R Z3104 u122 122)⟩,⟨⟨(R u1 Z420 1),Z4165,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1507,(R u63 Z2388 63),Z3341⟩,⟨(R (R u14 Z697 14) u16 16),Z1758,(R (R Z2615 u52 52) u59 59),Z3610⟩,⟨Z1036,(R u37 Z1971 37),(R u63 Z2823 63),Z3782⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4039,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1229,(R u100 Z2257 100),(R (R Z3181 u58 58) u64 64)⟩,⟨(R u14 (R u12 Z471 12) 14),Z1537,Z2417,Z3432⟩,⟨(R (R Z825 u76 76) u78 78),(R Z1817 u97 97),(R u100 Z2676 100),Z3644⟩,⟨(R u21 Z1078 21),Z2019,(R (R Z2880 u52 52) u64 64),Z3826⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4068,(R u12 Z155 12),(R u12 Z155 12)⟩,(R (R Z1312 u28 28) u58 58),Z2325,(R u63 Z3231 63)⟩,⟨(R u12 Z519 12),Z1587,Z2482,Z3496⟩,⟨(R Z930 u81 81),(R u37 Z1873 37),(R u100 Z2692 100),Z3697⟩,⟨Z1129,(R u100 Z2055 100),(R u57 Z2925 57),Z3864⟩⟩,⟨⟨⟨Z334,Z4125,Z334,Z334⟩,(R (R Z1441 u76 76) u91 91),(R u14 Z2348 14),(R Z3314 u127 127)⟩,⟨Z618,Z1655,(R (R Z2562 u52 52) u58 58),Z3524⟩,⟨Z989,(R u37 Z1913 37),Z2791,Z3756⟩,⟨Z1182,(R (R Z2138 u44 44) u58 58),(R u121 Z3027 121),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3907,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1192,Z2148,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z365,Z4133,Z365,Z365⟩,(R u21 Z1458 21),Z2361,Z3321⟩,⟨Z660,Z1729,Z2580,Z3546⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1937 101),Z2796,Z3761⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4017,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1217,Z2217,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u65 Z441 65),(R u14 Z1514 14),(R u63 Z2394 63),Z3372⟩,⟨(R Z748 u16 16),(R (R Z1787 u33 33) u36 36),Z2630,Z3615⟩,⟨Z1041,(R u101 Z1985 101),Z2842,Z3789⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4047,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1256 u17 17) u27 27),(R Z2272 u76 76),Z3187⟩,⟨(R u14 Z476 14),(R Z1550 u78 78),Z2435,Z3439⟩,⟨Z898,(R u100 Z1851 100),(R u100 Z2681 100),Z3663⟩,⟨Z1102,(R Z2033 u36 36),Z2899,Z3832⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4075,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1328,Z2335,Z3301⟩,⟨Z556,(R (R Z1628 u28 28) u64 64),Z2487,Z3506⟩,⟨Z946,(R u101 Z1891 101),Z2765,Z3713⟩,⟨(R u21 Z1142 21),(R u57 Z2074 57),(R u121 Z2935 121),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3911,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1196,(R Z2167 u122 122),(R (R (R (R (R Z3077 u28 28) u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z401,Z4139,Z401,Z401⟩,(R u85 Z1481 85),Z2372,Z3326⟩,⟨(R u14 Z678 14),(R u100 Z1749 100),(R Z2591 u122 122),Z3566⟩,⟨Z1017,Z1957,(R Z2804 u117 117),Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4025,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1222,Z2221,(R u121 Z3150 121)⟩,⟨Z459,Z1518,(R u63 Z2401 63),Z3390⟩,⟨Z774,(R u100 Z1798 100),Z2642,Z3619⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1995 101),(R (R Z2856 u117 117) u127 127),Z3813⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4055 u27 27) u91 91),(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1282 u81 81) u91 91),(R u37 Z2284 37),Z3204⟩,⟨Z505,Z1561,(R (R Z2459 u16 16) u64 64),Z3458⟩,⟨(R Z906 u17 17),(R u100 Z1862 100),(R u100 Z2685 100),Z3670⟩,⟨(R u85 Z1106 85),(R u100 Z2044 100),Z2907,Z3854⟩⟩,⟨⟨⟨(R u14 Z262 14),Z4115,(R u14 Z262 14),(R u14 Z262 14)⟩,(R Z1338 u122 122),Z2341,Z3305⟩,⟨(R u12 Z567 12),(R (R (R Z1632 u16 16) u28 28) u64 64),(R u121 Z2516 121),Z3512⟩,⟨Z968,(R u37 Z1906 37),Z2769,Z3719⟩,⟨(R u85 Z1156 85),(R u121 Z2093 121),(R u121 Z2939 121),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z3965 u27 27) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1201,Z2181,(R Z3100 u122 122)⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R u14 Z1503 14),(R u63 Z2385 63),Z3333⟩,⟨(R (R u14 Z694 14) u16 16),(R u100 Z1753 100),Z2606,Z3593⟩,⟨Z1028,(R u37 Z1961 37),Z2813,Z3776⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4031,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1226,Z2252,Z3178⟩,⟨(R u14 Z465 14),Z1527,Z2412,Z3427⟩,⟨Z813,Z1808,Z2646,Z3635⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1999 101),Z2863,Z3821⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4061 u27 27) u91 91),(R u12 Z146 12),(R u12 Z146 12)⟩,(R Z1309 u28 28),(R u101 Z2310 101),(R Z3209 u122 122)⟩,⟨(R u12 Z513 12),(R u63 Z1573 63),Z2465,Z3489⟩,⟨Z924,(R u100 Z1868 100),(R u100 Z2689 100),Z3691⟩,⟨(R u85 Z1110 85),(R u100 Z2050 100),Z2911,Z3861⟩⟩,⟨⟨⟨(R Z323 u5 5),Z4121,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1433,(R u14 Z2345 14),Z3309⟩,⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z1651,Z2548,Z3519⟩,⟨(R (R Z983 u81 81) u91 91),(R u37 Z1910 37),(R Z2777 u53 53),Z3746⟩,⟨(R u85 Z1168 85),(R u121 Z2106 121),(R u121 Z2943 121),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z3974,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1206,(R (R Z2194 u44 44) u59 59),Z3105⟩,⟨(R u1 Z421 1),(R u14 Z1510 14),Z2389,Z3352⟩,⟨Z724,(R Z1763 u97 97),(R (R Z2616 u52 52) u59 59),Z3611⟩,⟨Z1037,(R u37 Z1972 37),(R u63 Z2824 63),Z3783⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4041,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1232,(R u100 Z2260 100),(R Z3182 u64 64)⟩,⟨(R u14 (R u12 Z472 12) 14),Z1539,Z2421,Z3433⟩,⟨Z883,(R u100 Z1845 100),Z2677,Z3645⟩,⟨(R u21 Z1080 21),Z2020,(R (R Z2881 u52 52) u64 64),Z3827⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4069,(R u12 Z158 12),(R u12 Z158 12)⟩,(R (R Z1314 u28 28) u58 58),Z2329,(R (R u63 (R Z3232 u59 59) 63) u64 64)⟩,⟨(R u12 Z521 12),(R (R Z1605 u91 91) u127 127),Z2483,Z3500⟩,⟨(R Z932 u81 81),(R u37 Z1875 37),(R u100 Z2693 100),Z3707⟩,⟨(R u21 Z1130 21),(R u100 Z2056 100),(R u57 Z2926 57),Z3866⟩⟩,⟨⟨⟨Z335,Z4126,Z335,Z335⟩,(R (R Z1444 u76 76) u91 91),(R u14 Z2349 14),(R Z3315 u127 127)⟩,⟨(R u14 Z619 14),Z1656,(R (R Z2563 u52 52) u58 58),Z3525⟩,⟨Z990,(R u101 Z1932 101),Z2792,Z3757⟩,⟨Z1187,(R (R Z2140 u44 44) u58 58),(R u121 Z3028 121),Z3900⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3908,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1193,Z2161,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z366,Z4134,Z366,Z366⟩,(R u21 Z1461 21),Z2366,Z3322⟩,⟨(R (R Z665 u69 69) u78 78),Z1732,Z2586,Z3560⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1938 101),Z2797,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4018 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1218,Z2218,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u65 Z443 65),Z1515,Z2395,Z3373⟩,⟨(R Z749 u16 16),(R (R Z1788 u33 33) u36 36),Z2636,Z3616⟩,⟨(R u21 Z1044 21),(R u101 Z1986 101),Z2851,Z3791⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4048,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 Z1268 121),Z2276,Z3188⟩,⟨(R u14 Z478 14),Z1553,Z2437,Z3446⟩,⟨Z899,(R u100 Z1855 100),Z2682,Z3665⟩,⟨(R u85 Z1103 85),(R Z2034 u36 36),Z2900,Z3833⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4076,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1331,(R u14 Z2336 14),Z3302⟩,⟨(R (R Z559 u76 76) u91 91),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2488,Z3508⟩,⟨(R (R Z957 u17 17) u27 27),(R u101 Z1895 101),Z2766,Z3715⟩,⟨(R u21 Z1144 21),(R u57 Z2076 57),(R u121 Z2936 121),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3914,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1197,(R Z2168 u122 122),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z402,Z4141,Z402,Z402⟩,Z1496,(R Z2379 u78 78),Z3327⟩,⟨(R u14 Z690 14),(R u100 Z1750 100),(R Z2592 u122 122),Z3568⟩,⟨Z1023,Z1958,Z2806,Z3773⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4026,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1223,Z2222,(R (R Z3155 u117 117) u127 127)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u14 Z1519 14),(R u63 Z2402 63),Z3395⟩,⟨Z775,(R u100 Z1799 100),Z2643,Z3620⟩,⟨(R u85 Z1060 85),(R u101 Z1996 101),(R (R Z2858 u117 117) u127 127),Z3816⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4056 u27 27) u91 91),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,(R u37 Z2287 37),(R Z3205 u122 122)⟩,⟨(R (R Z506 u76 76) u78 78),(R u63 Z1562 63),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3460⟩,⟨Z920,(R u100 Z1865 100),Z2686,Z3680⟩,⟨(R u85 Z1107 85),Z2045,Z2908,Z3858⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4116,(R u14 Z264 14),(R u14 Z264 14)⟩,(R Z1339 u122 122),(R u14 Z2342 14),Z3306⟩,⟨(R (R (R u12 Z586 12) u16 16) u28 28),Z1644,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3514⟩,⟨Z969,(R u37 Z1907 37),Z2770,Z3721⟩,⟨(R u85 Z1157 85),(R u121 Z2096 121),(R u121 Z2940 121),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3966,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1202,Z2188,(R Z3101 u122 122)⟩,⟨⟨(R u1 Z408 1),Z4151,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1504,Z2386,Z3337⟩,⟨(R (R u14 Z695 14) u16 16),(R u100 Z1754 100),Z2610,Z3604⟩,⟨Z1029,(R u37 Z1969 37),(R u63 Z2814 63),Z3778⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4034 u27 27) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1227,(R u100 Z2254 100),(R (R Z3179 u58 58) u64 64)⟩,⟨Z469,Z1530,Z2413,Z3428⟩,⟨Z823,Z1810,Z2674,Z3639⟩,⟨Z1076,Z2009,Z2869,Z3823⟩⟩,⟨⟨⟨(R u12 Z149 12),(R (R Z4062 u27 27) u91 91),(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),(R Z3210 u122 122)⟩,⟨(R u12 Z516 12),(R Z1574 u27 27),Z2474,Z3491⟩,⟨Z925,(R u100 Z1869 100),(R u100 Z2690 100),Z3694⟩,⟨(R u85 Z1111 85),Z2051,(R u57 Z2923 57),Z3862⟩⟩,⟨⟨⟨Z331,Z4122,Z331,Z331⟩,Z1435,Z2346,Z3310⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z1653,Z2551,Z3521⟩,⟨(R (R Z984 u81 81) u91 91),(R u37 Z1911 37),(R Z2778 u53 53),Z3749⟩,⟨(R u85 Z1170 85),Z2117,(R u121 Z2944 121),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z3977,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1213,(R (R Z2195 u44 44) u59 59),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R u65 Z434 65),Z1511,(R u63 Z2390 63),Z3353⟩,⟨Z736,Z1765,(R (R Z2618 u52 52) u59 59),Z3612⟩,⟨Z1038,(R u37 Z1973 37),(R Z2829 u53 53),Z3784⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4042,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,Z2261,(R Z3183 u58 58)⟩,⟨(R u12 Z473 12),Z1541,Z2426,Z3434⟩,⟨Z894,(R u100 Z1847 100),Z2678,Z3649⟩,⟨(R u21 Z1081 21),Z2021,(R (R Z2884 u52 52) u64 64),Z3828⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4070,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1317,Z2330,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z525,Z1606,Z2484,Z3501⟩,⟨Z936,(R u37 Z1879 37),Z2695,Z3708⟩,⟨(R u21 Z1131 21),Z2064,(R u57 Z2927 57),Z3868⟩⟩,⟨⟨⟨Z343,Z4129,Z343,Z343⟩,(R (R Z1445 u76 76) u91 91),Z2350,Z3317⟩,⟨(R u14 Z621 14),Z1657,(R (R Z2565 u52 52) u58 58),Z3530⟩,⟨Z992,(R u101 Z1933 101),Z2793,Z3758⟩,⟨Z1189,(R (R Z2141 u44 44) u58 58),(R u121 Z3039 121),Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3909,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1194,(R Z2164 u122 122),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z372,Z4137,Z372,Z372⟩,Z1470,Z2367,Z3323⟩,⟨(R (R Z666 u69 69) u78 78),(R (R Z1734 u33 33) u36 36),(R Z2588 u122 122),Z3563⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1939 101),(R Z2802 u117 117),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,Z2219,(R u121 Z3137 121)⟩,⟨(R u65 Z446 65),(R u14 Z1516 14),(R u63 Z2398 63),Z3378⟩,⟨Z751,(R u100 Z1796 100),Z2639,Z3617⟩,⟨(R u21 Z1046 21),(R u101 Z1987 101),(R (R Z2853 u117 117) u127 127),Z3792⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4050 u27 27) u91 91),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u121 Z1271 121),(R u37 Z2278 37),Z3198⟩,⟨Z479,Z1556,(R (R Z2456 u44 44) u64 64),Z3452⟩,⟨Z901,(R u100 Z1859 100),(R u100 Z2683 100),Z3666⟩,⟨(R u85 Z1104 85),(R u100 Z2042 100),Z2903,Z3835⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4077,(R Z188 u76 76),(R Z188 u76 76)⟩,(R Z1336 u122 122),(R u14 Z2339 14),Z3303⟩,⟨(R (R Z561 u76 76) u91 91),(R (R Z1630 u16 16) u64 64),(R u57 Z2490 57),Z3509⟩,⟨(R (R Z960 u17 17) u27 27),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2767,Z3716⟩,⟨(R u21 Z1145 21),(R u57 Z2080 57),(R u121 Z2937 121),Z3877⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3915,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1199,(R Z2169 u122 122),Z3096⟩,⟨⟨Z404,Z4144,Z404,Z404⟩,Z1500,Z2382,Z3328⟩,⟨(R (R u14 Z692 14) u16 16),(R u100 Z1751 100),(R Z2593 u122 122),Z3569⟩,⟨Z1026,(R u37 Z1959 37),(R u63 Z2811 63),Z3774⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4027,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1224,Z2250,Z3158⟩,⟨(R u12 Z462 12),(R u14 Z1520 14),Z2404,Z3422⟩,⟨Z811,(R u100 Z1800 100),Z2644,Z3632⟩,⟨(R u85 Z1062 85),(R u101 Z1997 101),Z2859,Z3817⟩⟩,⟨⟨⟨Z139,(R (R Z4057 u27 27) u91 91),Z139,Z139⟩,Z1293,(R u37 Z2291 37),(R Z3206 u122 122)⟩,⟨(R (R Z507 u76 76) u78 78),(R u63 Z1563 63),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3467⟩,⟨Z922,(R u100 Z1866 100),(R u100 Z2687 100),Z3689⟩,⟨(R u85 Z1108 85),(R u100 Z2048 100),Z2909,Z3859⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4117,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1340 u122 122),Z2343,Z3307⟩,⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z1648,Z2541,Z3515⟩,⟨Z972,(R u37 Z1908 37),Z2771,Z3722⟩,⟨(R u85 Z1159 85),(R u121 Z2100 121),(R u121 Z2941 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3970,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1203,(R (R Z2191 u44 44) u59 59),(R Z3102 u122 122)⟩,⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u14 Z1506 14),Z2387,Z3339⟩,⟨(R u14 Z696 14),Z1755,Z2613,Z3608⟩,⟨Z1032,(R u37 Z1970 37),(R u63 Z2815 63),Z3780⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4035,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1228,Z2255,(R (R Z3180 u58 58) u64 64)⟩,⟨(R u14 (R u12 Z470 12) 14),Z1533,Z2415,Z3430⟩,⟨(R (R Z824 u76 76) u78 78),Z1811,Z2675,Z3641⟩,⟨(R u21 Z1077 21),Z2011,Z2875,Z3825⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4063 u27 27) u91 91),(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R Z1311 u28 28) u58 58),(R u101 Z2317 101),(R u63 Z3225 63)⟩,⟨(R u12 Z517 12),Z1582,Z2477,Z3495⟩,⟨Z929,(R u100 Z1870 100),Z2691,Z3696⟩,⟨(R u85 Z1112 85),(R u100 Z2054 100),(R u57 Z2924 57),Z3863⟩⟩,⟨⟨⟨Z333,Z4124,Z333,Z333⟩,Z1438,(R u14 Z2347 14),(R Z3312 u127 127)⟩,⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z1654,Z2560,Z3522⟩,⟨(R (R Z988 u81 81) u91 91),(R u37 Z1912 37),Z2790,Z3752⟩,⟨Z1180,Z2135,(R (R u121 Z2945 121) u122 122),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3978,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1215,Z2213,(R u57 Z3111 57)⟩,⟨(R u65 Z437 65),(R u14 Z1512 14),Z2391,Z3357⟩,⟨Z743,Z1782,(R (R Z2619 u52 52) u59 59),Z3613⟩,⟨Z1039,(R u37 Z1974 37),Z2838,Z3786⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4043,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R u100 Z2263 100),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u12 Z474 12),Z1544,(R Z2432 u127 127),Z3436⟩,⟨Z896,(R u100 Z1848 100),(R u100 Z2679 100),Z3651⟩,⟨(R u21 Z1083 21),Z2025,(R (R Z2885 u52 52) u64 64),Z3829⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4071,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1325,Z2332,(R (R u63 (R Z3234 u59 59) 63) u64 64)⟩,⟨(R Z538 u27 27),Z1608,Z2485,Z3503⟩,⟨Z942,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2753,Z3710⟩,⟨(R u21 Z1133 21),(R u57 Z2067 57),(R u57 Z2928 57),Z3873⟩⟩,⟨⟨⟨Z344,Z4130,Z344,Z344⟩,(R u21 Z1449 21),Z2356,Z3318⟩,⟨(R Z644 u5 5),Z1658,(R (R Z2567 u52 52) u58 58),Z3543⟩,⟨Z995,(R u101 Z1934 101),Z2794,Z3759⟩,⟨Z1190,(R Z2142 u58 58),(R (R Z3050 u91 91) u127 127),(R (R Z3902 u27 27) u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
