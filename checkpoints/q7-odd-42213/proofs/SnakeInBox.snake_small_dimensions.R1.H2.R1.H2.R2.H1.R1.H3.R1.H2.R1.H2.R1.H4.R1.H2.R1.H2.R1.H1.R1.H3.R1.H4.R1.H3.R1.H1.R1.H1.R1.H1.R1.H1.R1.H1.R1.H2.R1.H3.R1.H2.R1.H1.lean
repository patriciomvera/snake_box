import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2707819 : Store4 := (node (node (node (node (node (lf 57349) (lf 127004935774343) (lf 5167947789) (lf 62129722499121)) (node (lf 92918464454789) (lf 16040452263) (lf 46734814781461) (lf 3162371)) (node (lf 117108525703317) (lf 1116994424628740264) (lf 12839366271999406604316) (lf 3211601)) (node (lf 102265051635858) (lf 11953940565911115702276) (lf 60480052543526) (lf 100066832859176))) (node (node (lf 11074084997) (lf 101716705222823) (lf 5436465167) (lf 1007715)) (node (lf 1171471) (lf 132503030849705) (lf 122609976533143) (lf 3195157)) (node (lf 47832447000599) (lf 33539064504349) (lf 69825498701911) (lf 3260781)) (node (lf 6375563287) (lf 56630687948871) (lf 136905372803303) (lf 125356540198966))) (node (node (lf 2617434119) (lf 1417261) (lf 44535523123217) (lf 17249018073)) (node (lf 3422740499) (lf 33538661720085) (lf 123709622493385) (lf 3195179)) (node (lf 963853893275631750) (lf 8523341879) (lf 140202833862863) (lf 98965710602256)) (node (lf 55528894308389) (lf 1646665) (lf 9150634525732254580904) (lf 139652204838996))) (node (node (lf 13745036271621) (lf 15906218125) (lf 123709085556937) (lf 141304358887615)) (node (lf 46730922074117) (lf 101717107859607) (lf 6376087635) (lf 3195205)) (node (lf 101715094446217) (lf 4161241136) (lf 9445746397715736690848) (lf 125354526933016)) (node (lf 1026915284316102788) (lf 8560262142083443753096) (lf 69826438291535) (lf 139653412798566)))) (node (node (node (lf 1106053) (lf 1035923583082487942) (lf 14027432133) (lf 62129655382064)) (node (lf 110512261111941) (lf 26941189333009) (lf 46734747664404) (lf 3252619)) (node (lf 117108525670533) (lf 4094124059) (lf 123709890977949) (lf 3178845)) (node (lf 33537051025429) (lf 125908377215173) (lf 128108608413863) (lf 1376296))) (node (node (lf 13221601413) (lf 8560081976655523119240) (lf 7449862223) (lf 811059)) (node (lf 44533509398543) (lf 132503030800529) (lf 118761685827734) (lf 3326235)) (node (lf 3691175943) (lf 33538661785629) (lf 8523620447) (lf 3244399)) (node (lf 51681207468054) (lf 12027736550504854511622) (lf 136904835915945) (lf 139650191573046))) (node (node (lf 10134560903) (lf 7315267629) (lf 62128917192781) (lf 1153058409375531192)) (node (lf 84672462880915) (lf 32988905898004) (lf 123709622395033) (lf 3326251)) (node (lf 1677901844) (lf 4228341815) (lf 53332690051153) (lf 123154966773776)) (node (lf 10773132750418941878276) (lf 44535120437257) (lf 1639371844329504812) (lf 131955757547606))) (node (node (lf 22541666230281) (lf 7449485359) (lf 123709085556881) (lf 140754603065534)) (node (lf 46732801187861) (lf 104465954168982) (lf 14832853147) (lf 3162439)) (node (lf 119309428007049) (lf 491568) (lf 1876069) (lf 139648178307096)) (node (lf 56628003282983) (lf 181425459019852) (lf 13503584177088541343790) (lf 2080894)))) (node (node (node (lf 1089541) (lf 22542605918217) (lf 13758931085) (lf 141303419363505)) (node (lf 110512261243017) (lf 26941055115281) (lf 1761367) (lf 3350935)) (node (lf 1677910035) (lf 4501284810151336230938) (lf 123709890863261) (lf 3342685)) (node (lf 414347110381682700) (lf 1026932878649892996) (lf 1071984270166769830) (lf 125356405981236))) (node (node (lf 7231862348606289805445) (lf 385069) (lf 14027448463) (lf 2040021)) (node (lf 6493974569610265067656) (lf 3557187603) (lf 136903762043093) (lf 3309861)) (node (lf 100615582834835) (lf 103916332548268) (lf 69825364418639) (lf 3252619)) (node (lf 123705863938193) (lf 118210990497927) (lf 136904835899593) (lf 125357748158536))) (node (node (lf 11208417415) (lf 3984766962290204639244) (lf 62127843385361) (lf 1702429936633724986)) (node (lf 46730922074131) (lf 30239992635415) (lf 9150593986187843240088) (lf 3178813)) (node (lf 88520954929301) (lf 8523341879) (lf 6510313552) (lf 1179664)) (node (lf 95119098552453) (lf 43985364615176) (lf 131957302001836) (lf 126458870415456))) (node (node (lf 79790579942186610048679940) (lf 4228243471) (lf 132506252353681) (lf 141304358969585)) (node (lf 83418980840616371454885892) (lf 101717107974297) (lf 53332555817045) (lf 3342663)) (node (lf 7969822186296669536392) (lf 55531042054213) (lf 59380406698020) (lf 116558702215196)) (node (lf 56628540203047) (lf 14631420108) (lf 140203773452495) (lf 56628540203047)))) (node (node (node (lf 2483200005) (lf 22542538801160) (lf 1695823) (lf 8892402629997261095088)) (node (lf 95118293082253) (lf 7583703081) (lf 47834259308566) (lf 3293453)) (node (lf 3691192343) (lf 104466222637210) (lf 53332690034775) (lf 3342691)) (node (lf 8117414157133615939732) (lf 56630151028807) (lf 132506789404901) (lf 109963377180726))) (node (node (lf 2617319431) (lf 1433773) (lf 16040845519) (lf 1745077)) (node (lf 7674638256168252850312) (lf 1482805) (lf 123709622509721) (lf 3227943)) (node (lf 118209782161559) (lf 516155) (lf 123710025195735) (lf 3342715)) (node (lf 1351717) (lf 127008023044231) (lf 136905372803241) (lf 123159530176596))) (node (node (lf 13745036271623) (lf 11611185293) (lf 123709085573321) (lf 69827176415294)) (node (lf 15944596496389) (lf 30239925518358) (lf 6376104027) (lf 3309885)) (node (lf 101715631349911) (lf 105015844192430) (lf 9445746397716005191888) (lf 98966247473176)) (node (lf 125905424130181) (lf 7969930299079227113608) (lf 62129856897103) (lf 1867876))) (node (node (lf 92918464454791) (lf 12819243183) (lf 6107619411) (lf 141304291852528)) (node (lf 99516339626131) (lf 136901614297241) (lf 53332555767837) (lf 3260747)) (node (lf 3959660571) (lf 46734412128261) (lf 1892455) (lf 131951865233436)) (node (lf 10847144912193109417990) (lf 7315529805) (lf 1144046262788145326) (lf 10847144912193109417990))))) (node (node (node (node (lf 155653) (lf 127005875364007) (lf 7315628109) (lf 62129789829200)) (node (lf 110510650499205) (lf 16040583343) (lf 51132995510293) (lf 3187075)) (node (lf 99516071190661) (lf 1116994424628740248) (lf 12839352759550854397980) (lf 3244369)) (node (lf 119859250954395) (lf 117111747322053) (lf 56631426072614) (lf 109962437656616))) (node (node (lf 13221568645) (lf 128105521225897) (lf 6375989319) (lf 1007699)) (node (lf 3154255887) (lf 97318390276241) (lf 122060287959238) (lf 3227925)) (node (lf 3691175955) (lf 4094074925) (lf 6510338135) (lf 3309933)) (node (lf 6375858199) (lf 56630687883271) (lf 132506789404873) (lf 126456051843126))) (node (node (lf 4764917767) (lf 3288703013) (lf 62128917192783) (lf 17249018041)) (node (lf 3025491222364862709779) (lf 32988906012708) (lf 123709622493337) (lf 3244331)) (node (lf 963870385950048390) (lf 516143) (lf 140202699612375) (lf 100065222246416)) (node (lf 55528088969221) (lf 44535120453701) (lf 1941613) (lf 123159664394326))) (node (node (lf 22541666164741) (lf 1433647) (lf 132505178579145) (lf 141304358756543)) (node (lf 46732801155093) (lf 105015642742935) (lf 8255168603) (lf 3227973)) (node (lf 119307280490633) (lf 507964) (lf 9445746396616225063072) (lf 126454038577176)) (node (lf 1026919682631049348) (lf 647245) (lf 69826438291503) (lf 1966192)))) (node (node (node (lf 1204357) (lf 1035927981531652230) (lf 14832771277) (lf 132507192074449)) (node (lf 92919001391241) (lf 3288719377) (lf 50583239688212) (lf 3260675)) (node (lf 7822230218758660702340) (lf 8254890043) (lf 121510733455517) (lf 3244381)) (node (lf 51129237069845) (lf 117111478853765) (lf 131407143297191) (lf 100067638165556))) (node (node (lf 11074183301) (lf 8560118005452542083208) (lf 14027448519) (lf 679987)) (node (lf 216182128902242312) (lf 1080961229026328720) (lf 122060220711062) (lf 3178789)) (node (lf 5838659591) (lf 11658617006051033448476) (lf 69825364451415) (lf 3285391)) (node (lf 51681207468046) (lf 118211393167559) (lf 128108608430249) (lf 116561655005256))) (node (node (lf 11208302727) (lf 4094009381) (lf 62127843418129) (lf 8523833435)) (node (lf 1220629) (lf 846777897163456660) (lf 136904298930329) (lf 3178801)) (node (lf 13745371906056) (lf 69823216705591) (lf 53332622934096) (lf 125353990062096)) (node (lf 10773348923201055662084) (lf 43985364631620) (lf 1639370194458083372) (lf 1753174))) (node (node (lf 40133852274697) (lf 4228243495) (lf 132506252353737) (lf 140754602934462)) (node (lf 46732801122309) (lf 101167352037526) (lf 14967070875) (lf 3211591)) (node (lf 6789122479188201341064) (lf 1613893) (lf 55531981545509) (lf 92369446043676)) (node (lf 30239321546759) (lf 1695949) (lf 140203907735783) (lf 30239321546759)))) (node (node (node (lf 1409359877) (lf 26940786663433) (lf 15906611405) (lf 141303419314353)) (node (lf 7379454313395251101828) (lf 3288702993) (lf 52232641372183) (lf 3178761)) (node (lf 30238247673875) (lf 12819341499) (lf 121510330736797) (lf 3318163)) (node (lf 103914654638235) (lf 1026937276964839556) (lf 127558852591782) (lf 126455917625396))) (node (node (lf 1105927) (lf 483373) (lf 14966972615) (lf 2039989)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 119311441764505) (lf 3326245)) (node (lf 118207768879251) (lf 103916332482716) (lf 6376054863) (lf 3187075)) (node (lf 123705863905425) (lf 127007083520135) (lf 136904835899561) (lf 131954818023496))) (node (node (lf 13355901063) (lf 11879686309) (lf 62128917192721) (lf 2089087)) (node (lf 29139004465171) (lf 34638307581975) (lf 9150593986187843141784) (lf 3195197)) (node (lf 84122774184073) (lf 8523341871) (lf 123710025212113) (lf 139647641436176)) (node (lf 125905692598437) (lf 119310502125705) (lf 130307430383788) (lf 131956428636256))) (node (node (lf 79791760533807327459983364) (lf 7449600047) (lf 5839167571) (lf 141304358969569)) (node (lf 86321931657363) (lf 136901614297269) (lf 53332555816989) (lf 3162443)) (node (lf 7969822190145161576584) (lf 46734143692805) (lf 55531914428452) (lf 117658213859356)) (node (lf 56628540137479) (lf 1679437) (lf 140203773452463) (lf 56628540137479)))) (node (node (node (lf 4630683653) (lf 26391030841352) (lf 5436465223) (lf 9445818464107209818288)) (node (lf 112710479126669) (lf 62125695639569) (lf 51682885550102) (lf 3244303)) (node (lf 5838675991) (lf 1548349) (lf 69825498701915) (lf 3178861)) (node (lf 8117414157133615939724) (lf 56630687899719) (lf 136904835916005) (lf 116560447045686))) (node (node (lf 4764803079) (lf 1532077) (lf 1712209) (lf 136354744402100)) (node (lf 7674638256168252833928) (lf 33538661834789) (lf 136903762043081) (lf 3309863)) (node (lf 118209782145171) (lf 8523341883) (lf 140202833862875) (lf 83572547584016)) (node (lf 29140078370853) (lf 963883583378350214) (lf 132506789159081) (lf 125358553464916))) (node (node (lf 22541666164743) (lf 15906218149) (lf 114912858284177) (lf 69826371108926)) (node (lf 29139004497941) (lf 34088551759894) (lf 6241869907) (lf 3326269)) (node (lf 88520954912905) (lf 139650796044462) (lf 8302034753247350751392) (lf 100065759117336)) (node (lf 99517413499013) (lf 8560226109437932765320) (lf 62129856897071) (lf 139653278580836))) (node (node (lf 92919001325703) (lf 16040468655) (lf 5839151123) (lf 141304291852512)) (node (lf 117108525670547) (lf 101716973658265) (lf 53332555702301) (lf 3293515)) (node (lf 10404369013426366930962) (lf 55531042021381) (lf 56631493189671) (lf 1277980)) (node (lf 100617059377319) (lf 5436448781) (lf 1144045712428351662) (lf 100617059377319))))) (node (node (node (node (lf 155655) (lf 127005875298439) (lf 6241755149) (lf 62129789829168)) (node (lf 92919001325701) (lf 1450033) (lf 50583239802948) (lf 3195139)) (node (lf 117108257235077) (lf 4228358203) (lf 12839366271999003951132) (lf 3293521)) (node (lf 119859250946194) (lf 125907840344261) (lf 60480052314150) (lf 123156577386536))) (node (node (lf 10000375941) (lf 6789194545579406164104) (lf 7449731143) (lf 1007667)) (node (lf 9961593105863934074886) (lf 132503030833321) (lf 999917878962077846) (lf 3277077)) (node (lf 5838659603) (lf 4094074909) (lf 69825498701903) (lf 3342701)) (node (lf 34086605471758) (lf 12027664488512367419398) (lf 132506789404841) (lf 131953610063926))) (node (node (lf 4765048839) (lf 4094042157) (lf 53331750395977) (lf 16712016089)) (node (lf 10134659219) (lf 32988906012692) (lf 119311307448473) (lf 3260715)) (node (lf 1253401) (lf 8523341871) (lf 140202699579599) (lf 109960827043856)) (node (lf 55528894341157) (lf 40136939708425) (lf 62129722662989) (lf 125358687682646))) (node (node (lf 40133852209157) (lf 3288719399) (lf 114912724066449) (lf 140203773386943)) (node (lf 29139004465157) (lf 855785096552431766) (lf 4501428942933745877018) (lf 3293509)) (node (lf 119309428007061) (lf 4161241136) (lf 6913040483) (lf 131951596797976)) (node (lf 1368103) (lf 745549) (lf 69826438094895) (lf 139654083887216)))) (node (node (node (lf 1204359) (lf 1384489) (lf 15906513101) (lf 132507192074417)) (node (lf 110511187435657) (lf 7583703087) (lf 121510330671253) (lf 3293443)) (node (lf 7822230220957683957892) (lf 4228341811) (lf 123709890928845) (lf 3277149)) (node (lf 51131384569883) (lf 125907571875973) (lf 130857454854342) (lf 109963242962996))) (node (node (lf 13221666949) (lf 8560118009301034123400) (lf 14966989007) (lf 67076786634802)) (node (lf 360314359609671692) (lf 3691421747) (lf 123709622509781) (lf 3195173)) (node (lf 5838921751) (lf 103916399665309) (lf 6376087639) (lf 3309935)) (node (lf 88521223381137) (lf 127007486189767) (lf 132506789388489) (lf 117661166649416))) (node (node (lf 13355786375) (lf 7315234853) (lf 62128917192777) (lf 8523833403)) (node (lf 15944596496403) (lf 1499191) (lf 136903761928345) (lf 3211569)) (node (lf 1677901832) (lf 4228309039) (lf 6510329948) (lf 126453501706256)) (node (lf 10773348927599370608644) (lf 40136872591368) (lf 132507057823949) (lf 139652339056726))) (node (node (lf 40134926016521) (lf 3154436111) (lf 123709085524113) (lf 1153061708313116862)) (node (lf 83417800140907063963435012) (lf 104465886920854) (lf 122060556427418) (lf 3227975)) (node (lf 7969714099905612644488) (lf 46734412161093) (lf 59930162274341) (lf 100066027552796)) (node (lf 56628540153895) (lf 1794253) (lf 132507192058063) (lf 56628540153895)))) (node (node (node (lf 2483101701) (lf 26940786647049) (lf 14832738445) (lf 9445818464107210014928)) (node (lf 9887797121271134789636) (lf 7583703085) (lf 51682885648454) (lf 3211529)) (node (lf 47830433718291) (lf 12685107355) (lf 1008927827197264028) (lf 3162467)) (node (lf 6936696433977169445004) (lf 1630279) (lf 1071984270166769830) (lf 131953475846196))) (node (node (lf 1006706695) (lf 483375) (lf 16040714439) (lf 1876181)) (node (lf 7674638247921714299016) (lf 3691405331) (lf 123709622509769) (lf 3162407)) (node (lf 100615582834823) (lf 1564735) (lf 8523604055) (lf 3219847)) (node (lf 88521156264080) (lf 127008023109831) (lf 128108474212521) (lf 1638472))) (node (node (lf 13356032135) (lf 12685025453) (lf 101553901283135817486237712) (lf 69827176546398)) (node (lf 46731190509587) (lf 34088551858214) (lf 9150593986187708924056) (lf 3244349)) (node (lf 101715094462613) (lf 140200551866551) (lf 141302345490641) (lf 85772107743256)) (node (lf 99517145063557) (lf 128106595147913) (lf 1957999) (lf 1835104))) (node (node (lf 79791760605864921497911300) (lf 4058562945784431820814) (lf 6107603027) (lf 141304358904033)) (node (lf 99516071190675) (lf 101717107875993) (lf 51133398294557) (lf 3195211)) (node (lf 7969822190145161560200) (lf 55530236715013) (lf 59380406452260) (lf 123155772080156)) (node (lf 10846928735012546469894) (lf 5436448837) (lf 131407143362735) (lf 10846928735012546469894)))) (node (node (node (lf 4630814725) (lf 26391030824968) (lf 6376005711) (lf 9445818464106941382832)) (node (lf 112710479093893) (lf 7583703057) (lf 122610110881991) (lf 3293455)) (node (lf 30238247673863) (lf 4094124085) (lf 6510338139) (lf 3195245)) (node (lf 8117414157133615890572) (lf 47833655336967) (lf 128108608659657) (lf 117659958689846))) (node (node (lf 1543626759) (lf 1532079) (lf 53331750412361) (lf 2039929)) (node (lf 1204243) (lf 33538661834773) (lf 119311441666201) (lf 3326247)) (node (lf 118209782145159) (lf 4228309039) (lf 123710025162959) (lf 85771570872336)) (node (lf 55528357437477) (lf 1035941177416278150) (lf 136904835670185) (lf 136353669906516))) (node (node (lf 40133852209159) (lf 12684992653) (lf 132506252353743) (lf 572024230268092478)) (node (lf 46731190542357) (lf 105015777091751) (lf 8255152219) (lf 3350935)) (node (lf 101715631349909) (lf 4228358193) (lf 9445746397716005191840) (lf 109961363914776)) (node (lf 125906229436549) (lf 8560262138234951729288) (lf 69826572574799) (lf 131956831289446))) (node (node (lf 110511187370119) (lf 12819226791) (lf 1744981) (lf 141304291786976)) (node (lf 86321931657349) (lf 136901614280857) (lf 51132995575837) (lf 3342667)) (node (lf 102814874558611) (lf 11953868503918762827780) (lf 61029808136231) (lf 139648446742556)) (node (lf 100616656707719) (lf 6241755205) (lf 1974385) (lf 100616656707719))))) (node (node (node (node (lf 141838207991812) (lf 819750800968704134) (lf 3984911095072614285324) (lf 62129789599792)) (node (lf 110511187370117) (lf 3288719401) (lf 50583239802900) (lf 3227907)) (node (lf 99516339626117) (lf 4094124083) (lf 123709890978005) (lf 3342673)) (node (lf 1286173) (lf 112713432342661) (lf 131407277777095) (lf 125355600674856))) (node (node (lf 11074117765) (lf 8560118009301034123428) (lf 5302181903) (lf 811091)) (node (lf 113261375774854) (lf 132503030833297) (lf 122060287959190) (lf 3293467)) (node (lf 47832446984211) (lf 4094009373) (lf 6510338127) (lf 3211631)) (node (lf 51678791516174) (lf 12027736546106405347334) (lf 136904835915977) (lf 1490998))) (node (node (lf 9597689991) (lf 3288702989) (lf 62127843418185) (lf 16712016057)) (node (lf 10403111059) (lf 29140413874196) (lf 136904298930377) (lf 3309867)) (node (lf 13745439023113) (lf 1040447) (lf 1843297) (lf 117657408552976)) (node (lf 55528894275589) (lf 44535120453641) (lf 62129722662957) (lf 126458199326806))) (node (node (lf 40134925950981) (lf 4228259887) (lf 132506252353741) (lf 140754603065566)) (node (lf 46731190509573) (lf 104465954168998) (lf 14967087323) (lf 3342661)) (node (lf 119307817394313) (lf 507952) (lf 194620404039779) (lf 1245208)) (node (lf 30239724216359) (lf 745551) (lf 13503521126143398363182) (lf 2031736)))) (node (node (node (lf 9798992004) (lf 26940786663461) (lf 14832738501) (lf 141303419363537)) (node (lf 110512261177481) (lf 3288703017) (lf 990910679573102740) (lf 3326211)) (node (lf 1237015) (lf 8254906427) (lf 123709890928797) (lf 3293533)) (node (lf 51129237020685) (lf 117111747289221) (lf 130857454854310) (lf 123157382692916))) (node (node (lf 13221798021) (lf 8560118009301034107016) (lf 16040730831) (lf 2040037)) (node (lf 360314359609671688) (lf 3959857203) (lf 119311441764553) (lf 3227941)) (node (lf 47832446984199) (lf 103915996946589) (lf 8523604059) (lf 3342703)) (node (lf 123705863938201) (lf 127008023060679) (lf 132506789388457) (lf 123158724870216))) (node (node (lf 11208351879) (lf 7315365933) (lf 53331750363153) (lf 8255135803)) (node (lf 29138736029715) (lf 34638307680279) (lf 9150593986187843240136) (lf 3309875)) (node (lf 1677885448) (lf 69823216672815) (lf 6510329936) (lf 131951059927056)) (node (lf 99517413531813) (lf 43985364631560) (lf 132507057823917) (lf 125359358771296))) (node (node (lf 40134926082057) (lf 7449468967) (lf 132505178546321) (lf 140203706269886)) (node (lf 83418980732527781374738436) (lf 101717107974313) (lf 1810525) (lf 3293511)) (node (lf 7969822190145161576596) (lf 55530505183301) (lf 59380406698052) (lf 109961632350236)) (node (lf 56627600613383) (lf 1794255) (lf 140203907735759) (lf 56627600613383)))) (node (node (node (lf 4630585349) (lf 26391030841380) (lf 8707854109071898083468) (lf 9445818464107210014896)) (node (lf 86321394720901) (lf 3288670225) (lf 51682885648406) (lf 3326217)) (node (lf 1677910023) (lf 12819325083) (lf 1826911) (lf 3309923)) (node (lf 8117288054694580748428) (lf 47834058006599) (lf 130857387475110) (lf 1474612))) (node (node (lf 1543577607) (lf 163831125229612) (lf 13893165199) (lf 1876149)) (node (lf 7674638256168252850316) (lf 11289668611578937106450) (lf 136904298930391) (lf 3211559)) (node (lf 118207768879239) (lf 4228341815) (lf 8523604047) (lf 3309947)) (node (lf 123156108116112) (lf 118211393151111) (lf 136905372803273) (lf 139651399532616))) (node (node (lf 1122313) (lf 15906250925) (lf 101553901350691461298487312) (lf 69827176546366)) (node (lf 46732801122323) (lf 34088551858198) (lf 1794139) (lf 3277117)) (node (lf 88520954929289) (lf 140200551833775) (lf 141302345490593) (lf 92369177608216)) (node (lf 125906229469349) (lf 8560262142083443769540) (lf 69826572574823) (lf 139653010145376))) (node (node (lf 84122371432583) (lf 11879702695) (lf 5704933395) (lf 141303956250849)) (node (lf 117108257235091) (lf 136901614297257) (lf 53332555767885) (lf 3244363)) (node (lf 1269787) (lf 55531042086981) (lf 1062977070777794724) (lf 126454307012636)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 1080995317645164718) (lf 10847144907794660253702)))) (node (node (node (lf 10000343173) (lf 92919941079177) (lf 7449747535) (lf 9445818463007429755056)) (node (lf 918828892453732493) (lf 91882494582086001678942224) (lf 119311441649815) (lf 3178773)) (node (lf 47830433718279) (lf 4094124061) (lf 53332690001999) (lf 3244397)) (node (lf 4228079639) (lf 56629748359175) (lf 128108608659625) (lf 123157516910646))) (node (node (lf 4764852231) (lf 12483674284) (lf 62127843434569) (lf 17249018089)) (node (lf 1543675923) (lf 29140480991253) (lf 136903762043033) (lf 3162411)) (node (lf 819738705199775878) (lf 516151) (lf 140202833862871) (lf 92368640737296)) (node (lf 29139809902597) (lf 1035945575865442438) (lf 9150666052579048063144) (lf 1736788))) (node (node (lf 40134925950983) (lf 15906349229) (lf 123709085573265) (lf 141304358887647)) (node (lf 29138736029701) (lf 105015777091735) (lf 6241869851) (lf 3178821)) (node (lf 119307817394325) (lf 4161241136) (lf 9445746397716005126304) (lf 123155503644696)) (node (lf 810742502202318980) (lf 8560262142083443769480) (lf 69826572574767) (lf 1884262))) (node (node (lf 84122371432581) (lf 11745419407) (lf 51132995625029) (lf 141303889133792)) (node (lf 99516339658901) (lf 136901614182553) (lf 12839366271999406669852) (lf 3178833)) (node (lf 120407060603027) (lf 11953940561512800755716) (lf 60480052543558) (lf 98967321215016)) (node (lf 127005875314855) (lf 7315497029) (lf 62129856716849) (lf 127005875314855))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12523f5c33f06c5 0x147c24a47ed8736 0x38c0a447ef8742 0x76c19782ca8fe3) (w 0x75416541db820e 0x11cc24b47f3820e 0x1fde31186588feb 0xb123fcc5230935)) (q (w 0x1ff615687fb81c6 0xb523ffc5450945 0x72c11b834f03ce 0x1a0c34486ab0d86) (w 0x200600386810d0e 0x195a401c1210291 0xc540c248058bae 0x532403c197033a))) (q (q (w 0x189416b480980d6 0x125a406c6591017 0xab416b480f8c56 0x121a409c12d1023) (w 0x4b424c481588e6 0x125a40cc473102f 0x206e239812d0a6a 0x207629e83ab0949)) (q (w 0x1f9a40fc11b0ff1 0x15942bf48218c66 0x1c8639587209047 0x20963d784bd0f85) (w 0x209425c84c90f59 0x209e2de8648904b 0x164a414c6270ae5 0xebc2c9482b83fe)))) (q (q (q (w 0x20be1d784a8905b 0x1292418c6230ca9 0xd0432c48338762 0x20de2db8648906b) (w 0x9c6138826d05a9 0x158a41cc383091d 0xab4163483b88d6 0x20fe3198796907b)) (q (w 0x1bea420c6210ae5 0x8dc1f486c70e26 0x21160fe82ea9087 0xb2a423c3b1001d) (w 0x1a443644849839e 0xec425446c9846e 0x213631485729097 0x1dfe3bf82f50f15))) (q (q (w 0x1dfc17d82f10f01 0x1dac17a876c8eff 0xf7420483de8f03 0x213e129823e8f17) (w 0xe0c28980fb091d 0x214e1aa823e90a3 0x20ca42ac4730911 0x6bc0b648338a72)) (q (w 0x2166325865890af 0x8da42dc62b0911 0x7fc17546c78d8e 0x139c20783f090bb) (w 0x217e2b085630866 0xb1a0bfc17f09d9 0x1fdc24b48618c4a 0x219607f817490c7))))) (q (q (q (q (w 0x4d4433c131001d 0x21ae0e082c890d3 0x5b2436c5131071 0xa641b3486f811a) (w 0x21ce1a082d490e3 0x5d243ac1c10585 0x18ac162487781fa 0x21ee1a3836690f3)) (q (w 0x1a1a43ec06d0e75 0x1c361887f8e62 0x1c43f86f69103 0x7410c487f87d2) (w 0x221615682c29107 0xd9a443c7310ded 0x18a416a48898682 0x223615682d49117))) (q (q (w 0x15ca13fc27f014d 0x14a42a7488f8382 0x1a3e348868e9123 0x1a4624286270add) (w 0x1252449c3710795 0x70410b489588e6 0x22662908894912f 0x79444dc3411119)) (q (w 0x13e40748486913b 0x22860dc82c6913f 0x122a451c44d0a9d 0x11342a848a586e2) (w 0x22a616e8668914f 0x22ae30e82570c29 0x199a456c11b0fe1 0xb6224ec649093a)))) (q (q (q (w 0x22ac2e948af855a 0x88410348ab8c2a 0x11341e748b184ee 0x22d6090849a9167) (w 0xf3a45bc11b0299 0x43c0a648b980de 0x22f61b884849177 0x1a263448687000d)) (q (w 0x22fe163862b090d 0x185c30e840d0ba5 0x2306037814e8ba7 0x532461c3710799) (w 0x145c25348c580d2 0x232603783cc918f 0x232e3c683710f21 0x522466c6c90e5d))) (q (q (w 0xa141b348cf821e 0x234e071883c91a3 0x8da440c881046d 0x1bdc1f446c38d86) (w 0xcbc196823e91ab 0x235e33887e2865b 0x8ec1ac48d98fd2 0x113444943598ba6)) (q (w 0x8841ac87e311b7 0x9f416e87d9040e 0x1ed43f4849d0cd2 0x162c2c48055072a) (w 0x43c2534221875e 0xd6602b814e85bb 0xe5446dc8db11b1 0xebc11087d90f6a)))))) (q (q (q (q (q (w 0xa6444b42218c5e 0x237e42d82c691bb 0x1fc2470c0e3058d 0x29c05a48e38232) (w 0x239e04b819c91cb 0x1962474c11905b5 0x23b643988eb8c4a 0x23a2477c4f70909)) (q (w 0x23c63d3834103ca 0x1a063418681000d 0x882341c62f0fb1 0x38c0a7422191e2) (w 0x1e24037883f11e3 0xebc3da822103fe 0x20fc0e087d88443 0x8843b348f38c5e))) (q (q (w 0x1dec27c84868443 0x23de08d814891eb 0x153247cc395103d 0x48424c48fb89f2) (w 0x1d9c47c87ca91fb 0x4740a642218442 0x240614c887a91ff 0x2332481c33f05b5)) (q (w 0x196413985e70676 0x70410c48cd8caa 0x241e19f8366920b 0xba2484c29906d1) (w 0x37c0a746438c86 0x18c411087be9217 0x26415180ba8443 0x243e04c80b6921b)))) (q (q (q (w 0x1dea488c06f1209 0x32c074816f035a 0x224c227875111be 0x1e243ec88f306e2) (w 0x4e431787bf0f6a 0x7fc41f8395097e 0x22ca489c22105f2 0x1a1c2e4800700be)) (q (w 0x93c39987310e36 0xfa416186f30dee 0x3ac27884f70c52 0x1214447857501ae) (w 0x11cc479837111be 0x1f2c3da87890fb2 0x2ca343c62f0f7e 0x106434346f780fe))) (q (q (w 0x1541ca89130776 0x237220cc83f03fe 0xa5c43d468783ca 0x1a1c44c88d89167) (w 0x1efc3e587890fb2 0xebc26686490c5e 0x18c40ff883f072a 0x10642c4822105f2)) (q (w 0xcfc44644198c62 0x133417f86488d0f 0x10cc13e83bb040e 0x22643f486670cd2) (w 0x162402a83950f96 0x1efc20c82210b16 0x23743f148998c62 0x81c3c482390ba6))))) (q (q (q (q (w 0x12fc32482ff1162 0x162402a81e51132 0x106441f82210b16 0x1e9a110c62f0fb2) (w 0xebc3da88db113a 0x1efc31787d9072a 0x88441f84190c62 0x1e9c1ca88168443)) (q (w 0x1efc11087cb08e6 0x5ba110c4190c62 0x3a416244198196 0x205e1b8888e8ba7) (w 0x1bda44cc3470cb1 0xc5419846f7812e 0x236e04881749163 0x129a489c29706d1))) (q (q (w 0xab443a49158272 0x199c21983ba922f 0x2466324849d099a 0x246417c82ff040d) (w 0x1543f4866904fa 0x246e23988fc9233 0x1d9c3d388b50f95 0x162c3338517072a)) (q (w 0x14fc474879e916b 0x19a419a81e50cce 0x1d7c29f866691d3 0x8842c588b511d2) (w 0x1f52454c58b1152 0x199c21983bb098e 0x1544548649093a 0x1fa4110858b0b12)))) (q (q (q (w 0x12762c4858b1232 0x123a454c4730931 0x18bc3e748b586d6 0x794319878f11ba) (w 0x19cc11086710fa6 0x1a1a474c49d0fd2 0x1e140ff879f03ca 0x19cc319878f11d2)) (q (w 0x1276110849d0fd2 0x15c244cc5351131 0x246616388e98c52 0x103630e840d0c2d) (w 0x126a30bc06f0435 0x15fa48ec39b0a6a 0x248624c891f8c4e 0x16fa491c5d70ca9))) (q (q (w 0x8ec1ad492588d6 0x240a049278472 0x14f425149298016 0x24b629c84a29257) (w 0x1d12497c13b0951 0x1602498c06f00d2 0x1cd437049338aca 0x14c02a82ea8dc3)) (q (w 0x24de21a85f8926b 0x24e62f085e31085 0x82249dc6270b05 0xbac174893504fa) (w 0x24ca49ec1390952 0x18842bf493f8bae 0x250e22e85609283 0x165a4a2c08710ed))))))) (q (q (q (q (q (q (w 0x25262ea8947872a 0x252e3e585350fd1 0x4e4254858905d5 0x253608782ea8b13) (w 0x253e0b9801f02dd 0xf424a8c4ef091d 0x2556036895388a2 0x129a4abc39b0935)) (q (w 0xe6c24c4959895a 0x213e13c884e92b7 0x1a4aec04d0b25 0x14fc252468f8d1e) (w 0x25862cc859292bf 0x1f2a4b1c06d07a1 0x214a4a5c94b0fea 0x8f4199485386ae))) (q (q (w 0x259614082e68667 0x259e174827d05d5 0x50a4b4c53f094d 0xb920a1c00b0012) (w 0x18124b5c1e5066a 0x1754337496d8bae 0xa5c3a7496f866a 0xcd417349718532)) (q (w 0x25d642982e892e7 0xe6c4bbc5650b05 0x25ee2c3866692f3 0x19aa41bc4c7106d) (w 0x221c371497d866a 0x1e9a443c37f07d2 0xdc43ec497f825a 0x9640f049818f6a)))) (q (q (q (w 0x13c13f4027804e 0x78625a881c809f 0x1bda13fc677106d 0x12ec42546f7835a) (w 0x20de08d891c903b 0x1a481c12d1205 0x1a14003468d8d1a 0x1e34580068d0b)) (q (w 0x8da345c6bf046d 0x1b1411b46bf8d82 0xade36782b6846f 0xfa2360c6f307d1) (w 0x1be41f446c58dea 0x1bce37d83e88d9f 0x159a1f4c6fd07d1 0x1c5c2b346f58e32))) (q (q (w 0x159e38a85668df3 0x194237dc7390ca1 0x1ccc35a46518e6e 0x1ba639986e88d6b) (w 0x1b02345c7330d15 0x1ccc2b346c18e66 0x1a8639a86a08acf 0x1b4a356c7350d59)) (q (w 0x1cd438e46d38e6a 0x1a1639a86848dfb 0x1b1235fc7350d7d 0x1cc435146c58e6a) (w 0x1abe39886ae8d47 0x1b8a35cc7310d71 0x1cc437646e38e62 0x1e39580068ddb))))) (q (q (q (q (w 0x1b3a11bc72b046d 0x1c4c34c46cf8e56 0x1a76389869c8d33 0x1b92353c7130d4d) (w 0x1c4c37746e58e26 0x1c1638987048ddf 0x1a32387c7130e1d 0x1c4c379468d8e26)) (q (w 0x1ace36e86b28de7 0x1af2354c6dd0d51 0x1b7434b46bd8dba 0x1b6e36e86da8d2f) (w 0x246236ec629058d 0xcfc40947138382 0x1c5e0e085748e2b 0x1c660e0884d0585))) (q (q (w 0x220238ec3250ef5 0x6fc395c2b1055e 0xf82398c2c9058a 0xe362d6846b071a) (w 0xb5a399c32506d1 0x78a39ac33f025a 0x204a39bc22b04a6 0xab4162473986a2)) (q (w 0x24661a38362909b 0xf7a48ec0e90911 0x24624c1c46b0b76 0xffc4214985864a) (w 0x261e2b885730492 0x126c23d839d0d11 0x14b43794989892e 0xcfc3d4498b8a66)))) (q (q (q (w 0xa741b3498d868e 0x264609a800e931f 0x264e2a0845d0ab1 0x8ac1738355109d) (w 0x213e0ff85a5045a 0x265614d80690439 0x9e16580270339 0x265e23b847510fd)) (q (w 0x53a4ccc44d07a1 0x11242a8499b81ba 0xb2c0dc8572933b 0x122c24280cb0c4e) (w 0x16c4cb8486933f 0x12aa4d0c14f00c6 0x216c16249a38a2e 0x7a40f78880934b))) (q (q (w 0x26a60898688934f 0xfa24d5c51b10b1 0x180a4d6c4430892 0x3640a749af8b8a) (w 0x26ce0f689329363 0x86a4dac51d0a99 0x26824dbc14d05a6 0x172a4d0c4f901ba)) (q (w 0x5224dcc6f30e46 0xb5a4ddc11301a2 0x26fe08989bd856a 0x38406881170d1d) (w 0x12124e0c14f029a 0x146c2a649c389e2 0x13c44da49c589e2 0x271e0888148936b)))))) (q (q (q (q (q (w 0x4640a449c981a2 0x16c4e486889397 0x23544d689c100c6 0x27362248443136a) (w 0x8de19582370dad 0x1a924cec4f71339 0x70c1be49cf800e 0x1ffa4e8c56f0ae2)) (q (w 0x33434649d38756 0x2684221855093ab 0xb524ebc99d09f2 0xdc41e849d98c4a) (w 0x45c0a649db80de 0x4744d449dd80b6 0x277e037814c9353 0x153a4f0c11905ad))) (q (q (w 0x26b41f486070852 0x27364e6855093c7 0x27962b8856503f1 0x8c42e381bd042e) (w 0x1b6c4e0832b00b6 0x273427889e30d7a 0xcfc4eb899d0572 0x1f641b48367060a)) (q (w 0xe424e6c2990f7e 0xdf2014c4110052 0x275e10e857500c6 0x195a4e6c6391399) (w 0x196a4f1c26704d2 0x1a024f3c26704d2 0x15b40a682190082 0x121403480e101a2)))) (q (q (q (w 0x1c1423a8455090e 0x172438d87230d82 0x15442a683f9083a 0x27a61e082490adb) (w 0x8624f5c11710fd 0x27b602d814d0082 0x115438089b50d89 0x15442a6841d052e)) (q (w 0xf044f4869106ee 0x1c6c2e449e9939a 0x9241fc89ef8d82 0x15b423a88bc93e3) (w 0x153420e824913e2 0x2604348456d8aa2 0x15b64e689e90ada 0x27ba4f4c0630431))) (q (q (w 0x27644f149f18492 0x15d24ecc26704ca 0x1b0437f49f38036 0xebc25149f588aa) (w 0x27e612485c893ef 0x6c1be868f0dcd 0x27f625784a693f7 0xd8a4ffc5eb0ccd)) (q (w 0x84c16c4a018346 0x6c0a74a03829a 0x70c0318575140b 0x280c089811d0d0a) (w 0x1bf44fc89d10c52 0x47622a87010dc2 0x3a4e8c6290b05 0x1efa501c13d0276))))) (q (q (q (q (w 0x15b62b68a078c72 0x2826133826505b5 0x160a4e7c9cf01e1 0x9944994a0b8086) (w 0x3840a74a0d84d2 0x15942b84a0f80c6 0x122c1bb89969423 0x10a42bf4a13890e)) (q (w 0x1bc1be4a158846 0x1a3c4e786e7029e 0x28160318a04942f 0x53c0a680bf0d1d) (w 0x282a50cc2150386 0xfd41be4a0b8082 0x28761fc89f89437 0x27ca50fc5650add))) (q (q (w 0x28644f449f38386 0x27a638d87250d02 0x15d250cc9dd1431 0x140a510c3fd0806) (w 0x1c34511c0d1019a 0x289646a86cf0d12 0x1c92513c40313e1 0x28ae4fc8a298d92)) (q (w 0x3c627884f301e1 0x28b619d864d0cb1 0x13dc27d8117139d 0x27cc4f54a2f817e) (w 0x27ae05f84d9144e 0x1a3a518c48313f5 0x13641f48a25138e 0x28d6201856e9467)))) (q (q (q (w 0x334371870b0a05 0x28c62418a3106fa 0x27ae0a689eb029d 0x168c51bc3af0b19) (w 0x15945054a398bd6 0x273429389ea9477 0x1b124f5c2150ada 0x115438086a101e2)) (q (w 0x1a9407883e88d43 0xae44ee8a19000e 0x5340a780bf0386 0xc240d540f1842a) (w 0x1a24361833906c6 0x3c421086a593ba 0xa1c2b689eb0a9e 0x53c05f81c3051e))) (q (q (w 0x53c5178215029a 0xae410a81c3029a 0x288451940f18ada 0xdf44fc857493d7) (w 0x34438086e10dfa 0x27ac2a786a108aa 0x1bc0a48a2113da 0x288a350c14d00c6)) (q (w 0x27e439189e90e1e 0x1a841f38a310aea 0x52403780630426 0x1a8651089ed029a) (w 0x15d450d84f10d89 0x1c0437086fd13f2 0x2792370ca2108aa 0x1a1439286b713f2)))))))) (q (q (q (q (q (q (q (w 0x8640a780bf0d1e 0x27ac370854e8dfb 0x108408886a48dc3 0x1bc37085270a9e) (w 0x28844f6828f0dfa 0xae414b82870d42 0x1c6c35a81f88d4b 0x15d42b989f90aca)) (q (w 0x1a940318a050432 0x273407889ed1442 0x532078c2870ada 0x53a352c2150232) (w 0xc7c1098a170906 0x1b1c19b836305aa 0x27e42ba85710c52 0xa1c347868d0e4a))) (q (q (w 0x472109ca21051e 0x13641d4854f1192 0x1ba4387850307ce 0x3644fc871b0e46) (w 0x8640a7857503da 0x84c0318a0f140a 0x27b451086a10226 0x273415c80f10d4a)) (q (w 0x273a078c2970ada 0x10842a7411d817e 0xbe017800e8427 0x23fa210c44f07a1) (w 0x3c43ec456d80b6 0x19bc2f5867e81e3 0x1af437346a18cd6 0x872352c9d703f2)))) (q (q (q (w 0x271a35ac1c300c6 0x1b44346832b019a 0x1a92066c68b0d8e 0x8745108a1100de) (w 0x3340de824f042e 0xda41b3830513ba 0x12bc41740cd8d6a 0x1b461a183668d4b)) (q (w 0xd9c19f82b9019a 0x1adc0888684819b 0x120c0a489ed03f2 0x93c10b85751422) (w 0x1ad41828237037a 0xd9c1a182b909f2 0x1b8607880cd06d2 0x15d416984830291))) (q (q (w 0xcac0de824f042e 0x26ec2b680070dae 0x1ad406684f90dc2 0xae41b48367060a) (w 0x17ac2ca400781e2 0xb4e0dc8574819b 0x115406886890e05 0x1ad602d80691426)) (q (w 0x1b861fa83f90d21 0xc1413581bd046d 0xda41b3821d0436 0x1b8420e86b51342) (w 0x1ad650785510a9a 0x86c2428041132d 0xf44370843d029a 0x1bc1b8814f01c2))))) (q (q (q (q (w 0x1bf632686568dd3 0x1ad2381c11905b1 0x3c44e682b90dd2 0x1e3ec8a07000e) (w 0x163a078c5c30c3d 0x1b1a2e1c5a30bd6 0xd9a35ac287051e 0x4f425446e9868a)) (q (w 0x19aa4d0c3b10e37 0x28b442149bb90a6 0x273623a8484938f 0xf320c8c3fb0321) (w 0x15942b943fb86ea 0x26cc2128582939f 0x27da4ebc1ed0aca 0xebc1ef49e5895e))) (q (q (w 0x27ae20e854c93d3 0x1a224f6c5290fd1 0x27764ee89c9141e 0x146e292851b0de5) (w 0xd9a4e1c4751385 0xe5425549b7936e 0x12a250bc10f140b 0xeac1f84a198772)) (q (w 0x11941c383e09437 0x1e2c1c983dc870f 0x20361a0880c9447 0x164c2c68281040d) (w 0xe1e0418386840f 0x28be1ef802307ad 0x17da518c39307ad 0x19ac3338a338506)))) (q (q (q (w 0x28fe2ea8932947b 0x672520c5ef1155 0x1ac2104a438136 0xf2c211854e8843) (w 0xa2c3684a45887a 0x29265068366948f 0x292e00c86af0391 0x293608c833f05ad)) (q (w 0x153a527c3950945 0x27ac2a84a15942a 0xcf40f882d493d7 0x294e0f982d894a3) (w 0x295620f841b0afd 0x149c2a74a15942a 0x29660fd82e694af 0x72252dc5430945))) (q (q (w 0x3842454a5d849a 0x12742c74a5f86f6 0xef2530c6530b1a 0x153a2c3c587086a) (w 0xd041b14a63889e 0x299e2fb866894cb 0xef2050c0a10171 0x12c4ae40b9809a)) (q (w 0xbac025817092bb 0xa042c5820894d3 0x1fc0ba4a6b80aa 0x4e42544a6d81fa) (w 0x29c6291854c94df 0x129c539c4330779 0x175c32d4a758952 0x29e61a3852914ef)))))) (q (q (q (q (q (w 0x5d253dc12d0fe9 0xdfa53ec16f0092 0x1fb236fc6810dbe 0x8842c7493b9276) (w 0x148c2a74a7f8b1a 0x259614189649503 0x1a3a541c24d13dd 0x2624542c115023e)) (q (w 0x15ca543c8d507d2 0x1ac4a94a8986e2 0x187e235861e92a7 0x121a545c46b0ac1) (w 0x2042270c4d909c2 0x2a3e0878a8d867e 0x5224cdc06f1335 0xa5c1b34a9181ba))) (q (q (w 0x2a5604288769527 0x23ea54bc0db0291 0x12d42ac4a998a42 0xe2c2474a9b88d6) (w 0x11c42af4a9d8212 0xbec0eb82ca953f 0x27604e88069543 0xf72551c09102e1)) (q (w 0x28bc5184aa5875e 0x129c21984a89463 0x2aa60718802954f 0x1a1a4f0c2ad13c1) (w 0xd0432b4aab83da 0x2abe1a889e0955b 0x2ac62518053094d 0x1292559c0a50355)))) (q (q (q (w 0xa644834ab5876e 0x14425d84a8956f 0x14425b84a89573 0x12a255dc3b90b26) (w 0x6bc2ae4abd80a2 0x196c2ea8594957f 0xab41a082d69583 0x2b160f689029587)) (q (w 0x156a563c3250589 0xe141ec4ac988c2 0xcfc5494acb88c2 0xe261c4848e959b) (w 0x7860f0883307e1 0x2ad2419c53f0ab1 0xe3255ac53d026e 0x2b2c0f0438d810e))) (q (q (w 0x78603e81370762 0x5b2565c33f131d 0xd041b04acf80ae 0x16561d7859495a3) (w 0x164a569c2990c0d 0x169c1d782071572 0x2ae618d8362840f 0x128a2e0c20d0b81)) (q (w 0xcd41764ad5877a 0x2b6623583e095af 0x8aa56dc32506c5 0x1f40b94add83fe) (w 0x29a609a8a6895bf 0x874570c2c106d1 0x2b9633a89fe95c7 0xba2573c26f0bd1))))) (q (q (q (q (w 0xa5c10e4ae98272 0x8c016817095d7 0x2bbe0268a6e95db 0x156a578c33505d1) (w 0x12f44174af38a2e 0x2bde14b835e95eb 0x2be6264809102e5 0xd82468c33511a1)) (q (w 0x1ae40fc4afb861e 0x115c38286ba95fb 0x2bfe12685c88e0b 0x2902041c08307b1) (w 0x290633a83eb08ba 0x3a407c80f05b1 0x17e2580c0f301fa 0x12341c9427b84f6))) (q (q (w 0x13641f4448d805a 0x9bc0fa4b038806 0x209a582c57f0b06 0x3ac3474b0785ee) (w 0x11841f84b0981ae 0x7c112445988b2 0x1cac1624b0b8056 0x11cc08d84968e57)) (q (w 0x4e425c84a4961b 0x2c462cf882a961f 0xcc611c823d0661 0x4bc16c80450931) (w 0x2c5620d83a69627 0x194258bc5230fe9 0xd1c4314b198de6 0x11cc4ad4b1b8a6a)))) (q (q (q (w 0x2c7e0ff82e6963b 0x22da590c2550449 0x162449e4b2380de 0x211609e88448b13) (w 0x50249ec11b1635 0xb9c18c81fd018e 0x19bc28b84968283 0x20c641884968633)) (q (w 0x19b258dc43b0a9d 0x268a592c5d50a2e 0xf0c2a549a3872a 0x163c21a83ba964f) (w 0x4d403d816a9653 0x2cb62f58a609657 0x20ea597c4cb0c91 0xd1c32d483b8992))) (q (q (w 0x236a599c5311663 0x43c58b48db8992 0x5ac04884ce962f 0x32c45a4b3582de) (w 0x2cde048816c916b 0x18b2216c42d0ac5 0xfdc2814b398c96 0x11ac26085629677)) (q (w 0x2cb62d08b2c967b 0xbaa59fc133105d 0xa25a0c1ff05ea 0x674014c48f0c6a) (w 0xba25a2c31b1687 0x1232331c4a70cc6 0x180450e448d881e 0x287625e8b3e8c03))))))) (q (q (q (q (q (q (w 0xe324c9c6751325 0xbd4595438d8992 0x29d60068a749657 0x153a0f0c4bd03c1) (w 0xfdc3704b3f8a42 0xf740168a228dc3 0x2d260e0883c968f 0x2d2e27884f707d1)) (q (w 0x27525a6c565111d 0x21f43ae40d981b2 0x171c2f4487d9262 0xb1a498c7290d86) (w 0x19d454f49d5838e 0x12245848b4a953f 0x12625a8c8bd169f 0x2d4e1cd847b022a))) (q (q (w 0x2d56182830705a9 0x9a4133888b0b01 0x2d5e090814a9117 0x2d6623584c10ab1) (w 0x3a5adc115092d 0x4325aec1370266 0x15ba086c00d0012 0x2d7e313836f0b8a)) (q (w 0x2d8609382b505b1 0x2d8e340869f01d9 0x5ba5b2c2430399 0x203a5b3c13301ea) (w 0x148c451480f8242 0x14d41a8886296d3 0x2bfc2b74863825a 0x157257fc6270ae6)))) (q (q (q (w 0x14fc255442d885a 0x994137860696d7 0x14402a84a496db 0x12402684a480a3) (w 0xffc2e3884296df 0x24b25b8c5730ae2 0xe2c0414b73875e 0x46c29684968107)) (q (w 0x202e405865696eb 0x1fea5bbc6f1074d 0xfdc2a64b79855e 0x7f41164b7b8a9e) (w 0x1aec0fb4b7d80f6 0xbd43d34b7f8d1a 0x1b3c3864b818ece 0x6aa59dcb3b1707))) (q (q (w 0x28da0d4c1a9007a 0xa4c421459d8b3a 0x153c5bd8a3793ea 0x1ed42278750970b) (w 0x96c1298618970f 0x1866340869284b7 0x1a34358407580ea 0x1ae40fa46938396)) (q (w 0x14c432d4b898d86 0x2e3622686069717 0x18b450984dd1631 0xda419b86b49633) (w 0xe5c1e54b8f86c6 0x18a42c04b91887a 0x4ec2534b9385b2 0x2e5e0e082c6972b))))) (q (q (q (q (w 0x861168021044d 0x97e130825f0339 0xb0c16280190d25 0x14c41cb849484c3) (w 0xe7458486f48a63 0x7141614b998736 0x8041dc85929737 0x2e7625e886e8403)) (q (w 0x23525cfc0bf16c5 0x19ba5d0c51f0a32 0xc942e94ba390a6 0x2e961b6887e8ba7) (w 0xe2c08284c5091d 0x123c00f83d8974f 0x48416b4ba98716 0x32c41e4bab855a))) (q (q (w 0x2ebe2cc858e975b 0x2ec646a86ed074d 0x5d25d9c13905d5 0x22325dac173018a) (w 0x70445f4bb783da 0x2ee6071814a917f 0x86a407c1ed101d 0x4140ba4bbb83da)) (q (w 0x2dde3478b76977b 0x2efe16c862b11f9 0x5c25e0c1350775 0x5ca5e1c13301ee) (w 0x3cc0074bc58272 0x6b4580816c978f 0x2f2e142887a9793 0x122a5e6c053077d)))) (q (q (q (w 0x124c16d4bcf8582 0x93c2b84bd192ee 0xc8c3644bd38496 0x7541154bd5863a) (w 0x2341ef4bd7810a 0xabc15889a697b3 0x2f765588ad497b7 0x27460f689d110e5)) (q (w 0x2d325ecc4bd17b1 0xe6c49d4bdf86e2 0x186630c80729277 0x1b0a5f0c24b06d1) (w 0x7b416a4be38d5e 0x7b45e8880e97cb 0x22561cd8894901f 0x5b25e8c06f0439))) (q (q (w 0x85a5f3c4a90172 0x15455e4be9934e 0x2fae02a83bc957b 0x21522edc5db1085) (w 0x4e4331485586e2 0x21960d6886497db 0x2fbe2e385c51085 0x5225f8c3710911)) (q (w 0x29742b74bf38226 0xacc16a4a5d8ae6 0x38c1b889a485ab 0x6f4147821c97eb) (w 0x70c1bd857297ef 0x7bc1d1897697f3 0x2ff600c857297f7 0x11141b78a350aa1)))))) (q (q (q (q (q (w 0x17434286cc97ff 0x1bf2600c29f00ca 0x1b843044c038676 0x1bc1e84c058b8a) (w 0x1b0c0f58688980f 0x302e17782e89813 0x180a606c29506c1 0x1542301c6070492)) (q (w 0xe45df4c0f89ee 0x1a3a608c1210076 0x1afc35b4c13808a 0x305e1fb8608982b) (w 0x1b1a60acc1503ed 0x201260cc3450676 0x8c2474c1b9282 0x307621283e88047))) (q (q (w 0x307e17281e50b09 0x2452610c1e505b5 0xa5c3994c238972 0x309e3108580984b) (w 0x210a614c5d71246 0x1b41e74c2b883e 0x201e04b8806985b 0x181a617c6271429)) (q (w 0x83c4464c3184e6 0x9cc2c04c3386c2 0x4140b84c3584d6 0x2a8e25e8aa2986f) (w 0x20a261cc43b07b1 0x18ac44f482986e2 0x12f459b4c3b8ba6 0x30fe0758688987b)))) (q (q (q (w 0x310602d811f0295 0xec621c0450435 0x10743034c45874e 0xc9c60c4c478852) (w 0x10c5cf4c4986d2 0x312e23987f5092a 0x70e00981c30439 0x9ac182824b0d8d)) (q (w 0xda410d821d0d1a 0x31360a3811f06ce 0x2f8610b8be10399 0x2a1434783a30931) (w 0x86c01b88a8989f 0x2e2a0f7c1ef0746 0xdfc44386e51832 0xc3418383609153))) (q (q (w 0x2c0c2b742b7856e 0x138c46a8377090a 0x31343fa84990846 0x18b406880e108e6) (w 0x313c3468689056e 0x7bc06880e108e6 0x28d424241ef8aca 0x10942f4430d86ee)) (q (w 0x2844107893312ee 0x2834392872f13f2 0xfa42958a2c89c7 0x83c49985e10d8e) (w 0x1c9427189f91422 0xa1c1478c4f0d1a 0x6f449c452b97f6 0x14024fcc933042e))))) (q (q (q (q (w 0x1402367c6cf0e1a 0x125454284e10e22 0x121c24483fd0932 0xf9c280470d88e6) (w 0x7bc14c852a9717 0x7be2398565061a 0x23dc06880e10572 0x126402d8c428a57)) (q (w 0xd7a621ca850d1e 0x31461358c4f8656 0x2fdc10d81f9046a 0x108c1d34147828e) (w 0x108c6224c538932 0x313423987f50932 0x3842398c430de2 0x51c3fa4c4d81a2))) (q (q (w 0xfa436a86b709b2 0xe741cb86890d0a 0xdc445e86e11192 0x11cc6218c4d13b6) (w 0x34407080dd0572 0x2c3408d8c52828f 0x384239868f0de2 0x188432b46d581a2)) (q (w 0x47c02d814c98a7 0x115a36ac6d518ab 0xe741cb868f0e0e 0x276c1b886e11192) (w 0x17f406880e10daa 0x28920a3c147052e 0x22f41ce86e109b2 0x108c070847313b6)))) (q (q (q (w 0x1b5614c87e288af 0x46c24c8457189a 0x14ac0a38b0d08e6 0x3840f7414791ee) (w 0x13c446a41ef81a2 0x12545bd854d0836 0x1542295c4730a9e 0x2e84383cb4b0dc2)) (q (w 0x2a14344852b0a3e 0x1bc5bb48c9823e 0x12640a6851f00b6 0x7bc23988c90fea) (w 0x34407082b9028e 0x21fa0a3c78911ee 0x2ec40f7c1ed16c2 0xff41b8837b1822))) (q (q (w 0x121c2448b5709c2 0x1fd423988fd0846 0x6f450848c98242 0xcf41a089310d86) (w 0x203c4d98689066e 0x115c5bb480f97f6 0x15b406880e10846 0x232407080d1101e)) (q (w 0x1fd423988fd0846 0x51e0a387890242 0x86410e826503f1 0x1c2421186c088af) (w 0xff427085010e1a 0x1c3623984870912 0x1264407c0450431 0x1402464c11f00b6))))))))) (q (q (q (q (q (q (q (q (w 0x8c40fc48fd8e12 0x115c5b281cd0436 0x22e420e83e89263 0x124c08a8a850dbe) (w 0x310424383fd141e 0x12240a38b0d09c2 0x140245cc14908e6 0x2d944644a259742)) (q (w 0x23263598c430d1e 0xce41b183090349 0x29614386b5014a 0x24c2184c6510c59) (w 0x1a1434686b70d62 0x15ec37d862c96c3 0xd9c5f082b7060a 0x1a45ba80a506d2))) (q (q (w 0x1ac446489dd0d36 0x126402d8b770d1a 0xae406880e108e6 0x2ddc56288b700de) (w 0x14d445b806f00b6 0x22e406880e1028e 0x11cc08d84990846 0x2d9410d40a5961a)) (q (w 0xf1436f469b8432 0x5c0a748b9802e 0x51c31b87869193 0x31241b340a5814a) (w 0xb220a3ca2d0d6a 0x53a3c3c1c1064a 0x15f432d4ac59172 0x2d960718796961b)))) (q (q (q (w 0x153a052c8f7014a 0x31065a58be18836 0x310e19181c50591 0x196432d84dd1839) (w 0x2a1460ec68d1832 0xff4071837b1886 0x226208fc11f022a 0x1bcc0a34c4989ba)) (q (w 0x2cca47ec6c111fa 0xff462488fd084a 0x11cc2448495090e 0xadc14c84e291fb) (w 0x18b4060868d0d1e 0x8c462842b78aca 0xa5c10b81f9046a 0x1a5c2b5845700e6))) (q (q (w 0x1bc431686d30d7a 0x2ddc1d380c10dd6 0x125415bc043056e 0x6f462744e387fa) (w 0xb3c15986b5042e 0x1b642b281ed0c5a 0x138c093868d16ee 0x137427a84950086)) (q (w 0x1fd4052847307ce 0x1d9a0dec37106f6 0x83c49942cf814a 0xa644f885e91422) (w 0xc7c187836109c7 0x15943168b19046a 0x1c9c06083a70a02 0x1b1434786ed0e12))))) (q (q (q (q (w 0xff41f488d50d82 0xdc41bd8043090e 0xf5a187c4730912 0xd7a34bc5a308d6) (w 0x5e40c686d38d6a 0xcd438485010356 0x494174868d0d02 0xff408787a705e2)) (q (w 0x1fd423984950086 0x25fa0bcc1bd06f6 0xc3c2138179059a 0x121c24481bd059e) (w 0x11cc24a87f511fa 0x1a5c569879482f3 0x106c21283a10f26 0x494347430f872a))) (q (q (w 0x232c264830f07d2 0xff41b581790f1e 0x15a43fa84950086 0x122447e81bd06f6) (w 0x5e61678473090e 0x24c20dec07d001d 0x1b0446a86ab0d72 0x18b4168869a859f)) (q (w 0x1aac35e8930861f 0x1b7a2b3c5670dea 0x1a6e1fe8043024a 0x159c31684dd059d) (w 0xc3a060cb610182 0xb3e37a86b109ba 0x49c347868d07d2 0xe5c1e2839b0182)))) (q (q (q (w 0x10c1fe84730d36 0x159e17882ea861f 0x794087869b8f4e 0x743cb8a7b0432) (w 0x12543fa830f002e 0x220c36f430f88e6 0x1b6645c839b03da 0x1bd61b9839710fd)) (q (w 0x11cc243830f0911 0x5e605281790ece 0x1bd4347868d059d 0x1b6445c847306e6) (w 0xb3e1fe8043024e 0x210a187c68f1839 0x1b66516828717c2 0x7a61d081e91085))) (q (q (w 0x1b623c9cafd0d85 0x2f4c1b446d9851e 0x13c42b289f903d2 0x232e5f08bb09107) (w 0x10c51686d91106 0x13c43fa8473092a 0x138a36cc37107fa 0xa1c3798bb10e5a)) (q (w 0x220e20d8a8089c7 0xc2c57d44e389c6 0x220c37982b70ca2 0x18b215bc04309c6) (w 0x1a2429544e38616 0xff415b81270a57 0x1fd423984950086 0xdc41bd84f909e2)))))) (q (q (q (q (q (w 0x30215bc0a50db2 0xdcc1cb83c5059e 0x10c1fe84730fda 0xa5c14c84548183) (w 0x5c00e8a81043a 0xff436088870dfe 0x30444182cf89e2 0x1fd42398495056e)) (q (w 0x11cc243848902f2 0x30a44b58a768183 0xade102859282f3 0x39c27a84fd10fd) (w 0x4c00c821c8ca3 0x1d9c17887a68d83 0x115c1a38b0c8db3 0xa1c14786c30d72))) (q (q (w 0x4c00c86c10432 0x97c30d46ff8086 0x19d4176866510a6 0x1d9423881b1153e) (w 0x1da43ad87550e76 0xa640f2869b0ebe 0x1b0410c8285052e 0x32c62580130032)) (q (w 0x97e3fa810f09de 0x1ad410d80ad00e5 0x6ac1a1833903f2 0x106c21383970742) (w 0x1a3434a86b70ca2 0x39c0c7818b0d0a 0x125402180bf04be 0x1d9a039c7f508e6)))) (q (q (q (w 0x115a056c10f0d36 0x1a340a3418f8d6e 0x97e1b683e8828f 0xb22144c2890d85) (w 0x23aa213c1bb0646 0xb1c164821d06ba 0x1b0a332c017003a 0xb04191821704de)) (q (w 0x1ad41a383610cb6 0x3ac06b86890d1a 0xff4332830e8eab 0x2e7a187c489084e) (w 0x2fc02186ff028e 0x2940608a7b145a 0x51e3fa8473092a 0x19960dd82450591))) (q (q (w 0x199633289e70d85 0x1964212864b07d1 0x2f4c45c46ff8cb6 0xb1c164821d0c52) (w 0x1bfc1a986c30376 0x1bfa1a9ca2d0cca 0x1996143835d0d92 0x196c32584250d9d)) (q (w 0x7e410d48838cb2 0x1ae41bf83c50736 0xd1460c86c30dca 0x2162332c6651106) (w 0x1b7c40086f50696 0x49c41e81c10376 0x1fd424a8043055a 0x11cc243848907fa))))) (q (q (q (q (w 0x174c0e086649003 0xc3c15882c7058a 0x10c4008a2d084e 0x12241fe87f5092a) (w 0xc3a332c473090e 0x10c24386650006 0x19963fa8473092a 0x2ce23aaca2d0ea9)) (q (w 0xdc41b686f51732 0x1992400c0d708e6 0x125402181470eaa 0x2d82332c7f508e6) (w 0xf5a3aac01b06e2 0x22e6264846b0b5a 0x1c4c164824f0b91 0xff41a948fd8382))) (q (q (w 0x1a3c34484870912 0x1fd423984950086 0xf141cd845686a7 0xb1c15883529263) (w 0x11cc24481c106f6 0xb1c158830e92d7 0x7a435c8456861f 0x221a0f4c2190d86)) (q (w 0x19624fcc7ef0fda 0x196a57dc64d060a 0x279c10d8c1904de 0x2ec43798843078a) (w 0x2c3657d84f709e2 0x2c3421283971151 0xd4c15882c513f2 0x125402181bf0376)))) (q (q (q (w 0x13dc27884890fea 0xc3c239848712d6 0x11cc24a8043090e 0x31042a6430f8fea) (w 0x1254021830f1612 0x19940a387f508e6 0x1ad41a18360828f 0xabc15d830f8d86)) (q (w 0x1bd437c84dd0c5a 0x1a2434686df0736 0xff423981bf0382 0x186410e42bb8086) (w 0x1adc35a8a471262 0x1a24342868d0d86 0x137c55943538086 0xd740f4869d07ce))) (q (q (w 0x87413286b5052e 0xabc1a980170432 0x109c15d82c70592 0x121c244804307fa) (w 0x7a63fa8473092a 0xe5c1cd86f30df1 0xaec37983088577 0x4940f44309872e)) (q (w 0x7a605280c10fea 0xc3e3468689061d 0x137c18783390621 0x6ec07580d709ba) (w 0x1bea332c2c1057e 0xb0c316831d09ba 0xa2614882888d3b 0xaf435a8251061d))))))) (q (q (q (q (q (q (w 0x2fa2128c68d055e 0x862148c323063a 0x1b0c14482650c32 0xd0c36142898d12) (w 0x186410d430f8672 0x1b0c0d580a304da 0xc3c1af831f0312 0xf143aa40a38d12)) (q (w 0x8541e841898736 0xc3c280836107ee 0x3a40dd82c10cca 0x9b62418b090e22) (w 0x85c1b0834303f1 0xf1615782bd0d6a 0x2c24239826d0d3a 0xd8a136cb990736))) (q (q (w 0x6ec1608619861e 0x2fc07586658d12 0xf8c5c5469d8086 0x18b415e83688df3) (w 0xc423aac2170af6 0x1ad4187831d055e 0x137426f8755051e 0x2fa2188c68d0d12)) (q (w 0xb0c191831d0d6a 0x1404202840304a2 0x1be45bb868d0622 0x11cc136869d0623) (w 0x1c44346868901d2 0x3ac34286b71612 0x2372136c0bf0086 0x172436183c716da)))) (q (q (q (w 0x115c191831d0622 0x1c5c5a687191442 0x11cc241826d0382 0x1c94388868901d2) (w 0x3ac34286b71612 0x1b4a136c0bf0086 0x18b437a830f0c9e 0x24c40dd82bf0582)) (q (w 0x1a242398b9906da 0x3ac34286b70d1a 0x101605f86648623 0xd4e191831d06a5) (w 0x100420282510586 0x3ac18886df07fe 0x1d52128c043017e 0x189415783c50d6a))) (q (q (w 0x9440e083530586 0x1a34239826d090a 0x10c07586850d6e 0xa2410b4251817e) (w 0x294128426d934e 0x11cc24a81e9028e 0xfdc38242518fea 0xf4422b82970532)) (q (w 0x312c00980190d82 0xe6c0c484850ca2 0xd8a0c4c473072e 0xc3c35a8311863e) (w 0x28e34686890146 0xd4e147832706d1 0x10c05f8c4b0146 0x28e3fa8473092a))))) (q (q (q (q (w 0x1d0426481b310dd 0x1cc3c787590f1a 0x6c3608485052e 0x51c05281890146) (w 0x7a405f810f0196 0x1fd423984950086 0xff436f407384a2 0x1bea051c4870912)) (q (w 0x20f20c4c4dd0616 0x12120f4c0eb037e 0x29ec039425184be 0x2d3c1e1854e80e7) (w 0x97e1cb804308e6 0x11cc12f8b270909 0xc2427182c484bf 0x11cc15d86f50562))) (q (q (w 0x2d2c5848489078b 0xe5c23984f109ee 0x1fd412f84948803 0x2f84167425f88e6) (w 0xb3e12f8473092a 0x10c05f80eb0a55 0x10163fa8473092a 0x11cc16784df8912)) (q (w 0x1b7c1fa854a859f 0x121c24280bf01d6 0x11cc24a8043059e 0x97e039825f0fea) (w 0x1bcc316830b171d 0x232c1cb83090576 0x1e5c05682d103da 0x6410c849503ca)))) (q (q (q (w 0x1fd462580010026 0x13c40a380a508e6 0x30403984f909ee 0x2b6039854d04be) (w 0x225c58a8b6d11f9 0x1b1c14486f10e4a 0xabc347868d04da 0xdec1b8824f0562)) (q (w 0x1c4c16382c909ee 0x10140e084870912 0x1cc24a87f50086 0x51e0568473014a) (w 0x27cc14c8be113e1 0x13dc27c8c4b0386 0x2b403980a509e2 0x11cc24a81470182))) (q (q (w 0x2b42a68072815b 0x1ed421d8c2c80e7 0x2a7c41d855f0ea2 0x68c57b40ad8cea) (w 0x6bc0d9871d0ea2 0x1f543b387e3015a 0x2b627785170926 0xf12060c2af0d69)) (q (w 0x1f8c45c87b5073a 0xe543ea87670fb2 0xff427080ad0932 0x11cc244836b090e) (w 0x1bd2056c7e90a46 0x2c220a3c36d073a 0x51c1f484990256 0x68e06b847306da)))))) (q (q (q (q (q (w 0x68a0e1c4c91515 0x258a0d1c5330a5a 0x2a7c2af87510876 0x1ed40d1848509de) (w 0x11cc33a81af0386 0x70e074877b0a2e 0x70c12fc5230fa9 0x2b40e1c7670fc6)) (q (w 0x2b63f480a500e6 0x1c8c28f870f0df1 0x28842e489ef064a 0x1c4c27084270592) (w 0x9b60e08473090e 0x4ac24c803b101d 0x14b41f48b090513 0xaee1bb84730a66))) (q (q (w 0x29403981c304d9 0x1ca056c0ad0fd2 0x1b3a056c0ad0a6a 0x26e430485490e66) (w 0x1224270842707fa 0x70e14c8c47090e 0xfd4136c3ff0c11 0x3ac62381a3110e)) (q (w 0x100c60b42cf8a5a 0xb3c24282d18d9e 0x3a462384730a5a 0x311c26c82d0859f) (w 0xb3e14c82ce85a3 0x9b64d6826d07d1 0xc265848ae10511 0x70c14c8c4704da)))) (q (q (q (w 0x2d2a136c51908e6 0x311c13684850612 0xb3c23981c30532 0x2b403984730386) (w 0x70e0958498815b 0xdec58182b10d1d 0x121c2448713058e 0x9b623985330382)) (q (w 0x11cc0e082890576 0x288426c8a248577 0x1a2438882bb090a 0x3a407580d71612) (w 0x2b40e0828904da 0x30a056c07308e6 0x17ac5d740c3824e 0xe7402f83cc84db))) (q (q (w 0x70e1ce81c280bf 0x1e5c15dc6370fb1 0xc2606a8650859f 0x2ec21e2c0ad059d) (w 0x12640f682b50dea 0x4b429989030e6a 0x49c4de440588e6 0x138e00983d08927)) (q (w 0xcf4363450187ee 0xf1610683c48a57 0x645fc856508ad 0x3b607680010026) (w 0x3b222bc9651745 0x1222076c6a30d72 0x2fe40f7464f8612 0x15944eb8bfb061a))))) (q (q (q (q (w 0x1ca0f7c3c508e6 0x3a332c20d0a46 0x1dec05e81af128a 0x13243cb86d901da) (w 0x1a5c36a40ed8ece 0x1f7c24c8395188a 0x1a3c34bcbfb0256 0x29a437680ed01aa)) (q (w 0x14b426488d507d2 0x1f5436c87b50a66 0x1cc3cb87670f4e 0x22f433280a5015a) (w 0xdec1b584870196 0x11cc106848506ee 0x219c0b740ed878a 0x1a7626481af128a))) (q (q (w 0x31140d283390d69 0x4ac3768499007e 0x62c4c588d517f6 0x1a743bd84fd0612) (w 0x11cc3da84c914d2 0x19943ea84d9078a 0x32c10680730a66 0x2a7c60287e2807f)) (q (w 0xf444b182150ea2 0x1dec51086e1035e 0xfc02f83090d9e 0x13bc1e285170906) (w 0x14cc33287d509b2 0x249201fc20d00e6 0x2ec41ec83dd0af2 0x3c24c8087072a)))) (q (q (q (w 0x235434480bd024a 0x814492412b8992 0x24d4511869b07b2 0x4ac004813500fa) (w 0x235426486ed0d2e 0xdec1b883771302 0x14cc01f848906d6 0x1e9c3ea87e90db2)) (q (w 0x15a431e847308fa 0x3b43b384d9078a 0x83405280730cca 0x14d410680ad0f2e) (w 0x240a01fc20d00e6 0xfc0f78bb103d6 0x11cc2428377117a 0x8340398423078a))) (q (q (w 0xc343148734815b 0x19941e284730d9e 0x83403984d9007e 0x14b4056849881db) (w 0x8340398473025a 0x101424440ad807e 0x124c0f584fd0ca2 0x14cc19f890301da)) (q (w 0x2b426c803f08e6 0x1d5a01fc20d00e6 0x332039c03f014a 0x121a056c1ff0b4a) (w 0xab458940ed81c6 0x108c20e83ca8257 0x7be0958b088317 0x85604885bb15b1)))))))) (q (q (q (q (q (q (q (w 0x5064ba8141047d 0x2c120f7c47303dd 0xec24c43c59416 0x344542814d0d1e) (w 0xbbc039440588e6 0x22c3a242f185e2 0x124c60984988ca3 0xfa419f812d1206)) (q (w 0x1e9c332c5330a5a 0x205423984850036 0x12141bb82ba8d2f 0x2cda34bc69708e6) (w 0x90c1b0469d8992 0x7da351c2c304c2 0x90c1b4457b8af6 0xc7419186c68da7))) (q (q (w 0x1e9c38a87968dab 0x10141f446978d2e 0x1d7c071878e8dbf 0x14cc29686de8deb) (w 0x121c2428a5f06ee 0x7fc2fb452d88e6 0xb9c33a896507d6 0x214c4dd8ba3013e)) (q (w 0x75401882cb04ba 0x6cc0d78131001e 0x132446d8a6902e2 0x32c40a409f8122) (w 0xdac4c0809f04bb 0x27e178803f0f12 0xe541cd80ad0fbd 0x7944bb87de8dbf)))) (q (q (q (w 0x132404889828e0b 0x1d9c04f84848e1f 0x145c23985690a5a 0x1a5c29187d50fd2) (w 0x68c3da409f8576 0x2e043bd81af11b6 0x32c07180e90ece 0x27c3cb8487090a)) (q (w 0x1a5c16687890faa 0x27e01f84730a46 0x8520d1c39d0931 0x38c3ca42158992) (w 0x38c3b0439d8eca 0x4bc0d1452d8f22 0x68e42982e6825f 0x1cf234bc08b02e9))) (q (q (w 0x1c460d781b3131e 0xaea202c0e10809 0x11cc39a8629061a 0x1d9c48d84230d9e) (w 0x1c5e04f84d90f4e 0x1e9c3b380dd1005 0xcfc55c47178e2e 0x1c5e29187168e4b)) (q (w 0x1f543da82fb11b5 0xfc3c447418f12 0x210c19387ea8eab 0x12240a38bb103e2) (w 0x126402282b301ce 0x240c39a84930cca 0x1dec332c4fd067e 0x27c26c8473035e))))) (q (q (q (q (w 0x1ed23abc12d0a66 0x32c00988db07a2 0x122424c804516c6 0xff419f89030926) (w 0x51423986cf07ee 0x1d5c33282fb025a 0x97c3d3812d0eaa 0x136423987170a66)) (q (w 0x502249c523013e 0xb2c0e7885308ae 0xcb44298a588283 0x21220a0c141065e) (w 0x115e1ab8853065a 0x73c332cb210595 0x159c173815710a6 0x1d5e0fe85668e2f))) (q (q (w 0x19960e780850cc9 0x5023acc1350ead 0x50624888f70196 0x5043bd80dd11ed) (w 0x5063aa82f10ece 0x43c1718a3f0631 0x13240b842e383ca 0x25e43da43198122)) (q (w 0x7fc3ef82e30632 0xbc4239871703ca 0x1d5c00742e3859e 0xb8c07a810302a2) (w 0x145c12f81410eaa 0x199400741518926 0x159c173813110a6 0x7fc4bc87de85c7)))) (q (q (q (w 0x1d04171856783ca 0xbc401f82cf1656 0x40c3ac800e85c7 0x54417182f181ea) (w 0x148c24987550282 0x210a0a0c7970a2e 0x232438641518672 0xa7416842e38912)) (q (w 0x90c1a1884285a3 0xb241b48363055e 0x124e19280e90ba6 0xb8a332c6ab0395) (w 0x151c0a0847301c6 0x124a171c76704be 0xb8c27e84938a66 0xb8e0a0809f09b2))) (q (q (w 0x1f8a386c1af0ef5 0x1a5403886df05a2 0x70c1e583d10d0a 0x1e2417a88db0f6a) (w 0x122406580eb01ae 0x14cc36783f707fa 0x136401f84730f4e 0xb8c38681450a8e)) (q (w 0x70e04f814104be 0x13f40a084d90925 0x18b20e1c09f0386 0x1a1437d86b70af6) (w 0x122407580d703de 0x12641a6834907fa 0x4b440986cf05b2 0x27c26c803f0a66)))))) (q (q (q (q (q (w 0x11cc095825f0a8e 0x7be0a081c3055a 0x1aac316856b0395 0x30c34786810df6) (w 0x74190818d0652 0x3a441e82c50912 0x70c09582ad03de 0x136401f84730282)) (q (w 0x122204fc7e9013e 0x11cc2028a851192 0x1fd424a87671882 0x30e04f84730a9a) (w 0x53c2a780571871 0x5061b884008257 0x18b20c6c4350ccd 0x626347856b0312))) (q (q (w 0x10041cb814116a1 0x70e2ea88228283 0x6220a0c4730281 0x122416382c513aa) (w 0x3fc22b8c0a8313 0x1e243d3877b0f2e 0x13e4096810f0efe 0x30c04f87f50a9a)) (q (w 0x28443ec41ef807e 0x1fbc0dc81d313de 0x16ec15287df045e 0xb4612087e3109e) (w 0x114c3a881ad1219 0x25d41688a810876 0x2440a287a71702 0x1e243bd87b5025a)))) (q (q (q (w 0x13e4278810f007e 0x1fd4021814109ee 0x15340f78473092a 0x1d9a061c0c3013e) (w 0x50604f87f50236 0x7be04586370e95 0x1e9a168c6750fc5 0x7f400742e39322)) (q (w 0x1a6c2b387b48643 0x1d5418c87a7059e 0x30c3ea87f5021e 0xfc0a0877f013e) (w 0x1e9c190869a8653 0x43c19480f50206 0x27c0a087550fea 0x193a190c09f14f6))) (q (q (w 0x13d42398397028e 0xc8619087968653 0xd263e88b110f9d 0x2e6a061c0c30fa9) (w 0xc7436344018646 0x38c3b3440584c2 0x260458887de8927 0xd8c149830e8933)) (q (w 0x1324437456786d2 0x1dac3c1873f035e 0x6bc0d9873c8af7 0x1ddc05687788c9f) (w 0x1dbc187839b0e22 0x1db44ba83190482 0x2b61ca81af0f02 0x1a6e52386d50acd))))) (q (q (q (q (w 0xbd40b5808b0ea2 0xfc3c480ad0f4e 0x1a3407480cb021e 0x35c02180eb0d12) (w 0x1b7e23483f0815b 0x11cc24a812d0159 0x30c0a0809f0fea 0x310c30c40ad8642)) (q (w 0x51c00e86890146 0xc9427a82b10592 0x121c021870d0ba6 0x1ed2051c4730912) (w 0x4b60a28b8115f2 0x12643d34619821e 0xe5430c83c10736 0x28c3aa84730912))) (q (q (w 0x50404f87f5092a 0xc8423980ad0186 0x7419186928147 0x49c41e82c50312) (w 0x121c24480a3055a 0x1fd424a8043015a 0x27c01f84730642 0x43c3fa409f8fd2)) (q (w 0xcf414683668147 0x30e14e8732815b 0x9420a0c3730799 0x39c06a83090d1e) (w 0x9461b98ba48313 0x179c244844709c5 0x1bbc3978379074e 0x1aec35e86c50d0a)))) (q (q (q (w 0x15f413781f70d6e 0x196c476864b084a 0xfc1a08835024e 0x1fd423984950086) (w 0x3843474127813e 0x14d404f430981a2 0x1d8c58887608643 0x1ec418c87ce86f3)) (q (w 0xfdc1e844998c6e 0x2e7c280888289c7 0x192c1288189090a 0x12540218899068e) (w 0x11cc29887f5017e 0x6261908145013e 0x113c44c884103dd 0x120c0b880190a9e))) (q (q (w 0x2a642a684cf173e 0x124423e81890a8e 0x1254021810f0c7a 0xbec0a283210fea) (w 0x27c23983c10eaa 0x49419488828313 0x153c0f7c043068e 0x205424483fd0786)) (q (w 0x1fd423984950312 0x12520c4c09f0642 0x12241fe87f503de 0x27c065881508e6) (w 0x32c24483c31502 0x11cc19084950312 0x7be17d84988313 0xfa4347801b17f9))))))) (q (q (q (q (q (q (w 0x196c21281ef061a 0x22641a386210c96 0x1254021810f0eaa 0x1fd405f818908e6) (w 0x1f62194c09f0642 0x12661b2831b1542 0x18840d585730152 0x22641a3817b08aa)) (q (w 0x2ec4354870114f2 0x153c20d8b4b0d8a 0x13c45cf84830032 0xca454c854d09ee) (w 0x12540218a2d017e 0x27c19087f508e6 0x2a60c48755028a 0xd1c092868f0dfd))) (q (q (w 0x10c08781ef06f6 0x7be1fe8473092a 0x24e45c28bd306c9 0xca62b2865b0bc6) (w 0xca42f18b850931 0x2ec453c83470cb6 0x7bc278854f0836 0x2a440a848907fa)) (q (w 0x11cc24a8043145a 0x1d5404f83210fea 0x16d45be40a98312 0x7be3d787cf001e) (w 0x6cc3a2870f0e9d 0x1e7a096c395025a 0xa14149812d03de 0x29dc49c832706ca)))) (q (q (q (w 0x10943478bb106f6 0x192c32d88830dfe 0x28b444c8347024a 0x11cc24a8043021e) (w 0xff417d809f0fea 0x49454c877a824b 0x3d408188150912 0x62405480cb01fe)) (q (w 0x27c23983210eaa 0x27c49e87668153 0x192c36740a98152 0x2a2092c3a11246) (w 0x2a63cb8321024e 0x4b615c86f50911 0x19420c4c335183d 0x193c1fb816b07a2))) (q (q (w 0xd1c34d86ff00e2 0x1a3c34a8319028a 0x10c342868d0d12 0x32c06b80e901d6) (w 0x1fd40878489092a 0x2a404f803f08e6 0x1d220f7c2f50642 0x31043ba81ad0d36)) (q (w 0x2cd434686890d1e 0x35c07480eb0086 0x43c24484950196 0x11cc248847d0fea) (w 0xbd419080a90c7a 0x1c427141ef83de 0xd1c34d83298dfe 0x6bc34a869d0f32))))) (q (q (q (q (w 0x1a1434686890d1e 0x3a407580430eda 0x122424a80cb01ae 0xfc23987f5021e) (w 0x51419080a9013e 0x137c3cf445583de 0x2a423981ef08aa 0x178c20241ef8642)) (q (w 0xf4435183a70646 0x1bfc03883f7061a 0x1a6c31286210cb6 0x1c2437c8899068e) (w 0x1a2434786950dd6 0x10c34286810d1a 0x38c06b80e901d6 0x11cc3fa8489092a))) (q (q (w 0xc84054809f007e 0x1a3c62040718a8e 0x125406b80eb0086 0x2a423987f50912) (w 0x1c4096430d8642 0x2a423981ef061a 0x26141a3888280e3 0x12542a3812d87fa)) (q (w 0xc84054809f08e6 0x4b404f41ef80e2 0x2a41908473092a 0x47c08a8ac4874f) (w 0x47e02183fd0906 0x89e01081e3044d 0x12541e18a81074d 0x1c41d3c32108e6)))) (q (q (q (w 0x101649c865a8787 0xc8c48c44559832 0xff437984550933 0x133e325889888ab) (w 0x1f4222ac3a108a9 0xcd417281ff0a9e 0x2ec420d84250cb6 0xff451684cf08aa)) (q (w 0xf0c021810f05ea 0x27c23987f5092a 0x7bc03883210152 0x13c45438378899f) (w 0x14c41ca839b0692 0xdcc1b88473092a 0x47c3af434987fa 0xde622a88ca823f))) (q (q (w 0xff4516811f09e2 0x1fd423984950086 0x7bc26780a90692 0x47e04f832100e2) (w 0x7d41a4c6b911a9 0x30a42b284f5186a 0x1e841d0812514ee 0xf742d585b50f46)) (q (w 0x1fd424a83950086 0x151c26482150f4a 0xc8404f803f08e6 0x24403883fd06d6) (w 0x49608f83c30f32 0x13c41fe8a2d06f1 0x1fd424a82158086 0x11cc1e181250f3e)))))) (q (q (q (q (w 0x1c419080a9013e 0x4ac3cc4125823e 0x1e7c26884f1028e 0x45424a839503de) (w 0x47c092875b0fea 0x11f4038836b0906 0xc8431e84730922 0x18940cf84e480e3)) (q (w 0x14c440082510dfe 0x2c2406b848506da 0x11cc24384950086 0x5ac34d8650823f) (w 0x1a3408f876f035e 0xc6424a80430d12 0xc8404f87f5021e 0x3a406b80cb05ea))) (q (q (w 0x1c4239848701d6 0x1a3434d41258152 0x10c3a4812b8d12 0x2cd43ba8495035a) (w 0x32c06b80e901d6 0x1fd440a854d021e 0x2a431e849108fa 0xc8417a812508e6)) (q (w 0x16d41ed412580e2 0xddc236808f0a5a 0xd1c34d86ff0e76 0x67e1ca836b0572) (w 0x1d740cf854d0ebd 0x2c24344868d023e 0x3ac24284950086 0x27c3fa881501ae)))) (q (q (w 0x2a403880ed0642 0x1a72092c12508e6 0x15343cf419f835e 0x1db408f8799033e) (w 0x205408780cb01d2 0x1d6c190809f0fea 0x2a403880ed024a 0x1a54194407188e6)) (q (w 0x1a3434283470d36 0x35c0758b090d12 0x2a404f83a70912 0x11cc24a8043014a) (w 0xc8401f80710fea 0x1db 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,8412530502476195242009),(16,8560118009301034123397),(17,8117540287059636330629),(19,4624934140076169162931527503552660),(20,8117540287063126081677),(23,108312969494662),(31,66526292647977),(39,13825794191),(40,999917878961823879),(47,391853304319385607),(56,761174863318261814),(57,756688308402839637),(58,21762140573662811898560516),(65,65289853509024612403519621),(78,544759511306622050728527675525),(79,69277353435221),(80,7674638256168252801039),(81,83019436843093),(82,92364815900697),(84,66526292647988),(86,7583752239),(92,1035941177416278153),(96,1819483389938769961),(97,62125963976721),(102,9408924972660920205478),(108,1823973793681547270),(118,4464530948437517606966),(120,9445818460806795624557),(134,954862087519248519),(142,25389360799404313821626372),(143,314465183129840303074265440279),(147,544987237797503031),(149,238700676996186116),(150,38386936971016125559644213),(151,391858252457369607),(160,382846105198592005),(161,117659959222405),(163,27204041057644087159070738),(168,3320765255824324280364),(188,55617339886213690410459230),(191,999920078253432979),(196,55617339886204343890264127),(197,52232104517700),(198,1153061707239252167),(199,118478493701241618152095750),(200,3394565743465518546964),(209,1148519072331563174),(212,51681207468039),(222,905307647540011140),(225,131398552559686),(237,828761848849604741),(240,8449622213886123122823),(244,382836208453361669),(256,1044962121572753543),(259,9187518998432269648040),(265,53332622827535),(266,172879561192062417432190207227042646630423),(272,1121523314164293729),(275,574473093789347045242760929446),(283,2250764014361342476316),(296,27203967239142594794635270),(301,8892402627796626940069),(302,81919790997589),(303,15033163863),(304,247606143699950350403966746630),(310,1148550411634647206),(312,30239925592079),(317,1144046262788145329),(319,1121528813467541688),(324,391858250309730311),(328,255034086167108526861864550404),(347,1044962120432017543),(349,1482852),(359,819252),(360,141304358772848),(361,90716957876292),(362,34088820334630),(366,122060287959063),(369,689133765914558518),(376,824258248953766037),(388,1842018978516606982),(390,4464548966134696288324),(391,26575626284),(392,4161232925),(400,66526829535317),(406,103915996954781),(408,12685050031),(409,103915594285212),(420,162184005533772),(425,3020234781),(428,9194119188),(451,8560262140434175893637),(452,8449599696438547783828),(454,8892362091551219982469),(462,8855247886883912065045),(482,88859848212345678522023959),(500,224306412503116),(509,454903699236519941),(512,55528894382125),(514,314467903286734918135088365612),(518,9445818464106941358256),(524,7969822190145161576469),(528,436889300592959505),(531,29140078370836),(534,9445746396616225054880),(555,631407153032656616115714367636),(556,123709689569481),(582,125359158239381),(585,83568588398613),(588,8523259949),(590,1121523314164293758),(624,52232909922324),(653,1824027674583752780),(661,1819488887966720044),(664,572004986935435337),(691,26575601681),(694,30239321432071),(701,4563958154921773023214506397106192),(707,1076488417469587590),(708,70427898954367079189643417),(714,8781695141207319584934),(718,1071983720276877513),(736,9150634525732254580777),(737,1148550411634417830),(745,46732801359901),(749,279808000370424894123485380652),(768,200118431785009),(769,62129789599789),(779,328789163828887577),(783,77380144848956865694474416),(801,1157562006184059030),(817,77682892722613245707739286),(818,14315123785353289572356),(832,213856219611140),(833,2039908),(834,216055242866692),(835,3691421734),(836,218254266122244),(837,213858904293420),(838,222652312633348),(839,224851335888900),(840,486444291267928132),(843,65288783422205408773832849),(844,3318029),(845,222127924355089),(848,9408956497308086419646),(850,1040449725718405270),(851,3318043),(854,3219749),(855,3252517),(857,3350821),(858,222105241526313),(860,3252519),(862,3350823),(863,216057927548972),(864,26391030702085),(865,217707194990636),(866,216060075294796),(867,222105241501740),(868,224854020571180),(871,3542193746400837730332),(872,393263),(873,4026900517),(874,222105442885678),(876,101716972716056),(877,3350845),(878,54429382639636),(879,1013429776953229457),(880,55531042119757),(881,3252549),(882,3318085),(884,8523218991),(886,3252551),(887,3318087),(889,222657145061452),(891,7674552683927042113669),(894,69826370846779),(897,30239925518361),(898,126455045201990),(899,15052998081041377378381),(905,486444288650321940),(906,5838921781),(908,454900949786730537),(909,972895730301067399),(910,10469482549),(912,3285357),(914,1548343),(917,18135842856281024290144260),(920,18135842856281025699545094),(921,3557163037),(922,5838921778),(923,4706083584322330999130647692378244),(924,69824827285557),(963,454892702174257172),(965,8560262140434176327816),(969,30829748465705265861550086),(1013,491575),(1014,463922444504809545),(1016,46732801155094),(1017,6936804533563372576901),(1018,51682885672982),(1019,69825297276990),(1020,53332152991766),(1021,382838957232504857),(1022,382838957366747161),(1023,1148536666665377990),(1026,572024230469492798),(1027,544759509646401568347849367685),(1028,40133852315665),(1029,572017629976780822),(1030,69825297047574),(1032,34088551882774),(1035,3726683702386955296809),(1036,47834460635191),(1037,69824827531319),(1038,1121514518205350023),(1039,53332152991769),(1040,1482872),(1041,60480052568134),(1042,977365238222078024),(1043,9445854480807251869865),(1044,454910297179234340),(1045,1044962120432017577),(1046,1044962121573015718),(1047,1040450275608436886),(1048,572017632124526614),(1049,77380661308244735987212496),(1051,572013783363952665),(1052,8117540287063462060180),(1054,30240126828564),(1055,2039860),(1057,3320765255823988736044),(1058,968375087236718727),(1059,968384434159108228),(1061,972895730502123655),(1062,32989040254996),(1064,7969952819276588228755),(1065,140200551833772),(1066,454911396825079828),(1067,68010047053911997807755400),(1068,69825297342526),(1069,46733808001044),(1070,1040432681274646678),(1071,77379554463061318557016224),(1072,67623522172948),(1073,8523538487),(1074,65288783476246955034812552),(1076,100615582834820),(1077,454896551270359060),(1078,7969952819276588228756),(1080,7583809577),(1081,69822679760934),(1082,454896551270432809),(1083,65288783381671362859958405),(1084,45633759518740),(1085,1040432),(1086,900803498021822473),(1087,3320765255821304053764),(1088,2140029502323630850052),(1090,32989040255012),(1091,30226466255621554296102916),(1092,8523276336),(1093,463901001477644326),(1094,34088551882790),(1095,454917442998018089),(1096,8523620432),(1097,454910296977907782),(1098,463922444504834121),(1099,454892702644117542),(1100,8523825239),(1101,69822679785510),(1102,91817744195637),(1103,436895898602479645),(1104,90713266470932),(1105,62128917299273),(1106,454914145604149268),(1107,62128917282889),(1109,77380144857964065150599372),(1110,47834460495897),(1111,30240126844950),(1112,103915929829531),(1113,8523161617),(1114,990910679572062229),(1115,5838675976),(1117,10133643272),(1119,3726656680787848798228),(1120,40134926082068),(1121,454910296508121096),(1122,22541666271249),(1123,118761685434463),(1126,38387896282777701094899756),(1127,10133643284),(1128,1564849),(1129,382836208453320729),(1130,217709342736460),(1131,141304358969456),(1132,141303955308656),(1135,382843355278901268),(1136,382835108740366361),(1137,46732935602201),(1138,515045322516465967765447049350),(1139,66497856775238581375606917),(1140,59380406312996),(1141,69825297104947),(1142,572008833883758630),(1143,436895898602676292),(1144,46732801155080),(1145,16710443045),(1146,702614873888669716),(1147,5838675988),(1148,109407917236249),(1149,53332622876701),(1151,30238247550983),(1152,8523751465),(1154,454892702174330888),(1155,450608),(1156,7583793193),(1157,29138735923205),(1159,62870636653085369849487502),(1160,3726571094801937383449),(1161,4026867729),(1162,999917878961954969),(1163,454896551404675113),(1164,1040444),(1166,382851052867067933),(1167,60480052420678),(1168,495452589698629654),(1169,572024230469492830),(1171,17047216301),(1172,117657945956485),(1173,1013428677844263110),(1174,1013430327178879174),(1175,972895730301067411),(1177,60480052568102),(1178,109413756493959),(1179,1144046262788087982),(1180,38387490413869084560539692),(1181,463922444504735782),(1182,8523538457),(1183,572019281996062758),(1184,67627347927110),(1185,77380144799411771631329440),(1186,65289410679057909577621637),(1187,130857387212871),(1188,127004733988935),(1189,139652338720790),(1190,101167352037399),(1191,7969822190145161576581),(1192,972894630654935133),(1193,508946894630887441),(1194,508946894631018513),(1195,463922444504735766),(1196,1013431976379195542),(1197,463918595878494230),(1198,127558852092039),(1199,9408852906269715513494),(1200,1085494519158849702),(1201,360328106927792145),(1203,101167352111254),(1204,1148541614534877334),(1206,572019282331623472),(1207,140202631618623),(1208,131951059410985),(1209,101167352037439),(1210,1148519072331563158),(1211,56631627399206),(1213,9445881511752878506183),(1214,140754602934335),(1215,12214525975),(1216,125357748035653),(1218,8523259933),(1219,250093509938992619872183500836),(1220,14647138180724011745284),(1222,17047142463),(1223,7583809553),(1224,824242854582960260),(1225,9408924968811891458255),(1226,508929300297359377),(1227,3136320334185749331972),(1228,508960089106317320),(1229,382846103252607001),(1230,62128917225549),(1231,56826302738913760392159300),(1232,972895730502393991),(1233,118207567093831),(1234,382843355748802580),(1235,31131979875570177766735876),(1236,1787959290313760772),(1237,69825498669118),(1238,1837530776884428881),(1239,508967237811044429),(1240,15944596389893),(1241,495452590638030889),(1242,6510305365),(1243,247724370536112136),(1245,1153061707239055532),(1247,34088551653395),(1248,224855832338440),(1249,53332421550148),(1250,69825498669141),(1251,38386863166017186210103340),(1252,5704458259),(1253,3691192340),(1254,50583642480708),(1255,56631627382820),(1256,572013782222954537),(1257,1148536666665377993),(1258,454892702778163205),(1260,69822679752751),(1261,3726625152843020312601),(1262,218258762702873),(1263,40134926082070),(1264,34088551882777),(1265,69827176046639),(1266,1040453574143418569),(1267,69825296998447),(1268,70126220906306276918108296),(1269,6510313551),(1270,17046446175),(1271,4132561614353581309996),(1273,486444287844851717),(1274,33853243727977340482420752),(1275,1040453574210543817),(1277,25390246441303524251942918),(1278,999917329072070806),(1279,1153061708514517214),(1280,6375833623),(1281,118209782145156),(1282,122060220317767),(1283,1482836),(1284,30239858483222),(1285,56631425687559),(1286,56631627227183),(1287,46731995848709),(1288,59380540940324),(1289,30528771529027799841030148),(1290,56631426293839),(1291,122060219670551),(1292,1040450275608019079),(1293,981902929958609095),(1294,1040449724912705683),(1295,59380540940356),(1297,574473094970082794893887996036),(1299,4132561616003654074417),(1300,200664764760108),(1301,33853944681723146380099628),(1302,8523595835),(1303,8560262142083443769477),(1304,574473094970082798742581878982),(1305,1080995317645164735),(1306,454917444675936324),(1307,2271852729299684337516471455719470),(1308,1148550411634532553),(1309,56631627014151),(1310,9445881515601102094542),(1312,9408924972660719100111),(1313,66498484090639526938181777),(1314,53331616145476),(1315,385041),(1316,56631627333679),(1317,14646949005897947717653),(1318,3691397145),(1319,122060287959111),(1320,56628540227631),(1321,463901001544548359),(1322,56631426162767),(1323,6510215247),(1325,1148538315999994054),(1326,88255311515560969450618884),(1327,454914145603756037),(1328,1148554810150944999),(1329,53332622778385),(1330,8523317303),(1331,77380661375804227284615342),(1332,7969822202789545279623),(1333,131404995559591),(1334,65288783381671362860032133),(1335,972895730301067417),(1336,6510313559),(1337,1035950523265114246),(1338,8486475169636828758163),(1339,572019281996005438),(1340,69826572509281),(1341,51682885673015),(1342,7969822190145161560199),(1343,1121527164670107745),(1344,6510272592),(1345,4132561614353581309989),(1346,1842020078028251140),(1348,454917444139032612),(1349,77380144799411771631280288),(1350,3691421718),(1351,10133889077),(1352,46731190542358),(1353,4161085457),(1354,65288783422205409042309253),(1355,29139004497942),(1357,77380144799411771899830473),(1358,8117540287063193264261),(1359,77077913344508114605703313),(1361,64987179224159199817810068),(1362,70126220906306276448305288),(1363,118761685901462),(1364,391859900516835353),(1365,56628540252201),(1366,69827176546359),(1367,69822679785497),(1368,122060287959175),(1370,8302007728900203028615),(1371,7583752233),(1373,9187523510829600923783),(1374,118761685573767),(1375,77379554490089514531528857),(1376,70126220825214540153864254),(1377,69822679785494),(1379,29140413816852),(1380,68010268698602297154412704),(1381,7583752209),(1382,3691323409),(1383,7969714099905612644361),(1384,69823015346224),(1385,62129789599785),(1386,69521425955105635424600198),(1387,100616455241791),(1388,72846340934460285912645768),(1389,4161183773),(1390,70126220762173494038659208),(1391,65289410679057909309161607),(1393,238717171281338376),(1394,1148550411634614494),(1395,13503584177088541343783),(1396,968378385838825625),(1397,22542404427784),(1398,7969880750134456926341),(1399,7969961814377993674887),(1400,101167351906367),(1401,8302025743848535490655),(1402,1040449724912705686),(1405,69825297096763),(1406,14647174191377277050886),(1407,13429734144349726933060),(1408,86321931657350),(1410,88859848212345678522023942),(1411,9445854480807251861673),(1412,1842018980395655174),(1413,6789194545579406041221),(1415,8302034750497363517593),(1419,83019638169685),(1421,14026547294),(1422,463918596079820822),(1423,1040435979876753577),(1425,47833655091225),(1426,1153061705090981983),(1428,70126220897290830721892486),(1430,140204444623079),(1431,9445854489604955504793),(1432,8523726942),(1437,28110846098320300186370076),(1438,77380144799410671918325920),(1439,69825498636368),(1440,1040432130579177622),(1441,544758907139040309621623595156),(1442,544758907139040294228259405885),(1443,574473094970082794893888102536),(1444,454893802491289620),(1445,1837521980522930254),(1446,463926291520200745),(1448,2048763556029139360751868812107782),(1449,463918595274121235),(1450,33539064520742),(1451,391843405828882440),(1452,77380144799411771899814089),(1453,423386199231766547),(1454,118207768879236),(1455,508962288800735305),(1457,15717068780756244143063044),(1458,98961750958101),(1459,65289927187903518518485139),(1460,62128917241929),(1461,1148541614467629206),(1462,62127776063527),(1463,999917878961578119),(1464,279804977871408416812245041188),(1465,8523409192380991725769),(1466,50033618206745),(1468,382838957635182617),(1469,6510329933),(1471,30829305680793252013326340),(1473,191870819483724),(1475,109960827248721),(1476,17531416839961858464342022),(1478,508967237542551600),(1479,222105375793193),(1480,436896997912944708),(1481,495452587550883862),(1482,999917878961954963),(1483,454892702778335252),(1486,64987179116064012466552977),(1487,15717068780757343856017412),(1488,1783478785128718412),(1489,1148548761762848940),(1491,990909029500002437),(1492,66498890031625530464845957),(1493,391847256133115929),(1494,81917307691044),(1497,968375087236694169),(1498,7969822190145161552008),(1499,463904850171043881),(1500,382835107062530056),(1501,463901001410486280),(1502,65289853400915678338285701),(1503,3210048751038498021398),(1504,64685132308770368345284759),(1505,65289927318509556509859976),(1506,65289927187904618030112904),(1507,707149264137011332),(1508,65287787225962336325009542),(1509,1450111),(1510,1035945575865442455),(1511,3394583752918373408805),(1512,328789163828871193),(1513,55531914371117),(1514,224854221955118),(1515,70124486754712069675884677),(1516,70125630574459423940616337),(1517,31131795439656287464644612),(1518,8486502191785355886792),(1519,3800484189480675614761),(1521,161082346160172),(1522,463904850171019305),(1523,4665489063924219245439207366377620),(1525,1035941177416278183),(1526,77682892722613245707739289),(1527,34156176249234388490338350),(1528,454910297112125460),(1529,30238247649299),(1530,3726625148993857298457),(1531,55528357437448),(1535,454917444944371785),(1536,18610672678221916912980718385530798089),(1537,8523726907),(1539,360328106927792153),(1540,143617668984422448746939432964),(1542,62126568210477),(1543,53332018856013),(1544,391843405828792327),(1546,30829748429675369062522886),(1548,222109872152620),(1549,4685981961960171290686),(1552,91813382119446),(1553,1013431976378949785),(1554,29139809837073),(1555,67627347927078),(1557,33551012273072582468943916),(1559,56631359070287),(1560,508950742586228783),(1561,2287666511357753499685),(1562,56631426015279),(1563,65289853400911829846261893),(1565,53332018634781),(1566,64987179156600257604927636),(1567,14647097629632178044934),(1569,55528894341140),(1577,69826371149886),(1578,47831507476487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2707819,get4 s2707819 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2707819 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x35c075812b0af5 0x43c244891d0196 0x1cc054809f025a 0x1fd423984950086) (w 0xfc07685470642 0x1a6c2bd40ed80e2 0x3ac344868d023e 0x121c06580d701d2)) (q (w 0x1cc054809f01da 0x11cc24a8043021e 0xc8401f80710fea 0xb1412581ca80e7) (w 0xac435980ed858e 0xdcc1b881471696 0x120c27884730a62 0x125404f830d042a))) (q (q (w 0x1cc3c283210fea 0xfc03880a908e6 0x1c403987850a9a 0xf2a01fc321007e) (w 0x27641b3407187ee 0xfc190812680e7 0x16a45948592807f 0x2a649b858e813f)) (q (w 0x5ba08fc4c7104d 0x1e5a092c1af0996 0xfc3f341279042 0x4b63cb86330257) (w 0x28a0a3c3fd0d9d 0x117c36f419f8a42 0x856238856283df 0x1922186c5d71281)))) (q (q (q (w 0x298218cc5b90cee 0x3a190c5a90be6 0xf82194c08500f6 0x288c1f5842b0726) (w 0xe4e1058b0a86f3 0x94c04f800903c5 0xfc21d3c22b045a 0x8b21e1c5090a22)) (q (w 0x18845b843db8e6e 0x133e5b68b7e88ab 0x15da268c03916fd 0x1ed226fc5cd070a) (w 0x209a271c47312b6 0x21a409244e5899a 0x3a43bd81af152a 0x1fa2280c4cb0196))) (q (q (w 0x1404162452d9132 0x15ee40d87a68aef 0x4b429686250aee 0x3cc194452d8fd2) (w 0x6bc2658173024a 0x15dc434857a8aef 0x14b438e81af152a 0x14b63f4812d0996)) (q (w 0xf741f0842b077d 0x1d9c456812c8aef 0x4ac339852d0af7 0x1e9c55487668a5b) (w 0x4b429682f705fe 0x7fc04f452d8256 0x173600e89a48b6b 0x3cc2f9c935001d))))) (q (q (q (q (w 0x2440b88b4701fa 0x1dec3f687b5099a 0xbfc239847d09f2 0x9740b846198a42) (w 0x22543da84cd0122 0x67c42e87df0c32 0x19f43f485b90a42 0x4ac17f852d0faa)) (q (w 0x11341cd8892833f 0x10ac57683e084bb 0x2d1c49a83bf06f2 0x16f4266809102e2) (w 0x21743ef825d0f6a 0x11f40cf88d7162e 0x1f6429687d50922 0x2d2a0cfc12b05fe))) (q (q (w 0x4bc2448b091722 0x29c4097c47306e2 0xe5424d425d825a 0x12440a18a230a46) (w 0x24426685bd021e 0x1f6423e825d0f6a 0x4bc3d341438f4e 0x1fe2097ca71025a)) (q (w 0x5c45a3839512fe 0x1ed42de84cd0122 0x11f40cf8143025e 0xbfc3ec852d0faa) (w 0x160a097c57b0256 0x4ba0a1c3cd0072 0x82a097c12b0c5e 0x67e117822b04ee)))) (q (q (q (w 0xf62105c7150f4d 0x15ac244425d886e 0xde6344830e84ef 0x2a2a1dfc4670ac5) (w 0x14042444437898e 0x16cc08f898108e6 0x140617f84cb0c92 0xe6c28088190f4d)) (q (w 0x19243da85a90fbe 0x1d9c17f84cb023e 0x1406095812f025a 0x7fc2da895d074d) (w 0xe9e31785a905ee 0x18bc08f89810911 0x1e9a08fc47305ee 0x1404071811f1552))) (q (q (w 0x47e095812f025a 0x24ea272c2ff09c9 0x43c17581e50a46 0xbfc08f87d509c6) (w 0x13941d387df0f6a 0x4ac248812d0572 0x4b41058767025e 0x8b208fc12d115a)) (q (w 0x4be0ff882b07a6 0xe8e1d183a110fd 0x7da1d3c4531501 0xb5c16c86b7067a) (w 0x12240a3848689c7 0x139614e8ad0828f 0x14aa280ca470d8d 0xd1c53b452b866e)))))) (q (q (q (q (q (w 0x15ae00a82c88a5b 0x1b3a2d9c2ad0ba5 0x132c2b04619888e 0x19461a08bb68c9f) (w 0x19aa349c44f12c5 0x192234ac6690872 0x115234dc4cd0b62 0x196c32c85df0bba)) (q (w 0x2a42c94455945a 0x16461d685908153 0x241234ec2b1058d 0x17c5a846a383ca) (w 0x1a3436a46a99722 0x1bae15788428d9f 0x1bd626581af0ac5 0x1a3234ac69514cd))) (q (q (w 0xa3436a46f986e6 0xd0c57e830e8df7 0x17642ed46ff867e 0xa4616082908bb7) (w 0x2dca380c0fd11cd 0x12cc48a4709896a 0x137e2d684de8e1b 0x2f5a387c4b31785)) (q (w 0x19dc21b471185f6 0x1c5e1248a2a886f 0x115a39bc47916e9 0x16ac097445785de) (w 0x1cee0f8888a825f 0x27ba148c6c10521 0x133432446c1888a 0x1cfe035814e8e7b)))) (q (q (q (w 0xb1a3a0c2ff165d 0x12341ec4755837e 0x17544d9448d82ea 0x1dbc074878c8eaf) (w 0x1d8661388048eb3 0x1d8e14a828d0d91 0x68a3b5c0eb0d9d 0xc7413041a383fe)) (q (w 0x6bc08642338466 0x98631887aa821b 0x310c16481c70e55 0x1e0601c81f88eff) (w 0xd9a3c1c31d0d69 0x306437dc3630df6 0x25c084819c8f0b 0x16d4029882a8213))) (q (q (w 0x9e411f45b58b52 0x1e3614a8c1884f3 0x1b1a3c7c7170ae1 0xda23c8c31f064e) (w 0x101a3c6c3630f1a 0xdbe2e2836f088e 0x262423c8b5f11a9 0x10241c84407892e)) (q (w 0x1e3411886d48813 0xabc16244978f0a 0x1d94451875c8f0b 0x126c4a488308ebb) (w 0x92c1828c148f1b 0x2d5c426826b1822 0xab441e8bab05b2 0x1b4c16447958242))))) (q (q (q (q (w 0x13041c446d38646 0x1ebe1b587188713 0xf320c7c685031d 0xcec35a47d187ea) (w 0xda23f7c36906c6 0xab452647f58daa 0x20066088b7e8ff3 0x3ba0f1c92903c5)) (q (w 0x2232077c6810d3e 0x1cca34fc34f03ce 0x22d416448038532 0xac44fd48058e32) (w 0x7b416c480f8592 0x14ec4ff4813855a 0x20662338558902b 0xdf2418cb251241))) (q (q (w 0x14c4466483587fe 0x20ee3c88b8e8a63 0x1114420c4fb0aa1 0x213e14383669093) (w 0x1bcc41dc83b067a 0x1b60368aea90cf 0x1fb2427c345109d 0x7b45c9486f8c46)) (q (w 0xd8c14a852a90ff 0x1124420488386d2 0x140e5c185029083 0x70443a880f0e31) (w 0x222e03189b0901f 0x179a449c0631215 0xb0a32ac65504e6 0x13cc2a640c18182)))) (q (q (q (w 0x13cc4d645198a32 0x3ba44ac54f0a9a 0x2b43c848a98032 0x101a441c6f31106) (w 0x21044414397872e 0x37c067868e880f 0xb64400814c9107 0x204406f80cf067a)) (q (w 0x200609082ad0f2a 0x21ba2b5c56b029d 0x1e42437c8990a6a 0x1941fd40d981b2) (w 0x11ee23d8b5a87f7 0xeea119c2af0465 0x1562c6858f00aa 0xc4244ccbd3046d))) (q (q (w 0xe5c24d43118676 0x22d61a28360872f 0x1b2a05fc0bf01dd 0x1152365c29f0d16) (w 0x4e457a445590b2 0x14fc25a84a290b3 0x22f625f84a89173 0x14fc32482df0cd5)) (q (w 0x21c61b42df896e 0x161c13f85f69193 0x128c5588357086a 0x19cc324866b0cce) (w 0x128a2c3c4b70a7e 0x145c32d48cb895a 0x12d41d584a2919b 0x235e2f6858c8757))))))) (q (q (q (q (q (q (w 0x163243cc879090d 0x17ec12d48db8b4e 0x96e11c83eb08c6 0x1f8a2fdc1e71811) (w 0x125246ec7d50cee 0x107652a841d0c4e 0x85e10b8bdb0585 0x17b424f89350775)) (q (w 0x17b62c7859305d6 0x2692473cab10779 0x23c247ec0e9064a 0x285c1e7490380d6) (w 0xdc450f4905829a 0xeae29e83aa921b 0x246e29285dd0cb5 0x24760a680130291))) (q (q (w 0x5240a780371425 0x5c4cb492594be 0x53c2458487006e 0xec2c149298292) (w 0x28ec0a689318072 0xa2c14689f49277 0x250650483668517 0x53415980391101)) (q (w 0x250416b82db123a 0x11244d7495d937e 0x259610182ea8893 0x25ae45e822105d5) (w 0x25e617b85a915b9 0x205e40b862717e1 0x19c439ec5b70e79 0x11e426c849492ff)))) (q (q (q (w 0x1c61fe80709307 0x12a21fec3411015 0x12cc09c870d14e6 0x29541cc83ca9017) (w 0x262e2888ac89313 0x26960b78c3d0601 0x20424d7c0d7187d 0x11dc24342dd85ba)) (q (w 0x26ce28b8a4e9363 0x1bf24dcc0cb02e9 0x38c40b434b8696 0x71c47489d48dfb) (w 0x26f6287848e902f 0x52a4ebc53f12b1 0x38434649d98072 0xa042fc40d181a2))) (q (q (w 0x2542140c5930b1a 0x130c4de49518196 0x27c629e8ab0937b 0x72a4fcc5391561) (w 0xabc16182c501d6 0x33c34249fb863a 0x159461a8a489427 0x169c1d68a30942f)) (q (w 0x20a641484849443 0x235a511ca171085 0x10c405848d7876a 0x10e425144318176) (w 0x1040a644398b1a 0x142c1f84a2580ba 0xed44954a2b8a26 0x28fe29c84a69257))))) (q (q (q (q (w 0xefa524c2fb1545 0x17447f43bf8a1a 0x314063819491ff 0x6162748184949b) (w 0x672274c33d1281 0xe020cbc1971162 0x10fc30c48b187ea 0x8ac55e819e887f)) (q (w 0x250608089bc8c33 0x19cc2c3897b0945 0x191c2c3c53f096e 0x25ec16f896892f7) (w 0x25ee187836685bf 0x28824dec1330951 0x236c14083eb085e 0x56421584a491b7))) (q (q (w 0x56629e842d0ab2 0x2761f685110139 0x8521f6c0fd02d9 0x3cc0924a218366) (w 0x116c12e86f6824b 0x119c1f8425d810e 0x25b41218a1088b7 0x8e411346f78b8e)) (q (w 0x131c2d38648844f 0x239e4738a5a92db 0x1a22527c8bb0955 0x245252ac06500ba) (w 0x10ac3ff4a59897a 0x68e12981a28fff 0x28a2129c5d71835 0x17264f785c90bca)))) (q (q (q (w 0x172448d85df17dd 0x15be2b78573049a 0x2cc22e4ca0b14a5 0xe542bf45df8a52) (w 0x28a60f289768bcb 0x7341b980190911 0x10165168404839b 0x235a477c36d11dd)) (q (w 0x195432c48d78b32 0xf4401d83a88cab 0x10f42a543a98796 0x167c100454b8a4a) (w 0x299e09d82ea94a7 0x12a2011c1050045 0x40442b4a73809a 0x2a1e125857490af))) (q (q (w 0xd8c1b3824512b9 0x2a2e0d8855a92bb 0x2a4a54cc43d14ad 0xc5c13c4aa18682) (w 0xa0e14185f89547 0x6bc00580fd0139 0x2ac2258094813b 0x24ec4404095815e)) (q (w 0x1d9a055c565141a 0x284a057c78905fe 0x106c20e444b81be 0xc9c14983648837) (w 0x95413c4327880a 0xf5405c42798626 0x20f205ccaa70952 0xd9648580df002a)))))) (q (q (q (q (q (w 0x27c004807b07b5 0x16a426684bf0c66 0xdf600b837c813f 0x126c24a86270789) (w 0x44408b837887ab 0xda40a6828f06f3 0x45c34443db86c6 0xf9427f44058222)) (q (w 0xecc15b43e58a0a 0x1076141858e8767 0x3a15bc3b9056d 0x86a27fc0f9020e) (w 0x1efa282c87d12e2 0x1a422fcc7cb007e 0x1314464488186e2 0x118e23183e09193))) (q (q (w 0x2124421490b8706 0x2b9c41143118622 0x6c454f4a1392ee 0x281650283cc953f) (w 0x1a04068847717e1 0x17403286ab0d62 0x21741de84a88d03 0x27744bd46b1908a)) (q (w 0x12e429c856092f7 0x1c060d687009553 0x215a45ec1391179 0xed421c48578986) (w 0x56625c81588873 0x1a72414c3711051 0xfdc59d469d819e 0x2ae65538be69567)))) (q (q (q (w 0x28da4d2c4bd1349 0x1bc1ed428b8516 0x28de07d883887b7 0x205255ecb650ecd) (w 0x8e419948158cea 0x85633b82148667 0x15c2562c445181d 0x17dc5d14ac98486)) (q (w 0x25d22fbc23b047a 0xc1416b4add8272 0x142455f4ae1860e 0x2ac629f8ab0957f) (w 0x117e22f853d0ab5 0x9ce13582730b09 0x22c61e788b10799 0x17e626184b90bf1))) (q (q (w 0x23743f4832509c9 0x1efa272c5470ce6 0x2bae3188ae791c6 0x1dea576c6310f7d) (w 0xfc455f8af58b66 0x1574327840b0ffe 0x1efc25b853f0ce6 0x1dea3ffc7670c62)) (q (w 0x2be60d78af78ba6 0x1d9c31887bf0ffe 0x2bac3d347ff855a 0xbe42c3864895fb) (w 0x1d9c41f87ff0f4e 0x20fa2c3c673096e 0x161c3d387ff95d6 0xb7e33984b705be))))) (q (q (q (q (w 0xab4074871d0589 0x161e3d3877b107e 0x1d440d888fd0ef5 0x14e436f48fd92a6) (w 0x1f2c2ae842d0ac6 0x2fc4245847309de 0x23f407189530ea2 0x26042dc87e30c8a)) (q (w 0x1efc31f85bd0f6a 0x20fc31787d90c62 0x18fe08f87ca885b 0x5c236fc6310f7e) (w 0x2e41de8173021a 0x208436f84a9154e 0x16f432286310c7a 0x10b43b386470b52))) (q (q (w 0x2be61568af8821b 0x2c0e1a8871d06c5 0x1e9c0078af9152a 0x4cc09c81370fd2) (w 0x18c43df883f05be 0x10b43b386470c8a 0x18c43df863f021a 0x10b638a87ca821b)) (q (w 0xca443481330f4e 0x6bc0ba8a950c8b 0x2af43bd80af0996 0x208406580e901c6) (w 0x18c43df883f0c7a 0x21432246478f12 0x20fc26582ff02ea 0xab445086188c8b)))) (q (q (q (w 0x1d9a54ac579059a 0x2bf2322c6450292 0x2c743e54afd85ee 0x1efc3da84b71617) (w 0x2c2c3df4b0d8c62 0x13943d34b0b8f6a 0x6cc09c877b0ea2 0x237447e8767035e)) (q (w 0x18c43df883f0a8e 0x23f63f8876689cb 0x191458584e50e82 0x18bc41f87b51302) (w 0x139608686310f7e 0x19163c48afd015d 0x28ba57ec34704a5 0x2bf41ca84a30aaa))) (q (q (w 0x1e9c422813b001e 0xb7c3f4883f15d6 0x131c086864911ba 0x2a543d345558a8e) (w 0x15543b381390122 0x1914263810d107e 0x15563c48647107e 0x2116318811f0f7d)) (q (w 0x1e2427285550dbd 0x4e40cf44e58c8e 0x3c016802b0aee 0x54c0628b4700a6) (w 0x3c0158618805b 0xb45858139026e 0x1d9c05784cb02a6 0x1e2408686310c5e)))))))) (q (q (q (q (q (q (q (w 0xb627280c50af2 0x14e46e81e5127d 0x4fa0a9c6490456 0xb7c3f4815305ee) (w 0x1f642a38b0d1616 0x51408686310c5e 0x19140a987e8833f 0x67c26386df05be)) (q (w 0x42c004801f0056 0x1394062802d028a 0x18c431e88210a8e 0x43431787d9107e) (w 0x19dc20e402d8f12 0xbdc0ff8b1f0ce6 0x1e9c085c4c7160e 0x20fc36f83ab15d6))) (q (q (w 0xc6420e4153821a 0x1e9c17b81ff163e 0x12dc16f892b0ffe 0x21543e5419f821a) (w 0x1f640a987b5033e 0x54e31887bf0c5e 0x42a0cfca8f107d 0x1e9c41585b5075a)) (q (w 0x1e9a085c10d033e 0x42c09c819f951e 0xb43ef81530ece 0xb63c4883f0c8e) (w 0x1d9c5a0880d0f4d 0x1e2425b84a70a2e 0x42e01682df0fd2 0x2bac3d382f70d61)))) (q (q (q (w 0x20fc3c4882f0216 0x42e25b802d154e 0xbdc17580530c91 0x54e29688dc80a7) (w 0x54c3a08aeb0ecd 0x42c3ef80530f4e 0xb7c25387e90a2e 0x1f6441f8547096e)) (q (w 0xb43c4810d0c5e 0x14e47187a6805b 0xb43e588450f11 0xbdc08c87a6805b) (w 0x42e0168789015e 0x253c00781251605 0x21743d381190ece 0x155c0a987df1576))) (q (q (w 0x129c32487e90a2e 0x43c2a384b705be 0x434016810b0c7e 0x1e24318883f0f7e) (w 0x42e0718bf0805b 0x1efa086c1b30d2d 0x2082092c6311036 0x1c5441f41538c7a)) (q (w 0x1f643c3802c8633 0x14443bd80e90c5e 0x150429d83f10ac6 0xeb63df84cb107e) (w 0x6bc3bd80e90f0d 0x26044b18750883b 0x10ec22c84690f6a 0x18bc3ec841d075a))))) (q (q (q (q (w 0xb42a0853b07e2 0x2fc21d6c7bf107e 0x2afc3da877b01d2 0x102c51983f10b4e) (w 0x193c2ae842f0c16 0xb7c3e58473107e 0x199c31787d90c92 0x1f6420e84cb0cd6)) (q (w 0x10be41f802d0c5e 0x10bc17c83190f4d 0x11f41d682df0f96 0x4943d3431995da) (w 0x10cc5e6412585f2 0x158c0b9848d0942 0x6cc236808d0c9e 0xeb64b6869b0996))) (q (q (w 0xc64217c87b0fd1 0xb413f83ad12e2 0x18bc5f887d884ff 0x18c43df87cb08e6) (w 0x1f621d6c27f0f6a 0x162431787a71692 0x32c07a8797075a 0x3404981b302de)) (q (w 0x1924016820d0016 0x253a13fc27f0996 0xee43d3800f15f2 0x20fc05c85890952) (w 0x132c324802d041a 0x2e613f86310f7e 0xeb43ec841d0831 0xb405c883f0c5e)))) (q (q (q (w 0x2e626586310f7e 0x18c43df83191295 0x1e9a13fc0b9021e 0x9fc09c883f1586) (w 0xc643f480b9021e 0x5cc08782d68173 0x1e9c1a882ad15f2 0xb4106883f0b12)) (q (w 0x18c43df83190fd2 0x9fe05c84cb0c92 0xeb43ec841d1371 0x2e413f883f0c5e) (w 0x132c01686310f7e 0x1fa409287ca8173 0x161a092c0b90632 0x1efc05c82f9035e))) (q (q (w 0x1444581427f8c62 0x193c554853d07e2 0x1e9c18c87e904fe 0xbf43cb812505f2) (w 0x1bd457b427f8172 0xbe43d382ad04fe 0x1efc05c82fd0f2e 0x25c41b3427f8c62)) (q (w 0x14e41f8846708d2 0xb40ac8af90aba 0xd4417e87970996 0x1fa405c82f90f4e) (w 0x18c43df81250632 0x154c16e415984fe 0xd44092827f02b2 0xbe417e87a70f2e)))))) (q (q (q (q (q (w 0x132c18c87e90172 0x49654987508173 0x2e42a3887111b9 0xd1c3f44159805a) (w 0x2e60ac80b90ce6 0x28c20acc08707d9 0x1d9a13fc3d7081e 0x20fa16ec0b90ffe)) (q (w 0x1d9c01687b50dfa 0x18bc57687d90172 0xd7c09d8ad685fb 0x29ac142800f0f96) (w 0x185430f804d115a 0x104c1c38ad90e3a 0x10cc1f8885f0a22 0x85421b84e704fe))) (q (q (w 0x1e5c317846b041a 0x237431887bf0c66 0x1e9c263802d0a8e 0xbf43f185b705ba) (w 0x1dea026c0b90ece 0x18cc55e87970f0e 0x18bc3ec86310f7e 0x13210ac0b9005a)) (q (w 0x872026c2150362 0x2e43b3806911e6 0xb40268751052e 0x2e447b8766809b) (w 0x240401640698f96 0x1a402682df0fd2 0x1362878a9c805b 0x2e40a98abd15d9)))) (q (q (q (w 0x9141b1402d805a 0x19a4217406986ce 0x9e415586130c1a 0x1c44112828504aa) (w 0x40c0ea82cb0666 0x2e63d3833f1842 0x1f7a0a9c7250595 0x14fc4ff86670eae)) (q (w 0x21ec3f187e90cea 0x54c0ee87d9131e 0xcfc05c8789052e 0xfc3e581390f4e) (w 0x6bc0d98751021e 0x2e62fc810302ea 0x54e0ff812f0bd9 0x3a0eec02d0255))) (q (q (w 0x97a10ac10301ea 0x1754598425f83ba 0x1484095827994fe 0x29ea13fc1dd0faa) (w 0x3fc47a42dd84be 0x21c0de42df8196 0xbf62f58a7e837b 0x24d40258b4714d1)) (q (w 0x190c175827d0412 0x28c266862f05f2 0xbe439e88d904fe 0xb743d3847d0af6) (w 0x148c09585b70bfa 0x4b2051c1dd0faa 0x2c743ef427f91fa 0x28c3da87e9165a))))) (q (q (q (q (w 0x13bc38043198256 0xc6c38e8b870667 0xc6448c8b3f14e2 0x43c13f813105c6) (w 0xb743d381dd0faa 0xbaa13fc0a3025a 0x6b40b580570d46 0x1d4406580e90ef6)) (q (w 0x1f644c08a630912 0x4aa18cc2f90f6a 0x9fc18c835f8c5e 0xb743d3812d0146) (w 0x1484239812b0f12 0x1f6213fc1dd0faa 0x2cb431787df17be 0x4ac3c4827f0fd2))) (q (q (w 0x9fe05187b5025a 0x9fc3b386fd0d05 0x1ed43c4812d0256 0xdc435440a38146) (w 0x1f640ee87d508e6 0x2f6c44b412d8f12 0x70450885c7172e 0x35c148821684ff)) (q (w 0x70450885c704fe 0x85e14c8b4d06f6 0x4b43da85a70fbe 0x28c3f1812b0fb2) (w 0x97c3f6412d8f12 0x166c2d887df0f6a 0x20fc0958473025a 0x85c3ec412d8256)))) (q (q (q (w 0x1e5c3c487e306be 0x85e09580a30c66 0x148410b82790fbd 0x4b40ee87d50256) (w 0x77445187d484f3 0x28e12f80a30fc6 0x28ba10bc2170fbd 0x4c4171849d1636)) (q (w 0x29fc33082e905ce 0xbe4266825f0c92 0x1ed410b80a50ece 0x4b413c87e90146) (w 0x7743ea82dd0f4e 0x3a051c11f0256 0x2252052c07f00ee 0x1b042a8411f9742))) (q (q (w 0x147429388a71102 0x90431b87d90a9a 0x1efc05187cb15ba 0x6b4092412b8c72) (w 0x115c31b80270f12 0x13e43bd80ff065a 0xba419a896709de 0x1efc05187cb0272)) (q (w 0x145c48a40278c72 0x4ac3da84bd0a9a 0x1efc05187cb004e 0x18ac5f240278c72) (w 0xfd451c84850fbe 0x149c14c89f50fc6 0x26d42a8854d06ce 0x2a4c3da80a30f96))))))) (q (q (q (q (q (q (w 0x21943bd41258f12 0x4943a884f9011a 0x12f43c4833f1526 0x1efc05187cb0f6a) (w 0x2d74524412b8c72 0x28c3e580ff0fe6 0xaea096c6390f7e 0x149c203828b0dc2)) (q (w 0x13e418f88fb0aa2 0xd9c18d812d0ef6 0x1efc19f87eb136a 0x4ac096c7b50c72) (w 0x4a44e781f68257 0x8d45708b550372 0x1b6c07f832b0596 0x13e45a5877b0d7a))) (q (q (w 0x1f644c0899f148a 0x83431c87bf0572 0x91431b831b0782 0x77619f836706c6) (w 0x20a42ba8a45144d 0x18dc1e087d91302 0xc6c14c82cb0372 0xcfc4da87eb06ce)) (q (w 0x1e9c09581dd0f12 0x7de31c87bf004e 0x23ec42485270de5 0xb7c3bd84751076) (w 0x7743c481f701fe 0x1efc01387a70256 0x23ec11b412b8c72 0xa3c14387eb145a)))) (q (q (q (w 0xae40ee887b0f12 0x1fa429486390f7e 0x6b40cc41dd8256 0x1dec2778b8701fe) (w 0x1efc47d854d0a9e 0xc5c18981f78c72 0xba44b38927047e 0xf040ee87a70272)) (q (w 0x18e43df80a30f96 0x77609587e90a52 0x2b8410bc245046d 0xcfc1b384e906c6) (w 0x43c15c8187046b 0xb5c15a85fa84bf 0x1fac1a9831f05b6 0x23ea13cc33f0f12))) (q (q (w 0x1f54095827f93da 0x1dec13c82fb0172 0x2d74008808704be 0x1efc05187cb021e) (w 0x212c007425f8c72 0x40c07a8b5d0517 0x1efc05187cb097a 0xbec09642918c72)) (q (w 0x2d7405c87a70faa 0xf0417d8a490272 0x18e43df80a30f96 0x18cc3f382910122) (w 0x1ed417d81dc825b 0xa463ea81dd825a 0x13ac0c140b98172 0x32418a8193094e))))) (q (q (q (q (w 0x28c3e581710652 0xbec16586390f7e 0x2d740ab80b88327 0x1efc05187cb0326) (w 0xca205cc2fb0c72 0x1f2c05c817516ce 0xbec31c87bf0146 0x55e25c82908173)) (q (w 0x1efc05187cb0172 0x13f438b40b98c72 0x263c523831f0aea 0xcfc3f5882910f6) (w 0x6bc533877b0f4e 0x5bc3a887e9043e 0x12e4086896902e2 0x1f644c081dd0faa))) (q (q (w 0x7540eb8b5d001e 0x28c3e580b90372 0x1efc09687b505f6 0x55c0b840b98c72) (w 0x1f2c05c813700f6 0xbec31c87bf0146 0x2ac43e540b99042 0x40c07a800f0146)) (q (w 0x18e43df80b902be 0x265a086c1dd0faa 0xdb41b987f70a6e 0x1fa41a3848b090e) (w 0x1ed401980cb021a 0x3c31c87bf025a 0x43605c810301ea 0x178c3d387910fd5)))) (q (q (q (w 0x14dc3ef89150de6 0x1fdc32b8a190a2e 0x1f8a0abc3470c46 0xe5411582530b5e) (w 0xc9c28b84a500a2 0x1f640eb8a530fbe 0x32c1a3815717e2 0xca405187cb16ba)) (q (w 0x3d4007812d0f6a 0x1d4417d815f0206 0x13f40ee87d50366 0x3fc3bd810d09ea) (w 0x14631c87bf0172 0x263c3f182d11031 0x1e9c1db83f1067e 0xbc44af853f147e))) (q (q (w 0x43427780510fd2 0x7743ea81b30ea2 0x28c3e58b5d02be 0x3d400786390f7e) (w 0x1f52028c0b90206 0x1440b984b90256 0xca417d810316ba 0x28c3e580b901ea)) (q (w 0x942086c6390f7e 0x152c0c9c47508ee 0x4343f482df0916 0x5cc25c87d509f2) (w 0xca4007803300a2 0x40c07a877b16ba 0x1ed405c80cb01fe 0x28c3e582fb025a)))))) (q (q (q (q (q (w 0x121a028c6390f7e 0x154205cc48b0326 0x32c0b580a5170e 0x343f4854b0172) (w 0x28c3e581370066 0x3d631c87bf0f6a 0x110432e8425079d 0x121c05c83510c46)) (q (w 0x32c3d385170ea2 0x15c5778b6f014a 0x1f5425c817302de 0x343f487b501ea) (w 0x28c3e581370066 0x2b7a07ac6390f7e 0x1f52081c137097a 0x3fc25c877b09f2))) (q (q (w 0x28c3e5816b02e6 0x1e9a086c6390f7e 0x12c3a882eb1542 0x40c07a810d014a) (w 0x343f480510f12 0x1efc05187cb026e 0x27443ef404b8c72 0x20ec09186f881eb)) (q (w 0x14dc0ab880d0912 0x5b406580ff0ef6 0x29409b80330972 0x1e241a08a930ea2) (w 0x1efc05187cb00a2 0xf9c1f1800d0c72 0xee44b08980821b 0x7b421287df0796)))) (q (q (q (w 0x23b432d87e303ca 0x1f54292843d1236 0x1e2405187cb021a 0x1efc3da80510682) (w 0xa3c43d410d8c72 0x1fdc0f388ef1086 0xd044d58a2d11da 0x1e243da87d513da)) (q (w 0x43431c87bf00a2 0x1fa402581450db2 0x13f427a8866825b 0x32c07f80b90ef6) (w 0x43409684b902da 0x1ed45498751014a 0x4dc019800d0f12 0x1b641a080a30f96))) (q (q (w 0x12c3f48051028a 0x1f7a086c6390f7e 0x4b647681ed105e 0x12f41d884a50a2e) (w 0x12c36c8341021a 0x28c3e58145026e 0x14431c87bf0f12 0xebc07a404b8fd2)) (q (w 0x4b428b84a5072a 0x28c3e584bd04be 0x18e43df80510f12 0x129c3e540f58682) (w 0x43631c87bf0146 0x1f8c05284510ea1 0x1f641288599017a 0xf3c46183cd083e))))) (q (q (q (q (w 0x251c2ea858f00ae 0x7b42ea87df02da 0x196c325804103ca 0x145c32c880d11da) (w 0x1e240258215021a 0xd0431c87bf00a2 0x4363f480f50f6a 0x149442783530621)) (q (w 0x85c43d412d91f6 0x28b447681e70fd6 0x1f544d5812d13da 0x1f2c15c810d0972) (w 0x1efc02887890146 0x3d43da83410c72 0x2d8c0a340f58fd2 0xad40f5852f04f2))) (q (q (w 0x4421489ed0c56 0xff440682d705b6 0xd0407a810f16ba 0x28c3e581450572) (w 0x1efc02887890fd2 0x19342b740f58c72 0x145c32c865b0c42 0xf441ca84450956)) (q (w 0x1f644c089c31186 0x15c31b87d50f6a 0x5ac19a84b9097a 0x1b6409c82e902de) (w 0x12c10a80f50f4e 0x28c3e581450fd2 0x9a025c6390f7e 0x9e0a287a70db2)))) (q (q (q (w 0x23ea07ac12b0095 0x3fc0b2877b118e 0x18e43df80a30f96 0xf242fd821881ff) (w 0x270c0e680d501ce 0x2204357847509c2 0xa1c38b86c30de6 0x20ec18f843d089a)) (q (w 0x1544562836706a6 0x35647d84f906c6 0x2b845aa8041173d 0xa1c1478373046e) (w 0xd8c1b38485090e 0x19c1e840e78a92 0x4a446a82510d12 0x8d428e85270246))) (q (q (w 0x1e2406a814501ce 0x12c01388ef0572 0x39e31c87bf00a2 0x5dc21d80a10355) (w 0xd9c0fb854f050a 0x2a4c3a887eb0636 0x14402580270f12 0x9440338a048143)) (q (w 0x145c0738527132e 0x28456281230252 0x28c3e58235136a 0x12c01380d50782) (w 0x18e43df80510f12 0x6a412840678572 0xf3c1e689b5087a 0x129c0bb83950a2e))))))))) (q (q (q (q (q (q (q (q (w 0x29405e80c9137a 0x3fc033805702d2 0x1f2c07a8a930ea2 0x1efc02887890146) (w 0x1fc05040678c72 0x2d741e08a630ea2 0x1efc03380a30f96 0x149c46a407f8c72)) (q (w 0x1a24477807f0a3a 0x440f5862b056a 0x43c5ae82db05ae 0x1e2405187cb00ce) (w 0x1efc028804b004e 0xcfc01340678c72 0x19e3ea80670096 0xa5c50e8bbb0fbd))) (q (q (w 0x5b43a88057037a 0x4ac12f80ff173a 0x9c03387b5097a 0x1e2405187cb0faa) (w 0x12c02886390f7e 0x12e4099896880cf 0xc6c199848680ff 0xd843bd8b630ea2)) (q (w 0x1e240a282791526 0x1a3435a833f0022 0x7ac31582b50566 0x1e2419f82db05ae) (w 0x4e45ae87a70022 0x1f2c02882b9021e 0x25a431c87bf0146 0x12c03384b90143)))) (q (q (q (w 0x18e43df80a30f96 0x9fc3bd404b9042 0x1d440d981ad0faa 0x19e3f4887b052e) (w 0x1dec27c80d50249 0xcfc5498751035a 0x1e2415c8067004e 0x14431c87bf0096)) (q (w 0x12e40508066804f 0x28c3e580270faa 0x12c3c486390f7e 0x9b43ef402780a2) (w 0x265a025c1e503da 0xdc42458bf10806 0x1f441e74051921a 0x1c9c39486c514aa))) (q (q (w 0x19d45ac40678bd2 0x14fc25a89f68143 0x3561c7848e817b 0x39e1d8808d1791) (w 0x10f42a740f5894a 0x300c42140ff8a3e 0xed429e8b0e821b 0x1a043138a5c824b)) (q (w 0x4ae0a78bf100ca 0x2702096c53f15c9 0x27241f488d514aa 0x3d625e80f482af) (w 0x26d45628a9902ad 0x994134858482af 0xe8a0b2c27306ce 0x207c08d847b123a))))) (q (q (q (q (w 0x46c24d41698a46 0x64e0b2868a82ef 0x8720d4c33d0d15 0x2a2a0dec017003a) (w 0x1a040e441cd8a1e 0x75e1f78a3c8393 0x2dec2a782451855 0x177c4f389ab145a)) (q (w 0x7761a383671232 0xfc20fbc5411285 0x1efa10ac9f913e2 0x30cc442421789f2) (w 0x87e1a684d08433 0x248a11aca19001d 0x143406a4251861a 0x97e09b8a1881ab))) (q (q (w 0x9b63e580a30f7d 0x2d320ebc54303ad 0x1cec13a427386d6 0xd3c13885e303e2) (w 0x9c61b289a883e3 0x9d62a1817f108d 0x20e213cc543094d 0x27ac492427f8a1a)) (q (w 0xebc2df83e08523 0x143406a8ba9003e 0xace1c584b508c2 0x28ba15ac53f1375) (w 0x286a15dc5a3075e 0x12d409d892f147e 0x9fe260827e85bb 0x140a16fc0270ecd)))) (q (q (q (w 0xffc1be42f196f6 0x2de217dca11139e 0x1b543f7430d863a 0x12ec5524311909e) (w 0xb8617084a88627 0x25e2016c02d0fa9 0x10d41e9827b0346 0x16a4415858f025e)) (q (w 0xa0a097c1ff05ee 0x4bc21a88270cc2 0x16a4173882b0b1e 0x1922097c1ff05ee) (w 0x16d4141849f0cc2 0x20ac2c7885d086a 0x7fc17b85a905ce 0x158a097c7a7025e))) (q (q (w 0x70440241a388d2 0x8d650182348507 0x236a18ac63104d9 0xc5e2d384bb075e) (w 0xc663d382f90ecd 0x1bc2a789b3079d 0x1efc37e87d8863f 0xdac18943278f6a)) (q (w 0x7040a7805711be 0x169c3df80e30fb2 0x18bc3c48631064e 0xc541798797025e) (w 0xc5a179c7a70632 0x29fc25186490cbe 0xc4e2d384bb075e 0x1e9a097c12f0f11)))))) (q (q (q (q (q (w 0xc5e3b382f312d6 0x1e9c18b81390ecd 0xc660038796862f 0x11f400383270f2d) (w 0x1bc14c821c864f 0x124400343298382 0xc4e3188312865b 0xca43dd84b1063d)) (q (w 0xcb43cb8261089a 0xbcc18983170fc6 0x1244193812f0c5e 0x18bc1798313062e) (w 0x1c74484412f825e 0xb4097831484c3 0x6160c28194825f 0xf4c15281e312f1))) (q (q (w 0x54c2f6885d075e 0x7fc324809f0b26 0x1e9c319862f05ee 0xb8204fc12f0b42) (w 0x164c3d3802d0442 0x168425d83af0c92 0x19220a9c315025e 0x1d9c17c8195897e)) (q (w 0x1efc0a987b50dfa 0x18c418a87d90f12 0x1e9c31987970c5e 0x27e04f812f0b42) (w 0x3a0a9ca25031d 0x29fc15b86110042 0x27c016812f0b42 0x78e3d382f714ce)))) (q (q (q (w 0xbe4016813912d5 0x1bf457642218f4e 0x18bc3ec80070f2e 0x1ed43e582210ece) (w 0x7fc0f14007805a 0x1e9c3e580070f12 0x1c2488314800f 0x78e501882e800f)) (q (w 0x9b441782bb1405 0x18c43208a7f0c1e 0x1e9c01685a1000e 0x128a003c12f013e) (w 0x1daa04fc341119a 0x2b0c16182c70252 0x43c255412f855a 0x1c7416142219586))) (q (q (w 0xac1558175035a 0x8411581b903a2 0x1274099800f010a 0xc8432f84a3094e) (w 0xab43f48b2d14c2 0x12fc17f8649000e 0x89a015c5a90402 0x5d649b827b0b16)) (q (w 0x5d4113c89d0b1d 0x16a431787970502 0x89a0bac0070ca6 0x89e003802b0b52) (w 0x3c09988cd094d 0x184404f858b0042 0xd040ba82270baa 0x192410084390056))))) (q (q (q (q (w 0x1e5c3b382ff097e 0xc542d480070c66 0xae09984a68043 0x27e2538137001d) (w 0x27a0bac6390f2d 0x267c3cb402b8056 0xd0417e87e8813f 0x8062d0802d000e)) (q (w 0x7043da8a890f7d 0x29fc2ea863118a6 0x80459687e90b42 0xb401087890d06) (w 0x80631e88210f2e 0x1e241008ab70fc5 0x140a100c0070042 0x9b2113c54f09b2))) (q (q (w 0x1c01082cd040e 0x23a2010c6310402 0x6c40d142018b8e 0x81e27c82908347) (w 0xd8c140c31d1829 0x305413180a88557 0x1a131c57903ca 0x20fc3df802111c6)) (q (w 0x112c27140078c62 0xab40a6814900ba 0x6345ee40218242 0xd0453b418d8946) (w 0x6a619b81a8856f 0x15da0d1c5110345 0x40443642bb8716 0x144c2578a3685c3)))) (q (q (q (w 0xbf65048c3085e7 0xc4e03280df0295 0x238218bc5a30b29 0x38c314862704ee) (w 0x77629481dc84ef 0x239a18fc39b07a9 0xb12190c3ef0a86 0xda413386d30dd6)) (q (w 0x36c369432786c6 0xcb609b86a48653 0x1e5a197c32f0f2d 0x76c3cb41cf839e) (w 0xb2e165879683b7 0x1e5a083c1070f2d 0xae431d40f981f2 0xd3631b87968667))) (q (q (w 0x1e5a0eac1d50f2d 0xae418142ef85de 0xc0615c83008607 0x1e5a0efc2b903bd) (w 0xae4198434f940e 0xd7e15c839c8663 0x26921b0c2b90eb1 0xae40cb43658572)) (q (w 0xae627f8796832f 0x1e5a013c0270f2d 0x216c4ea42df85be 0x18ac470436d86f6) (w 0x5e00b80150912 0x8721bdc4b90641 0x1734164429b8536 0x37c3aa437d81d6))))))) (q (q (q (q (q (q (w 0xe3e1468888870f 0x1b5415b899d0a35 0x12d44f442b78ff6 0xf6402484a8873b) (w 0x12bc4e943a38762 0x28629f80a0875b 0x3ee54e80fb001d 0x12d45d4892d08b1)) (q (w 0xcd451482ec876b 0x24643ed87e106c6 0xe541d782f30e3a 0x24bc09d82dd0a7e) (w 0x18d425a8175172a 0x8e412b88e48277 0x2842ad85d1036a 0x105c4c287e90a7e))) (q (q (w 0x2e9c00f80250ef6 0x268431a800f01f6 0x9fc230813b0756 0xb7625a838302ea) (w 0x2d430985f70cf1 0x15642ad83e1036a 0x6d433c855c85e7 0xbcc235846d0bee)) (q (w 0x940c0823d014e 0x123c29c84ed003e 0x1345d3838b07e2 0xeac25a89a10c62) (w 0x268400782dd0276 0xfc200fc13b096a 0xeac16e801f0e12 0xfc438487de803f)))) (q (q (q (w 0x124007413b8756 0xebc1da80c507b2 0xe0c13f87df0d4a 0x4ee25a813b08c2) (w 0x8e412b83030725 0x9415984170ba2 0x18d4062800f174e 0x9fc09d8579003e)) (q (w 0xe0c1d181750c62 0x1fa2012c4b508c2 0x145c1ca87e304a2 0x944eb89590952) (w 0x1d9a012c4b50276 0x1db209dc7e9155e 0x4ee09d87a9130a 0x6065d380f7001d))) (q (q (w 0xe0c1d180fb04fd 0x4ea0dac4b508c2 0x940508175003e 0x11841c183a30302) (w 0x960da827f096a 0x28651f8a1b0951 0x7c25a8215027e 0x314050401f804a)) (q (w 0x7e00f8025096a 0x9425a8215001d 0x7e00f80f7174e 0x854247838b001d) (w 0x7e25a8025003e 0x14e425380c709d9 0x941d5801f07e2 0x1c74426401f896a))))) (q (q (q (q (w 0x14341d583f0804b 0x2b2200fc01f0a0e 0xd3418c40c58492 0x4ee0c2819c818f) (w 0x4fe0f5812905b1 0xd8c5618ae1046d 0x147437941818682 0x6162a8854d088a)) (q (w 0xd8c44281a90cc9 0x6e454441a981d6 0x42e4cb810a836b 0x7ae38e850f0fa9) (w 0x1f5210ac40b0a29 0x1f2c3f18751074e 0x5a639b81688493 0x17641d0891f0929))) (q (q (w 0x2f6c16342518a3e 0xec34742118422 0xace2898a4284af 0xa54161824d0c09) (w 0x1145c442dd8646 0xe4e18e878485e7 0x22121d0c3c702c9 0xa4c1b343a38486)) (q (w 0x3a60748878874f 0xeae4f18265184d 0x12140a686271261 0x3841848887080a) (w 0xc261f488d51252 0xed644680411021 0x10fa05cc9af0171 0x3ac1b643b7889a)))) (q (q (q (w 0xf261278a8686db 0x4aa1e9cbcf1051 0x28d4085412b81ba 0xdc413b81c707a6) (w 0xdc45fa88d31312 0x42e15685650b92 0x71e01c80451185 0x2dfa13bc3b51829)) (q (w 0x1a3418843d3876a 0x175c3b043119126 0x61654c818487ab 0xf441e5801304ad) (w 0x85e10b877a84af 0xade156838f056d 0x1e22117c22f0f11 0x4cc53a407b80f6))) (q (q (w 0x186a1c7c4bf000e 0x8ac3c443cb8b9e 0xf5e50e800e8457 0x163c1ca81e5177d) (w 0x10321f3c1210b1a 0x1caa1f6c66911a2 0xdc1b1832904ce 0xc940a7814906d2)) (q (w 0x6405f426781b6 0x136260804c8033 0xcbc04c8a4d0275 0x277436140bf8476) (w 0x150c2a283f08277 0x210c4d68a568477 0x1e6a194c32317aa 0x1acc4fd432f82ae)))))) (q (q (q (q (q (w 0x13c427b8b4b1086 0xfd633a883287df 0x12221fec5bb0f11 0x15d457f83630582) (w 0x1bcc4f787230a56 0xdc44e18ac5148a 0x27da1ffc2ad0802 0x19d415a44078a8a)) (q (w 0x102e00386a0856b 0xeaa073c4bd01cd 0x15240c843ab84d2 0x5e07080168323) (w 0x1e22070c5651275 0x103632482ff85fe 0x1e22207c5b90f11 0xa943c442a38546))) (q (q (w 0x7460e88788854b 0x1e220e7c1cf0f11 0x16bc3c444138b7a 0x10662cf8788882f) (w 0x1e2220ec5a50f11 0xbdc3c4441f8b56 0xaa6154878885ef 0x1e22150c2a10f11)) (q (w 0x22c3c442238446 0x23e04787888117 0x1e22048c0910f11 0x2043c44085810a) (w 0x1e603c87888103 0x1e220eac1d50f11 0xbbc3c442f585ea 0x7ee0fd878885df)))) (q (q (q (w 0x1e220ffc1ff0f11 0x7643c441d383a6 0x226044878883b3 0x1e220fec1fd0f11) (w 0x8b43c44225844a 0x8a61148788845b 0x77a104c20d0411 0x83404941df841a)) (q (w 0x83610683008127 0x2952103c0dd040d 0x7fc2c943018222 0x12f404883dc884b) (w 0x10a60fe82ea87bb 0x56e0ad815d045d 0xb0c407862b0511 0x10de4f186ca82bb))) (q (q (w 0x2dfa21cc9330fb1 0x116022839b0626 0xc4e0ff841d0451 0x3a21fc93d0f95) (w 0x110617a808514ce 0x9b2222c46b0739 0xe45dc4451905a 0xbd45d944579476)) (q (w 0x2e2418e877e88c3 0x25dc411826f08ae 0xe64028426f9886 0x13c450a8a2280a3) (w 0xe662b2829109ee 0x3b412581930d55 0x64e31486dd058a 0x1ab434282b101d9))))) (q (q (q (q (w 0x1adc0c98b0488d3 0x174186826f08d2 0x514249814f00ca 0x50600b81408327) (w 0xc8c5288be301d9 0x64c3fe82ad0216 0x5040a28493061a 0x51e29b81468217)) (q (w 0x99a0c9c2b90595 0x99e06d83250ad6 0x8fa137c1fd001d 0xb1a150c2a50542) (w 0x8a436181b9135e 0xa5418e81e503e6 0xd8c5288687050a 0xb1e19f82ad120e))) (q (q (w 0x11a658083b114dd 0x24425e813902e2 0x834048446d85ea 0xaea239c16f02da) (w 0xf7a15dc009098a 0x2da1efc09107fa 0x215a023c0bb008e 0x26440b940b780ae)) (q (w 0x5f4007447b976a 0x80e1018205047e 0x8160ff894d0f19 0x1e9a11fc2f50a6a) (w 0x8f405344858e72 0x18842f284a4847b 0x29dc32b810f0a2e 0xd462eb83511022)))) (q (q (q (w 0xb960fe813d05c9 0x2f1a243c3231819 0x4e40b9816f15de 0x52a24ac94f091b) (w 0x2a72021c03b0086 0x142c13a414b9456 0x9d61d6814b14b6 0x299c17483570411)) (q (w 0x24403e800f143a 0xd5e09c8171010e 0x126e0d68acb0e91 0x1e7c31e8a8f08e5) (w 0x5f60be80c8893b 0xef224fc1ff08c1 0x4e417c84a9126a 0x102a1decaa7000e))) (q (q (w 0x19c4206440b866a 0x104405a44a5881e 0xaa411683e1009e 0x6dc23283eb07fa) (w 0x1046154822e87d7 0x118a0efc25b03bd 0x1dd212dc3850b5a 0xe160658b01158e)) (q (w 0x11ea231c1230d9d 0x10cc5f54465977a 0x1260248a728867 0x6d2104c27d0411) (w 0x62412941b58aca 0x107411641898bae 0x6c41e425383fe 0x7fc175401b803a)))))))) (q (q (q (q (q (q (q (w 0x256c50087ec803b 0x1ad429582d484fb 0x10642c942d5851e 0x20420844b183fe) (w 0x14067872a8103 0x273c4c48a82800b 0xb7a208c565121a 0x12cc01544b78632)) (q (w 0x24bc2198b94898f 0x2140b38441001e 0x233c5b5416780f6 0x264c22d4433872a) (w 0xdee25c837b07ea 0x3a63bd871d01d1 0x1b8460381c907a1 0x297c4e6824d0822))) (q (q (w 0x1f644c088290d22 0x2ac456a41c98f6a 0x784007424d8a7e 0x286c45c41e1871a) (w 0xfd654d85110a12 0x130c51044118a7e 0x18741e585c08883 0x157a1e5c45d0bde)) (q (w 0x1dd222dc5070a76 0xcd439982e51602 0xbd43a4898f053a 0x1ec042800e85cb) (w 0x10c402780b080f7 0xa8c117822d04b2 0x74413740b18116 0x2bc456d41d185d6)))) (q (q (q (w 0x1e64197875a84b3 0x1e4112426f8f3e 0x1a3437d407983fa 0x1c2197c3790547) (w 0x4f41754431872a 0x19fa09ec2ef03fa 0xcd437d41fd8c7a 0x26d428b86f30cd6)) (q (w 0x117654c88a3158a 0x1f8a265c6f30df5 0x7f43df87b508ba 0x55c16f445d8faa) (w 0x145c0c644cd8f6a 0x13863b183e889a3 0x11743ea84cd0f7d 0x133618e832888bb))) (q (q (w 0x138e06b848304ad 0x5423a83b707a1 0x6c41e848b0912 0x48c15143b781d6) (w 0x1a1c19f81f31022 0x7ce15685d3076e 0x2572151c9bf0545 0x2ba21dbc33f0232)) (q (w 0x105c05843d185ea 0x28343a887d9035a 0x26d454c8843148e 0xcd41b18367063a) (w 0x30ec3ef877b07a2 0x4e44ba8241158a 0x1e9c3da826d05ea 0x6a2058c45d004e))))) (q (q (q (q (w 0x221442683690486 0x120c0e586dc8353 0xfbc5228a1506e6 0x1b5436186af030a) (w 0x29440d48323063a 0xab43da87df07fe 0x2c422e80270bfa 0x1ed40ab87668163)) (q (w 0x2c63ea87bf0162 0x61629f8c230f4d 0x9b20d4c4e106d1 0x1f8a0e5c0b1030a) (w 0x72e3ef81cb03e6 0x10ca0f9c2f51789 0x42e3b3810b0926 0x1dea0e5c0b10396))) (q (q (w 0x1f7a1b9c76704ce 0x72e3da826d0396 0xc3c1748a551175 0xda419a82951392) (w 0x1fac3d382ef06c6 0x1dea1e8c7e30ece 0x2a2409581b90326 0xd343ec89810aca)) (q (w 0xedc3d3813d05de 0x9c1e8831b0ece 0x64e0e5826d0fbe 0x53c0a6811701a1) (w 0xc3c36389c914aa 0x64c3da41cb8686 0x12e40c641938f7e 0x1f7a1e8c53f0cea)))) (q (q (q (w 0x2c40c983d10216 0x19aa085c26d0f6a 0xce40e543d18cea 0x262423a8a268397) (w 0x32c2b2890d17e2 0xb2c0e487d91302 0xd8c1b3831b069a 0xb7c3ef87b50396)) (q (w 0xad41778241039e 0xb7a0e4c5fd0f4e 0x2c40e481cb876e 0xf42058c10b0326) (w 0x2c4136410b8a7e 0x14cc03340b18f7e 0x5dc39b892102ca 0x19e5a9839b0236))) (q (q (w 0x266400a80131079 0x11a41ab40138036 0x2fb20b2c4bd05ea 0x13320bbc4bd05ea) (w 0x26d41b38363051a 0x26740bb8695066a 0x2c461d81650ef2 0xbd409c89750472)) (q (w 0x5de0d682e482cb 0x1f4c0bb82590ee9 0xbd41ab813902ca 0x2c425e809103e6) (w 0x3cc1f58a1a82cb 0x56c0e981d1168e 0x9e40b283fd054a 0x4e40f9835712ea)))))) (q (q (q (q (q (w 0x12f404887a705ea 0x3f4145415b8162 0x1754301416581e6 0x564079828a82ef) (w 0xcfc408810f08e6 0x64e16684bd0c7a 0x55625e815502c9 0x596058819302b5)) (q (w 0xcfc4da84cd06c5 0x7265288193933a 0x30bc1f741cf855a 0x6c1b6848b0912) (w 0x1b54361868d135e 0xed41b18123063a 0x1d3c19f83a71022 0x6b41568a51039e))) (q (q (w 0xd920b2c15b02ca 0x2b40c941cf951e 0x5960ad81650fba 0x16cc3bc81c90eed) (w 0x5960ad8165055a 0x12741c281550205 0x1f4c2d987750936 0xb3405884bd02ca)) (q (w 0x11ca081c15b055a 0x8a408781b9175a 0x1a1c142881103ca 0x24431e8907067e) (w 0x20f20aac4bd059a 0xc740dc86c3135e 0xed41b181e50452 0xcfc34382850526)))) (q (q (q (w 0x5540d68751120e 0xab404887df14a2 0x56c0588af507fa 0x110c52b41038206) (w 0xce419481a882ab 0x55437986fb0686 0x1d20adc9b5133a 0x45c00b868d0a02)) (q (w 0x1fc44e4814f0da6 0x1d941af8017861a 0x291c361416582b6 0x272408b840500ea) (w 0x1d9c07180168327 0x40c05880178782 0x6a613881488207 0x20443a8810f01e9))) (q (q (w 0x1c743f1833f1596 0x73a07ac53f109a 0xb3431e877b035e 0x6142d980f50196) (w 0x13bc0d780e881eb 0x11ac33a8a9b0ac2 0x40c25a853f01ea 0x10441b940f58162)) (q (w 0x3d400b41038cea 0x1f2200bc7bf0162 0x3d601f87c302b6 0x11ea00bc01704d9) (w 0x6bc04882f5128a 0xfdc0b441c98992 0x2c120b4ca8114e2 0x73e2b280e1074a))))) (q (q (q (q (w 0x235435d86ed059e 0x26744da81550de6 0x2c41e087d505be 0x7463ef803f002e) (w 0x261c1878a4b0731 0xd8c1b48339018a 0x159450a8a17136a 0x289c23f8a1e83a7)) (q (w 0xa44240809e83e7 0xc2c1b3862d03e6 0xc6c44c8307060a 0x159450b8a1503a6) (w 0xbbc0c3834d0fb2 0xc220e9c2df136a 0x154429381a10322 0x37410388fb1522))) (q (q (w 0x26d40e9877b042e 0xf043ea87a705be 0x1f7c0e880170162 0x64400b81ca8323) (w 0x68600b82de8323 0x73c0fa85d90871 0x1a3c34286f10d6e 0xd343ec80e1142e)) (q (w 0x2e5400789c90022 0xf043ef87a7027a 0xedc25a853f007e 0x5c0c880b10342) (w 0x14fc33a83f4802f 0x5240878968839f 0x73c0e8c77b01ba 0x12d400b81a10fc6)))) (q (q (q (w 0x70a00bc1910162 0x5c13640b1872a 0x56c3cf40178f7e 0x1a414041918f4a) (w 0x241c3f58265076a 0x15e40d0c687067e 0x1f540ad87e28387 0x43c546818483a7)) (q (w 0x74c3b384b912d2 0x1d9a0f9c26d00a6 0x17419741f5893e 0x27240a781490da6) (w 0x1f8c0a0820781c6 0x7fc20c8593072a 0x7cc00b81f50f6a 0xb340c287668283))) (q (q (w 0x1f641b6820683eb 0x74c0f9814103ea 0x64c0a442078fc6 0x1ec41b68c43029e) (w 0x7d4071830d040e 0x9b40e981f30282 0x101c3c583f08283 0x107c04884bd14b6)) (q (w 0x5943af4193875e 0x1b0a0b2c1930782 0x794446833d0352 0x92c0dc83590456) (w 0xc340c887fd107a 0xc0c0b280e3083e 0x107c21281930c7a 0x3d400b8141075e))))))) (q (q (q (q (w 0x50405e826c81eb 0xfc207ac0f5002e 0x6843d3414187da 0x1d9c00b8579093e) (w 0x6460ff858e82cb 0x6443cc81570f3d 0x594471841d0bd6 0x3d451c801701ea)) (q (w 0xa841294165802e 0xb9c098835500f6 0x6860ff82f505d6 0x170a0b2c16504d9) (w 0x17ac0c841a983fe 0xfc3e54191883a 0x3d40b2812d03e7 0x113426740f5802e))) (q (q (w 0x3d401341658026 0x229c0ed821683eb 0xb9c3ea87b510a6 0xbbc0ff8a67046a) (w 0x18f40fa826f09aa 0x76e07a87e3002e 0x1e9c0fac1ff08a1 0x76e00b81db083e)) (q (w 0x10840ea80810ea1 0xc5c4c08a030f6a 0xbbc0ff834d003a 0x17ac16f87d50f4e) (w 0x3d400b81db083a 0x20407a81ca8103 0x72e07a834c8103 0x214a040c08104d9)))) (q (q (q (w 0xbac17382b9017e 0x2fe17781ff027a 0x2fc0eac3b70f4d 0x254c3bd87510362) (w 0x260416f87d90256 0x2f40e587e30f6a 0x9b400b80f50102 0xfc433a83ec817b)) (q (w 0x107440a834d1482 0x3d400b80bd0bd6 0x1c200bc7bf0102 0x87a040c4491292) (w 0x1c0c48e814d019e 0xab44e589e10232 0xd9c3c18362817b 0xd0c35a87f4817f))) (q (q (w 0x2a6437980bf0672 0x56c3d989b5158a 0x466213897a81eb 0x26c20e5c97d176d) (w 0x6140e941db81ae 0x1d9c2498118830b 0x61408cc0170532 0x81e1db8766830b)) (q (w 0x204c08784a70972 0x5c0e9853f030a 0x6160f987df0fc6 0x1f520e9c1ad1485) (w 0x26bc39541f382b6 0x5c42c80f4843f 0x3d60f987d3030a 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,18135842856281024625795076),(3,2040039),(9,4169401049958079438853),(11,140201960611880),(12,25388807397082652425232390),(13,37936842579973),(14,1040432681274490920),(15,123709488275657),(16,30830818462434882341896217),(17,8117540287059971874949),(18,85765598388244),(19,1253428),(20,8117540287063126081677),(21,999917878961709188),(22,2039904),(23,108312969494662),(31,8120885333),(33,39034340671495),(34,14456835245865532232684363010661335058),(35,7674638256168252833927),(36,118761685328007),(37,9408924970999840317479),(38,1013427027636887685),(39,13825794191),(40,255046176606008900353307754500),(41,100061262815257),(42,8781695141207252517064),(47,391853304319385607),(51,4649083966363760402457),(52,507949),(54,40134926172177),(56,51132458672198),(57,69823149563951),(58,21762140573662811898560516),(60,55617340003327623834951720),(61,84122438541352),(63,1148541614467260563),(64,571978472740778771667424485449),(65,65289853509024612403519621),(66,84121834528808),(68,110510113595432),(69,84122371432488),(71,110510650499112),(72,110511187370024),(73,7379346223155702169641),(74,5435965562736259444524163438542852),(78,1013422626637553797),(79,56826302378620841930293300),(80,8302007728900002095254),(81,712789),(82,84122438606985),(84,9372026980913873535142),(85,255046175609776619138863742980),(86,7583752239),(87,136901613125656),(88,131404995027045),(91,8301994186211859808265),(92,119989282180510362326441990),(94,459397402118651929),(95,222105509994537),(96,14905239456675306741796),(97,62125963976721),(98,55531914272813),(99,436896446344929305),(102,9408924972660920205478),(104,1824004580007124998),(106,8302007727800557142149),(108,2250709958520020836358),(112,56631627030535),(115,64987179291706597158600849),(116,85768081678389),(118,88255274419400942389723140),(119,25388475337673277540712452),(120,9445818460806795624557),(122,42374010698611195034608976965111816245),(124,86321663205428),(125,66498890031621679220957318),(127,53332153065545),(129,77077913344504265039872053),(131,86321663090740),(132,66498779238544706290983045),(133,1148550411231879358),(134,38387453461827544915755052),(140,77076843104533534135197749),(142,25389360799404313821626372),(143,123325043930958643830816797),(146,8523409190181364228249),(147,983092),(149,250089580302844534525828243481),(150,1148550411634614487),(151,38386530966984126571511826),(157,3136207726600731828249),(158,968374534258720808),(159,30239925542919),(160,77380661380312226703556814),(161,3800470672084522532871),(163,314465787703444085630595989524),(165,7969952819826344042629),(168,3320765255824324280364),(169,16949137695868661122944788887098163204),(170,7584096335),(171,53332018798617),(172,65289410570969868984828037),(173,62128917225525),(174,2048738796925900810285083424792612),(178,18777414486423941722101818540110790662),(179,569517405213601089508321861672),(180,56631359103001),(186,1744948),(187,131399223476269),(188,55617339886213690410459230),(190,842259452048605331),(191,999920078253432979),(192,4685720717993451946006),(194,77077876473532461120921653),(196,55617339886213690410459206),(197,52232104517700),(198,77380661330763833635692744),(199,252556090025577527100190015492),(200,1148550411634270248),(201,9408879927316784029736),(202,9445854489604284416153),(203,66497266479428222669914165),(207,12215050293),(208,9408924972107942797352),(209,9445746394416463192209),(212,9408924972109151002664),(218,743150570143653961),(222,37936372719621),(225,126997284429864),(227,454910296507867143),(228,8301940157310250983464),(229,77380661294669604869021737),(230,68010268680586249578455185),(231,9408924968811555791005),(232,77077323008161506667438105),(233,66498484090637877402304657),(234,1490969),(235,9445881515601102069975),(236,125905155432488),(237,50583239565331),(238,1040481),(239,42207877501359258044382718646785843241),(240,72846230253995293899169938),(241,8523368657784315240580),(244,382836208453361669),(245,995412622080188469),(247,123709689569425),(248,572013781216280623),(249,123152886308917),(250,8560329698276877459496),(251,77380661380305078804144288),(253,100617059360808),(254,141303352131705),(255,127005875298344),(256,508962286652989476),(257,69822218365786768201179268),(258,69822255308792517060386856),(259,1245239),(260,1035932928863944745),(261,12214526005),(262,1116994424627699753),(264,255031667983396377978766172164),(265,53332622827535),(266,1008927827197304988),(267,116558702321757),(268,279256165937225769),(271,982950083080106754056984248324),(272,8191322751507100000309),(273,128105521225768),(274,6789194543930004275240),(275,29319882598398821862572060),(276,8560081975006121230376),(278,8560118009300832550952),(279,8560118009300698333224),(281,3689614556259667820550),(283,2250764014361342476316),(285,140202699579596),(286,113262248190086),(287,8523220004906784710696),(292,131956429471888),(294,77077507516135194125517000),(296,508963389251969103),(297,72846303856306410151280680),(299,15089796980401340850194),(300,828762946816876573),(301,8892362086603686486152),(302,534852666298923245296348700805),(303,1040450275608043655),(304,85769490702377),(305,5152326320672601464858069680054278),(307,3557007385),(310,1753300),(313,887265758219247657),(314,77077101647232625978974365),(315,2068959301668795535373010177687591),(316,1148538315999994006),(317,1144046262788145329),(318,463918595878494268),(319,1013427027905683604),(321,66498890031566697129222185),(324,391858250309730311),(333,508929300297293832),(337,34154442048105532411133956),(340,132503030603816),(341,252558508319983664419641286662),(345,64382863906313925882445969),(346,9408924968811555643564),(347,314470925933356878179521175577),(349,574473699359210129510244614277),(355,574445285875711423098047078440),(357,846777896022474804),(359,819252),(360,141304358772848),(361,90716957876292),(362,1819484489316114470),(366,508967234589573165),(367,426008),(368,7969952819276588228761),(369,689133765914558518),(375,101717106917416),(376,29319919532424863888818204),(377,21460573363691889757585447),(378,101717107744808),(379,136901614297128),(381,97926791872973894003752969),(382,4169324483266855952406),(383,136901614051368),(384,1787969185918410761),(390,46733204037657),(391,26575626284),(392,4685711708044142985222),(393,72846303851798961427906600),(394,2040022),(396,8412152194057900466201),(399,88859848194340627136561192),(400,9408875425917187055816),(403,3320765255824123011092),(406,8523364153085175996551),(407,279790468769031917086483464196),(408,12685008949),(409,136354744401973),(420,162184005533772),(421,69826370822199),(422,1876020),(423,688180),(424,65289926931160952537014325),(425,3020234781),(431,8855121764102300934165),(432,7379400237759766896661),(434,5030569956677744749795134334468149),(439,4169419074803425943564),(441,10470228021),(444,283750967458062340),(445,631422266302691426389590605977),(446,46733271146501),(451,238718270792998917),(452,8449622216635707891860),(454,8892362091551219982469),(455,1121514518138265747),(457,3959857172),(459,34155881069802362142638084),(462,70126220946838673564442760),(464,463915296739418121),(465,270246217769164845),(468,98531217821736868141146180),(469,69825900978223),(470,1148536116775346377),(473,1044962120633344135),(474,34088551882759),(475,450585),(478,75263602232834391981367446),(479,77380144799408472895103136),(481,123709890871453),(482,88859848212345678522023959),(484,55529901105197),(485,348491517900040969106030820321029466202153),(489,2068959300762027352157247196250116),(490,572019281995743270),(491,8523364146484884848772),(493,328795760898547716),(494,70125630542932577147363368),(495,72845750562080487002808360),(498,1567305453124878364),(499,8781695141198728454169),(500,224306412503116),(509,454903699236659205),(510,132506789158952),(512,55528894382125),(514,218254736023556),(515,9408879927867479810249),(516,1026935627428962436),(517,1148544913606688831),(518,9445854489604351270952),(519,136905372803112),(521,136904835670056),(523,132506789388328),(524,128108608659496),(525,56630687965263),(526,132506789404712),(527,128108608430120),(530,1044962120432017448),(531,29140078370836),(532,828762946817548328),(534,14361747509),(535,2080816),(536,109407648718921),(539,314473646348316744244521140240),(543,14362337305),(544,77380144799410671917932689),(546,72846340961486832418758792),(549,1769943792292634630),(552,1044962121371689126),(554,4685981957011764920356),(555,31133566480214698580189191),(556,123709689569481),(557,77380661308244186030014624),(559,68010194893611054184792209),(560,968374536339922984),(561,18438148129687273526575108),(562,65289853400928323191906440),(566,7933005275836059951144),(578,100064081666101),(579,62126568153133),(582,534855083523314630902953484420),(585,83568588398613),(586,534855083523314630902953484438),(587,222109872562229),(588,8523259949),(591,1040449723704746024),(594,9408961006404734492712),(600,1040457421293019176),(603,1026874047126208553),(611,999917329071677572),(613,4169369527510876274741),(616,77380661330760535033577567),(623,1085493418036633764),(624,4169369527510876241969),(625,123616096532843496781291541),(641,3431499767861163425820),(642,8855337958878606598182),(652,53332421566493),(661,222105577119788),(664,2576168110887034285015229172097068),(691,26575601681),(694,30239321432071),(712,8781695141206782714022),(718,1071983720276877513),(736,9150634525732254580777),(745,46732801359901),(749,34156250045217882449068076),(751,8523726945),(761,896317493198602372),(765,17531453724441157293981700),(768,200118431785009),(779,328789163828887577),(801,1157562006184059030),(808,572013781216305193),(810,110621398517234025747955790),(817,77682892722613245707739286),(833,2039908),(835,3691421734),(836,218254266122244),(837,213858904293420),(838,222652312633348),(839,224851335888900),(841,436889300593090577),(844,3318029),(846,29139474259987),(847,571987392802971689),(850,1040449725718405270),(851,3318043),(860,3252519),(863,216057927548972),(865,217707194990636),(867,222105241501740),(868,224854020571180),(871,2250741493062791380996),(872,393263),(873,3557138452),(874,222105442885678),(878,54429382639636),(880,55531042119757),(881,3252549),(882,3318085),(884,8523218991),(887,3318087),(889,222657145061452),(891,572019281996062765),(893,222108932620341),(895,459401799561175046),(896,8117414155484079988869),(898,126455045201990),(899,15052998081041377378381),(900,1040455223679312073),(902,999917329071923353),(903,7933059319581075726472),(905,486444288650321940),(906,5838921781),(907,4132561606655657517102),(908,454900949786730537),(909,972895730301067399),(910,10469482549),(912,3285357),(917,18135842856281024290144260),(920,18135842856281025699545094),(921,3557163037),(922,5838921778),(923,6107619353),(926,9445854494551147217049),(927,40133852299281),(942,8855337958875452915736),(960,10847144912193109417993),(965,8560262140434176327816),(967,277329097792774594871943348260),(969,30829748465705265861550086),(970,30830818381368988665061396),(983,887264655956156457),(1013,491575),(1014,463922444504809545),(1016,46732801155094),(1018,222104905973806),(1020,3691421721),(1024,3763527634444456624153),(1025,62125964075037),(1027,544759509646401568347849367685),(1028,40133852315665),(1029,69521167687169556727668870),(1032,34088551882774),(1034,1148550411634614491),(1035,486444288650149893),(1038,1121514518205350023),(1042,977365238222078024),(1048,633902376145341804362129260566),(1050,11953981098307493601284),(1051,572013783363952665),(1055,2039860),(1056,62128917159965),(1057,3320765255823988736044),(1059,968384434159108228),(1060,53331481927709),(1062,32989040254996),(1063,8523210793),(1064,7969952819276588228755),(1068,1040449724912951449),(1069,46733808001044),(1072,67623522172948),(1073,8523538487),(1076,100615582834820),(1077,454896551270359060),(1079,69825901289545),(1081,69822679760934),(1082,454896551270432809),(1083,65288783381671362859958405),(1085,1040432),(1086,900803498021822473),(1087,495452587550908438),(1089,1842001386330562566),(1090,32989040255012),(1093,22541934731269),(1094,34088551882790),(1095,454917442998018089),(1096,8523620432),(1097,29139809804293),(1099,454892702644117542),(1101,69822679785510),(1103,436895898602479645),(1104,90713266470932),(1105,62128917299273),(1106,454914145604149268),(1107,62128917282889),(1108,25388807397082652290990086),(1109,77380144857964065150599372),(1111,30240126844950),(1112,97926681115942210632744964),(1113,8523161617),(1114,69823015288879),(1115,5838675976),(1118,1121514518004293785),(1119,3726656680787848798228),(1120,40134926082068),(1121,454910296508121096),(1122,22541666271249),(1124,7859218300090709098629),(1125,1013431976379195590),(1130,217709342736460),(1131,1085494519158989007),(1132,141303955308656),(1135,382843355278901268),(1137,46732935602201),(1141,69825297104947),(1144,46732801155080),(1147,5838675988),(1148,109407917236249),(1150,83568588398614),(1151,40135865606151),(1152,8523751465),(1153,382846104057880593),(1154,8191322686632289837064),(1155,450608),(1156,7583793193),(1157,72846340893926240267346056),(1158,486445391383535689),(1159,62870636653085369849487502),(1160,3726571094801937383449),(1161,4026867729),(1163,454896551404675113),(1164,1040444),(1166,1677901829),(1174,1013430327178879174),(1175,972895730301067411),(1178,109413756493959),(1180,38387490413869084560539692),(1182,8523538457),(1184,1013427027301343385),(1192,972894630654484501),(1194,508946894631018513),(1195,463922444504735766),(1202,1040432681274695830),(1207,140202631618623),(1208,131951059410985),(1209,101167352037439),(1210,1148519072331563158),(1211,56631627399206),(1215,9408961006403728113817),(1216,125357748035653),(1217,51133398310982),(1218,8523259933),(1219,250093509938992619872183500836),(1221,68010268680581851062206621),(1222,17047142463),(1223,7583809553),(1226,508929300297359377),(1228,508960089106317320),(1229,382846103252607001),(1230,62128917225549),(1232,972895730502393991),(1233,118207567093831),(1235,31131979875570177766735876),(1238,1837530776884428881),(1242,6510305365),(1243,247724370536112136),(1247,34088551653395),(1250,69825498669141),(1251,38386863166017186210103340),(1252,5704458259),(1255,56631627382820),(1258,454892702778163205),(1259,1148541614467752086),(1260,175654130839355399),(1261,3726625152843020312601),(1262,218258762702873),(1263,40134926082070),(1266,1040453574143418569),(1267,69825296998447),(1270,17046446175),(1271,4132561614353581309996),(1273,486444287844851717),(1278,999917329072070806),(1279,1153061708514517214),(1281,118209782145156),(1285,56631425687559),(1287,46731995848709),(1289,110621361578704934185582662),(1291,6913040431),(1293,981902929958609095),(1294,1040449724912705683),(1299,4132561616003654074417),(1301,121510330744989),(1302,8523595835),(1308,1148550411634532553),(1310,9445881515601102094542),(1311,1013430327178879126),(1312,9408924972660719100111),(1315,385041),(1319,999917328063995912),(1320,56628540227631),(1322,1787969185918369801),(1324,999917328266616985),(1329,53332622778385),(1330,8523317303),(1331,968375087236694163),(1334,65288783381671362860032133),(1336,6510313559),(1340,69826572509281),(1342,7969822190145161560199),(1346,1842020078028251140),(1348,454917444139032612),(1350,3691421718),(1353,4161085457),(1355,29139004497942),(1356,6510207049),(1359,77077913344508114605678737),(1361,105015240130715),(1363,118761685901462),(1365,56628540252201),(1366,69827176546359),(1367,69822679785497),(1369,3431499767861364768796),(1370,8302007728900203028615),(1372,569517707998534876020811677844),(1376,70126220825214540153864254),(1377,69822679785494),(1378,53332018831433),(1379,29140413816852),(1382,3691323409),(1383,7969714099905612644361),(1384,69823015346224),(1385,62129789599785),(1387,100616455241791),(1388,72846340934460285912645768),(1389,4161183773),(1393,238717171281338376),(1395,116551923965977),(1398,2039892),(1401,8302025743848535490655),(1405,69825297096763),(1408,86321931657350),(1409,85770430242869),(1410,88859848212345678522023942),(1412,1842018980395655174),(1425,47833655091225),(1438,77380144799410671918325920),(1441,544758907139040309621623595156),(1442,544758907139040294228259405885),(1444,454893802491289620),(1445,1837521980522930254),(1446,463926291520200745),(1454,118207768879236),(1460,62128917241929),(1469,6510329933),(1476,17531416839961858464342022),(1478,508967237542551600),(1483,454892702778335252),(1491,990909029500002437),(1493,391847256133115929),(1504,64685132308770368345284759),(1507,707149264137011332),(1508,65287787225962336325009542),(1509,1450111),(1512,328789163828871193),(1514,224854221955118),(1516,70125630574459423940616337),(1519,3800484189480675614761),(1525,1035941177416278183),(1527,34156176249234388490338350),(1529,30238247649299),(1531,55528357437448),(1535,454917444944371785),(1536,18610672678221916912980718385530798089),(1537,8523726907),(1539,360328106927792153),(1546,30829748429675369062522886),(1548,222109872152620),(1554,29139809837073),(1565,53332018634781),(1569,55528894341140),(1578,47831507476487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2707819 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c40884630431 0xab409f8687067e 0x1e940f3c1e9027f 0x3d60f9801701ea) (w 0x1a34369830f017d 0x44408b80630d12 0x1d94031c149029e 0x7cc00b80f506be)) (q (w 0xfc404e826081eb 0x12e4092813904f2 0x27409f87a6813b 0x29b43a1409d8022) (w 0x5a0f4c20d0eda 0x61425c802b013a 0x1f8c08c80f50a7e 0x9e013802b84da))) (q (q (w 0x7b416d896f10fd 0x1b5c39085ca813b 0x93c11b832b142e 0x1754303860507f2) (w 0xd9c19a83050cde 0x31a07ac2991212 0x1d9c3ea802b0922 0x272063c017004e)) (q (w 0x14fc253810f0a7e 0xc1412589a6813b 0x2f4450789c906ce 0x1f7c3da83690c2e) (w 0x1f7a08cc29905be 0x14fc015801701ea 0x1bfa07ac187018e 0x185c5fb8367038e)))) (q (q (q (w 0xd3403787d90532 0x5c2bc82df0f6a 0xfc20c2c02b01ea 0x12d44c58709080e) (w 0x31c29f80f5030a 0xac08c801681eb 0xd9c1bc81488057 0xa6406e888b06a6)) (q (w 0x9c3b380170ef6 0x9c3b340dd81ea 0x4664cd877a81eb 0x7e41b382310dfd) (w 0x1aec4db80410af2 0x5340a7804101a2 0x6c4282897110fa 0x10408c87b48083))) (q (q (w 0x9c06e87670056 0xc3a013c017018e 0xd9c4ee89950496 0x6c44b887511212) (w 0x10625a81d08057 0x37401380f50056 0x9e3f18017018e 0xae2b680d11181)) (q (w 0x9b204ec4b50139 0x16c3444027804e 0x18c18780cf15c6 0xda4191889306ce) (w 0x9e01387be80b7 0x26d45628a990de5 0x2e5c27b837e80c7 0x11dc0ed82b10912))))) (q (q (q (q (w 0x1f7a001c00301ae 0x237a063c9a71472 0x35e0df80eb037a 0x28e42f485850fbd) (w 0xec01a81a70a4e 0x1ed4063821b006e 0x1cbc01385fd0ca6 0x1ccc4da817b0d92)) (q (w 0xc06b868d0d4e 0xce41a186c700c6 0x9b400b830f0dc6 0xda201dc2df0faa) (w 0xee01d82df0646 0x1f5202dc05b002d 0x5c051834d0632 0xc3a01dc03b00b6))) (q (q (w 0x1e0202dc343043e 0x70444b821d04d6 0xcd40858026818f 0xee1b3826d0076) (w 0x1b1a03fc07f03c1 0x2f2206bc33900c6 0x1d9c0468139097a 0x35c4ee80330f6a)) (q (w 0x1dec3a8830f00b6 0xa1c14b835d06fa 0x2fa02dcc3b051e 0x2f62031c01700c6) (w 0x1d9a06bc13901ce 0x16b423780d713ba 0x18c18e87b50d86 0x16c3bd875106c6)))) (q (q (q (w 0x1e9c14b87d51876 0x5c01d8287051e 0x84c0d5405b804e 0x16c1a640d78a4e) (w 0xabc1bb878e80b7 0x70443a87190c52 0x35c38386f281bb 0xc35389b502f6)) (q (w 0xc741ae8c3b00c6 0x3745ea86e70daa 0x5c14380270bfa 0x1f5425b87d90076) (w 0x9b402d803f002e 0x16e0f380168007 0x18e34680d117e5 0x283c031804b05a9))) (q (q (w 0x9c02d82df0ada 0x12da031c0170076 0xfc00b806300b6 0xdca001c0030faa) (w 0x14fc3a8837b153e 0x13bc1e180e880b7 0xa1431e83cb00b6 0xec00b82970cea)) (q (w 0x16e0018027056a 0x9c02d807f0205 0xb3c3d387d90006 0x9b40018027025a) (w 0x73c5ef87b480b7 0x374192877b0fbe 0x3c2031c2870bfa 0x15a41e0890d0b82)))))) (q (q (q (q (q (w 0x1ed40e7804080ff 0x1d4416f847100fe 0xa1431e80630fbe 0x5c14b80270cea) (w 0x27fc001805b0076 0x9c00186750a7e 0xac16f404184da 0x2740e582d50f6a)) (q (w 0xec3ef87d90096 0x10429f80270cea 0x1ed2025c0170006 0x7b404e82d50056) (w 0x12c03187df05be 0xc02080270076 0x9c001812d002e 0x572001c7bf04da))) (q (q (w 0x134445140178382 0x1f543f180030966 0x28f2015c1fd0f6a 0x2d201dc003075a) (w 0x88c0c181b7047a 0x128438780c906ca 0xf641f088470762 0x123c20a82150062)) (q (w 0x213444280cb0372 0xe0c0ba80910c7a 0xb8438e84b305c2 0xfc40ba87a70076) (w 0xac1d6867f03ae 0xae001863d0966 0x2352018c1770cdd 0x43c20284ab0862)))) (q (q (q (w 0xe541e38a4e8077 0x12e0358c008083 0xd7429580050d19 0x19b42ea8b8d05ba) (w 0xab415180ad066a 0x1e9a002c8a30a2e 0xedc3cf405b840e 0xae015805a80c7)) (q (w 0xc02dc70d0ecd 0x17cc38d407f8056 0x12cc17a800d0012 0x1d74004c0031016) (w 0x1d7c015807f0a2e 0x1caa004c02b0012 0x444032868d0daa 0x1b4c0a4814f022e))) (q (q (w 0xa5418786fa801b 0x33c3048a550d1a 0x99c28181490806 0x228c26c81550076) (w 0x2414032805d114e 0xc23e803b889a 0x1f8c00181750f6a 0xe8400640098012)) (q (w 0x228c3da407f829e 0x2600487e30a2e 0x1b4c0a48111065d 0xcd4018830e813b) (w 0x33c52a868d0df6 0x241402e8065013a 0x2600487d48063 0x53c08b80650139))))) (q (q (q (q (w 0x19fc51e409d8292 0x2d600183ad0c7a 0x2324254870f108d 0x12bc17a81390122) (w 0x123c07d83728193 0x12bc4d0854d09de 0x2d428b80c90706 0x19fc0eb817507e2)) (q (w 0xac00483ad0c7a 0x1e9a004c7d50006 0x67c253402b951a 0x5d43b380030966) (w 0xa05ac1d50006 0x67c4eb40c982ea 0xc02d800301a3 0x35e001800902ea))) (q (q (w 0xdcc40481cd0ea1 0x43c25680dd828a 0x10ac4eb80d70f6a 0xc256824d1196) (w 0x35e00181750012 0x39e3bd8a970ecd 0x35c001801f0011 0x3a60ec822e81af)) (q (w 0x43c3d3840b1021 0xc06b84b3094e 0x4c47f800481e3 0x22341da8164800b) (w 0x19fc0024013937e 0x1e9c3da87e30c7a 0x35c00189e50ece 0x3c43b3806301e2)))) (q (q (q (w 0x18e31a8002800b 0x1600180d10009 0x1ed202dc00300b6 0x279423e87d50076) (w 0x1f8c02d800301ae 0x16e11385508077 0x1ed406e843b0061 0x275c08784ad0fc6)) (q (w 0xec3b389e50006 0xc06b80050e1a 0x286a002c00302ea 0x52c13a884710a2) (w 0x1faa018c3ad095e 0xc401dc7a70e3a 0x284a068c4af0946 0x16c22580410e4e))) (q (q (w 0x38450b8bff001a 0x99c03187d90aca 0x2a642fe847d0ca6 0xc38680050ece) (w 0x1f5405a87df0f6a 0x43c01880e68083 0x35e25789fd0946 0x2d4001870d0082)) (q (w 0x5d405a80050322 0x19d40c640418006 0x104256801f025a 0x2302002c003000a) (w 0x4fa020c06f15c6 0xc00284c70022 0x1a3429580be816b 0x277c2b6828f0226))))))) (q (q (q (q (q (q (w 0x1d9c15683870082 0x143d387b5016a 0x1b0a05ac00301a2 0xa3c1ed8405063a) (w 0x277c4498041050e 0x1c3400287b50ece 0x1c3406b80b50006 0xc0ba8003016a)) (q (w 0x10608081d2800b 0x1c743a884ef0ece 0xd8c531854d0636 0xc3d387d5067e) (w 0x150c1f8853f0a2e 0x3a05ac0050a8a 0x75405a40d1820a 0x12a45f58460816b))) (q (q (w 0xc25981390342 0x145c45187e30a8a 0xf04002853f0faa 0x18042b840d7816a) (w 0xaf415f871f06d2 0x1594070862d0d12 0x137426d86350fb2 0x1fc55980df019e)) (q (w 0x1f7c2a78a990a9a 0x1f5428b800308fa 0x64403fc0050a7e 0x1f8c06b876704ce) (w 0x2d43ea85171146 0x2d606480050a7e 0xc62064ca0305d1 0x1ebc3ec40d78c6a)))) (q (q (q (w 0x10431a848f0636 0x10625983f10202 0x2b6c1a9828702a1 0x1043bd84f30e66) (w 0x1d442a68a9909de 0xfcc28b876714c6 0x142a2854307e2 0xc0ba80b50006)) (q (w 0x7042bc818e8083 0x81c3ec807f022e 0x224c4ef806f028a 0x230431a80cf01b6) (w 0x35c00180b50082 0x2d400184910082 0x106002853f0faa 0x243b381930f69))) (q (q (w 0x2602080050a7e 0x1ed203fc2e10f69 0x24448540d78082 0x1ed425980dd87fa) (w 0xfc400180090ece 0x10400285450a86 0xce414c878e8013 0x15941b183690686)) (q (w 0x70401d88590fbe 0x1ed431a87d90e3a 0x150c1f883f300fe 0x12cc02080050a8a) (w 0x5d400487670006 0x7fc06640098006 0x12a401883728083 0x123c0658149021e))))) (q (q (q (q (w 0x51428b854d09de 0x35c1c184af0012 0x142a2854307e2 0x2600181750006) (w 0x24002853f0fa9 0x14a40ad87c0800b 0x1f92004c0051146 0x26002800903ba)) (q (w 0xc63e08c3b0ef9 0x2b1a028c39f00a1 0x1eca03fc89f0c56 0x2600487ab02b6) (w 0x1e42c081b90db9 0x5ac1298b010fc2 0x22345ae87a905ea 0x99404581ad0e02))) (q (q (w 0xd9c3a9828504d2 0x1b5418d8343148e 0x1e600286f3064e 0x13bc27b8b4b09c6) (w 0x154426c85270aa2 0x1ea44c683b4819b 0x2c0406bc16b05ea 0x147446a80b90066)) (q (w 0xaa405d809716ba 0x15243a9808b035a 0x33421d844f087a 0x2c2205ccac5000a) (w 0x1403c80cb01ae 0xaa405d809716ba 0x1d4c5a5808b035a 0x113c21e84ef09e2)))) (q (q (q (w 0x2e42a7854d0876 0x143e08769158a 0x4e40b540798012 0x279c1b3409785ea) (w 0x2e637989c71832 0x18a432a839f0285 0x120c12182c30c4a 0xc8c36983691612)) (q (w 0x1cb41f4854d0172 0x27142a7843d0de6 0x77403c40b9958a 0x140ee87c080f3) (w 0x1eda03cc07902ae 0x1e603c800503ba 0x14a4018c0050061 0x17f401880b900f2))) (q (q (w 0x1dc2004c0790012 0x2400287c1130a 0xd8403f400980f2 0x1e400487ab0ede) (w 0xc60398c148013 0x1b3a039cad711d5 0x1a7c1a08219076a 0x12fc09c83bc80f3)) (q (w 0x53c180814880ff 0xd9c14a828d0d86 0xde205cc0e30726 0x43c00889750482) (w 0x2e419a87f10192 0x2e403f87668173 0x1fa43f187a705ee 0x24e42ef40b98fce)))))) (q (q (q (q (q (w 0x2ee48c8323063a 0x26b42708bd506d1 0x13c426540c98886 0x3360aa833f09ee) (w 0x138206bc1230d11 0x1e2a073c3690672 0x198c50184a10112 0x12ec20982f70c92)) (q (w 0x29e405c40f18476 0x1ed431887bf019a 0x1f9c00387df0fc6 0x296408788fc8173) (w 0xbdc07886490cc6 0x1fa425d84130f4e 0x18c43df88e3019b 0x1d9c04882c681e3))) (q (q (w 0x1c3ef80cd01e2 0x104c31887bf0fc6 0xbdc15b87a6819b 0x19f420686490ece) (w 0x104c25d80cd0ca6 0x1efc3ef87e30172 0x1f9c00385470c62 0x243454c89ee8173)) (q (w 0x18bc3ec80e30da6 0x13c43da80070fbe 0x17f431887bf09ee 0x2bc0ca8766819b) (w 0x103c2fe88d9019a 0x13dc27880ba819b 0x1f7c31887bf0177 0x14a066c0cd000e)))) (q (q (q (w 0x17f446c864905ee 0x18c43df84bb081e 0x2ec3ef4053819a 0x18c43df8053000e) (w 0x1efc05d88d880a7 0x14c05786310c92 0x103c3ef80cd0976 0x1f9c00380b90bfa)) (q (w 0x132c1a187f480a7 0x132a057c5270de6 0x5241bc854f0886 0x38c4358a0f0646) (w 0x12fc17c84948173 0x33600387de8177 0x2bb43f340f18fce 0x5b44038b5c81eb))) (q (q (w 0x1a4c3a881ad014a 0x1c3da838f0642 0x1a0a052c4bf0196 0x2ea07dc483169a) (w 0x2bc05c40bb8272 0x176c56940af8532 0x1d44191831d08a6 0x1d9c05d81ad10d6)) (q (w 0x13dc27887a7015e 0x322057c0fb1692 0x110c26583430672 0x1f8c05786828173) (w 0x53c1088896815f 0x1c5c38940c9941e 0xc8c18e80c9050e 0x85a064c1c10592))))) (q (q (q (q (w 0x14c07a847d015e 0x1f62057c0f10fce 0x216c5cb40fb8c6a 0x124c06487668207) (w 0x32627b85fd0d06 0x2ec0d688b30ea1 0x40a05dc6510f4e 0x1fa42778981014a)) (q (w 0x1e9a052c7d90176 0x25fc17c81039556 0x18bc05d87e9014a 0x3d423e82170192) (w 0x14c3f380f1015e 0x7641144053805a 0x14e02987e6814b 0x26742a889b50171))) (q (q (w 0x28625a80a0815f 0x224117802f15b1 0x1ea017c3fd001e 0xbd400e408981ee) (w 0x137c04381de803b 0x1ea043c5ad04b6 0x2e60b9816f01e6 0x2ad205dc12901ad)) (q (w 0x24d425440c98972 0x2bc3df40d79016 0x1f9c029802d0c62 0x22943ec40af8fc6) (w 0x18c43da87bf01c6 0x1d9c02987e70c5e 0xb44f6854c81e3 0x3d63f38053005b)))) (q (q (q (w 0x1efc24988bf0fb1 0x14c57387a705ee 0x19c4324862f0c62 0x3c407a84bb0b6e) (w 0x3c63b387e7015e 0x12fc0168aab0949 0x2f7c3d040f5819a 0xb4252862f0f32)) (q (w 0x3d43df80cd097e 0x211a016c07f0c62 0x2f1a03fc0f301fa 0x2ec40e81710022) (w 0x29443618181021e 0x61c5328323063a 0x1f7c15687e91606 0x12fc04882ff000e))) (q (q (w 0x1fc3bd40bb805a 0x4e445e8171130a 0x24425f87e90f4e 0x1fe01680bb05fe) (w 0x2074321820905d5 0x1c09c82f90e7a 0x1f7c32887e88177 0x2ec3d3807f000e)) (q (w 0x1f7a03fc02d00fe 0x25fc25282f90206 0x3c425f802d00fe 0x14c3f38007015e) (w 0x2954542811e800f 0x13ec08a814f00ca 0x163a016c0db152e 0x812029c1ff0832)))))))) (q (q (q (q (q (q (q (w 0x3dc068406585ea 0x29620b80a480ff 0x2be0b8842900fd 0x1ea05dc5f10b21) (w 0x11c05340cd8262 0xcc412a8099121e 0x229a053c19d032e 0xc543f3402d805a)) (q (w 0x22c2324007800e 0xbc42a6408b8366 0xb14454888481a3 0x7743f440f1855a) (w 0x3de02e83ce81eb 0x1b0c52a84050299 0xc7414680df019e 0x246443d809d090e))) (q (q (w 0x1f4c3eb8103868e 0x7743af410581ea 0x3da082c1050ed2 0xb6417e8165008a) (w 0x4c3ca8121019e 0x143d387cb055a 0x1bc2009c007089a 0x1f62022c3a904ae)) (q (w 0x1c404083950962 0x229c07f802d00b6 0x1f7c3e581ff089a 0x14013847d0026) (w 0x4e3f18007020a 0xdac4608951114d 0x1426980271332 0xf04037863d020a)))) (q (q (q (w 0x4e3f180070026 0x1c07bc0050f95 0xb4038805a8217 0x229c226839b04a2) (w 0x414013847d0216 0x1f543f180070026 0xe6c41889568027 0x4e0098766805b)) (q (w 0x32c06a8a030f4d 0x14f408783f10292 0x12b449688cb0952 0x1c608187e880b7) (w 0x1e6561811300f1 0x3562bf82f30b01 0x9a081c10b00e1 0x1822013c0070c6a))) (q (q (w 0x17141b7830f048e 0xfa437d83e5088e 0x14cc441868d0e16 0x22dc1cb805d14aa) (w 0x9c3ec87370236 0x33c06f803f0a8e 0x40c04e800701b6 0x32009c01300e2)) (q (w 0x1f8a006c87b0756 0x2b415540138026 0x21cc1a08487076a 0x192c0a34027855a) (w 0x17fc086405d8c46 0x14bc29b8045088e 0x4c3b34045851a 0x1c655787a68027))))) (q (q (q (q (w 0x2f43ce80b50f51 0x143d4409d800e 0x1c404e40ad8f3a 0xc4c03988a080e3) (w 0x53c0a48057021e 0x7743ea407383fe 0x1cc02e8436813b 0x176154887b0da6)) (q (w 0x1d4428b84710399 0x1ce256873f00e6 0xdac3a8806b0799 0x32c5a1848f0362) (w 0xa1402d839500e6 0x246443d850f0636 0xb341e084ad06e6 0x1d4202dc0130fbe))) (q (q (w 0x38c481830d00ba 0x17f402d87bf04ce 0x2743ef85470026 0x1fa202dc7cb00e2) (w 0x1ae003805d800a 0x143e340718f96 0x16c03840738fc2 0x2d607b87e880b7)) (q (w 0x1e9a05ec93d00b5 0x10206dc05307ce 0x1fa401087a711f2 0x152010c7df083a) (w 0x36c01087d51482 0x107405e87e90bd6 0xf0402d84910fbe 0x224c0a940218026)))) (q (q (q (w 0x70434e891100de 0xab41c380788083 0x23c43df40558f4e 0x1f6202dc06f0c6a) (w 0x154166805b0082 0x2c8c00380b50042 0x143eb40218042 0x26c05340418f86)) (q (w 0xeac374405587e2 0x36006802080b7 0x29541cf80e11161 0x1e636186e50d1a) (w 0x1b94346839f1161 0x306402580ab017b 0xd8c1b483450676 0x12e06780df01c6))) (q (q (w 0xc7402d80790d8d 0x33c06f80e30096 0x17f4010800d0932 0x12b4014400d8026) (w 0x3600680708053 0x3441b85fd00cd 0x2304006c0210026 0x1b1c48880bc8027)) (q (w 0x37c071806f134e 0xa3c5e8404b819e 0xa1c10d40678376 0x37c037804b134e) (w 0xc741ed404b819e 0x4c03380df0096 0xc2006c00d0042 0x4e44d83b5063a)))))) (q (q (q (q (q (w 0x8619183a315a1 0x1e82006c00d0ecd 0x1e643d1879d0b3a 0x1d342ce874a8063) (w 0x2232025c7450e8e 0x14bc5f7406787a6 0x1e64ea881711d6 0xde0a48037029d)) (q (w 0x10140d280350299 0xd0413b889a806b 0x1c2422c839c8157 0x1f143d887cf083e) (w 0x101205ec03100a6 0x15c05e834700f2 0xe4c3ef8149029e 0x1ec202bc5dd0baa))) (q (q (w 0x2f40258053011e 0x5443040318062 0x53c1a384050cae 0x1b0c05580570292) (w 0x19a025c1dd0726 0xf404a40578682 0xf614e8059029a 0xd601a852f02f5)) (q (w 0xc7416086c308aa 0xf40188919068e 0x125c34c86a70d1a 0x15c13381dd0fbe) (w 0xc602580df019e 0x300c1a380350cb5 0x1b0c353868d0baa 0xc42ea8c030d8e)))) (q (q (q (w 0x99c02580df019e 0x1f6c00287c48063 0x1c01880b4806b 0xc414686d08063) (w 0x4c1b14031801a 0x7c0fa40138682 0x10743da87d50f4e 0x1f7c00987cb0fc6)) (q (w 0x4e018800d03ba 0xc63e480050fc9 0x4e00380130169 0x8840f285171581) (w 0x34201ec3411136 0x1f8c39b852302aa 0x3a025c2670146 0xfc429d817f0766))) (q (q (w 0x23dc065827f0176 0x12c3ea850f009a 0x20043d381ff0352 0x24f43f482670ef6) (w 0x1f7c3da826d083e 0x4e00680130922 0x1c2488aaf0169 0x12c21287a68097)) (q (w 0x1f7c3da841f075e 0x20043e54057801a 0x714100840080b3 0x18d40d487d90fc6) (w 0x24f43f480590f4e 0x1f7c3da87cb04da 0x4e006801300ae 0xde4e480370621))))) (q (q (q (q (w 0x213c09d405781c6 0x1d4421d808280b3 0x280c3ea88c51122 0x1a9400f84af021e) (w 0x1c24880b5075e 0x1efa025c04b0f4e 0x1f7c05a804b00ae 0x1c00684910f6a)) (q (w 0x245c07d404b8026 0x33c19185fa80af 0x52402b88af066e 0x15e44981211756) (w 0x2fc063835d0181 0x70434e868d0d76 0x224c02b86350fb2 0x1f2c136801318aa))) (q (q (w 0x115c4bb40138096 0xa7a025c0e30086 0x1841a3887b07aa 0x17841d24057829e) (w 0x15a030c0d5160a 0x1afc36680011712 0x27642c140018726 0xac434680431416)) (q (w 0x1aac00080ed0c52 0x1b4c1c986c70d16 0x1b1c37780608003 0x15c2021c6bf0d6e) (w 0xb0437289cf106a 0x10a02bc5650daa 0x12c2b283931886 0x38c3fc805b0002)))) (q (q (q (w 0x1ed400f843e8003 0x77400687bf0faa 0xdc05180008087 0x34009804301c6) (w 0x40b480b48003 0x1d201bc0070026 0x285c02b86890ace 0x33c31a87d901c2)) (q (w 0x46c45b88f7123a 0x1fa400180a3001a 0x1c0098001016a 0x123c13987d88087) (w 0x143c47b80cb0712 0xdc3ea84c106e6 0x2d43f480030086 0x3400987b50002))) (q (q (w 0x143db4001800e 0x143b9400d8f5a 0xc3e040138efa 0x147c20d854e806f) (w 0x600087668087 0x21a409a838d0775 0x10d43ea87c9003a 0x402984b1093e)) (q (w 0xc13d822c803b 0x10d43d686350122 0x7fc02984b1093e 0x12e00082f5000e) (w 0xfc432d846715e5 0x28fc0d783c30baa 0x794087877b0b1e 0xab444d8ac30ba6))))))) (q (q (q (q (q (q (w 0x2d43d387bf0682 0x12e400388d70c6a 0x17541a540578002 0xed40f282630b1e) (w 0x861a080211136 0x1402b80310f4a 0x2442224057800e 0x2d14078405b883a)) (q (w 0x48c56d81af0a1e 0xac01d83410252 0x11f412f807f0f4e 0xae00084b9028a) (w 0xee000849f0f4d 0x230c0d78b01159d 0x1ed43ec87bf0ef6 0x43c1ca83b9130a))) (q (q (w 0xac01d8ac3007a 0x127c02d841d0972 0x1f8c00380b50002 0xae3ea87df0f96) (w 0x2e4434808510ed 0x201ec00105ea 0xec3ef405b893e 0x1c401580270f96)) (q (w 0x106400e80568057 0x7601587cb0fbe 0x17d41e08bc112c9 0x14c258804b0152) (w 0x106400082f503fe 0x12c013879c8097 0x742fe87c70ca6 0x18c3e640278056)))) (q (q (q (w 0x9e0158007004e 0x1c00280210075 0x742fe802b0832 0x8ca010c7df004e) (w 0xed440882630246 0x144c68687090e 0x1c2fe805b015a 0x9c01080730832)) (q (w 0xac2b48007003a 0x8fc3d3401d8faa 0x72010c01d0002 0x1fa2010c02110c6) (w 0x502013c0010342 0x205433a85eb1482 0x1f8c20e80270f52 0x743ea80210e2a))) (q (q (w 0x1d444b9898e8057 0x130c17a81ff0116 0x1c000803f006e 0x32c0808024806f) (w 0xdc10540258002 0x743ea80210056 0x2240b940218c6a 0x9b2015c00102de)) (q (w 0x1f7c00e84910042 0xf741c583d68043 0x1f2c20f83af065a 0x39c56d40378002) (w 0x14740408503064a 0xd454c854f0aa2 0x9c018844d03fe 0x2b4006800708fa))))) (q (q (q (q (w 0x18d4003803703ba 0x1f8a006c5790042 0x9c29187b51146 0x342bc80210f4e) (w 0x148403287a6804f 0x15e40108001004e 0x28ac38e400d801a 0xa145d380bb06d2)) (q (w 0xbac11688690fd2 0x2443d382f503fe 0x774006841f0002 0x360e185790042) (w 0x51416180190589 0x3413640198002 0x21640ee80ac804f 0x70c01384910012))) (q (q (w 0x1c2bc8021001a 0x334015400d8002 0xd22010c00108ca 0xc7c5bd898301fe) (w 0x9e1cd852314e2 0xb4435c83c50059 0xa7419a8627061e 0x1ccc56d827d0526)) (q (w 0x1d440d7877b0e3a 0x1f54261808b0042 0x1ed417a839b004e 0x43ef87a70fd2) (w 0x2ba013c42d001a 0x24426282bb10d2 0x6b4124402b85ea 0x3140a8402d8002)))) (q (q (q (w 0x146439983631082 0x10c016877b0e3a 0x1f7c50b85650a8e 0x1d42016c7e3001a) (w 0x724045877b0186 0xff43f1802d0faa 0x3ec17a80210056 0x401384c50f4e)) (q (w 0x9e3e5842d001a 0x21bc013402b890a 0x22aa01ac00d0fbe 0xff406e83df0162) (w 0x153c016867b0876 0x194c31e85470a42 0x18d400687df004e 0x1ed4262802101f6))) (q (q (w 0xac17a8007006a 0x26143bd40218002 0x843ea81c9005b 0x9c00080350f6a) (w 0x8613687cb0056 0x774013c00700ba 0x7ac0d78b428057 0x1f5400f80250ef6)) (q (w 0x2b0c1da80190636 0x11f41568341130a 0x1e9c01080010966 0x237a00cc0270056) (w 0x8a400d80eb0372 0x48c36a83fd0d1a 0xd8c018828503ca 0x241c34382d7076a)))))) (q (q (q (q (q (w 0x244248833f02b6 0x1f841568a510002 0x1c0068021000a 0x12440ee87c1015a) (w 0x640108009000a 0x3cc4234025800e 0x11ac1b2815907be 0x43bd87e3035e)) (q (w 0x1f5401080070c7a 0xd440108001097a 0x744c28001097a 0x2b0c0878491004a) (w 0x15f455640278042 0x5424483cd0c46 0x1b54160868d0036 0x1efc3da812f14ca))) (q (q (w 0x7415681f11136 0x48c1a083b50922 0x6401380211586 0x124405a87a7004a) (w 0x1dea00ac0070042 0x4010801508da 0x12cc06b4019930a 0xbd4003800d0012)) (q (w 0x8400080150272 0x6e2148b008013 0x3401e816702e2 0x400a813905ea) (w 0x25a006c0190042 0x5409c82f50036 0x10a200dc0210002 0x400a813905ea)))) (q (q (q (w 0x7ec1ad40258042 0x9e533817d05d2 0x29411281b50f9d 0xc620b80e88057) (w 0x2a244bb82c100a1 0x79401887cf0aca 0x9c00780110056 0x21ec1b18285004a)) (q (w 0x4e417a801b02be 0x1244412801d002a 0x12e41a384b30f72 0x3400c80090002) (w 0x6e0038021000a 0x1403d8163004d 0x5409c82f5000e 0x5e2012c0210002))) (q (q (w 0x6c3e981891346 0xbd400684b9004a 0x7400080150272 0x8424880190012) (w 0x6bc01e400d805a 0x11b400480410972 0x842488001000e 0x9640094009802a)) (q (w 0x1c248800d0012 0x400a813905ea 0x4fc05640098042 0x1c00280f4801b) (w 0xa1c45a40138faa 0x2421387310012 0x2b0c45981e8802b 0x1c004863d0002))))) (q (q (q (q (w 0x4cc0078011001a 0x8340b78a7d021e 0x1c24880090c7a 0x4c0d781870972) (w 0x29c049400d8002 0x2a9c01480230812 0x18d428789410092 0x12e40b68009003e)) (q (w 0xfc2008c001035e 0x6bc25c845f03a6 0x21c19940198002 0x1c31e80010cf2) (w 0x3c2b18a1d0012 0x1f40ac84590a22 0x5b451f80050142 0x4400381af0972))) (q (q (w 0x4c00680010272 0x6409283c28023 0xd1c54987511572 0x12e409c8a3f0012) (w 0x6618d8001035e 0x2ae409283c300a9 0x28fc489875103de 0x40d784b90272)) (q (w 0x4c00680110032 0x1d42006c06b0012 0x1dc00487a7159a 0x12e431e820d02e6) (w 0x240078137035e 0x407980fd000e 0xbb2008c013001a 0x19e402782a71546)))) (q (q (q (w 0x68c05980470336 0x2a4c3a881ef0136 0x14004863d068e 0xfc428881af000e) (w 0x32425c8137147e 0x4424681610002 0x6bc25c80150636 0x3c00980330196)) (q (w 0x400680f301fa 0xb40038491016a 0x366128008800b 0x1c24880050169) (w 0x1439a87ca800b 0x3ba008c7a7055a 0x18ac15883750512 0x70443a87190592))) (q (q (w 0x4e0048001028a 0x52a00ac0050f95 0x3ea00cc38b04ba 0x1b8c17d401b8ad2) (w 0x9ac01c86c30f26 0x225c10e8323063a 0xa5c4898a9300da 0x5401f8011059a)) (q (w 0x7600481c1000e 0x5b4098801905c5 0x40416684c5011a 0x3d43ea4019835a) (w 0x1f7c10185968043 0xfc43f683950bde 0x135c23c89830132 0x344084819d0332))))))))) (q (q (q (q (q (w 0x29c42918a9909de 0x840d681010566 0x643da80130636 0x1f6400e8751007e) (w 0x1dec00087d50036 0x4e0088007002a 0x1f8c59e82d1085d 0xa5c2878001035e)) (q (w 0x70407d401b8012 0x1d4400d87b500da 0x189c298401b8012 0x223c5a683230c42) (w 0x1fa431a87d90506 0x7343da82d10a2e 0x6c23880190882 0x250428784c306d6))) (q (q (w 0x2400887e30026 0x4e000877b002a 0x1600285fd0491 0x1400c8b690f69) (w 0x5400880010faa 0x21a405b829a800b 0x407d804d0382 0x6e3bd80110012)) (q (w 0x2400d89550f69 0x1dec000894106d6 0xacc08483908037 0x18d43ec82830636) (w 0x130c00d87510032 0x140d789410a1e 0x43bd81010026 0xfc2002c0090022)))) (q (q (q (w 0x19d40fb83bf08b6 0x18a415789868023 0x70400b887507c6 0xc9439980fb050e) (w 0x14004803f0a32 0x4e3ea8007002a 0x1a3c43a838100bd 0x1b8c07280d3055e)) (q (w 0xfa446a83271086 0x21241a980ff050e 0xfc28c83250e66 0x543ea80050012) (w 0x1fa2009c013000e 0x6cc2388011130a 0x130c002800d0ea2 0x63f180010026))) (q (q (w 0x400288030011 0x1c00a803f0f7e 0x20fa002c1750003 0x41a640078002) (w 0x3600082ca8013 0x27a008c001024d 0x41a740138002 0x5e0008236802b)) (q (w 0xb7a00cc0010239 0x407c401b8002 0x860008106803b 0x4aa011c00105dd) (w 0x409e40258002 0x192c26c86588003 0x3e010800e804f 0x301c1fc852f13dd))))) (q (q (q (q (w 0xdd44f98afb0846 0x36400c801707f6 0x213c4608919022e 0x660378bf7029a) (w 0x91451689e7002d 0xd1c0348058802f 0x1bc41d289768043 0x15cc4ed868f041e)) (q (w 0xddc370856501c2 0x1ca446a8c030bce 0x277401085370a5e 0x283c480887b1392) (w 0x740074029909e 0x760518014801f 0x1f62010ca2d0041 0xedc00d402b8012))) (q (q (w 0x27400f87be805b 0x78c1ca8704803f 0xbc005892f14ce 0x12d43d380230002) (w 0x82005c09d1796 0x7c00580218052 0x289c169800c8017 0x5c013800f0316)) (q (w 0x260401280130ef6 0x8c00080050f7e 0x21ec1a387a70f6a 0x2401589190636) (w 0xac00d802d0016 0x1ed401080188003 0xb4005802b0036 0x1f2c000802b0036)))) (q (q (q (w 0xfc00a40018fc6 0x28c000400b8002 0x1c00580050f7a 0x1e01687a68003) (w 0x1142005c3710049 0x352006c1ff083e 0x159450b86f71806 0x5a007c0010bae)) (q (w 0x2c1e48149008a 0x43c43d89191392 0x3417587b51302 0x1efc00787df03fe) (w 0x401180050fb2 0x240400482cd0036 0x600e80070002 0x400280030fd1))) (w 0x22 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h16 h28 h32 h33 h44 h52 h58 h59 h62 h64 h79 h122 h126 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u81 := (R (R Z4014 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2707819 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z972,(R u37 Z1912 37),Z2875⟩,⟨Z179,(R u85 Z1168 85),Z2126,Z3317⟩,⟨Z498,(R Z1442 u96 96),(R Z2353 u62 62),Z3690⟩,⟨(R (R Z665 u69 69) u79 79),(R Z1737 u33 33),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4018⟩⟩,⟨⟨(R u65 Z64 65),Z1020,(R u37 Z1962 37),(R u57 Z2923 57)⟩,⟨Z300,Z1215,Z2214,Z3413⟩,⟨Z522,Z1506,Z2388,Z3814⟩,⟨(R u15 Z737 15),Z1782,Z2678,Z4057⟩⟩,⟨⟨(R u1 Z102 1),Z1076,Z2018,(R u122 Z3090 122)⟩,⟨(R u1 Z420 1),Z1305,Z2260,Z3519⟩,⟨(R Z560 u79 79),(R u32 Z1560 32),Z2416,Z3901⟩,⟨Z898,Z1818,Z2697,Z4123⟩⟩,⟨⟨Z152,(R u85 Z1112 85),Z2048,Z3246⟩,⟨Z474,Z1375,(R u37 Z2287 37),Z3633⟩,⟨Z605,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2486,Z3932⟩,⟨(R Z932 u81 81),Z1870,Z2823,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z985 u81 81),(R u101 Z1932 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z183,Z1188,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨Z503,(R u21 Z1455 21),Z2359,Z3742⟩,⟨Z677,Z1752,Z2630,(R (R Z4032 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z68 65),Z1038,(R u37 Z1972 37),(R u57 Z2927 57)⟩,⟨Z363,Z1227,(R (R Z2220 u105 105) u123 123),Z3449⟩,⟨(R u15 Z529 15),Z1517,(R u15 Z2392 15),Z3821⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R Z1791 u33 33),Z2682,Z4064⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1080 21),Z2025,(R Z3103 u123 123)⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2267,Z3525⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u15 Z1565 15),Z2437,Z3909⟩,⟨(R Z904 u17 17),Z1831,(R (R Z2777 u53 53) u62 62),Z4129⟩⟩,⟨⟨Z158,(R u21 Z1133 21),Z2052,(R (R Z3259 u123 123) u125 125)⟩,⟨Z478,(R (R Z1390 u89 89) u123 123),(R u101 Z2311 101),Z3642⟩,⟨Z611,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2541,Z3939⟩,⟨Z943,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2830 u53 53),(R (R Z4167 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨Z35,Z992,(R u101 Z1938 101),Z2894⟩,⟨Z187,Z1194,Z2170,Z3328⟩,⟨(R u15 Z513 15),(R Z1470 u157 157),Z2370,Z3749⟩,⟨(R (R Z693 u16 16) u142 142),(R Z1761 u97 97),(R Z2643 u113 113),Z4042⟩⟩,⟨⟨Z87,(R u21 Z1044 21),(R u101 Z1988 101),(R u122 (R u121 Z2975 121) 122)⟩,⟨Z400,(R u57 Z1245 57),Z2252,Z3495⟩,⟨Z541,(R (R Z1548 u96 96) u126 126),Z2399,Z3854⟩,⟨Z818,Z1800,Z2687,Z4106⟩⟩,⟨⟨(R u65 Z128 65),(R Z1102 u150 150),Z2030,(R (R Z3129 u53 53) u62 62)⟩,⟨Z463,Z1355,Z2272,Z3598⟩,⟨Z592,(R u15 Z1572 15),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R (R Z3916 u62 62) u126 126)⟩,⟨Z921,(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2801 u117 117) u126 126),Z4134⟩⟩,⟨⟨Z162,(R u21 Z1143 21),Z2057,Z3295⟩,⟨Z484,Z1423,Z2330,Z3651⟩,⟨Z615,Z1726,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3950⟩,⟨Z954,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2849,Z954⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z1013 u28 28) u52 52) u148 148),Z1958,Z2908⟩,⟨Z287,(R u32 Z1200 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3378⟩,⟨(R u15 Z518 15),(R (R Z1496 u89 89) u125 125),Z2383,Z3774⟩,⟨Z720,Z1771,Z2674,Z4053⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1060 85),(R u101 Z1998 101),(R u122 (R u121 Z2982 121) 122)⟩,⟨Z404,Z1288,Z2256,Z3501⟩,⟨Z548,(R u32 (R u15 Z1556 15) 32),Z2409,Z3872⟩,⟨Z883,Z1811,Z2691,Z4115⟩⟩,⟨⟨Z146,(R u85 Z1108 85),Z2042,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z470,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u37 Z2278 37),Z3603⟩,⟨Z597,(R (R Z1600 u79 79) u96 96),Z2482,Z3923⟩,⟨Z925,Z1866,Z2812,(R (R Z4146 u62 62) u126 126)⟩⟩,⟨⟨Z173,(R u85 Z1157 85),(R u57 Z2076 57),(R (R Z3312 u96 96) u126 126)⟩,⟨Z491,Z1430,Z2342,Z3666⟩,⟨(R u15 Z621 15),Z1730,Z2594,Z3957⟩,⟨(R Z962 u17 17),(R u37 Z1908 37),(R Z2856 u117 117),(R Z962 u17 17)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z980,(R u37 Z1913 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z180,(R u85 Z1170 85),Z2135,Z3318⟩,⟨Z499,(R Z1443 u96 96),(R Z2354 u62 62),Z3691⟩,⟨(R (R Z668 u69 69) u79 79),Z1749,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4022⟩⟩,⟨⟨(R u65 Z65 65),Z1033,(R u37 Z1969 37),(R u57 Z2924 57)⟩,⟨(R u15 Z308 15),Z1220,(R (R Z2217 u105 105) u123 123),Z3415⟩,⟨(R u15 Z524 15),(R u32 Z1511 32),(R u15 Z2389 15),Z3816⟩,⟨(R u15 Z743 15),Z1785,Z2679,Z4058⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1077 21),Z2019,(R u122 Z3091 122)⟩,⟨(R Z429 u137 137),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2262,Z3521⟩,⟨(R Z564 u79 79),(R u32 (R u15 Z1561 15) 32),Z2420,Z3902⟩,⟨Z899,Z1819,Z2753,Z4124⟩⟩,⟨⟨Z155,Z1129,Z2049,Z3247⟩,⟨Z475,Z1384,(R u37 Z2290 37),Z3635⟩,⟨Z606,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2487,Z3933⟩,⟨(R Z934 u81 81),(R u37 Z1873 37),Z2824,(R (R Z4163 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z988 u81 81),(R u101 Z1933 101),Z2891⟩,⟨Z184,(R u32 Z1190 32),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨Z509,(R u21 Z1456 21),Z2362,Z3745⟩,⟨Z678,Z1753,Z2639,Z4034⟩⟩,⟨⟨(R u65 Z69 65),Z1039,(R u101 Z1985 101),(R u57 Z2928 57)⟩,⟨(R (R Z374 u16 16) u136 136),(R Z1232 u96 96),(R (R Z2222 u105 105) u123 123),Z3488⟩,⟨(R u15 Z530 15),(R Z1525 u62 62),Z2394,Z3823⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1796,Z2683,Z4103⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1081 21),Z2027,(R u57 Z3117 57)⟩,⟨Z459,(R Z1335 u89 89),Z2268,Z3545⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1566,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3910⟩,⟨(R Z906 u17 17),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z2778 u53 53) u62 62),(R (R Z4131 u62 62) u126 126)⟩⟩,⟨⟨Z159,(R u21 Z1140 21),Z2054,(R (R Z3260 u123 123) u125 125)⟩,⟨Z479,(R (R Z1391 u89 89) u123 123),(R u101 Z2317 101),Z3644⟩,⟨Z612,Z1712,Z2551,Z3943⟩,⟨Z944,(R u101 Z1889 101),Z2837,Z944⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z995,(R u101 Z1939 101),Z2903⟩,⟨Z190,(R u32 Z1196 32),Z2188,Z3351⟩,⟨Z515,(R u85 Z1475 85),Z2373,Z3756⟩,⟨Z700,(R Z1763 u97 97),(R (R Z2644 u113 113) u123 123),Z4043⟩⟩,⟨⟨Z88,(R u21 Z1046 21),(R u101 Z1995 101),(R u122 (R u121 Z2976 121) 122)⟩,⟨Z401,(R u57 Z1248 57),Z2253,Z3496⟩,⟨Z542,(R (R Z1550 u96 96) u126 126),(R u15 Z2400 15),Z3866⟩,⟨Z821,Z1801,Z2688,Z4110⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1103 85),Z2031,Z3211⟩,⟨Z465,Z1358,Z2274,Z3599⟩,⟨Z593,(R u15 Z1573 15),Z2463,Z3917⟩,⟨Z922,Z1853,(R (R Z2804 u117 117) u126 126),Z4137⟩⟩,⟨⟨Z163,(R u21 Z1144 21),(R u57 Z2067 57),Z3296⟩,⟨Z486,Z1424,Z2333,Z3661⟩,⟨Z616,Z1727,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3951⟩,⟨Z956,Z1905,Z2850,Z956⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1959 37),Z2909⟩,⟨Z288,Z1201,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3385⟩,⟨(R u15 Z519 15),Z1500,Z2385,Z3810⟩,⟨Z721,Z1773,Z2675,Z4054⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1062 85),Z2011,(R (R u122 Z2998 122) u126 126)⟩,⟨Z405,Z1293,Z2257,Z3505⟩,⟨Z554,(R u32 Z1557 32),Z2411,Z3895⟩,⟨Z894,(R Z1813 u97 97),Z2692,Z4116⟩⟩,⟨⟨Z149,(R u85 Z1109 85),Z2044,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z471,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u37 Z2281 37),Z3604⟩,⟨Z602,(R (R Z1603 u79 79) u96 96),Z2483,Z3924⟩,⟨Z926,Z1867,Z2813,Z4147⟩⟩,⟨⟨Z175,(R u85 Z1159 85),(R u57 Z2080 57),(R (R Z3313 u96 96) u126 126)⟩,⟨Z492,Z1434,Z2344,Z3668⟩,⟨(R Z643 u5 5),Z1732,Z2610,(R (R Z3959 u62 62) u126 126)⟩,⟨Z967,(R u37 Z1909 37),(R Z2858 u117 117),Z967⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z982,(R u37 Z1914 37),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z181,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319⟩,⟨Z500,(R u21 Z1449 21),(R Z2355 u62 62),Z3694⟩,⟨(R (R Z670 u69 69) u79 79),Z1750,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4025⟩⟩,⟨⟨(R u65 Z66 65),Z1036,(R u37 Z1970 37),(R u57 Z2925 57)⟩,⟨(R Z323 u5 5),Z1221,(R Z2218 u105 105),Z3417⟩,⟨(R u15 Z525 15),(R u32 Z1512 32),Z2390,Z3817⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R Z1787 u33 33),Z2680,Z4061⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1078 21),Z2022,(R u122 Z3092 122)⟩,⟨(R u65 Z434 65),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2264,Z3522⟩,⟨Z565,(R u32 Z1562 32),Z2425,Z3906⟩,⟨Z901,Z1822,Z2765,Z4125⟩⟩,⟨⟨Z156,(R u21 Z1130 21),Z2050,Z3257⟩,⟨Z476,(R Z1388 u89 89),(R Z2299 u173 173),Z3639⟩,⟨Z607,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),(R u57 Z2490 57),Z3936⟩,⟨Z936,(R u37 Z1875 37),Z2826,Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z989,(R u101 Z1934 101),Z2892⟩,⟨Z185,(R u32 Z1191 32),Z2161,Z3325⟩,⟨Z510,(R u21 Z1458 21),Z2366,Z3746⟩,⟨Z681,Z1754,(R (R Z2641 u113 113) u123 123),Z4038⟩⟩,⟨⟨(R u65 Z70 65),Z1040,(R u101 Z1986 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R (R Z377 u16 16) u136 136),(R u57 Z1239 57),Z2250,Z3489⟩,⟨(R u15 Z531 15),Z1532,(R u15 Z2395 15),Z3824⟩,⟨Z814,Z1797,Z2685,Z4104⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1083 21),Z2028,(R u57 Z3118 57)⟩,⟨Z460,Z1341,Z2269,Z3546⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u15 Z1570 15),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3911⟩,⟨(R Z908 u17 17),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2791,Z4132⟩⟩,⟨⟨Z160,(R u21 Z1141 21),Z2055,(R Z3261 u125 125)⟩,⟨Z480,(R (R Z1393 u89 89) u123 123),(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨Z613,Z1723,Z2560,Z3945⟩,⟨Z945,(R u101 Z1891 101),Z2838,Z945⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1001,(R u101 Z1940 101),Z2906⟩,⟨(R Z272 u5 5),(R u32 Z1197 32),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3352⟩,⟨Z516,(R u85 Z1481 85),(R Z2379 u126 126),Z3765⟩,⟨Z718,Z1765,(R Z2645 u123 123),Z4046⟩⟩,⟨⟨(R u1 Z89 1),(R u21 Z1050 21),(R u101 Z1996 101),(R u122 (R u121 Z2980 121) 122)⟩,⟨Z402,(R u57 Z1251 57),Z2254,Z3498⟩,⟨Z546,Z1553,(R u15 Z2401 15),Z3868⟩,⟨(R (R Z824 u79 79) u96 96),Z1808,Z2689,(R (R Z4112 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1104 85),Z2034,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z466,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2275,Z3601⟩,⟨Z594,Z1592,Z2469,Z3918⟩,⟨Z923,Z1854,Z2806,(R (R Z4139 u62 62) u126 126)⟩⟩,⟨⟨Z164,(R Z1154 u151 151),(R u57 Z2070 57),Z3298⟩,⟨Z488,Z1428,Z2336,Z3663⟩,⟨Z617,Z1728,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3952⟩,⟨(R Z957 u17 17),(R u37 Z1906 37),Z2851,(R Z957 u17 17)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1960 37),Z2910⟩,⟨Z291,(R u32 Z1202 32),Z2201,Z3388⟩,⟨Z520,(R u32 Z1501 32),(R u15 Z2386 15),Z3811⟩,⟨Z723,Z1774,Z2676,Z4055⟩⟩,⟨⟨(R u1 Z99 1),(R u85 Z1066 85),Z2016,Z3052⟩,⟨Z406,Z1294,Z2258,Z3506⟩,⟨Z558,(R u32 Z1558 32),Z2413,Z3896⟩,⟨Z896,(R Z1814 u97 97),Z2693,Z4121⟩⟩,⟨⟨Z150,(R u85 Z1110 85),Z2045,(R (R Z3237 u59 59) u191 191)⟩,⟨Z472,Z1372,(R u37 Z2284 37),Z3613⟩,⟨Z603,(R u32 Z1608 32),Z2484,Z3928⟩,⟨Z929,Z1868,Z2814,Z4150⟩⟩,⟨⟨Z176,(R u85 Z1166 85),Z2117,(R (R Z3314 u96 96) u126 126)⟩,⟨Z496,Z1436,Z2347,Z3670⟩,⟨Z650,(R Z1734 u33 33),Z2613,Z3960⟩,⟨Z970,(R u37 Z1910 37),Z2859,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z983 u81 81),(R Z1931 u166 166),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z182,(R u32 Z1187 32),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨Z502,(R u21 Z1452 21),Z2356,Z3696⟩,⟨Z671,Z1751,Z2626,Z4026⟩⟩,⟨⟨(R u65 Z67 65),Z1037,(R u37 Z1971 37),(R u57 Z2926 57)⟩,⟨(R (R Z352 u69 69) u79 79),Z1224,(R (R Z2219 u105 105) u123 123),Z3447⟩,⟨Z528,(R u32 Z1514 32),(R u15 Z2391 15),Z3820⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R Z1788 u33 33),Z2681,(R (R Z4063 u62 62) u126 126)⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1079 21),Z2023,(R u122 Z3093 122)⟩,⟨(R u65 Z443 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2266,Z3524⟩,⟨Z567,(R u32 (R u15 Z1563 15) 32),Z2435,Z3908⟩,⟨Z903,Z1825,Z2766,Z4126⟩⟩,⟨⟨Z157,(R u21 Z1131 21),Z2051,(R (R Z3258 u123 123) u125 125)⟩,⟨Z477,(R (R Z1389 u89 89) u123 123),(R u101 Z2304 101),Z3641⟩,⟨Z609,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R (R Z2511 u17 17) u33 33) u53 53),(R (R Z3938 u62 62) u126 126)⟩,⟨Z941,(R u37 Z1879 37),(R Z2829 u53 53),(R (R Z4165 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z990,(R u101 Z1936 101),Z2893⟩,⟨Z186,(R u32 Z1193 32),(R Z2165 u105 105),Z3327⟩,⟨Z512,(R u21 Z1462 21),Z2368,Z3747⟩,⟨Z689,Z1756,(R (R Z2642 u113 113) u123 123),Z4041⟩⟩,⟨⟨(R u65 Z71 65),Z1041,(R u101 Z1987 101),(R u122 (R u121 Z2974 121) 122)⟩,⟨(R (R Z378 u16 16) u136 136),(R u57 Z1242 57),Z2251,Z3491⟩,⟨Z532,Z1543,(R u15 Z2398 15),Z3825⟩,⟨Z816,Z1799,Z2686,Z4105⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1085 21),Z2029,(R u57 Z3124 57)⟩,⟨Z462,Z1353,Z2270,Z3560⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z1571,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3914⟩,⟨Z920,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2792,Z4133⟩⟩,⟨⟨Z161,(R u21 Z1142 21),Z2056,(R (R Z3263 u123 123) u125 125)⟩,⟨Z481,Z1422,Z2329,Z3649⟩,⟨Z614,Z1724,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3949⟩,⟨Z946,(R u101 Z1895 101),Z2840,Z946⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z1011 u28 28) u52 52) u148 148),Z1957,Z2907⟩,⟨Z284,(R u32 Z1199 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3359⟩,⟨(R u15 Z517 15),(R u85 Z1487 85),Z2382,Z3773⟩,⟨Z719,Z1770,(R (R Z2646 u113 113) u123 123),(R (R Z4048 u62 62) u126 126)⟩⟩,⟨⟨(R u1 Z90 1),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z1997 101),(R u122 (R u121 Z2981 121) 122)⟩,⟨Z403,(R Z1256 u17 17),Z2255,Z3500⟩,⟨Z547,(R u32 Z1554 32),(R u15 Z2402 15),Z3871⟩,⟨(R (R Z827 u79 79) u96 96),Z1809,Z2690,Z4113⟩⟩,⟨⟨Z141,(R u85 Z1106 85),Z2035,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z469,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2276,Z3602⟩,⟨Z596,Z1597,Z2471,Z3922⟩,⟨Z924,Z1865,Z2811,Z4140⟩⟩,⟨⟨Z172,(R u85 Z1156 85),(R u57 Z2074 57),Z3307⟩,⟨Z489,Z1429,Z2340,Z3665⟩,⟨Z618,Z1729,(R Z2590 u113 113),Z3954⟩,⟨(R Z959 u17 17),(R u37 Z1907 37),(R Z2855 u117 117),(R Z959 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1018,(R u37 Z1961 37),Z2911⟩,⟨(R Z297 u69 69),Z1205,Z2205,Z3412⟩,⟨Z521,(R u32 Z1503 32),Z2387,Z3813⟩,⟨(R u15 Z736 15),Z1775,Z2677,Z4056⟩⟩,⟨⟨(R u1 Z101 1),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2017,(R u122 Z3089 122)⟩,⟨(R u1 Z408 1),Z1296,Z2259,Z3517⟩,⟨(R Z559 u79 79),(R u32 (R u15 Z1559 15) 32),Z2414,Z3900⟩,⟨Z897,(R Z1817 u97 97),Z2695,(R (R Z4122 u62 62) u126 126)⟩⟩,⟨⟨Z151,(R u85 Z1111 85),Z2046,Z3245⟩,⟨Z473,Z1373,(R u37 Z2285 37),Z3632⟩,⟨Z604,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2485,Z3931⟩,⟨(R Z930 u81 81),Z1869,Z2815,(R (R Z4152 u62 62) u126 126)⟩⟩,⟨⟨Z178,(R u85 Z1167 85),Z2122,(R (R Z3316 u96 96) u126 126)⟩,⟨Z497,Z1440,(R Z2352 u62 62),Z3689⟩,⟨Z651,(R Z1735 u33 33),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4017⟩,⟨Z971,(R u37 Z1911 37),Z2869,Z971⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
