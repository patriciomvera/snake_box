import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2752866 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 10469859356) (lf 155653) (lf 155653)) (lf 16040452239) (lf 132506252353737) (lf 811091)) (node (node (lf 13490069641) (lf 138549740404776) (lf 13490069641) (lf 13490069641)) (lf 1482921) (lf 53332555817045) (lf 141304358969585)) (node (node (lf 14429642899) (lf 14227955796) (lf 14429642899) (lf 14429642899)) (lf 55531042054213) (lf 141302345474257) (lf 3359031)) (node (lf 125906229502117) (lf 1925327) (lf 1925347) (lf 3342701))) (node (node (node (lf 2483200005) (lf 15301640222) (lf 2483200005) (lf 2483200005)) (lf 132503030800529) (lf 14698602707) (lf 8389615675)) (node (node (lf 936828446616682632) (lf 139650057355316) (lf 936828446616682632) (lf 936828446616682632)) (lf 4094074925) (lf 123709890928845) (lf 3260675)) (node (node (lf 119859250954395) (lf 15436873824) (lf 119859250954395) (lf 119859250954395)) (lf 7822338331541218279556) (lf 1603340847750594596) (lf 3178821)) (node (lf 1384489) (lf 13758931085) (lf 139104396091565) (lf 3449251))) (node (node (node (lf 2617319431) (lf 13423108168) (lf 2617319431) (lf 2617319431)) (lf 1482805) (lf 120960574963860) (lf 141304224768221)) (node (node (lf 29139004465171) (lf 13423370312) (lf 29139004465171) (lf 29139004465171)) (lf 4228341815) (lf 53332690001999) (lf 3211543)) (node (node (lf 4228112407) (lf 16108011632) (lf 4228112407) (lf 4228112407)) (lf 118211393151111) (lf 1071984270166999206) (lf 3359055)) (node (lf 1433763) (lf 14966989007) (lf 140203907735783) (lf 3506559))) (node (node (node (lf 40134925950983) (lf 17046683683) (lf 40134925950983) (lf 40134925950983)) (lf 34638307581975) (lf 122060220711062) (lf 14093884496544365527102)) (node (node (lf 14295670933) (lf 2031811) (lf 14295670933) (lf 14295670933)) (lf 105015844192430) (lf 140202833862863) (lf 3408169)) (node (node (lf 811043) (lf 17047683198) (lf 811043) (lf 811043)) (lf 114912455614661) (lf 136904835899593) (lf 3211615)) (node (lf 15906218149) (lf 62128917192781) (lf 1657386792661942320) (lf 16644177936)))) (node (node (node (node (lf 1335429) (lf 139648446742556) (lf 1335429) (lf 1335429)) (lf 62125695688745) (lf 8855446076609906966728) (lf 2056419)) (node (node (lf 112709673787525) (lf 13087703092) (lf 112709673787525) (lf 112709673787525)) (lf 8254890043) (lf 68725987057749) (lf 141304224751841)) (node (node (lf 118209782145171) (lf 138552693194836) (lf 118209782145171) (lf 118209782145171)) (lf 97926681079912863791333380) (lf 1153045214564942032) (lf 3506487)) (node (lf 8412490009117514285188) (lf 5436448837) (lf 62129722662989) (lf 3342703))) (node (node (node (lf 10000343173) (lf 16107044894) (lf 10000343173) (lf 10000343173)) (lf 1080961228892078224) (lf 1744981) (lf 17114833147)) (node (node (lf 936845489248239752) (lf 116560447045686) (lf 936845489248239752) (lf 936845489248239752)) (lf 8389107741) (lf 123709890863261) (lf 3350935)) (node (node (lf 1946378261) (lf 16644833376) (lf 1946378261) (lf 1946378261)) (lf 1630279) (lf 130307766132933) (lf 3375433)) (node (lf 1333091880732508196) (lf 8707854109071898083468) (lf 130307497500845) (lf 3375485))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 1387141674136125476) (lf 1761367) (lf 141304224653501)) (node (node (lf 46732801122309) (lf 14362894422) (lf 46732801122309) (lf 46732801122309)) (lf 4228309023) (lf 69825498701855) (lf 3178785)) (node (node (lf 6509813789) (lf 16107044971) (lf 6509813789) (lf 6509813789)) (lf 8486430125394151096454) (lf 132506789404901) (lf 3473749)) (node (lf 1417261) (lf 16040714439) (lf 140203907735727) (lf 10939924496))) (node (node (node (lf 9740205138888510980100) (lf 11274838056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1396149973036613654) (lf 6241869907) (lf 141304358887647)) (node (node (lf 7822230220957683957892) (lf 17047249022) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 565315) (lf 1144037465621479638) (lf 3522857)) (node (lf 1859747) (lf 114912455598217) (lf 132506789159081) (lf 3408225)) (node (lf 3288719399) (lf 62127843385361) (lf 141303419363537) (lf 10940022812)))) (node (node (node (node (lf 1597575) (lf 12080021534) (lf 1597575) (lf 1597575)) (lf 7583703085) (lf 5839167571) (lf 1859763)) (node (node (lf 112711552966797) (lf 123157382692916) (lf 112711552966797) (lf 112711552966797)) (lf 12819325107) (lf 105180088500219139439820828) (lf 1157564759124345056)) (node (node (lf 1237129) (lf 15436791894) (lf 1237129) (lf 1237129)) (lf 125908377215173) (lf 13060772240729089523746) (lf 3522875)) (node (lf 30239321546759) (lf 7315497029) (lf 68726792429645) (lf 3457393))) (node (node (node (lf 11074117765) (lf 11274616867) (lf 11074117765) (lf 11074117765)) (lf 3557187603) (lf 1531274456545771540) (lf 17114816699)) (node (node (lf 10403094675) (lf 15436529718) (lf 10403094675) (lf 10403094675)) (lf 139100906021045) (lf 139103053717661) (lf 3514795)) (node (node (lf 121506572181645) (lf 15301697636) (lf 121506572181645) (lf 121506572181645)) (lf 12027664488512300269574) (lf 1062975421309026468) (lf 3490121)) (node (lf 11879653543) (lf 7449747535) (lf 9298226494919463764140) (lf 3473789))) (node (node (node (lf 13355786375) (lf 1335403) (lf 13355786375) (lf 13355786375)) (lf 1387141674136010772) (lf 1540278906820018198) (lf 1153060609606779068)) (node (node (lf 12147925139) (lf 15302418532) (lf 12147925139) (lf 12147925139)) (lf 8523341855) (lf 52232641437727) (lf 3326241)) (node (node (lf 237585) (lf 16912449643) (lf 237585) (lf 237585)) (lf 40136939708425) (lf 136905372803303) (lf 3408215)) (node (lf 7315234853) (lf 16040714383) (lf 8855513644349823500462) (lf 9664225296))) (node (node (node (lf 11342520455) (lf 117659019165736) (lf 11342520455) (lf 11342520455)) (lf 12819292311) (lf 14832853147) (lf 1153061709118554334)) (node (node (lf 47832446984211) (lf 131954818023496) (lf 47832446984211) (lf 47832446984211)) (lf 1614019) (lf 1843297) (lf 3326251)) (node (lf 55528894308389) (lf 1044949476249747592) (lf 9150666052579047833768) (lf 3342691)) (node (lf 11879702695) (lf 132506252353743) (lf 9445818464107210014928) (lf 10469531676)))) (node (node (node (node (lf 1089541) (lf 13422362654) (lf 1089541) (lf 1089541)) (lf 7583703057) (lf 5839151123) (lf 17181909224)) (node (node (lf 113809185431687) (lf 15772057652) (lf 113809185431687) (lf 113809185431687)) (lf 16845856923) (lf 123709890977949) (lf 3187075)) (node (node (lf 10404368998033204142098) (lf 16644751446) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 117111747289221) (lf 59930162520133) (lf 3440961)) (node (lf 127005338427527) (lf 15906513101) (lf 139104396091621) (lf 3359091))) (node (node (node (lf 13221798021) (lf 12214255651) (lf 13221798021) (lf 13221798021)) (lf 12148170899) (lf 121510330785989) (lf 1711436586065690716)) (node (node (lf 12013756563) (lf 16644489270) (lf 12013756563) (lf 12013756563)) (lf 139100905906333) (lf 9298154428528259072156) (lf 3211529)) (node (node (lf 990895282651873420) (lf 138553766936676) (lf 990895282651873420) (lf 990895282651873420)) (lf 127008023060679) (lf 128108608413863) (lf 3244363)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 62129856700463) (lf 3383707))) (node (node (node (lf 13355901063) (lf 2031651) (lf 13355901063) (lf 13355901063)) (lf 846776247694688404) (lf 122609976533143) (lf 1720444884832075870)) (node (node (lf 10537312389) (lf 1597547) (lf 10537312389) (lf 10537312389)) (lf 69823216672815) (lf 123710025195735) (lf 3211559)) (node (node (lf 1297089471254331408) (lf 16644964464) (lf 1297089471254331408) (lf 1297089471254331408)) (lf 12101424440460528091144) (lf 136904835915945) (lf 3539287)) (node (lf 11879686285) (lf 62127843434569) (lf 62129856946225) (lf 123154966773776))) (node (node (node (lf 110510650499205) (lf 11275165736) (lf 110510650499205) (lf 110510650499205)) (lf 1499317) (lf 14698569883) (lf 1148555359906676926)) (node (node (lf 47832446984199) (lf 117661971955796) (lf 47832446984199) (lf 47832446984199)) (lf 1613893) (lf 1585320401457348688) (lf 3424565)) (node (lf 88255274378863047984037892) (lf 1679555) (lf 876643) (lf 3457381)) (node (lf 12819226791) (lf 114912724066449) (lf 9445818464106941382832) (lf 117658213859356))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131951865233436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8781505959783715618958) (lf 123709085524113) (lf 811059)) (node (node (lf 13490266249) (lf 139649252048936) (lf 13490266249) (lf 13490266249)) (lf 2039989) (lf 68725718605909) (lf 141304358969569)) (node (node (lf 12282159239) (lf 15772319828) (lf 12282159239) (lf 12282159239)) (lf 46734143692805) (lf 1153045214564942032) (lf 3408183)) (node (lf 125905692565637) (lf 1794243) (lf 2056427) (lf 3211631))) (node (node (node (lf 4630683653) (lf 1884190) (lf 4630683653) (lf 4630683653)) (lf 797232803100295312) (lf 14430134419) (lf 8523833435)) (node (node (lf 7674638247921714299016) (lf 12214362166) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094074909) (lf 139103322218709) (lf 3293443)) (node (node (lf 981886983818403986) (lf 15033262176) (lf 981886983818403986) (lf 981886983818403986)) (lf 8412634141899923931268) (lf 1603336999258325028) (lf 3227975)) (node (lf 26940786663461) (lf 15906611405) (lf 132507057627309) (lf 3187075))) (node (node (node (lf 4764803079) (lf 14228414548) (lf 4764803079) (lf 4764803079)) (lf 33538661834789) (lf 117112082825364) (lf 139105067180253)) (node (node (lf 46732801122323) (lf 14227767363) (lf 46732801122323) (lf 46732801122323)) (lf 4228341791) (lf 69825498701911) (lf 3277079)) (node (node (lf 6375858207) (lf 2031846) (lf 6375858207) (lf 6375858207)) (lf 127007486173319) (lf 1044962122311188646) (lf 3375445)) (node (lf 1532079) (lf 16040730831) (lf 132507192058063) (lf 3539327))) (node (node (node (lf 40134925950981) (lf 17046986878) (lf 40134925950981) (lf 40134925950981)) (lf 1396149973036711974) (lf 999917328870719638) (lf 141304358985967)) (node (node (lf 99516339626117) (lf 16912449603) (lf 99516339626117) (lf 99516339626117)) (lf 516157) (lf 140202699612375) (lf 3424553)) (node (node (lf 1351843) (lf 139654889193596) (lf 1351843) (lf 1351843)) (lf 110514274869385) (lf 128108474212521) (lf 3318163)) (node (lf 15906349229) (lf 62127843418129) (lf 1657386792527724592) (lf 138548129792016)))) (node (node (node (node (lf 1597573) (lf 286750) (lf 1597573) (lf 1597573)) (lf 7583703087) (lf 8855378520966094717072) (lf 2056403)) (node (node (lf 95118293082253) (lf 109963242962996) (lf 95118293082253) (lf 95118293082253)) (lf 94905178124558541550665754) (lf 53332555767837) (lf 141304224686305)) (node (node (lf 118209782145159) (lf 139652204838996) (lf 118209782145159) (lf 118209782145159)) (lf 117111747322053) (lf 140752589668560) (lf 3522871)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 62129722662957) (lf 3375473))) (node (node (node (lf 11074084997) (lf 2031646) (lf 11074084997) (lf 11074084997)) (lf 1466419) (lf 51132995624981) (lf 16980599003)) (node (node (lf 1543675923) (lf 117659958689846) (lf 1543675923) (lf 1543675923)) (lf 68723570810925) (lf 139103322218653) (lf 3416479)) (node (node (lf 6241361947) (lf 138553498501216) (lf 6241361947) (lf 6241361947)) (lf 47834058006599) (lf 1062977070778040516) (lf 3408201)) (node (lf 1333088032240467976) (lf 1695823) (lf 139104127393965) (lf 3391869))) (node (node (node (lf 9597689991) (lf 15302156388) (lf 9597689991) (lf 9597689991)) (lf 1387141674136125460) (lf 52232641372183) (lf 139104127525053)) (node (node (lf 10182836931262867980292) (lf 15033172035) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 8523341879) (lf 69825364451415) (lf 3211553)) (node (node (lf 253969) (lf 16108052592) (lf 253969) (lf 253969)) (lf 8486466157489704943750) (lf 136904835916005) (lf 3490133)) (node (lf 3288703013) (lf 13893165199) (lf 140203773452495) (lf 92368640737296))) (node (node (node (lf 9731907719) (lf 13087604776) (lf 9731907719) (lf 9731907719)) (lf 12819292339) (lf 104576584825608357357961242) (lf 141304358887615)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 581699) (lf 1144037465621479630) (lf 3195179)) (node (lf 1351717) (lf 1044949476249747652) (lf 136904835670185) (lf 3490145)) (node (lf 7449468967) (lf 123709085573321) (lf 132507057856721) (lf 92369446043676)))) (node (node (node (node (lf 1335443) (lf 12214255646) (lf 1335443) (lf 1335443)) (lf 3288670225) (lf 6107603027) (lf 1728691)) (node (node (lf 918828891648401540) (lf 125356405981236) (lf 918828891648401540) (lf 918828891648401540)) (lf 12819325083) (lf 105181121531399715726917660) (lf 1157564758855909600)) (node (node (lf 1220745) (lf 14362173526) (lf 1220745) (lf 1220745)) (lf 117111478853765) (lf 15504023779) (lf 3350935)) (node (lf 10846892702916925472774) (lf 7315628109) (lf 110016382146554406048989228) (lf 3482023))) (node (node (node (lf 13221601413) (lf 11275624488) (lf 13221601413) (lf 13221601413)) (lf 3959873587) (lf 1531270608053633044) (lf 9372081034554964132026)) (node (node (lf 12013707411) (lf 12214689846) (lf 12013707411) (lf 12013707411)) (lf 139100906021021) (lf 139103053652125) (lf 3547567)) (node (node (lf 846763051944411276) (lf 15772450916) (lf 846763051944411276) (lf 846763051944411276)) (lf 118211393167559) (lf 1062977070777794724) (lf 3539273)) (node (lf 11342749833) (lf 6375989319) (lf 1957999) (lf 3506557))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 12685058227) (lf 1540282755446259734) (lf 1139548160517701820)) (node (node (lf 14295408787) (lf 1884227) (lf 14295408787) (lf 14295408787)) (lf 34638576148511) (lf 69825364418591) (lf 3178789)) (node (node (lf 6509797393) (lf 16913358972) (lf 6509797393) (lf 6509797393)) (lf 44535120453641) (lf 132506789404873) (lf 3424599)) (node (lf 7315365933) (lf 8781650092566125265038) (lf 9372026984762365821102) (lf 13087408144))) (node (node (node (lf 13490004103) (lf 123156577386536) (lf 13490004103) (lf 13490004103)) (lf 12282290327) (lf 14967070931) (lf 1153061709118554302)) (node (node (lf 30238650327047) (lf 16644636744) (lf 30238650327047) (lf 30238650327047)) (lf 1630403) (lf 6510338141) (lf 3457327)) (node (lf 55528088969221) (lf 1044949476249731208) (lf 9150666052578913616040) (lf 3375461)) (node (lf 12819243183) (lf 123709085573265) (lf 9445818464107210014896) (lf 13087506460)))) (node (node (node (node (lf 1409359877) (lf 14227767326) (lf 1409359877) (lf 1409359877)) (lf 132503030849681) (lf 14430150867) (lf 2056315)) (node (node (lf 113261375774854) (lf 131953475846196) (lf 113261375774854) (lf 113261375774854)) (lf 1548349) (lf 139103053766869) (lf 3195139)) (node (node (lf 120407060603027) (lf 138552827412566) (lf 120407060603027) (lf 120407060603027)) (lf 125907840311429) (lf 59930162520101) (lf 3473729)) (node (lf 127005875298439) (lf 14027432077) (lf 132507057823949) (lf 3391859))) (node (node (node (lf 7231862348606289805445) (lf 12215148598) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12550856883) (lf 117112149942421) (lf 1711436586065690684)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 851282596235411612) (lf 1826911) (lf 3293449)) (node (node (lf 8117414155484147122316) (lf 139653278580836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 118210990497927) (lf 127008828350631) (lf 3260747)) (node (lf 1433773) (lf 7449731087) (lf 69826438094895) (lf 3408255))) (node (node (node (lf 13356032135) (lf 2031779) (lf 13356032135) (lf 13356032135)) (lf 1499191) (lf 122060220809414) (lf 1720444884832075838)) (node (node (lf 12147990677) (lf 16107044931) (lf 12147990677) (lf 12147990677)) (lf 69823216672799) (lf 140202833862875) (lf 3227943)) (node (node (lf 303139) (lf 138554572243056) (lf 303139) (lf 303139)) (lf 1477220814650114056) (lf 128108608430249) (lf 3490139)) (node (lf 15906250925) (lf 62128917192783) (lf 1657386792662171728) (lf 125353990062096))) (node (node (node (lf 11342520453) (lf 15771959336) (lf 11342520453) (lf 11342520453)) (lf 16711606453) (lf 16846119067) (lf 141304359002361)) (node (node (lf 10256632915856606773254) (lf 123159530176596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 46734412161093) (lf 123710025212113) (lf 3473717)) (node (lf 88255274414894044026257412) (lf 1794253) (lf 1007723) (lf 3506533)) (node (lf 11745419407) (lf 132506252353741) (lf 1007715) (lf 123155772080156))))) (node (node (node (node (node (lf 1106053) (lf 16644276252) (lf 1106053) (lf 1106053)) (lf 1450033) (lf 132505178546321) (lf 679987)) (node (node (lf 7379454313395251101828) (lf 100067638165556) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 2039977) (lf 68725718605853) (lf 141304358904033)) (node (node (lf 14429642887) (lf 131955623329876) (lf 14429642887) (lf 14429642887)) (lf 55531042086981) (lf 123709958095056) (lf 3424567)) (node (lf 125906229436549) (lf 1053962173398220994) (lf 1941613) (lf 3244399))) (node (node (node (lf 4630814725) (lf 876574) (lf 4630814725) (lf 4630814725)) (lf 1080961229026328744) (lf 14698569875) (lf 8523833403)) (node (node (lf 936845489248256140) (lf 13087719478) (lf 936845489248256140) (lf 936845489248256140)) (lf 8389107765) (lf 123709890928797) (lf 3318163)) (node (node (lf 119859250946194) (lf 15772418144) (lf 119859250946194) (lf 119859250946194)) (lf 8412670170696942895236) (lf 1603340847750348836) (lf 3293511)) (node (lf 22542605918217) (lf 14832738445) (lf 139104127590605) (lf 3219847))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 33538661834773) (lf 990909030104334484) (lf 139105067049149)) (node (node (lf 29139004465157) (lf 14228676692) (lf 29139004465157) (lf 29139004465157)) (lf 8523341883) (lf 53332690001951) (lf 3293463)) (node (node (lf 2080612369) (lf 16913318012) (lf 2080612369) (lf 2080612369)) (lf 127008023044231) (lf 1071984270166769830) (lf 3391829)) (node (lf 1925295) (lf 14027448463) (lf 132507192058031) (lf 85771570872336))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (lf 1396149973036711958) (lf 1794139) (lf 141304358985951)) (node (node (lf 117108525670533) (lf 16913031292) (lf 117108525670533) (lf 117108525670533)) (lf 175926021685296) (lf 140202699579599) (lf 3457321)) (node (lf 1368227) (lf 114912455614601) (lf 136905372803273) (lf 3342687)) (node (lf 15906218125) (lf 62128917192777) (lf 132507192107241) (lf 139647641436176)))) (node (node (node (node (lf 1204359) (lf 1335326) (lf 1204359) (lf 1204359)) (lf 3288703017) (lf 8855446076609906966672) (lf 2056371)) (node (node (lf 112710479126669) (lf 116560312827956) (lf 112710479126669) (lf 112710479126669)) (lf 12819341499) (lf 68725718556749) (lf 141303956250849)) (node (node (lf 963870385950048390) (lf 123159664394326) (lf 963870385950048390) (lf 963870385950048390)) (lf 125907840344261) (lf 140752589652176) (lf 3359035)) (node (lf 1368103) (lf 7315529805) (lf 68727060930637) (lf 3408241))) (node (node (node (lf 13221568645) (lf 16912449566) (lf 13221568645) (lf 13221568645)) (lf 3691421747) (lf 51132995510293) (lf 16980598971)) (node (node (lf 1812127763) (lf 123157516910646) (lf 1812127763) (lf 1812127763)) (lf 68723570810909) (lf 139103053717709) (lf 3449251)) (node (node (lf 51129237069845) (lf 139653010145376) (lf 51129237069845) (lf 51129237069845)) (lf 47833655336967) (lf 1062977070778040484) (lf 3424585)) (node (lf 1333091880732508168) (lf 5436465223) (lf 8855504637150434525356) (lf 3416479))) (node (node (node (lf 10134560903) (lf 1884195) (lf 10134560903) (lf 10134560903)) (lf 1387137825643986964) (lf 1540282755446358086) (lf 1153060609606910172)) (node (node (lf 10182981046450943836164) (lf 15033983072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228243487) (lf 52232909938719) (lf 3244321)) (node (node (lf 6509813777) (lf 2031723) (lf 6509813777) (lf 6509813777)) (lf 1646665) (lf 128108608659657) (lf 3539285)) (node (lf 7315267629) (lf 16040845519) (lf 140203773452463) (lf 98965710602256))) (node (node (node (lf 92918464454791) (lf 109962437656616) (lf 92918464454791) (lf 92918464454791)) (lf 12282388631) (lf 14967087323) (lf 140204578693311)) (node (node (lf 30238650327059) (lf 125357748158536) (lf 30238650327059) (lf 30238650327059)) (lf 680003) (lf 1144037465621446862) (lf 3244331)) (node (lf 29140078370853) (lf 936859236700815496) (lf 8855486620552901755048) (lf 3514795)) (node (lf 7449600047) (lf 132505178595529) (lf 141303419347153) (lf 98966515908636)))) (node (node (node (node (lf 1597587) (lf 548894) (lf 1597587) (lf 1597587)) (lf 7583703081) (lf 5704933395) (lf 137454121795762)) (node (node (lf 918828892453707908) (lf 15436513332) (lf 918828892453707908) (lf 918828892453707908)) (lf 16845889723) (lf 123709890978005) (lf 1157563659344281824)) (node (node (lf 10067542152) (lf 15772336214) (lf 10067542152) (lf 10067542152)) (lf 125907571875973) (lf 8634112179769926238370) (lf 3375425)) (node (lf 10846928735012479320070) (lf 14027432133) (lf 110016824881924623630434348) (lf 3506545))) (node (node (node (lf 11074183301) (lf 12080021539) (lf 11074183301) (lf 11074183301)) (lf 3691405331) (lf 12544200348022960848916) (lf 2072701)) (node (node (lf 10403111059) (lf 15772074038) (lf 10403111059) (lf 10403111059)) (lf 103915996946589) (lf 9298167940976811344076) (lf 3383707)) (node (node (lf 990878240020267148) (lf 131956697071716) (lf 990878240020267148) (lf 990878240020267148)) (lf 127007486189767) (lf 131407277777123) (lf 3162443)) (node (lf 15637815465) (lf 7449731143) (lf 69826572574799) (lf 3539325))) (node (node (node (lf 13355835527) (lf 16107044899) (lf 13355835527) (lf 13355835527)) (lf 12148170917) (lf 12617996332616565440534) (lf 1153060608667254972)) (node (node (lf 117108525670547) (lf 1884355) (lf 117108525670547) (lf 117108525670547)) (lf 69823216705591) (lf 69825364353055) (lf 3227941)) (node (node (lf 794653) (lf 17046683755) (lf 794653) (lf 794653)) (lf 44535120437257) (lf 132506789404841) (lf 3473751)) (node (lf 11879686309) (lf 1712209) (lf 9372022478413690945710) (lf 116557896908816))) (node (node (node (lf 9731907717) (lf 125355600674856) (lf 9731907717) (lf 9731907717)) (lf 105015642742935) (lf 16846151899) (lf 1153061709118423230)) (node (node (lf 47830836371463) (lf 138551887888456) (lf 47830836371463) (lf 47830836371463)) (lf 1728707) (lf 6510338129) (lf 3375413)) (node (lf 55528894341157) (lf 12175328519692063703106) (lf 893035) (lf 3391845)) (node (lf 11879702671) (lf 123709085556937) (lf 8892402629997261095088) (lf 109961632350236)))) (node (node (node (node (lf 2483101701) (lf 14362001438) (lf 2483101701) (lf 2483101701)) (lf 97318390276241) (lf 14698586323) (lf 8523849851)) (node (node (lf 1140973577) (lf 16644472884) (lf 1140973577) (lf 1140973577)) (lf 4094124085) (lf 121510733455517) (lf 3227907)) (node (node (lf 120409073885339) (lf 139652339056726) (lf 120409073885339) (lf 120409073885339)) (lf 125908377182341) (lf 55531981545509) (lf 3522881)) (node (lf 6715398561535624495238) (lf 14832738501) (lf 132507057823917) (lf 3539315))) (node (node (node (lf 1105927) (lf 1335363) (lf 1105927) (lf 1105927)) (lf 12282388627) (lf 121510330671253) (lf 1711436586065559612)) (node (node (lf 7748434236364146507923) (lf 139650191573046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1135011022429913260) (lf 53332690034775) (lf 3244303)) (node (node (lf 990895282651824268) (lf 1884267) (lf 990895282651824268) (lf 990895282651824268)) (lf 127007083520135) (lf 131407143297191) (lf 3293515)) (node (lf 1417379) (lf 100949364644900102929432590) (lf 13503521126143666798638) (lf 3441023))) (node (node (node (lf 7305658333200028598407) (lf 16912449571) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 34638307680295) (lf 122060220809366) (lf 1720444884831944766)) (node (node (lf 14295474325) (lf 16107724912) (lf 14295474325) (lf 14295474325)) (lf 140200551866551) (lf 123710025162959) (lf 3309863)) (node (node (lf 319523) (lf 139654083887216) (lf 319523) (lf 319523)) (lf 1477224663142154248) (lf 136905372803301) (lf 3178845)) (node (lf 12684992677) (lf 53331750395977) (lf 1657386792662171696) (lf 15436218384))) (node (node (node (lf 13490004101) (lf 131952670539816) (lf 13490004101) (lf 13490004101)) (lf 1499305) (lf 9224371956933029675162) (lf 141304359002353)) (node (node (lf 10256777031044682629126) (lf 125358553464916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 55530505183301) (lf 141302345490653) (lf 3506485)) (node (lf 125905692598437) (lf 1695939) (lf 1941739) (lf 3539301)) (node (lf 16040452263) (lf 123709085556881) (lf 1007699) (lf 125354795368476))))) (node (node (node (node (node (lf 1204357) (lf 138548935098396) (lf 1204357) (lf 1204357)) (lf 3288719401) (lf 132506252353681) (lf 1666398938913718322)) (node (node (lf 86321394720901) (lf 12080144436) (lf 86321394720901) (lf 86321394720901)) (lf 136351657132200) (lf 53332555767885) (lf 141304224751857)) (node (node (lf 14429905047) (lf 16644735060) (lf 14429905047) (lf 14429905047)) (lf 55531042021381) (lf 140752589668572) (lf 3473719)) (node (lf 6641602578041397330052) (lf 1679437) (lf 68727060930661) (lf 3285391))) (node (node (node (lf 9463472261) (lf 1925150) (lf 9463472261) (lf 9463472261)) (lf 1080961229026295952) (lf 8043744303020015894674) (lf 114248139091603012690067514)) (node (node (lf 936845489248256136) (lf 109963377180726) (lf 936845489248256136) (lf 936845489248256136)) (lf 8389107757) (lf 139103322218701) (lf 3326211)) (node (node (lf 1286173) (lf 131956428636256) (lf 1286173) (lf 1286173)) (lf 8412670172895966150788) (lf 130307766132963) (lf 3342663)) (node (lf 10920688686960707141640) (lf 15906480269) (lf 139104127590573) (lf 3309947))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 33538661720085) (lf 120960574849172) (lf 141304224653533)) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (lf 4228309039) (lf 69825498701903) (lf 3326235)) (node (node (lf 253981) (lf 17047535742) (lf 253981) (lf 253981)) (lf 7896134315035445444742) (lf 1071983720075411622) (lf 3424597)) (node (lf 1053944579064430754) (lf 14966972615) (lf 140203907735759) (lf 9663922192))) (node (node (node (lf 9740061023700435124228) (lf 100066832859176) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 1396146124410372118) (lf 6376104027) (lf 141304358985919)) (node (node (lf 117110136348821) (lf 17046683715) (lf 117110136348821) (lf 117110136348821)) (lf 1597507) (lf 1008928926708973774) (lf 3506473)) (node (lf 1466531) (lf 128106595147913) (lf 136905372803241) (lf 3375457)) (node (lf 1433647) (lf 53331750363153) (lf 141303419363565) (lf 10469228572)))) (node (node (node (node (lf 1335431) (lf 11274616862) (lf 1335431) (lf 1335431)) (lf 62125695672361) (lf 1728595) (lf 1859795)) (node (node (lf 112710479093893) (lf 117659824472116) (lf 112710479093893) (lf 112710479093893)) (lf 12685107355) (lf 68725718556701) (lf 1157564759124410608)) (node (node (lf 1237141) (lf 125358687682646) (lf 1237141) (lf 1237141)) (lf 112713432342661) (lf 1859683) (lf 3391803)) (node (lf 30239724216359) (lf 6241755205) (lf 68727060930605) (lf 3441009))) (node (node (node (lf 10000375941) (lf 17046683678) (lf 10000375941) (lf 10000375941)) (lf 3959857203) (lf 1531274456545771588) (lf 17114816731)) (node (node (lf 10134659219) (lf 125356540198966) (lf 10134659219) (lf 10134659219)) (lf 103916399665309) (lf 121510330736797) (lf 3482023)) (node (node (lf 6241361941) (lf 15436906596) (lf 6241361941) (lf 6241361941)) (lf 12027628456416746422278) (lf 1044961022799544484) (lf 3457353)) (node (lf 1333091880732491784) (lf 6376005711) (lf 9298240007368015970476) (lf 3441021))) (node (node (node (lf 11208302727) (lf 1884323) (lf 11208302727) (lf 11208302727)) (lf 11363464594523139899412) (lf 1540282755446358038) (lf 1153060609606910140)) (node (node (lf 10537312403) (lf 15301640259) (lf 10537312403) (lf 10537312403)) (lf 8523341871) (lf 69825364418639) (lf 3293473)) (node (node (lf 794655) (lf 2031851) (lf 794655) (lf 794655)) (lf 44535120453701) (lf 128108608659625) (lf 3359063)) (node (lf 4094009381) (lf 14966972559) (lf 131407143362735) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 116559507521576) (lf 110510650499207) (lf 110510650499207)) (lf 12819292327) (lf 16846135515) (lf 140203773386943)) (node (node (lf 47830836371475) (lf 15436677192) (lf 47830836371475) (lf 47830836371475)) (lf 811075) (lf 1144036915530088654) (lf 3309867)) (node (lf 29139809902597) (lf 1044945627757707400) (lf 9150634525732254580904) (lf 3309923)) (node (lf 91277957943850287122137102) (lf 114912858284177) (lf 141303419314353) (lf 100066027552796)))) (node (node (node (node (lf 873787397950718084) (lf 1597470) (lf 873787397950718084) (lf 873787397950718084)) (lf 62125695639569) (lf 6107619411) (lf 17249018089)) (node (node (lf 9961593097067841052678) (lf 12080472116) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 12550824091) (lf 139103322218715) (lf 3162371)) (node (node (lf 1269787) (lf 131955757547606) (lf 1269787) (lf 1269787)) (lf 125908377247941) (lf 1876069) (lf 3408193)) (node (lf 127005875364007) (lf 14832771277) (lf 110016824868412175078228012) (lf 3539313))) (node (node (node (lf 13221666949) (lf 12080930868) (lf 13221666949) (lf 13221666949)) (lf 12550840499) (lf 1531274456545656852) (lf 68727732019261)) (node (node (lf 12013723795) (lf 131953610063926) (lf 12013723795) (lf 12013723795)) (lf 139100905971869) (lf 9298167940976811278492) (lf 3178761)) (node (node (lf 990895282651873428) (lf 16644866148) (lf 990895282651873428) (lf 990895282651873428)) (lf 113812943986823) (lf 131407277777095) (lf 3195211)) (node (lf 385069) (lf 5302181903) (lf 69826572574767) (lf 3359103))) (node (node (node (lf 11208417415) (lf 16107462768) (lf 11208417415) (lf 11208417415)) (lf 12685058213) (lf 122609976631495) (lf 2089087)) (node (node (lf 117110136283283) (lf 1925187) (lf 117110136283283) (lf 117110136283283)) (lf 69823216705567) (lf 105785658228184424664121374) (lf 3309861)) (node (node (lf 794641) (lf 17047576702) (lf 794641) (lf 794641)) (lf 1477224663142154308) (lf 136904835915977) (lf 3490135)) (node (lf 12685025453) (lf 53331750412361) (lf 1974385) (lf 117657408552976))) (node (node (node (lf 92918464454789) (lf 15436415016) (lf 92918464454789) (lf 92918464454789)) (lf 855784546461073558) (lf 14967070875) (lf 1153061708313116862)) (node (node (lf 47832447049751) (lf 139651399532616) (lf 47832447049751) (lf 47832447049751)) (lf 1859779) (lf 6510321745) (lf 3391797)) (node (lf 55528894275589) (lf 1695949) (lf 909419) (lf 3424613)) (node (lf 16040468655) (lf 132505178579145) (lf 9445818464107209818288) (lf 116558702215196)))) (node (node (node (node (lf 4630585349) (lf 15033171998) (lf 4630585349) (lf 4630585349)) (lf 132503030833297) (lf 14295916691) (lf 8389615707)) (node (node (lf 792713258540826760) (lf 138550545711156) (lf 792713258540826760) (lf 792713258540826760)) (lf 8389107771) (lf 139103053766813) (lf 3252619)) (node (node (lf 119857237680274) (lf 125359358771296) (lf 119857237680274) (lf 119857237680274)) (lf 8412670172896167502018) (lf 1603340847750594628) (lf 3547567)) (node (lf 8486285992611741450374) (lf 15906480325) (lf 139104396091597) (lf 3252619))) (node (node (node (lf 1543577607) (lf 1597603) (lf 1543577607) (lf 1543577607)) (lf 6863008549520194945170) (lf 120960574963908) (lf 1711436585126035516)) (node (node (lf 1220629) (lf 13422362691) (lf 1220629) (lf 1220629)) (lf 1564735) (lf 69825498701915) (lf 3178773)) (node (node (lf 4228112411) (lf 1925350) (lf 4228112411) (lf 4228112411)) (lf 127008023109831) (lf 1071984270166999238) (lf 3342667)) (node (lf 1532077) (lf 14027448519) (lf 13503584176538449985582) (lf 3473791))) (node (node (node (lf 1122313) (lf 16912769148) (lf 1122313) (lf 1122313)) (lf 30239992635415) (lf 118211594469526) (lf 1720444884026638398)) (node (node (lf 14295408773) (lf 2031683) (lf 14295408773) (lf 14295408773)) (lf 140200551833775) (lf 140202833862871) (lf 3375401)) (node (node (lf 417827) (lf 16913465468) (lf 417827) (lf 417827)) (lf 1477224663142137864) (lf 132506789388489) (lf 3277149)) (node (lf 11611185293) (lf 62127843418185) (lf 13577312605488510795824) (lf 131951059927056))) (node (node (node (lf 11342585993) (lf 16644374568) (lf 11342585993) (lf 11342585993)) (lf 2039991) (lf 1810525) (lf 141304359002337)) (node (node (lf 12282159251) (lf 15436775508) (lf 12282159251) (lf 12282159251)) (lf 42336097181701) (lf 141302345490641) (lf 3522869)) (node (lf 125906229469349) (lf 1794255) (lf 1958123) (lf 3309933)) (node (lf 16040583343) (lf 132505178579089) (lf 1007667) (lf 15436316700))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1972313c57b0c4d 0x113a4b2c2db0c3a 0x77c09949678822 0x17f4217496983ba) (w 0x1ebc3a4896b8c72 0x1ddc3bc86ad0d5e 0x1abe2c383010a4a 0x5a4b6c5fd0cb9)) (q (w 0x1dd24b7c07300fa 0x25ce3c689718f5a 0x116a4bac3a10125 0x1ee43a7497789ca) (w 0x1c024bdc72912f3 0x1eb43d5497d8f72 0x98a4c0c76912ff 0x5e40dc82d9031e))) (q (q (w 0x1a6434f86d30dda 0x260e00186970d3a 0x4dc1d2846d0709 0x18442a049858266) (w 0x261e30586708c23 0x11042cc80370645 0x1074315864d087e 0x262e14781249313)) (q (w 0x9924c6c135027a 0x1c244c7c65d0bfe 0x1d5c35686b10f7a 0x181422749918ea6) (w 0xdc06a80169327 0x11024cac43f0882 0x9924cbc64d0c16 0x19324ccc0f7045a)))) (q (q (q (w 0x1044218499b8c52 0x267e3dc87b6933b 0x18f432e89a18f52 0x11424d1c61d09a6) (w 0x269e20889a581ee 0x3dc2698991089d 0xccc23049a98822 0xc4c22149ab89ba)) (q (w 0x26be4bf878c935b 0x11024d8c67b1335 0x1ee43a149b381c2 0x26de3d68716936b) (w 0x140a4dcc7a50e6d 0x18a432849bb8802 0x26fe3dc8766937b 0x1e6635a87990c0d))) (q (q (w 0xa06140828310fd 0x155c4e0c67b0c31 0x24b4475892b1252 0x1e8437c49c39242) (w 0x271e19d805c938b 0x148a4e4c97d0de9 0x1eb43a249cb8c02 0x14aa4e7c769139b)) (q (w 0x26fc3a749d18ac6 0x274e35a86f4937f 0x1daa4eac3390a85 0x26dc37b49d78eda) (w 0x276e19c845e93b3 0x19624eec7a10e8d 0x10fa4efc44d0bfa 0xa1444e49e18616))))) (q (q (q (q (w 0xa0614089e390ca 0x11824f2c6290c9d 0xb2c32e49e78676 0x27ae3dc871493d3) (w 0x3ea4f6c67f1379 0x25f438a40fb8d82 0x201414287ea8d83 0x1fb407087f693df)) (q (w 0x27ce185844693e3 0x14324fac70104c5 0x1ee43c549f78802 0x27ee2cc865493f3) (w 0x242a352c6a50d89 0x1e32362c8a101c2 0x1d8c39e49fd8f5a 0x27fe0dc83750dde))) (q (q (w 0xede1db83bb13bd 0xeee0dc86a90de1 0x1132378c41b0881 0x180c29149df92da) (w 0x280e15b86509403 0x27c406d80dd1119 0x2816258844093e3 0x281e24e84af0709)) (q (w 0x28261b7839506e1 0x5a505c7ad0ded 0x22e2470c85b11c2 0x1952506c27d050a) (w 0x28462598a0f8b3e 0x284e436828511e5 0x28563a5876d0df9 0x28662198a17849a)))) (q (q (q (w 0x1e4c3a44a1b845a 0x148c2198a1d8ef2 0x288616e81c6943f 0x10d24f5c9eb0f6d) (w 0x1d2a127c24f0c0a 0x161432a4a238eda 0x289e311865c944b 0x1942514c62b08f9)) (q (w 0x18142194a2b88fe 0x1bbe37781b8945b 0x24a2517c47f0a19 0x1eda518c873050a) (w 0x11c428349f993f2 0x28d64fc865a9467 0xe1251bc4ab1405 0xf1c51cc46d073a))) (q (q (w 0x11f251dc50b0a1a 0x113a08dc4250236 0x40400b4a3d92da 0x205c00b4a3f820a) (w 0x414080880d901a 0x1eba520c81d102f 0x281c4ca4a43938a 0x281e3d087ae932b)) (q (w 0x27ca521ca430c79 0xe5c2234a45895e 0xe144b7830b06e6 0x1a424b7c41d083e) (w 0x11bc33c85b10bea 0xd841c2846d0936 0x110c220830b0622 0x5a2d8c2f312de)))))) (q (q (q (q (q (w 0x16c44b7c0df01a6 0x5543fc45b185e6 0x51c40e4a4781b2 0x291c00b80cf0ff2) (w 0x20408a4a4782ca 0x53c3eb8a411493 0x21c04f4a4182ae 0x29360a7881c9497)) (q (w 0x265418c846f096d 0x18544cac4430882 0x43c0808a3f047e 0x110c51c8440949f) (w 0x25f43d4496f92de 0x106c4b7845c9473 0x18f451c826294a3 0x28fa529c61d0596))) (q (q (w 0x265620d810f132a 0x295613f82831109 0x185252bc27f1151 0x404220823f0c82) (w 0x190620d8a51021e 0x98a52cc4bb13d1 0x33c00b4a5b8596 0x26dc3d54a5d81b2)) (q (w 0x297e1528a52936f 0x6a437b87ad0dc1 0x29860b882150492 0x1c2c22a86b30eb1) (w 0x59419a85b094c7 0x16c629e853900b6 0x1e0a532c3110a5d 0x1e0e2de83751372)))) (q (q (q (w 0x1ac43de875713bd 0x98c38287090d5a 0x1d4a4dcc2cb0986 0x277e3de87538f42) (w 0x17fc30289e9089a 0x1cb24dcc4c31372 0x18a43384a678f42 0x1ef43d0870494d3)) (q (w 0x29ae32e82630e0b 0x1bb4536c79f0d39 0x7842d74a6f8006 0x1b8a538c52b0a5e) (w 0x1ce2371c78f0f42 0x29b61ba800314da 0x29ce35587ab0c79 0x29c24c0c9810c79))) (q (q (w 0x8b41244a75863a 0x29e62fd852094ef 0x1caa53dc4c30899 0x29a53ec7450f5a) (w 0x1ad44fa4a7f80be 0x169429549f58e52 0x2a0e2d2852c9503 0x71a542c22d04c5)) (q (w 0x148a543c2b30572 0x1aa43534a8982e2 0x1aa6300851e8d4f 0x1aac3a28775085e) (w 0x2a2e11d86148eeb 0x1d5a546c9d709f1 0x2a463848a8f8eda 0x6a2549c0bb026d))))) (q (q (q (q (w 0x5c43574a9582e2 0x2a5e1658a848d5f 0x185254cc2cb14d5 0x31c2184a9b8c56) (w 0x1ea431e4a9d8916 0x2a86152824a953f 0x2a12551c4110899 0x17c235ac6b50e02)) (q (w 0x672552c5f903b6 0x71a553c1f10362 0x6c41124aa98c62 0x1b9c10a81ac9557) (w 0xf941ae87310d62 0x2abe5488266955b 0x1cc2558c58f0c75 0x2ad63738ab38eda))) (q (q (w 0x20ba55bc5d90c75 0xc042174ab9898a 0x2af64ee87ae9577 0x1d2c31e85fd0861) (w 0x1bf435686b10f5e 0x1a7400146b18df2 0x1d1c218469d8d3e 0x92c3d786050d5a)) (q (w 0x61a34fc6b10c7a 0xc0444946ad8072 0xeec3c446f99116 0x22bc18088a68e8f) (w 0x2b061c88638957f 0x1c2a374c6b30dd1 0xb2c4fa470b8d66 0x2b0e544887c93eb)))) (q (q (q (w 0x1bfa562c3e506b9 0x29bc0dc4ac78d66 0x1ac6358824a94df 0x1bb40dc4ac98bfe) (w 0x2b2e2fd851e8ddb 0x18f239cc73906e9 0x1eac566c42f0bfa 0x1e42355c6ab0e8a)) (q (w 0xc041ab47918f26 0x24e433d893a959f 0x19ec340895a95a3 0x258c343895c95a7) (w 0x183412c4ad595a6 0x2b660df82e095af 0x1caa56dc3e5159d 0x85454a4add92e2))) (q (q (w 0x2b864b886e095bf 0x1c742f186b30f2d 0x1cbe3c9872e8d67 0x27d205cc0b9047d) (w 0x27d61f28acf045a 0x14b2571c0870279 0xbe42194ae58b4e 0x17fc32e4ae78a5e)) (q (w 0x2bae243842e95d3 0x1a5e34c86970005 0x114234cc7930dc9 0x160c5544aed955e) (w 0x2bbe16482689553 0x2a9a578c6290ce5 0xb143a34aa782ca 0x196432e81ed0b7a))))))) (q (q (q (q (q (q (w 0x1d1e0a7882e83db 0x1142579c31d0a5d 0xa9431d4af58c0a 0x2be604580a495ef) (w 0x111a35ac6b50e29 0x51c4084afb863a 0x29c046840895fb 0x5543f64aff813e)) (q (w 0x1943e68aff1603 0xcfc4458aad00be 0x22844dc888f0672 0x1a1c33d81fb1136) (w 0xa04553889f033a 0x9fc52a8283050a 0x16c1948165031a 0x29c3e74aff89e2))) (q (q (w 0x2c0e556805f00ca 0x2bfe29c8aff0c31 0x1492582c729159d 0x20b2583c76d0ef6) (w 0x1d40504b09829e 0x2c360328aac9617 0x2b3e5678ab515bd 0x2062587c14f101d)) (q (w 0x53c4144b11829e 0x2a661168a989627 0x14aa567c3e5159d 0x2c562d28a830d5a) (w 0x1c0c383210a5d 0xe143158615047e 0xe6c2044b17962a 0x1943ed80a7013e)))) (q (q (q (w 0x23b449a8aad00be 0x10841c2439b89e2 0x229a3edcb15162e 0x1c1c3988a9715b6) (w 0x1b9437387930eda 0x1dcc561473195be 0x1c0454c87b90bf6 0x20a454b83010992)) (q (w 0xe6c39888b711e2 0x70c0e286410fb6 0x7ec17982410376 0x16c5538165033a) (w 0x23da398c18d0652 0xe6c3988ad5159e 0x1a1c5538329031a 0x19043ed81fb0cf6))) (q (q (w 0x6ec0e181c50c32 0x904142805b033a 0x1b7a1cdc16505e6 0x1c0638087318f72) (w 0x242c54b8ac395be 0xe6c47e8a57120a 0x1f6c33d8687031a 0x70c0e286190c82)) (q (w 0xa1402d819d0376 0xe6e0b282f30482 0x21f444189f510e9 0xe6c4378a1310ce) (w 0x70c0e286410fb6 0x1a1c33d819d0376 0x63419f8619050a 0x16c179832902ca))))) (q (q (q (q (w 0x2bfc120853b0a72 0x53c409439b84fe 0x6343edc9b90c83 0xe6c13f8a4d0652) (w 0x26e634385f88737 0x20ba4fac2db1351 0x2b3e5428a138592 0xe6c30c867b0e8d)) (q (w 0x2ae4551439b8a72 0x2b3c384876d0eae 0x22f4485891d0652 0x1f5c03e8a4a8eaf) (w 0x5540ab8a410ff2 0x7ec19c82f3148e 0x9fc142819d154e 0xca43ed805b02ca))) (q (q (w 0x2a9c0dd85b10eae 0x6740fc84f1038a 0xa1433d805b02ca 0xe6c19c85390c32) (w 0x2c240c68aff04fe 0xab406386b08737 0x1f5e1648a848eaf 0x18e23edc2d10cb9)) (q (w 0x8b452f4a418b0e 0x12240c6827f1026 0x204a525c39b148f 0x9fc0c68a5f9532) (w 0x117254cc39b0c3a 0x240c48a8ab98836 0xbcc19f8a50959f 0x16c0b2881d14a3)))) (q (q (q (w 0x12ec2618acf1036 0x297a525ca4b1532 0x293430e818d0986 0xcfc20d8a4e94bf) (w 0xa140ce81c314be 0x16c179816504fe 0xe6c31a84f10a76 0x1852525ca4b0482)) (q (w 0x206a527c299052e 0x209c1cd8a4b148e 0x2c2a413c747029e 0xa3c15e4a47810e) (w 0x4f409a81d71497 0x7c45554a5f814a 0xb7433c4a998d02 0x5940e18631033a))) (q (q (w 0x2084357880e85bb 0x14ac54c80a700fe 0xc8452f808b0b5e 0x18d40b28a5d148e) (w 0xd3421486810482 0x1f1c0aa84890fce 0xdfc1df83cb096a 0xd341a3838106ee)) (q (w 0x18d4278805b05e6 0x1f1a1c0c1570852 0x297409b44b582ae 0x19e423684770fce) (w 0x29c1fc83850c5e 0x7c40fd81f9057a 0x5940dd81c3038a 0x9fc0ce46318102)))))) (q (q (q (q (q (w 0xcd43188165050a 0x18d429e805b05e6 0x12d440c839b0482 0x14ec413814f0702) (w 0x20a40aa839b0a72 0xe060a788270d02 0x1f1a25aca9108a1 0xefc5868aad14fe)) (q (w 0xbcc194834d068e 0x16c440c46319052 0x7140fc880f0c62 0xa14553819d0376) (w 0x13c402d8165031a 0x206c413868104b6 0x7ec0ce46318702 0x16c0b282850c62))) (q (q (w 0x206a318c14f04b6 0xefc58146af829e 0x7e42d88347114e 0x67443381bb03f6) (w 0x2a9c52b88b7116a 0x634318827f050a 0x16c179832902ca 0xe04413868109e2)) (q (w 0x18ec3c987b08703 0x298456f85ff0dca 0x19022d8c587054a 0x23c099463184fe) (w 0x1c0c13482c90fce 0x28fc3d581250f5a 0x18f41c280eb0202 0x182c30d862f08ba)))) (q (q (q (w 0x7140fc82bd0cf2 0xa1416e819d0376 0x2fc31a8165031a 0x18c411686b10eae) (w 0x1224152824104fe 0x53c4c287e685bb 0x70c0e280b9057a 0xa140ce86150376)) (q (w 0x8b43588757017e 0x90431a816504b6 0x19963328489054a 0x53c40c83e51051) (w 0x9fc55f46b189f2 0x161421782f90a56 0x1d1431e863f0bfa 0x1da43b687ad0f66))) (q (q (w 0x115c33286b10ed6 0xbcc24482dd0976 0xb76152868100b6 0x29444b789950cf1) (w 0xa140ce81c503f2 0xbcc0b2841b04fe 0x18d4278853d00b6 0x1aba22bc33f0736)) (q (w 0xce419f845705ba 0x14ec29c88270702 0x204216ec39b0a7a 0xe6e1418381829e) (w 0xe6a22bc96d085d 0x1ecc52042dd85ba 0x19960aa88088737 0x1abe32c89f90bb9))))) (q (q (q (q (w 0x27a2358c5b70412 0x1dae26186e58c3a 0xb7629c82dd0c31 0x18623d5c9c90495) (w 0x284c17248278a72 0xe7c296496f917a 0x1bdc124816b0a5e 0xa944b787170f5a)) (q (w 0x22f4116868912c6 0xa14441821504fe 0x14b237bc68d12ba 0x1bdc2d78a710d5a) (w 0x220c0dd85b11276 0x63413f8285033a 0x258c4ab805b02ca 0x904346895d0d12))) (q (q (w 0xb74496853b0a72 0xefc2824539904e 0x177229dc4a5078e 0xa0c45045b18b0a) (w 0x10ba29cc5390d5b 0xc0431f86f7957a 0xb2435a82e492df 0x63444882a5103e)) (q (w 0xa0c49382151256 0x1a0433d827f115a 0x209c29c868305ba 0x2616164881e8d6b) (w 0x28c24cac41b0885 0x209c29c868305ba 0x123c3ab45398d6a 0x1d5e07b881e8d6b)))) (q (q (q (w 0x209e3fd8147103d 0x1f6a509c7b90ee5 0x180c29047db89a6 0x1ddc51fc24d1463) (w 0x1ebc38f87a10dfe 0x2af431e46ff8f6a 0xab4063848f133a 0x28d651a85dc94a3)) (q (w 0x1eda52ec48f0861 0x27e42f04a139426 0x152c289854294bf 0x2a662e681c694ff) (w 0x1dda53eca7d06bd 0x149431d8a07940e 0x2aae26e845a954f 0x2b3e21084d908b5))) (q (q (w 0x2b6e084842308bd 0x14c2398c7310e9d 0xf242e9474f85f2 0x2c0e0ef813c95ff) (w 0x1502586c97b06b5 0x1e843c74b158a26 0x2c663c585e0962f 0x177258dc4d312c9)) (q (w 0x123c1274b1d92e6 0x1432127c0c7055a 0x1dda58fc4a707ea 0x287428f47778f42) (w 0x274e4e987b68f43 0x10ca3dbc9b50f6d 0x26d61a684110df2 0x142a50ec3f10a15)))))))) (q (q (q (q (q (q (q (w 0x1432590c3f109ba 0x2c961fd8b238952 0x1364593c4990a0d 0x2cae2c3863a9653) (w 0x16cc596c3290a8d 0x161c5534b2f831a 0x134c4164aa78602 0x1d2a598c91b12c6)) (q (w 0x1bec127474b960e 0x285421a424f8e92 0x1de63c98778960f 0x1cb2599c47f088d) (w 0xfa41af85e3162e 0xca42a1472d80ca 0x2cd64ef8966962f 0x7e413a80570339))) (q (q (w 0x2cde2cc864e84eb 0x3dc2698b351635 0x2cd602885429637 0x178a59cc0e10885) (w 0x19ca59dc639135e 0xfa41af4b3d8c12 0x2ce620d8b38967f 0xa5a0c3990a19)) (q (w 0x136423046a78d4e 0x2d1630e8b3a9687 0xd7a5a3c4df08c1 0x85c3f24b4980ca) (w 0x3dc4144b4b92ba 0xb444d14b4d916e 0xb7e16f8a209347 0xdc23a2c9fd0e89)))) (q (q (q (w 0x137c22e49fd867a 0x1c002810c9443 0x85410987de821b 0x1c7638f871c8427) (w 0x2a25a7c3e90bc5 0xc409e4b51880e 0x1f6c4ef844e96a7 0x18f25aac61d09a6)) (q (w 0x154c1b84b578c3a 0x14c04f4b598802 0x128c2204053809e 0x29760638a5c96b7) (w 0x10ba5aec5130a7d 0x187432d474b8e96 0x2d6619e8b5896bf 0x2aa25b0c61d0fb5))) (q (q (w 0x2d8e33b86750b92 0x2d9641680f71175 0x6225b3c6090a61 0x25d25b4c03103be) (w 0x59413a49758066 0x2da60b18b6884eb 0x18ca11fc167047d 0x15fc2ea46338b06)) (q (w 0xd2e179834a8bab 0xd222e8c57f0ba1 0xbdc28a434985e6 0xd1e17983468a2b) (w 0x109a18fc2f1063d 0xbc4193442785ea 0xc861788320864f 0xc92191c2f10645))))) (q (q (q (q (w 0x5940ce432585e2 0x67e0b2819e833b 0x16b22e9c57f0ba5 0x15f42d745ad8afa) (w 0x6260b181888b5f 0x62a0c3c163030d 0xa5c05c418b82c6 0xa5e2bf8afe8173)) (q (w 0x16522cbc5750b2d 0x15d42c945958aea 0x6560ae81948b27 0xc220c9c15d0325) (w 0xbac198430985d2 0xcbe175832e8663 0x16f22dfc5770b7d 0x15e428845bd8aee))) (q (q (w 0x5e60ad81788a23 0x2bba0bdc15b02f5 0xbc451d4aef81ee 0x26261c189889477) (w 0x1cb21dbc4cf076d 0x56c4c1472d842e 0x1a8e35180029307 0xa34dc69b0005)) (q (w 0x1bac0dc40038d42 0x7be37981ee8373 0xa2a350c70d0515 0x1c4414546eb8e1e) (w 0x1bce39a83748517 0xdd2386c73706e9 0x1cf41ba470f8e76 0xdd639f83748e23)))) (q (q (q (w 0x11aa1dec7410779 0x1dc4288446b8eb6 0x14463b785108e6b 0x181a39bc79b0c0d) (w 0x1e9c31346078f3a 0x1a863dc86a08c4f 0x1baa1dec7b90779 0x1eb439b46eb8f5a)) (q (w 0x7be3c981ee8e6f 0xa2a235c76d08d5 0x1e8c379428b8e3e 0x1a6e3d2869a8de7) (w 0x1c320dcc7a50371 0x1e7c36a470d8f4a 0x1b6e3cf86da8dab 0xa38fc79f0e45))) (q (q (w 0x1e1c38740038f0e 0x1aee3b186ba8e1f 0x1c92367c7630d9d 0x1d8c35147238ec6) (w 0x1c463b187108d47 0x1b42363c7130d8d 0xdf400b46d18e26 0xbd617a801686fb)) (q (w 0x5a178c2f1002d 0xb9c00b471391b2 0xbce179801685cf 0x5a17bc2f7002d) (w 0xe0c00b437986f2 0x1c9643580168707 0x5a39dc8d1002d 0x231400b473d9182)))))) (q (q (q (q (q (w 0x1d0647280168e7f 0x5a3adc8e9002d 0x232400b476391ba 0x1dbe45280168edb) (w 0x5a3b8c8d5002d 0x222400b4787919a 0x1e6e3e980168f27 0xe1200bc7f3002d)) (q (w 0x20fc1c24015802a 0x2e00583848f3b 0x1e72008c0110709 0x5a428a438590a6) (w 0x2e60b380b88a2b 0xb9a389c8510e25 0x5a417b42e7907a 0x1cd60b0873485ef))) (q (q (w 0x1c920b0c1610a21 0x212c39d45119066 0x1cee420873c8e4b 0x1d0239ec8430e7d) (w 0x218c3ad473f90be 0x1d6e42b87628e83 0x1dba3b1c8450ed9 0x213c3b8476d9076)) (q (w 0x1dc642487868edf 0x1e6a3c3c8370f25 0x1fa400b47938f92 0x1e6e1bd8988802f) (w 0x14923cec171147d 0x2804124479f82e2 0x1cc5ac47a382e2 0x107c18982f48f4b)))) (q (q (q (w 0x1e9e2518441088e 0x1eb615182a5100d 0x5bc118822f14dd 0x1e8a3dcc2510496) (w 0x23823d1ca0b12e2 0x253c0058011002a 0x40c07f82f08f93 0x40c07f88e08fa7)) (q (w 0x1ddc51882488fe7 0x18ec3da87af158e 0x99241fc1710b0e 0x992429c2c901ee) (w 0x22263e1886b8e16 0x17c62cd83fb0be1 0x229626d84e10021 0x16b4460c1e30ca1))) (q (q (w 0x23261cf860b118b 0x128c4cb8441088e 0x8642c38b4e919b 0x10042b4837091a3) (w 0x19d40ff82e091ab 0x1c4246cc62914d2 0x23da46ec4d1099a 0x22f2472c93b0602)) (q (w 0x214a474c2d10592 0xaa43f64989845a 0x23143264a01854a 0x13841f88502918b) (w 0x206416488a69463 0x8b43d58998947f 0x259a537c2c90f57 0x1de42904aff9322))))) (q (q (q (q (w 0x9242fd8b4f8df6 0x17fc2c38171107e 0x18944f4483f907e 0x10542098a6c96b3) (w 0x2dae1f2835e94db 0x16b25b6c6e9035d 0x28b41254b6f83c2 0x1a7a516ca0b139a)) (q (w 0x18a433a469f9592 0x2dc62d985dc9593 0xdd2513c4bf144d 0x4621f0c3db07c2) (w 0x15dc2ee40ad815a 0x56c0d441198aea 0x12041ba4b7382ba 0x1c443bf859696eb))) (q (q (w 0x2dde27984308b2f 0x1cda5bcc23504c9 0x11fc51245198a32 0x2df61d185ac96f7) (w 0x20aa5bfc4e30f91 0xb2440a4b8185a2 0xcde19b836c9707 0x12c45c2c0e70881)) (q (w 0x2e261d18650970f 0x16d4312848713fd 0x289c32f865d09f2 0x2e360c882669717) (w 0x255c00580110e81 0x21c03c80a8971f 0xb5e16b865c9723 0x147a4c7c99f131d)))) (q (q (q (w 0xbbc46788e30b0e 0x18ec4a84b9385d2 0x2caa4a8c5750af6 0x2fc2204b958c3a) (w 0xe840198322972f 0x2e66073813d088a 0x10ba5cdc6210c79 0x29a25cec2ed05d2)) (q (w 0x15e42904b9f8cfa 0x2e6e14f8b9a9743 0x14925d1c5c10bf1 0x19425d2c38f0726) (w 0x19625d3c2590c1a 0x14fa5d4c57b0aee 0x16143264bab8672 0x2e862ba8ba0975b))) (q (q (w 0x18ea5c2c41b1709 0xe41784baf9596 0x5400887249763 0x106c4ed4bb38016) (w 0x2ec60b18bb0976b 0x2ede1c4838d0ee9 0xbca5dcc5c714d1 0xe344b54bbb802a)) (q (w 0x83437743898712 0x65c2a04bbd840e 0x443b14bbf8b8a 0x1d8e48a80150016) (w 0x245638a899f0cb9 0x263a209c413085d 0x2b840d5498f92fa 0x2f0631587c895c3))))))) (q (q (q (q (q (q (w 0x1962503ca070a3d 0xfdc3e44bc38b66 0xe7419143f787da 0x1c06b84410886) (w 0x2f1e316864e978b 0xe745e4c00b0645 0x1c425e5c4410886 0x2e3a25fc4c7097e)) (q (w 0x20825c7c957002a 0x1a0430c4bcd8592 0x267c2d9865e979f 0x2f4e33d89e497a3) (w 0x118e231860f0a85 0x2eee199833b1775 0x252c00a80110eb5 0x1c544be826497ab))) (q (q (w 0xfe4187837297af 0x2f6e037837097b3 0xdba5eec3ef06e1 0xe125efca09064e) (w 0xbdc17981671536 0x14fc0fe819c97c3 0x1e45ec4be38a86 0x1bc202837097b3)) (q (w 0x2f9e4e7843697cb 0x2fa61b88a090819 0xdc25f5c5150c29 0x14525f6cbe90782) (w 0xb41b545158b02 0x35c2214bef86e2 0x2fc60ff85d081af 0x2f4a5f9cac914d2)))) (q (q (q (w 0x11bc3194b899712 0x2fde21182f497eb 0x4f2193c32706d9 0x12b44cd4bf9811a) (w 0xf0c2e94bfb8b3e 0xbf42c8851e97fb 0x2ffe5ce88c28b23 0x30063bd8a23085d)) (q (w 0x2062601c1471055 0xd5c45f4c058602 0x116a603c2eb05d2 0x14e42a04c0989c6) (w 0x302e32b853f0a73 0x14dc606c3c90691 0xf1c22c8346981f 0xa54319445980b2))) (q (q (w 0xc440c442958cce 0x30461f5850a8ccf 0x2caa609c7370f75 0x25260ac7bb12fe) (w 0x76401783a50262 0x28d2017c0a1014e 0x193204ac5870c3a 0x128c22341318d16)) (q (w 0x28d62cc864c83b3 0x197a60bc5291189 0x1e442f04c198f82 0x307651184349837) (w 0x2cd2607cc0f0ce1 0x166c2994b35809e 0x308606387ea983f 0x18fa611c5fd089d))))) (q (q (q (q (w 0x281e1528587140e 0x1eea612c10708b9 0x67a539c61d14e6 0x67e02d81fd0a7a) (w 0xd2229ec07305e9 0x108c22f845d078e 0x199e1898666984f 0xc2634b87210611)) (q (w 0x1c862ce81810a59 0x15023a5c3010e95 0x306216ec53f05ba 0x144c2964c19951e) (w 0x152c289852a9853 0x199e33384469857 0x30b62a5851305b9 0x16d419583b70779))) (q (q (w 0x10fa1dbc99f12f2 0xc4421f43bd8836 0x30c63d08432985f 0x1852619c4010a15) (w 0x8b41254c358a26 0x30e60a78814986f 0x1cda61dc2a5107d 0x239c47187030c3a)) (q (w 0x141c341868904ca 0x20541648c391196 0xbbc176845d01d6 0x8b4238847708f2) (w 0xdc2204c3d9146 0xa0c4434c3f887e 0x205261ecc3d1883 0x27342174c43828e)))) (q (q (q (w 0x2e762448b9c988b 0x311e269899108a9 0x312626182cb1321 0xf9446d855111a5) (w 0x1cbc17482eb06ae 0x114407b88149897 0x313e17682eb189b 0x155c2b080b917d5)) (q (w 0x11e423d86190506 0x1d54625861897d7 0xbac5f588bf189a 0x30f446382ed11ae) (w 0x141c4654beb9146 0x2fae238847717d6 0x2ade1728ab70cb5 0x1e6438b87bb0f52))) (q (q (w 0xbb411682a50e6e 0x30f6165861d05de 0x310646d88e31882 0x1a0c346868911ce) (w 0x313661c88ca9897 0x2fae4518beb1896 0x1fc2628c5b31859 0x28541254c439886)) (q (w 0x394189844698a7 0x315e15187f098ab 0x316634584070a11 0x26925f5cbeb11bd) (w 0x313a4d2c2ed05d6 0xcd429f4c4f92f2 0x17043384c5b8b96 0xa943cc8a9e98bb)))))) (q (q (q (q (q (w 0x2a7e17782ed045a 0x1f4262fc08f1319 0xfac2824c618296 0xbac6234c6389ba) (w 0x19da623c0f705da 0x319e2e38c6589c2 0x31a600a800b05cd 0x2c1c1254c6b87e2)) (q (w 0x31b618a836c960f 0x2a22637c0c70495 0x61a638c2ef05d2 0x172c2a34c7383c2) (w 0x31ae1fd8c6a98eb 0xdba63bc3110885 0x12c43294c798672 0x21ae435875898f7))) (q (q (w 0x234a63ecac70495 0x186c3cc4c7f8aae 0x452640c2ef05da 0x9e06c813d004e) (w 0x12ac328862d0249 0x232c08f898b0d12 0x262e46f8beb1872 0x1df2641c3f30a15)) (q (w 0x321e1268c85958e 0x322622e83c708bd 0x2d405d88d7002a 0x1a2433d84ea9917) (w 0x11741bb8651191b 0x13aa647c0b50176 0x323c25383a317a6 0xddc05a80bb08ba)))) (q (q (q (w 0x12ac6214c8b9916 0x205261ccc391196 0x19ec4738c43988e 0x231c5c18c390ca2) (w 0x1bd41254b839916 0xb2c6214c398f32 0x1974509851e9887 0x19542c285a5119e)) (q (w 0x12ec26e8015094e 0x1a2462188c708ba 0x2ec17782e911ae 0x239c62682cb016a) (w 0x2e0e5c1861b0c52 0x2b22623cabb119d 0x155c30c4c8b8cf6 0xbb40638b06991f))) (q (q (w 0x2a3c4d24b0785d2 0x221c11688530e12 0xa3c40a8121056e 0x85437081ae934b) (w 0x233c46d87a302e2 0xd9c613854b0aa2 0x18621b3c05f05d2 0xa144348367191a)) (q (w 0xa6c15b8887022a 0x117422f83c70162 0x231c09080b50176 0x262c5c1828f134a) (w 0x48646f8beb1146 0xd9e220839d0885 0x262e19c85571411 0x142c4d2c8d718d5))))) (q (q (q (q (w 0xa6414986749707 0x11fc4d285048533 0x221c61e8a9f11b6 0x266254fc61d0506) (w 0x231c16480f714c6 0xbb417584df102a 0x304c3724a638976 0x12ec53188e70c3a)) (q (w 0x298e11682ef05da 0x233c30c854b11a5 0x1a0c5c188db107e 0xa945318a9f11ce) (w 0xa141418869110e 0x4844718beb1146 0x1862090c8df189a 0xb2c32d4a638aa2))) (q (q (w 0x2e0e2a58618953f 0x18e41ea847f0a09 0x1de43c687b10bc6 0x233c2c38b9312e2) (w 0x12842234beb91c6 0x31c40b88c86984f 0x116c02c845c98d7 0x323623b8124990f)) (q (w 0x6bc648c05f0229 0x1df405f86e9042a 0x8b4544817118d6 0xba40828283110e) (w 0x236c09088a305de 0x233c2ac88690aa2 0xd042304c6b8a96 0x31ae63588d28683)))) (q (q (q (w 0x174a649c41b190d 0x150c29f8199079a 0xf042108010992b 0xdc4504845f08c2) (w 0x1862504c04f00ae 0x41422f4c978d1a 0x325264cc3450c1e 0x15c5a38461192e)) (q (w 0x1b925a3c3450a86 0x1a1c4718b9d0f6e 0x106c25d86191186 0x1704473845f08c2) (w 0x19a430c47b78a7e 0x232c3db8461192a 0x150c29f8057168e 0x31ac46983451932))) (q (q (w 0xb823dbc1211146 0x11ec33886750b9a 0x4840068299024a 0xff463042998d06) (w 0x205408f84a90a1a 0x3446b8477114a 0x47e09082990d06 0x14bc14cc5a9030d)) (q (w 0x47e08f8c4c902b 0x233c4438c7110d1 0x16cc6168283050a 0x25c43e082cb0cbe) (w 0x29ec2618751151e 0x31025cec2ed05d6 0x2e7446586890d1a 0x12c45ff4b9d91ce))))))))) (q (q (q (q (q (q (q (q (w 0xe8c2d681bf0246 0x1944327847f08e2 0x320451182490536 0x1df43b9877b158e) (w 0x21a446781711512 0xba430c85590a96 0x238a091c22d05de 0xa0c4438123187a)) (q (w 0x298c46d41238bae 0x47c4738b9d0246 0x231c090800d1146 0xb2c132411f8f6e) (w 0x14b2091c22d0243 0x17ac28647b784ae 0x7642948618973b 0x2fc433a4529932e))) (q (q (w 0x47c4694bf18ce2 0x30f606e8a04823f 0x11c42204c418836 0x310c4734c6188f2) (w 0x31ae3058c869887 0x1952638c4ab0a0d 0x8b439b4c999682 0x47e08f88de9937)) (q (w 0x1412519c4771465 0x12945ff4c9d87ea 0x444d24bff88fe 0x327e1888446934b) (w 0x108c05e4ca181c2 0x2f608080d10472 0x31a2068c41f0881 0x16645e34c698022)))) (q (q (q (w 0xfc446b89a4978f 0x235e46b8c68934b 0x13741a0c1050681 0x328e05f811498d3) (w 0x31da652c1e50b5d 0x13645144ca7883e 0x32ae0758c909953 0x235a629cc530865)) (q (w 0x11f2656c4d909ba 0x2c1a657c4db0c5e 0xe542864b07855a 0x10fc305864c9963) (w 0xdb2659c3950732 0x8b45834cb580fa 0x238c3f88283110e 0x2ac61538ab08fe3))) (q (q (w 0x92462b8bff0a19 0x1df43bd8ac71446 0x221c1168a8902e2 0x234c2a588cf0506) (w 0x237c45182ef05d2 0x233c1428868919f 0x233e46f861911be 0x2c1e10c83e90bc1)) (q (w 0x233a5ffc1e30b5d 0x233e45188df1896 0x228a62bc421190d 0x1ca46034c4f989e) (w 0x315c46383d5189e 0x34c1734c07919e 0x125420e8c3f0882 0x11fc24c87f085cf))))) (q (q (q (q (w 0x228c62585068fe3 0xb9c46187f111be 0x18d446f88a3180e 0x31fc625861885cf) (w 0xb9e46f88a305ce 0x6b40c6854711a5 0x1941ac87330dd2 0x236c45f87d1042e)) (q (w 0xfac1f983c3077e 0xbac17388d7134a 0xb9e46783d505d2 0x6344698a7f1725) (w 0x1cac3748971035a 0x85c03283590e66 0xefc46d88bf0fa2 0x235c4d283eb07e6))) (q (q (w 0x18d41ea82e905d6 0x12543f888c2980f 0xb9c304860f08fa 0x233c6038635023e) (w 0x311a08fc8a311be 0x6b40c688d314fe 0x1ccc39586e9139a 0x1f4410b806506b2)) (q (w 0xfcc1df88db117e 0x230c46b89a507d6 0xbac23f84a3092e 0x141c1ea82e905da) (w 0x47c4718689119e 0x136c621411f91be 0x32b41e088c711ae 0x47e46788a3023e)))) (q (q (q (w 0x21a4173c28511bd 0x97c4c7411f823e 0x18a44738c8104ba 0x2e4c1cc83970c9a) (w 0x25c40d688d31856 0x1ccc39587290dd2 0x21a4032821706b2 0xba417584bb05ce)) (q (w 0xe541ea88df1146 0x236c1fa88bf0732 0x47c1fe87d107f6 0x47c1cb8507119e) (w 0x30ac5f5425d919e 0x238c30e821911a6 0x1a0c34484ff11ce 0xff446d87d104ba))) (q (q (w 0x47c1ca83fb0732 0x178208fc8df119e 0xa9431f425d842a 0xb9e152824884bf) (w 0x150a176c42313b5 0x155c19c8be31412 0x1bc23e8c51308fb 0x23405447f181ba)) (q (w 0x6842b743ff87fe 0x22fe19a83709147 0x45208fc11f1899 0x38437848c380e6) (w 0x235e0c681ac919f 0x14aa46dc42108b9 0x183c471c52f18e6 0x263e13f88de91cf)))))) (q (q (q (q (q (w 0x329a4d2c40106e5 0xafc1724a0981a6 0x147c23f8bac9727 0x2fae251843e975b) (w 0xb92603c37b09d5 0x2ee2621c2bf040a 0x1b6c0ca4bb989c2 0x263e4c7811e988f)) (q (w 0x1cf2625c1df030d 0x240c008800b002a 0x11741a28bf69207 0x23409a4bf788c2) (w 0x13cc5354c4d8952 0x313e165861d14a6 0xdd2639c1f70ba5 0x151263fc39308ce))) (q (q (w 0xb644ff4c818b82 0xe40c34ca785aa 0x14b429581dd195b 0x27ec3268609196f) (w 0x1f1a65cc6870b32 0x1a9a65dc157029e 0x32a265ec0c30192 0x42654c4970842)) (q (w 0x2bc265fc3eb07ea 0xa340e34cc185be 0x330e328864d03c6 0x2f564a5800b17a9) (w 0x18ec01086a718fd 0x31fe124863d0496 0x1182604c4211811 0x12844f04cc5820e)))) (q (q (q (w 0x3e45c6817893c3 0x1bbc37686a30daa 0x9240e8863e971b 0x7464bf8a0b0556) (w 0x18fe0dd81c30579 0xb9e0ad815f05cd 0x331e3848a8f12cd 0x202a664c99901ee)) (q (w 0x32440d34ccb829e 0x85452d87070d32 0xa1413f88311072 0x21840ad815f02ba) (w 0x211c346868310aa 0x20d2648c0bf1996 0x53c4234ccb8506 0x282c173885d0d12))) (q (q (w 0x20e416482690e06 0x3ac405815d04fe 0x2dca423cc911996 0x137c6624c91842a) (w 0x333618085229997 0x2c52667c4bb089d 0x128c4674b15832e 0x21362a8884c99a3)) (q (w 0x2162669c5c115e1 0xa6c3294cd58506 0x144c5d54cd78b0a 0xb2c382865a9757) (w 0x336e1cf832099b3 0xd1a66ec7bb13d1 0x282c1734cdf8792 0x2f3a173ccd5106a))))) (q (q (q (q (w 0x324442a4ce1909a 0x2164142883119c2 0x335441a8a9710c2 0xb9c38188390dc2) (w 0x9fc42c42e782ba 0xe6429542e785ce 0x202e3eb880a90c3 0x922670c5c11815)) (q (w 0xa6c5124ce3958e 0xe9c0f285ac944b 0x339e30c885899cb 0x324436f897d1015) (w 0x20c4673884d10aa 0x20d442c815d050a 0x9fc41c415d99aa 0x9320aec85902ba))) (q (q (w 0x20d40ad815f108e 0x1a645b9415b99aa 0x215410a815b0df6 0x56c142883082b7) (w 0x217442c815d0d0e 0x12ac328415b85ce 0x57e041811482bb 0x1cda173c3c10a19)) (q (w 0x285421843c18c46 0x20c62a88ce09017 0x20d630e87b50c79 0x92241cc32906dd) (w 0x141a423c6990df6 0x404176484d89be 0x215620d89ac85db 0x326242cc0390641)))) (q (q (q (w 0x101c285485d894e 0x2dce1fd850c935b 0x1102648c3a10645 0x17c6514c99894a) (w 0x58617781609947 0x3292177c2ef0e69 0x19f46694735874e 0x28c63428a30994b)) (q (w 0x1e6a659c3971965 0x18a45c4479b8936 0x165e2ba85969713 0x8a21dbc4cf076d) (w 0x13b2113c2270376 0x2f12114c4e906fe 0x19ec5c444e9883e 0x2e261c58bb689db))) (q (q (w 0xe225dbc55d1971 0xf641db4389891a 0xdbc01b8bde876f 0x32f45ba842e978b) (w 0xf741eb806114da 0x56c064835706b6 0x1204243837494db 0x32e6672813c96eb)) (q (w 0x5dc1264cd38caa 0x29f653e842e99ab 0xc22670c4110602 0x19fc534430982b6) (w 0x10c450a825099cb 0x1934327847f0536 0x4ec003812499cf 0xb72674cb690312))))))) (q (q (q (q (q (q (w 0x127c5014ceb8b86 0xe7442c4ced8c56 0x10cc65e8b7490b3 0x148a677c15b1576) (w 0x2eca642c24d190a 0x18a430a4bb39266 0x125c2538bb299e3 0x78c6618b6299e7)) (q (w 0x2ecc26d8a690b92 0x33cc4f6864d0b3e 0x18a442589331772 0x33d626f89ac9773) (w 0x1d0267bc4ab19a5 0x3a267cc1050202 0x135a67dc00d000a 0x10ba386c70d0ec2))) (q (q (w 0x25fc4e6848d1582 0x2b060f585be8ec3 0x56c34b86bf0195 0x2a8c1d7835c8197) (w 0x131448e4cfd8656 0x130c41744c98992 0x1512264c4c9103a 0x198c30a4cff8b9a)) (q (w 0x134c16d8a3c8cc7 0x54c3f34d0181ee 0x5343e241538f8e 0x2a620a4c1530292) (w 0x313a0a6c5470afe 0x141a0a9c22d054a 0x19ec53442e785ce 0x3c407c80ca9533)))) (q (q (q (w 0x313e25586528197 0x7ae0f481eb0bc1 0x340e1f584e10a11 0xb2c1168bd705c9) (w 0x98c02280fc97af 0x16c23040fd84ca 0x1442304d0580ae 0x297c32f404d809a)) (q (w 0xe442c589fe94bf 0xe460ad85230a42 0xc9a683c339159d 0x1962684c00500de) (w 0xcba685c6230996 0x133c4ff4d0d8e4e 0xb92687c15b0996 0x2a688c7b50e3a))) (q (q (w 0x1862689c3fd07e6 0x56c0f64d158d0e 0x2e2e0ad8b8a83db 0x1a5a3dcc15b0f71) (w 0x56c001469782b6 0x1a6e0ad869a8007 0x1a72353c15b0d4d 0x56c351469d82b6)) (q (w 0x1bbe0ad86ee8d47 0x1bb21ddc15b0775 0x56c0dc46ed82b6 0x27fe0ad89fe8373) (w 0x329a5dec15b1779 0x56c63f4ca782b6 0x32f60ad8cbc98ff 0x147a0adc15b1719))))) (q (q (q (q (w 0x241217ec9ff05fa 0x25025c6c9090d0e 0x3644704d178b6a 0x1b740c94d19819e) (w 0x11b42754d1b8d46 0x2eae2a68baa89d7 0x1e1268ec6a30ddd 0xed419685bd0d3a)) (q (w 0x3d4227478594f6 0x348665e83749a3f 0x1b5a35bc6970d6d 0x297a691c1790d46) (w 0xf942f04d2587ca 0x34a6261865e9a4f 0x5400580110ee1 0x1a9c1ba4925924a))) (q (q (w 0xf5c19583569a57 0x34b60b8824c87af 0x294652885ff0d69 0x78e0f281e30279) (w 0x796082804d0229 0x414682804d138d 0x1bcc3ae8490809b 0x92c0108d228923)) (q (w 0x32f4177475d8492 0x1a6c07d49c7865a 0x6ec0e182ba81f7 0xe8c1cc85049a0b) (w 0x31be1518c6e9a47 0x111a697c2fb1a55 0x6ba698c31301be 0x160c32746e38dc6)))) (q (q (q (w 0x1441a3457d8afa 0x34d62a485409a67 0x14fa69bc171035d 0x16042bf854100b6) (w 0x1ce438f832e9a73 0x15f62be89528e3f 0x27fa4a9c23f0c29 0x2a343ca4d3b8b1e)) (q (w 0x8b442381ae9a7b 0x1a9c686484782e2 0x14b4656852a9a1b 0x36406782f2995b) (w 0xa942be4d3f822a 0x106c5f5457d8536 0x128c20d8c3e9a83 0x73c0e985209a87))) (q (q (w 0xcc01b898c83a7 0x27664ec82e49a8b 0x24ca6a3c08106e1 0x1a2499c24902e2) (w 0x120c31c46b78d6e 0x128c2864d498c3e 0x353667187c29a97 0x6726a7c3bb0f11)) (q (w 0x7142bf85411a72 0x9fc142893f0b02 0x160635186dc838b 0x13e225fc4bf14d5) (w 0xd5a69cc3e50986 0x12da56ec51f15ba 0x354621f844301ba 0x354e0e28551127d)))))) (q (q (q (q (q (w 0x139c5f84d559296 0x162c2c489fe9aaf 0x22264c988889ab3 0x2aea6adc6e51322) (w 0x357631c8abd957a 0xb926afc3df0bc5 0x5c41244d618536 0x24fc2a589329ac7)) (q (w 0x24ce17287171416 0x226410a857d045a 0xa1414188b510f6 0x19cc15f8d5504fe) (w 0x185c2bf858312ae 0x3444595457f838a 0x24fe4f582e48b07 0x354c4a582151265))) (q (q (w 0x2264165857d045a 0xa1414188b510f6 0x71430b857f04fe 0x15f61808432838b) (w 0x104a2bfc035030d 0x21ee18084138906 0x226601080ab1a39 0x22d62c48b890bc5)) (q (w 0x1412499c5b50bc1 0x64434e494b8806 0x8542f149578dda 0x354e10a82e49713) (w 0xa9c6aac21105c9 0x359e0dc86d89acb 0xb143774d698326 0x10443b04d6b859e)))) (q (q (q (w 0x9440b687b89adb 0x7160e2894e9adf 0x214a4a7c0e515f5 0x264e26280f71326) (w 0x2bee17281a31509 0xe07e80030d85 0x272a361c1910d45 0x35c655d89cb8602)) (q (w 0x2b226b9c0c90d39 0x1d7c2494d758cfe 0x21ec19744938e1e 0xcbe353872706ea) (w 0x6ac0d781e90329 0x27342088b768e1f 0x1d7e02481aa8e4f 0x18ea5bbc18d0a85))) (q (q (w 0xa8c1284d778c42 0x2bae1828aea9af3 0x1bba6bdc2e315d1 0xcac6954d7d8466) (w 0x311c3764d7f8606 0x1a60ab8068988f 0x6ba144c2890f31 0x1e626c0c01b0042)) (q (w 0x176a6c1c57b0af2 0x9421d6c3ad076a 0xb5a6c2c16d0542 0x188c1ba42d78c4a) (w 0xed632f865d076a 0x35fc4e386230f31 0x30c208830105f6 0x36262db865e9b0f))))) (q (q (q (q (w 0x5c4116816d1305 0x1a9c19782ee9307 0x15242e08b5c9b17 0x58638881609b1b) (w 0x82610782090dd9 0x363e24684830e71 0xb0e16182cd0dd9 0x10c4219838f0611)) (q (w 0xc263258530859b 0x192e41684ab0fcd 0x18e2130c26105c9 0xcb46bf46398bfe) (w 0x3d465e4d7f85f6 0xbec6bf837508a2 0x2e3a6c8c0c30822 0x12ac4fb4d938c56))) (q (q (w 0x10e021875e9b2b 0x1144022803f0355 0xa6c5c940438086 0x2e4e0188c4a8ebf) (w 0x170469a4d978a62 0x1841ad4d358a26 0x1b3c0ac4d99865a 0x17346724d9b8dde)) (q (w 0x367e2a4852a9b3b 0x61a5bcc0f116f1 0x144c6cf4da18b4e 0x71e0e281c69b3f) (w 0x29d251dc1c51475 0x7145434a75838a 0x29c60e28a70950f 0x2a16fc1c505bd)))) (q (q (q (w 0x714008400b838a 0x560e280148023 0x2f2a452c1c51149 0x7145e44bcb838a) (w 0x2eee0e28bba9793 0x11f2661c1c51985 0x714660447d838a 0x1f460e287d09983)) (q (w 0x344a65fc1c5197d 0x8cc3cc41c5838a 0xa2611982889a27 0x3ee4c780ab01f5) (w 0x1e1a689c6211a25 0xecc3864da38016 0x27fc169870c9b4b 0x543b642d3994e))) (q (q (w 0x19fc2834ca78016 0x36a600a873e9b4f 0xfd41f58cbf0016 0xfd41f58b8e9b57) (w 0x54008876e9b5b 0x18243384daf8016 0xecc1d783569b63 0x20c2b489a4875f)) (q (w 0x36d60088da29b67 0x26644564db7802a 0x2c00a85109b73 0xee043803a9b77) (w 0x36a26dec5ff0491 0xb926d4c00b0022 0x72e124875d0396 0x1d7614e82a10ddd)))))))) (q (q (q (q (q (q (q (w 0x23526decdbd0c79 0xcb422848d58106 0x37060a3880e9b7f 0x20ba6e1c1471041) (w 0x2342d64dc590a6 0x371e09e86530116 0x20e6075883908a1 0x36fa638c67f18e1)) (q (w 0x8b46e24dc981f2 0x372e54389bc9b8b 0x1f326e6c5870a49 0x19fc6e54dcf8296) (w 0x33c06c87709b97 0x1d9465e84329ba3 0x119c38684d7071e 0x1d9607a8dbe89af))) (q (q (w 0x3ea264c4490991 0xf342734dbf8192 0x5a6e9cac915e2 0x375600580150022) (w 0x5d615081750491 0x1f8a6ebcd9d1b95 0xb1c5424dd98296 0x375a560c5bf1582)) (q (w 0x2c1c0ac4dd78956 0x36ee0088dba9bb7 0x34ba653c011194d 0x134c40f4d2f8606) (w 0x377e2db865a9bbb 0x363a1e0c2ef0781 0x10bc06180c90d3a 0x32468e4de18866)))) (q (q (q (w 0xbbc39b4d1d8186 0x379617182509bc7 0xf026f3c3ad1a19 0xc0c1808d2f0d4e) (w 0x378e3538de28783 0x22526f4c2970a81 0x13144154deb8ab2 0x37be0aa80169bdb)) (q (w 0xdb21c0c3811121 0x24a26f8c3f5061e 0x20aa6f9c80502aa 0xe3c2494df589a6) (w 0x37e660188049bef 0x5726fdc67b1379 0x5f4572415d8d12 0x37fe24c87c89bfb))) (q (q (w 0x38061f983fd0f91 0x138426d84a90f91 0x38160a7882a9c07 0x5544024e079252) (w 0x382e203850c9c13 0x1c44704e0d8d16 0x130c62489669c1f 0x384e0a388049c23)) (q (w 0x71a70ac0f71055 0xdec2774e178b4e 0x2af655e863c9c33 0x25e44cf8d011059) (w 0x201c0a3882c9c37 0x2b2e5658a409c3b 0x14bc296839f0b5d 0x38860a788209c3f))))) (q (q (q (q (w 0x55448f4e23923e 0x5544564e258ffa 0x38a60aa87f49c4f 0xdec1cc84ef0a05) (w 0x38ae462864d06ee 0x2f4a716c1570fb9 0x148a2d6c4ed0b5a 0x16cc2a04c019802)) (q (w 0x38c60aa88029c5f 0x2aec4e7c9cf1a71 0x1fd40a388189c67 0x34e44df8a7a9c6b) (w 0x14b401b8cda937f 0x163469d40378a5e 0x1264254801499b7 0x1e863d0842e9a77))) (q (q (w 0x1e8451185fb0735 0x20421cdc587085e 0x1ca41eb4e3793ea 0x2eb42174e39876e) (w 0xb2c4d4882a975b 0xa0271dc8b91353 0xec42ee4e3d8342 0x2d5441543b18bc6)) (q (w 0xcb45864e3f8822 0xb244084b0d9b92 0x390e34186189c83 0x3392722c32114e1) (w 0x12a46ff4e478b96 0x136c27087c89bff 0x126469d8db49c93 0x125c2538db69b6b)))) (q (q (q (w 0x2a3c6e48de09c97 0x1c0c38484cf139a 0x8b4165826515fe 0x1a1471f89609c9b) (w 0x393e0bb8a1a9c7f 0x363c1ba869d197a 0x2a8a728c483091a 0x133c19586e513be)) (q (w 0x3c407c8e5113bf 0x39362088e4c9ca7 0x394e18084111ca5 0x23cc55e8e3f141a) (w 0x187415288df0822 0x99271fc68512c2 0x8b41658329096a 0x38f42088a0d11aa))) (q (q (w 0xbe405f8c52896b 0x28346d9815f045a 0x104425a80eb1cab 0x38fc3428961054a) (w 0x362a25ac9371c7a 0x147c1d6832d0186 0x1ddc3c884510866 0x1ebc3d8897913ba)) (q (w 0x2a9c59581770f52 0x161c4b7848d0602 0xcb41974aa78822 0x288c3c68451075a) (w 0x1dcc3bd897112f2 0x30c428f80c30192 0x25bc2468aa70bf6 0xcbe2c384110602)))))) (q (q (q (q (q (w 0x12406180c91bcd 0x1e44133824b08a2 0x1ec43858ac712f2 0x104459587b50f52) (w 0xb4a133c22d0b0e 0x11444b382c7075a 0x1e34553c26502ea 0x25c43858ac712f2)) (q (w 0x147c246877d0ee6 0x8b42c38411140e 0xcbc133861f0bf6 0x1e445534c31854a) (w 0x1ec43858ac712f2 0x8b420887b50f52 0x259c1d6870c954f 0x1bec4bc879108a2))) (q (q (w 0x10b4537824b0dea 0x30c41828aa704be 0x104419782670c3e 0x99e1168587054a) (w 0x1ae467e88d100cd 0x1a6c1cd8e5111e6 0x2fc064851d02be 0x299c3c8824b0492)) (q (w 0x1ec456389790f32 0x2cac3da87a90f5e 0x104415288df0342 0x99a033ce3d045a) (w 0x237c2788a0d1c2a 0x1a3c133ce3d0cae 0x257c49b84b512b2 0x12d6194844c865f)))) (q (q (q (w 0xdbc1b983bf0695 0xcbe142832e8a3b 0x1f8235cc5d915ed 0xfd43e4470d8296) (w 0x132c0b087368f63 0x2bfc38182fb099e 0x8b420882651c9a 0x72a506c2cb0c3a)) (q (w 0x282c54787150eca 0x30c381870912fa 0x104453788530592 0xb1c0ad4aa7845a) (w 0x74413282491736 0x1d443858ac712fe 0x56e11682a50eb2 0x72e38e8ac70395))) (q (q (w 0x37845ab84831a5d 0x277c0e5874d0f6a 0xb2c50680f901e2 0x74611682a50822) (w 0x20aa4e2c9c50f1d 0x145c0d088f3154e 0x38f445c82a511be 0x1cdc6b68160941b)) (q (w 0x2bfc38184cf0996 0x104430e82cb04ca 0x1b5c0bc4161845a 0x9244b38d6511ba) (w 0x25f45058a8f0e2a 0x214c16487030e12 0x145c0d080c91056 0x8b44af82a511be))))) (q (q (q (q (w 0x259a36bc95901d6 0x1bd44bc84511b4a 0x120c36b8a6f0496 0xa9446f8411091a) (w 0x2a9e075822d12be 0x20e412f82f90ded 0x1b5c041815b0b1a 0x2a9c34f80c30192)) (q (w 0x5844b0868512b2 0x145c278841101d6 0x38f445c82a511be 0x257c13e8a0d0ac6) (w 0x3954347415b865e 0x38f415284110cae 0xcbc4af827d141a 0xecc26b483982b6))) (q (q (w 0x25e4511845112ce 0x238437a86fd007a 0x33c537869f0496 0x10440af80bf01b2) (w 0x201415288df09e2 0x20e470a822d0d6a 0x9f445c8a0d02b6 0x56e1978e3d12be)) (q (w 0xcbe65e82ef0c0d 0x1ed43e18717156d 0x3c412581cb1416 0xa9411682cb01f2) (w 0xa140ad44d78c3a 0x57e05f815e82b7 0x18ea0adc15b1c0d 0x25fc39b82490a36)))) (q (q (q (w 0x394c55e451b9416 0x20e60a788228d6b 0x24aa0adc28502b5 0x28546374a0d9612) (w 0x2ade1648cc8942b 0x16d44ff4b9b898a 0x33f61e5836c9863 0x35b6246848313fd)) (q (w 0x34321cdc3010735 0x35fc6f04d8b8b6a 0x27343a9844d0656 0x3d43dd87bd0906) (w 0x2d8426989a301de 0x146c3814b5596aa 0xa94208816104ca 0x586165822d0c3a))) (q (q (w 0xa9420886b503a1 0x19c26b41d18c3a 0x23cc0af8e5512b2 0x3ac07880f903a2) (w 0x187413e88b902c2 0xa9446f81a10822 0x19e4948e3d12be 0x2a3c6c887651bc1)) (q (w 0x1c2426884cd139a 0xb244cc8cc90e06 0x20ac152841114de 0x257c46f8e3d02c3) (w 0x285452e41d19172 0x235451d8db289af 0x28e412f451b8802 0x20ac2c682c91332))))))) (q (q (q (q (q (q (w 0x24dc553869f0dae 0x23cc28d895904ce 0x2584152815b03a2 0x257c13e88b900ce) (w 0x582033c9291c7a 0x9f445c815b91be 0x20aa0b0ce3d12be 0x584479815f14de)) (q (w 0xa9413e88b900ce 0x19e7028e3d12be 0x314a0afc4db0f91 0x143c41841618602) (w 0x99e5058c6e83a3 0x214a033c28500cd 0x20a228dc9a71522 0x1b246ed46b5898a))) (q (q (w 0x372468d86970b6e 0x25e43c88a9716f2 0x1d0c3a482a30e16 0x10cc62981770e9a) (w 0x8b418084111436 0x2582364c9f50596 0x2e6c41546d79352 0x269e0a7892891ab)) (q (w 0x1c0a46ac8d51251 0x94219426784ce 0x282c4e6824d059a 0x26a66638852804b) (w 0x189c28c4a15898a 0xa7438885e3085e 0xb9445a84f509e6 0x25f43c88715139a)))) (q (q (q (w 0x13d611682650e0e 0xb041638aeb13fd 0x282c4e6817509ea 0x214c41542c1845a) (w 0x285228cc70309eb 0x1acc172462781ee 0x1e442db8dda8d67 0x27a453587bf1a36)) (q (w 0x1b3634e86cd0596 0x1c0c3c68ac10bb5 0xdd42c483050eea 0x176e3c48b7507c2) (w 0x259a183c3071c9d 0x37dc218486b90d6 0x1a8c6b548b58866 0x51c6388804942b))) (q (q (w 0x19c6fa89611056 0x1f22033c9290976 0x22e250dc497094e 0x37b40334a399c2a) (w 0x29760a5882a80cf 0x9f445c822d1351 0x19e0338e3d1056 0x26a64948b1f11e5)) (q (w 0x19e033827d1471 0x372a51cccbd16e9 0x172c4a14a6b8956 0x4f2548c4e119ca) (w 0x202c6374aa78536 0x11fc2558805018e 0x2b0614280669017 0x30b2575c70b0245))))) (q (q (q (q (w 0x189c4174c71852e 0x364613f88b0998f 0xd5c21783df0925 0xbba6d2c7430e52) (w 0xc0c1808db38d4e 0x2eb2181cc531872 0x355a61cc9cd12e2 0x314e462837706f6)) (q (w 0x20226e4ca870ca1 0x8b46634dcb818e 0x2f0e5e182dc998f 0x260a573c16b15cd) (w 0x2abc227498382de 0x5c41808a18955f 0x1c2c14489829bb7 0x289a144c74d0e86))) (q (q (w 0x10bc1e08d2f0f76 0x285c2184de196ea 0x5bc6d98288942f 0x1d34563824b049a) (w 0x16143cf4289845a 0x36ce23f842d0caa 0x2bb60c8832d15d9 0x379e4588c8f114d)) (q (w 0x2cfa6f6c0471b15 0x273c2184b3f80ca 0x157449749cf8822 0x1945624df78aa2) (w 0x19cc1e68ac89c2b 0xa4430a4ac98c52 0x38ce2088e328523 0x287a66fccdf17c5)))) (q (q (q (w 0x376e6ed8e3f8c06 0x6ac194818d14fd 0x1bec4bc8699089a 0x1b6c10441ab8dea) (w 0x376a104c70f035e 0x34ba36dc1710602 0xb6c43542e985d2 0x1de43ce4ddb89a6)) (q (w 0x39363a68749158e 0x1862727cac704a1 0x2da456b4e518ac2 0x2da60ee818695af) (w 0x394e1ad897b1545 0x14ac01886470279 0x3dc6ed4e558a5e 0x3e40c88aae9bb7))) (q (q (w 0xeb61d6871e955f 0x27fa6edc22d1bb5 0x36472a4e578b6e 0x36842974e55862a) (w 0x1cc4704da18a56 0x396e02b85429cb3 0x25c42188b7b0f39 0x150a3ceca0b139a)) (q (w 0x4439d4b7b9bd2 0x2a0272ec0150016 0xed453d4a81861a 0x24a46ca8df89cbf) (w 0x71a6cacc8f1c0a 0xb742e285c3070a 0x1684304862b0c5a 0x170c5c74e618b3e)))))) (q (q (q (q (q (w 0x16840e34e638b82 0x18243168bbf0caa 0x39843284bbf8ca2 0x23ca732c47f0caa) (w 0x23ca6cacd950c32 0x36566ca85510aa6 0x399e2d081d70be5 0x39a6343868b1c0d)) (q (w 0x1bd44bc899f1cbd 0x1044183824d0d4e 0xb2c57f80f1045a 0x1f472c4e5f8986) (w 0x36567348d949cb3 0x251a734cae90499 0x15944774e6b979e 0x39342184e6b9cd6))) (q (q (w 0x24840ae87fe9cdb 0xae42e48cc09cdf 0x376c41145c9950e 0x9fc7358e719162) (w 0x250c6ca88951b2a 0x157430c4d959b2a 0x32b40ea852c9cd7 0x18ac24f86529ce7)) (q (w 0x1d0c4cf86589ceb 0x189c4074e778b66 0x37da313c867045a 0x1d2a73cc4110db6) (w 0x2e6c410474b82e2 0x104436d8e7b915e 0x3984515874a9cfb 0xb7273fc6870b0a)))) (q (q (q (w 0x18243158a111cc6 0x39fc4f2864f1012 0x31c34384111cf6 0x11fc4de4e639cfa) (w 0x39ec208874b128e 0x251a4dec6870b0a 0x398c4dec9bd13ca 0x8b445949e58d0e)) (q (w 0xf5c6cc824919de 0x1dec3958ac71446 0xc0429287a30efa 0x398e08f841102e2) (w 0x2b1c60086030491 0x33bc353874d16ea 0x15d439583d71b32 0x5c41808e630f46))) (q (q (w 0x30c064811f0822 0x39f414d8e7b1803 0x27942a889bc9cc7 0xb724dec6871cc6) (w 0x182430d8abb1cee 0x39fc32a864f08fe 0xf5c0f649e58d0e 0x267c6c18ab30c36)) (q (w 0x11fc3b9877b0ca2 0x130c208874b0a4a 0x27a26c1c30102e2 0x2aec4588743133e) (w 0x1954327847f0c36 0x27946c1cd830b0a 0x1b6c60082450542 0x130c34385d70822))))) (q (q (q (q (w 0x1044144899c93cb 0x197c0c787849cef 0x1c2c4bc899f14b6 0x32f46f0874d0e86) (w 0x2ecc1d58e770192 0x3984328847f093e 0x2abc16589310bae 0x284420884c3045a)) (q (w 0x3c434381550ffa 0x33ac5d94de19c22 0x37843278e750c12 0x22bc3fe8a11125e) (w 0x55408f868713ca 0xa846c149e5937a 0x130c2088c01048a 0x27942a88e791bee))) (q (q (w 0x398c4de86870bae 0x1e840e88894937b 0x2f4c328858508fe 0x74634384110c52) (w 0x296c2d9818d0a89 0x29ec574865f0652 0x1d0c3858979133e 0x1e8616584c30e9a)) (q (w 0x15443d08e651575 0x10440e888a1112a 0xd3437c88930d0e 0x16141948adc83a3) (w 0x26e42f98c8107aa 0xa340e381f303f2 0x1704652850f1cce 0x7ce34385511062)))) (q (q (q (w 0x143c0c68ae11759 0xca416e85450c12 0x5cc5438e530b8a 0x55406587ed0036) (w 0x130c70887a1136a 0x22542a881f31142 0x224c37c888503a2 0x9fc08f89bd106e)) (q (w 0x1a1c6ca834d0822 0x5ce25589ec8197 0x19442c2847f0e95 0x364a0e8c62917a6) (w 0x57450885f385ce 0x1a1c49688090956 0x22b46ed881e8f43 0x1a1c0e887a1136b))) (q (q (w 0x1e8620886db018e 0x19524dcc4ab0ffd 0x34542a889b9173a 0x31c13f86870f42) (w 0x24823d0c4110db6 0xc04424892d03e6 0x18a45ce864c83e7 0x34542a889b9128e)) (q (w 0x1e84063868703e6 0x10446ca86db0196 0x18642a88e7083e7 0x7ce13f868703e6) (w 0x20823d0c6871771 0x247c3d0893b1bb6 0x32c13f81f3115e 0x32c53188948197)))))))))) (q (q (q (q (q (w 0x2e6c41140cb8d0e 0x39ac06541f39162 0x18ac6dd40cb8d0e 0x1a1c53188768f43) (w 0x366467740cb8196 0x10445598a2307ae 0x2cb41ab49b98602 0x165454a83dd031a)) (q (w 0x32f43518781177a 0x25e439785c30086 0x127c3a187490f92 0x28446d986551576) (w 0x30c06485d70c6a 0x104436d80c7100a 0x16144a1850f0dce 0xa7414d81750a4a))) (q (q (w 0x1dec54486030492 0x237c4dc86fd0602 0xf5a1eec171129a 0x7b42dd878512f6) (w 0x19f44b084c30cb2 0x180c2fd817507ba 0x1f0437e877b1512 0x237c4a685d71372)) (q (w 0x1b6c06180c90602 0x134c25a41ed8822 0x258441587510a8a 0x17243d181970b8a) (w 0x1a2c42d829b150e 0x12ac345885b177e 0xf1c0cb854687bb 0x18b428487c9038e)))) (q (q (q (w 0x17ac2f286090c56 0x284432a86510b42 0x1426255868b10b6 0x1984226832b0b79) (w 0x31646b586250976 0x2a543f0820d177a 0x1b74387819500ca 0x366465e86a30f12)) (q (w 0x1b8439587510f76 0x17243d181e712c2 0x25342eb829b150e 0xc040b8885b11be) (w 0x12ac34580c30192 0x31c40281ed1252 0x142412d84110db6 0x7b4494830107ba))) (q (q (w 0x104436d80c7100a 0xa6c3d1851887bb 0x13d2284c22d0602 0x16143cf877d0e16) (w 0x22e411685090caa 0x12ac345830107ba 0x31c40281ed1252 0x7b64a184110db6)) (q (w 0x1d444e68a6d1459 0x381a1eec7550e5e 0x9c62545098196 0x15244a14519827a) (w 0x9440b5852d0b2b 0xa8c218874d158e 0x11fc2558805018e 0x104459b89fb0c12))))) (q (q (q (q (w 0x1a2c0f689370b32 0x18242ca8cac8b77 0x166425582b9146a 0x16ec34581ed126e) (w 0x32c44e887f0a12 0x152461445959b2a 0x5ac2e4c9430b7b 0x1664208864519ce)) (q (w 0x16ec34581ed126e 0xaec0ee85c88bcb 0x16642f28a350c5a 0x16ec34581ed126e) (w 0x165444e8805018e 0x3654065887f0a12 0x7b6726893a8197 0x2a642e58e4d1765))) (q (q (w 0xcd45bb41ed83da 0x2e3c3048adf0aae 0x193c4ae893b11ee 0x1ba40f6858517a6) (w 0x323c47541ed8e9a 0x12ec0f684c30a13 0x1d0c4bc8411089a 0x165664788f683db)) (q (w 0x39b42ddcc8f11d9 0x10442ca8bd30b0a 0x17962088e6c8b93 0x1d0c4cf84c31af5) (w 0x2dda2f5c4110862 0x249c4758adf0aae 0x161432786090bd6 0x5c41288a170bca)))) (w 0x10c43a68ac70dd2 0x17242dd83290822 0x7b6208843103da 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,51509329287318229683920250671667920900),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(18,567607605098280528745254893184366885879814),(19,990895282651840645),(23,8154397711225463095432),(27,70126147164364328548991125),(29,59243416400319521383055493),(33,103374078441400680801665031),(38,999917328266281095),(41,792725353370058887),(51,1116985623434682453),(52,9740317759665520820228),(74,38388006967750141495722032),(86,10404368998033204142103),(92,100067639189659),(94,118209647952019),(101,9335137967774550909013),(104,120960574455955),(107,959382182505652371),(125,1992383480595245744132),(126,767606847874518221259964399634),(134,117659959222405),(140,202317723689008),(141,9224371956933029240979),(143,1491011),(144,1396185707164614678),(145,1396185707164639254),(152,9335178533710866424028),(164,10470162529),(166,631419243840446821342454792354),(169,4686035998005652791334),(173,614056042328513177039824937013),(174,9335178538108174434461),(175,9408956494009484296396),(176,250089580634908450249656123412),(185,1148557008301424797),(186,1387164214124494893),(188,10773348923201055662084),(189,10773348927599370608644),(195,810742502202318980),(196,1026915284316102788),(197,1026919682362613892),(201,1324083581899038726),(202,1324087980348203014),(206,819750800968704134),(207,131404995559591),(213,51346482229181197478243479200251281416),(220,1769972931565568044),(226,1013429776952729733),(227,102266259734690),(229,71946493676245762537683182017566621702),(232,348491518001472811466621290537245166968873),(233,1603336999258267693),(236,1139534415078654100),(241,1067474069576982676),(242,122060220301447),(245,1657386790648406055),(246,105324998049014778466377034443735247196562883470420123349193924628),(247,128452426897000134244352014),(249,8486321982370728288309),(260,6003873049168447226747659302797318),(265,131951059410985),(275,131953274978448),(276,139653010940118),(287,837769598330101906),(295,128150748948012475185659933),(302,1657386792661942313),(303,1711436585126035509),(304,11806186453391546572823),(307,1400666216913584157),(314,105014636109975),(320,426024),(324,3802449937406166470523895591011527143335280646),(325,130870721258093759498174490),(328,1126024165750988987),(330,1157563659545428159),(331,1144046262788087982),(332,71637304344289428509073540),(352,171550178179487354260650441217420504297900824996236923778426601494),(353,1783483730783207455),(358,56494218272293882079899336603882012676),(361,144295676237479092629783422816950273032236),(363,1720444882952609823),(366,9187550532977523703905),(367,1148522920622260386),(371,140752589652175),(372,262470492295739760873408970758),(374,127008023060627),(375,27381235811),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,124804368744580),(382,3969679664935280474793129573946818688950059052),(385,166071919768211531595938923309024155942918),(387,30528513261087326856183813),(388,76473007717346079250292900),(399,1026937276964864197),(400,954875284611965060),(401,1026932878649892996),(402,1026937276696404100),(403,564564738657337360201624387716),(407,71780786473970803196903463473769521158),(408,1468220762757849094),(411,7674777890300112208007),(416,122060220784775),(419,963883583378350214),(420,1035941177416278150),(421,1035945575865442438),(435,117112082899092),(442,15053020595190753755202),(444,923326993851793540),(446,932334193106534532),(448,15033860148),(449,986377388634980484),(450,119860593524899),(452,14021056788617746849869),(456,484580867991042345405566264820243863289892),(461,37783101282031965672456265),(470,61146779985818431132951204290215034886),(471,1477232909882040388),(472,1657386792527716400),(474,8276168942867201469388755357417534),(475,15237582624165011775561),(477,1842030525603495980),(478,120960709206212),(480,4649878254950025913761825551929507552807763974),(491,12101501009351378804804),(494,466885021654075925433435541027915274035241),(496,123314603042287727034376258),(507,1117025213370474697),(511,8892253978219175354504),(521,1531292598890307652),(531,981902380739747986),(555,945888953394594157173219557438),(556,122608969900183),(561,70126220933327874010955926),(565,129661795582611912733114394),(574,75264155684704446714396840),(584,2150173130585465956269840052797468),(585,2515281263158786803703400460992540),(602,1540340480276619346),(607,551278538381069840603236832342015021039654),(612,139644487065687),(619,4612068869479248314397),(628,1026937826452086931),(629,1144037465621504206),(630,1148557009912176828),(634,1396252229765619762),(644,9445854489055131861064),(648,756685010740740136),(650,15436906723),(652,544750443440673770519909286036),(653,3210116313280386842655),(654,70126184003803232857030790),(660,633901773859715322775500136596),(668,75264413966151874183225470),(669,1013427028039884957),(670,7785431311700773118084),(702,12544240880419607224340),(703,810742502202318997),(704,1328598175166021636),(705,37783433377473434231472176),(712,13134644785966536564809),(713,13429734148748914294828),(714,9445877016949343371336),(715,307042076661112988414421516332),(726,77078356174462170833584300),(727,1135039063399170220),(728,1657454962584436784),(733,9445854489055400329288),(734,1085497268072390820),(735,1648386740299874350),(744,1080995317645164718),(745,1144046262788145326),(746,1144045712428351662),(749,4549523541590670899832003557822876902033383477),(754,267425577257180178227812179988),(757,314466089824205014045341147156),(760,77380144857964065217847501),(761,633902076238843258214272303230),(771,1945622115810689074),(776,1071984270166614182),(787,55012323335371392173908008),(792,16710901814),(793,1144052860663316666),(796,1711436585126035507),(799,138551150149807),(800,12214607926),(805,1013431420514975772),(817,9482775003198496850098),(818,139648446742625),(819,66498779297098099254927508),(843,1751936540138848260),(844,3481897),(845,1769950938648330244),(846,1787965337157812228),(847,4612100396326377136148),(848,124826092160020613624643610),(849,1823994134176776196),(850,3318039),(851,1842008532686258180),(852,1603340847750471748),(853,15385147558010427047996),(854,139654687866932),(855,38387896287285699708436528),(856,38387896287284599256899625),(857,4169450593402741030960),(858,1080925489730412631),(859,21763099804354644795244548),(860,114852565098909483380678705),(861,3318025),(864,2629943),(865,122406174453919455710953476),(866,1143996227424780340),(867,3350811),(868,1416251144519993607206776214251874466562113556),(870,778599036321071654943254800995687678666054486583979065348),(871,3318049),(872,3350817),(874,3252517),(875,1144050650633117751),(877,30528513261097222461005844),(881,1661854653530537992),(882,1720444885033271351),(884,3547433),(885,126035017979635242799349786),(886,1783483730447679532),(887,1819512527466643500),(888,120960709206164),(889,14352044320389790793794),(891,1715922041267961924),(892,8412616116498780954676),(895,14056905428455328612372),(896,2548009),(898,3137847),(901,3547447),(902,16644177951),(904,14942340130748496445506),(905,80273342496875),(910,3547457),(911,262470492037476336092599304198),(912,8892375604550803300525),(913,3318087),(914,1026900988382969956),(915,15385021458870262472724),(918,4169450589554852831249),(919,3481929),(920,2810153),(922,138554573168781),(923,1878068121400131634),(924,14610298737421724516418),(925,900800198816596040),(926,954843394345042004),(927,1134987379439861884),(928,1143994578694602878),(930,3023189),(931,17046683745),(933,267425577257171169380632272937),(935,1062975421308764229),(937,3449175),(939,1008859098928046103),(941,1080944183911415920),(942,1819512527668027438),(943,175934679785520),(944,15385147574503101579341),(945,981902380337037398),(946,12617964804669790478343),(949,14093884498192760496183),(950,819735405523927094),(951,126453636186244),(952,1008886589873487968),(954,15385071001765033975876),(955,3449189),(956,3481957),(961,277332120402534598015944507438),(963,810728206269186100),(968,3481969),(969,657604719426961424),(972,1860053722890649650),(973,9445872508950864896200),(974,69291202203601757821288934124799991828),(975,13134568224770857803817),(976,9335183018066892357672),(977,15385039458423552778281),(978,1085494518890438791),(979,76472860084835697019748486),(981,26296424243129542303277076),(982,138548934582325),(984,9150598490336890831049),(987,8707908163813707849909),(988,51177427936563469212387987541813526534),(996,136354073264332),(1000,75264155698215245596508328),(1001,887309742778802308),(1003,1396146124611698719),(1005,1720444884831887391),(1016,120960709206173),(1017,136351724003460),(1029,626472621581248701529483288626),(1030,80273342496798),(1034,4807505549463016331527576549130372),(1035,118207634505758),(1043,15033663584),(1048,1148554810352263394),(1050,1945624866401779772),(1052,1884257),(1055,4612194980714644938793),(1059,30527590802285351592599560),(1062,1153061707440685271),(1065,1396163716932059167),(1066,968391031363108997),(1068,995412079304810661),(1070,1153060607928934588),(1072,8560320698774741164228),(1077,28412966877252667945926678),(1085,12544348975607361216585),(1092,115767265224433358701256726),(1100,2150098843603384418180325745795078),(1105,9150634525732254580777),(1106,1148541615004549255),(1114,462804624196584106184806590227570263031828),(1119,8560329696078257004680),(1120,9445872513899875238061),(1121,110510986133639),(1122,77380587633869427754893516),(1124,633901773527709959895014596805),(1126,77380587588826834210037908),(1127,120960709206197),(1128,13577366650332836864017),(1130,9150593914710929104949),(1131,1333157302144147464),(1132,9445881522747390509238),(1133,122060489285782),(1134,122407650373614628820762655),(1136,136349240836228),(1137,70126147164355531113824388),(1138,9371972920119111884869),(1139,70126147096801536703266948),(1140,139650191056927),(1153,981901280825409620),(1162,1445725307562344510),(1170,1008926177124515936),(1177,13577375657530682368048),(1183,210560637960240),(1189,1013431976714641553),(1191,1031445275242373253),(1192,208924121587772),(1193,75566202600093828680941714),(1195,17613609726801645310645872814238875652),(1202,14093884498192558907423),(1203,1540282755446382614),(1204,779213455781740692),(1205,114860497212369227316109380),(1206,1720444882952806462),(1207,309517654545131344502293340220),(1208,3416421),(1209,3023205),(1210,108313439240333),(1211,1148536116574019782),(1212,3383639),(1213,2810185),(1214,3383607),(1215,3416445),(1216,1589839396126556220),(1217,421971238626495623837783361260723659489286),(1218,123151745278007),(1219,1153061708313116883),(1220,1396163716932083743),(1221,9187518998432538239112),(1222,8117549263472565567628),(1223,67),(1224,12655038443398636167190),(1225,12618969115633971027999),(1226,118211795779732),(1227,9445872506202152935572),(1228,11437373172956055117855),(1229,1153061709319864540),(1230,1531274456680013844),(1231,3383679),(1232,3137917),(1233,4686035995259021262879),(1234,8892375602350102446216),(1235,16644833311),(1236,9445872512798215110728),(1237,1013428127551529110),(1238,1153054010859307153),(1239,3121521),(1240,1148557009912430812),(1241,120960574963893),(1242,67706561085271999133687861),(1243,3121473),(1244,71282001459477308358420377233672020009),(1245,9445818456959444811977),(1247,314470925711973432398193434694),(1248,140204713124072),(1249,1008875594085826632),(1250,3023157),(1251,2028486098790218399601680219283477),(1252,2548021),(1253,13134536690778379984932),(1254,3416405),(1255,314470925711973432398394761236),(1256,8707894651363880632489),(1257,3137845),(1258,8560329705974398525606),(1259,3514721),(1260,169878707732528),(1261,1040449725517078678),(1262,3449173),(1263,38388006850642805812437047),(1264,1013427028241260745),(1265,12080021544),(1267,999917328266346631),(1268,1720444884831944759),(1269,3137857),(1270,1148557008301686972),(1271,10469310492),(1272,81919253839900),(1273,990909029768831124),(1274,572004987136565279),(1275,1153054010859290825),(1276,3137905),(1277,9445872508951536042172),(1278,8560329696077853819015),(1279,262470492037476332793191841836),(1280,98966516506685),(1281,9445872513898734067869),(1282,1139527817807241364),(1283,37783101282035264676986933),(1284,125908377215123),(1285,3416373),(1286,16913268860),(1287,9445872508950931939516),(1289,3137893),(1290,314468808947960346194156240900),(1291,27808430166953311500271636),(1292,25692699239112873404039188),(1293,1139547060267884750),(1294,1153054010859307215),(1295,30528992889958886600376340),(1296,1148541614467727510),(1297,3514709),(1298,1153060607592603709),(1299,1720444883154198590),(1300,9335052421375286984858),(1301,1153060609606516829),(1302,15384967400829514850324),(1303,140752589553757),(1304,1148550411231920335),(1305,140752589643931),(1306,9445872513900143747292),(1307,9445872513899069612189),(1308,2150175606465360032561456377667590),(1309,1153045213625245893),(1310,115465033918152339079282710),(1311,109963377180735),(1312,14020088513050473963612),(1313,1391681012522254396),(1314,959379434061930644),(1315,936835043887792261),(1316,110510986133649),(1317,1135011022027194523),(1318,14362091606),(1319,124258908332187),(1320,562997787881807901),(1321,38388006873147058443141158),(1322,16710549556),(1323,136903425425462),(1324,1720497661725851703),(1325,1396185707164614694),(1326,2031633),(1327,38387564232372776082063408),(1328,34155880916661281571020838),(1329,140754200436967),(1330,8560320698775009566884),(1331,3449161),(1332,1153061709319880926),(1333,9408979012004332454045),(1335,3210003715043230998548),(1336,76171182117838041390874820),(1337,1724948484660625468),(1338,623994323909329235074650570885),(1339,1387141674270367780),(1340,1603349094557589540),(1341,12618144956902162448454),(1342,27808430166968156451012616),(1343,1121523316177813670),(1344,9335097462319832735945),(1345,9335097462319832735908),(1346,1396149973036736550),(1347,1139514621251829917),(1348,13134536697924198768681),(1349,1126024165750956215),(1350,1932097572764876880),(1351,3514711),(1352,1148557009845231823),(1353,8117517755318208200851),(1354,10920927384338698674214),(1355,1396185707164639270),(1356,1148557009912447198),(1357,1139534965237235890),(1358,12544222866021097578525),(1359,1720444884832075831),(1360,1387177408264028180),(1361,1540282755446382662),(1362,9445818464106941382829),(1363,990878239617548349),(1364,1148555905367113890),(1365,1013428127752904902),(1366,34155733401264832295256072),(1367,28412966863738020437499911),(1368,1711436586065731629),(1369,3514697),(1370,2695465),(1371,3468379745757912539167),(1372,122060220833942),(1373,12544240884268099321929),(1374,309521885785499995704404811836),(1375,8412616117598292582454),(1376,92915846799445),(1377,11474383776134128279590),(1378,12101573072442572193800),(1379,3547445),(1380,1153061709319626942),(1381,940942028867029695485570678852),(1382,114860497212360430753185852),(1383,123709756727494),(1384,9482747975546707083364),(1385,1157565308677881968),(1386,1157562001888608368),(1387,75868507742891839291818125),(1388,105015575691437),(1389,118210789040275),(1391,10920981453922841731110),(1393,8117414155483744444549),(1394,9335097462319832473764),(1395,841869352861222881433045213204),(1396,1720444882952634419),(1397,1950128461331210262),(1398,215426352508430627962171342855),(1399,1396163716931960863),(1400,1153061709319880894),(1401,8560320698775009263749),(1402,1540278906014556182),(1403,1711436586065690677),(1404,7674638263315883761806),(1405,792375319181330021054232731685),(1406,12080021533),(1407,38386863152510234679238678),(1408,98966516277300),(1409,8117414164280978415764),(1410,15200572027033648439366),(1411,1657386792661884945),(1412,16912449633),(1413,936828446616682629),(1414,26297162171446432800768007),(1415,11275083816),(1416,13422567496),(1417,16107044961),(1418,8781695141208258961583),(1419,1044962122310926407),(1420,1855545176266244144),(1421,4686035992510107934751),(1422,1607847196761096240),(1423,1153060607928934601),(1424,1153054010859249871),(1425,1153045213625295005),(1426,1153054010859167901),(1427,1153045214564933789),(1428,1153045214363574429),(1429,14020088513050473963580),(1431,1040455766186188839),(1432,1144052858179518559),(1433,117111142907997),(1434,1044962122310688903),(1436,118211795779765),(1437,37783433377477284535599152),(1438,1153061708313157822),(1439,12101573059248096878609),(1440,1153051811836035277),(1441,1013430327111630998),(1442,38388006967749041380261936),(1443,75264192600716641195188359),(1444,12101424440460393652241),(1445,9372026932528314458153),(1446,1080963973643952151),(1447,1391671665264181284),(1448,8892344050210917417096),(1449,8117414159882394960005),(1450,172884213733421723996520405304915253436447),(1451,1711437685778513980),(1452,1720444882952609847),(1453,1139534415078768788),(1454,1071984270167023814),(1455,1720444885033402430),(1456,1720444885033213983),(1457,77380661380303427791585442),(1458,1135007169977704471),(1459,1130533264211607716),(1460,851279296895164548),(1461,12101573072442572177416),(1462,1950085029682249736),(1463,1080994217999302821),(1464,1657456062096048176),(1465,1153054010859290829),(1466,123314344747336099095494722),(1468,1396163717401862163),(1469,76775645027646455489609894),(1470,1080994217999442092),(1471,9408956492909435797708),(1472,16644038719),(1473,140754200355045),(1474,990910129817165981),(1475,1139527817807437981),(1476,1657386792527724585),(1477,34897276695312468453238693811207806528288683573292),(1478,9482747966750479745108),(1479,1144034165945630846),(1480,7674750854955835465861),(1481,98967322140813),(1482,14020097521898996146236),(1483,120960574963733),(1484,564567156693471051244407005341),(1485,3579060210200169848863),(1487,1148557009375576286),(1488,195720251220004),(1489,77380661380308928101482672),(1490,1603336998922854436),(1491,77380587498732848476881044),(1492,210015244607582),(1493,1071983720276877513),(1495,114861087508179586625601596),(1496,108312969494662),(1497,1026940575633997924),(1498,1040449725718405270),(1499,76473745654667421699965096),(1501,65894390187793823386845316),(1504,1139548711078707404),(1505,7748497032860723172618638663098462),(1506,70126110207819738898407560),(1507,9445872508951535780027),(1508,8412697195593711812805),(1509,68916815457832183499653268),(1510,125351036969015),(1511,140204444623080),(1512,1860118046267129918),(1513,1148557009912430780),(1514,1080983771162443888),(1515,4685743240939995267094),(1516,1044947826981871749),(1517,8560226109437932347527),(1518,8560221605838304977032),(1519,70126110207819738898301060),(1520,626461136084909589234153734276),(1521,70126220951332925597876358),(1522,8892375589155761168519),(1523,1589821251701473300),(1524,594281344819589377503037358216),(1525,1139534415078768836),(1526,594281344819665938696702656648),(1527,1044949476249747589),(1528,77380661420845722727334094),(1529,77380661434356521609445582),(1530,1144052860663341242),(1531,8523395679379461947524),(1532,8117490733720443977873),(1533,9445881522748665798861),(1534,1144046262788169902),(1535,1135039063399170237),(1537,2031645),(1538,900775456516120606),(1539,1144037465621381325),(1540,140202431144134),(1541,9408961004756541432034),(1542,1076486768202145926),(1543,633902378359536630985406341254),(1544,1153045214564835529),(1545,1724945734069534770),(1546,14130768977492731273276),(1547,5192923331761425261500518847054021),(1548,1544804498559189054),(1549,1914091971422060592),(1550,15827720793143261036564),(1551,8892375604549394137252),(1552,6198808617041080418325),(1553,1540298698834763798),(1554,122060220809399),(1555,1013427027905642644),(1557,1121526065091354820),(1558,1121527164602982497),(1559,1031445275242807497),(1560,21103786620225480697436294949256937516),(1561,1153054010859307209),(1562,1126026915805282482),(1563,1387141674270367764),(1564,8458398706496642599066346352951364),(1565,563012082606710825),(1566,139102516822173),(1567,120960574963845),(1568,139102651064477),(1569,175934679687228),(1570,1878051627853299780),(1571,32038674285319895036256262),(1572,12655038445049581330454),(1574,8301958157414907936913),(1575,9335178530961348853917),(1576,1121523316177100897),(1577,42540468506039465706481374554664698070),(1578,990909029500035205),(1579,122060489285767),(1581,9408884439714182586569),(1582,9445881521099398504670),(1583,66498963782544987180384389),(1584,120410818699412),(1585,1013430876867518665),(1586,9445881514501254799550),(1587,9445881516150522241214),(1588,123709488226439),(1589,138003609215111),(1590,8449545644995674964101),(1591,1387155418031472669),(1592,628948804444721803116825395297),(1593,1144046262788145329),(1594,9408879933364501004454),(1595,1031441426750709908),(1596,8560329699926145007752),(1597,9335178530960543547549),(1598,1950091627557437460),(1599,34714098371530974360876913147404806476809793323014),(1601,1153045214564835473),(1602,30528992813381748808515604),(1603,122060220809351),(1604,118211594543254),(1605,1148557009912316094),(1606,122608030015634),(1607,140754200355017),(1608,1026930679424852100),(1609,122060220833927),(1610,628946084066479763374172848263),(1611,136905372795105),(1612,1013427028240867476),(1613,15385134050509878386741),(1614,1013431976714674377),(1615,1031445275242733716),(1616,1031445275242733749),(1617,10066501641),(1619,981897982156128310),(1620,1139534415481462938),(1621,9932300297),(1622,71335183677961894102401192),(1623,9408852908469007302810),(1624,1153045214430601413),(1625,1153060607123661005),(1626,936859236700815493),(1627,71335183677961894706446504),(1628,72544293960510362747117716),(1629,1179745),(1630,15089819494550180372486),(1631,1013429776953188487),(1632,77380661434355418943291554),(1633,77380587633858430155210914),(1634,122060220711095),(1635,76771438561932525716299829),(1636,28412966877252667945951263),(1637,1148541614467629239),(1638,13134536697925339783204),(1639,1540353673946349590),(1640,1139534415213011125),(1641,633901773527669423098173825172),(1642,11363649242107861958661),(1643,1139548159443050557),(1644,1400689311288770615),(1645,2535581007852476998544656895000622),(1646,1873567272162541623),(1647,4848070369274782622717381442863238),(1648,30528771538038851413549064),(1649,1950091627557437476),(1650,1148557009174143198),(1652,37887460549781589250162963966414004372),(1654,1153060607526084765),(1656,1148557008368713906),(1657,9335079445721964462180),(1658,9445881516150522306705),(1659,633901773527669425846952894612),(1660,1144032512986611838),(1661,954862087519248519),(1662,7674777890300112265352),(1663,9408884439712303276198),(1664,14094852773211485429791),(1665,9445881507354093674697),(1666,103915929854108),(1667,1040455223679312073),(1668,564564738657337360201624461447),(1669,1720444884026613847),(1670,23576710133423741717233668),(1671,2576128491667288936085707345477676),(1672,209461126332464),(1673,15237573608719084118071),(1674,139104932995304),(1675,1080990362929848399),(1676,136349979156614),(1677,19948973304261589440970756),(1678,2150145887743171664255145149112326),(1679,12617996332616565121031),(1680,2150158272886700134584118252052486),(1681,130307229204685),(1682,314470926191611300160465256496),(1683,13577312605487772540976),(1684,14093884489946423287870),(1685,262470492037476332790507159556),(1686,11363649242107862130708),(1687,2150158272886700121074969509773318),(1688,120960574890117),(1689,963883583378350217),(1690,1148550411634647206),(1691,10920927384338698674184),(1692,106390158108042179981795401),(1693,1013431426018943123),(1694,1661881595122647120),(1695,7342533810797765787782),(1696,1139534415213011140),(1697,1139534415213011077),(1698,8117549285463402102917),(1699,1044949476249747601),(1700,1711436585126027349),(1701,1153060607929000144),(1702,1724911646188912676),(1703,1652879341253935148),(1704,76170591758968490735272132),(1705,1441214007326769193),(1706,1441214007326769197),(1707,5192928283521582371491473115496654),(1708,2292182188181463838263381710028846),(1709,38388006882169101574660118),(1710,309521886043794948981476966473),(1711,13577312604386918735920),(1712,175934544527408),(1713,11363649245956354228265),(1714,1441220607819104301),(1715,1328620168083259436),(1716,32038674249289998237229062),(1717,1819524075560099884),(1718,2535563671855448907461402672087084),(1719,6247244621162532862840330308976646),(1720,107606942186586264648097828),(1721,119989023840511190087385094),(1722,1148557008301703358),(1723,1711436585125773371),(1724,1387137824704405524),(1726,14905446623357811671084),(1727,2150158273491421285300415744196626),(1728,1333091880732368901),(1730,1387137825308483604),(1731,37726427255218218923819748748294928732881879736326),(1732,14093884491595489198127),(1733,2576145827662988785027860523958276),(1734,1148550411634647238),(1735,119688268305299409180672066),(1736,16711991350),(1739,71335072983970160288530573),(1740,12101455965657785245703),(1741,262472304688200871703243620368),(1742,9408979015306290380975),(1743,1085497268072390852),(1744,626467786025566774630070681732),(1745,65894058146388948185825332),(1746,308306329282955699068290434073145370751350228503773212),(1747,1148557008301703388),(1748,1135026966690889852),(1749,9298172442926567202940),(1750,9371959419221405409406),(1751,126458468614348),(1752,1153061708313157854),(1753,59155838735741774290433435736448770069),(1754,68010231742057156204273716),(1755,981897982156111924),(1756,767590530917881425898661912607),(1757,981897982156013608),(1758,114859316620739711664037924),(1759,25691666153878105062809606),(1760,11274616861),(1761,15301640221),(1762,11438125309280345579573),(1763,5132068672287477190466748827205777),(1764,77380587633858429014261917),(1765,9371648620261259255829),(1766,13134644792563807584292),(1767,98965710602271),(1768,1008892638194090080),(1769,77380661434347724711051454),(1770,981897982155915292),(1771,77078356093389130800840861),(1772,138548129792031),(1773,4685864854622742945823),(1774,1008876141962584151),(1775,14093884496544566591535),(1777,8458066892318503253231961311854596),(1778,1387143323403452436),(1779,1153058406018908214),(1780,628946084066479763372562038950),(1781,1121524412400869428),(1782,2576145827662988785027860859600900),(1783,702641815212294241),(1784,8301958181607116439685),(1785,16644833436),(1786,136347965448279),(1787,136905372803172),(1788,2031772),(1789,1148557009912299708),(1790,9335097462319832473769),(1791,1117016417478754461),(1792,1117016417277452433),(1793,9408956494009484419229),(1794,2031713),(1795,2031840),(1796,16644276321),(1797,1153054010859290769),(1798,1139543211977179281),(1799,1116985626119446660),(1800,4685909891720541560854),(1801,16644276255),(1802,99136086609449551411879953),(1803,9335119980315284979874),(1804,1144036915261587661),(1805,15238145581817497575479),(1806,16912711804),(1807,76171182117838041390612644),(1808,15301640289),(1809,15302656100),(1810,125359359230052),(1811,123157516566557),(1812,109961632555080),(1813,5192925808548567145361565156081878),(1814,15436218465),(1815,1044962122310926447),(1816,131951865233505),(1817,314470925859569905735121412169),(1818,13423050824),(1819,6641399871522575147060),(1820,38387564173822132568531012),(1821,1116992771669549141),(1822,1384500),(1823,30528513261094473547677716),(1824,98960274808884),(1825,140204444549345),(1826,5111761501465225093730987721425028),(1827,9408979015306290381007),(1828,1148554259522642124),(1829,9335065932723052249140),(1830,12581165902558564524052),(1831,1950091627557322772),(1832,140754200338633),(1834,5213205735924504865731822967038085),(1835,21103786620225480697445307646606786604),(1836,136352931922057),(1837,8560329705973257265287),(1838,981897982156275784),(1839,11601851323299758926556389393315879047665710956550),(1844,945879281988037223644999745556),(1847,76473782584184913745674268),(1849,71335183677961894102442152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2752866,get4 s2752866 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2752866 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x540088c8f0e75 0x323c58845c98016 0x1ada322c6351386 0x1ba456f81af0082) (w 0x263c226875902ae 0x198610a84c302e2 0x11c54a8731089d 0x8543308d0d0092)) (q (w 0x23c2024c4c3131e 0x1242844661991e 0xeac32285bb0cc2 0x104406480c30b92) (w 0x9440b885ba8b93 0x7b43a6829b158e 0x7b620885c90862 0x251c5e985850a41))) (q (q (w 0x1de40b88a170c06 0x285a290c4310e92 0x1d3456382510bd6 0x7ca2e4c4110862) (w 0x22da0f9c92104fe 0x9fc45645eb84fe 0x12cc0f681f28d6f 0x7b6065847f093e)) (q (w 0x24ec66085cd150d 0x8b40b888af1096 0xa6c15c824b04a2 0x179451282508e1f) (w 0x1d3456385bb02e2 0x2dc2398c4110862 0x155c3ce82dd0f1a 0x257447b892d042a)))) (q (q (q (w 0x19442c286090c52 0x13dc5c4477b8caa 0x19342c286610f03 0x1e444e185950c52) (w 0x10443bd870f0df6 0xeb23bdc5bb0c6a 0xeb60218a7b0232 0x1e7437087510f1a)) (q (w 0x12044c78661042a 0x16140b88411090e 0x24ca3c2c6550a12 0x11c10a871f09ee) (w 0x29ec4b38ba90cc2 0x142420884c30902 0x288c4c78433060a 0x1bf44bc899f0f22))) (q (q (w 0xa6c12886f50df6 0x1c7e20881710f0a 0x32c398877b0b76 0xa6c727473183da) (w 0x5c421885210e9a 0x194431489468a43 0x16143c089408ef7 0x14844a386290c9a)) (q (w 0x5c412886fb0f22 0x10443bd829b1242 0x24ec3148c528a43 0xeb23bdc4490a42) (w 0x1b843a8878d131e 0x12044a082150f3a 0x24840b88411090e 0xeb632a85850bca))))) (q (q (q (q (w 0x2e242f08d171ab1 0xb9427b82c5059e 0x11c72f85eb042a 0x120453d89671752) (w 0x1bd44cf89790986 0x282c38b86fb0f22 0x10cc1828431131e 0x5c412886fd1446)) (q (w 0xeb414d89210822 0x161430d86ae808f 0x388a1d6c6550ca2 0x32c398877b008e) (w 0x139c54c44f783da 0x1ba44bc80428bcb 0x16d402445eb997a 0x32420884c3075a))) (q (q (w 0x17821d6c2150186 0x1241ed85b51a7a 0x36fa024c4c3042a 0x10c4b383db8596) (w 0x1c5c370875105ca 0x53c024842d0f46 0x142426183ad0536 0x19840b882150c8a)) (q (w 0x30c06484110b76 0x32c0f684f703e6 0x2f4c2c28e4c83db 0x94414d82a31012) (w 0x7ce3a68ac702e2 0x38921d6c1550ff9 0x323c3fa41f383e6 0x7cc31a89c3153a)))) (q (q (q (w 0x2a743fe44f78822 0x2b1c6bc4509923e 0x10c42e4874d0ff6 0x11fc38f46458822) (w 0x13dc2dd81710c8a 0x148227bc1ed0196 0x7cc218850908fe 0x11fc02341f38822)) (q (w 0x38940f981710c8a 0x11e0f680cb09ee 0x7ce3fa8c8f0ffd 0x11e0f68047018e) (w 0x2064453897d1331 0x173466086f5147e 0x27b453582b90e1e 0x12ac647884111ee))) (q (q (w 0x23ba27bc94703db 0x13dc31488c5163e 0x23120f6c1ed0956 0x93227bc629163e) (w 0x12ec11689e913a6 0x38ac28388a70c36 0x323c476817104fe 0x7b432b84ab0892)) (q (w 0xb9c3158dae8a13 0x14864778e2b163e 0x7b432b84ab0892 0x7b602380cb0a12) (w 0x38d2284c5d115e1 0xa8c3ff45d1991e 0x10c43a68ac704a2 0x100c3ee464582e2)))))) (q (q (q (q (q (w 0x1ffc47781510a1a 0x24bc208864508fe 0x7b602381ed0ba2 0x17463268b411189) (w 0x12ac2ca86458c52 0x38ac58f85f28b2b 0x15b22f9c4ab11ee 0x18a472188c5163e)) (q (w 0x32c22485950be6 0x27a22cac0470956 0xa6c25d822d1a9a 0x334c28388a70c36) (w 0x16ec0b8827f1c56 0x195c25580bf191e 0x16ec25585208b77 0x32c22485950cae))) (q (q (w 0x31c0f9804703da 0x9fc313404783da 0x7ce25584f683db 0x203c6ed827f10cd) (w 0x203a0f9c1f31106 0xa8c13f886714de 0x7b443981f30fd6 0x1e8446241f390da)) (q (w 0x21cc2558b1f05ce 0x31c3f5827f0c4e 0x32c023886d03e6 0x2840fa8224808f) (w 0x331c45e41f38152 0x14863a3892c89ef 0x2e822cac67b0d12 0x397a2ddcba91426)))) (q (q (q (w 0x130c208822d155e 0x17260b885c9090e 0x53c2e4827f1025 0x263c0b884c30b76) (w 0x1a8c3ae45c99c42 0x2de402182e5031e 0x25e434c8717152e 0x1bd437d8a0b12fa)) (q (w 0x8b418382cb049a 0x1adc183c1710822 0x247c4658923042a 0x1a242ca85c9124e) (w 0x2a122e4c0470196 0xb1c0c78adf0e02 0x1c5c1308966858f 0x298437a8a0b12f2))) (q (q (w 0x2abc351875d0492 0x8b40b882150822 0x1b8456f4261858e 0x32f407c81910582) (w 0x98426084bd0bb6 0x30c06486350822 0x22f2160c215131e 0x255416085db84fe)) (q (w 0x18d456a8ad1125a 0x249a2f9c67b0d12 0x198634486279626 0x113c2da8c1b0ea9) (w 0x32f46df8b7507c2 0x1204261898f0822 0x1b843a8804287c3 0x1ba43a980428d5f))))) (q (q (q (q (w 0x30c2021c7c30f7a 0x10c32c87018b6e 0x148c150829d0bf6 0xf8435789710f46) (w 0x10b42438481029e 0x16ec13082150822 0x30c4c784c302e2 0x104402483e18192)) (q (w 0x1ada024c0c30192 0x248c4c7852384c2 0x1c5c17246598d12 0xc14398c7a30e3f) (w 0x32f435183750eba 0x1d564c780c30192 0x3e40c88ac30245 0x85416582c70eaa))) (q (q (w 0x1246ee86588eab 0x30c06486890cc2 0x32c2e485f31c46 0x21ca024c0470d12) (w 0x1a2402485c983da 0x18b470b4047808e 0x17ce7288b108093 0x23dc721854b11dd)) (q (w 0x11c2f98e5111d6 0x24b413f84f68be7 0x13de2f986890cf6 0x17ce2d284b30c99) (w 0x23a432cc2cb1025 0x36441168aae8ef7 0x113c6b58c188f03 0x3242088dbf0d46)))) (q (q (q (w 0x53c261898f0186 0x197c3828a968f0b 0x1e263ae85b7031e 0x23ba3cec9830491) (w 0x1e860238b831ca2 0x1eec32f8c511281 0x384455780f1004a 0x9fc45b822d0596)) (q (w 0x263c26185170822 0xeec5ba84309083 0xa740c782890b6a 0x2a5c5d4865f0542) (w 0x1c5c38187bb05ca 0x384455780f1004a 0x854318822d0596 0x130c28b84111082))) (q (q (w 0x3682012c1ed131e 0x10cc16682f90032 0x3c449082890a26 0x8b41658aff155e) (w 0x145c208827f115a 0x158449188cb10e6 0xe342cb42cd91d6 0xb321c6c25d0bba)) (q (w 0x9634480251bba 0x1a8c3ae85b70f09 0xa844c780c30192 0xb4015852e859b) (w 0x1a8c3c482cc8c63 0x130c4c780c30192 0x130c5578640859b 0x15e46098ba88f0b))))))) (q (q (q (q (q (q (w 0x9143c282cd0af6 0x197a166c4c30822 0x267c53d89671bda 0xb34172871512f2) (w 0x263c06180c90822 0x1dec13f82150986 0x2c4c0f6827f0cae 0x9fc4da4025804a)) (q (w 0x69c04e809683db 0x2a5c383869903de 0x1d7435e85b7031e 0xb2c10a86a30d3a) (w 0x1a2401281ec812f 0x32c02384f70f42 0x222c6478894804b 0x38dc4424047804a))) (q (q (w 0x1a241c0409d84fe 0x20a2012c025008e 0x9fc023c8b71736 0x1c3c515899c834f) (w 0x1e5c3c68ac7139a 0x11fc54686fc83df 0x16145e9864d0e1e 0x1ff431481ef0bc6)) (q (w 0x85420886db1276 0x337a0f7c3e502aa 0x10cc17c8da1000a 0x16cc12e878d139a) (w 0x152c2898c2d04fe 0xd34208844903de 0x69e0d3883907ca 0x7ac03085810329)))) (q (q (q (w 0x1b9c3ca8adf035e 0x25540b882c11372 0x263c06180c91276 0x28e20f7c21507ca) (w 0x36641eb84f90232 0x1e8c39587690f1a 0x104418081d10536 0xb3610a83e5131e)) (q (w 0x16cc5e9875f15e1 0xb3471044f78b0a 0x326c45941ef83de 0x32f44e38b750af6) (w 0x10b46cc83d706ae 0x1e5453389d709f2 0x16cc12e878d0f1e 0x7bc28b8c2d04fe))) (q (q (w 0x20e41f2898f0822 0x1e320d3c1a71626 0x2a642d9825d0e4e 0x1844128d2e83df) (w 0x13cc123842f035e 0x1c7437489cd05ca 0xafc12e87970f1a 0xb3654c8c8b0b66)) (q (w 0xf9425d81ef0991 0x263c16684c883df 0xf9410a81ef0186 0x130425e84c50d6a) (w 0x2c3c20881a70976 0x1b6c5c18934834f 0xe6446241ef8822 0x12ac5c185d0859b))))) (q (q (q (q (w 0x7bc264c0c71006 0x69c4ae89270c52 0x1b6c5c1893a83df 0x2cfc3f244f38822) (w 0x2e3c3d183fd0e56 0x24ec472862b0536 0x2e0c715850d19a6 0x31c40484ab05ce)) (q (w 0x112449684f3017e 0x13ce0f781a7069a 0x20846608a6f115d 0x5740dd85cd0536) (w 0x15e6425862914d6 0x1ff420886db1b85 0x104436d891f0af2 0xafc6dc45799706))) (q (q (w 0x1c0c5788cc1103e 0x2a1c15c87a30b9a 0x212418081d10536 0x17422bdc411123e) (w 0x15ee314857b0956 0x1d440d78cab12cd 0x74414d87a30dc2 0x15ec3fe81710602)) (q (w 0x2e0c06380bf0822 0x7bc10a81a70af2 0x33cc66141d189e6 0x37520f7c91f1096) (w 0x1fa46618497094e 0x1b6c063857b0ff6 0x2e0c314841103de 0x2a6464585cb0b9a)))) (q (q (q (w 0x69c27981d10976 0x1944024865483a3 0x7444a34049950e 0x13ce2b68e4283df) (w 0x136c00a842712a5 0x390c17388d90a4e 0xacc255864d04fe 0x149e31485f302ba)) (q (w 0x1124214892109e6 0x2b2428444f3869a 0xa8c5378d908a13 0xaea2bcc7ff1046) (w 0x13cc2bc42bb851a 0x31c27987fe8af3 0x69c0e881ef0af2 0x3304537886683a3))) (q (q (w 0x6ec2e6829b101e 0x18a44198a6b02ba 0x21d4116816083df 0xa8c13f8b8310ce) (w 0x21cc20881ef0fd6 0x74444181a710ee 0x7be166864c82c3 0x1fac25585270ba1)) (q (w 0x21cc3148161018e 0x10a40d381d11106 0x1b6c71041618892 0x53c32c41a78822) (w 0x11c1f2821514be 0x130c616827f0b66 0x27fa0e8c1a7008f 0xb3656383b71b0a)))))) (q (q (q (q (q (w 0xe320e8c1d11071 0x1d2456387911b0a 0x7b21c6c2150e9a 0x36820e8c16103a2) (w 0x149e00284f38642 0x3c442e829b0605 0x18ac57f8aaf1766 0x12ec11682cb0c36)) (q (w 0x141c17388af1c56 0x12ac13f898f1706 0x1b6c0b086570892 0x31ba181c1d10822) (w 0x22bc11682cb13b2 0x24d4151821504fe 0x1c27945798ffa 0xc0c5c185788af7))) (q (q (w 0xc0e20886db02c2 0x133c265838d1169 0x104436d892e8af3 0x2e241a784328b03) (w 0x25e43c88a23089a 0x35bc37a86fb0dfa 0x39bc326829b0b0a 0xd3e49e88d30822)) (q (w 0x10cc4f483c10f75 0xd3c2da82890c36 0x2bfc0f38a5f01e2 0x3644024822d0596) (w 0x8543c0893d109e 0x141c1ea84bb1282 0x12ac2c0850d131e 0x13c420886db024e)))) (q (q (q (w 0x36441168c6e869f 0xb2c4ec45818ffe 0x1ffc6c885810546 0xd3c2c0c941042a) (w 0x7460b081d10606 0x36fa181c3e11c65 0x10bc4b38d87045a 0xcb44e68979029e)) (q (w 0x34e44df87690ece 0xd3e261898f0822 0xcb46cc897b14f5 0x120471c8375197a) (w 0x24c41a7842d090e 0xf864c784110606 0x162c2c482c30769 0x1e7c65e869d1b7e))) (q (q (w 0x1de4357844d12ce 0x1d244e68979133e 0xc040b884110e86 0x30c4c780c904c2) (w 0xf641db8b048587 0xa6c6d943b58656 0x148a32cc9710f46 0x248c4c780c30192)) (q (w 0xf846ee83e1123e 0x11c0f645238c4e 0x11e0b081d10a46 0x1d7419683dd14f5) (w 0xdd438881e7197a 0x121c24080491c72 0x213c3ff847f085a 0x31c20883e1069e))))) (q (q (q (q (w 0x189c490893d131e 0x11e0e88161008e 0xd4c36e81eb0329 0x2b7c0d7844d0d46) (w 0x1b843a8878d0d5e 0x9841618abb0cb2 0x263c06180c90822 0x7b61808171042a)) (q (w 0x1e8c3ef872b1691 0xf545ea829b07fa 0xc0428682e719a6 0x200c49a862b0956) (w 0x2e0c06380bf0992 0x5c42dd81ec87bb 0xb2c49f89e887c3 0x12ec14d83e1115e))) (q (q (w 0x38ac2838cd30c36 0x2fc32b84490956 0x132c3aa44c9842a 0x1fbc1da81ed0a47) (w 0xf7426488010ffa 0x31c0b0827f1706 0x19320f6c04703a2 0x1c542c287990c36)) (q (w 0x79c3ae82e50d66 0x12411682cb05de 0x24bc6c88cbd0d46 0x12ec3c083e1109e) (w 0x12ac286850707aa 0x263c06180c90822 0x25043ff8215127a 0x744063804703da)))) (q (q (q (w 0x1b2443a404782c2 0x13c413f8b8310ce 0x11c43e88690b92 0x126023887702c2) (w 0xc04435803f1619 0xb2c30d84bb0d9a 0x141c43a822d1bb6 0x12ac5c188671c56)) (q (w 0x11242e484f104fe 0x21f443486570822 0x31c3f580c30192 0x584023804910ee) (w 0x36641eb8d20807f 0x11e21684870902 0x34bc6bf80611589 0x10bc27c84c1097a))) (q (q (w 0x273453389d7008e 0x10443c6878f0f2a 0xfa024c0c307ca 0xb3c16641618cc2) (w 0x297c3cb878b058a 0xf9426182151a4e 0x1e2c4cf8ba883a3 0x130c10a8d2703a2)) (q (w 0x16cc61681a683a3 0x273c243848103a2 0x69e0a78823131e 0x267c1db8d0b1169) (w 0x10443c6878b139a 0x17c5b6874c83a3 0xbe40b580a90866 0x14b46568e730116)))))))) (q (q (q (q (q (q (q (w 0xf542c287d91856 0x74412e85dd160e 0x85431a8411024e 0x144c2a589231196) (w 0xbec68589fe83a3 0x28b44cf83b71b0a 0x1e2c16282cf158e 0x178452f87970f1a)) (q (w 0x6ac12841ed842a 0xbe41aa852f02d6 0x342a0d5c5130a96 0x10cc516838d0f76) (w 0x18d40f683d90356 0x9420d5c4110db6 0x16140b585dd138a 0x10cc17c8c2b0a5e))) (q (q (w 0x6ac26784cb071a 0x18d40e887fb0546 0x152c49188cb042a 0x1b6c0d3891f0a26) (w 0x2b9c0d441ab8822 0x1d643a886e9139a 0x7446ee844c83a3 0x14fc2a08329031a)) (q (w 0x152c28981ab0b66 0x16540d3891f042a 0x248420886db0d12 0x69e2ca8689034e) (w 0x1ccc394816d0bd5 0x11c2da859706ea 0x9742f184870902 0x18d42088049069e)))) (q (q (q (w 0xc0c1f2898f042a 0x2ea44fc8118808f 0x11e10a84c3008e 0x1262c48b1d1749) (w 0x6bc226835304b9 0x1efc37487530f22 0x124c68587c30f7a 0x2e22024c2150092)) (q (w 0x16241ef8ba512e6 0x6ae3ed881e8233 0x248c3ae86a30086 0x285417241d182e2) (w 0x7443d187170d5e 0x5c449182150b16 0x259c3ed8dbe83a3 0x25c44bc899f0d5e))) (q (q (w 0x188c0e8879f0ee6 0x1242db81190926 0x104413082c31576 0x263c06180c90c6a) (w 0xed418081711246 0x11c6ee80c7008e 0x16d458c41d18d12 0x32b20f6c3d9076e)) (q (w 0xf7c2c285970392 0xb3610a825d0bba 0x197c19682d107b5 0x25e44cf844d12ce) (w 0x18d420882cd0f16 0xb3610a81ed131e 0x36940d680611a5d 0x11343ac89790dd2))))) (q (q (q (q (w 0x14fc2a08329031a 0x18d420882cd0b66 0x11c4c780c3018e 0xb36289821503da) (w 0xca41a988d714fd 0x1d4c3c8844d04ba 0x1f0c3de87bf0dd2 0x6aa181c2151a16)) (q (w 0xca42268a8f0f82 0x188c18185b30a7e 0x24842a58513059a 0x11c48f89230822) (w 0x69c02381d11bba 0xfc344859502c2 0x1a24587887282c3 0x2e2201fc161007e))) (q (q (w 0x1c743c8825d09ee 0x19ec10a874d0e92 0x25e44c9881082c3 0x29543cb878b0e16) (w 0x69e61685b304ba 0xdec54385cd0bc9 0x194446287ed06ee 0x224c55d847f0916)) (q (w 0x20dc2248161034e 0x13c4450867b0c52 0x104444d889507ca 0x1d443018c3882c3) (w 0xc04208896710d6 0x172c7258cc2834f 0x12ec54c8c8b1b3a 0x390440880f7034e)))) (q (q (q (w 0x19ec314883714aa 0x19ec5c141a7912a 0x22440d38893112a 0xfc43288a102c2) (w 0x2daa0b0c0250196 0x6c6c081a7956a 0x58401f809c8037 0x2c52012c0cb004a)) (q (w 0x94702403f8b9a 0x26a4681815e813b 0x19fc47984ab0a0e 0x20ac70989611252) (w 0x141a0b0c025013a 0x5b412441ab82be 0x342404c8e1883a3 0x346419e819b00ba))) (q (q (w 0x2b8a02ec081022a 0x1743f982cd81b2 0x52c3f084031296 0x195c22484290536) (w 0x17641588b90a2e 0x172181c9d904a1 0xc0c15188050956 0x5c4183882b05a2)) (q (w 0x23cc10a88df129a 0x584702892912b2 0x94065889d10fe 0xd3e68c8114860f) (w 0x14ba1aac33d06c6 0x1f418a8115006a 0x19441738bc0871b 0xed649484ab1352)))))) (q (q (q (q (q (w 0x10cc29f8bd10e85 0x36843f982f906aa 0xc0a1aac54d0a26 0x14bc0b58031154e) (w 0x12ac1aa831501b2 0x384c2a68513113a 0x134c6ed82d11172 0x104418389371056)) (q (w 0x24a44ac88f3042a 0x227443f81611c0a 0x15e2183c0250196 0x250a1aac6350822) (w 0x148a183c025060e 0x253402e8261099e 0x201406180c911be 0x2b944ba405d818e))) (q (q (w 0x4f408a85190102 0xedc3f98286876f 0x15341da8e551b42 0xa6c02e89370a26) (w 0x23cc065895910fe 0x24a425580bf02c2 0xc1c0638805013a 0x197a02ec025113a)) (q (w 0x267c68f844d1b16 0xb44172871512f2 0x104402e882b09a6 0x58443f821511be) (w 0x30c06480cb12b2 0x250c012889d060e 0x5cc494405d804a 0xa6c1518805013a)))) (q (q (q (w 0x5860128961113a 0x136c6608a6f194d 0x36742e6882b09c2 0x216c53585f30376) (w 0x57a183c67f0c52 0x169466186751592 0x216c4f6864d1a0a 0x261a0afc67f0c52)) (q (w 0x185427083b58b96 0x125c253822b0f92 0x19fc183815f1016 0x144c0b0809d1252) (w 0x227443f86db126e 0x2584314841100ba 0x2760128943004a 0x121c2408e571a49))) (q (q (w 0x7b426189cf05c6 0x2a4a0afc29d0542 0xc1e2398427019e 0xede05d811d084d) (w 0xf5445a87451711 0x33c213850508ca 0x10a454583b7026e 0x253431a84110892)) (q (w 0x313c2c284ab11be 0x109a1dbc8051252 0x2e2205dc0bb08f2 0x27fc3a483df0f22) (w 0x1d4c25a43d7916a 0x1f6c2e787bd0a8e 0xf5c23286230f92 0x18d420881e7032e))))) (q (q (q (q (w 0x8540f688df129a 0x2a2c18383b687af 0x169c2d283d7038e 0x11242148c4f0b0a) (w 0x12ac10a81ed10b6 0xc1e40289290a26 0xd441e082430411 0x259c2268d1f01de)) (q (w 0x1ba44e687530866 0x1f6c3e187bb0f7a 0x24dc41583070c36 0xa84151829b03da) (w 0x1b6c04e815f053a 0x21fc10a805d0822 0x237c44e80cb12b2 0x3be12d8025129a))) (q (q (w 0xbec1ef8b4902b1 0x1d74687872f0d9e 0xd5445a85b70e92 0x7b431a84d30996) (w 0x57c14e82a10546 0x82610a84110db6 0x22d41e0862319b9 0x2bfc07882890866)) (q (w 0x22e411682cb155e 0xa8c0f6863501de 0x85420886db02be 0x256402e809d0412) (w 0x237c44e887f0196 0x944a18025129a 0x282c574824a81df 0xb9438a8717133e)))) (q (q (q (w 0x256410a8b8102bf 0x227443f809d01de 0x2746fa80250196 0x2764125409d804a) (w 0x33da077c22d0596 0x20ac0a789290cfe 0x31c40280bf0a2e 0x20ac0b989a68413)) (q (w 0x24a425d8dd682e7 0x237c4a682c104c2 0x201406180c910b6 0x1a8a121c961018e) (w 0x188c3ae87db0086 0x46402484930b6e 0x20ac26982c31576 0x253431a8411126e))) (q (q (w 0x91c06180c911be 0x2564023821503da 0x2382024c0c710fe 0x25e46d2411980d6) (w 0x1a8c17d832d0eca 0x79c232875d13fe 0x169c11e81c7024a 0x18d420886530c2a)) (q (w 0x293c14e82a10536 0x8f621484490176 0x1f6c3dd80431bc5 0x144c415823d0c36) (w 0x253420880490a2e 0x30c064885b11be 0x8540f68247048a 0x24a4255829b026e))))))) (q (q (q (q (q (q (w 0x2fc43f8959008e 0x2bb2021c0c7100a 0x376c04b804981f2 0x8f610a81ed0822) (w 0x8f445c80431285 0x2534122824702c2 0x256443f805d11be 0x27406180c90196)) (q (w 0x9da021c025113a 0x33fc33c861108b2 0x2a1c16f85cd032e 0x15cc49b82090572) (w 0x18a4063880510b6 0x1164699811482c3 0x65c33c814d078e 0xacc54382df0b9a))) (q (q (w 0x144c0b986290572 0xd3442d844902c2 0x5860638805017e 0x138426d85f30f91) (w 0x24dc46a867f1bae 0x256443f885b0486 0x22e431480c7100a 0x17404e896102c2)) (q (w 0x250c01280cb113a 0x5b43774161804a 0x2ba435185b70492 0x282c68f82d70cbe) (w 0x1c5438b8979133e 0x85426982d105ca 0x256406480c31056 0x10444a688df10fe)))) (q (q (q (w 0x2740b080cb0086 0x33d2021c025113a 0xbac6bf41738d0a 0x8262ba8cda832f) (w 0xe4211ec5751ab1 0x55449642439742 0x9863448c8e848b 0x92144c1550fd5)) (q (w 0x90452a40258506 0x5540a787e68583 0xb5e32088ac8587 0xbae1ef80631a55) (w 0x92183c9551581 0x125c7154351850a 0xa8c07743558c56 0xede30682768723))) (q (q (w 0xd444a680670139 0xf060398370813b 0xd441ebc2791171 0xd4436b43db813a) (w 0xfac00543db87b6 0x18c53e43dd87ea 0xbac1ad43e187be 0xd4470242eb86ae)) (q (w 0x11666a785be889b 0x19fc3148a371bf1 0x2741ed844d1252 0x282c734409d86a2) (w 0xf6e37086df133e 0xb9c0d5444d82e2 0x11ce2708c108357 0x23cc4d481ab1436))))) (q (q (q (q (w 0x29fa0d5c9290cfe 0x1d7223cc33d0332 0x12061638adf0d86 0x174065804712b1) (w 0x11e43f809d113a 0x11c02ec2791c75 0x11e012892912c2 0x58204ec2e11591)) (q (w 0x11c065c6570506 0x69e0d381ae82c3 0x4520b0c1611c09 0x6fc04e448780ea) (w 0x302a04ec9250376 0x122e289854b0b96 0x11c0b080cb1251 0x18b40f08ce8808f))) (q (q (w 0x32e6768655174e 0x1ffa0b0cdcb1141 0x31c3fe4493818e 0x11dc09a44b59126) (w 0x12ac0658a0288ef 0x2b5c62740cb856e 0xadc2558cb9027a 0x147a065c0cb0d16)) (q (w 0x28dc70944bd847a 0x10c41580470c52 0x27d41eb44c1804a 0x9441584c112c2) (w 0x1744b043d78086 0x9402383d70cfe 0x1a1c53140258086 0x229400a8da28087)))) (q (q (q (w 0x19c012404789b6 0xc82012c351129a 0x207a02ec361072a 0x216a033c22d10a6) (w 0x37921a8c5531a2a 0x6bc370844d1416 0x1306344861887af 0x652264c85d1765)) (q (w 0x311c56f40418082 0xb8c692844d0b6e 0x65610a829d0542 0x2e24020858b1acd) (w 0xb3c34c879115be 0x94418186fb058a 0x8540b88061032a 0x5c426183d707ca))) (q (q (w 0x18ac4624041842a 0x191c01a8666832b 0x18642958da103c2 0x2812171c31114ca) (w 0x111a1ebc0d5083e 0xc7457984f7806a 0x18a4460899a8a33 0x144c2a68a648a47)) (q (w 0x169418b85308af3 0x1f6c2698c228b17 0x126c2568dd48b2b 0x1fda2d3c4b10b2f) (w 0x9da2dfc4a30956 0x13d22e4c2df0476 0x84407744f5845a 0x12c46e445e58542)))))) (q (q (q (q (q (w 0x111c46489968bd7 0xbc22f9c4b1140a 0xc5c1c28011002a 0xbd42224603863a) (w 0x440058bc9002a 0x2e0c4664611870a 0x2c5c22846278d12 0x10741c282f28cb3)) (q (w 0xcf4189830b083e 0xdc41b98441066a 0x59417a46618aae 0x183c20f8543166a) (w 0x1104223802d06c6 0x28f2330c5570cc2 0xb2c0918c490e0a 0x10c31346678986))) (q (q (w 0x1abe20e86028c4f 0x105e2658417089d 0x263c34b86bf0199 0x114c0228aac8d6b) (w 0x113a35ec32d00c2 0x3ee35a80fb0832 0x3ea00dc0230035 0x130c4bc86bd02aa)) (q (w 0x8e10a801b029e 0x3e405581550d69 0x3ee10a86670036 0xb6616c818f1509) (w 0x141220cc0dd1bf1 0x7143088b0b079e 0x111c18c8033063a 0x1412308c441083a)))) (q (q (q (w 0x151c1ea8603079a 0x2cd4028835f0ae6 0x40c0cd811500be 0xd7e22382f9069a) (w 0x97235ec0331319 0x2acc1f485b30f2a 0x1441af87e10a8e 0x21fc08a819b00d6)) (q (w 0x9f430787f311c2 0x107c20e88050d7a 0x256425184470882 0x1b0e0a3880c8d7b) (w 0x45407582730cb1 0x85410c87ca84e7 0x1c64533835e8cb3 0x66c13b82bf05ca))) (q (q (w 0x21fc10a87f311c2 0x1d44139435f92b2 0xb42b989370f46 0x9f443f835f063a) (w 0x107417c86bd0546 0x184c207860f083e 0xd342518441088e 0x18603086a284e7)) (q (w 0x9ce20c82731251 0x23cc3d381031185 0xd7e139841910b6 0x209c2588c9f0be5) (w 0x9cc1af869311d6 0x31f2139c89d0832 0x3404415435f845a 0xa8c1af87590f86))))) (q (q (q (q (w 0x258445c89ef06bf 0xa1c0d080bf01ba 0x45403d8e0e8833 0xa1c20c8b5b083e) (w 0x102c282441984e6 0x22e41af88048ae7 0xd7e05f80dd12c2 0x113a20cc4191139)) (q (w 0x20ac38484d3151e 0x103c4b088b909ea 0x3ac139835f16b6 0x9ce494889d0832) (w 0xe1417a82f117d5 0xfec008800b002a 0x27dc28682e70f36 0x9cc1afc68b0946))) (q (q (w 0xc8c5f542739252 0x38ac659860b0833 0x98406f854b0a1a 0x189c26084a30d12) (w 0x15c08a44f58086 0xd0c0498a7f00d6 0x1dc449281e31972 0x182c01983a118f6)) (q (w 0x30f41eb844718c2 0x3742588137027a 0x10c14d82a30ff6 0x22b43ab8bd680af) (w 0x21cc10a805704fe 0x24b40218927050a 0x112413984f51122 0x189e01e87b884e7)))) (q (q (q (w 0x241a349c6d102b1 0x1d3a351c02504e6 0xb9c48146bd8b0a 0xa6c151885d0b7e) (w 0x1b364ec8d628d93 0x23f41aa82150d92 0x21bc482822d0596 0xa140218a571706)) (q (w 0x242c47d86a30d12 0x942248273111a 0x17ce06e85f286ab 0x10fa351c22d1ac5) (w 0x1b4624d86cf883a 0x1eaa36bc0d30eb5 0x2a3c227840f172e 0x1b6e07b89990e12))) (q (q (w 0x1b764be89791325 0xe14373c41d0c29 0xa42382c16702d2 0x2c00888d905ea) (w 0x18a438284e7002a 0x1b6c41142919ba6 0x341425888b1112a 0x9fc14d828d05c2)) (q (w 0x2a6425d82bf0086 0xa8c37a8d628db7 0x1ffc43b8df70dba 0x22c42b3822d1046) (w 0x1b6c32884b1112a 0x14546e982910b8e 0x9fc2b2855d0f36 0x13c422486190086))))))))) (q (q (q (q (q (q (q (q (w 0x165a148cbfb0c52 0x75c2fb451582aa 0xa8c3f745978b42 0x1b6e0dd8ad88b43) (w 0x2f52382c2bb0b59 0x20c4427470f8c56 0xe7c223472782d2 0x1cce314899b118a)) (q (w 0x1116298857f0889 0x24922bfc4db18b9 0x10623a2c49b095a 0x231220cc4a3187e) (w 0xf0c29f470f8e1e 0x2fc537881e8e9f 0xa6c14187331122 0x1c123aac6b709da))) (q (q (w 0x2b24141827f0db6 0x2edc30487b68eaf 0x15742cc8a3513f6 0x128c32284f48eb3) (w 0x32cc305841889eb 0x14a220cc4a303de 0xe1417a45298946 0x1d7e2708e468c8b)) (q (w 0xa8c32884b10ffd 0x1d9643b8d630536 0x3dc4c888891479 0x86c0e3476785b6) (w 0x1dce040836c8437 0x1dee2588cb918f5 0x111a3c0c54d06e5 0x144c2b8478581ba)))) (q (q (q (w 0x16140b585310a66 0x2d242f181af05f2 0x14ce1a6821700ca 0x1e261fc83ef171d) (w 0x20ba36bc0df0dad 0x17ac3ff46dd8dba 0x22fa2f5c84f02aa 0x158c532479587de)) (q (w 0x7400f85248f33 0xe641ca852a803b 0x2c17a401f8812 0x128c20c850c8813) (w 0x1e8606f88e68833 0x1ffc3d3c1471045 0x1ede1ef88dc8f57 0x1f063d18cd70f3d))) (q (q (w 0x9623edcb350229 0x202e32987df96de 0x32da3bdc60b0ef5 0x18644a146498c92) (w 0x6bc03180969067 0x3c40f680ef012f 0x8543b383db01f2 0x5c4165866701f6)) (q (w 0x24bc4a389410986 0x22544c78921127a 0x19ec34388ef10ee 0xf6e01288331286) (w 0xf6e1ed8d911c0d 0x15b449086870521 0x27a2148c3db0ade 0x1bec4cf877914f2))))) (q (q (q (q (w 0x190c5cb48338dea 0x20cc3b28d2d0c16 0x190e0b8822d0b0a 0x193c2588d050bd5) (w 0xa8c67145eb8c9a 0x30f44f487ff0f86 0x190c2f5860b0c36 0x24bc4a381710986)) (q (w 0x225443b8921045a 0xf6c2b7856d0d0e 0x15bc13f88b10522 0x1d54462429187b6) (w 0x13041af856c87b7 0x250c14182911286 0x15be34489428523 0xa42011c0230081))) (q (q (w 0x106703868714c6 0xf6c25887570e89 0xf6e3148e070082 0xdec06e87051ba5) (w 0x112429188c50e66 0x18a470382830082 0x12c43ab85148a47 0x381c02083db0a46)) (q (w 0x5542f9880887b7 0xf6e02083db125a 0x113407c80f1012d 0x1d9c11680fb0d9a) (w 0x1fbc0f682cb0cce 0x16ec10a898f0fea 0x2c040aa84c302e2 0x9fc1448e31075a)))) (q (q (q (w 0x381c02085f3004a 0x25e703828307b6 0xb2c07dc22d0d99 0x9fc44888ad0546) (w 0x247c2f987fb0506 0x25c4398927042a 0x25e0208e0707b6 0x8b416580570d99)) (q (w 0xa0c13f8891115a 0x19ec496891f0522 0x21cc0208927042a 0x219a02bce07012e) (w 0x202a0f6c8830596 0x182c3098c7b073e 0x39c15b8b87088e 0x22cc01143ad8962))) (q (q (w 0x974165878b14aa 0x9fc16e85b314be 0x38841f284c30c2e 0x30f40128b130c1e) (w 0x8c10a8b128047 0xd5c5978d268047 0x1b84395878d152a 0x25c43e0435787ca)) (q (w 0x2b44450821506ae 0x183c17c802315aa 0xeb461e84470c16 0x19ec31a84b101ba) (w 0x15c1488b0f0586 0x2c4470380970082 0x298c27a402380ae 0x8c14884490d12)))))) (q (q (q (q (q (w 0x15e20c80228083 0x15e02b835f0045 0x37e204bc4d30ecd 0x8c02080e10196) (w 0x13c402b867f04e6 0x922011c2910046 0x1b640bb81b9053a 0x3e40ba81931a36)) (q (w 0x2b1c5428b7904ca 0x116a02bc22d0e16 0x181450f40cb89be 0x5de0b88301190a) (w 0x2d720c9c41b08b5 0x2bf43f641b98b86 0x255a148c28304e7 0x1a8413183ad831e))) (q (q (w 0x25f44c7863d025a 0x5bc0b6897f0e2a 0x8b412580c10492 0x85417287171416) (w 0x18841d68a8487b7 0x25f44c780c107b6 0x5bc0b6824b0e2a 0x1c5c505822d0492)) (q (w 0x2bda0b6c21505ca 0x2024296861d0b0a 0x1ff43ff86830a26 0x25440b5816d0ff6) (w 0x8b436686170492 0xb9438b897f1416 0xa4441687ad042a 0xf6e0a3880682db)))) (q (q (q (w 0x3cc07684d518fd 0x8b430e81230dca 0x363c24286b481db 0x11364c7869d0e72) (w 0x51c3fd86831011 0x5b41ed895101da 0x25f44cf8a0b12fe 0x85417287150e2e)) (q (w 0x3b614887ad131e 0x5b63fd868d1005 0x1216495868d12b5 0x1c2c563828b0f39) (w 0x294c3da81290322 0x8b4060812f16ae 0x1a844ff41298c3a 0x119c1dc83930256))) (q (q (w 0x1b9432d8b5715ee 0x81c106899f0f6a 0x92c07786f5158e 0x2574094c61d0252) (w 0x8b4341868d1292 0x1a04094892c8257 0x12140958923124e 0x1eb44c780ed02da)) (q (w 0x196a076c291045a 0x2b1c4cf87b50d72 0x8b412580ef0dea 0x4bc5ab41298c3a) (w 0x377c0228d1a8257 0x1c2c4cf8123152e 0x31409587b50f52 0x21f430e81290182))))) (q (q (q (q (w 0x21cc341868d1106 0x263c07688810fd6 0x30614887ad050a 0x3041648e43103d) (w 0x1e8421f40c58c2e 0x31441740ed888e 0x30606082cb0592 0x3043f781471025)) (q (w 0x31616180c184fe 0x1772095c10704ed 0x16c0ce412f8b0e 0x2fca0b6c5410a7e) (w 0x125c283420d8cfe 0x59c0b486148517 0x2234012888e82cf 0x13d6199845a89ab))) (q (q (w 0x145629681df1959 0x13d2291cb4f1a59 0x137460844f589ba 0x1d8c01289028b77) (w 0x116c30785468bd7 0xe141788d408be7 0x7144818011002a 0x1374641438587fa)) (q (w 0x199e26c828a8c87 0x131e26385b50cbd 0x1a762e5833f0a7d 0x1a86153829f1a1d) (w 0x14fa35ac4df1ae9 0x34d235cc5130a96 0x74236ccd8d00b6 0x73c4ff41d18556)))) (q (q (q (w 0x8542f181a90716 0xbcc17a845a839f 0x170432d87408557 0x1a34531438b8b66) (w 0x43c5f0845e8e0b 0xb9c669885d0c16 0xa8c00b84ab02ba 0x30ec39f86890536)) (q (w 0x1d6c39282850a22 0xb2c35a874082bb 0xc04398472b857e 0x30ec39f872b042a) (w 0x1cf41c28d4a8e57 0x1943c986430e56 0x1a24333815d108e 0x144461d82150e7e))) (q (q (w 0x1d6c13f82850eda 0x18742c1415d8e4a 0x53c40643858596 0x14ce1f485328b07) (w 0x822395c54b0a5d 0xb92104c6210c3e 0x18042be4731854a 0x152c191473382ee)) (q (w 0x4f43c383a1166a 0x3740138447022a 0x183c14d8a01094a 0x51c3f64745883e) (w 0x1d5e2ae88e28eab 0x1dba3b2c30d0b5d 0x5a4142827f08fa 0x1d9e00780090026))))))) (q (q (q (q (q (q (w 0x30ec425854b1c3d 0x5a40b181bd0c6a 0x1e8c1ab416390ae 0x210c424829b0602) (w 0x106c392815d0b5a 0x18a44e081670a96 0x215c10a816310be 0x5a40de884f0e4e)) (q (w 0xa1428887670e76 0x2400782830f0e 0x1c145bd41678026 0x20340a78849109e) (w 0x59c0e0816902ca 0x6f600780090026 0x11405580211a35 0x92c0d181e90043))) (q (q (w 0x2b1c172812314ee 0xe2c3e1871d0e16 0x4c165822d02a6 0x187441e800f0012) (w 0x1db20d1c84f054a 0x3c004801304fe 0x68e0d188488717 0x15442ac81630a21)) (q (w 0x3c0048013109e 0x1e7414188368f3b 0xeb425f41bd837a 0x6c06185fb0b12) (w 0x25c46968a890a4a 0x210c18083571416 0xa7442487e91882 0x213c15082a30eba)))) (q (q (q (w 0x5c416386cd02ba 0x214441e81690a2e 0xa0c3c3822d0596 0x144442b82150716) (w 0x4c0078009050a 0x5946388a7e8037 0x24009876f0382 0x2e0c3b744bf801e)) (q (w 0x212c25f88490d12 0x3c00488630036 0x10c3b7401b8026 0x59c0de885f0036) (w 0x2400987670e76 0x1c140d1401b801e 0x1c9c431835110be 0x5a442d85510a82))) (q (q (w 0x170c1a3884f02ca 0x15441c585430a82 0x6c0b48165109e 0x3c42d82830f0e) (w 0x2dea0b3c0130012 0x59464785570cf6 0x37a20d1c1c102d2 0x1042a58a7f1382)) (q (w 0x217c012873d0346 0x213c142851102c6 0x2114141878702ce 0x5a40b2885b0036) (w 0x3c00480130382 0x3e2cc85bc8013 0x1412009c4df19c9 0xca46a3401b87fa))))) (q (q (q (q (w 0x58e2548c9c8083 0x8b406180c90005 0x5960618d728007 0xd220b3c47f1481) (w 0x2f9c27c4169877e 0xbec2c6896a8347 0x7062528446837b 0x29fc2a08e43052d)) (q (w 0xff428643518a96 0x2cac4d7812e8717 0x12945c2412f842a 0xaae00482aa897f) (w 0x1cec0ae854b0edd 0x186414184030f0e 0x175c3e486890a1a 0x241bc837d0706))) (q (q (w 0x52c6ea87930956 0xdf41c1880d028e 0x1f220aec00906f2 0x1c2c09187870506) (w 0x41c3b686e50f86 0x137c3a0845f01d6 0x57439f82ab0976 0xde41be82f30706)) (q (w 0x24920aec00905ea 0xdf41c1815d0b06 0x18f20aec00906f2 0x12340de42ab8906) (w 0x14fc0fe85d2837b 0x155c5f145258a86 0x160e2b08a708a87 0x175c3e48c3b1766)))) (q (q (q (w 0xdf4178838305ee 0x162631a800906f2 0x1c922c6c4a5087d 0x2fac2f547279876) (w 0xbd417885890e7e 0xe0c1bc837d02ba 0x160c39345898012 0xbdc2eb85eb0e7e)) (q (w 0xde41be815d05e2 0x148a393c0090706 0x1bfc52086390bf6 0x160c392858702e2) (w 0xde417b85d70c6a 0x10fc23f8443017e 0x1c9c00482f105ea 0x1cfc2588dee8a47))) (q (q (w 0xbc4393843f0a46 0xdf42c4892505ea 0x2384004838306f2 0xde41be83831cba) (w 0x20c1b745238012 0x148c28887c90ad6 0xe0c72e82f305e2 0x148e004837906fa)) (q (w 0x150c3b7456b9c7a 0x1f242b582f304b6 0xde41be83831cba 0x1e1a2b5c2f70012) (w 0x15ac3b6852304f6 0xde41be83830f92 0xebc551427b8012 0x2b0428843af8656)))))) (q (q (q (q (q (w 0x15ae0ee8b028a47 0x148a2c1c1e30a62 0x9439f87131876 0xde41be815d0ec6) (w 0xa0c3c380090706 0x2ecc2a58a708a47 0xbdc2eb876f0a46 0x5743b1802505e2)) (q (w 0x241c1837906fa 0x163436180168a47 0xbc417a85230e7a 0x30ec39f45898012) (w 0x14942a587250046 0xbcc17b85d70ede 0x1cf41418787069a 0x1d8c14285110a46))) (q (q (w 0xe0c1bc837d02ba 0x35422c6c27b0012 0x162417a82f10c6a 0xe0c1bc85230e7a) (w 0x152c6ab46398012 0x8c314867b1b42 0x16242c686390e7e 0xa0c291873d050a)) (q (w 0x1d8c17882f70bae 0xe0c1bc837d02ba 0x9ee13d834d0012 0x137464342f791c2) (w 0x162626c8c868a47 0x1b9a2c6c5fd08a1 0x19fc14546398c5e 0xdac4308a708517)))) (q (q (q (w 0x35ac6c486ee8d87 0x1bfe06f84428dcf 0x545ea800b04f5 0x143426d83f5197e) (w 0x9ee341850705ce 0x1c4e505897f1b79 0x2e3a392c5fb0c79 0x2332393c3f307fa)) (q (w 0x305c30c473b8a52 0x111c4cb860b073e 0x272c21747638882 0x6e23b3c9cd12e2) (w 0x1ab44b041b9867e 0x13de01c84f68d5b 0x27a3b7c31111cd 0x1e4e05483c5878a))) (q (q (w 0x251a3b7c76f18ed 0x62e120818b1706 0x62a3cecc3b12c5 0x24b434484a309ee) (w 0x854398418b8e8e 0x251c382895d09ef 0x20bc50588e90e2e 0x62c4b182a514ee)) (q (w 0x1d1c49685db04b6 0x62e4b0816b1106 0x62e0c5828512c1 0x106c01c80350885) (w 0x1e860dd85d28bb7 0x62e485818b0d59 0x117c23683c70c05 0x116a1e3c41b17ee))))) (q (q (q (q (w 0x20221e6c53f079a 0x396c5f146ad893a 0x12bc24e800a8f83 0x1fa619f8aaa895f) (w 0x24b4332c4b10cc9 0x20362508b729017 0x20be05780b50265 0x35a419c4710249)) (q (w 0x1cc3a040d7883e 0x4d4525813c907b 0x159e2b384189083 0x140a421c4d911b5) (w 0x1caa422c3f10d1a 0xc4c37f472b8a26 0x127624e84408dff 0xa8c4048c3d12c5))) (q (q (w 0x3740e04849854a 0x212e25285048383 0x1ae2427c5651a29 0xd2a29cc5130a72) (w 0xd2e002807d0f02 0x37623c0c969030d 0x31c0af485180ea 0x291a42bc8070f5a)) (q (w 0x1a145d1485b8136 0x2186080845e90bf 0xcce5dd83330015 0x111a434c0dd0ea9) (w 0x36dc25088691962 0x107434184e11022 0x4f43088c9090d3 0x28043e689f10382)))) (q (q (q (w 0x18ec468829b0552 0x1eec3df897f0f22 0x224c2c3888b0852 0x21ae5b088108c23) (w 0x1eec308897f02cd 0x21a4450861d10d6 0x59e20d888f1126 0x1b92434c317184d)) (q (w 0x222652a8a0114e6 0x36da448cb451141 0x2042452c3fd07e6 0x2e0c44a48b38296) (w 0x1c746b0813c916b 0x1b9404287c3011a 0x2fdc06784bb022a 0x210245fc2cb02ba))) (q (q (w 0x2306047831b0b06 0x36dc25488bf01b2 0x144c44f88371086 0x317a45fc865042a) (w 0x4f2462c37b0952 0x2ec4019852d17fe 0x23146db8a710932 0x22fc080810f02ba)) (q (w 0x2d1c23e8be3067e 0x1a0c450868d1136 0x152c13f8513050a 0x1a2444a829114aa) (w 0x6ec0b648bf916a 0xd1c29683c90b5e 0x16453883151762 0x232600385130f82)))))))) (q (q (q (q (q (w 0x144c46484a91181 0x1cd45ff882e9183 0x1e04395852d073e 0x1644608787016a) (w 0xa1434687c1021e 0xa442a5827f0a26 0x22fc45a8689112a 0xd1c29d83208f03)) (q (w 0x14ee59a8be306c6 0x5b41b883c30a49 0xc843c38479067a 0x14ec08a80dd019e) (w 0xa14341868d14e2 0xa442a5827f0a26 0x22fc45a8689112a 0x6ec1a844798f02))) (q (q (w 0xe7c1a38cad00b6 0xddc289854b061a 0x16c40a8c2a80b7 0x1a3423c83770a4a) (w 0x152c14288b50d06 0x16e45f88950a26 0x16c06c86310229 0x152c28982910f02)) (q (w 0xfa45a2405b912a 0x1f423f87cd1116 0x36408a802700ea 0x1b9423381ce88f3) (w 0x1a643c887c31482 0x1c0c383870b12fe 0xa7c2c3861d04d2 0x2542da85b7070a)))) (q (q (q (w 0x12420e7c2cb042a 0x290420a8469071e 0x25c44bf87370a3e 0x8d428782650e06) (w 0x73c0c683ad0a82 0x16cc2da847901d6 0x161c14d829f054e 0x49c1c280950c3a)) (q (w 0xa441658215113e 0x228444d88650d12 0x1c141428619110a 0x225c443827f1c86) (w 0x6402d889309e2 0xe3e4d68dce8523 0x26a20ac0d90229 0xa4444a44698402))) (q (q (w 0x135469880228523 0x1a242864479911e 0x22946e74491913e 0x11e433388110922) (w 0x227c02d8689050a 0x190c0a887cc88f3 0x392c25584d50fda 0x227c34484790946)) (q (w 0x261c2c3889088f3 0xf0c44d821308b6 0x2c8432183d5077e 0x224c23c84dd0a16) (w 0xa4430b828100b6 0x142c1e7802e8923 0xdfc03a81c5022a 0x14ee45987cc879f))))) (q (q (q (q (w 0x185c248810d079e 0xf3e13f847f0522 0x1c06c88c51b69 0xf3e40883cf0eaa) (w 0x2042248cdeb10c9 0x2684520438f871e 0x2252318c61d12ca 0x102a39bc2910aae)) (q (w 0xa6c166813d011e 0x8541c2850d05ce 0x16c4498a550c2e 0x1cdc1e784790522) (w 0x11a047c0d90bae 0x1a0c28382e7118a 0x1c06c808f1142 0x1a0c1da4047879e))) (q (q (w 0x1874308886a811f 0x223c6db808f1142 0x106c20e81670632 0x11e461f80df088e) (w 0x16c0d0856d079e 0x23e2eb87370522 0x1ddc28f86011ab9 0x222c30e8a410f5e)) (q (w 0x224c2c387370df2 0x23c446848f00b6 0xc6602387ed08f2 0x223c3e6806519c1) (w 0x136c26f83d5038a 0x228434185070a1a 0x23c446848f0632 0x222c1e780470fda)))) (q (q (q (w 0x11e402d88930e6e 0x2252023c2910922 0xa44023889b0aa2 0x23e5b98db6808f) (w 0x373c148c8a50a19 0x1d5218cc8a10d06 0x20446db83190952 0xc6645084db09c2)) (q (w 0x22321dac4a504e5 0x129407b875312ce 0x1b9444488110f7a 0x295418c847f0976) (w 0x227c25184d4879f 0x22221e7c449079e 0x392c6db889f0952 0x11b41e7888f09ba))) (q (q (w 0xf3e18c84bb08fe 0x1944478ce11119 0xc8c3e684d90382 0xf541fd84071b6e) (w 0x219428682e71116 0x224c142868d13ee 0x11b61e7804700b6 0x29043d4899f14b1)) (w 0x1874139846d1136 0x295402d88930632 0x4e7 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,51509329334361160360861263422269071366),(4,163),(5,119860593524869),(7,1139543212379906212),(8,119860593524871),(9,1148557009174143191),(10,119860593524883),(11,702641815212294172),(13,1013431976714674321),(14,1603340847749865477),(15,594281345004146902877802709192),(16,19948973304261590716178453),(17,9335079439123485098071),(18,16979255381),(19,990895282651840645),(23,8154397711225463095432),(27,70126147164364328548991125),(29,59243416400319521383055493),(31,9408884439714383716527),(32,1044949476249313351),(33,139104932995303),(35,1121520014354063412),(36,26297162171439285639913479),(38,999917328266281095),(41,792725353370058887),(43,71946615457366743205456400407167615016),(45,1121522216397602868),(46,954878033323925636),(48,122406432757876082136391684),(51,11437990184798850048053),(52,9740317759665520820228),(71,633898146196772227104040714292),(74,38388006967750141495722032),(75,69824827285535),(78,5192928284427686386337893229895776),(86,10404368998033204142103),(92,100067639189659),(93,117661972979867),(94,118209647952019),(96,1157563659410702432),(98,141304157642908),(101,1148541614467727558),(104,120960574455955),(107,117111143178387),(118,70126147137343280272277672),(119,4685743240939995267092),(125,30527664611780744414887977),(126,767606847874518221259964399634),(134,117659959222405),(140,1116972981668618372),(141,9224371956933029240979),(143,1491011),(144,1396185707164614678),(145,1396185707164639254),(148,314474553079592963810383011860),(149,968378385771675814),(151,37783433377478384651042857),(152,9335178533710866424028),(164,10470162529),(166,631419243840446821342454792354),(169,4686035998005652791334),(173,614056042328513177039824937013),(174,968354193227153521),(175,38386863039906499495591956),(176,9371756723147742289941),(177,1013431975708008605),(178,14647097636781151133702),(179,338959125015228926174131313790994571206708),(180,1035942826683719814),(182,71939646596776408078729384),(185,1148550411231879313),(186,1387164214124494893),(187,30528992889953937791459348),(188,10773348923201055662084),(189,10773348927599370608644),(195,810742502202318980),(196,1026915284316102788),(197,139649050722388),(201,122060220833990),(202,77380587588826833874542796),(203,262470492369558262365773406226),(206,819750800968704134),(207,131404995559591),(209,29319919527918515213860884),(211,279803768023152502811975254024),(213,1148557009844174920),(220,8892375605650516533455),(222,114860497212371975625351241),(224,123709353918621),(226,1013429776952729733),(227,102266259734690),(229,71946493676245762537683182017566621702),(231,21104030014092485080406230992750428182),(232,11363757328498919055401),(233,1603336999258267693),(236,1139534415078654100),(241,1067474069576982676),(242,122060220301447),(245,1657386790648406055),(246,1144014372185038888),(247,77380587633869427754893521),(249,72543223797123918272233608),(260,37783470270965980770877486),(262,77078356133924276428062926),(265,131951059410985),(269,8892168410377017901201),(275,131953274978448),(276,139653010940118),(286,279807395833728110513388732462),(287,837769598330101906),(289,59152937974807478921969944492704645156),(290,139653010145309),(295,128150748948012475185659933),(302,1657386792661942313),(303,1711436585126035509),(304,1139547610426384585),(307,1400666216913584157),(313,75263934310245516763168820),(314,105014636109975),(317,9408961005855583207625),(320,426024),(324,92369446510632),(325,1148557008301703387),(328,77379554481081213349142580),(330,1157563659545428159),(331,1144046262788087982),(332,71637304344289428509073540),(341,14020088513048997437500),(349,860291444757594268),(352,16711589942),(353,1278049),(355,4169419054460850004009),(358,990895282651799685),(361,144295676237479092629783422816950273032236),(363,15033876534),(364,11437553313092724973609),(366,9187550532977523703905),(367,1148522920622260386),(369,5132066193989583901000432711270568),(371,140752589652175),(372,262470492295739760873408970758),(373,3657476037802967013552518815928230494878187526),(374,127008023060627),(375,27381235811),(376,887298196832829572),(377,896305396087570564),(378,950348591616016516),(379,80273342496881),(382,3969679664935280474793129573946818688950059052),(385,2287666510257906286612),(387,1144007222541082709),(388,76473007717346079250292900),(396,9187491981231142191156),(399,1026937276964864197),(400,954875284611965060),(401,1026932878649892996),(402,1026937276696404100),(403,564564738657337360201624387716),(407,71780786473970803196903463473769521158),(408,1468220762757849094),(409,8043748802220925706402),(411,7674777890300112208007),(416,122060220784775),(419,963883583378350214),(420,1035941177416278150),(421,567041223198826935265332330629),(423,1116979029318107270),(424,616566683636723465278641782950),(426,9372085527155850346583),(427,566268244598924268051997398369379956424745),(431,139104395993301),(435,117112082899092),(442,15053020595190753755202),(444,923326993851793540),(446,932334193106534532),(448,15033860148),(449,986377388634980484),(450,38388006967745190941876272),(452,14021056788617746849869),(453,1153045214430601361),(454,8560320698774203842693),(455,9445818456959444484148),(456,4685720721842011086868),(461,37783101282031965672456265),(470,2150098843603716459575852614696964),(471,103375259033023050030850116),(472,1657386792527716400),(474,1013431426488893492),(475,1130507972356915350),(477,1842030525603495980),(478,120960709206212),(480,1044949476249747591),(482,7711671364700213444744),(483,4685803661782613165132709253791876),(486,70126220951342273326080198),(487,9187491981233894096948),(491,139102516387987),(493,138548935098399),(494,1013429776953188485),(496,2292140091872566547532887208828933),(507,1117025213370474697),(511,8892253978219175354504),(516,65894242622850079749456006),(521,1531292598890307652),(522,86321730224261),(523,1540300897656692758),(524,77380587588826834210037960),(531,981902380739747986),(546,39216871107069651019518920144064970920),(550,2535563671855190644012429787316228),(555,945888953394594157173219557438),(556,38085258972469627871150124),(561,70126220933327874010955926),(564,131405465116806),(565,129661795582611912733114394),(569,1153061707440578761),(571,8228238769199542075532),(574,75264155684704446714396840),(576,402913099930017104501879787373371544715268),(578,9482761497890326970464),(579,82473305383045),(581,1148554809681158351),(585,1035913681906868245),(590,986405430476644500),(599,995412629462950021),(602,8412526031313100775445),(606,59152937974807478921969945592753242158),(607,1013428127954018461),(608,139104932921569),(611,14093884491595690663998),(612,633901773084934053431959060580),(618,1139528367697461300),(619,4612068869479248314397),(628,1026937826452086931),(629,1144037465621504206),(630,1148557009912176828),(633,42041541452770861791971978035911262340),(634,1013428127752904905),(635,11806479219254102499369),(644,77380661434356521609183406),(648,756685010740740136),(650,71335183677961894102368397),(652,8560320698775479427205),(653,3210116313280386842655),(654,70126184003803232857030790),(656,17047486590),(657,1013428127752904839),(658,76775645027646455489872070),(659,42041541452770861791971978035911262343),(660,77380587629359780612186260),(665,500950148459655933253255014664144809173009),(668,9187550532977523728510),(669,12080775220),(670,7785431311700773118084),(673,616563963369035775440288284806),(691,5192923331458935511643034457014441),(693,990887036851560596),(695,141304224596193),(697,594279229125681128751108784272),(700,1040457422299799716),(701,42041541452770861791971978035911262355),(702,12544240880419607224340),(703,77380661420846272550281435),(704,616566683599501159923202826281),(705,69219342092158518741409940),(708,1013430327111729287),(709,9335083949870810767524),(710,1540298698364862486),(712,13134644785966536564809),(713,13429734148748914294828),(714,14094852773211485233174),(715,77380587593335930254500013),(720,819740898182479925),(723,1139532216055480348),(726,77078356174462170833584300),(727,1135039063399170220),(728,1657454962584436784),(733,1153045214095073481),(734,1085497268072390820),(735,1139534415614607388),(740,77075920906969478210011286),(744,77380587633869427754934492),(745,1144046262788145326),(746,1144045712428351662),(749,118211795525765),(754,4685981931720245878804),(757,9335034403677772824780),(760,77380144857964065217847501),(761,8781690632659889864870),(769,1031444175731146949),(771,1945622115810689074),(787,51178016225478991900676069276831260692),(792,314474553079768622890031177759),(793,1144052860663316666),(796,1148542164492001458),(799,138551150149807),(800,12214607926),(801,1153045214095073425),(802,65894242622850078675615876),(804,636377653311096785366848798888),(805,1013431420514975772),(812,92368641335345),(816,75264155657681749908463764),(817,9482775003198496850098),(818,9372085521660507045985),(819,1153060607929049303),(841,1842025026166161424),(843,1751936540138848260),(844,3481897),(845,1769950938648330244),(846,9408884439714182652111),(847,4612100396326377136148),(848,2576175536713622981926657091674158),(849,11363649245956488470569),(850,3318039),(851,1842008532686258180),(852,1603340847750471748),(853,15385147558010427047996),(854,9371941405372919562268),(855,1031441426817859781),(856,38387896287284599256899625),(857,4169450593402741030960),(858,1148557008301646014),(859,136904230830134),(860,1121527164602982598),(861,3318025),(862,1031448570488528965),(864,2629943),(865,623994323909329235073845215428),(866,1143996227424780340),(867,3350811),(868,633901772974222060485586952245),(870,30527664611779644701933609),(871,120960977641668),(872,139102919499972),(874,3252517),(875,1080981018557595760),(876,1148550411634647175),(877,12819284141),(878,15238154588465184563255),(881,1661854653530537992),(882,1720444885033271351),(883,1000371008844342418965220769836),(884,3547433),(885,126035017979635242799349786),(886,1783483730447679532),(887,1819512527466643500),(888,120960709206164),(889,14352044320389790793794),(891,1715922041267961924),(895,117112082866309),(896,2576145827664243249198766473297964),(898,136905372786913),(901,3547447),(902,16644177951),(903,633901773527669423099382169712),(904,14942340130748496445506),(905,15385147558008749203492),(910,3547457),(911,228702579818544),(912,8892375604550803300525),(913,3318087),(914,1711436584522055740),(915,9371959419221404950654),(917,1121523316177797284),(918,4169450589554852831249),(919,3481929),(920,1441220604396478512),(921,102762421292392473237463060),(922,138554573168781),(924,14610298737421724516418),(925,77380587629365827926139028),(926,954843394345042004),(927,1134987379439861884),(928,1143994578694602878),(930,338959623475702586111929116847722774110260),(931,17046683745),(933,267425577257171169380632272937),(935,8560329705973995921606),(938,98966515908639),(939,616566985794377865346520776836),(940,77380587629366377950445736),(941,1080944183911415920),(942,1819512527668027438),(943,1148557008704381135),(944,15385147574503101579341),(945,77380587629365827590594708),(946,76171182140356037849948332),(947,126034243351505880654315556),(949,14093884498192760496183),(950,819735405523927094),(951,574473397090807682966138028164),(952,1008886589873487968),(953,936859236700815505),(954,15385071001765033975876),(956,3481957),(957,626470203840253977192719163540),(961,277332120402534598015944507438),(962,120960574849181),(963,810728206269186100),(964,9371927889075674161278),(968,3481969),(969,932341889620869256),(970,8560329695528098078856),(972,8449626716386238996644),(973,9445872508950864896200),(974,76776087272057784441937961),(975,13134568224770857803817),(976,1144046262788145325),(977,15385039458423552778281),(978,1085494518890438791),(979,1884189),(981,1884316),(982,138548934582325),(984,9150598490336890831049),(987,8214655695967844510660144619077663),(988,51177427936563469212387987541813526534),(992,70126220951332925597876375),(996,136354073264332),(1000,75264155698215245596508328),(1001,887309742778802308),(1003,1396146124611698719),(1005,8560329705970036015239),(1007,594282856124428834031961260180),(1012,1040455223410835663),(1016,120960709206173),(1017,136351724003460),(1029,9372085523310312071294),(1030,1153054010859233485),(1035,118207634505758),(1043,15033663584),(1048,1148554810352263394),(1049,121508518387858),(1050,1945624866401779772),(1052,1884257),(1054,9371851293243097514110),(1055,4612194980714644938793),(1056,76170444013856571673182348),(1057,123709756727446),(1058,9187564039927511089359),(1059,30527590802285351592599560),(1060,9371905371622259269685),(1061,1013431976244936861),(1062,1153061707440685271),(1063,139104932995273),(1064,1134982431570362399),(1065,1396163716932059167),(1066,968391031363108997),(1067,5111553495800447974160330494746672),(1068,995412079304810661),(1069,62871743462231741977116805),(1070,1153060607928934588),(1071,77077913376038260135559344),(1072,118211594469523),(1076,1031448024021835924),(1085,12544348975607361216585),(1100,2150098843603384418180325745795078),(1105,9150634525732254580777),(1121,110510986133639),(1122,8301958157414505267333),(1127,120960709206197),(1128,13577366650332836864017),(1133,122060489285782),(1136,136349240836228),(1138,9371972920119111884869),(1139,70126147096801536703266948),(1140,139650191056927),(1153,981901280825409620),(1162,1445725307562344510),(1170,1008926177124515936),(1189,1013431976714641553),(1191,1031445275242373253),(1192,208924121587772),(1202,14093884498192558907423),(1203,1540282755446382614),(1206,1720444882952806462),(1207,309517654545131344502293340220),(1208,3416421),(1209,3023205),(1210,108313439240333),(1211,1148536116574019782),(1212,3383639),(1214,3383607),(1215,3416445),(1216,1589839396126556220),(1218,123151745278007),(1219,1153061708313116883),(1220,1396163716932083743),(1221,9187518998432538239112),(1222,8117549263472565567628),(1223,67),(1224,12655038443398636167190),(1226,118211795779732),(1231,3383679),(1233,4686035995259021262879),(1234,8892375602350102446216),(1235,16644833311),(1237,1013428127551529110),(1238,1153054010859307153),(1240,1148557009912430812),(1241,120960574963893),(1243,3121473),(1245,9445818456959444811977),(1248,140204713124072),(1249,1008875594085826632),(1250,3023157),(1252,2548021),(1254,3416405),(1256,8707894651363880632489),(1258,8560329705974398525606),(1261,1040449725517078678),(1262,3449173),(1263,38388006850642805812437047),(1264,1013427028241260745),(1265,12080021544),(1267,999917328266346631),(1268,1720444884831944759),(1269,3137857),(1271,10469310492),(1272,81919253839900),(1273,990909029768831124),(1274,572004987136565279),(1275,1153054010859290825),(1278,8560329696077853819015),(1279,262470492037476332793191841836),(1280,98966516506685),(1283,37783101282035264676986933),(1284,125908377215123),(1285,3416373),(1286,16913268860),(1287,9445872508950931939516),(1292,25692699239112873404039188),(1293,1139547060267884750),(1294,1153054010859307215),(1296,1148541614467727510),(1297,3514709),(1299,1720444883154198590),(1300,9335052421375286984858),(1302,15384967400829514850324),(1303,140752589553757),(1304,1148550411231920335),(1305,140752589643931),(1309,1153045213625245893),(1310,115465033918152339079282710),(1312,14020088513050473963612),(1313,1391681012522254396),(1314,959379434061930644),(1315,936835043887792261),(1316,110510986133649),(1318,14362091606),(1319,124258908332187),(1320,562997787881807901),(1322,16710549556),(1325,1396185707164614694),(1326,2031633),(1327,38387564232372776082063408),(1329,140754200436967),(1330,8560320698775009566884),(1331,3449161),(1332,1153061709319880926),(1335,3210003715043230998548),(1336,76171182117838041390874820),(1338,623994323909329235074650570885),(1339,1387141674270367780),(1343,1121523316177813670),(1344,9335097462319832735945),(1345,9335097462319832735908),(1346,1396149973036736550),(1347,1139514621251829917),(1348,13134536697924198768681),(1351,3514711),(1352,1148557009845231823),(1354,10920927384338698674214),(1355,1396185707164639270),(1357,1139534965237235890),(1359,1720444884832075831),(1360,1387177408264028180),(1362,9445818464106941382829),(1364,1148555905367113890),(1368,1711436586065731629),(1371,3468379745757912539167),(1372,122060220833942),(1373,12544240884268099321929),(1374,309521885785499995704404811836),(1375,8412616117598292582454),(1378,12101573072442572193800),(1379,3547445),(1381,940942028867029695485570678852),(1382,114860497212360430753185852),(1383,123709756727494),(1384,9482747975546707083364),(1385,1157565308677881968),(1386,1157562001888608368),(1389,118210789040275),(1397,1950128461331210262),(1399,1396163716931960863),(1400,1153061709319880894),(1401,8560320698775009263749),(1402,1540278906014556182),(1403,1711436586065690677),(1404,7674638263315883761806),(1405,792375319181330021054232731685),(1412,16912449633),(1413,936828446616682629),(1415,11275083816),(1417,16107044961),(1421,4686035992510107934751),(1424,1153054010859249871),(1425,1153045213625295005),(1426,1153054010859167901),(1427,1153045214564933789),(1428,1153045214363574429),(1429,14020088513050473963580),(1432,1144052858179518559),(1433,117111142907997),(1434,1044962122310688903),(1436,118211795779765),(1437,37783433377477284535599152),(1438,1153061708313157822),(1441,1013430327111630998),(1442,38388006967749041380261936),(1443,75264192600716641195188359),(1445,9372026932528314458153),(1446,1080963973643952151),(1448,8892344050210917417096),(1449,8117414159882394960005),(1450,172884213733421723996520405304915253436447),(1451,1711437685778513980),(1452,1720444882952609847),(1453,1139534415078768788),(1455,1720444885033402430),(1456,1720444885033213983),(1457,77380661380303427791585442),(1458,1135007169977704471),(1459,1130533264211607716),(1460,851279296895164548),(1469,76775645027646455489609894),(1470,1080994217999442092),(1471,9408956492909435797708),(1473,140754200355045),(1476,1657386792527724585),(1477,34897276695312468453238693811207806528288683573292),(1478,9482747966750479745108),(1479,1144034165945630846),(1480,7674750854955835465861),(1481,98967322140813),(1482,14020097521898996146236),(1484,564567156693471051244407005341),(1487,1148557009375576286),(1493,1071983720276877513),(1495,114861087508179586625601596),(1496,108312969494662),(1497,1026940575633997924),(1498,1040449725718405270),(1499,76473745654667421699965096),(1505,7748497032860723172618638663098462),(1506,70126110207819738898407560),(1507,9445872508951535780027),(1509,68916815457832183499653268),(1510,125351036969015),(1511,140204444623080),(1514,1080983771162443888),(1515,4685743240939995267094),(1516,1044947826981871749),(1517,8560226109437932347527),(1518,8560221605838304977032),(1519,70126110207819738898301060),(1521,70126220951332925597876358),(1522,8892375589155761168519),(1524,594281344819589377503037358216),(1526,594281344819665938696702656648),(1527,1044949476249747589),(1528,77380661420845722727334094),(1530,1144052860663341242),(1531,8523395679379461947524),(1532,8117490733720443977873),(1533,9445881522748665798861),(1534,1144046262788169902),(1537,2031645),(1538,900775456516120606),(1539,1144037465621381325),(1540,140202431144134),(1541,9408961004756541432034),(1542,1076486768202145926),(1543,633902378359536630985406341254),(1546,14130768977492731273276),(1550,15827720793143261036564),(1551,8892375604549394137252),(1552,6198808617041080418325),(1554,122060220809399),(1557,1121526065091354820),(1558,1121527164602982497),(1559,1031445275242807497),(1561,1153054010859307209),(1562,1126026915805282482),(1563,1387141674270367764),(1565,563012082606710825),(1566,139102516822173),(1567,120960574963845),(1568,139102651064477),(1569,175934679687228),(1570,1878051627853299780),(1574,8301958157414907936913),(1575,9335178530961348853917),(1578,990909029500035205),(1579,122060489285767),(1581,9408884439714182586569),(1582,9445881521099398504670),(1585,1013430876867518665),(1586,9445881514501254799550),(1587,9445881516150522241214),(1588,123709488226439),(1589,138003609215111),(1590,8449545644995674964101),(1591,1387155418031472669),(1593,1144046262788145329),(1594,9408879933364501004454),(1595,1031441426750709908),(1596,8560329699926145007752),(1597,9335178530960543547549),(1599,34714098371530974360876913147404806476809793323014),(1602,30528992813381748808515604),(1604,118211594543254),(1605,1148557009912316094),(1606,122608030015634),(1607,140754200355017),(1609,122060220833927),(1610,628946084066479763374172848263),(1611,136905372795105),(1612,1013427028240867476),(1616,1031445275242733749),(1617,10066501641),(1619,981897982156128310),(1620,1139534415481462938),(1622,71335183677961894102401192),(1623,9408852908469007302810),(1625,1153060607123661005),(1626,936859236700815493),(1628,72544293960510362747117716),(1629,1179745),(1631,1013429776953188487),(1633,77380587633858430155210914),(1634,122060220711095),(1636,28412966877252667945951263),(1637,1148541614467629239),(1638,13134536697925339783204),(1639,1540353673946349590),(1640,1139534415213011125),(1642,11363649242107861958661),(1644,1400689311288770615),(1647,4848070369274782622717381442863238),(1656,1148557008368713906),(1659,633901773527669425846952894612),(1660,1144032512986611838),(1661,954862087519248519),(1662,7674777890300112265352),(1666,103915929854108),(1667,1040455223679312073),(1671,2576128491667288936085707345477676),(1672,209461126332464),(1673,15237573608719084118071),(1676,136349979156614),(1678,2150145887743171664255145149112326),(1680,2150158272886700134584118252052486),(1681,130307229204685),(1683,13577312605487772540976),(1684,14093884489946423287870),(1686,11363649242107862130708),(1688,120960574890117),(1690,1148550411634647206),(1691,10920927384338698674184),(1693,1013431426018943123),(1695,7342533810797765787782),(1697,1139534415213011077),(1698,8117549285463402102917),(1699,1044949476249747601),(1700,1711436585126027349),(1704,76170591758968490735272132),(1705,1441214007326769193),(1706,1441214007326769197),(1709,38388006882169101574660118),(1710,309521886043794948981476966473),(1711,13577312604386918735920),(1713,11363649245956354228265),(1714,1441220607819104301),(1716,32038674249289998237229062),(1718,2535563671855448907461402672087084),(1720,107606942186586264648097828),(1723,1711436585125773371),(1726,14905446623357811671084),(1728,1333091880732368901),(1732,14093884491595489198127),(1734,1148550411634647238),(1736,16711991350),(1739,71335072983970160288530573),(1741,262472304688200871703243620368),(1743,1085497268072390852),(1747,1148557008301703388),(1748,1135026966690889852),(1749,9298172442926567202940),(1750,9371959419221405409406),(1751,126458468614348),(1752,1153061708313157854),(1755,981897982156111924),(1757,981897982156013608),(1760,11274616861),(1762,11438125309280345579573),(1763,5132068672287477190466748827205777),(1766,13134644792563807584292),(1768,1008892638194090080),(1770,981897982155915292),(1772,138548129792031),(1773,4685864854622742945823),(1775,14093884496544566591535),(1779,1153058406018908214),(1784,8301958181607116439685),(1785,16644833436),(1788,2031772),(1789,1148557009912299708),(1790,9335097462319832473769),(1791,1117016417478754461),(1792,1117016417277452433),(1793,9408956494009484419229),(1794,2031713),(1795,2031840),(1796,16644276321),(1797,1153054010859290769),(1798,1139543211977179281),(1801,16644276255),(1802,99136086609449551411879953),(1805,15238145581817497575479),(1806,16912711804),(1808,15301640289),(1811,123157516566557),(1812,109961632555080),(1814,15436218465),(1815,1044962122310926447),(1816,131951865233505),(1821,1116992771669549141),(1822,1384500),(1823,30528513261094473547677716),(1825,140204444549345),(1826,5111761501465225093730987721425028),(1828,1148554259522642124),(1829,9335065932723052249140),(1832,140754200338633),(1836,136352931922057),(1849,71335183677961894102442152)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2752866 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18743728a011829 0xc6425d805b1126 0x198444a446d94aa 0x10740b38787197e) (w 0x16c06e8441083e 0x59e23683cf008e 0x16d414f82a71ad9 0xb2c236c095070a)) (q (w 0xa0423cc2150d62 0x11b2248c5870c3a 0x11e2236c2cb042a 0x59c44685870c3a) (w 0x12ec18c827314aa 0x221c44b805b1126 0x382c29d416793c6 0xf3c0b3889b0d1a))) (q (q (w 0x199c26e808e82cf 0x59c44f868909aa 0x59c44f835f079e 0x32cc3158db6811f) (w 0x16c28682e703de 0x59c44f8689079e 0xa4429d408f811e 0x1a2404784d50cce)) (q (w 0x23e1e78167113e 0xf0c33841678a0e 0x2d146db861b1142 0xf541cb84991676) (w 0xa0410a850b0eaa 0x23c44f85871022 0x11fc02d88931136 0x108c3f4427382ce)))) (q (q (q (w 0xd0430c856d0f0e 0x392c26a85bb050a 0x11c02d816704e6 0xed42834167811e) (w 0x1e1a0b3c167011e 0xe3c0b342738202 0x4141394167811e 0x9cc5fb889484e7)) (q (w 0x11fc0684273906e 0x134c58d8631111a 0x223c3c380cf1022 0x304023808f04e6) (w 0x2284344889f09e2 0x16c4498a550d06 0xa460b3868d1136 0x22344f887450881))) (q (q (w 0x14141ea8b4508da 0x22542c38897110e 0xe1427880c1024e 0x295416580950b6e) (w 0x224c344889f011e 0x2284140821500b6 0x59c346889b0d06 0x22342088d5c8633)) (q (w 0x222c18c847f094a 0x9cc447861d0b0e 0x226c34188a1113e 0x224c023808f0d1a) (w 0x1a2427880c100b6 0x3745ef431982ce 0xc6419e80731186 0x2254023805b0522))))) (q (q (q (q (w 0x1a2427880c10c2e 0x1104446429182ce 0x18c4248860f08fe 0x20440c684d30a82) (w 0xa44075810f039e 0x85416580950b66 0x22541408a550c2e 0x228444f8273111e)) (q (w 0x1a3434186891136 0x224c023808f02ce 0xe0444b888700b6 0x16e6d88546808f) (w 0x1f41f78cfd148d 0x59e3448418811f 0x148c22d81690a15 0x260427c416989ba))) (q (q (w 0x2cf416e41cf8912 0xa4611983ac84e7 0x178a18cc5851959 0x11ec319420f841e) (w 0x18521c0ca4f0c2a 0x2bc059845d08ea 0xf1c05b86148167 0x2cc220844308de)) (q (w 0x367a05bc5130836 0xed6301838f8b36 0xd221e3c007016d 0x11a21e7cc0918ae) (w 0x1b641a3446987a2 0x261c4bb446d9b1a 0x11d61e183bf08df 0x8321b6c07306d9)))) (q (q (q (w 0x1f429e420d89be 0x11ee1bb8c0688f3 0x12462e384e5173d 0x117a0dcc5490371) (w 0x37408a44d5868a 0x2ae405782f289f3 0x2fea057c1931926 0x7fc53441938cfa)) (q (w 0x148e31486751986 0x106c61f80af0de1 0x25c44bf8bae815f 0x14f60ff85d28a77) (w 0x15b600380d91189 0x166e289854f1bf9 0x184601983a10641 0xc042c386a90af9))) (q (q (w 0x22022bec971139a 0x3fc39e4631850a 0x63471746718206 0xea233ec1ad0bba) (w 0x2ac12646a99b2e 0x1c1c37d812301fa 0x1d6a358c2cb045a 0x108454d46f985ee)) (q (w 0x1cf625686528e6f 0x18e62e586390021 0x1d16437802510e1 0x193c1ce8b690611) (w 0x18a4337866b0a46 0x2da439e43098b4a 0x151c1a284270b16 0x9dc16f859b0612)))))) (q (q (q (q (q (w 0x66c13c851319e2 0x207a184c5a50c52 0x162e0a487d90296 0x71a2cdc6030a55) (w 0x104426b45c98b92 0x24144ad8803122e 0x19ae386882a89af 0xe7408a813901d1)) (q (w 0x16402885130a56 0x9e45c98b690df2 0x144c2cd827d024a 0x1be400881bf0b52) (w 0x1be400885a90a5a 0x2401f85c90a26 0xfe37c80590336 0xe9c1d0844501d1))) (q (q (w 0x13f408a80a1011a 0x80c11384e709fe 0x19cc309823b038e 0xb7c1db82770cf2) (w 0xd1400882790a26 0x2413e805500a2 0x14dc37c819b00b2 0x9448c40e9807e)) (q (w 0x19fc2734203920e 0xedc3398679068a 0x14dc37c80590336 0x2843354227807e) (w 0x13fc27e86a90742 0x19e433982270d2a 0x14413c8513076e 0x16413f827d00aa)))) (q (q (q (w 0x16a401f85370336 0xfe37c801101d2 0x24a41f284c5039d 0x24644158503054a) (w 0x241c479895912be 0x185430d82950cda 0x109c44e826b19e2 0x144c18b8395073a)) (q (w 0xcf413f834504f2 0x1943f040518df2 0xea41ea83fd06ba 0x24453389a70952) (w 0x294439888050e32 0x257c48c882b042a 0x241c43f88f312b2 0x2ccc38941cf913a))) (q (q (w 0x1cc41818717017e 0x25644af8215054a 0x14c40b5889d10fe 0x9e42898309039e) (w 0x2413e83450652 0x1be402c833d04fe 0xafc028826b0b52 0x1be400880e9007e)) (q (w 0x66c1a18c74807f 0x166c14c872a80a3 0x3a62a585130c06 0x73e1d383a11855) (w 0x89e24a84a11b75 0xdba11dc34b030d 0xbcc17886f90aa6 0x367c42c800e84d7))))) (q (q (q (q (w 0x1a345c1400f8b32 0xa662a58538852b 0xa9c17281cd0c75 0xc0e26c850a839b) (w 0xc2624a84a10f91 0xaa417289b716ad 0x1a0453143438596 0xa2e26d828a8697)) (q (w 0x16221aec6890a51 0x1a2439d43a78842 0x109e2118860876f 0xf32222c4e508e9) (w 0x139423743cd867e 0xd46289835088df 0xa23ac3010ecd 0x6842994003931e))) (q (q (w 0x2840fa809a898b 0x77409e44e78152 0x21020eecb931082 0x2102294c73503c6) (w 0x376c416453392ea 0xc341c74537913e 0x15040f8816c8a73 0x18bc2bf45898bea)) (q (w 0xb7c5b1457f8d0a 0x17d604b882c8b93 0xb7a2e4c0090b91 0x7c42a042df8012) (w 0xf4a0f8c6091552 0x2c37c43d387e2 0x19be3468e0a8cdb 0xcd42e78bfd06d5)))) (q (q (q (w 0x4f234ac55705ba 0x14ba354c4ab056e 0x1dc239dc54d062a 0x27523a9c101020a) (w 0x369a3aac5130a9a 0x354068475b89be 0x5fc02e858881a3 0x16f4289853f030a)) (q (w 0x325a02ec5491b3e 0xff46d7417f8aba 0x2ca4321850d0b13 0x9406e88fe8ecf) (w 0x12ac34487671222 0x24442b78b288ecf 0xfcc2c44771804a 0x16242b7850c8b13))) (q (q (w 0x14122b7c4ab0ee2 0x1d8a2c4c3f309ba 0x250c3448e0d0ece 0x15be255856f11fe) (w 0x15bc3ee814b1045 0x1d8e168815e8adf 0x1d9e0df81c30449 0xf6a3b8c283008d)) (q (w 0x7041ed4777894a 0x3741ed4781872a 0xb9c6d4841d0882 0x20b43bb8781105a) (w 0x1e062b28c968eef 0x38723c3c5571289 0xe5c2228da9164e 0x137c34185070a16))))))) (q (q (q (q (q (q (w 0x1f36222850a8f7b 0x1f7628383970a15 0x24243bb84a10a19 0x36a416487711992) (w 0x1a0c27084db105a 0x1ae419147ed8976 0x115404383a10652 0x25b409e87e30b66)) (q (w 0x704252814b0cbe 0xa6c3d687c301ba 0x26245eb89910e16 0xa0c4ad889f042a) (w 0xc8e16586310e0a 0x251419189f51211 0xd3412d882d16ca 0xc8e3f689630976))) (q (q (w 0x1c144ad82150d99 0x8b41658631128a 0x24e45c189448d73 0x1eb406086b90fdb) (w 0x1ae6141889f09e2 0xefc1e1853f1289 0x183c20e86171b52 0x11042828507072a)) (q (w 0x1ae406e84a50382 0x14da29fc9090646 0x141a29bc53f0506 0x1c0c4e68abb08fe) (w 0x14dc4b186830646 0x262441643238822 0x1a0c3f683230ee2 0x36a2191c53712c6)))) (q (q (q (w 0x143427084db0942 0x201a29fc7770a16 0x36ac637850d0952 0xc8c38188f51416) (w 0x9fc45d822d1312 0x36a43de891b0ee2 0x1ae648484e109b6 0x2c9c3f18151100d)) (q (w 0xc8c47a8dab0806 0x246c13f88bb0a16 0x1ae441643238f7a 0x2422191c4290646) (w 0x22ea191c3230a7e 0x307229fc27f0a6e 0x323c4a246b98c02 0x258c48d853f11ea))) (q (q (w 0x1fa40b447bd8646 0x143424a84a11b52 0x106c30c87770f0e 0x12a41ed41698f7a) (w 0x142c18184dd1b52 0xc0e28687bd105a 0xf6e6d483fd1bb1 0x20b4173850709b2)) (q (w 0x9923bbc3030f7a 0x2ca4075880704ce 0x3762133c22d11b6 0xe5c1338da907e6) (w 0x2424181877709f6 0x227c16d87bd02d2 0x20b413f82831176 0x20b20b4c32312c6))))) (q (q (q (q (w 0x99e1f987e30296 0xa6c3d682cd1bb1 0x4140808bd70e7e 0x210c1ed42db81d6) (w 0x1404242821505b6 0x13c4341896304ce 0x22ea133c63102d2 0x20b4133830384fe)) (q (w 0x258c29f88f484cf 0xc8e48d81690d06 0x99c19184031bb1 0x1f8a133c771105a) (w 0x2cc40a584550082 0x23d43c3891b105a 0x99c48d84110a6e 0x22ec0918709151e))) (q (q (w 0x1a0c4b1877104fe 0x492191c16901d6 0x21c0f98133037e 0x3643f1849900ea) (w 0x20b439f814b05b6 0x1eb419181050202 0x9fc45d8bd70536 0x1a340d080eb0ee2)) (q (w 0x121410a868312c6 0x99c31884f102d2 0xc943198c34824b 0x4f41d4828f0172) (w 0x14a4042808d189a 0x215c4a280cf13b6 0x11746d484bb09fa 0x68439f84231912)))) (q (q (q (w 0x10a431882150d1a 0xb2c12d824104ce 0x5a4242868312c6 0xa3e092884309e2) (w 0xa3a16dc06b1bb1 0xa3e41682db10a2 0x25145a3860f09a9 0x185c06780d90e7e)) (q (w 0x5a409281150182 0x1052147c28f09e2 0xcf439f42db80fa 0xb6c08a8371019e) (w 0x6bc70d86de8647 0x1b343d6832300be 0x18c410a893902e2 0xb2c116812504ce))) (q (q (w 0x246c29b88f50f0e 0x12143418963051e 0x7721edc4f102d2 0xd8c19a872b1a76) (w 0x1cc089873f0a86 0x144c060838d0646 0x99c31881a107b6 0x1e1c12d8241024a)) (q (w 0xa3c48d853711ea 0x13c40b4868312c6 0x4963b88303128a 0x23d44a28dab0cc1) (w 0x1bc420e891b0a6e 0x22ec06e84a50882 0x494484827f0182 0x13c40b4868312c6)))))) (q (q (q (q (q (w 0x132c26782e8824b 0x99e1a3852482d3 0x2862147ca3b1349 0xc744ca43039c7e) (w 0x107424a8c2e8647 0x1c2c38e8afa871b 0x1056092895e87b7 0x2f8c1bb80051c89)) (q (w 0x1d72242c5130a4a 0xd1c5f144cf858e 0x13ee20a8a0c868f 0x9ce34085c104e5) (w 0x1de41ab850f1999 0xc040b88749139a 0x414080873e89fb 0x107424a89b28a6f))) (q (q (w 0x105620a892a8a7f 0x18ce08084231441 0x182c30987df18f5 0x12c415b8441148a) (w 0x180455d468181ce 0x35da2c8c591091a 0x1cfe14f82c51a22 0x2f6a28fc9730a3d)) (q (w 0x2bd41324777867a 0x86a3c3c97d12f2 0x123c1a1421b843e 0x1eb630b8c0e8687) (w 0x1ef619d80811a7d 0x8ea2aec55d179d 0x29c436181e10732 0x185211dc72b1856)))) (q (q (q (w 0x3312361c0bb0172 0x121a3efc33f09ba 0x163c107448781b2 0x11e023889c841f) (w 0x1a22c7c4e11439 0x2e240c8801d07ca 0x1de43c881a9035e 0x5c40a786b10d32)) (q (w 0x1b343ae86a50d76 0x244c1658215045a 0x2ac696401d858e 0x1f0c3858ac704ca) (w 0x349c2da823d144e 0x1aec14e848100d2 0xb2c11686cd0eba 0x6a40c881af058e))) (q (q (w 0x3352034c171042a 0x46c080fd1392 0x1ac434c879100d2 0x1a940b888c7029e) (w 0x85411686cd0eba 0x7416389130596 0x144c2a487208003 0x8cc16a86ea803b)) (q (w 0x1fc14340698c4a 0xf6c53b40fd822a 0x13945bf42d5958e 0x120626a86f887b7) (w 0x2d6c6a180d30df1 0x41426a46258836 0x8d611a82908d4b 0x35607280d50df1))))) (q (q (q (q (w 0x31dc53280350ead 0x1be2072c5650622 0xa46176833906da 0xb6c08a80730df1) (w 0x1b5c42a86f886db 0x236a358c1050202 0x12844f946bb89c6 0x21c273472181c2)) (q (w 0x42c08486f88ebb 0x42e26c89ba8213 0xf9c45d84890345 0x174c64b88ad176e) (w 0x2fdc3e784bb0cd2 0xe54089810f0152 0xbe41908377073a 0x7540f0816d0a56))) (q (q (w 0xd45c981870376 0x2fc3e888a7006e 0x2e0c41d854b0a26 0xc5c2d740379152) (w 0x152c289872b0a5a 0x77429641a3830e 0x75625280dd0a52 0x2ff40ce83c10909)) (q (w 0x144c0b68351052e 0x2e0c341868d0a96 0xdec2778d22862f 0x6ec65685af06ee) (w 0x1a0c06081d5062e 0x144c16b84f10d1a 0xb041428b830a96 0xd143e084d48783)))) (q (q (q (w 0x180c06b80e887cf 0x20ec3b680b7194e 0xa1420d83e7079a 0x2bca06bc5130a96) (w 0x152c28980d70bb6 0x179c16e88ac81af 0x176e2a585130d1a 0x5b42e9823f0cc5)) (q (w 0x16bc16081bb037e 0xe7c65384210bb6 0x1c5c1872b0a5a 0x152c0028be3067e) (w 0x1fb61e082850a26 0x122469387130f19 0xd444568215054a 0x5ac06b88a91176))) (q (q (w 0x32b42ed88b7008e 0x2e0c3f681850306 0xf043e888a710ce 0x145f1819f0b66) (w 0x67e14285130a96 0x85c03286e30bb9 0x7dc10080a30f9e 0xac0b585b3033e)) (q (w 0x219c45b85850062 0xe641e087d1114e 0x32b45c185db0b5e 0x144c2a582850306) (w 0x3020cfc7ed030a 0xb740b6863f027a 0x176c2d783a3033e 0x60c01a8031195a)))))))) (q (q (q (q (q (q (q (w 0x152c28987ed030a 0x2bda0c1c2851706 0xc640cfc731136e 0x204c4748a550482) (w 0x187434688b7042a 0x302c14c88ad0376 0x152c28982dd02da 0xa1445d88671706)) (q (w 0x32b469d852882db 0x13c43b681bb0182 0x1a4419f8345052e 0x2e0c2a58513090a) (w 0xdc0b681830fa2 0xde14283c101ae 0x35e2a58e4305ad 0x175c06b82c1006d))) (q (q (w 0x22dc34682d6806f 0xb5a01bcb83006e 0xdc5c180d78d12 0x5b611f8736806f) (w 0x60e2e981bb1959 0x30aa007c00f0eb1 0x146453a831d0746 0x32b210bc54b0a26)) (q (w 0x9fc01b42c18b5e 0xddc0028266806f 0x1cac53881e1030e 0x99e2a585131856) (w 0x2a18cc6890ccd 0x6ec14b43518636 0x176e092892a8783 0x1776656839f0581)))) (q (q (q (w 0x199e62a80d105ed 0x22ec011826105ad 0xa1443388b71876 0xbda371c037115e) (w 0x414088836f0626 0x155c5da833905da 0x13543128e268e27 0x22ec62087ef0836)) (q (w 0x1d6645788b71876 0x11be2e5833f08dd 0x1d64082862505ad 0x30ec45d86e31156) (w 0x22dc01b88af14aa 0x168216bc28510ce 0x329a371c29b19ee 0x190c0e284e70112))) (q (q (w 0x1b8469b80650f9e 0x22b418c86e30f46 0x44440982f7029e 0x8540828101021e) (w 0x30ec45d86171bce 0x29541428867116e 0x22a42ab8abf115e 0xe2a044c03705ae)) (q (w 0x7163218ca7094e 0x16842c284ab0ca9 0x25c43d1879f0536 0x1f3c03281af0dc2) (w 0x7160b88319038a 0x2fc08a805f034d 0x71445684fd0e66 0x155c6f38abf0112))))) (q (q (q (q (w 0x5c416b88a90c2e 0x22dc61d88bb042a 0x22bc52a828510ce 0x35c30c4089806e) (w 0x29544338c3b1176 0x2fb206bc037115e 0x183c22d845f0222 0x35a0e2c47d0672)) (q (w 0x22645b82850112 0x1f0206bc3fd1645 0x13743f484610c1e 0x22445542f7867e) (w 0x13ec61d8a548113 0xb5c4548089004a 0x219c45b8037115e 0xa9c1dd4037850a))) (q (q (w 0xb5e1fe8dba8113 0xeee3fb80250ff1 0x1bec3bc84891ae1 0x120227ec6fd1446) (w 0xb1436641098212 0xc0a117c22f053a 0x276a0bbc1770c02 0x9fc01b42c58c1e)) (q (w 0x12a424c800a806f 0x1bf435c8a888607 0x31c12782510ef2 0x31e2478171055a) (w 0xda127c401051d 0xde32086b70e0a 0x5de180817102ed 0x247201bc27f006d)))) (q (q (q (w 0x17a45fe4251860e 0x150c0fe804f06e2 0x144c01b825b14fe 0xa3e1c489fe83fb) (w 0xab601b822d1541 0xc1e37a897d1b89 0x247401284fb055a 0xab601b8283008e)) (q (w 0xa540dd85dd04cd 0x144c01b825b062e 0x1d5c72242678a96 0x6ec3b243898642) (w 0xc5c14a872b0a5a 0x92449d816b0a26 0x8b4441825b1ac6 0xa941838557006e))) (q (q (w 0xa5601b8047123a 0x8b418bc2a51ac5 0xebc39c4481806e 0x1de4511859110f6) (w 0x1bec37e89790e5e 0x23940b284810dea 0x23dc13380491276 0xab43a3892d052a)) (q (w 0x220c1418047045a 0x9427d841104a2 0xdc12d811f123a 0x2e3a024c42912aa) (w 0x1a3417b8b29164a 0x24b46e6895d0aa2 0x96c37d84fd0ef2 0xc5c0248301006e)))))) (q (q (q (q (q (w 0xc040b880c71012 0xdc0d0822d11ee 0x12141e085ae818f 0x1cac296839f0bce) (w 0x2e0c152824902d6 0x684116842904b6 0x152c2898635006e 0x946063893b0532)) (q (w 0x30ac15282f91599 0x122414c8b830bce 0x31c49d817f125a 0x2b1c3da86fd1446) (w 0xfa42ef426784a2 0xac0518b4b0fca 0xe7c1cc872b030e 0xb0465681cf0b0a))) (q (q (w 0xa5c0dd81f70402 0x1e44133895d090a 0xa642d982510df6 0x31c49d85130a96) (w 0x10a401b825b0c6a 0xae0d0824111ee 0x13cc5c7800702d9 0x70c2e78cad0b4a)) (q (w 0x149a063c5130376 0xa5c2e98be306ee 0x1a1c007416d8a26 0x152c14c80c702da) (w 0x124214803704b6 0xa6c0328846801f 0x2e3c393885d0fca 0xc6425582e70a1a)))) (q (q (q (w 0x1c9c51740c78d12 0x19451187e5086a 0x321442386fd0c02 0x20240b082a318de) (w 0x24b418c8689018e 0x10c4ae82150e8e 0x3c49d88e502e2 0x1240d0802b12c6)) (q (w 0xdc116824111ee 0xae1428882801f 0x33e2007c771001e 0x323c2ab84ff17de) (w 0x11f4307845b13b6 0xce401b825b050a 0x3e2908049001e 0xbb412483071239))) (q (q (w 0x11c11681711092 0xa14141841f1106 0x242c0c585791276 0x1d02024c037001e) (w 0x3212037c07900de 0x2fc362822d02e2 0x1a44287849b0882 0x100c17c8525083a)) (q (w 0x2f941b783ef0f12 0x323c01b833d0eee 0x62c2bc893b0aae 0xa14441800f1216) (w 0x100c368869080f3 0xc4c1b984050f12 0x155c431807904d6 0x124007890b191e))))) (q (q (q (q (w 0x2024280824480f3 0xcd41358d31095e 0x218c1b9836f067a 0x2e3c12286ac818f) (w 0x586280869107da 0x1e43f281571259 0x143c28f8b8880f3 0x4944ae85250b0e)) (q (w 0x1e4130870507d6 0x9ac19e837107aa 0x218c06382f90626 0x15e449d8c8f0aae) (w 0x220c007890b0316 0x36b203cc049050a 0xbd2063c5010d9e 0x10fc698860f166a))) (q (q (w 0xa43a0416d8aae 0x183c2a28443009e 0x213c20686950786 0x24b40b6839702c2) (w 0x218c1b28369018e 0x3c4858557191e 0xa6024807900de 0xdac19e807d0e81)) (q (w 0xa402480790aae 0xa4189883c8053 0x3c485804900f2 0x121c03582f48053) (w 0x59c4b14049822a 0x1364301893b1876 0xa443180af0fd2 0x11c290870512ba)))) (q (q (q (w 0x3c485843b0506 0x24ec011879c809f 0x754060406f8342 0x152c5c184c100f3) (w 0x13c48e806f0a26 0x257427880290342 0x3c48585210e0a 0x13e0158283008e)) (q (w 0x1bc2a580791705 0x247430782851106 0x13c3788441076e 0x1c144ae8283008e) (w 0x3c485852109e2 0x1994348404f8052 0x3c485804f09e2 0x1f63f48bca80f3))) (q (q (w 0x1e449640c7892a 0xa421c843d018e 0x1e6007890b009e 0x161c4b8897f1595) (w 0x13c425280c0818f 0x247414280230d22 0x242c027802900f2 0xa0c11f4079801e)) (q (w 0xdc12d8be3001a 0xa5c5fa8c35050a 0x191c2d781bb037e 0x144c2a582990a5a) (w 0x242c21c818b00f2 0x1e6027839d001e 0x5864ae8c3b0ee1 0x5844b183b71015))))))) (q (q (q (q (q (q (w 0xa642f3852c82c3 0x1544007818b0a26 0x1ed43928a8882cf 0x358c37d8ac70ef2) (w 0x24ec3b8822d054a 0x298c56a81670056 0x11fc17c80370bae 0x1e603c8167809e)) (q (w 0x24ec0b3843d02c1 0x18642ac88831706 0x3c485804f00f2 0x242c0378770809f) (w 0x1cac014802b12ba 0x298c007818b009e 0x33e426a87408057 0x106c4ca80d301be))) (q (q (w 0x242c015891d00df 0x1ba015c00f009e 0x1be007890b009e 0x13c402781c10181) (w 0x3c485802b0d12 0x92436e86f48057 0xa94441822d02e2 0x8c4b18283008e)) (q (w 0x24b44858285123a 0x1cac49d806f0056 0x3c014804f0316 0x7a402b400f806e) (w 0x55c3ea402985ca 0x13441968d208057 0x2adc28d8a6f099a 0x13e116825b023e)))) (q (q (q (w 0xeea037c2cb0251 0x114001407982aa 0x5863008a068007 0x8b4132800304c5) (w 0x3ac0c684628007 0x1be20b3c123152e 0x186c097416d820a 0x4be33b86750b66)) (q (w 0x47c132823504d1 0x16d425e418b84b6 0x2d642fd86230b6e 0x96c08f89e90cbe) (w 0x1c5c4b88715133e 0xdc165800e83ab 0x7de2e58c6483d3 0x91601280231035))) (q (q (w 0x207461d85db04c2 0x137c410880f1052 0x203c097882884a3 0x322c2ed82a51042) (w 0xb24141804704a2 0xdc341834b1706 0xdc0f48985057e 0x85407d412f850a)) (q (w 0x16b424f809c81f7 0x3ec14d865109da 0xdc12d81470ff6 0x30ec2ed867b0c52) (w 0xd2c40f8927123e 0x276141804710e6 0x9240b585b10a59 0x1c5c38d8a0b0f22))))) (q (q (q (q (w 0x16cc2ed8731054a 0x144c2a582991382 0xa0c023822d013a 0x21cc1a58927042a) (w 0x311204ec657006e 0x13c381848d05f6 0x14ea027c4111312 0x27207dc5870602)) (q (w 0x1dc204ec285025e 0x2e0c48f41e9854a 0x85434881e9070a 0xdc14288730bae) (w 0x99e04e800f0c6a 0x6dc10386cd0b25 0xee438887830efe 0x1b9432d84670726))) (q (q (w 0x1f0c5ab81b78c76 0x11c11682d50f6a 0x4bc12d811f0506 0xdc14288731246) (w 0x99c04e800f0c3a 0x19c02341e983d2 0x19f2033c0370506 0x694289852d0b0a)) (q (w 0x34b4126891f02d6 0x1bb462088fb02ca 0x2a5c16c87fb008a 0xa8c14e82a10246) (w 0x24341418047045a 0x248c12d811f00ce 0x1e4456386e90e16 0xdc3e182150f7e)))) (q (q (q (w 0x34b40758ca280cf 0x1dc411681231a6e 0x152c48f81a5842a 0x1c2c3748ac700ce) (w 0x19e43980370f86 0x9362ab854b0045 0xbd402480590f81 0x4f40f180330126)) (q (w 0x182c3078c7b073e 0x12c40688c3d088e 0x11c15187fb01ba 0x9447d824d0506) (w 0x24e14d803704b6 0x6fc3b383c503e5 0x12cc09989251066 0x1f641668087093e))) (q (q (w 0x1d4c080881f0296 0x936087811103c7 0xb469b8c2b123d 0x1f6408a864700ca) (w 0x121c06c802711d6 0xcc41ac402785b6 0x23ac04282fb007a 0x96c3ec81c507c6)) (q (w 0x17c4868927006e 0x109c1948358805b 0x23ac0ae82fb07be 0x17c016808100d6) (w 0x3252016c90d124e 0x19626a83450c1e 0x27fc01681151ba2 0x188c2db85b50e46)))))) (q (q (q (q (q (w 0x12ec32e865f0dce 0x23ec126802717ee 0xa7415087fb1882 0xa0c30c80470546) (w 0xa6c491825b023e 0x3c049890d00ce 0x854383872f0d32 0xdc4398043124e)) (q (w 0x27fc11e8d5e805b 0x188c2db85b503a6 0x2d6432e865f0bf6 0x193a042c25b023e) (w 0x185c49286510746 0x118422e833f0c16 0x3640f1424d91b6 0x51c3ec87fb00ea))) (q (q (w 0x9343a9881f0296 0x23ac48f80850976 0x1e4401685570a96 0x248c381870712e2) (w 0x2434033829b006e 0x10c49382150126 0x1dc2016c00f10e6 0x3472042c0eb0246)) (q (w 0x2a541638d2d0322 0x47c116829d0542 0x9320f1c21504b6 0x74c17e424d8536) (w 0x1ba456381a483a7 0x16d411e81d30efa 0x197c2fd86230b6e 0x93425d8b590cba)))) (q (q (q (w 0x155c2a588eb123e 0x214491825b023e 0x1945fb41a5806e 0x17c08a80271ba2) (w 0x34b437d8699035e 0x10c493821502e2 0xa0c023822d0c32 0x2c5fb4027806e)) (q (w 0x32b425d85a511b6 0xcfc2d981bb0cbe 0x144c53f854116f6 0x23ec0b28027123e) (w 0x1bb40c681911882 0xa8454b82d90ff6 0xa0c02382a3053a 0x24340168085034a))) (q (q (w 0x47c14d80670126 0xdc007892304b6 0x9e4398043124e 0xd4449285a51855) (w 0x21419f88db17ee 0xdc141804702ce 0x38bc32f402d8a96 0xa0c1aa4065831a)) (q (w 0x12ec0328a9680cf 0x2434141802d008e 0x3c289854b00ce 0xb9438a899f12fa) (w 0x9c0218927042a 0x1dc2016c03710e6 0x282c016891f0d46 0xdc01382e50e2e))))) (q (q (q (q (w 0x21cc0218927042a 0xa1404e81e90bb6 0x140a013c12f0012 0x182c00584a703de) (w 0x2fdc230845d067e 0x282c6378802805b 0x141c38189050956 0x3ac08281230c4a)) (q (w 0x2172016c22d005a 0xff410940658536 0x129c032850d0d9a 0x19e173870e80cb) (w 0x9448b84dd0059 0x125c2518bd5120a 0x24d4116806500ce 0x31bc3fe402d90fa))) (q (q (w 0x1964172406591fa 0x21741fe81d50536 0xb9c2838dbb0976 0xc644f784ab0a1a) (w 0x21bc3a283011b82 0x19e344886d10ea 0xb5414d81e30991 0x27a43e186e9158e)) (q (w 0x297c30d862b0aee 0x143425d83d503de 0x21610a82e70a0e 0x24e3fe84b50721) (w 0x190c3e2814b0c95 0x1b341518dd50776 0x125c25384ab0126 0x8541168635010a)))) (q (q (q (w 0x21742df8194810b 0x1b3414d82a30d92 0x19c10a808511fa 0x984007802d0832) (w 0x8b45c180430506 0xb601b86890ee2 0x4400a815d0bd5 0x174425384a30016)) (q (w 0x1d7c3448b830086 0x1742033c28b0c52 0xa2c0338bd5094e 0x2e0c016875f0c52) (w 0x245a016c6890086 0x141c26f82511312 0x24d435186f512fa 0x19e01b86830696))) (q (q (w 0x1f0c5ab8951036d 0x47c30e82d50f6a 0x216152822d04b6 0x16e2e583bf00b5) (w 0x2c9c24a884309ad 0x142c3ee805b17aa 0x137c5a6891680b7 0x9940c680eb00b6)) (q (w 0x1a8c37a897d150a 0x8b412d8067126a 0x3c1a58683054a 0x2401685db010a) (w 0x9c01b812f050a 0x21400786831706 0x9c01685db006e 0x16e1428009025e))))))))) (q (q (q (q (q (q (q (q (w 0x9c02d870510f9 0x5b45fb405b850a 0x16e02d877080cf 0x2a5c2da819118fd) (w 0x25f450586e5153e 0x1ed43e180ab0aea 0x2f5c0cf87150e2e 0x47c10a84f705aa)) (q (w 0x4a4116861d04b6 0x7740604093854a 0x144c2a58b830a5a 0x2e542c2847f10ea) (w 0xa9430e8af70c7a 0x2762ed8283008e 0x2a5c1248ddf0041 0x1c2c563899f0246))) (q (q (w 0x24c04e87b50f52 0x8b41528129017e 0x47c30e8283008e 0x176c02d803704b6) (w 0x240978027005a 0x30844374021850a 0x141c28882270606 0x137c31981e50c86)) (q (w 0x15c1258871017e 0x1ed432c820b158e 0x96c08f8b2b033e 0x161c43c82a5045a) (w 0x82c022889880af 0x2a1413282490496 0x1c2c56382e51aca 0x8b412d811f0e3a)))) (q (q (q (w 0x136c16b4045854a 0x24e283850d05ce 0x1f2c468827b10d9 0x1ed412f847f0126) (w 0x15c31080450f2e 0x175c43c88750b0e 0x1a0c14180471706 0x2ac1d64045806e)) (q (w 0x47c3108a8504ca 0x33202bc22d04b6 0x1afc689812d0856 0xeb434b82ef0dd6) (w 0x9940c880ab0d4e 0x15c12d811f150a 0xa94125824902de 0x25f41168a0b03a2))) (q (q (w 0x92c0b780570c7a 0x282c4bf81d10492 0x1c5438b893112fa 0xa9402284f7107e) (w 0x2e0c1418047045a 0x16c010800f0d06 0x2401b802d0bb6 0x860138285025e)) (q (w 0x30fc06986a505e1 0x9e20d86f1077a 0x17ec287899f1785 0x2fc6968c850dea) (w 0x8b421f844105f2 0x8ea016c171006e 0x11628985570506 0x31e202bc1bf047d))))) (q (q (q (q (w 0x96c2ab81c50102 0x842788285006e 0x19c0808bf680b7 0x2a42d48e7280cf) (w 0x44422f409383e6 0x11f419c898b0c1e 0x13ca04ec03704b6 0x2cc17840ab8016)) (q (w 0x14641f383cd0c06 0x96c20d83bd0de2 0x152c2898285006e 0x30620e849c8167) (w 0x212066c1db1ce5 0x179c39a41118596 0x144c64782830a2a 0x15c31c41298a96))) (q (q (w 0x18642f386910346 0x1cac29683210506 0x13c4142803704b6 0x84616854b0a26) (w 0x267c3b54057801a 0xa94124800f0dea 0x11c1c48639045a 0x96c0df8181047e)) (q (w 0x144c31a8285006e 0x340108c2d0a96 0xa0c0c3412d82d6 0x18d41428057025a) (w 0x4b659a89fc80af 0xcf453f805317d1 0x14e2a58513166a 0xd841b180a31975)))) (q (q (q (w 0x334029854308d2 0x122c022830d0582 0x323c09482830d22 0x13c4142803704b6) (w 0x30b42a585130c6a 0x24c65d40458042 0xddc00f81cf050a 0x144c2a5802109e2)) (q (w 0x1459a80570506 0xdc12d804519be 0x30b42a58513050a 0x21440740458042) (w 0xa0c0238053829e 0x175c418800f0596 0xa1401b8513008a 0x8471086350042))) (q (q (w 0x15e0a78020808b 0x1160228093903a 0xafc1658273001d 0x28e2a88021006e) (w 0x1dc45898c3b161d 0x175c1428021008a 0x21e438e8028819b 0x1dac0a980850f86)) (q (w 0xa9431a825b023e 0xa41a5800e8053 0x1140108285006e 0x1dc405180cd0126) (w 0x84066814f1052 0x19c002885a8053 0x122c2e68669003e 0x30b43e88b830d22)))))) (q (q (q (q (q (w 0x30ec41085130a96 0x1f9c65d8283008e 0xdc12d8829101e 0x18d400484f1050a) (w 0xa601081550052 0x11f2022c6350221 0x21601b825b058a 0xa6010814f0051)) (q (w 0x14c00740938696 0xa1414180470126 0x175c0108635006e 0x192014c0290146) (w 0x282c32684b3095a 0x354c35987170b0a 0x85431484ed0536 0x138c62b87ac80a7))) (q (q (w 0x2f3402940659812 0xf94032846f1766 0x1dc4647822d11da 0x21d456889c10c52) (w 0xa140108939126a 0xd2c32b8029006e 0x1f8c3ae880680a7 0x2b1470a8c6f00be)) (q (w 0x1e3c1948ac714ce 0x17845f189090f2e 0x8541168005042e 0x2b4c023806707ca) (w 0x19a447a801f0c62 0x2e0c14189c10b66 0x152c61687d10916 0x96c1a580530a26)))) (q (q (q (w 0x842788285006e 0x13ea00fc0290012 0x14e2a580291382 0x94647802311f9) (w 0x14c49c890f15a2 0x195c0148285003e 0x63453f8820803f 0x267c32d85ff04c6)) (q (w 0x349c3cb878b0e16 0x8540a783c90596 0xdc00f800f0042 0x840a788190b66) (w 0x2c4c0108285161e 0x3882029c0210b86 0x14e0108053185a 0x3542049ce210041))) (q (q (w 0x166c20d86470746 0x8427880b30c06 0x2e0c2a585130012 0x2ce02181828147) (w 0x28c48189090b4a 0x7c01482850506 0x30b42a5851300a6 0x206a051c0210126)) (q (w 0x7c00788f9012e 0xa0c07440cd806e 0xd1c0028011019a 0xa1401b825b0146) (w 0x24c2a5851300a6 0x144c14180b28147 0x2edc3d040b38a96 0x30ac1ce8283195a))))) (q (q (q (q (w 0xa1427d85eb0b4a 0x144c029801f0052 0x840498c2d0a96 0x2ca066c0a30852) (w 0x11ec5fb40e98b4a 0x1a441c7831b0a6e 0x24278828501d2 0x84616801f0052)) (q (w 0x2ac6d440e99706 0x10a4066828301d2 0x24c289854b0146 0x14e014828500a6) (w 0x28e6d482e30bd5 0x28c54085390d21 0x1f445c181fd0792 0xdc12d8513185a))) (q (q (w 0xa401084f1050a 0x14c14180930aae 0x3945384053803e 0xdec188841d05c6) (w 0x13c41148a288147 0xdc12d862b0d86 0x323c1bf80b30c8e 0x152c14180a309f6)) (q (w 0x7c01480530a26 0x840498c2d050a 0x2e4c09d80788157 0x109417a873b006a) (w 0x192436186470156 0x28c27d862b0166 0x323c0fe8283067a 0xa4142800904b6)))) (q (q (q (w 0x14c1bf801f006e 0x24c616854b0a26 0x8fc61a40358042 0x13cc2e9841d0386) (w 0xdc12d80430c56 0x152c289837b06fe 0x1e42fa891a80f3 0x7c00780290506)) (q (w 0x140068021185a 0x144c2a58035068e 0xa14029837f0126 0x8fa006c03704b6) (w 0x191c0e180270af6 0x10c05987370ba6 0xdec1bf801f0012 0x84616851300a6))) (q (q (w 0xa1401b825b0fa2 0x345c1854b0506 0x2dc19040278126 0x14b461580391762) (w 0xf9c01386910bce 0x343e884211706 0x24c289854b185a 0x96c00f805306f6)) (q (w 0x842788285006e 0x2c24010400d8012 0x6640a6401f8052 0x13b454382b90566) (w 0xd1426a80110c1e 0x18426740278d76 0x1b340d380c30192 0x47c116817102ee))))))) (q (q (q (q (q (q (w 0x263201ac2cb04b6 0x23408080398966 0x19423788170016 0x2704314867b022a) (w 0x55c007805f0f8e 0x11c0b88035034e 0x209440d88190506 0xa140108057101e)) (q (w 0x14e00f800d006e 0x840298215161d 0xc044374053850a 0x19ec291406190da) (w 0x15c602881a80f3 0x20a2029c00d00a6 0x7c021805300ae 0x10c718802080a7))) (q (q (w 0x14d45784057803e 0x1e8c3668357057e 0x11bc6ea84ed0536 0x2704314867b00ca) (w 0x1fdc1808035001e 0x1dc411681551002 0x8400f8037042a 0xa24006805300ae)) (q (w 0x38a40108053050a 0xb0a029c02100a6 0x84029841b187a 0x1a9436b4053803e) (w 0x36c71840578836 0x15c4828177008e 0xa14010887d11e2 0x2fc00f8043001a)))) (q (q (q (w 0xd43b8405780a6 0x1fd440087f70602 0x854006802102aa 0x90a01ac03700ae) (w 0x289c26389e90bf6 0x1bd437d899f0ef2 0x8bc1638d2d0976 0x11c033822d02e2)) (q (w 0xb2c01a80db01b2 0xdc004825b023e 0x340108053017e 0x15c10a801f0086) (w 0x364013815c806b 0x11bc0878009019e 0x5dc3fb40278cf6 0x1dc40aa80270fea))) (q (q (w 0x7c0068035001e 0x8402b8053017e 0xa140138288806b 0x7ac5c540278042) (w 0x267c3c88769152e 0x1d0c3a489cd0e16 0x135420784330e9a 0x14442f284bb020a)) (q (w 0x33c06c804700ce 0x7b40aa87eb01b6 0x1841f28027001e 0xd443c886d10de) (w 0xa1401b825b023e 0x7c021800d0012 0x8402b8053017e 0x34c35286f8804f))))) (q (q (q (q (w 0x14c013841b01be 0x912013c01f0086 0x3428b8021029e 0x845268285003e) (w 0x448b4027804e 0x1074016400190e2 0x3401085a71baa 0x11c647867b001e)) (q (w 0xb601385570506 0xb418583f906e5 0x840a480810f2a 0x1dea016c0270aae) (w 0xa6c0168c3d01ba 0x8410a81550d9a 0xb2c427800d0a2e 0x8b4647867b001e))) (q (q (w 0xdc0138283008e 0x441e182dc805b 0x199c307830b0cc2 0x30f43c280dd0182) (w 0x9c2ab80210962 0xa14010802d0512 0x213c01084c31626 0x9c647867b001e)) (q (w 0x21438986b0805b 0xa0c023802d0002 0xdc427867b001e 0x323c0068021050a) (w 0xb601484fb004e 0x3ac12489c90245 0x2046e381150536 0xd624f862b045a)))) (q (q (q (w 0x71400080250055 0xb4006802109e2 0xa1401b825b0086 0x9c2ab89c1001e) (w 0x1c045c6402b803e 0x9469483871202 0x96c08f80010bd6 0x2f7a000c2cb144e)) (q (w 0x419c809d0016 0x1f0c0ba8a77053a 0x48c381870b1416 0x8401a811501d6) (w 0x8b401685170052 0x3c0218619001a 0xac04087951382 0xdc0138557003e))) (q (q (w 0xcf469f4001850a 0x3e040810f178a 0xcc22d849f08ed 0x16c3078bdf1b76) (w 0x1d1423e8339013a 0x24007800102e2 0x10c016800d0a2e 0x7c01580810f2a)) (q (w 0x155c142803704b6 0x1dc401082c3004e 0x361ee8bee8003 0x31cc2e982010149) (w 0x7e1548d52801f 0xfd41f58cbf0811 0xcf459a836e8043 0xa60058644804f)))))) (q (q (q (q (q (w 0x1264015c0110cd9 0xaa016c4a91a76 0x2ca4321802b802a 0x336413240338716) (w 0xd616586050bfa 0x123418286f71481 0x172c2728a68806f 0xa600880288087)) (q (w 0x14e24d84ad0055 0x1ba02bc3f50055 0x136c015405b854a 0x1861c5850705ce) (w 0x1a0c13d84730059 0x1be00088ee80cb 0x1dba042c4a501a1 0x11e4141851d000a))) (q (q (w 0xc442b080010886 0x443b40939412 0x28e2588c54813b 0x29a2055c41b09e9) (w 0x2ce27289770792 0x3b205bc0dd1489 0x12fc02340cd8622 0x396073804681a3)) (q (w 0x11a073c4dd1089 0xa9434f40db81b6 0xdfc27183ce81d3 0x44611c804681db) (w 0x11a094c69306e9 0x384023412f856a 0x4ee12c804681c3 0x11a071c0e3008d)))) (q (q (q (w 0x94c023414984f2 0x55612a804682a7 0x11a0aec237008d 0xac40234165855e) (w 0x5b60c0804682cf 0xa1a0b7c185008d 0x9040c341758482 0x60e12082bc8303)) (q (w 0x11a0c2c257008d 0x90405c4187856e 0x65659c80468173 0x11a0cccb99008d) (w 0x3284023419f89d2 0x2f605e80468347 0x18fa0d2ccd1008d 0x90447341a78482))) (q (q (w 0x7164678046836f 0x34120e7c24119f5 0x90415d41d18482 0x756120835483a7) (w 0x2da20edc2411081 0x90429941dd8482 0x7a6120852883c7 0x11a0f5c53f008d)) (q (w 0x1aa4023405d80ba 0x7be340804683db 0x11a07ec24101f9 0x7402341f38e42) (w 0x11e12080cc803b 0x241c066c00111fd 0x80671d896083fb 0x15a01dc0d90075))))) (q (q (q (q (w 0xc14063405787d6 0x25fc6a48d6d13fe 0x59409d40c78b0e 0x1ec4286415d82ba) (w 0x5962dd8dff1652 0xa42044c29f0111 0x19e2109c339196a 0x172c2ad85f304ea)) (q (w 0x183c305846118b6 0x14c210bc33908b6 0x111c30780df03ba 0x106c4f041dd887e) (w 0x26ac5a18010844f 0x10fc17881050676 0x106c69880d30012 0x4620d8441044e))) (q (q (w 0x128424a80ab0055 0x2ac18440d38022 0x4600880d30f02 0x2ae24b84a70665) (w 0x151a069c02509f5 0x137c3e642278a7a 0x8be2da844c8453 0xddc1bf84b905cd)) (q (w 0x2c8450d850c846f 0x1cc08281148473 0x246400089108477 0x8fe06e8c76847b) (w 0x250a120c9a31055 0xc441b985610a9a 0x90e504800908f2 0x37ca122c397096d)))) (q (q (q (w 0x91402382498ac2 0x282420e82430042 0xe642d740478012 0xa144e8817d07ee) (w 0x107430783110f32 0x55c3f0417d8486 0xa40abc92907de 0x37452280938126)) (q (w 0x241218021008e 0x5f420d8a09083a 0x5f61df800a808f 0xdbc1cc83bf0051) (w 0x183c188856313a2 0x28240048479083a 0x2a040be42458486 0x5f6307836f036e))) (q (q (w 0x14c1cc81dd0e79 0x55c20e860b0052 0x11c0be85610abe 0x90c01084790622) (w 0x914504841d0012 0x3841cb8092808f 0x8412280470346 0x2420e841b0486)) (q (w 0xcdc01540219412 0xc441c684a1197e 0x282437c8073185e 0x37ca023c0210dfe) (w 0x3146f940939ca2 0x11c1df80530126 0x14e0108c2f047e 0x1cc029824906dd)))))))) (q (q (q (q (q (q (w 0x1bfc50486f9008e 0x14e1888021047e 0x11c029824906e5 0xc4450486f900e6) (w 0x11e01086ff047e 0xdcc1b5807305e5 0x100411f858a80a7 0x282437f8053080a)) (q (w 0x11c2af80210012 0x107401440218622 0x1a146334047883e 0x1ce0b6813a80a7) (w 0x21fa049c0570a05 0xb3c6c4409d813a 0x2b3c1d38348818b 0x5b652880d282af))) (q (q (w 0x55e000837f02ad 0x140a0bec5611c85 0xa2c04941a389b6 0x283a049c4df0cfe) (w 0x2e439b41b7894e 0x46d740b99952 0xd7c10141dd8f92 0x90e26c87c8847f)) (q (w 0x2584122c0971055 0x1a242b386188493 0x1f22128c34d049b 0x92425181931462) (w 0x64e1a6868b0f36 0x106433f81d51285 0x9441a684f10326 0x64c12689188327)))) (q (q (q (w 0x80a0c9ce3d069a 0x7f20c9c193050a 0xd3411e80250046 0x74432840238326) (w 0x23ca0c9c6290a12 0x1942124c10513ce 0xaaa126c64f16fa 0xd4460f42518c3e)) (q (w 0xce4065400b8016 0x10441528b548197 0x40408288e084a7 0x95e2c283a884ab) (w 0x17da038c0710139 0x70433842598b3a 0x3fc08180170fa6 0x40e34581b6802f))) (q (q (w 0x6de27184e50055 0xe2130cb670ca5 0x10143b9403986f6 0xe0c1be81dc84c7) (w 0x272133c00906f2 0x54014426b8ad2 0xa62008056802b 0xed202bc0011b21)) (q (w 0x12a400d427386ee 0x9d6252894a8037 0xea10bc4e5042d 0x45f8403b80ea) (w 0x19e004806684f3 0x34a13dc57708b1 0x1c6a2428393be 0x13e02780d2800f))))) (q (q (q (q (w 0x272142c2850139 0x153c04e421d843a 0xa262aa809c850f 0x272148c55b0139) (w 0x6d404e42218442 0x6c60d8809c836b 0x27203fc07f0139 0x1ec04e40838106)) (q (w 0x1de03b809c80f7 0x272036c06d0139 0x6cc04e427d84fa 0x6760d0819c813b) (w 0x6020c4c1a10311 0x68411141818342 0x88e0d082248367 0x5d2112c1a10ae1))) (q (q (w 0x175c26241758342 0x14bc0f081808343 0x7863b882850a56 0x2d420fcc1f90339) (w 0x24f2110c0870442 0xc7a14ac94d0002 0x404043803b0072 0x9ac1b8429784aa)) (q (w 0x137412142998106 0x2a402580a48487 0xa7601881808097 0x3552155c0630359) (w 0x1d3c28242a18542 0x1f5c36084f6855b 0x449042af8592 0x14b2159c9290563)))) (q (q (q (w 0xad622081e90c1e 0x9720cac31d0329 0xecc22742b7938a 0xa7c6cd42bb88a2) (w 0xa3412642bd8552 0x99a126c2e10db6 0x108c026847918da 0x129c24b81dc809b)) (q (w 0x165c0d985f6851b 0xa3429141b38baa 0x10e26f80090086 0x18a4665804d0499) (w 0xf44059844503fe 0x2ac26f8013051a 0x4e35a80090126 0x7c2026c5490be1))) (q (q (w 0x24e2e0885f154a 0x171c2fc82591145 0x12540d140ab87e2 0x68e1f881dc8167) (w 0x7c61fd85a30bed 0x99a0ffc4e103b9 0x116a038c07100f6 0x19dc3058c6b181a)) (q (w 0x8a4106407b8cea 0x264015420d8cfe 0x29e02580a7011a 0x29c1fe83f30055) (w 0x9362cf81dc814f 0x96650e87dd03b9 0xb0626f868501da 0x178a009c67f0025)))))) (q (q (q (w 0xa3e6a483b1051e 0x772021c67f0085 0x24c34e82c387f6 0x1a1426f8c5d0c12) (w 0x1af46a442c58afe 0xb1e4bf89cd0826 0x38e0718b530275 0x182c31787e903b9)) (q (w 0x7d60fa8222859f 0x282039c12f00e5 0xc3c015412f83ea 0x85c10980671812) (w 0x17340ce41f58672 0x1d542a68513004e 0x522013c30d1756 0x2fc0ed42d789ee))) (q (w 0x34d436c81f885b3 0xb7615282d485b7 0x1a142bf804d03b9 0x1dc37c404d8b82) (w 0x87404f406d80da 0x2414482c480ef 0x13f 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,767548819398283230912360726549),(3,990911778010669189),(4,163),(5,72846340952475784269037701),(6,8560302679977648242821),(7,76775645059159007155069068),(8,123709488275657),(9,9408979020254092648649),(10,119860929085644),(11,68008829591320030394089500),(13,1013431975707648145),(14,1085494519158644788),(15,11806479219254102401053),(16,15369674953),(17,9335079445721493610551),(18,16979255381),(19,631419243951203857425684152361),(20,123709689569481),(21,131956026753228),(22,1080987620459790493),(23,8154397711225463095432),(25,77380107905922524633079953),(26,572017631386066966),(27,37783433377473435775156301),(28,9334975825542240157836),(29,882795697455374469),(31,42374010715946587046437488984683856004),(32,1044949476249313351),(33,1148557008704381143),(34,4686036006251989999657),(35,117112150016204),(36,63776814436899185663033489),(37,936845489248239751),(38,9408924972111030395086),(39,262469585601352524755626270751),(40,9408879933364500881543),(41,1148550411231813822),(43,2039862),(45,4686036006801745813524),(46,596759038729724023150413791284),(48,9445881515600766533777),(50,9408961005855583051933),(51,1080990919061856388),(52,15385156547615750807578),(54,1080944184649654312),(55,16711745608),(56,9799016488),(57,8449410521610939695156),(59,6383226549524195508264),(60,9408979025201693687970),(61,77380661330763833568460990),(62,4685801187111571103467229456957588),(63,9731907624),(65,13490004008),(66,123709353599123),(68,1842040974185308206),(71,7637857377803532640389),(73,5192928283823850728894325843427490),(74,38388006967750141495722032),(75,69824827285535),(78,11074084904),(79,9408924972110761877544),(81,1139527817203261573),(83,594279228977908990835833241735),(85,348491517900040969106030820321029466202153),(86,10404368998033204142103),(87,999920077985456290),(89,9445881507354026614992),(91,117111747322013),(92,76472897032376939128995893),(93,117661972979867),(94,118207835955252),(96,120410818715796),(98,1720444884227964975),(99,567611759503734255396903468784800263159852),(101,9408879932815282159817),(102,16711843924),(104,1013428127953821748),(105,8322211925),(106,1080981019094589574),(107,1153045213423575185),(109,10537312308),(112,14295408692),(113,8117414167029220417588),(114,117108525670452),(115,9187564039927376830671),(116,563000536660877332),(118,1148544363515273416),(119,4685743240939995267092),(125,126035128889805807785943100),(126,9150404798165424414773),(129,1139543211977056444),(132,72544072541029185182908548),(133,77380144799410672321093833),(134,117659959222405),(136,12013690932),(140,1116972981668618372),(141,9224371956933029240979),(143,1491011),(144,1396185707164614678),(145,1396185707164639254),(146,138555177050236),(148,2150173129678328833665701966479376),(149,968378385771675814),(150,8560329705973928763527),(151,594274089530524593621742714921),(152,9335178533710866424028),(157,846774597487591476),(164,1499188),(166,631419243840446821342454792354),(169,12685041716),(170,12013838388),(171,1121520016971981000),(173,614056042328513177039824937013),(174,842263300809064500),(175,38386863039906499495591956),(176,37783101282031965538123829),(177,1013431975708008605),(178,9445849982156366487709),(179,139100906020916),(180,2576128491667288976621953020477446),(182,47834460495901),(183,125905155432500),(185,1148550411231879313),(186,136351656091689),(187,3726625148993387438100),(188,10773348923201055662084),(189,10773348927599370608644),(190,1148554809546907849),(191,136905372770529),(192,774709854475821097),(193,1135011022429847605),(194,12684927028),(195,139100905775156),(196,1026915284114505769),(197,767554863178799545422083964932),(201,5192928284428276736200244093747253),(202,1031442526463107124),(203,262470492369558262365773406226),(204,564567156693471051244406808628),(206,819750800901324841),(207,1026937826451808308),(208,7464738912279247193402483138699281),(209,1085491219885859020),(210,1139534415213010996),(211,138551150108725),(213,1148557009844174920),(216,11879637032),(217,2854841154338435447385114712755921550065139753),(218,15637815336),(219,1148549861341847756),(220,1085494519158989007),(222,114860497212371975625351241),(224,123709353918621),(226,120960709206068),(227,102266259734690),(229,71946493676245762537683182017566621702),(230,14020966716627682312237),(231,954848892909838389),(232,103915594154037),(233,860291444220592181),(234,9372085527150213128245),(236,1139534415078654100),(237,76170443977819527712964661),(238,14631420108),(240,9187523509730156249220),(241,623988277988702333652834582581),(242,122060220301447),(244,76171182140351087094431797),(245,123709756710964),(246,9335065897534787518516),(247,76473413554718502403940404),(248,77380144857960215316136109),(249,1013427027905683508),(250,77077876478041564615672009),(251,9445881510652964102334),(252,860287595594170409),(254,1736788),(255,1148541615004664012),(256,1144050657008476245),(257,139104865665236),(260,37783470270965980770877486),(262,9408979020254428274903),(263,13577366650331427348521),(265,8855477605105967636676),(267,1148544913002586313),(269,1085469776657268881),(272,72846082373759442292351016),(273,1080961229026328617),(274,9150666052579047833641),(275,628946084029563746231822835878),(276,1153061707440644303),(279,172884213875458018691234191358222999273476),(282,262463237633895815541051154436),(283,9445867996554674692252),(284,77380587624862778054598864),(285,118210990080135),(286,1753174),(287,1139547061341659350),(288,9150157086438265118780),(289,1117016417613045964),(290,136347965382711),(292,1117014767808077896),(294,1139543212782469326),(295,77380144830938617283666056),(296,1711436583985127484),(297,2576175536713327825012629216600095),(298,136353871487108),(299,8117504253867792105581),(300,1153054010859307226),(302,1657386792661942313),(303,1711436585126035509),(304,76473265985273360310304932),(305,1085478024404041873),(307,9798992004),(309,132506789158952),(313,8892371100950639321293),(314,8302034749398053003409),(316,77380661420850671200747726),(317,4649079449018291306540),(318,1499176),(320,426024),(321,4685864854624353722423),(322,2039848),(323,128108608659496),(325,140204712927451),(326,139103322218702),(327,34714767686530264434085719270672340702952971157548),(328,128108608430120),(330,107),(331,344406966016780825346916566799488803569809),(332,1085481872896081960),(334,774709855079800873),(336,1441214007326711853),(341,10920801280799883444229),(342,574474002033440945681464942790),(343,37783101074844939383521311),(344,16711942240),(345,1835104),(346,41875550220003123746487804135908474933),(347,1391674414647083049),(349,1540278906820091926),(350,309517049897614463419134754832),(352,9408924971561006063816),(353,1085491219885859022),(355,126038966321514534566322261),(358,990895282651799685),(359,9408970008107035582668),(361,144295676237479092629783422816950273032236),(362,15975159623998408925225),(363,11806740434632982380585),(364,76170443977819527175381013),(365,77077913371533558714646569),(366,15975443351874444894249),(367,140200551833772),(371,140752589652175),(372,262470492295739760873408970758),(373,3657476037802967013552518815928230494878187526),(374,127008023060627),(375,27381235811),(396,1139547610023682263),(399,1026937276964864197),(401,1031442526463230085),(402,1026937276696404100),(403,564564738657337360201624387716),(407,71780786473970803196903463473769521158),(409,8043748802220925706402),(416,122060220784775),(417,4686035991408582983709),(423,1116979029318107270),(430,9335174023513430990996),(431,139104395993301),(435,117112082899092),(438,8855342465227416567954),(442,15053020595190753755202),(448,9372081020809457844379),(450,38388006967745190941876272),(456,4685720721842011086868),(461,37783101282031965672456265),(467,123709756727431),(478,120960709206212),(483,69823915677937124003561619),(489,72846562295392469364818062),(491,139102516387987),(493,1148554259388358860),(496,2292140091872566547532887208828933),(511,8892253978219175354504),(522,16912449632),(523,1540300897656692758),(524,77380587588826834210037960),(531,14430027923),(555,945888953394594157173219557438),(565,129661795582611912733114394),(566,77077913371533560258347208),(570,15385039471619370197028),(579,86321730297989),(584,1148557009375387855),(585,1035913681906868245),(618,1040449725516660871),(627,7674773355910401163398),(629,1144037465621504206),(635,11806479219254102499369),(636,117108525678728),(637,2064508),(653,3210116313280386842655),(658,76775645027646455489872070),(669,15385147566807593812028),(686,140204444623077),(693,990887036851560596),(694,123708816728197),(695,139103657795741),(697,594279229125681128751108784272),(702,126035128889805807785943060),(703,1148550411634614491),(704,616566683599501159923202826281),(705,69219342092158518741409940),(708,1013430876867518609),(710,1540298698364862486),(711,1153061708514468047),(714,14094852773211485233174),(734,1085497268072390820),(740,9445881516150320717996),(746,1144045712428351662),(749,138555176222816),(761,8781690632659889864870),(769,1031444175731146949),(771,1945622115810689074),(776,116561655931021),(787,51178016225478991900676069276831260692),(793,140202833797267),(801,1153045214095073425),(817,9482775003198496850098),(821,2031760),(823,1121528813467697297),(844,3481897),(845,1769950938648330244),(846,9408884439714182652111),(848,2576175536713622981926657091674158),(849,11363649245956488470569),(850,127008023134343),(853,15385147558010427047996),(855,1031441426817859781),(857,4169450593402741030960),(864,2629943),(867,3350811),(874,3252517),(882,1720444885033271351),(886,1783483730447679532),(887,1819512527466643500),(889,14352044320389790793794),(892,131951194325124),(901,3547447),(902,16644177951),(904,14942340130748496445506),(910,3547457),(911,228702579818544),(918,4169450589554852831249),(919,3481929),(920,1441220604396478512),(927,572025879401029680),(933,267425577257171169380632272937),(941,1148557008301686999),(944,15385147574503101579341),(945,38386863030895451614470164),(952,2039860),(954,15385071001765033975876),(963,15237402456538739040278),(968,3481969),(969,932341889620869256),(978,1085494518890438791),(979,1884189),(981,1884316),(987,8214655695967844510660144619077663),(988,51177427936563469212387987541813526534),(990,64987179291709346206105745),(996,136354073264332),(1003,1396146124611698719),(1005,8560329705970036015239),(1007,1040455223410811063),(1012,1040455223410835663),(1016,120960709206173),(1017,136351724003460),(1030,1153054010859233485),(1043,15033663584),(1050,1945624866401779772),(1052,1884257),(1057,123709756727446),(1061,1013431976244936861),(1062,1153061707440685271),(1065,1396163716932059167),(1076,1031448024021835924),(1121,110510986133639),(1136,136349240836228),(1162,1445725307562344510),(1189,1013431976714641553),(1191,1031445275242373253),(1202,14093884498192558907423),(1203,1540282755446382614),(1207,309517654545131344502293340220),(1212,3383639),(1214,3383607),(1215,3416445),(1220,1396163716932083743),(1222,8117549263472565567628),(1223,67),(1224,12655038443398636167190),(1231,3383679),(1233,4686035995259021262879),(1238,1153054010859307153),(1240,1148557009912430812),(1243,3121473),(1249,1008875594085826632),(1252,2548021),(1254,3416405),(1262,3449173),(1268,1720444884831944759),(1269,3137857),(1274,572004987136565279),(1275,1153054010859290825),(1279,262470492037476332793191841836),(1285,3416373),(1302,15384967400829514850324),(1305,140752589643931),(1310,115465033918152339079282710),(1313,1391681012522254396),(1316,110510986133649),(1318,14362091606),(1325,1396185707164614694),(1326,2031633),(1331,3449161),(1339,1387141674270367780),(1345,9335097462319832735908),(1347,1139514621251829917),(1351,3514711),(1352,1148557009845231823),(1362,9445818464106941382829),(1364,1148555905367113890),(1368,1711436586065731629),(1373,12544240884268099321929),(1374,309521885785499995704404811836),(1379,3547445),(1389,118210789040275),(1397,1950128461331210262),(1399,1396163716931960863),(1404,7674638263315883761806),(1413,936828446616682629),(1427,1153045214564933789),(1428,1153045214363574429),(1451,1711437685778513980),(1452,1720444882952609847),(1453,1139534415078768788),(1455,1720444885033402430),(1456,1720444885033213983),(1476,1657386792527724585),(1480,7674750854955835465861),(1507,9445872508951535780027),(1511,140204444623080),(1515,4685743240939995267094),(1516,1044947826981871749),(1518,8560221605838304977032),(1531,8523395679379461947524),(1532,8117490733720443977873),(1537,2031645),(1540,140202431144134),(1554,122060220809399),(1561,1153054010859307209),(1563,1387141674270367764),(1565,563012082606710825),(1568,139102651064477),(1569,175934679687228),(1574,8301958157414907936913),(1575,9335178530961348853917),(1581,9408884439714182586569),(1582,9445881521099398504670),(1585,1013430876867518665),(1588,123709488226439),(1606,122608030015634),(1612,1013427028240867476),(1620,1139534415481462938),(1623,9408852908469007302810),(1625,1153060607123661005),(1628,72544293960510362747117716),(1639,1540353673946349590),(1667,1040455223679312073),(1671,2576128491667288936085707345477676),(1676,136349979156614),(1699,1044949476249747601),(1705,1441214007326769193),(1709,38388006882169101574660118),(1714,1441220607819104301),(1716,32038674249289998237229062),(1718,2535563671855448907461402672087084),(1726,14905446623357811671084),(1728,1333091880732368901),(1775,14093884496544566591535),(1784,8301958181607116439685),(1788,2031772),(1789,1148557009912299708),(1791,1117016417478754461),(1792,1117016417277452433),(1793,9408956494009484419229),(1794,2031713),(1795,2031840),(1796,16644276321),(1797,1153054010859290769),(1801,16644276255),(1814,15436218465),(1828,1148554259522642124),(1836,136352931922057)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2752866 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x87620d80e106cd 0x18442c1829d04c1 0x986329813d0c12 0xba2144c17108e9) (w 0x441142318462 0xa14ec14f1056 0x183432940038d82 0xccc5ee802a858b)) (q (w 0x138c126402b8012 0x2424889b100f2 0x64c2d581d2849b 0x1e46fd867b036e) (w 0x93400480011362 0x6e413987c880f3 0x6de00088388327 0x40e9c56f1241))) (q (q (w 0x42c0ab424d853a 0x1a3428682c30d1a 0xa943b1410b81ce 0x9ce341884c82af) (w 0xb0e23f87f103f9 0x42a170c29d0561 0xff40ee42e388fe 0x10ac19742f187e6)) (q (w 0xabc16a80ef0322 0x30ec10a82d1045a 0x18744a088231162 0x9fc4c782a50002) (w 0x251a0c8c47f0216 0x423f819104e6 0xa7412685db0586 0x7c20c8c28505c2)))) (q (q (q (w 0x18b40e385d50436 0x40c09881d10366 0x39c0ee859f07f6 0xc6434480790002) (w 0x180c20c40798012 0xb9c18c83bd0022 0x1e40fe80e78d12 0x1364301892e80f3)) (q (w 0x2bc1de8c3b09ba 0x176c08588ff1282 0x24413800100f2 0xb8c1584079850a) (w 0x44a380010b02 0xa1423f82b104e6 0xa7423f819100f2 0x29c043826680f3))) (q (q (w 0x772053c06d0f26 0x380405380a9011a 0x101c386406d80da 0xfec12140a78a0a) (w 0x2be34582390a0e 0x44c04d81bb03b5 0x2341ff804b014a 0x87c16c8156814b)) (q (w 0x20ac04680a5040a 0x25841fd870d12be 0x12ec26e84df0486 0x20ac05380af1056) (w 0x11fc14e8929014b 0xca41ad40a780f2 0x3f456d805f11e6 0x299c01c81151492))))) (q (q (q (q (w 0x57c38c80bf085a 0x20ac16884bb1aa6 0x2342b6825512c2 0x1a3c62089070486) (w 0x24a426f847f0066 0x29c4ac8215053a 0x88c025410380f2 0x323468c81bf0386)) (q (w 0xa6c09c813d0162 0x3804053847f0206 0x24a4121808d09b2 0x250a058c079053a) (w 0x6d40d880550a8a 0x1fc05480a109ce 0x3804046800f0162 0x29c26f84d909ba))) (q (q (w 0x1e414e89290486 0x1563058c4e801f 0x1e4415800f0e19 0x10846128174801f) (w 0x1414415870d1c02 0xa7403c8929001e 0x19c4a140a188fe 0xa5c28b81788163)) (q (w 0x29dc376816b0daa 0x1c0c1088a0b00d2 0x2a1c0918bd703ce 0x121c16680eb0536) (w 0x22e4058801901b2 0x3804654827d022e 0x14144ac894d1296 0x141c32b868f1882)))) (q (q (q (w 0x29c415870d0012 0x24a4050847f001e 0x1da00cc079053a 0x21c0d381830136) (w 0xe9c08e8067059a 0x38042108caf01da 0x1d6c282894b0b12 0x1c34038c63300e2)) (q (w 0x3c050801912c2 0x24a423f882b014e 0x1e46fc829d00f2 0x665218c36801f) (w 0x2aa203bc009038d 0x245fb40798012 0x29e004814c8143 0x1ef2058c009078d))) (q (q (w 0x2402440ed8012 0x5e00480168093 0x62004c0090125 0x2c413340198c3a) (w 0x24c06f83228127 0x24e20d86a50326 0x62058c1451055 0x37fc057895f054a)) (q (w 0x45405f8d1918d2 0x88412a8df9001e 0x22e40a587e100fe 0x664b08df904fa) (w 0x135203fc5cd00ed 0x2fc68c8431081e 0x37e12a8114815f 0x2be06c8255015d)))))) (q (q (q (q (q (w 0x241c081c4a50fe1 0xab2085ce071bf2 0xd3a089c33f09ba 0x15b45418255013a) (w 0x44c29287c9068a 0x24dc28982870172 0x10c6fc84ab04fa 0x2bac3a6409d9286)) (q (w 0x103c2308abb01d6 0x2e63f4833f09ba 0x9f441580fd0e19 0xd42ec8bd681fb) (w 0x10dc12380fd01d6 0x11d43ba8abb015e 0x22e44a1800f139a 0x23cc1808df904fa))) (q (q (w 0x3145ac8d68806b 0x1f242b680a10976 0x99407580f31086 0x1c0c3dd82a10fae) (w 0x27405c80350e2e 0x2534007804312c2 0x8b4085895911e6 0x22e44a1882b0592)) (q (w 0xd66fc8e0704fa 0x1c2c0e580f304c9 0xb241168b570f6a 0x1c42b9409d854a) (w 0x1a740338dff0ada 0xa1c04e896109be 0x237c00789370a26 0x250c13e882b1172)))) (q (q (q (w 0xe6a038ce071bf2 0x30c038830102c2 0x3c01a895f01d2 0xd6085895911e6) (w 0x5d202ac29b00a9 0x154084407184b6 0x12ec05f80cf02be 0x115a02ac1070142)) (q (w 0x14c44cf89cd05f2 0xb940c087150e2e 0x154130829b0572 0x15b42d280a10976) (w 0x41c3ef88430f92 0x24dc28980711172 0x8540858429001e 0x25841688959006a))) (q (q (w 0x12ac41589430086 0x37a02acdf91c0e 0xa6c3f0805f059a 0x1b846a9814b035e) (w 0x5dc14480bf0e2e 0x20ac168805502e2 0x3c255804312c2 0x381c08589431bf2)) (q (w 0x256401a821511e6 0x2d5c4db84f68087 0x1f2202ac2a505a2 0x22e408387df1086) (w 0x137c033856d00e2 0x257c415805512c2 0x250c00780350086 0xd64ac8df91c0e))))) (q (q (q (q (w 0x184c30782270255 0x346408483450336 0x7e42f94043819e 0x1f7c2e5833f0cf2) (w 0x27c00c405f89be 0x381c01a882b1286 0x17cc0fd819c8033 0x13741a0807187a6)) (q (w 0x37fc3ef85c3067e 0x381c01a8019014a 0xa200cc9431bf2 0x20ac0a789291a0e) (w 0xce4148808306e2 0x5d201ac9430032 0x15b41d080390086 0x1a3c2558c630f92))) (q (q (w 0x37e40b2803505da 0x381c68380290426 0x7d201ac0191286 0x341c014803509be) (w 0xd600c89431c0e 0x341c3d2800d11c1 0xce401a85531c0e 0x364a1801905da)) (q (w 0x208a00cc3ab0411 0x3201ac94700aa 0x128c0734039850a 0x10c01a81248087) (w 0xb7441a40358002 0xe42021c2cb054a 0x25142b787ff0926 0x251c01a88ff0086)))) (q (q (q (w 0xe401ac2150002 0xb8402b800f001a 0x44a04055801a 0x15602a800d013b) (w 0x18f430d822904f1 0xa9427b871712fe 0x1ec15f820d024a 0x417084df0d06)) (q (w 0x400780551282 0x117a01cc039001a 0x11c4015407b81da 0x21c5ec82cd0266) (w 0x404082810f04ce 0x2f640f0407b80f6 0x183c210802b061a 0xae040856100f6))) (q (q (w 0x53c077800305c9 0xac71640038596 0xc14d82a30ffe 0x23fc10a80351242) (w 0x11244a089471162 0x9fc01082850002 0xc0be82e08007 0xe007800d0072)) (q (w 0x251400988391385 0x44a0892f1876 0xc02a8657069a 0xe0068039050a) (w 0x1eaa009c0451289 0xa32015c00103a6 0x15a01ace0b0c86 0x6dc01585db0086))))))) (q (q (q (q (q (q (w 0xae0008947050a 0x6dc00082c11241 0x2f3c01540398056 0x3400180390aca) (w 0xc40ed4003801e 0x7a418e85310b06 0xea2006c0d50df2 0x1f22007c0910b52)) (q (w 0x144c434800d00a2 0x1b43f0400d894a 0xae4ac82050432 0x27fc33c81e700f1) (w 0x19e2018c3ab0b96 0x1f24317811d00fe 0xc64a688df0062 0xe64b082451231))) (q (q (w 0x245416b40458006 0x1d408c40518c3a 0x32cc700840a80ab 0x1b6251850d05ce) (w 0xe600180391171 0x141c28683951c91 0x214060802a80eb 0x1d433f895f0e62)) (q (w 0x2624164897d0e2a 0x70406e80391056 0xc45c8919094a 0xae70289291bf2) (w 0xe6483815b01a5 0x24644a688f30056 0x1c32015c0031172 0x24a405b8e4904ea)))) (q (q (q (w 0x16544b040799c0a 0x1c2c54787c300f2 0x3ac41589890e12 0xc48c890709f2) (w 0x97c00c863c80f3 0x39244a5847f005a 0x82c4b080a9011a 0x1cc45b08403040a)) (q (w 0x25fc38a87c30fc2 0x1c0c4be870b0296 0xa9441589890592 0xac041807901a6) (w 0x246446f89591bf2 0x22e470289290006 0x258434280748033 0x262438587c316c2))) (q (q (w 0x7041af895f1056 0x24646018805094a 0x22e470289290006 0x23cc01c802b8032) (w 0x22e40018919129a 0x2584342824e8073 0xac48380d316c2 0x20ac4c4870b0f86)) (q (w 0x1004041826b0532 0x246445c80190072 0x9f470289290006 0x139c1e58b0a8033) (w 0xe60ba80188057 0x16142a4874b126d 0x642e185f70bf2 0x2ac00189190822))))) (q (q (q (q (w 0x1440ea895e80eb 0x6416884d31286 0x24644b080391c0a 0x1464ac882b0006) (w 0x1b633f828b00d9 0x78c4c681df0569 0x5c0068049044a 0x253c04284410182)) (q (w 0x1b44af8c3b126e 0x49c25281c101ba 0x24a448380511bf2 0x256401c80191c0a) (w 0x253446f8252801b 0x24644b080d311e6 0x92a036c82b0006 0x1e611585b3056e))) (q (q (w 0x22c57c804b0135 0x4f40ed81a703ae 0x19e403c82768097 0x9742dc823080f3) (w 0x28b43c887b90496 0x72438b871b1416 0x1e415f82df1aa6 0x45401e819b017e)) (q (w 0x18bc08d805511c2 0x14141ea82f108ca 0x1f84243894d11be 0xa9441589430296) (w 0x1440b6880501a6 0xc48c800d0072 0x381449488f312b2 0xfc2a3403d8032)))) (q (q (q (w 0x12c68c80cf0336 0x136c27f8669011a 0x121c01e8e4909c2 0x52c3f08061004a) (w 0x250c61d89370a26 0x256401c80d31056 0x3400c816d100a 0x24a402880031232)) (q (w 0x198c33c403d9c0a 0x9c413680bb0c5e 0x21c7248135131a 0x1fcc07f856d01b2) (w 0x1f842148061007a 0x30ec49b85130296 0x2014069882b1286 0x3401c805102da))) (q (q (w 0x24a44ac80031232 0x163201ec0191c0a 0x94431e82e901ea 0xca44bc897f0d56) (w 0x354c2a387150e2e 0xfe06982bf04de 0x50c235819708a5 0x354c2178141027e)) (q (w 0x1ecc38e897913ba 0x18f43da87a90f5e 0x30c01f86790c36 0x3a41d584e10b96) (w 0x144c01e847f005a 0xa9449b882b1286 0x1440b688051876 0x2564006841101a6)))))) (q (q (q (q (q (w 0x640018919129a 0xe44798e051252 0x203472489ac801b 0x1b4483403d8d0a) (w 0x2140248440807f 0x49c1bf8007002e 0x1e06e81c10852 0x37400380c109dd)) (q (w 0xc6fc80391096 0x347028929080e 0x1e52e87e1007e 0x2464003847f0481) (w 0xc11f895f054a 0x25847028929001a 0xb944f58b5e800f 0x297470587e0802f))) (q (q (w 0x24a400680070d0a 0x87c03a403f9c0a 0xfc42e48a5d0fc2 0x12a46ff89071c92) (w 0x1a1401f847f094a 0xe40068df9000e 0x64702892911e6 0x3743f9836c800f)) (q (w 0x3610180a307ae 0xe201fc0b11009 0x1c001895f001a 0x2fc3138d18801b) (w 0x81c5c887f3022a 0x25fc17281cd040a 0x1f0c3dd871d158e 0x22e41528b6105a2)))) (q (q (q (w 0x18746fc882b008a 0x204028823f12be 0x237c4b0866b0806 0x640018919129a) (w 0x1167028929000e 0xbe68c8099005d 0x4543f98315011d 0x204201802d005e)) (q (w 0x3c09780a8805f 0x252c724808d061a 0x100c0408039005e 0x3461d89370cd6) (w 0x1c00c89591bf2 0x360228e051252 0x98c0e780591185 0x39241d2839d09ce))) (q (q (w 0x27dc4d681ab046e 0xfc3f08081007a 0x1a140038401069a 0x38144948045001a) (w 0x27dc7018c32801f 0x34342800f0033 0x38144948007008a 0x1c00087a6800f)) (q (w 0x1c00087fe801b 0x6dc003400d801a 0x492017c2b3001f 0x401784f103a6) (w 0x1a01cc00d000e 0x15ac0c0403f850a 0x180c17386170a5a 0x110430780c1129e))))) (q (q (q (q (w 0x7040f4892f094a 0x30ec252863501ba 0x1c01c803f0002 0x1a022c00d005e) (w 0x208a022c045013a 0x23bc13f88b1009e 0x1c000893d11fe 0x8f401c82a5008a)) (q (w 0x3e411740498006 0x123406180c9002e 0x10c02d82cb17ae 0x449e827f1162) (w 0x10e0668215054a 0x8f40218065128d 0x4001803f0092 0x11401c800d000e))) (q (q (w 0x1c0008941005e 0x171c55282de801b 0x4c4a3402f80a6 0x342eb80070002) (w 0x176a01cc6350027 0xacc003800d06be 0x11fc33787ce8087 0x22f440989a30296)) (q (w 0x10c01c82a504fe 0xfc003800d047a 0xe6001800f0566 0x208c35189c91311) (w 0x8f40038001125e 0x28cc65740438006 0x163c0ee8047092a 0x343468039101a)))) (q (q (q (w 0x23fc003800f0566 0x24ba007c0070002 0x1c00080130aba 0xfc11e8025001a) (w 0x10a006c003001e 0xa9401f800d0a2e 0xc11e800f01a6 0x772001c00700ae)) (q (w 0xfec0d1400789b2 0x7dc01782da801b 0x1a14236854907e2 0x13840048c5c801f) (w 0x26342804d07e2 0xaca009c0dd1931 0x1abc5ad4025829e 0x1ac133402f83b2))) (q (q (w 0x203405981dc8073 0x99a01fc6850b1e 0x10e352833f084e 0x3822022c0030ee1) (w 0x1140d289291882 0x22e2023c4fb0006 0x2a444b040498292 0x52445c882b012e)) (q (w 0xa74159835d005e 0x11c001823d01c2 0xc0a4402f89f6 0xc0b38bc6808f) (w 0x13600182808097 0x13aa027c0931285 0x13c4a180670086 0x195c20d81c5032a)))))))) (q (q (q (q (q (q (q (w 0x10e526800309e2 0xc49480d11bf1 0x10e1228043047a 0x6541ed825508b9) (w 0xc11e841b043a 0x256400f8804809f 0x1f8401e8e011096 0x7e00181eb0296)) (q (w 0x1bbc22a87b704b9 0x151c558832904f6 0x144c00785cb12b2 0x8cc0c6818f1286) (w 0x214c57785ff0c0a 0x25f44bc897f0f22 0x7c38a87170e36 0x3dc224825b023e))) (q (q (w 0xeac4b08e490592 0x9443481eb0f92 0xbc010894d11e6 0x13c415800301c2) (w 0x3e021804d12c2 0x9a4132818f1af9 0x96c08f871105a6 0x105c51e818b05fe)) (q (w 0x862078cce803f 0x114001800f0091 0xce460481dc801f 0x964a18217004e) (w 0x7f2013c0d30479 0xc09d402f801e 0x10e00180e4807b 0x54a024c0030221)))) (q (q (q (w 0xc0aa404f8006 0x14e001817a80a3 0x61202ac00302dd 0xc0c340578006) (w 0x16e001819880b3 0x2f2030c003033d 0xc02e40658006 0x1ae00181ec80bb)) (q (w 0x7ca036c00303dd 0xc00e40758006 0x1e600181a4803b 0x36a03dc00303d5) (w 0xc070407f8006 0x216001815c8107 0x38a039c00300e5 0x1a2c01a40038006))) (q (q (w 0x23e0228958806b 0x1fc08a84870071 0x384c34280188073 0xa7415940199056) (w 0x1742e280768123 0x5fc4a1800f003a 0x13ec2cc868b0096 0x99c12a87da803b)) (q (w 0x2ca42f685048097 0x15b42de800b0486 0x6e46ff854900aa 0x108c1c0400b82fe) (w 0x2c025804900ca 0x20ac0a3880500fe 0x250c28985490012 0x802005c63502fe))))) (q (q (q (q (w 0x5fc4a185490012 0xbc00e800b047a 0x1c03340098122 0x162403f82cd17f2) (w 0x26004808e800f 0x1a436380ad0241 0x27fc1ba8233053e 0x7603788f28017)) (q (w 0x1f82024c0451285 0x12ac02c814b000e 0x296a025c0010bae 0xb2c0c78ddf0bfe) (w 0x384a02ac99f12fa 0x427d882b0096 0x12e00480910092 0x1c343218dff0065))) (q (q (w 0x18d42eb86570d1e 0x20ac10a8343100a 0x7f402480010067 0x12c048804d001e) (w 0x100c02040498012 0x134c3f0899108aa 0x20ac16580f70296 0x8f420889430a9a)) (q (w 0x1140488049005e 0x12448c402f803a 0x35b40b4842e8083 0x10444cf805513d2) (w 0x3c407c82830c3a 0x1a6a025c2a7053e 0xaf4365818f0556 0x1ca43c581a102b2)))) (q (q (q (w 0x85414e811f0dbe 0xbaa02ec2a70012 0x132c22581690e5e 0x267c02589e90e92) (w 0x27d44a6811f00ba 0xd0c01782830c3a 0x13ec0268009042a 0x3c48380490406)) (q (w 0x12e02080f101f2 0x1d8455882510015 0x1c5c2db897d12fe 0x18746a980170e2a) (w 0x2e10a83430596 0x1e2c0de81a10251 0x1ea436f87290e86 0x5e004829d023e))) (q (q (w 0x7c6b683e10d41 0x25e44cf80550316 0x356c265801712fa 0x2c14f82a70096) (w 0xb2c10a82830686 0x253427d841113ea 0x3c0208203120e 0x134024829d023e)) (q (w 0x2e022802f0012 0x2c4b0802511e5 0x13c0034017809a 0x108428286150816) (w 0xb3c02f81dd005a 0x15b426f8067000a 0x37e426f80670a26 0x5c1a689611286)))))) (q (q (q (q (q (w 0x2c49480090bae 0x1648c804d053a 0x139c1b983a11c91 0x100c040894b025a) (w 0x1534415870d18b6 0x153462d802d0a26 0x23cc4a18df90a26 0x2c49489610bae)) (q (w 0x27fa003c009053a 0x35940c78233099a 0x2bbc13289670576 0x25f44bc871b037a) (w 0x1b7c34c89cd12fe 0x3dc06984110dc2 0x18dc14740178592 0x181c4e6897f0f22))) (q (q (w 0xbbc38187070e16 0xa7c044818b046a 0x63c10a82e51aca 0x62c1a9820e803f) (w 0x1c6c4be87870f22 0x6a4031801f0e2a 0x8540698411035e 0x7e00b82c901ee)) (q (w 0x1b4c0d6806300a5 0x6f44ff86f3031e 0xcac4e6897f058e 0x8ac429851b0e06) (w 0x359414d829f007a 0x854069851705ca 0x2402680170592 0x29a012c16b023e)))) (q (q (q (w 0xca40c6822b00e6 0x25f43c38aef04ca 0x5ac04280250e2a 0x145c07b82c9003e) (w 0x144c0268009023e 0x253403f89431056 0x241c002800712c2 0x1146fc800f0016)) (q (w 0x600088b0800b 0x1602380051172 0x11c45c4007926e 0x1402289368013) (w 0x20c03d807c8017 0x3e002841b0022 0x24402280350e19 0x13ec02289591056))) (q (q (w 0x2440818e128023 0x2fe41218504803f 0x9603f8045080e 0xbe2e1833f00e1) (w 0x2e4401585ef1a8d 0x29240408255010e 0x1fc02281650476 0x95c29d402b880e)) (q (w 0x15b404687bb064a 0xa6c25d824312ca 0xc0420380250a0a 0x114483802b11e6) (w 0x250a012c0050122 0x37fc1218c69005e 0x52c3f080250952 0x51c402825b0016))))) (q (q (q (q (w 0x20ac0488045003e 0x23c0268011008a 0x4402280088023 0x622004c245047a) (w 0x46001803d03be 0x7e0028043027a 0x2602380091171 0x16c00fc613003d)) (q (w 0x260228008804b 0x1ac65c82c50021 0x242eb804d00fe 0x13ec04884ab00b2) (w 0x20ac0a38805000a 0x3c01989068023 0x24048804d1286 0x11c45c8011047a))) (q (q (w 0x20ac04b800f808a 0x1b46fc40119172 0x175c45c8023003a 0x24048800f0892) (w 0x7c009402b800a 0xa6c1548805094a 0x22e40158415070a 0x854048800b09e2)) (q (w 0x7e0228009009a 0x1eec37280371a1d 0xa9c2db85b5018e 0x600080108057) (w 0xe1404a82950055 0x161c39f80010596 0x7f406984110c3a 0x7c02682150016)))) (q (q (q (w 0x608f800f0012 0x260028163064d 0x212a000c0470001 0x212a005c0130042) (w 0x1ec03a802903fe 0x46006803e801f 0x4e02680050049 0x7e000804512c1)) (q (w 0x7c0fe807b0021 0x37e2008c08f0122 0x7400f8045001e 0x22e2007c1fd0122) (w 0x13ec03c80050046 0x60008960803b 0x241c48c81031bf1 0x3ac005401f8122))) (q (q (w 0x1f843a88e010072 0xbe414d872d0a76 0x161c25281c10026 0x1341a6806100f6) (w 0x7c0038df9000a 0x2440078011003a 0x1e0228047120e 0x37c400a400b8852)) (q (w 0x32c19c8d07042e 0x92472c82671286 0x381c47984df0c66 0x64479400f8002) (w 0x2419a802c8023 0x2632004c00b0a0a 0x2342548c4d016a 0x4340048e4909b6))))))) (q (q (q (q (w 0x1f842018081022a 0x201403f89430296 0x44479882b028e 0x35c724850a8013) (w 0x3c02380088023 0x962004ce070002 0x381c34284df164e 0x5cc3f0400f8002)) (q (w 0x381c007880502a2 0xb3c02f400f8002 0x15c0018943005a 0xc7c12a803b00a2) (w 0x1fc00d803903ca 0x1402684df0c66 0xd340a587e10016 0x3c70380091056))) (q (q (w 0x1f82001cdf90002 0x15fc006814b0022 0x381c00086851286 0x36040c5400b9056) (w 0x1e34153870b0afa 0x8545c486b30f2e 0x3e003804d0b0e 0x22c03b82930061)) (q (w 0x4f45fc813703ce 0xa6c153829f0112 0x1c7a008c07f129a 0x134003821501f6) (w 0x445fc8e488027 0xf641ba80130536 0xb2407b8017001e 0xe6c241848d08fe)))) (q (q (q (w 0x24dc46f89430822 0x134003807f129a 0x1cb43f0882b000a 0x24dc18080270b0e) (w 0x1402680071232 0x381c45c800b12b2 0x11c00480030002 0x17dc62186728017)) (q (w 0x15fc2e08685001a 0x16144a189590e2e 0x25bc1cd86ab0c36 0x2014154848f157a) (w 0x246401384110016 0x24dc00483010006 0x140038e070002 0x8a))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h51 h52 h58 h59 h64 h76 h79 h92 h108 h122 h123 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2752866 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3955,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1171 85),Z2054,(R u57 Z2926 57)⟩,⟨⟨(R u76 Z185 76),Z4032,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u92 (R u76 Z1434 76) 92),Z2330,Z3295⟩,⟨⟨(R u76 Z542 76),Z4118,(R u76 Z542 76),(R u76 Z542 76)⟩,Z1726,Z2475,Z3572⟩,⟨Z927,(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101),Z3817⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3973 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1227,(R u121 Z2102 121),(R u57 Z3112 57)⟩,⟨⟨(R Z401 u80 80),Z4049,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u32 Z1511 32),Z2366,Z3323⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4134 u51 51),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,Z1760,(R (R Z2563 u52 52) u58 58),Z3632⟩,⟨Z989,(R u101 Z1938 101),Z2794,Z3861⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1288,(R (R Z2166 u108 108) u122 122),Z3187⟩,⟨⟨Z465,Z4080,Z465,Z465⟩,(R u32 Z1554 32),Z2387,Z3424⟩,⟨⟨(R u16 Z730 16),(R Z4150 u51 51),(R u16 Z730 16),(R u16 Z730 16)⟩,Z1809,(R Z2642 u123 123),Z3680⟩,⟨(R u85 Z1065 85),(R u101 Z1986 101),Z2837,Z3885⟩⟩,⟨⟨⟨Z151,Z4015,Z151,Z151⟩,Z1358,(R (R Z2221 u108 108) u123 123),(R Z3237 u59 59)⟩,⟨⟨(R u76 Z501 76),(R Z4098 u60 60),(R u76 Z501 76),(R u76 Z501 76)⟩,(R (R Z1600 u79 79) u96 96),Z2416,Z3509⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4166 u60 60),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,Z1845,Z2687,Z3752⟩,⟨(R u85 Z1109 85),Z2025,(R (R Z2884 u52 52) u64 64),(R Z3915 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3960,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1189,Z2058,(R u121 Z2939 121)⟩,⟨⟨Z286,Z4037,Z286,Z286⟩,(R u21 Z1456 21),Z2341,Z3302⟩,⟨⟨Z554,Z4122,Z554,Z554⟩,Z1735,(R Z2485 u80 80),Z3578⟩,⟨Z932,(R u37 Z1906 37),Z2765,Z3825⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3977 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1234 u96 96),Z2117,(R u121 Z3132 121)⟩,⟨⟨(R Z405 u80 80),Z4054,(R Z405 u80 80),(R Z405 u80 80)⟩,(R u32 Z1516 32),Z2370,Z3328⟩,⟨⟨(R u16 Z672 16),(R Z4138 u60 60),(R u16 Z672 16),(R u16 Z672 16)⟩,Z1765,Z2579,Z3652⟩,⟨(R (R Z1011 u28 28) u52 52),Z1957,Z2798,Z3873⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1310 u28 28) u58 58),Z2170,Z3199⟩,⟨⟨Z479,Z4084,Z479,Z479⟩,(R u32 Z1559 32),Z2392,Z3469⟩,⟨⟨(R u16 Z781 16),Z4154,(R u16 Z781 16),(R u16 Z781 16)⟩,Z1814,Z2674,Z3712⟩,⟨Z1076,(R u101 Z1996 101),Z2841,Z3899⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4020,(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1366 u28 28) u59 59),(R u37 Z2281 37),Z3245⟩,⟨⟨Z510,Z4102,Z510,Z510⟩,(R u37 (R u1 Z1666 1) 37),(R Z2431 u79 79),Z3515⟩,⟨(R u85 (R u65 Z875 65) 85),Z1857,Z2692,Z3759⟩,⟨(R u21 Z1130 21),Z2030,Z2893,Z3942⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3964 u79 79),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u32 Z1197 32),(R u57 Z2067 57),(R u121 Z2943 121)⟩,⟨⟨Z293,Z4041,Z293,Z293⟩,(R u85 Z1484 85),Z2351,(R Z3314 u96 96)⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(R Z4126 u51 51),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,Z1752,(R Z2511 u51 51),Z3596⟩,⟨Z944,(R u37 Z1911 37),Z2770,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3981,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u57 Z1245 57),(R (R Z2140 u44 44) u58 58),(R u121 Z3144 121)⟩,⟨⟨(R u65 Z437 65),(R Z4058 u51 51),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1533,Z2374,Z3337⟩,⟨⟨Z715,Z4142,Z715,Z715⟩,(R Z1791 u51 51),(R Z2592 u122 122),Z3658⟩,⟨(R u92 Z1020 92),(R u37 Z1961 37),Z2804,Z3877⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4007,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1314 u28 28) u58 58),(R (R Z2194 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨(R u76 Z488 76),Z4088,(R u76 Z488 76),(R u76 Z488 76)⟩,(R u32 Z1563 32),Z2400,Z3475⟩,⟨⟨(R u32 (R u16 Z791 16) 32),Z4158,(R u32 (R u16 Z791 16) 32),(R u32 (R u16 Z791 16) 32)⟩,Z1822,Z2678,Z3718⟩,⟨(R u21 Z1083 21),(R u101 Z2000 101),Z2855,Z3904⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4024,(R u76 Z175 76),(R u76 Z175 76)⟩,(R u92 Z1373 92),(R u101 Z2311 101),(R Z3258 u123 123)⟩,⟨⟨Z528,Z4110,Z528,Z528⟩,(R u101 (R u65 Z1692 65) 101),Z2435,Z3525⟩,⟨Z898,(R Z1869 u108 108),Z2698,Z3774⟩,⟨(R u85 Z1156 85),Z2045,Z2906,Z3947⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3969 u79 79),Z35,Z35⟩,(R u32 Z1202 32),(R u57 Z2080 57),(R (R (R Z3099 u108 108) u122 122) u123 123)⟩,⟨⟨Z333,Z4045,Z333,Z333⟩,(R u85 Z1493 85),Z2359,Z3318⟩,⟨⟨(R Z640 u5 5),(R Z4130 u60 60),(R Z640 u5 5),(R Z640 u5 5)⟩,Z1756,Z2547,Z3616⟩,⟨Z981,(R u101 Z1934 101),Z2790,Z3833⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3985,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1271 121),Z2148,(R (R Z3179 u58 58) u64 64)⟩,⟨⟨(R u65 Z449 65),(R Z4062 u60 60),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1546,Z2380,Z3352⟩,⟨⟨(R Z721 u80 80),Z4146,(R Z721 u80 80),(R Z721 u80 80)⟩,Z1799,Z2630,Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),Z2816,Z3881⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4011 u60 60),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1339 u122 122),Z2214,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u76 Z496 76),Z4093,(R u76 Z496 76),(R u76 Z496 76)⟩,Z1571,Z2409,Z3500⟩,⟨⟨(R u16 (R Z799 u12 12) 16),(R Z4162 u60 60),(R u16 (R Z799 u12 12) 16),(R u16 (R Z799 u12 12) 16)⟩,(R Z1841 u52 52),Z2682,Z3724⟩,⟨(R u85 Z1105 85),Z2017,Z2863,Z3909⟩⟩,⟨⟨⟨Z180,Z4028,Z180,Z180⟩,(R u92 (R u76 Z1423 76) 92),(R u101 Z2320 101),(R Z3263 u123 123)⟩,⟨⟨Z532,Z4114,Z532,Z532⟩,Z1712,(R (R Z2456 u44 44) u64 64),Z3566⟩,⟨Z906,(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z3780⟩,⟨(R u85 Z1166 85),Z2050,Z2910,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3957,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1180,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R u76 Z187 76),Z4033,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u92 (R u76 Z1436 76) 92),Z2335,Z3296⟩,⟨⟨(R u76 Z546 76),Z4119,(R u76 Z546 76),(R u76 Z546 76)⟩,Z1727,(R Z2482 u108 108),Z3574⟩,⟨Z928,(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z3820⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3974 u51 51) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1229 u96 96),(R u121 Z2106 121),(R u57 Z3117 57)⟩,⟨⟨Z402,Z4051,Z402,Z402⟩,(R u32 Z1512 32),Z2367,Z3325⟩,⟨⟨(R Z669 u69 69),Z4135,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1761,(R (R Z2565 u52 52) u58 58),Z3645⟩,⟨Z990,(R u101 Z1939 101),Z2795,Z3866⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3996,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1293,(R (R Z2167 u108 108) u122 122),Z3192⟩,⟨⟨Z469,Z4081,Z469,Z469⟩,(R u32 Z1556 32),Z2388,Z3427⟩,⟨⟨(R u16 Z734 16),(R (R Z4151 u51 51) u60 60),(R u16 Z734 16),(R u16 Z734 16)⟩,Z1810,(R Z2644 u123 123),Z3707⟩,⟨(R u85 Z1066 85),(R u101 Z1987 101),Z2838,Z3886⟩⟩,⟨⟨⟨Z157,Z4016,Z157,Z157⟩,(R (R Z1363 u28 28) u59 59),(R Z2222 u123 123),Z3239⟩,⟨⟨Z502,Z4099,Z502,Z502⟩,(R u32 (R u16 Z1609 16) 32),Z2420,Z3510⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4167,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z1848,Z2689,Z3756⟩,⟨(R u85 Z1111 85),Z2027,(R (R Z2885 u52 52) u64 64),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3961 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u32 Z1191 32),Z2060,(R u121 Z2940 121)⟩,⟨⟨Z287,Z4038,Z287,Z287⟩,Z1470,Z2342,Z3304⟩,⟨⟨Z558,Z4123,Z558,Z558⟩,Z1749,(R (R Z2486 u80 80) u108 108),Z3579⟩,⟨Z933,(R u37 Z1907 37),Z2766,Z3826⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3978 u60 60) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1235,Z2124,(R u121 Z3137 121)⟩,⟨⟨(R u1 Z408 1),Z4055,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1518,Z2371,Z3331⟩,⟨⟨(R u16 Z675 16),Z4139,(R u16 Z675 16),(R u16 Z675 16)⟩,Z1770,(R Z2588 u122 122),Z3653⟩,⟨(R (R Z1013 u28 28) u52 52),Z1958,Z2799,Z3874⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4002,(R u65 Z115 65),(R u65 Z115 65)⟩,(R (R Z1311 u28 28) u58 58),Z2188,Z3204⟩,⟨⟨(R Z480 u12 12),Z4085,(R Z480 u12 12),(R Z480 u12 12)⟩,(R u32 Z1560 32),Z2394,Z3470⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4155,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,Z1817,Z2675,Z3713⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),Z2849,Z3900⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4021,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u92 Z1368 92),Z2299,Z3246⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,(R u37 (R u1 Z1672 1) 37),(R Z2432 u79 79),Z3519⟩,⟨Z883,(R Z1865 u108 108),Z2693,Z3762⟩,⟨(R u21 Z1142 21),Z2042,Z2897,Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3965 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1199 32),(R u57 Z2070 57),(R u121 Z2944 121)⟩,⟨⟨(R Z296 u69 69),Z4042,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1487 85),Z2353,(R Z3315 u96 96)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),Z4127,(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,Z1753,(R u121 Z2516 121),Z3613⟩,⟨(R Z959 u51 51),(R u37 Z1913 37),Z2776,Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u57 Z1248 57),(R (R Z2141 u44 44) u58 58),Z3155⟩,⟨⟨(R u65 Z440 65),Z4059,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1536,Z2375,Z3339⟩,⟨⟨(R Z718 u80 80),Z4143,(R Z718 u80 80),(R Z718 u80 80)⟩,Z1796,(R Z2593 u122 122),Z3660⟩,⟨(R u92 Z1029 92),(R u37 Z1969 37),Z2806,Z3878⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u92 Z1315 92),(R (R Z2195 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨(R u76 Z489 76),(R Z4089 u51 51),(R u76 Z489 76),(R u76 Z489 76)⟩,Z1565,Z2401,Z3488⟩,⟨⟨(R u16 Z792 16),Z4159,(R u16 Z792 16),(R u16 Z792 16)⟩,Z1825,Z2679,Z3719⟩,⟨(R u21 Z1085 21),Z2009,Z2856,Z3905⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4025,(R u76 Z176 76),(R u76 Z176 76)⟩,(R u92 Z1375 92),(R u101 Z2313 101),(R Z3259 u123 123)⟩,⟨⟨Z529,(R Z4111 u60 60),Z529,Z529⟩,(R u101 (R u65 Z1698 65) 101),(R u16 Z2439 16),Z3540⟩,⟨Z899,(R Z1870 u108 108),Z2699,Z3775⟩,⟨(R u85 Z1157 85),Z2046,Z2907,Z3948⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z3970 u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1218,(R u121 Z2093 121),Z3105⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4046,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,Z1500,Z2361,Z3319⟩,⟨⟨Z651,Z4131,Z651,Z651⟩,Z1757,Z2548,Z3617⟩,⟨Z982,(R u101 Z1935 101),Z2791,Z3835⟩⟩,⟨⟨⟨Z87,Z3986,Z87,Z87⟩,(R u121 Z1274 121),Z2152,(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u65 Z450 65),Z4063,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1547 u96 96),Z2382,Z3357⟩,⟨⟨Z722,Z4147,Z722,Z722⟩,Z1800,Z2636,Z3666⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),Z2826,Z3882⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4012 u60 60),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1341,(R (R Z2217 u108 108) u123 123),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u76 Z497 76),Z4095,(R u76 Z497 76),(R u76 Z497 76)⟩,Z1572,Z2411,Z3501⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4163,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,(R (R Z1842 u44 44) u52 52),Z2683,Z3739⟩,⟨(R u85 Z1106 85),Z2019,(R (R Z2880 u52 52) u64 64),Z3910⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4029,(R u76 Z181 76),(R u76 Z181 76)⟩,(R u92 Z1424 92),(R u101 Z2322 101),Z3291⟩,⟨⟨(R Z533 u12 12),Z4115,(R Z533 u12 12),(R Z533 u12 12)⟩,Z1723,Z2463,Z3568⟩,⟨Z908,(R u101 Z1891 101),(R u37 (R u21 Z2720 21) 37),Z3782⟩,⟨(R u85 Z1167 85),Z2051,(R u57 Z2923 57),Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3958 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1182,Z2056,(R u57 Z2928 57)⟩,⟨⟨Z190,Z4034,Z190,Z190⟩,(R u92 (R u76 Z1440 76) 92),Z2339,Z3298⟩,⟨⟨(R u76 Z547 76),Z4120,(R u76 Z547 76),(R u76 Z547 76)⟩,Z1729,(R (R Z2483 u80 80) u108 108),Z3575⟩,⟨Z929,(R u101 (R Z1904 u69 69) 101),Z2753,Z3821⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3975 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1230 u96 96),(R u121 Z2109 121),(R u57 Z3118 57)⟩,⟨⟨(R Z403 u80 80),Z4052,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u32 Z1513 32),Z2368,Z3326⟩,⟨⟨(R (R Z670 u69 69) u79 79),Z4136,(R (R Z670 u69 69) u79 79),(R (R Z670 u69 69) u79 79)⟩,Z1762,(R (R Z2567 u52 52) u58 58),Z3649⟩,⟨Z992,(R u101 Z1940 101),Z2796,Z3868⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1294,(R Z2168 u122 122),Z3194⟩,⟨⟨Z476,Z4082,Z476,Z476⟩,(R u32 Z1557 32),Z2389,Z3428⟩,⟨⟨(R u16 Z779 16),(R Z4152 u51 51),(R u16 Z779 16),(R u16 Z779 16)⟩,Z1811,(R Z2645 u123 123),Z3708⟩,⟨(R u85 Z1068 85),(R u101 Z1988 101),Z2839,Z3896⟩⟩,⟨⟨⟨Z160,Z4017,Z160,Z160⟩,(R (R Z1364 u28 28) u59 59),Z2276,Z3240⟩,⟨⟨Z503,Z4100,Z503,Z503⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2425,Z3512⟩,⟨(R u85 (R u65 Z868 65) 85),Z1851,Z2690,Z3757⟩,⟨(R u85 Z1112 85),Z2028,Z2886,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3962 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u32 Z1193 32),Z2061,(R u121 Z2941 121)⟩,⟨⟨Z288,Z4039,Z288,Z288⟩,(R u85 Z1475 85),Z2346,Z3307⟩,⟨⟨(R Z564 u79 79),Z4124,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1750,(R (R Z2487 u80 80) u108 108),Z3589⟩,⟨Z936,(R u37 Z1908 37),Z2767,Z3827⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3979 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u57 Z1239 57),Z2135,(R u121 Z3138 121)⟩,⟨⟨(R u1 Z417 1),Z4056,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1519,Z2372,Z3333⟩,⟨⟨Z678,Z4140,Z678,Z678⟩,Z1774,(R Z2589 u122 122),Z3654⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1959 37),Z2802,Z3875⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4003 u51 51),(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1312 u28 28) u58 58),(R (R Z2191 u44 44) u59 59),(R Z3205 u122 122)⟩,⟨⟨(R Z481 u12 12),Z4086,(R Z481 u12 12),(R Z481 u12 12)⟩,(R u32 Z1561 32),Z2395,Z3471⟩,⟨⟨(R u16 Z786 16),(R Z4156 u60 60),(R u16 Z786 16),(R u16 Z786 16)⟩,Z1818,Z2676,Z3715⟩,⟨(R u21 Z1080 21),(R u101 Z1998 101),Z2850,Z3901⟩⟩,⟨⟨⟨Z173,Z4022,Z173,Z173⟩,(R u92 Z1370 92),(R u101 Z2304 101),Z3253⟩,⟨⟨Z524,Z4106,Z524,Z524⟩,(R u37 (R u1 Z1677 1) 37),(R Z2433 u79 79),Z3521⟩,⟨Z894,(R Z1866 u108 108),Z2696,Z3763⟩,⟨(R u21 Z1144 21),Z2043,Z2899,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3967 u79 79),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u32 Z1200 32),(R u57 Z2074 57),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨(R Z298 u69 69),(R Z4043 u51 51),(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1488 85),Z2356,(R Z3316 u96 96)⟩,⟨⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z4128,(R (R (R u76 Z613 76) u80 80) u108 108),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,Z1754,Z2537,Z3614⟩,⟨(R Z962 u51 51),(R u101 Z1932 101),Z2777,Z3831⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3983,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 Z1251 57),(R Z2142 u58 58),Z3158⟩,⟨⟨(R u65 Z443 65),Z4060,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1543,Z2376,Z3341⟩,⟨⟨(R Z719 u80 80),Z4144,(R Z719 u80 80),(R Z719 u80 80)⟩,Z1797,Z2621,Z3661⟩,⟨(R u92 Z1033 92),(R u37 Z1970 37),Z2814,Z3879⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4009,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1316 92),(R Z2196 u59 59),(R Z3210 u122 122)⟩,⟨⟨Z492,(R Z4090 u51 51),Z492,Z492⟩,Z1566,Z2402,Z3491⟩,⟨⟨(R u32 (R u16 Z793 16) 32),Z4160,(R u32 (R u16 Z793 16) 32),(R u32 (R u16 Z793 16) 32)⟩,Z1831,Z2680,Z3721⟩,⟨(R u85 Z1103 85),Z2011,Z2858,Z3907⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4026,(R u76 Z178 76),(R u76 Z178 76)⟩,Z1384,(R u101 Z2316 101),(R Z3260 u123 123)⟩,⟨⟨Z530,Z4112,Z530,Z530⟩,(R u101 (R u65 Z1703 65) 101),(R u16 Z2444 16),Z3563⟩,⟨Z901,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z3776⟩,⟨(R u85 Z1158 85),Z2048,Z2908,Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z3971 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1220,(R u121 Z2096 121),(R u57 Z3106 57)⟩,⟨⟨(R u16 Z358 16),(R Z4047 u60 60),(R u16 Z358 16),(R u16 Z358 16)⟩,(R u32 Z1501 32),Z2362,Z3321⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1758,Z2551,Z3619⟩,⟨Z983,(R u101 Z1936 101),Z2792,Z3841⟩⟩,⟨⟨⟨Z88,Z3991,Z88,Z88⟩,(R u121 Z1277 121),Z2161,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z455,Z4064,Z455,Z455⟩,(R Z1548 u96 96),Z2383,Z3385⟩,⟨⟨(R Z723 u80 80),(R Z4148 u51 51),(R Z723 u80 80),(R Z723 u80 80)⟩,Z1801,Z2639,Z3668⟩,⟨(R u85 Z1061 85),Z1983,(R Z2829 u51 51),Z3883⟩⟩,⟨⟨⟨Z139,Z4013,Z139,Z139⟩,Z1352,(R (R Z2219 u108 108) u123 123),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u76 Z498 76),Z4096,(R u76 Z498 76),(R u76 Z498 76)⟩,Z1592,Z2413,Z3505⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4164,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R (R Z1843 u44 44) u52 52),Z2684,Z3742⟩,⟨(R u85 Z1107 85),Z2022,(R (R Z2881 u52 52) u64 64),(R Z3911 u51 51)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4030,(R u76 Z182 76),(R u76 Z182 76)⟩,(R u92 (R u76 Z1428 76) 92),Z2325,Z3292⟩,⟨⟨(R Z534 u12 12),Z4116,(R Z534 u12 12),(R Z534 u12 12)⟩,Z1724,Z2464,Z3569⟩,⟨Z922,(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3783⟩,⟨(R u85 Z1168 85),Z2052,(R u57 Z2924 57),Z3953⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3959,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u32 Z1187 32),Z2057,(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z284,Z4036,Z284,Z284⟩,(R (R u92 Z1442 92) u96 96),Z2340,Z3301⟩,⟨⟨(R u76 Z548 76),(R Z4121 u60 60),(R u76 Z548 76),(R u76 Z548 76)⟩,Z1732,(R (R Z2484 u80 80) u108 108),Z3577⟩,⟨Z930,Z1905,Z2764,Z3823⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3976 u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1233 u96 96),Z2112,Z3129⟩,⟨⟨(R Z404 u80 80),Z4053,(R Z404 u80 80),(R Z404 u80 80)⟩,(R u32 Z1515 32),Z2369,Z3327⟩,⟨⟨Z671,Z4137,Z671,Z671⟩,Z1763,Z2568,Z3651⟩,⟨(R Z1010 u28 28),(R u101 Z1941 101),Z2797,Z3871⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1305,(R (R Z2169 u108 108) u122 122),Z3198⟩,⟨⟨Z478,Z4083,Z478,Z478⟩,(R u32 Z1558 32),Z2390,Z3449⟩,⟨⟨(R u32 (R u16 Z780 16) 32),(R Z4153 u51 51),(R u32 (R u16 Z780 16) 32),(R u32 (R u16 Z780 16) 32)⟩,Z1813,(R Z2646 u123 123),Z3710⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1995 101),Z2840,(R Z3897 u79 79)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4018,(R Z162 u12 12),(R Z162 u12 12)⟩,(R (R Z1365 u28 28) u59 59),(R u37 Z2278 37),Z3241⟩,⟨⟨Z504,Z4101,Z504,Z504⟩,Z1659,(R Z2430 u79 79),Z3514⟩,⟨(R u85 (R u65 Z873 65) 85),Z1854,Z2691,Z3758⟩,⟨Z1129,Z2029,Z2887,(R Z3940 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3963 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1195,Z2064,(R u121 Z2942 121)⟩,⟨⟨Z291,Z4040,Z291,Z291⟩,(R u85 Z1481 85),Z2348,(R Z3312 u96 96)⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z4125,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,Z1751,Z2488,Z3591⟩,⟨Z941,(R u37 Z1910 37),Z2768,Z3828⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u57 Z1242 57),(R (R Z2138 u44 44) u58 58),(R u121 Z3143 121)⟩,⟨⟨(R u65 Z434 65),Z4057,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1532,Z2373,Z3335⟩,⟨⟨(R u16 Z684 16),(R Z4141 u51 51),(R u16 Z684 16),(R u16 Z684 16)⟩,(R Z1788 u51 51),(R Z2591 u122 122),Z3656⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1960 37),Z2803,Z3876⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4004 u51 51),(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1313 u58 58),(R (R Z2193 u44 44) u59 59),(R Z3206 u122 122)⟩,⟨⟨(R u76 Z486 76),Z4087,(R u76 Z486 76),(R u76 Z486 76)⟩,(R u32 Z1562 32),Z2399,Z3473⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R Z4157 u60 60),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,Z1819,Z2677,Z3716⟩,⟨(R u21 Z1081 21),(R u101 Z1999 101),Z2851,Z3902⟩⟩,⟨⟨⟨Z174,Z4023,Z174,Z174⟩,(R u92 Z1372 92),(R u101 Z2310 101),Z3257⟩,⟨⟨Z525,(R Z4107 u51 51),Z525,Z525⟩,(R u37 (R u1 Z1678 1) 37),(R Z2434 u79 79),Z3524⟩,⟨Z897,(R Z1868 u108 108),Z2697,Z3773⟩,⟨Z1154,Z2044,Z2903,Z3945⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3968 u79 79),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1201,(R u57 Z2076 57),(R u92 Z3096 92)⟩,⟨⟨(R Z322 u5 5),Z4044,(R Z322 u5 5),(R Z322 u5 5)⟩,(R u85 Z1490 85),Z2358,Z3317⟩,⟨⟨Z618,Z4129,Z618,Z618⟩,Z1755,Z2541,Z3615⟩,⟨Z980,(R u101 Z1933 101),Z2778,Z3832⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3984,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u121 Z1268 121),(R (R Z2143 u44 44) u58 58),Z3167⟩,⟨⟨(R u65 Z446 65),Z4061,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1545,Z2379,Z3351⟩,⟨⟨(R Z720 u80 80),(R Z4145 u60 60),(R Z720 u80 80),(R Z720 u80 80)⟩,Z1798,Z2626,Z3663⟩,⟨(R u21 Z1044 21),(R u37 Z1971 37),Z2815,Z3880⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1325 92),Z2207,Z3211⟩,⟨⟨Z495,Z4092,Z495,Z495⟩,Z1569,Z2406,Z3495⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4161,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,(R (R Z1839 u44 44) u52 52),Z2681,Z3722⟩,⟨(R u85 Z1104 85),Z2016,Z2859,Z3908⟩⟩,⟨⟨⟨Z179,(R Z4027 u51 51),Z179,Z179⟩,(R Z1393 u123 123),(R u101 Z2317 101),(R Z3262 u123 123)⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,(R u101 (R u65 Z1704 65) 101),(R u16 Z2450 16),Z3564⟩,⟨Z903,(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z3778⟩,⟨(R u85 Z1159 85),Z2049,Z2909,Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z3972 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1224,(R u121 Z2100 121),(R u57 Z3111 57)⟩,⟨⟨(R Z400 u80 80),Z4048,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u32 Z1504 32),Z2365,Z3322⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4133,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,Z1759,(R (R Z2562 u52 52) u58 58),Z3620⟩,⟨Z985,(R u101 Z1937 101),Z2793,Z3854⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3992,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1282,(R (R Z2164 u108 108) u122 122),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z459,Z4079,Z459,Z459⟩,Z1553,Z2385,Z3412⟩,⟨⟨(R u16 Z727 16),(R Z4149 u51 51),(R u16 Z727 16),(R u16 Z727 16)⟩,Z1808,(R Z2641 u123 123),Z3670⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R Z2832 u51 51),Z3884⟩⟩,⟨⟨⟨Z141,Z4014,Z141,Z141⟩,Z1355,(R (R Z2220 u108 108) u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u76 Z500 76),(R Z4097 u60 60),(R u76 Z500 76),(R u76 Z500 76)⟩,Z1597,Z2414,Z3508⟩,⟨⟨(R u21 (R u1 Z847 1) 21),(R Z4165 u60 60),(R u21 (R u1 Z847 1) 21),(R u21 (R u1 Z847 1) 21)⟩,(R (R Z1844 u44 44) u52 52),Z2685,Z3746⟩,⟨(R u85 Z1108 85),Z2023,(R Z2882 u52 52),Z3914⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4031 u60 60),(R u76 Z184 76),(R u76 Z184 76)⟩,(R u92 (R u76 Z1430 76) 92),Z2329,Z3293⟩,⟨⟨(R u76 Z541 76),(R Z4117 u51 51),(R u76 Z541 76),(R u76 Z541 76)⟩,Z1725,Z2469,Z3570⟩,⟨Z924,(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3816⟩,⟨(R u85 Z1170 85),Z2053,(R u57 Z2925 57),(R Z3954 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
