import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1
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
private def s2721077 : Store4 := (node (node (node (node (node (lf 57349) (lf 139101174472891) (lf 8302034753247350751392) (lf 3277149)) (node (lf 46732801122309) (lf 14295867589) (lf 69826438291503) (lf 1925155)) (node (lf 1026915284316102788) (lf 7449731087) (lf 2023655) (lf 123159530176596)) (node (lf 1450033) (lf 1794139) (lf 3162371) (lf 1450033))) (node (node (lf 10000343173) (lf 69823350956079) (lf 486445941139456068) (lf 3285391)) (node (lf 14698373275) (lf 13356277897) (lf 16040730801) (lf 16912810108)) (node (lf 92919873962120) (lf 1712335) (lf 16980598971) (lf 125359358771296)) (node (lf 11879653521) (lf 68725987057741) (lf 3227925) (lf 11879653521))) (node (node (lf 1188959098322862084) (lf 17114325167) (lf 127008828350631) (lf 126453501706256)) (node (lf 53328528744465) (lf 1695949) (lf 67076786634802) (lf 13087801408)) (node (lf 128655344124076) (lf 5839167571) (lf 9445872510601273245884) (lf 138553901154406)) (node (lf 103915996881045) (lf 139103053717709) (lf 3309867) (lf 103915996881045))) (node (node (lf 2951695233922430500872) (lf 1153027620231053472) (lf 1925347) (lf 876568)) (node (lf 1351717) (lf 14027432133) (lf 9224480056518695862450) (lf 15033983072)) (node (lf 1433647) (lf 9003002018649834406084) (lf 141304359002337) (lf 1433647)) (node (lf 12685107355) (lf 15101321435) (lf 3293509) (lf 12685107355)))) (node (node (node (lf 548871) (lf 106115557138605) (lf 9445746396616225063072) (lf 3244383)) (node (lf 12147925125) (lf 14295801989) (lf 17114718439) (lf 12080971828)) (node (lf 11745435815) (lf 14966972615) (lf 140754200477940) (lf 15772319828)) (node (lf 106114751783081) (lf 6376087635) (lf 3252619) (lf 106114751783081))) (node (node (lf 11074117765) (lf 12953575611) (lf 1099008066820260036) (lf 3187075)) (node (lf 846764701211852940) (lf 14564237449) (lf 140753462198480) (lf 13087703092)) (node (lf 483373) (lf 14027448465) (lf 68727732019293) (lf 136354475212896)) (node (lf 3557187603) (lf 12839492372788973043788) (lf 3326241) (lf 3557187603))) (node (node (lf 11342520453) (lf 35738356260913) (lf 1108012517094375590) (lf 139647641436176)) (node (lf 1319057) (lf 1794255) (lf 2007251) (lf 125357211287616)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 69827176546366) (lf 16912449643)) (node (lf 1098977826827436180) (lf 1826911) (lf 3277107) (lf 1098977826827436180))) (node (node (lf 7674638256168252850316) (lf 581699) (lf 68726792429613) (lf 17046683672)) (node (lf 10773132750418740527108) (lf 13758931085) (lf 16712114357) (lf 15436636262)) (node (lf 4228243495) (lf 9003002017000365523092) (lf 17249067233) (lf 4228243495)) (node (lf 1548349) (lf 17114587355) (lf 3342663) (lf 1548349)))) (node (node (node (lf 1089541) (lf 139101174472877) (lf 15504023779) (lf 3162467)) (node (lf 2147688468) (lf 1630279) (lf 17114718383) (lf 14228455508)) (node (lf 126455515512999) (lf 16040714383) (lf 2056315) (lf 15033172054)) (node (lf 12953460911) (lf 14967070931) (lf 3350935) (lf 12953460911))) (node (node (lf 13221798021) (lf 17114341567) (lf 9003074083391570215076) (lf 11275468816)) (node (lf 990895282853150860) (lf 118760544960648) (lf 140753461969072) (lf 125356405981236)) (node (lf 483363) (lf 15101206733) (lf 68727664771132) (lf 15301697636)) (node (lf 12550840499) (lf 14832853205) (lf 3309861) (lf 12550840499))) (node (node (lf 11611021453) (lf 35738289143840) (lf 197919140266084) (lf 12885426200)) (node (lf 15100813457) (lf 1053962173398220994) (lf 2023635) (lf 136352327729216)) (node (lf 11879686309) (lf 51132995510293) (lf 9445881521099734106334) (lf 138555109113976)) (node (lf 135252682358950) (lf 69825498701911) (lf 3162431) (lf 135252682358950))) (node (node (lf 369322658980069395) (lf 1630403) (lf 15906676909) (lf 548899)) (node (lf 125905692598437) (lf 1695823) (lf 16443547861) (lf 1925315)) (node (lf 7449468943) (lf 6308946002) (lf 141304224751841) (lf 7449468943)) (node (lf 35738221977645) (lf 53332690051105) (lf 3260747) (lf 35738221977645)))) (node (node (node (lf 2483200005) (lf 16980091061) (lf 59930162520101) (lf 3244397)) (node (lf 155035032051730) (lf 12027736546106338197510) (lf 140203773255855) (lf 15436415078)) (node (lf 97318121808009) (lf 53331750395921) (lf 8523833435) (lf 1925206)) (node (lf 106114751766673) (lf 68725987057755) (lf 3326217) (lf 106114751766673))) (node (node (lf 4764852231) (lf 1564859) (lf 495453140528414790) (lf 116557896908816)) (node (lf 1564827) (lf 745549) (lf 1007667) (lf 136351522422836)) (node (lf 1925293) (lf 15101206673) (lf 9445872513900345131196) (lf 139653278580836)) (node (lf 32988906012708) (lf 15101305045) (lf 3162411) (lf 32988906012708))) (node (node (lf 1216014783430647814) (lf 869299194305052832) (lf 876643) (lf 704536)) (node (lf 303139) (lf 7315529805) (lf 2056371) (lf 14228676692)) (node (lf 11611185293) (lf 50583239688212) (lf 9445881518900173848766) (lf 11611185293)) (node (lf 4094124059) (lf 12913153249393756520526) (lf 3326271) (lf 4094124059))) (node (node (lf 46732801122323) (lf 55531042086981) (lf 139104127590573) (lf 15033172003)) (node (lf 99517413499013) (lf 6375989319) (lf 16712130791) (lf 16913031292)) (node (lf 16040468655) (lf 136904298930389) (lf 17249018081) (lf 16040468655)) (node (lf 11658630518499585720364) (lf 53332622835744) (lf 3211601) (lf 11658630518499585720364))))) (node (node (node (node (lf 155653) (lf 12685107381) (lf 9445746397716005191840) (lf 3293533)) (node (lf 10182836929063844724740) (lf 15369609413) (lf 13503584176538450182222) (lf 16643981347)) (node (lf 1026919682631049348) (lf 4058707078566841466894) (lf 2039929) (lf 125358553464916)) (node (lf 35737416622097) (lf 6376104027) (lf 3187075) (lf 35737416622097))) (node (node (lf 11074084997) (lf 1432179870104240174) (lf 486445941139456036) (lf 3309935)) (node (lf 14832328845) (lf 14564335815) (lf 17248919761) (lf 17047027838)) (node (lf 96768366002312) (lf 14027448465) (lf 17114816731) (lf 126458870415456)) (node (lf 12953460881) (lf 68725718556749) (lf 3277077) (lf 12953460881))) (node (node (lf 1188963496369373188) (lf 2089151) (lf 131407143297191) (lf 15771762704)) (node (lf 53330676293657) (lf 1679555) (lf 2023669) (lf 116561118134336)) (node (lf 1417261) (lf 6107603027) (lf 2089087) (lf 139653412798566)) (node (lf 846776247694688404) (lf 14832804045) (lf 3326251) (lf 846776247694688404))) (node (node (lf 2951695242168969052172) (lf 1153027620096835744) (lf 2056427) (lf 1925144)) (node (lf 29140078338053) (lf 14832771277) (lf 16980582645) (lf 15301640259)) (node (lf 3288719399) (lf 8117540287063797563540) (lf 141304359002305) (lf 3288719399)) (node (lf 16845873339) (lf 140202833862863) (lf 3342661) (lf 16845873339)))) (node (node (node (lf 9518817198302440767492) (lf 12953559221) (lf 1859683) (lf 3277151)) (node (lf 14295408773) (lf 15369543813) (lf 16040911055) (lf 12886278208)) (node (lf 127005338443943) (lf 16040714439) (lf 136905708437720) (lf 136353669906516)) (node (lf 97318524493969) (lf 8255168603) (lf 3260675) (lf 97318524493969))) (node (node (lf 13221601413) (lf 140200686117051) (lf 1099008066820260004) (lf 3219847)) (node (lf 990879889287708812) (lf 14564335753) (lf 140753462198448) (lf 116560312827956)) (node (lf 385059) (lf 15101206733) (lf 68726792364093) (lf 138553498501216)) (node (lf 3959840787) (lf 123709890978005) (lf 3178789) (lf 3959840787))) (node (node (lf 11342585993) (lf 35738356260897) (lf 1108016365720617126) (lf 286744)) (node (lf 1581217) (lf 1925327) (lf 2007219) (lf 126456722931776)) (node (lf 4094009381) (lf 14698586323) (lf 69827176415294) (lf 16913358972)) (node (lf 9002857884217955877012) (lf 53332690034775) (lf 3309875) (lf 9002857884217955877012))) (node (node (lf 7674638256168252850312) (lf 680003) (lf 13429720636300764741676) (lf 1376291)) (node (lf 10773348923200854310916) (lf 15906611405) (lf 16980549861) (lf 876611)) (node (lf 7449468967) (lf 9003002018649834291348) (lf 17249067201) (lf 7449468967)) (node (lf 35738222026805) (lf 17114587343) (lf 3162443) (lf 35738222026805)))) (node (node (node (lf 1409359877) (lf 16980123837) (lf 1053968771944571074) (lf 3228003)) (node (lf 1677885448) (lf 56630687948871) (lf 16040714415) (lf 1376342)) (node (lf 97318121824421) (lf 8781650092566125265038) (lf 8523849851) (lf 15301640278)) (node (lf 11879702673) (lf 9224371956933029675162) (lf 3178761) (lf 11879702673))) (node (node (lf 7231862348606289805445) (lf 12953575599) (lf 1099008066820014244) (lf 98965710602256)) (node (lf 1319067) (lf 118761216065672) (lf 140753327751344) (lf 126455917625396)) (node (lf 10994736881380318609442) (lf 123709085556881) (lf 68726725247036) (lf 15772450916)) (node (lf 1532083) (lf 16980353243) (lf 3211559) (lf 1532083))) (node (node (lf 13758505101) (lf 292768064666468384) (lf 1925227) (lf 548888)) (node (lf 15101075617) (lf 1679437) (lf 2023603) (lf 138551351017536)) (node (lf 12685025453) (lf 50583239802948) (lf 9445881521099734106302) (lf 139654620758136)) (node (lf 1531963) (lf 69825498701903) (lf 3211583) (lf 1531963))) (node (node (lf 1220629) (lf 1728707) (lf 16980484301) (lf 1597475)) (node (lf 99517145063557) (lf 5436465223) (lf 16443547829) (lf 16643981379)) (node (lf 4058562945784431820814) (lf 5839142982) (lf 17249050849) (lf 4058562945784431820814)) (node (lf 68723839311925) (lf 53332689952801) (lf 3293515) (lf 68723839311925)))) (node (node (node (lf 4630683653) (lf 16980091053) (lf 59930430971973) (lf 3309933)) (node (lf 155037179789339) (lf 15503843527) (lf 9372022478413690945710) (lf 1376363)) (node (lf 792726454291169416) (lf 1513262256791076940) (lf 8523833403) (lf 16643981398)) (node (lf 12953460909) (lf 68725718605909) (lf 3326221) (lf 12953460909))) (node (node (lf 4765048839) (lf 17114325179) (lf 495453140528414758) (lf 9664380944)) (node (lf 999903581619568782) (lf 745551) (lf 811091) (lf 138550545711156)) (node (lf 1532079) (lf 1712273) (lf 9445872513900345000124) (lf 15435915366)) (node (lf 32988906012692) (lf 139103322218701) (lf 3195179) (lf 32988906012692))) (node (node (lf 11745239183) (lf 1153027620231151792) (lf 1007723) (lf 15033171992)) (node (lf 319523) (lf 6241755205) (lf 1859795) (lf 704579)) (node (lf 15906218149) (lf 121510599237843) (lf 9408965512754617893054) (lf 15906218149)) (node (lf 4228341811) (lf 12913288357932669026382) (lf 3350935) (lf 4228341811))) (node (node (lf 29138736029701) (lf 55531042021381) (lf 9298226494919463764140) (lf 15301640227)) (node (lf 125906229502117) (lf 7449731143) (lf 2040055) (lf 17046683715)) (node (lf 16040452263) (lf 16711885013) (lf 17249018049) (lf 16040452263)) (node (lf 11658900736126696767532) (lf 53332488618016) (lf 3293521) (lf 11658900736126696767532))))) (node (node (node (node (lf 286725) (lf 139100906021045) (lf 9445746397716005126304) (lf 3342685)) (node (lf 10182981044251920580612) (lf 13758931077) (lf 13503516619794991923246) (lf 16912449571)) (node (lf 1368103) (lf 14027448519) (lf 141303956283609) (lf 126458065109076)) (node (lf 35737416605713) (lf 6241869907) (lf 3195139) (lf 35737416605713))) (node (node (lf 13221568645) (lf 1432213954964701230) (lf 468429893160960036) (lf 3342703)) (node (lf 12684894357) (lf 14564253833) (lf 15906513073) (lf 105565196386356)) (node (lf 96768365985928) (lf 15101206735) (lf 17114816699) (lf 15033262176)) (node (lf 1466419) (lf 12839366271999406669900) (lf 3326229) (lf 1466419))) (node (node (lf 92918464454789) (lf 17114325167) (lf 1108016365720846534) (lf 136349106503696)) (node (lf 53330676293649) (lf 1794253) (lf 2056437) (lf 12885606464)) (node (lf 3288703013) (lf 6107619411) (lf 69826438225983) (lf 16643981419)) (node (lf 1098981675319574692) (lf 16980353237) (lf 3211569) (lf 1098981675319574692))) (node (node (lf 6493974569610265067656) (lf 1597507) (lf 1941613) (lf 16643981336)) (node (lf 55528894341157) (lf 15906513101) (lf 16712114405) (lf 15302418532)) (node (lf 4228259887) (lf 9003002018649834406036) (lf 17249067257) (lf 4228259887)) (node (lf 12819325083) (lf 15101321423) (lf 3227975) (lf 12819325083)))) (node (node (node (lf 1597573) (lf 139101174472885) (lf 6913040483) (lf 3318163)) (node (lf 14295670933) (lf 125908377182341) (lf 16040911023) (lf 1376323)) (node (lf 15503532199) (lf 13893165199) (lf 140754200477912) (lf 138552693194836)) (node (lf 11879702697) (lf 4501428942933745877018) (lf 3293443) (lf 11879702697))) (node (node (lf 11074183301) (lf 12953575599) (lf 1062975421309026468) (lf 9663873040)) (node (lf 990895282853200020) (lf 118761216065732) (lf 130857723101360) (lf 12080300084)) (node (lf 483375) (lf 1712333) (lf 68727664902236) (lf 139653010145376)) (node (lf 11289668610479358230546) (lf 139103322218715) (lf 3195173) (lf 11289668610479358230546))) (node (node (lf 1207006484530044932) (lf 35738221944865) (lf 9076870067985174806694) (lf 1376280)) (node (lf 1843361) (lf 1794243) (lf 2056439) (lf 12885778496)) (node (lf 7315234853) (lf 119860996235458) (lf 69826371108926) (lf 17046683755)) (node (lf 1098981675319459988) (lf 69825498701915) (lf 3326259) (lf 1098981675319459988))) (node (node (lf 7674638256168252833928) (lf 811075) (lf 16980484325) (lf 12080021539)) (node (lf 99517413531813) (lf 15906480269) (lf 16980549845) (lf 1925187)) (node (lf 4228243471) (lf 52232641470535) (lf 141304358772929) (lf 4228243471)) (node (lf 68723839311931) (lf 1843297) (lf 3195211) (lf 68723839311931)))) (node (node (node (lf 2483101701) (lf 12685058221) (lf 1876069) (lf 3178857)) (node (lf 2147688456) (lf 56630687883271) (lf 140203773452495) (lf 15033761888)) (node (lf 92919941079177) (lf 1712209) (lf 8389615707) (lf 15435874390)) (node (lf 106114751766697) (lf 1810525) (lf 3211529) (lf 106114751766697))) (node (node (lf 2617319431) (lf 140200686117039) (lf 1892455) (lf 105562780467216)) (node (lf 1826977) (lf 118761216049288) (lf 1007715) (lf 12080472116)) (node (lf 1433773) (lf 14027432081) (lf 139104127525053) (lf 136354743648356)) (node (lf 1482805) (lf 123709890928845) (lf 3227943) (lf 1482805))) (node (node (lf 13758472325) (lf 35738289045536) (lf 893035) (lf 1597464)) (node (lf 15100813457) (lf 5436448837) (lf 2056419) (lf 139650862661696)) (node (lf 15906250925) (lf 50583239802900) (lf 9445881521099733975230) (lf 139654889193596)) (node (lf 4228358203) (lf 69825364451415) (lf 3277119) (lf 4228358203))) (node (node (lf 29138736029715) (lf 1859779) (lf 16980484269) (lf 14227767331)) (node (lf 125906229469349) (lf 6376005711) (lf 16443416757) (lf 16644595832)) (node (lf 11879702695) (lf 6308945990) (lf 17249050817) (lf 11879702695)) (node (lf 68723839311917) (lf 53332622934096) (lf 3342667) (lf 68723839311917)))) (node (node (node (lf 4630814725) (lf 1564735) (lf 57731139018789) (lf 3211631)) (node (lf 1532059) (lf 126457663250626) (lf 17248936173) (lf 1925288)) (node (lf 96768366002340) (lf 1513254010252525584) (lf 17114833147) (lf 16912449622)) (node (lf 11879686289) (lf 53332555767885) (lf 3326223) (lf 11879686289))) (node (node (lf 1122313) (lf 17114325179) (lf 468430992672604198) (lf 123154966773776)) (node (lf 1318945) (lf 745539) (lf 811059) (lf 139650057355316)) (node (lf 1925295) (lf 15101206673) (lf 9445872513899808129212) (lf 15772467302)) (node (lf 29140413874196) (lf 15101305037) (lf 3244331) (lf 29140413874196))) (node (node (lf 13892722831) (lf 1153027620231151776) (lf 1941739) (lf 15301640216)) (node (lf 417827) (lf 7315497029) (lf 1859763) (lf 1597526)) (node (lf 15906349229) (lf 119311307530389) (lf 141304359002361) (lf 15906349229)) (node (lf 12819341499) (lf 12913288357382577635406) (lf 3178821) (lf 12819341499))) (node (node (lf 46730922074117) (lf 11953868503918561476612) (lf 1957999) (lf 15435874339)) (node (lf 125906229436549) (lf 5302181903) (lf 17114783975) (lf 17047249022)) (node (lf 16040583343) (lf 16711950553) (lf 17248821441) (lf 16040583343)) (node (lf 106115557187765) (lf 123710025113761) (lf 3277139) (lf 106115557187765))))) (node (node (node (node (lf 155655) (lf 16980091067) (lf 9445746397715736690848) (lf 3211615)) (node (lf 10182981059645083369476) (lf 15369674949) (lf 13503584176538449985582) (lf 17046683683)) (node (lf 1324083581831888902) (lf 14966989007) (lf 1153058410315284696) (lf 14227955796)) (node (lf 1369121227842879504) (lf 8255152219) (lf 3227907) (lf 1369121227842879504))) (node (node (lf 10000375941) (lf 12953575611) (lf 486444291670442020) (lf 3252619)) (node (lf 14832377997) (lf 14027366537) (lf 17248690353) (lf 12080144436)) (node (lf 368675) (lf 123709085573265) (lf 2072701) (lf 15772418144)) (node (lf 3959857203) (lf 12839492374438441861196) (lf 3195163) (lf 3959857203))) (node (node (lf 9731907717) (lf 1581121) (lf 1108016365720846502) (lf 138548129792016)) (node (lf 1297089471455625232) (lf 1695939) (lf 2007267) (lf 123158187999296)) (node (lf 4094042157) (lf 5839151123) (lf 69827176546398) (lf 16644923512)) (node (lf 1098981675319574676) (lf 16980353229) (lf 3227955) (lf 1098981675319574676))) (node (node (lf 7674566190327676371080) (lf 565315) (lf 68726792429645) (lf 16912449560)) (node (lf 55528894275589) (lf 15906480325) (lf 16712114389) (lf 15435874371)) (node (lf 7449485359) (lf 9002984002601856041108) (lf 141304358969569) (lf 7449485359)) (node (lf 9224227824150620029082) (lf 17114603743) (lf 3293511) (lf 9224227824150620029082)))) (node (node (node (lf 1589380) (lf 12953559213) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 117110136283269) (lf 8412670172895966150788) (lf 17114718415) (lf 1597608)) (node (lf 15503581351) (lf 16040845519) (lf 140754200461528) (lf 139652204838996)) (node (lf 106114751783057) (lf 14967087323) (lf 3326211) (lf 106114751783057))) (node (node (lf 13221666949) (lf 1581247) (lf 1099004218327990436) (lf 9663963152)) (node (lf 990895282853200012) (lf 114362498449544) (lf 1153052362329948336) (lf 123157382692916)) (node (lf 876591) (lf 14027432081) (lf 68727664902204) (lf 126459138850916)) (node (lf 1482931) (lf 15101305051) (lf 3227941) (lf 1482931))) (node (node (lf 9731940485) (lf 35738289143856) (lf 66527500755045) (lf 12080021528)) (node (lf 12953329809) (lf 1925339) (lf 2023651) (lf 15772155968)) (node (lf 7315365933) (lf 1744981) (lf 141304358887615) (lf 17047576702)) (node (lf 1564839) (lf 53332690001999) (lf 3178813) (lf 1564839))) (node (node (lf 3422724115) (lf 1614019) (lf 15906676941) (lf 12885426211)) (node (lf 95119098552453) (lf 8707854109071898083468) (lf 16980549813) (lf 1597547)) (node (lf 7449600047) (lf 51682885648454) (lf 17249050873) (lf 7449600047)) (node (lf 68723570860085) (lf 53332690051153) (lf 3244363) (lf 68723570860085)))) (node (node (node (lf 4630585349) (lf 139100905971885) (lf 59930162520133) (lf 3178861)) (node (lf 17593863929864) (lf 12027664488512300269574) (lf 140203773452463) (lf 15302197348)) (node (lf 97318121824393) (lf 53331750412305) (lf 8389615675) (lf 876630)) (node (lf 11879686313) (lf 53332555817045) (lf 3227913) (lf 11879686313))) (node (node (lf 4764803079) (lf 17114341567) (lf 61029942616135) (lf 13087408144)) (node (lf 1269903) (lf 647245) (lf 1007699) (lf 15772057652)) (node (lf 1532077) (lf 1843409) (lf 9445872513900345131228) (lf 138553766936676)) (node (lf 33538661720085) (lf 139103322218709) (lf 3309863) (lf 33538661720085))) (node (node (lf 918828891648401540) (lf 35738154827808) (lf 909419) (lf 14227767320)) (node (lf 15101075617) (lf 6241787981) (lf 2056403) (lf 14227767363)) (node (lf 12684992677) (lf 46734747664404) (lf 9445881521099197104318) (lf 12684992677)) (node (lf 4094124083) (lf 69825364418639) (lf 3309887) (lf 4094124083))) (node (node (lf 46730922074131) (lf 1613893) (lf 15906480301) (lf 704547)) (node (lf 125905424130181) (lf 7449747535) (lf 17114800375) (lf 16912449603)) (node (lf 12819243183) (lf 15101272277) (lf 141304224555201) (lf 12819243183)) (node (lf 68723570810925) (lf 53332622934048) (lf 3178833) (lf 68723570810925)))) (node (node (node (lf 9463472261) (lf 69823350956091) (lf 59930162274341) (lf 3244399)) (node (lf 1794203) (lf 14564253893) (lf 17248936113) (lf 16644374648)) (node (lf 792726454291169416) (lf 15101206735) (lf 16980599003) (lf 17046683734)) (node (lf 12953460905) (lf 68725987057749) (lf 3178773) (lf 12953460905))) (node (node (lf 13745036271623) (lf 1564847) (lf 495453140528185382) (lf 125353990062096)) (node (lf 35736342700049) (lf 12175328519692063703106) (lf 679987) (lf 12885450816)) (node (lf 1925307) (lf 1728595) (lf 9335178535360133824700) (lf 136354877866086)) (node (lf 32988905898004) (lf 16980386013) (lf 3260715) (lf 32988905898004))) (node (node (lf 13892968591) (lf 9445602264933595480224) (lf 1958123) (lf 15435874328)) (node (lf 811043) (lf 7315628109) (lf 1728691) (lf 15033172035)) (node (lf 15906218125) (lf 121510599237781) (lf 17249067261) (lf 15906218125)) (node (lf 12685107379) (lf 140202833862875) (lf 3227973) (lf 12685107379))) (node (node (lf 46732801155093) (lf 11953940561512599404548) (lf 69826438291535) (lf 876579)) (node (lf 810742502202318980) (lf 7449862223) (lf 2089207) (lf 14227783764)) (node (lf 8781505959783715618958) (lf 136354476007636) (lf 9482770506747171569856) (lf 8781505959783715618958)) (node (lf 12953559227) (lf 9445746397716005191888) (lf 3178845) (lf 12953559227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d5e14983cf06dd 0x7323acc3c50a7d 0x8540e1c1c30996 0x70a0e6c08901f2) (w 0x152a3adc08901e6 0xd041b8475d8a26 0x14b425b83528ebf 0x8ac11a81408ec3)) (q (w 0x8d625b854a8457 0x14f202bc2e900ad 0x6ea174c541098a 0xe841fb453d80fe) (w 0x10b426384328a83 0x10ce25f8370885b 0xd8e1b584c906c5 0x14da1b5c4d706c9))) (q (q (w 0xd523b1c4ed0a3a 0x130c0e347658682 0x1aec23686b08ecf 0x8a411981408ed3) (w 0x8ce20684388453 0x1dae35c837b0d55 0x1db6368837b0d85 0x1dbe332837b0cad)) (q (w 0x1dc628e85630a75 0x143628784c30a19 0x14ea287c62b0bd9 0xd041b747738a3a) (w 0x1dde27185068eeb 0x158428e82170a75 0x1dee25d836e8ef3 0x151a3bec5130a8d)))) (q (q (q (w 0x1e061b7877f896e 0xd5a3c1c28106c1 0x144c2a447858682 0x1e2628e85388f0f) (w 0x3b407a87330281 0x1e362b087728f17 0x169a3c7c44f0e41 0x3b40a045a78c56)) (q (w 0x1e4e0ca81408f23 0x98a3cac28106c5 0x13ec2854797833e 0x1e6e23682e88f33) (w 0x1c2a3cec15b0281 0x17ca3cfc4e309da 0x4cc15f85c10c1a 0x1e8e24881408f43))) (q (q (w 0x13a434447a588be 0xbf418087808f4f 0xc060cf825a85fb 0x170e09985910b85) (w 0x1e0610c84ef0a75 0xd923d4c5210281 0x71a3d5c3c509da 0x5440a047ad835e)) (q (w 0x1bd637a800e8f5f 0xf1c3d8c47305d1 0x1ed6280844a8f67 0x8640e347b7821a) (w 0x8ee11d81408f73 0x1eee0cf857504c5 0xd5a3dec5190a95 0x170409947bf897e))))) (q (q (q (q (w 0x1f061df87808b83 0x12a23e1c30b0935 0x67c13047c585ce 0x11d40cb84b28f8f) (w 0x1f2e11a83708f93 0x1ee60d784ef0f71 0x1e523e6c19f0245 0x43434947cf8786)) (q (w 0xc5401e82b48fa3 0x1f5608686908fa7 0x6ea3ebc287085d 0x143c30e47d9897e) (w 0x8843edc485057e 0x1f7e28e85508fbb 0x2c2de86270b0d 0x81410b81408fc3))) (q (q (w 0x1e463c881c88fc7 0x17ba3f2c10d0c99 0x6bc0e447e78c4e 0x1fae1e8836e8fd3) (w 0x5023f6c0c507f5 0x163a3f7c2070436 0x12ec210458f8b22 0x9dc214459186a6)) (q (w 0x2243dc47f186a6 0x1fd6289852c8fe7 0xfda3fbc5130a61 0x11dc16847f98186) (w 0x9c425884ab060a 0x12c40aa84a8860b 0x131412185528ff7 0x1ff622184f90a12)))) (q (q (q (w 0x139c3ffc37b0a0d 0x12a43fd847a9003 0x201629281409007 0x1c3a403c1f304ad) (w 0x83c114480986f6 0x32c405c26304c2 0x8a40ff825c901b 0x13a4284480f8282)) (q (w 0x16242c3800a9023 0x162627284288b0f 0xd52409c10d0d45 0x11ea40ac1bd097e) (w 0x205e25584b105ca 0x1dd240cc1e90a61 0x7cc298477587a2 0x20762e186249037))) (q (q (w 0x71240fc2dd0a59 0x42c0a04821835e 0x1f863f081329047 0x1fc412c4b90375) (w 0x1a24413c81b03e6 0x16f409948298d16 0xd5425b852c8b7b 0x20b625a84209057)) (q (w 0x5022f7c5ef057d 0x80c0a041fd83fa 0x20be3678203842a 0x118c26c81e30f21) (w 0xd4c25b85308f23 0x15942b787549063 0x20d604f83929067 0x71a41bc52307d2)))))) (q (q (q (q (q (w 0x55c0e34839805a 0x20f603f81bc9077 0x10aa41fc09d03cd 0x9dc1ab484188f2) (w 0x160c2c0800a9087 0x160e08686a08b03 0x3a422c22f04b1 0x211e41081c7005a)) (q (w 0x1d92424c1af0406 0x21361cf884b80fe 0x434349810d0f4e 0x211e0d788468f4f) (w 0xd32402c4631009 0x2014270855b0722 0x1cc3f48157039e 0xd3c0d7884706aa))) (q (q (w 0x9c4086810f0d12 0x1e9c220844309f2 0x21220e7c39f0682 0x73c3a786bd021e) (w 0xa443f587a704e2 0x37441e41cf8682 0x212c0e7444181b2 0x1f942c187d1073e)) (q (w 0x110e086868a839f 0xd043f5855d1025 0x6cc0f3455d8522 0x73c2ae87d08b07) (w 0x1e9e28e85528abb 0x138c3e8c4f90a11 0x20720e7c1cf0aba 0x152c0b78485043e)))) (q (q (q (w 0x73c3ea455d8a8e 0x1f561bd850a839f 0x156a3f2c28d085d 0x1ec04b481d8486) (w 0x6ec25c8530907b 0x21261468362908f 0x212e34983d10d45 0x1f52427c23d0ab5)) (q (w 0x73c428c4e709f2 0x214e04f80ac839f 0xf7415f850f0c0d 0x143e292884e87bb) (w 0x7f2427c4e90a15 0xdf434a41fd8412 0x215e086869490ab 0x215a3fec7fd1025))) (q (q (w 0x73c3fe88130ace 0x1f5627387d48ffb 0x14e426c81510389 0xb43b3481382aa) (w 0x215e26181af1042 0x74242cc05b00d5 0x20e4410485b8996 0x50242ec1af1073)) (q (w 0x155242fc1ff041e 0x103421d486187ce 0x6c408081c490c7 0x12043d04865826e) (w 0x644407486788fe 0x1022405c80b0336 0x21a61dd880f8656 0x974131819b0451))))) (q (q (q (q (w 0x21b61de840890d7 0x21be23e82910899 0x982438c4e50a15 0x664114487382ea) (w 0x5fa43ac25d04c6 0x43c0e8487780b6 0x21ee1df853a90f3 0x21f627f823103a1)) (q (w 0x21fe01080230385 0x14e2440c47d0889 0x5dc3d7488388da 0x131c26e81c88f5f) (w 0x221e19b84b0910b 0x7f22c7c58f0015 0x21cc0e848898322 0x8b40fe4873845a))) (q (q (w 0x8ea445c26304c2 0xcdc259423b8482 0x13cc07e81c8911b 0x22460bd81d0911f) (w 0x13fc28e82410aa6 0x225628088789127 0x1b241dc83b0391 0x103421e4897867a)) (q (w 0x6bc44987e29133 0x226e40285529127 0x98244ec3370565 0xd9244fc0d30452) (w 0xa0c21448a1876e 0x8040a048a388de 0xa4444042118422 0x22961be850c9103)))) (q (q (q (w 0x15642aa84911009 0xafc3f385de914f 0x222443547e784fe 0x66c13148899116) (w 0x1354218488b8412 0x8f42aa44318a6e 0x1562454c8050282 0x4022abc557099a)) (q (w 0x15a2acc02902b2 0x117c24d40578056 0xa76138829c8937 0xd32209c2750825) (w 0x9bc147434d84e6 0x11ee22e847a851f 0x20823e1c45f0f85 0x13a43f448ab89d2))) (q (q (w 0x204627d88108fd3 0x11aa452c5791149 0x134c3b3446b88aa 0x41e06d81068ecf) (w 0xd220d6c0dd0359 0x99c13f434984d6 0xa5e134829684ff 0x3a214cc2690531)) (q (w 0x115c24340e981b2 0x9f6133827c890f 0x1212241c4570905 0x1164207448588ae) (w 0x3ae06c80ea881f 0x1f5a3bcc4ef0ef1 0x13ac42047d789e2 0x1f9627887e49083))))))) (q (q (q (q (q (q (w 0x10c242dc4c310b5 0x85c409443189d6 0x4e609c83049027 0x21d2182c4c50f21) (w 0xf5c17e4791819e 0x219e22b886685fb 0x2a2c6c58d0015 0x162c00545858b0a)) (q (w 0x162e2dc81328017 0x4ca2dcc5bb0265 0x171c0d641338b7e 0x16fe2e481ac8b77) (w 0x6b22e3c5cb0359 0x17ac15f41ad8b9a 0x172e2f682be8b93 0xafa2e6c5f1057d))) (q (q (w 0x17d415f45eb8be6 0xd262fe8348857f 0x103a2f6c613081d 0x18a42e8440f8c22) (w 0x162e314858a8ba3 0x103a2e4c6290b91 0x18ac2d6440f8c52 0x161631585848b5b)) (q (w 0x172a2dcc62b0b71 0x189c2cb45cb8c56 0x168631385a08b2f 0x16d22d7c6270b5d) (w 0x189c2ef45b58c4e 0x179631385e48bbf 0x17b22ddc6270b75 0x188400545ed8c4e)))) (q (q (q (w 0x4ce31081328017 0x17822e6c6210b99 0x18342f345e18c1a 0x17c630685fa8bcf) (w 0x16322f9c60d0c05 0x18342f5458d8c1a 0x17662ed85d88bd7 0x16622cec5db0b39)) (q (w 0x176c2d245998bb6 0x166e2ed859a8b4b 0x6b22d4c5db0b51 0x1bc400741ad8bb6) (w 0xb1e163800e8bb7 0x3a139c273001d 0x19cc007426f84de 0x17ee377800e8beb))) (q (q (w 0x3a132c265001d 0x9d4007427184e2 0xb0e161800e84eb 0x3a166c2cd001d) (w 0x1b9400745fd8d1e 0x183636c800e8c07 0x3a308c6c1001d 0x1bf400746138df2)) (q (w 0x189e36e800e8c43 0x3a314c6e9001d 0x1b84007462b8caa 0x19ce354800e8cab) (w 0xb42007c637001d 0x13a442e400d801a 0x103e06f840e85a3 0x204a2f6c0df0bd9))))) (q (q (q (q (w 0x69c3f0463789de 0x8c080468f8352 0x1bd2080c1c91076 0x1122354c747001a) (w 0x14ea360c10d0a02 0x3cc0e446d982ba 0x13bc370c1af0dbb 0x1ba608684468dcb)) (q (w 0x8b413046ef8912 0x113423e85488de3 0x71237cc4d50a22 0x71643281b1005a) (w 0x2c237ec5dd04f9 0x204e0e187e18ab2 0x217621184b50a59 0x1ea23dfc7bf0375))) (q (q (w 0x1ea6174853b02aa 0x71a432c51d0aa9 0x5020e2c1b1038a 0x1ef20ccc199031e) (w 0x6c441f47bd879a 0x22b61cb835290eb 0x22be1cb83cd07ed 0x14ea458c4170981)) (q (w 0x2c2d148b38a42 0x168e1e087828017 0x18823c1c00d0c21 0x1b245ac74f001a) (w 0x219245bc04f008e 0xe541aa48b98ac6 0x22f611b825e9177 0x11c006832300d9)))) (q (q (q (w 0x108c33d48bf809e 0xfea460c0d901be 0x14bc3a448c3873e 0x7e2462c45508b6) (w 0x116c29641f98b9e 0x232628b8530918f 0x1522465c8b70de9 0xd4a466c16502ce)) (q (w 0x72a467c26b04ce 0x32c45e48d1835e 0x22f62b588bc91a7 0x17de18e85c90bed) (w 0x219243bc23f10ed 0x16ec2de48d58486 0x5ec3f148d783b6 0x82445348d988be))) (q (q (w 0x236e2b5823104b6 0x14ca463c455118d 0x9e42c84147828e 0x7b4464459188ce) (w 0xb54416852c91bb 0x2c043482d88ce 0x237e06588bc8017 0x23860b3816310c5)) (q (w 0x10e2471c40d0845 0x12c2472c2f905fe 0x103421048e78912 0x13bc106882091d3) (w 0xaec15c831c91d7 0x180403b83a891db 0x23be2f785cd0b0e 0x23c60e584d90a75)))))) (q (q (q (q (q (w 0x23ce22d84570a8d 0x23d610f851b0a95 0x23de2af85750da9 0x23dc369856b0ea9) (w 0x23ee16f842091f3 0x12b2478c4ef11e1 0xcec15748fd8676 0xfe417b854691ff)) (q (w 0x87c128490187a6 0x14a420c84c09207 0x2416018826e8833 0x51a483c00d0c05) (w 0xb541a941478292 0x242e244855a9213 0x2342486c08d06d1 0x1b3c3c1490f8fc2))) (q (q (w 0x244610587ac8f07 0x1f7a489c51b0a91 0x11d43c44915891e 0x1dca48bc4ef042e) (w 0x246627787738abe 0x246e16a82d90ec1 0x24762f5861b08d5 0x111a48fc6250909)) (q (w 0x7b448149218912 0x248e10c88d09207 0x111a492c22104a9 0x245a493c48d021e) (w 0x66c45349298abe 0x15ac27f823111b6 0x1c64006862691b7 0x232e06488ca9257)))) (q (q (q (w 0x156a2eac5d50449 0x8ec2aa492d89aa 0x245e28e855f122e 0xd4a497c8f50f41) (w 0x8ac45349318686 0x8ac44d49338ad6 0x226e2b5819b0322 0x121249ac08d0f59)) (q (w 0x11f42a349378c46 0x11140bd81409273 0x11d426a85210892 0x1aa20bdc2e90a76) (w 0x71249dc321065a 0x324033493d83c6 0x14b249fc05d0652 0x112a4a0c3530836))) (q (q (w 0xa6c2254943891a 0xd0c45649458916 0x22b610c88f08687 0xfea478c39f07ed) (w 0x6440a049478632 0x82c0e149498336 0x104e23084129297 0x9615980250559)) (q (w 0x14ca4a6c28f0559 0x8f42a9494f83d2 0x6740c988050282 0x254e247880292a3) (w 0xf0623983c10ec5 0x25560c9805b00d1 0x255e24882450aa5 0x71a43cc23f10f1))))) (q (q (q (q (w 0x12c24acc08d0406 0x1594283495192a2 0xc541fd495b89ee 0x257e470825492bb) (w 0x143c0cb818d0281 0x23941fc4961895a 0x2586244896091cb 0x186a4b1c03b052d)) (q (w 0x1786235827f0bc2 0x186e1aa814f0036 0x1d8623382790ec1 0x10e24b2c03d023d) (w 0x23944b3c2f705e6 0x1ac00f806891cb 0x25a60c28256803f 0x3a24b5c10903a1))) (q (q (w 0x1224222496d829a 0x9ec03e835892df 0x11143fe844692e3 0x14ba3fec4f70a86) (w 0x15ec286497383e6 0xf9418f840692eb 0x1dde2b8877692ef 0x1e9a4bcc3090539)) (q (w 0x15cc29b497b89fe 0x25fe236853692fb 0x80410889490de1 0x122444d486b90d6) (w 0x11bc259489b89fa 0x260e00685fc9303 0x1432435c57510d5 0x144c4a049858aca)))) (q (q (q (w 0x2216442842e9283 0x261e2c085dd04fd 0x111a4c4c34b06d1 0x10aa0e7c445039e) (w 0x1594284498b8822 0x16262088588931b 0x263e02d817500c9 0x14220bec17d1121)) (q (w 0x66440648918ade 0xf143b841ff83fe 0x1fc1aa47718426 0xbf617e83029323) (w 0x217a0ffc1ff0f21 0x8dc12e855702f2 0x2012181c80d0196 0x8ec2ab855502fa))) (q (q (w 0x264e0ba81108f23 0x17f24cac089111d 0xf2c1fb49978112 0x51c12b49998732) (w 0xcdc203414783ea 0xe0c1c483549337 0x9ac03f83568713 0x7943d7499d84ce)) (q (w 0x13024cfc26304ba 0xbc1b249a18a26 0xe7c467402f86c2 0x269648281c29347) (w 0xda24d3c0c30121 0x12442ab49a5934a 0x22c14483629353 0x26b614d84449357)))))))) (q (q (q (q (q (q (q (w 0x154224ac4fd092a 0x4724d7c4fd0912 0x13f44b049b181ea 0x123c1f1855692c3) (w 0xd9e14383669367 0x70a4dac15b01fd 0x3d40e1499f933e 0x26e61f38556936f)) (q (w 0x26ee24783eb0aad 0x25323acc4ed0eb1 0x16bc075494d804a 0x26fe143842c937b) (w 0xba4e0c4ed1141 0x15c443d402f86ee 0x270e27c850690f7 0x271627183791141))) (q (q (w 0x26320ccc19904bd 0x35c202498d89ca 0x2726236842a938f 0xffa4e5c0cd0805) (w 0x134428349cd87ca 0x273e14384288a0f 0xd9a4e8c1a10961 0x13b42d1436789e2)) (q (w 0x25fe275897e8b47 0x12ca4dbc20b136d 0x5e425449d3833e 0x275e208842e93ab) (w 0x220a4ecc3e50801 0x13b43b8488389d6 0xd8426b85368ee3 0xb9627682e105ca)))) (q (q (q (w 0xe4a4edc0cd0801 0x7cc0dc49dd875e 0xcd4029806c93bf 0x147410c8882866b) (w 0x278e19084b093c3 0x1f4c1fd49e58926 0xf241fc47d3812e 0x27a6070842c93cf)) (q (w 0xd4a4f5c4930955 0xcb415a49ed873e 0x10bc4da842893df 0xad24dac4c909b6) (w 0x43409049f1866e 0x9ac13487ea93e7 0x11b42af853693eb 0x121a4fbc4eb0a3a))) (q (q (w 0x13fc40e49f982d6 0x27ee12181d0903b 0x27f6135826906e5 0x93a448c4e31121) (w 0x21c24ffc21d0302 0x13cc0e4487189f6 0xf8c48a4a01835e 0x280e0ac80fe922b)) (q (w 0x28024fec9fd0db5 0x7cc1284a0581ea 0xb041928952940f 0x3430649538ad2) (w 0x8f443a4a098e12 0x5044028203047b 0x1e4a0cec19d0326 0x63425547938312))))) (q (q (q (q (w 0x21d617487ef091a 0xdca505c50103a1 0xc2c14e4a0d8682 0x13f42224a0f855a) (w 0xb7c1c182be9423 0x122427e844a9427 0x285601880fe8897 0x10e421e816b020d)) (q (w 0x286620886c0942f 0x286e03c80810b1d 0x18aa418c39f1061 0x25ea50ec663001a) (w 0x7740a0497b8476 0x287e29d853702ba 0x14c2347c68f0375 0x26f42de4a2183ee))) (q (q (w 0x6e40a68532937b 0x3744ef4a2383ee 0x2242fa4a2581b2 0x28a610e8250944f) (w 0x1fda116c22d12d5 0x28b61b48a2b872a 0x1b7627a808f0db9 0x70a43cc50110f1)) (q (w 0x840904a2f8406 0xd044d04a3181e6 0x13d427786750d0a 0x17d2519c0df01ba) (w 0x6bc51981c901e6 0x3cc5174a33944e 0x90c0e881090bea 0x1a04519868709fe)))) (q (q (q (w 0x289e33b8a27035e 0x19aa517c3c906e1 0x11f447e4a27944e 0x23f606f80db0876) (w 0x17d23bfc77f06e1 0x13f43d345f5801a 0x17341a447a78912 0x144c1e885468693)) (q (w 0x28d61cf87649467 0x250a51bc46b0a5d 0x119c13e49438216 0x36400284250846) (w 0x8c43e3400581be 0x289c512866c9473 0x28ee27d87d4944b 0xdb431780c107ed))) (q (q (w 0x104433e843d11fa 0x19e429684650852 0xd9c1b48377072a 0x37c06d84f1050e) (w 0xec42fa40db867e 0xdd22fac6810786 0xf3c1fa862f85e6 0x17d41b183770cf2)) (q (w 0x9dc2ee85c905e2 0x109423380050a56 0x67c06d867b1182 0xd1433f86710cd6) (w 0x289433780df0982 0x3740de81b900e6 0x19d4513866d01b2 0xa943e640058c96)))))) (q (q (q (q (q (w 0x19f4335810d0d82 0x131c278867b089e 0xd9206dc36906c6 0xa8415486c1098e) (w 0x19f4335810d0f9a 0x36c143867b089e 0x11f4519868681b7 0x67c25984ad0ad6)) (q (w 0xc8429684650cd6 0xe541dc85f50cf2 0x130419f800501b6 0x1cc512866f01be) (w 0x19b406c80dd037a 0x19d451d8683144e 0x13c41438368800b 0x6e40f488de81b7))) (q (q (w 0x19b406c80dd033e 0x19bc2898687144e 0x123c4f142a1944a 0x14150866a8beb) (w 0xa860778124800b 0x742335c4890ff9 0x1104336467b8366 0x14220c64b144e)) (q (w 0x36406e81bc800b 0x142233eca270cda 0xf1429d468389f6 0x21623fec4ed03d2) (w 0xc1c20448c18316 0xd1428c84c091fb 0xea24f1c0df01ba 0xf443fc4a2585ae)))) (q (q (q (w 0xcfc1bb88a0947b 0x1a14220867509da 0x15cc3fe48a1800a 0x37c45084c10a22) (w 0x1434284410cea 0x37406c81b900e6 0x19e4513866d0cfa 0x1ff63258a3d01bf)) (q (w 0x8bc1b4819900ad 0xba404e84d702be 0x84c05880ad0a76 0x13b4340867d00e6) (w 0x110433a83b70aee 0x15e06980050d0a 0x57e19b83770811 0xdc42e882230469))) (q (q (w 0x6e40ccc1fb0b9e 0x19bc02b867907a2 0x49c06c80dd0ffa 0x19b400281310256) (w 0x49c0cc4057944e 0xf4400281310256 0xbcc25b87ea824f 0x17fc2e4812b9202)) (q (w 0x30c1fc8a2505ae 0xf444f181b9024e 0x19fc33880d901ba 0x289c3368441000a) (w 0x15e06f80570c96 0x14ea06fc1b3107d 0x6e40f483c50abe 0x37402b86870a3a))))) (q (q (q (q (w 0x110433a84ed01b2 0x289c33680050d0a 0xdd4437877e800b 0xf4428081d109ba) (w 0x366273879880af 0x12ca002c0050ced 0x17b206ec4730662 0x9b4207412784da)) (q (w 0x6664ce86528263 0x22620fdc55f0f4d 0x113c431440f889e 0x73e27c81ce8883) (w 0xb922e7c4fd0ddd 0x157c4f042e585c6 0x17b622a8a128ba3 0x1d82325c44f11c5))) (q (q (w 0xb2c4a9466d8746 0x19be27f89168597 0x2692338c4f512b1 0x133437c467589ea) (w 0x19e627f87908cef 0x263233ec4fd1215 0xe8c2c8467f89ee 0x1a0616b882c8b23)) (q (w 0x1912342c3a31235 0x1902343c69f0096 0x23aa377c63f089e 0xe7415f46f981da) (w 0x144c34397872e 0x147c1d98780873b 0x1e061a383728ec3 0x23523c8c3370809)))) (q (q (q (w 0x1ccc48347a789fe 0x20b627f84e08ffb 0x85c174486f8a3a 0xeec3fe421788ea) (w 0x287c4534899875a 0xf7c3ef849102ba 0x1e3429b84730ffa 0x147439989151132)) (q (w 0xcdc1bb83fe9133 0x235601a81069143 0xddc1dc80d70811 0xf6a471c57d066e) (w 0x1d34303c5cb0c0e 0xa7c1b249078df6 0xafc1cd83529217 0xe8c40f8352922b))) (q (q (w 0x23f647e8402922f 0x101248dc3bf0a7d 0x10124a9c331077a 0x21f24acc31f07c6) (w 0x7d4298487d821a 0x25a605f8968930f 0x263628c83d50a8d 0x1e822f4c5e90531)) (q (w 0x267600283d507ae 0x3229ec1a70a79 0x1e9a4d2c333064e 0x136c1b449e18ac2) (w 0xb5c1fb49e3898e 0x142ae42d787f2 0x219e00288668abb 0x16122c0c0050b01))))))) (q (q (q (q (q (q (w 0x142c74585800a 0x161e00285868b1f 0x17022c6c0050b19 0x142e145c1800a) (w 0x16f600285bc8b87 0x16e22c5c0050b15 0x1409945b9800a 0x24be002892e8267)) (q (w 0x235a3d0c0050f41 0x1447748d7800a 0x2e002800a91df 0x286a347c0050d1d) (w 0x144de4a13800a 0x26f60f987f6800b 0x289450dc5cd0c01 0x17dc0c287a0944b))) (q (q (w 0x289e27d8890830b 0x12b251fc4110dd1 0x5442564a418936 0x16042c94a4382b6) (w 0x16d408345938082 0xf441fb4a458b7a 0x1c9c0068654948f 0x11cc19684a89493)) (q (w 0x29362c782be9497 0x293e19b846d0965 0x294609180230239 0x294e2e485ff0749) (w 0x29561e783cb0bdd 0x156a52bc1670909 0x23c1b44a598476 0xdf43934a5b89ea)))) (q (q (q (w 0x28fe2808a3e94bb 0xe541cf82e90e95 0x13c44e74a5f88ba 0x1ccc4e7c46108ba) (w 0x298e086869c94c3 0x29962f785e50531 0x24a533c0730121 0x4440e84a6980fe)) (q (w 0x1a72536c1af14d7 0x13f42a94a6f833e 0x1404531844694e3 0x17a2531c45f08c2) (w 0xa441ba45e98b1e 0x29d6280844d14e7 0x1ba23acc7590e95 0x10a2374c45f08c2))) (q (q (w 0x130250ac42b142a 0xe541fd4a77868e 0x1ccc3c5842a94f3 0x118422e813f027a) (w 0x1e2e0d08642827f 0x2fc3314a7b818a 0x29bc367818104aa 0x2fc3c54a7d8f16)) (q (w 0x29bc36786630f17 0x29bc367818104ae 0x1c9c1ca8a3c94ff 0x7cc3a5891b0a7e) (w 0x246e0f4845d08c6 0x246c35b8a67038d 0x198c53f81e90496 0x29bc367871914fa))))) (q (q (q (q (w 0x1d6248dc4d30986 0x117423181e903e6 0x29f61ca83528eb3 0x246e48d84ff0e9d) (w 0x29fe1df857305d1 0x12a432183150fd9 0x1b3c22e845f0342 0x30c33147ed94de)) (q (w 0x2a0e03f80909503 0x2a163ac824b0e12 0x198c542878b04ad 0x1e2e53786cf0302) (w 0x7a40f98a7f0e95 0x11743c5824f14ff 0x2a1653786cf0302 0x1b3c0c08a7b04a9))) (q (q (w 0x1e2c542872714de 0x29bc4ff86ce8f17 0x2a160d781d093ff 0x1e2c35b891b13fe) (w 0x1ccc279813e9237 0x1adc3ad85da827f 0x6407445db83d2 0x1e2c2ed891a93ff)) (q (w 0x52c0a784228bb7 0x1e2e2278a608297 0x246e05780270159 0x1a72413c39f104d) (w 0x30c12a45db8bb6 0x14541cd852c94c3 0x44608b8110950f 0x118422e81130855)))) (q (q (q (w 0x2a2627881178bb6 0x1d6435b84f51041 0x198c061825703d2 0x29bc36781130302) (w 0x22723acc5db0d3a 0xa443ac872706ee 0x1a745448733081e 0x4f42ed8111020a)) (q (w 0x10b23acca630e7a 0x29fc12b489d8226 0x29bc367818108ba 0x1adc53381c294ff) (w 0x60412b8a7f03d2 0x190c33180bf0226 0x29bc36785db0342 0x20c253fc7270d3a))) (q (q (w 0x13ac13b874b03e6 0x4fc08b889d0d6e 0x176c22e84150d3a 0x1b3c53f87590e12) (w 0x1e1438c411794de 0x1c2421281b7027f 0x1ccc227840d0eb2 0x2a26531873d022e)) (q (w 0x1c242538a5f0fd9 0x9dc1578a7f0eb2 0x4440f48a890fdb 0x1ccc2078291027a) (w 0x176c0828a630e7a 0x29ec12b4a5f822e 0x1b3c53f818114be 0x29fa52fc69d14de)))))) (q (q (q (q (q (w 0x29ee53786cf1502 0xa4409e81110fd9 0x1cf408b8733081e 0x4fc2ed810514c6) (w 0x70c03987590e12 0x176c0898a5f0d6e 0x7a453d82568223 0x29bc36781810222)) (q (w 0xd741a641118d3a 0x1e640d787e909c2 0x1184167846309f6 0x4443a384e90226) (w 0x209c39341178bb6 0x139c3a5870906fa 0x1d1c53786cf09c6 0x198c08b86b70222))) (q (q (w 0x4443a3850d0d06 0x45c4c886b6827b 0x4fe38c83410cc6 0x1d2c29f81e904ad) (w 0x118c09f8395073e 0x1d1c282818108ba 0x1b3c061813d0222 0x1c2209fc66314de)) (q (w 0x4443a3813f06f6 0xb3e2bc8726827f 0x4f40888747027e 0x4443cc8746827f) (w 0x209c167413f827e 0x139c3a582cf8e12 0x198c09e813f09c6 0x29bc36781170d6e)))) (q (q (q (w 0x44634e81110e8e 0x12aa08bc5130a5d 0x4f622f845d0222 0x15bc09e413f8af6) (w 0xd761cf87f6869b 0x12b2230c58d0b6d 0x117c061839f12ba 0x4fc367811108ba)) (q (w 0x1c241a6874b0cc6 0x13ec2858a5d0faa 0x139c16786b688c7 0x1b3c09e846309d2) (w 0x198c1a6874b027e 0xb3e1cc8866827f 0xfd21a6c0e1037d 0x15ac09e446387a2))) (q (q (w 0x176e11782608a0b 0x1ade1fc83d10e31 0xc5419d86430182 0x117422f8111095a) (w 0x15f439385050e9e 0x25b421045058d9e 0x69c0dc46cf884a 0xf4c23f85468e33)) (q (w 0x198c282813c8eb3 0x14161cd8930827b 0x25b23ccc58b0c2d 0x163c212842100ea) (w 0x244009803f04fa 0x17bc2d885df012a 0x103447285eb057e 0x1c243c589cf0e66))))) (q (q (q (q (w 0xfec1cc839f0742 0x1d1c06186ed08a6 0x13f43744421827e 0x15fc32184210e7a) (w 0xc5419b833b0e4e 0x44422e845f095a 0x4fe09f8527048e 0x103a210c07f037d)) (q (w 0x4fc34e4453852a 0x117c255813d0cc6 0x1ada09fc11108ba 0x117422f84ad062a) (w 0x30c2af874f0222 0x12ac3a585730e4e 0x117422f813d027e 0x1efa088c6630222))) (q (q (w 0x5ac2e1413d80fe 0x14541c1852c827f 0x145c0f7852e88bb 0x177e13b878488bf) (w 0xe9a321c0c3140d 0x1002300c5cd0c02 0xb6c300466386ee 0x1ade10588448d3b)) (q (w 0x1ba6110821f0b81 0x2122376c341122d 0x12d421d47098116 0x1cce1d089468e4f) (w 0x10ea39ec3cb057d 0x27820b4c16902de 0xbe41b9474787ce 0x163c14a83728e97)))) (q (q (q (w 0x9fc1c189308e9f 0x93a3c5c5e3057e 0x1f562e381db03ae 0x1fb613c88fb06a5) (w 0x1ce427784ff1131 0x22b2424c7210e6e 0x245244cc573077e 0x13022f1c5e304fe)) (q (w 0xbec3be4387870e 0x23ee1eb836f115b 0x1e443d983e51305 0x3342b982190ec2) (w 0xa5450649158222 0x251e05f8040922f 0xabc035830d0539 0xabc19b837e92bb))) (q (q (w 0xf404942b18562 0x273e14882b112db 0xd5c13b834f06e6 0xa441b94a078682) (w 0x281e2818a0694bb 0x244a52fc24303f5 0x244e37483d714ae 0x17bc2de839b11b9)) (q (w 0xe6c28a853094c7 0x4b453186a094df 0x1a8c2e389e10252 0x16341c583d50982) (w 0xa4c14a82bf0b0e 0x1fb43af83730792 0x1a341a0840d0e9e 0xefc48749e18d36))))))))) (q (q (q (q (q (q (q (q (w 0x2542487c4ef0432 0x44419b84890ad2 0x243e066890e92a3 0x1ba4531c4690a5d) (w 0x111423e87870496 0x17ac3ea84c10816 0x254435183d50a26 0x140434a869b0d1a)) (q (w 0x22dc2fe49518c62 0xce44a8818114f7 0x25405e80bf0c62 0x1a842c885e9006e) (w 0xdcc14882f9121e 0x1a544f086990ebe 0x1cc20a81b50682 0x281c346807700fa))) (q (q (w 0xafc13c83528b23 0xf3c1e5858f072e 0x2543af8373006e 0x1a3434d85910186) (w 0xd04503807d00ee 0x76e0ed85c68b23 0x243e1d783bd0f05 0x25460e8820b0ecd)) (q (w 0x28342ff82f90b91 0xd5c16d8389074e 0x2424f0c34106aa 0x281e1a0835507e2) (w 0x109403980e11295 0x99c13686bf06ae 0x35c4cb88129297 0x164434584150416)))) (q (q (q (w 0x281c34a8355072a 0x267a409c75f0682 0x156406b80a90afa 0x44420a820b0386) (w 0x1a5446d884a8ab3 0xf2440980730ab2 0x15662c8868b0ebe 0x164630b8517146d)) (q (w 0xe72409c5170a5d 0x5c1ce499f85b6 0xbe400b87e694ff 0xe24540c3730126) (w 0x1a342ac8a898ebe 0xd541ab82db0d36 0xb6c5444a8b8682 0x2a261a0835506ae))) (q (q (w 0x24561d189150d41 0x24261cb890907f5 0x10bc0e9810f0f39 0x10440d684490852) (w 0x4c434c84c10a02 0x1f9c2ee82950716 0xd0413f839d0f16 0xa4434b869b0d1a)) (q (w 0x6d4088827705f2 0x1a82098c69709e6 0x17f43fa80fd1246 0xb7415c84f307b6) (w 0x10bc07e85fc83a7 0x183c3a786990822 0xbe4279868d03a6 0x1a5c098827706e6))))) (q (q (q (q (w 0xd441a083730ebe 0x1dc03e80730ab2 0x4a448941319516 0x144c26085bb0faa) (w 0x1d3c09383a707b6 0x17bc2ff860b0c3a 0x17342e585eb057e 0xbe434d868d0b92)) (q (w 0x24541c1868b06e6 0x1a540988353072a 0x1dc03e8559036a 0x4c61a0875f1516) (w 0x163c0e9c909057d 0x30c1e58095006e 0x1a6c346868b0262 0xbe4545807700fa))) (q (q (w 0x24443af834106e6 0x1a5c2798a8b00e6 0x14ac0df41318ab2 0xe9e2c685c6873b) (w 0xf5c28986ed057d 0x30c1fd455987aa 0x7c407281be8bff 0x24401b89468c17)) (q (w 0x1e2e2cc83730126 0x1e2c3cec74b057d 0xb6c34d868d04f6 0xe241a0835506ae) (w 0x1a2403f868b0ebe 0x1a6c3468a890262 0x2426098868900fe 0x6a420689a113c1)))) (q (q (q (w 0x24c01b858f0532 0xafc2f785e506e6 0xe241aa82db07ae 0xd0403f835704f6) (w 0x101419589828533 0x155429180d712b2 0x1a8c2b684ff0462 0xe5434d868d0532)) (q (w 0xd04344807f06aa 0x1d7c1e486950262 0x1a3454481111212 0x4c4344807f0d36) (w 0xe262ec82228657 0x1fc1958a070ebd 0x298a098c1310d12 0x15a43c8432b83ea))) (q (q (w 0x242619b82ac8bb3 0x13f424483e70fbd 0x244e28e897e9223 0x97248ac519057d) (w 0x7542a54923845e 0x1044508451b8a36 0x44411d49478912 0xe8c1cd85ee8477)) (q (w 0x260e236842c92b3 0xd5a38cc1ef0e31 0x1624cfc355133e 0x244c364405982da) (w 0x112c365416d8da6 0x157c3d349138daa 0x7a41a684309343 0x1e8a531c46d0f36)))))) (q (q (q (q (q (w 0x133c45387df03ba 0x13ac4c1842902ae 0x44428e888308da 0x15cc2ba86c68f47) (w 0x280e0148a028fbf 0x22e627f82311171 0x1b1a545c5770e59 0x1b522b1c5630ac2)) (q (w 0x15522b1c5631516 0x1e72545c4ff0462 0x1e7632983411426 0x1aba546c7910cb5) (w 0x23ae39586c711d6 0x10a2547c5730d5d 0x10442144a9189aa 0x8ae088822a9527))) (q (q (w 0x8a20a0c1110281 0x44440642298222 0x205e0888816901b 0x80a3f7c1110fdd) (w 0x4440fe42038222 0x217e088885e83fb 0x2222401c1111005 0x4443d748898222)) (q (w 0x227e088889e8f5f 0x1f8a108c1110421 0x44445447e38222 0x224e08888929153) (w 0x1ea2006c1110019 0x44433747a98222 0x5ee088817a8cdf 0x24ca45fc111117d)))) (q (q (q (w 0x44433849338222 0x258608889608ce3 0x226a4a4c1111291 0x444435489b8222) (w 0x202e088880a90d7 0x7fa33cc1110cf1 0x44418141ff8222 0x287e0888a1e8607)) (q (w 0x1e4a4bdc11112f5 0x44443a47938222 0x676088819c90eb 0x29624d2c1111349) (w 0x4444114a598222 0x208e0fe81c28223 0x222254ac0d30cb5 0x15b418148898afa))) (q (q (w 0x2a660068672952f 0x2a6e3fa81ad1161 0x7e2458c5291161 0x123443b41f98b16) (w 0x19e243bc10f0326 0x1de60d785610ef2 0x193254ec00d0c51 0x3cc41141318262)) (q (w 0x74403981090c56 0x8bc51a81af09fe 0x208e09886510cce 0x1dc13c874f057d) (w 0x25c41aa8353119e 0x236c3654a9f8682 0x21f60d7887c91b7 0x236c43e84431225))))) (q (q (q (q (w 0xd0454f83730522 0x208c1e583cf0792 0x2a7c3a148238262 0x8bc0398951021a) (w 0x1d5436a8a35035e 0xf3c09888230cd2 0x7f412e48238796 0x8dc0d784ff10e6)) (q (w 0x19a432d8a950ada 0x90c50548738ca2 0x181a4a8c1af1227 0x2a8613c8a9f8e96) (w 0x252e1a0894b06a6 0xe9c2db812d020d 0x8cc21d82950b1a 0x114c1d345b7881a))) (q (q (w 0x16dc243812d02d6 0xd54037874f0c4a 0x10341a084c112e2 0x5ae0cf85da825b) (w 0x2542229c1b50259 0x114c46d887d0886 0x252c15d82bd0716 0x34c44444538792)) (q (w 0x21cc229872d0daa 0x70a229c8230262 0x14ca2dbc073105e 0x15ac18141b7836e) (w 0x32c2b587c68607 0x281a3e3c131045e 0x1f1c352865100fe 0x14943c947c788a6)))) (q (q (q (w 0x2a542b68a8b04c2 0x2a5c35748238cb6 0x8bc411876500fe 0x1f1c22983c90262) (w 0x1a944c886508f8f 0x1af44c886689047 0x114c41187c710e7 0x222c44f44538682)) (q (w 0x8aa3e3c57d033e 0x82613082630412 0x6540fe822b04b9 0x28e2104c2090312) (w 0x6dc42e425d8ad6 0x3d42798884836f 0x15ac065820890bb 0x1cc42e487d8262))) (q (q (w 0x1ce44f68a3504ee 0x114c1a0887d0eaa 0x26dc390487d8262 0x22142b68208910b) (w 0x82609880730196 0x82403989b70e71 0x1d9443e813108a6 0x237c248885e8413)) (q (w 0x8dc2b5819f0aae 0x21cc1e481310aaf 0x10b2104c2090682 0x72a2b6c0f108e2) (w 0x10b426e8465129e 0x1cc1a98277085e 0x13cc34580f50da6 0x82436483411046))))))) (q (q (q (q (q (q (w 0x229a104c76508a6 0x21f627f84538476 0xade15b82b907b5 0xf6e1e488b90411) (w 0x8a4442c79304b1 0x3b40d880cb1117 0x1d9403981c3038e 0xf6c43984ef041a)) (q (w 0xf6e09882090682 0x1bc244fc00d0bf9 0x1e5c10082110f26 0x1bc603987b88403) (w 0xf6c3b283411046 0x255c45442098412 0x208e12289a887b7 0x1fc50989170cbd))) (q (q (w 0x236e507855a9153 0x140c1bf82770cfa 0x1dc3a748df869e 0x252e1a0864f0d66) (w 0x18b4025833b0569 0x9dc2ff83fb018a 0x45415a495186a6 0xc540d7823b03a2)) (q (w 0x70c3b380ed12a2 0xd041a9827700e6 0x140c1bf81310eca 0x252a08ac3ed069e) (w 0x237c26a85cf1152 0x6c18a82d5057e 0xf24121895109fe 0xd4c46783cb079e)))) (q (q (q (w 0xdfc09887650682 0x22a61f6834f0a06 0x424086830511b5 0x6bc18a827703a2) (w 0x7a41f98a2909fe 0xf24454811512a2 0x1d941a0835300e6 0xd3c281837f0262)) (q (w 0x7cc299411587da 0x45608a8208860b 0x2542c7803706e5 0xfce1a080c300ee) (w 0x193a454c4b90371 0xafa40dc6671036 0x233c2ff83f305aa 0x1d941a083530036))) (q (q (w 0x17fc08a86688bff 0x45610483cf0796 0x17022ffc00d0c25 0x223246dc1eb03e2) (w 0x3b40cb81c302ba 0x196c33485690cf2 0x45454f415d835e 0x19e246fc341119e)) (q (w 0x7a40e180ed0ad2 0xb7439c87210a66 0x4c450288df04f2 0x1d9403981150792) (w 0x9e60d7834106a6 0x254125824d02e5 0x120c01d80370072 0x16ec30f85bd06e6))))) (q (q (q (q (w 0x4b420b84c1074e 0xd4c00d88dd119e 0x261c29881b50682 0x3cc301876500ee) (w 0x13cc0e1813102ba 0x1cc29881e9038e 0xe2c22e81af0eca 0x4541e482790576)) (q (w 0x1fc35740398412 0x454550415d8cb6 0x5ce1a08353119e 0xada126c9e90371) (w 0xa4450c894b0c1e 0xb7418286b106e6 0x233c08a817311be 0x1d941a083530036))) (q (q (w 0x5ce09880390412 0x4b419b89610d65 0x21cc09888cf0792 0xaec08a815d0682) (w 0x206c03f845d08ca 0x8243b281730716 0x252c2f141158072 0x1ac41a082911432)) (q (w 0x206c03f811506e6 0x5cc15d82b90716 0xd4c00d88cf0262 0xe410487650682) (w 0x45645485308073 0x12e4126412d883e 0x1d6a0b9c4650a62 0x74408486130406)))) (q (q (q (w 0x8260d784ff0486 0x93601c87550d42 0x1aec1aa807f0ccd 0xe61a08039049a) (w 0xe41a086f106a9 0x9e62068424849b 0x101215bc55f0f45 0x1fc32e42bb819a)) (q (w 0x26821d3c6b10717 0x7c43d044258792 0x21cc212803888bb 0xfca01cc341049a) (w 0x86448c424d80fa 0x4c4104c20907e7 0x120e01c839f072a 0x1c8a2f1c1a10245))) (q (q (w 0x744082810d087e 0x181c12182f905fe 0xe0c1d186df09fe 0x120c34a81af0072) (w 0x10fc1f9872a887f 0xfce2418039072a 0x99430382f91419 0x74408482030eb6)) (q (w 0xe8c27f83830486 0x120c0d780390262 0x8243bc86a0887f 0xe41ca83f3087e) (w 0xe8c30342098792 0x1921f9c383073e 0x2c405b87ef0316 0x281a0c5c04f0156)))))) (q (q (q (q (q (w 0x268435d424d849a 0x82401c83c9073e 0x120e01f8094887f 0xe541e480cd0bb1) (w 0xe421f86af0bb3 0x2f404842098412 0xd043a583f2887f 0xfce01c839f0dbe)) (q (w 0x181e0c681970281 0x2684333460f823e 0x187a33cc07f0c3f 0x8241e48679140e) (w 0x57436f89e08c3f 0xfcc10481b50c3e 0xfce04e81408413 0x1fbc05880ad00a2))) (q (q (w 0xe42ec820880a3 0x1a8445c868a8413 0x13cc07a88208bb3 0x8fc11c81408c3f) (w 0xd043a589068cf3 0xe41cf83a30706 0x20e431047798412 0x1af427781af041a)) (q (w 0x802106c6d50eaa 0x1cb42b187a381ae 0x1b54106807f140e 0x19a43bc87550d46) (w 0x9341cb420d8412 0xb6c1ab424d879e 0x1ee43a580730c02 0x1bec01c83830682)))) (q (q (q (w 0x93410487790eaa 0x82437d8669041a 0x1de44f043978072 0x82401c86fb049a) (w 0x8341cb86bd00fe 0x221201cc2090cd2 0xe43af4209813a 0x8361d987828073)) (q (w 0x9361f483eb0f05 0x1f8c3038491095d 0x14dc29c82e3040a 0xb8e277851d08e6) (w 0x18aa129c8e104a5 0x107c4cf43978112 0x12e40d4801d0a5e 0xd040dd81bf06ae))) (q (q (w 0x12240cb84aa8a73 0x1d2e02d80668ac7 0xe43bcc3d10ebd 0x196c54a87c690e7) (w 0x221636086288f8f 0x82c3ad87ad098e 0x9a414885590e9e 0x1f403b80730682)) (q (w 0xe443981310f8e 0x18423d6c34106e6 0x21e441787c78eb6 0x1f40d7874f0d96) (w 0x1afc328855900ee 0xe409883410f5a 0x2b610480ac8f5b 0x4c4105819f1089))))) (q (q (q (q (w 0x27444542098196 0x1b2c0d5874e9117 0x21e44588469133a 0x7a4417852f02c2) (w 0x2814364827b0f8e 0x6bc13385130682 0x6ac04486108357 0xd5413385590412)) (q (w 0x4c41a087ad06ae 0x6ae01c85130dda 0x43436084dd03a1 0xdcc148822f0a02) (w 0x4c41a0807d1296 0x193c35386a50ab2 0x19ca104c1ab0072 0x217c0c4810914a2))) (q (q (w 0x2bc01386728f5b 0x96405681951116 0xd541ca822f0f5a 0x1abc35280d30412) (w 0x21cc09883410356 0x23ac0798654804f 0x21cc01380cb1112 0x20e430840ad8262)) (q (w 0x1b4c2778219035e 0x1e8a056c027015a 0x1a9435d81ab8aee 0x21cc09880ad0d5e) (w 0x12aa013c75f004e 0x130c4b540ad8ed2 0x7340e482030cf2 0x8260d780f30eb6)))) (q (q (q (w 0xd041a8827b0f15 0x1dc03e858e8ed3 0x1da63b48a808f17 0x9a42ac83d50eca) (w 0x144c376834106e6 0x237454d47a38072 0x1dc03e83510fce 0x15641eb83d50f46)) (q (w 0x1bb41a0837304d2 0x1eb601c8513004e 0x105c260806f0b8d 0xd443f388dd0fea) (w 0x105e2f585130036 0x22123e3c2090c55 0x1d3c104882f84ea 0xd043e3807700fa))) (q (q (w 0x1f1a41cc29104d2 0x4c441c83570f5a 0xd041b982690ab2 0x1b9431547ad8072) (w 0x1d3c41746e58cce 0x1f1e10480770682 0x20ba41cc7b90e6d 0x1f1c15f87ed081a)) (q (w 0x1b94104883900fa 0xe41eb83d50682 0x1f1e502829104d2 0x1d9416d8769057d) (w 0x9a41eb83d506ae 0x1da61a0803906e6 0x1b943b487c70261 0x9c1a083730f5a)))))))) (q (q (q (q (q (q (q (w 0x1e8c1ab46e58262 0x1cc1cb87a38682 0x1d9416d83d10c02 0xd5c13383d707aa) (w 0x1b9401c834100e6 0xd0420b4601804e 0x1d7a20bc5130dda 0x76c3c346018c02)) (q (w 0x1ed4205847d0982 0xdcc08682910d82 0x1bb42ac85eb1296 0xf5435383410a26) (w 0x193c03e807707ae 0x1abc54787908ab3 0x3342ac86bb0dcb 0xd041ab8353072a))) (q (q (w 0xf4435783c90d12 0x1e8a2acc6010072 0x156432786a7082e 0xe401383d507ae) (w 0x33437240278c02 0xf4435783c9077e 0x180401386bb0072 0x33454640278ebe)) (q (w 0x105e0da807f02ba 0xac432f890513e5 0x18ac14882950092 0x5340dc42b186e6) (w 0xd041a782b08ab3 0x1ba43c346018a06 0x152452b824e8dcb 0x9c03f86008f47)))) (q (q (q (w 0xe8c1ab807f0f3a 0xe41ea80270682 0x105e2b984168c03 0xd041ab807f0cce) (w 0xe41e883c9004e 0xd5a300c601072a 0xd4a3cec1b502ba 0x9c1a0879d0c02)) (q (w 0x1012300c03907a2 0x4c23cec573064a 0x15f440546018c02 0x1f1e466824e8f5b) (w 0x99c1eb83d50d39 0x20323f6c03907a2 0x20be2be880d833e 0x1da40f982b10a71))) (q (q (w 0xd040138503069e 0xf4414c80268563 0x20bc32845398072 0x2a0431545398a72) (w 0xac429c827f0022 0x1bb42e485dd0682 0x99c1ea83d70a26 0x9fe300803906a2)) (q (w 0x9fc32d82991511 0xe401383d106a2 0x1eb213fc60104ce 0x196c3288299819a) (w 0x6d413f89911036 0xe4289852707a2 0x180213fc341004e 0x105a158c27f0fda))))) (q (q (q (q (w 0x196c3338765077e 0xd0413f82b11322 0xe41e883c9004e 0x2a42013c75f0262) (w 0xe64bf846d09d6 0x1fbc06e81791495 0x16e42e9822281bb 0x2944081811c8263)) (q (w 0x8e611c87ae84ff 0x822158c94904bd 0x1ad434d85fb0112 0x10ec39d4417804e) (w 0x116422b8105021a 0x1b3414c87248a73 0x14bc29681f3073e 0x1982300c45b08aa))) (q (q (w 0x1d96013841700fe 0x24c46a801708c1 0x1cec21c843b052a 0x1d342a4821d1416) (w 0x4bc22d86610e8e 0x14e4375845908ae 0x13fc4fd44618d36 0x1c92375c3d10e9a)) (q (w 0x1d941ab86eb08c2 0x14e430087490352 0x116c26081a50d36 0x9c1a0841708b2) (w 0x159434140278ebe 0x23c4061864e834b 0x5bc0a781f8882f 0x11661cf8a4683f3)))) (q (q (q (w 0x472230c5790d05 0x1aba29cc15702a6 0x289c35d46018ef2 0x1d962bd86828dd7) (w 0x187a3b4c29d055d 0x3c442047ad8406 0x178e02585e281e3 0x1aa23d7c48d088d)) (q (w 0x8f23f6c3270666 0x1aa211ec141100a 0xf943ce481b87ca 0x63424984ae8f3b) (w 0x25fa257c7e30a6a 0x11e40a045358ae6 0x8f6101823c9073 0x70c0d880ed0281))) (q (q (w 0x210610181b1838e 0x156a439c48f0d51 0xf5c1b744998932 0x35c0b548858526) (w 0x12be19284ae82d7 0x222623782830859 0x22c61ef83e30d51 0x1fbc30384910159)) (q (w 0x1f1a056c527040e 0x20944b947c78442 0x11f43da482583e6 0x2356145842c919f) (w 0x743df48df81ee 0x130c267842e803b 0x23ae062831c91c3 0x10f248cc39f1379)))))) (q (q (q (q (q (w 0x19fc334494b806a 0x25460618a828cff 0x25ca3ccc79908d5 0xcb4259496188ca) (w 0xf841de8a1c92d7 0x266a4b8c4070812 0x1394341498786fa 0x266e1e4875e9323)) (q (w 0x48a4cfc4e50a11 0x74415289f30472 0xa9409142398d82 0x2932152c10d0d82) (w 0x233a4d4c2950526 0x17403548cf8522 0x6f40f880ea936f 0x1a741aa49bd8376))) (q (q (w 0x13544e4469d86ae 0x27aa29ac4eb0a6a 0x81e10387ef0c0e 0xf8435480dd0f65) (w 0x3341df879d0f22 0x27863e4867881bb 0x132629d84c90725 0x96a4f5c0cb0401)) (q (w 0x27b60cf84750452 0x5ea4fdc04b12b9 0x281e4a1817b8fde 0x14ea0bdc3bf02f5) (w 0xf1c1064a0f8fde 0xf1e0658796841b 0x14742a9830f10c9 0x28a60f481be8f2f)))) (q (q (q (w 0x1ed251cc977113d 0x12c4604a4d8916 0x294624584b09183 0x2a0614580fd085d) (w 0x1a524f5c9eb0c99 0x24142144a8d877e 0x13ac4e44a918856 0x2a560d98a0a9393)) (q (w 0x2a423c9c7930245 0x11b4275888309aa 0x125e24b84469523 0x210a4f5c57513d5) (w 0x2a4434b484380e6 0xe5426a87f0952f 0x13ac236879b1106 0x27429085828fe3))) (q (q (w 0x96c37c82288b07 0x2a44390425b833e 0x2a6e11482b08df3 0x227a54fc3411175) (w 0x2a7c174879d08e6 0x14840d981e70142 0x34c117825f1292 0x2232050c07f0d2a)) (q (w 0x1be40f3c19f13da 0x2861e380a08df3 0x28434481e70d5d 0x1f8444c40a18ef2) (w 0x1a540398a8d01ae 0x1f86227869883cf 0xcdc06988bb0809 0xf441e483410d2a))))) (q (q (q (q (w 0x1be637c8a969133 0x96c1e881e71131 0xf4437c84150142 0x176435140a18ebe) (w 0x2843af83c90a4e 0x9fa050c3c713d6 0x22ec01c41e78212 0x96e1a0878504ee)) (q (w 0x2862ba82130141 0xa6c526427f8ca2 0xeb41dd87828bb3 0x1e0c28f84c88df3) (w 0xba43c884730166 0x1d7c1e485d90df2 0x1b2c22187790d8e 0x289c3688027089e))) (q (q (w 0x96c36440b38142 0x1a9413f807f0166 0xe4c3c140b38142 0x50429b81e108e6) (w 0x250c26a84c709b6 0x1d7c14883c90d82 0xcdc37c87c906e6 0x14042ec87790d8e)) (q (w 0xd0422786cb0886 0x289c36880270d16 0x96a059c0a10166 0x2cc364827f00fe) (w 0x932059c0a10d4a 0x14744d784891496 0x96e05080b30daa 0x11b444182070419)))) (q (q (q (w 0x1b2c22786c902da 0x1474345852704b6 0x1b4401380b30daa 0x158a059c0a1144e) (w 0x44424b416d88ea 0x16da088c4fd0282 0x1764258810b0226 0x1ecc3c183210916)) (q (w 0xc84528410b8ec2 0xcb423984b2840f 0x148430382070f06 0x2a7c29d42078a3e) (w 0x1b2c10384ef0216 0x9c059868b089e 0x8640508a270da2 0xa9c307410b8166))) (q (q (w 0x63425584b311b2 0x135444187e3040a 0x1a2c07a89830856 0x28408586c908da) (w 0x1f7a050c0b309de 0x28429388f90ef2 0x2ce1a083528143 0x42e244848b1169)) (q (w 0xba4103c4750281 0x14ec26a8521124e 0x64e0c98858841b 0x50212dc48b1359) (w 0x12444bd40df81be 0x1fba10dc7ef0436 0x13ac28e878912ae 0x86c441427f88da))))))) (q (q (q (q (q (q (w 0x147c1d9853e854f 0xece4a880a08727 0x152c2a3821f10cd 0x125e18f89cc8857) (w 0x20e2255c31707f1 0x19e406f44c98a42 0x227a06fc53f08f2 0x1324174447987d2)) (q (w 0x287a264c7ef0a76 0xefc2644537872a 0x158e0d786dc8993 0x261a2dbc4e310f5) (w 0x13cc54046dd8af2 0x1f7e2b98a4e8df3 0x296241cc501124d 0x9a42f4485989fe))) (q (q (w 0x21ee1348a7e8bd3 0x86a171c55f05c5 0x13ac264421b8abe 0x1f9e13387e68993) (w 0x26a244cc26914c9 0x157c13f48bb84d2 0x222e065888a84ff 0x12ba056c55f0159)) (q (w 0x13ac06f44af8ae6 0x1576479855c81bf 0x19d20bdc57302f5 0x13bc1e281c709be) (w 0x21ea33ac219011a 0x864056487b806e 0x37e3f780de815b 0xffa0c5c0c90315)))) (q (q (q (w 0x81a46cc3e1075a 0x81e29d82e90a42 0x3c40a049278fde 0x3c606f84d50a42) (w 0x199439489a70141 0x15cc06e4957944e 0x206a06eca2712ae 0x2974360481b87c2)) (q (w 0x261e411892692af 0xaba015c02b051d 0x26a604a828f807a 0x71627782050389) (w 0x8161f582450931 0x372122c33b1181 0x1fc33244998de2 0x126451380dd0d72))) (q (q (w 0x6c63f181b081bb 0x283224cc7e10d2d 0x12343da87e18522 0xf441b848c1821e) (w 0x13ac53e853e935b 0x157c15349cd88da 0xc7c4ec42a78a3a 0x157c4cd89ae93b3)) (q (w 0x37401384990a3a 0x27ae4d686949337 0x273c50649ed8682 0x273e03f878504ee) (w 0x1a24281834f0c9a 0x18dc2594a1f81ba 0x714460814108ea 0xcdc2b98499143e))))) (q (q (q (q (w 0x9c4cd86a313da 0x28bc15b41c581ba 0x27dc1ca835304ee 0xade0e283410d46) (w 0x273231bc34113d6 0x28524cdc2770432 0x55e208898b02ae 0x87405e81e10175)) (q (w 0x93c12b8141061e 0x54c0bc849b0622 0xcdc3ef84a90302 0x15cc23684eb02ae) (w 0x1f7a0abc1e90a86 0x55c3f1833713aa 0x18dc2b982b70fe2 0x2841a081c508da))) (q (q (w 0x7163f086c082af 0x28435e89510cd1 0x78652f872d14be 0x157c0fd816d0475) (w 0x181c09c811082db 0x1af403f866883f7 0x7a4263820c856f 0xe540df8501038a)) (q (w 0xadc3c28355083a 0x9c1a087390d7a 0x7842b980dd02ae 0x7860f085731222) (w 0xade39c844f0e85 0xd042af8a2f0f4d 0x1ac422786b28c6f 0x78431b82b68fe3)))) (q (q (q (w 0x1c8a0f0c0dd004e 0xd3c4e746378f1e 0x1de432d878f8a06 0x78606e81e10c02) (w 0x2834460829102f5 0x55c28081c5098e 0x1e3c32f417b83c2 0x9c0bd87f1089e)) (q (w 0x2a2432e41e181ba 0x6640f08731074e 0x374013817b0fe2 0x78620881c482f7) (w 0x1fc1ca89f70cd1 0x10a413b878506a6 0xe9e23684eb0682 0x133c1d9827f0cd1))) (q (q (w 0x86c3c4427f874e 0x13ac13f872d0abe 0x1e2213fc17b08da 0x9fc35e855f015a) (w 0x5ec23684eb082a 0x1fc54440ad82ae 0xdba13fc199082a 0x9fc32d43a7886e)) (q (w 0x2b40bd87790e4a 0x9fc30080ac84ff 0x1f7c0c684c8815b 0x55c0bd80ad0ae6) (w 0x19a43788090815b 0x1cb42f18649018a 0x2a720bdc10d02da 0xb8c4bd830f0722)))))) (q (q (q (q (q (w 0x9fe494855f0cde 0x25ec18783910ff9 0x9fc227866f05c6 0xadc437855f1252) (w 0x13bc0d7817b0826 0x6c627781b082f7 0xb8e32e844f0cbd 0x374050817b004d)) (q (w 0x2420bdc0ad02ae 0x18f432d830f817e 0x2840bd87790bc6 0x250a0bdc157021a) (w 0x5ec03981b10fc2 0x5ee05681570a02 0x18dc05089a705c5 0x2b437880dd004e))) (q (q (w 0x13544cd40a182f6 0x28407a89c91306 0x28605681570682 0x434505833713c1) (w 0x6bc0ab80a10ae6 0x9fc437417b815a 0x6bc2778413056e 0x149c424844f02f6)) (q (w 0x2b405083ed0ae6 0x5ee0ab80dd004e 0x250c33b853706a9 0x13bc1a08a0d0522) (w 0x87428080a10ae6 0x2b408681af1416 0x250c0d8427f82ae 0x283413f829100e6)))) (q (q (q (w 0x5ec0ab80ad0a02 0x1f8c459814082f7 0x25b409141b189de 0x85c0d88109031a) (w 0x1bc41aa83950ae6 0x9c1a0817b05c6 0x3740ab80ad0142 0x5ee006827481bb)) (q (w 0xeec26a8883095e 0x3d429a89c9075a 0x2b4050857301ba 0x24043ee40a182ae) (w 0x249a056c2350a8e 0x37631e83c510ee 0x1a3a0abc0a10d21 0x6c630581bf01ce))) (q (q (w 0x85e2f5838506e1 0x19a213fc6e904a1 0xe461e483d11172 0x1ea21d9c02d06c5) (w 0x1c3a0c7c25f031e 0x140410644af94be 0x147436c876289d7 0x84c0c7453589da)) (q (w 0x18c4276822f078a 0x2f405086910d16 0x63e04880c10186 0x1a2a29bc12b07f1) (w 0x30c0c786018aea 0x19a0c7c64d0122 0x2de04f80b7134a 0x22c01e80ab8156))))) (q (q (q (q (w 0x18c42fe8093009e 0x1a2c34a80bf076e 0x2f4050818f0d22 0xeec50446778122) (w 0x63c34a46d9875a 0x14ec26b802e831f 0xbe2bb83b709da 0xbe4378c0370bd1)) (q (w 0x12fc0d4843306e6 0x4401781e90376 0x1a2404984350bfa 0x193433b8157031e) (w 0x4ce09985d4805f 0x22820abc1770281 0x117205ac15f016a 0x8d40dd89010442))) (q (q (w 0xb5c25f84b7068a 0x5de1e889ad11ea 0x63e38089a70d85 0xf14275445d8142) (w 0x25922eac45d09d7 0x19de12b80970302 0x19dc06180bf01b9 0x37608681bf01c2)) (q (w 0x37606e89a70d5d 0x1b1c36a87d91359 0x17540f480dd0d4a 0x5da06ec45d02da) (w 0x1c1c38084af0186 0x19da0bbc0a10dae 0x62c31e434d869a 0x24c04580bf007a)))) (q (q (q (w 0x5dc1e286550122 0xd140564177934e 0xf4416b89ad096e 0x1a9c35786bd0186) (w 0x10d42af81770d6a 0x5de07b87e4815b 0x2b601780ad01b9 0x151c23e8a730f69)) (q (w 0x62e1e889ad096e 0x2b4363810d11ee 0x63a056c02f01ba 0x2b605080ad09da) (w 0x14ec3ce851f1411 0x13ac1df80cd0f66 0xd340f4857301bb 0x3720c7c10d0142))) (q (q (w 0xf843c840dd8142 0x12843da434d9412 0xf24148811f080a 0x24c2198373007a) (w 0x6fc070811f897e 0xefc06e81e90376 0x9c436040dd821a 0x3bc4f9445d84ea)) (q (w 0x372250c45d0cf2 0x3760c780bd0ae6 0x63e1db85730169 0x37605080dd0d56) (w 0x38404880bd023d 0x8340f481bb037e 0xedc08685010ae6 0x37435280a10d86)))))))))) (q (q (q (q (w 0xd3206ec0ad005e 0x1b642b9887508e6 0x1b04185811f819a 0x37426384ed088e) (w 0x43428080a1015a 0x33405b40ad805e 0x14641c640b7809e 0x80206ec3d5068a)) (q (w 0xbc0568575087e 0x168c26b897c815b 0x87441f420d88e6 0x26e2d3809a869b) (w 0x2b4050818f0cad 0x62e086818a831f 0x19a221fc1a70375 0x63c32d818b02da))) (q (q (w 0x282a017c0ad005e 0x11f410e844d09ba 0xdd43bf82350522 0x2822056c50106e2) (w 0x51412b416d864e 0x26da0c7c1f1037e 0xf1450742358096 0xedc450432789da)) (q (w 0x255a2d1c3c9089b 0x242c4f145d5867e 0x249c41c867789b6 0xf1428084ed140e) (w 0x1d8e01780730db3 0x1354288893914e9 0x2d61db80b48f1f 0x1e463f7810f0159)))) (q (q (q (w 0x1eca146c28d04dd 0xf941f0889f0f22 0x43c493444d889a 0x1a542d1844c8f23) (w 0x1e7408f444d8ec6 0xefc34880a1019a 0x47e050844d0e02 0x1e3c02b823f064d)) (q (w 0xa24137405787a2 0xc9c26b8369089b 0xf142768057021e 0x30c128405780e6) (w 0xf443c880ac821f 0x47c02b802e815b 0x50433c883e80af 0x21e43f782e908ea))) (q (q (w 0xe5405684c50996 0x15c36180c307ee 0x15e050811f07a2 0x47e134826b06dd) (w 0xa241b489e30ba9 0xf1427686550b47 0x15cc34a80a10e02 0x15e02b802f00e6)) (q (w 0x111c3f7849d0a7d 0x175626b84db0f5e 0xdd43bf82fb0de1 0xbee1e8807500f6) (w 0xbec3b1c0c30129 0x15c0c5868b086a 0x57805e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32040223829836485148057604),(5,25389877416323669033009156),(6,119860593524869),(7,9664757776),(14,3136216737647807332357),(15,7674638256168252850309),(18,118761216065669),(19,66527433515093),(21,1026937276964839565),(23,1139537711398051860),(28,1153060608197492932),(40,9335043388883304874129),(43,626467482428845605996017917977),(44,1216014784571498502),(77,216060075130907),(80,16979255381),(85,557139514502124644365111459973),(86,633901773675256886482638217303),(89,50583374045252),(90,140754468741333),(91,1013395138041413765),(108,16711876821),(109,1031445275242807444),(110,572007736318550042),(111,1139548160047939758),(116,1315079681447600132),(117,1315106069726666756),(120,1139536614571491497),(128,73752887527039391577047177),(131,161631296610310),(133,1076487319165960318),(135,436884902144081945),(136,9408879933363091505321),(138,563000534983155748),(139,69827377856572),(143,6308945987),(147,218259904036963),(149,4685909891720273322016),(150,37782953708079374922121269),(152,3910998008641085620268),(153,4649056922773817245740),(156,9445804942310728138925),(158,382843355748802585),(159,15089936610131060293671),(160,12483674284),(163,563000535318634528),(165,468429893160902701),(171,105015844151468),(174,1008905279020638229),(175,1153045214430666912),(180,468430992672546863),(181,140752589430953),(182,68010121088617062100770900),(185,69218234859624297375694901),(187,1031448573777354885),(189,124809201172684),(190,135255970693295),(194,17614096561584327188230061121174118446),(197,1040424431178752087),(199,292763115857379348),(201,936844940499099784),(204,5704802357),(206,140199880695953),(210,17114800372),(213,139103321989289),(214,1842004136921817106),(216,2150185501824687082370019671310342),(219,37782916828106975730901013),(225,103366241058964),(226,1040455770078634069),(230,12148121733),(231,1121527164602957921),(233,8275485590897981956027835883208736),(237,1819488887564034066),(240,1040457419346075733),(243,8412526042313250930857),(252,274855635860936928313903366196),(253,5192928279894472853236560499785897),(254,106115557138606),(255,17181450385),(256,1153060605781156000),(257,12685058222),(258,1148555360443424943),(259,9445872510600199241902),(260,99517144924293),(262,76473561115164142496030925),(264,139101174472878),(267,1002763471823784578798152417346),(269,17114833085),(276,12953575596),(277,140200686117036),(278,1107991623152033961),(281,495453140528439366),(282,7674777876554405118097),(284,74357461319994572801384614),(285,17114325164),(286,140199880671404),(290,96218610139281),(294,1148540514217754688),(297,257522661737749244834262409248),(301,135255434215631),(302,140200685936800),(306,1081411),(311,1613956),(312,1630340),(313,1728644),(314,1859716),(316,468430992873914404),(318,1459212463857246212),(319,122106193731489567527501856),(326,15369674949),(327,114362498449417),(331,1468220762757849094),(332,1843393),(334,15436726471),(336,792728653515522181),(338,1040455773300588713),(339,17114833125),(344,9445602264933595562144),(347,9371981942711529709673),(349,1153045214564942032),(351,15053020595190753755202),(353,1679492),(355,1695876),(357,1148556458747240655),(358,1794180),(359,21104030009139818081447655068085469228),(360,136901815607429),(363,53332622811168),(369,1035953266741813272),(370,9445872495206566863053),(372,1153060608667254972),(382,38387453479846891496267846),(384,1153027620231151785),(385,17114579137),(386,563009333223759925),(391,35735805788177),(403,1153060609606721710),(405,563017030409134125),(410,923334691372802184),(417,53332421550148),(420,2150158273189152981948456065581074),(422,1126003273486450751),(430,572025878663045180),(433,990910679573102740),(435,1031443076219551892),(437,9261364524272049627284),(451,441403896880578610),(452,1842007436194955310),(453,1026875696326549525),(456,9334921749357805625368),(457,1139544861982810300),(459,12147925016),(462,4612176961917619044372),(467,4095650118955552137298),(473,8117540287062857785477),(480,1153061709319676109),(483,140750441906345),(493,9445881521099733975212),(494,311992929939422362203222278210),(505,11678351515),(519,544992186539229222),(521,15436906723),(523,54406274005577586855911476),(524,37782953708079925550268453),(528,382838957232390169),(530,17114832991),(533,2576168108166656024956687278940204),(534,129757741613220),(536,77380587570812985120686244),(537,6308945971),(543,32989308690452),(544,544996034964398118),(545,127006479278144),(549,140203236311206),(550,1745093),(553,1153061708849987756),(556,4686035998007800537120),(558,15503532164),(559,68726724976693),(560,16712106209),(561,572010485164728400),(565,1639370194458083372),(572,1148540514352070824),(573,1135037413527748780),(577,17593863905287),(578,1648378493358686254),(579,1648386740299874350),(586,140203236540623),(587,1153045214430691535),(588,1035953269896061033),(589,1144045712428351662),(592,127006412185736),(597,436900846203306001),(599,1139537713545855060),(612,1153060608197533870),(629,9445872510600937644220),(642,68725584339012),(643,1153058410180837587),(646,17181909208),(647,1148553160883421371),(653,69825297096763),(666,9445881522747256512685),(667,4685909895568966672416),(668,103915460042918),(670,382838957635182617),(672,563003286044123168),(683,140202632290473),(684,490925348289396781),(686,38387896237737305700835372),(689,117110136447109),(694,125907236135081),(704,1751936540138848260),(705,139100973138107),(706,1769950938648330244),(707,1787965337157812228),(708,1121526065091354820),(709,1751958533056086060),(710,1823994134176776196),(711,1842008532686258180),(712,117270416639039205540323372),(713,2435051291319650533380),(715,3252489),(716,3350793),(717,3350797),(718,3350799),(720,3252501),(721,604184562754875071057110278231),(722,3350805),(723,3219739),(724,3350817),(726,3219749),(727,3252517),(730,3252519),(731,1139548161390158012),(732,1769972931565568044),(733,1787960941393371154),(734,1783483730447679532),(735,1801471740275482642),(736,1819512527466643500),(737,1842030525603495980),(739,1819486138784964626),(740,14352044320389790793794),(741,14499618272979467206722),(742,14794766178158820032578),(743,140203236540585),(744,140204712960181),(746,636377653827673176175986499750),(748,15503843494),(749,140750441808032),(751,108307734503444),(752,4021840609817492029444),(753,11342758033),(754,3252551),(755,3318087),(756,3763487110841554223108),(757,14942340130748496445506),(758,15053034108739421585474),(759,14610298737421724516418),(760,3318097),(761,3318109),(762,140754602811568),(763,32039854998555396720312336),(765,1081451),(766,1376388),(767,1135026966690889852),(768,141304224088128),(769,15301902436),(771,12483698857),(773,454899300049461268),(774,14228160596),(775,837762450564874376),(776,12885983296),(777,16912515196),(781,269901155104287026273338302525),(783,125906699329705),(784,17046732926),(787,1081430),(788,15436120166),(789,1081368),(791,51682885640271),(795,8486529217774857560160),(801,4612122903329531928601),(805,544994935452770340),(810,15033466976),(817,8302034753247149424800),(821,140204444541154),(822,68726255427661),(823,140204712902837),(824,117110136520878),(825,12080676916),(826,16980287669),(827,9003033546046249164948),(828,1564844),(829,135252682432678),(830,1148555359436914878),(831,136904566620184),(832,563007134804615245),(833,17181909236),(834,68725181653069),(835,136348636741648),(839,2150098844208105591415719610859524),(846,2515281263158676100723159224303636),(852,1117012568181407864),(859,106115020226720),(864,127008761233577),(871,88255422209552704338296836),(876,9445872503452903743636),(878,136904298971296),(880,1098977826223325317),(882,122106193817082702546346028),(884,14905541226988472623148),(885,136901278269492),(886,563017029469773901),(887,8486529173794392449040),(888,3763487110841554247684),(890,16644079736),(892,125909249466501),(894,1747442840008957956),(900,1031445275444158597),(908,68723436593188),(915,554003234286264358),(921,563003284902903825),(926,1010191112170186332089059213378),(931,17114833121),(933,7674633752568625463432),(935,123616465476733269268643844),(939,463924093772251215),(940,572024229798355023),(941,103366241099909),(942,69827377741886),(943,6308946005),(944,140754468692149),(945,53330676228104),(946,16712106177),(947,135802303979668),(948,1035942277330534536),(949,977380083239649332),(950,977386680309416000),(951,119305065365528),(952,140204712829121),(953,1148557009576755388),(954,572010484829167686),(955,1139547611433017560),(956,69825498636373),(957,54432134520902),(958,69827377872990),(960,5839044627),(961,981897982156210240),(962,47834460618772),(963,69827377872958),(964,9445881522748867313852),(965,15089819494548301324294),(966,9408979022453115945148),(969,869296994006646920),(970,990910679573176468),(971,9445881522749001294014),(972,32947139744644019507281964),(973,1153060608197492924),(974,1139534415548506272),(975,139104663568468),(976,262470492037476332793191841836),(977,906210496653136089734894305340),(978,140203773083820),(979,140754603188446),(981,1139529467276443796),(982,125906229510313),(984,1153060607593390268),(985,140754468577468),(986,130857387475110),(987,130857387475113),(988,16980025492),(989,1139516821214666912),(990,69825498669118),(991,382843355748802580),(992,1153060609606820021),(993,1144045712428294318),(994,1153052360450875589),(995,572024227247915055),(996,1153060606787821737),(997,69825297309758),(998,106114214838408),(999,118761551667348),(1000,140754200461543),(1001,65289225819766613115871252),(1002,14905261974123822055442),(1003,125909249728676),(1005,274854729019115366590001463342),(1007,139103590686896),(1010,1031448573777313925),(1011,32040223973969267557703684),(1012,136901345706132),(1013,572010484829143110),(1014,9150598490336890331256),(1015,16980091054),(1016,8486529193585601749044),(1017,16980025477),(1018,69827377856604),(1019,69827377725500),(1020,436900847075991577),(1021,140753461969069),(1023,1153058410315284693),(1024,140754200477909),(1025,9445868003702574022860),(1026,140204578291884),(1027,562985691106377760),(1028,1144051209113419860),(1029,17181450400),(1030,17181450409),(1031,9445746396616225038496),(1032,17181909173),(1033,68726724984891),(1034,414377898519330836),(1035,9445868003702573760684),(1036,103912238432348),(1037,1117016417612955768),(1038,140204511707358),(1039,563017029805252677),(1040,134153036538020),(1041,140754602934447),(1042,563009331411722260),(1043,4612122914324849532953),(1044,58035080926042198874169369),(1045,563009333223923732),(1046,9408965511654300860594),(1047,15101075625),(1048,563003285440069692),(1049,141303955308668),(1050,1126021967399051474),(1051,140202498285778),(1052,15503999151),(1053,1098977826827509908),(1054,238708374114467845),(1055,1126004373065261234),(1056,1098977826559041684),(1057,108311895253074),(1058,106115489988768),(1059,563000534983155732),(1061,139649251811423),(1062,4612122915425703338009),(1063,136905708208309),(1064,16711999701),(1065,990912327162527892),(1066,136903761657952),(1067,135802303979653),(1068,1148555359906676908),(1069,16443228326),(1070,1031432078955454612),(1071,12953559214),(1072,9445881521099733999806),(1073,495453140528439334),(1074,9445881522749001416894),(1075,314470321470415540720478142508),(1076,9445872500154570481824),(1077,16980123808),(1078,9445746394416664912032),(1080,16711983320),(1081,9408956501705730130040),(1084,15503605935),(1085,3689691127350883926025),(1086,140754602934444),(1087,103366240837765),(1088,1108012517093662791),(1089,1153060609606852796),(1090,572013783364026447),(1091,140753462108336),(1092,15369609380),(1093,869298093719625883),(1094,140753327890608),(1095,1031423832416747653),(1096,16980582646),(1097,1153061709319479477),(1098,127006345150639),(1099,8301827554674377588872),(1100,32040297760945562395926534),(1101,140203236270257),(1102,8707894634869595381927),(1103,119860593524904),(1104,1153045214564942037),(1105,134155788370125),(1106,2040033),(1107,9445881518899099844780),(1108,67623992074276),(1109,136901815607460),(1110,572025878461669447),(1111,572010485097603104),(1112,9408956494009484279928),(1114,1144034165945630846),(1115,936845490254913669),(1117,262474421489161483201370275844),(1118,1148524020469465248),(1119,8043699247229109936261),(1121,563003285440167968),(1122,16912310332),(1123,8389484636),(1124,68725651243067),(1125,1117007068609519736),(1126,69827176046639),(1127,127004733988935),(1128,1098981675319459988),(1129,1153061705292939440),(1130,129757741351045),(1131,32038858743756181790359570),(1132,9445872500154771898576),(1133,14905446628856040955950),(1134,68725651284027),(1135,129757741392005),(1136,135805055565988),(1137,15101239489),(1138,3837386691975785865248),(1139,1153061707843240112),(1140,486445941273698372),(1141,101553347880813606199631905),(1142,184724061036560),(1143,168797668150216573936684183442075429158916),(1144,563003286044188704),(1145,8523702366),(1148,141295700901952),(1149,572025877991931983),(1150,9445746396616225054880),(1151,108864805675144),(1152,572024229395554336),(1153,572025876515348512),(1154,1613989),(1155,76771438557433324471173196),(1156,123709555261636),(1158,9003002017000365523125),(1159,1013431426019229760),(1161,140203236147366),(1162,123315119627687931564097602),(1163,56630687997959),(1164,4686035998007666155573),(1165,990895282853200005),(1166,269902968788186869195566759980),(1167,1837529677708247086),(1168,1148553160413692070),(1169,140750441906336),(1170,571992890025566240),(1171,1153060609204125870),(1172,140204712566957),(1173,119860593524822),(1174,9408947493957323702462),(1175,21103644601263457654040081686669410348),(1176,50583642480708),(1177,1148553159809441964),(1178,134154714316981),(1179,1819515279198765102),(1181,136354073288824),(1182,9261364528668149719208),(1183,113809185407112),(1184,38388006931716396070641746),(1185,1108012515215138985),(1186,135255434059942),(1187,140203236565190),(1188,12953534641),(1189,3837386691973973352455),(1190,8412688191693260423366),(1191,103912238317660),(1192,436895897461628953),(1193,1153045214564819104),(1194,936844940499099788),(1196,119688268305299409180672066),(1197,140204444647640),(1198,69520909356178135445545096),(1199,31435871794158843363450912),(1200,1067421839351357493),(1201,1468220762757849127),(1203,468430992672694351),(1204,292766964148019217),(1205,140753327726768),(1207,1148553160413692102),(1208,77379554463061319026475032),(1209,563017030878896181),(1210,16711876801),(1211,1153045214162182304),(1212,15436865735),(1215,1153060609606852828),(1216,1153047412648550576),(1217,139103590449316),(1218,17114800344),(1219,9445881522748867199196),(1220,9003002020299101733012),(1222,69826371084375),(1223,6457112614906776092808),(1224,17181909221),(1225,126455716839591),(1226,125906229543045),(1227,12148080789),(1228,563003285842878496),(1230,2576128491667288936085707345477676),(1231,140754200477925),(1232,17114833118),(1233,68725986992195),(1235,53330676228116),(1236,936857587297812505),(1237,120960776315013),(1238,69825498636370),(1239,1153061709118496990),(1240,1031423832282701990),(1241,1153061707440578750),(1242,8449559153044570308740),(1243,7674777876553801015432),(1244,1153061708313141438),(1245,140754602811582),(1246,88255274473445787856699396),(1247,129757741752484),(1248,9335065929974743187604),(1249,1153058410180960472),(1250,9335174021313602404500),(1251,9445746397716005126337),(1253,1153045214564942040),(1256,1153052360450580625),(1257,1153051260939149481),(1259,1099005318040944804),(1260,1013430876934627488),(1261,1013431976714764496),(1262,9224385468831423414426),(1263,562985691106394148),(1265,1022438075987951764),(1266,140751381332143),(1267,122602056712224),(1268,129757741613093),(1271,118761014722696),(1272,123709555245192),(1274,69825498636355),(1275,140204712960220),(1276,1648386740299874343),(1277,69520909356178136049647761),(1278,67),(1279,1315079681447600149),(1280,125906229428372),(1281,98967322140813),(1282,125906229469332),(1284,981901280825409620),(1285,127006345150630),(1286,5839167558),(1288,1148548762367180998),(1289,15089819494550180372486),(1291,10847153946333888954374),(1292,127008962560169),(1293,12876304794493026664514),(1294,119860593524760),(1296,563017029805056045),(1297,563000534513369133),(1298,2515281262251981731508037960171586),(1299,2072825),(1300,103907405889556),(1301,121504558719036),(1302,604179122219675351011686326332),(1304,815244452427899013),(1305,572025879535558743),(1306,563003285574426644),(1307,110016861820443817507520556),(1308,77379554472072916193575072),(1309,2040021),(1310,4685909894469454929945),(1311,130857387729065),(1312,76775497444674020832575662),(1313,130855843766437),(1314,3910970977696532979718),(1315,572010485164728352),(1316,1008926177124515936),(1317,140754468847821),(1321,262472305979671137239970709570),(1322,119687567288493311217205314),(1323,1648378493358686257),(1325,8117526774614708363397),(1326,13355376722),(1327,17114833127),(1328,436884902143983641),(1329,77380587539282838314983444),(1331,9999482905),(1332,46732801155080),(1333,9076834016644946051240),(1334,9076834016645147377832),(1335,68725584339004),(1336,9445881521099197178046),(1337,13355434071),(1339,549493036447842323),(1340,121502545084448),(1341,936845490791907473),(1342,121501739794500),(1345,46732801212441),(1346,135252682383526),(1347,68726725238869),(1349,1153061709118423233),(1351,1157564204535513140),(1352,140754468774076),(1353,1099008066954502340),(1354,127006345224358),(1356,981897982156111924),(1357,9445602263833949601952),(1358,1035947774888738918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2721077,get4 s2721077 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2721077 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c276821309d5 0x84c1e3869085f7 0xbee02b80a105f6 0xbea275c33f06e1) (w 0x1aaa02bc0570aea 0x2d60508057016a 0x1abc17dc18b0d11 0x2a3a05ac057016a)) (q (w 0x15e02b80b505f6 0xf1428f834b1069 0x147e10d87b2816b 0xf1427685a308b9) (w 0xf3c37845a380e6 0xe4a378c37106e6 0x1ed445a87ef093a 0xa7c14085d91286))) (q (q (w 0x1b642ea87ab06d2 0x297c28084ed021a 0xbc03986a3078a 0x284257805714be) (w 0xd141b8405780ae 0x2121c9c3d5053f 0x12be32985810b3e 0x12bc2c0c34706e1)) (q (w 0x2842d18656895f 0xbe02b802f0c9a 0x2a6a02bc5c3123d 0x14ec174852108ea) (w 0x11d6227873085d3 0xf041268823064d 0xba2126c7710a3a 0xba627683c50196)))) (q (q (q (w 0xc9e26884df03a1 0xe2174c21305d1 0x1cc5314039851a 0x26ba146c4ed06d2) (w 0x2f453344df87be 0xedc1bb815f1382 0x81e10882068a43 0x2712108c1090421)) (q (w 0x141e1bc84ed0a0e 0x11e229dc3c906e9 0xba4345459f87d6 0x1e9c4dd84788b47) (w 0x11e635183c10486 0x23942eac29f1449 0x27d40508527081a 0xb5c1fb83f911e6))) (q (q (w 0x2b424c869907a2 0x30c32640ad89da 0x11e41e280ad0db3 0x296a056c6970b46) (w 0x2b434a44798512 0x135c143828c815b 0x7041b4428d92fe 0x1a2414384ed0862)) (q (w 0x1e6c4bf84d708da 0x2b605683c5051a 0x2b20e0c4650851 0x1752146c3ed0c02) (w 0xb5c1fc812b8256 0x212c32680c3147a 0x284293855f0d46 0x1a6c34683ed015a))))) (q (q (q (q (w 0x32453d40ad851a 0xea650d83a8851b 0x24da218c8f30e99 0xf4429b45a3842e) (w 0x151c0b784848c03 0xcbc191889e8a8f 0x1dfe14889a8865f 0xe23c7c57513a5)) (q (w 0x15d43c7831514f2 0xf144fb403988da 0x149c47c824c8f23 0x1d42c7424d8a86) (w 0xc8c4db479b80f6 0x1e9e2af89868647 0x149c36a88f905d1 0x81c3e481e685d3))) (q (q (w 0x13b401c8575033e 0xfe41fb8315072a 0x2b43288391036a 0x193c2b1862a8073) (w 0x21aa103c0ad03cf 0x19441038039017a 0x81e10d87728073 0xa1c157421b89da)) (q (w 0xfdc1ca821a8723 0xfe432985d48f53 0x19a429b82d707ee 0x198405085270f52) (w 0x12ec1b684388bab 0xf4421286688f53 0x6425745d58baa 0x86a257c1bb0372)))) (q (q (q (w 0x92c25747ab878a 0x10cc1ba87cb052a 0x193c32f87ab0cd2 0xe42ea80a1005e) (w 0xf4410d86688073 0xe61e286750072 0x2541a3807b0b25 0xa5408f83710122)) (q (w 0x1ec477421b86ea 0x47c1b88091068a 0xba2125c2d707ee 0xfe41fb82d70256) (w 0x149c050811f0862 0x34139412b849a 0x77c1f484e1049b 0x154c3cb84910282))) (q (q (w 0x104c087821d10ca 0x1dcc4fb853503d2 0xbc276855f0782 0x77e27f851d0072) (w 0xdd418b80370495 0x86e1fc821b012a 0x4ac1fb839503bd 0xdc1a3800a83bf)) (q (w 0x2441b883750026 0x1632125c11f012a 0x10c410d42e9907a 0x92a10dc5270072) (w 0xe40ef821b0142 0x263411084848437 0x85c3118a250f7a 0x1cec0ef87430c02)))))) (q (q (q (q (q (w 0xfe41fb82d70436 0x284293812b023e 0x1d43a7412b805e 0x4aa0efc09100f6) (w 0x27e421e4217884a 0x77c25d836d0f52 0x77e2e582bf0c3a 0x8fc249805f02fd)) (q (w 0x1ce40788109031a 0xb7c05a88b511d2 0x2b41fd839505b6 0xb4c09583d10792) (w 0x3c6143895c816b 0x68402580c90e72 0xb6416a864911d2 0x77c05a83150632))) (q (q (w 0x2b410b874d0df6 0xf2c1e783d1005e 0x1af205ac0390256 0xf441e480b51342) (w 0x26843a140b58256 0x4ac1e483d1016a 0x1eea05ac675005e 0x912095c0bd0426)) (q (w 0x22c308417f817a 0x18d41e2817f00a2 0x30c05e80ad0256 0xe601c80b50182) (w 0xea4258847d1319 0xfe41fb82d7062a 0x1461e885370862 0xd144c684370fd5)))) (q (q (q (w 0x1b2c22786c8816b 0xf4408f80508257 0x1dc443582b7017a 0x149c095819f0aea) (w 0x14601c80ad0142 0x8a40e882111521 0xe9c4c6411f8aea 0xb5c1d4417f868a)) (q (w 0xf4429b81df87ee 0xf1412280de8423 0x84405e80c10c6a 0x1e4436a83d102fe) (w 0x1afc36686cb0ca2 0x133c26a84dd023e 0x11b4143856d0852 0x13b4050852700a2))) (q (q (w 0x1172028c039015a 0x2b4028802f0ac6 0x5fc11085a280a3 0xb5c10887bd131a) (w 0x180447989f5147a 0x149c3d582b707a2 0xe417180c30142 0x1cc514403980a2)) (q (w 0x135427689e30a7e 0x237c13a842880a3 0xe423684ed050e 0xe633a802f015a) (w 0x2a52028c0e100a1 0x1a52056c793044e 0x13ac29040df8072 0x47e1db88a10792))))) (q (q (q (q (w 0x832108c0d30d15 0x8361bb83b709da 0x15cc24b88d9113d 0x86e46c8a1c842f) (w 0xddc19b820d042d 0x5a206fc0df076e 0xd2c41b4217897a 0x92e069815e844f)) (q (w 0x86a16ac0390cb5 0x8341bb8337092e 0x83616a8573076e 0x86e190832d0019) (w 0xd2c10d8a5d055d 0x22c1b48289067e 0x13b432a80490512 0x47a01cc3c50072))) (q (q (w 0x83406f80390ae6 0x37e14a83748073 0x2ea08fc3e11539 0x100205dc309061a) (w 0x1404542420d817a 0x4e40a042d5821a 0x148c2928839088a 0x122444d8a7109aa)) (q (w 0x14c209cc2310ad6 0x25cc3664231873e 0x15f44e3430d8d6a 0xd1e2bc872a8633) (w 0xea64b382f50ef5 0x20fa1e0c51312e5 0x272a200c4cd09a6 0x28435643ad875a)))) (q (q (q (w 0xe434844138d56 0x10c61ef8a8a884b 0x1a42242c2010d3d 0x1ddc1bc82018402) (w 0x12162bb848509f6 0x1212100c5770401 0x1a4c06982010072 0x28434942018356)) (q (w 0x6ae0d58201090b 0x2822100c4850d21 0x89a242c92b0142 0x4c04842278762) (w 0x7b44ce4013812a 0x23742de449183ea 0xa1c3bf4497828e 0x13861cc82be895f))) (q (q (w 0x24041e88a3d05ae 0x16e42e982250a26 0x10f2112c0c30b86 0x148604a8035006e) (w 0x1b1229ac1830bed 0x25842164537804e 0x6fc0dd80e10972 0xb84520453f83e6)) (q (w 0xe438042e18582 0xe420945778142 0x15e44e144138d5a 0x175616f8a528b47) (w 0x19d628e855f1105 0x203a3b8c2f90f41 0x258c21c4777876a 0xeac201477b8876))))))) (q (q (q (q (q (q (w 0xe4e1c983a48f27 0x24a2f9c5f300fe 0x7a430f47a9806a 0x13d41ca890c8f57) (w 0x1ed60d7882c8f5f 0x148c29281fb1421 0x15a44d7848909aa 0x1eee27a898883f7)) (q (w 0x94a2c2c0750b09 0x257a129c40d02d2 0x1c3a3e4c40d02d2 0x1f663a987cb9476) (w 0xeca3eec0d312ed 0x15ec4cf43b38062 0xec400647e189f6 0x52412b47e38786))) (q (q (w 0x3cc31047fd829e 0x1a8a416c6a3101f 0x5840a0883d81de 0x163405485c1013a) (w 0x1d340088029005a 0x6a404880bd0df6 0xdc0df81f7034e 0x1d540de84bf06e6)) (q (w 0x1af404980e10072 0x1a8a04ec6210e3e 0x32c054883d1116 0x27403986210052) (w 0x4542f6852e813b 0x6a43a78742907b 0xdcc17c883d1072 0x12fc21989e310be)))) (q (q (q (w 0x4540dc83950972 0x1bec0088031005a 0x1c7c01c875501c2 0x20b404e81e90d7a) (w 0x276310870f0fb2 0xfda41cc0cb1089 0x203c35e473d8e7a 0x17142418186901f)) (q (w 0x5942e085b90b1a 0x241a41ec25704a2 0x10cc1b982f90706 0x1ec41e88458186) (w 0x6a40d381bf022a 0x1d34351880f03e6 0xe43aa80e10df6 0x119c25f86d50e3e))) (q (q (w 0x1c3c01c875508d2 0x1bee3ec809d0e3e 0x4ca407c4bf1089 0x1ff412b825102ca) (w 0x69c08a82df101e 0x1a8c07a86bd03e6 0x3843a686fb0e72 0x1c7c38780390eaa)) (q (w 0x1bee3ec809d0daa 0x7a435e84f51269 0x12e437d852f12e6 0x1c7c38780390eaa) (w 0x1bee3ec809d0daa 0x1bec4ef882d0d79 0x1b5401c875501c2 0x1c3c3ec871f013a))))) (q (q (q (q (w 0x107439c409d8cd2 0x1e1413b81bf0a7e 0x7cc03f8753004e 0x1bee27289d6883b) (w 0x198a39cc3b106c9 0x15a447346638772 0xe7c34283fa8fb3 0x20b623b896a901f)) (q (w 0x2a623ffc56f0ffd 0x2032192c3250662 0x205a198c6b90af6 0x83e42f820f091a) (w 0x2036491819110bd 0x1d72198c3310d11 0x22041b7484587a2 0xcb44c048498efa))) (q (q (w 0x21ae2378a9290cb 0x1af2437c0c1012d 0x2a4a43ac5cf0316 0x6c3f3487788e2) (w 0x22061a983550037 0xbba01dc03b1489 0xcec4e8405580aa 0x1bac20986b89107)) (q (w 0x151c2a5488b8a4e 0x226e06182568a8f 0x75429681f90ef9 0x756289875d0fee) (w 0x12b4259856b0935 0xd041e5888083f3 0x4a428d8a369103 0xed454c48b38a26)))) (q (q (q (w 0x1e840fa82229173 0x152c3be816f0a36 0x175e2f585d70a26 0x20d2460c57d0eed) (w 0x217c12c48358762 0x1f243fe87a091b3 0x1e9442c48df91d2 0x22e61d588b88f4b)) (q (w 0x181a2c2c07b0b09 0x154625885510a4a 0x55a179c2f30751 0x1fa20a9c1dd02a6) (w 0x55e079810d1462 0x77626384c31241 0x17fa13ec01704f9 0x1b5a1d4c9d907c2))) (q (q (w 0x17f2473c6f70072 0x104437c88ef88ba 0x23de044803291eb 0x196247cc0390d25) (w 0x1a42483c6570142 0x1ab2485c693004e 0x243635586b9004e 0x244638580a10e35)) (q (w 0x1f6a177ca0305dd 0x15240b382ff0706 0x149c462824f0a96 0x1fdc289897305be) (w 0xa1c43b424f83e6 0xa044f7487789e2 0x59416c87a0923f 0x237412b82510a66)))))) (q (q (q (q (q (w 0x14940884921828e 0x27e4119411189aa 0x5bc3be4525881e 0x148c21849238eba) (w 0x141e2b885068863 0x24f23ffc4e30ffd 0xd2c41a4935898a 0x4e627f8138906b)) (q (w 0xb8202bc45700ad 0x4bc29a42e185ce 0x231c24b412f830a 0xb9e2278520830b) (w 0x248224bc8f30bad 0x113c39b4521918e 0x21ec50645358e82 0xd041aa82db0126))) (q (q (w 0xbe43f345d78f0a 0x28342eb875f0006 0x199c03f86ba8baf 0x177e2ef853e90f7) (w 0x5cc18248f380fe 0x5ce0f9827706a2 0xbbe23782ef1111 0xd4605081e10d41)) (q (w 0xd4c1aa88c70035 0x172430a84508037 0xc3622a830c88a3 0xe5418c89fd08a2) (w 0xf241ea83d70036 0xd4428986ed1092 0x9c1a088f50a02 0x104421a8415066e)))) (q (q (q (w 0x6c1ca831886a3 0x11461a083c907aa 0x1e1230ac28310d5 0xe001806f0fce) (w 0x75e0ed81d70f45 0x187426080030b7e 0x17342e585eb024e 0x186c49841db8bde)) (q (w 0xae41cd8a6f150e 0x9c44a342b98682 0x1a8a2dfc8b5001a 0x78420885bf092a) (w 0xef4177449586a2 0x1254141861509e6 0x137a177c1e1066e 0xaea24ac5690a46))) (q (q (w 0x1a8a15dc3af07c2 0x7841a882ef092a 0x2f453e840483c3 0x10b413b868b04aa) (w 0x22340c0819702a2 0x155410e823b08e2 0x13fc218852307be 0xd4619b82ef8ad2)) (q (w 0x20403c88bb1419 0x1bb40398a050c9e 0x19a433085130f0a 0xd4433382770702) (w 0xb3203cc0a10682 0x283414882af0092 0x197c326833700f2 0x75c0d6407983c2))))) (q (q (q (q (w 0x1b2c26088f30006 0x17ac22881270c3a 0xdc415f85ef0b96 0x1d0c28986ed11f6) (w 0xcdc1a0873b0dce 0x1e41c081e1082a 0x219c2488590835b 0x75e24084570b92)) (q (w 0x1a6c35a87ab1189 0x17ac0eb86e486a3 0x2814421842c83af 0x914520443181ea) (w 0x125621886330342 0x1a242fe80fd11a9 0x11943fe80bd092a 0x75c0fa8969022e))) (q (q (w 0x105405088f306a2 0xd0447d85130dda 0x7a4232811686a3 0xd5a218c61f0862) (w 0x10c4352807f0bae 0x27f41a886cd0d16 0xb240f0833708a2 0x1bb447d8079035a)) (q (w 0xd0420a83810a26 0xe9e1d3877c892b 0x6b41a08027092a 0xd5c1d185d6835b) (w 0x1af4502807306aa 0xf2418c86d5083a 0xd0428183af0ebe 0x1e41c08415066e)))) (q (q (q (w 0x1e60d6874d0d46 0x184c024828b055d 0x28403c86a1053a 0xbbc16481e1066e) (w 0x114a03cc3370682 0x123c2ff82830ada 0x19ea0d6c4ff0aa2 0x15b430381130476)) (q (w 0x17fc141888910ca 0x15a427f81ad07c6 0xf540bf4113866e 0x1cc502887a82ff) (w 0x6b4442869c835b 0xfb4089875502fe 0x1bdc3a480790682 0x9c0f087410d42))) (q (q (w 0x68411a41138142 0x6b60fa896882ff 0x65c0a88889113d 0x11c43fd888d091e) (w 0x1af211ac87d066e 0x2fc20e82570f56 0x6040cf86490daa 0x44c28188871106)) (q (w 0x10743d686bc8507 0x5ac36a42c98a06 0x22d20b5c1130592 0xbbe0c6849310ca) (w 0xd5e23881971119 0x19a40b582ef0505 0x8d20b5c0790d46 0x1e603c816b07ce)))))))) (q (q (q (q (q (q (q (w 0x1af40c681091361 0x19a436a841d0592 0x1e42b4857d0d46 0x18ca03cc1130a06) (w 0x75c0bf81f512d2 0x23cc35380cd06a2 0x23ec2a181e1066e 0x105415c85130dda)) (q (w 0x44c03c83a70862 0x1e120b5c0270682 0x5ac352807f0bae 0xc3420a82b90dda) (w 0xd0408985130862 0x245c509416b80f2 0x5ac328864f0bbe 0x1bb447d89fd057e))) (q (q (w 0x10c418684150572 0x44c03c85130682 0x1b2c47986b282d7 0xd04218816b0cbe) (w 0x5ae089807903c2 0x197c37388f303b5 0x1bb420a82b90e76 0x76e1a088fb0a26)) (q (w 0x11c07e804f11ed 0x25a431885fd0516 0x23cc0eb868903ea 0xe9c326869b0d1a) (w 0x9c0b5868b03b6 0x144c37688fb03c2 0xd0420a80790572 0x11441b840478226)))) (q (q (q (w 0x144c37688fb008e 0x105419b834100f2 0x20bc24c40478226 0xa3a03cc047004e) (w 0xa443c2809304ee 0x12c37740fd941a 0x12643bf82af017e 0x83404a41138522)) (q (w 0xaa0b5c03d0552 0x684122806d05c2 0x2fc20286ef0ad2 0xae24c8337017a) (w 0x1e2c2f48475057d 0x5ac0158095006e 0xd4c1ca839b0746 0x1f403b811304ee))) (q (q (w 0x9a417c83c901fa 0xd041a78a0d0ebe 0x14d403c812b066e 0xae01380a1008e) (w 0x2a1c15c841b1261 0xb8a036c0270736 0xae01380470056 0x93c4b984690dd1)) (q (w 0x4289808300f3 0x19a432885a1000e 0xc644ac85eb1132 0x1d7c1e482f903f6) (w 0xac21a8337141a 0x19b403686610ca6 0x28433380470cba 0x144c03c4083872a))))) (q (q (q (q (w 0x44e1f381fa80f3 0x18402180371419 0x1e1c12a8171018e 0x124402686e9119a) (w 0xc6408b865103ea 0x1e142cb827b0836 0xcdc1ca808312b2 0x16a42cd85eb0a26)) (q (w 0xc6c1b883c9057e 0x194c33085cb0bf2 0x11c32e866d00da 0xac089866911f6) (w 0xfb41a080a10cce 0x44c3348941004e 0xd0405086670cba 0x10e0158047004e))) (q (q (w 0x1932030c9410035 0x1f1440140438086 0x31e15d810a8107 0x83c05781e504bd) (w 0xbb4175814101ae 0x221c24680c708ee 0xcdc050819f0966 0x2502057c02b008e)) (q (w 0xf242288319072a 0x144c47d86ed06e2 0x284013882f0d42 0x171a063c3370682) (w 0x144c08b897303da 0x53421087d481af 0x35c295846b0292 0x49c30b84c10006)))) (q (q (q (w 0x1cc44ac85c90bd6 0x144c37680610d92 0x9c1a0806d11f6 0x1f5403780fc8007) (w 0x1114027827080df 0x13044cb840b0162 0x95405f863100de 0x1e8c23e8a5703d2)) (q (w 0x140419586e90f0e 0x33430e80790d12 0x1a6c34585cb0bd6 0x1841ca89fd0006) (w 0x1b428988fb0dda 0x9c1a080a10d42 0xac21a8047066e 0x712058c0c70086))) (q (q (w 0x144c1a084c10816 0x1bc52b878681af 0x17ac30e80790dd2 0xd0447d806d0b96) (w 0x1be289832b0cda 0xc343c3821d05a9 0x144c06b806f08ae 0x131c420406f886a)) (q (w 0x1e628086c11286 0xa44039807f0d4a 0x27f40378a0d01fa 0x31c021802b066e) (w 0x82422e406f8162 0x1bc07e807310f6 0x10c01583370142 0x1b8c001406f8162)))))) (q (q (q (q (q (w 0x284063806f0e6e 0x10c0158435008e 0x20140ba84468007 0x26ba023c4fd09aa) (w 0x15a43ec804707ce 0x1be01583370912 0x107436a857d015d 0x1d5433c82d50d7a)) (q (w 0x284281806f0d46 0x1be00180430056 0x107435e80ed0239 0x65c086882f0daa) (w 0x28428186a30eaa 0x1bc00180430056 0x12242b487fa8007 0xcdc015806f0006))) (q (q (w 0xafc1ea85468007 0x14c2015c9150c4a 0x1c0a037c5150706 0xc36240af8142) (w 0x1c12058c6d10d86 0x100a06bc0a10072 0xde41df88fd023e 0x1c1406b873f0ae2)) (q (w 0x2a7207ec7150142 0x3f41fe83ad063e 0x1cfc1bc857105ca 0x1c54050870501ae) (w 0x16dc266880081fb 0x15c407e8409014a 0x35c39f8379077e 0x141c38a80a10e0a)))) (q (q (q (w 0x28406b87050e7e 0xbe445640fd8e2a 0xbdc17a877c8217 0x47e21286a08227) (w 0x1432093c3e10f25 0x5ae1be83ed068e 0x27720b8c3b91355 0x304323409f813e)) (q (w 0x75e02482a0838b 0x5ae0b580030ea1 0x76e0b587790e55 0xd043a786f10129) (w 0x1d7c1e783cb03a6 0x1d24048807d00ee 0x5ac39583410dee 0x3040ff864683a7))) (q (q (w 0x1cac0e980c30da6 0x30c369856b02d6 0x5ae0b5872b03a6 0x199c0b581db0ea9) (w 0x74e07b812482d7 0x15520edc8790405 0x36a0f0c52307d2 0x113c47441e58762)) (q (w 0x2b608680ac83f7 0x1ae43b584e712b5 0x9dc46f41ff8d56 0x1dfc39986b10fe2) (w 0x1c3c08041095e 0x24404a8013010e 0xc5446e86ab0d6a 0x1a9c1fb82f50796))))) (q (q (q (q (w 0x166421a80c307f6 0x3240bf42098b4a 0xb4c3998a990c66 0x19f426a8874841b) (w 0x82453086b3043a 0x89c10682bf025e 0xf2417a83cb062a 0x1ad446e83f707f6)) (q (w 0x1a2435580c30d4e 0x29cc225412f8d5a 0x4c2c74209821a 0x1a9c10486b301be) (w 0x1a241f785810186 0x204c220891c841b 0x60c2e18487020e 0x6b402680630492))) (q (q (w 0x21c00380590082 0x150c04a80910026 0x16d42d0859707e2 0xafc2cd859d14aa) (w 0xe641e785eb0c46 0x193c35a83a10d4e 0x1a241e485570d4a 0x222c35d86ad03fe)) (q (w 0x32407886b0800f 0x18cc220804b0676 0x1e840c1816702c6 0x9440c081f503da) (w 0x1a9c35a800704aa 0xfc41d0839903fe 0x1ab42ab86a5079e 0x1aec34483c90d56)))) (q (q (q (w 0x19f2003c4351116 0x90c35985cf09aa 0x1e34483c9000e 0x1a9c35a820d057d) (w 0x222c35d83a10732 0xa4c1ba404d8d5a 0xfe4359804d00b3 0x1ab4344864f0412)) (q (w 0x11a40a58116809b 0xf441cc81d480c7 0x3c61e88922810f 0x228209fc13f0c49) (w 0x172437e414b8ad2 0x7fe06188c283ab 0x7840cb882d1531 0x13dc2b289bb114e))) (q (q (w 0x8360be8a6a8413 0x1f5a107c0cd10d9 0x8d626d89b50046 0x1bac4c284590d79) (w 0x140c19886a50186 0x36435588a50d5e 0xe7c05942498d5a 0x926124864e8167)) (q (w 0x1bac19884170d49 0x140c3b588a50d5e 0x90c104425f8492 0x116435e825f0792) (w 0x1ab432780c30d12 0x229435782490ed6 0x1bac28183310d4a 0x9263fe81168413))))))) (q (q (q (q (q (q (w 0xb5c1128399092e 0x3c4480875d07ee 0xf4428980c31206 0x97e17d86bc844b) (w 0xdd2125c57d0495 0xbc35d82698216 0xcfc1b0427b87ae 0x19cc1b983770512)) (q (w 0xc35586c10522 0x109a141c2090d72 0x4429680e905b6 0x267433985af08ce) (w 0x1ad410f82210b7a 0x3a6289832b0d4e 0x33404f83250cc5 0xf2414184d509b6))) (q (q (w 0x9ec358832b0aba 0x82435c80030d56 0x1aec28984350d4a 0x12ec1b9428f805e) (w 0xa4423e854901d2 0xa3c26386c1088e 0x10d4358832b0aba 0x43413d85130a02)) (q (w 0x3a6352802f0d76 0x3a427884110505 0x82435c80030d56 0x3a63578689105e) (w 0x122c14d87b70d11 0xc35580e91172 0x97c10486b90d5e 0x183a074c6ad0d7a)))) (q (q (q (w 0x4dc33980ef0092 0xdd43564137821a 0x21643db83c90522 0x122407481370222) (w 0x1aba074c68901d2 0x1a9c35a8003044a 0x193c35682090d72 0x21f2088c88b0d76)) (q (w 0x4de2b483e706ae 0xf7454385e10685 0xbd4048888100fa 0x7fc1cf880f028e) (w 0x4dc35780c311e2 0x1a2435d81110d7a 0x1ad43f8844f1116 0x193c07486b30d4e))) (q (q (w 0xd3c48682090d72 0x33433141118412 0x97e1bb8170826f 0x9ee08886ab0ce6) (w 0x9ec35782250c9d 0x1ad435684130d76 0x89610486b90d4e 0x1ae4445812f0d75)) (q (w 0x1abc08886bd0412 0x4bc1f78006825f 0x44411286bd0c9e 0x1341fb40078d5e) (w 0x1abc32780c3000e 0xfea003c2250d7a 0xee40a5404d8a42 0x1e13d80068223))))) (q (q (q (q (w 0xe841fa82d90a59 0xcec0258390825f 0x1a2412e86bc8297 0x1c06586a48413) (w 0x9762ba82b0844b 0x82213dc0110ce5 0xafc1b784b70eb2 0x160413d858f1176)) (q (w 0x1acc35386b501be 0x89400386a501d2 0x222c35d83990742 0xf4418186bc81d3) (w 0x1c35280e90792 0x144440c88bc81d3 0x15ac4998a8b0336 0xf241e886bd09fe))) (q (q (w 0x1aec11280070d4a 0x125a0cdc0e91116 0x144c0978531010e 0x1c35386b50226) (w 0x8241fa888b0d76 0x1c35280e90336 0x74a074c6ad044a 0x20bc352419b8092)) (q (w 0x3a43578689000e 0x3a61f38136800f 0x24aa0e9c2db103d 0x2ba104c3df07c6) (w 0x78c0a040af8072 0x8961d8885283c7 0x9ee38e816b0e19 0x15ec406857b0bb5)))) (q (q (q (w 0x131c15242838196 0x27e1f0809e851f 0x1782150c3b90805 0xed43ca42b185ba) (w 0xafc52a84aa8573 0xb660d48a768593 0x216a16dc21d0eb9 0x126c25842e18212)) (q (w 0xbb6001869085cb 0xc34942ef8d26 0x124056876885ef 0x1962056c2850582) (w 0xbee32b80438086 0x2b619b80ad05dd 0x2b605683b50495 0xeac1b1802113e1))) (q (q (w 0x1f741448377001a 0x2052125c57d06ee 0xc387430380fe 0x66c23d43198e3e) (w 0x6ac0cf888d03ae 0x2b412582ef0afa 0x119413b89e8815b 0x20bc17b860c83af)) (q (w 0x24ac0018a088497 0x9bc138890884ef 0x2b6056824b06ee 0x1c12125c3770571) (w 0x6fa15cc7150006 0x7dc08b82ef829a 0xc6e06586b685ef 0x29b218fc007033e)))))) (q (q (q (q (q (w 0xc6c0c889490802 0x23d4105c22f0416 0x82c0034325800e 0x252449a883e8417) (w 0x7f411781af0636 0xc7c192820b10f2 0x88a0fec007035e 0xecc139420b9166)) (q (w 0x36a18dc4f506ca 0x35c38a431f872a 0xcc62bb8710864b 0x8bc065858304b9) (w 0x2be057871284bb 0x9f2109c21304b9 0x976325827905ba 0x1d7213ec3a1059d))) (q (q (w 0xb3e1e880f10262 0x21c21a1c1eb0a79 0x264424f86a1054a 0xa921a3c411039e) (w 0xa962088991093e 0x272145c28b04dd 0x162437d84650782 0x209c208866b0516)) (q (w 0xa9432688f5000e 0xa2e1a38411039e 0x21c21a3c1f30229 0x21c2145ca270516) (w 0x73c34582a5854a 0x73e3f0828b0822 0x139442a85a30d29 0xa9451f41cf839e)))) (q (q (q (w 0x7d42e141cf839e 0xa9610181c68517 0x574187435180e6 0x1c0431e81b50cb6) (w 0x1a5408688510bc6 0x25d40cf828e82bb 0x1a540ae86c70eca 0x1a540ab865482bb)) (q (w 0x320aec15d000e 0x572147c3bd075e 0x132c11c415d914a 0x434341850d098e) (w 0x1de4362423989f2 0x1b12187c8270daa 0xd5e413807f146a 0x1c141864d0d22))) (q (q (w 0x9ec0ae82391022 0x8e63e884e309ce 0x1c16881af03b5 0x5742b2830f0c22) (w 0x8e42bd856f0da6 0x28ec11c857b0d86 0xb4611c857b0ca2 0x189a187c0890c19)) (q (w 0x71a1b8c7790112 0x76e1b881af03b6 0x6bc44a830f0549 0x76c37f83d105b6) (w 0x15bc0ae885104f6 0x1d441e41db8472 0x190c10f809100f6 0x1b5c38180c30656))))) (q (q (q (q (w 0x7cc28986570e0e 0x144c0f98231054b 0x15bc0ae81cf04f6 0x76c00382d10472) (w 0x246416841db90a2 0x139c32b84e9000e 0x15bc13d81db02ba 0xb6e11c81db09ce)) (q (w 0xb6c13d83570549 0x76c27484e7000e 0x15bc0ae81cf05a2 0x1c3a0e7c2390af6) (w 0x1c0ae882701b2 0x1b5441984f9109e 0x8e42bd8565039e 0x8e42b281cf0cd2))) (q (q (w 0x8e42b281cf1012 0x1c0ab862081b3 0x19a435180d9104e 0x15940e788330daa) (w 0x3660ae82390af6 0x55e0508a3502d5 0x1ce20aec3cb053d 0x1fec11d41cf8696)) (q (w 0x1b0c05086c483b7 0xa7e41386fe8473 0xa960fb85590a5d 0x5e409a847b1119) (w 0xcdc4a688030f86 0xb6e1a083a685a3 0x18d444182450935 0x28e2122c0bd0182)))) (q (q (q (w 0x91c10881271182 0xd5e0c0828c8423 0x1a1b8c3cf07e9 0x32c40543798f5e) (w 0xe6e35183918ad6 0x31c34883770421 0x1a7c2be839b0d26 0x185c10540c78506)) (q (w 0x172c2e4844f0ba6 0xfdc16b83990fb6 0x8463ae80f11466 0x30431881a30519) (w 0x1d7c08f82110747 0x1a3432686931096 0x1a542a182470d36 0xe6c141869f018e))) (q (q (w 0x182108c32105e2 0xe7c28986ed00da 0x22cc073871880c3 0x37c111858f03fa) (w 0xafc3ed85d30c2e 0x1a6c34685cb0b92 0x4bc3ae8581048e 0x3c451983d10a26)) (q (w 0xa0c34f8027023e 0x76416743a78736 0xe6406e8a210fee 0x47c28983a7010e) (w 0x1a7c123869b004e 0x1a4c043c39b0506 0x31c34a821105e2 0x1a84085806081bb))))))))) (q (q (q (q (q (q (q (q (w 0x80401387750682 0x31c34a834f0d26 0x1861cd82830d3e 0x3c4097851b0f41) (w 0x1a6c34686931096 0x14b4298814f0a86 0x31c34a839b0a26 0x846060864c83b3)) (q (w 0x5bc2dc85f911da 0x1df41fb83f50a36 0x53c34d83cd0f7a 0x31c34a852d0a62) (w 0xfd20a7c39b0a26 0x53c0ec811307a6 0x53e1cd80c70d2a 0x1a5419683a30c99))) (q (q (w 0x22c2fe416f818e 0x5bc44f822503b3 0x32c030869101ba 0xcec108863081bb) (w 0x14bc0c88465095a 0x11f406e81e910be 0x144c1e989010efa 0x37606386950736)) (q (w 0x21c2a3844f0415 0x1a4c425875d01e2 0x1a7c2898543048e 0x187430b839b0506) (w 0x3742e585c90ba6 0x1a340a783990742 0x21e06386950d36 0x184043811f0d25)))) (q (q (q (w 0x1ba2030c2830d3e 0xbb434f40878492 0x1a2a063c37d06ee 0x53e03080dd8db2) (w 0x7cc046c08d000d 0xdec3e7416f8d16 0x22ec1b9419183b2 0xd544cc807d00ee)) (q (w 0x1a2c34d864d0186 0x36434c82d30506 0x1a44350839f0682 0x1a4a0c8c6930322) (w 0x7cc423415782ae 0x1a2c0618a6683b3 0x92105c64d0506 0x1fe4326402586f6))) (q (q (w 0xc2401285fc8423 0x6441c7889f060e 0xd94268850a804b 0xfda112c37b09ce) (w 0x9411242498732 0x84434540258416 0x1a441cf83c90506 0x17f2012c6a1004a)) (q (w 0x1a441ca837b1356 0x372112c6a1073e 0x119c29940dd8506 0x212c291855a859f) (w 0xd441fb823f02fa 0x55c41484e9035e 0x55e27d864d0506 0x55c34884e7039d))))) (q (q (q (q (w 0xdec0ab869085a7 0x26ea0abc89f05a6 0x123c2b2832103b6 0x3740ab83f71096) (w 0x6441058025044a 0x15944dd40258d42 0x13ec2bc880081bb 0x64612181e082af)) (q (w 0x76e3a480390e0d 0x22a204dc09b0b29 0x1ff412b8973028a 0x25543f7414583e2) (w 0xaec50487b300a6 0x34419e85730f3a 0xccc0b64053877e 0x5b610a800681a3))) (q (q (w 0x1a07cc0f9000d 0x72400340ed81da 0x7360e680068393 0x1a0e3c1c7000d) (w 0x70c00341cb8396 0x82e3ad80068387 0x1a044c089000d 0x13a4003408f811e)) (q (w 0x8962778006842b 0x1a169c4f5000d 0x3cc00342ed89e6 0x6be0d7800681e7) (w 0x1a07ac0f5000d 0x6d407f40fb81f6 0x40e0da810281ff 0x1a10cc219000d)))) (q (q (q (w 0x208400343078f72 0xcf645580068667 0x1a1a8c7f3000d 0x1fa400342038406) (w 0xdce42b800686cb 0x1a1d1c87f000d 0x224c00343a79076 0xece4478006875b)) (q (w 0x1a080c101000d 0x24a400343bd8cde 0xf4e46880068783 0x1a1f0c671000d) (w 0x265400343e38f82 0xfbe2e8800687d3 0x1a1feca05000d 0x67400344019402))) (q (q (w 0x100e3b08006833b 0x1a202c563000d 0x21740034397872e 0x8f611e80068817) (w 0x1a209c61f000d 0x1be400344178ece 0xb5616a8006883b 0x1a017c1b5005d)) (q (w 0x6d450144218f6a 0x109e3dd8006884b 0x1a186c1b50619 0x6d411a407980f2) (w 0x8d63708006836b 0x1a218c479000d 0xc6c003430f861e 0x1c2c06c8704800f)))))) (q (q (q (q (q (w 0x20400e81be8637 0xc6c0508714803b 0xc6e34087a08103 0x254a0f6c1ed0515) (w 0x14e41d1428b819a 0xb5433c84a108ba 0x2840b54451821a 0xed41d5878282d7)) (q (w 0x130c26981c88757 0x114e0f48838876b 0x11aa22ec15b01fd 0x7cc298897305be) (w 0x11d648087a088d7 0xad223bc0f50859 0x5cc41842b58436 0x5ce1cf81d903e6))) (q (q (w 0xcc223cc4b90a5d 0x6d41b343b7876e 0x8614380490042 0x6d616086150539) (w 0x13c41b0870904e5 0x3043e94361850e 0x1954156833b001e 0xd9c03982710c56)) (q (w 0xd841dc839504e6 0x8415a42ad850e 0xa1c1b083b1055a 0x93420e82c68043) (w 0x1f3c1b381cf09b6 0x8601084f1011a 0x109a0e7c14f07f5 0x89c42542ad811a)))) (q (q (q (w 0x53e18a814f07f2 0x5ec3eb845d0851 0xa1c278814f0436 0xde20a7c321065a) (w 0x53c156821b04e6 0xc5414381cf072a 0x841518a18829f 0xf1c36241cf829e)) (q (w 0x91432842a387a2 0xa8c1fc80bd04c6 0x12942a18321062a 0x7a428989730946) (w 0x3d40e78465022e 0xbdc13e4245829e 0x278c06080730c82 0xf44519839507f2))) (q (q (w 0x279c41a426388c6 0x1c64131863b0182 0x1cc17b426389aa 0x28cc1d8827d13c6) (w 0x98c32c865f08c6 0x914214817b0e32 0xcb419d831509e2 0x27f40e782870642)) (q (w 0x73e0a780f501c2 0x45608a8073063d 0x91614381f30a7e 0x1e0a08ac115037d) (w 0x8dc1804263906e 0xec413142378ad6 0x4540f482370f06 0x384190832d048a))))) (q (q (q (q (w 0x73c04e814f01ea 0x8ec2a941cf869e 0x98e2528124846f 0x53c15581cf085a) (w 0x199a0e7c021050e 0x30431d41c5838a 0xa8e0e280390cb2 0x260c23b80510851)) (q (w 0x14614384f108da 0x17fc1e882270ea9 0xfe41ca80510e3a 0xc84196831507f6) (w 0xcec0e782a3029e 0x53e1a5824c80a3 0x1b1c0cf819b0ca9 0x1cc0f241cf8a7e))) (q (q (w 0x1cac5248287039e 0xc840a780510662 0x73e0108377065a 0x73c07a826308ed) (w 0x73e01082ab050e 0xc840a780510d29 0x73c0108377065a 0x36c045865480a3)) (q (w 0x73e01083770762 0x796143808d0815 0x12c2126c08b058d 0xc14363819f0ad6) (w 0xe543fa872d091e 0x2924232824d01b6 0x1441438889085a 0x7940e783310e56)))) (q (q (q (w 0x502126c02106ee 0x3dc1634263869a 0x15ac43242ad849a 0x8b40fc42b5833e) (w 0x137412286c7033e 0x228c30a846f099e 0x93407082ad1492 0x14427881cf03ca)) (q (w 0x841bb83310e56 0x136c0bb8272839f 0x841bb8695039e 0x143c02f814082ef) (w 0x17e24783eb0626 0x3ee23880fb0859 0x8ec1ed849d0ab5 0x24b20e7c6a30b3e))) (q (q (w 0x114c29841e5899e 0x7120fcc19f0a26 0x62c1fb80bd13f6 0x67c0fc871d07a2) (w 0x7e40cd862083f3 0x67c143817700a2 0x14cc0f488d283f3 0x17fa116c56b033e)) (q (w 0x17d4232822d0762 0x7e42b582b50966 0x7e60cf839500a2 0x1440fc846d0f1d) (w 0x6343e182ae83f3 0x15fc25984a90232 0x8b644e81d08233 0x12b424783c302f5))))))) (q (q (q (q (q (q (w 0x46411d83b1045a 0x2a4c21684cf09ba 0x1441bb84f10852 0x7e41e282870ada) (w 0x184a08cc02106f6 0x1e0a116c5110a5a 0xb1c1d885ff048a 0x11bc07b835b01c2)) (q (w 0x841e281f90232 0x28c05380ba83f3 0x9d40248033055e 0xcc1d8817a8067) (w 0x7e43eb835f0cf2 0xa1c2b6811908de 0x2162019c0510042 0xec40bd848f07d6))) (q (q (w 0x1fd435184d50147 0x22fc13a40a7872a 0x2f40e281a30762 0xf4451e83f70da6) (w 0x28c3aa40bb872a 0x1354053871d0176 0x10b423284710c9a 0xa1c44489830fae)) (q (w 0x742051c03302ee 0x13744c9857f0452 0x10a425684a9099e 0x24fc15183f6814f) (w 0x11943fa871d07a2 0x13c414d830b014e 0x3fc01182af084a 0xdec0198051050e)))) (q (q (q (w 0xd3c051809d072a 0x1f8c010837702ee 0x29e01980a301fe 0x10a4232852d0d41) (w 0xc242ad81e50a22 0x13fc1d8800d0616 0xabc0da80a70476 0xa1c27880ff0046)) (q (w 0xcc051839500a2 0x2ee2a78a6a814f 0x2ec2bf822f14d5 0x10a425984cf09ba) (w 0x21dc23881511486 0xa1c27880a7026a 0x841bd805106ee 0xcc47c80330146))) (q (q (w 0x11f413185488067 0x12cc25484d502f2 0x14c423281e90852 0x1a841ca85130fea) (w 0xf4c232894e8147 0x28c04e8755085a 0x23e42bf80fb072a 0xd3c0fe83fd035e)) (q (w 0x1441bb837b09e2 0xa1c019802106be 0x108420e822c8147 0x841ad839509e2) (w 0x119405187910066 0x29c26a81ce814f 0xff407d84ff0a86 0x8401980a306be))))) (q (q (q (q (w 0x5ea053c46f050e 0x8f41e183b1040a 0x13c4053842909aa 0xcc27f828701f6) (w 0x208c11e40338146 0x18ac437800e8147 0x9c4157814b007a 0x3fc0bb807300a2)) (q (w 0x13c4143842908e2 0x9d2016c7d7005a 0x1a4a016c02d0116 0xc2c42c809d0fd6) (w 0x8c157829112f2 0x9cc07b847104b6 0x134426b833f029e 0x36c3eb84291146))) (q (q (w 0x13c41a7802d13c6 0xcc0bb8051050e 0x36c20e8272805b 0xb4143803313c6) (w 0x1bd2016c02d011a 0xdec016869f080a 0x119418240518042 0x154c1c78872814f)) (q (w 0x2ee115856b1266 0x30432281a31195 0xf441fa83f7062a 0x29c36880bb0ea6) (w 0x1f5c21684d508e2 0x1dbc14388e11112 0x1c6c1bb8729069e 0xb41e28751072a)))) (q (q (q (w 0x29e028802106f6 0x5fc0d188bf01fd 0x24ec05e80c10c8a 0x191205dca470d52) (w 0xc4405e80c100d2 0x544521815907ee 0xf0c49d86a90176 0xe543a983d10762)) (q (w 0x17d40cf869e80d3 0x15ac1d883c30d52 0x1ca41a7876f00d2 0xb4028871b06ee) (w 0x1a6053802106f6 0x38403483470ed9 0xe541e28751014e 0x841bd802d069e))) (q (q (w 0x704297406980a2 0x6e408a84b909b6 0x7cc028828709e2 0xb41a7876d00a2) (w 0x3dc37a40a78042 0x1a7c010837b005a 0x2ee010837b005a 0x841bd802d0d3d)) (q (w 0xd3c412876c81b7 0xb44c1875100a2 0x10b4232802106f6 0x2ec3eb89e300e6) (w 0x1bd2028c069050e 0xb4010837b0336 0x8602880db033e 0x1a843458357100d)))))) (q (q (q (q (q (w 0x1a6030868a80a3 0x226c34a800314a5 0x1a3434d842b0292 0x144c298811705be) (w 0x47a05dc77d08fe 0x4dc48540db82d6 0xf4421b8695066e 0x36c3ae87870792)) (q (w 0x163400885fc81f7 0x8434b832b0dd2 0x151421b85811216 0x36c289868d0d36) (w 0x198a008c0fb052a 0x3fe06680fb866e 0xc348877d0792 0x45606d8a330d2a))) (q (q (w 0x10f407080a70931 0x5bc1698a4507a6 0x2ec0f481f303ea 0x12ec1a083450d22) (w 0x151400880df06de 0x1a6c110821f022a 0x4606d8435048e 0x1a5400180ff0d21)) (q (w 0x443ae83c907a2 0x21c128401181b6 0x29e2b489b2810f 0xaa05dc1710bf9) (w 0xddc05d402b8712 0x441cc87da8177 0x42c030868b147a 0x3c4519868d0d36)))) (q (q (q (w 0x2ec34a83d1025e 0x1f6a085c0db0a26 0x1a6c06180110c02 0x4bc0788a330d1a) (w 0x1a406d851307a2 0x1a5408587eb068a 0x18bc1fc40118176 0xe6c34580c3079e)) (q (w 0x1a605d86950022 0x4c04a80370b1d 0xb5c1cc82bf06ea 0x1a3434d858107ee) (w 0xe6c34580c301b6 0x1a405d86950022 0x1440ce828c8217 0x30c01f8631065e))) (q (q (w 0x1a541cd82270d16 0x4435180390176 0xfec18a805e80a3 0x135c1b483790fc6) (w 0x1a2c06189050f4a 0x4ec16984ff0792 0x441cd86a3047a 0x17e05d86950216)) (q (w 0x144429883950861 0x72c0f487a509ae 0x36c11e813b00be 0x44351810b0792) (w 0x72a02fc1af05a6 0xb4c02f816d01f2 0x1e0414885fd035e 0x4c1a7868d0016))))) (q (q (q (q (w 0x254028809100e6 0x441cd868b0186 0x204a005c0bb0d2a 0x163c09981850bda) (w 0x201c03a81650b0e 0x2c32181f3028a 0x1a406d868d0d36 0x14400980910216)) (q (w 0xe6c34580c3012a 0x193405d86950022 0x52448184748017 0x1f1c12b83a10732) (w 0x7cc3fb89730186 0xf3412440118a26 0x2e00586928027 0x1a7c028c4fb0ffd))) (q (q (w 0x55c34a405f8016 0x2c34f805f004a 0x17e0f5843e8017 0x1a4a034c39f0421) (w 0x2ee00586910ebe 0x36e03f839d0605 0x3e646681630e4d 0x6c34281ff0c99)) (q (w 0x1a541cf8341082a 0x2c348816b0006 0xf2c1cd868b0d26 0xc34a83d1079e) (w 0x2c34886930176 0x3341e486dc8037 0x6c34f80250d2a 0x6e05d800b0402)))) (q (q (q (w 0x20c205dc4b91445 0xe7c0f98305025a 0x45629583588217 0x3642bc82cb05a1) (w 0xb441ef83fe8233 0x47e19b82c5075e 0x6c0058119113d 0x31c19b811f041e)) (q (w 0x15e406c82010036 0x2c34880030d3e 0xf2403440c78d26 0x14b42448511103a) (w 0xd4c4d6841b0d46 0x242c24c80610d16 0x1a54012839f0d3e 0x8040b58341018e))) (q (q (w 0x1a4400d86970d26 0xeec3d8400b8016 0x960c4800a8037 0x80a030c0ad0e35) (w 0x224105823505c2 0x11437a40698dea 0xb5400540458016 0x466228864c818f)) (q (w 0xbf208fc1e70015 0x44e089847f07ae 0x196c20981e90461 0x9c001864d05c6) (w 0x144c08c811f0cae 0x241a08cc6690cce 0x196a08cc1190072 0xf4432c40438086)))))))) (q (q (q (q (q (q (w 0x144c10e854b0086 0xb4c04681c68087 0x14c40f481f3035e 0x195c289822f0ca2) (w 0xb4171412d8086 0x46432c402d886a 0x150c32881f3026b 0xb7c1f88a52826f)) (q (w 0xe0c09b8251022e 0x1d743c3847f025a 0x194410e86610ca6 0x4d2021c043045e) (w 0x150c3288653049e 0x10e117821d0086 0x2a096c6050749 0x90c33441378826))) (q (q (w 0x43400540438086 0x4ee1cf882a821b 0x52638780a10e3d 0x52e31c80a10c75) (w 0x21c0f688cd1249 0x1ccc00985eb057e 0x2a009c513018a 0x494005408781e6)) (q (w 0x496076800a81e7 0x2a07ac0f50015 0x2cc0b5411b8236 0x131426c81c68167) (w 0x486090800a82a3 0x15a0abc7cd0015 0xbac495405785fe 0x4241014159871e)))) (q (q (q (w 0x263a0b1c1af03a2 0x18ac11e804f0046 0x7441cb8365074e 0x90c27f81af042a) (w 0x195c169810082db 0x4240ba802700ca 0x13c11e82e300b6 0xe5c31581cd07d2)) (q (w 0x13fc0d781d10cb2 0x18b40b686650486 0x26e20b6c0bd018a 0x8542b38235041a) (w 0x47c32b80030cca 0x90c27f81af0112 0x5b432d862b0cb2 0x1a540b1820a823f))) (q (q (w 0x5b627f86550486 0x3b443084c50665 0x744084823d0ad2 0x90c27f81af02c6) (w 0x30c0b680ed8016 0x90c063411f823e 0x18e208fc11f018f 0x5b631d86450006)) (q (w 0x2341b489050769 0x5be26884c30772 0x34402780230e95 0xc05f860d0c72) (w 0x34608f80bd0232 0x8c01480ab02d9 0x34432c8627017e 0x80c5158503017a))))) (q (q (q (q (w 0x105c1da827b03d2 0x1344266809f060e 0xa608f816f0632 0x2243138003061d) (w 0x2a2014c16f0052 0x2a602783a3016e 0x13c05489550405 0x2de187860d0157)) (q (w 0xc31380890155 0x2f40b68339016e 0x47c09a80bf0a06 0x8fc0b1800a8157) (w 0xb4c04683e1038e 0xa601481af0156 0x2ae31680c30c79 0x2de05f80c50cb5))) (q (q (w 0x18dc34a829100f1 0x19203cc027141a 0x101402d81750202 0x1e438082d307c2) (w 0x734027867903a2 0x6bc32a80890766 0xc4516870080cb 0xdcc1da807903d2)) (q (w 0x6bc32a80890766 0x1cac03284d10986 0x30c39687110662 0xa405b80ab026a) (w 0x742014c11f017a 0x19e41018023131e 0xe9c0e381c9009e 0x18ac10a84fb0047)))) (q (q (q (w 0xc60d78665072e 0x85427d80890045 0xc406187290caa 0x2f40d780b70156) (w 0xce400f40238052 0x229437a401f80b6 0x19a00fc175003e 0x2241d9804f0202)) (q (w 0x27c37a87ed00d2 0x216c19384cd09f6 0x8fc02d801f03a2 0x224054401f835e) (w 0x1bd410a84608063 0x2f400f82030062 0x2a00fc0230052 0x8541cb862b046a))) (q (q (w 0x1912018c0290cca 0x7c01880bf114a 0x7ea00fc0230052 0x562011c46703a6) (w 0x157c1de87890f2e 0x89427f823b0ee6 0x6e2b9801a8053 0x2a018c06f0491)) (q (w 0x144354405b8316 0xb0c16682c70072 0xf141b440518c26 0x189a032c4ed00e6) (w 0xb34242405180a2 0x14416382c30c26 0x19e0b588e680a3 0xc3a034c16b03b5)))))) (q (q (q (q (q (w 0xc940404079811a 0x23627f81908103 0xc32054c0b70155 0x21340b540ab88b6) (w 0x31622c816a816f 0x1e62068c3770eed 0x1b40b5410188aa 0x46622b87da80db)) (q (w 0x75208fc4551239 0x59c07c413584ce 0x566227852481f3 0x44a0b1c5130f8d) (w 0x103417341138526 0xe9c0f1815082cf 0x2a0b6c4d9098a 0x65c005416f832a))) (q (q (w 0x3be077800a82e3 0x2a0bac19f0015 0x63400541778342 0x12e025800a82f3) (w 0x2a084c1090015 0x12400540f781ee 0x47608e800a8093 0x10ba005c1230015)) (q (w 0x1122091c2ed01ea 0x12c47f417b821a 0x626278842e82ff 0x25ba0c5ca3b0de9) (w 0x1f2418d418d89fa 0x180c0c68629089e 0xf2c03c83690066 0x51c1fb83fb079e)))) (q (q (q (w 0x17ec13280c311ba 0xb4c1a7827104ea 0x9bc028827306f2 0x4ca019c6f50caa) (w 0x226c0878183034e 0x50c0bf800f13be 0x17ec50e80210206 0xb0c13880e104de)) (q (w 0x150c32a82c7059a 0x5ea007c05103e6 0x9c422240798a02 0x43e31082750912) (w 0x36c20f81150279 0x14ac21140db80fe 0x4560de81bf097a 0x4040d880df0ab9))) (q (q (w 0x18840b188fb133a 0x69c066815f0ad2 0x53429482df097e 0x76441281bb037e) (w 0x7cc1dc836300e6 0x17ec13288e30c22 0x50e313805104de 0x9fa0afc17504c1)) (q (w 0x50a0bdc0bf035a 0x10cc152414386ee 0x144c11185d30b72 0x5fe1e8875d01e2) (w 0x5fa0c1c2f70261 0x18441c886210e32 0x14431381430caa 0x10cc0dd417f8bf6))))) (q (q (q (q (w 0x12b415580f28323 0x11940c8807306c6 0x7a43fb8117072a 0x11f4137817504b2) (w 0x32c3ae821d1466 0x189c1c8862107a2 0x3840a1865500a2 0xb220bfc61102fe)) (q (w 0x17140c281870742 0x1d42c285870b1e 0x7cc01881b100f6 0x64632181650186) (w 0x18a4087c4fd021d 0x624301819102ce 0x201c310800f028a 0x30c51d86f50022))) (q (q (w 0x1442fd826502fe 0x50c32a827504de 0x1952007c6270c56 0xa0c3088827114a) (w 0x18ac007860d00a2 0xc05b86548287 0x3c30686270c56 0x3c0a186f4801f)) (q (w 0x6940628620801f 0x1844061800f042a 0x18ac45286550506 0x3140c5860c818b) (w 0x132062c6270dea 0x1361fd82f500de 0x59c3e485870309 0x9d4137812280df)))) (q (q (w 0x43c3104143801e 0x113c3148779021f 0xc32a81430c06 0x50e31380c5004e) (w 0x113c314827100f1 0x1b3a03cc0c504ea 0x7c3084135826a 0x5404b817f83fa)) (w 0x616315800f13fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,123703179010133),(2,32040223829836485148057604),(3,8117540287060777271348),(5,11812520072),(6,119860593524869),(7,1081397),(8,314474552821496176064613228569),(9,314474552821496182661750202385),(13,139103322087612),(14,46733271146501),(15,4362502177),(16,1876181),(17,4612235524109293625421),(18,12953460911),(19,66527433515093),(20,9408978991663232499764),(21,172881056735802094290874000286575810265134),(22,959333248130670616),(23,139103723774005),(24,563003285842657312),(25,5172628534898366312640517027299353),(28,139102516093015),(29,3911029531088892821543),(33,105011750051864),(34,136349173751928),(35,9408970011955728621740),(36,1122437),(37,1187977),(38,309514329777766464941046857760),(40,1081468),(41,1139534415011127380),(42,8707854109071898083461),(43,4095636603756207259692),(44,56631157776463),(45,127002116628567),(47,35738087759892),(48,136354542919766),(49,4686036001857030864941),(50,1139527817807560725),(51,68177841807427),(52,68177841971287),(54,66526561099861),(55,1393961288855806964047076799914599220410204164),(60,8859230309),(64,139103657689190),(65,9445868003702574022853),(67,11074052148),(68,10000310324),(70,17181958363),(71,117107988668468),(77,145691330953243),(78,139649050722388),(79,137454054760658),(80,16979255381),(81,1153061707238965300),(83,140202833731774),(84,123154966519841),(85,105561505751093),(86,15101075577),(87,139103522725988),(88,1117016416874659904),(89,53332153114692),(90,4685945929314459148375),(91,436896998315434009),(93,563017579560869933),(98,1081464),(99,17114652724),(104,1153045213960839328),(107,1139537157682937943),(108,2040039),(109,4612176966317813178393),(110,140204444344510),(111,56631157776391),(116,140202833780944),(117,1315106069726666756),(118,17114603572),(119,11611185285),(120,572025878663061551),(121,11812503688),(122,15369281588),(123,15369281669),(124,572014334193311791),(125,123709958037664),(126,139103657795686),(127,15101313237),(128,4021840609816753848364),(129,1026915284114505781),(131,161631296610310),(132,1433767),(133,4612140935321771057205),(134,1892519),(135,15503229054),(136,140202833854677),(137,572025879065714767),(138,37782769240639186508480532),(139,69827377856572),(140,33551455035463848864268334),(141,96768164659336),(142,11812520100),(143,32946918338680239438708780),(144,11141415048),(145,125909249589300),(146,11611185204),(147,9445746396066469290144),(149,8486529200182671515712),(150,15052975560844552863820),(151,563017030140936269),(152,3910998008641085620268),(153,4649056922773817245740),(154,397467418944220967750250260666834995281924),(155,15369470004),(156,17114652865),(157,563009333559468052),(158,382843355748802585),(159,13540410107939457957927),(160,12483674284),(161,1081429),(162,562985691106353184),(163,563000535318634528),(164,139654957006974),(165,139102449172496),(167,117112150016204),(168,138001326964788),(169,12819341489),(171,12953370760),(172,110621361619237330831917126),(174,6510305367),(175,140750441922720),(177,572025876515356719),(179,4464575992126815543303),(180,468430992672546863),(181,8322211925),(182,138000387440692),(183,12953460909),(184,1450157),(185,8449171789044414685237),(186,1581233),(187,1450129),(188,1450159),(189,1000293939749523462320833110033),(190,135255970693295),(191,8858796065),(193,2576175536712479175697799565393940),(194,1315123661912711173),(198,140203236540614),(199,292763115857379348),(200,1393940871415209480192124480311017200570015750),(201,936844940499099784),(204,5704802357),(210,17114800372),(213,16980385985),(215,1466420),(219,37782916828106975730901013),(225,103365100077108),(227,1098981675118002228),(228,1098976176620339252),(230,11610923060),(233,68727664648261),(235,125901396811813),(236,563000535318700052),(238,140204176105638),(239,2515281263461055152098503842873376),(240,1153061708849963198),(242,1148548762098712766),(254,1581108),(255,4612122914325856264217),(257,12685000756),(259,140204713083100),(260,1148541615004549206),(265,2072769),(266,16712114228),(267,468430990323638319),(268,16980090932),(269,14631444613),(274,16980549684),(275,17114554581),(276,12953575596),(281,495453140528439366),(283,9445881521099734106284),(284,139102449565760),(285,17114325164),(292,563003286044237856),(293,123709353992340),(295,38388006918186353922916405),(297,31435871794158843229233184),(302,802221719300356454291347898377),(303,15101239429),(306,1081411),(308,572025878461734991),(311,1613956),(312,1630340),(314,1859716),(315,8302016734450123636857),(316,468430992873914404),(317,16913170556),(318,2576175538225075449395465035399212),(321,2040001),(325,140752589668557),(327,123709890871429),(331,1468220762757849094),(332,1843393),(334,15436726471),(335,64077680562490220864774169),(336,9445746397715736731808),(339,17114833125),(344,490947339595644932),(347,9371981942711529709673),(348,1035951623581409382),(349,140752589643984),(351,15053020595190753755202),(357,1148556458747240655),(359,563005484933161020),(360,5192925808245597766650114080407756),(361,16443416628),(364,549493036447866899),(365,38388006931717495716503637),(369,1035953266741813272),(370,77380624437267988963786926),(372,1002751381052680664796064972806),(375,490925348289355796),(377,468430991934496847),(379,572025875709927444),(381,123709286195224),(385,414377898519330841),(386,563009333223759925),(401,932341890627543176),(402,139103656943718),(405,563017030409134125),(408,139103254290528),(410,923334691372802184),(414,136901815468084),(417,382841706414252057),(420,2150158273189152981948456065581074),(424,16979632180),(430,572025878663045180),(434,136900204724276),(437,9261364524272049627284),(440,436899747228942415),(444,959382182504931380),(451,441403896880578610),(453,1026875696326549525),(456,2089153),(457,105181232211864157782966348),(467,1098976177224319028),(468,623989790105423748993664680060),(469,8302030245798761463872),(470,1153061709319479348),(475,1139532216054784096),(480,140204712501300),(494,311992929939422362203222278210),(496,117109935161396),(497,1153060609606819892),(500,125906027847732),(503,140204712960052),(505,11678351515),(512,125905088446516),(513,140754468692020),(519,544992186539229222),(524,37782953708079925550268453),(543,32989308690452),(544,544996034964398118),(545,127006479278144),(549,140203236311206),(550,1745093),(559,68726724976693),(565,110016861820443816769265708),(572,68726724984883),(577,17593863905287),(579,1648386740299874350),(612,1153060608197533870),(624,1010196854899879905402200621122),(629,14160740439),(642,68725584339012),(646,17181909208),(655,140754603188429),(666,9298194966416557285481),(667,864757655888633920),(669,14965989446),(670,382838957635182617),(672,563003286044123168),(686,38387896237737305700835372),(699,1139533859148005463),(704,6308945939),(706,14499438108649850052614),(707,1787965337157812228),(709,1751958533056086060),(710,1823994134176776196),(711,1842008532686258180),(713,2435051291319650533380),(720,3252501),(723,3219739),(726,3219749),(727,3252517),(732,1769972931565568044),(733,1787960941393371154),(734,1783483730447679532),(736,1819512527466643500),(737,1842030525603495980),(740,14352044320389790793794),(746,269902968640626434002379194434),(748,15503843494),(754,3252551),(755,3318087),(757,14942340130748496445506),(759,14610298737421724516418),(760,3318097),(761,8214690355266556165292223898001429),(763,32039854998555396720312336),(765,1081451),(768,572010484829118496),(769,15301902436),(773,454899300049461268),(774,14228160596),(776,12885983296),(777,16912515196),(784,17046732926),(787,1081430),(788,15436120166),(789,1081368),(795,8486529217774857560160),(801,4612122903329531928601),(810,15033466976),(817,1013431976244936864),(822,68726255427661),(826,140204712960188),(827,9003033546046249164948),(828,1564844),(831,136904566620184),(832,563007134804615245),(834,68725181653069),(835,136348636741648),(839,2150098844208105591415719610859524),(852,1117012568181407864),(884,14905541226988472623148),(890,16644079736),(908,68723436593188),(921,563003284902903825),(926,8275485590898055752009130818682912),(931,17114833121),(935,123616465476733269268643844),(939,463924093772251215),(940,572024229798355023),(942,69827377741886),(945,53330676228104),(952,2150170653798176453410861072367660),(957,98531513050719486512644174),(958,69827377872990),(963,69827377872958),(966,9408979022453115945148),(973,15089733919008555704326),(974,1139534415548506272),(975,139104663568468),(976,262470492037476332793191841836),(978,1148555358832640172),(979,1148557009576771804),(980,21442154627079),(985,140754468577468),(991,382843355748802580),(996,3837386693622905561120),(997,139654687866964),(1004,1148544913673683120),(1007,139103590686896),(1010,1031448573777313925),(1011,32040223973969267557703684),(1013,572010484829143110),(1015,16980091054),(1019,69827377725500),(1021,140753461969069),(1027,562985691106377760),(1035,9445868003702573760684),(1037,1117016417612955768),(1042,563009331411722260),(1043,4612122914324849532953),(1046,140751247114413),(1049,141303955308668),(1054,17613609744134317460637567769582387204),(1055,1126004373065261234),(1058,572025878663061566),(1069,16443228326),(1073,495453140528439334),(1075,314470321470415540720478142508),(1076,9445872500154570481824),(1084,15503605935),(1086,140754602934444),(1092,15369609380),(1094,140753327890608),(1096,16980582646),(1099,8301827554674377588872),(1101,436884902009765913),(1106,2040033),(1111,572010485097603104),(1112,9408956494009484279928),(1115,936845490254913669),(1117,262474421489161483201370275844),(1121,563003285440167968),(1122,16912310332),(1123,8389484636),(1124,68725651243067),(1127,127004733988935),(1131,32038858743756181790359570),(1132,869299193499730080),(1133,14905446628856040955950),(1138,3837386691975785865248),(1140,486445941273698372),(1141,101553347880813606199631905),(1143,1892484),(1144,563003286044188704),(1149,572025877991931983),(1152,572024229395554336),(1153,572025876515348512),(1156,123709555261636),(1159,1013431426019229760),(1160,139104865648760),(1161,140203236147366),(1165,990895282853200005),(1167,118761551667336),(1169,69827377741871),(1171,1153060609204125870),(1175,21103644601263457654040081686669410348),(1181,136354073288824),(1186,135255434059942),(1188,12953534641),(1189,3837386691973973352455),(1192,436895897461628953),(1203,468430992672694351),(1204,292766964148019217),(1208,77379554463061319026475032),(1209,563017030878896181),(1211,1153045214162182304),(1222,69826371084375),(1230,2576128491667288936085707345477676),(1233,68725986992195),(1235,53330676228116),(1245,140754602811582),(1246,88255274473445787856699396),(1247,129757741752484),(1260,1013430876934627488),(1261,1013431976714764496),(1265,1022438075987951764),(1266,140751381332143),(1274,69825498636355),(1285,127006345150630),(1286,5839167558),(1291,10847153946333888954374),(1296,563017029805056045),(1299,2072825),(1305,572025879535558743),(1309,2040021),(1310,4685909894469454929945),(1315,572010485164728352),(1317,140754468847821),(1327,17114833127),(1328,436884902143983641),(1332,46732801155080),(1345,46732801212441),(1347,68726725238869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2721077 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x61412e817f0129 0x17242d885dd026a 0x3c2fd82650bd6 0x8c20680630286) (w 0x23bc31481130a26 0x314313805100f2 0x160446b41358c56 0xf5426084810eba)) (q (w 0x18c09a8345131a 0x103400785fb0a26 0x14403c88ef0c52 0xddc48440518c4e) (w 0x7f430882710066 0x18ac13780510c42 0x189c0628503001e 0x48c30181430c1a))) (q (q (w 0x3e1378275001e 0x13c0bb80d5112d 0x13e22087368067 0x1ec04980150379) (w 0x282c0778228802b 0xd453440518242 0x1e61cf8304806b 0x195a06ac55f0a3d)) (q (w 0x35a091c6670072 0x6407540d7805e 0x7bc0d387190376 0x3a09ac5ad0b72) (w 0xdc049408b8116 0x104407b87e4806f 0x5040d9805081ef 0x4840b780250206)))) (q (q (q (w 0x1002012c10d0016 0xb64042405181ea 0x40e086800a810b 0x3120a0c1ef087d) (w 0x21c32a40c5810e 0x7440a9811c8287 0x884240878682a7 0x1df40b4877082ff)) (q (w 0x103443385490466 0x39421141698a26 0xf4406f40e588d2 0x6260108636830b) (w 0x14d2077c0ef0235 0x6ac361411b8042 0x11c40b884b28317 0x8cc09f8158832b))) (q (q (w 0x1fec023413f881e 0x3a023c4890fb2 0x49c1f2800d801a 0x5661bb82a0824f) (w 0x5560aa815b01e5 0xa20adc5370d85 0x16bc30c4029875a 0x157c01440eb81d6)) (q (w 0x1bc15840298782 0x1414543807700fa 0x1f61c2838680ef 0xc0c09d81d706b1) (w 0x11aa09dc39f00fe 0x78400640eb81d6 0x29e2b480a7032f 0x20b202ec05d0019))))) (q (q (q (q (w 0x534158419b82e2 0x7409e81bf01b6 0x36e03f81f3104a 0x4f60a081011049) (w 0x4cc28b80eb0e31 0x61c399813d00f6 0x9440b281350b8a 0x7cc06181451136)) (q (w 0x1c444a8865881d7 0xa9c13d4135804e 0x1f9a09ec71302e6 0x1e4055875705ba) (w 0x5ac1a0806d0166 0x9ec33a871280db 0x1e60f481f302d6 0x1e400e806d0279))) (q (q (w 0x1cac06d865a80db 0x113c03640798662 0x42c0b9872e80db 0x1e403680810e82) (w 0x1d1c13d406d826a 0x1b4001865901b6 0x9ec09d865080db 0x56c11c86c70256)) (q (w 0x1b6281806d0162 0x157c06a89bb032d 0x642040c4ff0486 0x201c0a280eb02ce) (w 0x195c040870d0186 0x1b5c38385430e02 0x1b436186ff0e0a 0x6ec10b813280db)))) (q (q (q (w 0x66c43e40818282 0xf9c1218569014e 0x32036c06d09fe 0x1dc1ee40a78576) (w 0xbd434281470122 0x5c13c407791e2 0x9c014827a802f 0xe7c03b81fe8053)) (q (w 0x1c4432c80c30052 0x56c38a87170db6 0xa6013806d0a86 0x80a03bc51d07c5) (w 0x3d409b81530212 0x3b401440b3835e 0xf4079402980da 0x1cc12b80970302))) (q (q (w 0x3d409b805103d2 0x25e27f80b280a3 0xc941f7844f0e25 0x20fc3d240d58142) (w 0x5440e181250476 0x1340f4809100e6 0xb8c4d188f10792 0x7c0598637073e)) (q (w 0x35413d84ff035e 0x4aa026c02900da 0xa4036804d012e 0x222410480a2809b) (w 0xcdc2b480f5032a 0xc15c844f0e26 0xa60368029009a 0x1dc14582cb04ed)))))) (q (q (q (q (q (w 0x1361f385690576 0x154a028c01f00a1 0x11f407982b3094e 0x5b401e80870522) (w 0x254007843d10c6 0x90c0e881050212 0x6bc27f850306fe 0x113c0488073081a)) (q (w 0x195c028801f0e06 0x1dc19b804c80ef 0x1b0c382865700a2 0xa61c8806d0052) (w 0x1360148a5f04f5 0x5cc0ec810b0715 0x1360268079073e 0x1b1c36280b70ca1))) (q (q (w 0x1fec11b404d809a 0x122427e8337008e 0xa402680478ad2 0x13409c8028809b) (w 0x146024810e809b 0xa2036c10d1225 0x1360268077818e 0x94410e853b03c9)) (q (w 0xa44061870d03e6 0x112c2238657005e 0x13f409c810d0d86 0x1bfc01484890e02) (w 0x1dc0148047009a 0xcdc10484068053 0x2322017c56110d2 0x47c22f404d83de)))) (q (q (q (w 0x17403540778252 0x5dc02ec0c9066a 0x174194800c80d7 0x1760648177066a) (w 0x24ec343806b0c89 0x1e607e872280d7 0x25e363839f0da5 0x28e1e183b10019)) (q (w 0x16f2059c04901dd 0x32063c1ef03ee 0x209c3a0409f813e 0x3fc39440c98e0a) (w 0x4c206ac3c907a2 0x36e1ea875d1246 0x92076c4c506d5 0x3a2012c54300a2))) (q (q (w 0x32c46c4051866e 0x3ce060848281df 0x3c084804902ad 0x5d407ac22f01de) (w 0x14ba07fc6d101fb 0x41628987f70baa 0x11637a80450065 0x21f40b881551119)) (q (w 0x1e9c3a9410b8ad2 0x24443cf83c501aa 0xf2438d875102d6 0x191401986f481ab) (w 0x24c01e8a83017e 0x334331870b00fe 0xf4439483370792 0x43e33280ff0e36))))) (q (q (q (q (w 0x47e33289a701fd 0x49615f83a1059d 0x4a6332876301fd 0xfe01f879b0249) (w 0x1cd408f812900d6 0x209c3858021044e 0x1d1437983cb079e 0x3540f986650e36)) (q (w 0x356087875301fe 0xf2408580490de9 0x354394810f0ea6 0x42e048866481ab) (w 0x3a022c0450c89 0x114394410f84be 0x199408580bf023e 0x13ac1b4404581fe))) (q (q (w 0x1e7c03980d5089a 0x11403f870b078a 0x1ba2085c6650e36 0x1cfa08fc25112d2) (w 0x22ec1ba412580b6 0x1ec3a281250253 0x1d4c2a0824900ea 0x35407f80c30e36)) (q (w 0x42c3a88665008a 0x33440d8662824b 0x49439483370496 0x11403f870b00e6) (w 0x63439f41258cca 0xa04148829313c6 0x4d617886a906ea 0xe5409a803f0129)))) (q (q (q (w 0x1cc3a286f307ee 0x1c6c06180d50492 0x1d440f980210e6a 0x89c03580ff0216) (w 0x1994022807f0e16 0x19dc223403f824a 0x1224086844b03ba 0x22c4088406b89fe)) (q (w 0x49401f87290496 0x114039807f0e16 0x289c38e403f8cca 0x35651d803e808b) (w 0x3a07fc3990099 0xa7c388410b8092 0x32606487228223 0xe841f885811175))) (q (q (w 0x4d606a8656824b 0x4de01f82830d89 0x44209cc0d50dfd 0xfc0228137114a) (w 0x1b0a022c139069e 0x4de01f82831476 0xd5209cc283007d 0xd040508097812e)) (q (w 0x4dc09c804500fe 0x25dc48784088277 0xfc066837d066e 0x25a09cc13b0272) (w 0x1fc09c85790af6 0xfc09b80a10682 0x1d40944097808a 0x1504048812980f6))))))) (q (q (q (q (q (q (w 0x30c38383d10492 0xa7414282ae826f 0x86c06e8049001a 0x3640468243001e) (w 0x1c0409b870f0093 0x139c386870506fa 0x13ec28688910a12 0x25c01f804501b2)) (q (w 0x1cb206eca83011b 0xc8c17241378092 0xcec02581770326 0x229405e80d90152) (w 0x25c06e803f0a86 0x374452813681bb 0x114046816b104e 0x9ea046c097007e))) (q (q (w 0xfc046856f1476 0x36451d80c881bb 0x92409489a68193 0x1c1c1e88a470742) (w 0x374022882701aa 0x2342b785790192 0x1c02022c03f012e 0x15e40228a3b1506)) (q (w 0x1952022c03f011a 0x2a40bb833b116e 0x25c02280bd0186 0x11601f808d0af2) (w 0x20cc39688270f95 0x2342b28579008a 0x1972022c03f012e 0x11409a408d8042)))) (q (q (q (w 0x7cc1ae865a812f 0x5ac01f82830ca2 0x2f60228659012e 0x197433f803f114a) (w 0x25c2064c03f008a 0xdf416882c1019a 0x19a405e8579066e 0x25c050834f01b2)) (q (w 0x105401f80450cb2 0x23ac1fa40458192 0x1594024409787ee 0x1d0201fc03f008a) (w 0x14c31c4045864a 0x14e0d586c48093 0x1c32050c1990dad 0x140df40bd8316))) (q (q (w 0xec21d40058a7a 0x4240e8403b8872 0x14e029871c8193 0x74412c81b31291) (w 0x11e40dd40d5845e 0xfc02d804481b3 0x4a61a4841881bb 0x4c43c380570eb9)) (q (w 0x3ba02bc2f70282 0x1c92077c22f02c2 0x1952098c4571466 0x1ba4195872101ee) (w 0x442f987230e02 0xb7c12380ab049e 0x144c4b981f30fee 0x4d64fa86de81ef))))) (q (q (q (q (w 0x1341cc812900ed 0x1de0d3871908be 0x4a607c822114c1 0x1caa09bc79d0019) (w 0xbbc06c41398aee 0xfc448140d983ee 0x1d641cc892f0f42 0x1e43a0413b8a26)) (q (w 0x14e029871080f3 0x1c7409ec2130d89 0x176025805c828f 0x3a0a6c045007d) (w 0x152059c1710166 0xd2c0a7821b08e6 0x189c048828900ca 0x2a0c37f4055878a))) (q (q (w 0x434280894500aa 0x156061814d0e3a 0x6c525848d0fdd 0x15cc4a280a70ae6) (w 0x1c440868501066e 0x51c02a80790e3a 0x15610986c28037 0x9ec06e810f0271)) (q (w 0x22c0354065807e 0x1ae08685d90146 0x11413d80650eaa 0x6e01f801b01ae) (w 0x152022c0bf0091 0xfc09e816b0072 0x196034871680ab 0x104034c8db023d)))) (q (q (q (w 0x16142c68595012a 0x1d4010871302ce 0x30c09489a700f6 0x1e601f80390db6) (w 0x1e422780210e25 0x1bfa03cc03f0072 0xba403440a392a2 0x174159814b007a)) (q (w 0xe041a287eb0522 0x16041fc81df062a 0x5ac1e881850c02 0x28406181290146) (w 0x2d40ef40a780f2 0x28c0b583d10c02 0x1e4050837f014e 0x15406183ed0a06))) (q (q (w 0xfc032803f0036 0x1c7c1e2820680ab 0x1e601f803909da 0x1e4051c0290291) (w 0x103a02ac03f00aa 0xfc03f8037006a 0xc01c80bc806b 0x14e01f833100a6)) (q (w 0xec50b847f052d 0x400a84bd0077 0x16e42d985c10bce 0x10f2000c71700be) (w 0x163400ac0370f52 0x44de84bd0352 0x1c5c2e0858b0b56 0x164c049400180be)))))) (q (q (q (q (q (w 0x12f40d480e3002a 0x7c405f81bb037e 0xea000c001031e 0x16e42d985c10bce) (w 0xf642f28608802b 0x146421c82f90ef6 0x8842a4854d096a 0x182c00a40378902)) (q (w 0xd0c000840d006a 0xd608786fe8003 0x163201dc03f0662 0x24403d80750906) (w 0xe4024804500d2 0xcc403280530076 0xe4022403b807e 0x3e4110803704aa))) (q (q (w 0xfc19880530076 0x1fc01b80008077 0x194198803b0006 0x6c02a8053007e) (w 0x1f7c0bc84c88003 0x113c19880af0ae6 0x6c02a803f0002 0xfc03386da8003)) (q (w 0x29412540018002 0xbc19b83ff0412 0xddc38f878d0ac2 0xcc401c84ed076e) (w 0x154000803f0146 0x407a86d28003 0xbe00086d302ea 0xa440108083055d)))) (q (q (q (w 0x26343f5847d0216 0xfe40ef8315068a 0x91c061857f0c02 0x1d2437b8503005e) (w 0xf4438683ed0a86 0xde01f80010e3a 0x9ea01dc8b7001d 0x401b8045869e)) (q (w 0x5640688126806f 0x247c1d4404986ee 0xee4066810b01f6 0xdc386872b06ee) (w 0xde00080450002 0x18740838487009d 0x1f2447285850b66 0x8439b840d02ce))) (q (q (w 0x1bdc01780c3134e 0x10d43aa80290236 0xfc00d8001006e 0x6c028872a8037) (w 0x401b87550052 0x68c01d4001807e 0x3f4362401b819e 0xde0a08182805f)) (q (w 0xaa01dc3d104d1 0x4bc01d811901fe 0xf440788a330eba 0xfb401789f50262) (w 0x1b6a015c0010a26 0x91c055801113ea 0x92015c0010056 0x1c7c012c0290042))))) (q (q (q (q (w 0xfc01587150d8a 0x444035871e8077 0x1c5401d800107da 0xe443a1403b8056) (w 0x27409040458d96 0x2dc086810b00d6 0x116015803b008a 0x114027c0290e1d)) (q (w 0xfc015803b016e 0x1740798640808b 0x1d0c11380eb0322 0x2ac05b804f0dce) (w 0x5140f9889b048e 0x472029c03f0186 0x1c640708053021a 0x5140b281810266))) (q (q (w 0x30c32180ab1136 0xec022824703e6 0x6a015c0010056 0x6e364863f0676) (w 0x91c05586db0021 0x103447280768077 0x11944df8713089e 0x117c03a83a101c2)) (q (w 0x1b6c0a0804d0e32 0xec099803f009e 0x2ac44d814502ca 0x7cc06188270c86) (w 0xac000802f048e 0x31c1cc87f6805f 0x1ec3cd8587057e 0x16043ae812f006e)))) (q (q (q (w 0x4c407883d10022 0x144c0c289f50eb2 0xe84270401187da 0xe342c08098806f) (w 0xee1e583450a2a 0x5741f8812506e9 0xf3c17983f8808b 0x6e010801a80a7)) (q (w 0x163c00d80e70229 0x37c2c08059006e 0x2dc008804f07e2 0x15601f80910182) (w 0x1c200bc0e7002d 0x164c02081a90136 0xf2c1b68093002e 0x169c2fc4017852a))) (q (q (w 0x1a042fb831d0076 0x4409f801707ea 0x5e01f80d90282 0x5c01dc96706e1) (w 0x13c02a801b081a 0x24406080b70022 0x113c00d4017807e 0x13c04880c1002e)) (q (w 0x5e01f80b70022 0x1cf2020c0f30f35 0x1063998041006e 0x1d3c25d894b0129) (w 0xe6401b88bb0f36 0x14c03a807b0742 0x17dc340801a806f 0xdc1fb83fb0796)))))))) (q (q (q (q (q (q (q (w 0x4402780530082 0x15600b803f016e 0x4402780410035 0x1542278017016e) (w 0xc5c00d4041807e 0x113c02083cf07f2 0x2dc008804f00aa 0x119c45d4041807e)) (q (w 0x1ec00d813f036e 0x15601f804d00ea 0x15202cc0bb1441 0x6c227840d0076) (w 0x3040ae804500b2 0x13c00b807b0082 0x5e01f80b70022 0x400b80fd0d7d))) (q (q (w 0xfca00bc02b005e 0x964084891b02de 0x13fc06580d5001e 0x1d34117839503d2) (w 0x5c05588c7118a 0xac01780110a4e 0x113c07540178002 0x91c05580c3006e)) (q (w 0x9b4260401b807e 0x13428b801b04d6 0x59409981a70282 0x190c055889b028a) (w 0x5c12381f30186 0x4015802f0022 0x1c4403086c48023 0xfc0088503002f)))) (q (q (q (w 0x3b40a7809e8037 0xee41bb824b13b2 0x94396402b819a 0x9601f87230d8e) (w 0xbe363817501dd 0x17641bb83ab13b5 0x2b436584430162 0x248c1e4802f066e)) (q (w 0xbe01f850300ae 0x2b436580470da9 0x9601f802f004a 0x1b0a017c0fd0d8d) (w 0xbc01580378532 0x9401dc07300fe 0x1b22012c0110002 0x2b409586bf02d2))) (q (q (w 0x1b0a020c4350042 0x119c4744045815a 0x10409586c903a6 0xc0228021015a) (w 0x3640a080db005e 0xec2898435007e 0x32c2b5815e805f 0x1b1c1c8872c8077)) (q (w 0xcdc07486d48083 0x1040018045015a 0x6c012802f007e 0x12200dc0110002) (w 0x1c5c00187070afa 0x6c366872501a6 0xaa00dc011007e 0xcc007402580e6))))) (q (q (q (q (w 0x17cc0bd86390096 0xb7c12380ab004a 0xc0f987f7022e 0x18141c9402b807e) (w 0xac02f80d90b86 0x58c12380ab0006 0x7cc3fb811705be 0x1fc07b402b807e)) (q (w 0x12fc47d855c805f 0xbc06c81bb133a 0x2ac36f824f043e 0xb7c0b18513048e) (w 0xac0f987f7022e 0xc087804e8057 0x174054402f807e 0x10603580288067))) (q (q (w 0xac01787230e5a 0x4008801b007e 0x5ec02e86388057 0x28408285f30702) (w 0x44c12380ab004a 0x7cc3fb811705be 0x1a3a022c03f0006 0x11e15e83d501be)) (q (w 0x1e8445d8009142d 0x39c2d9844f008e 0x16e408084bd0352 0x17c06c81bb037e) (w 0x44c0bf82470156 0x7cc3fb811705be 0x17431e4009807e 0x4142f9838102f6)))) (q (q (q (w 0x2403f80450dbe 0x1fdc08b811305be 0x2612380ab03e6 0x1e6c03e82df0259) (w 0x1bc0b381a708be 0x89c02e80a9107a 0x1b7c0f9807b00ea 0x3941a782470156)) (q (w 0x6240108721081a 0xbc21a872d0052 0x6c008802b0012 0xca022c03f0002) (w 0x1140408251044e 0x624390840d01ca 0xbc39680290042 0x2ac01584350012))) (q (q (w 0x7cc1238011007e 0x1bfa004c0010036 0x1c44004807f004a 0x12010c0090022) (w 0x1efc0df841f02c6 0x7406c8717104a 0x84004803503e6 0x4438880010036)) (q (w 0x14438f40018012 0x14014871e800b 0x4400480010e22 0x1632c8001807e) (w 0x196c01f810f05f5 0x1402d80098002 0x19a4020803e8023 0x1fda008c0010022)))))) (q (q (q (q (q (w 0x198432981f30276 0x3f4328401b8002 0x18c078812f0036 0xb4091840d0a26) (w 0x4432f834f011a 0x141e8803f0002 0xb6c013401b8012 0x6c32b401d82d6)) (q (w 0x4432f83d1003a 0xfc00280090002 0x168400c80848037 0x4cc2f787190a2e) (w 0xc412987330102 0x18b4054805304a2 0xfb4330822700ba 0xb4046840d01ca))) (q (q (w 0x19440f980110cbe 0xa41a781230ca6 0x24000801b0cd2 0x10c01d803f000a) (w 0x19a4014834f0246 0x1401f80010036 0x160b581228003 0x732004c0010391)) (q (w 0x40e340118002 0x6e00081c28033 0x85200ec001011d 0x411240218002) (w 0xae00082d2804b 0x862016c001035d 0x419e402f8002 0xce00083508063)))) (q (q (q (w 0xd9201ac0010405 0x41d3403b8002 0x10600085ba807f 0xfa2022c00107c1) (w 0x420140478002 0x12e00083788093 0x222003c001000d 0x4043404d8002)) (q (w 0x7e000801e80a3 0x50a029c0010189 0x13400740018002 0x13e027870a809b) (w 0x11e0168047001d 0x7402ac0510011 0x1bfc313801d8056 0xcc0074057805a))) (q (q (w 0x240400985f68067 0x9ec289866d1186 0x1c4400f88af0066 0x1b1436d87130e2e) (w 0x3f40238057069e 0x15c002866480af 0x9f42f88096800b 0x11fc031812f0dd2)) (q (w 0x1d743be821f08ae 0x144c1e8844f081a 0x16602386530cba 0x1404016804303a1) (w 0x194402c865f021a 0x1602b80050cca 0xb401c801d0c25 0x164019827a80b3))))) (q (q (q (q (w 0xb400e86f48067 0x15c01987511222 0x4c1cc85f68067 0x4c44808a3d07f2) (w 0xf44061812f026a 0x205a009c51300ae 0x22c022803f02f2 0x149c1e8877d08fa)) (q (w 0x15c023802b005a 0x282c059867880b3 0x1640ad812b021a 0x15fc002802d0026) (w 0x11c2a180330a4e 0x1c154804a8027 0x205c005817d09a2 0xac004803f0a4e))) (q (q (w 0xe540bc8109005a 0x22c0228a47008e 0x1c2a003c02d00ae 0x1b44061800711e2) (w 0xcc293857f0026 0x15c1e88543000a 0x9ea003ca3b000b 0x1e0028007144e)) (q (w 0x62004c84500ad 0x7440268109006a 0xb40108009043a 0x3f4002800709f6) (w 0xb400e8654800b 0x233c3c34007800a 0x434505821d141a 0x1c040b580270c6e)))) (q (q (q (w 0x140168057000e 0x13401d4007808e 0x1400387290002 0x1602387128003) (w 0x1e016801d001d 0x1400080030e06 0x22940004005808e 0x11c00287350013)) (q (w 0xefc0248136800b 0x91c00b400b8ae6 0x340bc89e48027 0xbc02487b3124e) (w 0x42b98025077e 0x59c00a400d8e3a 0xcac481840d02fe 0xa3c48d40158a26))) (q (q (w 0x74401a86270172 0x14040868879128a 0x406680150e2a 0x196400f802d0e2e) (w 0x36362800d000a 0x95401e81810205 0x74410e801f012a 0x560168501021a)) (q (w 0x1964006844f0e2a 0xfb400986c5000a 0x1c6a006c5030002 0x195a004c00d0012) (w 0x240008003021e 0x43c000400d8cca 0xbc3d9800a8027 0x334003827b0ae6))))))) (q (q (q (q (w 0x104260400b8002 0x26742de83450b02 0x113c011817f02d2 0x5448182b9081a) (w 0x4c38386d7003e 0xc00585130656 0x1600280090002 0xc0028013006d)) (q (w 0xe00680090002 0x13400d80510de9 0x1bd442d8054800b 0x1402680350212) (w 0x4437a4005805a 0x229400180050cf2 0xe405140018002 0xe00086670cb2))) (q (q (w 0x13fc0e881090089 0x401680430cd2 0xb412080c8800b 0x9c38f400989fe) (w 0x1c0278029056e 0x1e0238001086a 0x2e004802d0089 0x14402680350035)) (q (w 0x1c3a98009001e 0x1401440078002 0x282a002c0010e86 0xc002810d0086) (w 0x2c0144003805a 0xc00a80010e86 0x1b439f4003800e 0x1c01680030ea6)))) (q (q (w 0x14401d40038002 0x40018621009a 0xd40298030800b 0x1400480030a06) (w 0xc07e86d48007 0x2c02740058002 0x1b42003c001000a 0xd3c01480030722)) (q (w 0x1b52002c005000e 0xc0028021034a 0xfd0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h28 h44 h58 h59 h64 h75 h78 h79 h81 h91 h92 h100 h116 h120 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2721077 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1530,Z2483,Z3746⟩,⟨Z479,(R u100 Z1749 100),Z2824,Z4006⟩,⟨(R Z932 u81 81),(R u37 Z1974 37),(R u121 (R u91 Z3040 91) 121),Z4115⟩,⟨Z1182,Z2276,Z3317,Z1182⟩⟩,⟨⟨(R u65 Z63 65),Z1562,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨(R u79 Z660 79),(R u100 Z1848 100),(R u120 Z2895 120),(R Z4032 u20 20)⟩,⟨(R (R Z1039 u92 92) u116 116),(R u120 (R u100 Z2043 100) 120),(R u121 Z3138 121),Z4133⟩,⟨(R u120 Z1227 120),Z2343,Z3415,(R u120 Z1227 120)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u91 Z1597 91),Z2636,Z3911⟩,⟨Z795,(R u101 Z1889 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4066⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u57 Z2067 57),Z3210,Z4152⟩,⟨Z1331,Z2372,Z3524,Z1331⟩⟩,⟨⟨(R Z376 u136 136),(R Z1657 u92 92),(R u101 (R u85 Z2745 85) 101),(R Z3934 u76 76)⟩,⟨Z883,(R u101 Z1932 101),(R u121 Z2945 121),Z4086⟩,⟨Z1129,Z2164,Z3293,Z1129⟩,⟨(R u85 Z1481 85),(R u79 Z2412 79),Z3639,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1537,Z2487,Z3753⟩,⟨(R u78 Z502 78),(R u100 Z1753 100),(R u120 Z2837 120),(R Z4017 u20 20)⟩,⟨(R u91 Z967 91),(R u101 Z1995 101),(R (R Z3100 u92 92) u116 116),Z4119⟩,⟨Z1213,(R u37 Z2287 37),Z3322,Z1213⟩⟩,⟨⟨(R u65 Z67 65),(R u79 Z1582 79),(R Z2588 u116 116),Z3866⟩,⟨(R u78 Z718 78),(R u100 Z1859 100),(R u120 (R Z2906 u116 116) 120),Z4037⟩,⟨(R u21 Z1046 21),(R u120 Z2047 120),Z3166,Z4138⟩,⟨(R u57 Z1245 57),(R Z2354 u14 14),Z3475,(R u57 Z1245 57)⟩⟩,⟨⟨(R u100 Z183 100),Z1608,(R Z2644 u116 116),Z3917⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1895 101),(R u121 Z2933 121),Z4071⟩,⟨(R u21 Z1080 21),Z2086,(R (R (R Z3233 u59 59) u64 64) u191 191),Z4158⟩,⟨(R Z1338 u92 92),Z2382,Z3559,(R Z1338 u92 92)⟩⟩,⟨⟨Z403,(R u37 (R u1 Z1672 1) 37),Z2771,(R Z3939 u76 76)⟩,⟨(R Z904 u20 20),(R u101 Z1938 101),(R u121 Z2976 121),Z4090⟩,⟨(R u21 Z1140 21),Z2168,(R u120 Z3298 120),(R u21 Z1140 21)⟩,⟨Z1500,(R u79 Z2424 79),Z3651,Z1500⟩⟩⟩,⟨⟨⟨Z35,Z1541,(R u121 Z2516 121),Z3765⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1765,(R u120 Z2841 120),(R Z4023 u20 20)⟩,⟨(R (R Z985 u67 67) u81 81),(R u101 Z2000 101),Z3105,(R Z4124 u107 107)⟩,⟨(R u120 Z1217 120),(R u101 Z2313 101),Z3328,(R u120 Z1217 120)⟩⟩,⟨⟨(R u65 Z71 65),(R u91 Z1586 91),Z2592,(R Z3900 u20 20)⟩,⟨(R u78 Z723 78),(R (R u100 Z1868 100) u116 116),(R u120 (R Z2910 u116 116) 120),Z4042⟩,⟨(R u21 Z1053 21),(R u120 Z2051 120),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4142⟩,⟨(R u121 Z1268 121),(R u78 Z2362 78),Z3495,(R u121 Z1268 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2670 u20 20) u36 36) u56 56),(R Z3925 u76 76)⟩,⟨(R u79 Z812 79),(R u101 (R Z1904 u69 69) 101),(R u121 Z2937 121),Z4076⟩,⟨(R u85 Z1103 85),Z2135,Z3258,Z4165⟩,⟨(R (R u91 Z1389 91) u92 92),Z2388,Z3606,(R (R u91 Z1389 91) u92 92)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u101 (R u65 Z1698 65) 101),(R u120 Z2792 120),Z3989⟩,⟨Z922,Z1958,(R u121 Z2980 121),Z4094⟩,⟨(R u21 Z1145 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3302,(R u21 Z1145 21)⟩,⟨Z1511,Z2439,Z3666,Z1511⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u78 Z1545 78),Z2548,Z3813⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1788 u36 36),Z2852,(R Z4027 u20 20)⟩,⟨Z1027,Z2026,(R u57 Z3117 57),(R Z4128 u107 107)⟩,⟨Z1222,Z2332,Z3359,Z1222⟩⟩,⟨⟨(R u1 Z101 1),(R u91 (R u79 Z1591 79) 91),(R (R Z2615 u59 59) u179 179),Z3907⟩,⟨(R u79 (R u75 Z762 75) 79),(R u37 Z1875 37),(R u57 Z2925 57),Z4047⟩,⟨(R u85 Z1064 85),(R u100 Z2055 100),Z3206,Z4147⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2368 78),Z3517,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R Z1653 u92 92),(R u37 (R u21 Z2719 21) 37),(R (R Z3930 u76 76) u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 Z1908 37),(R u121 Z2941 121),Z4082⟩,⟨(R u85 Z1108 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3262,(R u85 Z1108 85)⟩,⟨(R u21 Z1455 21),(R Z2404 u15 15),Z3612,(R u21 Z1455 21)⟩⟩,⟨⟨Z469,Z1729,Z2797,Z3999⟩,⟨Z926,(R u37 Z1969 37),(R u121 Z3027 121),Z4100⟩,⟨(R u85 Z1159 85),Z2261,(R u120 Z3307 120),(R u85 Z1159 85)⟩,⟨(R Z1521 u14 14),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690,(R Z1521 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u78 Z1532 78),Z2484,Z3747⟩,⟨(R Z480 u14 14),(R u100 Z1750 100),(R Z2827 u56 56),Z4011⟩,⟨(R Z934 u81 81),(R Z1983 u167 167),Z3052,Z4116⟩,⟨Z1190,(R u37 Z2278 37),Z3318,Z1190⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1574 u15 15) u27 27),(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨(R u78 Z706 78),(R u100 Z1849 100),(R u120 Z2899 120),(R Z4033 u20 20)⟩,⟨(R (R Z1040 u92 92) u116 116),(R u100 Z2044 100),(R u121 Z3143 121),Z4134⟩,⟨(R u120 Z1228 120),Z2346,Z3417,(R u120 Z1228 120)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R u91 (R u79 Z1598 79) 91),Z2639,Z3913⟩,⟨Z796,(R u101 Z1890 101),(R u121 Z2930 121),Z4068⟩,⟨Z1076,(R u57 Z2070 57),Z3211,Z4153⟩,⟨(R Z1335 u92 92),(R u78 Z2373 78),Z3525,(R Z1335 u92 92)⟩⟩,⟨⟨(R Z377 u136 136),(R Z1658 u92 92),(R u101 (R u85 Z2746 85) 101),(R Z3935 u76 76)⟩,⟨Z900,(R u101 Z1933 101),(R u121 Z2973 121),Z4087⟩,⟨(R u21 Z1130 21),Z2165,Z3294,(R u21 Z1130 21)⟩,⟨(R u85 Z1482 85),Z2416,Z3641,(R u85 Z1482 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u78 Z1538 78),Z2488,Z3754⟩,⟨(R u78 Z503 78),(R u100 Z1754 100),(R u120 Z2838 120),(R Z4019 u20 20)⟩,⟨Z969,(R u101 Z1996 101),(R (R Z3102 u92 92) u116 116),Z4121⟩,⟨Z1214,(R u37 Z2290 37),Z3323,Z1214⟩⟩,⟨⟨(R u65 Z68 65),Z1583,(R Z2589 u116 116),Z3868⟩,⟨(R u78 Z719 78),(R u100 Z1862 100),(R u120 (R Z2907 u116 116) 120),Z4039⟩,⟨(R u21 Z1049 21),(R u100 Z2048 100),Z3178,Z4139⟩,⟨(R u57 Z1254 57),Z2356,Z3488,(R u57 Z1254 57)⟩⟩,⟨⟨(R u100 Z186 100),Z1609,(R Z2645 u116 116),(R Z3920 u76 76)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1896 101),(R u121 Z2934 121),Z4072⟩,⟨(R u21 Z1081 21),(R u121 Z2096 121),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4159⟩,⟨Z1339,Z2383,Z3560,Z1339⟩⟩,⟨⟨Z404,(R u37 (R u1 Z1677 1) 37),(R Z2776 u56 56),(R Z3981 u20 20)⟩,⟨(R Z906 u20 20),(R u101 Z1939 101),(R u121 Z2977 121),Z4091⟩,⟨(R u21 Z1142 21),Z2169,(R u120 Z3299 120),(R u21 Z1142 21)⟩,⟨Z1501,(R u79 Z2428 79),Z3661,Z1501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u78 Z1542 78),(R Z2537 u81 81),Z3769⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1782,(R u120 Z2842 120),(R (R Z4024 u20 20) u107 107)⟩,⟨Z1016,Z2009,(R u57 Z3106 57),(R Z4125 u107 107)⟩,⟨(R u120 Z1218 120),Z2325,Z3351,(R u120 Z1218 120)⟩⟩,⟨⟨Z87,(R u79 Z1587 79),(R Z2593 u116 116),Z3901⟩,⟨(R u79 (R u75 Z751 75) 79),(R (R u100 Z1869 100) u116 116),(R u120 (R Z2911 u116 116) 120),Z4043⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2052,(R (R (R Z3184 u58 58) u64 64) u190 190),Z4143⟩,⟨(R u121 (R u91 Z1274 91) 121),(R u78 Z2365 78),Z3500,(R u121 (R u91 Z1274 91) 121)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1630 u64 64) u160 160),Z2700,(R Z3926 u76 76)⟩,⟨(R u79 Z813 79),Z1905,(R u121 Z2938 121),Z4077⟩,⟨(R u85 Z1104 85),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3259,Z4166⟩,⟨Z1447,Z2390,Z3608,Z1447⟩⟩,⟨⟨Z459,(R u101 (R u65 Z1703 65) 101),(R u120 Z2793 120),Z3990⟩,⟨Z923,(R u37 Z1959 37),(R u121 Z2981 121),Z4097⟩,⟨(R Z1154 u151 151),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R u120 Z3304 120),(R Z1154 u151 151)⟩,⟨Z1513,Z2444,Z3668,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u78 Z1546 78),Z2553,Z3816⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1797 100),Z2858,(R Z4028 u20 20)⟩,⟨(R Z1036 u92 92),(R (R Z2032 u36 36) u56 56),(R u57 Z3118 57),(R Z4130 u107 107)⟩,⟨(R u120 Z1223 120),Z2335,Z3380,(R u120 Z1223 120)⟩⟩,⟨⟨(R u1 Z104 1),(R u91 Z1592 91),(R (R Z2616 u59 59) u179 179),(R Z3908 u107 107)⟩,⟨(R u79 Z774 79),(R u37 Z1879 37),(R u57 Z2926 57),Z4048⟩,⟨(R u85 Z1066 85),(R u120 (R u100 Z2056 100) 120),Z3207,Z4148⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2369,Z3519,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1654 u92 92),(R u37 (R u21 Z2720 21) 37),(R Z3931 u76 76)⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 Z1910 37),(R u121 Z2942 121),(R Z4083 u107 107)⟩,⟨(R u85 Z1109 85),Z2144,Z3263,(R u85 Z1109 85)⟩,⟨(R u21 Z1458 21),(R Z2406 u15 15),Z3613,(R u21 Z1458 21)⟩⟩,⟨⟨Z473,Z1732,Z2804,Z4001⟩,⟨Z927,(R u37 Z1970 37),(R u121 (R u91 Z3029 91) 121),Z4101⟩,⟨(R u85 Z1168 85),(R u100 Z2263 100),(R u120 Z3308 120),(R u85 Z1168 85)⟩,⟨(R Z1524 u14 14),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3694,(R Z1524 u14 14)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),Z1533,Z2485,Z3749⟩,⟨(R Z481 u14 14),(R u100 Z1751 100),(R Z2829 u56 56),Z4013⟩,⟨Z936,(R u101 Z1985 101),Z3090,Z4117⟩,⟨Z1196,(R u37 Z2281 37),Z3319,Z1196⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1579 u15 15) u27 27),(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨(R u78 Z709 78),(R u100 Z1853 100),(R u120 Z2901 120),Z4035⟩,⟨(R (R Z1041 u92 92) u116 116),(R u120 Z2045 120),(R u121 Z3144 121),Z4135⟩,⟨Z1235,(R Z2351 u14 14),Z3420,Z1235⟩⟩,⟨⟨Z179,(R u79 Z1599 79),(R Z2641 u116 116),Z3915⟩,⟨Z797,(R u101 Z1891 101),(R u121 Z2931 121),(R Z4069 u107 107)⟩,⟨(R u21 Z1077 21),(R u57 Z2076 57),Z3231,Z4156⟩,⟨(R Z1336 u92 92),(R u78 Z2374 78),Z3546,(R Z1336 u92 92)⟩⟩,⟨⟨Z400,Z1659,Z2753,(R Z3937 u76 76)⟩,⟨Z901,(R u101 Z1934 101),(R u121 Z2974 121),Z4088⟩,⟨(R u21 Z1131 21),Z2166,(R u120 Z3295 120),(R u21 Z1131 21)⟩,⟨(R u85 Z1487 85),(R u79 Z2417 79),Z3645,(R u85 Z1487 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1539,(R u57 Z2490 57),Z3756⟩,⟨(R u78 Z504 78),Z1758,(R u120 Z2839 120),(R Z4020 u20 20)⟩,⟨(R u91 Z971 91),(R u101 Z1997 101),(R (R Z3103 u92 92) u116 116),Z4122⟩,⟨(R u120 Z1215 120),(R Z2299 u173 173),Z3325,(R u120 Z1215 120)⟩⟩,⟨⟨(R u65 Z69 65),(R u91 Z1584 91),(R Z2590 u116 116),(R Z3895 u76 76)⟩,⟨(R u78 Z720 78),(R (R u100 Z1865 100) u116 116),(R u120 (R Z2908 u116 116) 120),(R Z4040 u107 107)⟩,⟨(R u21 Z1050 21),(R u120 (R u100 Z2049 100) 120),(R (R (R Z3179 u58 58) u64 64) u190 190),Z4140⟩,⟨(R Z1256 u27 27),Z2358,Z3489,(R Z1256 u27 27)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1620,Z2646,(R (R Z3922 u20 20) u76 76)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1898 101),(R u121 Z2935 121),Z4073⟩,⟨(R u21 Z1083 21),(R (R Z2112 u73 73) u107 107),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4160⟩,⟨(R Z1340 u92 92),Z2385,Z3561,(R Z1340 u92 92)⟩⟩,⟨⟨Z405,(R u37 (R u1 Z1678 1) 37),(R u120 Z2790 120),Z3983⟩,⟨Z920,(R u101 Z1941 101),(R u121 Z2978 121),Z4092⟩,⟨(R u21 Z1143 21),Z2181,Z3300,(R u21 Z1143 21)⟩,⟨Z1504,Z2435,Z3663,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u78 Z1543 78),Z2541,Z3793⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1785,Z2849,(R Z4025 u20 20)⟩,⟨Z1018,Z2011,(R u57 Z3111 57),(R Z4126 u107 107)⟩,⟨Z1219,Z2329,Z3352,Z1219⟩⟩,⟨⟨(R u1 Z91 1),Z1588,Z2594,Z3903⟩,⟨(R u79 (R u75 Z757 75) 79),(R (R u100 Z1870 100) u116 116),(R u57 Z2923 57),Z4044⟩,⟨(R u85 Z1060 85),(R u120 Z2053 120),Z3204,Z4145⟩,⟨Z1288,Z2366,Z3501,Z1288⟩⟩,⟨⟨(R u78 Z291 78),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),(R Z3927 u76 76)⟩,⟨(R u78 Z818 78),(R u37 Z1906 37),(R u121 Z2939 121),Z4078⟩,⟨(R u85 Z1106 85),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3260,Z4167⟩,⟨(R u21 Z1449 21),Z2394,Z3610,(R u21 Z1449 21)⟩⟩,⟨⟨Z462,(R u101 (R u65 Z1704 65) 101),(R u120 Z2794 120),Z3995⟩,⟨Z924,(R u37 Z1960 37),(R u121 Z2982 121),Z4098⟩,⟨(R u85 Z1156 85),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R u120 Z3305 120),(R u85 Z1156 85)⟩,⟨Z1515,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670,Z1515⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1553,Z2557,Z3820⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1817 u67 67) u107 107),(R u120 Z2887 120),(R Z4029 u20 20)⟩,⟨(R (R Z1037 u92 92) u116 116),(R (R Z2034 u36 36) u56 56),(R u121 Z3132 121),(R Z4131 u107 107)⟩,⟨(R u120 Z1224 120),Z2340,Z3390,(R u120 Z1224 120)⟩⟩,⟨⟨Z141,(R u79 Z1595 79),(R (R Z2618 u59 59) u179 179),Z3909⟩,⟨Z777,(R u37 Z1882 37),(R u57 Z2927 57),Z4049⟩,⟨(R u85 Z1068 85),(R u120 Z2057 120),Z3208,Z4149⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u78 Z2370 78),Z3521,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1655 u92 92),(R u101 (R u85 Z2736 85) 101),(R Z3932 u76 76)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1911 37),(R u121 Z2943 121),(R Z4084 u107 107)⟩,⟨(R u85 Z1111 85),Z2147,Z3291,(R u85 Z1111 85)⟩,⟨(R u85 Z1475 85),(R Z2408 u15 15),Z3632,(R u85 Z1475 85)⟩⟩,⟨⟨Z474,(R Z1734 u36 36),Z2806,Z4003⟩,⟨Z929,(R u37 Z1971 37),(R u121 Z3036 121),Z4102⟩,⟨(R u85 Z1170 85),(R u100 Z2266 100),(R u120 Z3310 120),(R u85 Z1170 85)⟩,⟨Z1527,Z2470,Z3703,Z1527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u78 Z1536 78),Z2486,Z3752⟩,⟨(R Z484 u14 14),(R u100 Z1752 100),(R Z2830 u56 56),Z4015⟩,⟨(R (R Z957 u20 20) u27 27),(R u101 Z1986 101),(R Z3099 u116 116),Z4118⟩,⟨(R (R Z1205 u20 20) u56 56),(R u37 Z2284 37),Z3321,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z66 65),(R u91 Z1580 91),(R (R Z2566 u58 58) u178 178),Z3854⟩,⟨(R u78 Z712 78),(R u100 Z1857 100),(R u120 Z2905 120),Z4036⟩,⟨(R u21 Z1045 21),Z2046,Z3158,Z4136⟩,⟨(R u57 Z1242 57),(R Z2353 u14 14),Z3443,(R u57 Z1242 57)⟩⟩,⟨⟨(R u100 Z180 100),Z1606,(R Z2642 u116 116),Z3916⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1894 101),(R u121 Z2932 121),Z4070⟩,⟨(R u21 Z1078 21),(R u57 Z2080 57),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4157⟩,⟨(R Z1337 u92 92),(R u78 Z2375 78),Z3557,(R Z1337 u92 92)⟩⟩,⟨⟨Z401,(R u37 (R u1 Z1666 1) 37),Z2770,(R Z3938 u76 76)⟩,⟨Z903,(R u101 Z1937 101),(R u121 Z2975 121),Z4089⟩,⟨(R u21 Z1133 21),Z2167,Z3296,(R u21 Z1133 21)⟩,⟨Z1496,(R u79 Z2418 79),Z3649,Z1496⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u81 81),(R u78 Z1540 78),Z2511,Z3757⟩,⟨Z505,Z1763,(R u120 Z2840 120),(R Z4021 u20 20)⟩,⟨(R u91 Z980 91),(R u101 Z1998 101),(R (R Z3104 u92 92) u116 116),Z4123⟩,⟨Z1216,(R u101 Z2304 101),Z3327,Z1216⟩⟩,⟨⟨(R u65 Z70 65),(R u91 (R u79 Z1585 79) 91),(R Z2591 u116 116),Z3898⟩,⟨(R u78 Z721 78),(R (R u100 Z1867 100) u116 116),(R u120 Z2909 120),Z4041⟩,⟨(R u21 Z1052 21),(R u100 Z2050 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z4141⟩,⟨(R u121 (R u91 Z1265 91) 121),(R u78 Z2359 78),Z3491,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2649,(R Z3923 u76 76)⟩,⟨(R u79 Z811 79),(R u101 Z1901 101),(R u121 Z2936 121),Z4074⟩,⟨(R u21 Z1085 21),Z2117,Z3246,Z4161⟩,⟨(R u91 (R u75 Z1384 75) 91),Z2387,Z3598,(R u91 (R u75 Z1384 75) 91)⟩⟩,⟨⟨(R u1 Z414 1),(R u101 (R u65 Z1692 65) 101),(R u120 Z2791 120),Z3987⟩,⟨Z921,Z1957,(R u121 Z2979 121),Z4093⟩,⟨(R u21 Z1144 21),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u120 Z3301 120),(R u21 Z1144 21)⟩,⟨Z1507,Z2437,Z3665,Z1507⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1544,Z2547,Z3810⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R Z1787 u36 36),Z2850,(R Z4026 u20 20)⟩,⟨Z1021,Z2020,(R u57 Z3112 57),(R Z4127 u107 107)⟩,⟨(R u120 Z1221 120),Z2330,Z3353,(R u120 Z1221 120)⟩⟩,⟨⟨(R u1 Z92 1),(R u79 Z1589 79),Z2600,Z3905⟩,⟨(R u79 (R u75 Z761 75) 79),(R u37 Z1873 37),(R u57 Z2924 57),Z4045⟩,⟨(R u85 Z1062 85),(R u120 (R u100 Z2054 100) 120),Z3205,Z4146⟩,⟨Z1305,Z2367,Z3505,Z1305⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),(R Z3929 u76 76)⟩,⟨(R u78 Z819 78),(R u37 Z1907 37),(R u121 Z2940 121),Z4081⟩,⟨(R u85 Z1107 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3261,(R u85 Z1107 85)⟩,⟨(R u21 Z1452 21),Z2399,Z3611,(R u21 Z1452 21)⟩⟩,⟨⟨Z463,Z1712,(R u120 Z2795 120),(R Z3997 u107 107)⟩,⟨Z925,(R u37 Z1961 37),(R u121 Z3026 121),Z4099⟩,⟨(R u85 Z1157 85),(R u100 Z2260 100),Z3306,(R u85 Z1157 85)⟩,⟨Z1518,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689,Z1518⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1557,Z2560,Z3821⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1846 100),(R u120 Z2894 120),(R Z4031 u20 20)⟩,⟨(R Z1038 u116 116),(R u100 Z2042 100),(R u121 Z3137 121),(R Z4132 u107 107)⟩,⟨(R u120 Z1226 120),Z2341,Z3412,(R u120 Z1226 120)⟩⟩,⟨⟨Z146,(R u91 (R u79 Z1596 79) 91),(R (R Z2619 u59 59) u179 179),Z3910⟩,⟨Z794,(R u37 (R Z1888 u5 5) 37),(R u57 Z2928 57),Z4065⟩,⟨(R u85 Z1073 85),Z2064,Z3209,Z4151⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R u78 Z2371 78),Z3522,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u79 Z346 79),Z1656,(R u101 (R u85 Z2742 85) 101),(R Z3933 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1913 37),(R u121 Z2944 121),Z4085⟩,⟨(R u85 Z1112 85),Z2156,(R u120 Z3292 120),(R u85 Z1112 85)⟩,⟨(R u85 Z1478 85),Z2411,Z3635,(R u85 Z1478 85)⟩⟩,⟨⟨Z475,(R Z1735 u36 36),Z2823,Z4005⟩,⟨(R Z930 u81 81),(R u37 Z1972 37),(R u121 (R u91 Z3038 91) 121),(R Z4114 u107 107)⟩,⟨Z1180,(R (R Z2272 u76 76) u107 107),Z3313,Z1180⟩,⟨(R u78 Z1529 78),Z2482,Z3742,(R u78 Z1529 78)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
