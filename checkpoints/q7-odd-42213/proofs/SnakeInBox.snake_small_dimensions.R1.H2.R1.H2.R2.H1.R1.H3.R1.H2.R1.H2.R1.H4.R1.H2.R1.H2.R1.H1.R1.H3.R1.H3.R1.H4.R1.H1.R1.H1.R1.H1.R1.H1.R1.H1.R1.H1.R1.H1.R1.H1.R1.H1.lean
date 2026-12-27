import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2743081 : Store4 := (node (node (node (node (node (node (lf 141838207991812) (lf 1867876) (lf 141838207991812) (lf 141838207991812)) (lf 7315234853) (lf 8781650092566125265038) (lf 2015464)) (node (lf 6198790635083801870468) (lf 1482805) (lf 104576584825608357357961242) (lf 3359007)) (node (lf 47832446984199) (lf 139101174472877) (lf 15436906723) (lf 3318163)) (node (lf 55528894341157) (lf 127008023060679) (lf 139104396091565) (lf 131951596797976))) (node (node (lf 11074183301) (lf 11879702695) (lf 132505178595529) (lf 141304224653533)) (node (lf 7674638256168252850312) (lf 846776247694688404) (lf 15101305051) (lf 3244331)) (node (lf 1261021641035644936) (lf 106115691405495) (lf 1062977070777794724) (lf 3457383)) (node (lf 56628003282983) (lf 128106595147973) (lf 131957436039342) (lf 100066832859176))) (node (node (lf 11208417415) (lf 62126769446953) (lf 6107619411) (lf 1157563658807279808)) (node (lf 29139004497941) (lf 4228358203) (lf 53332690001999) (lf 3350935)) (node (lf 1286173) (lf 141300197728433) (lf 15638257893) (lf 3424627)) (node (lf 127005875298439) (lf 1794255) (lf 8892402629997261095088) (lf 126456051843126))) (node (node (lf 84122371432583) (lf 106114751733905) (lf 52232641372183) (lf 3178761)) (node (lf 12147925125) (lf 68723839311925) (lf 193520556802128) (lf 3539273)) (node (lf 106113677893785) (lf 15369576645) (lf 8855486620552901755048) (lf 105562780467216)) (node (lf 128104447385737) (lf 15906611405) (lf 2056403) (lf 131954818023496)))) (node (node (node (node (lf 9798992004) (lf 1966192) (lf 9798992004) (lf 9798992004)) (lf 15906250925) (lf 62128917192783) (lf 8389615675)) (node (lf 9887797121270329483268) (lf 11363464594523139899412) (lf 14967070931) (lf 3309861)) (node (lf 118207768879239) (lf 139100905971869) (lf 1603340847750594596) (lf 3473761)) (node (lf 99517413531813) (lf 127008023044231) (lf 1135039063399170220) (lf 98966515908636))) (node (node (lf 1006706695) (lf 12819226767) (lf 132505178595473) (lf 1153060609606910140)) (node (lf 10134659219) (lf 1396149973036711974) (lf 139103053766813) (lf 3375413)) (node (lf 88520954929289) (lf 1581121) (lf 1612349146651181094) (lf 3342701)) (node (lf 56628540203047) (lf 128107132035269) (lf 1657386792662171728) (lf 131952670539816))) (node (node (lf 13745036271623) (lf 91882494649641645491191824) (lf 1794259) (lf 3227907)) (node (lf 10182836931262867980292) (lf 12685107355) (lf 123710025195735) (lf 3473729)) (node (lf 10478164998020038557708) (lf 1153027620231151792) (lf 15638257865) (lf 3449251)) (node (lf 1384489) (lf 6241787981) (lf 1007715) (lf 109964048269376))) (node (node (lf 110511187370119) (lf 8855301943827497320592) (lf 1540282755446259734) (lf 3178773)) (node (lf 30238247673875) (lf 33538661785629) (lf 141302345490593) (lf 3260747)) (node (lf 123708011454621) (lf 15369543813) (lf 62129722662957) (lf 126453501706256)) (node (lf 1044928033423917192) (lf 6376005711) (lf 1728691) (lf 126458199326806)))) (node (node (node (lf 2483200005) (lf 15906349229) (lf 62128917192781) (lf 138555311210682)) (node (lf 9961593105863934074886) (lf 11363464594523139899412) (lf 68725987057755) (lf 3326247)) (node (lf 819738705199775878) (lf 1564735) (lf 128108474425509) (lf 3375461)) (node (lf 125906229436549) (lf 1646665) (lf 62129856897071) (lf 117658213859356))) (node (node (lf 2617434119) (lf 62125695688745) (lf 132506252353741) (lf 17249050865)) (node (lf 12013723795) (lf 11437260579116744491030) (lf 16980353229) (lf 3506485)) (node (lf 87971199090824) (lf 175926223028284) (lf 128108608643271) (lf 3375473)) (node (lf 10847144912193109417990) (lf 8560226109437932765320) (lf 1657386792527724592) (lf 123157382692916))) (node (node (lf 22541666164741) (lf 106114751783057) (lf 14832787653) (lf 3326211)) (node (lf 12147925139) (lf 35738222026805) (lf 123160269340878) (lf 3227973)) (node (lf 121508719763613) (lf 1613893) (lf 132506789388457) (lf 3416479)) (node (lf 10920688686960707141640) (lf 7315628109) (lf 811059) (lf 126456722931776))) (node (node (lf 110510650499205) (lf 3557187603) (lf 1108007568553951382) (lf 3424537)) (node (lf 5838675991) (lf 106115557187765) (lf 1153045214564942032) (lf 3211601)) (node (lf 123708011454609) (lf 56630151028807) (lf 68726792429613) (lf 92369177608216)) (node (lf 1433773) (lf 7449862223) (lf 2023607) (lf 125359358771296)))) (node (node (node (lf 10000343173) (lf 7449485359) (lf 62127843385361) (lf 1711436586065690684)) (node (lf 6493974569610265067656) (lf 103915996881045) (lf 53332555702301) (lf 3457321)) (node (lf 13745439023113) (lf 4362592311) (lf 1062977070778040516) (lf 3506533)) (node (lf 1026919682362613892) (lf 1477220814650114056) (lf 132507192058031) (lf 131951865233436))) (node (node (lf 11208302727) (lf 62125695672361) (lf 132505178546321) (lf 141304224686273)) (node (lf 15944596496403) (lf 1107989974220161174) (lf 9298167940976811278492) (lf 3424567)) (node (lf 102265051635858) (lf 106115691421857) (lf 8781695141208057757862) (lf 3482023)) (node (lf 100616656707719) (lf 745549) (lf 141303419347121) (lf 109963377180726))) (node (node (lf 40133852274697) (lf 97318390276241) (lf 14765670548) (lf 3482023)) (node (lf 10268876933) (lf 68723570860085) (lf 1585320401457348688) (lf 3408201)) (node (lf 8117414157133615890572) (lf 1459221259950268420) (lf 16175145161) (lf 3539325)) (node (lf 92919941079177) (lf 15906513101) (lf 2023651) (lf 117661166649416))) (node (node (lf 92919001391241) (lf 12550840499) (lf 6241869907) (lf 3375389)) (node (lf 3691175955) (lf 139100906021021) (lf 1153045214430625952) (lf 3490135)) (node (lf 55528357437477) (lf 56630687948871) (lf 139104396091621) (lf 117657945423896)) (node (lf 1417261) (lf 14966972615) (lf 17249001705) (lf 1835104))))) (node (node (node (node (node (lf 1106053) (lf 131956831289446) (lf 1106053) (lf 1106053)) (lf 7315234829) (lf 1712209) (lf 2097384)) (node (lf 7379454313395251101828) (lf 33538661834773) (lf 14967087323) (lf 3490079)) (node (lf 100615582834835) (lf 139101174472861) (lf 1876069) (lf 3375457)) (node (lf 55528894275589) (lf 118210990497927) (lf 139104127590605) (lf 138548666662936))) (node (node (lf 13221666949) (lf 12819243183) (lf 114912858284177) (lf 141304224522429)) (node (lf 7674638256168252833928) (lf 103366241058964) (lf 139103322218715) (lf 3309867)) (node (lf 153933305790472) (lf 106115691372719) (lf 1892455) (lf 3506535)) (node (lf 30239321546759) (lf 128107132035271) (lf 131407076245678) (lf 105564391079976))) (node (node (lf 13355901063) (lf 62125695639569) (lf 5839151123) (lf 3162371)) (node (lf 29138736029701) (lf 4094124083) (lf 6510338135) (lf 3375425)) (node (lf 51129237069845) (lf 141300197728417) (lf 128108608659625) (lf 3506547)) (node (lf 819750800968704134) (lf 14631420108) (lf 9445818464107209818288) (lf 131953610063926))) (node (node (lf 92918464454791) (lf 132504104607913) (lf 1540282755446358086) (lf 3227913)) (node (lf 6641530511650192507012) (lf 35738221912093) (lf 141302345490653) (lf 3162443)) (node (lf 123705863938201) (lf 13490495621) (lf 1941613) (lf 109960827043856)) (node (lf 792726454291169416) (lf 8707854109071898083468) (lf 2056371) (lf 138551887888456)))) (node (node (node (node (lf 1409359877) (lf 2064508) (lf 1409359877) (lf 1409359877)) (lf 12684992677) (lf 53331750412305) (lf 8255135803)) (node (lf 86321394720901) (lf 1387141674136125476) (lf 16846151899) (lf 3211559)) (node (lf 118209782161559) (lf 139100905906333) (lf 1603336999258325028) (lf 3490145)) (node (lf 125905692598437) (lf 963883583378350214) (lf 1135037413527748780) (lf 100066027552796))) (node (node (lf 1543577607) (lf 16040583343) (lf 123709085556937) (lf 1153060609606779068)) (node (lf 10403094675) (lf 1396149973036711958) (lf 15101305037) (lf 3391797)) (node (lf 87971199107220) (lf 35738356260913) (lf 1612345298024710182) (lf 3211631)) (node (lf 56628540137479) (lf 128106595131529) (lf 1657386792662171696) (lf 1376296))) (node (node (lf 22541666164743) (lf 106114751783081) (lf 1728659) (lf 3252619)) (node (lf 99516071190675) (lf 16845873339) (lf 123710025162959) (lf 3506497)) (node (lf 88521223397525) (lf 1153027620231151776) (lf 15638257833) (lf 3187075)) (node (lf 26940786663461) (lf 7315529805) (lf 1007699) (lf 117660629778496))) (node (node (lf 110512261111943) (lf 1466419) (lf 135804653068487) (lf 3277077)) (node (lf 47830433718291) (lf 68723570810925) (lf 141302345474257) (lf 3293515)) (node (lf 106113677861009) (lf 1026932878649892996) (lf 68727060930637) (lf 131951059927056)) (node (lf 1044931881915957384) (lf 7449747535) (lf 1126035161941164210) (lf 131955757547606)))) (node (node (node (lf 4630683653) (lf 1433647) (lf 53331750395921) (lf 2072701)) (node (lf 113811198713999) (lf 1387141674136010772) (lf 53332555816989) (lf 3375401)) (node (lf 963853893275631750) (lf 35738356244535) (lf 130307766132933) (lf 3391845)) (node (lf 810742502202318980) (lf 40136939708425) (lf 1648379043718479918) (lf 123155772080156))) (node (node (lf 4764917767) (lf 35737416622097) (lf 123709085556881) (lf 17249050849)) (node (lf 14161207443) (lf 105015642742935) (lf 14832738461) (lf 3522869)) (node (lf 1946378259) (lf 175926223028272) (lf 128108608413863) (lf 3408241)) (node (lf 100617059377319) (lf 1044945627757707400) (lf 141303419363565) (lf 131953475846196))) (node (node (lf 40133852209157) (lf 132504104607919) (lf 14161584277) (lf 3350935)) (node (lf 86321931657349) (lf 35738222026781) (lf 1843297) (lf 3293509)) (node (lf 121508719730829) (lf 55530505183301) (lf 15638241481) (lf 3441021)) (node (lf 1333088032240467976) (lf 7315496973) (lf 679987) (lf 131954281152576))) (node (node (lf 92919001325701) (lf 3959873587) (lf 1108003719927611542) (lf 3473689)) (node (lf 30238247673863) (lf 139101174472891) (lf 1013431976714698912) (lf 3359063)) (node (lf 1008911880453062800) (lf 56630687899719) (lf 68726792233005) (lf 100065759117336)) (node (lf 1532077) (lf 14027448519) (lf 16577781975) (lf 126458870415456)))) (node (node (node (lf 11074084997) (lf 4228243495) (lf 62128917192721) (lf 1711436586065559612)) (node (lf 7674566190327676371080) (lf 103366241173668) (lf 68725987057693) (lf 3506473)) (node (lf 1261021641035644936) (lf 4362592303) (lf 1062977070778040484) (lf 3539301)) (node (lf 1026919682631049348) (lf 1477224663142154248) (lf 132507191861423) (lf 138548935098396))) (node (node (lf 13355786375) (lf 35737416605713) (lf 8855446076609906966728) (lf 17248952545)) (node (lf 29138736029715) (lf 1107986125593821334) (lf 1826911) (lf 3473719)) (node (lf 119857237680274) (lf 141300197744817) (lf 9076843046387410583718) (lf 3506545)) (node (lf 127005875314855) (lf 181425459019852) (lf 141303419117745) (lf 117659958689846))) (node (node (lf 40134926016521) (lf 132503030833321) (lf 14094467220) (lf 3514795)) (node (lf 12147957909) (lf 68723570860061) (lf 193520556818524) (lf 3424585)) (node (lf 1288081174635429910) (lf 13758963909) (lf 16175145129) (lf 3383707)) (node (lf 128104447402149) (lf 14027432077) (lf 2023635) (lf 123158724870216))) (node (node (lf 110511187435657) (lf 12148170899) (lf 8255152219) (lf 3391773)) (node (lf 47832446984211) (lf 106115557138605) (lf 1859683) (lf 3539287)) (node (lf 29139809902597) (lf 56630687883271) (lf 132507057823949) (lf 123155503644696)) (node (lf 3288703013) (lf 16040714439) (lf 17181884648) (lf 126459138850916))))) (node (node (node (node (node (lf 1204357) (lf 138553901154406) (lf 1204357) (lf 1204357)) (lf 11879686309) (lf 53331750412361) (lf 2056315)) (node (lf 24740957921293) (lf 29140480991253) (lf 16846135515) (lf 3178789)) (node (lf 118207768879251) (lf 103915996946589) (lf 59930162274341) (lf 3408225)) (node (lf 10773132750418941878276) (lf 127007083520135) (lf 139104127590573) (lf 1245208))) (node (node (lf 13221798021) (lf 11879702671) (lf 132506252353743) (lf 139104127525053)) (node (lf 1543675923) (lf 1499191) (lf 16980353243) (lf 3326251)) (node (lf 153933305774088) (lf 105565935583406) (lf 61029808136231) (lf 3539303)) (node (lf 56628540153895) (lf 114912455614601) (lf 1974385) (lf 109962437656616))) (node (node (lf 13356032135) (lf 62126769446929) (lf 6107586579) (lf 3187075)) (node (lf 29139004465157) (lf 4228341787) (lf 6510338127) (lf 3408193)) (node (lf 51131384569877) (lf 141300197630113) (lf 16175145191) (lf 3539315)) (node (lf 1035923583082487942) (lf 1679437) (lf 9445818464106941382832) (lf 138550679928886))) (node (node (lf 110510650499207) (lf 132503030800529) (lf 1540282755446358038) (lf 3244301)) (node (lf 1237015) (lf 68723839311917) (lf 123710025212065) (lf 3195211)) (node (lf 106113677893777) (lf 125907571875973) (lf 68727060930661) (lf 117657408552976)) (node (lf 1044931881915957412) (lf 1695823) (lf 1859795) (lf 1638472)))) (node (node (node (lf 2483101701) (lf 15906218149) (lf 53331750395977) (lf 16980599003)) (node (lf 112710479093893) (lf 1387141674136125460) (lf 9224371956933029675162) (lf 3227943)) (node (lf 118209782145171) (lf 7084401006900703232156) (lf 13134568224772871192612) (lf 3514795)) (node (lf 99517145063557) (lf 1035941177416278150) (lf 1957999) (lf 105563585773596))) (node (node (lf 2617319431) (lf 1450033) (lf 132505178579145) (lf 1139548160517701820)) (node (lf 12013707411) (lf 1396146124410372118) (lf 16980386013) (lf 3424565)) (node (lf 84122707067016) (lf 1441187619047702576) (lf 1612349146650951718) (lf 3285391)) (node (lf 10846928735012546469894) (lf 1044949476249747652) (lf 13577312605488510795824) (lf 100067638165556))) (node (node (lf 40133852209159) (lf 97318524493969) (lf 14698602707) (lf 3260675)) (node (lf 10268876947) (lf 9224227824150620029082) (lf 123160269373654) (lf 3522881)) (node (lf 103914654638229) (lf 1153027620231053472) (lf 16175145189) (lf 3219847)) (node (lf 26940786647049) (lf 6241755205) (lf 1007667) (lf 123158187999296))) (node (node (lf 84122371432581) (lf 3691421747) (lf 1108007568553951430) (lf 3375385)) (node (lf 1677910023) (lf 68723570810909) (lf 141302345474209) (lf 3342667)) (node (lf 123705863905425) (lf 1630279) (lf 68727060930605) (lf 138548129792016)) (node (lf 1044931881915941000) (lf 6375989319) (lf 2023655) (lf 138552827412566)))) (node (node (node (lf 4630814725) (lf 3288719399) (lf 62128917192777) (lf 68726792364093)) (node (lf 113261375774854) (lf 103915996995749) (lf 68725718605853) (lf 3408169)) (node (lf 963870385950048390) (lf 4362592315) (lf 130307766132901) (lf 3424613)) (node (lf 1026919682631073957) (lf 1477224663142154308) (lf 1648378493358686254) (lf 125354795368476))) (node (node (lf 4765048839) (lf 62126769446959) (lf 132506252353737) (lf 17249050817)) (node (lf 7748434236364146507923) (lf 855784546461073558) (lf 16980353181) (lf 3359031)) (node (lf 3959660571) (lf 175926223011888) (lf 9076870068535266394310) (lf 3441009)) (node (lf 96218610196615) (lf 1044949476249747592) (lf 132507057856689) (lf 1474612))) (node (node (lf 40134925950981) (lf 132503030849681) (lf 14832672917) (lf 3416479)) (node (lf 10537345173) (lf 68723839311931) (lf 53332690051153) (lf 3342661)) (node (lf 8117288054694580748428) (lf 55530236715013) (lf 15638241449) (lf 3473789)) (node (lf 1333091880732508168) (lf 14027432133) (lf 1666398938913718322) (lf 138551351017536))) (node (node (lf 110511187370117) (lf 3691405331) (lf 1108007568553853078) (lf 3490073)) (node (lf 47830433718279) (lf 103916399665309) (lf 1153045214564941984) (lf 3408215)) (node (lf 1351717) (lf 47833655336967) (lf 13429788193594314162220) (lf 105563317338136)) (node (lf 1532079) (lf 14966989007) (lf 16577781943) (lf 131956428636256)))) (node (node (node (lf 13221568645) (lf 7449468967) (lf 101553901283135817486237712) (lf 1711436585126035516)) (node (lf 7674638247921714299016) (lf 103366241173652) (lf 68725718491165) (lf 3522857)) (node (lf 1261021641035644936) (lf 4228341815) (lf 1044961022799544484) (lf 3359079)) (node (lf 1368103) (lf 1477224663142137864) (lf 131407143362735) (lf 1277980))) (node (node (lf 10134610055) (lf 62126769446957) (lf 8855446076609906966672) (lf 17248952513)) (node (lf 29139004465171) (lf 1107989974220062870) (lf 53332690034775) (lf 3506487)) (node (lf 119859250954395) (lf 141300197744801) (lf 9076870068535266164902) (lf 3539313)) (node (lf 100617059360903) (lf 1695949) (lf 9445818464107210014928) (lf 123157516910646))) (node (node (lf 40134926082057) (lf 106114751766673) (lf 14765555860) (lf 3547567)) (node (lf 10537312389) (lf 35738221977645) (lf 1585320401457348688) (lf 3457353)) (node (lf 1288081174635397134) (lf 125907840344261) (lf 132506789159081) (lf 85771570872336)) (node (lf 97318121808009) (lf 14832738501) (lf 2023603) (lf 125357748158536))) (node (node (lf 110512261177481) (lf 12550856883) (lf 6376087635) (lf 3490077)) (node (lf 3691175943) (lf 106115557138589) (lf 6913040483) (lf 3359067)) (node (lf 55528894308389) (lf 118211393167559) (lf 132507057823917) (lf 125354526933016)) (node (lf 4094042157) (lf 16040845519) (lf 17181884648) (lf 131956697071716))))) (node (node (node (node (node (lf 1204359) (lf 1884262) (lf 1204359) (lf 1204359)) (lf 12685025453) (lf 62127843434569) (lf 8389615707)) (node (lf 42333143965709) (lf 33538661720085) (lf 14832853147) (lf 3227941)) (node (lf 100615582834823) (lf 139100905971885) (lf 1603340847750594628) (lf 3440993)) (node (lf 10773348923201055662084) (lf 127008023109831) (lf 1080994217999302828) (lf 92369446043676))) (node (node (lf 1105927) (lf 12819226791) (lf 123709085573265) (lf 1153060609606910172)) (node (lf 1812111379) (lf 34638307581975) (lf 14832853149) (lf 3178801)) (node (lf 88520954929301) (lf 105015844192430) (lf 1612349146651181126) (lf 3309933)) (node (lf 56627600613383) (lf 128106595147913) (lf 62129722499121) (lf 123156577386536))) (node (node (lf 1122313) (lf 91882494582086001678942224) (lf 1761491) (lf 3195139)) (node (lf 10182728842672787832836) (lf 12819341499) (lf 6376087639) (lf 3440961)) (node (lf 10478164998020038606868) (lf 869299194305052832) (lf 132506789404841) (lf 3252619)) (node (lf 1035927981531652230) (lf 5436448837) (lf 9445818463007429755056) (lf 1490998))) (node (node (lf 92919001325703) (lf 8855301943827497320616) (lf 1540278906820018198) (lf 3293455)) (node (lf 1677910035) (lf 68723839311901) (lf 141302345490641) (lf 3244363)) (node (lf 123705863938193) (lf 15369609413) (lf 62129722662989) (lf 125353990062096)) (node (lf 8560081976655523119240) (lf 5436465223) (lf 1859763) (lf 125358687682646)))) (node (node (node (lf 4630585349) (lf 12684992653) (lf 62127843418185) (lf 16980598971)) (node (lf 918828892453707908) (lf 1387137825643986964) (lf 1810525) (lf 3309863)) (node (lf 118209782145159) (lf 9298023808194401632412) (lf 1603340847750348836) (lf 3539297)) (node (lf 125906229469349) (lf 1035945575865442438) (lf 62129856897103) (lf 109961632350236))) (node (node (lf 4764803079) (lf 35737416622121) (lf 114912724066449) (lf 1153060608667254972)) (node (lf 14161191059) (lf 1396149973036613654) (lf 15101304989) (lf 3473717)) (node (lf 87971199107208) (lf 1441187619047702576) (lf 13208364209366475784230) (lf 3342703)) (node (lf 10847144907794660253702) (lf 936859236700815496) (lf 1657386792661942320) (lf 109963242962996))) (node (node (lf 40134925950983) (lf 132503030849705) (lf 14430134419) (lf 3293443)) (node (lf 10537312403) (lf 1548349) (lf 123160269373646) (lf 3547567)) (node (lf 121506840682645) (lf 1153027620096835744) (lf 132506789388489) (lf 3391869)) (node (lf 1333091880732508196) (lf 7315497029) (lf 811091) (lf 125357211287616))) (node (node (lf 92918464454789) (lf 3959857203) (lf 999917328870719638) (lf 3408153)) (node (lf 3691192343) (lf 68723570745373) (lf 141302345375905) (lf 3178833)) (node (lf 123708011454617) (lf 47834058006599) (lf 68726792429645) (lf 1179664)) (node (lf 163831125229612) (lf 7449731143) (lf 2023639) (lf 1753174)))) (node (node (node (lf 9463472261) (lf 4228259887) (lf 53331750363153) (lf 1711436586065690716)) (node (lf 44533509398537) (lf 99517816152213) (lf 68725987057741) (lf 3424553)) (node (lf 1253401) (lf 35738356211759) (lf 128108474179749) (lf 3457381)) (node (lf 1026915284316102788) (lf 12101424440460528091144) (lf 132507192058063) (lf 126454307012636))) (node (node (lf 10134560903) (lf 35737416605737) (lf 123709085524113) (lf 141304224686305)) (node (lf 1220629) (lf 1107989974220161190) (lf 139103053652125) (lf 3408183)) (node (lf 6107144219) (lf 106115691421873) (lf 9076870068535266394278) (lf 3457393)) (node (lf 127005338443943) (lf 1044949476249731208) (lf 141303419347153) (lf 105565330604086))) (node (node (lf 22541666230281) (lf 106114751766697) (lf 14765670596) (lf 3449251)) (node (lf 99516071190661) (lf 33539064504349) (lf 1585320401457348688) (lf 3375433)) (node (lf 8117414155484147122316) (lf 1459208065542299652) (lf 128108474212521) (lf 3506557)) (node (lf 1333091880732491784) (lf 14832771277) (lf 2056439) (lf 1572928))) (node (node (lf 110512261111941) (lf 12282405043) (lf 6376104027) (lf 3522841)) (node (lf 47832447000599) (lf 139100906021045) (lf 1153045214564843680) (lf 3473751)) (node (lf 29140078370853) (lf 56629748359175) (lf 13429788191944442740780) (lf 109961363914776)) (node (lf 12483674284) (lf 16040730831) (lf 16577650871) (lf 138553498501216)))) (node (node (node (lf 11074117765) (lf 7449600047) (lf 123709085573321) (lf 141304224768189)) (node (lf 7674638256168252850316) (lf 99517749035156) (lf 12839492372788972978204) (lf 3162411)) (node (lf 153933305790484) (lf 4228309039) (lf 1062975421309026468) (lf 3408231)) (node (lf 30239724216359) (lf 114912455614661) (lf 131957436235950) (lf 98967321215016))) (node (node (lf 11208351879) (lf 35737416572945) (lf 1728595) (lf 17248821441)) (node (lf 15944596496389) (lf 1531963) (lf 6510338139) (lf 3522871)) (node (lf 119859250946194) (lf 106115557105825) (lf 9076870067985174806694) (lf 3391859)) (node (lf 127005875364007) (lf 1794253) (lf 9445818464107210014896) (lf 125356540198966))) (node (node (lf 79791760605864921497911300) (lf 132504104607917) (lf 1761367) (lf 3383707)) (node (lf 12147990677) (lf 35738221977629) (lf 193520556818512) (lf 3490121)) (node (lf 88521223381137) (lf 112713432342661) (lf 15638012073) (lf 100065222246416)) (node (lf 128104984289445) (lf 15906480325) (lf 2056419) (lf 126457259802696))) (node (node (lf 110512261243017) (lf 12282388627) (lf 6376087579) (lf 3522845)) (node (lf 5838921751) (lf 139101174472885) (lf 15504023779) (lf 3277149)) (node (lf 55528088969221) (lf 113812943986823) (lf 139104396091597) (lf 126454038577176)) (node (lf 7315267629) (lf 16040714383) (lf 2097398) (lf 138553766936676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x118a406c3190661 0x1304231480f86e6 0x177415e481186f2 0x1d2438342b5856a) (w 0x136c409c671057b 0x205e13b82b8902b 0x1ccc389c7510e25 0x197c37984689033)) (q (w 0x2076091881b8cda 0x130c234481f8986 0x208e3ad86f29043 0x1af429585d10559) (w 0x1be432c865b0e42 0xdcc0d284690dee 0x20963ad86b48cb3 0x47c15588278cda))) (q (q (w 0x1d443a7482984da 0x185c416c7051057 0x125c418c4db105f 0x179c29b48338ade) (w 0x8c1b548358bba 0x189c22b84590af2 0x4e241bc4490c1a 0x4fa055c14b0156)) (q (w 0x4e60aa81590592 0x11620a5c5d308c9 0xaaa0aac6270bc2 0x11d241cc0ff04da) (w 0x116a237c46f0bb6 0x20ee070847586c6 0xb7c41ec0c10519 0x3c4410483f8ba6)))) (q (q (q (w 0x18d431987cc9043 0x1fdc31f87d49083 0x13f429347f79082 0x19ee3a8867a9083) (w 0x202a421c0db08b1 0x21162ff85d70c52 0x2022423c7510d89 0x212630187e50ab2)) (q (w 0x202c425c6350fad 0x213e3ad8702909b 0x1524428c5ed0c01 0x1ab63a486ac90a7) (w 0x215639087390ded 0x180a42bc8250d51 0x155c28c48598abe 0x213e42786f290b7))) (q (q (w 0x1c34385485d88c6 0x137c42fc6cb0e17 0x218e42386aa90c3 0xa3a432c70b09b9) (w 0x11ca433c6550d56 0xd6c22b43818702 0x21ae25684f090d3 0x1b0a436c75b0d85)) (q (w 0x1564301486f904a 0x21ce06d878890e3 0x7da43ac5dd0539 0xd6c22e487784ae) (w 0x21ee35a82a890f3 0x1fba144c26d0511 0x21fe2ff887d8bde 0x220638e875b0e61))))) (q (q (q (q (w 0x157c441c5f10c01 0x221e4378332910b 0x1ed232dc65b0cf9 0x20642d8467d81b6) (w 0x222e38184de9113 0xeec35187010dd5 0x17bc2ff488d83de 0x22460dc82ba911f)) (q (w 0xa72449c5f10bfd 0x2244ac0d104f6 0x157c300489781a2 0x226e1c180089133) (w 0x1a960f786530d49 0x7a244ec44708b1 0x6e415a489f808a 0x228e2e8850a9143))) (q (q (w 0x1162439c0d510e5 0x217c19948a5896a 0xecc1ea83b4914f 0x22ae3a886aa9153) (w 0xcd2456c70d0d61 0x158c31748af90c6 0x22ce3ad871c9163 0x17a415d48b58e22)) (q (w 0x22d429548b78bb6 0x22ee13582ba9173 0x522351c6a303dd 0x40c00448bd8936) (w 0x1f1c460c107117f 0x231643783309187 0x231e32f86b50559 0x1d4a356c6ad0ea5)))) (q (q (q (w 0x1ab430d48c98e92 0x232e07088968d5b 0x5f412088af0525 0x21e62598878915f) (w 0x16c2466c8630519 0x111c23848cf8e66 0x7d4245861091a3 0x2356361833091a7)) (q (w 0xcc4423c8470e9d 0x1aac3a8869491af 0xa2c46dc1cf11b3 0x4c246ec17d0482) (w 0x1d2436348df81a6 0xd8428e48e18d2e 0x126c356828a91c7 0x2a400446ad85da))) (q (q (w 0x1164238802311cb 0x111c242848b08ae 0x23a63a486da91cf 0x23b61cd88eb8e0e) (w 0x1d2435c48ef89be 0x195c36d839a8d73 0x192232bc70700b6 0x23c600086a10e8e)) (q (w 0x146428e820d0b11 0x23d618381f691e7 0x1cd447bc7490d2d 0x23d617b88f491f3) (w 0x1c2c26f48fb853a 0x20be41784d691fb 0x186a47fc56b092e 0x9b41454901905a)))))) (q (q (q (q (q (w 0x24162e485089207 0x1462483c277053d 0x9b415445838b06 0xbe418581f69213) (w 0xc2e0be850a85f3 0x1be2328c6530ca1 0x1be635e86538e1a 0x7da485c17d039d)) (q (w 0x20b4270490d84fa 0x217642e84da921f 0xcc246bc8d70c35 0x244e146891190c6) (w 0x136a48ac41509c1 0x8242de49179202 0x213c26d42098b8a 0x246e37c84689233))) (q (q (w 0x162a48ec5ed0bf5 0x1862104c5bd0412 0xb8419a891f908e 0x248e37c82ac9243) (w 0x1b7a40fc0f1103d 0x249634d86df8e1a 0x1054493c1d50736 0x197433b49298482)) (q (w 0x2482495c1250cef 0x48a496c2410aca 0x106c26f492f81ca 0x192c32480009263) (w 0x192e32f887a8c93 0x197e11382210691 0x47a40ac8150249 0xf3c30b487b81ca)))) (q (q (q (w 0x24d613b829a9267 0x1a7215ec2bd0d2d 0x197435f46978cba 0x1afe20a839a8d3b) (w 0x1974359493780ba 0x23c647881ee8d67 0xe5249cc8eb09c1 0x1a840f7493b882a)) (q (w 0x24f62e586168d43 0xeea49fc5c90a0d 0xbc40fb46e78dce 0xc1417a81f69283) (w 0xc16423861c85eb 0x1c2439bc7390e6d 0x251627085b11287 0x251e20a89390d7d))) (q (q (w 0x20224a4c8eb0729 0x19ba4a5c80b0c62 0x1b624a6c6ab0ea2 0x904485494f8e26) (w 0x254e389869492a3 0x1b342d8865d0e79 0x2556010829c8cbb 0x17aa4abc20b0539)) (q (w 0x1ce436e49598c3e 0x4944adc6730dbb 0x105420d876292bb 0x1744ae86be92bf) (w 0x49440984e092bb 0x258e2c2851a92c3 0x48a4b2c0ef055d 0x190c0004827904e))))) (q (q (q (q (w 0x1b1419a46438c8a 0x1a6639c86988c8b 0x248c23349678ce6 0x19c63a4867092d3) (w 0x25b608f896b8d8e 0xa3a4b7c319055d 0x25ce0928971929a 0x1bca4bac0530249)) (q (w 0x9b415646f390da 0x10544a484de90db 0x1954355828c9293 0x2146299885092ef) (w 0x70e0e1827711f5 0x119a47dc3690a39 0x25ac09149798ba6 0x1744bec33512f7))) (q (q (w 0x260602e812292ff 0x74a4c1c0c30249 0x2314484498582fa 0x26262e6861a930f) (w 0x1aac3a7898b851a 0x1aae38286558caa 0xa323a7c2e1130d 0x137a456c675115a)) (q (w 0x48a4c3c469109e 0x9ac15c498d92b6 0x26461b4845c931f 0x1c3a4c9c05d1309) (w 0x24ae26d80b71256 0x1d5e3ab86b11315 0x1a4a4c5c85f09c1 0x1ad635a89958eb6)))) (q (q (q (w 0x22922e2c6310b89 0xc6448449978896 0x2446488828a9333 0x18624cdc5650c2d) (w 0x4c24cec56d05d6 0x8fc19a499f80fe 0x268e176878c9343 0xac615886f908cd)) (q (w 0xc3a4a0c2fb1281 0x215c14649a58416 0xccc43782ae934f 0x26ae49283989353) (w 0x1e724d6c35108b9 0x1a5c0e749af895e 0x25b64b683349363 0xcd24d9c44708b5))) (q (q (w 0x174428449b585ce 0x25924dcc28f136f 0x492413c0ef104e 0x259602e81d512ce) (w 0x149a4ddc05d03a9 0x26fe23389bd8b9e 0xd341a582511281 0x270605b811c8697)) (q (w 0x4d609a81371119 0x17f24e1c63f0bfd 0x17b42a289c58c76 0x7c40f98324938f) (w 0x150427f853a9393 0xc08949cb8bda 0x18fc44749cd800a 0x23264648714939f))))))) (q (q (q (q (q (q (w 0x11b24e8c2c7061d 0x1a5c0e849d38996 0x9dc4aa893483a3 0x2756223847292ab) (w 0x224a4ebc0e50239 0x154c30049d98c7e 0x9e40cb829a93b7 0x256c08e49dd83e6)) (q (w 0x18fc301411d8736 0x10c02282ba92b7 0x27862e7852a93bf 0x7124f1c7490e69) (w 0x22dc15c89e5844e 0xe409749e78bd2 0xae44ef89e493d3 0x279608584730576))) (q (q (w 0x35c098801b053d 0x27b606d829e93d7 0x1c52240c1370901 0x1c3438c47158e92) (w 0x27c62b1862893df 0x51c37e875b0cf1 0x4de22081370902 0x13da240c7390e41)) (q (w 0x1c72212c4250996 0x1d446f44f7932a 0x1bf62b286188cf3 0x6742c6836d0a7d) (w 0x11cc29982ba8a7f 0x67407282ba8a67 0x1c5e39c87168e3b 0x1c8609780190255)))) (q (q (q (w 0x4c439cc01d08b5 0x150430048df81b2 0x151430149958bda 0xa7416389a493e7) (w 0x36c14e49a5853e 0x16c44f186da93eb 0x1b6e02d8419073a 0x18ba4f1c1bf056d)) (q (w 0x1044f449f7895a 0x27e62bc862893d3 0x27ee3f583730fc1 0x116a4fec03b0a75) (w 0xc9c1a349ff81b6 0x28062f3829e868f 0x2501c44713fd 0x21409a46518ca2))) (q (q (w 0x170a042c1470292 0x4d6129834d0456 0x1dba502c1c10575 0x1d92503c8090486) (w 0xb1c19247658486 0x28260fa830e864b 0xaea505c191053d 0x283613b8817044e)) (q (w 0x278a507c4fd0a51 0x283419249e38bea 0x255c14f4325902e 0x14001811492af) (w 0x284e2ed84589423 0x2856120823f0ed5 0x1b3250bc4ed0261 0x10642d846cd8d9e))))) (q (q (q (q (w 0xdcc27e852a9433 0x9dc192829c9437 0x28761b08196864b 0x19d250fc29f08b6) (w 0x10415b49ef93de 0x288e25684589443 0x289618082f303ed 0x1f4a46fc5db11bd)) (q (w 0x452513c7610486 0x205a514c27704f6 0x17bc2fd4a2b8be2 0x28be2f885fc945b) (w 0x21c2518c5ef0c01 0x3fc4b74a338c76 0x279e2ed89e6946b 0x4da36dc2430db5))) (q (q (w 0x193c0004137898e 0x191e32380008c9f 0x7ba000c64d0001 0x1b8c1dd41ef8d3e) (w 0x1a7e37283ba8c9b 0xeea371c6e90775 0x1bb41dd46e58dd6 0x1ba639f85d48777)) (q (w 0x1752375c7410ba9 0x1d0c2ea46ed8e8a 0x1a063ad86808bab 0x1baa374c7510dd1) (w 0x1c3433a46eb8e92 0x1a0e38686828ceb 0x7ba33fc6cf0cfd 0x1d2c32641ef8e96)))) (q (q (q (w 0x191e3a686468c9b 0x198a34fc74d0d3d 0x1d1c34346638e8e 0x1a363a3868c8d0f) (w 0x2367c7470da1 0x1cb437140018e5a 0x199e38086668da3 0x193a369c7010da5)) (q (w 0x1c04372464f8e02 0x1a4636086908dc7 0x239a360c3bf106d 0x17dc4f246e58bae) (w 0x1c360be89b88e03 0x179430e85630a3d 0x147e22e845b091e 0xc6441c886f0659))) (q (q (w 0x1cfe0be850e8e5b 0x1d060be88a30515 0x1d0e16f82e10f35 0x1d16138826f11e1) (w 0x1d1e149828d02f6 0x153c3a4c361076d 0x6c0cb474b886a 0x1d023a6c29f12ae)) (q (w 0x14223a0c8ab0e26 0x172436287518e26 0x5f42b2892d066a 0x1c544db828a8eb7) (w 0x18643ac87530d66 0xaaa3cdc17d0aca 0x14ea41bc31901fe 0x18aa451c1bb0bea)))))) (q (q (q (q (q (w 0x1784473c5870422 0x55422c845d07be 0x9ec14f492d895a 0x28624f2c18f1373) (w 0xed250cc2450aca 0x223251bc4350aba 0x142428581ff079e 0x28ee18c87c69473)) (q (w 0x1e2251ec18d053d 0x189a3c4c2e105ce 0x112c00448e791ce 0x1ee2520c843147f) (w 0xf7c4734a438632 0xb7c3964a4588ae 0x9b44d388388e5b 0x23e42d848398632))) (q (q (w 0x15c20d81d711f3 0x1c5c28449a78486 0x1e6c14585c90d5e 0x18ba523c56502fa) (w 0xb843ad4a49896a 0x1734523475b8482 0x394239479b8f36 0x88c1148098948f)) (q (w 0x292e010829a8133 0x185a4eec9dd04f2 0x1c4c41585090b92 0x293e20a839c949b) (w 0x161a49cc9390739 0xa6c1f08a51841a 0x175c2ee86290c56 0x6840d388f094a7)))) (q (q (q (w 0x9e44ee829c94ab 0x97412881f693bb 0x295e074864884bb 0x296620484110775) (w 0x296e2c385e30c59 0x49252ec5e108e5 0x6945074a5f817e 0x48c15381d494c3)) (q (w 0x2996120833494c7 0x298e34b867714c5 0x15de37187270aed 0x3a4393c2750555) (w 0x29a62e982aa94cf 0x29ae0ba804703ad 0x48a000c0010cd5 0x941b5466b81de))) (q (q (w 0x29be06f845894db 0x6942954a71896a 0x29d61bf83ae94e7 0x193a53bc4b110d1) (w 0x68c1564a798172 0xf0c21180a294f7 0x295a53ec08b00e2 0x15942834a5781e6)) (q (w 0x2a062238a6e94ff 0xb6c541c6090c35 0x2a1e05b845a950b 0x924353c1ef0d4d) (w 0x107432686ee8493 0x15d60ff85748c9b 0x2a261ab86510da9 0x85c1544a8b8026))))) (q (q (q (q (w 0x2a3e0fe861c951b 0x322541c2d51505 0xcc29540018002 0x86410a8a0e8067) (w 0xfb41f885268193 0xce018803287db 0x141a1f8c3c706ad 0x2e424f4a0f89fa)) (q (w 0x1b9c36886490dfe 0x15d435287289523 0x1ca649f86188aeb 0x22549c0a50001) (w 0xc541984a95804a 0x440e94a9785aa 0x2a3e0ff8a8e9533 0x5fe0bf805103ad))) (q (q (w 0x2a6e339869903a9 0x2a76092896703ad 0x12e254fc0ef0559 0x48a550c45b07ba) (w 0x8dc3514aa39026 0x23ac1ce4aa5845e 0x23840ea48eb89be 0x255c50f48e18666)) (q (w 0x287e41d827b01a2 0x17dc1c1810f08e5 0x23b647684e0954f 0x2aa633886c70661) (w 0x48a555c96b0249 0x1b741ce4aad8cee 0x178422b4aaf8ce6 0x2ace1aa83989563)))) (q (q (q (w 0x694285895303a5 0x6940e9495389fa 0x2ade4648506956b 0x2ae62b783c70c2e) (w 0x13f453083ef0a55 0x151451843ef834a 0x184416589549577 0x43c08686e50012)) (q (w 0x111c31884710bd6 0x140413b85ef111e 0xb2c4ee4abb9576 0x14042f5848b0c22) (w 0x111c51886310a8a 0x2aec165c5ef111e 0xdaa55dc1c904ee 0x2af622c845b07ba))) (q (q (w 0x44455fc00501a2 0x111c238846d0086 0x2b0e08b8ac18bde 0x492562c05d0fc9) (w 0x25540cb4ac793de 0x15143004ac9926a 0x2b364b381d29597 0x11c423680430221)) (q (w 0x2aee55d8ac28223 0xb2a561c3510731 0x24aa165c1c904ee 0x24ae22b845b091e) (w 0x116422d83dd0785 0x2aec16587c6959f 0x45c1528ac08597 0x2b4634e87249583)))))))) (q (q (q (q (q (q (q (w 0x235e24d82e711ad 0x1a4a48fc91f0661 0x111c495464b8c96 0x2dc247889c9257) (w 0x209e18c882695a7 0x2b3a523c36d148d 0x199c5524ad581c2 0x5741998a970122)) (q (w 0x19b433886810d8e 0x28b44a580ef0246 0x105c20288070a8a 0xd4418c85a511d6) (w 0x68c3f284bb1256 0x1f5c41381a5033e 0x24655d82cb158a 0x17ac00486e515a9))) (q (q (w 0x1584298810f070e 0x28c455f847108da 0x1ee413b85ef088e 0x14c60e4805d0597) (w 0x19cc36e89371011 0x11c41b680e50246 0x199e2f7844708da 0x754372c9670245)) (q (w 0x205c0ce80e512cf 0xb2a40bc277056e 0xaea165c1c90cce 0x1b1c0ce8671125e) (w 0xc44497c33311c2 0x1ee41208277102e 0x14c416548178fc2 0x2a5422d42cb8122)))) (q (q (q (w 0x43c00480e1120e 0x28c455f85610a66 0x1ee413b85ef088e 0x1f22298c1c900ba) (w 0xd444754817902e 0x2aee20a88eb9256 0x2454a80e1120d 0x15844958533021e)) (q (w 0x2aec3e182771462 0x17bc0e48447157e 0x12ec2f78531102e 0x2165c0910596) (w 0x47c26d8143014e 0x1a04338870b02b6 0xccc36186c70d96 0x2b0425d831901de))) (q (q (w 0x90402580510502 0x50e02e87c90fc2 0x290c19980ef12f5 0x1f243f08241054a) (w 0x15942d845318286 0x24ae5318332902f 0x2022531cac10595 0x1b344954abb8122)) (q (w 0x24ae12084df0e1e 0x2aec20a84bb11d5 0xb2c0a1853114c6 0x104c27040918122) (w 0xb2e24d84da8287 0x94e12f825303ed 0x24412fc63d111d 0x1f9402e86668123))))) (q (q (q (q (w 0x204c26f45318122 0x23aa531c1250ccf 0x20243f2841500ba 0x24604885310976) (w 0xf0a298c2fd0545 0x209415548eb86fa 0xcc42e68abb8d86 0x2b1617388d71583)) (q (w 0x250e2d8894309b9 0x185a56ac4471075 0xc1419a4ad78c0e 0x2b66172856d060b) (w 0x10f256dc0650769 0x752454c3b51152 0x287c00442bd857a 0x1f1c56a8447154e))) (q (q (w 0x26a256ec0910392 0x201c18c89a9834a 0x3943eb88090482 0x116a56fc44708e6) (w 0xe840048ae181a2 0x156456f83838706 0x111c2f786010a92 0x2b7e0488add15aa)) (q (w 0xe0a525ca4b0539 0x27c21c1cad5088e 0x121430849f1859e 0x25044ee8610890b) (w 0x1372308c8d30916 0x115c1d7848f0806 0x1c4c385850706a2 0x9ac54f86b70d7a)))) (q (q (q (w 0x12ec30880370bd6 0x159423684730012 0xe0c50f81a509fa 0x202440088071016) (w 0x2b5422385010392 0x15242ff86350c7a 0x2b7c56e85ef0c02 0xbd414e40918122)) (q (w 0x2443f7461181be 0x234e32085fe8123 0x74a4eec6310c05 0x18d42ff4ad58d6a) (w 0x284e06f8a1295bb 0xe0e223838308d9 0x141a56fc0c90665 0xaaa571c3530ade))) (q (q (w 0x11b2572c0ef0632 0xf7c1b54ae786da 0xfb61f684de95d3 0x576077831902b9) (w 0x2bae18b81a90551 0x295c576c1ab0559 0x295e35186a10c9e 0xfae1f583e70a4d)) (q (w 0x1cac2c943ed87da 0x2bc611d833495df 0x25ba579c4c509bd 0x214429b496f81de) (w 0xb8430c48518a6a 0x2bde31e860295eb 0x105c26f4af98ab2 0x28400b808e95f7)))))) (q (q (q (q (q (w 0x3640984017813e 0x2bfe31985fe95fb 0x1172580c07b0261 0x17c457f4b0389da) (w 0x2c1e256845c960b 0x239a584c5790c4d 0x17d45024b0b8a26 0x2c362f489fe940b)) (q (w 0xe32587c9eb003a 0xe44fe4b118076 0x2c4e1b988ee93fb 0x2c5615d80390259) (w 0xb842b28ab70c39 0x136c4278464956f 0x2c5e2e58916909f 0x11ca58cc06d0261))) (q (q (w 0x16c245bc10b116e 0x1a40044b1b8836 0x2c7e261884e963b 0x2c86122841b1289) (w 0xe32591c373130d 0x11cc2388b2587f2 0x2ca62f7844f164f 0x2cae2c783710a4d)) (q (w 0x65a596c109025d 0x4c2597c0250a2e 0xa8a598c12b006e 0x7401281310686) (w 0x2cd62e5884e9667 0x187250ec3631439 0x255c0cb490f921e 0x22042964b37853e)))) (q (q (q (w 0x27864f0880e9673 0x17f259dc4c309bd 0x188c44e4b3d8a9a 0x287422e4b3f911e) (w 0x17c45108a2a9683 0x100c2e14a2184ee 0x2d1602081c49687 0x17b42a084ff10a1)) (q (w 0x17b42a085fc968f 0x2d2e31a888e9693 0x19425a6c5b50691 0x29fa5a7c0eb01ea) (w 0x21542954a7f89fa 0x2d4e1a8845696a3 0x2cba5aac44708ad 0xd8422b4b5792ae))) (q (q (w 0x2d6e5a0829e96b3 0x26fe41188b3137d 0x14225aec10f13a9 0x11044274b5f89fa) (w 0x2d8e24884bd16c3 0x15ac48a882d0c39 0x2a3c19a4b65892e 0x3dc2334a8f85ca)) (q (w 0x115c011845896cf 0xa7413d8a9496d3 0x30408f4a958546 0x2db621a84f096d7) (w 0x2dbe06e836308b9 0x64a5b8c5f308e5 0xc0c3174b73841a 0x2dde03f812c96eb))))) (q (q (q (q (w 0x18aa1c0c5f30701 0x63c1514b798606 0x2df61b0845a96f7 0x1c6a5bfc4b50c59) (w 0x1acc38d49b19362 0x2e0e2ed845a9703 0x2e1623883f908e5 0x133a5c3c5ef08e1)) (q (w 0x22725c4c47307f2 0x152448e4b8b896a 0x11641ee845a971b 0x2a865508458971f) (w 0x142a5c8c01d0261 0xcc25c9c6af0e2e 0x8fc1994b959576 0x2e6625784f4972f))) (q (q (w 0x17fa2eac6530ba9 0x12ac22e4b9b8c76 0x2e7e223846c973b 0x2e86236804308e1) (w 0x2e825d1c3190665 0x1af25d2c5ef088e 0xc640ad86838d06 0x27125d3c0ef15ca)) (q (w 0x15e428d49c58bde 0x2eae02084729753 0x2eb628388190b51 0x13c25d7c5ed0bfd) (w 0x17ea278c4030976 0x55458385db0a26 0x15e42bf836a960f 0x2ec6136828c8aff)))) (q (q (q (w 0x7aa5d9c0b70519 0x188c14e4bb580ce 0x2ede4ff845d0bd2 0x22925dcc44714ed) (w 0x2ef62238bbb81aa 0x20da5dfc421076d 0x11725e0c80d10de 0x113c05a4bc386c2)) (q (w 0x2d608280cb04f6 0x7a25e2c44b08b1 0x2df25e3c12f0082 0x8442c44bc98896) (w 0x2f362a586009797 0xe025e7c2410b5d 0x15643004381889e 0x2f4e318887097a3))) (q (q (w 0x10842a783610759 0x130c26d4bd586fa 0xe361c6846c97af 0x2e3c25c83c10906) (w 0x2f6e06d889c97b3 0x11c25eec36116a9 0x42c4684bdf889a 0x179428c4be18bee)) (q (w 0x14745b9851897c7 0x3345e44b738bca 0x2f9e034812e97cb 0x41c58a4be9820e) (w 0x2fae31885fc962b 0x115a5f6c5e90571 0x6ec15d4bef895a 0x74011812c97e3))))))) (q (q (q (q (q (q (w 0x2fd61df84ce97e7 0x2fde2f8855b0c01 0x2fe62f8863d0bfd 0x17c45fdc54d0c01) (w 0x2ffe135828c97fb 0x276a600c54517d5 0x1fc0974c038be2 0x301e34681b0980b)) (q (w 0xeba604c2e10661 0x52c1564c0b80e2 0x2fee2fb8bfa981b 0xeea43bc24b10ed) (w 0x64a607c3d108ee 0x146c28c820b004a 0x14ac10e81ac9823 0x13fc4514c138a4e))) (q (q (w 0x9dc06f829e982b 0xc0c31c862e982f 0x107c21583c29833 0x3dc0a582aa883f) (w 0xa32215c823104a 0x33422d47458e8a 0x150c60a4c1b8bb6 0x21a62558868982b)) (q (w 0x1a1c0808a7b030d 0x307635186a10c9e 0xbac14582010c39 0x1422100c82b1156) (w 0x229c4984c1f8aca 0xc644434931848a 0x308e2f88adc9843 0x309624d82e7122d)))) (q (q (q (w 0x47a613c0d71415 0xdcc40f4aa99552 0x38451e481f80ba 0x22460878890947b) (w 0x180a614c5e9053d 0x176c5be4c2b8aaa 0x111c5be4c2d8bf6 0x158c167862c985f)) (q (w 0x18042ee89ec9863 0x30d624d84e09867 0x267a61bc41709c1 0x287a61cc16f01b6) (w 0xf6428c4a1f8896 0x30ee2f68aca87b3 0x26b2458c2cf1161 0x219c34a49ad816e))) (q (q (w 0x2a1e1a88a8690cf 0x168a1c0c1050701 0x168e2df85c707ee 0x16222dfc4471445) (w 0xcf415a45c787c2 0x111c5c34c3d825e 0x21462f68850970f 0x22425aec5f716b9)) (q (w 0x129436048918bee 0x22de2fb88b68d83 0x2ae2594c0071651 0x8c5994ab98792) (w 0x14ce2fa85329667 0x2d6a56cc23d15b1 0xf042684b5b92ae 0x176429e44cd899a))))) (q (q (q (q (w 0x112c55f44d18a72 0xc2e27e830a8a73 0x23c229ec0bf14f1 0x85c16080a50066) (w 0xab40e7828f0516 0x1a7434b86b31212 0xa2a53cc1a504da 0x1acc53c81cf03fa)) (q (w 0x29e60d2826d0d2e 0x32410f864b039d 0x193a064ca61034a 0xab40098033014a) (w 0x1c4c412828f0a16 0x9b434a86931156 0x192e0d2817d09fa 0x1acc53c800b051d))) (q (q (w 0xf3c1ab4a6184da 0x142c284800f0726 0x192c0e98a610e36 0x69429586a30da6) (w 0x5f413680c909fa 0x182c22286ec8193 0x1b9c3678356888b 0x2a22325c3cf0c17)) (q (w 0x7fc064864b088a 0x142c2848393079e 0x73c1f78a610e36 0x69429581d3005e) (w 0x60c147439389fa 0x11162ad8bea87df 0x17744ff8b5713d9 0x192e06d85ff0bb6)))) (q (q (q (w 0x1b4e41288231819 0x119a376c43709f1 0x29861b9844301d6 0xa3a53cc55b145d) (w 0xb0c1544abf9726 0x145c1b542c18582 0x27fc5c782c3804a 0x15944874b5781b6)) (q (w 0xdcc2934b93882a 0x3dc0904c0d89fa 0x310601681ac987f 0x1c12621c0eb08c9) (w 0x159448a8c45949a 0x4240828008988f 0x312e1b984669893 0x313650d8ad10559))) (q (q (w 0x313e07d82750559 0x4c206bc0d71631 0x6dc5ec4b1982de 0xcfc50881e31282) (w 0xc0988b69025a 0xbfc13b85dd00e6 0x36c0c682a305fa 0x6de51e85e91076)) (q (w 0x1db25ecc4c30fdd 0x78a3aec75d0936 0x241437e4c51836a 0x21642ed8b5698a7) (w 0xd0c0f581e30bfe 0x22641b54b57867e 0x17742f48b8f08b6 0x2dee06d8b7b053a)))))) (q (q (q (q (q (w 0x76c0f08b570261 0x2d5e0db8b7b01b6 0x2ed60db8bb50011 0x77619f81dd0261) (w 0x7ac5da807f0a71 0x77606d81dd031e 0x76409883430c05 0x2dec06d8b5703ba)) (q (w 0x31440fb41d9836e 0x9ec004806710ee 0xbec17881d9053e 0x6de0db80db16f6) (w 0x76620d84170fc1 0x77610a821d0b5d 0xcba5abc7130e19 0x279429c4abb9576))) (q (q (w 0xec23749e581a2 0xd8c6054b7b806e 0x3c42638464976b 0x302e0788122898f) (w 0x314626f83c909b5 0x223262ac5ef17d5 0x15544414c57880a 0x316e4e4819a98b3)) (q (w 0x6be327868f035d 0x133a368c6d10dfd 0xddc29546ff8906 0x31762a5888286ef) (w 0x13fc0dd85430a6d 0x157c03f81ec8a87 0x7c09f815698bf 0x198200fc0050042)))) (q (q (q (w 0x16ba09fc05f0c86 0x17b44034157882a 0x318632883ba8cc3 0xcc419a83131549) (w 0x10141b7839498c7 0x319e0be828e98cb 0x17a42ed810b0571 0x130425e86e698d3)) (q (w 0xae40d9890c98d7 0x2e52486c5f1056a 0x17d45f84c6d8632 0xd8c06c845c97e3) (w 0x9b407b82aa98df 0x150e2fa854298e3 0x2c32639c03b0715 0x36c598829d152a))) (q (q (w 0x292e2ee8a4a961b 0x31d609780a90261 0x276a63bc1a51211 0x111c1c64c798bde) (w 0x22321c6c5ef174a 0x2d1415c4c7b8ada 0x26c42844b45856e 0x192e32586029363)) (q (w 0xe520e8c05b03a1 0x30e40db4c7d86e6 0x75c46c828a9873 0x320607b86d298ff) (w 0x320e15685d316cd 0x270a642c0fb08c9 0x3340964c878bda 0x10dc1344c89820a))))) (q (q (q (q (w 0x9dc4f64269876a 0x32362f68bcc9917 0x2da25f7c44717dd 0x612647c4ad088e) (w 0xb743524c918022 0x9c452a4c9385a2 0x1744704c9584de 0x325e172888c91c3)) (q (w 0x11724f0c37313c1 0x1a1c3504c9981be 0x177414d4185830a 0x2eae0228baa8d0f) (w 0x278641188b313c1 0xcd264dc5911119 0x22d40644287850e 0xbac16c817d16be))) (q (q (w 0x31c245ac5650f36 0x193c34748c5918a 0x17a422c4c9d9826 0xdac22b4c9f853a) (w 0x141c4a783949943 0x253e06a812a8a0f 0x328e2b485671119 0x25ae199896b1815)) (q (w 0x4ba652caab0669 0x5f41454ca780c2 0x13f40be8c1e9953 0x295e05d8a569957) (w 0x2a4a656c0bb18c1 0xf342704a938026 0x2232657c40d073a 0x1741ce4cb185de)))) (q (q (q (w 0x1a840d186489967 0x32de0a5828e996b 0x136c26f849114b1 0x182416c86189973) (w 0x10c1c54cbb911a 0x17c33186a08717 0xbc0168c8280bf 0x3744c8466381ee)) (q (w 0x32f60d289e09907 0x130c07f814b106d 0x50e24b8142997f 0x31a660c1010c91) (w 0x14a2063c6430cd2 0xa2a10fc21b043e 0x1acc19789090396 0x253a321c6cd0d3a))) (q (q (w 0x8540d8466982c2 0x75a4a7c1d303ae 0xd40e94cc380ae 0x33163048618806b) (w 0x2542663c2450b61 0x6041494cc994aa 0xb546624ccb85ba 0xde40d0888c999b)) (q (w 0x7060e0853a999f 0xc86190832303ed 0x2c54c453b8572 0x2c00881d69533) (w 0x5dc16e829299a3 0x1e2c18187b699a7 0x8e411886a099ab 0xc5418d86a099af))))))))) (q (q (q (q (q (q (q (q (w 0xeec34881b099b3 0x185a0d8c36f06e6 0xbc01a4cdb8b9a 0xc401581d2806b) (w 0x16c2018c03508ce 0xd652c83bb079e 0xa4a1e7ca550a51 0x1c9a66ec17705d2)) (q (w 0x16140c9472781f6 0x5160a283308b0b 0x16c266fc27319ad 0x16562d485950462) (w 0x1a8a670c2410b61 0x19c0e34ce3862e 0x62c2be852099cb 0xcc609418b8aa2))) (q (q (w 0x304e170861c8afb 0x1a8a673c5cd0515 0x186a674c2d105ba 0x15740f54ce799ce) (w 0x15942874ceb84ca 0x228608388a08a1f 0x96e127825b03ed 0x24d2676c0f116d5)) (q (w 0x30544034cef831e 0xb740c0828a99e3 0x2fc42f388a299e7 0x6d403381e28bcf) (w 0x15440cd4cf590ee 0x179a67bc1e303d6 0x1a3437345e78a8e 0x33ee1e4839499f3)))) (q (q (q (w 0x33f662588551435 0xc9242ac8551895 0x14ee13b89570a76 0x7aa53cc63b14f1) (w 0x152c48e4c7398e6 0x33ae03e8cea99ff 0x47a5a8cb5116cd 0x166c2e14d0181ee)) (q (w 0x340e37a8c4a8b87 0x156c682c63b0c05 0x24fe49f899a9a0f 0x342631e82e70fad) (w 0x342e28d83df0b11 0x1cf2686c64918d5 0x1bac3a94d0f8d9a 0x10542b285068dd7))) (q (q (w 0x344e2ad89dc9a23 0x102468ac379130d 0x175c2fe4d178982 0x146c1ae8bca9a33) (w 0x28cc2ec86870a3a 0x346e0c7855f1132 0x34762c881a90a51 0x216263dc56b18f5)) (q (w 0x82c1a74d1f8c66 0x348e11a83329a43 0x19ba557caaf0245 0x28445f947518ea2) (w 0xfec12d8c729a4b 0x2fc42f3827d106a 0xfcc1c741bb8376 0xeea12dc3b3076e))))) (q (q (q (q (w 0xdd463045e7969e 0x2fc62ec851c906b 0x31ce270885f0669 0x22693c94d023d) (w 0x8840e34d2993be 0x34ae0f681e90443 0x3362696c5550c01 0x9146524d2f8c92)) (q (w 0x10c427c4d3180b2 0x2aae55583308863 0x3182699c5550bf9 0x4b269ac37b06f2) (w 0x91458d4d37808e 0x338e1898ce29a73 0x98c2c083210691 0x34f6336811e9a77))) (q (q (w 0xe4a69fc0f1023d 0x248c2324d419166 0x6741b689689247 0x350229bc5370a6a) (w 0x142438d87110d2e 0x350613684fd02fa 0x272a6a1c73702ad 0x335a6a2c36d033a)) (q (w 0x1a364a781d70d1a 0x197e15b865f1689 0x1c323a3ccdd0e8d 0x17ea386c2931162) (w 0x253409048b18aa6 0x4040d18922929f 0x14642c2851c8347 0xd940c8851c8b0b)))) (q (q (q (w 0x351e20b84d886cb 0x2126a4c87703d5 0x662042c149010e 0x253414940878042) (w 0x160e1ae85828293 0x183c428859903ed 0xf0a428c5810bbe 0x16040fb45978b2e)) (q (w 0x353638b8b5e9a97 0x175c2ec8c1113f1 0x27e62a686310af2 0x304630684a90c59) (w 0x1f1c403826d0725 0x12c0914d4f82fa 0x354e460812e9aa3 0x2826aac05d14c5))) (q (q (w 0x12042964d5782ce 0xc36163830c9ab3 0x32926aac4151aa9 0x20646704ca580ba) (w 0x3576215866c9ab7 0x3344492c925149d 0x301c66c4cd18016 0x163c64d4c078636)) (q (w 0xb740168c069937 0xcd4199895103ae 0x5f412086cd0d2e 0x21864308334980f) (w 0x7526afc1770515 0x17bc57f404f809e 0x309e13b8c2683ab 0x131a0ffc1ff0ae9)))))) (q (q (q (q (q (w 0x347c68d44c78882 0x21462a288508aeb 0x6ea68dc6391a75 0x5f41c941bb8a8e) (w 0x6c61ba81b08727 0xc2406f84b5193d 0x84443885868a8f 0x144c5b4836b0c56)) (q (w 0x176c22b83df0c06 0x17fc2eb84ad0c4e 0x3c458f42118c66 0x30062f68c00963f) (w 0x30fa64fc6331719 0x15645f54c3f80ba 0x347e4a5884897d7 0x318269dc15f0261))) (q (q (w 0x183c6a54d6180aa 0xbe46a5c62b0c5e 0x1f9444287c685f3 0x35366a686ae9ac7) (w 0x35963f285531001 0xe4a42bc85718ed 0x1f5a6b3c8b30d32 0xfec1c54d6992b6)) (q (w 0x6ee2a18c150376 0x19b21c5cad10a55 0x17444b44543918e 0x48a463c0f716a2) (w 0x208c3388b518cc6 0x35ae36186c7104a 0x35b611e82350d49 0x1744b9c17d12e5)))) (q (q (q (w 0x1e9c3f887b11adf 0x22ac389870c9ae3 0x22ac65b470d82fa 0x3c4603866f0df6) (w 0x20040be8bd91a7e 0x301e291845f1012 0x3ac65bcd27051d 0x206c08f4d2784e2)) (q (w 0xa4c0c187449037 0x301c3d54ccb9996 0x2d5e4558b56980f 0x301e6008c070f69) (w 0x90402e817d1539 0x35ce40487e51002 0x2cec38786771a7d 0x327c3fc4d75882a))) (q (q (w 0x35de31985fa993f 0x35dc3ed4d798fea 0x35ec02e8a9c9af7 0x1fc26bec24102fa) (w 0x327c6be4d7f9aee 0x327e2fa8d7f1af2 0x1ec26becd770f4d 0x301c6be8c9f1aee)) (q (w 0x35ca2fac5f51802 0x35d43d24c078a92 0x1ed460387aa993f 0x239a2facc010bea) (w 0x17d43c248e78c1a 0x845a045f58f8e 0x14642c2820d0c42 0x16161b088e30bf6))))) (q (q (q (q (w 0x18862a085ed09fe 0x9044ae8d4512c9 0x188460088090fca 0x14741b68ac29683) (w 0x6740ba86dd1396 0x4944b28a9d0ce6 0x90402e854109fe 0x18846bd8c011af2)) (q (w 0x17d42a085ed1682 0x1c2c59d46218f56 0x10542c685af0e76 0x1dec3c08b470482) (w 0x16146bb87771802 0x18843b885ed0a82 0x265a2d7c5f509fe 0x212c2fd45f5819e))) (q (q (w 0x18862d785ed0a92 0x1dee3eb86351239 0x24dc26f84bd0361 0x1b743878567130a) (w 0x19dc1188b570d32 0x49454e866f0ce6 0x1f3c02e841502fa 0x123c48a41b18f92)) (q (w 0x19bc33b870d0e1e 0x17f2386c05d024a 0x8540ff49978c6a 0xa3c4c28caf04de) (w 0x2d5c34c86dd0e1e 0x19bc33986771156 0x5f402e8125153a 0x7fe30987e10ffa)))) (q (q (q (w 0x18d4400870d0fc9 0x298a0d8c1ff0362 0x1ecc02e84150986 0x1dec2a281b10f5e) (w 0x24720d8c5af0c42 0x1f0a0ffc6130fee 0x1a3210ac7f5160a 0x19cc41186990062)) (q (w 0x4942e9826f0cda 0x1f6c0be805d1ae2 0xc610a82110fe2 0xc43d68b050f61) (w 0x1fdc5c681ff0a8a 0x16bc29186130362 0x6c6409811e8063 0x1ea42a48c9f0f4d))) (q (q (w 0x18d4600891d0422 0x35d43e442158f46 0x16142a081ff0fa6 0x265c2a085ed09fe) (w 0x85401885411802 0x2dd2018c5ed0b5e 0xc43c241ff896a 0x856010845c8063)) (q (w 0x2f5a2c2c36911f6 0xc444c745af8e16 0x1c360ce88ba8c43 0x56604580dd02b1) (w 0xc23bdc54b145d 0x88c0fb403198ba 0x1ea6428862a8447 0x332a018c0310f8d))))))) (q (q (q (q (q (q (w 0xb8c35147ad99d2 0xf541b542d385a6 0x1ec621b83b68f5f 0xcd23d9c0cf0011) (w 0x1fde16e829303f6 0x19b4412826d106d 0x1f5c409c0311a02 0x152c426891c90a3)) (q (w 0x2312409c6131026 0x204c3da48bb8632 0x18d45a488009027 0x19bc45587ab18ce) (w 0x2144018826d1026 0xc601880f7023e 0x204e31a8b8d0fc9 0xc63c280310f69))) (q (q (w 0xf0a428c23f03ad 0xd4c41a491d86ce 0x207241ac39d0736 0x35424c7c04d06ea) (w 0x3d44c7499781ea 0x5f40bb8c1c9587 0x18cc5a4892c9683 0xa1e14381d696eb)) (q (w 0x19cc33a86990d96 0x28fa603c2410246 0xedc22c838506c6 0x2260ec549076a) (w 0x179422589fd93fa 0x307422c845d003a 0x306260ec5ed0a92 0x18c425a83030f52)))) (q (q (q (w 0x2dd66008b748f53 0x112c1cf81c10011 0x116460e83630bca 0x7062a485ed08ba) (w 0x301a1cfc26d1681 0xf9c5484b4180ba 0x48c26f8c51005e 0x3c441084c717ae)) (q (w 0xa1a017c45f17b2 0x137a143c6cd0d2e 0x1b84387893708c2 0x10541208b41050e) (w 0x31743d5428780ba 0x1c3c33b812300ba 0x3c422f8bd909be 0x9542cc85c487cf))) (q (q (w 0x20243b7854505f2 0x100c20a84171296 0x184c0e087e507ce 0x12d405b8b750ff2) (w 0x70601880c10f3a 0x19d4329870b005d 0x192466b85b0805f 0x10544c787ab0ac6)) (q (w 0x1f5c4098cff03fe 0x31c441b831d109a 0x2f6401786bd0e76 0x3dc1368c011012) (w 0x1fe43ce81c10f8e 0x30c060861308be 0xc405b8b750176 0xc63338122805f))))) (q (q (q (q (w 0x1192017c02f0f69 0x110c64241c18882 0xbe60098cd084ab 0x2182017c02f0f09) (w 0x31b218ec4150482 0xfdc1e143e785be 0x40453d43d587aa 0x1d044d6829287ef)) (q (w 0x1666062864e88c3 0x2dc0eb88d90525 0x1716097812b008e 0x170a333c26d1951) (w 0xcfe5128625067e 0x170e2b1871316bd 0x2df239dc8b30191 0x15e41b0854f17c6))) (q (q (w 0xa4c1388a8a9027 0x24de224845691b3 0x6943694a7b894a 0x6942a1811e9517) (w 0xe4a5a0c0f704da 0x1a642408c67018a 0x9b435b86bb1156 0x47c4a68bb096eb)) (q (w 0x18945a184d897c7 0x22b408f44d9891e 0x3dc603c0c11687 0x52c1464c1d84da) (w 0x19bc33688ab1046 0x32160608b6b18bb 0x2a2a62ecc5d023d 0x1f40f54a8b81fe)))) (q (q (q (w 0x2d060608b40993f 0x11a454583730f49 0x20da545c82301fe 0x20de13680ff1236) (w 0x246e4128823197d 0x32fe0f881f3064d 0x1e963d28373106d 0x1e8a668c6a91951)) (q (w 0x29c5d347a58f4a 0x30743b840a784ea 0x30743bf42758f0e 0x19643d247718f2e) (w 0x1b4c668478781fe 0x30740d280f70f2a 0x115a13ac26d04ea 0x1e963138b6915d2))) (q (q (w 0x9b46548a8b0d51 0x2ba65a686289517 0x19843d58a8b1001 0x195a545c45f17b2) (w 0xcfc26c875f0806 0xdcc1a6859b02d6 0x1e843dc8253144a 0xbcc54583c30f82)) (q (w 0x2f642eb8ae9059e 0x170c35b433f88be 0xb3c63b817d0c52 0x198454587ab1002) (w 0x19fc042434d8bae 0x116c3af870f016e 0x8ac1b5842909b2 0x289446f81350426)))))) (q (q (q (q (q (w 0xb3c3128339066e 0x1b041e183e5091e 0x21c42eb87a50962 0x176c5dd88930f16) (w 0x351c3af408595ba 0xd3c38c816b0e16 0x18a42b185b516be 0x1e843dc817d010a)) (q (w 0xc441a687bf0f82 0x300422f8bd9067e 0x123c36086031126 0x175c2ed87a50962) (w 0x2b744fc887115ba 0x1dc413a8784810b 0x117c5ec82cf0606 0x1acc54c8c66826b))) (q (q (w 0x35045af871b0d2e 0x8ae0d2826d02fa 0x19843d582759002 0x175c09a86290ac6) (w 0x321466a41358bda 0x27bc5b54337859e 0x12d42b1878b16be 0x5f419b862b0c52)) (q (w 0x1efc3e087a101e2 0x17c42f681350ee6 0x117c5ec83290bae 0x2dac4a68c66826b) (w 0x9b43ce83378182 0x1eac3c2880101ee 0x9d613a88068673 0x1ea460c85630f56)))) (q (q (q (w 0x52a19cc339096a 0x3c433683371046 0x2f643ce833f99da 0x2fac3ee434d88be) (w 0x1eac3c2834d103e 0x30043bf434d826a 0x300419f87968853 0xcfc60087fa867f)) (q (w 0x2f643d5834d0852 0xc8432f433f88be 0x1dca214c7a1069b 0x15642fd44d9869a) (w 0x1f0440f87b88b6b 0x10a426c85b5069a 0x306431585810bc6 0xcfc25a87a90606))) (q (q (w 0x17ea09ac1350672 0x21409a854d13f2 0x117c5ec8786826b 0x8ac4f88ca88673) (w 0x207c3f2433f84da 0x2612214c785069b 0x49226cca1b09ee 0xb7c06081498292)) (q (w 0x195e25a8b788b87 0x1e9233fc6d31a79 0xe6a369c5d70bb6 0xb7c6034771931a) (w 0x173c1c5478784da 0x11a21c5c969055a 0x192c3c2478b97b2 0x231c2e9838a8f43))))) (q (q (q (q (w 0x1ea625883c28f4b 0xa4a463c3510e7d 0x69450d49699702 0x26365128d4a930b) (w 0x22cc234871d1435 0x2f8a38ec3731046 0x9cc47849ef81ee 0x1e9607b87a491e3)) (q (w 0xdcc3d249f1834a 0x110463049f9834a 0x2a2e6258a611656 0x30fa54cc0a901c5) (w 0x5f42e1497192e2 0x2d3625d8c5c95d3 0x288a5bcc3731035 0x34fa583c4ad160e))) (q (q (w 0xcfa5c0c3191aba 0x30fa5d3c7250d66 0x215c19f4c07929a 0x136c2068c6a90af) (w 0x318e1698c6299a3 0x103466ac49909c1 0xc5c117833299af 0x16c4284c6398c6)) (q (w 0x33fe27e83ec90a3 0x5a69ec70317ad 0x1c0a107c09f041e 0x2fc5484d3f9236) (w 0x281c58d876e9a83 0x2ac43154b1b9012 0xcc411e8ce29563 0x104466a4d45866a)))) (q (q (q (w 0x127e368849e99ab 0x5f465488d90e81 0x23661378ca88da3 0x297a6a3c051169d) (w 0x1444c14a5f80a2 0x163c1bc88409a97 0x328c67488d89aa3 0x2366670895103ba)) (q (w 0x328e17182370669 0x10be21784230785 0x357625e849309b5 0x2a426b8c06d147d) (w 0x124c52c4a918932 0xeea6b9c4df09b6 0x440634d79881a 0xb4c18b8d229af7))) (q (q (w 0x1f1a691c6e31a8a 0x3ec6604cf199e2 0x35f601686489983 0x286c34f821d15dd) (w 0xb4c6a2421d981a 0xe54007835895df 0x1b3c63543598736 0xdcc6784c0d86b2)) (q (w 0x33546914cf186da 0x360607b8b6a9aff 0x360e06180bb0ca1 0xec26aecd5d1afd) (w 0x238a1d8c55706c2 0x193c16945578aae 0x361e06c8b729b0b 0xeb2169c53d05a5)))))))) (q (q (q (q (q (q (q (w 0x1e126c4c3b70076 0x29a46254d8b8cfa 0x193c6608aec94d3 0x36361898ce30d42) (w 0x10b6210842d0785 0x11a2559c0531565 0x310a6c7c0f506f6 0x14f45774c438886)) (q (w 0x298464e4d91823e 0x26b45074c9d86e6 0x26fc153852c9b27 0x17942ab42a79166) (w 0xc64534452d96b2 0x36422abc82301ee 0x90c66149bf96a2 0x1d04618873e94d3))) (q (q (w 0x18b452882a096a3 0x14f44ba864e94a3 0x47620c811c8a7b 0x1e8a052c0a5018d) (w 0x2163d3879f010a 0x26123cfc84b0c05 0xb7c48847a7974e 0x2e9e3d3880092eb)) (q (w 0x1ed42eb87ab0cc2 0x2542618c5fb0fca 0x20044a5898509ee 0x1eac3da8807034a) (w 0x1e7c3098c310fca 0x1e7e6ad8b5e89ef 0x22ac47b873711b1 0x1b1436386c90dc6)))) (q (q (q (w 0xc7419a84c1097a 0x1f1a46cc241082a 0x13de27b8c319106 0x18c409a83390fa1) (w 0x2b7209ac4f70ac2 0x1fc43e687a70bae 0x18c404281350fe6 0x1ed43f284f70ac2)) (q (w 0x4d644987c6810b 0x158404283398c62 0x193c631408589ee 0x1c9402a879d0d9a) (w 0x3ec4c284d91776 0xe2c40085e10202 0x9b41b981a5174e 0x18c43da87ab100e))) (q (q (w 0x1f9404284f70ac2 0x158431888930f8e 0x22cc64e408589ee 0xa1c4ae44f79046) (w 0x91e3538246850f 0x1eac353c429100d 0x2172042c0850ff2 0x2d3c1dd84410926)) (q (w 0x1b4c2fd47a7817e 0x21610880848da7 0xd343fc47a18f42 0x18c41a6c7a10f56) (w 0x21d431184588f43 0x1f3606d86010bb6 0x19b43cc87a70249 0x1c74202840d082a))))) (q (q (q (q (w 0x1c761b988ef103a 0x2fc47681a71521 0x1e7420a895d1252 0x184c26084bd1012) (w 0x1ff205fc37300ba 0x2fc477871d082a 0x1f1c13b85f10a8e 0x1fe41b989f100ba)) (q (w 0x15843d587cd0f0a 0x2141a6884b0f42 0x2fe3658d22810b 0x8443f28085100d) (w 0xd3669f8b3a810b 0x1c7631889f30109 0x293c670850503ad 0x20243ccc4150482))) (q (q (w 0x1cdc36e86991002 0x1b7434c87988f43 0x218c65447998e6e 0x2123d3c2df066a) (w 0x2e3c536484b975e 0xa8c14e85e913fe 0x2cbc4f648ed81b6 0x188c421845d0bd2)) (q (w 0x29b606d88ed060e 0x23d40e18955112d 0x9dc51082b7037e 0x48a0dfc02f0bda) (w 0x1f1c3d080f70ce6 0x2dfc1ef8a508387 0x29c422e85e10bd2 0xc2625a80df0612)))) (q (q (q (w 0x1f943c2805d0385 0xc440df81c38f56 0x17449741bf810a 0x1eac4a587850482) (w 0x6fc0e182770fca 0x2142f68613005e 0xe5429f8156837f 0x1a5436c87331216)) (q (w 0x1c4c5a841c3882a 0x20043da82410386 0x17842f283511296 0x3541848bbb08ba) (w 0x70e2f68613096a 0xb7c184c7410c89 0x191653687cc8a7f 0xb7c29f835311b1))) (q (q (w 0x20043ce82410f6a 0x1eac30981c31296 0x1fe40df8645010a 0x6fe3f2884b0e3a) (w 0x2142f68add0fad 0x6fe1088085837e 0x18020e1c0e11415 0x14fe1b085190bb2)) (q (w 0x1f1c3f787431071 0x67c65a471d8fae 0x11746c384568f43 0xf3e64d83ce9097) (w 0x18723d3c2410f4d 0x225e36285651056 0x2e4a044c3d30111 0xc644b543d38936)))))) (q (q (q (q (q (w 0x24be2ec88f291b3 0x2aa2d6cd0f0b59 0x1124511848d0592 0x183431584a30c1a) (w 0x1f1a055c4a309ea 0x18ba164c7d7101a 0x11b2246c5810602 0x2972251c4cb06fa)) (q (w 0x17455145818bae 0x11cc24484ce8c5f 0xbb460e446f88de 0x43c08680088913) (w 0x48c005811e899f 0x6ac1bd87a48017 0x5743418a3492d7 0x137a014c029005a))) (q (q (w 0x19b43818123012e 0x48a04bc0f70856 0x299c157800b1afa 0x50c387869d0cee) (w 0x1a9404b84c10776 0xb9416a82330d42 0x3dc5b183310666 0x50c0168c60812f)) (q (w 0xabc260800b0246 0x10ac338870b14ce 0x1b0c36386cb104a 0x25e07b8b63012e) (w 0x357a0aecce31575 0x17a45c7423385d6 0x64450088fa8d07 0x282e24883ba9403)))) (q (q (q (w 0x94a528c5410a39 0x2ce40ab425384fa 0x130c4f0870282af 0x8b4467427d9676) (w 0x312c23e821c919f 0x1c4c41188b315c6 0x1dc4337866d07d2 0xdcc27e881d0246)) (q (w 0x11f60548112843b 0x15f439186df1565 0x1a441b984fd169e 0x208c41f8c4a8d23) (w 0x47c337866d1156 0xb8448847238182 0x31dc5688984907f 0xcbe170832e9223))) (q (q (w 0x261a52ec6071935 0x33ea536c373082a 0x169c1ac4a71879a 0x123c30e4a918aca) (w 0x2c942394aa388ba 0x111c2fb810b17c2 0xd442828aa29577 0x2a8e5c7836a8a0b)) (q (w 0xdb426b84bb08d9 0x2c9620a8c3495a3 0x1e6a573c4bb15cd 0x1b541ab4b3985da) (w 0x2b5a5a8c4970d4a 0x26dc1f74ad78922 0xfbe0c188ab0e26 0x9b43548d670d5d))))) (q (q (q (q (w 0x221e44382aa936f 0x11725bfc63f10b1 0x132c5cf4ba7895e 0x132425084f4986b) (w 0x312e122833489eb 0x2e52540c4af1501 0x23c2630c26d05c2 0x2c53382ab009a)) (q (w 0x1ae633886b90246 0x115a478c55311e5 0x90c2d84a67895e 0x1ae619586b898c7) (w 0x2a2e41188b31515 0x119a5d0c4c91741 0x2a4c0924cb58b96 0xf644794a938246))) (q (q (w 0x22745b487b287b3 0x126c3ce8447174a 0x36422d4cc3891e 0x1c9c638800099f7) (w 0x13f410f8ade8e4f 0x2b7e64c87b4843f 0x15646b2875b1011 0x29ac2904c718722)) (q (w 0x15944008361076e 0x20ac47b861d0ac6 0x90453286c50d8e 0x180c3d5863b1012) (w 0x202444b8a6494d7 0xb9c53585591aca 0x12bc250879d083e 0x225e3d5848f0722)))) (q (q (q (w 0x211e30e884714c9 0x5ac5804a6b85ce 0x171a580caf91636 0x176c22b85190c7a) (w 0x18041b086030bb2 0x27e43e345c78aa6 0x21f464cc6611637 0xb0c22d4d0f8be2)) (q (w 0x34fe15182c3971e 0x22ac41589891951 0x22ac4158ce69313 0x356e2e4861a99cf) (w 0x10ce21384330785 0x17ea496cb071259 0x176c2f083df1616 0x55622c845d02aa))) (q (q (w 0xf7e2f1861f0539 0x3942f0cbd914d9 0x78440387e5025a 0x1f343fc8c8d0abe) (w 0x2f6c3f782111296 0x1f3230fc6130c46 0x27fa583c8590abe 0x5542ed84b106d6)) (q (w 0x2c1c476861f0bfe 0x187e689818f031a 0x312401e84cd0801 0x12941e1859f025a) (w 0x214c1d483a10756 0x19143168a950d06 0x7c4183820d12ae 0x2edc59780250a2e))))))) (q (q (q (q (q (q (w 0x192c1ef86310f9a 0x2c0201ec2110c3e 0x20042b2850f1032 0x145c40487f90c82) (w 0x34fc2ac84ed06a2 0x17a4300884313fe 0x5d458689f510ea 0x192c3d5803d1016)) (q (w 0x1f940d28cfc860f 0x201c5a285590f8e 0x1fbc61d81f50c02 0x269418785db087e) (w 0x116c50180e50c82 0x4b41a184ed02a2 0x2cdc3a689eb004a 0x192c3d5803d1002))) (q (q (w 0xe8618382950416 0x2cc41a184ed0c81 0x112c30080090a9a 0x2f644f043a98bb6) (w 0x1fe420a83950dae 0x28d21efc80906e6 0x9040e78693104a 0x21f440483df1ad2)) (q (w 0x19621efc1a50c02 0x74a200c0e517b2 0x100409680471356 0x6941ef863b0ff2) (w 0x220c43e87c706e6 0x2cbc3f286011462 0xea44ff8b7d06a2 0xe844ca8191100e)))) (q (q (q (w 0x192c3d5803d02ea 0x18021d0c3070416 0x116422e85db165e 0xc1e183820b0742) (w 0x33ac0fa8041038d 0x544320830f02e6 0x267c5bb8c3909da 0x210c4ff8b8f06d6)) (q (w 0x180444185db10ea 0x27fa0b9cc8d0c06 0x5b43b741f59546 0xd0c3eb86411432) (w 0x1ccc0fa85db0bfe 0x4c42b285090e26 0x78440487e511da 0x13f40b9855b0abe))) (q (q (w 0x6246468801100e 0x202c183818f031a 0x1ed40ba867d007a 0x5ce5598c9c807b) (w 0x208c45986df16ce 0xdcc27e87110e32 0x24543488c0e860f 0x2d9c233880f1022)) (q (w 0x1b5c36e88230e12 0x117420a835118fa 0x202c10886230ff2 0xdcc18385090aca) (w 0x10fc223829d0fde 0x176c2ff84fd0bd2 0x27940048027157a 0x156c2af88090fca))))) (q (q (q (q (w 0x323440388010392 0x204410f888c860f 0x341c31e87f90fae 0x172c30386091012) (w 0x186c2b285710ade 0x208c45987550c3a 0x1c6c38887170d9a 0xd4440584fd0a16)) (q (w 0x116c167848f0c46 0x176c43e887508b2 0x201c18386010c06 0x28e2183c801191a) (w 0xc4c389870f07da 0x25b43378677062e 0x13f408f82e71552 0x18745428cb0861f))) (q (q (w 0x1c5c382875519aa 0x34746a88509149a 0x1f5c31e88090aca 0x13f424d8b63061e) (w 0x21f42f887c701ee 0x15943a8811e861f 0x1f1c07b863b1012 0x47a1d0c87d0be2)) (q (w 0x1fe418787250cee 0x1f1c07b84fd0742 0x2232187c87d0be2 0x35721d0c495093a) (w 0x19d433b86cb0e1e 0x8443fc8d17023e 0xc3c405884d1296 0x17c443e87c701ee)))) (q (q (q (w 0x3a429e8aee861f 0x19dc459821f023e 0x3a638787030d9a 0x1dc433680531515) (w 0x1fbc1b980f71a02 0x335426f84bb174a 0x105401384fd01d2 0xea62f087ee81d3)) (q (w 0x1f1c15d889101ca 0x213410887f901d2 0xdcc0b940e99016 0x7243e388910fde) (w 0x2a2a0b9c02709fa 0x32d4559899b14e2 0x208c27e837301ee 0xb6c17783a087bf))) (q (q (w 0x17ac30286191336 0x2cac1ef87ef088e 0x1b7c3aa81731a3a 0x1c6438b88231166) (w 0x3a42b285090e22 0x157c0ed88090fca 0x5d418786010ab6 0x9c646880709fa)) (q (w 0x1b7c3aa83de81d3 0x142438887190e2e 0x2024529880b0aca 0x1f943f787c70ab6) (w 0x223c44985ff0c06 0x2401380e910b2 0x34414c82970f3a 0x13f418380b701be)))))) (q (q (q (q (q (w 0x5d464688070a02 0x3a60c78801031a 0x5ce029804d09ed 0xf43c280e90f69) (w 0x176c597845a81d3 0x2d6a14bc5ff0c06 0x75c02e87e5112e 0x299412086c711ee)) (q (w 0x18fc31d87d71012 0x5d4108880b052e 0x1fba14bc7ab0f0a 0x10fc223848f163e) (w 0x1fe43c2845b08ba 0x180468787e4860f 0xc1c5978a1d061f 0xa543c282970f56))) (q (q (w 0xa56167820b0532 0x75a14bcacd1a01 0x125c27042998dca 0xc21d0c40d060f) (w 0x27e43f2403180ba 0x16d41f6c80707bf 0x8342d1449593e6 0x224ec1f1040a)) (q (w 0x313c25e811f1afe 0x320433a870b0d92 0x1a4c34d8699104a 0x25ac14c81cf00a2) (w 0x69407b82411a2e 0x17a42ac8d3e899b 0x13de43a829d0c02 0x14f640386611595)))) (q (q (q (w 0x173424d8d090c35 0x27e415688491a3e 0x20ac412853d034a 0x47c3ce866f0cda) (w 0x202427b80b701be 0x192466f44f781ee 0x1441568c4f039e 0x19cc14b88250d32)) (q (w 0x3dc05b811f0cda 0x143a14bc96b034a 0x1adc1a8884d0e26 0x3594156845b099a) (w 0x17fc300826b0bd2 0x27e414b8875053a 0x1ed427b80f7034a 0x126c56f879c852f))) (q (q (w 0x311c1a884cd891e 0x17420a880b155e 0x26543f28801010a 0x13dc14b880710a6) (w 0x134c3d587b501ee 0x2e9425d8d54810b 0x35940048809016e 0x64463c854d1a7e)) (q (w 0x24451884470a06 0x2f5a14bc8950fde 0x21342b2849b188a 0x13dc19489c889ef) (w 0x1f946b285531592 0x10a227bc7c71aea 0x13dc404853d0ab2 0x2dc06f8a210f3a))))) (q (q (q (q (w 0x224c300829d0012 0x1f1c2f8827712aa 0x1e140ba8297010a 0x3a414a88950f56) (w 0x3592042c7b5007a 0x8144fc81970a06 0x1fbc3e386611496 0x273c4ec85ff069e)) (q (w 0x26c214bc7ab0c7e 0x1dbc2b284fd0486 0x27e40b888491aca 0x202c3308297034a) (w 0x17fc30187ef0f8e 0x18fc4e789d90422 0x26c214bc7ab02ea 0x9042b2829d89fa))) (q (q (w 0x6944fc88491aca 0x224c3f786610f8e 0x844405888f0bfe 0xa760d2829c8853) (w 0x201a27bc05d0531 0x35944298565053a 0xa7607b84f70fca 0x1f944e485531591)) (q (w 0x1b1c47b81d700ba 0x2451083110666 0x13de3eb87ab12aa 0xe0c43484c90785) (w 0x29921c1c4470946 0x1a6417384a38d92 0x37c0eb859f8f3a 0xe0c3f28d3f00ba)))) (q (q (q (w 0x1f1c14e87ef088e 0x17e4404824109ee 0x84440584290c76 0x5d43eb87ab112a) (w 0x167c0e7429d852e 0x1f1c0d280df0482 0x17c433088751012 0x8443008a331016)) (q (w 0xa5c3eb87ab02ea 0x326214bc785053a 0x28c430087ef0be2 0x21f44fc86608707) (w 0xa7414b830e8853 0x1eac14a80850ff2 0x1ed401e878501d2 0xbb46038290807b))) (q (q (w 0x1174257879d0182 0x202c2a08199004a 0x12544fc892d100e 0x17ec16184470fde) (w 0x9b41c8828102ea 0x31fa042c7ab0852 0x2024405824105c2 0x18fc31d86330fae)) (q (w 0x69443381d281d3 0x840cc8541100e 0x3a42fd8085016e 0xa040ba826d0852) (w 0x128a042c7ab00ba 0x90417081d70d32 0x18cc3eb88091016 0x3a602e863f0c76)))))))))) (q (q (q (q (q (w 0xa5601285170331 0x2143e380e91125 0x662042c7ab02ea 0x3a622e8bc3004a) (w 0x154c1b08b7316b1 0x3a607480210332 0x3a425688971015 0xa043c280850fca)) (q (w 0x9b40d28a9e852f 0x2e3441287c7100e 0xa4c31f86a91126 0x30414b82ed0fae) (w 0x12bc256879d1016 0x5d404287e501d2 0x2163c287ab0502 0x16d46b288b51011))) (q (q (w 0x3dc3f7887d145a 0x201c13681a5055a 0x1eac4498b8d0f8e 0x359429f42978722) (w 0x20242b185651002 0x1d6414b863d0c3a 0xa4c35486b3104a 0xa761c880c105da)) (q (w 0x8143b7816514f9 0x15940ca8199134e 0x1eac0ba8d650aa6 0x59631e88090722) (w 0x22d4400836111e5 0x17642f886610f8e 0x18f440481650c02 0x1fe43c287ab0502)))) (q (q (q (w 0x30b20b2c613010a 0x30c6a788011aca 0x1a64240828f016e 0x1adc35d826d1156) (w 0x224c5c682970f8e 0x1e7425384b302ca 0x1e143d58175053a 0x2a7a0b2c391091e)) (q (w 0x1fbc5168d6516ea 0x201c13681a51682 0x224c5c6879d0f8e 0x594405884d096a) (w 0xe443c287ab0fae 0x3594457894a82cb 0xe4430085ff18e2 0xa5e532894a832b))) (q (q (w 0x30416f81950f55 0x1f1a0cac7850f3a 0x17c443e86611682 0x1e143d5879d032a) (w 0xa760d2886c832b 0x2ed40cc430f81ee 0x2f5c3f7837d17aa 0x2684404876f0872)) (q (w 0x339c362870514ca 0x12cc40583c305c2 0x5940ca84b5094e 0x1fe43d5828102ea) (w 0xf0a0b2c48f010a 0x12cc2398b8707f2 0x48c3ce80e5094e 0x1afa0cac4470b86))))) (q (q (q (q (w 0x202420a849595a2 0x1c140ca87d717f2 0x174247866f0db2 0x17aa251c4470be2) (w 0x9ac28881f3090a 0x8414781990326 0x2b7430082c3016e 0x17c414081750fae)) (q (w 0x202c1708ce6890b 0x13de2e1879d096a 0x111c25188ab090a 0x1eac02e848f02ea) (w 0x1fe43c281650fca 0x123c27b4485810a 0x150440f88068947 0x1a9a27bc7ab0332))) (q (q (w 0x2932288c7ab0a82 0x202428888010aca 0x224c5fc8601109a 0x123c0ba84a30fae) (w 0x5943f287ab00ba 0x17c404287f90f0a 0x1382288c4850fde 0x2ec07a864919a2)) (q (w 0x1c1409281231306 0x12143f785110cde 0x1f943d5805d091e 0x2143fc878502ca) (w 0x48c07b87ee890b 0x656251866f032a 0x1eac3f284290bfd 0x272c41a88008947)))) (q (q (w 0x30c1b6836f097a 0x1afc26b819d0176 0x1b6438282ad187e 0x9b402e86b70cde) (w 0x10544fc880701ee 0x1e8456a82ac8a23 0xa3c16c80bb0186 0x14444558ce70402)) (w 0x202c251863d1012 0x3dc4fc8807005e 0x1f9402e828102ea 0x128e13687ab0f0a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1918587496001439842308),(5,153933305790469),(11,515044718053547161499015979150),(15,66498963705999737574629509),(20,28412966787176825094217735),(23,1139537711398584407),(24,29319919473868719998050326),(25,1612345298024325127),(26,1010270297401675909507230244912),(30,1351732),(39,10920801280799883444231),(47,1460477106411747793835594132537348),(66,1013402286209302581),(67,1026919682362613909),(68,9887945740058032709636),(72,8412530502476195242009),(75,309514329482496960372060397585),(76,7047444454062500708488),(82,1033125767164584837124),(83,3468280650071422443539),(85,1153060607929073883),(90,968373436022988947),(95,1059710829103454884412294357021),(99,1033125766064871882756),(100,886396201694690895436865437737),(107,815239503753126021),(116,990902431021072549),(136,74357129229057802105979026),(142,279796514357360681515632173064),(154,2097206),(155,36875632109031151259328532),(156,66498963579883003948712076),(159,21762140573662811898560516),(161,1585335794821341201),(162,11806335077677747380245),(164,2213847999418284015624),(165,1540282755446104086),(170,1153060608935690388),(171,279807698139001512914401493030),(172,8117414157133615865989),(174,1000275199001013014158245199894),(178,8154366196474774224949),(185,8376890211578125316246546539552777),(191,10920927381589449711621),(194,17531343052985563626119172),(197,1085493417432424617),(202,609133294878265260213492981768),(209,28412966863738020437499911),(215,30829305680793252013326340),(216,194065480204308),(219,1008912431551160473),(221,72846304058985437424181417),(223,1139536063473451095),(224,1540282755714834454),(225,125906229543045),(232,130868913414113694409064465),(234,16980386007),(236,1080973868241920017),(238,1657386790648406055),(247,213858904293420),(250,68916520251364262515212420),(255,1153060608667033757),(256,15385147558008279416877),(260,633901471333153050184327495884),(263,515044718533180521813973803150),(264,2072801),(266,120959433744517),(270,2535578530158825217407875826237448),(271,13209309965288424874031),(272,1035927981732978822),(273,105015844151468),(277,3984960646211910934569),(281,11363757328498919055401),(291,33852062992223840661471248),(292,33852284393686771224117264),(297,1085473625350758577),(298,1540282755446136851),(301,70126184003803232857030790),(302,106115355779217),(303,16174997697),(308,39881545949709296881284768027238563976),(314,8486529153998753538089),(318,3800466176182147686438),(323,2292152471877090238220027570757657),(324,11363464595622852853780),(330,1049447027153633445),(331,11807073700452430741545),(332,1771072098453726347272),(334,11437445226701668032534),(339,124825649622825273462874167),(344,215426352397781691466688806934),(346,104465886920854),(350,1589797059492626440),(352,1396149423549374502),(353,1049454175321366676),(356,175934746837052),(357,1585335794821480477),(361,19647295278696244109811718),(378,103915996954781),(380,34155733401252737667211269),(386,4612172457769041362992),(387,1585335794821365837),(388,30527885995230375845429289),(389,13134545706772720951337),(390,7084410015749225414812),(391,93695551441256352915464217),(398,34155733495842075348271145),(400,106115691372716),(402,9076662876011016405140),(407,11806479192865823432752),(411,30527332525343723177058326),(412,16980516918),(415,6247616059698610531864942471454761),(419,58337607609947170532606112),(421,9445602264933125587089),(422,436896997979988023),(428,99143871148963304418385990),(434,8560320698774204096645),(443,13208332681418627137543),(448,1040449724912705683),(449,127548248104985),(453,31133049903827740552118294),(454,1035949974515990728),(457,7261835529744121302002566739337220),(463,51509349549918677013035279974718914564),(464,1585335794821341257),(468,7895715426936939946006),(472,8449545644995675234440),(477,224306412503116),(487,487303126865555194243714299978796327124996),(489,37783101282034713646039069),(490,131406270963909),(492,76171182117838041390915780),(495,7379161548077886939161),(499,2398324456702160904214),(501,1612345298024800335),(502,8486403041664314974233),(503,15385071001762416197637),(504,1459210814321369092),(507,11437373169107428777991),(512,529883977564299386089848102953),(527,123709689569481),(530,9445818456958974943392),(532,1112429243826249753),(533,15237433991081979469849),(534,132505782591689),(535,119860794826897),(536,9445818456959310471328),(537,123709689569425),(546,139104731668649),(560,1032535088169139764695795048484),(567,9076807008792956420246),(570,115462211010693),(574,963853893275656326),(576,3481959),(578,8154285131681481556021),(580,4612077861835095908377),(582,9445872508950931841197),(586,479172075962513678295199071991068365496328),(590,9445818460808271995045),(591,4575211414528572620828),(593,33234614815674128593180972301001613365),(611,188022595969049),(614,882774252951674932),(615,118209782145156),(616,1071984270166769830),(620,255046176679795866753950859272),(632,1153045214429700177),(634,1153045214363574432),(635,4726247146845954389565905689976857),(642,114853413662641073013882917),(643,32644723813294625893433412),(647,13134644792563807584292),(655,114856402354971227422957628),(662,1031445274437165220),(664,869294244891959444),(665,70428452356703584127434902),(667,40878588658345834222172338505426288662),(668,125357748822163),(669,1107986125795016852),(670,1974374),(673,1265541735216627734),(675,16980025501),(683,1022632168001165373316002144281),(698,1031448023216332969),(699,37480722248671019093557292),(702,886453927976544622506294968343),(703,9335137999112780685444),(704,138003139313814),(705,9335097462319832735945),(706,1044961022799741061),(714,911234489795985226393818087465),(715,1085498917339742412),(716,14942101406429315481606),(726,11843318662559812943920),(727,235851754471511),(730,140753999110345),(735,139103322169492),(737,2398315440155648008200),(738,396187059518215414764439674916),(739,1135033013669208236),(746,1544801748974714930),(755,27204041026120535947534340),(762,16979828883),(773,3320765255824928448516),(776,99517749117085),(784,1107986123713929267),(791,1589810803387867158),(801,1072075721353374567144484126761),(803,216055242866692),(804,218254266122244),(805,140749636436121),(806,33853243727977340482420752),(807,222652312633348),(808,224851335888900),(809,3514711),(810,15385147558008749203476),(811,1153060609606557853),(813,3514653),(814,1445717610041311280),(815,5192905994554511962466671706652840),(816,2023526),(817,103374594950219900188172295),(819,11363649245956488470569),(820,106113409425558),(821,153935319080968),(824,3449113),(826,3514649),(827,3547417),(828,905311496569036933),(829,3416349),(830,10268876852),(831,28412966742131482971783188),(832,3383583),(835,135802303979684),(838,6003873047959521407133030128091142),(843,3547433),(844,3481897),(846,3547447),(847,216060075294796),(848,217707194990636),(849,222105241501740),(850,224854020571180),(853,13023964316573926596628),(854,37783433305389451108974621),(857,3547445),(858,2548009),(860,69952104055032907638714903309909696534),(863,12101573072442572193800),(864,1153060609002791112),(870,3547457),(871,3252549),(872,8458527406315127535696094236581894),(873,9445872504003666608328),(877,4169450589554852831249),(878,3481929),(881,222657145061452),(883,217709342736460),(884,1878068121400131634),(885,1715938534814793778),(886,9445746396615218036881),(889,2810177),(892,2810167),(894,14020088513050473963580),(895,123160269398222),(896,69521167673649411661299865),(901,3514721),(902,1107986123713830951),(905,3416421),(906,3449189),(907,3481957),(910,76170222706976380177260564),(912,87971199107205),(913,255041944922882352690147565590),(915,6287762397439232959580875475959812),(916,114861087508179586625601596),(918,3210026233041367990301),(923,3481969),(924,115458654150789),(925,1022569606016082725675769102377),(927,13134568224770857803817),(928,15385039458423552778281),(929,1134992872366907445),(930,762589200042650530362150666244),(931,762589200042650528713487319046),(932,1044961021591625864),(933,1085493419378811016),(935,4611978786491718869030),(939,15790975927630359339028),(941,4612194980714980483113),(942,9297861653862831333392),(946,7895855044022208176169),(952,2951807853050911178760),(957,140752992002217),(963,2398324456700751585302),(964,810733703222796349),(965,12618536770069743583254),(972,1052283189273656539128162230280),(973,4612194980714644938793),(975,279807093676109723846278717476),(976,17531453724441157293981700),(978,3800421130838347137049),(979,34155880939179279707873309),(980,139103053758670),(982,1000348642757232654570198564870),(983,1026935627428962436),(984,8560302670631463428232),(985,86321663099012),(1019,11807303351597028188180),(1030,175926223011895),(1031,12618036868861838114889),(1032,12618036870511105556559),(1033,1139543212245459092),(1034,3579091739243838603272),(1035,13577366650332836921392),(1037,3468379737509561810964),(1038,3468379737509561810952),(1039,3800466176181677662233),(1040,1540284404713701401),(1041,3383639),(1042,3383607),(1043,292764214899187720),(1044,2287643992258225815572),(1045,3416445),(1046,3121505),(1047,37783433354953239219109968),(1048,4612235516962065334364),(1049,4612235513113774637133),(1051,3468379737512246435893),(1052,3210026235790281318420),(1053,115462211281029),(1054,11363464594523139842073),(1055,4611978786491584626724),(1056,1612349146651205702),(1057,120960373399705),(1058,140753327587452),(1059,37783101313557161721692201),(1061,70126147137333933349601433),(1062,17247993920),(1063,3579091739247999860758),(1064,10920801290145732263953),(1065,1892553),(1066,13245226163519336554518),(1067,5192923331756370241040753789149225),(1068,17181515945),(1069,8707894651363880632489),(1070,3579091739247999860806),(1071,2892097),(1072,3579091732649453518896),(1073,2629941),(1074,1932097572764876880),(1076,123709152665801),(1077,1153060607929073872),(1079,2629943),(1080,17181843657),(1081,84122639171612),(1082,135802303979668),(1083,106115355779241),(1084,112713432014996),(1085,153941761531924),(1086,2023510),(1087,2097238),(1088,3023207),(1089,1900727),(1090,13490380969),(1091,2398355982999064281110),(1092,1607847196626649136),(1093,226505905651792),(1094,3320765255823988736044),(1095,2097367),(1097,2097335),(1100,16510427305),(1101,968384434159108228),(1102,14765711508),(1103,8560185559446818193543),(1104,855784545856987271),(1105,8560329705973257527465),(1106,139102315061396),(1107,194068164886576),(1108,594281344819589377503037358216),(1109,3416373),(1110,1265544484197122068),(1111,34155880939183128199897108),(1112,140753999012041),(1113,3383655),(1114,37783101291044110716018729),(1115,968382783818088601),(1116,1607841698397339686),(1117,3210026235790281318425),(1118,85838345315539249942134796),(1119,824242854582861956),(1120,100615582834820),(1121,84122774044726),(1122,26296534932603932728795161),(1123,13134969048988199067689),(1124,3121509),(1125,12147925126),(1126,1445688469291941908),(1127,1873594759349370960),(1128,135254830145686),(1129,1135042362135544000),(1130,226503757905980),(1131,4612235510912603635741),(1132,3210026233041032257544),(1133,1391638675888324644),(1134,279804976653788186214161260582),(1135,135800424702085),(1136,22065294563946132607909913),(1137,1044961022799585444),(1138,83023128215684),(1139,77380587588826833874542796),(1140,3449161),(1141,981902929958609095),(1143,3579091732649990471688),(1144,76171182104325591764902084),(1146,139100905971886),(1147,3449129),(1148,1337631218984419376),(1149,1044961022799282309),(1150,235851754487888),(1151,37783433377471237355864141),(1152,1589839396126556220),(1153,1387141674270367780),(1154,1603349094557589540),(1155,100617461989524),(1156,1396149973036736550),(1157,10920927384338698674214),(1158,855784546058444950),(1159,4612172460519632535612),(1160,255046176679795871702692831273),(1161,2398355985748044693524),(1162,1585329197751697481),(1163,4612235510914550038588),(1164,188572754493532),(1165,1860039978256965687),(1166,125908712800453),(1167,4612235516959917588540),(1168,4612235516959917514800),(1169,28412966863738020437475350),(1170,10957874939872579977224),(1171,24181209932205710035435528),(1172,279803768023161519357078847496),(1173,2292152473992968654439164059787272),(1174,1153060608935731348),(1175,76171440408285519812329668),(1176,4169401061503622692881),(1177,14020088513049064480837),(1178,103366375415972),(1179,14765744324),(1180,3579082725450735714312),(1181,12101573072442572193860),(1182,1711436585126035539),(1183,940942028867029695485570678852),(1184,106115557138606),(1185,34156139337734042524713008),(1186,4169450602750603296816),(1187,4169401060404648001544),(1188,4169401061504159629380),(1189,17247993968),(1190,2531609),(1191,1391626030229389320),(1192,89464680070542517336350758),(1193,31133566403654604560826376),(1194,103366375415941),(1195,99517749108884),(1196,77682819070750988749480114),(1197,15571099841),(1198,34155733401264832295149588),(1199,900799097895395409),(1200,3579082725447514095624),(1201,9335097462319832473764),(1202,2693440830086247030804),(1203,1771072099553237975048),(1204,1607818055877165076),(1205,463918594066161671),(1206,2398346971949840908308),(1207,1396151622304055321),(1208,1764750391388116592179034271719444),(1209,30527332525343722908581896),(1210,2398355981899552555037),(1211,1878034033519509524),(1212,1540278906014556182),(1213,176473294159880),(1214,2398346971949840908296),(1215,22065294554938933353062422),(1216,1261048030589820950),(1217,1261037034399662085),(1218,108202661339699891323461673),(1219,3579091736498750930966),(1220,126035128835757662777286697),(1221,176478126571600),(1222,9445872508950931841198),(1223,3468379739158829252615),(1224,125908846542981),(1225,89464237222577360865640473),(1226,1892581),(1227,1261055727171215367),(1228,1396151622304178214),(1230,14020088513050473570349),(1231,905316444572688532),(1232,1441187618913329169),(1233,7084252354570109820981),(1236,31132238211059700178690070),(1238,14764515349),(1239,15101304860),(1241,14430011540),(1242,1441220604597764125),(1243,93393320049403090404974596),(1244,99516809379987),(1245,10920801280799883444249),(1246,1612349146651058246),(1247,3813863041891659549591098900258624461269573654),(1248,1261089810957910024),(1249,16510623937),(1250,132506722246871),(1251,16175128801),(1252,12886466733),(1253,127008962560166),(1254,117657945956485),(1255,15101255873),(1256,9298023809294114586780),(1257,9076811512392852299974),(1258,135254360244374),(1259,1261090910469521416),(1260,15101075639),(1261,16510656713),(1262,16980517096),(1263,1107994922022486151),(1264,15237474527328594370598),(1265,1040435979809603759),(1266,109963310866579),(1267,8486452634044358377606),(1268,91819959591047),(1270,99517749035161),(1271,3210003715043230949396),(1272,3800421130838347161625),(1273,17181843687),(1275,1153060608667295932),(1276,3800421132487614603289),(1277,8855401035659521876039),(1278,74357498236005664011919492),(1279,115461875736729),(1280,1044961019779252357),(1281,118210654806169),(1282,1040432131183132807),(1283,131951059410985),(1284,9298023808193663434908),(1285,15053106167432971141196),(1286,1107986125795221654),(1287,1603340847884836932),(1288,117659959222405),(1289,135804451463325),(1290,1080943079768596521),(1291,9482639885309171630216),(1293,13208332683068834390054),(1295,110513066672275),(1296,104465887043719),(1297,139103322128532),(1298,139101174472878),(1299,8855301925678172479529),(1300,963869838073323654),(1301,104465887043734),(1302,17181769943),(1303,17181769911),(1304,1900759),(1305,16175079625),(1307,8892344063958369771656),(1309,12214345791),(1310,99517749076101),(1311,14161068164),(1312,990891434092576900),(1313,900819985864597567),(1314,633901773896658357116427010258),(1315,1108003719926571031),(1316,1153060608666992797),(1318,15385147566807594008612),(1319,12101573072442572177416),(1320,1040457423172173988),(1321,77380587620358628872519861),(1322,31131979875570177766735876),(1323,421967249968925371922678417641454482661380),(1324,1837530776884428881),(1325,626470203840285498541820240044),(1326,309522188459762335418849640492),(1327,1261030437598470149),(1328,12618036865012607426579),(1329,3579091732646768836616),(1330,1441214007528095785),(1331,123709152592029),(1332,10920981420936351916049),(1333,37783101313557161721536541),(1334,34155954870293305093595158),(1335,120960373399709),(1337,13208332681418425950249),(1338,7674777890300112208007),(1339,139102315454665),(1340,132506252140713),(1341,16980336836),(1343,13134644792563942072388),(1344,123709488013469),(1345,1711436584052072507),(1346,1711436584052023325),(1347,14093426709),(1348,2804229396311381688324),(1350,11437229051170506792998),(1351,14020966716625669070893),(1352,6653432572926306143524798847303729),(1353,84627353257908789611397126),(1354,887312492832915590),(1355,175930249584699),(1356,6641530511650326749316),(1357,1265537886321950728),(1358,1771072098453726330888),(1360,9298167939327006572692),(1362,1819489987478298665),(1363,968389382095954055),(1364,2398355985746165415956),(1365,2398355985746165399560),(1366,238045945315336),(1367,2951807851951399550984),(1368,1153060607593316540),(1370,10920936392636995239944),(1371,309519165702432888233877053493),(1372,4612235513113841639501),(1373,8486470657789723353222),(1374,1026936177184374916),(1375,30528992813381748808515604),(1376,4538191810197216223254),(1377,423386198627786759),(1378,37782510824075525693349910),(1379,196264503443464),(1380,8412562074958963245224),(1383,119860861976724),(1385,14429167637),(1387,1711436585126076507),(1388,563012082002829357),(1389,8560226109437932347527),(1390,16980558017),(1391,120959433678900),(1392,115461875736723),(1393,13134644785966536564809),(1394,1396151622304153625),(1395,1108003719926767687),(1396,30527775260712291088408584),(1397,11437445232199360462895),(1398,11437445226701466550279),(1400,1441187618913361937),(1401,193520556703823),(1402,14020088513050138124341),(1403,16175136961),(1404,16174883009),(1405,1585320401457192977),(1406,87971198992517),(1407,16980558049),(1409,1157548812446998676),(1410,16980385975),(1412,9445872513900143747292),(1415,815239503753060485),(1416,1035941177416278153),(1417,31133418946813199999639560),(1418,9076622340863711936647),(1419,4612122919274464043068),(1420,1013416029299310728),(1421,6715078761425551040537),(1422,905307647540011140),(1423,436899747228958745),(1424,4169450602750603173905),(1425,31133418946813199999639574),(1426,12987070839973862776861),(1427,74357424376962982666748038),(1428,1035946125218201747),(1430,968361891083649159),(1431,1049447026616762533),(1432,87971199090823),(1433,9482513769128321556613),(1434,4538335942979625869334),(1435,8412530547011919970436),(1436,4612194980714175078429),(1437,193520556761168),(1438,140753999110373),(1439,139102650867860),(1441,2213848007114865426452),(1443,15973802213),(1444,17181761765),(1445,16980304065),(1446,67400824447229518330118164),(1447,1842020078028251140),(1448,2535541388934262114733742541340676),(1449,14765670469),(1450,14765711556),(1451,15385071001762416369684),(1452,125908847050953),(1454,118210789040263),(1455,1603340847884836900),(1456,3579091739248268337174),(1457,563003285842878486),(1458,4612194978516762697788),(1460,14765670533),(1461,1261037034668236822),(1462,9445818456959444811977),(1463,120959769223301),(1464,1040449725517054102),(1465,70126147096801536703266948),(1466,93997782959210404992327709),(1468,31133308234815860077936660),(1469,122060220211335),(1470,125908175888532),(1471,123708548587689),(1472,3468379734762796032020),(1473,16577495188),(1474,1108003719927685270),(1475,14899929238),(1476,74357203052067294224728214),(1477,139102650605716),(1478,17181761737),(1479,14094540948),(1480,887297097791078533),(1481,37783101282034714921214012),(1482,2398355985748178911254),(1483,1441187619047546897),(1484,1153045214564450461),(1485,16510755041),(1486,123708817047700),(1487,135254830145734),(1488,9076811514592211124359),(1489,175926222970928),(1490,14899929223),(1491,123708212748436),(1492,9335137996365948010660),(1493,1108003719927357575),(1494,34156213174253781957345348),(1495,2097383),(1496,1387141674270367764),(1497,1387190602873348146),(1500,139102650998985),(1501,139102315061401),(1502,139102650605721),(1503,8892375592454497796232),(1504,391848905736118322),(1505,125908846977172),(1506,14765162643),(1507,70123933275823716049158279),(1508,125907571474579),(1509,1135039063399170237),(1510,16510673065),(1511,13577312605486631624745),(1512,16510755017),(1513,16980517065),(1516,14362091615),(1517,120960708944025),(1518,125908847091913),(1519,1108007568822427798),(1520,122060220588185),(1521,2213857015963387609108),(1522,125907571515539),(1523,905311496300576903),(1524,905324141154082951),(1525,139104731668681),(1526,1108001519562055830),(1527,139103322169540),(1528,1112516666678870180),(1529,108312164221061),(1530,123160269275341),(1531,16174735529),(1532,16174817463),(1533,132506520838327),(1534,16175112375),(1535,1387207095547764756),(1536,16980517095),(1537,15369576631),(1538,905316444572688534),(1540,1441220604597878837),(1541,153937466564616),(1542,6652877967325561373995593695305798),(1544,1139540462795194525),(1545,14020088505352482988085),(1546,1040457421293019305),(1547,100617461989533),(1548,9335137998564367016093),(1549,135802840621203),(1550,3210003715043230982169),(1551,13134644792563807830052),(1552,170978420645936),(1553,16980123831),(1554,4612235510914549817373),(1555,1031424932129742981),(1556,116010624778388),(1557,17181745321),(1559,125908511432852),(1560,1900598),(1561,127555496870041),(1562,1108009217821368518),(1563,1585320401322975249),(1565,1974503),(1566,77680605177702377904586888),(1567,84628017435285879810891796),(1568,10846928735012546469897),(1569,1540282755445891091),(1572,118207768879236),(1573,1441214007528095761),(1574,255046176679795867854066466838),(1575,1396163716931960851),(1576,193520556818509),(1577,940942028867029695485570416676),(1578,139104396050647),(1579,240187571441019956135555612716),(1580,15369429161),(1581,8412580093755452072068),(1582,28412966764657727445843988),(1583,905320293467455641),(1584,4611978786491718869014),(1585,13577312604387119800337),(1586,12101501009351378804804),(1587,11363649242107862130708),(1588,968389931113570457),(1589,1783478785128718412),(1590,292766964819312662),(1591,120959769190533),(1593,3579082725450198777904),(1594,87971199082632),(1595,11437445230550093045801),(1596,15369691337),(1597,37783101318059662709833774),(1598,12101528030949210136644),(1600,15237433991081509568537),(1601,125908846616709),(1602,28412966764657727714304022),(1603,15503990977),(1604,118207768846472),(1605,100617461989529),(1606,1892521),(1607,139103322169477),(1608,10773132750418941878293),(1609,1842007985816510510),(1610,31131795439656287464644612),(1611,309512213530320782689804173358),(1613,34156250045217882449068076),(1615,8560194570494699421841),(1616,8412706204991989809284),(1617,1441187617906696221),(1618,22065294554938933353062420),(1619,720660063086321799),(1620,11363649245956354228265),(1621,107599010140683813456879657),(1622,222852783928994738480156295172),(1623,12987985061900783788040),(1625,12101424440460393652249),(1626,1540298698364862486),(1627,1955580071587468197908),(1628,15054128499942889365598),(1629,7707625167041774001019491640000556),(1630,124825391327875845084078121),(1631,12819284141),(1632,1787976884513071108),(1633,999917323165638749),(1634,1711436585125773371),(1635,13577312604387119996945),(1636,402913099869169875388582631721283182804996),(1637,762601591975086493424551100422),(1638,1711436585125814331),(1639,2089311044680134223620899460161575),(1641,11363487112520941248532),(1642,1585329197751574557),(1643,1585320400316342301),(1644,217707664891948),(1645,1711436585126035507),(1646,11363433064927097757716),(1648,13577312604387119996969),(1649,1819489987813892140),(1650,69519950026403262925840521),(1651,15385147558008749203492),(1652,1819489987679658030),(1654,1261055727976554521),(1655,1031427681043259561),(1656,8449369941929655590966),(1657,11363649248705133297709),(1658,58337533773424132162265223),(1659,596741507091464576815783280772),(1660,162184005533772),(1661,115461875507333),(1663,13209454080476500992079),(1664,1261055728110739476),(1665,15348154987922225438742),(1666,16175136993),(1667,16175079593),(1669,623994323909329235073576566948),(1670,29319956398883712532529156),(1672,309519165702432890982991708228),(1673,16980517033),(1674,31133418946813199999688726),(1675,4169428084752130891798),(1676,17181925608),(1677,76473450488728050480898217),(1678,13208377720165357772847),(1680,9445602257236007362720),(1681,792315780617812745034083524637),(1682,963878634367688837),(1683,3209972179398599802899),(1684,9076694401208206639236),(1685,70126183859670450447646854),(1686,16510656681),(1687,2398360480549229871108),(1688,34154847921514998585786385),(1689,140753999012009),(1690,31133160660864922755940356),(1691,84122707066889),(1692,13577312604388260847633),(1693,707149264069992584),(1694,226505905635415),(1696,2515249074903823188994761794166790),(1697,15680241429890661425200),(1698,14906410425564845801527),(1699,15089828488003660734473),(1700,8560158547195238596744),(1701,1261037035473543173),(1702,1391671665398423588),(1704,13208377720165559361615),(1705,824246703007793284),(1706,34155733495842073737371668),(1707,68009751991577410062631048),(1708,1914090321684774950),(1709,1711436584522055740),(1712,222852783929084819268595425286),(1713,11341987894),(1714,15637184584),(1716,15571099712),(1717,11843201538727361036295),(1718,1842034374364053553),(1719,30528070408622419048865812),(1720,950343643746607238),(1721,15054128493344745832477),(1723,139104731594977),(1724,15052980062794308763721),(1725,1365185175439622160390),(1728,10330568524685056909337),(1729,1842001386330562566),(1730,19647295278696243639926788),(1732,1044949476249731207),(1733,9999646744),(1734,421967250557140012251861602034232080875524),(1735,12618036868861837647879),(1737,13135072631779763200021)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2743081,get4 s2743081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2743081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e841a8892503a5 0x2dc05d80c308b6 0x339c100828f05b2 0x806136805d1156) (w 0x80436c87050929 0x806223805d082a 0x17ec161854d010d 0x3044b040878c7a)) (q (w 0x80440584b50f3a 0x202420a805d091e 0x128c3f78447010e 0x1f1c21481950fae) (w 0x5943f2805d090a 0x1eac1408175091e 0x21e04287f90f0a 0x13da0b2c26d12e1))) (q (q (w 0xe0c14a845d0042 0x1eac04287f90502 0xa541c140858f0a 0x2143f7844708ae) (w 0x21c3c287ab0502 0x6560128214810b 0x522100c36116e5 0x2143f2421585c2)) (q (w 0x216140808701d2 0x2cf2043c54d0939 0x339c38240e98c7a 0x48a242c9150707) (w 0x125607b8903129a 0x18a224ec5f101d1 0x6640c985150416 0x180c14a845b01b2)))) (q (q (q (w 0x2b7431a85d70bb6 0xdcc07f838a8947 0x359427bc26d034a 0x224c301887d0f8e) (w 0x201c28187ab0bfe 0x22dc3f74511932a 0x6740d28ccf0f8e 0x326c293852906da)) (q (w 0x2a142e486070ad6 0x1acc3ac861b0c3a 0xbb467382930e3e 0x64c3ce81f90936) (w 0x5d405b80d901aa 0x28c228ac7ab0502 0x145e2238c2f0586 0x100434b8d3703a5))) (q (q (w 0xe543e386e1034a 0xd441b984151106 0x2df422d87e50586 0x1fbc4ca880702ea) (w 0x2f6442e45278a2e 0x359422e8373091e 0x176c21f8601052a 0x1fbc28187ab0a4e)) (q (w 0x14544ca88070a2e 0x201c288863d1012 0xa04251880b132a 0x64c1028d208a23) (w 0x18fc0b785ff11be 0x1fe42888198840b 0x3592288c281040a 0x13742b2870f03a2))))) (q (q (q (q (w 0xadc20d8943033a 0x18f419e8809140e 0x17fc5ec8a110ede 0x17a4223816b0c02) (w 0x4c4096848f0bb6 0x6c012819508b6 0x8143fc851101b2 0xa040ba84a31016)) (q (w 0x16bc36541d18f56 0x12d43ce82df052e 0x1f5c2d286410c26 0x340a102c48f09a6) (w 0x14f417087e519ce 0x814404894b0ab2 0x39430085ff0fde 0x123c2ed843f088e))) (q (q (w 0x940ca845b025a 0x1f5c0ba80d90036 0x8061008b7c840b 0xcf628187e51aca) (w 0x10063f784011185 0x1a5417088ab1205 0x69449481d31296 0x17a458a89e68947)) (q (w 0x1f1c2f888830586 0x100409680470946 0x5d419e839106e6 0x8140cc8995100e) (w 0xa043d581d10fae 0x220c38e433d8fde 0xa5c40486130a9a 0xa4c45586c514ca)))) (q (q (q (w 0x2dc06a879d05be 0x5d419e87d70f56 0x1eac0e882050332 0x120c3d4433d8502) (w 0x15341fc84570c82 0x28c42398b87052a 0x66462484470bde 0x134c3d58205067a)) (q (w 0x236a19ec28103a2 0x69440489030482 0x21143e3854d05c2 0x201c19e88930c06) (w 0x64c4ca820d0416 0xa040ba82050332 0x8160e887d70f56 0xb7c4058a490f39))) (q (q (w 0x5d4481433d85c2 0x64c106820b067a 0xcf60e887d70502 0x20241fcc241039d) (w 0xcf43578699010e 0x5d45a48807034a 0x6640e887d70f56 0x2682043c2810326)) (q (w 0xe2a0ccc4171316 0x202a19ec1a506e6 0x65404344018eb6 0x8143fc8633095a) (w 0x6c50b8194810f 0x27245f644a381b2 0x230c2e284ed08ae 0x202412084a30326)))))) (q (q (q (q (q (w 0x202c31d829505c2 0x2c142f888931106 0x1eac14081750f8e 0x8143fc81d10fae) (w 0xcbe120832e852b 0x31dc40389c71012 0x22ac51d88250d8a 0x202c17089030d52)) (q (w 0x1fe414a82a5010e 0x2140e887d7040a 0x20fa042c1750f56 0x21e3e3826d1476) (w 0xd3c46f820b0335 0x5bc2aa81df0bfe 0x7463eb8d690c7e 0x4b444788931421))) (q (q (w 0x81606c801b0946 0x394461826d18d9 0x220c0434295825a 0x1f1a1a7c2111016) (w 0x1c6c45086b30512 0x2dc0668b5f0012 0x66c14a85651392 0xd3c2aa81e11002)) (q (w 0x74419482e1040a 0x341c10888091016 0x3234403828102ea 0x81607f8a6c83a3) (w 0x21f43f28bd90f8e 0x17fc42c888f1126 0x323440388090c82 0xa263fc86130652)))) (q (q (q (w 0xa261448bf7010d 0x2eec07f83e70f39 0xa5613685db10fa 0x2ef43f78bd90409) (w 0x22643f289750f3a 0x1f1c51d826d052a 0x344c4048c8d100e 0xa562618a6c840b)) (q (w 0xd3e072810b0751 0x4b415a80d918b5 0x358c2aa81db069e 0x202410282a51106) (w 0xca4144880b1a26 0x3234403828102ea 0x30f2102c1d10ff2 0x220c6b181db069e))) (q (q (w 0x323440382a51126 0xa44176879c83b7 0xea2144c0b701aa 0xa463f282c3088e) (w 0x7c40f9820b068d 0xa4406c81270336 0x201c2af855503be 0x49e07281db191a)) (q (w 0x10c3f283c11151 0x35400482950276 0xd14166813118ea 0x352413083410676) (w 0x39440487f903d6 0xa545f287e48087 0x240e381f10336 0x21f450880430082))))) (q (q (q (q (w 0x180451885d70bba 0x201c07281270c06 0x1fe440481db191a 0x126c43286b08083) (w 0x28c44268bd90512 0x15946a640438c06 0xc9c1a4884d0512 0x66c0f881f30416)) (q (w 0x10c2aa81df1002 0x5ac06c876f0836 0x19a4097812d0f3a 0x76c3e3826d0082) (w 0x3234403828102ea 0x8143eb81d10ff2 0x2bda020c809010a 0x1f5c02080438ab6))) (q (q (w 0x2c8a020c085040a 0x21f45ec841701fe 0x28c43b787e50f8e 0x1e403f88830c02) (w 0x3234403804103c2 0x10604281d10ff2 0xb0c093c0b7196d 0x3dc13685db02ea)) (q (w 0x4be43e85f10f8e 0x208c3ac8cb50c2d 0x2afa09dc6a90d66 0x3dc65b41d189fa) (w 0x9b40ba888f0fde 0x10144c341db8f0a 0x150c09141df8982 0x14ba0f5c04d0356)))) (q (q (q (w 0x221c2e784810432 0x2bac18b82b10d76 0x32b2102c0f70352 0x130408f800b0cc6) (w 0x330c3f780f7092a 0x2d9426f84910976 0x208c4128415122a 0x1ac438586750d52)) (q (w 0x6746a442199206 0x3dc24a82ad008e 0x1f942af860110fa 0x240c35488250432) (w 0x1594400428984da 0x1acc3ac85c70c3a 0xa2414687e503e6 0xbb4060826d0432))) (q (q (w 0x20942ab41f38936 0xa2c2e686fc8433 0x1c6c38b86b30eaa 0x1dba144c56516be) (w 0x6743f2822d193e 0xab410c83351896 0x1aa445588250d8a 0x1fbc136890301ee)) (q (w 0x15544418a310f8e 0x323440382891002 0x8422d421985c2 0x1162012c447004a) (w 0x4fc6054127824e 0x9c05d80c30cda 0x245c0891b1262 0x6542fa87c71476))))))) (q (q (q (q (q (q (w 0xa543f2855f1106 0x3c4261802f100e 0x1e1425a81c90502 0x18cc3fc86131296) (w 0x200413681d08523 0x2dc4428bdd0f8e 0x111c22b8351113a 0x47c52383948563)) (q (w 0x1c3c383867711d2 0xac43f2841509be 0x115c1a8889d016e 0x7c42d042b1888e) (w 0x272c268819b07fa 0xac4403854b0712 0x245d28bab0976 0x21f422380250bea))) (q (q (w 0x252c3fc82910fde 0xa040ba86330c62 0xa463c284b50c26 0x1f9410882950ff1) (w 0xac62ad855f1012 0x23141678d190c55 0xac451787c71476 0x1fbc078802f100e)) (q (w 0x1e141408291111e 0x7c0cd4291896a 0x183c306820d1a66 0x195c18181ff0bae) (w 0x12d414887d7109a 0x10404282810c26 0x17fc0978602803f 0x7fe3c28859025f)))) (q (q (q (w 0x20c416c8d1d18f5 0x172c2e78ce71166 0x136c42787050e06 0x49a148cd1716c6) (w 0x3c41368291091e 0x21f43308bd90f8e 0x1e142ed85ef0be2 0x310c18f81ae824f)) (q (w 0x1f1c2158c810016 0x6be411878501e2 0x228c40084fb183d 0x19dc38981af182a) (w 0x1c14381836d06ea 0x137c4c3854b0e1e 0x3c42618295100e 0x6be20a87850392))) (q (q (w 0x2d7c25d88fd0e31 0x20040048565174a 0xb0c2aa8807019e 0x111c0128a31191a) (w 0x1f9420a81af0fde 0x1fe440481271132 0x5d40ff863f0c7a 0x6bc42c87e4824f)) (q (w 0x1694320888f0fde 0x202c09384d302ea 0x3024379814a835f 0x164c6ac414b907e) (w 0x20840ef88070dee 0x27340cd8cf10376 0x33640d681f9121a 0x1a3c0a583110636))))) (q (q (q (q (w 0x1944324864f0e5e 0x31744c780bb0186 0x1fbc5ec87e501e2 0xa942f88a311132) (w 0x6bc404855b010e 0x1e140e4828102ea 0x202c09387d705c2 0x29e410c88088297)) (q (w 0x52c043c7f9010e 0x7c40581270fae 0x1043c2808502ea 0x2dfc31f812e803f) (w 0x224c16441278f0a 0x202c45586330d8a 0x1f5c16f80870526 0x3040ba87f9024e))) (q (q (w 0x35cc40440878f0a 0x2e1c32884bb17ee 0x39c07680530fde 0x2dac2e18ced01ca) (w 0xb242f888990fca 0x22ac33a870b0d8a 0xca416f82930d62 0x2022093c0c102ea)) (q (w 0x18f4176849b090a 0x2de2097c7d7109a 0x1fbc5ec880701e2 0x1f94097888f0ef6) (w 0x3040ba85f11132 0x7cc404412f824e 0x76c31a884d0c7a 0x3040ba812f0f8e)))) (q (q (q (w 0x1e1404381270fae 0x214020801f0f3a 0xff4236401f807a 0x2ad201ec5f30a6a) (w 0x129c1e1404180ba 0xe1c4e940858966 0x12ac21840878be6 0x3041768292824f)) (q (w 0x52e2258ae0825f 0x6b6177856d0c39 0x2f7a0d7c17d03a1 0x13fc52841bb8992) (w 0x76e1b18cfa83a3 0x11620f9c0d50f39 0x69445c41f9894e 0x202a0ffc4fd0616))) (q (q (w 0xb8416f879d1776 0x7fc1aa89b68433 0x14720ffc26d1952 0xd842a98b7d0bca) (w 0xac606a8ba68523 0xb2622580d108b1 0x202a166c55918a9 0x13b45c843278422)) (q (w 0x244a19dcb6908b6 0x7451f434784da 0xac4598813108b2 0x27b20b1c163095e) (w 0x241d580b10586 0x13b40958b310262 0x2c0a058c45913fe 0x255c4f68b31165e)))))) (q (q (q (q (q (w 0x2c42f4844b0012 0x128c614833a8163 0x1e2442340b18162 0xef41e084b88563) (w 0x126c43984588677 0xd9c5ce434f891e 0x21a41b088f086c7 0x2e7a1d4c5db0bb2)) (q (w 0x2b0448f43e78bde 0x58e06a816287fb 0x34f2218ccdb0559 0x1c2c38c446d8856) (w 0x128e00180e2890b 0xd22268c90109ad 0x18f44f9425384a6 0x2dc1a889b289af))) (q (q (w 0x8e611c85b089f7 0x17aa281c14110e5 0x2a405684710916 0x122e0d884e0815b) (w 0x1446029804d0c91 0x32ca28ac7a10559 0x145e02e89971526 0x23c2293c8111119)) (q (w 0x14d65be83610bca 0xd6229ec3f307cd 0x13241c643598d9e 0xcc576453f8782) (w 0xd8447583ac8a87 0x1d458e454b9772 0x155e1de8bf480eb 0x2361af808d07c5)))) (q (q (q (w 0xaea1afc38916e1 0xe262fb827f021a 0xec21f1c6391319 0x1ce21d8c06b06fe) (w 0x12ec477459f81b2 0x11c6239847106da 0x223a2d1c4bf1119 0x155c1b545c58c82)) (q (w 0x178606e87b28b8f 0x17ae5d288e5170d 0x325a251c0070945 0x2a5c19983350636) (w 0x2da42f5889c8667 0x59c27945f3888e 0x18162028af289e7 0x274050815f011d))) (q (q (w 0x1c4c4158728813b 0xb1c10382228c1b 0x11cc1d38b108447 0x3c1ab42c7970a) (w 0x118c2e7857c86af 0xe9e459882308d2 0x11ce07380ed1a5d 0x3b607380ed0c91)) (q (w 0x15f618d831503dd 0x173e0b384af0dd9 0x22307c8fb0011 0x29920c8c60f0322) (w 0x41c502460f92f6 0x186650a8a268c2f 0x116c22b84a70945 0x364004461f8892))))) (q (q (q (q (w 0x8fc4da4645819a 0x85c1e5888c8caf 0x2a0c19a83310c3a 0x265c3244659951e) (w 0x124462b466394be 0x1a0e62884db09be 0x2802044c2030111 0x11345d0420381c2)) (q (w 0x1a3e319892c889b 0x14f201ec3870079 0x9b41c9453d87ea 0x7d606d81f48727) (w 0x349a0efc36f03bd 0x3dc33f46918176 0x11b6261846c8cff 0x5ca079c0f303d5))) (q (q (w 0x22ac368417380ba 0x26c112809483d7 0x1fc1da40958146 0x28e1728af08137) (w 0x2002112c1f11411 0x1a6e40387ab0616 0x186a353c63d0bf9 0xada23bc60708ee)) (q (w 0x2a340e746d18642 0x1b5e176883c839f 0x2f1236fc63713ed 0x15344e246e1819e) (w 0x18be31789148dcb 0xaba376c5591389 0xe4a157c9bb0d6a 0x1adc4558c670186)))) (q (q (q (w 0xe4e35d84810d32 0x39414c46b5855a 0x12845ac46f382ea 0x2bac6c6471d8892) (w 0x28f42f4883a8e53 0x27e049809e8e73 0x210a3a6cc6b1ae5 0x30a23a8c4490942)) (q (w 0x1dee06d859f0036 0x20523c4c10917cd 0x351c09247cd80ba 0x15c41824811823e) (w 0xc1a182c23705ca 0x130425e83bb14b2 0x3c430743079972 0xe161c28ada902b))) (q (q (w 0x180240cc3510a1d 0x68429448359706 0x222457141a18b22 0x2e52207c565081e) (w 0x35aa139c2d504e6 0x25e4155452981ee 0x1dc241ec8251046 0xfec10448458832)) (q (w 0x211e31d888e8413 0x2af2424c6411125 0x238a432c4470bd6 0x219e2f28b730036) (w 0xf4a436c5db1131 0x126c639487385ce 0x2154539488785ce 0x215619e85d10ba6)))))))) (q (q (q (q (q (q (q (w 0x22462f68c3b11a5 0x1b7444ac7091675 0x10141b788ee912f 0x12f4220885c9133) (w 0x310c0058d349143 0x2086261882101e2 0x7ba451c0f108d1 0x15b411c41ef862e)) (q (w 0x15b618b8c7a8473 0x13ca0e3c039038d 0xf6c04744f3895e 0x7c412880990142) (w 0x1a7434b81ce811f 0x25043da4099833e 0x73e17f87b48143 0x182a128c3cd1265))) (q (q (w 0x130c01840138026 0x3e407e80c685ff 0x20fc4898b950022 0x2207cc31904da) (w 0x4a458740fd86be 0x202457c87e48253 0x192e32587b487b7 0x20fe59b80cb0011)) (q (w 0x11d2454c63f1719 0x69435a447581ba 0x5a45cc46b584da 0x1854463845c916f) (w 0xdfc1d648b9891e 0x231e05c8d0c9187 0x9fc1c0844f0e01 0x1e2460287210012)))) (q (q (q (w 0x12bc37043818216 0x94e129865e889f 0x30d21f0c3e10b15 0x44c29d458b86fa) (w 0x24d2089c5db0896 0x18f42d0465f803e 0x13fc68581d08b43 0x16b419a47018a82)) (q (w 0x136a2d6c4150482 0x17344bb43838706 0x2bd2390c9210d8a 0x246423447898b9a) (w 0xfbc36c8a4e91b7 0x14e02983550186 0x145a43dc67710f5 0x3384339873511d2))) (q (q (w 0x24420a88730f32 0x145e140805d0aca 0x1cd612188f914d1 0x29345ab80b71171) (w 0x22439c17d0e26 0x20c2471cb6f0dc2 0x2232418c607097a 0xdbc17782db0462)) (q (w 0x243c418894506a6 0x105424d8939128e 0x2c2118c56500ba 0x17b4300878501b6) (w 0x2c63e38c8d1126 0x1e6c17681630f19 0x17fc31f87a30eea 0xb6e3ad87aa81b7))))) (q (q (q (q (w 0x17b405887b501b6 0xb9435240b1991a 0xbbe4ca880081b7 0x1e2414640b18162) (w 0xe1621b838486df 0x1f3a16dc2db1001 0x1e2616d85ed1386 0x1743e485490709)) (q (w 0x56400480270d1a 0x21cc34a8a690ec2 0x148c3cd82cf05b2 0x1b843c4817d0aca) (w 0x323405882db095e 0x26b439f4159932a 0x29a434a871316ae 0x12bc0ac81670ec2))) (q (q (w 0x1e240be856505b6 0x270c4ca8c8d0162 0x270c3d141598bda 0x26542f682db02b2) (w 0x65459b4159991a 0x9dc60b84af01be 0x1f1c4ca81590f6a 0x27643eb4159991a)) (q (w 0x2b2216dc7c7032b 0xe1651089c913a2 0x241c16180250225 0x18041c2800901c2) (w 0x45c30985ed0a72 0x265416d832910a6 0x1f1c0ac80b1191a 0xbb43cd88008227)))) (q (q (q (w 0x22a43c643858f6a 0xe143ca878f0eb6 0x1d6c3c643858f6a 0x90465245498f2a) (w 0x1e2617680c10d1b 0xbb43c4879b0f9d 0x1eac1c289d90a92 0x2c464687c7132a)) (q (w 0xc9c08987b502b2 0x5f445584608163 0x44c24789888227 0x2c6058880882b3) (w 0x1a0a1c2c32313c5 0x2a5c19a8237045e 0x12ec3e644618986 0x1e2626780fc8a93))) (q (q (w 0x133c3c4827f0a65 0x1e26456811a8a67 0xc1a3c7c651060d 0x2b9c3b847a39022) (w 0x17423880e50062 0x1eaa3e6c41508e3 0x1bfc5b448a9991a 0x28c45c38b850a66)) (q (w 0x2c43e385ed088e 0x14cc08587848a67 0x2443da45338f8e 0x105422384708123) (w 0x14cc40485ed0fca 0x2502299c8a910a6 0x22b613b8955070a 0x105417fc0f105fd)))))) (q (q (q (q (q (w 0x105417f87ee91cb 0xbfe3f288090a66 0x1fb2476c1bf0fdd 0x1db2478c7cb0eb6) (w 0x11c02d813102be 0x23cc3cc889491e7 0xc723ccc41501aa 0x1e643a188958986)) (q (w 0x20623a1c75b0f06 0x123c382845d0e26 0x3542618b9309be 0xf4e20a83d30f1a) (w 0x5f438988b91499 0x4c403688c08f33 0x22e60af88198256 0x1ccc2d882430ec2))) (q (q (w 0xbb43c680d50f32 0x1dd43ea856507a6 0x5f447688f10e86 0x323429987e5082a) (w 0x1f1c17f8809132a 0xd4444b839c8487 0x35445c439d88ba 0x664247839c87a7)) (q (w 0x3541e9876700b6 0x1ffc17088870f2a 0x1f3c3f38241037e 0x1f9420a82430efa) (w 0x32343e3853305fe 0x16c20ccc809132a 0x1e4439983d30eca 0x15943cd82ed10e6)))) (q (q (q (w 0x90e3bc8add0fda 0x2bec3b783d30f39 0xbb42b288730e0a 0x90c26187850f36) (w 0x224a121c5ed082a 0xca4121839d909a 0x318c3ae42438fca 0x1c143848a4d0e6e)) (q (w 0x5ac0b08bd909be 0xbfc12147438aca 0x66440487c70a66 0x1eac42989951002) (w 0x22b44484199991a 0xe144a0865e8487 0x145c40542ff84ee 0xbfc3eb87e51002))) (q (q (w 0xbfe3c28853037e 0x9dc30b8243107d 0x214c3d581bf05fe 0x14cc0cc87b50fde) (w 0x2c43e38c8d132a 0x20ac62941999012 0x2242121c5650e26 0x2c43fc42ff8652)) (q (w 0x30445740b18332 0x30ec058419985be 0x145e02c8a628163 0x1dba299c08516d1) (w 0x19400446179a62 0x5f455f407180e2 0x15c4b3465f84da 0x17452788088ebb))))) (q (q (q (q (w 0x1d963fc88530fca 0xfa423f82c51119 0x51c198822f09c2 0xb9c4da849b0596) (w 0x1d942d289f31296 0x1b2c3878ca319ae 0x19d433b867b0dba 0x174092866f0ce6)) (q (w 0xa0406f8d8b0f3a 0x2dc3fc88530fca 0x25cc17741478fae 0x9b442987e500ba) (w 0xa5a117c0b10f6a 0x1b142e489f30d5a 0x1e9c089865f1012 0x44e058826d02fa))) (q (q (w 0x158c2d985ad1011 0x2d1c5a4851b0b1a 0x44c40084ff0a82 0x1e1410c80d50f3a) (w 0x7c0a387b5045e 0x2dc3fc88530fca 0xd4422988a90fae 0x7600e89fc8227)) (q (w 0x25f441281cb0559 0x48c170866d092a 0xbc02e80f71016 0xbe3da826d0f0a) (w 0x15141e285970a6d 0x90411b8809111a 0x20020a3c0b10bda 0x32a40ce836d1396)))) (q (q (q (w 0x208c45582ad08ce 0xcd436186c5104a 0x2d8c18b8313028e 0x214c3f281df172a) (w 0x3fc17080b104da 0x10fc3da880b0162 0x22a422c84490bca 0x1f5c3fc889d0fde)) (q (w 0x2743b741478226 0x16741ff86db04ce 0x247400e83d50ac6 0x23ec28d836712c6) (w 0x5544a58541168e 0x51c3098c01037e 0x11642f2844b0892 0x7c05885ed005e))) (q (q (w 0x22743f787d706a2 0x72442987e50226 0x30a422c401d9152 0x7020a3c01f013b) (w 0x51c00e41c1897a 0x26d4405401d8226 0xe641b689cb037e 0x19d40ce86dd0d96)) (q (w 0x2c461f89650ce6 0x1f9402e88090482 0x3612089c7ab10a6 0x56c0bf832d0266) (w 0x67c34086990d96 0xabc33686730cea 0x39418c88010236 0x11341af84bb123a))))))) (q (q (q (q (q (q (w 0x44c3f785f3010e 0x243ce805d004e 0x114c01180df1b16 0x1eac1208147016e) (w 0x17b41408c8d0592 0xd4442987e50162 0x744e388090fae 0x20043ad83268047)) (q (w 0x17cc04384c9123a 0x744e388090fae 0x44e22980230f6a 0x72440081bf0801) (w 0x1fbc0a3c9950267 0x20243eb88530226 0x8c3da801d138e 0x44c5e687aa8227))) (q (q (w 0x51c3d541138bda 0x44c44e87ef191a 0x271c40480230f6a 0x7642987d7003a) (w 0x3194352872f0b29 0x1c6c36c87330132 0x143c43982eb05b2 0x10540be85650f36)) (q (w 0x148c40582ef04da 0x2b7442987e50162 0x8e64387f90bda 0x105402e80f7155d) (w 0x44c6c5809c8227 0x7c05880230f6a 0x321c3fc88530fca 0x22a400e83511012)))) (q (q (q (w 0x1682011c01d09ae 0x2d1c380803d03e2 0x111c00f84ff0a82 0x18fc2e3863509ae) (w 0x111c2f98b69175e 0x214c00e80230fde 0x137418c88a6803b 0x2b3c1c383e70976)) (q (w 0x134c20a8641094a 0x114424788530fca 0x904058801d08aa 0x2b3a011c8090fae) (w 0x1fe201ec4a1010e 0x114422a803d0046 0x20ac49f4023803a 0x26ba01ec5650e26))) (q (q (w 0x202c3eb864105ce 0x27659987b4810f 0x12bc36289b50f39 0x6fc4058641007a) (w 0x1eac12080230fde 0x123c1a887d7191a 0x30ec4048801003a 0x1c1448a402390a6)) (q (w 0x18fc42687f9007a 0x1f9440080230652 0x74247835110a6 0x17fc4ca8c3b1012) (w 0x37c298401d8bda 0x2382089c7b50047 0x22346718aa5033e 0x2d8c5418caf0dc6))))) (q (q (q (q (w 0x20ac36e870f060a 0x19bc33986771016 0x72402e8981037e 0x1f9407b81df1002) (w 0x36462480fc828f 0x136a07ec447019a 0x111c1af80e50362 0x1fe425d848f016e)) (q (w 0x1e145d78b5509c6 0x56e00e89b301fa 0x202c38786b30dad 0x9b41e184b109b6) (w 0x33c3da8b850f3a 0x56c00485390152 0x12ec24184e30ff2 0x214c05885ed10ca))) (q (q (w 0x111c5d7801f03a2 0x3f43c28b55091e 0x1aaa054c01d1366 0x12c440584db05da) (w 0x120c27183c30ff2 0x111c5c28b870976 0xcdc454415b891e 0x7c0e8880104da)) (q (w 0x1e74058815b01ca 0x2a407087b501ba 0x26cc05b80fd0f0a 0x17b45d7801d16aa) (w 0x323409987aa8153 0x1d6433b8d011b16 0x123c04380b70c3a 0x214c058845708b6)))) (q (q (q (w 0x18fc3eb80a90fde 0x202c4e388090aca 0x7444008baf0c66 0x1ed2043c01f003a) (w 0x32343d589ed0266 0x7c00e81d110a6 0x18fc3eb80a90fde 0x17a44e38809175e)) (q (w 0x1743074087810e 0x202445480fd85ce 0x1f94319880b138e 0x2a43f780f710a6) (w 0x1f5c05880870f0a 0x22ea0adcbaf0c7e 0x1e742578adf05c2 0x202c043878502b6))) (q (q (w 0x2c431f86330fae 0x2a43f78baf003a 0x202c14084cc810f 0x1eac0df802f028e) (w 0x740e880b1191a 0x1fbc04387f9003e 0x45c42987e50152 0x1adc05d8514805f)) (q (w 0x21cc17582d902ca 0x9b43cd817d00a6 0x8c43ce80230f6a 0x323440487ab0aca) (w 0xbc3eb884d0c7a 0x740e8880101ee 0x1fe40588baf003e 0x1f9405487ef010e)))))) (q (q (q (q (q (w 0x35c4098402390a6 0x354503845b1662 0xbb4399879d0b62 0x5f43cd874310e6) (w 0x202c40485650f56 0x19f461489fe805f 0x202420a802f0f6a 0x1e1400f87d70c7a)) (q (w 0x32343f781bf05fe 0x2ebc05480870ff2 0x7400f81d11002 0x7601188530fca) (w 0x2ec2011c5331579 0xc4c139402f85c2 0x21e176861c80a7 0x11a2054c24510c1))) (q (q (w 0xd32058c10106ea 0x181c2684147882a 0xb8407c415b8922 0x404008864e81f3) (w 0xa2c1468cf319c6 0x1acc48482ad189e 0x32ea0b2c26d0d3a 0x9b4321417f933a)) (q (w 0x6fe692836a8363 0x7e20e5c8950eed 0x141412141d18892 0x7e641585650c1a) (w 0x3182117c90515e9 0xb845e042318632 0x19421e423784da 0x99e1d683b307ae)))) (q (q (q (w 0x9ce55e85e9166d 0x20ba0ecc1d90ed5 0xa5e25e84910c0e 0x2d8206fc0df0f69) (w 0x47a157c4bd0926 0xb16361866d028a 0xbbe25484b70785 0x16c217fc4a50f51)) (q (w 0x1f22196c73f078e 0x12ac1e1433787b6 0x1c5c3ac822e869b 0xb8414586af0d66) (w 0x48c05d8510845f 0x8c607782308517 0x24035889f0769 0x138c00f87390592))) (q (q (w 0xb262af885909ce 0x1dbc36b88631895 0xb9c03f807d0f0a 0x1834362880c86bf) (w 0xdd617383b706a2 0x17ec122872d10f9 0xdd421b84e70ede 0xb243da826d06be)) (q (w 0x2dfc3eb855f0aca 0xdd638e841e8593 0x9b41af83878e92 0xb2440085750f6a) (w 0x2dfc2af87d70f3a 0x20246b1880b0fca 0xd7e5bf87d68593 0x216430084e31425))))) (q (q (q (q (w 0xa321ccc55f0f6a 0x1d4c35987151b26 0x10dc6ab43d58eb2 0x9140f3876f007e) (w 0x326a01fc06b045a 0x79e2d585b10792 0x1ccc3598bb303f1 0x181c01f81e70e7a)) (q (w 0xf5457a861d199a 0x5d40c084af11c6 0x742b288070512 0xfe170826d0abe) (w 0x22c4271801f0a59 0xe6401f88010752 0x202c4048d6306be 0x341c10887e50592))) (q (q (w 0x114277809a807f 0x7c0f48d2b13d2 0x1fc2af801d1106 0x13f455b409b90b2) (w 0x1f9404d87848593 0xd7e25089368137 0x1f942af83b7083e 0x12b410483c28733)) (q (w 0x10d451b8b6d0942 0x7a2104c55f0c76 0x1c44459852b033a 0xea627e8565141e) (w 0xea4405863310d5 0x201c2af83b506da 0xea6404801f003a 0x283a055c6330155)))) (q (q (q (w 0x2ac40585651112 0x10dc20f876f048a 0x7440388090806 0xd8440082090752) (w 0xfc1cc835106b6 0x2ae3f28b7f0fae 0x1fba104c0d11371 0x1e2407280f7170e)) (q (w 0x113c3ce82df0182 0x7c10487b504da 0x11c03b806b0012 0x1f5c04d803f0156) (w 0x157c61887e516fe 0x312c3af403f8fca 0x6941fc40ab8f86 0x7be18981ee8733))) (q (q (w 0x20d21d4c5db0c01 0x2dba1e4c3610aa6 0xbf43da43d5896a 0xfe62f7858a85fb) (w 0xe321ffc3bf11cd 0xffa200c33b0906 0x24745aa43ff894a 0x196221bc2ff086b)) (q (w 0xdcc1d3443d88ee 0x10fe1b0884a874f 0x2282226ca810f69 0x14444c1444f8922) (w 0x9bc10b852688a3 0x124460483350ba6 0x208c365828d0fee 0x19b433a88ab0caa))))))))) (q (q (q (q (q (q (q (q (w 0x1ed2229c2e10cde 0x125c32a44679456 0x243a234c66f08a6 0x1ed223bc4110ad6) (w 0x2c5c42e427b84f6 0x114e229812488ff 0x12563038491122d 0x12962b78413121d)) (q (w 0x1ed2246c6390919 0xa6c3da41898312 0xa7e14f87b48537 0x1ed2178c2f10f69) (w 0xa843da42fb85f6 0xa8e15187b48543 0x1ed2071c28101c5 0x3443da40cb8196))) (q (q (w 0x38607087b481a3 0x1ed20c6c18d0f69 0x9e43da427784ee 0xbde17b87b484f3) (w 0x64a0c7c18f0f69 0xa040cd41938502 0x12a642187b48337 0x1ed225bc9350f69)) (q (w 0x241c3da42f585ea 0x13464ff87b4899b 0x1ed226bca030f69 0x23d43da44e792ae) (w 0x13fe50687b489df 0x1ed21a5c34b0f69 0x29043da450594a6 0x145651487b48a1f)))) (q (q (q (w 0x1ed2291c5390f69 0x20ec3da4527943e 0x14b630887b48a57 0x1ed2298ca210f69) (w 0x2d43da4533952a 0x14de4f687b4816b 0x1ed229cc28116e5 0x305c3da454197b6)) (q (w 0x15d661987b48a8b 0x1ed20dbc1b70f69 0x27943da40d781ae 0x163646587b48b17) (w 0x1ed22cac6870f69 0x14ec3da4597984e 0x16761408cf68a77 0x1ed22d0ccef0f69))) (q (q (w 0x151c3da45ab90ea 0xd961b287b48a8f 0x1ed2186c2810619 0xa0454c42038406) (w 0x7d60fa87b48b5b 0xac20a5c14b0f69 0xc943da42b18502 0x6460c887b4864b)) (q (w 0x128a2d9c2810c3d 0x70c3da44a38502 0x171e3a887b48387 0x1ed22f6c28110cd) (w 0x1dec3da460f9852 0x187e64587b48c23 0x802094c1290f69 0x9cc3da42018502))))) (q (q (q (q (w 0x18e653787b484e7 0x10fa104c2090f69 0x5d415042818502 0x10fe39d86928543) (w 0x190e53286550d89 0xb8412287211895 0x197e437896e8cb3 0x2df209ec4870279)) (q (w 0xec2c681910bca 0x6460a583ad076e 0x193a06dc2d501b5 0xa22027c7a1009e) (w 0x11da16ac2eb0302 0x3644c84477892e 0x16362e58c24890f 0xdbe455882b06dd))) (q (q (w 0x112c25180190011 0xe1e5ac83871786 0xfe41e184c90be5 0x1f4a33dc44710d2) (w 0xfe41e1468187b6 0xfe633d84ab0942 0xf454280150309 0x562b2882b149a)) (q (w 0x1b7c647857f17dd 0x5b406b403d87f2 0x12862ee829e830b 0x15fe0f68ce503c9) (w 0xd742bd854f0a31 0x9b416f8b9486bb 0x19ee05b86428af7 0x116c010820d0325)))) (q (q (q (w 0x17642ed8bf10a32 0x153c21683b68d0f 0x1ab625085fe885b 0x1b662aa8bf10c01) (w 0x147a36dc63b1125 0x3c185451f82ea 0x176c16141d383a6 0x19f42ff86030d5a)) (q (w 0xefc21d80948dbf 0x34c04581390782 0x160af80050006 0xd84045c553076d) (w 0x12e204acbe500ea 0x154c14040d387ae 0x112404a841f01a6 0x34c06a83c881a7))) (q (q (w 0xfcc1e140d390da 0x17440d087448273 0xa4c146817702f6 0xbb424d86548343) (w 0xecc2c181388503 0xd8406985530bca 0x2f94224809500ea 0x25433e83c8812b)) (q (w 0x107c53a83c2812b 0x2d641b0871d0956 0x76c5f2800900d2 0x108c53a40d3812a) (w 0xbfc49789da8273 0xf5c1b083a307e6 0xeca1dfc09516b2 0x2403483bf0aa6)))))) (q (q (q (q (q (w 0xd8404a81db17ca 0x2f9400480690116 0x22e04a81db06c2 0x221dfcb1d076d) (w 0xf0604a81db17ca 0x62c42c85bb0b39 0x62c34386008317 0x2f940ed83bf09a2)) (q (w 0x1a41d98045012a 0xf041b0808b0a9e 0x216c2db88588117 0x153c300409586c2) (w 0x2541dfc5d90317 0x11245be80190102 0xf5c21c84210786 0x22c1b083b3075a))) (q (q (w 0x17b45be40818a9e 0x2561b080770032 0xedc29085b71459 0x153c1b080190042) (w 0x6661785eb185e 0x20400c846b0315 0x18ec34385b48033 0x153c1b08391007e)) (q (w 0x15e431885bc8043 0xe941fd80210676 0x6400e825b071e 0x662a783610102) (w 0x1ac1ae874b0971 0x2df440982010bca 0x6400184a30b66 0x662a7808b06c2)))) (q (q (q (w 0x1794225858501c5 0xd8400c845708ba 0xf0a00cc54f0116 0x241ae806b177e) (w 0x1b842f284490a72 0x153c1b084571906 0x10841d840218032 0x112c1e185390012)) (q (w 0x230a01fc54f06c2 0x21c2040c3c30842 0x2df20c5c5190b6e 0x129c040803f0f66) (w 0x153c00c80210966 0x254216403f86c2 0x6401084a7007e 0x14aa00cc54f06c2))) (q (q (w 0x14ba010c3650bca 0xefc0c5403f9166 0x52c01080091b12 0x662a783610032) (w 0x2f22010c59b0b81 0x19409c4081819e 0x69454d811a80cb 0x265c6c1409581ee)) (q (w 0x131c41041399022 0x80609c83068317 0x208c45989bd08c5 0xc1e260858f06f2) (w 0x19d4385800b0f1d 0x15ac49e8b1e86bb 0x363c1ae4365892e 0x20b41b2435d8ca6))))) (q (q (q (q (w 0x35ca1b2c4c318a2 0x3fc2bd438f8d4a 0x101c2d443a58632 0xec600e853e875b) (w 0xefe1f482e10879 0xd22044c6650111 0x24c0fb4349997e 0x1a8a00bc3bd002e)) (q (w 0x3dc40d404f809e 0x3c2b38a888127 0x1eaa1dec50b0a12 0x18142d143c18b42) (w 0x29541bb43c98d06 0x9bc138817b0342 0x68614682930ba2 0x9be06180510291))) (q (q (w 0x15e428d85d90bf5 0x14946a1867284e3 0x1744ae8965024a 0x11f423343778482) (w 0x324c52c43d78a62 0xfce20c8cc687d3 0xbf4178813d0169 0x135c2a085330012)) (q (w 0x73c25c40b58cfa 0x2dec4ea84830b56 0x4b4334816f0076 0xf7433e81091662) (w 0x1eaa084c54109ae 0x63c3d5413d83da 0x32c13d829e831f 0x7664af81d88197)))) (q (q (q (w 0x135a05ac1090169 0x1fbc05a888f013a 0x2d60b58ca6813b 0x1eaa084c01f0545) (w 0x6c004416b9a5a 0x45200dcb310262 0x4ac04e845f0a4e 0x7b60b7899f1662)) (q (w 0x2e3c48e8427041d 0x171c29b819708b6 0x9741a58229030a 0x45428a80b30142) (w 0xbec17e809d08be 0x4ac598810905e2 0x2cc404140b382de 0x20e0b78b190c22))) (q (q (w 0x20a059c1ed0166 0x5c1e1408383da 0x9cc287836309d6 0x2c642e3806d00c2) (w 0xbf405983410106 0x5bc08482f105f6 0x162c08a401783da 0x2cc4095809d08be)) (q (w 0x5e0f6801702de 0x5c036c1b70c95 0x145400f8536802f 0x117c1a18b310256) (w 0x5e0848017013a 0x119c1a181030035 0xbec190861f00da 0x2c6200dc0170212))))))) (q (q (q (q (q (q (w 0x40c08380090252 0x5bc095801b002e 0x19c3d540178036 0x5e33e80168037) (w 0x1b6136833d0f55 0x249a041c49d0fe1 0x18fc3fc409d834a 0x740828b288167)) (q (w 0x4164e787bc8207 0x1b2083cb4b1015 0x5c3f2806d81fe 0x7440381070fde) (w 0x4a652286268213 0x18942c382570691 0x28940cd8cf48257 0x4ac314830105e6))) (q (q (w 0x6fc22d80d90c8a 0x344c61581290962 0x18d44498107002e 0x202c56e85db0bae) (w 0x4ac08487c68257 0x42640586351126 0x202c095c6350269 0x1acc19f8d64830b)) (q (w 0xebc20184dd0e1e 0x24034837f17b2 0x76c30180171836 0xffc53b83c30722) (w 0x2be40458129091e 0x41c56e85d70bb6 0x42442c87ab030a 0x1a6a034c80b0c6a)))) (q (q (q (w 0x39415686b70e26 0xd4422a83ab025a 0x4a4301801d00d2 0x175c2ed8af90116) (w 0x69400b826d15ba 0x42442c87ab030a 0xc9c3fc880b0c6a 0x13a034c01d100e)) (q (w 0xb6434b80990492 0x1c9407d805500b6 0x261462684d903fe 0x5f40d2826d06e6) (w 0x682027c22b0ae2 0xda44d94099816e 0x1efc04587b8820f 0x19e45f488be8213))) (q (q (w 0x1eaa094c1610cd2 0x200204dc09b0f36 0x1f1c3d5854d009e 0x18f45fc80430c06) (w 0x5c19483db1012 0x10e00e880700d2 0x9b40d280ff0559 0x1aec00e8807002e)) (q (w 0x105459d404f8f56 0x10c3e388930166 0x7c412b857e830b 0x17641b3851b0b12) (w 0x13c2aa8d2d0db2 0x22c3f28185054a 0x7c0348613003a 0x66e38480430b4a))))) (q (q (q (q (w 0x35424780870f39 0xd44043c45b08ae 0x18043fc85db1a22 0x13f43aa801712b6) (w 0x66c40080690aca 0x7440383730086 0x1d5404380168343 0x66c40080690aca)) (q (w 0x13e2043c5db0086 0x237c55e87af08aa 0x1fe20b7c5db02de 0x21c1a8816f1a22) (w 0x200427e80690bf2 0xdcc1c880430336 0x21e0d0801d100e 0x5be176849b0c39))) (q (q (w 0x1e7433480e50f15 0x21c2ff80b302de 0x74403801706e6 0x159437b875508be) (w 0x1a4021819b1002 0xd145e38d2a810f 0x317c2af885900fe 0xa9404381a18fca)) (q (w 0x1f92043c01f003a 0x21c3e38185110a 0x5bc3ce40878e12 0x224c3f280b30252) (w 0x21c02787c7030a 0x1c240cd88010aca 0x10c03480170eaa 0x69c1288d60809f)))) (q (q (q (w 0x1afc2e584430882 0x203c4f08395060e 0x2f644158823082a 0x224c38287030166) (w 0x1b7422f87c7030a 0x200404587e506e6 0x1c5c00b80691956 0x744038043009e)) (q (w 0x200404587e500da 0x5c03487ab1956 0x1c5c021801d100e 0x181c09b406d809e) (w 0x78c43b82bf111a 0x1e7400482ed00ce 0x2dc06a80d9091e 0x60460d845b08ae))) (q (q (w 0x34742848351033a 0x29fc50d8d5115c6 0x176c40084fd0aca 0x5c03485ff1856) (w 0x13c2408717003e 0x74403804300da 0x19c14a80b280cf 0x3fc021801d100e)) (q (w 0x7c00e82a50342 0x33e4620406780da 0xdcc1cd829703ba 0x29fc50d8d5106a6) (w 0x20043f284150aca 0x224c62c88850166 0x7440380690f8e 0x120438b86dd0086)))))) (q (q (q (q (q (w 0x1b40e4804f0e6e 0x167c624404380ce 0x1c12027c447058e 0x76424d84dd0502) (w 0x226c3ce84bb016e 0x19a45c380b5025a 0x5c624800913aa 0x223c059863d00d2)) (q (w 0x21f4518804f1912 0x5e02187ef003a 0x2e3c0b084010971 0x3640ed8b690262) (w 0x111c4e780690c26 0x1fbc43e8a31009e 0x5e00b801d0086 0x94a021c1e90f55))) (q (q (w 0xf8c68d8321070a 0x44052404f891a 0x200453f880680cf 0x1eaa034c80b1012) (w 0x11143d5406d8aba 0x29600e8b28810f 0x14d2059c01d0719 0x9dc36840b58032)) (q (w 0x4a62f88b1481b3 0x2262056c0af0159 0x8a404740af8982 0x4de170836e811f) (w 0x2a20b0c4911061 0x5ec1cf40a98836 0x66e2b58a90830b 0x5720d0c5670659)))) (q (q (q (w 0x21cc0ac415d84da 0x6de2ad87aa834f 0x1eaa0dfc2590f55 0x92c3d541898312) (w 0x77613087aa83b7 0x1eaa0f4c2630f55 0x157c3d541ed8aaa 0x83e2a887aa83e3)) (q (w 0x1eaa114c2650f55 0x9343d5422b849e 0x1e603c87aa8493 0x1eaa03ec07d0f55) (w 0x1cc3d5407f80fe 0x1be03787aa80e7 0x1eaa031c0630f55 0x6343d5406b80d6))) (q (q (w 0x6ce0d987aa831b 0x1eaa0dac1b50f55 0x7843d5407780ee 0x6e60dc87aa83c3) (w 0x1eaa0f2c1e50f55 0x7240e241e383c6 0x65e0e48196838b 0x15820c9c1c90325)) (q (w 0xb8423441c98392 0x147410681928497 0x6dc30141938a32 0x9360db8d04841b) (w 0x17f2127c1b71461 0x243a128c63d036e 0x94e20684970ae6 0x30c090800d051d))))) (q (q (q (q (w 0x1dfc00b87d0801b 0x308463b4121803a 0x351212bc3190482 0x1b41da4259919a) (w 0xcc08d406d80fe 0x1c7c10b8ccb009a 0x4dc48f89210cde 0xb8414685cd09fa)) (q (w 0x1362c783ac8067 0x2c9a12ec0f10eed 0x17dc15a8c691756 0x15940d342618216) (w 0x98e18c8346834f 0xc644cc886f065d 0x9ce0f68a3084cb 0x1ae03b806b0011))) (q (q (w 0x57203bc1f10c01 0x57637386e31982 0x147a0c2c3130309 0x23dc1cb885106a2) (w 0x117213dc05b11d2 0x22140c4b306ce 0x4a62f4844b0252 0x313c57581850731)) (q (w 0x1abc41286990552 0x6160d2826d0d52 0x22cc3ac8d5b14e5 0x4f2147c6a90d66) (w 0x3dc35a42978452 0x181c0bc81e68553 0x1bf41218a6b198a 0x1b1441582410aca)))) (q (q (q (w 0xb9c53286c90e6e 0x6442ec83d882f3 0x79e1b0855313b6 0x220a121cafd1aa5) (w 0x4a416142b583da 0x165c441867d0c3e 0xb0e31184a8857f 0xb1e6948b5d0011)) (q (w 0x9607080250999 0x64a179c2411351 0x2e245d241938bca 0x1b0422385ef021e) (w 0x374004410f8c62 0x2c9a06ecb8b0bea 0xec4ea4301888e 0x89c0e2403b806e))) (q (q (w 0x9fc08683890572 0x7162f88076821b 0x88609e82210085 0xcac39286971215) (w 0x694488898503fe 0x63c26641ff86e6 0x784065800884ff 0x792065c01b00e6)) (q (w 0x14420f0c2b70446 0x64c22b42b794c2 0x14220c9c55306c2 0x3620c0c5710302) (w 0x6ce17d80a10366 0xe40fb81890279 0x2a1c1494189836a 0x1c9438f86b30e82)))))))) (q (q (q (q (q (q (w 0x6240f242b982fa 0x13d409383c28313 0x1cc0044127884a 0x35b41dd401b8036) (w 0xacc11181e280e7 0x10c02282208447 0x77403e813c808b 0xace1208ba283bb)) (q (w 0xf22119c26d0465 0xb840d84321862a 0xcae54b80728363 0x268a196cce90e89) (w 0x434004434385c2 0x1dc3f243458bee 0x9cc1b543478bde 0xd2426985568693))) (q (q (w 0x111c2f98b6916aa 0xd1e1c883468693 0x21ec4ea43498692 0x252426f836d0e1e) (w 0x123c1a44353882a 0xf0c28080ac8693 0x2e145dc8bdd015b 0x16b425180e30602)) (q (w 0xa2c5544363888e 0x39c22880ec8517 0x1c2c30286e70516 0x302436386cb0ce2) (w 0x1b3c0cd40e785c2 0x1cc66c8371009a 0x23a439b8335047a 0x1c3c38387090d9a)))) (q (q (q (w 0xd4c3f240ed862a 0x3b426f419b9012 0x3b620a82e101ce 0x1cc63d865d0665) (w 0x39c262831b062a 0x295a076c41501da 0xbc189823d0022 0x302419a8aeb1206)) (q (w 0xb84366869d0d66 0x352c239401184da 0x101426286770062 0xc6c190888d0e1e) (w 0x8540bb80e7062a 0x25a4185403180ba 0xc43f240e782fa 0x125c248889d016e))) (q (q (w 0x22018c48f0692 0x1e743e380cf154e 0x2dc22382e104c6 0xc4223889d16d2) (w 0x1dfa018c48f0936 0x1e12067c79701aa 0xc444e817783e6 0x15da018c48f0936)) (q (w 0x33742d88bcf0b1e 0x1b1436488ab0e6e 0xb7c120841514ca 0xb4434b8cc883e7) (w 0xc2c184871b05ba 0x7440342158482 0x1f1c13681ae847b 0x2f7455381af9002))))) (q (q (q (q (w 0xd440bb83770fca 0x2d5444e85e11012 0xa2e2478141088e 0x7cc40083610fc9) (w 0x124c16f8b55115e 0x123c3ce88090932 0x72444187be83e7 0xa2c0f942dd803a)) (q (w 0x8f4018834915a6 0x16944a5888e83e7 0x43e08780dc8517 0xc6018828b03e5) (w 0x3152087c2cd021d 0x2da41b141f38a9a 0x17bc00e8447113a 0xc262a68a308517))) (q (q (w 0xc5644786330ff1 0x1b94400431b8062 0x21443b443218ff2 0x49c34c87df02ce) (w 0x1fcc35786ed0c76 0xc840be80e70526 0x2d5444e8351016e 0x59e12782e1003a)) (q (w 0xca073c0e71001 0x1a42b2871b0d66 0x202440081770fca 0x132c264891d100e) (w 0xd4405b87f907f2 0x742f98b55113a 0x202c0b3880b0282 0xc4247831b02cf)))) (q (q (q (w 0x74003810c8527 0x69413240078bde 0x2f741ad80ac821b 0x16b40718301170a) (w 0x2d5444e8b690946 0x2b62f7801d088e 0x39a132c293091e 0x13241a880b7123a)) (q (w 0x17cc5aa889d0996 0x743ce880705be 0x6c59640e78ff2 0x17fc066800909d2) (w 0x111c2f9889d16d2 0x1fe407380cd8bde 0xc4247829304ca 0x18dc0a681268063))) (q (q (w 0x2201ec5bf007a 0x2724186406380c6 0x53620b851681cf 0x3062106c63d0419) (w 0xc0c31585e3009e 0x184c426888e809f 0x17456342658062 0x35543f242938616)) (q (w 0xc365fc8aa71012 0x3a40d7c1af100d 0x17bc5aa8351003a 0x1b845b48009061a) (w 0x12ec44e80b7015a 0xc6e223848f0be6 0x12ec2f78bdd0335 0x2dc5aa83510be6)))))) (q (q (q (q (q (w 0xc6c0d7819b913a 0xd4405b8009061a 0x2da405686e10976 0x111c2f98b55113a) (w 0x233a186c01d091e 0x78c2b28713082a 0x1a43f2803b1756 0x202400f880b1002)) (q (w 0xd44106816b0bc2 0x2d5444e80ad00ee 0xee2f7801d088e 0xea18dc1f10c05) (w 0x1e1424787d7061a 0x9963fc803104ca 0x20a416c831f1119 0x3bc1dd8d8317c6))) (q (q (w 0x360c1758be285b3 0xb6607783bb05b2 0xbae26484cb0869 0x992186c4030e69) (w 0x99601887d7139e 0xc418fc0170fad 0xefc270403184ca 0x20ac365870f09b6)) (q (w 0x99633786750cee 0xbb4060894f1761 0x7e2199c0ef0643 0xc643a74349816e) (w 0x2dc32a4353834a 0xd8e1678b4286b7 0x2af401d808501c5 0x2e1405283010006)))) (q (q (q (w 0x2b7400e848b01ca 0x105422385ef02d6 0x1c4c034403b9012 0xd4420a84e10e0a) (w 0x5ac01d80b708b6 0x742f78add088e 0xee3c280311012 0xdb417f8b531275)) (q (w 0x39447489d5170a 0x105448a848b0e0e 0x1a62f78031088e 0x2dc0608b8b0f39) (w 0x134c2e2880900d2 0x11c201dc7850076 0x202422384150bde 0xb8433d40698f0a))) (q (q (w 0x1f94034803a814b 0x1fe2034c3150077 0x2dc01940e3939e 0xd443ac845b0d66) (w 0x20042b282c91826 0x9cc07187d7100e 0x1e14223880b003a 0x1a401d80311012)) (q (w 0xbac2f540338fca 0x1fe45118c8f095a 0xd341754069888e 0xccc3ce40e38996) (w 0x17407185f3095e 0xd0c32187d68593 0x133c08380b71012 0x12bc16487c7139e))))) (q (q (q (q (w 0xec407185f3170e 0xc4034880b0ff2 0x2002164c0330076 0x20243eb82eb8eb6) (w 0x1fe46bb863f1016 0x17bc16481c90bf6 0x1e1400e80330076 0x39463640338fca)) (q (w 0x4b405b82628077 0x6c3e3826d0076 0x5c3eb82190206 0x296a01dc033088e) (w 0xbfc4e4855701ce 0x2f844ea8b8513be 0x2eec08582611576 0x9cc00e803b088e))) (q (q (w 0x17142f78033002e 0x4c201dc033002e 0x138c2768ba50c8a 0x6c2f785ff019a) (w 0xee019803b0206 0x18b2066c2570479 0x178c07389370a26 0x277c5dd843705fe)) (q (w 0x27545c281c90c82 0x2aec441889304c2 0x111c06687c70216 0xc7c00b801d0bde) (w 0x754086880a819b 0xcc01d831f047a 0x20040718be081cf 0x1f1c582880b0eb6)))) (q (q (q (w 0x33418f83b101ce 0xce40480330076 0x152c47583f507cd 0xd845ee8a7b05fe) (w 0xca01dc44714ee 0x1f43d840cd868e 0x3bc35a8d6480fb 0x17bc300823d0722)) (q (w 0x39e06680330f0a 0x1f5a0eac3f90ff1 0x1e72095c80b0256 0xd1440084751672) (w 0x111c3e38aa718f2 0x4ac1c88681003a 0x39e066803301ce 0x254446e82c1087d))) (q (q (w 0x9d41c981a50ad2 0x1e1440388091002 0x4ae00e8c7904da 0x22c42a9803b0c81) (w 0xee19484d30bde 0x1e742238aa701b9 0x20043ad81991016 0x1e1440487c70076)) (w 0xcc06680e70256 0x22c01dc03303aa 0xcd8066 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1918587496001439842308),(2,4868332968512300235693847414374533),(3,118209782112297),(5,153933305790469),(6,93097618525725993520513029),(8,1072093857122430342382148296729),(9,3320765255824928448533),(10,69288544861294173983790269972288438301),(11,1581209),(12,16175112393),(13,84122438541352),(14,231),(15,165),(16,72846488539933675336630447),(17,8412661166796424061076),(18,118209781997620),(20,28412966787176825094217735),(23,11363757335096324431892),(24,14429167669),(25,131955825377333),(26,1010270297401675909507230244912),(29,131955824984117),(30,1139543211977138333),(31,15237506057474526461990),(32,89464311009554755215458329),(33,1044926384022028328),(34,70126183936238790938525736),(38,13577312604388663615561),(39,633901773749088898778180018333),(41,562985691509088278),(47,1460477106411747793835594132537348),(49,657605269384101928),(50,932355636938809479),(51,1365185175439756402694),(52,139103590604896),(53,110510717607976),(54,8892267502764704342056),(55,79723788017704),(56,110510717673609),(57,34155475169369098644045873),(58,110511187443849),(59,16510427176),(60,84122371432488),(62,8560302670631463428136),(63,110511187370024),(64,125907571548307),(65,8892339555959688691808),(66,14832746653),(67,139104731668520),(68,1783485376896278532),(69,15369576601),(70,71334740861516989435453573),(71,477902587829124472164515381380),(72,8412152194057900466201),(73,3468379737511575101460),(74,255041944258722998245600165896),(75,309514329482496960372060397585),(76,59489200162473197688741451840937623593),(77,557110800779703144673484120088),(78,255039829302720546188015509512),(79,62871780364736985262334092),(80,106115557081140),(81,1441220604597739537),(82,45037098975620703935963177),(83,3468280650071422443539),(84,4169401061503622676497),(85,96722920826060015942467638),(86,990910125991723061),(87,436896997912944648),(88,12617996332615961337863),(89,122060220776648),(90,1135033013870600340),(95,1059710829103454884412294357021),(99,1033125766064871882756),(100,886396201694690895436865437737),(101,1049422835011190824),(102,131956765024309),(103,1035909834756816920),(104,10000425012),(105,125909182521497),(107,720660062750679092),(108,9076667379610039926836),(109,1842040971433844782),(111,10537312308),(112,10000310324),(113,1031448024693031127),(116,135256105328833),(118,20771479601469491017550129718918291481),(121,3800358072196891090951),(124,4611978782643293749272),(126,309519164669266573278274854934),(129,118210923012243),(130,968380034971336758),(131,125908510998661),(132,819739251532431414),(134,37783101291024319506718761),(135,9335137991966961623197),(136,74357129229057802105979026),(137,106113879220276),(142,279796514357360681515632173064),(144,6845628440),(147,1153054010859249824),(148,950360136957984900),(151,11363757328497979400217),(153,68916150924617937790083113),(154,2097206),(155,15385147566805177770004),(156,15090697708022389874713),(157,93394131737687874263891990),(158,1044931881580167208),(159,21762140573662811898560516),(161,1585335794821341201),(162,11806335077677747380245),(163,4169401057655868891191),(164,2213847999418284015624),(165,13154541620),(166,3579091728798478139409),(170,1153060608935690388),(171,279807698139001512914401493030),(172,15385147562956551528489),(173,4612122919274396909628),(174,122516109028208143424992784200576392331268),(176,563009333559517271),(177,15100780697),(178,1072086602608110823239584227366),(179,76170444171474308199620661),(181,16510656552),(183,14020088505352818434077),(185,1022569605905532875518377140233),(187,9999450136),(188,37783101291044111387009053),(191,63140865403075486146672815893079564334),(192,13134644785966536368173),(194,765081100233190251251412410409),(196,70124560519167615516966952),(197,103373488217656165558485017),(198,90718635196456),(199,125905154768936),(200,8560320688878599569460),(201,8449599688186773545001),(202,15100993600),(203,1026915284114505769),(205,8855468600655960875033),(208,911231467481404650877782196265),(209,28412966863738020437499911),(211,15385147569556372758569),(214,14020088508101261893661),(215,69521647162831308235022356),(216,130870831952070099880812585),(217,9076667382909312073768),(218,96218475716648),(219,16175145000),(220,100616522227752),(221,1108009218089869462),(223,97318390079528),(224,1540284404982276118),(225,125906027847732),(226,13490380840),(227,1035927981531652233),(228,8855486620552901754921),(229,4056858288658010304705499165433880),(231,139101174472756),(232,14698127508),(233,7221270710536817952140875106910213),(236,1080973871396167761),(237,106114751782952),(238,8560194579840212541480),(239,436896997912944662),(240,609136623999638260204197675048),(241,792724804889280552),(242,1044931881714614312),(243,1135039062862274612),(244,132504104607784),(245,1032472520945181810018459394054),(246,15638241320),(247,1751935993403334700),(248,15638011944),(249,139104396026071),(250,8412661163494734856244),(252,15385251158945677746236),(255,255046176679795873351960272937),(256,7140101464690489066198192198328345),(257,127558717841460),(258,255041944812201889348811350041),(260,11007057972),(262,16174817320),(263,132506789388328),(264,2072801),(266,2292167331388617541469195364089860),(268,945840038749904949),(270,2535578530158825217407875826237448),(271,13209309965288424874031),(272,70126183859667699789512744),(273,57733181580107307199561768),(274,1135012671898640540),(276,132503030603816),(277,132503030849576),(279,37782916814576383022219300),(280,562985691240636441),(281,11363757329598632009769),(283,562997786539647029),(284,13577366650331427348521),(286,102),(289,100616052613256),(291,33852062992223840661471248),(292,97318524297256),(293,695760084810712847836158271508),(294,16175079464),(295,16174997544),(296,135256105033768),(297,4612122909927339950125),(298,1540282755446136851),(300,1000289706295338351192688705556),(301,70126184003803232857030790),(302,900803494196871191),(303,16174997697),(305,292766964819337236),(306,10367633172710677815349),(307,4868352776762629605346744353718407),(308,39881545949709296881284768027238563976),(311,2213848002167801323525),(312,9445872508951737442468),(313,15369691176),(314,8486529153998753538089),(315,12282388532),(316,12550823988),(317,4694824131540569483231481366167281460345905169),(318,3800466176182147686438),(319,1031424929914322984),(320,125907839983764),(323,2292152471877090238220027570757657),(324,37783101291044111051563044),(325,9335043411423024840757),(327,765084727010671615886188011561),(328,125907571605652),(329,255046176163264514691946455060),(330,4169428084752130842646),(331,8892375568811239211048),(332,1771072098453726347272),(333,103366039732276),(334,11437445226701668032534),(335,97867541938228),(336,846774596413063205),(337,103365100077108),(339,124825649622825273462874167),(340,31133566489222998286213145),(343,436899197472710678),(344,386275075358352202930248392745),(345,1441214007528054825),(346,15369429032),(347,119998505633616958197014537),(348,13245708056374570033193),(350,1589797059492626440),(351,1031434278112796724),(353,9482765980053840011316),(354,124522790807472577557241878),(355,9076766458802244567172),(357,1585335794821480477),(358,139104395911369),(361,19647295278696244109811718),(362,4612194981816908029997),(364,309512213530320777191708893190),(365,15100018742),(366,8855464086053499355177),(373,8412278309691746328617),(375,139103053660317),(376,106115557187636),(377,34155954726160522683949078),(378,103915527053364),(379,139100906020916),(380,34155733401252737667211269),(381,106115557072948),(382,106115556941876),(386,4612140932571649646633),(387,15237519568273341603919),(388,16175112407),(389,13134545706772720951337),(390,63170543525436334897569809),(391,93695551441256352915464217),(397,17181515816),(398,34155733495842075348271145),(399,1253440),(400,37780961243511994607386632),(402,9076662876008936013876),(403,1843324),(405,792319408243875860608025370673),(406,8194856070586474776323338138599428),(407,96718677764131257546350633),(411,109958679560256),(412,16980516918),(413,1135030266232430748),(414,31133049917338539434254358),(415,6247616059698610531864942471454761),(419,14430052392),(420,15385147569556372815893),(421,9445602264931716177972),(423,7748321630426986422324),(425,4612149924926826389545),(427,1459208065542299657),(428,119997989111268247358480454),(429,15385255662543895494709),(430,71282386854972152440712402337454538770),(431,15101288644),(433,6973107978131929743380),(434,4612194978517433819161),(442,125909182587081),(448,968384433085481113),(449,37782510954696407897251876),(451,574473397533615120672154124341),(453,31133049903827740552118294),(455,871543943390403547356719317021),(460,89464680079549716725309476),(462,12281937984),(464,1585335794821341257),(466,391848905400557597),(467,1022627332297918447693813170216),(468,1900755),(472,123709756727496),(477,224306412503116),(478,7220817623877865998254147981352966),(480,1031427681042202664),(487,487303126865555194243714299978796327124996),(489,100615851286673),(490,139101711081605),(491,7896062248092404195380),(492,76171182117838041390915780),(493,12952928328),(495,7379161548077886939161),(496,1135037413527888044),(500,279803768650400357460446978094),(501,1612345298024800335),(502,8486403041664314974233),(503,15385071001762416197637),(504,1459210814321369092),(505,13577312604386650234897),(507,11437373169107428777991),(508,15101255881),(510,37782916652445147639242774),(519,37783101282035263670394928),(527,123709689569481),(532,1112429243826249753),(533,15237433991081979469849),(535,119860794826897),(536,940928126220081600452744232982),(537,123709689569425),(550,123709487816756),(551,563003285842878534),(553,20771276762515151198313905717109751816),(560,7140200499893041555766133372977193),(566,3579082729298288107545),(567,9076807008792956420246),(571,563012082338471996),(575,37782510954696409709330492),(578,2924897),(579,125908846583941),(580,4612077861835095908377),(581,3579082725447514112020),(586,563003286044237884),(590,132506520658103),(591,4575211414528572620828),(592,135800693096500),(594,37782658542159797596684305),(603,103366375276596),(614,100616321007668),(616,115461875507252),(627,97868145918004),(631,139100905914420),(632,1153045214429700177),(633,1013431975908974737),(635,3800421132487614701609),(637,14428971029),(639,1107986125392363572),(641,86321931657268),(642,77380587620358628872519732),(643,32644723813294625893433412),(648,1787969185918369801),(657,125357748543540),(660,1445703312832929799),(661,115462210887732),(662,97868213100596),(664,104465886666804),(669,1107986123714625588),(670,14430118095),(672,120960708714548),(673,108210298300759652438523911),(674,100616321081396),(675,16979828788),(676,67401193526237176787050516),(683,15034212557),(694,2535581007851886648683955633995831),(698,127554355929140),(701,2398355982999265452054),(702,213859374194732),(704,138003139313814),(710,4612122919273859915805),(714,135802303840308),(716,14942101406429315481606),(725,135802303709236),(727,235851754471511),(730,140753999110345),(737,2398315440155648008200),(743,1153045213155139729),(746,1544801748974714930),(752,10537312390),(755,27204041026120535947534340),(761,14899970263),(773,3320765255824928448516),(774,15385147566807593812028),(775,116009483796532),(779,43525498799085819600773140),(780,1080969473349263401),(783,100616321048628),(784,1107986123713929267),(791,34155733486834874482630678),(796,120960373202996),(801,309519165370242858526209024020),(802,10268876934),(803,216055242866692),(804,218254266122244),(806,33853243727977340482420752),(807,222652312633348),(808,224851335888900),(810,15385147558008749203476),(811,11806479192864413949969),(812,37783101313542317509083153),(813,3514653),(814,1445717610041311280),(815,1445691218205130777),(816,2023526),(817,119996218165268932454457362),(819,11363649245956488470569),(821,153935319080968),(826,3514649),(827,3547417),(830,10268876852),(831,3468379729264097042452),(832,131948912115776),(838,34154847921514999659569172),(839,139104328884372),(840,391842307055493139),(843,3547433),(844,3481897),(846,3547447),(847,216060075294796),(848,217707194990636),(850,224854020571180),(851,135256105353409),(853,13023964316573926596628),(854,140748495421492),(857,3547445),(858,31133566345106709893292054),(860,69952104055032907638714903309909696534),(870,3547457),(871,3252549),(873,9445872504003666608328),(875,11363757328498918924313),(877,16175079607),(878,3481929),(879,140750911381556),(880,14765236371),(881,222657145061452),(883,217709342736460),(884,1878068121400131634),(885,1715938534814793778),(889,6088105614258915713032),(892,2810167),(894,14020088513050473963580),(895,123160269398222),(901,3514721),(902,1107986123713830951),(905,3416421),(906,3449189),(907,3481957),(910,125909182669001),(913,255041944922882352690147565590),(915,6287762397439232959580875475959812),(916,51509674140275880401838574466934915076),(923,3481969),(925,1022569606016082725675769102377),(931,762589200042650528713487319046),(934,1010278768700028940587551522845),(935,4611978786491718869030),(939,15790975927630359339028),(941,4612194980714980483113),(942,1771072099553237975057),(952,2951807853050911178760),(963,2398324456700751585302),(967,871547570758171728342870441988),(975,279807093676109723846278717476),(977,7140101464690489066198191392890900),(978,3800421130838347137049),(982,1000348642757232654570198564870),(983,1026935627428962436),(998,609131486839352852615627350041),(1031,12618036868861838114889),(1034,34155364430349063527014408),(1035,13577366650332836921392),(1036,824246703007891601),(1037,3468379737509561810964),(1038,3468379737509561810952),(1039,3800466176181677662233),(1041,3383639),(1042,3383607),(1043,292764214899187720),(1044,2287643992258225815572),(1045,3416445),(1047,37783433354953239219109968),(1049,4612235513113774637133),(1051,3468379737512246435893),(1052,3210026235790281318420),(1054,15237402456538739040278),(1056,1612349146651205702),(1058,34154847944013755067801608),(1059,16175079639),(1060,1135039062526656695),(1062,17247993920),(1063,3579091739247999860758),(1066,31133049917346786107006998),(1067,5192923331756370241040753789149225),(1070,3579091739247999860806),(1071,2892097),(1080,17181843657),(1084,112713432014996),(1086,2023510),(1087,2097238),(1088,3023207),(1089,1900727),(1093,226505905651792),(1094,3320765255823988736044),(1095,2097367),(1097,2097335),(1101,968384434159108228),(1102,14765711508),(1105,1540282755446259737),(1106,139102315061396),(1109,3416373),(1113,3383655),(1114,37783101291044110716018729),(1115,1153045214564720797),(1118,85838345315539249942134796),(1122,26296534932603932728795161),(1123,1967628966458616865710637108477956),(1124,3121509),(1128,135254830145686),(1129,1135042362135544000),(1130,226503757905980),(1131,4612235510912603635741),(1132,3210026233041032257544),(1133,3579091739247999762454),(1134,279804976653788186214161260582),(1137,120959769223302),(1138,4169401057655868694553),(1140,3449161),(1143,3579091732649990471688),(1147,3449129),(1151,37783433377471237355864141),(1153,1387141674270367780),(1159,4612172460519632535612),(1162,1585329197751697481),(1165,1860039978256965687),(1169,28412966863738020437475350),(1173,2292152473992968654439164059787272),(1186,4169450602750603296816),(1189,17247993968),(1192,89464680070542517336350758),(1193,31133566403654604560826376),(1196,77682819070750988749480114),(1203,1771072099553237975048),(1205,463918594066161671),(1206,2398346971949840908308),(1207,1396151622304055321),(1214,2398346971949840908296),(1215,22065294554938933353062422),(1216,1261048030589820950),(1217,1261037034399662085),(1219,3579091736498750930966),(1220,126035128835757662777286697),(1225,89464237222577360865640473),(1227,1261055727171215367),(1228,1396151622304178214),(1232,1441187618913329169),(1239,15101304860),(1243,93393320049403090404974596),(1247,3813863041891659549591098900258624461269573654),(1248,1261089810957910024),(1249,16510623937),(1255,15101255873),(1259,1261090910469521416),(1260,15101075639),(1261,16510656713),(1262,16980517096),(1271,3210003715043230949396),(1272,3800421130838347161625),(1276,3800421132487614603289),(1277,8855401035659521876039),(1283,131951059410985),(1285,15053106167432971141196),(1287,1603340847884836932),(1297,139103322128532),(1303,17181769911),(1304,1900759),(1305,16175079625),(1313,900819985864597567),(1318,15385147566807594008612),(1324,1837530776884428881),(1326,309522188459762335418849640492),(1327,1261030437598470149),(1330,1441214007528095785),(1331,123709152592029),(1334,34155954870293305093595158),(1341,16980336836),(1343,13134644792563942072388),(1346,1711436584052023325),(1358,1771072098453726330888),(1360,9298167939327006572692),(1365,2398355985746165399560),(1366,238045945315336),(1368,1153060607593316540),(1371,309519165702432888233877053493),(1372,4612235513113841639501),(1373,8486470657789723353222),(1374,1026936177184374916),(1377,423386198627786759),(1378,37782510824075525693349910),(1387,1711436585126076507),(1388,563012082002829357),(1393,13134644785966536564809),(1394,1396151622304153625),(1396,30527775260712291088408584),(1403,16175136961),(1405,1585320401457192977),(1407,16980558049),(1412,9445872513900143747292),(1417,31133418946813199999639560),(1421,6715078761425551040537),(1424,4169450602750603173905),(1426,12987070839973862776861),(1432,87971199090823),(1434,4538335942979625869334),(1437,193520556761168),(1438,140753999110373),(1439,139102650867860),(1441,2213848007114865426452),(1446,67400824447229518330118164),(1447,1842020078028251140),(1448,2535541388934262114733742541340676),(1455,1603340847884836900),(1457,563003285842878486),(1458,4612194978516762697788),(1460,14765670533),(1462,9445818456959444811977),(1463,120959769223301),(1466,93997782959210404992327709),(1470,125908175888532),(1472,3468379734762796032020),(1474,1108003719927685270),(1475,14899929238),(1481,37783101282034714921214012),(1482,2398355985748178911254),(1483,1441187619047546897),(1485,16510755041),(1489,175926222970928),(1490,14899929223),(1492,9335137996365948010660),(1494,34156213174253781957345348),(1501,139102315061401),(1509,1135039063399170237),(1512,16510755017),(1513,16980517065),(1516,14362091615),(1520,122060220588185),(1525,139104731668681),(1528,1112516666678870180),(1529,108312164221061),(1533,132506520838327),(1534,16175112375),(1535,1387207095547764756),(1537,15369576631),(1542,6652877967325561373995593695305798),(1544,1139540462795194525),(1545,14020088505352482988085),(1550,3210003715043230982169),(1553,16980123831),(1560,1900598),(1563,1585320401322975249),(1578,139104396050647),(1582,28412966764657727445843988),(1584,4611978786491718869014),(1589,1783478785128718412),(1591,120959769190533),(1596,15369691337),(1598,12101528030949210136644),(1602,28412966764657727714304022),(1608,10773132750418941878293),(1610,31131795439656287464644612),(1613,34156250045217882449068076),(1616,8412706204991989809284),(1617,1441187617906696221),(1620,11363649245956354228265),(1621,107599010140683813456879657),(1630,124825391327875845084078121),(1632,1787976884513071108),(1638,1711436585125814331),(1641,11363487112520941248532),(1642,1585329197751574557),(1644,217707664891948),(1648,13577312604387119996969),(1649,1819489987813892140),(1651,15385147558008749203492),(1652,1819489987679658030),(1657,11363649248705133297709),(1663,13209454080476500992079),(1664,1261055728110739476),(1674,31133418946813199999688726),(1675,4169428084752130891798),(1678,13208377720165357772847),(1681,792315780617812745034083524637),(1690,31133160660864922755940356),(1692,13577312604388260847633),(1693,707149264069992584),(1696,2515249074903823188994761794166790),(1698,14906410425564845801527),(1704,13208377720165559361615),(1714,15637184584),(1719,30528070408622419048865812),(1721,15054128493344745832477),(1723,139104731594977),(1724,15052980062794308763721),(1725,1365185175439622160390),(1728,10330568524685056909337),(1729,1842001386330562566),(1732,1044949476249731207),(1733,9999646744),(1735,12618036868861837647879)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2743081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37634982d10e75 0x20042b4895111ba 0x39e1368275034a 0x2004654870d12a1) (w 0x1b1436388ab11ee 0x4b2095c241066a 0x160403a862d029e 0x23444d407586fa)) (q (w 0x11bc17783c30746 0x1e7c2b18c1100ea 0x57c441876f0836 0x2004405879d02fa) (w 0x4ac16782e105be 0x1f1c0858381000e 0x8f407385ef09a6 0x1d618f801d068e))) (q (q (w 0x8f407383f90f79 0x1d400e8347063e 0x236019803b019a 0xb844058aff0ff1) (w 0x1d4046810b0256 0x33418f83470bde 0xce40480330076 0xee0f281c70279)) (q (w 0x1744a984fb1add 0xca03ac17d04da 0x1a644c9408d84be 0xd540fe8673192a) (w 0x52454e81251ade 0x33602e817d0526 0x275a046c08d0fad 0x4ae3588b870cea)))) (q (q (q (w 0x202c07282651301 0x1e74011810f170a 0x1d457480b70f8e 0x1f94400805d019a) (w 0x17bc00e8447100e 0xc4019824f0612 0xa2a011c08d09a6 0x59a018c03d095a)) (q (w 0x4ac097403d895e 0x2b43ce84e50182 0xc40be880b007a 0x200402e863b024e) (w 0x93c18487e50ff2 0x1e14011808d0066 0xcc2ac8a308047 0x1bfc65040238046))) (q (q (w 0x2f845c280030aae 0x17bc00e84471576 0x2662018cbfb0216 0x20043ce81a516ea) (w 0x224c2a688070f8e 0x743188bbb18aa 0xd4c3e3403d888e 0xf401888071016)) (q (w 0x93c18f84d3003a 0xc442387f88063 0x220a01ec3470063 0xd4c40340758ab2) (w 0xc4166801d1016 0x1d43e3803d063e 0x8e01980230062 0xb62018c0f714d9))))) (q (q (q (q (w 0x20ba019c0f71a2e 0x29fa01ec41b166a 0x19bc38983ef0c16 0x5fa046c565023e) (w 0x164464d87550c12 0x15945078bad0e2e 0x19bc4c140ad89fa 0x4c305835707de)) (q (w 0x2b62b282d5015a 0x283a046cd170119 0x2ec009835d0e32 0x4e68b8565011a) (w 0x48c69c80bb027d 0x1acc399811f001a 0x283c38d87130cee 0x1ad413683d1079a))) (q (q (w 0x11e42ea81c0811b 0x9b4046849f08f6 0x3dc3c384fd12d6 0x122c18b83e8811b) (w 0x42e13688291686 0x2c84387813f1559 0xeec52c856709c2 0x42c06180bb1b06)) (q (w 0xeec6c18c5c8217 0x47a087cac303be 0x360c229412b8496 0x130463583bb0a22) (w 0x32120a7c373089e 0x169c19a416785be 0xa1414184df16be 0x1c4c3748703023e)))) (q (q (q (w 0x1bd441186cd0cee 0x11ec23c81c10df6 0x59c68b84fd093e 0x19dc359800c82cf) (w 0x1104221870f1a6a 0x236c42784db0ba6 0x1024445400d82ce 0x61c6734167860e)) (q (w 0x61e02e881482ff 0x22f20ccc65d0669 0x15c5af86630112 0x9bc38b86750cb6) (w 0xbb435786b10292 0x5f434880c1025e 0x11942e588328113 0x4be26180f10316))) (q (q (w 0x12920a4c497021d 0x360c1dd81c7892e 0x85c19a40498092 0x193c45586cb0f5a) (w 0x2aac0c1866f0cea 0x30416f85c3024a 0x261c2058048824b 0xe2a024c495103a)) (q (w 0x2c4a0eac26d034a 0x26820fec05b082e 0x338a10bcafb10be 0x3304455857b19e6) (w 0x348c63586e30d8a 0x92e26084bd04da 0x93e24d858d10b9 0x338c12a82f90c9d)))))) (q (q (q (q (q (w 0x208c1fb8233005e 0x1cc434e86b30362 0x95613682410e7a 0xaac01780671205) (w 0x1b1405888251156 0x6c419786fb0d86 0x962058c26d05c2 0x9b412586e3018a)) (q (w 0x6c626084bd05be 0x2234671860911ad 0xb40f5424b8dc6 0x1cdc0d0895103ae) (w 0x1b1c364871311ee 0x90416f8a650d8a 0xdcc04e402d82fa 0x1f940788294813b))) (q (q (w 0x743c288071012 0x68601187ef0ff2 0x7ae3e380f70e45 0x1fba12bc0f114d9) (w 0x5c3eb8023074a 0xaec05b8bfe84b3 0x11c0ce86b3025a 0x23bc13e80e50e1e)) (q (w 0x17c45ec8a6d09be 0x105416f82590f8e 0x20243f287d706e6 0x1fe43ce8017100e) (w 0x8c0d087ef003a 0x95e5ec82568343 0x3c439142598fca 0x98601187ee84bf)))) (q (q (q (w 0x348c13ac84d0c05 0x1c3c14e8cd503e2 0x19d433b88250d96 0x201c07b8d810cda) (w 0x66213ec7c7003a 0x10442b3813d045a 0xb7c0d881f100fe 0x22c3eb880101ce)) (q (w 0x7c13e8785002e 0x130440388090f8e 0xe3a0d8c01d097a 0x20a433b821b0e1e) (w 0x360416b82e90cfe 0x86e0608c1d01ee 0x1f1a137c17b04dd 0x7c413a421b8436))) (q (q (w 0x1e1213ec3a504eb 0x1e12141c7d7002e 0x7414180e70116 0x86c3e3823d04fa) (w 0x20240d082610362 0x1df400b87ce8363 0x1e0c04587fe8437 0x2d3c324874c84fb)) (q (w 0x1c2c66a80f501d6 0x904532896d0d96 0x202416f826f0182 0x9be141839d038a) (w 0x1fea142cc031001 0xa12145c77f0116 0x20240e28391005a 0x9840d081b104de))))) (q (q (q (q (w 0x6c624487c6805b 0xa44400426f8506 0x2dc3628ce702ea 0xbb4321875b14ca) (w 0x190418d88090936 0x68413783290c26 0x3592137c261005a 0x201c0e286010112)) (q (w 0x2262f88391003a 0x159465588c902dd 0x48403b89db0436 0x2242f883910d02) (w 0x172430383ce82df 0x22cc415861b150a 0x15ac14586c30d8a 0x299456c80bd018a))) (q (q (w 0x71432182b10eb6 0x2f624d82ed003a 0x2ae41e585cd045d 0x137437783eb083a) (w 0xcc44d084c30afa 0x262436287050e3e 0x13f40e2817d060a 0x2f44018c030ffa)) (q (w 0xe4400e808902de 0x126c17682610342 0x802016c26f005a 0xb43ce40898e16) (w 0x18fc43f402d8ff2 0x3164ec87ba817b 0x2f601180bd0f95 0x6c40b7c3270059)))) (q (q (q (w 0xb40ca802d017a 0x5c3c040bd8506 0x98c3dd41a18fa6 0x6c606082df0046) (w 0x1ee2117c9ef0f81 0x6c411781eb13de 0x2f406082df003a 0xcc431086d68363)) (q (w 0x7ae16f86c30d52 0x200427e81730249 0x3d407582a5056a 0x1c8c07281eb0e46) (w 0x30416f868d047a 0xc9c3f282610be2 0x7412f8802824b 0x49401187eb0fc2))) (q (q (w 0x49605e802d0362 0x2620b9c3a50f8d 0x1b1c20c827b0472 0x20ac45586c31166) (w 0x195c36487370d8a 0x1fbc0b980bc8133 0x1e412141738046 0x2974420407982da)) (q (w 0x22cc0c086fd199a 0x1ccc39887131056 0x1dbc12283f3081e 0x200427e856500f2) (w 0x1e61b982b50f0a 0x8c3f782df047a 0x26c15a87dc8303 0x2620c0c2df0302))))))) (q (q (q (q (q (q (w 0x184322409985be 0x1dbc0b682431032 0xdcc3c282dd0132 0xa9401187ef047a) (w 0x1f9419381810eb6 0x49405e802d02e6 0x2661d287c280c3 0xc6a030c0611011)) (q (w 0x3dc05541258c7e 0x11c33a86c50236 0x1f41db87570caa 0xe1c1b0841f091e) (w 0xc8203ec1170e3a 0x3dc189854300be 0xcc410f87c704da 0x60c36286b70e3e))) (q (q (w 0xa2416a8659026e 0x1f440084fd0aca 0xbb41c880c1100e 0x2004069878480bf) (w 0x74130805f0136 0x7c4176802d0722 0xb605e816f00c2 0x8c01680990fd5)) (q (w 0xb603081c5017a 0x5cc030875b0509 0xb6016816f017a 0x202202fc6cf06ad) (w 0xa0a016c79d005a 0x8f43f787f904b2 0x1941e140618046 0x9d4030406594f6)))) (q (q (q (w 0xd4405b81ae80fb 0x308c55881550326 0xc0c25a863507aa 0x184405802d003a) (w 0x18640487d700fa 0x8c3f782570479 0x8f203ec7f90fca 0x179422b4099852a)) (q (w 0x32055c3610a3a 0x23408584bd0772 0x3dc68b80ab1002 0x7c41c8801f0f8e) (w 0x12d44718027038a 0x3601187ef0ff2 0xedc22b85e507b1 0x100c6c4408d86c2))) (q (q (w 0x2d405b85e10916 0x3440540ab86c2 0xb4030823d00fa 0x110c0078646801b) (w 0x23a4407868b18fa 0x1c0c3838823074e 0xdcc47784df0056 0x51c261800f882a)) (q (w 0xea45dd402b852a 0xac3f281f10f0a 0x1fe401687ef047a 0x360308023001a) (w 0x3a015c6410635 0x1f8c1b98295106e 0x1fe400684c30056 0xca401187ef047a))))) (q (q (q (q (w 0xdcc143400d80c2 0xd5c1e2806480fb 0x194410a86d506a2 0xa6402b80510ede) (w 0x904400817d0d22 0x25b2032c02700fa 0x19205ec2cf016e 0x1f941ea88e30326)) (q (w 0x3c411e807d096a 0x3401187ef005a 0x70401a406580c2 0x1c4438988230e66) (w 0x1441de8651042a 0x13f40be86910532 0x2dbc01381930ffe 0x1f43f1824111c6))) (q (q (w 0x9e00e88051a2e 0x1c6201ac5530155 0xa6402583bd0b5e 0x1ffc27e817d0d22) (w 0x9c24784b3006a 0x1f43f18241005a 0x8c3f7801d100a 0xd65b78192804f)) (q (w 0x1fbc03280f1004d 0x1fe4030800d0046 0x2eec2438128804f 0x1e140bb81330f8e) (w 0x754025c4b50282 0x2eea028c39106e6 0x7407340658252 0x1f1a03ec4b5006a)))) (q (q (q (w 0x5043c2817700ca 0xb43f283d500fa 0x1840068027047a 0x193c669832c80cb) (w 0x55c02a8591018e 0x40404e80fb030a 0x10541b98241034a 0xe44028804b00ab)) (q (w 0xb40a0823d00ca 0x9c3fc800d0fde 0x7f2025c0610046 0x1f141e9876d0986) (w 0x20140a0809900aa 0x4a2028c783003a 0x15606a845916de 0x75c185805f19b1))) (q (q (w 0x1b3434b8713172e 0x130c26e870f0e0a 0x159c2b48055091e 0xf4c3b6841b0f3e) (w 0x201412080230fde 0x17e0be87e3003a 0xe646548cf301b9 0x17c3e2826d030a)) (q (w 0x1443f1827d02fa 0x1fe402588050f06 0xb400e800d004e 0x202403080230fde) (w 0x4a424381c8801b 0x35400e888300aa 0x36193800c804f 0x29b2025c4c304c1)))))) (q (q (q (q (q (w 0xc6018800f801e 0x1f94130823d0096 0x96c1bf80848097 0x204035808d0766) (w 0x1460f8801d06c2 0xf424b84910025 0x3dc0ee85650ede 0xe443e3801f1002)) (q (w 0xca01ec1c503e2 0x2b5a019c96b06ca 0xcc30384410dd6 0x1f3c13684fd0aca) (w 0x144261803d0f6e 0x184c011804b038a 0x984016800d047a 0x12fc07640338ff2))) (q (q (w 0x1f645b2801d0fd2 0xcc00682e10046 0xf424a80ec807b 0x743f487d916ca) (w 0x8c019800d05c2 0x35142948d82807b 0xf2025c2e113de 0x3c4087405f8986)) (q (w 0x11dc01e801d0fbe 0xcc170805f092a 0x363c3c74061801a 0x1bec38780c30176) (w 0x196170801113de 0x1c0c33b88230315 0x1f617084770e1e 0xd74365832b0669)))) (q (q (q (w 0x102412e812b0176 0x184018807d09be 0xf423b805f092a 0xcc00682e1022e) (w 0x29fc68e8b50807b 0x1d646668c130306 0xa2416a871b0e4a 0x1f9c00884fd0aca)) (q (w 0x7401187e90f76 0x8dc3e0401185c2 0x13541f88ab680bf 0x13f414480ad0306) (w 0xeec367804b0f7e 0xb8423b8c6b0dc6 0x48a025c4c1097a 0x60c2f34061827e))) (q (q (w 0x1efc14481670026 0x17c025849500ca 0x714028801108ee 0x74011803d0722) (w 0xcc1708613005a 0x22040264011801a 0x443fc40139aa2 0x261c6c18d788023)) (q (w 0x3dc04980f303be 0x94c350403384da 0x30c05d8649029e 0x27bc079820500a6) (w 0xf6170826d01ee 0x12e01184c30fd5 0x182008c0111011 0x34d424b84a504ca))))) (q (q (q (q (w 0x1365b182e106f6 0x6ac2c9803f0d51 0x2234324872b19e6 0x13f41368c6b0d3e) (w 0x1d6434e8728807f 0x15bc09d8c1319e6 0x2d202fc26d092e 0xd424784b3014a)) (q (w 0x98447287e480c3 0x1c1410040658022 0xa143e3407d8cde 0x22633a80888103) (w 0x69c35e830f0101 0x19411e807d0112 0x196006801104c2 0x1fe203ec2e1030d))) (q (q (w 0x207c401406580ca 0x200c40f87e08103 0x22601187eb003a 0x136c05a835b0e09) (w 0x184c01a848f0966 0x4e467f83ba811b 0x56433787050e3e 0x1ff40be8383092e)) (q (w 0xb840258495011a 0x1fd404483910d02 0x4403288030fd6 0x34016801d0046) (w 0x1fbc26187f88023 0x3e4007404b8046 0x5ac0fc87fa801f 0x33c59d86610e0a)))) (q (q (q (w 0x3c1708141003a 0xa0c3f28141082a 0x1fe400687ef005a 0x3e02580230022) (w 0x1f1a032c0110505 0x3c0e2806501f2 0x44006802d0282 0x31ac4748358801f)) (q (w 0x105453284770d8e 0x2263ad82e106e6 0x1d82046c0110f09 0x13dc3db83d303fa) (w 0x23400b87c90986 0x1fe43f7802d0242 0x23600780230022 0x2c467083130ad9))) (q (q (w 0x1da41e987c104aa 0xf94261821702b6 0x74420a82810786 0x1dfc06787df0ff6) (w 0x1d6c1708141003a 0x8c0e587ee8127 0xc7204cc00d05c2 0x1fbc04982e10112)) (q (w 0x1fe4007808d001a 0x22601680110046 0x19e0d180671245 0x11040ae841111fd) (w 0x240c0bd80670b96 0x6940c28233005e 0x1d8c1e987b904da 0xf0c1f284c30152)))))))) (q (q (q (q (q (q (q (w 0x50404487dd0502 0x7443ad824105c2 0x1fbc049809901aa 0x8c3fc808d001a) (w 0xbe016800f0022 0x9e247802708b1 0x1943ad810d0515 0x74017800f001a)) (q (w 0x4243b940678022 0x184c030877c8113 0x217c26e40618eb6 0x1d9c247841b1342) (w 0x18404583d300aa 0x1d6c02580670112 0xbc1c8806505c2 0x1fe4006802d001e))) (q (q (w 0x7644c3400f8022 0x4a4096800501ca 0x123c37084590036 0x130c07c847f0f86) (w 0x340d082e10282 0x27ec016878101aa 0x1fbc007801d1006 0x1601180110ff2)) (q (w 0x1f0c261802708fd 0x200c4fd800506a6 0x68417087ef003a 0x35401187f9001a) (w 0xb4008800f0f02 0x1dac03d8d3a800b 0xac0ac86c51342 0x354002808b0ffa)))) (q (q (q (w 0x6843c0832905c2 0x184c0168011001e 0x7b43014005801a 0x299c5b487ae801f) (w 0x18fc27c85ff0bb6 0x18fc00784af02d2 0x3e01680050fae 0x3c008c2310019)) (q (w 0x1f1c15a88008037 0x10cc05b8616804f 0x141c1a8835f08ba 0x3c43b8402b8806) (w 0x13cc3b7841900b2 0x206c1a486f4805f 0xbc25d80f11146 0x159427e83730056))) (q (q (w 0xb84130823d004e 0x6c01684af001e 0x6e3f2800d000a 0x1ddc11b80790ee5) (w 0x6c3f781630efe 0x74011800f05c2 0x3e002800d005a 0x98400dc3df0479)) (q (w 0x3143e54027801e 0x1f444ec87c08057 0x3c440e402f803a 0x1f5c31f88b70976) (w 0x186017805d06e6 0x1843e489d90f71 0x1401680230056 0x1f92013c027001e))))) (q (q (q (q (w 0x34013826100fa 0x27643b9400f801e 0x58c3c24027802e 0x3e0168005001e) (w 0x3c09280110fad 0x3c0e287c7000a 0x13e418687688023 0x18fc2b2817d0b9e)) (q (w 0x743e887fb02d2 0x2002015c4af006a 0xd4006802b116a 0x14257800f0022) (w 0xbac00282db005a 0x3c0068011006a 0x460168005095e 0xae0b181250ee9))) (q (q (w 0x9c3db80550ee9 0xac01a821b116a 0x14257800d0242 0x9e008800f005a) (w 0xb401180511001 0xe44002809b0c26 0x3c006802705c2 0xd4400402b8022)) (q (w 0x9c170809b0056 0x3400783910022 0x20240168005095e 0x1dc4278881c800b) (w 0x3e0378062801b 0x463eb820d0009 0x8c3fc8bd91035 0x98407b823d06e6)))) (q (q (q (w 0x2c242ef8ba8804f 0x33cc15386a88057 0x2314671802b1002 0x193c3978ce90b26) (w 0x81407981df1b06 0x7c3fc879d096a 0x140db85a51016 0x3dc391837304da)) (q (w 0x2ec061801104c2 0xd8a013c23d004e 0x12d4452862b016e 0x175c2ed87870f3a) (w 0x1440587e50b6a 0x4413080f704da 0x2d8c0194027804e 0x201c3fc8373007a))) (q (q (w 0x74130802b81ee 0xf9401f402d8022 0x123c042805f11b6 0x176c18b8459009a) (w 0x2dc06180bb1002 0x31840298b630f3a 0x122409580190b6a 0x169440387f90fca)) (q (w 0x3dc00e8011000a 0x1f1c013802d04c2 0x125c35583a0804f 0x4ac07580f5029e) (w 0x2bc1dd402d85c2 0x2db2019cd830232 0x1b4c16780b7169a 0x176c584862b1446)))))) (q (q (q (q (q (w 0x9842fd84ad0bae 0x9c4058005036e 0x116201ac26101ee 0x20e405b80c1135e) (w 0x6dc13085fb0bb6 0xd400882e1000a 0x6dc51787c7004e 0x12420e4027800a)) (q (w 0x1a7c01f86f1130e 0xf0c02683e500be 0xc5c43c81d11002 0x2dc06180bb0032) (w 0x1f940298b950f3a 0xac3c3812b16c6 0x201c170826d01ee 0x744a587c70ff2))) (q (q (w 0x9c31d80110b4a 0x12a015c261000a 0xd600280270c76 0xb8401a814911b5) (w 0x7143f28373089e 0x1fe42d2894b0056 0x7440380110c76 0xd61308005004e)) (q (w 0x1a242b7857302fd 0xe84327890f0e0a 0x53c0618497081a 0x1dba016c2e1005a) (w 0x114c0a68047052e 0xdcc23f8497003e 0x11fc24b803305c2 0xd407580f5005a)))) (q (q (q (w 0x7143f28373089e 0x252c3fc880705c2 0x44013863b0056 0x142d2801d036e) (w 0x21c43ed401184c2 0x9e40586310422 0x44130881f0479 0x98458d823c8057)) (q (w 0x19845e8402d8022 0x14016801d0fbe 0x1f9400c88008067 0xd415487c6806b) (w 0x44002802d04c2 0x12d4027402d8066 0x1fc406680c10f26 0xb42f88211093a))) (q (q (w 0xce00286310022 0x16d201ec63b1679 0xbc3f9403f8c76 0x2764041402f803a) (w 0x3c410e40498fae 0x142d280331016 0x1f5c130801100ba 0x14015802f0092)) (q (w 0x1f5a017c02d054a 0x142d2802f07b6 0x200401e87f8805f 0x1401685f10056) (w 0x12bc078800c8067 0x2ba43fc879d0c76 0x17401780050066 0x8f41b980110056))))) (q (q (q (q (w 0x1bd4097400d84c2 0x202c17081590cde 0x443f2803517d6 0xb42f8800d047a) (w 0x460178261000a 0x343fc803f0fc9 0x44002802d0be2 0xa346bd8902801b)) (q (w 0x34141401184da 0x220c41b87c68057 0x140db823d06e6 0x8c3f7802b17b2) (w 0x20042a68270805b 0x202c44987c703fe 0x1fbc00285a51296 0x7c00e88070046))) (q (q (w 0x1d1c2cc8ce2805f 0x1d3c14783170466 0xce0d282e10936 0x125c65e84d51819) (w 0x1aa4357828f0dba 0x3ec08080330022 0xdcc13681ff067a 0x343f7801d100e)) (q (w 0xb401782e10046 0x1c1423040118056 0x153440081590d8a 0xbc17080111862) (w 0x1fbc002802d0056 0x343c240118046 0x1142dd806c805b 0x7c3f2807f027a)))) (q (q (q (w 0x74152802d0c06 0x30c40088005036e 0x1e0a016c005036e 0x14006877717a6) (w 0x140088034801b 0x3243628ca2805f 0xae445583130f3a 0xcfc42b82191776)) (q (w 0x1f945f585d70bb6 0x8f40028631005e 0x44016800d0056 0x1419c800d9016) (w 0x1f8c03a87c4805f 0x44002800d005e 0x1c6c34a81d2801b 0x199c0b28159136e))) (q (q (w 0x8f40d2803502fa 0xae002802b05c2 0x30c2017c0230fde 0xbc3f280338ab2) (w 0xb40088005001a 0x1fe41268004801b 0x1fbc27b823c8023 0x1431d81350046)) (q (w 0xb600687f90022 0x4401580270009 0xb4011800d0fde 0x224c51987b88023) (w 0x1fe431d802d0022 0x792002c005001a 0x360ce876f0452 0x1b7a008c4971415))))))) (q (q (q (q (q (q (w 0xafa011c0050c62 0xa8a013c0050116 0x1b7c00f860f0586 0x202c002808b0cfa) (w 0xb600382c68057 0x2452017c0e1020d 0x1c2c361811f028a 0x2b9435e88250cea)) (q (w 0x1e1201ac0ef0632 0x142a3403d8056 0x12663c87e4807f 0x17bc02487cd1011) (w 0xf403481f3088e 0x2fa024c2731016 0x340424586750932 0x11c021404b81ee))) (q (q (w 0x1363d28771033a 0x1da027c1ed13b9 0x7b40c7836117e2 0x89c0f04051800a) (w 0xf0413f83d709de 0x7b40c785f104ee 0x2c6c4034055800a 0x153402787e5145e)) (q (w 0x13e00e80190c62 0x1dba028c0510fc9 0x29ec2178a070eba 0x141b085530322) (w 0x13c07b81a50fca 0x154c618405180a2 0x144403405f8fca 0x132028c01d00be)))) (q (q (q (w 0x63c0f68809082a 0xdcc02780f713f2 0x1543e3404d800a 0x144015804d103e) (w 0x1243f7880b007a 0x201c40582110ff2 0x9ac150402b803a 0x1260028112807b)) (q (w 0x822017c005005d 0x20f446a404d800a 0x1c9c37c82b6809f 0x48c005811f0d42) (w 0x20f4027866d05ca 0x1461b980f700a6 0x15646881bb01c5 0x1a64156803d0081))) (q (q (w 0x6943368673104a 0x1740778123000a 0x265c46387a2807b 0x1061658cd514be) (w 0x79410180390011 0x13410781e9027a 0xbca01cc005031e 0x184c469405f8632)) (q (w 0xa0c19485ef0056 0x17c3c040618612 0x2408187730efe 0x15407180e5174a) (w 0xa0c18480610762 0xbc2f78c7904e6 0x209a017c01d0fde 0x1f1c403805d034a))))) (q (q (q (q (w 0x9cc63c801d0fca 0x290c07782f280ab 0x16e401d405f8fc2 0x37c1b382251796) (w 0x17642508bf10a36 0x7b40b585950c06 0x740158613031e 0x184c0f34061800a)) (q (w 0x1fba031c0050056 0x1f5a02ac02f00aa 0x19602a85ef01d2 0x15340328af70f95) (w 0xbc40c4406580aa 0x180430185950682 0x80c0048067800a 0x9cc0f6804d0f96))) (q (q (w 0x1862034c005031e 0x54c0a8822d013e 0x14f44b382f505fa 0x37c04280ef007a) (w 0xf600281a500ba 0x120c55080b70a91 0x123c01e833b0166 0x111c30984d30336)) (q (w 0xf60158c790fca 0x1b6002844d0ff1 0x201a037c9cf0fad 0x7403787f9007a) (w 0x1540348065005e 0x1edc3e68104807b 0x31e401e87b90f86 0x19401784470bde)))) (q (q (q (w 0xbe3f7805500d2 0x64201ec32900c1 0x141b0855306ea 0x1e1400f857480ab) (w 0x2152032c0050a9a 0x18c3f280ff06e6 0x201c017803d00ca 0x641f64065803a)) (q (w 0xbc032803d003a 0x2dc247848a80d3 0xf642f28b7d08ae 0xd842a981910806) (w 0x1be002802b0c26 0x135400880db0331 0xcec1b6826680eb 0x115c4f880df0012))) (q (q (w 0xf642f28b7d0a56 0x154c0c880550296 0x14015861306c2 0x1944fc806900be) (w 0x1d202fc03d005e 0x259c4958615033e 0x18bc20a897f03be 0x3dc03787df00ba)) (q (w 0xf4120802f00ca 0x1a400e805f1006 0x17446c406f8056 0x1bc3f980550fbe) (w 0xf4120802f00ca 0x1a400e805f1006 0x156141803d8f8e 0x1a9a01cc03900c1)))))) (q (q (q (q (q (w 0xcdc4fc87d10cc2 0x169400c854d0072 0xbc02a803d003a 0x2403380608033) (w 0x7b4101818f009a 0x18c1f64039800a 0x640178055003a 0x18c3f240198072)) (q (w 0x6600c87c6805f 0xb415a403997fa 0x9dc0e185f10fde 0x184c424402d800a) (w 0x6401c84d30056 0x1bcc192403d8652 0xb6016801880ab 0x17c42a280df00a9))) (q (q (w 0x23940404055800a 0xb401e802f0506 0x6415a801d0072 0x3c407e879c805f) (w 0x1f943c2805d00aa 0xb440482410652 0xac013803900c6 0x9e3eb8019056a)) (q (w 0xbc01389d90ff1 0xaf461b40198032 0x22013c05b047e 0x140c0af8b3101ae) (w 0x1414d402b800a 0xbe002829e805b 0xa8a01cc00505f5 0x1406f403d800a)))) (q (q (q (w 0x16e00280d080ab 0x9da02fc00501c1 0x1413c4061800a 0x19600282f680c7) (w 0x12da034c005039d 0x14266406f800a 0x1ee00280a080f3 0x139a03ec00509a1)) (q (w 0x14277407f800a 0x20e00284fe8103 0x1412044c0050695 0x14291408b800a) (w 0x24e002852a811b 0x242000c0050001 0x142964091800a 0x26e00285308133))) (q (q (w 0x151204ec0050a81 0x142ba409f800a 0x29600285948143 0x16aa054c0050a75) (w 0x146c540ab800a 0x2be002844c815b 0xd3a058c00503e9 0x1406c40b5800a)) (q (w 0x2fe002860e8177 0x18e2060c0050c3d 0x1433e40c3800a 0x560028014818b) (w 0x1282063c0050d59 0x140c640c9800a 0x32e00280ca819b 0x3242067c0050311))))) (q (q (q (q (w 0x140d940d1800a 0x16002802481a7 0x26a012c65f0565 0x17c00440d58622) (w 0x334017405b80b6 0x12141d0405f80be 0x6e402d40cd95c6 0xcec05940d78576)) (q (w 0xcec37f40b38be6 0x14163409d813a 0x20a002c5ef00c2 0x274059408381ca) (w 0x160038004813b 0x2141f084210041 0x30c03f8abd0456 0x6402f80550132))) (q (q (w 0x6dc03b85db0bba 0x2fc03f8196800f 0x6463784590bd2 0x1fe05586008043) (w 0x176c1058093032d 0x31430080a100fe 0x16a03fc5590032 0xb4c68040858136)) (q (w 0x13c4b5866d0352 0x3dc1b9883d0f4a 0x1a404585fe809f 0x18406b80a880d3) (w 0x2e0436181448117 0xc64261846d1236 0x29c00580008133 0x26448d8b810cda)))) (q (q (q (w 0xff2000c0f70986 0xde412740998632 0x34452640a78982 0x50c20987050916) (w 0x223400886850ade 0xc5c17280db03de 0x13042058d148023 0x25f41ab860c8153)) (q (w 0x28c11d86cf0d8a 0x71c44686e70ae2 0x25c05483170022 0x15c4487401181ee) (w 0x126c173824b0c9a 0x14340fd8246812f 0x1d4c3668715066a 0x243c30e83c70eb2))) (q (q (w 0x126c17380970ade 0x11dc56c824a812f 0x445628317012e 0x126c0538b6300a6) (w 0x4617380f709fa 0x6a44b5804f00a1 0x872027c3730f4a 0x1461b98059108a)) (q (w 0x246c33680290cd5 0xb12000c4c30002 0x26fa014c0f70856 0x1b3434e86771046) (w 0x16607b870f0e06 0x25b404bc5291a81 0x1a940398d2305c6 0x16426f8d730812))))))))) (q (q (q (q (q (q (w 0xabc01483170626 0x12a014c49901ee 0x13542608d23012e 0x3dc15784990052) (w 0x251411a86b88053 0x10542b28b9315b2 0x88a025c9150e0e 0x1340168009006e)) (q (w 0x7c050400980c2 0x25e3c281b7006f 0x2da427686230c81 0xf42ff81f10162) (w 0xdc09880bf0192 0x1e14194801f015a 0xda04bc0970032 0x25e3c280970196))) (q (q (w 0x10c05281b50101 0x7c403b806b0442 0x33a021c04d003a 0x16c04080650456) (w 0x6dc04380c9014a 0xa402c891480cb 0x2cfc04087ef0426 0x1fe401f879d007a)) (q (w 0x1e7202cc80b0422 0x8443fc803f006a 0x122a01ac0970f8e 0xb2014c0f70052) (w 0x111c447826b12b2 0xa43f7887d006a 0x202420a8059016e 0x1e7402187e500ca)))) (q (q (q (w 0x202c108803f0ff2 0x1f1c04b801d0a02 0x443ce40298032 0x1f9451980070ff2) (w 0x25c3e3801d100e 0x200400f80290c26 0x640db8a310fde 0x1e94028800c800f)) (q (w 0x1fbc07b800706e6 0x7440381b71462 0xa404b87c71002 0x9a2003c019003e) (w 0x190402a8207044a 0x3240528045027a 0x7c403b806b0c06 0x184c026801d0652))) (q (q (w 0x1cc03a400d8052 0x584029804b062e 0x3dc009804f0062 0x1904066888f0fde) (w 0x25c3e3832909a6 0x74403861309fa 0x6440088090aca 0xb9c07780988023)) (q (w 0x20042b280af0f3a 0x2f401640138032 0x6fc0fb8063005e 0x3c0f1822d0492) (w 0x1443d2876f033a 0x4c3f780f706e6 0x343f280110ff2 0x13401480071012))))) (q (q (q (q (w 0x1f1c4038801003e 0x1e00c8097003a 0x363fc8a331011 0x17c03c80090109) (w 0x17c4030801f0116 0x6b400a4007800e 0x5d401e40099056 0x1c4c0fc8b5f059e)) (q (w 0x1c3eb40118aca 0x324033805a8027 0x4c0f8801f00ee 0x7940da805a802b) (w 0x9440f480c90076 0xa6009801d036e 0xb642680691015 0xc600c8013000e))) (q (q (w 0x1c0c00488b31a39 0xc424d8b250e0a 0x13f43e380291012 0x1e7400e88071002) (w 0x64009801f0092 0x17c4069806e8013 0x1f94009801f0012 0x1f92004c0150ff2)) (q (w 0x560098009024a 0x2022003c0070505 0x4c4ec801f0052 0x4743b740298012) (w 0x6d40f18047001e 0x2dc02d807b03b6 0x1f1c06480a501ee 0xdcc4ec85ff009a)))) (q (q (q (w 0x273c40387ef003e 0x1c00980090c7e 0x1e00e80150052 0x1e143f2807f1011) (w 0x43eb4009800e 0x1c004809107b6 0x20243f280330032 0x252000c7e5001a)) (q (w 0x27408a400980ae 0xc5f9876f0056 0x1f405880b5004e 0x2fc026880b034a) (w 0x2b400e8023100e 0x1fe400f83910f0a 0xe00c80070f8e 0xc006c01b0121))) (q (q (w 0x1c3e387f90722 0x343c240038032 0x1f1c00187d7002e 0x1c00c87f90722) (w 0x16c06a8aaa8007 0x1bc03c82cf016e 0x1c060878500ba 0x16c191809a801b)) (q (w 0x1f5c037802f00f6 0x7c0018061001a 0x1400340038002 0x1c4fc8090800b) (w 0xc404400d8032 0x2b431d80c68007 0x1e12007c003003e 0x2702009c01f0182)))))) (q (q (q (q (q (w 0x139435e889d0cea 0x45c088896f01de 0x1f1c00e8807034a 0x1fbc0938007088e) (w 0x18ec21483ed011a 0x1741c887c7003a 0x436d8019000e 0x2e6a00ac00f0006)) (q (w 0xc00087c70852 0xa000c007001e 0x20240008015032a 0x31c31188d28003) (w 0x2b4010803d0192 0x7c00085a50f0a 0x201c0d28025000e 0xca43f287c7003a))) (q (q (w 0x4c001c0070002 0x443628ba2801f 0x1a3c00e880b100e 0x200400987c7015a) (w 0x6400082410b4a 0x25b2007c00f000e 0xb3c05b80810106 0x224c03780790c82)) (q (w 0x169400f80030be2 0x3c00082410652 0x92001c327000e 0x1c3e38807034a) (w 0x3e000800f003a 0x7c0bc809f0f39 0x3c00e88071002 0x6400380010006)))) (q (q (q (w 0x72401b87848007 0xe4400085a5003a 0x3e00380190006 0x1fe43e3800d100d) (w 0x36001800f003a 0x239400340118026 0x4400287ef0ff2 0x160018001001a)) (q (w 0x3643e8d771015 0x201c03681790f39 0x3426988010fde 0x1c2d2801d0392) (w 0xc1c880010032 0xfb46184005800a 0x64003801d0392 0xe440078005001b))) (q (q (w 0xe00085a50006 0x1cdc52c81cd102d 0x1c143848651149a 0x2c08f80410172) (w 0x58424d8123132e 0xa0a002c0070aca 0xc3eb400b8006 0x2c04887f8801f)) (q (w 0x21f44e18019000e 0x2094218400b801e 0x14337866d1056 0xb2002c5650936) (w 0x6400180010b4a 0x1f1c0d280f7000a 0xa0c3fc88010002 0x2c00e88070006))))) (q (q (q (w 0x3c00f80490f3a 0x2ea002c019000e 0xe403d805b037a 0x142f8806f00f2) (w 0x1dba002c00f003e 0x744038a070012 0x32405b89d90f8e 0x3c31f801f0bfe)) (q (w 0xa0c00085a50016 0x1e0038003000a 0x5c4038808f0111 0x294049807b000e) (w 0x18fc00685ff0bb6 0xa0c0028049009a 0x42d2800f003e 0xb0006))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h63 h64 h79 h92 h106 h108 h122 h127 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3980 u63 63) u79 79) u127 127)
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2743081 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z4147 u63 63) u127 127),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u21 Z1083 21),Z2009,(R u124 (R (R (R Z3102 u92 92) u108 108) u122 122) 124)⟩,⟨Z188,Z1288,Z2299,Z3460⟩,⟨Z532,Z1541,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3756⟩,⟨Z901,Z1799,Z2794,Z3936⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1156 85),Z2043,Z3198⟩,⟨Z404,(R Z1339 u122 122),(R u106 Z2356 106),Z3521⟩,⟨(R (R Z589 u28 28) u44 44),Z1580,(R Z2593 u122 122),Z3789⟩,⟨Z943,Z1847,(R (R Z2856 u117 117) u127 127),Z4018⟩⟩,⟨⟨(R u65 Z128 65),Z1200,(R u57 Z2076 57),(R Z3314 u127 127)⟩,⟨Z471,(R u21 Z1449 21),Z2387,Z3613⟩,⟨Z671,Z1647,(R u124 Z2675 124),Z3837⟩,⟨Z982,(R u101 Z1895 101),Z2908,Z4058⟩⟩,⟨⟨Z172,Z1225,Z2188,Z3351⟩,⟨(R u106 Z505 106),Z1513,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3660⟩,⟨Z815,(R u106 Z1752 106),Z2696,Z3903⟩,⟨Z1031,(R u101 Z1939 101),(R u121 Z2940 121),Z4110⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z4164 u63 63) u127 127),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1106 85),Z2019,(R u57 Z3112 57)⟩,⟨(R Z270 u5 5),(R Z1309 u28 28),(R u101 Z2313 101),Z3495⟩,⟨Z547,Z1545,(R (R Z2563 u52 52) u58 58),Z3761⟩,⟨Z920,Z1811,(R Z2803 u117 117),Z3944⟩⟩,⟨⟨(R u1 Z89 1),(R u85 Z1169 85),Z2047,(R Z3206 u122 122)⟩,⟨(R u65 Z434 65),(R (R Z1363 u28 28) u59 59),Z2365,Z3563⟩,⟨Z596,Z1606,(R (R Z2616 u52 52) u59 59),Z3817⟩,⟨Z954,Z1856,(R (R Z2880 u52 52) u64 64),Z4030⟩⟩,⟨⟨Z146,Z1206,(R u121 (R u106 Z2096 106) 121),Z3321⟩,⟨(R Z484 u42 42),(R u85 Z1481 85),Z2409,Z3617⟩,⟨(R Z697 u16 16),(R Z1654 u92 92),(R u124 Z2681 124),Z3861⟩,⟨Z989,(R u37 Z1907 37),(R u57 Z2923 57),Z4067⟩⟩,⟨⟨Z176,Z1232,(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨Z515,Z1517,Z2471,Z3666⟩,⟨Z819,(R u106 Z1758 106),Z2766,Z3911⟩,⟨(R Z1039 u92 92),(R u37 Z1960 37),(R u121 Z2944 121),Z4126⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1111 85),Z2025,(R (R Z3155 u117 117) u127 127)⟩,⟨(R Z323 u5 5),(R Z1313 u58 58),Z2332,Z3506⟩,⟨(R Z559 u79 79),Z1553,Z2571,Z3775⟩,⟨Z929,Z1818,Z2813,Z3951⟩⟩,⟨⟨(R u1 Z102 1),Z1189,Z2051,(R u124 Z3301 124)⟩,⟨(R u65 Z446 65),(R Z1367 u59 59),(R u106 Z2372 106),Z3569⟩,⟨(R (R Z617 u92 92) u108 108),(R (R (R Z1629 u16 16) u28 28) u64 64),Z2623,Z3826⟩,⟨(R Z962 u17 17),Z1867,(R (R Z2885 u52 52) u64 64),Z4041⟩⟩,⟨⟨Z155,Z1216,(R u106 Z2148 106),Z3327⟩,⟨(R u106 Z495 106),Z1501,(R (R Z2433 u79 79) u127 127),Z3635⟩,⟨Z713,Z1712,Z2686,Z3875⟩,⟨(R Z1012 u52 52),(R u37 Z1913 37),(R u57 Z2927 57),Z4072⟩⟩,⟨⟨Z180,(R u57 Z1245 57),(R Z2219 u108 108),Z3434⟩,⟨(R u15 Z519 15),Z1527,(R Z2482 u108 108),Z3690⟩,⟨Z823,Z1771,Z2771,Z3922⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u124 (R u121 Z3029 121) 124),Z4133⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1133 21),Z2030,(R (R Z3180 u58 58) u64 64)⟩,⟨Z400,Z1331,Z2344,Z3512⟩,⟨Z567,(R u15 Z1559 15),(R Z2588 u122 122),Z3782⟩,⟨(R Z933 u81 81),(R (R Z1842 u44 44) u52 52),Z2839,Z3957⟩⟩,⟨⟨(R u65 Z117 65),Z1195,Z2056,Z3305⟩,⟨Z460,(R Z1390 u92 92),Z2379,Z3575⟩,⟨(R (R Z665 u69 69) u79 79),Z1635,Z2643,Z3830⟩,⟨Z970,(R u37 Z1875 37),Z2900,Z4053⟩⟩,⟨⟨Z159,Z1220,(R (R (R u106 Z2166 106) u108 108) u122 122),Z3335⟩,⟨(R u106 Z500 106),Z1507,(R (R Z2457 u16 16) u44 44),Z3653⟩,⟨Z723,(R (R Z1737 u33 33) u42 42),(R u124 Z2690 124),Z3879⟩,⟨Z1018,(R u101 Z1934 101),(R u121 Z2936 121),Z4104⟩⟩,⟨⟨Z184,(R u121 Z1268 121),(R u37 Z2281 37),Z3451⟩,⟨(R u15 Z524 15),Z1536,(R Z2487 u108 108),Z3722⟩,⟨Z896,Z1782,Z2790,Z3930⟩,⟨Z1076,(R u101 Z1995 101),(R u124 Z3083 124),(R (R Z4140 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4150,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1086 21),Z2011,(R u124 (R (R (R Z3104 u92 92) u108 108) u122 122) 124)⟩,⟨Z190,Z1294,(R u101 Z2304 101),Z3465⟩,⟨Z541,Z1542,Z2541,Z3758⟩,⟨Z903,Z1800,Z2796,Z3938⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1157 85),Z2044,Z3200⟩,⟨Z405,(R (R Z1340 u92 92) u122 122),Z2358,Z3524⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),Z1584,Z2594,Z3791⟩,⟨Z944,Z1850,(R (R Z2858 u117 117) u127 127),Z4019⟩⟩,⟨⟨(R u65 Z129 65),Z1201,(R u57 Z2080 57),Z3317⟩,⟨Z473,(R u21 Z1452 21),(R u15 Z2389 15),Z3614⟩,⟨Z678,Z1648,Z2677,Z3840⟩,⟨(R Z983 u81 81),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2909,Z4061⟩⟩,⟨⟨Z173,Z1226,(R (R Z2191 u44 44) u59 59),Z3353⟩,⟨Z506,Z1514,Z2464,Z3661⟩,⟨Z816,(R u106 Z1753 106),Z2753,Z3906⟩,⟨(R Z1036 u92 92),Z1957,(R u121 Z2941 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4167 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1107 85),Z2020,(R u57 Z3124 57)⟩,⟨Z284,(R (R Z1310 u28 28) u58 58),(R u101 Z2316 101),Z3500⟩,⟨Z548,Z1546,(R (R Z2565 u52 52) u58 58),Z3762⟩,⟨Z922,(R Z1813 u97 97),(R Z2804 u117 117),Z3945⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1170 85),Z2048,(R Z3207 u122 122)⟩,⟨(R u65 Z437 65),(R (R Z1364 u28 28) u59 59),(R u106 Z2366 106),Z3564⟩,⟨(R (R Z614 u92 92) u108 108),Z1608,(R (R Z2618 u52 52) u59 59),Z3820⟩,⟨Z956,Z1860,(R (R Z2881 u52 52) u64 64),(R (R Z4033 u63 63) u127 127)⟩⟩,⟨⟨Z149,Z1213,(R u121 (R u106 Z2100 106) 121),Z3322⟩,⟨Z488,(R u85 Z1482 85),Z2413,Z3618⟩,⟨Z698,(R Z1655 u92 92),(R u124 Z2682 124),Z3866⟩,⟨Z990,(R u37 Z1908 37),(R u57 Z2924 57),Z4069⟩⟩,⟨⟨Z177,Z1235,Z2213,Z3417⟩,⟨Z516,Z1518,Z2475,Z3668⟩,⟨Z820,(R Z1761 u97 97),Z2767,Z3914⟩,⟨(R Z1040 u92 92),(R u37 Z1961 37),(R (R u121 Z2945 121) u122 122),Z4129⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1129,Z2026,Z3158⟩,⟨Z336,(R (R Z1314 u28 28) u58 58),Z2333,Z3508⟩,⟨(R Z560 u79 79),Z1554,Z2579,Z3776⟩,⟨(R Z930 u81 81),Z1822,(R (R Z2830 u53 53) u63 63),Z3952⟩⟩,⟨⟨(R u1 Z103 1),Z1190,Z2052,(R u124 Z3302 124)⟩,⟨(R u65 Z447 65),Z1384,(R u106 Z2373 106),Z3570⟩,⟨(R u15 Z619 15),(R (R (R Z1631 u16 16) u28 28) u64 64),Z2630,Z3827⟩,⟨Z967,(R Z1868 u108 108),Z2887,Z4046⟩⟩,⟨⟨Z156,Z1217,(R u106 Z2152 106),Z3328⟩,⟨Z496,Z1503,Z2435,Z3639⟩,⟨Z717,Z1724,(R u124 Z2687 124),Z3876⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1915 37),(R u57 Z2928 57),Z4075⟩⟩,⟨⟨Z181,(R u57 Z1248 57),(R Z2220 u108 108),Z3436⟩,⟨Z520,Z1530,(R Z2483 u108 108),Z3716⟩,⟨(R Z827 u79 79),Z1773,Z2773,Z3924⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u121 Z3039 121),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1140 21),Z2031,(R (R Z3181 u58 58) u64 64)⟩,⟨Z401,(R (R Z1336 u92 92) u122 122),Z2345,Z3514⟩,⟨(R (R Z586 u16 16) u28 28),(R u15 Z1561 15),(R Z2589 u122 122),Z3783⟩,⟨(R Z934 u81 81),(R (R Z1843 u44 44) u52 52),Z2842,Z3959⟩⟩,⟨⟨(R u65 Z118 65),Z1196,Z2058,(R u124 Z3307 124)⟩,⟨Z462,(R Z1391 u92 92),Z2382,Z3577⟩,⟨(R (R Z666 u69 69) u79 79),Z1641,Z2644,Z3831⟩,⟨Z971,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2905,Z4055⟩⟩,⟨⟨Z160,Z1221,(R (R (R u106 Z2167 106) u108 108) u122 122),Z3337⟩,⟨(R u106 Z501 106),Z1510,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3654⟩,⟨(R (R u15 Z747 15) u16 16),(R u106 Z1749 106),(R u124 Z2691 124),Z3881⟩,⟨Z1019,(R u101 Z1935 101),(R u121 Z2937 121),Z4105⟩⟩,⟨⟨Z185,(R u121 Z1271 121),(R u37 Z2284 37),Z3452⟩,⟨Z528,Z1537,Z2488,Z3724⟩,⟨Z897,Z1785,Z2791,Z3931⟩,⟨(R u21 Z1077 21),(R u101 Z1996 101),(R u124 (R (R Z3099 u108 108) u122 122) 124),Z4141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4152,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1103 85),Z2016,Z3105⟩,⟨Z261,Z1296,(R u101 Z2310 101),Z3488⟩,⟨Z542,Z1543,Z2560,Z3759⟩,⟨(R Z904 u17 17),Z1801,Z2797,(R (R Z3939 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R u85 Z1158 85),Z2045,Z3204⟩,⟨(R u1 Z408 1),Z1341,(R u106 Z2361 106),Z3525⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R (R Z1603 u79 79) u127 127),Z2613,Z3792⟩,⟨Z945,Z1851,Z2859,Z4022⟩⟩,⟨⟨(R u65 Z130 65),Z1202,(R u57 Z2083 57),Z3318⟩,⟨Z476,(R u21 Z1461 21),(R u15 Z2391 15),Z3615⟩,⟨Z690,Z1652,(R u124 Z2678 124),Z3841⟩,⟨(R Z985 u81 81),Z1905,Z2910,Z4063⟩⟩,⟨⟨Z174,Z1227,(R (R Z2193 u44 44) u59 59),Z3375⟩,⟨Z512,Z1515,Z2465,Z3663⟩,⟨Z817,Z1754,Z2764,Z3908⟩,⟨(R Z1037 u92 92),Z1958,(R u121 Z2942 121),(R (R Z4113 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1109 85),Z2022,(R u121 Z3137 121)⟩,⟨Z291,(R (R Z1311 u28 28) u58 58),Z2325,Z3501⟩,⟨Z554,Z1547,(R Z2566 u58 58),Z3763⟩,⟨Z923,(R Z1814 u97 97),Z2806,Z3946⟩⟩,⟨⟨(R u1 Z91 1),Z1182,Z2049,(R Z3209 u122 122)⟩,⟨(R u65 Z440 65),(R (R Z1365 u28 28) u59 59),(R u106 Z2367 106),Z3566⟩,⟨(R (R Z615 u92 92) u108 108),(R (R Z1627 u16 16) u28 28),(R (R Z2619 u52 52) u59 59),Z3823⟩,⟨(R Z957 u17 17),(R Z1865 u108 108),(R Z2883 u64 64),Z4034⟩⟩,⟨⟨Z150,Z1214,(R u121 Z2102 121),Z3323⟩,⟨(R u106 Z489 106),Z1496,(R (R Z2431 u79 79) u127 127),Z3619⟩,⟨Z709,(R Z1657 u92 92),(R u124 Z2684 124),Z3868⟩,⟨Z1001,(R u37 Z1910 37),(R u57 Z2925 57),Z4070⟩⟩,⟨⟨Z178,(R u57 Z1239 57),(R Z2217 u108 108),Z3432⟩,⟨(R u15 Z517 15),Z1519,Z2477,Z3670⟩,⟨Z821,Z1765,Z2768,Z3916⟩,⟨(R Z1041 u92 92),(R u37 Z1969 37),(R u124 (R u121 Z3027 121) 124),Z4131⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1130 21),Z2028,Z3178⟩,⟨(R (R Z352 u69 69) u79 79),Z1319,Z2339,Z3509⟩,⟨(R Z564 u79 79),(R u15 Z1556 15),Z2580,Z3778⟩,⟨(R Z931 u81 81),(R (R Z1839 u44 44) u52 52),(R (R Z2832 u53 53) u63 63),Z3953⟩⟩,⟨⟨(R u1 Z104 1),Z1191,Z2054,(R u124 Z3303 124)⟩,⟨Z455,(R Z1388 u92 92),(R u106 Z2374 106),Z3572⟩,⟨(R u15 Z621 15),(R (R (R Z1632 u16 16) u28 28) u64 64),Z2641,Z3828⟩,⟨Z968,(R Z1869 u108 108),Z2898,(R (R Z4049 u63 63) u127 127)⟩⟩,⟨⟨Z157,Z1218,(R u106 Z2161 106),Z3331⟩,⟨(R u106 Z498 106),Z1504,Z2437,Z3641⟩,⟨Z719,Z1728,(R u124 Z2688 124),Z3877⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1932 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4077⟩⟩,⟨⟨Z182,(R u57 Z1251 57),(R Z2221 u108 108),Z3437⟩,⟨Z521,Z1532,(R Z2484 u108 108),Z3718⟩,⟨Z883,Z1774,(R Z2777 u53 53),Z3925⟩,⟨(R u85 Z1066 85),(R u101 Z1986 101),(R u121 Z3040 121),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1142 21),Z2034,(R (R Z3184 u58 58) u64 64)⟩,⟨Z402,(R (R Z1337 u92 92) u122 122),Z2349,Z3515⟩,⟨(R (R Z587 u16 16) u44 44),(R u15 Z1565 15),(R Z2591 u122 122),Z3784⟩,⟨Z936,(R (R Z1844 u44 44) u52 52),Z2851,(R (R Z3960 u63 63) u127 127)⟩⟩,⟨⟨(R u65 Z125 65),Z1197,Z2061,(R u124 Z3308 124)⟩,⟨Z465,(R Z1392 u92 92),Z2383,Z3578⟩,⟨(R (R Z668 u69 69) u79 79),Z1642,Z2645,Z3832⟩,⟨Z979,(R u101 Z1889 101),Z2906,Z4056⟩⟩,⟨⟨Z161,Z1222,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3339⟩,⟨(R u106 Z503 106),Z1511,(R (R Z2459 u16 16) u64 64),Z3656⟩,⟨(R (R u15 Z749 15) u16 16),Z1750,Z2692,Z3896⟩,⟨Z1027,(R u101 Z1936 101),(R u121 Z2938 121),Z4106⟩⟩,⟨⟨Z186,(R u121 Z1274 121),(R u37 Z2287 37),Z3456⟩,⟨(R u15 Z529 15),Z1538,(R u57 Z2490 57),Z3733⟩,⟨Z898,Z1796,Z2792,Z3932⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),(R u124 (R (R Z3100 u92 92) u122 122) 124),Z4144⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4153 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1104 85),Z2017,(R u57 Z3111 57)⟩,⟨Z262,Z1305,(R u101 Z2311 101),Z3491⟩,⟨Z546,Z1544,(R (R Z2562 u52 52) u58 58),Z3760⟩,⟨(R Z906 u17 17),Z1808,(R Z2802 u117 117),Z3943⟩⟩,⟨⟨Z88,(R u85 Z1166 85),Z2046,(R Z3205 u122 122)⟩,⟨(R u1 Z411 1),Z1358,(R u106 Z2362 106),Z3545⟩,⟨Z592,(R (R Z1605 u79 79) u127 127),(R (R Z2615 u52 52) u59 59),Z3816⟩,⟨Z946,Z1854,Z2875,Z4025⟩⟩,⟨⟨Z141,Z1205,(R u121 (R u106 Z2093 106) 121),Z3319⟩,⟨(R Z481 u42 42),(R u85 Z1475 85),(R u15 Z2395 15),Z3616⟩,⟨(R Z694 u16 16),(R Z1653 u92 92),Z2680,Z3854⟩,⟨(R Z988 u81 81),(R u37 Z1906 37),Z2911,(R (R Z4064 u63 63) u127 127)⟩⟩,⟨⟨Z175,Z1230,(R (R Z2194 u44 44) u59 59),Z3388⟩,⟨(R u15 Z513 15),Z1516,Z2469,Z3665⟩,⟨Z818,(R u106 Z1755 106),Z2765,Z3910⟩,⟨Z1038,(R u37 Z1959 37),(R u121 Z2943 121),Z4125⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1110 85),Z2023,(R u121 Z3138 121)⟩,⟨(R Z298 u69 69),(R (R Z1312 u28 28) u58 58),Z2329,Z3505⟩,⟨Z558,Z1550,(R (R Z2567 u52 52) u58 58),Z3764⟩,⟨Z924,(R Z1817 u97 97),Z2812,Z3949⟩⟩,⟨⟨(R u1 Z92 1),Z1187,Z2050,(R Z3210 u122 122)⟩,⟨(R u65 Z441 65),(R (R Z1366 u28 28) u59 59),(R u106 Z2368 106),Z3568⟩,⟨(R (R Z616 u92 92) u108 108),(R (R Z1628 u28 28) u64 64),(R Z2620 u59 59),Z3825⟩,⟨(R Z959 u17 17),(R Z1866 u108 108),(R (R Z2884 u52 52) u64 64),Z4038⟩⟩,⟨⟨Z151,Z1215,(R u121 Z2106 121),Z3325⟩,⟨(R u106 Z492 106),Z1500,(R (R Z2432 u79 79) u127 127),Z3620⟩,⟨Z710,(R Z1658 u92 92),Z2685,Z3874⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1911 37),(R u57 Z2926 57),Z4071⟩⟩,⟨⟨Z179,(R u57 Z1242 57),(R Z2218 u108 108),Z3433⟩,⟨(R u15 Z518 15),Z1520,Z2481,Z3689⟩,⟨Z822,Z1770,Z2770,(R (R Z3917 u63 63) u127 127)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u37 Z1970 37),(R u124 (R u121 Z3028 121) 124),(R (R Z4132 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u21 Z1131 21),Z2029,(R (R Z3179 u58 58) u64 64)⟩,⟨Z372,Z1322,Z2343,Z3510⟩,⟨Z565,Z1558,Z2583,Z3780⟩,⟨(R Z932 u81 81),(R Z1841 u52 52),Z2838,Z3954⟩⟩,⟨⟨(R u65 Z116 65),Z1193,Z2055,Z3304⟩,⟨Z459,(R Z1389 u92 92),Z2375,Z3574⟩,⟨(R u15 Z622 15),Z1634,Z2642,Z3829⟩,⟨Z969,(R Z1870 u108 108),Z2899,Z4050⟩⟩,⟨⟨Z158,Z1219,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3333⟩,⟨Z499,Z1506,(R (R Z2456 u44 44) u64 64),Z3652⟩,⟨Z722,(R (R Z1734 u33 33) u42 42),Z2689,Z3878⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1933 101),(R u121 Z2935 121),(R (R Z4078 u63 63) u127 127)⟩⟩,⟨⟨Z183,(R u121 Z1265 121),(R u37 Z2278 37),Z3439⟩,⟨Z522,Z1533,(R Z2486 u108 108),Z3721⟩,⟨Z894,Z1775,(R Z2778 u53 53),Z3928⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u101 Z1987 101),(R u121 Z3041 121),Z4139⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1144 21),Z2042,Z3188⟩,⟨Z403,(R (R Z1338 u92 92) u122 122),(R Z2354 u42 42),Z3517⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R u15 Z1570 15),(R Z2592 u122 122),Z3786⟩,⟨Z941,Z1845,(R (R Z2854 u117 117) u127 127),Z4017⟩⟩,⟨⟨(R u65 Z126 65),Z1199,Z2064,(R u124 Z3309 124)⟩,⟨Z470,Z1447,(R u15 Z2386 15),Z3579⟩,⟨(R (R Z670 u69 69) u79 79),Z1646,Z2646,Z3835⟩,⟨Z980,(R u101 Z1891 101),Z2907,Z4057⟩⟩,⟨⟨Z164,Z1223,Z2170,Z3341⟩,⟨(R u106 Z504 106),Z1512,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3658⟩,⟨Z814,Z1751,(R u124 Z2693 124),Z3902⟩,⟨Z1028,(R u101 Z1937 101),(R u121 Z2939 121),Z4107⟩⟩,⟨⟨Z187,(R u121 Z1277 121),(R u37 Z2291 37),Z3458⟩,⟨(R u15 Z531 15),Z1539,(R u121 Z2516 121),Z3746⟩,⟨Z899,Z1798,Z2793,Z3933⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R u124 (R (R (R Z3101 u92 92) u108 108) u122 122) 124),Z4146⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
