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
private def s2742534 : Store4 := (node (node (node (node (node (lf 57349) (lf 106114751766673) (lf 1153045214564941984) (lf 57349)) (node (lf 1155085) (lf 1564735) (lf 1007667) (lf 1155085)) (node (lf 3959660571) (lf 181425459019852) (lf 3195173) (lf 3959660571)) (node (lf 1333091880732508196) (lf 8855446076609906966672) (lf 3490145) (lf 1333091880732508196))) (node (node (lf 10000343173) (lf 1387141674136125476) (lf 7449665575) (lf 10000343173)) (node (lf 7674566190327676371080) (lf 175926223011888) (lf 140754468831420) (lf 7674566190327676371080)) (node (lf 8117414157133615890572) (lf 15906480325) (lf 3375413) (lf 8117414157133615890572)) (node (lf 12483674284) (lf 8255152219) (lf 3441009) (lf 12483674284))) (node (node (lf 11208417415) (lf 12685107355) (lf 139104396091621) (lf 11208417415)) (node (lf 29139004497941) (lf 125907840344261) (lf 1157563658807279808) (lf 29139004497941)) (node (lf 1008911880453062800) (lf 16040714383) (lf 3547567) (lf 1008911880453062800)) (node (lf 3288719399) (lf 16980353243) (lf 3539325) (lf 3288719399))) (node (node (lf 92918464454791) (lf 68723570745373) (lf 1974385) (lf 92918464454791)) (node (lf 10134634630) (lf 1646665) (lf 3178761) (lf 10134634630)) (node (lf 125905424130181) (lf 123709085573321) (lf 3244369) (lf 125905424130181)) (node (lf 62125695672361) (lf 778331) (lf 62125695672361) (lf 62125695672361)))) (node (node (node (lf 1106053) (lf 132504104607913) (lf 827491) (lf 1106053)) (node (lf 86321394720901) (lf 532543) (lf 1666398938913718322) (lf 86321394720901)) (node (lf 1286173) (lf 1679437) (lf 3375401) (lf 1286173)) (node (lf 97318121808009) (lf 14832672917) (lf 3391845) (lf 97318121808009))) (node (node (lf 11074117765) (lf 103915996881045) (lf 132506789388489) (lf 11074117765)) (node (lf 7674638256168252833928) (lf 869299194305052832) (lf 16040845503) (lf 7674638256168252833928)) (node (lf 88521223381137) (lf 8707854109071898083468) (lf 3522869) (lf 88521223381137)) (node (lf 7315267629) (lf 1810525) (lf 3391859) (lf 7315267629))) (node (node (lf 22541666164743) (lf 68723839311931) (lf 139104127590605) (lf 22541666164743)) (node (lf 10268876947) (lf 15369609413) (lf 3227907) (lf 10268876947)) (node (lf 29139809902597) (lf 62127843434569) (lf 3375433) (lf 29139809902597)) (node (lf 7449468967) (lf 15101304989) (lf 98966515908636) (lf 7449468967))) (node (node (lf 110512261111943) (lf 103916399665309) (lf 1657386792662171696) (lf 110512261111943)) (node (lf 18790686740) (lf 1477224663142154248) (lf 3277077) (lf 18790686740)) (node (lf 1026919682631049348) (lf 123709085573265) (lf 3490135) (lf 1026919682631049348)) (node (lf 62126769446953) (lf 1843297) (lf 62126769446953) (lf 62126769446953)))) (node (node (node (lf 1409359877) (lf 434227) (lf 1603340847750594596) (lf 1409359877)) (node (lf 3154255887) (lf 12953575599) (lf 2072701) (lf 3154255887)) (node (lf 10478020865789331144716) (lf 7315497029) (lf 3162411) (lf 10478020865789331144716)) (node (lf 8560081976655523119240) (lf 14765555860) (lf 3539301) (lf 8560081976655523119240))) (node (node (lf 1105927) (lf 103366241058964) (lf 1941613) (lf 1105927)) (node (lf 10134659219) (lf 1153027620231053472) (lf 17249050817) (lf 10134659219)) (node (lf 123705863938193) (lf 7449747535) (lf 3506487) (lf 123705863938193)) (node (lf 15906250925) (lf 68725987057741) (lf 3187075) (lf 15906250925))) (node (node (lf 40133852209157) (lf 35738221977629) (lf 1957999) (lf 40133852209157)) (node (lf 99516071190661) (lf 5302198343) (lf 3326211) (lf 99516071190661)) (node (lf 55528357404677) (lf 62128917192781) (lf 3162443) (lf 55528357404677)) (node (lf 11879702671) (lf 14832738461) (lf 1572928) (lf 11879702671))) (node (node (lf 92919001325701) (lf 139101174472885) (lf 9445818464107210014928) (lf 92919001325701)) (node (lf 720660063086346376) (lf 128106595147913) (lf 3473689) (lf 720660063086346376)) (node (lf 335911) (lf 123709085556881) (lf 3178845) (lf 335911)) (node (lf 106114751783081) (lf 1585320401457348688) (lf 106114751783081) (lf 106114751783081)))) (node (node (node (lf 4630683653) (lf 1482805) (lf 129757943210148) (lf 4630683653)) (node (lf 113811198713999) (lf 1441187619047702576) (lf 1711436586065559612) (lf 113811198713999)) (node (lf 121508719763613) (lf 14832771277) (lf 3391789) (lf 121508719763613)) (node (lf 163831125229612) (lf 22951903302) (lf 3457383) (lf 163831125229612))) (node (node (lf 11208302727) (lf 20804157478) (lf 68727060930637) (lf 11208302727)) (node (lf 15944596496403) (lf 55530505150469) (lf 141304224686305) (lf 15944596496403)) (node (lf 123708011454617) (lf 16040730831) (lf 3408193) (lf 123708011454617)) (node (lf 12684992653) (lf 12839366271999406604316) (lf 3416479) (lf 12684992653))) (node (node (lf 40134926082057) (lf 68723839311901) (lf 16175194319) (lf 40134926082057)) (node (lf 10537312389) (lf 647239) (lf 3514795) (lf 10537312389)) (node (lf 10773348927599102173188) (lf 53331750363153) (lf 3293515) (lf 10773348927599102173188)) (node (lf 35737416622121) (lf 6510338139) (lf 1966192) (lf 35737416622121))) (node (node (lf 110512261177481) (lf 139100905971885) (lf 9445818464106941382832) (lf 110512261177481)) (node (lf 87971199107208) (lf 8560226109437932765320) (lf 3522845) (lf 87971199107208)) (node (lf 11678310534) (lf 132505178546321) (lf 3375457) (lf 11678310534)) (node (lf 132504104607919) (lf 123709890896033) (lf 132504104607919) (lf 132504104607919))))) (node (node (node (node (lf 155653) (lf 132504104607917) (lf 9445746397716005126304) (lf 155653)) (node (lf 15944059559941) (lf 4362592315) (lf 811091) (lf 15944059559941)) (node (lf 6107144219) (lf 1695949) (lf 3227941) (lf 6107144219)) (node (lf 1333088032240467976) (lf 745555) (lf 3514795) (lf 1333088032240467976))) (node (node (lf 11074084997) (lf 1387141674136125460) (lf 196819964149830) (lf 11074084997)) (node (lf 7674638247921714299016) (lf 106115691323553) (lf 140754468700348) (lf 7674638247921714299016)) (node (lf 157236471218190) (lf 15906611405) (lf 3391797) (lf 157236471218190)) (node (lf 1417261) (lf 6376087635) (lf 3457393) (lf 1417261))) (node (node (lf 13355901063) (lf 12819325083) (lf 132507057823949) (lf 13355901063)) (node (lf 29138736029701) (lf 15369576645) (lf 3162371) (lf 29138736029701)) (node (lf 1351717) (lf 8781650092566125265038) (lf 3227973) (lf 1351717)) (node (lf 4228259887) (lf 14832853149) (lf 3383707) (lf 4228259887))) (node (node (lf 110510650499207) (lf 106115557187765) (lf 62129856716849) (lf 110510650499207)) (node (lf 1253401) (lf 40136939708425) (lf 3211529) (lf 1253401)) (node (lf 125906229436549) (lf 132505178595529) (lf 3359063) (lf 125906229436549)) (node (lf 62126769446957) (lf 778319) (lf 62126769446957) (lf 62126769446957)))) (node (node (node (lf 1204357) (lf 132503030800529) (lf 1876069) (lf 1204357)) (node (lf 95118293082253) (lf 516155) (lf 8389615707) (lf 95118293082253)) (node (lf 51131384569883) (lf 5436448837) (lf 3408169) (lf 51131384569883)) (node (lf 128104984289445) (lf 1802436) (lf 3424613) (lf 128104984289445))) (node (node (lf 11074183301) (lf 12617949348) (lf 132506789388457) (lf 11074183301)) (node (lf 1204243) (lf 1153027620231151792) (lf 140753462083774) (lf 1204243)) (node (lf 106113677893785) (lf 1695823) (lf 3359031) (lf 106113677893785)) (node (lf 90673421238059478307602444) (lf 68725987057755) (lf 3539315) (lf 90673421238059478307602444))) (node (node (lf 40133852209159) (lf 33539064504349) (lf 1080994217999302828) (lf 40133852209159)) (node (lf 10537312403) (lf 15369543813) (lf 3252619) (lf 10537312403)) (node (lf 55528894308389) (lf 62128917192783) (lf 3408201) (lf 55528894308389)) (node (lf 7449600047) (lf 123709890863261) (lf 1277980) (lf 7449600047))) (node (node (lf 84122371432581) (lf 139100906021045) (lf 1657386792661942320) (lf 84122371432581)) (node (lf 153933305774088) (lf 1477224663142137864) (lf 3375385) (lf 153933305774088)) (node (lf 1368103) (lf 123709085556937) (lf 3539287) (lf 1368103)) (node (lf 62125695639569) (lf 1585320401457348688) (lf 62125695639569) (lf 62125695639569)))) (node (node (node (lf 2483101701) (lf 3557187603) (lf 1603336999258325028) (lf 2483101701)) (node (lf 5301739535) (lf 105565935583406) (lf 68726792364093) (lf 5301739535)) (node (lf 10478164998020038606868) (lf 7315628109) (lf 3244331) (lf 10478164998020038606868)) (node (lf 1044928033423917192) (lf 14765555860) (lf 3359079) (lf 1044928033423917192))) (node (node (lf 4764803079) (lf 103366241058964) (lf 68727060930661) (lf 4764803079)) (node (lf 10403094675) (lf 1153027620096835744) (lf 17248952545) (lf 10403094675)) (node (lf 123708011454621) (lf 7449731143) (lf 3522871) (lf 123708011454621)) (node (lf 12684992677) (lf 53332555702301) (lf 3219847) (lf 12684992677))) (node (node (lf 22541666230281) (lf 68723839311925) (lf 7584211023) (lf 22541666230281)) (node (lf 10268876933) (lf 5302198343) (lf 3350935) (lf 10268876933)) (node (lf 55528894275589) (lf 53331750395921) (lf 3195211) (lf 55528894275589)) (node (lf 12819226767) (lf 16980353181) (lf 1638472) (lf 12819226767))) (node (node (lf 110512261111941) (lf 106115557073053) (lf 9445818464107210014896) (lf 110512261111941)) (node (lf 720660063086346376) (lf 128107132035209) (lf 3490073) (lf 720660063086346376)) (node (lf 385063) (lf 132505178579089) (lf 3277149) (lf 385063)) (node (lf 97318524493969) (lf 193520556818512) (lf 97318524493969) (lf 97318524493969)))) (node (node (node (lf 4630814725) (lf 33538661834773) (lf 127558718357668) (lf 4630814725)) (node (lf 113261375774854) (lf 175926223028284) (lf 14020088513050138345532) (lf 113261375774854)) (node (lf 121506572181645) (lf 15906513101) (lf 3522861) (lf 121506572181645)) (node (lf 1433773) (lf 22952001606) (lf 3539303) (lf 1433773))) (node (node (lf 13355786375) (lf 20804255782) (lf 68727060930605) (lf 13355786375)) (node (lf 29138736029715) (lf 1459208065542299652) (lf 141304224686273) (lf 29138736029715)) (node (lf 123708011454609) (lf 14027448463) (lf 3440961) (lf 123708011454609)) (node (lf 15906349229) (lf 12839492372788972978204) (lf 3441021) (lf 15906349229))) (node (node (lf 79790579942186610048679940) (lf 33538661785629) (lf 16175194287) (lf 79790579942186610048679940)) (node (lf 12147990677) (lf 581639) (lf 3522821) (lf 12147990677)) (node (lf 99517413531813) (lf 62127843385361) (lf 3342667) (lf 99517413531813)) (node (lf 62125695688745) (lf 6510338127) (lf 2064508) (lf 62125695688745))) (node (node (lf 110512261243017) (lf 139100905971869) (lf 9445818463007429755056) (lf 110512261243017)) (node (lf 87971199090824) (lf 1044945627757707400) (lf 3490079) (lf 87971199090824)) (node (lf 1384489) (lf 132506252353681) (lf 3408225) (lf 1384489)) (node (lf 132503030849681) (lf 141302345474209) (lf 132503030849681) (lf 132503030849681))))) (node (node (node (node (lf 155655) (lf 132503030833297) (lf 1153045214564843680) (lf 155655)) (node (lf 24740957921293) (lf 4362592315) (lf 811059) (lf 24740957921293)) (node (lf 102265051635858) (lf 1794255) (lf 3309861) (lf 102265051635858)) (node (lf 1333091880732508168) (lf 679955) (lf 3539297) (lf 1333091880732508168))) (node (node (lf 13221568645) (lf 1387137825643986964) (lf 196819964149798) (lf 13221568645)) (node (lf 7674638256168252850316) (lf 106115557105825) (lf 139104060407996) (lf 7674638256168252850316)) (node (lf 157236471513114) (lf 14832738445) (lf 3473717) (lf 157236471513114)) (node (lf 3288703013) (lf 104576584825608357357961242) (lf 3482023) (lf 3288703013))) (node (node (lf 13356032135) (lf 1548349) (lf 139104396091597) (lf 13356032135)) (node (lf 29139004465157) (lf 13490495621) (lf 3187075) (lf 29139004465157)) (node (lf 29140078370853) (lf 1712209) (lf 3293509) (lf 29140078370853)) (node (lf 7449485359) (lf 15101305037) (lf 1179664) (lf 7449485359))) (node (node (lf 92919001325703) (lf 106115557187741) (lf 62129722499121) (lf 92919001325703)) (node (lf 153933305774088) (lf 1477224663142154308) (lf 3358995) (lf 153933305774088)) (node (lf 810742502202318980) (lf 114912858284177) (lf 3408215) (lf 810742502202318980)) (node (lf 62125695672337) (lf 15101321435) (lf 62125695672337) (lf 62125695672337)))) (node (node (node (lf 1204359) (lf 132504104607889) (lf 59930162274341) (lf 1204359)) (node (lf 112710479126669) (lf 516143) (lf 8389615675) (lf 112710479126669)) (node (lf 51129237020685) (lf 6241787981) (lf 3457321) (lf 51129237020685)) (node (lf 792726454291169416) (lf 1802388) (lf 3457381) (lf 792726454291169416))) (node (node (lf 13221666949) (lf 12617949332) (lf 128108474212521) (lf 13221666949)) (node (lf 1812111379) (lf 1153027620231151776) (lf 17249050865) (lf 1812111379)) (node (lf 123705863938201) (lf 5436465223) (lf 3408183) (lf 123705863938201)) (node (lf 11879686309) (lf 53332555816989) (lf 3252619) (lf 11879686309))) (node (node (lf 13745036271621) (lf 68723570860085) (lf 1135039063399170220) (lf 13745036271621)) (node (lf 12147925139) (lf 1026932878649892996) (lf 3260675) (lf 12147925139)) (node (lf 55528088969221) (lf 53331750395977) (lf 3424585) (lf 55528088969221)) (node (lf 91277957943850287122137102) (lf 139103322218653) (lf 1376296) (lf 91277957943850287122137102))) (node (node (lf 92918464454789) (lf 106115557138605) (lf 1657386792527724592) (lf 92918464454789)) (node (lf 18790686728) (lf 128106595147973) (lf 3408153) (lf 18790686728)) (node (lf 3154452519) (lf 132505178579145) (lf 3391835) (lf 3154452519)) (node (lf 62126769446929) (lf 1585320401457348688) (lf 62126769446929) (lf 62126769446929)))) (node (node (node (lf 4630585349) (lf 483379) (lf 1603340847750348836) (lf 4630585349)) (node (lf 96216999387271) (lf 1581121) (lf 1711436586065690716) (lf 96216999387271)) (node (lf 10478164998020038557708) (lf 100344827939109294114897932) (lf 3309867) (lf 10478164998020038557708)) (node (lf 1044931881915957384) (lf 188022797254726) (lf 3408231) (lf 1044931881915957384))) (node (node (lf 9597689991) (lf 170428463464486) (lf 62129722662989) (lf 9597689991)) (node (lf 10403111059) (lf 1613893) (lf 17248952513) (lf 10403111059)) (node (lf 106113677861009) (lf 14027448519) (lf 3350935) (lf 106113677861009)) (node (lf 11611185293) (lf 68725987057693) (lf 3375485) (lf 11611185293))) (node (node (lf 40133852274697) (lf 35738221912093) (lf 7584210991) (lf 40133852274697)) (node (lf 12147957909) (lf 598087) (lf 3416479) (lf 12147957909)) (node (lf 10773132750418941878276) (lf 62127843418129) (lf 3244363) (lf 10773132750418941878276)) (node (lf 16040452239) (lf 9298167940976811278492) (lf 1835104) (lf 16040452239))) (node (node (lf 92919001391241) (lf 139101174472877) (lf 8892402629997261095088) (lf 92919001391241)) (node (lf 87971199107220) (lf 1044949476249747652) (lf 3522841) (lf 87971199107220)) (node (lf 319495) (lf 132506252353737) (lf 3342685) (lf 319495)) (node (lf 132503030849705) (lf 193520556802128) (lf 132503030849705) (lf 132503030849705)))) (node (node (node (lf 78582687194285503361908741) (lf 29140480991253) (lf 129757741613220) (lf 78582687194285503361908741)) (node (lf 114910844690577) (lf 1441187619047702576) (lf 1711436585126035516) (lf 114910844690577)) (node (lf 8117414157133615939732) (lf 14027432077) (lf 3440943) (lf 8117414157133615939732)) (node (lf 1532077) (lf 6376104027) (lf 3211631) (lf 1532077))) (node (node (lf 10134610055) (lf 170428463464486) (lf 68726792429645) (lf 10134610055)) (node (lf 29139004465171) (lf 1459221259950268420) (lf 141304224555201) (lf 29139004465171)) (node (lf 864779649611399312) (lf 14966972615) (lf 3506497) (lf 864779649611399312)) (node (lf 15906218125) (lf 15101305051) (lf 3473789) (lf 15906218125))) (node (node (lf 79791760605864921497911300) (lf 68723570810925) (lf 132507191861423) (lf 79791760605864921497911300)) (node (lf 12147925125) (lf 113812943986823) (lf 3547567) (lf 12147925125)) (node (lf 99517145063557) (lf 62128917192721) (lf 3440973) (lf 99517145063557)) (node (lf 62125695688721) (lf 794719) (lf 62125695688721) (lf 62125695688721))) (node (node (lf 6198790635083801870468) (lf 9298023808194401632412) (lf 1007715) (lf 6198790635083801870468)) (node (lf 1269787) (lf 1044949476249747592) (lf 3522847) (lf 1269787)) (node (lf 22542605918217) (lf 8855446076609906966728) (lf 3440993) (lf 22542605918217)) (node (lf 106114751766697) (lf 1153045214564942032) (lf 106114751766697) (lf 106114751766697))))) (node (node (node (node (lf 141838207991812) (lf 106114751733905) (lf 1153045214430625952) (lf 141838207991812)) (node (lf 42333143965709) (lf 4362592303) (lf 679987) (lf 42333143965709)) (node (lf 119859250946194) (lf 14631420108) (lf 3326245) (lf 119859250946194)) (node (lf 1333091880732491784) (lf 6107586579) (lf 3375461) (lf 1333091880732491784))) (node (node (lf 10000375941) (lf 1387141674136010772) (lf 196819158614054) (lf 10000375941)) (node (lf 7674638256168252850312) (lf 141300197728433) (lf 1153060608667254972) (lf 7674638256168252850312)) (node (lf 157236471513102) (lf 15906480269) (lf 3506485) (lf 157236471513102)) (node (lf 4094042157) (lf 122060556427418) (lf 3539313) (lf 4094042157))) (node (node (lf 1122313) (lf 35738222026781) (lf 139104396091565) (lf 1122313)) (node (lf 10182836931262867980292) (lf 125907571875973) (lf 3195139) (lf 10182836931262867980292)) (node (lf 55528357437477) (lf 53331750412361) (lf 3342661) (lf 55528357437477)) (node (lf 4228243495) (lf 16980386013) (lf 1245208) (lf 4228243495))) (node (node (lf 110511187370119) (lf 139101174472891) (lf 1657386792662171728) (lf 110511187370119)) (node (lf 153933305774088) (lf 12101424440460528091144) (lf 3490067) (lf 153933305774088)) (node (lf 1026915284316102788) (lf 132506252353743) (lf 3473751) (lf 1026915284316102788)) (node (lf 35737416572945) (lf 15101321423) (lf 35737416572945) (lf 35737416572945)))) (node (node (node (lf 9798992004) (lf 7084346957107568115856) (lf 1603340847750594628) (lf 9798992004)) (node (lf 918828892453707908) (lf 12953575611) (lf 8255135803) (lf 918828892453707908)) (node (lf 51131384569877) (lf 6241755205) (lf 3522857) (lf 51131384569877)) (node (lf 1044931881915957412) (lf 1605780) (lf 3506533) (lf 1044931881915957412))) (node (node (lf 7231862348606289805445) (lf 12148048020) (lf 132506789159081) (lf 7231862348606289805445)) (node (lf 10109185075051814354963) (lf 9445602264933595480224) (lf 17249050849) (lf 10109185075051814354963)) (node (lf 106113677893777) (lf 6376005711) (lf 3473719) (lf 106113677893777)) (node (lf 11879686285) (lf 68725718605853) (lf 3449251) (lf 11879686285))) (node (node (lf 22541666164741) (lf 68723570860061) (lf 1135037413527748780) (lf 22541666164741)) (node (lf 10537345173) (lf 1630279) (lf 3293443) (lf 10537345173)) (node (lf 55528894341157) (lf 62127843418185) (lf 3457353) (lf 55528894341157)) (node (lf 11879702695) (lf 16980353229) (lf 1474612) (lf 11879702695))) (node (node (lf 110510650499205) (lf 106115557138589) (lf 141303419347121) (lf 110510650499205)) (node (lf 153933305774088) (lf 114912455614601) (lf 3424537) (lf 153933305774088)) (node (lf 2751782919) (lf 132506252353741) (lf 3490139) (lf 2751782919)) (node (lf 91880723694654925561987088) (lf 193520556818524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)))) (node (node (node (lf 2483200005) (lf 417811) (lf 129757943210180) (lf 2483200005)) (node (lf 113809185431687) (lf 1441187619047702576) (lf 1711436586065690684) (lf 113809185431687)) (node (lf 88521223397525) (lf 14027432133) (lf 3326251) (lf 88521223397525)) (node (lf 1044931881915941000) (lf 22952001618) (lf 3424615) (lf 1044931881915941000))) (node (node (lf 10134560903) (lf 20804255794) (lf 62129722662957) (lf 10134560903)) (node (lf 1220629) (lf 55530505183301) (lf 17248821441) (lf 1220629)) (node (lf 123705863905425) (lf 14966989007) (lf 3375425) (lf 123705863905425)) (node (lf 15906218149) (lf 68725718491165) (lf 3391869) (lf 15906218149))) (node (node (lf 40134926016521) (lf 68723839311917) (lf 1648379043718479918) (lf 40134926016521)) (node (lf 99516339626117) (lf 4899528711) (lf 3482023) (lf 99516339626117)) (node (lf 10773348923201055662084) (lf 62128917192777) (lf 3260747) (lf 10773348923201055662084)) (node (lf 1450033) (lf 1826911) (lf 1867876) (lf 1450033))) (node (node (lf 110511187435657) (lf 139101174472861) (lf 9445818464107209818288) (lf 110511187435657)) (node (lf 84122707067016) (lf 936859236700815496) (lf 3490077) (lf 84122707067016)) (node (lf 96218610196615) (lf 123709085524113) (lf 3318163) (lf 96218610196615)) (node (lf 106114751783057) (lf 141302345474257) (lf 106114751783057) (lf 106114751783057)))) (node (node (node (lf 9463472261) (lf 33538661720085) (lf 1062977070777794724) (lf 9463472261)) (node (lf 6493974569610265067656) (lf 175926223028272) (lf 140754468831452) (lf 6493974569610265067656)) (node (lf 8117414155484147122316) (lf 14832738501) (lf 3178801) (lf 8117414155484147122316)) (node (lf 1532079) (lf 6241869907) (lf 3285391) (lf 1532079))) (node (node (lf 13355835527) (lf 12819341499) (lf 68726792429613) (lf 13355835527)) (node (lf 15944596496389) (lf 13758963909) (lf 141303419248833) (lf 15944596496389)) (node (lf 1008894837687255184) (lf 16040714439) (lf 3522881) (lf 1008894837687255184)) (node (lf 1433647) (lf 139103322218715) (lf 3506557) (lf 1433647))) (node (node (lf 84122371432583) (lf 68723570810909) (lf 16040714415) (lf 84122371432583)) (node (lf 6641530511650192507012) (lf 13826056326) (lf 3383707) (lf 6641530511650192507012)) (node (lf 125906229469349) (lf 101553901283135817486237712) (lf 3457357) (lf 125906229469349)) (node (lf 35737416605737) (lf 6510338127) (lf 35737416605737) (lf 35737416605737))) (node (node (lf 7379454313395251101828) (lf 9298010295745849426076) (lf 1007699) (lf 7379454313395251101828)) (node (lf 1946378259) (lf 1044949476249731208) (lf 3178789) (lf 1946378259)) (node (lf 26940786663433) (lf 8855378520966094717072) (lf 3473761) (lf 26940786663433)) (node (lf 132503030833321) (lf 1013431976714698912) (lf 132503030833321) (lf 132503030833321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15f22eec2890535 0x6822efc4ef0b5e 0x101a147c28f0522 0x16e42c445e1896e) (w 0x137c2b1839a8b13 0x179607685e389d6 0xf741cd45e787ba 0x17ae2e185628bd3)) (q (w 0x121411c45ed8a92 0x13642cc8531084e 0xe6c2b3856909ae 0x14aa26bc2d502e2) (w 0x17c627585ef8b86 0x17ce10880e9046e 0x15ec2fac5b90b6d 0x17e61f784950bef))) (q (q (w 0x2ce08b80b30209 0xe5c08bc5eb09d5 0x17f624383968bf7 0xe3a2ffc211046d) (w 0x88a300c0dd058a 0x121c12886038182 0x181e20484228c0b 0xe32304c4b10945)) (q (w 0x16e429c460b81aa 0x183e13886088c1b 0x1002308c5c30af1 0x12c42e84613896e) (w 0x16942b346158bb6 0x17bc29046178b32 0x158e30885628c33 0x14f42c0c5830b01)))) (q (q (q (w 0x186e2c083f08c23 0xe2a30ec57b07e1 0x12bc251461f857e 0x188e2f785368c43) (w 0x6822e4c0d50b91 0xafc1c9462583fa 0x8d629582348c4f 0x173a314c375080d)) (q (w 0x136427b462b81aa 0x14542bb855889b3 0x8b227bc1990602 0x134c28b462d819a) (w 0x121420945178332 0x18c613d84a28c5f 0x148a2e4c0cf0b91 0x160c29346338b72))) (q (q (w 0x18de06583928c6b 0x161c2c9c5c30b25 0x145628a81988c73 0x18c2310c3c70c41) (w 0xc8423843cd879a 0x18f61da81148c77 0x18fe09582770565 0x8e2320c6230535)) (q (w 0x189a295c4df0a56 0x14dc14d464387a2 0x183630685b68c8b 0x16e428546478536) (w 0xb0c20d450b8a46 0x192e2d7854c8c93 0x11322bec2e90afa 0x193620b841b036e))))) (q (q (q (q (w 0x11340d881b7032d 0x9ac13c81a08c9f 0x19462fb849884d7 0x1042329c2110441) (w 0x112420b465588fa 0x134626984d08caf 0x14c4269c5830ad1 0x19660a581808ad3)) (q (w 0x126232dc245055d 0xd5c1fa46478c8e 0x194632883ee8cbb 0x113c23c81b108e1) (w 0x183424b465f88e2 0x198e2b482388cc3 0x13d2332c2110736 0xd741f944f589ba))) (q (q (w 0x132c26480068ccf 0x8d626f82348993 0x11cc23c831b089d 0x137e02980ec8997) (w 0x14ca287c4dd0a1d 0xd5c174453389ba 0x137626e85288cd3 0x103a289c5130331)) (q (w 0x1554180452988fa 0x19ae13181a08aab 0x15fc2d1c5a50b45 0x19be1fa846d0cdb) (w 0x19c629185b909d9 0x8b232cc1e90cb1 0x16942a746738366 0xfd233ac4f10a9f)))) (q (q (q (w 0x17c407646778bbe 0x131426180068be3 0x13162d2850c8987 0x198c1cc450d89e2) (w 0x14ec2d784ee8cf3 0xa2411d44ef81d2 0x19ee10882388a77 0xb9e1c882b505cd)) (q (w 0xe621c8c2cb0835 0x120424c467d890e 0x148c2db867f8446 0x18d411144d589aa) (w 0x158c1f9452389e6 0x19d407645b78736 0xb2e16583928c6b 0x19d62df85270cfd))) (q (q (w 0xdf2334c5ed0cd1 0xc76053809f063a 0x3ea1bec4330929 0x7b414e467f80f6) (w 0x1a0e0f382a08d03 0x9f2335c26d0cd5 0x1864111427d8366 0xa7c311823a8c33)) (q (w 0x1a1e15a83928d0b 0x1042277c4ef0541 0x120c2114689890a 0x7dc335468b8732) (w 0xa3a346c2b1055a 0x1a3e15682b30402 0x13da348c35b05d1 0x682080c1010206)))))) (q (q (q (q (q (w 0x109a132c26504e6 0x16bc2d046938906 0x1a5601c80f88b43 0x8ba34bc1f90561) (w 0xdac203469981aa 0x162e2d7858a8d37 0x10122ccc5a50b31 0x244080469d86ce)) (q (w 0x1a8621984968d3f 0x3d22c6c5a50b19 0xe3a351c0f90042 0x8fc13e4025804a) (w 0x8b211fc22f045a 0x16842a6427d81aa 0x168634983988a9b 0x1282349c0410d29))) (q (q (w 0x3541c746958882 0x1a9e1ad82ea8d4b 0x1aa6214837508f1 0x402268c4d1000d) (w 0x4060898115010a 0x1092089c05705d5 0x19cc11746ab8812 0x2c00480e08ce7)) (q (w 0xfee1fd80fa8d5b 0x48229fc5410a7d 0x102421346af8052 0xb0c0b346b185aa) (w 0x165a359c22f071e 0xf1c1c645978b5e 0x9d413381a08b5f 0x66c0cf827e8d6b)))) (q (q (q (w 0x9fe2f682e8833f 0xaca27ec54109f9 0x1a101c26d0406 0x131c00344cf899e) (w 0x1e2668006898f 0x2ba00ec4db0039 0x139c05744cd89ca 0x6662888198815f)) (q (w 0x6aa26dc5190355 0x14740e641ab8a36 0x13962a88300839b 0xc02273c5530601) (w 0x156418045118aae 0xc062ad83008a33 0xc5228dc55f0629 0x15b41d243158aba))) (q (q (w 0xe962b783a48a3b 0x12222a8c5a90911 0x170c26644898b56 0x136e2dc84da899b) (w 0x154228ec5b90a39 0x169428d45518b72 0x13ce2c184f28a37 0x2ba27dc58309f5)) (q (w 0x160c1d240af8b06 0x13e62a084f8874b 0x6aa00ec5410039 0x16c40cc41ab8a82) (w 0x13962d884e48333 0x131a280c5b30a01 0x16cc27344c78b66 0x140e2d6850289cf))))) (q (q (q (q (w 0x1a2a0c5ad0a85 0x167c28840078b3e 0x150e2bb85448a23 0x1462267c577099d) (w 0x14d428345198aee 0x17fc31182968a0f 0x18bc11042978512 0xb0c17f45358296)) (q (w 0x14d22a2c3750852 0x88229ac6330b12 0x16ec26e858b0d12 0x52c21984970b82) (w 0x155e14482368aa7 0x15661f283e7060d 0x156e22581bb0945 0x14622aec15f045d))) (q (q (w 0x155a2afc3e307c2 0x156c24f456d8422 0x15be1c583210ab7 0x49a266c0ff0999) (w 0x49c04981250d3e 0x49e12882968127 0xa5e10886190bfd 0x163420845778512)) (q (w 0x154c110847d0a4a 0xac22c1c4330296 0x12042c1459f8522 0x11f424a45538aa6) (w 0x160e2c485f50822 0x169619181b70895 0x16a625084a30456 0x7de10081f70341)))) (q (q (q (w 0x8061a583510601 0x1aaa2d5c0bf01dd 0x7a415045ad82e2 0x169e27a85a68b63) (w 0x112a2d9c217046d 0x1c27445b98646 0x13a606d838c800f 0x187a2e1c2dd05ed)) (q (w 0x2e426745ed879e 0x18be0b782388c33 0x126234fc433081d 0x1ae612786b7891a) (w 0x151a35dc4b10941 0x127235ec2bb09a2 0x1c06346bf834e 0x7140e086aa800f))) (q (q (w 0x70618582ba818f 0x125a185c409081d 0xa1414d46ab8a52 0x5c0c142858492) (w 0x1afe0d486be8d83 0x5360a6804f030d 0x1b0e27884c50309 0x1b16077850d030d)) (q (w 0x1b1e13c84470941 0x3b2364c4ad0945 0x77c28a46cb8bbe 0x9642e541d983b2) (w 0x33433986b283bf 0x15f41fa46018c02 0x13c42a782ea8afb 0x104423e849a85d7))))))) (q (q (q (q (q (q (w 0x16240d481a5034e 0xf3c18341a58bea 0x17c62f8823a834f 0x10242d68333084d) (w 0xdb4183433382e2 0xc7c166467386c6 0x334166c38d071e 0xc7c183400b8016)) (q (w 0x166a359c38d071e 0x96432346cd8a66 0x198414d4647876a 0x8d611a85088cc3) (w 0x3b2308c61107dd 0xa3a286c1850a1a 0x177c1f946c78d8e 0x1b4613782328d9f))) (q (q (w 0x1b4e29b85ef046d 0x191c36ac29b0902 0x11b433683f08c8f 0x1b66066838e8daf) (w 0x127a36dc4590cbd 0x3b2222c445079e 0x31c14f46dd8096 0x103e21e840e8dbf)) (q (w 0xa2432342b7856e 0x133c0ba82388c8f 0x167422b46e18a2a 0xf7e1ef83f288af) (w 0x17e205ac0b5020d 0x7c0474107876a 0xfc200fc0a5014e 0x46c047459d86a6)))) (q (q (q (w 0x29c0d78027064a 0xcf416f40278142 0x6be1c482f68237 0xfc2192c441093d) (w 0x11fc1cb46e38bee 0xfbc2b183968dcb 0x1ba603580fa8dcf 0x1b9a375c35d08d9)) (q (w 0xb4c21146ed87ba 0xa3c15642d388a6 0xdc07d46ef8406 0x11fc373403781ea) (w 0xf741f946f18ca2 0x1bd616a839a8de7 0x1bde13b83d30c11 0x109a34fc4090d3d))) (q (q (w 0xb0c1c546f98c2e 0x17ac2c9868a8df7 0x1bf620484108d17 0xf6437fc3830dcd) (w 0xa82381c3ab0e03 0xdd420246bf8d7e 0xe2c016838c8e0b 0x1c1e06080e8805b)) (q (w 0xff2384c45b0955 0xdec201470b86ea 0x1c3e1f384aa8e1b 0xb0c1c7471188b2) (w 0xe6408b80e88e27 0xe3418f838e822f 0x1b4e369829a863f 0x100238ac1e7053d))))) (q (q (q (q (w 0xf141c947178792 0x1c6e27d85308e33 0x1c762ab8289024a 0x3b220cc4410831) (w 0x844111471f80aa 0x49438d82368e43 0x177431185568e37 0x100e1e484028c47)) (q (w 0x1132391c2c30725 0xce4255444d837a 0xc5c1c54725866e 0x1ca609c84048e4f) (w 0x2a2395c3190e4d 0xd8c23c472d811a 0x11ec19c84728e5f 0x1cce1ee83ee8e63))) (q (q (w 0xa7239ac0c90e25 0x12b424f473783d2 0xf1c1c547398882 0x1cf6257849e8e77) (w 0xbda39fc1b502c9 0xd9c36d474180de 0x8e236dc4b30606 0x57c11547438bfa)) (q (w 0x18960f886248457 0xbfc19f803b05bd 0xdac183474585ea 0x17f411b436b86c2) (w 0x187a3a3c5eb0bde 0x18bc0ab461f878a 0x145428984cf0a06 0xed412c86508c5f)))) (q (q (q (w 0x16416a85e68ca3 0x1d2e02980ee8e93 0xfd23a6c1390561 0x98c115474f876a) (w 0x19ac14786968ea3 0x1cba101c6ef0406 0x6f4225469788b2 0x2dc34346ef864e)) (q (w 0xcde19b84068d0f 0x1012225c1b10895 0x11321bdc13706f6 0x12d4101444d864e) (w 0x1b1e25a86c68407 0x1cbe2e680790b89 0x1d4e2e68069001d 0x18c230cc0bf0c31))) (q (q (w 0x14cc11c463187a6 0x6023aac1710422 0x5c406381cb046a 0x14ac28440c78b5a) (w 0xaea11ac1710422 0x104400a82e30622 0x60c3aa85910826 0x109c28a8543046a)) (q (w 0x844063840902e2 0xe1c24440c78296 0x150415d4235891e 0xe1e18882bb8aaa) (w 0x31c1c382350d79 0x104417183110352 0xccc3aa85910826 0x109c0c180330302)))))) (q (q (q (q (q (w 0x892019c40902e2 0x12cc386418182a6 0x17bc2f587428307 0x8d61c283988353) (w 0xb5421142e385aa 0x129a199c4090623 0x101a1c3c44704f2 0x12fc1ba83c90266)) (q (w 0x108e16a83988827 0x1ba2244c2170471 0x4e407d40d181a2 0x14261da85ca891f) (w 0x1a82295c5630735 0xcdc20045438caa 0x3342ae800a866f 0x157616287408017))) (q (q (w 0xfba2b1c3e1072d 0x15ca2d6c3f3061a 0x6b423a45118a22 0x130c27041ad836e) (w 0x133c28244e180ba 0x1344180415782ae 0x8e42428424899f 0x52c11245738b26)) (q (w 0x13942b883b88cab 0x88c00b815689cb 0xf642aa40178442 0x2c407d415787b6) (w 0x5c411d40b181f2 0x1a8621d84f68ae3 0x8440c3850b0441 0x14c0c2450b8296)))) (q (q (q (w 0x168616d85a08d7b 0x140e0aa85030a25 0x31a374c45509ed 0x9340a586fd0c72) (w 0x18e6219855304ba 0xa82320c6410bfd 0xd3c23646118c22 0x1c360a58220869f)) (q (w 0x13223a0c1430839 0x8020b7c51302de 0x1d0e1f783f30756 0x155a3aac4b70955) (w 0x16823abc3dd0bfa 0x72c21245a182ea 0xd5c1f541c7838e 0x14e02981868397))) (q (q (w 0x3a1f5c48d092d 0x9241f5448d80ce 0x1b0600886c08eb3 0x12523adc12d0c51) (w 0xa439f475d8902 0x3fc0574029883a 0x43e087829a815f 0xa3a143c2870a29)) (q (w 0x21c28d441d84da 0x1cfe129849c8a37 0x88624c84810441 0x1052240c4510955) (w 0x9ac25144158866 0x1476245851c8ebf 0x1d861ba842f08f1 0x1d82235c45508d5))))) (q (q (q (q (w 0x1d16104842f0e8a 0x1d442168625032d 0xc34172462582be 0xbe226802e8ea3) (w 0x11361b48371060d 0xf9c1f283cb060d 0x1be637c83988797 0x3a22ec45d08ed)) (q (w 0x9ac11540398072 0x64e0c98197039e 0xdf20e7c12f0551 0x57c0c9422b8a52) (w 0xd2c16c85b68327 0x5cc21242a987b6 0x10e4350434b88aa 0x14a632586a688ab))) (q (q (w 0xcc6236833108d1 0x9fa175c2eb01d9 0xcd416f427f8096 0x107a234c2fb05fe) (w 0xbc2168161058e 0x3a2017c161058e 0xd741fa41618ce2 0x1a861b784068c97)) (q (w 0x1a9e09582650565 0x133e16d82d9099d 0x138a3b0c54d08cd 0x7b437545018a02) (w 0xa1e14182868dd7 0xfca32dc2810cb5 0xca336c4670cda 0x198c1cb47638b26)))) (q (q (q (w 0x161c28787628cc7 0x10240a584110b22 0x9dc30447638422 0xb1c0b1841a8ecb) (w 0x4540438100858f 0x45633882268203 0x17fa160c2c10cad 0x12407646578bde)) (q (w 0x127c18d855a8ecf 0x1da63a384ea8ab7 0x158a374c4530dd1 0xe1405745638706) (w 0xbe039802e815f 0x8b2019c14b0065 0xaca13dc27b01b6 0x109a225c4a10896))) (q (q (w 0x52411244278d9a 0x6be0d780fa8ed7 0x121637c84850cf1 0x8922fdc5fb01d1) (w 0x17ea109c21302c2 0x178c07446f9870a 0x1db62ef80e88bc7 0x1dc61ee876f87e6)) (q (w 0x69a3b9c4d10401 0x95428a41a78782 0xddc17f4247848e 0xdde144864084ab) (w 0x1792320c2c9060d 0x18ba16bc04b05ae 0x128a0a2c14b028a 0x8440a2462f897a)))))))) (q (q (q (q (q (q (q (w 0x1dd61d48732828b 0xe5a367c6cf01d9 0xe141cb47778706 0x1dee04a809e8ef3) (w 0x14d629a8687044d 0xe2a343c2110e19 0x5c40d4470d8782 0x195406280328efb)) (q (w 0x14bc31984c50b32 0x18123bfc2110a5a 0x1c1c2fd84ed0c66 0x19c439045fb8182) (w 0x148c074478181d2 0x1e0e10880c10a47 0x1d5e2f785eb0ead 0x1e162e280550ba5))) (q (q (w 0x2b610b80ad0e39 0x66e0cd819d0525 0x143c26e86c10ca9 0x52c3b186fd0b22) (w 0x17f2149c1710422 0x3ba360c4eb0bd6 0x18d41744115822a 0x8e424184268c6b)) (q (w 0x121424384278cf2 0xc861908392890b 0x15c233cc2d50c69 0x254051471d8bde) (w 0x128a04ac1fb00c6 0xa4438747638d6a 0x1e1e09c85e08e1f 0x12123c4c1710909)))) (q (q (q (w 0x1dea3c5c17105aa 0xcda02fc00f00be 0x117c38743378272 0x1a2c140848088bf) (w 0xff61b083fc8e1f 0x49a3bdc78b0ba5 0xf1c2ad478d83ce 0xa243b480e88ab7)) (q (w 0x155c24384228ed3 0x76628c81d88aaf 0x1cca1d9c3b307e9 0x1e3e3ab85198af2) (w 0x1e4605281b9003d 0x6823c9c7570af1 0x78c14341fb83f6 0xeca143c2a10536))) (q (q (w 0x14441dd429b86a2 0xeee02785aa8767 0x114e22982d90c0d 0xfcc1f783ad0401) (w 0x1ec21682fe8a23 0x72422b45ab8586 0x72619986b109ce 0xaf2143c247050d)) (q (w 0xaf617482e5002a 0xaf615e854102ad 0x16c2718235098d 0x168417282e9002a) (w 0x2ec268401585aa 0xb0c17c405b8186 0x10b40c94235885a 0xcd42f683068327))))) (q (q (q (q (w 0x1ec2d5870d05f6 0x186412342e58586 0xbfc01d82f4848f 0x56231801485d3) (w 0xe6a199c0bb0df1 0x1864143433585b6 0x7ac029428781d2 0x115e25d85d080a7)) (q (w 0x118e29b84eb050d 0x5ba263c7930de5 0x904059416f82da 0x128c1df85af074e) (w 0x129a059c3bf0802 0x5a120c44704ea 0x3a200bc43b0866 0x121213ac0ed0022))) (q (q (w 0x2a20bac17505b6 0xe421dfc379040a 0xe8c0e4416382c6 0x17ac2c982b70846) (w 0x13b4275832f0b12 0x10242f280ed0c6a 0x994156432f85aa 0x19ac11642658266)) (q (w 0xa661298298855b 0xe4616a83570b6d 0x12721d1c30f0ea1 0xad420683930752) (w 0x108e2568694881b 0x1a6a223c3570e9d 0x97c2a944a7878a 0x139e0e2846689c7)))) (q (q (q (w 0x18cc2c486890301 0x7a4362415382a6 0x15061e483928303 0x181e10882530da5) (w 0xe62309c1390c25 0x12bc059439988fe 0x59401182f88167 0x193420b81b70636)) (q (w 0xbe6069838e8047 0xc6e2d985ff000d 0x71e20481c70dbd 0xc0aa850100b9) (w 0x165c0e64003800a 0x18342d84005884a 0x17d4110405d893a 0xec41fa41cd8c66))) (q (q (w 0x1b3a212c34d0443 0x5c433d405980b2 0x2a419d809e8a03 0x194c33880ec813f) (w 0x165e1ee83908677 0x16da1ccc3990929 0x1a822d9c3db068e 0x97c113460d878a)) (q (w 0x10ec24e42278182 0xb1417c463584c2 0x19c61e1838c85f3 0xe322a0c0cf0a81) (w 0xf241c6467b819a 0xc0c18283d48d13 0x1a8616487188d37 0x198204dc1d50135)))))) (q (q (q (q (q (w 0x33c34441d58daa 0x14663a385188cc3 0x37a358c5810b1d 0xd6c17546d58012) (w 0x1b7e1ae83f085d7 0x1a9a0b7c21502dd 0x1af22cfc12b0b3e 0x4242e446a783d6)) (q (w 0x17263b683f48213 0x132204dc3410135 0x1112025c0510096 0x6e40474341895a) (w 0x1af625d8762888b 0x9231bc2c30c6d 0x834054402581a6 0x13cc07746f3826a))) (q (q (w 0x1b5600686d48df3 0xf7a1ffc13107fd 0x4a404743df868e 0x1aaa38cc0a3014e) (w 0xca2355c5890bea 0x190420b40298052 0xe2c1e186d48653 0xdb417f4417871e)) (q (w 0x1d9c2644747857e 0x4c40c1474f8776 0xef41e283068307 0x117e25b845e8ea3) (w 0x1a52059c3e50165 0x84401946958976 0x16ce16885b28067 0x1462109c0bb0425)))) (q (q (q (w 0x154175451987ba 0x18ee31d865e85d7 0xe32301c25f0c05 0x30c01947638196) (w 0x131429686330caa 0xce11c852f0b32 0xefa32ac3bd0df5 0x55c28843bf8116)) (q (w 0x55e00384c909a2 0x8823b6c3bd0c15 0xf6c1ec83010402 0x33c07d42218e86) (w 0x6f4193844e87b7 0xc9e259870a837b 0x92612482150da5 0x17bc2f5867d046d))) (q (q (w 0x7ee10281fa8cfb 0x1cca32fc33f0cbd 0x9d4267452b8a56 0x1c2e1ee85e90ef2) (w 0x1a721ffc3c907fd 0x80c2e7469d87ce 0x1d0e1f286128407 0x1d12335c66b0b9d)) (q (w 0x9c42e7474586ea 0x6600c82ba8f27 0x5ba02cc3dd00b1 0x5c4019416f842e) (w 0x3040b086028067 0x84401941618422 0x1c5e09987168067 0x189a3cac3bd0c25))))) (q (q (q (q (w 0x35606a8627878a 0x8ca3cbc2dd05e9 0x9c435d860f0b4a 0x9c61e487628467) (w 0x17e22d2c323089d 0x14d22fcc48b07b2 0x8820a5c14b0c66 0x17d42a1453589a2)) (q (w 0x113a2a1c4330b12 0xf643bb47638376 0x16242fa822a8eef 0x36c368422b8866) (w 0x14f435f46d18b9e 0x95c27684f30bea 0x92614182488d7f 0x8de11b816f0475))) (q (q (w 0x8ee1e3855b080d 0xa0e347841d0d19 0x10cc355840d0a85 0x8b42e7440d8bea) (w 0x10761448606845b 0x1cda263c357098d 0x19f4275454384b2 0x13b436e82868ab7)) (q (w 0x36c2e742878a72 0xf641d686fe81b7 0x1d2c2ef864a875b 0x181e066822e8bbf) (w 0x173a162c2c508d1 0xa0c2e7426f84de 0x190e06786428507 0x192e097820d0e59)))) (q (q (q (w 0x1aae02880c301d5 0x16f40f1875909ed 0x16542c682a1038e 0x10cc206830b0a72) (w 0x90625d8240838f 0x173a0adc15b0b9d 0x98c2e7422f845e 0x9b613685ce84c7)) (q (w 0x37a118c2310b9d 0x35c2e740df8432 0x33606685ce81af 0x173a06ec0dd0b9d) (w 0x9a42e7415d82ba 0x57e0af85ce84d3 0x5a20b2c21902c9 0x8a42e741698432))) (q (q (w 0x9e613c85ce8453 0x173a305c60b0b9d 0x8fc2e746a58d4a 0x9ae13585ce847f) (w 0x67a346c68d0b9d 0x16a42e7419f8432 0x180630085ce8b53 0x173a307c60f0b9d)) (q (w 0x1b1c2e743cd879a 0x1a6634c85ce8d8f 0x173a1c3c3870b9d 0x18c42e740d181a2) (w 0x2e00585ce8c63 0x173a312c6250b9d 0xb1c2e7427b84f6 0x9f613e85ce858f))))))) (q (q (q (q (q (q (w 0x173a36ec75f0b9d 0x58c2e741938326 0xab615685ce82c7 0x8a33dc67b0b9d) (w 0x1b642e740238432 0x18b631685ce8db3 0x105a014c2190051 0x86436a44178432)) (q (w 0x1b563b685ce8433 0x173a06ac0d50b9d 0x13a42e742338466 0x173e30385ce89d3) (w 0x181e1e183d1060d 0x176a37fc0c30ed5 0x1574007472d8b5e 0x1d441c6455d80c6))) (q (q (w 0xedc1d781c68e6f 0xc2c2c685bd093a 0xe3a0e3c2590866 0x1cdc19581c7056a) (w 0x172c38985d70bb2 0x71e344872d0ba2 0xa3429384d90201 0x97c06082970e42)) (q (w 0xea409d85c5055a 0xd841fe845f080a 0x1c5c2e587370656 0x171c2ac81c7096e) (w 0x14e20e3c6270e5a 0x8c2156c5b109aa 0x3741c7426984d2 0xb2a1b0c6d9001e)))) (q (q (q (w 0x11fc32842cb81a6 0x1ae400d850287fb 0x10cc2fa85830456 0x34609b80d089ab) (w 0x136610882510da5 0x140e216815f083d 0x7e625a81f90555 0x1946214867305fd)) (q (w 0x3ea344c6ad0d45 0x33c38941098212 0xf7430d86748d47 0x97c156461b84be) (w 0x73429c4717876a 0x76c23541cd8d06 0xdac2e1830688d7 0x1bec1618655078a))) (q (q (w 0xbe439a800f00ce 0x1cb61b285c28d07 0x9e17b803f004d 0xe0407c809d0329) (w 0x1a6c18c8043008a 0x10b417285ab05f6 0x1cd4007868300ce 0xb0c35186fb05f2)) (q (w 0x172c30d85da807f 0xea40d3809d8baa 0x1aec2e842e5868a 0x11ac080824504a2) (w 0x15fc21884f90b46 0xf741f886d70b0a 0xd9434d85c503d6 0x172c2e682e50656))))) (q (q (q (q (w 0x1a941a285d50bb2 0x1a0c1d48713016e 0xfc16186a30df6 0x171409a802685cb) (w 0x1c5c2e8809d06ba 0x172c2e681a70bb6 0xbdc16e85d50bb2 0x19c341803f05ca)) (q (w 0xb0c3528735001e 0x1c4c05b82f90d46 0xbfa013c6fb0752 0x2dc04e403f891a) (w 0x1a8c35283070782 0xc641a283a90e26 0xfc1b183750df6 0xb0c39a82f90852))) (q (q (w 0x11041944027804e 0x97c19d403f87aa 0x50c2e385db0b96 0x11c21480270c92) (w 0xdd41b1803f0782 0xb0c17d82f50632 0x12fc3a2403f8852 0x1c4c010807c80cf)) (q (w 0x46c03384050276 0x15141ba80270586 0x843894067897e 0x2760c4816480fb) (w 0x11d42e084310e7d 0x594113818909ba 0xcfc03381ad0ba2 0xb7c177807d0d36)))) (q (q (q (w 0xea421482c308d2 0x172c01385c7007e 0x11d2033c5db0286 0xcfc23481ad013a) (w 0x11040d386730056 0xb0c033870d0e26 0xb0c20d803f0852 0x864389402b8852)) (q (w 0xb0c1c580270056 0xc1c1b187968057 0x1c4c065800e807f 0xf441e1803f00cf) (w 0xb0c214802b0df6 0x27403e8650813b 0xb0c01586fb0786 0x1f606d87128057))) (q (q (w 0xb0c01586d9001d 0xfc1b682e8813b 0xac16382c3013a 0x19dc3a5403f8852) (w 0x17542e285cd0b8e 0xd141bc864902be 0xe2c05b83a905d2 0xfc32a800f0e26)) (q (w 0xb0c01586d9058e 0x1c4a015c429004e 0x18c396403f8196 0x1bc0318066813b) (w 0x171c365873280cf 0xf242ea83a9004e 0x1dc2065c04700df 0x17842ea411b86ba)))))) (q (q (q (q (q (w 0x176405b811b02cb 0x19c06585c50056 0x32c1c980270b8e 0x1bc1c940cb8586) (w 0x2dc08d406f8586 0x32c1b585d500de 0x9c2e3802b0bb2 0xc1403385c5008e)) (q (w 0x1bc303872280df 0xb0401186488197 0x1d2a011c02b0586 0x7ac1ae846d0b4e) (w 0xbcc014843102ca 0x2dc2e382c30046 0x176400780690076 0x3643a980670b8a))) (q (q (w 0xac03786070c6e 0x8e01380cb01b6 0xb0c0118417060d 0x36400780db004e) (w 0x1bc30386370196 0x10c43a081cc8047 0x17342ae805d0b8a 0x94c179842d05e2)) (q (w 0xf441e985db0c9a 0xac2ec82c30752 0xb0c1c5803f0ba2 0xf74367402980fa) (w 0xd7402380270b8e 0x4bc2e2802b0bb2 0xa401181330baa 0x1cbc37f84ce8047)))) (q (q (q (w 0x179c08d85630bfa 0x37c055804707ba 0x13ac2f586330042 0x13b427a85850536) (w 0x172c060804701de 0x171c01585d90046 0x1c8a014c713004e 0x11c36580b70eea)) (q (w 0x145a01dc0270b8e 0xc040e1821503c2 0xaa42f882390a1a 0x13ac2f783ad02e2) (w 0x3bc27a85850536 0x9c2e380470076 0xac2ec80230b96 0x10b40af841a8077))) (q (q (w 0xb0c014803b0b9a 0x5c436180e48053 0x3c03185c503d6 0x176405b80210ea6) (w 0xac02380270b8e 0x17540158027038e 0x12dc20240218052 0x1be433a403b8ab2)) (q (w 0x9c2e380c1008e 0x176c12f838b0752 0x1b6401185cb0e76 0xa42ea82c30042) (w 0x8e1da86f08043 0xeec14d80b902ad 0xa6275857901d2 0xfe06d826f0459))))) (q (q (q (q (w 0xa402ec3dd0ef9 0x17640ba803f0b96 0x173401385c70056 0xd82014c0210c4a) (w 0xdac17b875105ba 0x1bec01082c30caa 0xa601485d5007f 0x18e0b882890d09)) (q (w 0x12241fa8351099d 0x14f41ec85ef0b02 0x7a42d886110a6e 0x914116406782e2) (w 0x5c4286804f00ce 0x1bec1d481e90f12 0xac2ec80290ba2 0x9c2e3803f0baa))) (q (q (w 0x176c12c84ee80cf 0x3c2e2872d034e 0x37406685df0b96 0xb0c03380b701b6) (w 0xea401f85d50042 0x7a401385c70df6 0xac2ec80290ba2 0x64c191864e8053)) (q (w 0xa42e6842d0a06 0x8401582c30df6 0x12ac14082968053 0x97c15685d1096e) (w 0x176c19e833f0182 0xf241e387510b96 0x10b42e686fb0752 0x19541b582ff05ee)))) (q (q (q (w 0xac2ec82c30baa 0xa401080270b8e 0x19e216864c807f 0x176c01f83dd0de1) (w 0x1d9c02d406f8752 0x1c04180407d81d2 0x1c2a03ec32b00fa 0x19c2e640ab8ac6)) (q (w 0x13d401482c300fa 0x171c01f87330b0a 0x1bb2033c02b004e 0x1f621c849508fe) (w 0x1ccc2bd85f500ce 0x97c2e5860707a2 0xfc01585d900de 0x19e1d480290bb6))) (q (q (w 0x179c2db80490ee5 0x9d429a404987ba 0x1732037c4f30b02 0x3c02480d9005e) (w 0x1c0c018800105b6 0xfc01585d90bb6 0x19c31b80270b8e 0x16dc00887728003)) (q (w 0x461ee85e70bc6 0x892017c3b100f9 0x133c06182750d82 0x1bc2df8011005e) (w 0xf7411385cb0002 0x84c01585d90e06 0x176c01385c7007e 0xcd403740498052))))))))) (q (q (q (q (q (q (q (q (w 0x148429385eb00cf 0xac2ec82130092 0x9c2e380290bb6 0x19a024c03f07ba) (w 0x1424295406789a6 0xf742ed82db0002 0xd1411a4001807e 0x30c0a487710b9a)) (q (w 0x400884c9059e 0x19c2df802f0aaa 0x1c0c1ee80290042 0xac2ec85db0552) (w 0x12401385c7007e 0x9c2e380290666 0xba000c03f07ba 0x461ee85ad0bee))) (q (q (w 0x1dba017c0c30bc5 0xbc1678235068a 0xa401f80c30042 0x1742017c0270b8e) (w 0x13c0a481810eca 0x30c1e9802f0b9a 0x4014802b0bb2 0x1442017c0270b8e)) (q (w 0x92c0ed85850a2e 0x45436284f504b6 0x173402781490776 0x1822024c5c70186) (w 0x181411185d1048a 0x8d41678395090e 0xfbc1f983a9068a 0x13d431985eb0b0a)))) (q (q (q (w 0xfc01084ed09d6 0x9c2e380010052 0x172c02480c30e0e 0xa401f85c7005e) (w 0xf74013802b0bb2 0x16143994021807e 0x172c06080e909ea 0xfc00083a907a6)) (q (w 0xbe01385c70052 0xf4c07480b70e45 0x9c2e384eb0002 0x438385ca8003) (w 0x13ac01385c70052 0x1c8c05b87708003 0x17a43bc84cf06a2 0x84017877707ba))) (q (q (w 0x17ac01585d9007e 0x601385c70002 0x1362010c4b30e21 0x187c183402f8512) (w 0x1ad4059845f007f 0x9143c040498c42 0x13e25e83c70946 0x13a037c3c70c5d)) (q (w 0x13e1e3838d016e 0x171a03ec6f50ba5 0xf1c19b804f809e 0x156438440b3897a) (w 0x1af425e828f0682 0x17a065c3c70482 0x11140fb85af0192 0x101c165872b06fe))))) (q (q (q (q (w 0x99c13b86b50476 0x13c09c83c700de 0x12425e80b30196 0x1243c986208093) (w 0x7c04c81a08093 0x17bc2ab401f8606 0x9142ee85370bd6 0x13e02485d10c42)) (q (w 0x16bc12280b70aed 0x9141bb405f8c42 0x2ce14585fe80df 0x32e25085b90945) (w 0x1aea06cc1970b99 0x37e3c9860f0646 0x382072c15f0b99 0x19fc01b80f50c02))) (q (q (w 0xda43c840ef8272 0x59c1c7831f0c82 0x74c06886d50d32 0x9bc33581f70d1a) (w 0x4e413e826304da 0x9401b807e81a3 0x344012c139091e 0x3bc012407f81de)) (q (w 0xfdc00f8306804b 0x1ac166860b0d42 0xa9c012848f0daa 0x98c136826f00fe) (w 0x7e077813904fa 0xdc07a800b01c1 0x1754077801f0272 0x172c1ee80228017)))) (q (q (q (w 0x1e4c2ed826f048a 0x1732005c00b04fa 0x18ac005401f80ca 0x8e2b7849e8017) (w 0x9612f83b50939 0xde25a828f055d 0x1732032c3bd0e85 0x2c2e3406b885e)) (q (w 0x3461b9864a80ff 0x17e2077c29103f1 0x5240a241158756 0x5160fe85cc8237) (w 0x17320a4c1ff0b99 0x7c42e6415782b6 0x57e10385cc82b7 0x17320b2c2090b99))) (q (q (w 0x82c2e641818856 0x64e0fa85cc8313 0x17320cbc1f30b99 0x1d42e6418b8316) (w 0x1e603c85cc80eb 0x173203dc07b0b99 0x1b42e6407180e2 0x18603085cc80db)) (q (w 0x1732034c0690b99 0x5dc2e6415d82ba 0x1ce03985cc82ef 0x17320c7c18f0b99) (w 0x6542e6418d831a 0x6460c885cc832b 0x83a0b3c17b02cd 0x1ac17d417b82f6)))))) (q (q (q (q (q (w 0x5cc00241ad80f6 0x3ac0098224800b 0x2416240138186 0x1ec03582fc8013) (w 0x110c164841e8387 0x17143c28690839b 0xf5c2f241db8ba6 0x2a401a80a483c3)) (q (w 0x7bc21c834e806b 0x6642ba851f0772 0x1cc3a940a58a2e 0x7be29c85b080e7) (w 0x3dc07a80750281 0x5260a480d881eb 0x10420f8c2e30095 0x126a0f9c43f029e))) (q (q (w 0x16242fa8411043e 0x18fa0fac48308fe 0xf740d441f782ca 0x3be0cf80ee83f3) (w 0xa0a0bdc1d102f5 0x4e4159419f8276 0x19434e830683a3 0xc1a032c1390c1a)) (q (w 0xef41b541fd86ce 0x129c2ac84050802 0x12ac1f2803e83ff 0x1c4007403f8042) (w 0x6dc06c401f803e 0x25c18340718362 0x113401a80a7011a 0x25e1698454806b)))) (q (q (q (w 0x1272053c1570291 0x4220a4c5550872 0x73a084c07b025a 0x56c132415782be) (w 0x4fa0adc1330562 0x132c23c86a906f2 0x12d4101866b08b6 0x9b413787930016)) (q (w 0x80e1ee8666839f 0x8c2103c4490e79 0x144a06bc0d70d5e 0x82611b828b051a) (w 0x1ada105c4af0799 0x1b4007420f849a 0x6040c8406180c2 0x4bc18e406d81ca))) (q (q (w 0x34e069800e8427 0x856035807b0e8d 0x175a0fbc4bb03ed 0x22400742198302) (w 0x184098809f006a 0x2a40468306806b 0x184098844d006a 0x18622b8324806b)) (q (w 0x17cc126828d09ed 0x226180805b0f02 0x22402d825d0f01 0x3443c240898602) (w 0x154c2eb408d808e 0x110439881a68153 0x115c0b280610302 0x57c0c64061852a))))) (q (q (q (q (w 0x4c60d3824081a3 0x167a10fc02b0bad 0x1e412a4223896a 0xc343b083a2844b) (w 0xd5c02c42278626 0x8d600d82ba80b3 0xea430482450f05 0x17a211bc6f70b96)) (q (w 0x8dc32e85790bd6 0x176c02485d505aa 0x171c2e985d10bb2 0x22c3c280ec846f) (w 0x14c405b812109e6 0xa3c2ff829704e6 0x17ac37a42398502 0x16a11dc7210a42))) (q (q (w 0x15d41cd823b04fe 0x13941dc82d10692 0x714052405b8f06 0x296175846708da) (w 0x89a0e2c4d30731 0x139409982390902 0x12dc2e987830b96 0x292113c3a90baa)) (q (w 0xc3c18683a30a9a 0x93412e849309ca 0xe741f1822704be 0x174c3c582d50ba2) (w 0x176411b83dd07ae 0x115424e40a58b8e 0x114434585b5041e 0xf2409982390956)))) (q (q (q (w 0xf841f187830b96 0x174c16a848502e6 0xf742ea84b707ae 0x17442e385d9046e) (w 0x57c1bf420f814a 0x712113c725055e 0x17fc33e85310b6a 0x115418482270502)) (q (w 0x100c1f083e30abe 0x9742e585150266 0x83c122825f049a 0xf742ea84b7014a) (w 0x1e2c11b85d107ae 0x176416a848502e6 0xe8402d40a58ba6 0x5c24e84970746))) (q (q (w 0xabc12287210176 0x4bc1c885d5096e 0x76c14085cb02be 0x17d42a785ff0c06) (w 0x15942b3853309ba 0x1744052807d0ad6 0x1e2c10882d5046e 0x174c2ec85c702ea)) (q (w 0x16143ba8608802f 0x3a429184f5048a 0x1242e585d50182 0x8442e885db0dee) (w 0x1c0c154808880b7 0x2960ba805b0022 0x2dc3c0825f0b95 0x12dc0ff81c70266))))))) (q (q (q (q (q (q (w 0x17442ec80a50baa 0x5e2e3801700b6 0x16240a982bb0d3d 0xaa421980e909da) (w 0x19c2c7830a814b 0x10cc05280bb0032 0x165c2ec40198552 0xa82052c5d300cf)) (q (w 0x86c1f986fd08ca 0x15442bc80e9043a 0x17ac29f84f50b12 0xe7c3bb856b0aca) (w 0xaa420483b30742 0x137400941c58bf6 0xe142c284cf09ea 0x1b9c1f784870706))) (q (q (w 0x1382009c1c50a56 0x3b413a87790dd6 0x143c2f585a30cb2 0x15fc21082db09ea) (w 0x19b42db85850af2 0x4c21a83510b5a 0x175c17085d907ba 0x62009c0a50002)) (q (w 0x94c1ee86f10762 0x175c0098433022a 0x176405282e10002 0x176a009c0170b8e) (w 0x5c02f8019883a 0x1712009c0130baa 0x17640eb81ed006a 0x19f432d8720802f)))) (q (q (q (w 0x3ac27684eb0c66 0x17e38385c6806b 0x50c0a782190321 0x1b842ed825d0ca6) (w 0x5cc02380bb0dee 0x179c07486ab02d6 0x171c10880b30cca 0x17440b282d507ba)) (q (w 0x1d2402f85cb0026 0x15ac29984f509ba 0x174c1ee85c700fa 0x10f4061815280bf) (w 0x7cc16c80890dc2 0x16842b1877902e6 0x164c0d480b30bd2 0x13ac2c485ef0bd6))) (q (q (w 0x102410883dd09da 0x7d41a9861c8113 0xe5c1d8843d09c2 0x17ac2c980ab0b42) (w 0x2ec13a80ed07ba 0x1382061c08901d2 0x2ac19a83b10b3a 0x2ae13a80ed07ba)) (q (w 0x1b8412e814f0ca5 0x14cc05985ff051a 0x14842bc80ab0ad6 0x3a413a80bb0186) (w 0xac2eb805b0112 0xb842e380130422 0xcc2eb405b80be 0x17c2e380130056))))) (q (q (q (q (w 0x153c173403380b6 0x3b401a84f1016e 0x100c0c183450f0a 0xb5400983c9097e) (w 0x5842e581330ba6 0x17442e380490bb6 0x78201ac0330baa 0x4c01a8559011a)) (q (w 0x5842e585d305aa 0xcc2ea80490bb6 0x17440b285c70ba2 0x172a01ac77b0026) (w 0x171c00981610826 0xcc2ea80490bb6 0x1e02019c0350ba2 0x171c060803304a2))) (q (q (w 0x1ac11240358b96 0xf4c03786c880b7 0x6401a80330026 0x10dc37040138066) (w 0xa2c1c782b50616 0x2dc05e80c50cae 0x15ec27c85890202 0x8c1d483f10b0a)) (q (w 0x4c09a85c506ba 0x176c37b85cb0422 0x164c1a584530bde 0x662ec85d70812) (w 0x112c39282910d69 0x8c0d383cf035e 0x2c4344800f0086 0xce2ed800101f2)))) (q (q (q (w 0x17141d485790dbd 0xcc09a80230032 0xf7400085d90c2a 0x17442ed80a500f6) (w 0x17bc28040198026 0x42eb86870a42 0x72200cc019014a 0x159c2db8599069a)) (q (w 0x1f42d982d5075a 0x4c40b440238ba6 0x1ac34b80d90012 0x175c2e5802300f6) (w 0x59403081f707ba 0x115c23085d10026 0x8440b88426806b 0xac1ee807c8087))) (q (q (w 0x14c43bf84d30bae 0xd437b85cb0a02 0x662e885db0032 0x17d42f586e50931) (w 0x17e0e5857b0af2 0xed4012835d0dc5 0x4ac09a85cb0b8a 0x2842e2406f8026)) (q (w 0xfc436f8081068a 0x16fc27c85810c7a 0xf41da80250b82 0x2dc06780e10b96) (w 0x1bc07d80f90162 0x42eb843307ba 0x1764052807b0026 0x9600980190ba2)))))) (q (q (q (q (q (w 0x1bcc15881b9051d 0xd642e281350d1e 0x17ac2bc83ed068a 0x12d42e9816500fa) (w 0x15e42f5807c807b 0x17141ac83ed00df 0x4c1da803d00ea 0x88a01ec3dd0ba6)) (q (w 0xf42e5808182ca 0x4ac1ed403d8026 0x6b41c483a68113 0x104022810501ee) (w 0xaac2548179001a 0x67403881b308e6 0x854183800902d2 0x1ec06c81950002))) (q (q (w 0x12d403581650d2e 0xf4009808101de 0x6424885d1004a 0xb54334807c8013) (w 0x2242e5400d8ba6 0x174c1ee805f076a 0x32012c0130bb2 0x17441ee8025008e)) (q (w 0x2a2006c5d90032 0x642ec800d0002 0xb54021400d8012 0x1a1c10f40198ba6) (w 0xf7400c877d0a42 0x84a004c009001a 0x68405a81d3060a 0x55c04580f10486)))) (q (q (q (w 0x36095807502be 0x176c05280190069 0x13f40488122804b 0x80c2d9858509ee) (w 0x48407e800d0b8a 0xeac1d880cf023a 0x4ac1f485d30752 0x72a006c3dd0bb2)) (q (w 0x9142e8800d00de 0x172c12e824d0ba6 0x4c004802504be 0x46a006c5d907ba) (w 0x7ac0c3818502da 0x135c006403d80ae 0x202006c3dd0ba6 0x97c2e5800d0032))) (q (q (w 0x242e88013004a 0x14c42c086de801b 0x4d4140823d0b8a 0x63401982ab02d6) (w 0x18241d485d900f6 0x406581b1036e 0x17442ed84b10d76 0x1aec21882110526)) (q (w 0x4c2ed80010bae 0x3400482450ba2 0x1ec1ed401987ba 0x172c095800d004b) (w 0x1744004801904be 0x18e42eb40338026 0x642ec800d0002 0x176c01a80198066))))) (q (q (q (q (w 0x1aec21882928067 0x176c34a85d70066 0x6400482450ba2 0x31c36685008067) (w 0x4c04080010bae 0x97c126825d0b96 0x2400680190066 0x32406940098ba2)) (q (w 0x660178008801b 0xce2ec84c70ba5 0x91431140358012 0x22020c3d30d92) (w 0x84402085db083a 0x2400c85cb006a 0x1294377811e8033 0x33c12280fd07a6))) (q (q (w 0x172c369871b0bb6 0xf740178289083a 0x400482110026 0x1042ed40018032) (w 0x4017841d0b96 0x632000c0090422 0x324006801f0d26 0x77437480048013)) (q (w 0x11f421c84550122 0x1635c8499093a 0xad400285290b75 0x24247838f008e) (w 0x68c0a281d10366 0x1c942e28281051e 0xea41de8751089a 0xf841f186130e52)))) (q (q (q (w 0x174c25b813907ae 0x1242ed825f0026 0x362e880010baa 0x74400481b3051d) (w 0x1562004c1390e9a 0x4e420384010e4e 0x4c00085d50ba2 0x126424580048033)) (q (w 0x24c21c851a800b 0x142e085bd09fa 0x514004838f056a 0x1714140828f0346) (w 0xec1a2844d0e4a 0xef43a883c50656 0x12dc00680190752 0x176c12f85d90272))) (q (q (w 0x42ea85d10092 0x12dc0ff40058026 0x4c09c80050013 0x172c00085d50ba2) (w 0x3633085d4800b 0x1200cc145051d 0x160098001001a 0x361f081030a39)) (q (w 0x1400fc4bf00c9 0x174400085d50026 0x1401785ca800b 0x101c18b8558806b) (w 0x19c400b40418802 0x12bc2ed829904e2 0xa242f785370082 0xf242a080cf0ada)))))))) (q (q (q (q (q (q (q (w 0x175401a812d000a 0x1200bc0130002 0x12cc0204005805e 0x172c09683c90a82) (w 0x42ea8013000a 0xdc43c34005802e 0x12ac19c8750802f 0x12dc09c8613080a)) (q (w 0x5e1e28016806b 0x1061e480410a81 0x5c2e240438b96 0x2bc01a803d0ab2) (w 0xa0414585ef098a 0xa5c29085250a4e 0x84400280130e42 0x175402485db04be))) (q (q (w 0x153c089403d8002 0xe3c2ff82b50a5e 0x1a842ac80350502 0x7ac1ad850b0bae) (w 0x97c00285c500ae 0xf405b80490bb6 0x176400085d50026 0x1e5422640358ba6)) (q (w 0x4e400b803b0ab2 0x5c01a8042802f 0x175425b80130272 0xbc2e840178002) (w 0x19842e54017802e 0x42ea8013002e 0x4dc3c685c4802f 0x1400085d50026)))) (q (q (q (w 0x15641bd85c4805f 0xbc093860d03ce 0x7c2e884b3000a 0x7e00980010baa) (w 0x7c2e5812d0081 0x42ea80130966 0x15641bd4017802e 0x7e09b84b30c1a)) (q (w 0x1a0c2eb402f8b8a 0x1242e8403589c6 0x1984009403b8bb6 0x7ba01ec0010baa) (w 0x17442eb82510296 0x1402483c70d06 0x4c00085d5002e 0x176a020c5cb0bb2))) (q (q (w 0x142e58041006a 0x5c00980010baa 0x174201ac03d0bb2 0x172c00281390f1a) (w 0x7fc00085d50026 0x175400b80350966 0xd4009802f0002 0x1c12002c0010baa)) (q (w 0x14096875b0796 0x175400b80350966 0xc1a000c0130002 0x15f2002c70d013a) (w 0x19f2009c3b1069a 0xba416f40178e1e 0xdbc0fe402f85ea 0xc9c36d8750806b))))) (q (q (q (q (w 0x181a015c06b0056 0x22c1028121013e 0x3940c08418807b 0x39411740418002) (w 0x1e3a021c0010c56 0xca022c7390752 0x1752019c045004e 0x431580330b5e)) (q (w 0x400585db0ba2 0x116000827a8067 0xa42e9804100cd 0x118a020c5db0002) (w 0x6fc16a8175002e 0x9ac2e585d90ab2 0x12bc1058739040e 0x1042ea83c70c42))) (q (q (w 0xcc2e380290ba6 0x10600085d10bb6 0x15e00080290ef5 0x10202fc0590bb1) (w 0xea4307404180ae 0x176405b83570b92 0x174c07280610462 0x1242ea87930052)) (q (w 0x1e4c21140578002 0x175402b805f0002 0xa42e980410092 0x401985c70bb6) (w 0xf7c0ec829e8067 0x14dc2bc85ad050a 0x17543ab83dd0e06 0x150c2e540418512)))) (q (q (q (w 0x7c22683ff0bb2 0x2c2e887150b8a 0x14ea024c0010daa 0x12429b85ef02e2) (w 0x10435085590512 0x9c2e9800b0ba2 0x10c000862b0066 0x425b819e804f)) (q (w 0xe0c1d7800c8083 0x9e01385c6801b 0x1b2021c0010da1 0x402387850312) (w 0xb5c02880068093 0xf742f38769015a 0x1462ea85d30002 0x3b400986bf09ed))) (q (q (w 0x12140b581730092 0xb542d987030492 0xb5402883b50ba6 0x174c01380330bb2) (w 0x4e00085d50052 0x15242bc84250579 0xb541c883d7002e 0x4c23084c106ae)) (q (w 0xcc248840b052a 0x42ea80290ba6 0x5e00085ce8027 0x58c06c8039031d) (w 0x39400b818102ca 0x12c0a440178002 0x17d411880ed048a 0x15ec05b80b909ea)))))) (q (q (q (q (q (w 0x1c0c2d985c90b0a 0x5c2ec83570cba 0x174402185cb076a 0x39401985d50026) (w 0x401380290ba6 0xa242ad871e8027 0xf242ac81830b8a 0x19f432240398ba6)) (q (w 0xb5401c81df0087 0x9c01480330ba6 0x60407281cd0512 0x7c201cc0010026) (w 0x3a4289831b0ad2 0x13ac12b80ed04ea 0xb54124867d0086 0x5d401982890093))) (q (q (w 0x9c16a848502e6 0x12e00080290ba6 0xe0c2c98097092d 0x45c275847f0906) (w 0x96416a824901d2 0x10ec08684da80a3 0x14540ac81e30c6a 0x14405f86190a0a)) (q (w 0x12c12c82870bea 0x5d416a848502e6 0x176401485d30816 0x9c01980390492) (w 0x11c06840338002 0x13ac2a480ed03b6 0x11441eb87548073 0x19f4345807d0502)))) (q (q (q (w 0x12140b580390bd6 0x5c2ec85d305aa 0xa400980330ba2 0x1e2c000802701ca) (w 0x4e00080290ba6 0x5e00083c909d1 0x15e2013c5ef0ae5 0x8b2014c73303f2)) (q (w 0x411840338002 0x12e00080da8073 0x372028c0010199 0x40aa40578002) (w 0x186000822880bf 0x9e2032c0010f25 0x430540678002 0x1be000862a80db))) (q (q (w 0x1a92038c0010cd5 0x411f40758002 0x226000826a8103 0x183a045c0010b51) (w 0x4003408d8002 0x24600086c6800f 0xe1a049c0010d31 0x431840978002)) (q (w 0x1fe000807e813b 0x9f204fc0010db9 0x433d40a18002 0x2a6000862c814b) (w 0x352001c0010005 0x411940ab8002 0x2c600086d4815f 0x1352059c00104dd))))) (q (q (q (q (w 0x413440b58002 0x2e000800a8177 0x57205ec00101bd 0x408440bf8002) (w 0x30e00081ce8183 0x35a053c001014d 0x410540c58002 0x31e05980328003)) (q (w 0x4cc0ad80190565 0x3a00cc4b70166 0xaaa028c05100ae 0x32603281650976) (w 0x3c02b80bf0071 0x15e02580c6801f 0x1092007c0a9001d 0x175a054c2b70d62))) (q (q (w 0x197c18340bf8026 0x1a42378194818f 0x22404f800f094a 0x29403940cb80d6) (w 0x1ac0658193032a 0x5cc12380e880e7 0x1214021817509d6 0x16ba021c2d50cfa)) (q (w 0xf1c03640a580a2 0x2940bb80728197 0x59a039c4b9013e 0x4840628039036a) (w 0x252062c0130096 0x18a4016813d011e 0x174c1ba85ed014a 0x13c04f8097013a)))) (q (q (q (w 0x1172016c4b9078e 0x4c03882a50ec6 0x23e06381c280e3 0x1bc03d83fb00d9) (w 0x1ce1e38072812b 0x2c40558095011d 0x23e009806b06ea 0x17a04ac07f0ba1)) (q (w 0x31204bc19909fe 0x31605983c90266 0x1b2017c2bf005d 0x62434b80c7834e) (w 0x1ac03d80fb0282 0x17542e583dd0046 0x1bc0658045095a 0x2fc14a85c70bb2))) (q (q (w 0x26438c40238bb6 0x31c18183650133 0x2840448067032e 0x3ec07a81410d5a) (w 0x17542cb85d300f6 0x16bc022806f052a 0x176c01185c700de 0x1da429b810e8047)) (q (w 0xa241ee85190eae 0x11403985d4808b 0x19e256809d0b96 0x13ac0568275000d) (w 0xf7402287570ed2 0x8c039c175008b 0x6340cb813c8113 0x27c030806902ee))))))) (q (q (q (q (q (q (w 0x12bc052800103fe 0x17541e38621038e 0x38c14a80670112 0x1752000c5db0046) (w 0x13c022c175008a 0x8c2ed80010ba6 0x26c0de80a28003 0x16c0c4863b08f6)) (q (w 0xdd4035813d00f2 0x96432340238026 0x1b408c8032809f 0x752012c04b004a) (w 0xc82019c5d90866 0x4c3b181bb0b4a 0x18622c86b280b7 0x19e20685390d01))) (q (q (w 0x11c423b818b0125 0x2c4259803500c2 0x942e340358b8e 0xed41fe86ec804b) (w 0x41ee80250b96 0x171412c8066804b 0x23c09b85cb0bb2 0xa2401285d50182)) (q (w 0x124405f806f01f6 0x962e3807b0002 0x2a403e86170391 0xf742cb87030b66) (w 0x2fc00085d30812 0x541884061804a 0x15942ca8681053a 0x176420685390a96)))) (q (q (q (w 0x16c12c8289006a 0x175433085cb0142 0x1244204806f00c2 0x942e985c70002) (w 0x15640154015817e 0x960258627038e 0x8c2ac82bf05d1 0xdd4015806b03fe)) (q (w 0xa5414480330966 0x124401285cb04b2 0x124401280448047 0x9600a80e30002) (w 0x38c02780230ba9 0x405f80250b96 0x10c0244023802a 0xb54242817302ea))) (q (q (w 0x174c00a80010512 0x8d437e40018046 0x56219869f08a6 0xaac03480a7051d) (w 0x59403580c3001e 0x17642e885d3096a 0x1409f40238002 0x234007844b0712)) (q (w 0x27403280af017a 0x25407186150bb6 0x1600980010ba2 0x9600080570ba1) (w 0x13d40ee800301cd 0x2dc2c2866f0986 0xe411082010062 0x91427f8507001e))))) (q (q (q (q (w 0x6c0a1805f012e 0x160c35c8635093a 0x4541da85f50456 0xed439940038866) (w 0x3c001857a801f 0x174c00280250b96 0x8c23085d7012a 0xe00983e90002)) (q (w 0x722002c0910191 0x15e415b83ed068e 0x17ac2c4800d0b32 0xf742f485650ace) (w 0xed42eb840905aa 0x172c00285db0026 0x42e885d900ae 0x168c27380b4801f))) (q (q (w 0x19bc2bd857f034a 0x8e2198447076a 0x18542ed80650115 0x4c00080258ba2) (w 0x174402b85cb0046 0x3c23083570bae 0xe00980010006 0xdd42ac83e7005d)) (q (w 0x1744002802b00d6 0x1e1419740058002 0x10401d80050ba6 0x2542e885d90baa) (w 0x4c00180010bae 0x17d431a80b4800b 0x21c1aa8314801f 0x3a011c439076e)))) (q (q (q (w 0x162400a834b076e 0xea41c5402b8812 0xa3411e402f856a 0xbc007875d02e6) (w 0x1a7c015859b0a66 0x342fa85890866 0x3e15a838a801b 0x3c011402b8d3e)) (q (w 0x16f431a86b909ee 0x114c015858d0b16 0xdf41d285be801f 0xe0c245810307c2) (w 0xce12783ea8057 0x3c1fc85c30ea1 0x175c15a802f0056 0x3e00985950ba6))) (q (q (w 0x21426880ff0221 0xbe27b830104c2 0xba015c3af0055 0x13e42de80230066) (w 0x1a7c2c8858d0b16 0xac0188433001e 0x4c2eb859508a6 0x1a7c15c8014801f)) (q (w 0x8c0a884f6802b 0x6aa00ec083003a 0x6c27b826103ca 0x16f4019801d0572) (w 0x542c8858d0b16 0xd2c0078083009a 0x1024006859508a6 0x2dc02085c50866)))))) (q (q (q (q (q (w 0x11840e3805100d2 0x24015809501c6 0x174400c85cb0ba6 0x400185d50076) (w 0x3600980050bae 0x171402a835b0cf1 0x561c284cc801f 0x1754020800f0019)) (q (w 0xc00280950ba2 0x12b42ec40018002 0x42c3994003813a 0x160429b81250bba) (w 0xf7429885ef09f6 0x17442e582890a76 0x42ea807f02e2 0x18a001c5db0006))) (q (q (w 0x262002c00103ce 0x59c05d81a103f6 0x1dc1df80f30d5a 0xc1c00285c50252) (w 0x174c33886430ce6 0x4c000804b012a 0x172a002c5d90b8e 0x142ea8095009e)) (q (w 0x18c00040038006 0x11dc0bd8342800b 0x66c03a844f05da 0x7c01084590db6) (w 0xf9c1b5800b0966 0x405880ab060e 0x176403785af0026 0xfa001c0030ba6)))) (q (q (q (w 0x171a005c4510502 0x3603980038006 0x4bc106803d006d 0x137c07685c5008e) (w 0x3e00080b30096 0x3c00cc77d09d5 0xa2007c00107ba 0x176c04683a902e2)) (q (w 0x161a00dc0010ba2 0x10fc0a386fd0efa 0x7600980010bae 0x704196840f06bd) (w 0xe6c1cb83ed0906 0x14c42c484d30b02 0xf7400e82090a5a 0x4c00085d70ac2))) (q (q (w 0x13442a3801b076a 0x9d407480b90e9e 0x3c2e584df0ece 0x3e00080030ba2) (w 0x3c275805d0001 0x362ea85d9001a 0xc9c3a880810041 0x13aa007c6270ab2)) (q (w 0x3c05b80e90e3a 0x38c00b802d0512 0x414a800d0006 0x6dc01c400f8bb2) (w 0x1c414782a308ee 0xc9c3a8802108b2 0x7fc1ba86270ab2 0x2c2b840178966))))) (q (q (w 0x1d2c27585ef004e 0x17140b88017016e 0xec2e884910276 0x3c2ec84b303fe) (w 0x174c000800d0006 0x2e3bd80008007 0x12001c00305c2 0x16001800103d2)) (w 0x1184012400d812a 0x3e00980050006 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,40),(1,112),(2,65),(3,126112335646474244),(4,123708548587680),(5,200),(6,24),(7,124),(8,68727060832333),(9,229),(10,1860014135841030163),(12,18858360873),(40,1220742),(41,10920981420936351916049),(44,508960089106096153),(98,123708011421737),(131,4612235516962065334301),(138,68726725288027),(166,10920927381589449711621),(183,229707773003489284),(227,1080987619117170836),(260,1783595879694147588),(314,18790686725),(349,3320765255824928448516),(408,1657386792527716400),(522,13134644792563807584292),(610,3481897),(612,218254266122244),(708,3416421),(721,3481969),(759,3383607),(817,51682549841958),(851,10920981420936486133777),(886,6510313554),(933,1261030437329993745),(947,153934379556871),(956,22952001555)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2742534,get4 s2742534 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2742534 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x168c19882bb0829 0x159c0bf817d0b12 0xe143bc86630aca 0x9d40748007042e) (w 0xc21980ed0ece 0x4408a80190002 0x4001843307ba 0x1e009800d0bae)) (q (w 0xf74376847f020d 0x175c2198007076a 0x4c00780030baa 0x3402c85d4800f) (w 0x1e0008003000e 0x5bc10480150991 0x14c353814d028e 0x13ac27885ef098a))) (q (w 0x171401881eb0e96 0x71c09d80b700a2 0x3142e585d70012 0x38c00380050ba2) (w 0x40018461001a 0xb0026 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h28 h44 h52 h58 h59 h63 h64 h79 h92 h106 h108 h122 h123 h127 h188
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
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u127 (R u123 (R u121 Z3026 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3036 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3037 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3038 121) 123) 127)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3978 u60 60) u79 79) u124 124)
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u27 := (R (R (R Z4062 u60 60) u91 91) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u43 := (R (R (R Z4130 u60 60) u107 107) u124 124)
  have u51 := (R (R (R Z4151 u60 60) u115 115) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have u11 := (R u43 (R u27 (R u15 Z531 15) 27) 43)
  have good : Claims4 f s2742534 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1222,(R Z2484 u108 108),(R u1 Z3 1)⟩,⟨Z247,Z1553,(R u57 Z2925 57),Z247⟩,⟨(R u15 Z621 15),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3489,(R u15 Z621 15)⟩,⟨(R (R Z1011 u28 28) u52 52),Z2061,Z3762,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1310 u28 28) u58 58),(R u51 Z2613 51),(R u65 Z63 65)⟩,⟨Z401,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z3206 u122 122) u125 125),Z401⟩,⟨Z723,(R u101 Z1937 101),Z3563,Z723⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u37 Z2284 37),Z3828,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1481 85),Z2790,(R u65 Z128 65)⟩,⟨Z471,Z1750,(R Z3316 u124 124),Z471⟩,⟨(R Z827 u79 79),(R u101 Z2000 101),Z3620,(R Z827 u79 79)⟩,⟨(R u21 Z1130 21),(R u106 Z2361 106),Z3879,(R u21 Z1130 21)⟩⟩,⟨⟨Z173,Z1520,Z2859,Z173⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1818,Z3351,(R (R (R Z564 u79 79) u91 91) u107 107)⟩,⟨Z925,Z2042,Z3691,Z925⟩,⟨Z1195,(R u43 (R u15 Z2395 15) 43),Z1195,Z1195⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1226,(R u57 (R u51 Z2490 51) 57),(R u65 Z19 65)⟩,⟨Z284,(R u27 (R u15 Z1559 15) 27),(R (R (R u57 Z2929 57) u58 58) u59 59),Z284⟩,⟨Z671,Z1905,Z3508,Z671⟩,⟨Z1027,(R u106 Z2161 106),Z3776,Z1027⟩⟩,⟨⟨(R u65 Z67 65),Z1331,Z2685,(R u65 Z67 65)⟩,⟨Z405,(R Z1653 u92 92),(R u127 Z3257 127),Z405⟩,⟨Z814,Z1957,Z3570,Z814⟩,⟨(R u21 Z1080 21),Z2329,Z3835,(R u21 Z1080 21)⟩⟩,⟨⟨Z149,Z1504,Z2796,Z149⟩,⟨(R u106 Z489 106),(R u106 Z1755 106),Z3321,(R u106 Z489 106)⟩,⟨Z897,Z2017,Z3652,Z897⟩,⟨(R u21 Z1142 21),(R u106 Z2368 106),Z3944,(R u21 Z1142 21)⟩⟩,⟨⟨Z177,Z1532,(R (R Z2881 u52 52) u64 64),Z177⟩,⟨(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44),(R (R Z1843 u44 44) u52 52),Z3417,(R (R (R (R Z588 u11 11) u16 16) u28 28) u44 44)⟩,⟨(R Z934 u81 81),Z2046,Z3722,(R Z934 u81 81)⟩,⟨Z1200,Z2435,Z1200,Z1200⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u57 (R u27 Z1239 27) 57),(R (R Z2563 u52 52) u58 58),(R u1 Z37 1)⟩,⟨(R u15 Z308 15),(R u127 Z1588 127),Z3158,(R u15 Z308 15)⟩,⟨(R Z692 u16 16),(R u37 Z1911 37),Z3517,(R Z692 u16 16)⟩,⟨Z1038,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3783,Z1038⟩⟩,⟨⟨Z88,(R (R Z1339 u89 89) u122 122),Z2753,Z88⟩,⟨(R u65 Z434 65),(R Z1657 u92 92),(R u127 Z3294 127),(R u65 Z434 65)⟩,⟨Z818,(R u37 Z1961 37),Z3578,Z818⟩,⟨(R u85 Z1106 85),Z2343,Z3866,(R u85 Z1106 85)⟩⟩,⟨⟨Z156,Z1512,Z2806,Z156⟩,⟨Z499,(R u43 Z1770 43),Z3327,Z499⟩,⟨Z902,Z2025,Z3661,Z902⟩,⟨(R u85 Z1158 85),(R u106 Z2373 106),(R (R Z4076 u60 60) u124 124),(R u85 Z1158 85)⟩⟩,⟨⟨Z181,Z1539,Z2906,Z181⟩,⟨(R Z612 u92 92),Z1854,Z3436,(R Z612 u92 92)⟩,⟨(R u51 (R u27 Z945 27) 51),Z2052,Z3742,(R u51 (R u27 Z945 27) 51)⟩,⟨Z1213,(R (R Z2459 u16 16) u64 64),Z1213,Z1213⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1288,(R (R Z2589 u113 113) u122 122),(R u1 Z44 1)⟩,⟨Z336,(R (R Z1628 u28 28) u64 64),(R (R Z3181 u58 58) u64 64),Z336⟩,⟨Z713,(R u101 Z1933 101),Z3528,Z713⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R (R u43 (R Z2194 u11 11) 43) u44 44) u59 59),Z3789,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2767,(R u65 Z117 65)⟩,⟨Z460,Z1731,Z3304,Z460⟩,⟨Z822,(R u101 Z1987 101),Z3615,Z822⟩,⟨(R u85 Z1110 85),(R Z2351 u42 42),Z3875,(R u85 Z1110 85)⟩⟩,⟨⟨Z161,Z1516,(R u127 Z2840 127),Z161⟩,⟨(R u106 Z503 106),(R u51 (R u43 Z1782 43) 51),Z3337,(R u106 Z503 106)⟩,⟨(R Z907 u17 17),Z2029,Z3668,(R Z907 u17 17)⟩,⟨Z1187,(R u43 Z2383 43),(R (R Z4162 u60 60) u124 124),Z1187⟩⟩,⟨⟨Z186,Z1544,Z2910,Z186⟩,⟨(R (R Z616 u92 92) u108 108),Z1867,Z3458,(R (R Z616 u92 92) u108 108)⟩,⟨(R (R (R Z988 u81 81) u91 91) u115 115),Z2056,Z3758,(R (R (R Z988 u81 81) u91 91) u115 115)⟩,⟨Z1217,Z2476,Z1217,Z1217⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1223,Z2485,(R u1 Z5 1)⟩,⟨Z258,(R u27 Z1554 27),(R u57 Z2926 57),Z258⟩,⟨(R u15 Z622 15),(R u101 Z1889 101),Z3491,(R u15 Z622 15)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u57 (R u43 Z2076 43) 57),Z3763,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z64 65),(R (R Z1311 u28 28) u58 58),(R (R (R u51 Z2615 51) u52 52) u59 59),(R u65 Z64 65)⟩,⟨Z402,Z1640,(R (R Z3207 u122 122) u125 125),Z402⟩,⟨(R (R u15 (R Z746 u11 11) 15) u16 16),(R u101 Z1939 101),Z3564,(R (R u15 (R Z746 u11 11) 15) u16 16)⟩,⟨Z1076,(R u37 Z2287 37),Z3829,Z1076⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1487 85),Z2791,(R u65 Z129 65)⟩,⟨Z473,(R u106 Z1752 106),Z3317,Z473⟩,⟨Z883,Z2009,Z3635,Z883⟩,⟨(R u21 Z1131 21),(R u106 Z2362 106),Z3881,(R u21 Z1131 21)⟩⟩,⟨⟨Z174,Z1527,Z2869,Z174⟩,⟨Z565,Z1822,Z3352,Z565⟩,⟨Z929,Z2043,Z3716,Z929⟩,⟨Z1197,(R u43 (R u15 Z2400 15) 43),Z1197,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1227,Z2541,(R u65 Z21 65)⟩,⟨Z287,(R u27 (R u15 Z1565 15) 27),(R u57 Z3111 57),Z287⟩,⟨Z681,(R u37 Z1906 37),Z3509,Z681⟩,⟨Z1028,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3778,Z1028⟩⟩,⟨⟨(R u65 Z69 65),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2686,(R u65 Z69 65)⟩,⟨Z406,(R Z1654 u92 92),(R u127 (R Z3261 u125 125) 127),Z406⟩,⟨Z815,Z1958,Z3572,Z815⟩,⟨Z1102,Z2332,Z3841,Z1102⟩⟩,⟨⟨Z150,Z1506,(R Z2802 u117 117),Z150⟩,⟨(R u106 Z492 106),(R u106 Z1758 106),Z3322,(R u106 Z492 106)⟩,⟨Z898,Z2019,Z3653,Z898⟩,⟨(R u21 Z1144 21),Z2370,(R (R Z3958 u60 60) u124 124),(R u21 Z1144 21)⟩⟩,⟨⟨Z178,Z1533,(R (R Z2884 u52 52) u64 64),Z178⟩,⟨(R (R (R Z589 u11 11) u28 28) u44 44),(R (R Z1844 u44 44) u52 52),Z3432,(R (R (R Z589 u11 11) u28 28) u44 44)⟩,⟨Z936,Z2048,Z3724,Z936⟩,⟨Z1201,(R (R Z2456 u44 44) u64 64),Z1201,Z1201⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u57 Z1245 57),(R (R Z2565 u52 52) u58 58),(R u1 Z38 1)⟩,⟨(R u15 Z309 15),(R (R Z1600 u79 79) u91 91),Z3178,(R u15 Z309 15)⟩,⟨(R Z694 u16 16),(R u37 Z1913 37),Z3521,(R Z694 u16 16)⟩,⟨(R Z1039 u92 92),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3784,(R Z1039 u92 92)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1340 u92 92) u122 122),Z2764,(R u1 Z92 1)⟩,⟨(R u65 Z437 65),(R Z1658 u92 92),(R u127 Z3298 127),(R u65 Z437 65)⟩,⟨Z819,(R u37 Z1970 37),Z3579,Z819⟩,⟨(R u85 Z1107 85),Z2344,Z3868,(R u85 Z1107 85)⟩⟩,⟨⟨Z158,Z1513,(R u51 Z2812 51),Z158⟩,⟨(R u106 Z500 106),(R u51 Z1771 51),Z3328,(R u106 Z500 106)⟩,⟨Z903,Z2026,Z3663,Z903⟩,⟨(R u85 Z1169 85),(R u106 Z2374 106),(R (R Z4111 u60 60) u124 124),(R u85 Z1169 85)⟩⟩,⟨⟨Z183,Z1540,Z2907,Z183⟩,⟨(R Z613 u108 108),Z1863,Z3437,(R Z613 u108 108)⟩,⟨(R u51 (R u27 Z954 27) 51),Z2053,Z3746,(R u51 (R u27 Z954 27) 51)⟩,⟨Z1214,(R (R (R Z2460 u16 16) u44 44) u64 64),Z1214,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1294,(R (R Z2591 u113 113) u122 122),(R u1 Z45 1)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z3183 u58 58),(R (R Z352 u69 69) u79 79)⟩,⟨Z715,(R u101 Z1934 101),Z3534,Z715⟩,⟨(R u85 Z1060 85),(R (R (R u43 (R Z2195 u11 11) 43) u44 44) u59 59),Z3792,(R u85 Z1060 85)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2768,(R u65 Z118 65)⟩,⟨Z462,(R (R Z1734 u33 33) u42 42),Z3305,Z462⟩,⟨Z823,(R u101 Z1988 101),Z3616,Z823⟩,⟨(R u85 Z1111 85),(R Z2354 u42 42),Z3876,(R u85 Z1111 85)⟩⟩,⟨⟨Z162,Z1517,(R u127 Z2841 127),Z162⟩,⟨(R u106 Z504 106),(R u51 (R u43 Z1785 43) 51),Z3338,(R u106 Z504 106)⟩,⟨Z920,Z2030,Z3670,Z920⟩,⟨Z1189,(R u43 Z2387 43),(R (R Z4165 u60 60) u124 124),Z1189⟩⟩,⟨⟨Z187,Z1545,Z2911,Z187⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1868 u108 108),Z3465,(R (R Z617 u92 92) u108 108)⟩,⟨Z989,Z2057,Z3759,Z989⟩,⟨Z1218,Z2477,Z1218,Z1218⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1224,(R Z2486 u108 108),(R u1 Z9 1)⟩,⟨Z261,(R u15 Z1556 15),(R u57 Z2927 57),Z261⟩,⟨(R (R Z665 u69 69) u79 79),(R u101 Z1895 101),Z3495,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u57 (R u43 Z2080 43) 57),Z3764,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z65 65),(R (R Z1312 u28 28) u58 58),(R (R (R u51 Z2616 51) u52 52) u59 59),(R u65 Z65 65)⟩,⟨Z403,Z1646,(R (R Z3209 u122 122) u125 125),Z403⟩,⟨(R (R u15 (R Z747 u11 11) 15) u16 16),(R u101 Z1940 101),Z3568,(R (R u15 (R Z747 u11 11) 15) u16 16)⟩,⟨(R u21 Z1077 21),Z2299,Z3830,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1500,Z2793,(R u65 Z130 65)⟩,⟨Z476,(R u106 Z1753 106),Z3318,Z476⟩,⟨Z894,Z2011,Z3639,Z894⟩,⟨(R u21 Z1133 21),(R u106 Z2366 106),(R (R Z3915 u60 60) u124 124),(R u21 Z1133 21)⟩⟩,⟨⟨Z175,Z1529,Z2875,Z175⟩,⟨(R (R (R Z586 u11 11) u16 16) u28 28),(R (R Z1839 u44 44) u52 52),Z3401,(R (R (R Z586 u11 11) u16 16) u28 28)⟩,⟨(R Z930 u81 81),Z2044,Z3718,(R Z930 u81 81)⟩,⟨Z1198,(R u127 Z2411 127),Z1198,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1228,Z2560,(R u65 Z25 65)⟩,⟨Z288,(R u27 (R u15 Z1570 15) 27),(R u57 Z3112 57),Z288⟩,⟨Z689,(R u37 Z1907 37),Z3512,Z689⟩,⟨(R Z1036 u92 92),(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3780,(R Z1036 u92 92)⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1337 u89 89) u92 92) u122 122),Z2689,(R u65 Z70 65)⟩,⟨(R u1 Z411 1),(R Z1655 u92 92),(R u127 Z3292 127),(R u1 Z411 1)⟩,⟨Z816,(R u37 Z1959 37),Z3574,Z816⟩,⟨(R u85 Z1103 85),Z2333,Z3854,(R u85 Z1103 85)⟩⟩,⟨⟨Z152,Z1507,(R Z2803 u117 117),Z152⟩,⟨(R u106 Z495 106),(R Z1761 u97 97),Z3323,(R u106 Z495 106)⟩,⟨Z899,Z2022,Z3654,Z899⟩,⟨Z1154,Z2371,(R (R Z4031 u60 60) u124 124),Z1154⟩⟩,⟨⟨Z179,Z1537,(R (R Z2885 u52 52) u64 64),Z179⟩,⟨(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44),Z1847,Z3433,(R (R (R (R Z590 u11 11) u16 16) u28 28) u44 44)⟩,⟨(R u27 Z941 27),Z2049,Z3735,(R u27 Z941 27)⟩,⟨Z1202,(R (R Z2457 u16 16) u44 44),Z1202,Z1202⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u27 Z1248 27) 57),(R (R Z2567 u52 52) u58 58),(R u1 Z39 1)⟩,⟨Z332,Z1606,(R (R Z3179 u58 58) u64 64),Z332⟩,⟨(R Z697 u16 16),Z1931,Z3524,(R Z697 u16 16)⟩,⟨(R Z1040 u92 92),(R (R (R u43 Z2191 43) u44 44) u59 59),Z3786,(R Z1040 u92 92)⟩⟩,⟨⟨(R u65 Z115 65),(R (R (R u27 Z1363 27) u28 28) u59 59),Z2765,(R u65 Z115 65)⟩,⟨(R u65 Z443 65),Z1712,(R u127 Z3299 127),(R u65 Z443 65)⟩,⟨Z820,(R u101 Z1985 101),Z3613,Z820⟩,⟨(R u85 Z1108 85),Z2345,Z3873,(R u85 Z1108 85)⟩⟩,⟨⟨Z159,Z1514,(R u51 Z2813 51),Z159⟩,⟨(R u106 Z501 106),(R u51 (R u43 Z1773 43) 51),Z3331,(R u106 Z501 106)⟩,⟨(R Z904 u17 17),Z2027,Z3665,(R Z904 u17 17)⟩,⟨(R u85 Z1171 85),Z2379,(R (R Z4138 u60 60) u124 124),(R u85 Z1171 85)⟩⟩,⟨⟨Z184,Z1541,Z2908,Z184⟩,⟨(R (R Z614 u92 92) u108 108),(R Z1865 u108 108),Z3439,(R (R Z614 u92 92) u108 108)⟩,⟨(R u51 (R u27 Z956 27) 51),Z2054,Z3749,(R u51 (R u27 Z956 27) 51)⟩,⟨Z1215,(R (R (R Z2461 u16 16) u44 44) u64 64),Z1215,Z1215⟩⟩⟩,⟨⟨⟨Z61,Z1296,(R (R Z2592 u113 113) u122 122),Z61⟩,⟨Z399,(R (R Z1630 u16 16) u64 64),(R (R Z3184 u58 58) u64 64),Z399⟩,⟨Z720,(R u101 Z1935 101),Z3539,Z720⟩,⟨(R u85 Z1062 85),(R u37 Z2278 37),Z3820,(R u85 Z1062 85)⟩⟩,⟨⟨(R u65 Z125 65),(R (R u27 (R Z1367 u11 11) 27) u59 59),Z2770,(R u65 Z125 65)⟩,⟨Z465,(R (R Z1737 u33 33) u42 42),Z3306,Z465⟩,⟨(R Z824 u79 79),(R u101 Z1995 101),Z3618,(R Z824 u79 79)⟩,⟨(R u85 Z1112 85),(R u106 Z2356 106),Z3877,(R u85 Z1112 85)⟩⟩,⟨⟨Z164,Z1518,Z2842,Z164⟩,⟨(R u106 Z505 106),Z1798,Z3339,(R u106 Z505 106)⟩,⟨Z923,Z2031,Z3674,Z923⟩,⟨Z1192,(R u43 (R u15 Z2389 15) 43),Z1192,Z1192⟩⟩,⟨⟨Z188,Z1550,(R u57 Z2923 57),Z188⟩,⟨Z618,(R Z1869 u108 108),Z3467,Z618⟩,⟨Z992,Z2058,Z3760,Z992⟩,⟨Z1219,(R Z2482 u108 108),Z1219,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1225,(R Z2487 u108 108),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z262,(R u27 Z1558 27),(R u57 Z2928 57),Z262⟩,⟨(R (R Z670 u69 69) u79 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3496,(R (R Z670 u69 69) u79 79)⟩,⟨(R (R Z1015 u28 28) u52 52),(R u57 Z2083 57),Z3775,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z66 65),(R (R Z1314 u28 28) u58 58),(R (R (R u51 Z2618 51) u52 52) u59 59),(R u65 Z66 65)⟩,⟨Z404,Z1647,(R Z3210 u122 122),Z404⟩,⟨(R (R u15 (R Z749 u11 11) 15) u16 16),(R u101 Z1941 101),Z3569,(R (R u15 (R Z749 u11 11) 15) u16 16)⟩,⟨(R u21 Z1078 21),(R (R Z2325 u105 105) u125 125),Z3832,(R u21 Z1078 21)⟩⟩,⟨⟨Z141,Z1503,Z2794,Z141⟩,⟨(R Z484 u42 42),Z1754,Z3319,(R Z484 u42 42)⟩,⟨Z896,Z2016,Z3641,Z896⟩,⟨(R u21 Z1140 21),(R u106 Z2367 106),(R (R Z3937 u60 60) u124 124),(R u21 Z1140 21)⟩⟩,⟨⟨Z176,Z1530,(R (R Z2880 u52 52) u64 64),Z176⟩,⟨(R (R (R Z587 u11 11) u16 16) u44 44),(R Z1840 u44 44),Z3408,(R (R (R Z587 u11 11) u16 16) u44 44)⟩,⟨(R Z932 u81 81),Z2045,Z3721,(R Z932 u81 81)⟩,⟨Z1199,(R u127 Z2416 127),Z1199,Z1199⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1229,(R (R Z2562 u52 52) u58 58),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨(R Z298 u69 69),(R u127 Z1583 127),(R u57 Z3124 57),(R Z298 u69 69)⟩,⟨Z690,(R u37 Z1910 37),Z3515,Z690⟩,⟨(R Z1037 u92 92),(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3782,(R Z1037 u92 92)⟩⟩,⟨⟨Z87,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2692,Z87⟩,⟨(R Z429 u11 11),Z1656,(R u127 Z3293 127),(R Z429 u11 11)⟩,⟨Z817,(R u37 Z1960 37),Z3577,Z817⟩,⟨(R u85 Z1105 85),Z2339,Z3861,(R u85 Z1105 85)⟩⟩,⟨⟨Z155,Z1510,(R Z2804 u117 117),Z155⟩,⟨(R u106 Z498 106),Z1765,Z3325,(R u106 Z498 106)⟩,⟨Z901,Z2023,Z3656,Z901⟩,⟨(R u85 Z1156 85),(R u106 Z2372 106),(R (R Z4047 u60 60) u124 124),(R u85 Z1156 85)⟩⟩,⟨⟨Z180,Z1538,Z2900,Z180⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1851,Z3434,(R (R (R Z591 u16 16) u28 28) u44 44)⟩,⟨(R u27 Z944 27),Z2051,Z3739,(R u27 Z944 27)⟩,⟨Z1203,(R (R (R Z2458 u16 16) u44 44) u64 64),Z1203,Z1203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u57 (R u27 Z1251 27) 57),(R (R Z2588 u113 113) u122 122),(R u1 Z43 1)⟩,⟨Z333,(R (R Z1627 u16 16) u28 28),(R (R Z3180 u58 58) u64 64),Z333⟩,⟨Z698,(R u101 Z1932 101),Z3525,Z698⟩,⟨(R Z1041 u92 92),(R (R (R u43 (R Z2193 u11 11) 43) u44 44) u59 59),Z3787,(R Z1041 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2766,(R u65 Z116 65)⟩,⟨Z459,Z1724,(R u127 Z3300 127),Z459⟩,⟨Z821,(R u101 Z1986 101),Z3614,Z821⟩,⟨(R u85 Z1109 85),Z2349,Z3874,(R u85 Z1109 85)⟩⟩,⟨⟨Z160,Z1515,(R (R Z2830 u53 53) u63 63),Z160⟩,⟨Z502,(R u43 Z1774 43),Z3335,Z502⟩,⟨(R Z906 u17 17),Z2028,Z3666,(R Z906 u17 17)⟩,⟨Z1182,Z2382,(R (R Z4145 u60 60) u124 124),Z1182⟩⟩,⟨⟨Z185,Z1542,Z2909,Z185⟩,⟨(R (R Z615 u92 92) u108 108),(R Z1866 u108 108),Z3456,(R (R Z615 u92 92) u108 108)⟩,⟨Z968,Z2055,Z3756,Z968⟩,⟨Z1216,Z2475,Z1216,Z1216⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1305,(R Z2593 u122 122),(R u65 Z62 65)⟩,⟨Z400,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z3205 u122 122) u125 125),Z400⟩,⟨Z722,(R u101 Z1936 101),Z3545,Z722⟩,⟨(R u85 Z1066 85),(R u37 Z2281 37),Z3823,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1475 85),Z2771,(R u65 Z127 65)⟩,⟨Z470,(R u106 Z1749 106),Z3310,Z470⟩,⟨(R Z825 u79 79),(R u101 Z1996 101),Z3619,(R Z825 u79 79)⟩,⟨Z1129,Z2358,Z3878,Z1129⟩⟩,⟨⟨Z172,Z1519,(R u127 Z2852 127),Z172⟩,⟨Z506,(R (R (R Z1817 u97 97) u107 107) u115 115),Z3341,Z506⟩,⟨Z924,Z2034,Z3675,Z924⟩,⟨Z1193,(R u15 Z2391 15),Z1193,Z1193⟩⟩,⟨⟨Z190,Z1551,(R u57 Z2924 57),Z190⟩,⟨(R u15 Z619 15),(R Z1870 u108 108),Z3488,(R u15 Z619 15)⟩,⟨Z995,Z2060,Z3761,Z995⟩,⟨Z1221,(R Z2483 u108 108),Z1221,Z1221⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
