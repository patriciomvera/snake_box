import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2753178 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351656640566) (lf 57349) (lf 57349)) (lf 7315234853) (lf 5839167571) (lf 141304358756543)) (node (lf 110512261243017) (lf 101167217803412) (lf 68725718556701) (lf 3424553)) (node (lf 117110136283269) (lf 105015844192430) (lf 1859683) (lf 3539285)) (node (lf 55528894275589) (lf 8560226109437932765320) (lf 140203773452495) (lf 3383707))) (node (node (node (lf 11074084997) (lf 139652204838996) (lf 11074084997) (lf 11074084997)) (lf 4228243471) (lf 1531270608053633044) (lf 3162371)) (node (lf 10035389090457605750796) (lf 136901614297257) (lf 121510330736797) (lf 3391797)) (node (lf 712711) (lf 112713432342661) (lf 1062977070778040516) (lf 3440993)) (node (lf 30239724216359) (lf 7315497029) (lf 1859795) (lf 100065759117336))) (node (node (node (lf 13355786375) (lf 138553766936676) (lf 13355786375) (lf 13355786375)) (lf 26941055115281) (lf 14899929286) (lf 3178761)) (node (lf 1220629) (lf 16845889723) (lf 6376087639) (lf 3440961)) (node (lf 102814874558611) (lf 56630687948871) (lf 1071984270166999238) (lf 3539303)) (node (lf 1035923583082487942) (lf 7449747535) (lf 8389615707) (lf 117658213859356))) (node (node (lf 40134926082057) (lf 12550856883) (lf 16846119067) (lf 3522841)) (node (lf 83418980840616371454885892) (lf 1564735) (lf 1144037465621446862) (lf 3457353)) (node (lf 990878240020267148) (lf 1035941177416278150) (lf 1117020815994978472) (lf 3252619)) (node (lf 6789194545579406164104) (lf 53331750412361) (lf 141304224768221) (lf 109963242962996)))) (node (node (node (node (lf 1204359) (lf 117661166649416) (lf 1204359) (lf 1204359)) (lf 11611185293) (lf 6107586579) (lf 1153061709118554334)) (node (lf 86321394720901) (lf 1396149973036711974) (lf 139103322218715) (lf 3195179)) (node (lf 3691192339) (lf 1613893) (lf 15436906723) (lf 3473751)) (node (lf 99517413531813) (lf 647245) (lf 131407076245678) (lf 3539327))) (node (node (node (lf 11074183301) (lf 136353804124246) (lf 11074183301) (lf 11074183301)) (lf 11879702695) (lf 120960574963908) (lf 3252619)) (node (lf 7674638256168252850316) (lf 136901614280857) (lf 9298167940976811278492) (lf 3359031)) (node (lf 153933305774088) (lf 125908377247941) (lf 1062977070777794724) (lf 3162467)) (node (lf 56628540153895) (lf 15906513101) (lf 2039929) (lf 123155503644696))) (node (node (node (lf 891803995215036551) (lf 138553901154406) (lf 891803995215036551) (lf 891803995215036551)) (lf 97318390276241) (lf 6241869907) (lf 3293455)) (node (lf 46732801122323) (lf 483381) (lf 8523604055) (lf 3178821)) (node (lf 1286173) (lf 12027736550504854511622) (lf 136904835916005) (lf 3260781)) (node (lf 22542605918217) (lf 5302181903) (lf 8255135803) (lf 1277980))) (node (node (lf 84122371432583) (lf 1482805) (lf 68725987057755) (lf 3522847)) (node (lf 99516339626131) (lf 4228309039) (lf 193520556818524) (lf 3195211)) (node (lf 1288081174635429902) (lf 40136939708425) (lf 1639378441399271468) (lf 3449251)) (node (lf 385069) (lf 53331750363153) (lf 140754468946140) (lf 126455917625396)))) (node (node (node (node (lf 2483101701) (lf 136352864600136) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 14698602707) (lf 141304359002361)) (node (lf 112711552966797) (lf 104465954169010) (lf 139103053766813) (lf 3326251)) (node (lf 712729) (lf 46734143692805) (lf 1603340847750594596) (lf 3178845)) (node (lf 125906229469349) (lf 1794253) (lf 1007667) (lf 109960827043856))) (node (node (node (lf 1105927) (lf 126458870415456) (lf 1105927) (lf 1105927)) (lf 16040452263) (lf 120960574849172) (lf 3350935)) (node (lf 221203) (lf 1116994424628641944) (lf 69825498701915) (lf 3506487)) (node (lf 87971199090824) (lf 1026932878649892996) (lf 61029808136231) (lf 3391845)) (node (lf 10847144907794660253702) (lf 13758931085) (lf 3080313) (lf 136349643374616))) (node (node (node (lf 40134925950983) (lf 2080894) (lf 40134925950983) (lf 40134925950983)) (lf 3959857203) (lf 104576584825608357357961242) (lf 3227925)) (node (lf 29138736029701) (lf 434221) (lf 123710025162959) (lf 3342661)) (node (lf 51129237020685) (lf 127008023060679) (lf 136904835915945) (lf 3244399)) (node (lf 1333091880732508196) (lf 14966989007) (lf 16980598971) (lf 98967321215016))) (node (node (lf 84122371432581) (lf 3557072917) (lf 53332555767885) (lf 3326245)) (node (lf 99516339658901) (lf 8523341871) (lf 123710025212065) (lf 3342667)) (node (lf 123705863905425) (lf 1477224663142154248) (lf 139104127393965) (lf 3187075)) (node (lf 1532077) (lf 114912858284177) (lf 1720444884832075870) (lf 139650057355316)))) (node (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 1744981) (lf 141304291885304)) (node (lf 96216999387271) (lf 101717107974313) (lf 139103322218701) (lf 3211569)) (node (lf 450579) (lf 11953868503918762827780) (lf 130307766132933) (lf 3342685)) (node (lf 125906229436549) (lf 5436448837) (lf 1666398938913718322) (lf 138548129792016))) (node (node (node (lf 581639) (lf 139653010145376) (lf 581639) (lf 581639)) (lf 3288719401) (lf 122609976631495) (lf 3514795)) (node (lf 14161191059) (lf 483379) (lf 6510338135) (lf 3309885)) (node (lf 828750302635262088) (lf 56630151028807) (lf 1612349146650951718) (lf 3359079)) (node (lf 127005875314855) (lf 8707854109071898083468) (lf 17181909176) (lf 98966515908636))) (node (node (lf 40134925950981) (lf 11289668611578937106450) (lf 14967070931) (lf 3408153)) (node (lf 46731190509573) (lf 1024045) (lf 140202699579599) (lf 3342663)) (node (lf 121506840682637) (lf 118211393151111) (lf 128108474212521) (lf 3482023)) (node (lf 101716168335525) (lf 16040714439) (lf 2072701) (lf 136350717116456))) (node (node (lf 110512261111941) (lf 101167217918116) (lf 53332555702301) (lf 3309863)) (node (lf 117110136316053) (lf 8523341879) (lf 1013431976714698912) (lf 3375445)) (node (lf 55528357437477) (lf 110514274869385) (lf 69826438291535) (lf 3391869)) (node (lf 3288703013) (lf 123709085556881) (lf 14093884496544365527102) (lf 123157516910646))))) (node (node (node (node (node (lf 141838207991812) (lf 138550679928886) (lf 141838207991812) (lf 141838207991812)) (lf 892973) (lf 6107603027) (lf 140204578824415)) (node (lf 7379454313395251101828) (lf 1499191) (lf 105181121531399715726917660) (lf 3457321)) (node (lf 6641530511650192507012) (lf 139650796044462) (lf 6913040483) (lf 3359063)) (node (lf 10773132750418941878276) (lf 1044945627757707400) (lf 140203773452463) (lf 3408255))) (node (node (node (lf 13221568645) (lf 123159664394326) (lf 13221568645) (lf 13221568645)) (lf 7449600047) (lf 1531274456545656852) (lf 3187075)) (node (lf 6493974569610265067656) (lf 136901614297241) (lf 139103053717661) (lf 3473717)) (node (lf 712759) (lf 125908377215173) (lf 1062977070778040484) (lf 3490145)) (node (lf 25841275035655) (lf 7315628109) (lf 1859763) (lf 109961363914776))) (node (node (node (lf 11208351879) (lf 139653278580836) (lf 11208351879) (lf 11208351879)) (lf 3288702993) (lf 122060220809414) (lf 3211529)) (node (lf 29138736029715) (lf 12550824091) (lf 8523604059) (lf 3506497)) (node (lf 119857237680274) (lf 56630687883271) (lf 1071984270166999206) (lf 3178861)) (node (lf 1035927981531652230) (lf 5436465167) (lf 8389615675) (lf 123155772080156))) (node (node (lf 79790579942186610048679940) (lf 12282388627) (lf 9224371956933029675162) (lf 3277083)) (node (lf 86321931657363) (lf 4228341815) (lf 1843297) (lf 3490121)) (node (lf 990879889489035404) (lf 1035945575865442438) (lf 1941613) (lf 3375481)) (node (lf 8560118005452542083208) (lf 53331750412305) (lf 141304224653533) (lf 116560312827956)))) (node (node (node (node (lf 9798992004) (lf 123158724870216) (lf 9798992004) (lf 9798992004)) (lf 15906218149) (lf 14430150867) (lf 1153061709118554302)) (node (lf 95118293082253) (lf 101717107957927) (lf 123709890977949) (lf 3244331)) (node (lf 5838675987) (lf 46734412161093) (lf 1876069) (lf 3490135)) (node (lf 95119098552453) (lf 745551) (lf 139654017433774) (lf 83572547584016))) (node (node (node (lf 13221666949) (lf 138552827412566) (lf 13221666949) (lf 13221666949)) (lf 12819243183) (lf 120960574963860) (lf 3260675)) (node (lf 7674638256168252850312) (lf 136901614182553) (lf 9298154428528259072156) (lf 3408183)) (node (lf 101715631349909) (lf 125907840311429) (lf 1892455) (lf 3309923)) (node (lf 56627600613383) (lf 14027432077) (lf 3080313) (lf 125354526933016))) (node (node (node (lf 1122313) (lf 139653412798566) (lf 1122313) (lf 1122313)) (lf 97318457409704) (lf 8255152219) (lf 3326223)) (node (lf 15944596496389) (lf 483357) (lf 8523604047) (lf 3195205)) (node (lf 1946378261) (lf 118211393167559) (lf 128108608659657) (lf 3309933)) (node (lf 26940786663433) (lf 7449862223) (lf 13946306041455445753914) (lf 136349911810076))) (node (node (lf 92919001325703) (lf 3557187621) (lf 53332555816989) (lf 3178789)) (node (lf 117108525670547) (lf 516151) (lf 1585320401457348688) (lf 3244363)) (node (lf 88521223381137) (lf 44535120453641) (lf 139104127590605) (lf 3473785)) (node (lf 483375) (lf 12396576851988690042896) (lf 139105000063196) (lf 1474612)))) (node (node (node (node (lf 4630585349) (lf 138551887888456) (lf 4630585349) (lf 4630585349)) (lf 3288719399) (lf 14430134419) (lf 141304359002337)) (node (lf 918828892453707908) (lf 101167352135846) (lf 123709890928845) (lf 3457327)) (node (lf 3691192327) (lf 55530236715013) (lf 1603336999258325028) (lf 3195229)) (node (lf 99517413499013) (lf 1794255) (lf 811091) (lf 123154966773776))) (node (node (node (lf 73735) (lf 1835104) (lf 73735) (lf 73735)) (lf 16040583343) (lf 1761367) (lf 3375365)) (node (lf 417811) (lf 1116994424494424216) (lf 6510338139) (lf 3522871)) (node (lf 101165808427156) (lf 1026937276964839556) (lf 1612349146651181126) (lf 3457381)) (node (lf 10847144912193109417990) (lf 15906611405) (lf 3080313) (lf 138548666662936))) (node (node (node (lf 13745036271621) (lf 138555109113976) (lf 13745036271621) (lf 13745036271621)) (lf 3557187603) (lf 14967087323) (lf 3277077)) (node (lf 46730922074117) (lf 434205) (lf 140202833862871) (lf 3211591)) (node (lf 6241361941) (lf 118210990497927) (lf 128108608430249) (lf 3285391)) (node (lf 1333088032240467976) (lf 16040730831) (lf 17114816731) (lf 100066832859176))) (node (node (lf 110510650499205) (lf 1387137825643986964) (lf 68725987057749) (lf 3162407)) (node (lf 117108525703317) (lf 1040447) (lf 123710025113761) (lf 3178833)) (node (lf 123156108116112) (lf 1477224663142137864) (lf 130307430383788) (lf 3219847)) (node (lf 1532079) (lf 123709085573265) (lf 1720444884832075838) (lf 109963377180726)))) (node (node (node (node (lf 78582687194285503361908741) (lf 1736788) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4228243495) (lf 51132995510293) (lf 141304291885280)) (node (lf 113809185431687) (lf 101717107974297) (lf 123709890863261) (lf 3244337)) (node (lf 712723) (lf 11953940561512800755716) (lf 130307766132901) (lf 3318163)) (node (lf 810742502202318980) (lf 6241787981) (lf 2056419) (lf 85772107743256))) (node (node (node (lf 4765048839) (lf 126459138850916) (lf 4765048839) (lf 4765048839)) (lf 26941189333009) (lf 122060220809414) (lf 3522821)) (node (lf 12013756563) (lf 483355) (lf 69825498701903) (lf 3350935)) (node (lf 3959660571) (lf 56630687899719) (lf 128108608413863) (lf 3408231)) (node (lf 127005875364007) (lf 1695823) (lf 16712007864) (lf 100066027552796))) (node (node (lf 22541666230281) (lf 12282405043) (lf 16846151899) (lf 3424537)) (node (lf 46732801187861) (lf 1024029) (lf 1008928926708973774) (lf 3375433)) (node (lf 720662262378037388) (lf 127007486173319) (lf 136904835670185) (lf 3359091)) (node (lf 128104447402149) (lf 16040845519) (lf 8389501021) (lf 138549740404776))) (node (node (lf 92919001391241) (lf 101167217918100) (lf 68725987057693) (lf 3326247)) (node (lf 99516339626117) (lf 8523341871) (lf 1153045214564941984) (lf 3391829)) (node (lf 29139809902597) (lf 128106595147913) (lf 69826438291503) (lf 3416479)) (node (lf 401453) (lf 123709085524113) (lf 141304358985967) (lf 125356540198966))))) (node (node (node (node (node (lf 1106053) (lf 139650191573046) (lf 1106053) (lf 1106053)) (lf 11879686309) (lf 5704933395) (lf 140204578824383)) (node (lf 7379454317793297612932) (lf 3691405351) (lf 105181121517887267174711324) (lf 3522857)) (node (lf 7822122132367603810436) (lf 516145) (lf 194620404039779) (lf 3408215)) (node (lf 10773348923201055662084) (lf 1044949476249747592) (lf 131407143362735) (lf 3441023))) (node (node (node (lf 11074117765) (lf 125358687682646) (lf 11074117765) (lf 11074117765)) (lf 7449468943) (lf 121510330785941) (lf 3195139)) (node (lf 7674566190327676371080) (lf 101716973658265) (lf 139103053652125) (lf 3506485)) (node (lf 5838921735) (lf 117111478853765) (lf 1044961022799544484) (lf 3514795)) (node (lf 56628003282983) (lf 14027432133) (lf 1728691) (lf 116558433779736))) (node (node (node (lf 13355835527) (lf 1884262) (lf 13355835527) (lf 13355835527)) (lf 3288670225) (lf 1794139) (lf 3326217)) (node (lf 46730922074131) (lf 16845856923) (lf 69825364418639) (lf 3522881)) (node (lf 119859250954395) (lf 12027664488512367419398) (lf 1044962122311188646) (lf 3195245)) (node (lf 1384489) (lf 6375989319) (lf 8523833435) (lf 125354795368476))) (node (node (lf 79791760533807327459983364) (lf 12550824083) (lf 1810525) (lf 3326235)) (node (lf 99516071190675) (lf 516155) (lf 1585320401457348688) (lf 3539273)) (node (lf 516123) (lf 1646665) (lf 68726792429645) (lf 3408249)) (node (lf 8560118009301034123400) (lf 53331750395977) (lf 1153060609606910172) (lf 123157382692916)))) (node (node (node (node (lf 1089541) (lf 125357748158536) (lf 1089541) (lf 1089541)) (lf 15906218125) (lf 14698586323) (lf 1153061709118423230)) (node (lf 112710479126669) (lf 105015777091751) (lf 139103053766869) (lf 3260715)) (node (lf 204807) (lf 55530505183301) (lf 55531981545509) (lf 3539287)) (node (lf 125905692598437) (lf 181425459019852) (lf 1007715) (lf 85771570872336))) (node (node (node (lf 13221798021) (lf 139652339056726) (lf 13221798021) (lf 13221798021)) (lf 12819226791) (lf 117112082825364) (lf 3293443)) (node (lf 7674638256168252833928) (lf 833265998702641304) (lf 1826911) (lf 3424567)) (node (lf 101715094446217) (lf 125908377182341) (lf 61029808365607) (lf 3342691)) (node (lf 56628540203047) (lf 14832738501) (lf 3080313) (lf 126454038577176))) (node (node (node (lf 22541666164743) (lf 2031736) (lf 22541666164743) (lf 22541666164743)) (lf 1466419) (lf 6241869851) (lf 3522833)) (node (lf 29139004497941) (lf 1024059) (lf 123710025195735) (lf 3227973)) (node (lf 51129237069845) (lf 127007486189767) (lf 128108608659625) (lf 3342701)) (node (lf 26940786647049) (lf 6375989263) (lf 17114833147) (lf 138548935098396))) (node (node (lf 110511187370119) (lf 3557187605) (lf 68725718605909) (lf 3227941)) (node (lf 117110136283283) (lf 8523341879) (lf 193520556818512) (lf 3260747)) (node (lf 123705863938201) (lf 1477224663142154308) (lf 139104127590573) (lf 3506553)) (node (lf 163831125229612) (lf 12396644407632502292496) (lf 140754468831452) (lf 136351522422836)))) (node (node (node (node (lf 2483200005) (lf 139651399532616) (lf 2483200005) (lf 2483200005)) (lf 4228259887) (lf 14698569875) (lf 141304358969569)) (node (lf 3154255887) (lf 104465954168998) (lf 139103322218709) (lf 3522863)) (node (lf 5838675975) (lf 55531042086981) (lf 13134568224772871192612) (lf 3277149)) (node (lf 125906229502117) (lf 14631420108) (lf 811059) (lf 125353990062096))) (node (node (node (lf 4764803079) (lf 136354475212896) (lf 4764803079) (lf 4764803079)) (lf 16040452239) (lf 6376054855) (lf 3416479)) (node (lf 10403094675) (lf 1531963) (lf 53332690001999) (lf 3195197)) (node (lf 101165338624136) (lf 1630279) (lf 1612349146651181094) (lf 3506533)) (node (lf 100617059377319) (lf 14832738445) (lf 17181909224) (lf 139648178307096))) (node (node (node (lf 22541666164741) (lf 139654620758136) (lf 22541666164741) (lf 22541666164741)) (lf 3959873587) (lf 16846135515) (lf 3293461)) (node (lf 46732801155093) (lf 1024053) (lf 140202833862863) (lf 3227975)) (node (lf 6241361933) (lf 127007083520135) (lf 136904835899593) (lf 3309935)) (node (lf 1333091880732508168) (lf 14027448463) (lf 17114816699) (lf 123156577386536))) (node (node (lf 92919001325701) (lf 101716973740197) (lf 53332555767837) (lf 3211559)) (node (lf 99516071190661) (lf 69823216705591) (lf 141302345490593) (lf 3211601)) (node (lf 1351717) (lf 114912455614661) (lf 138554371571884) (lf 3309947)) (node (lf 12483674284) (lf 123709085556937) (lf 1720444884831944766) (lf 116560447045686)))) (node (node (node (node (lf 9463472261) (lf 136353669906516) (lf 9463472261) (lf 9463472261)) (lf 3154436111) (lf 1531274456545771588) (lf 141304291852512)) (node (lf 113261375774854) (lf 136901614297269) (lf 139103322218653) (lf 3309875)) (node (lf 5838921747) (lf 117111747322053) (lf 128108474179749) (lf 3375457)) (node (lf 1026915284316102788) (lf 7315529805) (lf 2056403) (lf 92369177608216))) (node (node (node (lf 9597689991) (lf 1867876) (lf 9597689991) (lf 9597689991)) (lf 3288719377) (lf 14899929298) (lf 3547567)) (node (lf 14161240211) (lf 1007675) (lf 6510338127) (lf 3375425)) (node (lf 6107144219) (lf 47833655336967) (lf 127008828350631) (lf 3424615)) (node (lf 127005875298439) (lf 5436465223) (lf 2056315) (lf 109961632350236))) (node (node (lf 40133852274697) (lf 12550840499) (lf 14967070875) (lf 3473689)) (node (lf 46732801122309) (lf 8389042205) (lf 1144037465621479638) (lf 3408201)) (node (lf 990879889489084564) (lf 127008023044231) (lf 1117020816129425608) (lf 3391859)) (node (lf 128104447402121) (lf 16040714383) (lf 1711436586065690716) (lf 139649252048936))) (node (node (lf 110511187435657) (lf 828761849185206420) (lf 68725718556749) (lf 3375401)) (node (lf 117108525670533) (lf 140200551866551) (lf 1153045214564843680) (lf 3473749)) (node (lf 55528894308389) (lf 1044949476249747652) (lf 1648378493358686254) (lf 3539325)) (node (lf 7315267629) (lf 1008921229322190992) (lf 141304358985951) (lf 126456051843126))))) (node (node (node (node (node (lf 1204357) (lf 116561655005256) (lf 1204357) (lf 1204357)) (lf 15906250925) (lf 6107619411) (lf 140203773386943)) (node (lf 9887797121271134814221) (lf 4228309031) (lf 123709890978005) (lf 3162411)) (node (lf 204819) (lf 21475344432) (lf 15504023779) (lf 3424599)) (node (lf 10773348927599370608644) (lf 1044949476249731208) (lf 139654017630414) (lf 3506559))) (node (node (node (lf 13221601413) (lf 1753174) (lf 13221601413) (lf 13221601413)) (lf 91277957943850287122137102) (lf 117112149942421) (lf 3227907)) (node (lf 7674638247921714299016) (lf 136901614280873) (lf 8265136760400524181660) (lf 3522869)) (node (lf 1253401) (lf 125907571875973) (lf 1062975421309026468) (lf 3539297)) (node (lf 30239321546759) (lf 14832771277) (lf 137454121795762) (lf 117657945423896))) (node (node (node (lf 13356032135) (lf 136354877866086) (lf 13356032135) (lf 13356032135)) (lf 11215841098488869093392) (lf 6376104027) (lf 3293453)) (node (lf 46731190509587) (lf 1126004372998078618) (lf 6376054863) (lf 3547567)) (node (lf 119859250946194) (lf 12027736546106405347334) (lf 1071983720075411622) (lf 3244397)) (node (lf 26940786663461) (lf 7449731143) (lf 8523833403) (lf 126454307012636))) (node (node (lf 79791760605864921497911300) (lf 837769598330101906) (lf 53332555817045) (lf 3359007)) (node (lf 117108257235091) (lf 8523341883) (lf 1585320401457348688) (lf 3162443)) (node (lf 778303) (lf 44535120453701) (lf 1639370194458083372) (lf 3424633)) (node (lf 8560118009301034107016) (lf 53331750395921) (lf 140754468946156) (lf 125356405981236)))) (node (node (node (node (lf 1409359877) (lf 1638472) (lf 1409359877) (lf 1409359877)) (lf 1062946280693858444) (lf 14295916691) (lf 1148555359906676926)) (node (lf 112710479093893) (lf 855785096552530086) (lf 121510733455517) (lf 3309867)) (node (lf 450585) (lf 55531042054213) (lf 1603340847750594628) (lf 3359067)) (node (lf 99517145063557) (lf 1695949) (lf 1007699) (lf 98965710602256))) (node (node (node (lf 7231862348606289805445) (lf 125359358771296) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11745419407) (lf 990909030104334484) (lf 3326211)) (node (lf 172051) (lf 1116994424628740264) (lf 53332690034775) (lf 3473719)) (node (lf 828750302635262088) (lf 954875284611965060) (lf 56631493189671) (lf 3375461)) (node (lf 10846928735012546469894) (lf 15906480325) (lf 3080313) (lf 1245208))) (node (node (node (lf 40133852209159) (lf 2064508) (lf 40133852209159) (lf 40133852209159)) (lf 3691421747) (lf 6376087635) (lf 3178773)) (node (lf 46731190542357) (lf 8389091381) (lf 140202833862875) (lf 3293509)) (node (lf 6241361947) (lf 113812943986823) (lf 136904835915977) (lf 3211631)) (node (lf 10920688686960707141640) (lf 14027448519) (lf 16980599003) (lf 139648446742556))) (node (node (lf 110512261111943) (lf 29140480991253) (lf 51133398294557) (lf 3309861)) (node (lf 86321931657349) (lf 516143) (lf 193520556802128) (lf 3293515)) (node (lf 123705863938193) (lf 1477220814650114056) (lf 130307497500845) (lf 3539321)) (node (lf 1433773) (lf 123709085573321) (lf 2089087) (lf 138550545711156)))) (node (node (node (node (lf 4630683653) (lf 117661971955796) (lf 4630683653) (lf 4630683653)) (lf 3288719375) (lf 981902380739747986) (lf 141304224751841)) (node (lf 9961593105863934074886) (lf 104465887019174) (lf 123709890928797) (lf 3178801)) (node (lf 5838921753) (lf 55531042021381) (lf 1603340847750348836) (lf 3293533)) (node (lf 125905692565637) (lf 1679437) (lf 679987) (lf 1179664))) (node (node (node (lf 319495) (lf 138553498501216) (lf 319495) (lf 319495)) (lf 1450033) (lf 1540282755446358086) (lf 3449251)) (node (lf 12013707411) (lf 516155) (lf 69825498701911) (lf 3277117)) (node (lf 101165808427144) (lf 47834058006599) (lf 1612345298024710182) (lf 3539301)) (node (lf 100616656707719) (lf 15906480269) (lf 140754200363192) (lf 92369446043676))) (node (node (node (lf 40133852209157) (lf 139654889193596) (lf 40133852209157) (lf 40133852209157)) (lf 3691405331) (lf 14832853147) (lf 3375385)) (node (lf 29139004465157) (lf 368669) (lf 140202699612375) (lf 3293511)) (node (lf 121506840682645) (lf 127008023109831) (lf 136904835899561) (lf 3342703)) (node (lf 1333091880732491784) (lf 14966972615) (lf 1144052860663316666) (lf 1376296))) (node (node (lf 110511187370117) (lf 101716973625493) (lf 68725987057741) (lf 3227943)) (node (lf 117108257235077) (lf 69823216672815) (lf 1153045214564942032) (lf 3293521)) (node (lf 29140078370853) (lf 128106595147973) (lf 1957999) (lf 3342715)) (node (lf 1417261) (lf 114912724066449) (lf 1720444884026638398) (lf 117659958689846)))) (node (node (node (node (lf 10000343173) (lf 138552693194836) (lf 10000343173) (lf 10000343173)) (lf 7449468967) (lf 1531274456545771540) (lf 141304157634784)) (node (lf 1187857) (lf 101717107875993) (lf 139103053717709) (lf 3375413)) (node (lf 450567) (lf 125907840344261) (lf 130307497435301) (lf 3408225)) (node (lf 1368103) (lf 6241755205) (lf 2056371) (lf 98966247473176))) (node (node (node (lf 11208302727) (lf 136354743648356) (lf 11208302727) (lf 11208302727)) (lf 3288703017) (lf 14430126278) (lf 3383707)) (node (lf 945853788618653843) (lf 12819325083) (lf 8523620447) (lf 3408193)) (node (lf 10404369013426366930962) (lf 56629748359175) (lf 131407143297191) (lf 3457383)) (node (lf 819750800968704134) (lf 6376005711) (lf 8523849851) (lf 116558702215196))) (node (node (lf 40134926016521) (lf 12148170899) (lf 14698569883) (lf 3490073)) (node (lf 83417800140907063963435012) (lf 11658900732827557789724) (lf 1144037465621479630) (lf 3424585)) (node (lf 990879889489084556) (lf 963883583378350214) (lf 1049465172316979368) (lf 3539315)) (node (lf 128104447385737) (lf 1712209) (lf 141304224768237) (lf 100067638165556))) (node (node (lf 110512261177481) (lf 99517749035156) (lf 51132995575837) (lf 3408169)) (node (lf 117110136348821) (lf 140200551833775) (lf 1153045214430625952) (lf 3490133)) (node (lf 55528088969221) (lf 936859236700815496) (lf 1648386740299874350) (lf 3359103)) (node (lf 368677) (lf 1728595) (lf 141304358887647) (lf 1490998))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10da42cc33b086d 0x1c8242dc341096a 0x217e32d885d8ed2 0x96c148486189d2) (w 0x21962df85f490c7 0x163c20e42f985f2 0x163c2fa48678bba 0x1b403b800a90d3)) (q (w 0x21b63bd873090d7 0x1c0a437c4d90875 0x1e0435448718f02 0x1de63bd877890e7) (w 0x11dc27485dd0e3e 0x68414448758aca 0x1a2c0c281ed05ee 0x189c31186290cd6))) (q (q (w 0x150a43bc0030c42 0x26c05348798b46 0x182243dc3950126 0x3ac005487d8b3a) (w 0x10a4215802b10ff 0x220e2e685e49103 0x2a442c401083d 0x1dfa443c0e501ea)) (q (w 0xd2c22048898f02 0xc94216488b89a2 0x1d8a447c101111b 0x22462d7877f0f02) (w 0x1be2449c0f90855 0x1d2244ac7030f02 0x17a23a4c7150ea6 0x1e0438e48978b9a)))) (q (q (q (w 0x226e27688998efe 0x1d6e31f875b0b31 0x16d244ec613112d 0x1d64384489f8c22) (w 0x21cc34f48a18e7e 0x22963bd86fa9147 0x156429048a78e3e 0x22ae39287229153)) (q (w 0x17c2456c351087d 0x10a2457c4370b1e 0x17342f348b1863a 0x22d61a984409167) (w 0x1af245bc2ed0be9 0x6240fa48b98f02 0x1ee407c87be9177 0x88410e8288917b))) (q (q (w 0x22fe18e84308443 0x9ca460c6a90511 0x156c2dd48c3849e 0x1fb407c881c918b) (w 0x23262c68512918f 0x232e3f580f91035 0x1c8c2d786390ed9 0x1a3c38d86ee8e47)) (q (w 0x9ea466c1ed071a 0x234607688cf84be 0x2a469c0ed0015 0x62414048d586a6) (w 0x7b4318869091af 0x1a843bd87648d23 0x10aa46cc8c30b5e 0x21a421b48db8816))))) (q (q (q (q (w 0x237e2ca851291bb 0x1f8a470c2e1060d 0x1f8e45e80f101e6 0xe5245ec4a30855) (w 0x1f7a471c48f0942 0x1f4a472c7d1053e 0x239647282a50536 0x239e1c183a50709)) (q (w 0x1a82474c20503e9 0x1c9435248eb8ef6 0x23b613986a58dfe 0x23c612788ef8842) (w 0x108439987590df9 0x98c00548f38a26 0xbf617e81f491eb 0x1dfa47bc8690841))) (q (q (w 0x23e618388b99172 0x17b247dc4f50bd1 0x1da43b348fd8ac6 0x1d9e18385ad0d82) (w 0x108447fc8a50ec9 0x133445a49018b5e 0x24163c087389207 0xa4a483c5c50be9)) (q (w 0x173c23149098b4a 0x243624883949217 0x7b2487c5970841 0x125444e468f8d1e) (w 0x244e24e85e89223 0xe5248ac8f50525 0x24662298917875a 0x9ea48dc8ff0b55)))) (q (q (q (w 0x404469491d84b6 0x24861d98394923f 0xe9c1c3802104fd 0xe54005831d0862) (w 0x248e2d2840d081e 0xe5412f84550b4d 0x10ac192831d0016 0x248e48f8923085a)) (q (w 0x10c245fc4a1117d 0x21ac18e8387074e 0x2496206840f072a 0x1154493c60f0c35) (w 0xc741ca8453091a 0x2496492842d0856 0x24a607b80e70015 0x1f40984925924a))) (q (q (w 0xf7c02583869257 0x10b448c842a925b 0x102c21e89291233 0x1e7c14e87a0925f) (w 0xa8c15487de9263 0x17842d349319262 0x24d617682889267 0x3bc49bc0e30015)) (q (w 0x24ee3bd867e9273 0x1b0249ec0ef0271 0x15d249fc6810ed2 0x17842154941875e) (w 0xd3449249438b4e 0x249629f853b008e 0xe524a2c3230a49 0xa2c1564947881a)))))) (q (q (q (q (q (w 0x1e1438588dc855b 0x1ab435886370c72 0x18e617684b70512 0x1e14383c7690e0d) (w 0x16442cb88b7086e 0xc1a31cc4b70c72 0x1da436f48dd85e6 0x252e1b889498e42)) (q (w 0x1734304494d89da 0x1e143b486ac929f 0x189a4a8c5f50512 0xc34589538ec2) (w 0x1494105857492ab 0x254c37549578a42 0x74a4a9c38d0006 0x1d8437549598032))) (q (q (w 0x257612d827c92b7 0x1b724afc4b7086d 0x23024b0c6fb0ef6 0x258e38e88c18c7e) (w 0xc1a4b2c56b0a41 0x15ac291496785da 0x25ae2ca828892d3 0x24324b6c24f0511)) (q (w 0x8bc04e490d894a 0x25be0be8512813b 0x18ba4b8c8990be9 0x97c05f462f8c62) (w 0x149410389408c63 0xa9c0c8852303ce 0x10742c9850e92e7 0x1cc631a86fb0e62)))) (q (q (q (w 0x169a4bac0e90015 0x1c94385497784c2 0x25ee38e84e892f3 0x25f631f8703086d) (w 0x233a13ac2750559 0x3a448e42ad81d2 0x25fe0be81d0919f 0x24724c0c26103e9)) (q (w 0x18fc4bd498381f6 0x261e21b89858e06 0x25b24c4c5bf0bb9 0xbb44a8498b85da) (w 0x263e2e785a6931b 0x264623a80db083d 0x10da4c9c8a709d1 0x14ec2da49958802))) (q (q (w 0x26662ea81f4932f 0x1b8a4cdc6390ffd 0x18f433046e38e4a 0x267603083708cc3) (w 0x1ee24cfc30f0839 0xa9c3f549a1819e 0x18a431380029347 0x107c44a895e8c4f)) (q (w 0x24ec37d46298802 0x2256187842303a6 0x4a249dc597083d 0xa743f5486190c2) (w 0x148c4a08524934b 0x269e25f84e89283 0x261625b898512bd 0x203a4d4c639104d))))) (q (q (q (q (w 0xb40cd49ab86a2 0x26be030836e935b 0x26c63f0830f0fcd 0xc3a787730c49) (w 0x17cc08984bb0afa 0xc3c3f949b3916e 0xe842ee49b58ff6 0x26e611b8306936f)) (q (w 0x1a024ddc25b04f1 0x2176277868190ba 0x1a124dec3e903aa 0x18f435946858c7a) (w 0x26fe12f800a8d67 0x265c2ec84e30c35 0x25bc3eb49c18bde 0x271606a88c29387))) (q (q (w 0x7b231ec63d0d4d 0x6544dd46a792aa 0x271e1d7832e92ab 0x25cc29185250046) (w 0xa742dd49738322 0x7cc4e5c1bf1393 0x97c1c885a70bae 0xb4005832f0826)) (q (w 0x273602385210a46 0x13ba4e7c29d12b9 0x21740e749d19292 0x1843cb824507d2) (w 0x29c3eb81cf901e 0x7d442ec22f0452 0xec42d389cd0baa 0x214209825f074a)))) (q (q (q (w 0x6440ca800b065e 0x1484291802d02ea 0x21724e6c047033e 0x15d40fa83b70752) (w 0x169c428819f0baa 0x2c042841304be 0x11c0ba81950332 0x7bc2ba485d8bb2)) (q (w 0xcbc01589cf037e 0x25cc42e8525075e 0x21762ec8047139a 0x21744b9c2d50fd5) (w 0x1ebc29e853b1382 0x217623983510832 0x1ffa345c68b03d9 0x1f5c0dc89c1821e))) (q (q (w 0x18d432c812900c2 0x20f418784230df6 0x163c2ee49cd88e6 0x273440749cf883e) (w 0x163428749cd86a2 0x1bae375838c93a7 0x273642e89cd0f5d 0xa0413d818f137d)) (q (w 0x275602389bf854e 0xffc4ebc4ad0879 0x1bec390841d09d2 0x1b7436f86350c6e) (w 0x1f5c41e830f135e 0xcd44ea8473101e 0x27343f580c106a2 0x18d63d7885d05aa))))))) (q (q (q (q (q (q (w 0x214436fc611109d 0xc02390c5b50df7 0x14ec390485d83e2 0x1a843bd86588e43) (w 0x9d60ec82748d43 0x1f2403080cf1129 0x2256486883d0fae 0x26bc372868503a5)) (q (w 0x138c26f843c939b 0xd5c31a87210bde 0x9d429e85a70b9e 0x276606787c893ab) (w 0x17ac2328895101d 0x104c005802d0a42 0x14ec02389d50b3a 0x5d40ec83570a7a))) (q (q (w 0x22560cf87af06a2 0x74c28b886d0cfd 0x1f5c41e8061061e 0x10441ca856b101e) (w 0x22542b185df0b4e 0x14f40cf81d904ea 0x5d43d7835706a2 0xa413d41d9932e)) (q (w 0x86010808484eb 0x18441e830f1399 0x27144518934810b 0x22563ff87eb049e) (w 0x76629d81d90b75 0x2252451c0d504e5 0x12b447b4895833e 0x10842c785f291ef)))) (q (q (q (w 0x614123830f0432 0x1884311866b0d2e 0x44407805d0006 0x1be43c28129060e) (w 0x18fc31b86570d7a 0x1aa435681130212 0xbb4127893505a2 0x67c3ff80d5038a)) (q (w 0x18d439081b9112a 0x18de3f587af06a2 0x18dc37cc2a70b75 0x1d6437046378a76) (w 0x268244ac65d0dc3 0x2ec13349a181aa 0x2716045820e8177 0x108244ac8950251))) (q (q (w 0x164445b49cd92c2 0x2756354877f126a 0x276e276871d0c7e 0x26ea4eec08902c5) (w 0xa7443149df853a 0x278e2b6852293c3 0x21641e817d0109 0xe544b487d70fd6)) (q (w 0xcd420885bb053a 0x177c291808493cb 0xa2c3eb87eb0b4e 0x67c2da85bb053a) (w 0x14ec0cf833513ca 0x17d2042c3570a7a 0x279e49a89e58b22 0x34c089846712a5))))) (q (q (q (q (w 0x1c7409484e9018a 0xf844ea863f0cae 0x1844eb89db07ca 0x2140cf87ff0fae) (w 0x18dc31a87211356 0x26ca4eac7af03b2 0x1dfc49a859104ae 0x26bc36d863f0d52)) (q (w 0x1ffc3eb830f05da 0xe540068969107a 0x275420984110016 0x26ac04281bf0422) (w 0x14ac19a81d90c6e 0x14f429d8047033e 0x1ebc31a872106ae 0x7664528658810b))) (q (q (w 0xa12bc4710839 0x213a310c6230c42 0x107a042c635010a 0x30413d462388ea) (w 0x18de3ac86828c6b 0x44441546838cba 0x1dfe23a84e88e43 0x209a4d5c63d1145)) (q (w 0x1ebc04289b38222 0x27562ec86fa810b 0x1b0432dc7690cb5 0x276e2e6860a93af) (w 0x264623a89931321 0x1a8609486a104e5 0x206a4c9c4b710a1 0x12341ca49e9810a)))) (q (q (q (w 0x10b421583ad13d7 0x27ae24f89ea93db 0x209c4f7c40b0879 0x18444a89ae93e3) (w 0x30421483090fae 0x203c2d389430bc2 0x4444f888270872 0x265c4f4853d066a)) (q (w 0x16ec14581b90f5e 0x22c41ca44398a76 0x17862d385cf0bc2 0x304094892d09d9) (w 0x1c7432b849f0862 0x24b64a385e0912b 0xc744964895912a 0xffc2f04895912a))) (q (q (w 0x225431f870312be 0x10e41a8834d104e 0x14ec19a85bb0516 0x265c4f484bf0a7a) (w 0xb4c3f544398f5e 0x209a44ac7c90bc3 0x225425188810816 0x67c19a899b008e)) (q (w 0x1ffa21cc43913d2 0x1bea440c3351352 0x10e64cb85d90872 0x14ec023834d1245) (w 0x102c4f649238a7a 0x24d43ff492d86be 0x165c38e863f0d52 0x12dc232898509d2)))))) (q (q (q (q (q (w 0x203a4a1c335104e 0x1c0c31f86db135e 0x10c41ff830912be 0x16ec14e89430856) (w 0x67c4138047123e 0x248c4968357066a 0x2754023891f0a76 0x1ebc4cb89e90872)) (q (w 0x18fc4df87d68c7f 0x11c4f48439123e 0x18fe29d86f88873 0xcb429246db8fae) (w 0x1c0e2cf89268df3 0x10f2493c061101d 0x247c1ab840b1232 0xb40054919808e))) (q (q (w 0x103c4a1c27f125b 0x247c21584310b4a 0x5640534947808e 0x5d401081cf0156) (w 0x12a42da870304fe 0x14ec0cf894708ca 0x18fc48f87af0a7e 0x8bc36d84e30872)) (q (w 0xe4c1c78229045a 0x24641af83d7079e 0x18fc4e580471246 0x21440d853b008e) (w 0x21606881288043 0x1f5a0acc2d51005 0xcb421841cf83ce 0xb5421c884e83cf)))) (q (q (q (w 0x103c13185a6845f 0x8411787ea8873 0x8be15487ea8043 0x18fe29d85bb0042) (w 0x1b6e39287350a2d 0x84151853b0b75 0x246603880a48e07 0x2632491c2a30b75)) (q (w 0x26b42904947849e 0x26362b58969130b 0x1c0cd832f0a49 0xe542e785a704ce) (w 0x10441ca499b931a 0x26364c6899b1353 0x1e042c6872f1385 0xc3c25f86a9128e))) (q (q (w 0x251e3ff880f1316 0x20f24cdc2d30f91 0x26340cf86fb128e 0x7bc0f985b5125e) (w 0x16ec1558047037e 0x1e0433e494784d2 0x24bc4a3881a931b 0x14f429d8357008e)) (q (w 0x14f6381863f0042 0x14f4381819f1101 0x251e175896c925f 0x24bc37d894f10a1) (w 0x11c29e835f07ae 0x12e44ca453d8a7e 0x251c35887250e16 0x2014410882d066a))))) (q (q (q (q (w 0x8b427189251102 0xaac3088047037e 0xd4429d85b50b76 0x8431f87030a7a) (w 0xf042be453d833e 0x1d3c25f85f709da 0xb240f686890ee6 0x1af41768307047e)) (q (w 0x1e1435487810e3a 0x67c4c586ad0ed2 0xaac0df87db0422 0x1bec40180470b76) (w 0x18fc010853b0a56 0x14ec2da87030a7a 0x14f617985f48043 0x169a29fc2ab0b75))) (q (q (w 0x10da162c2c50586 0x22448c46a98e0e 0x1c0e04081388d5b 0x1ffa010c2d50041) (w 0xaa42dd470b8546 0x18fa440c7eb0e9f 0x1a140e840218042 0x214430a88328c7f)) (q (w 0x10b248cc021132e 0x132429e49258816 0x9cc2ca85108a7b 0x265603081d4925f) (w 0x17e6299858d0bf1 0x22124cbc5930a65 0x4f446649ad8902 0x1da43c2413d8276)))) (q (q (q (w 0x7bc0f88302935f 0x15242838544937f 0x272e2c181f49387 0x26ea4f4c96106e5) (w 0x134421d49ed8052 0x96c13a89de93e3 0x1044266843a84eb 0x27d6209843e93e7)) (q (w 0x16ea365c7730d95 0x67413c49f78aaa 0xa4a4fcc1f104ba 0x12ac27b49fb808e) (w 0x27f61ec858a8957 0x27fe2bc857b1199 0x150a500c5930a6d 0x153c2dd4a038a0e))) (q (q (w 0x281e11681c0940b 0x28262d289090522 0x281a505c03f026d 0x10fc149829113f6) (w 0x12641fa84fe940f 0x283e3928734941b 0x1cf2508c5630bcd 0x1d6439f49af935e)) (q (w 0x133424584fa8e7f 0x1ce64c687389427 0x26362bb83350a8d 0xa4a36dc6db0dfd) (w 0xa4a37fc43f0a76 0x1d643994a15833e 0x4dc00f81328e67 0x285e2a485ba803f)))))))) (q (q (q (q (q (q (q (w 0x219250cc0f10501 0x23fc20f4a1b9122 0xcec40748ff8b56 0x8ac4744a1d904e) (w 0x23a602085448457 0x9e250fc0f90859 0x168c13e4a218b46 0x28962058a1e9447)) (q (w 0xa513c3a909fd 0x134c220462f8c5e 0x28ae10385269453 0xa4a516c05f06e5) (w 0x48c3ff4a2f837a 0xbf617f82fc9463 0xa3a519c19904f9 0x8b41494a358462))) (q (q (w 0x17da51bc25b10c6 0x28dc0fa4a399172 0x140c29a4a3b8ba2 0x28fe1aa8384947b) (w 0xdba520c4d30879 0x9143cb49cd939a 0x1b1636386c49487 0x14da522c2fd10c5)) (q (w 0x292619d8a478a06 0x197a525c3230339 0x1da439e4a0f941e 0x1da624a842a8e7b) (w 0x1aa2526c4ad09f5 0x19a2354c7850992 0x1b6c20e46698d8e 0x146628c85e48db7)))) (q (q (q (w 0x14f2527c5bf0be5 0xbcc3b34a518b7e 0x295616d87ba94a7 0xc6c1c6895b0d99) (w 0x294417988f892b7 0x204c187884091f3 0x94104819c9083 0x10e021809c94af)) (q (w 0x9d204ec2c30175 0x5ac35640bb853a 0xb0e316800284eb 0xa312c6250005) (w 0x18cc00d40038c56 0x6e31d801a8c57 0x7b2316c68703d9 0x1a340f646338d12))) (q (q (w 0x18ee349822683db 0x962113c695044d 0x1b9c1c642598d3a 0x1a26374838c8d0f) (w 0xe32346c6ed0719 0x1bc41c646938dde 0x11463878450871b 0x141234ac72d0a09)) (q (w 0x1ca4282469d8e56 0x1ab63ae85988a0b 0x172a2ccc75f0b31 0x1dd42e546e78eee) (w 0x199e3c086668b97 0x1ab2228c78108a1 0x1d6431d46ad8ef6 0x197e392865e8c77))))) (q (q (q (q (w 0x6a326c6c70c99 0x1b1c113401b8d8e 0x19ce3b88672844f 0x1a1a316c7710c59) (w 0x1dc428246878ee2 0x1ad63b986b48a0b 0x1d12363c7730e25 0x1dcc31246e98ee6)) (q (w 0x18ce3b986328c4b 0x1942344c7730d11 0x1d8433646518ec2 0x19de3b086768cdb) (w 0x1b52366c7610d99 0x1d4c00146d58ec2 0x7b63a981ec8007 0x191a346c7530d19))) (q (q (w 0x1c6c32446478e36 0x195638d86548c93 0x1b5a367c71b0d9d 0x1c6c37b46d78e36) (w 0x1bbe38d87168ddb 0x1a4a161c71b0585 0x1aec32546938e36 0x19c635d86708c97)) (q (w 0x19ea332c6bb0cc9 0x1aec322467b8d76 0x1aee002887a8c8b 0x145a378c17d125d) (w 0xc9400546f782fa 0x12542158431081e 0xb4c16a87cc8e1f 0x1c5e0dc85448e27)))) (q (q (q (w 0x10ac38dc59d0bd1 0x167c13d4725892a 0x1cae17e82908e53 0x144c0fe83a11199) (w 0xcec3f4472d8a22 0x8cc18047458fc2 0xc062e6894f0c1a 0x14423a9c1b70015)) (q (w 0x13a23acc6a30e66 0x24fc0e8475d88ca 0x1d862e388b68ebf 0x9743b8c02904f1) (w 0x1b2418c477393f2 0xa0452b81628eeb 0x101420189528eef 0x4a40ec84228ef7))) (q (q (w 0x1e0623a80cf03b3 0x144a3f4c9d106e5 0x3042c9828102ea 0x15ca43dc423083a) (w 0x21b443d492f8416 0x6ac353487b914a 0x173430649d1834a 0x295e084862693f3)) (q (w 0x17aa52cc4b1120d 0x167421f4a5b8b3e 0x297e0d48a3c94bb 0x18ba530c4b309d1) (w 0x4a406980c50226 0x299644c84e894c7 0x299e23384b114b2 0x1daa534c1090c5d)))))) (q (q (q (q (q (w 0x1072535c5b30c6e 0x12c42744a6d88ce 0x23f2538c46714df 0x119c5304a7388ca) (w 0x29de1d9857294eb 0x22944448869083d 0x29e6274871f0e3a 0x1ada53dc4d70729)) (q (w 0x194a0f6c2df03da 0x11ac5374a7d8006 0x29fe016833094df 0x14da540c4ad0be9) (w 0xbac1834a838352 0x2a1e1a7837e950b 0x128c544c0ff0855 0x2a361d985e89517))) (q (q (w 0x22c2547c34b10dd 0x1b1446e4a91893e 0x2a4e25f84ed0e4e 0xdca54ac5910511) (w 0x2b254bc061061e 0x295a54cc08900e6 0x222432b4a578226 0x145c02a83189537)) (q (w 0x8642f94a9d83ae 0x8642fb4a9f842a 0x4344a94aa1842a 0x2a9606081289547) (w 0xfaa553c6890de9 0x96c1584aa9848a 0x74a158c28104fe 0x2aae342804d006e)))) (q (q (q (w 0x15a2556caa707d5 0x7f4557c6870e86 0x84c54a8a9e9563 0x5c28b4a95842a) (w 0x2ad60fe85689567 0x5c18c862f0da1 0xefc2598aac956f 0x30413f4ab986ca)) (q (w 0x7343ff812904b6 0xe641ce851702ea 0x21b43b786611572 0x4a255cc5b30eca) (w 0x43c55c4abb802e 0x22ac27484ef048a 0x254a55cc5b30eda 0x12cc5574abd8626))) (q (q (w 0x2af428b4abf83fa 0x49c08682b102ea 0x3040578abf0966 0x203c03083e50252) (w 0x21b43b78661038a 0x2ae41df85b30eca 0x1db445584ef09d2 0x165429b4ab98b66)) (q (w 0x159418a8730957b 0xe644e985dc957f 0x12cc46649d38aca 0x22ac27789d3077e) (w 0x1de4166886d0eda 0x7ec11c85b30eca 0x29f653e80e093a7 0x22ac27489d31571))))) (q (q (q (q (w 0x14da4e9c5b30eda 0x84c51e4ab98072 0x34c0944ac18432 0x1ccc3b54ac380aa) (w 0x2b1628185b10a22 0x107c21183150ef5 0xf141e58532958f 0x2aee02a8aba9593)) (q (w 0x5fc09480af0c5d 0xdc55c4acb839a 0x2b36330876e9573 0xc6234dc6270d35) (w 0xb841444acf8732 0x2b4e281850e95a3 0x2b2a559c17f1565 0xe8c28b4acb821a))) (q (q (w 0x167c2f44ad5873e 0xe8c5584ad784fe 0x2ad4348874c95b3 0x119c23580e095b7) (w 0xb9c2e385f495bb 0x2b860868a7c95bf 0x2b8e057847108f2 0x111c56c8ab31545)) (q (w 0x41c3174aa3815e 0x2b9e2238ae5871a 0x4a2574c3a30a1d 0xd442a04aa39546) (w 0x2bb62818ab895d7 0x21b44e984bd1545 0x1dbc33081cd0eca 0x102c2174aa38b66)))) (q (q (q (w 0x194c56e838c95df 0x9a40868acb0006 0x73409480af02fe 0x194e2d9876f0cc2) (w 0x1a2c17282bb02d1 0xf0c15dc10d0c4e 0x274c55184ed0ca6 0x22ac334823f0472)) (q (w 0x4a4057817f0eda 0x16cc3b78661039a 0x7340bf812915c6 0x1dbc33089d304d2) (w 0x2b5457346538b66 0x2b3c23386889547 0x1b2c3748ab50a2e 0xfae56a83eb0dea))) (q (q (w 0x19d455a8ac50365 0x2bc31786250e9a 0x13b2365c1d30252 0xaea1f5caa307d6) (w 0x12f427683c3020e 0x8fc365806107d6 0x22ac33486850cc2 0x2b543b78aab0eda)) (q (w 0x8e42d9876510da 0x19cc0d943eb848a 0x144c55a85030e86 0x15455d81d30a2e) (w 0x194c5558ad507d6 0x1a14330823913a6 0x16cc3b2886d0ede 0x158c2f243eb821e))))))) (q (q (q (q (q (q (w 0x13b41e085f08ca7 0x102c54446738976 0x4a40578ae08d97 0x198413481cd02fe) (w 0x11cc23d85b30ede 0xaec1e184ec839b 0xaee317838d097a 0xaea1e1c5030eb5)) (q (w 0x19a42348477020e 0x1dbc555876d1156 0x176c28b42bb8b66 0x21b433082bb1576) (w 0x8fc2d9876f0eca 0x274c1f581cd0472 0x540e941cd907a 0x6cc33d86d08577))) (q (q (w 0x1540eb43eb953a 0x41c16146d182fe 0x1841f546e98d1e 0x7440eb8ad5158a) (w 0x43437481790406 0xc1c15b876510da 0x1dbc34286d10d8a 0x102c45643eb8b66)) (q (w 0x274e17783068deb 0xfac2d9876f0d8a 0x1dbc362830705d6 0x41c31243eb8b66) (w 0x2b1455581b30cea 0x7b40bc820303a2 0x1dbc34286d1056e 0x9a423a84730b66)))) (q (q (q (w 0x1dbc362830705de 0x2a760e683eb0b66 0xb7c0bc828703a1 0x42408980030d6e) (w 0xfac2398475153a 0x1a1418382b70da2 0x9a42d9876f0d8a 0x1a0c0eb4109839a)) (q (w 0x1b8c3b642878252 0x1a0e2c6867287d7 0x13a235bca6b03ad 0x1b14455830702ce) (w 0x1b462d9876f0eda 0x1cc2535c5a50879 0x1b4254ec399073a 0x17ca084c109039a))) (q (q (w 0x1cfc3b541cd8b8e 0x42441e46d18b62 0xe641ce88668213 0x29d40868ae49547) (w 0x1d2c2b34aab9586 0x1d5c2be4abb8d26 0x2b0c08686e8958b 0x8e433082cd0dd3)) (q (w 0xefc4664acb847e 0x13a453a82cd1546 0x1c04393877d09de 0x11cc11f82391596) (w 0xbbc16c86a68efb 0xb34561810d020e 0x1c9c3628661060e 0x1a3a565c47309d2))))) (q (q (q (q (w 0xc1a567c239047e 0x25241b94add85e2 0xb34466494989da 0xc1c16c82ef15c3) (w 0x2aae555865b0d82 0x24fe183893f03a9 0x222446e830510c9 0x13a4393871d0d8a)) (q (w 0xd4c21f4ae3897e 0x2b9e205844295cb 0x14da4a5c94b09dd 0x2b7c4664af18356) (w 0x2bd60a5845095e7 0x17da57bc4030839 0x28e41834af99112 0x2bee2e885ea9473))) (q (q (w 0x14da084c1091099 0x6a42818a5f078e 0x2bfe19a844095fb 0x2b2a580c3510709) (w 0xeb41984acb8efa 0x2192581c42b085a 0x283c0944a6594ca 0x260c0ce89ba960b)) (q (w 0x24743b98302960f 0x6723b9c9e1146e 0x2c2614e89bb0176 0xf9436188ab1555) (w 0x1fa418384b3097a 0x1df6239877d1596 0x4340838ac30c4d 0x10ac48b842c8fd3)))) (q (q (q (w 0x2aae3598740922f 0x2c2e25d84b10d25 0x2c3625d84b10dd5 0x25462e3825512a1) (w 0x19f2536c40314d9 0x2be438e467d9182 0x279e44489e69183 0x1a2a57cc7890bed)) (q (w 0x18444594a5794ae 0x2c1c10589ba961f 0x214437d884f1166 0xb844f04b11853a) (w 0x1e043e48b110efa 0x71441e87ff061e 0x26fc4f0477d8212 0xa743c087c9160e))) (q (q (w 0x71441e87ff061e 0x157a3bec77d0bde 0x96c14e85bb0dfe 0x71440d840b0ffe) (w 0x1bfc3be81088dff 0x1bfe0848927101e 0x17a42b184650e61 0x1bfa398c5cd161e)) (q (w 0x1d742f446ff821e 0x1df623984e88ebb 0x110a3c0c47b09d1 0x217c2764927866a) (w 0xd2c1ca485f8252 0x42414e89c0960f 0x223e205888e9623 0x2c4e1fb8321070d)))))) (q (q (q (q (q (w 0xe1258ac3510881 0x8c40df4b1787e2 0x2c4a0dfc5450a82 0xa743ff4b1380e6) (w 0xe14011837c9633 0x2c6e199837c8047 0x10b258ec9f50015 0x2b9458e837711a6)) (q (w 0x2c442dd888f0816 0x10b21bbc6ff0212 0x12b422048d381da 0x42440d86df1596) (w 0x17f421e437786ee 0x2824284825b0b4e 0x153c1bb8353038a 0x1bfc0848b110b76))) (q (q (w 0x17f6453841e86ef 0x7143b946ff89d2 0xdde0848b1106ee 0x27023b8c77104f5) (w 0x8cc2c4437786ee 0x28264fc894f114f 0x16e2546ca8d161d 0x42608483771632)) (q (w 0xdfa1bbc0fb04fd 0x1ce039832107ee 0x2a084c10f0211 0x22642f84acb8826) (w 0x16fc2f8489989d2 0x2c7604681629623 0x209a58fc0ff04f5 0x82c4ef41098212)))) (q (q (q (w 0x18442e68b090bce 0x12fc1798a389613 0x2c8e1e9858a9643 0xf841b683c509d9) (w 0x8f611e89d2964b 0x13ba593c72309d1 0x2b0418347238e46 0xc342b2850e9653)) (q (w 0x2cb61d783309657 0xd12564cac909d9 0x6b41444b2f8076 0xef42994b3185d2) (w 0x13b2564cac90782 0x135c21d4b33897a 0x60e1008182966b 0x150a59bc7650b5d))) (q (q (w 0x24662f785411232 0x13b259cc8ab0ed9 0xf9c2754b3b87d2 0x13ae1f784fc87cf) (w 0x16e259ec6170b71 0x100447f4b3f8c2a 0x1dc07a81389683 0x13c627888fa9687)) (q (w 0x2cda47dc4950861 0xdba5a2c30f10f6 0x1041b04b47861e 0x23a601f88e89693) (w 0x2d2e149803f0269 0x2ce62d58b3909d9 0x29e25a6c0710271 0x242421f4b4f88ea))))) (q (q (q (q (w 0x2d4e036800a96a3 0x10f45aac3d706c1 0x4d25abc413087e 0x1c409a4b598096) (w 0x2d76034813696b7 0xc6a525c3251495 0x2b2364c6210d92 0x280442c408b8116)) (q (w 0x1b6e18786da9403 0x862a080210a85 0x14825afc4b909d9 0x28d25b0c5490a0e) (w 0x102c21f4a358466 0x292e525843096c7 0x824b8c97109d1 0x18ba5b2c5490a0e))) (q (q (w 0xe345b3c10b022a 0x2dae205842896d3 0x17b25b6c3230851 0x26bc2f94b6f892a) (w 0x2dc61878422935f 0x17ca5b9c5030a21 0x107a5bac5bf1122 0x169a227c447089e)) (q (w 0xac2154b778a0e 0x229420e4b798852 0x24f603a893c96f7 0xa0413d825f1259) (w 0x33c23a842296fb 0x2e062bb8b6496ff 0x10c25c1c4b70efd 0x15025c2c0fd064a)))) (q (q (q (w 0xa025c3c581069a 0x58a5c4c2a50322 0xfac1b74b8b811e 0x2dec3b243eb8b5e) (w 0x82c0cd4b7b8b5e 0x2e3e28f842e971b 0x17aa5c8c3230859 0x8c58d4b938946)) (q (w 0x2e562e689129637 0x23125cbc56b0bd5 0x18fc39b4b998556 0x58c00e81309737) (w 0x185c489401d81de 0x13f61f984fc973b 0x2e7e21e83d7087d 0x236a5d0c2a904f5))) (q (q (w 0x153c2da4ba3893e 0x10ac1d6842c974b 0x1a8c3998512974f 0x2eae12283069753) (w 0x16d25d6c2ed0be5 0x18542da4baf8a92 0x117622e81469763 0x5a25d9c3af0ae5)) (q (w 0xd642204bb5812e 0x11041e889a886b3 0xfc1c288e7087e 0x1824453860c976f) (w 0x229e35989348c1b 0x6a431c4bb98e82 0x2eee2058a908c73 0x102c5dec0f31179))))))))) (q (q (q (q (q (q (q (q (w 0x2f062ce843c977f 0x13e2513ca270bd9 0xc7c1bf4bc387ea 0x9143b34bc587ea) (w 0x22da5e4c2eb178f 0x10c25e5c5bf1122 0x2f3e07c8bcd8646 0x39412f8413017d)) (q (w 0x222c481839497a3 0x2f4e26883589207 0x1b41a98bc51205 0x2f562078b90978b) (w 0xea4214859d0bc9 0x1dc1bf43a5874a 0x2f66208843c97af 0x22b257cc6b315f1))) (q (q (w 0x2edc2a24bdb8826 0x2ede2a78351037e 0x17da5eec0f10265 0x141c5db4bdf9136) (w 0x1b41e8837e97c3 0x1b40984be38882 0x2f9e25c84e897cb 0x2daa5f4c0f911b5)) (q (w 0x2e342904beb8646 0x2f525c6c5a10a4a 0x1b409b4bd581ce 0x2fbe0b6813297db) (w 0x194a5f8c6110b71 0x10a25f9c50f08ca 0x6e41494bf5892a 0x2fe607c827c97ef)))) (q (q (q (w 0x2fee01f804116a1 0x248a5fec39109bd 0x11942f54bff8aaa 0x644072827c9803) (w 0x301604081369807 0x66a368c6d10a6d 0x1bb433c4c078412 0xa6413d46ed87da)) (q (w 0xa640c8895c9813 0x10f41ae8aca9817 0x87c0d74acb8882 0x1c5a606c5330a6e) (w 0x2bec0fa4c0f8a0e 0x32406e862e95f7 0x103c07686309823 0xfd61fa83949827))) (q (q (w 0x128c40d4c1587de 0x305e06680d50f92 0x9ea59ac4111669 0x15bc2934c1981ea) (w 0xe540cb832b1837 0x303a60ec5d31332 0x124c4584c0f8a9a 0x1a3c09282c29163)) (q (w 0x8d41ee8588983f 0x30861de8346846b 0x144a611c6930b95 0x2b340944c25861e) (w 0x309e0258acd8b5e 0x1442501c1bb1405 0x12fc53c4c298ac6 0x30b624a8be89857))))) (q (q (q (q (w 0x278a617c8a70e19 0x102c5c84c31832a 0x30d62838aea9867 0x16e261bc3a106d9) (w 0x12dc2f84c398552 0xd9c2724c3b8b7e 0x30fe035812e987b 0x15ca620c2a10b75)) (q (w 0x2cf2621c3b7041a 0x2040984c458546 0x31261e884fe988f 0x107a625c39b0909) (w 0x126451346a58d4a 0x313657f8536944f 0x2a623b4c40b0ed1 0xe9254cc16f07f6))) (q (q (w 0xa9460143a5874e 0x30fe14f8c3e9807 0x2d5a55fc47d157d 0x17345464b578012) (w 0x166e2cd8c1c951b 0x1382398c6110e61 0x300a26ec4dd0726 0x184454644e184be)) (q (w 0x2a761cd8a9c951b 0x1dca551c47d1545 0x11c41c64773853a 0x140c4b74c0388ce) (w 0x2b5c2ce8b8e92df 0x3fc25185e90bda 0x82c5d9842e971f 0x17a456b85ed0b3a)))) (q (q (q (w 0x58a56bc4a301fe 0x310e2f68c1d9886 0xadc0578ab90d4d 0x25b40e88273042a) (w 0x93c35986850c7a 0x7ec0e846a78352 0x1a9e0d486850d4e 0x2b04111867d03a1)) (q (w 0xb0a33eca5f0352 0x144c00b8ab9015e 0x19fc475886d04e6 0x297e0be8503049e) (w 0x18f4353800f04e5 0x10142cc46a7849e 0x2ad416183190b82 0x1cb400983690742))) (q (q (w 0x1a9c39b85130a22 0x297c0e981d1006a 0x1a3c31686cf0e86 0x140c0d4853715fa) (w 0x19f60be824f0cfa 0x10262e484090b31 0x170c18c877b0b31 0xe843758aaf0d9a)) (q (w 0x188420187748633 0xc642e484090b32 0xda41d081fd0cfa 0x1a9c39b85130a22) (w 0x74c01a81d115fa 0xc6628181a90a6e 0x9ca204c6911589 0x1340e945998302)))))) (q (q (q (q (q (w 0x184c4a745c98356 0x1a9e28485a68cfb 0x300a396c29d0b71 0x267c3bac4211822) (w 0x2ad65d4827294bf 0xade15b82b90511 0x8544b5c96b0a69 0x147419842158432)) (q (w 0xcec299451d805a 0x2b162e685a69583 0x2ade09480af156d 0x10dc085834112a5) (w 0x11f44db841c95fb 0x37a5d4c779114a 0x61a627c6210c9e 0x3d45a641f983f2))) (q (q (w 0x31460728132969b 0x20b2629c0f904f5 0x151a62ac4bf0972 0xfa440749cb9396) (w 0x312662484fa98af 0x45c08e8125189d 0x316e43686f098b3 0x1102604c25b1811)) (q (w 0x1042204c5d808e 0x27ce1a889f298bf 0x318631786d9068d 0x318e1fc83f30729) (w 0x3196276839b09d1 0x2112633c5571881 0x19e40d84c698af2 0xa7c4014c6b8586)))) (q (q (q (w 0x1a3438a4c6d8f66 0x30d2625cc4b18df 0xa8c5024c358a96 0x6e42a6854298e3) (w 0xe842b44c738a0e 0x5f4281896f0a22 0x940a3816098eb 0x190263bc0070052)) (q (w 0x19e03386418c42 0x31e60c282c30cdd 0x31ee3458677035d 0x29e263ec4c50bed) (w 0x112c6114a79896e 0x2b1e45286ad158e 0x308e25784670dfd 0x31fe005806b026d))) (q (q (w 0xef44a9493d927a 0xc5405780391903 0x107421b84e5002e 0x229438388ab083e) (w 0x10043c187850f0e 0x104c21e4c83896e 0x321e0be8272990b 0x28da644c20d02c5)) (q (w 0x317c0984a378536 0x131419b843698bf 0xcf460886949917 0xa644dd4c8d8676) (w 0x32460578c4e991f 0xa5439581b51301 0x3d414d8a329303 0x325617e860e9927))))) (q (q (q (q (w 0x10c264bc30b12a5 0x75a64cc32501ee 0x11c2a04c9b82fa 0x1b541a34c9d8a86) (w 0x18fc3b74c9f8dd6 0x6a44b6463f8b5a 0x283e507850e9943 0x17cc43284c313fd)) (q (w 0x2e6e5cd85109947 0x148a450c8a110b1 0xa6c13e4985930a 0x2d40054ca584b6) (w 0x24e409840b58056 0xa6c6294ca782d6 0x1acc4f34ca984b6 0x16bc4f3c76f0ec6))) (q (q (w 0x32b62058bf49957 0x32be24a840b16f1 0x1442658c9090879 0x1a42659c1ff0406) (w 0x216265ac2c905a2 0x32de438888910d2 0x32e6128825313a1 0x24d2586c6271619)) (q (w 0x1dbc35981a9157a 0x280255ec763120a 0x19040324a018676 0x170423685dc8c83) (w 0x32f62568caa9977 0x2d2621f8b490261 0x279a65fc9d103a1 0x6a41768abd086a)))) (q (q (q (w 0x21c44828a00886b 0x11e02383609403 0x1ce64bf87391479 0x27fa4bfc31715f9) (w 0x164c5604afd88d2 0x1e14383873d10b2 0x14e261dc4b71876 0xc3c2104aab9556)) (q (w 0x144c0c1850e9983 0x12ec2bc85f08307 0x2bde2368af69987 0x2b3c4ca4cc5861e) (w 0xfb655383ec932b 0x2a9e0bf83170a25 0x6ae0d58343148d 0x1a6a1a1c0150a25))) (q (q (w 0x1a6e1238057009e 0x13e2663c2e70399 0x69c3134cc987f6 0xa6443141a78d16) (w 0x333623884ee9997 0x6c60d886330ce9 0x333e17882e70d1d 0x14d2668c3c70719)) (q (w 0xf044664cd38b1a 0x33562c98ac88783 0x335e10d82230a69 0x189a66cc0f70269) (w 0x3ec4ba4cdb81ba 0x337616b8cce92eb 0x10dc66fc0391921 0x16c43b188710802))))))) (q (q (q (q (q (q (w 0x3c0bf81d699c3 0x3396092862e99c7 0x31f2673c61313f1 0xc6c4ad86cf199e) (w 0x96615c825899d3 0x2ba618a8ae90839 0x27fa675c44b0eb5 0x33b651e81d102f2)) (q (w 0x120a677c3c71621 0x120a678c68d0e2a 0x119c3754cf38716 0x10dc63284e9077a) (w 0x6ca67ac40109da 0x33de0e981d70426 0x6ca67cc7110905 0x7e40c381d503d2))) (q (q (w 0x19ec67b4cfb99ee 0x33fe2e5875a99fb 0xb0c33a866f19f5 0x7e40ea4d018c4a) (w 0xda436441f983a6 0x33743b34d038026 0x4a266ecadf159e 0x14c42fb4d059a06)) (q (w 0x2c441e388cc9a0f 0x342e06a87ea9a13 0x13b2686c62719e9 0x34466018d0f877a) (w 0x17d42fb844b19a1 0x2d9c668c2c3199e 0x42c1cf831705a2 0x88c6844d13822a)))) (q (q (q (w 0x14f2684cb111436 0x16c43b1844b1112 0x33e43498cdc9a2b 0xbcc63e4cf98d0e) (w 0xd1a63eccf9078e 0x18bc36a80b30786 0x16fc1e3838d0dd6 0x31f401c88891622)) (q (w 0x107c1cf88891a2a 0xc5c3b18871086e 0x1d944528421061e 0x2e521e1c4010b62) (w 0xb0c12c4b958c26 0x966281875b0166 0x6cc0f581e905bd 0x33dc032824503a2))) (q (q (w 0x1ad433d86450a1a 0x2cc36986d90eb6 0xe412c8c61068e 0x966438843703d7) (w 0x2b3c0e8817905bd 0x140c0d4875b04aa 0x4741618c610d72 0x21c421b803904b2)) (q (w 0xe2c225846f08da 0x1a143b181110802 0xc3c18b85b10ede 0xe3408d862e84b3) (w 0x1ad608887ae8c8b 0x120c28182cb158d 0x1b5438880b3068e 0xe3437586870c5e))))) (q (q (q (q (w 0xc5c01c841f073e 0x1d944528421061e 0x2f7263ec4010b62 0x22744284bdd8536) (w 0x120c0a7816899f3 0x218c31082e10e22 0x33e4401829b0236 0xe7c232876f0cd2)) (q (w 0x1d8c43884370072 0x96418b84010b62 0x1ad463e83c90246 0x229420f842104b2) (w 0x21c421b83c30eca 0x53e20085b10ec6 0x6f468ac0e50015 0x96c1498c1904f6))) (q (q (w 0x1fe260cc8310536 0x306660c8d178246 0x10dc63e8341029e 0xf0c12c876310e2) (w 0x1d94452841f0842 0x1fac35a84010b62 0xe41a08644829f 0x1f240b68bdc8787)) (q (w 0x19163f581230ffe 0x19143f283c31831 0x96435a814f135a 0x21c421b841f073e) (w 0x229421083170ec6 0x53e20085b10eca 0x1bac335867719f5 0x46c36442598d0e)))) (q (q (q (w 0x191614d891c8787 0xa140fc49ad81e2 0x19ec67d4bdd8eb6 0x141628286950cd6) (w 0xf0e01c839f0785 0x14143ad844b04b1 0x2f72059cd010166 0x96634a866f0896)) (q (w 0x47431782c3071a 0xcdc1b4833b0166 0xe41cf84010786 0x2f7614d82928a0b) (w 0x112c3ad824d0ffe 0x4f417281689833 0x1c443258483012e 0x25e343838d119a))) (q (q (w 0x74c2978cfd0d29 0xb9409d8168827b 0x19d436386330906 0x25c1e4834119ee) (w 0xe4200813d1832 0x9140e9819f0426 0x1fac09181d7047e 0x1a1428280130032)) (q (w 0x10dc1cf876f0cd2 0x10042d8876310e2 0x4ee2368ae0812f 0x33dc33a82cd0c65) (w 0x84c11f813b0682 0x4c00c81d703a6 0xcec059413d873e 0x4f41e1833706d2)))))) (q (q (q (q (q (w 0x1dbc34287630802 0x4f601c839f0b62 0xcec0d489590d91 0xcdc4a943c39a06) (w 0x48c09e45058622 0x229420f8421012e 0x1d8c43884370eca 0x53c3d784010b62)) (q (w 0xb0c12c40978222 0x100418885050c5e 0xe408e83c31a06 0x18bc668413d873e) (w 0x8e468788cc829f 0x694466425995be 0x8fc12c43c38682 0x33b465983c284b3))) (q (q (w 0x21b43b786850a06 0x16c43b189050eca 0x343c64f452f88ce 0x2b7c12c852f0c97) (w 0xe43b688ab1112 0x16c43b18871086e 0xc3c1cf84670802 0x1f3c4d6880484b3)) (q (w 0x1a561de8b5e8a5f 0x1a4c0f582bd0b95 0xaf43ad41eb8d2a 0x7ac08e8d0c8b97) (w 0x1db4455876f0d0a 0x21c421b8039073e 0x119c20085b10ec6 0xc3c18b847508e6)))) (q (q (q (w 0x2ca0f5c11104b2 0xc4419b8369027a 0xe7c438840110b2 0x2aa40eb40b38072) (w 0x1bcc009801916be 0x119c1cf868712b6 0x7ac0598695027b 0x1db4455876f0d0a)) (q (w 0x16c43b18871086e 0x107c21080970802 0x10042d88765114a 0x2ce0de8544812f) (w 0x364237847f12a5 0x96600782ba83d7 0xaee007801503ad 0x11fe3d9829b1005))) (q (q (w 0x19dc67b82f31a0d 0x74c11c823f0d16 0xe400780150576 0x1eec30989128d0f) (w 0x2f7234ac5cd0ff2 0x1bce40186c784b6 0x1b1a4acc25b0525 0x74c3d787ff033e)) (q (w 0x1a14670800f002a 0x192554c5b10ede 0x6cc56781d50142 0xd040b482ef05ca) (w 0x7ac1de83c9066e 0x189416186430cea 0x2aa406c8151029a 0x19343348685015e))))) (q (q (q (q (w 0x21c421b80390ede 0x19620085b10ec6 0x1ffa050c52f0f69 0xe320a6c7af0d8e) (w 0x8ec34541518616 0x75c18289e48477 0xf26009801904e6 0xb440e8821f0d15)) (q (w 0x2b3c17985f704e2 0x37406486270586 0xe7c1e4814e8a5f 0x1a2a0a7c42105a2) (w 0x33721e4c62705a2 0xe43438c910586 0x25c0918adf015e 0x22243b786850222))) (q (q (w 0x16c43b18871086e 0x2a84345464d8802 0x17141c6468783f6 0x2aa62fb85f5078e) (w 0x75c2ca8cb31a05 0xbec345817704e6 0x1a1e56f86871552 0x8e418286911551)) (q (w 0x17141e38cf095c3 0x75260cc5f50bee 0xc6c1b4833b0366 0x333c34586cf0cee) (w 0xb4c5708c1905e2 0x141417a89068367 0x5f40bb86c910ee 0x1acc127811d1186)))) (q (q (q (w 0xe4444876f0c7a 0xe7c3b18871086e 0x2294200841f0842 0x14ba43bc5b10eca) (w 0x17143ad452f95be 0xc3c1858505191a 0xf22483c0c90802 0x1acc56f898b0342)) (q (w 0x21c421b80390ede 0x16c43b188890802 0xf2632680c901ba 0x2b8600b830f1a01) (w 0x80e37882030ad1 0x21de461817b10ed 0x1dbc31e86850d0d 0x10841cf888910da))) (q (q (w 0x189c3b288a5083e 0x21c421b80390c5e 0x1a1e20085b10ec6 0x31f620e8a730ded) (w 0x33461b4833b19ed 0xc5c13982530d0d 0x10843b7863d02fa 0x16c43b288a50802)) (q (w 0x1a1456f81b28d0f 0xe7c43884370072 0x2294200841f0842 0x1dbc3b188890eca) (w 0xb3c68441b38b62 0x5f40bb81b308da 0xe7c438843702f6 0x2294200841f0842)))))))) (q (q (q (q (q (q (q (w 0x16c43b188890eca 0x9cc129814e8367 0x18f434281b3029f 0x10dc01c88890ede) (w 0x100420f876310e2 0x6ce2d88765114a 0x1a140d980390a5d 0x100443884370ede)) (q (w 0x6ce2d887631112 0x16c43b7863d10ed 0x6ce32681b30792 0x1a2c1e1867719ed) (w 0x21644ad42cf83a6 0x87c2fb43c390b6 0xda455081d5199e 0x119c64f8693119a))) (q (q (w 0x33a210fcadf08e2 0xf0c10f83c7066e 0x1dbc342817b02ee 0x108443884370072) (w 0x107c343847108ce 0x22243b288a50802 0x107c0a785ab0ec6 0x22943b7863d0d0a)) (q (w 0x10dc01c88890eca 0x10042d5876310e2 0x304468884e8829f 0xe43b688ab029e) (w 0x16ac3b18871086e 0x53e0d9864d0802 0x1a74225826b0eb5 0xb0c364833b0a0a)))) (q (q (q (w 0xe7c200817b02fa 0x19040eb41b38072 0x19d4567823d19a2 0x189c31282c30d16) (w 0x11345da421f8072 0xc1416786490716 0x75c1098acf048a 0x94410f801303a6)) (q (w 0xe7c16881b304e6 0x19a434286c50072 0x107c210876f0c7a 0x21c421b8765114a) (w 0x6ce20085b10ec6 0xcdc19d86930d39 0x9443498cfe84a3 0x46c0d9426b866e))) (q (q (w 0x1b9a0d9c111012e 0xb3e3ad82c90896 0xf0e23e846d0dd5 0x1f2211dc2410475) (w 0x74a120c833093a 0x1a2c11d82130c82 0xbbc345423b8c4e 0x19040ea42e585ca)) (q (w 0x1a2c0b48095043a 0x189c17282cb0296 0xcec1b48ae0812b 0x100413682ce8297) (w 0x33ca10ecc8d1822 0xb24567426d8712 0xb245678cbe859f 0x9b463082c305a2))))) (q (q (q (q (w 0x1a143b1821d04e2 0x1c6406d85ab0ede 0x2bc01c80dd1822 0xb442b4421d85aa) (w 0x5f437b8ad505aa 0x1d94436841b043a 0xe4608874d0b56 0xb44164821e843b)) (q (w 0x107405780dd04e2 0x1a143628401043a 0x16ac3b288a50ede 0x274411d81d0843b) (w 0x53c088821c843f 0x1d8c43884370366 0x1bb210ec4010b56 0xdcc67b82450736))) (q (q (w 0x338400780150576 0xcec0a5841d03d6 0x2b3a0a5c401066e 0xb0c04a83698596) (w 0x1a140578ce105ae 0x10dc01c876f0cd2 0x10042d5876310e2 0x1e3c0b8892a812b)) (q (w 0x1943f2879f0fc2 0x5c15d841d048a 0x304088814b012a 0x1dbc34281b3015e) (w 0x1db43718765114a 0x1d8c43884370072 0x19610e84010b56 0x107c210839f0d91)))) (q (q (q (w 0x112c15e86e6812b 0x5460a8841c8297 0x2bd2032c12300c9 0x6ce24084010b82) (w 0x10043ba836709d9 0x107210ec3370072 0x876200821d187a 0x141412985cb04d5)) (q (w 0x3044210840104a2 0x100423384711806 0x22ac10e42bb866e 0x10dc3b288a50eda) (w 0x10042d8876310e2 0x1a14687813c843b 0x10dc3b688ab0ede 0x10042d8876310e2))) (q (q (w 0x22ac67a413d843a 0x2bc06e86270eda 0x1d8c43884370072 0x343215ec4010b62) (w 0x10dc01c80af01ba 0x1d8c43883c98802 0x4f4210876d1156 0x16c43b288a50802)) (q (w 0x1b241cc84e4827b 0x107c20e80af01ba 0x22943b688ab027a 0x21c421b80390eca) (w 0x87420085b10ec6 0x9442e5413d80ca 0xa140d4864b04d6 0x10dc0cf87eb029a)))))) (q (q (q (q (q (w 0x1a1443888ab03a6 0x1db4000800f002a 0x16bc670876f0ec6 0x119c0a781110802) (w 0x19423a847308e2 0x337a09ec13d012e 0x21c420e8437002e 0x16ac3b28763114a)) (q (w 0x4f4593414d8802 0x1d34101413d80ca 0xc5c129862f029f 0x1084139847108e6) (w 0xe415e817d083e 0x18f43b18871086e 0x2294032886d0ede 0x4f420085b10eca))) (q (q (w 0x2acc6878ab0843b 0x11c423a8ce119c6 0x4f4032811108ce 0x1dbc342821d012e) (w 0x1db4455876510da 0x16c43b18871086e 0x2c9c03242518802 0x6cc640425184a2)) (q (w 0x10740a684e5062e 0xe41288473157e 0x229443888ab086e 0x1d943b1876d015e) (w 0x19408884010b62 0x19610e8097027a 0x1a3438a82d30905 0xbf44fc4097898e)))) (q (q (q (w 0x17342f287ff0ada 0x6ce3098832827b 0x107c1cf844f012d 0x1d9445284010842) (w 0x141204bc4b90b62 0x4f210ec30b067a 0x12b40d9883d0482 0x304209ec4b901b6)) (q (w 0xc2c120c38d0242 0x213a128c4c70982 0x25e0328097027a 0x214209ec5cf0729) (w 0x1bbc1364097812e 0x2abc169874b096a 0x113c1688ad50ad2 0x5f4200841f0de2))) (q (q (w 0x131c260824084d7 0x21b44528c7c8483 0xa1418a8240850b 0x1d9425c84010366) (w 0x21b4135884f0b62 0x1dbc31e8765114a 0x25c42880650b62 0x25c2648064812f)) (q (w 0x960128c06812f 0x48c04b41b38a4e 0x6a429c409785aa 0x4c1b481d68483) (w 0x33c408d862f0032 0x131c1cf8693071a 0x194227876f0d0a 0x1d94452841f0842))))) (q (q (q (q (w 0x19ba135c4010b62 0xdc40fc831b0d9e 0xf141df8033006e 0xdc0fc42858002) (w 0x1a4c4ad866f00a2 0x9ac028c001050a 0x107c210844f073e 0x1db434288a50dc6)) (q (w 0x10042d8876f0eca 0x19425c809700ca 0x200c23f891c84d7 0x1444a942858fde) (w 0x9ea028c4c1098e 0x1ffc12d87af0536 0x7aa15ec7eb0182 0x44415e41eb818e))) (q (q (w 0xdca135c26b012e 0x15b40cd42bd801e 0x9ae091826a867b 0xda633e85810729) (w 0x1d6a15ec39b0579 0x8040c3444b84aa 0x112e2e1844a8403 0x1e6a226c4b900c9)) (q (w 0x113e06087bb0c8a 0x1ffa23fc6450ff1 0x1ebc23f8bef0536 0x25c3f580c1089e) (w 0x113e16d844d0222 0x8e411f84c70275 0x113e091844e8277 0x1a1404b811b00a1)))) (q (q (q (w 0x10843b686e30ede 0x113c20f847d00ca 0x16c43b288a50802 0x4c09d81d680a3) (w 0x107c23e84210032 0x1a143b288a5089e 0x100403285b10ede 0x752028c26b00a2)) (q (w 0x140c67b413b8066 0x40078015154e 0x68c09d426b81be 0x193c32a862d159e) (w 0x2bc06fc0df189e 0x1074166831705b2 0x25c08884011682 0x1d94452876f0d0a))) (q (q (w 0x189a09dc5b100a2 0x131c37581a38242 0x1d9455f83170236 0x4ec22385b100a2) (w 0x19dc135444780ca 0x131c1e1426b8ca2 0x111c21080af04d6 0x1a1408880970802)) (q (w 0x1d9443688a50ede 0x19409d85b100a2 0x111e08e826b85b6 0x8ec34581a10c7d) (w 0x189c2d6876f0d0a 0x4ee16d813a8477 0x48416682d90475 0x68417482268477))))))) (q (q (q (q (q (q (w 0x1a2c56783cd0796 0x49431382c30786 0x8ec0bc850d0896 0x4442008317061e) (w 0x9ac2d687630ede 0x4ec223806500a2 0x89e2ed813a82f3 0x2acc16682d901bd)) (q (w 0x111c0bc8421044e 0x444200813b0902 0x22943b78685012e 0x1442d6876510da) (w 0x4ee0f5842081bf 0x1ff206fc0df109d 0x6ac244849906d2 0x1a540638627113a))) (q (q (w 0x11343b18905095a 0x131c3758317083e 0x1d94452841d062a 0x130402884010b62) (w 0x107c060864500ca 0x16c43b288a50802 0x28406381a282f3 0x1bac3d7847f02f2)) (q (w 0x19408884c70982 0xc5c20f80c1089a 0x1d94452841d062a 0x37c02884010b62) (w 0x19426480970fd6 0x1ed444e87b280a3 0x33e441940978f52 0x1134028846501be)))) (q (q (q (w 0x14609180650992 0x19624484990729 0x1ed4050c0d511fd 0x22944cf40df8fe2) (w 0x6ae12e830082f3 0x1f7a113cab91819 0xa6c35a415982b2 0x2d9c1cc838c8477)) (q (w 0x229420e80170e46 0x2d0420085ab0eca 0xc0603d879084d7 0x1ffc1b4c2db18b1) (w 0x229420e801704d2 0x2d0420085ab0eca 0xf3609188028787 0x48c3e943c38786))) (q (q (w 0x5661e18158888f 0x5c0ac82d506d1 0x1004452841f083a 0x1a3a0acc5ab0eca) (w 0xf321b4c2c905a2 0x1443eb415982b2 0x96c31a8b408787 0x112e0ac83cd8476)) (q (w 0x11363d480d50fc9 0x2d02227c44b12e5 0x944409447f8182 0x31b43e6816d0e06) (w 0x30406a80db0f66 0x1d94452841f083a 0x20dc22585ab0fde 0x564141844f0fb6))))) (q (q (q (q (w 0x56602884010972 0x9aa225c1230f41 0x1a52135c4b5095e 0x107c0678159022e) (w 0x10042d88765114a 0x2012135c44b04d6 0x9ae225826b022e 0x111a225c9130f91)) (q (w 0x20409a444f80a2 0x48c15289b50983 0x1ad4285844f0182 0x113e2008b7b1682) (w 0x11fc0c881ab04f9 0x1fe447287fb0c26 0x9a402888050fa6 0x12b425c844f0246))) (q (q (w 0x6ae1e686b502b2 0x1e7a227cd0b0f5d 0x131e4d0879b01b6 0x14163f380d50f55) (w 0x14be2268b95098d 0x1eec0b6849d09f5 0x1f7c3fc80db0c26 0x1d94452841f095a)) (q (w 0x9ac20081ab0b62 0x9ae09184b902b2 0x9ac2e1c1231009 0x14be2978b4084d7) (w 0x20cc2e5c16d0f91 0xa7c38145e581b6 0x179412887d7101e 0x229420f841d0182)))) (q (q (q (w 0x10043f585b10eca 0x9ac25c852f00a2 0x20520acc1590356 0x20e40b6870304a2) (w 0x30406d87cf18aa 0x1d94452841f083a 0x37c3f8829f0b62 0x6ac13581590fba)) (q (w 0x37e02884010866 0xbf400581b7051d 0x233c4c18c8f0312 0x4443d0415984b6) (w 0x12e441941ab8246 0x14444e87da84a3 0x323c0c48a4484d7 0x12e402887d50a5f))) (q (q (w 0x1dda2f2ca310476 0x6dc149463592aa 0x302407480fb0016 0x96c11d83c301f7) (w 0x4443cd463f9462 0x192646b82fc8c83 0x37c240863f0c81 0x19063248cca8c7f)) (q (w 0xa3a326c23b01e2 0x1ef2324c25b0c92 0x1f1c523833b0982 0x1f14324819f0372) (w 0x6dc5ee46499816 0x39407a800b0c9f 0x1d8c48286490cab 0x18fc326825b0b56)))))) (q (q (q (q (q (w 0x8ec06f84810786 0x44404b423b9462 0x49c1418284812f 0x9ac04b889d0caa) (w 0x28c412d85e50476 0x1fac06f84650972 0x38c0778c7e812f 0x2b1a11dc16d053e)) (q (w 0x140c31382530592 0x17964528421062e 0x213a04bc2d5012d 0x9442328097113a) (w 0x644647409781be 0x25e04b885081bf 0x136a128c30f0575 0x136e4fc89db07b6))) (q (q (w 0x1d6a31fc2fd1301 0x52e317850d0296 0xaec19b825114bd 0x52a128c4730802) (w 0x52e21082730b32 0x1f4c3db89ad0fa1 0x1fac0ac87fe8577 0x1eec29787b882b3)) (q (w 0x48c47282bb02b2 0x1ad4593847500a2 0x179441e4159812e 0xef41c08c9f0ab2) (w 0xcd42768cf507be 0x10042108309086e 0xf244078081114a 0x22ac20084370072)))) (q (q (q (w 0x11c423984670eda 0xe43b288a504a2 0x16ac3b18871086e 0x25c59381590802) (w 0x1eca0acc3c30d6a 0xb6c0a642518222 0x1d944528127083e 0x1fe20a6c4010b56)) (q (w 0xa9407881230c82 0x1f1a15dc7d50f86 0x19345fb87bd0676 0x13043ff85e584b6) (w 0x18d60b686348c83 0x19043e987b7148a 0x239424084650182 0x3c431a464180a2))) (q (q (w 0x18d63e987b7148a 0x13042f28b891369 0x193a2f2c0510c6a 0x3d43dd800b04b6) (w 0x18d42f280f101ca 0x100447286410842 0x1796240846500a2 0x1d43ca84e10015)) (q (w 0x1792270c06b00f6 0x229402882bb0246 0x1d8c43884370eca 0x53424084010b56) (w 0x1d447a8bf68577 0x30fc260812f0e8a 0x1f4447287df0476 0x1ee4091823b82da))))) (q (q (q (q (w 0x53424082bb0fca 0x16ac3b18871086e 0x14ba0a6c0510802 0x1443ea8d17054a) (w 0x1441e687d28577 0x288c2a68524879b 0x26d419d81910ffa 0x2474297c3090fe6)) (q (w 0x2294438841d086e 0x10042d587650ec6 0x11fc02888e50982 0x25c35a8123079a) (w 0x1d8c3a2897c879b 0x15b429385ab0a0e 0x107418489b1031a 0x1fbc02887d10802))) (q (q (w 0x1443e8863f1236 0x179423f84c08bcb 0x1443e888e50fbe 0x1ad40a683cd0246) (w 0xa121e6c09702b2 0x14bc09d4285824e 0x22944388437066e 0x16ac3b287630242)) (q (w 0xa1460486950fe6 0x119413584010982 0x5640a683cd0576 0x14435a88e5012e) (w 0x200c3a986f2850b 0xa1407280f5113a 0xf3415d846504d6 0x25c0ac86b5029a)))) (q (q (w 0x87409d426b8246 0x4ee2378401066e 0x13cc1f785890c11 0xc241c1837f0aa6) (w 0x130406081370842 0x1ee409d87e10102 0x21c421b83350476 0x16ac3b28763114a)) (q (w 0x1f7c31f81ef0802 0x46c02888e50fa2 0x1fbc30985cd0242 0x5341e6826b0fca) (w 0x48c04b81590d6a 0x29b 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289377796),(13,130868728892618215167950853),(14,990879889489076357),(15,101165808427141),(16,9187550532977523703905),(17,1044949476249747589),(18,98967322140813),(33,13825794191),(35,1035941177416278183),(40,66526292647977),(50,139103322218702),(51,21762140573662811898560516),(57,923348437818286213),(66,1261037034399662085),(69,62870636653085369849487496),(74,6896266878942124277306173086023684),(75,567520079878217813),(78,100067639189659),(80,4464526443738177118233),(89,8560329705973257527431),(90,108312298430598),(93,136901480063109),(111,125906363785385),(125,6789226077374672871581),(132,8412530502476195242009),(157,6896249548386147876785719255121926),(158,139105066926284),(165,309074350567722972650417013390340572982642309148590086),(166,9408406997671212654644),(167,8276104624689716081488280485699604),(168,1010261834146143828061303980105),(172,9408406997671883759701),(188,15385039471619370270793),(193,881501563282706316697627066372),(209,218258896732164),(211,143617668984422448746939432964),(213,12215058519),(216,30829748429675369062522886),(217,71335072983970160288530573),(223,70126220951332925597876358),(230,1720444884026376251),(231,8560118009300698333224),(236,3394583752915957219336),(243,1031445275242299525),(245,3431477246561202905094),(246,4575053767648745979932),(252,732948758531360015135107252228),(256,10773389486384832880644),(257,7383678602129042582834601429114900),(266,108210298300736012535848998),(270,27204041057644087159070738),(271,402911437705313977339673357268952100683780),(272,1396146124410445839),(275,108209708004949294739537960),(277,105015844151461),(279,136901614051380),(282,16040902799),(286,21475221521),(288,13208364209364596613161),(296,138548666662999),(299,12544222866021097775172),(300,1333088032240345093),(310,12839492374438441771036),(314,7674552683927042113669),(323,1771072098453726330888),(342,101167217746067),(344,9150400304462475493524),(347,170428262178854),(350,99135348649614610348023813),(353,222652312633348),(354,124258908332187),(359,222104905981993),(370,26575626284),(380,1720444885033271351),(382,140200551833772),(384,7379458821942680289296),(396,59488956659663841706005026728650768388),(414,76473302878739515617616004),(417,13134536697924198506501),(428,122060220784775),(436,27112415278),(443,815249400096071813),(454,224306412503116),(466,1153060607123661005),(480,33551012273072582468943916),(481,92367097618517),(484,871613154393576500822507167765),(499,12986944728738600427537),(501,544975691784421384),(502,3542180230654153293840),(506,1013429776953229513),(516,4095636594410358423596),(538,13909417045360365723689),(540,1126024165952250003),(547,100066833129512),(549,1153060609606819868),(550,8264952076524132671509),(551,98966247743509),(552,124826092304153396034289690),(558,122608030015634),(597,5192920848324896149781944565596316),(608,905324691513876628),(611,810733705034899477),(621,77380661434347724711051454),(622,139653010940118),(624,6678482547141717557264),(629,9445746397715132653728),(632,1139548159779528865),(638,9445746397715132317841),(642,8412526029114077519893),(652,77380587633865579531305157),(654,1049450876786745509),(670,210015244730455),(671,136904768299161),(716,11363649242107861958661),(717,9408970007006248550533),(737,139650191573079),(740,10920936384940078211079),(741,123705863905308),(752,1474589),(764,945894393560854486646461612094),(766,1589821251701587988),(774,9445881521098660233422),(784,213856219611140),(785,12544222866021097381908),(786,216055242866692),(787,218254266122244),(788,38386973855493776128655380),(789,124521868339641412000743429),(790,213858904293420),(791,224851335888900),(792,945855437886095507),(793,216057927548972),(795,3481897),(796,38387195238940657773371433),(797,128452426897000134244352014),(798,3547445),(799,1148519072331563177),(802,100617461899412),(803,3318029),(805,7139660749573321725711879493967878),(808,3252501),(809,1153060609606778989),(813,3449113),(815,3514649),(816,3547417),(818,3350811),(819,3383583),(820,3547423),(822,3252517),(824,3350821),(825,14094897809210108289103),(827,3252519),(829,3350823),(830,1148557009174143198),(832,2892073),(833,14094897809208564785231),(834,3547433),(836,216060075294796),(837,217707194990636),(839,222105241501740),(840,224854020571180),(841,222657145061452),(845,1480737233094692327419541605974025),(848,1955580071587468181512),(850,1391662868097286164),(851,1126026365982359730),(852,1724948482110406726),(854,1878068121400131634),(857,3547447),(858,1245271),(859,544961945942654984),(861,4422080338314117699579800034803847),(866,3547457),(867,100617462005913),(868,30225949719762040749342724),(869,990910129817165981),(870,3252549),(872,544992186337902630),(874,3252551),(875,3318087),(877,32644723786275777512284196),(879,141304358969468),(880,3481929),(881,3514697),(884,84627943580750642961260569),(885,217709342736460),(887,3318109),(888,107605761626495690282967060),(890,127008023158985),(892,8560320698775009263749),(893,141303955308668),(895,3579091739247865643028),(899,3449175),(901,136901614051382),(903,9335065928324669931654),(905,16912711733),(907,8560329705973257527465),(909,140754468700371),(912,138552827412505),(913,66526963794000),(914,1153060607929000084),(916,138001058799764),(917,1148519072331612332),(918,140754199961781),(920,126039925673850285035528260),(921,3481957),(924,33249260523574189116170278),(926,3449191),(927,3481959),(932,2990429),(935,136904768397465),(940,1391671665264181284),(942,12987660888501130109022),(943,1445681871416770596),(944,1720444882952609847),(947,8120680496),(948,1139534415213011092),(952,101167217918085),(953,9372067511108275445928),(955,564567155623429272985993978004),(956,3416445),(957,3136320334185749331972),(958,1585335794821480533),(959,1585320401457291293),(960,1585335794821480477),(1009,689132662241525788),(1012,1788082989398564889),(1056,9298185943824139460677),(1068,12618036868861838114889),(1069,12618036870511105556559),(1070,105015575691437),(1071,3579091732646768836616),(1072,3579091739243838603272),(1073,104465954169013),(1074,1720444885033271358),(1075,114860497212369227316109380),(1076,1720444882952806462),(1077,110511187443849),(1078,3416421),(1079,1148536116574019782),(1080,3383639),(1081,3383607),(1082,4612235513113774637133),(1084,1071984270166614182),(1085,126037305911851280644087876),(1086,1153061708313116883),(1087,959353042293014660),(1088,136904768167988),(1089,1153061709319864540),(1090,1531274456680013844),(1091,99516071190662),(1092,3383679),(1093,123709488226505),(1094,959382182840926341),(1095,968391031363379333),(1096,3137657),(1097,990909030104211609),(1098,1474716),(1099,140754603188444),(1100,4686022494356415168604),(1101,210562987049040),(1102,140204712927452),(1103,140204713124072),(1104,13245226167367962869833),(1105,11363577184513824161817),(1106,3416405),(1107,1950128461331185702),(1108,8707894651363880632489),(1109,3514721),(1110,127008023134409),(1111,115465033918161135642271814),(1112,1013427028241260745),(1113,140754603188460),(1114,122060220735623),(1115,1720444884831944759),(1116,3137857),(1117,837769048171552933),(1118,1139527817807241364),(1119,959379434061930644),(1120,1589840494832894014),(1121,1387138925356941332),(1122,136902688047273),(1123,9150274193224595308596),(1124,1603349094087557156),(1125,84122639433780),(1126,3320765255823988736044),(1128,117110337872019),(1129,959382182505652371),(1130,968384434159108228),(1132,544965795038658580),(1133,120960709206164),(1134,21475876912),(1135,1603336997244919844),(1136,21476401200),(1137,121510330744989),(1138,833250047327371304),(1139,1044947826982305928),(1140,1044962122310688903),(1141,3416373),(1142,1535756613347213332),(1143,25692699239112873404039188),(1144,25692699239113973116993556),(1145,30528992889958886600376340),(1147,945888956936517634263725096980),(1148,69827377684528),(1149,1139534415078654100),(1150,140754468700269),(1152,544982289659494420),(1153,1013428127350202503),(1154,3383655),(1155,562167573412603534570866997347470645829638),(1156,116010826260646),(1157,9335052421375286984858),(1158,139103053660317),(1159,1531270607113969684),(1160,140204712927445),(1162,828762947891282052),(1163,981901830849675412),(1164,9408961004756541432034),(1165,2793593),(1166,101167352160404),(1167,117110136283270),(1168,130306960736462),(1169,136904768413849),(1170,118211795779732),(1171,122060220809287),(1172,117108257235078),(1173,905311496300560529),(1174,108312969494662),(1175,130307430383781),(1176,1121498015665127448),(1177,9482765988852080984242),(1178,1396185707164614694),(1179,707149264137011332),(1180,86321931657350),(1181,1531274456545517588),(1182,6789163015433608175762),(1183,279249567927812104),(1184,9298203974172413362340),(1185,7268832414440585576582),(1186,8560320698775009566884),(1187,170427993727014),(1188,3579091732649990455304),(1189,3579082725450735730696),(1190,3579091732649990471688),(1191,1153061709319880926),(1192,4685896367176019271718),(1195,9298203974172413624516),(1196,101167352160422),(1198,828762948898160788),(1199,12618144956902162448454),(1200,2793801),(1201,1589804757013643302),(1202,9335097462319832735940),(1203,175930383720496),(1204,9335097462319832735908),(1205,108210298332287599078989862),(1206,1396149973036736550),(1207,13134545706772720951337),(1208,4686022487209388245054),(1209,1474685),(1210,99516339626118),(1211,1126024165750956215),(1212,3514711),(1213,226505905651804),(1215,3813567642067318199992365231652444036218953734),(1218,71335183677961894102401192),(1219,3579091739247999860806),(1220,1711437685778645084),(1221,1396185707164639270),(1222,1040455769877504071),(1223,1139534965237235890),(1224,3579091735399373381661),(1225,139644487065687),(1226,122112428582363844086906905),(1227,1612349146651058246),(1228,140204578291884),(1229,1278005),(1230,12101424440460527869977),(1233,136901614182452),(1234,136901614297140),(1235,193522570109020),(1236,118211661643980),(1237,15975263202941212065817),(1238,100617461932185),(1239,1616862093402554430),(1241,1753113),(1243,14020088513049064480837),(1244,21476286526),(1245,101167352160420),(1246,240188175608655739887695306760),(1247,17047216301),(1248,1490969),(1249,1121523316177813670),(1250,8707655931444088512657),(1251,1067469673342738564),(1252,136904768413877),(1253,77077544414117043620905126),(1254,25692699261640218597556232),(1255,114860497212369227316109332),(1256,31131979875570177766735876),(1257,21475229743),(1258,141304224751742),(1259,2629913),(1260,85767611424789),(1261,1153061709319880894),(1262,8117288054694178070661),(1263,136901480063140),(1264,136901949841589),(1265,9335097462319832473764),(1266,1720444882952634419),(1267,13909417040410885677094),(1268,1535771458297954312),(1269,139103053717710),(1270,828762948898037893),(1271,14899929301),(1272,1013428127752904902),(1273,1040455223679312073),(1274,14430027923),(1275,136904567234744),(1276,1153061709319749822),(1277,896317493198864519),(1278,139654017376430),(1279,38387490413869084560539692),(1280,15237474527328594370598),(1281,8781695141208258961583),(1282,136904701452472),(1283,69521167673649961752740008),(1284,9445881522747927675086),(1285,828754151395762311),(1286,9445872500153832251552),(1287,1265570875697807428),(1288,140754468946029),(1289,9445746396066401747101),(1290,101167352135719),(1291,136904701681848),(1292,828761848245624985),(1293,572025880273731646),(1294,117661166788679),(1295,959382182505652377),(1296,124806919266468),(1298,968391031027835033),(1299,1153060607928934560),(1300,140202833797318),(1301,8449626707038779580580),(1302,12101424440460393652241),(1303,1040432681274720391),(1304,1491031),(1305,8449437547608159715461),(1306,1076461478293684399),(1307,100617462079641),(1308,572017632124321840),(1309,9335183005970855272620),(1310,1612349146651205670),(1311,8560329696077853819015),(1312,140202833797330),(1313,9664077865),(1315,1612345298226036774),(1316,13208332683068834390054),(1317,66498779297098099254927508),(1318,1153045214430232671),(1319,1720444885033402430),(1320,210015244755031),(1321,8523817008),(1322,100066028134454),(1323,2140070035821533798404),(1324,1720444883154198590),(1325,139104060407987),(1326,16846086342),(1328,193520556802139),(1329,15090697706923012333576),(1330,4686035998008270356542),(1331,572010485097603134),(1332,1842002485842067460),(1333,14899929267),(1334,1531277205727518788),(1335,1585336894333083677),(1336,1585336894333083733),(1337,140754467790941),(1338,193520556793941),(1339,130307430523052),(1340,38386973855493776128589844),(1341,1148540514956067020),(1342,25389360799403214108672004),(1343,1026932878649893029),(1344,1720497661725851710),(1345,13208332681418425950249),(1346,21475287088),(1347,7674777890300112208007),(1348,990909030104211613),(1349,1139527817807437981),(1350,140204713124045),(1351,1148536116574019785),(1352,1139527817807634633),(1353,69825498578992),(1354,14094708658021262041135),(1355,99135643833552435346219033),(1356,8301940153461960220805),(1357,3137817),(1358,1878056575655616589),(1359,1720444884831576111),(1360,1720444882952527919),(1361,14021056788617746849869),(1362,153941627314184),(1363,13134536697925339521029),(1364,123324527485173324740878398),(1365,1400679964164538406),(1366,3320778767723590647824),(1367,4575283472122610548780),(1370,30528992813381748808515604),(1371,693271812246254257468029861894),(1372,196819494387719),(1373,4021840617514677665836),(1374,13909417045359224873001),(1375,1878069770868924493),(1376,13208364209366475923529),(1377,1261054627659587589),(1378,1148557008368713906),(1380,13209454080476299665487),(1381,127008492937348),(1382,66522131365896),(1383,222105241526313),(1384,1396220891536703526),(1385,1603340847884836932),(1387,9445872501803636400285),(1388,4575283473772683313201),(1389,37480722140567033904218156),(1390,175930383663151),(1391,210015244501051),(1393,69827377766492),(1394,118211594494087),(1395,122060220833990),(1396,107606942186589563183054925),(1397,8781695141208057897161),(1398,196819494412295),(1399,990910129817288852),(1400,13208332681418425835527),(1401,945824576877196547209141010476),(1403,1531292598890307652),(1404,1400689310483333182),(1405,1139540462862188716),(1406,2576175538225075449395465706487852),(1407,14899929159),(1408,8560329699926614810760),(1409,8412674679794329354372),(1410,196264503443464),(1411,981902929958609095),(1412,77078356174455570743861416),(1413,1824027674583752780),(1414,38386973868998523199995908),(1415,140204713124076),(1416,1720444885033402462),(1417,1044947826981871749),(1418,127008492937417),(1419,8560221605838304977032),(1420,136901614280758),(1421,70126110207823587592184006),(1422,8117490718327281189009),(1423,959367887847833757),(1424,69826371133488),(1425,139654017458350),(1426,12987985061900918005828),(1427,66526963810396),(1428,13209309965288424849455),(1429,13134644785966536564809),(1430,1067478469435760772),(1431,12027664488512367419431),(1432,1396172513025081391),(1433,193520556703823),(1434,140202431144134),(1435,3407993),(1436,66526963810384),(1437,1585320401457192977),(1438,139104932864184),(1439,140204444491960),(1440,544986138285875220),(1441,7416419879479216906373),(1442,55617265968618711317913673),(1443,12101519022649973981192),(1444,569517405582639575214889050260),(1445,6789226075723727536263),(1446,6789217058628868120709),(1447,38386973864499874327928852),(1448,968382783885336742),(1449,905307647540011140),(1450,1035950523265114246),(1451,126458267238547),(1452,101165338624009),(1453,828746454008995973),(1454,828750302635237511),(1455,193520556761168),(1456,1121526065091354820),(1457,14430150854),(1458,1121527164602982497),(1459,224855966556164),(1460,3320805789321354485764),(1461,120960709206212),(1462,1031445275242807497),(1463,1153060608667295957),(1464,12544240884268099248148),(1465,1603340847884836900),(1466,572025880273862718),(1467,1126026915805282482),(1468,120960574963845),(1470,887310293809660038),(1471,12544222866020157857817),(1472,1121523316177100897),(1473,12987079838376353505309),(1474,990909029500035205),(1475,9408884439714182586569),(1477,8117490718327281188997),(1478,70126147096801536703266948),(1479,9445872502353392214173),(1480,1031441426750709908),(1481,1139548160517644445),(1482,140204712927389),(1483,1139548160047939789),(1484,136902687924377),(1485,32644723813277031559643172),(1486,1139548161390157981),(1487,14430126287),(1488,1121495824964198548),(1489,1139528917520588948),(1490,140754200355017),(1491,117112082899092),(1492,15385147574503101579341),(1493,175926021529617),(1494,1720444884832075831),(1495,140754200355045),(1496,140204444549345),(1497,130307430326444),(1499,75264155684704446714396840),(1500,1616862088905768998),(1501,1139528917520589001),(1502,1139527817807241369),(1503,1139528917520195737),(1504,16846143703),(1505,8302034753246612496544),(1506,8449622213886123122823),(1507,66524614565905),(1508,66524144803857),(1509,572025880273731639),(1510,1031445275242733716),(1511,8449599694788474871961),(1512,968373436022988947),(1513,123709488226439),(1514,1031441426146336915),(1515,7674750867053080682629),(1516,14899962071),(1517,127008023060627),(1519,4685968444013859700798),(1520,75264155698215245596508328),(1521,64987400661665223802036359),(1522,905311496300560519),(1523,193520556802135),(1524,990910129817165977),(1525,1031445275377049801),(1526,905324690909896839),(1527,1013411081765462164),(1528,140204713124024),(1529,881490688558824548731148017732),(1530,1139534415078768836),(1531,1040432681274720425),(1532,7859141737249454194841),(1533,968375087236456583),(1534,1144037465621381325),(1535,1121522214787014809),(1536,139105000063069),(1537,1837521980522930254),(1538,905324691513933977),(1541,1031424932129874068),(1542,886453927976544622506294968326),(1543,1040457421293019305),(1544,1842018980395655174),(1545,117110136324243),(1546,123709689569481),(1547,1139532205316579349),(1548,63473212971787544124152450113423786012),(1549,8449626711987856973988),(1550,8744783632610385698964),(1551,26296276646654006083600388),(1552,12027736547755672788998),(1553,3579078225700204462100),(1554,13134536697925339783204),(1555,75324666880020),(1556,1603411766250586148),(1557,4685909894469320687636),(1558,9335065929424987136153),(1559,1544804494867841062),(1560,9335097462319832539309),(1561,1031442526463664276),(1562,1071983720276877513),(1563,12101555048698482335814),(1564,140754199945369),(1565,38388006954235494054682697),(1567,6752269527285920596103),(1568,136904768413865),(1569,77380587534779236272545940),(1570,1139547610023387289),(1571,905316444572688532),(1572,1153045214430617760),(1573,307037240588872628475169177628),(1574,13208868674097728208934),(1575,15717068780756244143063044),(1576,828761847977156755),(1577,959367887847833753),(1579,109957673000977),(1581,126041880375618785197236244),(1582,122060220457095),(1583,8191322730618124664967),(1584,30830486416546749686530052),(1585,123709689569425),(1586,193520556818509),(1587,136904567087273),(1588,126452360929359),(1589,30829305680793252013326340),(1590,9297992271997732044824),(1591,191870819483724),(1592,1121523314298642585),(1593,1071983720276615337),(1594,901327947572958998693593579561),(1595,8117549279416625111173),(1596,30224768984008543076139012),(1597,17531416839961858464342022),(1601,948300457214053257685785829461),(1602,14899929235),(1603,11363649242107862130708),(1604,8744747577974843482260),(1605,12618144951404268740681),(1608,1918587497650908610564),(1609,8449433044008532385925),(1610,9408965508355497320620),(1611,222854899623056136557652131844),(1612,990909029500002437),(1613,10920927384338698674184),(1614,1071984270166999175),(1615,30830929165428868883472390),(1616,11437445230550093045801),(1617,7748194943148349920961368431214636),(1618,824258248618221716),(1619,707149263868592262),(1620,117110270763161),(1621,4686017981958345646118),(1622,1139534415213011140),(1623,1139534415213011077),(1624,999917327125766310),(1625,195719848542253),(1626,27447959598),(1627,124826276812127629019258942),(1628,31131795439656287464644612),(1629,1711436585126027349),(1630,8227819880551750754342),(1632,12544240880419607224340),(1633,14093884496543895789647),(1634,12544348975607361216585),(1635,210015244632123),(1636,8302034753246343725201),(1638,1585320400853270605),(1639,222109872152620),(1641,1612356293946564646),(1642,13209454080476232441935),(1643,1612345298024652847),(1644,959367885968441477),(1645,14647097629632178044934),(1650,1842020080041476100),(1651,1148557008301703358),(1653,15237452008780970213426),(1655,14093884498192559104071),(1659,732949363068065805943653335046),(1660,139103322210430),(1666,5679322300002535115858750786912262),(1672,123323420545420914487631943),(1673,519972560198383188518458534757136586940441),(1674,815235655193903236),(1675,123157516910679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753178,get4 s2753178 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753178 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ee4188c0f105d 0x1a3a0acc1591065 0x3543d7426b8592 0x21046078848850b) (w 0x5b40b8878c8577 0xf3611e836882e3 0x36c4018b950f75 0x1274644888287df)) (q (w 0xf343cc447f8c26 0x98c5fb87c689e7 0x11fc3de800b0676 0x4bc03a807b09e6) (w 0xfbc14f8c3f0c7e 0x1443eb85cb188e 0xb542d8876f0d8a 0x37416180db0182))) (q (q (w 0x10dc09180c90072 0x10042d8876310e2 0x5340ac86b5012e 0x11fe16985ca87df) (w 0x49c6368c051025 0x100420f8465113a 0x227415d880289e7 0xcd427983650676)) (q (w 0x1004210841f08ca 0x10dc16a847f0786 0x1ad404b876310e2 0x229420083ef02b2) (w 0x5660a685b10eca 0x52c00c82d118f1 0x564127811d1186 0xb541f7841f0842)))) (q (q (q (w 0x229443884370072 0x1dbc3b287630c7a 0x144200814d0b62 0x96c5fb4097812e) (w 0x25e04b88508297 0x31945b383bd0719 0x12dc06984ed14e2 0x56616381f4829b)) (q (w 0x31c0f5862f02a1 0xc4464b40c781b2 0x7ae264809682a3 0xaee472891d0fa5) (w 0xf1c64f82d713fd 0x46c2fb821d07df 0x1edc237839f05e6 0x3040788b410842))) (q (q (w 0x10dc01c81230576 0x100435a81eb15be 0x21c43b288a500a2 0x25c2d587631112) (w 0x314069862e843b 0x1eb460787aa8577 0x13ce260880c88df 0x16ac3b1888914a1)) (q (w 0xe6c1b9452f812e 0x324415e8c188bcb 0x17140a880c7083a 0x1d94452853d05e6) (w 0xe43b686e31112 0x322c057852f086e 0x16ac3b188710802 0x31e0f58127012e))))) (q (q (q (q (w 0xfa429e88c909c1 0x4d400780151292 0x2e0c5938c910836 0x22243b2886d018e) (w 0x10dc01c876d1156 0x874152812703d6 0x16ac3b188710802 0x4ec60c40c7812e)) (q (w 0x4ee52882f30236 0xe7c1b384ed0072 0x22940638b410842 0x1db445588890eca) (w 0x1d8c4388401086e 0x31e04b81eb0b56 0x10dc01c88890275 0x10841cf876310e2))) (q (q (w 0x16ac3b288a50802 0x2d7c04b80c11682 0x31c060842106ce 0x1db44558765114a) (w 0x21c420081eb086e 0x1fca063c5ab0ec6 0xa942798c0b0982 0x18bc00b83428277)) (q (w 0xf1c09d8ae9071a 0xbcc2c685c50bee 0x1d9443688a50a7a 0x10dc01c821d1112) (w 0x16ac3b188710802 0x25c0f580af018e 0x46c3178aa8857b 0x222409d831705e6)))) (q (q (q (w 0x21c420084370072 0xaf45a08421073e 0x1d8c2008765114a 0x87404b81eb0b56) (w 0xfbc60c413b818e 0x14f417985c50bee 0xe44448adf14a2 0x1d8c4388401086e)) (q (w 0x8761cf80970b56 0x108410e8b830f91 0x4ec06080f11682 0x22ac3b288a5018e) (w 0x16ac20081eb0eda 0x1fac09186b5012e 0x9a42268900818f 0x4bc1b983008277))) (q (q (w 0x2aa403181710736 0x1b1409382f3079a 0x1b8c3b188890ede 0x190c26085ab0eda) (w 0xe431282c30c5e 0x30406480db01ba 0x22944388421086e 0x10042d587650ec6)) (q (w 0x7ac063809700a2 0xf343c94171853e 0x18bc68887c302d6 0x37401c81330586) (w 0x10dc06080c901b6 0x229443888ab0842 0x1d943b1876d0d8a 0x31c20085ab0ede)))))) (q (q (q (q (q (w 0x5c60b8829f03d6 0xf3455480630bc9 0x190c62387f305e6 0x1894161862f02da) (w 0x36c06e80390f76 0x108421b80c10192 0x229443888890dc6 0x1d943b1876d0d8a)) (q (w 0x14420085ab0ede 0x49c0f580c7012e 0xf24210421d82e2 0x1db445288711156) (w 0x1fe42d587650ec6 0x31c2008171043a 0x15ec135417183d6 0xe6c1b9834705a2))) (q (q (w 0xf342fb8aa900c6 0x1b4c388826d05e6 0x1884161862f0c86 0x36c06e80390c4a) (w 0x108421b80d50192 0x229443888890dc6 0x1d943b1876d0d8a 0x14420085ab0ede)) (q (w 0x14bc0f580c7012e 0x18bc688405189c6 0x10dc06480dd0072 0x229443888ab0842) (w 0x16ac3b287630eda 0x18e0f580c70802 0x5c403180510275 0x3062028c0c70802)))) (q (q (q (w 0x18e1cf82d305e6 0x21c421b888909c6 0x25c2d587630802 0x14429781eb018e) (w 0x222403180968277 0x16ac3b18871086e 0x18e06381eb0802 0x106c689810b1a09)) (q (w 0x18a0b8c039073e 0xd9c3b688ab16be 0x16ac3b18871086e 0x14429781eb0802) (w 0x333c4ff85f680c7 0x8761cf869305a2 0x872135c5c50a79 0x13b4418421d8682))) (q (q (w 0x17dc17082950372 0x87464f83bd078e 0xa7c1cf8adf04d6 0x22ac21b80630072) (w 0x1d8c3b688711112 0x31c04b84010b56 0x18e09d805103d6 0x8ec2338b6908dd)) (q (w 0x10dc64583350676 0xe7c188830f0802 0x5c60b887a88477 0x5c4233821d0c95) (w 0x10dc01c839f15be 0x22243b786610802 0x21c411d876d1156 0x18c06385ab0ec6))))) (q (q (q (q (w 0x25c0f580510276 0x59422840518ffe 0x241c0a88aa90b22 0x32420e830b1916) (w 0x10dc01c8c111112 0x18e200841f10e2 0x5b409783cd0601 0xe416180630f7a)) (q (w 0x1b1443884c1086e 0x25c2d5876f0ec6 0x324060829f03d6 0x246c20f80dd01b6) (w 0x4ee06380510802 0xe43c982c30799 0x4cc3e1843702d6 0x36c06e86c510e2))) (q (q (w 0x1dbc3b180c10192 0x31c2d58b41164e 0x7ac14f813b0802 0x15641c0413b80a2) (w 0xc541fd807f0a0a 0xbcc1e68aa90f16 0x1fe19a830904d2 0x1e8c03f8b270f51)) (q (w 0xe460882c300c6 0x21c4444841d086e 0x32406e86c5114a 0x2d043b787650ec6) (w 0x2840f580970b56 0x4ec20080c700a2 0x4ee0b68c4680ff 0x1fcc09d8b270ff1)))) (q (q (q (w 0x36c45287bb00c6 0x2d043b287630182 0x1e840f580970b56 0x31c02880a100fe) (w 0x612028c3c30802 0xdb2031c27303fe 0x2a543b3407f8736 0x48c028409785da)) (q (w 0x2864fe854280a3 0x6d414782ff10a1 0x4ee48e87ea818f 0x59624084730f85) (w 0x10da0b8c23313f9 0x10044bc88ab029a 0x6161798a78829b 0x17f20f5c0511099))) (q (q (w 0x8762008b8308ea 0x1f2207dc25b01f5 0x9ae427823b85b6 0x142405c8a3b0b4d) (w 0x277c06f81050312 0x2474443826b0176 0x10640a58293036e 0x1fac07d81eb04b6)) (q (w 0x416308889681f7 0x154443c81710e2d 0x52e14985a3052a 0x278a0b8c6a914a1) (w 0xa643f6426d831a 0x3ee02880fb0542 0x1ffa15ec56d03e9 0x20ca07dc12301f6))))))) (q (q (q (q (q (q (w 0x12043e44301967a 0x148c01589c68683 0xbc443243438a4a 0xa0412e88ba868f) (w 0x45c3ff438184f6 0x122c24d83948787 0xf265f9841c878f 0x17a21e6c1231001)) (q (w 0x114c25343ef827a 0x114659f885087f7 0x9bc289446f9066 0x229443686ad0842) (w 0x122e0c088f084df 0xd8a260c2d501f5 0x13861c18387079e 0x52a260c4c1109d))) (q (q (w 0x26bc51e414b8372 0x14be4fd800a89e7 0x70a2e2c0db0439 0x11b446641c38452) (w 0x1434210422988fa 0x179615085b88a1b 0x9cc04a80190841 0x122a04ac8eb114a)) (q (w 0x199c0b4448b862e 0x136a2fec13f0d7a 0x17a42b6849105fa 0x185c41944db9166) (w 0x19060f584c10c6b 0x7ac32086111325 0x27fc2fc46438982 0x29d456f8c6505a2)))) (q (q (q (w 0x1cfc38e878705e6 0x10dc384887112f2 0x52c4228b99143a 0x10cc3d787ff0556) (w 0x13040f586110802 0x1bec07d86430c82 0x48c0f584c10bb2 0x179451840fb8222)) (q (w 0x2aa207dc0fb03d6 0x16f41e4414b9906 0xc3c452886d04de 0x241418c426f8a06) (w 0x5f418788ee8793 0x1796476841e8983 0x32822fcc68103ad 0xfa4516464185da))) (q (q (w 0x1cbc34283c88c87 0x140c0be85110e6e 0xf6c4fc43c9849e 0x902288c5cd0c16) (w 0x27e42bb84ad1142 0x182e19d85cd0c16 0x80e475886d0405 0x1304324c59511e5)) (q (w 0x1bc2260c17d061e 0x1c0437e863d0e66 0x193622983948c97 0x16d2327c8fd0de1) (w 0x1a942cc46558aaa 0xe2c0a5466781ba 0x3746088c610712 0x148419e85248297))))) (q (q (q (q (w 0xc9c0cc8524867b 0x1cfc55383188713 0x1aac357886d0c6e 0xe2e127817d0a06) (w 0x21b420f8a730de1 0x1512340c8eb114a 0xc7c4b240a18142 0x1a36554895e8d0f)) (q (w 0xb440d08adf0d1d 0x25e435987871316 0x17940a5895f0e1a 0xbb40be86670586) (w 0x100412784b7024a 0x8942fe414b823a 0x1a3c3318b2111ba 0x4841618003159e))) (q (q (w 0xbcc16882c914ce 0x32406e85c5096e 0x21c4444868c8007 0x122c139862f0d3e) (w 0xbb408e824f0802 0x35437f4225896e 0x1ccc5b3814e8917 0x107c38086fd0c7a)) (q (w 0x140c4798315062e 0x53e06a840102fa 0xe2e176838b1941 0x25fa0a5c14b0ff9) (w 0x308c08a84710e0a 0x354245868111e6 0x122e281817d0802 0x119c3998aaf16e5)))) (q (q (q (w 0x94c13985e50d46 0xc5c16882c9043e 0x140c0be88f3062a 0x1cec55c885b043f) (w 0x1004340867f0e0a 0x12dc24585030bb2 0x27445678b9a8917 0x228c16482530586)) (q (w 0x2dcc39b863d05a2 0x53c23285ed0ac6 0x140c47983170bb2 0x53e200817d0242) (w 0x27441618acf0e71 0xb2408a810b13fe 0xc5418b8c2305a2 0x140c200817d11e6))) (q (q (w 0x107c2338aae8bfb 0x23ac452886d0de2 0x216c01c821f0cfe 0x23cc18a85d912be) (w 0xb44281840102fa 0x2ae41298620843f 0x80c39f82730e86 0x1c3438287090c7a)) (q (w 0x176410f850302fa 0x5f44798315062e 0x80e2fe85030802 0x2cc408e82e3183d) (w 0x5dc0bd86b31942 0x100420f85e50e02 0xb9c4ff4177849e 0x2b0210fc5f50be2)))))) (q (q (q (q (q (w 0x87c2c685c713fe 0x119c39f878705a2 0x18a4384897908e2 0x1b6a171c33b10b2) (w 0x48c3fd45c782fa 0x188619d86388bfb 0x17a42b184650b8d 0x4f22e3c5cd161e)) (q (w 0x48c3fe413d9892 0x198e5d2880e8c73 0x16544288c29161d 0x1bf4399817d0bca) (w 0xa8c2dc45e5883e 0x1eac0bb87fb0ccf 0x100408885e51076 0x18e2340c833030a))) (q (q (w 0x18e63d685b90546 0x158c2dc83c90e15 0x18e442887af161e 0x1eb231cc0d501ba) (w 0x1ffa0a5c14b0cce 0xe2c346c7af0cce 0x52e06a814b0d2b 0x11341c586670ff1)) (q (w 0x52e31c814b1062 0x18e628286670bf9 0x119433186810296 0x17a42e688508297) (w 0x20cc24588448d03 0x52c3318681107a 0x173432983c88917 0x37442888450d1a)))) (q (q (q (w 0x52c245866301aa 0x21120a5c48b0c72 0x20f406a86398d2a 0x52e24586630296) (w 0x53e422814f0c71 0x33e2245c58913b5 0x179620085e508ca 0x1fec62281110f55)) (q (w 0x119444e465382ee 0x179441d88430ca6 0x53c41e45e58cc6 0x53e0a585e50cc6) (w 0x5b42f48a0d0279 0x225c24e88150f6a 0x52c24e814f01aa 0x17960b68c42827b))) (q (q (w 0x3540608ba50f46 0x31142fe4653893a 0x4f432986390a0a 0x1f240a5814f01aa) (w 0x111a09ec14f01b6 0x52e088879d0cce 0x52a0a7cc4907dd 0x80c422413d827a)) (q (w 0x494112414b907a 0x6160be818508e2 0x6143ff8c710295 0x444407883d0f5e) (w 0x61616183688297 0x185c4ea814b1065 0xc419414b827a 0x52c4ea86170407))))) (q (q (q (q (w 0x203a09ec7d7027a 0x174415e414b8caa 0xaf620086fe844b 0x170a0a5c14b0279) (w 0x205408887b517fe 0xfbe09e814b0c22 0x1ad2223c5cd09b5 0x2e0442244db97fe)) (q (w 0x1aac3c18ca10bee 0xbb4092811d012a 0x100426d87ff049e 0x203c3eb84b70a16) (w 0x1f5a04ac6171066 0x345a001c0950006 0xc226880b17fe 0xfbc0a58617012a))) (q (q (w 0x19342f44003827a 0xc3f54095951a 0x221423285e88007 0x211442c8705114a) (w 0x20f442885cd175e 0x217a092c4010982 0x171c41e413d80c2 0x52e4288401175e)) (q (w 0xfbe30582e11941 0x20f41f784470ffd 0x1c3438286b304de 0x1f240a5884510b2) (w 0x138c200843310a2 0x1f5c25c812501b6 0x13045d7883c824b 0x36c225414b8802)))) (q (q (q (w 0x214441985cd0296 0x8942f6426f824a 0x2e7441942258bd2 0xb4c3e143ef8b9a) (w 0x1ffc62286b4888f 0x21142f4846502ee 0x144424541778b9a 0xfbc0bb84468897)) (q (w 0x311409187ba82ef 0x36c1f784c70f86 0x494137885102ee 0x130441e41258fae) (w 0x16f42f441778802 0x119c3c382d1043e 0x18a44bc846508e2 0x1004422833b10b2))) (q (q (w 0x494419814b096e 0x7d42b885ec843f 0xfbe197833c84df 0xc440c24007800e) (w 0x8444e681150216 0x1ebc112833b00c2 0x12740bb8401108a 0x93c0d48c2e82ef)) (q (w 0x89642287ff10b2 0x31140b684fb095a 0x266c200849d02ee 0x52e092821f0296) (w 0x52a0bbc1250406 0x12742f2421f889e 0x2ebc06d80c10f92 0x87e0bb814b043e)))))))) (q (q (q (q (q (q (q (w 0x89424e816d1499 0x87c2278c450f92 0x10040a580db02ee 0x18aa092c7d7024a) (w 0x21c02c817b0622 0x11c444486470586 0x91411c85f70d1e 0x46c16882c90dfe)) (q (w 0x15dc59082f30242 0x20f42e284b716ca 0x21e41984010982 0x100404382e31089) (w 0x185c1018833096e 0x1fac3eb812513aa 0x160c50140038006 0xfdc04683b8810f))) (q (q (w 0x4862b5831f094a 0x2132092c0ef13b9 0x117c20b414b8006 0x25dc16380bd817a) (w 0x96c649417784c2 0x7f60fe8ada8407 0x24f210ac1ad0429 0x5f418c421f853e)) (q (w 0x147c1058bb2844b 0x167c2f585a5085e 0x3fc14084a304f6 0xc665c78ad685c7) (w 0x2e921fbcb0910a1 0xaa459f444d8c2e 0xbf42b68b0e889f 0x96c14e82911612)))) (q (q (q (w 0x9a4088893088bf 0x21445f887af022e 0xaa45f8448b8006 0x122e00188510916) (w 0x1ebc4d6821d0f91 0xc14e83010222 0x211210eca310916 0x872180c8330c42)) (q (w 0x174094421d81f6 0x241431b82248917 0x87610e81ea844b 0x2472260c4d509d5) (w 0xc0d580c1053a 0x247400141ab843a 0x6ac151821d0182 0x2b7c0f641ab9462))) (q (q (w 0xbcc1838239047e 0x33c0a686c30f0e 0x8742ec87b101aa 0x1912067c4b70fb2) (w 0x52c1e6821d0182 0x6ac41a8855019e 0x5364ec87ae819f 0x1cb20d5c45f0ffd)) (q (w 0x6ac0a543cd8c22 0x6ae0d488448297 0x213406781230295 0x1c60388130819f) (w 0x2e742cf8b1904f5 0x16d20a5c0c1029a 0x48c0a5445f8c2e 0xe00180cf043a))))) (q (q (q (q (w 0xc0918c450ffd 0x2cc2001c84d019e 0x33e176857b15f2 0xe02880fb0005) (w 0xa4207dc3990d91 0x3740c2414b8b46 0x1ebc040880e843b 0x1840be86a0898f)) (q (w 0x23ac436864e89ab 0x13ae001881a89b7 0x1a4c6108449086d 0x23ac62d45058dae) (w 0x15c622f88328a23 0x82c2f180291495 0x25142da8521067a 0x12e43ae433d8646))) (q (q (w 0x22f22cfc8510b9a 0x10c22e1c0eb081e 0x171619686f90052 0x7d22e3c0611599) (w 0xbc43b345e58376 0x15ac19485268bfb 0x18a62a88c408c17 0x18ae16582d70d1d)) (q (w 0x6042cc831311bd 0x128c38d88bc8c73 0xcd42bb88ae8c8f 0x75a326cc0f18e6) (w 0xca41ca464f84e2 0x198e30b87248ca7 0x2332327c6850c9d 0x263421b468188f2)))) (q (q (q (w 0x1ad4079899a8d1b 0x87e0b6821e8d2b 0xf7c32983db09f1 0x1041b985610a8e) (w 0x6f4098804b11d2 0x1586218830906ca 0x158234ec02702c5 0x2c2d7876d0dc6)) (q (w 0x5b410f869d109a 0x103c2d084310f92 0xb4c24a842b081a 0x87e34a86b51066) (w 0x203c0b68be50e1d 0x1a5435a821f0f92 0x191c223421f85a6 0x87e34a821f0c3a))) (q (q (w 0x111e434868d0bed 0x87e518821f0fd5 0xe942ce833117e9 0x4ac2a484ff0bd2) (w 0x125430b844d01ee 0x4ae3318b3d08be 0x87e35a821f1066 0xe96246840d0851)) (q (w 0x169a0a1c143058d 0x7bc42e42c7881a 0x1a362b583948ac3 0x1a1431e8259190d) (w 0x5f41e48b730e6e 0xf2650881a9049e 0x1a564828a151491 0x14662e785190749)))))) (q (q (q (q (q (w 0x1a761f283e10719 0x6a350c693159d 0x6e0bf831300b2 0xc4e1f2847909dd) (w 0xba423cc239060d 0x140c56446a58c56 0x11e617884788d53 0x167a18cc3190f91)) (q (w 0x167e2d9876d1156 0x14f218cc3190fd5 0x16cc3b188890b7a 0x12dc27484650bd2) (w 0x16cc3b688ab0b3e 0x46c0d1459f9066 0x68e63784848237 0x1ab62518c1d1725))) (q (q (w 0x21208ec11d19c9 0x55400d46c980aa 0x13a43b7811d02a6 0x6e2d7876d1156) (w 0x1ffa08ec3ff1125 0xb4c3f5801b1952 0x3194274846b071a 0x6e2d7876d1156)) (q (w 0x2eac3ff82e90c55 0x1a4c00d8aad1952 0x13b4632876f0d8a 0x1db445584e908d6) (w 0x6e16987eb0b5e 0x6c1de811d086d 0xb4c3b188710fd6 0x13a423284ed0fae)))) (q (q (q (w 0x6e2d7876d1156 0x17343e480f30d59 0x14143a68c74823b 0xb241b482d10d22) (w 0x8f44d68b3b0fd6 0xe40b58a310f2e 0x312c2038437023a 0x1dbc36280030bb2)) (q (w 0x1d8c438876510da 0x2ce42d7876d1156 0x1db44558be70f92 0x167c2d4861d0b5e) (w 0x31943eb801b09c6 0x4762d7876d1156 0x10dc3e483ff1779 0x6c08e8b39077a))) (q (q (w 0x6e2d7876310e2 0x6a08ec2390ecd 0x1ab200dc6b50972 0x20f20a9c0f302d6) (w 0x152c1c3401b8036 0xba6079843082ab 0x164c29981a50afd 0x21c442c833b1402)) (q (w 0x232c6524505920a 0x33dc0ba817b0fd6 0x46c00080590a0a 0x1a4c37586790eaa) (w 0xc2f787ff0fae 0x11ac1f0861d0972 0x16a40918be716be 0x1d8c3b7868509c6))))) (q (q (q (q (w 0x16cc3b688ab0626 0xcec2c9822680b3 0x1642cf422790b2 0x11ac274405989c6) (w 0x1644074505895e 0x19e65a9837e80b3 0x2db41ff8437066a 0x13b423283df1932)) (q (w 0x22ac3b1887109d2 0x1ab65ea83230eda 0x1ab22f0cbcf0bc1 0x16cc02c86ad8972) (w 0x6f402440598036 0x2c1ca80690136 0x10e40b18089011a 0x141c0b580f31462))) (q (q (w 0x10dc42c8335108a 0x312c3cb8445080e 0x13b463283e907c2 0x21c400185d909d2) (w 0x17343b688ab0ec6 0x12e43e484a3101e 0x187402c85b30036 0x1ab4271859f0b52)) (q (w 0x6e35a85b30036 0x17da024c0d70c71 0xa941c0405985f6 0x12408d86ea8137) (w 0x294c550862a8093 0x1fac465809a81af 0x12628280488137 0x1f24079816b025d)))) (q (q (q (w 0x35c12d80c68237 0xc02487eb0136 0x1d94436876f0c7a 0x1a4c14f87631112) (w 0x13b41f08c650a0a 0x46c2d9876d1156 0x1ffc3cb829f00f6 0x13b400d83e9107a)) (q (w 0x48c2d9876d1156 0x131c46581348093 0x26e0e288e5024e 0x6c091804905a6) (w 0x3cc09a40c78006 0x1ffc26387c9053e 0x12406380d7824e 0x2142024c01b0246))) (q (q (w 0x1534326826d0c7e 0x19ec11388450a0e 0x11ac3ff829f071a 0x13b42748c6507c2) (w 0x22244828871038a 0x16cc3b688ab0ec6 0x31e09180490036 0x1e5c14f807b0235)) (q (w 0x31c27683e90ffe 0x1db4455801b0246 0x15641c340c78b66 0x131c40783230237) (w 0x20408d4127824e 0xf7c093411b8646 0x1db4455801b09da 0x12e406380490b66))))))) (q (q (q (q (q (q (w 0x251200dc1110f5e 0x163c42c40498ab2 0x2224438853d0992 0x49e00d8832818f) (w 0x1d8c48880c710a1 0x4be093880f0b66 0x2112113c0f71719 0x136c59b412f825e)) (q (w 0xc41e87af1196 0x49c24a87250182 0xba43e4426d8fae 0x1fac4b782d30612) (w 0x10d443687ff1952 0x1ebc42885ad0eca 0x9b43098495107a 0x9b608881270fae))) (q (q (w 0x1ebc17485e10f91 0x9b408884950646 0x4be422812f024e 0x9b6093891110a1) (w 0x31c04d82d301ad 0x1ebc00185ab0ec6 0x26e097812304da 0x26a063c16f1991)) (q (w 0x7b204dc8450222 0x227410f40d79966 0x6e04d84950036 0xb413f409b824e) (w 0xb644985a501f2 0x23ec0168b2d0bd5 0x1254449859d01f2 0x9fa016c1270136)))) (q (q (q (w 0xc74097c5eb125e 0x23ec2ce85a5005a 0x26c24a80f91126 0xb608887af024e) (w 0x26e2f5851f04fd 0x26a10fc32d0a4d 0x224c47d859d0b4a 0x87a04dc49501f2)) (q (w 0x26c35a421f8332 0x6e01681270036 0x188442a85cd0791 0x20fc3ec88470fda) (w 0x16d400d88351022 0x1f5c18086fa805b 0x1764016884d101e 0x6c426402d8036))) (q (q (w 0x26c49187fe8137 0xb635a855f005a 0x49e123862d0d2d 0xe34203846b130d) (w 0x2132065c0cb16ce 0x16d404d426d8c2e 0x6c136c55f04da 0x32c094402d805a)) (q (w 0xf841f286570f92 0x32e19d894d0d2a 0x45c3ff84b707ed 0xbec065883c85f7) (w 0x1ffc14e825b05c6 0x1ebc419811700c2 0x157c04d87d70e9e 0x9b44078845005a))))) (q (q (q (q (w 0x17e4276402d8036 0x32e12283e900be 0x225435a80f30c8d 0x9b461c86b484db) (w 0x2e9c53f426d8136 0xa045d085a5143e 0xebc09742e381f2 0x10c42ce85a51726)) (q (w 0x4be25180ff1516 0x5f406581530f2d 0x1674097883d0fd6 0x176437d84b7177a) (w 0xb8e15482e282a7 0xb8c3eb81531129 0x26c13688330d6a 0x4ac35a4153901e))) (q (q (w 0x6c4268153005a 0x2ad42cb88f2805b 0xa52095c17d061e 0x1dc66c4153808e) (w 0xb8e0808a3284db 0x17da17dc8911621 0x153c2a0430185e6 0x69e0d081a68703)) (q (w 0x10a21fbc713045d 0x13ca113c431044e 0x23ba222c2f7035a 0x28220bdc17b0622) (w 0x173c2f444c78c26 0xd2c21d44c98912 0x14161878ad289e7 0x13ca28fc759190d)))) (q (q (q (w 0x8c00544f389a2 0x141c2f285468047 0x167e1e783948a7b 0x13f21fcc3f90729) (w 0x116426f44fd89a2 0x150222cc441087e 0x339a2f0c58106ae 0x173430e45e589a6)) (q (w 0x10f22fcc5ed0bd6 0x18862ce85bd1502 0xe3231cc5a5174d 0x98c05f463f88d2) (w 0x12b450d46478826 0x1fdc00187f48c9b 0xb6c3f1827a8cf7 0x6c40c469584d2))) (q (q (w 0x9ec3f546978006 0x1b3e58f87ea8d5b 0x1b6e09585931981 0x1fa373c4d914f5) (w 0x134c33e407f873e 0x27bc5aa843e8cfb 0x15ac29346ed8816 0x1bde24d8bc28de7)) (q (w 0x1c0e0998c47055d 0x107a064c0c919b5 0xbd40e64705880a 0x1b6e06a86da85eb) (w 0x1c2629a8b2f0a65 0x1d944528779139d 0x894351470b8b5e 0x1b2a112c24f0d3e)))))) (q (q (q (q (q (w 0x34c161469f892e 0x8c42c546a3818a 0x6fa386c5450a82 0x24cc396470f8a9e) (w 0x814515471184b6 0x1c56268843c840b 0xd5c2d384610729 0x66415847178a0e)) (q (w 0x103c16242b19816 0x174c16347199826 0x1c6e07b842c858f 0x2a39dc4811689) (w 0x30c312473f80d2 0x140c66b8b288c4b 0x13fc26783f48e87 0xfd630a84fb1892))) (q (q (w 0xd362a7834d1635 0x10b65d3851d0859 0x11dc27744fb8502 0xc8c5c6451d87ca) (w 0x2b41ea80a28e8b 0x1d163a28b9087ab 0x10ea3a9c5031569 0x110221dc54107b6)) (q (w 0x27c23aac3d907b6 0x121c215475986ae 0x115c0a3475b8816 0x1dd620788d28ebb) (w 0x2dba3a9c17d0ea5 0x1e366568caf165a 0x1c6a3c7c4cd17b1 0x123c215471b864a)))) (q (q (q (w 0x1dc0aa8362891f 0x2cf44274155800a 0x233456789d28f23 0x29d41f283e10d26) (w 0x1c9c16682d909de 0x11cc32f86610d86 0x177416c85668f27 0xf843758cc50b82)) (q (w 0x22943a3847307ca 0xb9418345c18ef2 0x1c9c36282d90e8f 0xb3456785c109de) (w 0x29d434e45c188e6 0x18bc2e0871f09de 0x41c561810d0586 0x170623987930fd2))) (q (q (w 0x1a7623c8b0b0d1d 0x1e4e1c783930951 0x1c341c783d30699 0xf3c220434d8702) (w 0x2e2a1c0c4d109ee 0x3bc098479d8936 0x1e8645587348f3f 0x40a245c2bb0915)) (q (w 0x1cf44b547ab800a 0x185c3c647b78d66 0x5fc06982868f1b 0x1ee602b837282ff) (w 0xaf23ddc35d16c5 0x1edc3c242bd88e6 0x2c423dbc5f30f12 0x2fa0b3cb7502ce))))) (q (q (q (q (w 0x116c2d340bf84ca 0x2de05b843d04cb 0x1f1602b804f0c4d 0x1f3619f833902a1) (w 0xf3c3e8c87d10dd 0x12fc18047d387a6 0xc8c583837c8603 0x8c42a2437d9776)) (q (w 0x162c1a885070a96 0x134c26345878b0e 0x1f561c78bfc898f 0xc2c12b47d989c6) (w 0x34c3bd841c84af 0x1f761ae843e8fb7 0x25323efc2630525 0x10fc21e8335095a))) (q (q (w 0x1f8e3ea83308fc3 0x118a3d5c0090f55 0x183205ac429016a 0xcb457744638ba6) (w 0x1f961f08b32865b 0x24a3f3c2ed1755 0x24e05380ab02d6 0x1e72055c2330b15)) (q (w 0xcba3cec16d01de 0x1892013c0270762 0x4446c462581a2 0xee2042c08501a2) (w 0x6c42740d18366 0x41c08686268367 0x1fb61aa80b28773 0xa3417e80ab0a85)))) (q (q (q (w 0x1fbe12d817704f6 0x280c119c233052d 0xf643f747f18376 0x16740f885070a8a) (w 0x1fbe05c8413081e 0xa3612d828d04f5 0x103c2ce850702ed 0x1fbc2a141778826)) (q (w 0x141c05c8177051a 0x218c13b894082ef 0xb142e882c10c62 0x141c0f881770b4e) (w 0x2e1c2eb417784b6 0xb6c3df428d8726 0x1d943bc85dd02ca 0xdd427b884d0b66))) (q (q (w 0x116c2e986190e1a 0x16f4146839508aa 0x2e41a1884f0b4e 0x9fc4ef80e901da) (w 0x149429183af0ac6 0x6ec0fa81951862 0x5960bb825b0a0e 0xa5c2d386050155)) (q (w 0x15141ec825b0172 0x59628381650a86 0x7d2146c19504fd 0x5dc0b2828d0fe2) (w 0x1fc42c5416584b6 0x6f42a2854306b6 0x594005850704b6 0xe241a1827e82ef))))))))) (q (q (q (q (q (q (q (q (w 0x141c0bb82c58332 0xb14005417784b6 0x96c2838543037a 0x2f40ac42c582ca) (w 0x2b142e6858305fa 0x96c2838c3102ee 0x1fb41974159858a 0x255c2918199125a)) (q (w 0x169c20b83910aea 0x59412d85071332 0x1fb4005417782b2 0xa34292802b0686) (w 0x59412d8507032a 0x6f44fe854486b7 0x59400582c50a0e 0x15d20bbc35b02ee))) (q (q (w 0x66429285230656 0xd6c0ac850702ee 0x2a0acc25b0fe2 0x5de00581990df2) (w 0x5942838543037a 0x66400542c582b2 0xa34213852486b7 0x181417e85a7032a)) (q (w 0x15143f8829713fa 0x96c2838177037a 0x566162815902ca 0x2ca0bbc06107d5) (w 0xac4a140b386ba 0xd6c292402b8016 0x2cc0b2825b0056 0x1c2a015c50702b2)))) (q (q (q (w 0x3a42b1884f0682 0x191c29385cf0182 0xd5c38b832f072a 0x152c40d8549109a) (w 0xd7400584130b4e 0x3a6283825b0056 0x15bc2b582fd0bad 0x21420acc3910582)) (q (w 0x22241708ac50c42 0x96c20985b10ec6 0x9dc3234165909a 0x1f7c1c8846101d2) (w 0x2c20985a70a76 0x141c12d802b06ba 0x26640ca852681d3 0xe542eb815905fe))) (q (q (w 0x5dc184816501d2 0xa5c2d387af0582 0x2c3ef84130536 0x14ec19a825b0a0e) (w 0x15343eb835706ba 0x152c4078549109a 0x26a42d340e98056 0xbfc17e859b0ade)) (q (w 0x5dc1848527052e 0x14ec19a825b0a0e 0x152c407819906ae 0x152442682030f5e) (w 0x566015854d0fae 0x262424083770f91 0xc243bc85270ac6 0x21442d781770eca))))) (q (q (q (q (w 0x96c283884f02b2 0x6642a5880f066a 0x152442682030f5e 0x566015854d0fae) (w 0x1bca0b2c411131d 0x59413bc3950656 0x206c074819902b2 0x3a61ab825b0a0e)) (q (w 0x21320acc19904ed 0x7ac41342778a92 0xac2a480e91036 0x14ec36386b481d3) (w 0x2482160c8270056 0x87e196821f08aa 0xca421784a10289 0x304c38c871708c2))) (q (q (w 0x247c2d3821f0016 0xb041ae83570816 0x3a612d850701d2 0x66413f421f93ea) (w 0xf6c30180aa8583 0x6f42218547052e 0xb0608082c0858b 0xb14160821f0015)) (q (w 0x96c283840b0b4e 0x6ec119421f81d2 0x3a412d81f50a7a 0x8ce216827e8377) (w 0xac2a5840f04b6 0x152c11942c181da 0x17aa119c25b0056 0x94441542c5893e)))) (q (q (q (w 0x9dc16282f316ea 0x9fc28d8851072a 0x160c51a85850536 0x96c29e81f50aee) (w 0x167410f80e90056 0x1eba119c233081a 0x9de10f82519366 0xa5a196c1951835)) (q (w 0x6f42a3858b05fa 0x7cc1c780e904b6 0x141c194832d0466 0x2c10182768467) (w 0x50a119c2c10466 0x7cc2c585d505fa 0x6f42a381bb04b6 0x8cc08080ff0016))) (q (q (w 0xe441c782c101d2 0x50e2838329065a 0x6ee4288b75109d 0x6ec119c01b104d) (w 0x15dc426885105e6 0x87c07485070a8e 0x6ee0de802b0a92 0x6ec2c082c70729)) (q (w 0x50c07481bd0a8e 0xac20a1c50704b6 0x50c00581010406 0x50e160802b0a92) (w 0x96c51789ed0015 0x87e517800a8377 0x6ee12d81bb1466 0x2dd4428828d05f9)))))) (q (q (q (q (q (w 0x151c14b857705c2 0x9de074825b0a0e 0x67c0e9817504fd 0x1a1413b806104b6) (w 0xa6c3d785b10ede 0x152c407854d0fae 0x1ebc0308aa50056 0x198442781bb0536)) (q (w 0x15343eb85b10ede 0x27d4015854b101e 0x3a440d8051104e 0xa6c10f41bb8286) (w 0x2474072825b0406 0x6ec42641d38536 0x1e9a0ddc02b0a92 0x209a10fc7a50006))) (q (q (w 0x44440b42778006 0x27d410fc21f04ee 0x6ec074814303a6 0x151c05582968563) (w 0x5940ac800b037a 0x3a40a181d3043e 0xac4283825b0376 0xb0626884408157)) (q (w 0x3a40a181d3043e 0x9fa163c0ab0376 0x2c253819912ea 0x1d542a381bd0bd2) (w 0xe3c163861d14ba 0x74c10f81650156 0xac2a480e90286 0xac4283825b0376)))) (q (q (q (w 0x151c30382968057 0x13640ac800b037a 0x50c0e9821f02ca 0x141c12d81bb01d2) (w 0x87c220802b0562 0x3a40a181bb03a6 0x207400188288057 0x3a605381728157)) (q (w 0xedc1d883ab01a1 0x18543964143876a 0x6ee130822a82b3 0x14e20e9c7db0845) (w 0xe7461b41af835e 0x1d943bc807f1312 0x1fe2d5876d0dc6 0x1f4a092c16b0249))) (q (q (w 0x1294137421f89b2 0x9be24685188457 0x1f42158c3570875 0xe6c62542c789b2) (w 0xcb65cf8b488653 0x5fa0bdc0dd02f5 0xa9c462417f80aa 0xd061f28ccc854f)) (q (w 0x298c02b804f14d1 0x7cc2c48c9486b7 0xc9c292437583e2 0x124c1ca43278a96) (w 0x13f41fc84fe86ef 0x5bc24e83899426 0xfcc26884f88737 0xec61e28cee8757))))) (q (q (q (q (w 0x86e10d82230a71 0x3302111cc390fd5 0x5441b743b581aa 0xfae03b879e87b7) (w 0x4ac38085951355 0xfce06a817d0db6 0x2e121fcc64911dd 0x121c5b64417892e)) (q (w 0x7ec1834427881a 0xd7e1af81be8877 0x24fa112c3170449 0x19843f44455848a) (w 0x1034243889288b7 0x12061798bc688c3 0x96c07a80e50a5d 0x100c2028150890f))) (q (q (w 0x290227cc423083e 0x11f41f644fd8826 0x18443043ed88da 0x13fe4368cb288db) (w 0x1df228cc4b7068d 0x1fa43a3451b895a 0x15163f482e48a7b 0x25c204ec09d0b4d)) (q (w 0x329a2a3c2f3097e 0x11e22b7c35300fa 0x2f404e45859172 0x2f638f8340813b) (w 0x25322c4c35b0719 0x2f22cdc3e1066e 0x101c4c340bd957e 0x159c65d4407895e)))) (q (q (q (w 0xb02257c74d071a 0x8e434542c186ae 0x4a408682ba8ba3 0x41c1c686eb0f8a) (w 0x174e1f084ec8577 0x84c10c8cd30bb9 0xbbc3a187670ace 0x1d2c16682d9119a)) (q (w 0x1f9415d45678d26 0x1c215dca750682 0x1b142b3407181de 0x24143b287790ede) (w 0x14e22b3c5b30ec6 0x86c3b382130432 0x86e2d98763120a 0x11dc272839d0bb9))) (q (q (w 0x139634884ae873b 0xffc2c989270a6d 0x14e625b8bca8a6f 0x118a301caff1579) (w 0x7ec1e044638726 0x296456f8c6509da 0x222445583011542 0xbcc3b387630eda)) (q (w 0xf161e285328783 0xe52302c39f136d 0x272a303c78f0e2a 0x96453e461986ba) (w 0x191e3ee800a8c63 0x2fe2324c7290fd5 0x9ea36dc25b0536 0x135c231427b9a2a))))))) (q (q (q (q (q (q (w 0x321c11287528de7 0x3f443f4225849e 0x1c0607e888c8df3 0x18ea385c30912dd) (w 0x8842bd81ad042a 0x6c275422185ee 0x2f6c1a8867885ef 0x18ee26b8bd889d7)) (q (w 0x2d0c6288bed0015 0x1c565be89248cf3 0x98c5ed8413140d 0x2fb4602801f0016) (w 0x1c6617b884e8e2f 0x1ca64fa878f160d 0x208a3a3ca9d1559 0x11d440b46978d2e))) (q (q (w 0x1e7e23b8afc8e97 0x1f462c581ef1309 0x4f23e9c9610845 0x11e434e88cd07c2) (w 0xb441a08a710592 0x197c33086c30e4e 0x4f603080d50252 0x25ca32fc47906d1)) (q (w 0x261234ec84f0056 0xb5442747db8aea 0x1fb62a4889e8fbb 0x319c407813d0fad) (w 0x161a09ec02b0fd6 0x1fb4428813d0eaa 0x1ad441387af1036 0x1a742a485070042)))) (q (q (q (w 0x9dc40d413d8ffe 0x1524491813c8fdb 0x1714005413d8ffe 0x26142ef85e30872) (w 0x102c158858b03de 0xac63385b50166 0x94444f85070a92 0x141c010813d1246)) (q (w 0x863ff869d0a92 0x24b4131841316ed 0x4f62a485070166 0x1322158c973109d) (w 0xe5441984c98c2e 0x1a741ab8b610ad6 0x2ebc2ff84408b8b 0x177e28385490a82))) (q (q (w 0x15042ef87550e19 0x17162a485070b8a 0x177e0b2878f0c35 0x137a195c32b0729) (w 0x26140f885d70c2e 0x2b2c20983af0b4e 0x194c195800b065e 0x2ebc50b828b0bbe)) (q (w 0x2bac2e2802b0166 0x15041ab89190a86 0x27f2145c5070a92 0x4f40f78a5d0bf6) (w 0x15242838523130a 0x27f209ecbaf0056 0x2ec43ed870d03de 0x4f41d788330c2e))))) (q (q (q (q (w 0x17141458baf0eaa 0x8401585490a0e 0x185c158413d8ffe 0xa2c35a88228517) (w 0xac2a48923175e 0x319c3ff8021027a 0x18a43ff40218ffe 0x16041ab82c6827b)) (q (w 0x190c32786e48517 0x168421f42c780be 0xcbe5db83510657 0x326a26fc2d90d21) (w 0x1f0226dc4db0cfe 0x1e32291c7bf0006 0x209c1f9881b089a 0x113435a87af101e))) (q (q (w 0xac43f5883d188a 0x5643b942b18fae 0x1ffc09e80210562 0x28bc05d827a8563) (w 0x9ee12d829d0f5e 0x1f5c41981110211 0x2814016427b84f6 0x25ca14ec0031036)) (q (w 0x213c3ff82b104f6 0x8409e829d089b 0x8409e844c853b 0x3045ad8796889b) (w 0x2c25683f90196 0x10fc22081bd07fe 0xc3c0be89f516a2 0x1f220dec3f30f5e)))) (q (q (q (w 0x32c169879702d6 0x32c400584ad003e 0x6f429d835d0fbe 0x5f41f987af1246) (w 0x191a065ca05101e 0x1f2425185c316f2 0x32c40d840b05a6 0x1f5c419883d089a)) (q (w 0x1ffc158827b0fd6 0xa744138021027a 0x227c195834c8197 0x203c413854f06a2) (w 0x206c3ee83f30d6a 0xa8c3d787eb107a 0x1f2425187dc837b 0xa762058b7905a6))) (q (q (w 0x22b458180eb1335 0x944205829d0c8e 0x1fac06582a3037a 0x4f401087d704f6) (w 0x236a010c2b10ffe 0x1843f040cb8946 0x42608487ea81d7 0x5f4095859307f1)) (q (w 0x2c8c1c2412b861e 0x270c3878231007e 0x4f628380210506 0x6f612f80ed04fd) (w 0x1c609880710e7d 0x191a13dc759122d 0xa7620580e701ee 0xac62a8853f0f5d)))))) (q (q (q (q (q (w 0x87213bc277109d 0x93c31e8273023e 0xcae1758020843b 0x16741ca84990bd1) (w 0xd36220843d06ae 0xd7616985cb144d 0xc41384d10699 0x122424a83951036)) (q (w 0x88c23f835d029e 0x20cc3ee814f8c2e 0x2d74005434d8f5e 0x31445d58797169a) (w 0x13d417c87890d8a 0x7c565435d895a 0x11360918826870b 0x5b411d4385870a))) (q (q (w 0x1f5c1ae83850913 0x1fac1548c3908de 0x53c4278021069a 0xac43d7832b1066) (w 0x2de40738646829f 0x1faa073c40b11b6 0x3e427d432b8e2a 0xcba1a6c74f0816)) (q (w 0x4aa197c0210506 0x103424740db81b6 0xe164748a3e86bb 0x82247c47315c5) (w 0x28141a64499889a 0x25ca1a6c4990552 0x12663d785490e9e 0x1a8227dc47310f5)))) (q (q (q (w 0xb341838b2514ea 0x13ec35f86dd0e3e 0x206c407830f017a 0x1fac154834d140a) (w 0x1f5c24c883d05aa 0x8415882eb0f5e 0x1b7c5d740bd829e 0x278a1a6c0bd107a)) (q (w 0x290c05380930412 0xfc0028b21046e 0x141c2a489c3037e 0xf4c42787d7107a) (w 0xa0c2bb83dd07b2 0x214401080bd0562 0xe3c3d7814f069a 0x24c5b2883c8127))) (q (q (w 0x1d3c3e84093829e 0x15ac053c5490a0e 0xd3427182b10c36 0x1ebc5d7814f16ca) (w 0x24e049883d072a 0xe44191833d12ad 0x138c26e890a837f 0x8414185cf013a)) (q (w 0x2e941c980a70bc6 0x15243a781bf109e 0xd3405e80930a0e 0x20f45b282b10f5e) (w 0xb4c291433d829e 0xa4012816107bb 0xcf420a800b064e 0x173c053809d0bc6))))) (q (q (q (q (w 0xd543f581bf109e 0xa0c5d2813d0e9e 0xd3401080bd0562 0x141c04983930f5e) (w 0x53c41e8b650a92 0x7cc1338b76804b 0x173c1f7858b081a 0xe441c980210506)) (q (w 0x20aa014c5490a0e 0x2f43a780290246 0x53c5b287af069a 0x941af80050012) (w 0xe4c41e85070a92 0x8414182b10126 0x39c0038266804b 0x5942c585e303e6))) (q (q (w 0xe441c9834d014e 0x53c5b285070126 0xac4010828317c2 0x945d785490e9e) (w 0x2ebc30d883d0f5e 0x53c271834d107a 0x9605e884e800f 0x12fc014c10510a1)) (q (w 0xaa43bb4093829e 0x4ac08f80c8813b 0x11940b5809d0fd6 0x2cec27486eb0f2e) (w 0x142c1a087e514ea 0x5ec0d3409d8fae 0xa242c680d70232 0x22dc3b089e510d2)))) (q (q (q (w 0x7ec11c873110a2 0x1acc4368889060e 0x1c9c38f871d0d8a 0x1f5c0a480bd013a) (w 0xc3c01082eb0562 0xe5204ec14f000e 0x1bec24884a50516 0x27425f809310a2)) (q (w 0x2f40a7880f1036 0xb1c3cb4093804a 0xc4c349409d9486 0x1b7438f86a5164a) (w 0xbb4533887b0d7e 0x1fac11182a90df6 0x1f24187847501b6 0x53c3eb880f1036))) (q (q (w 0x1c05e80210562 0x2e7c1ca40938126 0x102c0738ba3091a 0x2d3a049c0250126) (w 0x2b2c3e482ed095a 0x88c07a80f10df6 0xa7440d812b0fd6 0xac40a787d7101e)) (q (w 0x30400380bd0042 0xb441340938126 0x1c15887ed0a16 0x1f02003c093004a) (w 0x1c3d740258946 0xb60918020800f 0xac4016832f104d 0x45c4134007800e)))))))) (q (q (q (q (q (q (q (w 0x1c0878020805b 0x862058b9e800f 0xf1a049c16f0711 0xf845ef40a78582) (w 0x35e521893e817b 0x13a206dcc570f2d 0x184404a40e79182 0xb240d840958b9a)) (q (w 0x6c410880a08257 0xf1a09ec52b033e 0x53e30a83f50982 0x18241c783d30955) (w 0x1faa0b0c4630c1a 0x213c40782d5054e 0x203c2ad85b482cb 0xe1a0b2c1650c2e))) (q (q (w 0x5ee1918427182a 0x1d3c27080050e89 0xc8c2aa800710d6 0x2d421541a797aa) (w 0x118a05ac5cf091a 0x2ad20d8c007099e 0x2daa0c0c3170302 0x7ee4f581bf8ca6)) (q (w 0x136443783d9129d 0xa2e3b887ea84cf 0x228a14ec34b17c5 0x18f42ca85930a1a) (w 0x3543b288a50ede 0xaa625f83c0854f 0x1faa113c323044d 0x3fc3f542b18d3e)))) (q (q (q (w 0xb1e234840681ff 0x1faa078c0f10fd5 0x97c3f5432793c2 0xcbe1518b4a84bf) (w 0x1faa12bc8a504ad 0x64c3f540bb8176 0x6260c487ea8327 0x1faa13cc2790fd5)) (q (w 0x218c3f5427d84fa 0x3e607c87ea867b 0x1faa13fc27f0fd5 0x9a408142818502) (w 0x39607287ea8207 0x1faa076c0ed0fd5 0x4043f540f581ea 0xa9615287ea8203))) (q (q (w 0x1faa0c7c18f0fd5 0xa6c3f542998532 0x96e12d87ea8537 0x1faa12ec25d0fd5) (w 0x6543f541918322 0x6660cc87ea832b 0xaba159c2690565 0x9a40cd42af84d2)) (q (w 0xd3644987ea8337 0x1faa1aac9bb0fd5 0x287c3f5435f93be 0xe4651287ea8713) (w 0x1faa1e0ca210fd5 0x21ec3f543ef9516 0x101e48f87ea87eb 0x1faa20ac6cb0fd5))))) (q (q (q (q (w 0x2f443f54463979e 0x124661687ea891b 0x1faa24cc88f0fd5 0x2fa43f544ab92ba) (w 0x133e51b87ea8983 0x1faa101c2030fd5 0x26b43f544dd9476 0x13ee36387ea89c3)) (q (w 0x1faa06fc0df0fd5 0xab43f5450d9432 0x14ee32287ea855b 0x1faa29fc6950fd5) (w 0x1cb43f543cd879a 0x4be09787ea8a83 0x1faa2a4c2690e05 0x1dd43f5454f98a6))) (q (q (w 0x162e46887ea8aa3 0x1faa2e2c7110fd5 0x9a40a1415982b2 0x34613480d08287) (w 0x1faa146c28d0fd5 0x9a43d545cb92ea 0xb8e17187ea8b9f 0x1faa015c02b0fd5)) (q (w 0x25643f5446188c2 0x121e24387ea8baf 0x1faa2efc73b0fd5 0x27243f545e38db6) (w 0x17fe33c87ea8bf7 0x1faa0dec1bd0fd5 0x9a4113460d9512 0x9a622787ea844f)))) (q (q (q (w 0xc5e18b890f0b31 0x4421085971145 0x7740e040138026 0x113e09b82931416) (w 0x13642f085a10885 0x222c263435786ae 0x213c33187ec8b33 0x19f41ec8a288bc3)) (q (w 0x213c2f084c7898e 0x19444e45e1800e 0x191633e85810c53 0x1c94055864f8b32) (w 0x17862f088530c26 0xbac49f46138476 0x1ffc3cb81a900b6 0x1f5c0038a43108a))) (q (q (w 0x53c0b782d502b2 0x1ebc1b281650c26 0x115c0a241658bc2 0x5be16684de828b) (w 0x115e1a88bd709d5 0xcf226fc40b151d 0x3dc0f344eb8536 0x79e5c2887e81ef)) (q (w 0x10fa2f0c40b1161 0x1784205878f160e 0x222c3c783948bc3 0x198e2df8ca28c27) (w 0x194a33cc003109d 0x102c6568b9f0f1e 0x1a4601581088cff 0x20aa34ac5871869)))))) (q (q (q (q (q (w 0x9616a82d3004a 0x1a4a026c04d0d6d 0x13bc27483e50966 0x16445dc8cd28d3b) (w 0x309234fc2ed0f6e 0x3c435646a182ea 0x1b1e15485ae8d7f 0x4e2365c25f0d59)) (q (w 0x1dec1da46db81e2 0x1b760798b90876b 0xba36fc2af0269 0x65e0cb8527041a) (w 0x20da106cc950dbd 0x1b7e16a8713092e 0x21c4012801b12be 0x9642885ad0ec6))) (q (q (w 0x1f2a372c2d510a5 0x9437284a305a6 0x8345e6833507fe 0x24a400585a1032e) (w 0x15541ec834f07ae 0x46c191837f070e 0x16742058bd510d6 0x940cc827e804b)) (q (w 0x16941a789290016 0xc8c5ea886b06fe 0x128424f826a804b 0x94206839508c6) (w 0x66c10280e8832f 0x124c1d981310a4e 0x1140aa84250942 0xe1c2a5840b06c6)))) (q (q (q (w 0x50c435832306fe 0x10340128395032e 0x11608d85a117aa 0x344174856b0e25) (w 0x941ca8197008a 0x10342d083230236 0x1161d384a8804b 0x89c068c5551099)) (q (w 0x10340128c15008a 0x6341d4857481d3 0x168419180491152 0x69c4264049804a) (w 0x12420580e901e6 0x119439188328093 0x9460a80e987be 0x1a02024c049081a))) (q (q (w 0xba4389411b88d6 0x167a024c3230092 0x156445483830752 0x21ac20685a10646) (w 0x167a0a1c02517aa 0x5562d083830d0e 0x155420582331099 0x21ac191804902aa)) (q (w 0x1265ea840d004a 0x3e40d380e91099 0x30540a1804908c6 0x96206840b004a) (w 0xe9c1fe82330f25 0x1f0416e882a8093 0xd3c4f5871281d3 0xe52024c04906fe))))) (q (q (q (q (w 0x109c2498c15150e 0x2c0368b6d0646 0x50e012871b17aa 0x20ca0aac3f1150d) (w 0x5544f580e917ce 0x1242d6876d1156 0x112024c06d08ca 0x11041bf89eb08a6)) (q (w 0x1240368353053a 0x2f5400581430712 0x9436e8b6d0e36 0xb7442940498646) (w 0x55632a80e98f96 0x552074c3f701d1 0x27ac07489f70c3e 0x1b740a18389079e))) (q (q (w 0x945b680490646 0x3a4068838281d3 0x2f54005804900da 0x3a619180250e36) (w 0x12407480d1070d 0xc8c5ea800b00da 0x1a5a012c0250e36 0x3b40054049892a)) (q (w 0x17a2068cc330932 0x9ca074c5cd0c02 0x13a20a1c1c91972 0x2b7a0aac4b108d2) (w 0x99c0fd4197897e 0x69e60a84f68333 0x86a01dc03b18f5 0x90c18341c986d6)))) (q (q (q (w 0x130c265838c840b 0x16343698708841b 0x7360e685f30c66 0x89e54f821319a5) (w 0x159a01bc03712d9 0x13e2121c4b3097a 0x15fc384426b8192 0xb7606e831684e7)) (q (w 0x40088349168d 0x1a2433886d30306 0x164c6128403071a 0xdcc1de8b468307) (w 0x55c0d881a685d3 0x53e0b2814f0c2a 0x14ea0abc4d11781 0xf4c304416581f2))) (q (q (w 0x29dc2f441a787a2 0xb0c32f41b18bce 0x37c3eb43178d92 0xd3e16d879a81bf) (w 0x11521b1c7e50d39 0xd4627436b80be 0x3e1b9836d001e 0xd641080031059)) (q (w 0xdb6452877910cd 0xdfa1b9cba909c9 0x1ab21c1c3af0752 0x6443eb43878b46) (w 0xe262d286ac8323 0x97e072825f04f9 0x10fa1d3c0e50d95 0xe2421f43a991aa))))))) (q (q (q (q (q (w 0x1f5a1c4c1350082 0x96c517406b80d6 0xf3e0038b568767 0x1f5a1ecc0f317dd) (w 0x2f6c00541e383c6 0x2eec05a8b0687e3 0x32d205ac3530816 0xf2c20443f788f2)) (q (w 0x58a206cbad07fb 0x67c14b44258b96 0x1fdc00d867a884f 0x11c416488cc88ab) (w 0x122c1c6446388ce 0x74e0e98af707da 0x556339815515e5 0xfb606089eb085d))) (q (q (w 0x2c521d9c29b0765 0x1df433c442f89b2 0xaf615e867888d7 0x14fa243c29b090d) (w 0x15ec222448b85aa 0x2de05c80b6888b 0x60205cc4b50b35 0x86411340dd81ba)) (q (w 0x1c60b580708303 0x4a113c5e10f19 0xaac3eb401381a6 0x92612487d68557) (w 0x1f5a0c5c18b0fad 0x155c3eb41898312 0x12862ad87d6892b 0x1f5a254c54d0fad)))) (q (q (q (w 0x154c3eb44b58ab2 0xa8615087d6897b 0x1f5a03dc07b0fad 0x1d43eb40818102) (w 0x1be03787d680eb 0x1f5a0c7c18f0fad 0xa643eb429f853e 0x7760ee87d68533)) (q (w 0x1f5a0dac1b50fad 0x6343eb41b98372 0x1e603c87d6831b 0x1f5a0efc1df0fad) (w 0x6dc3eb41db83b6 0xa9615287d6836f 0x1f5a272c9a30fad 0x7943eb41e183c2))) (q (q (w 0x7060e281c083cb 0x66a0cec1c50339 0x714125419b838a 0x13de0e2855e8497) (w 0xaca041c1c50105 0x71415742b3838a 0xabe2348a60838b 0x66a29fc24309d1)) (q (w 0x148629085250416 0x1484292c2ab0b75 0x1d448a45219102 0xa7c149454d853e) (w 0x155e0db800a8aa7 0x156635187050585 0x107c2cb85930a3d 0x2d4228fc17d0c96))))) (q (q (q (w 0x77448a455b836e 0x77614f807500d6 0xf6056803d0151 0xa4c17085a3088d) (w 0x222443881b9052a 0x2d8c5cf81528153 0x2fec49b40ad8816 0x7c0a9c1370266)) (q (w 0x25a40c68afa803f 0xe1401144478ad6 0x152c283858707a6 0x2a011c351186a) (w 0x2c1a1c2c4990aa2 0x2d8c284826304ca 0xc7437a843d0016 0x9962058ae5064a))) (w 0x1f7c14882ff0381 0x1b40058bdb04c6 0x1de09a80770102 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(3,2040039),(7,6652828442469438759262264615936018),(9,102770058244427991996243973),(13,139102516093015),(14,990879889489076357),(15,7932928714642596012185),(16,14430150863),(17,9371986446866886238354),(18,125908377215129),(19,116561655931021),(20,139104932823166),(21,127008962437172),(22,14361747481),(26,1144053407936053374),(27,1396149973036736519),(29,21460573363691889757585447),(30,7674638256168252833927),(33,13825794191),(34,9298167940976811319452),(35,1035941177416278183),(36,9335047914476721348704),(38,4464328261162229768199),(40,8120885333),(44,1720444884026638383),(49,762659319474213650280250245124),(50,139103322218702),(51,21762140573662811898560516),(53,84121834545192),(55,110510113611816),(56,707149264070000785),(57,923348437818286213),(58,84121834528808),(59,77076954005708997448114324),(60,110510113595432),(61,84122371432488),(63,4686036011201268883526),(64,110511187370024),(65,7379346223155702169641),(66,10330721647072387473413),(67,9408884439714383716527),(69,62870636653085369849487496),(73,9445746396616157536401),(74,1148557009912324302),(75,14094708658025691275311),(77,139104865656919),(78,43524908503277109692932117),(80,9371990951566763212966),(83,1040455223813529757),(84,1022608294705032899583736995880),(85,1139547059529613432),(86,69521167687169557197684919),(89,8560329705974398378119),(90,9335052418626105188551),(91,1017933926738600083),(92,436896997912944648),(93,136901479669812),(94,38387453493361538601918526),(95,945858736420978835),(99,8302034753246343700625),(100,1787975784867209222),(101,1139528917520195732),(103,4685936917164583174191),(104,8449577176790337634356),(107,648552433953587208),(109,109960827248721),(110,3726683702385613094917),(111,125906362728488),(114,84122639949876),(115,4685968444013859799102),(116,1148557008167469247),(117,64987510873690425371467801),(118,117107988783156),(120,86321931657268),(122,84122639835188),(123,1031445275242340485),(124,117108257234996),(125,30226134187202777844858884),(127,117108525670452),(128,117107988668468),(129,5756068780064155664437),(130,140204713124060),(132,8412152194057900466201),(141,29319882571365127322697757),(142,66524614615081),(144,9335083938325132976273),(146,990878239953133701),(147,2140043014223769698320),(149,30829563962234631967006726),(151,1139536064345776180),(157,101167351889972),(158,5152306513329556976429276904873990),(161,6247237189592697886953732162265092),(162,121508518396059),(165,124807321944247),(166,85772108210197),(167,631424683969849693662709219448),(168,27203967239142594794635270),(169,64986552030352146531819652),(170,63477776521384771730938018378058940460),(171,138003810541775),(172,1148554809278128180),(176,5192928284126414216180811918114972),(178,117110270533684),(179,1720444885033492590),(183,27448549422),(184,572025877991931974),(187,4464440867097980248089),(188,15385039471619370270793),(189,8560320698225253752968),(191,3726625135248686653445),(192,14094924830806597050415),(193,32522068891677137903914577850497224413887894814760),(194,238716070226083844),(196,95118829191208),(197,95118829854760),(198,125905692565544),(199,90718635196456),(200,125905154768936),(201,95118829854772),(202,125905692565556),(203,210015244525627),(204,633902378470199078831137661138),(205,774709854475821097),(206,1026915284114505769),(209,37480131907821365579317276),(211,1153061709118316751),(213,126447528517671),(215,7261830580099658199337906934710278),(216,1153060609606844588),(217,117106310848599),(218,100617059360808),(219,100616522227752),(220,127005875298344),(221,860288146155643045),(222,117108995416116),(223,8449599697538193727694),(224,1035923583015108649),(225,1035927981732978822),(226,1116994424627699753),(228,4464575981134450909193),(230,520010942184143744762766819401204899364908),(231,8560118009300698333224),(233,3791507820772292141075702464789461470164492294),(236,3394583752915957219336),(237,128104313167912),(238,1049439328760045608),(239,128104178720808),(240,6789194543930004275240),(241,8560118003803140194344),(242,8560118009300832550952),(243,8117526769664288530566),(245,16643711061),(246,4575053767648745979932),(252,732948758531360015135107252228),(253,9335083945472898539726),(254,4575283464424686755886),(256,10773389486384832880644),(257,1031424930250530868),(258,175926021562385),(262,224308895670348),(266,13209264929289064030255),(269,66527366266927),(270,130869356167503258436534290),(271,1153061706769506511),(272,1052357243690982082456530075695),(273,140754199715892),(274,31133566480215799031472148),(275,9335174022963675193557),(276,37782363340203724858834988),(277,9445872489157440684189),(279,136901614051380),(281,139102583955577),(282,16040902799),(285,1278077),(286,21475221521),(288,13208364209364596613161),(289,37783396438947093730263116),(292,97318390079528),(293,97318457409577),(296,1753240),(299,15385021453372368724041),(300,1333088032240345093),(301,12282388532),(302,12550823988),(303,828752501658509364),(306,8412683688642919047351),(307,9445881522746920943823),(308,1148554809277882420),(309,983027153281842940166491512838),(310,959377233897791621),(311,9445872504553489522901),(313,60819442716972999061217425408903413806),(314,7674552683927042113669),(315,14362312789),(316,101167016476724),(317,69823768099480934700171412),(318,828760198978109492),(319,97867541938228),(320,101166076821556),(322,83568588398613),(323,1771072098453726330888),(325,101167016222772),(326,1031422182813761588),(332,101717106917416),(333,101717107744820),(334,7933032307332046069895),(335,101717107744808),(336,136901614297128),(338,101715093651496),(339,13909299949570896601113),(340,207266465652833),(341,136901614051368),(342,101165607051316),(343,193522435891291),(344,1013428127953821748),(345,1116994422614433833),(347,170428262178854),(349,12987768889119206875161),(350,436900846740611092),(352,127008694264015),(353,222652312633348),(354,1139548160517644493),(355,563003285842878534),(359,222104905981993),(366,12545173134338767101957),(369,8449568153646620778548),(370,26575626284),(372,99135643833551885590626312),(378,1720444884026351671),(379,16979533911),(380,1720444885033271351),(381,572025880273862750),(382,140200551833772),(384,210015244632161),(393,1585320400316342301),(395,792366254635728108021811920902),(396,1153060607122374684),(403,136901949841460),(404,37480131907821365780660252),(405,7933059319580740075572),(406,69521167673658756302053524),(407,9187302805305969246343),(414,104465954168884),(416,1585320400853246025),(417,70126147164364328548991125),(419,1720444885033271343),(422,990909030103982132),(423,85772108537880),(426,101167352021044),(427,1148545463832207567),(428,122060220784775),(429,15090697706924220538905),(430,120410818715796),(431,136901479923764),(433,1824151369641853001),(436,27112415278),(437,328796860410282001),(438,15385147566806989971524),(441,567654128889528428613198018008348772122668),(442,77078245408419438575182007),(443,1013431426824708302),(446,626467786025530756280627101897),(448,1153045214430683343),(449,1067465825119158408),(450,7933059328929810137140),(451,124806918996020),(452,7932928698149116108852),(453,38387195256953955764576297),(454,224306412503116),(456,968391031027605556),(461,9445872500154502979729),(462,114860939934234693262360653),(466,139102919499972),(467,101165338615860),(468,968389382095650948),(469,8302025743298712567953),(472,1720444885033148487),(473,1040432129505288244),(474,56494238554702276953355641851438219268),(476,26642423812),(480,124806919127092),(481,12214525977),(482,13208364209366475989071),(483,123709890871453),(484,633901773896041289189075361833),(486,1148557009911996468),(487,136903627702419),(490,7637744768020833730696),(492,1013427026496037017),(493,6652853204897370955191805829775366),(494,1139528367697264693),(499,12986944728738600427537),(501,905311496569036933),(502,9335011883480209981461),(503,1139527817807241268),(504,1040449724912550020),(505,3726625148993387438105),(506,126037305551558362182221876),(507,1842148177978236969),(508,30528513261094473681895444),(509,8265145769249046364316),(510,4095636603756207259692),(515,117107988676660),(516,4095636594410358423596),(518,7748194942240917650448755074646060),(522,990910129816969268),(523,1013427027636887685),(530,8117288054693641109556),(531,104465887019047),(534,8597142120531425009812),(535,1148544913002586313),(538,13909417045360365723689),(540,1126024165952250003),(541,21475344429),(546,4686022490508392587311),(547,626467786025566787825887985704),(549,9445881522747927412910),(550,1753143),(551,576949578330841125005674414233),(552,136904298659966),(554,1139528365683712054),(555,8523364150336397279385),(556,1144037465084510406),(557,1950276897414127641),(558,122608030015634),(559,139104932921569),(560,1013430326977044532),(561,29319882602901320300347436),(565,1585320401457307733),(566,29319919527911915526496276),(567,136901546721376),(572,175930383654953),(575,123705863905333),(576,69827108872209),(579,896316941429547060),(580,123705863905405),(581,828760198239723604),(582,968358592548855860),(583,69827377766485),(584,9335065929424986906676),(586,136904835899432),(588,968391031362986036),(592,136904835670056),(596,128108608659496),(597,828762947757178932),(599,1010273924621870119213886701612),(602,128108474212392),(606,128108608430120),(608,990910129816936500),(611,1148557008637272279),(612,139104932864219),(615,100617059246132),(618,30528070408622419048865812),(621,5192923322689352590774260505673736),(622,9335183005970855198772),(623,1148536116775346377),(624,100615851286580),(626,136901613223976),(629,104465886814260),(632,1139548159779528865),(633,1013428127752904905),(635,1049465172316979241),(636,102762089251001896586608646),(637,100616455266356),(638,140202833797267),(639,229254953189421),(642,13134568225872584286281),(646,828752501926993972),(648,15385071001762416369684),(652,14093884498192760496175),(653,1585389672770314325),(654,1585335794821341257),(655,32644723786275775565864980),(656,75264192591709439993782404),(657,1139528367697264668),(658,136904768167976),(663,7342632904285098229892),(667,13208868674097728086054),(668,4686036011202611175479),(669,100615582810164),(670,96724396128683970884083737),(671,106390084357097981033021516),(672,140754199961652),(674,10330559521883244797977),(675,69827176439900),(676,74960817226967743452053557),(678,6752256012637673930792),(679,959367887646302260),(680,117111142899764),(681,824256599484997672),(683,824250550828695592),(684,122416283436329223074136068),(685,7932991765588678336552),(688,12819284141),(691,37783396438944344615534668),(695,7933005284632152973457),(696,139104932921440),(706,210564999929897),(708,693273625967052098187840380953),(709,117110337593396),(716,9408979014756534509769),(736,4612122914325386305561),(737,139102516387987),(738,76473745587109028571832372),(739,544975689837912084),(740,10920936384940078211079),(741,86321663098932),(743,702645114753835061),(744,1783457341564616745),(745,1585320401457242185),(747,101167352037428),(751,455599717853449874458806747165),(752,123709488275657),(753,959367336950964276),(754,1148557008301646014),(764,1139547061006106844),(765,136904768413748),(766,69827108929583),(767,905324690909896756),(769,113949449821391272542658601),(770,1711436586065436741),(771,123709488251084),(773,9335083949870810767524),(774,990909030104014900),(777,123709488201929),(780,631419243840523382536120090759),(784,1720513060794261566),(785,12544222866021097381908),(786,1769943792292634630),(787,218254266122244),(788,140204712927438),(789,27112357917),(790,213858904293420),(791,224851335888900),(792,6003801232325042848530973300244486),(793,216057927548972),(794,141304224751712),(795,3481897),(796,117111747141780),(797,17114554583),(798,3547445),(799,15053106167432971141196),(800,11437553339481138307113),(801,12101501001654058950673),(802,1148557008704381143),(803,1040449725516628100),(804,138001058529332),(806,1004372544281583678),(807,1148557008301646025),(808,3252501),(809,1031444175731146949),(810,140754200338633),(813,3449113),(816,3547417),(817,945824578020953225473837973548),(818,3350811),(819,140754199961753),(820,3547423),(822,3252517),(827,3252519),(828,8322211925),(830,1148557009174143191),(831,1139536614907371733),(833,14094897809208564785231),(834,3547433),(836,216060075294796),(837,217707194990636),(838,1139541013222342862),(839,222105241501740),(840,69822218027972258880102425),(841,222657145061452),(842,9371986446866886279369),(843,1139533865389334624),(845,1480737233094692327419541605974025),(847,572017632728244262),(848,13134824929951631450185),(849,1824004580007124998),(850,1819630175009447965),(851,1126026365982359730),(852,13209454080476500992079),(854,101167016345652),(857,3547447),(858,1245271),(859,544961945942654984),(861,4422080338314117699579800034803847),(863,828760198508388404),(866,3547457),(867,8523817057),(870,3252549),(871,959367887646335028),(872,544992186337902630),(874,3252551),(875,3318087),(877,6789122481387425824820),(879,1135028616427208757),(880,3481929),(881,3514697),(883,140202699579596),(884,84627943580750642961260569),(885,217709342736460),(886,1035946126091026566),(887,3318109),(888,107605761626495690282967060),(889,1153061707776221399),(890,127008023158985),(891,8302034745000006516893),(892,117108525670534),(893,141303955308668),(895,3579091739247865643028),(896,959382182841000069),(899,3449175),(901,13134969046239419998249),(905,16912711733),(907,7933005276387560652953),(908,8322490455),(912,138552827412505),(913,66526963794000),(916,1013428127350202515),(917,1148519072331612332),(921,3481957),(924,33249260523574189116170278),(926,3449191),(929,1612464595372122159),(931,1032472521461749202424032722960),(932,2990429),(933,7896161280001246412829),(937,31133566403653505653219348),(938,16040779983),(940,1040455223410835663),(941,1013430327111753876),(942,121508518387858),(943,1445681871416770596),(944,1720444882952609847),(947,8120680496),(948,1139534415213011092),(956,3416445),(958,1585335794821480533),(959,1585320401457291293),(960,1585335794821480477),(967,15101288663),(968,136904298659964),(974,1013422626637553797),(975,314474553005990655443782287404),(976,2924897),(988,12101424440460393521157),(989,127008023158919),(994,1787969185918369801),(998,31133160651856074234175506),(1001,1481734860644581396),(1002,139653010940109),(1004,139652943683681),(1006,2064437),(1007,101167352037523),(1009,76775202269755489650253956),(1010,193520556695625),(1011,1441221703438245905),(1012,1788082989398564889),(1074,1720444885033271358),(1077,110511187443849),(1078,3416421),(1081,3383607),(1082,4612235513113774637133),(1086,1153061708313116883),(1088,136904768167988),(1092,3383679),(1100,4686022494356415168604),(1101,210562987049040),(1102,140204712927452),(1103,140204713124072),(1106,3416405),(1107,1950128461331185702),(1109,3514721),(1110,127008023134409),(1114,122060220735623),(1119,959379434061930644),(1121,1387138925356941332),(1123,9150274193224595308596),(1125,84122639433780),(1126,3320765255823988736044),(1130,968384434159108228),(1133,120960709206164),(1134,21475876912),(1136,21476401200),(1137,121510330744989),(1139,1044947826982305928),(1141,3416373),(1147,945888956936517634263725096980),(1148,69827377684528),(1153,1013428127350202503),(1154,3383655),(1156,116010826260646),(1158,139103053660317),(1169,136904768413849),(1173,905311496300560529),(1178,1396185707164614694),(1180,86321931657350),(1181,1531274456545517588),(1183,279249567927812104),(1187,170427993727014),(1188,3579091732649990455304),(1189,3579082725450735730696),(1191,1153061709319880926),(1192,4685896367176019271718),(1201,1589804757013643302),(1203,175930383720496),(1207,13134545706772720951337),(1208,4686022487209388245054),(1213,226505905651804),(1221,1396185707164639270),(1224,3579091735399373381661),(1226,122112428582363844086906905),(1227,1612349146651058246),(1229,1278005),(1230,12101424440460527869977),(1234,136901614297140),(1235,193522570109020),(1236,118211661643980),(1241,1753113),(1244,21476286526),(1246,240188175608655739887695306760),(1247,17047216301),(1248,1490969),(1250,8707655931444088512657),(1256,31131979875570177766735876),(1259,2629913),(1267,13909417040410885677094),(1268,1535771458297954312),(1269,139103053717710),(1271,14899929301),(1273,1040455223679312073),(1274,14430027923),(1275,136904567234744),(1279,38387490413869084560539692),(1284,9445881522747927675086),(1287,1265570875697807428),(1293,572025880273731646),(1294,117661166788679),(1299,1153060607928934560),(1300,140202833797318),(1304,1491031),(1308,572017632124321840),(1313,9664077865),(1315,1612345298226036774),(1319,1720444885033402430),(1320,210015244755031),(1321,8523817008),(1322,100066028134454),(1323,2140070035821533798404),(1324,1720444883154198590),(1325,139104060407987),(1330,4686035998008270356542),(1331,572010485097603134),(1333,14899929267),(1334,1531277205727518788),(1335,1585336894333083677),(1336,1585336894333083733),(1338,193520556793941),(1344,1720497661725851710),(1345,13208332681418425950249),(1346,21475287088),(1350,140204713124045),(1352,1139527817807634633),(1353,69825498578992),(1354,14094708658021262041135),(1355,99135643833552435346219033),(1356,8301940153461960220805),(1357,3137817),(1358,1878056575655616589),(1359,1720444884831576111),(1361,14021056788617746849869),(1363,13134536697925339521029),(1365,1400679964164538406),(1367,4575283472122610548780),(1371,693271812246254257468029861894),(1372,196819494387719),(1373,4021840617514677665836),(1374,13909417045359224873001),(1375,1878069770868924493),(1377,1261054627659587589),(1378,1148557008368713906),(1380,13209454080476299665487),(1381,127008492937348),(1382,66522131365896),(1383,222105241526313),(1384,1396220891536703526),(1385,1603340847884836932),(1388,4575283473772683313201),(1390,175930383663151),(1391,210015244501051),(1393,69827377766492),(1394,118211594494087),(1395,122060220833990),(1398,196819494412295),(1399,990910129817288852),(1400,13208332681418425835527),(1405,1139540462862188716),(1408,8560329699926614810760),(1410,196264503443464),(1411,981902929958609095),(1413,1824027674583752780),(1414,38386973868998523199995908),(1415,140204713124076),(1417,1044947826981871749),(1418,127008492937417),(1419,8560221605838304977032),(1422,8117490718327281189009),(1424,69826371133488),(1426,12987985061900918005828),(1429,13134644785966536564809),(1432,1396172513025081391),(1434,140202431144134),(1437,1585320401457192977),(1438,139104932864184),(1439,140204444491960),(1443,12101519022649973981192),(1452,101165338624009),(1455,193520556761168),(1457,14430150854),(1461,120960709206212),(1464,12544240884268099248148),(1466,572025880273862718),(1468,120960574963845),(1471,12544222866020157857817),(1474,990909029500035205),(1481,1139548160517644445),(1482,140204712927389),(1483,1139548160047939789),(1486,1139548161390157981),(1487,14430126287),(1491,117112082899092),(1492,15385147574503101579341),(1493,175926021529617),(1494,1720444884832075831),(1496,140204444549345),(1501,1139528917520589001),(1502,1139527817807241369),(1503,1139528917520195737),(1504,16846143703),(1506,8449622213886123122823),(1508,66524144803857),(1513,123709488226439),(1516,14899962071),(1517,127008023060627),(1519,4685968444013859700798),(1522,905311496300560519),(1525,1031445275377049801),(1527,1013411081765462164),(1528,140204713124024),(1535,1121522214787014809),(1536,139105000063069),(1537,1837521980522930254),(1542,886453927976544622506294968326),(1546,123709689569481),(1547,1139532205316579349),(1555,75324666880020),(1557,4685909894469320687636),(1561,1031442526463664276),(1565,38388006954235494054682697),(1570,1139547610023387289),(1574,13208868674097728208934),(1582,122060220457095),(1583,8191322730618124664967),(1585,123709689569425),(1588,126452360929359),(1589,30829305680793252013326340),(1595,8117549279416625111173),(1602,14899929235),(1603,11363649242107862130708),(1610,9408965508355497320620),(1614,1071984270166999175),(1621,4686017981958345646118),(1622,1139534415213011140),(1623,1139534415213011077),(1626,27447959598),(1627,124826276812127629019258942),(1630,8227819880551750754342),(1632,12544240880419607224340),(1633,14093884496543895789647),(1635,210015244632123),(1641,1612356293946564646),(1642,13209454080476232441935),(1653,15237452008780970213426),(1659,732949363068065805943653335046)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753178 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16e205fc141017d 0x10fc02382950c02 0x2e7c003843d0546 0x16d427b82aa8283) (w 0x702192c0070b72 0x125417f860118ba 0x199c49182930522 0x149217fc0070546)) (q (w 0x30cc40c43d3892a 0x702292c0c101aa 0xcbc005454b916a 0x662197c5a5081e) (w 0x2b4430741998816 0x90454185770b2a 0x9060d48873120a 0x5ca207c18f0bc5))) (q (q (w 0x157e09a813300f6 0x9e407a85a50751 0x2d8a2b5c3a70502 0x13942dd457586a6) (w 0x9941c244e58942 0xe1646a855a84cb 0x156e30184ad13cd 0xa022c3c3d7008d)) (q (w 0x10b22cdc0f5031e 0x17ec07c85e3065e 0x167e2978b62885b 0x9922f1c4a10b75) (w 0x9962058ae501a2 0x2a2f3c2a10bc5 0x32e06585c301fa 0x153207ec04116c5)))) (q (q (q (w 0x8b40e045f38372 0x70613187df0522 0x78a116c2030859 0x7920e1c1cf0386) (w 0x6ee14a82930376 0x98414a81b503e9 0x12aa130c72b05fa 0x5c46142938322)) (q (w 0x97c00540198032 0x77e035807503be 0x10b60c482fd064d 0x293a0f1c1bb03c5) (w 0x782178c2f10af6 0x161c64244ab82ea 0x1d42a6800b13ea 0x15840d8454d80d6))) (q (q (w 0x1586243853a8363 0x161e13181030c71 0x182606d8c010e45 0x67c22183350da1) (w 0x14040a585530c02 0x52e14f85a30b42 0x110e13184131589 0x1ac280c0750015)) (q (w 0x81c10581ce8aa7 0xf5402180a2840f 0x9240e781e50412 0x15b4304404380f6) (w 0x28c124820e8147 0x16a430f856d0b9a 0x9c14f8261031a 0x15b40c685271066))))) (q (q (q (q (w 0x9842d4861f0aba 0x155a013c14b053e 0x18220c5c1bb0316 0x110c0c581cf0492) (w 0xa7c13082070b9a 0x20cc2d4861f0296 0x1ffc422854d004e 0xa7c0ee8136804f)) (q (w 0x2d7c3a585228297 0x154c06d80e30e46 0x98409b81330086 0x16cc3b688ab053e) (w 0x2d7c41340438296 0x5ac1ee40db81b6 0x16cc3b688ab01b6 0x1a5c22a80430d2e))) (q (q (w 0x16a430f80270087 0x36e0c48354804f 0x155a0a5c0e50275 0x52c09d84fb01ea) (w 0x6ee3ff818b854a 0xaec4074027804e 0x1dbc33087af039f 0x206c2d9876d1156)) (q (w 0x9e01381dd9066 0x81e14c81b70bad 0x22a06dc29901b5 0xe543cb81a700f6) (w 0x1f24466822b047a 0x7bc2e68a750fca 0x1ee1a081f703e2 0x141411e80a30f29)))) (q (q (q (w 0x211455788cd02d6 0x29d43f2807b0f92 0x1bcc2e685d90682 0x1db4455886d03ee) (w 0x8dc164876505a6 0x16cc3b786c5060e 0x203c0f7844b05c2 0x1ffc14f82611036)) (q (w 0x1f740218833004e 0x14441340278376 0x9e01381dc8087 0x29d43f28cb50719) (w 0x1dbc359824f1662 0x16b43b688ab0682 0x9c40d880f108a 0x6442ae407b9066))) (q (q (w 0x1072045c1e103ca 0x165c16f815108ea 0x67c14482b70232 0x2c018806b0116) (w 0x1a4c2cd83a70d72 0x29d43f2843b046e 0x16a454282eb0682 0x1dbc35986c5054a)) (q (w 0x1db44558765114a 0x90c42240a38b66 0x1db4455877d0682 0x28e05184730b66) (w 0x203a0d3cac91199 0x9c03d881b0146 0xaec3d7407b9066 0x1db4455876f0cc2)))))) (q (q (q (q (q (w 0x1e8a051c07b0b66 0x9c03d80a3021e 0x43c3d440a39036 0x9e013807b0146) (w 0x33aa03dc2d114ad 0x2e543e440a38892 0x17920ddc2d3109e 0x9a0d8c5cd0362)) (q (w 0x213a0ddc2d50376 0x9c0288827098e 0x317c280813883bb 0x4e615280f102da) (w 0x6ec0f2c4fd0476 0x9e01384d303ba 0x20f414085030d41 0x81c14c80df0b96))) (q (q (w 0x21b442287ff0f92 0x43c16d85b30eca 0x7740dd80270f5e 0x206c4078051104e) (w 0x3bc1c2800a804f 0x1f2414f807701c6 0x6ee3ff802705a6 0xe5448683830bf1)) (q (w 0x18ec46a844109b2 0x15242d480e301de 0xa0c04082d5109e 0x7762d480270376) (w 0x108c2108cd508c5 0x1a2c16180c90032 0xdc08c82c906d2 0x2cc43cb82eb040a)))) (q (q (q (w 0x18f435986c5049e 0x24143b288a50ede 0x16bc3b688ab0ec6 0x21140dd81dd02d6) (w 0x1a3a064c8331336 0x4c1618067047a 0x41c56682d1021a 0x1b143d782850592)) (q (w 0x1d94452876f0c7a 0x9c0ddc3650b66 0x8f434540c98192 0x41c08683b900ce) (w 0x19e16882c90026 0x9c064864f0fb9 0x1d5c13940c99036 0x2b241b48cb50dae))) (q (q (w 0x10a0eec5030e86 0x15aa064c81b0192 0x2a0f7c2a50322 0x3c4156859b0712) (w 0x36c3954205854a 0x1ffc104c25b0532 0x159a107c0c90417 0x13a41df8aa30966)) (q (w 0x1eba115c4730e46 0x20f40f7823d821e 0x29d43a3872283df 0x5cc5648475013e) (w 0xa942ff82050f92 0x1d8c482876506ca 0x140c2d5876d1156 0x20cc0f7823d108a))))) (q (q (q (q (w 0x209c10780c9004e 0x1584514402780a2 0x7be2e58280813f 0x213c26981e50f5d) (w 0x7ba0f2c0c9098e 0xa64642800b031e 0xb6c3e489c1040e 0x131c0f284d3109e)) (q (w 0x1b6a013c0270192 0x9c41340c982da 0x322013c81b00a2 0x4aa0f2c081054a) (w 0x2a1410980370876 0x1acc362894705d6 0x1ffc29585af0ede 0x17cc0f1412b804e))) (q (q (w 0x141c05981b9053e 0x7be3d780b38952 0x2abc11b84ab0a2d 0x29b43f283410ece) (w 0x203c41e82d5061e 0x9842a982e103ee 0x229414f87df052a 0x1db4455876510da)) (q (w 0x6e40f787af0b66 0x7be0958833004e 0x1f743e4890d088d 0x21c31d82d3072a) (w 0x9c28384a906ae 0xc3c59283b4810f 0xcc407883d0682 0x18f406a8acd0026)))) (q (q (q (w 0x1b8c3b288a50ede 0x21c2d9876d1156 0x10c09581ef1066 0x21e32287dc8027) (w 0x1444138013004e 0x10bc47383948027 0xd4425e8081166a 0x9c00981bb0257)) (q (w 0x186400540138086 0xe1c12e818903b6 0x1afc156850d0b36 0xa020ddc2a501e2) (w 0x32720edc1910686 0x62400581f50b06 0x14342cd838704ba 0xa9407886bf055a))) (q (q (w 0x7de009820a83df 0x76e28384a903b5 0xc4c20e8b250305 0x203c3e4830f08ea) (w 0x2294219852b107a 0x21b43b688ab0dc6 0x4ac0ed85ab0eca 0x4c0dd812b854a)) (q (w 0x4aa0c1c833004e 0x20cc013801303de 0x8f40fb412b8306 0x213a095c0430256) (w 0x9e013812b0c8a 0x8ec26984fd0271 0x4c01381f7047a 0x206c02888270256))))))) (q (q (q (q (q (q (w 0x9e16787668027 0x1a4c01382ef06d1 0x203c53a83410fca 0x4ae2d9876d1156) (w 0xba09cc0131066 0xdd4190808f18ee 0x23544358939094a 0x110445a8b070696)) (q (w 0xbe31d85cd190a 0x24340ee8b971079 0x18ec01784d9072a 0x1b141b285cd0bde) (w 0x22ac3b189050ede 0xbe42285b10eda 0xb4434582e50239 0xbc3d782c90fd2))) (q (q (w 0x1dbc33082d30f92 0xc00987ff0b62 0xc41388330272 0x6ac4a340038fba) (w 0x4c2d7876f0d66 0x9ac37540038006 0xcd4120402f8966 0x23e21e84410b3a)) (q (w 0x209c00184c70fb9 0x5ac58e400380a2 0x1f2448685ea823b 0x12b41ca89910706) (w 0x2cd421783ff10d6 0xd445ed88ad162a 0xc009812b0b9a 0x9a095c84f1066)))) (q (q (q (w 0x189c16182d105ca 0x2b34083810d00aa 0x4ac14287af004f 0xc04382d50026) (w 0x238414840038086 0x2a043c25b0536 0x1dc64288b501ea 0x1cc1f840778536)) (q (w 0xafc307407397ca 0xf1c3ae85810baa 0x14269842502b6 0x1d641ca40898112) (w 0x3d427e80888257 0x1d8c269808e8113 0xb6417241398b5a 0x60e1e0834282b7))) (q (q (w 0x1a4c35f862b0f91 0xa6c12d87e50682 0x1dfc3e441ab94ea 0x1dc38b84ad02d6) (w 0x290c11c81ab101e 0x1ffc419829b010e 0x22ac3b786c50006 0x1de00985b10eda)) (q (w 0x1dbc33081cf1065 0x21e2d8876d1156 0x16c29e81ff0d6d 0x6ae3d787971486) (w 0x7fc170842703a1 0x6ee12d853d060e 0x32540fa8231052d 0x15b44e241cf85fa))))) (q (q (q (q (w 0x4840d54195832a 0x12b4373877d109e 0xad40e741219066 0x8e411f81950d16) (w 0x1fa40d581bb046e 0x10cc3d7810904b6 0xc2e680131066 0x42404381210d0a)) (q (w 0x22ac41984330f5e 0x1dbc36286610eda 0x48600980030b62 0x656419822b109d) (w 0x101401980fb09dd 0x188c566847516fe 0x654090814d0f92 0x2b0c285808706ca))) (q (q (w 0x22ac03b87af0212 0x1db433088a50ef2 0x21142d8876f0eca 0x1ffc00988330866) (w 0x13843d740778006 0xefc1b18746810f 0x11d43bf862b09de 0x29d411c80870f92)) (q (w 0x1b1445583071756 0x1dbc3b2876d05c2 0x20f414d85b3067a 0x1dc348802b0f5e) (w 0x20cc21980030ffe 0x2f243cb40778026 0x1b9c486811d010f 0x16bc3b1808f09b2)))) (q (q (q (w 0x23c3b140fb81e2 0x20cc07d884f0a36 0x21142d7876d1156 0xe6453a8692811f) (w 0x12b41df8537083a 0x11d43bf86a509de 0x21140d4808f0f92 0x22943b786c51066)) (q (w 0x22ac3b189050eca 0xf6a047c5af0eda 0x47c0e581190692 0x1bac46686d5056e) (w 0x1f9411c823f0682 0x1acc3628a8514ea 0x1db445586e30ede 0x10cc07dc80f0b5e))) (q (q (w 0x1dc047852b1066 0x1ca090c0030026 0xe545428a4302d6 0x4841a8842f166a) (w 0x16bc3b786c501e2 0x4c0018077011e 0x2cd4190839480e7 0xd4421784571596)) (q (w 0x13bc25683df01f6 0x1cc3e484750efe 0x10cc001808f0a56 0x16bc3b688ab1066) (w 0x1dc11e801300ee 0x2744351899480e7 0x1a14166810d05b2 0x16c43b786611586)))))) (q (q (q (q (q (w 0x1d9a03bc5c7018a 0x2a64521408f82b6 0x3214005808f046e 0x1fa403b880f116a) (w 0x19842698b95109e 0x1ebc42285b10ede 0x16644274077813e 0x1f242e382db101e)) (q (w 0x27c3d78077029a 0xba401c81d280ef 0x1841878a97168e 0x203c1a88a288073) (w 0x229455f86e30072 0x1dbc3b2876d0cc2 0xac427883d0b66 0x4c27180770c8a))) (q (q (w 0xc039809f0f5e 0x1de09c88448073 0x2b2c0b68089010d 0xe43ff807709a6) (w 0x8ec009800300e6 0x1ffc03b8645109e 0x8f400980730072 0xe02180390ffe)) (q (w 0x4e33e87550c51 0x1082001c0031035 0xe2419540398636 0xebc162404381f2) (w 0x10f2039c49f0852 0x102c03980778dce 0x21e3ee85cd0006 0xe4426083ad00ed)))) (q (q (q (w 0x1de001840b010e 0x2eec37380b515cd 0x93c598807a8113 0x23e19a8ae680f7) (w 0x1ffa02ec05d0d35 0x1de03b809f847a 0x2354005806f06fd 0x10a42a888e3008a)) (q (w 0xe5418e840b0932 0x2d64f78002808b 0x182a056c29f0159 0x168c2ae8713031a) (w 0x4d429781e301e6 0x2d8c07e81b704c2 0xa7c0c58009000a 0x1ebc00185a90dda))) (q (q (w 0x1603b80b50dce 0x43408380570309 0x15fc0d74057959a 0x1f1431287510cea) (w 0x2bbc184836f009e 0x86c02b80c10186 0xc2f787e5011e 0x22ac3718763120a)) (q (w 0x128c14185b30eda 0x211440782d30f92 0x1403b80030412 0x96c14c86ce809f) (w 0x213c16d87c905aa 0x13e03b8003009e 0x169c281824d0145 0x4a40e48056811f))))) (q (q (q (q (w 0x28e2d9876f0cc2 0x194c284808f1079 0xb4c19480a307da 0x824422880f07c2) (w 0x102c20c85d90b9a 0x135c26c87630006 0x22ac25684ed09d2 0x1f22047c5b30eda)) (q (w 0x213c3c082d50c1a 0x12b42748465011e 0x22ac001840b009e 0x1403b85b30eda) (w 0x79c38940059066 0x22ac27484650862 0x102c57285b30eda 0xe5405a84ad063a))) (q (q (w 0x16a430f86f3008a 0xc002808909be 0xb2403d40059066 0x1040454045810a) (w 0x175a020c361008e 0x4ea023c1b90532 0x13e1038299080e 0x2b3c18382ef02dd)) (q (w 0xb343f2838d0d26 0x14743b786c5055e 0x1de2d8876d1156 0x1ce00185cd00e5) (w 0x11943d980f30239 0x2cec27487130f32 0x20dc2d7876d1156 0x12b4001840b00e6)))) (q (q (q (w 0x136426b839509a6 0xa52039c9c1016a 0x1ee14f80ad0372 0x1eec37c8587052d) (w 0x140dc842b16f2 0x102c24f80e900f6 0x135c1ca84d30006 0x1ee1b280b509b2)) (q (w 0x213a042c65315dd 0x27a039c07300f6 0x135c1ca849f0982 0x213c00180b509b2) (w 0xc039804f00e6 0x3e45d3404f85aa 0x11c04f40738816 0x13c03984d3000a))) (q (q (w 0x2d426c84d7072a 0x2efc4cd40058006 0x1dc001884f008f 0xebc5c9404f800a) (w 0x213c3e485cd07da 0x1dc00185c7019a 0xc205804f0f5e 0x2d426c84d7072a)) (q (w 0x127c042404f800a 0x171c03b80c1109e 0x13c03987af0212 0x135c1ca80030866) (w 0x20cc00280b509b2 0x2d8a002c0b509a6 0x126418e855111aa 0x13c002880e809f)))))))) (q (q (q (q (q (q (q (w 0x135c1ca8003010e 0x2142002c0b509b2 0x14027c5b30552 0x5a4058813e80f7) (w 0x21e0e0800a810b 0x22625d83f71805 0x12c41f283f70719 0x27fc02c88cc8117)) (q (w 0x196c45582ba80b3 0x16e2047c6c10d86 0x11cc42686fb0542 0xf4c41e40a38ffe) (w 0x233415d87430f5e 0x1b14330873d1156 0x1e243c2878707c2 0xb244ff830117be))) (q (q (w 0x211425f82f305a2 0x11c4233884d000e 0x2132051c2830146 0x28e051880f0bce) (w 0x43c3d782ab17e1 0x23344ff80bc815b 0x12fc06782d10592 0x2114056885105da)) (q (w 0x1ffc426824f000e 0x2b6051847108ce 0x33c51c83e3024d 0x2c617684bb17be) (w 0x2cc40d683451555 0x2c434488cd0da6 0xb24168811313fe 0x211415588510f5e)))) (q (q (q (w 0x128400385bb113e 0x1ffc407884d049e 0x119c21980a3015a 0x19a404240a388e2) (w 0x16451c8789042e 0x12fc042c1e90af6 0xf842bc8bde815b 0x1a0c56440b18976)) (q (w 0x2d639387410f12 0x206a05ec2190811 0x2c5c1ca40a38146 0x17bc3ec40c3960e) (w 0x16ec15089c0819b 0x1ebc0668331092a 0x2de40148575177e 0x32c5b589ef0816))) (q (q (w 0x336232884d0146 0x2fac1ca8509016d 0x40c3768b9f1776 0x1f8a05bc40b0b9e) (w 0x2dc1e982ab0bc6 0x2dac46d8b79020a 0x1c051840b13de 0x138c23280cd109a)) (q (w 0x2de239881a8147 0x16da051c0a30fb9 0x199405640cd892a 0xb240588c03119a) (w 0x11c423382f305a2 0x1bbc5678a92815b 0x33e0d1848507c2 0x33c194839f1291))))) (q (q (q (q (w 0x1b143308316819f 0x29643c4810d020e 0xbcc16480b1019e 0x1a2a067c4bf00c2) (w 0xc0411c878908b6 0xb4416489ff1642 0x3ee0b5892a81d3 0x119c07ec2d113fd)) (q (w 0xa8c00f410388e2 0x4860038844803f 0x2b944074127909a 0x2efc37c87af019e) (w 0xa40a4840b11b6 0x266c40d8465109e 0x49c42682d50146 0x213c2328028819f))) (q (q (w 0xfdc3548c028053 0x1cd436289051156 0x106c4b787370e5e 0x203c0b5809c8273) (w 0x17da04ecbff003e 0x1e24044876101fa 0x262c43986b30d7a 0x2263ff81a905da)) (q (w 0x1ebc09c883d013a 0x106c23884670052 0x27623a87c901aa 0x2ffc17f85a50281) (w 0x18f405a88cc81fb 0xa1c39c8143034a 0x2d64ff817d02fe 0x2c2c28887830bed)))) (q (q (q (w 0x8e456781fd060a 0xb4416489ff016a 0xb240818b20816b 0x1ebc00f816b1486) (w 0x119c11287ff016a 0x7e014809d08e2 0x276238846701d1 0x11d45ff80ad101d)) (q (w 0x20f404e87af0112 0x11c42338029003e 0x28c06784750f92 0x7e093884d05aa) (w 0x5f43a9859707f1 0x7ec1eb8b628053 0x1c2da84f704de 0x2762f088328113))) (q (q (w 0x27bc04e86350111 0x89c41940899036 0x27424a8570813b 0x1f7400f80891036) (w 0x7e00f88328113 0x2e742f681570d19 0x20f204ec6170992 0x1ebc02d809d09b6)) (q (w 0x24c5218797050a 0x289c1ca405b8c2e 0x132402d816d0702 0xa8404f40938c2e) (w 0x24c051c2ab013f 0x224232801f167a 0x1c00481c0803f 0x266c00f87dc8113)))))) (q (q (q (q (q (w 0x2dc427401f909a 0x25bc0308b048127 0xf8444d8cc2815b 0x133426881be816f) (w 0x3a618887b8819f 0x40e20284030f99 0x172093c2f31855 0xc1c0948219020e)) (q (w 0x39c39386c50cc2 0xbcc25f89a705a2 0x229449d8c8680bb 0xc2c55d413991d6) (w 0x107c21185dd0806 0x3a209fc8a50ef2 0x27aa074c3110fa6 0x154a0a0c5e904ce))) (q (q (w 0x50e09b813301c6 0xc2c19f8339005d 0x22ac321837109ce 0x1abc35888a50dc2) (w 0xbe1f4805f0d56 0x1c6196841300e1 0x1c7c2bd82571199 0xb4416480b10b1e)) (q (w 0x151c53384e901ce 0x189a073c4bf05e6 0x16208fc11f0232 0x22244558a5907ce) (w 0x2c8435e86c30af2 0xbcc25f82451756 0x6940c081d480b3 0xf844eb808a829b)))) (q (q (q (w 0x2c32045c46d0252 0x26742738405067e 0x22943708727083e 0xc2c32c865d0cc2) (w 0x3a403081d90252 0x13e42c98af081d3 0xf844528905083e 0x3a41b386590cae)) (q (w 0x3a603081d90252 0x107a0abc9e90845 0x195c4528905132e 0x76409483670cb2) (w 0x107c081899c82b7 0x196432e88a50dc2 0x2c3a081c06102ae 0x1bf439985050ac6))) (q (q (w 0xa84066883d16e2 0x184440d823d0ffe 0x206a066c007108a 0x56c081415781aa) (w 0x2a34373894f0aee 0x35403086110252 0x40e003881b108a 0x236a02ec01f00b9)) (q (w 0x1740adc0c1182e 0x39e073881a80bb 0x2134090885100ba 0x1763d787dd003e) (w 0x5062e6840b0281 0x18440a081570199 0x1f7402e884d003e 0x18440cc405d8f5e))))) (q (q (q (q (w 0x18404580ea819b 0x22e0ad88510816 0x22c075c63b0199 0x1c07488448117) (w 0x40c42840e981aa 0x22e045881b01d2 0xc3458582b9159d 0x2b423684d5050e)) (q (w 0xfcc37d881b02b6 0x13dc41e85b502fa 0x1c2ec88450116 0x1743d787dd00c2) (w 0x176407884d003e 0x2134419809f1679 0x20ca045c7dd00ba 0xddc067409f8cfe))) (q (q (w 0x127404e40ad89a2 0x117c27b82d30f92 0x1740458833000e 0x11c02ec7dd109a) (w 0x21140738850808f 0x2134003801f008e 0x1f72023c8330fba 0x11c155808b97e2)) (q (w 0x1f72023c05d109a 0x213402382ab167a 0x39a023c80f00ba 0x213c16987c9177e) (w 0x20cc003884505aa 0xe6c3cb409d90a2 0x185c1698bab0f92 0x24d443986bd05da)))) (q (q (q (w 0x93c00388450352 0x213442880470fba 0x1ffc62287dc819f 0x17400f809d019e) (w 0x2a34253409d909a 0x2c11a8274819f 0x87c1ac879710fa 0x2434017826709b2)) (q (w 0x6a440d80cf128e 0xc943ff8105019a 0x18ec1e786110cce 0xbe4198007108a) (w 0x1c07e84f71245 0xbe01787dc819b 0x27401780130fb9 0x11c426805d003e))) (q (q (w 0xf445734013901e 0xe944f5837d160e 0x102c548832317d6 0x11e2ba80ca805f) (w 0xb5442782d30f92 0x179c3ff405d8026 0x2764268013047a 0xbc40d8285024d)) (q (w 0x138c32a85550c36 0x1c7c53880b4805f 0x147c01481390742 0x1f7440d85d9050a) (w 0x2114017883d00ba 0x274003801f0f5e 0xa6428884d0026 0xb4c3e4849d00b5))))))) (q (q (q (q (q (q (w 0x20cc3ee85e11036 0xa44268013013a 0xbe30887dc8053 0x16e1a584d90881) (w 0x184402d80951411 0x4c01487dd000e 0xaac2f14029909a 0x1762b7843e80b7)) (q (w 0x30c18f8b130a41 0x155402e85a10822 0x1af43f3879700fa 0x6a43e4893510e6) (w 0x21443ff82d3049e 0xbc02d812117fe 0x213400980290caa 0x1765df87c8805f))) (q (q (w 0xb54169881b109e 0x1643cb407d8716 0x1f2416882c902d6 0x1ffc151871705a6) (w 0x1c5a02cc05b00fa 0xe2c3ff82a308fe 0x16441985e11036 0x16c0908851107a)) (q (w 0x7c42680130052 0x18441e4401f805e 0x16602d87dd0b9a 0x1643ff82a30115) (w 0xbc00f8121107a 0x4e42680130052 0x2a200fc4091131 0x2e141974029853e)))) (q (q (q (w 0x26ca017c0f30856 0x154c09a40598026 0x13da02dc0f30556 0x248c017832f01ee) (w 0x16c51880f3000e 0x1643d785c3177a 0x266c427881b0946 0x4c42688270cf2)) (q (w 0x1e4037800a8027 0x4e16a8012805f 0x16623b83e51295 0x2a02dc4bb016d) (w 0x1b1c00940798062 0x22e419885100fb 0x94203dc07b0025 0x22e009808b000a))) (q (q (w 0x1f1a04ac1b3104d 0x236c24b84930256 0x14d204ec40b0eb6 0x4a01dc5330076) (w 0xb2409e40a98b8e 0x93c49a811305a2 0x4c2d7876f0d66 0x15a05ac4a90a0e)) (q (w 0x1ffc0dc80a10422 0x214428384a9016a 0x191a050c013000a 0x2d62058caf0b86) (w 0xe8c24187490ad1 0xa9c20184230a1e 0x2d440d8cc1061e 0x138c050883d05a2))))) (q (q (q (q (w 0x1d9443688a5108a 0x213c16987c90b5e 0x206a050c0130116 0x30406a80c38ed2) (w 0x22c42780a10197 0x27440d40a185aa 0xb4c05480c101aa 0x1f7204ec08b0142)) (q (w 0x27441380a185ee 0x60402b409d8026 0x1dbc36280cb11ba 0x16ac3b18889120a) (w 0x22c413800510a2 0x4443ee8013013a 0x1440240578f5e 0x13341ca408b8fee))) (q (q (w 0x215c002882a813b 0x208c00288388153 0x39e0c085fc819f 0x29bc58585d30d25) (w 0xcc56640e98626 0x3de60a8b008067 0x1ef440380b51015 0x210c0028824816b)) (q (w 0x30546138b008207 0x20cc25e80cb13e6 0x4c407884f104e 0x32e02b807d108a) (w 0x209c082c00510a1 0x32e00980cb0227 0x203c090c5e11035 0x32e35a80ca824f)))) (q (q (q (w 0xaa420c80570169 0x2d600982d30b5e 0x3540838033062d 0x32c02b80b5100e) (w 0x16bc3b786610d8a 0x1ba2019c8450026 0xb2440d80b588f2 0x1dbc33086f50d8a)) (q (w 0x211401980130b5e 0x41400940338196 0xce16880330257 0x4e616482d10169) (w 0x1b1433086f5103e 0x212405485af0ede 0x15c21980331026 0xce12880cb0026))) (q (q (w 0x112065cb9f13d5 0x16bc3b786610d66 0x19c09440458026 0x1f3c023882101aa) (w 0x1403e881505a6 0x18f433086c500ae 0x16bc3b288a50ede 0x8cc00940478026)) (q (w 0xd6001803480cf 0x4c023807d00ce 0x1c045728086808f 0x35401340678816) (w 0xb4c3e780671042 0x1402288150116 0x9e009852b0866 0x4c01382330069)))))) (q (q (q (q (q (w 0x16a402382b300fa 0x9e01980570026 0x7342fb858d0789 0x2372023c2ed175a) (w 0x14e0948053048e 0xec60685790689 0x198436280528077 0x1dbc16486330d32)) (q (w 0xb0a029c0130b5a 0x18c2ca82531572 0x1a3c316866b00a6 0x18f41648763120a) (w 0xb4400985ad0ede 0x1a3c36b803a80a7 0x20ba01dc6330cea 0x304061880b0a4a))) (q (q (w 0x2bb401d406380a6 0x2414164806785a2 0x4c2d687630866 0x9c02280630a06) (w 0x39a022c0570066 0x16b43b18889120a 0xb4401d40638026 0x14c28180668077)) (q (w 0x11406a82c9021e 0x241402b843300c6 0x4c01985ad0ec6 0x19e25a817a808b) (w 0x1d8c48282c90075 0xee28180130b5a 0x2c0188067104a 0x1f042e18417005e)))) (q (q (q (w 0xb440482d3102e 0xb608880130d2e 0x1b14016818115b9 0x1d8c44489050ede) (w 0xea016c0130b5a 0xbe031805315da 0xb402880d5021e 0x16b43b18905008a)) (q (w 0x15c01980270026 0x1f0c3808086805b 0x1fe4169840b15ca 0xc6295880b1032) (w 0xee403867f1019 0x201c01d870b1959 0x1d9443680310242 0x16b43b786b30c82))) (q (q (w 0x1b1409c40318026 0x16b43b780310cc2 0xb415989b30026 0x4c01980270b52) (w 0x1784410402d80ae 0xc600288151072 0x6c024889d1059 0x4c01880350d2e)) (q (w 0x106400188508063 0x15c013802d0062 0x334c2f840278026 0x1c82016c57b034a) (w 0x207c41b88130bc2 0xc6013807d00ae 0x1d8c48280d5005d 0x19e408780130b5e))))) (q (q (q (q (w 0x1dbc36286610272 0xcc00980310b5e 0x444054402f80ae 0xb540098027005e) (w 0x20240028814804f 0x1f3c00287c0805f 0xce00188208063 0x2b4a01ac4770c7d)) (q (w 0x13ca022c6050aca 0x8e34a80230826 0x209a013c0270f5d 0xbd2024c0270166) (w 0x67c09e85430aee 0x2224168898b006e 0xbb43b787630d66 0x141c08987ff0b5e))) (q (q (w 0x1f22029c013000a 0x191c1ca82d30f3a 0x6e448487df0f1e 0x15e013829f0582) (w 0x18e04084bd01ed 0x46416e809718d5 0xdc3e48bbf1036 0x1ffc176898b05a6)) (q (w 0x222416a884f00ae 0x1d8c359863d114a 0x9c2d6876f0eca 0x209c41e80130226) (w 0x50a02bc833108a 0x18a033c027053e 0x124029406393e6 0x15c41388450952)))) (q (q (q (w 0x14e00d87dc8093 0x15e01380f30e25 0x4a043c539109d 0x14e009811300a6) (w 0x25e16a87190025 0x209a054c6791035 0x1f40294097812e 0x17602e802680a7)) (q (w 0x17402b86df0855 0x14c04b840b05a6 0x4c082809680a7 0x37441e405780fa) (w 0x2c1b48bc50586 0x5b42a483eb01c6 0x93c00980270b52 0x14b440d88331336))) (q (q (w 0x22240298365008e 0x124127822105a2 0x1d8c482843300ae 0x262c17680370ed6) (w 0x16b43b786b30232 0x2eb2023c013012e 0x10841b7858f0a62 0x9c416180190022)) (q (w 0x229431e880f06d2 0x262c3b686e30eca 0x46410e82ed006e 0x12412782211112) (w 0x1acc3b189050866 0x25c2d6876b0ede 0x14c023881b0026 0x10cc08987ff00ae))))))))) (q (q (q (q (q (q (q (q (w 0x20ca008c013012e 0x9c008806702da 0x6d4181401180ae 0x104c3ef80bf0522) (w 0x444cd401984c6 0xde03e88328023 0x4c002807b1071 0x12043ca4037806e)) (q (w 0x32d43a685690de2 0xedc016819b0a52 0xb540b188450122 0x1d94436802702da) (w 0xb443b18889120a 0x442d6876f0c7a 0x12b424d83970026 0x27d45ed837906f6))) (q (q (w 0x1b41f586f70016 0x5b4098861301f6 0xe52016c027006e 0x9c0b683ab023a) (w 0x7cc1db8afa808f 0x317c22e839503e2 0x11c041800917a6 0x127400e816302ba)) (q (w 0x9c452181d68013 0x4c402580fb0022 0x16b43b7868502da 0xb401b80270026) (w 0x1c40538046803b 0x441798bab0f32 0xb54013816d0f1e 0x4c43c780110012)))) (q (q (q (w 0x1dbc362802702da 0xdc00e80130b5a 0x294c00940098256 0x71409b80691486) (w 0x44005816d0b52 0x9c07180ef0026 0x294a00ec0370012 0xb600980111486)) (q (w 0x2640a381f10495 0x234052803d02be 0xe5424d802d18c6 0x740a9878f025a) (w 0xdc5e9816d0022 0x2407180ef0016 0x209c4cd812b004e 0x16ca004c0130142))) (q (q (w 0x4617681a90ab6 0x11e4009c0e90c55 0x1dbc3b686c51156 0x844f5401d8b66) (w 0x9e004884f0982 0x10a016c75f1509 0x25201bc009045e 0x94116403d804e)) (q (w 0x48c3ff80258012 0x9c01e8827109a 0x101c14940278f5e 0xc6201ec299040e) (w 0x43c01340438c3a 0x1ffc004803c808f 0x2b94068403d808e 0xba023c0090816))))) (q (q (q (q (w 0x16cc405801b0552 0x11c20c850b0076 0x74021403b909e 0x2427180050b52) (w 0xec427801b0226 0x254427809f007a 0x76044859e8037 0x18dc393814d0025)) (q (w 0x197433089051112 0x6c42640138cae 0xee023880e8037 0x4a406080cb11b5) (w 0x1f2442888450026 0x102c1f7803b00c2 0x27c004800701d6 0xf442780270036))) (q (q (w 0xee00484e48037 0x9a01ec00901bd 0x6e00d88270222 0x1cc1ca845317b1) (w 0x243d780210982 0x9fa010c123104e 0x24d40e8824d02ea 0xb3405e84090342)) (q (w 0x10d4359868505b2 0xbb45ba85ad0ede 0x43c01040278012 0x10e09388268043) (w 0x11e4166840d05f1 0x2431840478b7e 0x14e00481648093 0x843ff40578f5e)))) (q (q (q (w 0x209a033c05700bb 0x2407f880f1866 0x33dc298816680d3 0x5c00a825902ee) (w 0x194433b80e10002 0x11e4166868b015e 0x1a1436285c705b2 0x16cc3b188890ede)) (q (w 0x1064000c00900c2 0x1a401e81490036 0x6c03b80ce802b 0x17401e8069002a) (w 0x12200bc0670042 0xbf414b810d033e 0x2bc00b82b1105a 0x52420c80150b8e))) (q (q (w 0x1a1407f825b051a 0xf403485b30ede 0x24033802100ba 0x203c1328826802b) (w 0x401840178012 0x106400a801705b6 0x19c02e803d0036 0x603381110042)) (q (w 0xb34332808502dd 0x151c23b8469006a 0x562df84bf05e6 0x88a000c0011099) (w 0x5e00487b50c36 0x2403986e713dd 0x1cc303861a8043 0x17642f787af0446)))))) (q (q (q (q (q (w 0x24000840b0036 0x5c01087ae8093 0x4024801b0bb2 0x1e3c05689ee802f) (w 0x5e4e08827002e 0x8ea00dc16b0265 0x28c400b402187b2 0x15ec0b7838c802f)) (q (w 0x16c16380590093 0x16fc19d80611876 0x269412d801c80b3 0xb8c01e88270012) (w 0x5c00089a504b6 0x401286b50012 0x1d40e14001802e 0xc42640178016))) (q (q (w 0x6a465e8602803b 0x229c393402585da 0x16e2a389a70b22 0x17602f82451379) (w 0x21340008003009d 0x39403c84f8809f 0x17e00480c101ea 0x1622033c0010151)) (q (w 0x22043d7406994e2 0x1c6004849500db 0x24036c55500d9 0x1d6000881a80e7) (w 0x6e00480f10035 0x6c3e4847500b5 0x2144176836b0f2e 0x203c1178bf10352)))) (q (q (q (w 0x213c00387af108a 0x13c03a807300e2 0x13a02dc7ff0012 0x13a036c00900da) (w 0x6c11d407380e2 0x1cc0d4805d0f2e 0x21144078093045e 0x176403687af0ffe)) (q (w 0x13c003800100b6 0x60c140404f8012 0x1761a0806880b7 0x1b04361865b1156) (w 0x13e4e0804e80d3 0x16e004800100b5 0x9e2036c0090325 0x2413e40738012))) (q (q (w 0x1e600486ac80ef 0xa0203dc00904fd 0x2407f407d8012 0x21600480e48107) (w 0x3d2046c00901d9 0x2408040918012 0x25e004825a812b 0xd3204cc009030d)) (q (w 0x24463409f8012 0x29600488ca8143 0xd7a053c00906a9 0x2419340ad8012) (w 0x2ce0048880815f 0xfd205dc0090175 0x2432440bd8012 0x30e00481ec817f))))) (q (q (q (q (w 0x1b3a065c0090211 0x2414540d18012 0x376004841481ab 0x88a06fc0090919) (w 0x2424c40e18012 0x39600484c081c7 0x1372073c0090405 0x2427040e98012)) (q (w 0x3b600481f881d7 0x802077c0090275 0x2428640f38012 0x3de00482ac81eb) (w 0xf3207dc0090a75 0x2415840ff8012 0x42600485408203 0x153a08cc009025d))) (q (q (w 0x242c541218012 0x4ae00485c4824f 0x101a096c00902b1 0x24015412f8012) (w 0x4c600485d68057 0x177a099c009090d 0x242fd41398012 0x4f600485fe8277)) (q (w 0x12420a0c0090379 0x2423041438012 0x526004829a828f 0x9a20a6c0091349) (w 0x2411741538012 0x3c600480f082af 0x172a07cc00901f1 0x240c841598012)))) (q (q (q (w 0x57600482a482b7 0xe9a007c009001d 0x241c4415f8012 0x59600483b282c7) (w 0xa620b3c009031d 0x240c441698012 0x5f600484ce82f7 0x77a0bfc00904bd)) (q (w 0x242cd41818012 0x61600481e48307 0x52a064c0090191 0x2406d414b8012) (w 0x61e004842c81b7 0x103a0c4c009040d 0x24020418b8012 0x2600484ea8083))) (q (q (w 0x5fc25a8bc5002d 0x16a00bc15b02ba 0x7820bfc15b02ba 0x636176819f1372) (w 0x32ac2ca84ad1899 0x574176818d0512 0x1dbc35986c502b6 0x6042d88763120a)) (q (w 0x1ebc0ae801702fe 0x1c44138833109a 0x1d433c852b009e 0x21340ab8b3c80e3) (w 0x1ebc413801102ff 0x213c02780711066 0x2132008c0750cf2 0x44c3d7885102a6))))))) (q (q (q (q (q (q (w 0x13c33c80111066 0x9541b9401180ea 0xbc41d882d90b2e 0x16fc0d48abd126a) (w 0x1d943bc876f0d66 0x1c62d687631112 0x1d943bc816f095d 0x14c429b418d8b5a)) (q (w 0xb640c6807f1752 0x2414256857b18d2 0x1d943b18a1b16ea 0x44c2d685bf05da) (w 0xf4c00b884d101e 0x20cc295850b0866 0x21340288827009e 0x1ebc008807507a6))) (q (q (w 0xc0388850802f 0x35a038c0010a16 0x8ec064801b0096 0x55c23782ed1066) (w 0x6a4038884d009e 0x1d400887af002e 0x5e02788328023 0x2dd416682d907f9)) (q (w 0x5d403d401b9436 0x8e40d0868503a2 0xbb42d6801b0ede 0x574254805a8097) (w 0x274565404f82b6 0xeac0788125023a 0x12740b68bab0f2e 0xe542de8b9680b7)))) (q (q (q (w 0x19425684cd0bea 0x2b2c006811e80cb 0xb2c11c868b00ca 0x1f241768a5305ae) (w 0x1c42682ed00b6 0x1b14089804f0582 0x16bc3b188890ede 0x5c02888270046)) (q (w 0x1d43d780010006 0x444228007109a 0x13c535804a80e3 0xbe42568acb0122) (w 0x1d8c4448071109e 0x44c41380230b5e 0x1c426800300a2 0x4400b88450f5e))) (q (q (w 0x2a008c00100ea 0x43c00840179532 0x4fc202800e8023 0x11f45d486051546) (w 0x2dd416c8579031a 0x3e2df8779114a 0x2cf2008c0110ffd 0x23dc56540238146)) (q (w 0x12e00680d90622 0x2fba019c0331039 0x1c60ae804f81e2 0x1fe3d880030f69) (w 0x5201ec03d0021 0x4200acae308f6 0x1b1c419409d81de 0x44c06cc84d01af))))) (q (q (q (q (w 0x5da08ec84d0866 0x15e4261853102a2 0x19bc6638adf01da 0x43421d82c3016a) (w 0x1a14362850b05e6 0x198456187631112 0x31403085af0ede 0x31603a803d0b8e)) (q (w 0x2c2208bd300c9 0x240a5852f05c2 0x4404b80e70292 0x1f2424e80c680cb) (w 0x2d456f82cb095a 0x31421d8a43101e 0x198436282f314a6 0x222403287af0ede))) (q (q (w 0xac42285ad0ec6 0x213c03a803d0022 0x2134082884d023a 0x101423e803880cb) (w 0x1a8c16185590b8e 0x52429784408073 0x316008809701ce 0x240a582e10c9a)) (q (w 0x5a063c0110292 0x1e8c3c587291206 0x3c5d58237072e 0x22241798a530cc6) (w 0x1eb43b686e30ec6 0x142c16c82db0f36 0x1b1423c8765059a 0x1d401585ad0ede)))) (q (q (q (w 0xf406b80c70022 0xf42858038801f 0x134182801a802f 0x229434280170b92) (w 0x19b404c86cd0d1e 0x142c3308ac30d16 0x11e43b282cd05b2 0x3c2d7876f0d8a)) (q (w 0xc2007c03d00ea 0x3bc078801785b6 0x44219800f0292 0xb342e883068073) (w 0x1fc16c85450fd2 0x1dbc36286610072 0x401e80750b5a 0x1f2a007c065001e))) (q (q (w 0x2a6c3f4403985b6 0x1722026c68b0cc6 0x18dc06986a301e6 0x196432e81d906da) (w 0x142c02687e90616 0x1a2c336803d00c2 0x3e007884c809b 0xe4c12583d10d75)) (q (w 0x110401f8173071e 0x113c0988459137e 0x240be81330016 0x274073892301d6) (w 0xac04b80ff0f5e 0xf4008814d0112 0x19630d80e0807f 0x4401f87af01fa)))))) (q (q (q (q (q (w 0x65c061403f801e 0x195c009823f1112 0x2144094847911ba 0x3fc0608061011e) (w 0x213c419809d101e 0x5344fb802b108a 0xfc03a800f0022 0x17044074013807a)) (q (w 0x1d401e80131066 0x44007814d13ee 0x13d42274013807e 0xac04b817d018a) (w 0x134347403f8022 0xb64166866308fa 0x195c44482f105e6 0x203c03a80610252))) (q (q (w 0x4ec01f87af13ee 0x30401e80890b72 0x21440158845013a 0x53459e884f167e) (w 0x3e00780130022 0x19e405586c70065 0x20cc4138001109e 0x11ac40d4013801e)) (q (w 0x452887871156 0x3c41988270972 0xaf406080fa807f 0x4c01f803300fe) (w 0x209c41984b90002 0x1e2009c011001e 0x100423986ff0182 0x4c0a6881b0cf2)))) (q (q (q (w 0x25c00088330972 0x4e008800f104e 0xfe0078067104d 0x1e94026c1490915) (w 0x19e00880970002 0x19a03ac0f100f1 0x3c413803f03d6 0x1eb4114805e807f)) (q (w 0xcec19b88a500f2 0x1e0c16c82cd0472 0x25c52888f902e2 0x19e4200803d0056) (w 0x209c0a689f7101e 0x44000881b001e 0x440a684508003 0x6009803f0002))) (q (q (w 0x6000800f1365 0x5140f8819d0281 0x3e00080e501be 0x4604a816700ed) (w 0x44005808d01dd 0x25c0b480138312 0xf60ae855e8057 0x2e7c471403f81f2)) (q (w 0xfe01f80e50816 0x151c38f858f02f1 0x5ec0fa405f934e 0x21406f807d057e) (w 0x4c2033c1830016 0x5240be8b150a96 0x29c4df819c80ef 0x52400480ef0122))))) (q (q (q (q (w 0x10ec05a407f8002 0x1dbc33086c505e6 0x22656f80858b5e 0x71c36c8345148d) (w 0x2bb42898a970c5e 0x15f418a8a9d0a06 0x130c3a886eb198e 0x41c3f480850996)) (q (w 0x24143b2886d11ba 0x1db437187631112 0x1b1423c86611586 0x1f2042c5af0ede) (w 0x23e005808d82ce 0x25600580950119 0x252047c159011d 0x1e8428e4095824e))) (q (q (w 0x56407740999656 0x17204ec0a30312 0x17605e86590e3e 0x16e2055c0011079) (w 0x3642f7861b0146 0x43c01b87ae816b 0xac06c88270ffe 0x30e0788162817b)) (q (w 0x300c56c8a0f06b5 0x1a44b3805d061e 0x206c18780b114ce 0x17641768503101e) (w 0x3dc04780c30f5e 0x209c01d80bd0156 0x1ffc06c80a3016a 0x1c42280d9013a)))) (q (q (q (w 0x11d402f405d81b2 0xec407881b0f92 0x240be80668077 0x2f401d80aa80bf) (w 0x17a01dc05d01b2 0xec419405d8312 0x17e06587ae8077 0x406c803b006e)) (q (w 0x290c0d4802c806f 0x3d40b587ff02ea 0x1ebc0ab813d01d6 0x36400388450196) (w 0x17a016c0010076 0x1162033c00102ae 0x35400588d506b2 0x1a60af843d0b4a))) (q (q (w 0x1f452d806d0ae5 0x1b6000809101aa 0xccc1d4829d1351 0x1f541fd806d0016) (w 0xdc2f7815f00d2 0x401d80cb0f5e 0x19c2f785b90c36 0x203c06c803b005a)) (q (w 0x1c27b80b2805b 0xec0008365006f 0x17c01d406781b2 0x20cc000802d00ce) (w 0xee0d4869e805b 0x21a016c02d104d 0x19e016884d05ee 0x1a642782f71099)))))))) (q (q (q (q (q (q (w 0x28440080eb0079 0xb433c87190f62 0x1e7c274403d80ce 0x1db417384ff1156) (w 0x16ac50d82fb0eca 0x441e84b70a06 0x62c0a5800a80db 0x57442287ff02ca)) (q (w 0x24c014897a80fb 0x12dc03e88450ffe 0x213403687af0bb2 0x444033802d007a) (w 0x16940904029805a 0x203a01ec0a3013e 0x1c7465b81350102 0xbb401e846509d2))) (q (q (w 0x12dc42287af014a 0xa413b80a3000e 0xb408b802d0866 0xb421982771036) (w 0x1ffc04b8012807b 0x206c014803d0146 0x4e016843304ee 0xf62f780650f5d)) (q (w 0x45c00985d90052 0xb1c0244065805a 0x287461d8099016e 0x1ffc28185e7101e) (w 0x12dc219883d108a 0x16fc0148007005a 0x4e00080650026 0x258a014c48f1035)))) (q (q (q (w 0x46c4b884e90b22 0x25442bd857905ae 0xee17681a90076 0x126016809b109d) (w 0x19e402486c71039 0xb640aa4049805a 0xe743b188890a32 0x1de42df876d1156)) (q (w 0xb425b85af0eca 0x200404b804c80cb 0xb403287b10246 0x1452026c0490832) (w 0x10dc02a8593156e 0x13b41de81750c4e 0x1ec34581150216 0x21b438388ab119a))) (q (q (w 0x11a416685db0cc2 0x1e243c187850f0e 0x21d420c886514ca 0xbcc2df82d9096e) (w 0x20c08b8801012e 0xd9441f82db0f96 0x16141a340558002 0x5bc01a801e80cf)) (q (w 0x18402c80b9059a 0xb6403380551022 0xb42df84b700ca 0x7e0248013009a) (w 0x19440e84730a8d 0x7e024801f0b7e 0x1e201ac0010231 0x1eba024c42b0b4a))))) (q (q (q (q (w 0xcbc095404d81f2 0x9b4422803b0ffe 0x142425b81570092 0x1f243d78001000e) (w 0x1ffa01ac04d006a 0x1c27b81230276 0xb442780350002 0xb4088801f0026)) (q (w 0x176401e801e806b 0xeec00a403b806a 0x20c45f835d072a 0x5608b8a550ffa) (w 0x17bc00a861b0211 0x5601685d9000e 0x45c3f980590ff9 0x1ef402c87c6807b))) (q (q (w 0x20c077404985b6 0xf40a68049009b 0x4c016803b002a 0x4e01a801f000e) (w 0xb400980290151 0x51c13d40139066 0x1eba00ac40b01f2 0x83200fc8270286)) (q (w 0x1de40228a1b02de 0x11142d6876510da 0xf62014c5bf05da 0xb608087a702ba) (w 0xb6c3e380150f81 0x4c0168029069e 0x4c055801f109e 0x11c01480aa802b)))) (q (q (q (w 0x1d8c362888905b2 0x213c00a85ad0ede 0x213a00ac013003e 0x40452a401f803e) (w 0x14c1a740298fee 0x1e9a016c0130202 0x7c014802d00a6 0x10200ac013002a)) (q (w 0x4dc278844106a6 0x2c5e9806b0c42 0x2a1411b818302be 0x1dbc36282ed0b52) (w 0x5742d687631112 0x12c08f401f8026 0x2a5416b82cb0d16 0x1f240318a85101e))) (q (q (w 0x1b14176881b003e 0x1d94452876f0d66 0x1c42d687631112 0x213c3d780150026) (w 0x2b2c2c68a80803f 0x1a2a006c00d154e 0xb5c1658239023e 0x1f2440d800d14a6)) (q (w 0x4c012884500b6 0x21b43b786c505da 0x16b43b188890eca 0x5400f87af0156) (w 0x1ffa006c827109e 0x563d7815d00ba 0x1ebc2f7807f0ffd 0x36413800d002a)))))) (q (q (q (w 0x130c00d80451199 0x2dd450d8a9f0796 0x222443682f314a6 0x1de416c82cd0ec6) (w 0x2ac2df85ad0eca 0x213a006c00d002b 0xe200dc01302fe 0x8ea00fc01300e2)) (q (w 0x7c05981810192 0x7e00d801302ba 0x55c27b84890279 0x4c42680070166) (w 0x1ebc000801f0036 0x214044400d801a 0x3a40dc86a68037 0x35400584130fbe))) (q (w 0x25c0b4818901b6 0x43c006401f8002 0x9400f87fe804b 0x6c014c84f104e) (w 0x16bc3b188890156 0x3400983650086 0x2d802a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(1,17114497145),(2,17114521721),(3,2040039),(4,12752183449),(6,8523530264),(7,64987621819907382784852009),(8,959367887646138408),(9,1835135),(10,8523849849),(11,702630819491946582),(12,628938526509003530145415454760),(13,945824577873370271184008323097),(14,17114792148),(15,139102650818600),(16,1013427026496004221),(17,139104932864040),(18,8523530295),(19,366468639635476327662728175657),(20,69827310567464),(21,14295687208),(22,110509442408534),(23,900789202827526216),(24,702630819223224348),(25,136353669955668),(27,1121521664963846185),(31,1008924528326418472),(33,123700830175304),(38,117110337888413),(39,123707407442073),(40,8120885333),(41,14295687321),(43,14295687192),(47,1026904284434448425),(52,16644014167),(55,110510113611816),(57,12349489316),(58,101167016419481),(59,8191322753160126341161),(60,12349489300),(69,819724409534857270),(70,101165002956840),(74,117110337486888),(75,1499315),(78,136901479866408),(81,16711622696),(83,12349530276),(85,100),(86,16711606436),(87,16711663799),(89,16712007833),(93,16711606405),(95,16845832340),(101,1026874047126118425),(102,77078208447365200573833257),(103,1008875593884500054),(104,117110337847453),(110,120960709206173),(112,17181909145),(113,118211795820677),(120,10537345173),(124,14295441557),(127,140204713124023),(129,1026889992394014806),(132,17181909175),(137,8456708182),(144,117110337847449),(150,140204444491959),(151,14295408774),(156,55615199933282455378272285),(158,110513267933337),(164,12416639129),(166,16711622839),(167,631424683969849693662709219448),(169,140204444491929),(171,16711622809),(172,10537312390),(174,12416393256),(176,5192928284126414216180811918114972),(180,12416639016),(189,11611185192),(192,1049439878515859496),(194,1013420427614298152),(195,1148554806459408424),(196,12282028072),(206,1026915284114505769),(211,59490092474600741054877206475448893484),(216,77380661434349924204077238),(219,100616522227752),(220,127005875298344),(266,13209264929289064030255),(285,1278077),(296,1753240),(315,14362312789),(343,193522435891291),(380,1720444885033271351),(382,140200551833772),(468,968389382095650948),(481,12214525977),(492,1013427026496037017),(540,1126024165952250003),(541,21475344429),(550,1753143),(623,1148536116775346377),(635,1049465172316979241),(671,106390084357097981033021516),(739,544975689837912084),(828,8322211925),(857,3547447),(858,1245271),(866,3547457),(895,3579091739247865643028),(948,1139534415213011092),(968,136904298659964),(1078,3416421),(1092,3383679),(1109,3514721),(1137,121510330744989),(1154,3383655),(1183,279249567927812104),(1247,17047216301),(1304,1491031),(1313,9664077865),(1346,21475287088),(1375,1878069770868924493),(1429,13134644785966536564809),(1439,140204444491960),(1452,101165338624009),(1496,140204444549345),(1504,16846143703),(1528,140204713124024)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753178 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x3043b4801b1035 0x4c42780290b8e 0x2224006880f104e 0x2ac01685ad0ec6) (w 0x640054015802a 0x27401287fe8033 0x213c11d8015109a 0x4c00a884d0046)) (q (w 0x6744df80ae8037 0x43c3ff80bb015a 0x54426800d0bde 0x9a006c0010036) (w 0x1d8c44482f9098a 0x3200ac00d0b5a 0x574010401b8246 0x206c07c8069002a))) (q (q (w 0x34009884d00a2 0x5402987fe802b 0x3442680511036 0x1e4200ac00d0d6a) (w 0x4c00a81570042 0x185c08483c28043 0x1ebc0098015001a 0x3443e440138042)) (q (w 0x25c009884f05b6 0x5400d87ff029a 0xb6c03a87c88027 0x34009881b0cf2) (w 0x6c3ff814d012e 0x4440064013802a 0x1ec2006c0130f5e 0x40a009c0a302ba)))) (q (q (q (w 0x20fc00680010246 0x5600087fb0002 0x6e3d380050f69 0x4e006815d0026) (w 0x1a400681131099 0x20b401f87b48043 0x3e409a4023801a 0x1bc01180050f4e)) (q (w 0x6a002c013012a 0x138c002401b801a 0x11cc55f853e800b 0x1d9401080050066) (w 0x542d6876d1156 0x8540d34005801a 0x2a1415782cd0876 0x140178b2b05d6))) (q (q (w 0x1acc36280210a06 0x24143b2886d0ede 0x16b43b688ab0ec6 0x1600680150116) (w 0x3400d8185002d 0x341ec80168047 0x4e40278030802f 0x8c01780170066)) (q (w 0x8400d8005019e 0x21340068013002a 0x16006808b021e 0x2132009c8e301b9) (w 0x163ff8123000a 0x10e200ac0970241 0x2e097800b017e 0x214200bc02b0009))))) (q (q (q (q (w 0x5a400c401b801a 0x564046818902b2 0x7c42b82db0062 0xc028882d0312) (w 0x140b480170066 0x5ec0534005801a 0x2c0db828f05fa 0x2e0b480970022)) (q (w 0x44a002c0051099 0x4a008ca31001a 0x44426401389be 0x212c00580028023) (w 0xe000800d0a12 0x6c17e817b00e5 0x1400181b9051e 0x21340088169012e))) (q (q (w 0x213c078823a8007 0xc051801b17e2 0x1600180a3026a 0x28c00281810b75) (w 0x1ffc08787af0006 0xc0c380ac800b 0xea2001c01b000a 0x102c00980e3001e)) (q (w 0x28c441340058006 0x206c40787af000a 0x5440d40058036 0x163d780050292) (w 0xf0c00180010195 0x32a005c833000a 0xc002800f8222 0x44400240118002)))) (q (q (q (w 0x460068011019e 0x4e42680ff109d 0x21340a6804d0475 0x6c00580110026) (w 0x1408880428017 0x2132002c81b0016 0x43d78113006e 0xd94091800d0006)) (q (w 0x32a008c0050017 0xc4198011022e 0x15c3ff40118002 0x20cc40d8011001e) (w 0x2a007c0010006 0x16d2005c7ff021e 0x4003861509ee 0x14c35a40118006))) (q (q (w 0x4442681130016 0x141b288511036 0x1064002c00d001e 0x3600d801d0017) (w 0x5ac5218b59127d 0x55c175823b01e2 0x211400181a9001a 0x4f43ff800d000e)) (q (w 0x2cc5f884f7109e 0x6c006800702ae 0x17a007c0010006 0x400180118866) (w 0x1da007c00f1066 0x38406680090c02 0x400180110006 0x6c006800f1066)))))) (q (q (w 0x53c5e081608013 0x16a400381b109ee 0x534269861502a6 0x6c0048bb1167e) (w 0x40058003001a 0x1ffa001c44d0003 0x1bfc0608079012e 0x209c20081570972)) (q (w 0x34000827708e6 0x160018833000a 0x6002800104a1 0x3400d812d0ffd) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h108 h120 h122 h123
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u75 := (R u11 Z512 11)
  have u21 := Z1042
  have u85 := Z1043
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u53 := (R (R Z4154 u56 56) u120 120)
  have u117 := (R (R Z4155 u56 56) u120 120)
  have good : Claims4 f s2753178 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4062,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1083 21),(R u57 Z2067 57),Z3247⟩,⟨Z187,(R (R Z1340 u94 94) u122 122),Z2348,Z3510⟩,⟨Z505,(R (R Z1600 u79 79) u96 96),Z2488,Z3715⟩,⟨Z903,Z1867,Z2849,Z3881⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4123,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1143 21),(R (R Z2141 u44 44) u58 58),Z3317⟩,⟨(R Z377 u16 16),Z1429,Z2373,Z3564⟩,⟨(R u15 (R u11 Z530 11) 15),Z1751,(R Z2588 u122 122),Z3760⟩,⟨Z941,(R u37 Z1911 37),(R u121 Z2942 121),Z3924⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4146,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1194,(R (R (R Z2221 u75 75) u108 108) u123 123),Z3351⟩,⟨Z459,(R u85 Z1488 85),(R u15 Z2395 15),Z3616⟩,⟨Z650,Z1782,(R Z2641 u123 123),Z3792⟩,⟨(R Z985 u81 81),(R u37 Z1961 37),(R u57 Z3111 57),Z3951⟩⟩,⟨⟨Z161,(R u121 Z1274 121),(R u101 Z2322 101),Z3439⟩,⟨Z484,Z1553,(R Z2433 u79 79),Z3656⟩,⟨(R Z722 u94 94),(R Z1814 u97 97),(R Z2699 u120 120),Z3854⟩,⟨Z1036,Z2016,Z3187,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1108 85),(R u57 Z2083 57),(R Z3258 u123 123)⟩,⟨Z284,(R (R Z1363 u28 28) u59 59),Z2358,Z3519⟩,⟨(R u11 Z515 11),Z1712,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3721⟩,⟨Z920,(R u37 Z1873 37),(R (R Z2855 u117 117) u120 120),Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4130,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1156 85),(R (R Z2164 u108 108) u122 122),Z3322⟩,⟨Z403,Z1436,Z2379,Z3572⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),Z1755,(R Z2593 u122 122),Z3765⟩,⟨Z945,(R u101 Z1934 101),Z3052,Z3931⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4152,(R Z139 u75 75),(R Z139 u75 75)⟩,Z1220,(R u37 Z2281 37),Z3388⟩,⟨Z469,(R u32 (R u30 Z1501 30) 32),(R u15 Z2401 15),Z3632⟩,⟨Z671,(R Z1791 u33 33),Z2675,Z3814⟩,⟨Z992,(R u37 Z1971 37),(R u57 Z3124 57),(R (R Z3957 u56 56) u120 120)⟩⟩,⟨⟨Z172,Z1288,Z2332,Z3467⟩,⟨Z491,(R u32 Z1558 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3663⟩,⟨(R (R u15 Z748 15) u16 16),Z1822,(R (R Z2777 u53 53) u56 56),Z3861⟩,⟨(R u21 Z1044 21),Z2029,(R (R Z3207 u94 94) u122 122),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4111,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R u121 Z2102 121),Z3291⟩,⟨Z293,(R (R Z1390 u75 75) u123 123),Z2365,Z3525⟩,⟨(R u15 (R u11 Z519 11) 15),Z1727,(R (R Z2563 u52 52) u58 58),Z3742⟩,⟨Z924,(R u101 Z1891 101),(R u57 Z2925 57),Z3906⟩⟩,⟨⟨⟨Z88,Z4134,Z88,Z88⟩,(R u85 Z1168 85),(R (R Z2169 u108 108) u122 122),Z3328⟩,⟨(R u11 (R u1 Z417 1) 11),(R Z1445 u96 96),Z2385,Z3578⟩,⟨(R (R Z613 u75 75) u108 108),(R Z1761 u97 97),Z2613,Z3776⟩,⟨(R Z959 u17 17),(R u101 Z1938 101),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3937⟩⟩,⟨⟨⟨Z151,(R (R Z4164 u56 56) u120 120),Z151,Z151⟩,(R u57 Z1242 57),Z2299,Z3415⟩,⟨Z473,(R u32 (R u30 Z1511 30) 32),Z2413,Z3641⟩,⟨Z689,Z1799,Z2682,Z3821⟩,⟨(R (R Z1011 u28 28) u52 52),(R u101 Z1986 101),(R u121 Z3138 121),Z4017⟩⟩,⟨⟨Z178,(R u30 Z1305 30),Z2340,Z3496⟩,⟨Z497,(R u32 Z1562 32),Z2465,Z3670⟩,⟨Z821,(R (R Z1843 u44 44) u52 52),Z2799,Z3866⟩,⟨(R u85 Z1062 85),Z2044,(R (R Z3232 u59 59) u64 64),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4115,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1133 21),Z2117,(R (R Z3312 u96 96) u120 120)⟩,⟨Z332,Z1422,Z2369,Z3546⟩,⟨(R u15 (R u11 Z524 11) 15),(R Z1734 u33 33),Z2579,Z3749⟩,⟨Z929,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3916⟩⟩,⟨⟨⟨(R u11 (R u1 Z103 1) 11),Z4140,(R u11 (R u1 Z103 1) 11),(R u11 (R u1 Z103 1) 11)⟩,(R u32 Z1187 32),Z2207,Z3337⟩,⟨(R u65 Z441 65),(R u30 (R u21 Z1452 21) 30),(R u15 Z2389 15),Z3603⟩,⟨(R Z617 u108 108),Z1771,(R (R Z2619 u52 52) u59 59),Z3784⟩,⟨Z971,Z1957,(R (R (R Z3101 u108 108) u122 122) u123 123),Z3944⟩⟩,⟨⟨Z157,(R Z1256 u17 17),(R u101 Z2313 101),Z3433⟩,⟨Z477,(R u32 (R u30 Z1515 30) 32),Z2425,Z3651⟩,⟨Z712,Z1809,Z2689,Z3830⟩,⟨Z1017,(R u101 Z1996 101),Z3158,Z4031⟩⟩,⟨⟨Z183,(R (R Z1336 u94 94) u122 122),Z2344,Z3505⟩,⟨Z501,(R u15 Z1572 15),(R Z2483 u108 108),Z3707⟩,⟨Z896,Z1848,Z2823,Z3874⟩,⟨(R u21 Z1077 21),Z2052,(R Z3237 u59 59),Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z4063,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R u30 (R u21 Z1085 21) 30),(R u57 Z2070 57),Z3251⟩,⟨Z190,Z1341,Z2353,Z3512⟩,⟨Z506,(R (R Z1603 u79 79) u96 96),(R u57 Z2490 57),Z3716⟩,⟨(R Z904 u17 17),(R Z1868 u108 108),Z2850,Z3882⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4124,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1144 21),(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨Z400,Z1430,Z2374,Z3568⟩,⟨(R u15 (R u11 Z531 11) 15),Z1752,(R Z2589 u122 122),Z3762⟩,⟨Z942,(R u37 Z1913 37),(R u121 Z2943 121),Z3928⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4147,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u32 Z1196 32),(R (R Z2222 u75 75) u123 123),Z3352⟩,⟨Z462,(R u85 Z1490 85),(R u15 Z2398 15),Z3618⟩,⟨(R (R Z666 u69 69) u79 79),Z1785,(R Z2642 u123 123),Z3810⟩,⟨(R Z988 u81 81),(R u37 Z1962 37),(R u57 Z3112 57),Z3952⟩⟩,⟨⟨Z162,(R u121 Z1277 121),Z2325,Z3446⟩,⟨Z486,(R u32 Z1554 32),Z2435,Z3658⟩,⟨(R Z723 u94 94),(R Z1817 u97 97),Z2753,Z3858⟩,⟨Z1039,Z2020,Z3198,Z4039⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z4105,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R Z3259 u123 123)⟩,⟨Z287,Z1369,Z2359,Z3521⟩,⟨(R u11 Z516 11),Z1723,Z2541,Z3722⟩,⟨Z921,(R u37 Z1879 37),(R (R Z2856 u117 117) u120 120),Z3895⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4131,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1157 85),(R (R Z2166 u108 108) u122 122),Z3323⟩,⟨Z404,Z1440,Z2380,Z3574⟩,⟨Z603,Z1757,Z2594,Z3773⟩,⟨Z946,(R u101 Z1935 101),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3932⟩⟩,⟨⟨⟨Z141,Z4153,Z141,Z141⟩,(R (R Z1230 u96 96) u120 120),(R u37 Z2284 37),Z3390⟩,⟨Z470,(R u32 (R u30 Z1503 30) 32),(R u15 Z2402 15),Z3633⟩,⟨(R u30 Z677 30),Z1796,Z2676,Z3816⟩,⟨Z995,(R u37 Z1972 37),(R Z3129 u53 53),Z3958⟩⟩,⟨⟨Z175,(R u30 Z1293 30),Z2333,Z3488⟩,⟨Z492,(R u32 (R u15 Z1559 15) 32),(R (R Z2459 u16 16) u64 64),Z3665⟩,⟨Z814,Z1825,Z2796,Z3862⟩,⟨(R u21 Z1050 21),(R Z2034 u56 56),(R (R Z3209 u94 94) u122 122),(R (R Z4046 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4112,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1130 21),(R u121 Z2106 121),Z3293⟩,⟨(R Z298 u69 69),(R (R Z1391 u75 75) u123 123),Z2366,Z3540⟩,⟨(R u11 Z520 11),Z1728,(R (R Z2565 u52 52) u58 58),Z3743⟩,⟨Z926,(R u101 Z1895 101),(R u57 Z2926 57),Z3909⟩⟩,⟨⟨⟨(R u11 (R u1 Z90 1) 11),(R (R Z4137 u56 56) u120 120),(R u11 (R u1 Z90 1) 11),(R u11 (R u1 Z90 1) 11)⟩,(R u85 Z1170 85),Z2170,Z3329⟩,⟨(R u11 (R u1 Z420 1) 11),(R Z1446 u96 96),(R u15 Z2386 15),Z3579⟩,⟨(R (R Z614 u75 75) u108 108),(R Z1763 u97 97),(R (R Z2615 u52 52) u59 59),Z3780⟩,⟨(R Z962 u17 17),(R u101 Z1939 101),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3938⟩⟩,⟨⟨⟨Z152,Z4165,Z152,Z152⟩,(R u57 Z1245 57),(R u101 Z2304 101),Z3417⟩,⟨Z474,(R u32 (R u30 Z1512 30) 32),Z2414,Z3644⟩,⟨(R u30 Z690 30),Z1800,Z2683,Z3823⟩,⟨(R (R Z1013 u28 28) u52 52),(R u101 Z1987 101),(R u121 Z3143 121),Z4018⟩⟩,⟨⟨Z180,(R (R Z1312 u28 28) u58 58),Z2341,Z3498⟩,⟨Z498,(R u32 (R u15 Z1563 15) 32),Z2470,Z3689⟩,⟨(R (R Z827 u79 79) u96 96),(R (R Z1844 u44 44) u52 52),(R (R Z2802 u117 117) u120 120),Z3868⟩,⟨(R u85 Z1066 85),Z2046,(R (R Z3233 u59 59) u64 64),Z4053⟩⟩⟩,⟨⟨⟨⟨Z61,(R (R Z4120 u56 56) u120 120),Z61,Z61⟩,(R u21 Z1140 21),Z2135,(R (R Z3314 u96 96) u120 120)⟩,⟨Z333,Z1423,Z2370,Z3547⟩,⟨(R u15 (R u11 Z525 11) 15),(R Z1735 u33 33),Z2580,Z3756⟩,⟨(R Z930 u81 81),(R u37 Z1907 37),(R u121 Z2939 121),Z3918⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4141,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1188,(R (R Z2217 u108 108) u123 123),Z3338⟩,⟨(R u65 Z449 65),(R u30 (R u21 Z1455 21) 30),Z2390,Z3613⟩,⟨(R u15 Z621 15),Z1773,Z2630,Z3786⟩,⟨Z980,Z1958,(R (R (R Z3102 u108 108) u122 122) u123 123),Z3945⟩⟩,⟨⟨Z158,(R u121 Z1265 121),(R u101 Z2316 101),Z3434⟩,⟨Z478,(R u32 (R u30 Z1516 30) 32),(R Z2430 u79 79),Z3652⟩,⟨(R Z718 u94 94),Z1810,Z2693,Z3833⟩,⟨Z1019,(R u101 Z1998 101),(R u30 Z3178 30),Z4032⟩⟩,⟨⟨Z184,(R (R Z1337 u94 94) u122 122),Z2345,Z3506⟩,⟨Z502,(R u15 Z1573 15),(R Z2484 u108 108),Z3708⟩,⟨Z897,Z1854,Z2824,Z3875⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2055,Z3239,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4064,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1103 85),(R u57 Z2074 57),Z3252⟩,⟨Z191,(R u11 Z1355 11),Z2354,Z3515⟩,⟨Z507,(R u32 (R u30 Z1608 30) 32),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3718⟩,⟨(R Z906 u17 17),(R Z1869 u108 108),Z2851,Z3883⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4125,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1145 21),Z2150,Z3319⟩,⟨Z401,Z1434,Z2375,Z3569⟩,⟨(R u11 Z532 11),Z1753,(R Z2591 u122 122),Z3763⟩,⟨Z943,(R u101 Z1932 101),(R u121 Z2944 121),Z3929⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4150 u56 56) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u32 Z1199 32),Z2276,Z3359⟩,⟨Z463,(R u85 Z1493 85),Z2399,Z3619⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1787 u33 33),(R Z2644 u123 123),Z3811⟩,⟨Z989,(R u37 Z1969 37),(R u57 Z3117 57),Z3953⟩⟩,⟨⟨Z163,(R u121 Z1280 121),Z2329,Z3449⟩,⟨Z488,(R u32 (R u15 Z1556 15) 32),(R (R Z2456 u44 44) u64 64),Z3660⟩,⟨(R u15 (R u11 Z736 11) 15),Z1818,Z2770,Z3859⟩,⟨Z1040,Z2022,(R Z3205 u122 122),Z4041⟩⟩⟩,⟨⟨⟨⟨Z35,Z4106,Z35,Z35⟩,(R u85 Z1112 85),(R u121 Z2096 121),(R Z3260 u123 123)⟩,⟨Z288,Z1372,Z2361,Z3522⟩,⟨(R u15 (R u11 Z517 11) 15),Z1724,Z2551,Z3724⟩,⟨Z922,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z2923 57),Z3896⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4132,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1166 85),(R (R Z2167 u108 108) u122 122),Z3325⟩,⟨Z405,(R Z1441 u96 96),Z2382,Z3575⟩,⟨Z605,Z1758,Z2607,Z3774⟩,⟨Z954,(R u101 Z1936 101),(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3933⟩⟩,⟨⟨⟨Z149,(R (R Z4162 u56 56) u120 120),Z149,Z149⟩,Z1235,(R u37 Z2285 37),Z3399⟩,⟨Z471,(R u32 (R u30 Z1504 30) 32),Z2409,Z3635⟩,⟨Z678,Z1797,Z2677,Z3817⟩,⟨Z1001,(R u37 Z1973 37),(R u121 Z3132 121),Z3959⟩⟩,⟨⟨Z176,(R u30 Z1294 30),Z2335,Z3491⟩,⟨Z495,(R u32 Z1560 32),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3666⟩,⟨Z816,(R (R Z1839 u44 44) u52 52),Z2797,Z3863⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2035 u56 56),(R (R Z3210 u94 94) u122 122),Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1131 21),(R u121 Z2109 121),Z3296⟩,⟨(R u15 Z308 15),(R (R Z1392 u75 75) u123 123),Z2367,Z3543⟩,⟨(R u11 Z521 11),Z1729,(R Z2566 u58 58),Z3746⟩,⟨Z927,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u57 Z2927 57),Z3910⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4138,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1171 85),(R u11 Z2188 11),Z3331⟩,⟨(R u65 Z437 65),Z1447,Z2387,Z3599⟩,⟨(R (R Z615 u75 75) u108 108),Z1765,(R (R Z2616 u52 52) u59 59),Z3782⟩,⟨Z967,(R u101 Z1940 101),(R (R (R Z3099 u108 108) u122 122) u123 123),Z3939⟩⟩,⟨⟨⟨Z155,Z4166,Z155,Z155⟩,(R u57 Z1248 57),(R u101 Z2310 101),Z3418⟩,⟨Z475,(R u32 (R u30 Z1513 30) 32),Z2416,Z3645⟩,⟨(R u30 Z691 30),Z1801,Z2687,Z3824⟩,⟨(R (R Z1014 u28 28) u52 52),(R u101 Z1988 101),(R u121 Z3144 121),Z4025⟩⟩,⟨⟨Z181,Z1316,Z2342,Z3500⟩,⟨Z499,Z1566,Z2471,Z3690⟩,⟨Z883,Z1845,(R (R Z2803 u117 117) u120 120),Z3871⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2048,(R (R Z3234 u59 59) u64 64),Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4121,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1141 21),(R (R Z2138 u44 44) u58 58),(R (R Z3315 u96 96) u120 120)⟩,⟨(R (R Z352 u69 69) u79 79),Z1424,Z2371,Z3560⟩,⟨(R u11 Z528 11),Z1749,Z2583,Z3758⟩,⟨(R Z932 u81 81),(R u37 Z1908 37),(R u121 Z2940 121),Z3922⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4144 u56 56) u120 120),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u32 Z1190 32),(R (R (R Z2219 u75 75) u108 108) u123 123),Z3339⟩,⟨(R u65 Z450 65),(R u30 (R u21 Z1456 21) 30),(R u15 Z2391 15),Z3614⟩,⟨(R u15 Z622 15),Z1774,Z2636,Z3787⟩,⟨Z982,(R u37 Z1959 37),Z3105,Z3949⟩⟩,⟨⟨Z159,(R u121 Z1268 121),(R u101 Z2317 101),Z3436⟩,⟨Z479,(R u30 Z1519 30),(R Z2431 u79 79),Z3653⟩,⟨(R Z720 u94 94),Z1811,(R Z2694 u120 120),Z3835⟩,⟨Z1025,(R u101 Z2000 101),(R (R Z3179 u58 58) u64 64),Z4033⟩⟩,⟨⟨Z185,(R Z1338 u122 122),Z2346,Z3508⟩,⟨Z503,Z1592,(R Z2486 u108 108),Z3712⟩,⟨Z898,(R Z1865 u108 108),(R (R Z2829 u53 53) u56 56),Z3879⟩,⟨(R u21 Z1080 21),(R Z2061 u120 120),Z3240,Z4058⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4103,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1106 85),(R u57 Z2076 57),Z3257⟩,⟨(R Z271 u5 5),(R u11 Z1358 11),Z2356,Z3517⟩,⟨(R u15 (R u11 Z513 11) 15),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R u121 Z2516 121),Z3719⟩,⟨(R Z908 u17 17),(R Z1870 u108 108),(R (R Z2853 u117 117) u120 120),Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4129 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1154,Z2152,Z3321⟩,⟨Z402,Z1435,Z2377,Z3570⟩,⟨Z565,Z1754,(R Z2592 u122 122),Z3764⟩,⟨Z944,(R u101 Z1933 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3930⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4151,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1205 u56 56),(R u37 Z2278 37),Z3378⟩,⟨Z466,(R Z1496 u94 94),(R u15 Z2400 15),Z3620⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1788 u33 33),(R Z2646 u123 123),Z3813⟩,⟨Z990,(R u37 Z1970 37),(R u57 Z3118 57),Z3954⟩⟩,⟨⟨Z164,(R Z1282 u81 81),Z2330,Z3460⟩,⟨Z489,(R u32 Z1557 32),(R (R Z2457 u16 16) u44 44),Z3661⟩,⟨(R u15 (R u11 Z743 11) 15),Z1819,(R (R Z2776 u53 53) u56 56),Z3860⟩,⟨Z1041,Z2026,(R (R Z3206 u94 94) u122 122),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4110 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1128 u94 94),(R u121 Z2100 121),(R Z3263 u123 123)⟩,⟨Z291,(R Z1389 u123 123),Z2362,Z3524⟩,⟨(R u15 (R u11 Z518 11) 15),Z1726,(R (R Z2562 u52 52) u58 58),Z3733⟩,⟨Z923,(R u101 Z1889 101),(R u57 Z2924 57),Z3901⟩⟩,⟨⟨⟨Z87,Z4133,Z87,Z87⟩,(R u85 Z1167 85),(R Z2168 u122 122),Z3327⟩,⟨(R u11 (R u1 Z408 1) 11),(R Z1442 u96 96),Z2383,Z3577⟩,⟨(R Z612 u75 75),(R Z1760 u97 97),Z2610,Z3775⟩,⟨(R Z957 u17 17),(R u101 Z1937 101),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R (R Z3936 u56 56) u120 120)⟩⟩,⟨⟨⟨Z150,(R (R Z4163 u56 56) u120 120),Z150,Z150⟩,(R u57 Z1239 57),(R u37 Z2287 37),Z3412⟩,⟨Z472,(R u30 Z1507 30),Z2411,Z3639⟩,⟨(R u30 Z681 30),Z1798,Z2681,Z3820⟩,⟨(R Z1010 u28 28),(R u101 Z1985 101),(R u121 Z3137 121),Z3960⟩⟩,⟨⟨Z177,Z1296,Z2336,Z3495⟩,⟨Z496,(R u32 (R u15 Z1561 15) 32),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3668⟩,⟨Z818,(R (R Z1842 u44 44) u52 52),Z2798,Z3864⟩,⟨(R u85 Z1060 85),Z2042,Z3211,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4114,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1132 21),(R Z2112 u97 97),Z3302⟩,⟨(R Z323 u5 5),(R (R Z1393 u75 75) u123 123),Z2368,Z3545⟩,⟨(R u11 Z522 11),Z1732,(R (R Z2567 u52 52) u58 58),Z3747⟩,⟨Z928,Z1905,(R u57 Z2928 57),(R (R Z3914 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u11 (R u1 Z102 1) 11),Z4139,(R u11 (R u1 Z102 1) 11),(R u11 (R u1 Z102 1) 11)⟩,Z1182,(R (R Z2191 u44 44) u59 59),Z3333⟩,⟨(R u65 Z440 65),(R u30 (R u21 Z1449 21) 30),Z2388,Z3602⟩,⟨(R (R Z616 u75 75) u108 108),Z1770,(R (R Z2618 u52 52) u59 59),Z3783⟩,⟨Z970,(R u101 Z1941 101),(R (R Z3100 u122 122) u123 123),Z3943⟩⟩,⟨⟨⟨Z156,Z4167,Z156,Z156⟩,(R u57 Z1251 57),(R u101 Z2311 101),Z3432⟩,⟨Z476,(R u32 (R u30 Z1514 30) 32),Z2420,Z3649⟩,⟨Z710,Z1808,Z2688,Z3825⟩,⟨(R (R Z1015 u28 28) u52 52),(R u101 Z1995 101),(R Z3155 u117 117),(R (R Z4030 u56 56) u120 120)⟩⟩,⟨⟨Z182,Z1328,Z2343,Z3501⟩,⟨Z500,Z1571,(R Z2482 u108 108),Z3694⟩,⟨Z894,Z1847,Z2806,Z3872⟩,⟨Z1076,Z2050,(R (R Z3236 u59 59) u64 64),Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4122,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1142 21),(R (R Z2140 u44 44) u58 58),(R (R Z3316 u96 96) u120 120)⟩,⟨Z353,Z1428,Z2372,Z3563⟩,⟨(R u15 (R u11 Z529 11) 15),Z1750,Z2586,Z3759⟩,⟨Z936,(R u37 Z1910 37),(R u121 Z2941 121),Z3923⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4145,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u32 Z1193 32),(R (R (R Z2220 u75 75) u108 108) u123 123),Z3341⟩,⟨(R Z455 u75 75),(R u85 Z1487 85),(R u15 Z2392 15),Z3615⟩,⟨(R Z643 u5 5),Z1775,Z2639,Z3789⟩,⟨(R Z983 u81 81),(R u37 Z1960 37),(R u57 Z3106 57),Z3950⟩⟩,⟨⟨Z160,(R u121 Z1271 121),(R u101 Z2320 101),Z3437⟩,⟨Z480,(R u30 Z1525 30),(R Z2432 u79 79),Z3654⟩,⟨(R Z721 u94 94),(R Z1813 u97 97),(R Z2696 u120 120),Z3841⟩,⟨Z1031,Z2011,Z3186,Z4034⟩⟩,⟨⟨Z186,(R (R Z1339 u94 94) u122 122),Z2347,Z3509⟩,⟨Z504,Z1597,(R Z2487 u108 108),Z3713⟩,⟨Z899,(R Z1866 u108 108),(R (R Z2830 u53 53) u56 56),Z3880⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2064,Z3245,(R (R Z4061 u56 56) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
