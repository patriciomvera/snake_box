import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1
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
private def s2720568 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044931) (lf 57349) (lf 57349)) (lf 11342766245) (lf 7315497029) (lf 679987)) (node (lf 10268844169) (lf 106114751783057) (lf 51132995510293) (lf 3187075)) (node (lf 30238247673875) (lf 12819325083) (lf 69825498701911) (lf 3162451)) (node (lf 4228128791) (lf 1153027620231151776) (lf 1974503) (lf 16107462768))) (node (node (node (lf 1089541) (lf 15772336214) (lf 1089541) (lf 1089541)) (lf 1925295) (lf 14027448519) (lf 9224480056518695862450)) (node (lf 44531361898505) (lf 3959857203) (lf 51682885648454) (lf 3293461)) (node (lf 100615582834835) (lf 12953559213) (lf 140202833862871) (lf 3187075)) (node (lf 53330676293649) (lf 55531042021381) (lf 2056427) (lf 100067638165556))) (node (node (node (lf 7231862348606289805445) (lf 131956831289446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 8707709976289488437388) (lf 62128917192721) (lf 17114816731)) (node (lf 10403111059) (lf 32988906012692) (lf 6376087635) (lf 3244331)) (node (lf 17593863946260) (lf 69823216672815) (lf 1153045214564941984) (lf 139647641436176)) (node (lf 1466531) (lf 56630687883271) (lf 69826572574823) (lf 117659958689846))) (node (node (lf 13356032135) (lf 11745419407) (lf 1728595) (lf 69826371108926)) (node (lf 117108257235091) (lf 34088551759894) (lf 6510321741) (lf 3293509)) (node (lf 119859250946194) (lf 35738356162593) (lf 486444291670442020) (lf 1376291)) (node (lf 125906229436549) (lf 12175328519692063703106) (lf 9372026984762365821102) (lf 15772155968)))) (node (node (node (node (lf 548883) (lf 117661971955796) (lf 548883) (lf 548883)) (lf 792726454291169416) (lf 14832738501) (lf 2007267)) (node (lf 9731940485) (lf 132503030833321) (lf 50583239688212) (lf 3260675)) (node (lf 5838675991) (lf 4362575931) (lf 8523620447) (lf 3318163)) (node (lf 279240770828025870) (lf 1597507) (lf 16175112361) (lf 12886278208))) (node (node (node (lf 2483200005) (lf 126458870415456) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 14966972615) (lf 17114783975)) (node (lf 7674566190327676371080) (lf 92484965266054652776169490) (lf 118211661586583) (lf 3195173)) (node (lf 118209782161559) (lf 4362592315) (lf 1008928926708973774) (lf 11275468816)) (node (lf 12953329809) (lf 15369609413) (lf 62129722662957) (lf 116560312827956))) (node (node (node (lf 4764803079) (lf 17046683755) (lf 4764803079) (lf 4764803079)) (lf 7449485359) (lf 16174948559) (lf 8255283261)) (node (lf 29138736029715) (lf 846776247694688404) (lf 14832853203) (lf 3211569)) (node (lf 88520954929301) (lf 106115691405495) (lf 1859683) (lf 100065759117336)) (node (lf 55528894275589) (lf 13893165191) (lf 69826572574767) (lf 12214689846))) (node (node (lf 13745036271621) (lf 16040452239) (lf 6107619411) (lf 9445881521099733975230)) (node (lf 10268876933) (lf 1107989974220161174) (lf 15101305051) (lf 3260743)) (node (lf 12684845197) (lf 292768064666468384) (lf 61029808365639) (lf 12886237248)) (node (lf 1368103) (lf 1925325) (lf 62129789829200) (lf 14228676692)))) (node (node (node (node (lf 1335429) (lf 14227955796) (lf 1335429) (lf 1335429)) (lf 876603) (lf 8707854109071898083468) (lf 2023635)) (node (lf 13758472325) (lf 132504104607913) (lf 1098999269653364932) (lf 3350935)) (node (lf 3691175955) (lf 4362575917) (lf 69825364418639) (lf 3342691)) (node (lf 4362346521) (lf 811075) (lf 1925227) (lf 14362673238))) (node (node (node (lf 10000343173) (lf 139653010145376) (lf 10000343173) (lf 10000343173)) (lf 4094009381) (lf 16040714383) (lf 16577781943)) (node (lf 1204243) (lf 12550856883) (lf 1108007568553951382) (lf 3326245)) (node (lf 963853893275631750) (lf 69823350956087) (lf 53332689952801) (lf 13087408144)) (node (lf 123708011454617) (lf 15369543813) (lf 7315693613) (lf 126455917625396))) (node (node (lf 9597689991) (lf 4228243471) (lf 15101206733) (lf 8188166204)) (node (lf 46730922074117) (lf 9002857884217955877012) (lf 14967070875) (lf 3309875)) (node (lf 720660063086346376) (lf 140200686117039) (lf 1876069) (lf 117657945423896)) (node (lf 95119098552453) (lf 118211393151111) (lf 110621361578709332567638062) (lf 12885450816))) (node (node (lf 10268778631) (lf 62125695688721) (lf 14698586323) (lf 141304358904033)) (node (lf 117108257235077) (lf 4228358203) (lf 15101305037) (lf 3195211)) (node (lf 846764701211852940) (lf 141300197744829) (lf 60480052543526) (lf 14362632278)) (node (lf 10847144907794593103878) (lf 1794243) (lf 17248952559) (lf 15033983072)))) (node (node (node (node (lf 1597575) (lf 123159664394326) (lf 1597575) (lf 1597575)) (lf 1532077) (lf 7449747535) (lf 2056371)) (node (lf 113811198713999) (lf 8855234388183685070992) (lf 9003002017000365523092) (lf 3326217)) (node (lf 5838659591) (lf 12953559227) (lf 105785658228184424664186958) (lf 3285391)) (node (lf 6510092321) (lf 1859779) (lf 1007723) (lf 1376363))) (node (node (node (lf 13221601413) (lf 131956697071716) (lf 13221601413) (lf 13221601413)) (lf 12685025453) (lf 53331750412305) (lf 1007707)) (node (lf 3025491222364862709779) (lf 33538661834789) (lf 1794139) (lf 3309863)) (node (lf 1253401) (lf 4228341815) (lf 53332622835744) (lf 125353990062096)) (node (lf 417827) (lf 125908377182341) (lf 130307497500845) (lf 139650057355316))) (node (node (lf 10134610055) (lf 12819243183) (lf 16175079633) (lf 69826438225983)) (node (lf 10182981044251920580612) (lf 34638307680279) (lf 6510321755) (lf 3350935)) (node (lf 87971199090824) (lf 1144019871287689390) (lf 59930162274341) (lf 10201423896)) (node (lf 125905424130181) (lf 14027382921) (lf 140203907735727) (lf 123158187999296))) (node (node (lf 92919001325701) (lf 62126769446929) (lf 14698569875) (lf 141304291786976)) (node (lf 14295670933) (lf 8254906427) (lf 53332690034775) (lf 3342667)) (node (lf 990895282853150860) (lf 106115557105825) (lf 131407143297191) (lf 15436374118)) (node (lf 127005875298439) (lf 5436448837) (lf 1007699) (lf 876611))))) (node (node (node (node (node (lf 155653) (lf 16107724912) (lf 155653) (lf 155653)) (lf 11879653543) (lf 7315628109) (lf 67076786634802)) (node (lf 11342585993) (lf 132504104607919) (lf 50583239802948) (lf 3195139)) (node (lf 47830433718291) (lf 9224227824150620029082) (lf 6510338135) (lf 3277139)) (node (lf 6375612439) (lf 9445602264933595480224) (lf 16175128745) (lf 17046986878))) (node (node (node (lf 1409359877) (lf 131955757547606) (lf 1409359877) (lf 1409359877)) (lf 1532067) (lf 14966989007) (lf 16443547861)) (node (lf 1771031555610981269512) (lf 3557187603) (lf 51682885648406) (lf 3326229)) (node (lf 118207768879251) (lf 12685058221) (lf 140202833862863) (lf 3219847)) (node (lf 10805780625) (lf 11953868503918561476612) (lf 1941613) (lf 105565196386356))) (node (node (node (lf 1105927) (lf 139653412798566) (lf 1105927) (lf 1105927)) (lf 1433647) (lf 12396644407632502292496) (lf 17114816699)) (node (lf 12013723795) (lf 29140413874196) (lf 8255168603) (lf 3309867)) (node (lf 13745371906056) (lf 8523341879) (lf 9445746397716005126304) (lf 10939990040)) (node (lf 1859747) (lf 12027664488512300269574) (lf 62129856897103) (lf 123157516910646))) (node (node (lf 7305658333200028598407) (lf 16040452263) (lf 5839167571) (lf 141304358756543)) (node (lf 12147925139) (lf 105015642742935) (lf 6241820749) (lf 3342661)) (node (lf 10805797013) (lf 35738221944865) (lf 59380406452260) (lf 1376419)) (node (lf 6641602578041397330052) (lf 1695949) (lf 1974385) (lf 131954281152576)))) (node (node (node (node (lf 9518817198302440767492) (lf 123159530176596) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 483373) (lf 13758931085) (lf 2007251)) (node (lf 11611021453) (lf 106114751766673) (lf 121510330785989) (lf 3293443)) (node (lf 30238247673863) (lf 4094124085) (lf 69825364451415) (lf 3342687)) (node (lf 423372451980951566) (lf 565315) (lf 1876137) (lf 1376323))) (node (node (node (lf 4630683653) (lf 15033262176) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 16040714439) (lf 17114783959)) (node (lf 7674638256168252850316) (lf 12282405043) (lf 135804653068439) (lf 3227941)) (node (lf 118209782145171) (lf 69823350956091) (lf 1144037465621479630) (lf 98965710602256)) (node (lf 15100813457) (lf 13758931077) (lf 7584194637) (lf 117659824472116))) (node (node (node (lf 2617434119) (lf 17047576702) (lf 2617434119) (lf 2617434119)) (lf 4228243495) (lf 14027448465) (lf 8255152189)) (node (lf 46730922074131) (lf 1098981675319574692) (lf 16846135515) (lf 3244337)) (node (lf 84122774184073) (lf 140200686117051) (lf 6913040483) (lf 105563317338136)) (node (lf 10773132750418740527108) (lf 15503909063) (lf 69826438291535) (lf 15772074038))) (node (node (lf 1188959098322862084) (lf 1450033) (lf 5839151123) (lf 9445881521099197104318)) (node (lf 12147957909) (lf 1107986125593821334) (lf 14832853205) (lf 3293511)) (node (lf 14832377997) (lf 35738289045536) (lf 56631493189671) (lf 1335363)) (node (lf 56628540203047) (lf 1695939) (lf 62129789829168) (lf 14362001475)))) (node (node (node (node (lf 1597573) (lf 15772319828) (lf 1597573) (lf 1597573)) (lf 10994736881380318609442) (lf 1695823) (lf 2023603)) (node (lf 13758734477) (lf 132503030800529) (lf 990909030104334484) (lf 3178761)) (node (lf 5838659603) (lf 4094074925) (lf 6376054863) (lf 3178861)) (node (lf 6509830169) (lf 1614019) (lf 893035) (lf 15033761888))) (node (node (node (lf 11074084997) (lf 126459138850916) (lf 11074084997) (lf 11074084997)) (lf 7315234853) (lf 8781650092566125265038) (lf 16577650871)) (node (lf 1543675923) (lf 12282388627) (lf 1108003719927611542) (lf 3211559)) (node (lf 963870386017198226) (lf 4362592303) (lf 53332622934096) (lf 116557896908816)) (node (lf 123708011454609) (lf 125908377247941) (lf 110016382146554406048989228) (lf 12080472116))) (node (node (lf 10134560903) (lf 7449600047) (lf 14027432081) (lf 8188035132)) (node (lf 46732801155093) (lf 1098981675319459988) (lf 9224371956933029675162) (lf 3178813)) (node (lf 87971199107220) (lf 140200551866551) (lf 59930162520133) (lf 123155503644696)) (node (lf 125905692598437) (lf 127008023044231) (lf 110621361574202983892762670) (lf 13087801408))) (node (node (lf 11342520455) (lf 35737416605713) (lf 14295916691) (lf 141304358904001)) (node (lf 117110136316053) (lf 4094124083) (lf 14832804045) (lf 3244363)) (node (lf 990879889287708812) (lf 106115691323553) (lf 56631426072614) (lf 15033720928)) (node (lf 100617059377319) (lf 1925339) (lf 17248952497) (lf 15301640259)))) (node (node (node (node (lf 1335443) (lf 125358687682646) (lf 1335443) (lf 1335443)) (lf 1925293) (lf 6375989319) (lf 1859795)) (node (lf 113261375783055) (lf 8855301943827497320592) (lf 1098999269653250196) (lf 3293453)) (node (lf 5838921751) (lf 12685107381) (lf 123710025195735) (lf 3309935)) (node (lf 35736342700049) (lf 1613893) (lf 1941739) (lf 1925288))) (node (node (node (lf 11074183301) (lf 139653278580836) (lf 11074183301) (lf 11074183301)) (lf 12684992677) (lf 62128917192781) (lf 1007675)) (node (lf 10134659219) (lf 29140480991253) (lf 6376104027) (lf 3326247)) (node (lf 18143619768341) (lf 69823216705591) (lf 53332488618016) (lf 126453501706256)) (node (lf 811043) (lf 8412670172895966150788) (lf 1080994218402152620) (lf 105565330604086))) (node (node (lf 11208351879) (lf 11879702671) (lf 15101206673) (lf 69827176546398)) (node (lf 10182981059645083369476) (lf 34088551858214) (lf 6241869909) (lf 3178821)) (node (lf 1269787) (lf 1144019321196298414) (lf 59380406698052) (lf 15771828248)) (node (lf 99517413499013) (lf 114362498449544) (lf 140203773452495) (lf 125357211287616))) (node (node (lf 10268778629) (lf 11216124826914795126800) (lf 1744981) (lf 141304291786944)) (node (lf 117110136283269) (lf 4501284810151336230938) (lf 69825498701915) (lf 3178833)) (node (lf 2214813719) (lf 141300197630113) (lf 9076870067985174806694) (lf 1335403)) (node (lf 6715398561535624495238) (lf 6241787981) (lf 1007667) (lf 1925187))))) (node (node (node (node (node (lf 155655) (lf 17046683715) (lf 155655) (lf 155655)) (lf 97318121808009) (lf 14027432133) (lf 2023669)) (node (lf 11342651529) (lf 106114751766697) (lf 50583239802900) (lf 3227907)) (node (lf 1677910023) (lf 1548349) (lf 69825498701903) (lf 3178845)) (node (lf 6375858209) (lf 1153027620231053472) (lf 1892521) (lf 12080971828))) (node (node (node (lf 2483101701) (lf 139652339056726) (lf 2483101701) (lf 2483101701)) (lf 1925307) (lf 16040730831) (lf 16443547829)) (node (lf 2951695242168969052168) (lf 3959873587) (lf 47834259308566) (lf 3293463)) (node (lf 100615582834823) (lf 1564735) (lf 140202699612375) (lf 83572547584016)) (node (lf 12953329817) (lf 11953940561512599404548) (lf 7584194661) (lf 12080144436))) (node (node (node (lf 1543577607) (lf 16107044971) (lf 1543577607) (lf 1543577607)) (lf 3288719399) (lf 12396716465226540220432) (lf 1144052309766652090)) (node (lf 7748434236364146507923) (lf 32988905898004) (lf 4501428942933745877018) (lf 3326251)) (node (lf 17593863946248) (lf 8523341871) (lf 1153045214564843680) (lf 11275534360)) (node (lf 1351717) (lf 12027736546106338197510) (lf 62129856897071) (lf 125356540198966))) (node (node (lf 1122313) (lf 12819226767) (lf 6107603027) (lf 9445881521099734106334)) (node (lf 14295408787) (lf 855784546461073558) (lf 12839366271999406669900) (lf 3211591)) (node (lf 10805797005) (lf 35738289143856) (lf 9003074083391570215076) (lf 12080930868)) (node (lf 8412490009117514285188) (lf 1679555) (lf 62129856946257) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 125358553464916) (lf 1106053) (lf 1106053)) (lf 876589) (lf 15906611405) (lf 2007219)) (node (lf 13758505101) (lf 132504104607917) (lf 121510330785941) (lf 3318163)) (node (lf 47830433718279) (lf 35738221977645) (lf 6376087639) (lf 3162467)) (node (lf 1318945) (lf 581699) (lf 1974441) (lf 1597608))) (node (node (node (lf 4630814725) (lf 15772418144) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 13893165199) (lf 17114783927)) (node (lf 7674638256168252850312) (lf 12550840499) (lf 1108007568553951430) (lf 3260709)) (node (lf 118209782145159) (lf 35738356211759) (lf 1843297) (lf 100065222246416)) (node (lf 15101075617) (lf 15369674949) (lf 7584194605) (lf 123157382692916))) (node (node (node (lf 4764917767) (lf 139654083887216) (lf 4764917767) (lf 4764917767)) (lf 3154436111) (lf 132506252353743) (lf 7315628093)) (node (lf 46732801122323) (lf 1098981675319574676) (lf 14832853147) (lf 3227955)) (node (lf 88520954929289) (lf 106115691372719) (lf 106993846205060452603936802) (lf 13087473688)) (node (lf 10773348923200854310916) (lf 14430036103) (lf 69826438291503) (lf 131953610063926))) (node (node (lf 92918464454791) (lf 35737416622097) (lf 102157552558725185994768402) (lf 9445881518900173848766)) (node (lf 14295441557) (lf 1107989974220062870) (lf 123709890928845) (lf 3342663)) (node (lf 14832607393) (lf 35738154827808) (lf 61029808136231) (lf 1597603)) (node (lf 56628540137479) (lf 1794255) (lf 62129789599792) (lf 14362894422)))) (node (node (node (node (lf 1204359) (lf 131955623329876) (lf 1204359) (lf 1204359)) (lf 1433773) (lf 5436465223) (lf 2056419)) (node (lf 918828891648401540) (lf 132504104607889) (lf 1098999269653364884) (lf 3211529)) (node (lf 47832446984211) (lf 11658630518499585720364) (lf 8523604055) (lf 3309933)) (node (lf 4362346513) (lf 1630403) (lf 909419) (lf 15302197348))) (node (node (node (lf 13221568645) (lf 15301697636) (lf 13221568645) (lf 13221568645)) (lf 7315365933) (lf 1712209) (lf 2056315)) (node (lf 3422724115) (lf 12550824083) (lf 1108007568553853078) (lf 3227943)) (node (lf 963870386017198214) (lf 69823350956079) (lf 53332622934048) (lf 117657408552976)) (node (lf 303139) (lf 117111747289221) (lf 132507057823917) (lf 15772057652))) (node (node (lf 11208302727) (lf 4058562945784431820814) (lf 132506252353741) (lf 7248511036)) (node (lf 46732801122309) (lf 1499191) (lf 1810525) (lf 3309885)) (node (lf 84122707067016) (lf 140200551833775) (lf 59930162520101) (lf 125354526933016)) (node (lf 99517145063557) (lf 8486466157489704943750) (lf 140203907735783) (lf 116561118134336))) (node (node (lf 84122371432581) (lf 62126769446957) (lf 14698602707) (lf 141304358772929)) (node (lf 12147925125) (lf 8254890043) (lf 1008927827197329612) (lf 3260747)) (node (lf 990895282853200020) (lf 141300197744817) (lf 60480052314150) (lf 15301640227)) (node (lf 100616656707719) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 15302418532)))) (node (node (node (node (lf 1597587) (lf 126458199326806) (lf 1597587) (lf 1597587)) (lf 1433763) (lf 7449731143) (lf 1859763)) (node (lf 113261375774854) (lf 1466419) (lf 1761367) (lf 3178773)) (node (lf 47832446984199) (lf 106115557138605) (lf 140202833862875) (lf 3342703)) (node (lf 53328528744465) (lf 55531042086981) (lf 1958123) (lf 16107503728))) (node (node (node (lf 13221666949) (lf 15435915366) (lf 13221666949) (lf 13221666949)) (lf 11611185293) (lf 53331750395921) (lf 8523833435)) (node (lf 10403094675) (lf 33538661720085) (lf 6241869907) (lf 3162411)) (node (lf 18143619768329) (lf 8523341883) (lf 1153045214564942032) (lf 15771762704)) (node (lf 1351843) (lf 1630279) (lf 1080994218401956012) (lf 13087719478))) (node (node (lf 11208417415) (lf 16040468655) (lf 16174948497) (lf 69827176546366)) (node (lf 10268876947) (lf 34088551858198) (lf 53332555767885) (lf 3195205)) (node (lf 12550627475) (lf 1581121) (lf 59380406698020) (lf 131951596797976)) (node (lf 125906229502117) (lf 876621) (lf 140203773452463) (lf 126456722931776))) (node (node (lf 11342520453) (lf 106114751783081) (lf 51132995625029) (lf 141303352131776)) (node (lf 1237015) (lf 12819341499) (lf 6510338139) (lf 3211601)) (node (lf 4228128795) (lf 869299194305052832) (lf 1892581) (lf 1925283)) (node (lf 8486285992611741450374) (lf 7315529805) (lf 811091) (lf 1597547))))) (node (node (node (node (node (lf 548871) (lf 17047249022) (lf 548871) (lf 548871)) (lf 11879653541) (lf 14832771277) (lf 2056437)) (node (lf 1207006484530044932) (lf 97318390276241) (lf 46734747664404) (lf 3252619)) (node (lf 3691192343) (lf 35738222026805) (lf 6510338127) (lf 3342685)) (node (lf 6375858199) (lf 1153027620096835744) (lf 1974501) (lf 12215189558))) (node (node (node (lf 4630585349) (lf 125359358771296) (lf 4630585349) (lf 4630585349)) (lf 1053944579064430754) (lf 14027448463) (lf 16443416757)) (node (lf 6493974569610265067656) (lf 3691405331) (lf 51682885550102) (lf 3178789)) (node (lf 118207768879239) (lf 35738356244535) (lf 140202699579599) (lf 10939924496)) (node (lf 15100813465) (lf 14295867589) (lf 62129722662989) (lf 13087703092))) (node (node (node (lf 2617319431) (lf 16108052592) (lf 2617319431) (lf 2617319431)) (lf 4228259887) (lf 15101206735) (lf 8255283293)) (node (lf 1220629) (lf 134702859460757) (lf 14967087323) (lf 3178801)) (node (lf 17593863929864) (lf 96114251527134608856891438) (lf 1153045214430625952) (lf 98966247473176)) (node (lf 55528894341157) (lf 14430101703) (lf 69826572574799) (lf 126456051843126))) (node (node (lf 13745036271623) (lf 16040583343) (lf 5704933395) (lf 9445881521099734106302)) (node (lf 117110136283283) (lf 1107989974220161190) (lf 123709890978005) (lf 3227975)) (node (lf 14832378011) (lf 35738289143840) (lf 1892455) (lf 12215148598)) (node (lf 8412526040113556504708) (lf 1794253) (lf 62129856946225) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 126458065109076) (lf 1204357) (lf 1204357)) (lf 876591) (lf 14832738445) (lf 2056439)) (node (lf 11610988677) (lf 106114751733905) (lf 134705007206549) (lf 3326211)) (node (lf 47832447000599) (lf 4362575925) (lf 8523604059) (lf 3309923)) (node (lf 2214797329) (lf 680003) (lf 131956832239784) (lf 14228455508))) (node (node (node (lf 9463472261) (lf 131956428636256) (lf 9463472261) (lf 9463472261)) (lf 7315267629) (lf 14966972559) (lf 16577781975)) (node (lf 7674638256168252833928) (lf 12148170899) (lf 999917328870719638) (lf 3309861)) (node (lf 819738705199775878) (lf 4362592311) (lf 53332690051105) (lf 105562780467216)) (node (lf 123705863905425) (lf 14295801989) (lf 7315693645) (lf 125356405981236))) (node (node (lf 4765048839) (lf 7449468967) (lf 123709085573265) (lf 8188166236)) (node (lf 29138736029701) (lf 1098977826827436180) (lf 14967070931) (lf 3277107)) (node (lf 720660063086346376) (lf 140200686117047) (lf 8634112179769926238370) (lf 116558433779736)) (node (lf 99517413531813) (lf 127008023109831) (lf 110620845065368920025317422) (lf 139650191573046))) (node (node (lf 92919001325703) (lf 62126769446959) (lf 14430150867) (lf 9408965512754617893054)) (node (lf 99516071190661) (lf 9076653868811560468630) (lf 15101305045) (lf 3162443)) (node (lf 14832279693) (lf 106115691421873) (lf 60480052543558) (lf 14228414548)) (node (lf 10846928735012479320070) (lf 1925327) (lf 62129655382064) (lf 15033172035)))) (node (node (node (node (lf 1335431) (lf 139652204838996) (lf 1335431) (lf 1335431)) (lf 1417379) (lf 6376005711) (lf 2056403)) (node (lf 1140973575) (lf 8855301943827497320616) (lf 1098995421161226388) (lf 3227913)) (node (lf 3691175943) (lf 106115557187765) (lf 8523604047) (lf 3211631)) (node (lf 6509830161) (lf 1728707) (lf 876643) (lf 15436415078))) (node (node (node (lf 11074117765) (lf 15772450916) (lf 11074117765) (lf 11074117765)) (lf 11879686309) (lf 62128917192783) (lf 1040507)) (node (lf 5570207763) (lf 1482805) (lf 9076798001593970114710) (lf 3260711)) (node (lf 963870385950048390) (lf 8523358271) (lf 436900847076114464) (lf 123154966773776)) (node (lf 319523) (lf 125907840311429) (lf 132507057627309) (lf 131953475846196))) (node (node (lf 13355786375) (lf 11879702695) (lf 123709085556881) (lf 2089087)) (node (lf 10182836929063844724740) (lf 34638307680295) (lf 53332555817045) (lf 3211583)) (node (lf 87971199107208) (lf 864796144299327662) (lf 55531981545509) (lf 126454038577176)) (node (lf 125906229469349) (lf 1712327) (lf 140203907735759) (lf 117660629778496))) (node (node (lf 9731907717) (lf 62125695672337) (lf 14430134419) (lf 141303419248833)) (node (lf 14295408773) (lf 4228341811) (lf 1826911) (lf 3293515)) (node (lf 990895282450497676) (lf 141300197744801) (lf 495452590436827174) (lf 15302156388)) (node (lf 127005875314855) (lf 1679437) (lf 1007715) (lf 15436636262)))) (node (node (node (node (lf 873787397950718084) (lf 14362173526) (lf 873787397950718084) (lf 873787397950718084)) (lf 1532079) (lf 7449862223) (lf 1728691)) (node (lf 1187857) (lf 3691421747) (lf 52232641372183) (lf 3277077)) (node (lf 84023517546404981246148614) (lf 12953559221) (lf 123710025162959) (lf 3252619)) (node (lf 53330676293657) (lf 46734412128261) (lf 1925347) (lf 17047027838))) (node (node (node (lf 13221798021) (lf 15772467302) (lf 13221798021) (lf 13221798021)) (lf 15906218125) (lf 62127843418129) (lf 8523833403)) (node (lf 14161191059) (lf 32988906012708) (lf 8255152219) (lf 3195179)) (node (lf 144128933447761928) (lf 4228309039) (lf 1013431976714698912) (lf 131951059927056)) (node (lf 1368227) (lf 56630687948871) (lf 1957999) (lf 116560447045686))) (node (node (lf 13355901063) (lf 12819226791) (lf 132506252353681) (lf 69827176415294)) (node (lf 99516071190675) (lf 30239925518358) (lf 6510321749) (lf 3227973)) (node (lf 14698111123) (lf 35738356260897) (lf 55531914428452) (lf 139648178307096)) (node (lf 125905692565637) (lf 876623) (lf 8855513644349823500462) (lf 12885778496))) (node (node (lf 92919001391241) (lf 97318524493969) (lf 51132995624981) (lf 3162371)) (node (lf 1677910035) (lf 12685107355) (lf 53332690001999) (lf 3293521)) (node (lf 6375612443) (lf 1153027620231151792) (lf 15504023721) (lf 16107044899)) (node (lf 97318121824421) (lf 6241755205) (lf 811059) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1282427c32f06cd 0xbb2428c3bf09fe 0xb4a172c2e50c26 0xc8c164c2c90c1a) (w 0xba2169c0f503b6 0x75416442ed8556 0x18dc32f485381ea 0x128a42bc34310ab)) (q (w 0x8f40b8485988c6 0x17e4241485b8476 0xd44113485d8c9e 0x17e432f434b8696) (w 0x218633a854690bf 0x129a205c40b0129 0x34c16048638a06 0xb32433c29f10cb))) (q (q (w 0x149c2564869863e 0x142442b486b8c56 0x21be270853490db 0x19fc34086a70399) (w 0x43c0a048718016 0x21d62e0865c90e7 0x21de30886170cc9 0x5cc0bc82ff02c1)) (q (w 0x21e62fd82dc85ff 0x1804251487b8cbe 0x126c305849290fb 0x126e14f82dc8927) (w 0x118c242487f8236 0x220e31584b09103 0x1292442c6370ca5 0x145425148878236)))) (q (q (q (w 0x12d2444c4630236 0xf1c257c4af0c22 0x181416644b58a3e 0x22361d784969117) (w 0x424431488f81f6 0x1ade38c86b690c7 0x1bc2448c54b0add 0x116429e48938e46)) (q (w 0x225e33a8540912b 0x1f6a44cc5fd0941 0x1f7244dc7890b16 0x1d1244ec7890b0a) (w 0x12ca44fc7570b0a 0x18dc32d48a18796 0x22962fc865a9147 0x1972453c3a70921))) (q (q (w 0x20dc11348a98c6e 0x22ae0de81cf03ae 0x197a456c3cd095d 0x89a457c6370662) (w 0xa7c16148b1850a 0x94412682da9167 0x22d61d3849284a3 0x1a9245bc291070d)) (q (w 0x3cc40a468d8d1a 0x1c2437b46a58f6e 0x22e610983e10d86 0xb3245dc1f505d5) (w 0x22fe07388bd855e 0x7a460c29106fd 0x73c16448c3879a 0x231e19282e8918b))))) (q (q (q (q (w 0x1b1610986910d89 0x1252464c1a50f45 0x18b417448cb88de 0xb92467c34f119b) (w 0x3b43d448d183ea 0x170433048d381d6 0x235e15582cc91ab 0x124a46cc237044d)) (q (w 0x236e1d384f301ca 0x89a46ec1f305c9 0xe54461435386a6 0x20640d887d69187) (w 0x69c0d287d891bf 0x22b628d88ac91c3 0x197a471c1a702a1 0x187c17548e58c7a))) (q (q (w 0x18b417548e78c22 0x23ae300848691d3 0x134a361c6c30425 0xe1223cc47902be) (w 0x217c25148ed8522 0x694075815891df 0x1d9c31982ea91e3 0x7a479c1bf0382)) (q (w 0x201c3e781250242 0x23de27988b491eb 0x194a47cc08102a1 0xcbc1b248fb89aa) (w 0x23fe074815891fb 0x1c5a480c5030941 0x173c449c3e11126 0x241619b836a9207)))) (q (q (q (w 0x1c7c34249078332 0x242e00586c11213 0x1bca486c4d50931 0x24261f0800b1212) (w 0x1bca487c29f057d 0x17dc2ae49118e3e 0x245628084a09227 0xb6a48bc5ff05b5)) (q (w 0x98404e4919853e 0x1a3e348868e9237 0x1a4624185fd0ab5 0x89a45ec0e31179) (w 0x18dc327491d8562 0x24861988918923f 0xe02491c1c50585 0x67c29a49258692))) (q (q (w 0x1f142d287cc924f 0x24ae32182269253 0x14e2496c5ad0ca1 0x274056492f8882) (w 0x1a1c342800a9263 0xb0c30084848d0b 0x24ce18786528d0f 0xb2a49ac4010c9d)) (q (w 0x16943ce49378556 0x24ee192865c9273 0xdf249ec0d31165 0x242c109493f851e) (w 0x25062d1864e9217 0xb024a1c1dd126d 0xc3c06989458bf6 0x1e243c289479266)))))) (q (q (q (q (q (w 0x1b0636082129293 0x193a4a5c3250cdd 0x156a4a6c4850bf2 0x1bcc1f0494f8bee) (w 0xc5e18b82268de7 0xc6e191831b044d 0x17e432949518fc2 0x19ba4aac48312a7)) (q (w 0x41c0a0495789ee 0x256e11d82cc92b3 0xb824aec0d30585 0x17ec32f495f820e) (w 0x1a0433f800a92c3 0x1a061a1895e8cff 0x199a4afc30506f9 0x16844954963869e))) (q (q (w 0x255e31a89569257 0xc0a4b2c10705bd 0xcbc17049678562 0x25ae14f82de92d3) (w 0xb7a4b6c5031049 0x193a4b7c4a50c02 0x33c0a349718b4a 0x25d627b84b092e7)) (q (w 0x22c055497781fa 0x25e628185388157 0x25ee16085fb0ca5 0x1e7a4bec3b90925) (w 0x18824bfc7910a02 0x2a24c0c4730566 0xcbc48c498380ea 0x261e0c68158930b)))) (q (q (q (w 0x12c24c4c0c70909 0xc4c328498b88de 0x984053498d8b5a 0x26460408158931f) (w 0x5624c1c0891305 0x66429a4993810a 0xc5e18e8316932b 0x124a4cbc5090a69)) (q (w 0x11bc24b49998736 0x145419b865e9337 0x267e2ff855c933b 0x268600d80170261) (w 0x196a4d1c5fd0add 0x11642c749a58b82 0x3409849a787b6 0x177411349a9801e))) (q (q (w 0x97411c82988bbb 0x12b24d5c3850702 0x6b41c249ad8a3e 0x11d428d84ac935f) (w 0x4ac23b84b29363 0x8dc16449b38c66 0x148433449b5870e 0x26e6319834f136f)) (q (w 0x26ee18c8321044d 0x1b724dec54b0ae1 0x6b41c346dd8e46 0x17c03082ea937f) (w 0x270e0e282c89383 0x27162e585cd1171 0x7f24e3c31f06f9 0x239c17489c984be))))) (q (q (q (q (w 0x1540ab49cb8c3e 0xba44e089c8939b 0x272609484b305d6 0xb3a4e7c5c11379) (w 0x274607781590066 0xe124e9c51510ad 0xd344dd49d58506 0x24924ebc385070e)) (q (w 0xa3414182271376 0x17dc2b7492593ae 0x276e228854693b3 0x27244eec12911e5) (w 0x113428f85449393 0x146c274854093bf 0x278e03d88fe93c3 0x15ea4f2c5a50ca1))) (q (q (w 0xc40a949e7877a 0x135424949e982ae 0x27b612b838493d7 0xd241a6828d044d) (w 0x89a4f7c381070e 0xd3c17349f18692 0xe6c2af49f38c5a 0x26e633a89b893eb)) (q (w 0x97c171805d03f5 0x20542e0880e83f7 0x27e628a885493ef 0x125a46cc25911b1) (w 0xd6c1be49fb81e6 0x27fe28a885893fb 0x1826304861d059d 0x27ea500c62f0af5)))) (q (q (q (w 0x199a4fdc62708de 0x280e1a5838504ba 0x12ba347c68f0015 0x14842574a058a36) (w 0x28261418316940f 0x27b61a689ed05cd 0x3f409489ff1041 0x7e60fc82ea9417)) (q (w 0xe1c1c2834d062d 0x283e17e8358941b 0xb3a1a9c35506a5 0xb9a508c62503c2) (w 0x97c1754a1384c6 0x283c12fc2ab05da 0x256c1674a1585da 0x285e290888292b7))) (q (q (w 0x2866007800d026d 0x286e0f4832505c9 0x270a50ec5c10bd5 0x16fc33749c3860a) (w 0x95c1724a1f864a 0x288e1a982ec9443 0xb32512c54b0ae5 0x288a50ac2ab142a)) (q (w 0x18b41764a238c5a 0x24ac3334a27869e 0x125c1d681e49453 0x540994a2b859e) (w 0xb544ee4133826a 0xd345108384826b 0x288601a849693bb 0xf6a516c6371339))))))) (q (q (q (q (q (q (w 0x17644954a2f877a 0x19a22ecc66d0cd2 0x17ec31a82dd064a 0xf8448886de9463) (w 0x16ac519c3a51223 0x28244f74a358b4a 0xa341c34a09941a 0x183c3364a0d863a)) (q (w 0xabc09b466b8cd6 0x8f40f241378556 0xe4205466d806e 0x16e02d891a8817) (w 0x19b20fdc1bf03f5 0x1684322466d837a 0xf561ca83d48c8b 0x153a2efc59d0bbd))) (q (q (w 0xe4c1dd43998732 0x7f60df81fc8777 0x16f22a7c59d0bc1 0x166c2dd45bd8b36) (w 0x7960de81e48b77 0x79a0f1c1bd03c5 0x6f446c41e7837a 0x236607588688bc3)) (q (w 0x222a2d9c5930b65 0x6dc0f7488b8c26 0x6de0db81f083df 0x11b20dcc1b90551) (w 0xe2c1d241f1871e 0xe961c683c28553 0x72a1e1c38d0789 0x16542e841cb836a)))) (q (q (q (w 0xe8e1c583a2878b 0x173a236c5950ba5 0x165c2a645cf8b2a 0x7360da81cc8a9b) (w 0x25422e8c78311e9 0x68c4c145d38ed2 0x246e08d896891eb 0x28d24a8c6111395)) (q (w 0x16544e249838b26 0x272616a89c8938b 0x2a438c1b510e1 0x1a0c005468b8d16) (w 0x2e344800a8d07 0x84a344c6bd0425 0x1b340dc42138d7e 0x1afe36781b88d7b))) (q (q (w 0xf820dcc6d10371 0x1bc41f046cd8dde 0x1b4637a83e08d9f 0xf82377c6f707c1) (w 0x1c0c0f843e18df2 0x7c638081f08de3 0x153237ac7110a99 0x1c342a646f78e1e)) (q (w 0x1a2639086888a9b 0x7c2366c7210d99 0x1c842a641f18e42 0x1aa639186a88a9b) (w 0x84a341c7230d05 0x1c8c36742138e46 0x1a5e38f86968d9f 0x1ad2355c71f0d55))))) (q (q (q (q (w 0x1c7c36f46b58e3e 0x1b9e38f86e68dbf 0x1ab235ec71f0d79 0x1c6437446ad8e32) (w 0x2e38c800a8dd3 0x1a6a368c7190da1 0x1c24350469b8e12 0x1b8638486e08d43)) (q (w 0x1bfa375c7090dd5 0x1c2434546f98e12 0x1bbe38486ee8d17 0x1aea358c6d90d61) (w 0x1b6434c46bb8db2 0x1a8e36c86a28d33 0x7a36cc7ff003d 0xe5c00f43eb87d6))) (q (q (w 0xe4e1c9801e872f 0x7a37fc7fd003d 0xe5400f43898712 0xf961f2801e872b) (w 0x7a1f8c3f1003d 0x1fd400f47018f1a 0x1c263f4801e8e07 0x7a386c7d3003d)) (q (w 0x200c00f470f900e 0x1c663f6801e8e23 0x7a38fc7bd003d 0x1d3400f47218fee) (w 0x1d363f8801e8e47 0x7a3c6c7a7003d 0x741fa401f8e62 0x1cc63b683f4803b)))) (q (q (q (w 0xfd2009c01307e9 0x1df439840198032 0x1b663be86d887eb 0x1bfa1ccc1c30731) (w 0x1dac1c446ff8ef6 0x1bd60dd86f48713 0x153237bc1bb0ded 0x1d8c380454d8376)) (q (w 0x1c0e3bb87028e03 0x1c32384c76f0e11 0x1e0c387470d8ed2 0x1c463c087108e1f) (w 0x1c7a38cc7710e31 0x1de4390471f8ece 0x1c8e3a187228e43 0x1e32398c7730e99))) (q (q (w 0x1c9c00f474d8eca 0x1c9e1c58982803f 0x1c323b6c6331391 0x15923c6c1250242) (w 0x186c3d3c6550b46 0x188c249849709aa 0xa8c150890a8f7b 0x49409083928fa7)) (q (w 0xcbc08d82dc8fd3 0x1fc650c81548fdb 0x1fd628e85230031 0xb023fbc34310fd) (w 0xabc16747fd853e 0xd4c46647ff83ae 0x201e19b83669007 0x233607080f10e01)))))) (q (q (q (q (q (w 0x164c11784011171 0x1bba4c1c55d0abe 0x1ec24e4c5130a1a 0x1f3a4e5c7b70b82) (w 0x1fb251ac337065e 0x9e41b54a37853e 0x28ee0ea82ce9473 0x28f647381f5072d)) (q (w 0x28fe291844d0a79 0x1c02520c4730725 0x1d32521c1250242 0xe12522c1250242) (w 0xa2c4f84a4786a2 0x27c61c383810502 0xb2a524c29d05b9 0x1b6c1d14a4b8076))) (q (q (w 0xb243368178949b 0x15742fb864e949f 0x119c232890894a3 0x295647582c094a7) (w 0x295e1458281044d 0xdf252cc1010d09 0x13ec4724a5b864a 0x10dc21d83e091cb)) (q (w 0x297e071870894bb 0x14d2530c5a70bd1 0x41c43d4a6389fa 0xa944854a658686) (w 0x164c2ca85ea94cf 0x29ae200848894d3 0x404536c2a705b9 0x29c620f83e094df)))) (q (q (q (w 0x29ce26b84fb0a69 0x298a53ac02d0911 0x3fc0a04a7789ae 0x180416e4a798196) (w 0x29f62a9860294f7 0x79234fc00b0d3d 0x14243304a7f846e 0x3ec1c44a818686)) (q (w 0x3e424a4a8381ce 0x2a1e1e3886a950b 0x152c544c5c10add 0x6400e870c9517) (w 0x643874a8d8026 0x2ba547c84b0026 0x14ea548c08900ee 0xcf432f4a938876))) (q (q (w 0x2a5e2ae883a952b 0x1dd254cc47d0c05 0x6d60da81bb0aba 0x1c3a0ddc10b14b1) (w 0x41c16e4a59825a 0x2a762d2855a9537 0x2a7e1c583910fe6 0x1942550c4df0a75)) (q (w 0x2792551c5930b32 0x1b4c18a4aa58c6e 0x2aa617a8689154f 0xe1c1be834f0cf1) (w 0x169426f8a509557 0x2abe3668aa6955b 0x2aa2558c34f0cdd 0x2aa632a864f0b32))))) (q (q (q (q (w 0x194a559c5990c9d 0x18ac3374ab58c76 0x223e313888e956f 0x2ae612382490cb9) (w 0x2aee1c7838b0905 0x2af612382490cc1 0x111437dc6cd0df5 0x18bc1e584ac957f)) (q (w 0xe8c34786e29583 0x1572561c38b0056 0xc742ec4ac58b2e 0x2b1e339834f06fe) (w 0xb82564c5ff0ae5 0x2aca565c247048a 0x8b432a4ab38b26 0x16bc1ce8690959b))) (q (q (w 0x2b461848ab4959f 0x15ca34fc69f01b5 0x9144de4ad3809a 0x152c2ae4ad58492) (w 0x12241ce8a5295af 0x15ba56ccabb090a 0x2b7620d8adb883e 0x512569c04b15a5)) (q (w 0xfe41d14adf820e 0x2b8e2a5855a95c3 0x11fc25e80b703e1 0x16642ca865a83e3) (w 0xcac31f865e88ff 0x2b9e2408ac295cb 0x2b4a574c4030ab5 0x106432d4aeb8a96)))) (q (q (q (w 0x2b12576c5050a72 0x8b43284ac58b26 0xcac1b34aef8b62 0x189c2378a8495e3) (w 0x15562aa8602950b 0x253c3284af38c8e 0x2bde01f839295eb 0x2be6184832906cd)) (q (w 0x2bbe2d8891315dd 0x2282566c22f1599 0x142442a4afb88de 0x2bfe31982ec95fb) (w 0x197a580c4f710a9 0x6f457b4b03864a 0x2c1627b84ae95ef 0x1a42546c7e11519))) (q (q (w 0x2c12583c3f907fa 0xccc1b54b05877a 0x164c2cb855a9613 0x2c3631f865c9617) (w 0x2172587c01d0729 0x16ca42ec3f907fa 0x173a588c6ef0e2a 0xc444854b138e3a)) (q (w 0x2bc61848af09217 0x176258ac33506d5 0x18b41a78ac7051a 0x6438c4ac78ce6) (w 0x2c5e410801d0026 0xabc073895b1455 0x12ca515c88f0c4e 0x2c6631983cd025a)))))))) (q (q (q (q (q (q (q (w 0x120a58dc3a707b5 0xd2c2ec4b1d88ca 0xd2c51445d98ce6 0x28a6339828d0506) (w 0xc7c58fc0f911ad 0x11bc5604b218c4e 0x2c8e20b85349583 0x2c9628284fb0de5)) (q (w 0x2a3e425801d151d 0x14ea593c4df0a69 0x1994425443d887a 0x6f41654b298b42) (w 0x16745944b2b8382 0x2cb630c82ce9653 0x1a42597c1a9070d 0xb22348c4df0b4a))) (q (q (w 0xf345874b31863e 0x643884b0f878e 0x14ea599c847003a 0xfe42ad4b3594ba) (w 0x2ce60738394966f 0xdb259dc6390c9d 0x167c1cc4b3d8622 0x292e52582cc8733)) (q (w 0xf6a59fc2670bbd 0x4b42574b4180a6 0x11dc1cb4b43879a 0x3e418d82cc968b) (w 0x2d2635881ca968f 0x2c225a5c3050591 0x2b541b54b0984da 0x41c19782dc969b)))) (q (q (q (w 0x2b7656e8538969f 0x1c525a8c04f0749 0x2d4e2d982a90dc2 0xb6a591cb230a75) (w 0xb7a5aac32d03d6 0x1a2c0dd8b5783da 0x15ba5acc6c30d82 0x2b745adc419082a)) (q (w 0x2d76139836c95bb 0xb9a5afc5070a71 0x14942564b6183e6 0x2d9611981ca96c7) (w 0x12224b4c10712d1 0x19425b3c3a101a2 0x3040b04b69861e 0x2db607e82e496d7))) (q (q (w 0x228a5b7c4470a89 0x16404e4b718b82 0x2dd6038870096e7 0x2dde0a9815701be) (w 0x2de603d80ef02b1 0x19d41a5831d1369 0x7e631881f8936b 0x54a5bdc5a515e9)) (q (w 0x17545144b7d8252 0xc1447d4a298c52 0x74009870091f7 0x2e061878b7a96ff) (w 0x128a5c1c1290961 0x1d40ac4b858a06 0x239c2594b8781d2 0x17ba5c5c1291713))))) (q (q (q (q (w 0x280c4dd4b8d8882 0x1c41cb4a038642 0xcdc28488d4971f 0x28341a583809723) (w 0x29dc3588a5c9727 0x2e561d081cb0a76 0x21625cbc50310b1 0x14c0ac4b998236)) (q (w 0x1b6c1544b9b82a6 0x140c2994b9d8cfe 0x2e8631382cc973f 0xdf25d1c2b30e01) (w 0x65c3944ba58642 0x3740748700974f 0x2eae0cc89789753 0x12ca133c2671425))) (q (q (w 0x38c3804a1388de 0x2ebe02e81fc975b 0x196a5d8c1930a69 0x11bc2484bb38b8e) (w 0x19a4133892a976b 0x1e7a5dbc3530cd6 0x7145284bb98a12 0x2ef61d684909777)) (q (w 0x7f25dfc10913fd 0xc8c4a14bc184ae 0x2f1607a8a109787 0x14d25d6c0f51759) (w 0xdb25e3c4d909f2 0x299a5e4c311159a 0xb8416e8a6f03d6 0x2f2e22c854494cf)))) (q (q (q (w 0x2f3625d84c10909 0x17825e7c10f0949 0x2f461c383810602 0x2f4e248803d0929) (w 0x2aea5eac07911fd 0xabc57b4bd789be 0x50257bc2c9059a 0x65c4974bd9833e)) (q (w 0x1334268854097b7 0x3dc1d7849297bb 0xe441c5855a97bf 0xe3c1c6888697c3) (w 0x2f8e22f8542910f 0x126a5f2c5a517c1 0xb225f3c0fd065e 0x17543324be983ae))) (q (q (w 0x24417f45d58c52 0x147c223853e85ff 0xe3c1c684a497d7 0x2fbe1d6849697db) (w 0x180a3ffc6250ffd 0xeb43de4bf18c6e 0x2fce04281548f7b 0xb22450c62f1141)) (q (w 0x2f944004bd197a2 0x2fd62c6878a97cb 0x41c5fbc32505b9 0x188c2378bee97f3) (w 0x2ff6227854497f7 0x2ffe25884290965 0x125a600c29f1535 0xd9a601c4950812)))))) (q (q (q (q (q (w 0x2840a24c05861e 0x30262df856e980f 0x12c2605c3431801 0x582606c4ad00be) (w 0xf4425744d189a2 0xcbc0cc836a87a3 0x304602e84b2981f 0x2cfe3328b3f0cd1)) (q (w 0x2fba609c50116e1 0x13dc42b4bef8c46 0x305e228853e982b 0xea622883a907b5) (w 0x22a260cc5211795 0xc7c5f44c1b8b82 0x6b418f8174983b 0x30860c88366983f))) (q (q (w 0x75c1674c23865e 0x309e1d68492984b 0x11dc0624c2981e6 0x30ae09180df055e) (w 0x22b625a88ad0031 0xf42616c4730929 0xea445643d1824e 0xea60388127079a)) (q (w 0x2fba456c58b0f15 0x2f943f94c2f88e6 0xd923f9cbf5115a 0x190426948ad8662) (w 0x2fd62388be58a3a 0x30c61c8838f17e1 0xf6a619c34305b9 0xc444964c3580f6)))) (q (q (q (w 0xa7c19882dc986f 0x30ee23a8c0c9873 0x228261ec4f71761 0x3f416e4c3f88ee) (w 0x310e28185349883 0x31160d280eb02e9 0x232a623c19906cd 0xeb45da48cb81e6)) (q (w 0x312623a84b0976b 0x55a617c0e1185d 0x31360928c4b80e2 0xf12627c63305dd) (w 0xe344804c51849e 0xd3c1724901871e 0x315630f82e898a7 0xb3a62bc1f705d5))) (q (q (w 0x2e2a62cc0f30c4e 0x316e319805500ae 0xdb262ec3e70a55 0x18cc4c54c5f84f2) (w 0x318e09488a098c3 0xaac632c625059d 0x31a6042815698cf 0x2a22635c5210cc9)) (q (w 0x1292544c391071a 0x75c6334c6d8212 0x31c643e82de98df 0x31ce06f80ef0e11) (w 0x12bc25883d31689 0x3a438443d38c5e 0x9f44584b4581ba 0x31d631882e69163))))) (q (q (q (q (w 0x31de20184bb07c1 0x22e257dc62f15f5 0x7ba19dc33b0682 0x31e62b78573049e) (w 0x31ee06680d50d1d 0x1c8a63ec4df12a9 0x1d6c0098019003a 0x111c228801898ff)) (q (w 0x320e43e82dc9903 0x4c5994c85821e 0x1a3c63b4b33908e 0x194c16086510052) (w 0x13ac5994c87857e 0x1f4c1604c8989e6 0x2ed63118bb48fa7 0x2d8e315847516c5))) (q (q (w 0x12ba645c3130ca5 0x16e42b24c8d8252 0x229e27688a68b73 0x177a647c2330ca9) (w 0xafa648c2690862 0x27b2647c313191e 0x26ec50189ed8c32 0x18b41a786750702)) (q (w 0xb7c02784a49407 0xcdc4774c93823a 0x3bc5084c958a2a 0x32661a68b60992f) (w 0x12ca64dc5091349 0x13544424c9d8252 0x189c07d8a3a993f 0x22ee09688ba9477)))) (q (q (q (w 0x6d2646c5211919 0x16343ba877f0b4a 0x2b820dac7610b16 0xd3446e47619222) (w 0x1dfe0848c948eeb 0xc0c0fa80c10261 0x13dc251491185ce 0x6bc0564c958cde)) (q (w 0x22942514ca188be 0x329662d81569947 0x2692368c6d10de1 0x140432d46f189ee) (w 0x137c4404ca78c6e 0x32ae07989929953 0x2752515c4731455 0x2e4c50683170696))) (q (q (w 0x28361a788ec93ab 0x2e4e31183ad0931 0x14e2621c1931885 0xac41734cad8326) (w 0x32c60638992995f 0xf0a659c0fd172d 0x13745494cb58dca 0x32e60428150996f)) (q (w 0x249a65dc4230a8d 0x10d429c49278a02 0x18343b64cbd89ee 0x137c4bd4cbf8c16) (w 0x330e29085409983 0x30fa662c07902b1 0x31542584c3f8246 0x331e237888c98ab))))))) (q (q (q (q (q (q (w 0x33260d5845b1521 0x1bd237bc3910ded 0xe442a646f58722 0x15360798c728723) (w 0x28fa465c6271195 0x18945e14a3f8ce2 0x31ce3118bbc9787 0x311245dc6331175)) (q (w 0x164c63b4c45863e 0x28ae00d8a2a98ef 0x2e2a567c4e3159d 0x6545844b8b8c66) (w 0x2d1e3138b469613 0x280a4eac67313a9 0x8ac5774a03834a 0x2cf613a8b3c95df))) (q (q (w 0x2c1a5dbc62d176d 0x138c42e4b0787f6 0x12cc4798a3c90bb 0xf82665c9b30c66) (w 0xb0a666c4d709ba 0x6d45ce4ccf8392 0x2f8e3388be2973b 0xb740f582f116b1)) (q (w 0x15c2668c1b505be 0x245e1248247122e 0x7ba669c10f0285 0x40c2514cd5808e) (w 0x19fc27c846919af 0x6d41d186db0d9a 0x40c1df890899b3 0x24260da88590942)))) (q (q (q (w 0x2ce266dc5a70ab5 0x12da59cc49501f6 0xb7a66ec62b08ea 0x120a66fc115054e) (w 0x242a670c4e3126a 0x121424186530056 0x1a7406b490b836a 0x54a671c1b50cfe)) (q (w 0x562672c12301be 0x14244b64ce78362 0x33a62fe84a292db 0x169456b4ceb8aba) (w 0x33be4b6853499db 0x2792678c1210e61 0x158a489c5a51226 0x6946554cf38b4a))) (q (q (w 0x33d62d285609957 0x18a42bd859d0bb9 0x4c00e801e8bbb 0x1502314c73d0032) (w 0x4746714cbb9976 0x17b208ec10f022a 0x2eca67bc245049e 0x148c2a14bb38bf2)) (q (w 0x7dc4f94cf9888e 0x33f6188865299f7 0x12ba5aec19b16b9 0x26c202bc05300ae) (w 0x196a67fc62f0796 0x328a680c63d0a16 0x128a681c1090a2a 0x1972682c1090a1a))))) (q (q (q (q (w 0x1bb41e14d0790f2 0x124068868f0ddb 0x6d453c81450282 0x3441cf84869a13) (w 0xf0c37286cf0d06 0x6141708a6f009e 0x21642868bcf1a12 0xe7e0da810908c6)) (q (w 0x342629f84d50909 0x6d428585111171 0x219615088649a17 0x343608481910289) (w 0x260a4e2c1b51389 0x6d433f4983836a 0x2e0da800a8cff 0x294a341c1b50d05))) (q (q (w 0x6d43474a53836a 0x1a160da86848d1f 0x1b0a345c1b50d15 0x6d436246c3836a) (w 0x1b060da86c08d8b 0x84a344c1b50d11 0x6d456c4213836a 0x2aa60da8aa895b3)) (q (w 0x2b9a45cc1b51171 0x6d434f4ae7836a 0x2b0e0da8ac28d3f 0x2d620ddc1b50375) (w 0x6d45334b59836a 0xcee0da833a94cf 0x321a3e9c1b50fa5 0x6d463d4c87836a)))) (q (q (q (w 0x31ee19b8c20836b 0x6da687c0e50e01 0x14aa688c68b0d72 0xcdc57e4d13898e) (w 0x345e34586c29a2b 0x22e268cc6a70399 0x347655f8d1b84e6 0x215268fc53910de)) (q (w 0x6d41f04d21866e 0x1ac33f86929a47 0x68c03f81569a4b 0x1b0435a81ee9a4f) (w 0x4c00c87309a53 0xf82695c82d003a 0x26ec4df4d2d8d1e 0xb7c2ff8570937f))) (q (q (w 0xd3c43f87489a5f 0xd0448c4d31864a 0x4ac2584d3383d6 0x151a69ac4770c66) (w 0x15c0a84d378362 0x4a41744d39824e 0x318269dc61f0c22 0x1c142724c618252)) (q (w 0xa44384d3d8d9a 0x2462438c2bf0582 0xcec45c88a9049e 0xc4c18584e309b6) (w 0x196c20b85e89a7f 0xaf42b14d418b8e 0x9411587d29a87 0x5040a382c5021a)))))) (q (q (q (q (q (w 0x35160598ce28fa7 0x24726a3c2490b9d 0x2476172880303e6 0x2ca26a4c3530cdd) (w 0x2a3e0098a8f0c56 0x265262bc63118ad 0x3c42494d4b89be 0xc41ed4d4d875e)) (q (w 0xb72018c3af0926 0x354614f8d4f821e 0x354e28a81090945 0x1e6a6aac5850f35) (w 0x12126abc8470522 0x25b442a4d5989be 0x1274192834f1096 0x356c43f87ca9ab7))) (q (q (w 0x27e44254d5b864a 0xa746a787ca9abb 0x1e6a6a7c2cb126e 0x2fc36c42038406) (w 0x168452582cd0c42 0x1b9c1e140bf8b3e 0x184c5254d5f8de6 0x7543cd4d618c0a)) (q (w 0x35960778d638592 0x2ca26b3c12905d5 0x35a61f983ef0a52 0xb240ac820503c9) (w 0xdbc6b2821b01d6 0x30c36c4d6b86e6 0x3ac5cd8153059a 0xdbc6b28d6b0c4a)))) (q (q (q (w 0x126c3e540c386e6 0x55c07e81251acb 0xdcc192879b00de 0x54a6b5c0c30f6a) (w 0xb7407e8d6d81ba 0x4846344d6f853e 0xdcc1928d6f0f96 0x35ac36c80c30f6a)) (q (w 0x55c05d81589ad7 0x35ae6b5879a9adf 0x35c609081250db1 0x56407889ff1025) (w 0x212c410879b00f2 0x27a407e834f0252 0x2fda6b9c3731ad6 0x35ac1b989e901fa))) (q (q (w 0x1f2c06187b5053e 0x65c29d40c39ae6 0x2fde220853a86e7 0x63c6b5c0c70281) (w 0xa3c10386290592 0xc9460087b50f36 0xd3c3e5810706de 0xfbc1f980c318fe)) (q (w 0x306c6ab40c387d2 0x212c6aa883f064a 0x143c4e240c38186 0x50a1b7c65d10aa) (w 0x49c36c4d5781a6 0x110a6b9cd6f02ae 0x140428883fd0df6 0x287465185ed1a02))))) (q (q (q (q (w 0x1bee3fd85910b82 0x13dc4108b990f95 0x199c335862b0c5a 0x22e26bac59d0b42) (w 0x38436c4d778b5a 0x5640788d729af3 0xb9c5d782e89ae7 0x1ec0788ce6975f)) (q (w 0x129c2b685ea9af7 0xce46a84d7d98e2 0x1b6c41087cb0d12 0x199c570862b0c5a) (w 0x110441686751aea 0x17bc0e481c70b8a 0x16942ae855b0bd6 0x16842ce854b0b22))) (q (q (w 0x264c07688129aff 0x20b433a81b11aea 0x1d6c2d285ef0882 0xa3c314826b1afe) (w 0x211c1f483f307de 0x35d6061879b0522 0x9ac33a8b8d1a55 0xfcc1f7828f0c52)) (q (w 0xa4442385a507d2 0x184c46c46298f36 0x30c31486670c0a 0x35d43da85a10b3a) (w 0x1f2c0878d7c9aeb 0x18ac31684f71042 0x35d4333866b18fe 0xfa413585a50c52)))) (q (q (q (w 0xa4442383f307de 0x16842ce80c30f36 0x18a62c588368187 0x562061c0c30f36) (w 0x16943144d7581e2 0x18cc3104629943a 0xaac2cf85a108de 0x18a44254d7d8c4e)) (q (w 0x1e6c14888470186 0x137c40940c384d6 0x35fe0878c708c53 0x1bb26c0c10f094d) (w 0x355441f46ed8d1e 0x18045e740c38186 0x3a40a74d8385be 0x361e08a84a29b0b))) (q (q (w 0x362606f80ef0db1 0xa5a4e6c05d1399 0x88410d85810b0a 0x3840aa4d8b8186) (w 0x189c4094d8d8246 0x168423084630c42 0x4a40ab4d8f8b3e 0x3a406e83949b23)) (q (w 0x24126c9c1a302a2 0x6643f04d958322 0xb6e4b082da9b2f 0x2f3a6ccc18305c1) (w 0xd9253dc10f14f6 0xc3c3da4d9b861e 0x367e0c8836a9b3b 0x35e26d0c8e70961))))))))) (q (q (q (q (q (q (q (q (w 0x2d5445c4d7981e2 0x18f41fe823516b6 0x17b458685fb0bee 0x16442e08875143a) (w 0x362c41f826b0ff6 0x2c3606187e10662 0x17dc2b7849f0df5 0x211c2e088750cc2)) (q (w 0x20fc135873d0526 0x9ac37d4da39b16 0x50237dcd8b107e 0x27d424c4da581fa) (w 0x369e19787ca93eb 0x48c36c4da98c5a 0x14843374dab824e 0xb9a6d6c59d0b42))) (q (q (w 0x28b43f04daf8556 0x32526d9c0c31b63 0x16843e583570236 0x30c11282210b3a) (w 0x367c3ad4db59096 0xbac42983251ae2 0x363c6d98db505ce 0x30c3f0826b0c1a)) (q (w 0x15726c7c3050f6a 0x1b626cfc231046a 0x31aa6d9c06f19ca 0x31ae2ce85a10c56) (w 0x36d6183830d0d89 0xb9a6dbc35905cd 0x137c4a34db98c1a 0x36f618888b89b77)))) (q (q (q (w 0x67c1b54dbf8612 0x370e06e86d89b83 0x1f846e2c26b06d5 0xc3c1b64dc78186) (w 0xb9c15587b51b93 0xc943f0826b0c5a 0x369c0618d971b8e 0x30c6cb8dc70fc2)) (q (w 0x72c35586c09b2f 0x18e426d864e9b4f 0x1b743678ae11b8f 0xfe45ad84430dfa) (w 0x15742ad85ef005a 0x152c13587fb0b22 0x20dc2d28d8b107e 0xa6c14b809f0b16))) (q (q (w 0x88410d85f3108e 0x199a221cd970186 0x16742d083251b52 0x1b7608488588be7) (w 0x1d6c6a786051b1d 0xc3c3da82c901d6 0x17cc1358365060a 0x1e6c10380c30fc2)) (q (w 0x20b42218c6b1042 0x184c16542079b2e 0xa4c3cd44438c0a 0x2c340ca88470e7a) (w 0xcc413588ad06d6 0x30c3f082071096 0x1f841558d9c8be7 0xcdc1b28db70186))))) (q (q (q (q (w 0x1f8413582250442 0x18cc103884b0186 0x20822f9c5f30f96 0x27c14b85f31b46) (w 0x30c10d82210536 0x1e6a37ec2071096 0x2db43e548ad8b1a 0x27c19283310df6)) (q (w 0x22b4423829b0dfa 0x30c3f082210436 0x17cc41082071096 0x81e0308c108187) (w 0x1c7214dc4f71a41 0x80c06145f38d8a 0x80e0e282be8187 0x194237dc5c51171))) (q (q (w 0x264c3cd46fd8c6e 0x2db60e28cec961b 0x2712608c02d19b1 0xc9460d4cd989b2) (w 0x26be06189ae9a9f 0x14ca6c5c5010a65 0x18e445c4d8f89be 0x367619b86609b2f)) (q (w 0x22e26d1c0ed02a5 0x1b626d4c5a90b4e 0x36de0ab89e918b6 0x258a4f5c39b13d5) (w 0x258e2ce85a10c5a 0x372e06780c916b1 0x1592456c8ad108d 0x14046c04dcd838a)))) (q (q (q (w 0x157c5b2855a9b03 0x373e15082be96cb 0x141628285cb0cb5 0x31ea6e8caeb0d15) (w 0x1abc0e54dd3861e 0x375e26d8b1c9bab 0x50a389c6890e25 0x20da6ecc1030196)) (q (w 0x34c52a4ddb95c6 0x377e271864e9bbb 0x2f3436980d30629 0x1fec2c888b90d12) (w 0x378622d853e8da7 0x193a6f1c62b1b59 0x22026f2c6390976 0x2c9a6f3c8590276))) (q (q (w 0x4343474de98326 0x189c3104deb8206 0x300414e8ded8f6a 0x37a4409846f1536) (w 0x37be315859f0b42 0x19426cbc63b1b2d 0xafa6f8c63b0616 0x8b445c4df38ab2)) (q (w 0x11ac011869e9beb 0x128c0a0830f0092 0x4241b68df7894e 0x1b743fd81911a1a) (w 0x8c3424df98eb6 0x128c0a0804908d6 0x2be408486c1094e 0x1d6c3fd85911a1a)))))) (q (q (q (q (q (w 0xd84456826f04ea 0x37dc1b34df99bf2 0x1b740c88d0d0212 0x37de3ad87fb1bf2) (w 0x212c4b1c67512c5 0x1e6c2c2883f16e2 0x37dc3f088ad105a 0x37e62c2883e9bef)) (q (w 0x37ee3cd88ad134a 0xb46684dfd8bf2 0x2a742ae85eb045a 0x15b441b85a513ca) (w 0x212c2ee883f0b16 0x17e42fe846b1bfa 0x128c43e81e9077a 0x1f2c0878c71094e))) (q (q (w 0x8943be821b1bee 0x1e6c3fd859f0b22 0x37ea668c75b115a 0x36b44258df78c6e) (w 0x20844168633064a 0x34d436c4dad99a2 0x1ed415588531176 0x6441b38305061e)) (q (w 0x212c29089b90fc2 0x1e6c3ad85a110aa 0x36b46688821105a 0x136c2d6833a9b5b) (w 0x1644442865109c6 0x30c4af86370ff6 0x1f2a4afc8ad064a 0x378c4258dad10ae)))) (q (q (q (w 0x3344410882d064a 0xa7414f8dec9bf7 0x11bc4c580fd05ba 0x15926f6c59f0b42) (w 0x37fe41b88ab0c4a 0x3806188827506c9 0x31ac6f1867506ad 0x89411088551096)) (q (w 0x36b46688821105a 0x17046814cd19bf6 0x22b43ad8d55107e 0x15bc0278c109b5b) (w 0x2b5c2a589bd0ab6 0x14a2608c7fb0b22 0xc9433783f307de 0x16742d0884b0c5a))) (q (q (w 0x24c26fdccd10a5a 0x1cf404181a91632 0x64c29c84350882 0x19f46fd846f1263) (w 0x18b46f486671026 0x16841928df71096 0x30c1f782210b3a 0x1d6c296879b0bc6)) (q (w 0x2c9a6fbc8ad19a2 0x35a26fdc4df1bce 0x32526b4c84b0c5a 0x17ec2fc82c10276) (w 0xc1459086510f6a 0x16742d0818d1556 0x22b429685e30186 0xd3c316875b19a2))))) (q (q (q (q (w 0x2b7426c8760992b 0x325429a853910de 0x2a740168d690cfa 0x20dc2d2854b15ae) (w 0x20fc6fd88130b16 0x1fec2c888211aaa 0x1d6c296879b0bc6 0x33446fb88551096)) (q (w 0x67c6024761915a 0x325449887e0992b 0x204c2378d7d0f6a 0x8846fb87611bd2) (w 0x1d6c3cd80c307de 0x30423b0c8ad19a2 0x20dc2d2864f09c2 0x20fc2c5856d077e))) (q (q (w 0x17e46fe884b0bba 0x129c25181e9077a 0x86c6fd810f18e2 0x1e6c2cf82250efa) (w 0x1f2c4568cd10eb6 0xc14496421b8ec2 0x2b846ed883e8bbb 0x1b7c2d68585176a)) (q (w 0x10dc37988b90046 0x5040a284d509b2 0xce429a853910de 0x204c0c9833f020e) (w 0x1e6c3fd85911bd2 0x1f2c4568cd10eb6 0x1df610d88210ec2 0x1df442a8def1095)))) (q (q (q (w 0x1d843e5821b1042 0x17b210dc75b19a2 0x16441b08d3d07f6 0x17a21b0c8ad0ff6) (w 0x342c3b0c3fb0806 0xcac1b0836d04ea 0x1fec2c88659066a 0x86c2858511115a)) (q (w 0x1df628a884a86c3 0x1b62496c1910eb5 0x24c63198d35181a 0x212a570c26f1171) (w 0x11c6c14c118a12 0x86a668c10f0092 0x140c4104d558a06 0x19d41928d5c9b07))) (q (q (w 0xc7c6aec38706fa 0x2084061892d0fc2 0x13c3474ddb831a 0x16941cd8dfe9bdf) (w 0x88425d8de5163a 0x1e6c2cf859b044a 0x1aa2cdc8ad0436 0x167e1f08699031e)) (q (w 0x158a58ecddb1059 0xf8424086b10396 0x18dc2888c370c9e 0x34410d87fb0b22) (w 0x376e45685a50eb6 0x2be41b58e0115c1 0x18b433783250a26 0x16742d08ddb1096))))))) (q (q (q (q (q (q (w 0x86c27b87fb0b22 0x31bc41b8acf0b36 0x22b43da879b018e 0xc7c0d68d5c9bb7) (w 0x1ed40618ddb0fc2 0x94c56686c29abb 0x17a42f7863b10f2 0x21742d58ce109c6)) (q (w 0x334434586850de6 0x43c5e781450836 0x32c0688d5d0f96 0x118c10d87fb0b22) (w 0x1d6c45687b50b36 0x376e08481409abb 0x20844168b1d1aba 0x244a58ec7b50eb6))) (q (q (w 0xb3c1828837038a 0x1e6c15588d718de 0x84c3594d5d915a 0xcec2ee837c9bef) (w 0x30c3fd8591064a 0x6da2eec637115a 0x22a417085c9009e 0x1aec2ee8a7b1836)) (q (w 0x22b43fd859107c2 0x86c28585110eb6 0xb341928a488bbb 0x3e46ae46bb86fa) (w 0x3e435d4dfb8c4e 0x17742d58651060a 0x189c45680c30c6e 0x17763ad810f031a)))) (q (q (q (w 0x212c33a831f070d 0x1f2c49687e10bba 0x20b4061818d1bf6 0xcbc537869e8bbb) (w 0x5040a2802319a2 0x1fec6fd87cb021e 0x1ed440985dd0eb6 0x35740638dda8d77)) (q (w 0x22aa6aec6270eb6 0xb3c43c830513ca 0x19ac3098325059a 0x36b442586751652) (w 0x1f2c0878141018e 0x177435d87e11aba 0x1ed458e88130c4e 0x1e6c11282210b3a))) (q (q (w 0x2084416821b09ee 0x1df22eec8ad0eb6 0x20b410d86bb92c6 0x1df649687e11042) (w 0x16ac32783fb0bd1 0x2c744c6833a963b 0x18dc288850b0cb2 0x22b410d87fb0b22)) (q (w 0x19aa19dc75b1aa2 0xc9419d884b0cea 0x1f843be87cb1aa2 0x86c27b859d125a) (w 0x17743ad8821105a 0xd861b088848efb 0xd84425862d0cdd 0x9bc3e9832501a6))))) (q (q (q (q (w 0x1684187836d06ce 0x13dc3fd85910b3a 0x22b43ad88210436 0x1f821b0c77d0bba) (w 0x20b410d83610d76 0x80c10443619042 0x19ac33a87e1061e 0xc9442581e900ca)) (q (w 0x354419d82df028a 0xd843e5829f021e 0x167441085dd0efa 0x13dc3cd875b0186) (w 0x24c2101c82d0436 0xc7c05f88530c16 0x13dc15586331176 0x27f219dc79b0436))) (q (q (w 0x30c1128221063e 0x61410d43618cae 0x37b4317883e8bbb 0x1aee40985dd1836) (w 0x1f8419d818d06c1 0x31aa19dc203125a 0x1f8419d884b0cea 0xcee101882d125a)) (q (w 0xb9c60d81f7107d 0xaac3198359066e 0x22b43cd82250442 0x22e23bec35d0cae) (w 0xdac13785e71bbe 0x30dc3fd85910b36 0x37b440947d3915a 0x171c41f862f0fa6)))) (q (q (q (w 0x1f2c197865d1836 0x86c27b8af10efa 0x20fa3bec637115a 0xc940958c1b18ae) (w 0x6b4429837d0db2 0x30c15588bb063e 0xd823e9c79b115a 0x1f843e9882d035a)) (q (w 0xcec101882d0efa 0x107c2d285e886c3 0x189428c8837082e 0x9bc36280bf0e16) (w 0x380457c859b060a 0x22ec409836706d6 0x1e6c2c882ab1afa 0xcec24e88ad0436))) (q (q (w 0x1f846f183250c56 0x212c1018c6b0cea 0x19d41ab882d06c2 0xd844258c6b1bc6) (w 0x80c41682250442 0x221426a8540817f 0x178c1ae830f0cf6 0x1ed4416821b09ee)) (q (w 0xcee4568657017e 0x2794189830b0da5 0x20fc2bf8837159e 0x197460d85c90b8e) (w 0x86c3cd875b0bba 0x22b431b80bf0f6a 0x5ca1b0c18d0676 0x1cf4277808901ee)))))) (q (q (q (q (q (w 0x262c4988b6b031e 0x18cc1b0881308de 0x13dc3ad83f3044a 0x634101882d0436) (w 0x193453a81cc82e7 0x1a246a086a70b4a 0x22b42c8834112be 0x37dc0db43618c6e)) (q (w 0xb7402585c90a33 0xd8448c865d1836 0x24f406983130616 0x18dc3ad859110ce) (w 0x1aec1b0c29f115a 0xcec3f081730f96 0x80c10d84f7031a 0x5ce45680bf0f6a))) (q (q (w 0x2fc3da830f100d 0xa74160433b82e6 0x30c1be82e9060a 0xc9460d8df88b37) (w 0x80c3cd86330b36 0x5cc069814101fa 0x22b419d87e1035a 0x20b405f87b50eb6)) (q (w 0x5cc1b087ca82e7 0x20b419d87e1035a 0x22e20b9c0bf0f6a 0x19641a2833d163a) (w 0x18dc45687fb0b22 0xcee10d850f0a2e 0xcec60d8ac1107d 0x204c456821b09ee)))) (q (q (q (w 0x22b431b8173131a 0x5ce05f87b50406 0xc943f0830f1841 0x212c6358de30cea) (w 0x80c05f87b502e6 0x86a05fc75b105a 0x80e05f81738a12 0x204a19dcd55017d)) (q (w 0x189c0e288ab155a 0xa7406382cd0592 0x1f2c0838a9b0282 0xdc41928193069e) (w 0x18ac332866f0cfa 0x80c425833b1042 0x894110859d0b42 0x86c27b879b0bc6))) (q (q (w 0x22b43ad80bf0a5a 0xcd419586c28677 0x19bc3158d8286c3 0x168419281731096) (w 0x2fc10d84f70b3a 0x16843168ab082e7 0x30043e5459b8b3a 0x1f84101884b0b36)) (q (w 0xcec3da8173192a 0x86c27b875b017e 0x31346c48152817f 0x276443a4173817e) (w 0x86e2318ce08407 0x36ca19dc9d30f95 0x20843cd815713d2 0x1e6a2eec0bf1b62))))) (q (q (q (q (w 0x1aee6c486d9198a 0x20842ee81270246 0x2fc0d380bf1b62 0x2fc0d881728bbb) (w 0x1b4e19289f882e7 0x211c4f28c97106d 0x5cc33b83051ae2 0x30c369838506fa)) (q (w 0xaac05f81b10c6e 0x4a46728db682e7 0x2fc0d881731042 0x1c2e07580be82e7) (w 0x1d6e2ee81730675 0x55c4f480570db1 0x49c35d4057817e 0x20846728c1500ae))) (q (q (w 0x6c40b987cb0eb6 0x2fa0b9c0bf0bba 0x15a2eec6d901ba 0x4a40d3829b1a6a) (w 0x20b405f8db11042 0x6d469e46bb8fc2 0x107c25d8c770096 0x22bc3fe82dd0cba)) (q (w 0x1f2c14f83311242 0x194444284030d76 0x16443f08637061e 0x20b40b987b50ff6) (w 0x54c4e685dc8d77 0x1d6e05f82e513d2 0x204c3bec0f712f9 0x20dc3ad8a0b1ae2)))) (q (q (q (w 0x211c32989e509aa 0x26bc1be8677060a 0x18dc0d880c30da6 0x316c2ee47d3817e) (w 0x4a40ab89e902a6 0x2fc0d887d31042 0x30ca3e9c33b0bbb 0x37402b483781fa)) (q (w 0x208460a883702a6 0x17743e5829f0fa6 0x5cc3da86bb0362 0x204a0b9c82d017e) (w 0x2fc5058d711476 0x2fcc05f45dd8556 0x2c340d380be8d77 0x1f4e41680bf0e16))) (q (q (w 0x21fa01cc03902f1 0x6541b34847864a 0x349c192873d10eb 0x69c5ea8d710eb6) (w 0x1f843cd80bf061e 0x28dc3e5473d8f6a 0x1ed441687e10e7a 0x211c1c2473d8fa6)) (q (w 0x6c44b186750f96 0x30c3e987b50e7a 0x5cc425882d017e 0x34d40d380568e7b) (w 0xd5c29080bf0252 0x19d46f182250442 0x212c39e882118d6 0x296a02bc82d02e6)))))))) (q (q (q (q (q (q (q (w 0x30c42a8173863e 0x1f4e5c880568e7b 0x17dc55e8add1a3d 0x2674483819911ca) (w 0x2b943fd8591066e 0x20fc3e980570a02 0x212c15585dd18ae 0xcee425833b0f36)) (q (w 0x140439e818d164d 0x3ac0a9459180ae 0x32ac2c888128bbb 0x2fc3cd833b0fc2) (w 0x17dc2b8433b9096 0x1cf62e089a50b23 0x212a3e9c4191171 0x1d6a3fdc0571a2a))) (q (q (w 0x137c4098d4d1ae2 0xdf4182888509aa 0x69405f80570186 0x1fdc3e5884b017e) (w 0x1f8419d87b51096 0x1fec3f08d5b0ff6 0xcee02b833b0f6a 0x12746b4858d0cf9)) (q (w 0x15c296833b0cae 0x14a42cd475b8f36 0x14b41f983ef0eb6 0xcee19d8057093a) (w 0x140c08d887d0fd9 0x10f6270843c8b37 0x1f2c02b859b0fc1 0x46c5cb475b8676)))) (q (q (q (w 0x1e6c65588130ff7 0x15c05f87b50eb6 0x1f2a3adc33b0f96 0x20b602b833b0b36) (w 0x82241fc11b18e1 0x30c41f81e9010a 0xafc0e2879b017e 0x1d6c19d87cb053e)) (q (w 0x22ae0d2837c907f 0x1f84423883f060a 0x1f2c05f80c3105a 0x15c219dc75b0676) (w 0xcea3adc24b04a6 0x15a19dc0570a06 0xc94416c3670332 0x18cc05f812905da))) (q (q (w 0x55241fc33b1042 0x1e40aa48ad81e2 0x7d416086d9018e 0xba4172829d0566) (w 0x2fc094879b1243 0x1ed419d88210c66 0x20b43f08325107e 0xcbc416483f8fc2)) (q (w 0x20b63f0883f0f96 0x20fe061818d138d 0x14d426a88cb0c51 0xc9402b80bf107e) (w 0x18a6416833b1042 0xc9409486331241 0x2fc3cd833b1042 0x1aea41fc6290f6a))))) (q (q (q (q (w 0x1e410446bb818e 0x48c16f86d903d2 0x2fc06180fd024e 0x1ff415f81c50d76) (w 0x208441f87cb053e 0x18a43da879b0676 0x1aee0d281528c53 0x20fe05f80eb017e)) (q (w 0x1b62490c1a5017d 0x49c0918d89198a 0x2fc3cd8921107e 0x24b6416833b1042) (w 0x2fc042892102ad 0x20b641689318f36 0x20b407e81291ac9 0x18a419d8821017e))) (q (q (w 0x2fca314c92d0f6a 0x1c2c16481d51b56 0x18a4182833b1042 0x1c2e05f87b50f36) (w 0x22ec104829d1245 0x2fc03780c303ea 0x2c2421c88b8905b 0x1c2c18786289247)) (q (w 0x1f8641f870b8fc2 0x48c6c48d630db1 0x208405f87e1024e 0x1f8631483050676) (w 0x1c2a41fcd79017d 0x6946d1492d9262 0xc94490837c9263 0x18a418280c305ba)))) (q (q (q (w 0x1f2c14f80fd0e16 0x208405f892d0252 0x30e3f087b50676 0x18a605f80e91b85) (w 0x20842ce85a1156d 0x167606184f70676 0x3ac5f945a19822 0x1f2e3cd80bf0e17)) (q (w 0x2fcc063882d0c51 0x1e6c19d8821017e 0x8841ab85a08fc3 0x8860618057044a) (w 0xd5e3e587b50fc2 0xd5c2d0c1a518d1 0x5d21abc79b017e 0xdc41128b6b0c52))) (q (q (w 0x1b6427b8a8f06ee 0xfa41f781270246 0x1674094822107e6 0x20841ab85091096) (w 0x15c06180bf0676 0xfa4296847b09ea 0x5c2314c05707e6 0x204c41f8d73005e)) (q (w 0x16741b883770c52 0x1b64284884b151e 0x49c0918b6b0442 0x30c27b83570252) (w 0xfa4112833b1042 0x15c05f83f307de 0x15e06a8684805f 0x2fe20f84170bd9)))))) (q (q (q (q (q (w 0x30e07a80e30e05 0x3512110c19b1471 0x357c2524225809a 0xd5e0c88dda8677) (w 0x37ac34783c10949 0x21742d585ee86e3 0xe74574848287d3 0x84435f860287df)) (q (w 0x12fc30143f38b32 0x24241df8ada897f 0x18a620e88a28b3b 0x1bca35fc5110942) (w 0x2c34283f30b3a 0x1a64035400b88c6 0xfce2cb83f28b3b 0x136c34cc6390ca5))) (q (q (w 0x1e6e68283e08db3 0xfbc08484a5077e 0x1e2c231854b06e2 0x16c432847b58f32) (w 0x1f860248d0c8f97 0x2164252841b0dda 0x34423187b50212 0x1ed61ab878b0196)) (q (w 0x6e2409c32d14cd 0x13c4546482185ee 0x37ac666482d89d2 0x121429784ff0282) (w 0x106c2cf483f88c6 0x40c6ec84a50282 0x293c5d680430016 0x154415b831f035a)))) (q (q (q (w 0x13545e687b50f12 0x20fc3c9848507fe 0x1e6423184870742 0x2e2a5878b0dba) (w 0x1b3c0218cb50949 0x293c2898bad0212 0x1e4c18f81ad0016 0x13541ff83a1107e)) (q (w 0x118c2428487179a 0x1e243cc878b0aa2 0x2942005c6dd0f6a 0x13545e886771272) (w 0x7140d68a4f02e2 0x154418f82c90cda 0x2b1c3ce484b805e 0x212c3c9897f155a))) (q (q (w 0x31c18f82c9038a 0x1e1c36e84f70016 0x1ed43c48763093a 0xe84668859e8017) (w 0x21cc6698bcd07fe 0x2f3c20d8485090e 0x167e087885908c6 0x152c1b883ef0f35)) (q (w 0x2f3c20d87990f16 0xfbe087885908c6 0xe7a3cdc4df12e1 0xfbc2318bcf0836) (w 0x1e642cf80d10196 0x2c08788590f16 0xfbe31d86508017 0x2e723dac3310cb9))))) (q (q (q (q (w 0x9c519484b804e 0x242625281430836 0x20fc2978027028d 0x20fe2318487090a) (w 0xffc42c8bcd1211 0x24262318485090e 0x1e643c589218212 0x15f43cb492d8016)) (q (w 0x2e7449ec3c11273 0x17ba4afc7950f16 0x1ac3ce896384f2 0x1a541fc84010b0e) (w 0x343402486831096 0x34400587950f16 0x424252892d0196 0x1a3a425c78908c6))) (q (q (w 0x1e643c583e10fc2 0x12ec3c484a50836 0x344425848309c6 0x42442c892d0196) (w 0x3444af47e188c6 0x42423184a50196 0xe7a425c92d0016 0x120c25d83e106e2)) (q (w 0x3443cc878b1096 0x118c252841b0196 0x235c3c3810910b2 0x189449680c7063e) (w 0x212e3f0800b0f2a 0x17bc31d822d0629 0x161c3ce821b0caa 0x100449e868b0daa)))) (q (q (q (w 0x1e2c15b848107f2 0x118c25280cb01a2 0x2c3ca835d0212 0x2e425892d0fc2) (w 0x212c00584e30905 0x1934162400b88c6 0x18c43168842862b 0x136c1f046d585d6)) (q (w 0x6e634581b88fc3 0x1e22425c19f0a75 0x2c3c280d306ae 0xa8c2a58bf0925b) (w 0x50c024868f0786 0x1bcc6f586e7094a 0x12141ff851107c2 0x34c24383a1179a))) (q (q (w 0x32045bf493d88c6 0x6b467c854308a2 0x18b41a786690c82 0x1e1c49e879f0cea) (w 0x13543cc878b0b3e 0x118c3c280d3090a 0x1b7427b87930016 0x1e2c490802f125a)) (q (w 0x2c3c280d30f32 0x248441f86dc9243 0x1e2c3cc878501a6 0xc443e5400b8016) (w 0x20fe33885408f97 0x2cca490c323149d 0xc7c527492d88a2 0xc241f7493d81d6))))))) (q (q (q (q (q (q (w 0x24f60d2893c92bf 0x1cf639e8a1b11a9 0x183c31a8b0305d1 0xd340df822692fb) (w 0xbc17482eb0692 0x16642cb8602935f 0x27f65858834938f 0x17a2505c62511ad)) (q (w 0x247a50dc415083a 0x18fc54a4a5b8b26 0x107431e83e094eb 0x1982547c6610cbe) (w 0x10743774a958b92 0x17ec4b0865b1042 0xbc432f482188fe 0xfe45474ab18c7e))) (q (q (w 0xefc1c84a8f8302 0x180c1548a330db6 0xbba1c8c3ff0c96 0x1da41a946db8c5a) (w 0x1bca56dc02f069e 0x373a572c4e309b6 0xccc3604ae98616 0x161c3ed4b038652)) (q (w 0xbea594c7e3161b 0x2e725bfc18102f6 0x2e5e242848707fe 0x8925f8c5fb0c9d) (w 0x216424184a10056 0x17ba112c7f308c6 0x2fc51983f90802 0xb9a05fc50d01aa)))) (q (q (q (w 0x19a2608c1c1037e 0x28ca619c62d069e 0x144c1f04c5b81aa 0x1d4a635c7f3036a) (w 0x4943984cb58a82 0x347e0008a3299f3 0xe0208ac11514d9 0x29b601781b1136a)) (q (w 0x89a1a5c02f0695 0xbc18d4227805e 0xc5e01783168637 0x275a4ddc02f1375) (w 0xbc50449d7805e 0x178601785e09413 0x27ba1a9c02f06a5 0xbc51149ef805e))) (q (q (w 0x200e01788029447 0x27c2009c02f0025 0xbc52b49f1805e 0x66017801894af) (w 0x1fd200ec02f0039 0xbc2ec47f5805e 0x2d1e0178b468bb3 0x27524dac02f1369)) (q (w 0xbc51449d5805e 0x249601789249453 0x2eda587c02f161d 0xbc1d44bb7805e) (w 0x2f460178bd08753 0x22c2501c02f1405 0xbc64048b1805e 0x26fe01789be9903))))) (q (q (q (q (w 0x2472693c02f1a91 0xa94301402f805e 0x33e60908cf8923b 0xc5a6a2c3170591) (w 0x6c4536838504ba 0x18ec48e4d498cea 0x35563f98a32923b 0x2b1c4174d5b8056)) (q (w 0x19c45e54ac78f86 0x35266a4866a9abb 0xdf2504c6771411 0x4c3a64d6384d6) (w 0x35a631288d89acb 0x282e4138a0b0f85 0x1c7a6b8c32d0d85 0x270c32a4d7393e6))) (q (q (w 0x20c26bcca511387 0x1dcc3d687d9158e 0x191e3238a7c958f 0x349a53ec689154d) (w 0xc8c18d8aa784ce 0x3ac16782c90c0e 0x20c43e1862d0556 0x35f63a987730f5a)) (q (w 0x1d7c3ae86711969 0x360e19c88b8996b 0x4c00e80190e41 0x2e00587449b13) (w 0x32c1ce837107c1 0x2d9c24284831576 0xaac67d4dab88c6 0x36c604183da9b5b)))) (q (q (q (w 0x20ba6d9c1c51661 0x24da6dbc6750ce6 0x30cc0e7831d0c0e 0x27526e1c2ab176e) (w 0x35e26e7c743035a 0x1d742d28881018e 0x373e3a587531b9e 0x37663e687811b85)) (q (w 0x22de18f81ad116d 0x37666db858d1bb1 0x1f0c6d68dab1051 0x289c4d08dc29bbf) (w 0x31c6d98a509b87 0x370c4948db39102 0x37642f18ddf0cea 0x2c6e78551093a))) (q (q (w 0x221c6d5839e9bb3 0x36ae2c687e2873f 0x19544e482311ba9 0x22040688acf14a2) (w 0x37643e88dab0b4a 0x2c27b8dcf073e 0x14342898503056e 0x373e2c6884c9b57)) (q (w 0x1f946e785a51b65 0x19526d5c00b1b56 0x6fc4f94db3857a 0x376606984849bab) (w 0x1d7a6efc7a30e96 0x26f26ecc7b91bb2 0x33ec4f9875703d2 0x30cc33586190b7e)))))) (q (q (q (q (q (w 0x30ce33a8749069e 0x324c5678d230909 0x1d4c3a38c33053e 0x118c6ef800b0fe6) (w 0x18646ea89ba9867 0xe141c0866904fa 0x6b4316834f0cea 0x375606987a10f5a)) (q (w 0x1434619839f1102 0x377c6ec85030a26 0x13dc231800b1b56 0x26d433a8d48873f) (w 0x35e24dac7630f26 0xa7c6494c338b4a 0x1e7a6a4c1b51927 0x26d26bcc8811962))) (q (q (w 0x118c3c981b11312 0x36ae2c6882e9313 0x31c61989890362 0x378e06389891326) (w 0xe141c3831d0695 0xc5c1a58380863b 0xc7618e827d050a 0x1e1a6f1cde31101)) (q (w 0xf840da8a031926 0x1e4c3c28acf090a 0x37ae3f984630ec6 0xe141c383210695) (w 0x1dcc6db882f0522 0x36ce6d98a509bdb 0x37ac0d28cb11101 0x144c28684f71bc6)))) (q (q (q (w 0x35e26f1c39f0a06 0xe7c6f188310362 0x23844c94d798a06 0x35e44408789018e) (w 0x20e21cfc39f0a06 0x209a6bcc0c7183a 0x37ae0638de3983a 0x2b34124863b14f9)) (q (w 0xfa410d86550bd2 0xac519872707f2 0xadc23184831576 0x2b3445b8d78959b) (w 0x37ac289850d0cea 0x307441d4acd8016 0xe7c5668c1d818e 0x2b3644085030016))) (q (q (w 0x90c31d84011aed 0xc144dd86530caa 0x37ae2c4875c9af3 0x35e41358d310705) (w 0x120c289850d017e 0x1d1c33a81ad1bd6 0x1fcc3a187550ea6 0x118c6ec85030016)) (q (w 0x359205fc39f159a 0x35e2698c01d0032 0xd2a6bcc3050db2 0x37ae1c08387050a) (w 0x106c2c487b71af2 0x19d40d68483179e 0x1e943d687af0eca 0x140c05f8dd501a6))))) (q (q (q (q (w 0x3764005839f09ee 0x2fe4408463159a 0x262627b85031311 0x19cc2818bcb0f25) (w 0x2e72566c1a509ee 0xc141c1826b07d2 0x324c6478871108e 0x19d45018787053e)) (q (w 0x2b343ce85030f26 0x26243c280cd034a 0x1e7c24284830056 0x1fcc1cf84630ec6) (w 0x31943bb43e9817e 0x1e9a423c1c1037a 0x6944c949898736 0x2fc1f480c7159b))) (q (q (w 0x182418287a6817f 0xfa60eb862517d2 0x4400b81bf1ae5 0x2202304c01b0382) (w 0x2fe1cf889b017e 0xe7e009801d0e01 0x1e9e1a588b10709 0xe1c1c083491161)) (q (w 0x1e84069874897d3 0x89c158891098cb 0x3522488c62d005e 0x2b4c63c4d4988c6) (w 0x35e604480409ae7 0x19526eac5590399 0x37de3d08dd9861e 0x37e634780490949)))) (q (q (q (w 0xafa1f4c3e90f89 0x24cc3a34dfb8bf6 0x37f60d087409267 0x32c0848df91a19) (w 0x45406b4df988c6 0x37e43a4832f1bff 0x144c3f983e10d46 0x2fc15b84830056)) (q (w 0x1bb2701c88108c6 0x2b44668890b1026 0x204e23184a519fa 0x1f32485c50d1c05) (w 0x1e1c1f48c330b1a 0x120c1cd8881018e 0x1a8c6ff4e0388c6 0x1e72351c3e1065e))) (q (q (w 0xb826aecc331aba 0x1a740278689065a 0x1bd206bc0d719c6 0xcb42a9856b0d8a) (w 0x2d408a8cdf0c06 0x33f408e84a501ae 0x144c35184c31bca 0x2fc5688e0301af)) (q (w 0x120c01582b70fe6 0x47609c888108c6 0x246c08a8def0949 0x154e1f0832f0236) (w 0x1fb208ec11d1215 0xfa4351c21b0bf6 0x120c1ce839b018e 0x1a8c3c343e988c6)))))))))) (q (q (q (q (q (w 0x220405f811d07d2 0x13c53386ec823b 0x204c0a2835f05c2 0x154c26186d919fa) (w 0x15bc2bf87c686bf 0x316c3e2841b083e 0x17ec2fb82bf0ab2 0x37dc18786530db2)) (q (w 0x12143f987870f42 0x118c05f811d0906 0xafc2ac887087d3 0xa7c6ec830f191e) (w 0x120c24280cd1926 0x43c1af455388c6 0x1d1c28980cb179e 0x118c24284830056))) (q (q (w 0x4e406b435f817e 0x1fcc1f4855306be 0x118c24284830056 0x35e05f811d15a2) (w 0x35c20086a31bed 0x118c05f811d0906 0x21c4115836481af 0xc34361411d857e)) (q (w 0x16343ae435f860e 0xfa663787551866 0x144c2a9cdf907c1 0xac55d80bf0d47) (w 0x1bd644084630906 0x19c42df85e91071 0xb240e78bb71a4e 0x195431a862d060a)))) (q (q (q (w 0x86c423883b104e 0x1bd41ce83f90802 0x13dc0058c6f07d2 0x120c44080c70a06) (w 0xfa606b82ab08c6 0x28440ee8a431005 0x69c6ae879518ce 0x13dc3b1879f0f26)) (q (w 0xaac44080c70a06 0x69c4c946f581ae 0x1bd42818dab1027 0x22040638c3307d2) (w 0x1bd42898d5a8deb 0x1bd644084630906 0xb3431288130f29 0x100432a83051416))) (q (q (w 0x140c1f486f5073a 0x120c44080c705aa 0x143406b82ab08c6 0x1d4c06987ac81af) (w 0x37641878df287d3 0x1bd649987470bf6 0xac55d839d0d46 0x35c05f88810906)) (q (w 0x15fc3ab46a388c6 0x106c20f856f10e3 0x1d1c3aa85f718b6 0x120c55d88811266) (w 0x2c06b8463017e 0x4345ce490b8d46 0x32c2a9841b094a 0x120c0158abb1216))))) (q (q (w 0x1a8c05f888108c6 0x1a4c584806a9217 0x1a1433f8d0d0d82 0x32c2bf87b10782) (w 0x1ebc1888c6d0e8e 0x10046ec86550e8e 0x2b4455d86a31216 0x220423184830056)) (w 0x143400580d7017e 0xa1b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,92369177993301),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(23,77076031587433920668647574),(24,990909029970133125),(28,8117454704923626340485),(43,119989023840511190087385094),(45,13825794191),(85,7674638263316085088398),(95,38085074455496993402429504),(97,1026920230843105380),(107,54708542394502338440781909),(138,47832917008403),(142,2028404388097684947838993942331398),(153,117659959230615),(154,118209782243481),(155,963869838073323654),(185,869294245697290303),(218,15089819494550180372486),(219,1324114368627269638),(220,163425616602537183589726994436),(221,14647012062339038109700),(229,1315079681447600132),(230,1315106069726666756),(241,810742502202318980),(242,1026915284316102788),(243,1026919682631049348),(247,1324087980348203014),(248,1751951388109856789),(252,1040432131183132807),(253,105014636109975),(254,1035923583082487942),(257,4685981961960171290686),(259,1108003719927357575),(265,1769972931565568044),(269,67076048461901),(272,508942496181723153),(274,28413151353713248478363669),(275,102266259734690),(296,30239925592079),(303,1107986125795221654),(307,1108016912255041711),(333,14966317121),(340,1459221259950268420),(356,103366241058964),(361,12148121733),(365,572008833883758630),(370,104465886920854),(374,1107989974220185750),(383,66498963782546636447826053),(394,490943490231140372),(395,869298644079460514),(397,103915996954786),(398,77380661164108104280064160),(413,17614339972785212019921104479910543366),(421,1148524020670759074),(425,1148522920622260386),(427,47833118089236),(431,14905446628856040955950),(432,14905541226988472623148),(439,314473646016356425058098823212),(440,1012666085185398941849200246788),(441,53332488618001),(452,80273342496835),(456,1182075623922992485177106525844959055028043780),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,15436906723),(463,981897982156013702),(465,1459212463857246212),(466,1468220762757849094),(468,1031448024155627655),(477,1026937276964839556),(481,1468229558850871302),(482,13503584177088541343790),(488,999917328669024391),(489,8523395679379461947524),(490,1035945575865442438),(496,15053020595190753755202),(498,923326993851793540),(500,8264952076524132671509),(501,932334193106534532),(503,7248248891),(504,986377388634980484),(505,14757877189211370979346),(506,119860593524899),(517,108313439240333),(542,53331481591825),(545,135802303979684),(566,13503584176538181550126),(572,1126021967399051411),(575,8523702366),(585,120960574849172),(589,34088551882774),(599,122060220711062),(602,123709488226454),(607,441403896880578610),(616,122608030015634),(642,572024229798355023),(646,45943830202296276924162133),(652,32040297616812779986280454),(678,815235655193903188),(679,1144046262788145326),(681,144294679154210597713272527768425559400452),(682,4501496501875354517541),(712,67627347927078),(717,53332152950839),(718,1841981044291584004),(719,262473816915562198746639048724),(720,106114214731926),(729,13429734148748914294828),(732,73752924623204367514050724),(733,131957302001836),(734,131957301805228),(743,13503521126143398363182),(744,9371635123209427206198),(745,864795044452089920),(746,9445881521099398504670),(748,77078097884006443927306402),(750,99516540985494),(751,1080995317645164718),(752,105015844151461),(761,1652879341253935148),(772,140200685887542),(788,69825297244231),(802,139654822838458),(803,4021845122763840856114),(821,1153061708313116862),(822,125355601207437),(831,1751936540138848260),(832,69822679662617),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,508962289740324932),(843,3252489),(844,6174761020),(845,3318029),(847,25389877416323669033009156),(848,3318037),(850,8855126288044705611828),(852,3219749),(853,3252517),(854,3285285),(856,3350821),(858,3252519),(859,3285287),(861,106113140965524),(862,14646976032994075500562),(863,69824827506767),(864,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(870,14352044320389790793794),(871,14499618272979467206722),(872,2150158273189152981948456065581074),(873,12818833495),(874,6752310062980900307046),(876,6107603004),(877,9408695262138332397718),(878,51682885672985),(879,3252549),(880,3318085),(883,3252551),(884,3285319),(885,3318087),(886,30830486412040401280090116),(887,14942340130748496445506),(888,1004372544080191591),(889,14610298737421724516418),(890,54407270147770865095811096),(891,222108194734179),(892,3318097),(893,18777597050402363529304283675741339692),(894,8523710524),(895,80273342496875),(896,92368775725188),(897,1026900988382969956),(900,954843394345042004),(901,99517144965270),(902,864771401797632064),(903,1143994578694602878),(904,1080944183911415920),(905,1643872141999194156),(908,963850593599782998),(911,819735405523927094),(912,1035908187637710950),(913,684627416702812184),(915,4169455102501000355844),(920,1008886589873487968),(926,6752183940748373975134),(934,810728206269186100),(941,56631426015279),(944,62129789706317),(950,69521167673649411661299865),(954,869295345141883030),(958,125908847075461),(959,69824827367449),(966,7084373967159050666048),(973,549501283724959829),(979,633902376256396109910159671456),(986,572024230267854903),(990,1031441423663267900),(997,67076987822125),(1001,2251609936497483573855380341899308),(1008,123314344729317302069723202),(1012,7268841412844082880644),(1014,47833118335026),(1016,7896026202802442272901),(1017,67),(1018,1148541615004549255),(1019,69824827285557),(1021,53332153114679),(1022,32989040254996),(1023,1031423831812767891),(1025,9408663734191759048854),(1027,69823350931488),(1033,123706400776340),(1040,21103401202440462021043841292199944210),(1046,1013431426019229760),(1051,83021651173426),(1055,9408924968812025708704),(1059,99516742271076),(1061,436899746759057433),(1063,35738154885152),(1064,463924093772251215),(1065,103366241099909),(1066,8523595838),(1067,8523595831),(1068,51682885672982),(1069,779213455983067284),(1070,5704917069),(1071,69825297276990),(1072,9408852908468268966048),(1073,53332152991769),(1074,382838957635182617),(1075,382838957366747161),(1076,1098984424098644116),(1077,1148536116574019782),(1078,8523620407),(1079,53332622811168),(1080,1031417233601773592),(1081,391843406298685460),(1082,35738289143825),(1083,1153061708313116883),(1084,67624126308374),(1085,572008833883758614),(1086,51682885394454),(1087,47832917008437),(1088,50583374045204),(1089,1148539965200285846),(1090,8523579452),(1091,5839020087),(1092,69824827531319),(1093,135802303979668),(1094,1098995421160833157),(1095,117112082702469),(1096,60480052568134),(1097,13540387581146570522690),(1098,1153054010859307228),(1099,9408852909568585900192),(1100,54432134520902),(1101,12885721152),(1102,12885737536),(1103,10201382936),(1104,127008023134358),(1105,8523726942),(1106,69826371108947),(1107,1099002018432434381),(1108,8523726910),(1109,869299194305052825),(1110,959350843336884357),(1111,69825297129527),(1112,869296994543542434),(1113,30240126828564),(1114,120960574922900),(1115,9445818456957498335401),(1116,262470492037476332793191841836),(1117,968374537145360519),(1118,134153036538003),(1119,1098995419684708499),(1120,9445818439365111021737),(1121,968383332164452484),(1122,846776247359185044),(1123,1107986125593690175),(1124,810736453880905780),(1125,990910129817165977),(1126,959359089875525766),(1127,1148524020133937302),(1128,855784545856962695),(1129,84122639433780),(1130,572019281996005438),(1131,1098981675453816980),(1132,1098984424098644121),(1133,14295867539),(1134,855784546259771542),(1135,7895931627206777421888),(1136,88520954478656),(1137,1013394038865428616),(1138,69825498669118),(1139,116010759012502),(1140,1148518522240155798),(1141,46733808001044),(1142,9445818439365110866080),(1143,572008835561537558),(1144,106115020038280),(1145,118208439959606),(1146,936832844864536709),(1147,14295867540),(1148,720660063086346385),(1149,14832607354),(1150,35738154885168),(1151,87971198992517),(1152,6510272579),(1153,2271904730338006202848682145497134),(1154,69823350833184),(1155,69825498456112),(1156,262473514684107295087332081684),(1158,9002970490152766570589),(1159,32989040255012),(1160,347129556975131640576322072719664191127704),(1161,62129185456164),(1162,572010484829143110),(1163,463901001477644326),(1164,34088551882790),(1165,47833118335014),(1166,53881573171255),(1167,8523710556),(1168,68916889100672946746425492),(1169,17614238560735380151424584671998345233),(1170,9445818439364641046688),(1171,4685909894469454929945),(1172,1080989267109191734),(1173,1148555905367113890),(1174,8855450585157538005104),(1175,508960090515308561),(1176,117110941622422),(1178,67076383940677),(1179,1098981675453816996),(1180,15369306214),(1181,105011884277870),(1182,8412706195644597207193),(1183,7121298999746523037841),(1184,15905800284),(1185,9003042535651304448173),(1186,67623992074260),(1187,414377899324776473),(1188,7084360464602545954841),(1189,9408965512754617892927),(1190,59379802611732),(1191,67627213692996),(1192,69521019978091384634785926),(1193,6174695484),(1194,50583239688252),(1195,9408947493954839863391),(1196,30238717452308),(1197,1098977826827509908),(1198,382835108740366361),(1199,7248289851),(1200,69825297104947),(1201,508966136890007569),(1202,30239925518361),(1203,9224227824150620070042),(1204,35737819201561),(1205,30240126844950),(1206,139652338819167),(1207,391851654179504150),(1208,67077793423452),(1209,238708374114467845),(1210,1108003719927218271),(1211,1108003719926767639),(1212,53332153073696),(1213,50581561843732),(1214,9261089781600605954142),(1215,1144031964371361887),(1216,75566940623001156706558099),(1217,2048766033420227578026672261546020),(1218,35737819324454),(1219,84122572750881),(1220,73752924623181820545507388),(1221,1108007568553975958),(1222,67077793030189),(1223,53199193175658590463164552),(1224,87971199090833),(1225,92919471218836),(1226,53332622934081),(1227,69825498677280),(1228,120960574455877),(1229,1098996520874180756),(1230,69827176357953),(1231,59380406312996),(1232,117658684162199),(1233,60480052420678),(1234,572024230469492830),(1235,69521647356557570065367176),(1236,117657945956485),(1237,633897844481704544924962390160),(1238,9076811512392852299974),(1239,9076667379610442629270),(1240,1108009218089869510),(1241,118210789040275),(1242,5172564152645967941401853423681632),(1243,77380661420849020926615742),(1244,9408965501208202059959),(1245,106115557081250),(1246,60480052568102),(1247,9445746381770133455010),(1248,1107994922022486151),(1249,815232903663026213),(1250,314470321470415540720478142508),(1251,7181320242),(1252,14942340133497879494722),(1253,8855473082259450224692),(1254,91819959591047),(1255,572019281996062758),(1256,9002826357370088792197),(1257,8523538487),(1258,9408924951217087725728),(1259,9445602261084499361952),(1260,67627347927110),(1261,1153045214430601376),(1262,9445602261084432236694),(1263,9445818456958974943392),(1264,1153045214363574432),(1265,10738671749),(1266,67077793423420),(1267,9076870067985174544455),(1268,87971199107205),(1269,117107921231941),(1270,77380513828852892863684768),(1271,77380144655277889642840224),(1272,77378373745326065200660625),(1273,1148524020133937318),(1274,604181237950603191448037507108),(1275,8855473099851636269140),(1276,8523538494),(1277,968391031027835033),(1278,15301697604),(1279,69824827531286),(1280,8781690634858913120422),(1281,9408852893623184015513),(1282,1013430327111630998),(1283,1148541614467629206),(1284,72846082535909922618753184),(1286,77380661380287484403196064),(1287,1144019871287713966),(1288,1031423832416747653),(1289,1108003720128938134),(1290,628947897897755379059177734292),(1291,1148541614467727510),(1292,117659959222405),(1293,62129655373895),(1294,572019282331623472),(1295,9408965512753543241791),(1296,9002970490149545255045),(1297,9408663735841026490518),(1298,56631627399206),(1299,1148524020133961878),(1300,9408924972108614082722),(1301,117110136438931),(1302,8523538497),(1303,114362363740231),(1304,77380661402821421431185430),(1305,262473514794756239832709087236),(1306,139650191073343),(1307,47833118335029),(1308,508942496181780497),(1309,959366238378991749),(1310,63777589254200074196631684),(1311,1148550411231920335),(1312,7859263343234412232836),(1313,824251101054427268),(1314,6752319063033396625460),(1315,9445881489758954578080),(1316,98410451886102),(1317,1098981675319574661),(1318,1747442840008957956),(1319,68916889132202542184530068),(1320,59380406648868),(1321,262468981064678267941168398340),(1322,382843355748802580),(1323,869296994543485073),(1324,76774722469722402436710526),(1325,8523702364),(1326,123314603042287727034376258),(1327,7822234720708013883476),(1328,508967237811044429),(1329,53332488708128),(1330,69825297047577),(1332,7584178224),(1333,490942942623146004),(1334,5192928275964061815782284467576980),(1335,34088551653395),(1336,123314529255310332684501058),(1337,572010485097603104),(1338,8523595835),(1339,53332421550112),(1340,46731391868947),(1341,391851654649405465),(1342,32038895677780574549164076),(1343,1026918033095172228),(1344,69826371133495),(1345,959366236432547907),(1346,120960709206197),(1347,140202162667727),(1348,69826572509251),(1349,572019281996062790),(1350,981897982156210240),(1351,67793203913522074354191896891502108695),(1352,936845490254913669),(1353,508960090381459488),(1354,572019281391763503),(1355,9371972879435973804068),(1356,4501446957881608413234),(1357,34088551858201),(1358,62129185767492),(1359,15301746755),(1360,53332018855968),(1361,876604),(1362,69826572492860),(1363,5172633493307947733169020014526626),(1364,3984911086274843361324),(1365,72543814187520866819375264),(1366,508962289740324900),(1367,17614096554156082120664081284723015724),(1368,69825297096763),(1369,876636),(1370,6174507067),(1371,9408965508355497582782),(1372,69827176046639),(1373,6174711875),(1374,69825296998447),(1375,277330608654923736974124138512),(1376,127008492937429),(1377,3099395315889445421062),(1378,7181475876),(1379,554664237631922937587929890868),(1380,56629546868774),(1381,30239858483222),(1382,106114214731924),(1383,6778691661),(1384,6174548027),(1385,56631425687559),(1386,56631627227183),(1387,59380540940324),(1388,262473817100029646078455365636),(1389,1148522920622260288),(1390,463924644199129120),(1391,30238717452296),(1392,18777495598732707710884520403124232236),(1393,59380540940356),(1394,14610298739071461736514),(1395,3431436709216217350150),(1396,3959857188),(1397,56631627014151),(1398,572024229395554336),(1399,6778396717),(1400,69823350923296),(1401,4021845122763840700453),(1402,59380406452284),(1403,9002898420463094104198),(1404,4362559520),(1405,127008023158934),(1406,8523620414),(1407,968378385771700374),(1408,14966317118),(1409,1783483730917580844),(1410,118207567093831),(1411,55531042119757),(1412,4362461201),(1413,7181475908),(1414,132504036868160),(1415,8043748802220791185540),(1416,2271899778577775274351287710793772),(1417,15053047628335000698926),(1418,571992890025566240),(1419,981902380337037398),(1420,118211594346631),(1421,959381083598143624),(1422,67077793497165),(1423,1098995419684724917),(1424,117110941868213),(1425,53332488609824),(1426,119688342092277903713206338),(1427,53332622876704),(1428,105560633278528),(1429,134153036538019),(1430,1130537659036631188),(1431,1153027620096835729),(1432,106115020128404),(1433,1080983771162443888),(1434,1010193228122421060965725913120),(1435,486444291670548557),(1436,604181237950603219490953248902),(1437,7248511067),(1438,62126769414176),(1439,633902378359595187678180262094),(1440,936857587298787463),(1441,122060220588167),(1442,954847243642388564),(1443,959366238379032738),(1444,1842000837849948164),(1445,99516809379901),(1446,3800484178484821090336),(1447,35737819299865),(1448,1468220762757849127),(1449,33853944789819434383802372),(1450,463906499438460975),(1451,463901001544548359),(1452,144296838723706290810476723457673614475268),(1453,56631426162767),(1454,292766964148019217),(1455,53331683303456),(1456,9076653868811560542377),(1457,140202431144134),(1458,10773353456489376153604),(1459,454914145603756037),(1460,67077457584181),(1461,119859250946199),(1462,90717293437029),(1463,1153045214564835488),(1464,69826572509278),(1465,113261375840399),(1466,756688859836784772),(1467,6678478047391455035524),(1468,99516540985477),(1469,62129185521724),(1470,968374535937269908),(1471,4501275802401721557015),(1472,508962287794004021),(1473,9076798001593969991833),(1474,53332153090070),(1475,87971199066245),(1476,9076766467048917483670),(1477,968382783818088601),(1478,508966138030718993),(1479,7785255666367503343748),(1480,572019281996030017),(1481,1031445275242807444),(1482,1260136400224025753728053108804600303204999200),(1483,247613700556306142509884555268),(1484,51682885673015),(1485,87971199090823),(1486,30225949706249592599789572),(1487,53332488675408),(1488,959370086871089300),(1489,824257149374873732),(1490,869299193499721888),(1491,92368641204257),(1492,92369245610118),(1493,53332153073729),(1494,99517077823622),(1495,74357424264358147099312296),(1496,53332622934041),(1497,572019281391935567),(1498,125908847091925),(1499,77380661294713593589498018),(1500,139649251811423),(1501,90716957876316),(1502,1099004217925476562),(1503,69824827531289),(1504,1035925232349929606),(1505,125906363785389),(1506,125906229543045),(1507,53332421566496),(1508,50581897322528),(1509,1153054010859307168),(1510,52232909922324),(1511,391858252256043033),(1512,77378373745324965554774164),(1513,1098999269653364869),(1514,92919471218821),(1515,6510256195),(1516,436884899660742676),(1517,62128917299217),(1518,1153045214363123867),(1519,14765695109),(1520,7248584771),(1521,77077913344508114605703313),(1522,9408852908469007302810),(1523,83017490423861),(1524,77378373745326065670439072),(1525,1013430876867518624),(1526,5839020054),(1527,125908377288852),(1528,7248511027),(1529,92919001432212),(1530,9408852908469007327386),(1531,508960090381090833),(1532,105007051849753),(1533,125908511531156),(1534,9445746397715132317841),(1535,1108003719927685270),(1536,34088551882777),(1537,1098995421161300116),(1538,35738289086496),(1539,2988516668874395099151),(1540,131398552535110),(1541,69822679785497),(1542,1108007568553951367),(1543,53330676473904),(1544,135252682399907),(1545,572019281996030039),(1546,14966317111),(1547,1013431976714674336),(1548,9445881516150522306720),(1549,69826572509246),(1550,76773910803985854223908885),(1551,8302025731202339782804),(1552,35738289143833),(1553,35738154885145),(1554,9003042531802678108308),(1555,125908847075476),(1556,1031445275242569881),(1557,968373436022988947),(1558,1098999269652856979),(1559,125908376821907),(1560,8523374642),(1561,815232903998644316),(1562,936857587298803845),(1563,67077793128493),(1564,571992890495377430),(1565,1108007568822427783),(1566,122602056810521),(1567,127008022667411),(1568,83017289097266),(1569,53332488675353),(1570,990898033041555609),(1571,53330676531260),(1572,1108007568822427798),(1573,87971199107207),(1574,100616052613255),(1575,7932955736241568268438),(1576,13503584177088541343783),(1577,1148524020133838998),(1578,9076798001592627814550),(1579,1040432131183288470),(1580,959366238378950809),(1581,17614299407965400106087485633599021077),(1582,1144037465621381325),(1583,508942496047562769),(1584,999917329071923353),(1585,1040449725516931225),(1586,6715425574331791884309),(1588,92919471218838),(1589,2150170653798582344836374688079878),(1591,1031424932129874068),(1592,423386197419933718),(1593,125908847075538),(1594,1040435979809603750),(1595,15053034108739421585474),(1596,10847149439983603335174),(1597,69823350931481),(1598,53332018757692),(1599,981897982155882520),(1600,123709689569415),(1601,423386197889835030),(1602,423386197889835033),(1603,20272877106370138091793196425368715270),(1604,1080985420899663984),(1605,67076383744045),(1606,9408852905718818726041),(1607,50581092057133),(1608,131957436235919),(1610,436884902144024601),(1611,1031423832416788613),(1612,9076667379610442653865),(1613,572024230469492833),(1614,9076766473646994022553),(1615,14832099388),(1616,72846082459332233862955144),(1617,572017632124526614),(1618,7932924198398115102855),(1619,69826371133527),(1620,53332153114644),(1621,959372835650085017),(1622,53332622835737),(1623,1107989974488637606),(1624,92919471218709),(1625,83019638169685),(1626,4564091872695892275754798525710360),(1627,508960089911697440),(1628,761196308224721044),(1629,1153045214430617760),(1630,122609573044256),(1631,9039940542241757790361),(1632,436895897126084628),(1633,9445881507354093740192),(1634,761196308224704645),(1635,1098996520873787525),(1636,123706870472837),(1637,64987068539191157731655734),(1638,123314344747336099095494722),(1639,454892702778163205),(1640,391843405828792327),(1641,391843405828882440),(1642,1324087980348203017),(1643,423386199231766547),(1644,2576140873485902440565880637571116),(1645,508962289807368260),(1646,9408839397120100843670),(1647,47832447107091),(1648,67075914219597),(1650,968373436425642131),(1651,1013416029299310728),(1652,54432134520854),(1653,3984951635166512840726),(1654,62129320009764),(1655,1144031959606591520),(1656,67706598095883976588689504),(1657,62129185521700),(1658,508962289807294500),(1659,62127776063527),(1660,8264965587876461969504),(1661,9408879915220948369577),(1662,67076383842349),(1663,127008694296791),(1664,69826371084375),(1665,69826371051545),(1666,50033618206745),(1667,572017629976780822),(1668,68010268644528307246350356),(1669,2576128491667288936085707345477676),(1670,47833118089224),(1671,959359089606967428),(1672,30830043577577798159613956),(1673,1144037465621504206),(1674,8523620417),(1675,262463237744553761983627837444),(1676,1747451633954234372),(1677,17614096554156082120668583234478915601),(1678,152464114477142015958780054190553332850734),(1679,262473514794756239832709087239),(1680,8523595841),(1681,2150158272886700134584118252052486),(1682,2435051291319650533380),(1683,631424986976139917556459077794),(1684,32038674285319895036256262),(1685,1008926177124515936),(1686,262470492037476332790507159556),(1687,495452587550883862),(1688,981897982156111924),(1689,572013781216305199),(1690,122060220588179),(1691,9445746396615688069273),(1692,8191322730618124664967),(1693,968389931113570457),(1694,262472305979671137239970709570),(1695,2576128491062752248309297376059445),(1696,572024230469533775),(1697,3984951620871116988437),(1698,7121258459652959781012),(1699,13503521126143398363185),(1700,123615875171906914477318165),(1701,53332622876737),(1702,120960574496901),(1703,105011884204135),(1704,391847256133115929),(1705,69824827506713),(1706,32040223973969267557703684),(1707,382835107062530056),(1708,53332018872340),(1709,32040223973969267557703701),(1711,262474119257666047147430658054),(1712,135802303979653),(1713,869299194304921649),(1714,65894058146388948185825332),(1715,9076766458802244731033),(1716,1031430429688086681),(1717,81915763957782),(1718,87971199107219),(1719,87971199082632),(1720,122105418783589787358388268),(1721,10847149439983603335191),(1722,959354691828908165),(1723,2292182188181057955849465059819566),(1724,7231862348606625349765),(1725,1013427027099984005),(1726,554664239033938537583967895576),(1727,423386197419933721),(1728,4685909891719534927897),(1729,2150158270771006118244576951386156),(1730,720660063086248069),(1731,423386199232012307),(1732,1035947774888738918),(1733,572010485164728400),(1734,968391028141875336),(1735,53332622876752),(1736,968374535937269896),(1737,60150036960040899428024454),(1738,69823350833177),(1739,37178380014216030353473580),(1740,427876053151957025),(1741,35738289086512),(1742,69826371108929),(1743,55531914371117),(1744,9076798001592157913238),(1745,117108727029910),(1746,83015275585556),(1747,32038674276312695781498884),(1748,2292182188181463838263381710028846),(1750,9408879915220948394153),(1751,1107989974220185766),(1752,936857587298934929),(1753,486444291267665941),(1754,15089914069593136472110),(1755,1157565304919687264),(1756,1108020211259728038),(1757,436895897461628953),(1758,2150158270771006118245676865765422),(1759,262470492037476332793661726766),(1760,436884902143983641),(1761,5192928275058142236841507311394968),(1762,97311141642272),(1763,7248502869),(1764,35737685065760),(1765,144296838723706290810587421937615168020501),(1766,9003074083391570214949),(1767,139649319157872),(1768,122407539720160235898421252),(1769,69823350874137),(1770,10773389469341865779204),(1771,6107603012),(1772,59379802447925),(1773,47830903496724),(1774,382843355748802585),(1775,58035080853966462424596544),(1776,1013431976714305681),(1777,67706967156876136890007648),(1778,7248535643),(1779,3468402264857574121497),(1780,53332622876697),(1781,77380661164111952570761376),(1782,77077286011065279320031328),(1784,7248240693),(1786,2150158270771006118243477641109550),(1788,1012661249408261448893869498372),(1789,67623992074276),(1790,9371594577066536214561),(1792,62126769553453)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720568,get4 s2720568 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720568 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1564351cdfb0ca5 0x24ce6ec830f1217 0x204c3d64a0b8f0a 0x24ce505893314cf) (w 0x106c20f856f1271 0x194c36c85f718b6 0x1e546ec830f0802 0x14344998abb0f0a)) (q (w 0x31c231848301ae 0x1b6605f85031102 0x220406380d714cd 0x1b6628686d90a06) (w 0x73435786e10551 0x17ec64782bf1417 0x376418784010ca6 0x35c28689330db2))) (q (q (w 0x220406384830056 0x2fe28180bf08c6 0x35e0e081bd059d 0x1eda286c54b0abd) (w 0x56236cc75d01a6 0x118c5e7493380fe 0xd5c068855294cf 0x1fcc2a9c0bf0976)) (q (w 0x6b418e4abb8a26 0x2aec3dd831d8cea 0x2c3a487c30ece 0x344668868e9577) (w 0x46c439814514f2 0x3442cf890898b7 0x454170804f0d0a 0x46c5338c5b030a)))) (q (q (q (w 0x9cc18488b88b3f 0xcbc1b5836704da 0x6b40d5874b0e4a 0x37aa62dc7f3031a) (w 0x1d2c633c31f0cea 0x19342f54c6d8e86 0x22e4565824f06ca 0x246c70082a51927)) (q (w 0x32d4636832f0fda 0x46c2cf875318b6 0x2c26a84f71576 0x1fcc28983e10de6) (w 0x140c05f84bb09c6 0x26d64da87889577 0xd9c58483110d85 0xa9462dc4e31392))) (q (q (w 0x68c19787370fda 0xcea636c18d11c2 0x1cc40e2804315ae 0x37b406082c90b4a) (w 0x3ac622831f1bc6 0x316e0ca8c5a8677 0xa9462d89330e6d 0xcec3ec832f0fda)) (q (w 0x31b40a98a1909c6 0x1354231849d01d6 0x1e4c28987f30976 0x140c05f87c30236) (w 0x3ac409433b9576 0x324a499c7871027 0x1ca45f1879d1c02 0x246c3f682a518b6))))) (q (q (q (q (w 0x12ec26a84f7065e 0x26d408d84e30a26 0x246e27b80eb034e 0x264a4dac1c519e5) (w 0x69c281891b01d6 0x1fcc55d833b1266 0x2db46f1433b817e 0x7d409880bb1662)) (q (w 0x289c6d689f31052 0xaac16a87d9158e 0xd5c0688df89237 0x138c28983e11236) (w 0x2fc25d84f7093a 0x1d4c3c987ef0676 0x33e4511491b8a06 0x35f43b981cf03aa))) (q (q (w 0x13dc3c9891b0272 0x246e19d82d50a06 0x2de4499ca4302a5 0x24865e189209433) (w 0x2c07581a71431 0xd4c55389109577 0x235c1648607039e 0x2d82488c62d0556)) (q (w 0xc8c2e98aa786a6 0x174e3b4862d0556 0x1f7403481cb15ad 0x1f8c2d28585027e) (w 0x2f0c10487db0512 0x14c56d8229039e 0x1c340fa82eb05ce 0x214c48880c701c6)))) (q (q (q (w 0x1da4084872f0ba6 0x18b4155849d0e96 0x2a9c18d413f831a 0x18b415589110646) (w 0x6fc4d082ea8513 0x4fc3558ae49223 0x13dc05f8abb0fa2 0x6b40d5833b0a26)) (q (w 0x3714104413f9236 0xb9c1928353039e 0x244409881f500a6 0xbac4d0c2ab0c5a) (w 0x4fc1ab872303ea 0xa2406380e301ea 0x246c48884f71576 0x127419d82ab0c5a))) (q (q (w 0x19d46e1413f831a 0xb9c0fa870c8513 0x8f451183530182 0xaac0bc81750592) (w 0x1572553c8530c5a 0x17ac0e58d5f0ad2 0x1f6c13585a50742 0x8a40e78bc30412)) (q (w 0xbac173805315b6 0x121c386804303ea 0x129455380c701c6 0x1f8c4e488530d5e) (w 0x1d2c3e881090ba6 0xaac316891108c6 0x2aec144813f107e 0x12ec271833b0a26)))))) (q (q (q (q (q (w 0x13dc05f84d51236 0xc6c4624289893a 0x5d22e9c35506a6 0x7cc098831b0182) (w 0x174c17682e703ea 0x20fe155862d1222 0xa1c4d081950e49 0x14c1a981cf0412)) (q (w 0x1c8c0fa82eb05ce 0x31c07180f506ae 0x244409f8289107e 0x2aec31682ab093a) (w 0x2fc26a833b1236 0xa260fa88e8827f 0xcec55d8813027d 0x167c1f0413f9236))) (q (q (w 0x2fc25d84e315ca 0x1d1c19dca670836 0x1e9a2cfc13f0f4a 0x19d46f583190642) (w 0x1e9e4c987848633 0x316c395483f834e 0xcbc3f6845b054a 0x1e9426a84f70a7e)) (q (w 0x2fc26f87ad034e 0x1d943c283190f46 0x137c3d6859f034e 0x1eb22cfc13f017e) (w 0x19c0a247ed8a06 0x344065868f118b 0x4241ab83e11223 0x6b439587a30a26)))) (q (q (q (w 0x246e3d2818d0356 0xc643d185130aa5 0x1e9425d87471236 0x140c3d687650f0a) (w 0x246e09f80bf09c6 0x4fc28187ad107e 0x1d340378156907f 0x69c06e80e9148a)) (q (w 0x1e1448d883f1343 0x140c3d6859f0f42 0x124035413f827e 0x12940a1818f0742) (w 0x1a5c08481411212 0x167e231848715ca 0x1d4c1f4883f8a26 0x137c3f7813f056e))) (q (q (w 0xca445c4909817e 0xdb41b3826d04e6 0x144c39b891b861e 0x1fbc0c681a311c2) (w 0xcfc1898d8294cf 0xf846a4887f0ffa 0x234609288d0954f 0x1e4c5ea8cf102a5)) (q (w 0x37407487309577 0xd3c4688abb158f 0x299c3f78aa70f86 0x12ec09f84e31212) (w 0x144c05f84df0f26 0x209c5bd882e9213 0xf04414857f0b06 0x12040da8119094a))))) (q (q (q (q (w 0x137c3c987ef08c6 0x1a142ac8d1e94cf 0x17ec151802d0ca2 0x299c24382c1058a) (w 0x12ec2318ae507c2 0x1f6418787ef09c6 0x4fc05f84df1212 0x304418c49098a26)) (q (w 0x3462533c34f0c5a 0x194433f85590466 0xb0416285fb005a 0x34c08681031bba) (w 0x2d860d683189577 0x167a5b6c7430e96 0x2fc069810917da 0x346a2cfc513027e))) (q (q (w 0xd9c1b687250666 0x1fcc0c681ab15f2 0x12941e088709787 0x31ac5c081190eaa) (w 0x2c25d84630902 0x347c342487189c6 0x17ec151802d13ca 0x21c424382c1058a)) (q (w 0x2b941878bc3196a 0x135427b846309c6 0x144c29680bf0976 0x2c2cf8b6d0fe6) (w 0x1eea2cfc13f1212 0xc663b387870632 0x21c63b18a030f11 0xc6629688e10631)))) (q (q (q (w 0x299c5ea878d18d1 0x167c0d3831910e2 0x138c48d4bc39212 0x3784394491b832a) (w 0x1fcc289891b1962 0x246e27b84d50976 0xb432885591465 0x121c16082c50bf6)) (q (w 0x138c18785131236 0x69c3f984bb08c6 0x4fc484859f1786 0x144c553459f817e) (w 0x242627187f30976 0x4fe09f859f017e 0x120460e89b50591 0x8222cfc31f018e))) (q (q (w 0x7d402982e706ea 0x110c114870f135e 0xdc40e281cb0162 0x118c32383a115ae) (w 0x2fa442982ab100a 0x1ee40d6879f063e 0x246e3c184df1062 0x24de31281d7126d)) (q (w 0x72c2fd82310ca1 0x21342d28ad71236 0x137c41881ad1412 0x24dc41d83a10f06) (w 0x246e3cf87b9063e 0x121c48d85851085 0x2134231875f0b3e 0x2724357851307c2))))))) (q (q (q (q (q (q (w 0x20c40d687831412 0x201427184bb09be 0x1e7c3e787b9017e 0x73c4d7459f827e) (w 0x3ac2e882c91116 0x1e7c18f88530b3e 0x4fc3e787b90556 0x1abe2a58c788b3f)) (q (w 0x144c2a988130ebd 0x1e7c3dc859f0fca 0x137c41884e3100a 0x20fa2a9c13f017e) (w 0x154c40280bf01a6 0x17440ab4553827e 0x1d7c0d38bd5010a 0x137c418879f0aa6))) (q (q (w 0x1ee22a9c13f017e 0x20c43cf88131212 0xcec3af80bf09be 0x2fe09f88050aa6) (w 0x32a45938de70449 0xcee05f813f89be 0x154e01782851749 0x63407e8743069e)) (q (w 0x2c9c42c80d318ca 0x377c15b800b1952 0xcec26f82b708c6 0x2e6405f8d4b017e) (w 0x6340a9433b817e 0x220406385350b3f 0xbe1a9802e8ba3 0x174642c80fd0ba1)))) (q (q (q (w 0x68c29c84410e5d 0x137c2e8483f831a 0xcee05f833b0ba3 0x1d4a484c5d305d9) (w 0x4243a4491b96da 0x282607e8858936b 0x2422519c1090ea5 0x23a43b349098c5a)) (q (w 0xda23b3c1c1037e 0x28cc42c436995aa 0x38c07a872291d3 0x7d408485d31467) (w 0x18b415582ed05d6 0x3f43b3800b136a 0x1d1a4dac0bf10b2 0x26d605f89b50dba))) (q (q (w 0x26d2553c6390989 0x12124dac0bf1732 0x8962318139044a 0x3ac5cc89090f85) (w 0x2482484c7930ee6 0x1e1c51180eb034e 0xa22490cbf30ece 0x3ac49042898556)) (q (w 0x242408d84d501fa 0x896112885901fa 0x1e143d089a117e5 0x3f411287ad0236) (w 0x46c3e1422590b2 0xcec11289b49213 0xc3c55d4225817e 0xcec05f88e89243))))) (q (q (q (q (w 0x694563815291d3 0x1e4c3ec834f11a2 0x155c1c848d19412 0xb432584db0c06) (w 0xb0424284870942 0x234448443919166 0x2c0c1b348d190b2 0x3540a98685031a)) (q (w 0xc3c07e80c70166 0x19442ac8b969213 0x121c2fd82a3005a 0x268623182c1058a) (w 0x1f0c01782291211 0x46c07e87730fde 0x1e4c3f7830f1342 0x216423184a1009a))) (q (q (w 0x89447480bf11a2 0x42448d402f8676 0x2c05f88590676 0x376420082a88677) (w 0xadc23184830dea 0xefc2c287568deb 0x1a1437186f515ca 0x268405980d5036a)) (q (w 0x1fcc005830f1242 0x216423184a1009a 0x2ce112833b017e 0x31c18c899310e1) (w 0x2e6401780b3034e 0x2824634433b817e 0x69c18c88710deb 0xc66059802f017e)))) (q (q (q (w 0x118c18c829f0721 0xcec3f98225017e 0xd9c1398b028633 0x23e219dc19506da) (w 0x32e21c8c729034e 0x3f419d8391034e 0x33406a8685018e 0x1343f9830f1342)) (q (w 0xe4600c839e8677 0xc6442c833b0941 0x118c112802f0166 0xd24113402f817e) (w 0x2fc36e875e8167 0xaac62b4225805e 0x28240d38c688633 0x8942e888310f3e))) (q (q (w 0xdaa017c02f017e 0xb0205fc32d04de 0x4fa112c29f061e 0x6c450c413f8a02) (w 0x2c3c3813f0f26 0x14045cc413f8f0a 0x27fa09fc0c7027e 0x1e4c0d8815301fa)) (q (w 0x4fe00580c7027e 0xb240bc81dd0129 0x1144075831f127a 0x121426a8d091bc2) (w 0x2c0d88b7908c6 0x216407e8b76873f 0x6c45bc839f09ee 0x2c09f8ca90f26)))))) (q (q (q (q (q (w 0x92c0db413f8f0a 0x21c666f8115073f 0x1e22468c515005d 0x31d209fc02f027e) (w 0xc5c44548e983ee 0x1d2417282ed03e6 0xc9406381090e86 0xbc42c80fd10aa)) (q (w 0x242609f88d11732 0x191c30185690ded 0x196c55883ef05ee 0x15a46af42f78c6e) (w 0x44c41085698c06 0x196c20e838b009a 0x15a2323c4630942 0x13420e864705b2))) (q (q (w 0x121c250865b0716 0x220442c84e309b6 0xbc231863710aa 0x1d2a16cc8d11212) (w 0xb6646882d90dba 0xbc16c8bbf0e8d 0x15a633b88b685b3 0x2382059c34d0165)) (q (w 0x1bd446882d90ba2 0x28b446882d9027e 0x344347413f805e 0x172432e42d98196) (w 0x191e11982be8ba3 0x1b7632e8d4706c9 0x24922a1c44d0a85 0x2ae41b246f58cee)))) (q (q (q (w 0x8cc0168dd48def 0x20861878651058a 0x2b92440c5c90bd5 0x120c06680d50d0a) (w 0x19dc4f748b7890e 0x1d7446e81ad1376 0x16843a187530e92 0x42432885b11652)) (q (w 0x20843618b710626 0x1aac37382f70786 0x136c57284df0dde 0x86c07e83250902) (w 0x107445b82530c6e 0x1fcc250804d1146 0x35468b421b88c6 0x12146458ab1019a))) (q (q (w 0x134129821b110a 0x1fcc42c84a11146 0xbc231863710aa 0x4fa10dc8d1027e) (w 0x118c250800b0676 0xbde468821b10b2 0x54c4f480dd0e01 0xbdc3c481b1189a)) (q (w 0x216407e87870016 0x1e4a005c8d10436 0xbde10d800b09be 0x14d429981b5151d) (w 0x1e4c17b8483090a 0x1e2c09f802f0016 0x216423184a1009a 0xba005c8d10436))))) (q (q (q (q (w 0x2e005813f0fee 0x6e2017cd6314d1 0x20d4058855b0742 0xc1442989370dfe) (w 0x8442cc85930ca2 0x1f243d987f90b2e 0x20d42bf883c827f 0x6d62528ac50782)) (q (w 0x16542cc85150cb5 0x15c441e421b8016 0x165c2ca81e903ee 0x7bc2b883c285ef) (w 0x4fa0f7c6b70dd2 0x2d41ab8759024a 0x3f425281ef07e6 0xbdc4f982eb0fbe))) (q (q (w 0xf7c2cc84630c06 0x1e642cb8595041e 0xaac10d88490c5a 0x4fe00587b30f92) (w 0xbac0e580fd0369 0x41f982f70d5a 0x834231813f000a 0x86c424862d0f32)) (q (w 0x2c3d987c90556 0x20ac4098132827f 0x164c24e864f09be 0x4fc16a87b30f32) (w 0x3092099c00b0b32 0x2c2c2438835018e 0x4fc3128834827f 0x1c2c3ac413f9616)))) (q (q (q (w 0x164c327848106ae 0x1664301829d027e 0x1ecc23187990b2e 0x20aa099c1330016) (w 0x164c32784df063a 0x4cc3ef85990ef6 0x86c42487b30f32 0xc9401741338016)) (q (w 0x212437a865d108a 0x1f7c41589f3035a 0x193c182830f09be 0x16643bd85930ca2) (w 0x1f243cc82f70b2a 0x1664301829d053e 0x2c23181330b2e 0x275c13e89ba8017))) (q (q (w 0x25b4418402f97d2 0x82411c83528267 0xf6a09fc62d05ce 0x29f20dac4510756) (w 0x83612981ef846a 0x237210dcc99062d 0xaac10d431d8166 0xcee2e089d88437)) (q (w 0x25c21d5c1a906f9 0xc6c16443df929e 0x2ae444043f381d6 0x118e11585ea883b) (w 0x89a356c5fb0cb9 0xb3416482ad039e 0x15c2374c31b0d6f 0x1fde2e2870b83d6)))))))) (q (q (q (q (q (q (q (w 0x72409c5ab1aed 0x1d32410c4e909e2 0x17aa42cc9e31ade 0x121a45bc5ef0832) (w 0x24260a188d1804e 0x50237bc3350ded 0x9bc440491b8322 0x248650d8d729103)) (q (w 0x1112492c02d14a9 0x140c4ca44458342 0x26864e08394929f 0x22e2216c42d07b5) (w 0x121a4dac4e309b6 0x1c4c2d945578aae 0x27060ce8bf68e27 0xdd64588375195d))) (q (q (w 0x37aa4ecc6851605 0x26ec1c349ef9376 0x6944f749ff834a 0xd4413e838493df) (w 0x6341c3435193de 0xd460d2835093df 0x28261e083bf1a59 0x28e250cc1ed1a2d)) (q (w 0xc340e64a8f8342 0x2e3255dc2c10586 0xc9c6b84ac584f2 0x128c07e873c9653) (w 0x2db615088b88e7b 0x1bea1afc26f06bd 0x3b45a246fb8b86 0x2dde2928cdc968b)))) (q (q (q (w 0x325a5cbc2ab1475 0xffc5734b998556 0x299e0d68a6695cf 0x294a5d2c1af1bc1) (w 0x11a46824a53871e 0x2e761c58b9c977f 0x36825e1c62d1a4d 0xe343764bd58c66)) (q (w 0x1bd60d686f48ddb 0x1ba2506c6731419 0x2cac35b46e981ae 0x2ce63138b388d6f) (w 0x29b25f1c2d51995 0x164c4094a6d8cea 0x2fde2c98da89027 0x1bea504c38d1411))) (q (q (w 0x7ac48b46fb8b2a 0x25f630c897c922f 0x2382002c00510e1 0xbba41fc1a5107e) (w 0x11b2438c60f0c32 0x746b2446d8be6 0x148c3fac51d0fea 0x9d413786c4983b)) (q (w 0x315e2058178984b 0x1d7262dc51d1665 0x6a44eb4c65810a 0x31b601d849298d7) (w 0xd7e1b3835f06d5 0x322e119822b0bdd 0xb0212cc259044d 0x187463a4c938542))))) (q (q (q (q (w 0xef42df83250af6 0x128c2538ca310be 0x279c2504c978c62 0x217e330885f0b7e) (w 0x84a4f3c46b1a21 0x3444359846b138e 0x334411882f1036e 0x334c3fe824b004a)) (q (w 0xa7c4598d5105be 0x1d32657c10f0fe6 0xd044f34cb581ca 0x1fcc6428c710946) (w 0x8ac1b649e7821e 0x129a665c30d058a 0x10942bd4cdd809e 0x338e3bf87da99bf))) (q (q (w 0xfd400c801d0725 0xd9a1d9c3b90766 0x64c3d64cf1833e 0x31c466e89e699f3) (w 0xe3c48a49e7821e 0x11e400e438d871a 0x337614f8b4e922b 0x14a61f183e70a51)) (q (w 0x128a098c13105dd 0x142e28582ef88d2 0x361a06cc69d01b1 0x9e4394469d88d6) (w 0x2c4e3628b129a0b 0xb9a684c0e10e21 0x129a68dc6110c3e 0x17f44fa4d1f8236)))) (q (q (q (w 0x8641ad49f588c2 0x6c465d4d27842a 0x351e223853c9977 0x14f26a4c5df0cd5) (w 0xfd41cb4d5d88a2 0x26064c087009abf 0x1cf26b1c08107b5 0x1d9239ec9a50bf2)) (q (w 0x9d45944b2b9656 0x22426b2c36d06ce 0x21226b8c5c3077e 0x94c2e74d7388fe) (w 0x3b424945cf8cb6 0x114c22583909aef 0x361e14782089afb 0x17046804da1803e))) (q (q (w 0x36a61a286609a03 0x552684c0f11a11 0x124a6d5c4930fd2 0x3243474dad8fd2) (w 0x1bac35c4dc3819e 0x1cc03e87109b8b 0x9401385629bab 0x378e00983969bbf)) (q (w 0x129a6f3c0fb0e45 0x335a6f5c10d0782 0x6ac6f04cd788d6 0x2a2654488009bc3) (w 0x316a6f6c5150e79 0xd244b34c5b8a46 0x37be1ab874492cf 0x36be0fb86311b5d)))))) (q (q (q (q (q (w 0x15926f9c06f0e61 0x5621dcc1e10772 0x10ac2ef4df791a6 0x12dc13185791bf3) (w 0x19a4335861710e2 0x263c10442638c5a 0x2240ea83f304fe 0x9fe03f81a30022)) (q (w 0x185c2bcc5210959 0x2042438c6331372 0x2acc26a84df176a 0x20f42c28798931f) (w 0x1d640c981409bff 0x380e06380fd0252 0x22b2702cb690fbd 0x16542b748ad80f6))) (q (q (w 0x12b41de8e078b2e 0x15da704c5210c66 0x12a45ea857783d2 0x14842cb8595077a) (w 0x34c02481b88953 0x180c53c8141028a 0x4b437f80211c0e 0x6442548a0701fa)) (q (w 0x11bc4dc88110fbe 0x34d4704861708c2 0x1fe42cb82110b32 0x2e220dcc5210f92) (w 0x1e6444882f7077a 0x20d217bc6330b2a 0x2aca17bc2f7131e 0x34c408877d09aa)))) (q (q (q (w 0x36923bec1930282 0xaac50880c70326 0x1ecc095812d0dfe 0x4b437f80fd0efa) (w 0x137c329477d8256 0x28ec18288110ff3 0x380c0e287990592 0x16642c982ab15ae)) (q (w 0x207c095812d0dfe 0x124561498f906a 0x3240a28b0b1122 0x263c3d9814101a6) (w 0x3f40c9877d106a 0xf740dc882b05ee 0x212440f87c90b2a 0x11bc25641b99bfe))) (q (q (w 0x6e60dc875885ef 0x4a464684a9142d 0x2f541de85768953 0x4a42cb8595095e) (w 0x232c5b487b28aef 0x14d426a84df1022 0x165e2cc85930332 0x81c37f81a513d1)) (q (w 0x233c1728d3b0566 0x13dc2cb87df069e 0x20ac09486330aee 0x21246ff81b90952) (w 0x1eca0dcc81f0f92 0x187c4ba42079c0a 0x35cc094863305d2 0x16542cc893b0cae))))) (q (q (q (q (w 0x182c25644a98f92 0x6b401c84928aef 0x293a01cc30501ee 0x1ecc1558853178a) (w 0x50406380d3035a 0xcdc3ef80391022 0x3f409686ff030a 0xc9462a84d5060a)) (q (w 0x194452d88a30cba 0x18cc2ca85990b26 0x61c0a040399a6a 0xe43ac4597830a) (w 0x1f2440f81b90952 0xe427b847e8073 0x14246b940398372 0xe441581b90cae))) (q (q (w 0x6e606981408073 0x2262254c5070a6d 0xb7a3becb5b082e 0x41434748998376) (w 0x188249dc3e101fe 0x1cba310c1c10386 0x36e24bac191031e 0xf1c256498f8c0a)) (q (w 0x28ee28f8d469423 0x284252dc18f0281 0xd142e84a118a3e 0x2f5628f8b6e9713) (w 0x315659985811b11 0x32726a3c1350ee1 0x186c2bd4c9d8c66 0x1c026b9c62f095a)))) (q (q (q (w 0xd0c1704d89824e 0x2ff628f8bfc9b4b 0x126a2bbc6050aed 0x18ac2bc4db98686) (w 0x12cc267852a9bff 0x4ac1c944cf895e 0x8c0a0452b825a 0x2b443604e03828a)) (q (w 0x10bc04d4e059792 0x51c0228ad88137 0x1caa703cb670282 0x9c5294e098102) (w 0x51c2448485008a 0x1242b94e0b8282 0x2bac0a28573808e 0x9b41378abe95d7))) (q (q (w 0xacc09580c484db 0x2b2c1b54e0d88ee 0xa940238d169c1f 0xb741708e03028a) (w 0x12b2708ca6f1c1e 0x12b2309c6130c3e 0x1f5a709c395072e 0x10ec5304e158016)) (q (w 0x385e0e8820894c3 0xe0270cc6fb0bd1 0x51270dc1ad1376 0x1e46f94e1d8336) (w 0x387e12388b89be7 0xb12710c30f057d 0x2ef4063861b1b9a 0x194426a85a3184e))))))) (q (q (q (q (q (q (w 0x2ef61d686230ca6 0x34c26e6c3170d6d 0xfd2711c5270a4a 0x1b9c3604e2589d2) (w 0x286c11583a51c4f 0x280250ecad7143a 0x1c02500c1c3037e 0x38a600b80110036)) (q (w 0xb42712c4f11c49 0x1d944698e2b8c4e 0x6f40e08305061e 0x5c00d80110e12) (w 0x38be2c287009c5b 0x1952500c3cb1401 0x1c42718c49309aa 0x2794719c7630b1a))) (q (q (w 0xb042fd8bbd0e06 0x6c06380f30e9a 0x1c025dec0170022 0x70462c4e358b1a) (w 0x27ac32a4e37837a 0x16343c085a51702 0x1d343de87030ec6 0x1c247168bbd1c6e)) (q (w 0x6c38681bd0016 0x1ef63a180170022 0x2ef61cd85591c61 0x1d92716c58b0e01) (w 0x20400f4e3181d6 0xd9c0c6819502b2 0x5c008801b065e 0x38e60ca801e9c6f)))) (q (q (q (w 0x6f416483051c6d 0x5c008801b0e1a 0x4400d871f1c62 0x4d43a18765002e) (w 0x443de87190e86 0x305a718c0170036 0x1b2c13d4c1789e2 0x56271bc1950d97)) (q (w 0x2b404e8beb02de 0x5c22d8081015e 0x6543b9801f043a 0xcbc1b3818d0332) (w 0x1c3438c88fd04d6 0x1d0c3de8d470e3e 0x5be00d80170022 0x5ba02bc0cd00ad))) (q (q (w 0x6c3868e31061e 0x22e20b7c0170022 0x1dac2fe84650eb6 0x5c5a247bd8ef6) (w 0x1d0c566876291fb 0x351e3a188fd02de 0x214634837b0411 0x6f416e876301fa)) (q (w 0xa7c0b78743037e 0x14cc0c2853a86f7 0x29dc0be84c49c63 0x29743de863909fa) (w 0x323c3628e3110ba 0x1dcc3c084c589be 0xcfc38786750ce6 0x1dac1bd83390686))))) (q (q (q (q (w 0x351c14f816f0ef6 0xdee00b801b0022 0xa7c3bd876b0989 0x1502262c33f0672) (w 0x1dcc5ea85211c4a 0xd0c38781a5098a 0x351c005871902de 0x1d0c00b801b0022)) (q (w 0x16821bdc78106f6 0xdec16e876301fa 0x38d414f816f0e86 0xdee00b801b0022) (w 0x177c1fa84cb0cc9 0x13b422383f4898b 0x132e2a0854509ce 0xfd42d0c4ed13b5))) (q (q (w 0x19d426585230a3a 0x1e0428a8b708997 0x4d43b88e290b1a 0x5c00d80110e3e) (w 0x5bc3a186090f06 0x327a1bdc37b0f7b 0x19dc1c08541060a 0x1dcc27b87110362)) (q (w 0xd6c43688571836 0xd0c32b821d0446 0x2c38c81350e3e 0x7040de8c590ede) (w 0x5c008874302de 0x2caa1adc7650036 0xc144a949db8c4a 0x254c2424c9f890a)))) (q (q (q (w 0x2cac0638c9e92a7 0x1d940de81c1059e 0x38d62c68762993f 0x137c1638c331c65) (w 0x4400d86250e06 0x1d0c62c876f002e 0xb22163c1c1037a 0x137c64f82c701d6)) (q (w 0xdec3b28c590ede 0xb1e3a181c1037a 0x1504262c4070989 0x14842a28bcb17aa) (w 0xb1c3b981b10cea 0x8741ad870f0c56 0x1dbc00587190ace 0x1d943a1816f18b2))) (q (q (w 0x440e081bd06f6 0x38ca163c0170036 0x351c26f8533086e 0xb1c00b80110036) (w 0x31a21bdc2c70a0e 0x1ef414f8763106e 0xdec3b981b106b6 0x15121adc74302de)) (q (w 0x14845e58541098a 0x1dbc00587190c56 0xd6c38786750996 0xb1c2098567043a) (w 0x5bc1bd87730362 0x5c00d80110e86 0x19d42908544858f 0x4242818c8286b7)))))) (q (q (q (q (q (w 0xc9410b8adb0e3e 0xdee008801b002e 0xc143b280f91c55 0x1c241bd8cf1192a) (w 0x440e0801b0016 0xdee19281bd002e 0x6f40e080f9059d 0x1ef60c9853a898b)) (q (w 0x20de3b280f905a1 0x2b6e1638e2f0ef1 0x2d462b88b510add 0x6c00b801115b5) (w 0x31c0de8b3095b7 0x1b1437183a29907 0x19541f784df09c2 0x2bd412382750056))) (q (q (w 0x1c340cf8cf106da 0x4456d877b1906 0x2d2c2d280170036 0x1b8e06381bd0eca) (w 0x1c2452889eb0ac5 0x27ae00b801b0022 0x27ac15e8bbd15e9 0x169437180d30e12)) (q (w 0x31c00b801b0022 0x136459d46e395b6 0x21441b883e113d7 0xfdc2068b9308c2) (w 0x1c842b285a30b7a 0x15f431183ad0ee2 0x33c064870917f6 0x4400d821701a6)))) (q (q (q (w 0x1dac0e181bd002e 0x199a428c0c70ef6 0x184418f837b0cfa 0x18dc2ef8b930f06) (w 0x19441f1840d0c6a 0x1dc42b285a30b7a 0x70c10b8bfb075a 0xc142be852d043a)) (q (w 0x6f40e0862505a2 0x137c4c4895486f7 0xb44182837b0ede 0x1ddc42887650c4a) (w 0x178c0638adb0dc6 0xdee0e181bd0382 0x1b8e2fd864b0581 0x5c00d80111c59))) (q (q (w 0x44716877690a3 0x1e0a4c4c0170036 0x1c843b382e51a9e 0x4400d871f0632) (w 0x325259dc1bf002e 0x2cec627874d064a 0x40c08087190e3e 0x1146ef8ac51a4a)) (q (w 0x67c0a0814701fa 0x2b6c3b581bf0382 0x441bd89890b4a 0x2cee71480170036) (w 0x440df81bd1b41 0x1da471480170036 0x50259dc0651676 0x2b6c07f8b3b033a))))) (q (q (q (q (w 0x2b6c07f814306f6 0x16143bc4b4b86f6 0x34940238049144a 0x1dac0a08143033a) (w 0x17a426c8a70989f 0x110421e89c10a72 0x11409e868f1676 0x2d2c627877b0ed6)) (q (w 0x26242d28adb1c52 0x64c0a3413d86f6 0xdec56d813d14e3 0x4f46ef8a70827b) (w 0xdec4c485a515b6 0x7244cf8cce827b 0x2626277849286f7 0x704182830f106d))) (q (q (w 0x15e42a74837837a 0x284410e8a010796 0x2dea4cfc60b0c0a 0x9c6924a718736) (w 0xdb40a3810504f2 0x1dac0c88a790282 0x2cee240865495b7 0x2bd432a848115b5)) (q (w 0xc9436d4adb8b4a 0x5041b3871f01fa 0x6fc0e081911846 0x1b6e00b801b0022) (w 0x2d2e36d8c7b0f05 0x313e13c819b06d9 0x2b6c5a580c7108d 0x276c3bb48478ede)))) (q (q (q (w 0x1e0c33a8cc295b7 0x279432a863709aa 0x2d2e09e87730b4a 0x1da418f81ad15b6) (w 0xadc09e8773108e 0xc1415b89da908f 0x377c68b49db908e 0x51c05f810b0202)) (q (w 0x6443bd876b0282 0x2b6e2d283110612 0x2b6c47980fd1235 0x6f438682c9018e) (w 0x6c0088703060a 0x267c3bc48f3802e 0x1e0c192865d0b82 0x7042f189f3131e))) (q (q (w 0x246e09e8773037e 0x1c040df81bd1b0d 0x504032818f003e 0x4438f81070286) (w 0x192c48d801b002e 0x2cac16480c7129a 0x169418282b7037a 0x5c00d80110e06)) (q (w 0x19d44db464b91e6 0x2a6c19283430f06 0x211c4ed864a91e7 0x3ac598464b8ede) (w 0x211e0de874302de 0x192c48dc4ef1509 0x192e423813d0ee6 0x13124cfcc230e3d))))))))) (q (q (q (q (q (q (q (q (w 0x1dc400587090c4e 0x5c008801b0c96 0x5c187899e898b 0x3082325c0110036) (w 0x704098899f864a 0x1c34187864b0c5a 0x6fc00884c50e9a 0x12740b781390036)) (q (w 0x1dfc3c14131802e 0x44386816f0262 0x1592098c0170036 0x1ddc2d18623075a) (w 0x70c0de89e50ca2 0x2c38487830c6e 0x192e00b801b0022 0x6fc0e086d318e9))) (q (q (w 0x1fc20546d38f06 0x23f467381790926 0x1c2427781ad042e 0x85e00b801b0022) (w 0x279c68586591639 0x35446578341019e 0x1c7c3b182170e46 0x18dc3bd876b0da6)) (q (w 0xc4c182800b0f06 0x13143a6864b0616 0x4c4008801b002e 0x85e3bc813d0ee6) (w 0x2ae42f684350a7d 0x2dc458e84f71a16 0x6b427782170b82 0x1c2432583130616)))) (q (q (q (w 0x1dac3c186370016 0x1d3409e87730ef6 0x5c00d8011098a 0x6b426542178262) (w 0x4f43b98131042e 0x13b427383f48263 0x6fc2108cde842f 0x2c3b741bf8386)) (q (w 0x4471741318262 0x12da0e1c0170036 0xc9430b866b1bf2 0x8740978a9b11e6) (w 0x4e433a85210c56 0x4400d8721058e 0x178c14f82d5002e 0x13143a6813d0ee6))) (q (q (w 0x6c00881310e32 0x102e0e18609002e 0x5bc069830f0db5 0x1d343b7840b0e1a) (w 0x5c00d8011098a 0x132e2778de08817 0x1dcc2908c4f003e 0x1c34187816f027a)) (q (w 0x1d3409887190816 0x6c0088017098a 0x4bc1a7866a8c13 0x6c5608a110bbe) (w 0x262c237821d002e 0x4e433a862b0a42 0x4c438c840b0bc6 0x182400b801b0022))))) (q (q (q (q (w 0x85a325c13d0ee6 0xd6c3bc8541037e 0x192c3a182c70362 0x148420586090cea) (w 0x1c6409e87730c56 0x5c00d80110262 0x3f46dc871e837f 0x85e60a898b18c2)) (q (w 0x2d2c4b88d411a7d 0x1dbc2be87030b4a 0x18dc09a871f042e 0xb1c0d887790c5e) (w 0x1dcc3bd876b0e86 0x1c64262874d027a 0x440df87830262 0x302c205c0170036))) (q (q (w 0x13143a681bf0f06 0x182600b801b0022 0x188432284e718e5 0x88e111846f0c46) (w 0x1c8460d859716e1 0x88c3b780d30afa 0x13143a681bf0f06 0x102c09e87730c66)) (q (w 0x4c438c86090e3e 0x88e008801b002e 0x26f41a2804f1439 0x1c842e08c1b1516) (w 0x8745f5854f1402 0x13542d28df10ef6 0x88c38181ad12e2 0x1e0c31b81310e32)))) (q (q (q (w 0x13143a685e3037e 0x1dcc00d80170022 0x374c3864131827a 0x13143a681bf0f06) (w 0x6c008813102de 0x32f41ed4131802e 0xe54259413d895a 0x384a0dfc131072e)) (q (w 0x29dc59a421d89ee 0x102e2d5864e8447 0x124a262c4f70a69 0x116c6d8454f9ad6) (w 0x18cc1a1871e8c13 0x188410e88a28c43 0x4c471787210b82 0x1bcc3738b50843b))) (q (q (w 0xe042f083868c43 0x192e31384908c8b 0x306c390862f1c25 0x874098885509ee) (w 0x11046b1801e843b 0x4c41ca8393086a 0x196427b8d8e8cb3 0x87438785211a56)) (q (w 0x4c41f883e507d6 0x13545a284928da7 0x196427b83930a66 0x87438785211a56) (w 0x4c41f883e507d6 0x4f232cc6d30e12 0x1b4e07e814500ca 0xe5c1ca8393037e)))))) (q (q (q (q (q (w 0x196439181930c56 0x87438785211a56 0x4c41f283eb07e2 0x196636984b2837f) (w 0xe5c1ca81bf0959 0x874387862b0262 0x2bac0818d24843b 0x64c2a581470282)) (q (w 0xdec6958389013e 0x169438085850e42 0xf941f5821d162e 0x22e204fc13107e2) (w 0x1364138827709fe 0x270421e85ef0a72 0x37ea081c19d0882 0x9c64c68313038e))) (q (q (w 0x34ac081809f003d 0x16946f883890dfe 0xf941f5821d162e 0x7a04fc13107e2) (w 0xe4c1ca8609031e 0x1c0404f8ddb0262 0xf941f5821d162e 0x7e063813107e2)) (q (w 0x124c00f8d7718fd 0xfc41c9858b0e06 0x1c0409883e507d6 0x2a345668c7e803f) (w 0x19546ec82bd013e 0x1c0c2d284ef14a2 0xfac1f88623091e 0x1354380813107ca)))) (q (q (q (w 0x27c3814103803e 0x1c0407687230b16 0xe4c24b84ef018e 0x4c4081801f072e) (w 0x8740058b16803f 0x4c41f283eb07e2 0x125a00fc01f0e12 0x2c384862701f2)) (q (w 0x87458b83970726 0x4c41f283eb07e2 0x303200fc01f0e9a 0x146c606409f8a3e) (w 0x8760d888968207 0x82213bc5f90949 0x1744f9437b83ea 0xa2202ec2ab144e))) (q (q (w 0x49438c4289824a 0x3cc5d043898242 0x1bc03c8718891f 0x1b4e06486828c13) (w 0xda62a5875b06d1 0x1fcc08a8d510d3d 0x260c1158da6822b 0xda41b6836705f2)) (q (w 0xda62a580030012 0xbd617a80031b4d 0x1b6e2a5875b1699 0x1b6c17a86490ab9) (w 0x271c26183691b3e 0x50406480b50c06 0x4c00f42f58a96 0x320400e83699666))))) (q (q (q (q (w 0xfc63644c388a2 0x2bc21380a6807f 0xa044dd44278352 0x19262fd89e48503) (w 0x89a37fc0c91a21 0x20ea381c9af0562 0x1c3a3adc84d1226 0x22cc3e78b1901ca)) (q (w 0x1ee244bc0c708de 0xec0e2889701f2 0x296244bc81717f6 0x13ac00948f38256) (w 0xf3c4d648fd89e6 0x139c00949838c5e 0x210a01fc03f09da 0x1e7a4d6c83b0a1a))) (q (q (w 0x33b442649b78b1a 0x26dc2c2884313b7 0x225c3cf883b038a 0x8d4117836c912f) (w 0x22fc0fa870e93cf 0x210c2c689da9403 0x73c41d80b31b5e 0x1e7c0e2878303ae)) (q (w 0x2ec0608170943b 0x2a362bf879e94b3 0x2dca56dc1391351 0x8dc11e80a7084e) (w 0x24fc0f140a7842a 0x63c3a080a70166 0x50c0c6806515b6 0x29e07e87830282)))) (q (q (q (w 0x18442778c570931 0x7fc14883750cf2 0x2cc017837d051e 0x10f4504886283ff) (w 0x6b40d488310e82 0x2a3442181ff031a 0x1e0c0f381e30c46 0x1bca11bcbbf1092)) (q (w 0x218c3428539082a 0x1d04033896d087a 0x6b40d481451062 0x2efc4028849031a) (w 0x13340b04375904a 0x216c52c817902c3 0x8dc10c823d06ea 0x324063882501fa))) (q (q (w 0x26a43dc80a7019e 0xf0457340a78272 0x23a442189ad0d46 0xa8c14e82c503b2) (w 0x19420ecc1c5057e 0x1e7a11bc6a318ee 0xafc30084a503b2 0x1ee407e8825038a)) (q (w 0x29c11d80b3060a 0x225c3c18817143a 0xdc420d823683b3 0xa8c43e80cf094a) (w 0xafc16285fb0c02 0x79c0f1857f1086 0x29c182823b03b2 0x201407e8a1d0f72))))))) (q (q (q (q (q (q (w 0x205c44b8825038a 0x14e4603818a814f 0x25b419287410212 0xbc1bf8c6b031a) (w 0x1bd44188291104a 0x282442141d98f06 0x335c43781f71c06 0xb940848bbf10c6)) (q (w 0x21240c6837712da 0x28455f41e3904a 0x14e4437818b082a 0x140c0c98863028a) (w 0xdf41928109177e 0x1bd441881d903c6 0x21243c185e30522 0x1d020ecc825100a))) (q (q (w 0x6340d4896d125e 0x1e0c2968679005e 0x188c0ff41e3909a 0x5e401b823d03ce) (w 0x74c4ed883a83cf 0x7d417286d50166 0x394161870f053a 0x6b40f380c70076)) (q (w 0x7640f1883109de 0xee0e287b90f06 0xec11d831d1375 0x280201dc79f0f06) (w 0x2cc46e82e5062e 0x189c3cf81cf03aa 0x205c3c180a70076 0x9f435b403b912e)))) (q (q (q (w 0x5040c6837d01f2 0x4cc66b40a78c4e 0x2094402869f035a 0xdf40c68e03112e) (w 0x29c06386b704fa 0x1f3c44b8825021e 0x1c3c02182b70076 0x75440b8627117e)) (q (w 0xa7407c82cc814f 0xc94313810f05ba 0x1f3c44b8825014e 0x29e18f88170076) (w 0x13c0a28185094d 0x2d64688813399a2 0x32406783130616 0xb7c459890f0496))) (q (q (w 0x29c3dc829f1aa2 0x43c0e288051092 0xec3e78897104a 0x75c54b403b8f3e) (w 0x243c32887b90bee 0xa7c71040a7838a 0x334c00280da83a7 0x1acc1cf800119a2)) (q (w 0xb7c59482130d42 0x43c16e832d064e 0x2ca40c98e0e800b 0xc443778d3d1172) (w 0x19442b08de507fe 0x20ec402884917e2 0x7140e987b903ae 0xa942ff85fb0f3e))))) (q (q (q (q (w 0x21f430084a50836 0x1f9444b8825021e 0x16946e740db8076 0x1ee40eb883b03b3) (w 0x71401d87e503a6 0xc4400241e38f3e 0x21240f180a715ae 0x74c3dc81d71076)) (q (w 0x225c412803b0fca 0x36a002c79f038a 0x75c41d800503b2 0x7143cf81d30f72) (w 0x9ea002c03b0fca 0x1a2c364810d118a 0xd9c12386c30426 0x26dc42640a786da))) (q (q (w 0x272443e40db8b4a 0x91c361868b021a 0x6444f3836d06ce 0xb1435180cf0806) (w 0x1ee418782a30542 0x36c41d879f03ae 0x20940e288051092 0x36e01d87e5112e)) (q (w 0xc143dc8627163d 0x17ec06d865116d2 0x1f3c01d87e5102e 0xc1458f40db800a) (w 0x1ee431380050f9e 0x1f940e280db1c42 0x1d6a002c8170076 0x1ee43cf81d70b1a)))) (q (q (q (w 0x1f940e280db1c42 0x20c2002c0050076 0xee26a84ef19de 0x35dc1cd85851359) (w 0x71401d80ed184e 0x205c44b80050ebe 0x3b44c3403b8f3e 0x1fc0ca874081b7)) (q (w 0x205c01d879f01b6 0x2b3201dc0050ebe 0x143af881701da 0x163cf803b0fca) (w 0x125201dc51b1891 0x3b44c440db89d6 0x11cc0738494821b 0xd452041d98c4e))) (q (q (w 0x4345cd8159092a 0x14ea01ac1a709de 0x4a0f1c4df10ba 0x34c20f3cb0f078e) (w 0x7fe2638423080e 0x11ec26a88d30929 0x115c2278d30846f 0xf9c27882fe8477)) (q (w 0x9a6134809c8547 0x1ea217fc9ab0ccd 0x3b401a431d8016 0x49c091874c806b) (w 0xdd6042878486e3 0x1ec225842d11e9 0x2c9431e89a486ef 0xf9e37286e70d9e)))))) (q (q (q (q (q (w 0x109e65b8add0c41 0x15042a3851b0475 0x2ff42788d30885b 0x10b60d5842d09d2) (w 0x2b8a24cc33d1369 0x291c4ff44cd8b4a 0x148c6984561834a 0x2d42310c4c709da)) (q (w 0x43c47743e787ce 0xa044f8463d8a02 0x61c451428193ae 0xad406241879152) (w 0x199e1d38d30856b 0x220a350cd4d06e1 0x10c413446b79c46 0x10c63198b8284d3))) (q (q (w 0x1d6e2238cff1a61 0x139c3c1c4471a61 0x2e7c3d64897880e 0x10d4698844711bb) (w 0x2b043d5840709aa 0x139c46e48e983fe 0x10d456087ab11d2 0x12b2474c1ff09aa)) (q (w 0x1d6c1e584f50992 0x1ea400587ab0c5e 0x23a620381ff11d2 0x1e8a477c62f05ed) (w 0x19cc2ea484b9096 0x24fe1a188a88bab 0x2d8c3dc89879396 0x1eb24c4c4310f42)))) (q (q (q (w 0x117422c872b06e6 0x13244c4445d886a 0x117420384471a62 0x135447481ff07ae) (w 0x2d8c2258d3088bb 0x21b40cb87b90e56 0x1e8422e87ad0a76 0x10d41eb84af0252)) (q (w 0x7fe20381ff09aa 0x1d1c26a84350f79 0x13a469841ff83fe 0x101c0ff87ad088e) (w 0xf5e43b886a83ff 0x1eac00588970f51 0x135421a88dd03fe 0xf5a0ffc1ff0f56))) (q (q (w 0x258a210c4250842 0x116c3d7872b0b4a 0x7fc21a8c7308bb 0x80e2e082028993) (w 0x1ec42c688d50f6d 0x21ae2c687848f7b 0x228243bcad316ad 0x14246ce489786e2)) (q (w 0x23a6284865a91bb 0x15ba4b1c5091959 0x11842fe84ad077a 0x21e643c87b49313) (w 0x2e3a4d4c04f1a51 0x142453249ab80f6 0x109e5398426935b 0x27124e4c3e318b9))))) (q (q (q (q (w 0x1ef43c249d794ea 0x173e2e7865e8f7b 0x228a4edc19f06d9 0x2214178864f041a) (w 0x264a106c63710aa 0x7fc2a049f191a6 0x2dc36849ff8a8a 0x18ac2ec4a018982)) (q (w 0xacc09582ea8bb3 0x215c3dc4a1d8c66 0x12bc31584f71483 0x2c643d083cd0966) (w 0x21ac4e54a4788de 0x18bc3dc83431152 0x11bc58c87a10c56 0x2c6442b87a0951b))) (q (q (w 0x11bc5468c0d09ee 0x64c0ff854e952f 0x15e41d387ad07b6 0x303454b87b91c46) (w 0x291c07e8053151a 0x153e23783cd0e8e 0x13dc3dc83430f79 0x49c25984af0c56)) (q (w 0xf343d0854f112e 0x153e237800d1632 0x27fa2bcc0f11441 0x369a3dec5210cea) (w 0x1fdc31d88979b3e 0x169452889710caa 0x152c3c2858d0f6e 0x1ebc1ed83cb0f62)))) (q (q (q (w 0x2fec1d784d503fe 0x8407887a10d42 0xdd43d983710252 0x13546cb89708d43) (w 0xe6c5de84931b3e 0x3842a781be9443 0x1a84237888301e2 0x2b8c5108ad6837f)) (q (w 0x1e942e181bf0b4a 0x11bc35b83f70f66 0x23220dfc54b0d42 0x193c11a821315a2) (w 0x1b3c31c84d90ca6 0x1ecc3d283c50e2e 0xfdc0a8818d15ba 0x289412781bf11a6))) (q (q (w 0x1adc1ba854b1122 0x285c3d6847b0cae 0x1a8431584b3077a 0xf2c3d841bf88de) (w 0x11bc31584b3037e 0x234c24b41bf8d42 0x6fc3d786230766 0x14943158bff08f6)) (q (w 0x6fe350846f1106 0x238a1d9c7a11482 0x14243d686b781da 0x1ee435083750766) (w 0x153c1ca41bf837e 0x1d946c6815501e2 0x1a8431984b306ea 0x32d20dfc1bf08de)))))))) (q (q (q (q (q (q (w 0x2ec43a3437581ee 0xece26a84f7037e 0x147c350c4ed1a61 0xece26383b30f5a) (w 0x124c28d851f0ccd 0x8c42b144c78766 0x22e42d886510ac7 0x14d44378aed09b2)) (q (w 0x228c1298193067a 0x18dc26387ad10aa 0x124c311839b0f5e 0x1e9427b83b3092a) (w 0x6fc3a3846f0f66 0x34d44d687a08767 0x1d1c2a783af0e9a 0x131e3d683b3037e))) (q (q (w 0x1354333c5091761 0x1eb426384931193 0x131e27781bf0e8e 0xebc26980c107e1) (w 0x30341f8c46f03ce 0x181430385770962 0x1d9426384950926 0x22d41d9c3b308de)) (q (w 0xdd21d9c3b309e6 0x1021d9c3b30a9e 0xdf2258c22703a2 0x1ef43dc44c79376) (w 0x1d1c0c68cf90766 0x190459f48e3837e 0xfc2520cd311443 0x12542498607074e)))) (q (q (q (w 0x262c2a784ad06ea 0x1ee4315846f0eca 0xdd424943f18766 0xfc4711854f074e) (w 0x291e26a83b30f72 0x36f2546c22d1c21 0x2be46e0836d0666 0x6ac29f4a97833e)) (q (w 0x2b4e5708a96959b 0x2bea350c4e70d41 0xa8a56dc3af0a56 0xa8e0d3800f01d2) (w 0x294051843f010d 0x1b0c342869b012e 0x9e419983291606 0x2bac68b4087832a))) (q (q (w 0x1b4a04bc54b15aa 0x10543be40a3819e 0x4940908708814b 0xbf411c8258887f) (w 0x33c01288b284b3 0x4144ec42fd92e6 0x414342469b81fe 0xca434446d381fe)) (q (w 0xffc5ce47098666 0x22a23bec487090a 0x7c38849d9866e 0x2b8609887808e23) (w 0x1592573c0f50081 0xede31281e1076e 0x16e631281dd0b71 0x189405983171285))))) (q (q (q (q (w 0x7e609281f89287 0xaac4ad88031429 0x38c07a8710942b 0x2c7e0ca8736961f) (w 0x1e44592c00b0f1d 0x1ea400587aa9657 0x119426d8aa6968b 0x107c25d8902954f)) (q (w 0x197c32e82490bce 0x2da42018aa306ca 0x2d2e18788850c6e 0x3c607080f107d5) (w 0x2d3627384ed0721 0x22e25abc0e71bcd 0xd9c32a824707fa 0x2dce5e48ad106da))) (q (q (w 0x25ba0f7c2f103dd 0xe7a4b7c049008e 0x1eda1cfc3c31b8a 0xe7a1e1c7af153a) (w 0xb7416f84a50836 0x224a5c1c5ff0bfa 0x221432886dd0806 0x18dc32984bb0c6e)) (q (w 0x1b764548855083e 0x78416682af003d 0x1e02449c2c90c4a 0xd2c5c7c1311c6a) (w 0x2e863138764973f 0x2ec60b7899f0ed1 0x20de41b830f1741 0xf5a5d0c7691762)))) (q (q (q (w 0x38945d8c5d7078e 0x19c422c85210a7a 0x1dda098c1310f02 0x3441688625012e) (w 0x105c70580c70196 0x137c5938aa103c6 0x4c43b98dc1033e 0xc443b2800b0e32)) (q (w 0x6c1828309061e 0x6f400b80110382 0x70c3bc877b0ed6 0x5bc3b48325133e) (w 0x2242008cba10ede 0x45200bca2518a2 0x21cc1708e03009e 0x352208ac10f14f6))) (q (q (w 0xd3c67d86750a42 0x19ba098c6331932 0x70631a85f71812 0xc441b2822f0ca1) (w 0x26e132809a8387 0x22fa132c1290711 0x3e41ba43898c4e 0x1dae0798b5686eb)) (q (w 0xee23b9c4ed1ab9 0x6c41ad43b98c4a 0x40e23a810286b7 0x250a210c5270841) (w 0x4946524777869a 0x1d6e228875a8ef7 0x7ba1ebc52707ad 0x13c1cf41ef8b26)))))) (q (q (q (q (q (w 0x1e062ca8b12873f 0x9b206bc0d71429 0x3812136cd1d041e 0x2acc5b948bf9566) (w 0x267e07288b49287 0x2bc054825b0139 0x28562e886c284b7 0x120c2428ab31ab5)) (q (w 0x81e2c9820694f7 0x2c4e0c883111c21 0x2d725abca2d0f11 0x441a94b738622) (w 0x11342194011973e 0x2e8611686fc889b 0xc4c37e8233121d 0x204c272891e97fb))) (q (q (w 0x1c7a382c6cd0e0a 0x301e1ca8397193a 0x302631c84bb0ca5 0xb9a610c22b0ab9) (w 0x38543ea4c518166 0x317631b897098af 0x94c2f284190f01 0x21544518533138a)) (q (w 0xbcc17882dc98c3 0x31ae07782c885e7 0x31b631585211819 0x18a2616c0e51859) (w 0xffc205441b8836 0x106420b88a28817 0x18a618788748833 0x21d6220819712f1)))) (q (q (q (w 0x380c0a0869d0d3d 0x140c0c9814512de 0x16ac557497989be 0x194c32782f3046a) (w 0x92c1298574955f 0x31fe2778bde98ef 0x2dc53782f90c05 0x1a9c344867f054a)) (q (w 0x2b8c014823316ca 0x79a17cc54b0a1a 0x13544fa4b65982e 0xbfc4f6829893eb) (w 0xd3c1c283810472 0x15e430f89d08473 0xbfe022896e8533 0xaac07780df1341))) (q (q (w 0x25be3038b2c8af3 0x21ea4e8c1271895 0x11dc50b487b8686 0xd0c54d49ed8246) (w 0x2cc4588e16965b 0x1b6c2f943498692 0x31c5fd87af002e 0x1ec407e83bd0282)) (q (w 0x105c5608883095a 0x2f24568853509ee 0xecc3dc862b1096 0xd743d98a4708de) (w 0x1eaa2f9c7a9033e 0x1e82625c5f31886 0x234c2cd87651b56 0x2143d484d51a9a))))) (q (q (q (q (w 0x562641c94f0f0a 0x367c37e4c9d81da 0xdd45fd4c9f8b62 0x5c58843758a9e) (w 0x1eba00bc6ef0e36 0xff400b897106ea 0x1ecc329864f046a 0x1e8200bc3b30f4a)) (q (w 0x704192834f1536 0xef427e80170bf6 0x105c56084ad0f62 0x291c61e85350a76) (w 0x18ac0df874708de 0x5e47183b30f72 0x21621b9c44106e5 0x64c3a38e0913a2))) (q (q (w 0x34c238dc18d0a9f 0x1e121e8c10307a2 0x21662d287af0b16 0x2932471c6711129) (w 0x67c55046cd8d9a 0x35bc02f8710949b 0x297261ec15713c6 0x1e6a652c5a513d6)) (q (w 0x27ac45c86cd0c76 0x1404457479b8b4a 0xed61da8492995b 0x265a65ac5071171) (w 0x2046c94cbd8332 0x13d2661c4af079a 0x1bf2668c3e307da 0x7bc3294cdf93ce)))) (q (w 0x1e120f7c637123e 0x14546744ce78b0a 0x19c3424ce98212 0x33c60328d0c99df) (w 0x1eb267dce030d3d 0x342e27b85211a96 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,139649050722388),(5,712789),(8,140200551833772),(9,119860593524869),(11,7933059324530689581108),(12,119860593524871),(14,119860593524883),(15,80273342496881),(23,9445602261084029599904),(24,990909029970133125),(26,1099002018432041113),(28,7181353014),(29,1108009218089869462),(31,1013427027972497541),(43,14647097636781151133702),(45,13825794191),(46,1148524020133961863),(67,18777495539307656336558068713622929412),(75,144296839433610434885571216589253932892164),(77,122608365469839),(79,9076811512392852299911),(81,14499438108649850052614),(82,56630687965263),(83,1248986025297982627979650956592885315473129476),(85,7674638263316085088398),(89,869299743725289634),(95,508942495712141344),(97,1026920230843105380),(107,74357940782199410422628500),(108,14315051716762860142596),(109,1098998719897550996),(120,7859245309593845407878),(129,1108009218089869447),(134,123709353918617),(138,3210111805282712813593),(142,2028404388097684947838993942331398),(152,5172608728160043321760725234761897),(153,26296461114090893613383687),(154,118209782243481),(155,963869838073323654),(158,609131486839735713014007734304),(159,5172482445580949881309593787973768),(176,121508518387858),(183,12886237208),(185,869294245697290303),(195,8523726871),(218,1013422629388877957),(219,1324114368627269638),(220,382835107532316694),(221,14647012062339038109700),(223,968391029953863732),(224,77078097798420454123036742),(225,67074571878445),(229,1315079681447600132),(230,1315106069726666756),(233,35737819324452),(236,120960574726291),(241,53332018831392),(242,1026915284316102788),(243,981902929958592674),(247,4685887361076544569390),(248,1751951388109856789),(252,1040432131183157383),(253,105014636109975),(254,1035923583082487942),(255,121510062096436),(257,572019281995808830),(259,105565196861547),(262,4685950427965948428340),(265,1769972931565568044),(267,40878122115859651736158296885153947701),(269,74356059200793093166407842),(270,9408852909568585900185),(272,508942496181723153),(273,1010193228122421060965390368800),(274,35737819324436),(275,102266259734690),(283,9002970490149880438836),(284,5192928282312656385221114383827088),(285,8302016732799110881332),(296,30239925592079),(300,105016045478050),(301,62871743399174749788635270),(303,1107986125795221654),(305,633902377990552206066352316566),(306,824242854582845526),(307,1108016912255041711),(308,16040190086),(310,18611342099260499994968268333807779889),(312,62129185398829),(315,67625804152854),(319,815244451555451013),(320,9445602261083559821457),(324,9408663735840825090183),(332,73752334124707283679125637),(333,14966317121),(337,123708816695429),(340,1459221259950268420),(346,7748474768760792842387),(355,10939588632),(356,103366241058964),(361,12148121733),(364,15089819494548301324294),(365,572008833883758630),(370,104465886920854),(374,1107989974220185750),(375,51683154124822),(377,33539064520726),(378,17115859204334154003858513770737483795),(379,1108007568553976006),(380,144296839433615389063801394304989993803782),(382,247727118711201797),(383,47832446869511),(394,490943490231140372),(395,869298644079460514),(396,1040432131384615062),(397,103915996954786),(398,116560312852532),(413,572024780225306694),(420,477902588124312915239213531269),(421,1148524020670759074),(424,9445881489758484709529),(425,1148522920622260386),(427,47833118089236),(429,9408852905719489896601),(431,122105677222655503794348064),(432,14905541226988472623148),(436,8855419053362740609158),(439,314473646016356425058098823212),(440,7932910683750807928884),(441,62128917282833),(442,1031442526463492148),(443,932352885274058885),(445,6752301057431852613767),(452,117110606307475),(454,69825498636355),(456,119860593524904),(457,887298196832829572),(458,896305396087570564),(459,950348591616016516),(460,15436906723),(463,459410047710519335),(465,1459212463857246212),(466,1468220762757849094),(468,1031448024155627655),(469,869299194305052817),(473,968391029953650740),(474,990909029768396933),(475,8707894651364148945029),(476,8707894651364685815941),(477,1026937276964839556),(481,8855464075058248974388),(482,13503584177088541343790),(488,4990029902619305352811633024491572),(489,8523395679379461947524),(490,1035945575865442438),(491,9445881514500583710918),(495,508966138299514948),(496,15053020595190753755202),(498,923326993851793540),(499,172882219972604732199567167914137377931330),(500,8264952076524132671509),(501,932334193106534532),(503,7248248891),(504,8191345278856858075188),(505,815247201072857241),(506,119860593524899),(517,67077793226821),(524,8523489359),(525,8523472967),(526,572024230469533743),(528,1153061706769506511),(531,172882219972604732199567167914137847611424),(534,9445746393865029558324),(536,999917328870596761),(542,53331481591825),(543,7822243730107432730708),(545,135802303979684),(546,831929559901757939104627564577),(550,72846562295392469364818062),(558,564568667703036461116373344308),(561,508967238280519717),(566,311994441502579288907440308268),(572,1126021967399051411),(575,8523702366),(583,959370086871089305),(585,120960574849172),(588,2576128491062752248309297510203436),(589,34088551882774),(596,436899746759172128),(599,122060220711062),(600,3975812848604850446953719545266309),(602,123709488226454),(607,441403896880578610),(609,1080987620258488526),(610,122602056810528),(611,7121298993149788831904),(612,557137400726889464951921451060),(613,123709958037649),(614,62129320009796),(615,76775866352537745550262422),(616,122608030015634),(642,572024229798355023),(645,69825095983126),(646,56631627382820),(652,32040297616812779986280454),(660,123160269340877),(661,7932987261437885997188),(673,77380144799411771899764896),(678,815235655193903188),(679,64986404352782123762196496),(681,631407757716927345717276835990),(682,4501496501875354517541),(683,3726688205987186515988),(688,9445881489758954471577),(689,486444289657118765),(692,1085491218207908009),(697,56631425572871),(699,134705074331846),(700,74356280534699279129976981),(712,67627347927078),(715,52231030382612),(717,53332152950839),(718,1841981044291584004),(719,84122707066913),(720,1153045213960839328),(729,13429734148748914294828),(732,8449626711987857039533),(733,131957302001836),(734,131957301805228),(743,110621398517234025747955790),(744,572024230469156911),(745,77076068480927015890075796),(746,9408965510005369061569),(748,77077913330993465621053602),(750,99516540985494),(751,1080995317645164718),(752,105015844151461),(761,532368622687103744378130563097),(772,7895967656007152246870),(777,122060220711091),(784,77077323039690006419898420),(788,35738289086481),(798,4685909891718998056985),(802,9445602263833949544608),(803,490925348289396781),(804,62129185456179),(805,990909030104334517),(812,609131486839735713011389956121),(819,69825498677273),(821,1153061708313116862),(822,125355601207437),(831,1751936540138848260),(832,69822679662617),(833,1769950938648330244),(834,1787965337157812228),(835,414377898519330836),(836,1751958533056086060),(837,1823994134176776196),(838,3318039),(839,1842008532686258180),(840,508962289740324932),(843,3252489),(844,6174761020),(845,262463238002884740209696759812),(846,51682885427219),(847,25389877416323669033009156),(848,8302030245798761365556),(849,50581561843748),(850,8855126288044705611828),(852,3219749),(853,3252517),(854,69826370846771),(855,10847149441632870776838),(856,3350821),(858,3252519),(859,1013427024415604872),(861,106113140965524),(862,14646976032994075500562),(863,69824827506767),(864,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(869,14610325736477352624144),(870,262470492258846274375257702404),(871,14499618272979467206722),(872,2150158273189152981948456065581074),(873,1787965337627713540),(874,6752310062980900307046),(876,8855247886883912065045),(877,463926291318824992),(878,314470623812604946517932359740),(879,3252549),(880,3318085),(881,67626206666772),(883,3252551),(884,1098977826559041684),(885,3318087),(886,3763487110841554223108),(887,14942340130748496445506),(888,1004372544080191591),(889,14610298737421724516418),(890,1085491218207924386),(891,572024227247915055),(892,3318097),(893,279808000370424893023302664236),(894,8523710524),(895,2068969203677620439441654931308548),(896,92368775725188),(897,74356059173766546995822742),(898,172882219891450331054649270457350421430318),(900,1751958533525987372),(901,495452590436704303),(902,864771401797632064),(903,1143994578694602878),(904,131951194325124),(905,277331515939669825596911108140),(908,963850593599782998),(909,7932910652957837762576),(911,819735405523927094),(912,1035908187637710950),(913,684627416702812184),(915,4169455102501000355844),(920,1008886589873487968),(926,6752080350259691896919),(934,810728206269186100),(941,8523409190181498421300),(944,62129789706317),(947,140198672515126),(949,959366236432547864),(950,69521167673649411661299865),(953,1153045214564884685),(954,869295345141883030),(955,8449478085502700003490),(957,968374535937269895),(958,30226281806164425760096260),(959,69824827367449),(960,33854018585804027250196524),(961,8302016732800721780788),(966,7084373967159050666048),(973,153825244167971889534059072963844774395908),(979,810735904125780020),(986,572024230267854903),(990,77077323003645814023389236),(997,67076987822125),(1001,2251609936497483573855380341899308),(1008,123314344729317302069723202),(1012,7268841412844082880644),(1014,1008905278953545780),(1016,7896026202802442272901),(1017,67),(1018,77077323039681759478710324),(1019,508963389318815791),(1020,67076719550524),(1021,53332153114679),(1022,32989040254996),(1023,1031423831812767891),(1025,9408663734191759048854),(1027,69823350931488),(1033,34156176199688194714189870),(1040,123709890871443),(1046,1013431426019229760),(1051,117108927635517),(1055,725163660230246464),(1059,12148039704),(1061,58035080606268482583429145),(1063,35738154885152),(1064,1876131),(1065,103366241099909),(1066,8523595838),(1067,8523595831),(1068,98963630694452),(1069,779213455983067284),(1070,5704917069),(1071,609136323133165828765366542398),(1072,9408852908468268966048),(1073,53332152991769),(1074,382838957635182617),(1075,382838957366747161),(1076,1098984424098644116),(1077,16174710836),(1078,8523620407),(1079,53332622811168),(1080,9408852905718818807991),(1081,391843406298685460),(1082,62128917241873),(1083,463924641380319239),(1084,4685968426419525967894),(1085,69825297047574),(1086,51682885394454),(1087,47832917008437),(1088,572019282331312175),(1089,1148539965200285846),(1090,8523579452),(1091,5839020087),(1092,69824827531319),(1093,135802303979668),(1094,1098995421160833157),(1095,117112082702469),(1096,60480052568134),(1097,8449455562004655816817),(1098,1153054010859307228),(1099,2150185511495946056326714382131204),(1100,119988322814695145096814596),(1101,12885721152),(1102,12885737536),(1103,10201382936),(1104,127008023134358),(1105,8523726942),(1106,69826371108947),(1107,1099002018432434381),(1108,8523726910),(1109,869299194305052825),(1110,117108257243269),(1111,69825297129527),(1112,869296994543542434),(1113,30240126828564),(1114,120960574922900),(1115,62129655373872),(1116,262470492037476332793191841836),(1117,968374537145360519),(1118,134153036538003),(1119,1783476034336047136),(1120,9445818439365111021737),(1121,968383332164452484),(1122,144128933447737351),(1123,1107986125593690175),(1124,121504558489625),(1125,990910129817165977),(1126,959359089875525766),(1127,1148524020133937302),(1128,382851049645481989),(1129,84122639433780),(1130,572019281996005438),(1131,1098981675453816980),(1132,1098984424098644121),(1133,14295867539),(1134,69826371133505),(1135,7895931627206777421888),(1136,88520954478656),(1137,1148550411231936732),(1138,69825498669118),(1139,116010759012502),(1140,69827176546401),(1141,46733808001044),(1142,9445818439365110866080),(1143,1040453574143418566),(1144,106115020038280),(1145,9371914363979785339006),(1146,936832844864536709),(1147,14295867540),(1148,720660063086346385),(1149,14832607354),(1150,121510330744965),(1151,87971198992517),(1152,6510272579),(1153,2271904730338006202848682145497134),(1154,69823350833184),(1155,69825498456112),(1156,3136315801445440061445),(1157,4021845122213212553269),(1158,9002970490152766570589),(1159,32989040255012),(1160,1012660644244222222400554704913),(1161,62129185456164),(1162,9224371956932157210771),(1163,56628540219439),(1164,34088551882790),(1165,123709488275637),(1166,53881573171255),(1167,8523710556),(1168,727942899239168359479124606999),(1169,17614238560735380151424584671998345233),(1170,3136216737647807332357),(1171,4685909894469454929945),(1172,1080989267109191734),(1173,1148555905367113890),(1174,8855450585157538005104),(1175,508960090515308561),(1176,117110941622422),(1177,6752265023686293225604),(1178,67076383940677),(1179,1031427681043259561),(1180,15369306214),(1181,262470492037476332790977060868),(1182,8412706195644597207193),(1183,8523726903),(1184,15905800284),(1185,227808171048175156737998290976),(1186,67623992074260),(1187,414377899324776473),(1188,7084360464602545954841),(1189,9408965512754617892927),(1190,59379802611732),(1191,53332488675393),(1192,69521019978091384634785926),(1193,50583239622676),(1194,50583239688252),(1195,9408947493954839863391),(1196,30238717452308),(1197,1098977826827509908),(1198,382835108740366361),(1199,7248289851),(1200,69825297104947),(1201,69825498578969),(1202,30239925518361),(1203,9224241334949502181530),(1204,35737819201561),(1205,30240126844950),(1206,139652338819167),(1207,138000857333908),(1208,67077793423452),(1209,238708374114467845),(1210,105562780213273),(1211,1108003719926767639),(1212,240188478356700550099670081558),(1213,50581561843732),(1214,1130504121851306078),(1215,1144031964371361887),(1216,5071211541165059897263096784273540),(1217,1040455223410835663),(1218,35737819324454),(1219,8855473082259449765940),(1220,9076798001587258450003),(1221,1108007568553975958),(1222,67077793030189),(1223,134702926586022),(1224,87971199090833),(1225,92919471218836),(1226,53332622934081),(1227,69825498677280),(1228,120960574455877),(1229,1098996520874180756),(1230,69827176357953),(1231,120960574922899),(1232,74356280534697629862477956),(1233,60480052420678),(1234,572024230469492830),(1235,69521647356557570065367176),(1236,32039153918684608174850087),(1237,950348592085876873),(1238,69825498374169),(1239,9076667379610442629270),(1240,1108009218089869510),(1241,118210789040275),(1242,262471398990104467996261335084),(1243,17047625854),(1244,9408965501208202059959),(1245,106115557081250),(1246,60480052568102),(1247,9445746381770133455010),(1248,508960090381033489),(1249,815232903663026213),(1250,314470321470415540720478142508),(1251,7181320242),(1252,139653010940109),(1253,8855473082259450224692),(1254,91819959591047),(1255,572019281996062758),(1256,118208238657671),(1257,8523538487),(1258,9408924951217087725728),(1259,314470321470433562816240173100),(1260,8523726913),(1261,436884902009765913),(1262,9445602261084432236694),(1263,9445818456958974943392),(1264,1153045214363574432),(1265,10738671749),(1266,67077793423420),(1267,59927746158624),(1268,87971199107205),(1269,7248552027),(1270,1148541614467260563),(1271,1153027620096835617),(1272,761196308224180276),(1273,1148524020133937318),(1274,73752333976056056355905572),(1275,8855473099851636269140),(1276,8523538494),(1277,968391031027835033),(1278,15301697604),(1279,9445746397713320378420),(1280,2150170652589545835751205056823317),(1281,9408852893623184015513),(1282,1013430327111630998),(1283,1148541614467629206),(1284,262474421489161483201370275844),(1285,3689691126249694732292),(1286,9408924951217222000800),(1287,1144019871287713966),(1288,1108009217821393103),(1289,1108003720128938134),(1290,1000293939638874545616090251308),(1291,1148541614467727510),(1292,17614360195764928077432756408097587204),(1293,62129655373895),(1294,118209782268051),(1295,9408965512753543241791),(1296,633902378211994207992644591822),(1297,9408663735841026490518),(1298,56631627399206),(1299,1148524020133961878),(1300,9408924972108614082722),(1301,117110136438931),(1302,8523538497),(1303,114362363740231),(1304,77380661402821421431185430),(1305,815235105438089240),(1306,139650191073343),(1307,47833118335029),(1308,508942496181780497),(1309,1153045214430683343),(1310,63777589254200074196631684),(1311,1148550411231920335),(1312,42540468488705282472966091765959786548),(1313,824251101054427268),(1314,6752319063033396625460),(1315,968391029953372212),(1316,98410451886102),(1317,1098981675319574661),(1318,436895898468360217),(1319,68916889132202542184530068),(1320,59380406648868),(1321,32039670540121858879045636),(1322,382843355748802580),(1323,869296994543485073),(1324,846764701010518156),(1325,13745371906065),(1326,123314603042287727034376258),(1327,7822234720708013883476),(1328,508967237811183693),(1329,53332488708128),(1330,69825297047577),(1331,1148541612991111337),(1332,7584178224),(1333,490942942623146004),(1334,631417429234187251788138356884),(1335,34088551653395),(1336,108309479465020),(1337,572010485097603104),(1338,8523595835),(1339,53332421550112),(1340,46731391868947),(1341,30226540096645993136242764),(1342,32038895677780574549164076),(1343,1026918033095172228),(1344,69826371133495),(1345,959366236432547907),(1346,120960709206197),(1347,140202162667727),(1348,131949919002691),(1349,572019281996062790),(1350,17613609744134922034277388468646780950),(1351,508960088569397265),(1352,936845490254913669),(1353,508960090381459488),(1354,572019281391763503),(1355,2150175605558407404426254113701913),(1356,4501446957881608413234),(1357,34088551858201),(1358,62129185767492),(1359,15301746755),(1360,53332018855968),(1361,876604),(1362,69826572492860),(1363,51683154108442),(1364,3984911086274843361324),(1365,72543814187520866819375264),(1366,508962289740324900),(1367,166076572553021658264846080287838013128726),(1368,69825297096763),(1369,876636),(1370,6174507067),(1371,9408965508355497582782),(1372,69827176046639),(1373,88255274473445787856699396),(1374,69825296998447),(1375,277330608654923736974124138512),(1376,127008492937429),(1377,3099395315889445421062),(1378,508966138030858257),(1379,1008890439170834528),(1380,56629546868774),(1381,30239858483222),(1382,1013431976714698897),(1383,6778691661),(1384,6174548027),(1385,153825244086824919958902382432859348893721),(1386,56631627227183),(1387,59380540940324),(1388,262473817100029646078455365636),(1389,8523364153084907806882),(1390,463924644199129120),(1391,30238717452296),(1392,1966243),(1393,59380540940356),(1394,14610298739071461736514),(1395,7231938918596048126085),(1396,3959857188),(1397,3800484196624749502471),(1398,572024229395554336),(1399,6778396717),(1400,69823350923296),(1401,4021845122763840700453),(1402,59380406452284),(1403,9002898420463094104198),(1404,4362559520),(1405,127008023158934),(1406,8523620414),(1407,968378385771700374),(1408,14966317118),(1409,1783483730917580844),(1410,118207567093831),(1411,55531042119757),(1412,4362461201),(1413,7181475908),(1414,132504036868160),(1415,131953543258246),(1416,2271899778577775274351287710793772),(1417,262463238002880245957931507734),(1418,571992890025566240),(1419,981902380337037398),(1420,118211594346631),(1421,959381083598143624),(1422,67077793497165),(1423,1008885487811174433),(1424,117110941868213),(1425,53332488609824),(1426,14228455511),(1427,53332622876704),(1428,14905446628856175190060),(1429,14363033768),(1430,69822679760921),(1431,1153027620096835729),(1432,106115020128404),(1433,1080983771162443888),(1434,1010193228122421060965725913120),(1435,486444291670548557),(1436,66498779337645340180627590),(1437,486435493631197205),(1438,62126769414176),(1439,633902378359595187678180262094),(1440,936857587298787463),(1441,122060220588167),(1442,117661972725812),(1443,959366238379032738),(1444,1842000837849948164),(1445,4685932398172464201781),(1446,1013431426489106600),(1447,35737819299865),(1448,12027772588649064611918),(1449,33853944789819434383802372),(1450,463906499438460975),(1451,105564391596119),(1452,144296838723706290810476723457673614475268),(1453,56631426162767),(1454,292766964148019217),(1455,53331683303456),(1456,1148541612990996642),(1457,140202431144134),(1458,68010268689594547740885152),(1459,454914145603756037),(1460,67077457584181),(1461,119859250946199),(1462,2150158270771006118239079124811820),(1463,1153045214564835488),(1464,69826572509278),(1465,35737148006417),(1466,756688859836784772),(1467,1148538315932745878),(1468,99516540985477),(1469,62129185521724),(1470,968374535937269908),(1471,4501275802401721557015),(1472,508962287794004021),(1473,30831261283389435493400582),(1474,53332153090070),(1475,87971199066245),(1476,69827176570927),(1477,968382783818088601),(1478,508966138030718993),(1479,163),(1480,572019281996030017),(1481,1031445275242807444),(1482,1260136400224025753728053108804600303204999200),(1483,959367338091946117),(1484,1031424932129742981),(1485,87971199090823),(1486,3689691126247949647876),(1487,140200686117036),(1488,69826236522541),(1489,824257149374873732),(1490,1013431976714248337),(1491,92368641204257),(1492,92369245610118),(1493,53332153073729),(1494,99517077823622),(1495,74357424264358147099312296),(1496,9445881516150320980175),(1497,572019281391935567),(1498,125908847091925),(1499,77380661294713593589498018),(1500,139649251811423),(1501,90716957876316),(1502,7858979563675088027685),(1503,6107619353),(1504,1035925232349929606),(1505,77078245444448234050519202),(1506,125906229543045),(1507,53332421566496),(1508,50581897322528),(1509,1153054010859307168),(1510,52232909922324),(1511,391858252256043033),(1512,77378373745324965554774164),(1513,1098999269653364869),(1514,1153045214095073440),(1515,6510256195),(1516,436884899660742676),(1517,62128917299217),(1518,1153045214363123867),(1519,14765695109),(1520,7248584771),(1521,7932991765037983121540),(1522,9408852908469007302810),(1523,83017490423861),(1524,77378373745326065670439072),(1525,1013430876867518624),(1526,5839020054),(1527,125908377288852),(1528,7248511027),(1529,92919001432212),(1530,9408852908469007327386),(1531,279807395833728110513388732462),(1532,105007051849753),(1533,125908511531156),(1534,69822679785517),(1535,1108003719927685270),(1536,34088551882777),(1537,1098995421161300116),(1538,35738289086496),(1539,64985740238497216365363254),(1540,6376087612),(1541,69822679785497),(1542,1108007568553951367),(1543,53330676473904),(1544,135252682399907),(1545,572019281996030039),(1546,14966317111),(1547,123709957972128),(1548,9445881516150522306720),(1549,69826572509246),(1550,9408852910117267865652),(1551,8302025731202339782804),(1552,486444291670286381),(1553,35738154885145),(1554,15089945617330784911409),(1555,125908847075476),(1556,1031445275242569881),(1557,968373436022988947),(1558,134155184283795),(1559,125908376821907),(1560,8523374642),(1561,815232903998644316),(1562,936857587298803845),(1563,67077793128493),(1564,571992890495377430),(1565,1108007568822427783),(1566,1080973322714554504),(1567,127008022667411),(1568,83017289097266),(1569,53332488675353),(1570,990898033041555609),(1571,53330676531260),(1572,1108007568822427798),(1573,445692267644768836229798461465),(1574,100616052613255),(1575,508942496047505425),(1576,74356059173768746019111074),(1577,1148524020133838998),(1578,981897982155554918),(1579,117661972824128),(1580,959366238378950809),(1581,9408920465212465315952),(1582,69826572492892),(1583,508942496047562769),(1584,21103705455921118287155139763268698156),(1585,1040449725516931225),(1586,1080956828496298008),(1587,77077322904560024413290656),(1588,92919471218838),(1589,846776246755074181),(1590,1148541614467727495),(1591,1031424932129874068),(1592,423386197419933718),(1593,125908847075538),(1594,1040435979809603750),(1595,56629546967087),(1596,10847149439983603335174),(1597,69823350931481),(1598,53332018757692),(1599,15101239429),(1600,123709689569415),(1601,54407307023241866232995892),(1602,423386197889835033),(1603,20272877106370138091793196425368715270),(1604,1080985420899663984),(1605,62127776047141),(1606,9408852905718818726041),(1607,50581092057133),(1608,131957436235919),(1609,32989308690452),(1610,436884902144024601),(1611,69822218338743175975985174),(1612,9076667379610442653865),(1613,572024230469492833),(1614,117108727029896),(1615,69825767161901),(1616,72846082459332233862955144),(1617,572017632124526614),(1618,123314603042289926527393858),(1619,69826371133527),(1620,53332153114644),(1621,959372835650085017),(1622,572010484829003831),(1623,3763527634444456501268),(1624,92919471218709),(1625,83019638169685),(1626,2150175607070007400802309141545004),(1627,508960089911697440),(1628,761196308224721044),(1629,9445746396615620960409),(1630,69825498677313),(1631,9039940542241757790361),(1632,436895897126084628),(1633,8191322731717636309137),(1634,761196308224704645),(1635,1098996520873787525),(1636,123706870472837),(1637,292763115857379348),(1638,123314344747336099095494722),(1639,454892702778163205),(1640,123160135106767),(1641,391843405828882440),(1642,1324087980348203017),(1643,51682885181459),(1644,2576140873485902440565880637571116),(1645,508962289807368260),(1646,35737819324441),(1647,571992890830856224),(1648,67075914219597),(1649,8412580058565710635033),(1650,968373436425642131),(1651,15503622196),(1652,69825632854041),(1653,3984951635166512840726),(1654,62129320009764),(1655,119988322679569562680238084),(1656,75322385506329),(1657,62129185521700),(1658,508962289807294500),(1659,62127776063527),(1660,1008905276067422233),(1661,1703885830509142345020839196508166),(1662,67076383842349),(1663,127008694296791),(1664,572019281995980887),(1665,69826371051545),(1666,756683909819277361),(1667,572017629976780822),(1668,8855396506223854534768),(1669,77077249216662365983481908),(1670,47833118089224),(1671,959359089606967428),(1672,30830043577577798159613956),(1673,1144037465621504206),(1674,8523620417),(1675,262463237744553761983627837444),(1676,1747451633954234372),(1677,116011228913830),(1679,51682885550135),(1680,8523595841),(1681,2150158272886700134584118252052486),(1682,2435051291319650533380),(1683,139650796011693),(1684,32038674285319895036256262),(1685,1008926177124515936),(1686,262470492037476332790507159556),(1687,495452587550883862),(1688,981897982156111924),(1689,572013781216305199),(1690,122060220588179),(1691,9445746396615688069273),(1692,8191322730618124664967),(1693,968389931113570457),(1694,262472305979671137239970709570),(1695,2576128491062752248309297376059445),(1696,572024230469533775),(1697,3984951620871116988437),(1698,7121258459652959781012),(1701,53332622876737),(1702,120960574496901),(1704,391847256133115929),(1705,69824827506713),(1706,32040223973969267557703684),(1707,382835107062530056),(1708,53332018872340),(1710,1153045214564942029),(1711,65894242622850078675615876),(1712,135802303979653),(1714,122105677222655503660146720),(1715,9076766458802244731033),(1716,1031430429688086681),(1718,87971199107219),(1719,87971199082632),(1720,508963389520404559),(1721,8781690632659889864870),(1722,959354691828908165),(1723,120960574849177),(1724,7231862348606625349765),(1725,1013427027099984005),(1726,119860794556561),(1727,423386197419933721),(1728,4685909891719534927897),(1729,2150158270771006118244576951386156),(1730,720660063086248069),(1732,7932856640555279597700),(1733,572010485164728400),(1734,968391028141875336),(1736,968374535937269896),(1738,69823350833177),(1740,427876053151957025),(1741,35738289086512),(1743,55531914371117),(1745,117108727029910),(1746,69822679662614),(1748,69826371108911),(1749,544757999337699798199070425220),(1750,544757999337699798199271850116),(1753,486444291267665941),(1754,15089914069593136472110),(1755,1157565304919687264),(1756,69822679785494),(1757,436895897461628953),(1759,262470492037476332793661726766),(1761,15089733919008555704326),(1763,7248502869),(1764,35737685065760),(1765,144296838723706290810587421937615168020501),(1766,73751596254952032952402068),(1768,122407539720160235898421252),(1769,69823350874137),(1770,1080956829100482672),(1771,6107603012),(1772,59379802447925),(1774,382843355748802585),(1775,59380405968901),(1776,123709958094993),(1777,65894242622850079749456006),(1778,7248535643),(1780,53332622876697),(1781,463922444504342535),(1782,824228558381310039),(1783,756688306120957972),(1784,7248240693),(1785,8264902537481343279200),(1786,2150158270771006118243477641109550),(1787,720660062146297908),(1789,67623992074276),(1790,9371594577066536214561),(1791,1148541614467727558),(1792,62126769553453),(1793,17593863946245),(1795,262473817100029646079260827668),(1796,810732054760554512),(1797,262471096758649569834780794900),(1798,968374535534575763),(1800,2150098845719594947859730302967830),(1801,74357129229031411410845828),(1804,2292179711394285029385142635282476),(1805,9445746381771072979106),(1806,292747721150963720),(1807,2150158270771006118244577152737324),(1808,35737685082148),(1811,1472735356159115308),(1816,53332488618047),(1818,1974435),(1819,119687788505281716136804385),(1820,5387097861545668386849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2720568 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2be40f18cb51a95 0x193a65ac19914ee 0x16cc12282490b22 0x22e419986db06d6) (w 0x1bbc38a8af91792 0x16ce0948cc28b23 0x2a5c5e4826f1969 0x141c39585b30e8e)) (q (w 0x29dc6a58cb706e6 0x1ecc3b2819909be 0x1edc23d8b450f4a 0x185c4a545b390d6) (w 0x9ac6488a8706d6 0x22454880a904b6 0x2a60d5845b00ee 0x28e45818cef010d))) (q (q (w 0x29e4054872b16e6 0x1e943d987470322 0x11ec5a28d0b0f6e 0x69c4f440878042) (w 0x2d0c3a680870252 0x16cc3d686331a6a 0x339c4358b451a16 0x272c4ec408788f6)) (q (w 0x339c43580870f72 0xecc51687aa810f 0xece04387a90153 0x1d1c0df8c830f55) (w 0x33ea2d9c0870f52 0x4241ab83c119ae 0x1c560cf88630a06 0x10dc27e843b15a5)))) (q (q (q (w 0x17cc4ca884b1792 0x2be438a87ab148e 0x67c3d487a50f66 0x14ea2f9c35d0f62) (w 0x339c2f947159286 0x16ce3d685b3010e 0xdac12282490ae9 0x13bc2d9457598ee)) (q (w 0x34a22f9c0870f52 0x102c11482770232 0xfc43668bc30f56 0x2b5c248802d0c0e) (w 0x170c1cd895f1bca 0x2a742d285bf049e 0x1edc2a58a251122 0x17cc63988e30f5e))) (q (q (w 0x13dc16a87a50f66 0x1ea41d987b90b66 0x339c3d88765010e 0x2140a087468233) (w 0x124c1ed818d018e 0x13243c2839b0a7e 0x1ebc3db854b153a 0x127c2778c7311c6)) (q (w 0x4641de82f70f56 0x16cc27b8ce70f62 0x1ea41d987b90c5a 0x21435b4119810e) (w 0x16cc6a68a450f0a 0x16cc27780870f52 0xfc2205c0870f52 0x1ea42908a110d42))))) (q (q (q (q (w 0xecc3dc862d010e 0x42425343f18b66 0x17ce2778c72893f 0x127c1de8cf107b5) (w 0x1d1c1f881190f56 0xf0c27788e28d6f 0x1eda4a5c7af0a96 0xe6c35b84590992)) (q (w 0x21c3d485f31296 0x1ec42d983b30f72 0x380c50444c999ce 0x2efc1fb84a70be7) (w 0x148c69881910212 0x1eac66b84c90a3a 0x1ec43d9874707e2 0x16cc1d987b919ce))) (q (q (w 0x1ee208cc40b0232 0x1dfc1cd83ad1296 0xef42388c8107b6 0x1d1c25184f7094a) (w 0x11bc3d580fd0816 0x339c3d8811908c2 0x1d321d9c0870f52 0x11cc1d983f198fe)) (q (w 0xece04387a90232 0x11cc1d9805307e1 0xece04387a90232 0xfc6006807d12a1) (w 0xfc43a6805511cd 0x4642398ce70eca 0xece1d980870f52 0x1ee46988a3f0b1d)))) (q (q (q (w 0x2a424583a7075a 0x18443b289a107b6 0x32041d98ce70c3e 0x46423884730e9a) (w 0x252a1f8c0870f52 0x13dc1ed858b0736 0x42425284a3077a 0x32041f880a90f72)) (q (w 0x11c423984610e9a 0x339c3d887ab0e8e 0x1ea4205811908de 0x1ea463f83b3010e) (w 0x44c50440a9810e 0x253c43784a309b2 0x1ebc51281990a06 0x7d43a680210b16))) (q (q (w 0x339c3d887b303d2 0x11bc3d5847308c2 0x1eb404387a90232 0x239c08c41138152) (w 0xecc07e84a28767 0x11bc3d584610a06 0x1eb404387a90232 0x21e3c281130152)) (q (w 0x138429983fd0c9d 0x65c7048df68153 0x310c29a8747031a 0x335c2f941138a06) (w 0x140c0c988630212 0xece0d289f08233 0x138426c81190e8e 0x1e1418e847b0226)))))) (q (q (q (q (q (w 0x1e8c67387b10f66 0x28343dc4113810e 0x14d43db85090f0a 0x1ea40cb84df06e6) (w 0x1e8c08987ab002e 0x1c9c32a431d810e 0xc144aa89530056 0xa3c5068aab0f6e)) (q (w 0x137c18e872b0a5a 0x44c3d580170f52 0x14243dc84fd0a0e 0xfc63c280870f46) (w 0x137c18e854f0a69 0x44c3d580170f52 0xc761f880870f46 0x1e8c18e81a90e55))) (q (q (w 0x21ac3db431d810e 0x1ea418e84df06e6 0x1e8c08987ab002e 0xa0411c4113810e) (w 0x17aa11cc67516c2 0xd1440988b91742 0x2c742878517067a 0x1ecc31b89cb1836)) (q (w 0x21ac3db87b10f4a 0x2d843dc431d99ce 0x1eb43b2831d07e3 0x1e1404387a30226) (w 0xc745b883f0863b 0x1e8c3d887650f0a 0x339c43587b7010e 0x4c2043c1130f5a)))) (q (q (q (w 0x26e44388619078e 0x4c619686888227 0xaa65e6802b0551 0xc7632785f914f5) (w 0x21b43d0432d9b8e 0x23b21f8c7ad010e 0x160c3d843fd8ce6 0x1e8408d84a7077e)) (q (w 0x1e143d684ff010e 0x10dc27f85328817 0xeca245c7ad0f6e 0x1e14205848b09be) (w 0x166c3d1440b8f5a 0x21c3d0840b0917 0x25e4299440b8f5a 0x1d1c08784a7082a))) (q (q (w 0x1e843d284ff0816 0x1d1a205c7ad010e 0x43c4bc87ad1886 0x21c3d087a50e8e) (w 0x19cc1a844a58f5a 0x21c3d087650916 0x12941f887b90f0a 0x36fc6b243518f5a)) (q (w 0x136427086ef017e 0xfc41d987a287e3 0x21c3d083510f6e 0x1e9425284df0f0a) (w 0xd4620587ad0f66 0x1eb426f88d30f4d 0xd461a8818d094a 0x162c2fc89710f5d))))) (q (q (q (q (w 0x1e843f6811b0946 0x1edc1a88785010e 0x65c38d435190d6 0xece1a887ab0f5a) (w 0x1ea43d684df0a6a 0xfc61a887ab037e 0x1eb400b8de90f51 0xfc43a383510f56)) (q (w 0x122e0cf8b268817 0x122c3d48a470a69 0x1d1c20587a3033e 0xd443d587ad07e2) (w 0x41c5658a9687e3 0x1b14652440b9172 0x312c1ba80bf0f5e 0x291c4258ad11792))) (q (q (w 0x1e843d287b30f52 0x67c04383510f56 0xdd63a387ad0f46 0x293420b8a770815) (w 0x137c56881e31792 0x67c1f887a50f66 0x1e8c3d083750e8e 0x2d221bac0870f5a)) (q (w 0x17dc5568ca51b3e 0x21643278655065a 0x2a8420b8e0b01a2 0xfc43d287b303c6) (w 0x5c3d484df0e8e 0x1eb41ba83510f56 0xcb63d687470326 0x2afa205ccf90e8d)))) (q (q (q (w 0x13f408383e11222 0x78c55084171c16 0x1ea426f832d0816 0x1ecc3a38375002e) (w 0x1eb404387a10f4a 0x5e1f883510f56 0x1eac63489e306e1 0x5c0d2878506a2)) (q (w 0x137c5e48cb4865b 0x2fc3d487a50f66 0x1e8419687a30f6e 0x1eac00b81bf010e) (w 0xecc43587ad06a2 0x148464287aa802f 0x5c04387a109ee 0x308c0838b12837f))) (q (q (w 0xd462df88a8865b 0x19d410e8cbb0fe9 0x307400b4371802e 0x1254311845c86eb) (w 0x10d443587b708e2 0x1eac00587a903fe 0x1e8c1d9c783002e 0x1ea4249840506e2)) (q (w 0x7fc00b87ab0016 0xdc63d5800b11a6 0x6cc11d851d13fd 0x128a11dc0170cea) (w 0x169457185fd1706 0x309c1cd87af0786 0x21cc17f80c70926 0x8ec395818f028a))))))) (q (q (q (q (q (q (w 0x43c0ff800b0f52 0x1edc1b887470f56 0x7fe04387a110d6 0x21cc06384510765) (w 0x1d1c3d580170336 0x1e8c04387a106e2 0x116c39541ff83fe 0x2b320ffc01703fe)) (q (w 0x1884430423b89de 0x5c33a81b313fe 0xd5c08687468367 0x5c3d5800b0f52) (w 0x1a841d38493018e 0x6cc3d1852306ea 0x1eac00587a903fe 0x2c3d4823b002e))) (q (q (w 0x6ce0ff80170f56 0xdc619781951471 0x21ac3db80870f42 0x6ce0d983b38e56) (w 0xcfc17f8a091a21 0x31c42538bbf0d3a 0xfdc0df81451c06 0x13dc1ba87470236)) (q (w 0x218429e818d0362 0x7fc3d587a50f66 0x1e8c33a80870f42 0x1ea427780170366) (w 0x6ce00b87ab0016 0xcbc0c88e011c21 0x6ce0d987b8837f 0x7fe0d9875b002d)))) (q (q (q (w 0x290217fc45b002d 0x1e8c33a8451088e 0x1e8417f872b06e2 0x5c29087b7010e) (w 0x21ac0ff81b30c56 0xfb451041ff8f72 0x5c21681b285ff 0xf445c3874c86eb)) (q (w 0x27b40d7853f09e2 0x6cc31580170a42 0x6fc3a343c38f72 0xdd433a87a30786) (w 0x21c3d087a50f66 0x21ac3db80170f72 0x1ef20dfc3b303fe 0x6cc0df87a3035a))) (q (q (w 0x1d1a0dfc7b9002e 0x21c3d081a7020e 0x2d9450341ff802e 0x14843b281ff1892) (w 0x1ee40d9862b002e 0x369200bc1bf01fa 0x35cc25781e901fa 0x16fc00b80870f42)) (q (w 0x5c04387a1182a 0x21c4e987a08367 0x6ce0d987ab002e 0x1e840d9893f002d) (w 0x21c3d08987010e 0x19720d9c01710d6 0x1e842b785f70686 0x1ec40d983bd010e))))) (q (q (q (q (w 0x21ac67380171396 0x21e1fa81e6802f 0x1f4a0d9c57d1039 0x29d44378539045a) (w 0x201c46e8abd11ca 0x6fe19b819906d6 0x150a0ffc9d5002d 0x147410e422d8a46)) (q (w 0xece18b801686eb 0x2c5a1e1c3ff1269 0x2d621e8c51d0a46 0x27c00c43f18202) (w 0xac366409f8206 0x182c30880d687eb 0x102e2cf884e880b 0x107c45c85d11621))) (q (q (w 0x2c42216c8550cba 0x269222ec8b904de 0x13b41da433b8676 0x189c0a682988917) (w 0xa661558c58829b 0x129662d8b6f1665 0x24b2264c4f109d2 0x2f542a085470a36)) (q (w 0x153e29282fe8a87 0x167e07b80e50e21 0x21322d9c0f71119 0x34c66045f393a6) (w 0x18862808b268c17 0x952350cc0b1099 0x9442e681eb122e 0x1dcc0f342518682)))) (q (q (q (w 0x36dc2908dff0a9e 0x11bc3158ae1105e 0x19660c9865884ab 0xe9c4cf8711079a) (w 0x2a1c6448bdf0c56 0x11e446146b788de 0x2d8c38dc6410a4a 0x32245ef86b71666)) (q (w 0x2b842378a8704aa 0x15642c5883884ab 0x137c459894d0912 0x6b426485428e57) (w 0x34c395882f1b6e 0x316a12ac255102a 0x13bc2a3854108a2 0x36dc0058815035a))) (q (q (w 0x2a408c44c9905e 0x43c25185f908d2 0x95441184c90a06 0x2114420879d0d42) (w 0x9542c2879c84ab 0x11a6277854084ab 0x32e43ce44c9835a 0x10045a946a19a12)) (q (w 0x323c35186550ab2 0x25ec2fc80d50906 0x1cae14f84df0ff2 0x69407689930f39) (w 0x5623a3c2550eba 0x1d740d2879d18ca 0x10c5ce474d84aa 0x119c200802d0ab2)))))) (q (q (q (q (q (w 0x35644a684890e22 0x31c06e80e91166 0x15645a9440189be 0x22cc4a68489005a) (w 0x2054200874c8eb7 0x1d1e12a875d0e8e 0x126c16f824b1431 0x1c4388474d853e)) (q (w 0x36e23b2c9e902a2 0x331c388477381fa 0x1e0e09381231a12 0x1e1631585251891) (w 0x36dc228854f1665 0x1e86417835b0c56 0x13a429f83d91879 0x305a1ecc1b10a36))) (q (q (w 0xf640f387a3982a 0xf2c1e387a1109a 0xf6641781b115c2 0x316c25284e70439) (w 0x20542f98db70b42 0x6c41ec88230016 0x15dc3c1421d905e 0x274c4118a0507b3)) (q (w 0x1e0e2738375109a 0x1e0c28d89d31045 0xdd62738375109a 0x48c3c1c9e30e21) (w 0x2c4118a05024e 0x1d740d88375102a 0x1dcc60a84ae86eb 0x11442524773909a)))) (q (q (q (w 0x208c3b98db706b6 0x8741ba81b10016 0x12921adc82f0eba 0x12964178db70b42) (w 0x208c28f83d90969 0x1c468443d993a6 0x13b41d383db0926 0x21341ec8b3308a2)) (q (w 0xdd41ad8815094a 0x1d1c41781b1043a 0x22d2038c2550eba 0x2744388421d89da) (w 0x1c4212acb7919ca 0x1a946558a2b1736 0x954411800b102a 0xd6e00b81b116f2))) (q (q (w 0xb445e78033145d 0x213431b8653060a 0x2ccc25284d5088e 0x187c23084710926) (w 0x3ec44783af0916 0x2c40a86270a5a 0x194c182838886eb 0x139c252884d0c6e)) (q (w 0xdd438881d909aa 0x14b400b800b102a 0xdd6038835b0eba 0x2ccc508860510d1) (w 0xf6623b82af09d2 0x180416c8ce107c1 0xb740f685170282 0xd0c3408857031e))))) (q (q (q (q (w 0x116c39f8637020e 0x146c42688410a7e 0x2ccc33a84b919fe 0x21141ec8beb0a86) (w 0x1d7448d88151002 0x19d43d1884c87b3 0x122c27885468917 0x2c3c1ec448b88a2)) (q (w 0x2f5459943d98916 0xc7c6b044ed93c2 0x122c25a80130076 0x208c1ec8711025e) (w 0xd6c00b82d506ea 0x2424347437580e2 0x143c67083e105b2 0xb7442b86010a2e))) (q (q (w 0x21341a1863714de 0x205424584ed0cea 0x41c40088451236 0x10c1ad80170eba) (w 0x2f742738bf486b7 0x17cc2968db7094a 0xd6c411800b102a 0xd6e0d6807106ea)) (q (w 0x310a1bac00b1045 0x20043ae810f12f2 0xd6c417882300e2 0xf64655879c87b3) (w 0x1c400b8375102a 0x122e5918e0687b3 0x1a41f08a790d1d 0x51453b850700d3)))) (q (q (q (w 0x20044228b27087a 0x12960838043032e 0x322454389ad1099 0x129440a846f150a) (w 0x189c57b899a894b 0x141c033806889cf 0x14d40a28a77087a 0x41c400884509be)) (q (w 0x139c034c815032e 0x1d7418f84a5161e 0x1e72252c82f04aa 0x5cc53744e78b16) (w 0x21042a58aeb1a4a 0x5141478e030b0a 0x1cfc27388390f3a 0x1d7408384a50326))) (q (q (w 0x1c400b880104aa 0x5ce1ec835b105e 0x189c03444a58352 0x37c0918bf280d3) (w 0xbe41cd813c89cf 0x1ba416682430c3e 0x1c44063862b079a 0x50445e8067109a)) (q (w 0x5144d6831f10a6 0x6943ae810700d2 0x6344178801108a 0x3192034c73f002e) (w 0x2104034806515be 0x12942c585851072 0x6341ec835b00e2 0x2052034c79d02e6)))))))) (q (q (q (q (q (q (q (w 0x28741c488230016 0x80458782c880e3 0x5a038c01500e2 0x2c8440a413d90a6) (w 0xaac45d88230016 0x7cc1044173802e 0x75409e831706f2 0x5cc5708dd50e22)) (q (w 0x5ce03487cd002e 0x5c0b9831f00e1 0x1c63ce80690f9a 0x1db458c82b30e21) (w 0x4a42378afb115a 0x32644b384b082e7 0x18340b3816b02da 0x16cc5ef80f70c0e))) (q (q (w 0x2b846ea8711075e 0x23dc0af81e682cf 0x59c0728e0d1366 0x18cc570846f1632) (w 0x19820b3c0690f9a 0x239429a84dd13ae 0xc941a7884d0a12 0x26bc17488410452)) (q (w 0x2004159812b0b0a 0x26c25b416b8c66 0x7d41e6806305ca 0x18cc5708711147a) (w 0x137456e86f280c7 0x20e429a86d30a96 0x162c28488e50282 0xd3c2c2884d1082)))) (q (q (q (w 0x6344008845064a 0x29dc1f0409b8042 0x152c1ce868f15ba 0x20e457180ff020a) (w 0x9042c585a30282 0x89c420808f03a2 0xb9415881f71162 0x18c010809b05d2)) (q (w 0x211457087751376 0x375406986331002 0x18e0d4818d02d6 0x63403180fd0371) (w 0x6943ae8167102a 0x1a43e680710f3a 0x4643764063905e 0x14e443784150092))) (q (q (w 0x380c2538cd700e3 0x140c0848bc7028a 0x6943ae80631046 0x18e4178845031a) (w 0x140c5e3807110c5 0x1c60c98e03028a 0x2f7c249852b0f09 0x11bc5438c891666)) (q (w 0x32403888230d6e 0x6e40a08815018e 0x23e0c9884515c2 0xd3c04780fd0aa5) (w 0x1f34570802f0cf2 0x23e417806300d2 0x2c9c0f185071c15 0x26e0c980d309be))))) (q (q (q (q (w 0x1db2047c08f0f39 0x1c441598c3f08ee 0x4a44e88c6913d2 0x13544f18dac81ff) (w 0x205429a893101da 0xa0439f81970c42 0x2b8432b85090cf2 0x59e07f8823105e)) (q (w 0x5ae09281210f05 0x1c420e8c0ff06e9 0x74440a88ad189a 0x21340b588cf0566) (w 0x1f34047875d02ce 0x1e72047c06300d2 0x19e44ee831717d2 0x214a0b3ca2715c2))) (q (q (w 0x4ac3ce87110436 0x2c4118633025a 0x1f345708b21102a 0x23c00b816700d2) (w 0x18e03487cd00c6 0xf6a047cc4d0d41 0x1c42030c06100aa 0x21520b3c12d0256)) (q (w 0x34d417484f7064a 0x2f8c1e687110566 0x44c3198167109a 0xd3c4fc884c8227) (w 0x394062416b864a 0x13bc24a40c588e6 0x181406280bd03a3 0x1c44159847305d2)))) (q (q (q (w 0x2c40a82e503ea 0x316089882302d6 0x30b44dd81f3131d 0x3040d684ef02ea) (w 0x2c40a8ae10176 0x314089882302d6 0x72450442018f3a 0x2efc66b84a70b5e)) (q (w 0x14544208ae30a1a 0x213441c85850736 0x299c00b8c730922 0x20544228b2109de) (w 0x263c06280fd0016 0x208c0b581f51a36 0x1e7410087110226 0xfc4ae8814818b))) (q (q (w 0x5c4588209038a 0xb9c14e82ab0562 0xf1c51281e90692 0x18cc03e8ae1077a) (w 0x373436c8486807f 0xe6c01e8c99102a 0x184c17b857708c2 0x111c28f8a1107b6)) (q (w 0x2b844d881b51666 0xfc319807d0272 0xf62c588391082 0x208c0058c7f1029) (w 0x1e740628585007a 0x484388403d8f9a 0x2c40a808f1af6 0x6c462680ff1046)))))) (q (q (q (q (q (w 0xfc01e875c807f 0xf603487cd00c6 0xfe1e3851f0865 0x1d3c034c00b0ea1) (w 0x3160698686811f 0x209407fc00b102d 0x15402982e48227 0x26cc01d81e680ab)) (q (w 0x620b5c6330256 0x18cc0968103096a 0x80671a86f4836b 0x90e40e800b101d) (w 0x2a9a140c2010079 0x14d40548c6102fa 0x18dc28488551562 0xbe626f891f046a))) (q (q (w 0x5a1a4cdf11171 0x8cc162435b9642 0xde618986fd06eb 0xcf41ecc3451171) (w 0x2c842c6878e8867 0x5c01e866709be 0xd74284820c894b 0x2c843a784df0eb2)) (q (w 0x30fc0fe420d802e 0x12c62a68c0717e6 0x2d0c03089c90775 0x97c09a82d50962) (w 0xaac319812905d6 0x76e0ed8c6a80c3 0x1841e68449099d 0x97c09a82d50962)))) (q (q (q (w 0xaac319812905d6 0xeee0c685dc80c3 0x13dc69a8b431c25 0x18426f83bb0a6a) (w 0xc5c3bb848f03b6 0x4d412f82ed0e06 0x195c15586330252 0x137c46986ba80c3)) (q (w 0x1844b683bb0a6a 0xa0432b8017041a 0x16040fe4061807a 0x58410c821f18a2) (w 0x1814164866d02e2 0x35a446c80eb127a 0x16340d2831f108e 0x83403081250242))) (q (q (w 0x5c155803d094a 0x4d6005880a80c3 0xf4030858d0f25 0x28a45e040618502) (w 0xf20edc37f1182 0x30440ed41fd936e 0xd3c339805d13e6 0x18418f81fd0c5a)) (q (w 0x18600b82ab007a 0x27120edc8a50909 0x13644518a75193e 0x199c284854b09c2) (w 0x1e7c3c587970f2a 0x7f614087450f26 0x2192106c4e119b1 0x34c654421f860e))))) (q (q (q (q (w 0xdfe2fd8b68862f 0x1b121ddc39b1219 0xdfc16044a58622 0x12de0d682388963) (w 0x2e6c0908075003d 0x5c2267c15302b2 0x4ac380416182c2 0x13b607a8a5e89bb)) (q (w 0xf7a177c4f905dd 0x3e459843df8b4a 0x23f41da44f9802e 0x66442743b58026) (w 0x26341a4451f861e 0x14ae09387108693 0x48c1e9454387a6 0x11c406d43d38a86))) (q (q (w 0x2bd45de891281b7 0x270c55645438b4a 0x378a2a6c4df0b4a 0x154e22884471902) (w 0xda22eec0131abd 0x208427483698032 0x741b445f389e2 0x115e22b8acc86d3)) (q (w 0x208a2eec0190bb9 0xe4a306c81b19ea 0x12445e984d3017a 0x184e1478b2e817b) (w 0x188618986470ca1 0x17ac02782451a51 0x2bd459d82c0809f 0x191e50d8890848b)))) (q (q (q (w 0x17ac2f783fb0df5 0x1a862778c2c8d0f 0x9162d286490489 0x1cb2324c3311809) (w 0x4c2352c7cd189e 0x6443c44131864e 0x1aee31582fe8d6f 0x17ca374c31f002d)) (q (w 0x1d45d346ed8842 0x3b44c8470382b2 0xa9453e473f8e52 0x28c416e849b0ca2) (w 0x7ac1de8b7701fa 0x16d43ca89bd1122 0x8a41ae87990b46 0x19a419287630bb2))) (q (q (w 0x19942df85d50f2e 0x168e339862b0c82 0xa94575824d1a2d 0x29bc0c48e031a5e) (w 0x1d140c981071536 0x1e2c2a8854b127a 0x5944ea41898f32 0x6243ca81dd0482)) (q (w 0xa3419082290ec6 0x1d8c2ec801702b6 0x19a4192847509a6 0x19942df85d50f2e) (w 0x168c339862b0c82 0x6262b0874482cb 0x19a419281651802 0xa3431586730c82))))))) (q (q (q (q (q (q (w 0x1bca0b2c7630bb2 0x29e42838abf19de 0x64c5938aa114ee 0x1e3c5b5898a83bb) (w 0x380c06381dd02ee 0x1e643c581450282 0x15843a281070326 0xfdc10c862b0ce6)) (q (w 0x176414683210126 0x2ec20bbc79d0ec6 0x5940bb83910ce6 0x10841c841658f3a) (w 0x18d44a04177880e 0x14ea126c6650bea 0x2474713442193de 0x108420a8a5316a2))) (q (q (w 0x22441d081ed03d6 0x7142a5850d137a 0x161c120878f0f2a 0xfdc2db809309e6) (w 0x1e642df85d70722 0xa3419082290ce6 0x932049c79709aa 0x24c26a862b02ee)) (q (w 0xa34339849d0b02 0x24e3ce87630bb2 0x5140f18e0303b9 0x6240bbc193020e) (w 0x59404984eb0f1e 0x1e643c585d9051a 0x24e3ce86730ec6 0xa540468081015d)))) (q (q (q (w 0x14cc0cb84350e52 0x5960d284df0a6a 0x1e3c0c4c0ed11ed 0x5961c8816503bb) (w 0x1e3c0a080c711ed 0x1d140c9810702ee 0x149c292839102ca 0x1e2c3ce809309ee)) (q (w 0x16ec20840938f32 0x59627983a7176a 0x29e470180431a59 0x64c083825b14ee) (w 0x5943c783f707c6 0x6a404680af0516 0x10d422084370e52 0x24c2f187990f16))) (q (q (w 0x64c55042418f3e 0x2bc14581650f1e 0x5962f181a9011a 0x13dc5da8ac10b1d) (w 0x135426f85390f1e 0x59439489c1033a 0x303438041658bc6 0x13dc2378bdf133e)) (q (w 0x67426f85390f1e 0x101c22987291382 0x24c315824102ca 0x64c56f41658f3e) (w 0x5a0b2c16500ca 0x676182831f10ce 0x2abc02385fb12c9 0x29e453b83731a4a))))) (q (q (q (q (w 0x380c0a284df0136 0x1e3a120c1070326 0x1e2c0f3824105ee 0x104c1ae87630f32) (w 0x18ac1c885270722 0x30ec097428b8126 0xa36275898b08f2 0x2c9c55084170481)) (q (w 0x1e2c0c9828d0f1e 0x18ac16a835d0f32 0x149432081390126 0x5963cf81650516) (w 0x90671881830935 0x11bc54388fd1a99 0x34e444181230e02 0x562145c46f01da))) (q (q (w 0x1ca42f180810802 0xa2c3c784df06e6 0x95400b428b834a 0x6942f1828b051b) (w 0x49c20087648517 0x20412d8017002a 0x10d4394808d04aa 0x178c26f853306e6)) (q (w 0x14941c881dd034a 0x1d1414584f70a4e 0x563cf809302ca 0x150c6cf8a1b1171) (w 0x3b45f787950b4a 0x22e2049c7990f16 0x1e5c00b83bf0c42 0x24c3ce858113aa)))) (q (q (q (w 0x2a40388745034a 0x11842fe8339067e 0xbbc25382dd0bf2 0x1e3c34e887d0946) (w 0x1e2c3fd85030236 0x543c887630f32 0x3b426740158f3e 0x1c2049c7870e8a)) (q (w 0x24c038ccd70212 0x1e645ed87290352 0x353407689328127 0x5963c38745034a) (w 0x1e3c0b2879900e1 0x77628184d509be 0x26cc46d878503cd 0x2c645ef87010256))) (q (q (w 0x7743c8825588de 0x1d8c26a84df0f1e 0x1d8c12a41dd8f0e 0x1d140698d5884ab) (w 0x5c1a784611a76 0x233a12dcb19144e 0x96c380828b8566 0x137212dc2550f1e)) (q (w 0x1e5212dc25b025a 0xb2444981c5155a 0x5c030831f175a 0x26e3cc809a80c3) (w 0x1d140d2812913d1 0x18404d82958f0e 0x9543c7825b001a 0x174030400d8f0e)))))) (q (q (q (q (q (w 0x27445d14061802e 0xa540d28129119e 0x18212ac7870e8a 0x2a1c1c8409b8136) (w 0x96e23784f309d6 0x3412a809b0f1e 0x292c00b400d8f0e 0x27a41598b748137)) (q (w 0x9560d288cf029e 0x18418b87451966 0x1e443c38ca9018e 0x1c0c29a4061801a) (w 0x3b412a8a430a06 0x7743c38745034a 0x1843c7800d0f22 0x181c30b849680c3))) (q (q (w 0x1e44621806084ab 0x1e7c00a81dd001a 0x563168238801b 0x6b43cf86750a89) (w 0x2182030c00d0f26 0x1e7c03085230be6 0x343c981ad0bc6 0x148c228839080c3)) (q (w 0x343c9879f0a3a 0x1e7c33a84c883bb 0x1840ee800d0f26 0x1e4437685408473) (w 0x77411c878f0016 0x178c3cf867500c2 0x1860068793035a 0x15142a385231699)))) (q (q (q (w 0x2c60c879083bb 0x6b422c81dd0f1e 0x1e4c33a80610f3a 0x1512006c79f001a) (w 0x19dc22c83431602 0x178c1408787001a 0x26b43c34061835a 0x1e444bf807083bb)) (q (w 0x137c17c88848473 0x1843c9878b052b 0x215400642f7801a 0xbe41a1816485f3) (w 0x1e4c284878f09aa 0x1cfa0b2c00d00c2 0x59429a818d032e 0x1e4c284878f0272))) (q (q (w 0xbdc18fc00d00c2 0x159c2c381fc85ef 0xd1426c88a31206 0x199c437878705f2) (w 0x1d1428489ad0326 0x1e643c5841305ee 0x1843c985e30cae 0x16040fe42f7801a)) (q (w 0x59409c89ad0f0e 0x1843c985e30cae 0x1e3c26a8bb5001a 0x2bec61f8d8882cb) (w 0x25f465f898083fb 0x1e1c3198b191486 0x7f41cc82f90686 0x1e4c28487451a9a))))) (q (q (q (q (w 0x2ed4237800d00c2 0x1843c986670f1e 0x1e1a0fec165001a 0x1d14689843110ae) (w 0x11bc0b281fd0cce 0x1e4c28482f70cae 0x5963c7800d00c2 0x1e44038831f0e89)) (q (w 0x1e4c284879902ca 0x22e20b2c00d00c2 0xd140be8419154e 0x14d429980a9046a) (w 0x18dc48f88550ca6 0x7f62848a7509be 0x1e4c3cc878b02ca 0x32030c00d00c2))) (q (q (w 0x5cc3c8416590ae 0x14240b287870126 0x24e00680610f3a 0x24c3a281dd0019) (w 0xf2c56d865882cb 0x5ce319846f0ec6 0x1e740b98c9b0f2d 0x1e6411c800d00c2)) (q (w 0x24c3a286370cae 0x1e52049c165001a 0xf0c26a8a9d18e6 0x1c1423085fd123e) (w 0x171c53a84a31026 0x14540848bbf0b92 0x1e743cc878b1a06 0x24c31b847b00c2)))) (q (q (q (w 0x23344994165801a 0x1d140d88c4d1af6 0x77646d816a82e7 0x11bc58c8c7f0e02) (w 0x1d8c0b981650f22 0x5a0b2c0930f26 0x247c26a81d91816 0x343ce87950b4a)) (q (w 0x5cc31186a082e7 0x24c3c980610e02 0x1e4c63f81650f0e 0x306c3cb41738126) (w 0x2c6a0ecc79d001a 0x2bec640839100a6 0xd0c0ec8cff1306 0x1e4c030800d079a))) (q (q (w 0x11bc0b287870126 0x1c040af83908473 0xc146a68beb02ea 0x169448f86fd09aa) (w 0x233410e8bfb0f2a 0x8e40b987450362 0x1e4c030879d001a 0x274c00640938126)) (q (w 0x24c3c881650f0e 0x17f42ab895c8127 0x15720afc0d30bfe 0xcea0b2c5a908c6) (w 0x1e5c030879d0a12 0x2caa0b9c00d077a 0x5ce0b980930796 0xd820bac509037d))))))))) (q (q (q (q (q (q (q (q (w 0x30244a141bf99be 0xbde07b8d0e8473 0x9ea17cc50300e1 0x1b1c21e84e1166a) (w 0x15d436286891172 0x1e643c5850709fa 0xc7e0c8879715f2 0xcee52e84410b39)) (q (w 0xe662d2857d0f29 0x1d12200c33110f1 0x246c00b441181da 0xcb6197832c882b) (w 0x3e400b44218e8a 0x118e3c4830f01f3 0x5a23cc5b11841 0xc3c4bd40eb81d6))) (q (q (w 0xabe1578016892f 0x91c6658b6d0581 0x14d2264c36706da 0xd5c3c844cf89b2) (w 0x3429e87890a42 0x37ea26ec6570ce2 0x279c1b68b690456 0xc8c00b450d861a)) (q (w 0x73e0e780168647 0x5a165c2cb002d 0xb4c00b42cf859e 0xbb6176801685a7) (w 0x5a166c2cd002d 0xb4400b40f381e6 0xb26164801685a3 0x5a07ac0f5002d)))) (q (q (q (w 0x37c00b40e381c6 0x39e073801681bf 0x5a077c0ef002d 0x189c00b40fb81f6) (w 0x151e31280168a83 0x5a0eac1d5002d 0xab400b42ab8556 0x75e0eb8016855b)) (q (w 0x5a0f0c1e1002d 0xadc4a4455791e2 0xc6e18d80168aeb 0x5a2ceca27002d) (w 0x256c00b45a393f6 0x16d651180168b53 0x5a12fc25f002d 0x1ffc00b4137826e))) (q (q (w 0x16ee57f80168b6f 0x5a2eac8d7002d 0x293c00b45d9968e 0x189654280168beb) (w 0x5a313cc29002d 0x307c00b4659975a 0x19ce57b80168cd3 0x5a350cbd1002d)) (q (w 0x2a0c00b46ed9856 0x1cfe5e280168e07 0x5a3a3cc45002d 0x232c00b476598de) (w 0x1dce44580168edb 0x5a3bacb39002d 0x339400b47779956 0x1e165cb80168f07))))) (q (q (q (q (w 0x5a221c443002d 0x29b400b47a19732 0x30e06180168f47 0xfa23d2cc33002d) (w 0x86c00b43e9856e 0x1e9e6b480168437 0x5a3d4ca33002d 0x351400b43198632)) (q (w 0x1b6615b86d88f57 0x5a3d6c937002d 0x174c00b47af98ce 0x15a62b480168ba7) (w 0x5a1f9c3f3002d 0xee400b448f891e 0x9fe13f80168773 0x5a325c64b002d))) (q (q (w 0xe2400b42898512 0x17602e80168713 0x5a103c2b7040d 0x2b9c00b40d781ae) (w 0xede1db8016856f 0x5a2dcc5b9002d 0x2c3c00b476b8ed6 0x1ece4b780168f63)) (q (w 0x5a3dbcc6b002d 0xa6400b45798af2 0x101620280168533 0x5a0a6c14d002d) (w 0x139c00b44ed89da 0x5e2a6801689cf 0x15361d088eb199d 0x94243860112b9)))) (q (q (q (w 0x2dc06c4027804e 0x35b438c40b783e2 0x6c44f18c4d04ca 0x152c2e08b5081b3) (w 0x371c20e834883e3 0xd2631b85a51a82 0x2b3c1a486f51045 0x20243f58771103e)) (q (w 0x143c21944878226 0x3ac4c944338a2e 0x32c43fe47b9835a 0x228a3e9c7c10f7b) (w 0x207c69f85c70a2e 0x143c21647ed8fd6 0x247c2d588570686 0x1fac3e9830b0fda))) (q (q (w 0x44c5fe8637035a 0x20243e087b916c2 0xd22216c81f0ee2 0x207c21687d3959e) (w 0x2d8408988090fd6 0x321a216c7710f72 0xc140888117083e 0xe1c24d865d10aa)) (q (w 0x19dc4768291064a 0x44c31b842d1046 0x207c3dc829f16c2 0x1f040d687eb0ee2) (w 0x10b46058750885b 0x41c52d47b98f82 0x2fe41c1828f0e6a 0xc143dc81130cea)))))) (q (q (q (q (q (w 0x6b414f886701a6 0x10b43a888090f82 0x16dc240860c8707 0x11c38c87b10286) (w 0x194411881b70086 0x204c55788b90d66 0x208c60d850f0d9e 0x33840ce8569027a)) (q (w 0x107c2ff8601054a 0x215416e82e1049e 0x1fac40f835d0cba 0x10b43a888090f82) (w 0xe0c3d781130c6e 0x1f041a18771035a 0x6b41c187af0226 0x10b43a881070ee2))) (q (q (w 0xb12023c7910f82 0x1b0a0cec0d5124a 0x44c40f82f1068a 0x6de3b880471406) (w 0x6740db830b1429 0x1a3408988230c6e 0x1d4408f8a030dea 0x11c16a8771103e)) (q (w 0x640480010006 0x1e42001c18310a9 0xa08fc04714ce 0x25cc08f81130302) (w 0x440480d5004e 0x19dc01787908003 0x6b43b880039046 0x1b4c572402f808e)))) (q (q (q (w 0x121423287268303 0x34c0c0891f0912 0xbc2e381868303 0x1fac40f8180830f) (w 0x61c01780011012 0x206a000c11f0226 0x61460d402f8b16 0x15fc0a0881d16e2)) (q (w 0x121c1bc881b0002 0x34c3c88a670226 0x1d42000c809008e 0x6023800101b2) (w 0x2caa06cc7ad0f21 0x1b9c0f8881d0b0a 0x18dc62e8d4115ca 0x20242d287eb103e))) (q (q (w 0x47c00a8112823f 0x6b402385e30ee2 0x206c37480d8802b 0xc0238001002a) (w 0x63b881ad008e 0xe3c8858d1045 0x5627584f306d1 0x54c17289cd01e1)) (q (w 0xbc455c8df4808f 0x1bf46a085eb1bca 0x18dc58e88a31152 0x1d545bd875c81b3) (w 0x60622384c2823f 0x17d416484d51775 0x22e41ce84cc830f 0xf7a0dbc25308da))))) (q (q (q (q (w 0x371c4da88b9073a 0x99c2ef41f18b4a 0x95c13080ac8707 0x1aea130c31b0356) (w 0x15145e5818119fe 0xc24252442d8a42 0x35cc0fd866e88cb 0x185c25785db0b0a)) (q (w 0x7ee1e5862f095a 0x15da236c1c719d9 0x2f7c2d988fd078e 0x11bc543448788de) (w 0x130e29088e2894b 0x15a65ef80e507c9 0x7a2bbc5a501b1 0x11bc58c828118fe))) (q (q (w 0xc44d88180803f 0x6e00d81dc8aff 0x20dc709401f803e 0xcdc42a880709ee) (w 0x301c39141dd8322 0x1c3c0ee85b382de 0x31fc38687110986 0x11bc58c863305aa)) (q (w 0xda200dc01b003e 0x1f7200fcc550bc6 0x210c33b818d0c92 0x116426188950a7e) (w 0x6c67f87c70a36 0x7241ff83a283bb 0x16947108b811bb2 0x210c33a86ba8747)))) (q (q (q (w 0x1b841d187dd0686 0x9c46f8824b0d86 0x21042d2849b05be 0x1dd407e829f03ba) (w 0x11ec04f89b11892 0x2ed4419883d08de 0x33fc3e3851b0ef2 0x145c5fb41dd8036)) (q (w 0xa944b085d10ab6 0x210416e85fb0bfe 0x14fa125c3431066 0x3f4125845902c6) (w 0xe6c05e83cd095e 0x124424a84d31086 0x774302860f0c56 0x33fc28d87c70ef2))) (q (q (w 0x1fcc5da846f0972 0xd0c1a840bd8036 0x2ec3908059007e 0xc43e38605092a) (w 0x260c50883c71086 0x11bc25284b5088e 0x30544c540318036 0x6c3e38db901fa)) (q (w 0x229c30283a70c96 0x31b42b4403f88de 0x11bc10e803f1086 0x2f400f403f8ef2) (w 0xc601f801f8062 0x2ec1ed80530e21 0x160457d83cb0afe 0x87445386050062))))))) (q (q (q (q (q (q (w 0x11bc00f8451074e 0xf345a08a12803f 0x87457085688063 0x11bc45386050062) (w 0x26da01fc451074e 0x16343c340bd90ae 0xb1c1ca40bd817a 0x77609c8d4d01c2)) (q (w 0x353407082c707c9 0x6c05e424b8272 0x4ba01fc03f0986 0xfc27b898b0176) (w 0x229c30280310496 0x11bc22883a7043a 0x2132018c01f0036 0x21c259403f899a))) (q (q (w 0x284404f812f0076 0x12d45028018810f 0x52c4d340bb879a 0x1c441c98a130b1a) (w 0x2ed4237809f03ba 0x3846a680310ace 0x2f600f8139058e 0x12441c981270175)) (q (w 0x38416380bd0c0a 0x7c23781391a9a 0x36e43af40bd8062 0x13343e6414b8e92) (w 0xfc41d41dd8f8a 0x3f40a581dd1816 0x12441cd80310176 0x1054315846f0c0a)))) (q (q (q (w 0x2ed400d801f017a 0x134c2268018803f 0x225429f81630be2 0x12ac02c801f08b2) (w 0xc423783cd0176 0x38d41c9401f8c1e 0x1814248801f0e22 0x21c0728bdf08de)) (q (w 0x6c23780bd01ca 0x146c00e401f8062 0x85c043403f922a 0x1c7c2a084c30e1e) (w 0x181c508803f0036 0x11bc24a8605013e 0x7c24983af0062 0x124c1d7803f0e22))) (q (q (w 0x181404f8a110c0e 0xc4237801f092a 0x7e31b836e8037 0x13bc00d4031854a) (w 0xfe01e87e28037 0x1663f388110659 0x1bca043c4d51bc1 0x33c09d868510de)) (q (w 0x2ee3268488813f 0x2f621881290809 0x4ee4a68a6b0eb5 0x5e20a5c79b07bd) (w 0x864190816182c2 0x5ec0be82dc82c7 0x77601b809482f7 0x206210bcaed1171))))) (q (q (q (q (w 0x92e23d84df0002 0x3462163c2650b39 0x311c48781318262 0x66429d42df81aa) (w 0xd4657c86fa8643 0x8221b7c9930f21 0x7a43c882850c12 0x22cc06e81c51232)) (q (w 0xdbc0638b9f064a 0xeca1b7c36f01d6 0xe4e3b883050f7a 0xe8e12782531231) (w 0x208c5c685a5005d 0x9ac14788190e6a 0xe4c1c0837d0cea 0xbe412836f07fa))) (q (q (w 0xdf418287bd0dd1 0x20941b7802f04fa 0x3ac0ac402f8f22 0xe4e2c5879086df) (w 0x1021d9c0ed17dd 0x77e0ef8565047e 0x221211fcbc30fe1 0x13543c4879f061e)) (q (w 0x186c0ef823f184e 0x10a407883950c46 0xeb41ed842b0792 0x11bc61789ab0b16) (w 0x56211fc8510c2e 0xf24078823f034a 0x30bc42889ab07b6 0x16f41dc423f875a)))) (q (q (q (w 0x3c41ca81df047e 0x186c31183e30792 0x21444d5858707b6 0x552078c3ad185e) (w 0x11bc1ea805f091a 0x26ac1d683db0afa 0x17e61780f110a2 0x3c616085fb0ca1)) (q (w 0x17e1d6805f1aed 0x1a8c18780931135 0x77c2de8565038a 0x123426a89ab0aa2) (w 0x188c1d6861b10a2 0x11c420385dd0892 0x2e6a0efc05f185e 0xe5c3c9853b031a))) (q (q (w 0x10d426a848d03be 0x11c4428805f0aa6 0x162c1d68d77185e 0x362c6fe87e483bf) (w 0x10d43d387930a76 0x19f211fc79109aa 0x108c11f86650f4e 0x177422484250896)) (q (w 0x162c0ef8627080e 0x11c4237805f0aa6 0x214430886170c3e 0x177202fc3b3185e) (w 0x16ea0efc47308e2 0x2efc08c423f82ce 0xefc4d184a08233 0x328a1cac4ff0b86)))))) (q (q (q (q (q (w 0xd9a1d9c5010b82 0x24c3c441bf837e 0x1e1c52180468773 0x23d44fc89d3064a) (w 0x8ec291842f0f3e 0x6c3c88763035e 0x1dfc1dc4047889e 0x8ec291879f0793)) (q (w 0x1d1400d8791089e 0xeb43ca4047808e 0x124c0e2839b19e6 0x372418284630592) (w 0x1e243a2819b189e 0x69c0c0853e8477 0x28fc3ce8d050476 0x1e245ab879f0a46))) (q (q (w 0x11c39484ef0126 0x11e1f6801b0f22 0x18dc049899d0f11 0x10421d6c01b0f22) (w 0xe4410e80c709ba 0x1e7c22c88e30a3a 0xeb60238b4d075a 0x1e5424a8b810a81)) (q (w 0x124c61381df0736 0x24c3c48b4d043a 0x1e240d38dee83bf 0x1e740ef80c70126) (w 0x6c3c88047075a 0xe9c086874487ab 0x14fc28e836906ae 0x31c3c48b4d07aa)))) (q (q (q (w 0x11c1d6879d03be 0xf5600d87910126 0xe6427b8b710f2d 0x1e7c33d86fd0a7a) (w 0x77c2318b4d07aa 0x24c02383ad0f3a 0x3414076823a8733 0x77c1cc845b0e52)) (q (w 0x11c5a680930f12 0x1e52023c3ad0f3a 0x13fc03841df8c46 0x1c602387930f32) (w 0x380c0a280490d1d 0x13641f08109094e 0x1e6466b853510de 0x343c4819f0f16))) (q (q (w 0x1c402387930792 0x1c602387930a06 0x200c11dc1750f3d 0x15042d4878b0f32) (w 0x1d8c023879301e6 0x1e1c03887450556 0x26544fa84a28733 0x290c3d087950a06)) (q (w 0x15040e2839901fa 0x1d143c3829901e6 0x1c6023879300e2 0x1e1c038835b0f11) (w 0x1e24436800c80e3 0x166c03880470f26 0x1c6023879300e2 0x22e421c843704f5))))) (q (q (q (q (w 0x2be438482470d8e 0x37241b3886f099e 0xc3c0cc8bab0a1a 0x1e2c3cc83b90a06) (w 0x1c603880470f26 0x149c29288f70721 0xd9c19787870862 0x11c3c980ed0332)) (q (w 0xe66038879108de 0x1e521d6caf90f11 0x380c5f780b1012e 0x1e5c07e82f70e02) (w 0x2b04243898b181a 0x1e44237878b0f32 0x10e413d40b180e2 0x14e44378a5d04da))) (q (q (w 0x1b1c05884f7099e 0x14341d686890d8a 0x67c64a836d048e 0x1e2418783990e8a) (w 0x1e643cf800d0c56 0x1e4402387930f16 0x2bc410b40b180e2 0xdb427084d9045e)) (q (w 0x22145b4819f0dee 0x133a10bc637061e 0x85c1dc422f89f6 0x1e2c02387930162) (w 0x142453a42178f32 0x125457981de84db 0xb0426a8029016e 0xfbc1508ae90ca6)))) (q (q (q (w 0x18dc237847b0616 0x1d1407680710f22 0x2bca0efc0b1042e 0x2de15f81c9016e) (w 0x2dc2ff82bb0abd 0x1e54249839b08f6 0x11bc26a84950c46 0x1c43c8874501da)) (q (w 0x27146318796816f 0x1e1c21884f71146 0x1bf42d880b70ffa 0x136427081df0f16) (w 0x135424a86230f2a 0x1e4c05880ed08de 0x1e4410b8745008e 0xc3c1dc40b780e2))) (q (q (w 0x21b43c340b7816e 0xc3c3c481a516fa 0x1d1407680b70ca6 0x18dc0388791042e) (w 0x2c602387930162 0x5d43cf825b0c49 0x1c43c8878b0f32 0x1e2402387930162)) (q (w 0x5d43c440478126 0x1e2c3cc817480e3 0x2dc4030879c8127 0x1e22058cd210f12) (w 0x1e3c058800d1a96 0x14846ae40b7808e 0x85e290889483bf 0x85c2a78a3b0721)))))))) (q (q (q (q (q (q (w 0x77e315856703be 0x305a10bc5211749 0xb2212dc521034e 0xaee380865903c2) (w 0xcb43c38d351686 0x66c6278dc9060a 0x1e6422b87291a0a 0xbde3a287890f16)) (q (w 0xe6645c89b50d31 0x1e74290825b05ed 0x2dc3c981df0ce2 0x96e058879f001a) (w 0x14fa1d6c32d0f0d 0x313c39481ab0a42 0x77c338879d0f12 0x1e24627872908b6))) (q (q (w 0x6ae0ef86710f3a 0xeb40da8d350575 0x1e640d58305061e 0x6ae29087890f16) (w 0x60425c819506a1 0x16b42d5879d0f16 0x341421a85ed0bde 0x69c10b853f0e52)) (q (w 0x1e7412d81ab0e8a 0x343c481df0ce2 0x1e4c058879f0a42 0x2c3c840b1816e) (w 0x11c3c780b1016f 0x77e19a8a948163 0x22604480f502f1 0x312058c0b11271)))) (q (q (q (w 0x26d2062c0d3062a 0x1d1428b8b0916e6 0x1e240c681a715e2 0x1e6422c80610a7e) (w 0x13dc6f087290f16 0x11c3c784df0f26 0x85e28b80b082f3 0x16b410b8b890931)) (q (w 0x1e742e080d91836 0x2c43c5879902f2 0x15f43cb80470f1e 0x145c1f041798c6e) (w 0xd1436282178a1e 0x170458e8c1b05e2 0x194c11a878b0f32 0x1e7212dc91f0c6e))) (q (q (w 0x2c40bc825b0b0e 0xdaa0bcc57d0f2e 0x1e4c0d085ed143e 0x35f40c087291a0a) (w 0xbda12dc79d086a 0x79c59f867d0546 0x1d8c2c3879d078e 0x18ac006861708ea)) (q (w 0x13dc2be81790f3e 0x387439442a38162 0x19403d80770e8a 0xa8c25783db01fa) (w 0x13dc1d8858704b6 0x1e243cf862b0162 0x5e423a8617001a 0x380c1398d2484b7))))) (q (q (q (q (w 0x29e41b58e11028a 0x49c19787450d6e 0x2d0c257878701fa 0x96c1cb8043079a) (w 0x1e2c3b1879908ee 0x2c427b80470f1e 0x96e0bc800d0f12 0x34d409184210f0d)) (q (w 0x9ce3c4878b0f32 0x2d740d5831f0f25 0xc14048872906da 0x78416480411af2) (w 0x51406380d300ca 0x1e7c05886b70282 0x1d140bc800d0f12 0x15f43cb80470f1e))) (q (q (w 0xec425683bd01fa 0x3444182730e02 0x2c427b825b181a 0x1060bc879f0c56) (w 0x134c0b48a4905a1 0xadc04883910c82 0x2c427b854703c2 0x2a1c074849b0762)) (q (w 0x9cc380807b01fa 0xcbc3158c0d1106 0x2c427b84310f0e 0x1e7c020800d0f12) (w 0x15ca020c25b02f2 0x1b4c24181450bfa 0x382c06882d91aaa 0x164203dc3e10de6)))) (q (q (q (w 0x2c627e80918332 0x11c3c78041016d 0x440b382628083 0x2464025849a82d3) (w 0xa7c64782de8097 0x2420bcc30f092e 0x382a048c4fd0a0e 0xc720d5c48907f2)) (q (w 0x2b4427e8c0f08ba 0x105c29881e31792 0x13542a8878b0f32 0x2654023878f0082) (w 0xc843c3804109aa 0x26520f0c04109aa 0x96e02084d509ee 0x1e2c20b830f0471))) (q (q (w 0x10426a853b0a6a 0x16e40b442398332 0x18542068409076e 0x19f417f8b3f09ea) (w 0x161c668857d0c5a 0x14b4020825b0472 0x11c049879f06ba 0x253c3c8409383c2)) (q (w 0x24e02084d50126 0x1e2400688c90081 0x1bc44c441698126 0x1e1a0f0c5c10bf2) (w 0x31c0d28b7d1502 0x13542e081e1090a 0x34030879d0082 0x24c3c480470f1e)))))) (q (w 0x8e63a2857d0f2e 0x1e5c3c385c11501 0x5a411c862f0c66 0x1e4400680610f3a) (w 0x1e3c00580930f12 0x93808e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1013427578131193942),(1,14362214486),(2,139649050722388),(5,712789),(6,12953387134),(8,140200551833772),(9,119860593524869),(10,131956228137166),(11,5460745208107767603252),(12,119860593524871),(13,15101255893),(14,119860593524883),(15,38387195144353520189653036),(19,3136185197056112009221),(23,64684652513255174208929847),(24,314467902622544037393436401708),(26,1099002018432041113),(28,7181353014),(29,1108009218089869462),(30,16107708528),(31,16107044928),(32,15369732264),(35,1745064),(37,34088551882759),(39,2292184664666189700692594349408295),(42,104465886683271),(43,14647097636781151133702),(44,954809304853438489),(45,13825794191),(46,1148524020133584948),(47,15369674905),(48,16174817448),(49,131956429299824),(52,117657945415704),(56,7084306398867968761922),(61,144296839413392407836697261576521259417625),(67,123709957480541),(68,8117414157132810461236),(71,117661972496408),(72,2271892350030734539419918895956033),(73,15369306209),(75,144296839433610434885571216589253932892164),(77,1098981675117879348),(79,1182071540700742911100902374766373612128714758),(81,14499438108649850052614),(82,56630687965263),(83,1248986025297982627979650956592885315473129476),(84,67076719624269),(85,7674638263316085088398),(88,18611342131451777346927976695854547009),(89,869299743725289634),(91,14362673237),(93,490939093191467028),(94,67103315953355358341333044),(95,508942495712141344),(97,1026902637650149428),(98,490939092184629273),(107,74357940782199408342237236),(108,4685981961960507129922),(109,134155117174932),(111,84122639949876),(113,10000425012),(115,117107988783156),(117,10268876852),(119,84122639835188),(120,59377654865940),(121,117108257234996),(122,10000310324),(124,14295408692),(125,117107988668468),(127,139652204838999),(129,1108009218089869447),(134,123709353918617),(137,139652339761278),(138,3210111805282712813593),(140,3911173667720197144601),(142,2028404388097684947838993942331398),(143,8855464059663072854040),(152,262473513872351470606270898180),(153,26296461114090893613383687),(154,123159530176599),(155,963868736682508340),(157,33853317532955387902656532),(158,103365435498548),(159,5172482445580949881309593787973768),(165,153825244167971893765373260116539115667460),(166,7859002109165579575348),(175,454917993894682649),(176,6936813529216345849996),(177,7121222423158285549708),(178,508967237811191853),(179,1080982120351064196),(181,8302003219251651166355),(183,12886237208),(185,109414360350817),(186,572015433302425665),(187,33853834095849140845469721),(188,262473515053073712206959796277),(189,30239925477403),(192,131956496613585),(195,564557483626481959003109498932),(196,14295867545),(206,46733271146501),(213,262471096758663081733174534164),(217,125908443512918),(218,1013428127350055047),(219,1405100773582466149127022412990621579859148844),(220,382835107532316694),(221,14647012062339038109700),(223,14905541226988472598560),(224,77078097798420454123036742),(225,67074571878445),(229,1315079681447600132),(230,1315106069726666756),(231,95119098552372),(232,1099002018432434324),(233,35737819324452),(234,92919806599220),(235,125905424130100),(236,1080990367359500350),(237,4685968442364458082324),(238,918828893057712269),(239,572019281391788079),(240,9076766428011556560979),(241,53332018831392),(242,1026915284316102788),(243,981902929958592674),(247,4685887361076544569390),(248,2292174759029480501603294006067244),(252,1040432131183157383),(253,1148544913472413903),(254,572015433302581314),(255,9408924951215812640820),(256,132506252222647),(257,572019281995808830),(259,105561304424501),(262,314470321470447075263718572076),(265,1769972931565568044),(267,15053115179580162408514),(269,74356059200793092361044020),(270,123709353992340),(271,382841706414252057),(272,508942496181723153),(273,1010193228122421060965390368800),(274,35737819324436),(275,102266259734690),(278,77380661380305079072579744),(279,69825498669088),(283,9002970490149880438836),(285,9371702652462476836929),(287,8855405533766356074548),(288,29319956421403912176050209),(289,126458200227942),(290,508962288934813749),(293,963876429371195477),(294,5192928282312693481392688195829852),(296,572013781216280623),(298,138003005079700),(300,105016045478050),(303,1107986125392363572),(304,557135888794662534491845754932),(306,824242854582845526),(307,1108016912255041711),(308,16040190086),(310,8523620411),(312,62129185398829),(315,67625804152854),(319,761192459397013556),(320,123708011634800),(324,9408663729242681434164),(325,1148524020133707923),(326,1080982118807576628),(330,69825498619970),(332,959367336950964276),(333,14966317121),(340,97926681165491703145660485),(341,12282388532),(342,12550823988),(343,12013690932),(346,7748474768760792842387),(355,77076142267887915081842740),(356,103365100077108),(357,1098981675118133300),(358,1098981675118002228),(359,1098976176620339252),(361,11610923060),(364,15089819494548301324294),(365,572008833883758630),(370,104465886920854),(374,1107989974219931700),(375,53332421566486),(377,33539064520726),(378,17115859204334154003858513770737483795),(380,58280626544665),(382,247727118711201797),(395,436896998315434009),(396,1040432130579152948),(397,103915527094324),(401,12684992564),(406,477417848747515929),(413,2292174757820739162940197520326660),(420,314470926044055357021697359925),(421,1148524020670759074),(425,1148522920622260386),(427,47833118089236),(429,117110941868084),(431,122105677222655503794348064),(432,14905541226988472623148),(436,131956026753228),(439,87971198992436),(440,62126769496081),(441,62128917282833),(442,490925348289355796),(443,932352885274058885),(444,69822545502228),(445,6752301057431852613767),(447,59377990410291),(449,74357793419941843433873586),(452,117110606028852),(454,69825498636355),(456,119860593524904),(457,15369683030),(458,508963389251969103),(460,2150145891370613264440178894028844),(463,459410047710519335),(465,61026586763311),(466,1468220762757849094),(468,1031448024155627655),(469,869299194305052817),(473,4685981958111478079510),(474,981901830580764805),(477,9002970490149544894533),(481,8187912261),(482,13503584177088541343790),(488,9408852910117939150934),(489,72544072572557129944342660),(491,9445881514500583710918),(492,2576128490155799620174094440808492),(495,62129185718340),(496,15053020595190753755202),(499,172882219972604732199567167914137377931330),(500,8264825944947502260245),(501,932334193106534532),(504,144296838723706290810476723457673614516228),(505,783716505988833332),(506,262470492258846274375257702421),(512,572017630178107414),(514,7785390790849267400756),(517,5645379307867451392055),(522,123709488275508),(524,8523489359),(525,8523472967),(526,572024230469533743),(531,172882219972604732199567167914137847611424),(534,1153061707440644256),(536,999917328870596761),(537,38387305910391853193617452),(542,53331481591825),(543,7822243730107432730708),(545,135802303840308),(546,831929559901757939104627564577),(562,1842030526073380910),(564,1153045214564884640),(566,508963389520125997),(572,55531914272813),(575,8523702366),(581,262473817284528615862038634516),(583,959370086669557812),(585,120960574849172),(589,34088551882774),(591,51682885550105),(594,140202162692303),(596,436899746759172128),(599,122060220711062),(600,486424497910882324),(602,123709488226454),(603,77078097879504493567467682),(607,441403896880578610),(610,122602056810528),(611,7121298993149788831904),(612,17614096554156082120668584334258864148),(613,123709958037649),(614,62129320009796),(615,53332622925856),(616,122608030015634),(627,968366838886064180),(630,954845043612090420),(636,117110941712436),(642,572024229798355023),(645,69825095983126),(646,35737685041184),(652,32040297616812779986280454),(655,53330676473909),(660,123160269340877),(661,8855405513423243591812),(672,16443416628),(673,959348092074500156),(675,16443547700),(678,454910295165534213),(679,77380661402831324217827543),(682,4501496501875354517541),(683,106113140850740),(688,9445881489758954471577),(689,486444289657118765),(692,8117526771863647330438),(698,7084306379625105629209),(699,4685981961960372871234),(700,74356280534688833165500468),(712,18611342131450266005122966177324736544),(715,52231030382612),(717,53332152950839),(719,131955690741894),(720,1153045213960839328),(721,968391031027605556),(724,1098976177224319028),(729,64986847011609844342243352),(730,9408663730892552978484),(743,110621398517234025747955790),(745,77076068480920418350432308),(746,1098981675453546548),(748,959364588843057204),(752,105015844151461),(761,131956496638158),(773,436895897126084633),(777,1153027620096778385),(784,67073766473773),(786,120960709206068),(788,35738289086481),(798,4685909891718998056985),(802,9445602263833949544608),(803,4169459615997910360143),(805,990909030104334388),(819,69825498677273),(820,8302025731200527794228),(821,1153061708313116862),(822,125355601207437),(825,9002898420460879396916),(831,1751936540138848260),(832,69822679662617),(833,1769950938648330244),(834,1787965337157812228),(835,2292179711394395754880083071205420),(837,1823994134176776196),(839,1842008532686258180),(840,508962289740324932),(843,3252489),(845,262463238002884740209696759812),(846,51682885427219),(847,25389877416323669033009156),(848,77378373745313420347080756),(850,72542264440274665255387161),(852,3219749),(853,3252517),(854,69826370846771),(855,10847149441632870776838),(856,3350821),(858,3252519),(862,14646976032994075500562),(863,69824827506767),(864,1783483730447679532),(865,1819512527466643500),(866,1842030525603495980),(869,14610325736477352624144),(870,262470492258846274375257702404),(871,14499618272979467206722),(872,2150158273189152981948456065581074),(873,1787965337627713540),(874,6752310062980900307046),(876,8855121764102300934165),(877,463926291318824992),(878,314470623812604946517932359740),(879,3252549),(881,67626206666772),(883,3252551),(884,12953559092),(885,3318087),(886,968358592548855860),(887,14942340130748496445506),(889,14610298737421724516418),(892,3318097),(893,279808000370424893023302664236),(894,8523710524),(895,2068969203677620439441654931308548),(896,92368775725188),(897,959348643239321652),(898,172882219891450331054649270457350421430318),(900,1751958533525987372),(901,495452590436704303),(902,864771401797632064),(904,131951194325124),(905,277331515939669825596911108140),(906,240188176235980160128348815392),(909,77077138554231571340345476),(913,684627416702812184),(917,4132507568408065663029),(920,1008886589873487968),(926,6752080350259691896919),(927,125906027847732),(931,990898031229607988),(934,17614360195764928077464281604348329988),(944,62129789706317),(946,1031424931324395572),(947,140198672515126),(949,959348643239198744),(950,990910129816936500),(953,135802303709236),(955,959372834844647476),(957,968374535937269895),(958,30226281806164425760096260),(960,33854018585804027250196524),(961,968361891083739188),(962,959367337286344756),(966,7084373967159050666048),(977,631417429234187241342173872180),(978,666594874036551732),(979,1031430429486555188),(980,684629065969598488),(981,7121226928957875716148),(982,1031427681043161140),(984,131951395651636),(985,137999716352052),(986,572024230267854903),(987,846766900167876660),(997,67076987822125),(1001,38387564214362226198855733),(1008,123314344729317302069723202),(1012,7268841412844082880644),(1017,67),(1019,508963389318815791),(1020,67076719550524),(1022,32989040254996),(1025,9408663734191759048854),(1027,69823350931488),(1033,34156176199688194714189870),(1046,1013431426019229760),(1055,725163660230246464),(1063,35738154885152),(1066,8523595838),(1067,8523595831),(1069,779213455983067284),(1070,5704917069),(1071,609136323133165828765366542398),(1073,53332152991769),(1078,8523620407),(1079,53332622811168),(1080,9408852905718818807991),(1081,391843406298685460),(1082,62128917241873),(1083,463924641380319239),(1085,69825297047574),(1086,51682885394454),(1087,47832917008437),(1088,572019282331312175),(1090,8523579452),(1091,5839020087),(1092,69824827531319),(1098,1153054010859307228),(1099,2150185511495946056326714382131204),(1100,119988322814695145096814596),(1101,12885721152),(1102,12885737536),(1103,10201382936),(1104,127008023134358),(1105,8523726942),(1108,8523726910),(1109,869299194305052825),(1110,117108257243269),(1111,69825297129527),(1112,869296994543542434),(1113,30240126828564),(1115,62129655373872),(1116,262470492037476332793191841836),(1117,968374537145360519),(1119,1783476034336047136),(1121,968383332164452484),(1122,144128933447737351),(1123,1107986125593690175),(1124,121504558489625),(1128,382851049645481989),(1130,572019281996005438),(1133,14295867539),(1135,7895931627206777421888),(1136,88520954478656),(1137,1148550411231936732),(1140,69827176546401),(1143,1040453574143418566),(1145,9371914363979785339006),(1147,14295867540),(1148,720660063086346385),(1149,14832607354),(1150,121510330744965),(1151,87971198992517),(1152,6510272579),(1153,2271904730338006202848682145497134),(1154,69823350833184),(1155,69825498456112),(1157,4021845122213212553269),(1159,32989040255012),(1167,8523710556),(1168,727942899239168359479124606999),(1169,17614238560735380151424584671998345233),(1171,4685909894469454929945),(1172,1080989267109191734),(1173,1148555905367113890),(1175,508960090515308561),(1176,117110941622422),(1181,262470492037476332790977060868),(1183,8523726903),(1186,67623992074260),(1187,414377899324776473),(1190,59379802611732),(1191,53332488675393),(1195,9408947493954839863391),(1196,30238717452308),(1199,7248289851),(1200,69825297104947),(1201,69825498578969),(1202,30239925518361),(1204,35737819201561),(1205,30240126844950),(1208,67077793423452),(1210,105562780213273),(1211,1108003719926767639),(1218,35737819324454),(1220,9076798001587258450003),(1221,1108007568553975958),(1222,67077793030189),(1225,92919471218836),(1226,53332622934081),(1227,69825498677280),(1228,120960574455877),(1234,572024230469492830),(1236,32039153918684608174850087),(1238,69825498374169),(1239,9076667379610442629270),(1240,1108009218089869510),(1242,262471398990104467996261335084),(1244,9408965501208202059959),(1246,60480052568102),(1247,9445746381770133455010),(1248,508960090381033489),(1250,314470321470415540720478142508),(1251,7181320242),(1255,572019281996062758),(1256,118208238657671),(1257,8523538487),(1261,436884902009765913),(1263,9445818456958974943392),(1264,1153045214363574432),(1265,10738671749),(1266,67077793423420),(1268,87971199107205),(1269,7248552027),(1270,1148541614467260563),(1275,8855473099851636269140),(1276,8523538494),(1278,15301697604),(1280,2150170652589545835751205056823317),(1283,1148541614467629206),(1285,3689691126249694732292),(1287,1144019871287713966),(1288,1108009217821393103),(1291,1148541614467727510),(1292,17614360195764928077432756408097587204),(1293,62129655373895),(1294,118209782268051),(1302,8523538497),(1306,139650191073343),(1307,47833118335029),(1308,508942496181780497),(1311,1148550411231920335),(1320,59380406648868),(1322,382843355748802580),(1323,869296994543485073),(1324,846764701010518156),(1326,123314603042287727034376258),(1328,508967237811183693),(1329,53332488708128),(1330,69825297047577),(1332,7584178224),(1335,34088551653395),(1336,108309479465020),(1337,572010485097603104),(1338,8523595835),(1339,53332421550112),(1340,46731391868947),(1342,32038895677780574549164076),(1343,1026918033095172228),(1348,131949919002691),(1349,572019281996062790),(1350,17613609744134922034277388468646780950),(1351,508960088569397265),(1352,936845490254913669),(1353,508960090381459488),(1355,2150175605558407404426254113701913),(1356,4501446957881608413234),(1357,34088551858201),(1358,62129185767492),(1359,15301746755),(1360,53332018855968),(1361,876604),(1362,69826572492860),(1364,3984911086274843361324),(1366,508962289740324900),(1368,69825297096763),(1369,876636),(1370,6174507067),(1371,9408965508355497582782),(1372,69827176046639),(1373,88255274473445787856699396),(1375,277330608654923736974124138512),(1376,127008492937429),(1377,3099395315889445421062),(1378,508966138030858257),(1379,1008890439170834528),(1380,56629546868774),(1383,6778691661),(1384,6174548027),(1386,56631627227183),(1387,59380540940324),(1388,262473817100029646078455365636),(1390,463924644199129120),(1392,1966243),(1393,59380540940356),(1394,14610298739071461736514),(1396,3959857188),(1397,3800484196624749502471),(1398,572024229395554336),(1399,6778396717),(1400,69823350923296),(1401,4021845122763840700453),(1404,4362559520),(1406,8523620414),(1409,1783483730917580844),(1410,118207567093831),(1411,55531042119757),(1412,4362461201),(1413,7181475908),(1414,132504036868160),(1416,2271899778577775274351287710793772),(1418,571992890025566240),(1420,118211594346631),(1422,67077793497165),(1423,1008885487811174433),(1426,14228455511),(1427,53332622876704),(1428,14905446628856175190060),(1430,69822679760921),(1435,486444291670548557),(1438,62126769414176),(1439,633902378359595187678180262094),(1441,122060220588167),(1445,4685932398172464201781),(1447,35737819299865),(1448,12027772588649064611918),(1450,463906499438460975),(1452,144296838723706290810476723457673614475268),(1453,56631426162767),(1455,53331683303456),(1457,140202431144134),(1459,454914145603756037),(1460,67077457584181),(1464,69826572509278),(1465,35737148006417),(1471,4501275802401721557015),(1474,53332153090070),(1476,69827176570927),(1477,968382783818088601),(1479,163),(1480,572019281996030017),(1481,1031445275242807444),(1482,1260136400224025753728053108804600303204999200),(1485,87971199090823),(1487,140200686117036),(1492,92369245610118),(1493,53332153073729),(1495,74357424264358147099312296),(1497,572019281391935567),(1499,77380661294713593589498018),(1500,139649251811423),(1503,6107619353),(1505,77078245444448234050519202),(1507,53332421566496),(1511,391858252256043033),(1515,6510256195),(1516,436884899660742676),(1517,62128917299217),(1519,14765695109),(1520,7248584771),(1522,9408852908469007302810),(1523,83017490423861),(1525,1013430876867518624),(1526,5839020054),(1527,125908377288852),(1528,7248511027),(1529,92919001432212),(1531,279807395833728110513388732462),(1534,69822679785517),(1535,1108003719927685270),(1537,1098995421161300116),(1538,35738289086496),(1540,6376087612),(1541,69822679785497),(1542,1108007568553951367),(1543,53330676473904),(1544,135252682399907),(1545,572019281996030039),(1547,123709957972128),(1549,69826572509246),(1553,35738154885145),(1554,15089945617330784911409),(1555,125908847075476),(1560,8523374642),(1562,936857587298803845),(1563,67077793128493),(1564,571992890495377430),(1567,127008022667411),(1568,83017289097266),(1569,53332488675353),(1575,508942496047505425),(1577,1148524020133838998),(1579,117661972824128),(1582,69826572492892),(1583,508942496047562769),(1594,1040435979809603750),(1596,10847149439983603335174),(1597,69823350931481),(1598,53332018757692),(1603,20272877106370138091793196425368715270),(1605,62127776047141),(1606,9408852905718818726041),(1607,50581092057133),(1608,131957436235919),(1609,32989308690452),(1610,436884902144024601),(1611,69822218338743175975985174),(1614,117108727029896),(1615,69825767161901),(1616,72846082459332233862955144),(1618,123314603042289926527393858),(1619,69826371133527),(1620,53332153114644),(1622,572010484829003831),(1623,3763527634444456501268),(1627,508960089911697440),(1630,69825498677313),(1634,761196308224704645),(1636,123706870472837),(1637,292763115857379348),(1638,123314344747336099095494722),(1639,454892702778163205),(1641,391843405828882440),(1642,1324087980348203017),(1643,51682885181459),(1645,508962289807368260),(1646,35737819324441),(1649,8412580058565710635033),(1652,69825632854041),(1653,3984951635166512840726),(1654,62129320009764),(1657,62129185521700),(1659,62127776063527),(1662,67076383842349),(1663,127008694296791),(1664,572019281995980887),(1665,69826371051545),(1666,756683909819277361),(1667,572017629976780822),(1670,47833118089224),(1674,8523620417),(1679,51682885550135),(1681,2150158272886700134584118252052486),(1682,2435051291319650533380),(1683,139650796011693),(1685,1008926177124515936),(1689,572013781216305199),(1690,122060220588179),(1691,9445746396615688069273),(1692,8191322730618124664967),(1694,262472305979671137239970709570),(1696,572024230469533775),(1697,3984951620871116988437),(1701,53332622876737),(1702,120960574496901),(1704,391847256133115929),(1705,69824827506713),(1707,382835107062530056),(1708,53332018872340),(1715,9076766458802244731033),(1719,87971199082632),(1720,508963389520404559),(1722,959354691828908165),(1723,120960574849177),(1725,1013427027099984005),(1727,423386197419933721),(1728,4685909891719534927897),(1729,2150158270771006118244576951386156),(1730,720660063086248069),(1734,968391028141875336),(1736,968374535937269896),(1738,69823350833177),(1740,427876053151957025),(1741,35738289086512),(1743,55531914371117),(1745,117108727029910),(1748,69826371108911),(1749,544757999337699798199070425220),(1753,486444291267665941),(1754,15089914069593136472110),(1757,436895897461628953),(1761,15089733919008555704326),(1763,7248502869),(1764,35737685065760),(1765,144296838723706290810587421937615168020501),(1768,122407539720160235898421252),(1769,69823350874137),(1771,6107603012),(1772,59379802447925),(1774,382843355748802585),(1775,59380405968901),(1776,123709958094993),(1778,7248535643),(1781,463922444504342535),(1782,824228558381310039),(1784,7248240693),(1785,8264902537481343279200),(1792,62126769553453),(1793,17593863946245),(1795,262473817100029646079260827668),(1797,262471096758649569834780794900),(1804,2292179711394285029385142635282476),(1805,9445746381771072979106),(1807,2150158270771006118244577152737324),(1808,35737685082148),(1816,53332488618047),(1819,119687788505281716136804385),(1820,5387097861545668386849)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2720568 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe420b4c0471649 0x1e4c02084f109d2 0x5ac38042398126 0x1d8c278873f036a) (w 0x1e4404987930082 0xcb20b5c2ab02d2 0x7ba0dac78b0f32 0x18400681d90682)) (q (w 0x5ac3c381b50f12 0x1d142be804109aa 0x17040c281da82d7 0x340ec879d0282) (w 0x15f43cb84d500c2 0x11c3c7816b01a6 0x12d407e80410e8a 0x1e4404987930472))) (q (q (w 0x11c3c7857502d2 0x5ac3a2804109aa 0x1c041d88c3482d7 0x79c22384b50246) (w 0xea427884e90472 0x1e4c0b4879102d6 0x1063b180410126 0x69c09189e30e01)) (q (w 0x27440d38ba902a6 0x37645ca4093834e 0x137c3488aad167a 0x1c020b4c1990b4a) (w 0x5ae61f89e313a2 0x1e2c3cc806100e1 0x286a038c0930f26 0x2a2c53083e70b4a)))) (q (q (q (w 0x1e64038879d0b82 0x1e542a5849d0f16 0x1e4c020816b0f2e 0x1042c740718126) (w 0x2446a5418582d6 0x1e2c3cc84df159e 0x1040b587970f2a 0x11c3c780930f26)) (q (w 0x178c038800d0f12 0x242c63e4071830a 0x5ae26f830f1bb2 0x2b14194850717ed) (w 0x135c5478b0917b6 0x1e2c3ce84410a76 0x11c3c780410f2a 0x11c550878e830b))) (q (q (w 0x1c5c1e28b50836b 0x6d458386cf0dca 0x152c5848a7715ba 0x6142f185810f2e) (w 0x68c3c4872902ea 0x1e64038818d034a 0x1e54023878f0f16 0x24c3c9849d0082)) (q (w 0x2d6c53b8abe80e3 0x1e2c3cc853b160e 0x1e5c2a580470f1e 0x242049c0410f2a) (w 0x16043cb8093087a 0x67c2f184df164e 0x11c3c780610f12 0x1c43a287990f16))))) (q (q (q (q (w 0x197c23282168127 0x22a41248acf06ce 0xcdc0c88637120a 0x1e543c58799030b) (w 0x1d14023878f0082 0x1e7c030878900e2 0x79c2eb83d680c3 0x14f427884e90722)) (q (w 0x116403085210ce2 0x1863b180930f26 0x1042f981fb0b1d 0x17aa049c52100c2) (w 0x2dcc6e388b7036e 0x6342d28af906d6 0x378429f87291a0a 0x1e3c3c587990126))) (q (q (w 0x1d140208795008e 0x1e24030879d00e2 0x24e2908657001a 0x116c68285a50bdd) (w 0x1043ca8093086a 0x343c480610f3a 0x107c36740938cae 0xcec34a85390bd2)) (q (w 0x1146ef84d700d6 0x32dc0a081470916 0x24c0b48792836b 0x1e6432b800d0f12) (w 0x1e3c02087950f16 0x36030879d008e 0x24e3cc878b0476 0x5a62a585c1084d)))) (q (q (q (w 0x198421b863f07b1 0x1e2c3cc85390cb6 0x1e540b28cb714e6 0x1424023878f0082) (w 0x1843ce800d0f3e 0x7660068bb8836f 0x17942ad84810369 0x76449785350a72)) (q (w 0x1e543c58799036e 0x1e3c030879d0082 0x6de0388745008e 0x34411f88990f0d) (w 0xc940d481b50112 0x197c39484d50bca 0x17fc49785350a72 0x2bb4379815f0dd2))) (q (q (w 0x7a465b8a730bee 0x5cc31785bf0af6 0x5a43cb81b70a92 0x1c43a280930f12) (w 0x1843ce800d0f3e 0x1e3c0208795093a 0x2ee43cc878b008e 0x6dc2fb88e9001a)) (q (w 0x1d140c9800d0f3e 0x135462e408980e2 0x5a602087950127 0xc9411f80f5030d) (w 0x13dc42b88550f0e 0x1e5c67f81810a7e 0xd2406c83050b82 0x5a42d28acf154a)))))) (q (q (q (q (q (w 0x1e3c3c58799035a 0x1e740208795008e 0x1e4c006879f00c2 0x66c48240418112) (w 0xa6c6f087291a0a 0x2243c980710e8a 0x1843ce80410f12 0x1e740b4800d0f3e)) (q (w 0x36006879f00c2 0x257c4408d4103e1 0x169431b8041986e 0x1c637482c880c3) (w 0x158a044c0d50a99 0x3405b4169846a 0x2562006c0470f1e 0x9f40064047831a))) (q (q (w 0x5ce0ea82c8816f 0x4763f9829f0239 0x1c8a0c3c33910fd 0xb9a0cdc8bb0256) (w 0x6d6155862d0ba6 0x320dbca2d0e95 0x6dc3af41d98eca 0xc643c2819a836f)) (q (w 0x27e43a8419b8556 0xd3c3af83250036 0x76c57e875283b7 0x76e1a7875f064a) (w 0x320f7c5890019 0x1fcc3e941fb8b16 0x1ea43d542358eb2 0xaac3a181cf1176)))) (q (q (q (w 0x8043ae8235001a 0x1d543a7800b0ea2 0x8040fe87528403 0x1d7c0ed874f03f6) (w 0x1fcc1a7834d0166 0x1d720edc7590e86 0x2d424242018b02 0x271426086030d7a)) (q (w 0x16c418783090d82 0x247c44285cd0b5e 0x1d5c2a588551152 0xc943ac87f30402) (w 0x18dc0ed874b05aa 0xd940ca827a816b 0x26d4364846515e2 0x173464f86cf07c2))) (q (q (w 0x1d5c2a588a90b96 0x1d2c19287590fe6 0x2d42c084db09c6 0x1d5205ac75d03b6) (w 0x2d605a875d0b0e 0xaac2a080f90599 0x1d2c3298305061e 0x2d43a7863703b6)) (q (w 0x1d4420a87528403 0xc3c18481b7041a 0x8d632b874b0fe6 0x1bf4201852f1a79) (w 0x80425d823506ce 0x215445481c30b96 0x1d2c19287590fe6 0x2d43a7863703b6))))) (q (q (q (q (w 0x1d440cd800c8403 0x1d2c3f98b4b036e 0x1d3c10087570cae 0x2d60ed8325016a) (w 0x105445c84e10ea5 0x31744af8de50e9e 0x1d443aa85a500c2 0x1d5c0db857d1c02)) (q (w 0x107c2e085c91696 0x195c05a88551152 0x1d2c19287590fe6 0xc6c2ea406183b6) (w 0x2d62a0874301f2 0x66e362870709c9 0x257c137863907fe 0x6646cd8b691bb2))) (q (q (w 0x2d4187811f06ce 0x8a41aa87590e9e 0x16942f1874306a6 0x1d2c030875f0eaa) (w 0x91208fc32503b6 0x4b43d84201861e 0x80400685d30632 0x1d7c3aa85e30e86)) (q (w 0x1d440ed874b00c2 0x47e0fd811f0016 0x18e41ff81990335 0x2da46ec836704de) (w 0x11ec05a830f1b36 0x1d542d2895f0eb2 0x9bc4d440b58e96 0x1bec2f585710ade)))) (q (q (q (w 0x2d43a78dc7073a 0x152c2d284cd12be 0xb543ac87f30eaa 0x14846f040b58e96) (w 0x297420987530be6 0x9bc39286c51172 0x1bec2f585e904f2 0x66e2f187590fe6)) (q (w 0x2d211ac7ad0019 0x8a408f875703f6 0x1d7c1aa874306a6 0x2d619281db00c2) (w 0x8b429184d50499 0x2bc028809d04d2 0x117c338808b0156 0x65413587530e4a))) (q (q (w 0xd9c1b2818d0332 0x1d3c45d806880a3 0x1d0c2e985d90f52 0xc3c00682ab06aa) (w 0x76c3a5832500a2 0x1d0c1a983550c5a 0x2d43ae80610ebe 0x1860fb800c80a3)) (q (w 0x2532034c5830019 0x42c33f409d89be 0x137c3df40ab8202 0x1efc00587c0823f) (w 0x7de0d88cc483b7 0x32116c07f0019 0x2ae458a42398b1a 0x1bbc1f081bf08ca))))))) (q (q (q (q (q (q (w 0x18dc0d0843d045e 0x6fe01787c08343 0x1f5a117c7770019 0xd6c404423b834a) (w 0xb1c07787a50496 0x195c001802f0f82 0x9263eb83931036 0x206c1258c5d0005)) (q (w 0x8ec124424d8726 0x8bc404423b904a 0x8be1ae823b049a 0x3211dc1271261) (w 0x37cc006424983aa 0x32007c00f0aae 0x7dc006424d82e6 0x1c42007c0ef001e))) (q (q (w 0x6c43c181f78472 0x96c3c1873084b7 0x32007c22f001e 0x2384007425b839e) (w 0x1bc006400f86ba 0x98e11c882e80df 0x9a64148581105d 0x27420ebc1d70019)) (q (w 0x3e117800f034a 0x9ce33b8283070d 0x20ea038c0eb00e1 0x304295427d910a) (w 0xab43218303029e 0xd2c1be88b1040a 0x6940388173039e 0x81657080eb0dd2)))) (q (q (q (w 0x2b8446184c5095d 0x139c0c680ef0292 0x342c682048293 0x1a843a34205845e) (w 0x19e407586e9034a 0x2fca141c4d50a5a 0x9f20b9c1730a56 0xfc0b983050f4a)) (q (w 0x139c146858b0292 0x3410282390506 0x3e007822f06ba 0xe1c1c082ad0bc1) (w 0x1c60d280710f4e 0xc0a0a4c12904bd 0x8240064173855a 0x826077824c840b))) (q (q (w 0x8be30386190599 0x157407e85fd1709 0x3c0e285a502a6 0x2c406424d834a) (w 0x3c126813484fb 0x6940ff827d00c6 0x123c16481bd0f46 0x18e00782cd0a8e)) (q (w 0x5c442d8a5703b9 0x198c29484d106fa 0x58a09ac645037a 0x4d43378b9f047a) (w 0x1dcc007849d034a 0xb240de87a3045e 0x4d603182af055a 0x202a0b1c25b173d))))) (q (q (q (q (w 0x97445541dd8a06 0xab416481bd044e 0xb2412d813500c6 0x1f0a031c2c902c6) (w 0x184c04a413593a6 0x5c401b866d081e 0x191435082190e8e 0xde0d282c900e2)) (q (w 0xde01b80630cf1 0x29fc0f28d2706f9 0x1c4416681210a8e 0x5640a98033026e) (w 0xb24007849d1736 0x264c01b81b100c6 0x1c42007c0370362 0xce5cd81590066))) (q (q (w 0x3e006858d001d 0xde0d889930019 0x32007c6e9001d 0x3ac00740638436) (w 0xd742c6803e801f 0xaac0fc4071801a 0x13c422a8d36812b 0x58e2888d82826f)) (q (w 0x51c080810b1a49 0x107c3c0410b8282 0x17ec4b087b502e3 0xb9c0f9831a837b) (w 0x5820f2c2ab1822 0x864191808b14b2 0x1c8c060817282c3 0x58409e822f044e)))) (q (q (q (w 0x6d417681e503e6 0x5ce31687a90ba6 0xd4c14381cf06f5 0x5cc0fa806d05ce) (w 0xaac0ca8725001a 0xd740b7862d031a 0x8540e783f280db 0xa4c02d8ca082e7)) (q (w 0x1fc388873107d6 0x16d4173812104fe 0x18b4155817306a6 0xa240cc835d02de) (w 0xb8c0f2405b80da 0x1e43db814f027e 0x63415580ef03aa 0x37c0a9407f8c5a))) (q (q (w 0x63403f8e390242 0xd740b7805b0512 0x10fa02dc00d00da 0x16a036c7e9021a) (w 0x6443a9405b8322 0x2c399407f8332 0x54a09fc1950e6a 0x1b20a7c18d01d6)) (q (w 0x4fa036c2650016 0x4a40368075029a 0xd7409c816f029e 0x1b60c680eb02b2) (w 0x2c7a03ac1990e61 0x9fc3c9413f8332 0x48403a813f0332 0x3203ac06d024a)))))) (q (q (q (q (q (w 0x3ac47c414d9176 0x6340368075027e 0x2ebc2c0829680db 0x2a441308257027a) (w 0x4b4391807708b6 0xbb417381610256 0x5bc0c682ab00a2 0x1d4431981950e4a)) (q (w 0x1fc1ae805b036e 0x1ea203ac19100da 0x6dc3a88075029a 0x16c1ae82ab0322) (w 0xaac0a6405b80da 0x1d60fa800c80db 0x213441d84cd1085 0x22e452e8b5e80ef))) (q (q (w 0x4f60cc830d1b6a 0x25620a6c1751015 0x11640c0414f8326 0x5be07c84ec82c3) (w 0x81a0b9c52107a1 0x18ac2a741818b32 0x6d60078404832b 0xf4a07bc0f70769)) (q (w 0x164c38941b795c2 0x2f600780bc839f 0x28020eac541046d 0x165448141e5871e) (w 0x7e62c98b1083eb 0xfd20ffc38b0d99 0x35466742078716 0x86618784b0842b)))) (q (q (q (w 0x2baa013c0d1004d 0x1d9c401421b8a96 0x32117c2ab05aa 0xa3c0064237850a) (w 0x936148800c847b 0x3212bc5850019 0x21400640838106 0x1e603c800c810b)) (q (w 0x32039c0730019 0x1f400641f383e6 0x36545468c7a801b 0x1f619881070322) (w 0x9761b58a8d06cd 0x1f52130c4d914c5 0x1213fc7db00be 0x1d438642838c5a))) (q (q (w 0x2cc26342858f76 0xa1e1bf8e208167 0x3772144c3a30e15 0x34c06285590176) (w 0xa9412781bc8177 0x1c52062c2dd05c2 0x6f629d84171812 0x86c36d8685117d)) (q (w 0xa460de8534851f 0xcc43da87cb0189 0x9416140c58c6e 0x7da149c0cf0286) (w 0x359a14bc079143a 0x1d45c5429b8c66 0xab621b84a88547 0x25aa157c08502a1))))) (q (q (q (q (w 0x17f40878bcf0ad6 0xaee03c8158856f 0x7da070c0e102a5 0xb0e6b78157024a) (w 0x7da070c12101c1 0x7da163c2c300de 0xb1a02ac2c300aa 0x2ca070c0e11af6)) (q (w 0x81405781f30116 0x187442f40b3847a 0x3f417282eb064a 0xb1e3188061192e) (w 0x2ba416080290399 0x1aa4109830b0542 0x39607281f68053 0xb4624d80fd13d1))) (q (q (w 0xb9216fc3371695 0x124a096c075025a 0x3962378b1901ca 0x136024804d0285) (w 0x1c6a170c8fd17bd 0x12941708b6309d6 0x20a4266826285d7 0x35dc1cd8257104e)) (q (w 0x3b447b8d2b09d6 0x23840ac42f180be 0x49409081f685ef 0xc3c2a1826285ff) (w 0x209c076808505ee 0x68c14642f780be 0x4a404281548607 0x68c1b88736862b)))) (q (q (q (w 0x2f9c157431991c2 0xad218fc7c3063b 0x2514079415d82ba 0xad62a189e5018e) (w 0x314a190c2490531 0x8fa03ac12500ea 0x23ec1664125869e 0x2a6a11fc541092a)) (q (w 0x180a191c3430d5a 0x230c15141e183c2 0x235458282028677 0xd066ba82c28407) (w 0x89a14bc061052d 0xd4c15882e503e6 0x2dc413142b19006 0x145416342e58a2a))) (q (q (w 0x4d417288290693 0xb9617b800e826b 0xae016802b1165 0x202a17bc30b1925) (w 0xafa172c00b05ca 0x484145434b9592 0x2c02f880a8517 0xad4405434d904e)) (q (w 0x8e4417834d0016 0xe6c26a8d76856b 0xb240e28cf314a2 0xad4182830f01d6) (w 0xd342d2800b1016 0xb943ec8239105e 0xcd42e688a8856b 0x16c40e3855c85cb)))))))) (q (q (q (q (q (q (q (w 0x64c0698958866b 0xd463ea874b069b 0x2f21a9c34f0259 0xa2c02a40bd8af2) (w 0x1561a781b11af6 0x4c00e801903ed 0x660d880e08027 0x277c4f081370025)) (q (w 0x1474009401d8362 0x3862d084690a46 0x19ac1e586190705 0x14841a788711372) (w 0x4b456341378c56 0x1cdc09f8a39064a 0x1e603c81f6825b 0x37c06b406f80de))) (q (q (w 0x231c1b3413f8242 0x1d2c0c981b886d7 0xad440c437b8faa 0xdfe61283e086fb) (w 0x137c0bc4383952e 0x90429d416b82d6 0x90612d83f282f3 0x1fcc197810704b9)) (q (w 0xa4626f829084bb 0xfc21c5c7f3061e 0x12f425f43919996 0xe8e23c836c872f) (w 0x1d320bcc1790a65 0xc9c59481311ba2 0x74c187850d06ce 0xcbc0f6811c8263)))) (q (q (q (w 0x9143e2411d930a 0x33408e43a98f9a 0xec60ed83ad844a 0x9721dac1a71b21) (w 0x1e40ac425d8322 0x1e607581a71a72 0x7620cdcdc70335 0xdaa0ecc06d0f62)) (q (w 0x10c46c8861f031a 0x634427436b8252 0x1ff40638be702a2 0x27b4037836b0f7e) (w 0x1efa1dbc62b0a42 0x1bc1b543b999ba 0xdae315852113da 0x8ac02b86290d95))) (q (q (w 0x74c18783650096 0x5bc16441d3865e 0x8dc5cf838086cb 0x7dc0378d848703) (w 0x6941a9828b0252 0xf1626f837286a7 0x6b43748381070d 0x16fc55b43818cea)) (q (w 0x13843268e188793 0x69447f43cb89b2 0x2dc5cf8e1a87a3 0xf4e33a8561046e) (w 0x278c6b789d103ed 0x37640fd892887ab 0x8e43e187bb023e 0x7dc27b8b4287af))))) (q (q (q (q (w 0x1f8c06e80e9107e 0x3a419d81f687b3 0xe2a19dc31501ba 0x2146c8838b831a) (w 0x20bc0d1812c87c7 0x364418a83d907c6 0x4b61eb8239010a 0x1cba1c5c38b07a9)) (q (w 0xf540d187e3078a 0x2b1a1c5c0850716 0x20bc18c831f13a2 0x4b416a838b0fb2) (w 0x5ae0c0816a863f 0x4ee14f8c8f0275 0x29dc08b84171a45 0x6340f1853b0a6a))) (q (q (w 0x3543a680fd055e 0xc2c09d80c7019a 0x1f7426f872b191e 0xa7c3f9818102d6) (w 0x4ee18f812d0bc6 0x1f645aa81d30449 0xc7c2f1813b1052 0x4b6096829f0fe6)) (q (w 0xdb209dc43716bd 0xccc194813d06fe 0x32dc09d86ef06be 0x1b0a09eca770fe6) (w 0x9c3458d251612 0x29e40a38ccb020a 0x1b640b5c21f0372 0x74e3f9813d0eba)))) (q (q (q (w 0x78e24e803900fe 0x51c37980270da5 0x64c53b813b196e 0x1d2c06987f306f6) (w 0x127401c81e30fc6 0x88469241e3825a 0x29e401380450d36 0x1fc0a381411996)) (q (w 0x20bc1f487530fe6 0x127401c81e30fb2 0x2c2436041e3825a 0x29e408286d31a4a) (w 0x8e40f14027804e 0x87c3f9802683c7 0x51c0a080d31996 0x74a013c19101a6))) (q (q (w 0x333456c41d38332 0x2aec2a5887715ba 0x74a110c7f3053e 0x2fc42041d38eb2) (w 0x88666586c10442 0x8842c98ac51089 0x4040dd86a70d1e 0x50408580ab008a)) (q (w 0x34c17e821f028e 0x8e43f981d3033e 0x33743a9404586a2 0x4b40f180450fb2) (w 0xdac0fd83a8808b 0xc72055c239061e 0x4063f98131031a 0x804096c1fb1065)))))) (q (q (q (q (q (w 0x33406a81011082 0x2ac0c08225018e 0x19c40d385448157 0x11429080ab08b2) (w 0x4060fd87548157 0x9a0ddc75d0402 0x282a0e9c49d0072 0x295427182330ab2)) (q (w 0x251c10c819d058a 0x6ea0cec0d3061e 0xc3c1d641bb83a6 0x6ec3ab875d0402) (w 0x2ac11c81bb19ba 0x6ee23380b88157 0x230c0ad80210e9a 0xec4d88be501fa))) (q (q (w 0x2e3c5f5836908ea 0x28420adc29f0c56 0x1354416848508c2 0xbdc189815b03a7) (w 0x1f7c3e8862b0ffa 0x7020adc521182e 0x16b46478ae51436 0x7b43a68057131a)) (q (w 0x126c4b583250672 0x33406a815301fa 0x1eec14f815b018e 0x18ac3f181a7076a) (w 0x1f743ef87d10a42 0x11411c89ed010a 0x25d40a040578156 0x2fac1b4803b01fa)))) (q (q (q (w 0x148460b862b1bc2 0x1acc357877c8077 0x34d40fb80210d06 0x25643e887bb1686) (w 0x281c50b83bd08c2 0x50453c806701fa 0xec397818d028e 0x148431581d31bc2)) (q (w 0x56e3ee874b01a6 0x56c33881d31129 0x2ac02b874b01a6 0x11602285210c56) (w 0x102a02bcb8f0675 0x1efc5f387fd018e 0xdc439940ab8faa 0x94082806a82b7))) (q (q (w 0x7060a382c50282 0x73466a80490695 0x1a2c3698097028a 0x1ad40e080c9019e) (w 0x2c0c36186970d56 0x1f5204bc2470652 0x15c05581c1861e 0x1b0401286d28157)) (q (w 0x51c17b82c50282 0x1a6c4628684804b 0x33c0e9cb03012e 0x143412380250192) (w 0x1f9c1878c951b92 0x4c2012c811033e 0xbf40e082c10192 0x1d3c0cf8025053e))))) (q (q (q (q (w 0x1f543f388110156 0xbdc0e78218804b 0x1aac0e682868157 0x143457c8b03039e) (w 0x9ec21e80ab019e 0xd9c12380290d92 0xc3c0cf850d13b6 0x203c012880a8053)) (q (w 0xc3c1db4025808a 0xdb41358cc88157 0x2d0c69a81f70322 0x14841dc8c4f0e66) (w 0x9440a80ab0e9e 0x1f5418780450faa 0x4f2012c239008a 0x1fcc14840458332))) (q (q (w 0x1d4a055c30f0332 0x94055837d033a 0x2144f182c28157 0x4f60d383b10263) (w 0x207c09e80270ea1 0x4c2013c30f0016 0x8040134131834e 0x8e400588230486)) (q (w 0x9462b80250156 0xd9c0528e1e804f 0x14346e484cf15f2 0x7740cc8bab10de) (w 0xc3c40587e71022 0x943ea8809101e 0xfec08c40a5804e 0x1efa055cbab129e)))) (q (q (q (w 0x1f544048131146e 0x2960528025004e 0x380c1b380c903a5 0x4241ab850d1b92) (w 0x1f9c408830f0322 0x1d3c196880f1012 0x1f543f38811014a 0x9ea012c025004e)) (q (w 0xe9463c40278d8e 0x1cb2052c54b0436 0x47c29d84410346 0x7da08cc18d0f86) (w 0x1b418a80ef01be 0x4662f1828d0232 0x34414781fb0f89 0x2c9c20b81ab0196))) (q (q (w 0x1f0c08f819f1542 0x2c01c87f30e92 0x31c70587a88197 0x2edc182825b0592) (w 0x14ec27b81bd082e 0x2f5c26f8cb70a6a 0x16c15585e315c2 0xf8435c8920827b)) (q (w 0x1204347868b0282 0x2a743d28dc70742 0x1694567854b0436 0xe40ec87b1104e) (w 0x1fbc03685e30016 0x16c09e875314f2 0x19f408c80cb00da 0x178c0058039004a))))))) (q (q (q (q (q (q (w 0x19f408c813c8197 0x32c41487c700da 0x178c0058039004a 0x105c42e80b08197) (w 0x137c02d853b0a6a 0xe441788010f9a 0x8a411740b18016 0x50470380fd136a)) (q (w 0xb643f0828e8233 0x1b6c567811901a2 0x2c2068c05b0436 0x2c606580250472) (w 0x32c05882391081 0x3bc06f82848163 0x1eec15583150536 0x2ab45b381ca8197))) (q (q (w 0x1ac45db82291136 0x137c593822309ee 0x1da43e885e30cfa 0x3be3ec81930556) (w 0x1bcc35c86e70149 0x1f6c42e85070dde 0x1f8c0f78aa1164e 0x1d2c0c98a7701de)) (q (w 0x1f743ec87bb0196 0x9401c80b10fa2 0x9743a940b18016 0x51c468810a8197) (w 0x1b1411140ef8fe6 0xa340c680bf167a 0x2b4455985e30fe6 0xaa46eb410b89be)))) (q (q (q (w 0x22fc20b86df1172 0x32dc29a8b3d0a76 0x2b4455987f3017e 0x466085807f09be) (w 0x2a7401687f7112d 0x2fc45f413d8a96 0x1d5c0e5819f0d56 0x4f4348802d0622)) (q (w 0x46455685a50caa 0x137c5598ad10216 0x178c18c828c817f 0x9405f882b0196) (w 0x7ec41c40bf8162 0x29dc2c840cb8472 0x152c146818d15ba 0x137c55988410eba))) (q (q (w 0x32c3f98239159e 0x98c26f8ab304ba 0x2fe0588025017e 0x1cba085c39d19b5) (w 0x1d2c14683730346 0x1ea08cc4df0bc6 0x64c1568cb714ee 0x1ee26f87dd0fbe)) (q (w 0x25c432a863b0279 0x1ec09ecaad0b4a 0x1f7c3f984df0232 0x1f8a03dc7d90fba) (w 0x2fc03d81198472 0x27203dc0250162 0x5c2d280b1818e 0x2c40c83931036))))) (q (q (q (q (w 0x1ec001807b004a 0x2f4646407b8016 0x1e64f68078817b 0x2fe2f181a70519) (w 0x59419286350791 0x257c0cd8e010f96 0x1d5456785a50a96 0x148405f875703f6)) (q (w 0x148431580bc817f 0x2fc03d40bd971e 0x99c18d40bf804a 0xb4c3d982c91786) (w 0x19520cdc2ab0f62 0x15c2043c6a5010e 0xc4437d856f009e 0x152c6e3895f010e))) (q (q (w 0x1f1c3e28929159e 0x2a7c00580390bc6 0x7dc124819a809f 0x13c043c06d1a6a) (w 0x2e3c290862b03f6 0x1204077404f8bc6 0x2c2c4c4836304f2 0x2a8c534883d106a)) (q (w 0x7ec12e85951566 0x148431580bf009e 0x1eea027c02500f6 0x2e3c290862b010e) (w 0x1e43a540bf8bc6 0xea077c0250a42 0xee26a8481008e 0xec32a82311551)))) (q (q (q (w 0x152c2668ad70fee 0x3bc0fd87db0b4a 0x178c02787dd017e 0x1d7201dc07b004a) (w 0x9411c852100f2 0x13e3158086808f 0x2114027832d0f99 0x2e3c29087e31002)) (q (w 0x9401d80470472 0x69c1b7403b80f6 0x5943614047810a 0x152c068868b0b86) (w 0x257c02d86db0436 0x29e426683a10b4a 0x207c02d81fb1036 0x76a03cc00b0fd6))) (q (q (w 0x1d4440f807904ba 0x207402380030016 0x2c03d803b18ae 0x9041174003804a) (w 0x1d3a01dc62d04be 0x2b143998303065a 0x1efc0fd880d0b4a 0x1f9c40887d5004a)) (q (w 0x1e6001880b102a 0x2b5c0168add03fd 0x152c54e84d909c2 0x5bc40687a50b4a) (w 0x1e4036805b03b2 0x205440887d5004a 0x1e6001880b101e 0x2f40d7815b0f7d)))))) (q (q (q (q (q (w 0x20543ea8025051a 0x286203dc0790006 0x2d3c4b48311054e 0x15744af802d1846) (w 0x152c2d284cd0fee 0x13c3df81fb101a 0x14843f388110ede 0x1e403d874f102a)) (q (w 0xc40787d5004a 0x1e609181f6809f 0x7fa027c239009d 0x166c3ea407b8042) (w 0x2f1c03d40879016 0x77421f8a9d10de 0x21c3df805b0076 0x7ec406854b072a))) (q (q (w 0x20443ea876f004a 0x202c40788151012 0x1d3a01dc04f0006 0x1f54405803b0156) (w 0x203c02788091022 0x1643a7403b8006 0xbd466b4059808e 0xd5c701869f08d6)) (q (w 0x1efc02d821b0212 0x7ec4068d7100b2 0x9401d80470e9e 0x13c40487e70faa) (w 0xe001880f102a 0x9617182590409 0xf52001c2390005 0xc01dc085034a)))) (q (q (q (w 0x76c0d2802e809f 0xc32b800b009e 0x1661e28724809f 0x1904495809906d1) (w 0x2adc292801280f7 0x2b40578c91011a 0x21c2938ab6810f 0x1ea043c0ad1922)) (q (w 0x2e7c043407b95c2 0x2bc045808d00f6 0x8f40bc8435015a 0x29dc49d407b80b2) (w 0x42c0c981b90276 0x1f143a4815f0112 0x21e3f987c90f86 0x137c04181a900f5))) (q (q (w 0x1661a6803d00b2 0x169455682bd0139 0x191a03dc755048a 0xc2c2d281f10b86) (w 0x1ff40af8d9f0fee 0x20a41f48753104e 0x21c01e80591056 0x1fcc001803d03f6)) (q (w 0xd343a84059809e 0x1640ed804f0016 0x21e0058818809f 0x10b2027c059009e) (w 0x19d40058001035a 0xeaa027c003009e 0xd4c0014059847a 0x2ec02c87388113))))) (q (q (q (q (w 0x182c04e89c1060a 0x1ec069834f09be 0xae43718a9880f7 0x2a7456b894d048a) (w 0xfa4413854b0b4a 0x7ec044807b1052 0x1ee0278003007a 0x19d443883c7026d)) (q (w 0x13e027800300f6 0x19542fc82bd0909 0x92c4b885a5155a 0x2c0fd881b0016) (w 0xc01e804f010e 0x226005800080f7 0x13e001804f00f6 0x1d643aa84df0279))) (q (q (w 0x1ee00787490eae 0x5c2fc80c71ab1 0x137c49487c50c9e 0x96c5cf80588117) (w 0x31c00b82c90e72 0x137c4e0808b029e 0x13c01e807b0dd2 0x5ec05c407b8006)) (q (w 0x63c23e8d25054e 0x5040a1894d0086 0xb2408380c70f62 0x71400787530dd2) (w 0x2a742d283a10aba 0x20a43e188270a96 0x13c01e81fb00f6 0xb22021c7f30006)))) (q (q (q (w 0x18c092824901ea 0xc0278ae10086 0xc02783810c56 0x18b403182348087) (w 0x22403d80868117 0x1ee001804303f6 0x2d9c0a582310ca9 0x170c12585a5155a)) (q (w 0xb9c0f489bd0b8a 0x1ec316834f0556 0x1d4440d854b0216 0x2c3f5881f103a) (w 0x10c044808703f6 0xc01e804f001e 0xc57083d28087 0xe1405b8e1a809f))) (q (q (w 0x1d8469e407b835a 0x13840bc4087872e 0x27ac36281ff194a 0x1694138802b1be2) (w 0xec4048d71153a 0x1fdc40587e71022 0xf40fd880d0a96 0x226021880f0006)) (q (w 0x2360fb808507a1 0x2243df828b00ea 0x2a4a03ac0030086 0x4ec0ff808989c2) (w 0x64c56b89eb005a 0x152c40885a5153a 0x1d43a7880f007a 0x7ec40680031016))))))))) (q (q (q (q (q (q (q (q (w 0x165c34e402d8086 0x324537842d1012 0x37c43fb8b59035a 0x11b4571874f0056) (w 0x1f9c408829f009e 0x169433a880f0a96 0x10c0fd880d005a 0x12da015c003007a)) (q (w 0xb401587bf0c5a 0xae001804315c2 0x7140eb8ced1019 0xac021880f007a) (w 0x31c0a7402d8006 0x1d3c37482c9009f 0xac405802d001e 0x1efc1c080030086))) (q (q (w 0xb602180030056 0x169456b81c506c9 0x18c045880d00ba 0x203c015802d0c5a) (w 0xc570803d0086 0xae12b80038472 0x3662016c25d0f85 0x1d2a021c5331c62)) (q (w 0x204c5f8405d8326 0x60c67b82dd054a 0x10c71884fd0a0e 0x136c34340438a66) (w 0x1eec007874880eb 0x26609482ec8117 0x2ad204ec00f0ea9 0x2743ed40ad8616)))) (q (q (q (w 0x2be6c688c2813b 0x19f40ca818906d1 0x2f6205bc02b094a 0x67c14f8b550722) (w 0x31c112876a8173 0x18ac6068b3f04aa 0x2be41bf40bb88de 0x14d421b84d9181e)) (q (w 0x1d6405d84f70a72 0x1fcc015875d0e92 0x2ee0ca836907ee 0x4ec57c82610705) (w 0x1fcc24e87cd0072 0x12940ca836907ee 0x5432540bd8056 0x561b483a708de))) (q (q (w 0x2ee3a9807f0175 0x6040cf825d0179 0xe9c0c080bb005a 0x129433e819506d2) (w 0x13c47b40bb8056 0x2ec3ec87bb0e96 0x19f40ca8369002a 0x13e01580b7094a)) (q (w 0x262c05bc2e102cd 0x2ee01584a50c56 0x21445680af0965 0x392057c46f0252) (w 0x2f629a84d517be 0x2fe3a5875300fe 0x14d426a85690925 0x1fc1d3846f1632))))) (q (q (q (q (w 0x17405e40d1815e 0x18ac57080af01a2 0xda41d380bb09ee 0x13c252867d032a) (w 0x9e404b405d8056 0x37241b38275012f 0x20a43ec807f061e 0x2fc02e87ef105e)) (q (w 0xe9c05d84f7015e 0x19f40ca801506d2 0x13c16a8039094a 0x18ac24e802b15c2) (w 0x1ff418380b8802b 0xf2a027c19f05fa 0x21a02ec7fd05ee 0x236c1b440878ada))) (q (q (w 0x129401d82eb025e 0x30344c58b8f0056 0x6c00a846f0c56 0x18ac4c580b70056) (w 0xb200ac02b094a 0x2b0400a402d9056 0x236c0f340158056 0x129417082eb1186)) (q (w 0x8e400a403b971e 0x82c0fc8df0802b 0x24c407b8078815f 0x324082809e80f3) (w 0x27e0c98147028a 0x9ea03fc07f0e95 0x1c2436286c714ba 0x248c1b683670666)))) (q (q (q (w 0x9841878af90a1a 0x2dc0c4874a816f 0x13dc01585390302 0x149c292801307ee) (w 0x1e205bc7f3002a 0x149401580798476 0x14da05cc0150a4e 0x95c21a875700ba)) (q (w 0x1cc3fe83db0626 0x394063859f0e92 0x13cc07b88f70076 0x2e41d3803d09ee) (w 0x149400987f3016e 0x8e401580150a4e 0x1760c4807e807b 0x20c229803b07b5))) (q (q (w 0x65c1d3872500ff 0xf402e801300f2 0x149400985210056 0x300a01ec0150a4e) (w 0x11bc01e854101f2 0x149c29280130056 0xec259403d802a 0x124c063814101fa)) (q (w 0x11bc315853509aa 0x4c1d3803d09ee 0xac00a85270a4a 0xaa01dc03d0326) (w 0x54290852705e2 0x25643e1403d8076 0x23dc07b80e5018e 0x4c01583a709e6)))))) (q (q (q (q (q (w 0x148401d85270a4a 0xec01e8753002a 0x1cda02ec0150a42 0x1e61d3818f00fe) (w 0x17403c803d0ea5 0x149c29280130056 0x5600a85210076 0x16642ca87b50071)) (q (w 0xf63f982948077 0x5d202ec03902e9 0x36a445c40798076 0x444342407f938a) (w 0x2de04283d48107 0x2e63ea84df0fb1 0x12da05dc4df0e9d 0x19dc00e40bd971e))) (q (q (w 0x13cc2758012803b 0xc2c18986c0817f 0x3965c7822681a3 0x26fa077cb8f0bb1) (w 0x2e3c6d540f7971e 0xd65c78034820b 0x1ea085cb8f1185 0x2e3c059407b971e)) (q (w 0x965c780248167 0xac2031cb8f00c5 0x3740374125971e 0x20a097c15702a6) (w 0x13841034083822e 0x4f633a80e0826f 0x2e7a01bc0ed006d 0x4840374147846e)))) (q (q (q (w 0x6bc11683408243 0x3403981f68297 0x14d42228532801b 0x56e422817482af) (w 0x29d419e817f05f5 0x57e31b830b0542 0x5962b789a90ae1 0x2f20b3c1f305cd)) (q (w 0x543e740bd8c5a 0x5440e416f8f82 0x94c0fa41799086 0x228c42a84d90832) (w 0x142433389630152 0x1b44579417b8c6e 0x1654653882a82ff 0x6561c687ee8313))) (q (q (w 0x65e3f280150fad 0x66e40c80151061 0x67641e82f91051 0x2ba0d4c29f1b95) (w 0x37c405684d902fe 0x2122057c2a115d2 0x20120bfc81f002a 0x3c20d5c7eb002a)) (q (w 0xb7a0d7c31306ea 0xacc4d741b98fe6 0xafa0dec6330256 0x2cdc2f441c18aaa) (w 0x5440d41cb8b4e 0x5442641cd9076 0x2b7405241cf9046 0xc1c0d441d38a96))))) (q (q (q (q (w 0xa7c5aa87f3061a 0x8ac19381a883af 0x75c1b68367121e 0x2d543f9819f009e) (w 0x6c40b404f853e 0x22e20ebc0151062 0xe44c6808904c2 0x64c136813b1712)) (q (w 0x18dc3f98c0b02f6 0x7660c482f882f7 0x5e20bdc52d02f6 0x5ee0bd81dd84ae) (w 0x6720f1c02b102d 0x5ee0bd852d04ae 0x6761ae818105f1 0x17dc52e88770d1d))) (q (q (w 0x1fcc14f86211916 0x7342c3803e83cf 0xc4c48781c703ce 0x5040f581a90192) (w 0x2a6c19c826105fa 0xa7c0c9810712ca 0x6a6436817f0fe6 0x2afc1bc80671b85)) (q (w 0x2dc403f809f07c2 0x258c136826109c2 0x19e0c986670a12 0x19a03fc239007d) (w 0xe431b85050fe6 0x732033c17b0352 0x1b94052809f83f6 0x22437786cf0d72)))) (q (q (q (w 0x64c13081ab0276 0x6a4033807f0072 0x2b74057406782f6 0x7ec0e6854b0b4a) (w 0x2b46f880c909c2 0xa2052c1ab05ee 0x1bac359809703a6 0x6ac05286c30426)) (q (w 0x143402782471a2a 0x36ec64a818113b6 0x19c1ae830f033e 0x14b40ec402982f6) (w 0x2b0c5c989fc809f 0x335c26a8461018e 0x310c1ee89c710e6 0x7b417c81930a06))) (q (q (w 0x78c14f810f12d6 0xa4a033c317009e 0xd1c0c5409790fa 0x349405180a10dae) (w 0x5041e08cd70a72 0x84410781451c06 0x64c43189010a06 0x13c03382f90212)) (q (w 0xa40ce817b0052 0x13e12b88288053 0x19e1e185af15c5 0x6c050c2571039) (w 0x28c12b880e8147 0x29612b87c68147 0x28c3e982570259 0x1fc3f98029009e))))))) (q (q (q (q (q (q (w 0x2a2421989a48147 0x170460d8b1d131a 0x1fc056c6370bc6 0x6b409e40a38146) (w 0x75c0f18825015f 0x6ec69241458336 0x7b40be8293031e 0x2a6c06989591aae)) (q (w 0xa7c083814512ca 0x20920a2c1ab0052 0xa40cd81d7017a 0x2b540b2417b8bc6) (w 0x25346e380750df6 0x27c2a585a5159e 0x5ec06981af05ee 0x1fc0d5814502de))) (q (q (w 0x28c0cb825702f2 0xe449f817e80eb 0x1f1203ac0750b2a 0x4b204fc1db17de) (w 0x31c54e809f058e 0xf0402683c30b9e 0x106c38e868b1172 0x25c31086c50d86)) (q (w 0xcf41a2847f093e 0x11841c785fd08d6 0x27e428a89d30c02 0x42424e86371aa6) (w 0x2bc3e7404d977e 0x95c05e8842813f 0x350a051c1e3013e 0x31c24985430736)))) (q (q (q (w 0x28c44e412d8b4a 0x28e2f1804f0016 0x13bc613812d1075 0x178c05e8145818e) (w 0x1422d80b282f7 0x63c032813d0e82 0x78c0a08143031a 0x1960f1809f02f6)) (q (w 0x31c0968c270fb5 0x25c6f58d24813f 0x25d426584f719ae 0x27c0a08143031e) (w 0x4245f6806509de 0x81a032c00b03c6 0x16942668db307fe 0x2efc0fd88271ae2))) (q (q (w 0x3c204bc82b0016 0x7ec18288270b4a 0x5040c7873700b2 0x20c43e1834f012e) (w 0x42405180650fb2 0x4240994059809a 0x221c37f8cae80cb 0x2bc277809e812f)) (q (w 0x27e00581e3028a 0x165c0c78cd71a49 0x21a051c87319a6 0x16b464782771436) (w 0x27c415874d131a 0xadc00580a30192 0xa4c19f8065012e 0x221c6a8818712ca))))) (q (q (q (q (w 0x1340848059053e 0x136014807500fe 0x9dc289881316d1 0x1ac0038049094e) (w 0xd9c13787090d26 0x2efc0118dc90a1a 0x64457c83570212 0x313c1ae81811a1a)) (q (w 0x2fb40534007861e 0x64457c81090a1a 0x33c1ae8181061e 0xd5c02680070192) (w 0x374c0264007809a 0x124c53881cc8047 0x8c0f184ef184e 0x31c003804d061e))) (q (q (w 0x5cc471404981a6 0x73c2778825043a 0x1246e981d703c6 0x31c003804d0052) (w 0x374c0cd404981a6 0x1c02680290092 0x179c2ff81648093 0x9bc19482190582)) (q (w 0x5e41b68367035e 0x1ff411c882304ae 0x5fc187801b0322 0x205c0c8816a80b3) (w 0x6ac0cd80590056 0x1c024802302fe 0x1f5a003c029009a 0x2ecc35f40018002)))) (q (q (q (w 0x8e43ae40238a22 0x1d5a024c0070053 0x1d7c3ac8257015a 0x1c0248751002a) (w 0x3642d281008093 0x1d743ac87f30b82 0x1c11c82570eae 0x150c0638218809b)) (q (w 0x1d2a02cc30f0b4a 0x7ec3aa8059017a 0x8e43ae804d0ebe 0x124003849d011e) (w 0x94458e8162809b 0x17045b88d0117fa 0x1d643f98c1b0c6e 0x1d2a032c29f000e))) (q (q (w 0x7ec3aa8059015e 0x95c3ab80650ebe 0x1d4c047804d0e92 0x8e43ae8049093a) (w 0x16fc4ab404d800e 0x10ec0e583c30a66 0x27ac0e481ff09c2 0x152c2d284cd0aba)) (q (w 0x18b400380b50eb2 0x1d7c00583950202 0x13412b87571826 0x1c02482390eba) (w 0x138421d804280cb 0x37c44f588b90112 0x152c23685a50fee 0x1d741ca87590fe6)))))) (q (q (q (q (q (w 0x1943a48101000e 0x12412b8757009a 0x232003c0070472 0x10e0978123024e) (w 0x12641180691039 0xd0c42b89770935 0x1960dc81ce809b 0x1ae3bd82971b21)) (q (w 0x215c27b82d1036d 0x6c403587cd0686 0x1a40e780650fc6 0x5e2032c049000e) (w 0x743ee406b8372 0x1c032884100d6 0x200ec2690092 0x16945b487d7006e))) (q (q (w 0x1c1be80070c6e 0x16440d40379036 0x12601b88250056 0x1f5c46f8055037d) (w 0xdc412802b0092 0xde00e800706fa 0x48c0938d7b03ed 0x17240f8812f13ee)) (q (w 0x3646a0830b0626 0x20f42f187f30dfa 0x1c2d286370362 0x6e412b88330fba) (w 0x13c0ee8037003a 0x1a01bc1b3003b 0x15f400e40438086 0x1f740d880428093)))) (q (q (q (w 0x1c01b804900d6 0xdc2be8828806f 0x1643e2401d803a 0x1266d18006806f) (w 0x210202ac0ed000d 0x1cec0c6823918be 0xad4121814b0682 0x7424e8257061e)) (q (w 0x1f1a032c007010a 0x7412b8065146e 0x274c09e884280cb 0x1f740d880190f8e) (w 0xad412b824300ca 0x66003801d093a 0x62013c709004d 0x10c01740658a3e))) (q (q (w 0x3272017c007034a 0x694021406b834a 0x1d601581128087 0x1f72043c7f303f9) (w 0x347a032c25700ca 0x17e405440898a06 0x128c17783bf07c2 0x140c08d80890d8a)) (q (w 0x152c1448335030e 0x1c23d87f304fe 0x2260328a370302 0x19c41cd84cd0fc5) (w 0x9fc0d380e1021a 0x28dc00387e508f6 0x1c044837d00ca 0x196003808500d6))))) (q (q (q (q (w 0x164044c239039d 0x16602f81cd0fae 0x1940178065000e 0xd040908048805f) (w 0x35340824049800e 0x140c29a84d501da 0x1960038341031a 0xbc3dd834111c2)) (q (w 0x1f32046c007010a 0x17c01780370472 0x41201bc08d000e 0x13846a684c9018e) (w 0x1c3f9871509aa 0x10e4013408f861e 0x23c27f8539086e 0xd9c2868181048e))) (q (q (w 0xc3c0428bc71b92 0x9e0038049031a 0x234013813106f9 0x1aa013c007006e) (w 0x1c0138037810a 0x1660038059004f 0x164145806f00d5 0xbc01388250f82)) (q (w 0xbe4e98027800e 0x9c0178a2d0f75 0xbe003808500d6 0x166003808500c9) (w 0x6428a8b710231 0x28b4017802700b2 0x1cf4038402f804e 0x1c01b802e80b3)))) (q (q (q (w 0x70420f81e4805f 0x1ff442a88a90b5e 0xcc402f881b0dfa 0x207c23d8007053e) (w 0x201a02fc30f0c6e 0x17c3e08049031a 0x9e0178027061e 0xbc01380370fad)) (q (w 0xc0894027800e 0x76a017c257004e 0xbe017802713a6 0x95c013800301fd) (w 0x126043880e806f 0xdc0138a2d18ad 0x20f4024801880bf 0x6601b802704ae))) (q (q (w 0xdc017850100b1 0xa02024c05f0032 0x17c01b802f1bda 0x1c024837d0032) (w 0x30145bf8c388033 0x22a427185cb0732 0xa7c3f98bfd0ca6 0xcc418786371a66)) (q (w 0xc412881d103e 0x64013880904ae 0x40fe837c805f 0x202400387f3005e) (w 0xc00c8825103e 0x1b12017c257004e 0x201c10b815f0386 0xc3c31b87f3066e)))))))) (q (q (q (q (q (q (w 0x1f040988006806f 0xc3c3fc8819005e 0xc41286371012 0xbe00c8257004e) (w 0x1c1be803d1049 0x2024001802f0002 0x612b8019004e 0x12740b7851f032d)) (q (w 0x423d81d70002 0x1e43dd886d0007 0xc000849d0fe6 0x15430281d08033) (w 0x1eec3ec846f009a 0xcdc01b8854804f 0xc3c5b488850806 0xbe00e863705ca))) (q (q (w 0x9c000849d0076 0xe00180010032 0x212424e80450111 0x345440b8001002a) (w 0x660018001002a 0x1f543ef81fd0fc9 0x400a87f30032 0x127401740198006)) (q (w 0x85458640278002 0x44464380d10106 0xb7402585170fc6 0x1fcc1a18857015a) (w 0x18dc699829f0302 0xc01387d50f76 0x60424e8019003a 0x20c71b40278002)))) (q (q (q (w 0x30146cd820115de 0x1fcc197811d05ba 0x33414f8b55061e 0x5bc0cb822501aa) (w 0x6400e8027102e 0x400a849d0006 0x402180068007 0xa8a001c0030033)) (q (w 0x37407485b30216 0x2140aa82d50272 0x400380030252 0xba40f983588003) (w 0xacc23b8a1d02ba 0x6400040038c66 0xebc1bb82e08003 0x3b404081510f1a))) (q (q (w 0x3f410140078346 0x662e083310802 0x97200ec03b04b9 0x427c402782fe) (w 0x36041cf8d7e805f 0x8c28083b30c7a 0x740134023821e 0x6441978114803b)) (q (w 0x1f5a01bc47b004f 0xee0008751001e 0xd92021c7c902e9 0xb2a022c0010dd2) (w 0x416740498002 0x13600082cc8097 0x3e202ac0010591 0x406f40598002))))) (q (q (q (q (w 0x19600080e680bf 0x1502035c00101f5 0x4155406f8002 0x20e00085a28103) (w 0x1af2043c0010b51 0x407740898002 0x23e000809a811b 0x19a204bc0010c49)) (q (w 0x4339409b8002 0x28e00086ec813f 0x1db2053c0010e05 0x43b940ad8002) (w 0x2ce0008782815f 0x30a05ac0010885 0x43d240bd8002 0x3260008a7c8187))) (q (q (w 0x752066c001091d 0x41c440cf8002 0x34e00080d681a3 0x6d206ac0010531) (w 0x41ad40d78002 0x5e000801681bb 0x3aa06fc00101c5 0x407940e18002)) (q (w 0x39e00086e881c7 0x3d2074c0010f61 0x400740eb8002 0x2560008094801f) (w 0x16a076c0010491 0x412d405b8002 0x3c6000814881df 0x11a079c0010411)))) (q (q (q (w 0x409f40478002 0x3e6000823e81eb 0x18a036c00100d9 0x419040638002) (w 0x276000809c81f7 0x262045c0010115 0xc440b840018002 0x1b7442a88a90612)) (q (w 0x22a42ca807c8133 0x7da03ec3310fe6 0x39c02640eb81d6 0x3fe015882481fb) (w 0x6b403d8147070d 0x66a03dc67501ce 0x30c2080c753056a 0x1d3a004c0090112))) (q (q (w 0x5d2044c7d5001e 0x28d457e41058eb2 0x56c3f141098cae 0x23ba085c7f30472) (w 0x7c05f8829079e 0x2b4467e84f70b5e 0xcc431b8855123e 0x7ec41380ad09aa)) (q (w 0x1f0c40c87d90ea6 0x1f5200fc7f30216 0x7c408810b829a 0x26b4021401f8fe6) (w 0x26b43dd40438fe6 0x42600f8109021b 0x7c084802d0fb1 0x34404781f6803f)))))) (q (q (q (q (q (w 0xb5402e408f80de 0x1354053849480bb 0x11bc02e899700da 0x5d202ec05b00de) (w 0xb5401c805d0fce 0x19403581f680bb 0x1ac076804a814f 0x17400f410980de)) (q (w 0x1743f5817480bb 0x17600f82d50072 0x7dc032812b01a5 0x1bc040806d0212) (w 0x202c40c80658c66 0x1f5a02ec01f00ba 0x7c02e87d500ca 0x2ffc0b680ae803f))) (q (q (w 0x5b415d405d82a6 0x49c091809f03ee 0x11bc03780bf00ba 0x17604180ad01c6) (w 0x10c02e87f30209 0x9d408b85188087 0x9b45c882db03be 0xcc4284890710f6)) (q (w 0x10c40887bf013f 0x207c04f4043803e 0x10e00f80430f82 0x209c3a980930159) (w 0x202c40c802d03f6 0x1f6a016c01f0086 0xe6c05684d507be 0x4340fd874b0106)))) (q (q (q (w 0xb43ea87d90fae 0xb6032801f803e 0xe401687e70215 0x2062016c01f05aa) (w 0x1f5c3f5804382ea 0x7c16a8039005a 0xb63f98078803f 0x64027407984c6)) (q (w 0x6603c802d0f86 0x2dc0c680b9132d 0x7c23d874b0fb2 0x643ec810d0032) (w 0xc0407780e48033 0x7dc02f80a300aa 0x16c593402d81e6 0x13e00c801f0a12))) (q (q (w 0x209a02fc0570ea5 0xe40fd87ef030a 0x64027805f05aa 0x15c3a5404f803e) (w 0x11ec05c866680af 0x7c02780570fb2 0x283c01640198032 0x1fac40f8042803f)) (q (w 0x22a00cc0190fae 0xb61ae80dd10da 0x7dc021c0ed00a9 0x1b4031808e809f) (w 0x1d3a02bc0810c66 0x10a016c00f005a 0x13a021c1f700d6 0x232404b404f81d2))))) (q (w 0x3b40de81f680bf 0x114035c06d01de 0x17c4d687bf00da 0x3f2016c019005a) (w 0xa74022c06f00b2 0x17e0078753165a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1108003718585311385),(1,76774722510272391537655955),(2,139649050722388),(3,7859177767144306909248),(4,1787998875551219766),(5,712789),(6,1196169),(7,1581209),(8,140200551833772),(9,14631420108),(10,2089175),(11,666594874036592725),(12,123158188253270),(13,15101255893),(14,47283362521113),(15,76774722510276791194820742),(17,4685981954812271845401),(18,7047507517102942773384),(19,391859351432126489),(20,10201464856),(21,2089172),(22,8265109688767262408788),(23,14295769252),(24,314467902622544037393436401708),(25,8855180337290299998354),(26,134155519828121),(27,959314553748250649),(28,7181353014),(29,117653516058648),(30,8523620437),(31,16107044928),(32,2576168111189487154898663291502657),(33,117110606020742),(34,14295769266),(35,1843353),(36,134153036513444),(37,134152365310100),(38,134153036513428),(39,131954012995718),(40,105015642619928),(42,12617810068),(43,118211795755191),(44,1745045),(45,12281454625),(46,14430150809),(47,8265100717853904732215),(48,15503646887),(49,135252883775671),(50,118211795746999),(51,67077122334797),(52,1974503),(53,118210453495973),(54,14429905031),(55,2007253),(56,1581168),(57,1122439),(58,14363033726),(59,9372026979814160187460),(61,17114603713),(62,69823350890521),(63,917568),(64,1499315),(66,1253513),(67,134152365383828),(68,116553870213144),(69,100059853537304),(70,14295646382),(72,2271892350030734539419918895956033),(74,127005875183751),(76,314470623812604946517932359726),(77,1013430875390689428),(78,125351036977176),(80,14362132566),(82,12214648886),(83,14295408774),(84,67076719624269),(85,3911173667720197054489),(88,81920864821333),(89,118208238657683),(90,16577429668),(93,954846690396577816),(94,125354325885028),(97,81371444584540),(98,38387527302859678928003094),(100,3910998007541573992492),(101,917604),(102,117110606282905),(103,117112082473053),(104,14295728275),(105,9076897068139576213652),(106,117110270623897),(107,950360136958001300),(108,4685981961960507129922),(109,134155117174932),(110,14295769271),(111,1220755),(112,1253525),(113,14295441557),(115,1581245),(117,10000416902),(118,1351813),(119,1417381),(120,1108003718115483801),(122,9076897068139576238227),(123,1153045212618424494),(124,959382181297422458),(125,117110270533765),(127,117661972283478),(128,123153758814232),(129,1108009218089869447),(132,14295646341),(140,12885819456),(143,954863183070994486),(146,140200014872726),(154,123153825923159),(155,262472608211126040897264328725),(157,62128917176352),(167,53330005139476),(171,831929559901816493596499083329),(176,15101280465),(179,1107989974220161199),(180,55529901105197),(183,100064014549046),(187,33853834095849140845469721),(188,126452293746774),(191,8456593494),(196,123153826013271),(202,123153825849411),(205,123153758814294),(208,38387305919400151960002577),(230,125352782102614),(231,131949851967574),(237,117661972742198),(240,609131483777233877574594871346),(241,14228111444),(248,2292174759029480501603294006067244),(249,12282355879),(251,9798992004),(253,229),(262,314470321470447075263718572076),(269,463926289104052231),(270,123709353992340),(284,241),(289,126458200227942),(293,963876429371195477),(294,16174817457),(299,231),(302,58278478798873),(306,824242854582845526),(313,8892344059559652221088),(318,125358553464919),(321,1112489724348448852),(355,1040432127760121943),(377,33539064520726),(380,58280626544665),(383,100615582834820),(401,69826370789401),(406,477417848747515929),(420,127005874970711),(432,14905541226988472623148),(440,62126769496081),(465,3726683691390966538272),(477,9002970490149544894533),(481,8187912261),(526,572024230469533743),(585,120960574849172),(645,69825095983126),(673,959348092074500156),(699,4685981961960372871234),(717,53332152950839),(819,69825498677273),(832,69822679662617),(834,1787965337157812228),(864,1783483730447679532),(874,6752310062980900307046),(877,463926291318824992),(892,3318097),(894,8523710524),(898,172882219891450331054649270457350421430318),(926,6752080350259691896919),(966,7084373967159050666048),(997,67076987822125),(1017,67),(1027,69823350931488),(1066,8523595838),(1082,62128917241873),(1092,69824827531319),(1102,12885737536),(1103,10201382936),(1104,127008023134358),(1105,8523726942),(1108,8523726910),(1111,69825297129527),(1116,262470492037476332793191841836),(1145,9371914363979785339006),(1154,69823350833184),(1171,4685909894469454929945),(1172,1080989267109191734),(1226,53332622934081),(1228,120960574455877),(1238,69825498374169),(1255,572019281996062758),(1257,8523538487),(1269,7248552027),(1275,8855473099851636269140),(1302,8523538497),(1311,1148550411231920335),(1330,69825297047577),(1340,46731391868947),(1357,34088551858201),(1358,62129185767492),(1359,15301746755),(1362,69826572492860),(1368,69825297096763),(1372,69827176046639),(1375,277330608654923736974124138512),(1378,508966138030858257),(1383,6778691661),(1387,59380540940324),(1393,59380540940356),(1398,572024229395554336),(1400,69823350923296),(1404,4362559520),(1427,53332622876704),(1520,7248584771),(1549,69826572509246),(1568,83017289097266),(1579,117661972824128),(1594,1040435979809603750),(1614,117108727029896),(1615,69825767161901),(1620,53332153114644),(1622,572010484829003831),(1630,69825498677313),(1649,8412580058565710635033),(1652,69825632854041),(1653,3984951635166512840726),(1657,62129185521700),(1665,69826371051545),(1667,572017629976780822),(1690,122060220588179),(1696,572024230469533775),(1738,69823350833177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2720568 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1f0a021c0d10085 0xb4405805700be 0xf601e802d8032 0x22e202bc0df01d5) (w 0xa942ff8acf193e 0x299428785171536 0xd0c0838d07049e 0x1fbc413805f8d02)) (q (w 0x7ec00787531056 0xb600c803d005a 0x1e6035805700a9 0x20e319806d00c6) (w 0x6401e802d0f86 0xec4d68818805b 0xf600c835d005a 0x374404824b0ccd))) (q (q (w 0xd7401d803d0f82 0x6601680191032 0x600080f1003d 0x6411c8cad0fc5) (w 0x83437c8156803f 0x172c64f80a906c2 0x2154451832b0b2a 0xb631b85010a96)) (q (w 0x1fcc01682391071 0x3d40fb402d83f6 0xee04a863101f6 0x7ec03788330f8a) (w 0x210401d87cc807b 0x32f201dc06f0472 0x2c9c407408f823e 0x23c02d80690a02)))) (q (q (q (w 0x210416387cc80d3 0xee280803b00d2 0x18c4040805105cd 0xec3ab874900c2) (w 0x7c00c8119005a 0x68426c8abe803f 0x62457689270a72 0x14040cf80a9032a)) (q (w 0x7c08c86370032 0xb64e98018803f 0x1f1200fc071003d 0x14043aa803d0e7a) (w 0x1c397403b83f6 0x1f2c43a87bb0e96 0x27ac55880a91172 0x228c1298595154a))) (q (q (w 0x18dc2808d4110aa 0x6401d85a50fe6 0x338a003c02d003e 0x33a464f402d83f6) (w 0x27ac55880a91172 0x228c1298595154a 0x140454f8d4110aa 0xee0fd85a50c6e)) (q (w 0x7c00c8007005a 0x222465687d4800f 0xf60fd827c805b 0x76c45182c713ed) (w 0x178c280849d0016 0x7c00c8007005a 0xb64e9808a800f 0x8c034c35d01ba))))) (q (q (q (q (w 0x8e0038019003e 0xec0fd80dd0f89 0x7c00c80690046 0x31c0614023800e) (w 0x2743a780bb1952 0x1a60fd800f06ba 0x8c034803b0079 0x4d400c801f000e)) (q (w 0x19c45c40078032 0x2ae420f850f0132 0xcdc48288a910aa 0x32c31b87cb15e2) (w 0x7e02380068033 0x31416e80670061 0x18dc3e580190306 0x8e06588af0662))) (q (q (w 0xc600f87590fe6 0xc43a4805b0031 0xc600f87590fe6 0xa4018800f0231) (w 0x22a42ca80228053 0x1b02011c3310fe6 0x2be400c8ab90012 0x18dc3e581911b2a)) (q (w 0x165402f40098196 0x1f5200cc7f30646 0x9cc07b40318036 0x93433b81ad01ce) (w 0xa401180088077 0x2611c803f108a 0x2001c00303ed 0x6007806d0c66)))) (q (q (q (w 0x3ec07c878d01ad 0x18dc4e9808b0102 0x12740078c5701c6 0xa62ca8d028047) (w 0x1d3a01ec0590099 0x1d6400d85a50082 0x1c00f87510eaa 0x7ec31b87f30012)) (q (w 0x7c43df401f80fa 0x172418483110036 0x24a406c86fd1a82 0x178c00380390f8a) (w 0x7ec31b87f30012 0x34d4027403f803e 0x215440384f7060a 0x1b402d80090bc6))) (q (q (w 0x1f0201fc03f066e 0xf200fc03f003e 0x7c4404803d80de 0x172418283090622) (w 0x1fac06c86fd1a82 0x18dc00f8081103e 0xfc40d80090b4a 0x273c004401f83f6)) (q (w 0x1f6c3ef8576807f 0x1060fd80090b82 0x17043aa83230f89 0x1fcc020800f0012) (w 0x782020c1fb003e 0x7143e480b505ae 0xfc56b80d9060a 0x1042d2854b154a)))))) (q (q (q (q (q (w 0x2431b85c11836 0xcc02a403f8fe6 0x1d2c0d380e10166 0x6400485e3000e) (w 0x169437e83050062 0x7c00387db0f76 0x20ca018c1fb0012 0xce0fd803f04ae)) (q (w 0x203a020c00f113d 0x1f1c003801b0032 0xc4019804104ae 0x2f402a4019807e) (w 0x18cc036806300d6 0x6400f87db03f6 0x1e444e401b83f6 0x169437e830500da))) (q (q (w 0x2f8406c85c10012 0x2400f801b0b4a 0x6600c82d50072 0x1fac06c85c10141) (w 0x6440d85a5103e 0x28b400cc1fb0012 0x644e987c48037 0xb400c401f83f6)) (q (w 0x3241e18168805b 0x1c005852d0e0a 0x169431b841d1a82 0x62003c0090032) (w 0xbcc00340298052 0x1bf400d810f0a16 0x29400c80090b4a 0xb401480d90b82)))) (q (q (q (w 0x6c004801f0b4a 0x37440640078fe6 0x6c00c800b0fb6 0x1d2a00fc1fb000e) (w 0x2c044802301ba 0x6e00c80070036 0x90a011c0810079 0x3642e080230692)) (q (w 0x1bf4182801b0052 0x2400f85a517c2 0x1e0038019093a 0x1bc2cd8035104d) (w 0x7ec0e6883b0056 0x21464e4009800e 0x7ec00487548033 0x7ec41a832c8013))) (q (q (w 0x7ec3f987c50012 0x1d4400a875e8013 0x209402e875e8037 0x31040aa401f800e) (w 0x1d4407180cd053a 0x5bc039801f002a 0x6a00fc0070086 0xc1400f401b800e)) (q (w 0x5bc197819906ce 0x2444ca401f800e 0x137c56780e1002e 0x6c3f9801f03c6) (w 0x7e003800902fe 0x7c0cd80470035 0x5fc0b7825d000e 0x2a743ae401f800e))))) (q (q (q (q (w 0x4c3af839b147e 0x87402380db0926 0x152c2cd810109de 0x2c0f1805900de) (w 0x8e003801f0012 0x1cb2014c59b0201 0x68c3e68929158a 0x4040fd80190472)) (q (w 0x2c0f1806f006a 0x1c0118749003e 0x8e00580268033 0x9e01187c90155) (w 0x87406d8a3f0025 0x1643e7806f0f9a 0x2a72009c00709de 0x16427780131332))) (q (q (w 0x8c01387c30a96 0x2400581e30032 0x492004c007003e 0x424043882504ca) (w 0x204037806501c6 0x407f4013800e 0xd7400d80130056 0x7cc0464001800e)) (q (w 0x1443af862d05ce 0x34a009c0070102 0x38c06a82ff0506 0x11ec03781090026) (w 0x78a009c0070102 0xd7400080130016 0x59a000c0070012 0x4e316808106aa)))) (q (q (q (w 0x20400280590095 0x66003806f08f6 0x20400c80130119 0x23cc00140198012) (w 0xe003806d00ae 0x15436083050745 0xc01080ed0d0a 0x1b6c02b8a7915f2)) (q (w 0x2c412806d0436 0x2124402883b0a96 0x400c81e30056 0x1c004805b06ba) (w 0x204046400183f6 0x95c42140038026 0x1cd2004c0070002 0x8e40d181cf06e2))) (q (q (w 0x38c0428159000e 0x5401587c10ea2 0x11c01440138012 0x294000889f000e) (w 0x74009c0130002 0x6600480150f82 0x405280370055 0x4e00980090032)) (q (w 0x1c42180030055 0x9402980a68033 0x1bc07780490096 0x31d4004802b0022) (w 0x400c80610daa 0x600380130102 0x43f28005005d 0x1600381e3000e))))))) (q (q (q (q (w 0x3c3af884902ed 0x1c00087e5100a 0x5a004c0070f9e 0x1400485a50162) (w 0x260fd80071076 0x1c000803b0fc9 0x2d408181608023 0x2b5c1cd81c507b6)) (q (w 0x95c1e6817900ee 0x21342d2800d009e 0x43f280e71076 0x210a006c00703f6) (w 0x26c56b80c11142 0x30c02a84d5038a 0x39c006847701be 0x1f9441d884d0b4a))) (q (q (w 0x440fd80070002 0x1423d800b00ea 0x2600380091062 0x24005808301fd) (w 0x43f2800508f6 0xbe43a54005800e 0x2e000807e8013 0x33c182861f0199)) (q (w 0x1f6c07180c30a86 0x1f5c3ef800903f6 0x5400581e30002 0x33ca004c007000a) (w 0x64c0a7813b026e 0xbc02c81c50186 0x7342d289eb02fe 0x7ec003800f0036)))) (q (q (q (w 0x2400581e302de 0x140c675400d800e 0x1694017811b038a 0x7ec000809d0116) (w 0x7ec41a82f8801f 0x30c1dd8cf28023 0xbc02c861f038a 0x44009c06f008a)) (q (w 0x78c004800d001e 0x1f72004c0070016 0x124c12b839b15c6 0x43ed805909de) (w 0x1f643ed85a503f6 0x2c00481e30002 0x209a000c00703f6 0x7ec002807b0026))) (q (w 0x2c00481e30002 0x140f18003000e 0x11ec0154001800e 0x50002) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h15 h20 h28 h36 h44 h58 h59 h60 h62 h64 h78 h79 h92 h100 h108 h116
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2720568 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4095,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u116 Z1019 116),(R u37 Z1911 37),(R u57 Z2928 57)⟩,⟨(R u100 Z185 100),Z1216,Z2135,Z3318⟩,⟨Z515,(R u85 Z1487 85),Z2388,Z3697⟩,⟨(R u15 Z730 15),(R Z1655 u92 92),(R u116 (R u100 Z2679 100) 116),Z4010⟩⟩,⟨⟨⟨Z35,Z4128,Z35,Z35⟩,(R u85 Z1068 85),(R u101 Z1985 101),(R u121 Z2945 121)⟩,⟨Z360,(R u57 Z1242 57),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3418⟩,⟨Z541,(R u78 Z1540 78),Z2414,Z3866⟩,⟨Z797,Z1732,(R u101 (R u85 Z2746 85) 101),Z4034⟩⟩,⟨⟨⟨Z87,Z4150,Z87,Z87⟩,Z1128,Z2031,(R u121 Z3143 121)⟩,⟨(R u65 Z443 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3521⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1571,(R Z2484 u108 108),Z3917⟩,⟨(R u85 (R u65 Z873 65) 85),Z1785,Z2811,Z4055⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1167 85),Z2064,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z489,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u62 Z2343 62),Z3639⟩,⟨(R (R Z670 u69 69) u79 79),Z1614,(R (R Z2566 u58 58) u178 178),(R Z3981 u20 20)⟩,⟨Z929,(R u37 (R Z1888 u5 5) 37),Z2856,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4114,(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1036 u92 92),(R u101 Z1936 101),(R u121 Z2932 121)⟩,⟨(R u78 Z284 78),Z1221,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3323⟩,⟨(R u15 Z519 15),(R u62 Z1504 62),(R u15 Z2392 15),Z3756⟩,⟨(R (R u15 Z745 15) u143 143),Z1659,(R u116 Z2686 116),(R Z4019 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4134,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u101 Z1995 101),(R u121 Z3036 121)⟩,⟨Z401,Z1256,Z2211,Z3489⟩,⟨Z548,(R u15 Z1556 15),(R Z2430 u79 79),(R Z3900 u20 20)⟩,⟨(R u78 Z817 78),(R u100 Z1750 100),Z2766,Z4039⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4160,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1133 21),(R u100 Z2043 100),(R u62 Z3167 62)⟩,⟨Z462,(R Z1335 u92 92),(R u101 Z2307 101),Z3546⟩,⟨Z592,Z1580,Z2488,Z3924⟩,⟨Z903,(R u100 Z1798 100),Z2815,Z4059⟩⟩,⟨⟨Z152,(R u85 Z1171 85),(R u57 Z2076 57),Z3260⟩,⟨(R u78 Z496 78),(R Z1390 u92 92),(R u78 Z2359 78),Z3647⟩,⟨(R u78 Z705 78),(R (R Z1630 u64 64) u160 160),Z2606,Z3988⟩,⟨Z936,(R u101 Z1892 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4118,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1057 21),Z1957,(R u121 Z2937 121)⟩,⟨(R u78 Z291 78),Z1226,(R Z2164 u108 108),Z3328⟩,⟨(R u15 Z524 15),(R u62 Z1515 62),Z2399,Z3774⟩,⟨(R u15 Z783 15),(R u37 (R u1 Z1678 1) 37),Z2700,(R Z4024 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4140,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1081 21),(R u101 Z2000 101),(R u121 Z3040 121)⟩,⟨Z406,(R u121 Z1274 121),(R Z2219 u108 108),Z3496⟩,⟨(R Z560 u79 79),Z1560,Z2444,Z3905⟩,⟨Z822,(R u100 Z1754 100),(R u62 Z2771 62),Z4043⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1143 21),(R u100 Z2048 100),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨Z474,Z1339,(R u101 Z2317 101),Z3560⟩,⟨(R Z613 u108 108),Z1588,Z2541,Z3930⟩,⟨Z921,Z1809,Z2830,Z4065⟩⟩,⟨⟨(R u100 Z176 100),Z1192,(R u121 Z2096 121),Z3298⟩,⟨Z500,(R u21 Z1449 21),(R u78 Z2370 78),Z3663⟩,⟨(R u78 Z718 78),Z1636,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3998⟩,⟨(R Z959 u20 20),(R u101 Z1898 101),(R u116 Z2890 116),Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4124,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1062 85),(R u37 Z1961 37),(R u121 Z2941 121)⟩,⟨Z336,Z1231,Z2168,Z3359⟩,⟨(R u15 Z530 15),(R u78 Z1529 78),Z2403,Z3823⟩,⟨(R u15 Z787 15),(R u101 (R u65 Z1704 65) 101),(R u37 (R u21 Z2720 21) 37),(R Z4028 u20 20)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4144,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1104 85),Z2020,(R u62 (R u57 Z3111 57) 62)⟩,⟨(R Z429 u137 137),Z1293,Z2276,Z3505⟩,⟨Z565,(R u15 Z1565 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3910⟩,⟨(R u21 (R u1 Z847 1) 21),Z1758,Z2798,Z4049⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1157 85),(R u100 Z2054 100),Z3231⟩,⟨(R Z481 u14 14),Z1353,(R u62 Z2332 62),Z3613⟩,⟨(R (R Z617 u92 92) u108 108),(R Z1603 u79 79),Z2560,Z3934⟩,⟨Z925,(R u100 Z1851 100),Z2841,Z4070⟩⟩,⟨⟨Z181,Z1202,(R u121 Z2109 121),(R (R Z3311 u124 124) u126 126)⟩,⟨(R u78 Z504 78),(R u21 Z1462 21),Z2383,Z3670⟩,⟨(R u78 Z723 78),Z1646,Z2639,Z4004⟩,⟨Z982,(R u37 Z1906 37),(R u57 Z2924 57),Z4091⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4096,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u116 Z1022 116),(R u37 Z1913 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u100 Z186 100),Z1217,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3319⟩,⟨Z516,Z1496,(R u15 Z2389 15),Z3703⟩,⟨(R u15 Z731 15),Z1656,(R u116 Z2680 116),Z4016⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4129,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1069 85),(R u101 Z1986 101),(R u121 Z2980 121)⟩,⟨(R Z374 u136 136),(R u57 Z1245 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3420⟩,⟨Z542,(R u78 Z1543 78),Z2416,Z3868⟩,⟨(R u78 Z814 78),(R Z1734 u36 36),Z2753,Z4035⟩⟩,⟨⟨⟨Z88,Z4153,Z88,Z88⟩,Z1129,(R Z2033 u36 36),(R u121 Z3144 121)⟩,⟨(R u65 Z446 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2290 37),Z3524⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u15 Z1572 15),Z2485,Z3921⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1787 u36 36),Z2812,Z4056⟩⟩,⟨⟨Z139,(R u85 Z1168 85),(R u57 Z2067 57),Z3247⟩,⟨(R u78 Z491 78),Z1384,(R u62 Z2346 62),Z3641⟩,⟨(R u78 Z698 78),Z1620,(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z3982 u20 20)⟩,⟨Z930,(R u101 Z1889 101),Z2859,Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4115,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u21 Z1046 21),(R u101 Z1938 101),(R u121 Z2933 121)⟩,⟨(R u78 Z287 78),Z1222,Z2148,Z3325⟩,⟨Z520,(R u62 Z1507 62),Z2394,Z3757⟩,⟨(R (R u15 Z749 15) u143 143),(R u37 (R u1 Z1666 1) 37),(R u116 (R u100 Z2689 100) 116),(R Z4020 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4135,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u101 Z1996 101),(R u121 Z3037 121)⟩,⟨Z403,(R u121 Z1265 121),Z2215,Z3491⟩,⟨Z554,Z1557,(R Z2432 u79 79),Z3901⟩,⟨(R u78 Z818 78),(R u100 Z1751 100),(R u62 Z2767 62),Z4040⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4161,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1140 21),(R u100 Z2044 100),(R u62 Z3168 62)⟩,⟨Z463,(R Z1336 u92 92),(R u101 Z2310 101),Z3547⟩,⟨Z593,Z1583,(R u57 Z2490 57),Z3925⟩,⟨(R Z904 u20 20),(R u100 Z1799 100),Z2823,Z4060⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1182,(R u57 Z2080 57),Z3261⟩,⟨(R u78 Z497 78),(R Z1391 u92 92),(R u78 Z2362 78),Z3649⟩,⟨(R u78 Z712 78),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2610,Z3991⟩,⟨Z954,(R u101 Z1894 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4119,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 (R Z1059 u5 5) 21),Z1958,(R u121 Z2938 121)⟩,⟨(R u78 Z293 78),Z1227,(R Z2165 u108 108),Z3351⟩,⟨(R u15 Z525 15),(R u62 Z1518 62),(R u15 Z2400 15),Z3810⟩,⟨(R u15 Z784 15),(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2710 21) 37),(R Z4025 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4141,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1083 21),Z2009,(R u121 Z3041 121)⟩,⟨(R u1 Z408 1),(R u121 Z1277 121),(R Z2220 u108 108),Z3500⟩,⟨(R Z561 u79 79),(R u15 Z1561 15),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3907⟩,⟨Z823,Z1755,Z2776,Z4044⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1144 21),(R u100 Z2050 100),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨Z475,(R Z1340 u92 92),Z2325,Z3598⟩,⟨(R (R Z614 u92 92) u108 108),Z1592,Z2547,Z3931⟩,⟨Z922,Z1811,Z2832,Z4066⟩⟩,⟨⟨(R u100 Z177 100),Z1196,(R u121 Z2100 121),Z3299⟩,⟨Z501,(R u21 Z1452 21),(R u78 Z2373 78),Z3665⟩,⟨(R u78 Z719 78),Z1640,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4000⟩,⟨Z967,(R u101 Z1901 101),(R u116 Z2903 116),Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4125,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1064 85),(R u37 Z1969 37),(R u121 Z2942 121)⟩,⟨(R (R Z350 u69 69) u79 79),Z1232,(R Z2169 u108 108),Z3378⟩,⟨(R u15 Z531 15),(R u78 Z1532 78),Z2409,Z3824⟩,⟨Z794,Z1712,(R u101 (R u85 Z2736 85) 101),(R Z4029 u20 20)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4147,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1107 85),Z2025,(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z434 65),Z1296,(R u37 Z2278 37),Z3506⟩,⟨Z566,Z1566,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u21 (R u1 Z849 1) 21),Z1763,(R Z2801 u126 126),Z4050⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1158 85),(R u100 Z2055 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z484 u14 14),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u62 Z2335 62),Z3632⟩,⟨Z618,(R Z1605 u79 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3935⟩,⟨Z926,(R (R u100 Z1866 100) u108 108),Z2849,Z4071⟩⟩,⟨⟨(R u100 Z182 100),(R Z1205 u20 20),Z2117,(R (R Z3312 u124 124) u126 126)⟩,⟨Z505,(R Z1470 u157 157),Z2385,Z3689⟩,⟨(R u15 Z725 15),Z1652,Z2646,Z4007⟩,⟨Z983,(R u37 Z1907 37),(R u57 Z2925 57),Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4101,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1027,(R u101 Z1932 101),(R u121 Z2930 121)⟩,⟨(R u100 Z187 100),Z1219,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3321⟩,⟨(R u15 Z517 15),Z1500,Z2390,Z3742⟩,⟨(R u15 Z734 15),(R Z1657 u92 92),(R u116 (R u100 Z2683 100) 116),(R Z4017 u20 20)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4132,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1073 85),(R u101 Z1987 101),(R u121 Z2981 121)⟩,⟨(R Z378 u136 136),(R u57 Z1248 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3428⟩,⟨Z546,Z1553,Z2420,Z3895⟩,⟨(R u78 Z815 78),(R Z1735 u36 36),(R u62 Z2764 62),Z4036⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4154,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1130 21),(R Z2034 u36 36),(R Z3155 u126 126)⟩,⟨Z455,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2299 u173 173),Z3525⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u15 Z1573 15),(R Z2486 u108 108),(R Z3922 u20 20)⟩,⟨Z883,(R Z1788 u36 36),Z2813,Z4057⟩⟩,⟨⟨Z141,(R u85 Z1169 85),(R u57 Z2070 57),Z3258⟩,⟨(R u78 Z492 78),(R Z1388 u92 92),(R Z2351 u14 14),Z3644⟩,⟨(R u78 Z699 78),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2592,Z3984⟩,⟨Z932,(R u101 Z1890 101),Z2862,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4116,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u21 Z1048 21),(R u101 Z1939 101),(R u121 Z2934 121)⟩,⟨(R u78 Z288 78),Z1223,Z2150,Z3326⟩,⟨Z521,Z1511,(R u15 Z2395 15),Z3765⟩,⟨Z777,(R u37 (R u1 Z1672 1) 37),(R u116 (R u100 Z2692 100) 116),(R Z4021 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4136,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z1997 101),(R u121 Z3038 121)⟩,⟨Z404,(R u121 Z1268 121),(R Z2217 u108 108),Z3493⟩,⟨Z558,Z1558,Z2435,Z3902⟩,⟨(R u78 Z819 78),(R u100 Z1752 100),(R u62 Z2768 62),Z4041⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1141 21),Z2045,(R u62 Z3178 62)⟩,⟨Z469,(R Z1337 u92 92),(R u101 Z2311 101),Z3557⟩,⟨Z596,Z1584,Z2511,Z3927⟩,⟨(R Z906 u20 20),(R u100 Z1800 100),Z2824,Z4061⟩⟩,⟨⟨Z173,Z1190,Z2086,Z3262⟩,⟨(R u78 Z498 78),(R Z1392 u92 92),Z2366,Z3651⟩,⟨(R u78 Z713 78),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2613,Z3992⟩,⟨Z956,(R u101 Z1895 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4120,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1060 85),(R u37 Z1959 37),(R u121 Z2939 121)⟩,⟨(R Z296 u69 69),Z1228,(R Z2166 u108 108),Z3352⟩,⟨Z528,(R Z1521 u14 14),(R u15 Z2401 15),Z3816⟩,⟨(R u15 Z785 15),(R u101 (R u65 Z1698 65) 101),(R u37 (R u21 Z2716 21) 37),(R Z4026 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4142,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1085 21),Z2011,Z3105⟩,⟨(R u1 Z414 1),(R u121 Z1280 121),(R Z2221 u108 108),Z3501⟩,⟨(R Z563 u79 79),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3908⟩,⟨(R u21 (R u1 Z836 1) 21),Z1756,Z2792,Z4045⟩⟩,⟨⟨(R u65 Z117 65),(R Z1154 u151 151),Z2051,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨Z479,Z1341,Z2329,Z3603⟩,⟨(R (R Z615 u92 92) u108 108),Z1597,Z2548,Z3932⟩,⟨Z923,Z1817,Z2837,Z4068⟩⟩,⟨⟨Z178,Z1197,(R u121 Z2102 121),Z3300⟩,⟨(R u78 Z502 78),(R u21 Z1456 21),(R Z2376 u126 126),Z3666⟩,⟨(R u78 Z720 78),Z1641,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4001⟩,⟨Z970,(R u101 (R Z1904 u69 69) 101),Z2909,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4126,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1065 85),(R u37 Z1970 37),(R u121 Z2943 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1235,Z2170,Z3412⟩,⟨Z532,Z1537,Z2411,Z3825⟩,⟨Z795,Z1729,(R u101 (R u85 Z2742 85) 101),(R Z4030 u20 20)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4148,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1108 85),Z2026,(R u57 Z3117 57)⟩,⟨(R u65 Z437 65),Z1305,(R u37 Z2281 37),Z3517⟩,⟨Z570,(R u15 Z1569 15),(R Z2482 u108 108),Z3913⟩,⟨(R u85 (R u65 Z862 65) 85),Z1765,(R Z2803 u126 126),Z4052⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1159 85),(R u100 Z2056 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u78 Z486 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2340,Z3633⟩,⟨(R u78 Z650 78),Z1606,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3936⟩,⟨Z927,(R u37 Z1876 37),Z2850,Z4072⟩⟩,⟨⟨(R u100 Z183 100),Z1213,Z2122,(R (R Z3316 u124 124) u126 126)⟩,⟨Z512,(R u85 Z1475 85),(R u15 Z2386 15),Z3690⟩,⟨(R u15 Z727 15),(R Z1653 u92 92),(R u116 (R u100 Z2676 100) 116),Z4008⟩,⟨Z985,(R u37 Z1908 37),(R u57 Z2926 57),Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4102,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u116 Z1028 116),(R u101 Z1933 101),(R u121 Z2931 121)⟩,⟨(R (R Z272 u5 5) u14 14),Z1220,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3322⟩,⟨(R u15 Z518 15),Z1501,(R u15 Z2391 15),Z3749⟩,⟨(R u15 Z743 15),(R Z1658 u92 92),(R u116 (R u100 Z2685 100) 116),(R Z4018 u20 20)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4133,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1988 101),(R u121 Z2982 121)⟩,⟨Z400,(R u57 Z1251 57),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3488⟩,⟨Z547,Z1554,Z2425,Z3899⟩,⟨(R u78 Z816 78),(R u100 Z1749 100),Z2765,Z4037⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4155,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1131 21),(R u100 Z2042 100),(R u62 Z3166 62)⟩,⟨Z459,Z1333,(R u101 Z2304 101),Z3545⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1575,(R Z2487 u108 108),Z3923⟩,⟨Z901,(R u100 Z1796 100),Z2814,Z4058⟩⟩,⟨⟨Z146,(R u85 Z1170 85),(R u57 Z2074 57),Z3259⟩,⟨Z495,(R Z1389 u92 92),Z2356,Z3645⟩,⟨(R u78 Z701 78),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2594,Z3986⟩,⟨Z934,(R u101 Z1891 101),Z2863,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4117,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u21 Z1052 21),(R u101 Z1940 101),(R u121 Z2935 121)⟩,⟨(R u78 Z290 78),Z1225,Z2162,Z3327⟩,⟨Z522,(R u62 Z1513 62),(R u15 Z2398 15),Z3773⟩,⟨(R u15 Z782 15),(R u37 (R u1 Z1677 1) 37),(R (R u116 Z2695 116) u124 124),(R Z4023 u20 20)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4137,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1080 21),(R u101 Z1999 101),(R u121 Z3039 121)⟩,⟨Z405,(R u121 Z1271 121),(R Z2218 u108 108),Z3495⟩,⟨(R Z559 u79 79),(R u15 Z1559 15),Z2439,Z3903⟩,⟨Z821,(R u100 Z1753 100),(R u62 Z2770 62),Z4042⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1142 21),Z2046,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨Z473,(R Z1338 u92 92),(R u101 Z2313 101),Z3559⟩,⟨(R Z612 u92 92),Z1586,Z2537,Z3929⟩,⟨Z920,Z1808,Z2829,Z4064⟩⟩,⟨⟨Z175,Z1191,(R u121 Z2093 121),Z3263⟩,⟨Z499,Z1393,(R u78 Z2368 78),Z3661⟩,⟨(R u78 Z715 78),Z1634,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3996⟩,⟨(R Z957 u20 20),(R u101 Z1896 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4123,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1061 85),(R u37 Z1960 37),(R u121 Z2940 121)⟩,⟨(R u15 Z305 15),Z1230,(R Z2167 u108 108),Z3353⟩,⟨(R u15 Z529 15),Z1527,(R u15 Z2402 15),Z3820⟩,⟨(R u15 Z786 15),(R u101 (R u65 Z1703 65) 101),(R u37 (R u21 Z2719 21) 37),(R Z4027 u20 20)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4143,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1103 85),Z2019,(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u1 Z415 1),Z1288,Z2222,Z3503⟩,⟨(R Z564 u79 79),(R u15 Z1563 15),(R (R Z2459 u64 64) u176 176),Z3909⟩,⟨(R u21 (R u1 Z842 1) 21),Z1757,Z2795,Z4046⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1156 85),Z2052,Z3211⟩,⟨(R Z480 u14 14),Z1352,Z2330,Z3608⟩,⟨(R (R Z616 u92 92) u108 108),(R Z1600 u79 79),Z2551,Z3933⟩,⟨Z924,(R u116 (R u100 Z1850 100) 116),Z2840,Z4069⟩⟩,⟨⟨(R u100 Z180 100),Z1198,(R u121 Z2106 121),Z3310⟩,⟨(R u78 Z503 78),(R u21 Z1458 21),Z2382,Z3668⟩,⟨(R u78 Z722 78),Z1642,(R (R Z2620 u59 59) u179 179),Z4002⟩,⟨Z971,Z1905,(R u57 Z2923 57),Z4090⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4127,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1066 85),(R u37 Z1972 37),(R u121 Z2944 121)⟩,⟨Z353,(R u57 Z1239 57),Z2188,Z3417⟩,⟨Z536,(R u78 Z1538 78),Z2413,Z3854⟩,⟨Z796,Z1730,(R u101 (R u85 Z2745 85) 101),(R Z4033 u20 20)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4149,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1112 85),Z2027,(R u57 Z3118 57)⟩,⟨(R u65 Z441 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2284 37),Z3519⟩,⟨(R (R Z587 u44 44) u140 140),(R u15 Z1570 15),(R Z2483 u108 108),Z3914⟩,⟨(R u85 (R u65 Z868 65) 85),Z1782,Z2806,Z4054⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1166 85),Z2057,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z488,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u62 Z2341 62),Z3635⟩,⟨(R u78 Z651 78),Z1609,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3939⟩,⟨Z928,(R u37 Z1880 37),Z2855,Z4073⟩⟩,⟨⟨Z184,Z1214,Z2124,Z3317⟩,⟨(R u15 Z513 15),(R u85 Z1481 85),Z2387,Z3694⟩,⟨(R u15 Z728 15),(R Z1654 u92 92),(R u116 Z2677 116),Z4009⟩,⟨Z1016,(R u37 Z1910 37),(R u57 Z2927 57),Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
