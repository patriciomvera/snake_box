import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s2753081 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (lf 10805813393) (lf 12819325111) (lf 13208364209916567371846)) (node (node (lf 9731907717) (lf 116557896908816) (lf 9731907717) (lf 9731907717)) (lf 6715398561535624495238) (lf 13960265864) (lf 140753462198448)) (node (node (lf 29139004465171) (lf 1925283) (lf 29139004465171) (lf 29139004465171)) (lf 4228259887) (lf 1728595) (lf 141304359002361)) (node (node (lf 1261025489527685140) (lf 123159530176596) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 34638307680295) (lf 12839492374438240419868) (lf 3260715))) (node (node (node (lf 2483200005) (lf 3424615) (lf 2483200005) (lf 2483200005)) (lf 1368227) (lf 565315) (lf 1925227)) (node (node (lf 918820095555379332) (lf 10201096216) (lf 918820095555379332) (lf 918820095555379332)) (lf 10920940892388331913224) (lf 663629) (lf 1859763)) (node (node (lf 99516071190675) (lf 11275165736) (lf 99516071190675) (lf 99516071190675)) (lf 16040452239) (lf 1531270608053633044) (lf 3260675)) (node (node (lf 14698127515) (lf 125359358771296) (lf 14698127515) (lf 14698127515)) (lf 101717107974313) (lf 140202833862871) (lf 3424567))) (node (node (node (lf 4764803079) (lf 3342703) (lf 4764803079) (lf 4764803079)) (lf 99517145063557) (lf 15369674949) (lf 15906676909)) (node (node (lf 44532435656713) (lf 100066027552796) (lf 44532435656713) (lf 44532435656713)) (lf 876591) (lf 7449862223) (lf 17114833147)) (node (node (lf 7822122132367603810436) (lf 139650057355316) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 797232803100295312) (lf 122060220809366) (lf 3457297)) (node (node (lf 846763051944411276) (lf 138553901154406) (lf 846763051944411276) (lf 846763051944411276)) (lf 8254906427) (lf 1585320401457250336) (lf 3227973))) (node (node (node (lf 22541129293831) (lf 3539325) (lf 22541129293831) (lf 22541129293831)) (lf 30239724199943) (lf 13893165191) (lf 17114718415)) (node (node (lf 1543675923) (lf 12080930868) (lf 1543675923) (lf 1543675923)) (lf 3020201997) (lf 15101206735) (lf 2089087)) (node (node (lf 12282175639) (lf 14362894422) (lf 12282175639) (lf 12282175639)) (lf 29140480991253) (lf 8389402715) (lf 3277083)) (node (lf 855771900466610318) (lf 139100905971869) (lf 59930430971941) (lf 3375445)))) (node (node (node (node (lf 1335429) (lf 3490145) (lf 1335429) (lf 1335429)) (lf 15100813457) (lf 140200551833775) (lf 127008828350631)) (node (node (lf 92919001391241) (lf 126453501706256) (lf 92919001391241) (lf 92919001391241)) (lf 1384489) (lf 647235) (lf 140753327751344)) (node (node (lf 29139004497941) (lf 16912769148) (lf 29139004497941) (lf 29139004497941)) (lf 4228243471) (lf 6107619411) (lf 141304358969569)) (node (node (lf 101715631349911) (lf 15772319828) (lf 101715631349911) (lf 101715631349911)) (lf 1396146124410372118) (lf 69825498701915) (lf 3359023))) (node (node (node (lf 10000343173) (lf 3178857) (lf 10000343173) (lf 10000343173)) (lf 29140078370853) (lf 1614019) (lf 1007723)) (node (node (lf 1216014781417381894) (lf 123155503644696) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 101716705222823) (lf 14027432133) (lf 17181909176)) (node (node (lf 117110136283283) (lf 139649252048936) (lf 117110136283283) (lf 117110136283283)) (lf 3288719377) (lf 117112082825364) (lf 3416479)) (node (node (lf 14698373275) (lf 16644833376) (lf 14698373275) (lf 14698373275)) (lf 136901614297257) (lf 17114603743) (lf 3359035))) (node (node (node (lf 9597689991) (lf 3539315) (lf 9597689991) (lf 9597689991)) (lf 125906229502117) (lf 117111747289221) (lf 139104127590605)) (node (node (lf 82209907429036952849055752) (lf 117658213859356) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1417379) (lf 16040730831) (lf 17114816699)) (node (node (lf 30238247673863) (lf 117659958689846) (lf 30238247673863) (lf 30238247673863)) (lf 3557187603) (lf 1794139) (lf 3326229)) (node (node (lf 14966595739) (lf 16912449643) (lf 14966595739) (lf 14966595739)) (lf 12685107355) (lf 1153045214564843680) (lf 3211591))) (node (node (node (lf 22541666164741) (lf 3441023) (lf 22541666164741) (lf 22541666164741)) (lf 88859811084653856798556166) (lf 127008023109831) (lf 140203773452463)) (node (node (lf 10403094675) (lf 1335363) (lf 10403094675) (lf 10403094675)) (lf 12685025453) (lf 123709085573265) (lf 1720444884026638398)) (node (node (lf 118209782161559) (lf 15302418532) (lf 118209782161559) (lf 118209782161559)) (lf 1387137825643986964) (lf 8389353501) (lf 3211559)) (node (lf 999903581619536014) (lf 1135011022429913244) (lf 13134568226422340206628) (lf 3539285)))) (node (node (node (node (lf 1597575) (lf 3309923) (lf 1597575) (lf 1597575)) (lf 123705863905425) (lf 4228259873) (lf 127008761233574)) (node (node (lf 6198790635083801870468) (lf 138548129792016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 57727649128487) (lf 1679555) (lf 811091)) (node (node (lf 46732801155093) (lf 100066832859176) (lf 46732801155093) (lf 46732801155093)) (lf 12819243183) (lf 14698586323) (lf 17249050849)) (node (node (lf 828750302635278484) (lf 123159664394326) (lf 828750302635278484) (lf 828750302635278484)) (lf 105015777091751) (lf 69825364451415) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (lf 55528088969221) (lf 1613893) (lf 2056427)) (node (node (lf 113809185431687) (lf 15771828248) (lf 113809185431687) (lf 113809185431687)) (lf 101716705222793) (lf 15906480269) (lf 2056315)) (node (node (lf 99516071190661) (lf 116560312827956) (lf 99516071190661) (lf 99516071190661)) (lf 11215841098488869093392) (lf 1540282755446358086) (lf 3547567)) (node (node (lf 86322065875085) (lf 15301697636) (lf 86322065875085) (lf 86322065875085)) (lf 136901614280857) (lf 140202699579599) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3219847) (lf 11208351879) (lf 11208351879)) (lf 8412526037914533249156) (lf 1630279) (lf 69826438291535)) (node (node (lf 97317584773257) (lf 10469859356) (lf 97317584773257) (lf 97317584773257)) (lf 1532079) (lf 16040845519) (lf 8389615725)) (node (node (lf 47832446984199) (lf 12214689846) (lf 47832446984199) (lf 47832446984199)) (lf 12282405043) (lf 6376087579) (lf 3375385)) (node (node (lf 10403111055) (lf 16913465468) (lf 10403111055) (lf 10403111055)) (lf 12550824091) (lf 106993846205060452603936802) (lf 3162443))) (node (node (node (lf 84122371432583) (lf 85771570872336) (lf 84122371432583) (lf 84122371432583)) (lf 127005338443943) (lf 8486466157489704943750) (lf 17248936173)) (node (node (lf 14161207443) (lf 14362001443) (lf 14161207443) (lf 14161207443)) (lf 11611185293) (lf 14027432081) (lf 141304358985919)) (node (node (lf 12282159239) (lf 1597547) (lf 12282159239) (lf 12282159239)) (lf 103916265447589) (lf 8389402701) (lf 3408169)) (node (lf 53328528777241) (lf 4228341815) (lf 129757741858980) (lf 3473751)))) (node (node (node (node (lf 1089541) (lf 3457381) (lf 1089541) (lf 1089541)) (lf 319523) (lf 175926021586976) (lf 197919140266084)) (node (node (lf 95118293082253) (lf 10939990040) (lf 95118293082253) (lf 95118293082253)) (lf 10920688686960707141640) (lf 1794243) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 117659019165736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 11745419407) (lf 14698569875) (lf 3187075)) (node (node (lf 1270064574820999186) (lf 15772336214) (lf 1270064574820999186) (lf 1270064574820999186)) (lf 855785096552530070) (lf 123710025195735) (lf 3506485))) (node (node (node (lf 7231862348606289805445) (lf 3211631) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 88255274378863047984037892) (lf 11953940561512599404548) (lf 13429720636300764741676)) (node (node (lf 13892706439) (lf 10469269532) (lf 13892706439) (lf 13892706439)) (lf 828755251310133384) (lf 6376005711) (lf 8523833435)) (node (node (lf 117108525670533) (lf 12080472116) (lf 117108525670533) (lf 117108525670533)) (lf 97318390276241) (lf 12617996332616565440534) (lf 3227913)) (node (node (lf 6936696433977169445004) (lf 139653278580836) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1116994424628740248) (lf 9371954918371161194702) (lf 3506497))) (node (node (node (lf 13356032135) (lf 3391869) (lf 13356032135) (lf 13356032135)) (lf 56628003282983) (lf 12027664488512300269574) (lf 13503584176538449985582)) (node (node (lf 7674638256168252850316) (lf 139648446742556) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1053944579064430754) (lf 1712209) (lf 1153060609606910140)) (node (node (lf 10268893331) (lf 139650191573046) (lf 10268893331) (lf 10268893331)) (lf 12282388627) (lf 14698569883) (lf 3490073)) (node (lf 14966546575) (lf 139100906021045) (lf 59930430972003) (lf 3293515))) (node (node (node (lf 10268778631) (lf 98965710602256) (lf 10268778631) (lf 10268778631)) (lf 100617059360903) (lf 13960265924) (lf 17248919761)) (node (node (lf 1220629) (lf 15301640227) (lf 1220629) (lf 1220629)) (lf 15906218125) (lf 1843409) (lf 1153061709118554302)) (node (node (lf 7896026202252887867526) (lf 16913031292) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 828761849185206420) (lf 5704884253) (lf 3522857)) (node (lf 53328528744465) (lf 8523341871) (lf 61029942616135) (lf 3277149))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3375457) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15100813469) (lf 140200551866551) (lf 13208364209916567371814)) (node (node (lf 92919001325701) (lf 117657408552976) (lf 92919001325701) (lf 92919001325701)) (lf 8486322024707362447522) (lf 13960249480) (lf 130857723101360)) (node (node (lf 46731190509587) (lf 2031651) (lf 46731190509587) (lf 46731190509587)) (lf 7449485359) (lf 5839167571) (lf 17249067261)) (node (node (lf 1261021641035644936) (lf 125358553464916) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 34638307581975) (lf 12839492371139302883356) (lf 3309867))) (node (node (node (lf 4630683653) (lf 3457383) (lf 4630683653) (lf 4630683653)) (lf 1466531) (lf 581699) (lf 893035)) (node (node (lf 918828891648401540) (lf 13087473688) (lf 918828891648401540) (lf 918828891648401540)) (lf 97318121824421) (lf 630853) (lf 1728691)) (node (node (lf 117108257235091) (lf 15771959336) (lf 117108257235091) (lf 117108257235091)) (lf 8781505959783715618958) (lf 14295908548) (lf 3293443)) (node (node (lf 120407060603027) (lf 126458870415456) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 15101321431) (lf 3473719))) (node (node (node (lf 2617434119) (lf 3482023) (lf 2617434119) (lf 2617434119)) (lf 125906229469349) (lf 14295801989) (lf 16980484301)) (node (node (lf 44533509398537) (lf 10469531676) (lf 44533509398537) (lf 44533509398537)) (lf 876603) (lf 7449731087) (lf 16980599003)) (node (node (lf 1237015) (lf 12214362166) (lf 1237015) (lf 1237015)) (lf 1466419) (lf 118211594469526) (lf 3522835)) (node (node (lf 846764701413179532) (lf 139653412798566) (lf 846764701413179532) (lf 846764701413179532)) (lf 11585104751532957909018) (lf 140752589668560) (lf 3293509))) (node (node (node (lf 22541666164743) (lf 3359103) (lf 22541666164743) (lf 22541666164743)) (lf 56628540203047) (lf 15503909063) (lf 17114718383)) (node (node (lf 1812127763) (lf 12214255651) (lf 1812127763) (lf 1812127763)) (lf 7315234853) (lf 1712335) (lf 1720444884832075870)) (node (node (lf 14429659287) (lf 15033172035) (lf 14429659287) (lf 14429659287)) (lf 169328347856932) (lf 6510305309) (lf 3326235)) (node (lf 999887088542466190) (lf 139100905906333) (lf 57731139018789) (lf 3391829)))) (node (node (node (node (lf 1597573) (lf 3514795) (lf 1597573) (lf 1597573)) (lf 88521223381137) (lf 17114325175) (lf 131407143297191)) (node (node (lf 10268844169) (lf 9664552976) (lf 10268844169) (lf 10268844169)) (lf 26940786663461) (lf 745551) (lf 1007715)) (node (node (lf 46731190542357) (lf 17046683683) (lf 46731190542357) (lf 46731190542357)) (lf 7449600047) (lf 5839151123) (lf 17249067233)) (node (node (lf 101715094446217) (lf 16644735060) (lf 101715094446217) (lf 101715094446217)) (lf 1396149973036613654) (lf 53332690001999) (lf 3211569))) (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (lf 55528357437477) (lf 1630403) (lf 1941739)) (node (node (lf 1216014783430647814) (lf 125354526933016) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 101716168335497) (lf 15906513101) (lf 17181909176)) (node (node (lf 86321931657349) (lf 100067638165556) (lf 86321931657349) (lf 86321931657349)) (lf 3288703017) (lf 14295793812) (lf 3449251)) (node (node (lf 981886983818403986) (lf 138553498501216) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614297241) (lf 140202699612375) (lf 3391803))) (node (node (node (lf 10134560903) (lf 3252619) (lf 10134560903) (lf 10134560903)) (lf 125906229436549) (lf 125907840311429) (lf 139104127590573)) (node (node (lf 97316510998665) (lf 123155772080156) (lf 97316510998665) (lf 97316510998665)) (lf 1532077) (lf 14966972615) (lf 16846119099)) (node (node (lf 47830433718279) (lf 123157516910646) (lf 47830433718279) (lf 47830433718279)) (lf 3959873587) (lf 778331) (lf 3211543)) (node (node (lf 12819112087) (lf 16913358972) (lf 12819112087) (lf 12819112087)) (lf 16845873339) (lf 1153045214564843680) (lf 3227975))) (node (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (lf 88859811120685952352403462) (lf 118211393151111) (lf 131407143362735)) (node (node (lf 12013707411) (lf 1597603) (lf 12013707411) (lf 12013707411)) (lf 11879686285) (lf 14027448465) (lf 14093884496544365527102)) (node (node (lf 12282159251) (lf 15435874371) (lf 12282159251) (lf 12282159251)) (lf 169328347742228) (lf 6510256205) (lf 3309863)) (node (lf 999903581216882830) (lf 1135011022429847708) (lf 13134550210374361710628) (lf 3359063)))) (node (node (node (node (lf 1335443) (lf 3375461) (lf 1335443) (lf 1335443)) (lf 1008894837687255184) (lf 175926021586976) (lf 130857387475110)) (node (node (lf 24740957921293) (lf 139647641436176) (lf 24740957921293) (lf 24740957921293)) (lf 26940786647049) (lf 1794253) (lf 811059)) (node (node (lf 46731190509573) (lf 11274838056) (lf 46731190509573) (lf 46731190509573)) (lf 11879702671) (lf 14295916691) (lf 17249018081)) (node (node (lf 828746454143238280) (lf 125358687682646) (lf 828746454143238280) (lf 828746454143238280)) (lf 101717107859607) (lf 69825364418639) (lf 3391797))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (lf 55528894341157) (lf 55531042086981) (lf 1941613)) (node (node (lf 11745239183) (lf 16644243480) (lf 11745239183) (lf 11745239183)) (lf 6789194545579406164104) (lf 1062963875027648652) (lf 8523849851)) (node (node (lf 117108257235077) (lf 117659824472116) (lf 117108257235077) (lf 117108257235077)) (lf 97318524493969) (lf 1540282755446358038) (lf 3383707)) (node (node (lf 103914386186381) (lf 15772450916) (lf 103914386186381) (lf 103914386186381)) (lf 136901614182553) (lf 14967038159) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3277179) (lf 13355835527) (lf 13355835527)) (lf 8412526040113556504708) (lf 56630687948871) (lf 69826438291503)) (node (node (lf 6493974569610265067656) (lf 15771861020) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1925295) (lf 14966972559) (lf 208915598884972)) (node (node (lf 10256632912558071889926) (lf 15772074038) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 12550840499) (lf 14967070931) (lf 3408153)) (node (node (lf 12819062935) (lf 17047683198) (lf 12819062935) (lf 12819062935)) (lf 16845856923) (lf 15504023779) (lf 3195211))) (node (node (node (lf 92918464454791) (lf 9663963152) (lf 92918464454791) (lf 92918464454791)) (lf 100616656707719) (lf 14027382981) (lf 17248936145)) (node (node (lf 12013756563) (lf 14362632278) (lf 12013756563) (lf 12013756563)) (lf 15906218149) (lf 15101206733) (lf 141304358887647)) (node (node (lf 14429642887) (lf 2031683) (lf 14429642887) (lf 14429642887)) (lf 101716973625493) (lf 6510190621) (lf 3424553)) (node (lf 2214830097) (lf 8523341883) (lf 125909249589412) (lf 3490135)))) (node (node (node (node (lf 1409359877) (lf 3539301) (lf 1409359877) (lf 1409359877)) (lf 417827) (lf 175926021586976) (lf 1621353597059760168)) (node (node (lf 112710479126669) (lf 92369177608216) (lf 112710479126669) (lf 112710479126669)) (lf 10920940892388331929636) (lf 1053962173398220994) (lf 2056403)) (node (node (lf 83418980732527781374738436) (lf 123156577386536) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 16040452263) (lf 8043744303020015894674) (lf 3195139)) (node (node (lf 1270064576834273307) (lf 16644751446) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 828762948696850582) (lf 140202833862875) (lf 3522869))) (node (node (node (lf 1105927) (lf 3244399) (lf 1105927) (lf 1105927)) (lf 99517413531813) (lf 14295867589) (lf 13429788191944845393964)) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (lf 828759099802173576) (lf 7449747535) (lf 8523833403)) (node (node (lf 117110136348821) (lf 15772057652) (lf 117110136348821) (lf 117110136348821)) (lf 11879686313) (lf 122609976631495) (lf 3326217)) (node (node (lf 720662262378037388) (lf 15435915366) (lf 720662262378037388) (lf 720662262378037388)) (lf 1116994424628641944) (lf 1843297) (lf 3522881))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 30239321546759) (lf 12027736546106338197510) (lf 17114718439)) (node (node (lf 7674638256168252850312) (lf 11274616867) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1417261) (lf 53331750412305) (lf 140754468946108)) (node (node (lf 100615582834835) (lf 14227767363) (lf 100615582834835) (lf 100615582834835)) (lf 12550824083) (lf 16846119067) (lf 3522841)) (node (lf 14966841499) (lf 139100906021021) (lf 57731139264549) (lf 3342667))) (node (node (node (lf 11342520455) (lf 100065222246416) (lf 11342520455) (lf 11342520455)) (lf 127005875364007) (lf 114362498449544) (lf 17248919729)) (node (node (lf 15944596496403) (lf 15302156388) (lf 15944596496403) (lf 15944596496403)) (lf 8707709976289488437388) (lf 15101206673) (lf 1153061709118423230)) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (lf 846776247694688404) (lf 8389304349) (lf 3162411)) (node (lf 6509830169) (lf 69823216705591) (lf 61029942616103) (lf 3342685))))) (node (node (node (node (node (lf 1106053) (lf 3408225) (lf 1106053) (lf 1106053)) (lf 10805780625) (lf 17114325179) (lf 13208337187768711561254)) (node (node (lf 10268778629) (lf 123154966773776) (lf 10268778629) (lf 10268778629)) (lf 8486285992611741450374) (lf 647245) (lf 1153052362329948336)) (node (node (lf 46732801122323) (lf 2031779) (lf 46732801122323) (lf 46732801122323)) (lf 4228243495) (lf 6107603027) (lf 141304359002337)) (node (node (lf 1261025489527685128) (lf 126458065109076) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 1396149973036711974) (lf 1826911) (lf 3326251))) (node (node (node (lf 4630814725) (lf 3506535) (lf 4630814725) (lf 4630814725)) (lf 1859747) (lf 680003) (lf 909419)) (node (node (lf 918828892453732493) (lf 116558433779736) (lf 918828892453732493) (lf 918828892453732493)) (lf 101716168335525) (lf 7315497029) (lf 137454121795762)) (node (node (lf 99516339626131) (lf 16644374568) (lf 99516339626131) (lf 99516339626131)) (lf 1450033) (lf 14295908500) (lf 3326211)) (node (node (lf 12550627475) (lf 15033262176) (lf 12550627475) (lf 12550627475)) (lf 136901614297269) (lf 140202833862863) (lf 3506487))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (lf 125905424130181) (lf 15369543813) (lf 16980484269)) (node (node (lf 82209907429036952849072140) (lf 13087506460) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 10994736881380318609442) (lf 14027448519) (lf 16980598971)) (node (node (lf 30238247673875) (lf 13087719478) (lf 30238247673875) (lf 30238247673875)) (lf 3691421747) (lf 122060220711062) (lf 3178773)) (node (node (lf 10805797007) (lf 2031723) (lf 10805797007) (lf 10805797007)) (lf 12819341499) (lf 123709957996704) (lf 3342661))) (node (node (node (lf 13745036271621) (lf 3383707) (lf 13745036271621) (lf 13745036271621)) (lf 56628540137479) (lf 14430036103) (lf 16040714415)) (node (node (lf 82814444134824463330082835) (lf 12215148598) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11068532859376786243596) (lf 14027448465) (lf 1720444884832075838)) (node (node (lf 100615582834823) (lf 15033983072) (lf 100615582834823) (lf 100615582834823)) (lf 169328347856916) (lf 8389353557) (lf 3309861)) (node (lf 999903581619568790) (lf 851282596235411612) (lf 59930162274341) (lf 3473749)))) (node (node (node (node (lf 1204359) (lf 3539297) (lf 1204359) (lf 1204359)) (lf 123705863938201) (lf 17114325167) (lf 130857387704518)) (node (node (lf 11342585993) (lf 15771762704) (lf 11342585993) (lf 11342585993)) (lf 22542605918217) (lf 12175328519692063703106) (lf 1007699)) (node (node (lf 29138736029701) (lf 17046986878) (lf 29138736029701) (lf 29138736029701)) (lf 91277957943850287122137102) (lf 6107586579) (lf 17249050873)) (node (node (lf 6789122479188201341064) (lf 138552693194836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 11437260579116744491030) (lf 69825498701911) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3228009) (lf 13221568645) (lf 13221568645)) (lf 29139809902597) (lf 1728707) (lf 1958123)) (node (node (lf 9731956871) (lf 126454038577176) (lf 9731956871) (lf 9731956871)) (lf 101716705222821) (lf 15906480325) (lf 2039992)) (node (node (lf 99516339658901) (lf 12080144436) (lf 99516339658901) (lf 99516339658901)) (lf 3288702993) (lf 1761367) (lf 3482023)) (node (node (lf 1286173) (lf 139653010145376) (lf 1286173) (lf 1286173)) (lf 101716973658265) (lf 14967070935) (lf 3277119))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (lf 6641602578041397330052) (lf 125908377182341) (lf 9298226494919463764140)) (node (node (lf 114908697043081) (lf 125354795368476) (lf 114908697043081) (lf 114908697043081)) (lf 1925293) (lf 16040714439) (lf 9372081034554964132026)) (node (node (lf 47832447000599) (lf 125356540198966) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 745555) (lf 3277079)) (node (node (lf 14966595735) (lf 17046683755) (lf 14966595735) (lf 14966595735)) (lf 12819325083) (lf 140752589553824) (lf 3293511))) (node (node (node (lf 9739988966106397196292) (lf 3539327) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 100617059377319) (lf 127007486173319) (lf 140203773255855)) (node (node (lf 14161191059) (lf 14227767331) (lf 14161191059) (lf 14161191059)) (lf 15906250925) (lf 15101206733) (lf 141304358985967)) (node (node (lf 14429642899) (lf 15436636262) (lf 14429642899) (lf 14429642899)) (lf 101716973740197) (lf 8389402709) (lf 3326247)) (node (lf 1318945) (lf 1135011022027194524) (lf 13134568224772871192612) (lf 3408215)))) (node (node (node (node (lf 1597587) (lf 3391845) (lf 1597587) (lf 1597587)) (lf 1335331) (lf 21475344432) (lf 1071983720075411622)) (node (node (lf 9887797112474236461060) (lf 85772107743256) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 57727649128485) (lf 1695939) (lf 679987)) (node (node (lf 46732801187861) (lf 13087604776) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 14698602707) (lf 1157564759124410592)) (node (node (lf 828750302635278472) (lf 126458199326806) (lf 828750302635278472) (lf 828750302635278472)) (lf 105015642742935) (lf 12913153249393756520526) (lf 3424565))) (node (node (node (lf 13221666949) (lf 3309933) (lf 13221666949) (lf 13221666949)) (lf 55528357404677) (lf 55531042021381) (lf 68726792429645)) (node (node (lf 13892722831) (lf 138548666662936) (lf 13892722831) (lf 13892722831)) (lf 828759099802173604) (lf 1695823) (lf 8389615707)) (node (node (lf 117110136316053) (lf 123157382692916) (lf 117110136316053) (lf 117110136316053)) (lf 11879702697) (lf 1540278906820018198) (lf 3178761)) (node (node (lf 88521223348365) (lf 16644866148) (lf 88521223348365) (lf 88521223348365)) (lf 833265998702641304) (lf 17114587351) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3309947) (lf 11208417415) (lf 11208417415)) (lf 1368103) (lf 47834057990151) (lf 69826438094895)) (node (node (lf 7674566190327676371080) (lf 16644276252) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1532067) (lf 16040714383) (lf 141304224768189)) (node (node (lf 10256777027746147745798) (lf 16644489270) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 12148170899) (lf 16846151899) (lf 3424537)) (node (node (lf 14966546583) (lf 139654889193596) (lf 14966546583) (lf 14966546583)) (lf 9224227824150620029082) (lf 8634112179769926238370) (lf 3244363))) (node (node (node (lf 9731907719) (lf 10939924496) (lf 9731907719) (lf 9731907719)) (lf 127005875314855) (lf 13356277897) (lf 17248936113)) (node (node (lf 14161240211) (lf 15033172003) (lf 14161240211) (lf 14161240211)) (lf 12684992653) (lf 123709085556881) (lf 141304358887615)) (node (node (lf 14429905047) (lf 2031811) (lf 14429905047) (lf 14429905047)) (lf 846777897163571364) (lf 8389402653) (lf 3457321)) (node (lf 6509830173) (lf 4228309039) (lf 129757741613220) (lf 3539287)))) (node (node (node (node (lf 2483101701) (lf 3359079) (lf 2483101701) (lf 2483101701)) (lf 811043) (lf 21475229728) (lf 197919140266024)) (node (node (lf 112710479093893) (lf 98966247473176) (lf 112710479093893) (lf 112710479093893)) (lf 10920940888539839889416) (lf 1679437) (lf 2056371)) (node (node (lf 83418980840616371454885892) (lf 125355600674856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12819226767) (lf 1744981) (lf 3227907)) (node (node (lf 10537361555) (lf 138552827412566) (lf 10537361555) (lf 10537361555)) (lf 855785096552431766) (lf 15101321435) (lf 3359031))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (lf 95119098552453) (lf 15369609413) (lf 16980484325)) (node (node (lf 927837190414786694) (lf 92369446043676) (lf 927837190414786694) (lf 927837190414786694)) (lf 828759099802157192) (lf 6375989319) (lf 8255135803)) (node (node (lf 117110136283269) (lf 16644472884) (lf 117110136283269) (lf 117110136283269)) (lf 11879686289) (lf 122609976533143) (lf 3178765)) (node (node (lf 846764701413228692) (lf 15772467302) (lf 846764701413228692) (lf 846764701413228692)) (lf 1116994424494424216) (lf 6510338129) (lf 3547567))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (lf 56628540153895) (lf 14430101703) (lf 16040911055)) (node (node (lf 7674638256168252833928) (lf 11275624488) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288703013) (lf 1513262256791076940) (lf 139105000063164)) (node (node (lf 118207768879251) (lf 14228676692) (lf 118207768879251) (lf 118207768879251)) (lf 6863008549520194945170) (lf 1126021967331868826) (lf 3195163)) (node (lf 14966513807) (lf 103915996946589) (lf 59930162520101) (lf 3178833))) (node (node (node (lf 84122371432581) (lf 9664225296) (lf 84122371432581) (lf 84122371432581)) (lf 127005338427527) (lf 114362498449544) (lf 17248690353)) (node (node (lf 29138736029715) (lf 15436374118) (lf 29138736029715) (lf 29138736029715)) (lf 1433647) (lf 1712273) (lf 1153061708313116862)) (node (node (lf 18143619768341) (lf 17047249022) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163456660) (lf 8389238813) (lf 3195179)) (node (lf 6509830161) (lf 69823216672815) (lf 57731273252903) (lf 3211615))))) (node (node (node (node (node (lf 1204357) (lf 3440993) (lf 1204357) (lf 1204357)) (lf 15100813465) (lf 12819292335) (lf 13208364209366475784230)) (node (node (lf 11342520453) (lf 125353990062096) (lf 11342520453) (lf 11342520453)) (lf 8486322024707295297670) (lf 745549) (lf 140753461969072)) (node (node (lf 15944596496389) (lf 16912449571) (lf 15944596496389) (lf 15944596496389)) (lf 7449468967) (lf 5704933395) (lf 17249067257)) (node (node (lf 1261025489527668744) (lf 14227955796) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 1396149973036711958) (lf 53332690034775) (lf 3457325))) (node (node (node (lf 9463472261) (lf 3539303) (lf 9463472261) (lf 9463472261)) (lf 1351717) (lf 811075) (lf 876643)) (node (node (lf 918828892453707908) (lf 117657945423896) (lf 918828892453707908) (lf 918828892453707908)) (lf 92919941079177) (lf 893005) (lf 2097401)) (node (node (lf 117108525670547) (lf 138549740404776) (lf 117108525670547) (lf 117108525670547)) (lf 3288719401) (lf 117112082825364) (lf 3350935)) (node (node (lf 14698111123) (lf 15772418144) (lf 14698111123) (lf 14698111123)) (lf 101717107875993) (lf 15101321423) (lf 3522871))) (node (node (node (lf 4765048839) (lf 3391859) (lf 4765048839) (lf 4765048839)) (lf 99517413499013) (lf 125908377247941) (lf 15906480301)) (node (node (lf 82209907429036952849072136) (lf 116558702215196) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1433773) (lf 14966989007) (lf 17114816731)) (node (node (lf 47830433718291) (lf 116560447045686) (lf 47830433718291) (lf 47830433718291)) (lf 3959857203) (lf 999917328870719638) (lf 3277077)) (node (node (lf 12819112091) (lf 2031851) (lf 12819112091) (lf 12819112091)) (lf 12685107379) (lf 140752589668512) (lf 3162439))) (node (node (node (lf 22541129293829) (lf 3408255) (lf 22541129293829) (lf 22541129293829)) (lf 88858040197222780681601030) (lf 15503777927) (lf 140203773452495)) (node (node (lf 10134659219) (lf 1597475) (lf 10134659219) (lf 10134659219)) (lf 11879686309) (lf 15101206735) (lf 1720444884831944766)) (node (node (lf 118207768879239) (lf 15301640259) (lf 118207768879239) (lf 118207768879239)) (lf 1387137825643986964) (lf 6107602973) (lf 3326245)) (node (lf 999903581619568782) (lf 1135011022429913260) (lf 13134568226422340206660) (lf 3490133)))) (node (node (node (node (lf 1335431) (lf 3195235) (lf 1335431) (lf 1335431)) (lf 123705863938193) (lf 1144019321196298414) (lf 130857387704486)) (node (node (lf 11342651529) (lf 16644177936) (lf 11342651529) (lf 11342651529)) (lf 26940786663433) (lf 1695949) (lf 1007667)) (node (node (lf 46730922074117) (lf 98967321215016) (lf 46730922074117) (lf 46730922074117)) (lf 11879702695) (lf 14430150867) (lf 141304224751841)) (node (node (lf 720660063086346376) (lf 139652204838996) (lf 720660063086346376) (lf 720660063086346376)) (lf 101717107957927) (lf 69825498701903) (lf 3277107))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (lf 55528894308389) (lf 1859779) (lf 1925347)) (node (node (lf 96216999387271) (lf 10201423896) (lf 96216999387271) (lf 96216999387271)) (lf 101716168319113) (lf 13758931085) (lf 17181909176)) (node (node (lf 117108525703317) (lf 13087703092) (lf 117108525703317) (lf 117108525703317)) (lf 3288670225) (lf 52232641372183) (lf 3514795)) (node (node (lf 88521223397525) (lf 126459138850916) (lf 88521223397525) (lf 88521223397525)) (lf 136901614280873) (lf 17114587355) (lf 3350935))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (lf 8412490009117514285188) (lf 8412670172895966150788) (lf 1957999)) (node (node (lf 114910844559501) (lf 126454307012636) (lf 114910844559501) (lf 114910844559501)) (lf 1433763) (lf 13893165199) (lf 2072701)) (node (node (lf 47832446984211) (lf 126456051843126) (lf 47832446984211) (lf 47832446984211)) (lf 92484965266054652776169490) (lf 1007707) (lf 3326231)) (node (node (lf 14966841505) (lf 17047576702) (lf 14966841505) (lf 14966841505)) (lf 16845889723) (lf 6913040483) (lf 3342663))) (node (node (node (lf 9740061023700435124228) (lf 83572547584016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 96218610196615) (lf 127008023044231) (lf 9372022478413690945710)) (node (node (lf 10403111059) (lf 14228414548) (lf 10403111059) (lf 10403111059)) (lf 12684992677) (lf 1712333) (lf 141304358985951)) (node (node (lf 118209782145171) (lf 1925187) (lf 118209782145171) (lf 118209782145171)) (lf 101716973740181) (lf 6510256157) (lf 3375401)) (node (lf 2214830105) (lf 1564735) (lf 129757741859012) (lf 3424599)))) (node (node (node (node (lf 873787397950718084) (lf 3424613) (lf 873787397950718084) (lf 873787397950718084)) (lf 303139) (lf 21475344416) (lf 57731273498665)) (node (node (lf 86321394720901) (lf 10200834072) (lf 86321394720901) (lf 86321394720901)) (lf 57727649128457) (lf 1794255) (lf 1666398938913718322)) (node (node (lf 46732801122309) (lf 116559507521576) (lf 46732801122309) (lf 46732801122309)) (lf 12819226791) (lf 14430134419) (lf 3162371)) (node (node (lf 828750302635262088) (lf 14362173526) (lf 828750302635262088) (lf 828750302635262088)) (lf 855785096552530086) (lf 12913288357932669026382) (lf 3473717))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (lf 55528894275589) (lf 11953868503918561476612) (lf 68726792429613)) (node (node (lf 11745222791) (lf 139648178307096) (lf 11745222791) (lf 11745222791)) (lf 792726454291169416) (lf 5436465223) (lf 8389615675)) (node (node (lf 99516339626117) (lf 125356405981236) (lf 99516339626117) (lf 99516339626117)) (lf 11879702673) (lf 1540282755446259734) (lf 3211529)) (node (node (lf 103914386137229) (lf 138553766936676) (lf 103914386137229) (lf 103914386137229)) (lf 1116994424628740264) (lf 17114587343) (lf 3473729))) (node (node (node (lf 13355901063) (lf 3375485) (lf 13355901063) (lf 13355901063)) (lf 30239724216359) (lf 56630687883271) (lf 13503516619794991923246)) (node (node (lf 7674638247921714299016) (lf 138548935098396) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1925307) (lf 8781650092566125265038) (lf 140754468946156)) (node (node (lf 10256777044238822162438) (lf 138550679928886) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 12550856883) (lf 14967070875) (lf 3473689)) (node (lf 12819062927) (lf 103916399665309) (lf 1876069) (lf 3260747))) (node (node (node (lf 92919001325703) (lf 92368640737296) (lf 92919001325703) (lf 92919001325703)) (lf 127004935774343) (lf 14027366537) (lf 16040730801)) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15906349229) (lf 14027432081) (lf 1153061709118554334)) (node (node (lf 118209782145159) (lf 16912449603) (lf 118209782145159) (lf 118209782145159)) (lf 846777897163571348) (lf 8389304397) (lf 3506473)) (node (lf 2214797329) (lf 8523341879) (lf 1892455) (lf 3178845)))) (node (node (node (node (lf 4630585349) (lf 3408231) (lf 4630585349) (lf 4630585349)) (lf 1351843) (lf 1597507) (lf 197919140249640)) (node (node (lf 112711552966797) (lf 100065759117336) (lf 112711552966797) (lf 112711552966797)) (lf 10920940892388331929608) (lf 5436448837) (lf 1859795)) (node (node (lf 86321931657363) (lf 126455112319016) (lf 86321931657363) (lf 86321931657363)) (lf 16040583343) (lf 5704818709) (lf 3252619)) (node (node (lf 12550643867) (lf 139652339056726) (lf 12550643867) (lf 12550643867)) (lf 855784546461073558) (lf 123710025162959) (lf 3408183))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (lf 125905692598437) (lf 13758931077) (lf 15906676941)) (node (node (lf 1187857) (lf 98966515908636) (lf 1187857) (lf 1187857)) (lf 385069) (lf 7449731143) (lf 114248139091603012690067514)) (node (node (lf 6641530511650192507012) (lf 138550545711156) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879653521) (lf 122060220809414) (lf 3326223)) (node (node (lf 846764701413228684) (lf 16644882534) (lf 846764701413228684) (lf 846764701413228684)) (lf 1531963) (lf 6510338081) (lf 3178821))) (node (node (node (lf 13745036271623) (lf 3506557) (lf 13745036271623) (lf 13745036271623)) (lf 56627600613383) (lf 15503843527) (lf 16040911023)) (node (node (lf 1204243) (lf 12080021539) (lf 1204243) (lf 1204243)) (lf 7315267629) (lf 1513254010252525584) (lf 140754468831420)) (node (node (lf 10268893319) (lf 14362001475) (lf 10268893319) (lf 10268893319)) (lf 1482805) (lf 6510305365) (lf 3244315)) (node (lf 14966841487) (lf 139100905971885) (lf 59930430971973) (lf 3211601))) (node (node (node (lf 92918464454789) (lf 13087408144) (lf 92918464454789) (lf 92918464454789)) (lf 127005875298439) (lf 13289160840) (lf 140753462198480)) (node (node (lf 46730922074131) (lf 1335403) (lf 46730922074131) (lf 46730922074131)) (lf 3288719399) (lf 15101206673) (lf 1148555359906676926)) (node (node (lf 13745439023113) (lf 117661971955796) (lf 13745439023113) (lf 13745439023113)) (lf 1499191) (lf 12839366270349736509468) (lf 3244331)) (node (lf 10805813401) (lf 11732696719070832541742) (lf 61029808136231) (lf 3277151))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14c235fc6290d7d 0x5a4ebc4530b16 0x201a4ecc07100fa 0xdf24edc755109a) (w 0x91e09b824707ba 0xdf24eec3510731 0x1b9a4efc1370482 0x140c29949e18d66)) (q (w 0xbbc17881b893c7 0x279e34686e693cb 0x169c0f4805709ad 0x20524f4c311062a) (w 0x1fac29b481590b6 0x6144f5c7510e66 0x27be088836493db 0x16c429f49f1868a))) (q (q (w 0x27d643287ea93e7 0x1d444fbc8650f39 0xd140c0838713f3 0x216c42c49fb8222) (w 0x18c034800293fb 0xc8619080bc93ff 0x602500c6a10c1d 0x2c406b4a03829a)) (q (w 0x1d42053c49b014e 0x281629980b193ea 0x281e373868f070d 0x1cac39788690f4a) (w 0x126a504c7ef0fe6 0x14ca505c5a70b3a 0x49c00b4a0d8d2a 0x283e2918525006a)))) (q (q (q (w 0xe1a508c69b0a49 0x1b0436b4a13868a 0x285e0b18540942b 0x215c50cc86510c5) (w 0x67409281b89437 0x5640af8016943b 0x167c22e8544943f 0x288e22185269443)) (q (w 0x4241b24a25827a 0x2852514c695144f 0x18f44c14a2b8e02 0xebc3564a2d931a) (w 0x28c61038194945f 0x1492519c5cf0c01 0x216c3d94a35826a 0x28e642887d2946f))) (q (q (w 0x200a51dc6c10db5 0x17044318a3d90ca 0x1ccc4228696947f 0xeb41d88924908b) (w 0x290e20682d89483 0x1e52522c7010d4d 0x119402d4795909a 0x208c42187f0948f)) (q (w 0x292e4fb87909493 0xe62526c40b0739 0x216c3f14a4f8816 0x110431e85ee94a3) (w 0x28f651e87ea94a7 0x1e4a404c80b1011 0x118c2a14a55946e 0x29662d1854094af))))) (q (q (q (q (w 0x148a52dc68d0dc5 0xecc49e4a5d8876 0x1b6252fca41121e 0x11942a24a618d82) (w 0x1b9a532c5b514c7 0x21943d84a6787ee 0x29ae3828a3a94d3 0x1d72536c4f90901)) (q (w 0x1d2c0a9475d90a2 0x29be4fb87b082a7 0xdaa538c1ff03c1 0x231a539c7b50f2a) (w 0x55253ac8bf026a 0x10ec295474b8e96 0x29e60ff81e294ef 0x173253dc79d0709))) (q (q (w 0xd141b34a7d89f2 0x24f409a898a94ff 0x2a0e31e86de9503 0x12343c188010fb1) (w 0xd541bb4a85858a 0x5a544c129150f 0x119400b4a8b8252 0xb143938784951b)) (q (w 0x2a3e4f385308f0b 0x17aa548c2730739 0xf8436d4a938d26 0x2a5e36282d8952b) (w 0x63a50bc5b5142d 0x4bc4984a9983fe 0x120253aca75025a 0x1d3a54dc47f0952)))) (q (q (q (w 0xb9c16c474f8e4e 0x2a7e42d8792953b 0x25d64828975002d 0x2a861d383b312a9) (w 0x1e62551c6430dbd 0x2a9e3f38aa59016 0xd14554c52106ce 0x206442187e49557)) (q (w 0x2ab62f585210fcb 0x5a557c4650a85 0xf841bb4ab186b2 0x2ad6136839c9567) (w 0x218a201c40305b1 0x295420e4ab794d2 0x1f9e40587e69573 0x22d255dc7010d51))) (q (q (w 0x10ac5464abd8ada 0x2afe3518542951b 0x2b0610f82210571 0x63a561c59914c5) (w 0x168c2a24ac5841a 0x2b26432881c958f 0x18f433f4acb9026 0x2b3e351839a959b)) (q (w 0xb12568c6950a41 0x16a42e547838f06 0x9dc15d4ad3840e 0x2b5e266866e95ab) (w 0x9d42338ab10735 0x14640d1855c9563 0x191419d86888347 0x2b6e4f3853295b3)))))) (q (q (q (q (q (w 0x58c4798961143d 0x25744778a1e95bb 0x88c1cd88e4943f 0xd445594adf8442) (w 0x2b8653784169567 0x21723cac79510b9 0x4f45454ae3909a 0x144453b849a9517)) (q (w 0x2a2e5458ae58a4a 0x5c21d81390a55 0x283c28885130936 0x2b962158ae495cf) (w 0x2ba60998123002d 0x63a572c42b15ca 0x2ba42924aeb8116 0x155437786cc95d3))) (q (q (w 0x260a576c2d305a2 0x286c3694aef8be2 0x27660ce89d89437 0x24c2578c50f15d1) (w 0x227a579c8a50762 0x24aa57ac89d074a 0x2bd657a83ab0762 0x2bde45283ab128d)) (q (w 0x105a57cc3f70709 0x47c00b4afb8f62 0x2b841c24afd8256 0x28dc42c4aff87ee) (w 0x1e4c42d877090b3 0x4ac0cb4a378536 0x2c0e383898e9603 0x2c163b9884d0f69)))) (q (q (q (w 0x132c583c5570b71 0x2b92584c1e903c2 0x2b9602c822108be 0x1a92585c4410be5) (w 0x13bc2414b0d8d96 0x2bfa588c43b161f 0x15d445a4b1383ea 0x2a2a58ac6a70e1a)) (q (w 0x14442924a8b8442 0x2c662218522962f 0x117c5738b151129 0x22c402c82210856) (w 0x123451c8838962b 0x2c761fc8b1b8cae 0x1cbc43487f3151d 0xe143d087a50e56))) (q (q (w 0x1fba547c3f70b1a 0x14c443487ef909a 0x1a3c34a8a67163f 0x1bda547c58d151e) (w 0x21343d04b218d82 0x1b9c1c287a190d2 0x2c96425871c9647 0xb62593c0030efe)) (q (w 0x21343b94b2987be 0x2ca61ec8b288ee7 0x12340018b250fa9 0x2cae1a28362964b) (w 0x17a2596c84b0fa9 0xd441bc4b2f8d16 0x2cce2c685309663 0x157253dc73314f5))))) (q (q (q (q (w 0x19242f74b358342 0x2ce61fb841a966f 0xe1259dc6490be1 0xd141c24b3d8d26) (w 0xf6c1f182d8967f 0x2d0611785ea87b7 0x7a40f183cd081d 0x1c963938724879b)) (q (w 0xb62393c35501ed 0xde41bb840105de 0x5a5a1c35113ba 0xd5c3524b45824a) (w 0x2d2640587f2968f 0x2042414b4b8f4a 0x1ccc3f58530969b 0x2a1e0928a86969f))) (q (q (w 0x1a925a8c22f0535 0xd5c16c4b538ab2 0x22943868abc96ab 0xfdc59f4b15962a) (w 0x2d661fb8b2296af 0x1a9a5adc6c30d49 0x1e941c54b15962a 0x2d7e281853096bb)) (q (w 0x105a5b0c30f0d0d 0x2d961b28b6394aa 0x126a5b3c4631265 0x1a1c34084c50c8e) (w 0xbb433f4b698856 0x19fc3268b6b8d0e 0xc3c154828096db 0x2dc636482d896df)))) (q (q (q (w 0x10745b9c8590da5 0xd140fd8afe96eb 0x2de65a5838896ef 0x16340a683450a6e) (w 0x21f410088c296f7 0x89c1178aee9187 0x1ecc394879306c6 0x2bbe5ba841d0c66)) (q (w 0x15023adc7310eb5 0x42c45f4b7d8b5a 0x1c7c38e800296ff 0x1a1c255864c9703) (w 0x67c0f24b838d02 0x2e1e0358184970b 0x21025c4c5151619 0x18cc3414b8b8f0a))) (q (q (w 0x1a0a5c7c4d9171b 0x2d541cc4b9189b2 0xdd25c9c22104f6 0x1cc43bc4b9586a2) (w 0x1e9e39887a68ef3 0x29fa5cbc27105b1 0x67c16c4a7f8222 0x1cc6398879a9733)) (q (w 0x2e523cdcb270589 0xe945984b278492 0x2e763bf82c49737 0x12325cfc68b0bcd) (w 0xf5c16c47d58faa 0x1c1c4e74ba187ba 0x1c1c38689d49747 0x1b1c2d78b34974b))))))) (q (q (q (q (q (q (w 0x2ea602e8186974f 0x2eae3c9885b0ea5 0x1e4c3f18ad106cd 0x2ebe40a8770975b) (w 0xd9a5d8c2ef06ed 0x4445bf4bb38222 0x3ce079835c96ff 0x106a5dac3a51729)) (q (w 0x67c1ea4bb78f6a 0x2eee1d289dc9773 0x14825dec64b0be1 0x1a3c3734bbf8862) (w 0x6125e1caf91783 0x1d4a5e2c38b13f2 0x2f262908bc794a2 0x1c5e38c87170005))) (q (q (w 0x1ccc3a881fb0309 0x1c660a685350fd6 0x2e925e5c7b30839 0x2f364ab86a907ee) (w 0x235c10084fd01b5 0xc3c0c088910216 0xa040fd806b0632 0xe2c5e683af124e)) (q (w 0x1ccc39787510f4a 0x53429a87eb0fe6 0x954110845112ae 0x1cbe02e850300b2) (w 0x2ed41bb80331689 0x2d161a883a51742 0x2d145e6c56f11ad 0x164110842b04f6)))) (q (q (q (w 0x1cbc38c4bcf9396 0x2c542288bcf12ae 0x1c66231899d0a06 0x14d4397c9f50f21) (w 0x2f3e281814d14fe 0x1d5c3bac8430ee9 0x2f4e0c3829917a3 0x16144ea8ba50df9)) (q (w 0x182c22885311666 0x2f5e27e848297ab 0x10c402e806b1122 0x1ca43a88bad030e) (w 0x2f543f587ed0e66 0x9d41c8892703f6 0x140c2288bcf12ae 0x2c429a4bad8222))) (q (q (w 0x2f3e281814d1406 0x1ecc0c382930839 0x14843f187290ea6 0x8bc4db85f30862) (w 0x2f3c4ab8275124e 0x140c304845103f6 0x24fc5d682270222 0x2c54231899d0e32)) (q (w 0x2de429a42938d5a 0x1f8e0a683450e33 0x1bfa5d6c1430a6d 0x1c1c4a04bd58816) (w 0x18c45b84bd9951e 0x2f6e1f7841696e3 0x2d12149c56d0525 0x6125a2c22104f6))))) (q (q (q (q (w 0x21343aa4bdd8292 0x6045f0c7b517bf 0x2f96113829897c7 0x1be2149c70d0525) (w 0x8845b74be78d82 0x2fa62818b3296df 0x2e2a149c2930d4d 0x1b9c185865707e6)) (q (w 0x2eac1b34b8b8dc6 0x29a43f54beb830e 0x2fb6231897e94d3 0x1c343534bef951e) (w 0x2fce07c852497e3 0x2a2a5fac7510302 0x2a2e02c842b08be 0xa045fbc3a50d59))) (q (q (w 0x14d434a838897f3 0x2ff622685f297f7 0x2fea5ffc6950a69 0x2a2a5fdc79d0fd6) (w 0x2f840c24a8b85a6 0x2a2c5fc4c01883a 0x2a2e02c8221145e 0x2a2c5fcc5751319)) (q (w 0x263a601cbf10526 0x954228870717de 0x231c5a289470d4e 0x10ac02c89891806) (w 0x2c0a545ca8b0526 0x4340c34b0396f6 0xc4ff8755168b 0x1c7c403871d0e56)))) (q (q (q (w 0xb1425d877f0b82 0xfe4577832b1716 0x17dc4f086e307e6 0x7ec4c3895b11da) (w 0x1c76383898f0d66 0x17043698325171d 0x1ec44018857083a 0x142c0a5871c8e3f)) (q (w 0x218c29885370d2a 0x163438f87330fd6 0x1c1c4c781fb0d66 0x2c0c4a38275122e) (w 0x1824305825508a2 0x1a9c5458931162a 0x2fb45f88293131a 0x15d446042938526))) (q (q (w 0x143c4ab8a0f0e3b 0x1cac1a28afe8e57 0x954110842b03f6 0xa4c5f88b1500b2) (w 0x26745bd89568e57 0xfbc0a18b088eab 0x6f23bfc3850712 0x2ddc58a4807833a)) (q (w 0x10ac57349ff84aa 0x1a92507c0590442 0x7ac0cf86cd01e6 0x283c24b84cf0996) (w 0x50c1f785751182 0x2ccc29b89e10a02 0x1c7c39987eb10c6 0x254c4a4858d03f6)))))) (q (q (q (q (q (w 0x1cac3aa86b313fe 0x95411084510dc2 0x2fc458a86090c16 0x105a395c2931516) (w 0x1c1c4ac47558f66 0x2e8c50749ff8e56 0x2bbe1928b8c95cf 0x1cac149845f15cd)) (q (w 0x2fec3998bf48e57 0x11443f1814d0a02 0x2b9c23188c895cf 0x7ec4ff829304aa) (w 0x1cae2ba872b162a 0x2a963ac8aa506c9 0x117c5074ae78302 0x1ccc3c88a2911ae))) (q (q (w 0x26743f1814d17f6 0x114439589cb08c6 0xa4c5f88b1504aa 0x28f42e0472b93fe) (w 0xcf406c47e38a6e 0x28f6226852a93ff 0x1fac3c98a291665 0x1d443a987330e52)) (q (w 0x1a4414b85ea9453 0x1ecc40c8b33083a 0x1ccc394872d0fd6 0xdac3c887930f2e) (w 0x10c422089b7045e 0x1ac44884fd0906 0x2e94514818700ba 0x283c46b810903f6)))) (q (q (q (w 0xa4c228899d08be 0x9d449389cb162a 0x1cb62318bf10e56 0x132c37785550b71) (w 0x28a634d8a5c8ddf 0x12ec39488050b81 0xdac5c586e30f26 0x2334399822f10c6)) (q (w 0xb6c07c84410e3e 0xb6429285230b1a 0x126c36386cb11b2 0x22e446888bd1452) (w 0x8842158a0f1192 0x1ac434d863103f6 0xa4c30585f708be 0x2c54395827b04ea))) (q (q (w 0x7a238fc4630e5a 0xd6435247298286 0x67407b47338a26 0x1bfa431c1270f27) (w 0x15d445f4a29880a 0x24fc507c93b141e 0x1a9c5458bf10e56 0x283a395c29308be)) (q (w 0x283e149845f1516 0x126c2958029161d 0x1a9400b85110886 0x8842ba871f0e66) (w 0x1cac1c786090856 0x1ab402c845f0d4e 0x234a38fca0f0526 0x110c2ba852b0272))))) (q (q (q (q (w 0x1c7c3188733002e 0x164304842b0442 0x24fa149c2930e56 0x2a2c35382930e5a) (w 0x2a3c5b3429397e2 0xec449f87011282 0x5ec228825515ea 0x1c7e35386ad0526)) (q (w 0x235a395c51b0d49 0x1ab2396c56f03fe 0x283e14988d38756 0x1dba545c34516b1) (w 0xd143bf4b0390ca 0x14d42c287288eff 0x1e9440587f316be 0x140c2dd84510efe))) (q (q (w 0x6840de4729933e 0x7844ec818e8eff 0x7f44ecc89102c6 0x106c19789d8962b) (w 0x10ac1108afd162a 0x2a3c4ce83f700b2 0x1e7443287b108a2 0x2c4a4ecc25516ae)) (q (w 0xcbc4484afd868a 0x27640f6820b0836 0xc6418b8afd11ae 0x1ec41d98281124e) (w 0x2d5c3ce88650d5a 0x164110825507ee 0x3d4352479d92ae 0xecc35649d98356)))) (q (q (q (w 0xa4c3ce8ba495fb 0x1a9c5078bf10e3e 0x1e761d986ae8e3f 0xd8a589c1ff0321) (w 0x15b438f4b1596c6 0x276636689d896b3 0x156e4ec855b16a5 0x7a44ecc0f303fe)) (q (w 0xb4c18c831703d6 0x1ab41d9828105a2 0x2d4e1af80590442 0x9545788a8b128d) (w 0x2a3c4bf4a8b8442 0x16e42a98ae9128e 0x114411082551516 0x132c2dd80590856))) (q (q (w 0x2ba657e82809517 0x18245078a8b16a5 0x1c7c35986cf0526 0x143c2a04a0f96b2) (w 0x2d4e4c489991517 0x7aa578c42b15e1 0xc5c5788b0913b2 0xecc14082d10632)) (q (w 0x16411086ad0756 0x1b3c14985bb0c12 0x7b457f49d98e3e 0xd1418c831703d2) (w 0xeac1d98af70502 0x16345a989d90d5a 0x9545ac8a0f0b0a 0xa4c0bd80590442)))))))) (q (q (q (q (q (q (q (w 0x2b9414949d986be 0x684366872a941f 0x5640f3835d0ab6 0xb4418c831702c6) (w 0xeac1d981890502 0x6261af86cf0442 0xf461e983d10d49 0x10ac50781890d59)) (q (w 0x1c7c149860900b2 0xb44140418993b2 0x1a94356835d0766 0x16e42a9816102b2) (w 0x88429e84cb0dde 0x58457443d380b2 0x27641e9818905a6 0x16ec30480590442))) (q (q (w 0x263a0c4c35f0526 0x15d446c43d395ca 0x2bb4352453d83fe 0x7840f480f30a76) (w 0xf4a079c2d102c6 0x88412a80f30e52 0x25644e7835f0c12 0xa0429e83170632)) (q (w 0x16411083ab0766 0x62438f86cf0526 0x28e43fe40f38d5a 0xf241f34189891a) (w 0x14ee3648a2887a7 0x65a29ec3190179 0x18261d9855b811e 0x1072377c1430a69)))) (q (q (q (w 0x2d2c29a471f865e 0x3ca1c6c38d0e53 0xec435640f38e0e 0xec45ec89328e57) (w 0x5ec228825515ea 0x1ab423180f30526 0xa4e17783ea81e7 0xfa61f482cb07d9)) (q (w 0x16341f6c6b314cd 0x3ce07986a693b3 0xe2a507ca4b06c9 0x1aa2514c41b14de) (w 0x1c4c4d64a39874a 0x14aa572c6a701e6 0x2f8c20e4ae98862 0x1a9c3838ae495db))) (q (q (w 0x2bc60f7841c95cb 0x10040b581a503d5 0x1a1c25586809697 0x180434586ea96a7) (w 0x1a7417383748dd7 0x36a5acc2ed0db2 0x21344344b638166 0x2dde38986a896cf)) (q (w 0x205a5bdc5d30c21 0x14fa571c6d315c6 0x150a5c6c5150b32 0x2f660b78b8f8a2e) (w 0x1faa5f1c16f12e9 0x16a437d47eb9606 0xd4c127837497db 0xcc4ba4bef8596))))) (q (q (q (q (w 0xd441bb8b9501ce 0x19443298a8497eb 0x300e348860497f7 0xde2602c5d30c1d) (w 0x301e09881970056 0x181229cc6950a71 0x1fcc349880b104a 0x17321c6c535071a)) (q (w 0x213440b47f389da 0x1f963f285e6902f 0x282a412cb671041 0x208a505c92f1276) (w 0x139c2e548239086 0x30262d185ca96cf 0x207256fc16915bd 0x214580481d9606))) (q (q (w 0x206642188189607 0x302e0ca80290321 0xde41bb83c50525 0x3036096837c8527) (w 0xe5a607c1430731 0x300c29a4c1184f6 0xa4015837c9807 0x305631e86d89827)) (q (w 0x184254ec3111539 0x1a6437c4c17809e 0x306e35083789833 0xa60ec4f90d0d) (w 0x16642a247258e4a 0x308605981e8983f 0x100a611c0ad01b5 0x92c1bc44038812)))) (q (q (q (w 0x309e18d8396984b 0xd444ee83170735 0x30ae55b86e89853 0x30b63628c2905b1) (w 0x1202617c5cf0c05 0x2ec41bc4c3188ce 0x1eee3de87ba9763 0x70a619c4ff01b9)) (q (w 0x30a45a14c35805e 0x30de05a84d69687 0xde42938441049d 0x13402880d29873) (w 0x3400281409877 0x30fe02a8396987b 0x2b7a410c84d1041 0x10f42f7484d86fe))) (q (q (w 0x174c3064adf8c7e 0x310e01685269883 0x1b92622ca1b13c1 0x119c5364c478d66) (w 0x1bec3318b709893 0x2cb43e04c4b8dfa 0x293a596c439091a 0x312a626c35102c2)) (q (w 0x290e32d853b1486 0x2dc416c84050df5 0xbc178824e989f 0xc8626a832098a3) (w 0x314229ec0510a79 0x8841414c51843e 0xd76111835c8507 0x19ba366c6310d99)))))) (q (q (q (q (q (w 0x10ac238466f8c5a 0x175621785d488e3 0x113a28dc42d0a35 0x884140444f8852) (w 0xa1e11082868503 0x1932142c2210509 0x87c127464d8c56 0x93610f824c849f)) (q (w 0x94a128c21f04a1 0x18b456b4253843e 0x31361d18c4c95af 0x18ea54ec21f1539) (w 0x188c31c463b8c46 0x99e10c82668c73 0x9a2135c21904d5 0x86c1a742698432))) (q (q (w 0x10e62108438869f 0x116a22cc42308b1 0x189432c445b8846 0x10de21084368cb3) (w 0x174232bc6250cad 0x85c11c45d18c4e 0x29960b98a648473 0x1ab256ac07b15a9)) (q (w 0xf7c5ac4c538752 0x2da61668b6896b3 0x2ac25f7c2d517dd 0x18945fd4ab18856) (w 0xc4e18989e897f7 0xa053c011014d 0x1c6c00147238e46 0xe39080028e37)))) (q (q (q (w 0xb12072c74301c9 0x1df416247218ef6 0xb163c082c48e87 0xc32172c78705c9) (w 0x1e3c1a7430d8f12 0x1dee3d483c2869f 0x12321e1c7ab0785 0x1f4c246477d8fa2)) (q (w 0x1e1e3eb848c8f03 0x12323c4c7d90919 0x203c2e8448d8fb6 0x174640885d08f1f) (w 0x1a5a3d4c8470d2d 0x214c35f46979092 0x1afe42a86be8f57 0x1dea186c8650619))) (q (q (w 0x216c1e1477b90ca 0x1ea642d87a88787 0xb923a0c8430e81 0x202c3ac42e59086) (w 0x3963de80e48eb3 0x1c823dec84f0f8d 0x213c3be4721909e 0x1c6e428871a8efb)) (q (w 0x1e023a1c8510e85 0x21443c7478190a2 0x1ce642587388f1f 0x1f2a3e0c84b0f81) (w 0x212c41647c79096 0xe41e80028f97 0x1e1a162c83d0589 0x20043e14787907a))))) (q (q (q (q (w 0x1f3640087cc8f87 0x1e22391c8010e45 0x1ebc39f47899002 0x1d9e3d787668e7f) (w 0x1db23b1c7af0ec5 0x1ebc39d476d8f5e 0x1d263d787488e77 0x5a24ac495002d)) (q (w 0x10a400b442d885a 0x1ebe47380168853 0x5a3e8c971002d 0x10ac00b441f883e) (w 0x10be21780168857 0x5a248c491002d 0x245400b44998932 0x1f5e4b480168fa7))) (q (q (w 0x5a3ecc95d002d 0x25f400b47db92f2 0x202e4b080169003 0x5a407c945002d) (w 0x228c00b481192da 0x20f64b28016905b 0x5a421c92f002d 0x231400b484790fe)) (q (w 0x5600a849a802f 0x126a424c8eb0935 0x4424d400b8016 0x126e48088488023) (w 0x1eba2eac2250ba9 0x23fc3e84215842a 0x107e474841e8f5f 0x1742217c225085d)))) (q (q (q (w 0x8743c745d1843a 0x1f4646e87d28f1f 0x1f623e9c8fb0fad 0x24243ed47d791de) (w 0x1f6e48688008fb3 0x203a400c8f31015 0x23f4408480b91ca 0x204644c882c901f)) (q (w 0x210a416c8f71079 0x21d4423483d91c2 0x5e45d80169087 0x29a423cb930739) (w 0x2a4c1b140a7800a 0x1e46244849845e 0x144c221842c9097 0x1e6a427c5250a56))) (q (q (w 0x8b4428c349068e 0x120a429c36b06ca 0x205442448558882 0x544ba4849953e) (w 0x216e4e3800b0022 0x219627c84450905 0x21d60b2815b12e9 0xe1a43fc2750c21)) (q (w 0x231643688a38f4e 0x1a24362833b07c9 0x239e31e86df0dae 0x23ae2cd85a50021) (w 0x2b5415c82e704a5 0xfac1bb48ef84ee 0x23fe34e86c91762 0x2a1248ac4030731))))))) (q (q (q (q (q (q (w 0x17ac31182df094a 0x9041bc492f8bd2 0x139c2e1494586a2 0x28d4289842892bb) (w 0x28244f149618a56 0x196c13a860e92cb 0x25b655c836292d3 0xdd24b8c6bb14cd)) (q (w 0x2fbc1a989798066 0x27a63df843692fb 0x2a4e28385051649 0xd9256ac7b50839) (w 0x2b4654f8a5115a2 0x1b7c36d82ed152d 0x96412f879a9727 0x2fbe36086fa84b3))) (q (q (w 0x25f61a9897d06ed 0x662624c1451701 0x41c0c340e381c6 0x315e12e8c2e98ab) (w 0x3166001874d02ad 0xa6a62dc3531771 0xf5262ec219042e 0xb640ce83550d86)) (q (w 0x2d4059897510b6 0x25c04d8099015a 0x271c48280dd01b6 0x16b428a8b3498bf) (w 0x13c442d4c618d86 0x317e02e8c5f09ca 0xd5428b816d01ed 0x1c92631c125033a)))) (q (q (q (w 0x61408780ff0292 0x3fc0c04c65830e 0x18c3924c67828a 0x31966338c6500d2) (w 0x514633c34d070d 0x31ae2d5885a98d3 0x10ba636c6c50db5 0xc3a34c6f82da)) (q (w 0x31c6173824e8e8f 0x1072639c13b0a49 0x9743024c758f76 0x4a409e841e98ef) (w 0x27ce22e89f298f3 0x31ee2d985ad10b5 0x29740ba8c7d8a82 0x3ec3914c7f8a1e))) (q (q (w 0x2c00887da9903 0x20406e4c83939e 0x1d46114c85812e 0x2b404c80d29847) (w 0x31260a48c48990f 0x298a644c1770fb5 0x32364ba8c8b82e6 0x148c29284430252)) (q (w 0x28645034c8f8a1e 0x203440187a7140f 0x18a436989c89923 0x5cc5574c938c46) (w 0x32562d98544955f 0x325e6428c2312e9 0x4ec64cc50f0a49 0x5b40b989749937))))) (q (q (q (q (w 0x2f8e0bb8be2993b 0x15d44c58c9b11a9 0xc0c3724c9f8ada 0xd441dd4ca18602) (w 0x18ea651c37d06f6 0x3296311877d1066 0x1df43ee4ca785be 0x118c29f4ca989be)) (q (w 0x32b616f863a9957 0x8c21b87250f89 0x1c0c5904caf8842 0x32ce2058bee9963) (w 0xe2a65ac6270bd1 0x1a0a65bc30105fe 0x1d1c08e4cb98cb6 0x1d1e0228604823b))) (q (q (w 0x32ee18182ff185d 0x32f6034810f030d 0x12f465fc4c10c01 0x1d1e02187469983) (w 0x184224fc49f086d 0x121c26f4cc388c6 0x3ec2c144878916 0x1e1c5c087f901fe)) (q (w 0x1a7436d4cc58faa 0x129c6534cc786f6 0x18a431286e2994f 0xfcc35d86e69993) (w 0x333625385e69997 0x1832667c4fd0d05 0x334e32d8cd188c6 0x163c2e084bb0dc5)))) (q (q (q (w 0x32d63118cb499ab 0x105a66bc6370da5 0x17744224cd987e6 0x2e7c3694cdb8da2) (w 0x476070811c973f 0x335a66ec0370851 0x2f7266fc637165e 0x8414e4bdd80c6)) (q (w 0x5400887d299c3 0x1a41504ce38016 0x143c52b4ce58462 0x1b0438186da99cf) (w 0x33ae3ac818099d3 0x33b60c38bd10541 0x113a677c65b0c25 0x3352678c47d095e))) (q (q (w 0x87c66e4cf38d16 0x33d60ba839e99bb 0x298267bc6bb0dc9 0xb6267cc3df0c8a) (w 0x11a426b4cfb92fa 0x16cc05a84eb0cba 0x33fe00a842a99fb 0x34063c488350c71)) (q (w 0x1f4a681c8410cad 0x13642404d058016 0x34263628bb89a0f 0x183a685c4fd110d) (w 0x198c5944d0d8cb6 0xc9c19587829a1f 0x197c13d860e9a23 0x34563818cf89a27)))))) (q (q (q (q (q (w 0x5400580111001 0x8044474d179332 0x346e3dd8cd89a33 0x34763d88a190dcd) (w 0x325a64fcc9f1335 0x34866318d1f8402 0xcbc447832509fa 0xffe3d683fe9a47)) (q (w 0x325c0f2833d1731 0x1eb64e389050402 0xa7a5cccd2311a9 0x662692c41b160a) (w 0x1dec5ef8185028a 0xd2c20b87b10f6a 0x1bfa693c6b707e2 0x2f8c2a04d298d32))) (q (q (w 0x4a45d88c3897c7 0xeec6468a2506aa 0x2894482858517c6 0x5dc2a14be38a1e) (w 0x4a42924c3988ca 0x289461c8975191b 0x10ec23d4d2b8a1e 0x16ac025885b09de)) (q (w 0x143c4f9853f0a86 0x1eec20b4d2d88ca 0x2f9c6878a3a9a5f 0x24143818cf90806) (w 0x343e4e88a3b938e 0x2a1268ecd1d082d 0x2ca467d4ccb9996 0x34c632186d699f7)))) (q (q (q (w 0x2c842d585b110b6 0x1c0c67c8cfb0cc6 0x27444e389050d82 0x2f7c3da841699f3) (w 0x343c1dd8cf899f7 0x1eb420082d899f3 0x80464b833d066e 0x1eb64e3890509fa)) (q (w 0x33141bd804317c9 0x6140c38cbd01f2 0x2b545f2cbdf0ee6 0x1eb4447806b065e) (w 0x15bc46a83e118c6 0x25cc4e289030ad6 0x16242c7858506a2 0x274463f898b02ea))) (q (q (w 0x5d463187ac95ab 0x31fe5f081868f5b 0x2b564aa8ad51335 0x235464bc3251a41) (w 0x2a5e54b86dc998b 0x331420e4d0f866e 0x223c27e880d0f76 0x325c4474cc580d6)) (q (w 0x30ac20d4c9780d6 0x190c19e8d0e9857 0x31841008c7b18be 0x271c48283ef0f5a) (w 0x1eb61f0806b111e 0x170425d8c971855 0x1ac44784fd198a 0x262c2b788d50f5a))))) (q (q (q (q (w 0x332a62fc9d11a56 0x286420d83270656 0x170440688030f76 0x23543d68c5f1952) (w 0x240c2af856b0ade 0x262c4e88973138a 0x274c56a806b1a56 0x327c0bd828919f2)) (q (w 0x32f23d6c99b12aa 0x1b1436e4c5f8eb6 0x2e4c33d8a96992f 0x223c690833d066e) (w 0x20342e084d909b6 0x23541f08b9918ea 0x27444e389050ade 0x332a54bcd2b1316))) (q (q (w 0xc9c1958ca9147e 0x1edc20e4b93865e 0x95411582990eea 0xfcc1fc839f0f0a) (w 0x106c0ba848d07de 0xf845c98be50f6a 0x157c2b5856f11aa 0x27444b989c51206)) (q (w 0x262c3d68a9706a2 0x26d44aa8ad51a56 0x266c64f8cf913a6 0x106a3d6c17b0512) (w 0x31945ef87b51a46 0x15ac2b7848d11aa 0x262c4b989c51206 0x5ec2c7858917c6)))) (q (q (q (w 0x323a54bc3f70512 0x2b562878a5d18f6 0x2b544c5856f1731 0x170425d848c9727) (w 0x1ee45ef880918ca 0x2e4c20d8c2b0f6a 0x25cc4e289030ad6 0xfdc56a898b0abe)) (q (w 0x33e44e987ad152e 0x5ec144899b193e 0x327463d85448f5b 0x281e4fb8a06952f) (w 0xa7a56ac41b0f62 0x2ebc14e4b93903a 0x2e662e7825d0bd6 0x18125f1c6c310b5))) (q (q (w 0x173c30b8c57097e 0x143c6554be584ba 0x323e32786e298eb 0x1844306831b05b1) (w 0x1b6c32286990d8a 0x118c2404c9f8dbe 0x138c277885a9957 0x33e6551885a998b)) (q (w 0x1b623d6c1fb0f59 0x27e46344d0f8d8a 0x1f542468b8118ca 0x319667d818493f3) (w 0x1b62690cc7f0835 0x348e16c8b290c8a 0x183a695c01119b9 0x1c1c32d86f70d32))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc34c860c9a67 0x34cc32d80f31a6b 0x1e9c4134d338e0e 0x34e62068c4a9a6f) (w 0x1e2269dcb73082d 0x1f5269ec58f0b12 0x27e269fc58f0b12 0x117c30949f9893a)) (q (w 0x29442904d418cba 0x29ee53d876e9a87 0x320a5d7cbaf0bd5 0x3412641c9cf002a) (w 0x263a682c9b30022 0x28645e14d458b6a 0x1c1c3534bc393ee 0x352643686e89a8f))) (q (q (w 0x352e38683e11545 0x173c12e8b930c09 0x5d45274b938c2e 0x2f440c24d4d86a2) (w 0x87c1ba429f853e 0x1a741bc4bd18446 0x61c4ed85c09a9f 0x151c34f861093b7)) (q (w 0x4ec09e80169aa3 0x11742328cfe9aa7 0xdec62881b899ff 0x355e19b80d89aab) (w 0x35663d889f7070d 0x28926adc1290855 0x10fc2414d5d8a1e 0x10726b0c4f11abf)))) (q (q (q (w 0x1c1c3d6485990b2 0x11742d9853e9ac7 0x155c21d8cfe9acb 0x3dc2938a8b0a86) (w 0x143c1aa812902da 0x2abc4054d679aba 0x254c2878d5d1ace 0xd4c1bd4d6791ca)) (q (w 0xcdc66e82d91742 0x4dc6428483067a 0x23944a9880b0102 0x1d42404d6989fa) (w 0x35a46b6c4651ad7 0x113c23f4d6989fa 0x318c6b44d6f9536 0x15bc4604d698402))) (q (q (w 0x21ec6b389471ad2 0x354a6b4c7ad074a 0x2bea6a9cc990252 0x5b43ed83f7140e) (w 0x14fc2a185850286 0x35c62ba87d895f7 0x35746b881291931 0x354e2878aaf1aa6)) (q (w 0x10ac1118b5b0935 0x354c52e8c8d085e 0x35746b28aaf15f6 0x15b43ec4afb8a1e) (w 0x281a6a9c7d716b7 0x2042404a0787ee 0xc6c1404d7189fa 0x22426b9c6110c1a))))) (q (q (q (q (w 0x35de4408d758ada 0x6e26b8cd531ae2 0x32140d083371742 0x231c0058d798402) (w 0x35ee27e80091312 0x2eda6bec56d1395 0x35e446b4bb797be 0x246be800b0ada)) (q (w 0x120c0188035087e 0xc46bd84fd0102 0x204241843f006a 0x11746a98d7709fa) (w 0x15b446b4d539ae2 0x354e6a98c63118e 0x354a6b0c0811ac1 0x2a6a6a9cafb0e1a))) (q (q (w 0x2624440801100ea 0x1d427e84809ae3 0x35c43868d751aef 0x2abc2a285150b66) (w 0x2fe26b8c46502e6 0x35c46a9870d0ade 0x1eb46b18d6915f6 0x175631785d497f3)) (q (w 0x11e26a9c0911add 0x11e26b1c481005a 0x1c1c57d4d69889e 0x15b44a34afb9ace) (w 0x1c346b8c9571acf 0x1eb41d28afb0f5a 0x2b561fb8ad49aeb 0x2b544ea856d131d)))) (q (q (q (w 0x14fc2a185850286 0x97430b8d249af3 0x35ee4c7898507ee 0x35cc682800b1afa) (w 0xcbc6bc869f0a2a 0x13bc003806b0512 0x5ec6a98d6309c6 0x260a05fc0bf0512)) (q (w 0x15b44ea4d539af6 0x278412e89c09af3 0x106c3d88a191786 0xcbc6a98d7907ee) (w 0x16143088d7980d6 0x35bc2a2869f009a 0x2fc0028173155e 0x26e45c989c2817f))) (q (q (w 0x35f62b689c09af7 0x27e46824d7f9726 0x35fc4d888f912ce 0x50c2a085170a2a) (w 0x2f7c0c28bdd197a 0x163c2c4841b0f6a 0x354c2c28d7b07ee 0x1174035832f1af2)) (q (w 0x1c1c05f845108c6 0x2fe457d8d750e1a 0x28a205fc7ad074a 0x27dc1c549f984ba) (w 0x2f76094852695f7 0x2fe3d680bf0d59 0x11ea4bcc97906ed 0x2fc3534bf989e2)))))) (q (q (q (q (q (w 0x145c21640bf8f5a 0x354e35986e29a0b 0x70a05fc1fb017d 0x190c50a4d758136) (w 0xcdc05980d8942b 0x198c20686f89af3 0x30462038c109af7 0x35fe09d8ba106ed)) (q (w 0x2fc3d68bf71291 0x10ec25a8d169b03 0x1494295848d0a22 0x265c4af85710ac2) (w 0x10b42308d169b07 0x361647985130a22 0x120421d84430a4a 0x1ac44184fd0906))) (q (q (w 0x2e4c4ca4d8780ba 0x344402684591a82 0x1e043c484810f92 0x361401d84b509c6) (w 0x110c69388011a2e 0x1d8c28985110876 0x15846c185250a56 0x265c4af88f10ae2)) (q (w 0x232409d8d8703f6 0x2fc6c089930aea 0x2fc4ce856d12fe 0x1f262288480817f) (w 0x2fe3d68bf1017d 0xada3d6ccbb0835 0x33042e04d2784ee 0x116602384589983)))) (q (q (q (w 0x36061fa82630709 0x18026c1c2650711 0x33046c2c4bb096e 0x361e41c86589983) (w 0x9e06d802701b1 0xe5a6c4c32d0839 0x16ac29f4d8b84da 0x363e0b687d29b1b)) (q (w 0x183a6c8c65b0c19 0x36563068d9395ca 0xf3c3664d978dc2 0x93a378c6f11b33) (w 0x4b41bb4d9b8882 0x367e2d38b669b3b 0x7940f1831d0179 0x219a05ec4970b3a))) (q (q (w 0x132c2384da18f52 0x36962318bd89b47 0x369e0428131032d 0x36a60ac815f0fa1) (w 0x1b5a6d5c7110dad 0x13460b4dad8c7a 0x36be31f85f4982f 0x36c61cd804d0325)) (q (w 0x14ca6d9c575124d 0x182c1424db58d1a 0x1aaa305c0590636 0x2b3c2a14db78e1a) (w 0x1c1c3574db982d2 0x36f603c842c9b77 0x8146dfc15f0329 0x12c0cb4dc180e2))))) (q (q (q (q (w 0x110c6cd4dc38322 0x1c5c3df84389b37 0x371604c80dc8f7f 0x371e32082490be1) (w 0x372630680f30c1d 0x17ba6e5c5d30be1 0xc3c0694dcd8ba6 0xc7c6134dcf8166)) (q (w 0x5ac0b887d0984f 0x374e28785429ba3 0x1f426cdcd9b0a55 0x2eea6eac13d0252) (w 0xa1261fc351187e 0x9541ce4dd780aa 0x376e2e98dc89bb3 0x11e2524ca490c09))) (q (q (w 0x143c2914ddd88c6 0x378622085229bbf 0x1a226f1c30f0509 0x20943724de589f2) (w 0x1f963f28520904b 0x3092593c3dd164d 0x5dc6e94de7826e 0x37ae17480d29bd3)) (q (w 0x14d26f6c4f90b95 0x174c3524def829a 0x37ce1a283649be3 0x2c02675cceb0f31) (w 0x7ec0c04b018106 0x37de38985c69beb 0x28226fcc7130b85 0x37ba6fdc58d07ee)))) (q (q (q (w 0xd926fec4250846 0x198c37e4dff954e 0x380e27c85c29c03 0x381609c84430a55) (w 0x1712703c2090b89 0x13fc2e44e0989f6 0x1832706c7111c17 0x38463338e0f88be)) (q (w 0x1bf2709c65b0ded 0x2b4a70ac6610b4a 0x11042934ad38e16 0x386608a83649c2f) (w 0x11fa70dc2f30499 0x16dc37e4e1d88c6 0x358c6b44e1f8cc2 0x388627c85c49ad3))) (q (q (w 0x38962d18e238406 0x2d02451c8a30fe9 0x63a713c4270842 0x1b046bd4e29810a) (w 0x38b6398881a9c57 0x2baa717c45d0a85 0x42c5e74e31840a 0x21143c883649c67)) (q (w 0x38de3808bee9c6b 0x105a71cc325056d 0xcbc20d4e3b9ab2 0x38fe2318a9a9c7b) (w 0x39065a4886b07d9 0x390e3598da107d9 0xd9a722c3f70dc9 0x1c243534e478e62))))))) (q (q (q (q (q (q (w 0x392e10485ca9c93 0x393629f80570a81 0xcfc15b4e4f8a1e 0x131c28a80109ca3) (w 0x120454d85430a8a 0x1a9a729c04d00aa 0x18f42f84e558e26 0x394e72986109caf)) (q (w 0x171a72cc0550a85 0x16141f64e5b8406 0x397e1fb83869cbb 0x4442904e61868a) (w 0x17c2731c421084a 0x170a732c6d906e2 0x1e9c57c4e678b4e 0x9745474e69904e))) (q (q (w 0x39ae07c8364951f 0x1492736c50f14b9 0x120a737c50f025e 0x39ce2278e7189c6) (w 0x322a73ac5590a49 0xc4c06d4e778b66 0x39e603c818e8627 0x105a73dc3450f51)) (q (w 0x168c6454e7d83de 0x3a0627985c49cff 0x3a0e276843d08f5 0x3da742c4410a55) (w 0x57409083550a2e 0x288456180109d0f 0x3a2628985249587 0x1a12687c63d1a1d)))) (q (q (q (w 0x2144324e8b8622 0x11947418ac29d1b 0x385a561c07902ce 0x174c2f94e838a26) (w 0x3a460f781809d1f 0x1482749c5a70b89 0x1ea43cf4e959bfe 0x3a6623186129d2f)) (q (w 0x25ca74dc2030b89 0x3a764b986a70e26 0x392a74fc14d1cc1 0x1e9c6a44e4b8b52) (w 0x3a8628b8a569a93 0x394e2318e531ae5 0x394a51fca3f0dd1 0x2abc63c4ea38ba6))) (q (q (w 0x256a63cc50f1c2e 0x25dc05f8c790ada 0x22841d7870d1226 0x258c39586ad0d4e) (w 0x25da63cc52d1d3a 0x258c353870d0ada 0x39ac64c4ea59d3a 0x25dc35986970e62)) (q (w 0x1a9c6a3870d12f6 0x24b41a28ea512b6 0x250c213842518f2 0x10942c68e4298f3) (w 0xd1474e8963084e 0x351c4bd4e439286 0x390e63c895f1c86 0x1fbc6fe872b1141))))) (q (q (q (q (w 0x25ec2c683ed10d2 0x258c721892d1a8e 0x250c63c895f1d3a 0x250c5f889769287) (w 0x13dc04d80dc9287 0x37f65e3818298f3 0x3052721c3e11505 0x38aa735c6c107c2)) (q (w 0x250c4b94e2b8e06 0x3a7622084789287 0x377a752c1f5082d 0x14545be4ea78882) (w 0x3aa61f7839e96fb 0x17ba755c5150a81 0x1a7c70dc5f31c36 0x3abe27c84829d5b))) (q (q (w 0xae2758c3ab12e5 0x48c7414eb384ea 0x3ad603c81949d07 0x5946d84eb782ca) (w 0x3ae610681909b63 0x2a0a75dc40b073d 0x1c0c36b4ebd8e22 0x25ca75fc6c10c7a)) (q (w 0x3ac64a18eb10d5a 0xde2760c2750735 0x81c0c84ec3826a 0x1340278db89d8b) (w 0x3b26350839a9d8f 0x652765c34306c9 0xbc41264ecd811e 0x3b461d083769d9f)))) (q (q (q (w 0x2cc61d082431661 0x280a769c08108f5 0x28341c44ed58222 0x2c00a87d69daf) (w 0x316a76cc9890022 0x2dc45d08c5b880a 0x3b6e19e833705b2 0x3b7609081310fad)) (q (w 0x15142a0846f1a09 0x3b7e04d81ba9a0b 0xe241f880e10f35 0x2c8a3cdc3851b02) (w 0xfdc3598aff0b7e 0x90c1a983749dc3 0x3b962298be89dc7 0xf6c32f83350d01))) (q (q (w 0xcd415d4ee78dbe 0x13c2384ee984e2 0x3bae23c8483099a 0x3bb6253854b0919) (w 0xbbc777c0370499 0xc3c15c4ef18bde 0xc1c1334ef3857a 0x1aba133c6010c0a)) (q (w 0x139461b4ef58752 0xb641ed8c96986f 0x41408b8724992f 0x4400a88109def) (w 0x1c9a77cc8b10016 0x2f9a77dc5130252 0x28341c34efd8806 0x3bfe4fa89f7029a)))))) (q (q (q (q (q (w 0xbdc780c3c505b1 0xd72781c6db0dae 0xd921b7c0eb06de 0x14546c6485190a2) (w 0x2a660af8a989b1b 0x116a782c08b0319 0x163456d4f07896e 0x86c1b14f0987ee)) (q (w 0x33ec0c04f0b842e 0x3c361d28b7699f7 0x3486035832f1a41 0x6d606d81b501ad) (w 0x240a10acc390429 0xa415c4f0f97ee 0x101c1ce4f118482 0x301613d8c049e27))) (q (q (w 0x3c5627f821101b5 0x23e252dca5b0a65 0x120c21884410bd6 0x87410b850311da) (w 0x3c5e035818691f3 0x2ef278cc14d0711 0xa241dd4bbd8492 0x3c7635389029e37)) (q (w 0x2f9a78fc69f1615 0x174c6684f218cb6 0x3c7438689029e47 0x1aae1d886aa9e3b) (w 0x8646a38aff1215 0x7ec78788e30436 0xec444b8e5511ea 0xfdc3d086e49e1f)))) (q (q (q (w 0x3c9e34d85469e4b 0x1aa2787cf0f0d59 0x16343714f298e12 0x3c3c4814f2b8d66) (w 0x237c54f8f0a9e1f 0x3c2c46f4f2d9e1e 0x13f447c4f2f9e1e 0xa74197805d10e6)) (q (w 0x1dc410b821918ba 0x86c42287971032 0x3c2c3598791043a 0x61a10bcf0f11be) (w 0x23d40fd841d052e 0x1a9c29280f90e26 0x1acc4228501042e 0x87410d8d471216))) (q (q (w 0x3c2c3c887530f66 0x3c3c46f8f2d1206 0x240c1d488db11da 0x85c78c88e2842f) (w 0x3cb43cf821b0432 0x242c6a38902842f 0x238c78788df16ae 0x21ce10c8f2d0f3e)) (q (w 0x225c43983ab1205 0x85e48186ad042e 0x23d2439c65b1b2d 0x1e4479748978ada) (w 0x15b472488f491b7 0x236c42286b31216 0x85c281821d0436 0x23c0c642179206))))) (q (q (q (q (w 0x114426c8478843b 0x85c78e890691b7 0x237e07c8ae8842f 0x63a47cc731104d) (w 0x12842c14ae9811e 0x12dc3468b3298bb 0x225c4834d9799aa 0x225e353870d0e26)) (q (w 0x326458c81270429 0x3b842ba88e31172 0x1c1c48388f51216 0x86c10c870d0e26) (w 0x23c444b88ed0a1e 0x3a8210ac6a7042e 0x191436f421782ba 0x190c27986888433))) (q (q (w 0x83c27d8c848437 0x85610a8902912f 0x1742450ceb11141 0x109c3c745d1884e) (w 0x1e3e1d28c3e884f 0x3c8245cce631141 0x4d476e48e38e06 0x23c61d0894491db)) (q (w 0x3b7a47ac7031cd5 0x188c7764903841e 0x23fe36088fe920f 0x2582477c00511dd) (w 0x7dc690490b826a 0x258630b8b98928b 0x315a5ccc2dd19bd 0x1ec4774c3f8c2e)))) (q (q (q (w 0x11fc01a8d6e91df 0x2494046888e98af 0x249403d897499bf 0x2e3e0738b8e9a43) (w 0x1232731c4af037d 0x2d02735c55f0ad6 0x41c6404b418b9e 0x546954107842a)) (q (w 0x34ae39883629903 0x29ec14d4ea1868a 0x97430b8cbb0616 0x3843914a7b987e) (w 0x17ac1c480230e8e 0x2a7c40a89f706ce 0x250c1a287710ede 0x185c11785cf06fe))) (q (q (w 0x1a5a65dc21504ba 0x1c8c21b86b50a0e 0x24bc00f84a5195a 0x3a8440d85eb0bd2) (w 0x32ec14e829b0082 0x1e0c39087c31066 0x18145f2837f1286 0x29ec2e7825d0c2e)) (q (w 0x30fc312822f068a 0x143434b46b5842a 0x2a4c34b450d8d7a 0x32943e086b7086e) (w 0x24be10a84a50faa 0x1a5c38b850513d1 0x1ad449786bd0a1a 0x17ac2f484a505be)))))))) (q (q (q (q (q (q (q (w 0xdfc4a18ea11036 0xa6c61f862517ca 0x185c302829d0082 0x141610a85cf04ba) (w 0xd9a286c83b0cb1 0x18c14e46bd846e 0x8543df425f84be 0x20ee3828b208f7f)) (q (w 0xdaa497c70b1c15 0x80c0e149e9954e 0x1b0c54a4a7b98a2 0x2f962ea86a4954f) (w 0x3b5a65dc4ad0dbd 0x1732750c9f713ea 0x38b42f54eb189f6 0x2c44f14e2d86ce))) (q (q (w 0x180a76ec1811daf 0x26cc6714b3d967a 0x19141ef86de99c7 0x36761d68d9c9dbf) (w 0xae2776c1470a65 0x2c92785c07704e6 0x278c298814708a6 0x1ff42cb4b25842a)) (q (w 0x4f46ad47fd8f02 0x7fc0d54d5b8a4a 0x12320d5c1e903d6 0x3c3e10a87250aca) (w 0x3c660a7834d0711 0x85438b87450231 0x3c761d6821c8233 0x3c860ae81210321)))) (q (q (q (w 0x1bfa376c6ed0d49 0x193c19146ff8cd2 0x3cbe1a28ee09e5b 0x1722798c4f30b91) (w 0x3b42799c4e10b4a 0x7dc6c44ed186a2 0xd146ac84149b13 0xbd47804d5987ee)) (q (w 0x29e40dd81bd063a 0x10c0aa42f583ca 0x15120aac387070a 0x3412780c05500b2) (w 0x4c00385a302da 0x2e362318b8c9e6b 0x1b8a769c4431da5 0x116a79bc6b90b22))) (q (q (w 0x164c5424f398f9e 0x27ba79dc2150b22 0x13a40054f3d868e 0x1c146594f3f89ea) (w 0x3d0e34f85289e83 0x2e2a250c4a10b81 0x8545fd4b8b842a 0x214e10a885297f7)) (q (w 0x1c5a12cc21504b1 0x8540014717842a 0x1c6e10a871a8007 0x1c92549c2151525) (w 0x8545c04725842a 0x1c8e10a87229703 0x1e123c1c2150f05 0x8545ce4785842a))))) (q (q (q (q (w 0x1c8610a8720973b 0xb123a1c2150e85 0x85462c42c5842a 0x332e10a8cca98b3) (w 0x3442542c2151509 0x85408e4d11842a 0x32be10a8cae823b 0x1e6a624c2151891)) (q (w 0x854428479b842a 0x85610a8ef690a3 0x3bde03b82730575 0x3bd27a2c70d1319) (w 0x4ac4ba4f478e1a 0x110c23f4f49823e 0x3d36250848c9e97 0x3d3e391876b04d1))) (q (q (w 0x2a127a8c7870ff1 0x2d927a9cca9065a 0xe4c3094f558222 0x3d5e3568ce708c6) (w 0x21b27acc66f0d05 0x129431d4d2f9a5e 0x8bc2e78b410bd2 0x1a74136839a894b)) (q (w 0x1a0a7adc6dd192e 0x1cd27aec2f305ce 0x1d9239ac06f0e2e 0x1ba23b2c2390e46) (w 0x53476e4f5f8b1a 0x20b27b1c10b1ec3 0x269c00a800b0022 0x190c277867e9ecb)))) (q (q (q (w 0x3da6392848c9ecf 0x180a7b5c3f11a21 0x3db656483890d26 0x3dbe28b816f0a81) (w 0x7260e081c90385 0xad27b8c22f06cd 0x1b5a7b9c2bb0056 0xbdc0e14f758d3a)) (q (w 0x8845cb4f7785f2 0x3de61d18c28972f 0x15fe3be87f70afd 0xd8c1b280210ec9) (w 0x54e38d81528ecb 0x3dee16382d107c9 0x2e52162c2c507fd 0x38408c43ff8742))) (q (q (w 0x162c2c387d48233 0x3dfe18186569efb 0xe645aac26d16a9 0x24527c0c3a9073a) (w 0x309248ac39d16aa 0x14aa5aac1310746 0x11ea7c1c4430266 0x5341c34f858052)) (q (w 0x1f1c22d4f87868a 0x39c0cb4f898faa 0x97459f4f8b832a 0x1dc454f8b2a9f1b) (w 0x375c1cc4f8f845e 0x3e3c14d4dd7872e 0x3e4e0238b809f23 0x184a7cac133032d)))))) (q (q (q (q (q (w 0x5347504f9788a2 0x3e6e0a685369f33 0x2eb279cc7251e71 0x37ba5d6c39f08a2) (w 0x17ba7cec3890d2a 0xb34777c5f11dde 0x1ea27cfc62f0c56 0x4ac0c64fa18a16)) (q (w 0x3e960a785329f47 0x3402a80510355 0x1c4c27f867e8357 0x18ac3168dc9134e) (w 0x14c1e64fa78c5e 0x3e9c4e34fa980ae 0x3e9e16982cd0682 0x3eae01a80e90855))) (q (q (w 0x16340fd814d15a9 0x16346fd853695ab 0x269c6e489c69f5b 0x2dda7d7c62f0c5a) (w 0x18b44e3860f0552 0xaa67d78fa70c5e 0x23c7d3c1611461 0x7dc19f888c9f5f)) (q (w 0x3ec66a389c6911b 0x269a7d9ca550829 0xd147aa4fb58e26 0x1ab41d7893b111a) (w 0xd740758c98911b 0x5344cc850f0d4a 0xb5c318893b1ab2 0x28bc4a983250c5e)))) (q (q (q (w 0x254c1fb888d1312 0x271c7d889cf18a6 0x194410a890686bb 0x299c1b286d304ca) (w 0x2a7c4fe8b3f0dca 0x1ec43d989f71432 0x1acc1fb8345082a 0xde409683ea911b)) (q (w 0x2bf44584fb186ea 0x254a1aec9c706ba 0x2fa7dbc3f718a6 0x1a9c38989a715aa) (w 0xdfc19288b1076a 0x8bc7c84fb99246 0x3ee27c8c61704ba 0x3e4449d86ad0762))) (q (q (w 0xaa44de83251366 0x11946bb4fb99246 0x2b544cc8517085a 0x1a9c3528713134e) (w 0xdc1b683b11162 0x17bc2f88f9f0d5a 0x18ac48086311f72 0xb341a083250c5e)) (q (w 0xd2412c490185a6 0x339414d8259868e 0x18dc54f877306c6 0x10745ba87b30f6a) (w 0x7ec3598617045e 0x3e7c4d389cb1366 0x25bc31087130e1a 0x248c15489bd064a))))) (q (q (q (q (w 0xe9445886a71276 0x1ab448089530756 0x13f433f42a986ba 0x24060ba85448c43) (w 0x1d2a154c2a9138d 0x50c1cf474b8e36 0x54460149a787de 0x1c1c3104c0388ae)) (q (w 0xd0415489cf138e 0xb4c31682cd06ba 0x7ec20d42a98c56 0xb4e2058bec859b) (w 0x37a21aec1630a89 0xa0e142828300b2 0x17c272cc0591cb1 0x30ba7dcc62f0c56))) (q (q (w 0x3e1a40ecb51103a 0xaa43404ae195c2 0x1ba25a8c62b0c5a 0xfdc6fd8a0d118a) (w 0x2c927ddc58d029a 0x2d427dec521086a 0x1c1c5a84fbf8e1a 0x9747978ba29f83)) (q (w 0xec44a989231276 0x26f435683ab0766 0x2d44317862d1b92 0x2d447da8fbf1396) (w 0x3f0e12a8b569747 0x3eb450685ff1645 0xfdc7dd858d1bf6 0x248c05f8fc5829a)))) (q (q (q (w 0x22c41d283af12a6 0x272c35986ad1746 0x18b46e489bd1f7e 0x3f1e7e089cf0c5e) (w 0x10745cc8bfb1e55 0x27f450c861719b2 0x158449187bb102a 0xea440688051006)) (q (w 0x16344a985c10ae2 0x1acc356896f1f8a 0x26f45d188b103f6 0x13644e7862f1b92) (w 0x18b41548fc10d06 0xaa67df89cb0c56 0xb5e16b836f0a49 0x18d41b7c56117f5))) (q (q (w 0x218430085e919ae 0x1cc41f98ac91032 0xd8c58a87910f2e 0x150c30b822f08a2) (w 0xb5c1d481751246 0x266428786a50686 0x24ec2b689890552 0x18c42eb85cf1f8e)) (q (w 0x272c35986ad12de 0x26f45d188b103f6 0x3efc4e7862f1b92 0x2622154c62d1f82) (w 0x3f144cc850f0ada 0xe941b689530d4a 0x1ab45d188b10c62 0x26f47df89cb0d66))))))) (q (q (q (q (q (q (w 0x3f044e7862d1b92 0xaa44d98fb90c5e 0x3edc1a28b1485af 0x24ec7cf83a912a6) (w 0x26cc7dc822705ae 0x2e8c45881fb0552 0x3ed47e089cf0d5a 0x283446242a996a2)) (q (w 0x53416bc3ed1412 0x292c1b1436d87ee 0x18b61a28f8d0c57 0x3e6a317c22f06c5) (w 0xd1c1b146318b1a 0x163c32886e29163 0x1c863908832918b 0xa82491c5ff0539))) (q (q (w 0x218a49dc22b0656 0x218e289835902d6 0x254e11884350bd5 0x1c8a4b7c5930919) (w 0x96c5c0498980d2 0x52c3924999973a 0x1adc36949b3828e 0x272e1d089dc937b)) (q (w 0x3e724e7c1fb082d 0x28260a68041007e 0x1e0a5a8cd8900dd 0x14aa5ccc3f907e6) (w 0x4e451e4ba3805a 0x2a660388a98947b 0x180a78ec12d1e39 0x20c7d1468b8d16)))) (q (q (q (w 0x3e760a88b809f37 0x3e7e20a828b167d 0x180a601c2651805 0x64a185c3050616) (w 0xc3a64fb58266 0x4bc718415582aa 0x3ede1ac87928e9b 0x38c27dcc4d908f5)) (q (w 0x7f471e4fbf8256 0xaa615489c69c7b 0x271e031814b0305 0x14d27a0c5a91e81) (w 0x3f064d9872508ae 0x7a402883190509 0x3f1e1018ebb0816 0x33327e4c7111529))) (q (q (w 0x3aec46c4ccd8866 0xd3c4224fcb9182 0x2112161c6290586 0x114c65f434f8a9e) (w 0x16a47e3454f964a 0x14c425f8d52997f 0x7dc0374fc78b26 0xb0c2a787d480df)) (q (w 0x27d428180031702 0x1fe42c040039592 0x2b423842c38f0e 0x153e23e80db099e) (w 0x1fec2c0848b08b5 0x52c4d981ef0f9e 0x11fc02e8183030e 0x16a4497448b88a2))))) (q (q (q (q (w 0x1f3e38586fc8b03 0x1fe632d85a90816 0xa7415082ff04d5 0xa864d98e6a84d7) (w 0x1b8a3fdc0470539 0x390a497c6dd0d62 0x10843df4e438e22 0x3f3e25187be9f9b)) (q (w 0x2cb23dfc01f0f7d 0x14d40c184bd003e 0x148425189e30a96 0x16a46f64fd18a06) (w 0x8bc1b54fd38e16 0x164c2bb848c9fab 0x8cc1b54fd78b22 0x1be020806e9fb3))) (q (q (w 0x81c7edc71114f9 0x19a42068be69fbb 0x3f7e3858dec97cf 0x1a227e9c2031fa5) (w 0xe8c5594fe18c7a 0x1a841cf4fe3825a 0x3f9e3928e6a9fcb 0x1842616c2a91859)) (q (w 0x6c6704fe984fe 0x18a4313884499c3 0x3fb6114836a9fd7 0x1b9c25f86b90919) (w 0x22840a94fef8dd2 0x3fce056805a9fe3 0x29f27fac4b70b81 0x15943ea4ff7841a)))) (q (q (q (w 0x18f42fa4ff98aee 0x3fc60708ff09ff7 0x2aa7e7cfcf0a41 0xf0442240ab8612) (w 0x8ac5ce4309870a 0xf0602882848457 0xa723fdc0410ff5 0x1c447fb4845807a)) (q (w 0x14d402188449ffb 0xbc76747fb8ff6 0x88c1108396805f 0x3b3e34c85ee908b) (w 0x20ea762c1611d89 0x53c633483b8cd2 0x3ffe325824c98cf 0x29a16cc2a905b1))) (q (q (w 0xaa442340a78552 0x2d0e1548b42908f 0xf6a5c1c2a91705 0xaa45d043db8552) (w 0x2db61548b6c9743 0x2a72521c2a91485 0xaa42014a9d8552 0x2ca61548b288807)) (q (w 0x2a627c2a9189d 0xaa4008400b8552 0x5615480148023 0x327a475c2a911d5) (w 0xaa46914c9f8552 0x35fe1548d7e9a47 0x2b0a67fc2a919fd 0xaa47814ac38552)))))) (q (q (q (q (q (w 0x394e1548e529e07 0x3b9a77ec2a91df9 0xaa47514ee78552 0x3b6e1548eda9d47) (w 0x3cfa64bc2a9192d 0xaa417a4f3f8552 0x32061548c8085eb 0x3d6a7c0c2a91f01)) (q (w 0xaa45cb4f5b8552 0xaa61548914972f 0x20f2184c34b0611 0x5c41ce49158016) (w 0x400e1fa8782a003 0x401600580151015 0x1f62803c6450db9 0x13846415009802a))) (q (q (w 0x81c2e3500b89da 0x403e0478eaea01b 0x2452808c6631839 0x17c248ac0150022) (w 0x405611f90138c82 0x405e11f86410be9 0x1f42154c40b0551 0x313a80cc00b002a)) (q (w 0x1034700501b9af6 0x40762e785e89c03 0x227a80fc40d05b1 0x99a810c92b0222) (w 0x25c01c50238e8e 0x2c0089008a04b 0x1d9416e8414a013 0x8342ad476586c6)))) (q (q (q (w 0x22a40888934a04f 0x29b60478a6ca053 0xde2815c1f710e1 0x17aa816c223043e) (w 0x45444e502f8b9e 0x1bfa5bfcb7f112a 0x81c46546ff881a 0x814438503183fe)) (q (w 0x7fc10e503383fe 0x40de0a18a4ea06b 0x152c2b685770ff9 0x40ee02f8184a073) (w 0x20b2548c1651521 0xb6281ec11f0256 0xadc81fc3350676 0x410e12183fea083))) (q (q (w 0x4116203840105b1 0x3674823c69d1f91 0x1747dc4d9d87c2 0x2ca27dcc1870b82) (w 0x3d9c36c8689062a 0xffa824c64309de 0x7fc78e504b8476 0x3dde7bb86dc9e3b)) (q (w 0x3740e1833307b5 0x153a826c4f10136 0x1b7a2a7cc85089e 0xcec32282bd05de) (w 0x4146154904f8e06 0x204217ac19d05e9 0x414e44a8125026e 0x3f3a82ac4351701))))) (q (q (q (q (w 0x8cc1b15057804a 0x196c19d8680a0b3 0x40660089018a0b7 0x21fa802c0112009) (w 0x123282ecec10d42 0x157c25089b3096e 0x16340be810f0b82 0x9cc800505f8846)) (q (w 0x418e1ea82d8a0c3 0x419659490451569 0x56417a506787be 0x9a6183826885eb) (w 0x41a60b581711059 0x41ae07f810f0e49 0xf64594826d2081 0x4106120802912f2))) (q (q (w 0x28c217ac01305e9 0x173c6664a31811e 0x411c1bb506d902a 0xb8c1b1504787c2) (w 0x1b947bf8414a0df 0x2d9e3888b669eff 0x41c68228b8505b1 0x1052839c3a71f5d)) (q (w 0xf6c7bb50759942 0x1a841cf8407208a 0x18f47674f778d32 0xc547b350779b5a) (w 0x2a7283cc3db0436 0x2a447858ef70802 0x3bde1068ae89523 0x9a659f82690dd1)))) (q (q (q (w 0x2412785c12d204d 0x409e10f88e11736 0x362a83dc1611685 0xddc5d88ba1208a) (w 0x5ac4ba4d8b86a2 0x2ddc49e507d82e2 0x235408588b2a0ff 0x420e6dd8940a103)) (q (w 0x14c26c5d0271b15 0x2d2440489e320be 0x3d1c49f50278a06 0x421625182c2a0bf) (w 0x101c8228ba12095 0x25d4139907d073a 0x24146c58125026e 0xddc5d890649b17))) (q (q (w 0xd4483e857b13a2 0x412e46a88f1120a 0x4844ba82730735 0x41961a881610262) (w 0x24141a8904120f9 0x418a820c57b13a2 0x3a48228c2d156a 0x25e41ff81410476)) (q (w 0xd4428e904120ce 0x15ec4e89065120a 0x362e6c5904b11aa 0x362a820c7131de9) (w 0x15b449a4d8b8d5a 0x362c49e8b772097 0x362e6c5893d20be 0xc4469080e70739)))))))))) (q (q (q (q (q (q (w 0xa2478882b50572 0x2ca413682431662 0x24144e889b52086 0xea41d0893c9663) (w 0xaea6c5cd8b1e23 0x3bc82fd03f1a42 0x418e4828289033e 0xc5c0f35065837a)) (q (w 0x15ec46a50878632 0x5640af8974a113 0x163472089e2a117 0x337c0fb8c649c83) (w 0x2e8419a82bb00ba 0x113a632c9050512 0x15c23e8e639cc6 0x419407381791a42))) (q (q (w 0x13e463289df20c6 0x22cc10181430512 0x175c296851d1e16 0x2e82831c95507ee) (w 0x39c0778377210e 0x418c02a817906aa 0x80c459836d0b0a 0x255429689051e16)) (q (w 0x50c72089a92112 0x183a077cd8b12aa 0xc5c0f441798cbe 0x24145d08c650632) (w 0x67c0ce905e98cb 0x11fa82fc9050512 0x34844ba8fa91cc6 0x103c1a98377024a)))) (q (q (q (w 0x417c0f181e5063a 0x14744ef82030512 0x161463286e10bae 0x3c2c459814d06da) (w 0xc764aa83f70406 0x41ac1a690550a41 0x140c2e784570f52 0x2a1c4ba505594a2)) (q (w 0x14d482a89bf04ee 0x15dc7eb8b490faa 0x9541c5879f0f4a 0x164c63289df063a) (w 0x5341b685850b22 0x140c1018f0b1166 0x25541fb86b31286 0x22cc0969034863b))) (q (q (w 0xc744d48e41029a 0x42240778d8b12aa 0xb645b88c5a81df 0x2dc67e989d2863b) (w 0x2f1c50140ef81de 0x37ba5e3c5030a42 0x15b44d44a499492 0xcd413782ba98b7)) (q (w 0x3be0778c5a98cb 0x22cc1038da72115 0x3be0779088a06b 0x33e220cc3290831) (w 0x1c4467cc6c30b4e 0x27441f08fc91c1a 0x367445981f7111e 0x28c26cec1ed13a2))))) (q (q (q (q (w 0x40d64598e0da06a 0x26a46ce88d503de 0x41562d3885a9b3b 0x3f243888cf91bd9) (w 0x33e610189d107c2 0x169c5b34fc99352 0x38360bd8e0c96cf 0x3e4c1c5505f9352)) (q (w 0x1f544fb83f718ce 0x12f421a87510ffa 0x38cc7b18bc70302 0x159c82f90811166) (w 0x36747e488d50af2 0x2f60d380bc9b3b 0x50c0a68a311165 0x26a44aa89431b3a))) (q (q (w 0x3c744ef908a9b3b 0x15bc46a4f1d87c2 0x216a78ecf1d1f27 0x37ec4f14fc98b5e) (w 0x2a5446a505f8b1a 0x418e36087030ade 0x22cc0a6905f13a6 0x27444aa8d9d1e3a)) (q (w 0xf848408cfa9b3b 0x3bc6ce4f1d9166 0x7dc66f40ef9b16 0x1f3a6cec05d178a) (w 0x36741fb89d30b52 0xad412a831b062e 0xa245d08335057a 0x1344ba47cf920a)))) (q (q (q (w 0x40fc09282bd056a 0x1f3c771837d13be 0x90c4828f0b1166 0x1d645a48fd08f9f) (w 0x36763cf87a514a2 0x26d44aa87cf2111 0x53481a47cf9352 0x15b44aa89a90f9e)) (q (w 0x321a3e7c0ef1b16 0x36741c34c8780e6 0xd0c4e988b307ee 0xdd453580f9025a) (w 0x36b2771c3e106fa 0xd0c1ba4f0b8e22 0x165a81acf1d070e 0x1e1c3ff903507ee))) (q (q (w 0x3d8c25e85790ace 0x23540f78e331b3a 0x3b8c70690811166 0x90c4aa89430b76) (w 0x30322cbc9d1136a 0x192c16c47ff87c2 0x274c47a8f928c97 0x27444da8c0da0be)) (q (w 0x165e4aa85971352 0x50c518856f1351 0x22cc12187ff11aa 0x1f3c4e88597029a) (w 0x362c4aa80ef136a 0x7bc1fb8cfa81df 0x22cc1f088d52102 0x1f3e0ac880a8b2f)))))) (q (q (q (q (q (w 0x1c9218ecba10639 0x1ffe4eb848d1806 0xdf267dc1590fa5 0x39ca771c12d1742) (w 0xe1a739c471091e 0x1bc6f750358f3e 0x1d645a481810306 0x7bc5e3406f829a)) (q (w 0x9941c650658216 0x368467b438d88ae 0x278267bc6bb0696 0x8ec16c4da187f2) (w 0x421e1bb837d06a6 0x1e94634508d9742 0x3ba847c72500de 0xce464340ef8d5a))) (q (q (w 0x27d456487fe990f 0x424622987e28fff 0x424e09b81250fb1 0x99a84ac14d20bd) (w 0x39ac23e876d08a2 0x1704660843109b2 0x294441188030a42 0x99e3f687f113ea)) (q (w 0x2ab43f282351949 0x99c7728b25086a 0x140c2af858d0ad6 0x3cea11ac5cf03f6) (w 0x4ac45f42678c6e 0x3e2c0af883d0af6 0x23c1038a310c12 0x3bc49f893d2096)))) (q (q (q (w 0x1db6077907e8c13 0x53449e8e412105 0x24d449f8d8b1256 0x3bc304889d0eda) (w 0x18246db893c8c13 0x425449540ef81de 0x148400e8dfc8c13 0x41ac8478435155a)) (q (w 0x15dc7fc848d0e72 0x140c0a6838d0b9e 0x5344b285910b26 0x30723b6c8b307ee) (w 0x40fc16c885b0cca 0x1b7c36286c30c86 0x13e456c89050db6 0x165e4e885970e22))) (q (q (w 0x22cc0a689430eda 0x362c4aa828914be 0x2bea332c0ef075e 0x3dfc32b87b104c2) (w 0x37ba3b6c3f70dca 0x1e9c3f7838b008e 0x41ac3b6886d10d2 0xfdc4b285930a06)) (q (w 0x116a3b6c6b3029a 0x27d40c18def1412 0x1fa43f087a70eb6 0x164c281876d0a42) (w 0x1db60a683f712ca 0xe2c37283070cad 0x147c03787a510d6 0x1f1c41f876d086a))))) (q (w 0x3fe424687890e72 0x164c28186b30aee 0x5341fb89650b22 0x1994459814d0b2e) (w 0xa2452f83af12aa 0x165e6c5894301de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2531760464959142639275102505317450561347376994478089879556),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,7674638256168252850309),(23,98967322140813),(55,8701807378604471383024761871433732),(83,4422080338314117699579800034803847),(85,1216014784571498502),(88,2810137),(94,68010157747885589478375558),(95,8412530502476195242009),(113,1270064574820999191),(114,130869245464505973024653331),(119,6789162985742096048180),(121,1121523314164293729),(131,14942159953224739758086),(140,163423802254450953630540414980),(142,207993875794555024665588318212),(169,19949268380100378662846468),(170,51509329287318229683920247373133037572),(188,127008761045158),(196,12950091770787864870978),(209,1126021967331434643),(213,67103426624814251550908551),(218,62870636581021727692275848),(228,1004406081533935756),(266,15089819494550180372486),(267,127008022667411),(268,140754468438189),(269,1153060607928934576),(270,6789163015433339715732),(277,119687567306487366009823269),(282,6830265288632968101584030077723261439473075264048514749071366),(284,10773348923201055662084),(291,828761848849604741),(294,810742502202318980),(295,1026915284316102788),(296,1026919682362613892),(297,1026919682631049348),(300,2150190453584401461496005454520324),(303,89464348038143194538647559),(307,172884213794315999365151217887529065201710),(308,520002970203373528736757681221962320642054),(309,6004321182859828938078344638955526),(320,819750800968704134),(321,8486470664935945076903),(322,1035923583082487942),(323,1035927981531652230),(329,76169374120719644240347284),(335,257506036793998641153001570312),(336,2150175604651971303139510736576516),(340,77075810226505036154028182),(353,307041169819174324852864073756),(354,38085074311363111413989420),(358,1441205211233648665),(361,1153061709118447799),(363,38388006882169101574660118),(364,102266259734690),(370,15680218877804174147596),(378,8191075030989351846035),(388,124833028297934009629335590),(389,13208337187768711503919),(390,124825649438156246720233486),(393,4564057206446336809721012212007047),(398,9408654724793481052317),(400,131401304367238),(423,1860040528281354290),(430,122060220711065),(438,4686035996358532849689),(439,2576175538225075449386119186563116),(454,257522661221316971963724513287),(480,1035923583082487951),(481,15385134030717125541914),(486,76774980719648480066453646),(488,124258908332187),(489,1135011022027194523),(493,1139514621251829917),(500,138551150149788),(502,1720444885033271351),(511,846777347407683748),(513,1148522920622260386),(524,1441185968773398545),(527,80273342496835),(531,216060880781411),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(539,1459212463857246212),(540,1459221259950268420),(551,1026937276964839556),(556,1468220762757849127),(557,1468229558850871302),(568,1035945575865442438),(579,184724061036560),(581,3122371129775056233726908827849771199230017540),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,119860593524899),(591,1459212464192790532),(592,1585320401457225760),(594,7383678546517717019819654160678953),(642,59488956659663841706005026728650768388),(646,1783494729120989230),(653,981902380739747986),(668,12617996332615759978518),(669,140203706269883),(670,113260906021007),(679,313097664906103861118466553564010214727816),(685,828755250907390100),(703,262472305868963647901279993884),(704,140202833346705),(715,37388208916051140462175778933916213300),(744,222108194734179),(746,15436906723),(772,450664580647670970096684531737),(773,131404995559591),(784,140753462198417),(789,170977615298596),(790,3800308532601191473188),(791,1387164214124494889),(792,103367843486942513972305945),(796,1639370194458083372),(797,1639378441399271468),(805,9335119980315284979874),(806,1135037413527748780),(812,1648386740299874350),(823,1144045712428351662),(837,13208422760010325221414),(843,1945622115810689074),(853,140754199945369),(858,886396201694690895436865437737),(862,11363649242107861958661),(863,14905536733288342437946),(870,1144052860663316666),(885,7748766872050519959116362566647870),(886,9482775003198496850098),(887,1540314091527749702),(888,1157563659545428159),(895,1148555359436914863),(907,1751936540138848260),(908,26297162157928486757777430),(909,1769950938648330244),(910,819740902477799478),(911,175924612169745),(912,1643872141999194156),(913,1823994134176776196),(914,1842008532686258180),(915,7748447747163028619411),(916,1400667318371532822),(917,16711590041),(918,9297884176810582483029),(919,2810165),(920,3547445),(921,1126024165952250003),(922,19948751844240868136501252),(925,3350793),(927,3350799),(928,3481873),(929,1769972931565568044),(931,13208337187768711176199),(932,3350805),(933,25994340200031293565616132),(934,959353042561581201),(935,3350807),(938,27917795360),(940,3514649),(941,3547417),(942,3219739),(945,3350811),(946,53175367061162517051377537936527605766),(947,3350821),(953,3449129),(954,3481897),(956,3547433),(957,15237560078127449128986),(958,14352044320389790793794),(959,986391683225854100),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(963,14794766178158820032578),(964,14942340130748496445506),(967,1121500773102297223),(969,7748434238013413949587),(970,3121461),(973,421967749342159458715783104809592705564676),(974,140754199847065),(976,3137847),(979,3547447),(980,1878068121400131634),(981,14757962780698666025018),(982,886461786031288140784453672992),(983,80273342496875),(989,3547457),(990,3187015),(991,30225949706249592599814150),(992,3252549),(993,3318085),(995,3252551),(996,13959757895),(997,3252585),(998,3318087),(999,6715303976595386040374),(1000,756685010740740136),(1001,1026900988382969956),(1002,14610298737421724516418),(1003,954843394345042004),(1004,1134987379439861884),(1005,1143994578694602878),(1009,29319919505397767626555414),(1010,267426484283635822124312592404),(1011,3514709),(1013,2810153),(1015,3449175),(1017,140752589529248),(1020,140203236532407),(1021,846840451219166216171825692679),(1022,311992929976338370547801489474),(1023,37726193094674034116331834788630563544042649567236),(1024,963850593599782998),(1027,846764701413179539),(1028,3514721),(1029,819735405523927094),(1031,1035908187637710950),(1032,684627416702812184),(1034,3416421),(1035,3449189),(1036,3481957),(1038,272378244514577812723161440294),(1040,3449191),(1041,3481959),(1042,1616862093402554430),(1046,1008886589873487968),(1053,9408979015306290380975),(1054,810728206269186100),(1057,657604719426961424),(1058,104465954168995),(1059,8523251547150365327510),(1060,15385052987364913618985),(1061,127008693756039),(1062,968375087236669593),(1063,117108861206662),(1064,6247244621162274576897000062631940),(1065,6247244621162274576897001472032774),(1066,125908377272456),(1068,25568870432),(1069,136354073264332),(1073,117110270566547),(1074,125909181988997),(1081,140204444541154),(1082,1116993323170717828),(1087,1040455772025577641),(1094,314474552710761668426156384304),(1099,1013406683718885509),(1104,548888),(1105,1544768760739938326),(1112,169328750534692),(1116,186922681524277),(1121,88515182559248),(1122,14093884496543895789647),(1129,16711606425),(1133,13154000967),(1135,14294753301),(1137,140204712976574),(1139,77380587539276240172425372),(1141,1148541615004549255),(1142,815235655193903188),(1143,8523422683936004055175),(1144,824258248953725061),(1146,1148557008569802909),(1148,2941237),(1151,9408969982265559056532),(1152,122060220711095),(1153,8301958157414907936913),(1155,1837528577726857282),(1157,7859128216003533652100),(1162,981897982156111924),(1169,732894054785826105828500078600),(1175,115461750888651257893732446),(1181,10920940921525658525704),(1185,1491011),(1186,279245718563225617),(1193,107598235323386772274356229),(1198,140752589668559),(1200,31133566403654604560826376),(1202,38386863152510234679238678),(1204,1148544913740587177),(1206,238718271262851104),(1207,1010197459362780703868869771330),(1208,1720444882952609847),(1210,136349240836228),(1212,846777897163571333),(1214,8412562077158187901096),(1220,122406174390860263425384454),(1228,17613609726801645310645872814238875652),(1235,824256599484260375),(1241,15089828501747556081668),(1246,208915598770235),(1251,10330568516986596392967),(1253,855784546662424726),(1255,175928370511897),(1259,12618036870511105556559),(1260,14093884498192760496183),(1261,29319919473846178935898120),(1262,855785096552554646),(1263,6936804533563372576901),(1264,1720444885033271358),(1265,1540282755446382614),(1266,6383316631413488566420),(1267,1720444882952806462),(1268,187470289600532),(1269,1265563178176659478),(1270,28412966809682178847457288),(1271,1387155418031472665),(1272,1387155418165714969),(1273,140202162667727),(1274,3383639),(1275,3383607),(1276,31132127499066211769253910),(1277,25691961310803128658108438),(1278,3416445),(1279,7674624745369370738828),(1280,130857387319462),(1281,10330568524683647590420),(1282,1265563178176757782),(1283,1860056471401062422),(1284,103374594950219900188172295),(1285,1013432525396541492),(1286,1540282755446104086),(1287,170977615298580),(1288,16846069908),(1289,1396149973036736534),(1290,140754603188429),(1291,140202162667673),(1292,3383679),(1293,210564866326636),(1294,6936791011218812985484),(1295,954847243776589908),(1296,123709488226454),(1297,117112082432133),(1298,117112082702469),(1299,1387137825643929625),(1300,2287643989510319243286),(1301,140204713124076),(1302,1067469668241670228),(1303,16711590057),(1304,1013411082570768534),(1305,13208364209916567396422),(1306,117112082702489),(1307,11400556238304780271652),(1308,140754199961781),(1309,1148557009844887733),(1310,125908376854661),(1311,38387453493361538668937248),(1312,101716973527080),(1313,9445881510652762488994),(1314,17114833145),(1315,7932847631706153353351),(1316,2109625644049759195788039638269977),(1317,2548021),(1318,1148519072331514006),(1319,1148519072331612310),(1320,3416405),(1321,139103590695125),(1322,2629941),(1323,127008023134358),(1324,123709488251030),(1325,115465033918161135642271766),(1326,14295908557),(1327,101715093651496),(1328,1153061709319864508),(1329,122060220317831),(1330,17114521735),(1331,1720444884831944759),(1332,2810177),(1333,140204712927420),(1334,123708347064473),(1335,2629943),(1336,7010469897823791005838),(1337,176475173322772),(1338,689132662241525788),(1339,14295867540),(1340,8191061518541202309262),(1341,68917073599636132253114516),(1342,17181712544),(1343,11363577185613537116185),(1344,1116976830227316788),(1345,140754468774076),(1346,262470492037476332793191841836),(1347,846777897163399315),(1348,959370087072440467),(1349,122060220833942),(1350,968383332164452484),(1351,38387195238940657773371433),(1352,828762948092764295),(1353,262468981064678267941168398340),(1354,1153060609606459549),(1355,1117010918779699332),(1356,707149264069992583),(1357,13758939272),(1358,105015844151461),(1359,3416373),(1360,101716168220726),(1361,140754468577468),(1362,154484940881940),(1363,1153060607526084765),(1364,25692699239112873404039188),(1365,25692699239113973116993556),(1366,257522057164249056065618214932),(1367,14430126215),(1368,571988448998597585581366231172),(1369,9334881264245931221140),(1370,7010591510958125162646),(1371,3137857),(1372,20737032224),(1373,140204713124024),(1374,1134990675491332120),(1375,118210789007510),(1376,101166412488840),(1377,1031448024155627655),(1378,8301741982433502462088),(1379,123709488152726),(1380,3383655),(1381,2941285),(1382,1153060608801546448),(1383,950360688727212182),(1384,1878047778421514260),(1385,140202833739929),(1386,4685909891718528237593),(1387,1144045712428294318),(1388,1153060606787821737),(1389,115465033918152339079282710),(1390,84122774044758),(1391,15369781453),(1392,3210012722242485747737),(1393,196271215165548),(1394,1121523314164293758),(1395,1955580069388444942356),(1396,761196308224721044),(1397,720660063086346385),(1398,216190375977730068),(1399,130855843242033),(1400,175925081907225),(1401,9187433413538822389784),(1402,1121498015665127448),(1403,9187433413538822406168),(1404,1396185707164614694),(1406,16711491737),(1407,571987392601571360),(1408,6789163015433608175749),(1409,828750302903738501),(1410,2629929),(1411,9371954918370892693659),(1412,628941247698974383220416757902),(1413,125909249728676),(1414,1017933926403367090),(1415,13758922888),(1416,14295867528),(1417,828748653367836820),(1418,279252317310844960),(1419,14698586260),(1420,14295908485),(1421,274854729019115366590001463342),(1422,2576140874392781259207890914787391),(1423,1724930340168548422),(1424,1153061709319880926),(1425,38387896201690914952200230),(1426,31240779577655527425639675988981227375052806209540),(1427,8449437548707872874653),(1428,1139514621721690274),(1429,169328482099236),(1430,262473514794756239832709087236),(1431,13134635782615975370788),(1432,74960190042184382900306020),(1433,12618144956902162448454),(1434,1126021967331868829),(1435,1139536614974398660),(1436,1441221703438303264),(1437,1139536614974398628),(1438,886458763938104537795170590758),(1439,1396149973036736550),(1440,107598235332395619655786537),(1441,6789226077373598974100),(1442,10330415389651463372805),(1443,1126024165750956215),(1444,3514711),(1445,999901933895573646),(1446,114362363814021),(1447,1860038328989663302),(1448,792361415907125065824423952388),(1449,140753461944496),(1450,8449433044008532385925),(1451,1396185707164639270),(1452,9445872477612233072813),(1453,9297816612371348332629),(1454,1927574729066332182),(1455,1540282755446382662),(1456,1153052360450629799),(1457,7674638264415596716168),(1458,279252317310812180),(1459,139103322103968),(1460,9445804942310728138925),(1461,140753461969069),(1462,9445868003702574022860),(1463,833265998501306502),(1464,136354542624894),(1465,176480005865580),(1466,563017030878756896),(1467,16711950520),(1468,1544764912113598486),(1469,127008962560166),(1470,14698602646),(1471,810733705034899477),(1472,1787965337157812228),(1473,9445868003702573760684),(1474,8191210155471317213334),(1475,10330361346455935041553),(1476,1017933926738911410),(1477,945824577910286286126261583916),(1478,127008694296791),(1479,118210788761747),(1480,130857722839121),(1481,31133566412661804285370376),(1482,846777897297813668),(1483,1040433780048076967),(1484,1819524075560099884),(1485,1121496924677243028),(1486,1783483730447679532),(1487,114861087508179586827198532),(1488,851279847053607069),(1489,117107921592453),(1490,141303955308668),(1491,140202431103133),(1492,1261083214357930004),(1493,2531609),(1494,846811137941312940441556729943),(1495,10957834409676634619940),(1496,828761849185280148),(1497,11363577184513824161817),(1498,1121499673590669476),(1499,154485544845344),(1500,9224227824150620029085),(1501,1121500773102297238),(1502,1139536614974202029),(1503,1531332180906229780),(1504,1720444882952634419),(1505,15237582613717973393446),(1506,18740379517029239962648584),(1507,26297272829385728552280084),(1508,1265558230038773780),(1509,27917680672),(1510,1134992876326625365),(1511,26297272838392927807021076),(1512,103366442524835),(1513,118854636663162253121731854344),(1514,1148555359906676919),(1515,13154525320),(1516,118210789040275),(1517,21476401184),(1518,959382182505652371),(1519,3449113),(1520,2629913),(1521,1139548711078707404),(1522,1126026365982359730),(1523,1153061709319823535),(1524,12618144956902162473030),(1525,16020111946448387969286152),(1526,1153061709118447806),(1527,1153061709319749822),(1528,2072825),(1529,14295908373),(1530,74960337620641672521244806),(1531,16711606453),(1532,923346788416626824),(1533,314470321470415540720478142508),(1534,1031448573777313925),(1535,1540278906014556182),(1536,216190375977730056),(1537,108211478896886720403791879),(1538,1071983720276615343),(1539,6789217068524942598277),(1540,1153045214095081632),(1541,828750302635278469),(1542,5132063717201039497064205966041110),(1543,855785096552529943),(1544,1040432681274720431),(1545,846777897163235461),(1546,1153060609606852796),(1547,127008760733831),(1548,1153061708313157822),(1549,1022418282630906004),(1551,1013430327111630998),(1552,8191210148874247389329),(1553,936845490254913671),(1554,8449437547608159715461),(1555,1076461478293684399),(1556,828762948898250902),(1557,4685968442362444513312),(1558,626473526762809314453939830934),(1559,13208364209916567396390),(1560,127007552766087),(1561,8301827554674377588872),(1562,6936718953624775065733),(1563,1071978770998018193),(1564,118211594346631),(1565,6494006103054195196039),(1566,954848893111279751),(1567,13208364209366676987945),(1568,130857387729094),(1569,959382179284066437),(1570,4686036011753105244222),(1571,1720444885033402430),(1572,14647012062339038109700),(1573,9445881505702812680354),(1574,140200014946457),(1575,9445881505701738938530),(1576,125355601207437),(1577,16711606441),(1578,10330320812410021150725),(1579,1026937276561793160),(1580,25994340335139282386731012),(1581,136354475253845),(1582,12839492371139302924316),(1583,15975263196342934249477),(1584,139102919516317),(1585,118209647976595),(1586,828758550046113927),(1587,1396163717401862163),(1588,1396149973036507155),(1589,9408956492909435797708),(1590,140754468438203),(1591,1022435323047624836),(1592,1026918033095172228),(1593,117112082702493),(1594,127008492937429),(1595,108202698242201285109932073),(1596,7563957791726800871560),(1597,136354408882380),(1598,1117010919182401686),(1599,1445673074249859080),(1600,981897982156251301),(1601,1144034165945630846),(1602,7674638256169058181253),(1603,6383334645811997974663),(1604,76774722469722402436710526),(1605,14899929223),(1606,117112082702483),(1607,1720506457818873950),(1608,13023973324872827199510),(1609,25503432811),(1610,118211393142934),(1611,9335115446478148223133),(1612,14430150804),(1613,118211795656861),(1614,136353871487108),(1615,9445872503451897266338),(1616,1720444884831576111),(1617,74960337607122626161082516),(1618,37480722203628425615786028),(1619,4575283472122610466865),(1620,32039854998555396720312336),(1621,127008023117960),(1622,1639378441399271473),(1623,3099395315889445421062),(1624,140204713033950),(1625,1153061709319749815),(1626,1603340298196131876),(1627,1396146124343336982),(1628,1148547662855405744),(1629,1153060606586691772),(1630,10330559509787811454981),(1631,631418941572030871145016434838),(1632,886471457437845056170932953120),(1633,127008761372838),(1634,16644784337),(1635,9445872479811256221844),(1636,210015244607582),(1637,63473212927221098099327446318045315116),(1638,13134550210374361849933),(1639,130857722839185),(1640,130857387704535),(1641,140203236540631),(1642,115465402853049207104331808),(1643,1711436586065633325),(1644,175930383753248),(1645,124826203052176779900239909),(1646,108312969494662),(1647,136348636086288),(1648,10920940888539839766533),(1649,1026940575633997924),(1650,89464348029139843910148101),(1651,127008023158934),(1652,17114833084),(1653,1391629878721429524),(1654,257506036793989633953746812936),(1655,140203236311206),(1656,68916594074378699415814276),(1657,115465402853036562720612384),(1658,968378385771675814),(1659,38387453497858540018556983),(1660,1117016414793998460),(1661,8412404431376664789092),(1662,127008023109777),(1663,8043748802220791185540),(1664,269902968788186869195566759980),(1665,1837529677708247086),(1666,8523395679379461947524),(1667,13288669265),(1668,9334908288592877338781),(1669,125358352138256),(1670,140203236540582),(1671,1153060608197230779),(1672,1819512527466668073),(1673,127008761110703),(1674,140204712566957),(1675,981902380337037398),(1676,136350247657488),(1677,238052790722592),(1678,572024229194088480),(1679,9150521906049991196817),(1680,1116972981131706408),(1681,77380587633839737786450082),(1682,31434358922440823179313160),(1683,8523188488507969568903),(1684,1148548762098712766),(1685,238047824592932),(1686,1148554258851471495),(1687,25703202848),(1688,140754468946125),(1689,1148554809681100897),(1690,9445881514501657575622),(1691,2941239),(1692,9445881505701806047394),(1693,563017030878871584),(1694,122408425186410819356295234),(1695,119688342092277903713206338),(1696,15503843494),(1697,1878047779361161236),(1698,1004420928631717972),(1699,2089209),(1700,1400689310483333182),(1701,1139547608681193629),(1702,1148536114828992693),(1703,1130504673687797908),(1704,8523395679381877997718),(1705,1720444885033402462),(1706,4624854909797813294788254985568404),(1707,7674633752568625479820),(1708,571987392802979862),(1709,7859258840735571787910),(1710,118211795656837),(1711,114362967720069),(1712,13758505093),(1713,13960265861),(1714,14430126287),(1715,954863184950075446),(1716,1026937277233332422),(1717,114362498031751),(1718,118211459817607),(1719,1026937276561686660),(1720,1135023666544517174),(1721,8523413684433464918150),(1722,7564011834922329342097),(1723,13288743047),(1724,936844940499099788),(1725,140754603163823),(1726,1135033556780458069),(1727,64382089111547529435299997),(1728,1396172513025081391),(1729,11437445226701466550279),(1730,13208337187768711651407),(1731,1765480330611507246),(1732,175924880547857),(1733,100616656035892),(1734,140202431144134),(1735,8412683654553561759844),(1736,140203236540614),(1737,9187550532427432124542),(1738,1121527164602957950),(1739,7748752081750438496603893685411872),(1740,1144052860663316671),(1741,959361289905545364),(1742,6308091860250353609142682482032660),(1743,140752589545632),(1744,1720444885033271343),(1745,1035950524204638342),(1746,127008022913171),(1747,828761847977156741),(1748,756688860172288040),(1749,139105000063201),(1750,140754468946149),(1751,125907840303268),(1752,6789226075723727536263),(1753,1134999471583985693),(1754,1540298698834763798),(1755,16980582584),(1756,7932991765588678590617),(1757,17114800312),(1758,7785255666367503343748),(1759,828750302635163783),(1760,101165338599559),(1761,828750302635262087),(1762,62870636653085369849487496),(1763,125909249466541),(1764,1121527164602957921),(1765,129757876101284),(1766,129757876101316),(1767,6457112614906776092808),(1768,824251100920053800),(1769,118211795796118),(1770,7859128219301800099880),(1771,69520245219352135872135336),(1772,855785096552300583),(1773,1121527164602982497),(1774,127008023118020),(1775,14430150852),(1776,15369674962),(1777,1035925232349929606),(1778,140753327890608),(1779,8449437547608159789189),(1780,968391031162069127),(1781,57128128270896396512624776),(1782,140752589668512),(1783,12617964804669589348377),(1784,1126026915805282482),(1785,169328482099220),(1786,1261061223655587860),(1787,136904298971296),(1788,136904298971344),(1789,12655038445049581330454),(1791,187470289715220),(1792,140754602934447),(1793,17181712606),(1794,14295474309),(1795,123709957996689),(1796,123709957603473),(1797,1153045214564450449),(1798,9150598471643313807513),(1799,130857387704527),(1800,140203236540623),(1801,1153061709118496990),(1802,1153061707440578750),(1803,125908377288852),(1804,1387155418031472669),(1805,8449626707038980866180),(1806,127008023019656),(1807,140754602811582),(1808,15101313184),(1809,15101313181),(1810,15101255837),(1811,13134550210372281212969),(1812,720660063086346373),(1813,17114833071),(1814,257522057164172478927826354196),(1815,118211594543254),(1816,84122707067025),(1817,26297272838392927807053849),(1818,4501446951832146821140),(1819,1148557009912316094),(1820,761199607497687089),(1821,279253416822439958),(1822,1441205211233591313),(1823,127008023093384),(1825,1139536614907093149),(1826,1720444884832075831),(1827,1950087779065298964),(1828,17114800353),(1829,1153061707440586897),(1830,122060220809351),(1831,122060220833927),(1832,761199607497760904),(1833,1040455773166420136),(1834,2040033),(1835,139103590695076),(1836,118211594215559),(1837,140752589668509),(1838,1720497661725876279),(1839,1396185707164614678),(1840,1396185707164639254),(1841,564564738251436910443236638852),(1842,633901773896640338319736512693),(1843,140752589553871),(1844,1616862088905768998),(1845,15053020599039514230850),(1846,14430150861),(1847,118211795460249),(1848,13893140616),(1849,569521334739154296395780898948),(1850,120410818699412),(1851,14430101639),(1852,720660063086346375),(1853,15385134050509878386741),(1854,175926021431321),(1855,15101255815),(1856,123709957972128),(1857,125908376821907),(1858,15369674900),(1859,968373436022988947),(1860,14295400595),(1861,9445804952206936891567),(1862,125909182128261),(1863,127008962543780),(1864,1261023840260243476),(1865,123709018464416),(1866,3136315825087020679188),(1867,1400686560898859058),(1868,130857387614374),(1869,123709957996701),(1870,125908377272518),(1871,11437553330685045284889),(1872,15237433991081509568534),(1873,1040457422433861800),(1874,175928370511901),(1875,15369691349),(1876,824256599484973119),(1877,122060489285782),(1878,8449559153044570308740),(1879,15101100168),(1880,140752589160593),(1881,8523224525001905701000),(1882,828750302635278471),(1883,828762947488784519),(1884,8301863581822666064020),(1885,1148518522240155798),(1886,139103590686908),(1887,17114833125),(1888,8523224525002509721750),(1889,7859141737249454194841),(1890,1013411083510292628),(1891,7932928714642126086279),(1892,1022418282765140118),(1893,169336803598356),(1894,828755250907390102),(1895,138004548853956),(1896,846777347407683732),(1897,959381083127947397),(1898,84628017489329076144701465),(1899,1265563178176782358),(1900,981901280825409620),(1901,9408654726442077364369),(1902,28412966877236173258014740),(1903,140754468380845),(1904,4686035998005652766758),(1905,55617266207344130883035289),(1907,77380587570814081209483421),(1908,1040432680737775752),(1909,1076486769141743812),(1910,12617996332616565071891),(1911,8707894651362471149736),(1912,71335072983966311997833381),(1913,828758550046343304),(1914,140754199961769),(1915,8301796027828255506580),(1916,981897982155882520),(1917,959366236768223379),(1918,77380661434355418943291554),(1919,15237433991081979469849),(1920,122060220457095),(1921,9445872513896787853474),(1922,6789122479188201341073),(1923,1468229559052197894),(1924,115465033918153988346667030),(1925,139105000005857),(1926,136904298651829),(1927,2535563669437339004807910449528836),(1928,101717107875892),(1929,828762948495523990),(1930,8301827550826086908040),(1931,10330361346455935025169),(1932,1396163716931960851),(1933,1116994424628510761),(1934,5132063705111781548614792669036566),(1935,125908377297060),(1936,7932928713543084351635),(1937,130857387729111),(1938,1400689311288770615),(1939,1130525566690705558),(1940,140204444491960),(1941,14093884498193632993367),(1942,7010555477762455486575),(1943,4686035998005652791334),(1944,1153045214564819104),(1945,1153061707440578720),(1946,127008694263955),(1947,1720444884026613847),(1948,30830486412040401280090116),(1949,2576128491667288936085707345477676),(1950,1387155418434150425),(1951,1013429776952729733),(1952,140204712927415),(1953,124808865546388),(1954,1157562007659970644),(1955,139104932520105),(1956,1116979029519540358),(1957,117111277027461),(1958,8276094660117651752209828521984032),(1959,252559716987521837668862312452),(1960,12876304794493026664514),(1961,2150158271677774314969489413120046),(1962,3136225744847934586905),(1963,9187550532426694041783),(1964,76775497444674020832575662),(1965,42041622480885498386091249169985675414),(1966,130855843766437),(1967,14093884489946423287870),(1968,28412966877248818111520788),(1969,28412966877248818111553561),(1970,1008926177124515936),(1971,140754468847821),(1972,262470492037476332790507159556),(1973,14905446627756126642217),(1974,1022632168259496368033604354070),(1975,122060220588179),(1976,11363649242107862130708),(1977,828759099802173573),(1978,140754468831411),(1979,5132011709816189475976326193266836),(1980,824258249356419222),(1981,103915929854108),(1982,119687567288493311217205314),(1984,75262642858011976906588310),(1985,14295441541),(1986,936857587298771077),(1987,11437373172956055117849),(1988,262474119257666047147430658054),(1989,828750302635253896),(1990,11437445230550093045801),(1991,1337624618357661737),(1992,3800484172986658979881),(1993,136349911621717),(1994,7859141725702904152197),(1995,130857387212871),(1996,15237433991081509568537),(1997,55616823422432118175875205),(1998,119989097627488584571437060),(1999,96725502829749450922336293),(2000,15385134050510213890067),(2001,55616491367525793297137797),(2002,12617996332616565317651),(2003,1013411083510292616),(2004,76774980796214072717869191),(2005,7342691439533838475398),(2006,4685909891719534927894),(2007,1013411083510423705),(2008,623978001639660807331530440857),(2009,20737146928),(2010,7859141721854412128389),(2011,7748456756011550802067),(2012,7140101486756447433685257303564308),(2013,4685968444013389733913),(2014,2096708327793159494998872281430406908870143827015645691910),(2015,707149264204210309),(2016,8296352310013454361379438493581316),(2017,1396207702229049397),(2018,38387896242242555199545369),(2019,115465033918169381509677135),(2020,1148554259388285132),(2021,53803323994527483543601180),(2022,3689691126247949647876),(2023,6896266878942124250284575321800708),(2024,465562775817001839479646700767038520082452),(2025,17114603677),(2026,1387164214124421140),(2027,1010197460063806521014512951362),(2028,1387164214124453908),(2029,16980385952),(2030,16980385945),(2031,140202833854624),(2032,1153060608197394608),(2033,1139511323186667673),(2034,1022421581300023446),(2035,262472607915924082622751358980),(2036,1040455772025577607),(2037,227056332455986),(2038,1387137825308483604),(2039,8276168942867201469388755357417534),(2040,1992356458997481521156),(2041,7305658333200229924999),(2042,12986944728737727963168),(2043,140752589136025),(2044,14610384314611207356482),(2045,139103590449316),(2046,139103321694361),(2047,76473302878739515617616004),(2048,855785096552431751),(2049,14905446627756328017964),(2050,981897982156128310),(2051,139104999669933),(2052,1135026966690889852),(2053,1144038015041675390),(2054,140752589668505),(2055,123708212846745),(2056,1153061707440324783),(2057,125909249400996),(2058,125909249401001),(2059,125907236135081),(2060,981897982156013608),(2061,9445881521098122952866),(2062,13134568226422474448932),(2063,1148522920823586978),(2064,6715425574331791884309),(2065,7261830578286269596025549368918039),(2066,59243416400319521383055493),(2067,8701468188776658409987367395074069),(2068,8264952076524132671509),(2069,702640708921819161),(2070,101167217795220),(2071,13134550211474074664996),(2072,88520954478620),(2073,88520953921552),(2074,1873531533537984534),(2075,1148519072331612183),(2076,38085775481313039399632962),(2077,10330320810210796642311),(2078,8264848494286016135264),(2079,102266461036706),(2080,136904298651817),(2081,1031427681043259561),(2082,105015642783906),(2083,9335065912380409225364),(2084,9445872513897727434914),(2086,5131957236223072967631589717713032),(2087,9408978989464277033096),(2088,631425891382860636270382727304),(2089,6678405983748827086872),(2090,1117016417613070540),(2091,56494218272293881969218881507607855110),(2092,1387164214124494893),(2093,9445881513402145546409),(2094,8523287575947384266902),(2095,4685909891720541560854),(2096,855785096552456327),(2097,9408979024649185402965),(2098,3210116312180875042841),(2099,626454788412605287701530558614),(2100,1008906931979452512),(2102,15385052988466640101453),(2103,1387168612171005997),(2104,549700692219197857197966205078),(2105,123707340431513),(2106,14094753694022032146479),(2107,140754468774084),(2108,77380587521260192999424157),(2109,6789226077373598998676),(2110,136351724003460),(2112,1116978479696093205),(2114,307041169819174324852394311708),(2115,56826302738953897734586516),(2116,136349911851093),(2117,136349710737540),(2118,55617266207346879662104724),(2119,4560861745735998718636756830341932207633907716),(2120,255044968012293734397450125334),(2121,9297974251003831173244),(2122,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753081,get4 s2753081 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753081 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bc847804716b9 0xb0c39d81ef1c66 0x10cc21a851f091a 0x60a037c14d0a06) (w 0x165c4da42c39412 0x165e07783af1352 0x195e4d48fd32111 0x4042332c3af13a6)) (q (w 0x29ac1ec8b29207e 0x1c2c482866513a2 0x165c1d789d31352 0x19962b6859781de) (w 0x274c332906313a1 0x22cc0a6859720be 0xebc4aa828914be 0x42222cbcd8b01de))) (q (q (w 0xebc27c85851d36 0x3942332c3af1352 0x1ce6144888f19be 0x2dc23b6c613137d) (w 0x22cc844866506da 0x19961d789a912aa 0x1992535cbb70309 0x390c4e846658ada)) (q (w 0x3c7475e4afb9352 0x53457d88d503de 0x2bee4e889a91166 0x2d763278f97137d) (w 0x274c360870517d9 0x26a457d83ef07ee 0x19944e88c0d13a2 0x2554459814d0b2e)))) (q (q (q (w 0x3bc52f8d8b075e 0x1745e245978512 0x2bee6a389408ccb 0x24fc5b8c70f0d4d) (w 0x22fc1018df6976f 0x25041b685850af6 0x2edc49e89351c92 0x3bc4958a5f113a)) (q (w 0x24f449a82891b16 0x291449f4bb78b2e 0x2edc82f89410ada 0x3bc52f889d029a) (w 0x24f46c5892b0512 0x34e462740ef8b2e 0x208c43586ea8b2f 0x194429887f11692))) (q (q (w 0x25d2375c4530b26 0x164c0374bb78242 0x7bc7b190650ace 0xdfc4a18cf911aa) (w 0x1be1fb88b31352 0x2fb631f843d0be9 0x16962cd85a510b5 0x5e2606c5b71f91)) (q (w 0x17aa60ec2d9172e 0x20543d4852106c2 0x8dc55545eb94a2 0x164c7e089069a73) (w 0x8dc66d89e30692 0x2ab43f287ed0fc2 0x1acc28185eb0a42 0x34823f2c1110b9e))))) (q (q (q (q (w 0x114406f847f010e 0x25cc14485351f82 0x17943694cdb9166 0x1cc44fe85e586d6) (w 0x25ba6c5c7f50fda 0x10d46c589e319b6 0x15dc2b287e50862 0x25cc28188b30222)) (q (w 0x422a3f2c6b301de 0x403c5188197006a 0x336e3f2808f040e 0x26cc4b7c96f1649) (w 0x15dc5568565046e 0x1d1c51888b30222 0x140c2f587ed103e 0x274c35980ef12e6))) (q (q (w 0x25ba2f5c1430b9e 0x52c4d98d8b0aca 0x10cc80788b30222 0x336c2f58431086a) (w 0x1acc4b980ef0a06 0xd421545eb93a6 0x29b480781971f16 0x3e2201ac08f040e)) (q (w 0x278c29a85930082 0x140c3a987ed0306 0x27f42f28ad08e8f 0x15dc2b28747153e) (w 0xd445985e58222 0xd6359890512e6 0x2ac41ab903f1ee5 0x255413a905d1d82)))) (q (q (q (w 0x50c51888b3029a 0x17ac4df88ef006a 0x26d448280ef06be 0x17ae385803593a6) (w 0x21443a3c3f920e9 0x1cc41b58fd9046e 0x23be3d988670fd2 0xfdc2288729070d)) (q (w 0x25be5508a6d068a 0x25bc45987e50bc9 0x1acc07789730a06 0x10c407c8e948bcb) (w 0x403c1068ae9068a 0x2b4447747e59542 0x114423c48ef8a42 0x26cc24685930a62))) (q (q (w 0x23bc21884351b16 0x4440a585770aca 0x17940a187e51166 0x25cc281857b11aa) (w 0x13e438589d30d66 0x17ae4da85eb01de 0x834580908b0329 0xd0c81b496f811e)) (q (w 0x17ac4e84a6d92aa 0x2c0622885308bd7 0x11fc24184c508e1 0x37f6327861299b7) (w 0x17d22f5c7130bd5 0x91422282bd0cf6 0x7dc4474e33810e 0xc9419f8aed1c83)))))) (q (q (q (q (q (w 0x1ec558847095db 0x216c21e8eaf08f2 0x41f42e2859d0b4e 0x235410184f91c66) (w 0x24142f5852d0af6 0x1c2c4e94ab193a2 0x3b060ce89749ca3 0x10f45f682af1d5d)) (q (w 0x17142ce85a710b6 0xd92772c4f90406 0x3b9446a4f1d941a 0x27442f58ab10af6) (w 0x1eec39887649563 0x174460182148ecb 0x208c5a4878906ca 0x2a7c7eb87a90aee))) (q (q (w 0x1e8c3d285930b22 0xfdc1c389650f3e 0x17461a285030d66 0x25cc2eb81431ca2) (w 0x274455880ef12aa 0x1f944b74c038bd6 0x140c2e8814d1166 0x15ec46a89730bae)) (q (w 0x274455880ef12aa 0x3f422f5cc030bd6 0x1e644fa87590fce 0x17ac72847e58f22) (w 0x25be2bd88c08bd7 0x17aa558d0451f01 0x3acc66d45eb8e26 0x21d40b28245088a)))) (q (q (q (w 0x2352601c08f074e 0x336e07c81151dee 0x1f3a71cc2551c71 0x316c4e847cf82be) (w 0x17743694e518bd6 0x2a7c4fe87a906c6 0x3ace57e8e508bbb 0x3942412c825185d)) (q (w 0x12f481c4e5198a6 0x278c6f783f71dcb 0x1e444fb89f51f0e 0x39444a5814d13e2) (w 0x17ac28189631152 0x3bde2b68eb301de 0x1d4452889f51f79 0x8d402e81870ea6))) (q (q (w 0x140c2af82890ad6 0x4442c68edd0296 0x181211ac1fb01de 0x3f64542452f8a5e) (w 0x3d8e1f883f5153e 0x27ec3a984a3097a 0x3b545e38bcf1ec2 0x25dc7288957029a)) (q (w 0x3bc088855f136e 0x26ac75988b503f6 0xa1a7bfc5eb1dee 0x1d944364287861e) (w 0x5ac0b887d88ecb 0x15ac0128b2c9f03 0x157c3f2858b14fe 0x1f960a68edd178e))))) (q (q (q (q (w 0x3acc45a811103f6 0x26ac4bb8e5112ae 0x3bc7bf85d71dee 0x159454245eb8bd6) (w 0x1c8431c4e518aee 0xe1c2ee879e8e43 0xd1435985030ba2 0x17ac53e45d187ee)) (q (w 0x15ec46a820d0bbb 0x3ace45989a913a2 0x216a5c2c4051709 0x15b47594ef789ce) (w 0x9c7204eb393a2 0x77483e8edd15da 0x4112576c5850286 0xac41cf8de50c8e))) (q (q (w 0x9d443f847f0d42 0x2c9429889bf08a2 0x23bc2188d8b086a 0x175c01a85e50296) (w 0x15dc359890512e6 0x169c2ce885b0aca 0x16141b6895515da 0x235410184f91bda)) (q (w 0x4444e985030af6 0xa8c1ce403581de 0x405c6f29045055a 0x26d421e8bed0c7e) (w 0x216c4aa8aed006a 0x16142ce85a706da 0x80c48284f91bda 0x4444e9857b11aa)))) (q (q (q (w 0x101c1cf403581de 0xab67e988d48547 0x17ac4d486570069 0x27442b68eb313a2) (w 0xac62778688806b 0x3bd22f2cc7f082d 0x2dda32bc0350bd6 0x5342e8487f8766)) (q (w 0x37bc77289e28ba3 0x2252576c79113ea 0xd443f82030af6 0x174446c4d8b8bba) (w 0x195c4a1896f0af6 0x177410180ef1b16 0x11f22eec0351c92 0x13fc218805d08a2))) (q (q (w 0x224429081831bde 0x7dc52887591692 0x3e1c4fd879f0f4a 0x3bd44ab814d07ee) (w 0x4442f5850313aa 0x3bc01a887f116a 0x362e54f8e1892df 0x80c0c088d70ea6)) (q (w 0xd140a68ded03da 0x4442d48ef512ae 0x17744b7887f116a 0x177601a85eb01de) (w 0x2bb24b7c1a10375 0x22a2576c14d0a06 0xd42f5879d0ada 0x174457689f09c83))))))) (q (q (q (q (q (q (w 0x3bc720856d1296 0x174632b89430bba 0xd42f5879d1169 0x161c7b14aed8ba2) (w 0x27ec3a98433097a 0x3b545e38bcf1ec2 0x25dc32b8957029a 0x2bb40fd80ef0222)) (q (w 0x195e2ee85d11356 0x195c77a87e512ad 0x25dc576811103f6 0x3bc2ee85d11356) (w 0x3da201ac0350bd6 0x37f22e8c45708a6 0x362c3cf45dd88a2 0x422c095838711aa))) (q (q (w 0x81c518855b0286 0x3ebc4aa834507ee 0x2a444ba45eb81de 0x7fc10e8f9b023e) (w 0x15bc46a865782c2 0x2a462f587e59352 0x16423e819f1cc5 0xae41ed867d207e)) (q (w 0x3f0a576cef3057a 0xcec3c882bb13ee 0x2bb4113825306ce 0x3e6c07c811f12ea) (w 0x417c0a181ff043a 0x23545488955068a 0x3bc1af851d0ade 0x175c0478905006a)))) (q (q (q (w 0x23522f5c5eb1352 0x422c70c855b0256 0xe1c3cf8a9f040e 0x300c4aa834507ee) (w 0x156e518852d0286 0x38cc43a905f12a9 0x28c62ad81431352 0xd9c7e780250a41)) (q (w 0x1db2548ca9f14a2 0x954228864f0bfe 0xe143b6cbe90dd2 0x2a443cf87ed10ce) (w 0x53c0ff821d01f2 0xd141fb905f02a2 0x15bc46a87e512aa 0x26a42c689730a06))) (q (q (w 0x26d451889b50ab6 0xd922adc0ef0bd6 0x1eac1f8838d042a 0x41b43d4848d0f0e) (w 0xd43678503153e 0x40d42e780ef068a 0xd921c6c0ef068a 0x3bc2f5c345153e)) (q (w 0x1eae38189d28f53 0x156e45980350ab6 0x2d72518cdfd137d 0x26a2576c6e904aa) (w 0x300e01a8b5d8e22 0x1c9469cc4351a71 0x16343d54d8b842a 0x10523d5cc03006a))))) (q (q (q (q (w 0x3d3c43682ff0f76 0x2d5c73586eb04d2 0x8541fb82890a06 0x417c0a8871b0ed2) (w 0x37f60778105022e 0x21b45f4856b1fdd 0x37f43d287a71692 0x417c0a8821507ee)) (q (w 0x1c0c4e98dfd81de 0x2a846018973006a 0x38ce3d5855b1166 0x9a2451c8a313c5) (w 0x28645f486e90bfe 0x2d5c3b4826993ea 0x1f8411b87a70e36 0x140c2908aab0fd2))) (q (q (w 0x417c0a7815107ee 0x89c0fe87389c83 0x195417f83671856 0x9541348f4f0f22) (w 0xfdc1a2828916ae 0x9a64b9871b0ed2 0x1bac13485eb0f3d 0x10cc1fb8503091a)) (q (w 0x3bc72084350e4a 0x53c4b981510512 0x2d5a134c55f20be 0x1e7c3f688670eda) (w 0x1c0c4e983f70bd6 0x2a840778c03006a 0x38cc3d5855b1166 0x148421a82a08ab7)))) (q (q (q (w 0x1af415046eb8a06 0x44437587e90e62 0x2fa42288fb88d7b 0x1e644fa87591012) (w 0x148421889ef0f22 0xd438189d30a06 0x1eac601811103f6 0x2fa239cc0ef0ab6)) (q (w 0x27d4402876d9fea 0x1af439c87e114a2 0x1c0c76e89d312e6 0x300c0fd87ab006a) (w 0x1ce6077855b0222 0xfbc719cd2f1781 0x8d44df8275073e 0x3b740a187390686))) (q (q (w 0xd4367870313a6 0x7ec7b0895512e6 0x156c08887ab1806 0x7ec76e473981de) (w 0x11446834e638222 0x61c5f485c100ba 0x29443ad89f5100a 0x1202683c7e90fc2)) (q (w 0x170402e84d91602 0x1d6c4fa8805030e 0x140c3f487e114a2 0x51c3df4b018222) (w 0x236c2e04eb38296 0x1d6c4fa880d0a62 0x140c75981870ea2 0x1484251843112e6)))))) (q (q (q (q (q (w 0x140c08881fb1602 0x300c39c88db9cc6 0x156e077855b0f56 0x26a42c288b3201a) (w 0x99422b87188e73 0x2c0670989be8f57 0x140c73582150f56 0x25541a286c112e6)) (q (w 0x3bc2ad80351966 0x16142c689d30b16 0xe1c1f78bee9807 0x140c29087e90f4e) (w 0x16146598955068a 0x156c2c689d3006a 0x39434b4e6381de 0xfc45c086bf0336))) (q (q (w 0x140c2e7838d0f56 0x3bc1a280350d9e 0x1e243c387611602 0x398c21984351efa) (w 0x162c4b9856f1806 0x32cc4aa86c10b0e 0x156c01a858d13a6 0x25cc73540e58b0a)) (q (w 0x3940a8814f1b16 0x162c4e98cb312aa 0x140c2c287390b1a 0x156c4b9803501de) (w 0x25545508fae81cb 0x278c3fa87a71cc2 0x26a20cdc0ef13a6 0x16a4806438d8fe6)))) (q (q (q (w 0x22cc2ad819b0d7f 0x336a0cdc9a901ca 0x22cc4d4819b0286 0x167442d473981de) (w 0xe3472d87619b3e 0x1e1e4d488b3040e 0x28643928fef16bd 0x1e44219843513ea)) (q (w 0x1e1c46a8e191d2a 0xd141fb8151029e 0x140c4e9907312aa 0x22cc2ad897301de) (w 0x1ce40cd89a901ca 0x1ce67a089a88337 0x22cc2ad86bf0335 0x7fc46a419b9352))) (q (q (w 0x2a8432b46bf8ade 0x1e9c730878792aa 0x278c2b787f511aa 0x4142580c0ef13a6) (w 0xe9c482808f02c2 0x26fa601c0351602 0x45c39187ab11c6 0xd144b98503020a)) (q (w 0x1cc482c878306ca 0x1fd41f783f107ea 0x25541a289e31146 0xd40778b011806) (w 0x228e0cd80e51166 0x1afc10e8dfd1541 0x274c0a1897301f2 0x195c13489549603))))) (q (q (q (q (w 0x300e4e9856f11aa 0x2c044e982691541 0x179a134cb011806 0x1e4440990590c76) (w 0x179e1a285cf0ffe 0x196c31dcf671819 0x179a580c6c11c26 0x140c2b5855f0a3e)) (q (w 0x45c08280350d9e 0xd458089bf01de 0x179e41b855b12e6 0x9a2601c3f12005) (w 0x2a840a882150bce 0x25cc07c8143043a 0x45446a81ff01de 0x23c82745e781de))) (q (q (w 0x24144aa8aa10552 0x336e4eb8e6a8553 0x2c044df87a90fda 0x5440a78d390e4a) (w 0xd407785030552 0x9a40a1855b12e6 0x3940cd88a30bce 0x403445940e59166)) (q (w 0x1a6472b419b9352 0xe343b042699e16 0x26a445982070336 0x1bea154c55b0337) (w 0x241436d83db081a 0x15bc46a838d8d82 0x156c01a858d13a6 0x8722f3c2a90b0a)))) (q (q (q (w 0x1e1c46a421d8d7e 0x1afe45982a90ade 0x36b4358876514cd 0xa243b0c3f7068a) (w 0x26d42ad8973006a 0x53c0a885e701ca 0x1afc15480ef20be 0x1b5c3248c0c8bcf)) (q (w 0x179c4e986c1071a 0x156c01a856f11aa 0x39615480e5136a 0x167442d90791545) (w 0x80c4828b671bda 0x26a42ad80350553 0x2e6420c8784871b 0x2a7c3dc8fd91e7a))) (q (q (w 0x7bc08887530eb2 0x61c03289b28833 0x12343c484190302 0x164c0f781110af2) (w 0x82470545e78b22 0x25cc2c285e7111e 0x9d41cf45e791aa 0x2b6433790450d7f)) (q (w 0x1b7c7ba8f7b1ece 0x167442d84f30c86 0x3d044828ded16ce 0x10640328b448ecb) (w 0x15e424687891366 0x14f41cf441983de 0xf941ab83c903d6 0xf2682286c30db6)))))))) (q (q (q (q (q (q (q (w 0x3dd419a86bf0cdd 0xf963218f670436 0xf9442d859d0791 0x13e456c90451e82) (w 0x2e6420943c9920a 0xf2425a841887cb 0x1d94104888f0ace 0x274c2f38edd0286)) (q (w 0x25cc01a835f1e82 0x3bc4d481110ab6 0x3941c688d503de 0xd5c0bc82d88793) (w 0x1afe822839f0d42 0x9d435f86451dcd 0x3b740a18235137e 0x25cc01a86cf0b1a))) (q (q (w 0x3bc088855b120a 0x3944aa83c903f6 0x32cc50a8c0c846b 0x156c01a823513a6) (w 0x25541e48f9312aa 0x139c2798c80846b 0x9a447390770d86 0x415c1b543c99e16)) (q (w 0x1e1e54f8a5115a2 0x26d42ad835f0791 0x8d41c689a9006a 0x3b3c36b438d81de) (w 0x274a3d4c649087a 0x236c2c2858d1966 0xd44aa8235071a 0x8d607780e50ab6)))) (q (q (q (w 0x2f3c2a484bd2109 0x13840fb885b178e 0x382c2e4888f09da 0x6b44b986cf0b0a) (w 0x27c21c6c9a90406 0x5344f187f50e62 0x38645d58ed489db 0xe32451c34503de)) (q (w 0x228c46a84ed0222 0x1d4c54f89f0871b 0x5341c688e79bea 0x4442ad8035046a) (w 0x350a072c0ef01ca 0x8d60c08753210a 0x156e072870d0069 0x1e748148e5b1129))) (q (q (w 0x3941af85850b1a 0x3bc08a81110ab6 0x2f1e1d98db696cf 0x22545e7c20314f9) (w 0xd41af8bc72052 0x454088855b01ca 0x1e740724d4381de 0x37f444f4d8b8ab6)) (q (w 0x39401a8d8b1e8e 0x2d9c07781111142 0x156c35340359a86 0x34e47f340ef81ca) (w 0x417c0a781510a06 0x2d9e1ed86da8ab7 0x350e44c86c11af6 0x2d9e44c86c116cd))))) (q (q (q (q (w 0x16bc2db87a91df1 0x1ea65b3840d1c6e 0x236427685851cb5 0x44447344ed9146) (w 0x13b44d648e7829a 0x87c72b44ed91ce 0x323e6478dc896cf 0x14ca6c5cac90a09)) (q (w 0x5443d54b7996f2 0x367e1a28dfe8f57 0x37f616c866b1df1 0xf326ffc3f71f19) (w 0x382e33584d109aa 0x206c40987791b15 0xd142e7822f0bd2 0xc264fb83089b17))) (q (q (w 0x1b0437c84d117dd 0x2e1e0fc8b869c33 0x3c5a71bca9f1fa9 0x1a4c5564e6383f2) (w 0x2a7c1178a7e9d2b 0xd141c4879f1b3a 0x6744f24a7f829a 0x3b563278dc89d67)) (q (w 0x1fd4772c73106d5 0x16442464f0b93c6 0x29fe0888a7e9ec3 0x1afa5dccbb905b1) (w 0x178c2904f6384f6 0x315c23389749ecf 0x62e0c5812b023e 0x17ca05bc0b705b1)))) (q (q (q (w 0x96c5bc4f75986a 0x2147d1425b82a2 0xe6413f835912ea 0x4ac7ba4f7f873a) (w 0x3ffc2f94f75888a 0x3c144474f978bde 0x1e44ba4f9b81f2 0x111412585f29f47)) (q (w 0x3ef602a86109f5f 0x183a560c08f1581 0x91474746698cd2 0x254c2824fc1888a) (w 0x1e8c40a87751046 0xd1411785cf0f3e 0xe7c13d8bb892a7 0x216c2728d1e9773))) (q (q (w 0x70c0d0819d0136 0x97453f4fc3837a 0x3f2627c8fe094ff 0xdaa7e7cbab06d5) (w 0x1fb43988ad10bc6 0x191482d4fd18fea 0xb645cb86689faf 0x2cde21e8b368cd3)) (q (w 0x327a5cbcfef1665 0x2414361885b08be 0x31b663682d8993f 0x1a9c5518c9f0db5) (w 0x3f8632d8efc993f 0x1b7c7ffc64505b1 0x1b6c34c86c51a26 0x403620282d8a007)))))) (q (q (q (q (q (w 0x26d2695cd2b0fe9 0x3fd4375500f8d4e 0x20245998cc91172 0x1e644fa8a190fce) (w 0x4441b58edd0f22 0x7ec2c68503045e 0x161472d85e68dd7 0x1bac4d4848b0a62)) (q (w 0x10d42198b0113a6 0x1d643f385210862 0xdac3c8879913ea 0x17dc36785030222) (w 0x122e1178973138a 0x22e632282e90d01 0xf6c1f181611ec5 0x396e482856f11aa))) (q (q (w 0x13f47b1c33716c5 0x2c540fe888f0116 0xf6c0ff834507ee 0x15bc72d88d512aa) (w 0x22cc58089d30336 0x241449e822f0916 0x122e64f900f0d4e 0xe3c16c86c51771)) (q (w 0x58482286bf04f6 0x22cc2b788d5120a 0x26a438189d30dd6 0x2ee638689b50e22) (w 0x5840ff90451efd 0x15bc46a8bb9120a 0x1c0c4e986eb1166 0x1c344da87111352)))) (q (q (q (w 0x68404f885a9773 0x70a64fc1bd0386 0x138c32e868305d6 0x235432281ff193e) (w 0x3dfe37588b30ade 0x119c13f8ec90c21 0x62c0958f4910ea 0x235428e8bb91efe)) (q (w 0x274c37588b30ade 0x26d438889a90e06 0x28645cb418b8e1a 0xd9c392879113ea) (w 0x53c1a285031a72 0x2e5e2c683f712ca 0x6745dcc0851f45 0x2e5c07c81bd031a))) (q (q (w 0x96c0a1856b03fe 0xedc1a283f712ca 0x2714281818b12aa 0x23542c6822f12e6) (w 0x274c37588b30ade 0x26d438889a90e06 0x62e245870d127a 0x15ac0fe8f9b172d)) (q (w 0x7fc12d8b150286 0xedc1a283f712ca 0x22cc0c58e5b12aa 0x16342b788d50dd6) (w 0x26d44d489d3045e 0x1c0c4e28973127a 0x140c245870d0e22 0x122e3818b008317))))) (q (q (q (q (w 0x1a02580c65d1c1d 0xc6c5b04e0f861e 0x2d8616c9045073e 0xfdc30b89531f19) (w 0x292e5258f8c9cb7 0xf6c1f186631df9 0x3bf630b901c9d93 0x15ac2af85d11665)) (q (w 0x45c281881313ea 0xc6c7074f7f820a 0x1fc44118cc09c1f 0xc59287d51006) (w 0x2ab2001c5031702 0x15ac0018231086a 0x3b742af814b028e 0xe2e786170a06))) (q (q (w 0x2bfa3f8cab71781 0x32ca719c3f71c66 0x1c0c5518f9b981a 0x3b247c94fa397e2) (w 0x1c0c5f889051f46 0x1ce65f889d30e72 0x2352772cee51035 0x44408a88b31fee)) (q (w 0x3fd671b87ec9f47 0x24ec20e81fd00d9 0x39ac6528ca70e76 0x1ecc71a8efd0d72) (w 0x2a7c1a487751032 0x1141b581530f2e 0x1b3c7fa8b3313ae 0x8bc5568433086a)))) (q (q (q (w 0x1bac30b85cf0a06 0x1b62c6822f1e16 0x1b47bf851f1681 0x271438889a900db) (w 0x1b20a9c61712e6 0x1b630b8973138a 0xb6c14d90451bb1 0x26cc41b84a5195a)) (q (w 0x129630b822f0286 0x161428fc1ed1bd9 0xef425289e30302 0x24144b986cf02f6) (w 0x140c5568433086a 0x8bc77e86170b9e 0x20643ac819b127a 0x1e5c3cc89f50eea))) (q (q (w 0x26a4117836b0f22 0xdfc39c815300da 0x24f44da818b137e 0x1b44d48fa317e2) (w 0x24f41bf873902a6 0x62c5f889bf136a 0x1e442af87fe80db 0x34e455583670866)) (q (w 0x41620a9c3450a06 0x45c3cd832b146e 0x274c381819b02a6 0x254c3d58f1916ae) (w 0x255453f834504ba 0x26fc117861700da 0x27144b9893d136a 0x1b6281818b17e2))))))) (q (q (q (q (q (q (w 0xf6a0a9c1ef1195 0x18f43608a611af6 0xe5c0b083bc8317 0x383c3509045073e) (w 0x2a0c1f183db1dde 0x241431e856f11aa 0x3bbc17385f0894b 0x1bae34c8dac85cf)) (q (w 0x18f44d48fc905ce 0xb9e0368bf1094a 0x2a0c1f186eb1ddd 0x228c0cd44a58c7a) (w 0x255425288d50ade 0x2fc449e806d05ce 0x129636186dc85cf 0x193c3f08a190dc5))) (q (q (w 0x17c42188f5d0a42 0x1a643588eef0bde 0x18f42528cc50dba 0x303a375c70313a6) (w 0x5ec0fd8edd077a 0x1a0c0d08cc48e73 0xc3c18c831b14e2 0x22cc0b0839f0e77)) (q (w 0x3bbc35090450e72 0x140c37583e307b6 0x23542c689050c7a 0x26a438189d30ade) (w 0x1e402d46eb8e22 0x6740f484290722 0x279426684d509a2 0x3dd464f81911eba)))) (q (q (q (w 0x241477785ef0be2 0x129466281ff02c2 0xc3c34144d58c7a 0x1e6e34c86dc8e73) (w 0x22cc07c863d09aa 0x1bac2b788d50222 0x135649e87111352 0x3bbc822873b1eed)) (q (w 0x7fc26a83e307b6 0x3e408888b302c2 0x2354482863d0dd6 0x24f438889a90ade) (w 0x177612a85dc89ab 0x3e3459f8aed1665 0x16343cf87ed10ce 0x3e458946eb87ee))) (q (q (w 0x50c0a786eb1522 0x239c82f825b1166 0x13544aa83b7068a 0x274c2c6856f11aa) (w 0xb9c38887031352 0x175c5f88973127a 0x275a036c50300da 0x140c35e83650e5e)) (q (w 0x2fc449242e78222 0xfcc5fd406d80da 0x407a26ac6e70dc6 0x344c16c46bd880a) (w 0x1732375c6990d8a 0x41140f4473ba062 0x1b6c5f383da8fff 0x1a643588c8e906f))))) (q (q (q (q (w 0x28de2708e6693cb 0x1702423d045108d 0x7dc6764a7189b6 0x1fb43fd4a7f80d6) (w 0x1b1432547fb8ee2 0x2aae548879e8c97 0x6123f5c7eb0531 0x5ec1da4aed80c6)) (q (w 0x323e1a38a84981f 0xf6c36d864b0dbd 0x327e13d82a28c97 0x66c7a0838d12a9) (w 0x32964d48705138a 0x2f02653cfb306d5 0x1fc45b24cad9432 0x3d42ac851a8fe3))) (q (q (w 0x2a7c5e0836481eb 0x10543d887b31432 0x2d1c07a83d48a37 0xd445aa455986ae) (w 0x1f3e0b087ce96ab 0x86a5a0c6171681 0x8242c0421b8e22 0x33b61d98ecc8b03)) (q (w 0x3f225b3c22516cd 0x10945494dd98e22 0x46645081189527 0x1efa707c4231e71) (w 0x1c0c50a47bf8846 0x3600680bc9ccf 0x421a05ed02d2119 0x1c0c7644ecd97a2)))) (q (q (q (w 0x2d0e8168b429d93 0x3e22210c4211659 0xe845984b2d8846 0x38361d68e0c9663) (w 0x1742705c6671c15 0x1c0c0c545d18846 0x207630b881c8317 0x33da6c5c6171b15)) (q (w 0x2348264cf787f6 0x350e3818d429e17 0x3fba282c22f0a09 0x8047e14f398846) (w 0x2e2e6648b8a9e83 0x1efa7bac3e1150d 0xebc5bb47bf8082 0x321e1008c869eef))) (q (q (w 0x254a17ac11f05e9 0x332479c49538c2e 0x1ea638087a89e73 0x1a9a592c5031649) (w 0x20ec7814f7f974a 0x1014691483b97de 0x2aee1d88aba97df 0x37da732c63d1cc9)) (q (w 0x170a6fbc1ed0b0a 0x3ce45af4f898b3a 0x53c4fa8a190e4a 0x10544b287b102a2) (w 0x13b44a04fa387ee 0x1b7c3628ffe89db 0x23ba7e1c3db0db6 0xb9c592868f086a)))))) (q (q (q (q (q (w 0x140c2b5855f1fa2 0x16340fd8edd0296 0x178c2428b9685cf 0xdfc4a1855b1c82) (w 0x121682f81510b1a 0x250c144870d0ec1 0xd9a2adc8ab06fe 0x1cc45288a911ece)) (q (w 0x36da2f1c7f50fda 0xea444f4761875e 0x1dd428248ef8766 0x1ec42094b259592) (w 0x2e5e2e886048827 0x1b043818d311f35 0x2fc447389551a63 0x20c4173861c9c83))) (q (q (w 0x148446d84351366 0x274c2c68edd1a0e 0xa244b985031c82 0x7ec5f889c501ca) (w 0x236e04b907c85cf 0x2fc445982e71351 0x3f042f389b485cf 0x50c83e81ef1dba)) (q (w 0x274c15486bf11aa 0x9d427c8ad9120a 0x2714388838d12aa 0x2fc417385bb1166) (w 0x13e456c89051fc2 0x2714388838d12aa 0x2fc417385bb1166 0x223c2b384189c83)))) (q (q (q (w 0x50c22987650412 0x179c7e88edd0a62 0x255407289730a06 0x26fc2dd89c5071a) (w 0x1c4415488d503de 0x2fc449e88b300da 0xe341e489b4871b 0x1b417387110552)) (q (w 0x274a154cbf1127a 0x16ec72082a9194a 0x2fc449e806d05ce 0xb9e34e839e8553) (w 0x1f921c6c59d20a9 0xaa403683a717e2 0xf2603682a920e6 0xa24242848b13a5))) (q (q (w 0x3941e48955127a 0x2fc44d489c500da 0x1c942f18cda8833 0x140c1a287ab1a72) (w 0x140c7e885328acf 0x1d967008fc28bcf 0x39448285e70b0a 0x53c3818bf1138a)) (q (w 0x26fc24289d30ace 0x39414489730832 0x15bc46a89c500da 0x24f41e489551352) (w 0x17f4518441997e2 0x2d5c374845104aa 0x178c3cf88671666 0xd144b985030bd6))))) (q (q (q (q (w 0x53c0a8858d07ee 0x2fc44e280e520be 0x121475f89d2890b 0x26a420c89b500da) (w 0x2fc449e83c912aa 0xf247ee82a88793 0x331433c84a48553 0x61c0588b328793)) (q (w 0x120c23c805d08a2 0x341c29084310792 0x235464f83e11f86 0x140c001856f137e) (w 0xd7c4828973138a 0x1634154895506a2 0x1b72001cbf103f6 0x2c629084311d9e))) (q (q (w 0xb64173831b0e71 0x1a643628bbd208a 0xf842528cc50dba 0x18f41548bf1120a) (w 0x255400189b51f26 0x7ec76e814317e2 0x274c4d4858d1166 0x3f8c7c9400397e2)) (q (w 0x10665f882a90793 0x3d6c15d867b1f85 0x315c1398c6500ae 0xffc69089750476) (w 0xf8455989df150e 0x2cc42eb856f11aa 0xe84482851d0d9e 0xc5f889250552)))) (q (q (q (w 0x2fc44aa89a90832 0xffe3678cf88007 0x61c298805d0f91 0x1fa43f0875b13ea) (w 0x412437584708833 0x3abc23c885b009e 0x14842188edf146e 0x2414281852d0832)) (q (w 0x13e47c482a917e2 0x22cc00189550e22 0xffc46a441997e2 0xf92238c8b303de) (w 0x1d043dc80c90126 0xcbc0c387570eb2 0x1f7c44784dd00d6 0x17243c087890412))) (q (q (w 0x16ec4b989c50af2 0x13e438889250127 0x16442c985851166 0x11c420c83ff11aa) (w 0x2fc4154800313a6 0xcd47b9907c87cb 0x2414594906704da 0xf5469144198742)) (q (w 0x5046168ab501d2 0x1064768897917ea 0xe8456c904520c2 0x241428e83ff07ca) (w 0xaa45f8895506a2 0x50600184f90e22 0x66a1f2c0790901 0x16ec5f8814102f6))))))))) (q (q (q (q (q (q (q (q (w 0x1562001c0030e22 0x2ca482282d90d8a 0xd442e98c9f177a 0x411461090708283) (w 0x302c75b8bb68833 0xe8c0b082071d8a 0x5341fb8964890b 0x2fc400188b313a6)) (q (w 0x1bc049823489bb 0x1b3c38884f908e2 0xaa44b989c50a06 0x22cc0a6905f1352) (w 0x16442c985850006 0x1be5f889d309ba 0x19fc18a8b291505 0x1c4427c8dd90c7a))) (q (q (w 0x417c4d482a9120a 0xc45989d3029a 0x1be5f8806f136a 0x28c25a80191fcd) (w 0x19143218f4110b6 0x331c34e86dd0cf6 0x6f462881a106f6 0xf844b989c50386)) (q (w 0x2354096809383fe 0x417c2b7814f02a2 0x175c03789d30552 0x66a11ac00317e2) (w 0x8d4238c9a90e22 0x8d65f8806f02f6 0x2a1c7668c6512e9 0x4b426ec3e113be)))) (q (q (q (w 0x38344d4856f11aa 0xaa411a83ad011e 0x299a11ac06f17e2 0x1f8436e8a190d62) (w 0xc2c685030162 0x8d44da863d13a6 0x3e4c5f882a907c2 0x1bc0bd847117e2)) (q (w 0x34dc302400397e2 0x3454606901a80df 0x1b0448287032092 0x2fc415480030163) (w 0x2f9c5f788e28007 0x25d211ac7030d82 0x1fc420b42a98076 0x7d40fd8894875b))) (q (q (w 0x159e026847c88e3 0x53452486930e31 0x1ac0fb8a6a8af3 0x95468882988bc7) (w 0x5fc0a5839f0e46 0x2e1c68c45e78286 0x14cc3fa875b0386 0x271407c8c510bce)) (q (w 0x17ae113892512e6 0x2e1c2e086511951 0x15ac3ad8803125e 0x14cc3fa89f50abe) (w 0x179c0fd858d0a06 0x14742968141137e 0x1ddc07f810f120a 0x25541a883f307de))))) (q (q (q (q (w 0x1ee443589cf07ee 0x44449e858d204e 0x27144b980030c7a 0xd442f5824b20fa) (w 0xfbc1fb83f312aa 0xf846518227139e 0x409c49e87b90eee 0x4204087811101fe)) (q (w 0xc07c85031166 0x5062c68925138a 0x38403680f90125 0xfdc4b281510006) (w 0xf244aa8f930b1a 0x26a44e9814100da 0xc943f5409397e2 0x116c34182551666))) (q (q (w 0x1ef425a8e0b1a82 0x186459b882910b6 0x18f42eb85f70ba6 0xc947a045e7998a) (w 0x1de471e8299111e 0x17e4374886d0f76 0x179c4df825d151e 0x50c00180f90a06)) (q (w 0x16341fb896502a2 0x18f4252895503fe 0x2cdc580885a8bcf 0x17ae31e84a50ba6) (w 0x97414e8bc30edd 0x6c2f385eb137e 0x6b41f081190042 0x5441af817b0006)))) (q (q (q (w 0x25542c683f712ca 0x24c2b788d50792 0x26a44e9814100da 0x313a049cbf1124a) (w 0x2c8433086630936 0x16dc24d41198e02 0x34547158119063a 0x4666a58701154e)) (q (w 0x5067158b2919d1 0x50444c810b1175 0x24c03680030232 0x5061ec897c8233) (w 0xb6453082f306f9 0x4621e4d02d1652 0x24c08cc06d1576 0x386420683c88bcf))) (q (q (w 0x2a9c1dd885b0282 0xf843818a3b1546 0xc07c806d2102 0x420447a85e70126) (w 0x179c049806d0006 0xf26626806c8283 0x24c03683e119d1 0x275c2868c3e8bd7)) (q (w 0xa6c3b789f51592 0x104a286c61704ba 0x1432184c30907e2 0x1845c9422b8456) (w 0xc241158b8108ae 0x1a141928337111e 0x173c60684ef0c86 0x10344df86fd04ba)))))) (q (q (q (q (q (w 0x27143708503046a 0xbf4381890512e6 0x24146748b290cc6 0x7d400181030226) (w 0xf244aa85eb11aa 0x2494049806d136a 0x63a081c1410bce 0x3afc081411380fa)) (q (w 0x4644d441038126 0x331a049c0930206 0x24a081c3e114f6 0x1e841c5411996e2) (w 0x3e438881028283 0x1b603680930006 0x40e04985bb0335 0x46403688d50216))) (q (q (w 0x1b604987110006 0x66e101838d0b91 0xe3405d907d03d1 0x216c1dd8203208a) (w 0x1a74125864906ee 0x2a545538cc70dbe 0x192c49e82c707c2 0x3e445990810222)) (q (w 0x46448280930006 0x464081406d80da 0x24c388806d02f6 0x24e27688b680db) (w 0x350c08888e11f85 0x1b040018b7f1af6 0xc77a90210126 0x4444a0409380da)))) (q (q (q (w 0xc0498701116e 0x16342b58fa28127 0x194c6a48d808207 0x1aec1e1411987ee) (w 0x105c5ce81990f66 0x1d7c0fe832d0abe 0x234785854e8457 0x21bc184c4fd0402)) (q (w 0x46408183250456 0x1474296861d0bee 0x2dfc0d6828901f2 0xd444c83f70b1a) (w 0x20c41a2806d115e 0x227408b8b81042a 0x417c0708151029a 0x3bd44a180032042))) (q (q (w 0x444304403580da 0x24c38680348777 0x13b201ac0032052 0x3bd481083bb0316) (w 0x44403688e116fe 0x156a049c70d0006 0x414036905f02a2 0x62e2c6889d0006)) (q (w 0x22dc0c58f472041 0xc5bf80930f52 0x40a401a806d0bae 0x2f3c5bf40358006) (w 0x2f1c01a870f0006 0xd6036876100da 0x274c38d815120bd 0x26fc30e848b1056))))) (q (q (q (q (w 0x271407289730512 0x1b45508117020a 0xd400181111166 0x1c0c4828fc28127) (w 0x103431d86fc8317 0x62e0c587030cc6 0xc941158309111d 0x24144b9851d0206)) (q (w 0xfdc2968117020a 0x23541a2818b13a6 0x2a8407c89c5022a 0xc08888b300da) (w 0x175c30f4103806a 0x274c2c681190206 0x8545c088310316 0x140c04985f70f56))) (q (q (w 0x271407289730512 0x2a841a28117020a 0x22cc08a88d500da 0x26a401a80030222) (w 0x2352049c035127a 0xd400181150316 0x3e40a1821c81cb 0x40e4d481111166)) (q (w 0x195c3d38e6112a9 0x163408185330fea 0x1b428180e513a6 0x22cc08a88d51352) (w 0xd4001893d0222 0x33a44e940938126 0x42044aa909507c2 0xc52083a11166)))) (q (q (q (w 0xd44d4806d0512 0xd405840e58126 0x2acc4aa40b18126 0x3e44599081212a) (w 0x3e4a081c0350006 0x274c081808f09ba 0xc07c80e50162 0x24c01a89a900da)) (q (w 0x4547fe88d48127 0xc08888b30126 0x2c601a893d006a 0x290484083ff0125) (w 0xc03682890162 0x3e482340e5806a 0x39405880930006 0x1b4706809281cb))) (q (q (w 0x2c400180e52102 0x22e436c4003806a 0x238c32d84030c8a 0x3a4a01ac6c10e06) (w 0x1a841cc406d89c2 0x174c7788dca8127 0x238c7eb84028163 0x2da433440e58e06)) (q (w 0x6a42ae4103a07e 0x3941128968822b 0xe7c1f786e881cb 0x184430986a10c9e) (w 0x2ccc29984510286 0x4662c689f51432 0x1c445b3863d1dcd 0x8ae2fc8530843b))))))) (q (q (q (q (q (q (w 0x31b2184c1710fb5 0x343448643a19652 0x10ba1ddc221044a 0xf2600880150016) (w 0x216a1ffcf7f13a5 0x2fc44d4440d8876 0x1f3478385c08827 0xb6c3cc8b991012)) (q (w 0x8bc42383ad06d6 0xef449e8925136a 0x1072245c5f7138a 0x2fc426ec925052e) (w 0x1fd43dd875b030e 0x2fc424544e183f6 0x14cc59981430296 0x13862c681fb09c2))) (q (q (w 0x1702276c22f1c8d 0x335473184a11952 0x1e6450c87591012 0x26d411783670f22) (w 0x14364e2893d124a 0x1a34212850917e2 0x7ec2c684e10d2a 0x1386367803507fe)) (q (w 0x1d643d984dd030d 0x7b41b58799153e 0x24944da822f14fa 0x104c3888b71127a) (w 0x2fc448244dd89c2 0x153e5f888b289c3 0x14cc59981430915 0x1e4454f89f50ff6)))) (q (q (q (w 0x26d4117848b86d6 0x1374353893d124a 0xffc2c6854f03f6 0x156e36784e1006a) (w 0x109428486a70a19 0x16342ad86950d1a 0xd41ff854f03f6 0x223a2adc6cf09c2)) (q (w 0x1d64104818700d6 0x29f40f6836b0f32 0x24f449289b5045e 0x153c2ad841316e2) (w 0x8bc26e848a8413 0x1c3449e89b5124a 0x104c2c6854f03f6 0xd41ff82090e22))) (q (q (w 0x1432245c6cf09c2 0x122c34a868d0a12 0x25cc20981fb0b1a 0xffc104870d0e22) (w 0x1b3c27080350a9e 0x1b8c66a8b1c806b 0x21b42508cc913ce 0x826212868d101a)) (q (w 0x36da1ffc22f17d5 0xd601a8955076a 0xd9a245ca050301 0x13761a4814719d6) (w 0x122a286ccd51715 0x1e4a245c50b028e 0x27ac0c0454f8a26 0xdac11b88508ab7))))) (q (q (q (q (w 0x2e6420b45c99fb2 0x1b0438088368bcf 0xbcc0198d9a8bd7 0x110458585ef1f2e) (w 0x262c2e98a528c0b 0x2c475e46098006 0x2fc430440b18c7a 0x1d47f94035806a)) (q (w 0x182613f846702e2 0x2ff430fc0330a55 0x1424599463b889a 0x211c1ed90068c97) (w 0x88c110839a8caf 0x70a358c8470cd3 0x35236cc0970272 0x7460d081d11e7e))) (q (q (w 0x36a375c5d31615 0x1ce605a81e9098e 0xad47b982f304a5 0x1d643dc82cc8eaf) (w 0x3b2c1cf475f8302 0x274c2c683ac8ec3 0x50c3b083ef0816 0x8223b0c1fb04ea)) (q (w 0x163429982098a12 0x27d4072876f93a6 0x1d840c087510eb6 0xd42fb8c5303f6) (w 0x1dde18882d88ec3 0x17dc4e982090231 0xada072c0e504ea 0x82613a82f305da)))) (q (q (q (w 0x1b7417482ef056d 0x1bfc1ab82d90412 0x16344e986c11d76 0x1740a180e50b0a) (w 0x24140fd81870302 0x1e64398875918a6 0xd413a87610f22 0x39462989a881cb)) (q (w 0x314c49e40e5806a 0x2552072c03501ca 0x3bd2072c0e517e2 0x297442d42098e1e) (w 0x2f8a176c69b0d86 0x2b6436b821b09ce 0x400c35f82f70676 0x826104890504ea))) (q (q (w 0x82453e81cd1c05 0x82602e8c7e839b 0x25520e6c7110399 0xd407281cd16e2) (w 0x3a444d3841681cb 0x2ff20e6cecb03de 0x2eb210dc5d3048a 0xfbc32786131402)) (q (w 0x46434689e70dc6 0x46650c89f50b1a 0x742020c0411c1d 0x36aa0e8c0970406) (w 0x1b5e3218a5d0d36 0x1b0438285a91075 0x1d8619482cc8e0b 0x1ab23c9c34706c9)))))) (q (q (q (q (q (w 0xd407288b311de 0x110427d8482806b 0x3a842ee8a5a81cb 0x49c41e46318c62) (w 0x1ef609388068f53 0x39823e4c12712e9 0x1f960a68345141e 0x2dc4482870513a5)) (q (w 0x23dc2f589ac8e0b 0x3a446fa88cb1352 0xb7420e45eb829a 0x1f9401a47eb86d6) (w 0x1f9438285ea8fcb 0xd41a28aa5006a 0x27d450c86308bd7 0x2502318c58d029a))) (q (q (w 0x37d43a88631148a 0x17ac49e8b71126a 0x263a01ac035029a 0x1bac45545eb9a8e) (w 0xd601a88b28e0b 0xd601a870d0d4e 0x9d41388fc31181 0x1a7c29247e58442)) (q (w 0x10a23f8cfc31a26 0x111c24d8011002a 0x9ec7e1444d889a 0x1d5e19a87568ff7) (w 0x3b9c7e187e50c7a 0x1f9647288c10772 0x1f9448287f111a9 0x1f9601a810901f2)))) (q (q (q (w 0x30423f8c2210ff5 0x1fc47e1865f1402 0xef44aa890511aa 0x262c01a81090fca) (w 0x1fc65ae87e58006 0x183c1ed86710db9 0x149434d869f02f2 0x255413a890511aa)) (q (w 0xc4c5810901f2 0x6140318e0e8ff7 0x14dc52d875b097e 0x1b844fa8a190ede) (w 0x31723b7c1fb0b1a 0x1c5c3ee87f7090e 0x6145c385c100c6 0x1b3c3b787511006))) (q (q (w 0x7ec4b9858d0006 0x2c042068528890f 0x195c25286990d36 0x1ac4163864507c6) (w 0x24942438143120a 0x42407c85f711aa 0x1fec4aa80fd021a 0x1fc43fd83bd1316)) (q (w 0x103601a80030fca 0x24f2243c14b15d9 0x9c43ab440d881a 0x1c4410e8fc31dce) (w 0x195e0a68f08843b 0x2494058862f1369 0x21b432b89a9043a 0x1e943d38a9f1692))))) (q (q (q (q (w 0x241446a8e610f3e 0x24f40a683450212 0x10341bf80350772 0x109459940b197e2) (w 0x126c215421d8846 0x110c21d85130a22 0x120c292845f08ce 0x88421643b98902)) (q (w 0x1a7c2898611182e 0x1494295802d08ea 0x1e8456d43b98772 0x16341fb8e611bf6) (w 0x105c1f98d10881b 0x1b0441b4425883a 0x1dbe0d180148eaf 0x1023eecec91545))) (q (q (w 0x10629985350b16 0x274c46a87030ead 0xd408480b1120a 0x35ec781403597e2) (w 0x1b04470870311c6 0xd601a80b11282 0xb6018802d01a9 0x46a058c5090a65)) (q (w 0x1d1645087170e8a 0x1c16113822f0e09 0x22ca3abc50b1f49 0x142c2994035806a) (w 0xd23f2c7451fe2 0x4cc416403597e2 0x2b406a47f18246 0x12a4264801081ab)))) (q (q (q (w 0x212446f836a8993 0x1fee3c28d028fef 0x18ba403c359073d 0xd1431748299f66) (w 0x20ee2888522906f 0x37ca423c55d10b5 0x2b9a45cc1811756 0xd140a681f10212)) (q (w 0x2a7c4fa8f1c9177 0x237e0c087530ea2 0x1ce40f08b0703d1 0x5345c347398166) (w 0x1914174868491c7 0x23d63c88f7091df 0x1de43988ce11ee1 0x8bc6c58efd1036))) (q (q (w 0x25a612e83450c2e 0x2cca4bec10911bd 0x3f3c0c349a78d2a 0xe24348806e93cf) (w 0x21cc47e406f8e32 0x1a540374719844a 0x166c709406f8af2 0x166e2db8e008af3)) (q (w 0x1ba4f5c14d1171 0x1852037c25d029a 0x9f6335827d08da 0x3e1a236c0e7027d) (w 0x126c2164615941e 0xe8676f83a08937 0x4032335ca4b106d 0x34422cdce1f0b36)))))))) (q (q (q (q (q (q (w 0xc9c20d4a018f12 0x63c2898dbc940b 0x10a2507cf830a4a 0x283c295815f02b2) (w 0x4ec44a4a319f06 0x28ee0978a30946f 0x283e0ff812f141d 0xb62502c3f91409)) (q (w 0x7c45014a41866e 0x29263ab87449407 0x2382525c08b0905 0xe8c83d4a5397a2) (w 0x308c3e84a61826a 0x160a535c201190a 0x1a44d945839ea2 0x2a0e0348c5494f7))) (q (q (w 0x1702547c0691689 0x2a5650c89f51b2e 0x2cca550ccc91399 0x335425b88690fde) (w 0x2a9e195841c954b 0x14c429980451659 0x2ace097852a808b 0x139627884e52031)) (q (w 0x1d1255ac3a31685 0x53c7ce4abb8042 0x28ee0ff8a3a95b3 0x2b9e08680fd0e49) (w 0xc223b2c7030ec9 0xd4456430982d6 0x27d450c8ada95db 0x3a842fe853695b7)))) (q (q (q (w 0x4240e645fd93ea 0x87c1128b0a839b 0x2c762888ba6960f 0x2cc6241804f08f1) (w 0x360a59bc171073d 0x300c5ce872315b2 0x3f42454ad987e2 0x138c277800a96bb)) (q (w 0x2e9e086872296ff 0x2eb60a584570a6d 0x38225dbc50b1dd9 0x9fc59b4bc3841e) (w 0x2f1e0708744966f 0x10325e7c1f51629 0x115c4f64bd1829a 0x3eb25f1c14b00c6))) (q (q (w 0x37ec6da4be7829a 0x2fae2c6814d1f8a 0x21c60fa81fd10e1 0x7d420e8a550c5d) (w 0x21264248bca97df 0xd141968ab920b1 0x3d3c11b83629573 0x2cfc633838702a2)) (q (w 0x2f2e1a287a70e62 0x2fd64e28d471399 0x188c1178ae31969 0x2147da4bfd8c52) (w 0x2c00a87ae9843 0x143c29f4c238022 0x30fe55b86e4985b 0x313e4a888d31389))))) (q (q (q (q (w 0x265c62ac1751441 0x19746204c5d92a2 0x148c22187ae98cf 0x2482636c50f1c9e) (w 0x180430b87131dea 0x189c31284631376 0x324c42b8ac908a2 0x286c3724c7f9202)) (q (w 0x3934351839f07de 0x188c3d781771e02 0x286e7b786250c52 0x4441b582270be5) (w 0x218439883a51272 0x308c2258b770da6 0x5d452c8eab0d3e 0x261c63f89b11436))) (q (q (w 0x18a43118f6f18da 0x313c45789c51392 0x31744a8899717ea 0x286c5b889c49437) (w 0x1eba50dc9970b46 0x271252cc16f02ee 0x2b2c65a4b7197ee 0x189430b822f1466)) (q (w 0x222c0408bd69597 0x1c344e48b75065e 0x2b2c4d884450d4e 0x188c35683a91242) (w 0x26ec22881fb0c52 0xa446154acb88c6 0xe7c1d483ef1242 0x181c30082550736)))) (q (q (q (w 0x161466488691042 0x29643d783591ede 0x118c23289bb1596 0x7ec313862508a2) (w 0x189e2c289008523 0x261c0888bbf1f71 0x21b43ad85010a1e 0x21ac404886714a2)) (q (w 0x296608881809203 0x2c29384c71f09 0x261c73684431076 0x14fc3d7814314b2) (w 0x1d6c4808c390a86 0x7ec5ec8cc910da 0x24e44e282910c4e 0x22bc50d89a516e2))) (q (q (w 0x25444cb8bf5189e 0x13bc3378f5c8523 0x932313c2c7091e 0x24062f780330c82) (w 0x1b4a4ccc2571331 0x15a43a24a1b8c66 0x22845c087d51ff2 0x2b2e38989aa8e8b)) (q (w 0x1e4450c85bf07d9 0x2efe0b4839e96e3 0x361425c86910a61 0xff413188248973) (w 0x209618f840e87fb 0x25725ebc059073d 0xbc4777495d8b3e 0xc76c4bf58be2)))))) (q (q (q (q (w 0x16647014c239a2e 0x5dc0b78428989f 0x61400d818098bb 0x15c401f8f6898db) (w 0xe2c2c58c6d030a 0x27dc77f8bdf18d2 0x158420b87b10f6a 0xcf406e403f829a)) (q (w 0x22c43c4c6989fa 0x2140ac884298ff 0x65c0c88dc30116 0x329622f8c669947) (w 0xfaa3f2ca490fc9 0x158424641a5834a 0x32d61948ca89493 0x193c32d86e50fb5))) (q (q (w 0x33860fb871e998f 0x12a624784a91eb1 0x246230ac3450c29 0x34cc4ea4ceb817e) (w 0x884112861099f3 0x341e47984631a07 0x8bc3178b711629 0x23da5b8c3f7068a)) (q (w 0x21345bb880b1e5e 0x24007872b107a 0x21365f889090026 0x2c8c57f8df711ed) (w 0x202c1fb83451e5e 0x2424359884d0756 0x4c3958bf1107a 0x3ec2426c00f0012)))) (q (q (q (w 0xb5410f82230592 0x203c12e884c9647 0xeac3e88e531016 0x3c00480130766) (w 0x351c48686ad044a 0x3840108f4e909b 0xd9414582ff0086 0x1cc420a8e611656)) (q (w 0x331c43687bb0f4e 0x4c1fb83451e5e 0x1acc474800f0012 0x18b2070c8f711fa) (w 0x19a2145c22f07ee 0x4c40583ab0f9e 0x2422316c00f0012 0x1c3447b87d116e2))) (q (w 0x4c3578b771582 0x1f42334c00f0012 0x4c33483b30516 0x23b2334c00f0012) (w 0xec41bc8b230006 0x23cc10f800f0446 0x7cf909a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(5,119860593524869),(6,8302021209458690121872),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,7674638256168252850309),(22,7674732831760427630725),(23,98967322140813),(26,1139537711398584407),(31,2535563673064448460006931931856921),(32,6936836653536546730996887590084612),(34,6936846558568276579038940627583052),(54,15101190304),(55,31435871731111196889522201),(73,1022421581367271574),(83,4422080338314117699579800034803847),(85,1216014784571498502),(88,1540282755714834454),(91,837764099563708551),(94,6789217066326523355284),(95,8412530502476195242009),(106,7674566190327542120583),(112,591803044638520784543877095477),(113,1270064574820999191),(114,1031448024021344392),(119,761166618121920597),(121,1121523314164293729),(122,117661972979867),(129,42540468468895521613713903614246068386),(131,14942159953224739758086),(137,5903647236803349586053),(138,1126021967331868859),(140,124830114095222515898785879),(142,207993875794555024665588318212),(160,1724912745834659862),(169,1008892084880678937),(170,51509329287318229683920247373133037572),(188,127008761045158),(196,12950091770787864870978),(197,140204713115805),(205,9445849982155896750237),(209,1126021967331434643),(210,9298010288047657279635),(213,67103426624814251550908551),(218,62870636581021727692275848),(228,1004406081533935756),(230,792374722761754633654071697433),(232,68007870329103000978653317),(260,1445730799080120340),(266,15089819494550180372486),(267,127008022667411),(268,140754468438189),(269,1040457422299537541),(270,1540300898059345987),(277,103367253227169749989515346),(282,1148557008704020642),(284,10773348923201055662084),(291,828761848849604741),(294,810742502202318980),(295,1026915284316102788),(296,1026919682362613892),(297,1026919682631049348),(300,2150190453584401461496005454520324),(301,28412966863738020437499911),(303,89464348038143194538647559),(307,172884213794315999365151217887529065201710),(308,139103590686884),(309,6004321182859828938078344638955526),(318,1040455772629491847),(320,819750800968704134),(321,8486470664935945076903),(322,1035923583082487942),(323,1035927981732978822),(325,4685936921012873895977),(328,7181353014),(329,76169374120719644240347284),(335,257506036793998641153001570312),(336,2150175604651971303139510736576516),(337,824256600089084054),(340,136349240819719),(342,140204377382940),(344,140753327726768),(353,6937351691901245574964989965533191),(354,38085074311363111413989420),(358,1441205211233648665),(361,1153061709118447799),(363,38388006882169101574660118),(364,102266259734690),(370,15680218877804174147596),(371,1130507972356915350),(374,1139548711078764750),(378,999887088743817363),(388,1144014920800567422),(389,13208337187768711503919),(390,124825649438156246720233486),(393,4564057206446336809721012212007047),(398,9408654724793481052317),(400,131401304367238),(423,1860040528281354290),(430,122060220711065),(438,4686035996358532849689),(439,2576175538225075449386119186563116),(454,136354543165644),(464,1153060604975890594),(470,4685896367175616430100),(476,127007888900244),(477,15503483006),(480,1035923583082487951),(481,15385134030717125541914),(484,124809201172684),(486,76774980719648480066453646),(488,124258908332187),(489,1135011022027194523),(493,1139514621251829917),(498,114362498097287),(500,138551150149788),(502,1720444885033271351),(510,314473646274736963223181254703),(511,250079908047615781915729231880),(513,1148522920622260386),(518,4685909891718528278550),(521,16980377696),(524,549700692145365843807141281937),(527,80273342496835),(528,32040223973969267557703684),(530,14906410433264178503712),(531,216060880781411),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(539,1459212463857246212),(540,1459221259950268420),(550,1031444175731146949),(551,1026937276964839556),(556,1468220762757849127),(557,1468229558850871302),(566,6641530511650326749316),(568,85772108308513),(578,1117016414928412825),(579,10330568516987066195975),(581,3468379716618840866835),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(589,65894242622850078675615876),(591,1459212464192790532),(592,1585320401457225760),(594,139104060399804),(596,76775497444672370961154222),(604,886468435123296013549608493126),(612,1076480171736342663),(618,7748194942240954539450896461873196),(622,26296092093637178211598355),(624,2072739),(626,981899629007347752),(630,15975335260535250034708),(642,7261835529744121302002566739337220),(646,7748752016770491247400335016558624),(653,4685896367175616561172),(655,140752589668385),(663,886396504000112941366606348311),(668,12617996332615759978518),(669,140203706269883),(670,113260906021007),(679,7859114702455671259283),(684,619038331847659695132846284983),(685,28412966809682178847457300),(691,936857587298918535),(700,9445881521098727366875),(703,262472305868963647901279993884),(704,17114603665),(705,307041169597786374370585231388),(715,1153061707238965410),(717,1153061706232332450),(722,1148554259522642124),(740,762603104460553606615871422470),(744,262474421489161483201370275844),(746,15436906723),(750,127001042673703),(753,2287612460463764455441),(754,279240770760900616),(755,14906410433264178528288),(757,136903425769556),(766,124825465155388385798840342),(770,9335083949870810562728),(772,127005875118215),(773,131404995559591),(778,3210012722242485690388),(783,117111143047301),(784,140753462198417),(787,1144040762948034725),(789,170977615298596),(790,136900137656374),(791,1387164214124494889),(792,124830113842983000930181145),(796,1639370194458083372),(797,125909249728645),(805,12618144956902430924870),(806,1135037413527748780),(811,115465033918153988346667033),(812,1648386740299874350),(818,41407996965785061592080406),(820,616543408936544373378059264053),(821,3800484176835083935785),(823,1144045712428351662),(837,13208422760010325221414),(843,1945622115810689074),(853,140754199945369),(856,1040432681274671254),(858,886396201694690895436865437737),(862,140200551743650),(863,8523220015354763034774),(870,1144052860663316666),(875,139103322153165),(876,7859159740101682143365),(885,127008962683044),(886,9482775003198496850098),(887,1540314091527749702),(888,1157563659545428159),(895,1148555359436914863),(898,69823325080296518278488088),(907,1751936540138848260),(908,140204443983974),(909,1769950938648330244),(910,819740902477799478),(911,175924612169745),(912,32947139744644019507281964),(913,1823994134176776196),(914,1842008532686258180),(915,7748447747163028619411),(916,1400667318371532822),(917,16711590041),(918,9297884176810582483029),(919,2810165),(920,3547445),(921,1126024165952250003),(922,19948751844240868136501252),(924,42207532655818064223487422742362464392),(925,9445746390014926520348),(927,3350799),(928,3481873),(929,1769972931565568044),(930,2535563667321644799294094920695812),(931,1720550988039798831),(932,3350805),(933,25994340200031293565616132),(934,959353042561581201),(935,3350807),(938,27917795360),(939,1540282755446136851),(940,3514649),(941,3547417),(942,3219739),(943,29318738738110273448755220),(944,11806353090425982754833),(945,3350811),(946,1148557008099885213),(947,3350821),(950,7140254969859233053838438837116960),(951,9224371949235441213587),(953,3449129),(954,3481897),(955,860289795288826018),(956,3547433),(957,15237560078127449128986),(958,14352044320389790793794),(959,986391683225854100),(960,14499618272979467206722),(961,1819512527466643500),(962,1842030525603495980),(963,8458012418423302872946655746998278),(964,14942340130748496445506),(967,1121500773102297223),(969,169328750534676),(970,3121461),(973,139104060465340),(974,140754199847065),(976,3137847),(979,3547447),(980,64381941429492603098791988),(981,3800421137435417001991),(982,886461786031288140784453672992),(983,80273342496875),(989,3547457),(990,959370085461631123),(991,3689691127350883926025),(992,3252549),(993,3318085),(995,3252551),(996,9150544413602230616196),(997,3252585),(998,3318087),(999,136901345697945),(1000,756685010740740136),(1001,1026900988382969956),(1002,14610298737421724516418),(1003,954843394345042004),(1004,1134987379439861884),(1005,1143994578694602878),(1006,77380661434337277001351325),(1009,29319919505397767626555414),(1010,6936816843473492692218193844944900),(1011,3514709),(1013,11807303344999421444116),(1015,3449175),(1016,8265100695865148883040),(1017,140752589529248),(1019,1032535087910898881002731806756),(1020,140203236532407),(1021,33551602663459632861003820),(1022,311992929976338370547801489474),(1023,67102135271651103980306574),(1024,963850593599782998),(1027,855784545655636115),(1028,3514721),(1029,819735405523927094),(1031,1035908187637710950),(1032,684627416702812184),(1034,3416421),(1035,3449189),(1036,3481957),(1038,33249260523574189116170278),(1040,3449191),(1041,3481959),(1042,1144045709810942134),(1044,3726521555206640369705),(1046,1008886589873487968),(1051,1387164214258737193),(1053,14698586308),(1054,810728206269186100),(1057,657604719426961424),(1058,104465954168995),(1059,75567014310889463180001434),(1060,31435797858557162812678176),(1061,127008693756039),(1063,117108861206662),(1064,6247244621162274576897000062631940),(1065,6247244621162274576897001472032774),(1066,125908377272456),(1068,25568870432),(1069,136354073264332),(1073,117110270566547),(1074,125909181988997),(1080,85771571437601),(1081,140204444541154),(1082,1116993323170717828),(1087,136904298537113),(1094,314474552710761668426156384304),(1099,1013406683718885509),(1104,548888),(1105,3210116305033915244569),(1112,169328750534692),(1116,2029380556482165260308),(1117,3579060193707361017881),(1121,88515182559248),(1122,14093884496543895789647),(1129,16711606425),(1133,9150409305613543809165),(1135,28412966733120985182158868),(1137,84628386433217748785111057),(1139,3579060210200169848857),(1141,1148541615004549255),(1143,9445872507300859060397),(1144,824258248953725061),(1146,15200572009439448866836),(1148,2941237),(1151,9408969982265559056532),(1152,69219341984063331256017045),(1153,8301958157414907936913),(1155,1837528577726857282),(1157,7859128216003533652100),(1162,981897982156111924),(1169,732894054785826105828500078600),(1175,115461750888651257893732446),(1181,10920940921525658525704),(1185,1491011),(1186,279245718563225617),(1193,93997782959226897801060393),(1198,140752589611215),(1200,31133566403654604560826376),(1202,38386863152510234679238678),(1204,3984960646211910934569),(1206,238718271262851104),(1207,986376289861664908),(1208,1720444882952609847),(1210,136349240836228),(1212,846777897163571333),(1214,28412966733120985450618902),(1220,122406174390860263425384454),(1228,2150098843603716459575852614696964),(1235,12618144956902162350131),(1241,15089828501747556081668),(1246,208915598770235),(1251,10330568516986596392967),(1253,855784546662424726),(1255,175928370511897),(1259,12618036870511105556559),(1260,14093884498192760496183),(1261,29319919473846178935898120),(1262,855785096552554646),(1263,6936804533563372576901),(1264,1720444885033271358),(1265,1540282755446382614),(1266,115461677160245397711233118),(1267,1955517018993661739016),(1268,187470289600532),(1269,3209981195944173182996),(1270,28412966809682178847457288),(1271,1387155418031472665),(1272,1387155418165714969),(1273,140202162667727),(1274,3383639),(1275,3383607),(1276,31132127499066211769253910),(1277,25691961310803128658108438),(1278,3416445),(1279,7674624745369370738828),(1280,262470492037476332793191866409),(1281,84628386433217747979804692),(1282,1441221702901375008),(1283,1860056471401062422),(1284,103374594950219900188172295),(1285,1013432525396541492),(1286,1540282755446104086),(1287,959355791609110678),(1288,16846069908),(1289,1396149973036736534),(1290,140754603188429),(1291,140202162667673),(1292,3383679),(1293,208923115102330),(1294,6936791011218812985484),(1295,954847243776589908),(1296,123709488226454),(1297,117112082432133),(1298,117112082702469),(1299,1387137825643929625),(1300,2287643989510319243286),(1301,140204713124076),(1302,1067469668241670228),(1303,16711590057),(1304,959355791810437268),(1305,13208364209916567396422),(1306,117112082702489),(1307,7859128210505706209304),(1308,140754199961781),(1309,117108861280409),(1310,125908376854661),(1311,38387453493361538668937248),(1312,837766849014022289),(1313,9445881510652762488994),(1314,17114833145),(1315,7932847631706153353351),(1316,123315045764145495258267714),(1317,114362363879569),(1318,1148519072331514006),(1319,1148519072331612310),(1320,3416405),(1321,103366442377268),(1322,2629941),(1323,127008023134358),(1324,10330559516384881221654),(1325,115465033918161135642271766),(1326,14295908557),(1327,101715093651496),(1328,959367338091888793),(1329,122060220317831),(1330,17114521735),(1331,1720444884831944759),(1332,2810177),(1333,62870636630565721706995752),(1334,9408956471458153259031),(1335,2629943),(1336,12986944728737727643665),(1337,176475173322772),(1338,689132662241525788),(1339,14295867540),(1340,8191061518541202309262),(1341,123615875086324775648419849),(1342,17181712544),(1343,31433842382078812268691473),(1344,1116976830227316788),(1345,10330361346456203501573),(1346,262470492037476332793191841836),(1347,846777897163399315),(1348,959370087072440467),(1349,122060220833942),(1350,968383332164452484),(1351,10330415394599735599109),(1352,69288037731723697135179020372218626054),(1353,32039670540121858879045636),(1354,1022644862607760090003017424928),(1355,1117010918779699332),(1356,707149264069992583),(1357,13758939272),(1358,105015844151461),(1359,3416373),(1360,210023767433310),(1361,140754468577468),(1362,7139722654131183034273999306219552),(1363,175924880678944),(1364,25692699239112873404039188),(1365,51675766787573561819203576823504060422),(1366,257522057164249056065618214932),(1367,14430126215),(1368,9187302802008508219542),(1369,117111142981785),(1370,824258247879999636),(1371,3137857),(1372,3726490030008913100817),(1373,25388807397082652290990086),(1374,1134990675491332120),(1375,118210789007510),(1377,1031448024155627655),(1378,8301741982433502462088),(1379,123709488152726),(1380,3383655),(1381,1157563659410440288),(1382,1153060608801546448),(1383,950360688727212182),(1384,1878047778421514260),(1385,140202833739929),(1386,4685909891718528237593),(1387,1144045712428294318),(1388,3456759802611396243639982158753626492445540356),(1389,15237582613719651172374),(1390,84122774044758),(1391,15369781453),(1392,3210012722242485747737),(1393,196271215165548),(1394,1121523314164293758),(1395,15089733919008555704326),(1396,761196308224721044),(1397,720660063086346385),(1398,9334863232799689334808),(1399,130855843242033),(1400,175925081907225),(1401,9187433413538822389784),(1402,1121498015665127448),(1403,9187433413538822406168),(1404,1396185707164614694),(1405,136901278285876),(1406,16711491737),(1407,571987392601571360),(1408,15503999183),(1409,828750302903738501),(1410,2629929),(1411,15369674915),(1412,628941247698974383220416757902),(1413,125909249728676),(1414,1017933926403367090),(1415,13758922888),(1416,14295867528),(1417,828748653367836820),(1418,279252317310844960),(1419,14698586260),(1420,14295908485),(1421,274854729019115366590001463342),(1422,140202431127709),(1423,1724930340168548422),(1424,1153061709319880926),(1426,8621046651157975999391358970568708),(1427,8449437548707872874653),(1428,1139514621721690274),(1429,169328482099236),(1430,32040297760945562395926534),(1431,13134635782615975370788),(1432,13960249479),(1433,12618144956902162448454),(1434,1126021967331868829),(1435,1040435979809603719),(1436,1441221703438303264),(1437,1139536614974398628),(1438,886458763938104537795170590758),(1439,1396149973036736550),(1440,13134545706772720951337),(1441,828762948898046100),(1442,10330415389651463372805),(1443,1126024165750956215),(1444,3514711),(1445,999901933895573646),(1446,114362363814021),(1447,1860038328989663302),(1448,792361415907125065824423952388),(1449,140753461944496),(1450,1031424932129742981),(1451,1396185707164639270),(1452,9445872477612233072813),(1453,9297816612371348332629),(1454,3468379728164182761491),(1455,1540282755446382662),(1456,633888171119747713485277249686),(1457,7674638264415596716168),(1458,279252317310812180),(1459,16980418723),(1460,9445804942310728138925),(1461,140753461969069),(1462,9445868003702574022860),(1463,833265998501306502),(1465,176480005865580),(1466,563017030878756896),(1467,16711950520),(1468,28412966863738020437475350),(1469,127008962560166),(1470,14698602646),(1471,14631444613),(1472,1787965337157812228),(1473,9445868003702573760684),(1474,9408839379524223475862),(1475,10330613552982870114321),(1476,1017933926738911410),(1477,115457101795687044351639596),(1478,127008694296791),(1479,118210788761747),(1480,130857722839121),(1481,31133566412661804285370376),(1482,846777897297813668),(1483,487301963811353673864738312059618219671556),(1484,1819524075560099884),(1485,1121496924677243028),(1486,1783483730447679532),(1487,114861087508179586827198532),(1488,851279847053607069),(1489,117107921592453),(1490,141303955308668),(1491,122406174444903459155230726),(1492,1261083214357930004),(1493,2531609),(1494,12618036868861837647879),(1495,10957834409676634619940),(1496,828761849185280148),(1497,11363577184513824161817),(1498,1121499673590669476),(1499,1540282755445891091),(1500,136349710696585),(1501,1121500773102297238),(1502,1139536614974202029),(1503,7932955736241568268441),(1504,1720444882952634419),(1505,123709957578897),(1506,18740379517029239962648584),(1507,25388475337674377253666820),(1508,1265558230038773780),(1509,71946534327728328598774704618162470952),(1510,1134992876326625365),(1511,3578947602616963858461),(1512,4685909891718528278553),(1513,118854636663162253121731854344),(1514,1148555359906676919),(1515,7342659925882862485639),(1516,118210789040275),(1517,21476401184),(1518,959382182505652371),(1519,3449113),(1520,2629913),(1521,31133308234798268361678855),(1522,1126026365982359730),(1523,4685909891719534927897),(1524,12618144956902162473030),(1525,4685936918815998140441),(1526,15369609380),(1527,30528955852337957577236509),(1528,2072825),(1529,14295908373),(1530,8707894651362471116941),(1531,16711606453),(1532,923346788416626824),(1533,314470321470415540720478142508),(1534,4612167960768899620905),(1535,1540278906014556182),(1536,216190375977730056),(1537,1819512527802261548),(1538,1071983720276615343),(1539,6789217068524942598277),(1540,1153045214095081632),(1541,828750302635278469),(1542,140204377366732),(1543,833265998702641177),(1544,1040432681274720431),(1545,846777897163235461),(1546,1153060609606852796),(1547,127008760733831),(1548,1153061708313157822),(1549,1022418282630906004),(1550,8523413677835724071074),(1551,1013430327111630998),(1552,959367885968556165),(1553,9335034403677772824780),(1554,8449437547608159715461),(1555,1076461478293684399),(1556,828762948898250902),(1557,4685968442362444513312),(1558,122060220833990),(1559,13208364209916567396390),(1560,127007552766087),(1561,8301827554674377588872),(1562,6936718953624775065733),(1563,1071978770998018193),(1564,118211594346631),(1565,6494006103054195196039),(1566,954848893111279751),(1567,1445725307562475582),(1568,130857387729094),(1569,959382179284066437),(1570,4686036011753105244222),(1571,1720444885033402430),(1572,14647012062339038109700),(1573,9445881505702812680354),(1574,140200014946457),(1575,140752589643991),(1576,125355601207437),(1577,16711606441),(1578,123709488226487),(1579,1026937276561793160),(1580,25994340335139282386731012),(1581,136354475253845),(1582,7932987261437885997188),(1583,15975263196342934249477),(1584,139102919516317),(1585,118209647976595),(1586,828758550046113927),(1587,127008962633926),(1588,779210706197250184),(1589,9408956492909435797708),(1590,1261025489527685125),(1591,1022435323047624836),(1592,1026918033095172228),(1593,117112082702493),(1594,127008492937429),(1595,108202698242201285109932073),(1596,7563957791726800871560),(1597,136354408882380),(1598,1117010919182401686),(1599,810732054760554512),(1600,981897982156251301),(1601,1144034165945630846),(1602,7674638256169058181253),(1603,779215654804922503),(1604,76774722469722402436710526),(1605,14899929223),(1606,117112082702483),(1607,2150158270771006118239079124811820),(1608,13023973324872827199510),(1609,25503432811),(1610,118211393142934),(1611,9335115446478148223133),(1612,14430150804),(1613,118211795656861),(1614,136353871487108),(1615,1040432131183337622),(1616,1720444884831576111),(1617,828750302635261968),(1618,15504023759),(1619,279252317176627220),(1620,32039854998555396720312336),(1621,127008023117960),(1622,1860056471401119795),(1623,3099395315889445421062),(1624,140204713033950),(1625,1153061709319749815),(1626,262470492148165809932798926895),(1627,1396146124343336982),(1628,1148547662855405744),(1629,1153060606586691772),(1630,10330559509787811454981),(1631,631418941572030871145016434838),(1632,886471457437845056170932953120),(1633,127008761372838),(1634,16644784337),(1636,210015244607582),(1637,63473212927221098099327446318045315116),(1638,13134550210374361849933),(1639,130857722839185),(1640,130857387704535),(1641,140203236540631),(1642,115465402853049207104331808),(1643,1711436586065633325),(1644,175930383753248),(1645,8276069901317087419042365138681922),(1646,108312969494662),(1647,136348636086288),(1648,175924612112401),(1649,1026940575633997924),(1650,89464348029139843910148101),(1651,127008023158934),(1652,17114833084),(1653,68916667739741308687400985),(1654,1121489226686472342),(1655,140203236311206),(1656,68916594074378699415814276),(1657,115465402853036562720612384),(1658,968378385771675814),(1659,4685968444562810036279),(1660,76171514154723913533194337),(1661,8412404431376664789092),(1662,127008023109777),(1663,8043748802220791185540),(1664,269902968788186869195566759980),(1665,15503769763),(1666,8523395679379461947524),(1667,15503482966),(1668,9334908288592877338781),(1669,125358352138256),(1671,1153060608197230779),(1672,1819512527466668073),(1673,127008761110703),(1674,140204712566957),(1675,981902380337037398),(1677,238052790722592),(1678,572024229194088480),(1679,9150521906049991196817),(1680,1116972981131706408),(1682,31434358922440823179313160),(1683,8523188488507969568903),(1684,1148548762098712766),(1685,188569801343012),(1686,1148554258851471495),(1687,25703202848),(1688,140204713115831),(1689,1148554809681100897),(1690,9445881514501657575622),(1693,563017030878871584),(1694,122408425186410819356295234),(1695,119688342092277903713206338),(1696,15503843494),(1698,1004420928631717972),(1699,2089209),(1702,1148536114828992693),(1703,1130504673687797908),(1704,8523395679381877997718),(1705,1720444885033402462),(1706,4624854909797813294788254985568404),(1707,7674633752568625479820),(1708,571987392802979862),(1709,7859258840735571787910),(1710,118211795656837),(1711,114362967720069),(1712,13758505093),(1713,13960265861),(1714,14430126287),(1715,954863184950075446),(1716,1026937277233332422),(1717,114362498031751),(1718,118211459817607),(1719,1026937276561686660),(1720,1135023666544517174),(1721,8523413684433464918150),(1722,7564011834922329342097),(1723,13288743047),(1724,936844940499099788),(1725,140754603163823),(1726,1135033556780458069),(1727,64382089111547529435299997),(1728,1396172513025081391),(1731,1765480330611507246),(1732,175924880547857),(1734,140202431144134),(1735,8412683654553561759844),(1736,140203236540614),(1737,9187550532427432124542),(1738,1121527164602957950),(1740,1144052860663316671),(1741,959361289905545364),(1742,6308091860250353609142682482032660),(1743,187470423957524),(1744,1720444885033271343),(1745,1035950524204638342),(1746,127008022913171),(1747,828761847977156741),(1748,756688860172288040),(1749,139105000063201),(1750,140754468946149),(1751,125907840303268),(1752,6789226075723727536263),(1753,1134999471583985693),(1755,16980582584),(1756,7932991765588678590617),(1757,17114800312),(1758,7785255666367503343748),(1759,828750302635163783),(1760,101165338599559),(1761,828750302635262087),(1762,62870636653085369849487496),(1763,125909249466541),(1764,1121527164602957921),(1765,129757876101284),(1766,129757876101316),(1767,6457112614906776092808),(1768,824251100920053800),(1769,118211795796118),(1770,7859128219301800099880),(1771,69520245219352135872135336),(1772,139103590686896),(1773,1121527164602982497),(1774,127008023118020),(1775,14430150852),(1776,15369674962),(1777,1035925232349929606),(1778,140753327890608),(1779,8449437547608159789189),(1780,968391031162069127),(1781,57128128270896396512624776),(1782,140752589668512),(1783,12617964804669589348377),(1784,1126026915805282482),(1785,169328482099220),(1786,1261061223655587860),(1788,136904298971344),(1789,12655038445049581330454),(1790,4848067889464883355353859535077400),(1791,11437553339481138307113),(1793,17181712606),(1794,14295474309),(1795,123709957996689),(1796,123709957603473),(1797,8818584112558756855958),(1800,140203236540623),(1801,1153061709118496990),(1802,1153061707440578750),(1803,125908377288852),(1805,8449626707038980866180),(1806,127008023019656),(1807,140754602811582),(1808,15101313184),(1809,15101313181),(1810,15101255837),(1811,13134550210372281212969),(1812,720660063086346373),(1814,257522057164172478927826354196),(1815,118211594543254),(1816,84122707067025),(1817,572008833413857312),(1818,4501446951832146821140),(1819,1878056573507805204),(1820,761198506106298407),(1821,279253416822439958),(1822,1441205211233591313),(1823,127008023093384),(1825,1139536614907093149),(1826,1720444884832075831),(1828,17114800353),(1829,1153061707440586897),(1831,122060220833927),(1832,309517049491862665987245850668),(1833,1040455773166420136),(1834,2040033),(1835,139103590695076),(1836,118211594215559),(1837,38387195256953955764576297),(1838,1720497661725876279),(1839,1396185707164614678),(1840,1396185707164639254),(1841,10330613552982870097937),(1842,77380587633863380306436277),(1843,17114833101),(1844,1616862088905768998),(1845,15053020599039514230850),(1846,14430150861),(1847,118211795460249),(1848,13893140616),(1849,569521334739154296395780898948),(1850,120410818699412),(1851,14430101639),(1852,720660063086346375),(1853,15385134050509878386741),(1854,175926021431321),(1855,15101255815),(1856,123709957972128),(1857,125908376821907),(1858,15369674900),(1859,968373436022988947),(1860,14295400595),(1861,9445804952206936891567),(1862,125909182128261),(1863,127008962543780),(1864,1261023840260243476),(1866,257522056684620191652565516308),(1867,1400686560898859058),(1868,130857387614374),(1869,123709957996701),(1870,125908377272518),(1871,11437553330685045284889),(1873,1040457422433861800),(1874,175928370511901),(1875,15369691349),(1876,824256599484973119),(1877,122060489285782),(1878,8449559153044570308740),(1879,15101100168),(1880,140752589160593),(1881,6383316631413488517267),(1882,828750302635278471),(1883,828762947488784519),(1884,8301863581822666064020),(1885,1148518522240155798),(1888,1116979029653635204),(1889,7859141737249454194841),(1890,1013411083510292628),(1891,7932928714642126086279),(1892,9408978992213727133853),(1897,959381083127947397),(1898,1121523315975774305),(1899,1265563178176782358),(1900,981901280825409620),(1901,9408654726442077364369),(1902,28412966877236173258014740),(1903,140754468380845),(1904,4686035998005652766758),(1905,55617266207344130883035289),(1906,196266382622740),(1907,77380587570814081209483421),(1908,1040432680737775752),(1909,1076486769141743812),(1911,8707894651362471149736),(1913,828758550046343304),(1915,1117016417277452492),(1916,981897982155882520),(1917,959366236768223379),(1918,13134568225872583925796),(1921,9445872513896787853474),(1922,6789122479188201341073),(1924,115465033918153988346667030),(1926,136904298651829),(1927,2535563669437339004807910449528836),(1928,101717107875892),(1929,828762948495523990),(1930,8301827550826086908040),(1931,10330361346455935025169),(1932,1396163716931960851),(1933,1116994424628510761),(1935,125908377297060),(1936,7932928713543084351635),(1937,130857387729111),(1938,1400689311288770615),(1939,1130525566690705558),(1940,140204444491960),(1941,14093884498193632993367),(1942,7010555477762455486575),(1943,4686035998005652791334),(1944,1153045214564819104),(1945,1153061707440578720),(1946,127008694263955),(1947,1720444884026613847),(1948,123324527485173324740878398),(1949,2576128491667288936085707345477676),(1950,1387155418434150425),(1953,124808865546388),(1954,1157562007659970644),(1956,1116979029519540358),(1957,117111277027461),(1958,8276094660117651752209828521984032),(1959,252559716987521837668862312452),(1961,2150158271677774314969489413120046),(1962,3136225744847934586905),(1963,9187550532426694041783),(1967,14093884489946423287870),(1968,1010197459362780702218998349890),(1969,936844940499099784),(1970,1008926177124515936),(1973,14905446627756126642217),(1974,1022632168259496368033604354070),(1975,122060220588179),(1976,11363649242107862130708),(1978,1139511872942481555),(1979,136904298635433),(1980,824258249356419222),(1981,103915929854108),(1982,119687567288493311217205314),(1983,16711139452),(1984,1135007721545826428),(1985,14295441541),(1989,828750302635253896),(1990,11437445230550093045801),(1991,1337624618357661737),(1992,3800484172986658979881),(1993,136349911621717),(1994,7859141725702904152197),(1996,15237433991081509568537),(1999,96725502829749450922336293),(2000,15385134050510213890067),(2003,1013411083510292616),(2004,76774980796214072717869191),(2005,7342691439533838475398),(2007,125909249466501),(2011,7748456756011550802067),(2013,4685968444013389733913),(2014,1040455772025315463),(2015,707149264204210309),(2016,127008962322565),(2017,1153060604506030237),(2019,115465033918169381509677135),(2021,53803323994527483543601180),(2022,3689691126247949647876),(2025,17114603677),(2026,1387164214124421140),(2028,1387164214124453908),(2029,16980385952),(2030,16980385945),(2031,140202833854624),(2034,1022421581300023446),(2036,1040455772025577607),(2037,227056332455986),(2038,1387137825308483604),(2041,7305658333200229924999),(2044,14610384314611207356482),(2045,139103590449316),(2046,139103321694361),(2048,855785096552431751),(2050,981897982156128310),(2052,1135026966690889852),(2053,1144038015041675390),(2057,125909249400996),(2058,125909249401001),(2060,981897982156013608),(2065,7261830578286269596025549368918039),(2066,59243416400319521383055493),(2068,8264952076524132671509),(2069,702640708921819161),(2071,13134550211474074664996),(2072,88520954478620),(2073,88520953921552),(2077,10330320810210796642311),(2078,8264848494286016135264),(2079,102266461036706),(2080,136904298651817),(2081,1031427681043259561),(2082,105015642783906),(2089,6678405983748827086872),(2092,1387164214124494893),(2095,4685909891720541560854),(2098,3210116312180875042841),(2100,1008906931979452512),(2103,1387168612171005997),(2110,136351724003460),(2112,1116978479696093205),(2116,136349911851093),(2117,136349710737540),(2120,255044968012293734397450125334),(2121,9297974251003831173244),(2122,4685909891720541560857)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753081 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20f448686690c59 0x4c004800f0f9e 0x395407046699a8e 0x1c6448684e11212) (w 0x88411289050c1e 0x20f4334862d11fa 0x2400789050f9e 0x19c435340e18026)) (q (w 0x17c4110860f09c3 0x23da316c225043e 0x24341a2825d1dc2 0x351c40587d10e26) (w 0x4c4698afd0d4e 0x18f4484800f0012 0x203c112821f0be2 0x20f407088fb0c5a))) (q (q (w 0x2400789050f9e 0x372a070c8990026 0x129c2bf462d8c7a 0x6260c485948aff) (w 0x165636087031829 0x552334c6510311 0x5561a28105022e 0xeda3e7c4bd1509)) (q (w 0x180241ec19115d2 0x202a22cc60308b2 0x2c943cb484d97d6 0x37ba44cc3450f22) (w 0x4ec1f5472f8e5e 0x88c1648a5306f2 0x88e47082d5043e 0x1062164c1f71e2d)))) (q (q (q (w 0x58c56342d582ea 0x23861a28e3a87d7 0x23a607f810f0e45 0x1b1c36481030c19) (w 0x1c2c709865b0d32 0x1a3634685348207 0x1494339869f1b91 0x4c440048ed8772)) (q (w 0x59440048fd8242 0x3f438d415b82b6 0x173c18587ac94a7 0x2b0603a80d48f5b) (w 0x1cbe281872f13e1 0x330238fc1fd0e3d 0x1372563c5cf0c2e 0xdda574c0fd045e))) (q (q (w 0x2a1236ac69d0daa 0xc245584b238afa 0x28bc4a04309921a 0x9246cd4ab193a6) (w 0x2dc602e8480964b 0x32044b084e308c2 0x1f6c476843b1386 0x144c2888431006e)) (q (w 0x24a411385250a56 0xe944ac8b251372 0x263c4a086a706e6 0x25864e98ab10d5a) (w 0x2584558ce551359 0xdc128496193a6 0x3782592c52b1d0a 0xcc12884411d5a))))) (q (q (q (q (w 0xdc30f4b25964a 0x30561af8b248c3f 0x5345958bab0309 0x305457e89d29757) (w 0x1f6c0938eb2998f 0x3944d64d0d990e 0x343412986ad055e 0x7dc46c88930c3e)) (q (w 0xd7c0f681fb03de 0x187e629895881cb 0x3f456c8ab90e69 0x2eac0c08c6d1412) (w 0x273430f8345029a 0x27d44fb828912f6 0x282407e8f4e9573 0x2eac0c0838918da))) (q (q (w 0x2ae430f8345029a 0x27dc144897b133e 0x5cc3ed4ab993ea 0x143c52b8d0d82da) (w 0xdc01985269a33 0x2e442e040338a1e 0x2a2c2a1858515ae 0x343468c82c705e6)) (q (w 0x2ae4287803304a6 0xc944dc835f044e 0x1ecc4e7841d0602 0x1e6454f87591012) (w 0x2ac445b80e50f22 0x274c4b08c15198e 0x2cac30f4033931e 0x258460a8033044e)))) (q (q (q (w 0x2d42019c98f13a6 0x3d3c38d8ad90e6e 0x61463680fd1412 0x1ecc293c3890302) (w 0x2a7c4fb89f50eb2 0xfd459587910f32 0x50c686899f15c2 0xd1445b897b139a)) (q (w 0xd140a685268c3f 0x1d643c889f513ee 0x105c20e83010f32 0x27345958a9f0f66) (w 0x148a293c8b712f6 0x2a2c2d985ad089a 0x187c293899f0a1e 0x22dc0728289044e))) (q (q (w 0x8fc1848959198e 0x258460a8033048a 0xdaa019c9d3131e 0x5bc64440e597e6) (w 0x8fe7de8d7282df 0x2f72122c5cf1c59 0x12f459643098a26 0x52c81d83308a4f)) (q (w 0x1e0c3a187230f16 0x187e20e84170602 0xbd2182c3050589 0xf4c0e142f583fe) (w 0x7cc20e43d38376 0x91611782448e37 0x37e239bc5991d55 0x16b422644e789ce)))))) (q (q (q (q (q (w 0x282633c86a692c3 0x3fca55cc6790905 0x2b45848739061e 0x2c262898c8c8e73) (w 0x3102596c2dd06d5 0x120a5a8c5d31b26 0x4245b24b91810a 0x1b925eec34503de)) (q (w 0x28643a283ed0982 0x1ec401081010086 0x2c545b28e3b0afa 0x1acc1a28aff082e) (w 0x3f525eec3f717ba 0x191c1584c1581f2 0x31b60b68a568563 0x322667f845d0015))) (q (q (w 0x14742ba8a750a49 0x17342798a0a991b 0x282e38982070b8e 0xe7a663c12b1c51) (w 0x180412a8451157e 0x2fc449f46038c06 0x33fe27b8d78957f 0x2cf63d388211679)) (q (w 0x372268cc46f1bd1 0x3d41e84c199832 0x348e1a5899881eb 0x21a269bc50f155d) (w 0x2cf6372886d167a 0x3ac2a085550d49 0x18fc6e64d3981ce 0x3aaa6a4c44d1a87)))) (q (q (q (w 0x7ec01f4d4b82c6 0x360e3208dcc807f 0x1b6a6c2c9d71509 0x245236dc6dd0ce2) (w 0x38c248ac5ad0b66 0x13ec7254d8b82c6 0x365e0428dbc9b27 0x366e21f809d0965)) (q (w 0x32c633085b11961 0xb526dac07101a9 0x11bc2a142d58402 0x310e0998c429b7b) (w 0x2b125d1c1331745 0x323449a4ac5825e 0x143c49e8abf1416 0x1ea609c87a89417))) (q (q (w 0x11b248ace6d1229 0x2a2c64c87a91632 0x282c28789151c9e 0x2a2c073842a8f53) (w 0x36f248acc2d1c9e 0xc1c3c14a0b82e6 0x148c7d5855c985b 0x3c0c18f8b20991b)) (q (w 0x3262590c6c10df6 0x24562878b19122a 0x38f26f4c7031641 0x27f45cf4df787ee) (w 0x31746734b9f902a 0xecc45a4df98886 0x11d47474e01924e 0x174c15582af0c22))))) (q (q (q (q (w 0x2e6425387889c1b 0x354c37286d30b26 0x1cc450c88611e6e 0x294a707c6b30f22) (w 0x12dc25c4a53821a 0x2a562c68a948973 0xba61e282e90eed 0x7823bbc4f11581)) (q (w 0xd5c0cf839f0a7a 0x10de00f84368a7b 0x14dc29886912045 0x3f32348cac913ea) (w 0x3fa2251c5210946 0x174c6e34e1388ce 0x2c3628c8b0c9c33 0xd441bb83930e4d))) (q (q (w 0x301418f839e8e4f 0x2b7c00a4c0584f6 0x174c3088e29899a 0xe441bb4e2b8a32) (w 0x5271ec351078a 0x17cc2f884ad1602 0x15644ee83711c83 0x145c289869b0ba6)) (q (w 0x183a078c51901e2 0x3b40788e3d1c56 0x38a430740f18ba6 0x3c435286cb0c22) (w 0x39022acc5d306a2 0x1c9c07389dd06e6 0xf2c36583cf0ab2 0x174c07886a507a2)))) (q (q (q (w 0x371c16c40f186a2 0x3c400985d304f6 0xb641b9901287a3 0xd440738c050736) (w 0x174c1e880f10026 0x17c417b837a87a3 0x5ac60242f78492 0x3c41e882f705b2)) (q (w 0x3c61a885d30026 0x18b217bc5d31c25 0x10aa1e8c909043e 0x1834110827f1f5e) (w 0x156607885d30c1e 0x17bc3388a3912e9 0x3c42e982f70852 0x3c62e98faf0ab2))) (q (q (w 0x17c43388a391209 0x174c2ac80f1043e 0xbde2378fe881e3 0xdea2acc1370071) (w 0x229a316c24907be 0x17ba393c8a50006 0xc4cd444d889a 0x3e44764c059316)) (q (w 0x2784436873106d6 0x23b638988a90b1a 0x2440148f431b91 0x11e423f84fd0ce6) (w 0x1c6e197871a9c53 0x11fa6c1c4411b05 0x16e2715c42b0852 0x2e0271ec48f0926))))))) (q (q (q (q (q (q (w 0x1b4a720ca83090e 0x1482723c41505be 0x1ca41c549e993d2 0xa02394c503029a) (w 0x67c0f34e4b8632 0x56e0b4815a9c9b 0x2cd26a5c5ad1a95 0x18943fd4e938a22)) (q (w 0x14161a285048ff7 0x12a220cc2010831 0x185c12244a9895a 0x29fe1978a7e848b) (w 0x13722f1c32f0bc5 0xb0465a44dd81fa 0x22840aa42c19ea6 0x22d4088893e82ab))) (q (q (w 0xf4c17781c2996b 0x188c369402f805e 0x350e21e8d4285df 0x3a862dd90310b89) (w 0x15e638586c70af1 0x312a115c22b1aa5 0x18a43694c4b8806 0x18a64d9848d0c46)) (q (w 0x260a081c5a90205 0x3ac2759c9930006 0x191c2594eb18e26 0x59c4164ebd813e) (w 0x26c3bb4ebf82ba 0x7c00d8e2c8eef 0x3e3c595829d1132 0x8bc2e7834504ba)))) (q (q (q (w 0xfdc6978e448037 0x49c7444d2f83de 0x37bc29385329d97 0x43c0c14527829a) (w 0x391c4cc4ecd80d2 0xd341a5868f0702 0x266627f8d568703 0xfdc1c383810715)) (q (w 0x27421c0c37f1286 0x196c1424d57974a 0x1b2417381ab0636 0x355c37e86fb0d8e) (w 0x6ae0b089d50816 0x1202173c59d0b8d 0x58c0ca45c78556 0x1ac0fb829e9aaf))) (q (q (w 0x3b4656586a69d9f 0x4342824ee18b76 0x1dd43cf8a9f1ee2 0x30f2776c7a31046) (w 0xa145a19045164e 0x50c4ee8c290736 0x3bc607883511212 0x3e465a83a51685)) (q (w 0x3a5674a8aa89deb 0x3e7a384c7091b25 0x2d126c9c7a70f76 0x3bfe03484351792) (w 0x1d443ad880d1529 0x1fd4406876c9e03 0x3dc449f476d8b1a 0x274425187351776))))) (q (q (q (q (w 0x1a3c1f78521003e 0x2d244358cd51ebe 0x12ec26d87e117d2 0x25dc2e08a95096e) (w 0x1db4398858d0a06 0x24fc7b889268e6b 0x1efc4e88bbb18a6 0x1b8c1f7868f0a42)) (q (w 0x2fa425b84bf147e 0x200c52889f51432 0x1db43988735100a 0x31a239ac58d0a06) (w 0x3b844e8476d8132 0x1f866a389d08f7f 0x1fb465e85d117d1 0x15ac0a587870ea6))) (q (q (w 0x7ec2af8edd0916 0x32d43c3c58d0a06 0x26ac4bb89c9127e 0x3e0251fc8b50f7e) (w 0x3b7407c8ef5184a 0x28fc1d283511de2 0x26dc46988b503f6 0x1634493851d0c2e)) (q (w 0x1efc4d587e113aa 0x1cd40c34a3f93a2 0x52c0a1848b1e02 0x1efc4d5858d1dba) (w 0x26cc62f87f48e6b 0x15ac39a848d008a 0x27240fd855f1dba 0x26ac2c6850312ee)))) (q (q (q (w 0x234c45a4c258f7e 0x30964e88c2518bf 0x2e82770c8d313a1 0xd4446b83771822) (w 0x22d465a810b074a 0x242461280f91dc2 0x27443f089d5124e 0x42e4ab8a3f1382)) (q (w 0x28643928f3917d1 0x1e4421a843313ea 0x16342818f711552 0x7f458a4a3f845e) (w 0x28fc07c8e311122 0x1cac49f8345045e 0x25940a18151029e 0x25dc84a83f7116a))) (q (q (w 0x27542c6892713a2 0x42c3df89ab0fc2 0x27dc7c6861892cb 0xd8a418c3f71062) (w 0x8544188a3f8f22 0x1634281834504b6 0x2c5414a8414962b 0x8541fb88310f62)) (q (w 0x1634281834504b6 0x24fc3df89ab12ee 0xd145558f8c852b 0x3a3c095802e9063) (w 0x174c29084311c36 0x7fc41889c11b3e 0x15bc45a814f11ae 0xa5484a83f7081a)))))) (q (q (q (q (q (w 0x25dc49f834504b6 0x27542c689270a06 0x42c3df89ab0fc2 0x22d2017c965136e) (w 0x26ac84a82958e56 0x275401789d10f7e 0x2262017c10b0fc2 0x7c251410b886a)) (q (w 0x1dd43f38f19053a 0x1e443cb879913ee 0x1eac12e8aa906ce 0x2752251c503068a) (w 0x2de42c688319a8e 0x27443df89ab0a06 0x360456c496584ba 0x1eac548879f1f1a))) (q (q (w 0x53c114822d0a06 0x8bc4e4897712ca 0x300c7c64965868a 0x8b439182291392) (w 0x282423c4a9192ee 0x1e945a48cda9413 0x259408282151522 0x1eac49389771392)) (q (w 0x1efc4d5893f068a 0xd1431542158a06 0xa6a4b2c215127e 0x2cac3cb87751ed6) (w 0x25dc4e481170e46 0x128c00f85048537 0x1e5c5648775053a 0xa6c55483670f22)))) (q (q (q (w 0x97401789651f1a 0x24fc1a287ab124e 0x128a4b2c2150a06 0x259478c810512a6) (w 0xbc493825d042a 0x33bc4ea4215927e 0x14d412a858d08a2 0x27dc4fa8f190eae)) (q (w 0x53c08283670f22 0xd143df89ab0a06 0x16142c68cf88947 0x1d5e4e887bf1356) (w 0x11e44a9c6730d4d 0x27d45af84510c26 0x2aa41b384310f22 0x1d5c4e883450a06))) (q (q (w 0x193c7af49659382 0x1144677861313aa 0x26ac4fa8a1916be 0xe0c51f87570f7e) (w 0x278a1c1c255068a 0x1d5c1a283831a56 0xe121c1c93f1382 0xa6e1a2829b0c56)) (q (w 0x1dd414e805d08fd 0x2594218879701e6 0xe0c14d8aa906ce 0x96c4e8802f0946) (w 0x27043ab83450a06 0x26ac493893f042a 0x13846e5425b8f7e 0x89c11789b71bb6))))) (q (q (q (q (w 0x24fc10a89c104b6 0x249c4e887bf1356 0x96e21e8bf8842b 0x26ac3f0909513a9) (w 0x4b45e6429b8f7e 0x34921c1c7bf1356 0xa6c14a44a3865e 0x2afa10ac21513a2)) (q (w 0x274410a895717ee 0x1c1c32d8c18852b 0x13bc5b58b608537 0x16bc34e86c92012) (w 0x387c48486fd0df2 0x16bc37d44e18816 0x159c142462b8d8e 0xcf415845678c16))) (q (q (w 0x159c1cf835705b2 0x3a5453f84311122 0x13bc4938909045e 0x17bc2b38fe48d93) (w 0x1b244db863f087a 0x198c315900909de 0x102c70f829b09c2 0x1cd415044e18e0e)) (q (w 0x30943c3856b1dfe 0x3b740a184e113aa 0x272445a8cb503f6 0x1efc4d5850312ee) (w 0xd7c10a8957005e 0x234c4e88927052a 0xa864e8821512ae 0x3e04175843f0965)))) (q (q (q (w 0x138427782b10c8e 0x22d465a8e1f2012 0x6ac2058c4b0c56 0x16142c689d5174a) (w 0x26ac28189090542 0x8544ab802f0f7e 0xbe14a835f13a2 0x26ac206814319d9)) (q (w 0x6ae01789d10f7e 0x5840178ced13a1 0x22d45d281ab12ae 0xa2470086af13a2) (w 0x26ac39689d1005e 0x255a0d5c8b50f7e 0x1efc4d588e718a6 0x6ae0d5802f13a2))) (q (q (w 0x275484a808f1169 0xbc55f83af1b76 0x1efc4d589d10356 0x21c7c08b42842b) (w 0x8544ab8abf075e 0x85601789d10356 0x1f6410a81251799 0xbc55f808700f6)) (q (w 0x1efc4d589d10356 0x15bc84988d6842b 0x1efc4d5839b04e6 0x2afc1a8802f075e) (w 0x3e0214ac9d10356 0xa542b788d7026e 0x6ac3df89ab157e 0x23c47c0429593a2)))))))) (q (q (q (q (q (q (q (w 0x2afc1d782951686 0xa5601789d10356 0x255c84a83831169 0xebc6dd89d5052a) (w 0x27440d5802f157e 0x35ba14ac7bf1356 0x3ba412182411ce6 0xa861d78c651de6)) (q (w 0xa5415080bd1799 0x6ac55f83af042a 0x1efc4d589d1005e 0x301a05ec52d0a3a) (w 0x37c20d5cc430d46 0x40241ab86cb0a22 0x24246898b0105b2 0x8566a18d830ba6))) (q (q (w 0x334214ac7bf1355 0x59c75a42a18cee 0xe0e1a8839a85d7 0xa7a270c72b13a1) (w 0x2bec49e429f865e 0x19de6a3893c8acf 0x1b260c08a7b030d 0x193237ec4f915a5)) (q (w 0x368217cc2f90962 0x1c2c70144b18b1a 0x1cd62338d6a8e5b 0x1d5e2b687a91261) (w 0x38ea3c3c58d06d9 0x2ffc1c347a98696 0x14aa3dfc9f713ea 0x14e41c344498892)))) (q (q (q (w 0x1e24417861c8a73 0x1f8619e8a408c3b 0x2db2417c2030b99 0x168c2e148e7899a) (w 0x24fe0438d5e91e3 0x24d24b2c56d1261 0x1d5e55f8e550eae 0x24fe0058b7f127d)) (q (w 0x28fe43687bb1bed 0xdfc520c3b50d59 0x148c5928f1e94f7 0x24ac3c38afa9523) (w 0x1d5c4998abf18a6 0x332a555ce55126a 0x28645028cd71f8e 0x200c3dd89fd13ea))) (q (q (w 0x2b66359880d100a 0x332c5428d1b10d9 0x163455285c0962b 0xcac42c8cd6954b) (w 0x2c9655b8a0490b3 0x1e245cc8b1513c2 0x24e42b08ad9154a 0x21642c68571125a)) (q (w 0x395449a81fb0d66 0x2adc2584b5f957e 0x202454a4b61940a 0x61a5b5c7b10f72) (w 0x2e745c0806917e6 0x3c042438b6b19b2 0x14242858b61162a 0x15c442c8b5f0a02))))) (q (q (q (q (w 0x24b449c86b30b1a 0x15b4498893303f6 0x24d43ab8aab121e 0x142e57d8abf1caa) (w 0x142c49b84411521 0x2afc555856d1262 0x14e2285ce55126a 0x12040c784510286)) (q (w 0x37dc43c84fd0416 0x1e9c3f788bf14ea 0x21b443485750f76 0x25042c689d907ee) (w 0x24d446986771256 0x22743ab89331caa 0x14e655f851d0a16 0x159c33bca3f13b1))) (q (q (w 0x2bd472a893518fe 0x227452f87571266 0x25922b3cabf0a16 0x395449a85670a72) (w 0x142c44e8a5f157e 0xfdc752450b8d5a 0x142e285893c8a73 0x44a2b3c09913fd)) (q (w 0x158458d41138256 0x1b2c80a8c1c8eaf 0x6ac48548798ba6 0x22763888acc8357) (w 0x162635c85891715 0x22fe25584c51a2d 0x1aec1a583fb0785 0x242e2b7898c87f7)))) (q (q (q (w 0x8040f381b31af1 0x1c442e1490f8166 0x64404483b69257 0x57c67d492d831e) (w 0x14441e380f69263 0x2b467182d90fa6 0x23ec0f080b50166 0x3a4c1e582d8878f)) (q (w 0x2d40ee80b319c6 0x24ce04d809911f6 0x24d643181710fa5 0x149249bcdfb1e11) (w 0x24e63f785330a02 0x24f658e85b719c5 0x50c49c8869126d 0x26e42c28935129a))) (q (q (w 0xf1c49981e7127a 0x80404c8097036e 0x338a49bc09b0366 0x363a49cc59d0b4e) (w 0x24dc4a0c99302e6 0x24cc0f389391342 0x26c04c8201078e 0xf1e0d981b7012e)) (q (w 0x24ce2d985ad19c5 0x26bc0388beb1155 0x338c263827d01b6 0x1a7c2888513085a) (w 0x268449989930a4a 0x9f605988fb1272 0x37ec2c68a0d1c75 0x38244d0493783f6)))))) (q (q (q (q (q (w 0x25040a1893712cb 0x9f40f189311156 0x253420789b90166 0x411435e82e9078a) (w 0x6dc0d983c707de 0x26c04c820111f6 0x33426b41b7812e 0xc5c18f805b019b)) (q (w 0x5cc00881e908d6 0x1ef40de87d30342 0x2cc0db80970402 0x3cb213ec09b1266) (w 0xf1656a8fbb064a 0x135a189c4e90625 0x26e43368323019e 0xc4c4d083c5078f))) (q (q (w 0x15c02a88ab129a 0x74c49889350096 0x2cc3de87d30022 0x26c04b81b70402) (w 0x13c06641d38342 0x16c26280da819b 0xc5c18f8311019a 0x68400881d303d2)) (q (w 0x8043de81bd0fa6 0x2cc0db80970136 0xc8a0e9c27d1326 0x75439c80cb009a) (w 0x9f40de80b303b6 0x338c2688939127a 0x26c10081b70efe 0x1ef43e940cb83a6)))) (q (q (q (w 0x6dc04b82010196 0xb640cf81bc8197 0x6dc04c88fb0196 0x10344a640cb8402) (w 0x24d44dc89a11326 0x24f449c89330286 0x26c10081e703c2 0x2b409d850b0362)) (q (w 0x25c06581270fa6 0x268456a8992836f 0x26820e9c9391266 0x264c56a81d58b8a) (w 0x33c0e981e302e6 0x6c404d8201064a 0x1f4c056812f1156 0x26e404b80cb024e))) (q (q (w 0x6dc822894d0d7a 0x2682067c09911f6 0x2d24436865709f6 0x264c0da87a50f4e) (w 0x50c0b9804b1426 0x22ac0d8820103c6 0x2b409d850b025e 0x25c06581270fa6)) (q (w 0x253435e89b907de 0x26447d81b7208a 0x2f444c940cf819e 0x33c49c89331342) (w 0x411435e894d1372 0x4ec455850b036e 0x26447d80cb025e 0x15b44db40cb8136))))) (q (q (q (q (w 0x260c49c89a10006 0x26c49989930196 0x1f4c36581a2819f 0x2cc0568ce305b2) (w 0x26c04c88fb016a 0xf1a0d8c0cf012e 0x264c18989a120be 0x12c02b8055129a)) (q (w 0x338c3e9817102e6 0x6840ce82d90286 0x6c40f38e4d03d2 0x26c04c820111f6) (w 0x33c0658983012e 0x22ac84a89928363 0x16c4d0893102e6 0x33406d84c509d2))) (q (q (w 0xb6441283170622 0x1af44dc9045129a 0x98c22d40cd91f6 0x1f546f78f3b0f8e) (w 0x15dc3f78e470716 0x21a43dd87a713fa 0x193c372886d10ce 0xdb4274859109ae)) (q (w 0x42544db89a10d66 0x22ac4c980030a06 0xf340a1893102e6 0x33416883bf1f52) (w 0xfbc4b389b1096a 0x1af44dc9045129a 0x752066c03b11f6 0x80427d89b9212a)))) (q (q (q (w 0x260c84a89a1019e 0x26e4822894d0196 0x23ec04c81b10d7a 0x24c40b988ab1326) (w 0x33467181a103c6 0x260c04b809b0402 0x2640d880cf0196 0x22ac84a8964819b)) (q (w 0x5b44c989b9129a 0x1f4c0ce81e31262 0x32c4c18201019a 0x1af482280cf012e) (w 0x32e47d80990362 0x1f4c28c83cf0ab9 0x2b40eb8ce305b2 0x6c406580b50166))) (q (q (w 0x26404d8097019e 0x130468040cb91f6 0x21844f086e50da6 0x3363c887311432) (w 0x33e3988d931655 0x21420d0c2010eed 0x16c463541b18fd6 0x74e0b38dbc836f)) (q (w 0x348a0eac8ff0a15 0xe8c76141e3869a 0x3f1c02241e786a2 0xc4603c8dbe84fb) (w 0xc4e4ce80bd1319 0xd147b8810b0489 0xc5e09c8a228217 0x2c2a18fc6b31889))))))) (q (q (q (q (q (q (w 0xc8e2208e171202 0xefe1a28eed1f19 0x1fea1e2cc491a7d 0x167459a43c797f6) (w 0x16ac0d18a8c879b 0x843f241a38d8e 0x103e2d58eaa879f 0x29c2235c46108f1)) (q (w 0x3e82274c48d1efa 0x118c6b146578692 0x10fc0428eae8cdb 0x134025839c8e73) (w 0x1f96163864c8eef 0x22d2171c2e306d5 0x15d4463482589c2 0x151a47fc56d11f7))) (q (q (w 0x15c41b745479912 0x24062e9901486df 0x11bc50c8f2b1291 0xd6c1b1880b0f22) (w 0x14445bd86a50686 0x86c11382a510f2 0x19744a385f1089a 0x37242b6864f0ce2)) (q (w 0x30744ac89571296 0x2404383870d0e26 0x23942e983af0a16 0x1ab210dc6ad0d4e) (w 0x1132237c21b181e 0x2bdc460903312de 0x3e42b685750e3e 0x21b4707836b0f76)))) (q (q (q (w 0x17c479582db044e 0x19744ac8bf51dde 0x11bc44f87070ce2 0x174c4a58dc90c9e) (w 0x1ab435389511286 0x142c4a4821b1222 0x11be353871312ae 0xdcc29285110899)) (q (w 0x19742b685f1128e 0x1c4c4a58dc90ce2 0x1a9c35685d308de 0x1c3410d8ea312ae) (w 0x269c1b1421b8d4e 0x21b443487310fde 0x3694214446f9e56 0x174c10a8e130626))) (q (q (w 0x17bc2f8803707a2 0x174c6e486a70ce2 0xf465868014842b 0xdaa43cc8d31149) (w 0xbdc07c88a71c1e 0x218c2888cdd0a4a 0x15d44528895089a 0x228445788b70ada)) (q (w 0x17c411380f10a16 0x12dc68049018ba6 0x202464986d30b82 0x108c2b0857113fa) (w 0x1634237886710d6 0x25fa25bc6b31e56 0x155436649338882 0x145c6f885410aab))))) (q (q (q (q (w 0xbdc62e8cdd06b2 0x7ec01984b71266 0xb2c16d89010ada 0x3bbc10f8227006e) (w 0x1a9c33885ef0be2 0x197410a8c5311a6 0x3c428585d710e6 0x2fc42e98dc90c9e)) (q (w 0x145c6f842158436 0x174c17b8cdd06b2 0x24063878c4e896f 0x1b4a225c44b0015) (w 0xd9431989338d1e 0x89c398885f0be2 0x14844f487e90fce 0x1b4a49ac1110a06))) (q (q (w 0x155468247958f2a 0x17c401b84b718ba 0x21cc16586410bde 0x2e247b242cb8ba6) (w 0x3bbc16c863f06ae 0x344c0788ca50596 0x395447b8bf10ba6 0x154c20c83e88597)) (q (w 0x6a43658b4707aa 0x3d20d4c357208a 0x2d2c0f5882d0c76 0x6a47b284cb099e) (w 0xe4c3dd8ce1110a 0x183c3068b3710c2 0x18fc33883570da6 0x3bbc16c90450c66)))) (q (q (q (w 0x246c47b85d31a26 0x11044c040f581e2 0x19042f78431126a 0x1acc35386ad01ea) (w 0x26b445482cb1322 0x2fc476885d310e6 0x3954078850b11a6 0x86c62982150436)) (q (w 0x6a65db8e4081eb 0xed210ac4f50b99 0xd7c1da421b817e 0x12de49983648597) (w 0x1fa43f3873110be 0x231c00188c88997 0x8bc54f87f6899f 0x1074534804089eb))) (q (q (w 0xdac14b869502fe 0x137454f84f50c5e 0x10603481fb045e 0x5fe2e084d90771) (w 0x20a22a9c0bf0a15 0x295a2aac34707e6 0x358c41645cd8d3e 0x33844428d7709fa)) (q (w 0x2f641b58a9f0f66 0x1906117811108c6 0x19043f3c8d31151 0x3d5c3398ddc8c83) (w 0x19044c086a71bf2 0x3d44d0894b11ee 0x1ecc54f80e48c83 0x144445481f7083a)))))) (q (q (q (q (q (w 0x29cc67040e591a6 0x26043f387e98222 0x22147b2832f01ca 0x39627184fd09de) (w 0x1afa3f3c7e71295 0xbe404c86830c16 0x23dc64280dd20d2 0x161413e460b8402)) (q (w 0x17dc35f841915ca 0x1144305833d0dde 0x252c47b80f508fa 0x15dc2b28503134a) (w 0xc1213ec003005e 0x1acc653829905ca 0x177c4de86d31a22 0x1dac39e826b012a))) (q (q (w 0x60c0a387230e2e 0x21844e3827d00ba 0x27d450c87750eb2 0x232c2bb8431086a) (w 0x1e443cb87990e62 0xdac2bd89e9110a 0x140c3f381110fd2 0x17dc4c08003005e)) (q (w 0x39414489a512c6 0x268411786411322 0x2bba017c94b01ea 0x25657886d30c9e) (w 0x21643d988611c1e 0x3f540f78a9f0e62 0x2d32135c6b30212 0x9f639a882d0886)))) (q (q (q (w 0x2a7c1b580f90771 0x9f44428ce10f66 0x26b413588cb10c6 0x2fc46a388a91596) (w 0x39401788d30d4e 0x8bc4d289631296 0x19044c880f51342 0x246c629894a805f)) (q (w 0x2fdc285402f805e 0x39544a5802f01cb 0x9ae0b6880a805f 0x1d5a13ecad91549) (w 0x3cac2588a950ae2 0x217c40488571432 0xc16093871c85cb 0x177e27184ef2009))) (q (q (w 0x202a135c04b04d5 0x150c34f8517182e 0x177c655866d04d6 0x9ae4a484630b5a) (w 0x330c2ef82ab1955 0x1ab434f8515047e 0x118c13585450a7e 0x10ec4a3423f9292)) (q (w 0x120422f856d200a 0x134725426b8906 0x19746a084d70556 0x251c356843b200a) (w 0x177c13584790ada 0xc14215460b805e 0x15b44a3852b0052 0x9ac305804f08ea))))) (q (q (q (q (w 0xa62ef802f11ca 0x9dc24086730c25 0x13e23383b500f6 0x149424c813b025e) (w 0x1ab447283171d96 0xc1638e85110d4e 0xa601780291ace 0x1a0a182c305005d)) (q (w 0xa065b782810fca 0x3504135804d0556 0xc142dc85df0cba 0x1ab435387071c7a) (w 0x1b3c01785bb01ea 0x359c014823f0a5a 0x2fc44ab4029805e 0x2e0a014c029047f))) (q (q (w 0x39aa135c2c7066e 0x3fb45028cd50f0a 0x2a7c50c87b9101a 0x1d4c3a887590eb6) (w 0xffc0c3868f068e 0x1432182c1fb0222 0x1c8a18bc80510ce 0x1e0c542810d08aa)) (q (w 0x27f4458836b05de 0x15c42b08317153e 0x7ec574885916c2 0x142c117858d0d66) (w 0x122413e42ef8846 0x22c431787fb0d2a 0x15c43128317153e 0x8bc177846f10b2)))) (q (q (q (w 0x1acc0fd856116c2 0x184a13ec58d0a16 0x3772177c65d08d2 0x2fdc01443ff887e) (w 0x273c55b89e08847 0x187a22ac58d087f 0x43407e8723090e 0x237c01e85c88913)) (q (w 0x2dac7808489030e 0xfe41f98b99162a 0x158418b8a9f08aa 0x7ec2b882e519ae) (w 0x261c4ad89830b1a 0xb96359897f10f2 0xb9218bc8d3114d 0xba172c3130ada))) (q (q (w 0x13f444844898ada 0xc1402e806b1956 0x26dc4bb8c5f124e 0x1c3401780f50912) (w 0x314c29682910d4e 0xa46211850b0052 0x3b6433983ff0859 0x1a7c2d98dc905ee)) (q (w 0x5d452b8b7d0a8a 0x118c6838bd90522 0x3d42fb82e50a5a 0x1a9c3868029005e) (w 0x38a2148c4230a16 0x118c68c8d071bf2 0x234c353802f0a5a 0xb9601486ad0752))))))))) (q (q (q (q (q (q (q (q (w 0x220c3278c3f19c1 0xfbc2338d770c26 0x9fc70986a1166e 0x23244318e051002) (w 0xc5c48c86b30aea 0x1a9c386802f133a 0xb9401486ad0752 0x3e45d442f78522)) (q (w 0x200c339817f0902 0x119c08c86130ea2 0xa44353802904fe 0xbc17b81fb0b1a) (w 0x25dc4e485c884ff 0x7ec285827d140a 0x22f443187d084fb 0xf428581cd04fa))) (q (q (w 0x7360fd8181030e 0x26c448e89890849 0x120c22181cd12ce 0x122c0c0805d007a) (w 0x170407c84d9030e 0x1d443c8880302fe 0x3d42fb81190f62 0xea421186a70e1a)) (q (w 0x163401482910d5a 0x9fc01782f703f6 0x13645b88186839b 0x200c0bf85c101f2) (w 0xb620bfc02f0ea2 0xfa405083d505f6 0x3da050c12701d2 0x19e400a80a11cea)))) (q (q (q (w 0x144c27184fd0cfa 0x110c74484288143 0x234c13f83a91c52 0x1a9c11080290d5a) (w 0xa4401781cd01e6 0x16241f982c084fb 0xb6c20b841d0942 0x3c0416c87b9101a)) (q (w 0xfa41ea87590eb6 0x49c074818713b6 0x120402e827d01f2 0x87455089e50142) (w 0x10a40bf89f51432 0x38a4221843b04a2 0x3cc1c88393071e 0x9fc0e6822104f6))) (q (q (w 0x1c3407a85f703f6 0x234c21186a70e0e 0xa414886ad0752 0x28617b802f0b1a) (w 0x18244318e05085d 0x193c43788951b92 0x1ecc6a9871f0aea 0x16343c88a9f1432)) (q (w 0x1ab41d4889b05ee 0xbc353870d116a 0x284014829111a6 0xdac07c852a82ff) (w 0x28444d870502fe 0xa4446986ad0752 0x736211850b0052 0x7342218e891021))))) (q (q (q (q (w 0x18bc07c8343166e 0x23b41f7817f06d6 0x22d4455889b0e0a 0x234c1d482f70142) (w 0x108c28582910d5a 0x1a9c386802901ea 0x1a7c60b87da8143 0xb9452b8bd91ade)) (q (w 0x2840b780f508c6 0x5be35387070052 0xfbc0a180f3100d 0x273c0c084810fb6) (w 0x1ecc3a984fd0e6a 0x17403580411126 0x7ec11785f713ce 0xe942858c531252))) (q (q (w 0x5bc4cf80290d5a 0x1c1c07a89b9005e 0x1f6a020c0a10d4e 0x149434f85131c26) (w 0x284014804101f2 0x2362020c6a70e0e 0x263c02085751c0a 0x2845d2802f0ada)) (q (w 0x22da017c6a70e0e 0x284014802f11a6 0x2f2014c6a70e0e 0x149a017c0030ada) (w 0x27dc4fa87590586 0x1e443cc85770aca 0x140c0a6811113e2 0x26b2020c003017a)))) (q (q (q (w 0x19cc24040a1805e 0x2dec6b9804d01e7 0x3d62e9802906fe 0x1a9c4cf87130141) (w 0x1a9c2b68ba48143 0x1ec79a87da82df 0x2e348058d630902 0x284231816f135a)) (q (w 0xdfc0bd821a82df 0x58c45b417f9252 0x295c72a89ad02fe 0x5bc3568e530d3e) (w 0x284296802906fe 0x5fe70680f282df 0x2d4435386ad1d46 0xdfc050846302de))) (q (q (w 0x110c68640a18052 0x2844c78ce71c3a 0x1f6c5c7852482df 0x118c0b7807b010e) (w 0x5be050898f0a1e 0x11b42ce821303c1 0x69c2928ecb0aba 0x13440f541cd8a26)) (q (w 0x10ec23680e91906 0x144c29185251d96 0x184c34c8321039a 0x1ec3ed82ab0c22) (w 0x7dc57083ef010e 0x267c45b808d1126 0x28bc2858afd02de 0xa4050898f0d5a)))))) (q (q (q (q (q (w 0x3a423a852281d3 0x1ec04387db0a26 0x349a074c0a1131e 0x11fc2218e2b0cfa) (w 0x20ec49f41cd8902 0x119c22f8e2b0886 0x3a4050898f121a 0x1a9c019890d039a)) (q (w 0x73607480a1131e 0x1ecc1c48e390839 0x289c3c88a9f13ee 0x73476588d903de) (w 0x5bc4cf814d01d2 0x2bf428588b7068a 0x263c0198029145e 0x48c1da40e98142))) (q (q (w 0x144c1bf8b090a4a 0x1ac1978c0082df 0x1ab4074816e839b 0x5be01480a1131e) (w 0x86e1aa812906f5 0x88604080750fb5 0x9ee1a2822f1c59 0x3e0c295813d0769)) (q (w 0x9fe2ba89ac84fb 0x11fc233827d1c55 0x4ec1da4291921a 0x144446c8525025e) (w 0x27542718c8304fe 0x119c240843b17e2 0x3a414884431c56 0x5bc014837f0d5a)))) (q (q (q (w 0x3954050898f121a 0x1a7c60b842c84ff 0xa41bf852304fa 0x263c48684770d5a) (w 0x3a40b7827f0142 0x5340fb81cc8523 0x119c3ed8085116e 0xa46ee8479133e)) (q (w 0x88444980e91252 0xa46148816f04fe 0x7dc07481cd1251 0x267c0a682211126) (w 0x1e445b804b19ce 0x263c14884430fb6 0xa413f816f0142 0x44c038842c8143))) (q (q (w 0x2d46f540e9831e 0x161c058416f87a6 0x73633885f08163 0x7ec57083ef0535) (w 0x36ea110c0290142 0xfc43d4427f875e 0x88413f850a8523 0x40fc158427f8142)) (q (w 0x16dc20286bd1df2 0x1c64699829b0b5e 0xb0e383879d0bee 0x11fc30984c90901) (w 0x105417f8bca85cb 0xd940a883ce85ef 0x1cc43f78e6106c6 0x15d443688690f4e))))) (q (q (q (q (w 0xb0c050858d13b2 0xebc2858029068a 0x2c6476588108587 0x143c2ba88951416) (w 0xb0e45282c3114e 0xa241618bf11c01 0x395445442c38766 0x1ab41d982c3060b)) (q (w 0x54401087228587 0xd8c1b290591806 0x1cc459f83891e32 0xd141bf89430f4e) (w 0xe26517850a862f 0x2f2a1c7c87f114d 0x1a5c3d988670e8e 0xd141bf89431cf6))) (q (q (w 0xe461fb86b30a06 0x176c2ec87951655 0xfb21c8c6b30722 0x3fe473d859310ce) (w 0x186c41587cb084e 0x40c05086b30722 0x17dc43f88af01de 0x384144837f1286)) (q (w 0x140c0148f770a16 0x22a2077c38f0586 0x2642077c0ef15fa 0x3b44001872710fe) (w 0x3be161851d01de 0x2af2081c04302a9 0xb0c28e8afd0e4e 0x1e8473040ef81de)))) (q (q (q (w 0x150c2c281430dd2 0x55632783f70a7e 0x9c41778c611df1 0x1c347738fc30c86) (w 0x22d444a80ef01c2 0xc14161856d0ade 0xe1c081838481df 0x351c0504103868a)) (q (w 0x118c0aa86128587 0x2fc445a41558052 0x3be57e80ee871f 0x250c1c381e30715) (w 0xfdc05041e386fe 0x142a1c3cd470052 0x20a431c43918e56 0x2c6c41a82bf064e))) (q (q (w 0x152c25384c10f12 0xafe36983ed0dca 0xd14067886110da 0x250c2fb872b0a16) (w 0x26941c3830506fe 0x1acc01480ef1236 0x3b42182cd470142 0xc16182838797e2)) (q (w 0x21844368c93057d 0xdfc4a186b3019e 0x15443bd40cf868a 0xafe26087fb1636) (w 0xa02182ce550609 0x138c22f8d4107ca 0x58c64a42818cba 0x15d451b85248727))))))) (q (q (q (q (q (q (w 0xc7a1e7c8a70a1e 0x1c1c05083f70b1a 0xc145d0865f04d6 0x175c01486cf01c2) (w 0x86c6288a1c84d7 0x381439a826b1022 0xa41bf86ad076a 0x86e27e85d701de)) (q (w 0xc12135c56d1149 0x86c44a431f8ada 0x28433b857510de 0xa444d83051a8e) (w 0x355210dc8a501de 0xc7c10d41db83b6 0x19dc100886e8437 0x34cc0e7829a87ab))) (q (q (w 0x15d444a43e9860a 0x2841eac3d507ff 0xc1410d83e987d2 0x229c07780291136) (w 0x226c1f483048437 0x1a0a1f4c0ef0052 0x3be432e8d4116de 0x1ab427e8a770e6a)) (q (w 0x4ec014837f0efe 0x197c19b8cce880b 0x21bc07084051742 0x142c2ba88950cee) (w 0x1b3c44d83f7019e 0xc1431983e90bee 0xc14135802901de 0x229409d81da880b)))) (q (q (q (w 0xba42ba8895063e 0xa6c1da86a10d02 0x36ec439865b1a66 0xfa420280a10e0e) (w 0xc142eb821b0c66 0x3bc014837f01c2 0x352477c41db914e 0x226c09d83d50efe)) (q (w 0x15d444a8ba10cba 0xa42e988730142 0x376c32f80e101de 0x142c182826b060a) (w 0x21cc05083f7019e 0x229c0ed88ab0ba6 0x3bc01485f71136 0x8146da41db8d9e))) (q (q (w 0x22c33a80dc8437 0x9ae1828ddb0d4e 0x814135831f1305 0x48c0c7431f83b6) (w 0x22c22189310852 0x33a1eac2051496 0x3841ea43e987ee 0x81410d831f04d6)) (q (w 0x19c45fa426b83b6 0x376c2e986a70e56 0x233218fc30501de 0x9ac18f80cb0aea) (w 0x30c2065c1db060a 0x174c0e6426b982e 0x73635383051bb6 0x69c2d786f503d5))))) (q (q (q (q (w 0x10f44ec8c810142 0xbcc3c88dcd1432 0x89c126815906c6 0xc840e6845f0856) (w 0x142c1a2826b1ae6 0xa41bf86a70e56 0x174c0ed80e101de 0x2e420d3c3051bb6)) (q (w 0x69e0ed81a7088a 0x3bc48e86770585 0x69c44383050052 0x7fc51840cb8196) (w 0x15d42b688cd1306 0x1ecc54f836501f2 0x1cac28583450e3e 0x3bc48e830501c2))) (q (q (w 0x16bc69941a78052 0x76c0d38d0a839b 0x254c6ed41a78196 0x32e06581a7060a) (w 0x2820d3c72b03b5 0xa42fb887307d2 0x174c0d3850b0d9e 0x3bc06589191326)) (q (w 0x1a1c2638d168197 0x34cc0e6865b16a6 0x20a405083250e0e 0xc1436785f7019e) (w 0xd1407789190196 0xa6c05041a78052 0xc1401483ef07ee 0x7340d38390839b)))) (q (q (q (w 0x4bc45e41a783b6 0xc7e59786d28537 0x33c43687bb05ed 0xdfc4a189d91e5e) (w 0xa42fb82c30d9e 0x7340d380cb060a 0xfa2065c1db0722 0xf3c45241a78d9e)) (q (w 0x173472941db8ada 0x76a17bc02906fe 0xc14065852d0e56 0x76408f81ba83b7) (w 0x341410d80d90922 0x406408984f70136 0x22f41778d4b02c6 0x33c12a889b10ee))) (q (q (w 0x1b3c07085f71e5e 0x7f40f68ea50196 0xc1420a8325082e 0x3bc0e681db0a16) (w 0xc1c15f40d98052 0x27843729059093a 0x352c50c8a9f2032 0x226c3d887b305de)) (q (w 0x33c06c82551242 0x351c05086b31e5e 0x17dc0ed850b068a 0xa4077837f1286) (w 0x73406583050d9e 0x15b4226891681b3 0x376c3538d4b0ce2 0x95448e82ef0ba6)))))) (q (q (q (q (q (w 0x1cac2858f2f019e 0x1b3c01480ef0bee 0x3640e680cb060a 0x33c75188aa819f) (w 0x32c01480ef06fe 0x3992065c2c301b2 0x1aa41bf83b50ba6 0xa407780cb116a)) (q (w 0x1b0c3628dfc819f 0xc146ed80e1019e 0xdfc35483b5177a 0x32c45a80ef0052) (w 0xdc465d40cf8ba6 0x33c3248b3b1b9a 0xa41bf86a9076a 0x174c06588b501de))) (q (q (w 0x32c45588b50e1a 0x3662348392819f 0x350c80486051845 0x3a8c35380f5099a) (w 0xa41bf85d31bb6 0x44e065830501de 0x44c0eccbf1136d 0x44e06780cb0e56)) (q (w 0xc8a0ecc0cb03b1 0x2fc418941db8a22 0x44c2e9872b03b6 0x76407780cf0196) (w 0xa41bf81d91d46 0x1c0459040cf81de 0x76627884828227 0x2c5c53b82812011)))) (q (q (q (w 0x7345e788d7025e 0x1ab42eb830506fe 0x142c1178029068a 0x249c06788b509c2) (w 0x33e06580ef17e2 0x22d4189816305ed 0x2fc406780cb01de 0xa43c382c28197)) (q (w 0xf4416c40cf8196 0x133470c8d430cbe 0xdfc4008d7306aa 0x174c7d788f30052) (w 0x3bc23380f481df 0x33c48c80bf1bb6 0xc4c3538a2f0196 0x3102067c50b17e2))) (q (q (w 0x39544c840ef81ea 0x3be0778d6881eb 0x1d443d38ecd0701 0x1efc3fa87b110ae) (w 0x140c1fb814d1bde 0x67409281ba839b 0x12bc83288cb0402 0x11e4077882d0862)) (q (w 0x1cd40e684511ac6 0xfdc2f1888509fa 0x1c4c4c089a51236 0xc4c3538a2f0142) (w 0x33c07a814d17e2 0x33e01480cb0a16 0x33a077cecd03c5 0x2dfc33640cf9a8e))))) (q (q (q (q (w 0x5cc0b685ad105a 0x394c34f853f05ee 0x76e231802906fe 0x249c0f1c56d122d) (w 0x2fc406580bf0503 0xa41bf8ea30a5a 0x39540ed42bf945e 0x142c51780cf057e)) (q (w 0x119c60b847e819f 0xafe005849a83b7 0x20b44008be70775 0x42177c4510856) (w 0x84c705430589c6 0x2841fb89448643 0x32c01488850e0e 0x3e4233891b1aee))) (q (q (w 0x20ec51285250852 0x23dc58486a70a22 0x1541724323945e 0x1cd419040558096) (w 0x10ec264813b0022 0x184c34f85230a4a 0x5ec014837f0c22 0x15619180550196)) (q (w 0x1342408a9b0609 0x289202ac32300aa 0x1546b9882d0d3e 0x2c24517802906fe) (w 0x9f6221827c80ab 0x2c24416846700a9 0xdfc51786ad04fa 0x18c416140558052)))) (q (q (q (w 0x53407c8df50ea2 0x1832172c0cb0052 0x14ac34f85110992 0xb9405f43058a4a) (w 0x1c046d942e58196 0x280c3a886310142 0x2462190c0cb0052 0xb9445e83211a6e)) (q (w 0x3e41b9813b0dd6 0x1ab43538a2f060a 0x24647dd82c285cb 0x7a2182c0cb0052) (w 0x3eec05086f30dea 0x32c0148305017e 0x184c109864f145e 0x124026813b05ee))) (q (q (w 0x1cd424083b90096 0x32c0bd82e51d3a 0x12602a86a7145e 0x2c24024842f1ae5) (w 0xdfc51786ad04fa 0x119c17740498052 0x2c2413e804908c6 0xdfc35680cf1caa)) (q (w 0x142c51780cb0052 0x15667589908093 0x62205fc20f0429 0x4415f40cf8982) (w 0x84e2ba88c88313 0x43c7874215933a 0x5fc791427d81fe 0xa41bf84631d46)))))))) (q (q (q (q (q (q (w 0x37320bfc6a70d5a 0xed470686a71572 0x1241af802906fe 0xafe35680cb02f6) (w 0xb9623986731881 0x4c60e835b07a1 0xb94135848105de 0x38347e09015057e)) (q (w 0x5fc6a18b01076a 0xdfc2e986ad0d4e 0xa4024835f02f6 0x16342ad417f8196) (w 0x9ae10a81fb029a 0x269446581ef17b9 0x49c1358ed1057f 0x1144231852501f2))) (q (q (w 0x2fc406580290092 0xb966a380a10a32 0x183430882ab01e5 0xa41bf83b505ca) (w 0x1241af80cb02f6 0x2c5a079c6ad0d4e 0x3cc22742e5824e 0x1e00a800702fe)) (q (w 0x102079c5190a45 0x1064c08991134a 0x2842b68fbb12fd 0x2fc418980cb0052) (w 0xc162b6897e85ef 0xc4c17b86e10442 0xbde5f880490196 0xc8666182ab1c39)))) (q (q (q (w 0xbde0208ed505ed 0xdfc2fb83b50642 0xd7c065817b0052 0x5400380f30092) (w 0x19cc6b440078d5a 0x118c17b40f38c1a 0x1a9c0bf85f701e6 0x3ce06580490052)) (q (w 0xbbc00584431075 0xa4003846308ce 0x38aa190c0f30196 0x184413b82ab1e96) (w 0xed407983211a06 0x5ec014837f000e 0x1ab4024835f0196 0x17dc17b40079602))) (q (q (w 0x3ce02480cb0052 0xc4c17bc3051321 0x1e1c13f430597e2 0xdfc2fb8041076a) (w 0xa4024835f02f6 0x2fc418986ad0196 0x16b47b2427f860a 0xc862d68ed8860b)) (q (w 0xc842b685ad2011 0x14fc6b484c7060a 0x5fc5f8827f08c6 0xed20bfc0070d3e) (w 0x131c30984810556 0xd7c0bd837f09a2 0x1ab406580290092 0x552182c4630a7e))))) (q (q (q (q (w 0x2c6407384291cb2 0x36340508c991bbe 0x118c52b83050792 0x55634f82250092) (w 0x1ab4014837f009d 0xd7c065817b0d4e 0x1e1c10a404f8092 0x2c6421482e5057e)) (q (w 0x32c01480490a46 0xf2402782c317e2 0x5fc0aa869f044a 0x138c2e3404f800e) (w 0xdfc1da845f1a82 0xd7c065817b0052 0x13e02786ad0092 0x26740a6840d0441))) (q (q (w 0x5fc0aa804f1da2 0x1240658029000e 0x13e52e800797e2 0x26743278fbb0441) (w 0x13c34f850f1b92 0x3b4402480cb0052 0x1a7c636415597e2 0x21c03d8cc30922)) (q (w 0x5541898e3f0556 0x2fc448480070d5a 0x5ec014837f1482 0x556024835f0196) (w 0x5fe66182ab1c7d 0x3ac13586ed0141 0x144c29280f9024e 0x21c30882ef08a2)))) (q (q (q (w 0x2fc406580290556 0x10ec0ed8dc90d4e 0x1c356817f01e6 0x5fc079843b161e) (w 0x31ba050c6ad000e 0x38fc52b808700f6 0x13e34f804f04fe 0x3982050c0a1000e)) (q (w 0x762075c6b31e4a 0x3ac16140f3811a 0x36520ecc0490052 0x38ec0ec83f70c9e) (w 0x10ec079888503ee 0x1241a285f70082 0x26440a68155000e 0x10601480cb0142))) (q (q (w 0x1c020817f0d59 0xa2003c007009e 0x1c024835f14f6 0x1e72a80cb02f6) (w 0x1cc440c8861063d 0x391a014c3630f2e 0x1cc406687b310c2 0x27c42bb8565153e)) (q (w 0xfdc359837f1286 0x12683786d28083 0x2dd2027c3af0a15 0x19346f240a18d66) (w 0x2db456b8315058e 0x1502065c4f91ad2 0x2382066c51702da 0x7bc81540f387ee)))))) (q (w 0xd141fb8b6482ab 0x27d450c822a82db 0x1b0c646852482ff 0x14542d6811483b3) (w 0x76e1e586cc822b 0x29da10ac7a7167d 0x25e42854221825e 0x8ae131838a844b)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,16979255381),(3,2040039),(5,119860593524869),(6,8302021209458690121872),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(13,3837386693622234521641),(19,7674638256168252850309),(20,37782916828106973113630756),(22,7674732831760427630725),(23,6510272597),(25,139649050722388),(26,1139537711398584407),(31,309517049934625056153189933081),(32,314474552821509697308184715289),(34,6936846558568276579038940627583052),(36,114859316620756203868667949),(39,136901614182452),(42,68917036823248722171969561),(54,15101190304),(55,31435871731111196889522201),(73,1022421581367271574),(74,940931151596866730951564304409),(80,572025879400939552),(83,4422080338314117699579800034803847),(85,1216014784571498502),(88,1540284404982276118),(91,837764099563708551),(94,138546787311701),(95,1153045213423575185),(101,633902076201855196124281471180),(102,14899929235),(103,274854728797776962301364633666),(106,7674566190327542120583),(108,127008023109785),(112,1335320),(113,1270064574820999191),(114,16711606324),(116,4279989567306056674019465418129553),(117,4686036005152478371862),(119,51513264173823492832552645276297535510),(120,127008962437301),(121,571987392802848790),(122,136903559741526),(129,767548819398283230912360677397),(131,14942159953224739758086),(133,31133566480215799031472148),(137,1148557009912316066),(138,137453652074683),(140,124830114095222515898785879),(142,207993875794555024665588318212),(160,1724912745834659862),(169,1008892084880678937),(170,85771570913305),(173,824242854582845526),(182,571987392802848788),(183,41874880794008548307669331806723866760),(188,127008761045158),(191,1022576860456655824562393112658),(196,981900731069595794),(197,140204713115805),(205,9445849982155896750237),(208,112710479126663),(209,77077101642720226835669124),(210,9298010288047657279635),(211,4686036000754431860777),(212,65969876568185734030741041998471602201),(213,527418074001725295842754109574),(216,53175367076017797190729172814206648324),(218,62870636581021727692275848),(219,1148554259388358860),(228,1004406081533935756),(230,2576175536713327825010979210862617),(232,68007870329103000978653317),(233,1040449725516685447),(234,9408969982263881269300),(236,626464763342024317485643481222),(237,1144052860663316669),(241,954855488368681000),(243,959367338091905177),(260,1445730799080120340),(265,963856090553655382),(266,1950092727203307558),(267,127008022667411),(268,140754468438189),(269,936832844864520327),(270,1540300898059345987),(272,117111746961561),(273,1135024216435089460),(274,846777896961876020),(277,11437445230550092996630),(282,1148557008704020642),(284,10773348923201055662084),(287,136901412487222),(290,31133566403653505653219348),(291,828761848849604741),(294,810742502202318980),(295,1026915284316102788),(296,1026919682362613892),(297,1026919682631049348),(300,2150190453584401461496005454520324),(301,1031437027898433672),(303,89464348038143194538647559),(307,172884213794315999365151217887529065201710),(308,139103590686884),(317,257522057164172480027539349524),(318,2535563669437339004807910919413766),(320,1135023665604993064),(321,8486470664935945076903),(322,1035923583082487942),(323,1035927981732978822),(325,4685936921012873895977),(328,32439284269078),(329,76169374120719644240347284),(330,16912449632),(333,7859069664260306305052),(335,257503921063106825663432237064),(336,1040455773166641329),(337,824256600089084054),(340,136349240819719),(342,140204377382940),(344,140751247114413),(352,262470492148165809932799000625),(354,38085074311363111413989420),(356,1261030437329993745),(357,833265997897203765),(358,1441205211233648665),(361,1153061709118447799),(362,67103315912816914985099409),(363,38388006882169101574660118),(364,102266259734690),(369,1387168612170965012),(371,140752589643936),(372,105016045478050),(373,968375085693083783),(374,1139548711078764750),(378,122056328028307),(379,1008923978503266390),(380,138554371768461),(388,117111143178387),(389,13208337187768711503919),(390,124825649438156246720233486),(392,101165808427143),(393,138552828133500),(395,130870131137938629398536230),(398,9408654724793481052317),(423,1860040528281354290),(430,122060220711065),(438,4686035996358532849689),(439,314474553005990655441970348076),(449,828762948898177174),(451,16711123040),(452,16711491636),(454,136354543165644),(455,136899399221272),(456,16711360564),(457,118211393142937),(464,1153060604975890594),(470,4685896367175616430100),(477,15503483006),(479,31133566376633007601950745),(480,1035923583082487951),(481,15385134030717125541914),(482,21103644608692608973194863281422131204),(483,2576140869556192473976843096408108),(486,1126023616599310493),(489,76168968238295280820322444),(493,1139514621251829917),(498,114362498097287),(501,123709488152729),(502,1720444885033271351),(509,1878070867561734170),(510,314473646274736963223181254703),(511,702645113142911000),(513,1148522920622260386),(518,4685909891718528278550),(519,140202431144086),(521,16980377696),(524,67102135271651103778979985),(527,80273342496835),(528,32040223973969267557703684),(530,14906410433264178503712),(532,887298196832829572),(533,896305396087570564),(534,950348591616016516),(535,124804368744580),(539,1459212463857246217),(540,1459221259950268420),(543,4686035998008270110745),(548,117111746887813),(549,1031444175261311109),(551,1026937276964839556),(554,4686035998007800348697),(556,886463599641382996314285588558),(557,1468229558850871302),(565,114363102429319),(566,6641530511650326749316),(567,314474552969070140199497277476),(568,85772108308513),(578,1117016414928412825),(579,10330568516987066195975),(581,3468379716618840866835),(582,15053020595190753755202),(584,923326993851793540),(586,932334193106534532),(588,986377388634980484),(591,1459212464192790532),(592,1585320401457225760),(593,31434358890913976117501960),(594,139104060399804),(596,9371981930071911170222),(600,14093884498192760496175),(603,14020912673431214268436),(604,108211478896886720404004943),(613,1535796199658266644),(615,1139528367697264668),(618,7748194942240954539450896461873196),(622,3209972179399069605907),(626,981899629007347752),(627,136904298971343),(628,555406626740433578801424519068819323617297),(630,15975335260535250034708),(634,15385543881375779037225),(642,886454532439467932373360123908),(645,1474612),(653,4685896367175616561172),(655,140752589668385),(663,886396504000112941366606348311),(668,1441221706256932893),(669,140203706269883),(670,510088727061914898414886371472),(675,67103426737417438857805974),(679,7859114702455671259283),(681,8412152194057900466201),(682,4685927890723740713001),(684,59244043621148172366184581),(691,7674624745370176069774),(700,140203236532443),(703,269902968640612919904559448092),(704,17114603665),(705,307041169597786374370585231388),(714,140204712960188),(715,1153061707238965410),(717,1153061706232332450),(722,1148554259522642124),(740,762603104460553606615871422470),(744,262474421489161483201370275844),(746,15436906723),(750,127001042673703),(753,279245718563242001),(754,279240770760900616),(755,14906410433264178528288),(757,136903425769556),(766,124825465155388385798840342),(769,7261635009754919340917610303512674),(772,127005875118215),(778,3210012722242485690388),(782,262475026394806660183716544552),(783,3568500365629886830936063148034636856047058948),(784,140753462198417),(787,1144040762948034725),(788,63140865323839464507713281792051175428),(789,140754602909886),(790,9335083925129450070164),(791,1387164214124494889),(796,1639370194458083372),(797,125909249728645),(805,12618144956902430924870),(811,15385134050510213914643),(812,1648386740299874350),(818,41407996965785061592080406),(820,21103746043025966528323443807335579714),(821,3800484176835083935785),(823,1144045712428351662),(827,38388006895679899986894865),(837,13208422760010325221414),(838,1540298698364862486),(840,8377363106487111451337596602859560),(853,140754199945369),(856,1040432681274671254),(858,886396201694690895436865437737),(862,140200551743650),(863,8523220015354763034774),(868,1012719580152844817852717539348),(870,1144052860663316666),(874,9482766002593493065876),(875,139103322153165),(876,7859159740101682143365),(877,139105000087740),(888,1157563659545428159),(894,17114603673),(895,1148555359436914863),(900,140204444491921),(909,175924612145169),(910,819740902477799478),(911,175928370339857),(912,32947139744644019507281964),(913,1823994134176776196),(914,1842008532686258180),(916,26297272838396777641328665),(918,17114603742),(919,3210116313280386867225),(920,3547445),(921,1126024165952250003),(923,123709756727446),(924,123708816695429),(925,9445746390014926520348),(927,3350799),(928,3481873),(929,1769972931565568044),(930,2535563667321644799294094920695812),(931,1720550988039798831),(932,3350805),(933,25994340200031293565616132),(934,959353042561581201),(935,3350807),(938,27917795360),(940,3514649),(941,3547417),(942,3219739),(943,29318738738110273448755220),(944,11806353090425982754833),(945,3350811),(946,1148557008099885213),(947,3350821),(950,779210707002597512),(951,9224371949235441213587),(953,3449129),(954,3481897),(955,855785096552194183),(956,3547433),(958,14352044320389790793794),(960,14499618272979467206722),(962,1842030525603495980),(963,4686035998007800291353),(964,14942340130748496445506),(967,1121500773102297223),(969,169328750534676),(970,169882936098924),(973,139104060465340),(976,3137847),(979,3547447),(981,3800421137435417001991),(982,108210667240147478122979360),(983,80273342496875),(989,3547457),(990,959370085461631123),(991,15237402456538739040278),(992,3252549),(993,3318085),(995,3252551),(996,9150544413602230616196),(997,3252585),(998,3318087),(999,2150170653798176453410861072367660),(1000,756685010740740136),(1001,1026900988382969956),(1002,14610298737421724516418),(1003,954843394345042004),(1004,1134987379439861884),(1005,1143994578694602878),(1006,77380661434337277001351325),(1008,102266460979345),(1009,29319919505397767626555414),(1012,3136185205853278904337),(1013,11807303344999421444116),(1015,3449175),(1016,8265100695865148883040),(1017,140752589529248),(1020,140203236532407),(1022,311992929976338370547801489474),(1023,67102135271651103980306574),(1024,963850593599782998),(1028,3514721),(1029,819735405523927094),(1031,1035908187637710950),(1032,684627416702812184),(1034,3416421),(1035,3449189),(1036,3481957),(1038,33249260523574189116170278),(1040,3449191),(1041,3481959),(1042,138550612819992),(1046,1008886589873487968),(1047,140752589553821),(1048,138555176239228),(1051,1387164214258737193),(1053,14698586308),(1054,74960116241685743234367636),(1057,657604719426961424),(1058,104465954168995),(1059,75567014310889463180001434),(1060,31435797858557162812678176),(1061,127008693756039),(1062,3691760066859960817737990987767833),(1063,117108861206662),(1064,6247244621162274576897000062631940),(1065,6247244621162274576897001472032774),(1066,125908377272456),(1068,4612235513110284541984),(1069,136354073264332),(1073,117110270566547),(1074,125909181988997),(1080,85771571437601),(1082,1116993323170717828),(1084,1121512867729408024),(1094,314474552710761668426156384304),(1099,1013406683718885509),(1100,93393320049403090404974596),(1102,1139541562978214096),(1104,548888),(1105,3210116305033915244569),(1112,169328750534692),(1116,2029380556482165260308),(1117,3579060193707361017881),(1119,8744738593318865789014),(1121,88515182559248),(1122,14093884496543895789647),(1129,16711606425),(1133,9150409305613543809165),(1135,28412966733120985182158868),(1136,279253417023766550),(1137,84628386433217748785111057),(1139,77380550641284494938177735),(1140,14942245541958624911366),(1141,1148541615004549255),(1143,9445872507300859060397),(1144,140752589611216),(1146,15200572009439448866836),(1148,2941237),(1149,954848891298914388),(1150,7896021699202881994838),(1151,116558702551137),(1152,1139547610023682263),(1153,8301958157414907936913),(1155,1837528577726857282),(1157,1135023662652203037),(1159,67103057689934427164221585),(1162,122060220833954),(1169,732894054785826105828500078600),(1173,139103322226896),(1174,614073272251889608575939674257),(1175,115461750888651257893732446),(1179,38386973832962032082821142),(1181,10920940921525658525704),(1185,1491011),(1186,279245718563225617),(1198,140752589611215),(1200,8449613206687674122437),(1204,3984960646211910934569),(1206,238718271262851104),(1207,986376289861664908),(1208,1720444882952609847),(1210,136349240836228),(1214,28412966733120985450618902),(1228,8301823051074750234764),(1241,15089828501747556081668),(1246,208915598770235),(1251,10330568516986596392967),(1253,855784546662424726),(1255,175928370511897),(1259,12618036870511105556559),(1260,14093884498192760496183),(1261,29319919473846178935898120),(1262,855785096552554646),(1263,6936804533563372576901),(1264,1720444885033271358),(1265,1540282755446382614),(1267,1955517018993661739016),(1268,3136315825087020564500),(1269,3209981195944173182996),(1270,28412966809682178847457288),(1271,1387155418031472665),(1272,1387155418165714969),(1273,140202162667727),(1274,3383639),(1275,3383607),(1276,31132127499066211769253910),(1277,25691961310803128658108438),(1278,3416445),(1280,262470492037476332793191866409),(1282,1441221702901375008),(1283,1860056471401062422),(1284,136905104081092),(1287,959355791609110678),(1288,16846069908),(1290,140754603188429),(1291,140202162667673),(1292,3383679),(1293,208923115102330),(1294,6936791011218812985484),(1295,954847243776589908),(1296,123709488226454),(1298,117112082702469),(1300,2287643989510319243286),(1301,140204713124076),(1302,1067469668241670228),(1304,959355791810437268),(1305,13208364209916567396422),(1306,117112082702489),(1308,140754199961781),(1309,117108861280409),(1310,125908376854661),(1312,1121496374854353048),(1313,9445881510652762488994),(1314,17114833145),(1315,7932847631706153353351),(1316,123315045764145495258267714),(1318,1148519072331514006),(1319,1148519072331612310),(1320,3416405),(1321,14499438108649850052614),(1322,2629941),(1323,127008023134358),(1324,10330559516384881221654),(1325,115465033918161135642271766),(1326,14295908557),(1327,101715093651496),(1328,959367338091888793),(1329,122060220317831),(1330,17114521735),(1331,1720444884831944759),(1333,62870636630565721706995752),(1334,9408956471458153259031),(1335,2629943),(1336,12986944728737727643665),(1339,14295867540),(1340,8191061518541202309262),(1342,17181712544),(1343,3837107434709196111889),(1344,1116976830227316788),(1345,10330361346456203501573),(1346,262470492037476332793191841836),(1347,846777897163399315),(1348,959370087072440467),(1349,122060220833942),(1350,968383332164452484),(1351,10330415394599735599109),(1352,1031441425811013800),(1353,32039670540121858879045636),(1354,124834577955048838641868832),(1355,1117010918779699332),(1356,707149264069992583),(1358,105015844151461),(1359,3416373),(1361,140754468577468),(1363,175924880678944),(1364,25692699239112873404039188),(1366,257522057164249056065618214932),(1367,14430126215),(1368,139654687866976),(1369,117111142981785),(1370,824258247879999636),(1373,25388807397082652290990086),(1374,1134990675491332120),(1376,936836693155217543),(1377,1031448024155627655),(1378,8301994186211859808392),(1379,886471457400942560273295024160),(1380,3383655),(1383,950360688727212182),(1384,1878047778421514260),(1385,140202833739929),(1387,1144045712428294318),(1389,15237582613719651172374),(1390,84122774044758),(1391,15369781453),(1392,3210012722242485747737),(1393,196271215165548),(1395,15089733919008555704326),(1396,30528586917451534510006291),(1397,720660063086346385),(1398,9334863232799689334808),(1401,9187433413538822389784),(1402,1121498015665127448),(1403,9187433413538822406168),(1404,1396185707164614694),(1406,16711491737),(1407,571987392601571360),(1408,15503999183),(1409,828750302903738501),(1410,2629929),(1411,15369674915),(1412,14295670931),(1413,125909249728676),(1415,13758922888),(1416,14295867528),(1417,828748653367836820),(1419,14698586260),(1420,14295908485),(1421,274854729019115366590001463342),(1422,140202431127709),(1423,1724930340168548422),(1425,2535563670948496234285804477055005),(1426,1724948479425716256),(1427,8449437548707872874653),(1428,1139514621721690274),(1429,169328482099236),(1430,1387137825576951828),(1432,13960249479),(1433,12618144956902162448454),(1434,1126021967331868829),(1435,1040435979809603719),(1436,1441221703438303264),(1438,314473646274736963220564008998),(1439,1396149973036736550),(1440,13134545706772720951337),(1441,828762948898046100),(1442,10330415389651463372805),(1444,3514711),(1447,1860038328989663302),(1450,1031424932129742981),(1451,1396185707164639270),(1452,9445872477612233072813),(1453,9297816612371348332629),(1454,3468379728164182761491),(1457,7674638264415596716168),(1458,279252317310812180),(1459,16980418723),(1460,9445804942310728138925),(1461,11843381705806361255968),(1465,176480005865580),(1467,16711950520),(1470,14698602646),(1471,14631444613),(1472,1787965337157812228),(1473,9445868003702573760684),(1474,9408839379524223475862),(1475,10330613552982870114321),(1477,115457101795687044351639596),(1481,31133566412661804285370376),(1482,846777897297813668),(1483,487301963811353673864738312059618219671556),(1484,1819524075560099884),(1485,1121496924677243028),(1486,1783483730447679532),(1487,15385147566807795408964),(1488,851279847053607069),(1489,117108257136773),(1490,141303955308668),(1491,122406174444903459155230726),(1493,26296165957176866208161800),(1494,12618036868861837647879),(1495,10957834409676634619940),(1496,828761849185280148),(1497,11363577184513824161817),(1498,1121499673590669476),(1499,1540282755445891091),(1500,136349710696585),(1501,1121500773102297238),(1503,7932955736241568268441),(1504,1720444882952634419),(1505,123709957578897),(1506,18740379517029239962648584),(1507,25388475337674377253666820),(1508,1265558230038773780),(1510,1134992876326625365),(1511,3578947602616963858461),(1512,4685909891718528278553),(1513,118854636663162253121731854344),(1514,1148555359906676919),(1515,7342659925882862485639),(1517,21476401184),(1518,38388006936194704312893469),(1519,3449113),(1520,2629913),(1521,31133308234798268361678855),(1522,1126026365982359730),(1525,4685936918815998140441),(1526,15369609380),(1527,30528955852337957577236509),(1528,2072825),(1529,14295908373),(1533,314470321470415540720478142508),(1534,4612167960768899620905),(1536,216190375977730056),(1537,1819512527802261548),(1538,139104865665236),(1540,1153045214095081632),(1541,828750302635278469),(1542,140204377366732),(1545,846777897163235461),(1546,1387190605624811561),(1549,1022418282630906004),(1551,1013430327111630998),(1552,959367885968556165),(1553,9335034403677772824780),(1555,1076461478293684399),(1556,828762948898250902),(1557,4685968442362444513312),(1558,14905469169393964777511),(1559,13208364209916567396390),(1561,8301827554674377588872),(1562,6936718953624775065733),(1563,1071978770998018193),(1564,118211594346631),(1565,6494006103054195196039),(1566,954848893111279751),(1571,1720444885033402430),(1573,9445881505702342918306),(1574,140200014946457),(1575,140752589643991),(1577,16711606441),(1578,123709488226487),(1579,1026937276561793160),(1580,25994340335139282386731012),(1581,136354475253845),(1584,139102919516317),(1585,118209647976595),(1587,127008962633926),(1588,779210706197250184),(1592,1026918033095172228),(1593,117112082702493),(1594,127008492937429),(1595,108202698242201285109932073),(1596,7563957791726800871560),(1597,136354408882380),(1598,1117010919182401686),(1602,7674638256169058181253),(1603,779215654804922503),(1604,981902929958592674),(1605,14899929223),(1607,2150158270771006118239079124811820),(1608,13023973324872827199510),(1609,25503432811),(1611,9335115446478148223133),(1612,14430150804),(1613,118211795656861),(1614,136353871487108),(1615,1040432131183337622),(1616,1720444884831576111),(1617,828750302635261968),(1620,32039854998555396720312336),(1621,127008023117960),(1622,1860056471401119795),(1623,3099395315889445421062),(1624,140204712845519),(1625,1153061709319749815),(1626,9297969744653746610197),(1627,1396146124343336982),(1628,1148547662855405744),(1630,10330559509787811454981),(1631,631418941572030871145016434838),(1632,886471457437845056170932953120),(1634,16644784337),(1635,720662262310944901),(1636,210015244607582),(1637,63473212927221098099327446318045315116),(1638,13134550210374361849933),(1641,140203236540631),(1643,1711436586065633325),(1644,175930383753248),(1646,108312969494662),(1647,136348636086288),(1648,175924612112401),(1650,89464348029139843910148101),(1651,127008023158934),(1652,17114833084),(1655,140203236311206),(1656,68916594074378699415814276),(1657,115465402853036562720612384),(1658,968378385771675814),(1659,4685968444562810036279),(1662,127008023109777),(1663,923334141616988300),(1668,9334908288592877338781),(1671,1153060608197230779),(1672,1819512527466668073),(1674,140204712566957),(1678,572024229194088480),(1679,9150521906049991196817),(1680,1116972981131706408),(1684,1148548762098712766),(1686,1148554258851471495),(1687,4686022494353596063769),(1688,140204713115831),(1690,9445881514501657575622),(1692,8338914727846705537171),(1693,563017030878871584),(1694,122408425186410819356295234),(1697,15504023757),(1698,1004420928631717972),(1699,2089209),(1702,1148536114828992693),(1703,1130504673687797908),(1704,8523395679381877997718),(1705,1720444885033402462),(1707,968375085693083784),(1708,571987392802979862),(1709,7859258840735571787910),(1710,118211795656837),(1712,13758505093),(1714,14430126287),(1718,118211459817607),(1720,1135023666544517174),(1722,7564011834922329342097),(1723,13288743047),(1724,936844940499099788),(1725,140754603163823),(1726,1135033556780458069),(1727,64382089111547529435299997),(1728,1396172513025081391),(1730,3813571725788089097428966604677465285943738412),(1731,1765480330611507246),(1732,175924880547857),(1733,118207768854673),(1734,140202431144134),(1736,140203236540614),(1739,950348592085876873),(1740,1144052860663316671),(1741,1062963875027329157),(1742,6308091860250353609142682482032660),(1744,1720444885033271343),(1745,1035950524204638342),(1747,828761847977156741),(1748,756688860172288040),(1749,139105000063201),(1750,140754468946149),(1751,125907840303268),(1752,6789226075723727536263),(1755,16980582584),(1756,7932991765588678590617),(1757,17114800312),(1760,101165338599559),(1761,828750302635262087),(1762,62870636653085369849487496),(1763,125909249466541),(1767,6457112614906776092808),(1768,824251100920053800),(1769,118211795796118),(1770,7859128219301800099880),(1771,69520245219352135872135336),(1772,139103590686896),(1775,14430150852),(1776,15369674962),(1777,1035925232349929606),(1779,8449437547608159789189),(1780,140204712902818),(1782,140752589668512),(1783,12617964804669589348377),(1785,169328482099220),(1787,11806488217656794357777),(1791,11437553339481138307113),(1792,9298280511169976664088),(1793,17181712606),(1794,14295474309),(1795,123709957996689),(1800,140203236540623),(1802,1153061707440578750),(1807,140754602811582),(1808,15101313184),(1809,15101313181),(1810,15101255837),(1811,13134550210372281212969),(1815,118211594543254),(1816,84122707067025),(1817,572008833413857312),(1818,4501446951832146821140),(1819,1878056573507805204),(1821,279253416822439958),(1824,8052809885368284702762095335383058),(1825,1139536614907093149),(1826,1720444884832075831),(1827,14020966716627682312237),(1828,17114800353),(1831,122060220833927),(1832,309517049491862665987245850668),(1834,2040033),(1835,139103590695076),(1836,118211594215559),(1837,38387195256953955764576297),(1838,1720497661725876279),(1839,1396185707164614678),(1841,10330613552982870097937),(1843,17114833101),(1844,1616862088905768998),(1845,15053020599039514230850),(1846,14430150861),(1847,118211795460249),(1848,13893140616),(1851,14430101639),(1852,720660063086346375),(1854,175926021431321),(1855,15101255815),(1856,123709957972128),(1857,125908376821907),(1858,15369674900),(1859,968373436022988947),(1861,9445804952206936891567),(1862,125909182128261),(1864,1261023840260243476),(1867,1400686560898859058),(1868,130857387614374),(1869,123709957996701),(1871,11437553330685045284889),(1872,1013431975908941852),(1874,175928370511901),(1875,15369691349),(1876,824256599484973119),(1878,8449559153044570308740),(1880,136904298463377),(1881,1139536064413335652),(1883,828762947488784519),(1884,8301863581822666064020),(1885,1148518522240155798),(1886,936861435589664925),(1887,8265109703064537825376),(1888,1116979029653635204),(1890,1013411083510292628),(1891,7932928714642126086279),(1892,9408978992213727133853),(1893,14295474323),(1895,31433842382079911780335633),(1896,138555176222816),(1897,959381083127947397),(1899,1265563178176782358),(1901,9408654726442077364369),(1902,28412966877236173258014740),(1903,140754468380845),(1905,55617266207344130883035289),(1906,196266382622740),(1909,1076486769141743812),(1915,1117016417277452492),(1917,959366236768223379),(1918,13134568225872583925796),(1920,10367642179909597126688),(1922,6789122479188201341073),(1926,136904298651829),(1928,101717107875892),(1929,828762948495523990),(1930,8301827550826086908040),(1933,1116994424628510761),(1936,7932928713543084351635),(1939,1130525566690705558),(1940,140204444491960),(1941,14093884498193632993367),(1943,4686035998005652791334),(1944,1153045214564819104),(1945,1153061707440578720),(1947,1720444884026613847),(1949,2576128491667288936085707345477676),(1950,1387155418434150425),(1953,124808865546388),(1954,1157562007659970644),(1956,1116979029519540358),(1958,8276094660117651752209828521984032),(1962,3136225744847934586905),(1968,1010197459362780702218998349890),(1969,936844940499099784),(1970,1008926177124515936),(1974,1022632168259496368033604354070),(1975,122060220588179),(1976,11363649242107862130708),(1978,1139511872942481555),(1980,824258249356419222),(1981,103915929854108),(1982,119687567288493311217205314),(1983,16711139452),(1985,14295441541),(1989,828750302635253896),(1992,3800484172986658979881),(1993,136349911621717),(1994,7859141725702904152197),(1996,15237433991081509568537),(2003,1013411083510292616),(2007,125909249466501),(2011,7748456756011550802067),(2013,4685968444013389733913),(2015,707149264204210309),(2017,1153060604506030237),(2019,115465033918169381509677135),(2021,53803323994527483543601180),(2025,17114603677),(2028,1387164214124453908),(2029,16980385952),(2030,16980385945),(2031,140202833854624),(2037,227056332455986),(2038,1387137825308483604),(2045,139103590449316),(2046,139103321694361),(2048,855785096552431751),(2060,981897982156013608),(2066,59243416400319521383055493),(2068,8264952076524132671509),(2071,13134550211474074664996),(2073,88520953921552),(2077,10330320810210796642311),(2078,8264848494286016135264),(2080,136904298651817),(2081,1031427681043259561),(2082,105015642783906),(2089,6678405983748827086872),(2092,1387164214124494893),(2100,1008906931979452512),(2110,136351724003460),(2112,1116978479696093205),(2116,136349911851093),(2117,136349710737540),(2120,255044968012293734397450125334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753081 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f42135c45d0725 0x226a13fc6d90f7a 0x4ec285429b8536 0xb0e2cf84e6857f) (w 0x1be2172c4f31255 0x165a177c6631d16 0x111c48e43058b6a 0x1b8c1b78ddf19ae)) (q (w 0x247c489886110da 0xeb41f986b3000e 0x24440ba8a8b0b0a 0x143c29280f902da) (w 0x2fb43668be4863f 0xd0c1cf828305a2 0x1cc41b58365044e 0x16141d683ef063e))) (q (q (w 0x5b448881751516 0x351c4948493000e 0x143c29280f9124e 0x7d40fd829a8507) (w 0x78c28785250506 0xc243e84283924e 0x143c21d8d5d155e 0x249c141850b03c6)) (q (w 0xa6e2ba88bc8507 0x29dc09dc50b0276 0x1394535431f924e 0x244c5c0806510ee) (w 0x26c10080d48643 0x170426c80c310ee 0x244c19283211efa 0xec249849d1242)))) (q (q (q (w 0x18a2191c05d028e 0x158434a801d13ae 0x2a7c4fe836506d6 0xd6e3d887b313ea) (w 0xd9459683471739 0xc8c190880d0e62 0x273c20e83250602 0x124c003891f06b6)) (q (w 0x12740fd8575117a 0x51c01d89131242 0xd1c1808d848643 0x15844e7841d0d2a) (w 0x27d43dc83650fd6 0x1d4c3a88759153e 0xc840c3432383f6 0x49c3e883230302))) (q (q (w 0x22f453b80f90272 0x248448981fb0aea 0xc8624e8007123e 0x226c2ba82211179) (w 0x249c18f89190642 0x4b428542838506 0x249c14181e2825b 0xc7e2b689268507)) (q (w 0xc7c48b812f0535 0x16b480c4321924e 0xe062878a8b1c5e 0x375448880f30a15) (w 0xe040a1817302ea 0x3754520417383f6 0x16d45458e4f02ea 0xa0c44d81731252))))) (q (q (q (q (w 0x5ce190831f122e 0xa6a18fcbbb0a15 0xa6e2b68917163a 0x6be0f581af03d1) (w 0xfbc2058ae11221 0x49c3e880b9035e 0x7ec2ba88bd0272 0xa6c80c813b0b6e)) (q (w 0x4e62b689171232 0x4ec0d7c5710645 0x1c48f89211226 0x3e42b689171232) (w 0xb7c3ca87ea83d7 0x114c00e846e8537 0x2e64542836f0e46 0x15c41ad841d0536))) (q (q (w 0x11541f983f90ac2 0x4e449486b30276 0x61c0a1814b028e 0x15b448b81eb0302) (w 0x247c49089131232 0x5cc0fd80f9000e 0xa0c49383211136 0x4e464c82808273)) (q (w 0x226c1b689108277 0x24644948da91ba2 0x16dc49441738b0a 0xa061aa850a83d7) (w 0x297c6e181ab032d 0x23740f681fb1136 0x297c35641ab8a16 0x24445f581ea8643)))) (q (q (q (w 0x144480c86ad074a 0x226c003891f0a4a 0x61a0f5c50b0642 0x1072190c1fb0646) (w 0x434190835b0536 0x15c4542848d1366 0x11541f983f90ac2 0x244c2db89290d66)) (q (w 0x12d4003891f1242 0x38143e8429b83f6 0x22f424687250076 0x3f4084810d0ae2) (w 0x7ec14d856111be 0x12d42c289211226 0x1adc2e786568537 0xd8c16e8a850472))) (q (q (w 0x1d243b3811b0692 0xeac6d8411b891a 0x843e88b2b1222 0x2484489811b0032) (w 0x46e44d8007123e 0x8e63f58c8f06c9 0x105c20e83010236 0x1fd43f687bb0e62)) (q (w 0x158429985750ae2 0x8e208dc9211226 0x8e620b841d0602 0x15d445e88dd141d) (w 0x14742c2811b0286 0xa6c44d84b50d46 0x246429285010a26 0xb40b980e88237)))))) (q (q (q (q (q (w 0x7f445e88770b6e 0x226c08d81ed03ea 0x406426984c70536 0x14ac29285110a26) (w 0xa0c49388dd03d6 0x78c09d89190272 0x2f6c1cf402d924e 0x3eec43689110f76)) (q (w 0x12c026889b1e56 0x135c24083e50c9e 0x11846a384e31252 0x1f4435190190172) (w 0x38142928b171d96 0x4ec48c802d0506 0x245c2ba88bd0272 0x5ba074c9270ada))) (q (q (w 0x9fc80c8ba30062 0x2a642958b170fa2 0x21dc44d835f05ea 0x7b40fe81fb0356) (w 0x15d448b88bd01d2 0x4e401682830ada 0x1c1c70f402d924e 0x46e099844881d3)) (q (w 0x4e60f781090fd5 0x4ee04d8d7907b5 0x142a0b7c3dd0a15 0xec428541738476) (w 0x78e1ba850a8357 0x142a0f5c3790a15 0x2774285423b848e 0x9fe1bb850a848f)))) (q (q (q (w 0x142a141c3a50a15 0xdec2854135826a 0xb761be850a8537 0x142a191ca1d0a15) (w 0xd7c09f435593be 0x4de09b850a827f 0x142a092c1250a15 0x4a428541218242)) (q (w 0x4c6098850a8253 0x142a09ec13d0a15 0x904285435b86e6 0xdce1d1850a8483) (w 0x142a1a8c3510a15 0xf5c285435386a6 0xdde1ec850a86eb 0x142a121c2430a15))) (q (q (w 0x92c28542498492 0xde61af83bc8497 0x9321bdc35f076d 0xd7c128424d86be) (w 0x94e1af825284a3 0x142a1bec35f07cd 0xf84285437186e2 0xe4e1ef850a8703)) (q (w 0x142a1d1ca350a15 0x2ed428543a5972a 0xec65a1850a875f 0x142a1dacba10a15) (w 0x28e428543b79736 0xef6609850a8773 0x142a1e4cc4d0a15 0x2ec428543cb96b2))))) (q (q (q (q (w 0xa4e149850a879f 0x142a1e8cb290a15 0x306c28543d59852 0xf66639850a87af) (w 0x142a1eecc630a15 0x289428543df9a2a 0xf966bf850a87c3 0x142a1f3c78f0a15)) (q (w 0x353428543e99b4e 0x108e64d850a880b 0x142a213cb270a15 0x379c28544479d0e) (w 0x1136355850a8893 0x3ab222fcefb0a15 0x3574285446986be 0x11ce76d850a88df))) (q (q (w 0x142a23acedf0a15 0x390c28544779ab6 0x124e790850a8913 0x142a24dcf790a15) (w 0xd7c7bd44af96aa 0x131e4e5850a8983 0x142a264c35f2051 0xc7428544cda0a6)) (q (w 0x1346543850a863b 0x142a269d0430a15 0x121428544e19dc6 0x13967ba850a890b) (w 0x142a11ac2350a15 0xd7c57644e79f5e 0xe861d0850a8a1b 0xd228acf0d0a15)))) (q (q (q (w 0xd7c236403586be 0x14661af883c88db 0xf4a293cb090a15 0x1b5428543d386be) (w 0xc26184850a8a7f 0x32d22a5ca890a15 0x2984285455186be 0x15662ac850a8ab7)) (q (w 0x142a2aecdc70a15 0x3c428545898c5a 0xe0e1c1850a81e3 0x2a422cbcd4f0a15) (w 0x79c28545b986be 0x171e412850a83cf 0x142a2e6c8fd0a15 0xd7c49645d3956a))) (q (q (w 0x15602a850a86bf 0x7429086951765 0x1c4c2450b803e 0x1e42e645d99316) (w 0x27822e6c191032a 0x33e35986e5019e 0x12ce04d843d0965 0x176e2ec80031329)) (q (w 0x177e1a983750535 0x1f222dac5b506b9 0x2f7c0d445f19c0a 0x6a63d887b513ea) (w 0x6a47528aa71731 0x16340fa87890faa 0x122a0d4c5730ac6 0x2e742438b81020e))))))) (q (q (q (q (q (q (w 0x281454183f31732 0x2dac7808ea5154e 0x41e2c681f50352 0x6a654f89fd096d) (w 0x2a2c25bcb1908d9 0x39544ba46058a1e 0x288460f80108c17 0x1cdc00a461188ca)) (q (w 0x39e73680e71442 0x181473f846f0c15 0x1842073c0e70b46 0x384291842902ce) (w 0x143c0bd8f830246 0x3894073446f9cda 0x39e287852508de 0xac5f687370015))) (q (q (w 0x15a4334446f90ca 0x18461018f308c0b 0x2b241c2869318ed 0x1b1c2d586f6870b) (w 0x2e0425087d48c37 0x2f20bec10d02fa 0x1c4c22640bd8006 0x1e40b3818e8c53)) (q (w 0x4ac08f849080f3 0x18b66a3899e8257 0x18c64bf84410b71 0x148a320ce8512fd) (w 0xd6c324cb0b0d3e 0x25fc22086410d5a 0x25fc22086488c83 0x11fc45f85ee8c93)))) (q (q (q (w 0x148c157869f0906 0x1ab432485b91076 0xabe320897f0882 0xe44453871300a9) (w 0x15635686a7009e 0x200434182f91581 0x80422c8c850c9e 0xc9444187cd09fa)) (q (w 0x10746708425118a 0x1ecc40f886710c6 0x1acc2ba84f51192 0x351c386899f133a) (w 0x265c45382cb03f6 0x265430b85cf12fe 0x24643898991000e 0x1ab4157899300aa))) (q (q (w 0x2524469856d0d4e 0x1c4ca86170036 0x267438989911232 0x18e200dc6a70e1a) (w 0x3cba02ac6d3094e 0x15b431842af84ba 0x26744c8801b1326 0x266c353870d0e26)) (q (w 0x2654003899a8037 0xa7400f8b4088b3 0x16e672a899a853b 0x2cf43478e690d15) (w 0x190657e899a8c63 0x16e44c881ff0425 0x2bfc522899e8427 0x1c4ca825d068a))))) (q (q (q (q (w 0x266c1d581ab1292 0x2674320891903da 0x84c4ce8db70426 0x8c28242139336) (w 0x14161a28f711682 0x1ad200dc6410035 0x27dc5648b3f07e2 0x25a441b86370f22)) (q (w 0xfa456e45b984ba 0x6c0d582130b9a 0xa042a7401b9336 0x2c1c6cb88548427) (w 0x13140c4454f9d06 0x11042f7847f0956 0x2c1c6cb85110d3e 0x12ae6f0854f1d06))) (q (q (w 0x3462e580d10d0d 0x1a7c289863b027d 0x12ac22085230a56 0x1ec7388010898b) (w 0x1444234842d15be 0x148c51e8ecb0d3e 0x11a62628441160e 0x11ae00884e308d5)) (q (w 0xc24583842d0a45 0x2cc2184c44108d2 0xf82235c46b09de 0xc221f0c4e70d3e) (w 0x11a41f0844108d6 0x622184c4411076 0xe7a0c4c5130a22 0xf8623e804d0096)))) (q (q (q (w 0x270202bc05717ad 0x16dc694444197d6 0xf8602b83e088d3 0x135a235c2c10839) (w 0x3ec36444c58176 0x2b9a07dcbdf1c82 0x296a26bc6c9090e 0x153e50c89f50b1a)) (q (w 0xa36146825906cd 0xd921b3c70b1c29 0x92414d45b782fa 0x173672a89248b97) (w 0x246c4928bf10059 0x23e4303402d8b9a 0x1a3c4f783808b9b 0x70a303c6e3125e))) (q (q (w 0x40a31dc097026e 0x1c4470141038222 0x1b0c56f85468c83 0x16a324c6990d36) (w 0xbbc1ed405b8172 0x2e627786431546 0x30606080c30839 0x298a177c57b0179)) (q (w 0x1c8c212464d82ce 0x1cc4ba4657951e 0xa8a039c02d00fe 0xb203fc17704f2) (w 0x242c46b427989a6 0x112c6d742a391fe 0x1a44f3444b8016 0x97c32b44d3821a)))))) (q (q (q (q (q (w 0x19763dd875b0ef2 0x2aa45fd8c2f0871 0xa5c14787c30ad6 0xd2428383f30656) (w 0x105c20e84250abe 0x279c03184d30cae 0x2a7c3d987911592 0x7ec1b587990eb2)) (q (w 0xa5e5f8899a851f 0xb215ec2bd0059 0x124c4ba42438486 0x5a424d42eb85d6) (w 0x5740b389748873 0x95e12b8a288a0f 0x3d8c2398dc50639 0x19b618489b48cd3))) (q (q (w 0xb2338c8791315 0x2fcc1b4407780ee 0x2a7c5f98df286d3 0x19d6255894c8ce7) (w 0x3a6215cc2b90059 0x764644465f8cbe 0x766232850f1cda 0x10741f9832b0f09)) (q (w 0x3b0233eca05082e 0x1a060f481e5015a 0xed2010c021178d 0xd44422839704da) (w 0x286406746879e22 0x25c0158dce8d17 0xedc1e78811063a 0xc7c1cb84cd02d6)))) (q (q (q (w 0x102c1a8828307ce 0x34e04080d287cf 0x21bc23883e71165 0x7b40fa81fd0792) (w 0xa0c79443e781c2 0xf241f388a91166 0x131c05983c087cf 0x3f2c2d4840b03d2)) (q (w 0x7b41a8837f02aa 0xf061f381ef0dc2 0xf061e08351197d 0xd441e08f11149d) (w 0x102c18f89a88783 0xf061f381fb0782 0x378c14280b301a5 0x34e834809702e2))) (q (q (w 0x34c1cb82831351 0xd52069c40b06a2 0x102c0698f110d0e 0x34e465888520d2) (w 0x2a1aac5811085 0x1c2c1b386110c56 0x5c40b583550b52 0x7bc1e080d30816)) (q (w 0x7b41f381f703f6 0x55438488d486ab 0x7bc1e080d306aa 0x7b41f381f703f6) (w 0x26a20aac7f901a7 0x34c0aa800703f6 0xf2406980071166 0x20b40fa801681a7))))) (q (q (q (q (w 0x11c40a988a8802f 0xdcc0f68eb682a7 0x126428a885a82ab 0x4c40908491092a) (w 0x554762817b01c2 0x7cc465415586e6 0x126c2708871110a 0x4c40c6807d0056)) (q (w 0x5ec070837303da 0x174a03ec16102aa 0xdcc7824355825a 0xd5446581f3110a) (w 0xf060aa81ed02c2 0x48400bcdc1002d 0x232c0f988850782 0x5840aa837306aa))) (q (q (w 0x5c438435580fa 0x5541b9812d0242 0x5841aa85d300fa 0xef40e881b8802f) (w 0x13406a407d812e 0x21bc0fd888482ab 0x7dc0fe88a88373 0xebc54e8c3a83a3)) (q (w 0x4941da8099105a 0xf548228401026e 0x26a418f83b10736 0xeba1aac35111ee) (w 0x2646438c3b18e2 0x4dc26683b5084e 0xec41cd83d5208a 0x7ec07088b3063e)))) (q (q (q (w 0x6b40f6835106aa 0xd5600b81d10372 0xed40158dcf072d 0x9fc0f58097208a) (w 0x1334408802b879e 0xef60d6835101c2 0x23dc83481370055 0x5c40b583bd03f6)) (q (w 0xd440e881b906aa 0x9a015c01703da 0x41f2013c0b309f6 0xe5c187802716ee) (w 0x1f2013c351080e 0x36646eb407d826e 0x1c82086a51846 0x10b42488495085e))) (q (q (w 0xed403e907d0932 0x5c40ba835107ca 0x2ddc482407d82d6 0x34c0f6802700fa) (w 0x2ddc45940278056 0x223a03ec02b002e 0x1f603e81f716ee 0xaa013c02b004e)) (q (w 0x2ddc015407d80fa 0xe3404d80d481a7 0x159c82284190eee 0x35627f8905015a) (w 0xed411d84d112e9 0x3541238407208a 0x9c03e80d3120a 0x22ca013c1ed0056)))))))) (q (q (q (q (q (q (q (w 0x54a015c8d503de 0x5c013802b16ee 0xa0c00b802a804f 0xcf417d407d804e) (w 0xa0c00b88b281a7 0x5bc31d4017804e 0x25d2187c6810832 0x35e41da863b02aa)) (q (w 0xe7c187838d0136 0x6fa0aac4ff06a2 0xed404c856703ae 0x75e27f8407208a) (w 0x75c31d907d02a9 0x266404d838c82ab 0x13fc1da890f0166 0x67409281bc861f))) (q (q (w 0x75c187815506ab 0x1f400b81f7111e 0x24140f680270506 0x7ec4d480270506) (w 0x5e0138283002e 0x2a8a013c4f91139 0x2fc44ba407d8e22 0x10a472a890482ab)) (q (w 0x19fc6a3866e83af 0xb3e2148007059e 0x2d6a187c3890059 0x75c41682cf0e1a) (w 0x12b424784ef0fae 0x5b2167c975089e 0x1f6c29281fb01f2 0x202c3568d47009e)))) (q (q (q (w 0x143c0eb882d18a6 0xd245d38d108713 0x7ec1b4884906d6 0x1de4398825f1162) (w 0x154c5a0822f1036 0x107c3d78389005a 0x1f4c0eb882d0862 0xb3c2878007101e)) (q (w 0xda62148801120a 0xda430b83890059 0x10a44828007101e 0x38440082cf0fa6) (w 0x38421442cf8852 0x2ba432e881a86d3 0x2394072822f1682 0x351c40787db17d6))) (q (q (w 0x1ebc0fd8905000e 0x1f4c2148431083e 0xb3c0eb882d06d2 0x24146a3890c8713) (w 0x21321e0c429077b 0x75c41683c998a6 0xe240168369059e 0x10a44828007101e)) (q (w 0xf2401643898782 0x20b4003880f0c2e 0xda416787d303ae 0x25d42148389077a) (w 0xb3c5838428859f 0xe262b687d686d3 0x395c3ec81d7105a 0xda42178cdd059e))))) (q (q (q (q (w 0x5560aa87d883af 0x6e208ac6cb0229 0x1c2c79941b983a2 0xb3e0b58fb683a3) (w 0x1c821b4c5770179 0x194c1fe43bd8c46 0x3b60768d388783 0x24da1e4c6251635)) (q (w 0x100429e43e787ee 0x1006359874687fb 0x1922068c4ff01a1 0x7ec3af442996ce) (w 0x123e087850a88e3 0x1abc1d9c3b30059 0xce619c802c8923 0xb219dc33b0059))) (q (q (w 0x5cc016423d847a 0xea61d4802c82e7 0xb219fc33f0059 0xccc0164335866a) (w 0x226044802c8667 0xb2046c08d0059 0x20c016408f811e 0x1ee03d802c8107)) (q (w 0xb2120c2410059 0x3c4401643a7874e 0x9b6136802c892b 0xb2137c26f0059) (w 0x9dc016427184e2 0x9d613a802c84ef 0xb2043c0870059 0xa9401642ab8556)))) (q (q (q (w 0xa9e153802c854b 0xb2139c2730059 0xad4016404f809e 0xace159802c856b) (w 0xb215dc2bb0059 0xa24142402d856e 0x93e144824e850b 0x942126c2890499)) (q (w 0xa241a042518512 0x2461448090856f 0xb2a1a0c28906f1 0xa241bd42cb8512) (w 0x25d450485ee8513 0xde621581d7085e 0x17bc2f982f30499 0xdee1d986ac85e7))) (q (q (w 0x1ab223fc08f08fd 0x2dda24dc975054a 0x10ac23f44ad8766 0x11fe0bd80e103ae) (w 0x202c17985b90fa5 0x75c0aa83ab0356 0x25d4003880f085e 0x148c1c4447f88fe)) (q (w 0x5ec07081d7085a 0x11fc3578713105a 0x1832070c15512ea 0x10bc32d83bb0856) (w 0x15b40aa43898fb6 0x10ae72a882c8777 0x377a23fc9750776 0x11fe23f87d703ae)))))) (q (q (q (q (q (w 0x7dc263cd890bcd 0x1e1c6a387da899b 0x20441d4880b09a3 0x554305882d01c2) (w 0x1386356847f1002 0x1ecc3a984870cad 0x13746a384f50fb6 0xbcc3e9822f0c2e)) (q (w 0x107c003880f09c2 0x200421781d70f5e 0x38440881fb08fe 0x13a220fc60b105a) (w 0x1c943c583310ae2 0x43407e8a531702 0xc040fd85610b92 0x107c4ba44e9939e))) (q (q (w 0x3466d180d0883f 0x13e42418eeb08f2 0x29fc41688430e26 0x1f4c11786170ada) (w 0x1c270880f05e6 0x107c3eb811112ea 0x10bc0eb815508fe 0x242179c0e11022)) (q (w 0x120c775847901a2 0x75c5bb84f9009e 0x1c4c00382f301c2 0x20b2068c52d0123) (w 0x552068c0d10776 0xeee070881109a2 0x14b41dd80911059 0x2441dc880a8123)))) (q (q (q (w 0xa1424d43bb85e6 0x76c1cb82d1075e 0x126435286f10d9a 0xeec3838223085a) (w 0x24440583510506 0x1b3c21780d10fae 0xbcc4ba800702aa 0x34627089748123)) (q (w 0x75c1bc821f0be5 0x154c2154155885e 0x25d404880d102aa 0x24617980e11022) (w 0x34619f820f1865 0x9cc0484097812e 0x17d421e8c7c82ab 0x76e2fa8445193a))) (q (q (w 0x61c01e801d0361 0xbf40888a5906d6 0x24144e283db0702 0x3e4c398875b0f76) (w 0xcec19a82d88363 0x11941398db8841f 0x23c0b481931e92 0x23c240421f874e)) (q (w 0x149461c85f08447 0x1c0c3ee42d18a1e 0xde62d1897e85fb 0x3e2c0ca81650121) (w 0xeee03b809082cb 0x644763811f0121 0x107e6058169032a 0x3d921dfc3f7077d))))) (q (q (q (q (w 0x10ae15f8a77162e 0x68e70281a31b19 0x57e0af81590121 0x242167c517059d) (w 0x29940b18cc70a2e 0x1512216c1ff142e 0x23dc6448f650b62 0x1ec048442f881e)) (q (w 0xc940164479810e 0x119c13b86128933 0x119e5468dd284ef 0x126e232804b1ba5) (w 0x2c3a268c6270499 0xa2409844e1887a 0x592285c18f032a 0x1c3424841659f2a))) (q (q (w 0x145e1d486ac8a2b 0xb406b82f104a5 0x35dc19f805300b2 0x159a029c00509fa) (w 0x40f202cd04503be 0x35e0c8819500ee 0x77e15e82870571 0x552129c33b0579)) (q (w 0x5565278a4d06b2 0x6740cf80b70121 0x1d1205bc1e503d2 0x1eac2bb8117020a) (w 0x2f42818df31f8e 0x14144d084ab1302 0x1dd44118b4910da 0x1e943d38a9f102a)))) (q (q (q (w 0x269457c879f0f46 0x9740d5834502f6 0xdec35683ab1296 0x26b2082c0071346) (w 0x41608281179a8e 0x12f429941e59352 0x129c1de42878a6a 0x41a4822824685e3)) (q (w 0x12f647b824102e6 0xad2282c57b1195 0x311a29ac39705d2 0x214229ec3f90ca6) (w 0x2e5a000c00101fa 0x1b4471a834904b2 0x206477e86370aca 0x10d43c887971592))) (q (q (w 0x8bc556836b0866 0x2f428185cf0c2e 0x2b4702809084b3 0x150c23287f08693) (w 0x26442878ebf1932 0xc2c3e74105820a 0x2fec3728a331aa6 0x17a2185c6b30b9e)) (q (w 0x18dc57186370466 0x16062c68bac8867 0x9da11ec23d0059 0xc244db42778cb6) (w 0x5e613881788b63 0x2c00880150121 0x23bc15b86848017 0x86462540118cde))))))) (q (q (q (q (q (q (w 0xde01b824c802b 0x8667468ac30121 0x1a1215bc4450121 0xbca2dcc4f30c8e) (w 0xe9203bc0770106 0x5dc1c142f382e6 0xbca1c1c49504e6 0x2642179c4950726)) (q (w 0xf8c182439383ca 0x15341a745e79546 0x1536321800a869f 0xd9c2f4c62b0015) (w 0x2d400545f38e16 0x1adc1a583c28c17 0x1e2c3ae87430332 0x3c04841998662))) (q (q (w 0x2a004c0130012 0x1c0c6588c610172 0x103c005400f8d82 0x52009c26b02c6) (w 0xbf4764800b0b56 0x6a200ac7031962 0x409205cc793077a 0x5cc12942fd888a)) (q (w 0xef62d0872c84a7 0xe561ca82e90565 0x1da1e1c3931151 0x2a0acc19702b2) (w 0x32c43818a150c36 0x18361a981e2881f 0xe2603d80870711 0x80404c833901b9)))) (q (q (q (w 0x5e434c86fe81bb 0xcd413882ba82f3 0x34d41078b688673 0x196c2d4853b1486) (w 0x35d22bcc70b0af2 0x30d414d461b8416 0x5bc2e54623826e 0x92c04082fc8b97)) (q (w 0x146028828485fb 0x4c50b869f15bd 0x1bec363800a8027 0xd9e2d0870b06ce) (w 0x1654207866307a1 0x189603a80908b2b 0x932313c58b14e1 0x4cc070424d9b36))) (q (q (w 0x191e0478b1081c3 0x80463c860b01b5 0x2a324c33f0c17 0x31e4305866389d6) (w 0x10c475e467f867e 0x1a163cd8e568d03 0x1a1e1a18ea91781 0x16cc0d98cff0015)) (q (w 0x101c05982d503c2 0x8040ba83db07c6 0x1ffa059c00918c2 0x13ac05a85670b66) (w 0x2d6004820102ea 0x163c2df867d1cd5 0x186c10d812a8367 0x2cc005809b09ee))))) (q (q (q (q (w 0x4ae0048c61016a 0x22ca0f0c34716c9 0x355a10dc517043e 0x9421042d583fe) (w 0x2a7c3dc8238804b 0x40a11cc7530eb2 0x40e1fb841714de 0x30ac43682ff0429)) (q (w 0xfdc2c786550dd2 0xd140fd8f54842b 0x318433f42ff87ee 0x7b40fe888f0112) (w 0xf8c081816c87c7 0x2fc429682ff1166 0x31842f3885a8207 0x40c4e987031962))) (q (q (w 0x1a7436e410392aa 0x7ec1f188b285ff 0xdac7ec802487c7 0x223a012ca9f15a2) (w 0xc94275ccdf0c16 0x943d9841d1b12 0x27142b5855f150a 0x13de662811112e6)) (q (w 0x209c4368cf31981 0x37c0484567901a 0x943aa45bf84e6 0x7842b5855f150a) (w 0x7842c783ac83c3 0xc9419484ea83c3 0x190c6cd44eb998a 0x10c423e8c89151a)))) (q (q (q (w 0x55c54980df0a42 0x61c02e803d091e 0x1ed454f8a5117be 0x13ac16684710f66) (w 0x27142968c61198a 0x1d3c004811107c6 0x25cc4e2856b1cd6 0x13aa01ec21b06fe)) (q (w 0x163c32a8c2b18c2 0x24081403d807a 0x337c324888e81bf 0x16fc67a4103998a) (w 0x6c452c82ff18b2 0x203402f80650eb6 0x40c26d85c113b6 0x163c42d86431b36))) (q (q (w 0x318466284f7096a 0x25cc29683ef07e6 0x544e9837f07c6 0x2406f821b0222) (w 0xf8c4b989c503c2 0x86c088801513a6 0xf20abc00901be 0x544e9815707f2)) (q (w 0x5600483e301be 0x29443ac848f1689 0x1e7c3d28725153e 0x52410a8d811cd6) (w 0xfdc4fd81e1028a 0x2fc400a403d868a 0x37a473381b6802b 0x5b44aa40df8012)))))) (q (q (q (q (q (w 0x274c64c82d101f2 0x39bc45981fb01be 0x565f880151316 0x2c6463d81d9152d) (w 0x262c004850f1cda 0x48c0e98090828b 0x15bc0a241498a1e 0x153200ac01511aa)) (q (w 0x32c451581130b56 0x2fc400a41138012 0x2c2ea80ec802b 0x17c453b885a81db) (w 0x143c69689f30346 0x262c4e981458012 0x27442ba88d50ada 0x4341e24157802a))) (q (q (w 0xfdc0b680f3087e 0x87c28c41a383f6 0x2420d8c12f03fe 0x255461c81b790c6) (w 0x32740d888b30346 0x25cc4e281571c0a 0x143c2ba88d50ae2 0x544e8856d1316)) (q (w 0x6c604782d482af 0x126c72c84990839 0x7ec54f847f0f66 0x22dc4ac8df3024e) (w 0xea41d988d90066 0x2c643568d4701f2 0x36ea0e9c50f1932 0x19cc43341d98752)))) (q (q (q (w 0x74c2f541e194ce 0x74e0ab85750ada 0x23040938aaf08fd 0x145c2c281e10a1e) (w 0x143c48a8c991632 0x251a093c0090d66 0x256c4c381a30a2e 0x22941d981b0842b)) (q (w 0x74c09382a3042a 0x542b685750ae2 0xd5c1cc412782ae 0x6c6004904505b2) (w 0x3e45d2816d12ad 0x7ec64c86a70a2e 0x145c01e8d7083a7 0x74c4c681111efe))) (q (q (w 0x27044e4897703f6 0x3804356403d800e 0x540ab8127007a 0x25544318466802b) (w 0x339c4e989bf0516 0x38144da8c9d028a 0x244c588d50612 0x8bc7728b40807b)) (q (w 0x5162d6800a824f 0x24546ef843b1aca 0x180a0abc0090a1e 0x13545fd88691042) (w 0x1acc30b85cf10b2 0x85675e824c83a7 0x86e21e8bed0c7e 0xfcc27781d31306))))) (q (q (q (q (w 0x16cc21f800b07de 0x251c0ba81fb0b0a 0x74e4c3895b0346 0x2204319832f0141) (w 0x32246b08b7f1b36 0x322c06685450122 0x251c0ba8b7d03a6 0x256c6a3898f0346)) (q (w 0x55c15185d9130e 0x158401e86cf03f6 0x542b685750ae2 0x4bc45640cd8012) (w 0x4bc46641d3919e 0x16cc4b0421f9156 0x74c093821f049b 0x377c64c843101f2))) (q (q (w 0x74e0048007122a 0x16d417a8cc71519 0x263c6a281ff02c6 0x22943388d71055e) (w 0x3340e982a30bb2 0x1b3c2b68575007a 0x23d201ec009002a 0x25540a18345140e)) (q (w 0xb4467389b501f2 0x37c4e983091932 0xf44e880150b0a 0x26fc63a89bf11aa) (w 0x325c12880d2819b 0x10c413d40d387b6 0x255429186170b9e 0x326416889b501f2)))) (q (q (q (w 0x5446a80cd0612 0x12dc67340cd8a1e 0x6b4287817b1932 0x74e218812681bf) (w 0x26fc18489b50a46 0x143c066810901be 0x2400740cd802a 0x366c6bc80d2801f)) (q (w 0x33f442d86430136 0x8bc53f888f0402 0x246308cc50bae 0x350c633800a81a7) (w 0x118c63080d3136a 0x67404840d38222 0x26c0d08d9b037e 0x3184100885b0c86))) (q (q (w 0x8bc3f440df89fa 0x80409d800a837f 0x31846628cfd01be 0x1f2c3ea413b8012) (w 0x6fc4ed861909b6 0x271409d888f00d6 0x34c08881fb12e6 0xb2444740d3937e)) (q (w 0x6cc3da8bdf0276 0x271400789d301a6 0x4442b5855f12e6 0x262c4df856f11aa) (w 0x5401e89d1019a 0x4ee117828e81a7 0x25cc00789d30222 0x8545f641bf938a))))))))) (q (q (q (q (q (q (q (q (w 0x2fec3034215887a 0x286454f8f3d1fda 0x39ac33e87b10f66 0x18f410a885b096a) (w 0x4440fd81bf136a 0x3c4e98c61198a 0x27144b9855f0ad6 0x262c069856f11aa)) (q (w 0x5401e89d1019a 0xa34054830c837f 0x34445428b9900c6 0x2a3c0c382c917f6) (w 0x2f7c39f8f3d1fda 0x1ecc3da8e6b153e 0x6cc2c78d3d0f62 0x5400789d3037e))) (q (q (w 0xf44e88973138a 0x4442b5855f03f6 0x3344c5856f11aa 0x49c33640a981a6) (w 0x3e40a489bf0862 0x143c2928b190a46 0x2a445980151316 0x1e46638090819b)) (q (w 0x295c6cb8caa81a7 0x85c6308163198a 0x2a4459803d13a2 0x26fc066856f11aa) (w 0x82c57541498012 0x14641678090837f 0x7fc0b18079198e 0x235405488b301f2)))) (q (q (q (w 0x13b210fc0cd0ade 0x180c5df88270686 0x30ac40e83ef04aa 0x19f2128c5cf0c2e) (w 0x2fec7358fd914aa 0x9ee2b5855f0ca2 0x161417a864d0121 0xcbc2aa827b04a2)) (q (w 0x2554095888f03fa 0x190c10a89b50216 0x9ac662800b198e 0x274c63081ff02c6) (w 0x271400a821f001e 0x22cc01e89d112e6 0x3342b788d50152 0xeac20f400f8292))) (q (q (w 0xf45f889c08153 0x2a2066c00f000e 0xcac20a40a982d2 0x6cc4b886e917f6) (w 0x27dc3d387b110da 0x42e12e83f716ae 0x3264095cbf11319 0xdc2f7414981f2)) (q (w 0xde6d686991cae 0x39644098a190d0d 0x255c1228b4102ee 0xefc2c2843108fe) (w 0x24546ef8b191d96 0x244c688b50a1e 0x3c0a48f7f17e2 0x5de0668015007a))))) (q (q (q (q (w 0x38dc4a3879f1bfd 0x3dfc0bb8e6f11a6 0xf400780cd0292 0x9346ef4149802a) (w 0x244c689b7122a 0x52401e800f17e2 0x2fc42d8898c8293 0x377c08481d282ef)) (q (w 0x2fc44c688d7116a 0x3e409341d382ee 0x7f66ef8c990862 0x7f44c7828b15ed) (w 0x8560bd81131b6e 0x74c10a81fd1319 0xf400a814902ee 0xda0a4c0cd001e))) (q (q (w 0x2a01bc70d0c7a 0x224402e80b509c2 0x2a0bbce63030e 0x2a1426c84b50436) (w 0x3fb450281b30b82 0x2a7c3dc880d1e7a 0x5dc3a987590eb6 0x1ab4165817516fa)) (q (w 0x27244bb856b0abe 0x22d40fd89b70aa2 0x5de5f8883117e2 0x154445a813b1061) (w 0x5dc5f889771392 0x35c408589d48277 0x157c28e88d31a8e 0x4ec0bd88a10ad6)))) (q (q (q (w 0xa8a085cbf11392 0x52428e810b17e2 0x5401e800f019a 0x395412689a0801f) (w 0x49c72a89a2802b 0x326421880f9002a 0x2400389151bbe 0xf63898c4e802b)) (q (w 0xf400584f3105d 0x2604066c2c30e26 0x78200ac0150217 0xea44d6894b0d66) (w 0x1ab46a385851caa 0x42c004850f122a 0x3c5f88ed1002a 0x42e21689ac802b))) (q (q (w 0x33d2093cbe119c1 0x2447b7835900b2 0x35840d08d79050a 0x2d4100800b0136) (w 0xb2202cc00909fa 0x2df402c409b824e 0x10202cc00702ea 0x1644a540419cb6)) (q (w 0x3b4404d88850082 0x132400389a3134a 0x1e42020c1171152 0x252c6f983f70d16) (w 0x258c4d2852d0a2e 0x15dc2b28ed10992 0x31a202cc0411da2 0x2661008099011a)))))) (q (q (q (q (q (w 0x22e40a182b1085d 0x7644a580990372 0x22a426483050676 0x1644d680090e0e) (w 0x82420b40418082 0x545f8804080b3 0x1e840674041801e 0x258c4d283f716ae)) (q (w 0x2a44a5825d0216 0x1c4d1852d03fe 0x7fc0b180d68133 0x159402080990766) (w 0x3c5f88ed10aee 0x3b200ac0cd002a 0x4fc7178ea70876 0x377c64c8b1908da))) (q (q (w 0x170a020c0070a1e 0xf400584f306f2 0x260429682c30e26 0x15ec1c340418082) (w 0x1f842dc40999196 0x4436282d90cde 0x13cc03e8dab0982 0x1c161800b0c86)) (q (w 0x24480870f0226 0x10472a80988023 0x412020c015001e 0x1f64c0850f1632) (w 0xf400584f311e1 0x1f603e82c30e26 0x3b44279857b0e75 0x1c4c01e80110016)))) (q (q (q (w 0x26425680990586 0x3c00a804100fa 0x56073898a8023 0x440078e251351) (w 0x1c2c308800a807b 0x2a020c20303a2 0x1c441728c4f12ba 0x562bd801480fb)) (q (w 0x168c46a807d13a2 0x4400789a9007a 0x4655e88a4801f 0x38bc2a0855710b5) (w 0x1f6139839a807b 0x2a043c0870479 0x2d406f409996fa 0x1cdc00540a98166))) (q (q (w 0x2416c40b39442 0x33600483b4816b 0xf42067c0090805 0x2442740d78012) (w 0x3b600483e481bf 0x11ca082c0091911 0x2464b410b8012 0x49e00484768227)) (q (w 0xc7209dc0092089 0x2435f413f8012 0x5de0048fc28293 0x3b220d9c0090831) (w 0x2451d41d18012 0x7660048a3083a7 0x1af20f0c0090741 0x246cb41fd8012))))) (q (q (q (q (w 0x8560048de88413 0xba210dc0090ab5 0x243f0421f8012 0x9160048546847b) (w 0x2a3211ac0090469 0x243b2424d8012 0x9ee004866884a3 0x2da145c0090b35)) (q (w 0x241ca40b78012 0x83e004820e851b 0x15e2147c0090a69 0x242ca42b18012) (w 0xb0e1e6800a8013 0x1342164c58506b9 0xb362708bed010a 0x295c66282091955))) (q (q (w 0x82610b816316fa 0x6540c8811f00ed 0x85e31e84a4823f 0x88e271845d0445) (w 0x251a10bc2171369 0xcf40d942cf91a6 0xb5672a898085a3 0x21a16ccd7d1309)) (q (w 0x69c4e040878676 0xba671189a885cb 0x381a17ac5850b1a 0x6860d08305871a) (w 0x25f20d7c1af0301 0x1ff44f1430d83f6 0x1cbc3c8845313ea 0xa1c210431d93e2)))) (q (q (q (w 0x1d4c3f68183003e 0x44426581a90a42 0x2f42b285770a06 0xa1e27e8d1e8307) (w 0x223a0fcc1f92075 0x12c41e44287850e 0x1d447808a190a9e 0xd7669889d286b3)) (q (w 0x1e220d7c1fb035d 0x5344708c030ae2 0x266c4e2897312aa 0xde645981fb001e) (w 0x9d42058d290c1d 0x14ec05a82db06f2 0x16142c3858b02f2 0x3c4cd803513a2))) (q (q (w 0xcac60041798cb6 0x7ec4aa8379029a 0x266c2c585871166 0x4e45914379801e) (w 0x28642c885930802 0x1e4c3ac87b90ea2 0x4e63a98a9f0212 0x16442c9857d0fa9)) (q (w 0x10658e8040870f 0x107448382df0f09 0x1ee4369853d19b2 0x1d443ac89fd1432) (w 0x17ca16fc6b30ea6 0xe56385840b0c22 0x27f407e80490331 0x1e7c30a8303153e))))))) (q (q (q (q (q (q (w 0x3a7c1fb8d5901d6 0x1263598345029a 0x666359857f0da5 0x1ee43f585c905e1) (w 0x1d4c3ac8a9f0352 0x1cc04b42f1830e 0x2e2039c16b20fa 0xdac2538da1045e)) (q (w 0x2a7c0d48a191fda 0x6ca04bc7530ea2 0x2e041c340b98b3a 0x42409c818700ca) (w 0x223a0d4c1470296 0x262c58881a9060a 0x17427c857b1d22 0x19044e88139030e))) (q (q (w 0x27142c2858d1352 0xac46a810912e6 0x4e6007899b1166 0x25520a4c2750291) (w 0x1c0c4d48cb31176 0x22cc007899b0c82 0x4e44e988d50b0a 0x15d439689a88353)) (q (w 0x4e44e981a913a2 0x274a09cc58511aa 0x266c4e882f504a2 0x945cc41a98b0a) (w 0x4440c385e50ea6 0x7400f89e8804b 0x9411c81811366 0x12343c485030222)))) (q (q (q (w 0x161474d401d8aee 0x266c17a8138803f 0x15c411c4025801e 0x2e042b88f7c8473) (w 0x2e1411e425180ca 0x94444782011a3e 0x6040a1814b028e 0x25544318239030e)) (q (w 0x16144e2897313d6 0x33142c5858703f6 0x6a42b6898b163a 0x4e401289d31166) (w 0x1802128c00f1336 0x196436988b10bc2 0x20fc4d9868d058a 0x12342e883291806))) (q (q (w 0x273c20e8d890f12 0x27d456487b90ae2 0x1d443ac8a9f13fa 0xb162e781fb0ea6) (w 0x26cc17ac5710919 0x5e44df82c5030a 0x7ec4e289730206 0x274c58e858b0b0e)) (q (w 0xc244da899b004a 0x4e40d4856d1316 0x94407e810d001e 0x280420e41799166) (w 0x2a7c3dc85711162 0x2f52181c7530eb2 0x127434e885b0cc2 0x135c0a1848d149e))))) (q (q (q (q (w 0x8bc1bc8303030a 0x27144b981790682 0x162c2c381fb0b0a 0x266c01289d3163a) (w 0x15b44c58309136a 0x22cc00781390352 0xc0e57382f482f3 0x18c181432980be)) (q (w 0x9440bc83290206 0x162c2b6898b163a 0x266c4e289730b0e 0x3c09c81a91166) (w 0x25520bcc02513a6 0x22cc4cd89eb072a 0x274c00781390b0a 0x4440bc89a9004a))) (q (q (w 0x26a4020898b1166 0x4e401289d302f2 0x1c2c28f41398b0a 0x944e981791352) (w 0x11aa012c1390b0a 0x17042508a950ac6 0x1e6454f88090f66 0xfe41f985c90f22)) (q (w 0x26d41ae8139875a 0x27144b98c050612 0x25540a581090056 0x2354012830d1176) (w 0x5e6459800f1336 0x23540bc857513a1 0x190436b838c82f3 0x3c128cc050353)))) (q (q (q (w 0x354a181c1791352 0x28643d98861012a 0x17243c88a9f0e62 0x15ec4c58309136a) (w 0x274c35983ad07f2 0x26a427c89c512e6 0x52c18189d102f2 0x94015810911be)) (q (w 0x22cc007899b11aa 0x4262d4872c812b 0x2560bc89a9012a 0x3042c185490205) (w 0x17042508a950cae 0x1d6440487b3030e 0x17243c88799153e 0x237c1d6814b07f2))) (q (q (w 0x2540d689c512e6 0x301418489b5017a 0x274445981fb0916 0x5e6012800f1336) (w 0xc0e27e833f1a3d 0x74446f814d12a9 0x7ec0bc89d319d2 0x27444cd80251166)) (q (w 0x66a0bcc095001e 0x26a427c87110dae 0x3c4e88c0502f2 0x335c1e34179812a) (w 0x20244308d53152a 0x1e443cc87311432 0xfe41f985710b92 0x25cc4e9843f0d66)))))) (q (q (q (q (q (w 0x237c0a58561138a 0x3c4cd802503f6 0x15b44c58309136a 0x8e20cdc8b302f2) (w 0x15844ed818709b6 0x13a420e418783f6 0x2a7c3dc880d1fb2 0x7ec3a987590eb6)) (q (w 0x1ec42e88b4e83a3 0x1e4c34a861f0ae2 0x7440a3856106ca 0x7460fd88df0296) (w 0x20243d980c10b81 0x26fa11cc799153e 0x8e47ec806503a2 0x40c4b989c5030e))) (q (q (w 0x7ec04a819b163a 0x26d4012800f1336 0x5e42b6898b0612 0x9d475d41d19166) (w 0x8e41b281d10686 0x27144b98103030e 0x2c740a189eb12aa 0x2542b6898b0336)) (q (w 0x5e401281fb11be 0x61e459800f1336 0x223c1ab823d1a3d 0x61c1a0809b149e) (w 0x218c0cd8b1d198a 0x237c4c589550286 0x266c0fd856d13d6 0x25401288b3001e)))) (q (q (q (w 0x2a7c171418782f2 0x133419687b30142 0x1945c08723173a 0x40c06e80b880cb) (w 0x1ac2050c88f09f2 0x2e041428b9d05b6 0xd04034839d01aa 0x1944478f630142)) (q (w 0x50c0a582f100ba 0x27144b988df0916 0x80c007899b09f2 0x25540c389a9012a) (w 0xfcc1fc83ef02da 0x940bc88b3075a 0x1cc05040b993a6 0x6da039c88f19be))) (q (q (w 0x61c17440a19c0a 0x18fc259419b812a 0x27a434086b0836f 0x26d412c822f137e) (w 0x140c0cd838d036e 0x25cc06a80a11316 0x223c10184f9138a 0xdb44aa80730682)) (q (w 0x7dc007899b13a6 0x5e401288b30172 0x35604a81871352 0x1fd43988fed10a5) (w 0x262c28d89e307f2 0x5c468f80a1064a 0x271c06a814302d6 0xdb44aa8073012e))))) (q (q (q (q (w 0x13e404a89c512e6 0x3c4cd81871352 0x223c0bc89d3004a 0x1ce45980b903ee) (w 0x61c4d48fd30129 0x2c47a6407380e6 0x115c4fa880d15ce 0x27b43a8875b1e02)) (q (w 0x1eec0604097830a 0x114429987e30fea 0x174294847d0a02 0x16e230805a8143) (w 0x9cc02d8b1710b5 0x10ec22181d720fa 0x28408140b190c6 0x2c42948511198a))) (q (q (w 0x27144b9809700ba 0x262c0fd80f9004a 0x255404a80730222 0x266c01a89bf17d6) (w 0x28645989d3001e 0x2ccc1b085f9205d 0x127c284834f1e6e 0x205440485c102fa)) (q (w 0x1ee45b589f51432 0x3f408887b10f66 0x26cc3e2814b0b9e 0xc9414340b1821a) (w 0x1c8c058841d098e 0x27144b980a10296 0x26d407e810d004a 0x25443181fb0612)))) (q (q (q (w 0xd44df8beb12aa 0x262c4e9800f1336 0x28645980730222 0x16042508caf1681) (w 0x19743fa880d1036 0x3f4088822f0c2e 0x26fc05080b183f6 0x944e28973006a)) (q (w 0x4444c58309136a 0x3c4cd89d300e6 0x1ec426640359166 0x9d40fc81190e46) (w 0x27144b989bf06b2 0x2863c3895503f6 0x2e63f184db0651 0x25cc05085d1012e))) (q (q (w 0x158407e810d138a 0x3c4cd89d30ae2 0x22cc039802503f6 0x133204bc03513a2) (w 0x26cc391848d16d6 0xc0c44780970296 0x3f408689c512e6 0x218c0fd85710ac2)) (q (w 0x27443c38955012a 0x3c4cd89d3006a 0x22cc03981111316 0x1c8c7808486812f) (w 0x25c42c8b99150a 0x15842b883f907e6 0xd44e886b3087e 0x944e2897303f6)))))))) (q (q (q (q (q (q (w 0xc244da80fd021a 0x22cc03981111316 0xd6007899b13a6 0x29dc101838d0b89) (w 0x25401a89a909f2 0x1cc088898b01f2 0x62c04a40359166 0x36444df4097806a)) (q (w 0x10ec22884531e86 0x12d426d885b0fc6 0x3e6413a89548143 0x114402389bf19de) (w 0x27b45738751058a 0x284194848d030a 0x3e44e289730ae2 0x158437080fd021a))) (q (q (w 0x3c4cd81fb004a 0x25c4e88309136a 0x4444c58b1d0206 0x25401a88b300e6) (w 0x9d40438974808f 0xbd2043c2770292 0x27144b9885b096a 0x26f42f088b08143)) (q (w 0x10746c48301173a 0x1cc44fe8691139e 0x203440288030f76 0x12342e884db0b82) (w 0x21c4df80a1093a 0x294c5c088630ed2 0x5340a589b312aa 0x25cc08180470286)))) (q (q (q (w 0x158407e810d138a 0x3c4cd81fb004a 0x25c4e88309136a 0x1cc088898b163a) (w 0x9601a80951166 0x11e6708be1170d 0x25b402e83250c15 0xf4a043c3451756)) (q (w 0xcdc19e81b111b6 0x21c4aa88631a3e 0x2c7466280f90402 0x8bc1a08035012a) (w 0x262c18489b5004a 0x3c4cd80730222 0x21e45981fb012e 0x11c4b68bab14d9))) (q (q (w 0x21c447832f00d6 0x26d40128341045e 0x1cc088898b0612 0x7ec007899b006a) (w 0x2e44f640259166 0x169402040478ac2 0xd401289a914ee 0x1cc07c81111316)) (q (w 0x632012c8b3012a 0x2c7c371403580ee 0x1c8c61686e88083 0x40402186bb1432) (w 0x34743d882370466 0x2f3c0b68e3311c2 0xfdc1a281f50a72 0x10c0e988d48087))))) (q (q (q (q (w 0x27446028309136a 0x163401289c512e6 0x1ce007899b13a6 0x37cc1b181510041) (w 0x21b40178731081a 0xd1403989d90aea 0x266c4e9802502f6 0x48c0704021801e)) (q (w 0xd2043c0ad00e7 0xe9c0b081ff10c6 0x29744234035825e 0x2b3c17681cf038e) (w 0x2744139805b073a 0x2354091857512ea 0xd461081650326 0x3c4cd802f1316))) (q (q (w 0x940b0808f074e 0x11201ac02112aa 0x158c4fa84f50c2e 0x1ecc5b586950ae6) (w 0xcbc38f8bef0f62 0x4e2022c1f50b1a 0x3e409181330552 0x26d4022888f1c62)) (q (w 0x7d42b7898b0612 0x274c2c689c512e6 0x58401a800f1336 0xd60108955004a) (w 0x218c0978bb9031d 0x1160ff81611316 0x266c01a88d5005e 0x844aa8025001e)))) (q (q (q (w 0xd62ba88d48043 0x303410a805b93a2 0x25601080250c8e 0x8146e08073032d) (w 0x2fbc197888f0116 0xd1446a80950512 0xc244da802512aa 0x214221848280e7)) (q (w 0x2c7428c8cc52116 0x84039812f03fe 0xbc4c54073804a 0x3c4cd8073010b) (w 0x1cc698805a80e7 0x9428e80450042 0x3c4cd808500e6 0x3c54043835e8043))) (q (q (w 0x116103833f0112 0x2b4c3f982e71ded 0x171202dc2070e16 0x22478a804503ba) (w 0x7cc44784ff067e 0x274402d89d317ba 0x25544e282071fba 0x11601280211352)) (q (w 0xe344b78ef70b89 0x2acc106811b0062 0x3b2c03b4031825e 0x26a4018908b158a) (w 0x11446a80250042 0x286472e8ea08063 0x9407c8df30f22 0x1a0a022c0211352)))))) (q (q (q (q (q (w 0xc9432789fd1436 0x397c6ac80eb0f3e 0x15ec02285190286 0x274435980311316) (w 0x1bf453e89d30e22 0x13e44aa8345040e 0xc601089a9004a 0xc41d3808f1f4d)) (q (w 0xc601089a9004a 0x26d2022c64f188d 0x262c1848a77182a 0x10743d98a9f0af6) (w 0x38841c6832f03e6 0xc41038fdb13a2 0x223c01089a9004a 0x13e4750405b91aa))) (q (q (w 0x9401089a9035a 0x1de44681a680e7 0x26fc16682591369 0x25cc07c8f491096) (w 0xc4007899b138a 0x1cc1c682211316 0x9401089a900b6 0x27c1fe837c810f)) (q (w 0x2ee40ce81bb037a 0x1dc4aa8087031e 0x884845898b065e 0x1cc1c685a70e72) (w 0x223c4e9803112e6 0x16c7fe89d1041a 0x16e01280211352 0xc142bd8b111315)))) (q (q (q (w 0x274404584fb11aa 0x26a402d82111fb6 0x65a039c0250042 0x3d2203bcdc11e92) (w 0xa240b0818f0342 0x22c27d803100ee 0x844d4805b0422 0x92018c073004a)) (q (w 0x844d480310dfa 0x9645d88ac8043 0x26ba018c22d09a5 0x14344e184ab0086) (w 0x250c00789bb0bb6 0x1c4e08021000e 0x12ac4db405b8042 0x6c4534073916a))) (q (q (w 0x21e5f8899c80ef 0x2260ff8159023d 0x174204ac1710121 0x173204bc5610ae2) (w 0x20e482c82650cb2 0x3df43c08a851702 0x227a04fc5cf068a 0x7dc02440a18cea)) (q (w 0x5341b680f30b22 0x2e616c89a28093 0x3060aa816b0121 0xecc08f8b03143d) (w 0x5c406040d583fe 0x3fac18e40c182aa 0x27c40a689430f22 0x15dc281837f068a))))) (q (q (q (w 0xb3c45240e18aca 0x406724899e81d7 0x68a08cce49131d 0x145c4a4411b8ae2) (w 0x21c4cb895f0236 0x8407a800f0042 0x84007862d001e 0x25fc18489928237)) (q (w 0x189406d411f801e 0x13f41a48201190a 0x1c7c20e8883064a 0x232443184f50f66) (w 0x252408f86170aea 0x25fc0038995055e 0x8404381fb0236 0x3c010862d001e))) (q (w 0x3d6007802101ea 0x3d428e8e5505ed 0x3d6010800f010e 0x19208dc6a70041) (w 0x12407040658916 0x252c05c89a51146 0x2f42b680030a3a 0x386010800701ea)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,6247244621162274576897000398282756),(1,16979255381),(3,2040039),(4,1148557008570081332),(5,14631420108),(6,8302021209458690121872),(7,1761333),(8,1135023664531251224),(9,140203102232729),(10,1117016417075437597),(11,12281348129),(13,14362550358),(14,172884213733429152241329730376319159762969),(15,123709018054751),(16,2031669),(18,569498361015992970395286675485),(19,139104194699489),(20,37782916828106973113630756),(21,136349912072225),(22,792724804889280552),(23,6510272597),(24,238713322386694149),(25,139649050722388),(26,136349911851105),(27,9335174023509872910377),(30,9150553449942234652822),(31,309517049934625056153189933081),(32,38387896273766103323918406),(33,2576128493481046681453918389968925),(34,1720506457818898494),(35,11419163613188379730510352806387181634730932215825),(36,2576175536713327689893643534172185),(39,136901613223976),(40,1035923583015182377),(41,8412368394333375078440),(42,14021164875011286925356),(43,896320791733747847),(44,617027235957907476),(45,345757127243848945655638018290859051819032),(50,778601280548157318603599093971518503890351414485748621318),(54,15101190304),(55,31435871731111196889522201),(57,1135024212408041496),(59,14362001432),(60,968361891083747463),(61,9195020328),(62,6789226075723526103080),(63,968374537145409671),(65,84121834528808),(66,136353669718103),(67,136903559970902),(68,6789108968389184233512),(70,9731907624),(71,10268778536),(72,9798992004),(73,1022421581367271574),(74,100615448576132),(75,309517050156031032579454025732),(76,118211326083222),(77,22541666254865),(79,424662771051342619475953348828944134646014148404489425729817283805188),(80,959366782899372056),(83,4422080338314117699579800034803847),(84,9335169512214403195025),(85,1216014784571498502),(88,1416241616946128256685567851651509255554670613),(89,123709488201878),(90,12483674284),(91,67102393526067036201074820),(92,1135033564968681574),(94,8322211925),(95,1153045213423575185),(96,1148519072331235368),(101,633902076201855196124281471180),(102,103915527053364),(103,140200551833772),(104,8301741978034784763944),(105,64985666469539169401208978),(106,75263454397647178749616168),(107,139100905914420),(108,127008023109785),(110,7674624743720103247912),(111,14295400582),(112,8264961046886861832217),(113,1270064574820999191),(114,16711606324),(115,15101255893),(116,140204444344510),(117,1121512861085384728),(118,7859141735599918260276),(119,51513264173823492832552645276297535510),(120,127008962437172),(121,571987392802848790),(122,5771796505),(125,8539907198078586317027548869140505),(128,1121520016635707478),(129,1117012564891729936),(130,119861197504711),(131,314468810091766577251376930841),(132,2089185),(133,1148515222295814196),(137,1139540459775164573),(138,14698602683),(139,136904231075936),(140,1121520016501489748),(141,2097205),(142,207993875794555024665588318212),(144,84122639949876),(146,86321663205428),(147,959382182706593844),(148,117107988783156),(149,136903425753172),(150,86321931657268),(152,84122639835188),(154,117108257234996),(155,86321663090740),(157,12819292332),(158,117107988668468),(159,1148513574035103796),(160,1724912745834659862),(162,122609976590540),(169,123155772538913),(171,1761493),(173,824242854582845526),(175,10268893316),(183,103915459944500),(185,95118829191208),(187,140754468323485),(191,1022576860456655824562393112658),(193,267427088709602601693633257494),(196,117112150016204),(204,63140905975320217622819765365561114652),(210,9298010288047657279635),(212,139104865755349),(213,136901614051380),(215,20771337624602265345131650651827388436),(216,828762948428464278),(217,8191178622027387027601),(218,62870636581021727692275848),(220,123155504037921),(223,707149264204234897),(228,1004406081533935756),(230,2576175536713327825010979210862617),(233,14295474329),(234,9408969982263881269300),(236,117108727029908),(237,9150648035980508545188),(239,69520023849405603923410984),(240,140754468323380),(241,846777896962129972),(242,123155570753623),(243,959367336950964276),(245,828760198978109492),(254,17114325164),(260,136354945753241),(263,12483698728),(265,7859020123015071555636),(266,17114833118),(267,1139547059864961124),(268,1031448024155627666),(269,117110270533684),(270,1540300898059345987),(271,12819341489),(273,118211392774184),(274,846777896961876020),(277,11437445230550092996630),(282,140204712976436),(285,828757449729155124),(286,12483698833),(287,136901412487222),(288,90718635196456),(289,125905154768936),(290,8191336271657402204310),(291,855785096552300596),(292,125905692565556),(293,125905155432500),(294,118210855846020),(295,1026915284114505769),(296,139104865755350),(297,828757448319205416),(299,18740379562073483647385622),(300,2150190464163756914855505746534420),(301,1031437027898433672),(303,89464348038143194538647559),(307,172884213794315999365151217887529065201710),(308,139103590686884),(309,14430101657),(310,100617059360808),(311,96218475716648),(312,127005338427432),(313,100616522227752),(315,140203235794984),(316,1031427681042202664),(317,77076695566629534834950196),(318,2535563669437339004807910919413766),(319,846777896961998900),(320,12013690932),(321,136901614297140),(322,1035923583015108649),(325,140754602811564),(326,472950223541218124266982146088),(327,57128534202866953104949288),(328,32439284269078),(329,76169374120717993496444980),(330,16912449632),(331,16980295766),(333,846774597487591476),(334,59156649663194098976360092661241380869),(335,257503921063106825663432237064),(336,1040455773166641329),(337,138552693456993),(338,101716034101288),(339,91820295004200),(341,101716033871912),(342,140204377382940),(343,38388006922706995309355049),(344,140203236532264),(345,6789194543930004275240),(346,828759099600830504),(347,125907303022726),(348,828753601908244520),(349,828759099600601128),(350,828759099466383400),(351,117108525670452),(352,262470492148165809932799000625),(353,9224385462233481183389),(356,118210788794463),(357,833265996822650921),(360,8191178624776166097041),(361,1153061709118447799),(362,136903425523796),(363,38388006882169101574660118),(366,846777896022474804),(367,5699671573178940912342783779946528),(370,76170812710008775860723753),(373,74961333744809006574108724),(375,5839167517),(377,1139511322648936488),(380,138554371768461),(382,8449315932274064138292),(383,139104060145843),(386,1117016416606322833),(388,1876181),(389,34897343597550057887119129673395410492580658888748),(391,16710533160),(392,101165808427143),(393,138552828133500),(395,130870131137938629398536230),(399,1121500773102043188),(400,170158797820741757707687475583432677031944),(401,6936696433976699617332),(409,97318524297256),(410,11879702568),(412,1040432680737505320),(413,11879686184),(415,11879456808),(424,12282388532),(425,12550823988),(426,846764701413171252),(429,101715899752500),(435,1148541614467678398),(436,5839167565),(438,4686035996358532849689),(439,314474553005990655441970348076),(440,103916265316404),(441,101717107744820),(442,103916399468596),(443,139100906020916),(445,16711360552),(448,139100905775156),(449,968374534258720808),(450,8377402720568368475406257415856166),(452,1040411787466358824),(454,136354543165644),(455,136899399221272),(456,16711360564),(457,123159664861280),(465,117112082473012),(466,846777897297674292),(471,1121499673590530100),(472,828762946817654836),(473,136901614051368),(475,1121496923536261172),(476,140754199961652),(477,689131016531509288),(478,17114603735),(480,38387896246749454301323311),(481,123159664394264),(484,33551455035463848864268334),(485,9445872477611964604468),(487,828760199582089268),(490,828762948495392820),(491,1022418281489924148),(492,117112082505780),(494,118208037281844),(495,140204712501300),(496,7674728344656025108615),(499,4685909891718528049174),(500,828750302635139124),(501,123709488152729),(502,1720444885033271351),(509,1878070867561734170),(511,702645113142911000),(514,1148536114828992564),(518,4685909891718528278550),(519,140204713033943),(521,16980377696),(528,32040223973969267557703684),(529,118211795460148),(530,14906410433264178503712),(531,8449437548707335872564),(532,9335183030712484421782),(533,8265100725002743578676),(537,37783433336941040000999469),(539,1459212463857246217),(540,968374536943902772),(543,4686035998008270110745),(544,623991297720490994134877134873),(547,968358592548855860),(548,8449437545957482864692),(549,1031444175261040773),(550,140754199715892),(551,1026937276964839556),(554,4686035998007800348697),(556,14362132566),(557,1468229558850871302),(559,959351393092788276),(564,1148548762098589886),(567,8449622213886458642565),(570,140754468315188),(572,9799016488),(578,1117016414928183348),(579,10330568516987066195975),(580,1139536614906896436),(582,15053020595190753755202),(584,140754199715880),(585,7932928701997742448692),(586,101717106917416),(592,1585320401457225760),(593,31434358890913976117501960),(594,139104060399804),(596,9371981930071911170222),(599,1031424930250530868),(604,108211478896886720404004943),(606,67706635124487806859509800),(610,8781650092566125265071),(614,14906410433264178372625),(615,1139528367697264668),(618,7748194942240954539450896461873196),(619,1012719580152844824450391343129),(622,3209972179399069605907),(624,15369609352),(626,1139511871331786804),(627,125909249073204),(634,15385543881375779037225),(642,1008892086827352149),(643,1117010915356762244),(645,614073271513988318779958927401),(650,139104932274216),(651,16711606312),(659,14295392308),(663,886396504000112941366606348311),(670,1720444885033345071),(671,9482766002593492795444),(677,959370087072161844),(681,8412152194057900466201),(684,59243416400315122732539956),(686,125909249400884),(691,130568674459805665699946528),(708,9335083923479846879284),(715,1130504672546816052),(731,263425806174914808112259227325391554261563865785581574),(739,138546787024920),(741,8449410521610939695156),(744,262474421489161483201370275844),(745,824242854515867700),(746,15436906723),(748,14227914836),(750,127001042673703),(751,842263300809064500),(753,279245718563242001),(756,1153061706165485758),(757,136903425769556),(761,140202833707198),(766,124825465155388385798840342),(770,172884213834880819176954398065180822487069),(772,127005875118215),(773,8043717261627418091656),(774,846779546632224820),(782,262475026394806660183716544552),(784,140753462198417),(785,6936777500419930759220),(787,12986944724889436946449),(788,136904298405940),(789,140754602909886),(791,1387164214124494889),(792,38387453524891682654838822),(796,1639370194458083372),(797,6936696433976565342260),(800,16980386014),(803,117111746928680),(805,12618144956902430924870),(811,435607955214782188189993338397725831610374),(812,1648386740299874350),(814,4828284216538656316666434814379996869038383122),(815,127008022847654),(817,119860794851473),(818,41407996965785061592080406),(821,3800484176835083935785),(823,1144045712428351662),(824,116560514154520),(827,38388006895679899986894865),(834,1139540463466283172),(877,139105000087740),(894,17114603673),(909,175924612145169),(910,819740902477799478),(911,175928370339857),(913,1823994134176776196),(914,1842008532686258180),(916,26297272838396777641328665),(918,17114603742),(920,3547445),(921,1126024165952250003),(923,123709756727446),(924,123708816695429),(927,3350799),(928,3481873),(929,1769972931565568044),(933,25994340200031293565616132),(934,959353042561581201),(940,3514649),(941,3547417),(944,11806353090425982754833),(945,3350811),(950,779210707002597512),(951,9224371949235441213587),(953,3449129),(954,3481897),(955,855785096552194183),(958,14352044320389790793794),(960,14499618272979467206722),(962,1842030525603495980),(963,4686035998007800291353),(964,14942340130748496445506),(976,3137847),(979,3547447),(982,108210667240147478122979360),(989,3547457),(991,15237402456538739040278),(992,3252549),(995,3252551),(1002,14610298737421724516418),(1009,29319919505397767626555414),(1015,3449175),(1028,3514721),(1034,3416421),(1035,3449189),(1040,3449191),(1051,1387164214258737193),(1068,4612235513110284541984),(1073,117110270566547),(1082,1116993323170717828),(1099,1013406683718885509),(1100,93393320049403090404974596),(1104,548888),(1112,169328750534692),(1121,88515182559248),(1122,14093884496543895789647),(1129,16711606425),(1137,84628386433217748785111057),(1139,77380550641284494938177735),(1140,14942245541958624911366),(1141,1148541615004549255),(1149,954848891298914388),(1153,8301958157414907936913),(1155,1837528577726857282),(1159,67103057689934427164221585),(1169,732894054785826105828500078600),(1181,10920940921525658525704),(1185,1491011),(1186,279245718563225617),(1241,15089828501747556081668),(1264,1720444885033271358),(1265,1540282755446382614),(1268,3136315825087020564500),(1274,3383639),(1275,3383607),(1276,31132127499066211769253910),(1278,3416445),(1282,1441221702901375008),(1283,1860056471401062422),(1288,16846069908),(1292,3383679),(1300,2287643989510319243286),(1302,1067469668241670228),(1305,13208364209916567396422),(1315,7932847631706153353351),(1316,123315045764145495258267714),(1327,101715093651496),(1330,17114521735),(1339,14295867540),(1340,8191061518541202309262),(1342,17181712544),(1343,3837107434709196111889),(1344,1116976830227316788),(1346,262470492037476332793191841836),(1359,3416373),(1363,175924880678944),(1367,14430126215),(1368,139654687866976),(1373,25388807397082652290990086),(1379,886471457400942560273295024160),(1380,3383655),(1387,1144045712428294318),(1389,15237582613719651172374),(1391,15369781453),(1395,15089733919008555704326),(1401,9187433413538822389784),(1402,1121498015665127448),(1404,1396185707164614694),(1408,15503999183),(1410,2629929),(1416,14295867528),(1417,828748653367836820),(1419,14698586260),(1422,140202431127709),(1426,1724948479425716256),(1429,169328482099236),(1434,1126021967331868829),(1435,1040435979809603719),(1436,1441221703438303264),(1444,3514711),(1454,3468379728164182761491),(1457,7674638264415596716168),(1461,11843381705806361255968),(1465,176480005865580),(1467,16711950520),(1470,14698602646),(1471,14631444613),(1472,1787965337157812228),(1473,9445868003702573760684),(1475,10330613552982870114321),(1477,115457101795687044351639596),(1481,31133566412661804285370376),(1484,1819524075560099884),(1486,1783483730447679532),(1487,15385147566807795408964),(1490,141303955308668),(1494,12618036868861837647879),(1495,10957834409676634619940),(1499,1540282755445891091),(1504,1720444882952634419),(1505,123709957578897),(1506,18740379517029239962648584),(1508,1265558230038773780),(1510,1134992876326625365),(1512,4685909891718528278553),(1513,118854636663162253121731854344),(1521,31133308234798268361678855),(1525,4685936918815998140441),(1526,15369609380),(1528,2072825),(1534,4612167960768899620905),(1536,216190375977730056),(1538,139104865665236),(1540,1153045214095081632),(1541,828750302635278469),(1555,1076461478293684399),(1563,1071978770998018193),(1566,954848893111279751),(1571,1720444885033402430),(1578,123709488226487),(1579,1026937276561793160),(1581,136354475253845),(1584,139102919516317),(1595,108202698242201285109932073),(1597,136354408882380),(1602,7674638256169058181253),(1605,14899929223),(1608,13023973324872827199510),(1609,25503432811),(1614,136353871487108),(1615,1040432131183337622),(1616,1720444884831576111),(1617,828750302635261968),(1620,32039854998555396720312336),(1621,127008023117960),(1622,1860056471401119795),(1627,1396146124343336982),(1628,1148547662855405744),(1630,10330559509787811454981),(1632,886471457437845056170932953120),(1634,16644784337),(1636,210015244607582),(1637,63473212927221098099327446318045315116),(1638,13134550210374361849933),(1641,140203236540631),(1643,1711436586065633325),(1644,175930383753248),(1646,108312969494662),(1647,136348636086288),(1648,175924612112401),(1650,89464348029139843910148101),(1655,140203236311206),(1656,68916594074378699415814276),(1658,968378385771675814),(1659,4685968444562810036279),(1668,9334908288592877338781),(1671,1153060608197230779),(1678,572024229194088480),(1679,9150521906049991196817),(1680,1116972981131706408),(1687,4686022494353596063769),(1688,140204713115831),(1693,563017030878871584),(1697,15504023757),(1699,2089209),(1704,8523395679381877997718),(1705,1720444885033402462),(1714,14430126287),(1718,118211459817607),(1720,1135023666544517174),(1723,13288743047),(1725,140754603163823),(1731,1765480330611507246),(1732,175924880547857),(1733,118207768854673),(1742,6308091860250353609142682482032660),(1744,1720444885033271343),(1757,17114800312),(1772,139103590686896),(1782,140752589668512),(1783,12617964804669589348377),(1787,11806488217656794357777),(1792,9298280511169976664088),(1794,14295474309),(1800,140203236540623),(1810,15101255837),(1811,13134550210372281212969),(1816,84122707067025),(1817,572008833413857312),(1821,279253416822439958),(1826,1720444884832075831),(1827,14020966716627682312237),(1828,17114800353),(1832,309517049491862665987245850668),(1834,2040033),(1835,139103590695076),(1839,1396185707164614678),(1841,10330613552982870097937),(1843,17114833101),(1851,14430101639),(1852,720660063086346375),(1854,175926021431321),(1855,15101255815),(1856,123709957972128),(1862,125909182128261),(1867,1400686560898859058),(1868,130857387614374),(1872,1013431975908941852),(1880,136904298463377),(1881,1139536064413335652),(1884,8301863581822666064020),(1885,1148518522240155798),(1886,936861435589664925),(1893,14295474323),(1895,31433842382079911780335633),(1896,138555176222816),(1897,959381083127947397),(1899,1265563178176782358),(1902,28412966877236173258014740),(1918,13134568225872583925796),(1920,10367642179909597126688),(1929,828762948495523990),(1933,1116994424628510761),(1939,1130525566690705558),(1941,14093884498193632993367),(1949,2576128491667288936085707345477676),(1954,1157562007659970644),(1968,1010197459362780702218998349890),(1969,936844940499099784),(1974,1022632168259496368033604354070),(1975,122060220588179),(1983,16711139452),(1985,14295441541),(1992,3800484172986658979881),(1993,136349911621717),(2015,707149264204210309),(2019,115465033918169381509677135),(2030,16980385945),(2031,140202833854624),(2045,139103590449316),(2048,855785096552431751),(2073,88520953921552),(2100,1008906931979452512),(2110,136351724003460),(2112,1116978479696093205),(2116,136349911851093),(2117,136349710737540),(2120,255044968012293734397450125334)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753081 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47e4ab8bd11da1 0x268c4a780250091 0x47c003817b1376 0x3d408d870d0e26) (w 0x53407940258042 0x15c4032832081e7 0x163421f83f307f2 0x123425a818880cb)) (q (w 0x19407c8ae70a4a 0x2c4401d805310f6 0x381476584790122 0x23042b085710612) (w 0x251c4a8894b0aea 0x47c070894301e6 0x3d408d870d0e26 0x252a012c0250042))) (q (q (w 0x7ec0f789a50092 0x1c4c386811f004a 0x9601080f50236 0x1f7c3f1804709bd) (w 0x12d42b88781013e 0x2c5c4dc800b012e 0x3f418483f514ee 0xa4471d80f9021a)) (q (w 0x5340fd81af0ac2 0x26b44e189cd068a 0x945d2898f12b2 0x1c1c003894301c2) (w 0x3d4010811b0e26 0xb02012c0210a2e 0x1eec435841d118a 0x1f8c29b87f51692)))) (q (q (q (w 0x6bc08680fd0ba2 0xfcc2b885610d66 0x1ab2023c58d087e 0x5ec01280210596) (w 0x14e18489b88093 0x12343918b6b0849 0x1c8c01d809080cb 0x233c4318b991c0a)) (q (w 0x13740188d1d10b2 0x268c0fd858d0aea 0x2704389822f0d66 0xc245f886a7135e) (w 0x94003896b1376 0xee07a80210092 0x13f47698d770121 0x15c44d98064812f))) (q (q (w 0x158401881470296 0x82023c1fb008e 0x192c654406597e2 0x25c2e084a108a2) (w 0x22443fa880d0ace 0x2c426e8a7f0cba 0x26dc431822f0c2e 0x11c03288d70612)) (q (w 0xec0248025020e 0x27e07a858d03f6 0x259c40a86171c4d 0x38610e83090fda) (w 0x2fc443389fd1925 0x1634070809f1992 0x8401d80f5004a 0x195c1958000813f))))) (q (q (q (q (w 0x1eec3988a05083a 0x12342be819910c2 0x164c16f848709ae 0x2682000c0310b22) (w 0x1c8a070c3091caa 0x19745cc87f5175a 0xc400084dd1a3a 0x18d477e40018d66)) (q (w 0x286440b88b10616 0x215c42e87311592 0x16442c9819910c2 0x173c30b8433045e) (w 0x339439140f38d66 0x2edc4f084111732 0x1dc43f6886704be 0x40f780f309ea))) (q (q (w 0x10cc11780f50a3a 0x3842e780250c2e 0x19476886b30076 0x258a000c021013e) (w 0x2ff400040f39caa 0x3b44070861701e6 0x9401d809f00ca 0xb6c01b40018042)) (q (w 0x256c023898d1732 0x840038985130e 0x3d4012802f0002 0x1a3c35c85b6806f) (w 0x347456d8a9f1012 0x1ec43d987b916d6 0xc43918425006e 0x2f8c5ae895b130e)))) (q (q (q (w 0x84003802f130a 0x942c681fb0002 0xcdc0bb403181ea 0x3bf427e86330d12) (w 0x197453f881b1102 0x3acc11786170162 0x26347a28b5d0062 0x256c0838047118e)) (q (w 0x7ec0178985130e 0x84003800f0b1a 0xc600080f5004a 0xc400082d50041) (w 0xee1018eb0806f 0x1c05c88cf1112 0x15ec00180010042 0xdc05e81110136))) (q (q (w 0x102000c02501ea 0x1062c9865108a6 0x1cc416d886100a9 0x8b4834836b0366) (w 0x8a431c40478032 0x10844d989e90306 0x1df4419848d0a06 0x2f408885650aee)) (q (w 0x14c44918d5280ab 0x27d450c817f0eea 0xdac2c287910f2e 0x154034822d008e) (w 0x26c2bd88cb110a 0x15dc3be883304b2 0x159428186b30082 0x29f2023c0bd0222)))))) (q (q (q (q (q (w 0x7b402380558e26 0xc40248021003a 0x402080250aca 0xdc28180bd0d66) (w 0xec445400181ea 0x3ac200ec9a511a2 0x44b1887d1186 0x842bd809b003a)) (q (w 0x2f40888031004a 0x270a000c0f5006e 0x25a00ec0071a8e 0x218c519803188a2) (w 0x330444988410cb2 0x207c3d68ce109ae 0x23643d98753100a 0x173c4ea857509ea))) (q (q (w 0x263c0298bf10c2e 0x400e802512f6 0x7ec07a80210092 0x2ac200ec0211a8e) (w 0x7401080011a8e 0x45588020803b 0x7407a80bd0ada 0x222000c0211a8e)) (q (w 0x2aec595401d825e 0x2302012c34506ca 0x234c4ac4037803a 0x2864665403b916e) (w 0x18bc31a87910ac2 0x1dc2c688a10052 0xa6117800f0002 0x10cc014834706dd)))) (q (q (q (w 0x1acc00088a10b9e 0x22da014c6510ca6 0x1dc010858d06f6 0x22aa023c00f0002) (w 0x145403940498612 0x7446b40698092 0x38044ea89c90086 0x1a44508065116a)) (q (w 0x227a00ec0210002 0x14544ab40698a2e 0x400e806911a6 0x1cc4012401d8042) (w 0xfb40a7815110da 0x22dc0248043081a 0x403b88a1115e 0x74010837b001e))) (q (q (w 0x15d401b4025808e 0x9403483b311a6 0x40108047003a 0x3d1406a88fa803b) (w 0x8400e88a50922 0x760108d470002 0x403b858d1efd 0xe3a012c021001e)) (q (w 0x233a01bc0210002 0x84003805b03a6 0x3c000807706fe 0x235c3a68890808f) (w 0x1034021832f0286 0x27544e480731f22 0x1dc450804700ca 0x7401b8025001e))))) (q (q (q (q (w 0x234c4ab40258002 0x8401b802500ca 0x1c17289c2804b 0x1dc414e40378042) (w 0xc5c27a88991036 0x14c1178617106e 0xdc12e82af139a 0x1b3c000800f00ee)) (q (w 0xa60148d52806f 0x163430b84f510ce 0x22b445788b70092 0x40078077000e) (w 0x234c4a740438042 0x234c0504047800e 0x1dc2c680288093 0x185c5fe800f0002))) (q (q (w 0x185c27a88670076 0xdc02180470092 0x740008021004a 0x1882012c0211a8e) (w 0x1ba451688810c9e 0x1ec4436866b1bee 0x2be47a289f70f4e 0x263c2c683f7055e)) (q (w 0x9741a2800f00ee 0x1c4c2800101d6 0x740128d470042 0x39541e1401d8042) (w 0x7400780210002 0x962b683c2803b 0x2f40128e550041 0x3c0008077003a)))) (q (q (q (w 0x3e13683968003 0x760058115041d 0x11a2010c5990015 0x33d2012ce110cce) (w 0x13c433140298276 0xee1998b62806f 0x2a021c0ad0121 0x2922012c025163a)) (q (w 0x12e42e040478ae2 0x62416140498b16 0x14e53b806d1422 0x14a02dc1471701) (w 0x2fb400540538406 0x13842cf802080cb 0x2a12010c08d1786 0x3f744ce40498092))) (q (q (w 0x9ac04c40698726 0x17fc722406d82c6 0x1c6038809080e7 0x174a044d0331945) (w 0x1c34226409782d2 0xe0436e40998002 0x1a8c14d409b8002 0x415f838107b2)) (q (w 0x26e508809a813f 0x9a2050c001061d 0x26a056c0010486 0x343a04dc001057e) (w 0x84a058c00106ee 0x27dc1c240b98002 0xa0409481ea81ab 0x4d404b40e18002))))))) (q (q (q (q (q (q (w 0x87c3bb40978002 0x9cc24a82b50572 0x421140eb8002 0x3d64fb8f6c81e7) (w 0x3f60008a5f1165 0x23c5f6801d0579 0x7600082430446 0x20e048808303bd)) (q (w 0x1dc07e801d1165 0x4366a1806c803b 0x242036cbed00d9 0x92c1ee81ff00f2) (w 0x15d446a812d00da 0x1b600085c70002 0xf42a184470499 0x3fec34f84450a0e))) (q (q (w 0xf60008e5717da 0x17416484e10209 0x1dcc57c82991782 0x1ec43da89f71432) (w 0x6fc4478df7065e 0x89c1fb85d7042e 0x401e824b0a0e 0x1204252810480f3)) (q (w 0x18f404584fd09c2 0x184033874a8223 0x1dcc57c8299069a 0x1ec43da8a2913ee) (w 0x1864478df7065e 0x1e446a81f50222 0xf4113835b06e2 0xfdc08689bf04ba)))) (q (q (q (w 0x1b44aa800113a6 0x4e009801d1286 0x1202033c12d1625 0x58c033406d849a) (w 0x15d446a80678002 0x7b4102806080f3 0xfdc4df82eb04ba 0x274c08682270496)) (q (w 0x1e42e38009007a 0x250c00989550002 0x4e459899b003a 0x4e00983090109) (w 0x42ae86a10b95 0xf603a81b4803b 0x274431e83810d09 0x90c184898b0ada))) (q (q (w 0x80413d40618002 0x1a7c0ed40798002 0xf2086c63d1cae 0x223c19b80af198a) (w 0x92404889450226 0x14fc0f1844901f2 0x1b7c36e82ff07ee 0xe0427289d3094a)) (q (w 0x27444cd80090c7a 0xc244c5856d017a 0x25540308f1b0002 0x262a009c01302f6) (w 0x4c46a83090ade 0x22947a2844c8027 0x2fc42e3403d8002 0x2be00980618002))))) (q (q (q (q (w 0x41848af30d59 0x322c73b81448223 0x456f84e70122 0x4462b68110822b) (w 0x15740fe828b0bd1 0x4a08dc00115be 0x4aa057c0af0222 0x16b459a41118612)) (q (w 0x3594048824b0896 0x45434c869f155e 0x418482a307ba 0x50c3328482823f) (w 0x112c2fa8b7d0cf2 0x3594048824b088a 0x408a869f155e 0x48c1ee8bcc8247))) (q (q (w 0x27544e0825d07ee 0x1a9c6a381fb009e 0x2f404386ad17e2 0x8fc00080070222) (w 0x1832088c0af0026 0x25fa095c00106ea 0xc243678787023e 0x47e2b683090bd6)) (q (w 0x46c09f86991af5 0x47c6b8411b8002 0x1b3c00980af0612 0x417e40138222) (w 0x44605e8086815f 0x1d603a80810121 0x41848af316ed 0x4c18489811316)))) (q (q (q (w 0x47e000816e8103 0x8ea097c00103d5 0x412341338002 0x516000827e8273) (w 0xb720a4c0010535 0x4191414f8002 0x55600082be82a3 0x4a2090c0010241)) (q (w 0x409841298002 0x4f6000813c8263 0xa020acc00106b5 0x41a841618002) (w 0x5ae000835282cb 0x92a0b6c0010491 0x41b8416f8002 0x5de000838082e3))) (q (q (w 0x2a020bcc0010745 0x41d2417d8002 0x60e0008af282ff 0xc7a0c3c001075d) (w 0x41d841898002 0x6360008af48317 0xeda066c0010199 0x41dc41978002)) (q (w 0x66e00083ca8333 0xa4a0d0c001079d 0x406b41a38002 0x69e00083d481af) (w 0xf720d7c00107ad 0x40ea41b38002 0x6de00083de836b 0x154a08ec0010239)))))) (q (q (q (q (q (w 0x407641bb8002 0x6f600083e881db 0x10120dfc0010449 0x421341c78002) (w 0x7460008448839f 0x42a0eac00108bd 0x423a410b8002 0x49e000812683af)) (q (w 0xe420edc0010911 0x424941dd8002 0x78e00084ae83bf 0x121209fc001027d) (w 0x40f041eb8002 0x7ce000852683c3 0x86a0fcc0010a95 0x42ac41fd8002))) (q (q (w 0x84e00085888423 0x165a078c00101e1 0x40f342178002 0x39600080e483cf) (w 0x174a10dc0010b8d 0x4092421d8002 0x87e0008372824b 0x6aa110c0010505)) (q (w 0x409641ab8002 0x4d60008134825b 0x4da111c0010469 0x431d41378002) (w 0x8a600085de844b 0x13a116c0010c51 0x4121404f8002 0x8ce0008a5e845f)))) (q (q (q (w 0xd5211ac0010481 0x400b42378002 0x8e60008494802f 0x10e20b9c00102e5) (w 0x4215423b8002 0x90e00082788483 0x94a123c00105e5 0x425e42498002)) (q (w 0x94e00083828497 0x172a004c0010011 0x431142598002 0x48410980b48003) (w 0x864058831502c2 0x26a43888dd9004e 0x20405e80690132 0x22ca034c21b0026))) (q (q (w 0x86645480999caa 0x452034c01300d2 0x26a212fc6a102c2 0x1c2132c01303ba) (w 0x1c6096818f1f7e 0x54453c80bb0199 0x2b7c051838d0016 0x340ce80f70d3e)) (q (w 0x39e4718809102c2 0x8b4106812d003a 0x8b48448e8d02be 0x28e12e80d4801b) (w 0x204034800d04c9 0x642006c0130432 0x6f40af80910242 0xadc24140698622))))) (q (q (q (q (w 0x1a7c27e8075155e 0x6cc09181150372 0x28412e817b0d4e 0x4c1fb80071346) (w 0x26ac18489810a0a 0x3400989a917e2 0x20600989a9022e 0x9545e2808d0371)) (q (w 0xfdc15e82b500ba 0x36ec09589ad041e 0x5340bd822f009e 0x36742bb827c811b) (w 0x7341c5804108ae 0x140c0a683f70d66 0x5b403240bb84ba 0xfbc08d80e90c56))) (q (q (w 0x7408d40658e0e 0x1941c58d9d01f2 0x97405d89ad0e0e 0x175c17788cb011a) (w 0x1c4d189a51286 0xc240098981029a 0x26a404081111322 0x3400983091302)) (q (w 0xc24056898c803b 0x395405689d080cb 0x34840364081803a 0x1a0a036c137024a) (w 0x1ec43198a19008a 0x8a410784171a76 0x8444781f700da 0x3954359822f09f2)))) (q (q (q (w 0x74006808107ee 0x3954184898b2112 0xd9a010c081003a 0x2fb46f680b30396) (w 0x844e985a10e16 0x86117801d1caa 0x37640cd83150169 0x274438880b1004e)) (q (w 0x9e0bd8e551e36 0x742022c1370121 0x39fc0d9809104be 0x42240bd8e551e36) (w 0x8401383091316 0x86006801d1caa 0x37641fb832513f1 0x7bc03285d90232))) (q (q (w 0x133c602814d0006 0xc2418981db052e 0x9e2c982de8007 0x266c844801f06d9) (w 0xc2427c8e551316 0x3400e80210006 0x3617782ac8007 0xc244c5899b13a6)) (q (w 0x7401080031caa 0x7611480b48007 0x4c4a58e5512a9 0x80c02a40038006) (w 0x1d8c0718e5e8027 0x2a14246834b07f6 0x860b580b4803f 0x15618981111809)))))))) (q (q (q (q (q (q (q (w 0xa3a032c2370121 0x5944e880d704da 0xc1218239045e 0x1b600182390d5a) (w 0x8e418486ad1315 0x33484440818006 0x8e4117828f04da 0x284001824302ca)) (q (w 0x6c2036c08100da 0x8ec06b817f02da 0x14b40f1821f02b6 0xc244c540818006) (w 0x2b600180e5011b 0x96c24b8213014d 0x2b5c3378c3d009a 0x2a4341831b050a))) (q (q (w 0xc94197888f09fa 0xc07881650612 0x2d2026c63d00da 0x6cc048807f1a12) (w 0x10a436e407f82ca 0x5c431e825b18f6 0x4ec0ba81650732 0x29e001810d02da)) (q (w 0xa1419b831b0d05 0x223c27e80a708ca 0x1b4078805d00d6 0x4340b680290c7a) (w 0x42045e9800302ca 0x1341cc817100fe 0x5bc014813b04aa 0x5d4086822702da)))) (q (q (q (w 0xc00b806d02ca 0x2b404088b30dc2 0x244e9402993a2 0x242004c02913a2) (w 0x168c73f846f1ede 0x22014cc5502ea 0xa44d480ad0ada 0x96484040098006)) (q (w 0xa6001816501f2 0x1360b781370291 0x2600180e50011 0x4ec14281cf1879) (w 0x244cd407f834e 0xe6c03f818a8103 0x3c40b283090312 0x1fe001822100da))) (q (q (w 0x1aa4389856d1321 0x25fc0408221010e 0x20600480030612 0x21e00183090ce1) (w 0x21d40c5812d2111 0xc10f81e3017a 0x21e04080871166 0x2040468c5b0179)) (q (w 0x2a610180b6814f 0x59421e83e100c9 0x132032c2030006 0x347a026c00302ca) (w 0x2514092888f067a 0xfbc09d802904b2 0x5ec036800302ca 0xc641c681e88053))))) (q (q (q (q (w 0x2c60b880cd17da 0x223c3198b7319c1 0x111409b80af0bea 0x2b7c1c640af82de) (w 0x142049c0a90126 0xe3405481e9058e 0x1b4078804d00ca 0xc0b2839f0406)) (q (w 0xc0b2839f0162 0x1b2026c4f90406 0x73c0494051815e 0xa4028907d009a) (w 0x1acc053908909f2 0x23405e80870006 0x1a6456f40298102 0x29c38585f305a6))) (q (q (w 0xc01489d30816 0xbbc0e888ca8053 0xbc1c9807f20d2 0x240b286a90e26) (w 0x2b400180290442 0x2c0400540038102 0x8d422180388013 0x7fc102815f014a)) (q (w 0x191c03481930492 0x262a014c135011e 0x24201cc99b02ae 0x93a026c1f9037e) (w 0x4f40484051837e 0x8d409740658252 0x13203fc13d00db 0xe74136827301ae)))) (q (q (q (w 0x8e40b282470276 0x6cc09680d2809b 0x93462b408182c6 0x23c0c981210262) (w 0x17c05540878006 0x4aa02fc0c9018a 0x146001816b00a2 0xaf40d782a11955)) (q (w 0x141c09882350106 0x23c043816702ba 0x48402140838466 0x362c27e80db0a16) (w 0xc9444782050116 0x25541fb841b1bee 0xb24656404382c6 0x27dc0518af908a2))) (q (q (w 0x26fc12e80430f62 0x26a44aa83f70412 0x10e28e88b30106 0x7b40fa808111a9) (w 0x185c10489be8103 0x26d428e80830086 0xc4d488b30102 0x93467840438072)) (q (w 0x31ec12240818006 0x404e86a30107 0x60d981c30102 0x83c523826f0951) (w 0x704227819f038a 0x934048808108fa 0x21e00181b308f2 0x1a8c17f86430105)))))) (q (q (q (q (q (w 0x21c0e48d508107 0xa9411a824d0102 0x6cc23c80010292 0x9bc0894001998a) (w 0x1b14107802d05f6 0x11f422786430dba 0x4dc12680910102 0xc23c817702b2)) (q (w 0x5dc0418000805b 0x6cc6308cc5005a 0x106c06181848003 0x32443d887510b82) (w 0xb60fd83f7140e 0x44c19a826f0575 0x24423e844f0c86 0x40df8249049a))) (q (q (w 0x331401681430106 0x6cc63084790206 0x5dc4aa851d0dc2 0xb6001856d13a2) (w 0x113c3218f270db9 0x40df824d08fa 0x6cc23c81770106 0x60018c61198a)) (q (w 0x41400584c50169 0xbfc36d86430c8a 0x4dc11481490d3a 0x33140008c9d046a) (w 0x5dc016858518c2 0x1474370856d13a2 0x10c0dd8f931352 0x600180391352)))) (q (q (q (w 0xe6404881330275 0x8e40b281750366 0x4b410e402d84a6 0x10e7c988b302d2) (w 0x10c0dd802d1f25 0xc01c80011352 0x8d40a740019336 0xb60fc8091027a)) (q (w 0x11201cc2710cbd 0x2840004043824a 0x2061ff821a808b 0x1ab400181ab0376) (w 0x3cc5f88001008a 0x6ec00840838002 0x404180450356 0x2fc400086ad0006))) (q (q (w 0x6ac03340118002 0x1ac25140678002 0x20e45488850372 0x1db40218cdd0039) (w 0x1d46b68f630906 0x20c10081b309fa 0xfdc03389a10c2e 0x268c110894b04ba)) (q (w 0x11400080070022 0x193c61b401d8006 0x268430b86310106 0x19e001825d07ee) (w 0x1ab2043cbf11355 0x200ec001003a 0x18d4302408b83ba 0x1acc69d86311c66))))) (q (q (q (q (w 0x23612e83f70c2e 0x26944b189a1010e 0x232c00080071346 0x44045801d02a6) (w 0x252a00ec003008a 0x4400e808781ca 0x6ec45340018002 0x114000801b1322)) (q (w 0xc4da40018006 0x22cc07e80288023 0x405e898b0037 0x1204473800a803b) (w 0xc0478647198a 0x262c3678135162e 0x1b3c38a802f1166 0x7600086e1003a))) (q (q (w 0xce4124802101d9 0x740a683e68043 0x15b44c5401d8002 0x8e41368f128053) (w 0x8e41399000808b 0x1ec33d82ba8117 0x35c0f0802d0dba 0x14b40268c0480f7)) (q (w 0x1b1403d404d8002 0x7cc23c407b816a 0x1ee03d83350576 0x59403f907d0099) (w 0x42968c050472 0x13600e89d112aa 0x6843678c271705 0xc19a823902ca)))) (q (q (q (w 0x8e40b2815501da 0x25542ba88d50052 0x7402686cf0e2a 0x229200ec0a10dc2) (w 0xbc463404d805e 0x23040ff8068811f 0x24e2ba80e5113e 0x276001856d1305)) (q (w 0x26c04f8645049d 0x2204dc0031c0a 0x14ac34f85110876 0x38ca004c9bf02f2) (w 0x235400481f504ba 0x2f40be858d0136 0x3e0c12740098002 0x59410f81e70342))) (q (q (w 0x22cc0be800912aa 0x405e801d0436 0x271408340098006 0x404d88d512e6) (w 0x262c00e800913a2 0x1c2004c001017a 0xb5c10581430172 0x5f433b83f7111e)) (q (w 0x15d446a851d1166 0x7f44aa409b8b1a 0x7400088b30136 0x6402d409b8012) (w 0x12ec04884870fc6 0x2e2c59b8f01097e 0x25cc795836f137e 0x25540b281fb10b2))))))) (q (q (q (q (q (q (w 0x1acc2c689b50f0e 0x18244df405b8006 0x64563888f0122 0x1704391804709b6) (w 0x20844048487176e 0x21a4435875b0fde 0x1e14431805b10da 0xfbc1f98b99173a)) (q (w 0x21644e2897308aa 0x23543c3895503f6 0x1acc2c689b50aea 0x2c946d040198006) (w 0x16340fd801900b7 0x2400e809b0002 0x2404280008013 0x660d0824e8013))) (q (q (w 0x1102030c0610011 0x39411f800717e2 0x186004800100c2 0x21607281dd113d) (w 0x55405c803118ed 0x20443785cf0c2e 0x1c0ee88ab115a 0xb5c41080030286)) (q (w 0x19dc1f683f710d2 0x74000858d010a 0xc603086cf0012 0x11a040c6b31a39) (w 0x12d404083f30f0a 0x29dc58b88590016 0x1c744a6895102aa 0x16c3c386b31286)))) (q (q (q (w 0x394001858d03f6 0x2400e80310002 0x2fac4a3403180c2 0x17647a2803d0332) (w 0x22201ec52d0222 0x13404781ab025a 0x24a026c5750cee 0xc401e804d031a)) (q (w 0x136000801d0012 0x20844048cd90091 0x21a443587bb0fde 0x185c2b084d510da) (w 0x15b44c3895b0bb2 0x2742b8885900b6 0x1acc000858d03f6 0x74000803d009a))) (q (q (w 0x26aa004c0310012 0xe2a00ec0090826 0x27dc50c87bf00e6 0x14b400483c3029a) (w 0x612018c3f70002 0x1204120805d02a6 0x1bc27e845100ce 0x28412e86170106)) (q (w 0xfdc2c280310ea2 0xf0c4d0836d029a 0x7435981e50a5a 0x2400389a30002) (w 0x14bc4f0401d8006 0x6241cd83ef04aa 0x2b2411081650286 0x74043403d9432))))) (q (q (q (q (w 0x99a00ec0091352 0x258c72840498afa 0x260400080bd134a 0x397a026c009003a) (w 0x2f435985031d2e 0xf0c0a6801d1302 0x16e00080090a5a 0x13429e82630281)) (q (w 0x215c723805b0696 0xc41fb80410f62 0x26a400389a30b9e 0x140c29683c3029a) (w 0x260405e86b31342 0xc0008009003a 0x15ec02188ca8063 0x92c0cb818701d6))) (q (q (w 0xc44a589a90442 0x400e8981017a 0x243c066404d8012 0x6840a284fd0276) (w 0x60403580f9110a 0x232c2c28027030a 0x27d401e82ef13c6 0x8840b289a512c6)) (q (w 0xc44a580170b9e 0x260405e852d0786 0x13430b8001003a 0x26844d480071346) (w 0x3942013c0030012 0x9c3d88cd9140a 0x5c020804d10b2 0x268428189a512c6)))) (q (q (q (w 0x744c080bd0d66 0x268c018894b0002 0xc00489a9000e 0x260aa80528003) (w 0x3b443180950089 0x1aba00ec16500fe 0x39540004027809e 0xf600189b50063)) (q (w 0xeea020c22116ed 0x58c0ef81951816 0x1360008233040e 0x3022027c5a30c81) (w 0x86c38884f9040e 0x3a0400540538002 0xcbc5c989bf01b2 0x63c038805d111e))) (q (q (w 0x8b409687370366 0x11440b182070b46 0x5446a405b87d6 0x14c000822d00b6) (w 0x3ae200ac04d007a 0x87c4c59089025a 0x44aa809702d2 0x40298015045a)) (q (w 0x5600080770132 0xa52026c06501bd 0xa5c00085bb009e 0x13e00085bb052a) (w 0x39c4c58e252111 0x391c07740538002 0x1eec3d3875b13fa 0x13a02dc86d10ce)))))) (q (q (q (q (q (w 0x14e0008e5500a6 0x402980131335 0x438980268027 0x16ec0f7808c804f) (w 0x4c46480270002 0x265c4af803d009e 0x266c020894908b2 0x4e0298001002a)) (q (w 0x410380691165 0x200ac8b30466 0x12468e40278012 0x235401582911a76) (w 0xfdc4b989c50026 0x24020c03d0d66 0x5340bd80010782 0x12601e86b30026))) (q (q (w 0x1efc1c585dd188d 0x2352027c9f71432 0x13c3d880271cfa 0x5340248027937e) (w 0x14b412889d107ee 0x8e44aa80010026 0x17fc6234049802a 0x27dc50c87bf0716)) (q (w 0x1e34266833080a7 0x335c6668789082a 0x14c3d888571026 0x53401e85cf0782) (w 0x16442c986b307ee 0x342030c01306da 0xcfc155868305f2 0x1144447861309fe)))) (q (q (q (w 0xc1c59c872903ee 0x311c32783c91942 0xdb42c885932112 0x26fc02785770f62) (w 0xfdc4e2897300c2 0x262c11c8955029a 0x9444e886b30092 0x4009852d002a)) (q (w 0x98422d40678006 0x1fbc1c5801f1bde 0x21b443388690f4e 0x15dc3ea87c700ce) (w 0x26fc027885719ae 0xdb42c9859100c2 0x1244c5850305de 0xfdc0a68973138a))) (q (q (w 0x9444e8803d0d66 0x255400080130a5a 0x34ba00fc0150472 0x2446a80410ca6) (w 0x4c0a6817b0002 0xfdc0a680270d66 0x14b412889d1004f 0x8e44aa80010026)) (q (w 0x17e43944049802a 0x1e9c11540678bf6 0x391467b886d1e76 0x215c66b857700ce) (w 0xfdc0a685cf00a6 0xdb4281803d0d66 0x15dc30e40538026 0xdb42c9859100a6))))) (q (q (q (q (w 0x274400f80491316 0x411c895504a2 0x271400a80130a5a 0x9bc03d401f92e6) (w 0x1c440eb81e1009a 0x42dd8295180a 0x7c01380498a5a 0x752013c013002a)) (q (w 0x19404881a1034a 0xaca016c07f005a 0x5cc19d80f900b2 0x22c1f7813b0346) (w 0x7483e802d04e6 0x25540b2801700fe 0x7c02486cf004e 0x18200ec013002a))) (q (q (w 0x1e8465b402780a6 0x105426683311942 0xfdc009814d0d66 0x15dc66b87890f1a) (w 0x26fc02787b110ae 0xdb42c98591004e 0x271401e814d07ee 0x7c02486b312e6)) (q (w 0x54009801d1316 0x4e411a907c802b 0x9e0458043029e 0x334022806d20f9) (w 0x59404580270086 0x41f403e8042804f 0x5cc08f8133029e 0x25540b280270276)))) (q (q (q (w 0x744c59089002a 0x56009801f0092 0x76200ecfdd0001 0x22cc0008207026a) (w 0x223c1978414803f 0xe3439c908b1c62 0x13e446a812d1d42 0x1b9c2c28ea0804f)) (q (w 0xfdc00e821b0d66 0x427c89551166 0x21b43dd8026805b 0x22cc1fb8001005a) (w 0x262c2bd801512aa 0x22cc00e821b003e 0x7600088b303d6 0xac020832704ad))) (q (q (w 0x85c3b7401f87ee 0x67408f8903049e 0x225c68f8125046e 0x142013c0030406) (w 0xcdc11e833d019a 0x16143278c37004e 0xdb42288e45111e 0x73427c805b0bc6)) (q (w 0x1acc00f80091316 0xfdc78d825113a2 0x271400a852d0002 0x744aa814d02f6) (w 0x64097401f8026 0x130c06340198006 0x123479d86e30976 0x28643a085690afa))))))))) (q (q (q (q (q (q (w 0xcbc38d87b10f6e 0x9e3c286b300d6 0x10ec23d805700c9 0x7cc182807514ee) (w 0xfcc013888f02ca 0x1f52013c3ef07f2 0x18d43da890701f6 0x34ec20b85930b22)) (q (w 0xf435980131a3a 0x27443598859004e 0x13e400481a911aa 0x271400a8013007a) (w 0x400b801d12e6 0x2c145534009803e 0x3f1c7b040279276 0x27d450c836913c2))) (q (q (w 0x3fc0a587b10e4a 0x25142f1841b021e 0xae05e8503065e 0x347a016c0810179) (w 0x89411b907d05a2 0x334203890e8083 0x223c01685850082 0x5c4b989c50056)) (q (w 0x13e405e90890406 0x3b5c0c240018002 0x10d45e48cbc8057 0x52c0a388e90e46) (w 0x18c474402d8a06 0x3942015c02b1dba 0x2e64016802b0b26 0x1acc42c83f907e6)))) (q (q (q (w 0x401e8013017a 0x7c00b80091316 0x544e28973003a 0x852000c0310026) (w 0x6dc145800b0b5e 0x274c004ce670e06 0x1492009c9d10002 0x266c2878a6500ca)) (q (w 0x1d8200ac00113a6 0x54014401787ea 0xef44d4401d8026 0x44cd89d3003a) (w 0x7e844898a803b 0x262c015cc5b0025 0x22cc4e986fd0036 0x23ac396401b8002))) (q (q (w 0x3b2c0aa809114ee 0x136c848402d9c0a 0x10dc5cf40318b16 0xcb43e087b31802) (w 0x2a143ea86371b12 0xf61fa81fb0ae2 0x16f402f82e10bd9 0x17f440a8741086e)) (q (w 0x1ec43d987b71802 0x18dc6c4832d0f82 0x11c54287d50e7e 0xfc1fa85cf0ae2) (w 0xf40a681fb0062 0x7ec0a6803f0062 0x37401d813e8063 0x223c66f8201006e))))) (q (q (q (q (w 0x15841488b1d0062 0x250c01689a903f6 0x274c4e280130022 0x744aa801b029a) (w 0x26a2008c0010a3a 0x4446a85750212 0x4600089d30026 0x274a009c0130052)) (q (w 0x16a410180011fbe 0xbbc46a80131352 0x744e980111316 0x6d439940118002) (w 0x102400740138122 0x4a007c23902ca 0xa340bf401380ca 0xe5c02580cf02e6))) (q (q (w 0x3b400982730736 0x3c11c816500fe 0x10c066814e8027 0x8e40e3899a8037) (w 0x76000801113a6 0x444e982390181 0xbbc46a40298002 0xa400282350036)) (q (w 0x4c4c58239001e 0x17dc2ea801113a6 0x160018001003a 0x522007c12719dd) (w 0x3c1528271019a 0x9dc0aa81610a26 0x83c17c8cb88023 0x110c5bf82290422)))) (q (q (q (w 0x4423c8091046a 0x46001815504ee 0x144c07082a7001d 0x401082770712) (w 0x3e58e82230022 0x10c0a282a50291 0x9dc74c86a1019a 0x26fc32d8cd30072)) (q (w 0x44e9899b000a 0x103c4e88015003e 0x274c00289bf0cb6 0x152008c0011336) (w 0x4e2ec852d0ada 0x244e8800f0069 0x44e98005137e 0x3e00280110026))) (q (q (w 0x274c00282b1137d 0x284000800f1352 0x22dc0ee89d2800b 0x2410d400f8002) (w 0x60c6dd4011801e 0x62009c1d31316 0x4c459401582c2 0x4c01a89a88027)) (q (w 0x3c6a3800f0022 0x13f403a80788023 0x3c37e80108027 0x446a388b28023) (w 0x7cc03a400f801e 0x8f427e8b170c16 0x224a008c1550452 0x1204008805d053e)))))) (q (q (q (q (q (w 0x7ec005845109c6 0x29dc30b825d00de 0x274c00389c3162e 0x53401989b902aa) (w 0x4002800f0376 0xcbc767400b8006 0x361c07a4011800a 0x1d441fa83f10e86)) (q (w 0x1740c28bc5004e 0x4444984fd0902 0x974037845108a6 0x274c00389c30c2e) (w 0x53400588d903e2 0x26e44e6800f0376 0x2e00180050002 0x2c4ac80e513a5))) (q (q (w 0x2ac44e9400b8002 0x6ea005c0010016 0x1e200cc0050006 0x238c0c2888f00ba) (w 0x2a1200dc005029a 0x15c400b8d890c4e 0x5340fd85610522 0x1d6c40687590f72)) (q (w 0x347c6428014802f 0x5c447810b0402 0x55458e8cc50036 0x244e881fb138a) (w 0x274401a80051a8e 0x250c0bd8f1b0012 0x3c00580191a8e 0x2c6a38955000a)))) (q (q (q (w 0x566a389a88013 0x3af2004c00b0012 0x9409f843b09de 0x5e2058165193e) (w 0x666a38d3113a1 0xa642e78617175d 0x8c40118255137e 0x50c08e8ebb002e)) (q (w 0x5942438b871cc6 0x1ac0d68973136a 0x351c4318013111e 0x1c7a00bc003000a) (w 0xcbc00b87590f72 0x7ec4318013111e 0x2c6a3800f0376 0x351c01a8003000a))) (q (q (w 0x54004800b0032 0x42400540098016 0x17ac4c540098012 0x2562004c0010012) (w 0x1474004400b81ca 0x4e00089d2801f 0x2200ac02f0011 0x4c1de80178056)) (q (w 0x24006899a8033 0x3600980170032 0x14b40dd81dd116d 0x2ac400180050002) (w 0x32009c00d0002 0x4e00980179a8e 0x40098015133d 0x346a38001135a))))) (q (q (w 0x340098100802b 0x26e200cc001002a 0xc00a800d1c92 0x2fc449401b8002) (w 0x534177801111b2 0x351c0d580cb116e 0x444367800716ee 0x185c12e80190026)) (q (w 0x5400687130036 0xc00780090002 0x5c4e14003800a 0x400680070006) (w 0x3400b800a8007 0x30002 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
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
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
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
  intro h28 h30 h32 h44 h46 h58 h59 h64 h79 h100 h108 h116 h120 h122 h123 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2753081 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u79 Z805 79),(R u79 Z1591 79),(R Z2615 u59 59)⟩,⟨⟨(R u100 Z180 100),Z3907,(R u100 Z180 100),(R u100 Z180 100)⟩,Z983,(R (R (R u100 Z1869 100) u108 108) u116 116),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z465,Z4008,Z465,Z465⟩,(R u21 Z1131 21),Z2064,Z3291⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4115,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,Z1352,(R u46 Z2353 46),Z3522⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 (R u65 Z868 65) 85),(R u37 (R u1 Z1666 1) 37),Z2700⟩,⟨⟨(R Z295 u69 69),Z3926,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1015 u28 28),(R u46 (R u37 Z1907 37) 46),(R u121 Z2943 121)⟩,⟨⟨Z488,Z4028,Z488,Z488⟩,(R u85 Z1171 85),(R (R Z2141 u44 44) u58 58),Z3323⟩,⟨⟨(R u79 Z648 79),Z4133,(R u79 Z648 79),(R u79 Z648 79)⟩,Z1422,Z2414,Z3575⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3825,(R u1 Z92 1),(R u1 Z92 1)⟩,Z923,(R u100 Z1752 100),(R u120 Z2792 120)⟩,⟨⟨Z371,Z3945,Z371,Z371⟩,(R u21 Z1052 21),(R u37 Z1972 37),(R u121 Z3132 121)⟩,⟨⟨Z507,Z4049,Z507,Z507⟩,(R Z1229 u96 96),(R (R Z2219 u108 108) u123 123),Z3395⟩,⟨⟨(R Z722 u110 110),Z4152,(R Z722 u110 110),(R Z722 u110 110)⟩,(R u21 Z1462 21),(R (R Z2460 u44 44) u64 64),Z3635⟩⟩,⟨⟨⟨Z147,Z3879,Z147,Z147⟩,Z953,(R u100 Z1798 100),(R u120 Z2840 120)⟩,⟨⟨(R u1 Z408 1),Z3984,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u21 Z1082 21),(R u100 Z2042 100),Z3211⟩,⟨⟨(R u79 Z544 79),Z4084,(R u79 Z544 79),(R u79 Z544 79)⟩,Z1296,(R u46 Z2332 46),Z3446⟩,⟨(R u79 Z771 79),Z1545,Z2554,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3762,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u79 Z812 79),Z1597,Z2636⟩,⟨⟨Z184,Z3911,Z184,Z184⟩,Z989,(R u37 Z1878 37),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨Z471,Z4014,Z471,Z471⟩,(R u21 Z1143 21),(R u57 Z2076 57),Z3296⟩,⟨⟨Z597,Z4119,Z597,Z597⟩,(R (R Z1365 u28 28) u59 59),Z2385,Z3536⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3793,(R u65 Z63 65),(R u65 Z63 65)⟩,Z894,(R u101 (R u65 Z1692 65) 101),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z3931,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,Z1020,(R u101 Z1932 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z495,Z4033,Z495,Z495⟩,(R u32 Z1190 32),(R (R Z2168 u110 110) u122 122),Z3331⟩,⟨⟨(R u79 Z660 79),(R Z4138 u60 60),(R u79 Z660 79),(R u79 Z660 79)⟩,Z1429,(R u79 Z2418 79),Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3841,(R u65 Z115 65),(R u65 Z115 65)⟩,Z927,Z1756,Z2796⟩,⟨⟨Z379,Z3951,Z379,Z379⟩,(R u85 Z1061 85),(R u101 Z1987 101),(R u121 Z3144 121)⟩,⟨⟨Z520,Z4055,Z520,Z520⟩,(R u57 Z1245 57),Z2276,Z3420⟩,⟨⟨(R u79 Z754 79),Z4158,(R u79 Z754 79),(R u79 Z754 79)⟩,(R u85 Z1481 85),(R Z2485 u110 110),Z3644⟩⟩,⟨⟨⟨Z155,Z3883,Z155,Z155⟩,Z959,Z1808,Z2850⟩,⟨⟨(R u65 Z437 65),Z3991,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u85 Z1104 85),Z2046,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z548,Z4088,Z548,Z548⟩,(R (R Z1313 u30 30) u58 58),(R u46 Z2339 46),Z3500⟩,⟨(R u79 Z775 79),(R Z1549 u96 96),(R Z2563 u58 58),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3773,(R u65 Z27 65),(R u65 Z27 65)⟩,Z821,(R u32 Z1614 32),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z188,Z3916,Z188,Z188⟩,Z996,(R u101 Z1890 101),(R u57 Z2926 57)⟩,⟨⟨Z475,Z4018,Z475,Z475⟩,(R u85 Z1157 85),(R u121 Z2096 121),(R u120 Z3304 120)⟩,⟨⟨(R Z614 u108 108),Z4124,(R Z614 u108 108),(R Z614 u108 108)⟩,Z1372,Z2394,Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,Z899,Z1712,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z333,Z3935,Z333,Z333⟩,Z1032,(R u101 Z1941 101),Z3105⟩,⟨⟨Z499,Z4039,Z499,Z499⟩,(R Z1205 u56 56),(R (R Z2191 u44 44) u59 59),Z3339⟩,⟨⟨Z702,Z4142,Z702,Z702⟩,Z1436,Z2425,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3868,(R u65 Z126 65),(R u65 Z126 65)⟩,Z933,Z1765,Z2823⟩,⟨⟨Z396,Z3955,Z396,Z396⟩,(R u85 Z1066 85),(R u101 Z1998 101),(R u46 Z3166 46)⟩,⟨⟨Z532,Z4059,Z532,Z532⟩,(R u121 Z1265 121),(R u37 Z2291 37),Z3432⟩,⟨⟨(R u79 Z761 79),(R Z4165 u60 60),(R u79 Z761 79),(R u79 Z761 79)⟩,(R u85 Z1490 85),Z2511,Z3661⟩⟩,⟨⟨⟨Z172,Z3896,Z172,Z172⟩,Z969,Z1817,(R u120 Z2887 120)⟩,⟨⟨(R u65 Z447 65),Z3997,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u85 Z1108 85),(R u100 Z2050 100),Z3241⟩,⟨⟨(R u79 Z555 79),Z4093,(R u79 Z555 79),(R u79 Z555 79)⟩,Z1325,(R u46 Z2343 46),Z3509⟩,⟨Z790,(R u32 Z1554 32),(R (R Z2589 u116 116) u122 122),Z3721⟩⟩⟩,⟨⟨⟨⟨Z35,Z3780,Z35,Z35⟩,(R u21 (R u1 Z842 1) 21),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z2668 u36 36) u56 56) u60 60)⟩,⟨⟨Z287,Z3921,Z287,Z287⟩,(R Z1010 u28 28),(R u101 Z1898 101),(R u121 Z2939 121)⟩,⟨⟨Z480,Z4024,Z480,Z480⟩,(R u85 Z1167 85),(R u121 Z2109 121),Z3318⟩,⟨⟨(R (R Z640 u5 5) u15 15),Z4128,(R (R Z640 u5 5) u15 15),(R (R Z640 u5 5) u15 15)⟩,(R Z1390 u123 123),Z2409,Z3569⟩⟩,⟨⟨⟨Z87,Z3820,Z87,Z87⟩,Z906,(R Z1735 u36 36),(R Z2776 u56 56)⟩,⟨⟨(R u79 Z344 79),Z3941,(R u79 Z344 79),(R u79 Z344 79)⟩,(R Z1039 u116 116),(R u37 Z1960 37),(R u57 Z3117 57)⟩,⟨⟨Z503,Z4044,Z503,Z503⟩,Z1220,(R Z2196 u59 59),Z3353⟩,⟨⟨Z718,Z4147,Z718,Z718⟩,(R Z1443 u96 96),Z2429,Z3618⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,(R u65 Z130 65),(R u65 Z130 65)⟩,Z943,(R Z1787 u36 36),(R Z2830 u56 56)⟩,⟨⟨Z403,Z3960,Z403,Z403⟩,(R u85 (R Z1075 u69 69) 85),Z2011,(R Z3206 u122 122)⟩,⟨⟨(R u79 Z539 79),Z4064,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3437⟩,⟨(R u79 Z765 79),Z1533,Z2542,Z3668⟩⟩,⟨⟨⟨(R u100 Z176 100),Z3901,(R u100 Z176 100),(R u100 Z176 100)⟩,Z979,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2899 120)⟩,⟨⟨Z459,Z4001,Z459,Z459⟩,(R u85 Z1112 85),(R u120 (R u100 Z2054 100) 120),(R Z3259 u123 123)⟩,⟨⟨Z562,Z4100,Z562,Z562⟩,(R Z1338 u122 122),(R u46 Z2347 46),Z3515⟩,⟨Z795,(R u32 Z1562 32),Z2600,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3758,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u79 Z807 79),Z1592,(R Z2616 u59 59)⟩,⟨⟨Z181,Z3908,Z181,Z181⟩,Z984,(R (R (R u100 Z1870 100) u108 108) u116 116),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z466,(R Z4011 u60 60),Z466,Z466⟩,(R u21 Z1133 21),(R u57 Z2067 57),(R u120 Z3292 120)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z4116,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1358,(R u46 Z2354 46),Z3524⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3789,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 (R u65 Z873 65) 85),(R u37 (R u1 Z1672 1) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R Z296 u69 69),Z3927,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1016,(R u46 (R u37 Z1910 37) 46),(R u121 Z2944 121)⟩,⟨⟨Z489,Z4029,Z489,Z489⟩,Z1180,(R (R (R Z2164 u108 108) u110 110) u122 122),Z3325⟩,⟨⟨Z651,Z4134,Z651,Z651⟩,Z1423,(R u79 Z2415 79),Z3577⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3830,(R u1 Z102 1),(R u1 Z102 1)⟩,Z924,(R u100 Z1753 100),(R u120 Z2793 120)⟩,⟨⟨Z372,Z3947,Z372,Z372⟩,(R u21 Z1057 21),(R u37 Z1974 37),(R u121 Z3137 121)⟩,⟨⟨Z512,Z4051,Z512,Z512⟩,Z1235,(R (R Z2220 u108 108) u123 123),Z3410⟩,⟨⟨(R Z723 u110 110),Z4153,(R Z723 u110 110),(R Z723 u110 110)⟩,(R Z1470 u30 30),(R (R Z2482 u108 108) u110 110),Z3639⟩⟩,⟨⟨⟨Z149,Z3880,Z149,Z149⟩,Z954,(R u100 Z1799 100),(R u120 Z2841 120)⟩,⟨⟨(R u1 Z417 1),Z3985,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u21 Z1083 21),(R u120 (R u100 Z2043 100) 120),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u79 Z545 79),Z4085,(R u79 Z545 79),(R u79 Z545 79)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u46 Z2333 46),Z3449⟩,⟨(R u79 Z772 79),Z1546,Z2557,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3763,(R u65 Z23 65),(R u65 Z23 65)⟩,Z814,(R u79 Z1598 79),Z2639⟩,⟨⟨(R u100 Z185 100),Z3912,(R u100 Z185 100),(R u100 Z185 100)⟩,Z990,(R u37 Z1879 37),(R u57 Z2923 57)⟩,⟨⟨Z472,Z4015,Z472,Z472⟩,(R u21 Z1144 21),(R u57 Z2080 57),(R u120 Z3298 120)⟩,⟨⟨Z605,(R Z4121 u60 60),Z605,Z605⟩,(R (R Z1366 u28 28) u59 59),Z2387,Z3546⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,Z896,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z3932,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1023,(R u101 Z1934 101),(R (R (R Z3101 u108 108) u122 122) u123 123)⟩,⟨⟨Z496,Z4034,Z496,Z496⟩,(R u32 Z1193 32),(R (R (R Z2169 u108 108) u110 110) u122 122),Z3333⟩,⟨⟨(R Z669 u69 69),Z4139,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1430,Z2420,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3854,(R u65 Z116 65),(R u65 Z116 65)⟩,Z929,Z1757,Z2797⟩,⟨⟨Z391,Z3952,Z391,Z391⟩,(R u85 Z1062 85),(R u101 Z1995 101),(R u121 Z3150 121)⟩,⟨⟨Z521,Z4056,Z521,Z521⟩,(R u57 Z1248 57),(R u46 (R u37 Z2278 37) 46),Z3424⟩,⟨⟨(R u79 Z756 79),Z4159,(R u79 Z756 79),(R u79 Z756 79)⟩,(R u85 Z1482 85),(R Z2486 u108 108),Z3645⟩⟩,⟨⟨⟨Z158,Z3885,Z158,Z158⟩,Z962,Z1809,Z2851⟩,⟨⟨(R u65 Z440 65),Z3992,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u85 Z1105 85),(R u120 Z2047 120),(R Z3237 u59 59)⟩,⟨⟨(R u79 Z550 79),Z4089,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u46 Z2340 46),Z3505⟩,⟨(R u79 Z776 79),(R Z1550 u96 96),(R Z2565 u58 58),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3775,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z829 u96 96),(R u32 (R (R Z1627 u28 28) u30 30) 32),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨Z261,Z3917,Z261,Z261⟩,Z1001,(R u101 Z1891 101),(R u57 Z2927 57)⟩,⟨⟨Z477,Z4020,Z477,Z477⟩,(R u85 Z1158 85),(R u121 Z2100 121),(R u120 Z3307 120)⟩,⟨⟨(R Z615 u108 108),Z4125,(R Z615 u108 108),(R Z615 u108 108)⟩,Z1375,Z2399,Z3564⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,Z901,Z1729,Z2753⟩,⟨⟨(R u79 Z334 79),(R Z3937 u60 60),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1036,(R Z1957 u110 110),(R u57 Z3106 57)⟩,⟨⟨Z500,Z4040,Z500,Z500⟩,Z1214,(R (R Z2193 u44 44) u59 59),Z3341⟩,⟨⟨Z705,Z4143,Z705,Z705⟩,Z1440,(R u79 Z2426 79),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3870,(R u65 Z127 65),(R u65 Z127 65)⟩,Z934,Z1782,Z2824⟩,⟨⟨Z400,Z3956,Z400,Z400⟩,(R u85 Z1068 85),(R u101 Z1999 101),(R (R (R Z3180 u30 30) u58 58) u64 64)⟩,⟨⟨(R Z533 u15 15),Z4060,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u121 Z1268 121),(R u101 Z2313 101),Z3433⟩,⟨⟨(R u79 Z762 79),(R Z4166 u60 60),(R u79 Z762 79),(R u79 Z762 79)⟩,(R u85 Z1493 85),(R u121 Z2516 121),Z3663⟩⟩,⟨⟨⟨Z173,Z3898,Z173,Z173⟩,Z970,(R u100 Z1845 100),(R u120 Z2893 120)⟩,⟨⟨(R u65 Z449 65),Z3998,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u85 Z1109 85),(R u120 Z2051 120),Z3245⟩,⟨⟨(R u79 Z556 79),(R Z4097 u60 60),(R u79 Z556 79),(R u79 Z556 79)⟩,Z1328,(R u46 Z2344 46),Z3510⟩,⟨(R u32 Z791 32),(R u32 Z1557 32),(R (R Z2591 u116 116) u122 122),Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3783,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 (R u1 Z847 1) 21),(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R Z2669 u56 56) u60 60)⟩,⟨⟨Z288,Z3922,Z288,Z288⟩,(R Z1011 u28 28),(R u101 (R Z1904 u69 69) 101),(R u121 Z2940 121)⟩,⟨⟨Z481,Z4025,Z481,Z481⟩,(R u85 Z1168 85),Z2112,Z3319⟩,⟨⟨(R (R Z642 u5 5) u15 15),(R Z4130 u60 60),(R (R Z642 u5 5) u15 15),(R (R Z642 u5 5) u15 15)⟩,(R Z1391 u123 123),Z2411,Z3570⟩⟩,⟨⟨⟨Z88,Z3821,Z88,Z88⟩,Z920,(R u100 Z1749 100),(R Z2777 u56 56)⟩,⟨⟨(R u79 Z346 79),Z3942,(R u79 Z346 79),(R u79 Z346 79)⟩,(R Z1040 u116 116),(R u37 Z1961 37),(R u57 Z3118 57)⟩,⟨⟨Z504,Z4045,Z504,Z504⟩,(R u120 Z1221 120),Z2207,Z3359⟩,⟨⟨(R Z719 u110 110),Z4148,(R Z719 u110 110),(R Z719 u110 110)⟩,(R Z1445 u96 96),Z2435,Z3619⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,Z944,(R Z1788 u36 36),(R u120 Z2837 120)⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,Z1076,Z2020,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨Z541,Z4081,Z541,Z541⟩,(R u121 Z1280 121),(R u101 Z2322 101),Z3439⟩,⟨(R u79 Z766 79),Z1536,Z2545,Z3670⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3902,(R u100 Z177 100),(R u100 Z177 100)⟩,Z980,(R (R u100 Z1866 100) u108 108),(R u120 Z2900 120)⟩,⟨⟨Z460,Z4002,Z460,Z460⟩,Z1128,(R u100 Z2055 100),(R Z3260 u123 123)⟩,⟨⟨Z565,Z4101,Z565,Z565⟩,(R Z1339 u122 122),(R u46 Z2348 46),Z3517⟩,⟨(R u32 Z796 32),Z1566,Z2601,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3759,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u79 Z808 79),(R u79 Z1595 79),(R Z2618 u59 59)⟩,⟨⟨(R u100 Z182 100),Z3909,(R u100 Z182 100),(R u100 Z182 100)⟩,Z985,(R u37 Z1873 37),(R u120 Z2909 120)⟩,⟨⟨Z469,(R Z4012 u60 60),Z469,Z469⟩,(R u21 Z1140 21),(R u57 Z2070 57),Z3293⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4117,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,(R (R Z1363 u28 28) u59 59),Z2382,Z3525⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3791,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 (R u65 Z875 65) 85),(R u37 (R u1 Z1677 1) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z297 u69 69),Z3929,(R Z297 u69 69),(R Z297 u69 69)⟩,Z1017,(R u37 Z1911 37),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z491,(R Z4031 u60 60),Z491,Z491⟩,Z1182,(R (R (R Z2166 u108 108) u110 110) u122 122),Z3327⟩,⟨⟨(R u79 Z656 79),Z4135,(R u79 Z656 79),(R u79 Z656 79)⟩,Z1424,Z2416,Z3578⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,Z925,(R u100 Z1754 100),(R u120 Z2794 120)⟩,⟨⟨Z377,Z3948,Z377,Z377⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1985 101),(R u121 Z3138 121)⟩,⟨⟨Z515,Z4052,Z515,Z515⟩,(R u57 Z1239 57),(R (R Z2221 u108 108) u123 123),Z3412⟩,⟨⟨(R u79 Z752 79),(R Z4156 u60 60),(R u79 Z752 79),(R u79 Z752 79)⟩,(R u85 Z1475 85),(R (R Z2483 u108 108) u110 110),Z3641⟩⟩,⟨⟨⟨Z152,Z3881,Z152,Z152⟩,Z956,(R u100 Z1800 100),(R u120 Z2842 120)⟩,⟨⟨Z429,Z3986,Z429,Z429⟩,(R Z1102 u30 30),(R u100 Z2044 100),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z546,Z4086,Z546,Z546⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u46 Z2335 46),Z3495⟩,⟨(R u79 Z773 79),(R Z1547 u96 96),Z2560,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3764,(R u65 Z25 65),(R u65 Z25 65)⟩,Z816,(R u79 Z1599 79),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨(R u100 Z186 100),Z3913,(R u100 Z186 100),(R u100 Z186 100)⟩,Z992,(R u37 (R Z1888 u5 5) 37),(R u57 Z2924 57)⟩,⟨⟨Z473,Z4016,Z473,Z473⟩,Z1154,(R u57 Z2083 57),(R u120 Z3301 120)⟩,⟨⟨Z612,Z4122,Z612,Z612⟩,(R Z1367 u59 59),Z2388,Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R u65 Z65 65),(R u65 Z65 65)⟩,Z897,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u79 Z331 79),Z3933,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1026,(R u101 Z1937 101),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z497,Z4036,Z497,Z497⟩,(R u32 Z1196 32),Z2170,Z3335⟩,⟨⟨Z671,Z4140,Z671,Z671⟩,Z1434,(R u79 Z2421 79),Z3610⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,Z930,Z1758,Z2804⟩,⟨⟨Z392,Z3953,Z392,Z392⟩,(R u85 Z1064 85),(R u101 Z1996 101),Z3155⟩,⟨⟨Z522,Z4057,Z522,Z522⟩,(R u57 Z1251 57),(R u46 (R u37 Z2281 37) 46),Z3427⟩,⟨⟨(R u79 Z757 79),Z4160,(R u79 Z757 79),(R u79 Z757 79)⟩,(R u85 Z1487 85),(R (R Z2487 u108 108) u110 110),Z3649⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3886,(R Z163 u36 36),(R Z163 u36 36)⟩,Z967,Z1810,Z2852⟩,⟨⟨(R u65 Z441 65),Z3995,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u85 Z1106 85),(R u100 Z2048 100),Z3239⟩,⟨⟨(R u79 Z551 79),Z4090,(R u79 Z551 79),(R u79 Z551 79)⟩,Z1316,(R u46 Z2341 46),Z3506⟩,⟨Z777,(R Z1552 u96 96),(R Z2566 u58 58),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3776,(R u65 Z32 65),(R u65 Z32 65)⟩,Z830,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),(R Z2646 u123 123)⟩,⟨⟨(R Z269 u5 5),Z3918,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1002,(R u101 Z1894 101),(R u57 Z2928 57)⟩,⟨⟨Z478,Z4021,Z478,Z478⟩,(R u85 Z1159 85),(R u121 Z2102 121),(R Z3313 u96 96)⟩,⟨⟨(R Z616 u108 108),Z4126,(R Z616 u108 108),(R Z616 u108 108)⟩,Z1384,(R Z2404 u15 15),Z3566⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R u65 Z70 65),(R u65 Z70 65)⟩,Z902,Z1732,Z2770⟩,⟨⟨(R u79 Z335 79),Z3938,(R u79 Z335 79),(R u79 Z335 79)⟩,(R Z1037 u116 116),Z1958,(R u57 Z3111 57)⟩,⟨⟨Z501,Z4041,Z501,Z501⟩,(R u120 Z1215 120),(R (R Z2194 u44 44) u59 59),Z3351⟩,⟨⟨Z708,(R Z4145 u60 60),Z708,Z708⟩,(R Z1441 u96 96),(R u79 Z2427 79),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3871,(R u65 Z128 65),(R u65 Z128 65)⟩,Z936,Z1783,Z2826⟩,⟨⟨Z401,(R Z3958 u60 60),Z401,Z401⟩,(R u85 Z1069 85),(R u101 Z2000 101),Z3188⟩,⟨⟨(R Z534 u15 15),(R Z4062 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u121 Z1271 121),(R u101 Z2316 101),Z3434⟩,⟨⟨(R u79 Z763 79),Z4167,(R u79 Z763 79),(R u79 Z763 79)⟩,Z1496,Z2537,Z3665⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3899,(R u100 Z174 100),(R u100 Z174 100)⟩,Z971,(R u100 Z1848 100),(R u120 Z2894 120)⟩,⟨⟨(R u65 Z450 65),Z3999,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u85 Z1110 85),Z2052,Z3246⟩,⟨⟨(R u79 Z557 79),(R Z4098 u60 60),(R u79 Z557 79),(R u79 Z557 79)⟩,(R Z1336 u122 122),(R u46 Z2345 46),Z3512⟩,⟨(R u32 Z793 32),(R u32 Z1558 32),(R (R Z2593 u116 116) u122 122),Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3784,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R u1 Z849 1) 21),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R (R Z2672 u36 36) u56 56) u60 60)⟩,⟨⟨Z291,Z3923,Z291,Z291⟩,(R Z1013 u28 28),Z1905,(R u121 Z2941 121)⟩,⟨⟨Z484,Z4026,Z484,Z484⟩,(R u85 Z1169 85),Z2117,Z3321⟩,⟨⟨(R u79 Z645 79),Z4131,(R u79 Z645 79),(R u79 Z645 79)⟩,(R Z1392 u123 123),(R u79 Z2412 79),Z3572⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,Z921,(R u100 Z1750 100),(R u120 Z2790 120)⟩,⟨⟨(R Z349 u69 69),Z3943,(R Z349 u69 69),(R Z349 u69 69)⟩,(R Z1041 u116 116),(R u37 Z1969 37),(R u57 Z3124 57)⟩,⟨⟨Z505,(R Z4047 u60 60),Z505,Z505⟩,(R u120 Z1224 120),Z2214,Z3372⟩,⟨⟨(R Z720 u110 110),Z4149,(R Z720 u110 110),(R Z720 u110 110)⟩,(R Z1446 u96 96),(R u46 Z2437 46),Z3620⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,Z945,(R u100 Z1796 100),(R u120 Z2838 120)⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,(R u21 Z1077 21),(R (R Z2032 u36 36) u56 56),(R (R Z3209 u110 110) u122 122)⟩,⟨⟨Z542,Z4082,Z542,Z542⟩,Z1282,(R Z2325 u110 110),Z3443⟩,⟨(R u79 Z768 79),Z1543,Z2548,Z3689⟩⟩,⟨⟨⟨Z178,Z3904,Z178,Z178⟩,Z981,(R (R u100 Z1867 100) u116 116),(R u120 Z2905 120)⟩,⟨⟨Z462,Z4004,Z462,Z462⟩,Z1129,(R u120 (R u100 Z2056 100) 120),(R Z3262 u123 123)⟩,⟨⟨Z566,Z4102,Z566,Z566⟩,(R Z1340 u122 122),(R u46 Z2349 46),Z3519⟩,⟨(R u32 Z797 32),Z1571,Z2604,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3760,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u79 Z810 79),(R u79 Z1596 79),(R Z2620 u59 59)⟩,⟨⟨(R u100 Z183 100),Z3910,(R u100 Z183 100),(R u100 Z183 100)⟩,Z988,(R u37 Z1875 37),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z470,Z4013,Z470,Z470⟩,(R u21 Z1142 21),(R u57 Z2074 57),(R u120 Z3295 120)⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4118,(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,(R (R Z1364 u28 28) u59 59),Z2383,Z3531⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3792,(R u65 Z62 65),(R u65 Z62 65)⟩,Z883,(R u37 (R u1 Z1678 1) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R Z298 u69 69),Z3930,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1018,(R u46 (R u37 Z1913 37) 46),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123)⟩,⟨⟨Z492,Z4032,Z492,Z492⟩,(R u32 Z1187 32),(R (R Z2167 u108 108) u122 122),Z3328⟩,⟨⟨(R u79 Z657 79),Z4136,(R u79 Z657 79),(R u79 Z657 79)⟩,Z1428,(R u79 Z2417 79),Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3835,(R u1 Z104 1),(R u1 Z104 1)⟩,Z926,Z1755,(R u120 Z2795 120)⟩,⟨⟨Z378,Z3950,Z378,Z378⟩,(R u85 Z1060 85),(R u101 Z1986 101),(R u121 Z3143 121)⟩,⟨⟨Z516,Z4054,Z516,Z516⟩,(R u57 Z1242 57),(R Z2222 u123 123),Z3417⟩,⟨⟨(R u79 Z753 79),(R Z4157 u60 60),(R u79 Z753 79),(R u79 Z753 79)⟩,(R u85 Z1478 85),(R (R Z2484 u108 108) u110 110),Z3642⟩⟩,⟨⟨⟨Z153,Z3882,Z153,Z153⟩,Z957,(R u100 Z1801 100),Z2849⟩,⟨⟨(R u65 Z434 65),Z3990,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u85 Z1103 85),(R u120 Z2045 120),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z547,Z4087,Z547,Z547⟩,(R (R Z1312 u28 28) u58 58),(R u46 Z2336 46),Z3496⟩,⟨(R u79 Z774 79),(R Z1548 u96 96),(R Z2562 u58 58),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3767,(R u65 Z26 65),(R u65 Z26 65)⟩,Z818,(R Z1601 u96 96),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R u100 Z187 100),(R Z3915 u60 60),(R u100 Z187 100),(R u100 Z187 100)⟩,Z995,(R u101 Z1889 101),(R u57 Z2925 57)⟩,⟨⟨Z474,Z4017,Z474,Z474⟩,(R u85 Z1156 85),(R u121 Z2093 121),Z3302⟩,⟨⟨(R Z613 u108 108),Z4123,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1369,Z2390,Z3559⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,Z898,(R u101 (R u65 Z1704 65) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z332,Z3934,Z332,Z332⟩,Z1029,(R u101 Z1938 101),(R (R (R Z3104 u108 108) u116 116) u122 122)⟩,⟨⟨Z498,Z4037,Z498,Z498⟩,(R u32 Z1199 32),Z2188,Z3337⟩,⟨⟨Z698,Z4141,Z698,Z698⟩,Z1435,(R u79 Z2424 79),Z3613⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,Z932,Z1763,Z2806⟩,⟨⟨Z395,Z3954,Z395,Z395⟩,(R u85 Z1065 85),(R u101 Z1997 101),Z3158⟩,⟨⟨Z528,Z4058,Z528,Z528⟩,Z1256,(R u46 (R u37 Z2284 37) 46),Z3430⟩,⟨⟨(R u79 Z760 79),Z4161,(R u79 Z760 79),(R u79 Z760 79)⟩,(R u85 Z1488 85),(R u57 Z2490 57),Z3651⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3895,(R Z164 u36 36),(R Z164 u36 36)⟩,Z968,Z1811,Z2858⟩,⟨⟨(R u65 Z443 65),Z3996,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2049 100) 120),Z3240⟩,⟨⟨Z554,Z4092,Z554,Z554⟩,Z1317,(R u46 Z2342 46),Z3508⟩,⟨(R u32 Z789 32),Z1553,(R (R Z2588 u116 116) u122 122),Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3778,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 (R u1 Z836 1) 21),(R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64),Z2651⟩,⟨⟨Z284,Z3920,Z284,Z284⟩,Z1008,(R u101 Z1895 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z479,Z4023,Z479,Z479⟩,(R u85 Z1166 85),(R u121 Z2106 121),Z3317⟩,⟨⟨(R Z617 u108 108),Z4127,(R Z617 u108 108),(R Z617 u108 108)⟩,(R Z1389 u123 123),(R Z2406 u15 15),Z3568⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,Z903,(R Z1734 u36 36),Z2771⟩,⟨⟨(R u79 Z343 79),Z3939,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1038 u116 116),(R u37 Z1959 37),(R u57 Z3112 57)⟩,⟨⟨Z502,Z4042,Z502,Z502⟩,(R u120 Z1218 120),(R (R Z2195 u44 44) u59 59),Z3352⟩,⟨⟨Z714,Z4146,Z714,Z714⟩,(R Z1442 u96 96),(R u79 Z2428 79),Z3617⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3873,(R u65 Z129 65),(R u65 Z129 65)⟩,Z941,Z1785,(R Z2829 u56 56)⟩,⟨⟨Z402,Z3959,Z402,Z402⟩,(R u85 Z1073 85),Z2009,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R Z538 u15 15),Z4063,(R Z538 u15 15),(R Z538 u15 15)⟩,(R u121 Z1274 121),(R u101 Z2317 101),Z3436⟩,⟨(R u79 Z764 79),Z1532,Z2541,Z3666⟩⟩,⟨⟨⟨Z175,Z3900,Z175,Z175⟩,Z972,(R u100 Z1857 100),(R u120 Z2895 120)⟩,⟨⟨Z455,Z4000,Z455,Z455⟩,(R u85 Z1111 85),(R u120 Z2053 120),(R Z3258 u123 123)⟩,⟨⟨Z558,Z4099,Z558,Z558⟩,(R Z1337 u122 122),(R u46 Z2346 46),Z3514⟩,⟨(R u32 Z794 32),(R u32 Z1560 32),Z2594,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3786,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 (R u65 Z862 65) 85),Z1659,(R (R (R Z2673 u36 36) u56 56) u60 60)⟩,⟨⟨Z293,Z3924,Z293,Z293⟩,(R Z1014 u28 28),(R u37 Z1906 37),(R u121 Z2942 121)⟩,⟨⟨Z486,Z4027,Z486,Z486⟩,(R u85 Z1170 85),(R u46 Z2135 46),Z3322⟩,⟨⟨(R u79 Z647 79),Z4132,(R u79 Z647 79),(R u79 Z647 79)⟩,(R Z1393 u123 123),Z2413,Z3574⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,(R u100 Z1751 100),(R u120 Z2791 120)⟩,⟨⟨Z353,Z3944,Z353,Z353⟩,(R u21 Z1044 21),(R u37 Z1970 37),Z3129⟩,⟨⟨Z506,Z4048,Z506,Z506⟩,(R u120 Z1227 120),(R (R Z2217 u108 108) u123 123),Z3390⟩,⟨⟨(R Z721 u110 110),(R Z4151 u60 60),(R Z721 u110 110),(R Z721 u110 110)⟩,Z1447,(R u46 Z2439 46),Z3632⟩⟩,⟨⟨⟨Z146,Z3878,Z146,Z146⟩,Z946,(R u100 Z1797 100),(R u120 Z2839 120)⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,(R u21 Z1080 21),(R (R Z2034 u36 36) u56 56),(R (R Z3210 u110 110) u122 122)⟩,⟨⟨(R u79 Z543 79),Z4083,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1288,(R u46 Z2330 46),Z3445⟩,⟨(R u79 Z770 79),Z1544,Z2553,Z3690⟩⟩,⟨⟨⟨Z179,Z3905,Z179,Z179⟩,Z982,(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z463,Z4007,Z463,Z463⟩,(R u21 Z1130 21),(R u120 Z2057 120),(R Z3263 u123 123)⟩,⟨⟨Z567,Z4114,Z567,Z567⟩,Z1341,(R u46 Z2351 46),Z3521⟩,⟨(R u79 Z804 79),(R Z1579 u15 15),Z2613,Z3754⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
