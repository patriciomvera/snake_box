import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2728545 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15301853284) (lf 155655) (lf 155655)) (lf 12819243183) (lf 16040714439) (lf 1711436585126035516)) (node (lf 13892706439) (lf 34638307680295) (lf 68725718491165) (lf 3227943)) (node (lf 14698373275) (lf 68723570810909) (lf 9076870068535266164902) (lf 3375461)) (node (lf 88858040197222780681601030) (lf 811075) (lf 1076488969238724782) (lf 16644276252))) (node (node (lf 565253) (lf 91882494582086001678942224) (lf 123709085556881) (lf 141304224751841)) (node (lf 12013756563) (lf 9076653868811560468630) (lf 16980353181) (lf 3522869)) (node (lf 10805797015) (lf 139100905971869) (lf 893035) (lf 3309935)) (node (lf 128104447402149) (lf 6912925767) (lf 9445818464106941382832) (lf 123156577386536))) (node (node (lf 11208417415) (lf 132504104607889) (lf 14430134419) (lf 3252619)) (node (lf 6641530511650192507012) (lf 9150418326558640242840) (lf 1153045214430625952) (lf 3547567)) (node (lf 123705863938193) (lf 106115691405495) (lf 68726792429613) (lf 3375485)) (node (lf 1532079) (lf 1695949) (lf 1859795) (lf 117660629778496))) (node (node (lf 112709673787525) (lf 1387141674136125476) (lf 2040033) (lf 3473689)) (node (lf 118209782145171) (lf 9224227824150620029082) (lf 1062977070777794724) (lf 3359063)) (node (lf 88255274378863047984037892) (lf 141300197744817) (lf 1957999) (lf 123154966773776)) (node (lf 15906218149) (lf 7315628109) (lf 16712016057) (lf 126458199326806)))) (node (node (node (node (lf 1335429) (lf 16107044971) (lf 1335429) (lf 1335429)) (lf 11745419407) (lf 62128917192783) (lf 141304224653533)) (node (lf 936836693155233932) (lf 1396146124410372118) (lf 15101305051) (lf 3244331)) (node (lf 10478164998020038606868) (lf 139101174472891) (lf 128108608659625) (lf 3506533)) (node (lf 127005338443943) (lf 1859779) (lf 1657386792662171696) (lf 1597603))) (node (node (lf 11074117765) (lf 106114751783057) (lf 1008921229322190992) (lf 141304224555201)) (node (lf 29138736029715) (lf 136901614297269) (lf 6510272591) (lf 3473719)) (node (lf 87971266216078) (lf 9298023808194401632412) (lf 1941739) (lf 3441009)) (node (lf 828759099802173604) (lf 98531217821735768159698950) (lf 1007667) (lf 11275321384))) (node (node (lf 1677860871) (lf 3557187603) (lf 1810581) (lf 3350935)) (node (lf 30238247673863) (lf 4228358203) (lf 8634112179769926238370) (lf 3408201)) (node (lf 303139) (lf 12953575599) (lf 139104396091621) (lf 3473789)) (node (lf 3288703013) (lf 1695939) (lf 16712130791) (lf 138551351017536))) (node (node (lf 95118293049477) (lf 1387141674136010772) (lf 136354475983000) (lf 3277083)) (node (lf 118209782145159) (lf 68723839311931) (lf 1612349146651181094) (lf 3539287)) (node (lf 99517145063557) (lf 141300197728417) (lf 69826572574767) (lf 9664708624)) (node (lf 8707709976289488437388) (lf 14027432077) (lf 8389615707) (lf 16644751446)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 8781505959783715618958) (lf 7584096337) (lf 1153060609606910140)) (node (lf 936845490254913676) (lf 105015777091735) (lf 139103053766813) (lf 3506479)) (node (lf 103914386186381) (lf 106115557138605) (lf 136905372803301) (lf 3424615)) (node (lf 127005875364007) (lf 11953940561512599404548) (lf 132507192107217) (lf 15033720928))) (node (node (lf 882795696851353733) (lf 97318390276241) (lf 1728595) (lf 141303419248833)) (node (lf 99516339626131) (lf 136901614297241) (lf 8523538511) (lf 3211583)) (node (lf 104463940632718) (lf 69823350956091) (lf 1941613) (lf 3539313)) (node (lf 1044936280432255142) (lf 127008023044231) (lf 1666398938913718322) (lf 16644472884))) (node (node (lf 204805) (lf 12550840499) (lf 1761367) (lf 3383707)) (node (lf 47832446984199) (lf 94905178124558541550665754) (lf 1603336999258325028) (lf 3162443)) (node (lf 1466531) (lf 1581121) (lf 139104396091565) (lf 3383707)) (node (lf 4094009381) (lf 1925339) (lf 16577781943) (lf 15033172035))) (node (node (lf 918828892453707908) (lf 101716973625493) (lf 1126020867820241050) (lf 3440925)) (node (lf 1269787) (lf 35738221977645) (lf 131407277777063) (lf 3318163)) (node (lf 125906229436549) (lf 9445602264933595545776) (lf 110621361578709332567638062) (lf 126454038577176)) (node (lf 7449485359) (lf 15906480269) (lf 16980599003) (lf 126458870415456)))) (node (node (node (node (lf 1089541) (lf 16107159664) (lf 1089541) (lf 1089541)) (lf 62126769446957) (lf 132506252353743) (lf 8523833455)) (node (lf 10134659219) (lf 9076653869361651925158) (lf 139103322218701) (lf 3391797)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 1117024664621465828) (lf 3309933)) (node (lf 1384489) (lf 15369543813) (lf 132507057660081) (lf 2031779))) (node (node (lf 581639) (lf 132503030833297) (lf 1761491) (lf 1157563658807279808)) (node (lf 12147957909) (lf 136902151184553) (lf 193520556802128) (lf 3440961)) (node (lf 12953329809) (lf 69823216705591) (lf 68727060930637) (lf 3252619)) (node (lf 10994736881380318609442) (lf 581701) (lf 2023603) (lf 126456051843126))) (node (node (lf 1155085) (lf 12550824083) (lf 1108003719927611542) (lf 3326231)) (node (lf 100615582834823) (lf 12819325083) (lf 1062977070778040516) (lf 3293515)) (node (lf 55528894308389) (lf 175926223028272) (lf 139104127393965) (lf 3506559)) (node (lf 12685025453) (lf 6241787981) (lf 16712130745) (lf 1032259))) (node (node (lf 11745239183) (lf 828761849185206420) (lf 68725718605853) (lf 3227941)) (node (lf 12550643867) (lf 68723839311917) (lf 9076870068535266394310) (lf 3473761)) (node (lf 1368103) (lf 9445602263833815416992) (lf 131407143362735) (lf 105563585773596)) (node (lf 4228243471) (lf 909391) (lf 2072701) (lf 16644833376))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15435915366) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11879702671) (lf 13893165199) (lf 141304224768189)) (node (lf 113811198697607) (lf 34638307581975) (lf 12839492374438441861196) (lf 3309863)) (node (lf 981886983818403986) (lf 68723570745373) (lf 9076870067985174806694) (lf 3391845)) (node (lf 88859811084653856798556166) (lf 1614019) (lf 1974385) (lf 138548935098396))) (node (node (lf 2483200005) (lf 106114751783081) (lf 132505178579089) (lf 141304224751809)) (node (lf 7748434236364146507923) (lf 106115288719541) (lf 139103053652125) (lf 3359031)) (node (lf 10403111055) (lf 139100905906333) (lf 909419) (lf 3342703)) (node (lf 101716705222823) (lf 5839052807) (lf 9445818463007429755056) (lf 11275165736))) (node (node (lf 13355901063) (lf 1466419) (lf 14698569875) (lf 3260675)) (node (lf 1237015) (lf 9150449853405433495704) (lf 1859683) (lf 3227973)) (node (lf 123708011454621) (lf 12953575611) (lf 68726792233005) (lf 3391869)) (node (lf 1532067) (lf 1679555) (lf 1859763) (lf 123158187999296))) (node (node (lf 95118293082253) (lf 1387141674136125460) (lf 1843353) (lf 3490073)) (node (lf 12282159239) (lf 1548349) (lf 1892455) (lf 3408215)) (node (lf 99517413531813) (lf 106115557171361) (lf 69826572574823) (lf 131951059927056)) (node (lf 12684992653) (lf 100344827939109294114897932) (lf 1153058410315186360) (lf 14362173526)))) (node (node (node (node (lf 1597573) (lf 2031723) (lf 1597573) (lf 1597573)) (lf 16040452263) (lf 6510223437) (lf 141304224653501)) (node (lf 936845489248256140) (lf 1396149973036613654) (lf 123709890977949) (lf 3309867)) (node (lf 10478164998020038606860) (lf 103916399665309) (lf 136905372803303) (lf 3539301)) (node (lf 100616656707719) (lf 1613893) (lf 1657386792661942320) (lf 14362001443))) (node (node (lf 13221601413) (lf 132504104607919) (lf 1080978823360118928) (lf 141303956250849)) (node (lf 15944596496389) (lf 106115288719529) (lf 8523620439) (lf 3506487)) (node (lf 104464343318678) (lf 9298010295745849426076) (lf 1958123) (lf 3457393)) (node (lf 8560118009301034123428) (lf 127008023109831) (lf 811091) (lf 117659824472116))) (node (node (lf 2751668231) (lf 3959873587) (lf 1613973) (lf 3416479)) (node (lf 47830433718279) (lf 4094124083) (lf 1876069) (lf 3424585)) (node (lf 319523) (lf 12819325111) (lf 132507057823949) (lf 3506557)) (node (lf 4094042157) (lf 1794255) (lf 16712130775) (lf 12885934144))) (node (node (lf 112711552966797) (lf 103915996995749) (lf 761947) (lf 3293467)) (node (lf 7896026202252887867526) (lf 33539064504349) (lf 1612345298024710182) (lf 3178845)) (node (lf 125906229469349) (lf 141300197695665) (lf 69826438291535) (lf 100065759117336)) (node (lf 1433647) (lf 15906480325) (lf 8389615675) (lf 138552827412566)))) (node (node (node (node (lf 1335443) (lf 1032299) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 6510223377) (lf 1153060609606779068)) (node (lf 1204243) (lf 101717107859607) (lf 15101305037) (lf 3178801)) (node (lf 88521223348365) (lf 106115557138589) (lf 132506789388457) (lf 3457383)) (node (lf 127005875298439) (lf 15369609413) (lf 132507192107185) (lf 1925283))) (node (node (lf 1105927) (lf 132503030833321) (lf 6107619411) (lf 1157563659344281824)) (node (lf 10537312403) (lf 106115288703145) (lf 1576329145255411790) (lf 3350935)) (node (lf 10805813393) (lf 35738356211759) (lf 68727060930661) (lf 3359091)) (node (lf 1044936280432255140) (lf 963883583311200390) (lf 2056439) (lf 12080627764))) (node (node (lf 204817) (lf 12148170899) (lf 5839151175) (lf 3178765)) (node (lf 10256777044238822162438) (lf 12819341499) (lf 1603340847750348836) (lf 3195211)) (node (lf 1859747) (lf 35738356260913) (lf 139104127590605) (lf 3408255)) (node (lf 7315234853) (lf 1053962173398220994) (lf 16577650871) (lf 15033983072))) (node (node (lf 9731956871) (lf 103915996881045) (lf 1810525) (lf 3490077)) (node (lf 1270064574820999186) (lf 35738221977629) (lf 128108608413863) (lf 3375457)) (node (lf 6641602578041397330052) (lf 9445602264933595545760) (lf 132507192058063) (lf 16644243480)) (node (lf 4228243495) (lf 8707854109071898083468) (lf 16980598971) (lf 15033262176)))) (node (node (node (node (lf 106501) (lf 16913465468) (lf 106501) (lf 106501)) (lf 62126769446953) (lf 123709085573265) (lf 8523735103)) (node (lf 10403094675) (lf 9076653869361651925142) (lf 139103322218653) (lf 3424565)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 1080992019110461608) (lf 3211631)) (node (lf 26940786663461) (lf 1026932878448541828) (lf 9445818464107210014896) (lf 1032227))) (node (node (lf 2617434119) (lf 106114751733905) (lf 1794259) (lf 1157561459784024256)) (node (lf 10537312389) (lf 136902151184537) (lf 141302345474257) (lf 3473729)) (node (lf 15100813457) (lf 69823216672815) (lf 68727060930605) (lf 3449251)) (node (lf 1433773) (lf 663621) (lf 2056419) (lf 131953610063926))) (node (node (lf 42334217805837) (lf 6863008549520194945170) (lf 1843415) (lf 3375385)) (node (lf 118209782161559) (lf 16845889723) (lf 1062977070778040484) (lf 3342667)) (node (lf 55528894341157) (lf 175926223011888) (lf 8855504637150434525356) (lf 3539327)) (node (lf 15906250925) (lf 5436448781) (lf 17249018089) (lf 1597566))) (node (node (lf 13892722831) (lf 846776247694688404) (lf 68725987057741) (lf 3309861)) (node (lf 14698127515) (lf 68723839311901) (lf 9076870068535266394278) (lf 3490145)) (node (lf 56628540153895) (lf 565315) (lf 1080995317913796814) (lf 117658213859356)) (node (lf 7449600047) (lf 14027448519) (lf 1711436586065690716) (lf 138553498501216))))) (node (node (node (node (node (lf 1106053) (lf 16644882534) (lf 1106053) (lf 1106053)) (lf 16040468655) (lf 1071971074416623758) (lf 139105067180253)) (node (lf 13892968591) (lf 1396149973036711974) (lf 12839366271999406604316) (lf 3162411)) (node (lf 1286173) (lf 106115557187765) (lf 132506789404901) (lf 3424613)) (node (lf 100617059377319) (lf 1630403) (lf 62129856946225) (lf 10470015004))) (node (node (lf 4630814725) (lf 97318524493969) (lf 132506252353681) (lf 141304224686305)) (node (lf 1220629) (lf 101717107974313) (lf 6510305367) (lf 3408183)) (node (lf 12819062927) (lf 7084401006900703232156) (lf 876643) (lf 3375473)) (node (lf 128104984289445) (lf 6912794631) (lf 1007715) (lf 16644374568))) (node (node (lf 13356032135) (lf 3691421747) (lf 1728709) (lf 3293443)) (node (lf 30238247673875) (lf 9150449853405299277976) (lf 6913040483) (lf 3293511)) (node (lf 123708011454609) (lf 106115691372719) (lf 110016824881924623630434348) (lf 3416479)) (node (lf 1053944579064430754) (lf 1794253) (lf 1728691) (lf 12885778496))) (node (node (lf 112710479126669) (lf 1387137825643986964) (lf 2039961) (lf 3522841)) (node (lf 14429642887) (lf 35738222026805) (lf 61029808136231) (lf 3473751)) (node (lf 95119098552453) (lf 141300197728441) (lf 62129856897103) (lf 16644177936)) (node (lf 15906349229) (lf 14027432133) (lf 2056315) (lf 15772336214)))) (node (node (node (node (lf 1204359) (lf 2031851) (lf 1204359) (lf 1204359)) (lf 16040583343) (lf 7583965261) (lf 141304224522429)) (node (lf 7674638256168252850316) (lf 11437260579116744491030) (lf 16980353243) (lf 3326251)) (node (lf 10478164998020038557708) (lf 139100906021045) (lf 132506789404841) (lf 3359079)) (node (lf 127005875314855) (lf 6778626117) (lf 1657386792527724592) (lf 14362632278))) (node (node (lf 11074183301) (lf 132503030849681) (lf 1080987069898670224) (lf 141303956250817)) (node (lf 29139004497941) (lf 136902151184567) (lf 8523620431) (lf 3522871)) (node (lf 104464343318670) (lf 1564735) (lf 1925347) (lf 3482023)) (node (lf 1044931881915957412) (lf 118211393151111) (lf 811059) (lf 123157382692916))) (node (node (lf 204807) (lf 3691405331) (lf 14832672917) (lf 3514795)) (node (lf 47832447000599) (lf 4228341787) (lf 1603340847750594628) (lf 3457353)) (node (lf 1351843) (lf 12819292335) (lf 132507057823917) (lf 3539325)) (node (lf 3288702989) (lf 1925327) (lf 16712130743) (lf 14362001475))) (node (node (lf 774704907479523460) (lf 103915996995733) (lf 8255135771) (lf 3326235)) (node (lf 1253401) (lf 68723570860085) (lf 1612349146650951718) (lf 3277149)) (node (lf 125905424130181) (lf 141300197695649) (lf 69826438291503) (lf 117657945423896)) (node (lf 3288719399) (lf 13758931085) (lf 8523833435) (lf 14362329174)))) (node (node (node (node (lf 1597587) (lf 1925246) (lf 1597587) (lf 1597587)) (lf 35737416622097) (lf 7583965201) (lf 1139548160517701820)) (node (lf 1543675923) (lf 105015642742935) (lf 16980386013) (lf 3211569)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 136904835899561) (lf 3506535)) (node (lf 6715398561535624495238) (lf 13758931077) (lf 141303419363505) (lf 16107462768))) (node (node (lf 188423) (lf 106114751766673) (lf 5839151123) (lf 1157563659344281792)) (node (lf 12147925139) (lf 136902151184565) (lf 1843297) (lf 3375425)) (node (lf 12953329821) (lf 69823350956087) (lf 62129722662989) (lf 3391859)) (node (lf 385069) (lf 1035941177349128326) (lf 2023651) (lf 117659958689846))) (node (node (lf 335889) (lf 12550856883) (lf 1540278906820018198) (lf 3227927)) (node (lf 100615582834835) (lf 12685107355) (lf 130307766132901) (lf 3244363)) (node (lf 1351717) (lf 1441187619047702576) (lf 139104127590573) (lf 3441023)) (node (lf 7315365933) (lf 1679437) (lf 17249018103) (lf 2031683))) (node (node (lf 96216999387271) (lf 846777897163571364) (lf 68725987057755) (lf 3522845)) (node (lf 1270064576834265106) (lf 68723839311925) (lf 127008828350631) (lf 3408225)) (node (lf 8412490009117514285188) (lf 9445602264933595480224) (lf 132507192058031) (lf 10201579544)) (node (lf 3154436111) (lf 1695823) (lf 16846119099) (lf 15772418144)))) (node (node (node (node (lf 172037) (lf 2031742) (lf 172037) (lf 172037)) (lf 62126769446929) (lf 132505178595473) (lf 1720444884832075838)) (node (lf 12013707411) (lf 9076626847213796245654) (lf 16980353229) (lf 3473717)) (node (lf 8117414155484147122316) (lf 103915996946589) (lf 1117024664621465768) (lf 3244399)) (node (lf 97318121824421) (lf 1630279) (lf 8892402629997261095088) (lf 1335422))) (node (node (lf 4764917767) (lf 132504104607913) (lf 1728659) (lf 3195139)) (node (lf 12147990677) (lf 7084382990303170461848) (lf 17248821457) (lf 3506497)) (node (lf 15101075617) (lf 11732417495893935570990) (lf 62129722466349) (lf 3187075)) (node (lf 1532077) (lf 180325276237892) (lf 2056403) (lf 16644489270))) (node (node (lf 9887797121270329483268) (lf 1482805) (lf 2040023) (lf 3408153)) (node (lf 12282159251) (lf 12550824091) (lf 1044961022799544484) (lf 3490125)) (node (lf 55528894275589) (lf 106115691421881) (lf 9298240007368015970476) (lf 83572547584016)) (node (lf 12684992677) (lf 6241755205) (lf 141303956185273) (lf 123159664394326))) (node (node (lf 113811198713999) (lf 846777897163456660) (lf 53332555702301) (lf 3326245)) (node (lf 120409073885339) (lf 33538661785629) (lf 8781695141208057757862) (lf 3514795)) (node (lf 56628540203047) (lf 581699) (lf 1080995317913796782) (lf 123155772080156)) (node (lf 91277957943850287122137102) (lf 16040730831) (lf 1711436586065690684) (lf 15033417824))))) (node (node (node (node (node (lf 1204357) (lf 15436071014) (lf 1204357) (lf 1204357)) (lf 12819226791) (lf 1712209) (lf 139105067180221)) (node (lf 792721505079378060) (lf 1396149973036711958) (lf 12839492372788972978204) (lf 3195179)) (node (lf 10478164980977407000588) (lf 106115557187741) (lf 136904835916005) (lf 3457381)) (node (lf 96218610196615) (lf 1728707) (lf 1657386792662171728) (lf 12215148598))) (node (node (lf 10000375941) (lf 132503030849705) (lf 1080987069898670284) (lf 141304224686273)) (node (lf 15944596496403) (lf 101717107974297) (lf 8523620443) (lf 3424567)) (node (lf 855771900466610318) (lf 9298023808194401697964) (lf 1007723) (lf 3408241)) (node (lf 128105521160357) (lf 56630687883271) (lf 1007699) (lf 138549740404776))) (node (node (lf 891803995751956615) (lf 3959857203) (lf 1810629) (lf 3326211)) (node (lf 47830433718291) (lf 1531963) (lf 15504023779) (lf 3375433)) (node (lf 8265006124671490523280) (lf 12953575607) (lf 110016824868412175078228012) (lf 3441021)) (node (lf 1417261) (lf 1925325) (lf 1126035161941164210) (lf 16644571200))) (node (node (lf 112711552868493) (lf 11363464594523139899412) (lf 16711950489) (lf 3244315)) (node (lf 14429905047) (lf 35738222026781) (lf 1612349146651181126) (lf 3490135)) (node (lf 125905692598437) (lf 141300197728433) (lf 62129856897071) (lf 138548129792016)) (node (lf 15906218125) (lf 15906513101) (lf 8523849851) (lf 131955757547606)))) (node (node (node (node (lf 1335431) (lf 16912449643) (lf 1335431) (lf 1335431)) (lf 16040452239) (lf 62128917192781) (lf 1153060609606910172)) (node (lf 936845490254913678) (lf 101717107957927) (lf 14832853149) (lf 3457327)) (node (lf 103914386186389) (lf 139100906021021) (lf 136904835915945) (lf 3408231)) (node (lf 127004935774343) (lf 6778560517) (lf 141303419363565) (lf 15033172003))) (node (node (lf 13221798021) (lf 106114751766697) (lf 1080987069898653840) (lf 141303956119745)) (node (lf 29138736029701) (lf 136901614297257) (lf 8523571287) (lf 3391803)) (node (lf 104464343285902) (lf 35738356244535) (lf 2056427) (lf 3506545)) (node (lf 1044936279962468516) (lf 127007486173319) (lf 679987) (lf 12080472116))) (node (node (lf 2751668229) (lf 12282405043) (lf 120960373522580) (lf 3547567)) (node (lf 47832446984211) (lf 8254873627) (lf 1603340847750594596) (lf 3490121)) (node (lf 1368227) (lf 864796144299327662) (lf 139104396091597) (lf 3359103)) (node (lf 7315267629) (lf 1794243) (lf 16577781975) (lf 14362894422))) (node (node (lf 918828891648401540) (lf 103916265447589) (lf 16846119067) (lf 3391773)) (node (lf 153933305790484) (lf 68723570860061) (lf 13208364209366475784230) (lf 3211615)) (node (lf 125906229502117) (lf 7121298999747529801888) (lf 110620845065368920025317422) (lf 123155503644696)) (node (lf 4228259887) (lf 15906611405) (lf 8523833403) (lf 125359358771296)))) (node (node (node (node (lf 873787397950718084) (lf 16644964464) (lf 873787397950718084) (lf 873787397950718084)) (lf 62126769446959) (lf 62128917192721) (lf 1153060608667254972)) (node (lf 1812127763) (lf 7010591510958326464662) (lf 15101304989) (lf 3375413)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 136905372803241) (lf 3539303)) (node (lf 8486285992611741450374) (lf 125907840311429) (lf 132507057856721) (lf 2031651))) (node (node (lf 319495) (lf 132504104607917) (lf 12470404365078690807826) (lf 1157563659344150720)) (node (lf 99516071190661) (lf 136901614280873) (lf 6510321745) (lf 3408193)) (node (lf 15100813469) (lf 69823350956079) (lf 62129722662957) (lf 3424627)) (node (lf 876591) (lf 5436399685) (lf 2023635) (lf 123157516910646))) (node (node (lf 335897) (lf 12282388627) (lf 14430036119) (lf 3277079)) (node (lf 12282175639) (lf 16845873339) (lf 130307497435301) (lf 3260747)) (node (lf 29139809902597) (lf 175926223028284) (lf 130307497500845) (lf 3473791)) (node (lf 11879686309) (lf 5436448837) (lf 16712130793) (lf 2031811))) (node (node (lf 113809185431687) (lf 846777897163571348) (lf 53332555816989) (lf 3178789)) (node (lf 10537361555) (lf 35738221912093) (lf 131407143297191) (lf 3440993)) (node (lf 8412526040113556504708) (lf 9445602264933327044768) (lf 132507191861423) (lf 100066027552796)) (node (lf 7449468967) (lf 647239) (lf 1135045110511911098) (lf 131956428636256)))) (node (node (node (node (lf 303109) (lf 16912466044) (lf 303109) (lf 303109)) (lf 91880723694654925561987088) (lf 132506252353741) (lf 141304224751857)) (node (lf 10403111059) (lf 9076653869361651826838) (lf 14832738461) (lf 3506485)) (node (lf 8117414157133615890572) (lf 139100905971885) (lf 1117024664621449384) (lf 3285391)) (node (lf 101716168335525) (lf 6912860231) (lf 9445818464107209818288) (lf 117659019165736))) (node (node (lf 13355835527) (lf 132503030800529) (lf 14698602707) (lf 3227907)) (node (lf 12147925125) (lf 9150449853405433594008) (lf 17248821409) (lf 3522881)) (node (lf 106113677893777) (lf 11732696719070832541742) (lf 68726792429645) (lf 3219847)) (node (lf 1433763) (lf 12175328519692063703106) (lf 2056371) (lf 12214845494))) (node (node (lf 86321394720901) (lf 33538661720085) (lf 1761433) (lf 3424537)) (node (lf 14429642899) (lf 16845856923) (lf 1062975421309026468) (lf 3277139)) (node (lf 88253503491431971867082756) (lf 141300197744829) (lf 9298226494919463764140) (lf 117657408552976)) (node (lf 11611185293) (lf 7315497029) (lf 17249018041) (lf 125358687682646))) (node (node (lf 11745222791) (lf 1499191) (lf 68725987057693) (lf 3211559)) (node (lf 12550627475) (lf 68723570810925) (lf 9076843046387410583718) (lf 3539297)) (node (lf 56628540137479) (lf 680003) (lf 1080995317913600174) (lf 125354795368476)) (node (lf 11879702695) (lf 14027448463) (lf 1711436586065559612) (lf 16644866148))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xbcc30a84a10f01 0x16e414f482185c6 0x1cec37b4297852e 0x93c14d429f8cbe) (w 0x7740ef81149047 0x4bc0218404904b 0x1c0a413c201040a 0x20a639387038e8a)) (q (w 0x1b82037c3ed00dd 0x1d44351482b8ea2 0x3bc143865b105b 0x1d143a1482f848a) (w 0x17ec419c6f51063 0x16e42e184fa906b 0x20e62b1861c906f 0x1d3a41dc245050d))) (q (q (w 0x20fe3a0883d8ea2 0x17ec420c8310e4d 0x2b413148438b0e 0x211e2d782f3108b) (w 0x40e12b82550205 0x212631186210f85 0x21243fd862f0f91 0x212e2d9860e9093)) (q (w 0xd0e1a183490389 0x19ba426c4c509cd 0x4f43e3466f8e8a 0x1cec338484f8ff2) (w 0x1d1435b46718d36 0x207c31187ca90a3 0x215639f86d290a7 0x16c242bc7510de5)))) (q (q (q (w 0x1a6a399c6510e66 0x214c40e469b8e76 0x1c4c39686e490b3 0x2176416869690b7) (w 0x1af437dc6fd0df5 0x2186428869890bf 0xb3e23682cf01e9 0x1ad2236c5d30535)) (q (w 0x1d443a048638ea2 0x219e41686b490cb 0x9da434c1630389 0x8bc0e2486b8b72) (w 0x7e40fa828490db 0x7e611e837883eb 0x1c922e5c5cb0fd9 0x152430b486f8ea2))) (q (q (w 0x21ce2df861090e3 0x19ca43ac86706b1 0x1d14393464d8c9a 0x1a2c37886d88ce7) (w 0x9da43bc1b9077e 0x5a43cc0b504a6 0xc54309487b816a 0x6e4324868c90fb)) (q (w 0xd1c0c582968d1b 0x2206190861290ff 0x1952441c5f30389 0x192432c46558e72) (w 0x22163a286988cb3 0x1f5e3cc87d7002d 0x128e251854f0c2d 0x5a443c6fd0d3d))))) (q (q (q (q (w 0x218c3a7488981ee 0x222e15b85e290c7 0x22360a6814f035d 0x11c23a8c7510e19) (w 0x1a2c0dc488f8be2 0x1d3e437874e8d17 0x6ca437c18f0361 0x168a448c22f02c6)) (q (w 0x20e2449c5510466 0x11fc086489590c6 0x22662e9829c912f 0x1e1e0a781510f0e) (w 0xa22433c86706ad 0x1d1a44dc6510d46 0x17fc131869b8d36 0x2276056847f0602))) (q (q (w 0x17fa44fc73b0e8d 0x2fc43d48a18d36 0x228e23f85fe90f7 0xbcc3f586230f81) (w 0x218413148a58602 0x22a6047875e914f 0xa12455c4db0fbd 0x219c14248ad866a)) (q (w 0x21443a148af866a 0x171a458c35710a3 0x22d621d88b38bea 0xc0423f88a104c1) (w 0xefc42a871a916f 0x1cec36548558ade 0x22ee25587749173 0x1d54353c73b0d4d)))) (q (q (q (w 0x15602a875c917b 0x1a243aec7390c7d 0x7842ae48bf8006 0x6ca460c4d909ba) (w 0x230e2ae81db03c2 0x1374305844b04f9 0x712462c16b09b6 0x183422748c7863e)) (q (w 0x232613c827d0b8a 0x1db2463c30d118d 0x1b52465c45d0956 0x1d761df80030eba) (w 0x233625c88330bfd 0x2302434c86904f1 0x91413048cf8732 0x234e39c86d491a3))) (q (q (w 0x1dd246ac24f04f1 0x124423848cb9196 0x9440e2449181f6 0x236619a835891af) (w 0x71246dc2450509 0xd3a46ec30f0646 0x4a6097812905b2 0x28a16cc6490c8d)) (q (w 0x7740e2434f84a6 0x208c13c82770696 0x20ac3a04647849e 0x1b9e37e86e68c93) (w 0x27c07548df8d56 0x3ae12a81c4813f 0x17fa470c33511b5 0x20cc25c48e38bce)))))) (q (q (q (q (q (w 0x239e42f835691cb 0xd5a474c8b10bfd 0x23b613188eb90c2 0x22aa477c4110971) (w 0x23a455c5310a66 0x21442fe48f18266 0x23ce17a835b10a3 0x23d612282f5115d)) (q (w 0xadc15c87ab0f82 0x5e40a787b5032a 0x23e602b879e91ef 0x23e247bc8f7031a) (w 0x1143f688f70312 0x23ee46f828891ef 0x12ac47ec0570f51 0x240625587b291ff))) (q (q (w 0x17f2481c4ab1031 0x84c1ad49058a76 0x242625588f6920f 0x23f2367c6fd0d9d) (w 0x16142fe49099212 0x1da447887849217 0x3bc02980ad121b 0xfec35186510cb6)) (q (w 0x9141d982890806 0x12ac3df87b3019a 0x24240c682b70346 0x1140bc838511ee) (w 0x1996327866491ef 0x23de465845d11ed 0xde41bb83170685 0x23dc2f14909826a)))) (q (q (q (w 0xa47bc4f30b92 0x28a31fc6410c7e 0x3e4095464188de 0x244621f88b2921f) (w 0x3ba489c5310b39 0xf7c2fd49158186 0x644075829a922f 0x93c13a4919829e)) (q (w 0x1ab632786ac9237 0x71248ec253002d 0x3e408d491f8312 0x193e32786a09243) (w 0x2352350c8bf0371 0x1a240dc48bf8552 0x248e2d682848d13 0xefa492c5a50999))) (q (q (w 0xc140e246d58daa 0xc7418581c4924f 0x9dc0b4891c9253 0xb5c434491d84fa) (w 0x1da2434c52f0b7e 0x1cb4395492b8826 0x2062496c6f90e57 0x11c2497c81f0c3e)) (q (w 0x1d1432e493181f6 0x1c0c36449338d32 0x24de0168276926b 0x178a49cc1dd04ed) (w 0x22b249dc6230572 0x1b3249ec33510ea 0x28412d46cd8e5a 0x24fe154891a8143))))) (q (q (q (q (w 0x136a4a0c2a91045 0x23ec22a49438aaa 0x2516066824511f7 0x4624a3c13906dd) (w 0x3ec1e9409f813e 0x197e39d865e9293 0xd644a5c0ef0d72 0x253e25587c0929b)) (q (w 0xeca4a8c7cb08ba 0x255622e8953870a 0x1f2a4abc8ff1195 0x12ac3d449598956) (w 0x16841fd83b292b7 0x14c486495d870a 0x1a8c3288697108e 0x3344a282450512))) (q (q (w 0x12ac3e587bf0f66 0xe141d9840307f6 0xadc0d18451073a 0x1140bc8957031a) (w 0x13cc2e485e31196 0x1d7c478877a921b 0x22bc10e82f311e3 0xfec12287ed127a)) (q (w 0x254c3da87ab0806 0x1140bc845d0f82 0x68c15b818d121a 0x255e27985c90bc6) (w 0x255c22e895d0fcd 0x178c27b80450346 0x68e48684f30b92 0x68c4abc45d11f1)))) (q (q (q (w 0x23e20d1c8cb121a 0x257622e890d91fe 0x13cc2e481a31276 0x87447841a39196) (w 0x22bc49e88a50426 0x1f9c20183fb048a 0x1f041d987ab0f6a 0x12ac0228179070a)) (q (w 0x229630f862308ba 0x12ac452818d12ad 0x23c625587e4914b 0x232a49dc45d0f69) (w 0x1fb2452c1a3114a 0x27c094495788ba 0x1da40c4813311ba 0x15c02984030f52))) (q (q (w 0x2943c284a10766 0x196c34b80ef108e 0x251414486a30ca2 0x91422e87ed019a) (w 0x53c1ce83850f7e 0x1ecc311804502f2 0x17e44528853102a 0x23f204fc8cb0346)) (q (w 0x232c452809f031a 0xadc463891c813f 0x23f4094c14f0312 0x53c022887b102a) (w 0x12ac47c41a3870a 0x229602289550756 0x2294094845d11e1 0xe1404f887b0346))))))) (q (q (q (q (q (q (w 0x27e4658045029e 0x24740b181d90365 0x10f400b412990f6 0x21ec13c85c702d2) (w 0xecc1e6812911ae 0xadc48e886908ba 0x13d427985c90312 0xe140a7804510f6)) (q (w 0x68e4ad879e8253 0x16bc14443b388ba 0xe6426e486988aa 0x4a448688ca90f7) (w 0x22962d784548253 0x1b8635186e110d1 0x1ed4434c4ab0f7d 0x4a622e812891af))) (q (q (w 0x23c60f282d70651 0x24362f3833511d1 0x254a48ec4ab0fd5 0x30c097495f808a) (w 0x25861428289065a 0x9842fe81551155 0x84c02988a89157 0x462454c5330b1a)) (q (w 0x112c00b896381ee 0x1f7c46088cf088e 0x1d0445582e31152 0x1a8c32886970e4a) (w 0x100c1fd841112c2 0x4d43f3895f0782 0x1f943e0877b0c5a 0x91425588f5113a)))) (q (q (q (w 0x13cc022814f070a 0x117448e85e709ea 0x1a8e0bc88cb013e 0x117435184ab0f69) (w 0x22a6031808c8d47 0x22ae13185a90bfd 0x192e32586990e86 0x1efa34cc45d12bd)) (q (w 0x84c48949618d46 0x1ad43a0835b0bfa 0x3342d386e10ca2 0xeac3f68639128a) (w 0x12d41ce869907f6 0x27c27b84f302f2 0xbd446589610d46 0x198c44382629227))) (q (q (w 0x17c26d839a910f 0x113c0478089033a 0x177c23981331186 0x14c25c87a70ece) (w 0x100c1fd841100ae 0x2943c186990782 0x1a5c37980ef108e 0x10c437086510cb6)) (q (w 0x11743f58945019a 0x244c408892f0b06 0x13cc0bc839d070a 0x1a8c04f88cb09ea) (w 0x11ec3ae419d92c2 0x3bc25c80af009a 0x46402f888889eb 0x1d762258447023e))))) (q (q (q (q (w 0x676351819d0f95 0x104437088570971 0x1a641d587ed019a 0x1d9e4658179073a) (w 0x194432d86f309e9 0x33420884350dc2 0xfd41d587ed128a 0xe743b384750d32)) (q (w 0x1e6c40988cb02f2 0x18b442988190fb2 0x1a8c4b0819d06a2 0x13d648187e6833b) (w 0x6740c6895d1195 0x194611c808c833b 0x171a34cc45d1239 0x28a351c43d04ae))) (q (q (w 0x95c370c0b301ee 0x24043d54767887a 0x4a61d58129033a 0x207a0cec91d103d) (w 0x23dc0ce47838956 0x255404f83ab0252 0x1a7c455409f808a 0x119404f41298e96)) (q (w 0x1e9e30f85a0813f 0x2062408c0fb0231 0x23ac13048578c5a 0x22ae29985fa9113) (w 0xb7e16f82dd0b8d 0x232e29d82ff0bf9 0x1de2475c2d5064d 0x237c22a47798602)))) (q (q (q (w 0xc44493428d851a 0x23de23087f691bf 0x98a489c4610ff5 0x11843fe485d90ba) (w 0x249e15485e2923b 0x4bc09584031291 0xfac26d4945870a 0x252e4a5835a9293)) (q (w 0x166a4aec5ad099d 0x139a4b0c5a107ce 0x237a4b2c4550b56 0x259e1bb83730452) (w 0x18442df81d704e9 0x1e4047496983b6 0x25b639d875492d7 0x172428384c709fd))) (q (q (w 0x227e44f870492df 0x24de1278937127d 0x7124b8c0e10fad 0x1c32183c307062e) (w 0x14cc27485fd10ca 0x11414e470d898a 0x10042bf48658086 0x15ac2b6887692e7)) (q (w 0x25de26384fa92eb 0x1c324bcc73b0e51 0x1622386c5e70ac6 0xd14183497b9052) (w 0x139a4bec37706f2 0x1cec382497f8b4a 0x25b64b687108e0b 0xdcc1bc82370685)))))) (q (q (q (q (q (w 0x1c4e39687129303 0x134a4c1c5330bf9 0x1cb438349858776 0x1b2e4bc86ca8e0f) (w 0x237c1a181ff06ed 0x8d41a149798622 0x8424c3c37306f2 0x25e41a1822900f2)) (q (w 0x25e64c3831111be 0xd041a282370389 0xa624c4c37306f2 0xd040e2498b8322) (w 0xb8607c82e0931b 0x13424c7c4950c2d 0x3e408c49918716 0x17ec420858c9327))) (q (q (w 0x265e1b3896a932b 0x9e24ccc5c304e9 0xb64001499b8b86 0x26562f3899485b3) (w 0xa724cec22b11bd 0xd1446f499f8326 0x13b24d0c37906ee 0x1e409749a38742)) (q (w 0x269e039808e934b 0xa624d4c17104f1 0x81c14e49ab8416 0x18424d6c24f1046) (w 0x131427449af8b66 0x24e649c82789363 0x16224d9c5630b11 0x1afa339c7430ce6)))) (q (q (q (w 0xcb414c46bf8d82 0xa5c104812e8e87 0x7fc14b49b5869a 0x26de212809083ff) (w 0x26e61d084c509d5 0xdda323c9ad0c8d 0xa624ddc13d0686 0x1cec38840418082)) (q (w 0xc6418481c48e23 0x6ec0e0832a937b 0x270626384f8937f 0x7fe1a281ff06ed) (w 0x1b0a4e1c5e70c39 0xd62469c3bf11a6 0x26744c449c58d7e 0x8dc1bc49899342))) (q (q (w 0x16ec26f499d8622 0x1be015806e9343 0x17da12dc15104b5 0x14ac2c0452f8a5e) (w 0x15ee295857a8b03 0xed22bec52b0af9 0xe2426443b5870a 0xe6e1c1839a8993)) (q (w 0x65a0cac14f0329 0x14ac2bf4197829e 0x156e294855a8aff 0x157a2aec5290ab9) (w 0x5340ba455f8a52 0x5ce0a6817282eb 0x25020bbc14d02ed 0xb7405045f78b9a))))) (q (q (q (q (w 0xb762e689268143 0x25ca478c60711e1 0x14842a3452b8a56 0x151629085448a8f) (w 0x60a0c0c14b0301 0xdfc21b414b8296 0xdee1bd83908307 0x57a1bec37d0751)) (q (w 0x148c2b8415f8292 0xea6291856e8723 0x21fa0a4c14902c1 0xacc448416181c6) (w 0x15be1548936886f 0x24622b8c31f12d1 0x14a4461487f8ba2 0x224609b89448a53))) (q (q (w 0x25d2461c139130d 0x4e44bc49198a46 0x80e1018826924f 0xa3aec3830eb9) (w 0x18f400146458c8a 0xe32180028c7b 0x6e2321c6850371 0x1a3c0fe41b98d0e)) (q (w 0x7f634881fc8d0b 0xefa168c6af05a1 0x1b4c1df46878da2 0x1a4636b83be8d1f) (w 0xefa357c6d9077d 0x1b741f143bf8db6 0x60e36f818287c7 0x16c2368c7350b61)))) (q (q (q (w 0x1d1416845b18e6e 0x1b463a286d085a3 0x16c2342c72d0d09 0x1bf433145b18e76) (w 0xf8e37e83e28cc7 0x190a33ac6c10ce9 0x1cf434346438e7a 0x18f639f863c8d0f)) (q (w 0x1a3a0dcc73f0371 0x1ce433c468f8e7e 0x1a0639c86808cf3 0xa360c7390d85) (w 0x1c7c34840038e3e 0x19ae378866a8d23 0x1912361c6f10d89 0x1bc435746458de2))) (q (q (w 0x19f6359867c8d5f 0x5a336c6b30cd9 0xe1c00b43c98792 0xe0e1c18016870f) (w 0x5a1c2c385002d 0xf0c00b43898712 0xf3e1e780168787 0x5a359c7db002d)) (q (w 0x1f4c00b46c58f9e 0x5600a83d2802f 0xf4a369c78907a5 0x441e9400b8016) (w 0xf4e3c986d28023 0x282264c1530991 0x54c1c440a182a2 0x58615581608713)))))))) (q (q (q (q (q (q (q (w 0x1b12359c79d0d65 0x1e4400b46c58f1a 0x1b4e43f8296802f 0x134a36bc1330eb9) (w 0x91c35044d382b2 0x543eb46a18492 0x1b66406800b0022 0x193c382895d04c1)) (q (w 0x14cc2fe874d0e8e 0x174427f46db82b2 0xc9236fc18d0dbb 0x183c2d185f30466) (w 0x1bc628985490c2e 0x1bf62ad81e50c25 0x21da38fc25304f1 0x134429081cf07be))) (q (q (w 0x5a413c472d899e 0x1bf637e860e8e6b 0x169434e8707099d 0x14cc0ac86db04c2) (w 0x8a411a898c8e6f 0xdda39cc37906e6 0x16a439b473b868a 0xb413a46db8db6)) (q (w 0x133c2d285fa8e6f 0x156a39ec7031062 0x184c13a83ef03c2 0x1cfe2d985b90c22) (w 0x185c30981db1105 0xb40f081748e8b 0x184c2df827504ee 0x8a40e241758c2e)))) (q (q (q (w 0x31431f475d846a 0x102420783be8f13 0x3ce04b80f28813 0x161a3c9c5bf0c29) (w 0x1ac419f47cf8a6a 0x1f4e30d858a867f 0x12462f8843f0921 0x94c22080df0145)) (q (w 0x1f4a051c0b101ee 0xc32b40b18e62 0x1c642a3444181a6 0x93414345478d5e) (w 0xa6a3e9c0c50caf 0xa8c07387db868e 0x209e3de85d3049e 0x246a43fc3470f7d))) (q (q (w 0xfbc2ad48838546 0x25062d78286926f 0x1c24a2c5f30c25 0x29c322495d87da) (w 0x13142b184e692d3 0x25d62d4828492e7 0x21a4bcc5310b0d 0x2636039898780c6)) (q (w 0x1e224e3c2a30535 0x30c22c47898192 0x149c2fe880e9393 0x179c4c1480f8a42) (w 0xfb4015839a9397 0x273605e811f089e 0xbbc4e7c5eb0bfd 0x37c07287d693a3))))) (q (q (q (q (w 0x25c6074897081bf 0x274e0f781f10c39 0x9f413d824f0585 0x7b44ba89d293ab) (w 0xa8c13b497583de 0x19641df49d7849e 0x149629284ce8cb3 0x27660f781ed0515)) (q (w 0x13aa4edc1cb0c01 0x7b44d8403d807a 0xfe427349dd83e2 0xc544eb49df87ee) (w 0xee01d803c93c3 0x133201ec5ad050d 0xc5448d49e3898a 0x29c24349e58546))) (q (q (w 0x1b54348863f0dda 0x9ec2df861293cf 0x27ae1f084cc93d3 0x113a01dc4c50075) (w 0x148429249ed8872 0x27be19883568a4b 0x271a4f8c9250bf9 0xbc1c149c7849e)) (q (w 0x276e0e789da93e7 0x27ca4d3c139134d 0x17bc30e49f3829a 0x1ec20e808c93eb) (w 0x15cc1d5840493ef 0xea24fcc07b083a 0xba44f749fb8e46 0x15d40c884fa93df)))) (q (q (q (w 0x2c00886c493fb 0xdc23f2c7e5002a 0x1afc4f749ff868a 0x280e17d87809403) (w 0xd5a502c6bf06ad 0x41a503c65f0d72 0x17cc30a410787b6 0x282624e86d887b7)) (q (w 0x1b62505c38d077d 0x17c436c4a0d87aa 0x17ec44f84cc941f 0xdd21ebc53f07ae) (w 0x71244fc2410272 0x17cc27f84f90416 0x185c30985510b76 0x22c645888e29423))) (q (q (w 0x27ca509c5750a01 0x2c1cd4a158022 0x28663568716942f 0x23a623f82fb11d1) (w 0x1aba428c85106ad 0x1b5250dc4ad094e 0x237a50ec4ad094e 0x230c4938967041a)) (q (w 0x8ac0e249278272 0x53413a4237846e 0xc4c13e496782a2 0x1ad44168286943f) (w 0x288e1ab85a91443 0x13fc27c820b0329 0x132629684c8944b 0x1872296c73704ed)))))) (q (q (q (q (q (w 0x22541ac4737907a 0x19408f48958bce 0x28a603c808c944f 0x9da4c5c34d1315) (w 0x21a515c0bd1252 0xff42bf4a2d80e6 0x27764ee8358945f 0x28c61c6853f0999)) (q (w 0xdf2519c3eb0735 0xa121bec3bd009a 0xa2251ac33302fa 0x19143c48a3782fe) (w 0xe4251cc68b0d12 0xbd42fe4a3b8e36 0x28fe26b844e947b 0x210a520c0c3052d))) (q (q (w 0x183a421c5630bce 0x1cac2c34a438a92 0x267e2e8899e948b 0x139a523c079024d) (w 0x12e2524c565073e 0x1be2525c58b125a 0x23943004a4d948a 0x293e2aa861491cb)) (q (w 0x136a528c43b089d 0x178a529c54d02de 0x142c2f14a558b92 0x27c27d4a578b92) (w 0x131c26d4a5989f2 0x297628885e294b7 0x297e28384c709b1 0x25ba4d5c20d1355)))) (q (q (q (w 0x1042fb4a618326 0x2972020c24f0b9a 0x131c52c4a638c3e 0x178a532c5c90a0e) (w 0x2912533c5c90a0e 0x212c5314a458a62 0x1d741bc4a698a92 0x216c2754a6b827e)) (q (w 0x1d3e3a7858694db 0x2596415875112c9 0x133a4b6c96d0c39 0x20cc3004a6f898a) (w 0x29c623d853911de 0x276e17c89db06b5 0x7e2539c0cd08a9 0x131c2e341f98566))) (q (q (w 0x9dc12989f294eb 0x2b40774a7784fa 0x29de53b844e94f3 0x1d041aa890b0c39) (w 0x1b4439986b70ea6 0xe041bf824505ea 0x21f21bfc3350bce 0x83c09743818c46)) (q (w 0x176329805c9217 0x185a329c1e102e5 0xc6c3094a7b8636 0x29fe250861494fb) (w 0x1f64255845d0f99 0x2a063ea84610fa2 0x19c613186710211 0x1342541c2b504ed))))) (q (q (q (q (w 0xd5a542c69d0e0e 0x39422c4a879442 0x2a2e2a484da9513 0x20a626688290b0d) (w 0x1162546c24504c5 0xbec1ab4a8f875a 0x2a4e24b84c09523 0x241254ac1e70ab9)) (q (w 0xcd4143490585f2 0x33454cc245152f 0x87420a858a9537 0x2a7e0f2855c953b) (w 0x2a862dc85d904ed 0x2a8e21180650121 0x166a552c2b50bc5 0x194c26c4aa78aee))) (q (q (w 0x6340d7465389ba 0x2aae31288709553 0x178a556c5d30541 0x63414e4aaf8c3e) (w 0x2ace12182629563 0x235255ac50b155d 0x137255bc2a502d6 0xbd41ab4ab98896)) (q (w 0x2af6102857e9577 0x2afe0b5825104e9 0x166a436c22310d9 0x185c46e8575044e) (w 0x2b0e11381b09583 0x174414c4ac58312 0x13f42e78952958f 0x11ac1df4ac989f6)))) (q (q (q (w 0xcec43b4acb87c2 0xbc0b94acd8672 0x2b4626c81dd159f 0x139c27581f70301) (w 0x2b5626386de95a7 0x2b5e18d86270c2d 0xf6e0e288dd07b5 0x2b6621e80b5069d)) (q (w 0x98a56dc02d0351 0xc0445146a18d42 0x8c40d648a38bce 0x155c26f4add82ca) (w 0x2b562848ad495bf 0x1e6a570c533099d 0x281c077479b8956 0x11743cd878a940f))) (q (q (w 0x1cd23c5c4610f1e 0x1e2c3cb4735817e 0x1e3e2e8898a8f17 0x6143cbc34d052d) (w 0x25de0c889768f37 0x12644c5c55b0c21 0x2b8e0b789428933 0xcd4572c8bd0c39)) (q (w 0x2ba6208858a95cf 0x284a575c47f0971 0xfec5644a138312 0xc1455f4ac989fa) (w 0x10044a94abf8566 0x2bbe36f8aed89f6 0x156a578c2550531 0x113a579c3f103ce))))))) (q (q (q (q (q (q (w 0x8944b54af58b7a 0x25de2e8897695ef 0x160257cc25505c1 0x2bee2cd85a307fa) (w 0x2bf62a7841f0b45 0x10254ac3f11529 0x172452c40418552 0x2bfe2e48a7494b3)) (q (w 0x2b12534c61f14d1 0x14845654b018a1a 0x284e2868a129597 0x151a4c4c2a31311) (w 0xf641eb45478a42 0x2b062868ac087af 0x10b621783c10859 0x10be27e85b50a01))) (q (q (w 0x25a227ec16313c9 0x28fa280c78b0156 0x184c30b89e90b7a 0x25a605e83210942) (w 0x28ca4f2c0151429 0x185c2de844f005e 0x2f4190888113d2 0x15c02a48818942)) (q (w 0x2856579811e80ab 0x14dc1c84a3f8c2e 0x1e2c38e85230d12 0x2c0e0ae82648e3b) (w 0x2c162e682af0bc5 0x1f0a583c517155d 0x31c22a4b0992b2 0x2c12585c3a1086a)))) (q (q (q (w 0x2a141324b0d8a2e 0x2c3e28a81aa950b 0xa1616482cb0509 0x7c40f7892309d1) (w 0x104429988e49247 0x2c4e1d084e69623 0xc7c30b4b15898a 0x1cf437a4b178aa2)) (q (w 0x12ca58cc53311de 0x115258dc68f0dde 0x28641444b1d8742 0x9341444b1f9372) (w 0x12ac3f4424d819e 0x2c8e255877a9643 0x1fe2590cb211039 0x126c30a4b2588ca))) (q (q (w 0x7b40fb858a964f 0x162c0e785469653 0x28841aa4b2b8b0e 0x21da510c335048a) (w 0x134426783df0a6e 0x12c443b4b2d8f16 0x2a597c78b095e 0x113a598c4210836)) (q (w 0x1e2c48c45c18b82 0x1cb63c5872c9233 0x18f2001c78b0005 0x1e2c16c463d8f16) (w 0x18fe3c5863e85b3 0x1a2a322c78b0c89 0x1e2c346468b8f16 0x1a263c586888d1b))))) (q (q (q (q (w 0x6e2321c78b0c85 0x1e2c22041b98f16 0x21de3c588768883 0x1e224f3c78b13cd) (w 0x1e2c51c47898f16 0x2b363c58acc9473 0x1e7a350c78b0d41 0x117c3f4478b88ba)) (q (w 0x11943b64b338ee6 0x2cde5998b3588ba 0x2ce643b838d0999 0x52a586c61f1619) (w 0x1bb259dc6450d06 0x191434546918d22 0x2cf641b829c8ddb 0x131c0c6850909f5))) (q (q (w 0x2d06502875a967f 0x2d0e0a486450cf5 0x2d1634486810301 0x5a5a3c5c9100d) (w 0x1fd400a800b0022 0x2d2616c83be8feb 0x15b419d8ae511b5 0x5641324ae582fa)) (q (w 0x2d362df860e9697 0x2d3e0f381e5023d 0x121248fc14f123d 0x2d0a242c6870dd6) (w 0x1bae13082630046 0x2d0e0dd81c10649 0x1b525a8c2a51235 0x3aa5a9c4a9094a)))) (q (q (q (w 0x173414b829b030a 0xa9c4d440eb855e 0x174455840b7816e 0x2d5605f844e9563) (w 0xa1a5abc4ab0fe9 0x2cfa5acc245019a 0x11427c4b5b8ba2 0xec45444b5d89f6)) (q (w 0x2d7e0bd88da9513 0x1f925b0c5e71071 0x14ec43b4b6388ba 0x2d9e2d68b1296cb) (w 0xf441e683c716ad 0xf341e88b6296af 0xe841de43c7878e 0xa242d78a72879b))) (q (q (w 0x136c56784d887a3 0x1b4621a86d0959f 0x20e25b1c39909bd 0xccc43b4b69866e) (w 0x8e011815e96d7 0x7460e881d5099d 0x2db617282f10d19 0xa825b7c86106a9)) (q (w 0x1a225b8c32d0186 0x2d5a33cc15f0cf2 0xf1e1e3881508c2 0x205657489c50e61) (w 0x20324e2c5b904e9 0xcb452043c7878e 0x11602283b4901b 0x2d62520c56710ed)))))) (q (q (q (q (q (w 0x86443b486790ce 0xa1c04a86ea95d3 0x5fc1228b5f04c6 0xbd447089051306) (w 0x1d6c32786ad0bce 0xcd45b087531062 0x2b4c3228682812b 0x16241a9883891c3)) (q (w 0x20c439287571306 0x14cc38787510e26 0xef21a9c5e70ac6 0x21da482c4cd126a) (w 0x196a49ac5370a6a 0x1bec4774b5792ca 0x225435f80b096bf 0xed2058c41106b6))) (q (q (w 0x1443c44b73807e 0x2dde0548a3896eb 0x98a5bcc34706ed 0x2a45a44b7b85c6) (w 0x2dfe123826096fb 0x10f412b80dd0dc1 0xe344f584b88dc3 0x18f434a49eb8816)) (q (w 0x2e061108051009a 0xb625c1c33113e9 0x17f25c2c0c70196 0x21dc5c3c5eb05da) (w 0x24161c689049713 0x2e2e2c581cf0b0d 0x33401c803707a1 0x52c0dc867e806f)))) (q (q (q (w 0xcdc198868a8073 0x25fe4bf883887a3 0xcc45974b8d8ac6 0x18a424d8a7a971f) (w 0xa5c0bc84ec9723 0x2e56015811e9727 0x18fa5cbc5a509d1 0x7ec27440d181a2)) (q (w 0x5dc0d64b9983e6 0x2e762f585fc9737 0x9a25cfc5871011 0xde25d0c2f102b6) (w 0x13fa5d1c3150c52 0x1cc0234ba58326 0x2dfe1768b7e974f 0x13625d4c5bb09b1))) (q (q (w 0x33c32b4bab8a0a 0x2eae2638baa8caf 0xd0a0e2c3c70389 0xf1c4674343878e) (w 0x1b4e1e386d2919f 0x2422323c3c70c8d 0xf1c46e4909878e 0x24a61e3892891bb)) (q (w 0x237a460c3c71181 0xf1c18348df878e 0x22461e38890860f 0x26024bec3c712f9) (w 0xf1c4c44981878e 0x230e1e388c29313 0x26f24ddc3c71375 0xf1c46349bd878e))))) (q (q (q (q (w 0x2e1e3800a918f 0x1d1239cc3c70e71 0xf1c3ae4745878e 0x461e380108ebb) (w 0x284200ac3c70029 0xf1c50b4a11878e 0x28ae1e38a2a942f 0x8da493c3c7124d)) (q (w 0xf1c5354237878e 0x21b61e3886c94d7 0xf6a560c3c71581 0xf1c59843db878e) (w 0x27961e389e49663 0x247a075c3c701d5 0xa0439943c7878e 0x26263188988923f))) (q (q (w 0x16325d6c0e3052d 0xccc3454baf8436 0x2ece5668b1a9763 0x18541f88b4f0ab5) (w 0x4f43be4bb5823e 0x153426d4bb7826a 0xdba5dcc51302ce 0x2ef61a18bbb90da)) (q (w 0x12621efc3df0b0d 0x21b43a28abf0be6 0x2e8c0fc82230ae2 0xd0443641f9862a) (w 0x1cea24cc37906e6 0x126418489bd10da 0x15c602f80308933 0x98239dc2f50c01)))) (q (q (q (w 0xbc43454abf8b52 0x2afc2ff4ba385ca 0xe8e1d18454977f 0x2f060a8814d04f1) (w 0x48c46e8225010d 0x48e02f8117023e 0x7125e1c079010d 0x7125e2c2270466)) (q (w 0x4640318bc781f2 0x5225e4c8dd023e 0x5ac5a84bcb8cee 0xd341a581c496a3) (w 0x2eee07c8bba979b 0x185a5e7cb4f0c29 0x5542674bd183ba 0xbc40ad826097a7))) (q (q (w 0xd061a081c497ab 0x2f5e46e89930389 0x195c5ecc1f30295 0x3e45de424d849a) (w 0x18a40fc4bbd8232 0x1edc4f087fa83f3 0x2f6e117834293c3 0xc64184886d1375)) (q (w 0xd061a2834097bb 0x5a0fcc96703f1 0x18725efc0dd01c6 0x169441c4be18ad2) (w 0x2b542958b3e9073 0x16442174b3f8ba2 0x189420c84c08b23 0x2f3448781c497c7))))))))) (q (q (q (q (q (q (q (q (w 0x2eee1838bba921f 0xd525c9c32d1725 0x15a42c44be593a6 0x2f3446e8bce97cf) (w 0x16ec2e182a1069a 0x14ac1a6890a979f 0x2ea2485c6df09f6 0x2ea652185130a92)) (q (w 0xdd25f4c3d90779 0x88c1834beb846e 0x38c06e87d697db 0x2c7442d89b897df) (w 0x2bb657684fe90b7 0x14ac27d4bf18a1e 0x138454a803097e7 0x2b0e28b8ac28063))) (q (q (w 0x14ac0e282330361 0x143c41b86df041a 0xa7412a85c3052e 0x143c52a4bf58b9a) (w 0x2fde0b3894294ab 0x13ea5fcc0530ec9 0x108436c4bfb8aea 0x29b45394bfd8836)) (q (w 0x2ffe06680ee94db 0x136a600c6251485 0x712601c5490a26 0x24944554c058aaa) (w 0x136c1f5855c924b 0x302635f8730980f 0x302e0c482250355 0x1622606c9d317cd)))) (q (q (q (w 0x7ac0e24c0f8392 0x9440b181c49823 0x24a4609c27704fa 0x5c0198644982b) (w 0x3066118898c982f 0x188c1c085b30bc5 0x159c0be84e89837 0x2d9629c8b648acf)) (q (w 0x2cba60ec00502ed 0x7dc30e4c1f8a82 0x308e5948b3a9843 0xd62612c0fb0db1) (w 0x2d9c1434c27842e 0x1ba437286ad0e26 0xcdc5f246e9963a 0x2f9610b8be696cf))) (q (q (w 0x25ca614c561085d 0x19ec0a44c2b8742 0x30be0c68bf0985b 0x2f4a618cbcd01d5) (w 0x217c1ad4bd38e0a 0x24cc077485f8972 0x25b64b689b09867 0xe1261ac15514dd)) (q (w 0xcbc5b54c3790ca 0x105e20b84b896d7 0xd86436836115e1 0xa82578c4190db1) (w 0x17346174c39869a 0x30ee28a8b04985f 0x45a06ac0d50539 0x5945e64c3d81f6))))) (q (q (q (q (w 0x310628a85e2987f 0x310e0a6814f0355 0x30a25f8c5c917e1 0x16ec5fb4c29873a) (w 0x18542a986d8988b 0x1b2e3658586988f 0x712624c72b0b19 0x1fe2625c231044a)) (q (w 0x19141e84c4d8956 0x31464a98502989f 0x300a5d8c32f1761 0x1d12629cc010b76) (w 0x2fec0e24c558446 0x2f3415085c304aa 0x107c4f24c578ba2 0x1bc45d485f10832))) (q (q (w 0x2072378cc0118a6 0x23745084c018956 0x23743094a139426 0x534601879498a7) (w 0x2f6e5ed83728f2b 0xde2601c1351212 0x4f45ee8bdb97b6 0x2f6e09e8bda97bb)) (q (w 0x312262cc2010e89 0xc243ae4c5b8a62 0xd1c09c873906ee 0xb8617081c48e73) (w 0x48608f81210239 0x3176446886d0361 0x13fa62fc20512ed 0x6441704bf397e6)))) (q (q (q (w 0x1852170c5d10542 0x13f41a04c618ab6 0x2fae1a18bea89fb 0x71262acc5506e9) (w 0x29642ba857307a6 0x15442dd85f10be6 0x2f341704c638a9e 0x31962a881c485c3)) (q (w 0x16ec2f989fd0c2e 0x8b44b54c678c26 0x315c071895292d7 0x4dc0c88be3085e) (w 0x174459e4c6991ba 0x2be657c81c4967b 0x136a635c00502e5 0x30a2636cacf03ae))) (q (q (w 0x15d46344c2982f2 0x4ba634c8dd0646 0x141452d4c6f979a 0x4560f3811494b7) (w 0x1b4a4bdc97b14dd 0x19145d14c71979a 0x30162f98c0498e7 0x18542aa8bcd15f1)) (q (w 0x31d6123887695f3 0x185a63bc3e70df9 0x301646e8613180a 0x30e263bcc770c1d) (w 0x2f444a14c398322 0x2cc40474bd18aaa 0x31ee10b8ba298f3 0x290263ec49b1809)))))) (q (q (q (q (q (w 0x174461c4a418aca 0xcd45b782629873 0x83c6284b6f848a 0x2572628c08500fe) (w 0x93c05b495d8056 0x2bf63128afc816f 0x1e5260dc2b51835 0x17444fe479582a6)) (q (w 0x7e615981f893fb 0x126260acbc11829 0x259c60944998556 0x318e2858c629827) (w 0xd82323cbc10c8d 0x14845b2436186d6 0x24d6290893486d7 0x3142520c5231481))) (q (q (w 0x5f449142098412 0x2d9609a8bba9247 0x2ef2126c0010499 0x16d45e74bbb826a) (w 0x48e0048122977b 0x2cb2509c50d1425 0x1451945258a4a 0x171422784d714ee)) (q (w 0x128413b85bf0c2a 0x29de19080bd04fa 0x7e2440c9691101 0x4cc60c41f9862a) (w 0x2cb63148bdc92d3 0x2ef257cc8dd15f1 0x4cc0914bbd82a6 0x2ad62e48ab48247)))) (q (q (q (w 0x13e25e0c86514c1 0x17cc6324bcf87f6 0x23745eec6130c2e 0x17cc5fb81c49833) (w 0x242a628caf90b76 0xa82485c18d0ba2 0x3092632c5b30b7e 0x154c097812b010a)) (q (w 0x6141a68c65164e 0x1e0424d813718a2 0x2163cc82e305e6 0x243a612c0570f49) (w 0x13aa628cbcd134a 0x226c32d44eb9432 0x3206179878098ff 0x33453685ad11f5))) (q (q (w 0x320e09b84c094db 0xda642c41b0981 0x321e35a882d1056 0x322610c82170d19) (w 0x254a645c8c71825 0x170c14d4c8d8af2 0x2b4452d4c8f8b6a 0x4042384a5b898e)) (q (w 0x152424d8ac08203 0x126e31285830f2a 0x1aca3cac1f71675 0x25140e24ad181c6) (w 0x16ec3094945918e 0x324e1068b3e9923 0x2dc61ab8b7101dd 0x1e8264ac4611039))))) (q (q (q (q (w 0x11846124c9780ae 0x11843d64c99992e 0x327631287f89937 0x1dba47fc8ff1931) (w 0x327e2308c999176 0x992650c8ff0ee6 0x5743504ca39866 0x1fba350cba104d2)) (q (w 0x329e3ff8ca588c2 0x2aaa654c4610f41 0x2aae282854914b6 0x113c5eb85c50f1d) (w 0x31c45f783990176 0x11843e14c718f32 0x32b623087b69957 0x1e8214fc29f01dd))) (q (q (w 0x128453d495b92b6 0x32be228846894f7 0x8a43a24cb1896a 0x30943b94cb386ea) (w 0x4bc03c89bc996b 0x32e612182a0996f 0xd6265dc1910389 0xf4463dc35718f6)) (q (w 0x17c05d811e997b 0x330603d812e997f 0x330e2a9839309bd 0x31661b98c5906f1) (w 0x2c1265cc32d1971 0x331e6008cc58a1e 0x143c157888d17e9 0x32e41ab488d831a)))) (q (q (q (w 0x22343e3882104c6 0x32e60c685d10d7e 0x30c255888d1039 0x17e4477892e9993) (w 0x1bfc2558cc7103a 0x11cc66480ef0cca 0x30bc02186de998f 0x76c5e64c2f8a1e)) (q (w 0x54c30a82990362 0x223461785bb0b86 0x1744228850f055e 0x32846638c01031a) (w 0x28262468a08998f 0xb4c100c2010389 0x7642e18153158e 0xabc44681ab185e))) (q (q (w 0x554600818d0a1e 0x114466382e304d2 0x24544464cc79942 0x332e20888169993) (w 0x1a7c3318cc908d1 0x331e6508451198e 0x1e445ef8add1799 0x170c14c80530ec2)) (q (w 0x143c1578bf5185e 0x114466387f90f22 0x2fd6650818d0ba2 0x2fd4663c9010f59) (w 0x318e631861297eb 0x2fd4664c8690f6d 0x33363108cc497eb 0x183c57e8419141d))))))) (q (q (q (q (q (q (w 0x315c0f282331126 0x1e640c685d118ce 0x8646274419999a 0x1adc1ad835700a2) (w 0x108437e4893910a 0x242c26085bb098e 0x283e02987650276 0x333406184950832)) (q (w 0x28bc1fd85028833 0x130409d8bf8945f 0x2f342ac86d9145e 0x16fc2f88c651872) (w 0x17443098c910c2e 0x218c5f045598f32 0x85c19b85a906b6 0x28be44986a104c6))) (q (q (w 0x1f54405855905c6 0x1ffc40b881d092a 0x32c20c850d0a12 0x1ec40c680c3018e) (w 0xe8a20ccccd0f8e 0x20ac1d1c6a1108e 0x196c19b87ff110a 0x281c37887810cba)) (q (w 0x319c1718c6901de 0x1f5440585d108a2 0x1ec43e384950f32 0x1bc6666881d0832) (w 0x283e6668495141d 0x2bbe0c685d115dd 0x2e845038be5171d 0x197433088850e56)))) (q (q (q (w 0xf543ea880b01de 0x1bf43ff82e30a62 0x16ec2638c910c1e 0x205c50780e315de) (w 0x1ec4228881d0de2 0x106466684950f8e 0x4dc05d8a3e8de3 0xbcc1d14a0f892a)) (q (w 0x15645f78a0f0f02 0x2214415872b17ca 0x202c32e865b0cc2 0x1ffc40b881d0faa) (w 0x3bc24a86170a62 0x156620685868747 0x186c597872b126a 0xcc410c84af0962))) (q (q (w 0x281c4a58661066e 0x283e3ea880b01de 0x205c3ff83a305c6 0x1bc440e850d0a12) (w 0x1ec43e3818d0832 0x2ef457743a3999a 0x10660c680050176 0xb84378c96917f1)) (q (w 0x1e043cc85bb0b86 0x6ec5cd42e185e6 0x1b7c1d7852b157a 0x10643eb82e109f6) (w 0x2143c081370ece 0x1ec40c685d105e6 0x3142042cccd092a 0x10643eb82e192d2))))) (q (q (q (q (w 0x4ec24a87990ece 0xd5c6048be48833 0x1ffc298832d0d42 0x170c26386150542) (w 0x4ec449890b0b76 0x32c04280530eca 0x174422880c3018e 0x12543ea880b031a)) (q (w 0x1ec43128817103a 0x28544104969999a 0x2bbc05d85bb098e 0x1e040718bef026e) (w 0x33343d882f3010a 0x170c4854085892a 0x1744503832d0542 0x14c3b2813b031a))) (q (q (w 0x10ba5c7cccd0c4a 0xf0457b857f12a6 0x131c30a855b097a 0x2fbc5778add0b76) (w 0x1d9409d8b8f01c6 0x11444b4808500a6 0x33343128495031a 0x16a43ad8be0810b)) (q (w 0x1a841318cb9066e 0x2cfc44987ff12d3 0x106406380cb1686 0x1f544058451171e) (w 0x1d94301860b103a 0x1ec4312881700a6 0x33343e3808505c6 0x131c50787fe8833)))) (q (q (q (w 0x106406180e315de 0x1f1c228808505c6 0x33343128817103a 0x3e40348c10810b) (w 0x191408c811f1746 0x1d9220cc0190176 0x1f5c3cc805305c2 0x202c06380cb0832)) (q (w 0x4dc24a87990faa 0x333417987810ece 0x1a45e68c6485c3 0x2ec50a811f0c2a) (w 0x2f941ea8b2e8833 0x319441085310ab6 0x1e643ea880b179a 0x1bc417282f1102e))) (q (q (w 0x1e0407786610e56 0xb8420c87d705e6 0xbcc3c081370ece 0x189424a8799031a) (w 0xb866668509103a 0x283c06380cb145d 0x20743ea880b05c2 0x14243ff8625102e)) (q (w 0xac57a42e1999a 0x2ec50a811f0c2a 0x283a20cc495026e 0x2fbc20c878105e6) (w 0x205c40e82e10186 0x333428487ff0c4a 0x32c449896885c3 0x1f544058a0f018e)))))) (q (q (q (q (q (w 0x182c28487ff103a 0x205c17082e30c06 0x156e66687c70c4a 0xb8c2ad80c3141d) (w 0x21428487ff05c2 0x205c40e87b10f8e 0x2161d18ccd0c4a 0x2fd404284610f79)) (q (w 0x188c66240859942 0x1e645968caf05c3 0x2952170c2ab05c2 0x1ef41d1c2b90c46) (w 0x216650808505c2 0x2dc2170c21907a1 0x21ea2adc2f31566 0x1b7a378c4c702da))) (q (q (w 0x2aa21c4c389070a 0xe241488bcd02ca 0x2d6a148c0e301ba 0x43c22743899926) (w 0x83c448812707d6 0x171441b8b4d0dbe 0x23745e68c390b86 0x12540c681370646)) (q (w 0xb9c17b868a821f 0xd5c170835a824f 0xe3420683e285c3 0x14d42ac43e38a6a) (w 0x1a2a2acc4af077e 0xe6a17ec2eb05fa 0x84268482187ca 0xb840da8ba29123)))) (q (q (q (w 0x224e32281b5997a 0x32624b4c24704c5 0x2143b58773199a 0x2cc4b140859942) (w 0x258e5ff80848ed7 0x2a64507c4610f8d 0x3344b1865b105a 0x12ac3e14963810a)) (q (w 0x196c4168a99145f 0x214066896317fe 0x9a40e4835a92c7 0xdc0a54ab385e2) (w 0x2acc40986890d02 0x914066828909c6 0x1af45ac8333065e 0x198c442882d1056))) (q (q (w 0x6645ff865d0cb6 0x258c3e5808512c6 0x2b7615c8a5492c7 0xcb44278b7b18a9) (w 0x196c442882d16b2 0xd441228bff0cba 0x2b7424a8799096a 0x2f1c0964b718c52)) (q (w 0x31325bdc3fd0422 0x258c1d1881d16e2 0x11846634085810a 0x1fe2042c0850f62) (w 0x21461249639802 0x15c4ad4b7188c2 0x1dcc042cb71010a 0x1184255876e96e3))))) (q (q (q (q (w 0x2dc60428b71171f 0x1dd25cdc4a118a5 0xe6a042c08516e2 0xf941fd842b1662) (w 0x1bf41f38c829663 0x30643bb46fd8c1e 0x2dc60a7818d0312 0x143426085990359)) (q (w 0x3c5e28afc8b33 0x113c2b98953142e 0x17cc2f884fb09fe 0x12542d985bb0b7a) (w 0xff42814afd8a1a 0xf9459883c7142e 0x2cc651f84c10646 0x2f8c2cc8c1d12a5))) (q (q (w 0x164628684c10b22 0x16f42f88b31089d 0x28fc63b830f0b76 0xc3e09b84950982) (w 0x2cfa2ccc01112a5 0x43a598c7771686 0x1e6428486f117de 0x10c485410f8f7a)) (q (w 0x14242638ad515de 0x13ec20085989217 0x113c1e3839309fe 0x16cc2de85f30be2) (w 0xc3a2ccc509098e 0x29424a86fd0b66 0x2b42658781061f 0x2b4187877e8dfb)))) (q (q (q (w 0x2cc42cc8612861f 0x142424a84c717a2 0x166408786128eff 0x142424a84c717a2) (w 0x2b437e830f0efe 0x43e2288085014a 0x1642187c4950b31 0x183c3098323026e)) (q (w 0x126c228849515fa 0x12540878b710f02 0x1fe404280ad014a 0x126e0568780821f) (w 0x237463b85bf0f1d 0x1e6409b8a3f0982 0x31c22c8c4950f7a 0x1e6463e81370376))) (q (q (w 0x29424d85910f7a 0x165c41b4591892a 0x15d43c784c1169a 0x1e6460c81370322) (w 0x2b42c887810f7a 0x164624a82c5010a 0xf4c00880150705 0x113a2cbc3990726)) (q (w 0x2c50b8015070e 0x224a2ccc3d30022 0x1bf605480af0096 0x32c408785910ff1) (w 0x16460998a3e821f 0x1ac593839b15e9 0x2f5c20c8a15023e 0xa5a035c13711ba)))))))) (q (q (q (q (q (q (q (w 0x3ec63c44198086 0x894628812d17de 0x6ec09b879900f2 0x242c0358bf9069a) (w 0x1e6424a8451026e 0x1ef405280ad0f02 0xd36087863b010a 0x20dc0718c8d09fd)) (q (w 0x6443c789b50b86 0x38c023477f8ba2 0xe0c1d780810326 0x1dac22780690b2e) (w 0x2f5c2de85f1023e 0xe0a023caf911ba 0x38c22780698732 0x1e3c4da85c504ae))) (q (q (w 0x1dfc0354047808e 0x114409b80470a3e 0x1e043cc8495014a 0xd3416287bd015a) (w 0x3274042810f0c76 0xc3a023ccb1021e 0x50c3098a3f0aaa 0x50c62c406b9722)) (q (w 0x1bc1a08cb2821f 0xc3e18d811f169e 0x113c187814308d1 0x128453d86130b7a) (w 0x1ef43cc87810636 0x21405680a508a2 0x18a4234430f808e 0x1ec42288047061e)))) (q (q (q (w 0x17c421d8930808f 0x2ff457b430f8942 0x1fe409b8bc9061e 0x1e0425080530eca) (w 0x1bf21a6c4ab0f32 0x1e9454c882d0d6a 0xd3440587c7102e 0x2b454080cd014a)) (q (w 0x18945628c18869b 0x2bc464146fd8a1a 0xb8c30984a30be2 0x2aac3ff815904c2) (w 0x1fe431286fd0f4a 0x2a6435288850956 0x1e643c087c70942 0x33412280ad069a))) (q (q (w 0x9fc04282bf0f62 0x18a403542bf808e 0x114465784a10636 0xc6c314810e80d7) (w 0x128403582c1195e 0x9fc05287990f02 0x2140568047057e 0x28cc0a18b94808f)) (q (w 0x184c2de844f08d2 0xc6c2508a7b10e2 0x2b402386270f02 0xafc04280a508a2) (w 0xa4456340478f62 0x6340718bf10b86 0x1edc3c8888d055e 0x12ac287846108a2))))) (q (q (q (q (w 0x43e25587b680d7 0x2552035c06b008d 0x17041fd839b000a 0x2fec2a785490f4e) (w 0x118464b42bf844e 0x1ae255806b008e 0x305a160cc6315ad 0xb8c5d18cbf0ed6)) (q (w 0x7ac43381330fe6 0x14c3b081331792 0x2a0405480af014a 0x2b43be84a10f22) (w 0x325c1d187c3066a 0x1184042804700d6 0x4d451f406b808e 0x1ae255806a869b))) (q (q (w 0x2b045098189057d 0x30642ba850b0b92 0xb0215fc61f0942 0xb0630f84a10636) (w 0x11c23084ab0f59 0x1ae40e804780d6 0x1acc2e0802f1551 0x223406e8c2f01c6)) (q (w 0x114447e850f055e 0x1ac05687850942 0x128e0238085014a 0x1941968b7b084d) (w 0x6245d1808710ce 0x6ec0f5822515ee 0x1da40998bc900f2 0x1e7402680530c8a)))) (q (q (q (w 0xe8c3e587d91026 0x2bc47e84a108c2 0x1e14052806b0152 0x128c3df8085015a) (w 0xafc15e46fd808e 0x128c37e8ab50582 0x11c3fe879d0f0a 0x2940358461015a)) (q (w 0x11c3d9806b810a 0x2160998bc8808f 0x1dd45c780470ee5 0x118c3fc4047808e) (w 0xb061ce8ba6857f 0x27ea044c0730111 0x15445f544a38d1a 0x1bf630986170be6))) (q (q (w 0xddc1bc82071379 0x1e3e63f80ee8eff 0x1e9e07789331519 0x2b43d6c88701dd) (w 0x296a41bc245019a 0x4d437e48878a0a 0x171414c46fd8942 0xacc1b848938b6e)) (q (w 0x58c13a490b847a 0xae462049338566 0x113c04e825a92ab 0x30cc5a5409d8b8e) (w 0x12ac3c249fb815a 0x285602b88ba9427 0x29f250bc4ab100d 0x111c26c4a3f8942)))))) (q (q (q (q (q (w 0x165a52dc54914d2 0x29a65218ba90be2 0x111c2cb85f11485 0x15245328a5f0ae6) (w 0xa242d584ea94fb 0x14c3b444eb91f6 0x2aa611d876891f7 0x1382555c4650ee9)) (q (w 0x16bc2754ac1888e 0x16d452d4a6d94da 0xd241b84a5b94c6 0x17cc499886d038a) (w 0xadc4b383810b7e 0x16fc4c54381862a 0x11246458a830376 0xc5415b8381093a))) (q (q (w 0x259e4de8bdc8703 0x1e9a37ec31b0df9 0x2a9c0e2498b819a 0x16ec2f98bf7178a) (w 0x9d2531c5130a92 0x5340a883150566 0x1bb612586ec82a3 0xe84536c0cd14d9)) (q (w 0x10cc5a4417b82f6 0x2a9e58e8b0b1492 0x2d62562c0990181 0xe843f8485d90ba) (w 0xf4e1e9838695af 0x6c24a2cb171289 0x11f425c4aef847e 0x71257bc40b15e3)))) (q (q (q (w 0x8645d8422d845a 0x2bc257cc35b06ae 0x1a442434af1881e 0x2bf62508bb4890f) (w 0xe1a027c04f1709 0xccc6134b178022 0x2c9e3578af9024e 0x34201dc03b0d41)) (q (w 0x2c5440140cf819e 0x148c5cf40d18a46 0x7dc51d46a18a42 0x34458a89b90d1e) (w 0x1a3e0938af881a3 0x861de802106f5 0x29e21bdcaf1164d 0x2a416c4803819a))) (q (q (w 0x2bdc5a949b9815e 0x139a53cc63f1477 0x2242598c5ab08a6 0x189c485489182ba) (w 0x2b4227ec31509fa 0xf9426c490b81ba 0x2b42ad4ad187ce 0x2cfe32281268ab7)) (q (w 0x49a5a1c13b0981 0x250458e4b498a02 0x19140678a369283 0x33e1978bb10d12) (w 0x1a3e07785010d1d 0x23861d08b0b11c1 0x28de06583a712c9 0x1d444b2828309d9))))) (q (q (q (q (w 0x20f441c8b12969b 0x259241cc5630ea2 0x14431e4b718c36 0x8ec4a34b7b8cfe) (w 0x13e44af84fa928f 0x2e3e028864492bf 0x70e0e181c11289 0x2e460d6826f0361)) (q (w 0x2e7e06580c7171d 0x1f1a5b1c17116c5 0x258a5d0c61f0c4e 0x285c3f8496388ca) (w 0x128418d834c9753 0x2ed602b876e869b 0x2386415875111c1 0x256a5dec6430d25))) (q (q (w 0x2ed43d0495b942a 0x256e4b1895b142b 0x118c4b1c4610ee5 0x1e924adc95b178f) (w 0x23fc4ad4bc988c2 0x256e2558aaa91ff 0xa1a5eec4650ede 0x28662d78b311432)) (q (w 0x1dca5f1c4630ee5 0x2fae2318be580ae 0x1dd25fac8fd1555 0x30263d48c0180ae) (w 0x29da608c4651429 0xe3443b4c178bbe 0xd5c4ed8bb0983b 0x19bc32686b70e96)))) (q (q (q (w 0x309e0a084c093b7 0x1a8640484110d41 0x26a2404c45d0fc5 0x20244054c33817e) (w 0x1ebc51e87c49013 0x30e6431861c8f5f 0x1f6a4e0c5731381 0x187c53e47db855a)) (q (w 0x18742c28a3c94fb 0x1a5c327883d0e9a 0x179c122826316de 0x313e23f8b1096df) (w 0x29bc58a815b1481 0x1b8c37287030e26 0x2e742d385e908aa 0x28c41d085330bfa))) (q (q (w 0x254a371c7410e02 0xa742b9845710ca 0xdda372c4fb09fe 0x219615c81b10bb6) (w 0x25b619d817d12d9 0x26044dd8305046d 0xc6430b4237933a 0x11843f4499d8aa2)) (q (w 0x1e6424c87a4973b 0x4f402b862908c2 0x11845f54499978e 0x314e230884e97d7) (w 0x167a62ac70313c5 0x77c5674c638802 0x53c65d4acf89b6 0x20da633c4c70a06))))))) (q (q (q (q (q (q (w 0x7407748378602 0x5fc1d38a6c98d3 0x93c5f782a082ff 0xbe41748b2e874f) (w 0x1f4c63482d898e3 0x1ad435c882d0cbe 0x31e60a2808e98ef 0x21ea236c34708d9)) (q (w 0xca263ec1711336 0x11d41df40ff81fe 0x103e20787ce98ff 0x2cf23e7c50709b9) (w 0x6ec0c886d3041a 0x17ac2f4836a991b 0x1b8e26286e29927 0x50c64cc30706e5))) (q (q (w 0x32861198bcc993b 0x1445c24cb18362 0x2176122885c9967 0x221441588471639) (w 0x2b4077865d0cb6 0xacc46f8c12908f 0x53c0a984fe9973 0x194e28886529977)) (q (w 0x54c0a7800f15d9 0x2bb61ee8be882a7 0x137a5f4c3e10909 0xfdc43b4cbd8aa6) (w 0x33362088aea998f 0x2592667c3fb0769 0x20f42b18b61101a 0x334650d83d0901b)))) (q (q (q (w 0x3c00980090fad 0x3356255879c99a7 0x54a66bc45d0d89 0x335466b4cd988ba) (w 0x334c00780130012 0x2ef65de821e99a7 0x27d266ac45d0fad 0x21d41434cd78672)) (q (w 0x334c230879090eb 0x336e10e835a99a7 0x4c0048cd30fad 0x39c628400f801e) (w 0x2be417c8bb099a7 0x91417a8a8699bb 0xede1db84cc99bf 0x1f4c143804d0dd9))) (q (q (w 0x1bb632f86a718d2 0x15fa670ca4910ed 0x338e27f84f90416 0x21da672c079060d) (w 0x56c55f4ce78952 0x2a9a55fc8cb05fe 0x1fd2553c82b0ea2 0x145446047f588c2)) (q (w 0x1acc25587f499d3 0xf0c1e48cd50fca 0x2c4a1e7c00f079e 0x303443b47f58ac6) (w 0x33ae1e787d69627 0x140c27c818d0a3d 0x11562d384548a3f 0x275426e8505153d))))) (q (q (q (q (w 0xe640b88b630546 0x131c55b824f1352 0x9bc47884de9353 0x16f421d8c4691e3) (w 0x9c41378a09089e 0x10f416f49d5808e 0x165c4ea4ab795b2 0x17c40e28c670af2)) (q (w 0x27562e887990be6 0x185430884950c75 0x64c27f850509aa 0x131c4ea86a30fae) (w 0x1744137816f02e2 0xe9a161c16b0586 0x64c1d3c799179a 0x1a3226ac1710fae))) (q (q (w 0x27561778303181a 0x2772623c0a90c79 0x2efa4eec4c51732 0x24125dfc8851062) (w 0x129436a89058a6a 0xe8402684a90c7e 0x1ac0578807098a 0x1dd43f684110152)) (q (w 0x1f64409846508ba 0x18843fe85f9125e 0x180c13b4ced8f66 0x120443b46038b7e) (w 0x33c6485829c99df 0x1444558aed154d 0x13141d080cd08aa 0x14453c4cf39056)))) (q (q (q (w 0x2c2c3ec88130df6 0xe3c55380d094f3 0x29e438484d1071a 0x259453983f90866) (w 0x1f64409882b0ea2 0x3341d084c509c6 0x11fc58c438f8fda 0x20641c0881f07f3)) (q (w 0x20043ce85170bb6 0x196a1c0c4610ffa 0x1ff4077817f071e 0x1dd4066880108c2) (w 0x3421c7c45d0fda 0x1d443668a3119e6 0x129425487031062 0x5fc32e865b0cc2))) (q (q (w 0x33426284e301de 0xe3c3c28a77103e 0x1ecc15b87d91026 0x1dd440084610ffa) (w 0x29aa068c45d0fda 0x176c1c087850626 0x29b43b4817918ba 0x1fb41d082b700a6)) (q (w 0x1e7465c81c108ba 0xe063d987cb014a 0x2a9a1c7c51715dd 0x3341d084c5120a) (w 0xe34570848689a3 0x1c041bd83bd11de 0x134435a86c70de6 0x206420884a9094a)))))) (q (q (q (q (q (w 0x740298769071e 0xe04536817f02f2 0x1dd43ec881301a2 0x11843fe87b3056e) (w 0x1fb41d08801098a 0x134470401d88ba 0x242c61840d180a2 0x23863df83818f3a)) (q (w 0x316c330401d803a 0x29422480ef0c2a 0x1044645830d0be6 0x89411d88190c72) (w 0x6c41c782131896 0x11843fe82b70f3a 0xe3e22e87ed019a 0x241665c8c8b0c71))) (q (q (w 0xc4c58c847f0f09 0x1f2c42b87cb10b2 0x16c5a94857903a 0x28ea02dc28b1762) (w 0x42c02d86ab0df6 0x1e1423f89db01ea 0xf1c5158667058e 0x2c0431f864502f2)) (q (w 0x24c02680510362 0x8fc252886f0d66 0x204c3ce8819125e 0x1fb4066850f0fb2) (w 0x295442b82e30ed2 0x1dd43fe881d056e 0x24140c4838e80b7 0x9cc135805b0b06)))) (q (q (q (w 0x58c0b481550f3a 0x1174230816b1002 0x143c15b8a550eea 0xe3a02dc769103a) (w 0x16c43c86b3031e 0x29543ba81690ed2 0x14c40e850f056e 0x58c00e880711c2)) (q (w 0x1ecc0aa816b02d2 0x7640e84650eea 0x12e202dcbf51039 0x9ae205810b88f6) (w 0x201a139c3ab1381 0x78457d438f82f6 0x3022333c1bb03ae 0x7640e8465003a))) (q (q (w 0xffe04883ff010d 0x18b452e47b3827e 0x47a42bc5cd055a 0x152c26c48e1826a) (w 0x22224e0c511120b 0x119440e49db85ea 0xbd45dd87ca9477 0x2d4a52ac79d05c6)) (q (w 0x18fc22a85ff08f6 0x193c026882b0e9a 0x207c52a88d10d2e 0x204c22784d71096) (w 0x3342db81550fb2 0x11542fd44d782ce 0x1a5c327882b0e9a 0xbd460187ca8b6f))))) (q (q (q (q (w 0x14c42db88d105c6 0x111c25084d9103e 0x5543ce84d708e6 0x1b8a26bc0cd0b6a) (w 0x2e8c40f841109a2 0x8fc3e58b9b1032 0x19143b4823b044a 0x5e40be80530362)) (q (w 0x135c4008b1f02fe 0x2a405680af0f0a 0x11843fe8ca3014a 0x204c3ce83a10bae) (w 0x2d1c2d981550fb2 0x17343df80cd048a 0x135e3ba85d90b96 0x11743f680cd1945))) (q (q (w 0x16de3ba8155048a 0x328c5428cb31415 0x30fc14c45d7898a 0x175a371c79d19e2) (w 0x1b522ebc7d91026 0x212e379870113d6 0x2bc02680d10c7e 0x1b8c12185d70152)) (q (w 0x1fb426284a50952 0x201c40081a10ffa 0x30ec582846108ba 0x204c3df82af198a) (w 0x175e0cc81550fb2 0x18fc25484a51095 0x1fb4208817f09a2 0x118422e84c50ffa)))) (q (q (q (w 0x143c40c8801100e 0x1f6440985170a2a 0x277c38e8a6e89a3 0x1a743a889650e0e) (w 0x219c468832f0d2e 0x5f4322863f1746 0x9142628b1f02fe 0x312238ec3a1019a)) (q (w 0x8645a986bb0a7a 0x234229ec41115f2 0x212e06689650d2e 0xe4438d804d0c79) (w 0x2e8c425463d8fb2 0xe8425488130c7a 0x18f63ec804d0c8a 0x16ac38981f109dd))) (q (q (w 0xccc14686a910ea 0xa36066817d146a 0x18f4433853d1761 0x191431f828d1746) (w 0x1f6440983a1009a 0x2cec44d44ef848a 0x2344199804d0d2e 0x11c40f82f513b6)) (q (w 0x1f2c06684ef100e 0x11743fe82b90fda 0x2bc26884610bc6 0x175c12285b70152) (w 0x9740aa87d909ae 0xd0a268c7750332 0x230c11d837703ba 0x2fb460144d78272)))))))))) (q (q (q (q (q (w 0x8ec47d44ef9212 0x2c6229ec7cb0eea 0x994052811f08e6 0x2d644ab45ab910a) (w 0x91440085ab0d4a 0xd0c43f816703be 0x5543ce836f065a 0x18bc3fe82b90eea)) (q (w 0x4d4268862d1032 0x31a401b8b7c83bf 0x1fb406684a901de 0x23bc538847508ba) (w 0x20ac41687d91026 0x1a7c37d86630d2e 0x61443245ab91a2 0xd7c18385ab0f7e))) (q (q (w 0x4d429e81df05c6 0x1ff43ba81550f3a 0x1f2c31688190c5e 0x2c6440041df89a2) (w 0xd7e0aa838102da 0x206229ec3010b55 0x18bc3fe862d06be 0x1acc12b87da86bf)) (q (w 0x5841af81651216 0x11fc29e87bf0b9a 0x1dd40aa81df0f0a 0x18b440c862f0ffa) (w 0x134442c84d10f96 0x58640e805b1476 0x11c0778b77100d 0x198c34b882d04ba)))) (q (q (q (w 0x1a243c482450d3e 0x77e3ec87751026 0x201c53785851629 0x1a5c3a8825d008e) (w 0x255c1afc69d0e0e 0x221435b815506b6 0x12d41a885830c72 0x28ec2688161123a)) (q (w 0x14f640e801d00b6 0x22440dc81df067d 0x201c1ac84c51732 0x11743f6804706be) (w 0x18e429e82e505e2 0x9740aa88130b06 0x247425a84d106a2 0x207402d8a3b02c2))) (q (q (w 0x1a5c3a8801d1002 0x221435b869d0e0e 0x6643ec80d083bf 0x2a438e433f898a) (w 0xcfc06680ef18d2 0x2cea19fc7d91026 0xa2463480370152 0xd7e12280cd01de)) (q (w 0x1efc157818d0361 0x1fb419f880706be 0x20ac41681990fb2 0x55422e88190a2e) (w 0xd6c0f782131002 0x77c49782f51576 0x1a7c44286630d6e 0x5843ba84d10d2e))))) (q (q (q (q (w 0x207400e805b1476 0x62c3b386b283bf 0x90c179829d0f0a 0x1b8a19fc26504d2) (w 0x1acc130818b0486 0x1e1440f876705ea 0xabc19f80ad19da 0xcfe12e81550b9a)) (q (w 0x99417a8ced103d 0xd7e12e824511a2 0xd7c3df890b067d 0x48219fc80102aa) (w 0xbcc40f87850942 0x201a090c2e305ea 0xa640bc818d10b6 0x48413082430b5e))) (q (q (w 0xabc5e680eb0186 0xb41af87bf0b9a 0x1fb419f802902ca 0x1e7440081df08ba) (w 0x5843ba84d102aa 0x207400e805b1476 0x28f42d38b1c8053 0x33c57c81cf125e)) (q (w 0x2a401b8b3b0c8a 0x33414480ef18d2 0x1a5c415882d048a 0x193c3a6869f0cc6) (w 0x1adc1ab835b03de 0x1f6440988d1110a 0x6640aa89570eea 0x1efc51d816109a2)))) (q (q (w 0xa40b681670702 0xde40e801d00b6 0xa3405480af18e5 0x9141d0804d1946) (w 0x1fb40238807019a 0xdc17a881f08ba 0x5b40b383810f7e 0x1f6440981610052)) (w 0x16c12e881d02aa 0x7600e8a3b0eea 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979735667294212),(5,119860593524869),(7,163),(8,119860593524871),(10,119860593524883),(11,1008886589873487968),(14,1351806),(16,12102523333613684621382),(17,10773132750418941878293),(24,623994323909329218578687361157),(28,262474118076930293647676858374),(29,3992252636027388420945029496366954374639050772),(30,1396170314471628822),(32,1121500773102297223),(34,126457663250599),(35,1139537711398584407),(39,15089828501748629839895),(42,10201727017),(46,14315015698960621871108),(52,1031432627436011654),(53,76473081297118850762317849),(55,108313439240333),(66,76472675441733133644497041),(68,936836693155217543),(74,314474553079777614694311190581),(78,5071211535724672334564730135298228),(79,1121523314164293729),(80,100067639189659),(81,118209647976595),(88,314474553079777631736741462064),(91,1031424932129742981),(103,28317776302992558027903688022702974432708674076676),(104,1022569605905532871670086565913),(106,74355727132375418844422291),(111,136353871487108),(121,1270064574820999191),(127,76169411036720840517574803),(128,1126020867820241083),(129,981885336094474395),(131,85837127758382136922685460),(133,1585335794821365837),(135,1008906380612657206),(138,71635791567149200395419796),(145,626464157034187868781952508037),(147,14905446628856040898589),(148,15790975927630359339028),(164,10773348923201055662084),(165,10847144907794660253702),(168,1139516820744904867),(169,1108013067185864867),(175,10773132750418941878276),(185,810742502202318980),(186,633901773084911518939671339176),(187,1026919682631049348),(189,463918594066292761),(191,463918594066161671),(192,10846928735012546469894),(193,1801489334743490578),(202,819750800968704134),(203,1035923583082487942),(206,138552827412577),(209,117659019255848),(218,122113314269304002955452469),(220,1769972931565568044),(225,9445872508950931792053),(226,102266259734690),(232,1603336999258267693),(250,1396146124410445839),(252,9335065917328211648672),(254,129359121261711106125381646),(255,77378373727311667563593878),(256,860289795288826018),(257,7674777877104563585159),(260,9076838540038198648975),(278,8892168410377017901201),(283,633898146196650611220726169760),(294,93702598165064096694992915),(301,837769598330101906),(309,193522435891277),(313,74357830281905344760963279),(322,1396149423549374502),(326,255041944812201889348811350041),(328,70126220793698691430236311),(331,855785096552431766),(335,194065480204308),(351,16644251744),(352,747680011247476807),(353,344406966077662712247436146751433522479191),(359,155039394127890),(360,126035017979635242799349786),(364,1842008532686258180),(366,1153058409375260853),(367,1108009767241474203),(368,122113314269304002955452476),(382,14905446626656480772125),(387,869298643609600157),(391,16980336797),(416,869299743725289634),(417,106115691282594),(422,77380587588826832062095508),(423,7748447747163028619411),(425,108505778346419773397311553),(432,636375536251859229494211821730),(437,309519165997544756919495245870),(445,479170744036687511012086748975743252226077),(446,812187196989031197201966596121),(447,38388006967726499579748405),(449,887298196832829572),(450,896305396087570564),(451,950348591616016516),(452,8855477612801408032937),(455,8486069775291889557529),(456,13503584177088541343790),(461,125358017388676),(465,1139547610426122409),(467,74962477438449523086377092),(468,13503521126143398363182),(473,136900472741928),(474,126457663250566),(475,13134568224772871299143),(479,15053020595190753755202),(481,923326993851793540),(483,1040433780048076967),(484,932334193106534532),(486,1477237308465479748),(487,136898996650116),(488,14905541226988472623148),(489,65894242622850078675615876),(491,4612235513113841639501),(493,76473265944715673285705885),(495,13577312605486631723077),(497,15827815377532200001548),(508,4612194980717127827485),(511,932341890627543180),(516,123314603042287727034376258),(519,13577312605488041173069),(523,1585329197751697425),(524,7342659926432953974919),(534,131956429430928),(535,1071984270166769830),(539,1044941228570157225),(544,25994340335139282386731012),(554,1540298698364862486),(566,7932969247590541836438),(578,262472305979671133941301526556),(579,307041169708493860410606764060),(584,139102919516317),(588,139103321989303),(589,1116978473051824149),(593,277332120402588641210264829996),(612,15436906723),(617,13134568224770857803817),(618,5030646718028858188023011657162898),(619,77378373727303970311127185),(629,31133049903827740552118294),(631,9445602261633785413789),(634,131955757547617),(638,76473450290564168848580770),(640,14942159953224739758086),(655,5030646720749273539747878333366455),(658,59152937974807478921969944492704645156),(660,76171182140357687318610089),(661,131957435981998),(662,846777897163571333),(663,138555311210682),(674,13429788193594314162220),(675,307042076661112988414421516332),(684,67798092026235779524462009069112770626),(685,53175367506875337320618076055888175129),(686,1135039063399170220),(687,1135037413527748780),(691,13208377720165357772847),(695,1121499673590669445),(696,7231862353554629075077),(701,131957436235982),(702,131957436235950),(703,131957436039342),(704,131407076245678),(712,5192923328738667914020239975809169),(715,125908712800453),(716,8412706209390170570900),(728,1896082519909613618),(736,124809335308436),(741,136905774579798),(763,1121500773102297238),(769,9482766002593493065876),(799,1787965337157812228),(800,75868175800576053846638739),(801,1751958533056086060),(802,1823994134176776196),(803,9076626847213997441172),(804,3121495),(805,15385147558008749203476),(806,3514653),(807,3547445),(808,72845455256526777146785932),(809,616566985794377865346520776836),(810,3252503),(811,1396163717401862163),(812,10293760624173689438274),(815,3449113),(817,3514649),(818,3547417),(819,9445818460808271995045),(821,3318043),(822,3350811),(823,3416349),(824,27807507699143586152136724),(825,1715933587817988144),(826,3547421),(828,262460819671553603842240454660),(830,3350821),(832,3252519),(834,128452426897000134244352014),(835,14352044320389790793794),(836,1783483730447679532),(837,1819512527466643500),(838,1842030525603495980),(839,3568500366793346693032449944603238202729480198),(840,12876304794493026664514),(844,1135044003818864737),(845,3121461),(848,202326246514785),(849,1126035161940942995),(851,3449143),(854,3547447),(855,14942340130748496445506),(857,80273342496894),(863,3547457),(864,3252549),(865,3318087),(866,963850593599782998),(869,1481746407194722384),(870,3481929),(871,3514697),(872,15385134050510213890067),(873,8523251547150365327510),(874,14610298737421724516418),(875,7268863930842488119430),(876,136354073264332),(877,4612194980714644938793),(878,8560329705973257527462),(879,8560329705973257527465),(880,12282208403),(882,4990069519723467428908754277908646),(883,3514711),(884,33249260460539738191224854),(885,51177306242105847302383458256748167174),(886,8539156906375245416729863998611478),(888,1044962122512277637),(893,3514721),(894,9445872508949119647901),(897,3416421),(898,3449189),(902,38388006967746293205008422),(904,3449191),(905,3481959),(911,828761848245551251),(917,3481969),(918,59152694578462176571797440854736879652),(921,1860053722890649650),(922,828761849185247365),(923,1860056473280561214),(924,77380587377133459648823441),(925,14020088505352482988085),(926,15385147566807594008612),(927,633901773785977887723682726069),(929,9076626847213796245567),(930,77380587498732848208527522),(935,1724940787072729168),(936,3383655),(942,869296994543485073),(949,990895282853224595),(956,7084252354570109820981),(959,633901771793477297595206615200),(961,138546787393623),(963,968375085894385718),(964,14647012062339038109700),(965,136900472651816),(967,2029367048981818032148),(969,1139540462862303411),(970,274853518764904977228000968708),(971,828762948495523990),(973,828762948495548566),(979,2213857015963387609108),(982,2213848007114865426452),(983,114855037223830736656498795),(985,7637821338011397398668),(999,9187519006130528878756),(1001,1396149973036507155),(1003,136349240836228),(1010,981902380337037398),(1018,13208440776058034995287),(1025,10330568524685056909337),(1028,876630),(1030,68625127698899583332016240310006505542),(1031,208924121587772),(1032,8117553784115428565140),(1034,4169459609948045951024),(1040,125358352932996),(1041,9076653869361651949718),(1042,6383316631413488566420),(1043,1117010918041362486),(1044,34156213174253781957345348),(1045,3383639),(1046,3383607),(1047,2287643992258225815572),(1048,3416445),(1049,3121505),(1050,1589839396126687324),(1051,4612077861835095908377),(1052,15237582624166085582910),(1053,1396149973036736534),(1054,3383679),(1055,3137917),(1056,3121521),(1057,38388006967749042118557776),(1058,11363464594523139842073),(1059,31133049881308641494245398),(1060,1157562001754161216),(1062,1612349146651205702),(1063,136350247157824),(1064,4612235516959917588540),(1065,1157562001888608320),(1066,2271904730338006202848682145497134),(1067,1121528813735911607),(1070,26296424243129542303227924),(1071,3579082725450198777904),(1072,2629941),(1073,3137857),(1075,26296534932603932728795161),(1076,100062068400182),(1077,1112492474403037332),(1078,869296994543542434),(1079,8560329682882036834439),(1080,9445872508951536042172),(1081,1153060608666992819),(1083,262470492037476332793191841836),(1084,103366442524819),(1085,1044961022799282309),(1086,9445872513898734166197),(1088,140754468380829),(1089,869298094457921700),(1090,3416373),(1091,72846488535441619373424808),(1092,2398355985748044693540),(1093,9445854497302006636713),(1094,1121523313090568342),(1095,1139531666702352538),(1097,950363987329343654),(1098,38388006967746290789105712),(1099,85838345315539249942134796),(1100,7932928714643804045462),(1102,37783433305389451108917273),(1103,9445818439365111021713),(1104,1391681012522254396),(1105,14020097521897922011165),(1106,1540278906014556182),(1107,1445688469291941908),(1108,62870636653085369849487502),(1109,14020088513050473963612),(1110,11437553318590417354790),(1111,4685765761687045423142),(1112,4686035995257544884284),(1113,9076816018191502762162),(1114,1108009767845454002),(1115,37783433305389451108974621),(1116,3449161),(1117,83569393983512),(1118,3137847),(1119,1121496924677243028),(1120,76171182117838041390874820),(1121,9445602263833815302289),(1122,636377653311096785366513262761),(1123,1139514621721690274),(1124,77682818845547915690410132),(1125,14020088513050473570349),(1126,4612235510914415722556),(1127,76171182117838041390874757),(1128,1387141674270367780),(1129,11990861078954968186946),(1130,828762948898160788),(1131,117659958779958),(1132,1441221704109449264),(1133,1396149973036736550),(1134,1139514621251829917),(1135,869298644079460514),(1136,8117436690524915531916),(1137,1711437685778513980),(1138,4612172460519632535612),(1139,194068164886588),(1140,4612235510912603635741),(1141,9298023808193998979227),(1142,2398355985748044693524),(1143,193521630584924),(1144,5091451855366102777275151107399836),(1145,4612235516959917514800),(1146,4686035980413466746918),(1147,136905304703072),(1148,117659019165721),(1149,9664708633),(1150,11275321369),(1151,1376343),(1152,98962556772404),(1153,131948912320599),(1154,8892375604550803497156),(1155,175933739245628),(1156,9445602261634255175837),(1158,4686035995257544867895),(1159,55314776489015142755049622),(1160,9076816018191838306482),(1161,138555176222816),(1162,153941761531924),(1163,14020088513049064480837),(1164,314470321470415540720478142508),(1165,846777897297813668),(1167,124826092322162295106363431),(1168,8117414171977224265868),(1169,13209264929289064030255),(1170,940942028867029695485570678852),(1171,9445602261634590720145),(1172,851279847053607069),(1173,79173293711441),(1174,3023201),(1175,1157562001888608368),(1176,1126020867820241053),(1177,7121289988699581685929),(1178,279807395833728110513388732462),(1179,1080994217999442092),(1180,828761849185280148),(1181,136901412175926),(1182,4685765758937930792998),(1183,1121499673590669476),(1184,103374595022295088895549462),(1185,9335097462319832473764),(1186,77380587593326032837787810),(1187,7121298999747529744529),(1188,8560320698774472663204),(1189,2398346971949840908308),(1190,2398355979149095649300),(1191,963875881897173056),(1192,136902083354688),(1193,117661570228358),(1194,9445854497301805408425),(1195,16711139414),(1196,105559626539072),(1197,136895707930648),(1198,108313439338637),(1199,74357719601440902302318798),(1200,9445818464106941358256),(1201,15100739608),(1202,15237506057473788264470),(1203,77380587593326033643094178),(1204,1387141674538803220),(1205,1085481871150940305),(1206,38387896273771052065546287),(1207,1121523316177813670),(1208,1117010917370028164),(1209,13208440776058035019846),(1210,14094708658021262041135),(1211,8781695141208258961583),(1212,1657454962584436816),(1213,34156213174254881670037540),(1214,633883637574137181230851162269),(1215,945894393560868001294238400574),(1216,77380144655277889709949088),(1217,14020088513050473963580),(1218,1603340847750455332),(1219,6494033124652764766350),(1220,72846082535909922618753184),(1221,3210003715043230949396),(1222,6494033124652764766343),(1223,1153060608667295932),(1224,1603389776018030628),(1225,8117414171977224265876),(1226,38388006967749041380261936),(1227,77681158625073231325036689),(1228,1022420481855627428),(1229,1022418282630906004),(1230,9445872508950931841197),(1231,8523224525002509566087),(1232,1130533264211607716),(1233,1612349146651090982),(1234,855780147206471825),(1235,936854837177491591),(1236,41875712476804072290849526162107039877),(1237,9076874545743393079471),(1238,9076626847213997645974),(1239,1153060609405583548),(1240,1612349146651205670),(1241,13577375657532561612848),(1242,828762948495474838),(1243,8892344050211924091020),(1244,15089733919008555704326),(1245,77379554359465331444252834),(1246,1139516821281816738),(1247,1135011022027219100),(1248,9187564042126802657476),(1249,1720444885033402430),(1250,1112492474403037348),(1251,9076667383459068944534),(1252,1108003719927611415),(1253,14020097521898996146236),(1254,68916889231285583149793437),(1255,1711436584052031547),(1256,1711436584052023325),(1257,1720444884831576111),(1258,556765430383695264656238594625199506169885),(1259,869298094457921684),(1260,1396146124343336982),(1261,4611978786491584626724),(1262,13209309965288424874031),(1264,67706967156864590407270454),(1265,1603340847884836932),(1266,981897982156251301),(1267,168797668150216573936684183442075429158916),(1268,77380587498732848476881044),(1269,13135667103081949831245),(1270,120960709066900),(1271,1441221708136063035),(1272,114861087508179586625601596),(1273,108312969494662),(1274,1720444884026376251),(1275,8892262985418631422092),(1276,1085494518219399313),(1277,30527332525343723177058326),(1278,8892375605650314944687),(1279,77378373745326616365891759),(1280,1950128466028929083),(1281,1116978477883990077),(1282,238048629997628),(1283,2398355985746165415956),(1284,139104865722574),(1286,136354073264205),(1287,15101067328),(1288,42540427923886377474907663916414238882),(1289,85768417239068),(1290,123156577845344),(1291,126450683093079),(1292,33249260460540287947038742),(1293,14942434715138039316546),(1294,14610393321811267387458),(1295,7121271974300132548756),(1296,38385793119740276307787798),(1297,4538191810197216223254),(1298,609136625549358428175966994566),(1299,66498484090639526938181777),(1300,7674638264415596716172),(1301,6789217068525882196125),(1302,792721505079361671),(1303,1008911878170796096),(1304,1603350193599430733),(1305,130307430326404),(1306,11437445232199360462895),(1307,15237506057473787895815),(1308,3456759802610970293228846808983953707041439748),(1310,14020088513050138124341),(1311,1153060609606557853),(1312,279808000370424893023302664236),(1313,9445872513900143747292),(1314,1914160141344555088),(1315,7010550965915685666961),(1316,1612350795918622799),(1317,4169459609949858037808),(1318,1589832798251614288),(1319,9335178527112722612397),(1320,120960977502356),(1321,8892375604550803300525),(1323,1153058409979633848),(1324,9187550532977523703905),(1325,9335174030110970650808),(1327,1121526065091354820),(1328,9187519006128649724039),(1329,633901773933556344464017268898),(1330,1121527164602982497),(1331,1153058409308528824),(1332,77380587593330983257620649),(1334,3800421130838347137049),(1335,1603340847884836900),(1336,563012082338471996),(1337,12617964804669589348377),(1338,9224480049372071608498),(1339,139100570427549),(1341,1153060608667033757),(1342,9335174030110903541857),(1343,1139548160517439645),(1344,67),(1345,9187347846801680384148),(1347,2398355985748178911254),(1348,1108012516356276359),(1349,9335137996365948010660),(1350,1387141674270367764),(1351,9076766473647597731975),(1352,1441220604597878813),(1353,1153045213624926365),(1354,138554573168781),(1355,11437553318590417354774),(1356,11437553318590417379350),(1357,93696436884977388666396697),(1358,1657386792661819409),(1359,1135039063399170237),(1360,1121532109519233172),(1361,8892253978219376779409),(1362,9445854497302006735029),(1364,869292046203994128),(1365,16711139352),(1366,7932955736241568268438),(1367,9335174032860353724600),(1368,8523224525002509721750),(1369,11807303351597028188180),(1370,1139547611097522360),(1371,9076816000597370257555),(1372,1044961022799282325),(1373,1441220604597878837),(1374,131957436039345),(1375,114859316620751259287593005),(1376,1062977070777999524),(1377,9187564017384368185510),(1378,6641530511650326749316),(1379,8523251547150365376678),(1380,71939646596776409890603142),(1381,1837528577592639554),(1382,2576128490155799620174094440783916),(1383,71335183677961894102368397),(1384,1044961022799651021),(1385,886453927976544622506294968326),(1386,1040457421293019305),(1387,1035951066040688711),(1388,99516138307731),(1389,6789194545579406041221),(1390,1153058409308233897),(1391,8449626711987856973988),(1393,9335097462319832539309),(1394,4686022490505305563183),(1395,11474446838077608960055),(1396,18777495598732707710884520403124232238),(1397,1585335794821365789),(1398,180326148710470),(1400,1585329197751574557),(1401,131957302001805),(1402,138003474841748),(1403,193520556679197),(1404,122113314206249757130063927),(1406,626473226597592412882832957588),(1407,9224493560170953719986),(1408,1085494516138762409),(1409,11363649242107861958661),(1410,1153058409375260841),(1411,9335174032860353331369),(1412,123158187925568),(1413,1540287703248216083),(1414,1139547611097129129),(1415,75264081708555524902273188),(1416,4612194980717128286268),(1417,34897455101275552221723189660698893114725278105644),(1419,65894242622850079749456004),(1420,4612194980717128286244),(1421,38085074459999492914118722),(1422,1540287703248683030),(1424,16644751457),(1425,963856090687873052),(1426,15033639008),(1427,53171412006152339592386521244270780445),(1428,1657386790648406055),(1429,61147003104704680988997221355635703874),(1430,9335065917328412975266),(1431,314468809722782156182425813036),(1432,1612349146651091027),(1433,16643702808),(1434,16710811672),(1435,704536),(1436,484580037223544979833145699940831188074540),(1437,252559716987521837668862312452),(1438,71939646596753318401589398),(1439,2150098845719558013830938960642052),(1440,210560839303228),(1441,1153045214430625937),(1442,262460819745340580137078677510),(1444,2150098845719558013830939430526982),(1445,11363649242107862130708),(1446,124825649622825273462874167),(1447,8744747577974843482260),(1448,1031427681043259561),(1449,14610298741270619193410),(1450,990907379897245829),(1451,10367565622014466637846),(1452,11437373172956055117849),(1453,1071983720276615337),(1454,9076870068535266394247),(1455,235852828254300),(1456,14093884498193834369086),(1457,1062975421308903557),(1458,477902285929774019376743424155),(1459,115464222261428487545389103),(1460,115457101795693092269465647),(1461,2150158270771006118245676999958572),(1462,15089914069593136472110),(1463,2576175538828136249009048058765332),(1464,124826276812123779587629078),(1465,126457663250575),(1466,1787965339640995863),(1468,9445602261634725052576),(1469,1328598175635881990),(1470,17614096554156082120614521895129235460),(1471,1387177408666705956),(1472,2271793298505211346592743012057104),(1473,1720444884026400827),(1474,15089828501747556081668),(1475,1711436585125765173),(1476,517249969098023311461261407400700556984364),(1477,1657386792661942317),(1478,115465624213973144219205694),(1479,1823994134646636550),(1480,8560140530048419831974),(1481,886420685468218481171663208511),(1482,66498188942734347585355909),(1483,1612356293946564646),(1484,1612345298024652847),(1486,15101247574),(1487,1824005682270248983),(1488,141304224686144),(1489,14905446628856040955950),(1490,74357498236005667501957255),(1491,891803995751981191),(1492,126458870415447),(1493,1085497268072390852),(1494,855785096552431751),(1495,13577312604387119996969),(1496,14905446628856175190060),(1497,2150173129678328833665704181293100),(1498,123155503644713),(1499,106113677393948),(1500,1085493419445690537),(1502,262462633281657466569179332624),(1503,15385147558008749203492),(1504,616568497025452864129841119367),(1505,792729752423243916),(1506,1085469776657326242),(1507,1843224),(1508,15100870696),(1509,14315123785353289572356),(1510,105015642783906),(1511,74357719601440902302277839),(1512,77380587552798587014054061),(1513,1896106160080855138),(1514,11363649248705133297709),(1515,626464157218722869561577939092),(1516,10847144917140509089798),(1517,77379554359467531004354722),(1518,136904230756376),(1519,1008906931979452512),(1520,14093884496544566591535),(1521,16644841496),(1522,16644243497),(1523,13577375657532561162287),(1524,269902968640626434001976442908),(1525,1843241),(1527,136351724003460),(1528,75264155684703894810968198),(1529,74357793388417197140197542),(1530,16711483518),(1531,9335097462319832473769),(1532,16644177945),(1533,74357830281905344559308966),(1534,1117016417277452433),(1535,1261055728110739476),(1536,10201579561),(1538,77380587539282836839481501),(1539,623994323909329235073576566948),(1540,11275534462),(1541,70126220762169095992148113),(1542,115465993148859566883962927),(1543,13577312605488510509093),(1544,136904231420000),(1545,6936804533563708219540),(1546,6789217066326523355284),(1547,1157564209166721181),(1548,77380587593326032367927453),(1549,9335174025162362724533),(1550,2150185509078721655943255445323820),(1551,21104030004188964766217775932282191918),(1552,14093884496541143916583),(1553,61146779970955291758093282631647019012),(1554,16644374553),(1555,9445746396615687774353),(1556,1044962114592628775),(1557,13208440776058035019863),(1558,14905419595711995224068),(1559,75264155684703895750516887),(1560,9187302802008508219542),(1561,1031425481885761669),(1562,1603372184301789285),(1563,609126650177158998776142250116),(1564,1445725307562475582),(1565,1153058409173934249),(1566,8117553768722064375948),(1568,9445854497301805334697),(1569,1044936280432255139),(1570,9335183032362221281449),(1571,118779396986059571631013892),(1574,136354475270231),(1575,4612194980717128024093),(1576,55314702657001751930126481),(1577,123705863438400),(1578,1878060425154437188),(1579,596757225156310956348273868950),(1580,633901772789642016570379354272),(1582,8560158547196245254310),(1583,8560329707621518287023),(1584,626473226597592430477972045996),(1585,77380144848943670346965168),(1586,1130507972356915350),(1587,609138438938101360918879723692),(1588,153933305790469),(1589,810742502202318983),(1590,71335183677961894102442152),(1591,6752283039184784113806),(1592,2576175536713327784476384212525102),(1594,2150158270771006118239079124811820),(1595,1012731970867714610003559235590),(1596,8301971688006475718798),(1597,122113314206249757130080309),(1598,8560320675683117465733),(1599,1010196854899879905402200621122),(1600,1116978473857425461),(1601,1153045214430625949),(1602,9445746396615620690065),(1603,1445703312832929799),(1604,15089945617330784911409),(1605,76471347307691621823561876),(1606,8560329682882506645654),(1607,1022421581367271574),(1608,1153060608063275196),(1609,37783470270965980770877486),(1610,1843326),(1611,123156577386521),(1612,633883637795502612615481524381),(1613,136901278040116),(1614,633893309312767021187264168093),(1615,136899398918168),(1616,8892190931674025238690),(1617,1955580071587468197908),(1618,136904499298400),(1619,15301640288),(1620,136900472733736),(1621,136902083346496),(1622,136901412257846),(1623,136354475475031),(1624,596757223680575940098652422306),(1626,16644374680),(1627,626455997559812842367019565201),(1628,7121258459653295325332),(1629,1108013067185733795),(1630,9335083949870273822884),(1631,8117414157133615865989),(1632,932349587208978577),(1633,1139536614974398628),(1634,1153058409308151977),(1635,262470491963666838500216782892),(1636,123157516836918),(1637,136355548766289),(1638,1585335795895246877),(1639,126457864577158),(1640,314468810091717037657086746668),(1641,64986515087325502924628113),(1642,118207298977924),(1643,1720444884026351671),(1644,1121531562716618915),(1645,1441214007528095761),(1646,1000352270420351415916228501559),(1647,4611978786491718869014),(1648,487303126926414804873430394193598350737452),(1649,74357793388417197140459718),(1650,7121294481852439077007),(1651,2150175605558739445819580415852588),(1652,623997044287571273169042440361),(1653,9798992004),(1655,20771337599841348607198328976205774877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2728545,get4 s2728545 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2728545 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127c24787b30015 0x127c247800a8053 0x2b41808268806f 0xc0c29d860080b7) (w 0x1a54024822081d7 0x7bc34581b90c8a 0x47a024c35b06ae 0x1f3a090c11711d6)) (q (w 0x7241344161898e 0x2b447641df8396 0xfc4270433f848a 0x1a2a038c07112ba) (w 0x288c428435f9436 0x13461a989728703 0x1eaa29ec6fb0e11 0x16022c2c90108ba))) (q (q (w 0x14ac59e45ab93ee 0x3022d7c457191a 0x1cbc4bc45b7800a 0x16162c28c9a8baf) (w 0x1d4438283b71099 0xede26287410e8e 0x136c26e83eb0a51 0x4e41bb452982da)) (q (w 0x18f604c844e8c03 0xc1a371c0fb0259 0x4d4115c9810456 0x16143d847079212) (w 0x9ce2e782728b0b 0x1c6e2cb854b1755 0x116214fc29f0971 0x18fa38ec0e70ba6)))) (q (q (q (w 0x1ec60288767809a 0x1f3e1b78ce50259 0x4b23edc3350c39 0x20f44bf412d8266) (w 0x9ca425c5630ea2 0x4cc66942738a0a 0x95c070829c90b3 0x189c4b3485b8ba6)) (q (w 0x21d662a872690cb 0x16da43fc48f1261 0x1e2436a45b7801a 0x226e2478c3c9123) (w 0x232475c39513d9 0xc1c490490180e6 0x27b2114c2290eba 0x394547490b8732))) (q (q (w 0x1c0c41889f0923b 0x24c6106857e9243 0x21d62b188750b11 0x2576263850917ed) (w 0x12c41e883e10d5d 0x12bc30e85fd0bfe 0x1a5c327883d0e9a 0x2bc62349678bce)) (q (w 0xb4c0ec820092f3 0x1dea169c1a90403 0x1eac4bfc76d015a 0x260617788768f57) (w 0x29642e18b011455 0xfca4efc2b70a2e 0x22ca030c39500c2 0xa4c1a744438886))))) (q (q (q (q (w 0xa82149c24f04ee 0x6444bb834f841a 0x3844a948b38ba2 0x13ec150840112ef) (w 0x171c16d800d0dba 0x1744263824f087a 0x27c405a829293e3 0x10f42e382df05ae)) (q (w 0xa4e12784c70ba2 0x7944f8c0b504f5 0x6440e2816f09b6 0xa4c009824f098e) (w 0x136c2a6893093ef 0xa8414e81c504e2 0x4c12780991166 0x13ec36e84010526))) (q (q (w 0x2662e884c713ee 0x5bc26d81e504f5 0x7144bb88b284e3 0x13ec200809904e2) (w 0x4c14989f70dba 0x93c26385d1001a 0x165c48280108027 0xa8416d85c70876)) (q (w 0x93c27b89530086 0x131c4fe8a53038a 0x2662b985d102a6 0x9c60c981710fad) (w 0xa4e26e887b0705 0xa4c2c782dd04e1 0x4c04c84ff0326 0x13642e88153098e)))) (q (q (q (w 0x13fc0c9829313e6 0x54c00984c70132 0x5c414940998ba2 0x13ec27c8193070a) (w 0x17440a98013098e 0xa4c0b88cea84e3 0x10c459852a8527 0x131c14981930dba)) (q (w 0x17440a98013049e 0x266138809904e2 0x3c26380130525 0x17441d88ba48027) (w 0x131c04c801302a7 0x2c1cb8cbc8027 0x35461b409982e2 0x35612780b7054e))) (q (q (w 0x35428485071969 0x4c00784f30ba2 0x354070845881ab 0x2a7a070c5d10872) (w 0x2d8c13d860507de 0x1162138c90b02e2 0x9c216dc5d101d2 0x38466a4271817e)) (q (w 0x10e42e382db04e2 0x141412784c70ba2 0x9ea070c0d50026 0xd3a138c16f063e) (w 0x17440e28c670322 0xb6e06a800f049e 0x11bc16d82710a5d 0x2d41278ad9156e)))))) (q (q (q (q (q (w 0xb7626385d10d46 0x237c1a7c9ab18cd 0xa8c4eb8939060a 0x354007824f0ba2) (w 0xb5c1a781c4870b 0xb7606e82dc869f 0xe5e29783cb0afd 0x2d8c1c181930a06)) (q (w 0x9ec18e81e511e2 0x17440dd81bd02de 0x1414007824f098e 0xc7616e80d50026) (w 0x71466185790db1 0x17cc13882c318ce 0x93c26385d10be2 0x1fa415380d5001e))) (q (q (w 0x9c6009850701c2 0x14bc1e289a9074d 0x3542e88c6709e2 0x9ea161c0130a0e) (w 0xc7416182d709aa 0x4c28382a704e2 0x131c12785c705ba 0xd3c13b42718ba2)) (q (w 0x17442e382711272 0x354007824f098e 0x11a409b8a9284e3 0xca431a8a9f07ce) (w 0x2646618b168587 0x3c13784df0586 0xe1a04cc43b0b2e 0x26413d817101c6)))) (q (q (q (w 0x7144d58579054e 0x131c2e88c6705b6 0x14140078507049e 0xb7407080d50026) (w 0x1424612409984e2 0x141c3b980130a0e 0x5bc56f40e18026 0x64c2bf850284df)) (q (w 0x35400985050ba2 0x9bc04c81c10782 0xb0e1c284c70726 0xb0c1c380b701c1) (w 0xb74007838504e2 0xb0e0e0857e84e3 0x140c16180e305b5 0x9c405f83c30326))) (q (q (w 0x4c282800f0ba2 0x9bc1e082dd01aa 0x220a06ac4c70726 0x9be1a088df02de) (w 0x38415380d9133d 0xc3404c40d9849e 0x26a41c2827b0aaa 0x2fc05b817116c6)) (q (w 0x131c06a80d919d6 0xb740098507049e 0x1ec20d808a8027 0x2de2cb84d88133) (w 0xa2206ac425184d 0x1b6206cc28717b2 0x242070c4890926 0x142437841718452))))) (q (q (q (q (w 0xb0e188893284e3 0x31f20a8c15109f9 0x39c23642d7817e 0xb7621d887e85b7) (w 0x252137c34504dd 0x3c531409586fe 0x53e0a7877e861b 0x135a18ec6270df9)) (q (w 0x148c251414d829a 0xd160998c508653 0x8a211bc631046d 0x174428f4229827e) (w 0xdfe65d8a10869f 0x3421c2c5d10dc9 0x14843d740d180ae 0xf0e0058cea874f))) (q (q (w 0x2a921f7c0fb01ee 0x11ac2ff446d8c5a 0xd0414c44898bd2 0x179c45544a38546) (w 0x4ac078810889ab 0x135e180884481e3 0xb2616582c9050d 0xc1c165c0630235)) (q (w 0x1f6a278c3490686 0x2eca279c3351682 0x20ac5398b5907ee 0x1ec434443f7905a) (w 0x1014106857c89ef 0xeb607283ad025e 0x5b41cc85c109b9 0x9545dc81c489f3)))) (q (q (q (w 0x7ec27644fd8b86 0x286437441fb83e6 0x87446c4503866a 0x148e4a98ce28a3f) (w 0x11c607d848b08e1 0xacc0d88437078d 0xe160c68384886f 0x634157825518b9)) (q (w 0x14be021812e8917 0x824106857d92a6 0x2892104c52b0802 0x28d4067460592a6) (w 0x55e0ab82d8819f 0x3ba36ec24f1131 0x1024085404f809e 0x42e25484a5077e))) (q (q (w 0x79e0f383f10abd 0x1026174824b150d 0x20b441588a5050d 0x8b611c822c8abf) (w 0x3374477847b0d5d 0x313a372c6b90dee 0x11fc42f46e985f6 0xcd41ab46f185f6)) (q (w 0x1bf606886f28def 0x1472328c0630ca1 0x1dfe26c84df02da 0x1852199c3330c85) (w 0x73c5de47af988a 0x2dca422c5870b16 0x265c46f44038806 0x5d6438817490bf))))))) (q (q (q (q (q (q (w 0x161243fc5e7116d 0xc542c2488391be 0x22961ee89169133 0x22ce23084ab0ff5) (w 0x1416263850514a5 0x17bc125833905a1 0x266455c827c85a3 0xc1c1148bc2916f)) (q (w 0x106c101808e91e3 0x204624788108407 0x4cc0888a47060d 0x239e47388ee920b) (w 0x2b1a48bc349060d 0x18021c4c18d0712 0x8ac48446018eba 0x2ec0598cea8457))) (q (q (w 0x164e2c98c6c8ebb 0x1f72499c7891439 0x4d409e877b1146 0x5f4491868492ef) (w 0x265e19d81f50ada 0x5f4342c9750d09 0x267e19d81f50ada 0x1b424d4c2a30b09)) (q (w 0x37467546d18492 0x275e05a8cea9357 0x5d24c9c0bb1325 0x189c1518151062a) (w 0x6e4358833c82a3 0xa8e316857e82eb 0x131c18acc0702c1 0x45219ec1730a0e)))) (q (q (q (w 0x45641284db03ca 0x796656845d11ad 0x2df2358c8691959 0x1a6440f4825815e) (w 0x310c27e83848d33 0x27f41578c3b0b2a 0x29821c2c4c70a0e 0xcb420cc1930832)) (q (w 0x90c12b89db13e6 0x13f60aa80130b0a 0x2aea2cac5c91781 0x37414d832d1872) (w 0x179c27e85950706 0x136426d802f003a 0x15842e4858f0bbe 0x161428384c714b2))) (q (q (w 0x190435144fd8026 0x3744f2844b088a 0x136c2d189f307ca 0xe142c985730b92) (w 0x141c2638a590026 0x1a422180148b2b 0x16542a6854b038a 0x29642b989fd0b92)) (q (w 0x2c8a034c507098e 0x221c567801d023a 0x2144474853109b6 0x165c53a85e508de) (w 0xcb42258447088a 0x54c53080430542 0x15cc2e480690326 0x131c52c838505ea))))) (q (q (q (q (w 0x13f400985850a0e 0x2c45a81c480d3 0x297c32989c10a9a 0x15cc4fe85c900d2) (w 0x141c2638a59070a 0x4cc3bd40698026 0xfc255887f010e 0x741f2842902a6)) (q (w 0x168c56789f302aa 0x25bc2a684d909b6 0x95c12a828f038a 0x13f453380690486) (w 0x164c2b989fd096a 0x141c2638a59070a 0x172466c80130b0a 0x256c59a40698a0e))) (q (q (w 0x1a60348698823b 0x1a8a0c9cc2f1119 0x6ec26385c9072e 0x6f6009833d037a) (w 0x6f4675852b14c1 0x4c0c9833d0376 0x1a428384c714b2 0x1174291428f88ba)) (q (w 0x141c26385c90782 0x233c147800500d2 0xa3c0348507098e 0x2b542d7819280d3) (w 0x141c26382af031a 0x11c3b688f9051f 0x119422e801300d2 0x7940348a7d03ca)))) (q (q (q (w 0x79442b806992a2 0x233c0de83c8867b 0xa8c29583c114c2 0x188c0078507098e) (w 0x254a0dec2ad14ce 0x15e4106896f0832 0xab422e81bd0322 0x141c24583888323)) (q (w 0xcf40348191055a 0x79428384c714b2 0x1f74023863880d3 0x6f62d48a3c8323) (w 0x2852151c4610fb9 0x48219ec46508c2 0x1a419e4121826e 0x2d6c1c2828e80d3))) (q (q (w 0x64a034c1e500d2 0xa5c2e186df08ae 0x63415785c90532 0x20543f341938a1e) (w 0x18e40c880470f82 0x11240eb8c608323 0x18e40c88c8b04ea 0x8042308213001e)) (q (w 0xabc00785c906c2 0x15841968b05031a 0x170c2dd89310782 0x64c106852b0dbe) (w 0x6c422e850f00d2 0x35c157850f031a 0x14ac36f85c31562 0x64c28782af041a)))))) (q (q (q (q (q (w 0x64c007829080d3 0x6340348b3d0a1e 0x33aa034c50f055e 0x2c4206bccbf0ed6) (w 0x1a4664419185ea 0x6d2034c0691276 0x118403441d79436 0x79617c868c80d3)) (q (w 0x1fda0dec1bd04c5 0x12a436a428f9206 0x3222148c0a90f62 0x1d34085835b170e) (w 0x221432786fb0d6e 0x1162085c2f50d3e 0x114459b43618756 0x1eac311834c870b))) (q (q (w 0xd3605287c10fd6 0x4721c4c3471759 0xe5e03483b300ae 0x2ed21d9c4650edd) (w 0x1a460843e588ca 0x1f72034c461072e 0x1c0c4c8439788ba 0x110e65881928833)) (q (w 0xabc0c687910a16 0x1a43db83e50f42 0x18b456e43e588c2 0x11be2ba89de88af) (w 0x122e49d886907c9 0x15c3b644d9998a 0x23e2291c79f09fb 0x14ae59a845d09b2)))) (q (q (q (w 0x295c1f282b11176 0x14aa158c0690916 0x23f2295c3e50956 0xac6158852b09b2) (w 0x10be2b983ab085d 0x110a26cc45d0a45 0xabc034850b0f1a 0x110e22e848b031a)) (q (w 0x12ac221846509b1 0x119460043e587ca 0x64a26cc3e50887 0x3c00e81ab1942) (w 0x1ea40c685df0a16 0x1a415883e509b2 0x142c23640698916 0x6245fd41938b92))) (q (q (w 0x27c21f2cc910563 0x8fc47d446d84a6 0x11c31c81b30917 0xf1a26cc77504ba) (w 0x9440d781b303b2 0x13642c2827904fa 0x143c232801d0bbe 0x2064538829083b3)) (q (w 0x2a04109848b1296 0x33425282f51026 0x2a40e480488523 0x2a341308c6906b6) (w 0x221433186b50dca 0x1a94355882d0d4e 0xcbc25284a91502 0x91406682f5150e))))) (q (q (q (q (w 0xa240bc81ac8093 0x91440f82910092 0x7264458585008e 0x11943ba80cd03b2) (w 0x204c2e487a90a1e 0x1fb43e58069003a 0x110c3fe844b08ba 0xad450f41d988c2)) (q (w 0x14c55481b28523 0x76415c83c78eea 0x7662878465003a 0x148e0c482230355) (w 0x76622181d90f51 0x14ae2328add1811 0x14cc38188311249 0x161405e82908b27))) (q (q (w 0x204c0e487a88523 0x11943ba80cd003a 0x172423087fd00d2 0x11743f6852b0f96) (w 0x11943ba80570a16 0x2d645ea8b6a8393 0x12a4252810b08f6 0x207c29981910092)) (q (w 0x161402387fd048a 0x119444584610eea 0x172422187a90a1e 0x200440980691502) (w 0x1f2c00e81d902c2 0x255c0e488190a56 0x9445e281b28093 0x122c0c781aa8217)))) (q (q (q (w 0x9e439a80b50d66 0xdea085c79d0216 0x1af437f88ef08ee 0x2945ff86630cca) (w 0x18e460b88c90f0a 0x12a42c2810b1032 0x204c540835109b2 0x177c2ed801d03b2)) (q (w 0x1dd423087fd0092 0x1a422e87ed08ca 0x11941e3410b97ea 0x1f2c5fa85df0bb6) (w 0x12600e80490216 0x5841c98a9f116d 0x2a32085c4c709b6 0x5ac085419185ea))) (q (q (w 0x72619784088217 0x76623f82fb11cd 0x1db41bdc4ab0091 0x1194230876f08ba) (w 0x10264658b88878f 0x1f6a221c33516dd 0x161c2d28725107a 0x96457f448b9052)) (q (w 0x11841d942598be6 0x7460e88b388767 0x11a26cc4ab0765 0x14ae2e48623154a) (w 0x3064648809f17f5 0x142c2e4831b06fe 0x2b642c2409f8c5a 0x16564a4816086ff)))))))) (q (q (q (q (q (q (q (w 0x1dea05cc0b90b09 0x2c1e945af8942 0x1df417d890c8017 0x13ca1e9c9130f86) (w 0xbec3bd46418ac2 0x441e146538f82 0xf4e1e980688787 0xf0a34cc83309a9)) (q (w 0x17c2154015802a 0xf0e00283ef022e 0xfbe28384c70b29 0x16562308c97078d) (w 0xefc1ab8c8718ed 0x24a41e9877d0902 0x1e442c28a8105c6 0xcd42fc80cd0fe6))) (q (q (w 0xf1c3e184af0962 0x118422e87dd00d2 0x2d7417d864087a7 0x2fc05e80170efa) (w 0xac41e988791826 0x1242f380690f86 0x1614230850b056e 0xbec50340178b92)) (q (w 0xac605280bd0efa 0xac413b8b0107a5 0x12419a80170b86 0x1f0c2c28595056e) (w 0xf1c22e87dd019a 0x5e23087f700d2 0x2ad4158c2b711fd 0x16143fb80171226)))) (q (q (q (w 0x5e230845d0fba 0x11743ee82b10b09 0x131c46242b188c2 0x33ac0c78bf287a7) (w 0x231c05f80b51332 0x322a2cacc0b1916 0x84c112894d014a 0x130c20c86b68c83)) (q (w 0x18342e383570b82 0x2d443c860305c6 0x21bc6758253087a 0x16540aa81690c82) (w 0x14c3b083d3194e 0x143c4458049066a 0x16142e482b1067a 0x1f7406687c30f22))) (q (q (w 0x1a41e3846108ba 0x1a3a158c0170b06 0x2a0435b865d009a 0x143c31c888a867b) (w 0x160c23085850b92 0x118464b82b1002e 0x14c3b04017878e 0xad42ed89270563)) (q (w 0xf1c2c28017001e 0x13fc10484fa87a7 0x106602b83c68413 0x272c6058bd30e8d) (w 0x14cc4a382e311be 0x130c16183430562 0x2fc4eb42c38b86 0x21bc5f881891972))))) (q (q (q (q (w 0xb0c02987610476 0x64c3fb800f056a 0x2a9442483c708a2 0xf4c02483510b92) (w 0x10643d08585002e 0xb0c08587ee8587 0x64c15a84190f42 0x5c1e9852b0b0a)) (q (w 0x42a00bc3c701da 0x42e2c28193056a 0x2fc05a818f19d5 0x26640078cb917e6) (w 0xb0e007852311be 0xe5a1e9c47910ed 0x1e2a00bc461002e 0x88c21b44198832))) (q (q (w 0x3c05e8cb90382 0xfe43bd44378a1e 0x1fac3ef8155086e 0x117408582c30fce) (w 0x172420c850f0746 0x16140c982b5002e 0x1d8a085c01706f6 0x12e447781938826)) (q (w 0xfe61bd80168587 0x10de53b85df1101 0x52a1fcc3f90831 0x10dc2c2414b8192) (w 0x16140df846e886f 0x30520dfc01707f2 0x161415b81bf017a 0xc8431c41bf87f2)))) (q (q (q (w 0x62410281b088df 0x9da102c0bd182a 0xadc102446f88de 0x8161fc850f0b0a) (w 0x11bc05ec0bd0b09 0x12d41028a590b86 0x222c15b810b002e 0xfe428785c90b0a)) (q (w 0x4400541bf837e 0x179c19a88e88017 0x12ac3f5877b0f82 0x1a4583804908ba) (w 0xadc00b810b037e 0x461fc85c90b0a 0x2bc425384ad164d 0x81654086b50de6))) (q (q (w 0x86410b82e709ed 0x1f4c54088d906ae 0xfe619a8205105a 0x2bc4237c7b10da9) (w 0x129c1fc86bd0df6 0x81441687d3095a 0x12ac3f187e7040b 0x253c59183351502)) (q (w 0x5c1e3806908ba 0x12400881bf0216 0x1a466b80488023 0x178410440178ac2) (w 0x4d418e8c9118b2 0x27ec3bd84a10636 0x5e41d186230f3e 0x172454c82890f82)))))) (q (q (q (q (q (w 0x1ac034878d048a 0xf1c076801104ba 0x1ac1d188f88217 0xf1c076801104ba) (w 0xcfe179833e837f 0x30640f580511675 0x2ad430f82bd0332 0x3b413f8a8109c6)) (q (w 0xf1c034801104ba 0x5643958c2287f3 0xd5c44486bb02ba 0x7b40fb881482bb) (w 0x148c02b80388a47 0x10440ae82f105ca 0x1dec25083f90fce 0x1f0419a88ad067e))) (q (q (w 0x42c06280c9037e 0x1e341228a8109c6 0x1ac03487df0fc6 0xf1c076801104ba) (w 0x3b412e806b0546 0xa8a085c011078e 0x3b4008825d00d6 0xf9415e415d878e)) (q (w 0x142c55a861f1832 0x3b4034827f0b92 0x6fe008825d078e 0x1b0c24383dd06f9) (w 0x10440da88ef095a 0xb8c25081bf0fce 0xcfc1ab84a70ef6 0x2a0427187c1066a)))) (q (q (q (w 0x1ac3f1878d0bf2 0x3b4034801104ba 0x128404f41bf878e 0x1e7c5a587ab069a) (w 0x5740df83510746 0x221436686fb0d6a 0x1a9435486ab105a 0x17e403482450216)) (q (w 0x97403587df0f1a 0x1241e380ed0022 0x67c6358194813f 0x15e4533810b92de) (w 0x1f942aa86090802 0x123424e8a5f02c2 0x2994034827f088e 0x97403584610fba))) (q (q (w 0x27c1e380ed0022 0x10042bc810a82bb 0x4412e806904fe 0x1413886048217) (w 0x17c453a4195898e 0x154c3f241bf8876 0x70412d81bf016e 0x67c5f8800d0afe)) (q (w 0x2f44085819502e6 0x1a413f85c914ce 0x3b4008825d00d6 0x3628384c7078e) (w 0x15fc55e820b0361 0xf2421e82588217 0x15e44b781c5031e 0x25740b6810b0802))))) (q (q (q (q (w 0x342ef80570f3e 0x29f453285070f1a 0x1ac04f84610fba 0xf1c076801104ba) (w 0x63c47c400d82ba 0x25bc0e282590706 0x29943c684010af2 0x97403584610fba)) (q (w 0x21ec1e380ed0022 0x111426385071286 0x65604f800d02c2 0x1f940df80a1111d) (w 0xfbc0b08445032a 0x172404f815d001a 0x974035806904fe 0x11741e380ed0022))) (q (q (w 0x2bc0ac8b3a801b 0x2a1c4768889018a 0x1ae1228a81066a 0x27e246849d0029) (w 0x1f043bd8335067d 0x179c5738a988143 0x19a4167889c82b3 0x314064801b0006)) (q (w 0x193407788970212 0xc0423f869f0cc6 0x1a41228a8109ae 0x6e1e38011015a) (w 0x1faa0aec461072d 0x11740ae800d0036 0x4d4316822a8037 0x177c2c7852882bb)))) (q (q (q (w 0x3620b0c16d09b6 0x2a43d84195809a 0x6fe17a8442833f 0xcd43ed88631575) (w 0x1584024820b8bce 0x4400687eb14ca 0x117423087dd00d2 0x1b14223876a8457)) (q (w 0x15e40c78ce9060e 0x58408582090782 0x17244aa82b90c5a 0x141c263878d001a) (w 0x4d423087dd14ca 0x8ac3e0801b0ef6 0x1aa085c41908ba 0xcd454381f70192))) (q (q (w 0x91417a820b11ea 0x58615c88f880d7 0x12403587c102ba 0x1fac034801109c6) (w 0x6c3bd878d001a 0x117408587df078e 0x2c6423d8a1c8037 0x2872035ca8104be)) (q (w 0x2a431f806b14e2 0x2a32035c0511502 0x2f820fbc5fd0d36 0x82619d85690e9e) (w 0x1a2401c87890f1d 0x1ac0fb82ff05da 0x82402882451502 0x13420885330bce))))))) (q (q (q (q (q (q (w 0x138c02488f90332 0x343f580690022 0x11843ee83c70fc6 0x42c3ef801b0fce) (w 0x7c4345401b88ba 0x2afc5c385870b1a 0x1aa444288310e56 0x6a035c5330d4a)) (q (w 0xae45ed410b86f6 0xb8c17a87c50c5e 0x13459d420b8022 0x2a435682890457) (w 0x82c40781f70e9a 0x149c0db87f30f46 0x341228a8109c6 0x6c0088069019a))) (q (q (w 0xeec49041b7878e 0x19fc06c86a500d6 0x3bc02689790c8a 0x91402885331502) (w 0x169c2f483f684b3 0x248455f8983071a 0x197432d88851062 0x962138c5331502)) (q (w 0x33413880ef0152 0x7cc01c425980ae 0x3bc32d882d0512 0x91400080a9105e) (w 0xa240f9822a8003 0x2a0432d882d16b2 0x15c1228051019a 0x1ac38189848073)))) (q (q (q (w 0x191433f80d90d4a 0x3bc026825f12f2 0xbfc17680010072 0x42c02b81b704b2) (w 0x91454084e300a2 0x1a41e3801b019a 0xe62998011001e 0x2a3400b82ff0371)) (q (w 0x197432d8885107a 0x36433f897901de 0x7cc5f884fb0066 0x138c5ac828902f2) (w 0x441228a810b92 0xf1c00d80cd08a2 0x5e263850f00d2 0x6cc1b781670685))) (q (q (w 0x1f0c11d813f0572 0xb8c287877d0ec2 0x3c230801105ea 0x71c0aa83148373) (w 0x2a40dc86eb11a2 0x135c0778053009a 0x1a9435588850cc6 0x341228a81002e)) (q (w 0x6c2c18069019a 0x42c654850f078e 0x5e26380110072 0x6dc10580af03ed) (w 0x1a429085270fe6 0x32920dbc3c70022 0x42c65481b7002e 0x1fca00bc039001e))))) (q (q (q (q (w 0x15c00b403988c2 0xc040fb4017878e 0x42c48941b7815a 0x244a00bc00d002e) (w 0x3600d800d06f6 0x238a085c4ab0035 0x20c442a8a3d07c2 0x1a9425784b103e2)) (q (w 0xbd45108a9b02b2 0x179c0668a810f86 0x56422b8c9682b3 0x1a400884e308c2) (w 0x42c01c83c7002e 0x23dc00d800d0092 0x36024810b002e 0x272a008c2b70b09))) (q (q (w 0x179c4794017907e 0xadc05a871e8037 0x12619a8cde8073 0x23b2034c5391599) (w 0x25ea085c245066a 0x56610c853702b6 0x23a0dcc32f0665 0x1c5c5c641f3845a)) (q (w 0x10fc08041f78eb6 0x82e18985848203 0x1612115c5ef0d11 0x11fc466422d856a) (w 0x14cc29c802084b3 0x5bc18882748043 0x9c605d88ea84bf 0x133a15ac52d0b09)))) (q (q (q (w 0x261a15bc537181e 0x226c2cc42bd8806 0x17c4f6890b072a 0x339a01bc133006e) (w 0x2aec1ad824703de 0x1af41318ab308ea 0x197433188850c96 0x17dc2c2424785ea)) (q (w 0x91c23d864a859f 0x94c2c242478cba 0x2acc63a826284a7 0xc4e1ab835b03de) (w 0xc561ab855f0d69 0x162a197c56f0b09 0x2672199c56913a6 0x2b4559433f8c4e))) (q (q (w 0x22a409284f0869b 0x1612092c343046a 0x97412d416382c6 0x96e13a8584846b) (w 0x161213ac2790b09 0x9dc2c242799046 0xaa6154858484ef 0x1612182c3050b09)) (q (w 0x9ec2c243118622 0x9f613e858484f7 0x1612060c25d0181 0x2fc2c240b5816a) (w 0xace1598584817f 0x16120b4c1690b09 0xa9c2c242a5854a 0x93e1278584854f)))))) (q (q (q (q (q (w 0xc92195c25d0655 0x9b42c2432584ba 0x946128858484db 0x1612185c30b0b09) (w 0x5bc2c2416b82d6 0xb1612e82c482df 0x5da0b9c25d02e5 0x974193417784ba)) (q (w 0xc861908584864f 0x161218fc31f0b09 0x246c2c2437b9116 0xe0e49f858486fb) (w 0x16121cac6470b09 0x22fc2c243a39252 0xf1e49c85848777 0x16121e4c8c70b09))) (q (q (w 0x26642c243e5935a 0xfde4cd858487df 0x16121fcc25d137d 0x28c2c24419904e) (w 0x10fe39f85848147 0x1612221c9c70b09 0x27a42c24447939a 0x1276515858488af)) (q (w 0x1612278c9270b09 0x2a0c2c240418082 0x142e43e85848a0f 0x1612287caa50b09) (w 0x23542c245218e6a 0x14ae55085848a47 0x1612296c8810b09 0x27142c2453796aa)))) (q (q (q (w 0x163e4f085848adf 0x16122cacb510b09 0x26242c241f983f2 0x169e43585848b33) (w 0x16122e4cc1b0b09 0x2b8c2c245df94ee 0x27612e809c8bef 0x1612301cc8b0b09)) (q (w 0x70c2c246059722 0x18364a285848387 0x161216bc2d70b09 0x9740234237846e) (w 0x190612e8ac4808f 0x1612323c8790b09 0x9bc2c240138026 0xe9e12e83a684df))) (q (q (w 0x16da149c2930b09 0x30cc2c245b784ba 0x128e25185848cd3 0x161233fc6dd0b09) (w 0x22dc2c2468b90be 0x11b623685848d47 0x4820a8c1510b09 0x14142c2412184ba)) (q (w 0xe601c858484bb 0x326212fc25f0b09 0x37436241ff83fe 0x25fc13140dd81c6) (w 0xb0a282c2e30636 0x14c42398587125a 0x141430886131186 0x1e3423087dd0822))))) (q (q (q (q (w 0x160c122816101da 0x172c2b185b30c46 0xd7a161c00d0fc2 0x162c66b8af7039e) (w 0x1cac4cb86fb0b0e 0x10444168751107a 0x1f7434b869d0d3e 0x1f343f184610586)) (q (w 0x1f842e58563048a 0x28fc161c77b001a 0x14162d987eb0c46 0xc040db848906d5) (w 0x3dc03f86c48b0b 0x4ac2c2877b16ca 0x17e44bb8529025e 0x1f7c2d285150a0a))) (q (q (w 0x13b44d884e9073e 0x1f343c685830ac6 0x15c3cf85b502c2 0x30c327874d0ea2) (w 0xcec19682450512 0x343f088db0672 0x1fe2e58697105a 0x4e419cc0530ebd)) (q (w 0x18b411e83770a0b 0x236c196807f0fce 0x20b402b879f02c2 0x5343af407f8d2e) (w 0x1fc0bc80530356 0x145c0b0862d047a 0x53a03fc0570f3e 0x135c3f581b10a0a)))) (q (q (q (w 0x18b411e824500fe 0x15c3cf851702c2 0x1f9c31687070ef6 0x13ba03fc1610f1a) (w 0x1e3402b879f0baa 0x179c44e414d82c2 0x1fc0a682c2829f 0x5343bd814f0fd6)) (q (w 0x1fe15185cb048a 0x5360be82171279 0x1cc41c686bf03ad 0xb0e20885871052) (w 0x1f4c66b80511471 0x158c122882d107a 0x161c5b68aca89df 0x1bcc392835711de))) (q (q (w 0x86425684ef0d6a 0xcd42b1814d102a 0x9ea277c2450822 0x1372282c2510616) (w 0xba40f2452987ee 0x221441881bc83cb 0x186c01e81d0837b 0x19e201ec2c9095e)) (q (w 0x1cf42c989d1004a 0x9d2164c5331062 0x16f422345858b72 0xc8405e84a115fa) (w 0x2a1c2d484f28b17 0x19940774593866a 0x41c25c45d5814a 0x21dc335847d01ea))))))))) (q (q (q (q (q (q (q (q (w 0x27643e984ad024e 0x197432d866f105a 0x281c07782f705ce 0x1bfc05287cd0fc6) (w 0xcd43bd85d5094e 0x3d619a80a5129a 0xbd417985af0fd5 0x58415d876c820f)) (q (w 0x1f8400687e88577 0x5e00b8b608b5f 0x17563f480ed1669 0x2f2a335c0ed166d) (w 0x87440a41b98372 0x19e659a87e88cdf 0x8da353c3c906f9 0x41c3e04237827a))) (q (q (w 0x10f421d800a8d67 0x15340b784e08017 0x3341228ca28d87 0x9bc4d482968d9b) (w 0x13c02589b88dbb 0x13e5f78c8e8097 0x1e9236fc49f144d 0x1d3446546e588ba)) (q (w 0x1bae2f3864f12ce 0x2f243d086e50345 0x9840e985888347 0xe0a0e9c2f10432) (w 0xf941e481c502de 0x7541aa416f8552 0x2d0a0eac2190b12 0x2ca45cb4355884a)))) (q (q (q (w 0x274c0f68b968dcb 0x1c1e5cc8ce083db 0x130438fcbfd17f1 0x18a424a83cb0e6b) (w 0x118c4b1813d08c2 0x1cfe47f8b9c8e7b 0x1a5a3b1c7991659 0xb8c42e826316e2)) (q (w 0xd0c18e83750936 0x20141d0881d109e 0x12d406684610f32 0x8f4122862906a2) (w 0x11c24a833f0e7e 0x116c2318963173a 0x118424a87348937 0x18a41a884b518a6))) (q (q (w 0x1cd62308773078a 0x84403c842b0981 0x5e41b1835d0af6 0x1d8c40283a114da) (w 0x20140bd81a310da 0xc245ce80470ee6 0x542f88613137a 0x18a424a873d0e6a)) (q (w 0x116c230849b001e 0xff45e7435d88c6 0x7e447f87e886c7 0xd7409e846108b6) (w 0xcc4ec8b3e827b 0x2943eb894d140e 0xe2c22b846d0a6e 0x133c2668155004a))))) (q (q (q (q (w 0x2a043e982870b5a 0x1e0440586130b7a 0x1345a441f98a5a 0x2ffc1ab88d913a6) (w 0x1ab433186b50eb6 0xcd454086ab105a 0x1344ba8b4886bb 0x20f41ab88d917fe)) (q (w 0x1c2c38086bf0cca 0xd740fc83351502 0x1ffc40e8781066a 0x14b4066880b0f8e) (w 0x14c43f486130bca 0x118409e8495131e 0x18641ae41f9978e 0x12bc49a8559007a))) (q (q (w 0xcf439487030962 0xb9c10b86ed0d1a 0x2a041ab88d905ee 0x1e5201ec335019a) (w 0xa2c32b855918d2 0x12c441c865f0e56 0x1aec6438c77105a 0x33454086b50d72)) (q (w 0x1e0401e82e7866a 0x14c3b2813b0b16 0x1f1c3ff881d102e 0x118c3f487731016) (w 0x4f40fc86250c42 0xb9c1ab403d8332 0x1ffc40e8817066a 0x7e63b9880b0f8e)))) (q (q (q (w 0xb9e1ab83351929 0x164c4a084b10751 0xf240f5881d066a 0x33417184610f32) (w 0x1404390882b105a 0x1ae4643865f17fe 0xb8c54082e70d6a 0xbde230878085cf)) (q (w 0x66409e846103f1 0xbdc4b182e70b06 0x283c01e832105c6 0xf62318b9d027a) (w 0xcd454d86ad03ed 0x1d920fbc817103a 0x7e6312805306aa 0x1dcc40283a103ee))) (q (q (w 0x12542308463008e 0x4f4507803d173a 0xa0c21a8b1c807b 0x1cfa067ca81019e) (w 0x158c281403d807a 0x24dc30941f7819a 0x2bcc08d42838c22 0x17cc2508a7f01f2)) (q (w 0x20f461088da85cf 0x21a17bc33b105a 0x2ec01b433d8426 0xb4e1698298806f) (w 0xb8c1aac5950345 0xe2e2ea84fc86bb 0x1bec4f588910515 0x129c256882d0e06)))))) (q (q (q (q (q (w 0x1bdc35a86b70d7a 0x294055827705c6 0x14449943a9866a 0x198c37d80ef15ee) (w 0xa142b5872c87fb 0x1bdc46c84a709d2 0x1aac384871513ba 0x13141d483fd0d7a)) (q (w 0xea62248612850b 0x181221ac5b30a56 0x5e421a83c9044e 0x172c3ef877b050a) (w 0xdec0b5852d0b72 0x1e343e687e30022 0x145c23087dd0c3e 0x2c343da800d0fc2))) (q (q (w 0x17543b6838b0346 0xbc57a428582aa 0x184c3338177005a 0x3417186b310e2) (w 0x68c28b83510c3e 0x22220bbc2850716 0x1ed412287ed066a 0x5dc1c581a3161a)) (q (w 0x29a20bbc155050a 0x1fb2142ca43061a 0x1ed444286b70dee 0x98c1c581a3161a) (w 0x914083830d92fe 0x12842ea8b0d0f6a 0xdea21ac38b0346 0x112421a80110b0a)))) (q (q (q (w 0xe2c0d185170c3e 0x61c362443582ee 0x16e45e285210356 0xdec01c81c30c1a) (w 0x145c30f878d0022 0x5e456188dc8073 0xb8c08588af12fe 0x2abc2d985cb0c26)) (q (w 0x175428b861f0f1a 0x5dc21a8039048a 0xe2c0d18b0d0f6a 0x8ac39941c38bb2) (w 0x22243c486b502b6 0x1fb4115ca8706ae 0x20c2bb8211065a 0x10f41c3800b030e))) (q (q (w 0x7ac113809d0862 0x1e343e687e30382 0x343f084c50992 0x1ed412287df00a2) (w 0x1db40bb8039161a 0x70c519854f0baa 0x187c307838b0346 0x23741864083886a)) (q (w 0x1ed412285d50f1a 0x68c0bb8039161a 0x10d430f86130716 0x1fb419a822a813b) (w 0x1c11a85c70862 0x2740e081eb0106 0x131426487cd0fc6 0x1f7c028800d0fc2))))) (q (q (q (q (w 0x2c343da82450386 0x68c0bb84350072 0x1e2ea876d0716 0xc39984a70305) (w 0x2a1c1ab80c50d6a 0x1c2f287ed066a 0x1f343ef84c500a2 0x1db400687e1009a)) (q (w 0x91423087dd0baa 0x1ed40bb84350072 0xe1c581a3161a 0x19143c480a9105d) (w 0xcd40f58ba30d12 0xbc43bd87ed1832 0xc02882f305ca 0x10d401c804d050a))) (q (q (w 0x1e343e687e302ee 0x68c58687b50c3e 0xe2ea876d0716 0x23e2003c0bd01e9) (w 0x187c30985b3160e 0x1f042ea876d02c2 0x15c0d140398006 0x2c1c03f87b48107)) (q (w 0xe444c8083161a 0x1db400187c102c2 0x226428340398baa 0x1ed42dc844900fe) (w 0x1db40b08b0d160e 0xe400187c10baa 0xe2ea876d0106 0x2c3a01cc38b0345)))) (q (q (q (w 0x24d40bc87df02d6 0x27d40f68587172e 0x1d4441e872b0c3a 0x129c37986f90426) (w 0xfd420888ef1496 0x1f34230809f0fba 0xc3f387ed0ac6 0xe4008800d0fc2)) (q (w 0x20e196807f88e6 0x10442c38a050e61 0x14c417184610fba 0x142c30786130f82) (w 0x1f9c3f685630106 0xcb400687e10006 0x22641ab87c08107 0x161c298861705c6))) (q (q (w 0x1d6c3ab86bf0e56 0x1fc3ee84110c3a 0x1f9c3f6856308c2 0xcb400687e10006) (w 0x1a9a041c0830bca 0x93c14c81850342 0x2760088b050b9a 0x3d621f816b0add)) (q (w 0x2054256847d15d1 0xcd42f685ef11ce 0xf243e081eb09e6 0x1f343f182e31132) (w 0x20c04e87b50ac6 0x177c3bd87ed0f1a 0xc3f3800d0fc2 0xe400884610fba))))))) (q (q (q (q (q (q (w 0x5de3a7861c82c3 0x184c30b85e50a62 0x10443f6856300fe 0x343f084610fba) (w 0x1fe0b080030fce 0x8bc43685f30505 0x1fc19a87c106e2 0x1ed40b080f51882)) (q (w 0xc3c68083013a 0x1fe01c80110fda 0x1ed4167832f01b9 0xb3a041c32d066a) (w 0x2f3404ec0411356 0x1ed41c1832f02c6 0x27d41af40f58f1a 0x1ad43ad840f03aa))) (q (q (w 0x1aa441686ad0e56 0x5ac12187df050e 0x180c13e827703d6 0x1e343e687e3000e) (w 0x343f087e70ac6 0x3d43f680830022 0xc01c86210fba 0x188c3e085d50eda)) (q (w 0x103c43b400780fe 0x25ec38182190e4e 0x27d425689350a4a 0x5862628563094e) (w 0x147c4b982c10ebd 0x33aa0c1c6bf0e22 0xe7456d8ba70c8e 0x25cc109875f02f2)))) (q (q (q (w 0x1c4446c851f1362 0x158c3ad87550d7e 0x5ac35141a18fce 0x30720e0c0110a2a) (w 0x104440a848b0432 0x16a40a681c3926a 0x187425389f5095a 0x158c3e687e30342)) (q (w 0x343f080830022 0x61c0c1414d8fce 0x5841e7875b0eaa 0x7ac0aa816904a6) (w 0x534301827d04ee 0x1c06181c10fbe 0x1f343f1808301ea 0x1f9c00687e10f1a))) (q (q (w 0xe400887ed0006 0x18843ee86230f82 0x218c0b0400780fe 0xf92041c33506ae) (w 0x20c3da85cd01ba 0x1f8c0aa816b0fbe 0x1fb400687e10f9a 0xb8c3ee87c10022)) (q (w 0x145426d408383d6 0x3d40e187de81eb 0x13cc2f685ef095a 0xeec1fb87b5066a) (w 0x1f842b187cd0fc6 0x20a07ac011001a 0x12b40e1408382d2 0xcd427985ed0bde))))) (q (q (q (q (w 0x112c270414d8ac6 0x1f8c0a687df0a2a 0x3d400687e10f9a 0x1e341e481eb0106) (w 0x1f7400382e30c16 0x1fc31187c10c42 0xc3f380390fda 0x17340c282d2829b)) (q (w 0x3d4136814d0f6a 0x182c1e481eb0106 0x1f043ee800705c6 0x4403f86230c42) (w 0xe400187e70f1a 0x2bdc0eb40078fda 0x198c33286bd0dfe 0x2b461880c301de))) (q (q (w 0x6d44f58a1a80ff 0x1c5435f87030df6 0x13144d887170e1e 0x6cc0bc85150fbe) (w 0x158c3e687e30352 0x1fc118800d0fc2 0x1f343f180530ebe 0xabc2ea876d0f1a)) (q (w 0x1f343f1807f03ba 0x1fe2ea876d0f1a 0x41403f80a10f69 0xd443f385d50eda) (w 0x1f343f184ee80ff 0xc3f3800d0fc2 0x17543b680070fda 0x2ec09183388107)))) (q (q (q (w 0xabc3cd80dd0942 0x1dec46e80830f6a 0x17543b6878d00fe 0x1c3f680390006) (w 0x1d7c1a1860080ff 0xc6415d862300a6 0x1fc3e0878d0612 0x1fe15185d50eda)) (q (w 0x1db43c688c30671 0xaec311807f0baa 0x2862aa87ae8107 0x5b43308a4509c1) (w 0x30c06e80ef0732 0x17543b6878d1862 0x128427c40f58a2a 0x3d406e80a512fe))) (q (q (w 0x1ed4208878d1862 0x1c3f187cd09de 0x1fb42b180830f82 0xc3f3800d0fc2) (w 0xe428a85d50eda 0x59c56080a081eb 0x1fc28a80f50aaa 0xec07740398072)) (q (w 0x85c332864f0ea2 0x23bc52586ff0de6 0xf4439b403b8822 0x75c50d85e50d6a) (w 0xb0c29885350c2a 0x2862b18159098a 0x41c250897f0075 0xe43ef80a108e6)))))) (q (q (q (q (q (w 0x1fb42b187cd0fc6 0x343f080030fce 0x1c04187c100fe 0xe15185d50eda) (w 0x9f2003c1b30345 0x5ac0d140398416 0x1fe20881928077 0x1fe440e84ab0cd5)) (q (w 0x1ff2041c46308ca 0x6bc0d140a18c5e 0x232c3838b6081eb 0x20c43a8883d170e) (w 0x11ec23a87270e4a 0x14cc26288430b0e 0x41e2b184110bce 0x48e29c847b1085))) (q (q (w 0x18520a6c3ab0029 0xf6424241619342 0x60e006880682d7 0x372080c5f50201) (w 0x149c1d340dd81ce 0x6861e0871a8327 0x128a0d7c13b1909 0x240f941b3849e)) (q (w 0x7062b6896c8013 0xa4a0e1c00d069d 0x4cc06b41d5801e 0xa602f802881af) (w 0x241203ec07d0405 0xbd40de41dd922e 0x5c609c8170837b 0x1a2a0f6c5e716cd)))) (q (q (q (w 0x4e447841f386d2 0x85e09c87ce8407 0x68a10cc0810759 0x8bc0d1422b8a2e) (w 0x8c611881a2845f 0x68a119c2330345 0x58c0d1416582ca 0x88e11181a282c7)) (q (w 0x68a11ac23b0345 0x14540d1423b847a 0x9b628981a2847b 0x68a141c5090345) (w 0xabc0d142858a1a 0xa4e15c81a2850f 0x68a155c2ab0345 0x8fc0d142af8566))) (q (q (w 0x89e11381a2847f 0x68a112c2250345 0x5a40d141a5834a 0xa9615281a282d3) (w 0x68a0d3c1a70345 0x61c0d14185830a 0x6260c481a2830f 0x68a0c7c18f0345)) (q (w 0x59c0d1418d831a 0x5b60b681a282cf 0x68a0c5c18b0345 0x6ac0d140118022) (w 0x6a60d481a28357 0x68a0d8c1b10345 0x6640cb41a3835a 0x5ce0cc8172832f))))) (q (q (q (q (w 0x146a0d6c1990a39 0x66416242b38332 0x606280008333 0x110a123c2f5048d) (w 0xec26e426f84de 0xb060c684fe8573 0xb02161c26d0571 0xbd448642c18ba2)) (q (w 0xdbc0c28306858b 0x39c1a38787052e 0xdda169c27f0556 0x178a184c23b0556) (w 0xc36316822b0526 0x102c23d854311c9 0xd3e1ee8486865f 0xda611f8141136d))) (q (q (w 0xa140d1437b80be 0x2ec1e143a7831a 0x244039842119d6 0x21e24b80870132) (w 0x26611981670345 0x1dcc3c080ad0f4d 0x9b42ce43ad85ea 0x103e1578370879f)) (q (w 0x21da096c0790259 0x11ec25684b70666 0x10c36943338bce 0xb041a082ab12a6) (w 0x83c10681308087 0x19042ce85810136 0x1d94032823f0182 0x107c3b983c100a6)))) (q (q (q (w 0x18c413685a28137 0x1fd440e420d8476 0xde415587bc8863 0x1e0417182450226) (w 0x29402d826904ca 0x206c21887170c9e 0x16ec3b987e90c1e 0xaac02741138986)) (q (w 0x232c4e18acd0f7a 0x1c4c41887570686 0x158c25884af0e1e 0x206c40e85e70fea) (w 0x1f543cc880b0c52 0x2fe2027c4c3100a 0x44e0898269846a 0x17040b68167009e))) (q (q (w 0xf541e080b709c2 0x20142318773078a 0x124c1c9845b0fd2 0xfc41f4820d102e) (w 0x44c2e0443188c2 0xe4c22d84630ee6 0xfa410688170926 0x26ea089c46107e2)) (q (w 0x137c0d381a502ce 0xe4c40287990226 0x44e218846107e2 0x33ac095843d0c79) (w 0x31e4195807305aa 0xfa41c9849300ca 0x59c1a1836f17f2 0x137c3bf81a7034a)))))))) (q (q (q (q (q (q (w 0x12fc31484310f32 0xfa410684630ee6 0x1184089839307e2 0x69e20a8764834b) (w 0x1fd438786d10f61 0x12bc36a81a50986 0x206c40e85e70962 0x202c1ea81130c52)) (q (w 0x201423187730faa 0x83440b845b0fd2 0x44e23083f107d2 0x6963b9806717f1) (w 0x13c5fc81450981 0x137c2e08027034a 0x83440b811302aa 0x1dcc1ea83f107d2))) (q (q (w 0xe4c22d87e908c6 0x242013c4610926 0x13e0a282350842 0x44e20f854b0419) (w 0x1b4675807518f1 0x220c10580b50446 0xfbc1fb825f0cd2 0xec15784df0b86)) (q (w 0xe4c24983f3004e 0xf1438f84610f32 0x9e23084630ee6 0x154c54a804f17f1) (w 0x118c3b98113004e 0x1cc0cb402788c2 0x2fbc4da812f0dba 0x1e6412789a90cd2)))) (q (q (q (w 0x118c3b9817b0f7a 0x13e0a28461100a 0x17f2036c2291201 0x179c18085891082) (w 0x84c40e87810ac6 0x514027809102e2 0x1e641a084991036 0x118c3b9817b0f7a)) (q (w 0x118422d87e9100a 0x2a542ab881717f2 0x1264298854b07ce 0x1dcc013817b0f7a) (w 0x116c3f4880508c6 0x1dca03ac4610926 0x1184231811397f2 0xa841fc819682e3))) (q (q (w 0x166432083750b6e 0x170c2e086310482 0x138426f81ad0b6a 0x51424c846108c6) (w 0x65c0b9804e832f 0xfcc03280670682 0x1d40b8842100c2 0x1e64013817b0f7a)) (q (w 0x124c1c9845b0fd2 0x118440284630ee6 0x5b404d803a804f 0xfcc05b84e10b82) (w 0xf0420f854b04da 0x124c1c98463078a 0x1ec2027cbeb08c2 0x12c425786d5018e))))) (q (q (q (q (w 0x1dcc1ea87d51016 0xb840da835c80c3 0x1abc03089650d6a 0x158c25884af0f7a) (w 0x202c1ea881d03ee 0x13c40b8beb0faa 0x20141d080270f8e 0x116c3f484630ee6)) (q (w 0x894514402788c2 0x1865f78296809f 0x87400d40678316 0xfc0458765103a) (w 0x131c1e082c112a6 0x48200dc283102e 0x3344c583ad014a 0x206c17a83510ee6))) (q (q (w 0x6c55e895e807f 0x206c01f87bd0ba2 0x14c42a98a950aae 0xa0c05b8ad10572) (w 0x116c26387e90782 0x9c1e281a10926 0x15c1c9846108c6 0x6e23084630ee6)) (q (w 0xe1c0a1806d17f1 0x2b42278781087a 0x10c3de86cd014a 0x2a542ab815502da) (w 0x2b4415c84dd0aa6 0x1f1c5f58283016e 0x1fa43cc83c10036 0x1dcc249839308b6)))) (q (q (q (w 0xf140d0846108c6 0xe200dc027098e 0x12fc1b84027817a 0x3a414b403986de) (w 0x8fc003403f8316 0x131c0b6887a80eb 0xa9c1ca409b8506 0x4860c281c4816f)) (q (w 0x212a0b8c5630dd5 0x5ce2b187511726 0x6c20cbc03b0a45 0x25a20d0c18d050a) (w 0x55c1df41a585da 0x55e1b5853916fe 0x9e2067c281019d 0x5a40b18bdf179a))) (q (q (w 0x2d467541ad8f22 0xe0c1f283c8841b 0x17343c881ad17be 0x97e1158aae843b) (w 0x6b410e80bf0775 0x1ad40da41ad8b9a 0x19143fe821d82e6 0x211c06180cb018e)) (q (w 0x1fcc3e880bb0efa 0x97c3fb8b250ede 0x343f885cd0742 0x2da213cc019035a) (w 0x2e0c5c2868d08aa 0x1b9c39287570ab2 0x56438a87510e26 0x12c42b183a11856)))))) (q (q (q (q (q (w 0x138430485c082b3 0x8f443d83990bc6 0x1ff40ac87ef02da 0x1fcc3e8801904f2) (w 0x343f88b250ede 0x6b42e6825f0fee 0x4cc4da808484f3 0x2e7c10e42a18942)) (q (w 0x1d84150877d108e 0x2f7c0b98725153a 0x1fcc3c887d10ac6 0x5ce1d08b250ede) (w 0xd1467582311319 0x2e3a150c1330dc2 0x211c10e80930196 0x1d84150877d0182))) (q (q (w 0x1ff40b9805317be 0x1fdc1d081ad04f2 0x1fcc3c887d104be 0x1fc42e68b250ede) (w 0x8040d54093801a 0x15b44e140c18532 0xa1c0494173866e 0x21345cc8cc68127)) (q (w 0x179c26289190c3a 0x8761fd8c62835b 0xc4444181850365 0x7140b180068367) (w 0x30c3d6425f830e 0xa140c48bfa84f3 0x9b401d84e08543 0xb0612f81aa854f)))) (q (q (q (w 0xdd42cf83f90b01 0x18c11881e885ab 0x59c26d432b82ce 0x1a1c3c55506bb) (w 0xdf20f0c1db03c2 0x62c0d4437d82c6 0xf063228c7a875b 0xa940c580e90cfd)) (q (w 0xa9418f837c81d3 0xdf664483be863f 0x6a40d8803b0a31 0x2a043e983c0878b) (w 0x19403b80148783 0x5203bc901011e 0x1dc1f2c4210836 0xfa60bc89a280ef))) (q (q (w 0xcaa1f7c07b0029 0x8040d4432b8aaa 0x88c64e4295852a 0x109a1f8c14306ee) (w 0x2441ff81e907ce 0x2c943b741e980c6 0x18c118809087cf 0x3945d343f38266)) (q (w 0x2a7a1d8c3b1031e 0x94448843f987d6 0x106e17689ce87f7 0x28b220fc0531701) (w 0xdc00a8ceb00ca 0xec13681a2806f 0x10c60998036884f 0xed2022c0450789))))) (q (q (q (q (w 0x1c721e2c4030a5e 0xaf642c8133057a 0x1de221ac59713d9 0xd1c01f443d85ea) (w 0x2a8c1f7808e807f 0x107400a43ef8266 0xfbe11f8aa307de 0x31ba221c1851379)) (q (w 0x39c20e807b0ca2 0x48222ac00f0266 0xa6c14b81c704aa 0x1afc3278ab28243) (w 0xfbe09983ee8917 0x198c44286bd0625 0xfbc3b244938cba 0xd4069449b80a6))) (q (q (w 0x34e4768a070492 0x18541ed85bb070d 0x3c46e87ff0a92 0x12b432c80d2870f) (w 0x2b4400a43db9012 0x168c2cd85bb0aee 0x1f4c5ea841e8947 0x1ab43278359146a)) (q (w 0x9144f1870b0d7e 0xf3c20e8bf886b3 0x89c24886d90aee 0x1ffc1368549070e) (w 0xf541ee83e106b2 0x201425684a7090e 0x1f5440581050bf2 0xcd422f87730b06)))) (q (w 0x121a1acc473103a 0x27e45fc4387895a 0xe1c1ea84910db2 0x4142fc8359094e) (w 0x1dcc40e87d51016 0x35988be 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2150187975286545047489691332583443),(1,139104932773974),(3,1044936280432214056),(4,72845455315073572302602373),(5,14161658060),(6,2040039),(7,163),(8,136901613223976),(9,127008962437172),(10,14631420108),(11,38388006967746293205024828),(13,15369773261),(14,1351806),(16,99143871261571439259156550),(17,10773132750418941878293),(19,869295894159401012),(20,8154330172075264843909),(24,623994323909329218578687361157),(27,539806844492081366048378601617),(28,8301904132363603345584),(29,125905154768936),(30,1139536065151549495),(31,7932969247590541484072),(32,1121500773101920308),(33,38552297673994586739347457191703756840),(34,5030631862445306830387908507500584),(35,1139537709519003701),(36,4686035980413466746902),(37,123622995624126565484666905),(39,7674633752568625463336),(42,10201727017),(45,11363757328497979400217),(46,14315015698960621871108),(48,9150440845656490033284),(51,74960411407617964272287784),(52,172884213875453066930966378404622432133164),(53,1000349550337257283003001471029),(54,4462645154196358473610754666889351),(55,108313439240333),(56,70126146921143557438939268),(58,8892375579807630630952),(59,68010120926460534326435975),(62,8301967174510169956487),(63,131951059804241),(65,153),(66,76472675441733133644497041),(67,594279227428310431050260160652),(68,936836693155217543),(73,626472923775638986301167378472),(74,38388006967746290789048373),(76,8892375604547246407720),(77,127008962027560),(78,1121500773101895732),(79,16980353230),(80,1157562006384918624),(81,118208037281844),(88,314474553079777631736741462064),(90,10000425012),(91,9076622327119615262772),(92,10268876852),(94,10537312308),(95,10000310324),(96,40878466857411162469216502701664518184),(103,465557787682870943439676275870065471315972),(104,124825391345890243123789849),(105,5638722815149253698513150593409044),(106,9445818456959310078097),(107,990895282651799686),(108,767611684168060962188527058950),(110,100615448461398),(111,136353871487108),(112,136354543149262),(116,968374534258720808),(117,14020088508101261893661),(120,703207372194161385141224841236),(121,1270064574820999191),(122,1044936279761125416),(127,76169411036720840517574803),(128,120960977658043),(129,981885336094474395),(131,2576175538829649066693219771236405),(133,4685765761687045447700),(135,1008906380612657206),(137,16644243600),(138,574473397570296917097165570196),(142,16710901784),(144,609123930094064857063600005160),(145,38388006967746292936736845),(146,544756488549490770724594622609),(147,14905446628856040898589),(148,15790975927630359339028),(150,855780147005178001),(158,139103321989175),(164,10773348923201055662084),(165,727939572737552810368399777815),(166,1040451375120089287),(167,38388006895661207953580057),(168,9335137989766461972532),(169,8560329705974398378119),(171,28135300469020532069232304747031250388287192449030),(172,172882219891467665539855896136627781836804),(174,9187564022332774432925),(175,10773132750418941878276),(176,76473265985273360310304932),(177,95118829191208),(178,95118829854760),(179,125905692565544),(180,90718635196456),(181,262472305979671135590703185948),(182,125905155432488),(183,5132066198220824089491154436014132),(184,420610109544294033325885302574594197520437),(185,14093884498193162969135),(186,32038895686787773938122796),(187,38387896287285699708321854),(189,463918594066292761),(191,463918594066161671),(192,10846928735012546469894),(193,16711139430),(194,100617059360808),(195,96218475716648),(196,127005338427432),(197,100616522227752),(198,127005875298344),(199,127004801294376),(200,11363757335096324431892),(201,1711473419906539573),(202,767611684168060962188527083542),(203,8449437548705657290792),(204,9150449853403419287593),(206,138552827412577),(207,1787965339506778133),(208,8892371076209278582824),(209,1044931881714614312),(210,1387177408666705940),(211,136349106446417),(212,828759099600830504),(213,8560118009300832780328),(214,4259929638372809800673419578667973449609592876),(215,1153045214430617745),(216,1044936280432230440),(217,74356059200793091890380840),(218,122113314269304002955452469),(219,37783433354930146722947097),(220,2150183025642303247206571399487492),(222,15385147566805177770004),(223,38388006967725399397015572),(224,4686022490508392587311),(225,72544330867513709645316279),(226,102266259734690),(228,562985691509088278),(232,484580037223544979833145699940831389499438),(233,911216960371609801127262306349),(234,8560320698770512724020),(235,6490685544094578573000795125981237),(236,4612194978515957301277),(238,58337644395335181254402189),(239,1387137825576951828),(240,1067480667385077800),(242,15089999660526313381934),(243,138554371768461),(244,4868332958840008307124918316933265),(246,115464222261430136812830767),(249,77681158625073230452498484),(250,1396146124410445839),(251,38387564200843729393082393),(252,9335169526510873444377),(253,1612345296145604655),(254,129359121261711106125381646),(255,5192774760820757443078421294063766),(256,105016045478050),(257,66498041373286457047916684),(258,21103786607843359335995101951438331929),(260,38387896287284598317441071),(261,106115556941876),(262,81922609938484),(267,477902285929783022727371899025),(268,72544035647539939862904967),(270,9445818463005751959728),(273,106114751782952),(274,97318524297256),(275,132503030849576),(276,66498041319243261519470732),(277,136905372803112),(278,136902151184436),(279,106114751766568),(280,97318390079528),(281,132503030833192),(282,106114751537192),(283,8892344059559383679028),(285,132504104607784),(286,136904835899432),(287,132503030603816),(291,5699666615676054014185331002613780),(294,93702598165064096694992915),(295,12282388532),(296,12550823988),(297,12013690932),(300,4612235510913610252317),(301,846777896962129972),(302,1085494519158644788),(303,4705979597358883408195119844065320),(308,1116998822338560025),(309,193522435891277),(310,132506789388328),(311,74357387384380797488382004),(312,990910129280098437),(313,1085494519158989007),(314,828760198978109492),(315,846777896961998900),(316,5571186955378340601876),(317,846774597487591476),(318,846777896022474804),(321,128108608659496),(322,132506789404712),(323,136901614297128),(326,255041944812201889348811350041),(327,131956428636247),(328,1121502421094473780),(329,136902151184424),(330,472950223541218124267720466472),(331,855785096552431766),(335,3579082725447514112020),(336,9076883578784056729640),(337,136903559741526),(338,101717106917416),(339,8892393618947298459688),(340,136901614297140),(341,106115288719400),(343,106115287646248),(344,123154966773785),(345,1080992019110461481),(346,846777896961876020),(347,111234309995293603084910637),(348,8560320698773867495464),(349,1121513967912951894),(350,569517405582535979229454246033),(351,16644251744),(352,4705979597358883394684320961953832),(353,8892362092100639424552),(354,4686035995257544826933),(356,567611759503734255397161606097245829398557),(357,66497856833787026402918545),(359,1121500773102043188),(360,15385156547615750807578),(361,64986884071754269598130216),(362,23386836419260880152904378783934590729324678316085),(363,1044961019980455988),(364,1842008532686258180),(365,968380035106267314),(366,16779010205),(367,1108009767241474203),(368,122113314269304002955452476),(371,76473413554704757569093789),(379,15237582629110666403887),(382,14905446626656480772125),(386,106115557187636),(387,869298643609600157),(388,77380144655278989154451496),(389,103916399468596),(390,1121531563320287272),(391,16980336797),(392,106115557072948),(393,435612607086797223265232412330160902545428),(394,26296719413556568553611286),(398,1139543209829220509),(399,1139511322648936488),(400,139100905775156),(402,7084401006900166230069),(403,9298023808194401632309),(404,33854018585804027250196524),(405,76473007546182902513541160),(407,563003284903133229),(409,4259943249667486655544025210451871446593912876),(412,117657408552985),(414,720655664502898737),(415,1139543211641413805),(416,869299743725289634),(417,106115691282594),(418,6752283039184582787217),(422,96725429056282854917644313),(423,307041169708493860410137002012),(425,108505778346419773397311553),(426,1031427681042202664),(428,344406966280452133567857913524310229033000),(430,8707908163813707718696),(431,314468810091717037656616845356),(432,9076838533990616522902),(433,9076843046387410673871),(436,8892344039765556953128),(437,309519165997544756919495245870),(445,8892344039765556895784),(446,2292174755704676234238833057022001),(447,84672462872628),(448,37782916652445147639242774),(449,1121499673590530100),(450,1761304),(451,2576173060833618225171697148379164),(452,869295895434543239),(453,14362001449),(455,8486069775291889557529),(456,13503584177088541343790),(458,9076626847211917049908),(459,136904230830166),(461,125358017388676),(465,851275997957562420),(467,8892371075659052908584),(468,1153060609606516885),(470,6789226074624953999400),(472,1040449721154461736),(473,16710893592),(474,126457663250566),(475,14056914439506230026321),(477,1121496923536261172),(479,15053020595190753755202),(480,435612939535812646871493991290549498331140),(481,4868323061667661521313334088073349),(482,1035941177349095584),(483,828760199582089268),(484,1139514621251829812),(486,1477237308465479748),(487,72846562344935913623519272),(488,14905541226988472623148),(489,20771337599837721755952508793843449885),(491,4612235513113841639501),(493,11601750954972113482583205144515152180196443103252),(495,13577312605486631723077),(497,15827815377532200001548),(498,123709689569425),(499,15033171992),(500,1612380483202375767),(503,1085487367500996648),(504,633893309312767021186458820648),(505,936843840786145320),(507,1022418281489924148),(508,1135039063399112893),(509,9076816018191838306356),(510,8701468188776658283868981884559380),(511,932341890627543180),(513,15436669071),(516,4237311749177297981555786200275051154778791982),(519,77378373754336014173110312),(523,1585329197751697425),(524,1117010918040322100),(525,1711436584052023349),(527,277318517883936931957121949714),(531,8892362064610835464232),(534,131956429430928),(535,8892375605649576943782),(536,65894390196787275927535761),(538,8449599697538193670292),(539,139104932306996),(542,864776898751209525),(543,633901773785977887723682725940),(544,25994340335139282386731012),(545,76471679385118693282562088),(547,68916889231285581740482612),(554,8892299031259624218769),(555,77380587498732847335899188),(566,103365100068916),(567,32039854985043497655148562),(568,1126023616599310493),(578,262472305979671133941301526556),(579,307041169708493860410606764060),(580,208915598630972),(581,1950094376336465940),(584,139102919516317),(585,46691283510215941041864468669145718804),(588,139103321989303),(589,9150670547927437738009),(590,6789203555527171481652),(593,5192918377281037429373716636500143),(612,15436906723),(616,38388006967746293205090369),(617,13134568224770857803817),(618,14020097521898996146268),(619,11363757328498918924313),(620,136897721196568),(629,31133049903827740552118294),(631,21103786607845173868427161714087600153),(632,9445602261633315512372),(634,131955757547617),(635,32038969451239472898449426),(642,842263300809064500),(645,9445872513898734166068),(647,9445854497302006734900),(660,70126147029240944149037108),(661,1121532109518962740),(662,140754468184116),(670,2924897),(674,13429788193594314162220),(675,307042076661112988414421516332),(685,53175367506875337320618076055888175129),(686,1135039063399170220),(687,15237402456538739040278),(691,13208377720165357772847),(696,7231862353554629075077),(702,7896134314485085372558),(703,131957436039342),(711,67706967008232606685118516),(712,5192923328738667914020239975809169),(713,4685968426419391750166),(715,125908712800453),(723,1112492474402766900),(725,596759340739570269703627743372),(727,14362132566),(728,1896082519909613618),(731,702645114753835061),(740,9335174025162362724404),(747,1927670940226666576),(751,139100570230836),(763,9335097462319832473652),(799,1787965337157812228),(801,1751958533056086060),(802,1823994134176776196),(803,103366442246196),(804,3121495),(805,15385147558008749203476),(806,3514653),(807,3547445),(809,7896071240446439505981),(810,3252503),(817,3514649),(818,3547417),(820,1031425481684066356),(821,1253462),(822,3350811),(823,4169459609948045950993),(824,27807507699143586152136724),(825,1715933587817988144),(826,3547421),(828,14362001432),(830,3350821),(832,3252519),(834,70622985924103462496388182473861021710),(835,14352044320389790793794),(836,1783483730447679532),(838,1842030525603495980),(839,3568500366793346693032449944603238202729480198),(840,12876304794493026664514),(844,13023973341918680359004),(845,3121461),(848,202326246514785),(849,8560320677882342178868),(854,3547447),(855,14942340130748496445506),(856,136901412184118),(863,3547457),(864,3252549),(865,8892375604548789968948),(866,963850593599782998),(869,1481746407194722384),(871,3514697),(874,14610298737421724516418),(875,7268863930842488119430),(876,136354073264332),(877,4612194980714644938793),(879,7564011834922329342097),(880,12282208403),(881,986392782737481870),(882,911232072313303401007386591279),(883,3514711),(884,4612194980717128065053),(885,420610109544294034534921802653665629536309),(888,4612122911576070422557),(891,1441221704109490231),(893,3514721),(894,106691504051670805503197209),(897,3416421),(898,3449189),(902,38388006967746293205008422),(905,3481959),(910,118211594469559),(917,3481969),(924,77380587377133459648823441),(925,14020088505352482988085),(929,9076626847213796245567),(930,77380587498732848208527522),(936,3383655),(942,10537312390),(947,1787965337627672580),(949,990895282853224595),(961,138546787393623),(964,14647012062339038109700),(969,1139540462862303411),(971,828762948495523990),(979,2213857015963387609108),(982,2213848007114865426452),(984,218257487503378),(985,7637821338011397398668),(1001,1396149973036507155),(1003,136349240836228),(1005,14093884496544365289527),(1018,13208440776058034995287),(1025,10330568524685056909337),(1030,68625127698899583332016240310006505542),(1032,986391683225854100),(1034,4169459609948045951024),(1040,125358352932996),(1042,2150158270771006118239077379776518),(1044,34156213174253781957345348),(1045,3383639),(1046,3383607),(1047,2287643992258225815572),(1048,3416445),(1050,1589839396126687324),(1051,4612077861835095908377),(1052,15237582624166085582910),(1053,1396149973036736534),(1054,3383679),(1055,3137917),(1056,3121521),(1057,38388006967749042118557776),(1058,61146779990770190921103793021832724496),(1059,31133049881308641494245398),(1060,1157562001754161216),(1063,136350247157824),(1064,4612235516959917588540),(1065,1157562001888608320),(1068,7932924204995788906641),(1069,968375087236694163),(1070,26296424243129542303227924),(1072,2629941),(1074,9335137989766461898914),(1075,26296534932603932728795161),(1081,1153060608666992819),(1082,38387564223370526038982704),(1083,262470492037476332793191841836),(1089,869298643609600052),(1090,3416373),(1096,2150158270771006118240176891420676),(1097,950363987329343654),(1098,38388006967746290789105712),(1100,139101174472756),(1101,986376289861664908),(1103,9445818439365111021713),(1104,1391681012522254396),(1105,14020097521897922011165),(1106,1711436586065436741),(1107,1445688469291941908),(1109,14020088513050473963612),(1112,4686035995257544884284),(1113,1135044003818864727),(1116,3449161),(1118,3137847),(1120,76171182117838041390874820),(1121,9445602263833815302289),(1125,14020088513050473570349),(1126,4612235510914415722556),(1129,11990861078954968186946),(1132,1441221704109449264),(1133,1396149973036736550),(1134,1139514621251829917),(1136,8117436690524915531916),(1137,1711437685778513980),(1138,4612172460519632535612),(1139,4169401060404111065148),(1140,4612235510912603635741),(1142,2398355985748044693524),(1143,193521630584924),(1147,136905304703072),(1149,9664708633),(1155,175933739245628),(1156,9445602261634255175837),(1157,1031445275376517253),(1158,4686035995257544867895),(1159,55314776489015142755049622),(1161,138555176222816),(1162,153941761531924),(1163,869299744127860893),(1166,1108003719927685255),(1167,124826092322162295106363431),(1169,13209264929289064030255),(1173,79173293711441),(1175,1157562001888608368),(1176,131957436039359),(1177,2576128492271345972481354520256516),(1178,279807395833728110513388732462),(1189,2398346971949840908308),(1190,2398355979149095649300),(1196,105559626539072),(1197,136895707930648),(1199,74357719601440902302318798),(1200,9445818464106941358256),(1202,15237506057473788264470),(1205,1085481871150940305),(1208,1117010917370028164),(1209,13208440776058035019846),(1210,14094708658021262041135),(1212,14499438108649850052614),(1213,34156213174254881670037540),(1214,633883637574137181230851162269),(1215,7895909108658213396501),(1216,20771337592410081520240228793716146205),(1217,14020088513050473963580),(1221,3210003715043230949396),(1225,8117414171977224265861),(1226,38388006967749041380261936),(1231,1052364497245899770231578312751),(1233,1612349146651090982),(1234,855780147206471825),(1235,936854837177491591),(1239,1153060609405583548),(1240,1612349146651205670),(1241,13577375657532561612848),(1242,828762948495474838),(1244,15089733919008555704326),(1245,77379554359465331444252834),(1246,1139516821281816738),(1249,1720444885033402430),(1252,1108003719927611415),(1253,14020097521898996146236),(1257,1720444884831576111),(1258,556765430383695264656238594625199506169885),(1260,1396146124343336982),(1267,168797668150216573936684183442075429158916),(1269,13135667103081949831245),(1270,120960709066900),(1271,1441221708136063035),(1276,1085494518219399313),(1279,77378373745326616365891759),(1280,1950128466028929083),(1281,1116978477883990077),(1284,139104865722574),(1286,136354073264205),(1289,85768417239068),(1291,126450683093079),(1293,14942434715138039316546),(1294,14610393321811267387458),(1302,792721505079361671),(1303,1008911878170796096),(1304,1603350193599430733),(1306,11437445232199360462895),(1307,15237506057473787895815),(1310,14020088513050138124341),(1311,1153060609606557853),(1312,279808000370424893023302664236),(1313,9445872513900143747292),(1316,1612350795918622799),(1317,4169459609949858037808),(1318,1589832798251614288),(1319,9335178527112722612397),(1320,120960977502356),(1325,9335174030110970650808),(1334,3800421130838347137049),(1335,1603340847884836900),(1336,563012082338471996),(1338,9224480049372071608498),(1341,1153060608667033757),(1343,1139548160517439645),(1344,67),(1347,2398355985748178911254),(1348,1108012516356276359),(1349,9335137996365948010660),(1350,1387141674270367764),(1352,1441220604597878813),(1353,1153045213624926365),(1355,11437553318590417354774),(1356,11437553318590417379350),(1357,93696436884977388666396697),(1359,1135039063399170237),(1361,8892253978219376779409),(1365,16711139352),(1366,7932955736241568268438),(1369,11807303351597028188180),(1380,71939646596776409890603142),(1381,1837528577592639554),(1382,2576128490155799620174094440783916),(1385,886453927976544622506294968326),(1387,1035951066040688711),(1394,4686022490505305563183),(1397,1585335794821365789),(1398,180326148710470),(1401,131957302001805),(1403,193520556679197),(1404,122113314206249757130063927),(1409,11363649242107861958661),(1412,123158187925568),(1413,1540287703248216083),(1417,34897455101275552221723189660698893114725278105644),(1421,38085074459999492914118722),(1422,1540287703248683030),(1424,16644751457),(1425,963856090687873052),(1426,15033639008),(1428,1657386790648406055),(1429,61147003104704680988997221355635703874),(1431,314468809722782156182425813036),(1432,1612349146651091027),(1433,16643702808),(1434,16710811672),(1435,704536),(1442,262460819745340580137078677510),(1444,2150098845719558013830939430526982),(1446,124825649622825273462874167),(1447,8744747577974843482260),(1449,14610298741270619193410),(1451,10367565622014466637846),(1452,11437373172956055117849),(1455,235852828254300),(1456,14093884498193834369086),(1466,1787965339640995863),(1468,9445602261634725052576),(1469,1328598175635881990),(1473,1720444884026400827),(1475,1711436585125765173),(1477,1657386792661942317),(1479,1823994134646636550),(1482,66498188942734347585355909),(1486,15101247574),(1488,141304224686144),(1489,14905446628856040955950),(1492,126458870415447),(1494,855785096552431751),(1495,13577312604387119996969),(1496,14905446628856175190060),(1499,106113677393948),(1502,262462633281657466569179332624),(1503,15385147558008749203492),(1510,105015642783906),(1514,11363649248705133297709),(1515,626464157218722869561577939092),(1518,136904230756376),(1519,1008906931979452512),(1521,16644841496),(1522,16644243497),(1523,13577375657532561162287),(1524,269902968640626434001976442908),(1527,136351724003460),(1529,74357793388417197140197542),(1532,16644177945),(1534,1117016417277452433),(1535,1261055728110739476),(1538,77380587539282836839481501),(1542,115465993148859566883962927),(1548,77380587593326032367927453),(1551,21104030004188964766217775932282191918),(1556,1044962114592628775),(1557,13208440776058035019863),(1558,14905419595711995224068),(1562,1603372184301789285),(1574,136354475270231),(1579,596757225156310956348273868950),(1580,633901772789642016570379354272),(1583,8560329707621518287023),(1586,1130507972356915350),(1591,6752283039184784113806),(1592,2576175536713327784476384212525102),(1597,122113314206249757130080309),(1599,1010196854899879905402200621122),(1600,1116978473857425461),(1601,1153045214430625949),(1609,37783470270965980770877486),(1615,136899398918168),(1617,1955580071587468197908),(1621,136902083346496),(1623,136354475475031),(1627,626455997559812842367019565201),(1631,8117414157133615865989),(1632,932349587208978577),(1636,123157516836918),(1637,136355548766289),(1638,1585335795895246877),(1639,126457864577158),(1640,314468810091717037657086746668),(1643,1720444884026351671),(1645,1441214007528095761),(1649,74357793388417197140459718),(1650,7121294481852439077007),(1653,9798992004),(1655,20771337599841348607198328976205774877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2728545 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b8411f84550861 0x1dcc20ec49117f2 0x7c4194443188be 0xd6421887bc83e3) (w 0x84c15e87648653 0x20142b188150cde 0x22e457642bd801e 0x161c38e8729073a)) (q (w 0x158c3de838707c2 0x202c082880509de 0xd6620884390faa 0x26c3b282e30b21) (w 0x30c06f8053150e 0x543ae83ab08b2 0xe1c1ea84911512 0x17e42398245066a))) (q (q (w 0x10e43ea880b020a 0x12d41a8881d0c76 0x173c194845f0ee6 0x5360a6871c8863) (w 0x4142fc83d5070d 0x12440a687d51016 0x17e41ac84310f7a 0x205c22f87730872)) (q (w 0x2074253881d0652 0xff435e414d88ba 0x61455643298dee 0x71c08182df038a) (w 0xf6c19683d10262 0x2b417984510992 0x1e043de80e70ba6 0x1f541fa86af0796)))) (q (q (q (w 0x31ba16fc00f1016 0x3c11f8233028e 0xb7c2a483ce86b3 0x100c1da8ccf0802) (w 0xf1216fc7bd0e3a 0xf6c045832d028e 0xd44410839b07da 0x2b417987d5096a)) (q (w 0x1852045c4030f02 0x2642f88101064a 0x22c1368549086a 0x16dc48e818b13da) (w 0x100c1ac82df000a 0x39c2e984b508a2 0x2b419487bd0e3a 0x202c3ea82f306a2))) (q (q (w 0x163c0881d0872 0x28741e8865501a5 0x63462b81c71436 0x1ef40738005050a) (w 0x2cdc22f80ad0652 0xbcc3ea880b08a2 0x160078781103a 0x1afc332864f0ab5)) (q (w 0x26612487b08117 0x75c069c8a70daa 0x114459b80ad095a 0x207417987d51016) (w 0x11dc3c08005102e 0x534239878108fa 0x2bc448400588ba 0xbd40858049095a))))) (q (q (q (q (w 0x2a43b386d48203 0xcb41ed84ad015e 0x2fe20a3c10105ea 0x100c0a3812f0266) (w 0x1ef42e980e708b2 0x202c22883850202 0x24ca080c4390faa 0xbd40858049015e)) (q (w 0x33ac0b283a6828f 0x39c62b82331512 0x51c3de818d0dc2 0x4042e78285070a) (w 0x3c21c87d51016 0x11d423d881d0203 0x1440d847f0f02 0x33ac13886d8829b))) (q (q (w 0x1c7454482dd0756 0x1b842e9843918ca 0x136a0b2c18d01ce 0x131c0b381d78506) (w 0x214429885330ffe 0x3c0b2832d179a 0xcc4256837c82cb 0x59440282bd0162)) (q (w 0x20742f381470f7a 0xbd43ea880b070a 0x1e040a688170872 0x206c23f847b08ea) (w 0x178a002c00508e6 0x12058c287047a 0x4841e8400588ba 0xa6a090c00f065a)))) (q (q (q (w 0x3c5e681c504aa 0x1402b8384829b 0x596191832a800b 0x3dc675802d03d1) (w 0x4cc042811b145a 0x18c11883230376 0x116c3fc402d801e 0x1622e80050237)) (q (w 0x33ac62f816d0345 0xa0c263815317e6 0x33aa0a9c18d0ba6 0x5041ff807700be) (w 0x244032801480ef 0x1de0a08bfd00ee 0x59e52185490945 0x7fa0bbc56302ed))) (q (q (w 0x3c1a380e7026a 0x69417f887683d3 0x2e2c19941ff951a 0x1a7441e872b19ae) (w 0x1344dc81ff0d2e 0x179c57284b70ac6 0x12b4253847b077e 0x232c0ef867283ff)) (q (w 0xe9441241df8a76 0x3c18e4271873e 0xaf622e8be48537 0xb7e11182ab13fd) (w 0x88c09a834906e9 0x3c3e3831b180a 0x129c256834e8647 0xc962b184c51052)))))) (q (q (q (q (q (w 0x202c1928a891009 0x23843ae84390faa 0x143e384730822 0x1ffc2d98531020a) (w 0xc6c2fc8af3102e 0xc8c14d8a3f14f6 0xa6e00287c708e6 0x54e0a9818d10b5)) (q (w 0xc8e3ae890b19d5 0x12b448e8a0d090d 0x10e43ea880b094e 0xd0c6608036864b) (w 0x1dac2488235005a 0xde00781350636 0x173c1ea82190db1 0x129c2568325090e))) (q (q (w 0xdc21687d51016 0x17e43fc847301ca 0x8662488135020a 0x1d746758b9513d9) (w 0x4d43b58219064b 0x2e843e384730636 0x86600287f90536 0x290c13685f102cd)) (q (w 0x3c5d088650476 0xfe155803e8537 0x186c46d814b1075 0x286c59586830ac6) (w 0x15a4595414b895a 0x1cbc20884ad0296 0x1f5440583fd0d56 0x205c26580ad0bf2)))) (q (q (q (w 0x26f4527414b8ff2 0x16fc12a8185038a 0xd1c07382db052e 0x1ef2195c00f0556) (w 0x11dc23e832b0296 0xa6c3fc82190f02 0x52e23980050f8e 0x25d40fa8b2903f9)) (q (w 0x1aac43b8acd0ad2 0xbac25687590e5e 0x1a7c132826302b6 0x1f54405841107fa) (w 0x91440b87ff015a 0x5340f0879282b7 0x6340c28519137a 0xd1c07382db052e))) (q (q (w 0x1ef42e982ab03c3 0x1f1c239800f02b6 0x1e0423b847d000a 0x1dcc15e814b0432) (w 0x7820a5c45d0ff2 0xbf20adc00f0ba6 0xff434f82631436 0x91405687d51016)) (q (w 0x7f644f8bf883c3 0x996007833f0686 0x14c3b281391349 0x99417187ad0186) (w 0x219419f80ad0686 0x1f1c2398245001e 0x9e2132c0051742 0xb8c14c82970486))))) (q (q (q (q (w 0xaac1a082df030a 0x2b413287bd0ba6 0x1dcc15e82190f02 0x52c432833f1742) (w 0x1422e87c708e6 0x52e22e881d001e 0x3dc3b589170255 0x4d404d832301be)) (q (w 0x3c21c85cf1512 0x1443c481948257 0x201409587ff00d6 0x1f1c239824503fe) (w 0x287425b8817000a 0x1f5423d8a1b0d06 0x1ae23f87811016 0x1ac3de82ab03d1))) (q (q (w 0x11fc3c080050f8e 0x52c31980571036 0x1ae22e87f90ee6 0x1e9c41782ff1599) (w 0x4ae0288789033e 0x287409a82d30f7a 0x202c00287c7095a 0x1e0423a847b0faa)) (q (w 0x4ac36a419588fe 0x32fc02f82028257 0x45a0cfc00f026a 0x2cc07b876b03ba) (w 0xb4a059c00f026a 0x4fc16541dd826a 0x8ec0ca413f862e 0x1fe440d80050f8e)))) (q (q (q (w 0x6562e78a88800b 0x4d4211806500d9 0x15c0024065801e 0x11743b9814b00d6) (w 0x1ef2002c45d103a 0x12035c13d0932 0x3394046400588b6 0x8a40a181250072)) (q (w 0x8bc1a04039801e 0xe12036c00f12fa 0x16002808d81da 0xcec0fa8b290d09) (w 0x191413182fd0ad2 0x3bc0268051018a 0x1cbc3ac869f0cca 0xff437f86f90d56))) (q (q (w 0x202c002841111de 0x205c12280ad0faa 0x1fe43b98781103a 0x52e37a88ee827b) (w 0x1ef4155815302b5 0x2d7c3a5413d827a 0x207440b80051146 0x1e043fc813d1036)) (q (w 0x335c0298844827b 0x1cbc3ac87151246 0x10441fe8a4b0d56 0x1f5440580050ac6) (w 0x205c1a8881d015a 0xcac0ad4153900a 0x1e040a987bd0556 0x56e09e87f90ee6))))))) (q (q (q (q (q (q (w 0x292452086e510ed 0x17ac29d87510e56 0x1bcc37c85a50bd2 0x23bc53888cd11ca) (w 0x143ea880b0822 0x206c40b8301100a 0x1e043fc813d02b6 0x40c2018130827b)) (q (w 0x39c1a382db08b2 0x54c3de82ab0ba6 0x1dcc3c08439091a 0xa7a081c13d0ff2) (w 0x2b400284111392 0x27c1d584390b9e 0x1e043fc8103102e 0x52a081c13d0ee6))) (q (q (w 0x206c18080ad0c96 0x1dcc00287810206 0x2fe2081c8170ff2 0x1dac19280e5006e) (w 0xde250831b026a 0x4bc06f805f0f65 0x17e11a813500f6 0x39c11782230299)) (q (w 0x4c615585d303ba 0xde08180370ee5 0x21dc5b0883f0835 0x14ec25384ad159a) (w 0x1466581231086 0x205c57287d51016 0x13da09ec8050bce 0xbb417f82f70002)))) (q (q (q (w 0x104447788cd0de6 0x2cc67540018bce 0x2059c19f01be 0x205c3ea880b000a) (w 0x206c09e84e30ee6 0x640e87f9006e 0x401bc1310f79 0x102c0f040018206)) (q (w 0x2b4417829f0676 0x4e407841038f02 0x14c5c7876505fa 0x1bfc37c8675133e) (w 0x13405687d51016 0x4e465b40f1848a 0x12e42098765113e 0x1aac1a88ba101e2))) (q (q (w 0x1f5440583fd0eb2 0x30c062800f015a 0x26ba078c7810206 0x282410e8459137a) (w 0x20bc43285510186 0x40e19683490686 0x2e8411d800501e2 0x10e43c080ad06a2)) (q (w 0x2e8408140f1801e 0x40e007843906a2 0x2072078c0f11039 0x1e04078881b029e) (w 0x110c1b840f1848a 0xaac0738347052e 0xd445d08131801e 0x174086413d8476))))) (q (q (q (q (w 0x19d420584130d0e 0x1d3446684a7095a 0x207418088a30bce 0x71c3ea880b000a) (w 0x61467581c50032 0xb6c14b825704aa 0xaac073803f068e 0x1ef409e881b001e)) (q (w 0x2b43fc880501e2 0x6600087730f02 0x168410880790851 0x6242ba842f12c2) (w 0x26f40fe403f850a 0x4c43de8103007e 0x3c11d83511742 0x643b98781015a))) (q (q (w 0xaac0d0403f8002 0x1d343278a8d0f7a 0xfc40d83011146 0x1e040568019103a) (w 0x411d87f90ee6 0x6418e80008033 0x2284546403f801e 0x39e5ba882e80bb)) (q (w 0x1b8c24780730165 0x17e09a805f002a 0x19624f80650165 0x19402f832d01cd) (w 0x2ca02fc7d517f2 0x1a22059c015091e 0x201457282ff00be 0x20742f3805d05da)))) (q (q (q (w 0x143b980010032 0x17e405803f1036 0x27e41d880650165 0x643b9806597f2) (w 0x1a2202fc05f0002 0x2872059c2ed05fe 0x18fc05988cd0816 0x2ce2f38ae5009a)) (q (w 0x1405980651009 0x2a440e87d51016 0x1fe43b9805f015e 0x6401f881b0002) (w 0x31ea000c019006e 0x31402886451762 0x104414f848b009a 0x6647786ff0d7e))) (q (q (w 0xcd454c80c90781 0x1afc35680af103a 0x205c00c88ef0dfe 0x202c3ea87f90f8e) (w 0x660008773000a 0x7bc166809709ed 0xd34084835b053e 0xde17980ad06ae)) (q (w 0x3c250802d10b1 0x206c17a88e2807f 0x23bc37a8831007e 0x143e387f9102e) (w 0xdc3c08bf9103a 0x1bfc35f864f0cea 0x1f1c40b841111de 0x1440587d50ff2)))))) (q (q (q (q (q (w 0x1dcc00080190f7a 0x202c194881c8033 0x2b43e382f30faa 0x334201fc7730f02) (w 0x1bfc1a6835715ee 0x198c33288850d7a 0x19c202fc2f30cba 0x1442208249012e)) (q (w 0xbcc02f80ef006a 0x14228881d015a 0xfc3e387d51016 0x1fe43b980010f02) (w 0x206c248849a806b 0x207400282c5007f 0x10743de405f8f8e 0x129c205810080cb))) (q (q (w 0x206c17a85e7119a 0x1fe43e3800500ca 0x6401a881d00be 0x116c5f287730002) (w 0x1600781c48003 0x242200cc00f0685 0x3c46e4035801e 0x19600783a280bf)) (q (w 0x220a04bc00f0dad 0x3c18340b3801e 0x39e00788c2818b 0x26f2078c00f1375) (w 0x3c1e44101801e 0x42600787448207 0x2f32098c00f0939 0x3c39c413d801e)))) (q (q (q (w 0x536007890e8297 0x2f5a0a9c00f1831 0x3c1a2415b801e 0x21600780848343) (w 0x85a0e2c00f18b1 0x3c10041c7801e 0x78600781f283bb 0x572092c00f0249)) (q (w 0x3c278415d801e 0x7be007823683d3 0x9ba0b7c00f02dd 0x3c02141f3801e) (w 0x7d600783f08087 0xb020fec00f0529 0x3c0d94201801e 0x30600780c08367))) (q (q (w 0x2de2007c00f04bd 0x20a2c631028a 0x8d40d44001811a 0x80e00c8372811b) (w 0x80a10bc2ed06d5 0x80e01a8135045e 0xde3278675006d 0x210cc30104b1)) (q (w 0x324c39d400188ba 0x1c3c3a68a351492 0x192c32785a50d4a 0xbd4122819100ba) (w 0x13541db88428323 0x7d210ec5630a66 0x11a2036c14300da 0x12120fac001096a))))) (q (q (q (q (w 0x12c4566422995da 0x12040db885d0a76 0x8de2f380ad08f2 0x24c42bf820f0af9) (w 0x83e1b1895f19c6 0x8da124c1af17f1 0x11c42cb42378602 0x130410782490b66)) (q (w 0x92614184c70002 0x64062812d00dd 0x1be08a8119022e 0x15e40028b4f06b9) (w 0x1b641d78081080a 0x3dc07c80fb19d6 0x111412484bd00de 0xa0c00d88c10896))) (q (q (w 0x6e03584c70136 0x17d400c812d0009 0x10ac23880fb027e 0x108421d8c830db2) (w 0x1be0d784c107ca 0x35c03b80730dc5 0x4440e340778ed6 0x49403b83650072)) (q (w 0x2fe411a806f097a 0x206c11b878108e6 0x20740fa87f900d6 0x43f48773102e) (w 0x7d442787d51016 0xfa440640398f8e 0x1be1d085630ea2 0x1de36a809909ad)))) (q (q (q (w 0x1a5c36382290902 0xe8423584b100de 0x1fa440587d5100a 0x182040c81d0002) (w 0x522030c09b031a 0x18404040d7803e 0x1fe4035881b068e 0x15e402140618556)) (q (w 0x6345f984fb0376 0x10e26382830ba2 0x205c0fa80610ee5 0x2e1c60681d080c3) (w 0x1c0439287571306 0x11ac25887130e82 0x179c61584c500de 0x1a6c4e540818a66))) (q (q (w 0x6a207bc30109ae 0xbc015811f06ce 0x1e04036875d089e 0xa5c1218bef01ee) (w 0xd1c1c482991126 0xaac035881b102e 0x17443ff881d0ee6 0x204402802b831a)) (q (w 0xaac42780610ffe 0x1ac40d80390f7a 0x202c3ea81f50ff2 0x11cc3f4881d102e) (w 0x3132017c0010f8e 0xe600087e900d6 0xf841ec86cb15d9 0xbe5f2802e80c3)))))))) (q (q (q (q (q (q (q (w 0x193c0d281df10ed 0x2fba036c4090e9a 0x8bc0a680051326 0xd1c15580c506de) (w 0xf741ec88288103 0x3e645e89c281ef 0x1a4424140fb96b2 0xe84030846b0962)) (q (w 0x1fa440587d50956 0xf8407b41118ac6 0x11c088880481ef 0x207400087e91036) (w 0x11ac03b84848223 0x5c425583a100c2 0x202c3ea88050ac6 0x1dcc00087e905ea))) (q (q (w 0x1dc43081b480c3 0x70a03bc6af090a 0x161c1de8561073a 0x11c42dd820f0506) (w 0x6bc5fe85d10016 0x2a6c02b87650f7a 0x1ab445c872b19b6 0x1d2409b8c830d7e)) (q (w 0x28f43c0874d0e8e 0xf841ee848107b2 0x12ac3fc807707aa 0x11cc40587d508d6) (w 0x17e431a85e7102e 0x1fa440e82f506a2 0x44403087730002 0x12c440b881d005e)))) (q (q (q (w 0x2e00087e9103a 0x207440d80390f8d 0x2b406981b4805f 0x5b42b840398d5e) (w 0x38c5f7875d0732 0x1840b281a080c3 0x1d9401c878100c3 0xbc0fb87bd00a6)) (q (w 0x201440b87730962 0x43f4881b008e 0x1de3ea880b103a 0xdf45f388390e49) (w 0xb945d1854707a2 0x1abc5f2807705e2 0x12c4017880b0faa 0x206c0238805102e))) (q (q (w 0x1ffc40e80010fd2 0x1c941ef83cc80ef 0x103438a87510d9e 0x31c5bd818081a7) (w 0x1f543c088470196 0x4463b980010fd2 0x444056833711d9 0x7dc3de80610f02)) (q (w 0x11c40280530eca 0x43f48773102e 0x16b402b80611902 0x1dc06984ed09ce) (w 0x1ef41d085630ffe 0xbc029876503ee 0x207440d8047100a 0x43f48773102e))))) (q (q (q (q (w 0x184028815880c3 0x20143b9880b0faa 0x43f4881b008e 0x12bc017881d102e) (w 0xbe00087e9103a 0x10c3de824d0f61 0x1f1c3f487d50096 0x19943568001100a)) (q (w 0xefc3ff86810e9a 0x12c440587d50daa 0x18600087e9103a 0x38425d807b011d) (w 0xd1c155802b06ee 0x4ac3de402b846a 0x213c02987650056 0x12ac3fc87c70db6))) (q (q (w 0x2074258880b0faa 0x132c00087e90ee6 0x2014030802f102e 0xbc2f385ff0ee6) (w 0x10a030c00b103a 0x186c5ac87bd00ae 0x103429c87c70b0e 0x43f4881d102e)) (q (w 0x1d24395874d0d5a 0x1ffc40e85e70bfe 0x1ef44bc805c80ef 0x87c427802b0d2a) (w 0x14c0e68765009a 0xf8c606899509a6 0x103403b84cb071a 0x1f1c3ea80610a72)))) (q (q (q (w 0x1d0441e8773100a 0x1d2439587470e0a 0x17fc3a584ab0ff2 0x2c40e802f0bce) (w 0xae00087e9102e 0x33419d80f901b1 0x33ac3de8033048a 0x43f4809b0086)) (q (w 0x205c40e8569100a 0x1a0424b876b00ae 0x2cbc36a87f9109e 0x202c3ea84b10956) (w 0x43e3881d0fd2 0x15a407d40438ffe 0xbb42588b2f159a 0xb8c021406185fe))) (q (q (w 0xc043c082ff05da 0x10e015802f0ee6 0x20f4258872b1625 0x14cc45587410e92) (w 0x1fa440587d50086 0x20742f388170016 0xac17f82ed0002 0x50c00d4043805e)) (q (w 0x20141808781092e 0x207425587f900ae 0xbc3b980010fd2 0x14c2698bbc8037) (w 0x1ffc1c68995181a 0x20f4382872b0036 0x17ec3a087470e92 0x202c0218539081a)))))) (q (q (q (q (q (w 0x20742f388170016 0xbfc17687730f8e 0x207200dc02f0056 0x43f4801b095e) (w 0x9840cd89b28037 0x1ef414b82ab02ae 0x16b40bc832d03f6 0x268c5b080c3019a)) (q (w 0x25943958b0b0fea 0x20ac3a8883d146e 0x1d343a087490c9e 0x179c40587d50bfe) (w 0x12c425783a10ac6 0x210a015c0010fd2 0x2b94030836b081a 0xbb425884af0bce))) (q (q (w 0x7ac02b80808087 0x1de25587f9092e 0x5d41b5840d02ed 0x1dca03dc5e710ee) (w 0x1ec00087e900ee 0xbfc3c080430f7a 0x213c015830105da 0x1f5425584af0962)) (q (w 0x1dcc00087e91016 0xbc005801b0f8e 0xb8200dc817103a 0x12c440587d50d5e) (w 0x205c471874d0d7e 0x207400087e905ea 0xf8c02c80868057 0xa0c4ca87ff0426)))) (q (q (q (w 0xf9416e85bb041e 0x22c3c086e11526 0x17e41a88635031a 0x1ab454d87bd0ba2) (w 0x1bec47787f90276 0x1afc66d87650e96 0x1fa417a88e30e9a 0x103429c881d0002)) (q (w 0x14e42068baf102e 0x1d2439588170056 0x12bc17a881d11c6 0xae00087e9103a) (w 0x16b40cc81d31689 0x1bc5c18a371346 0xac40285630fea 0x193c1a888171016))) (q (q (w 0x7b43a4872b0ea2 0x1ef435f8741107a 0x238c3a686ad1536 0x1dcc01782f50016) (w 0x43f4801b103a 0x6e00084688017 0x2d4a015c4c703ad 0x10e063802f8f62)) (q (w 0x3ba03bc84708fa 0xefc02689b9048e 0x2c7203dc4a50952 0x20621984890c92) (w 0x6440de86c915d9 0x2c6c377853912f2 0xbd406680810966 0x11a2040c3a102fe))))) (q (q (q (q (w 0x1f1c000808780d6 0x10940d782d48117 0x14c45fc832d08e6 0xc040db885d00ba) (w 0x20742f38781015a 0x5ec11d86311036 0x43f488050ee6 0x354089408f8016)) (q (w 0x2c318808f092e 0x51402b82aa811f 0x1dcc0058bf90482 0x1fe4427808f0f7a) (w 0x22e04587c703ea 0x168a047c0d517f1 0x6dc5fc8531084a 0x23a06ac7730016))) (q (q (w 0x18c406a8781092e 0x8ec2f387730f7a 0x11c40d82850016 0x2074000800b0fd2) (w 0x15c184404797ca 0x213c3188047068e 0x2c04581f50ff2 0x7e2023c7730f8e)) (q (w 0x1dcc005801b092a 0xd34677408b9036 0x12bc25888e303da 0x196c41e883105ea) (w 0x2b40d286630d7a 0x1f5440e865d110a 0x43f487811016 0x23e023808b0ee6)))) (q (q (q (w 0x1204094864d0219 0xbd425784b10daa 0x1ec40488059103a 0x31c09d8425047e) (w 0x23c02980ef0eca 0x6c005880b0faa 0x43f48781015a 0x166023808b0ee6)) (q (w 0x1ef406680491039 0x22c3b980010fd2 0x73c3464047808e 0x5cc4f7835b1596) (w 0x20f435e88e30bfa 0x197432d86631062 0x78c193408b8bce 0xb7444d88110bea))) (q (q (w 0x25ac5f7814c811f 0x2fe41bd842507e6 0x4dc0058773008e 0x17f2005c01b00b2) (w 0x6e2f388e317d2 0x124a005cbe50015 0x4590404785ea 0x80c11180c480b3)) (q (w 0x8bc0024035806a 0xddc11181008123 0x2efc36440c586e6 0x16415f800a81ab) (w 0x1660c582968017 0x1ae40d806b0f8d 0x1c26d822f0ab9 0x179c10c8b2281b3))))))) (q (q (q (q (q (q (w 0x1fe000807f033a 0xa070c05307cd 0x3e600580010956 0x12ac07dc0530ee9) (w 0x43625587608203 0xa088c75f0ed2 0x40600580010202 0x384080807f01f5)) (q (w 0x4e403fc0010222 0x1efc066884681c3 0x12ac3ba88070f96 0x7dc3db40fb9426) (w 0x1ff43e187f10203 0xc07d83e70fee 0x44e005800d0002 0x1f044bf810b0f69))) (q (q (w 0x67407d843d0fda 0x3ee005800d0002 0x1edc48980ad037d 0x1fdc3fe87c30efa) (w 0x38408980fb07ce 0x1afc01b40e18016 0xde03b84b90dfe 0x204c40c87cb0822)) (q (w 0x12ac3ba88070fb2 0x1fc0068a130272 0x1de00580010006 0x1f0c07dc0570125) (w 0x1dc1f381390217 0x1fc00580010006 0x104410c407781c2 0x12ac2f387e70ef6)))) (q (q (q (w 0x15c0588800822b 0x20643e587850dd2 0x4e431c81150eea 0x173403f8001033a) (w 0x38603b800b01c2 0x2e3c02b801f1859 0x16c0ef80c70196 0x1f0c423817109a2)) (q (w 0x179c1d083010272 0x1df448980ad0ac6 0x1fc43e887f30fba 0x3841f387f70ffa) (w 0x34000807f00ee 0x4543f5401f8016 0x4255805b8fda 0x2c232801e80ef))) (q (q (w 0xa4c19680c4803f 0x188c0bd80cd105e 0x2b400f81130f7e 0x3e44038a130eea) (w 0x2c0008003001a 0x52c02a80c480ff 0x15631182ad068e 0x1fc02a80370f95)) (q (w 0x1f6440988190822 0x284c07c8775100e 0x4001801f001a 0x3345ab40378016) (w 0x154005407f9006 0x158c03f87b70216 0x1fc41f387f70742 0x400187fd001a))))) (q (q (q (q (w 0xc6400c40558016 0x31614980c501ce 0x7c01b80550ef9 0x23bc2d286fc803f) (w 0x11fc41b841104b2 0x201c3ec88190602 0x284c03b819d0eea 0x34000801f00b6)) (q (w 0x26413340378016 0x1b5433e804b01ae 0x232c4e584811596 0x196c34b85ff0bfa) (w 0x2b4156806f0e82 0xc0425884af0bce 0x16b45bd8ad28097 0x31c06580d300ae))) (q (q (w 0x211c01c86eb09ae 0x1fc3db804b0f86 0xe842b187f30fa2 0x1fc418084b1095e) (w 0x1f743be8913001a 0xdc1f387f70ffa 0x7e0058001003e 0x7e00f84650015)) (q (w 0x1ea01bc6fd15d5 0x118400540398086 0x2d8200fc01f0087 0x12e2b1883d169a) (w 0x15600684670ee1 0xd2001c0030fd5 0x4d40e2405b8526 0x244c424831b0942)))) (q (q (q (w 0xd203bc0030956 0x2c24149807710a6 0x4005801f0006 0x1ee0068ba880ef) (w 0xc5ee805700ed 0x285a03bc0010016 0x24c080407f801a 0x422049c07b0956)) (q (w 0x68a04cc22500be 0x128404c81a90bc2 0x132c17881b88133 0xb9c4178ca31296) (w 0x21402f8005014a 0x9142508213044a 0x68a02fc133019a 0x26402f81a90bba))) (q (q (w 0x1440298111005a 0x29b40bc8813003a 0x1ec1d080930942 0x7c000800300ee) (w 0xc04987bf0016 0x17e03b80010016 0x3bc47789eb13cd 0x34432d86f30e02)) (q (w 0x266262804d00a2 0x14c088802d0341 0x129425480990186 0x2c001827f003e) (w 0x1d74042402d8002 0x3d408881850316 0x200411e84a100a6 0x1f64409801d005a)))))) (q (q (q (q (q (w 0x17c14380930942 0x4001807700f6 0x24c3fe800b003e 0x4005800300ee) (w 0x43c18002805b 0xb6016800b1226 0xf9c005895b0005 0x15c000802d00bf)) (q (w 0xa016c00100be 0x2c0168001051e 0x172016c00b08c2 0x12b40ff806d042e) (w 0x10440918563094e 0x35202ec5e715ca 0xdac0a4802105da 0x210c33d86c10a76))) (q (q (w 0x7fc50d8a1d04e2 0x48c08384a7095a 0x2bc2f38ae50822 0x1f8c3e687ed00ba) (w 0x2c00687e1005a 0xe64018405d8002 0x1b12018c0bb02da 0x1b8401880dd00b2)) (q (w 0x41c3ef823d068e 0x1f3401685f9003e 0x343f082bb0fc6 0x1ed43f680010016) (w 0x1f7400087c100ba 0x62c1c440318002 0x67a02cc6e119d6 0x1fc2014c2350052)))) (q (q (q (w 0x2c02ec00d0956 0xa402c405f8062 0x8445288d28053 0x158c2f383cd0b0e) (w 0x1d0425884af0742 0x17fa010c7250d8e 0x842068061090a 0xe842f3804b0e82)) (q (w 0x8202cc4b1095e 0xa40378111082a 0x1f0c14980590f6e 0x17c25587d10fe6) (w 0x7c082800b0002 0x6aa010c02d0062 0x7408882350bb6 0x5e402980350526))) (q (q (w 0xa4c06683a109d6 0x60c000824512b2 0xc4005801f0042 0xa4029811080b3) (w 0xa4c00f80010f7e 0x256402c80210016 0x28402d40298062 0x7c01080290f86)) (q (w 0x173405840218016 0x41c31c87b50fbe 0xd4401685f9012a 0x343f087e30f9a) (w 0x843f680010016 0x38c67540298002 0x1660c1800a8063 0x16e0c988410d41))))) (q (q (q (q (w 0x29c402d8a810071 0xa401682f506a2 0x1ad457c40298042 0x2bc0548b4d0c8a) (w 0x262c433817f0aca 0x1f4417a80950102 0x343f883a10fe6 0x1bc3a0801a8073)) (q (w 0xa1c3fe84af0962 0x7c08280390f6e 0x1f44016802105ea 0x1fc400087dd0fe6) (w 0x7e005800d0052 0x18fc017832f0d11 0xa340e480af0152 0x914066898b009a))) (q (q (w 0x427a402185ea 0x7e02b801f0fee 0xf9c005895b0cf1 0x12200fc001003e) (w 0x118400f4029819a 0x5743bd401f8016 0x1f743da8245029e 0xaec2f184610b9a)) (q (w 0xc3e087ed0c5a 0x2c00f822b0002 0x51c23d82c4805b 0x11c48a8120805f) (w 0x11ec23a86af07b6 0xe6256802f05ea 0x129c205864f0625 0x192c466874d0d6e)))) (q (q (q (w 0x12b417a803911c6 0x11d423740398bce 0xe405484ad08f6 0xbc3da85cd050e) (w 0x1f8c0058003005a 0x11ba023c0010f9a 0x11c46684a70816 0xbd425680390152)) (q (w 0x1ed414385cd0bce 0x1f8c001802d005e 0xa8c00580010f9a 0x43f680010016) (w 0xbe086802d80ae 0x244c3e181390189 0x2c029802f0956 0x43c016402f805a))) (q (q (w 0x173414385e28073 0x126149815c808f 0x16e30f862d0f91 0xba02fc0cd105d) (w 0xbe005801f00b6 0x8ec149801d000d 0x1f2c005801f0456 0xbe0058461005e)) (q (w 0xc041bc84ab176d 0x1243be405b85c6 0x16c4c580ad0956 0xa4c00f823b005a) (w 0x11c0168cc90016 0x28bc005801f0456 0x1e1202dc02f005a 0x7c3df88370092))))))))) (q (q (q (q (q (q (q (q (w 0x11c3e5802d0016 0xbc005801f0456 0x2564016402f80b6 0x2c017862d0f86) (w 0xbe0058461003e 0x1d84489830f07dd 0x211c02980290efa 0x343f880cd003e)) (q (w 0x2c017802d0956 0x33c58188008093 0xc3c559828902ce 0x20b441586bd044e) (w 0x196c3318153110a 0x3bc250805f0cba 0x8ac40f88130f0a 0x1644238245003e))) (q (q (w 0x2c017802d019a 0x290c2dd8a8a80b7 0x2f545a6869680bf 0x219c5d8805f1002) (w 0x19143918ba30722 0xa3402684a91372 0x743fe87850942 0x8ac2c1881f1026)) (q (w 0xe84122800b003e 0xbc01680cd108e 0x2a0402d80a9015e 0x82026c04900b2) (w 0x201c40987fd0742 0x3401680219502 0x124026802f0016 0x12401c87be8093)))) (q (q (q (w 0x126255802c8073 0x8ac02380430071 0x43a01cc00b003e 0x187c31588b30052) (w 0x2c016801f0072 0x843df4029805e 0x160c0068029125e 0x2c01c862b005e)) (q (w 0x22ca010c02d003e 0xb400f80390c3e 0x12c404540298016 0x23c1f7404381de) (w 0xd4402987610266 0x10c05288470efa 0x10e17a87d10fe6 0x48442883e11161))) (q (q (w 0x1443d886450daa 0xbd42f384af0962 0x10c06180c70196 0x17402487d10fe6) (w 0x7c01c862b0c3e 0x8414385cd005a 0xa6014802f0016 0xa1c115807511f5)) (q (w 0x7c0148021003a 0x11843f8401f8016 0x7e02b801e8043 0x153403185ab0b35) (w 0x19e2014c1bb0472 0x2aac000801f0956 0x7c1d9801f0016 0x2a041fe40018016))))) (q (q (q (q (w 0x7e11180908017 0x286a016c19519d5 0x11ec63f402f95ee 0x10e27287da8073) (w 0x11e40886df0029 0x29fa024c0db016d 0x2c92026c0010642 0x41fd405988c6)) (q (w 0xa841618597000a 0x173c263825d04e6 0xfac06c405b8002 0x131c141802b0572) (w 0x4157803b00bb 0x1b6226827a80c3 0x94c236860714e9 0x4036861480df))) (q (q (w 0x1be000806e80db 0x41138187084d 0x65c334820c80eb 0x412782a501d2) (w 0x10e41cc802c80ef 0x88c0c381a8805b 0x9442df8a4f000a 0x401d889904b6)) (q (w 0x20622e881a80f7 0x1bec2538af708dd 0xd5c19486bd014e 0x134036878105c6) (w 0x2a2c2dd85c3095a 0xcd42a4826d054e 0xec40587c7102e 0x1ef440e80011502)))) (q (q (q (w 0x9ea026c07708ba 0x42dc85b30752 0x11f406489e680db 0xca447385930156) (w 0x129c036808585c6 0x202c2e788050ac6 0x14b43c08335095a 0x2934477406d8002)) (q (w 0x115c43984730a62 0x22e000841104f6 0x11241fe85d702c1 0x104404580a50896) (w 0x20142b184a7010a 0x1e0419a84ad1016 0x160c25a863b0a5a 0x11743de87c7009a))) (q (q (w 0xec03b8a81070a 0xb2042c0010102 0xa0c01582b900de 0x18ec0368085098e) (w 0x1ef4540803b0872 0x1f1c2c184b500ee 0x11740408385009a 0x13622e881d0002)) (q (w 0x2fc3eb844900f5 0x11b422e82af04fa 0x134000803b1132 0x15c22e811b0102) (w 0x20c5f2404d870a 0x1be2e7836080db 0xec312826d00bd 0x2fbc4da405f8002)))))) (q (q (q (q (q (w 0xd5409d86690206 0x1d943de824f054a 0x205c402805303ee 0x17e000849500be) (w 0x25c023807d02b5 0x409d84950642 0x1f5c25e808880ef 0x125401d846d08ae)) (q (w 0x2b2203dc0010276 0x8940278561145a 0xb8c08185930312 0xec03b807100f6) (w 0xae400987bd0136 0x4ec26382830bee 0x1cc19e404f8002 0x2d44a680710fae))) (q (q (w 0xec02780a5017a 0x131c14185f70136 0xcd402987650276 0x33400080130f7a) (w 0x1fe402f80130f7a 0x1fa404187730956 0x2074000881b009a 0x206c043806d0f8e)) (q (w 0x3d2009c04d0106 0x1b0a027ca6d02f2 0x12ac001405f8896 0x207c0098913009a) (w 0x8f40088a5a80db 0x20c64f40718002 0x1ce009804d0006 0x27408182070181)))) (q (q (q (w 0xec2e6824f06aa 0x1de000823d0022 0x7dc3e188990d45 0x12ac3fb87f10f6e) (w 0x8f403882d700ee 0x1cc006803b0022 0x4c230804d0006 0x5ba038c00100da)) (q (w 0x19a45ef82cf0696 0x1edc2e6824f0552 0x1c425587f102f6 0x1340018073001a) (w 0x4036801308c2 0x4411e804e80e3 0x41d0817b0076 0xb5c03b87be80f7))) (q (q (w 0x15c0008011047a 0x1b4039807100f6 0x201c009804d0006 0x4e009800d00e2) (w 0xf9a026c4ab1665 0x7ba026c04d17c6 0x12ac02c406d8002 0xfe426e40598cd6)) (q (w 0x4c2fc82830056 0x2072038c0010076 0xe642b84073809a 0xa4002807519d6) (w 0x2f405185050266 0xa6000826d0076 0x1d612980b504e9 0x9e00082af004d))))) (q (q (q (q (w 0x1cc02d802917f1 0xcd431b88e90f02 0x4c2f385f906a2 0x8ec00340298ff2) (w 0xa43e382af00b7 0x2074000803b04da 0x28041be4029902e 0x2d8429c84a70eb6)) (q (w 0x202c4028177112a 0x1de20884ad0bce 0x131c141802d0571 0x7643c080a300ee) (w 0xa40098a81066a 0xb640e80010ff2 0x2d842c384a700d1 0x20745408563095a))) (q (q (w 0x20c441e872b01d6 0x2bac37a86f30df2 0x1843c0880508fe 0x104401687c7004e) (w 0x17e43fc80290b06 0x4405803b0026 0x32ba014c7e908b6 0xb6039802901da)) (q (w 0x16a030c00100e9 0x401d82af04da 0xb8c408849a80d3 0x157c09b86b506ae) (w 0x405e80cd066a 0xcd440e4075903a 0x1d4501831480ef 0x4c1d08075819a)))) (q (q (q (w 0xb403b80730052 0x9ec2dc84fe80f7 0x1e043eb80bd031e 0xe7417182fb08da) (w 0x406680750702 0x131c015809b0a62 0x9b403b807b100a 0x1cc014803b0026)) (q (w 0x2072016c001005a 0x205c014807303ee 0x68a03ac805005a 0x11b40ed81d5031e) (w 0x1c415c83eb0aba 0x1d426382830056 0xb401d80130bf2 0x2345fc402b8002))) (q (q (w 0x29b40bc8001055e 0x172016c8050742 0xec15780130bf2 0x1f1c034802d0002) (w 0x1cc01d80290056 0xa603980570002 0x42e980b90091 0x62c15280f48057)) (q (w 0xac590402d8002 0xf9a024c0290f7a 0x1263b9804908c6 0x1f5c03381dd0759) (w 0xa941aa80610cd2 0xa43de824f0076 0xa602480570002 0x11740144049966a))))))) (q (q (q (q (q (q (w 0x19e3d88a1c80bb 0x20b437d87d304d6 0xd5c034c6b50d7a 0x4c3f187ed066a) (w 0xe4c54f84da80e3 0x4c2fc852907ee 0xb8c03840758002 0xec008823d0d46)) (q (w 0x11843ee87b51502 0x4024805d0052 0x80202ec04900ae 0x1c618280b30446) (w 0x1f0416b8ceb0d46 0x1174008823d00c2 0x15c00080290076 0xa2024c04900ba))) (q (q (w 0x1243ba805d89b2 0xc5203bc02908ca 0x33419a84ab15ae 0xc2c113820080f7) (w 0x1bc203ec00100ca 0x1c109823f1256 0x4c3fe807d0f0a 0x18467584610d46)) (q (w 0x4411e82d70076 0x241a03ec0010052 0x3bc33180070d7a 0x1ec03e8075014a) (w 0xb8c024800d019a 0xec351846100ee 0x40148011047a 0xae42618036800f)))) (q (q (q (w 0x2f422584110eee 0x12ac03e80750f76 0x1dc00387b90f6e 0x4411e86a308c2) (w 0x12454080130076 0x1e0008029001a 0x12201bc17b0fe1 0x118401b405d80ba)) (q (w 0xa4006805d0956 0xa201bc0070092 0xe3a02ec0371556 0xdc0038029001a) (w 0x122003c04900ba 0xa400380378d62 0xa44ad8048800f 0x1741d0804e80bb))) (q (q (w 0xec11e80110092 0xa403f80010052 0x5ec02e404f8092 0x3450b804f0092) (w 0xa2027c0490052 0x1c43e1405d8766 0x1a8c16b846119d6 0xec008823d00c2)) (q (w 0x172038c0010052 0x13c038804902f6 0x340278021000e 0x1e01480370052) (w 0x33aa010c11d0051 0x19a401d8061005a 0x401482a9049e 0x8602b8020805b))))) (q (q (q (q (w 0xb6014823d0059 0x4f2010c0070042 0x2f7c167839500be 0x19a42e6851108c2) (w 0x1c01482a9049e 0x27201bc0010042 0x1dc43ba8895065a 0x1d0a01dc001001a)) (q (w 0x15c01d404982f2 0x93c33488f70436 0x119401080370552 0x1c01680130052) (w 0xa40108cab0002 0x11845ef81f28027 0x93c33485cd0026 0xa400380210552))) (q (q (w 0x412d40078002 0x8600082748027 0x8b2014c00104ed 0x4182402d8002) (w 0xee0008310806f 0x2f2027c00104f9 0x405a405d8002 0x18600080be80bf)) (q (w 0x93a038c00102bd 0x412840758002 0x1ee000889880ef 0xe5203ec0010705) (w 0x4032407f8002 0x20600083ba80cb 0xf1a042c0010165 0x408140878002)))) (q (q (q (w 0x22e00084188113 0x111a046c001087d 0x4098408f8002 0x10600080408123) (w 0x142a049c0010569 0x428740958002 0x266000837e812f 0x14b204dc0010a55)) (q (w 0x42c7409d8002 0x28e00085a68143 0x10da054c0010b91 0x432340ad8002) (w 0x2c60008290815f 0x542059c00103c1 0x42ef40b58002 0x2e600082a8816f))) (q (q (w 0x82a05dc00103d1 0x416440bd8002 0x460008010817f 0x5a2060c001055d) (w 0x415240c58002 0x3260008162818f 0xc7a065c001081d 0x401140cf8002)) (q (w 0x34600080e88047 0x3a06ac0010365 0x4022400f8002 0x116060806c8003) (w 0x2a5a036c0bd0051 0xba4168866d01e6 0x35e43b83bf0496 0x1f206cc9131035)))))) (q (q (q (q (q (w 0x7c206dc2e302aa 0x14c11040e1895a 0x179c0e086430d26 0x38607089c281c7) (w 0x11a073c26b06bd 0x30c3b2806f0266 0x1bec07389d9042a 0x3843ad87590d5a)) (q (w 0x72c17180e3100a 0x10e446c835713de 0x23a43c0805d1016 0x1c2f383350ffe) (w 0x11e19a880b00d2 0x1ab43e98975083d 0xcd41ab88d90396 0x2c01184ce80d3))) (q (q (w 0x274c4ba85a50d56 0x19ec38c81270a8a 0x1bfc385802f15ee 0xd5c46c81cb00d2) (w 0x24cc4ec4023866a 0xbc57b80ab024e 0x1d6435686fb0016 0xfc3c080230eb6)) (q (w 0x11c40b87ff1016 0x1c19a835711b2 0x1bec57b80668047 0xbc01f8780805f) (w 0x1ad435e882d0fa6 0x205c19a80470046 0x15c54087bd1016 0xba011c7e9166e)))) (q (q (q (w 0x1f1a005c00b014e 0x33aa011c7f90046 0x33aa017c0af0126 0x8201fc05f00c2) (w 0x1fa023c061018a 0x11c4b88ceb00be 0x1dcc02b80c701a2 0xae03a85d30056)) (q (w 0x22401740238046 0x4f414b81850316 0xbe0638075019e 0x812011c0230fd1) (w 0x1a64073405f866a 0x79417482f90072 0x179c29988510412 0x17c3c0809d1036))) (q (q (w 0xcd459b8411095a 0x18ec3de880b0ffe 0x1c0118a810b06 0x1fa401587c70ff2) (w 0x4d400c836e8047 0x3240d4402b817a 0x32a01cc0c1045e 0x17e03d823b0c4e)) (q (w 0xaa033c0c5009d 0x80c06486330476 0x33ac03080668057 0x9c05e802a80c3) (w 0x17403640278182 0x18605780608057 0x274250836d011d 0x1c05e8439016e))))) (q (q (q (q (w 0x1544439801280cf 0x189c02f80190192 0x9aa02fc07b0182 0x9aa034ca310a7a) (w 0x1d92036c53f106a 0x1be2038413134e 0x129c0ca81ad1009 0x11fc036880b0faa)) (q (w 0x20f400387ff0bce 0x1bcc18182ef0ea2 0x1840378aeb04b2 0x1b621c80c10bce) (w 0x1e400480df025d 0x101c20987650272 0x21401b82590692 0x8ec2f3806d05c6))) (q (q (w 0x206c3fc80270f02 0x30401a4009902e 0x1d2c37d8416804f 0x11fc05d88ab0eca) (w 0x160c31980270f02 0x206c2f387ff0012 0x15c00380c10ff2 0x8c04187730fd2)) (q (w 0x2403387e88013 0x28c48e40278046 0xd621c8449013e 0x1c943a883b912e5) (w 0x185429888290b0e 0x158c26284110bca 0x24740008458806f 0x185416385b3003e)))) (q (q (q (w 0x30403d8531126a 0x1cba000c19501ca 0x70400085870016 0x6544028563006e) (w 0x104401a84a7095a 0x202c3ea843900c2 0x1dcc060807b0ffe 0x1c04588170106)) (q (w 0x243f487f900be 0x15c01387810046 0x35a000c0830ee6 0x1ad435b8541105a) (w 0xefc0f2835710a2 0x2004c0690382 0x12b4004400b88ba 0x1f8c3e68105094e))) (q (q (w 0x16bc26280030bce 0x400383350fbe 0x11c06e807e8013 0x173403a801100ba) (w 0x2c3e080090f6a 0x62c01f40098002 0x37400fc07f053a 0x1ed42e68075008e)) (q (w 0x238c3a686bf0dee 0xc3bd865308fe 0x44004800b0f82 0x2600083970002) (w 0x1f9c31680bb0671 0x400486790022 0x30d405840238016 0x11fc393877b0e06)))))))) (q (q (q (q (q (w 0x14cc208821d0b0e 0x1f7c3ee80230ac6 0x2400580030b5e 0x2c1c580070002) (w 0xe00387fe8003 0x1e5a004c4ab0001 0x2eb2005c0c7030a 0xba011c0c70316)) (q (w 0x9e03a804717de 0x112404d402f818e 0xc34115807b0152 0xde020803e806b) (w 0x196c0be8b4917fd 0x157c536831502fe 0xf9c19a80cd0742 0x343f887f30fa2))) (q (q (w 0x187c04e80418efa 0x243fd80010ff2 0x19e07d87b680bf 0x43fc83e700be) (w 0x2d202fc0090ff6 0x5ec3db80a10892 0x1fdc02f87c3006a 0x343f887fb07ce)) (q (w 0xd600480010ff2 0x1fe43fd80ad0081 0xf9c03380090002 0x2400087f90ff6) (w 0x14458582d88083 0x34c01986e7077e 0x18425884af0e2a 0x23404b82b30fea)))) (q (q (q (w 0x1f0c424807b005a 0xd42c185630082 0x1fe400687f1098a 0x41f387ef0ff6) (w 0x1c00487f30fa2 0x157c021828a8067 0xf9c066882d107a 0xd619a80010012)) (q (w 0xa40d88077001d 0x84c17180a500c2 0x33446c835701de 0x1f0c19a800107ce) (w 0x1ad4008822b0012 0x343f880350cb6 0xcc2f380090f86 0x1fc400083e702f6))) (q (q (w 0x7a007c009001a 0x11c5ef801f80ea 0x173405c80750012 0x1fe400787b700ae) (w 0x3e00487f707ce 0x1fe2014c481183d 0x2ec15840418012 0x1fdc316802d07ce)) (q (w 0x3e00780410012 0x5dc347816b09a9 0x1ad43a0865b095e 0x1f4401a833502fe) (w 0x33425885330fe6 0x179c0e0800107ce 0x1fe400687f10fde 0x1c019800f0012))))) (q (q (w 0x2d84229891e805b 0x1d4441e804b1362 0x158c26280330bce 0x1fbc3fc800d0fe2) (w 0x1c0008009001e 0x1df423c8980806b 0xadc07b81550162 0x1c9426a89cb14de)) (q (w 0x1f0c01a87410e02 0x1fcc3e881c1005a 0x425885330bce 0x1fc42b184c50066) (w 0x243f787f9001a 0xc007001e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,15033425975),(1,2031716),(2,12483674284),(3,229),(4,15033426017),(5,100617059221544),(6,2040039),(7,15033426032),(8,16711622696),(9,103366442500260),(10,14631420108),(11,38388006967746293205024828),(12,12953575596),(13,63140905975320217622819762066220875804),(14,1351806),(15,1107986675685048360),(16,101167016476820),(17,104465886666792),(19,1139547057516109864),(20,172884213794315999365077430905736131887133),(21,106115221569693),(23,139104865411112),(24,100615448576132),(25,15033426044),(27,136901949841557),(28,106114483273768),(29,12953559213),(30,1139536065151549495),(31,1220742),(34,132506252222504),(35,101167016222760),(36,9076626847213795401767),(38,16644038680),(39,103366442385556),(42,136904297988120),(44,1253503),(45,8892375584756775288872),(46,1286293),(48,103366442139688),(50,12685000861),(53,136354542354496),(56,1315075283132653572),(57,2031640),(58,1499315),(59,1532083),(61,16980123837),(62,136901815623844),(64,136901479923860),(65,153),(66,12953559214),(67,101167016550548),(71,8412706204990915739805),(72,101167016558749),(74,1153060609606779073),(76,10335994003),(88,136902151012509),(89,1157539466397065361),(92,16711622839),(94,12953559197),(95,69288544861295685473286325570623569949),(96,12953526312),(99,12416639016),(100,11611185192),(106,1107991623890296872),(108,16912449632),(109,136901479079973),(117,14020088508101261893661),(120,9445746381770670342316),(123,4169459612149284053069),(127,76169411036720840517574803),(158,12819292332),(187,38387896287284599861149758),(196,127005338427432),(197,100616522227752),(199,127004801294376),(211,136349106446417),(212,828759099600830504),(215,1153045214430617745),(224,4686022490508392587311),(228,562985691509088278),(243,138554371768461),(254,57733181584621353059934248),(270,4686036006804967432284),(274,97318524297256),(277,136905372803112),(280,97318390079528),(281,132503030833192),(282,106114751537192),(287,132503030603816),(308,1116998822338560025),(322,132506789404712),(425,108505778346419773397311553),(436,8892344039765556953128),(461,125358017388676),(479,15053020595190753755202),(481,4868323061667661521313334088073349),(489,20771337599837721755952508793843449885),(491,4612235513113841639501),(498,123709689569425),(578,262472305979671133941301526556),(687,15237402456538739040278),(691,13208377720165357772847),(728,1896082519909613618),(801,1751958533056086060),(880,12282208403),(902,38388006967746293205008422),(905,3481959),(917,3481969),(936,3383655),(1046,3383607),(1048,3416445),(1054,3383679),(1063,136350247157824),(1064,4612235516959917588540),(1065,1157562001888608320),(1082,38387564223370526038982704),(1158,4686035995257544867895),(1189,2398346971949840908308),(1213,34156213174254881670037540),(1240,1612349146651205670),(1249,1720444885033402430),(1253,14020097521898996146236),(1258,556765430383695264656238594625199506169885),(1304,1603350193599430733),(1320,120960977502356),(1334,3800421130838347137049),(1335,1603340847884836900),(1344,67),(1352,1441220604597878813),(1361,8892253978219376779409),(1432,1612349146651091027),(1456,14093884498193834369086),(1486,15101247574),(1522,16644243497),(1527,136351724003460),(1532,16644177945),(1556,1044962114592628775),(1557,13208440776058035019863),(1592,2576175536713327784476384212525102),(1638,1585335795895246877),(1653,9798992004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2728545 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x20f44d8804916c1 0x1fc42b180330ea2 0x1d400787ef001a 0x43db85cd0172) (w 0xb600380090ff2 0x1c044e580db14dd 0x43db802d0e82 0x14cc3fc800d0fe2)) (q (w 0x243f78033001e 0x2622d8001800e 0xe00084610005 0x24437080310015) (w 0x2005c075008e 0x114000400f88c2 0x5407e8118805b 0x15d42b98065000a))) (q (q (w 0x2a8c0f380630b3a 0x8fc212828506d2 0x2e7200ac0070282 0x1ef2004c0010012) (w 0x1c0638031807a 0x243401488508067 0x243c082fb0392 0x179c19a87d51016)) (q (w 0x28c463840298006 0x157c3a087010036 0x41425883a1095e 0x12d426281c10052) (w 0x3343ea880b0002 0xc2f383350012 0x14c00a87648037 0x56000805d092e)))) (q (q (q (w 0x157c1458c291385 0x1e02014c82d107a 0xa435a80151522 0x33400d8805050a) (w 0xcc40d8015866a 0x1f1c000800908a2 0x13406387bd0182 0xf401387bc8037)) (q (w 0x114400084b501b2 0x17e400a4027800e 0x24026801b004e 0x21c07f8098802b) (w 0x11c030803f19d6 0x32411981a88053 0xa40c58023027a 0x1d4023800b17de))) (q (q (w 0xd442fc80150f7a 0x2e004801b004e 0x2e005802d0f8d 0x2a00ac5c5011d) (w 0x4230804d00ae 0x125c00a802a8017 0x205a00ac007017a 0x2e00084610016)) (q (w 0x94321867700e1 0x560a180148037 0x114400084610061 0x30aa011c0070012) (w 0xc004800b06a6 0x425a802301b2 0x9402a8000804b 0xf0c1cd4025809a))))) (q (q (q (q (w 0x13041f2842114a2 0x4dc0298765035e 0x160c000849700ba 0x2142013c0070016) (w 0xcd4013878105f6 0xd442c187bd0c6a 0x8c06c85330bce 0xc0058001096a)) (q (w 0x1aa001c00f004a 0x25ea011c00108c2 0x2c2b188750036 0xf5c1e980be8037) (w 0xcb45b081770ea6 0x213c00d821306de 0x12d417182ef0606 0x3044058a810002))) (q (q (w 0x2425885330f8e 0x2c3ff81c1098a 0x1ef400180230bce 0x2cc42d8401b800e) (w 0x1d043a382810ea2 0x6c4e580170e1a 0x240058563098a 0x8c3ff87bd0bce)) (q (w 0xe200bc0070006 0x9a41b7401b831e 0x213c060801b0032 0x1cc25a82e300c2) (w 0x543c08017100a 0x400187c70182 0xdbc00d8018804b 0x2fe200cc0c100c2)))) (q (q (q (w 0x270c2b0821100f2 0x2cc3b2401b8312 0x186c2c38407082a 0xec1a480f10036) (w 0x1ffc2998019010a 0x1c00080c10016 0x8d40d3858c8033 0x1ffc29980190426)) (q (w 0x1cac42780070016 0x272c3a08749107a 0x1e0400b8805004a 0x2c00084b5002a) (w 0x30403987ff0046 0x118400380030f8e 0x118403980570002 0x36401780038002))) (q (q (w 0x1dcc02b8001096a 0x27544e5401580b2 0x1c943ab83bf090a 0x1c4c07b84af1062) (w 0x30ac10e870f0ea2 0x12d42b184b1098a 0x1f5440580090002 0x1ffc00a85330bce)) (q (w 0x7a000c0070016 0x440285d117de 0xc0638075008e 0x402c8be48003) (w 0xe40e8001801e 0x31c03a81fd0025 0x404187748013 0x3e22e80028017)))))) (q (q (q (w 0x4c05282e31295 0x8c400280770042 0x5e40d48213044a 0xe840298a6d0ed2) (w 0x7400787ed019a 0x4400687bf100e 0x16000800b0006 0x7c0408009006d)) (q (w 0x142e68011003a 0x2fa002c0010006 0x1f2a004c83101d6 0x16a007c001000a) (w 0x3c00180110456 0x11242df8094802b 0x207c03d804f0026 0xc008800510a6))) (q (q (w 0x16000801d001e 0x1bcc00487510acd 0x1423f8ccd0dea 0x204c3df80151032) (w 0x344038801098a 0x3c00e80b10f0a 0x1600380010006 0x142e680d500f9)) (q (w 0x40078003003a 0xc23080010ffa 0x402b800a8003 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h4 h16 h28 h36 h44 h47 h52 h58 h59 h64 h79 h106 h108 h122 h127 h188
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2728545 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4147 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1157 85),(R u101 Z1996 101),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u79 Z344 79),Z1352,Z2349,Z3501⟩,⟨(R u79 Z660 79),Z1519,Z2645,Z3775⟩,⟨Z957,(R u37 (R u1 Z1678 1) 37),(R Z2858 u127 127),(R Z3958 u60 60)⟩⟩,⟨⟨(R u4 (R u1 Z39 1) 4),Z1205,Z2052,Z3302⟩,⟨(R u65 Z449 65),Z1393,(R u106 Z2374 106),Z3570⟩,⟨(R u79 Z751 79),Z1545,(R u37 (R u21 Z2710 21) 37),Z3824⟩,⟨Z1019,(R u36 Z1773 36),Z2910,Z4025⟩⟩,⟨⟨(R u65 Z128 65),Z1228,(R u121 Z2106 121),Z3322⟩,⟨Z506,Z1444,(R Z2485 u111 111),Z3620⟩,⟨Z818,Z1580,Z2771,Z3873⟩,⟨(R u85 Z1066 85),(R u101 Z1889 101),(R u121 Z2942 121),Z4069⟩⟩,⟨⟨Z286,(R (R Z1310 u28 28) u58 58),(R u108 (R u106 Z2261 106) 108),Z3436⟩,⟨Z554,Z1496,(R Z2593 u122 122),Z3716⟩,⟨Z906,Z1641,Z2806,Z3909⟩,⟨(R u85 Z1109 85),(R u37 Z1913 37),(R u108 Z3098 108),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4154,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1167 85),Z2019,Z3198⟩,⟨(R Z401 u68 68),(R (R Z1365 u28 28) u59 59),(R u106 Z2356 106),Z3521⟩,⟨(R Z694 u16 16),Z1530,Z2677,Z3782⟩,⟨Z969,(R u101 (R u65 Z1704 65) 101),(R (R Z2881 u52 52) u64 64),Z3992⟩⟩,⟨⟨(R u65 Z67 65),Z1216,(R Z2059 u100 100),Z3306⟩,⟨Z462,Z1424,(R u47 Z2387 47),Z3577⟩,⟨(R (R u79 Z772 79) u111 111),Z1550,(R u101 (R u85 Z2736 85) 101),Z3828⟩,⟨(R Z1036 u68 68),Z1791,(R u57 Z2925 57),(R Z4033 u127 127)⟩⟩,⟨⟨(R u4 Z146 4),(R u57 Z1245 57),(R u108 (R u106 Z2156 106) 108),Z3328⟩,⟨Z520,(R u21 Z1449 21),Z2537,Z3653⟩,⟨(R u21 (R u1 Z836 1) 21),(R u79 Z1587 79),Z2790,Z3877⟩,⟨(R u21 Z1077 21),(R u101 Z1894 101),(R u121 Z3027 121),Z4077⟩⟩,⟨⟨Z290,(R (R Z1314 u28 28) u58 58),(R u108 (R Z2274 u100 100) 108),Z3446⟩,⟨Z558,Z1504,(R (R Z2616 u52 52) u59 59),Z3724⟩,⟨Z923,Z1648,Z2815,(R Z3917 u127 127)⟩,⟨Z1128,(R u101 Z1935 101),(R u57 Z3111 57),(R Z4130 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1180,(R u36 Z2028 36),(R Z3206 u122 122)⟩,⟨(R Z405 u68 68),Z1373,Z2365,Z3542⟩,⟨Z705,Z1537,Z2684,Z3787⟩,⟨Z980,(R Z1737 u42 42),Z2888,Z4000⟩⟩,⟨⟨(R Z87 u68 68),Z1220,Z2064,Z3310⟩,⟨Z491,Z1430,(R u47 Z2399 47),Z3608⟩,⟨(R (R u79 Z776 79) u111 111),Z1557,Z2753,Z3832⟩,⟨(R Z1040 u68 68),Z1811,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4047 u60 60)⟩⟩,⟨⟨(R u36 (R u4 Z156 4) 36),(R u121 Z1268 121),Z2170,Z3341⟩,⟨Z532,Z1470,(R (R Z2565 u52 52) u58 58),Z3661⟩,⟨(R u85 (R u65 Z873 65) 85),Z1606,Z2794,Z3881⟩,⟨(R u21 Z1081 21),(R u101 Z1901 101),(R u121 Z3040 121),Z4085⟩⟩,⟨⟨(R Z298 u69 69),Z1328,(R Z2325 u111 111),Z3454⟩,⟨Z618,Z1511,Z2627,Z3756⟩,⟨Z929,Z1654,Z2830,Z3933⟩,⟨(R u21 Z1133 21),(R u101 Z1941 101),(R u121 Z3137 121),Z4134⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4164 u127 127),Z35,Z35⟩,Z1197,Z2045,(R u47 Z3225 47)⟩,⟨(R u65 Z434 65),Z1389,Z2369,Z3564⟩,⟨Z720,Z1541,(R Z2694 u100 100),Z3816⟩,⟨Z989,(R u106 Z1758 106),Z2901,(R Z4012 u60 60)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),Z1224,(R u121 (R u106 Z2093 106) 121),(R Z3314 u127 127)⟩,⟨(R u106 Z501 106),Z1438,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3616⟩,⟨(R u79 Z811 79),Z1566,Z2767,Z3854⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u36 (R u4 Z1822 4) 36),(R u121 Z2938 121),Z4058⟩⟩,⟨⟨Z247,(R u121 Z1280 121),(R Z2222 u111 111),Z3430⟩,⟨Z546,(R u85 Z1487 85),(R Z2588 u122 122),Z3668⟩,⟨Z898,(R (R (R Z1631 u16 16) u28 28) u64 64),Z2799,Z3885⟩,⟨(R u85 Z1104 85),(R u37 Z1907 37),(R u108 Z3088 108),(R Z4101 u127 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1338 u122 122),Z2339,Z3491⟩,⟨(R u79 Z647 79),Z1515,Z2641,Z3761⟩,⟨Z936,Z1658,Z2851,Z3946⟩,⟨(R u21 Z1143 21),(R u47 (R u37 Z1972 37) 47),Z3158,(R Z4138 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1158 85),(R u101 Z1997 101),Z3188⟩,⟨Z345,Z1358,(R Z2350 u42 42),Z3505⟩,⟨(R Z669 u69 69),Z1520,Z2646,Z3776⟩,⟨Z959,(R u101 (R u65 Z1692 65) 101),Z2859,Z3959⟩⟩,⟨⟨(R u1 Z43 1),Z1213,Z2053,Z3303⟩,⟨Z455,Z1421,Z2375,Z3572⟩,⟨(R u79 Z761 79),Z1546,(R u37 (R u21 Z2716 21) 37),Z3825⟩,⟨Z1020,(R u36 Z1774 36),Z2911,Z4028⟩⟩,⟨⟨(R u65 Z129 65),Z1235,(R u121 Z2109 121),Z3323⟩,⟨Z512,Z1445,Z2488,Z3635⟩,⟨Z819,(R u79 Z1582 79),Z2773,Z3874⟩,⟨(R u85 Z1069 85),(R u101 Z1890 101),(R u121 Z2943 121),Z4070⟩⟩,⟨⟨Z287,(R (R Z1311 u28 28) u58 58),(R u108 (R u106 Z2262 106) 108),Z3437⟩,⟨(R u79 Z555 79),Z1500,Z2594,Z3718⟩,⟨Z920,Z1644,Z2811,Z3914⟩,⟨(R u85 Z1110 85),Z1931,(R Z3100 u122 122),Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4156 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1168 85),(R u36 Z2022 36),Z3199⟩,⟨(R Z402 u68 68),(R (R Z1366 u28 28) u59 59),Z2359,Z3524⟩,⟨(R Z695 u16 16),Z1532,Z2678,Z3783⟩,⟨Z970,Z1712,(R (R Z2884 u52 52) u64 64),Z3997⟩⟩,⟨⟨(R u65 Z68 65),Z1217,(R Z2060 u100 100),Z3307⟩,⟨Z470,Z1425,(R u47 Z2388 47),Z3578⟩,⟨(R (R u79 Z773 79) u111 111),Z1551,(R u101 (R u85 Z2742 85) 101),Z3829⟩,⟨Z1037,Z1808,(R u57 Z2926 57),Z4040⟩⟩,⟨⟨(R u4 Z149 4),(R u57 Z1248 57),(R u108 (R u106 Z2158 106) 108),Z3331⟩,⟨Z521,(R u21 Z1452 21),Z2541,Z3654⟩,⟨(R u21 (R u1 Z842 1) 21),(R u79 Z1591 79),Z2791,Z3878⟩,⟨(R u21 Z1078 21),(R u101 Z1895 101),(R u121 Z3028 121),(R Z4078 u127 127)⟩⟩,⟨⟨Z293,Z1319,(R u47 (R u37 Z2278 37) 47),Z3447⟩,⟨Z562,Z1506,(R (R Z2618 u52 52) u59 59),Z3742⟩,⟨Z924,Z1650,Z2823,Z3924⟩,⟨Z1129,(R u101 Z1937 101),(R u57 Z3112 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4160 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R u36 Z2029 36),(R Z3207 u122 122)⟩,⟨Z406,Z1375,(R u106 Z2366 106),Z3545⟩,⟨Z708,Z1538,Z2686,Z3789⟩,⟨Z982,(R u106 Z1755 106),Z2889,Z4008⟩⟩,⟨⟨Z88,Z1221,(R u57 Z2076 57),(R Z3311 u127 127)⟩,⟨(R u106 Z492 106),Z1431,(R u47 (R Z2406 u15 15) 47),Z3613⟩,⟨(R u79 Z805 79),Z1558,Z2764,Z3833⟩,⟨(R Z1041 u68 68),(R Z1813 u100 100),(R u121 Z2935 121),(R Z4049 u127 127)⟩⟩,⟨⟨(R u36 (R u4 Z159 4) 36),(R u121 Z1271 121),(R u47 Z2181 47),Z3372⟩,⟨(R Z538 u15 15),(R u85 Z1475 85),(R (R Z2567 u52 52) u58 58),Z3663⟩,⟨(R u85 (R u65 Z875 65) 85),Z1608,Z2796,Z3882⟩,⟨(R u21 Z1083 21),(R u101 (R Z1904 u69 69) 101),(R u121 Z3041 121),Z4086⟩⟩,⟨⟨(R u79 Z331 79),Z1331,Z2329,Z3456⟩,⟨(R (R Z640 u5 5) u15 15),Z1512,Z2630,Z3758⟩,⟨Z930,Z1655,Z2838,(R Z3937 u60 60)⟩,⟨(R u21 Z1140 21),Z1957,(R u121 Z3138 121),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4165 u60 60),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1200,Z2046,(R u47 Z3231 47)⟩,⟨(R u65 Z437 65),Z1390,Z2371,Z3566⟩,⟨Z721,Z1542,(R Z2696 u100 100),Z3820⟩,⟨Z990,(R Z1761 u100 100),Z2907,(R Z4015 u127 127)⟩⟩,⟨⟨(R u1 Z102 1),Z1225,(R u121 (R u106 Z2096 106) 121),(R Z3315 u127 127)⟩,⟨(R u106 Z503 106),Z1439,Z2475,Z3617⟩,⟨(R u79 Z812 79),Z1571,Z2768,Z3861⟩,⟨(R u85 Z1060 85),(R u36 (R u4 Z1831 4) 36),(R u121 Z2939 121),Z4061⟩⟩,⟨⟨Z267,Z1282,(R u108 (R u106 Z2250 106) 108),Z3432⟩,⟨Z548,(R u85 Z1488 85),(R Z2589 u122 122),Z3670⟩,⟨Z901,(R (R (R Z1632 u16 16) u28 28) u64 64),Z2802,Z3886⟩,⟨(R u85 Z1106 85),(R u37 Z1909 37),(R u108 Z3095 108),(R Z4102 u127 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z1339 u122 122),Z2343,Z3495⟩,⟨(R u79 Z648 79),Z1516,Z2642,Z3762⟩,⟨Z945,(R u37 (R u1 Z1666 1) 37),(R Z2853 u127 127),Z3951⟩,⟨(R u21 Z1144 21),(R u101 Z1985 101),(R (R Z3179 u58 58) u64 64),Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4151 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1159 85),(R Z2009 u111 111),Z3192⟩,⟨(R u79 Z346 79),(R (R Z1363 u28 28) u59 59),(R Z2351 u42 42),Z3517⟩,⟨Z671,Z1527,Z2674,Z3778⟩,⟨Z967,(R u101 (R u65 Z1698 65) 101),Z2863,(R Z3960 u127 127)⟩⟩,⟨⟨(R u1 Z45 1),Z1214,Z2057,Z3304⟩,⟨Z459,Z1422,(R u47 Z2383 47),Z3574⟩,⟨(R u79 Z764 79),Z1547,(R u37 (R u21 Z2719 21) 37),Z3826⟩,⟨Z1028,(R u36 Z1775 36),(R u57 Z2923 57),(R Z4031 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u57 Z1239 57),(R u108 (R u106 Z2145 106) 108),Z3325⟩,⟨Z515,Z1446,(R u57 Z2490 57),Z3649⟩,⟨Z823,Z1584,Z2777,Z3875⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1891 101),(R u121 Z2944 121),Z4073⟩⟩,⟨⟨Z288,(R (R Z1312 u28 28) u58 58),(R u108 (R u106 Z2265 106) 108),Z3439⟩,⟨(R u79 Z556 79),Z1501,Z2613,Z3721⟩,⟨Z921,Z1645,Z2812,(R Z3915 u60 60)⟩,⟨(R u85 Z1111 85),(R u101 Z1932 101),Z3105,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4157 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 Z1170 85),(R u36 Z2023 36),Z3200⟩,⟨Z403,(R Z1367 u59 59),(R u106 Z2361 106),Z3525⟩,⟨(R Z697 u16 16),Z1533,Z2680,Z3784⟩,⟨Z971,(R u36 Z1724 36),(R (R Z2885 u52 52) u64 64),Z3998⟩⟩,⟨⟨(R u65 Z69 65),Z1218,(R Z2062 u100 100),Z3308⟩,⟨Z471,Z1427,(R u47 Z2390 47),Z3579⟩,⟨(R (R u79 Z774 79) u111 111),Z1553,(R u101 (R u85 Z2745 85) 101),Z3830⟩,⟨(R Z1038 u68 68),Z1809,(R u57 Z2927 57),Z4041⟩⟩,⟨⟨(R u36 (R u4 Z150 4) 36),(R u57 Z1251 57),(R u106 Z2161 106),Z3337⟩,⟨Z522,(R u21 Z1461 21),(R (R Z2562 u52 52) u58 58),Z3656⟩,⟨(R u85 (R u65 Z862 65) 85),(R u79 Z1596 79),Z2792,Z3879⟩,⟨(R u21 Z1079 21),(R u101 Z1896 101),(R u121 Z3029 121),Z4083⟩⟩,⟨⟨(R Z294 u69 69),Z1320,(R u37 Z2296 37),Z3449⟩,⟨Z565,Z1507,(R (R Z2619 u52 52) u59 59),Z3746⟩,⟨Z925,Z1651,Z2824,Z3930⟩,⟨(R u21 Z1130 21),(R u101 Z1938 101),(R u57 Z3117 57),(R Z4132 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4161 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1190,(R u36 Z2030 36),(R Z3209 u122 122)⟩,⟨(R u1 Z408 1),Z1384,(R u106 Z2367 106),Z3546⟩,⟨Z718,Z1539,Z2688,Z3791⟩,⟨Z983,(R u106 Z1756 106),Z2894,Z4010⟩⟩,⟨⟨(R u4 (R u1 Z90 1) 4),Z1222,(R u57 Z2080 57),(R Z3312 u127 127)⟩,⟨(R u106 Z495 106),Z1433,Z2435,Z3614⟩,⟨(R u79 Z806 79),Z1560,Z2765,Z3835⟩,⟨(R u21 Z1044 21),(R Z1814 u100 100),(R u121 Z2936 121),Z4055⟩⟩,⟨⟨(R u36 (R u4 Z160 4) 36),(R u121 Z1274 121),(R (R Z2194 u44 44) u59 59),Z3425⟩,⟨Z541,(R u85 Z1481 85),Z2580,Z3665⟩,⟨Z883,(R (R Z1628 u28 28) u64 64),Z2797,Z3883⟩,⟨(R u21 Z1085 21),Z1905,(R u108 Z3084 108),(R Z4097 u60 60)⟩⟩,⟨⟨Z332,(R Z1336 u122 122),Z2332,Z3458⟩,⟨(R (R Z644 u5 5) u15 15),Z1513,Z2636,Z3759⟩,⟨Z932,Z1656,Z2839,(R Z3939 u127 127)⟩,⟨(R u21 Z1141 21),Z1958,(R u121 Z3150 121),Z4136⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4166 u60 60) u127 127),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,Z1202,Z2047,(R (R Z3233 u59 59) u64 64)⟩,⟨(R u65 Z440 65),Z1391,(R u106 Z2372 106),Z3568⟩,⟨Z722,Z1543,(R Z2698 u100 100),Z3821⟩,⟨Z1016,Z1765,Z2908,(R Z4016 u127 127)⟩⟩,⟨⟨(R u1 Z103 1),Z1226,(R u121 (R u106 Z2100 106) 121),Z3319⟩,⟨(R u106 Z504 106),Z1441,(R u108 Z2478 108),Z3618⟩,⟨(R u79 Z813 79),(R Z1574 u15 15),Z2769,Z3866⟩,⟨(R u85 Z1062 85),(R (R (R u36 Z1839 36) u44 44) u52 52),(R u121 Z2940 121),(R Z4062 u60 60)⟩⟩,⟨⟨(R Z270 u5 5),Z1288,(R u108 (R u106 Z2252 106) 108),Z3433⟩,⟨(R u79 Z550 79),(R u85 Z1490 85),(R Z2591 u122 122),Z3677⟩,⟨Z903,Z1633,Z2803,Z3895⟩,⟨(R u85 Z1107 85),(R u37 Z1910 37),Z3096,Z4124⟩⟩,⟨⟨Z336,(R Z1340 u122 122),Z2344,Z3496⟩,⟨Z654,Z1517,Z2643,Z3763⟩,⟨Z954,(R u37 (R u1 Z1672 1) 37),(R Z2854 u127 127),Z3952⟩,⟨Z1154,(R u101 Z1987 101),(R (R Z3180 u58 58) u64 64),(R Z4140 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4153 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1166 85),Z2011,Z3193⟩,⟨(R Z400 u68 68),(R (R Z1364 u28 28) u59 59),(R Z2354 u42 42),Z3519⟩,⟨(R Z693 u16 16),Z1529,Z2675,Z3780⟩,⟨Z968,(R u101 (R u65 Z1703 65) 101),(R (R Z2880 u52 52) u64 64),Z3986⟩⟩,⟨⟨(R u65 Z66 65),Z1215,(R Z2058 u100 100),Z3305⟩,⟨Z460,Z1423,(R u47 Z2385 47),Z3575⟩,⟨(R u79 Z771 79),Z1548,(R u37 (R u21 Z2720 21) 37),Z3827⟩,⟨Z1030,Z1785,(R u57 Z2924 57),Z4032⟩⟩,⟨⟨(R Z139 u68 68),(R u57 Z1242 57),(R u108 (R u106 Z2154 106) 108),Z3327⟩,⟨Z516,Z1447,(R u121 Z2516 121),Z3652⟩,⟨Z829,(R u79 Z1585 79),Z2778,Z3876⟩,⟨Z1076,(R u101 Z1892 101),(R (R u121 Z2945 121) u122 122),(R Z4076 u60 60)⟩⟩,⟨⟨Z289,(R Z1313 u58 58),(R u108 Z2268 108),Z3445⟩,⟨(R u79 Z557 79),Z1503,(R (R Z2615 u52 52) u59 59),Z3722⟩,⟨Z922,Z1647,Z2813,Z3916⟩,⟨(R u85 Z1112 85),(R u101 Z1934 101),(R u57 Z3106 57),Z4129⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u85 Z1171 85),Z2025,(R Z3205 u122 122)⟩,⟨(R Z404 u68 68),Z1369,(R u106 Z2362 106),Z3540⟩,⟨Z703,Z1536,Z2682,Z3786⟩,⟨Z972,(R u36 Z1728 36),Z2887,Z3999⟩⟩,⟨⟨(R u65 Z71 65),Z1219,(R Z2063 u100 100),Z3309⟩,⟨Z473,Z1429,(R u47 Z2394 47),Z3591⟩,⟨(R (R u79 Z775 79) u111 111),Z1554,(R u101 (R u85 Z2746 85) 101),Z3831⟩,⟨(R Z1039 u68 68),Z1810,(R u57 Z2928 57),Z4044⟩⟩,⟨⟨(R u4 Z155 4),(R u121 Z1265 121),(R (R u106 Z2168 106) u122 122),Z3339⟩,⟨Z528,(R u21 Z1467 21),(R (R Z2563 u52 52) u58 58),Z3658⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1601 u127 127),Z2793,Z3880⟩,⟨(R u21 Z1080 21),(R u101 Z1898 101),(R u121 Z3039 121),Z4084⟩⟩,⟨⟨(R Z296 u69 69),Z1325,(R u101 Z2322 101),Z3452⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1510,(R Z2620 u59 59),Z3752⟩,⟨Z927,Z1653,Z2829,Z3931⟩,⟨(R u21 Z1131 21),(R u101 Z1939 101),(R u57 Z3118 57),Z4133⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4162 u60 60),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1191,Z2031,(R Z3210 u122 122)⟩,⟨(R u1 Z417 1),Z1388,(R u106 Z2368 106),Z3563⟩,⟨Z719,Z1540,Z2691,Z3792⟩,⟨Z985,Z1757,Z2897,(R Z4011 u60 60)⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1223,(R Z2086 u42 42),(R Z3313 u127 127)⟩,⟨Z499,Z1435,(R u47 Z2437 47),Z3615⟩,⟨(R u79 Z807 79),Z1562,Z2766,Z3837⟩,⟨(R u21 Z1052 21),(R u36 Z1819 36),(R u121 Z2937 121),Z4056⟩⟩,⟨⟨(R u36 (R u4 Z161 4) 36),(R u121 Z1277 121),(R u108 Z2205 108),Z3427⟩,⟨(R u79 Z544 79),(R u85 Z1482 85),Z2586,Z3666⟩,⟨Z897,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2798,Z3884⟩,⟨(R u85 Z1103 85),(R u37 Z1906 37),(R u108 Z3086 108),(R Z4098 u60 60)⟩⟩,⟨⟨Z333,(R Z1337 u122 122),Z2333,Z3488⟩,⟨(R u79 Z645 79),Z1514,Z2639,Z3760⟩,⟨Z934,Z1657,Z2842,Z3945⟩,⟨(R u21 Z1142 21),(R u47 (R u37 Z1969 37) 47),(R Z3155 u127 127),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4167 u127 127),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,Z1203,Z2051,Z3301⟩,⟨(R u65 Z443 65),Z1392,(R u106 Z2373 106),Z3569⟩,⟨Z723,Z1544,(R Z2699 u100 100),Z3823⟩,⟨Z1017,(R u36 Z1771 36),Z2909,Z4024⟩⟩,⟨⟨(R u65 Z127 65),Z1227,(R u121 Z2102 121),Z3321⟩,⟨(R u106 Z505 106),Z1443,(R u108 Z2480 108),Z3619⟩,⟨Z817,(R Z1579 u15 15),Z2770,Z3868⟩,⟨(R u85 Z1065 85),(R u37 (R Z1888 u5 5) 37),(R u121 Z2941 121),(R Z4064 u127 127)⟩⟩,⟨⟨Z284,Z1305,(R u108 (R u106 Z2253 106) 108),Z3434⟩,⟨(R u79 Z551 79),(R u85 Z1493 85),(R Z2592 u122 122),Z3703⟩,⟨Z904,Z1636,Z2804,Z3908⟩,⟨(R u85 Z1108 85),(R u37 Z1911 37),(R u108 Z3097 108),Z4125⟩⟩,⟨⟨(R u79 Z343 79),Z1341,Z2345,Z3500⟩,⟨(R u79 Z656 79),Z1518,Z2644,Z3764⟩,⟨Z956,(R u37 (R u1 Z1677 1) 37),(R Z2856 u127 127),Z3953⟩,⟨(R u85 Z1156 85),(R u101 Z1988 101),(R (R Z3181 u58 58) u64 64),(R Z4145 u60 60)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
